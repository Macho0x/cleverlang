import Clever.Flow.IR
import Clever.Flow.Heap
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Flow.PushStrip — Strip-mine counted `Buf.push` loops (PERF-CG-06)

Recognizes counted loops (`for i in start until limit`) whose body ends in an
unconditional `Buf.push` to a local or `&mut` buffer cell, where the pushed
value computation is trap-free and does not read or alias the buffer.

Rewrites the loop into:
  outer loop:
    1. One checked push (preserving exact `reserve` growth, sharing, and OOM traps).
    2. Compute `k = min(cap - len, limit - iv)`.
    3. If `k != 0`, run a header-free inner loop storing `k` elements directly
       into `payload[len .. len + k - 1]` with no `rc`/`cap`/`cell` traffic,
       followed by a single `h->len = curLen` writeback.
-/

namespace Clever.Flow.PushStrip

/-- How the element is written into the buffer payload. -/
private inductive PushPayload where
  | scalar (w : W) (val : Operand)
  | agg (src : Addr) (size : Nat)

/-- A recognized 12-instruction `Buf.push` sequence at the end of a loop body. -/
private structure PushSite where
  cell     : Addr
  cellBase : LocalId
  h        : LocalId
  len      : LocalId
  len1     : LocalId
  rc       : LocalId
  cap      : LocalId
  uniq     : LocalId
  fits     : LocalId
  ok       : LocalId
  hNew     : LocalId
  esz      : Nat
  payload  : PushPayload

/-- Collect all `alloca` local IDs defined in `xs`. -/
private partial def collectAllocas (xs : List Inst) (s : Std.HashSet LocalId := {}) :
    Std.HashSet LocalId :=
  -- one set, filled in place: a union per nested body copies the sets again and again
  xs.foldl (fun s i => match i with
    | .alloca d .. => s.insert d
    | .block _ b | .loop _ b => collectAllocas b s
    | .ite _ t e => collectAllocas e (collectAllocas t s)
    | .switch _ _ as d => collectAllocas d (as.foldl (fun s (_, b) => collectAllocas b s) s)
    | _ => s) s

/-- Collect all `alloca` IDs that escape (used other than as direct `base` of load/store/memcpy/memset). -/
private partial def escapingAllocas (allocas : Std.HashSet LocalId) (xs : List Inst) :
    Std.HashSet LocalId :=
  let markOp (s : Std.HashSet LocalId) (o : Operand) : Std.HashSet LocalId :=
    match o with | .local id => if allocas.contains id then s.insert id else s | _ => s
  let markIdx (s : Std.HashSet LocalId) (a : Addr) : Std.HashSet LocalId :=
    match a.index with | some o => markOp s o | none => s
  xs.foldl (fun s i => match i with
    | .load _ _ a | .vload _ _ _ a | .memset a .. => markIdx s a
    | .store _ a v | .vstore _ _ a v => markOp (markIdx s a) v
    | .memcpy a b _ => markIdx (markIdx s a) b
    | .copyBytes a b n => markOp (markIdx (markIdx s a) b) n
    | .fillBytes a b n => markOp (markOp (markIdx s a) b) n
    | .alloca .. => s
    | .block _ b | .loop _ b => s.union (escapingAllocas allocas b)
    | .ite c t e =>
      ((markOp s c).union (escapingAllocas allocas t)).union (escapingAllocas allocas e)
    | .switch c _ as d =>
      let s := markOp s c
      let s := as.foldl (fun acc (_, b) => acc.union (escapingAllocas allocas b)) s
      s.union (escapingAllocas allocas d)
    | other => (reads [other]).foldl (fun acc id => if allocas.contains id then acc.insert id else acc) s) {}

/-- Check if a callee function is 100% pure, trap-free, memory-free, and call-free
(e.g., `mix` in `bench/vec/vec.clvr`). -/
private partial def isPureInsts (xs : List Inst) : Bool :=
  xs.all fun i => match i with
    | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .mov ..
    | .prim .. | .ret .. | .br .. | .brIf .. | .assume .. => true
    | .block _ b => isPureInsts b
    | .ite _ t e => isPureInsts t && isPureInsts e
    | .switch _ _ as d => as.all (isPureInsts ·.2) && isPureInsts d
    | _ => false

def isPureFunc (findFunc? : String → Option Func) (name : String) : Bool :=
  match findFunc? name with
  | some g =>
    g.hw.isNone && !g.sret &&
    g.paramTys.all (fun t => t != .ptr) &&
    g.results.all (fun t => t != .ptr) &&
    isPureInsts g.body
  | none => false

/-- Match the 12-instruction `Buf.push` tail (produced by `Lower.lean:2478-2489`). -/
private def matchPushTail (tail : List Inst) : Option PushSite := do
  let [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11] := tail | none
  let .load h .w64 cell := i0 | none
  let .local cellBase := cell.base | none
  guard (cell.index.isNone && cell.scale == 0)
  let .load len .w64 aLen := i1 | none
  guard (aLen == { base := .local h, offset := Heap.offLen })
  let .bin len1 .add .w64 (.local len') (.imm .w64 1) := i2 | none
  guard (len' == len)
  let .load rc .w64 aRc := i3 | none
  guard (aRc == { base := .local h, offset := Heap.offRc })
  let .load cap .w64 aCap := i4 | none
  guard (aCap == { base := .local h, offset := Heap.offCap })
  let .bin uniq .eq .w64 (.local rc') (.imm .w64 1) := i5 | none
  guard (rc' == rc)
  let .bin fits .ule .w64 (.local len1a) (.local cap') := i6 | none
  guard (len1a == len1 && cap' == cap)
  let .bin ok .and .w1 (.local uniq') (.local fits') := i7 | none
  guard ((uniq' == uniq && fits' == fits) || (uniq' == fits && fits' == uniq))
  -- Exact non-heap-element reserve slow path (no eshare)
  let .ite (.local ok')
        [.mov hNew (.local h1)]
        [.call .direct [hNew2] fn [.local h2, .local len1b, .imm .w64 esz, .imm .w64 _]] := i8 | none
  guard (ok' == ok && hNew == hNew2 && h1 == h && h2 == h && fn == Heap.reserveFn && len1b == len1 && esz > 0)
  let .store .w64 cell2 (.local hNew3) := i9 | none
  guard (cell2 == cell && hNew3 == hNew)
  let payloadAddr : Addr := { base := .local hNew, index := some (.local len), scale := esz, offset := Heap.offData }
  let payload ← match i10 with
    | .store w a v =>
      if a == payloadAddr && w.bytes == esz then some (.scalar w v) else none
    | .memcpy a src sz =>
      if a == payloadAddr && sz == esz && src.index.isNone then some (.agg src sz) else none
    | _ => none
  let .store .w64 aLenStore (.local len1c) := i11 | none
  guard (aLenStore == { base := .local hNew, offset := Heap.offLen } && len1c == len1)
  some { cell, cellBase, h, len, len1, rc, cap, uniq, fits, ok, hNew, esz, payload }

/-- Check if `valInsts` (the computation before the push) is trap-free, branch-free,
and does not read or alias `cellBase` or any heap block of the pushed buffer. -/
private partial def valInstsSafe (f : Func) (findFunc? : String → Option Func)
    (allocas escaping : Std.HashSet LocalId) (cellBase : LocalId) (xs : List Inst) : Bool :=
  let isScratch (id : LocalId) : Bool :=
    id != cellBase && allocas.contains id && !escaping.contains id
  let isSafeReadBase (o : Operand) : Bool :=
    match o with
    | .local id =>
      id != cellBase &&
      (isScratch id || (f.readOnly.contains id && !f.aliased.contains id))
    | _ => false
  let isSafeWriteBase (o : Operand) : Bool :=
    match o with
    | .local id => isScratch id
    | _ => false
  xs.all fun i => match i with
    | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .mov ..
    | .prim .. | .dataAddr .. | .assume .. => true
    | .load _ _ a | .vload _ _ _ a => isSafeReadBase a.base
    | .store _ a _ | .vstore _ _ a _ | .memset a .. => isSafeWriteBase a.base
    | .memcpy dst src _ => isSafeWriteBase dst.base && isSafeReadBase src.base
    | .call .direct _ callee _ => isPureFunc findFunc? callee
    | .ite _ t e =>
      valInstsSafe f findFunc? allocas escaping cellBase t &&
      valInstsSafe f findFunc? allocas escaping cellBase e
    | .switch _ _ as d =>
      as.all (valInstsSafe f findFunc? allocas escaping cellBase ·.2) &&
      valInstsSafe f findFunc? allocas escaping cellBase d
    | _ => false

private structure Ctx where
  locals     : Array Local
  nextId     : LocalId
  nextLabel  : Nat := 0
  loadBounds : Array (LocalId × Nat)
  changed    : Bool := false

private abbrev M := StateM Ctx

private def freshLocal (ty : VTy) (name : String) (mutable : Bool := false) : M LocalId := do
  let s ← get
  let id := s.nextId
  set { s with
    locals := s.locals.push { id, name, ty, mutable }
    nextId := id + 1 }
  pure id

private def freshLabel (pfx : String) : M String := do
  let s ← get
  let n := s.nextLabel
  set { s with nextLabel := n + 1 }
  pure s!"{pfx}_ps{n}"

private partial def renameInsts (mapId : LocalId → LocalId) (mapLbl : String → String)
    (ys : List Inst) : List Inst :=
  let mapOp : Operand → Operand := fun | .local id => .local (mapId id) | o => o
  let mapAd (a : Addr) : Addr := { a with base := mapOp a.base, index := a.index.map mapOp }
  ys.map fun i => match i with
    | .bin d k w a b => .bin (mapId d) k w (mapOp a) (mapOp b)
    | .not d w a => .not (mapId d) w (mapOp a)
    | .zext d a b v => .zext (mapId d) a b (mapOp v)
    | .trunc d a b v => .trunc (mapId d) a b (mapOp v)
    | .sext d a b v => .sext (mapId d) a b (mapOp v)
    | .select d ty c a b => .select (mapId d) ty (mapOp c) (mapOp a) (mapOp b)
    | .mov d v => .mov (mapId d) (mapOp v)
    | .alloca d n a => .alloca (mapId d) n a
    | .dataAddr d s => .dataAddr (mapId d) s
    | .addr d a => .addr (mapId d) (mapAd a)
    | .load d w a => .load (mapId d) w (mapAd a)
    | .store w a v => .store w (mapAd a) (mapOp v)
    | .memcpy a b n => .memcpy (mapAd a) (mapAd b) n
    | .memset a b n => .memset (mapAd a) b n
    | .prim ds p vs => .prim (ds.map mapId) p (vs.map mapOp)
    | .vload d l n a => .vload (mapId d) l n (mapAd a)
    | .vstore l n a v => .vstore l n (mapAd a) (mapOp v)
    | .assume c o => .assume (mapOp c) o
    | .par fn c n => .par fn (mapOp c) (mapOp n)
    | .copyBytes a b n => .copyBytes (mapAd a) (mapAd b) (mapOp n)
    | .fillBytes a b n => .fillBytes (mapAd a) (mapOp b) (mapOp n)
    | .halloc d n a => .halloc (mapId d) (mapOp n) a
    | .hfree p => .hfree (mapOp p)
    | .hrealloc d p n => .hrealloc (mapId d) (p.map mapOp) (mapOp n)
    | .arenaEnter d => .arenaEnter (mapId d)
    | .arenaExit a => .arenaExit (mapOp a)
    | .call k ds fn vs => .call k (ds.map mapId) fn (vs.map mapOp)
    | .block l b => .block (mapLbl l) (renameInsts mapId mapLbl b)
    | .loop l b => .loop (mapLbl l) (renameInsts mapId mapLbl b)
    | .ite c t e => .ite (mapOp c) (renameInsts mapId mapLbl t) (renameInsts mapId mapLbl e)
    | .switch c w as d => .switch (mapOp c) w (as.map fun (ks, b) => (ks, renameInsts mapId mapLbl b)) (renameInsts mapId mapLbl d)
    | .br l => .br (mapLbl l)
    | .brIf c l => .brIf (mapOp c) (mapLbl l)
    | .ret vs => .ret (vs.map mapOp)
    | .trap r k => .trap r k

/-- Clone `xs` giving fresh IDs to all non-mutable temps written in `xs`, while keeping
mutable slots (like loop-carried PRNG state or `iv`) shared with the outer loop. -/
private def cloneValInsts (labelPfx : String) (xs : List Inst) :
    M (List Inst × Std.HashMap LocalId LocalId) := do
  let ws := (writes xs).eraseDups
  let s0 ← get
  let mut idMap : Std.HashMap LocalId LocalId := {}
  for w in ws do
    let some l := s0.locals.find? (·.id == w) | continue
    if !l.mutable then
      let nid ← freshLocal l.ty l.name false
      idMap := idMap.insert w nid
  return (renameInsts (fun id => idMap.getD id id) (fun l => s!"{labelPfx}_{l}") xs, idMap)

/-- Try to strip-mine `block exit [loop back zs]`. -/
private def stripLoop? (f : Func) (findFunc? : String → Option Func)
    (allocas escaping : Std.HashSet LocalId) (outsideReads : Std.HashSet LocalId)
    (exit back : String) (zs : List Inst) : M (Option Inst) := do
  if zs.length < 16 then return none
  -- 1. Match counted loop header and latch
  let [.bin test .uge .w64 (.local iv) limit, .brIf (.local cond) out] := zs.take 2 | return none
  if cond != test || out != exit then return none
  let tail2 := zs.drop (zs.length - 2)
  let [.bin iv' .add .w64 (.local iv'') (.imm .w64 1), .br toBack] := tail2 | return none
  if iv' != iv || iv'' != iv || toBack != back then return none
  let inner := (zs.drop 2).take (zs.length - 4)
  if inner.length < 12 then return none
  let valInsts := inner.take (inner.length - 12)
  let pushTail := inner.drop (inner.length - 12)
  -- 2. Match push tail
  let some ps := matchPushTail pushTail | return none
  if !(allocas.contains ps.cellBase || f.params.contains ps.cellBase) then return none
  if ps.cellBase == iv then return none
  -- 3. Check `valInsts` safety and invariance of `limit`, `iv`, `cellBase`
  let valWrites := (writes valInsts).foldl (fun s d => s.insert d) ({} : Std.HashSet LocalId)
  if valWrites.contains iv || valWrites.contains ps.cellBase then return none
  match limit with
  | .local lid => if lid == iv || valWrites.contains lid then return none
  | .imm .. => pure ()
  let pushLocals := [ps.h, ps.len, ps.len1, ps.rc, ps.cap, ps.uniq, ps.fits, ps.ok, ps.hNew]
  let valReads := (reads valInsts).foldl (fun s d => s.insert d) ({} : Std.HashSet LocalId)
  if pushLocals.any (fun id => valWrites.contains id || valReads.contains id || outsideReads.contains id) then
    return none
  if !valInstsSafe f findFunc? allocas escaping ps.cellBase valInsts then return none
  -- Check `payload` does not read `cellBase`, nor a local of the push itself: in the inner
  -- loop those keep the values of the checked push (`b.push(b.len)` once the two loads of
  -- the length are one)
  match ps.payload with
  | .scalar _ (.local vid) => if vid == ps.cellBase || pushLocals.contains vid then return none
  | .scalar _ (.imm ..) => pure ()
  | .agg src _ =>
    match src.base with
    | .local sid => if sid == ps.cellBase || !allocas.contains sid || escaping.contains sid then return none
    | _ => return none
  -- Avoid blowing up code size if value computation is huge
  if valInsts.length > 64 then return none
  -- 4. Build strip-mined loop!
  let cap2 ← freshLocal (.bv .w64) "ps_cap"
  modify fun st => { st with loadBounds := st.loadBounds.push (cap2, Heap.maxCap) }
  let spare ← freshLocal (.bv .w64) "ps_spare"
  let rem ← freshLocal (.bv .w64) "ps_rem"
  let useSpare ← freshLocal (.bv .w1) "ps_min"
  let k ← freshLocal (.bv .w64) "ps_k"
  let hasK ← freshLocal (.bv .w1) "ps_hask"
  let ivEnd ← freshLocal (.bv .w64) "ps_end"
  let curLen ← freshLocal (.bv .w64) "ps_len" (mutable := true)
  let done ← freshLocal (.bv .w1) "ps_done"
  let innerExit ← freshLabel s!"{exit}_inner"
  let innerBack ← freshLabel s!"{back}_inner"
  let clonePfx ← freshLabel "ps"
  let (valInsts', idMap) ← cloneValInsts clonePfx valInsts
  let mapOp : Operand → Operand := fun | .local id => .local (idMap.getD id id) | o => o
  let fastAddr : Addr := {
    base := .local ps.hNew,
    index := some (.local curLen),
    scale := ps.esz,
    offset := Heap.offData
  }
  let fastStore : Inst := match ps.payload with
    | .scalar w v => .store w fastAddr (mapOp v)
    | .agg src sz =>
      let src' := { src with base := mapOp src.base, index := src.index.map mapOp }
      .memcpy fastAddr src' sz
  let innerLoop : Inst := .block innerExit [
    .loop innerBack (
      [.bin done .uge .w64 (.local iv) (.local ivEnd),
       .brIf (.local done) innerExit] ++
      valInsts' ++
      [fastStore,
       .bin curLen .add .w64 (.local curLen) (.imm .w64 1),
       .bin iv .add .w64 (.local iv) (.imm .w64 1),
       .br innerBack])
  ]
  let fastChunk : List Inst := [
    .load cap2 .w64 { base := .local ps.hNew, offset := Heap.offCap },
    .bin spare .sub .w64 (.local cap2) (.local ps.len1),
    .bin rem .sub .w64 limit (.local iv),
    .bin useSpare .ult .w64 (.local spare) (.local rem),
    .select k (.bv .w64) (.local useSpare) (.local spare) (.local rem),
    .bin hasK .ne .w64 (.local k) (.imm .w64 0),
    .ite (.local hasK) [
      .bin ivEnd .add .w64 (.local iv) (.local k),
      .mov curLen (.local ps.len1),
      innerLoop,
      .store .w64 { base := .local ps.hNew, offset := Heap.offLen } (.local curLen)
    ] []
  ]
  let newOuterBody : List Inst :=
    zs.take 2 ++
    valInsts ++
    pushTail ++
    [.bin iv .add .w64 (.local iv) (.imm .w64 1)] ++
    fastChunk ++
    [.br back]
  modify fun st => { st with changed := true }
  return some (.block exit [.loop back newOuterBody])

private partial def walkBody (f : Func) (findFunc? : String → Option Func)
    (allocas escaping : Std.HashSet LocalId) (afterReads : Std.HashSet LocalId)
    (xs : List Inst) : M (List Inst) := do
  let arr := xs.toArray
  let mut suffixReads : Array (Std.HashSet LocalId) := Array.replicate (arr.size + 1) afterReads
  let mut acc := afterReads
  for revIdx in [:arr.size] do
    let k := arr.size - 1 - revIdx
    -- only an instruction with nested bodies looks at what is read after it; a snapshot at
    -- every instruction would copy the whole set at every insert
    if arr[k]! matches .block .. | .loop .. | .ite .. | .switch .. then
      suffixReads := suffixReads.set! (k + 1) acc
    for r in reads [arr[k]!] do acc := acc.insert r
  let mut out : Array Inst := #[]
  for k in [:arr.size] do
    let after := suffixReads[k + 1]!
    match arr[k]! with
    | .block exit [.loop back zs] =>
      let zs' ← walkBody f findFunc? allocas escaping after zs
      if let some stripped ← stripLoop? f findFunc? allocas escaping after exit back zs' then
        out := out.push stripped
      else
        out := out.push (.block exit [.loop back zs'])
    | .block l b =>
      out := out.push (.block l (← walkBody f findFunc? allocas escaping after b))
    | .loop l b =>
      out := out.push (.loop l (← walkBody f findFunc? allocas escaping after b))
    | .ite c t e =>
      let t' ← walkBody f findFunc? allocas escaping after t
      let e' ← walkBody f findFunc? allocas escaping after e
      out := out.push (.ite c t' e')
    | .switch c w as d =>
      let as' ← as.mapM fun (ks, b) => do pure (ks, ← walkBody f findFunc? allocas escaping after b)
      let d' ← walkBody f findFunc? allocas escaping after d
      out := out.push (.switch c w as' d')
    | other =>
      out := out.push other
  return out.toList

/-- Run `Buf.push` loop strip-mining on a single Flow function. Returns `(f', changed)`. -/
def runFunc (findFunc? : String → Option Func) (f : Func) : Func × Bool :=
  if !(callees f.body).contains Heap.reserveFn then
    (f, false)
  else
    let allocas := collectAllocas f.body
    let escaping := escapingAllocas allocas f.body
    let (body, st) := (walkBody f findFunc? allocas escaping {} f.body).run {
      locals := f.locals.toArray
      nextId := f.nextLocalId
      loadBounds := f.loadBounds.toArray
    }
    if !st.changed then (f, false)
    else ({ f with
      body,
      locals := st.locals.toList,
      loadBounds := st.loadBounds.toList
    }, true)

end Clever.Flow.PushStrip
