import Clever.Flow.IR
import Clever.Flow.Heap
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Flow.CoWHoist — Loop-invariant CoW uniqueness hoisting (PERF-CG-05)

Generalizes NatIR's `uniqueLoop?` into a target-independent Flow pass shared by
C, LLVM, Wasm, and NatIR.

For a counted loop (`for i in start until limit`) that unconditionally checks
copy-on-write uniqueness (`uniqueH`) for one or more `Buf` cells (both `&mut Buf`
parameters and `Buf` fields inside records) before any trap or observable effect,
and whose body only writes to hoisted buffer payloads and non-overlapping fixed
fields (no calls, no handle sharing/reassignment, no early exits):

1. Guard the loop with `if (iv < limit)` so zero-trip loops touch no memory.
2. Hoist the `uniqueH` checks into the guarded preheader.
3. Reload/hoist invariant handle loads and length loads after all hoisted
   uniqueness checks (handling aliasing between cells that initially shared a
   heap block).
4. If the remaining loop body has top-level `iv < bound` bounds checks on hoisted
   lengths and is small, version the loop into a fast trap-free arm
   (`limit <= bound_1 && ...`) and a slow exact-semantics arm.
-/

namespace Clever.Flow.CoWHoist

/-- A recognized `uniqueH` sequence inside a loop body. -/
private structure UniqueSite where
  /-- Index range `[startIdx, endIdx)` inside the loop's inner body instructions. -/
  startIdx : Nat
  endIdx   : Nat
  cell     : Addr
  cellBase : LocalId
  h        : LocalId
  len      : LocalId
  rc       : LocalId
  eq       : LocalId
  dst      : LocalId
  insts    : List Inst
  deriving Inhabited

/-- Collect all `alloca` local IDs defined anywhere in `xs`. -/
private partial def collectAllocas (xs : List Inst) (s : Std.HashSet LocalId := {}) :
    Std.HashSet LocalId :=
  -- one set, filled in place: a union per nested body copies the sets again and again
  xs.foldl (fun s i => match i with
    | .alloca d .. => s.insert d
    | .block _ b | .loop _ b => collectAllocas b s
    | .ite _ t e => collectAllocas e (collectAllocas t s)
    | .switch _ _ as d => collectAllocas d (as.foldl (fun s (_, b) => collectAllocas b s) s)
    | _ => s) s

/-- Collect all local IDs written anywhere in `xs`, with counts. -/
private def writeCounts (xs : List Inst) : Std.HashMap LocalId Nat :=
  (writes xs).foldl (fun m d => m.insert d (m.getD d 0 + 1)) {}

/-- Check if an instruction list contains any forbidden control-flow or call/heap op. -/
private partial def hasForbiddenOp (xs : List Inst) : Bool :=
  xs.any fun i => match i with
    | .call .. | .par .. | .halloc .. | .hfree .. | .hrealloc ..
    | .arenaEnter .. | .arenaExit .. | .ret .. | .br .. | .brIf .. => true
    | .block _ b | .loop _ b => hasForbiddenOp b
    | .ite _ t e => hasForbiddenOp t || hasForbiddenOp e
    | .switch _ _ as d => as.any (hasForbiddenOp ·.2) || hasForbiddenOp d
    | _ => false

/-- Check if an instruction list contains any trap. -/
private partial def hasTrap (xs : List Inst) : Bool :=
  xs.any fun i => match i with
    | .trap .. => true
    | .block _ b | .loop _ b => hasTrap b
    | .ite _ t e => hasTrap t || hasTrap e
    | .switch _ _ as d => as.any (hasTrap ·.2) || hasTrap d
    | _ => false

/-- Check if `i` is a pure/read-only instruction (no traps, no writes to memory, no calls/branches). -/
private def isPureOrLoad : Inst → Bool
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .mov ..
  | .dataAddr .. | .addr .. | .load .. | .vload .. | .prim .. | .assume .. => true
  | _ => false

/-- Check if two byte ranges `[o1, o1 + s1)` and `[o2, o2 + s2)` overlap. -/
private def rangesOverlap (o1 s1 o2 s2 : Nat) : Bool :=
  o1 < o2 + s2 && o2 < o1 + s1

/-- Does `base` equal `.local id`? -/
private def addrBaseId? (a : Addr) : Option LocalId :=
  match a.base with | .local id => some id | _ => none

/-- Check if a single instruction writes memory safely with respect to hoisted `sites`.
Allowed memory writes:
1. Payload of a hoisted unique handle (`dst`, `offset >= Heap.offData`).
2. Fixed non-indexed write to a param or alloca that cannot alias any hoisted `cell`.
Also rejects storing any hoisted `dst` handle value into memory. -/
private partial def memWritesSafe (f : Func) (allocas : Std.HashSet LocalId)
    (hoisted : List UniqueSite) (xs : List Inst) : Bool :=
  let dsts := hoisted.map (·.dst)
  let nonAliasBase (q p : LocalId) : Bool :=
    if q == p then false
    else if allocas.contains q || allocas.contains p then true
    else f.params.contains q && f.params.contains p &&
         !f.aliased.contains q && !f.aliased.contains p
  let checkWrite (a : Addr) (sz : Nat) : Bool :=
    match addrBaseId? a with
    | none => false
    | some q =>
      if dsts.contains q then
        a.offset ≥ Heap.offData
      else if a.index.isNone && (allocas.contains q || f.params.contains q) then
        hoisted.all fun u =>
          if q == u.cellBase then !rangesOverlap a.offset sz u.cell.offset 8
          else nonAliasBase q u.cellBase
      else
        false
  let valEscapes (v : Operand) : Bool :=
    match v with
    | .local id => dsts.contains id
    | _ => false
  xs.all fun i => match i with
    | .store w a v => !valEscapes v && checkWrite a w.bytes
    | .vstore l n a v => !valEscapes v && checkWrite a (l.bytes * n)
    | .memcpy a _ sz => checkWrite a sz
    | .memset a _ sz => checkWrite a sz
    | .copyBytes a _ _ =>
      match addrBaseId? a with
      | some q => dsts.contains q && a.offset ≥ Heap.offData
      | none => false
    | .fillBytes a _ _ =>
      match addrBaseId? a with
      | some q => dsts.contains q && a.offset ≥ Heap.offData
      | none => false
    | .block _ b | .loop _ b => memWritesSafe f allocas hoisted b
    | .ite _ t e => memWritesSafe f allocas hoisted t && memWritesSafe f allocas hoisted e
    | .switch _ _ as d =>
      as.all (memWritesSafe f allocas hoisted ·.2) && memWritesSafe f allocas hoisted d
    | _ => true

/-- Check that every use of a hoisted `dst` in `xs` is strictly as the `base` of a
memory load (offset ≥ 8) or memory write (offset ≥ 32). Never escapes or aliases. -/
private partial def dstUsesSafe (dsts : List LocalId) (xs : List Inst) : Bool :=
  let hasDst (o : Operand) : Bool := match o with | .local id => dsts.contains id | _ => false
  let idxClean (a : Addr) : Bool := !(a.index.any hasDst)
  let baseDst (a : Addr) : Bool := hasDst a.base
  xs.all fun i => match i with
    | .load _ _ a | .vload _ _ _ a =>
      idxClean a && (!baseDst a || a.offset ≥ Heap.offLen)
    | .store _ a v | .vstore _ _ a v =>
      !hasDst v && idxClean a && (!baseDst a || a.offset ≥ Heap.offData)
    | .memcpy dst src _ =>
      idxClean dst && idxClean src &&
      (!baseDst dst || dst.offset ≥ Heap.offData) &&
      (!baseDst src || src.offset ≥ Heap.offData)
    | .memset a _ _ =>
      idxClean a && (!baseDst a || a.offset ≥ Heap.offData)
    | .copyBytes dst src n =>
      !hasDst n && idxClean dst && idxClean src &&
      (!baseDst dst || dst.offset ≥ Heap.offData) &&
      (!baseDst src || src.offset ≥ Heap.offData)
    | .fillBytes a b n =>
      !hasDst b && !hasDst n && idxClean a && (!baseDst a || a.offset ≥ Heap.offData)
    | .block _ b | .loop _ b => dstUsesSafe dsts b
    | .ite c t e => !hasDst c && dstUsesSafe dsts t && dstUsesSafe dsts e
    | .switch c _ as d =>
      !hasDst c && as.all (dstUsesSafe dsts ·.2) && dstUsesSafe dsts d
    | _ => !(reads [i]).any dsts.contains

/-- Check whether `slow` is a valid `uniqueH` slow path:
`[call [dst] "clv$buf$reserve" [h, len, esz, mc], (optional eshare), store .w64 cell dst]`. -/
private def matchUniqueSlow (h len dst : LocalId) (cell : Addr) (slow : List Inst) : Bool :=
  match slow with
  | [.call .direct [r] fn [.local h', .local len', .imm .w64 _, .imm .w64 _],
     .store .w64 cell' (.local d')] =>
    fn == Heap.reserveFn && r == dst && d' == dst && h' == h && len' == len && cell' == cell
  | [.call .direct [r] fn [.local h', .local len', .imm .w64 _, .imm .w64 _],
     .call .direct [] eshare [.local d1, .imm .w64 0, .local len2],
     .store .w64 cell' (.local d')] =>
    fn == Heap.reserveFn && eshare.startsWith "clv$eshare$" &&
    r == dst && d1 == dst && d' == dst && h' == h && len' == len && len2 == len && cell' == cell
  | _ => false

/-- Match a 5-instruction `uniqueH` block starting at `idx` in `arr`.
Accepts `load len` and `load rc` in either order. -/
private def matchUniqueAt (arr : Array Inst) (idx : Nat) : Option UniqueSite := do
  guard (idx + 5 ≤ arr.size)
  let i0 := arr[idx]!
  let i1 := arr[idx + 1]!
  let i2 := arr[idx + 2]!
  let i3 := arr[idx + 3]!
  let i4 := arr[idx + 4]!
  let .load h .w64 cell := i0 | none
  let .local cellBase := cell.base | none
  guard (cell.index.isNone && cell.scale == 0)
  let (len, rc) ← match i1, i2 with
    | .load l .w64 a1, .load r .w64 a2 =>
      if a1 == { base := .local h, offset := Heap.offLen } &&
         a2 == { base := .local h, offset := Heap.offRc } then
        some (l, r)
      else if a1 == { base := .local h, offset := Heap.offRc } &&
              a2 == { base := .local h, offset := Heap.offLen } then
        some (r, l)
      else none
    | _, _ => none
  let .bin eq .eq .w64 (.local rc') (.imm .w64 1) := i3 | none
  guard (rc' == rc)
  let .ite (.local eq') [.mov dst (.local h')] slow := i4 | none
  guard (eq' == eq && h' == h)
  guard (matchUniqueSlow h len dst cell slow)
  some {
    startIdx := idx, endIdx := idx + 5, cell, cellBase,
    h, len, rc, eq, dst, insts := [i0, i1, i2, i3, i4]
  }

/-- Check whether an instruction is a pure payload store to one of `dsts`. -/
private def isHoistedPayloadStore (dsts : List LocalId) : Inst → Bool
  | .store _ a _ | .vstore _ _ a _ | .memcpy a .. | .memset a .. =>
    match addrBaseId? a with
    | some q => dsts.contains q && a.offset ≥ Heap.offData
    | none => false
  | _ => false

/-- State for allocating fresh locals, fresh labels, and copying `loadBounds`. -/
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
  pure s!"{pfx}_cow{n}"

private def localTy? (id : LocalId) : M (Option VTy) := do
  let s ← get
  return (s.locals.find? (·.id == id)).map (·.ty)

private def isMutable (id : LocalId) : M Bool := do
  let s ← get
  return (s.locals.find? (·.id == id)).any (·.mutable)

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

private partial def isWrittenFixedIn (dsts : List LocalId) (base : LocalId) (off sz : Nat)
    (xs : List Inst) : Bool :=
  xs.any fun i => match i with
    | .store w a _ =>
      match addrBaseId? a with
      | some q =>
        if dsts.contains q then false
        else if q == base && a.index.isNone then rangesOverlap a.offset w.bytes off sz
        else true
      | none => true
    | .vstore l n a _ =>
      match addrBaseId? a with
      | some q =>
        if dsts.contains q then false
        else if q == base && a.index.isNone then rangesOverlap a.offset (l.bytes * n) off sz
        else true
      | none => true
    | .memcpy a _ n | .memset a _ n =>
      match addrBaseId? a with
      | some q =>
        if dsts.contains q then false
        else if q == base && a.index.isNone then rangesOverlap a.offset n off sz
        else true
      | none => true
    | .copyBytes a .. | .fillBytes a .. =>
      match addrBaseId? a with
      | some q => !dsts.contains q
      | none => true
    | .block _ b | .loop _ b => isWrittenFixedIn dsts base off sz b
    | .ite _ t e => isWrittenFixedIn dsts base off sz t || isWrittenFixedIn dsts base off sz e
    | .switch _ _ as d =>
      as.any (isWrittenFixedIn dsts base off sz ·.2) || isWrittenFixedIn dsts base off sz d
    | _ => false

private def cloneInsts (iv : LocalId) (keepLocals : Std.HashSet LocalId)
    (labelPfx : String) (xs : List Inst) : M (List Inst) := do
  let ws := (writes xs).eraseDups
  let mut idMap : Std.HashMap LocalId LocalId := {}
  let s0 ← get
  let mut lbMap : Std.HashMap LocalId Nat := {}
  for (id, hi) in s0.loadBounds do
    lbMap := lbMap.insert id hi
  for w in ws do
    if w != iv && !keepLocals.contains w then
      let some l := s0.locals.find? (·.id == w) | continue
      -- a slot keeps its name: its value enters the loop, goes around it and leaves it
      if l.mutable then continue
      let nid ← freshLocal l.ty l.name false
      idMap := idMap.insert w nid
      if let some hi := lbMap.get? w then
        modify fun st => { st with loadBounds := st.loadBounds.push (nid, hi) }
  return renameInsts (fun id => idMap.getD id id) (fun l => s!"{labelPfx}_{l}") xs

/-- Instruction cost estimate for deciding whether to version a loop. -/
private partial def bodyCost (xs : List Inst) : Nat :=
  xs.foldl (fun n i => n + match i with
    | .block _ b | .loop _ b => 1 + bodyCost b
    | .ite _ t e => 1 + bodyCost t + bodyCost e
    | .switch _ _ as d => 1 + as.foldl (fun acc a => acc + bodyCost a.2) 0 + bodyCost d
    | _ => 1) 0

/-- Try to hoist CoW checks out of `block exit [loop back zs]`.
Returns `some newInsts` replacing the `block` if hoisting succeeds. -/
private def hoistLoop? (f : Func) (allocas : Std.HashSet LocalId) (outsideReads : Std.HashSet LocalId)
    (exit back : String) (zs : List Inst) : M (Option (List Inst)) := do
  if zs.length < 9 then return none
  -- 1. Match counted loop header (`uge iv limit; brIf test exit`) and latch (`iv = iv + 1; br back`)
  let [.bin test .uge .w64 (.local iv) limit, .brIf (.local cond) out] := zs.take 2 | return none
  if cond != test || out != exit then return none
  let tail2 := zs.drop (zs.length - 2)
  let [.bin iv' .add .w64 (.local iv'') (.imm .w64 1), .br toBack] := tail2 | return none
  if iv' != iv || iv'' != iv || toBack != back then return none
  let inner := (zs.drop 2).take (zs.length - 4)
  -- `limit` must be invariant and distinct from `iv`; `iv` written only at latch
  let innerWrites := writeCounts inner
  if innerWrites.contains iv then return none
  match limit with
  | .local lid => if lid == iv || innerWrites.contains lid then return none
  | .imm .. => pure ()
  -- 2. Scan the top-level prefix of `inner` for unconditional `uniqueH` sites
  --    before any trap, non-uniqueH call, branch, or non-payload store.
  let arr := inner.toArray
  let mut sites : Array UniqueSite := #[]
  let mut idx := 0
  while idx < arr.size do
    if let some u := matchUniqueAt arr idx then
      if (allocas.contains u.cellBase || f.params.contains u.cellBase) &&
         !innerWrites.contains u.cellBase && u.cellBase != iv then
        sites := sites.push u
        idx := u.endIdx
        continue
    let inst := arr[idx]!
    let curDsts := sites.toList.map (·.dst)
    if isPureOrLoad inst || isHoistedPayloadStore curDsts inst then
      idx := idx + 1
    else
      break
  if sites.isEmpty then return none
  let siteList := sites.toList
  -- 3. Partition `inner` into hoisted `uniqueH` instructions and remaining instructions
  let isInSite (k : Nat) : Bool := siteList.any fun u => u.startIdx ≤ k && k < u.endIdx
  let mut remArr : Array Inst := #[]
  for k in [:arr.size] do
    if !isInSite k then remArr := remArr.push arr[k]!
  let rem := remArr.toList
  -- 4. Verify safety on the remaining loop body
  if hasForbiddenOp rem then return none
  if !memWritesSafe f allocas siteList rem then return none
  let dsts := siteList.map (·.dst)
  if !dstUsesSafe dsts rem then return none
  let remWrites := writeCounts rem
  let remReads := (reads rem).foldl (fun s x => s.insert x) ({} : Std.HashSet LocalId)
  -- Check hoisted temporaries are not overwritten in `rem`, not read outside loop,
  -- and internal `h`/`rc`/`eq` are not read in `rem`
  for u in siteList do
    if remWrites.contains u.dst || remWrites.contains u.h || remWrites.contains u.len ||
       remWrites.contains u.rc || remWrites.contains u.eq then
      return none
    if remReads.contains u.h || remReads.contains u.rc || remReads.contains u.eq then
      return none
    if outsideReads.contains u.dst || outsideReads.contains u.h || outsideReads.contains u.len ||
       outsideReads.contains u.rc || outsideReads.contains u.eq then
      return none
    -- `dst` must be distinct across hoisted sites (or write count must stay valid)
    if (siteList.filter (·.dst == u.dst)).length > 1 then return none
  -- 5. Build preheader: all hoisted `uniqueH` checks, then reload handles if multiple sites
  let mut pre : Array Inst := #[]
  for u in siteList do
    pre := pre ++ u.insts.toArray
  if siteList.length > 1 then
    -- Aliasing guard: if two cells aliased, ensure every hoisted `dst` reflects final `*cell`
    for u in siteList do
      pre := pre.push (.load u.dst .w64 u.cell)
  -- 6. Forward in-loop loads of hoisted cells (`load x .w64 u.cell` -> `mov x (.local u.dst)`),
  --    and hoist top-level invariant read-only cell handles and lengths into preheader AFTER CoW checks.
  -- First, check which `(base, offset)` fixed slots are NEVER written in `rem`
  let isWrittenFixed (base : LocalId) (off : Nat) (sz : Nat) : Bool :=
    isWrittenFixedIn dsts base off sz rem
  let mut hoistedHandles : Std.HashSet LocalId := dsts.foldl (·.insert ·) {}
  let mut hoistedLens : Std.HashSet LocalId := siteList.foldl (fun s u => s.insert u.len) {}
  let mut loopBody : Array Inst := #[]
  -- Map `cell -> dst` for hoisted cells
  let findHoistedCell (a : Addr) : Option LocalId :=
    (siteList.find? (fun u => u.cell == a)).map (·.dst)
  -- Track aliases from forwarded cell loads (`x := dst`)
  let mut handleAlias : Std.HashMap LocalId LocalId := {}
  let resolveH (id : LocalId) : LocalId := handleAlias.getD id id
  for inst in rem do
    match inst with
    | .load d .w64 a =>
      if remWrites.getD d 0 == 1 && !outsideReads.contains d && !(← isMutable d) then
        if let some dst := findHoistedCell a then
          -- Cell was just made unique in preheader and is never overwritten in the loop
          pre := pre.push (.mov d (.local dst))
          hoistedHandles := hoistedHandles.insert d
          handleAlias := handleAlias.insert d dst
          continue
        -- Invariant handle load from a non-written param/alloca cell (e.g. `s.a` or `a` in `mbCopy`)
        if let some p := addrBaseId? a then
          if a.index.isNone && a.scale == 0 &&
             (f.params.contains p || allocas.contains p) &&
             !innerWrites.contains p && p != iv &&
             -- (an address of unsafe code is in `aliased`: it need not be valid before the
             -- checks the body makes first)
             !f.aliased.contains p &&
             !isWrittenFixed p a.offset 8 then
            if (← localTy? d) == some .ptr then
              pre := pre.push inst
              hoistedHandles := hoistedHandles.insert d
              continue
        -- Invariant length load from a hoisted handle (`offset == 8`)
        if let some h := addrBaseId? a then
          let h' := resolveH h
          -- only `Lower.lenOf` gives a word at `offLen` this bound: the block is a `Buf`'s
          if a.index.isNone && a.scale == 0 && a.offset == Heap.offLen &&
             (dsts.contains h' || (← get).loadBounds.contains (d, Heap.maxCap)) &&
             hoistedHandles.contains h' then
            pre := pre.push (.load d .w64 { a with base := .local h' })
            hoistedLens := hoistedLens.insert d
            continue
      loopBody := loopBody.push inst
    | _ => loopBody := loopBody.push inst
  -- 7. Check for hoistable top-level `iv < bound` bounds checks for loop versioning
  --    (only if loop body is small and has at least one such check)
  let lbArr := loopBody
  let readCounts := (reads lbArr.toList).foldl (fun m x => m.insert x (m.getD x 0 + 1))
    ({} : Std.HashMap LocalId Nat)
  let mut guardIndices : Std.HashSet Nat := {}
  let mut checkedBounds : Array LocalId := #[]
  let mut gi := 0
  while gi + 1 < lbArr.size do
    match lbArr[gi]!, lbArr[gi + 1]! with
    | .bin c .uge .w64 (.local idxId) (.local bnd),
      .ite (.local c') [.trap .outOfBounds _] [] =>
      if idxId == iv && c' == c && hoistedLens.contains bnd &&
         readCounts.getD c 0 == 1 && remWrites.getD c 0 == 1 &&
         !outsideReads.contains c && !(← isMutable c) then
        guardIndices := (guardIndices.insert gi).insert (gi + 1)
        if !checkedBounds.contains bnd then
          checkedBounds := checkedBounds.push bnd
        gi := gi + 2
        continue
    | _, _ => pure ()
    gi := gi + 1
  -- 8. Emit guarded preheader + loop (versioned if bounds checks were found and body is small)
  let enterCond ← freshLocal (.bv .w1) "cow_enter"
  let header := zs.take 2
  let latch := tail2
  let slowLoop := Inst.block exit [.loop back (header ++ loopBody.toList ++ latch)]
  let loopPart : List Inst ←
    if !checkedBounds.isEmpty && bodyCost loopBody.toList ≤ 120 then
      -- Build `allOk = (limit <= bnd_0) && (limit <= bnd_1) && ...`
      let mut condInsts : Array Inst := #[]
      let mut allOk : Option LocalId := none
      for bnd in checkedBounds do
        let ok ← freshLocal (.bv .w1) "cow_bok"
        condInsts := condInsts.push (.bin ok .ule .w64 limit (.local bnd))
        match allOk with
        | none => allOk := some ok
        | some prev =>
          let comb ← freshLocal (.bv .w1) "cow_allok"
          condInsts := condInsts.push (.bin comb .and .w1 (.local prev) (.local ok))
          allOk := some comb
      -- Build fast loop body without the hoisted bounds checks, with fresh locals & labels
      let mut fastInner : Array Inst := #[]
      for k in [:lbArr.size] do
        if !guardIndices.contains k then fastInner := fastInner.push lbArr[k]!
      let keepSet : Std.HashSet LocalId :=
        hoistedHandles.union hoistedLens
      let fastPfx ← freshLabel "fast"
      let fastLoopInsts ← cloneInsts iv keepSet fastPfx
        [.block exit [.loop back (header ++ fastInner.toList ++ latch)]]
      pure (condInsts.toList ++ [.ite (.local allOk.get!) fastLoopInsts [slowLoop]])
    else
      pure [slowLoop]
  modify fun st => { st with changed := true }
  return some [
    .bin enterCond .ult .w64 (.local iv) limit,
    .ite (.local enterCond) (pre.toList ++ loopPart) []
  ]

/-- Walk `xs` recursively, hoisting CoW checks from any eligible counted loop. -/
private partial def walkBody (f : Func) (allocas : Std.HashSet LocalId)
    (afterReads : Std.HashSet LocalId) (xs : List Inst) : M (List Inst) := do
  -- Precompute reads in suffixes so we know what is read after each instruction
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
      -- First optimize any nested loops inside `zs`
      let zs' ← walkBody f allocas after zs
      if let some hoisted ← hoistLoop? f allocas after exit back zs' then
        out := out ++ hoisted.toArray
      else
        out := out.push (.block exit [.loop back zs'])
    | .block l b =>
      out := out.push (.block l (← walkBody f allocas after b))
    | .loop l b =>
      out := out.push (.loop l (← walkBody f allocas after b))
    | .ite c t e =>
      let t' ← walkBody f allocas after t
      let e' ← walkBody f allocas after e
      out := out.push (.ite c t' e')
    | .switch c w as d =>
      let as' ← as.mapM fun (ks, b) => do pure (ks, ← walkBody f allocas after b)
      let d' ← walkBody f allocas after d
      out := out.push (.switch c w as' d')
    | other =>
      out := out.push other
  return out.toList

/-- Run CoW uniqueness hoisting on a single Flow function. Returns `(f', changed)`. -/
def runFunc (f : Func) : Func × Bool :=
  -- Quick check: if the function never calls `clv$buf$reserve`, skip immediately
  if !(callees f.body).contains Heap.reserveFn then
    (f, false)
  else
    let allocas := collectAllocas f.body
    let (body, st) := (walkBody f allocas {} f.body).run {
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

end Clever.Flow.CoWHoist
