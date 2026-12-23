import Clever.Flow.IR
import Clever.Flow.Heap
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Flow.ByteLoop — Early-exit byte find / equality SIMD vectorizer (PERF-CG-07)

Recognizes proven-in-bounds (trap-free) byte scan loops:
1. Byte find: `for i in start until limit { if (b[i] == c) return i }`
   (and `!=`, or returning an invariant value such as `true`).
2. Byte equality: `for i in start until limit { if (a[i] != b[i]) return false }`
   (and `==`, or returning `i`).

Rewrites each into a 16-byte SIMD vector block scan using existing `Prim/Vec`
operations (`vload`, `splat`, `eq`/`xor`, `anyNonZero`, `laneMask`, `ctz`)
followed by the original scalar loop for the 0..15 byte tail.

**No read out of bounds.** A block reads bytes the original loop may never reach (it returns
at the first hit), so that its loads were trap-free says nothing about them: a loop of unsafe
code over a zero-terminated string is bounded by its terminator, not by `limit`. The vector
loop therefore runs only where the preheader itself shows `limit <= length` for every buffer
(`Extents.within`): the elements of a slice or array parameter, of a stack array, or of a
`Buf` block, recognized by the load of its length. Any other base stays scalar.

**Constant-time safety:** Strictly skipped for functions in `Module.secretFns`
or functions with any `secretParams`.
-/

namespace Clever.Flow.ByteLoop

/-- What is known of the storage behind a function's pointers. -/
structure Extents where
  /-- Byte slices and arrays: parameter or `alloca` ↦ length. -/
  bytes   : Std.HashMap LocalId Operand := {}
  /-- Addresses of `Buf` blocks: the function loads their length. -/
  handles : Std.HashSet LocalId := {}

/-- The storage of `f`'s pointers. Only `Lower.lenOf` gives a loaded word the bound
`Heap.maxCap`, so such a load at `offLen` names a `Buf`'s block. -/
partial def Extents.of (f : Func) : Extents := go f.body
    { bytes := f.extents.foldl (fun m (p, n, stride) => match n with
        | .imm _ k => m.insert p (.imm .w64 (k * stride))
        | n => if stride == 1 then m.insert p n else m) {} }
where
  bounds : Std.HashMap LocalId Nat := Std.HashMap.ofList f.loadBounds
  go (xs : List Inst) (x : Extents) : Extents := xs.foldl (fun x i => match i with
    | .alloca d n _ => { x with bytes := x.bytes.insert d (.imm .w64 n) }
    | .load d .w64 { base := .local h, index := none, offset, .. } =>
      if offset == Heap.offLen && bounds.get? d == some Heap.maxCap then
        { x with handles := x.handles.insert h }
      else x
    | .block _ b | .loop _ b => go b x
    | .ite _ t e => go e (go t x)
    | .switch _ _ as d => go d (as.foldl (fun x a => go a.2 x) x)
    | _ => x) x

private structure Ctx where
  extents   : Extents
  loadBounds : Array (LocalId × Nat)
  locals    : Array Local
  nextId    : LocalId
  nextLabel : Nat := 0
  changed   : Bool := false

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
  pure s!"{pfx}_vec{n}"

/-- Check that `o` is invariant (an immediate or a local not equal to `iv` and not in `ws`). -/
private def isInvariant (iv : LocalId) (ws : Std.HashSet LocalId) : Operand → Bool
  | .imm .. => true
  | .local id => id != iv && !ws.contains id

/-- Code and conditions (all must hold) that show `limit <= length` for the bytes at `a`, whose
index runs below `limit`; `none`: nothing shows it. -/
private def within? (limit : Operand) (a : Addr) : M (Option (List Inst × List LocalId)) := do
  let .local b := a.base | return none
  let x := (← get).extents
  let below (pre : List Inst) (len : Operand) : M (Option (List Inst × List LocalId)) := do
    match limit, len with
    | .imm _ l, .imm _ n => return if l ≤ n then some (pre, []) else none
    | _, _ =>
      if limit == len then return some (pre, [])
      let ok ← freshLocal (.bv .w1) "bl_in"
      return some (pre ++ [.bin ok .ule .w64 limit len], [ok])
  if a.offset == Heap.offData && x.handles.contains b then
    -- read again here: the block may have shrunk since the program read it
    let len ← freshLocal (.bv .w64) "bl_len"
    modify fun s => { s with loadBounds := s.loadBounds.push (len, Heap.maxCap) }
    return ← below [.load len .w64 { base := a.base, offset := Heap.offLen }] (.local len)
  if a.offset == 0 then
    if let some len := x.bytes.get? b then return ← below [] len
  return none

/-- `vec` in front of `rest`, run only when the conditions `ins` show hold. -/
private def guarded (ins : List (List Inst × List LocalId)) (vec : List Inst) : List Inst :=
  (ins.flatMap (·.1)) ++ (ins.flatMap (·.2)).foldr (fun c b => [.ite (.local c) b []]) vec

/-- Check that `off` is a valid byte-slice (0) or `Buf<U8>` (32) base offset. -/
private def validByteOff (off : Nat) : Bool := off == 0 || off == Heap.offData

/-- Match early-exit byte find loop:
```
bin test .uge .w64 (.local iv) limit
brIf (.local test) exit
load x .w8 { base := b, index := some (.local iv), scale := 1, offset := off }
bin cmp (.eq|.ne) .w8 (.local x) target     (or target, .local x)
ite (.local cmp) [ret [retVal]] []
bin iv .add .w64 (.local iv) (.imm .w64 1)
br back
```
-/
private def matchFindByte? (exit back : String) (zs : List Inst) :
    M (Option (List Inst)) := do
  let [i0, i1, i2, i3, i4, i5, i6] := zs | return none
  let .bin test .uge .w64 (.local iv) limit := i0 | return none
  let .brIf (.local test') out := i1 | return none
  if test' != test || out != exit then return none
  let .load x .w8 addr := i2 | return none
  if addr.index != some (.local iv) || addr.scale != 1 || !validByteOff addr.offset then
    return none
  let .bin cmp op .w8 a b := i3 | return none
  if op != .eq && op != .ne then return none
  let target ←
    if a == .local x then pure b
    else if b == .local x then pure a
    else return none
  let .ite (.local cmp') [.ret [retVal]] [] := i4 | return none
  if cmp' != cmp then return none
  let .bin iv1 .add .w64 (.local iv2) (.imm .w64 1) := i5 | return none
  let .br back' := i6 | return none
  if iv1 != iv || iv2 != iv || back' != back then return none
  let ws : Std.HashSet LocalId := [test, x, cmp, iv].foldl (·.insert ·) {}
  if !isInvariant iv ws limit || !isInvariant iv ws addr.base || !isInvariant iv ws target then
    return none
  let retIsIv := retVal == .local iv
  if !retIsIv && !isInvariant iv ws retVal then return none
  let some inB ← within? limit addr | return none
  -- Build 16-byte SIMD scan loop before scalar tail
  let hasRem ← freshLocal (.bv .w1) "bl_rem_ok"
  let rem0 ← freshLocal (.bv .w64) "bl_rem"
  let has16 ← freshLocal (.bv .w1) "bl_has16"
  let vecLimit ← freshLocal (.bv .w64) "bl_vlim"
  let needle ← freshLocal (.vec .w8 16) "bl_needle"
  let done ← freshLocal (.bv .w1) "bl_done"
  let chunk ← freshLocal (.vec .w8 16) "bl_chunk"
  let eqv ← freshLocal (.vec .w8 16) "bl_eq"
  let hit ← freshLocal (.bv .w1) "bl_hit"
  let vecExit ← freshLabel s!"{exit}_find"
  let vecBack ← freshLabel s!"{back}_find"
  let (matchVec, cmpInsts) : LocalId × List Inst ←
    if op == .eq then
      pure (eqv, [.prim [eqv] (.vec (.bin .eq .w8 16)) [.local chunk, .local needle]])
    else
      let neqv ← freshLocal (.vec .w8 16) "bl_neq"
      pure (neqv, [
        .prim [eqv] (.vec (.bin .eq .w8 16)) [.local chunk, .local needle],
        .prim [neqv] (.vec (.not .w8 16)) [.local eqv]
      ])
  let hitBody : List Inst ←
    if retIsIv then
      let mask ← freshLocal (.bv .w64) "bl_mask"
      let tz ← freshLocal (.bv .w64) "bl_tz"
      let found ← freshLocal (.bv .w64) "bl_found"
      pure [
        .prim [mask] (.vec (.reduce .mask .w8 16)) [.local matchVec],
        .prim [tz] (.scalar (.ctz .w64)) [.local mask],
        .bin found .add .w64 (.local iv) (.local tz),
        .ret [.local found]
      ]
    else
      pure [.ret [retVal]]
  let vecLoop : Inst := .block vecExit [
    .loop vecBack (
      [.bin done .ugt .w64 (.local iv) (.local vecLimit),
       .brIf (.local done) vecExit,
       .vload chunk .w8 16 { base := addr.base, index := some (.local iv), scale := 1, offset := addr.offset }] ++
      cmpInsts ++
      [.prim [hit] (.vec (.reduce .any .w8 16)) [.local matchVec],
       .ite (.local hit) hitBody [],
       .bin iv .add .w64 (.local iv) (.imm .w64 16),
       .br vecBack])
  ]
  modify fun st => { st with changed := true }
  return some [
    .bin hasRem .ult .w64 (.local iv) limit,
    .ite (.local hasRem) (guarded [inB] [
      .bin rem0 .sub .w64 limit (.local iv),
      .bin has16 .uge .w64 (.local rem0) (.imm .w64 16),
      .ite (.local has16) [
        .bin vecLimit .sub .w64 limit (.imm .w64 16),
        .prim [needle] (.vec (.splat .w8 16)) [target],
        vecLoop
      ] []
    ]) [],
    .block exit [.loop back zs]
  ]

/-- Match early-exit byte equality/inequality loop:
```
bin test .uge .w64 (.local iv) limit
brIf (.local test) exit
load x .w8 { base := a, index := some (.local iv), scale := 1, offset := offA }
load y .w8 { base := b, index := some (.local iv), scale := 1, offset := offB }
bin cmp (.ne|.eq) .w8 (.local x) (.local y)
ite (.local cmp) [ret [retVal]] []
bin iv .add .w64 (.local iv) (.imm .w64 1)
br back
```
-/
private def matchEqBytes? (exit back : String) (zs : List Inst) :
    M (Option (List Inst)) := do
  let [i0, i1, i2, i3, i4, i5, i6, i7] := zs | return none
  let .bin test .uge .w64 (.local iv) limit := i0 | return none
  let .brIf (.local test') out := i1 | return none
  if test' != test || out != exit then return none
  let .load x .w8 addrA := i2 | return none
  let .load y .w8 addrB := i3 | return none
  if addrA.index != some (.local iv) || addrA.scale != 1 || !validByteOff addrA.offset then
    return none
  if addrB.index != some (.local iv) || addrB.scale != 1 || !validByteOff addrB.offset then
    return none
  let .bin cmp op .w8 c1 c2 := i4 | return none
  if op != .ne && op != .eq then return none
  if !((c1 == .local x && c2 == .local y) || (c1 == .local y && c2 == .local x)) then
    return none
  let .ite (.local cmp') [.ret [retVal]] [] := i5 | return none
  if cmp' != cmp then return none
  let .bin iv1 .add .w64 (.local iv2) (.imm .w64 1) := i6 | return none
  let .br back' := i7 | return none
  if iv1 != iv || iv2 != iv || back' != back then return none
  let ws : Std.HashSet LocalId := [test, x, y, cmp, iv].foldl (·.insert ·) {}
  if !isInvariant iv ws limit || !isInvariant iv ws addrA.base || !isInvariant iv ws addrB.base then
    return none
  let retIsIv := retVal == .local iv
  if !retIsIv && !isInvariant iv ws retVal then return none
  let some inA ← within? limit addrA | return none
  let some inB ← within? limit addrB | return none
  -- Build 16-byte SIMD compare loop before scalar tail
  let hasRem ← freshLocal (.bv .w1) "be_rem_ok"
  let rem0 ← freshLocal (.bv .w64) "be_rem"
  let has16 ← freshLocal (.bv .w1) "be_has16"
  let vecLimit ← freshLocal (.bv .w64) "be_vlim"
  let done ← freshLocal (.bv .w1) "be_done"
  let va ← freshLocal (.vec .w8 16) "be_va"
  let vb ← freshLocal (.vec .w8 16) "be_vb"
  let cmpv ← freshLocal (.vec .w8 16) "be_cmp"
  let hit ← freshLocal (.bv .w1) "be_hit"
  let vecExit ← freshLabel s!"{exit}_eq"
  let vecBack ← freshLabel s!"{back}_eq"
  -- For `!=`: `xor(va, vb)` is non-zero iff any byte differs (fast 1-op compare!)
  -- For `==`: `eq(va, vb)` is 0xFF where bytes match
  let cmpInst : Inst :=
    if op == .ne then .prim [cmpv] (.vec (.bin .xor .w8 16)) [.local va, .local vb]
    else .prim [cmpv] (.vec (.bin .eq .w8 16)) [.local va, .local vb]
  let hitBody : List Inst ←
    if retIsIv then
      -- Break directly to the scalar tail starting at `iv` (<= 16 bytes to pinpoint exact index)
      pure [.br vecExit]
    else
      pure [.ret [retVal]]
  let vecLoop : Inst := .block vecExit [
    .loop vecBack [
      .bin done .ugt .w64 (.local iv) (.local vecLimit),
      .brIf (.local done) vecExit,
      .vload va .w8 16 { base := addrA.base, index := some (.local iv), scale := 1, offset := addrA.offset },
      .vload vb .w8 16 { base := addrB.base, index := some (.local iv), scale := 1, offset := addrB.offset },
      cmpInst,
      .prim [hit] (.vec (.reduce .any .w8 16)) [.local cmpv],
      .ite (.local hit) hitBody [],
      .bin iv .add .w64 (.local iv) (.imm .w64 16),
      .br vecBack
    ]
  ]
  modify fun st => { st with changed := true }
  return some [
    .bin hasRem .ult .w64 (.local iv) limit,
    .ite (.local hasRem) (guarded [inA, inB] [
      .bin rem0 .sub .w64 limit (.local iv),
      .bin has16 .uge .w64 (.local rem0) (.imm .w64 16),
      .ite (.local has16) [
        .bin vecLimit .sub .w64 limit (.imm .w64 16),
        vecLoop
      ] []
    ]) [],
    .block exit [.loop back zs]
  ]

private partial def walkBody (xs : List Inst) : M (List Inst) := do
  let mut out : Array Inst := #[]
  for inst in xs do
    match inst with
    | .block exit [.loop back zs] =>
      let zs' ← walkBody zs
      if let some v ← matchFindByte? exit back zs' then
        out := out ++ v.toArray
      else if let some v ← matchEqBytes? exit back zs' then
        out := out ++ v.toArray
      else
        out := out.push (.block exit [.loop back zs'])
    | .block l b => out := out.push (.block l (← walkBody b))
    | .loop l b => out := out.push (.loop l (← walkBody b))
    | .ite c t e => out := out.push (.ite c (← walkBody t) (← walkBody e))
    | .switch c w as d =>
      let as' ← as.mapM fun (ks, b) => do pure (ks, ← walkBody b)
      out := out.push (.switch c w as' (← walkBody d))
    | other => out := out.push other
  return out.toList

/-- Vectorize early-exit byte find / equality loops in `f`.
Strictly skips functions handling secret data (`isSecret`) or GPU kernels. -/
def runFunc (isSecret : Bool) (f : Func) : Func × Bool :=
  if isSecret || !f.secretParams.isEmpty || f.name.startsWith "gpu$" || f.results.isEmpty then
    (f, false)
  else
    let (body, st) := (walkBody f.body).run {
      locals := f.locals.toArray
      nextId := f.nextLocalId
      extents := Extents.of f
      loadBounds := f.loadBounds.toArray
    }
    if !st.changed then (f, false)
    else ({ f with body, locals := st.locals.toList, loadBounds := st.loadBounds.toList }, true)

end Clever.Flow.ByteLoop
