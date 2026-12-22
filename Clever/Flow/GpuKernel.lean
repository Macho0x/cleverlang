import Clever.Flow.Lower
import Clever.Prim.GpuHw
import Clever.Flow.Unswitch

/-!
# Clever.Flow.GpuKernel — outlining `par(gpu) for` bodies (SPEC-v1 §10.5)

A `par(gpu) for` is, on every target, the sequential chunk loop of §3.3: Lower emits

```
block exit [ loop lp [
  c := uge i count ; brIf c exit
  p_1 := base_1 + i * stride_1 ; ... ; p_n := base_n + i * stride_n
  BODY
  i := i + 1 ; br lp ] ]
```

and reports the labels in `Lower.Notes.gpuLoops`. Only the Metal path (`clever metal`)
treats the loop differently. `extract`, run on the module straight out of Lower (before
`Optimize`, so the shape above is still there), does for each such loop:

1. **checks the rules of §10.2 on the Flow** (they make the iterations independent):
   `BODY` writes no local that exists outside it, reads outside locals only as by-value
   scalars, leaves only by falling off its end or by a trap, and uses no memory of the
   enclosing function except through the chunk pointers;
2. builds the **kernel function** `gpu$K$f(i, p_1, ..., p_n, captures...)` whose body is
   `BODY` (with the stack buffers and constant pointers `BODY` uses), plus a module holding
   it and everything it calls;
3. **checks the kernel profile** on that module (`checkProfile`);
4. replaces the loop in the host function by one call of the import
   `clever_metal_f_kK(count, base_1, ..., base_n, captures...)`, the launch stub that
   `Backend.Metal` prints.

The interpreter, C, wasm and the Lean model never see any of this: for them the program is
the sequential loop, which is the meaning of the construct. That the GPU run equals it
rests on the checks here (tested, not proven) and on the trusted Metal stack.

An iteration that traps makes the whole launch trap (§10.3); memory written by other
iterations is unspecified then (§1.2 rule 1).

Errors are `line:col: par(gpu): ...` at the loop's position.

Owner: Metal.
-/

namespace Clever.Flow.GpuKernel

open Clever (Pos)

/-- An outlined `par(gpu) for` body. -/
structure Kernel where
  /-- C symbol of the launch stub (the host module imports it) and name of the MSL kernel. -/
  name     : String
  /-- The Flow function of `module` that runs one iteration:
  `entry(i : bv 64, chunk pointers..., captures...)`. -/
  entry    : String
  /-- `entry` and everything it calls, with the module's data segments. Not legalized. -/
  module   : Module
  /-- Bytes per chunk of each source. -/
  strides  : List Nat
  /-- Is each source written (`&mut` chunks)? -/
  writable : List Bool
  /-- Read-only captured memory (SPEC-v3 §5.3): bytes per unit of each captured buffer.
  The entry takes their pointers after the chunk pointers; the launch stub takes each as
  a pointer and a unit count. -/
  capBufs  : List Nat := []
  /-- Source names of the captured buffers, in the order of `capBufs`. -/
  capNames : List String := []
  /-- Widths of the captured scalars, in the order of the entry's parameters. -/
  caps     : List W
  pos      : Pos
  /-- The function the loop was written in. -/
  host     : String
  /-- What the error messages name: `par(gpu)` or `kernel fun f` (SPEC-v3 §5.2). -/
  what     : String := "par(gpu)"
  /-- GPU threads per iteration: 32 (one warp) when the body runs a warp reduction or update
  on the CUDA path (`Flow.GpuWarp`), else 1. -/
  lanes    : Nat := 1
  /-- Functions whose writes into the iteration's chunks every lane makes for itself (the
  workers of warp updates, `Flow.GpuWarp`); elsewhere lane 0 alone writes them. -/
  laneWriters : List String := []
  deriving Repr, Inhabited

/-- The host module (loops replaced by launch-stub calls) and the kernels. -/
structure Result where
  host    : Module
  kernels : List Kernel
  deriving Repr, Inhabited

/-! ## Does a program use `par(gpu) for`? -/

mutual
partial def stmtsHaveGpu (ss : List Core.Stmt) : Bool := ss.any fun
  | .forChunks _ par _ _ body => par == .gpu || stmtsHaveGpu body
  | .forRange _ _ _ lo hi body => exprHasGpu lo || exprHasGpu hi || stmtsHaveGpu body
  | .while _ c m body => exprHasGpu c || m.any exprHasGpu || stmtsHaveGpu body
  | .brk _ => false
  | .let _ _ _ _ e | .assign _ _ e | .ret _ e | .expr _ e | .letTuple _ _ e => exprHasGpu e

partial def exprHasGpu : Core.Expr → Bool
  | .block _ ss r => stmtsHaveGpu ss || exprHasGpu r
  | .ite _ c t e => exprHasGpu c || exprHasGpu t || exprHasGpu e
  | .unary _ _ a | .cast _ _ a | .field _ a .. | .arrayRepeat _ a _ => exprHasGpu a
  | .binary _ _ _ a b | .index _ _ a b _ => exprHasGpu a || exprHasGpu b
  | .intrinsic _ _ es | .record _ _ es | .arrayLit _ es | .prim _ _ es | .tuple _ es =>
    es.any exprHasGpu
  | .sliceOp _ _ _ _ es _ => es.any exprHasGpu
  | .construct _ _ es => es.any exprHasGpu
  | .cases _ s arms d => exprHasGpu s || arms.any (exprHasGpu ·.body) || (d.map exprHasGpu).getD false
  | .variantField _ x _ _ => exprHasGpu x
  | .call _ _ _ args => args.any fun
    | .val e | .refTemp e => exprHasGpu e
    | _ => false
  | _ => false
end

/-- Does any function body contain a `par(gpu) for`? -/
def programHasGpu (p : Core.Program) : Bool :=
  p.funcs.any fun f => (f.body.map exprHasGpu).getD false

/-! ## Reads and writes of locals -/

def opLocals : Operand → List LocalId
  | .local id => [id]
  | .imm .. => []

def addrLocals (a : Addr) : List LocalId := opLocals a.base ++ (a.index.map opLocals).getD []

/-- `(locals read, locals written)` by a list of instructions. -/
partial def usesDefs (is : List Inst) : List LocalId × List LocalId :=
  is.foldl (fun (r, w) i =>
    let (r', w') : List LocalId × List LocalId := match i with
      | .bin d _ _ a b => (opLocals a ++ opLocals b, [d])
      | .not d _ a | .zext d _ _ a | .trunc d _ _ a | .sext d _ _ a => (opLocals a, [d])
      | .select d _ c a b => (opLocals c ++ opLocals a ++ opLocals b, [d])
      | .mov d s => (opLocals s, [d])
      | .alloca d _ _ | .dataAddr d _ => ([], [d])
      | .addr d a | .load d _ a => (addrLocals a, [d])
      | .store _ a v => (addrLocals a ++ opLocals v, [])
      | .memcpy d s _ => (addrLocals d ++ addrLocals s, [])
      | .memset d _ _ => (addrLocals d, [])
      | .prim ds _ as_ => (as_.flatMap opLocals, ds)
      | .vload d _ _ a => (addrLocals a, [d])
      | .vstore _ _ a v => (addrLocals a ++ opLocals v, [])
      | .assume c _ => (opLocals c, [])
      | .par _ c n => (opLocals c ++ opLocals n, [])
      | .copyBytes d s n => (addrLocals d ++ addrLocals s ++ opLocals n, [])
      | .fillBytes d b n => (addrLocals d ++ opLocals b ++ opLocals n, [])
      | .halloc d n _ => (opLocals n, [d])
      | .hfree p | .arenaExit p => (opLocals p, [])
      | .arenaEnter d => ([], [d])
      | .hrealloc d p n => ((p.map opLocals).getD [] ++ opLocals n, [d])
      | .call _ ds _ as_ => (as_.flatMap opLocals, ds)
      | .block _ b | .loop _ b => usesDefs b
      | .ite c t e => let (r1, w1) := usesDefs t; let (r2, w2) := usesDefs e
                      (opLocals c ++ r1 ++ r2, w1 ++ w2)
      | .switch c _ as d => let (r1, w1) := usesDefs (as.flatMap (·.2) ++ d)
                      (opLocals c ++ r1, w1)
      | .brIf c _ => (opLocals c, [])
      | .ret vs => (vs.flatMap opLocals, [])
      | .trap .. | .br _ => ([], [])
    (r ++ r', w ++ w')) ([], [])

/-- Every instruction, nested bodies included. -/
partial def flat (is : List Inst) : List Inst := is.flatMap fun i => match i with
  | .block _ b | .loop _ b => i :: flat b
  | .ite _ t e => i :: (flat t ++ flat e)
  | .switch _ _ as d => i :: flat (as.flatMap (·.2) ++ d)
  | i => [i]

def directCallees (is : List Inst) : List String :=
  (flat is).filterMap fun | .call .direct _ n _ => some n | _ => none

/-- `is` without the block labelled `exit`. -/
partial def without (exit : String) (is : List Inst) : List Inst := is.filterMap fun i =>
  match i with
  | .block l b => if l == exit then none else some (.block l (without exit b))
  | .loop l b => some (.loop l (without exit b))
  | .ite c t e => some (.ite c (without exit t) (without exit e))
  | .switch c w as d => some (.switch c w (as.map fun (ks, b) => (ks, without exit b)) (without exit d))
  | i => some i

def setOf (xs : List LocalId) : Std.HashSet LocalId := xs.foldl (·.insert ·) {}

/-- Keep `[A-Za-z0-9_]`, map everything else to `_`. -/
def sanitize (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

/-! ## The kernel profile (§10.5) -/

/-- Functions of `m` reachable from `roots` through direct calls, in first-visit order. -/
partial def reachable (m : Module) (roots : List String) : List Func := Id.run do
  let mut seen : List String := []
  let mut out : Array Func := #[]
  let mut todo := roots
  for _ in [: m.funcs.length + roots.length + 1] do
    let mut next : List String := []
    for n in todo do
      if seen.contains n then continue
      seen := n :: seen
      if let some f := m.findFunc? n then
        out := out.push f
        next := next ++ directCallees f.body
    todo := next
    if todo.isEmpty then break
  return out.toList

/-- The functions of `m` whose direct calls can reach themselves. Whatever survives after
removing, again and again, the functions that call no survivor lies on a call cycle or calls
into one; of those, a function on a cycle is reported. -/
def recursive? (m : Module) : Option String := Id.run do
  let mut left := m.funcs.map fun f => (f.name, directCallees f.body)
  for _ in [: m.funcs.length + 1] do
    let names : Std.HashSet String := left.foldl (fun h (n, _) => h.insert n) {}
    let next := left.filter fun (_, cs) => cs.any names.contains
    if next.length == left.length then break
    left := next
  -- every survivor calls a survivor: following one call each time ends on a cycle
  let some (start, _) := left.head? | return none
  let mut cur := start
  for _ in left do
    cur := ((left.find? (·.1 == cur)).bind fun (_, cs) =>
      cs.find? fun c => left.any (·.1 == c)).getD cur
  return some cur

/-- The kernel profile, checked on the kernel's function and everything it calls. A GPU
thread has no host to call, no vector registers Flow knows about and no way to keep a
pointer in memory (MSL pointers carry an address space in their type). Unlike the first
draft of §10.5, `U128` is allowed (it is split into two `ulong`s by the wasm legalization)
and loop bounds need not be constants (every Clever loop is bounded, and MSL has loops). -/
def checkProfile (pos : Pos) (m : Module) (who : String := "par(gpu)") : Except String Unit := do
  let bad {α : Type} (f : Func) (what : String) : Except String α :=
    throw (pos.errorAt s!"{who}: {what} (in `{f.name}`); this is outside the GPU kernel profile (SPEC-v1 §10.5)")
  if let some f := (recursive? m).bind m.findFunc? then
    bad f s!"`{f.name}` is recursive; GPU code has no call stack for recursion"
  for f in m.funcs do
    if (flat f.body).any (fun i => i matches .halloc .. | .hfree .. | .hrealloc .. | .arenaEnter .. | .arenaExit ..) then
      bad f "GPU code cannot allocate or free heap memory (SPEC-v3 §5.2)"
  for f in m.funcs do
    if let some h := f.hw then
      unless Prim.GpuHw.names.contains h do bad f s!"the hardware intrinsic `{h}` cannot run on the GPU"
    if f.locals.any (fun l => l.ty matches VTy.vec ..) then bad f "`Vec` values cannot be used on the GPU"
    let ty (id : LocalId) : VTy := (f.findLocal? id).map (·.ty) |>.getD (.bv .w64)
    for i in flat f.body do
      match i with
      | .par .. => bad f "a `par for` cannot run inside a GPU kernel"
      | .call .extern _ n _ => bad f s!"the extern function `{n}` cannot be called from the GPU"
      | .vload .. | .vstore .. => bad f "`Vec` values cannot be used on the GPU"
      | .prim _ (.vec _) _ => bad f "`Vec` values cannot be used on the GPU"
      | .load d _ _ =>
        if ty d == .ptr then bad f "a pointer is read from memory"
      | .store _ _ (.local v) =>
        if ty v == .ptr then bad f "a pointer is stored in memory"
      | _ => pure ()

/-! ## Outlining -/

structure St where
  kernels : Array Kernel := #[]
  imports : Array Import := #[]
  /-- Stack buffers moved into a kernel: removed from the host function. -/
  moved   : List LocalId := []

abbrev M := StateT St (Except String)

/-- Does `is` contain a `block` labelled `exit`? -/
private partial def hasBlock (exit : String) : List Inst → Bool
  | [] => false
  | .block l b :: rest => l == exit || hasBlock exit b || hasBlock exit rest
  | .loop _ b :: rest => hasBlock exit b || hasBlock exit rest
  | .ite _ t e :: rest => hasBlock exit t || hasBlock exit e || hasBlock exit rest
  | .switch _ _ as d :: rest => as.any (hasBlock exit ·.2) || hasBlock exit d || hasBlock exit rest
  | _ :: rest => hasBlock exit rest

/-- Top-level instructions of `f.body` strictly before the top-level statement containing
`block exit [...]` (so every instruction returned executes unconditionally before the loop). -/
private def prefixBefore (exit : String) : List Inst → List Inst
  | [] => []
  | i :: rest => if hasBlock exit [i] then [] else i :: prefixBefore exit rest

/-- If `ins` is a pure, total, non-trapping scalar definition `d := expr`, return
`some (d, localsReadByExpr)`. Used to clone relational pre-loop definitions (such as
`n = p.len / 4`) into an outlined GPU kernel so Flow's optimizer and linear bounds checker
can prove inner-loop bounds checks away soundly. -/
private def safePreDef : Inst → Option (LocalId × List LocalId)
  | .bin d op w a b =>
    let ok : Bool := match op with
      | .udiv | .urem => match b with | .imm _ k => k != 0 | _ => false
      | .sdiv | .srem => false
      | .shl | .lshr | .ashr => match b with | .imm _ k => Nat.blt k w.bits | _ => false
      | _ => true
    if ok then some (d, opLocals a ++ opLocals b) else none
  | .not d _ a | .zext d _ _ a | .trunc d _ _ a | .sext d _ _ a | .mov d a =>
    some (d, opLocals a)
  | .select d (.bv _) c a b => some (d, opLocals c ++ opLocals a ++ opLocals b)
  | _ => none

/-- Outline the loop `block exit [loop lp body]` of `f`, described by `g`. Returns the
instructions that replace it. -/
def outline (m : Module) (loops : List Lower.GpuLoop) (f : Func) (g : Lower.GpuLoop)
    (body : List Inst) (symPrefix : String := "clever_metal") : M (List Inst) := do
  let err {α : Type} (msg : String) : M α := throw (g.pos.errorAt s!"par(gpu): {msg}")
  let internal {α : Type} (msg : String) : M α :=
    throw (g.pos.errorAt s!"par(gpu): internal error in `{f.name}`: {msg}")
  let n := g.writable.length
  -- the skeleton Lower emitted
  let (i, count, rest) ← match body with
    | .bin c .uge .w64 (.local i) count :: .brIf (.local c') l :: rest =>
      if c == c' && l == g.exit then pure (i, count, rest)
      else internal "unexpected loop head"
    | _ => internal "unexpected loop head"
  if rest.length < n + 2 then internal "unexpected loop shape"
  let mut srcs : List (LocalId × Operand × Nat) := []
  for a in rest.take n do
    match a with
    | .addr p { base, index := some (.local j), scale, offset := 0 } =>
      if j != i then internal "unexpected chunk pointer"
      srcs := srcs ++ [(p, base, scale)]
    | _ => internal "unexpected chunk pointer"
  let rest := rest.drop n
  let core := rest.take (rest.length - 2)
  match rest.drop (rest.length - 2) with
  | [.bin j .add .w64 (.local j') (.imm .w64 1), .br l] =>
    unless j == i && j' == i && l == g.loop do internal "unexpected loop tail"
  | _ => internal "unexpected loop tail"
  let chunkIds := srcs.map (·.1)
  let nameOf (id : LocalId) : String := (f.findLocal? id).map (·.name) |>.getD s!"#{id}"
  -- control leaves the body only at its end or by a trap
  let all := flat core
  if all.any (· matches .ret ..) then err "`return` is not allowed inside the body (§10.2)"
  let defined := all.filterMap fun | .block l _ | .loop l _ => some l | _ => none
  for i in all do
    match i with
    | .br l | .brIf _ l => unless defined.contains l do internal s!"branch to `{l}` leaves the body"
    | _ => pure ()
  if defined.any fun l => loops.any (·.exit == l) then
    err "a `par(gpu) for` cannot be nested in another one (§10.2)"
  -- locals: what the body writes must not exist outside it
  let (reads, writes) := usesDefs core
  let (readsOut, writesOut) := usesDefs (without g.exit f.body)
  let outside := setOf (readsOut ++ writesOut ++ f.params ++ [i] ++ chunkIds)
  let written := setOf writes
  for id in writes.eraseDups do
    if outside.contains id then
      err s!"the body assigns `{nameOf id}`, which is declared outside the loop (§10.2: everything from outside is read-only)"
  -- what it reads from outside: the index, the chunks, constants, its own stack buffers,
  -- and scalars (the captures)
  let allocas := f.body.filterMap fun | .alloca d s a => some (d, s, a) | _ => none
  let datas := f.body.filterMap fun | .dataAddr d s => some (d, s) | _ => none
  let readOut := setOf readsOut
  let mut pre : Array Inst := #[]
  let mut moved : List LocalId := []
  let mut caps : List (LocalId × W) := []
  -- read-only memory from outside (SPEC-v3 §5.3): `(pointer, units, bytes per unit)`
  let mut bufs : List (LocalId × Operand × Nat) := []
  for id in reads.eraseDups.mergeSort (· ≤ ·) do
    if written.contains id || id == i || chunkIds.contains id then continue
    if let some (d, s, a) := allocas.find? (·.1 == id) then
      if readOut.contains id then
        -- an array or record of the enclosing function: copied to the GPU, read-only
        bufs := bufs ++ [(id, .imm .w64 1, s)]
      else
        pre := pre.push (.alloca d s a)
        moved := id :: moved
    else if let some (d, s) := datas.find? (·.1 == id) then
      pre := pre.push (.dataAddr d s)
    else match ((f.findLocal? id).map (·.ty) : Option VTy) with
      | some (.bv .w128) =>
        err s!"the body captures `{nameOf id}`, a U128; capture its two halves instead"
      | some (.bv w) => caps := caps ++ [(id, w)]
      | some .ptr =>
        match g.extents.find? (·.1 == id) with
        | some e => bufs := bufs ++ [e]
        | none =>
          err s!"the body uses `{nameOf id}`, memory from outside the loop that is neither a parameter nor a local array or record; bind it to a parameter or pass it as a chunk source (SPEC-v3 §5.3)"
      | _ => err s!"the body captures `{nameOf id}`, which is not a scalar"
  -- defence in depth for the Core rule (`ParOutline`, SPEC-v3 §5.3): nothing in the body
  -- writes through a captured pointer or one derived from it
  let mut derived : List LocalId := bufs.map (·.1)
  for ins in all do
    match ins with
    | .addr d { base := .local b, .. } => if derived.contains b then derived := d :: derived
    | .mov d (.local b) => if derived.contains b then derived := d :: derived
    | _ => pure ()
  let baseIn (a : Addr) : Bool := match a.base with
    | .local b => derived.contains b
    | _ => false
  for ins in all do
    let bad := match ins with
      | .store _ a _ | .vstore _ _ a _ | .memset a _ _ | .fillBytes a _ _ => baseIn a
      | .memcpy a _ _ | .copyBytes a _ _ => baseIn a
      | .call _ _ callee as_ =>
        match m.findFunc? callee with
        | some cf => (as_.zip cf.params).any fun (o, prm) =>
            (match o with | .local b => derived.contains b | _ => false) && !cf.readOnly.contains prm
        | none => false
      | _ => false
    if bad then
      err "the body writes memory from outside the loop; captured memory is read-only in a kernel (SPEC-v3 §5.3)"
  -- Clone pure, non-trapping pre-loop scalar definitions (e.g. `n = p.len / 4`) whose
  -- operands are already captured (or transitively defined from captures) into the kernel's
  -- prologue so Flow's linear engine can prove inner-loop bounds checks away soundly.
  let (_, allWrites) := usesDefs f.body
  let writeCount : Std.HashMap LocalId Nat :=
    allWrites.foldl (fun h id => h.insert id (h.getD id 0 + 1)) {}
  let isImmAfterDef (id : LocalId) : Bool :=
    if f.params.contains id then writeCount.getD id 0 == 0
    else writeCount.getD id 0 == 1
  let pfx := prefixBefore g.exit f.body
  let mut defOf : Std.HashMap LocalId (Inst × List LocalId) := {}
  for ins in pfx do
    if let some (d, ops) := safePreDef ins then
      if !f.params.contains d && writeCount.getD d 0 == 1 && ops.all isImmAfterDef then
        defOf := defOf.insert d (ins, ops)
  let capSet0 : Std.HashSet LocalId := caps.foldl (fun s (id, _) => s.insert id) {}
  let mut cloned : Std.HashSet LocalId := {}
  for _ in [: caps.length + 1] do
    let mut changed := false
    for (id, _) in caps do
      if cloned.contains id then continue
      if let some (_, ops) := defOf[id]? then
        if ops.all (fun x => capSet0.contains x) then
          cloned := cloned.insert id
          changed := true
    if !changed then break
  let clonedPre : List Inst := pfx.filter fun ins =>
    match safePreDef ins with
    | some (d, _) => cloned.contains d
    | none => false
  caps := caps.filter fun (id, _) => !cloned.contains id
  pre := pre ++ clonedPre.toArray
  -- The loop only executes iterations with `i < count`; expose that invariant inside the
  -- outlined kernel (when `count` is already in scope) so pre-loop bounds checks on `i`
  -- can also be proved away soundly.
  let countInScope : Bool := match count with
    | .imm .w64 _ => true
    | .local cid => cid == i || caps.any (·.1 == cid) || cloned.contains cid
    | _ => false
  let mut extraLocals : List Local := []
  if countInScope then
    let cmpId : LocalId := (f.locals.foldl (fun mx l => max mx l.id) 0) + 1
    extraLocals := [{ id := cmpId, ty := .bv .w1, name := "gpu_i_lt_n", mutable := false }]
    pre := pre.push (.bin cmpId .ult .w64 (.local i) count)
    pre := pre.push (.assume (.local cmpId) "par(gpu) thread index < count")
  -- the kernel function
  let k := (← get).kernels.size
  let entry := s!"gpu${k}${f.name}"
  let params := i :: chunkIds ++ bufs.map (·.1) ++ caps.map (·.1)
  let used := setOf (reads ++ writes ++ params ++ moved)
  let locals := (f.locals.filterMap fun l =>
    if !used.contains l.id then none
    else if params.contains l.id then some { l with mutable := false } else some l) ++ extraLocals
  let kf : Func := {
    name := entry, params, results := [], locals
    body := pre.toList ++ core
    readOnly := (srcs.zip g.writable).filterMap (fun ((p, _, _), w) => if w then none else some p)
      ++ bufs.map (·.1) }
  let callees := reachable m (directCallees core)
  for c in callees do
    if loops.any (·.func == c.name) then
      err s!"the body calls `{c.name}`, which contains a `par(gpu) for` (§10.2: no nested launch)"
  let km : Module := { funcs := kf :: callees, imports := [], datas := m.datas, sites := m.sites }
  checkProfile g.pos km
  let name := s!"{symPrefix}_{sanitize f.name}_k{k}"
  let kernel : Kernel := {
    name, entry, module := km, strides := srcs.map (·.2.2), writable := g.writable
    capBufs := bufs.map (·.2.2), caps := caps.map (·.2), pos := g.pos, host := f.name
    capNames := bufs.map fun b => ((f.findLocal? b.1).map (·.name)).getD "" }
  let imp : Import := {
    name, params := .bv .w64 :: srcs.map (fun _ => VTy.ptr) ++
      bufs.flatMap (fun _ => [VTy.ptr, .bv .w64]) ++ caps.map (fun (_, w) => VTy.bv w)
    results := [] }
  modify fun s => { s with
    kernels := s.kernels.push kernel, imports := s.imports.push imp, moved := s.moved ++ moved }
  pure [.call .extern [] name (count :: srcs.map (·.2.1) ++
    bufs.flatMap (fun (id, n, _) => [.local id, n]) ++ caps.map (fun (id, _) => .local id))]

partial def rewrite (m : Module) (loops : List Lower.GpuLoop) (f : Func) (is : List Inst)
    (symPrefix : String := "clever_metal") : M (List Inst) := do
  let mut out : Array Inst := #[]
  for i in is do
    match i with
    | .block l b =>
      match loops.find? (fun g => g.func == f.name && g.exit == l), b with
      | some g, [.loop lp body] =>
        if lp != g.loop then
          throw (g.pos.errorAt s!"par(gpu): internal error in `{f.name}`: loop label mismatch")
        out := out ++ (← outline m loops f g body symPrefix)
      | some g, _ =>
        throw (g.pos.errorAt s!"par(gpu): internal error in `{f.name}`: the loop was not found")
      | none, _ => out := out.push (.block l (← rewrite m loops f b symPrefix))
    | .loop l b => out := out.push (.loop l (← rewrite m loops f b symPrefix))
    | .ite c t e =>
      out := out.push (.ite c (← rewrite m loops f t symPrefix) (← rewrite m loops f e symPrefix))
    | i => out := out.push i
  pure out.toList

/-- Outline every `par(gpu) for` of `m` (a module straight out of Lower, with the loops
Lower reported). A module without such loops comes back unchanged, with no kernels. -/
def extract (m : Module) (loops : List Lower.GpuLoop)
    (symPrefix : String := "clever_metal") : Except String Result := do
  if loops.isEmpty then return { host := m, kernels := [] }
  -- outlining follows structured `ite`s only: a `switch` becomes its chain of `ite`s
  let m := Unswitch.unswitchModule m
  let mut st : St := {}
  let mut funcs : Array Func := #[]
  for f in m.funcs do
    if loops.any (·.func == f.name) then
      let (body, st') ← (rewrite m loops f f.body symPrefix).run { st with moved := [] }
      let body := body.filter fun
        | .alloca d _ _ => !st'.moved.contains d
        | _ => true
      funcs := funcs.push { f with body }
      st := st'
    else funcs := funcs.push f
  if st.kernels.size != loops.length then
    throw "par(gpu): internal error: a loop reported by Lower was not found in the module"
  for im in st.imports do
    if (m.findImport? im.name).isSome || (m.findFunc? im.name).isSome then
      throw s!"par(gpu): the name `{im.name}` is reserved for a Metal launch stub"
  pure { host := { m with funcs := funcs.toList, imports := m.imports ++ st.imports.toList }
         kernels := st.kernels.toList }

end Clever.Flow.GpuKernel
