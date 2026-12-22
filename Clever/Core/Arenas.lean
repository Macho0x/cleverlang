import Clever.Core.Core
import Clever.Core.Ownership
import Clever.Core.Walk

/-!
# Clever.Core.Arenas — the static rules of `arena { body }` (SPEC-v3 §2.6)

Every block allocated inside an arena belongs to it and is released when the arena exits,
so nothing allocated inside may be reachable after it. Checked on the monomorphic program
after Elab (templates and lambdas are inlined by then, generic code is instantiated), in
`Moves.checkProgram`; the interpreter checks at every `arenaExit` that every block of the
arena is dead (an escape is a compiler bug).

Inside an arena (in the body of the innermost one; a place is *outer* when its root is a
parameter or a variable declared outside that arena):

* the arena's value, every `return`, and every assignment to an outer place have a
  **heap-free** type (no `Buf`, `Bytes`, `String`, `Map`, `Set`, heap record, heap enum,
  nor `RawPtr`): a heap value would point into the arena (or, for `share()`, count a
  reference from outside);
* no **outer heap place is mutated**: no element write, growth (`push`, `append`,
  `resize`, ...), or other write through a `Buf` operation, and no `&mut` borrow of one
  (`Map.set` / `remove`, a call that writes it), of an outer place that is a heap value or
  lies inside one: each of those may allocate (growth, or the copy of §2.3), and the new
  block would belong to the arena. Reading through `&` is allowed, and so is moving an outer
  value in (it is then dropped or grown inside, as a block of the ordinary heap).

`arena` in a `suspend` function is rejected: another task could allocate into the arena
while it is suspended.
-/

namespace Clever.Core.Arenas

open Clever (Pos)

structure Ctx where
  where_ : String
  env    : RecordEnv
  /-- The names declared so far in scope, innermost last (a name may repeat: shadowing). -/
  scope  : Array String := #[]
  /-- The scope size at the entry of the innermost open arena (`none`: outside every arena). -/
  mark   : Option Nat := none

abbrev M := ReaderT Ctx (Except String)

def err {α} (p : Pos) (msg : String) : M α := do
  throw (p.errorAt s!"{msg} (in {(← read).where_})")

/-- May a value of type `t` hold a heap block (or a raw address)? -/
partial def holdsHeap (env : RecordEnv) : Ty → Bool
  | .rawPtr => true
  | .array e _ | .slice e => holdsHeap env e
  | .tuple ts => ts.any (holdsHeap env)
  | t => env.isHeapTy t

/-- A type whose values are heap blocks themselves (a write into one may copy or grow it). -/
def isBlock (env : RecordEnv) (t : Ty) : Bool :=
  match t with
  | .buf _ | .str | .adt .. => env.isHeapTy t
  | _ => false

/-- Does a value of type `t` hold a view (a slice: it may be one of a block of the arena)? -/
partial def holdsView : Ty → Bool
  | .slice _ => true
  | .array e _ => holdsView e
  | .tuple ts => ts.any holdsView
  | _ => false

/-- May a value of type `t` leave an arena: no heap block, raw address or view in it? -/
def heapFree (t : Ty) : M Bool := do pure (!holdsHeap (← read).env t && !holdsView t)

/-- Is `n` (the root of a place) declared outside the innermost open arena? -/
def isOuter (n : String) : M Bool := do
  let cx ← read
  match cx.mark with
  | none => pure false
  | some m =>
    match cx.scope.toList.reverse.findIdx? (· == n) with
    | some k => pure (cx.scope.size - 1 - k < m)
    | none => pure true  -- a parameter or a constant

def withNames {α} (ns : List String) (k : M α) : M α :=
  withReader (fun cx => { cx with scope := cx.scope ++ ns.toArray }) k

/-- Does the place lie inside a heap block (a strict prefix of its path is one)? -/
def throughBlock (env : RecordEnv) : Place → Bool
  | .var .. | .const .. => false
  | .index _ _ b _ _ | .field _ b _ _ _ | .sub _ _ b _ _ _ | .records _ _ b _ _ _
  | .variantField _ b _ _ => isBlock env b.ty || throughBlock env b

/-- An outer place that is, or lies inside, a heap value: writing it may allocate. -/
def outerHeap (pl : Place) : M Bool := do
  let env := (← read).env
  if !(← isOuter pl.root) then return false
  pure (holdsHeap env pl.ty || throughBlock env pl)

def mutErr {α} (p : Pos) (pl : Place) : M α :=
  err p s!"cannot mutate outer heap value `{Ownership.displayName pl.root}` inside arena; do it before or after the arena"

/-- The places a slice operation writes (an atomic operation counts as a write of its place). -/
def writtenPlaces (op : SliceOp) (pls : List Place) : List Place :=
  if op.isAtomic then pls.take 1 else op.written pls

mutual
partial def expr (p : Pos) : Expr → M Unit
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. | .unreachable _ | .unwrapFail .. => pure ()
  | .unary _ _ a | .cast _ _ a | .field _ a _ _ _ | .arrayRepeat _ a _ | .variantField _ a _ _ =>
    expr p a
  | .binary _ q _ l r => do expr q l; expr q r
  | .index _ q a i _ => do expr q a; expr q i
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as
  | .construct _ _ as => as.forM (expr p)
  | .call _ q _ args => args.forM (arg q)
  | .ite _ c t e => do expr p c; expr p t; expr p e
  | .block _ ss r => stmts p ss (expr p r)
  | .ofPlace _ pl => place p pl
  | .sliceOp t q .arena [] [body] _ => do
    unless ← heapFree t do
      err q s!"the value of an arena must be heap-free (a heap value would point into the arena, which is freed when it ends): it has type `{t}`"
    withReader (fun cx => { cx with mark := some cx.scope.size }) (expr q body)
  | .sliceOp _ q op pls as _ => do
    for pl in pls do place q pl
    as.forM (expr q)
    if (← read).mark.isSome then
      for pl in writtenPlaces op pls do
        if ← outerHeap pl then mutErr q pl
  | .cases _ sc arms d => do
    expr p sc
    for a in arms do expr p a.body
    if let some d := d then expr p d

partial def arg (p : Pos) : CallArg → M Unit
  | .val e | .refTemp e => expr p e
  | .ref pl => do
    place p pl
    -- A Locked receiver is shared, not exclusive, but its methods can
    -- replace or grow the state. This also covers forwarding it to a helper.
    if (← read).mark.isSome then
      if let .record n := pl.ty then
        if n.startsWith "Locked$" && (← outerHeap pl) then mutErr p pl
  | .refMut pl => do
    place p pl
    if (← read).mark.isSome then
      if ← outerHeap pl then mutErr p pl

partial def place (p : Pos) : Place → M Unit
  | .var .. | .const .. => pure ()
  | .index _ q b i _ => do place q b; expr q i
  | .field _ b _ _ _ | .variantField _ b _ _ => place p b
  | .sub _ q b o n _ | .records _ q b o n _ => do place q b; expr q o; expr q n

/-- The statements `ss`, each in the scope of the names declared before it, then `k`. -/
partial def stmts {α} (p : Pos) (ss : List Stmt) (k : M α) : M α :=
  match ss with
  | [] => k
  | s :: rest => do
    match s with
    | .let q n _ _ init => do expr q init; withNames [n] (stmts p rest k)
    | .letTuple q ns init => do expr q init; withNames (ns.filterMap (·.1)) (stmts p rest k)
    | s => do stmt s; stmts p rest k

partial def stmt : Stmt → M Unit
  | .let q _ _ _ init | .letTuple q _ init | .expr q init => expr q init
  | .assign q pl v => do
    place q pl
    expr q v
    if (← read).mark.isSome && (← isOuter pl.root) then
      unless ← heapFree v.ty do
        err q s!"cannot assign a heap value to `{Ownership.displayName pl.root}`, declared outside the arena: it would point into the arena, which is freed when it ends"
      if throughBlock (← read).env pl then mutErr q pl
  | .ret q v => do
    expr q v
    if (← read).mark.isSome then
      unless ← heapFree v.ty do
        err q s!"cannot return a heap value from inside an arena (it would point into the arena, which is freed when it ends): it has type `{v.ty}`"
  | .forRange q x _ lo hi body => do
    expr q lo; expr q hi
    withNames [x] (stmts q body (pure ()))
  | .forChunks q _ idx srcs body => do
    for (.mk _ src _ _ mode) in srcs do
      place q src
      -- a chunk loop over a writable source makes it unique first (SPEC-v3 §2.3): the copy
      -- of a shared block would belong to the arena
      if mode == .refMut && (← read).mark.isSome then
        if ← outerHeap src then
          err q s!"cannot loop over chunks of outer heap value `{Ownership.displayName src.root}` inside arena: the loop makes it unique, which may copy it into the arena; do it before or after the arena, or in a function that borrows it as `&`"
    withNames (idx :: srcs.map fun (.mk n _ _ _ _) => n) (stmts q body (pure ()))
  | .while q c m body => do
    expr q c
    if let some m := m then expr q m
    stmts q body (pure ())
  | .brk _ => pure ()
end

/-- Is there an `arena` anywhere in `e`? -/
def hasArena (e : Expr) : Bool :=
  Core.foldExpr (fun b e => b || e matches .sliceOp _ _ .arena _ _ _) false e

/-- Check one expression (function body, law claim, contract clause, or constant initializer). -/
def checkExpr (env : RecordEnv) (where_ : String) (pos : Pos) (e : Expr) : Except String Unit :=
  (expr pos e).run { where_, env }

/-- Check one function. -/
def checkFunc (env : RecordEnv) (f : Func) : Except String Unit := do
  let some b := f.body | pure ()
  -- a task may suspend inside the arena while another allocates into it
  if (f.isSuspend || f.eff.suspend) && hasArena b then
    throw (f.pos.errorAt s!"not implemented yet: `arena` in a `suspend` function (`{f.name}`; SPEC-v3 §2.6)")
  checkExpr env s!"function `{f.name}`" f.pos b

end Clever.Core.Arenas
