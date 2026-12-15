import Clever.Flow.IR

/-!
# Clever.Flow.Facts — the fact set of SPEC-v1 §6.5

A *fact* is a comparison between two Flow operands that is known to hold at a program
point: `a = b`, `a ≠ b`, `a < b` or `a ≤ b` (unsigned; `>` and `≥` are stored with their
operands swapped). `Optimize.foldBody` keeps a `FactSet` while it walks a function:

* entering an `ite` arm adds the condition (negated in the else arm); falling through a
  `brIf` adds its negation (the loop test of Lower's loops); an `assume` adds its
  condition;
* leaving an arm, a block or a loop body drops what was added inside, except that when one
  arm of an `ite` ends in `trap` or `ret` on every path the facts at the end of the other
  arm survive (the guard `if (!c) trap` leaves `c`);
* a fact dies when a local among its operands is written; before a loop is entered, every
  fact naming a local written anywhere in its body is killed.

A guard condition folds when it, or its negation, is `implied`: it is in the set, or
follows by one of

    a < b ∧ b ≤ c ⇒ a < c      a ≤ b ∧ b < c ⇒ a < c      a ≤ b ∧ b ≤ c ⇒ a ≤ c
    a < b ⇒ a ≤ b              a < b ⇒ a ≠ b

Nothing else: no arithmetic. That is the job of interval analysis and of LLVM. The engine
is tested (`Clever/Tests/Facts.lean`), not proven.
-/

namespace Clever.Flow

/-- The relation of a fact, on unsigned values. -/
inductive Rel where
  | eq | ne | lt | le
  deriving Repr, BEq, Inhabited, DecidableEq

/-- `a rel b` holds here; `origin` says why (`branch`, `loop`, `requires ..`,
`ensures f.ensures.k [key]`) and ends up in the elision log. -/
structure Fact where
  rel    : Rel
  a      : Operand
  b      : Operand
  origin : String := "fact"
  deriving Repr, BEq, Inhabited

/-- The facts known at a program point. -/
structure FactSet where
  facts : List Fact := []
  deriving Repr, Inhabited

namespace FactSet

/-- The fact that comparison `op a b` has truth value `truth`, normalized. -/
def norm (op : BinOp) (a b : Operand) (truth : Bool) : Option (Rel × Operand × Operand) :=
  match op, truth with
  | .eq, true | .ne, false => some (.eq, a, b)
  | .ne, true | .eq, false => some (.ne, a, b)
  | .ult, true | .uge, false => some (.lt, a, b)
  | .ule, true | .ugt, false => some (.le, a, b)
  | .ugt, true | .ule, false => some (.lt, b, a)
  | .uge, true | .ult, false => some (.le, b, a)
  | _, _ => none

/-- Add "comparison `op a b` is `truth`". -/
def add (fs : FactSet) (op : BinOp) (a b : Operand) (truth : Bool) (origin : String) : FactSet :=
  match norm op a b truth with
  | some (rel, x, y) =>
    if fs.facts.any (fun f => f.rel == rel && f.a == x && f.b == y) then fs
    else { facts := { rel, a := x, b := y, origin } :: fs.facts }
  | none => fs

/-- Drop every fact that names one of the locals `ids`. -/
def kill (fs : FactSet) (ids : List LocalId) : FactSet :=
  if ids.isEmpty || fs.facts.isEmpty then fs else
  let hit (o : Operand) : Bool := match o with
    | .local id => ids.contains id
    | _ => false
  { facts := fs.facts.filter fun f => !(hit f.a || hit f.b) }

/-- After `dst := src`: every fact about `src` also holds of `dst` (copy propagation). The
copies speak about `dst`, so they stay valid when `src` is written later. -/
def copy (fs : FactSet) (src dst : Operand) : FactSet :=
  if src == dst then fs else
  let extra := fs.facts.filterMap fun f =>
    if f.a == src && f.b != src then some { f with a := dst }
    else if f.b == src && f.a != src then some { f with b := dst }
    else none
  { facts := extra ++ fs.facts }

/-- Is `x rel y` in the set as written (`eq` and `ne` in either order)? -/
def direct (fs : FactSet) (rel : Rel) (x y : Operand) : Option String :=
  (fs.facts.find? fun f => f.rel == rel &&
    ((f.a == x && f.b == y) || ((rel == .eq || rel == .ne) && f.a == y && f.b == x))).map (·.origin)

/-- Does `x rel y` follow from the set (see the module comment)? Returns the origins used. -/
def holds (fs : FactSet) (rel : Rel) (x y : Operand) : Option String :=
  match direct fs rel x y with
  | some o => some o
  | none =>
    let joinOrigin (o1 o2 : String) : String := if o1 == o2 then o1 else s!"{o1}, {o2}"
    let sym (r : Rel) : Bool := r == .eq || r == .ne
    let otherOf (f : Fact) (r : Rel) (u : Operand) : Option Operand :=
      if f.rel != r then none
      else if f.a == u then some f.b
      else if sym r && f.b == u then some f.a
      else none
    let matchesPair (g : Fact) (r : Rel) (u v : Operand) : Bool :=
      g.rel == r && ((g.a == u && g.b == v) || (sym r && g.a == v && g.b == u))
    -- facts `x r1 m` and `m r2 y` for some middle operand `m`
    let chain (r1 r2 : Rel) : Option String :=
      fs.facts.findSome? fun f =>
        match otherOf f r1 x with
        | some m =>
          (fs.facts.find? fun g => matchesPair g r2 m y).map fun g => joinOrigin f.origin g.origin
        | none => none
    let eqChain (r : Rel) : Option String :=
      (chain .eq r).orElse fun _ => chain r .eq
    let lt :=
      ((chain .lt .lt).orElse fun _ => chain .lt .le)
      |>.orElse (fun _ => chain .le .lt)
      |>.orElse (fun _ => eqChain .lt)
    match rel with
    | .lt => lt
    | .le =>
      ((direct fs .lt x y).orElse fun _ => chain .le .le)
      |>.orElse (fun _ => eqChain .le)
      |>.orElse (fun _ => lt)
    | .ne =>
      ((direct fs .lt x y).orElse fun _ => direct fs .lt y x)
      |>.orElse (fun _ => eqChain .ne)
      |>.orElse (fun _ => lt)
    | .eq => chain .eq .eq

/-- Decide comparison `op a b` from the facts: `some (true, why)` if it holds,
`some (false, why)` if its negation holds, `none` if neither follows. -/
def decide (fs : FactSet) (op : BinOp) (a b : Operand) : Option (Bool × String) :=
  if fs.facts.isEmpty then none else
  let side (truth : Bool) : Option (Bool × String) :=
    (norm op a b truth).bind fun (rel, x, y) => (holds fs rel x y).map fun o => (truth, o)
  (side true).orElse fun _ => side false

end FactSet

/-- One trap site the optimizer removed, with its justification (SPEC-v1 §6.4, §12):
`range` (interval analysis), `fact` origins (`branch`, `loop`, `requires ..`), or
`ensures f.ensures.k [key]`. A removed `contract` site is a discharged precondition. -/
structure Elision where
  func   : String
  reason : TrapReason
  by_    : String
  deriving Repr, BEq, Inhabited

/-- Does control never fall off the end of this instruction list (`trap` / `ret` on every
path)? -/
partial def endsInTrapOrRet (xs : List Inst) : Bool :=
  match xs.getLast? with
  | some (.trap ..) | some (.ret _) => true
  | some (.ite _ t e) => endsInTrapOrRet t && endsInTrapOrRet e
  | some (.switch _ _ as d) => as.all (endsInTrapOrRet ·.2) && endsInTrapOrRet d
  | _ => false

end Clever.Flow
