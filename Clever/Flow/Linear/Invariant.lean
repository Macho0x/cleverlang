import Clever.Flow.IR

/-!
# Clever.Flow.Linear.Invariant — candidate templates for loop invariants (SPEC-v2 §1.5)

Syntactic guesses only: which slot is the counter of a `for` loop as Lower emits it, and
which slots a loop body increments by a constant, how often per iteration. A wrong guess
cannot make a removal unsound: every candidate is kept only if the engine proves its
initiation and consecution (`Query.lean`).
-/

namespace Clever.Flow.Linear

/-- The counter and bound of a loop body that starts like Lower's `for` loops:
`c := uge i hi; brIf c exit; ...`. -/
def forHead? (b : List Inst) : Option (LocalId × Operand) :=
  match b with
  | .bin c .uge _ (.local i) hi :: .brIf (.local c') _ :: _ => if c == c' then some (i, hi) else none
  | _ => none

partial def writesOf (xs : List Inst) : List LocalId := xs.flatMap fun i => match i with
  | .bin d .. | .not d .. | .zext d .. | .sext d .. | .trunc d .. | .select d .. | .mov d ..
  | .alloca d .. | .dataAddr d .. | .addr d .. | .load d .. | .vload d .. => [d]
  | .call _ ds .. | .prim ds .. => ds
  | .block _ b | .loop _ b => writesOf b
  | .ite _ t e => writesOf t ++ writesOf e
  | .switch _ _ as d => as.flatMap (writesOf ·.2) ++ writesOf d
  | _ => []

/-- Locals written inside nested loops of `xs`. -/
partial def writesInLoops (xs : List Inst) : List LocalId := xs.flatMap fun i => match i with
  | .loop _ b => writesOf b
  | .block _ b => writesInLoops b
  | .ite _ t e => writesInLoops t ++ writesInLoops e
  | .switch _ _ as d => as.flatMap (writesInLoops ·.2) ++ writesInLoops d
  | _ => []

/-- Temps of `xs` defined as `t := add w (local x) (imm k)`. -/
partial def addDefs (xs : List Inst) : List (LocalId × LocalId × Nat) := xs.flatMap fun i => match i with
  | .bin t .add _ (.local x) (.imm _ k) => [(t, x, k)]
  | .block _ b | .loop _ b => addDefs b
  | .ite _ t e => addDefs t ++ addDefs e
  | .switch _ _ as d => as.flatMap (addDefs ·.2) ++ addDefs d
  | _ => []

/-- How a write of `x` increments it: `some k` for `x := x + k` (directly, or through a
temp `t := x + k; x := t`), `none` for any other write, and `some 0`-free results only. -/
def incrOf (defs : List (LocalId × LocalId × Nat)) (x : LocalId) : Inst → Option (Option Nat)
  | .bin d .add _ (.local y) (.imm _ k) => if d == x then some (if y == x then some k else none) else none
  | .mov d (.local t) =>
    if d != x then none else
    some ((defs.find? fun (t', y, _) => t' == t && y == x).map (·.2.2))
  | i => match i with
    | .bin d .. | .not d .. | .zext d .. | .sext d .. | .trunc d .. | .select d .. | .mov d ..
    | .alloca d .. | .dataAddr d .. | .addr d .. | .load d .. | .vload d .. =>
      if d == x then some none else none
    | .call _ ds .. | .prim ds .. => if ds.contains x then some none else none
    | _ => none

/-- `(min, max)` number of increments of `x` by exactly `k` on the paths through `xs` that
fall through, or `none` if some write of `x` is not such an increment. Blocks with exits are
counted as straight-line code for the maximum and give a minimum of 0. -/
partial def incrCount (defs : List (LocalId × LocalId × Nat)) (x : LocalId) (k : Nat) :
    List Inst → Option (Nat × Nat)
  | [] => some (0, 0)
  | i :: rest => do
    let (a, b) ← incrCount defs x k rest
    match i with
    | .ite _ t e =>
      let (ta, tb) ← incrCount defs x k t
      let (ea, eb) ← incrCount defs x k e
      pure (a + min ta ea, b + max tb eb)
    | .switch _ _ as d =>
      -- one of the arms or the default runs
      let (da, db) ← incrCount defs x k d
      let rs ← as.mapM fun arm => incrCount defs x k arm.2
      pure (a + rs.foldl (fun m r => min m r.1) da, b + rs.foldl (fun m r => max m r.2) db)
    | .block _ body =>
      let (_, bb) ← incrCount defs x k body
      pure (a, b + bb)
    | .loop .. => pure (a, b)
    | _ =>
      match incrOf defs x i with
      | none => pure (a, b)
      | some none => none
      | some (some k') => if k' == k then pure (a + 1, b + 1) else none

/-- The constant every write of `x` in `xs` adds, if all writes are increments. -/
partial def incrStep? (defs : List (LocalId × LocalId × Nat)) (x : LocalId) (xs : List Inst) :
    Option Nat :=
  let rec go : List Inst → Option (Option Nat)
    | [] => some none
    | i :: rest => do
      let here : Option Nat ← match i with
        | .ite _ t e => do
          let a ← go t
          let b ← go e
          match a, b with
          | some p, some q => if p == q then pure (some p) else none
          | some p, none | none, some p => pure (some p)
          | none, none => pure none
        | .switch _ _ as d => do
          let vs ← (d :: as.map (·.2)).mapM go
          match vs.filterMap id with
          | [] => pure none
          | p :: qs => if qs.all (· == p) then pure (some p) else none
        | .block _ b => go b
        | .loop _ b => go b
        | _ => match incrOf defs x i with
          | none => pure none
          | some none => none
          | some (some k) => pure (some k)
      let there ← go rest
      match here, there with
      | some p, some q => if p == q then pure (some p) else none
      | some p, none | none, some p => pure (some p)
      | none, none => pure none
  (go xs).join

end Clever.Flow.Linear
