import Clever.Flow.IR

/-!
# Comparing the smallest or largest byte lane with a constant

`minLane(v) < 32` and `maxLane(v) < 128` ask whether some lane is below (or not below) a bound.
x86 answers that with one compare and a byte mask; the reduction itself needs a chain through
`PHMINPOSUW` (or four shuffles without SSE4.1) whose value nothing else reads. `bound` rewrites
the comparison; `reductions` finds the ones a function makes. AArch64 has `UMINV` / `UMAXV`, so
its arms keep the reduction.
-/

namespace Clever.Backend.LaneBound
open Flow

/-- "Some lane is below `bound`" of a minimum, or "some lane is at least `bound`" of a maximum,
negated if `negate`. -/
structure Test where
  bound : Nat
  negate : Bool
  deriving Repr, BEq, DecidableEq

/-- The test equal to `minLane(v) op k` (`maxLane(v) op k` if `isMax`), for byte lanes. The
bound of a minimum is `1 ..= 255` and so is the bound of a maximum: outside it the comparison
is a constant, which is left alone. -/
def bound (isMax : Bool) (op : BinOp) (k : Nat) : Option Test :=
  let t : Option Test := match isMax, op with
    | false, .ult => some ⟨k, false⟩
    | false, .uge => some ⟨k, true⟩
    | false, .ule => some ⟨k + 1, false⟩
    | false, .ugt => some ⟨k + 1, true⟩
    | false, .eq => if k == 0 then some ⟨1, false⟩ else none
    | false, .ne => if k == 0 then some ⟨1, true⟩ else none
    | true, .uge => some ⟨k, false⟩
    | true, .ult => some ⟨k, true⟩
    | true, .ugt => some ⟨k + 1, false⟩
    | true, .ule => some ⟨k + 1, true⟩
    | true, .ne => if k == 0 then some ⟨1, false⟩ else none
    | true, .eq => if k == 0 then some ⟨1, true⟩ else none
    | _, _ => none
  t.filter fun t => 0 < t.bound && t.bound < 256

/-- The unsigned comparisons of Flow (`BinOp`), on values. -/
def holds : BinOp → Nat → Nat → Bool
  | .eq, a, b => a == b | .ne, a, b => a != b
  | .ult, a, b => decide (a < b) | .ule, a, b => decide (a ≤ b)
  | .ugt, a, b => decide (a > b) | .uge, a, b => decide (a ≥ b)
  | _, _, _ => false

/-- The test on the reduced value `r` is the comparison it replaces. -/
theorem bound_sound {isMax : Bool} {op : BinOp} {k : Nat} {t : Test}
    (h : bound isMax op k = some t) (r : Nat) :
    holds op r k = ((if isMax then decide (t.bound ≤ r) else decide (r < t.bound)) != t.negate) := by
  unfold bound at h
  simp only [Option.filter_eq_some_iff] at h
  obtain ⟨h, _⟩ := h
  cases isMax <;> cases op <;> simp at h <;>
    first
    | (subst h; apply Bool.eq_iff_iff.mpr; simp [holds]; done)
    | (subst h; apply Bool.eq_iff_iff.mpr; simp [holds]; omega)
    | (obtain ⟨hk, h⟩ := h; subst h; subst hk; apply Bool.eq_iff_iff.mpr; simp [holds]; done)
    | (obtain ⟨hk, h⟩ := h; subst h; subst hk; apply Bool.eq_iff_iff.mpr; simp [holds]; omega)

/-- `minLane`: a lane is below the bound exactly when the least lane is. -/
theorem exists_lt_iff_min {xs : List Nat} {m b : Nat} (mem : m ∈ xs) (least : ∀ x ∈ xs, m ≤ x) :
    (∃ x ∈ xs, x < b) ↔ m < b :=
  ⟨fun ⟨x, hx, h⟩ => Nat.lt_of_le_of_lt (least x hx) h, fun h => ⟨m, mem, h⟩⟩

/-- `maxLane`: a lane reaches the bound exactly when the greatest lane does. -/
theorem exists_ge_iff_max {xs : List Nat} {m b : Nat} (mem : m ∈ xs) (greatest : ∀ x ∈ xs, x ≤ m) :
    (∃ x ∈ xs, b ≤ x) ↔ b ≤ m :=
  ⟨fun ⟨x, hx, h⟩ => Nat.le_trans h (greatest x hx), fun h => ⟨m, mem, h⟩⟩

/-- A byte reduction: its maximum or minimum, its lanes and the vector it reads. -/
structure Reduction where
  isMax : Bool
  lanes : Nat
  vector : LocalId

/-- The byte minima and maxima of `body` whose result and operand are temps: each has one
write, which dominates every read of the result (Flow, *Locals*), so the operand still holds
its value at the comparison. -/
partial def reductions (isTemp : LocalId → Bool) (body : List Inst) :
    Std.HashMap LocalId Reduction :=
  go body {}
where
  go (xs : List Inst) (h : Std.HashMap LocalId Reduction) : Std.HashMap LocalId Reduction :=
    xs.foldl (fun h i => match i with
      | .prim [d] (.vec (.reduce op .w8 n)) [.local v] =>
        if (op == .min || op == .max) && isTemp d && isTemp v then h.insert d ⟨op == .max, n, v⟩ else h
      | .block _ b | .loop _ b => go b h
      | .ite _ t e => go e (go t h)
      | .switch _ _ as d => go d (as.foldl (fun h (_, b) => go b h) h)
      | _ => h) h

/-- The vector temps of `body` whose every lane is 0 or all ones: comparisons, and what bitwise
operations and lane moves make of them. `laneMask` of one needs no test of the top bit. A
definition comes before its uses in the walk; an operand not seen yet counts as unknown. -/
partial def maskVectors (isTemp : LocalId → Bool) (body : List Inst) : Std.HashSet LocalId :=
  go body {}
where
  isMask (h : Std.HashSet LocalId) : Operand → Bool
    | .local v => h.contains v
    | .imm .. => false
  /-- Is the result of `p` a mask, given which operands are? -/
  prim (p : VecPrim) (masks : List Bool) : Bool := match p with
    | .bin op .. => match op with
      | .eq | .lt | .ltS => true
      | .and | .or | .xor => masks.all id
      | _ => false
    | .not .. | .shuffle .. | .shuffle2 .. | .concat .. | .half .. | .blend .. => masks.all id
    | _ => false
  go (xs : List Inst) (h : Std.HashSet LocalId) : Std.HashSet LocalId :=
    xs.foldl (fun h i => match i with
      | .prim [d] (.vec p) args => if isTemp d && prim p (args.map (isMask h)) then h.insert d else h
      | .block _ b | .loop _ b => go b h
      | .ite _ t e => go e (go t h)
      | .switch _ _ as d => go d (as.foldl (fun h (_, b) => go b h) h)
      | _ => h) h

/-- The reduction and test behind the comparison `a op b`, if it is one. -/
def find? (rs : Std.HashMap LocalId Reduction) (op : BinOp) (a b : Operand) :
    Option (Reduction × Test) := do
  let (.local d, .imm _ k) := (a, b) | none
  let r ← rs.get? d
  return (r, ← bound r.isMax op k)

end Clever.Backend.LaneBound
