import Clever.Flow.SwitchFold
import Clever.Flow.Interp

/-!
# Clever.Flow.SwitchFoldProofs — what `SwitchFold` computes about a chain of tests is right

`SwitchFold` reads each test of an `if`/`else if` chain as a set of keys and makes one `switch`
of them. Proven here, against the normative arithmetic (`Interp.binNat`) and `Inst.pick`:

* `cmpBV_holds`, `swapOp_spec`: a comparison of `x` with a constant is the key set or the
  interval `cmpBV` gives, at every width, whichever side the constant is on;
* `range_holds`, `or_holds`, `and_holds`: so are intervals, `||` and `&&` of such sets;
* `pick_armsOf`: the arms of the switch (keys of the width only, each once, none an earlier
  test took, no empty arm) run the code of the first test of the chain that holds, or the
  default when none does.

Not proven: that the prefix walk (`evalPre`) and the surgery on the instruction list mean what
they say; the pass stays "tested, not validated" in the trust report (SPEC-v3 §6.15).
-/

namespace Clever.Flow.SwitchFold

/-- Is the condition `b` true when the scrutinee holds `v`? (A number is no condition.) -/
def BV.holds (v : Nat) : BV → Bool
  | .inSet _ _ ks => ks.contains v
  | .rng _ _ lo hi => decide (lo ≤ v) && decide (v ≤ hi)
  | .const b => b
  | .num _ => false

theorem range_holds (x : LocalId) (w : W) (lo hi v : Nat) :
    (BV.range x w lo hi).holds v = (decide (lo ≤ v) && decide (v ≤ hi)) := by
  unfold BV.range
  split
  · rename_i h
    simp only [BV.holds]
    symm
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  · split
    · simp only [BV.holds]
      rw [Bool.eq_iff_iff]
      simp only [List.contains_iff_mem, List.mem_range'_1, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · rfl

theorem or_holds (v : Nat) {a b c : BV} (h : a.or b = some c) :
    c.holds v = (a.holds v || b.holds v) := by
  unfold BV.or at h
  split at h
  · split at h
    · cases h
      simp only [BV.holds]
      rw [Bool.eq_iff_iff]
      simp only [List.contains_iff_mem, List.mem_append, List.mem_filter, Bool.or_eq_true,
        Bool.not_eq_true']
      rw [← Bool.not_eq_true, List.contains_iff_mem]
      by_cases hv : v ∈ (by assumption : List Nat) <;> grind
    · cases h
  all_goals first
    | (cases h; simp [BV.holds])
    | cases h

theorem and_holds (v : Nat) {a b c : BV} (h : a.and b = some c) :
    c.holds v = (a.holds v && b.holds v) := by
  rcases a with ⟨x, w, a⟩ | ⟨x, w, lo, hi⟩ | (_ | _) | n <;>
    rcases b with ⟨y, w', b⟩ | ⟨y, w', lo', hi'⟩ | (_ | _) | m <;>
    simp only [BV.and, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
  case inSet.inSet | inSet.rng | rng.inSet =>
    obtain ⟨_, rfl⟩ := h
    rw [Bool.eq_iff_iff]
    simp [BV.holds, and_comm]
  case rng.rng =>
    obtain ⟨_, rfl⟩ := h
    rw [range_holds, Bool.eq_iff_iff]
    simp only [BV.holds, Bool.and_eq_true, decide_eq_true_eq]
    omega
  all_goals (subst h; simp [BV.holds])

/-- The condition `cmpBV` gives for `x op k` is the comparison, for every value of the width. -/
theorem cmpBV_holds (op : BinOp) (x : LocalId) (w : W) (k v : Nat) (hv : v < 2 ^ w.bits)
    {b : BV} (h : cmpBV op x w k = some b) : (b.holds v).toNat = Interp.binNat op w v k := by
  unfold cmpBV at h
  split at h
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  · subst h
    simp only [BV.holds, Interp.binNat]
    congr 1
    rw [Bool.eq_iff_iff]
    simp
  · subst h
    simp only [Interp.binNat]
    congr 1
    split
    · rename_i hk
      have : k = 0 := by simpa using hk
      subst this
      simp [BV.holds]
    · rename_i hk
      have : k ≠ 0 := by simpa using hk
      rw [range_holds, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  all_goals
    subst h
    simp only [Interp.binNat]
    congr 1
    rw [range_holds, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- `k op x` is `x op' k`. -/
theorem swapOp_spec (w : W) (a b : Nat) {op op' : BinOp} (h : swapOp op = some op') :
    Interp.binNat op w a b = Interp.binNat op' w b a := by
  unfold swapOp at h
  split at h
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals simp only [Interp.binNat]
  all_goals congr 1
  all_goals rw [Bool.eq_iff_iff]
  all_goals simp only [decide_eq_true_eq]
  all_goals omega

/-- The switch runs what the chain of tests runs: for a value of the width that no test before
the chain (`seen`) took, the arms `armsOf` makes pick the code of the first test that holds. -/
theorem pick_armsOf (w : W) (v : Nat) (hv : v < 2 ^ w.bits) (d : List Inst) :
    ∀ (lv : List (List Nat × List Inst)) (seen : List Nat), v ∉ seen →
      Inst.pick v (armsOf w seen lv) d = Inst.pick v lv d
  | [], _, _ => rfl
  | (ks, b) :: rest, seen, hs => by
    have key : v ∈ (ks.filter (· < 2 ^ w.bits)).eraseDups.filter (!seen.contains ·) ↔ v ∈ ks := by
      simp [List.mem_filter, List.mem_eraseDups, hv, hs]
    simp only [armsOf, Inst.pick]
    split
    · rename_i he
      have hk : v ∉ ks := fun hm => by
        have := key.mpr hm
        rw [List.isEmpty_iff.mp he] at this
        cases this
      rw [ite_eq_right (by simpa using hk)]
      exact pick_armsOf w v hv d rest seen hs
    · simp only [Inst.pick, List.contains_iff_mem, key]
      by_cases hk : v ∈ ks
      · simp [hk]
      · simp only [hk, ite_false]
        refine pick_armsOf w v hv d rest _ ?_
        rw [List.mem_append]
        exact fun h => h.elim hs fun h => hk (key.mp h)

end Clever.Flow.SwitchFold
