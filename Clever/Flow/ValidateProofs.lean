import Clever.Flow.ValidateRules

/-!
# Clever.Flow.ValidateProofs — the translation validator's value rules are sound

Every conclusion `Clever/Flow/Validate.lean` draws about a value goes through the functions
of `Clever/Flow/ValidateRules.lean`. This file proves each of them against the
interpreter's definition of the operations, `Interp.binNat` (SPEC-v3 §6.12):

* `binNat_lt`: every operation's result is below `2^w` when its operands are;
* `binRng_sound`: the interval `binRng` computes holds the result;
* `refineRng_sound`, `refineRng_swap`: what a comparison with a constant says;
* `selfOp_sound`: `x op x`;
* `cmpRel_sound`, `chain_sound`, `implies_sound`, `symm_sound`: comparisons as order facts
  and the rules that combine them;
* `add_comm`, `mul_comm`, `addConst_sound`, `add_reassoc`, `add_zero`, `mul_bool`: the
  rewrites `binT` applies;
* `meet_sound`, `hull_sound`: intervals from several facts and from several paths.

Standard axioms only (`proofs/validate_audit.lean`).
-/

namespace Clever.Flow.Validate

open Interp (binNat)

theorem modulus_pos (w : W) : 0 < w.modulus := by
  unfold W.modulus; exact Nat.two_pow_pos _

theorem two_le_modulus (w : W) : 2 ≤ w.modulus := by
  cases w <;> decide

theorem mask_eq (w : W) : w.mask = w.modulus - 1 := rfl

theorem lt_modulus_iff (w : W) (x : Nat) : x < w.modulus ↔ x ≤ w.mask := by
  have := modulus_pos w
  rw [mask_eq]; omega

theorem ofInt_lt (w : W) (i : Int) : w.ofInt i < w.modulus := by
  unfold W.ofInt
  have hm : (0 : Int) < (w.modulus : Int) := by exact_mod_cast modulus_pos w
  have h0 : 0 ≤ i % (w.modulus : Int) := Int.emod_nonneg _ (by omega)
  have h1 : i % (w.modulus : Int) < (w.modulus : Int) := Int.emod_lt_of_pos _ hm
  omega

theorem toNat_decide_lt (w : W) (p : Prop) [Decidable p] : (decide p).toNat < w.modulus := by
  have := two_le_modulus w
  cases decide p <;> simp [Bool.toNat] <;> omega

theorem and_lt (w : W) (x y : Nat) (hx : x < w.modulus) : x &&& y < w.modulus :=
  Nat.lt_of_le_of_lt Nat.and_le_left hx

theorem or_lt (w : W) (x y : Nat) (hx : x < w.modulus) (hy : y < w.modulus) :
    x ||| y < w.modulus := by
  unfold W.modulus at *; exact Nat.or_lt_two_pow hx hy

theorem xor_lt (w : W) (x y : Nat) (hx : x < w.modulus) (hy : y < w.modulus) :
    x ^^^ y < w.modulus := by
  unfold W.modulus at *; exact Nat.xor_lt_two_pow hx hy

theorem neg_lt (w : W) (x : Nat) : (w.modulus - x % w.modulus) % w.modulus < w.modulus :=
  Nat.mod_lt _ (modulus_pos w)

theorem sdivNat_lt (w : W) (x y : Nat) (hx : x < w.modulus) (_hy : y < w.modulus) :
    Interp.binNat.sdivNat w x y < w.modulus := by
  have hm := modulus_pos w
  have ud : ∀ a b : Nat, a < w.modulus → (if b = 0 then w.modulus - 1 else a / b) < w.modulus := by
    intro a b ha
    split
    · omega
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  unfold Interp.binNat.sdivNat
  simp only
  split
  · exact ud _ _ hx
  · exact neg_lt _ _
  · exact neg_lt _ _
  · exact ud _ _ (neg_lt _ _)

theorem sremNat_lt (w : W) (x y : Nat) (hx : x < w.modulus) (_hy : y < w.modulus) :
    Interp.binNat.sremNat w x y < w.modulus := by
  have ur : ∀ a b : Nat, a < w.modulus → (if b = 0 then a else a % b) < w.modulus := by
    intro a b ha
    split
    · exact ha
    · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha
  unfold Interp.binNat.sremNat
  simp only
  split
  · exact ur _ _ hx
  · exact neg_lt _ _
  · exact ur _ _ hx
  · exact neg_lt _ _

/-- Every operation's result is a `w`-bit value. -/
theorem binNat_lt (op : BinOp) (w : W) (x y : Nat) (hx : x < w.modulus) (hy : y < w.modulus) :
    binNat op w x y < w.modulus := by
  have hm := modulus_pos w
  cases op <;> simp only [binNat]
  all_goals first
    | exact Nat.mod_lt _ hm
    | exact toNat_decide_lt w _
    | exact ofInt_lt w _
    | exact and_lt w _ _ hx
    | exact or_lt w _ _ hx hy
    | exact xor_lt w _ _ hx hy
    | exact sdivNat_lt w _ _ hx hy
    | exact sremNat_lt w _ _ hx hy
    | skip
  -- udiv, urem, shl, lshr
  · split
    · omega
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  · split
    · exact hx
    · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
  · split
    · exact hm
    · exact Nat.mod_lt _ hm
  · split
    · exact hm
    · rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx

theorem truthRng_mem (yes no : Bool) (v : Nat) (h1 : yes = true → v = 1) (h0 : no = true → v = 0)
    (hv : v ≤ 1) : (truthRng yes no).Mem v := by
  unfold truthRng Rng.Mem
  cases yes <;> cases no <;> simp_all <;> omega

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

/-- `binRng` holds the result. -/
theorem binRng_sound (op : BinOp) (w : W) (a b : Rng) (x y : Nat)
    (ha : a.Mem x) (hb : b.Mem y) (hx : x < w.modulus) (hy : y < w.modulus) :
    (binRng op w a b).Mem (binNat op w x y) := by
  have hlt := binNat_lt op w x y hx hy
  have full : (Rng.full w).Mem (binNat op w x y) := by
    unfold Rng.full Rng.Mem; rw [← lt_modulus_iff]; exact ⟨Nat.zero_le _, hlt⟩
  have hm := modulus_pos w
  unfold Rng.Mem at ha hb
  cases op
  case add =>
    simp only [binRng]; split
    · next h =>
      have : x + y < w.modulus := by rw [mask_eq] at h; omega
      simp only [binNat, Nat.mod_eq_of_lt this, Rng.Mem]; omega
    · exact full
  case sub =>
    simp only [binRng]; split
    · next h =>
      have hv : (x + (w.modulus - y % w.modulus)) % w.modulus = x - y := by
        rw [Nat.mod_eq_of_lt hy]
        have : x + (w.modulus - y) = (x - y) + w.modulus := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [binNat, hv, Rng.Mem]
      have := modulus_pos w
      refine ⟨by omega, Nat.le_min.mpr ⟨by omega, ?_⟩⟩
      rw [← lt_modulus_iff]; omega
    · exact full
  case mul =>
    simp only [binRng]; split
    · next h =>
      have lo := Nat.mul_le_mul ha.1 hb.1
      have hi := Nat.mul_le_mul ha.2 hb.2
      have : x * y < w.modulus := by rw [mask_eq] at h; omega
      simp only [binNat, Nat.mod_eq_of_lt this, Rng.Mem]; exact ⟨lo, hi⟩
    · exact full
  case mulhiU =>
    simp only [binRng, binNat, Rng.Mem]
    refine ⟨Nat.zero_le _, Nat.le_min.mpr ⟨?_, ?_⟩⟩
    · exact Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_div_right (Nat.mul_le_mul ha.2 hb.2))
    · rw [← lt_modulus_iff]; exact Nat.mod_lt _ hm
  case and =>
    simp only [binRng, binNat, Rng.Mem]
    refine ⟨Nat.zero_le _, Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact Nat.le_trans Nat.and_le_left ha.2
    · exact Nat.le_trans Nat.and_le_right hb.2
    · rw [← lt_modulus_iff]; exact and_lt w _ _ hx
  case lshr =>
    simp only [binRng, binNat, Rng.Mem]
    split
    · next hk =>
      -- shifting by at least the width: the result and the lower bound are both 0
      have h1 : a.lo < 2 ^ w.bits := by unfold W.modulus at hx; omega
      have h2 : a.lo < 2 ^ b.hi :=
        Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
      refine ⟨?_, Nat.zero_le _⟩
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h2]
      exact Nat.le_refl _
    · refine ⟨?_, Nat.le_min.mpr ⟨?_, ?_⟩⟩
      · rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        exact Nat.le_trans (Nat.div_le_div_right ha.1)
          (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hb.2) (Nat.two_pow_pos _))
      · rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        exact Nat.le_trans (Nat.div_le_div_right ha.2)
          (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hb.1) (Nat.two_pow_pos _))
      · rw [← lt_modulus_iff, Nat.shiftRight_eq_div_pow]
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  case shl =>
    simp only [binRng]; split
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hyk : ¬ y ≥ w.bits := by omega
      have hle : x <<< y ≤ a.hi <<< b.hi := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
        exact Nat.mul_le_mul ha.2 (Nat.pow_le_pow_right (by decide) hb.2)
      have hlt : x <<< y < w.modulus := by rw [← lt_modulus_iff] at *; omega
      simp only [binNat, hyk, ↓reduceIte, Nat.mod_eq_of_lt hlt, Rng.Mem]
      refine ⟨?_, hle⟩
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      exact Nat.mul_le_mul ha.1 (Nat.pow_le_pow_right (by decide) hb.1)
    · exact full
  case udiv =>
    simp only [binRng]; split
    · next h =>
      have hy0 : y ≠ 0 := by omega
      simp only [binNat, hy0, ↓reduceIte, Rng.Mem]
      refine ⟨Nat.le_trans (Nat.div_le_div_right ha.1) (Nat.div_le_div_left hb.2 (by omega)),
        Nat.le_min.mpr ⟨Nat.le_trans (Nat.div_le_div_right ha.2) (Nat.div_le_div_left hb.1 h), ?_⟩⟩
      rw [← lt_modulus_iff]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    · exact full
  case urem =>
    simp only [binRng]; split
    · next h =>
      have hy0 : y ≠ 0 := by omega
      simp only [binNat, hy0, ↓reduceIte, Rng.Mem]
      have h1 : x % y < y := Nat.mod_lt _ (by omega)
      have h2 : x % y ≤ x := Nat.mod_le _ _
      refine ⟨Nat.zero_le _, Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨by omega, by omega⟩, ?_⟩⟩
      rw [← lt_modulus_iff]; omega
    · exact full
  case ult =>
    simp only [binRng, binNat]
    exact truthRng_mem _ _ _ (fun h => by simp at h; simp; omega)
      (fun h => by simp at h; simp; omega) (toNat_le_one _)
  case ule =>
    simp only [binRng, binNat]
    exact truthRng_mem _ _ _ (fun h => by simp at h; simp; omega)
      (fun h => by simp at h; simp; omega) (toNat_le_one _)
  case ugt =>
    simp only [binRng, binNat]
    exact truthRng_mem _ _ _ (fun h => by simp at h; simp; omega)
      (fun h => by simp at h; simp; omega) (toNat_le_one _)
  case uge =>
    simp only [binRng, binNat]
    exact truthRng_mem _ _ _ (fun h => by simp at h; simp; omega)
      (fun h => by simp at h; simp; omega) (toNat_le_one _)
  case eq =>
    simp only [binRng, binNat]
    exact truthRng_mem _ _ _ (fun h => by simp at h; simp; omega)
      (fun h => by simp at h; simp; omega) (toNat_le_one _)
  case ne =>
    simp only [binRng, binNat]
    exact truthRng_mem _ _ _ (fun h => by simp at h; simp; omega)
      (fun h => by simp at h; simp; omega) (toNat_le_one _)
  case slt | sle | sgt | sge =>
    simp only [binRng, binNat, Rng.Mem]; exact ⟨Nat.zero_le _, toNat_le_one _⟩
  all_goals exact full

/-- `x op x` is `selfOp op` whatever `x` is. -/
theorem selfOp_sound (op : BinOp) (w : W) (x v : Nat) (h : selfOp op = some v) :
    binNat op w x x = v := by
  cases op <;> simp only [selfOp, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [binNat]
  all_goals first
    | simp
    | skip
  -- sub
  have hm := modulus_pos w
  have : x + (w.modulus - x % w.modulus) = w.modulus * (x / w.modulus + 1) := by
    have := Nat.div_add_mod x w.modulus
    have := Nat.mod_lt x hm
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.mul_mod_right]

/-- A comparison with a constant that came out `truth` narrows the other operand. -/
theorem refineRng_sound (op : BinOp) (w : W) (n x : Nat) (truth : Bool) (r : Rng)
    (hr : r.Mem x) (h : binNat op w x n = truth.toNat) :
    (refineRng op n truth r).Mem x := by
  unfold Rng.Mem at hr
  cases op <;> cases truth <;> simp only [refineRng, binNat, Rng.Mem] at h ⊢ <;>
    first
    | exact hr
    | (simp at h; split <;> simp_all <;> omega)
    | (simp at h; omega)

theorem refineRng_swap (op op' : BinOp) (w : W) (n x : Nat) (h : swapCmp op = some op') :
    binNat op w n x = binNat op' w x n := by
  cases op <;> simp only [swapCmp, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [binNat, GT.gt, GE.ge] <;>
    first
    | rfl
    | (by_cases h : n = x <;> simp [h, Ne, eq_comm])

theorem toNat_inj (a b : Bool) (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

/-- A comparison's truth as an order fact. -/
theorem cmpRel_sound (op : BinOp) (w : W) (x y : Nat) (truth : Bool) (r : Rel) (flip : Bool)
    (hc : cmpRel op truth = some (r, flip)) (h : binNat op w x y = truth.toNat) :
    if flip then relSem r y x else relSem r x y := by
  cases op <;> cases truth <;> simp only [cmpRel, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at hc <;> obtain ⟨rfl, rfl⟩ := hc <;> simp only [binNat] at h <;>
    have h' := toNat_inj _ _ h <;> simp only [relSem, Bool.false_eq_true, ↓reduceIte] <;>
    first
    | (have := of_decide_eq_true h'; omega)
    | (have := of_decide_eq_false h'; omega)

theorem chain_sound (r₁ r₂ r₃ : Rel) (x m y : Nat) (h : relChain r₁ r₂ = some r₃)
    (h₁ : relSem r₁ x m) (h₂ : relSem r₂ m y) : relSem r₃ x y := by
  cases r₁ <;> cases r₂ <;> simp only [relChain, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp only [relSem] at h₁ h₂ ⊢ <;> omega

theorem implies_sound (r r' : Rel) (x y : Nat) (h : relImplies r r' = true) (hr : relSem r x y) :
    relSem r' x y := by
  cases r <;> cases r' <;> simp only [relImplies] at h <;>
    first
    | exact absurd h (by decide)
    | (simp only [relSem] at hr ⊢; omega)

/-- The symmetric reading `holdsRel` uses for `=` and `≠`: a fact `y r x` gives `x = y`
(from `=`) or `x ≠ y` (from `=`, `≠` or `<`). -/
theorem symm_sound (r r' : Rel) (x y : Nat) (h : r' = r ∨ (r = .ne ∧ r' = .lt))
    (hr : r = .eq ∨ r = .ne) (h' : relSem r' y x) : relSem r x y := by
  rcases hr with rfl | rfl <;> rcases h with rfl | ⟨h1, rfl⟩ <;> simp_all [relSem] <;> omega

theorem add_comm (w : W) (x y : Nat) : binNat .add w x y = binNat .add w y x := by
  simp only [binNat, Nat.add_comm]

theorem mul_comm (w : W) (x y : Nat) : binNat .mul w x y = binNat .mul w y x := by
  simp only [binNat, Nat.mul_comm]

theorem and_comm (w : W) (x y : Nat) : binNat .and w x y = binNat .and w y x := by
  simp only [binNat, Nat.and_comm]

theorem or_comm (w : W) (x y : Nat) : binNat .or w x y = binNat .or w y x := by
  simp only [binNat, Nat.or_comm]

theorem xor_comm (w : W) (x y : Nat) : binNat .xor w x y = binNat .xor w y x := by
  simp only [binNat, Nat.xor_comm]

theorem eq_comm' (w : W) (x y : Nat) : binNat .eq w x y = binNat .eq w y x := by
  simp only [binNat]; by_cases h : x = y <;> simp [h, eq_comm]

theorem ne_comm' (w : W) (x y : Nat) : binNat .ne w x y = binNat .ne w y x := by
  simp only [binNat]; by_cases h : x = y <;> simp [h, eq_comm]

/-- `(x + c₁) + c₂ = x + addConst c₁ c₂`. -/
theorem addConst_sound (w : W) (x c₁ c₂ : Nat) :
    binNat .add w (binNat .add w x c₁) c₂ = binNat .add w x (addConst w c₁ c₂) := by
  simp only [binNat, addConst]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- `(x + c) + y = (x + y) + c`. -/
theorem add_reassoc (w : W) (x c y : Nat) :
    binNat .add w (binNat .add w x c) y = binNat .add w (binNat .add w x y) c := by
  simp only [binNat]
  rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

theorem add_zero (w : W) (x : Nat) (hx : x < w.modulus) : binNat .add w x 0 = x := by
  simp only [binNat, Nat.add_zero, Nat.mod_eq_of_lt hx]

/-- `zext(c) * y` for a boolean `c` is `c ? y : 0`. -/
theorem mul_bool (w : W) (c y : Nat) (hc : c ≤ 1) (hy : y < w.modulus) :
    binNat .mul w c y = if c ≠ 0 then y else 0 := by
  simp only [binNat]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h <;> subst h <;> simp [Nat.mod_eq_of_lt hy]

theorem meet_sound (a b : Rng) (x : Nat) (ha : a.Mem x) (hb : b.Mem x) : (Rng.meet a b).Mem x := by
  unfold Rng.Mem at *; unfold Rng.meet; simp only; omega

theorem hull_sound (a b : Rng) (x : Nat) (h : a.Mem x ∨ b.Mem x) : (Rng.hull a b).Mem x := by
  unfold Rng.Mem at *; unfold Rng.hull; simp only; omega

/-! ## Path facts

`holdsRelL` and `decideCmpL` decide comparisons from the order facts known on a path. They
are sound for every valuation `ν` of the terms under which every recorded fact holds. -/

/-- A comparison's truth from an order fact: the converse of `cmpRel_sound`. -/
theorem cmpRel_complete (op : BinOp) (w : W) (x y : Nat) (truth : Bool) (r : Rel) (flip : Bool)
    (hc : cmpRel op truth = some (r, flip)) (h : if flip then relSem r y x else relSem r x y) :
    binNat op w x y = truth.toNat := by
  cases op <;> cases truth <;> simp only [cmpRel, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at hc <;> obtain ⟨rfl, rfl⟩ := hc <;>
    simp only [relSem, Bool.false_eq_true, ↓reduceIte] at h <;> simp only [binNat] <;>
    (by_cases hxy : x = y <;> by_cases hlt : x < y <;> simp_all <;> omega)

theorem holdsRelL_sound (look : Nat → List (Rel × Nat)) (ν : Nat → Nat)
    (hl : ∀ a p, p ∈ look a → relSem p.1 (ν a) (ν p.2)) (r : Rel) (x y : Nat)
    (h : holdsRelL look r x y = true) : relSem r (ν x) (ν y) := by
  unfold holdsRelL at h
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨⟨r', y'⟩, hm, hy, hi⟩ | ⟨hr, ⟨r', x'⟩, hm, hx, hs⟩) |
      ⟨⟨r1, m⟩, hm, ⟨r2, y'⟩, hm2, hy, hc⟩
  · rw [beq_iff_eq] at hy; subst hy
    exact implies_sound _ _ _ _ hi (hl _ _ hm)
  · rw [beq_iff_eq] at hx; subst hx
    have h' := hl _ _ hm
    simp only at h' hs
    cases r <;> cases r' <;> simp only [relSem] at h' ⊢ <;>
      first | omega | exact absurd hr (by decide) | exact absurd hs (by decide)
  · rw [beq_iff_eq] at hy; subst hy
    simp only at hc
    split at hc
    · next r3 hr3 =>
      exact implies_sound _ _ _ _ hc (chain_sound _ _ _ _ _ _ hr3 (hl _ _ hm) (hl _ _ hm2))
    · exact absurd hc (by decide)

theorem cmpSide_sound (look : Nat → List (Rel × Nat)) (ν : Nat → Nat)
    (hl : ∀ a p, p ∈ look a → relSem p.1 (ν a) (ν p.2)) (op : BinOp) (w : W) (a b : Nat)
    (truth : Bool) (h : cmpSide look op a b truth = true) :
    binNat op w (ν a) (ν b) = truth.toNat := by
  unfold cmpSide at h
  split at h
  · next r flip hc =>
    apply cmpRel_complete op w _ _ truth r flip hc
    cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      exact holdsRelL_sound look ν hl _ _ _ h
  · exact absurd h (by decide)

/-- `decideCmpL` settles `a op b` only as it is. -/
theorem decideCmpL_sound (look : Nat → List (Rel × Nat)) (ν : Nat → Nat)
    (hl : ∀ a p, p ∈ look a → relSem p.1 (ν a) (ν p.2)) (op : BinOp) (w : W) (a b : Nat)
    (v : Bool) (h : decideCmpL look op a b = some v) : binNat op w (ν a) (ν b) = v.toNat := by
  unfold decideCmpL at h
  by_cases ht : cmpSide look op a b true = true
  · rw [if_pos ht] at h; cases h; exact cmpSide_sound look ν hl op w a b true ht
  · rw [if_neg ht] at h
    by_cases hf : cmpSide look op a b false = true
    · rw [if_pos hf] at h; cases h; exact cmpSide_sound look ν hl op w a b false hf
    · rw [if_neg hf] at h; cases h

/-- A wrapped sum that is at least one of its operands did not wrap (the overflow check of `+`;
used by `Recheck.form`, for either operand by `add_comm`). -/
theorem add_exact (w : W) (a b : Nat) (ha : a < 2 ^ w.bits) (hb : b < 2 ^ w.bits)
    (h : binNat .ult w (binNat .add w a b) a = 0) : binNat .add w a b = a + b := by
  have hm : (a + b) % 2 ^ w.bits = a + b ∨ (2 ^ w.bits ≤ a + b ∧ (a + b) % 2 ^ w.bits = a + b - 2 ^ w.bits) := by
    by_cases hlt : a + b < 2 ^ w.bits
    · exact .inl (Nat.mod_eq_of_lt hlt)
    · refine .inr ⟨by omega, ?_⟩
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have h' : ¬ (a + b) % 2 ^ w.bits < a := by
    intro hc
    have : binNat .ult w (binNat .add w a b) a = 1 := by
      show (decide _).toNat = 1
      rw [decide_eq_true (show binNat .add w a b < a from hc)]; rfl
    omega
  show (a + b) % 2 ^ w.bits = a + b
  omega

/-- A sum is exact or wrapped once: the two cases of `Recheck.splitSums`. -/
theorem add_split (w : W) (a b : Nat) (ha : a < 2 ^ w.bits) (hb : b < 2 ^ w.bits) :
    binNat .add w a b = a + b ∨ binNat .add w a b + 2 ^ w.bits = a + b := by
  by_cases hlt : a + b < 2 ^ w.bits
  · exact .inl (Nat.mod_eq_of_lt hlt)
  · right
    have h : binNat .add w a b = a + b - 2 ^ w.bits := by
      show (a + b) % 2 ^ w.bits = _
      rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    omega

/-- A wrapped sum below one of its operands did wrap: the other reading of the overflow check
(`Recheck.wrapCase`). -/
theorem add_wraps (w : W) (a b : Nat)
    (h : binNat .ult w (binNat .add w a b) a = 1) : 2 ^ w.bits ≤ a + b := by
  by_cases hlt : a + b < 2 ^ w.bits
  · have hs : binNat .add w a b = a + b := Nat.mod_eq_of_lt hlt
    rw [hs] at h
    have h0 : binNat .ult w (a + b) a = 0 := by
      show (decide _).toNat = 0
      rw [decide_eq_false (by omega : ¬ a + b < a)]; rfl
    omega
  · omega

/-- A product whose high half is 0 did not wrap (the overflow check of `*`; used by
`Recheck.form`). -/
theorem mul_exact (w : W) (a b : Nat) (ha : a < 2 ^ w.bits) (hb : b < 2 ^ w.bits)
    (h : binNat .mulhiU w a b = 0) : binNat .mul w a b = a * b := by
  have hm : 0 < 2 ^ w.bits := Nat.two_pow_pos _
  have hq : a * b / 2 ^ w.bits < 2 ^ w.bits := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha hb)
  have h0 : a * b / 2 ^ w.bits = 0 := by
    have h1 : a * b / 2 ^ w.bits % 2 ^ w.bits = 0 := h
    rwa [Nat.mod_eq_of_lt hq] at h1
  exact Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff_lt hm).1 h0)

/-- A product whose high half is not 0 did wrap (`Recheck.wrapCase`). -/
theorem mul_wraps (w : W) (a b : Nat) (h : binNat .mulhiU w a b ≠ 0) : 2 ^ w.bits ≤ a * b := by
  by_cases hlt : a * b < 2 ^ w.bits
  · refine absurd ?_ h
    show a * b / 2 ^ w.bits % 2 ^ w.bits = 0
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
  · omega

theorem one_le_mask (w : W) : 1 ≤ w.mask := by cases w <;> decide

theorem truthRng_hi (yes no : Bool) : (truthRng yes no).hi ≤ 1 := by
  unfold truthRng; cases yes <;> cases no <;> simp

/-- The upper bound of `binRng` is a value of the width, whatever the operands' intervals. -/
theorem binRng_hi_le (op : BinOp) (w : W) (a b : Rng) : (binRng op w a b).hi ≤ w.mask := by
  have h1 := one_le_mask w
  cases op <;> simp only [binRng]
  all_goals first
    | (split <;> simp_all [Rng.full] <;> omega)
    | (simp only [Rng.full]; omega)
    | exact Nat.min_le_right _ _
    | exact Nat.le_trans (truthRng_hi _ _) h1
    | omega
    | skip

end Clever.Flow.Validate
