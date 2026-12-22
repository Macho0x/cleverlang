import Clever.Kernel.Term

/-!
# Clever.Kernel.Rules — substitution and the meaning-level lemmas behind the proof rules

The kernel's rules beyond `bv` (SPEC-v3 §9.3 K2, `Clever/Kernel/Kernel.lean`) are justified by
four facts about `den`, proved here:

* **congruence** (`den_replace_congr`): replacing every read of a variable `y` by `s₁` or by
  `s₂` gives terms with the same meaning wherever `s₁` and `s₂` have the same meaning. This
  is what `rewrite` with an equational law needs;
* **substitution** (`den_replace`): replacing `y` by a term that cannot trap means evaluating
  the original term under the assignment that gives `y` the value of that term. This is what
  instantiating a proven law (`inst`, a law used as a lemma) needs;
* **locality** (`den_congr_reads`): a term's meaning depends only on the variables it reads,
  at the widths it reads them;
* **closed terms** (`den_closed`): a term without variables means the same under every
  assignment (`eval`, the leaves of `decide`).

`Tm.replace` keeps the replacing term as it is when it is read at its own width, and wraps
it in a `cast` otherwise, so that a law instantiated with the arguments of a call reproduces,
node for node, the term `fromCore` builds for the call.
-/

namespace Clever.Kernel

open Std.Tactic.BVDecide

/-- The value variable `i` has when read at width `w`. -/
abbrev read (A : Env) (i w : Nat) : BitVec w := (A.get i).bv.truncate w

/-- Replace every read of variable `y` by `s` (cast to the width it is read at). -/
def Tm.replace : Tm t → Nat → Tm (.bv v) → Tm t
  | .var i w, y, s => if i = y then (if h : v = w then h ▸ s else .cast w s) else .var i w
  | .lit w n, _, _ => .lit w n
  | .blit b, _, _ => .blit b
  | .bin op a b, y, s => .bin op (a.replace y s) (b.replace y s)
  | .not a, y, s => .not (a.replace y s)
  | .cast w a, y, s => .cast w (a.replace y s)
  | .extract lo len a, y, s => .extract lo len (a.replace y s)
  | .cmp op a b, y, s => .cmp op (a.replace y s) (b.replace y s)
  | .bnot a, y, s => .bnot (a.replace y s)
  | .band a b, y, s => .band (a.replace y s) (b.replace y s)
  | .bor a b, y, s => .bor (a.replace y s) (b.replace y s)
  | .beq a b, y, s => .beq (a.replace y s) (b.replace y s)
  | .ite c a b, y, s => .ite (c.replace y s) (a.replace y s) (b.replace y s)
  | .assert c a, y, s => .assert (c.replace y s) (a.replace y s)
  | .seq a b, y, s => .seq (a.replace y s) (b.replace y s)

/-- No `assert` anywhere: the term never traps. -/
def Tm.total : Tm t → Bool
  | .var .. | .lit .. | .blit _ => true
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .seq a b => a.total && b.total
  | .not a | .cast _ a | .extract _ _ a | .bnot a => a.total
  | .ite c a b => c.total && a.total && b.total
  | .assert .. => false

/-- One more than the largest variable index (0 for a closed term). -/
def Tm.varBound : Tm t → Nat
  | .var i _ => i + 1
  | .lit .. | .blit _ => 0
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .seq a b =>
    max a.varBound b.varBound
  | .not a | .cast _ a | .extract _ _ a | .bnot a => a.varBound
  | .ite c a b => max c.varBound (max a.varBound b.varBound)
  | .assert c a => max c.varBound a.varBound

/-- Every read of variable `y` is at width `w`. -/
def Tm.readsOnlyAt (y w : Nat) : Tm t → Bool
  | .var i v => i != y || v == w
  | .lit .. | .blit _ => true
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .seq a b =>
    a.readsOnlyAt y w && b.readsOnlyAt y w
  | .not a | .cast _ a | .extract _ _ a | .bnot a => a.readsOnlyAt y w
  | .ite c a b => c.readsOnlyAt y w && a.readsOnlyAt y w && b.readsOnlyAt y w
  | .assert c a => c.readsOnlyAt y w && a.readsOnlyAt y w

/-- The variables a term reads, with their widths. -/
def Tm.Reads : Tm t → Nat → Nat → Prop
  | .var i v, j, w => i = j ∧ v = w
  | .lit .., _, _ | .blit _, _, _ => False
  | .bin _ a b, j, w | .cmp _ a b, j, w | .band a b, j, w | .bor a b, j, w | .beq a b, j, w
  | .seq a b, j, w => a.Reads j w ∨ b.Reads j w
  | .not a, j, w | .cast _ a, j, w | .extract _ _ a, j, w | .bnot a, j, w => a.Reads j w
  | .ite c a b, j, w => c.Reads j w ∨ a.Reads j w ∨ b.Reads j w
  | .assert c a, j, w => c.Reads j w ∨ a.Reads j w

/-! ## Locality and closed terms -/

theorem den_congr_reads (A B : Env) : ∀ {t : Ty} (x : Tm t),
    (∀ j w, x.Reads j w → read A j w = read B j w) → den A x = den B x := by
  intro t x
  induction x with
  | var i w =>
    intro h
    have := h i w ⟨rfl, rfl⟩
    simp only [read] at this
    simp only [den, this]
  | lit => intro _; rfl
  | blit => intro _; rfl
  | bin op a b iha ihb =>
    intro h; simp only [den, iha (fun j w r => h j w (Or.inl r)), ihb (fun j w r => h j w (Or.inr r))]
  | not a ih => intro h; simp only [den, ih h]
  | cast v a ih => intro h; simp only [den, ih h]
  | extract lo len a ih => intro h; simp only [den, ih h]
  | cmp op a b iha ihb =>
    intro h; simp only [den, iha (fun j w r => h j w (Or.inl r)), ihb (fun j w r => h j w (Or.inr r))]
  | bnot a ih => intro h; simp only [den, ih h]
  | band a b iha ihb =>
    intro h; simp only [den, iha (fun j w r => h j w (Or.inl r)), ihb (fun j w r => h j w (Or.inr r))]
  | bor a b iha ihb =>
    intro h; simp only [den, iha (fun j w r => h j w (Or.inl r)), ihb (fun j w r => h j w (Or.inr r))]
  | beq a b iha ihb =>
    intro h; simp only [den, iha (fun j w r => h j w (Or.inl r)), ihb (fun j w r => h j w (Or.inr r))]
  | ite c a b ihc iha ihb =>
    intro h
    simp only [den, ihc (fun j w r => h j w (Or.inl r)), iha (fun j w r => h j w (Or.inr (Or.inl r))),
      ihb (fun j w r => h j w (Or.inr (Or.inr r)))]
  | assert c a ihc iha =>
    intro h; simp only [den, ihc (fun j w r => h j w (Or.inl r)), iha (fun j w r => h j w (Or.inr r))]
  | seq a b iha ihb =>
    intro h; simp only [den, iha (fun j w r => h j w (Or.inl r)), ihb (fun j w r => h j w (Or.inr r))]

theorem den_closed (A B : Env) {t : Ty} (x : Tm t) (h : x.varBound = 0) : den A x = den B x := by
  apply den_congr_reads
  intro j w r
  exfalso
  induction x with
  | var i v => simp [Tm.varBound] at h
  | lit => exact r
  | blit => exact r
  | bin _ a b iha ihb | cmp _ a b iha ihb | band a b iha ihb | bor a b iha ihb
  | beq a b iha ihb | seq a b iha ihb =>
    simp only [Tm.varBound, Nat.max_eq_zero_iff] at h
    rcases r with r | r
    · exact iha h.1 r
    · exact ihb h.2 r
  | not a ih | cast _ a ih | extract _ _ a ih | bnot a ih => exact ih h r
  | ite c a b ihc iha ihb =>
    simp only [Tm.varBound, Nat.max_eq_zero_iff] at h
    rcases r with r | r | r
    · exact ihc h.1 r
    · exact iha h.2.1 r
    · exact ihb h.2.2 r
  | assert c a ihc iha =>
    simp only [Tm.varBound, Nat.max_eq_zero_iff] at h
    rcases r with r | r
    · exact ihc h.1 r
    · exact iha h.2 r

theorem reads_lt : ∀ {t : Ty} (x : Tm t) {j w : Nat}, x.Reads j w → j < x.varBound := by
  intro t x
  induction x with
  | var i v => intro j w r; simp only [Tm.Reads] at r; simp [Tm.varBound, r.1]
  | lit => intro _ _ r; exact r.elim
  | blit => intro _ _ r; exact r.elim
  | bin _ a b iha ihb | cmp _ a b iha ihb | band a b iha ihb | bor a b iha ihb
  | beq a b iha ihb | seq a b iha ihb =>
    intro j w r; simp only [Tm.varBound]
    rcases r with r | r
    · have := iha r; omega
    · have := ihb r; omega
  | not a ih | cast _ a ih | extract _ _ a ih | bnot a ih => intro j w r; exact ih r
  | ite c a b ihc iha ihb =>
    intro j w r; simp only [Tm.varBound]
    rcases r with r | r | r
    · have := ihc r; omega
    · have := iha r; omega
    · have := ihb r; omega
  | assert c a ihc iha =>
    intro j w r; simp only [Tm.varBound]
    rcases r with r | r
    · have := ihc r; omega
    · have := iha r; omega

theorem reads_only (y w : Nat) : ∀ {t : Ty} (x : Tm t), x.readsOnlyAt y w = true →
    ∀ {v}, x.Reads y v → v = w := by
  intro t x
  induction x with
  | var i u =>
    intro h v r
    simp only [Tm.readsOnlyAt, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    simp only [Tm.Reads] at r
    rcases h with h | h
    · exact absurd r.1 h
    · rw [← r.2, h]
  | lit => intro _ _ r; exact r.elim
  | blit => intro _ _ r; exact r.elim
  | bin _ a b iha ihb | cmp _ a b iha ihb | band a b iha ihb | bor a b iha ihb
  | beq a b iha ihb | seq a b iha ihb =>
    intro h v r
    simp only [Tm.readsOnlyAt, Bool.and_eq_true] at h
    rcases r with r | r
    · exact iha h.1 r
    · exact ihb h.2 r
  | not a ih | cast _ a ih | extract _ _ a ih | bnot a ih => intro h v r; exact ih h r
  | ite c a b ihc iha ihb =>
    intro h v r
    simp only [Tm.readsOnlyAt, Bool.and_eq_true] at h
    rcases r with r | r | r
    · exact ihc h.1.1 r
    · exact iha h.1.2 r
    · exact ihb h.2 r
  | assert c a ihc iha =>
    intro h v r
    simp only [Tm.readsOnlyAt, Bool.and_eq_true] at h
    rcases r with r | r
    · exact ihc h.1 r
    · exact iha h.2 r

/-! ## Total terms -/

theorem ok_total (A : Env) : ∀ {t : Ty} (x : Tm t), x.total = true → ok A x = true := by
  intro t x
  induction x with
  | var | lit | blit => intro _; rfl
  | bin _ a b iha ihb | cmp _ a b iha ihb | beq a b iha ihb | seq a b iha ihb =>
    intro h; simp only [Tm.total, Bool.and_eq_true] at h; simp [ok, iha h.1, ihb h.2]
  | band a b iha ihb | bor a b iha ihb =>
    intro h; simp only [Tm.total, Bool.and_eq_true] at h; simp [ok, iha h.1, ihb h.2]
  | not a ih | cast _ a ih | extract _ _ a ih | bnot a ih => intro h; simp [ok, ih h]
  | ite c a b ihc iha ihb =>
    intro h; simp only [Tm.total, Bool.and_eq_true] at h; simp [ok, ihc h.1.1, iha h.1.2, ihb h.2]
  | assert => intro h; simp [Tm.total] at h

theorem den_total (A : Env) {t : Ty} (x : Tm t) (h : x.total = true) : den A x = some (val A x) := by
  rw [den_eq, ok_total A x h]; rfl

/-! ## Congruence -/

theorem den_replace_congr (A : Env) (y : Nat) {v : Nat} (s₁ s₂ : Tm (.bv v))
    (hs : den A s₁ = den A s₂) : ∀ {t : Ty} (x : Tm t),
    den A (x.replace y s₁) = den A (x.replace y s₂) := by
  intro t x
  induction x with
  | var i w =>
    simp only [Tm.replace]
    split
    · split
      · rename_i h; subst h; exact hs
      · simp only [den, hs]
    · rfl
  | lit => rfl
  | blit => rfl
  | bin _ a b iha ihb | cmp _ a b iha ihb | band a b iha ihb | bor a b iha ihb
  | beq a b iha ihb | seq a b iha ihb => simp only [Tm.replace, den, iha, ihb]
  | not a ih | cast _ a ih | extract _ _ a ih | bnot a ih => simp only [Tm.replace, den, ih]
  | ite c a b ihc iha ihb => simp only [Tm.replace, den, ihc, iha, ihb]
  | assert c a ihc iha => simp only [Tm.replace, den, ihc, iha]

/-! ## Substitution -/

/-- Local copies of `Lean.RArray.{ofFn, ofArray, get_ofFn}` (from `Lean.Data.RArray`) in
`Clever.Lean.RArray` so the kernel and proof tactics do not import the Lean elaborator,
while avoiding name collisions with `_root_.Lean.RArray.*` when `Lean.Data.RArray` is also
imported (e.g. by `Clever.Flow.BitEval`). -/
def _root_.Clever.Lean.RArray.ofFn {α : Type} {n : Nat} (f : Fin n → α) (h : 0 < n) : Lean.RArray α :=
  go 0 n h (Nat.le_refl _)
where
  go (lb ub : Nat) (h1 : lb < ub) (h2 : ub ≤ n) : Lean.RArray α :=
    if h : lb + 1 = ub then
      .leaf (f ⟨lb, Nat.lt_of_lt_of_le h1 h2⟩)
    else
      let mid := (lb + ub) / 2
      .branch mid (go lb mid (by omega) (by omega)) (go mid ub (by omega) h2)

def _root_.Clever.Lean.RArray.ofArray {α : Type} (xs : Array α) (h : 0 < xs.size) : Lean.RArray α :=
  _root_.Clever.Lean.RArray.ofFn (xs[·]) h

theorem _root_.Clever.Lean.RArray.get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (h : 0 < n) (i : Fin n) :
    (_root_.Clever.Lean.RArray.ofFn f h).get i = f i :=
  go 0 n h (Nat.le_refl _) (Nat.zero_le _) i.2
where
  go lb ub h1 h2 (h3 : lb ≤ i.val) (h4 : i.val < ub) :
      (_root_.Clever.Lean.RArray.ofFn.go f lb ub h1 h2).get i = f i := by
    unfold _root_.Clever.Lean.RArray.ofFn.go
    split
    · simp only [Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl]
      congr
      omega
    · simp only [Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl]
      split
      · rw [← Lean.RArray.get_eq_getImpl]; exact go lb ((lb + ub) / 2) (by omega) (by omega) h3 (by omega)
      · rw [← Lean.RArray.get_eq_getImpl]; exact go ((lb + ub) / 2) ub (by omega) h2 (by omega) h4
  termination_by ub - lb

/-- `A` with variable `y` set to the `v`-bit word `x`, over the variables below `n`. -/
def Env.upd (A : Env) (n y : Nat) (x : BitVec v) : Env :=
  Lean.RArray.ofFn (n := n + 1) (fun j => if j.val = y then ⟨x⟩ else A.get j.val) (by omega)

theorem Env.upd_get (A : Env) (n y : Nat) (x : BitVec v) (j : Nat) (hj : j ≤ n) :
    (A.upd n y x).get j = if j = y then ⟨x⟩ else A.get j := by
  simp only [Env.upd, BVExpr.Assignment.get]
  have := Lean.RArray.get_ofFn (n := n + 1)
    (fun j : Fin (n + 1) => if j.val = y then (⟨x⟩ : BVExpr.PackedBitVec) else A.get j.val)
    (by omega) ⟨j, by omega⟩
  exact this

theorem Env.upd_get_same (A : Env) (n y : Nat) (x : BitVec v) (hy : y ≤ n) :
    (A.upd n y x).get y = ⟨x⟩ := by
  rw [Env.upd_get A n y x y hy]; simp

theorem Env.upd_get_other (A : Env) (n y : Nat) (x : BitVec v) (j : Nat) (hj : j ≤ n) (h : j ≠ y) :
    (A.upd n y x).get j = A.get j := by
  rw [Env.upd_get A n y x j hj]; simp [h]

theorem den_replace (A : Env) (n y : Nat) {v : Nat} (s : Tm (.bv v)) (hs : s.total = true) :
    ∀ {t : Ty} (x : Tm t), x.varBound ≤ n → y ≤ n →
    den A (x.replace y s) = den (A.upd n y (val A s)) x := by
  intro t x
  induction x with
  | var i w =>
    intro hb hy
    simp only [Tm.varBound] at hb
    have hg := Env.upd_get A n y (val A s) i (by omega)
    simp only [Tm.replace]
    by_cases hi : i = y
    · subst hi
      simp only [ite_true] at hg
      simp only [ite_true, den]
      rw [hg]
      by_cases h : v = w
      · subst h; simp [den_total A s hs]
      · simp [h, den, den_total A s hs]
    · simp only [hi, ite_false] at hg
      simp only [hi, ite_false, den]
      rw [hg]
  | lit => intro _ _; rfl
  | blit => intro _ _; rfl
  | bin _ a b iha ihb | cmp _ a b iha ihb | band a b iha ihb | bor a b iha ihb
  | beq a b iha ihb | seq a b iha ihb =>
    intro hb hy
    simp only [Tm.varBound, Nat.max_le] at hb
    simp only [Tm.replace, den, iha hb.1 hy, ihb hb.2 hy]
  | not a ih | cast _ a ih | extract _ _ a ih | bnot a ih =>
    intro hb hy; simp only [Tm.varBound] at hb; simp only [Tm.replace, den, ih hb hy]
  | ite c a b ihc iha ihb =>
    intro hb hy
    simp only [Tm.varBound, Nat.max_le] at hb
    simp only [Tm.replace, den, ihc hb.1 hy, iha hb.2.1 hy, ihb hb.2.2 hy]
  | assert c a ihc iha =>
    intro hb hy
    simp only [Tm.varBound, Nat.max_le] at hb
    simp only [Tm.replace, den, ihc hb.1 hy, iha hb.2 hy]

/-- Setting `y` (read only at width `w`) to the value it already has changes nothing. -/
theorem den_upd_same (A : Env) (n y w : Nat) {t : Ty} (x : Tm t) (hb : x.varBound ≤ n)
    (hy : y ≤ n) (ho : x.readsOnlyAt y w = true) :
    den (A.upd n y (read A y w)) x = den A x := by
  apply den_congr_reads
  intro j u r
  have hj := reads_lt x r
  simp only [read]
  by_cases h : j = y
  · subst h
    have := reads_only j w x ho r; subst this
    rw [Env.upd_get_same A n j _ hy]; simp
  · rw [Env.upd_get_other A n y _ j (by omega) h]

end Clever.Kernel
