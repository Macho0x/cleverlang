import Clever.Flow.SchedProofs.Check

/-!
# Clever.Flow.SchedProofs.Lift — from regions to function bodies

`checkList_sound`: if the validator accepts `out` as a schedule of `inp`, then `out` ends as
`inp` does (normally, by a branch, a return or a trap, with the same state, values, memory and
trap reason), from every state, with every amount of fuel, whenever `inp` does not fail.
-/

namespace Clever.Flow.Sched.Sem

open Clever.Flow Interp Sched

theorem splitItems_append (l : List Inst) : (splitItems l).1 ++ (splitItems l).2 = l := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    simp only [splitItems]
    split
    · simp only [List.cons_append, ih]
    · rfl

theorem splitItems_items (l : List Inst) : ∀ x ∈ (splitItems l).1, isItem x = true := by
  induction l with
  | nil => simp [splitItems]
  | cons i is ih =>
    simp only [splitItems]
    split
    · rename_i h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact ih x hx
    · simp

/-- `b'` refines `b`: wherever `b` does not fail, `b'` ends the same way. -/
def RefinesL (σ : Ctx) (env : Env) (b b' : List Inst) : Prop :=
  ∀ fuel s, (execL σ env fuel b s).out ≠ .err → (execL σ env fuel b' s).out = (execL σ env fuel b s).out

def RefinesI (σ : Ctx) (env : Env) (x y : Inst) : Prop :=
  ∀ fuel s, (exec σ env fuel x s).out ≠ .err → (exec σ env fuel y s).out = (exec σ env fuel x s).out

theorem blockR_out_congr {l : String} {R R' : Res} (h : R'.out = R.out) :
    (blockR l R').out = (blockR l R).out := by
  unfold blockR
  rw [h]
  cases ho : R.out with
  | br l' s' => by_cases hl : l' = l <;> simp [hl, h, ho]
  | _ => simp [h, ho]

theorem refines_block (σ : Ctx) (env : Env) (l : String) {b b' : List Inst}
    (h : RefinesL σ env b b') : RefinesI σ env (.block l b) (.block l b') := by
  intro fuel s hne
  rw [exec_block] at hne ⊢; rw [exec_block]
  apply blockR_out_congr
  apply h fuel s
  intro he; apply hne; unfold blockR; rw [he]; exact he

theorem loopIter_out (l : String) (body body' : St → Res)
    (h : ∀ s, (body s).out ≠ .err → (body' s).out = (body s).out) :
    ∀ fuel s, (loopIter l body fuel s).out ≠ .err →
      (loopIter l body' fuel s).out = (loopIter l body fuel s).out
  | 0, _, _ => rfl
  | n + 1, s, hne => by
    unfold loopIter at hne ⊢
    have hb : (body s).out ≠ .err := by
      intro he; apply hne; simp only [he]
    have e := h s hb
    cases hbo : (body s).out with
    | br l' s' =>
      have hbo' : (body' s).out = .br l' s' := e.trans hbo
      simp only [hbo, hbo'] at hne ⊢
      by_cases hl : l' = l
      · simp only [hl, ↓reduceIte] at hne ⊢
        exact loopIter_out l body body' h n s' hne
      · simp only [hl, ↓reduceIte]; exact hbo'.trans hbo.symm
    | _ =>
      have hbo' := e.trans hbo
      simp only [hbo, hbo']

theorem refines_loop (σ : Ctx) (env : Env) (l : String) {b b' : List Inst}
    (h : RefinesL σ env b b') : RefinesI σ env (.loop l b) (.loop l b') := by
  intro fuel s hne
  exact loopIter_out l _ _ (fun s hs => h fuel s hs) fuel s hne

theorem refines_ite (σ : Ctx) (env : Env) (c : Operand) {t t' e e' : List Inst}
    (ht : RefinesL σ env t t') (he : RefinesL σ env e e') :
    RefinesI σ env (.ite c t e) (.ite c t' e') := by
  intro fuel s hne
  change (if (rdOp s c).isTrue then execL σ env fuel t' s else execL σ env fuel e' s).out =
    (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s).out
  change (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s).out ≠ _ at hne
  split
  · rename_i hc; simp only [hc, ↓reduceIte] at hne; exact ht fuel s hne
  · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte] at hne; exact he fuel s hne

/-- Arms with the same keys whose bodies refine pairwise. -/
def ArmRef (σ : Ctx) (env : Env) (a a' : List Nat × List Inst) : Prop :=
  a.1 = a'.1 ∧ RefinesL σ env a.2 a'.2

theorem refines_arms (σ : Ctx) (env : Env) (fuel v : Nat) (s : St) :
    ∀ {as as' : List (List Nat × List Inst)} {dr dr' : Res}, All2 (ArmRef σ env) as as' →
    (dr.out ≠ .err → dr'.out = dr.out) →
    (execArms σ env fuel v as dr s).out ≠ .err →
    (execArms σ env fuel v as' dr' s).out = (execArms σ env fuel v as dr s).out
  | _, _, _, _, .nil, hd, hne => hd hne
  | (ks, b) :: _, (ks', b') :: _, _, _, .cons ⟨hk, hb⟩ hr, hd, hne => by
    simp only at hk; subst hk
    simp only [execArms] at hne ⊢
    split
    · rename_i hc; simp only [hc, ↓reduceIte] at hne; exact hb fuel s hne
    · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte] at hne
      exact refines_arms σ env fuel v s hr hd hne

theorem refines_switch (σ : Ctx) (env : Env) (c : Operand) (w : W)
    {as as' : List (List Nat × List Inst)} {d d' : List Inst}
    (ha : All2 (ArmRef σ env) as as') (hd : RefinesL σ env d d') :
    RefinesI σ env (.switch c w as d) (.switch c w as' d') := fun fuel s hne =>
  refines_arms σ env fuel _ s ha (hd fuel s) hne

theorem refines_cons (σ : Ctx) (env : Env) {x y : Inst} {xs ys : List Inst}
    (h1 : RefinesI σ env x y) (h2 : RefinesL σ env xs ys) : RefinesL σ env (x :: xs) (y :: ys) := by
  intro fuel s hne
  rw [execL_cons_out] at hne ⊢; rw [execL_cons_out]
  have hx : (exec σ env fuel x s).out ≠ .err := by
    intro he; apply hne; rw [he]
  rw [h1 fuel s hx]
  cases hxo : (exec σ env fuel x s).out with
  | ok s1 => simp only [hxo] at hne ⊢; exact h2 fuel s1 hne
  | _ => rfl

theorem refines_append (σ : Ctx) (env : Env) {a a' b b' : List Inst}
    (h1 : RefinesL σ env a a') (h2 : RefinesL σ env b b') : RefinesL σ env (a ++ b) (a' ++ b') := by
  intro fuel s hne
  rw [execL_append_out] at hne ⊢; rw [execL_append_out]
  have ha : (execL σ env fuel a s).out ≠ .err := by
    intro he; apply hne; rw [he]
  rw [h1 fuel s ha]
  cases hao : (execL σ env fuel a s).out with
  | ok s1 => simp only [hao] at hne ⊢; exact h2 fuel s1 hne
  | _ => rfl

theorem refines_trans (σ : Ctx) (env : Env) {a b c : List Inst} (h1 : RefinesL σ env a b)
    (h2 : RefinesL σ env b c) : RefinesL σ env a c := by
  intro fuel s hne
  rw [h2 fuel s (by rw [h1 fuel s hne]; exact hne), h1 fuel s hne]

theorem refines_all2 (σ : Ctx) (env : Env) {zs ys : List Inst}
    (h : All2 (RefinesI σ env) zs ys) : RefinesL σ env zs ys := by
  induction h with
  | nil => intro _ _ _; rfl
  | cons h1 _ ih => exact refines_cons σ env h1 ih

theorem refines_eq (σ : Ctx) (env : Env) (x : Inst) : RefinesI σ env x x := fun _ _ _ => rfl

theorem sizeOf_mem_lt {l : List Inst} {x : Inst} (h : x ∈ l) : sizeOf x < sizeOf l :=
  List.sizeOf_lt_of_mem h

theorem Respects.mem {env : Env} {l l' : List Inst} (h : Respects env l l') :
    ∀ z ∈ l', z ∈ l := by
  induction h with
  | nil => intro z hz; cases hz
  | cons p q r x _ _ ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · simp
    · have := ih z hz
      simp only [List.mem_append, List.mem_cons] at this ⊢
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem all2_mono {α β : Type} {R S : α → β → Prop} {as : List α} {bs : List β} (h : All2 R as bs)
    (hRS : ∀ a b, a ∈ as → R a b → S a b) : All2 S as bs := by
  induction h with
  | nil => exact All2.nil
  | cons hab _ ih =>
    exact All2.cons (hRS _ _ (List.mem_cons_self ..) hab)
      (ih fun a b ha hr => hRS a b (List.mem_cons_of_mem _ ha) hr)

/-- A `fail` inside a `do` block makes it fail. -/
theorem bind_fail_ne_ok {α β : Type} (fn msg : String) (k : α → Except String β) (b : β) :
    (fail fn msg >>= k) ≠ .ok b := by
  simp [fail, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem bind_ok {α β : Type} {e : Except String α} {k : α → Except String β} {b : β}
    (h : (e >>= k) = .ok b) : ∃ a, e = .ok a ∧ k a = .ok b := by
  cases e with
  | error err => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem unless_ok {c : Bool} {fn msg : String} {k : Unit → Except String Unit}
    (h : ((if c = true then pure () else fail fn msg) >>= k) = .ok ()) : c = true ∧ k () = .ok () := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => exact absurd h (bind_fail_ne_ok _ _ _ _)

/-- **The validator is sound.** Everything `checkList` accepts refines its input: the
scheduled body ends exactly as the original does wherever the original does not fail. -/
theorem checkList_sound (σ : Ctx) (hσ : σ.Good) (env : Env) (fn : String) :
    ∀ (n : Nat) (inp out : List Inst), sizeOf inp < n → checkList env fn inp out = .ok () →
    RefinesL σ env inp out := by
  intro n
  induction n with
  | zero => intro inp out h; omega
  | succ n ih =>
    -- the instructions that end regions
    have other : ∀ x y, sizeOf x ≤ n → checkOther env fn x y = .ok () → RefinesI σ env x y := by
      intro x y hx h
      unfold checkOther at h
      split at h
      · rename_i l b l' b'
        simp only at h
        split at h
        · rename_i heq; cases (beq_iff_eq.1 heq)
          exact refines_block σ env l (ih b b' (by simp at hx; omega) h)
        · exact absurd h (bind_fail_ne_ok _ _ _ _)
      · rename_i l b l' b'
        simp only at h
        split at h
        · rename_i heq; cases (beq_iff_eq.1 heq)
          exact refines_loop σ env l (ih b b' (by simp at hx; omega) h)
        · exact absurd h (bind_fail_ne_ok _ _ _ _)
      · rename_i c t e c' t' e'
        split at h
        · rename_i heq
          simp only [decide_eq_true_eq] at heq
          subst heq
          obtain ⟨v, hv, h⟩ := bind_ok h
          exact refines_ite σ env c (ih t t' (by simp at hx; omega) hv) (ih e e' (by simp at hx; omega) h)
        · exact absurd h (bind_fail_ne_ok _ _ _ _)
      · rename_i c w as d c' w' as' d'
        split at h
        · rename_i heq
          simp only [decide_eq_true_eq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          obtain ⟨v, hv, h⟩ := bind_ok h
          have hsz : sizeOf as + sizeOf d < n := by simp at hx; omega
          -- the arms, pairwise, by the outer induction (each body is smaller than `x`)
          have arms : ∀ (bs bs' : List (List Nat × List Inst)), sizeOf bs < n →
              checkArms env fn bs bs' = .ok () → All2 (ArmRef σ env) bs bs' := by
            intro bs
            induction bs with
            | nil =>
              intro bs' _ hc
              cases bs' with
              | nil => exact .nil
              | cons _ _ => unfold checkArms at hc; exact absurd hc (fail_ne_ok _ _ _)
            | cons a bs ihb =>
              intro bs' hb hc
              obtain ⟨ks, b⟩ := a
              cases bs' with
              | nil => unfold checkArms at hc; exact absurd hc (fail_ne_ok _ _ _)
              | cons a' bs' =>
                obtain ⟨ks', b'⟩ := a'
                unfold checkArms at hc
                simp only at hc
                split at hc
                · rename_i hk
                  simp only [decide_eq_true_eq] at hk
                  obtain ⟨u, hu, hc⟩ := bind_ok hc
                  simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at hb
                  exact .cons ⟨hk, ih b b' (by omega) hu⟩ (ihb bs' (by omega) hc)
                · exact absurd hc (bind_fail_ne_ok _ _ _ _)
          exact refines_switch σ env c w (arms as as' (by omega) hv) (ih d d' (by omega) h)
        · exact absurd h (bind_fail_ne_ok _ _ _ _)
      · split at h
        · rename_i heq; rw [eqb_sound _ _ heq]; exact refines_eq σ env _
        · exact absurd h (fail_ne_ok _ _ _)
    -- regions
    have region : ∀ xs ys, sizeOf xs ≤ n → (∀ x ∈ xs, isItem x = true) →
        checkRegion env fn xs ys = .ok () → RefinesL σ env xs ys := by
      intro xs ys hxs hit h
      unfold checkRegion at h
      simp only at h
      split at h
      · rename_i hl
        simp only [beq_iff_eq] at hl
        split at h
        · rename_i heq; rw [eqbList_sound _ _ heq]; intro _ _ _; rfl
        · obtain ⟨byKey, -, h⟩ := bind_ok h
          have := matchItems_respects env fn xs byKey ys (Array.replicate xs.toArray.size false)
            (by simp) h (by rw [List.size_toArray, rem_init]; simp [hl])
          rw [List.size_toArray, rem_init, map_range_toArray] at this
          obtain ⟨zs, hr, hm⟩ := this
          have h1 : RefinesL σ env xs zs := fun fuel s hne =>
            run_respects σ hσ env fuel hr hit s hne
          have h2 : RefinesL σ env zs ys := by
            apply refines_all2
            apply all2_mono hm
            intro z y hz hzy
            rcases hzy with rfl | ⟨l, b, b', rfl, rfl, hc⟩
            · exact refines_eq σ env _
            · have := List.sizeOf_lt_of_mem (hr.mem _ hz)
              simp only [Inst.block.sizeOf_spec] at this
              exact refines_block σ env l (ih b b' (by omega) hc)
          exact refines_trans σ env h1 h2
      · exact absurd h (bind_fail_ne_ok _ _ _ _)
    -- lists
    intro inp
    induction inp with
    | nil =>
      intro out _ h
      cases out with
      | nil => intro _ _ _; rfl
      | cons y ys => unfold checkList at h; exact absurd h (fail_ne_ok _ _ _)
    | cons x xs ihl =>
      intro out hn h
      cases out with
      | nil => unfold checkList at h; exact absurd h (fail_ne_ok _ _ _)
      | cons y ys =>
        unfold checkList at h
        have hxn : sizeOf x ≤ n := by simp at hn; omega
        split at h
        · rename_i hix
          split at h
          · rename_i hiy
            obtain ⟨u, hu, h⟩ := bind_ok h
            have hreg := region (x :: (splitItems xs).1) (splitItems (y :: ys)).1
              (by have := splitItems_fst_sizeOf xs; simp at hn ⊢; omega)
              (fun z hz => by
                rcases List.mem_cons.1 hz with rfl | hz
                · exact hix
                · exact splitItems_items xs z hz) hu
            have hrest := ih (splitItems xs).2 (splitItems (y :: ys)).2
              (by have := splitItems_snd_sizeOf xs; simp at hn ⊢; omega) h
            have e1 : x :: xs = (x :: (splitItems xs).1) ++ (splitItems xs).2 := by
              rw [List.cons_append, splitItems_append]
            have e2 : y :: ys = (splitItems (y :: ys)).1 ++ (splitItems (y :: ys)).2 :=
              (splitItems_append _).symm
            rw [e1, e2]
            exact refines_append σ env hreg hrest
          · exact absurd h (fail_ne_ok _ _ _)
        · split at h
          · exact absurd h (fail_ne_ok _ _ _)
          · obtain ⟨u, hu, h⟩ := bind_ok h
            exact refines_cons σ env (other x y hxn hu) (ihl ys (by simp at hn ⊢; omega) h)

/-- **`checkFunc` is sound**: if the validator accepts `after` as a schedule of `before`,
then on every machine state, with every callee behaviour and every assignment of objects to
roots that keeps distinct roots apart and data segments read-only (`Ctx.Good`), and with any
amount of loop fuel, `after`'s body ends exactly as `before`'s does — the same returned
values, the same memory, the same trap and reason, the same final state — whenever
`before`'s does not fail. -/
theorem checkFunc_sound (m : Module) (before after : Func) (h : checkFunc m before after = .ok ())
    (σ : Ctx) (hσ : σ.Good) (fuel : Nat) (s : St)
    (hne : (execL σ (envOf m before) fuel before.body s).out ≠ .err) :
    (execL σ (envOf m before) fuel after.body s).out =
      (execL σ (envOf m before) fuel before.body s).out :=
  checkList_sound σ hσ (envOf m before) before.name (sizeOf before.body + 1) before.body after.body
    (Nat.lt_succ_self _) h fuel s hne

end Clever.Flow.Sched.Sem
