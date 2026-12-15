import Clever.Flow.SchedProofs.Commute

/-!
# Clever.Flow.SchedProofs.Swap — two independent items commute

`commute`: for items `A` then `C` with `depends env (info env A) (info env C) = false`,
`[C, A]` ends as `[A, C]` does, whenever `[A, C]` does not fail.
-/

namespace Clever.Flow.Sched.Sem

open Clever.Flow Interp Sched

theorem intersects_false {a b : Array LocalId} (h : intersects a b = false) :
    ∀ x ∈ a.toList, x ∉ b.toList := by
  intro x hx hb
  unfold intersects at h
  rw [Array.any_eq_false] at h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := h i (by simpa using hi)
  simp only [Array.getElem_toList] at hb
  simp_all

/-- What `depends env a b = false` says. -/
structure Indep (env : Env) (a b : Info) : Prop where
  rw : ∀ x ∈ b.reads.toList, x ∉ a.writes.toList
  ww : ∀ x ∈ b.writes.toList, x ∉ a.writes.toList
  wr : ∀ x ∈ b.writes.toList, x ∉ a.reads.toList
  ba : a.barrier = false
  bb : b.barrier = false
  to : a.trapper = true → b.ordered = false
  tw : b.trapper = true → ∀ x ∈ a.mem.toList, x.write = false
  cm : a.call = true → b.mem.toList = []
  mc : b.call = true → a.mem.toList = []
  ov : ∀ x ∈ a.mem.toList, ∀ y ∈ b.mem.toList, (x.write = true ∨ y.write = true) →
    env.mayOverlap x y = false

theorem indep_of_depends {env : Env} {a b : Info} (h : depends env a b = false) : Indep env a b := by
  simp only [depends, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨intersects_false h1, intersects_false h2, intersects_false h3, h4, h5, ?_, ?_, ?_, ?_, ?_⟩
  · intro ht; rcases h6 with h | h; simp_all; exact h
  · intro ht x hx; rcases h7 with h | h
    · simp_all
    · rw [Array.any_eq_false] at h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simpa using h i (by simpa using hi)
  · intro hc; rcases h8 with h | h
    · simp_all
    · simpa [Array.isEmpty_iff] using h
  · intro hc; rcases h9 with h | h
    · simp_all
    · simpa [Array.isEmpty_iff] using h
  · intro x hx y hy hw
    rw [Array.any_eq_false] at h10
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h' := h10 i (by simpa using hi)
    simp only [Bool.not_eq_true] at h'
    rw [Array.any_eq_false] at h'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have h'' := h' j (by simpa using hj)
    simp only [Array.getElem_toList] at hw ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, not_and] at h''
    cases hm : env.mayOverlap a.mem[i] b.mem[j]
    · rfl
    · exact absurd hm (h'' hw)

/-! ## Helpers -/

theorem mem_eq_of {log : List Ev} {M1 M2 M : Mem} (h : MemAgree log M1 M2) (h1 : Changed log M1 M)
    (h2 : Changed log M2 M) : M1 = M2 := by
  apply mem_ext h.1
  intro ℓ
  by_cases hl : logLocs log ℓ
  · exact h.2 ℓ hl
  · have hnw : ¬ logW log ℓ := fun hw => hl (logW_locs hw)
    rw [h1.1 ℓ hnw, h2.1 ℓ hnw]

theorem changed_nil {M' M : Mem} (h : Changed [] M' M) : M' = M :=
  mem_ext (h.2 (by simp)) fun ℓ => h.1 ℓ (by simp [logW])

/-- Events need a memory record or a call. -/
theorem log_nil_of {σ : Ctx} {I : Info} {s : St} {log : List Ev} (h : ∀ e ∈ log, EvOk σ I s e)
    (hm : I.mem.toList = []) (hc : I.call = false) : log = [] := by
  rcases log with _ | ⟨e, es⟩
  · rfl
  · have := h e (List.mem_cons_self ..)
    cases e with
    | all => simp [EvOk, hc] at this
    | acc a x n => have := this.1; rw [hm] at this; cases this

mutual
theorem pure_ne_err (σ : Ctx) (env : Env) (fuel : Nat) : ∀ (i : Inst) (s : St),
    (info env i).ordered = false → (info env i).barrier = false → noLoop i = true →
    (exec σ env fuel i s).out ≠ .err
  | .block l b, s, ho, hb, hl => by
    have h := pureL_ne_err σ env fuel b (info env (.block l b)) s
      (fun j hj => sub_infoList_mem env {} b j hj) ho
      (fun j hj => sub_barrier_false (sub_infoList_mem env {} b j hj) hb) (by simpa [noLoop] using hl)
    rw [exec_block]; unfold blockR; split
    · rename_i heq; split <;> simp [heq]
    · exact h
  | .ite c t e, s, ho, hb, hl => by
    simp only [noLoop, Bool.and_eq_true] at hl
    change (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s).out ≠ _
    split
    · exact pureL_ne_err σ env fuel t _ s (fun j hj => (sub_infoList_mem env {} t j hj).trans (sub_ite_t ..)) ho
        (fun j hj => sub_barrier_false ((sub_infoList_mem env {} t j hj).trans (sub_ite_t ..)) hb) hl.1
    · exact pureL_ne_err σ env fuel e _ s (fun j hj => (sub_infoList_mem env {} e j hj).trans (sub_ite_e ..)) ho
        (fun j hj => sub_barrier_false ((sub_infoList_mem env {} e j hj).trans (sub_ite_e ..)) hb) hl.2
  | .loop .., _, _, _, hl => by simp [noLoop] at hl
  | .switch .., _, _, _, hl => by simp [noLoop] at hl
  | .bin .., _, _, _, _ | .not .., _, _, _, _ | .zext .., _, _, _, _ | .trunc .., _, _, _, _
  | .sext .., _, _, _, _ | .select .., _, _, _, _ | .mov .., _, _, _, _ | .dataAddr .., _, _, _, _
  | .prim .., _, _, _, _ | .br .., _, _, _, _ => by simp [exec, step, okR]
  | .brIf .., _, _, _, _ => by simp only [exec, step]; split <;> simp [okR]
  | .addr .., _, ho, _, _ | .load .., _, ho, _, _ | .vload .., _, ho, _, _ | .store .., _, ho, _, _
  | .vstore .., _, ho, _, _ | .memcpy .., _, ho, _, _ | .memset .., _, ho, _, _
  | .copyBytes .., _, ho, _, _ | .fillBytes .., _, ho, _, _ | .call .., _, ho, _, _
  | .trap .., _, ho, _, _ | .halloc .., _, ho, _, _ | .hfree .., _, ho, _, _
  | .hrealloc .., _, ho, _, _ | .arenaEnter .., _, ho, _, _ | .arenaExit .., _, ho, _, _ | .par .., _, ho, _, _ => by simp [info] at ho
  | .alloca .., _, _, hb, _ | .assume .., _, _, hb, _ | .ret .., _, _, hb, _ => by simp [info] at hb

theorem pureL_ne_err (σ : Ctx) (env : Env) (fuel : Nat) : ∀ (b : List Inst) (I : Info) (s : St),
    (∀ j ∈ b, Sub (info env j) I) → I.ordered = false → (∀ j ∈ b, (info env j).barrier = false) →
    noLoopL b = true → (execL σ env fuel b s).out ≠ .err
  | [], _, s, _, _, _, _ => by simp [execL, okR]
  | j :: js, I, s, hI, ho, hb, hl => by
    simp only [noLoopL, Bool.and_eq_true] at hl
    have hoj : (info env j).ordered = false := by
      cases h : (info env j).ordered
      · rfl
      · rw [(hI j (List.mem_cons_self ..)).ordered h] at ho; cases ho
    rw [execL_cons]
    intro h
    rcases seqR_out h with ⟨s1, -, h2⟩ | ⟨h1, -⟩
    · exact pureL_ne_err σ env fuel js I s1 (fun k hk => hI k (List.mem_cons_of_mem _ hk)) ho
        (fun k hk => hb k (List.mem_cons_of_mem _ hk)) hl.2 h2
    · exact pure_ne_err σ env fuel j s hoj (hb j (List.mem_cons_self ..)) hl.1 h1
end

/-- A non-ordered item (pure computation) ends normally, logs nothing, keeps the memory and
the stack pointer, and writes only its outputs. -/
theorem pure_item {σ : Ctx} {env : Env} {fuel : Nat} {i : Inst} (hi : isItem i = true)
    (ho : (info env i).ordered = false) (hb : (info env i).barrier = false) (s : St) :
    ∃ s', (exec σ env fuel i s).out = .ok s' ∧ (exec σ env fuel i s).log = [] ∧ s'.M = s.M ∧
      s'.sp = s.sp ∧ ∀ x, x ∉ (info env i).writes.toList → s'.L x = s.L x := by
  have hf := frame σ env fuel i s hb (isItem_noLoop hi)
  have hok := infoOk env i
  have hm : (info env i).mem.toList = [] := by
    rcases h : (info env i).mem.toList with _ | ⟨a, as⟩
    · rfl
    · rw [hok.mem a (by rw [h]; exact List.mem_cons_self ..)] at ho; cases ho
  have hc : (info env i).call = false := by
    cases h : (info env i).call
    · rfl
    · rw [hok.call h] at ho; cases ho
  have hlog := log_nil_of hf.evs hm hc
  rcases item_out hi hb s (σ := σ) (fuel := fuel) with ⟨s', h⟩ | h | ⟨r, M, h⟩
  · obtain ⟨hL, hsp, hch⟩ := hf.ok s' (Or.inl h)
    rw [hlog] at hch
    exact ⟨s', h, hlog, changed_nil hch, hsp, hL⟩
  · exact absurd h (pure_ne_err σ env fuel i s ho hb (isItem_noLoop hi))
  · have := hok.trapper (exec_trap σ env fuel i s r M hb (isItem_noLoop hi) h)
    rw [this] at ho; cases ho

/-- The logs of `A` (from `s`) and of `C` (from `sA`, the state after `A`) of two independent
items touch no common location where one of them writes. -/
theorem log_disjoint {σ : Ctx} (hσ : σ.Good) {env : Env} {A C : Inst} {s sA : St}
    {lA lC : List Ev} (hI : Indep env (info env A) (info env C))
    (hA : ∀ e ∈ lA, EvOk σ (info env A) s e) (hC : ∀ e ∈ lC, EvOk σ (info env C) sA e)
    (hsA : ∀ x, x ∉ (info env A).writes.toList → sA.L x = s.L x) :
    (∀ ℓ, logLocs lC ℓ → ¬ logW lA ℓ) ∧ (∀ ℓ, logLocs lA ℓ → ¬ logW lC ℓ) := by
  have okA := infoOk env A
  have okC := infoOk env C
  have core : ∀ eA ∈ lA, ∀ eC ∈ lC, ∀ ℓ,
      (eA.wlocs ℓ ∧ eC.locs ℓ) ∨ (eA.locs ℓ ∧ eC.wlocs ℓ) → False := by
    intro eA heA eC heC ℓ hℓ
    have hA' := hA eA heA
    have hC' := hC eC heC
    cases eA with
    | all =>
      -- A calls: C is pure, so it has no event
      have hcA : (info env A).call = true := hA'
      have hoC := hI.to (okA.calltrap hcA)
      have hmC := hI.cm hcA
      have hcC : (info env C).call = false := by
        cases h : (info env C).call
        · rfl
        · rw [okC.call h] at hoC; cases hoC
      rw [log_nil_of hC hmC hcC] at heC; cases heC
    | acc a x n =>
      cases eC with
      | all =>
        have hcC : (info env C).call = true := hC'
        have hmA := hI.mc hcC
        have := hA'.1; rw [hmA] at this; cases this
      | acc c y m =>
        obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := hA'
        obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hC'
        have hw : a.write = true ∨ c.write = true := by
          rcases hℓ with ⟨h, -⟩ | ⟨-, h⟩
          · exact Or.inl h.1
          · exact Or.inr h.1
        have hov := hI.ov a ha1 c hc1 hw
        have hdisj := acc_disjoint hσ hov hw ha2 hc2 ha4 hc4 ha3 hc3 (by
          intro hloc
          have hnA : ∀ l ∈ accLocals a, l ∉ (info env A).writes.toList := fun l hl =>
            hI.rw l (okC.locals c hc1 l (hloc ▸ hl))
          have hnC : ∀ l ∈ accLocals c, l ∉ (info env C).writes.toList := fun l hl hw' =>
            hI.wr l hw' (okA.locals a ha1 l (hloc.symm ▸ hl))
          refine ⟨s, ha5 hnA, ?_⟩
          rw [← hc5 hnC]
          exact accAddr_congr fun l hl => (hsA l (hnA l (hloc.symm ▸ hl))).symm)
        rcases hℓ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hdisj ℓ h1.2 h2
        · exact hdisj ℓ h1 h2.2
  constructor
  · rintro ℓ ⟨eC, heC, hc⟩ ⟨eA, heA, ha⟩
    exact core eA heA eC heC ℓ (Or.inl ⟨ha, hc⟩)
  · rintro ℓ ⟨eA, heA, ha⟩ ⟨eC, heC, hc⟩
    exact core eA heA eC heC ℓ (Or.inr ⟨ha, hc⟩)

/-- The locals after `[C, A]` are those after `[A, C]`. -/
theorem final_L {s sA sAC tC tCA : St} {WA WC : List LocalId} (hWW : ∀ x ∈ WC, x ∉ WA)
    (fA_s : ∀ x, x ∉ WA → sA.L x = s.L x) (fC_sA : ∀ x, x ∉ WC → sAC.L x = sA.L x)
    (fC_s : ∀ x, x ∉ WC → tC.L x = s.L x) (fA_tC : ∀ x, x ∉ WA → tCA.L x = tC.L x)
    (l1 : LCorr sA s sAC tC) (l2 : LCorr s tC sA tCA) : ∀ x, tCA.L x = sAC.L x := by
  intro x
  by_cases hx : x ∈ WA
  · have hxC : x ∉ WC := fun h => hWW x h hx
    rcases l2 x with h | ⟨h1, h2⟩
    · rw [h, fC_sA x hxC]
    · rw [h1, fC_s x hxC, fC_sA x hxC, h2]
  · rw [fA_tC x hx]
    rcases l1 x with h | ⟨h1, h2⟩
    · exact h
    · rw [h1, h2, fA_s x hx]

theorem pair_out (σ : Ctx) (env : Env) (fuel : Nat) (X Y : Inst) (u : St) :
    (execL σ env fuel [X, Y] u).out =
      match (exec σ env fuel X u).out with
      | .ok u1 => (exec σ env fuel Y u1).out
      | o => o := by
  rw [execL_cons]; unfold seqR
  cases h : (exec σ env fuel X u).out with
  | ok u1 =>
    simp only
    rw [execL_cons]; unfold seqR
    cases h2 : (exec σ env fuel Y u1).out <;> simp only [h2] <;> rfl
  | _ => simp only [h]

theorem st_ext {a b : St} (hL : ∀ x, a.L x = b.L x) (hM : a.M = b.M) (hsp : a.sp = b.sp) : a = b := by
  cases a; cases b; simp only at hL hM hsp; subst hM hsp; congr; funext x; exact hL x

theorem no_all_of {σ : Ctx} {I : Info} {s : St} {log : List Ev} (h : ∀ e ∈ log, EvOk σ I s e)
    (hc : I.call = false) : Ev.all ∉ log := fun hm => by have := h _ hm; simp [EvOk, hc] at this

theorem no_write_of {σ : Ctx} {I : Info} {s : St} {log : List Ev} (h : ∀ e ∈ log, EvOk σ I s e)
    (hc : I.call = false) (hw : ∀ x ∈ I.mem.toList, x.write = false) : ∀ ℓ, ¬ logW log ℓ := by
  rintro ℓ ⟨e, he, hwl⟩
  have := h e he
  cases e with
  | all => simp [EvOk, hc] at this
  | acc a x n => have := hw a this.1; simp [Ev.wlocs, this] at hwl

/-- **Two independent items commute.** For items `A` then `C` that the dependency table
leaves unordered, running `C` first ends exactly as running `A` first does, whenever running
`A` first does not fail (on the same machine state, memory and trap included). -/
theorem commute (σ : Ctx) (hσ : σ.Good) (env : Env) (fuel : Nat) {A C : Inst}
    (hA : isItem A = true) (hC : isItem C = true)
    (hdep : depends env (info env A) (info env C) = false) (s : St)
    (hne : (execL σ env fuel [A, C] s).out ≠ .err) :
    (execL σ env fuel [C, A] s).out = (execL σ env fuel [A, C] s).out := by
  have hI := indep_of_depends hdep
  have hlA := isItem_noLoop hA
  have hlC := isItem_noLoop hC
  have okA := infoOk env A
  have okC := infoOk env C
  rw [pair_out] at hne ⊢
  rw [pair_out]
  have hfA := frame σ env fuel A s hI.ba hlA
  rcases item_out hA hI.ba s (σ := σ) (fuel := fuel) with ⟨sA, hoA⟩ | hoA | ⟨r, M, hoA⟩
  · -- A ends normally
    rw [hoA] at hne ⊢
    simp only at hne ⊢
    obtain ⟨hLA, hspA, hchA⟩ := hfA.ok sA (Or.inl hoA)
    have hfC := frame σ env fuel C sA hI.bb hlC
    have hLC : ∀ x ∈ (info env C).reads.toList, s.L x = sA.L x :=
      fun x hx => (hLA x (hI.rw x hx)).symm
    have hdis := log_disjoint hσ hI hfA.evs hfC.evs hLA
    rcases item_out hC hI.bb sA (σ := σ) (fuel := fuel) with ⟨sAC, hoC⟩ | hoC | ⟨r, M, hoC⟩
    · rw [hoC]
      obtain ⟨hLC', hspC, hchC⟩ := hfC.ok sAC (Or.inl hoC)
      by_cases hcA : (info env A).call = true
      · -- A calls: C is a pure computation
        have hoC' : (info env C).ordered = false := hI.to (okA.calltrap hcA)
        obtain ⟨tC, hoCs, -, hMC, hspCs, hLCs⟩ := pure_item hC hoC' hI.bb s (σ := σ) (fuel := fuel)
        obtain ⟨sAC', hoC2, -, hMC2, -, -⟩ := pure_item hC hoC' hI.bb sA (σ := σ) (fuel := fuel)
        rw [hoC] at hoC2; cases hoC2
        rw [hoCs]; simp only
        have hmC : (info env C).mem.toList = [] := by
          rcases h : (info env C).mem.toList with _ | ⟨a, as⟩
          · rfl
          · rw [okC.mem a (by rw [h]; exact List.mem_cons_self ..)] at hoC'; cases hoC'
        have hcC : (info env C).call = false := by
          cases h : (info env C).call
          · rfl
          · rw [okC.call h] at hoC'; cases hoC'
        -- C from `s` and from `sA`: the same locals (through the state `s` with `sA`'s memory)
        have hmi := mem_indep σ env fuel C s sA.M hmC hcC hI.bb hlC
        have hst := stable σ env fuel C sA { s with M := sA.M } hI.bb hlC
          (fun x hx => hLC x hx) hspA.symm ⟨rfl, fun _ _ => rfl⟩ (by rw [hoC]; simp)
        rw [hmi.1, hoCs, hoC] at hst
        obtain ⟨-, hl1, -⟩ := hst.2
        -- A from tC
        have hst2 := stable σ env fuel A s tC hI.ba hlA
          (fun x hx => hLCs x (fun hw => hI.wr x hw hx)) hspCs
          ⟨by rw [hMC], fun _ _ => by rw [hMC]⟩ (by rw [hoA]; simp)
        rw [hoA] at hst2
        obtain ⟨hlog2, hc2⟩ := hst2
        have hfAt := frame σ env fuel A tC hI.ba hlA
        cases hoAt : (exec σ env fuel A tC).out with
        | ok tCA =>
          rw [hoAt] at hc2
          obtain ⟨hsp2, hl2, hm2⟩ := hc2
          obtain ⟨hLAt, -, hchAt⟩ := hfAt.ok tCA (Or.inl hoAt)
          rw [hlog2] at hchAt
          congr 1
          apply st_ext
          · exact final_L (WA := (info env A).writes.toList) (WC := (info env C).writes.toList)
              (fun x hx => hI.ww x hx) hLA hLC' hLCs hLAt hl1 hl2
          · rw [mem_eq_of hm2 (hMC ▸ hchAt) hchA, hMC2]
          · rw [hsp2, hspC]
        | _ => rw [hoAt] at hc2; simp [Corr] at hc2
      · by_cases hcC : (info env C).call = true
        · -- C calls: A accesses no memory and calls nothing
          have hmA := hI.mc hcC
          have hcA' : (info env A).call = false := by simpa using hcA
          have hMA : sA.M = s.M := by
            rw [log_nil_of hfA.evs hmA hcA'] at hchA; exact changed_nil hchA
          have hst := stable σ env fuel C sA s hI.bb hlC hLC hspA.symm
            ⟨by rw [hMA], fun _ _ => by rw [hMA]⟩ (by rw [hoC]; simp)
          rw [hoC] at hst
          obtain ⟨hlogC, hc⟩ := hst
          have hfCs := frame σ env fuel C s hI.bb hlC
          cases hoCs : (exec σ env fuel C s).out with
          | ok tC =>
            rw [hoCs] at hc
            simp only
            obtain ⟨hspc, hl1, hm1⟩ := hc
            obtain ⟨hLCs, hspCs, hchCs⟩ := hfCs.ok tC (Or.inl hoCs)
            rw [hlogC] at hchCs
            -- A from tC: through the state tC with s's memory
            have hmi := mem_indep σ env fuel A { tC with M := s.M } tC.M hmA hcA' hI.ba hlA
            have hst2 := stable σ env fuel A s { tC with M := s.M } hI.ba hlA
              (fun x hx => hLCs x (fun hw => hI.wr x hw hx)) hspCs ⟨rfl, fun _ _ => rfl⟩
              (by rw [hoA]; simp)
            rw [hoA] at hst2
            obtain ⟨-, hc2⟩ := hst2
            have htC : ({ { tC with M := s.M } with M := tC.M } : St) = tC := rfl
            rw [htC] at hmi
            cases hoU : (exec σ env fuel A { tC with M := s.M }).out with
            | ok tU =>
              rw [hoU] at hc2 hmi
              obtain ⟨hsp2, hl2, -⟩ := hc2
              rw [hmi.1]
              simp only [Out.withM]
              have hfAt := frame σ env fuel A tC hI.ba hlA
              obtain ⟨hLAt, -, -⟩ := hfAt.ok { tU with M := tC.M } (Or.inl (by rw [hmi.1]; rfl))
              congr 1
              apply st_ext
              · exact final_L (WA := (info env A).writes.toList) (WC := (info env C).writes.toList)
                  (fun x hx => hI.ww x hx) hLA hLC' hLCs hLAt hl1 hl2
              · simp only
                exact mem_eq_of hm1 hchCs (hMA ▸ hchC)
              · simp only; rw [hsp2, hspC]
            | _ => rw [hoU] at hc2; simp [Corr] at hc2
          | _ => rw [hoCs] at hc; simp [Corr] at hc
        · -- neither calls
          have hcA' : (info env A).call = false := by simpa using hcA
          have hcC' : (info env C).call = false := by simpa using hcC
          have hskA := hchA.2 (no_all_of hfA.evs hcA')
          have hst := stable σ env fuel C sA s hI.bb hlC hLC hspA.symm
            ⟨hskA.symm, fun ℓ hℓ => (hchA.1 ℓ (hdis.1 ℓ hℓ)).symm⟩ (by rw [hoC]; simp)
          rw [hoC] at hst
          obtain ⟨hlogC, hc⟩ := hst
          have hfCs := frame σ env fuel C s hI.bb hlC
          cases hoCs : (exec σ env fuel C s).out with
          | ok tC =>
            rw [hoCs] at hc
            simp only
            obtain ⟨hspc, hl1, hm1⟩ := hc
            obtain ⟨hLCs, hspCs, hchCs⟩ := hfCs.ok tC (Or.inl hoCs)
            rw [hlogC] at hchCs
            have hskC := hchCs.2 (no_all_of hfC.evs hcC')
            have hst2 := stable σ env fuel A s tC hI.ba hlA
              (fun x hx => hLCs x (fun hw => hI.wr x hw hx)) hspCs
              ⟨hskC, fun ℓ hℓ => hchCs.1 ℓ (hdis.2 ℓ hℓ)⟩ (by rw [hoA]; simp)
            rw [hoA] at hst2
            obtain ⟨hlog2, hc2⟩ := hst2
            have hfAt := frame σ env fuel A tC hI.ba hlA
            cases hoAt : (exec σ env fuel A tC).out with
            | ok tCA =>
              rw [hoAt] at hc2
              obtain ⟨hsp2, hl2, hm2⟩ := hc2
              obtain ⟨hLAt, -, hchAt⟩ := hfAt.ok tCA (Or.inl hoAt)
              rw [hlog2] at hchAt
              congr 1
              apply st_ext
              · exact final_L (WA := (info env A).writes.toList) (WC := (info env C).writes.toList)
                  (fun x hx => hI.ww x hx) hLA hLC' hLCs hLAt hl1 hl2
              · apply mem_ext
                · rw [hchAt.2 (no_all_of hfA.evs hcA'), hskC, hchC.2 (no_all_of hfC.evs hcC'), hskA]
                · intro ℓ
                  by_cases hwA : logW (exec σ env fuel A s).log ℓ
                  · rw [hm2.2 ℓ (logW_locs hwA), hchC.1 ℓ (hdis.2 ℓ (logW_locs hwA))]
                  · rw [hchAt.1 ℓ hwA]
                    by_cases hwC : logW (exec σ env fuel C sA).log ℓ
                    · exact hm1.2 ℓ (logW_locs hwC)
                    · rw [hchCs.1 ℓ hwC, hchC.1 ℓ hwC, hchA.1 ℓ hwA]
              · rw [hsp2, hspC]
            | _ => rw [hoAt] at hc2; simp [Corr] at hc2
          | _ => rw [hoCs] at hc; simp [Corr] at hc
    · rw [hoC] at hne; exact absurd rfl hne
    · -- C traps: A writes no memory
      rw [hoC]
      have htC := exec_trap σ env fuel C sA r M hI.bb hlC hoC
      have hcA' : (info env A).call = false := by
        cases h : (info env A).call
        · rfl
        · have := hI.to (okA.calltrap h); rw [okC.trapper htC] at this; cases this
      have hMA : sA.M = s.M :=
        mem_ext (hchA.2 (no_all_of hfA.evs hcA')) fun ℓ =>
          hchA.1 ℓ (no_write_of hfA.evs hcA' (hI.tw htC) ℓ)
      have hst := stable σ env fuel C sA s hI.bb hlC hLC hspA.symm
        ⟨by rw [hMA], fun _ _ => by rw [hMA]⟩ (by rw [hoC]; simp)
      rw [hoC] at hst
      obtain ⟨hlogC, hc⟩ := hst
      have hfCs := frame σ env fuel C s hI.bb hlC
      cases hoCs : (exec σ env fuel C s).out with
      | trap r' M' =>
        rw [hoCs] at hc
        obtain ⟨rfl, hm⟩ := hc
        simp only
        have hch1 := hfCs.trap r M' hoCs
        rw [hlogC] at hch1
        have hch2 := hfC.trap r M hoC
        rw [hMA] at hch2
        rw [mem_eq_of hm hch1 hch2]
      | _ => rw [hoCs] at hc; simp [Corr] at hc
  · rw [hoA] at hne; exact absurd rfl hne
  · -- A traps: C is a pure computation
    rw [hoA]
    have htA := exec_trap σ env fuel A s r M hI.ba hlA hoA
    have hoC' := hI.to htA
    obtain ⟨tC, hoCs, -, hMC, hspCs, hLCs⟩ := pure_item hC hoC' hI.bb s (σ := σ) (fuel := fuel)
    rw [hoCs]
    simp only
    have hst := stable σ env fuel A s tC hI.ba hlA
      (fun x hx => hLCs x (fun hw => hI.wr x hw hx)) hspCs
      ⟨by rw [hMC], fun _ _ => by rw [hMC]⟩ (by rw [hoA]; simp)
    rw [hoA] at hst
    obtain ⟨hlog, hc⟩ := hst
    have hfAt := frame σ env fuel A tC hI.ba hlA
    cases hoAt : (exec σ env fuel A tC).out with
    | trap r' M' =>
      rw [hoAt] at hc
      obtain ⟨rfl, hm⟩ := hc
      have hch1 := hfAt.trap r M' hoAt
      rw [hlog, hMC] at hch1
      rw [mem_eq_of hm hch1 (hfA.trap r M hoA)]
    | _ => rw [hoAt] at hc; simp [Corr] at hc

end Clever.Flow.Sched.Sem
