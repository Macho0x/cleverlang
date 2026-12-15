import Clever.Flow.SchedProofs.Footprint

/-!
# Clever.Flow.SchedProofs.Stable — a run depends only on what it reads

`stable`: if `t` agrees with `s` on the locals an instruction reads, on the stack pointer,
on the memory's shape and on every location its run from `s` touched, and that run did not
fail, then the run from `t` logs the same events and ends the same way (`Corr`): the same
outcome and label or trap reason; every local is either set to the same value by both runs
or left as it was by both; the memories agree on every touched location.
-/

namespace Clever.Flow.Sched.Sem

open Clever.Flow Interp Sched

/-- Each local is set to the same value by both runs, or left alone by both. -/
def LCorr (s t s' t' : St) : Prop := ∀ x, t'.L x = s'.L x ∨ (t'.L x = t.L x ∧ s'.L x = s.L x)

/-- Two runs, from `s` and from `t`, end the same way. -/
def Corr (log : List Ev) (s t : St) : Out → Out → Prop
  | .ok s', .ok t' => t'.sp = s'.sp ∧ LCorr s t s' t' ∧ MemAgree log t'.M s'.M
  | .br l s', .br l' t' => l = l' ∧ t'.sp = s'.sp ∧ LCorr s t s' t' ∧ MemAgree log t'.M s'.M
  | .trap r M, .trap r' M' => r = r' ∧ MemAgree log M' M
  | _, _ => False

theorem LCorr.trans {s t s1 t1 s' t' : St} (h1 : LCorr s t s1 t1) (h2 : LCorr s1 t1 s' t') :
    LCorr s t s' t' := by
  intro x
  rcases h2 x with h | ⟨ht, hs⟩
  · exact Or.inl h
  · rcases h1 x with h' | ⟨ht', hs'⟩
    · exact Or.inl (ht.trans (h'.trans hs.symm))
    · exact Or.inr ⟨ht.trans ht', hs.trans hs'⟩

theorem lcorr_same (s t : St) : LCorr s t s t := fun _ => Or.inr ⟨rfl, rfl⟩

theorem lcorr_set (s t : St) (d : LocalId) (v : RV) : LCorr s t (s.set d v) (t.set d v) := by
  intro x
  by_cases h : x = d
  · left; simp [h]
  · right; simp [h]

theorem lcorr_setMany (s t : St) (ds : List LocalId) (vs : List RV) :
    LCorr s t (s.setMany ds vs) (t.setMany ds vs) := by
  intro x
  by_cases h : x ∈ ds
  · left; exact setMany_congr _ _ _ _ _ h
  · right; exact ⟨setMany_other _ _ _ _ h, setMany_other _ _ _ _ h⟩

theorem memAgree_mono {l1 l2 : List Ev} {M1 M2 : Mem} (h : MemAgree l2 M1 M2)
    (hl : ∀ ℓ, logLocs l1 ℓ → logLocs l2 ℓ) : MemAgree l1 M1 M2 :=
  ⟨h.1, fun ℓ hℓ => h.2 ℓ (hl ℓ hℓ)⟩

theorem memAgree_all {log : List Ev} {M1 M2 : Mem} (h : MemAgree log M1 M2)
    (hall : Ev.all ∈ log) : M1 = M2 :=
  mem_ext h.1 fun ℓ => h.2 ℓ ⟨_, hall, trivial⟩

/-- Agreement on a log carries over a run that changed only its written locations. -/
theorem memAgree_after {log l2 : List Ev} {Ms Mt Ms' Mt' : Mem} (h : MemAgree log Mt Ms)
    (hs : Changed l2 Ms' Ms) (ht : Changed l2 Mt' Mt) (hsk : skel Mt' = skel Ms')
    (hw : AgreeOn (logLocs l2) Mt' Ms') : MemAgree (log ++ l2) Mt' Ms' := by
  refine ⟨hsk, fun ℓ hℓ => ?_⟩
  by_cases h2 : logLocs l2 ℓ
  · exact hw ℓ h2
  · have hnw : ¬ logW l2 ℓ := fun h => h2 (logW_locs h)
    rw [ht.1 ℓ hnw, hs.1 ℓ hnw]
    rcases logLocs_append.1 hℓ with h1 | h1
    · exact h.2 ℓ h1
    · exact absurd h1 h2

theorem rdOps_congr {s t : St} {os : List Operand} (I : Info)
    (hos : ∀ o ∈ os, ∀ x ∈ (opLocals o).toList, x ∈ I.reads.toList)
    (hL : ∀ x ∈ I.reads.toList, t.L x = s.L x) : os.map (rdOp t) = os.map (rdOp s) := by
  apply List.map_congr_left
  intro o ho
  exact rdOp_congr fun x hx => hL x (hos o ho x hx)

theorem primVals_congr (σ : Ctx) (p : Prim) (ds : List LocalId) (args : List Operand) {s t : St}
    (h : args.map (rdOp t) = args.map (rdOp s)) : primVals σ p ds args t = primVals σ p ds args s := by
  unfold primVals; rw [h]

theorem mread_congr {σ : Ctx} {s t : St} {a : Access} {x n : Nat} (hs : skel t.M = skel s.M)
    (hsp : t.sp = s.sp) (ha : AgreeOn (touches x n) t.M s.M) :
    mread σ t a x n = mread σ s a x n := by
  unfold mread
  rw [inMem_congr hs, hsp, read_congr hs x n s.sp ha]

/-- A write that succeeds from `s` succeeds from `t`, with corresponding results. -/
theorem mwrite_corr {σ : Ctx} {s t : St} {a : Access} {x : Nat} {bs : ByteArray} {Ms : Mem}
    (hs : skel t.M = skel s.M) (hsp : t.sp = s.sp) (h : mwrite σ s a x bs = some Ms) :
    ∃ Mt, mwrite σ t a x bs = some Mt ∧ skel Mt = skel Ms ∧
      AgreeOn (touches x bs.size) Mt Ms ∧ AgreeOn (fun ℓ => ¬ touches x bs.size ℓ) Mt t.M := by
  obtain ⟨hroot, hin, hw⟩ := mwrite_spec h
  have hin' : inMem t.M x bs.size = true := by rw [inMem_congr hs]; exact hin
  have hsome : (Mem.write t.M x bs t.sp σ.roLo σ.roHi).isSome := by
    rw [hsp, write_isSome hs, hw]; rfl
  obtain ⟨Mt, hMt⟩ := Option.isSome_iff_exists.1 hsome
  have hwt : mwrite σ t a x bs = some Mt := by
    unfold mwrite; rw [hroot, hin']; exact hMt
  have st := write_spec hin' hMt
  have ss := write_spec hin hw
  rw [hsp] at hMt
  exact ⟨Mt, hwt, st.1.trans (hs.trans ss.1.symm), write_congr hin' hin hMt hw,
    fun ℓ hℓ => st.2.1 ℓ hℓ⟩

theorem corr_set {log : List Ev} {s t : St} (d : LocalId) (v : RV) (hsp : t.sp = s.sp)
    (hM : MemAgree log t.M s.M) : Corr log s t (.ok (s.set d v)) (.ok (t.set d v)) :=
  ⟨hsp, lcorr_set s t d v, hM⟩

theorem corr_ok {log : List Ev} {s t : St} (hsp : t.sp = s.sp) (hM : MemAgree log t.M s.M) :
    Corr log s t (.ok s) (.ok t) :=
  ⟨hsp, lcorr_same s t, hM⟩

/-- The result of a single write, from `s` and from `t`. -/
theorem corr_write {σ : Ctx} {s t : St} {a : Access} {x : Nat} {bs : ByteArray} {Ms : Mem}
    (hsp : t.sp = s.sp) (hM : MemAgree [.acc a x bs.size] t.M s.M)
    (h : mwrite σ s a x bs = some Ms) :
    ∃ Mt, mwrite σ t a x bs = some Mt ∧
      Corr [.acc a x bs.size] s t (.ok { s with M := Ms }) (.ok { t with M := Mt }) := by
  obtain ⟨Mt, hwt, hsk, hag, -⟩ := mwrite_corr hM.1 hsp h
  refine ⟨Mt, hwt, hsp, fun _ => Or.inr ⟨rfl, rfl⟩, hsk, fun ℓ hℓ => ?_⟩
  obtain ⟨e, he, hl⟩ := hℓ
  simp only [List.mem_singleton] at he; subst he
  exact hag ℓ hl

theorem not_err_of_ne {o : Out} : (∀ o' , o = o' → o' ≠ .err) → o ≠ .err := fun h => h o rfl

theorem reads_of {env : Env} {i : Inst} {L : Array LocalId} {x : LocalId}
    (h : ∀ y ∈ L.toList, y ∈ (info env i).reads.toList) (hx : x ∈ L.toList) :
    x ∈ (info env i).reads.toList := h x hx

theorem touches_of_log {a : Access} {x n : Nat} {ℓ : Loc} (h : touches x n ℓ) :
    logLocs [.acc a x n] ℓ := by
  unfold logLocs; exact ⟨.acc a x n, List.mem_singleton_self _, h⟩

theorem touches_of_log2l {a b : Access} {x n y m : Nat} {ℓ : Loc} (h : touches x n ℓ) :
    logLocs [.acc a x n, .acc b y m] ℓ := by
  unfold logLocs; exact ⟨.acc a x n, List.mem_cons_self .., h⟩

theorem touches_of_log2r {a b : Access} {x n y m : Nat} {ℓ : Loc} (h : touches y m ℓ) :
    logLocs [.acc a x n, .acc b y m] ℓ := by
  unfold logLocs; exact ⟨.acc b y m, by simp, h⟩

/-- A copy (read through `as`, write through `ad`), from `s` and from `t`. -/
theorem corr_copy {σ : Ctx} {s t : St} {as ad : Access} {xs xd n : Nat} {tmp : ByteArray}
    {Ms : Mem} (hsp : t.sp = s.sp) (hM : MemAgree [.acc as xs n, .acc ad xd tmp.size] t.M s.M)
    (hr : mread σ s as xs n = some tmp) (h : mwrite σ s ad xd tmp = some Ms) :
    mread σ t as xs n = some tmp ∧ ∃ Mt, mwrite σ t ad xd tmp = some Mt ∧
      Corr [.acc as xs n, .acc ad xd tmp.size] s t (.ok { s with M := Ms }) (.ok { t with M := Mt }) := by
  have hrt : mread σ t as xs n = some tmp := by
    rw [mread_congr hM.1 hsp fun ℓ hℓ => hM.2 ℓ (touches_of_log2l hℓ)]; exact hr
  obtain ⟨Mt, hwt, hsk, hag, hfr⟩ := mwrite_corr hM.1 hsp h
  have hfs := (write_spec (mwrite_spec h).2.1 (mwrite_spec h).2.2).2.1
  refine ⟨hrt, Mt, hwt, hsp, fun _ => Or.inr ⟨rfl, rfl⟩, hsk, fun ℓ hℓ => ?_⟩
  by_cases hd : touches xd tmp.size ℓ
  · exact hag ℓ hd
  · rw [hfr ℓ hd, hfs ℓ hd]; exact hM.2 ℓ hℓ

/-- How a list goes on after its first instruction. -/
def seqR (R : Res) (k : St → Res) : Res :=
  match R.out with
  | .ok s' => ⟨(k s').out, R.log ++ (k s').log⟩
  | _ => R

theorem execL_cons (σ : Ctx) (env : Env) (fuel : Nat) (j : Inst) (js : List Inst) (s : St) :
    execL σ env fuel (j :: js) s = seqR (exec σ env fuel j s) (execL σ env fuel js) := rfl

/-- How a block ends, given how its body ended. -/
def blockR (l : String) (R : Res) : Res :=
  match R.out with
  | .br l' s' => if l' = l then ⟨.ok s', R.log⟩ else R
  | _ => R

theorem exec_block (σ : Ctx) (env : Env) (fuel : Nat) (l : String) (b : List Inst) (s : St) :
    exec σ env fuel (.block l b) s = blockR l (execL σ env fuel b s) := rfl

theorem blockR_log (l : String) (R : Res) : (blockR l R).log = R.log := by
  unfold blockR; split
  · split <;> rfl
  · rfl

theorem corr_blockR {l : String} {Rs Rt : Res} {s t : St} (h : Corr Rs.log s t Rs.out Rt.out) :
    Corr (blockR l Rs).log s t (blockR l Rs).out (blockR l Rt).out := by
  rw [blockR_log]
  rcases Rs with ⟨os, ls⟩; rcases Rt with ⟨ot, lt⟩
  simp only at h
  unfold blockR
  cases os <;> cases ot <;> simp only [Corr] at h ⊢ <;> try exact h
  rename_i l1 s1 l2 t1
  obtain ⟨rfl, h⟩ := h
  by_cases hl : l1 = l
  · simp only [hl, ↓reduceIte]; exact h
  · simp only [hl, ↓reduceIte, Corr]; exact ⟨by trivial, h⟩

mutual
theorem stable (σ : Ctx) (env : Env) (fuel : Nat) : ∀ (i : Inst) (s t : St),
    (info env i).barrier = false → noLoop i = true →
    (∀ x ∈ (info env i).reads.toList, t.L x = s.L x) → t.sp = s.sp →
    MemAgree (exec σ env fuel i s).log t.M s.M → (exec σ env fuel i s).out ≠ .err →
    (exec σ env fuel i t).log = (exec σ env fuel i s).log ∧
    Corr (exec σ env fuel i s).log s t (exec σ env fuel i s).out (exec σ env fuel i t).out
  | .block l b, s, t, hb, hl, hL, hsp, hM, hne => by
    have hbj : ∀ j ∈ b, (info env j).barrier = false := fun j hj => by
      cases h : (info env j).barrier
      · rfl
      · exact absurd ((sub_infoList_mem env {} b j hj).barrier h) (by simp [info] at hb ⊢; exact hb)
    rw [exec_block, blockR_log] at hM
    rw [exec_block] at hne
    rw [exec_block, exec_block, blockR_log, blockR_log]
    have hne' : (execL σ env fuel b s).out ≠ .err := by
      intro h; apply hne; unfold blockR; rw [h]; exact h
    obtain ⟨hl', hc⟩ := stableL σ env fuel b (info env (.block l b)) s t
      (fun j hj => sub_infoList_mem env {} b j hj) hbj (by simpa [noLoop] using hl) hL hsp hM hne'
    exact ⟨hl', by have := corr_blockR (l := l) hc; rwa [blockR_log] at this⟩
  | .ite c t e, s, t', hb, hl, hL, hsp, hM, hne => by
    simp only [noLoop, Bool.and_eq_true] at hl
    have hbj : ∀ (L : List Inst), Sub (infoList env {} L) (info env (.ite c t e)) →
        ∀ j ∈ L, (info env j).barrier = false := by
      intro L hL' j hj
      cases h : (info env j).barrier
      · rfl
      · exact absurd (((sub_infoList_mem env {} L j hj).trans hL').barrier h) (by simp [hb])
    have hc : rdOp t' c = rdOp s c := rdOp_congr fun x hx => hL x (ite_reads_cond env c t e x hx)
    show (if (rdOp t' c).isTrue then execL σ env fuel t t' else execL σ env fuel e t').log =
      (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s).log ∧
      Corr (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s).log s t'
        (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s).out
        (if (rdOp t' c).isTrue then execL σ env fuel t t' else execL σ env fuel e t').out
    rw [hc]
    have hM' : MemAgree (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s).log t'.M s.M := hM
    have hne' : (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s).out ≠ .err := hne
    split
    · rename_i hct; simp only [hct, ↓reduceIte] at hM' hne'
      exact stableL σ env fuel t _ s t' (fun j hj => (sub_infoList_mem env {} t j hj).trans (sub_ite_t ..))
        (hbj t (sub_ite_t ..)) hl.1 hL hsp hM' hne'
    · rename_i hct; simp only [hct, ↓reduceIte, Bool.false_eq_true] at hM' hne'
      exact stableL σ env fuel e _ s t' (fun j hj => (sub_infoList_mem env {} e j hj).trans (sub_ite_e ..))
        (hbj e (sub_ite_e ..)) hl.2 hL hsp hM' hne'
  | .loop .., _, _, _, hl, _, _, _, _ => by simp [noLoop] at hl
  | .switch .., _, _, _, hl, _, _, _, _ => by simp [noLoop] at hl
  | .alloca .., _, _, hb, _, _, _, _, _ => by simp [info] at hb
  | .assume .., _, _, hb, _, _, _, _, _ => by simp [info] at hb
  | .par .., _, _, hb, _, _, _, _, _ => by simp [info] at hb
  | .ret .., _, _, hb, _, _, _, _, _ => by simp [info] at hb
  | .halloc .., _, _, hb, _, _, _, _, _ => by simp [info] at hb
  | .hfree .., _, _, hb, _, _, _, _, _ => by simp [info] at hb
  | .hrealloc .., _, _, hb, _, _, _, _, _ | .arenaEnter .., _, _, hb, _, _, _, _, _ | .arenaExit .., _, _, hb, _, _, _, _, _ => by simp [info] at hb
  | .bin d op w a b, s, t, _, _, hL, hsp, hM, _ => by
    have ha : rdOp t a = rdOp s a := rdOp_congr fun x hx => hL x (by simp [info, hx])
    have hb : rdOp t b = rdOp s b := rdOp_congr fun x hx => hL x (by simp [info, hx])
    simp only [exec] at hM ⊢
    simp only [step, ha, hb, okR]
    exact ⟨by trivial, corr_set _ _ hsp hM⟩
  | .not d w a, s, t, _, _, hL, hsp, hM, _ => by
    have ha : rdOp t a = rdOp s a := rdOp_congr fun x hx => hL x (by simp [info, hx])
    simp only [exec] at hM ⊢
    simp only [step, ha, okR]
    exact ⟨by trivial, corr_set _ _ hsp hM⟩
  | .zext d f w a, s, t, _, _, hL, hsp, hM, _ => by
    have ha : rdOp t a = rdOp s a := rdOp_congr fun x hx => hL x (by simp [info, hx])
    simp only [exec] at hM ⊢
    simp only [step, ha, okR]
    exact ⟨by trivial, corr_set _ _ hsp hM⟩
  | .trunc d f w a, s, t, _, _, hL, hsp, hM, _ => by
    have ha : rdOp t a = rdOp s a := rdOp_congr fun x hx => hL x (by simp [info, hx])
    simp only [exec] at hM ⊢
    simp only [step, ha, okR]
    exact ⟨by trivial, corr_set _ _ hsp hM⟩
  | .sext d f w a, s, t, _, _, hL, hsp, hM, _ => by
    have ha : rdOp t a = rdOp s a := rdOp_congr fun x hx => hL x (by simp [info, hx])
    simp only [exec] at hM ⊢
    simp only [step, ha, okR]
    exact ⟨by trivial, corr_set _ _ hsp hM⟩
  | .select d ty c a b, s, t, _, _, hL, hsp, hM, _ => by
    have hc : rdOp t c = rdOp s c := rdOp_congr fun x hx => hL x (by simp [info, hx])
    have ha : rdOp t a = rdOp s a := rdOp_congr fun x hx => hL x (by simp [info, hx])
    have hb : rdOp t b = rdOp s b := rdOp_congr fun x hx => hL x (by simp [info, hx])
    simp only [exec] at hM ⊢
    simp only [step, hc, ha, hb, okR]
    exact ⟨by trivial, corr_set _ _ hsp hM⟩
  | .mov d a, s, t, _, _, hL, hsp, hM, _ => by
    have ha : rdOp t a = rdOp s a := rdOp_congr fun x hx => hL x (by simp [info, hx])
    simp only [exec] at hM ⊢
    simp only [step, ha, okR]
    exact ⟨by trivial, corr_set _ _ hsp hM⟩
  | .dataAddr d g, s, t, _, _, _, hsp, hM, _ => by
    simp only [exec] at hM ⊢
    simp only [step, okR]
    exact ⟨by trivial, corr_set _ _ hsp hM⟩
  | .prim ds p as, s, t, _, _, hL, hsp, hM, _ => by
    have hv : primVals σ p ds as t = primVals σ p ds as s :=
      primVals_congr σ p ds as (rdOps_congr _ (fun o ho x hx => by
        simp only [info, Array.toList_flatMap, List.mem_flatMap, Array.mem_toList_iff]
        exact ⟨o, ho, by simpa using hx⟩) hL)
    simp only [exec] at hM ⊢
    simp only [step, hv, okR]
    exact ⟨by trivial, by rw [setMany_sp, setMany_sp, hsp], lcorr_setMany s t ds _,
      by rw [setMany_M, setMany_M]; exact hM⟩
  | .addr d a, s, t, _, _, hL, hsp, hM, hne => by
    have ha : accAddr t (env.access false a none) = accAddr s (env.access false a none) :=
      accAddr_congr fun x hx => hL x (by rw [accLocals_access] at hx; simp [info, hx])
    simp only [exec, step] at hM hne ⊢
    rw [ha]
    cases hx : accAddr s (env.access false a none) with
    | none => simp [hx, errR] at hne
    | some x =>
      simp only [hx, okR] at hM ⊢
      exact ⟨by trivial, corr_set _ _ hsp hM⟩
  | .load d w a, s, t, _, _, hL, hsp, hM, hne => by
    have ha : accAddr t (env.access false a (some w.bytes)) = accAddr s (env.access false a (some w.bytes)) :=
      accAddr_congr fun x hx => hL x (by rw [accLocals_access] at hx; simp [info, hx])
    simp only [exec, step] at hM hne ⊢
    rw [ha]
    cases hx : accAddr s (env.access false a (some w.bytes)) with
    | none => simp [hx, errR] at hne
    | some x =>
      simp only [hx] at hM hne ⊢
      cases hr : mread σ s (env.access false a (some w.bytes)) x w.bytes with
      | none => simp [hr, errR] at hne
      | some B =>
        simp only [hr] at hM hne
        cases hld : ldRV B 0 w with
        | none => simp [hld, errR] at hne
        | some r =>
          simp only [hld] at hM
          have hrt : mread σ t (env.access false a (some w.bytes)) x w.bytes = some B := by
            rw [mread_congr hM.1 hsp fun ℓ hℓ => hM.2 ℓ (touches_of_log hℓ)]; exact hr
          simp only [hr, hrt, hld]
          exact ⟨by trivial, corr_set _ _ hsp hM⟩
  | .vload d lane n a, s, t, _, _, hL, hsp, hM, hne => by
    have ha : accAddr t (env.access false a (some (lane.bytes * n))) =
        accAddr s (env.access false a (some (lane.bytes * n))) :=
      accAddr_congr fun x hx => hL x (by rw [accLocals_access] at hx; simp [info, hx])
    simp only [exec, step] at hM hne ⊢
    rw [ha]
    cases hx : accAddr s (env.access false a (some (lane.bytes * n))) with
    | none => simp [hx, errR] at hne
    | some x =>
      simp only [hx] at hM hne ⊢
      cases hr : mread σ s (env.access false a (some (lane.bytes * n))) x (n * lane.bytes) with
      | none => simp [hr, errR] at hne
      | some B =>
        simp only [hr] at hM hne
        have hrt : mread σ t (env.access false a (some (lane.bytes * n))) x (n * lane.bytes) = some B := by
          rw [mread_congr hM.1 hsp fun ℓ hℓ => hM.2 ℓ (touches_of_log hℓ)]; exact hr
        simp only [hr, hrt]
        exact ⟨by trivial, corr_set _ _ hsp hM⟩
  | .store w a v, s, t, _, _, hL, hsp, hM, hne => by
    have ha : accAddr t (env.access true a (some w.bytes)) = accAddr s (env.access true a (some w.bytes)) :=
      accAddr_congr fun x hx => hL x (by rw [accLocals_access] at hx; simp [info, hx])
    have hv : rdOp t v = rdOp s v := rdOp_congr fun x hx => hL x (by simp [info, hx])
    simp only [exec, step] at hM hne ⊢
    rw [ha, hv]
    cases hx : accAddr s (env.access true a (some w.bytes)) with
    | none => simp [hx, errR] at hne
    | some x =>
      cases hvv : rdOp s v with
      | undef => simp [hx, hvv, errR] at hne
      | vec _ => simp [hx, hvv, errR] at hne
      | v lo hi =>
        simp only [hx, hvv] at hM hne ⊢
        cases hw : mwrite σ s (env.access true a (some w.bytes)) x (stBytes w lo hi) with
        | none => simp [hw, errR] at hne
        | some Ms =>
          simp only [hw] at hM ⊢
          obtain ⟨Mt, hwt, hc⟩ := corr_write hsp hM hw
          simp only [hwt]
          exact ⟨by trivial, hc⟩
  | .vstore lane n a v, s, t, _, _, hL, hsp, hM, hne => by
    have ha : accAddr t (env.access true a (some (lane.bytes * n))) =
        accAddr s (env.access true a (some (lane.bytes * n))) :=
      accAddr_congr fun x hx => hL x (by rw [accLocals_access] at hx; simp [info, hx])
    have hv : rdOp t v = rdOp s v := rdOp_congr fun x hx => hL x (by simp [info, hx])
    simp only [exec, step] at hM hne ⊢
    rw [ha, hv]
    cases hx : accAddr s (env.access true a (some (lane.bytes * n))) with
    | none => simp [hx, errR] at hne
    | some x =>
      cases hvv : rdOp s v with
      | undef => simp [hx, hvv, errR] at hne
      | v _ _ => simp [hx, hvv, errR] at hne
      | vec lanes =>
        simp only [hx, hvv] at hM hne ⊢
        cases hw : mwrite σ s (env.access true a (some (lane.bytes * n))) x (vstoreBytes lane n lanes) with
        | none => simp [hw, errR] at hne
        | some Ms =>
          simp only [hw] at hM ⊢
          obtain ⟨Mt, hwt, hc⟩ := corr_write hsp hM hw
          simp only [hwt]
          exact ⟨by trivial, hc⟩
  | .memcpy d src n, s, t, _, _, hL, hsp, hM, hne => by
    have hd : accAddr t (env.access true d (some n)) = accAddr s (env.access true d (some n)) :=
      accAddr_congr fun x hx => hL x (by rw [accLocals_access] at hx; simp [info, hx])
    have hs : accAddr t (env.access false src (some n)) = accAddr s (env.access false src (some n)) :=
      accAddr_congr fun x hx => hL x (by rw [accLocals_access] at hx; simp [info, hx])
    simp only [exec, step] at hM hne ⊢
    rw [hd, hs]
    cases hxd : accAddr s (env.access true d (some n)) with
    | none => simp [hxd, errR] at hne
    | some xd =>
      cases hxs : accAddr s (env.access false src (some n)) with
      | none => simp [hxd, hxs, errR] at hne
      | some xs =>
        simp only [hxd, hxs] at hM hne ⊢
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte, okR] at hM ⊢
          exact ⟨by trivial, corr_ok hsp hM⟩
        · simp only [hn, ↓reduceIte] at hM hne ⊢
          cases hr : mread σ s (env.access false src (some n)) xs n with
          | none => simp [hr, errR] at hne
          | some tmp =>
            simp only [hr] at hM hne
            cases hw : mwrite σ s (env.access true d (some n)) xd tmp with
            | none => simp [hw, errR] at hne
            | some Ms =>
              simp only [hw] at hM
              obtain ⟨hrt, Mt, hwt, hc⟩ := corr_copy hsp hM hr hw
              simp only [hr, hw, hrt, hwt]
              exact ⟨by trivial, hc⟩
  | .memset d b n, s, t, _, _, hL, hsp, hM, hne => by
    have hd : accAddr t (env.access true d (some n)) = accAddr s (env.access true d (some n)) :=
      accAddr_congr fun x hx => hL x (by rw [accLocals_access] at hx; simp [info, hx])
    simp only [exec, step] at hM hne ⊢
    rw [hd]
    cases hxd : accAddr s (env.access true d (some n)) with
    | none => simp [hxd, errR] at hne
    | some xd =>
      simp only [hxd] at hM hne ⊢
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, okR] at hM ⊢
        exact ⟨by trivial, corr_ok hsp hM⟩
      · simp only [hn, ↓reduceIte] at hM hne ⊢
        cases hw : mwrite σ s (env.access true d (some n)) xd (fill (zeroBytes n) b.toUInt8 0 n) with
        | none => simp [hw, errR] at hne
        | some Ms =>
          simp only [hw] at hM ⊢
          obtain ⟨Mt, hwt, hc⟩ := corr_write hsp hM hw
          simp only [hwt]
          exact ⟨by trivial, hc⟩
  | .copyBytes d src cn, s, t, _, _, hL, hsp, hM, hne => by
    have hd : accAddr t (env.access true d none) = accAddr s (env.access true d none) :=
      accAddr_congr fun x hx => hL x (by rw [accLocals_access] at hx; simp [info, hx])
    have hs : accAddr t (env.access false src none) = accAddr s (env.access false src none) :=
      accAddr_congr fun x hx => hL x (by rw [accLocals_access] at hx; simp [info, hx])
    have hn : rdOp t cn = rdOp s cn := rdOp_congr fun x hx => hL x (by simp [info, hx])
    simp only [exec, step] at hM hne ⊢
    rw [hd, hs, hn]
    cases hxd : accAddr s (env.access true d none) with
    | none => simp [hxd, errR] at hne
    | some xd =>
      cases hxs : accAddr s (env.access false src none) with
      | none => simp [hxd, hxs, errR] at hne
      | some xs =>
        cases hnn : rdOp s cn with
        | undef => simp [hxd, hxs, hnn, errR] at hne
        | vec _ => simp [hxd, hxs, hnn, errR] at hne
        | v nlo nhi =>
          simp only [hxd, hxs, hnn] at hM hne ⊢
          by_cases h0 : nlo.toNat = 0
          · simp only [h0, ↓reduceIte, okR] at hM ⊢
            exact ⟨by trivial, corr_ok hsp hM⟩
          · simp only [h0, ↓reduceIte] at hM hne ⊢
            by_cases hov : xd < xs + nlo.toNat ∧ xs < xd + nlo.toNat
            · simp [hov, errR] at hne
            · simp only [hov, ↓reduceIte] at hM hne ⊢
              cases hr : mread σ s (env.access false src none) xs nlo.toNat with
              | none => simp [hr, errR] at hne
              | some tmp =>
                simp only [hr] at hM hne
                cases hw : mwrite σ s (env.access true d none) xd tmp with
                | none => simp [hw, errR] at hne
                | some Ms =>
                  simp only [hw] at hM
                  obtain ⟨hrt, Mt, hwt, hc⟩ := corr_copy hsp hM hr hw
                  simp only [hr, hw, hrt, hwt]
                  exact ⟨by trivial, hc⟩
  | .fillBytes d cb cn, s, t, _, _, hL, hsp, hM, hne => by
    have hd : accAddr t (env.access true d none) = accAddr s (env.access true d none) :=
      accAddr_congr fun x hx => hL x (by rw [accLocals_access] at hx; simp [info, hx])
    have hb : rdOp t cb = rdOp s cb := rdOp_congr fun x hx => hL x (by simp [info, hx])
    have hn : rdOp t cn = rdOp s cn := rdOp_congr fun x hx => hL x (by simp [info, hx])
    simp only [exec, step] at hM hne ⊢
    rw [hd, hb, hn]
    cases hxd : accAddr s (env.access true d none) with
    | none => simp [hxd, errR] at hne
    | some xd =>
      cases hbb : rdOp s cb with
      | undef => simp [hxd, hbb, errR] at hne
      | vec _ => simp [hxd, hbb, errR] at hne
      | v bb bhi =>
        cases hnn : rdOp s cn with
        | undef => simp [hxd, hbb, hnn, errR] at hne
        | vec _ => simp [hxd, hbb, hnn, errR] at hne
        | v nlo nhi =>
          simp only [hxd, hbb, hnn] at hM hne ⊢
          by_cases h0 : nlo.toNat = 0
          · simp only [h0, ↓reduceIte, okR] at hM ⊢
            exact ⟨by trivial, corr_ok hsp hM⟩
          · simp only [h0, ↓reduceIte] at hM hne ⊢
            cases hw : mwrite σ s (env.access true d none) xd (fill (zeroBytes nlo.toNat) bb.toUInt8 0 nlo.toNat) with
            | none => simp [hw, errR] at hne
            | some Ms =>
              simp only [hw] at hM ⊢
              obtain ⟨Mt, hwt, hc⟩ := corr_write hsp hM hw
              simp only [hwt]
              exact ⟨by trivial, hc⟩
  | .call k ds f as, s, t, _, _, hL, hsp, hM, hne => by
    have hv : as.map (rdOp t) = as.map (rdOp s) :=
      rdOps_congr _ (fun o ho x hx => by
        simp only [info, Array.toList_flatMap, List.mem_flatMap, Array.mem_toList_iff]
        exact ⟨o, ho, by simpa using hx⟩) hL
    simp only [exec, step] at hM hne ⊢
    rw [hv]
    unfold callR at hM hne ⊢
    split
    · rename_i hu; simp only [hu, ↓reduceIte, errR] at hne; exact absurd rfl hne
    · rename_i hu
      simp only [hu, Bool.false_eq_true, ↓reduceIte] at hM hne ⊢
      cases hc : σ.call k f (as.map (rdOp s)) s.M s.sp with
      | ret vs M =>
        simp only [hc] at hM
        have hMeq : t.M = s.M := memAgree_all hM (List.mem_singleton_self _)
        simp only [hMeq, hsp, hc]
        refine ⟨by trivial, by rw [setMany_sp, setMany_sp], lcorr_setMany _ _ ds vs, ?_⟩
        rw [setMany_M, setMany_M]; exact ⟨rfl, fun _ _ => rfl⟩
      | trap r M =>
        simp only [hc] at hM
        have hMeq : t.M = s.M := memAgree_all hM (List.mem_singleton_self _)
        simp only [hMeq, hsp, hc]
        exact ⟨by trivial, rfl, rfl, fun _ _ => rfl⟩
      | err => simp [hc, errR] at hne
  | .trap r n, s, t, _, _, _, _, hM, _ => by
    exact ⟨rfl, rfl, hM⟩
  | .br l, s, t, _, _, _, hsp, hM, _ => by
    exact ⟨rfl, rfl, hsp, lcorr_same s t, hM⟩
  | .brIf c l, s, t, _, _, hL, hsp, hM, _ => by
    have hc : rdOp t c = rdOp s c := rdOp_congr fun x hx => hL x (by simp [info, hx])
    simp only [exec, step] at hM ⊢
    rw [hc]
    split
    · rename_i h; simp only [h, ↓reduceIte] at hM; exact ⟨by trivial, by trivial, hsp, lcorr_same s t, hM⟩
    · rename_i h; simp only [h, Bool.false_eq_true, ↓reduceIte, okR] at hM; exact ⟨by trivial, corr_ok hsp hM⟩

theorem stableL (σ : Ctx) (env : Env) (fuel : Nat) : ∀ (l : List Inst) (I : Info) (s t : St),
    (∀ j ∈ l, Sub (info env j) I) → (∀ j ∈ l, (info env j).barrier = false) →
    noLoopL l = true → (∀ x ∈ I.reads.toList, t.L x = s.L x) → t.sp = s.sp →
    MemAgree (execL σ env fuel l s).log t.M s.M → (execL σ env fuel l s).out ≠ .err →
    (execL σ env fuel l t).log = (execL σ env fuel l s).log ∧
    Corr (execL σ env fuel l s).log s t (execL σ env fuel l s).out (execL σ env fuel l t).out
  | [], I, s, t, _, _, _, _, hsp, hM, _ => ⟨rfl, corr_ok hsp hM⟩
  | j :: js, I, s, t, hI, hb, hl, hL, hsp, hM, hne => by
    simp only [noLoopL, Bool.and_eq_true] at hl
    rw [execL_cons] at hM hne ⊢
    rw [execL_cons]
    have hj0 : j ∈ j :: js := List.mem_cons_self ..
    have hIs : ∀ k ∈ js, Sub (info env k) I := fun k hk => hI k (List.mem_cons_of_mem _ hk)
    have hbs : ∀ k ∈ js, (info env k).barrier = false := fun k hk => hb k (List.mem_cons_of_mem _ hk)
    have hLj : ∀ x ∈ (info env j).reads.toList, t.L x = s.L x := fun x hx => hL x ((hI j hj0).reads x hx)
    have hfs := frame σ env fuel j s (hb j hj0) hl.1
    have hft := frame σ env fuel j t (hb j hj0) hl.1
    have hst := stable σ env fuel j s t (hb j hj0) hl.1 hLj hsp
    generalize exec σ env fuel j s = Rs at hfs hst hM hne ⊢
    generalize exec σ env fuel j t = Rt at hft hst ⊢
    rcases Rs with ⟨os, ls⟩
    rcases Rt with ⟨ot, lt⟩
    cases os with
    | ok s1 =>
      simp only [seqR] at hM hne ⊢
      have hMj : MemAgree ls t.M s.M := memAgree_mono hM fun ℓ hℓ => logLocs_append.2 (Or.inl hℓ)
      obtain ⟨hlt, hc⟩ := hst hMj (by simp)
      simp only at hlt hc
      rw [hlt] at hft ⊢
      cases ot with
      | ok t1 =>
        obtain ⟨hsp1, hl1, hm1⟩ := hc
        obtain ⟨-, -, hch1s⟩ := hfs.ok s1 (Or.inl rfl)
        obtain ⟨-, -, hch1t⟩ := hft.ok t1 (Or.inl rfl)
        simp only [seqR]
        have hL1 : ∀ x ∈ I.reads.toList, t1.L x = s1.L x := by
          intro x hx
          rcases hl1 x with h | ⟨ht, hs⟩
          · exact h
          · rw [ht, hs]; exact hL x hx
        have hMr : MemAgree (execL σ env fuel js s1).log t1.M s1.M := by
          refine ⟨hm1.1, fun ℓ hℓ => ?_⟩
          by_cases h1 : logLocs ls ℓ
          · exact hm1.2 ℓ h1
          · have hnw : ¬ logW ls ℓ := fun h => h1 (logW_locs h)
            rw [hch1t.1 ℓ hnw, hch1s.1 ℓ hnw]
            exact hM.2 ℓ (logLocs_append.2 (Or.inr hℓ))
        have hst2 := stableL σ env fuel js I s1 t1 hIs hbs hl.2 hL1 hsp1 hMr hne
        have hfs2 := frameL σ env fuel js I s1 hIs hbs hl.2
        have hft2 := frameL σ env fuel js I t1 hIs hbs hl.2
        generalize execL σ env fuel js s1 = R2s at hst2 hfs2 hne ⊢
        generalize execL σ env fuel js t1 = R2t at hst2 hft2 ⊢
        rcases R2s with ⟨o2s, l2⟩; rcases R2t with ⟨o2t, l2'⟩
        obtain ⟨hl2, hc2⟩ := hst2
        simp only at hl2 hc2 hfs2 hft2 ⊢
        subst hl2
        refine ⟨rfl, ?_⟩
        cases o2s <;> cases o2t <;> simp only [Corr] at hc2 ⊢ <;> try exact hc2
        · rename_i s' t'
          obtain ⟨hsp2, hl2, hm2⟩ := hc2
          exact ⟨hsp2, hl1.trans hl2, memAgree_after hm1 (hfs2.ok s' (Or.inl rfl)).2.2
            (hft2.ok t' (Or.inl rfl)).2.2 hm2.1 hm2.2⟩
        · rename_i l s' l' t'
          obtain ⟨rfl, hsp2, hl2, hm2⟩ := hc2
          exact ⟨rfl, hsp2, hl1.trans hl2, memAgree_after hm1 (hfs2.ok s' (Or.inr ⟨_, rfl⟩)).2.2
            (hft2.ok t' (Or.inr ⟨_, rfl⟩)).2.2 hm2.1 hm2.2⟩
        · rename_i r Ms r' Mt
          obtain ⟨rfl, hm2⟩ := hc2
          exact ⟨rfl, memAgree_after hm1 (hfs2.trap r Ms rfl) (hft2.trap r Mt rfl) hm2.1 hm2.2⟩
      | _ => simp [Corr] at hc
    | _ =>
      simp only [seqR] at hM hne ⊢
      obtain ⟨hlt, hc⟩ := hst hM hne
      simp only at hlt hc
      cases ot <;> simp only [Corr] at hc ⊢ <;> first | exact ⟨hlt, hc⟩ | exact absurd hc id
end

end Clever.Flow.Sched.Sem
