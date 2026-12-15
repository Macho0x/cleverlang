import Clever.Flow.SchedProofs.Stable

/-!
# Clever.Flow.SchedProofs.Commute — independent items commute

`commute`: if `depends env (info env A) (info env C)` is false for two items `A` then `C`,
running `[C, A]` gives what running `[A, C]` gives, whenever the latter does not fail.
`bubble` lifts this to moving an item over a run of items it does not depend on, and
`run_respects` to every reordering built that way (`Respects`).
-/

namespace Clever.Flow.Sched.Sem

open Clever.Flow Interp Sched

/-! ## How a single instruction can end -/

/-- `step` ends normally, fails, traps (only an instruction that may trap), or branches (only
`br`/`brIf`). -/
theorem step_shape (σ : Ctx) (env : Env) (i : Inst) (s : St) :
    (∃ s', (step σ env i s).out = .ok s') ∨ (step σ env i s).out = .err ∨
    (∃ r M, (step σ env i s).out = .trap r M ∧ (info env i).trapper = true) ∨
    (∃ l s', (step σ env i s).out = .br l s' ∧ (i = .br l ∨ ∃ c, i = .brIf c l)) ∨
    (∃ vs M, (step σ env i s).out = .ret vs M) := by
  cases i <;> simp only [step, okR, errR, callR] <;> (repeat' split) <;>
    simp [info]

theorem exec_eq_step (σ : Ctx) (env : Env) (fuel : Nat) (i : Inst) (s : St)
    (h1 : ∀ l b, i ≠ .block l b) (h2 : ∀ l b, i ≠ .loop l b) (h3 : ∀ c t e, i ≠ .ite c t e)
    (h4 : ∀ c w as d, i ≠ .switch c w as d) :
    exec σ env fuel i s = step σ env i s := by
  cases i <;> first | rfl | exact absurd rfl (h4 _ _ _ _) | (exfalso; simp_all)

theorem step_br {σ : Ctx} {env : Env} {i : Inst} {s s' : St} {l : String}
    (h : (step σ env i s).out = .br l s') : i = .br l ∨ ∃ c, i = .brIf c l := by
  rcases step_shape σ env i s with ⟨_, h'⟩ | h' | ⟨_, _, h', -⟩ | ⟨l', _, h', hi⟩ | ⟨_, _, h'⟩ <;>
    rw [h] at h' <;> try cases h'
  exact hi

theorem step_trap {σ : Ctx} {env : Env} {i : Inst} {s : St} {r : TrapReason} {M : Mem}
    (h : (step σ env i s).out = .trap r M) : (info env i).trapper = true := by
  rcases step_shape σ env i s with ⟨_, h'⟩ | h' | ⟨_, _, h', ht⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h'⟩ <;>
    rw [h] at h' <;> try cases h'
  exact ht

theorem blockR_br {l l' : String} {R : Res} {s' : St} (h : (blockR l R).out = .br l' s') :
    R.out = .br l' s' ∧ l' ≠ l := by
  unfold blockR at h
  split at h
  · rename_i l'' s'' heq
    split at h
    · cases h
    · rename_i hne; rw [heq] at h ⊢; cases h; exact ⟨rfl, hne⟩
  · rename_i hno; exact absurd h (hno _ _)

theorem seqR_out {R : Res} {k : St → Res} {o : Out} (h : (seqR R k).out = o) :
    (∃ s1, R.out = .ok s1 ∧ (k s1).out = o) ∨ (R.out = o ∧ ∀ s1, R.out ≠ .ok s1) := by
  unfold seqR at h
  split at h
  · rename_i s1 h1; exact Or.inl ⟨s1, h1, h⟩
  · rename_i hno; exact Or.inr ⟨h, fun s1 h1 => hno s1 h1⟩

/-! ## Units branch only to their own labels -/

mutual
theorem inst_br (σ : Ctx) (env : Env) (fuel : Nat) :
    ∀ (i : Inst) (bound : List String) (s s' : St) (l : String),
    instOk bound i = true → (exec σ env fuel i s).out = .br l s' → l ∈ bound
  | .block l' b, bound, s, s', l, hok, h => by
    rw [exec_block] at h
    obtain ⟨h1, hne⟩ := blockR_br h
    have := list_br σ env fuel b (l' :: bound) s s' l (by simpa [instOk] using hok) h1
    simpa [hne] using this
  | .ite c t e, bound, s, s', l, hok, h => by
    simp only [instOk, Bool.and_eq_true] at hok
    change (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s).out = _ at h
    split at h
    · exact list_br σ env fuel t bound s s' l hok.1 h
    · exact list_br σ env fuel e bound s s' l hok.2 h
  | .loop .., _, _, _, _, hok, _ => by simp [instOk] at hok
  | .br l', bound, s, s', l, hok, h => by
    simp only [exec, step, Out.br.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simpa [instOk] using hok
  | .brIf c l', bound, s, s', l, hok, h => by
    simp only [exec, step] at h
    split at h
    · simp only [Out.br.injEq] at h; obtain ⟨rfl, -⟩ := h; simpa [instOk] using hok
    · cases h
  | .bin .., _, _, _, _, _, h | .not .., _, _, _, _, _, h | .zext .., _, _, _, _, _, h
  | .trunc .., _, _, _, _, _, h | .sext .., _, _, _, _, _, h | .select .., _, _, _, _, _, h
  | .mov .., _, _, _, _, _, h | .alloca .., _, _, _, _, _, h | .dataAddr .., _, _, _, _, _, h
  | .addr .., _, _, _, _, _, h | .load .., _, _, _, _, _, h | .store .., _, _, _, _, _, h
  | .memcpy .., _, _, _, _, _, h | .memset .., _, _, _, _, _, h | .prim .., _, _, _, _, _, h
  | .vload .., _, _, _, _, _, h | .vstore .., _, _, _, _, _, h | .assume .., _, _, _, _, _, h
  | .par .., _, _, _, _, _, h | .copyBytes .., _, _, _, _, _, h | .fillBytes .., _, _, _, _, _, h
  | .call .., _, _, _, _, _, h | .trap .., _, _, _, _, _, h | .ret .., _, _, _, _, _, h
  | .halloc .., _, _, _, _, _, h | .hfree .., _, _, _, _, _, h | .hrealloc .., _, _, _, _, _, h | .arenaEnter .., _, _, _, _, _, h | .arenaExit .., _, _, _, _, _, h => by
    rcases step_br h with h' | ⟨_, h'⟩ <;> cases h'

theorem list_br (σ : Ctx) (env : Env) (fuel : Nat) :
    ∀ (b : List Inst) (bound : List String) (s s' : St) (l : String),
    unitOk bound b = true → (execL σ env fuel b s).out = .br l s' → l ∈ bound
  | [], _, s, s', l, _, h => by simp [execL, okR] at h
  | j :: js, bound, s, s', l, hok, h => by
    simp only [unitOk, Bool.and_eq_true] at hok
    rw [execL_cons] at h
    rcases seqR_out h with ⟨s1, -, h2⟩ | ⟨h1, -⟩
    · exact list_br σ env fuel js bound s1 s' l hok.2 h2
    · exact inst_br σ env fuel j bound s s' l hok.1 h1
end

/-! ## What `info` says statically -/

/-- The properties of an `Info` the commutation relies on: anything that accesses memory, calls
or may trap is `ordered`; every access's address locals are read. -/
structure InfoOk (I : Info) : Prop where
  mem : ∀ a ∈ I.mem.toList, I.ordered = true
  call : I.call = true → I.ordered = true
  trapper : I.trapper = true → I.ordered = true
  locals : ∀ a ∈ I.mem.toList, ∀ x ∈ accLocals a, x ∈ I.reads.toList
  calltrap : I.call = true → I.trapper = true

theorem infoOk_empty : InfoOk {} := ⟨by simp, by simp, by simp, by simp, by simp⟩

theorem infoOk_union {a b : Info} (ha : InfoOk a) (hb : InfoOk b) : InfoOk (a.union b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [Info.union, Array.toList_append, List.mem_append, Bool.or_eq_true] at hx ⊢
    rcases hx with hx | hx; exact Or.inl (ha.mem x hx); exact Or.inr (hb.mem x hx)
  · intro h; simp only [Info.union, Bool.or_eq_true] at h ⊢
    rcases h with h | h; exact Or.inl (ha.call h); exact Or.inr (hb.call h)
  · intro h; simp only [Info.union, Bool.or_eq_true] at h ⊢
    rcases h with h | h; exact Or.inl (ha.trapper h); exact Or.inr (hb.trapper h)
  · intro x hx y hy; simp only [Info.union, Array.toList_append, List.mem_append] at hx ⊢
    rcases hx with hx | hx; exact Or.inl (ha.locals x hx y hy); exact Or.inr (hb.locals x hx y hy)
  · intro h; simp only [Info.union, Bool.or_eq_true] at h ⊢
    rcases h with h | h; exact Or.inl (ha.calltrap h); exact Or.inr (hb.calltrap h)

mutual
theorem infoOk (env : Env) : ∀ (i : Inst), InfoOk (info env i)
  | .block _ b => infoListOk env {} b infoOk_empty
  | .loop _ b => infoListOk env {} b infoOk_empty
  | .ite c t e => by
    have h := infoListOk env _ e (infoListOk env {} t infoOk_empty)
    refine ⟨h.mem, h.call, h.trapper, fun a ha x hx => ?_, h.calltrap⟩
    simp only [info, Array.toList_append, List.mem_append]
    exact Or.inr (h.locals a ha x hx)
  | .switch c _ as d => by
    have h := infoArmsOk env _ as (infoListOk env {} d infoOk_empty)
    refine ⟨h.mem, h.call, h.trapper, fun a ha x hx => ?_, h.calltrap⟩
    simp only [info, Array.toList_append, List.mem_append]
    exact Or.inr (h.locals a ha x hx)
  | .load .. | .vload .. | .store .. | .vstore .. | .memcpy .. | .memset .. | .copyBytes ..
  | .fillBytes .. => by
    refine ⟨by simp [info], by simp [info], by simp [info], ?_, by simp [info]⟩
    intro a ha x hx
    simp only [info, List.mem_cons, Array.toList_append, List.mem_append, List.mem_singleton,
      List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl <;> rw [accLocals_access] at hx <;> simp_all
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .mov .. | .alloca ..
  | .dataAddr .. | .addr .. | .prim .. | .assume .. | .par .. | .call .. | .trap .. | .br ..
  | .brIf .. | .ret .. | .halloc .. | .hfree .. | .hrealloc .. | .arenaEnter .. | .arenaExit .. => by
    refine ⟨by simp [info], by simp [info], by simp [info], by simp [info], by simp [info]⟩

theorem infoListOk (env : Env) : ∀ (acc : Info) (l : List Inst), InfoOk acc → InfoOk (infoList env acc l)
  | acc, [], h => h
  | acc, j :: js, h => infoListOk env _ js (infoOk_union h (infoOk env j))

theorem infoArmsOk (env : Env) : ∀ (acc : Info) (as : List (List Nat × List Inst)), InfoOk acc →
    InfoOk (infoArms env acc as)
  | acc, [], h => h
  | acc, (_, b) :: rest, h => infoArmsOk env _ rest (infoListOk env acc b h)
end

/-! ## Items -/

theorem isGuard_cases {i : Inst} (h : isGuard i = true) :
    ∃ c r n, i = .ite c [.trap r n] [] ∨ i = .ite c [] [.trap r n] := by
  unfold isGuard at h
  split at h
  · exact ⟨_, _, _, Or.inl rfl⟩
  · exact ⟨_, _, _, Or.inr rfl⟩
  · cases h

theorem isItem_cases {i : Inst} (h : isItem i = true) :
    (∀ l b, i ≠ .block l b) ∧ (∀ l b, i ≠ .loop l b) ∧ (∀ c t e, i ≠ .ite c t e) ∧
      (∀ l, i ≠ .br l) ∧ (∀ c l, i ≠ .brIf c l) ∧ (∀ vs, i ≠ .ret vs) ∧
      (∀ c w as d, i ≠ .switch c w as d) ∨
    (∃ c r n, i = .ite c [.trap r n] [] ∨ i = .ite c [] [.trap r n]) ∨
    (∃ l b, i = .block l b ∧ unitOk [l] b = true) := by
  cases i with
  | ite c t e => right; left; exact isGuard_cases (by simpa [isItem] using h)
  | block l b => right; right; exact ⟨l, b, rfl, by simpa [isItem, isUnit] using h⟩
  | loop | br | brIf | ret | alloca | par | halloc | hfree | hrealloc | trap | switch =>
    simp [isItem] at h
  | _ => left; simp

mutual
theorem noLoop_of_instOk : ∀ (bound : List String) (i : Inst), instOk bound i = true → noLoop i = true
  | bound, .block l b, h => by simp only [instOk] at h; simp only [noLoop]; exact noLoopL_of_unitOk _ _ h
  | bound, .ite c t e, h => by
    simp only [instOk, Bool.and_eq_true] at h
    simp only [noLoop, Bool.and_eq_true]
    exact ⟨noLoopL_of_unitOk _ _ h.1, noLoopL_of_unitOk _ _ h.2⟩
  | _, .loop .., h => by simp [instOk] at h
  | _, .switch .., h => by simp [instOk] at h
  | _, .bin .., _ | _, .not .., _ | _, .zext .., _ | _, .trunc .., _ | _, .sext .., _
  | _, .select .., _ | _, .mov .., _ | _, .alloca .., _ | _, .dataAddr .., _ | _, .addr .., _
  | _, .load .., _ | _, .store .., _ | _, .memcpy .., _ | _, .memset .., _ | _, .prim .., _
  | _, .vload .., _ | _, .vstore .., _ | _, .assume .., _ | _, .par .., _ | _, .copyBytes .., _
  | _, .fillBytes .., _ | _, .call .., _ | _, .trap .., _ | _, .br .., _ | _, .brIf .., _
  | _, .ret .., _ | _, .halloc .., _ | _, .hfree .., _ | _, .hrealloc .., _ | _, .arenaEnter .., _ | _, .arenaExit .., _ => rfl

theorem noLoopL_of_unitOk : ∀ (bound : List String) (b : List Inst), unitOk bound b = true →
    noLoopL b = true
  | _, [], _ => rfl
  | bound, j :: js, h => by
    simp only [unitOk, Bool.and_eq_true] at h
    simp only [noLoopL, Bool.and_eq_true]
    exact ⟨noLoop_of_instOk _ _ h.1, noLoopL_of_unitOk _ _ h.2⟩
end

theorem isItem_noLoop {i : Inst} (h : isItem i = true) : noLoop i = true := by
  rcases isItem_cases h with ⟨h1, h2, h3, -, -, -, h7⟩ | ⟨c, r, n, rfl | rfl⟩ | ⟨l, b, rfl, hb⟩
  · cases i <;> first | rfl | exact absurd rfl (h7 _ _ _ _) | (exfalso; simp_all)
  · rfl
  · rfl
  · simp only [noLoop]; exact noLoopL_of_unitOk _ _ hb

/-- An item (not a barrier) ends normally, traps or fails: it never branches, returns or runs
out of fuel. -/
theorem item_out {σ : Ctx} {env : Env} {fuel : Nat} {i : Inst} (hi : isItem i = true)
    (hb : (info env i).barrier = false) (s : St) :
    (∃ s', (exec σ env fuel i s).out = .ok s') ∨ (exec σ env fuel i s).out = .err ∨
    (∃ r M, (exec σ env fuel i s).out = .trap r M) := by
  have hf := frame σ env fuel i s hb (isItem_noLoop hi)
  rcases isItem_cases hi with ⟨h1, h2, h3, h4, h5, -, h7⟩ | ⟨c, r, n, rfl | rfl⟩ | ⟨l, b, rfl, hub⟩
  · rw [exec_eq_step σ env fuel i s h1 h2 h3 h7] at hf ⊢
    rcases step_shape σ env i s with h | h | ⟨r, M, h, -⟩ | ⟨l, s', h, hbr⟩ | ⟨vs, M, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨r, M, h⟩)
    · rcases hbr with rfl | ⟨c, rfl⟩
      · exact absurd rfl (h4 l)
      · exact absurd rfl (h5 c l)
    · exact absurd h (hf.noret vs M)
  · have e : exec σ env fuel (.ite c [.trap r n] []) s =
        if (rdOp s c).isTrue then execL σ env fuel [.trap r n] s else execL σ env fuel [] s := rfl
    rw [e]
    split
    · right; right; exact ⟨r, s.M, rfl⟩
    · left; exact ⟨s, rfl⟩
  · have e : exec σ env fuel (.ite c [] [.trap r n]) s =
        if (rdOp s c).isTrue then execL σ env fuel [] s else execL σ env fuel [.trap r n] s := rfl
    rw [e]
    split
    · left; exact ⟨s, rfl⟩
    · right; right; exact ⟨r, s.M, rfl⟩
  · rw [exec_block]
    unfold blockR
    cases ho : (execL σ env fuel b s).out with
    | ok s' => simp [ho]
    | br l' s' =>
      have := list_br σ env fuel b [l] s s' l' hub ho
      simp only [List.mem_singleton] at this
      simp [ho, this]
    | ret vs M =>
      exfalso
      have hf' := frame σ env fuel (.block l b) s hb (isItem_noLoop hi)
      rw [exec_block] at hf'
      unfold blockR at hf'
      rw [ho] at hf'
      exact hf'.noret vs M ho
    | trap r M => simp [ho]
    | err => simp [ho]
    | oof =>
      exfalso
      have hf' := frame σ env fuel (.block l b) s hb (isItem_noLoop hi)
      rw [exec_block] at hf'
      unfold blockR at hf'
      rw [ho] at hf'
      exact hf'.nooof ho

/-! ## Non-overlapping accesses (the memory rows of the table) -/

theorem w_beq : ∀ {a b : W}, (a == b) = true → a = b := by
  intro a b h; cases a <;> cases b <;> first | rfl | (revert h; decide)

theorem operand_beq : ∀ {a b : Operand}, (a == b) = true → a = b := by
  intro a b h
  cases a <;> cases b <;> simp only [BEq.beq, instBEqOperand.beq] at h
  · simp only [decide_eq_true_eq] at h; rw [h]
  · cases h
  · cases h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [w_beq h.1, h.2]

theorem rv_toNat_ofNat (v : Nat) : (RV.ofNat v).toNat = v % 2 ^ 128 := by
  simp only [RV.ofNat, RV.toNat, UInt64.toNat_ofNat', Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := Nat.div_div_eq_div_mul v (2^64) (2^64)
  omega

/-- The base of an address as `accAddr` uses it. -/
def baseVal (s : St) (o : Operand) : Nat :=
  match rdOp s o with
  | .v lo _ => lo.toNat
  | _ => 0

/-- The variable part of an address `splitAddr` describes. -/
def idxVal (s : St) : Option (LocalId × Nat) → Nat
  | none => 0
  | some (id, sc) => (s.L id).toNat * sc

theorem split_spec {env : Env} {a : Access} {ba : Operand} {na : Option (LocalId × Nat)}
    {ca : Nat} (hs : env.splitAddr a = some (ba, na, ca)) :
    ba = a.base ∧
    ((na = none ∧ (a.index = none ∧ ca = a.off ∨
        ∃ w v sc, a.index = some (.imm w v, sc) ∧ ca = v * sc + a.off)) ∨
      ∃ id sc, na = some (id, sc) ∧ a.index = some (.local id, sc) ∧ ca = a.off) := by
  unfold Env.splitAddr at hs
  by_cases hst : env.stableOp a.base = true
  · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
    rcases hi : a.index with _ | ⟨i, sc⟩
    · simp only [hi, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl⟩ := hs
      exact ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · cases i with
      | imm w v =>
        simp only [hi, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        exact ⟨rfl, Or.inl ⟨rfl, Or.inr ⟨w, v, sc, rfl, rfl⟩⟩⟩
      | «local» id =>
        simp only [hi] at hs
        split at hs
        · simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl, rfl⟩ := hs
          exact ⟨rfl, Or.inr ⟨id, sc, rfl, rfl, rfl⟩⟩
        · cases hs
  · simp [hst] at hs

theorem accLocals_of_split {env : Env} {a : Access} {ba : Operand} {na : Option (LocalId × Nat)}
    {ca : Nat} (hs : env.splitAddr a = some (ba, na, ca)) :
    accLocals a = (opLocals ba).toList ++ ((na.map fun p => [p.1]).getD []) := by
  obtain ⟨rfl, h⟩ := split_spec hs
  rcases h with ⟨rfl, ⟨hi, -⟩ | ⟨w, v, sc, hi, -⟩⟩ | ⟨id, sc, rfl, hi, -⟩ <;>
    simp [accLocals, hi, opLocals]

theorem accAddr_of_split {env : Env} {s : St} {a : Access} {ba : Operand}
    {na : Option (LocalId × Nat)} {ca x : Nat} (hs : env.splitAddr a = some (ba, na, ca))
    (hca : ca ≤ 2 ^ 64) (hx : accAddr s a = some x) :
    x = baseVal s ba + idxVal s na + ca := by
  obtain ⟨rfl, h⟩ := split_spec hs
  unfold accAddr at hx
  unfold baseVal
  cases hb : rdOp s a.base with
  | undef => simp [hb] at hx
  | vec _ => simp [hb] at hx
  | v lo hi =>
    simp only [hb] at hx ⊢
    rcases h with ⟨rfl, ⟨hi', rfl⟩ | ⟨w, v, sc, hi', rfl⟩⟩ | ⟨id, sc, rfl, hi', rfl⟩
    · simp only [hi', Option.some.injEq] at hx
      simp [idxVal, hx]
    · simp only [hi', rdOp, RV.ofNat, Option.some.injEq] at hx
      have hv : (RV.ofNat v).toNat * sc = v * sc := by
        rw [rv_toNat_ofNat]
        rcases Nat.eq_zero_or_pos sc with h0 | h0
        · simp [h0]
        · have : v < 2 ^ 128 := by
            have : v ≤ v * sc := Nat.le_mul_of_pos_right v h0
            omega
          rw [Nat.mod_eq_of_lt this]
      simp only [RV.ofNat] at hv
      simp only [idxVal]
      omega
    · simp only [hi', rdOp] at hx
      cases hl : s.L id with
      | undef => simp [hl] at hx
      | v l1 l2 =>
        simp only [hl, Option.some.injEq] at hx
        simp only [idxVal, hl]; omega
      | vec lanes =>
        simp only [hl, Option.some.injEq] at hx
        simp only [idxVal, hl]; omega

theorem distinct_rootOk {σ : Ctx} {r1 r2 : Root} {x n y m : Nat} (h : r1.distinct r2 = true)
    (h1 : rootOk σ r1 x n = true) (h2 : rootOk σ r2 y m = true) :
    σ.obj r1 x n = true ∧ σ.obj r2 y m = true := by
  cases r1 <;> cases r2 <;> simp_all [Root.distinct, rootOk]

/-- Two accesses that `mayOverlap` says do not overlap, at least one of them a write, touch no
common location: their roots' objects are disjoint, or one reads a data segment (which no
successful write touches), or they are at disjoint constant offsets from one address. -/
theorem acc_disjoint {σ : Ctx} (hσ : σ.Good) {env : Env} {a b : Access} {x n y m : Nat}
    (hov : env.mayOverlap a b = false) (hw : a.write = true ∨ b.write = true)
    (hra : rootOk σ a.root x n = true) (hrb : rootOk σ b.root y m = true)
    (hwa : a.write = true → heapBase ≤ x ∨ x + n ≤ σ.roLo ∨ σ.roHi ≤ x)
    (hwb : b.write = true → heapBase ≤ y ∨ y + m ≤ σ.roLo ∨ σ.roHi ≤ y)
    (hsa : ∀ k, a.size = some k → n = k) (hsb : ∀ k, b.size = some k → m = k)
    (haddr : accLocals a = accLocals b → ∃ s, accAddr s a = some x ∧ accAddr s b = some y) :
    ∀ ℓ, touches x n ℓ → touches y m ℓ → False := by
  have hrh := hσ.roHi
  unfold Env.mayOverlap at hov
  by_cases hd : a.root.distinct b.root = true
  · obtain ⟨e1, e2⟩ := distinct_rootOk hd hra hrb
    exact touches_flat_disj (hσ.distinct _ _ _ _ _ _ hd e1 e2)
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hov
    -- a read of a data segment against a write
    have data_case : ∀ {g : String} {p q k j : Nat} (wp wq : Bool),
        σ.obj (.data g) p k = true → (wp = true ∨ wq = true) →
        (wp = true → heapBase ≤ p ∨ p + k ≤ σ.roLo ∨ σ.roHi ≤ p) →
        (wq = true → heapBase ≤ q ∨ q + j ≤ σ.roLo ∨ σ.roHi ≤ q) →
        ∀ ℓ, touches p k ℓ → touches q j ℓ → False := by
      intro g p q k j wp wq ho hw' hwp hwq
      rcases hσ.data g p k ho with h0 | ⟨hlo, hhi⟩
      · exact touches_flat_disj (Or.inl h0)
      · by_cases hk : k = 0
        · exact touches_flat_disj (Or.inl hk)
        · rcases hw' with hw' | hw'
          · rcases hwp hw' with h | h | h <;> omega
          · rcases hwq hw' with h | h | h
            · exact touches_kind (by omega) h
            · exact touches_flat_disj (Or.inr (Or.inr (Or.inr (by omega))))
            · exact touches_flat_disj (Or.inr (Or.inr (Or.inl (by omega))))
    cases hra' : a.root with
    | data g =>
      rw [hra'] at hra
      exact data_case a.write b.write hra hw hwa hwb
    | _ =>
      cases hrb' : b.root with
      | data g =>
        rw [hrb'] at hrb
        intro ℓ h1 h2
        exact data_case b.write a.write hrb hw.symm hwb hwa ℓ h2 h1
      | _ =>
        all_goals
          simp only [hra', hrb', Bool.false_eq_true, ↓reduceIte] at hov
          cases hs1 : env.splitAddr a with
          | none => simp [hs1] at hov
          | some pa =>
            cases hs2 : env.splitAddr b with
            | none => simp [hs1, hs2] at hov
            | some pb =>
              cases hz1 : a.size with
              | none => simp [hs1, hs2, hz1] at hov
              | some sa =>
                cases hz2 : b.size with
                | none => simp [hs1, hs2, hz1, hz2] at hov
                | some sb =>
                  obtain ⟨ba, na, ca⟩ := pa
                  obtain ⟨bb, nb, cb⟩ := pb
                  simp only [hs1, hs2, hz1, hz2] at hov
                  split at hov
                  · rename_i hc
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                    obtain ⟨⟨⟨hbb, hnb⟩, hca⟩, hcb⟩ := hc
                    have hbb := operand_beq hbb
                    have hnb : na = nb := by simpa using hnb
                    simp only [Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at hov
                    have hn := hsa sa hz1
                    have hm := hsb sb hz2
                    subst hn hm
                    -- the same base and index: both addresses at one point plus a constant
                    subst hbb hnb
                    have hloc : accLocals a = accLocals b := by
                      rw [accLocals_of_split hs1, accLocals_of_split hs2]
                    obtain ⟨s0, hx0, hy0⟩ := haddr hloc
                    have e1 := accAddr_of_split hs1 (by omega) hx0
                    have e2 := accAddr_of_split hs2 (by omega) hy0
                    exact touches_flat_disj (Or.inr (Or.inr (by omega)))
                  · simp at hov

/-! ## Instructions that do not touch memory -/

/-- An outcome with its memory replaced. -/
def Out.withM (M' : Mem) : Out → Out
  | .ok s => .ok { s with M := M' }
  | .br l s => .br l { s with M := M' }
  | .trap r _ => .trap r M'
  | .ret vs _ => .ret vs M'
  | o => o

theorem sub_mem_nil {I J : Info} (h : Sub I J) (hJ : J.mem.toList = []) : I.mem.toList = [] := by
  rcases hI : I.mem.toList with _ | ⟨a, as⟩
  · rfl
  · have := h.mem a (by rw [hI]; exact List.mem_cons_self ..); rw [hJ] at this; cases this

theorem sub_call_false {I J : Info} (h : Sub I J) (hJ : J.call = false) : I.call = false := by
  cases hI : I.call
  · rfl
  · rw [h.call hI] at hJ; cases hJ

theorem sub_barrier_false {I J : Info} (h : Sub I J) (hJ : J.barrier = false) : I.barrier = false := by
  cases hI : I.barrier
  · rfl
  · rw [h.barrier hI] at hJ; cases hJ

theorem setMany_withM (s : St) (M' : Mem) (ds : List LocalId) (vs : List RV) :
    ({ s with M := M' }).setMany ds vs = { s.setMany ds vs with M := M' } := by
  induction ds generalizing s vs with
  | nil => rfl
  | cons d ds ih => simp only [St.setMany]; exact ih (s.set d (vs.headD .undef)) vs.tail

mutual
/-- An instruction that accesses no memory and calls nothing runs the same on any memory. -/
theorem mem_indep (σ : Ctx) (env : Env) (fuel : Nat) : ∀ (i : Inst) (s : St) (M' : Mem),
    (info env i).mem.toList = [] → (info env i).call = false → (info env i).barrier = false →
    noLoop i = true →
    (exec σ env fuel i { s with M := M' }).out = (exec σ env fuel i s).out.withM M' ∧
    (exec σ env fuel i { s with M := M' }).log = (exec σ env fuel i s).log
  | .block l b, s, M', hm, hc, hb, hl => by
    have h := mem_indepL σ env fuel b (info env (.block l b)) s M'
      (fun j hj => sub_infoList_mem env {} b j hj) hm hc
      (fun j hj => sub_barrier_false (sub_infoList_mem env {} b j hj) hb) (by simpa [noLoop] using hl)
    rw [exec_block, exec_block]
    revert h
    generalize execL σ env fuel b { s with M := M' } = R1
    generalize execL σ env fuel b s = R2
    intro h
    rcases R1 with ⟨o1, l1⟩; rcases R2 with ⟨o2, l2⟩
    simp only at h; obtain ⟨rfl, rfl⟩ := h
    unfold blockR
    cases o2 with
    | br l' s' => by_cases h : l' = l <;> simp [h, Out.withM]
    | _ => simp [Out.withM]
  | .ite c t e, s, M', hm, hc, hb, hl => by
    simp only [noLoop, Bool.and_eq_true] at hl
    change (if (rdOp s c).isTrue then execL σ env fuel t _ else execL σ env fuel e _).out = (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s).out.withM M' ∧
      (if (rdOp s c).isTrue then execL σ env fuel t _ else execL σ env fuel e _).log = (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s).log
    split
    · exact mem_indepL σ env fuel t (info env (.ite c t e)) s M'
        (fun j hj => (sub_infoList_mem env {} t j hj).trans (sub_ite_t ..)) hm hc
        (fun j hj => sub_barrier_false ((sub_infoList_mem env {} t j hj).trans (sub_ite_t ..)) hb) hl.1
    · exact mem_indepL σ env fuel e (info env (.ite c t e)) s M'
        (fun j hj => (sub_infoList_mem env {} e j hj).trans (sub_ite_e ..)) hm hc
        (fun j hj => sub_barrier_false ((sub_infoList_mem env {} e j hj).trans (sub_ite_e ..)) hb) hl.2
  | .loop .., _, _, _, _, _, hl => by simp [noLoop] at hl
  | .switch .., _, _, _, _, _, hl => by simp [noLoop] at hl
  | .bin .., _, _, _, _, _, _ | .not .., _, _, _, _, _, _ | .zext .., _, _, _, _, _, _
  | .trunc .., _, _, _, _, _, _ | .sext .., _, _, _, _, _, _ | .select .., _, _, _, _, _, _
  | .mov .., _, _, _, _, _, _ | .dataAddr .., _, _, _, _, _, _
  | .br .., _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | .prim ds p as, s, M', _, _, _, _ => by
    simp only [exec, step, okR, Out.withM]
    have : primVals σ p ds as { s with M := M' } = primVals σ p ds as s := rfl
    rw [this, setMany_withM]
    exact ⟨by trivial, by trivial⟩
  | .trap .., _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | .addr d a, s, M', _, _, _, _ => by
    simp only [exec, step]
    have : accAddr { s with M := M' } (env.access false a none) = accAddr s (env.access false a none) := rfl
    rw [this]
    split <;> exact ⟨rfl, rfl⟩
  | .brIf c l, s, M', _, _, _, _ => by
    simp only [exec, step]
    have : rdOp { s with M := M' } c = rdOp s c := by cases c <;> rfl
    rw [this]
    split <;> exact ⟨rfl, rfl⟩
  | .load .., _, _, hm, _, _, _ | .vload .., _, _, hm, _, _, _ | .store .., _, _, hm, _, _, _
  | .vstore .., _, _, hm, _, _, _ | .memcpy .., _, _, hm, _, _, _ | .memset .., _, _, hm, _, _, _
  | .copyBytes .., _, _, hm, _, _, _ | .fillBytes .., _, _, hm, _, _, _ => by simp [info] at hm
  | .call .., _, _, _, hc, _, _ => by simp [info] at hc
  | .alloca .., _, _, _, _, hb, _ | .assume .., _, _, _, _, hb, _ | .par .., _, _, _, _, hb, _
  | .ret .., _, _, _, _, hb, _ | .halloc .., _, _, _, _, hb, _ | .hfree .., _, _, _, _, hb, _
  | .hrealloc .., _, _, _, _, hb, _ | .arenaEnter .., _, _, _, _, hb, _ | .arenaExit .., _, _, _, _, hb, _ => by simp [info] at hb

theorem mem_indepL (σ : Ctx) (env : Env) (fuel : Nat) : ∀ (b : List Inst) (I : Info) (s : St)
    (M' : Mem), (∀ j ∈ b, Sub (info env j) I) → I.mem.toList = [] → I.call = false →
    (∀ j ∈ b, (info env j).barrier = false) → noLoopL b = true →
    (execL σ env fuel b { s with M := M' }).out = (execL σ env fuel b s).out.withM M' ∧
    (execL σ env fuel b { s with M := M' }).log = (execL σ env fuel b s).log
  | [], I, s, M', _, _, _, _, _ => ⟨rfl, rfl⟩
  | j :: js, I, s, M', hI, hm, hc, hb, hl => by
    simp only [noLoopL, Bool.and_eq_true] at hl
    have hj0 : j ∈ j :: js := List.mem_cons_self ..
    have h1 := mem_indep σ env fuel j s M' (sub_mem_nil (hI j hj0) hm) (sub_call_false (hI j hj0) hc)
      (hb j hj0) hl.1
    rw [execL_cons, execL_cons]
    revert h1
    generalize exec σ env fuel j { s with M := M' } = R1
    generalize exec σ env fuel j s = R2
    intro h1
    rcases R1 with ⟨o1, l1⟩; rcases R2 with ⟨o2, l2⟩
    simp only at h1; obtain ⟨rfl, rfl⟩ := h1
    cases o2 with
    | ok s1 =>
      simp only [seqR, Out.withM]
      have h2 := mem_indepL σ env fuel js I s1 M' (fun k hk => hI k (List.mem_cons_of_mem _ hk)) hm hc
        (fun k hk => hb k (List.mem_cons_of_mem _ hk)) hl.2
      exact ⟨h2.1, by rw [h2.2]⟩
    | _ => exact ⟨rfl, rfl⟩
end

/-! ## Only an instruction that may trap traps -/

mutual
theorem exec_trap (σ : Ctx) (env : Env) (fuel : Nat) : ∀ (i : Inst) (s : St) (r : TrapReason)
    (M : Mem), (info env i).barrier = false → noLoop i = true →
    (exec σ env fuel i s).out = .trap r M → (info env i).trapper = true
  | .block l b, s, r, M, hb, hl, h => by
    rw [exec_block] at h
    have h' : (execL σ env fuel b s).out = .trap r M := by
      unfold blockR at h; split at h
      · split at h <;> first | cases h | exact h
      · exact h
    exact execL_trap σ env fuel b (info env (.block l b)) s r M
      (fun j hj => sub_infoList_mem env {} b j hj)
      (fun j hj => sub_barrier_false (sub_infoList_mem env {} b j hj) hb) (by simpa [noLoop] using hl) h'
  | .ite c t e, s, r, M, hb, hl, h => by
    simp only [noLoop, Bool.and_eq_true] at hl
    change (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s).out = _ at h
    split at h
    · exact execL_trap σ env fuel t _ s r M (fun j hj => (sub_infoList_mem env {} t j hj).trans (sub_ite_t ..))
        (fun j hj => sub_barrier_false ((sub_infoList_mem env {} t j hj).trans (sub_ite_t ..)) hb) hl.1 h
    · exact execL_trap σ env fuel e _ s r M (fun j hj => (sub_infoList_mem env {} e j hj).trans (sub_ite_e ..))
        (fun j hj => sub_barrier_false ((sub_infoList_mem env {} e j hj).trans (sub_ite_e ..)) hb) hl.2 h
  | .loop .., _, _, _, _, hl, _ => by simp [noLoop] at hl
  | .switch .., _, _, _, _, hl, _ => by simp [noLoop] at hl
  | .bin .., _, _, _, _, _, h | .not .., _, _, _, _, _, h | .zext .., _, _, _, _, _, h
  | .trunc .., _, _, _, _, _, h | .sext .., _, _, _, _, _, h | .select .., _, _, _, _, _, h
  | .mov .., _, _, _, _, _, h | .alloca .., _, _, _, _, _, h | .dataAddr .., _, _, _, _, _, h
  | .addr .., _, _, _, _, _, h | .load .., _, _, _, _, _, h | .store .., _, _, _, _, _, h
  | .memcpy .., _, _, _, _, _, h | .memset .., _, _, _, _, _, h | .prim .., _, _, _, _, _, h
  | .vload .., _, _, _, _, _, h | .vstore .., _, _, _, _, _, h | .assume .., _, _, _, _, _, h
  | .par .., _, _, _, _, _, h | .copyBytes .., _, _, _, _, _, h | .fillBytes .., _, _, _, _, _, h
  | .call .., _, _, _, _, _, h | .trap .., _, _, _, _, _, h | .br .., _, _, _, _, _, h
  | .brIf .., _, _, _, _, _, h | .ret .., _, _, _, _, _, h | .halloc .., _, _, _, _, _, h
  | .hfree .., _, _, _, _, _, h | .hrealloc .., _, _, _, _, _, h | .arenaEnter .., _, _, _, _, _, h | .arenaExit .., _, _, _, _, _, h => step_trap (σ := σ) h

theorem execL_trap (σ : Ctx) (env : Env) (fuel : Nat) : ∀ (b : List Inst) (I : Info) (s : St)
    (r : TrapReason) (M : Mem), (∀ j ∈ b, Sub (info env j) I) →
    (∀ j ∈ b, (info env j).barrier = false) → noLoopL b = true →
    (execL σ env fuel b s).out = .trap r M → I.trapper = true
  | [], _, _, _, _, _, _, _, h => by simp [execL, okR] at h
  | j :: js, I, s, r, M, hI, hb, hl, h => by
    simp only [noLoopL, Bool.and_eq_true] at hl
    rw [execL_cons] at h
    rcases seqR_out h with ⟨s1, -, h2⟩ | ⟨h1, -⟩
    · exact execL_trap σ env fuel js I s1 r M (fun k hk => hI k (List.mem_cons_of_mem _ hk))
        (fun k hk => hb k (List.mem_cons_of_mem _ hk)) hl.2 h2
    · exact (hI j (List.mem_cons_self ..)).trapper
        (exec_trap σ env fuel j s r M (hb j (List.mem_cons_self ..)) hl.1 h1)
end

end Clever.Flow.Sched.Sem
