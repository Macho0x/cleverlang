import Clever.Flow.SchedSem

/-!
# Clever.Flow.SchedProofs.Info — facts about `Inst.eqb` and `info`

* `eqb_sound`, `eqbList_sound`: the validator's instruction comparison decides equality.
* What `infoList` (a container's `Info`) contains: the union of its parts.
-/

namespace Clever.Flow.Sched

open Clever.Flow

mutual
theorem eqb_sound : ∀ (a b : Inst), Inst.eqb a b = true → a = b
  | .block l bs, b, h => by
    cases b <;> simp only [Inst.eqb, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    rw [h.1, eqbList_sound _ _ h.2]
  | .loop l bs, b, h => by
    cases b <;> simp only [Inst.eqb, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    rw [h.1, eqbList_sound _ _ h.2]
  | .ite c t e, b, h => by
    cases b <;> simp only [Inst.eqb, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    rw [h.1.1, eqbList_sound _ _ h.1.2, eqbList_sound _ _ h.2]
  | .switch c w as d, b, h => by
    cases b <;> simp only [Inst.eqb, Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, hd⟩ := h
    rw [eqbArms_sound _ _ ha, eqbList_sound _ _ hd]
  | .bin .., b, h | .not .., b, h | .zext .., b, h | .trunc .., b, h | .sext .., b, h
  | .select .., b, h | .mov .., b, h | .alloca .., b, h | .dataAddr .., b, h | .addr .., b, h
  | .load .., b, h | .store .., b, h | .memcpy .., b, h | .memset .., b, h | .prim .., b, h
  | .vload .., b, h | .vstore .., b, h | .assume .., b, h | .par .., b, h
  | .copyBytes .., b, h | .fillBytes .., b, h | .call .., b, h | .trap .., b, h | .br .., b, h
  | .brIf .., b, h | .ret .., b, h | .halloc .., b, h | .hfree .., b, h | .hrealloc .., b, h | .arenaEnter .., b, h | .arenaExit .., b, h => by
    cases b <;> simp only [Inst.eqb, decide_eq_true_eq, reduceCtorEq] at h <;>
      (try obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h) <;> (try obtain ⟨rfl, rfl, rfl, rfl⟩ := h) <;>
      (try obtain ⟨rfl, rfl, rfl⟩ := h) <;> (try obtain ⟨rfl, rfl⟩ := h) <;>
      (try subst h) <;> rfl

theorem eqbList_sound : ∀ (a b : List Inst), Inst.eqbList a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Inst.eqbList] at h
  | _ :: _, [], h => by simp [Inst.eqbList] at h
  | a :: as, b :: bs, h => by
    simp only [Inst.eqbList, Bool.and_eq_true] at h
    rw [eqb_sound _ _ h.1, eqbList_sound _ _ h.2]

theorem eqbArms_sound : ∀ (a b : List (List Nat × List Inst)), Inst.eqbArms a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Inst.eqbArms] at h
  | _ :: _, [], h => by simp [Inst.eqbArms] at h
  | (ks, a) :: as, (ks', b) :: bs, h => by
    simp only [Inst.eqbArms, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    rw [eqbList_sound _ _ h1, eqbArms_sound _ _ h2]
end

/-! ## `info` of containers -/

/-- `I` is part of `J`: what `I` reads, writes and accesses, `J` does too, and so for its
flags. -/
structure Sub (I J : Info) : Prop where
  reads : ∀ x ∈ I.reads.toList, x ∈ J.reads.toList
  writes : ∀ x ∈ I.writes.toList, x ∈ J.writes.toList
  mem : ∀ a ∈ I.mem.toList, a ∈ J.mem.toList
  call : I.call = true → J.call = true
  barrier : I.barrier = true → J.barrier = true
  trapper : I.trapper = true → J.trapper = true
  ordered : I.ordered = true → J.ordered = true

theorem Sub.refl (I : Info) : Sub I I := ⟨fun _ h => h, fun _ h => h, fun _ h => h, id, id, id, id⟩

theorem Sub.trans {I J K : Info} (h1 : Sub I J) (h2 : Sub J K) : Sub I K :=
  ⟨fun x h => h2.reads x (h1.reads x h), fun x h => h2.writes x (h1.writes x h),
   fun a h => h2.mem a (h1.mem a h), fun h => h2.call (h1.call h),
   fun h => h2.barrier (h1.barrier h), fun h => h2.trapper (h1.trapper h),
   fun h => h2.ordered (h1.ordered h)⟩

theorem Sub.empty (J : Info) : Sub {} J :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem sub_union_left (a b : Info) : Sub a (a.union b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [Info.union]

theorem sub_union_right (a b : Info) : Sub b (a.union b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [Info.union]

theorem sub_union {a b c : Info} (ha : Sub a c) (hb : Sub b c) : Sub (a.union b) c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [Info.union, Array.toList_append, List.mem_append] at hx
    rcases hx with hx | hx; exact ha.reads x hx; exact hb.reads x hx
  · intro x hx; simp only [Info.union, Array.toList_append, List.mem_append] at hx
    rcases hx with hx | hx; exact ha.writes x hx; exact hb.writes x hx
  · intro x hx; simp only [Info.union, Array.toList_append, List.mem_append] at hx
    rcases hx with hx | hx; exact ha.mem x hx; exact hb.mem x hx
  · intro h; simp only [Info.union, Bool.or_eq_true] at h; rcases h with h | h; exact ha.call h; exact hb.call h
  · intro h; simp only [Info.union, Bool.or_eq_true] at h; rcases h with h | h; exact ha.barrier h; exact hb.barrier h
  · intro h; simp only [Info.union, Bool.or_eq_true] at h; rcases h with h | h; exact ha.trapper h; exact hb.trapper h
  · intro h; simp only [Info.union, Bool.or_eq_true] at h; rcases h with h | h; exact ha.ordered h; exact hb.ordered h

theorem sub_infoList_acc (env : Env) (acc : Info) (l : List Inst) : Sub acc (infoList env acc l) := by
  induction l generalizing acc with
  | nil => exact Sub.refl _
  | cons j js ih => exact (sub_union_left acc _).trans (ih _)

theorem sub_infoList_mem (env : Env) (acc : Info) (l : List Inst) (j : Inst) (hj : j ∈ l) :
    Sub (info env j) (infoList env acc l) := by
  induction l generalizing acc with
  | nil => cases hj
  | cons k ks ih =>
    rcases List.mem_cons.1 hj with rfl | hj
    · exact (sub_union_right acc _).trans (sub_infoList_acc env _ ks)
    · exact ih _ hj

/-- A list's `Info` is the union of its instructions'. -/
theorem infoList_sub (env : Env) (acc J : Info) (l : List Inst) (hacc : Sub acc J)
    (hl : ∀ j ∈ l, Sub (info env j) J) : Sub (infoList env acc l) J := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons j js ih =>
    exact ih _ (sub_union hacc (hl j (List.mem_cons_self ..)))
      (fun k hk => hl k (List.mem_cons_of_mem _ hk))

theorem sub_ite_t (env : Env) (c : Operand) (t e : List Inst) :
    Sub (infoList env {} t) (info env (.ite c t e)) := by
  have h := (sub_infoList_acc env (infoList env {} t) e)
  refine ⟨?_, h.writes, h.mem, h.call, h.barrier, h.trapper, h.ordered⟩
  intro x hx; simp only [info, Array.toList_append, List.mem_append]; exact Or.inr (h.reads x hx)

theorem sub_ite_e (env : Env) (c : Operand) (t e : List Inst) :
    Sub (infoList env {} e) (info env (.ite c t e)) := by
  have h : Sub (infoList env {} e) (infoList env (infoList env {} t) e) :=
    infoList_sub env {} _ e (Sub.empty _) (fun j hj => sub_infoList_mem env _ e j hj)
  refine ⟨?_, h.writes, h.mem, h.call, h.barrier, h.trapper, h.ordered⟩
  intro x hx; simp only [info, Array.toList_append, List.mem_append]; exact Or.inr (h.reads x hx)

theorem ite_reads_cond (env : Env) (c : Operand) (t e : List Inst) :
    ∀ x ∈ (opLocals c).toList, x ∈ (info env (.ite c t e)).reads.toList := by
  intro x hx; simp only [info, Array.toList_append, List.mem_append]; exact Or.inl hx

/-! ## Loop-free instructions -/

mutual
/-- No `loop` inside (items and the instructions inside units). -/
def noLoop : Inst → Bool
  | .loop .. => false
  | .block _ b => noLoopL b
  | .ite _ t e => noLoopL t && noLoopL e
  -- never in a unit (`instOk`); not looked into
  | .switch .. => false
  | _ => true


def noLoopL : List Inst → Bool
  | [] => true
  | i :: is => noLoop i && noLoopL is
end

theorem noLoopL_mem {l : List Inst} (h : noLoopL l = true) : ∀ j ∈ l, noLoop j = true := by
  induction l with
  | nil => intro j hj; cases hj
  | cons i is ih =>
    simp only [noLoopL, Bool.and_eq_true] at h
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact h.1
    · exact ih h.2 j hj

end Clever.Flow.Sched
