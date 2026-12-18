import Clever.Flow.Legalize
import Clever.Flow.LegalizeProofs
import Clever.Flow.CallSem

/-!
# Clever.Flow.LegalizeSoundCore — the instruction-level simulation of the limb legalization

The core of `Clever/Flow/LegalizeSound.lean` (which states the main theorems):

* the rewriting monad `LM` run step by step (`bind_ok`, `Ext`, `Grows`: every rewrite only
  appends code and allocates locals);
* `Sim`: straight-line emitted code over fresh locals computes given values, whatever the
  callee oracle; the limb operations and the `LegalizeLimb` pair algorithms as `Sim`s;
* the representation relation `Rel` between an original state and a rewritten one (`RepsOK`:
  how `legFunc` represents every local), operand reads (`rd_spec`) and destination writes;
* `execP`: `CallSem.exec` restricted to runs that respect the rewrite's preconditions
  (`preB`), and `sim_all`: the rewrite of any typed instruction list simulates it, given a
  `StepOK` lemma for each simple instruction (all proved here, `stepOK_*`) and the pair
  operations a configuration needs (`PairBinOK`; the rotates, `mulhiU` and division are
  discharged in `LegalizeSound{Rot,Mulhi,Div}.lean`).
-/

namespace Clever.Flow.LegalizeSound

open Clever.Flow Clever.Flow.Legalize Clever.Flow.CallSem
open Clever.Flow.FlowSem (State Out opnd Res truncNat argsOk tyMap TyVal OpTy InstTy)
open Clever.Flow.Interp (binNat)
open Clever.Flow.Legalize.Proofs (Narrow)

variable {α β γ : Type}

/-! ## The rewriting monad -/

theorem run_bind (k : LM α) (f : α → LM β) (c : Cfg) (s : LSt) :
    (k >>= f) c s = (match k c s with
      | .ok (a, s1) => f a c s1
      | .error e => .error e) := by
  show (do let (a, s1) ← k c s; f a c s1 : Except String (β × LSt)) = _
  cases k c s <;> rfl

theorem bind_ok {k : LM α} {f : α → LM β} {c : Cfg} {s s2 : LSt} {b : β} :
    (k >>= f) c s = .ok (b, s2) ↔ ∃ a s1, k c s = .ok (a, s1) ∧ f a c s1 = .ok (b, s2) := by
  rw [run_bind]
  constructor
  · intro h
    cases hk : k c s with
    | error e => rw [hk] at h; cases h
    | ok p => rw [hk] at h; exact ⟨p.1, p.2, rfl, h⟩
  · rintro ⟨a, s1, hk, hf⟩
    rw [hk]; exact hf

theorem pure_ok {a b : α} {c : Cfg} {s s' : LSt} :
    (pure a : LM α) c s = .ok (b, s') ↔ b = a ∧ s' = s := by
  show (Except.ok (a, s) : Except String (α × LSt)) = _ ↔ _
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem read_ok {c c' : Cfg} {s s' : LSt} :
    (read : LM Cfg) c s = .ok (c', s') ↔ c' = c ∧ s' = s := by
  show (Except.ok (c, s) : Except String (Cfg × LSt)) = _ ↔ _
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem get_ok {c : Cfg} {s s1 s' : LSt} :
    (get : LM LSt) c s = .ok (s1, s') ↔ s1 = s ∧ s' = s := by
  show (Except.ok (s, s) : Except String (LSt × LSt)) = _ ↔ _
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem set_ok {c : Cfg} {s s1 s' : LSt} {u : PUnit} :
    (set s1 : LM PUnit) c s = .ok (u, s') ↔ s' = s1 := by
  show (Except.ok (PUnit.unit, s1) : Except String (PUnit × LSt)) = _ ↔ _
  constructor
  · intro h; cases h; rfl
  · rintro rfl; rfl

theorem modify_ok {c : Cfg} {s s' : LSt} {f : LSt → LSt} {u : PUnit} :
    (modify f : LM PUnit) c s = .ok (u, s') ↔ s' = f s := by
  show (Except.ok (PUnit.unit, f s) : Except String (PUnit × LSt)) = _ ↔ _
  constructor
  · intro h; cases h; rfl
  · rintro rfl; rfl

theorem throw_ok {e : String} {c : Cfg} {s s' : LSt} {a : α} :
    ¬ (throw e : LM α) c s = .ok (a, s') := by
  show ¬ (Except.error e : Except String (α × LSt)) = _
  intro h; cases h

theorem lfail_ok {msg : String} {c : Cfg} {s s' : LSt} {a : α} :
    ¬ (lfail msg : LM α) c s = .ok (a, s') := by
  unfold lfail
  rw [bind_ok]
  rintro ⟨c', s1, _, h⟩
  exact throw_ok h

/-! ## Derived equality tests -/

theorem W.eq_of_beq' {a b : W} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem W.beq_self' (a : W) : (a == a) = true := by cases a <;> rfl

instance : ReflBEq W where
  rfl := W.beq_self' _

instance : LawfulBEq W where
  eq_of_beq := W.eq_of_beq'

theorem Operand.eq_of_beq' {a b : Operand} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> simp_all [BEq.beq, Clever.Flow.instBEqOperand.beq]
  exact W.eq_of_beq' h.1

theorem Operand.beq_self' (a : Operand) : (a == a) = true := by
  cases a <;> simp [BEq.beq, Clever.Flow.instBEqOperand.beq]
  exact W.beq_self' _

instance : ReflBEq Operand where
  rfl := Operand.beq_self' _

instance : LawfulBEq Operand where
  eq_of_beq := Operand.eq_of_beq'

/-! ## States -/

theorem get_set (σ : State) (x y v : Nat) :
    (σ.set x v).env[y]? = if x = y then some v else σ.env[y]? := by
  simp [State.set, Std.TreeMap.getElem?_insert]

theorem get_set_self (σ : State) (x v : Nat) : (σ.set x v).env[x]? = some v := by
  simp [get_set]

theorem get_set_ne (σ : State) {x y : Nat} (v : Nat) (h : x ≠ y) :
    (σ.set x v).env[y]? = σ.env[y]? := by
  simp [get_set, h]

/-- `σ1` agrees with `σ` on every local outside `[lo, hi)`. -/
def Agree (lo hi : Nat) (σ σ1 : State) : Prop :=
  ∀ x, x < lo ∨ hi ≤ x → σ1.env[x]? = σ.env[x]?

theorem Agree.refl (lo hi : Nat) (σ : State) : Agree lo hi σ σ := fun _ _ => rfl

theorem Agree.trans {a b c d : Nat} {σ σ1 σ2 : State} (h1 : Agree a b σ σ1) (h2 : Agree c d σ1 σ2)
    (hac : a ≤ c) (hbd : b ≤ d) : Agree a d σ σ2 := by
  intro x hx
  rw [h2 x (by omega), h1 x (by omega)]

theorem Agree.set {lo hi : Nat} {σ : State} {x : Nat} (v : Nat) (h1 : lo ≤ x) (h2 : x < hi) :
    Agree lo hi σ (σ.set x v) := by
  intro y hy
  exact get_set_ne σ v (by omega)

theorem Agree.widen {lo hi lo' hi' : Nat} {σ σ1 : State} (h : Agree lo hi σ σ1)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : Agree lo' hi' σ σ1 := by
  intro x hx; exact h x (by omega)

/-! ## Values of operands -/

/-- Operands with the values they hold. -/
abbrev Ins := List (Operand × Nat)

def Holds (σ : State) (ins : Ins) : Prop := ∀ p ∈ ins, opnd σ p.1 = some p.2

/-- An operand is an immediate or a local below `n`. -/
def OpBelow (n : Nat) : Operand → Prop
  | .local i => i < n
  | .imm _ _ => True

def BelowAll (n : Nat) (ins : Ins) : Prop := ∀ p ∈ ins, OpBelow n p.1

theorem OpBelow.mono {n m : Nat} {o : Operand} (h : OpBelow n o) (hm : n ≤ m) : OpBelow m o := by
  cases o with
  | imm w k => trivial
  | «local» i => exact Nat.lt_of_lt_of_le h hm

theorem BelowAll.mono {n m : Nat} {ins : Ins} (h : BelowAll n ins) (hm : n ≤ m) :
    BelowAll m ins := fun p hp => (h p hp).mono hm

theorem opnd_agree {lo hi : Nat} {σ σ1 : State} {o : Operand} (h : Agree lo hi σ σ1)
    (hb : OpBelow lo o) : opnd σ1 o = opnd σ o := by
  cases o with
  | imm w n => rfl
  | «local» i => exact h i (Or.inl hb)

theorem Holds.agree {lo hi : Nat} {σ σ1 : State} {ins : Ins} (h : Holds σ ins)
    (ha : Agree lo hi σ σ1) (hb : BelowAll lo ins) : Holds σ1 ins := by
  intro p hp
  rw [opnd_agree ha (hb p hp)]; exact h p hp

theorem Holds.cons {σ : State} {ins : Ins} {o : Operand} {v : Nat} (h : Holds σ ins)
    (ho : opnd σ o = some v) : Holds σ ((o, v) :: ins) := by
  intro p hp
  cases hp with
  | head => exact ho
  | tail _ hp => exact h p hp

/-- A value `v` an operand holds whenever `ins` does: an immediate of that value, or a listed
operand. -/
def Gets (ins : Ins) (o : Operand) (v : Nat) : Prop :=
  (o, v) ∈ ins ∨ ∃ w, o = .imm w v

theorem Gets.opnd {σ : State} {ins : Ins} {o : Operand} {v : Nat} (h : Gets ins o v)
    (hs : Holds σ ins) : opnd σ o = some v := by
  rcases h with h | ⟨w, rfl⟩
  · exact hs _ h
  · rfl

theorem Gets.below {n : Nat} {ins : Ins} {o : Operand} {v : Nat} (h : Gets ins o v)
    (hb : BelowAll n ins) : OpBelow n o := by
  rcases h with h | ⟨w, rfl⟩
  · exact hb _ h
  · trivial

/-! ## Emitted code -/

/-- `s'` is `s` after appending `cs` to the code and allocating locals. -/
structure Ext (s s' : LSt) (cs : List Inst) : Prop where
  reps : s'.reps = s.reps
  le : s.next ≤ s'.next
  code : s'.code.toList = s.code.toList ++ cs
  locals : ∃ l, s'.locals.toList = s.locals.toList ++ l
  needDiv : s.needDiv = true → s'.needDiv = true

theorem Ext.refl (s : LSt) : Ext s s [] :=
  ⟨rfl, Nat.le_refl _, by simp, ⟨[], by simp⟩, id⟩

theorem Ext.trans {s s1 s2 : LSt} {cs1 cs2 : List Inst} (h1 : Ext s s1 cs1) (h2 : Ext s1 s2 cs2) :
    Ext s s2 (cs1 ++ cs2) where
  reps := h2.reps.trans h1.reps
  le := Nat.le_trans h1.le h2.le
  code := by rw [h2.code, h1.code, List.append_assoc]
  locals := by
    obtain ⟨l1, e1⟩ := h1.locals
    obtain ⟨l2, e2⟩ := h2.locals
    exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩
  needDiv := fun h => h2.needDiv (h1.needDiv h)

/-- An operand that is an immediate or a local at least `n` (allocated at or after `n`). -/
def OpAbove (n : Nat) : Operand → Prop
  | .local i => n ≤ i
  | .imm _ _ => True

/-- Every operand of `ins` is old (below `b`) or fresh (at least `n`). With `b ≤ n`, none
is in `[b, n)`. -/
def Split (b n : Nat) (ins : Ins) : Prop := ∀ p ∈ ins, OpBelow b p.1 ∨ OpAbove n p.1

/-- `k` emits straight-line code over fresh locals. Run from any state `s` (allocated past
`n`) in which the operands of the facts `old` and `new` are allocated, `k` succeeds only
by appending code `cs` that runs, whatever the callee oracle, from every machine state
where the facts hold to one where the facts `post a` hold, writing only locals `k`
allocated; the facts `old` keep holding (they are below `s.next`). The operands of
`post a` are old (below `b`) or fresh (at least `n`), as those of `new` are. -/
def Sim (c : Cfg) (b n : Nat) (old new : Ins) (k : LM α) (post : α → Ins) : Prop :=
  ∀ s a s', n ≤ s.next → BelowAll s.next old → BelowAll s.next new → Split b n new →
    k c s = .ok (a, s') →
    ∃ cs, Ext s s' cs ∧ BelowAll s'.next (post a) ∧ Split b n (post a) ∧
      ∀ call σ, Holds σ old → Holds σ new → ∃ σ1, Reach call cs σ (.next σ1) ∧
        Agree s.next s'.next σ σ1 ∧ Holds σ1 (post a)

theorem Sim.bind {c : Cfg} {b n : Nat} {old new : Ins} {k : LM α} {f : α → LM β}
    {post1 : α → Ins} {post : β → Ins} (h1 : Sim c b n old new k post1)
    (h2 : ∀ a, Sim c b n old (post1 a) (f a) post) : Sim c b n old new (k >>= f) post := by
  intro s r s2 hn ho hb hs hrun
  obtain ⟨a, s1, hk, hf⟩ := bind_ok.1 hrun
  obtain ⟨cs1, e1, b1, sp1, x1⟩ := h1 s a s1 hn ho hb hs hk
  obtain ⟨cs2, e2, b2, sp2, x2⟩ :=
    h2 a s1 r s2 (Nat.le_trans hn e1.le) (ho.mono e1.le) b1 sp1 hf
  refine ⟨cs1 ++ cs2, e1.trans e2, b2, sp2, fun call σ hso hsn => ?_⟩
  obtain ⟨σ1, r1, a1, h1'⟩ := x1 call σ hso hsn
  obtain ⟨σ2, r2, a2, h2'⟩ := x2 call σ1 (hso.agree a1 ho) h1'
  exact ⟨σ2, reach_seq r1 r2, a1.trans a2 e1.le e2.le, h2'⟩

theorem Sim.pure {c : Cfg} {b n : Nat} {old new : Ins} {a : α} {post : α → Ins}
    (h : ∀ p ∈ post a, p ∈ new ∨ ∃ w, p.1 = .imm w p.2) : Sim c b n old new (Pure.pure a) post := by
  intro s r s' hn ho hb hs hrun
  obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun
  refine ⟨[], Ext.refl _, fun p hp => ?_, fun p hp => ?_, fun call σ hso hsn =>
    ⟨σ, reach_nil, Agree.refl _ _ σ, fun p hp => ?_⟩⟩
  · rcases h p hp with h | ⟨w, hw⟩
    · exact hb p h
    · rw [hw]; trivial
  · rcases h p hp with h | ⟨w, hw⟩
    · exact hs p h
    · rw [hw]; exact Or.inl trivial
  · rcases h p hp with h | ⟨w, hw⟩
    · exact hsn p h
    · rw [hw]; rfl

/-- Weaken the postcondition (fewer operands, consequences of the facts). -/
theorem Sim.weaken {c : Cfg} {b n : Nat} {old new : Ins} {k : LM α} {post1 post2 : α → Ins}
    (h : Sim c b n old new k post1)
    (hb : ∀ a, ∀ p ∈ post2 a, (∃ q ∈ post1 a, q.1 = p.1) ∨ ∃ w, p.1 = .imm w p.2)
    (hv : ∀ a σ, Holds σ old → Holds σ (post1 a) → Holds σ (post2 a)) :
    Sim c b n old new k post2 := by
  intro s a s' hn ho hbs hs hrun
  obtain ⟨cs, e, b1, sp1, x⟩ := h s a s' hn ho hbs hs hrun
  refine ⟨cs, e, fun p hp => ?_, fun p hp => ?_, fun call σ hso hsn => ?_⟩
  · rcases hb a p hp with ⟨q, hq, hq'⟩ | ⟨w, hw⟩
    · rw [← hq']; exact b1 q hq
    · rw [hw]; trivial
  · rcases hb a p hp with ⟨q, hq, hq'⟩ | ⟨w, hw⟩
    · rw [← hq']; exact sp1 q hq
    · rw [hw]; exact Or.inl trivial
  · obtain ⟨σ1, r, ag, h1⟩ := x call σ hso hsn
    exact ⟨σ1, r, ag, hv a σ1 (hso.agree ag (ho.mono (Nat.le_refl _))) h1⟩

/-! ## One instruction into a fresh local -/

/-- A temp of type `ty`. -/
def tmpL (d : Nat) (ty : VTy) : Local := { id := d, name := "lg", ty }

/-- `s` after allocating `l` (the next id) and appending `i`. -/
def push1 (s : LSt) (l : Local) (i : Inst) : LSt :=
  { s with next := s.next + 1, locals := s.locals.push l, code := s.code.push i }

theorem Ext.push1 (s : LSt) (l : Local) (i : Inst) : Ext s (push1 s l i) [i] where
  reps := rfl
  le := Nat.le_succ _
  code := by show (s.code.push i).toList = _; simp
  locals := ⟨[l], by show (s.locals.push l).toList = _; simp⟩
  needDiv := id

theorem Gets.head {ins : Ins} {o : Operand} {v : Nat} : Gets ((o, v) :: ins) o v :=
  Or.inl (List.mem_cons_self ..)

theorem Gets.tail {ins : Ins} {p : Operand × Nat} {o : Operand} {v : Nat} (h : Gets ins o v) :
    Gets (p :: ins) o v := by
  rcases h with h | h
  · exact Or.inl (List.mem_cons_of_mem _ h)
  · exact Or.inr h

theorem Gets.imm' {ins : Ins} {w : W} {v : Nat} : Gets ins (.imm w v) v := Or.inr ⟨w, rfl⟩

theorem Gets.sub {ins ins' : Ins} {o : Operand} {v : Nat} (h : Gets ins o v)
    (hs : ∀ p ∈ ins, p ∈ ins') : Gets ins' o v := by
  rcases h with h | h
  · exact Or.inl (hs _ h)
  · exact Or.inr h

theorem Gets.left {ins ins' : Ins} {o : Operand} {v : Nat} (h : Gets ins o v) :
    Gets (ins ++ ins') o v := h.sub fun _ hp => List.mem_append_left _ hp

theorem Gets.right {ins ins' : Ins} {o : Operand} {v : Nat} (h : Gets ins' o v) :
    Gets (ins ++ ins') o v := h.sub fun _ hp => List.mem_append_right _ hp

theorem Holds.append {σ : State} {a b : Ins} (ha : Holds σ a) (hb : Holds σ b) :
    Holds σ (a ++ b) := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact ha p h
  · exact hb p h

/-- An LM computation that allocates one fresh local, appends one instruction writing `v`
to it, and returns it. -/
theorem Sim.fresh1 {c : Cfg} {b n : Nat} {old new : Ins} {k : LM Operand} {v : Nat}
    (l : Nat → Local) (mk : Nat → Inst)
    (hrun : ∀ s, k c s = .ok (.local s.next, push1 s (l s.next) (mk s.next)))
    (hex : ∀ call d σ, Holds σ (new ++ old) → exec call 2 [mk d] σ = .next (σ.set d v)) :
    Sim c b n old new k (fun o => (o, v) :: new) := by
  intro s a s' hn ho hb hs hr
  rw [hrun] at hr
  cases hr
  refine ⟨[mk s.next], Ext.push1 s _ _, ?_, ?_, fun call σ hso hsn => ?_⟩
  · intro p hp
    cases hp with
    | head => show s.next < s.next + 1; omega
    | tail _ hp => exact (hb p hp).mono (Nat.le_succ _)
  · intro p hp
    cases hp with
    | head => exact Or.inr hn
    | tail _ hp => exact hs p hp
  · refine ⟨σ.set s.next v, ⟨2, hex call s.next σ (hsn.append hso), by simp⟩,
      Agree.set v (Nat.le_refl _) (by simp [push1]), ?_⟩
    refine Holds.cons ?_ (by simp [opnd, get_set_self])
    exact hsn.agree (Agree.set (hi := s.next + 1) v (Nat.le_refl _) (Nat.lt_succ_self _)) hb

theorem bn_run (op : BinOp) (w : W) (a b : Operand) (c : Cfg) (s : LSt) :
    bn op w a b c s = .ok (.local s.next, push1 s
      (tmpL s.next (if op.isComparison then .bv c.boolW else .bv w))
      (.bin s.next op w a b)) := rfl

theorem sim_bn {c : Cfg} {b' n : Nat} {old new : Ins} {op : BinOp} {w : W} {a b : Operand}
    {x y : Nat} (ha : Gets (new ++ old) a x) (hb : Gets (new ++ old) b y) :
    Sim c b' n old new (bn op w a b) (fun d => (d, Interp.binNat op w x y) :: new) :=
  Sim.fresh1 (fun d => tmpL d (if op.isComparison then .bv c.boolW else .bv w))
    (fun d => .bin d op w a b) (bn_run op w a b c) fun call d σ hs => by
      simp [exec, ha.opnd hs, hb.opnd hs]

theorem sim_bnv {c : Cfg} {b' n : Nat} {old new : Ins} {op : BinOp} {w : W} {a b : Operand}
    {x y v : Nat} (ha : Gets (new ++ old) a x) (hb : Gets (new ++ old) b y)
    (hv : Interp.binNat op w x y = v) :
    Sim c b' n old new (bn op w a b) (fun d => (d, v) :: new) := hv ▸ sim_bn ha hb

theorem notL_run (w : W) (a : Operand) (c : Cfg) (s : LSt) :
    notL w a c s = .ok (.local s.next, push1 s (tmpL s.next (.bv w)) (.not s.next w a)) := rfl

theorem sim_notL {c : Cfg} {b n : Nat} {old new : Ins} {w : W} {a : Operand} {x : Nat}
    (ha : Gets (new ++ old) a x) :
    Sim c b n old new (notL w a) (fun d => (d, Interp.notNat w x) :: new) :=
  Sim.fresh1 (fun d => tmpL d (.bv w)) (fun d => .not d w a)
    (notL_run w a c) fun call d σ hs => by simp [exec, ha.opnd hs]

theorem selL_run (ty : VTy) (cnd a b : Operand) (c : Cfg) (s : LSt) :
    selL ty cnd a b c s = .ok (.local s.next, push1 s (tmpL s.next ty)
      (.select s.next ty cnd a b)) := rfl

theorem sim_selL {c : Cfg} {b' n : Nat} {old new : Ins} {ty : VTy} {cnd a b : Operand}
    {vc va vb : Nat} (hc : Gets (new ++ old) cnd vc) (ha : Gets (new ++ old) a va)
    (hb : Gets (new ++ old) b vb) :
    Sim c b' n old new (selL ty cnd a b) (fun d => (d, if vc ≠ 0 then va else vb) :: new) :=
  Sim.fresh1 (fun d => tmpL d ty) (fun d => .select d ty cnd a b)
    (selL_run ty cnd a b c) fun call d σ hs => by
      simp only [exec, hc.opnd hs, ha.opnd hs, hb.opnd hs]

/-- A fact that holds of an operand which is either listed in `new` or an immediate. -/
def NewOrImm (new : Ins) (o : Operand) (v : Nat) : Prop := (o, v) ∈ new ∨ ∃ w, o = .imm w v

theorem sim_zextL {c : Cfg} {b n : Nat} {old new : Ins} {f t : W} {a : Operand} {x : Nat}
    (ha : Gets (new ++ old) a x) (hfresh : f = t → NewOrImm new a x) :
    Sim c b n old new (zextL f t a) (fun d => (d, x) :: new) := by
  unfold Legalize.zextL
  by_cases h : (f == t) = true
  · simp only [h, ↓reduceIte]
    exact Sim.pure fun p hp => by
      cases hp with
      | head => rcases hfresh (W.eq_of_beq' h) with h' | ⟨w, hw⟩
                · exact Or.inl h'
                · exact Or.inr ⟨w, hw⟩
      | tail _ hp => exact Or.inl hp
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact Sim.fresh1 (fun d => tmpL d (.bv t)) (fun d => .zext d f t a)
      (fun s => rfl) fun call d σ hs => by simp [exec, ha.opnd hs]

theorem sim_truncL {c : Cfg} {b n : Nat} {old new : Ins} {f t : W} {a : Operand} {x : Nat}
    (ha : Gets (new ++ old) a x) (hx : x < f.modulus) (hfresh : f = t → NewOrImm new a x) :
    Sim c b n old new (truncL f t a) (fun d => (d, truncNat t x) :: new) := by
  unfold Legalize.truncL
  by_cases h : (f == t) = true
  · have := W.eq_of_beq' h; subst this
    simp only [h, ↓reduceIte]
    exact Sim.pure fun p hp => by
      cases hp with
      | head =>
        simp only [truncNat, Nat.mod_eq_of_lt hx]
        rcases hfresh rfl with h' | ⟨w, hw⟩
        · exact Or.inl h'
        · exact Or.inr ⟨w, hw⟩
      | tail _ hp => exact Or.inl hp
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact Sim.fresh1 (fun d => tmpL d (.bv t)) (fun d => .trunc d f t a)
      (fun s => rfl) fun call d σ hs => by simp [exec, ha.opnd hs]

/-! ## The limb operations, and the agreement lemmas of `LegalizeProofs`

`limbOps` is a record of `LM` actions; `opsOf c` is that record for configuration `c`. An
`Id` instance `o` *agrees* with configuration `c` when each of its operations is, on
`toNat`, what the instruction `limbOps` emits for it computes (`Interp.binNat`): these are
the lemmas `limb_*` / `limb32_*` / `bool_*` of `Clever/Flow/LegalizeProofs.lean`, collected
in `agrees64` (`bvOps`, limb `bv 64`) and `agrees32` (`bvOps32`, limb `bv 32`). -/

open Clever.Flow.Interp (binNat notNat)

/-- The record `limbOps` returns. -/
def opsOf (c : Cfg) : LimbOps LM Operand Operand := {
    bits := c.limb.bits, const := imm c.limb, same := fun a b => a == b
    add := bn .add c.limb, sub := bn .sub c.limb, mul := bn .mul c.limb
    and := bn .and c.limb, or := bn .or c.limb, shl := bn .shl c.limb, lshr := bn .lshr c.limb
    eq := bn .eq c.limb, ne := bn .ne c.limb, ult := bn .ult c.limb, ule := bn .ule c.limb
    band := band, bor := bor, ofBool := boolToLimb, ite2 := ite2L }

theorem limbOps_run (c : Cfg) (s : LSt) : limbOps c s = .ok (opsOf c, s) := rfl

structure Agrees (c : Cfg) (n : Nat) (o : LimbOps Id (BitVec n) (BitVec 32)) : Prop where
  bits : o.bits = c.limb.bits
  width : n = c.limb.bits
  boolW : c.boolW = .w32
  const : ∀ k, (o.const k).toNat = k % c.limb.modulus
  add : ∀ x y : BitVec n, (o.add x y).toNat = binNat .add c.limb x.toNat y.toNat
  sub : ∀ x y : BitVec n, (o.sub x y).toNat = binNat .sub c.limb x.toNat y.toNat
  mul : ∀ x y : BitVec n, (o.mul x y).toNat = binNat .mul c.limb x.toNat y.toNat
  and : ∀ x y : BitVec n, (o.and x y).toNat = binNat .and c.limb x.toNat y.toNat
  or : ∀ x y : BitVec n, (o.or x y).toNat = binNat .or c.limb x.toNat y.toNat
  shl : ∀ x y : BitVec n, (o.shl x y).toNat = binNat .shl c.limb x.toNat y.toNat
  lshr : ∀ x y : BitVec n, (o.lshr x y).toNat = binNat .lshr c.limb x.toNat y.toNat
  eq : ∀ x y : BitVec n, (o.eq x y).toNat = binNat .eq c.limb x.toNat y.toNat
  ne : ∀ x y : BitVec n, (o.ne x y).toNat = binNat .ne c.limb x.toNat y.toNat
  ult : ∀ x y : BitVec n, (o.ult x y).toNat = binNat .ult c.limb x.toNat y.toNat
  ule : ∀ x y : BitVec n, (o.ule x y).toNat = binNat .ule c.limb x.toNat y.toNat
  band : ∀ x y : BitVec 32, (o.band x y).toNat = binNat .and .w32 x.toNat y.toNat
  bor : ∀ x y : BitVec 32, (o.bor x y).toNat = binNat .or .w32 x.toNat y.toNat
  ofBool : ∀ x : BitVec 32, (o.ofBool x).toNat = x.toNat
  ite2 : ∀ (x : BitVec 32) (t e : BitVec n × BitVec n), o.ite2 x t e = if x.toNat ≠ 0 then t else e
  same : ∀ x y : BitVec n, o.same x y = true ↔ x = y
  /-- The two expansions of the high limb of a limb product (`LegalizeProofs`). -/
  mulhiShort : ∀ x y : BitVec n,
    (Limb.mulhiShort o x y : BitVec n).toNat = binNat .mulhiU c.limb x.toNat y.toNat
  mulhiSum : ∀ x y : BitVec n,
    (Limb.mulhiSum o x y : BitVec n).toNat = binNat .mulhiU c.limb x.toNat y.toNat

section Agree64
open Clever.Flow.Legalize.Proofs

theorem agrees64 (c : Cfg) (hl : c.limb = .w64) (hb : c.boolW = .w32) : Agrees c 64 bvOps := by
  obtain ⟨t, L, wd, bw, nr, nt, km, kv, kf, fn, sm⟩ := c
  simp only at hl hb; subst hl hb
  exact {
    bits := rfl, width := rfl, boolW := rfl, const := limb_const, add := limb_add,
    sub := limb_sub, mul := limb_mul, and := limb_and, or := limb_or, shl := limb_shl,
    lshr := limb_lshr, eq := limb_eq, ne := limb_ne, ult := limb_ult, ule := limb_ule,
    band := bool_and, bor := bool_or, ofBool := bool_zext
    ite2 := fun x t e => by
      simp only [bvOps, bne_iff_ne, ne_eq]
      congr 1; apply propext; rw [← BitVec.toNat_inj]; rfl
    same := fun x y => by simp [bvOps]
    mulhiShort := fun x y => by rw [mulhiShort_correct]; exact limb_mulhi x y
    mulhiSum := fun x y => by rw [mulhiSum_correct]; exact limb_mulhi x y }

theorem limb32_const (k : Nat) : (bvOps32.const k).toNat = k % W.w32.modulus := by
  simp [bvOps32, m32]

theorem limb32_and (a b : BitVec 32) :
    (bvOps32.and a b : BitVec 32).toNat = binNat .and .w32 a.toNat b.toNat := by
  simp [bvOps32, binNat]

theorem limb32_or (a b : BitVec 32) :
    (bvOps32.or a b : BitVec 32).toNat = binNat .or .w32 a.toNat b.toNat := by
  simp [bvOps32, binNat]

theorem limb32_ne (a b : BitVec 32) :
    (bvOps32.ne a b : BitVec 32).toNat = binNat .ne .w32 a.toNat b.toNat := by
  simp only [bvOps32, binNat, ofB_toNat]; congr 1; rw [Bool.eq_iff_iff]; simp [BitVec.toNat_inj]

theorem limb32_ule (a b : BitVec 32) :
    (bvOps32.ule a b : BitVec 32).toNat = binNat .ule .w32 a.toNat b.toNat := by
  simp only [bvOps32, binNat, ofB_toNat, BitVec.ule]

theorem agrees32 (c : Cfg) (hl : c.limb = .w32) (hb : c.boolW = .w32) : Agrees c 32 bvOps32 := by
  obtain ⟨t, L, wd, bw, nr, nt, km, kv, kf, fn, sm⟩ := c
  simp only at hl hb; subst hl hb
  exact {
    bits := rfl, width := rfl, boolW := rfl, const := limb32_const, add := limb32_add,
    sub := limb32_sub, mul := limb32_mul, and := limb32_and, or := limb32_or,
    shl := limb32_shl, lshr := limb32_lshr, eq := limb32_eq, ne := limb32_ne,
    ult := limb32_ult, ule := limb32_ule,
    band := fun x y => by simp [bvOps32, binNat], bor := fun x y => by simp [bvOps32, binNat]
    ofBool := fun x => rfl
    ite2 := fun x t e => by
      simp only [bvOps32, bne_iff_ne, ne_eq]
      congr 1; apply propext; rw [← BitVec.toNat_inj]; rfl
    same := fun x y => by simp [bvOps32]
    mulhiShort := fun x y => by rw [mulhiShort32_correct]; exact limb32_mulhi x y
    mulhiSum := fun x y => by rw [mulhiSum32_correct]; exact limb32_mulhi x y }

end Agree64

/-! ## Collected code, slots, `ite2L` -/

theorem collectL_run (k : LM α) (c : Cfg) (s : LSt) :
    collectL k c s = (match k c { s with code := #[] } with
      | .ok (r, s1) => .ok ((r, s1.code.toList), { s1 with code := s.code })
      | .error e => .error e) := by
  show (do let (r, s1) ← k c { s with code := #[] }
           pure ((r, s1.code.toList), { s1 with code := s.code }) : Except String _) = _
  cases k c { s with code := #[] } <;> rfl

theorem collectL_ok {k : LM α} {c : Cfg} {s s' : LSt} {r : α} {body : List Inst} :
    collectL k c s = .ok ((r, body), s') ↔
      ∃ s1, k c { s with code := #[] } = .ok (r, s1) ∧ body = s1.code.toList ∧
        s' = { s1 with code := s.code } := by
  rw [collectL_run]
  cases hk : k c { s with code := #[] } with
  | error e => simp
  | ok p =>
    obtain ⟨r1, s1⟩ := p
    simp only [Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩; exact ⟨s1, ⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨s2, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- `s` after allocating the mutable limb slot `nm`. -/
def slotSt (s : LSt) (nm : String) (L : W) : LSt :=
  { s with next := s.next + 1,
           locals := s.locals.push { id := s.next, name := nm, ty := .bv L, mutable := true } }

theorem slotL_run (nm : String) (c : Cfg) (s : LSt) :
    slotL nm c s = .ok (s.next, slotSt s nm c.limb) := rfl

theorem emitL_run (i : Inst) (c : Cfg) (s : LSt) :
    emitL i c s = .ok (PUnit.unit, { s with code := s.code.push i }) := rfl

/-- One step of a single instruction that writes `d := v`. -/
theorem reach_one {call : Oracle} {i : Inst} {σ : State} {d v : Nat}
    (h : exec call 2 [i] σ = .next (σ.set d v)) : Reach call [i] σ (.next (σ.set d v)) :=
  ⟨2, h, by simp⟩

/-- A one-armed run of `ite`: the arm the condition selects. -/
theorem reach_ite1 {call : Oracle} {cnd : Operand} {t e : List Inst} {σ : State} {v : Nat}
    {o : Out} (hc : opnd σ cnd = some v) (h : Reach call (if v ≠ 0 then t else e) σ o) :
    Reach call [.ite cnd t e] σ o := by
  obtain ⟨N, hN, ho⟩ := h
  refine ⟨N + 1, ?_, ho⟩
  simp only [exec, hc]
  rw [hN]
  cases o with
  | next σ' =>
    cases N with
    | zero => simp [exec] at hN
    | succ N => rfl
  | err => exact absurd rfl ho
  | _ => rfl

theorem arm_ok {k : LM (Operand × Operand)} {r0 r1 : Nat} {c : Cfg} {s s' : LSt}
    {body : List Inst}
    (h : (do
            let __x ← collectL (do
              let p ← k
              emitL (Inst.mov r0 p.fst)
              emitL (Inst.mov r1 p.snd))
            match __x with
            | (_, body) => pure body : LM (List Inst)) c s = .ok (body, s')) :
    ∃ p s1, k c { s with code := #[] } = .ok (p, s1) ∧
      body = s1.code.toList ++ [.mov r0 p.1, .mov r1 p.2] ∧ s' = { s1 with code := s.code } := by
  obtain ⟨x, s2, hx, hp⟩ := bind_ok.1 h
  obtain ⟨u, bd⟩ := x
  obtain ⟨rfl, rfl⟩ := pure_ok.1 hp
  obtain ⟨s3, h3, rfl, rfl⟩ := collectL_ok.1 hx
  obtain ⟨p, s4, h4, h5⟩ := bind_ok.1 h3
  obtain ⟨u1, s5, h6, h7⟩ := bind_ok.1 h5
  rw [emitL_run] at h6 h7
  cases h6; cases h7
  exact ⟨p, s4, h4, by simp, rfl⟩

theorem reach_movs {call : Oracle} {σ : State} {r0 r1 : Nat} {p : Operand × Operand}
    {v1 v2 : Nat} (h1 : opnd σ p.1 = some v1) (h2 : opnd (σ.set r0 v1) p.2 = some v2) :
    Reach call [.mov r0 p.1, .mov r1 p.2] σ (.next ((σ.set r0 v1).set r1 v2)) :=
  ⟨3, by simp [exec, h1, h2], by simp⟩

theorem opnd_set_ne {σ : State} {d v : Nat} {o : Operand} (h : o ≠ .local d) :
    opnd (σ.set d v) o = opnd σ o := by
  cases o with
  | imm w k => rfl
  | «local» x =>
    simp only [opnd]
    exact get_set_ne σ v (fun e => h (by rw [e]))

theorem split_ne {b n : Nat} {o : Operand} (h : OpBelow b o ∨ OpAbove n o) {d : Nat}
    (h1 : b ≤ d) (h2 : d < n) : o ≠ .local d := by
  intro e; subst e
  rcases h with h | h
  · exact absurd h (by simp [OpBelow]; omega)
  · exact absurd h (by simp [OpAbove]; omega)

theorem sim_ite2L {c : Cfg} {b n : Nat} {old new : Ins} {cnd : Operand} {vc : Nat}
    {t e : LM (Operand × Operand)} {t1 t2 e1 e2 : Nat}
    (hc : Gets (new ++ old) cnd vc)
    (ht : ∀ m, Sim c m (m + 2) [] (new ++ old) t (fun p => [(p.1, t1), (p.2, t2)]))
    (he : ∀ m, Sim c m (m + 2) [] (new ++ old) e (fun p => [(p.1, e1), (p.2, e2)])) :
    Sim c b n old new (ite2L cnd t e)
      (fun r => (r.1, if vc ≠ 0 then t1 else e1) :: (r.2, if vc ≠ 0 then t2 else e2) :: new) := by
  intro s r s' hn ho hb hs hrun
  unfold ite2L at hrun
  obtain ⟨r0, s1, h0, hrun⟩ := bind_ok.1 hrun
  rw [slotL_run] at h0
  obtain ⟨rfl, rfl⟩ : r0 = s.next ∧ s1 = slotSt s "sel_lo" c.limb := by
    cases h0; exact ⟨rfl, rfl⟩
  obtain ⟨r1, s2, h1, hrun⟩ := bind_ok.1 hrun
  rw [slotL_run] at h1
  obtain ⟨rfl, rfl⟩ : r1 = (slotSt s "sel_lo" c.limb).next ∧
      s2 = slotSt (slotSt s "sel_lo" c.limb) "sel_hi" c.limb := by
    cases h1; exact ⟨rfl, rfl⟩
  obtain ⟨tb, s3, h3, hrun⟩ := bind_ok.1 hrun
  obtain ⟨pt, st, hT, rfl, rfl⟩ := arm_ok h3
  obtain ⟨eb, s4, h4, hrun⟩ := bind_ok.1 hrun
  obtain ⟨pe, se, hE, rfl, rfl⟩ := arm_ok h4
  obtain ⟨u, s5, h5, hrun⟩ := bind_ok.1 hrun
  rw [emitL_run] at h5; cases h5
  obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun
  generalize hS2 : slotSt (slotSt s "sel_lo" c.limb) "sel_hi" c.limb = S2 at *
  have n2 : S2.next = s.next + 2 := by rw [← hS2]; rfl
  have r1e : (slotSt s "sel_lo" c.limb).next = s.next + 1 := rfl
  rw [r1e] at *
  have c2 : S2.code = s.code := by rw [← hS2]; rfl
  have rp2 : S2.reps = s.reps := by rw [← hS2]; rfl
  have nd2 : S2.needDiv = s.needDiv := by rw [← hS2]; rfl
  have lc2 : ∃ l, S2.locals.toList = s.locals.toList ++ l := by
    rw [← hS2]
    exact ⟨[{ id := s.next, name := "sel_lo", ty := .bv c.limb, mutable := true },
      { id := s.next + 1, name := "sel_hi", ty := .bv c.limb, mutable := true }],
      by simp [slotSt]⟩
  have pre : ∀ q : LSt, s.next + 2 ≤ q.next →
      BelowAll q.next (new ++ old) ∧ Split s.next (s.next + 2) (new ++ old) := by
    intro q hq
    refine ⟨fun p hp => ?_, fun p hp => Or.inl ?_⟩
    · rcases List.mem_append.1 hp with h | h
      · exact (hb p h).mono (by omega)
      · exact (ho p h).mono (by omega)
    · rcases List.mem_append.1 hp with h | h
      · exact hb p h
      · exact ho p h
  obtain ⟨csT, eT, bT, spT, xT⟩ := ht s.next { S2 with code := #[] } pt st
    (show s.next + 2 ≤ S2.next by omega)
    (fun _ h => by cases h) (pre { S2 with code := #[] } (show s.next + 2 ≤ S2.next by omega)).1
    (pre { S2 with code := #[] } (show s.next + 2 ≤ S2.next by omega)).2 hT
  have tle : S2.next ≤ st.next := eT.le
  have stn : s.next + 2 ≤ st.next := by omega
  obtain ⟨csE, eE, bE, spE, xE⟩ := he s.next { { st with code := S2.code } with code := #[] } pe se
    (show s.next + 2 ≤ st.next by omega) (fun _ h => by cases h)
    (pre { { st with code := S2.code } with code := #[] } (show s.next + 2 ≤ st.next by omega)).1
    (pre { { st with code := S2.code } with code := #[] } (show s.next + 2 ≤ st.next by omega)).2 hE
  have sen : st.next ≤ se.next := eE.le
  have cT : st.code.toList = csT := by have := eT.code; simpa using this
  have cE : se.code.toList = csE := by have := eE.code; simpa using this
  refine ⟨[.ite cnd (st.code.toList ++ [.mov s.next pt.1, .mov (s.next + 1) pt.2])
      (se.code.toList ++ [.mov s.next pe.1, .mov (s.next + 1) pe.2])], ⟨?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, fun call σ hso hsn => ?_⟩
  · show se.reps = s.reps
    rw [eE.reps]; show st.reps = s.reps; rw [eT.reps]; exact rp2
  · show s.next ≤ se.next; omega
  · show (S2.code.push _).toList = _; rw [c2]; simp
  · obtain ⟨l2, e2⟩ := lc2; obtain ⟨lt, et⟩ := eT.locals; obtain ⟨le, ee⟩ := eE.locals
    refine ⟨l2 ++ lt ++ le, ?_⟩
    show se.locals.toList = _
    rw [ee]; show st.locals.toList ++ le = _; rw [et]; show S2.locals.toList ++ lt ++ le = _
    rw [e2]; simp
  · intro h; exact eE.needDiv (eT.needDiv (by rw [nd2]; exact h))
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · show s.next < se.next; omega
    · show s.next + 1 < se.next; omega
    · exact (hb p hp).mono (show s.next ≤ se.next by omega)
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact Or.inr hn
    · exact Or.inr (show n ≤ s.next + 1 by omega)
    · exact hs p hp
  · have hsa : Holds σ (new ++ old) := hsn.append hso
    have hcv := hc.opnd hsa
    by_cases hv : vc ≠ 0
    · obtain ⟨σT, rT, aT, hT'⟩ := xT call σ (fun _ h => by cases h) hsa
      have h1 : opnd σT pt.1 = some t1 := hT' _ (List.mem_cons_self ..)
      have h2 : opnd σT pt.2 = some t2 := hT' _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h2' : opnd (σT.set s.next t1) pt.2 = some t2 := by
        rw [opnd_set_ne (split_ne (spT _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (Nat.le_refl _) (by omega))]; exact h2
      refine ⟨(σT.set s.next t1).set (s.next + 1) t2, reach_ite1 hcv ?_, ?_, ?_⟩
      · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [cT]; exact reach_seq rT (reach_movs h1 h2')
      · intro x hx
        have hx' : x < s.next ∨ se.next ≤ x := hx
        rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]
        exact aT x (show x < S2.next ∨ st.next ≤ x by omega)
      · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]
        refine Holds.cons (Holds.cons ?_ ?_) ?_
        · intro p hp
          have hb' := hb p hp
          have ne0 : p.1 ≠ .local s.next := fun e => by
            rw [e] at hb'; exact absurd hb' (by simp [OpBelow])
          have ne1 : p.1 ≠ .local (s.next + 1) := fun e => by
            rw [e] at hb'; exact absurd hb' (by simp [OpBelow])
          rw [opnd_set_ne ne1, opnd_set_ne ne0, opnd_agree aT (hb'.mono (show s.next ≤ S2.next by omega))]
          exact hsn p hp
        · simp [opnd, get_set_self]
        · simp [opnd, get_set_ne _ _ (show s.next + 1 ≠ s.next by omega), get_set_self]
    · have hv0 : vc = 0 := by omega
      obtain ⟨σE, rE, aE, hE'⟩ := xE call σ (fun _ h => by cases h) hsa
      have h1 : opnd σE pe.1 = some e1 := hE' _ (List.mem_cons_self ..)
      have h2 : opnd σE pe.2 = some e2 := hE' _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h2' : opnd (σE.set s.next e1) pe.2 = some e2 := by
        rw [opnd_set_ne (split_ne (spE _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (Nat.le_refl _) (by omega))]; exact h2
      refine ⟨(σE.set s.next e1).set (s.next + 1) e2, reach_ite1 hcv ?_, ?_, ?_⟩
      · simp only [hv0, ne_eq, not_true_eq_false, ↓reduceIte]
        rw [cE]; exact reach_seq rE (reach_movs h1 h2')
      · intro x hx
        have hx' : x < s.next ∨ se.next ≤ x := hx
        rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]
        exact aE x (show x < st.next ∨ se.next ≤ x by omega)
      · simp only [hv0, ne_eq, not_true_eq_false, ↓reduceIte]
        refine Holds.cons (Holds.cons ?_ ?_) ?_
        · intro p hp
          have hb' := hb p hp
          have ne0 : p.1 ≠ .local s.next := fun e => by
            rw [e] at hb'; exact absurd hb' (by simp [OpBelow])
          have ne1 : p.1 ≠ .local (s.next + 1) := fun e => by
            rw [e] at hb'; exact absurd hb' (by simp [OpBelow])
          rw [opnd_set_ne ne1, opnd_set_ne ne0, opnd_agree aE (hb'.mono (show s.next ≤ st.next by omega))]
          exact hsn p hp
        · simp [opnd, get_set_self]
        · simp [opnd, get_set_ne _ _ (show s.next + 1 ≠ s.next by omega), get_set_self]

/-! ## The limb operations as `Sim`s

Each operation of `opsOf c` emits the instruction whose value the agreeing `Id` operation
computes. -/

theorem Sim.read_bind {c : Cfg} {b n : Nat} {old new : Ins} {f : Cfg → LM α} {post : α → Ins}
    (h : Sim c b n old new (f c) post) : Sim c b n old new (read >>= f) post := by
  intro s a s' hn ho hb hs hrun
  exact h s a s' hn ho hb hs (by rw [run_bind] at hrun; exact hrun)

section LimbSim
variable {c : Cfg} {nb : Nat} {o : LimbOps Id (BitVec nb) (BitVec 32)} {b n : Nat}
  {old new : Ins} {a a' : Operand} {x y : BitVec nb}

theorem lsim_add (hA : Agrees c nb o) (ha : Gets (new ++ old) a x.toNat)
    (hb : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new ((opsOf c).add a a') (fun d => (d, (o.add x y).toNat) :: new) :=
  sim_bnv ha hb (hA.add x y).symm

theorem lsim_sub (hA : Agrees c nb o) (ha : Gets (new ++ old) a x.toNat)
    (hb : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new ((opsOf c).sub a a') (fun d => (d, (o.sub x y).toNat) :: new) :=
  sim_bnv ha hb (hA.sub x y).symm

theorem lsim_mul (hA : Agrees c nb o) (ha : Gets (new ++ old) a x.toNat)
    (hb : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new ((opsOf c).mul a a') (fun d => (d, (o.mul x y).toNat) :: new) :=
  sim_bnv ha hb (hA.mul x y).symm

theorem lsim_and (hA : Agrees c nb o) (ha : Gets (new ++ old) a x.toNat)
    (hb : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new ((opsOf c).and a a') (fun d => (d, (o.and x y).toNat) :: new) :=
  sim_bnv ha hb (hA.and x y).symm

theorem lsim_or (hA : Agrees c nb o) (ha : Gets (new ++ old) a x.toNat)
    (hb : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new ((opsOf c).or a a') (fun d => (d, (o.or x y).toNat) :: new) :=
  sim_bnv ha hb (hA.or x y).symm

theorem lsim_shl (hA : Agrees c nb o) (ha : Gets (new ++ old) a x.toNat)
    (hb : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new ((opsOf c).shl a a') (fun d => (d, (o.shl x y).toNat) :: new) :=
  sim_bnv ha hb (hA.shl x y).symm

theorem lsim_lshr (hA : Agrees c nb o) (ha : Gets (new ++ old) a x.toNat)
    (hb : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new ((opsOf c).lshr a a') (fun d => (d, (o.lshr x y).toNat) :: new) :=
  sim_bnv ha hb (hA.lshr x y).symm

theorem lsim_eq (hA : Agrees c nb o) (ha : Gets (new ++ old) a x.toNat)
    (hb : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new ((opsOf c).eq a a') (fun d => (d, (o.eq x y).toNat) :: new) :=
  sim_bnv ha hb (hA.eq x y).symm

theorem lsim_ne (hA : Agrees c nb o) (ha : Gets (new ++ old) a x.toNat)
    (hb : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new ((opsOf c).ne a a') (fun d => (d, (o.ne x y).toNat) :: new) :=
  sim_bnv ha hb (hA.ne x y).symm

theorem lsim_ult (hA : Agrees c nb o) (ha : Gets (new ++ old) a x.toNat)
    (hb : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new ((opsOf c).ult a a') (fun d => (d, (o.ult x y).toNat) :: new) :=
  sim_bnv ha hb (hA.ult x y).symm

theorem lsim_ule (hA : Agrees c nb o) (ha : Gets (new ++ old) a x.toNat)
    (hb : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new ((opsOf c).ule a a') (fun d => (d, (o.ule x y).toNat) :: new) :=
  sim_bnv ha hb (hA.ule x y).symm

theorem lsim_band (hA : Agrees c nb o) {p q : BitVec 32} (ha : Gets (new ++ old) a p.toNat)
    (hb : Gets (new ++ old) a' q.toNat) :
    Sim c b n old new ((opsOf c).band a a') (fun d => (d, (o.band p q).toNat) :: new) :=
  Sim.read_bind (by rw [hA.boolW]; exact sim_bnv ha hb (hA.band p q).symm)

theorem lsim_bor (hA : Agrees c nb o) {p q : BitVec 32} (ha : Gets (new ++ old) a p.toNat)
    (hb : Gets (new ++ old) a' q.toNat) :
    Sim c b n old new ((opsOf c).bor a a') (fun d => (d, (o.bor p q).toNat) :: new) :=
  Sim.read_bind (by rw [hA.boolW]; exact sim_bnv ha hb (hA.bor p q).symm)

theorem lsim_ofBool (hA : Agrees c nb o) {p : BitVec 32} (ha : (a, p.toNat) ∈ new) :
    Sim c b n old new ((opsOf c).ofBool a) (fun d => (d, (o.ofBool p).toNat) :: new) :=
  Sim.read_bind (by
    rw [hA.ofBool p]
    exact sim_zextL (Or.inl (List.mem_append_left _ ha)) (fun _ => Or.inl ha))

theorem Gets.const (hA : Agrees c nb o) (k : Nat) {ins : Ins} :
    Gets ins ((opsOf c).const k) (o.const k).toNat := by
  rw [hA.const]; exact Gets.imm'

theorem lsim_ite2 (hA : Agrees c nb o) {cnd : Operand} {z : BitVec 32}
    {t e : LM (Operand × Operand)} {tv ev : BitVec nb × BitVec nb}
    (hc : Gets (new ++ old) cnd z.toNat)
    (ht : ∀ m, Sim c m (m + 2) [] (new ++ old) t
      (fun p => [(p.1, tv.1.toNat), (p.2, tv.2.toNat)]))
    (he : ∀ m, Sim c m (m + 2) [] (new ++ old) e
      (fun p => [(p.1, ev.1.toNat), (p.2, ev.2.toNat)])) :
    Sim c b n old new ((opsOf c).ite2 cnd t e)
      (fun r => (r.1, (o.ite2 z tv ev).1.toNat) :: (r.2, (o.ite2 z tv ev).2.toNat) :: new) := by
  rw [hA.ite2]
  have := sim_ite2L (b := b) (n := n) hc ht he
  by_cases hz : z.toNat ≠ 0
  · simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte] at this ⊢; exact this
  · simp only [hz, ↓reduceIte] at this ⊢; exact this

end LimbSim

theorem Sim.final {c : Cfg} {b n : Nat} {old new new' : Ins} {k : LM Operand} {v : Nat}
    (h : Sim c b n old new' k (fun d => (d, v) :: new')) (hs : ∀ p ∈ new, p ∈ new') :
    Sim c b n old new' k (fun d => (d, v) :: new) :=
  Sim.weaken h (fun a p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inl ⟨_, List.mem_cons_self .., rfl⟩
      · exact Or.inl ⟨p, List.mem_cons_of_mem _ (hs p hp), rfl⟩)
    (fun a σ _ h1 p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h1 _ (List.mem_cons_self ..)
      · exact h1 p (List.mem_cons_of_mem _ (hs p hp)))

theorem Sim.final2 {c : Cfg} {b n : Nat} {old new new' : Ins} {k : LM (Operand × Operand)}
    {v1 v2 : Nat} (h : Sim c b n old new' k (fun r => (r.1, v1) :: (r.2, v2) :: new'))
    (hs : ∀ p ∈ new, p ∈ new') :
    Sim c b n old new' k (fun r => (r.1, v1) :: (r.2, v2) :: new) :=
  Sim.weaken h (fun a p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inl ⟨_, List.mem_cons_self .., rfl⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
      · exact Or.inl ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hs p hp)), rfl⟩)
    (fun a σ _ h1 p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h1 _ (List.mem_cons_self ..)
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · exact h1 p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hs p hp))))

theorem Sim.ret {c : Cfg} {b n : Nat} {old new : Ins} {a : Operand} {v : Nat}
    (h : (a, v) ∈ new) : Sim c b n old new (Pure.pure a) (fun d => (d, v) :: new) :=
  Sim.pure fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inl h
    · exact Or.inl hp

theorem Gets.nil_right {ins : Ins} {o : Operand} {v : Nat} (h : Gets ins o v) :
    Gets (ins ++ []) o v := by rw [List.append_nil]; exact h

theorem post_imm {new' : Ins} {a : Operand × Nat} {l : Ins} (h : ∃ w, a.1 = .imm w a.2)
    (hl : ∀ p ∈ l, p ∈ new' ∨ ∃ w, p.1 = .imm w p.2) :
    ∀ p ∈ a :: l, p ∈ new' ∨ ∃ w, p.1 = .imm w p.2 := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Or.inr h
  · exact hl p hp

theorem const_imm {c : Cfg} {nb : Nat} {o : LimbOps Id (BitVec nb) (BitVec 32)}
    (hA : Agrees c nb o) (k : Nat) : ∃ w, (opsOf c).const k = .imm w (o.const k).toNat :=
  ⟨c.limb, by rw [hA.const]; rfl⟩

/-- Find a fact: the newest first, then the hypotheses, immediates and constants. -/
local macro "gets" : tactic => `(tactic| (repeat (first
  | exact Gets.head
  | assumption
  | exact Gets.imm'
  | (apply Gets.const; assumption)
  | (apply Gets.left; assumption)
  | apply Gets.nil_right
  | apply Gets.tail)))

/-- A fact listed in the current facts (up to unfolding the values). -/
local macro "mem" : tactic => `(tactic| (
  repeat (first
    | exact List.mem_cons_self ..
    | assumption
    | apply List.mem_cons_of_mem)
  done))

/-- The postcondition of a chain: its facts are among the current ones. -/
theorem post_cons {new' : Ins} {a : Operand × Nat} {l : Ins} (h : a ∈ new')
    (hl : ∀ p ∈ l, p ∈ new' ∨ ∃ w, p.1 = .imm w p.2) :
    ∀ p ∈ a :: l, p ∈ new' ∨ ∃ w, p.1 = .imm w p.2 := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Or.inl h
  · exact hl p hp

local macro "posts" : tactic => `(tactic| (
  refine Sim.pure ?_
  try dsimp only
  repeat (first
    | (refine post_cons ?_ ?_; focus mem)
    | (refine post_imm (const_imm (by assumption) _) ?_))
  intro _ hp
  first
    | (left; mem)
    | nomatch hp))

/-- The last operation of a chain (no bind after it). -/
local macro "finalop" t:term : tactic => `(tactic| (
  refine Sim.final ($t (by gets) (by gets)) fun _ hp => by mem))

/-! ## The pair algorithms of `LegalizeLimb`, emitted

Each `Limb.*` algorithm run with `opsOf c` emits code that computes what the same
definition run with an agreeing `Id` instance computes, operation by operation. -/

section LimbAlg
variable {c : Cfg} {nb : Nat} {o : LimbOps Id (BitVec nb) (BitVec 32)} {b n : Nat}
  {old new : Ins}

theorem lsim_pairAdd (hA : Agrees c nb o) {p q : Operand × Operand} {x y : BitVec nb × BitVec nb}
    (h1 : Gets (new ++ old) p.1 x.1.toNat) (h2 : Gets (new ++ old) p.2 x.2.toNat)
    (h3 : Gets (new ++ old) q.1 y.1.toNat) (h4 : Gets (new ++ old) q.2 y.2.toNat) :
    Sim c b n old new (Limb.pairAdd (opsOf c) p q)
      (fun r => (r.1, (Limb.pairAdd o x y).1.toNat) :: (r.2, (Limb.pairAdd o x y).2.toNat) :: new) := by
  unfold Limb.pairAdd
  refine Sim.bind (lsim_add hA (by gets) (by gets)) fun lo => ?_
  refine Sim.bind (lsim_ult hA (by gets) (by gets)) fun cc => ?_
  refine Sim.bind (lsim_ofBool hA (List.mem_cons_self ..)) fun cz => ?_
  refine Sim.bind (lsim_add hA (by gets) (by gets)) fun h => ?_
  refine Sim.bind (lsim_add hA (by gets) (by gets)) fun hi => ?_
  posts

theorem lsim_pairSub (hA : Agrees c nb o) {p q : Operand × Operand} {x y : BitVec nb × BitVec nb}
    (h1 : Gets (new ++ old) p.1 x.1.toNat) (h2 : Gets (new ++ old) p.2 x.2.toNat)
    (h3 : Gets (new ++ old) q.1 y.1.toNat) (h4 : Gets (new ++ old) q.2 y.2.toNat) :
    Sim c b n old new (Limb.pairSub (opsOf c) p q)
      (fun r => (r.1, (Limb.pairSub o x y).1.toNat) :: (r.2, (Limb.pairSub o x y).2.toNat) :: new) := by
  unfold Limb.pairSub
  refine Sim.bind (lsim_sub hA (by gets) (by gets)) fun lo => ?_
  refine Sim.bind (lsim_ult hA (by gets) (by gets)) fun cc => ?_
  refine Sim.bind (lsim_ofBool hA (List.mem_cons_self ..)) fun cz => ?_
  refine Sim.bind (lsim_sub hA (by gets) (by gets)) fun h => ?_
  refine Sim.bind (lsim_sub hA (by gets) (by gets)) fun hi => ?_
  posts

theorem lsim_mulhiSum (hA : Agrees c nb o) {a a' : Operand} {x y : BitVec nb}
    (h1 : Gets (new ++ old) a x.toNat) (h2 : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new (Limb.mulhiSum (opsOf c) a a')
      (fun r => (r, (Limb.mulhiSum o x y).toNat) :: new) := by
  unfold Limb.mulhiSum
  rw [show (opsOf c).bits = o.bits from hA.bits.symm]
  refine Sim.bind (lsim_and hA (by gets) (by gets)) fun al => ?_
  refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun ah => ?_
  refine Sim.bind (lsim_and hA (by gets) (by gets)) fun bl => ?_
  refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun bh => ?_
  refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun ll => ?_
  refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun lh => ?_
  refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun hl => ?_
  refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun hh => ?_
  refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun llh => ?_
  refine Sim.bind (lsim_and hA (by gets) (by gets)) fun lhl => ?_
  refine Sim.bind (lsim_and hA (by gets) (by gets)) fun hll => ?_
  refine Sim.bind (lsim_add hA (by gets) (by gets)) fun mid0 => ?_
  refine Sim.bind (lsim_add hA (by gets) (by gets)) fun mid => ?_
  refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun lhh => ?_
  refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun hlh => ?_
  refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun midh => ?_
  refine Sim.bind (lsim_add hA (by gets) (by gets)) fun r0 => ?_
  refine Sim.bind (lsim_add hA (by gets) (by gets)) fun r1 => ?_
  finalop lsim_add hA

theorem lsim_pairLess (hA : Agrees c nb o) (orEq : Bool) {p q : Operand × Operand}
    {x y : BitVec nb × BitVec nb}
    (h1 : Gets (new ++ old) p.1 x.1.toNat) (h2 : Gets (new ++ old) p.2 x.2.toNat)
    (h3 : Gets (new ++ old) q.1 y.1.toNat) (h4 : Gets (new ++ old) q.2 y.2.toNat) :
    Sim c b n old new (Limb.pairLess (opsOf c) orEq p q)
      (fun r => (r, (Limb.pairLess o orEq x y).toNat) :: new) := by
  cases orEq <;> simp only [Limb.pairLess, Bool.false_eq_true, ↓reduceIte]
  · refine Sim.bind (lsim_ult hA (by gets) (by gets)) fun hl => ?_
    refine Sim.bind (lsim_eq hA (by gets) (by gets)) fun he => ?_
    refine Sim.bind (lsim_ult hA (by gets) (by gets)) fun ll => ?_
    refine Sim.bind (lsim_band hA (by gets) (by gets)) fun t => ?_
    finalop lsim_bor hA
  · refine Sim.bind (lsim_ult hA (by gets) (by gets)) fun hl => ?_
    refine Sim.bind (lsim_eq hA (by gets) (by gets)) fun he => ?_
    refine Sim.bind (lsim_ule hA (by gets) (by gets)) fun ll => ?_
    refine Sim.bind (lsim_band hA (by gets) (by gets)) fun t => ?_
    finalop lsim_bor hA

theorem lsim_pairCmp (hA : Agrees c nb o) (op : Cmp) {p q : Operand × Operand}
    {x y : BitVec nb × BitVec nb}
    (h1 : Gets (new ++ old) p.1 x.1.toNat) (h2 : Gets (new ++ old) p.2 x.2.toNat)
    (h3 : Gets (new ++ old) q.1 y.1.toNat) (h4 : Gets (new ++ old) q.2 y.2.toNat) :
    Sim c b n old new (Limb.pairCmp (opsOf c) op p q)
      (fun r => (r, (Limb.pairCmp o op x y).toNat) :: new) := by
  cases op
  · unfold Limb.pairCmp
    refine Sim.bind (lsim_eq hA (by gets) (by gets)) fun e1 => ?_
    refine Sim.bind (lsim_eq hA (by gets) (by gets)) fun e2 => ?_
    finalop lsim_band hA
  · unfold Limb.pairCmp
    refine Sim.bind (lsim_ne hA (by gets) (by gets)) fun e1 => ?_
    refine Sim.bind (lsim_ne hA (by gets) (by gets)) fun e2 => ?_
    finalop lsim_bor hA
  · exact lsim_pairLess hA false h1 h2 h3 h4
  · exact lsim_pairLess hA true h1 h2 h3 h4
  · exact lsim_pairLess hA false h3 h4 h1 h2
  · exact lsim_pairLess hA true h3 h4 h1 h2


theorem ops_same {r : Operand} {v1 v2 : Nat} {l : Ins} :
    ∀ p ∈ (r, v2) :: l, (∃ q ∈ (r, v1) :: l, q.1 = p.1) ∨ ∃ w, p.1 = .imm w p.2 := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Or.inl ⟨_, List.mem_cons_self .., rfl⟩
  · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, rfl⟩

/-- Multiplication of agreeing limbs commutes. -/
theorem Agrees.mul_comm (hA : Agrees c nb o) (x y : BitVec nb) : o.mul x y = o.mul y x := by
  apply BitVec.eq_of_toNat_eq
  rw [hA.mul, hA.mul]; simp only [Interp.binNat, Nat.mul_comm]

/-- The square shortcut of `mulhiShort` does not change its value. -/
theorem mulhiShort_noSquare (hA : Agrees c nb o) (x y : BitVec nb) :
    Limb.mulhiShort o x y = Limb.mulhiShort { o with same := fun _ _ => false } x y := by
  cases h : o.same x y
  · simp only [Limb.mulhiShort, h, Bool.false_eq_true, ↓reduceIte]
  · obtain rfl := (hA.same x y).1 h
    apply Id.ext
    simp only [Limb.mulhiShort, h, ↓reduceIte, Bool.false_eq_true, Id.run_bind, Id.run_pure]
    rw [hA.mul_comm (Id.run (o.lshr x _)) (Id.run (o.and x _))]

theorem lsim_mulhiShort (hA : Agrees c nb o) {a a' : Operand} {x y : BitVec nb}
    (h1 : Gets (new ++ old) a x.toNat) (h2 : Gets (new ++ old) a' y.toNat) :
    Sim c b n old new (Limb.mulhiShort (opsOf c) a a')
      (fun r => (r, (Limb.mulhiShort o x y).toNat) :: new) := by
  by_cases hs : (a == a') = true
  · obtain rfl := eq_of_beq hs
    refine Sim.weaken
      (post1 := fun r => (r, (Limb.mulhiShort { o with same := fun _ _ => true } x x).toNat) :: new)
      ?_ (fun r => ops_same) ?_
    · clear h2
      unfold Limb.mulhiShort
      rw [show (opsOf c).bits = o.bits from hA.bits.symm,
        show (opsOf c).same a a = true from hs]
      simp only [↓reduceIte]
      refine Sim.bind (lsim_and hA (by gets) (by gets)) fun al => ?_
      refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun ah => ?_
      refine Sim.bind (Sim.ret (List.mem_cons_of_mem _ (List.mem_cons_self ..))) fun bl => ?_
      refine Sim.bind (Sim.ret (List.mem_cons_of_mem _ (List.mem_cons_self ..))) fun bh => ?_
      refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun ll => ?_
      refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun lh => ?_
      refine Sim.bind (Sim.ret (List.mem_cons_self ..)) fun hl => ?_
      refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun hh => ?_
      refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun llh => ?_
      refine Sim.bind (lsim_add hA (by gets) (by gets)) fun t => ?_
      refine Sim.bind (lsim_and hA (by gets) (by gets)) fun tl => ?_
      refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun th => ?_
      refine Sim.bind (lsim_add hA (by gets) (by gets)) fun u => ?_
      refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun uh => ?_
      refine Sim.bind (lsim_add hA (by gets) (by gets)) fun r => ?_
      finalop lsim_add hA
    · intro r σ ho hp
      have hn : Holds σ new := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      have e1 := h1.opnd (hn.append ho)
      have e2 := h2.opnd (hn.append ho)
      rw [e1] at e2
      obtain rfl : x = y := BitVec.eq_of_toNat_eq (Option.some.inj e2)
      have hsq : o.same x x = true := (hA.same x x).2 rfl
      have : Limb.mulhiShort { o with same := fun _ _ => true } x x = Limb.mulhiShort o x x := by
        simp only [Limb.mulhiShort, hsq, ↓reduceIte]
      rw [← this]; exact hp
  · refine Sim.weaken
      (post1 := fun r => (r, (Limb.mulhiShort { o with same := fun _ _ => false } x y).toNat) :: new)
      ?_ (fun r => ops_same) ?_
    · unfold Limb.mulhiShort
      rw [show (opsOf c).bits = o.bits from hA.bits.symm]
      rw [show (opsOf c).same a a' = false from Bool.eq_false_iff.2 hs]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Sim.bind (lsim_and hA (by gets) (by gets)) fun al => ?_
      refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun ah => ?_
      refine Sim.bind (lsim_and hA (by gets) (by gets)) fun bl => ?_
      refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun bh => ?_
      refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun ll => ?_
      refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun lh => ?_
      refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun hl => ?_
      refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun hh => ?_
      refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun llh => ?_
      refine Sim.bind (lsim_add hA (by gets) (by gets)) fun t => ?_
      refine Sim.bind (lsim_and hA (by gets) (by gets)) fun tl => ?_
      refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun th => ?_
      refine Sim.bind (lsim_add hA (by gets) (by gets)) fun u => ?_
      refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun uh => ?_
      refine Sim.bind (lsim_add hA (by gets) (by gets)) fun r => ?_
      finalop lsim_add hA
    · intro r σ _ hp
      rw [mulhiShort_noSquare hA]; exact hp

theorem lsim_pairMul (hA : Agrees c nb o) {mulhi : Operand → Operand → LM Operand}
    {mh : BitVec nb → BitVec nb → Id (BitVec nb)}
    (hmh : ∀ (new' : Ins) (a a' : Operand) (x y : BitVec nb), Gets (new' ++ old) a x.toNat →
      Gets (new' ++ old) a' y.toNat →
      Sim c b n old new' (mulhi a a') (fun d => (d, (mh x y).toNat) :: new'))
    {p q : Operand × Operand} {x y : BitVec nb × BitVec nb}
    (h1 : Gets (new ++ old) p.1 x.1.toNat) (h2 : Gets (new ++ old) p.2 x.2.toNat)
    (h3 : Gets (new ++ old) q.1 y.1.toNat) (h4 : Gets (new ++ old) q.2 y.2.toNat) :
    Sim c b n old new (Limb.pairMul (opsOf c) mulhi p q)
      (fun r => (r.1, (Limb.pairMul o mh x y).1.toNat) ::
        (r.2, (Limb.pairMul o mh x y).2.toNat) :: new) := by
  unfold Limb.pairMul
  refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun lo => ?_
  refine Sim.bind (hmh _ _ _ _ _ (by gets) (by gets)) fun h => ?_
  refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun xx => ?_
  refine Sim.bind (lsim_mul hA (by gets) (by gets)) fun yy => ?_
  refine Sim.bind (lsim_add hA (by gets) (by gets)) fun ss => ?_
  refine Sim.bind (lsim_add hA (by gets) (by gets)) fun hi => ?_
  posts

theorem lsim_pairShift (hA : Agrees c nb o) (left : Bool) {p : Operand × Operand} {k : Operand}
    {x : BitVec nb × BitVec nb} {kv : BitVec nb}
    (h1 : Gets (new ++ old) p.1 x.1.toNat) (h2 : Gets (new ++ old) p.2 x.2.toNat)
    (h3 : Gets (new ++ old) k kv.toNat) :
    Sim c b n old new (Limb.pairShift (opsOf c) left p k)
      (fun r => (r.1, (Limb.pairShift o left x kv).1.toNat) ::
        (r.2, (Limb.pairShift o left x kv).2.toNat) :: new) := by
  unfold Limb.pairShift
  rw [show (opsOf c).bits = o.bits from hA.bits.symm]
  refine Sim.bind (lsim_eq hA (by gets) (by gets)) fun z => ?_
  refine Sim.final2 (lsim_ite2 hA (by gets) (fun m => ?_) (fun m => ?_))
    (fun _ hp => List.mem_cons_of_mem _ hp)
  · refine Sim.pure ?_
    intro pp hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact (Gets.tail (ins := new ++ old) h1 : Gets (_ :: (new ++ old)) _ _)
    rcases List.mem_cons.1 hp with rfl | hp
    · exact (Gets.tail (ins := new ++ old) h2 : Gets (_ :: (new ++ old)) _ _)
    · nomatch hp
  · refine Sim.bind (lsim_ult hA (by gets) (by gets)) fun small => ?_
    refine Sim.final2 (lsim_ite2 hA (by gets) (fun m' => ?_) (fun m' => ?_)) (fun _ hp => nomatch hp)
    · cases left <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · refine Sim.bind (lsim_sub hA (by gets) (by gets)) fun s => ?_
        refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun l1 => ?_
        refine Sim.bind (lsim_shl hA (by gets) (by gets)) fun l2 => ?_
        refine Sim.bind (lsim_or hA (by gets) (by gets)) fun lo => ?_
        refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun hi => ?_
        posts
      · refine Sim.bind (lsim_sub hA (by gets) (by gets)) fun s => ?_
        refine Sim.bind (lsim_shl hA (by gets) (by gets)) fun h1' => ?_
        refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun h2' => ?_
        refine Sim.bind (lsim_or hA (by gets) (by gets)) fun hi => ?_
        refine Sim.bind (lsim_shl hA (by gets) (by gets)) fun lo => ?_
        posts
    · cases left <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · refine Sim.bind (lsim_sub hA (by gets) (by gets)) fun s => ?_
        refine Sim.bind (lsim_lshr hA (by gets) (by gets)) fun lo => ?_
        posts
      · refine Sim.bind (lsim_sub hA (by gets) (by gets)) fun s => ?_
        refine Sim.bind (lsim_shl hA (by gets) (by gets)) fun hi => ?_
        posts

end LimbAlg

/-! ## Every rewrite only appends code

`Grows c k`: run with configuration `c`, `k` only appends code, allocates locals and keeps
the representation map. Proved for every helper of the rewrite and, by structural
induction, for `legInst` and `legInsts` (whatever instruction they meet). -/

/-- `k`, run with configuration `c`, only appends code and allocates locals. -/
def Grows {α : Type} (c : Cfg) (k : LM α) : Prop :=
  ∀ s a s', k c s = .ok (a, s') → ∃ cs, Ext s s' cs

namespace Grows
variable {α β : Type} {c : Cfg}

theorem bind {k : LM α} {f : α → LM β} (h1 : Grows c k) (h2 : ∀ a, Grows c (f a)) :
    Grows c (k >>= f) := by
  intro s b s2 hrun
  obtain ⟨a, s1, hk, hf⟩ := bind_ok.1 hrun
  obtain ⟨cs1, e1⟩ := h1 s a s1 hk
  obtain ⟨cs2, e2⟩ := h2 a s1 b s2 hf
  exact ⟨_, e1.trans e2⟩

theorem read_bind {f : Cfg → LM β} (h : Grows c (f c)) : Grows c (read >>= f) := by
  intro s b s' hrun
  exact h s b s' (by rw [run_bind] at hrun; exact hrun)

theorem limbOps_bind {f : LimbOps LM Operand Operand → LM β} (h : Grows c (f (opsOf c))) :
    Grows c (limbOps >>= f) := by
  intro s b s' hrun
  exact h s b s' (by rw [run_bind, limbOps_run] at hrun; exact hrun)

theorem pure' (a : α) : Grows c (pure a : LM α) := by
  intro s b s' h
  obtain ⟨rfl, rfl⟩ := pure_ok.1 h
  exact ⟨[], Ext.refl _⟩

theorem map' {k : LM α} (f : α → β) (h : Grows c k) : Grows c (f <$> k) := by
  intro s b s' hrun
  have : (f <$> k) c s = (k >>= fun a => pure (f a)) c s := by
    show (do let (a, s1) ← k c s; pure (f a, s1) : Except String _) = _
    rw [run_bind]; cases k c s <;> rfl
  rw [this] at hrun
  exact bind h (fun a => pure' (f a)) s b s' hrun

theorem get' : Grows c (get : LM LSt) := by
  intro s b s' h
  obtain ⟨rfl, rfl⟩ := get_ok.1 h
  exact ⟨[], Ext.refl _⟩

theorem throw' (e : String) : Grows c (throw e : LM α) := by
  intro s b s' h; exact absurd h throw_ok

theorem lfail' (m : String) : Grows c (lfail m : LM α) := by
  intro s b s' h; exact absurd h lfail_ok

theorem emitL' (i : Inst) : Grows c (emitL i) := by
  intro s b s' h
  rw [emitL_run] at h; cases h
  exact ⟨[i], ⟨rfl, Nat.le_refl _, by simp, ⟨[], by simp⟩, id⟩⟩

theorem freshL' (ty : VTy) (nm : String) (mt : Bool) : Grows c (freshL ty nm mt) := by
  intro s b s' h
  cases h
  exact ⟨[], ⟨rfl, Nat.le_succ _, by simp,
    ⟨[{ id := s.next, name := nm, ty := ty, mutable := mt }], by simp⟩, id⟩⟩

theorem needDiv' : Grows c (modify fun s : LSt => { s with needDiv := true } : LM PUnit) := by
  intro s b s' h
  rw [modify_ok] at h; subst h
  exact ⟨[], ⟨rfl, Nat.le_refl _, by simp, ⟨[], by simp⟩, fun _ => rfl⟩⟩

theorem collectL' {k : LM α} (h : Grows c k) : Grows c (collectL k) := by
  intro s b s' hrun
  obtain ⟨r, body⟩ := b
  obtain ⟨s1, h1, rfl, rfl⟩ := collectL_ok.1 hrun
  obtain ⟨cs, e⟩ := h _ r s1 h1
  exact ⟨[], ⟨e.reps, e.le, by simp, e.locals, e.needDiv⟩⟩

theorem mapM' {f : α → LM β} (h : ∀ a, Grows c (f a)) : ∀ l : List α, Grows c (l.mapM f)
  | [] => by simpa using pure' []
  | a :: l => by
    rw [List.mapM_cons]
    exact bind (h a) fun b => bind (mapM' h l) fun bs => pure' _

end Grows

/-- Close a `Grows` goal by the structure of the computation, using the `Grows` lemmas
`ls` for the helpers it calls. -/
local macro "grows" "[" ls:ident,* "]" : tactic => do
  let alts ← ls.getElems.mapM fun l =>
    `(tacticSeq| with_reducible apply $l:ident)
  `(tactic| (repeat (first
    | with_reducible exact Grows.pure' _
    | with_reducible exact Grows.get'
    | with_reducible exact Grows.throw' _
    | with_reducible exact Grows.lfail' _
    | with_reducible exact Grows.emitL' _
    | with_reducible exact Grows.freshL' _ _ _
    | with_reducible exact Grows.needDiv'
    | with_reducible assumption
    | with_reducible apply Grows.read_bind
    | with_reducible apply Grows.limbOps_bind
    | with_reducible apply Grows.bind
    | with_reducible apply Grows.collectL'
    | with_reducible apply Grows.mapM'
    | with_reducible apply Grows.map'
    | (first | fail $[| $alts]*)
    | contradiction
    | dsimp only
    | split
    | with_reducible intro _)))

section
variable {c : Cfg}

theorem Grows.congr {k k' : LM α} (h : ∀ s, k c s = k' c s) (h' : Grows c k') : Grows c k := by
  intro s a s' hr; rw [h] at hr; exact h' s a s' hr

theorem Grows.bn (op : BinOp) (w : W) (a b : Operand) : Grows c (bn op w a b) := by
  unfold Legalize.bn; grows []
theorem Grows.notL (w : W) (a : Operand) : Grows c (notL w a) := by
  unfold Legalize.notL; grows []
theorem Grows.zextL (f t : W) (a : Operand) : Grows c (zextL f t a) := by
  unfold Legalize.zextL; grows []
theorem Grows.truncL (f t : W) (a : Operand) : Grows c (truncL f t a) := by
  unfold Legalize.truncL; grows []
theorem Grows.selL (ty : VTy) (x a b : Operand) : Grows c (selL ty x a b) := by
  unfold Legalize.selL; grows []
theorem Grows.slotL (nm : String) : Grows c (slotL nm) := by
  unfold Legalize.slotL; grows []
theorem Grows.repOf (x : LocalId) : Grows c (repOf x) := by unfold Legalize.repOf; grows []
theorem Grows.catOf (w : W) : Grows c (catOf w) := by unfold Legalize.catOf; grows []
theorem Grows.physOf (w : W) : Grows c (physOf w) := by
  unfold Legalize.physOf; grows [Grows.catOf]
theorem Grows.rd (o : Operand) : Grows c (rd o) := by
  unfold Legalize.rd; grows [Grows.catOf, Grows.repOf]
theorem Grows.rdOne (o : Operand) : Grows c (rdOne o) := by
  unfold Legalize.rdOne; grows [Grows.rd]
theorem Grows.boolToLimb (b : Operand) : Grows c (boolToLimb b) := by
  unfold Legalize.boolToLimb; grows [Grows.zextL]
theorem Grows.band (a b : Operand) : Grows c (band a b) := by
  unfold Legalize.band; grows [Grows.bn]
theorem Grows.bor (a b : Operand) : Grows c (bor a b) := by
  unfold Legalize.bor; grows [Grows.bn]
theorem Grows.cond (o : Operand) : Grows c (cond o) := by
  unfold Legalize.cond; grows [Grows.rd, Grows.bn]
theorem Grows.flatTy (t : VTy) : Grows c (flatTy t) := by
  unfold Legalize.flatTy; grows [Grows.catOf]
theorem Grows.ite2L (x : Operand) {t e : LM (Operand × Operand)} (ht : Grows c t)
    (he : Grows c e) : Grows c (ite2L x t e) := by
  unfold Legalize.ite2L; try dsimp only
  grows [Grows.slotL]

/-- The operations of a limb record only append code. -/
def Grows.Ops (c : Cfg) (o : LimbOps LM Operand Operand) : Prop :=
    (∀ a b, Grows c (o.add a b)) ∧ (∀ a b, Grows c (o.sub a b)) ∧
    (∀ a b, Grows c (o.mul a b)) ∧ (∀ a b, Grows c (o.and a b)) ∧
    (∀ a b, Grows c (o.or a b)) ∧ (∀ a b, Grows c (o.shl a b)) ∧
    (∀ a b, Grows c (o.lshr a b)) ∧ (∀ a b, Grows c (o.eq a b)) ∧
    (∀ a b, Grows c (o.ne a b)) ∧ (∀ a b, Grows c (o.ult a b)) ∧
    (∀ a b, Grows c (o.ule a b)) ∧ (∀ a b, Grows c (o.band a b)) ∧
    (∀ a b, Grows c (o.bor a b)) ∧ (∀ a, Grows c (o.ofBool a)) ∧
    (∀ x t e, Grows c t → Grows c e → Grows c (o.ite2 x t e))

/-- `opsOf c`'s operations. -/
theorem Grows.ops : Grows.Ops c (opsOf c) :=
  ⟨fun _ _ => Grows.bn _ _ _ _, fun _ _ => Grows.bn _ _ _ _, fun _ _ => Grows.bn _ _ _ _,
   fun _ _ => Grows.bn _ _ _ _, fun _ _ => Grows.bn _ _ _ _, fun _ _ => Grows.bn _ _ _ _,
   fun _ _ => Grows.bn _ _ _ _, fun _ _ => Grows.bn _ _ _ _, fun _ _ => Grows.bn _ _ _ _,
   fun _ _ => Grows.bn _ _ _ _, fun _ _ => Grows.bn _ _ _ _, fun _ _ => Grows.band _ _, fun _ _ => Grows.bor _ _,
   fun _ => Grows.boolToLimb _, fun x _ _ ht he => Grows.ite2L x ht he⟩


section
variable {o : LimbOps LM Operand Operand}


theorem Grows.mulhiShort' (h : Grows.Ops c o) (a b : Operand) : Grows c (Limb.mulhiShort o a b) := by
  obtain ⟨hadd, hsub, hmul, hand, hor, hshl, hlshr, heq, hne, hult, hule, hband, hbor, hob, hite⟩ := h
  unfold Limb.mulhiShort; try dsimp only
  grows [hadd, hmul, hand, hlshr]
theorem Grows.mulhiSum' (h : Grows.Ops c o) (a b : Operand) : Grows c (Limb.mulhiSum o a b) := by
  obtain ⟨hadd, hsub, hmul, hand, hor, hshl, hlshr, heq, hne, hult, hule, hband, hbor, hob, hite⟩ := h
  unfold Limb.mulhiSum; try dsimp only
  grows [hadd, hmul, hand, hlshr]
theorem Grows.pairAdd' (h : Grows.Ops c o) (a b : Operand × Operand) :
    Grows c (Limb.pairAdd o a b) := by
  obtain ⟨hadd, hsub, hmul, hand, hor, hshl, hlshr, heq, hne, hult, hule, hband, hbor, hob, hite⟩ := h
  unfold Limb.pairAdd; try dsimp only
  grows [hadd, hult, hob]
theorem Grows.pairSub' (h : Grows.Ops c o) (a b : Operand × Operand) :
    Grows c (Limb.pairSub o a b) := by
  obtain ⟨hadd, hsub, hmul, hand, hor, hshl, hlshr, heq, hne, hult, hule, hband, hbor, hob, hite⟩ := h
  unfold Limb.pairSub; try dsimp only
  grows [hsub, hult, hob]
theorem Grows.pairMul' (h : Grows.Ops c o) {mh : Operand → Operand → LM Operand}
    (hmh : ∀ a b, Grows c (mh a b)) (a b : Operand × Operand) :
    Grows c (Limb.pairMul o mh a b) := by
  obtain ⟨hadd, hsub, hmul, hand, hor, hshl, hlshr, heq, hne, hult, hule, hband, hbor, hob, hite⟩ := h
  unfold Limb.pairMul; try dsimp only
  grows [hadd, hmul, hmh]
theorem Grows.pairLess' (h : Grows.Ops c o) (e : Bool) (a b : Operand × Operand) :
    Grows c (Limb.pairLess o e a b) := by
  obtain ⟨hadd, hsub, hmul, hand, hor, hshl, hlshr, heq, hne, hult, hule, hband, hbor, hob, hite⟩ := h
  unfold Limb.pairLess; try dsimp only
  grows [hult, heq, hule, hband, hbor]
theorem Grows.pairCmp' (h : Grows.Ops c o) (k : Cmp) (a b : Operand × Operand) :
    Grows c (Limb.pairCmp o k a b) := by
  have hl := Grows.pairLess' h
  obtain ⟨hadd, hsub, hmul, hand, hor, hshl, hlshr, heq, hne, hult, hule, hband, hbor, hob, hite⟩ := h
  unfold Limb.pairCmp; try dsimp only
  grows [heq, hne, hband, hbor, hl]
theorem Grows.pairShift' (h : Grows.Ops c o) (left : Bool) (a : Operand × Operand) (n : Operand) :
    Grows c (Limb.pairShift o left a n) := by
  obtain ⟨hadd, hsub, hmul, hand, hor, hshl, hlshr, heq, hne, hult, hule, hband, hbor, hob, hite⟩ := h
  unfold Limb.pairShift; try dsimp only
  grows [heq, hult, hsub, hshl, hlshr, hor, hite]
end

theorem Grows.mulhiLimb (a b : Operand) : Grows c (mulhiLimb a b) := by
  have h1 := Grows.mulhiShort' (Grows.ops (c := c))
  have h2 := Grows.mulhiSum' (Grows.ops (c := c))
  unfold Legalize.mulhiLimb; grows [Grows.bn, h1, h2]
theorem Grows.pairAdd (a b : Pair) : Grows c (pairAdd a b) := by
  have := Grows.pairAdd' (Grows.ops (c := c)); unfold Legalize.pairAdd; grows [this]
theorem Grows.pairSub (a b : Pair) : Grows c (pairSub a b) := by
  have := Grows.pairSub' (Grows.ops (c := c)); unfold Legalize.pairSub; grows [this]
theorem Grows.pairMul (a b : Pair) : Grows c (pairMul a b) := by
  have := Grows.pairMul' (Grows.ops (c := c)) Grows.mulhiLimb; unfold Legalize.pairMul
  grows [this]
theorem Grows.pairMulHi (a b : Pair) : Grows c (pairMulHi a b) := by
  unfold Legalize.pairMulHi; grows [Grows.mulhiLimb, Grows.bn, Grows.boolToLimb]
theorem Grows.pairCmp (op : BinOp) (a b : Pair) : Grows c (pairCmp op a b) := by
  have := Grows.pairCmp' (Grows.ops (c := c)); unfold Legalize.pairCmp; grows [this]
theorem Grows.pairShift (left : Bool) (a : Pair) (n : Operand) : Grows c (pairShift left a n) := by
  have := Grows.pairShift' (Grows.ops (c := c)); unfold Legalize.pairShift; grows [this]
theorem Grows.pairRotl (a : Pair) (k : Operand) : Grows c (pairRotl a k) := by
  unfold Legalize.pairRotl; grows [Grows.bn, Grows.selL, Grows.slotL]
theorem Grows.pairDivMod (a b : Pair) : Grows c (pairDivMod a b) := by
  unfold Legalize.pairDivMod; grows []
theorem Grows.rotSingle (left : Bool) (w p : W) (x k : Operand) :
    Grows c (rotSingle left w p x k) := by
  unfold Legalize.rotSingle; grows [Grows.bn]
theorem Grows.writeOne (d : LocalId) (v : Operand) : Grows c (writeOne d v) := by
  unfold Legalize.writeOne; grows [Grows.repOf]
theorem Grows.writeTwo (d : LocalId) (p : Pair) : Grows c (writeTwo d p) := by
  unfold Legalize.writeTwo; grows [Grows.repOf]
theorem Grows.writeBool (d : LocalId) (b : Operand) : Grows c (writeBool d b) := by
  unfold Legalize.writeBool; grows [Grows.repOf, Grows.boolToLimb]
theorem Grows.legAddr (a : Addr) : Grows c (legAddr a) := by
  unfold Legalize.legAddr; grows [Grows.rd, Grows.truncL]
theorem Grows.countOf (n : Operand) : Grows c (countOf n) := by
  unfold Legalize.countOf; grows [Grows.rd]
theorem Grows.cmpLV (op : BinOp) (w : W) (A B : LV) : Grows c (cmpLV op w A B) := by
  unfold Legalize.cmpLV; grows [Grows.pairCmp, Grows.bn]
theorem Grows.nativeBin (d : LocalId) (op : BinOp) (w : W) (x y : Operand) :
    Grows c (nativeBin d op w x y) := by
  unfold Legalize.nativeBin; grows [Grows.mulhiLimb, Grows.zextL, Grows.bn]
theorem Grows.narrowBin (d : LocalId) (op : BinOp) (w : W) (x y : Operand) :
    Grows c (narrowBin d op w x y) := by
  unfold Legalize.narrowBin; grows [Grows.bn, Grows.rotSingle]
theorem Grows.pairBin (op : BinOp) (a b : Pair) : Grows c (pairBin op a b) := by
  unfold Legalize.pairBin
  grows [Grows.pairAdd, Grows.pairSub, Grows.pairMul, Grows.pairMulHi, Grows.pairDivMod,
    Grows.bn, Grows.pairShift, Grows.pairRotl]
end

section
variable {c : Cfg}
mutual
theorem Grows.legInst : (i : Inst) → Grows c (legInst i)
  | .bin d op w a b => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .not d w a => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .zext d f t a => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .trunc d f t a => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .sext d f t a => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .select d ty x a b => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .mov d a => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .alloca d n al => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .dataAddr d g => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .addr d a => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .load d w a => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .store w a v => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .memcpy d x n => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .memset d x n => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .prim ds p as => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .vload d l n a => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .vstore l n a v => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .assume x o => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .par f x n => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .copyBytes d x n => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .fillBytes d x n => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .call k ds f as => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .trap r k => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .br l => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .brIf x l => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .ret vs => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .halloc d n al => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .hfree x => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .hrealloc d x n => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .arenaEnter d => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .arenaExit a => by
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .block l body => by
    have := Grows.legInsts body
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .loop l body => by
    have := Grows.legInsts body
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .ite x t e => by
    have := Grows.legInsts t; have := Grows.legInsts e
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]
  | .switch x w as d => by
    have := Grows.legArms as; have := Grows.legInsts d
    unfold Legalize.legInst; dsimp only; grows [Grows.rd, Grows.rdOne, Grows.repOf, Grows.catOf, Grows.cond, Grows.cmpLV, Grows.writeBool,
      Grows.writeOne, Grows.writeTwo, Grows.pairBin, Grows.narrowBin, Grows.nativeBin, Grows.zextL,
      Grows.truncL, Grows.legAddr, Grows.countOf, Grows.bn, Grows.selL, Grows.boolToLimb]

theorem Grows.legInsts : (is : List Inst) → Grows c (legInsts is)
  | [] => by unfold Legalize.legInsts; grows []
  | i :: is => by
    have := Grows.legInst i; have := Grows.legInsts is
    unfold Legalize.legInsts; grows []

theorem Grows.legArms : (as : List (List Nat × List Inst)) → Grows c (legArms as)
  | [] => by unfold Legalize.legArms; grows []
  | (ks, b) :: rest => by
    have := Grows.legInsts b; have := Grows.legArms rest
    unfold Legalize.legArms; grows []
end
end

/-! ## Configurations -/

/-- The two configurations of the limb rewrite: wasm (limb `bv 64`, `bv 128` split,
`bv 1/8/16` widened) and the second `w32` pass (limb `bv 32`, `bv 64` split). -/
structure CfgOK (c : Cfg) : Prop where
  boolW : c.boolW = .w32
  shape : (c.limb = .w64 ∧ c.wide = .w128 ∧ c.narrow = [.w1, .w8, .w16] ∧
      c.native = [.w32, .w64]) ∨
    (c.limb = .w32 ∧ c.wide = .w64 ∧ c.narrow = [] ∧ c.native = [.w32])

theorem CfgOK.wide_mod {c : Cfg} (h : CfgOK c) :
    c.wide.modulus = c.limb.modulus * c.limb.modulus := by
  rcases h.shape with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rw [h1, h2] <;> decide

theorem CfgOK.limb_pos {c : Cfg} (h : CfgOK c) : 0 < c.limb.modulus := by
  rcases h.shape with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> decide

theorem catOf_run (w : W) (c : Cfg) (s : LSt) :
    catOf w c s = (if c.narrow.contains w then .ok (.narrow, s)
      else if c.native.contains w then .ok (.native, s)
      else if w == c.wide then .ok (.pair, s)
      else lfail s!"{w} values are not supported on {c.target}" c s) := by
  unfold catOf
  rw [run_bind]
  show (if c.narrow.contains w = true then pure Cat.narrow
      else if c.native.contains w = true then pure Cat.native
      else if (w == c.wide) = true then pure Cat.pair
      else lfail _) c s = _
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · rfl

/-- The category of a width (as `catOf` decides it). -/
def catV (c : Cfg) (w : W) : Option Cat :=
  if c.narrow.contains w then some .narrow
  else if c.native.contains w then some .native
  else if w == c.wide then some .pair else none

theorem catOf_ok {w : W} {c : Cfg} {s s' : LSt} {k : Cat} :
    catOf w c s = .ok (k, s') ↔ catV c w = some k ∧ s' = s := by
  rw [catOf_run]; unfold catV
  split
  · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq]; constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  split
  · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq]; constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  split
  · simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq]; constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · constructor
    · intro h; exact absurd h lfail_ok
    · rintro ⟨h, -⟩; cases h

/-! ## How the locals are represented -/

/-- What the representation `r` of an original local holds when the local is `v`. -/
def RepHolds (L : W) (σ' : State) : Rep → Nat → Prop
  | .one i _, v => σ'.env[i]? = some v
  | .ptr i, v => σ'.env[i]? = some v
  | .two lo hi, v => σ'.env[lo]? = some (v % L.modulus) ∧ σ'.env[hi]? = some (v / L.modulus)
  | .vec i _, v => σ'.env[i]? = some v

/-- What a rewritten operand holds when the original operand is `v`. -/
def LVHolds (L : W) (σ' : State) : LV → Nat → Prop
  | .one x _, v => opnd σ' x = some v
  | .ptr x, v => opnd σ' x = some v
  | .two a b, v => opnd σ' a = some (v % L.modulus) ∧ opnd σ' b = some (v / L.modulus)
  | .vec x _, v => opnd σ' x = some v

/-- The representation `legFunc` gives local `x` of type `t`. -/
def RepFor (c : Cfg) (x : LocalId) : VTy → Rep → Prop
  | .ptr, r => r = .ptr x
  | .bv w, r => match catV c w with
    | some .narrow => r = .one x .w32
    | some .native => r = .one x w
    | some .pair => ∃ hi, r = .two x hi
    | none => False
  | .vec l n, r => r = .vec x (.vec l n)

/-- The shape of a rewritten operand of type `t`. -/
def LVFor (c : Cfg) : VTy → LV → Prop
  | .ptr, A => ∃ x, A = .ptr x
  | .bv w, A => match catV c w with
    | some .narrow => ∃ x, A = .one x .w32
    | some .native => ∃ x, A = .one x w
    | some .pair => ∃ a b, A = .two a b
    | none => False
  | .vec l n, A => ∃ x, A = .vec x (.vec l n)

/-- Every operand of a rewritten operand is an immediate or a local below `K`. -/
def LVBelow (K : Nat) : LV → Prop
  | .one x _ | .ptr x | .vec x _ => OpBelow K x
  | .two a b => OpBelow K a ∧ OpBelow K b

/-- The representation map `legFunc` builds: every local of the function (types `tm`) has
its representation; originals are below `N`; high limbs are in `[N, K)` and belong to one
local each. -/
structure RepsOK (c : Cfg) (tm : Std.HashMap LocalId VTy) (reps : Std.HashMap LocalId Rep)
    (N K : Nat) : Prop where
  typed : ∀ (x : LocalId) t, tm.get? x = some t → ∃ r, reps[x]? = some r ∧ RepFor c x t r
  keys : ∀ (x : LocalId) r, reps[x]? = some r → ∃ t, tm.get? x = some t
  orig : ∀ (x : LocalId) t, tm.get? x = some t → x < N
  hi : ∀ (x lo hi : LocalId), reps[x]? = some (Rep.two lo hi) → N ≤ hi ∧ hi < K
  inj : ∀ (x y lo lo' hi : LocalId), reps[x]? = some (Rep.two lo hi) →
    reps[y]? = some (Rep.two lo' hi) → x = y
  NK : N ≤ K

/-- The original machine state `σ` and the rewritten one `σ'`: every written original local
holds a value of its type, and its representation holds that value. -/
structure Rel (c : Cfg) (tm : Std.HashMap LocalId VTy) (reps : Std.HashMap LocalId Rep)
    (σ σ' : State) : Prop where
  ty : ∀ (x : LocalId) v, σ.env[x]? = some v → TyVal (tm.get? x) v
  rep : ∀ (x : LocalId) v, σ.env[x]? = some v →
    ∃ r, reps[x]? = some r ∧ RepHolds c.limb σ' r v

theorem repOf_run (x : LocalId) (c : Cfg) (s : LSt) :
    repOf x c s = (match s.reps[x]? with
      | some r => .ok (r, s)
      | none => lfail s!"unknown local {x}" c s) := by
  unfold repOf
  rw [run_bind]
  show (match s.reps[x]? with
      | some r => pure r
      | none => lfail s!"unknown local {x}") c s = _
  cases s.reps[x]? <;> rfl

theorem repOf_ok {x : LocalId} {c : Cfg} {s s' : LSt} {r : Rep} :
    repOf x c s = .ok (r, s') ↔ s.reps[x]? = some r ∧ s' = s := by
  rw [repOf_run]
  cases h : s.reps[x]? with
  | none => simp only [reduceCtorEq, false_and, iff_false]; exact lfail_ok
  | some r' =>
    simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq]
    constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem imm_val (σ : State) (w : W) (n : Nat) : opnd σ (imm w n) = some (n % w.modulus) := rfl

theorem catV_pair {c : Cfg} {w : W} (h : catV c w = some .pair) : w = c.wide := by
  unfold catV at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · exact W.eq_of_beq' (by assumption)
  · cases h

theorem rd_spec {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep}
    {N K : Nat} {σ σ' : State} (hc : CfgOK c) (hR : Rel c tm reps σ σ')
    (hRO : RepsOK c tm reps N K) {o : Operand} {t : VTy} {v : Nat} (ho : opnd σ o = some v)
    (ht : OpTy tm o t) {s s' : LSt} {A : LV} (hs : s.reps = reps)
    (hrun : rd o c s = .ok (A, s')) :
    s' = s ∧ LVHolds c.limb σ' A v ∧ LVFor c t A ∧ LVBelow K A := by
  cases o with
  | imm w n =>
    obtain ⟨rfl, hn⟩ := ht
    simp only [opnd, Option.some.injEq] at ho; subst ho
    unfold rd at hrun
    obtain ⟨k, s1, hk, hrun1⟩ := bind_ok.1 hrun
    obtain ⟨hcat, rfl⟩ := catOf_ok.1 hk
    cases k with
    | narrow =>
      obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun1
      exact ⟨rfl, rfl, by simp only [LVFor]; rw [hcat]; exact ⟨_, rfl⟩, trivial⟩
    | native =>
      obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun1
      exact ⟨rfl, rfl, by simp only [LVFor]; rw [hcat]; exact ⟨_, rfl⟩, trivial⟩
    | pair =>
      obtain ⟨c', s2, hc', hrun2⟩ := bind_ok.1 hrun1
      obtain ⟨rfl, rfl⟩ := read_ok.1 hc'
      try dsimp only at hrun2
      obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun2
      have hw := catV_pair hcat
      have hm := hc.wide_mod
      refine ⟨rfl, ⟨imm_val _ _ _, ?_⟩, by simp only [LVFor]; rw [hcat]; exact ⟨_, _, rfl⟩,
        trivial, trivial⟩
      rw [imm_val, Nat.shiftRight_eq_div_pow]
      show some (n / c'.limb.modulus % c'.limb.modulus) = _
      congr 1
      rw [hw, hm] at hn
      exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn)
  | «local» x =>
    simp only [opnd] at ho
    simp only [OpTy] at ht
    obtain ⟨r, hr, hh⟩ := hR.rep x v ho
    obtain ⟨r', hr', hf⟩ := hRO.typed x t ht
    rw [hr] at hr'; cases hr'
    have hx := hRO.orig x t ht
    have hNK := hRO.NK
    unfold rd at hrun
    obtain ⟨r2, s1, h1, hrun1⟩ := bind_ok.1 hrun
    obtain ⟨h1, rfl⟩ := repOf_ok.1 h1
    rw [hs, hr] at h1; cases h1
    cases t with
    | bv w =>
      simp only [RepFor] at hf
      cases hk : catV c w with
      | none => rw [hk] at hf; exact hf.elim
      | some k =>
        rw [hk] at hf
        cases k with
        | narrow =>
          subst hf; obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun1
          exact ⟨rfl, hh, by simp only [LVFor]; rw [hk]; exact ⟨_, rfl⟩,
            (Nat.lt_of_lt_of_le hx hNK : x < K)⟩
        | native =>
          subst hf; obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun1
          exact ⟨rfl, hh, by simp only [LVFor]; rw [hk]; exact ⟨_, rfl⟩,
            (Nat.lt_of_lt_of_le hx hNK : x < K)⟩
        | pair =>
          obtain ⟨hi, rfl⟩ := hf
          obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun1
          have hhi := hRO.hi x x hi hr
          exact ⟨rfl, hh, by simp only [LVFor]; rw [hk]; exact ⟨_, _, rfl⟩,
            (Nat.lt_of_lt_of_le hx hNK : x < K), (hhi.2 : hi < K)⟩
    | ptr =>
      simp only [RepFor] at hf; subst hf
      obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun1
      exact ⟨rfl, hh, ⟨_, rfl⟩, (Nat.lt_of_lt_of_le hx hNK : x < K)⟩
    | vec l n =>
      simp only [RepFor] at hf; subst hf
      obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun1
      exact ⟨rfl, hh, ⟨_, rfl⟩, (Nat.lt_of_lt_of_le hx hNK : x < K)⟩

/-! ## Writing a destination -/

/-- The locals a representation occupies. -/
def repIds : Rep → List LocalId
  | .one i _ | .ptr i | .vec i _ => [i]
  | .two lo hi => [lo, hi]

section Write
variable {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}

/-- The locals of a representation: the original id, and a high limb in `[N, K)`. -/
theorem repIds_spec (hRO : RepsOK c tm reps N K) {x : LocalId} {r : Rep}
    (hr : reps[x]? = some r) :
    x < N ∧ ∀ y ∈ repIds r, y = x ∨ (N ≤ y ∧ y < K ∧ ∃ lo, r = .two lo y) := by
  obtain ⟨t, ht⟩ := hRO.keys x r hr
  obtain ⟨r', hr', hf⟩ := hRO.typed x t ht
  rw [hr] at hr'; cases hr'
  refine ⟨hRO.orig x t ht, ?_⟩
  intro y hy
  cases t with
  | bv w =>
    simp only [RepFor] at hf
    cases hk : catV c w with
    | none => rw [hk] at hf; exact hf.elim
    | some k =>
      rw [hk] at hf
      cases k with
      | narrow => subst hf; simp [repIds] at hy; exact Or.inl hy
      | native => subst hf; simp [repIds] at hy; exact Or.inl hy
      | pair =>
        obtain ⟨hi, rfl⟩ := hf
        have := hRO.hi x x hi hr
        simp only [repIds, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨this.1, this.2, x, rfl⟩
  | ptr => simp only [RepFor] at hf; subst hf; simp [repIds] at hy; exact Or.inl hy
  | vec l n => simp only [RepFor] at hf; subst hf; simp [repIds] at hy; exact Or.inl hy

/-- Distinct originals occupy disjoint locals, all below `K`. -/
theorem repIds_disj (hRO : RepsOK c tm reps N K) {x d : LocalId} {rx r : Rep}
    (hx : reps[x]? = some rx) (hd : reps[d]? = some r) (hne : x ≠ d) :
    ∀ y ∈ repIds rx, y ∉ repIds r ∧ y < K := by
  have NK := hRO.NK
  obtain ⟨hxN, hsx⟩ := repIds_spec hRO hx
  obtain ⟨hdN, hsd⟩ := repIds_spec hRO hd
  intro y hy
  refine ⟨fun hy' => ?_, ?_⟩
  · rcases hsx y hy with e1 | ⟨h1, h2, lo, e1⟩ <;> rcases hsd y hy' with e2 | ⟨h1', h2', lo', e2⟩
    · exact hne (e1.symm.trans e2)
    · have : y < N := e1 ▸ hxN
      exact absurd h1' (Nat.not_le.2 this)
    · have : y < N := e2 ▸ hdN
      exact absurd h1 (Nat.not_le.2 this)
    · subst e1 e2; exact hne (hRO.inj x d lo lo' y hx hd)
  · rcases hsx y hy with e1 | ⟨h1, h2, lo, e1⟩
    · have : y < N := e1 ▸ hxN
      exact Nat.lt_of_lt_of_le this NK
    · exact h2

theorem RepHolds.frame {L : W} {σ1 σ2 : State} {r : Rep} {v : Nat} (h : RepHolds L σ1 r v)
    (hf : ∀ y ∈ repIds r, σ2.env[y]? = σ1.env[y]?) : RepHolds L σ2 r v := by
  cases r <;> simp only [RepHolds, repIds, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h hf ⊢
  · rw [hf]; exact h
  · rw [hf]; exact h
  · rw [hf.1, hf.2]; exact h
  · rw [hf]; exact h

/-- Writing `d := v` in the original and its representation in the rewritten state (and
anything that is not a local below `K` of another original) keeps the relation. -/
theorem Rel.set (hRO : RepsOK c tm reps N K) {σ σ' σ1 : State} (hR : Rel c tm reps σ σ')
    {d : LocalId} {t : VTy} {v : Nat} {r : Rep} (hdt : tm.get? d = some t)
    (hv : TyVal (some t) v) (hr : reps[d]? = some r) (hh : RepHolds c.limb σ1 r v)
    (hfr : ∀ y, y < K → y ∉ repIds r → σ1.env[y]? = σ'.env[y]?) :
    Rel c tm reps (σ.set d v) σ1 where
  ty x u hx := by
    rw [get_set] at hx
    split at hx
    · next he => subst he; cases hx; rw [hdt]; exact hv
    · exact hR.ty x u hx
  rep x u hx := by
    rw [get_set] at hx
    split at hx
    · next he => subst he; cases hx; exact ⟨r, hr, hh⟩
    · next hne =>
      obtain ⟨rx, hrx, hh'⟩ := hR.rep x u hx
      refine ⟨rx, hrx, hh'.frame fun y hy => ?_⟩
      have := repIds_disj hRO hrx hr (fun e => hne e.symm) y hy
      exact hfr y this.2 this.1

end Write

/-! ## One instruction at a time -/

section Steps
variable {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}

/-- The value of an operand of type `t` has that type. -/
theorem opnd_ty {σ σ' : State} (hR : Rel c tm reps σ σ') {o : Operand} {t : VTy} {v : Nat}
    (ho : opnd σ o = some v) (ht : OpTy tm o t) : TyVal (some t) v := by
  cases o with
  | imm w n =>
    obtain ⟨rfl, hn⟩ := ht
    simp only [opnd, Option.some.injEq] at ho; subst ho; exact hn
  | «local» x =>
    simp only [OpTy] at ht; simp only [opnd] at ho
    have := hR.ty x v ho; rwa [ht] at this

theorem cs_of {s s1 : LSt} {cs l : List Inst} (h : Ext s s1 cs)
    (hc : s1.code.toList = s.code.toList ++ l) : cs = l := by
  have := h.code; rw [hc] at this; exact (List.append_cancel_left this).symm

theorem reach_mov1 {call : Oracle} {σ : State} {d : LocalId} {x : Operand} {v : Nat}
    (h : opnd σ x = some v) : Reach call [.mov d x] σ (.next (σ.set d v)) :=
  ⟨2, by simp [exec, h], by simp⟩

theorem reach_mov2 {call : Oracle} {σ : State} {d0 d1 : LocalId} {x0 x1 : Operand}
    {v0 v1 : Nat} (h0 : opnd σ x0 = some v0) (h1 : opnd σ x1 = some v1)
    (hne : x1 ≠ .local d0) :
    Reach call [.mov d0 x0, .mov d1 x1] σ (.next ((σ.set d0 v0).set d1 v1)) := by
  have h1' : opnd (σ.set d0 v0) x1 = some v1 := by rw [opnd_set_ne hne]; exact h1
  exact ⟨3, by simp [exec, h0, h1'], by simp⟩

/-- The high limb a read yields is an immediate or a high limb (at least `N`). -/
theorem rd_hi (hRO : RepsOK c tm reps N K) {o : Operand} {s s' : LSt} {a b : Operand}
    (hs : s.reps = reps) (hrun : rd o c s = .ok (.two a b, s')) : OpAbove N b := by
  cases o with
  | imm w n =>
    unfold rd at hrun
    obtain ⟨k, s1, hk, hrun1⟩ := bind_ok.1 hrun
    cases k with
    | narrow => obtain ⟨h, -⟩ := pure_ok.1 hrun1; cases h
    | native => obtain ⟨h, -⟩ := pure_ok.1 hrun1; cases h
    | pair =>
      obtain ⟨c', s2, hc', hrun2⟩ := bind_ok.1 hrun1
      try dsimp only at hrun2
      obtain ⟨h, -⟩ := pure_ok.1 hrun2; cases h; trivial
  | «local» x =>
    unfold rd at hrun
    obtain ⟨r, s1, h1, hrun1⟩ := bind_ok.1 hrun
    obtain ⟨h1, rfl⟩ := repOf_ok.1 h1
    rw [hs] at h1
    cases r with
    | one i w => obtain ⟨h, -⟩ := pure_ok.1 hrun1; cases h
    | ptr i => obtain ⟨h, -⟩ := pure_ok.1 hrun1; cases h
    | vec i t => obtain ⟨h, -⟩ := pure_ok.1 hrun1; cases h
    | two lo hi =>
      obtain ⟨h, -⟩ := pure_ok.1 hrun1; cases h
      exact (hRO.hi x lo hi h1).1

/-- The representation of a local of type `t` (as `legFunc` builds it). -/
theorem rep_for (hRO : RepsOK c tm reps N K) {d : LocalId} {r : Rep} (hd : reps[d]? = some r) :
    ∃ t, tm.get? d = some t ∧ RepFor c d t r := by
  obtain ⟨t, ht⟩ := hRO.keys d r hd
  obtain ⟨r', hr', hf⟩ := hRO.typed d t ht
  rw [hd] at hr'; cases hr'
  exact ⟨t, ht, hf⟩

/-- A destination's representation: its own id first. -/
theorem rep_lo (hRO : RepsOK c tm reps N K) {d : LocalId} {r : Rep} (hd : reps[d]? = some r) :
    d < N ∧ (∀ i w, r = .one i w → i = d) ∧ (∀ i, r = .ptr i → i = d) ∧
      (∀ lo hi, r = .two lo hi → lo = d ∧ N ≤ hi ∧ hi < K) ∧ (∀ i t, r = .vec i t → i = d) := by
  obtain ⟨hdN, -⟩ := repIds_spec hRO hd
  obtain ⟨t, ht, hf⟩ := rep_for hRO hd
  refine ⟨hdN, ?_, ?_, ?_, ?_⟩
  · rintro i w rfl
    cases t with
    | bv w' =>
      simp only [RepFor] at hf
      split at hf <;> first | (obtain ⟨_, h⟩ := hf; cases h; done) | (obtain ⟨_, h⟩ := hf; cases h; rfl) | (cases hf; done) | (cases hf; rfl) | exact hf.elim
    | ptr => cases hf
    | vec l n => cases hf
  · rintro i rfl
    cases t with
    | bv w' =>
      simp only [RepFor] at hf
      split at hf <;> first | (obtain ⟨_, h⟩ := hf; cases h; done) | (obtain ⟨_, h⟩ := hf; cases h; rfl) | (cases hf; done) | (cases hf; rfl) | exact hf.elim
    | ptr => cases hf; rfl
    | vec l n => cases hf
  · rintro lo hi rfl
    refine ⟨?_, hRO.hi d lo hi hd⟩
    cases t with
    | bv w' =>
      simp only [RepFor] at hf
      split at hf <;> first | (obtain ⟨_, h⟩ := hf; cases h; done) | (obtain ⟨_, h⟩ := hf; cases h; rfl) | (cases hf; done) | (cases hf; rfl) | exact hf.elim
    | ptr => cases hf
    | vec l n => cases hf
  · rintro i t' rfl
    cases t with
    | bv w' =>
      simp only [RepFor] at hf
      split at hf <;> first | (obtain ⟨_, h⟩ := hf; cases h; done) | (obtain ⟨_, h⟩ := hf; cases h; rfl) | (cases hf; done) | (cases hf; rfl) | exact hf.elim
    | ptr => cases hf
    | vec l n => cases hf; rfl

theorem emit_code {i : Inst} {c' : Cfg} {s s1 : LSt} {u : Unit}
    (h : emitL i c' s = .ok (u, s1)) : s1.code.toList = s.code.toList ++ [i] := by
  rw [emitL_run] at h; cases h; simp

theorem emit_st {i : Inst} {c' : Cfg} {s s1 : LSt} {u : Unit}
    (h : emitL i c' s = .ok (u, s1)) : s1 = { s with code := s.code.push i } := by
  rw [emitL_run] at h; cases h; rfl

theorem emit2_code {i j : Inst} {c' : Cfg} {s s1 : LSt} {u : Unit}
    (h : (do emitL i; emitL j : LM Unit) c' s = .ok (u, s1)) :
    s1.code.toList = s.code.toList ++ [i, j] := by
  obtain ⟨u1, s2, h1, h2⟩ := bind_ok.1 h
  rw [emit_code h2, emit_code h1]; simp

theorem step_mov (hc : CfgOK c) (hRO : RepsOK c tm reps N K) {call' : Oracle}
    {dst : LocalId} {src : Operand} {s s1 : LSt} (hs : s.reps = reps)
    (hrun : legInst (.mov dst src) c s = .ok ((), s1)) {cs : List Inst} (hext : Ext s s1 cs)
    {σ σ' : State} (hR : Rel c tm reps σ σ') (hty : ∃ t, OpTy tm src t ∧ tm.get? dst = some t)
    {v : Nat} (hv : opnd σ src = some v) :
    ∃ σ1, Reach call' cs σ' (.next σ1) ∧ Rel c tm reps (σ.set dst v) σ1 := by
  obtain ⟨t, hst, hdt⟩ := hty
  have htv := opnd_ty hR hv hst
  unfold legInst at hrun
  obtain ⟨c', s2, hc', hrun1⟩ := bind_ok.1 hrun
  obtain ⟨rfl, rfl⟩ := read_ok.1 hc'
  obtain ⟨r, s3, hr, hrun2⟩ := bind_ok.1 hrun1
  obtain ⟨hr, rfl⟩ := repOf_ok.1 hr
  obtain ⟨A, s4, hA, hrun3⟩ := bind_ok.1 hrun2
  obtain ⟨rfl, hAh, hAf, hAb⟩ := rd_spec hc hR hRO hv hst hs hA
  rw [hs] at hr
  obtain ⟨hdN, hone, hptr, htwo, hvec⟩ := rep_lo hRO hr
  have hfr1 : ∀ (d : LocalId) (w' : Nat), ∀ y, y < K → y ∉ repIds (Rep.one d .w32) →
      ((σ'.set d w').env[y]? = σ'.env[y]?) := by
    intro d w' y _ hy; simp [repIds] at hy; exact get_set_ne _ _ (Ne.symm hy)
  have bad : ∀ {msg : String} {st : LSt}, ¬ (lfail msg : LM Unit) c' s4 = .ok ((), st) :=
    lfail_ok
  cases r with
  | one d w =>
    cases A with
    | one x p =>
      obtain rfl := hone d w rfl
      rw [cs_of hext (emit_code hrun3)]
      refine ⟨σ'.set d v, reach_mov1 hAh, Rel.set hRO hR hdt htv hr (get_set_self _ _ _) ?_⟩
      intro y _ hy; simp [repIds] at hy; exact get_set_ne _ _ (Ne.symm hy)
    | _ => exact absurd hrun3 bad
  | ptr d =>
    cases A with
    | ptr x =>
      obtain rfl := hptr d rfl
      rw [cs_of hext (emit_code hrun3)]
      refine ⟨σ'.set d v, reach_mov1 hAh, Rel.set hRO hR hdt htv hr (get_set_self _ _ _) ?_⟩
      intro y _ hy; simp [repIds] at hy; exact get_set_ne _ _ (Ne.symm hy)
    | _ => exact absurd hrun3 bad
  | two d0 d1 =>
    cases A with
    | two x0 x1 =>
      obtain ⟨e0, hN1, hK1⟩ := htwo d0 d1 rfl
      have hd0N : d0 < N := e0 ▸ hdN
      subst e0
      have hx1 := rd_hi hRO hs hA
      rw [cs_of hext (emit2_code hrun3)]
      refine ⟨(σ'.set d0 (v % c'.limb.modulus)).set d1 (v / c'.limb.modulus),
        reach_mov2 hAh.1 hAh.2 ?_, Rel.set hRO hR hdt htv hr ⟨?_, get_set_self _ _ _⟩ ?_⟩
      · intro e; rw [e] at hx1; exact absurd hx1 (Nat.not_le.2 hd0N)
      · rw [get_set_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hd0N hN1)).symm, get_set_self]
      · intro y _ hy
        simp only [repIds, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        rw [get_set_ne _ _ (Ne.symm hy.2), get_set_ne _ _ (Ne.symm hy.1)]
    | _ => exact absurd hrun3 bad
  | vec d ty =>
    cases A with
    | vec x ty' =>
      obtain rfl := hvec d ty rfl
      rw [cs_of hext (emit_code hrun3)]
      refine ⟨σ'.set d v, reach_mov1 hAh, Rel.set hRO hR hdt htv hr (get_set_self _ _ _) ?_⟩
      intro y _ hy; simp [repIds] at hy; exact get_set_ne _ _ (Ne.symm hy)
    | _ => exact absurd hrun3 bad

end Steps

/-! ## Runs that respect the rewrite's preconditions -/

/-- The preconditions the rewrite relies on (`Legalize` module doc): a shift at the split
width is by less than the width (the pair shift reads only the low limb of the amount), and a
`udiv` at a widened width has a nonzero divisor (at 32 bits the quotient by zero would be
`2^32 - 1`, not the narrow width's all-ones). Lower guarantees both with its checks. A signed
operation never is at a widened width: `desugarSigned` rewrites every one of them first. -/
def preB (c : Cfg) (σ : State) : Inst → Bool
  | .bin _ op w _ b =>
    if (op == .shl || op == .lshr) && w == c.wide then
      match opnd σ b with
      | some n => decide (n < w.bits)
      | none => true
    else if op == .udiv && c.narrow.contains w then
      match opnd σ b with
      | some n => n != 0
      | none => true
    else !(op.isSigned && c.narrow.contains w)
  | _ => true

/-- `CallSem.exec`, where an instruction whose precondition fails is `err` (not described). -/
def execP (c : Cfg) (call : Oracle) : Nat → List Inst → State → Out
  | 0, _, _ => .err
  | _ + 1, [], σ => .next σ
  | fuel + 1, i :: rest, σ =>
    if preB c σ i = false then .err else
    match i with
    | .bin d op w a b =>
      match opnd σ a, opnd σ b with
      | some x, some y => execP c call fuel rest (σ.set d (Interp.binNat op w x y))
      | _, _ => .err
    | .not d w a =>
      match opnd σ a with
      | some x => execP c call fuel rest (σ.set d (Interp.notNat w x))
      | none => .err
    | .zext d _ _ a =>
      match opnd σ a with
      | some x => execP c call fuel rest (σ.set d x)
      | none => .err
    | .trunc d _ t a =>
      match opnd σ a with
      | some x => execP c call fuel rest (σ.set d (truncNat t x))
      | none => .err
    | .sext d f t a =>
      match opnd σ a with
      | some x => execP c call fuel rest (σ.set d (Interp.sextNat f t x))
      | none => .err
    | .select d _ x a b =>
      match opnd σ x, opnd σ a, opnd σ b with
      | some vc, some va, some vb => execP c call fuel rest (σ.set d (if vc ≠ 0 then va else vb))
      | _, _, _ => .err
    | .mov d a =>
      match opnd σ a with
      | some x => execP c call fuel rest (σ.set d x)
      | none => .err
    | .assume x _ =>
      match opnd σ x with
      | some v => if v ≠ 0 then execP c call fuel rest σ else .err
      | none => .err
    | .ite x t e =>
      match opnd σ x with
      | some v =>
        match execP c call fuel (if v ≠ 0 then t else e) σ with
        | .next σ' => execP c call fuel rest σ'
        | o => o
      | none => .err
    | .block l body =>
      match execP c call fuel body σ with
      | .next σ' => execP c call fuel rest σ'
      | .br l' σ' => if l' = l then execP c call fuel rest σ' else .br l' σ'
      | o => o
    | .loop l body =>
      match execP c call fuel body σ with
      | .next σ' => execP c call fuel rest σ'
      | .br l' σ' => if l' = l then execP c call fuel (i :: rest) σ' else .br l' σ'
      | o => o
    | .br l => .br l σ
    | .brIf x l =>
      match opnd σ x with
      | some v => if v ≠ 0 then .br l σ else execP c call fuel rest σ
      | none => .err
    | .ret vs =>
      match vs.mapM (opnd σ) with
      | some xs => .ret xs σ
      | none => .err
    | .trap r _ => .trap r σ
    | .call .direct ds g args =>
      match args.mapM (opnd σ) with
      | some xs =>
        match call g xs with
        | some (.ret vs) =>
          if vs.length = ds.length then execP c call fuel rest (setMany σ ds vs) else .err
        | some (.trap r) => .trap r σ
        | none => .err
      | none => .err
    | _ => .err

/-- A run that respects the preconditions is a run of `CallSem`. -/
theorem execP_exec (c : Cfg) (call : Oracle) : ∀ (n : Nat) (xs : List Inst) (σ : State),
    execP c call n xs σ ≠ .err → exec call n xs σ = execP c call n xs σ := by
  intro n
  induction n with
  | zero => intro xs σ h; simp [execP] at h
  | succ n ih =>
    intro xs σ h
    cases xs with
    | nil => rfl
    | cons i rest =>
      unfold execP at h ⊢
      by_cases hp : preB c σ i = false
      · rw [ite_eq_left hp] at h; exact absurd rfl h
      rw [ite_eq_right hp] at h ⊢
      cases i with
      | bin d op w a b =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> cases hb : opnd σ b <;> simp only [ha, hb] at h ⊢ <;>
          first | exact absurd rfl h | exact ih _ _ h
      | not d w a =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> simp only [ha] at h ⊢ <;> first | exact absurd rfl h | exact ih _ _ h
      | zext d f t a =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> simp only [ha] at h ⊢ <;> first | exact absurd rfl h | exact ih _ _ h
      | trunc d f t a =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> simp only [ha] at h ⊢ <;> first | exact absurd rfl h | exact ih _ _ h
      | sext d f t a =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> simp only [ha] at h ⊢ <;> first | exact absurd rfl h | exact ih _ _ h
      | mov d a =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> simp only [ha] at h ⊢ <;> first | exact absurd rfl h | exact ih _ _ h
      | select d ty x a b =>
        simp only [exec] at h ⊢
        cases hx : opnd σ x <;> cases ha : opnd σ a <;> cases hb : opnd σ b <;>
          simp only [hx, ha, hb] at h ⊢ <;> first | exact absurd rfl h | exact ih _ _ h
      | assume x o =>
        simp only [exec] at h ⊢
        cases hx : opnd σ x with
        | none => rfl
        | some v =>
          simp only [hx] at h ⊢
          split
          · next hv => simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h; exact ih _ _ h
          · rfl
      | ite x t e =>
        simp only [exec] at h ⊢
        cases hx0 : opnd σ x with
        | none => rfl
        | some v =>
          simp only [hx0] at h ⊢
          have ha : execP c call n (if v ≠ 0 then t else e) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [ih _ _ ha]
          cases hx : execP c call n (if v ≠ 0 then t else e) σ <;> simp only [hx] at h ⊢
          exact ih _ _ h
      | block l body =>
        simp only [exec] at h ⊢
        have ha : execP c call n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [ih _ _ ha]
        cases hx : execP c call n body σ <;> simp only [hx] at h ⊢
        case next σ' => exact ih _ _ h
        case br l' σ' =>
          split
          · next hl => simp only [hl, ↓reduceIte] at h; exact ih _ _ h
          · rfl
      | loop l body =>
        simp only [exec] at h ⊢
        have ha : execP c call n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [ih _ _ ha]
        cases hx : execP c call n body σ <;> simp only [hx] at h ⊢
        case next σ' => exact ih _ _ h
        case br l' σ' =>
          split
          · next hl => simp only [hl, ↓reduceIte] at h; exact ih _ _ h
          · rfl
      | brIf x l =>
        simp only [exec] at h ⊢
        cases hx : opnd σ x with
        | none => rfl
        | some v =>
          simp only [hx] at h ⊢
          split
          · rfl
          · next hv => simp only [hv, ↓reduceIte] at h; exact ih _ _ h
      | ret vs => rfl
      | trap r k => rfl
      | br l => rfl
      | call k ds g args =>
        cases k with
        | extern => rfl
        | direct =>
          simp only [exec] at h ⊢
          cases hv : args.mapM (opnd σ) with
          | none => rfl
          | some xs =>
            simp only [hv] at h ⊢
            cases hr : call g xs with
            | none => rfl
            | some r =>
              simp only [hr] at h ⊢
              cases r with
              | trap r => rfl
              | ret vs =>
                simp only at h ⊢
                split
                · next hl => simp only [hl, ↓reduceIte] at h; exact ih _ _ h
                · rfl
      -- outside `execP`'s fragment (`sim_all` does not describe a switch)
      | switch x w as d => exact absurd rfl h
      | _ => rfl

/-- `CallSem.runF` with `execP`. -/
def runFP (c : Cfg) (call : Oracle) (fuel : Nat) (f : Func) (args : List Nat) : Option Res :=
  if !argsOk f args then none else
  match execP c call fuel f.body (entry f args) with
  | .ret vs _ => some (.ret vs)
  | .trap r _ => some (.trap r)
  | .next _ => if f.results.isEmpty then some (.ret []) else none
  | _ => none

/-- `CallSem.runM` with `execP`: the runs of module `m` that respect the preconditions. -/
def runMP (c : Cfg) : Nat → Module → Oracle
  | 0, _ => fun _ _ => none
  | n + 1, m => fun g args =>
    match m.findFunc? g with
    | some f => runFP c (runMP c n m) n f args
    | none => none

/-- Every run that respects the preconditions is a run of the module. -/
theorem runMP_runM (c : Cfg) : ∀ (n : Nat) (m : Module), OLe (runMP c n m) (runM n m) := by
  intro n
  induction n with
  | zero => intro m g a r h; simp [runMP] at h
  | succ n ih =>
    intro m g a r h
    simp only [runMP, runM] at h ⊢
    cases hf : m.findFunc? g with
    | none => simp [hf] at h
    | some f =>
      simp only [hf] at h ⊢
      unfold runFP at h; unfold runF
      split at h
      · cases h
      · next hok =>
        simp only [hok, Bool.false_eq_true, ↓reduceIte]
        have hne : execP c (runMP c n m) n f.body (entry f a) ≠ .err := by
          intro he; rw [he] at h; simp at h
        have e1 := execP_exec c (runMP c n m) n f.body (entry f a) hne
        have hne' : exec (runMP c n m) n f.body (entry f a) ≠ .err := by rw [e1]; exact hne
        have e2 := exec_mono (ih m) n 0 f.body (entry f a) hne'
        simp only [Nat.add_zero] at e2
        rw [e2, e1]; exact h

/-! ## Structured control in `CallSem` -/

section Control
variable {call : Oracle}

theorem exec_mono' {n n' : Nat} {xs : List Inst} {σ : State} {o : Out}
    (h : exec call n xs σ = o) (ho : o ≠ .err) (hle : n ≤ n') : exec call n' xs σ = o := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [exec_mono (OLe.refl call) n k xs σ (by rw [h]; exact ho), h]

/-- How a block ends, from how its body ends. -/
def blockK (l : String) (rest : List Inst) (o : Out) : Out → Prop
  | .next σ1 => Reach call rest σ1 o
  | .br l' σ1 => if l' = l then Reach call rest σ1 o else o = .br l' σ1
  | .err => False
  | r => o = r

theorem reach_block {l : String} {b rest : List Inst} {σ : State} {r o : Out}
    (hb : Reach call b σ r) (hk : blockK (call := call) l rest o r) :
    Reach call (.block l b :: rest) σ o := by
  obtain ⟨N, hN, hr⟩ := hb
  cases r with
  | err => exact absurd rfl hr
  | next σ1 =>
    obtain ⟨M, hM, ho⟩ := (hk : Reach call rest σ1 o)
    refine ⟨N + M + 1, ?_, ho⟩
    simp only [exec]
    rw [exec_mono' hN hr (by omega)]
    exact exec_mono' hM ho (by omega)
  | br l' σ1 =>
    simp only [blockK] at hk
    split at hk
    · next hl =>
      obtain ⟨M, hM, ho⟩ := hk
      refine ⟨N + M + 1, ?_, ho⟩
      simp only [exec]
      rw [exec_mono' hN hr (by omega)]
      simp only [hl, ↓reduceIte]
      exact exec_mono' hM ho (by omega)
    · next hl =>
      subst hk
      refine ⟨N + 1, ?_, by simp⟩
      simp only [exec]; rw [hN]; simp [hl]
  | ret vs σ1 =>
    simp only [blockK] at hk; subst hk
    exact ⟨N + 1, by simp only [exec]; rw [hN], by simp⟩
  | trap r σ1 =>
    simp only [blockK] at hk; subst hk
    exact ⟨N + 1, by simp only [exec]; rw [hN], by simp⟩

/-- How a loop's iteration ends: on to the rest, round again, or out. -/
def loopK (l : String) (b rest : List Inst) (o : Out) : Out → Prop
  | .next σ1 => Reach call rest σ1 o
  | .br l' σ1 => if l' = l then Reach call (.loop l b :: rest) σ1 o else o = .br l' σ1
  | .err => False
  | r => o = r

theorem reach_loop {l : String} {b rest : List Inst} {σ : State} {r o : Out}
    (hb : Reach call b σ r) (hk : loopK (call := call) l b rest o r) :
    Reach call (.loop l b :: rest) σ o := by
  obtain ⟨N, hN, hr⟩ := hb
  cases r with
  | err => exact absurd rfl hr
  | next σ1 =>
    obtain ⟨M, hM, ho⟩ := (hk : Reach call rest σ1 o)
    refine ⟨N + M + 1, ?_, ho⟩
    simp only [exec]
    rw [exec_mono' hN hr (by omega)]
    exact exec_mono' hM ho (by omega)
  | br l' σ1 =>
    simp only [loopK] at hk
    split at hk
    · next hl =>
      obtain ⟨M, hM, ho⟩ := hk
      refine ⟨N + M + 1, ?_, ho⟩
      simp only [exec]
      rw [exec_mono' hN hr (by omega)]
      simp only [hl, ↓reduceIte]
      exact exec_mono' hM ho (by omega)
    · next hl =>
      subst hk
      refine ⟨N + 1, ?_, by simp⟩
      simp only [exec]; rw [hN]; simp [hl]
  | ret vs σ1 =>
    simp only [loopK] at hk; subst hk
    exact ⟨N + 1, by simp only [exec]; rw [hN], by simp⟩
  | trap r σ1 =>
    simp only [loopK] at hk; subst hk
    exact ⟨N + 1, by simp only [exec]; rw [hN], by simp⟩

/-- How an arm of an `ite` ends. -/
def armK (rest : List Inst) (o : Out) : Out → Prop
  | .next σ1 => Reach call rest σ1 o
  | .err => False
  | r => o = r

theorem reach_ite_rest {x : Operand} {t e rest : List Inst} {σ : State} {v : Nat} {r o : Out}
    (hx : opnd σ x = some v) (ha : Reach call (if v ≠ 0 then t else e) σ r)
    (hk : armK (call := call) rest o r) : Reach call (.ite x t e :: rest) σ o := by
  obtain ⟨N, hN, hr⟩ := ha
  cases r with
  | err => exact absurd rfl hr
  | next σ1 =>
    obtain ⟨M, hM, ho⟩ := (hk : Reach call rest σ1 o)
    refine ⟨N + M + 1, ?_, ho⟩
    simp only [exec, hx]
    rw [exec_mono' hN hr (by omega)]
    exact exec_mono' hM ho (by omega)
  | br l σ1 =>
    simp only [armK] at hk; subst hk
    exact ⟨N + 1, by simp only [exec, hx]; rw [hN], by simp⟩
  | ret vs σ1 =>
    simp only [armK] at hk; subst hk
    exact ⟨N + 1, by simp only [exec, hx]; rw [hN], by simp⟩
  | trap r σ1 =>
    simp only [armK] at hk; subst hk
    exact ⟨N + 1, by simp only [exec, hx]; rw [hN], by simp⟩

end Control

/-! ## Typing with calls, flattened values, outcomes -/

/-- The parameter and result types of every function of the original module. -/
abbrev Sig := String → Option (List VTy × List VTy)

/-- Operands typed one by one. -/
def OpsTy (tm : Std.HashMap LocalId VTy) : List Operand → List VTy → Prop
  | [], [] => True
  | o :: os, t :: ts => OpTy tm o t ∧ OpsTy tm os ts
  | _, _ => False

/-- Destinations typed one by one. -/
def DstsTy (tm : Std.HashMap LocalId VTy) : List LocalId → List VTy → Prop
  | [], [] => True
  | d :: ds, t :: ts => tm.get? d = some t ∧ DstsTy tm ds ts
  | _, _ => False

/-- Values of the given types, one by one. -/
def ValsTy : List VTy → List Nat → Prop
  | [], [] => True
  | t :: ts, v :: vs => TyVal (some t) v ∧ ValsTy ts vs
  | _, _ => False

/-- `FlowSem.InstTy`, and a direct call agrees with the callee's signature. -/
def InstTyC (sig : Sig) (tm : Std.HashMap LocalId VTy) (results : List VTy) : Inst → Prop
  | .call .direct ds g args => ∃ ps rs, sig g = some (ps, rs) ∧ OpsTy tm args ps ∧ DstsTy tm ds rs
  | .ret vs => OpsTy tm vs results
  | .assume x _ => ∃ w, OpTy tm x (.bv w)
  | .brIf x _ => ∃ w, OpTy tm x (.bv w)
  | i => InstTy tm results i

/-- Every instruction of `xs`, at any depth, is typed. -/
def AllTyC (sig : Sig) (tm : Std.HashMap LocalId VTy) (results : List VTy) : List Inst → Prop
  | [] => True
  | i :: rest => InstTyC sig tm results i ∧ AllTyC sig tm results rest ∧
      match i with
      | .block _ b | .loop _ b => AllTyC sig tm results b
      | .ite _ t e => AllTyC sig tm results t ∧ AllTyC sig tm results e
      | _ => True

/-- A value of type `t` as the rewritten values: two limbs at the split width. -/
def flatV (c : Cfg) : VTy → Nat → List Nat
  | .bv w, v => match catV c w with
    | some .pair => [v % c.limb.modulus, v / c.limb.modulus]
    | _ => [v]
  | _, v => [v]

def flatVals (c : Cfg) : List VTy → List Nat → List Nat
  | t :: ts, v :: vs => flatV c t v ++ flatVals c ts vs
  | _, _ => []

def flatRes (c : Cfg) (rs : List VTy) : Res → Res
  | .ret vs => .ret (flatVals c rs vs)
  | .trap r => .trap r

/-- A call's outcome, typed. -/
def ResTy (rs : List VTy) : Res → Prop
  | .ret vs => ValsTy rs vs
  | .trap _ => True

/-- An original outcome and a rewritten one correspond. -/
def OutRel (c : Cfg) (tm : Std.HashMap LocalId VTy) (reps : Std.HashMap LocalId Rep)
    (results : List VTy) : Out → Out → Prop
  | .next σ, .next σ' => Rel c tm reps σ σ'
  | .br l σ, .br l' σ' => l = l' ∧ Rel c tm reps σ σ'
  | .ret vs _, .ret vs' _ => vs' = flatVals c results vs ∧ ValsTy results vs
  | .trap r _, .trap r' _ => r = r'
  | _, _ => False

/-- The rewritten callee answers every typed call as the original callee does, flattened, and
the original's results are typed. -/
def CallRel (c : Cfg) (sig : Sig) (call call' : Oracle) : Prop :=
  ∀ g ps rs xs r, sig g = some (ps, rs) → ValsTy ps xs → call g xs = some r →
    call' g (flatVals c ps xs) = some (flatRes c rs r) ∧ ResTy rs r

section Cond
variable {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}

/-- Writing only locals at or above `K` (fresh temps) keeps the relation. -/
theorem Rel.agree (hRO : RepsOK c tm reps N K) {σ σ' σ1 : State} (hR : Rel c tm reps σ σ')
    {lo hi : Nat} (ha : Agree lo hi σ' σ1) (hK : K ≤ lo) : Rel c tm reps σ σ1 where
  ty := hR.ty
  rep x v hx := by
    obtain ⟨r, hr, hh⟩ := hR.rep x v hx
    refine ⟨r, hr, hh.frame fun y hy => ha y (Or.inl ?_)⟩
    obtain ⟨hxN, hs⟩ := repIds_spec hRO hr
    have NK := hRO.NK
    rcases hs y hy with e | ⟨_, h2, _⟩
    · exact Nat.lt_of_lt_of_le (e ▸ hxN) (Nat.le_trans NK hK)
    · exact Nat.lt_of_lt_of_le h2 hK

theorem opnd_set_local (σ : State) (d v : Nat) : opnd (σ.set d v) (.local d) = some v :=
  get_set_self σ d v

theorem opnd_imm (σ : State) (w : W) (n : Nat) : opnd σ (.imm w n) = some n := rfl

theorem decide_ne_toNat (v : Nat) : (decide (v ≠ 0)).toNat ≠ 0 ↔ v ≠ 0 := by
  by_cases h : v = 0 <;> simp [h]

theorem split_ne_zero (m v : Nat) (_hm : 0 < m) : (v % m ||| v / m) ≠ 0 ↔ v ≠ 0 := by
  rw [Ne, Nat.or_eq_zero_iff]
  constructor
  · intro h hv; subst hv; simp at h
  · rintro hv ⟨h1, h2⟩
    have := Nat.div_add_mod v m
    rw [h1, h2] at this; omega

theorem cond_spec (hc : CfgOK c) (hRO : RepsOK c tm reps N K) {σ σ' : State}
    (hR : Rel c tm reps σ σ') {o : Operand} {t : VTy} {v : Nat} (ho : opnd σ o = some v)
    (ht : OpTy tm o t) {s s1 : LSt} {r : Operand} (hs : s.reps = reps)
    (hrun : Legalize.cond o c s = .ok (r, s1)) :
    ∃ cs, Ext s s1 cs ∧ ∀ call, ∃ σ1 u, Reach call cs σ' (.next σ1) ∧
      Agree s.next s1.next σ' σ1 ∧ opnd σ1 r = some u ∧ (u ≠ 0 ↔ v ≠ 0) := by
  unfold Legalize.cond at hrun
  obtain ⟨c', s2, hc', hrun1⟩ := bind_ok.1 hrun
  obtain ⟨e1, e2⟩ := read_ok.1 hc'
  subst c' s2
  obtain ⟨A, s3, hA, hrun2⟩ := bind_ok.1 hrun1
  obtain ⟨e3, hAh, hAf, hAb⟩ := rd_spec hc hR hRO ho ht hs hA
  subst s3
  cases A with
  | one x w =>
    simp only [LVHolds] at hAh
    simp only at hrun2
    split at hrun2
    · obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun2
      exact ⟨[], Ext.refl _, fun call => ⟨σ', v, reach_nil, Agree.refl _ _ _, hAh, Iff.rfl⟩⟩
    · rw [bn_run] at hrun2; cases hrun2
      refine ⟨_, Ext.push1 _ _ _, fun call => ⟨σ'.set s.next (Interp.binNat .ne w v 0),
        Interp.binNat .ne w v 0, ⟨2, by simp only [exec, hAh, opnd_imm], by simp⟩,
        Agree.set _ (Nat.le_refl _) (by simp [push1]), opnd_set_local _ _ _, ?_⟩⟩
      simp only [Interp.binNat]; exact decide_ne_toNat v
  | two a b =>
    simp only [LVHolds] at hAh
    simp only at hrun2
    obtain ⟨t1, s4, h4, hrun3⟩ := bind_ok.1 hrun2
    rw [bn_run] at h4; cases h4
    rw [bn_run] at hrun3; cases hrun3
    have hm := hc.limb_pos
    refine ⟨[.bin s.next .or c.limb a b, .bin (s.next + 1) .ne c.limb (.local s.next)
        (.imm c.limb 0)], ⟨rfl, by simp only [push1]; omega, by simp [push1],
        ⟨[tmpL s.next (if BinOp.or.isComparison = true then VTy.bv c.boolW else VTy.bv c.limb),
          tmpL (s.next + 1) (if BinOp.ne.isComparison = true then VTy.bv c.boolW
            else VTy.bv c.limb)], by simp [push1]⟩, id⟩,
      fun call => ⟨(σ'.set s.next (Interp.binNat .or c.limb (v % c.limb.modulus)
          (v / c.limb.modulus))).set (s.next + 1) (Interp.binNat .ne c.limb
          (Interp.binNat .or c.limb (v % c.limb.modulus) (v / c.limb.modulus)) 0),
        Interp.binNat .ne c.limb
          (Interp.binNat .or c.limb (v % c.limb.modulus) (v / c.limb.modulus)) 0,
        ⟨3, by simp only [exec, hAh.1, hAh.2, opnd_imm, opnd_set_local], by simp⟩, ?_,
        opnd_set_local _ _ _, ?_⟩⟩
    · intro y hy
      simp only [push1] at hy
      rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega)]
    · have key := split_ne_zero c.limb.modulus v hm
      simp only [Interp.binNat]
      constructor
      · intro h1; apply key.1; intro h2; simp [h2] at h1
      · intro h1; have h3 := key.2 h1; simp [h3]
  | ptr x => simp only at hrun2; exact absurd hrun2 lfail_ok
  | vec x ty => simp only at hrun2; exact absurd hrun2 lfail_ok

end Cond

/-! ## The main simulation -/

section Main
variable {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}

/-- The instructions that write one destination and fall through. -/
def Simple : Inst → Prop
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .mov .. => True
  | _ => False

/-- What a simple instruction writes, as `CallSem.exec` computes it. -/
def stepVal (σ : State) : Inst → Option (LocalId × Nat)
  | .bin d op w a b =>
    match opnd σ a, opnd σ b with
    | some x, some y => some (d, Interp.binNat op w x y)
    | _, _ => none
  | .not d w a => (opnd σ a).map fun x => (d, Interp.notNat w x)
  | .zext d _ _ a => (opnd σ a).map fun x => (d, x)
  | .trunc d _ t a => (opnd σ a).map fun x => (d, truncNat t x)
  | .sext d f t a => (opnd σ a).map fun x => (d, Interp.sextNat f t x)
  | .select d _ x a b =>
    match opnd σ x, opnd σ a, opnd σ b with
    | some vc, some va, some vb => some (d, if vc ≠ 0 then va else vb)
    | _, _, _ => none
  | .mov d a => (opnd σ a).map fun x => (d, x)
  | _ => none

theorem execP_simple {call : Oracle} {n : Nat} {i : Inst} {rest : List Inst} {σ : State}
    (hi : Simple i) (hp : preB c σ i = true) :
    execP c call (n + 1) (i :: rest) σ = match stepVal σ i with
      | some (d, v) => execP c call n rest (σ.set d v)
      | none => .err := by
  conv => lhs; unfold execP
  rw [ite_eq_right (by rw [hp]; decide)]
  cases i <;> simp only [Simple] at hi
  case bin d op w a b =>
    simp only [stepVal]; cases opnd σ a <;> cases opnd σ b <;> rfl
  case not d w a => simp only [stepVal]; cases opnd σ a <;> rfl
  case zext d f t a => simp only [stepVal]; cases opnd σ a <;> rfl
  case trunc d f t a => simp only [stepVal]; cases opnd σ a <;> rfl
  case sext d f t a => simp only [stepVal]; cases opnd σ a <;> rfl
  case select d ty x a b =>
    simp only [stepVal]; cases opnd σ x <;> cases opnd σ a <;> cases opnd σ b <;> rfl
  case mov d a => simp only [stepVal]; cases opnd σ a <;> rfl

/-- The rewrite of a simple instruction simulates it (proved per instruction). -/
def StepOK (c : Cfg) (tm : Std.HashMap LocalId VTy) (reps : Std.HashMap LocalId Rep) (K : Nat)
    (results : List VTy) (call' : Oracle) (i : Inst) : Prop :=
  ∀ s s1 cs σ σ' d v, s.reps = reps → K ≤ s.next → legInst i c s = .ok ((), s1) →
    Ext s s1 cs → Rel c tm reps σ σ' → InstTy tm results i → preB c σ i = true →
    stepVal σ i = some (d, v) →
    ∃ σ1, Reach call' cs σ' (.next σ1) ∧ Rel c tm reps (σ.set d v) σ1

/-- The simulation at fuel `n`. -/
def SimAt (c : Cfg) (tm : Std.HashMap LocalId VTy) (reps : Std.HashMap LocalId Rep) (K : Nat)
    (sig : Sig) (results : List VTy) (call call' : Oracle) (n : Nat) : Prop :=
  ∀ xs σ o, execP c call n xs σ = o → o ≠ .err → AllTyC sig tm results xs →
    ∀ s s1 cs σ', s.reps = reps → K ≤ s.next → legInsts xs c s = .ok ((), s1) →
      Ext s s1 cs → Rel c tm reps σ σ' → ∃ o', Reach call' cs σ' o' ∧ OutRel c tm reps results o o'

theorem ext_code_eq {s s1 : LSt} {cs cs' : List Inst} (h : Ext s s1 cs) (h' : Ext s s1 cs') :
    cs = cs' := by
  have := h.code; rw [h'.code] at this; exact (List.append_cancel_left this).symm

/-- The code of `i :: rest`: that of `i`, then that of `rest`. -/
theorem legInsts_cons {i : Inst} {rest : List Inst} {s s1 : LSt} {cs : List Inst}
    (hrun : legInsts (i :: rest) c s = .ok ((), s1)) (hext : Ext s s1 cs) :
    ∃ s2 cs1 cs2, legInst i c s = .ok ((), s2) ∧ legInsts rest c s2 = .ok ((), s1) ∧
      Ext s s2 cs1 ∧ Ext s2 s1 cs2 ∧ cs = cs1 ++ cs2 := by
  unfold legInsts at hrun
  obtain ⟨u, s2, h1, h2⟩ := bind_ok.1 hrun
  obtain ⟨cs1, e1⟩ := Grows.legInst (c := c) i s u s2 h1
  obtain ⟨cs2, e2⟩ := Grows.legInsts (c := c) rest s2 () s1 h2
  exact ⟨s2, cs1, cs2, h1, h2, e1, e2, ext_code_eq hext (e1.trans e2)⟩

end Main

section Many
variable {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}

theorem lv_flat {σ' : State} {A : LV} {t : VTy} {v : Nat} (hh : LVHolds c.limb σ' A v)
    (hf : LVFor c t A) : A.flat.mapM (opnd σ') = some (flatV c t v) := by
  cases t with
  | bv w =>
    simp only [LVFor] at hf
    cases hk : catV c w with
    | none => rw [hk] at hf; exact hf.elim
    | some k =>
      rw [hk] at hf
      cases k <;> simp only [flatV, hk]
      · obtain ⟨x, rfl⟩ := hf; simp only [LVHolds] at hh; simp [LV.flat, hh]
      · obtain ⟨x, rfl⟩ := hf; simp only [LVHolds] at hh; simp [LV.flat, hh]
      · obtain ⟨a, b, rfl⟩ := hf; simp only [LVHolds] at hh; simp [LV.flat, hh.1, hh.2]
  | ptr => obtain ⟨x, rfl⟩ := hf; simp only [LVHolds] at hh; simp [LV.flat, flatV, hh]
  | vec l n => obtain ⟨x, rfl⟩ := hf; simp only [LVHolds] at hh; simp [LV.flat, flatV, hh]

theorem mapM_opnd_append {σ : State} {l1 l2 : List Operand} {x1 x2 : List Nat}
    (h1 : l1.mapM (opnd σ) = some x1) (h2 : l2.mapM (opnd σ) = some x2) :
    (l1 ++ l2).mapM (opnd σ) = some (x1 ++ x2) := by
  rw [List.mapM_append, h1, h2]; rfl

/-- Reading operands and flattening them (`ret`, call arguments). -/
theorem rds_spec (hc : CfgOK c) (hRO : RepsOK c tm reps N K) {σ σ' : State}
    (hR : Rel c tm reps σ σ') {s : LSt} (hs : s.reps = reps) :
    ∀ (vs : List Operand) (ts : List VTy) (xs : List Nat) (ls : List (List Operand)) (s' : LSt),
      OpsTy tm vs ts → vs.mapM (opnd σ) = some xs →
      (vs.mapM (fun v => do pure (← rd v).flat) : LM (List (List Operand))) c s = .ok (ls, s') →
      s' = s ∧ ls.flatten.mapM (opnd σ') = some (flatVals c ts xs) ∧ ValsTy ts xs
  | [], ts, xs, ls, s', hty, hx, hrun => by
    cases ts with
    | cons _ _ => exact hty.elim
    | nil =>
      simp only [List.mapM_nil] at hx hrun
      cases hx
      obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun
      exact ⟨rfl, rfl, trivial⟩
  | v :: vs, ts, xs, ls, s', hty, hx, hrun => by
    cases ts with
    | nil => exact hty.elim
    | cons t ts =>
      obtain ⟨ht, hts⟩ := hty
      rw [List.mapM_cons] at hx hrun
      cases hv : opnd σ v with
      | none => rw [hv] at hx; cases hx
      | some x =>
        rw [hv] at hx
        cases hvs : vs.mapM (opnd σ) with
        | none => rw [hvs] at hx; cases hx
        | some xs' =>
          rw [hvs] at hx; cases hx
          obtain ⟨l1, s2, h1, h2⟩ := bind_ok.1 hrun
          obtain ⟨A, s3, hA, h3⟩ := bind_ok.1 h1
          obtain ⟨e3, hAh, hAf, -⟩ := rd_spec hc hR hRO hv ht hs hA
          subst s3
          obtain ⟨rfl, rfl⟩ := pure_ok.1 h3
          obtain ⟨l2, s4, h4, h5⟩ := bind_ok.1 h2
          obtain ⟨rfl, hl2, hty2⟩ := rds_spec hc hRO hR hs vs ts xs' l2 s4 hts hvs h4
          obtain ⟨rfl, rfl⟩ := pure_ok.1 h5
          refine ⟨rfl, ?_, ⟨opnd_ty hR hv ht, hty2⟩⟩
          simp only [List.flatten_cons, flatVals]
          exact mapM_opnd_append (lv_flat hAh hAf) hl2

/-- The representations of destinations, in order. -/
def RepsOf (reps : Std.HashMap LocalId Rep) : List LocalId → List Rep → Prop
  | [], [] => True
  | d :: ds, r :: rs => reps[d]? = some r ∧ RepsOf reps ds rs
  | _, _ => False

theorem dsts_spec {s : LSt} (hs : s.reps = reps) :
    ∀ (ds : List LocalId) (ls : List (List LocalId)) (s' : LSt),
      (ds.mapM (fun d => do pure (← repOf d).flat) : LM (List (List LocalId))) c s = .ok (ls, s') →
      s' = s ∧ ∃ rs, RepsOf reps ds rs ∧ ls = rs.map Rep.flat
  | [], ls, s', hrun => by
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun
    exact ⟨rfl, [], trivial, rfl⟩
  | d :: ds, ls, s', hrun => by
    rw [List.mapM_cons] at hrun
    obtain ⟨l1, s2, h1, h2⟩ := bind_ok.1 hrun
    obtain ⟨r, s3, hr, h3⟩ := bind_ok.1 h1
    obtain ⟨hr, rfl⟩ := repOf_ok.1 hr
    obtain ⟨rfl, rfl⟩ := pure_ok.1 h3
    obtain ⟨l2, s4, h4, h5⟩ := bind_ok.1 h2
    obtain ⟨rfl, rs, hrs, rfl⟩ := dsts_spec hs ds l2 s4 h4
    obtain ⟨rfl, rfl⟩ := pure_ok.1 h5
    rw [hs] at hr
    exact ⟨rfl, r :: rs, ⟨hr, hrs⟩, rfl⟩

theorem setMany_append (σ : State) :
    ∀ (a b : List LocalId) (x y : List Nat), a.length = x.length →
      setMany σ (a ++ b) (x ++ y) = setMany (setMany σ a x) b y
  | [], b, [], y, _ => rfl
  | d :: a, b, v :: x, y, h => by
    simp only [List.cons_append, setMany]
    exact setMany_append _ a b x y (by simpa using h)
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

/-- The locals a representation occupies, and the values a value of type `t` takes there. -/
theorem rep_flat (hRO : RepsOK c tm reps N K) {d : LocalId} {r : Rep} {t : VTy}
    (hr : reps[d]? = some r) (hdt : tm.get? d = some t) (σ' : State) (v : Nat) :
    r.flat.length = (flatV c t v).length ∧
      RepHolds c.limb (setMany σ' r.flat (flatV c t v)) r v ∧
      ∀ y, y ∉ repIds r → (setMany σ' r.flat (flatV c t v)).env[y]? = σ'.env[y]? := by
  obtain ⟨r', hr', hf⟩ := hRO.typed d t hdt
  rw [hr] at hr'; cases hr'
  have hlo := rep_lo hRO hr
  cases t with
  | bv w =>
    simp only [RepFor] at hf
    cases hk : catV c w with
    | none => rw [hk] at hf; exact hf.elim
    | some k =>
      rw [hk] at hf
      cases k with
      | narrow =>
        subst hf
        simp only [Rep.flat, flatV, hk, setMany, RepHolds, repIds, List.mem_singleton]
        exact ⟨rfl, get_set_self _ _ _, fun y hy => get_set_ne _ _ (Ne.symm hy)⟩
      | native =>
        subst hf
        simp only [Rep.flat, flatV, hk, setMany, RepHolds, repIds, List.mem_singleton]
        exact ⟨rfl, get_set_self _ _ _, fun y hy => get_set_ne _ _ (Ne.symm hy)⟩
      | pair =>
        obtain ⟨hi, rfl⟩ := hf
        obtain ⟨-, hN, -⟩ := hlo.2.2.2.1 d hi rfl
        have hdN := hlo.1
        simp only [Rep.flat, flatV, hk, setMany, RepHolds, repIds, List.mem_cons,
          List.not_mem_nil, or_false, not_or]
        refine ⟨rfl, ⟨?_, get_set_self _ _ _⟩, fun y hy => ?_⟩
        · rw [get_set_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hdN hN)), get_set_self]
        · rw [get_set_ne _ _ (Ne.symm hy.2), get_set_ne _ _ (Ne.symm hy.1)]
  | ptr =>
    simp only [RepFor] at hf; subst hf
    simp only [Rep.flat, flatV, setMany, RepHolds, repIds, List.mem_singleton]
    exact ⟨rfl, get_set_self _ _ _, fun y hy => get_set_ne _ _ (Ne.symm hy)⟩
  | vec l n =>
    simp only [RepFor] at hf; subst hf
    simp only [Rep.flat, flatV, setMany, RepHolds, repIds, List.mem_singleton]
    exact ⟨rfl, get_set_self _ _ _, fun y hy => get_set_ne _ _ (Ne.symm hy)⟩

/-- Writing the results of a call. -/
theorem rel_setMany (hRO : RepsOK c tm reps N K) :
    ∀ (ds : List LocalId) (ts : List VTy) (vs : List Nat) (rs : List Rep) (σ σ' : State),
      Rel c tm reps σ σ' → DstsTy tm ds ts → ValsTy ts vs → RepsOf reps ds rs →
      Rel c tm reps (setMany σ ds vs) (setMany σ' (rs.map Rep.flat).flatten (flatVals c ts vs))
  | [], ts, vs, rs, σ, σ', hR, hd, hv, hr => by
    cases rs with
    | cons _ _ => exact hr.elim
    | nil => cases ts <;> cases vs <;> simp_all [setMany, flatVals, DstsTy]
  | d :: ds, ts, vs, rs, σ, σ', hR, hd, hv, hr => by
    cases ts with
    | nil => exact hd.elim
    | cons t ts =>
    cases vs with
    | nil => exact hv.elim
    | cons v vs =>
    cases rs with
    | nil => exact hr.elim
    | cons r rs =>
    obtain ⟨hdt, hds⟩ := hd
    obtain ⟨htv, hvs⟩ := hv
    obtain ⟨hrr, hrs⟩ := hr
    obtain ⟨hlen, hh, hfr⟩ := rep_flat hRO hrr hdt σ' v
    simp only [setMany, List.map_cons, List.flatten_cons, flatVals]
    rw [setMany_append _ _ _ _ _ hlen]
    exact rel_setMany hRO ds ts vs rs _ _
      (Rel.set hRO hR hdt htv hrr hh fun y _ hy => hfr y hy) hds hvs hrs

end Many

section Succ
variable {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}
  {sig : Sig} {results : List VTy} {call call' : Oracle}

theorem emit_ext {i : Inst} {c' : Cfg} {s s1 : LSt} {u : Unit}
    (h : emitL i c' s = .ok (u, s1)) : Ext s s1 [i] := by
  rw [emitL_run] at h; cases h
  exact ⟨rfl, Nat.le_refl _, by simp, ⟨[], by simp⟩, id⟩

theorem simple_ty {i : Inst} (hi : Simple i) (h : InstTyC sig tm results i) :
    InstTy tm results i := by
  cases i <;> simp only [Simple] at hi <;> exact h

/-- The body of a `block`/`loop` (or an arm), collected: its code and its state. -/
theorem collect_body {xs : List Inst} {s s' : LSt} {b : List Inst} {u : Unit}
    (h : collectL (legInsts xs) c s = .ok ((u, b), s')) :
    ∃ sb, legInsts xs c { s with code := #[] } = .ok ((), sb) ∧
      Ext { s with code := #[] } sb b ∧ Ext s s' [] := by
  obtain ⟨sb, h1, rfl, rfl⟩ := collectL_ok.1 h
  obtain ⟨cs, e⟩ := Grows.legInsts (c := c) xs _ u sb h1
  have hcs : cs = sb.code.toList := by have := e.code; simpa using this.symm
  subst hcs
  exact ⟨sb, h1, e, ⟨e.reps, e.le, by simp, e.locals, e.needDiv⟩⟩

end Succ

theorem flat_len {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep}
    {N K : Nat} (hRO : RepsOK c tm reps N K) :
    ∀ (ds : List LocalId) (ts : List VTy) (vs : List Nat) (rs : List Rep),
      DstsTy tm ds ts → ValsTy ts vs → RepsOf reps ds rs →
      (rs.map Rep.flat).flatten.length = (flatVals c ts vs).length
  | [], ts, vs, rs, hd, hv, hr => by
    cases rs with
    | cons _ _ => exact hr.elim
    | nil => cases ts <;> cases vs <;> simp_all [flatVals, DstsTy]
  | d :: ds, ts, vs, rs, hd, hv, hr => by
    cases ts with
    | nil => exact hd.elim
    | cons t ts =>
    cases vs with
    | nil => exact hv.elim
    | cons v vs =>
    cases rs with
    | nil => exact hr.elim
    | cons r rs =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, flatVals]
    rw [(rep_flat hRO hr.1 hd.1 {} v).1, flat_len hRO ds ts vs rs hd.2 hv.2 hr.2]

section Succ2
variable {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}
  {sig : Sig} {results : List VTy} {call call' : Oracle}

theorem sim_succ (hc : CfgOK c) (hRO : RepsOK c tm reps N K)
    (hcall : CallRel c sig call call')
    (hstep : ∀ i, Simple i → StepOK c tm reps K results call' i) (n : Nat)
    (ih : SimAt c tm reps K sig results call call' n) :
    SimAt c tm reps K sig results call call' (n + 1) := by
  intro xs σ o hx ho hty s s1 cs σ' hs hK hrun hext hR
  cases xs with
  | nil =>
    simp only [execP] at hx; subst hx
    unfold legInsts at hrun; obtain ⟨-, rfl⟩ := pure_ok.1 hrun
    have : cs = [] := ext_code_eq hext (Ext.refl _)
    subst this
    exact ⟨.next σ', reach_nil, hR⟩
  | cons i rest =>
    unfold AllTyC at hty
    obtain ⟨hti, htr, htn⟩ := hty
    obtain ⟨s2, cs1, cs2, hi, hr, e1, e2, rfl⟩ := legInsts_cons hrun hext
    have hK2 : K ≤ s2.next := Nat.le_trans hK e1.le
    have hs2 : s2.reps = reps := e1.reps.trans hs
    by_cases hp : preB c σ i = false
    · unfold execP at hx; rw [ite_eq_left hp] at hx; exact absurd hx.symm ho
    have hp' : preB c σ i = true := by simpa using hp
    by_cases hsi : Simple i
    · rw [execP_simple hsi hp'] at hx
      cases hv : stepVal σ i with
      | none => rw [hv] at hx; exact absurd hx.symm ho
      | some dv =>
        obtain ⟨d, v⟩ := dv
        rw [hv] at hx
        obtain ⟨σ1, r1, hR1⟩ :=
          hstep i hsi s s2 cs1 σ σ' d v hs hK hi e1 hR (simple_ty hsi hti) hp' hv
        obtain ⟨o', r2, hrel⟩ := ih rest (σ.set d v) o hx ho htr s2 s1 cs2 σ1 hs2 hK2 hr e2 hR1
        exact ⟨o', reach_seq r1 r2, hrel⟩
    unfold execP at hx; rw [ite_eq_right hp] at hx
    unfold legInst at hi
    obtain ⟨c0, s0, hc0, hi⟩ := bind_ok.1 hi
    obtain ⟨e01, e02⟩ := read_ok.1 hc0
    subst c0 s0
    cases i with
    | bin => exact absurd trivial hsi
    | not => exact absurd trivial hsi
    | zext => exact absurd trivial hsi
    | trunc => exact absurd trivial hsi
    | sext => exact absurd trivial hsi
    | select => exact absurd trivial hsi
    | mov => exact absurd trivial hsi
    | br l =>
      simp only at hx; subst hx
      have := ext_code_eq e1 (emit_ext hi); subst this
      exact ⟨.br l σ', reach_stop ⟨2, rfl, by simp⟩ trivial, rfl, hR⟩
    | trap r k =>
      simp only at hx; subst hx
      have := ext_code_eq e1 (emit_ext hi); subst this
      exact ⟨.trap r σ', reach_stop ⟨2, rfl, by simp⟩ trivial, rfl⟩
    | block l body =>
      simp only at hi hx
      obtain ⟨⟨u, b⟩, s3, h3, h4⟩ := bind_ok.1 hi
      obtain ⟨sb, hb, eb, e3⟩ := collect_body h3
      have e4 := emit_ext h4
      have := ext_code_eq e1 (e3.trans e4); simp only [List.nil_append] at this; subst this
      have hKb : K ≤ ({ s with code := #[] } : LSt).next := hK
      cases hxb : execP c call n body σ with
      | err => rw [hxb] at hx; exact absurd hx.symm ho
      | next σ1 =>
        rw [hxb] at hx
        obtain ⟨r', hrb, hrel⟩ := ih body σ _ hxb (by simp) htn { s with code := #[] } sb b σ' hs hKb hb eb hR
        cases r' with
        | next σ1' =>
          obtain ⟨o', hrest, hrel'⟩ := ih rest σ1 o hx ho htr s2 s1 cs2 σ1' hs2 hK2 hr e2 hrel
          exact ⟨o', reach_block hrb hrest, hrel'⟩
        | _ => exact hrel.elim
      | br l' σ1 =>
        rw [hxb] at hx
        obtain ⟨r', hrb, hrel⟩ := ih body σ _ hxb (by simp) htn { s with code := #[] } sb b σ' hs hKb hb eb hR
        cases r' with
        | br l'' σ1' =>
          obtain ⟨rfl, hrel⟩ := hrel
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at hx
            obtain ⟨o', hrest, hrel'⟩ := ih rest σ1 o hx ho htr s2 s1 cs2 σ1' hs2 hK2 hr e2 hrel
            refine ⟨o', reach_block hrb ?_, hrel'⟩
            simp only [blockK, hl, ↓reduceIte]; exact hrest
          · simp only [hl, ↓reduceIte] at hx; subst hx
            refine ⟨.br l' σ1', reach_stop (reach_block hrb ?_) trivial, rfl, hrel⟩
            simp only [blockK, hl, ↓reduceIte]
        | _ => exact hrel.elim
      | ret vs σ1 =>
        rw [hxb] at hx; subst hx
        obtain ⟨r', hrb, hrel⟩ := ih body σ _ hxb (by simp) htn { s with code := #[] } sb b σ' hs hKb hb eb hR
        cases r' with
        | ret vs' σ1' => exact ⟨_, reach_stop (reach_block hrb rfl) trivial, hrel⟩
        | _ => exact hrel.elim
      | trap r σ1 =>
        rw [hxb] at hx; subst hx
        obtain ⟨r', hrb, hrel⟩ := ih body σ _ hxb (by simp) htn { s with code := #[] } sb b σ' hs hKb hb eb hR
        cases r' with
        | trap r'' σ1' => exact ⟨_, reach_stop (reach_block hrb rfl) trivial, hrel⟩
        | _ => exact hrel.elim
    | loop l body =>
      simp only at hi hx
      obtain ⟨⟨u, b⟩, s3, h3, h4⟩ := bind_ok.1 hi
      obtain ⟨sb, hb, eb, e3⟩ := collect_body h3
      have e4 := emit_ext h4
      have := ext_code_eq e1 (e3.trans e4); simp only [List.nil_append] at this; subst this
      have hKb : K ≤ ({ s with code := #[] } : LSt).next := hK
      have htyL : AllTyC sig tm results (.loop l body :: rest) := by
        unfold AllTyC; exact ⟨hti, htr, htn⟩
      cases hxb : execP c call n body σ with
      | err => rw [hxb] at hx; exact absurd hx.symm ho
      | next σ1 =>
        rw [hxb] at hx
        obtain ⟨r', hrb, hrel⟩ :=
          ih body σ _ hxb (by simp) htn { s with code := #[] } sb b σ' hs hKb hb eb hR
        cases r' with
        | next σ1' =>
          obtain ⟨o', hrest, hrel'⟩ := ih rest σ1 o hx ho htr s2 s1 cs2 σ1' hs2 hK2 hr e2 hrel
          exact ⟨o', reach_loop hrb hrest, hrel'⟩
        | _ => exact hrel.elim
      | br l' σ1 =>
        rw [hxb] at hx
        obtain ⟨r', hrb, hrel⟩ :=
          ih body σ _ hxb (by simp) htn { s with code := #[] } sb b σ' hs hKb hb eb hR
        cases r' with
        | br l'' σ1' =>
          obtain ⟨rfl, hrel⟩ := hrel
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at hx
            obtain ⟨o', hagain, hrel'⟩ :=
              ih (.loop l body :: rest) σ1 o hx ho htyL s s1 ([.loop l b] ++ cs2) σ1' hs hK hrun
                hext hrel
            refine ⟨o', reach_loop hrb ?_, hrel'⟩
            simp only [loopK, hl, ↓reduceIte]; exact hagain
          · simp only [hl, ↓reduceIte] at hx; subst hx
            refine ⟨.br l' σ1', reach_stop (reach_loop hrb ?_) trivial, rfl, hrel⟩
            simp only [loopK, hl, ↓reduceIte]
        | _ => exact hrel.elim
      | ret vs σ1 =>
        rw [hxb] at hx; subst hx
        obtain ⟨r', hrb, hrel⟩ :=
          ih body σ _ hxb (by simp) htn { s with code := #[] } sb b σ' hs hKb hb eb hR
        cases r' with
        | ret vs' σ1' => exact ⟨_, reach_stop (reach_loop hrb rfl) trivial, hrel⟩
        | _ => exact hrel.elim
      | trap r σ1 =>
        rw [hxb] at hx; subst hx
        obtain ⟨r', hrb, hrel⟩ :=
          ih body σ _ hxb (by simp) htn { s with code := #[] } sb b σ' hs hKb hb eb hR
        cases r' with
        | trap r'' σ1' => exact ⟨_, reach_stop (reach_loop hrb rfl) trivial, hrel⟩
        | _ => exact hrel.elim
    | ite x t e =>
      simp only at hi hx
      obtain ⟨w0, hxt⟩ : ∃ w, OpTy tm x (.bv w) := hti
      cases hv : opnd σ x with
      | none => rw [hv] at hx; exact absurd hx.symm ho
      | some v =>
      rw [hv] at hx; simp only at hx
      obtain ⟨cv, s3, h3, hi4⟩ := bind_ok.1 hi
      obtain ⟨csc, ec, hsc⟩ := cond_spec hc hRO hR hv hxt hs h3
      obtain ⟨⟨u1, t'⟩, s4, h4, hi5⟩ := bind_ok.1 hi4
      obtain ⟨st, ht', et', e4⟩ := collect_body h4
      obtain ⟨⟨u2, e'⟩, s5, h5, h6⟩ := bind_ok.1 hi5
      obtain ⟨se, he', ee', e5⟩ := collect_body h5
      have e6 := emit_ext h6
      have := ext_code_eq e1 (ec.trans (e4.trans (e5.trans e6)))
      simp only [List.nil_append] at this; subst this
      obtain ⟨σ3, u, rc, ac, hcv, huv⟩ := hsc call'
      have hR3 := Rel.agree hRO hR ac hK
      have hK3 : K ≤ s3.next := Nat.le_trans hK ec.le
      have hs3 : s3.reps = reps := ec.reps.trans hs
      have hK4 : K ≤ s4.next := Nat.le_trans hK3 e4.le
      have hs4 : s4.reps = reps := e4.reps.trans hs3
      have harm : ∃ r', Reach call' (if u ≠ 0 then t' else e') σ3 r' ∧
          OutRel c tm reps results (execP c call n (if v ≠ 0 then t else e) σ) r' := by
        by_cases hv0 : v ≠ 0
        · have hu0 : u ≠ 0 := huv.2 hv0
          simp only [hv0, hu0, ne_eq, not_false_eq_true, ↓reduceIte]
          have hne : execP c call n t σ ≠ .err := by
            intro he; simp only [hv0, ne_eq, not_false_eq_true, ↓reduceIte, he] at hx
            exact ho hx.symm
          exact ih t σ _ rfl hne htn.1 { s3 with code := #[] } st t' σ3 hs3 hK3 ht' et' hR3
        · have hu0 : ¬ u ≠ 0 := fun h => hv0 (huv.1 h)
          simp only [hv0, hu0, ↓reduceIte]
          have hne : execP c call n e σ ≠ .err := by
            intro he; simp only [hv0, ↓reduceIte, he] at hx
            exact ho hx.symm
          exact ih e σ _ rfl hne htn.2 { s4 with code := #[] } se e' σ3 hs4 hK4 he' ee' hR3
      obtain ⟨r', hra, hrel⟩ := harm
      cases hxa : execP c call n (if v ≠ 0 then t else e) σ with
      | err => rw [hxa] at hx; exact absurd hx.symm ho
      | next σ1 =>
        rw [hxa] at hx hrel
        cases r' with
        | next σ1' =>
          obtain ⟨o', hrest, hrel'⟩ := ih rest σ1 o hx ho htr s2 s1 cs2 σ1' hs2 hK2 hr e2 hrel
          exact ⟨o', by
            rw [List.append_assoc]
            exact reach_seq rc (reach_ite_rest hcv hra hrest), hrel'⟩
        | _ => exact hrel.elim
      | br l σ1 =>
        rw [hxa] at hx hrel; subst hx
        cases r' with
        | br l' σ1' =>
          exact ⟨_, by
            rw [List.append_assoc]
            exact reach_seq rc (reach_ite_rest hcv hra rfl), hrel⟩
        | _ => exact hrel.elim
      | ret vs σ1 =>
        rw [hxa] at hx hrel; subst hx
        cases r' with
        | ret vs' σ1' =>
          exact ⟨_, by
            rw [List.append_assoc]
            exact reach_seq rc (reach_ite_rest hcv hra rfl), hrel⟩
        | _ => exact hrel.elim
      | trap r σ1 =>
        rw [hxa] at hx hrel; subst hx
        cases r' with
        | trap r'' σ1' =>
          exact ⟨_, by
            rw [List.append_assoc]
            exact reach_seq rc (reach_ite_rest hcv hra rfl), hrel⟩
        | _ => exact hrel.elim
    | brIf x l =>
      simp only at hi hx
      obtain ⟨w0, hxt⟩ : ∃ w, OpTy tm x (.bv w) := hti
      cases hv : opnd σ x with
      | none => rw [hv] at hx; exact absurd hx.symm ho
      | some v =>
      rw [hv] at hx
      obtain ⟨cv, s3, h3, h4⟩ := bind_ok.1 hi
      obtain ⟨csc, ec, hsc⟩ := cond_spec hc hRO hR hv hxt hs h3
      have e4 := emit_ext h4
      have := ext_code_eq e1 (ec.trans e4); subst this
      obtain ⟨σ3, u, rc, ac, hcv, huv⟩ := hsc call'
      have hR3 := Rel.agree hRO hR ac hK
      by_cases hv0 : v ≠ 0
      · simp only [hv0, ne_eq, not_false_eq_true, ↓reduceIte] at hx; subst hx
        have hu0 : u ≠ 0 := huv.2 hv0
        refine ⟨.br l σ3, ?_, rfl, hR3⟩
        rw [List.append_assoc]
        exact reach_seq rc (reach_stop ⟨2, by simp [exec, hcv, hu0], by simp⟩ trivial)
      · simp only [hv0, ↓reduceIte] at hx
        have hu0 : u = 0 := by
          have h := mt huv.1 hv0; omega
        obtain ⟨o', hrest, hrel'⟩ := ih rest σ o hx ho htr s2 s1 cs2 σ3 hs2 hK2 hr e2 hR3
        refine ⟨o', ?_, hrel'⟩
        rw [List.append_assoc]
        refine reach_seq rc (reach_seq (σ' := σ3) ⟨2, by simp [exec, hcv, hu0], by simp⟩ hrest)
    | assume x org =>
      simp only at hi hx
      obtain ⟨w0, hxt⟩ : ∃ w, OpTy tm x (.bv w) := hti
      cases hv : opnd σ x with
      | none => rw [hv] at hx; exact absurd hx.symm ho
      | some v =>
      rw [hv] at hx
      obtain ⟨cv, s3, h3, h4⟩ := bind_ok.1 hi
      obtain ⟨csc, ec, hsc⟩ := cond_spec hc hRO hR hv hxt hs h3
      have e4 := emit_ext h4
      have := ext_code_eq e1 (ec.trans e4); subst this
      obtain ⟨σ3, u, rc, ac, hcv, huv⟩ := hsc call'
      have hR3 := Rel.agree hRO hR ac hK
      by_cases hv0 : v ≠ 0
      · simp only [hv0, ne_eq, not_false_eq_true, ↓reduceIte] at hx
        have hu0 : u ≠ 0 := huv.2 hv0
        obtain ⟨o', hrest, hrel'⟩ := ih rest σ o hx ho htr s2 s1 cs2 σ3 hs2 hK2 hr e2 hR3
        refine ⟨o', ?_, hrel'⟩
        rw [List.append_assoc]
        refine reach_seq rc (reach_seq (σ' := σ3) ⟨2, by simp [exec, hcv, hu0], by simp⟩ hrest)
      · simp only [hv0, ↓reduceIte] at hx; exact absurd hx.symm ho
    | ret vs =>
      simp only at hi hx
      cases hv : vs.mapM (opnd σ) with
      | none => rw [hv] at hx; exact absurd hx.symm ho
      | some xs =>
      rw [hv] at hx; simp only at hx; subst hx
      obtain ⟨ls, s3, h3, h4⟩ := bind_ok.1 hi
      obtain ⟨rfl, hfl, hvt⟩ := rds_spec hc hRO hR hs vs results xs ls s3 hti hv h3
      have := ext_code_eq e1 (emit_ext h4); subst this
      exact ⟨.ret (flatVals c results xs) σ',
        reach_stop ⟨2, by simp [exec, hfl], by simp⟩ trivial, rfl, hvt⟩
    | call k ds g args =>
      cases k with
      | extern => simp only at hx; exact absurd hx.symm ho
      | direct =>
      simp only at hi hx
      obtain ⟨ps, rs, hsig, hargs, hdsts⟩ := hti
      cases hv : args.mapM (opnd σ) with
      | none => rw [hv] at hx; exact absurd hx.symm ho
      | some xs =>
      rw [hv] at hx; simp only at hx
      obtain ⟨la, s3, h3, hi4⟩ := bind_ok.1 hi
      obtain ⟨rfl, hfa, hxty⟩ := rds_spec hc hRO hR hs args ps xs la s3 hargs hv h3
      obtain ⟨ld, s4, h4, h5⟩ := bind_ok.1 hi4
      obtain ⟨rfl, rr, hrr, rfl⟩ := dsts_spec hs ds ld s4 h4
      have := ext_code_eq e1 (emit_ext h5); subst this
      cases hcr : call g xs with
      | none => rw [hcr] at hx; exact absurd hx.symm ho
      | some res =>
      obtain ⟨hcall', hrt⟩ := hcall g ps rs xs res hsig hxty hcr
      rw [hcr] at hx
      cases res with
      | trap r =>
        simp only at hx; subst hx
        refine ⟨.trap r σ', reach_stop ⟨2, by simp [exec, hfa, hcall', flatRes], by simp⟩ trivial,
          rfl⟩
      | ret vs =>
        simp only at hx
        simp only [ResTy] at hrt
        by_cases hl : vs.length = ds.length
        · simp only [hl, ↓reduceIte] at hx
          have hlen := flat_len hRO ds rs vs rr hdsts hrt hrr
          have hR3 := rel_setMany hRO ds rs vs rr σ σ' hR hdsts hrt hrr
          obtain ⟨o', hrest, hrel'⟩ := ih rest _ o hx ho htr s2 s1 cs2 _ hs2 hK2 hr e2 hR3
          refine ⟨o', reach_seq ⟨2, ?_, by simp⟩ hrest, hrel'⟩
          simp [exec, hfa, hcall', flatRes, hlen]
        · simp only [hl, ↓reduceIte] at hx; exact absurd hx.symm ho
    | _ => simp only at hx; exact absurd hx.symm ho

end Succ2

/-- The simulation, at every fuel. -/
theorem sim_all {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep}
    {N K : Nat} {sig : Sig} {results : List VTy} {call call' : Oracle} (hc : CfgOK c)
    (hRO : RepsOK c tm reps N K) (hcall : CallRel c sig call call')
    (hstep : ∀ i, Simple i → StepOK c tm reps K results call' i) :
    ∀ n, SimAt c tm reps K sig results call call' n
  | 0 => by
    intro xs σ o hx ho; simp only [execP] at hx; exact absurd hx.symm ho
  | n + 1 => sim_succ hc hRO hcall hstep n (sim_all hc hRO hcall hstep n)

/-! ## The simple instructions, one by one -/

section StepLemmas
variable {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}
  {results : List VTy} {call' : Oracle}

theorem stepOK_mov (hc : CfgOK c) (hRO : RepsOK c tm reps N K) (dst : LocalId) (src : Operand) :
    StepOK c tm reps K results call' (.mov dst src) := by
  intro s s1 cs σ σ' d v hs hK hrun hext hR hty hp hsv
  simp only [stepVal] at hsv
  cases ho : opnd σ src with
  | none => rw [ho] at hsv; cases hsv
  | some x =>
    rw [ho] at hsv; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsv
    obtain ⟨rfl, rfl⟩ := hsv
    exact step_mov hc hRO hs hrun hext hR hty ho

/-- A single emitted instruction that writes `d := v` into the one-local representation of
`dst`. -/
theorem step_one {cs : List Inst} (hRO : RepsOK c tm reps N K) {σ σ' : State}
    (hR : Rel c tm reps σ σ') {dst d : LocalId} {w : W} {t : VTy} {v : Nat} {i : Inst}
    (hr : reps[dst]? = some (.one d w)) (hdt : tm.get? dst = some t) (hv : TyVal (some t) v)
    (hcs : cs = [i]) (hx : exec call' 2 [i] σ' = .next (σ'.set d v)) :
    ∃ σ1, Reach call' cs σ' (.next σ1) ∧ Rel c tm reps (σ.set dst v) σ1 := by
  obtain ⟨hdN, hone, -⟩ := rep_lo hRO hr
  have e := hone d w rfl
  subst d
  subst hcs
  refine ⟨σ'.set dst v, ⟨2, hx, by simp⟩, Rel.set hRO hR hdt hv hr (get_set_self _ _ _) ?_⟩
  intro y _ hy; simp [repIds] at hy; exact get_set_ne _ _ (Ne.symm hy)

theorem stepOK_sext (hc : CfgOK c) (hRO : RepsOK c tm reps N K) (dst : LocalId) (f t : W)
    (a : Operand) : StepOK c tm reps K results call' (.sext dst f t a) := by
  intro s s1 cs σ σ' d v hs hK hrun hext hR hty hp hsv
  simp only [stepVal] at hsv
  cases ho : opnd σ a with
  | none => rw [ho] at hsv; cases hsv
  | some x =>
    rw [ho] at hsv; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsv
    obtain ⟨rfl, rfl⟩ := hsv
    obtain ⟨hat, hdt⟩ := hty
    unfold legInst at hrun
    obtain ⟨c', s2, hc', hrun1⟩ := bind_ok.1 hrun
    obtain ⟨e1, e2⟩ := read_ok.1 hc'; subst c' s2
    obtain ⟨r, s3, hr0, hrun2⟩ := bind_ok.1 hrun1
    obtain ⟨hr, e3⟩ := repOf_ok.1 hr0; subst s3
    obtain ⟨A, s4, hA, hrun3⟩ := bind_ok.1 hrun2
    obtain ⟨e4, hAh, hAf, -⟩ := rd_spec hc hR hRO ho hat hs hA
    subst s4
    rw [hs] at hr
    cases r with
    | one d' p' =>
      cases A with
      | one y p =>
        simp only at hrun3
        split at hrun3
        · next hpp =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hpp
          obtain ⟨e5, e6⟩ := hpp
          subst p p'
          simp only [LVHolds] at hAh
          have hv := Clever.Flow.Validate.ofInt_lt t (f.sval x)
          exact step_one hRO hR hr hdt hv (ext_code_eq hext (emit_ext hrun3))
            (by simp [exec, hAh, Interp.sextNat])
        · exact absurd hrun3 lfail_ok
      | _ => simp only at hrun3; exact absurd hrun3 lfail_ok
    | _ => cases A <;> simp only at hrun3 <;> exact absurd hrun3 lfail_ok

/-- Two emitted instructions that write the limbs of `v` into the pair representation of
`dst`. -/
theorem step_two {cs : List Inst} (hRO : RepsOK c tm reps N K) {σ σ' : State}
    (hR : Rel c tm reps σ σ') {dst d0 d1 : LocalId} {t : VTy} {v : Nat} {i0 i1 : Inst}
    (hr : reps[dst]? = some (.two d0 d1)) (hdt : tm.get? dst = some t) (hv : TyVal (some t) v)
    (hcs : cs = [i0, i1])
    (hx : exec call' 3 [i0, i1] σ' =
      .next ((σ'.set d0 (v % c.limb.modulus)).set d1 (v / c.limb.modulus))) :
    ∃ σ1, Reach call' cs σ' (.next σ1) ∧ Rel c tm reps (σ.set dst v) σ1 := by
  obtain ⟨hdN, -, -, htwo, -⟩ := rep_lo hRO hr
  obtain ⟨e0, hN1, -⟩ := htwo d0 d1 rfl
  subst d0 hcs
  refine ⟨_, ⟨3, hx, by simp⟩, Rel.set hRO hR hdt hv hr ⟨?_, get_set_self _ _ _⟩ ?_⟩
  · rw [get_set_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hdN hN1)), get_set_self]
  · intro y _ hy
    simp only [repIds, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    rw [get_set_ne _ _ (Ne.symm hy.2), get_set_ne _ _ (Ne.symm hy.1)]

/-- A read high limb is not the destination's low limb. -/
theorem hi_ne_dst (hRO : RepsOK c tm reps N K) {dst d1 : LocalId} {x1 : Operand}
    (hr : reps[dst]? = some (.two dst d1)) (hx1 : OpAbove N x1) : x1 ≠ .local dst := by
  intro e; subst e
  exact absurd hx1 (Nat.not_le.2 (rep_lo hRO hr).1)

theorem not_split (m X : Nat) (hm : 0 < m) (hX : X < m * m) :
    (m * m - 1 - X) % m = m - 1 - X % m ∧ (m * m - 1 - X) / m = m - 1 - X / m := by
  have h1 := Nat.div_add_mod X m
  have hq : X / m < m := Nat.div_lt_of_lt_mul hX
  have hr : X % m < m := Nat.mod_lt X hm
  generalize X / m = q at *
  generalize X % m = r at *
  subst h1
  have e : (m - 1 - q) + q + 1 = m := by omega
  have hA := congrArg (m * ·) e
  simp only [Nat.mul_add, Nat.mul_one] at hA
  have key : m * m - 1 - (m * q + r) = (m - 1 - r) + m * (m - 1 - q) := by omega
  rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt (by omega), Nat.zero_add]
  exact ⟨rfl, rfl⟩

theorem catV_narrow (hc : CfgOK c) {w : W} (h : catV c w = some .narrow) :
    w = .w1 ∨ w = .w8 ∨ w = .w16 := by
  unfold catV at h
  split at h
  · next hn =>
    rcases hc.shape with ⟨-, -, h1, -⟩ | ⟨-, -, h1, -⟩ <;> rw [h1] at hn <;>
      revert hn <;> cases w <;> decide
  · split at h
    · cases h
    · split at h <;> cases h

theorem catV_native (hc : CfgOK c) {w : W} (h : catV c w = some .native) : w.bits ≤ c.limb.bits := by
  unfold catV at h
  split at h
  · cases h
  split at h
  · next hn' hn =>
    rcases hc.shape with ⟨h0, -, h1, h2⟩ | ⟨h0, -, h1, h2⟩ <;> rw [h2] at hn <;> rw [h0] <;>
      revert hn <;> cases w <;> decide
  · split at h <;> cases h

theorem notNat_lt (w : W) (x : Nat) : Interp.notNat w x < w.modulus := by
  unfold Interp.notNat W.mask
  have := Clever.Flow.Validate.modulus_pos w
  omega

/-- A branch of a rewrite that fails. -/
local macro "bad" h:ident : tactic => `(tactic| (simp only at $h:ident; exact absurd $h lfail_ok))

theorem emit2_ext {i j : Inst} {c' : Cfg} {s s1 : LSt} {u : Unit}
    (h : (do emitL i; emitL j : LM Unit) c' s = .ok (u, s1)) : Ext s s1 [i, j] := by
  obtain ⟨u1, s2, h1, h2⟩ := bind_ok.1 h
  exact (emit_ext h1).trans (emit_ext h2)

theorem stepOK_not (hc : CfgOK c) (hRO : RepsOK c tm reps N K) (dst : LocalId) (w : W)
    (a : Operand) : StepOK c tm reps K results call' (.not dst w a) := by
  intro s s1 cs σ σ' d v hs hK hrun hext hR hty hp hsv
  simp only [stepVal] at hsv
  cases ho : opnd σ a with
  | none => rw [ho] at hsv; cases hsv
  | some x =>
  rw [ho] at hsv; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsv
  obtain ⟨rfl, rfl⟩ := hsv
  obtain ⟨hat, hdt⟩ := hty
  have hxw : x < w.modulus := opnd_ty hR ho hat
  have hv : TyVal (some (.bv w)) (Interp.notNat w x) := notNat_lt w x
  unfold legInst at hrun
  obtain ⟨c', s2, hc', hrun1⟩ := bind_ok.1 hrun
  obtain ⟨e1, e2⟩ := read_ok.1 hc'; subst c' s2
  obtain ⟨k, s3, hk0, hrun2⟩ := bind_ok.1 hrun1
  obtain ⟨hk, e3⟩ := catOf_ok.1 hk0; subst s3
  obtain ⟨A, s4, hA, hrun3⟩ := bind_ok.1 hrun2
  obtain ⟨e4, hAh, hAf, -⟩ := rd_spec hc hR hRO ho hat hs hA
  subst s4
  obtain ⟨r, s5, hr0, hrun4⟩ := bind_ok.1 hrun3
  obtain ⟨hr, e5⟩ := repOf_ok.1 hr0; subst s5
  rw [hs] at hr
  cases k with
  | narrow =>
    cases A with
    | one y p =>
      cases r with
      | one d' w' =>
        simp only at hrun4
        simp only [LVHolds] at hAh
        have hn := catV_narrow hc hk
        have hm : w.mask < W.w32.modulus := by rcases hn with rfl | rfl | rfl <;> decide
        refine step_one hRO hR hr hdt hv (ext_code_eq hext (emit_ext hrun4)) ?_
        simp only [exec, hAh, imm, opnd_imm, Nat.mod_eq_of_lt hm]
        rw [Clever.Flow.Legalize.Proofs.narrow_not w x hxw]
      | _ => bad hrun4
    | _ => cases r <;> bad hrun4
  | native =>
    cases A with
    | one y p =>
      cases r with
      | one d' w' =>
        simp only at hrun4
        simp only [LVHolds] at hAh
        refine step_one hRO hR hr hdt hv (ext_code_eq hext (emit_ext hrun4)) ?_
        simp only [exec, hAh]
      | _ => bad hrun4
    | _ => cases r <;> bad hrun4
  | pair =>
    cases A with
    | two x0 x1 =>
      cases r with
      | two d0 d1 =>
        simp only at hrun4
        simp only [LVHolds] at hAh
        have hw := catV_pair hk
        have hm := hc.limb_pos
        have hmm := hc.wide_mod
        have hx1 := rd_hi hRO hs hA
        obtain ⟨-, -, -, htwo, -⟩ := rep_lo hRO hr
        obtain ⟨e0, -, -⟩ := htwo d0 d1 rfl
        subst d0
        refine step_two hRO hR hr hdt hv (ext_code_eq hext (emit2_ext hrun4)) ?_
        have h1' : opnd (σ'.set dst (Interp.notNat c.limb (x % c.limb.modulus))) x1 =
            some (x / c.limb.modulus) := by rw [opnd_set_ne (hi_ne_dst hRO hr hx1)]; exact hAh.2
        simp only [exec, hAh.1, h1']
        subst hw
        have hxw' : x < c.limb.modulus * c.limb.modulus := hmm ▸ hxw
        obtain ⟨n1, n2⟩ := not_split c.limb.modulus x hm hxw'
        simp only [Interp.notNat, W.mask, hmm, Nat.mod_eq_of_lt hxw',
          Nat.mod_eq_of_lt (Nat.mod_lt x hm), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hxw')]
        rw [n1, n2]
      | _ => bad hrun4
    | _ => cases r <;> bad hrun4

/-- The bits of a value read through a one-local representation fit the limb. -/
theorem one_lt_limb (hc : CfgOK c) {A : LV} {t : VTy} {x : Nat}
    (hAf : LVFor c t A) (htv : TyVal (some t) x) {y : Operand} {p : W} (hA : A = .one y p) :
    x < c.limb.modulus := by
  subst hA
  cases t with
  | bv w =>
    simp only [LVFor] at hAf
    simp only [TyVal] at htv
    cases hk : catV c w with
    | none => rw [hk] at hAf; exact hAf.elim
    | some k =>
      rw [hk] at hAf
      cases k with
      | narrow =>
        have hn := catV_narrow hc hk
        have : w.modulus ≤ c.limb.modulus := by
          rcases hc.shape with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;>
            rcases hn with rfl | rfl | rfl <;> decide
        omega
      | native =>
        have := catV_native hc hk
        have : w.modulus ≤ c.limb.modulus := Nat.pow_le_pow_right (by decide) this
        omega
      | pair => obtain ⟨_, _, h⟩ := hAf; cases h
  | ptr => obtain ⟨_, h⟩ := hAf; cases h
  | vec l n => obtain ⟨_, h⟩ := hAf; cases h

theorem stepOK_zext (hc : CfgOK c) (hRO : RepsOK c tm reps N K) (dst : LocalId) (f t : W)
    (a : Operand) : StepOK c tm reps K results call' (.zext dst f t a) := by
  intro s s1 cs σ σ' d v hs hK hrun hext hR hty hp hsv
  simp only [stepVal] at hsv
  cases ho : opnd σ a with
  | none => rw [ho] at hsv; cases hsv
  | some x =>
  rw [ho] at hsv; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsv
  obtain ⟨rfl, rfl⟩ := hsv
  obtain ⟨hat, hdt, hft⟩ := hty
  have hxf : x < f.modulus := opnd_ty hR ho hat
  have hv : TyVal (some (.bv t)) x :=
    Nat.lt_of_lt_of_le hxf (Nat.pow_le_pow_right (by decide) hft)
  unfold legInst at hrun
  obtain ⟨c', s2, hc', hrun1⟩ := bind_ok.1 hrun
  obtain ⟨e1, e2⟩ := read_ok.1 hc'; subst c' s2
  obtain ⟨r, s3, hr0, hrun2⟩ := bind_ok.1 hrun1
  obtain ⟨hr, e3⟩ := repOf_ok.1 hr0; subst s3
  obtain ⟨A, s4, hA, hrun3⟩ := bind_ok.1 hrun2
  obtain ⟨e4, hAh, hAf, -⟩ := rd_spec hc hR hRO ho hat hs hA
  subst s4
  rw [hs] at hr
  cases r with
  | two d0 d1 =>
    obtain ⟨-, -, -, htwo, -⟩ := rep_lo hRO hr
    obtain ⟨e0, -, -⟩ := htwo d0 d1 rfl
    subst d0
    cases A with
    | two x0 x1 =>
      simp only at hrun3
      simp only [LVHolds] at hAh
      have hx1 := rd_hi hRO hs hA
      refine step_two hRO hR hr hdt hv (ext_code_eq hext (emit2_ext hrun3)) ?_
      have h1' : opnd (σ'.set dst (x % c.limb.modulus)) x1 = some (x / c.limb.modulus) := by
        rw [opnd_set_ne (hi_ne_dst hRO hr hx1)]; exact hAh.2
      simp only [exec, hAh.1, h1']
    | one y p =>
      simp only at hrun3
      simp only [LVHolds] at hAh
      have hxm := one_lt_limb hc hAf (opnd_ty hR ho hat) rfl
      obtain ⟨z, s5, hz, hrun4⟩ := bind_ok.1 hrun3
      have hm := hc.limb_pos
      -- the low limb: `y` itself or a fresh `zext` of it
      have hzv : ∃ cz σz, Ext s s5 cz ∧ Reach call' cz σ' (.next σz) ∧
          Agree s.next s5.next σ' σz ∧ opnd σz z = some x := by
        unfold Legalize.zextL at hz
        split at hz
        · obtain ⟨rfl, rfl⟩ := pure_ok.1 hz
          exact ⟨[], σ', Ext.refl _, reach_nil, Agree.refl _ _ _, hAh⟩
        · obtain ⟨dz, s6, h6, h7⟩ := bind_ok.1 hz
          cases h6
          obtain ⟨u, s8, h8, h9⟩ := bind_ok.1 h7
          rw [emitL_run] at h8; cases h8
          obtain ⟨rfl, rfl⟩ := pure_ok.1 h9
          refine ⟨[.zext s.next p c.limb y], σ'.set s.next x,
            ⟨rfl, Nat.le_succ _, by simp,
              ⟨[{ id := s.next, name := "lg", ty := VTy.bv c.limb }], by simp⟩, id⟩,
            ⟨2, by simp [exec, hAh], by simp⟩, ?_, opnd_set_local _ _ _⟩
          intro q hq
          have hq' : q < s.next ∨ s.next + 1 ≤ q := hq
          exact get_set_ne _ _ (by omega)
      obtain ⟨cz, σz, ez, rz, az, hzz⟩ := hzv
      have e6 := emit2_ext hrun4
      have := ext_code_eq hext (ez.trans e6); subst this
      have hRz := Rel.agree hRO hR az hK
      obtain ⟨σ1, r2, hR1⟩ := step_two (call' := call') hRO hRz hr hdt hv rfl
        (show exec call' 3 [.mov dst z, .mov d1 (imm c.limb 0)] σz = _ by
          simp only [exec, hzz, imm, opnd_imm, Nat.zero_mod, Nat.mod_eq_of_lt hxm,
            Nat.div_eq_of_lt hxm])
      exact ⟨σ1, reach_seq rz r2, hR1⟩
    | _ => bad hrun3
  | one d' p' =>
    cases A with
    | one y p =>
      simp only at hrun3
      simp only [LVHolds] at hAh
      split at hrun3
      · exact step_one hRO hR hr hdt hv (ext_code_eq hext (emit_ext hrun3)) (by simp [exec, hAh])
      · split at hrun3
        · exact step_one hRO hR hr hdt hv (ext_code_eq hext (emit_ext hrun3))
            (by simp [exec, hAh])
        · exact absurd hrun3 lfail_ok
    | _ => bad hrun3
  | _ => cases A <;> bad hrun3

theorem mod_mod_pow (X : Nat) {a b : Nat} (h : a ≤ b) : X % 2 ^ b % 2 ^ a = X % 2 ^ a :=
  Nat.mod_mod_of_dvd X (Nat.pow_dvd_pow 2 h)

theorem w_mod (w : W) : w.modulus = 2 ^ w.bits := rfl

/-- The destination of a one-local representation: its physical width is at least its own, and
strictly more only for a widened (narrow) width, kept in 32 bits. -/
theorem one_phys (hc : CfgOK c) {d : LocalId} {t p' : W} {d' : LocalId}
    (hf : RepFor c d (.bv t) (.one d' p')) :
    t.bits ≤ p'.bits ∧ (t.bits < p'.bits → p' = .w32) ∧ p'.bits ≤ c.limb.bits := by
  simp only [RepFor] at hf
  cases hk : catV c t with
  | none => rw [hk] at hf; exact hf.elim
  | some k =>
    rw [hk] at hf
    cases k with
    | narrow =>
      cases hf
      have hn := catV_narrow hc hk
      rcases hc.shape with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;>
        rcases hn with rfl | rfl | rfl <;> decide
    | native =>
      cases hf
      exact ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), catV_native hc hk⟩
    | pair => obtain ⟨_, h⟩ := hf; cases h

/-- The source of a one-local read: physical width at least its own, the value below it. -/
theorem one_src (hc : CfgOK c) {f p : W} {y : Operand} (hAf : LVFor c (.bv f) (.one y p)) :
    f.bits ≤ p.bits ∧ p.bits ≤ c.limb.bits := by
  simp only [LVFor] at hAf
  cases hk : catV c f with
  | none => rw [hk] at hAf; exact hAf.elim
  | some k =>
    rw [hk] at hAf
    cases k with
    | narrow =>
      obtain ⟨_, h⟩ := hAf; cases h
      have hn := catV_narrow hc hk
      rcases hc.shape with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;>
        rcases hn with rfl | rfl | rfl <;> decide
    | native =>
      obtain ⟨_, h⟩ := hAf; cases h
      exact ⟨Nat.le_refl _, catV_native hc hk⟩
    | pair => obtain ⟨_, _, h⟩ := hAf; cases h

theorem limb_lt_wide (hc : CfgOK c) : c.limb.bits < c.wide.bits := by
  rcases hc.shape with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;> rw [h0, h1] <;> decide

theorem wide_bits (hc : CfgOK c) : c.wide.bits = 2 * c.limb.bits := by
  rcases hc.shape with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;> rw [h0, h1] <;> decide

theorem and_pow (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k

/-- The four ways `legInst` truncates, against `X mod 2^t`. -/
theorem trunc_val {X Xp tb fb pb p'b : Nat} (hd : tb ≤ p'b)
    (hXp : ∀ k, k ≤ pb → Xp % 2 ^ k = X % 2 ^ k) (hXpb : Xp < 2 ^ pb) (hXf : X < 2 ^ fb)
    (hsrc : Xp = X ∨ (pb < fb ∧ p'b ≤ pb)) (hpp : p'b ≤ pb) :
    (pb > p'b → tb < p'b → tb < fb → Xp % 2 ^ p'b &&& (2 ^ tb - 1) = X % 2 ^ tb) ∧
    (pb > p'b → ¬ (tb < p'b ∧ tb < fb) → Xp % 2 ^ p'b = X % 2 ^ tb) ∧
    (pb = p'b → tb < p'b → tb < fb → Xp &&& (2 ^ tb - 1) = X % 2 ^ tb) ∧
    (pb = p'b → ¬ (tb < p'b ∧ tb < fb) → Xp = X % 2 ^ tb) := by
  refine ⟨fun h1 h2 _ => ?_, fun h1 h2 => ?_, fun h1 h2 _ => ?_, fun h1 h2 => ?_⟩
  · rw [and_pow, mod_mod_pow _ (by omega), hXp _ (by omega)]
  · by_cases h3 : tb < p'b
    · have h4 : fb ≤ tb := by omega
      have hX : X % 2 ^ tb = X := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hXf (Nat.pow_le_pow_right (by decide) h4))
      rcases hsrc with rfl | ⟨h5, -⟩
      · rw [hX]; exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hXf
          (Nat.pow_le_pow_right (by decide) (by omega)))
      · omega
    · have : tb = p'b := by omega
      subst this; exact hXp _ (by omega)
  · rw [and_pow, hXp _ (by omega)]
  · by_cases h3 : tb < p'b
    · have h4 : fb ≤ tb := by omega
      have hX : X % 2 ^ tb = X := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hXf (Nat.pow_le_pow_right (by decide) h4))
      rcases hsrc with rfl | ⟨h5, -⟩
      · exact hX.symm
      · omega
    · have : tb = p'b := by omega
      subst this
      rw [← hXp _ (by omega), Nat.mod_eq_of_lt (h1 ▸ hXpb)]

theorem stepOK_trunc (hc : CfgOK c) (hRO : RepsOK c tm reps N K) (dst : LocalId) (f t : W)
    (a : Operand) : StepOK c tm reps K results call' (.trunc dst f t a) := by
  intro s s1 cs σ σ' d v hs hK hrun hext hR hty hp hsv
  simp only [stepVal] at hsv
  cases ho : opnd σ a with
  | none => rw [ho] at hsv; cases hsv
  | some X =>
  rw [ho] at hsv; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsv
  obtain ⟨rfl, rfl⟩ := hsv
  obtain ⟨hat, hdt⟩ := hty
  have hXf : X < f.modulus := opnd_ty hR ho hat
  have hv : TyVal (some (.bv t)) (truncNat t X) := Nat.mod_lt _ (Clever.Flow.Validate.modulus_pos t)
  unfold legInst at hrun
  obtain ⟨c', s2, hc', hrun1⟩ := bind_ok.1 hrun
  obtain ⟨e1, e2⟩ := read_ok.1 hc'; subst c' s2
  obtain ⟨r, s3, hr0, hrun2⟩ := bind_ok.1 hrun1
  obtain ⟨hr, e3⟩ := repOf_ok.1 hr0; subst s3
  obtain ⟨A, s4, hA, hrun3⟩ := bind_ok.1 hrun2
  obtain ⟨e4, hAh, hAf, -⟩ := rd_spec hc hR hRO ho hat hs hA
  subst s4
  rw [hs] at hr
  obtain ⟨t', ht', hrf⟩ := rep_for hRO hr
  rw [hdt] at ht'; cases ht'
  have hm := hc.limb_pos
  have hmm := hc.wide_mod
  cases r with
  | two d0 d1 =>
    obtain ⟨-, -, -, htwo, -⟩ := rep_lo hRO hr
    obtain ⟨e0, -, -⟩ := htwo d0 d1 rfl
    subst d0
    cases A with
    | two x0 x1 =>
      simp only at hrun3
      simp only [LVHolds] at hAh
      have hx1 := rd_hi hRO hs hA
      -- source and destination at the split width: the value is unchanged
      have hfw : f = c.wide := by
        simp only [LVFor] at hAf
        cases hk : catV c f with
        | none => rw [hk] at hAf; exact hAf.elim
        | some k => rw [hk] at hAf; cases k <;> first | exact catV_pair hk | (obtain ⟨_, h⟩ := hAf; cases h)
      have htw : t = c.wide := by
        simp only [RepFor] at hrf
        cases hk : catV c t with
        | none => rw [hk] at hrf; exact hrf.elim
        | some k => rw [hk] at hrf; cases k <;> first | exact catV_pair hk | cases hrf
      subst hfw htw
      have hX : truncNat c.wide X = X := Nat.mod_eq_of_lt hXf
      rw [hX]
      have hv' : TyVal (some (.bv c.wide)) X := hXf
      refine step_two hRO hR hr hdt hv' (ext_code_eq hext (emit2_ext hrun3)) ?_
      have h1' : opnd (σ'.set dst (X % c.limb.modulus)) x1 = some (X / c.limb.modulus) := by
        rw [opnd_set_ne (hi_ne_dst hRO hr hx1)]; exact hAh.2
      simp only [exec, hAh.1, h1']
    | _ => bad hrun3
  | one d' p' =>
    obtain ⟨-, hone, -⟩ := rep_lo hRO hr
    have e0 := hone d' p' rfl
    subst d'
    obtain ⟨htp, -, hpl⟩ := one_phys hc hrf
    have hval : truncNat t X = X % 2 ^ t.bits := rfl
    have branch : ∀ (x : Operand) (p : W) (Xp : Nat), opnd σ' x = some Xp → Xp < 2 ^ p.bits →
        (∀ k, k ≤ p.bits → Xp % 2 ^ k = X % 2 ^ k) →
        (Xp = X ∨ (p.bits < f.bits ∧ p'.bits ≤ p.bits)) →
        (if p.bits > p'.bits then
          if (decide (t.bits < p'.bits) && decide (t.bits < f.bits)) = true then do
            let y ← truncL p p' x
            emitL (Inst.bin dst BinOp.and p' y (imm p' t.mask))
          else emitL (Inst.trunc dst p p' x)
        else
          if (p == p') = true then
            if (decide (t.bits < p'.bits) && decide (t.bits < f.bits)) = true then
              emitL (Inst.bin dst BinOp.and p' x (imm p' t.mask))
            else emitL (Inst.mov dst x)
          else lfail "trunc: physical widths") c s = .ok ((), s1) →
        ∃ σ1, Reach call' cs σ' (.next σ1) ∧ Rel c tm reps (σ.set dst (truncNat t X)) σ1 := by
      intro x p Xp hxp hXpb hXp hsrc' hrun4
      have tv := fun hpp => trunc_val (X := X) (Xp := Xp) (tb := t.bits) (fb := f.bits)
        (pb := p.bits) (p'b := p'.bits) htp hXp hXpb hXf hsrc' hpp
      split at hrun4
      · next hgt =>
        split at hrun4
        · next hmask =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmask
          obtain ⟨y, s6, h6, h7⟩ := bind_ok.1 hrun4
          have hne : (p == p') = false := by
            cases h : p == p'
            · rfl
            · have := W.eq_of_beq' h; subst this; exact absurd hgt (Nat.lt_irrefl _)
          unfold Legalize.truncL at h6
          rw [hne] at h6; simp only [Bool.false_eq_true, ↓reduceIte] at h6
          obtain ⟨dz, s8, h8, h9⟩ := bind_ok.1 h6
          cases h8
          obtain ⟨u, s10, h10, h11⟩ := bind_ok.1 h9
          rw [emitL_run] at h10; cases h10
          obtain ⟨rfl, rfl⟩ := pure_ok.1 h11
          rw [emitL_run] at h7; cases h7
          have hcs : cs = [.trunc s.next p p' x,
              .bin dst .and p' (.local s.next) (imm p' t.mask)] :=
            ext_code_eq hext ⟨rfl, Nat.le_succ _, by simp,
              ⟨[{ id := s.next, name := "lg", ty := .bv p' }], by simp⟩, id⟩
          subst hcs
          have hmk : t.mask < p'.modulus := by
            unfold W.mask; rw [w_mod, w_mod]
            have := Nat.pow_lt_pow_right (a := 2) (by decide) hmask.1; omega
          have hval' := (tv (Nat.le_of_lt hgt)).1 hgt hmask.1 hmask.2
          refine ⟨(σ'.set s.next (Xp % 2 ^ p'.bits)).set dst (truncNat t X), ⟨3, ?_, by simp⟩,
            Rel.set hRO hR hdt hv hr (get_set_self _ _ _) ?_⟩
          · have hmk' : 2 ^ t.bits - 1 < 2 ^ p'.bits := hmk
            simp only [exec, hxp, truncNat, w_mod, opnd_set_local, imm, opnd_imm, Interp.binNat,
              W.mask]
            rw [Nat.mod_eq_of_lt hmk', hval']
          · intro y hy hy'
            simp [repIds] at hy'
            rw [get_set_ne _ _ (Ne.symm hy'), get_set_ne _ _ (by omega)]
        · next hmask =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmask
          refine step_one hRO hR hr hdt hv (ext_code_eq hext (emit_ext hrun4)) ?_
          simp only [exec, hxp, truncNat, w_mod]
          rw [(tv (Nat.le_of_lt hgt)).2.1 hgt hmask]
      · next hgt =>
        split at hrun4
        · next heq =>
          have := W.eq_of_beq' heq; subst this
          split at hrun4
          · next hmask =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hmask
            have hmk : t.mask < p.modulus := by
              unfold W.mask; rw [w_mod, w_mod]
              have := Nat.pow_lt_pow_right (a := 2) (by decide) hmask.1; omega
            refine step_one hRO hR hr hdt hv (ext_code_eq hext (emit_ext hrun4)) ?_
            have hmk' : 2 ^ t.bits - 1 < 2 ^ p.bits := hmk
            simp only [exec, hxp, imm, opnd_imm, Interp.binNat, W.mask, w_mod]
            rw [Nat.mod_eq_of_lt hmk', (tv (Nat.le_refl _)).2.2.1 rfl hmask.1 hmask.2, hval]
          · next hmask =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hmask
            refine step_one hRO hR hr hdt hv (ext_code_eq hext (emit_ext hrun4)) ?_
            simp only [exec, hxp]
            rw [(tv (Nat.le_refl _)).2.2.2 rfl hmask, hval]
        · exact absurd hrun4 lfail_ok
    cases A with
    | two x0 x1 =>
      simp only at hrun3
      simp only [LVHolds] at hAh
      obtain ⟨xp, s5, h5, hrun4⟩ := bind_ok.1 hrun3
      obtain ⟨rfl, rfl⟩ := pure_ok.1 h5
      have hfw : f = c.wide := by
        simp only [LVFor] at hAf
        cases hk : catV c f with
        | none => rw [hk] at hAf; exact hAf.elim
        | some k =>
          rw [hk] at hAf
          cases k <;> first | exact catV_pair hk | (obtain ⟨_, h⟩ := hAf; cases h)
      subst hfw
      exact branch x0 c.limb (X % c.limb.modulus) hAh.1 (Nat.mod_lt _ hm)
        (fun k hk => mod_mod_pow X hk) (Or.inr ⟨limb_lt_wide hc, hpl⟩) hrun4
    | one y q =>
      simp only at hrun3
      simp only [LVHolds] at hAh
      obtain ⟨xp, s5, h5, hrun4⟩ := bind_ok.1 hrun3
      obtain ⟨rfl, rfl⟩ := pure_ok.1 h5
      obtain ⟨hfq, -⟩ := one_src hc hAf
      exact branch y q X hAh (Nat.lt_of_lt_of_le hXf (Nat.pow_le_pow_right (by decide) hfq))
        (fun _ _ => rfl) (Or.inl rfl) hrun4
    | ptr _ =>
      simp only at hrun3
      obtain ⟨_, _, h, _⟩ := bind_ok.1 hrun3; exact absurd h lfail_ok
    | vec _ _ =>
      simp only at hrun3
      obtain ⟨_, _, h, _⟩ := bind_ok.1 hrun3; exact absurd h lfail_ok
  | _ => cases A <;> bad hrun3

end StepLemmas

section Sel

/-- A branch of a rewrite that fails. -/
local macro "bad" h:ident : tactic => `(tactic| (simp only at $h:ident; exact absurd $h lfail_ok))

variable {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}
  {results : List VTy} {call' : Oracle}

/-- A single read local is the local of a one-local representation. -/
theorem rd_one (hRO : RepsOK c tm reps N K) {o x : Operand} {w : W} {s s' : LSt}
    (hs : s.reps = reps) (hrun : rd o c s = .ok (.one x w, s')) :
    ∀ i, x = .local i → ∃ w', reps[i]? = some (.one i w') := by
  intro i hi
  subst hi
  cases o with
  | imm w0 n =>
    unfold rd at hrun
    obtain ⟨k, s1, hk, hrun1⟩ := bind_ok.1 hrun
    cases k with
    | narrow => obtain ⟨h, -⟩ := pure_ok.1 hrun1; cases h
    | native => obtain ⟨h, -⟩ := pure_ok.1 hrun1; cases h
    | pair =>
      obtain ⟨c', s2, hc', hrun2⟩ := bind_ok.1 hrun1
      try dsimp only at hrun2
      obtain ⟨h, -⟩ := pure_ok.1 hrun2; cases h
  | «local» y =>
    unfold rd at hrun
    obtain ⟨r, s1, h1, hrun1⟩ := bind_ok.1 hrun
    obtain ⟨h1, rfl⟩ := repOf_ok.1 h1
    rw [hs] at h1
    cases r with
    | one j w' =>
      obtain ⟨h, -⟩ := pure_ok.1 hrun1; cases h
      have := (rep_lo hRO h1).2.1 i w rfl
      subst this
      exact ⟨w, h1⟩
    | ptr j => obtain ⟨h, -⟩ := pure_ok.1 hrun1; cases h
    | two a b => obtain ⟨h, -⟩ := pure_ok.1 hrun1; cases h
    | vec j t => obtain ⟨h, -⟩ := pure_ok.1 hrun1; cases h

/-- `cond_spec`, and the condition is a fresh local, an immediate, or the local of a
one-local representation. -/
theorem cond_fresh (hRO : RepsOK c tm reps N K) {o r : Operand} {s s1 : LSt}
    (hs : s.reps = reps) (hrun : Legalize.cond o c s = .ok (r, s1)) :
    ∀ i, r = .local i → s.next ≤ i ∨ ∃ w, reps[i]? = some (.one i w) := by
  intro i hi
  unfold Legalize.cond at hrun
  obtain ⟨c', s2, hc', hrun1⟩ := bind_ok.1 hrun
  obtain ⟨e1, e2⟩ := read_ok.1 hc'
  subst c' s2
  obtain ⟨A, s3, hA, hrun2⟩ := bind_ok.1 hrun1
  have hs3 : s3 = s := by
    cases o with
    | imm w n =>
      unfold rd at hA
      obtain ⟨k, s1, hk, h1⟩ := bind_ok.1 hA
      obtain ⟨-, rfl⟩ := catOf_ok.1 hk
      cases k with
      | narrow => obtain ⟨-, rfl⟩ := pure_ok.1 h1; rfl
      | native => obtain ⟨-, rfl⟩ := pure_ok.1 h1; rfl
      | pair =>
        obtain ⟨c', s2, hc', h2⟩ := bind_ok.1 h1
        obtain ⟨-, rfl⟩ := read_ok.1 hc'
        try dsimp only at h2
        obtain ⟨-, rfl⟩ := pure_ok.1 h2; rfl
    | «local» y =>
      unfold rd at hA
      obtain ⟨r', s1, h1, h2⟩ := bind_ok.1 hA
      obtain ⟨-, rfl⟩ := repOf_ok.1 h1
      cases r' <;> (obtain ⟨-, rfl⟩ := pure_ok.1 h2; rfl)
  subst s3
  cases A with
  | one x w =>
    simp only at hrun2
    split at hrun2
    · obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun2
      exact Or.inr (rd_one hRO hs hA i hi)
    · rw [bn_run] at hrun2; cases hrun2
      cases hi; exact Or.inl (Nat.le_refl _)
  | two a b =>
    simp only at hrun2
    obtain ⟨t1, s4, h4, hrun3⟩ := bind_ok.1 hrun2
    rw [bn_run] at h4; cases h4
    rw [bn_run] at hrun3; cases hrun3
    cases hi; exact Or.inl (Nat.le_succ _)
  | ptr x => simp only at hrun2; exact absurd hrun2 lfail_ok
  | vec x ty => simp only at hrun2; exact absurd hrun2 lfail_ok

theorem stepOK_select (hc : CfgOK c) (hRO : RepsOK c tm reps N K) (dst : LocalId) (ty : VTy)
    (x a b : Operand) : StepOK c tm reps K results call' (.select dst ty x a b) := by
  intro s s1 cs σ σ' d v hs hK hrun hext hR hty hp hsv
  simp only [stepVal] at hsv
  cases hx : opnd σ x with
  | none => rw [hx] at hsv; cases hsv
  | some vc =>
  cases ha : opnd σ a with
  | none => rw [hx, ha] at hsv; cases hsv
  | some va =>
  cases hb : opnd σ b with
  | none => rw [hx, ha, hb] at hsv; cases hsv
  | some vb =>
  rw [hx, ha, hb] at hsv; simp only [Option.some.injEq, Prod.mk.injEq] at hsv
  obtain ⟨rfl, rfl⟩ := hsv
  obtain ⟨⟨w0, hxt⟩, hat, hbt, hdt⟩ := hty
  have hv : TyVal (some ty) (if vc ≠ 0 then va else vb) := by
    split
    · exact opnd_ty hR ha hat
    · exact opnd_ty hR hb hbt
  unfold legInst at hrun
  obtain ⟨c', s2, hc', hrun1⟩ := bind_ok.1 hrun
  obtain ⟨e1, e2⟩ := read_ok.1 hc'; subst c' s2
  obtain ⟨cv, s3, h3, hrun2⟩ := bind_ok.1 hrun1
  obtain ⟨csc, ec, hsc⟩ := cond_spec hc hRO hR hx hxt hs h3
  have hcf := cond_fresh hRO hs h3
  obtain ⟨σ3, u, rc, ac, hcv, huv⟩ := hsc call'
  have hR3 := Rel.agree hRO hR ac hK
  have hs3 : s3.reps = reps := ec.reps.trans hs
  have hK3 : K ≤ s.next := hK
  obtain ⟨r, s4, hr0, hrun3⟩ := bind_ok.1 hrun2
  obtain ⟨hr, e4⟩ := repOf_ok.1 hr0; subst s4
  obtain ⟨A, s5, hA, hrun4⟩ := bind_ok.1 hrun3
  obtain ⟨e5, hAh, hAf, -⟩ := rd_spec hc hR3 hRO ha hat hs3 hA
  subst s5
  obtain ⟨B, s6, hB, hrun5⟩ := bind_ok.1 hrun4
  obtain ⟨e6, hBh, hBf, -⟩ := rd_spec hc hR3 hRO hb hbt hs3 hB
  subst s6
  rw [hs3] at hr
  have hsel : (if u ≠ 0 then va else vb) = (if vc ≠ 0 then va else vb) := by
    by_cases h : vc ≠ 0
    · simp [h, huv.2 h]
    · have : ¬ u ≠ 0 := fun h' => h (huv.1 h')
      simp only [h, this, ↓reduceIte]
  -- one instruction after the condition's code
  have one : ∀ (i : Inst) (r' : Rep), reps[dst]? = some r' → RepHolds c.limb (σ3.set dst
      (if vc ≠ 0 then va else vb)) r' (if vc ≠ 0 then va else vb) →
      (∀ y, y ∉ repIds r' → (σ3.set dst (if vc ≠ 0 then va else vb)).env[y]? = σ3.env[y]?) →
      emitL i c s3 = .ok ((), s1) →
      exec call' 2 [i] σ3 = .next (σ3.set dst (if vc ≠ 0 then va else vb)) →
      ∃ σ1, Reach call' cs σ' (.next σ1) ∧
        LegalizeSound.Rel c tm reps (σ.set dst (if vc ≠ 0 then va else vb)) σ1 := by
    intro i r' hr' hh hfr hem hex
    have := ext_code_eq hext (ec.trans (emit_ext hem)); subst this
    exact ⟨_, reach_seq rc ⟨2, hex, by simp⟩,
      Rel.set hRO hR3 hdt hv hr' hh fun y _ hy => hfr y hy⟩
  cases r with
  | one d' p =>
    have e := (rep_lo hRO hr).2.1 d' p rfl; subst d'
    cases A with
    | one x' q =>
      cases B with
      | one y' q' =>
        simp only at hrun5; simp only [LVHolds] at hAh hBh
        exact one _ _ hr (get_set_self _ _ _)
          (fun y hy => get_set_ne _ _ (by simp [repIds] at hy; exact Ne.symm hy)) hrun5
          (by simp only [exec, hcv, hAh, hBh, hsel])
      | _ => bad hrun5
    | _ => cases B <;> bad hrun5
  | ptr d' =>
    have e := (rep_lo hRO hr).2.2.1 d' rfl; subst d'
    cases A with
    | ptr x' =>
      cases B with
      | ptr y' =>
        simp only at hrun5; simp only [LVHolds] at hAh hBh
        exact one _ _ hr (get_set_self _ _ _)
          (fun y hy => get_set_ne _ _ (by simp [repIds] at hy; exact Ne.symm hy)) hrun5
          (by simp only [exec, hcv, hAh, hBh, hsel])
      | _ => bad hrun5
    | _ => cases B <;> bad hrun5
  | vec d' t' =>
    have e := (rep_lo hRO hr).2.2.2.2 d' t' rfl; subst d'
    cases A with
    | vec x' q =>
      cases B with
      | vec y' q' =>
        simp only at hrun5; simp only [LVHolds] at hAh hBh
        exact one _ _ hr (get_set_self _ _ _)
          (fun y hy => get_set_ne _ _ (by simp [repIds] at hy; exact Ne.symm hy)) hrun5
          (by simp only [exec, hcv, hAh, hBh, hsel])
      | _ => bad hrun5
    | _ => cases B <;> bad hrun5
  | two d0 d1 =>
    obtain ⟨e0, hN1, -⟩ := (rep_lo hRO hr).2.2.2.1 d0 d1 rfl
    have hdN := (rep_lo hRO hr).1
    subst d0
    cases A with
    | two x0 x1 =>
      cases B with
      | two y0 y1 =>
        simp only at hrun5; simp only [LVHolds] at hAh hBh
        have hx1 := rd_hi hRO hs3 hA
        have hy1 := rd_hi hRO hs3 hB
        have hcvne : cv ≠ .local dst := by
          intro e
          rcases hcf dst e with h | ⟨w, h⟩
          · exact absurd (Nat.lt_of_lt_of_le hdN (Nat.le_trans hRO.NK hK)) (Nat.not_lt.2 h)
          · rw [hr] at h; cases h
        have := ext_code_eq hext (ec.trans (emit2_ext hrun5)); subst this
        have hm := hc.limb_pos
        have hsel1 : (if u ≠ 0 then va % c.limb.modulus else vb % c.limb.modulus) =
            (if vc ≠ 0 then va else vb) % c.limb.modulus := by
          rw [← hsel]; split <;> rfl
        have hsel2 : (if u ≠ 0 then va / c.limb.modulus else vb / c.limb.modulus) =
            (if vc ≠ 0 then va else vb) / c.limb.modulus := by
          rw [← hsel]; split <;> rfl
        obtain ⟨σ1, r2, hR1⟩ := step_two (call' := call') hRO hR3 hr hdt hv rfl
          (show exec call' 3 [.select dst (.bv c.limb) cv x0 y0, .select d1 (.bv c.limb) cv x1 y1] σ3
            = _ by
            have hcv' : opnd (σ3.set dst ((if vc ≠ 0 then va else vb) % c.limb.modulus)) cv =
                some u := by rw [opnd_set_ne hcvne]; exact hcv
            have hx1' : opnd (σ3.set dst ((if vc ≠ 0 then va else vb) % c.limb.modulus)) x1 =
                some (va / c.limb.modulus) := by
              rw [opnd_set_ne (hi_ne_dst hRO hr hx1)]; exact hAh.2
            have hy1' : opnd (σ3.set dst ((if vc ≠ 0 then va else vb) % c.limb.modulus)) y1 =
                some (vb / c.limb.modulus) := by
              rw [opnd_set_ne (hi_ne_dst hRO hr hy1)]; exact hBh.2
            simp only [exec, hcv, hAh.1, hBh.1, hsel1, hcv', hx1', hy1', hsel2])
        exact ⟨σ1, reach_seq rc r2, hR1⟩
      | _ => bad hrun5
    | _ => cases B <;> bad hrun5

end Sel

/-! ## The pair algorithms compute the wide operations -/

/-- A pair of limbs as a number. -/
def jn {nb : Nat} (p : BitVec nb × BitVec nb) : Nat := p.2.toNat * 2 ^ nb + p.1.toNat

/-- The pair algorithms, run with an agreeing `Id` instance, compute the wide operation:
the correctness lemmas of `LegalizeProofs`, at the limb width of the configuration. -/
structure PairOK (c : Cfg) (nb : Nat) (o : LimbOps Id (BitVec nb) (BitVec 32)) : Prop where
  add : ∀ x y, jn (Limb.pairAdd o x y) = binNat .add c.wide (jn x) (jn y)
  sub : ∀ x y, jn (Limb.pairSub o x y) = binNat .sub c.wide (jn x) (jn y)
  mul : ∀ (mh : BitVec nb → BitVec nb → Id (BitVec nb)),
    (∀ a b, (mh a b).toNat = binNat .mulhiU c.limb a.toNat b.toNat) →
    ∀ x y, jn (Limb.pairMul o mh x y) = binNat .mul c.wide (jn x) (jn y)
  shl : ∀ x (n : BitVec nb), n.toNat < c.wide.bits →
    jn (Limb.pairShift o true x n) = binNat .shl c.wide (jn x) n.toNat
  lshr : ∀ x (n : BitVec nb), n.toNat < c.wide.bits →
    jn (Limb.pairShift o false x n) = binNat .lshr c.wide (jn x) n.toNat
  cmp : ∀ k x y, (Limb.pairCmp o k x y).toNat =
    binNat (Legalize.Proofs.Cmp.toBinOp k) c.wide (jn x) (jn y)
  band : ∀ x y : BitVec nb × BitVec nb, jn (x.1 &&& y.1, x.2 &&& y.2) = jn x &&& jn y
  bor : ∀ x y : BitVec nb × BitVec nb, jn (x.1 ||| y.1, x.2 ||| y.2) = jn x ||| jn y
  bxor : ∀ x y : BitVec nb × BitVec nb, jn (x.1 ^^^ y.1, x.2 ^^^ y.2) = jn x ^^^ jn y

section PairInst
open Clever.Flow.Legalize.Proofs

theorem jn64 (p : BitVec 64 × BitVec 64) : jn p = (join p).toNat := by
  rw [join_toNat]; rfl

theorem jn32 (p : BitVec 32 × BitVec 32) : jn p = (join32 p).toNat := by
  rw [join32_toNat]; rfl

theorem pairOK64 (c : Cfg) (hl : c.limb = .w64) (hw : c.wide = .w128) : PairOK c 64 bvOps := by
  obtain ⟨t, L, wd, bw, nr, nt, km, kv, kf, fn, sm⟩ := c
  simp only at hl hw; subst hl hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; rw [jn64, jn64, jn64, pairAdd_correct, wide_add]
  · intro x y; rw [jn64, jn64, jn64, pairSub_correct, wide_sub]
  · intro mh hmh x y
    have hmh' : ∀ a b, mh a b = mulhiSpec a b := fun a b =>
      BitVec.eq_of_toNat_eq (by rw [hmh, limb_mulhi])
    rw [jn64, jn64, jn64, pairMul_correct mh hmh', wide_mul]
  · intro x n hn; rw [jn64, jn64, pairShl_correct x n hn, wide_shl]
  · intro x n hn; rw [jn64, jn64, pairShr_correct x n hn, wide_lshr]
  · intro k x y; rw [jn64, jn64, pairCmp_correct, wide_cmp]
  · intro x y; rw [jn64, jn64, jn64, (pairBitwise_correct x y).1, BitVec.toNat_and]
  · intro x y; rw [jn64, jn64, jn64, (pairBitwise_correct x y).2.1, BitVec.toNat_or]
  · intro x y; rw [jn64, jn64, jn64, (pairBitwise_correct x y).2.2, BitVec.toNat_xor]

theorem wide64_sub (x y : BitVec 64) : (x - y).toNat = binNat .sub .w64 x.toNat y.toNat := by
  have := x.isLt; have := y.isLt
  simp only [binNat, m64', BitVec.toNat_sub, Nat.reducePow]
  omega

theorem wide64_shl (x : BitVec 64) (n : Nat) : (x <<< n).toNat = binNat .shl .w64 x.toNat n := by
  simp only [binNat, m64', BitVec.toNat_shiftLeft]
  split
  · exact shl_ge _ _ 64 (by assumption)
  · rfl

theorem wide64_lshr (x : BitVec 64) (n : Nat) : (x >>> n).toNat = binNat .lshr .w64 x.toNat n := by
  simp only [binNat, BitVec.toNat_ushiftRight]
  split
  · exact shr_ge _ _ 64 x.isLt (by assumption)
  · rfl

theorem wide64_cmp (op : Cmp) (x y : BitVec 64) :
    (ofB (cmpSpec64 op x y)).toNat = binNat (Cmp.toBinOp op) .w64 x.toNat y.toNat := by
  cases op <;> simp only [cmpSpec64, Cmp.toBinOp, binNat, ofB_toNat, BitVec.ult, BitVec.ule] <;>
    congr 1 <;> rw [Bool.eq_iff_iff] <;> simp [BitVec.toNat_inj] <;> omega

theorem pairOK32 (c : Cfg) (hl : c.limb = .w32) (hw : c.wide = .w64) : PairOK c 32 bvOps32 := by
  obtain ⟨t, L, wd, bw, nr, nt, km, kv, kf, fn, sm⟩ := c
  simp only at hl hw; subst hl hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; rw [jn32, jn32, jn32, pairAdd32_correct, wide64_add]
  · intro x y; rw [jn32, jn32, jn32, pairSub32_correct, wide64_sub]
  · intro mh hmh x y
    have hmh' : ∀ a b, mh a b = mulhiSpec32 a b := fun a b =>
      BitVec.eq_of_toNat_eq (by rw [hmh, limb32_mulhi])
    rw [jn32, jn32, jn32, pairMul32_correct mh hmh', wide64_mul]
  · intro x n hn; rw [jn32, jn32, pairShl32_correct x n hn, wide64_shl]
  · intro x n hn; rw [jn32, jn32, pairShr32_correct x n hn, wide64_lshr]
  · intro k x y; rw [jn32, jn32, pairCmp32_correct, wide64_cmp]
  · intro x y; rw [jn32, jn32, jn32, (pairBitwise32_correct x y).1, BitVec.toNat_and]
  · intro x y; rw [jn32, jn32, jn32, (pairBitwise32_correct x y).2.1, BitVec.toNat_or]
  · intro x y; rw [jn32, jn32, jn32, (pairBitwise32_correct x y).2.2, BitVec.toNat_xor]

end PairInst

/-! ## Binary operations -/

section Bin

/-- A branch of a rewrite that fails. -/
local macro "bad" h:ident : tactic => `(tactic| (simp only at $h:ident; exact absurd $h lfail_ok))

variable {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}
  {results : List VTy} {call' : Oracle}

theorem BinOp.eq_of_beq' {a b : BinOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

instance : ReflBEq BinOp where
  rfl := by intro a; cases a <;> rfl

instance : LawfulBEq BinOp where
  eq_of_beq := BinOp.eq_of_beq'

theorem preB_bin {σ : State} {d : LocalId} {op : BinOp} {w : W} {a b : Operand} {y : Nat}
    (hp : preB c σ (.bin d op w a b) = true) (hb : opnd σ b = some y) :
    ((op = .shl ∨ op = .lshr) → w = c.wide → y < w.bits) ∧
    (op = .udiv → c.narrow.contains w → y ≠ 0) ∧
    (op.isSigned → ¬ c.narrow.contains w) := by
  simp only [preB, hb] at hp
  refine ⟨fun hop hw => ?_, fun hop hn => ?_, fun hsg hn => ?_⟩
  · subst hw
    rcases hop with rfl | rfl <;> simp_all
  · subst hop
    have hn' : w ∈ c.narrow := by simpa using hn
    simp [hn'] at hp
    exact hp
  · have hn' : w ∈ c.narrow := by simpa using hn
    cases op <;> simp [BinOp.isSigned] at hsg <;> simp [BinOp.isSigned] at hp <;>
      exact hp hn' 

theorem cfg_limb_ge (hc : CfgOK c) : 2 ≤ c.limb.modulus := by
  rcases hc.shape with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> decide

/-- Writing a comparison result (0 or 1) into any representation of `dst`. -/
theorem writeBool_spec (hc : CfgOK c) (hRO : RepsOK c tm reps N K) {σ σ1 : State}
    (hR : LegalizeSound.Rel c tm reps σ σ1) {dst : LocalId} {v : W}
    (hdt : tm.get? dst = some (.bv v)) {b : Operand} {R : Nat} (hR1 : R ≤ 1)
    (hb : opnd σ1 b = some R) {s s' : LSt} (hs : s.reps = reps) (hK : K ≤ s.next)
    (hrun : writeBool dst b c s = .ok ((), s')) :
    ∃ cs, Ext s s' cs ∧ ∀ call : Oracle, ∃ σ2, Reach call cs σ1 (.next σ2) ∧
      LegalizeSound.Rel c tm reps (σ.set dst R) σ2 := by
  have hv : TyVal (some (.bv v)) R := by
    have := Clever.Flow.Validate.two_le_modulus v; show R < v.modulus; omega
  unfold writeBool at hrun
  obtain ⟨c', s2, hc', hrun1⟩ := bind_ok.1 hrun
  obtain ⟨e1, e2⟩ := read_ok.1 hc'; subst c' s2
  obtain ⟨r, s3, hr0, hrun2⟩ := bind_ok.1 hrun1
  obtain ⟨hr, e3⟩ := repOf_ok.1 hr0; subst s3
  rw [hs] at hr
  cases r with
  | one d w =>
    have e := (rep_lo hRO hr).2.1 d w rfl; subst d
    simp only at hrun2
    have fin : ∀ i, emitL i c s = .ok ((), s') →
        (∀ call, exec call 2 [i] σ1 = .next (σ1.set dst R)) →
        ∃ cs, Ext s s' cs ∧ ∀ call : Oracle, ∃ σ2, Reach call cs σ1 (.next σ2) ∧
          LegalizeSound.Rel c tm reps (σ.set dst R) σ2 := fun i he hx =>
      ⟨[i], emit_ext he, fun call => ⟨_, ⟨2, hx call, by simp⟩, Rel.set hRO hR hdt hv hr
        (get_set_self _ _ _) fun y _ hy => get_set_ne _ _ (by simp [repIds] at hy; exact Ne.symm hy)⟩⟩
    split at hrun2
    · exact fin _ hrun2 fun call => by simp [exec, hb]
    · split at hrun2
      · exact fin _ hrun2 fun call => by simp [exec, hb]
      · refine fin _ hrun2 fun call => ?_
        have : R % w.modulus = R := Nat.mod_eq_of_lt (by
          have := Clever.Flow.Validate.two_le_modulus w; omega)
        simp [exec, hb, truncNat, this]
  | two d0 d1 =>
    obtain ⟨e0, hN1, -⟩ := (rep_lo hRO hr).2.2.2.1 d0 d1 rfl
    subst d0
    simp only at hrun2
    have hm := cfg_limb_ge hc
    have hRm : R < c.limb.modulus := by omega
    obtain ⟨z, s4, hz, hrun3⟩ := bind_ok.1 hrun2
    have hzv : ∃ cz, Ext s s4 cz ∧ ∀ call : Oracle, ∃ σz, Reach call cz σ1 (.next σz) ∧
        Agree s.next s4.next σ1 σz ∧ opnd σz z = some R := by
      unfold boolToLimb at hz
      obtain ⟨c', s5, hc'', hz1⟩ := bind_ok.1 hz
      obtain ⟨e1, e2⟩ := read_ok.1 hc''; subst c' s5
      unfold Legalize.zextL at hz1
      split at hz1
      · obtain ⟨rfl, rfl⟩ := pure_ok.1 hz1
        exact ⟨[], Ext.refl _, fun call => ⟨σ1, reach_nil, Agree.refl _ _ _, hb⟩⟩
      · obtain ⟨dz, s6, h6, h7⟩ := bind_ok.1 hz1
        cases h6
        obtain ⟨u, s8, h8, h9⟩ := bind_ok.1 h7
        rw [emitL_run] at h8; cases h8
        obtain ⟨rfl, rfl⟩ := pure_ok.1 h9
        refine ⟨[.zext s.next c.boolW c.limb b], ⟨rfl, Nat.le_succ _, by simp,
          ⟨[{ id := s.next, name := "lg", ty := .bv c.limb }], by simp⟩, id⟩,
          fun call => ⟨σ1.set s.next R, ⟨2, by simp [exec, hb], by simp⟩, ?_, opnd_set_local _ _ _⟩⟩
        intro q hq
        have hq' : q < s.next ∨ s.next + 1 ≤ q := hq
        exact get_set_ne _ _ (by omega)
    obtain ⟨cz, ez, hzs⟩ := hzv
    have e4 := emit2_ext hrun3
    refine ⟨cz ++ [.mov dst z, .mov d1 (imm c.limb 0)], ez.trans e4, fun call => ?_⟩
    obtain ⟨σz, rz, az, hzz⟩ := hzs call
    have hRz := Rel.agree hRO hR az hK
    obtain ⟨σ2, r2, hR2⟩ := step_two (call' := call) hRO hRz hr hdt hv rfl
      (show exec call 3 [.mov dst z, .mov d1 (imm c.limb 0)] σz = _ by
        simp only [exec, hzz, imm, opnd_imm, Nat.zero_mod, Nat.mod_eq_of_lt hRm,
          Nat.div_eq_of_lt hRm])
    exact ⟨σ2, reach_seq rz r2, hR2⟩
  | ptr d => simp only at hrun2; exact absurd hrun2 lfail_ok
  | vec d t => simp only at hrun2; exact absurd hrun2 lfail_ok

/-- Writing a fresh pair into the pair representation of `dst`. -/
theorem writeTwo_spec (hRO : RepsOK c tm reps N K) {σ σ1 : State}
    (hR : LegalizeSound.Rel c tm reps σ σ1) {dst : LocalId} {t : VTy}
    (hdt : tm.get? dst = some t) {p : Pair} {R : Nat} (hv : TyVal (some t) R)
    (h1 : opnd σ1 p.1 = some (R % c.limb.modulus)) (h2 : opnd σ1 p.2 = some (R / c.limb.modulus))
    (hfr : OpAbove K p.2) {s s' : LSt} (hs : s.reps = reps)
    (hrun : writeTwo dst p c s = .ok ((), s')) :
    ∃ cs, Ext s s' cs ∧ ∀ call : Oracle, ∃ σ2, Reach call cs σ1 (.next σ2) ∧
      LegalizeSound.Rel c tm reps (σ.set dst R) σ2 := by
  unfold writeTwo at hrun
  obtain ⟨r, s3, hr0, hrun2⟩ := bind_ok.1 hrun
  obtain ⟨hr, e3⟩ := repOf_ok.1 hr0; subst s3
  rw [hs] at hr
  cases r with
  | two d0 d1 =>
    obtain ⟨e0, hN1, -⟩ := (rep_lo hRO hr).2.2.2.1 d0 d1 rfl
    have hdN := (rep_lo hRO hr).1
    subst d0
    simp only at hrun2
    have hne : p.2 ≠ .local dst := by
      intro e; rw [e] at hfr; simp only [OpAbove] at hfr
      exact absurd (Nat.lt_of_lt_of_le hdN (Nat.le_trans hRO.NK hfr)) (Nat.lt_irrefl _)
    refine ⟨_, emit2_ext hrun2, fun call => ?_⟩
    exact step_two (call' := call) hRO hR hr hdt hv rfl (by
      have h2' : opnd (σ1.set dst (R % c.limb.modulus)) p.2 = some (R / c.limb.modulus) := by
        rw [opnd_set_ne hne]; exact h2
      simp only [exec, h1, h2'])
  | _ => simp only at hrun2; exact absurd hrun2 lfail_ok

/-- `pairBin op` on the limbs of `X` and `Y` writes the limbs of `binNat op W X Y` into
fresh locals (for every oracle `call` the code may need: the division helper). -/
def PairBinOK (c : Cfg) (call : Oracle) (op : BinOp) : Prop :=
  ∀ (s : LSt) (a b r : Pair) (s' : LSt) (X Y : Nat) (old : Ins),
    X < c.wide.modulus → Y < c.wide.modulus → ((op = .shl ∨ op = .lshr) → Y < c.wide.bits) →
    Gets old a.1 (X % c.limb.modulus) → Gets old a.2 (X / c.limb.modulus) →
    Gets old b.1 (Y % c.limb.modulus) → Gets old b.2 (Y / c.limb.modulus) →
    BelowAll s.next old → pairBin op a b c s = .ok (r, s') →
    ∃ cs, Ext s s' cs ∧ OpAbove s.next r.1 ∧ OpAbove s.next r.2 ∧
      ∀ σ, Holds σ old → ∃ σ1, Reach call cs σ (.next σ1) ∧ Agree s.next s'.next σ σ1 ∧
        opnd σ1 r.1 = some (binNat op c.wide X Y % c.limb.modulus) ∧
        opnd σ1 r.2 = some (binNat op c.wide X Y / c.limb.modulus)

theorem jn_split {nb : Nat} (p : BitVec nb × BitVec nb) :
    jn p % 2 ^ nb = p.1.toNat ∧ jn p / 2 ^ nb = p.2.toNat := by
  have h1 := p.1.isLt
  have hp : 0 < 2 ^ nb := Nat.two_pow_pos nb
  unfold jn
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h1, Nat.zero_add]

/-- The limbs of a wide value as bit vectors of the limb width. -/
def limbsOf (nb X : Nat) : BitVec nb × BitVec nb :=
  (BitVec.ofNat nb (X % 2 ^ nb), BitVec.ofNat nb (X / 2 ^ nb))

theorem limbsOf_spec {nb X : Nat} (hX : X < 2 ^ nb * 2 ^ nb) :
    (limbsOf nb X).1.toNat = X % 2 ^ nb ∧ (limbsOf nb X).2.toNat = X / 2 ^ nb ∧
      jn (limbsOf nb X) = X := by
  have hp : 0 < 2 ^ nb := Nat.two_pow_pos nb
  have h1 : X % 2 ^ nb < 2 ^ nb := Nat.mod_lt _ hp
  have h2 : X / 2 ^ nb < 2 ^ nb := Nat.div_lt_of_lt_mul hX
  have e1 : (limbsOf nb X).1.toNat = X % 2 ^ nb := by
    simp only [limbsOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  have e2 : (limbsOf nb X).2.toNat = X / 2 ^ nb := by
    simp only [limbsOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  refine ⟨e1, e2, ?_⟩
  unfold jn; rw [e1, e2]
  have := Nat.div_add_mod X (2 ^ nb)
  rw [Nat.mul_comm] at this; exact this

/-- A pair rewrite simulated (`Sim`) with values that `PairOK` relates to the wide
operation satisfies `PairBinOK`. -/
theorem pbok_of_sim {nb : Nat} {o : LimbOps Id (BitVec nb) (BitVec 32)} (hA : Agrees c nb o)
    (hc : CfgOK c) {op : BinOp} {call : Oracle}
    (k : Pair → Pair → LM Pair) (hk : ∀ a b s, pairBin op a b c s = k a b c s)
    (P : BitVec nb × BitVec nb → BitVec nb × BitVec nb → BitVec nb × BitVec nb)
    (hP : ∀ X Y, X < c.wide.modulus → Y < c.wide.modulus → ((op = .shl ∨ op = .lshr) → Y < c.wide.bits) →
      jn (P (limbsOf nb X) (limbsOf nb Y)) = binNat op c.wide X Y)
    (hsim : ∀ (old : Ins) (a b : Pair) (x y : BitVec nb × BitVec nb),
      Gets ([] ++ old) a.1 x.1.toNat → Gets ([] ++ old) a.2 x.2.toNat →
      Gets ([] ++ old) b.1 y.1.toNat → Gets ([] ++ old) b.2 y.2.toNat →
      ∀ n0, Sim c 0 n0 old [] (k a b) (fun r => (r.1, (P x y).1.toNat) :: (r.2, (P x y).2.toNat) :: [])) :
    PairBinOK c call op := by
  intro s a b r s' X Y old hX hY hsh ha1 ha2 hb1 hb2 hbel hrun
  have hnb := hA.width
  have hm : c.limb.modulus = 2 ^ nb := by rw [w_mod, hnb]
  have hmm : c.wide.modulus = 2 ^ nb * 2 ^ nb := by rw [hc.wide_mod, hm]
  obtain ⟨xa1, xa2, xj⟩ := limbsOf_spec (nb := nb) (X := X) (hmm ▸ hX)
  obtain ⟨ya1, ya2, yj⟩ := limbsOf_spec (nb := nb) (X := Y) (hmm ▸ hY)
  rw [hm] at ha1 ha2 hb1 hb2
  rw [hk] at hrun
  have hs := hsim old a b (limbsOf nb X) (limbsOf nb Y) (by rw [xa1]; exact ha1)
    (by rw [xa2]; exact ha2) (by rw [ya1]; exact hb1) (by rw [ya2]; exact hb2) s.next
  obtain ⟨cs, e, -, sp, x⟩ := hs s r s' (Nat.le_refl _) hbel (fun _ h => by cases h)
    (fun _ h => by cases h) hrun
  have hv := hP X Y hX hY hsh
  obtain ⟨j1, j2⟩ := jn_split (P (limbsOf nb X) (limbsOf nb Y))
  rw [hv] at j1 j2
  refine ⟨cs, e, ?_, ?_, fun σ hso => ?_⟩
  · rcases sp _ (List.mem_cons_self ..) with h | h
    · cases hr : r.1 with
      | imm _ _ => trivial
      | «local» i => rw [hr] at h; exact absurd h (Nat.not_lt_zero _)
    · exact h
  · rcases sp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with h | h
    · cases hr : r.2 with
      | imm _ _ => trivial
      | «local» i => rw [hr] at h; exact absurd h (Nat.not_lt_zero _)
    · exact h
  · obtain ⟨σ1, r1, a1, h1⟩ := x call σ hso (fun _ h => by cases h)
    refine ⟨σ1, r1, a1, ?_, ?_⟩
    · rw [hm, j1]; exact h1 _ (List.mem_cons_self ..)
    · rw [hm, j2]; exact h1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- `pbok_of_sim` with the values of the limbs as numbers: a pair rewrite simulated (`Sim`)
with the limbs of the wide operation satisfies `PairBinOK`. -/
theorem pbok_of_simN {op : BinOp} {call : Oracle}
    (k : Pair → Pair → LM Pair) (hk : ∀ a b s, pairBin op a b c s = k a b c s)
    (hsim : ∀ (old : Ins) (a b : Pair) (X Y : Nat), X < c.wide.modulus → Y < c.wide.modulus →
      ((op = .shl ∨ op = .lshr) → Y < c.wide.bits) →
      Gets old a.1 (X % c.limb.modulus) → Gets old a.2 (X / c.limb.modulus) →
      Gets old b.1 (Y % c.limb.modulus) → Gets old b.2 (Y / c.limb.modulus) →
      ∀ n0, Sim c 0 n0 old [] (k a b) (fun r =>
        [(r.1, binNat op c.wide X Y % c.limb.modulus), (r.2, binNat op c.wide X Y / c.limb.modulus)])) :
    PairBinOK c call op := by
  intro s a b r s' X Y old hX hY hsh ha1 ha2 hb1 hb2 hbel hrun
  rw [hk] at hrun
  obtain ⟨cs, e, -, sp, x⟩ := hsim old a b X Y hX hY hsh ha1 ha2 hb1 hb2 s.next s r s'
    (Nat.le_refl _) hbel (fun _ h => by cases h) (fun _ h => by cases h) hrun
  refine ⟨cs, e, ?_, ?_, fun σ hso => ?_⟩
  · rcases sp _ (List.mem_cons_self ..) with h | h
    · cases hr : r.1 with
      | imm _ _ => trivial
      | «local» i => rw [hr] at h; exact absurd h (Nat.not_lt_zero _)
    · exact h
  · rcases sp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with h | h
    · cases hr : r.2 with
      | imm _ _ => trivial
      | «local» i => rw [hr] at h; exact absurd h (Nat.not_lt_zero _)
    · exact h
  · obtain ⟨σ1, r1, a1, h1⟩ := x call σ hso (fun _ h => by cases h)
    exact ⟨σ1, r1, a1, h1 _ (List.mem_cons_self ..),
      h1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

theorem read_run (c : Cfg) (s : LSt) : (read : LM Cfg) c s = .ok (c, s) := rfl

theorem mulhiLimb_run (a b : Operand) (c : Cfg) (s : LSt) :
    mulhiLimb a b c s = (if c.keepMulhi then bn .mulhiU c.limb a b c s
      else if c.shortMulhi then Limb.mulhiShort (opsOf c) a b c s
      else Limb.mulhiSum (opsOf c) a b c s) := by
  unfold mulhiLimb
  simp only [run_bind, read_run]
  by_cases h : c.keepMulhi = true
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [run_bind, read_run]
    by_cases h2 : c.shortMulhi = true
    · simp only [h2, ↓reduceIte]; rw [run_bind, limbOps_run]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rw [run_bind, limbOps_run]

theorem Sim.congr {α : Type} {b n : Nat} {old new : Ins} {k k' : LM α} {post : α → Ins}
    (h : ∀ s, k c s = k' c s) (h' : Sim c b n old new k' post) : Sim c b n old new k post := by
  intro s a s' hn ho hb hs hrun; rw [h] at hrun; exact h' s a s' hn ho hb hs hrun

section Mulhi
variable {nb : Nat} {o : LimbOps Id (BitVec nb) (BitVec 32)}

/-- `mulhiLimb`, whichever way the configuration expands it, computes the high limb of the
limb product. -/
theorem lsim_mulhiLimb (hA : Agrees c nb o) {b0 n0 : Nat} {old new : Ins} {a a' : Operand}
    {x y : BitVec nb} (h1 : Gets (new ++ old) a x.toNat) (h2 : Gets (new ++ old) a' y.toNat) :
    Sim c b0 n0 old new (mulhiLimb a a')
      (fun d => (d, binNat .mulhiU c.limb x.toNat y.toNat) :: new) := by
  refine Sim.congr (k' := if c.keepMulhi then bn .mulhiU c.limb a a'
      else if c.shortMulhi then Limb.mulhiShort (opsOf c) a a'
      else Limb.mulhiSum (opsOf c) a a') (fun s => by
        rw [mulhiLimb_run]; split
        · rfl
        · split <;> rfl) ?_
  by_cases hk : c.keepMulhi = true
  · simp only [hk, ↓reduceIte]
    exact Sim.congr (fun _ => rfl) (sim_bn h1 h2)
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : c.shortMulhi = true
    · simp only [hs, ↓reduceIte]
      rw [← hA.mulhiShort]
      exact Sim.congr (fun _ => rfl) (lsim_mulhiShort hA h1 h2)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rw [← hA.mulhiSum]
      exact Sim.congr (fun _ => rfl) (lsim_mulhiSum hA h1 h2)

end Mulhi

section Insts
variable {nb : Nat} {o : LimbOps Id (BitVec nb) (BitVec 32)} {call : Oracle}

theorem jn_limbs (hA : Agrees c nb o) (hc : CfgOK c) {X : Nat} (hX : X < c.wide.modulus) :
    jn (limbsOf nb X) = X := by
  have hm : c.limb.modulus = 2 ^ nb := by rw [w_mod, hA.width]
  exact (limbsOf_spec (by rw [← hm, ← hc.wide_mod]; exact hX)).2.2

theorem pbok_add (hA : Agrees c nb o) (hP : PairOK c nb o) (hc : CfgOK c) :
    PairBinOK c call .add :=
  pbok_of_sim hA hc (fun a b => Limb.pairAdd (opsOf c) a b) (fun _ _ _ => rfl) (Limb.pairAdd o)
    (fun X Y hX hY _ => by rw [hP.add, jn_limbs hA hc hX, jn_limbs hA hc hY])
    (fun old a b x y h1 h2 h3 h4 n0 => lsim_pairAdd hA h1 h2 h3 h4)

theorem pbok_sub (hA : Agrees c nb o) (hP : PairOK c nb o) (hc : CfgOK c) :
    PairBinOK c call .sub :=
  pbok_of_sim hA hc (fun a b => Limb.pairSub (opsOf c) a b) (fun _ _ _ => rfl) (Limb.pairSub o)
    (fun X Y hX hY _ => by rw [hP.sub, jn_limbs hA hc hX, jn_limbs hA hc hY])
    (fun old a b x y h1 h2 h3 h4 n0 => lsim_pairSub hA h1 h2 h3 h4)

/-- The high limb of a limb product, as a limb. -/
def mhOf (c : Cfg) (nb : Nat) (x y : BitVec nb) : Id (BitVec nb) :=
  BitVec.ofNat nb (binNat .mulhiU c.limb x.toNat y.toNat)

theorem mhOf_toNat (hA : Agrees c nb o) (x y : BitVec nb) :
    (mhOf c nb x y).toNat = binNat .mulhiU c.limb x.toNat y.toNat := by
  have hl : binNat .mulhiU c.limb x.toNat y.toNat < 2 ^ nb := by
    have := Clever.Flow.Validate.binNat_lt .mulhiU c.limb x.toNat y.toNat
      (by rw [w_mod, ← hA.width]; exact x.isLt) (by rw [w_mod, ← hA.width]; exact y.isLt)
    rwa [w_mod, ← hA.width] at this
  simp only [mhOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]

theorem pbok_mul (hA : Agrees c nb o) (hP : PairOK c nb o) (hc : CfgOK c) :
    PairBinOK c call .mul :=
  pbok_of_sim hA hc (fun a b => Limb.pairMul (opsOf c) mulhiLimb a b) (fun _ _ _ => rfl)
    (Limb.pairMul o (mhOf c nb))
    (fun X Y hX hY _ => by
      rw [hP.mul (mhOf c nb) (mhOf_toNat hA), jn_limbs hA hc hX, jn_limbs hA hc hY])
    (fun old a b x y h1 h2 h3 h4 n0 => lsim_pairMul hA (fun new' a a' x y g1 g2 => by
      rw [mhOf_toNat hA]; exact lsim_mulhiLimb hA g1 g2) h1 h2 h3 h4)

theorem shift_amt (hA : Agrees c nb o) (hc : CfgOK c) {Y : Nat} (hY : Y < c.wide.bits) :
    (limbsOf nb Y).1.toNat = Y := by
  have hm : c.limb.modulus = 2 ^ nb := by rw [w_mod, hA.width]
  have hYm : Y < 2 ^ nb := by
    have h1 := wide_bits hc
    have h2 : c.limb.bits < 2 ^ c.limb.bits := Nat.lt_two_pow_self
    have h3 : 2 * c.limb.bits ≤ 2 ^ c.limb.bits := by
      rcases hc.shape with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> decide
    rw [← hA.width] at h1 h3; omega
  simp only [limbsOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hYm]

theorem pbok_shl (hA : Agrees c nb o) (hP : PairOK c nb o) (hc : CfgOK c) :
    PairBinOK c call .shl :=
  pbok_of_sim hA hc (fun a b => Limb.pairShift (opsOf c) true a b.1) (fun _ _ _ => rfl)
    (fun x y => Limb.pairShift o true x y.1)
    (fun X Y hX hY hsh => by
      have hy := hsh (Or.inl rfl)
      rw [hP.shl _ _ (by rw [shift_amt hA hc hy]; exact hy), jn_limbs hA hc hX,
        shift_amt hA hc hy])
    (fun old a b x y h1 h2 h3 h4 n0 => lsim_pairShift hA true h1 h2 h3)

theorem pbok_lshr (hA : Agrees c nb o) (hP : PairOK c nb o) (hc : CfgOK c) :
    PairBinOK c call .lshr :=
  pbok_of_sim hA hc (fun a b => Limb.pairShift (opsOf c) false a b.1) (fun _ _ _ => rfl)
    (fun x y => Limb.pairShift o false x y.1)
    (fun X Y hX hY hsh => by
      have hy := hsh (Or.inr rfl)
      rw [hP.lshr _ _ (by rw [shift_amt hA hc hy]; exact hy), jn_limbs hA hc hX,
        shift_amt hA hc hy])
    (fun old a b x y h1 h2 h3 h4 n0 => lsim_pairShift hA false h1 h2 h3)

/-- `and or xor` on pairs: limb by limb. -/
theorem pbok_bitwise (hA : Agrees c nb o) (hc : CfgOK c) (op : BinOp)
    (f : BitVec nb → BitVec nb → BitVec nb) (g : Nat → Nat → Nat)
    (hk : ∀ a b s, pairBin op a b c s =
      (do pure (← bn op c.limb a.1 b.1, ← bn op c.limb a.2 b.2) : LM Pair) c s)
    (hbin : ∀ (w : W) (u v : Nat), binNat op w u v = g u v)
    (hf : ∀ u v : BitVec nb, (f u v).toNat = g u.toNat v.toNat)
    (hj : ∀ x y : BitVec nb × BitVec nb, jn (f x.1 y.1, f x.2 y.2) = g (jn x) (jn y)) :
    PairBinOK c call op :=
  pbok_of_sim hA hc (fun a b => (do pure (← bn op c.limb a.1 b.1, ← bn op c.limb a.2 b.2) : LM Pair))
    hk (fun x y => (f x.1 y.1, f x.2 y.2))
    (fun X Y hX hY _ => by rw [hj, jn_limbs hA hc hX, jn_limbs hA hc hY, hbin])
    (fun old a b x y h1 h2 h3 h4 n0 => by
      refine Sim.bind (sim_bnv (v := (f x.1 y.1).toNat) h1 h3 (by rw [hbin, hf])) fun r1 => ?_
      refine Sim.bind (sim_bnv (v := (f x.2 y.2).toNat) (Gets.tail h2) (Gets.tail h4)
        (by rw [hbin, hf])) fun r2 => ?_
      refine Sim.pure fun p hp => Or.inl ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_self ..)

theorem pbok_and (hA : Agrees c nb o) (hP : PairOK c nb o) (hc : CfgOK c) :
    PairBinOK c call .and :=
  pbok_bitwise hA hc .and (· &&& ·) (· &&& ·) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun u v => BitVec.toNat_and u v) hP.band

theorem pbok_or (hA : Agrees c nb o) (hP : PairOK c nb o) (hc : CfgOK c) :
    PairBinOK c call .or :=
  pbok_bitwise hA hc .or (· ||| ·) (· ||| ·) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun u v => BitVec.toNat_or u v) hP.bor

theorem pbok_xor (hA : Agrees c nb o) (hP : PairOK c nb o) (hc : CfgOK c) :
    PairBinOK c call .xor :=
  pbok_bitwise hA hc .xor (· ^^^ ·) (· ^^^ ·) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun u v => BitVec.toNat_xor u v) hP.bxor

end Insts

end Bin

/-- A narrow `shl`: the 32-bit shift, masked, for every amount. -/
theorem narrow_shl (w : W) (hw : Narrow w) (a b : Nat) (ha : a < w.modulus) :
    binNat .and .w32 (binNat .shl .w32 a b) w.mask = binNat .shl w a b := by
  have hk := hw.bits_le
  by_cases hb : b < w.bits
  · have hbm : b < w.modulus := Nat.lt_of_lt_of_le hb (by
      rw [w_mod]; exact Nat.le_of_lt Nat.lt_two_pow_self)
    exact Clever.Flow.Legalize.Proofs.narrow_masked .shl w hw (by simp) a b ha hbm (fun _ => hb)
  · have h2 : b ≥ w.bits := by omega
    have hr : binNat .shl w a b = 0 := by simp only [binNat, ite_eq_left h2]
    rw [hr]
    simp only [binNat, Clever.Flow.Legalize.Proofs.and_mask]
    split
    · simp
    · rw [Clever.Flow.Legalize.Proofs.Narrow.mod_mod hw, w_mod, Nat.shiftLeft_eq]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 h2) (Nat.dvd_mul_left _ _))

section BinParts
variable {c : Cfg} {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}
  {call : Oracle}

/-- Code over fresh temps, then one instruction that writes `dst := R`. -/
theorem sim_then_one {α : Type} (hRO : RepsOK c tm reps N K) {σ σ' : State}
    (hR : LegalizeSound.Rel c tm reps σ σ') {s s1 : LSt} (hK : K ≤ s.next) {dst d' : LocalId}
    {w' : W} {t : VTy} {R : Nat} (hr : reps[dst]? = some (.one d' w'))
    (hdt : tm.get? dst = some t) (hv : TyVal (some t) R) {k : LM α} {post : α → Ins}
    {old : Ins} {b0 : Nat} (hsim : Sim c b0 s.next old [] k post) (hold : Holds σ' old)
    (hbel : BelowAll s.next old) {mk : α → Inst}
    (hrun : (k >>= fun a => emitL (mk a)) c s = .ok ((), s1)) {cs : List Inst}
    (hext : Ext s s1 cs)
    (hx : ∀ a σ1, Holds σ1 (post a) → exec call 2 [mk a] σ1 = .next (σ1.set dst R)) :
    ∃ σ2, Reach call cs σ' (.next σ2) ∧ LegalizeSound.Rel c tm reps (σ.set dst R) σ2 := by
  have e := (rep_lo hRO hr).2.1 d' w' rfl; subst d'
  obtain ⟨a, s2, hk, he⟩ := bind_ok.1 hrun
  obtain ⟨csk, ek, -, -, x⟩ := hsim s a s2 (Nat.le_refl _) hbel (fun _ h => by cases h)
    (fun _ h => by cases h) hk
  have := ext_code_eq hext (ek.trans (emit_ext he)); subst this
  obtain ⟨σ1, r1, a1, h1⟩ := x call σ' hold (fun _ h => by cases h)
  have hR1 := Rel.agree hRO hR a1 hK
  refine ⟨σ1.set dst R, reach_seq r1 ⟨2, hx a σ1 h1, by simp⟩,
    Rel.set hRO hR1 hdt hv hr (get_set_self _ _ _) ?_⟩
  intro y _ hy; simp [repIds] at hy; exact get_set_ne _ _ (Ne.symm hy)

/-- The narrow widths are those `catV` calls narrow. -/
theorem narrow_of (hc : CfgOK c) {w : W} (hk : catV c w = some .narrow) : Narrow w :=
  catV_narrow hc hk

theorem narrow_w32_mask {w : W} (hw : Narrow w) : w.mask < W.w32.modulus := by
  rcases hw with rfl | rfl | rfl <;> decide

theorem narrow_bits_lt {w : W} (hw : Narrow w) : w.bits < W.w32.modulus := by
  rcases hw with rfl | rfl | rfl <;> decide

/-- A narrow binary operation (not a rotate), done at 32 bits: the operation itself or the
operation followed by a mask. -/
theorem bin_narrow (hc : CfgOK c) (hRO : RepsOK c tm reps N K) {σ σ' : State}
    (hR : LegalizeSound.Rel c tm reps σ σ') {s s1 : LSt} {cs : List Inst} (hK : K ≤ s.next)
    {dst : LocalId} {op : BinOp} {w w' : W} {x y : Operand} {X Y : Nat}
    (hk : catV c w = some .narrow) (hr : reps[dst]? = some (.one dst w'))
    (hdt : tm.get? dst = some (.bv w))
    (hx : opnd σ' x = some X) (hy : opnd σ' y = some Y) (hX : X < w.modulus) (hY : Y < w.modulus)
    (hxb : OpBelow K x) (hyb : OpBelow K y) (hdz : op = .udiv → Y ≠ 0)
    (hrot : op ≠ .rotl ∧ op ≠ .rotr)
    (hrun : narrowBin dst op w x y c s = .ok ((), s1)) (hext : Ext s s1 cs) :
    ∃ σ1, Reach call cs σ' (.next σ1) ∧
      LegalizeSound.Rel c tm reps (σ.set dst (binNat op w X Y)) σ1 := by
  have hw := narrow_of hc hk
  have hv : TyVal (some (.bv w)) (binNat op w X Y) := Clever.Flow.Validate.binNat_lt op w X Y hX hY
  have hbel : BelowAll s.next [(x, X), (y, Y)] := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact OpBelow.mono hxb hK
    · exact OpBelow.mono hyb hK
  have hold : Holds σ' [(x, X), (y, Y)] := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hx
    · exact hy
  have hX32 : X < W.w32.modulus := Nat.lt_of_lt_of_le hX (by
    rcases hw with rfl | rfl | rfl <;> decide)
  unfold narrowBin at hrun
  -- the masked group: `t := op_32 x y; dst := t & mask`
  have masked : ∀ (op' : BinOp), binNat .and .w32 (binNat op' .w32 X Y) w.mask = binNat op w X Y →
      (bn op' .w32 x y >>= fun t => emitL (.bin dst .and .w32 t (imm .w32 w.mask))) c s =
        .ok ((), s1) →
      ∃ σ1, Reach call cs σ' (.next σ1) ∧
        LegalizeSound.Rel c tm reps (σ.set dst (binNat op w X Y)) σ1 := by
    intro op' hval h
    exact sim_then_one hRO hR hK hr hdt hv (b0 := 0)
      (sim_bn (op := op') (w := .w32) (Gets.right (Or.inl (List.mem_cons_self ..)))
        (Gets.right (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) hold hbel h hext
      (fun t σ1 h1 => by
        have ht := h1 _ (List.mem_cons_self ..)
        simp only at ht
        simp only [exec, ht, imm, opnd_imm, Nat.mod_eq_of_lt (narrow_w32_mask hw), hval])
  cases op
  case add => exact masked .add (Clever.Flow.Legalize.Proofs.narrow_masked .add w hw (by simp)
    X Y hX hY (by simp)) hrun
  case sub => exact masked .sub (Clever.Flow.Legalize.Proofs.narrow_masked .sub w hw (by simp)
    X Y hX hY (by simp)) hrun
  case mul => exact masked .mul (Clever.Flow.Legalize.Proofs.narrow_masked .mul w hw (by simp)
    X Y hX hY (by simp)) hrun
  case shl => exact masked .shl (narrow_shl w hw X Y hX) hrun
  case mulhiU =>
    simp only at hrun
    exact sim_then_one hRO hR hK hr hdt hv (b0 := 0)
      (sim_bn (op := .mul) (w := .w32) (Gets.right (Or.inl (List.mem_cons_self ..)))
        (Gets.right (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) hold hbel hrun hext
      (fun t σ1 h1 => by
        have ht := h1 _ (List.mem_cons_self ..)
        simp only at ht
        simp only [exec, ht, imm, opnd_imm, Nat.mod_eq_of_lt (narrow_bits_lt hw)]
        rw [Clever.Flow.Legalize.Proofs.narrow_mulhi w hw X Y hX hY])
  case rotl => exact absurd rfl hrot.1
  case rotr => exact absurd rfl hrot.2
  all_goals first
    | (simp only at hrun
       exact step_one hRO hR hr hdt hv (ext_code_eq hext (emit_ext hrun)) (by
         simp only [exec, hx, hy]
         rw [Clever.Flow.Legalize.Proofs.narrow_unmasked _ w hw (by simp) X Y hX
           (fun h => hdz h)]))
    | (simp only at hrun; exact absurd hrun lfail_ok)

theorem mulhi1 (X Y : Nat) (hX : X < W.w1.modulus) (hY : Y < W.w1.modulus) :
    binNat .mulhiU .w1 X Y = 0 := by
  simp only [binNat]
  have h1 : X ≤ 1 := by simp [W.modulus, W.bits] at hX; omega
  have h2 : Y ≤ 1 := by simp [W.modulus, W.bits] at hY; omega
  have : X * Y ≤ 1 := by
    have := Nat.mul_le_mul h1 h2; simpa using this
  simp only [W.modulus, W.bits, Nat.reducePow]
  omega

/-- A binary operation at a width the target has: the same instruction, except `mulhiU`. -/
theorem bin_native {nb : Nat} {o : LimbOps Id (BitVec nb) (BitVec 32)} (hA : Agrees c nb o)
    (hRO : RepsOK c tm reps N K) {σ σ' : State}
    (hR : LegalizeSound.Rel c tm reps σ σ') {s s1 : LSt} {cs : List Inst} (hK : K ≤ s.next)
    {dst : LocalId} {op : BinOp} {w w' : W} {x y : Operand} {X Y : Nat}
    (hk : catV c w = some .native) (hr : reps[dst]? = some (.one dst w'))
    (hdt : tm.get? dst = some (.bv w))
    (hx : opnd σ' x = some X) (hy : opnd σ' y = some Y) (hX : X < w.modulus) (hY : Y < w.modulus)
    (hxb : OpBelow K x) (hyb : OpBelow K y)
    (hrun : nativeBin dst op w x y c s = .ok ((), s1)) (hext : Ext s s1 cs) :
    ∃ σ1, Reach call cs σ' (.next σ1) ∧
      LegalizeSound.Rel c tm reps (σ.set dst (binNat op w X Y)) σ1 := by
  have hv : TyVal (some (.bv w)) (binNat op w X Y) := Clever.Flow.Validate.binNat_lt op w X Y hX hY
  have hbel : BelowAll s.next [(x, X), (y, Y)] := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact OpBelow.mono hxb hK
    · exact OpBelow.mono hyb hK
  have hold : Holds σ' [(x, X), (y, Y)] := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hx
    · exact hy
  unfold nativeBin at hrun
  obtain ⟨c', s2, hc', hrun1⟩ := bind_ok.1 hrun
  obtain ⟨e1, e2⟩ := read_ok.1 hc'; subst c' s2
  by_cases hm : (op == .mulhiU) = true
  · have := BinOp.eq_of_beq' hm; subst this
    simp only [hm, ↓reduceIte] at hrun1
    by_cases hl : (w == c.limb) = true
    · have hwl := W.eq_of_beq' hl
      simp only [hl, ↓reduceIte] at hrun1
      have hnb : nb = c.limb.bits := hA.width
      have hXl : X < 2 ^ nb := by rw [hnb, ← w_mod, ← hwl]; exact hX
      have hYl : Y < 2 ^ nb := by rw [hnb, ← w_mod, ← hwl]; exact hY
      have ex : (BitVec.ofNat nb X).toNat = X := by simp [Nat.mod_eq_of_lt hXl]
      have ey : (BitVec.ofNat nb Y).toNat = Y := by simp [Nat.mod_eq_of_lt hYl]
      refine sim_then_one hRO hR hK hr hdt hv (b0 := 0) (k := mulhiLimb x y)
        (post := fun d => [(d, binNat .mulhiU c.limb X Y)])
        ?_ hold hbel (mk := fun r => .mov dst r) hrun1 hext (fun r σ1 h1 => by
          have := h1 _ (List.mem_cons_self ..)
          simp only [exec, this, hwl])
      have := lsim_mulhiLimb (c := c) (b0 := 0) (n0 := s.next) (old := [(x, X), (y, Y)]) (new := [])
        hA (x := BitVec.ofNat nb X) (y := BitVec.ofNat nb Y) (a := x) (a' := y)
        (by rw [ex]; exact Gets.right (Or.inl (List.mem_cons_self ..)))
        (by rw [ey]; exact Gets.right (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      rw [ex, ey] at this
      exact this
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at hrun1
      by_cases h32 : (w == .w32) = true
      · have := W.eq_of_beq' h32; subst this
        simp only [h32, ↓reduceIte] at hrun1
        by_cases hks : c.keepScalarPrim = true
        · simp only [hks, ↓reduceIte] at hrun1
          exact step_one hRO hR hr hdt hv (ext_code_eq hext (emit_ext hrun1)) (by
            simp only [exec, hx, hy])
        · simp only [hks, Bool.false_eq_true, ↓reduceIte] at hrun1
          have hY64 : Y < W.w64.modulus := Nat.lt_of_lt_of_le hY (by decide)
          have hX64 : X < W.w64.modulus := Nat.lt_of_lt_of_le hX (by decide)
          refine sim_then_one hRO hR hK hr hdt hv (b0 := 0)
            (k := do
              let zx ← zextL .w32 .w64 x
              let zy ← zextL .w32 .w64 y
              let p ← bn .mul .w64 zx zy
              bn .lshr .w64 p (imm .w64 32))
            (post := fun h => [(h, binNat .lshr .w64 (binNat .mul .w64 X Y) 32)])
            ?_ hold hbel (mk := fun h => .trunc dst .w64 .w32 h) (by
              simp only [bind_assoc] at hrun1 ⊢; exact hrun1) hext (fun h σ1 h1 => by
              have := h1 _ (List.mem_cons_self ..)
              simp only [exec, this, truncNat]
              rw [Clever.Flow.Legalize.Proofs.mulhi32_correct X Y hX hY])
          refine Sim.bind (sim_zextL (Gets.right (Or.inl (List.mem_cons_self ..)))
            (fun h => absurd h (by decide))) fun zx => ?_
          refine Sim.bind (sim_zextL (Gets.right (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
            (fun h => absurd h (by decide))) fun zy => ?_
          refine Sim.bind (sim_bn (Gets.tail Gets.head) Gets.head) fun p => ?_
          refine Sim.weaken (sim_bn (op := .lshr) (w := .w64) (x := binNat .mul .w64 X Y) (y := 32)
            Gets.head (by
              have : (imm .w64 32 : Operand) = .imm .w64 32 := rfl
              rw [this]; exact Gets.imm')) (fun d p hp => ?_) (fun d σ _ h1 => ?_)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            exact Or.inl ⟨_, List.mem_cons_self .., rfl⟩
          · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq
            exact h1 _ (List.mem_cons_self ..)
      · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hrun1
        by_cases h1 : (w == .w1) = true
        · have := W.eq_of_beq' h1; subst this
          simp only [h1, ↓reduceIte] at hrun1
          exact step_one hRO hR hr hdt hv (ext_code_eq hext (emit_ext hrun1)) (by
            simp only [exec, imm, opnd_imm, mulhi1 X Y hX hY]; rfl)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun1
          exact absurd hrun1 lfail_ok
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hrun1
    exact step_one hRO hR hr hdt hv (ext_code_eq hext (emit_ext hrun1)) (by
      simp only [exec, hx, hy])

theorem catV_narrow_contains {w : W} (h : catV c w = some .narrow) : c.narrow.contains w = true := by
  unfold catV at h
  split at h
  · assumption
  · split at h
    · cases h
    · split at h <;> cases h

theorem cmp_toBinOp {op : BinOp} {k : Cmp} (h : Cmp.ofBinOp? op = some k) :
    Legalize.Proofs.Cmp.toBinOp k = op := by
  cases op <;> simp [Cmp.ofBinOp?] at h <;> subst h <;> rfl

/-- An unsigned comparison does not depend on the width. -/
theorem cmp_width {op : BinOp} (hc : op.isComparison = true) (hs : op.isSigned = false)
    (p w : W) (X Y : Nat) : binNat op p X Y = binNat op w X Y := by
  cases op <;> simp [BinOp.isComparison, BinOp.isSigned] at hc hs <;> rfl

theorem cmp_le_one {op : BinOp} (hc : op.isComparison = true) (w : W) (X Y : Nat) :
    binNat op w X Y ≤ 1 := by
  cases op <;> simp [BinOp.isComparison] at hc <;> simp only [binNat] <;>
    exact Bool.toNat_le _

/-- A comparison: the comparison code (fresh temps), then `writeBool`. -/
theorem bin_cmp {nb : Nat} {o : LimbOps Id (BitVec nb) (BitVec 32)} (hA : Agrees c nb o)
    (hP : PairOK c nb o) (hc : CfgOK c) (hRO : RepsOK c tm reps N K) {σ σ' : State}
    (hR : LegalizeSound.Rel c tm reps σ σ') {s s1 : LSt} {cs : List Inst} (hs : s.reps = reps)
    (hK : K ≤ s.next) {dst : LocalId} {op : BinOp} {w v : W} {A B : LV} {X Y : Nat}
    (hcmp : op.isComparison = true) (hsg : op.isSigned = true → ¬ c.narrow.contains w)
    (hdt : tm.get? dst = some (.bv v))
    (hAh : LVHolds c.limb σ' A X) (hAf : LVFor c (.bv w) A) (hAb : LVBelow K A)
    (hBh : LVHolds c.limb σ' B Y) (hBf : LVFor c (.bv w) B) (hBb : LVBelow K B)
    (hX : X < w.modulus) (hY : Y < w.modulus)
    (hrun : (cmpLV op w A B >>= fun r => writeBool dst r) c s = .ok ((), s1))
    (hext : Ext s s1 cs) :
    ∃ σ1, Reach call cs σ' (.next σ1) ∧
      LegalizeSound.Rel c tm reps (σ.set dst (binNat op w X Y)) σ1 := by
  obtain ⟨r, s2, h2, h3⟩ := bind_ok.1 hrun
  -- the comparison's code and its value
  have hcode : ∃ cc, Ext s s2 cc ∧ ∃ σ1, Reach call cc σ' (.next σ1) ∧ Agree s.next s2.next σ' σ1 ∧
      opnd σ1 r = some (binNat op w X Y) := by
    unfold cmpLV at h2
    have h4 := h2
    cases A with
    | two a0 a1 =>
      cases B with
      | two b0 b1 =>
        simp only at h4
        simp only [LVHolds] at hAh hBh
        have hw : w = c.wide := by
          simp only [LVFor] at hAf
          cases hk : catV c w with
          | none => rw [hk] at hAf; exact hAf.elim
          | some k =>
            rw [hk] at hAf
            cases k <;> first | exact catV_pair hk | (obtain ⟨_, h⟩ := hAf; cases h)
        subst hw
        unfold pairCmp at h4
        cases hk : Cmp.ofBinOp? op with
        | none => rw [hk] at h4; exact absurd h4 lfail_ok
        | some k =>
          rw [hk] at h4
          simp only at h4
          have h5 : Limb.pairCmp (opsOf c) k (a0, a1) (b0, b1) c s = .ok (r, s2) := by
            rw [run_bind, limbOps_run] at h4; exact h4
          have hnb := hA.width
          have hm : c.limb.modulus = 2 ^ nb := by rw [w_mod, hnb]
          have hmm : c.wide.modulus = 2 ^ nb * 2 ^ nb := by rw [hc.wide_mod, hm]
          obtain ⟨xa1, xa2, xj⟩ := limbsOf_spec (nb := nb) (X := X) (hmm ▸ hX)
          obtain ⟨ya1, ya2, yj⟩ := limbsOf_spec (nb := nb) (X := Y) (hmm ▸ hY)
          let old : Ins := [(a0, X % c.limb.modulus), (a1, X / c.limb.modulus),
            (b0, Y % c.limb.modulus), (b1, Y / c.limb.modulus)]
          have hsim := lsim_pairCmp (c := c) (b := 0) (n := s.next) (old := old) (new := []) hA k
            (p := (a0, a1)) (q := (b0, b1)) (x := limbsOf nb X) (y := limbsOf nb Y)
            (by rw [xa1, ← hm]; exact Gets.right (Or.inl (List.mem_cons_self ..)))
            (by rw [xa2, ← hm]; exact Gets.right (Or.inl (by simp [old])))
            (by rw [ya1, ← hm]; exact Gets.right (Or.inl (by simp [old])))
            (by rw [ya2, ← hm]; exact Gets.right (Or.inl (by simp [old])))
          have hbel : BelowAll s.next old := by
            intro p hp; simp only [old, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact hAb.1.mono hK
            · exact hAb.2.mono hK
            · exact hBb.1.mono hK
            · exact hBb.2.mono hK
          have hold : Holds σ' old := by
            intro p hp; simp only [old, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact hAh.1
            · exact hAh.2
            · exact hBh.1
            · exact hBh.2
          obtain ⟨cc, ec, -, -, x⟩ := hsim s r s2 (Nat.le_refl _) hbel (fun _ h => by cases h)
            (fun _ h => by cases h) h5
          obtain ⟨σ1, r1, a1, h1⟩ := x call σ' hold (fun _ h => by cases h)
          refine ⟨cc, ec, σ1, r1, a1, ?_⟩
          have := h1 _ (List.mem_cons_self ..)
          rw [this, hP.cmp, xj, yj, cmp_toBinOp hk]
      | _ => simp only at h4; exact absurd h4 lfail_ok
    | one x p =>
      cases B with
      | one y q =>
        simp only at h4
        simp only [LVHolds] at hAh hBh
        rw [bn_run] at h4; cases h4
        refine ⟨[.bin s.next op p x y], Ext.push1 _ _ _, σ'.set s.next (binNat op p X Y),
          ⟨2, by simp [exec, hAh, hBh], by simp⟩, Agree.set _ (Nat.le_refl _) (by simp [push1]),
          ?_⟩
        rw [opnd_set_local]
        congr 1
        cases hsgn : op.isSigned
        · exact cmp_width hcmp hsgn p w X Y
        · -- signed: a native width, the same instruction
          have hn := hsg hsgn
          simp only [LVFor] at hAf
          cases hk : catV c w with
          | none => rw [hk] at hAf; exact hAf.elim
          | some k =>
            rw [hk] at hAf
            cases k with
            | narrow => exact absurd (catV_narrow_contains hk) hn
            | native => obtain ⟨_, h⟩ := hAf; cases h; rfl
            | pair => obtain ⟨_, _, h⟩ := hAf; cases h
      | _ => simp only at h4; exact absurd h4 lfail_ok
    | _ => cases B <;> (simp only at h4; exact absurd h4 lfail_ok)
  obtain ⟨cc, ec, σ1, r1, a1, hrv⟩ := hcode
  have hR1 := Rel.agree hRO hR a1 hK
  obtain ⟨cw, ew, hw⟩ := writeBool_spec hc hRO hR1 hdt (cmp_le_one hcmp w X Y) hrv
    (ec.reps.trans hs) (Nat.le_trans hK ec.le) h3
  have := ext_code_eq hext (ec.trans ew); subst this
  obtain ⟨σ2, r2, hR2⟩ := hw call
  exact ⟨σ2, reach_seq r1 r2, hR2⟩

theorem OpAbove.anti {n m : Nat} {x : Operand} (h : OpAbove n x) (hm : m ≤ n) : OpAbove m x := by
  cases x with
  | imm _ _ => trivial
  | «local» i => exact Nat.le_trans hm h

/-- The narrow rotates (`rotSingle` at 32 bits) compute the rotation at the narrow width. -/
def RotOK (c : Cfg) : Prop :=
  ∀ (left : Bool) (w : W), Narrow w → ∀ (x k : Operand) (X Kv : Nat) (old : Ins) (b n : Nat),
    X < w.modulus → Kv < W.w32.modulus → Gets old x X → Gets old k Kv →
    (∀ p ∈ old, OpBelow b p.1) →
    Sim c b n old [] (rotSingle left w .w32 x k)
      (fun r => [(r, binNat (if left then .rotl else .rotr) w X Kv)])

theorem bin_narrow_rot (hc : CfgOK c) (hRO : RepsOK c tm reps N K) (hrot : RotOK c)
    {σ σ' : State} (hR : LegalizeSound.Rel c tm reps σ σ') {s s1 : LSt} {cs : List Inst}
    (hK : K ≤ s.next) {dst : LocalId} {op : BinOp} {w w' : W} {x y : Operand} {X Y : Nat}
    (hk : catV c w = some .narrow) (hr : reps[dst]? = some (.one dst w'))
    (hdt : tm.get? dst = some (.bv w))
    (hx : opnd σ' x = some X) (hy : opnd σ' y = some Y) (hX : X < w.modulus) (hY : Y < w.modulus)
    (hxb : OpBelow K x) (hyb : OpBelow K y) (hop : op = .rotl ∨ op = .rotr)
    (hrun : narrowBin dst op w x y c s = .ok ((), s1)) (hext : Ext s s1 cs) :
    ∃ σ1, Reach call cs σ' (.next σ1) ∧
      LegalizeSound.Rel c tm reps (σ.set dst (binNat op w X Y)) σ1 := by
  have hw := narrow_of hc hk
  have hv : TyVal (some (.bv w)) (binNat op w X Y) := Clever.Flow.Validate.binNat_lt op w X Y hX hY
  have hY32 : Y < W.w32.modulus := Nat.lt_of_lt_of_le hY (by rcases hw with rfl | rfl | rfl <;> decide)
  have hold : Holds σ' [(x, X), (y, Y)] := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hx
    · exact hy
  have hbelK : ∀ p ∈ [(x, X), (y, Y)], OpBelow K p.1 := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hxb
    · exact hyb
  have hbel : BelowAll s.next [(x, X), (y, Y)] := fun p hp => (hbelK p hp).mono hK
  unfold narrowBin at hrun
  rcases hop with rfl | rfl <;> simp only at hrun <;>
  exact sim_then_one hRO hR hK hr hdt hv (b0 := K)
    (hrot _ w hw x y X Y [(x, X), (y, Y)] K s.next hX hY32 (Or.inl (List.mem_cons_self ..))
      (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hbelK)
    hold hbel hrun hext (fun r σ1 h1 => by
      have := h1 _ (List.mem_cons_self ..)
      simp only [exec, this]; rfl)

theorem stepOK_bin {nb : Nat} {o : LimbOps Id (BitVec nb) (BitVec 32)} {results : List VTy}
    (hA : Agrees c nb o) (hP : PairOK c nb o) (hc : CfgOK c) (hRO : RepsOK c tm reps N K)
    (hpb : ∀ op, PairBinOK c call op) (hrot : RotOK c) (dst : LocalId) (op : BinOp) (w : W)
    (a b : Operand) : StepOK c tm reps K results call (.bin dst op w a b) := by
  intro s s1 cs σ σ' d v hs hK hrun hext hR hty hp hsv
  simp only [stepVal] at hsv
  cases hxa : opnd σ a with
  | none => rw [hxa] at hsv; cases hsv
  | some X =>
  cases hyb : opnd σ b with
  | none => rw [hxa, hyb] at hsv; cases hsv
  | some Y =>
  rw [hxa, hyb] at hsv; simp only [Option.some.injEq, Prod.mk.injEq] at hsv
  obtain ⟨rfl, rfl⟩ := hsv
  obtain ⟨hat, hbt, hdt'⟩ := hty
  have hX : X < w.modulus := opnd_ty hR hxa hat
  have hY : Y < w.modulus := opnd_ty hR hyb hbt
  obtain ⟨hsh, hdz, hsg⟩ := preB_bin hp hyb
  unfold legInst at hrun
  obtain ⟨c', s2, hc', hrun1⟩ := bind_ok.1 hrun
  obtain ⟨e1, e2⟩ := read_ok.1 hc'; subst c' s2
  simp only at hrun1
  split at hrun1
  case isFalse =>
    first
      | exact absurd hrun1 lfail_ok
      | (obtain ⟨_, _, h, _⟩ := bind_ok.1 hrun1; exact absurd h lfail_ok)
  obtain ⟨A, s4, hA0, hrun3⟩ := bind_ok.1 hrun1
  obtain ⟨e4, hAh, hAf, hAb⟩ := rd_spec hc hR hRO hxa hat hs hA0
  subst s4
  obtain ⟨B, s5, hB0, hrun4⟩ := bind_ok.1 hrun3
  obtain ⟨e5, hBh, hBf, hBb⟩ := rd_spec hc hR hRO hyb hbt hs hB0
  subst s5
  split at hrun4
  · next hcmp =>
    rw [ite_eq_left hcmp] at hdt'
    obtain ⟨vw, hdt⟩ := hdt'
    exact bin_cmp hA hP hc hRO hR hs hK hcmp hsg hdt hAh hAf hAb hBh hBf hBb hX hY hrun4 hext
  · next hcmp =>
    rw [ite_eq_right hcmp] at hdt'
    have hcmp' : op.isComparison = false := by simpa using hcmp
    obtain ⟨k, s6, hk0, hrun5⟩ := bind_ok.1 hrun4
    obtain ⟨hk, e6⟩ := catOf_ok.1 hk0
    subst s6
    cases k with
    | pair =>
      cases A with
      | two a0 a1 =>
        cases B with
        | two b0 b1 =>
          simp only at hrun5
          simp only [LVHolds] at hAh hBh
          have hw := catV_pair hk
          subst hw
          obtain ⟨pp, s7, hp0, hw0⟩ := bind_ok.1 hrun5
          let old : Ins := [(a0, X % c.limb.modulus), (a1, X / c.limb.modulus),
            (b0, Y % c.limb.modulus), (b1, Y / c.limb.modulus)]
          have hbel : BelowAll s.next old := by
            intro p hp; simp only [old, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact hAb.1.mono hK
            · exact hAb.2.mono hK
            · exact hBb.1.mono hK
            · exact hBb.2.mono hK
          have hold : Holds σ' old := by
            intro p hp; simp only [old, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact hAh.1
            · exact hAh.2
            · exact hBh.1
            · exact hBh.2
          obtain ⟨cp, ep, f1, f2, xp⟩ := hpb op s (a0, a1) (b0, b1) pp s7 X Y old hX hY
            (fun h => hsh h rfl) (Or.inl (List.mem_cons_self ..)) (Or.inl (by simp [old]))
            (Or.inl (by simp [old])) (Or.inl (by simp [old])) hbel hp0
          obtain ⟨σ1, r1, a1', h1, h2⟩ := xp σ' hold
          have hR1 := Rel.agree hRO hR a1' hK
          obtain ⟨cw, ew, hwr⟩ := writeTwo_spec hRO hR1 hdt'
            (Clever.Flow.Validate.binNat_lt op c.wide X Y hX hY) h1 h2 (OpAbove.anti f2 hK)
            (ep.reps.trans hs) hw0
          have := ext_code_eq hext (ep.trans ew); subst this
          obtain ⟨σ2, r2, hR2⟩ := hwr call
          exact ⟨σ2, reach_seq r1 r2, hR2⟩
        | _ => simp only at hrun5; exact absurd hrun5 lfail_ok
      | _ => cases B <;> (simp only at hrun5; exact absurd hrun5 lfail_ok)
    | narrow =>
      cases A with
      | one x p =>
        cases B with
        | one y q =>
          simp only at hrun5
          simp only [LVHolds] at hAh hBh
          obtain ⟨r, s7, hr0, hrun6⟩ := bind_ok.1 hrun5
          obtain ⟨hr, e7⟩ := repOf_ok.1 hr0
          subst s7
          rw [hs] at hr
          cases r with
          | one d w' =>
            have e := (rep_lo hRO hr).2.1 d w' rfl; subst d
            simp only at hrun6
            by_cases hrt : op = .rotl ∨ op = .rotr
            · exact bin_narrow_rot hc hRO hrot hR hK hk hr hdt' hAh hBh hX hY hAb hBb hrt hrun6 hext
            · exact bin_narrow hc hRO hR hK hk hr hdt' hAh hBh hX hY hAb hBb
                (fun h => hdz h (catV_narrow_contains hk))
                ⟨fun h => hrt (Or.inl h), fun h => hrt (Or.inr h)⟩ hrun6 hext
          | _ => simp only at hrun6; exact absurd hrun6 lfail_ok
        | _ => simp only at hrun5; exact absurd hrun5 lfail_ok
      | _ => cases B <;> (simp only at hrun5; exact absurd hrun5 lfail_ok)
    | native =>
      cases A with
      | one x p =>
        cases B with
        | one y q =>
          simp only at hrun5
          simp only [LVHolds] at hAh hBh
          obtain ⟨r, s7, hr0, hrun6⟩ := bind_ok.1 hrun5
          obtain ⟨hr, e7⟩ := repOf_ok.1 hr0
          subst s7
          rw [hs] at hr
          cases r with
          | one d w' =>
            have e := (rep_lo hRO hr).2.1 d w' rfl; subst d
            simp only at hrun6
            exact bin_native hA hRO hR hK hk hr hdt' hAh hBh hX hY hAb hBb hrun6 hext
          | _ => simp only at hrun6; exact absurd hrun6 lfail_ok
        | _ => simp only at hrun5; exact absurd hrun5 lfail_ok
      | _ => cases B <;> (simp only at hrun5; exact absurd hrun5 lfail_ok)

end BinParts

end Clever.Flow.LegalizeSound
