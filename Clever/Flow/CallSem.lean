import Clever.Flow.ValidateSem
import Clever.Flow.ValidateProofs

/-!
# Clever.Flow.CallSem — `FlowSem` with direct calls, and whole modules

`Clever/Flow/ValidateSem.lean` gives Flow a total semantics (`FlowSem.exec`) for the
instructions of one function body: scalar operations and structured control. Every other
instruction is `err` there ("not described"). The compiler-chain proofs (`LegalizeSound`,
`LowerSound`) need calls too: Legalize rewrites the arguments and results of every call
(`bv 128` → two limbs), and Lower turns a Core call into a Flow `call`.

This file is `FlowSem.exec` with one more instruction, `call .direct ds g args`, whose
callee is an **oracle** (`Oracle`: function name, argument values ↦ `Res`, or `none` for
`err`):

* `exec call fuel xs σ` is word for word `FlowSem.exec` on every other instruction, and
  equal to it on code without calls (`exec_eq_flowSem`), so whatever is proved about
  `FlowSem` (the translation validator, `ValidateSound`) holds of the call-free parts;
* a call reads its arguments (each must have been written), asks the oracle, and on a
  return writes the results to `ds` in order (the counts must agree, else `err`); a callee
  trap is the caller's trap;
* `runM fuel m` is the oracle of a whole module: a call of `g` runs `g`'s body (as
  `FlowSem.run`: argument types checked, parameters bound, a fall-through returns nothing)
  with the oracle `runM (fuel - 1) m`. Imports (`call .extern`) are `err`.

Fuel bounds both the instructions run and the call depth; more fuel never changes an
outcome that is not `err` (`exec_mono`, `runM_mono`). `Typed` collects the typing rules the
proofs use (`FlowSem.InstTy` plus the result types of calls), and `exec_ty` proves that a
run of typed code keeps every local inside its type (`EnvTy`).
-/

namespace Clever.Flow.CallSem

open Clever.Flow FlowSem

/-- A callee: the outcome of calling function `g` with argument values (`none`: `err`). -/
abbrev Oracle := String → List Nat → Option Res

/-- `ds[j] := vs[j]` in order (the lengths are checked by the caller). -/
def setMany : State → List LocalId → List Nat → State
  | σ, d :: ds, v :: vs => setMany (σ.set d v) ds vs
  | σ, _, _ => σ

/-- `FlowSem.exec`, plus `call .direct`. -/
def exec (call : Oracle) : Nat → List Inst → State → Out
  | 0, _, _ => .err
  | _ + 1, [], σ => .next σ
  | fuel + 1, i :: rest, σ =>
    match i with
    | .bin d op w a b =>
      match opnd σ a, opnd σ b with
      | some x, some y => exec call fuel rest (σ.set d (Interp.binNat op w x y))
      | _, _ => .err
    | .not d w a =>
      match opnd σ a with
      | some x => exec call fuel rest (σ.set d (Interp.notNat w x))
      | none => .err
    | .zext d _ _ a =>
      match opnd σ a with
      | some x => exec call fuel rest (σ.set d x)
      | none => .err
    | .trunc d _ t a =>
      match opnd σ a with
      | some x => exec call fuel rest (σ.set d (truncNat t x))
      | none => .err
    | .sext d f t a =>
      match opnd σ a with
      | some x => exec call fuel rest (σ.set d (Interp.sextNat f t x))
      | none => .err
    | .select d _ c a b =>
      match opnd σ c, opnd σ a, opnd σ b with
      | some vc, some va, some vb => exec call fuel rest (σ.set d (if vc ≠ 0 then va else vb))
      | _, _, _ => .err
    | .mov d a =>
      match opnd σ a with
      | some x => exec call fuel rest (σ.set d x)
      | none => .err
    | .assume c _ =>
      match opnd σ c with
      | some v => if v ≠ 0 then exec call fuel rest σ else .err
      | none => .err
    | .ite c t e =>
      match opnd σ c with
      | some v =>
        match exec call fuel (if v ≠ 0 then t else e) σ with
        | .next σ' => exec call fuel rest σ'
        | o => o
      | none => .err
    | .switch c _ as d =>
      match opnd σ c with
      | some v =>
        match exec call fuel (Inst.pick v as d) σ with
        | .next σ' => exec call fuel rest σ'
        | o => o
      | none => .err
    | .block l body =>
      match exec call fuel body σ with
      | .next σ' => exec call fuel rest σ'
      | .br l' σ' => if l' = l then exec call fuel rest σ' else .br l' σ'
      | o => o
    | .loop l body =>
      match exec call fuel body σ with
      | .next σ' => exec call fuel rest σ'
      | .br l' σ' => if l' = l then exec call fuel (i :: rest) σ' else .br l' σ'
      | o => o
    | .br l => .br l σ
    | .brIf c l =>
      match opnd σ c with
      | some v => if v ≠ 0 then .br l σ else exec call fuel rest σ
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
          if vs.length = ds.length then exec call fuel rest (setMany σ ds vs) else .err
        | some (.trap r) => .trap r σ
        | none => .err
      | none => .err
    | _ => .err

/-- The parameters bound to the arguments (as `FlowSem.run`). -/
def entry (f : Func) (args : List Nat) : State :=
  { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} }

/-- Call `f` with `args` (`FlowSem.run`, with `exec call`). -/
def runF (call : Oracle) (fuel : Nat) (f : Func) (args : List Nat) : Option Res :=
  if !argsOk f args then none else
  match exec call fuel f.body (entry f args) with
  | .ret vs _ => some (.ret vs)
  | .trap r _ => some (.trap r)
  | .next _ => if f.results.isEmpty then some (.ret []) else none
  | _ => none

/-- The oracle of module `m`: a call runs the callee's body, whose calls get one unit of
fuel less. -/
def runM : Nat → Module → Oracle
  | 0, _ => fun _ _ => none
  | n + 1, m => fun g args =>
    match m.findFunc? g with
    | some f => runF (runM n m) n f args
    | none => none

/-! ## Fuel -/

/-- `call'` answers at least what `call` answers. -/
def OLe (call call' : Oracle) : Prop := ∀ g a r, call g a = some r → call' g a = some r

theorem OLe.refl (call : Oracle) : OLe call call := fun _ _ _ h => h

/-- More fuel, and an oracle that answers more, do not change a run that is not `err`. -/
theorem exec_mono {call call' : Oracle} (hc : OLe call call') : ∀ (n m : Nat) (xs : List Inst)
    (σ : State), exec call n xs σ ≠ .err → exec call' (n + m) xs σ = exec call n xs σ := by
  intro n
  induction n with
  | zero => intro m xs σ h; simp [exec] at h
  | succ n ih =>
    intro m xs σ h
    rw [show n + 1 + m = (n + m) + 1 by omega]
    cases xs with
    | nil => rfl
    | cons i rest =>
      have one : ∀ (o : Option Nat) (f : Nat → State),
          (match o with | some x => exec call n rest (f x) | none => Out.err) ≠ .err →
          (match o with | some x => exec call' (n + m) rest (f x) | none => Out.err) =
            (match o with | some x => exec call n rest (f x) | none => Out.err) := by
        intro o f h; cases o with
        | none => exact absurd rfl h
        | some x => exact ih m _ _ h
      cases i with
      | bin d op w a b =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> cases hb : opnd σ b <;> simp only [ha, hb] at h ⊢ <;>
          first | exact absurd rfl h | exact ih m _ _ h
      | not d w a => exact one (opnd σ a) _ h
      | zext d f t a => exact one (opnd σ a) _ h
      | trunc d f t a => exact one (opnd σ a) _ h
      | sext d f t a => exact one (opnd σ a) _ h
      | mov d a => exact one (opnd σ a) _ h
      | select d ty c a b =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c <;> cases ha : opnd σ a <;> cases hb : opnd σ b <;>
          simp only [hc, ha, hb] at h ⊢ <;> first | exact absurd rfl h | exact ih m _ _ h
      | assume c o =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          split
          · next hv => simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h; exact ih m _ _ h
          · rfl
      | ite c t e =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          have hb : exec call n (if v ≠ 0 then t else e) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [ih m _ _ hb]
          cases hx : exec call n (if v ≠ 0 then t else e) σ with
          | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
          | _ => rfl
      | switch c w as d =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          have hb : exec call n (Inst.pick v as d) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [ih m _ _ hb]
          cases hx : exec call n (Inst.pick v as d) σ with
          | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
          | _ => rfl
      | block l body =>
        simp only [exec] at h ⊢
        have hb : exec call n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [ih m _ _ hb]
        cases hx : exec call n body σ with
        | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          split
          · next hl => simp only [hl, ↓reduceIte] at h; exact ih m _ _ h
          · rfl
        | _ => rfl
      | loop l body =>
        simp only [exec] at h ⊢
        have hb : exec call n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [ih m _ _ hb]
        cases hx : exec call n body σ with
        | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          split
          · next hl => simp only [hl, ↓reduceIte] at h; exact ih m _ _ h
          · rfl
        | _ => rfl
      | brIf c l =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          split
          · rfl
          · next hv => simp only [hv, ↓reduceIte] at h; exact ih m _ _ h
      | ret vs => simp only [exec]
      | trap r k => simp only [exec]
      | br l => simp only [exec]
      | call k ds g args =>
        cases k with
        | extern => simp [exec] at h
        | direct =>
          simp only [exec] at h ⊢
          cases hv : args.mapM (opnd σ) with
          | none => simp [hv] at h
          | some xs =>
            simp only [hv] at h ⊢
            cases hr : call g xs with
            | none => simp [hr] at h
            | some r =>
              rw [hc g xs r hr]
              simp only [hr] at h ⊢
              cases r with
              | trap r => rfl
              | ret vs =>
                simp only at h ⊢
                split
                · next hl => simp only [hl, ↓reduceIte] at h; exact ih m _ _ h
                · rfl
      | _ => simp [exec] at h

theorem runF_mono {call call' : Oracle} (hc : OLe call call') (n m : Nat) (f : Func)
    (args : List Nat) (r : Res) (h : runF call n f args = some r) :
    runF call' (n + m) f args = some r := by
  unfold runF at h ⊢
  split at h
  · exact absurd h (by simp)
  · next hok =>
    simp only [hok, Bool.false_eq_true, ↓reduceIte]
    have hne : exec call n f.body (entry f args) ≠ .err := by
      intro he; rw [he] at h; simp at h
    rw [exec_mono hc n m _ _ hne]
    exact h

/-- More fuel answers at least as much. -/
theorem runM_mono : ∀ (n m : Nat) (p : Module), OLe (runM n p) (runM (n + m) p) := by
  intro n
  induction n with
  | zero => intro m p g a r h; simp [runM] at h
  | succ n ih =>
    intro m p g a r h
    rw [show n + 1 + m = (n + m) + 1 by omega]
    simp only [runM] at h ⊢
    cases hf : p.findFunc? g with
    | none => simp [hf] at h
    | some f =>
      simp only [hf] at h ⊢
      exact runF_mono (ih m p) n m f a r h

theorem runM_mono' {n n' : Nat} (h : n ≤ n') (p : Module) : OLe (runM n p) (runM n' p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact runM_mono n k p

/-! ## Sequencing -/

/-- `xs` run from `σ` ends in `o` (with enough fuel; never `err`). -/
def Reach (call : Oracle) (xs : List Inst) (σ : State) (o : Out) : Prop :=
  ∃ n, exec call n xs σ = o ∧ o ≠ .err

/-- `ys` run with fuel `n` from where `r` falls through, or `r` if it does not. -/
def thenK (call : Oracle) (n : Nat) (ys : List Inst) : Out → Out
  | .next σ' => exec call n ys σ'
  | o => o

theorem then_succ (call : Oracle) (n : Nat) (ys : List Inst) (r : Out)
    (h : thenK call n ys r ≠ .err) : thenK call n ys r = thenK call (n + 1) ys r := by
  cases r with
  | next σ' => exact (exec_mono (OLe.refl call) n 1 ys σ' h).symm
  | _ => rfl

/-- Running `xs ++ ys`: `xs`, then `ys` if `xs` falls through. -/
theorem exec_append_le (call : Oracle) : ∀ (n : Nat) (xs ys : List Inst) (σ : State),
    exec call n (xs ++ ys) σ ≠ .err →
    exec call n (xs ++ ys) σ = thenK call n ys (exec call n xs σ) := by
  intro n
  induction n with
  | zero => intro xs ys σ h; simp [exec] at h
  | succ n ih =>
    intro xs ys σ h
    cases xs with
    | nil => simp [exec, thenK]
    | cons i xs =>
      have rest : ∀ σ', exec call n (xs ++ ys) σ' ≠ .err →
          exec call n (xs ++ ys) σ' = thenK call (n + 1) ys (exec call n xs σ') := by
        intro σ' h
        have e := ih xs ys σ' h
        rw [e]; exact then_succ call n ys _ (by rw [← e]; exact h)
      simp only [List.cons_append] at h ⊢
      cases i with
      | bin d op w a b =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> cases hb : opnd σ b <;> simp only [ha, hb] at h ⊢ <;>
          first | rfl | exact rest _ h
      | not d w a =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> simp only [ha] at h ⊢ <;> first | rfl | exact rest _ h
      | zext d f t a =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> simp only [ha] at h ⊢ <;> first | rfl | exact rest _ h
      | trunc d f t a =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> simp only [ha] at h ⊢ <;> first | rfl | exact rest _ h
      | sext d f t a =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> simp only [ha] at h ⊢ <;> first | rfl | exact rest _ h
      | mov d a =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> simp only [ha] at h ⊢ <;> first | rfl | exact rest _ h
      | select d ty c a b =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c <;> cases ha : opnd σ a <;> cases hb : opnd σ b <;>
          simp only [hc, ha, hb] at h ⊢ <;> first | rfl | exact rest _ h
      | assume c o =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h ⊢; exact rest _ h
          · simp only [hv, ↓reduceIte]; rfl
      | ite c t e =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          cases hx : exec call n (if v ≠ 0 then t else e) σ <;> simp only [hx] at h ⊢ <;>
            first | rfl | exact rest _ h
      | switch c w as d =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          cases hx : exec call n (Inst.pick v as d) σ <;> simp only [hx] at h ⊢ <;>
            first | rfl | exact rest _ h
      | block l body =>
        simp only [exec] at h ⊢
        cases hx : exec call n body σ with
        | next σ' => simp only [hx] at h ⊢; exact rest _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h ⊢; exact rest _ h
          · simp only [hl, ↓reduceIte]; rfl
        | _ => rfl
      | loop l body =>
        simp only [exec] at h ⊢
        cases hx : exec call n body σ with
        | next σ' => simp only [hx] at h ⊢; exact rest _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h ⊢
            have := ih (Inst.loop l body :: xs) ys σ' (by simpa using h)
            simp only [List.cons_append] at this
            rw [this]; exact then_succ call n ys _ (by rw [← this]; exact h)
          · simp only [hl, ↓reduceIte]; rfl
        | _ => rfl
      | brIf c l =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
          · simp only [hv, ↓reduceIte] at h ⊢; exact rest _ h
      | ret vs => simp only [exec]; cases vs.mapM (opnd σ) <;> rfl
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
                by_cases hl : vs.length = ds.length
                · simp only [hl, ↓reduceIte] at h ⊢; exact rest _ h
                · simp only [hl, ↓reduceIte]; rfl
      | _ => rfl

/-- Conversely: `xs` ends in `r`, then `ys` from there ends in `o`: `xs ++ ys` ends in `o`
with the fuel of both. -/
theorem exec_append_ge (call : Oracle) : ∀ (n m : Nat) (xs ys : List Inst) (σ : State) (o : Out),
    exec call n xs σ ≠ .err → thenK call m ys (exec call n xs σ) = o → o ≠ .err →
    exec call (n + m) (xs ++ ys) σ = o := by
  have mono := exec_mono (OLe.refl call)
  intro n
  induction n with
  | zero => intro m xs ys σ o h; simp [exec] at h
  | succ n ih =>
    intro m xs ys σ o h hk ho
    rw [show n + 1 + m = (n + m) + 1 by omega]
    cases xs with
    | nil =>
      simp only [exec, thenK] at hk; subst hk
      simp only [List.nil_append]
      rw [show n + m + 1 = m + (n + 1) by omega]; exact mono m (n + 1) ys σ ho
    | cons i xs =>
      have go : ∀ σ', exec call n xs σ' ≠ .err → thenK call m ys (exec call n xs σ') = o →
          exec call (n + m) (xs ++ ys) σ' = o := fun σ' h1 h2 => ih m xs ys σ' o h1 h2 ho
      simp only [List.cons_append]
      cases i with
      | bin d op w a b =>
        simp only [exec] at h hk ⊢
        cases ha : opnd σ a <;> cases hb : opnd σ b <;> simp only [ha, hb] at h hk ⊢ <;>
          first | exact absurd rfl h | exact go _ h hk
      | not d w a =>
        simp only [exec] at h hk ⊢
        cases ha : opnd σ a <;> simp only [ha] at h hk ⊢ <;> first | exact absurd rfl h | exact go _ h hk
      | zext d f t a =>
        simp only [exec] at h hk ⊢
        cases ha : opnd σ a <;> simp only [ha] at h hk ⊢ <;> first | exact absurd rfl h | exact go _ h hk
      | trunc d f t a =>
        simp only [exec] at h hk ⊢
        cases ha : opnd σ a <;> simp only [ha] at h hk ⊢ <;> first | exact absurd rfl h | exact go _ h hk
      | sext d f t a =>
        simp only [exec] at h hk ⊢
        cases ha : opnd σ a <;> simp only [ha] at h hk ⊢ <;> first | exact absurd rfl h | exact go _ h hk
      | mov d a =>
        simp only [exec] at h hk ⊢
        cases ha : opnd σ a <;> simp only [ha] at h hk ⊢ <;> first | exact absurd rfl h | exact go _ h hk
      | select d ty c a b =>
        simp only [exec] at h hk ⊢
        cases hc : opnd σ c <;> cases ha : opnd σ a <;> cases hb : opnd σ b <;>
          simp only [hc, ha, hb] at h hk ⊢ <;> first | exact absurd rfl h | exact go _ h hk
      | assume c org =>
        simp only [exec] at h hk ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h hk ⊢; exact go _ h hk
          · simp only [hv, ↓reduceIte] at h; exact absurd rfl h
      | ite c t e =>
        simp only [exec] at h hk ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          have ha : exec call n (if v ≠ 0 then t else e) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [mono n m _ σ ha]
          cases hx : exec call n (if v ≠ 0 then t else e) σ <;> simp only [hx] at h hk ⊢
          case next σ' => exact go _ h hk
          all_goals (simp only [thenK] at hk; exact hk)
      | switch c w as d =>
        simp only [exec] at h hk ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          have ha : exec call n (Inst.pick v as d) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [mono n m _ σ ha]
          cases hx : exec call n (Inst.pick v as d) σ <;> simp only [hx] at h hk ⊢
          case next σ' => exact go _ h hk
          all_goals (simp only [thenK] at hk; exact hk)
      | block l body =>
        simp only [exec] at h hk ⊢
        have hb : exec call n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [mono n m _ σ hb]
        cases hx : exec call n body σ <;> simp only [hx] at h hk ⊢
        case next σ' => exact go _ h hk
        case br l' σ' =>
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h hk ⊢; exact go _ h hk
          · simp only [hl, ↓reduceIte, thenK] at hk ⊢; exact hk
        all_goals (simp only [thenK] at hk; exact hk)
      | loop l body =>
        simp only [exec] at h hk ⊢
        have hb : exec call n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [mono n m _ σ hb]
        cases hx : exec call n body σ <;> simp only [hx] at h hk ⊢
        case next σ' => exact go _ h hk
        case br l' σ' =>
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h hk ⊢
            have := ih m (Inst.loop l body :: xs) ys σ' o h hk ho
            simpa using this
          · simp only [hl, ↓reduceIte, thenK] at hk ⊢; exact hk
        all_goals (simp only [thenK] at hk; exact hk)
      | brIf c l =>
        simp only [exec] at h hk ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte, thenK] at hk ⊢; exact hk
          · simp only [hv, ↓reduceIte] at h hk ⊢; exact go _ h hk
      | ret vs =>
        simp only [exec] at h hk ⊢
        cases hv : vs.mapM (opnd σ) <;> simp only [hv, thenK] at h hk ⊢
        · exact absurd rfl h
        · exact hk
      | trap r k => simp only [exec, thenK] at hk ⊢; exact hk
      | br l => simp only [exec, thenK] at hk ⊢; exact hk
      | call k ds g args =>
        cases k with
        | extern => simp [exec] at h
        | direct =>
          simp only [exec] at h hk ⊢
          cases hv : args.mapM (opnd σ) with
          | none => simp [hv] at h
          | some xs =>
            simp only [hv] at h hk ⊢
            cases hr : call g xs with
            | none => simp [hr] at h
            | some r =>
              simp only [hr] at h hk ⊢
              cases r with
              | trap r => simp only [thenK] at hk ⊢; exact hk
              | ret vs =>
                simp only at h hk ⊢
                by_cases hl : vs.length = ds.length
                · simp only [hl, ↓reduceIte] at h hk ⊢; exact go _ h hk
                · simp only [hl, ↓reduceIte] at h; exact absurd rfl h
      | _ => simp [exec] at h

theorem exec_det {call : Oracle} {n m : Nat} {xs : List Inst} {σ : State} {o o' : Out}
    (h : exec call n xs σ = o) (ho : o ≠ .err) (h' : exec call m xs σ = o') (ho' : o' ≠ .err) :
    o = o' := by
  have e1 := exec_mono (OLe.refl call) n m xs σ (by rw [h]; exact ho)
  have e2 := exec_mono (OLe.refl call) m n xs σ (by rw [h']; exact ho')
  rw [Nat.add_comm] at e2
  rw [← h, ← h', ← e1, e2]

theorem Reach.det {call : Oracle} {xs : List Inst} {σ : State} {o o' : Out}
    (h : Reach call xs σ o) (h' : Reach call xs σ o') : o = o' := by
  obtain ⟨n, hn, ho⟩ := h; obtain ⟨m, hm, ho'⟩ := h'; exact exec_det hn ho hm ho'

/-- An outcome that is not falling through (nor `err`). -/
def Stops : Out → Prop
  | .next _ | .err => False
  | _ => True

/-- `xs ++ ys` ends in `o`: `xs` ends in some `r`, and `o` is `ys` from there if `r` falls
through, else `r`. -/
theorem reach_append {call : Oracle} {xs ys : List Inst} {σ : State} {o : Out} :
    Reach call (xs ++ ys) σ o ↔ ∃ r, Reach call xs σ r ∧
      ((∃ σ', r = .next σ' ∧ Reach call ys σ' o) ∨ (Stops r ∧ r = o)) := by
  constructor
  · rintro ⟨N, hN, ho⟩
    have e := exec_append_le call N xs ys σ (by rw [hN]; exact ho)
    rw [hN] at e
    cases hx : exec call N xs σ with
    | next σ' => rw [hx] at e; exact ⟨_, ⟨N, hx, by simp⟩, Or.inl ⟨σ', rfl, N, e.symm, ho⟩⟩
    | err => rw [hx] at e; exact absurd e ho
    | br l σ' => rw [hx] at e; exact ⟨_, ⟨N, hx, by simp⟩, Or.inr ⟨trivial, e.symm⟩⟩
    | ret vs σ' => rw [hx] at e; exact ⟨_, ⟨N, hx, by simp⟩, Or.inr ⟨trivial, e.symm⟩⟩
    | trap r σ' => rw [hx] at e; exact ⟨_, ⟨N, hx, by simp⟩, Or.inr ⟨trivial, e.symm⟩⟩
  · rintro ⟨r, ⟨N, hN, hr⟩, ⟨σ', rfl, M, hM, ho⟩ | ⟨hs, rfl⟩⟩
    · refine ⟨N + M, exec_append_ge call N M xs ys σ o (by rw [hN]; exact hr) ?_ ho, ho⟩
      rw [hN]; exact hM
    · refine ⟨N + 0, exec_append_ge call N 0 xs ys σ r (by rw [hN]; exact hr) ?_ hr, hr⟩
      rw [hN]; cases r <;> simp_all [Stops, thenK]

/-- Falling through `xs` into `ys`. -/
theorem reach_seq {call : Oracle} {xs ys : List Inst} {σ σ' : State} {o : Out}
    (h1 : Reach call xs σ (.next σ')) (h2 : Reach call ys σ' o) : Reach call (xs ++ ys) σ o :=
  reach_append.2 ⟨_, h1, Or.inl ⟨σ', rfl, h2⟩⟩

/-- Stopping in `xs` (a branch, return or trap): `ys` is not run. -/
theorem reach_stop {call : Oracle} {xs ys : List Inst} {σ : State} {o : Out}
    (h1 : Reach call xs σ o) (hs : Stops o) : Reach call (xs ++ ys) σ o :=
  reach_append.2 ⟨_, h1, Or.inr ⟨hs, rfl⟩⟩

theorem reach_nil {call : Oracle} {σ : State} : Reach call [] σ (.next σ) :=
  ⟨1, rfl, by simp⟩

theorem reach_nil_iff {call : Oracle} {σ : State} {o : Out} :
    Reach call [] σ o ↔ o = .next σ := by
  constructor
  · rintro ⟨n, hn, ho⟩
    cases n with
    | zero => simp [exec] at hn; exact absurd hn.symm ho
    | succ n => simp [exec] at hn; exact hn.symm
  · rintro rfl; exact reach_nil

/-! ## Code without calls is `FlowSem` -/

mutual
/-- No `call` at any depth. -/
def NoCall : List Inst → Prop
  | [] => True
  | i :: rest => NoCall rest ∧
      match i with
      | .call .. => False
      | .block _ b | .loop _ b => NoCall b
      | .ite _ t e => NoCall t ∧ NoCall e
      | .switch _ _ as d => NoCallArms as ∧ NoCall d
      | _ => True

/-- No `call` in any arm of a switch. -/
def NoCallArms : List (List Nat × List Inst) → Prop
  | [] => True
  | (_, b) :: rest => NoCall b ∧ NoCallArms rest
end

theorem NoCallArms.mem : ∀ {as : List (List Nat × List Inst)}, NoCallArms as → ∀ a ∈ as, NoCall a.2
  | [], _, _, h => by cases h
  | (_, b) :: rest, h, a, ha => by
    unfold NoCallArms at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact NoCallArms.mem h.2 a ha

/-- On code without calls, `exec` is `FlowSem.exec`, whatever the oracle: what is proved of
`FlowSem` holds of it. -/
theorem exec_eq_flowSem (call : Oracle) : ∀ (n : Nat) (xs : List Inst) (σ : State),
    NoCall xs → exec call n xs σ = FlowSem.exec n xs σ := by
  intro n
  induction n with
  | zero => intro xs σ _; simp [exec, FlowSem.exec]
  | succ n ih =>
    intro xs σ h
    cases xs with
    | nil => rfl
    | cons i rest =>
      unfold NoCall at h
      obtain ⟨hr, hi⟩ := h
      cases i with
      | bin d op w a b =>
        simp only [exec, FlowSem.exec]
        cases opnd σ a <;> cases opnd σ b <;> simp only [ih _ _ hr]
      | not d w a => simp only [exec, FlowSem.exec]; cases opnd σ a <;> simp only [ih _ _ hr]
      | zext d f t a => simp only [exec, FlowSem.exec]; cases opnd σ a <;> simp only [ih _ _ hr]
      | trunc d f t a => simp only [exec, FlowSem.exec]; cases opnd σ a <;> simp only [ih _ _ hr]
      | sext d f t a => simp only [exec, FlowSem.exec]; cases opnd σ a <;> simp only [ih _ _ hr]
      | mov d a => simp only [exec, FlowSem.exec]; cases opnd σ a <;> simp only [ih _ _ hr]
      | select d ty c a b =>
        simp only [exec, FlowSem.exec]
        cases opnd σ c <;> cases opnd σ a <;> cases opnd σ b <;> simp only [ih _ _ hr]
      | assume c o =>
        simp only [exec, FlowSem.exec]
        cases opnd σ c <;> simp only [ih _ _ hr]
      | ite c t e =>
        simp only [exec, FlowSem.exec]
        cases opnd σ c with
        | none => rfl
        | some v =>
          simp only
          have hb : NoCall (if v ≠ 0 then t else e) := by
            split
            · exact hi.1
            · exact hi.2
          rw [ih _ _ hb]
          cases FlowSem.exec n (if v ≠ 0 then t else e) σ <;> simp only [ih _ _ hr]
      | switch c w as d =>
        simp only [exec, FlowSem.exec]
        cases opnd σ c with
        | none => rfl
        | some v =>
          simp only
          have hb : NoCall (Inst.pick v as d) := Inst.pick_of v (NoCallArms.mem hi.1) hi.2
          rw [ih _ _ hb]
          cases FlowSem.exec n (Inst.pick v as d) σ <;> simp only [ih _ _ hr]
      | block l body =>
        simp only [exec, FlowSem.exec]
        rw [ih _ _ hi]
        cases FlowSem.exec n body σ <;> simp only [ih _ _ hr]
      | loop l body =>
        simp only [exec, FlowSem.exec]
        rw [ih _ _ hi]
        cases FlowSem.exec n body σ <;> simp only [ih _ _ hr]
        rw [ih _ _ (by unfold NoCall; exact ⟨hr, hi⟩)]
      | brIf c l =>
        simp only [exec, FlowSem.exec]
        cases opnd σ c <;> simp only [ih _ _ hr]
      | ret vs => rfl
      | trap r k => rfl
      | br l => rfl
      | call k ds g args => exact absurd hi (by simp)
      | _ => rfl

/-- The same for a whole call. -/
theorem runF_eq_flowSem (call : Oracle) (n : Nat) (f : Func) (args : List Nat)
    (h : NoCall f.body) : runF call n f args = FlowSem.run n f args := by
  simp only [runF, FlowSem.run, entry, exec_eq_flowSem call n f.body _ h]
  generalize FlowSem.exec n f.body _ = o
  cases o <;> rfl

end Clever.Flow.CallSem
