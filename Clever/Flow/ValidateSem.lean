import Clever.Flow.Interp
import Std.Data.TreeMap

/-!
# Clever.Flow.ValidateSem — a total semantics of Flow for the validator's proofs

`FlowSem.exec` is a big-step evaluator of Flow instruction lists, total by fuel, written
from the semantics `Clever/Flow/IR.lean` documents and `Clever/Flow/Interp.lean` runs:
values are naturals (a `bv w` value below `2^w`, a pointer its address), every operation is
the interpreter's own `Interp.binNat` / `Interp.notNat` / `Interp.sextNat` (truncation keeps
the low bits), a condition is true iff it is not 0, and control flow is the structured
control of `IR.lean` (`block`, `loop`, `ite`, `br`, `brIf`, `ret`, `trap`).

Every run ends in a fallthrough, a branch to a label, a return, a trap, or `err`. `err`
means "not described here": reading a local that was never written (an interpreter error),
a violated `assume` (an interpreter error), running out of fuel, or an instruction outside
the part of Flow this file describes yet (memory, calls, primitives, the heap, `par`):
`Clever/Flow/ValidateSound.lean` proves the validator sound for functions made of the
instructions described here, and says nothing about a run that is `err`. The guards the
linear engine removed are ruled out by `dropG` (an `assume` that fails where such a guard
would fire): the soundness theorem is about the input with them ruled out, and the linear
engine's certificate is what says nothing is lost.

Why a semantics of its own: the interpreter's machine (`Interp.exec`, `Interp.runLoop`,
`Interp.callF`) is a `partial def`, so Lean cannot reason about it. As for
`Clever/Kernel/CoreSem.lean`, that this file agrees with the interpreter on the part it
describes is a reading of the same definitions, not a theorem; it uses no other operation
on values than the interpreter's.

Types are not checked here: like the interpreter, which rejects an ill-typed module before
running it, the soundness theorem assumes both functions are well typed (`WellTyped`), so
every operand of a `bv w` operation is below `2^w`.
-/

namespace Clever.Flow.FlowSem

open Clever.Flow

/-- The locals written so far and their values. -/
abbrev Env := Std.TreeMap Nat Nat

structure State where
  env : Env := {}

def State.set (σ : State) (x : LocalId) (v : Nat) : State := { σ with env := σ.env.insert x v }

/-- How running a list of instructions ends. -/
inductive Out where
  /-- Control fell off the end of the list. -/
  | next (σ : State)
  /-- `br l` to an enclosing `block` or `loop`. -/
  | br (l : String) (σ : State)
  | ret (vs : List Nat) (σ : State)
  | trap (r : TrapReason) (σ : State)
  /-- Not described (see the module doc). -/
  | err

/-- The value of an operand: an immediate, or a local that was written. -/
def opnd (σ : State) : Operand → Option Nat
  | .imm _ n => some n
  | .local x => σ.env[x]?

/-- Truncation to `t`: the low `t.bits` bits. -/
def truncNat (t : W) (n : Nat) : Nat := n % t.modulus

/-- The value of a unary operation (`k`: 0 not, 1 zext, 2 trunc, otherwise sext), as the
validator's term graph numbers them. -/
def unNat (k : Nat) (fw tw : W) (n : Nat) : Nat :=
  match k with
  | 0 => Interp.notNat tw n
  | 1 => n
  | 2 => truncNat tw n
  | _ => Interp.sextNat fw tw n

/-- Run `xs` from `σ` with `fuel`. Each instruction costs a unit of fuel, and so does each
iteration of a loop. -/
def exec : Nat → List Inst → State → Out
  | 0, _, _ => .err
  | _ + 1, [], σ => .next σ
  | fuel + 1, i :: rest, σ =>
    match i with
    | .bin d op w a b =>
      match opnd σ a, opnd σ b with
      | some x, some y => exec fuel rest (σ.set d (Interp.binNat op w x y))
      | _, _ => .err
    | .not d w a =>
      match opnd σ a with
      | some x => exec fuel rest (σ.set d (Interp.notNat w x))
      | none => .err
    | .zext d _ _ a =>
      match opnd σ a with
      | some x => exec fuel rest (σ.set d x)
      | none => .err
    | .trunc d _ t a =>
      match opnd σ a with
      | some x => exec fuel rest (σ.set d (truncNat t x))
      | none => .err
    | .sext d f t a =>
      match opnd σ a with
      | some x => exec fuel rest (σ.set d (Interp.sextNat f t x))
      | none => .err
    | .select d _ c a b =>
      -- all three are operands: each is read
      match opnd σ c, opnd σ a, opnd σ b with
      | some vc, some va, some vb => exec fuel rest (σ.set d (if vc ≠ 0 then va else vb))
      | _, _, _ => .err
    | .mov d a =>
      match opnd σ a with
      | some x => exec fuel rest (σ.set d x)
      | none => .err
    | .assume c _ =>
      match opnd σ c with
      | some v => if v ≠ 0 then exec fuel rest σ else .err
      | none => .err
    | .ite c t e =>
      match opnd σ c with
      | some v =>
        match exec fuel (if v ≠ 0 then t else e) σ with
        | .next σ' => exec fuel rest σ'
        | o => o
      | none => .err
    | .switch c _ as d =>
      match opnd σ c with
      | some v =>
        match exec fuel (Inst.pick v as d) σ with
        | .next σ' => exec fuel rest σ'
        | o => o
      | none => .err
    | .block l body =>
      match exec fuel body σ with
      | .next σ' => exec fuel rest σ'
      | .br l' σ' => if l' = l then exec fuel rest σ' else .br l' σ'
      | o => o
    | .loop l body =>
      -- falling off the end of the body leaves the loop; `br l` starts it again
      match exec fuel body σ with
      | .next σ' => exec fuel rest σ'
      | .br l' σ' => if l' = l then exec fuel (i :: rest) σ' else .br l' σ'
      | o => o
    | .br l => .br l σ
    | .brIf c l =>
      match opnd σ c with
      | some v => if v ≠ 0 then .br l σ else exec fuel rest σ
      | none => .err
    | .ret vs =>
      match vs.mapM (opnd σ) with
      | some xs => .ret xs σ
      | none => .err
    | .trap r _ => .trap r σ
    | _ => .err

/-- What a call of a function does: it returns values or traps. -/
inductive Res where
  | ret (vs : List Nat)
  | trap (r : TrapReason)
  deriving DecidableEq, Repr

/-- The types of `f`'s locals (the first declaration of each id), as the validator reads
them (`Validate.checkFunc`). -/
def tyMap (f : Func) : Std.HashMap LocalId VTy :=
  f.locals.foldl (fun m l => if m.contains l.id then m else m.insert l.id l.ty) {}

/-- A value of type `t`: below `2^w` for `bv w`, an address below `2^64` for a pointer. -/
def TyVal : Option VTy → Nat → Prop
  | some (.bv w), v => v < w.modulus
  | some .ptr, v => v < 2 ^ 64
  | _, _ => False

instance (t : Option VTy) (v : Nat) : Decidable (TyVal t v) := by
  unfold TyVal; split <;> infer_instance

/-- Arguments of the parameters' types, one per parameter. -/
def argsOk (f : Func) (args : List Nat) : Bool :=
  args.length == f.params.length &&
    (f.params.zip args).all fun (p, v) => decide (TyVal ((tyMap f).get? p) v)

/-- Call `f` with `args`: `none` for `err` (ill-typed arguments, falling off the end of a
function with results, or a run that is not described). -/
def run (fuel : Nat) (f : Func) (args : List Nat) : Option Res :=
  if !argsOk f args then none else
  let σ : State := { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} }
  match exec fuel f.body σ with
  | .ret vs _ => some (.ret vs)
  | .trap r _ => some (.trap r)
  | .next _ => if f.results.isEmpty then some (.ret []) else none
  | _ => none

/-- `g` refines `f`: whenever `f` returns or traps, `g` does the same (with enough fuel).
A run of `f` that is `err` constrains nothing. -/
def Refines (f g : Func) : Prop :=
  ∀ (args : List Nat) (fuel : Nat) (r : Res), run fuel f args = some r →
    ∃ fuel', run fuel' g args = some r

/-! ## Well-typed functions

The typing rules of `IR.lean` that the soundness proof uses, for the instructions this file
describes (exact and relaxed forms): each operand of a `bv w` operation is a `bv w` local or
an immediate below `2^w`, each destination has the type of its value. -/

/-- Operand `o` has type `t` under the local types `tm`. -/
def OpTy (tm : Std.HashMap LocalId VTy) (o : Operand) (t : VTy) : Prop :=
  match o with
  | .imm w n => t = .bv w ∧ n < w.modulus
  | .local x => tm.get? x = some t

def InstTy (tm : Std.HashMap LocalId VTy) (results : List VTy) : Inst → Prop
  | .bin d op w a b => OpTy tm a (.bv w) ∧ OpTy tm b (.bv w) ∧
      (if op.isComparison then ∃ v, tm.get? d = some (.bv v) else tm.get? d = some (.bv w))
  | .not d w a => OpTy tm a (.bv w) ∧ tm.get? d = some (.bv w)
  | .zext d f t a => OpTy tm a (.bv f) ∧ tm.get? d = some (.bv t) ∧ f.bits ≤ t.bits
  | .trunc d f t a => OpTy tm a (.bv f) ∧ tm.get? d = some (.bv t)
  | .sext d f t a => OpTy tm a (.bv f) ∧ tm.get? d = some (.bv t)
  | .select d ty c a b => (∃ v, OpTy tm c (.bv v)) ∧ OpTy tm a ty ∧ OpTy tm b ty ∧
      tm.get? d = some ty
  | .mov d a => ∃ t, OpTy tm a t ∧ tm.get? d = some t
  | .ret vs => vs.length = results.length ∧ ∀ p ∈ vs.zip results, OpTy tm p.1 p.2
  | .ite c _ _ => ∃ v, OpTy tm c (.bv v)
  | .switch c w _ _ => OpTy tm c (.bv w)
  | .brIf c _ => ∃ v, OpTy tm c (.bv v)
  | .assume c _ => ∃ v, OpTy tm c (.bv v)
  | _ => True

mutual
/-- Every instruction of `xs` (at any depth) is well typed. -/
def AllTy (tm : Std.HashMap LocalId VTy) (results : List VTy) : List Inst → Prop
  | [] => True
  | i :: rest => InstTy tm results i ∧ AllTy tm results rest ∧
      match i with
      | .block _ b | .loop _ b => AllTy tm results b
      | .ite _ t e => AllTy tm results t ∧ AllTy tm results e
      | .switch _ _ as d => AllTyArms tm results as ∧ AllTy tm results d
      | _ => True

/-- Every arm of a switch is well typed. -/
def AllTyArms (tm : Std.HashMap LocalId VTy) (results : List VTy) :
    List (List Nat × List Inst) → Prop
  | [] => True
  | (_, b) :: rest => AllTy tm results b ∧ AllTyArms tm results rest
end

def WellTyped (f : Func) : Prop := AllTy (tyMap f) f.results f.body

/-! ## Fuel -/

/-- More fuel does not change a run that is not `err`. -/
theorem exec_mono : ∀ (n m : Nat) (xs : List Inst) (σ : State), exec n xs σ ≠ .err →
    exec (n + m) xs σ = exec n xs σ := by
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
          (match o with | some x => exec n rest (f x) | none => Out.err) ≠ .err →
          (match o with | some x => exec (n + m) rest (f x) | none => Out.err) =
            (match o with | some x => exec n rest (f x) | none => Out.err) := by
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
          have hb : exec n (if v ≠ 0 then t else e) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [ih m _ _ hb]
          cases hx : exec n (if v ≠ 0 then t else e) σ with
          | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
          | _ => rfl
      | switch c w as d =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          have hb : exec n (Inst.pick v as d) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [ih m _ _ hb]
          cases hx : exec n (Inst.pick v as d) σ with
          | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
          | _ => rfl
      | block l body =>
        simp only [exec] at h ⊢
        have hb : exec n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [ih m _ _ hb]
        cases hx : exec n body σ with
        | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          split
          · next hl => simp only [hl, ↓reduceIte] at h; exact ih m _ _ h
          · rfl
        | _ => rfl
      | loop l body =>
        simp only [exec] at h ⊢
        have hb : exec n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [ih m _ _ hb]
        cases hx : exec n body σ with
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
      | _ => simp [exec] at h

/-! ## Outcomes, without fuel -/

/-- `xs` run from `σ` ends in `o` (with enough fuel; never `err`). -/
def Reach (xs : List Inst) (σ : State) (o : Out) : Prop := ∃ n, exec n xs σ = o ∧ o ≠ .err

theorem exec_det {n m : Nat} {xs : List Inst} {σ : State} {o o' : Out} (h : exec n xs σ = o)
    (ho : o ≠ .err) (h' : exec m xs σ = o') (ho' : o' ≠ .err) : o = o' := by
  have e1 := exec_mono n m xs σ (by rw [h]; exact ho)
  have e2 := exec_mono m n xs σ (by rw [h']; exact ho')
  rw [Nat.add_comm] at e2
  rw [← h, ← h', ← e1, e2]

theorem Reach.det {xs : List Inst} {σ : State} {o o' : Out} (h : Reach xs σ o) (h' : Reach xs σ o') :
    o = o' := by
  obtain ⟨n, hn, ho⟩ := h; obtain ⟨m, hm, ho'⟩ := h'; exact exec_det hn ho hm ho'

/-- An outcome that is not falling through (nor `err`). -/
def Stops : Out → Prop
  | .next _ | .err => False
  | _ => True

/-- `ys` run with fuel `n` from where `r` falls through, or `r` if it does not. -/
def thenK (n : Nat) (ys : List Inst) : Out → Out
  | .next σ' => exec n ys σ'
  | o => o

/-- With one more unit of fuel: the same. -/
theorem then_succ (n : Nat) (ys : List Inst) (r : Out) (h : thenK n ys r ≠ .err) :
    thenK n ys r = thenK (n + 1) ys r := by
  cases r with
  | next σ' => exact (exec_mono n 1 ys σ' h).symm
  | _ => rfl

/-- Running `xs ++ ys`: `xs`, then `ys` if `xs` falls through. With fuel `n` for the whole,
`xs` and `ys` each get at most `n`. -/
theorem exec_append_le : ∀ (n : Nat) (xs ys : List Inst) (σ : State),
    exec n (xs ++ ys) σ ≠ .err → exec n (xs ++ ys) σ = thenK n ys (exec n xs σ) := by
  intro n
  induction n with
  | zero => intro xs ys σ h; simp [exec] at h
  | succ n ih =>
    intro xs ys σ h
    cases xs with
    | nil => simp [exec, thenK]
    | cons i xs =>
      have rest : ∀ σ', exec n (xs ++ ys) σ' ≠ .err →
          exec n (xs ++ ys) σ' = thenK (n + 1) ys (exec n xs σ') := by
        intro σ' h
        have e := ih xs ys σ' h
        rw [e]; exact then_succ n ys _ (by rw [← e]; exact h)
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
          cases hx : exec n (if v ≠ 0 then t else e) σ <;> simp only [hx] at h ⊢ <;>
            first | rfl | exact rest _ h
      | switch c w as d =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          cases hx : exec n (Inst.pick v as d) σ <;> simp only [hx] at h ⊢ <;>
            first | rfl | exact rest _ h
      | block l body =>
        simp only [exec] at h ⊢
        cases hx : exec n body σ with
        | next σ' => simp only [hx] at h ⊢; exact rest _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h ⊢; exact rest _ h
          · simp only [hl, ↓reduceIte]; rfl
        | _ => rfl
      | loop l body =>
        simp only [exec] at h ⊢
        cases hx : exec n body σ with
        | next σ' => simp only [hx] at h ⊢; exact rest _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h ⊢
            have := ih (Inst.loop l body :: xs) ys σ' (by simpa using h)
            simp only [List.cons_append] at this
            rw [this]; exact then_succ n ys _ (by rw [← this]; exact h)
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
      | ret vs =>
        simp only [exec]; cases vs.mapM (opnd σ) <;> rfl
      | trap r k => rfl
      | br l => rfl
      | _ => simp [exec] at h

/-- Conversely: if `xs` ends in `r` and then `ys` ends in `o`, the run of `xs ++ ys` ends in
`o` with the fuel of both. -/
theorem exec_append_ge : ∀ (n m : Nat) (xs ys : List Inst) (σ : State) (o : Out),
    exec n xs σ ≠ .err → thenK m ys (exec n xs σ) = o → o ≠ .err →
    exec (n + m) (xs ++ ys) σ = o := by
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
      rw [show n + m + 1 = m + (n + 1) by omega]; exact exec_mono m (n + 1) ys σ ho
    | cons i xs =>
      have go : ∀ σ', exec n xs σ' ≠ .err → thenK m ys (exec n xs σ') = o →
          exec (n + m) (xs ++ ys) σ' = o := fun σ' h1 h2 => ih m xs ys σ' o h1 h2 ho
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
          have ha : exec n (if v ≠ 0 then t else e) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [exec_mono n m _ σ ha]
          cases hx : exec n (if v ≠ 0 then t else e) σ <;> simp only [hx] at h hk ⊢
          case next σ' => exact go _ h hk
          all_goals (simp only [thenK] at hk; exact hk)
      | switch c w as d =>
        simp only [exec] at h hk ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          have ha : exec n (Inst.pick v as d) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [exec_mono n m _ σ ha]
          cases hx : exec n (Inst.pick v as d) σ <;> simp only [hx] at h hk ⊢
          case next σ' => exact go _ h hk
          all_goals (simp only [thenK] at hk; exact hk)
      | block l body =>
        simp only [exec] at h hk ⊢
        have hb : exec n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [exec_mono n m _ σ hb]
        cases hx : exec n body σ <;> simp only [hx] at h hk ⊢
        case next σ' => exact go _ h hk
        case br l' σ' =>
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h hk ⊢; exact go _ h hk
          · simp only [hl, ↓reduceIte, thenK] at hk ⊢; exact hk
        all_goals (simp only [thenK] at hk; exact hk)
      | loop l body =>
        simp only [exec] at h hk ⊢
        have hb : exec n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [exec_mono n m _ σ hb]
        cases hx : exec n body σ <;> simp only [hx] at h hk ⊢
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
      | _ => simp [exec] at h

theorem exec_ite {n : Nat} {c : Operand} {t e rest : List Inst} {σ : State} {v : Nat}
    (hc : opnd σ c = some v) :
    exec (n + 1) (Inst.ite c t e :: rest) σ = thenK n rest (exec n (if v ≠ 0 then t else e) σ) := by
  simp only [exec, hc]
  cases exec n (if v ≠ 0 then t else e) σ <;> rfl

/-- A branch whose condition is `v`: its arm, then the rest. -/
theorem reach_ite {c : Operand} {t e rest : List Inst} {σ : State} {v : Nat} {o : Out}
    (hc : opnd σ c = some v) :
    Reach (Inst.ite c t e :: rest) σ o ↔ Reach ((if v ≠ 0 then t else e) ++ rest) σ o := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [exec] at hN; exact absurd hN.symm ho
    | succ N =>
      rw [exec_ite hc] at hN
      have harm : exec N (if v ≠ 0 then t else e) σ ≠ .err := by
        intro he; rw [he] at hN; exact ho (by rw [← hN]; rfl)
      exact ⟨N + N, exec_append_ge N N _ rest σ o harm hN ho, ho⟩
  · rintro ⟨N, hN, ho⟩
    refine ⟨N + 1, ?_, ho⟩
    rw [exec_ite hc, ← exec_append_le N _ rest σ (by rw [hN]; exact ho), hN]

theorem exec_switch {n : Nat} {c : Operand} {w : W} {as : List (List Nat × List Inst)}
    {d rest : List Inst} {σ : State} {v : Nat} (hc : opnd σ c = some v) :
    exec (n + 1) (Inst.switch c w as d :: rest) σ = thenK n rest (exec n (Inst.pick v as d) σ) := by
  simp only [exec, hc]
  cases exec n (Inst.pick v as d) σ <;> rfl

/-- A switch whose scrutinee is `v`: the arm `v` picks, then the rest. -/
theorem reach_switch {c : Operand} {w : W} {as : List (List Nat × List Inst)} {d rest : List Inst}
    {σ : State} {v : Nat} {o : Out} (hc : opnd σ c = some v) :
    Reach (Inst.switch c w as d :: rest) σ o ↔ Reach (Inst.pick v as d ++ rest) σ o := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [exec] at hN; exact absurd hN.symm ho
    | succ N =>
      rw [exec_switch hc] at hN
      have harm : exec N (Inst.pick v as d) σ ≠ .err := by
        intro he; rw [he] at hN; exact ho (by rw [← hN]; rfl)
      exact ⟨N + N, exec_append_ge N N _ rest σ o harm hN ho, ho⟩
  · rintro ⟨N, hN, ho⟩
    refine ⟨N + 1, ?_, ho⟩
    rw [exec_switch hc, ← exec_append_le N _ rest σ (by rw [hN]; exact ho), hN]

/-- `xs ++ ys` ends in `o`: `xs` ends in some `r`, and `o` is `ys` from there if `r` falls
through, else `r`. -/
theorem reach_append {xs ys : List Inst} {σ : State} {o : Out} :
    Reach (xs ++ ys) σ o ↔ ∃ r, Reach xs σ r ∧
      ((∃ σ', r = .next σ' ∧ Reach ys σ' o) ∨ (Stops r ∧ r = o)) := by
  constructor
  · rintro ⟨N, hN, ho⟩
    have e := exec_append_le N xs ys σ (by rw [hN]; exact ho)
    rw [hN] at e
    cases hx : exec N xs σ with
    | next σ' => rw [hx] at e; exact ⟨_, ⟨N, hx, by simp⟩, Or.inl ⟨σ', rfl, N, e.symm, ho⟩⟩
    | err => rw [hx] at e; exact absurd e ho
    | br l σ' => rw [hx] at e; exact ⟨_, ⟨N, hx, by simp⟩, Or.inr ⟨trivial, e.symm⟩⟩
    | ret vs σ' => rw [hx] at e; exact ⟨_, ⟨N, hx, by simp⟩, Or.inr ⟨trivial, e.symm⟩⟩
    | trap r σ' => rw [hx] at e; exact ⟨_, ⟨N, hx, by simp⟩, Or.inr ⟨trivial, e.symm⟩⟩
  · rintro ⟨r, ⟨N, hN, hr⟩, ⟨σ', rfl, M, hM, ho⟩ | ⟨hs, rfl⟩⟩
    · refine ⟨N + M, exec_append_ge N M xs ys σ o (by rw [hN]; exact hr) ?_ ho, ho⟩
      rw [hN]; exact hM
    · refine ⟨N + 0, exec_append_ge N 0 xs ys σ r (by rw [hN]; exact hr) ?_ hr, hr⟩
      rw [hN]; cases r <;> simp_all [Stops, thenK]

/-! ## Blocks, branches out, assumptions -/

theorem exec_succ_block {n : Nat} {l : String} {body rest : List Inst} {σ : State} :
    exec (n + 1) (Inst.block l body :: rest) σ =
      match exec n body σ with
      | .next σ' => exec n rest σ'
      | .br l' σ' => if l' = l then exec n rest σ' else .br l' σ'
      | o => o := by
  simp only [exec]

/-- A `block`: its body ends in `r`; the rest runs when `r` falls through or branches to the
block's label, and otherwise `r` is the outcome. -/
theorem reach_block {l : String} {body rest : List Inst} {σ : State} {o : Out} :
    Reach (Inst.block l body :: rest) σ o ↔ ∃ r, Reach body σ r ∧
      ((∃ σ', (r = .next σ' ∨ r = .br l σ') ∧ Reach rest σ' o) ∨
        (Stops r ∧ (∀ σ', r ≠ .br l σ') ∧ r = o)) := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [exec] at hN; exact absurd hN.symm ho
    | succ N =>
      rw [exec_succ_block] at hN
      cases hb : exec N body σ with
      | next σ' => rw [hb] at hN; exact ⟨_, ⟨N, hb, by simp⟩, Or.inl ⟨σ', Or.inl rfl, N, hN, ho⟩⟩
      | br l' σ' =>
        rw [hb] at hN
        by_cases hl : l' = l
        · subst hl; simp only [↓reduceIte] at hN
          exact ⟨_, ⟨N, hb, by simp⟩, Or.inl ⟨σ', Or.inr rfl, N, hN, ho⟩⟩
        · simp only [hl, ↓reduceIte] at hN
          exact ⟨_, ⟨N, hb, by simp⟩, Or.inr ⟨trivial, fun σ'' h => hl (by cases h; rfl), hN⟩⟩
      | ret vs σ' => rw [hb] at hN; exact ⟨_, ⟨N, hb, by simp⟩, Or.inr ⟨trivial, fun _ h => (by cases h), hN⟩⟩
      | trap r σ' => rw [hb] at hN; exact ⟨_, ⟨N, hb, by simp⟩, Or.inr ⟨trivial, fun _ h => (by cases h), hN⟩⟩
      | err => rw [hb] at hN; exact absurd hN.symm ho
  · rintro ⟨r, ⟨N, hN, hr⟩, ⟨σ', hσ, M, hM, ho⟩ | ⟨hs, hnb, rfl⟩⟩
    · refine ⟨N + M + 1, ?_, ho⟩
      rw [exec_succ_block, show N + M = N + M from rfl, exec_mono N M body σ (by rw [hN]; exact hr), hN]
      rcases hσ with rfl | rfl
      · simp only; rw [Nat.add_comm]; exact (exec_mono M N rest σ' (by rw [hM]; exact ho)).trans hM
      · simp only [↓reduceIte]; rw [Nat.add_comm]; exact (exec_mono M N rest σ' (by rw [hM]; exact ho)).trans hM
    · refine ⟨N + 1, ?_, hr⟩
      rw [exec_succ_block, hN]
      cases r with
      | next σ' => exact absurd hs id
      | err => exact absurd hs id
      | br l' σ' =>
        have : l' ≠ l := fun he => hnb σ' (by rw [he])
        simp only [this, ↓reduceIte]
      | ret vs σ' => rfl
      | trap r σ' => rfl

theorem reach_br {l : String} {rest : List Inst} {σ : State} {o : Out} :
    Reach (Inst.br l :: rest) σ o ↔ o = .br l σ := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [exec] at hN; exact absurd hN.symm ho
    | succ N => simp only [exec] at hN; exact hN.symm
  · rintro rfl; exact ⟨1, rfl, by simp⟩

theorem reach_brIf {c : Operand} {l : String} {rest : List Inst} {σ : State} {v : Nat} {o : Out}
    (hc : opnd σ c = some v) :
    Reach (Inst.brIf c l :: rest) σ o ↔ (v ≠ 0 ∧ o = .br l σ) ∨ (v = 0 ∧ Reach rest σ o) := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [exec] at hN; exact absurd hN.symm ho
    | succ N =>
      simp only [exec, hc] at hN
      by_cases hv : v ≠ 0
      · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at hN; exact Or.inl ⟨hv, hN.symm⟩
      · simp only [hv, ↓reduceIte] at hN; exact Or.inr ⟨by simpa using hv, N, hN, ho⟩
  · rintro (⟨hv, rfl⟩ | ⟨hv, N, hN, ho⟩)
    · exact ⟨1, by simp [exec, hc, hv], by simp⟩
    · exact ⟨N + 1, by simp [exec, hc, hv, hN], ho⟩

theorem reach_assume {c : Operand} {org : String} {rest : List Inst} {σ : State} {v : Nat}
    {o : Out} (hc : opnd σ c = some v) :
    Reach (Inst.assume c org :: rest) σ o ↔ v ≠ 0 ∧ Reach rest σ o := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [exec] at hN; exact absurd hN.symm ho
    | succ N =>
      simp only [exec, hc] at hN
      by_cases hv : v ≠ 0
      · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at hN; exact ⟨hv, N, hN, ho⟩
      · simp only [hv, ↓reduceIte] at hN; exact absurd hN.symm ho
  · rintro ⟨hv, N, hN, ho⟩
    exact ⟨N + 1, by simp [exec, hc, hv, hN], ho⟩

/-! ## Guards the linear engine removed

The linear engine removes a guard `ite c [trap _ k] []` when its checked certificate shows
that the trap never fires (SPEC-v2 §1.6). The validator relies on that: it skips the guard
on the input side and lets both sides assume `c = 0` from there. `dropG ks xs` states the
reliance as code: each guard whose site is in `ks` becomes `ite c [assume 0] []`, an error
(constrains nothing) where the guard would fire, and nothing where it does not. The
soundness theorem is about the input with its removed guards dropped; that this refines the
input is what the linear engine's certificate says. -/

/-- The site of a guard `ite c [trap _ k] []`, from its arms. -/
def guardOf : List Inst → List Inst → Option Nat
  | [.trap _ k], [] => some k
  | _, _ => none

/-- A guard whose firing is ruled out: an error where it would fire. -/
def deadGuard (c : Operand) : Inst := .ite c [.assume (.imm .w1 0) "a guard the linear engine removed"] []

mutual
def dropGI (ks : Nat → Bool) : Inst → Inst
  | .ite c t e =>
    match guardOf t e with
    | some k => if ks k then deadGuard c else .ite c t e
    | none => .ite c (dropG ks t) (dropG ks e)
  | .block l b => .block l (dropG ks b)
  | .loop l b => .loop l (dropG ks b)
  | .switch c w as d => .switch c w (dropGA ks as) (dropG ks d)
  | i => i

/-- `xs` with the guards at the sites `ks` ruled out (`deadGuard`). -/
def dropG (ks : Nat → Bool) : List Inst → List Inst
  | [] => []
  | i :: rest => dropGI ks i :: dropG ks rest

/-- `dropG` on every arm of a switch. -/
def dropGA (ks : Nat → Bool) : List (List Nat × List Inst) → List (List Nat × List Inst)
  | [] => []
  | (k, b) :: rest => (k, dropG ks b) :: dropGA ks rest
end

/-- `f` with the guards at the sites `ks` (the linear engine's removals) ruled out. -/
def dropGuards (ks : List Nat) (f : Func) : Func := { f with body := dropG (fun k => ks.contains k) f.body }

theorem dropG_append (ks : Nat → Bool) : ∀ (xs ys : List Inst), dropG ks (xs ++ ys) = dropG ks xs ++ dropG ks ys
  | [], _ => rfl
  | i :: xs, ys => by simp only [List.cons_append, dropG, dropG_append ks xs ys]

mutual
theorem dropGI_none : ∀ (i : Inst), dropGI (fun _ => false) i = i
  | .ite c t e => by
    unfold dropGI
    split
    · rfl
    · rw [dropG_none t, dropG_none e]
  | .block l b => by unfold dropGI; rw [dropG_none b]
  | .loop l b => by unfold dropGI; rw [dropG_none b]
  | .switch c w as d => by unfold dropGI; rw [dropGA_none as, dropG_none d]
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .mov .. | .alloca ..
  | .dataAddr .. | .addr .. | .load .. | .store .. | .memcpy .. | .memset .. | .prim ..
  | .vload .. | .vstore .. | .assume .. | .par .. | .copyBytes .. | .fillBytes .. | .call ..
  | .trap .. | .halloc .. | .hfree .. | .hrealloc .. | .arenaEnter .. | .arenaExit .. | .br .. | .brIf .. | .ret .. => by
    unfold dropGI; rfl

/-- Ruling out no guard changes nothing. -/
theorem dropG_none : ∀ (xs : List Inst), dropG (fun _ => false) xs = xs
  | [] => rfl
  | i :: rest => by simp only [dropG, dropGI_none i, dropG_none rest]

theorem dropGA_none : ∀ (as : List (List Nat × List Inst)), dropGA (fun _ => false) as = as
  | [] => rfl
  | (k, b) :: rest => by simp only [dropGA, dropG_none b, dropGA_none rest]
end

theorem dropGuards_nil (f : Func) : dropGuards [] f = f := by
  simp only [dropGuards, List.contains_nil]
  exact congrArg (fun b => { f with body := b }) (dropG_none f.body)

/-- A guard ruled out: the run goes on only where it would not fire. -/
theorem reach_deadGuard {c : Operand} {rest : List Inst} {σ : State} {v : Nat} {o : Out}
    (hc : opnd σ c = some v) : Reach (deadGuard c :: rest) σ o ↔ v = 0 ∧ Reach rest σ o := by
  unfold deadGuard
  rw [reach_ite hc]
  by_cases hv : v ≠ 0
  · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte, List.cons_append, false_and, iff_false]
    rw [reach_assume (v := 0) rfl]; simp
  · simp only [hv, ↓reduceIte, List.nil_append, true_and]
    simp only [ne_eq, Decidable.not_not] at hv; exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩

/-- `f` refines `g` and `g` refines `h`: `f` is refined by `h`. -/
theorem Refines.trans {f g h : Func} (h1 : Refines f g) (h2 : Refines g h) : Refines f h := by
  intro args fuel r hr
  obtain ⟨fuel', h'⟩ := h1 args fuel r hr
  exact h2 args fuel' r h'

/-! ## Loops -/

theorem exec_succ_loop {n : Nat} {l : String} {body rest : List Inst} {σ : State} :
    exec (n + 1) (Inst.loop l body :: rest) σ =
      match exec n body σ with
      | .next σ' => exec n rest σ'
      | .br l' σ' => if l' = l then exec n (Inst.loop l body :: rest) σ' else .br l' σ'
      | o => o := by
  simp only [exec]
  try (cases exec n body σ <;> rfl)

/-- The iterations of `loop l body` from `σ`: a run of the body that branches to `l` starts the
next one; the first that does not ends the loop, with its outcome `r`. -/
inductive LoopRuns (l : String) (body : List Inst) : State → Out → Prop
  | last {σ : State} {r : Out} : Reach body σ r → (∀ σ', r ≠ .br l σ') → LoopRuns l body σ r
  | again {σ σ' : State} {r : Out} : Reach body σ (.br l σ') → LoopRuns l body σ' r →
      LoopRuns l body σ r

theorem LoopRuns.ne_err {l : String} {body : List Inst} {σ : State} {r : Out}
    (h : LoopRuns l body σ r) : r ≠ .err := by
  induction h with
  | last hr _ => obtain ⟨_, _, hne⟩ := hr; exact hne
  | again _ _ ih => exact ih

/-- A `loop`: its iterations end in `r`; the rest runs when `r` falls through, and otherwise
`r` is the outcome. -/
theorem reach_loop {l : String} {body rest : List Inst} {σ : State} {o : Out} :
    Reach (Inst.loop l body :: rest) σ o ↔ ∃ r, LoopRuns l body σ r ∧
      ((∃ σ', r = .next σ' ∧ Reach rest σ' o) ∨ (Stops r ∧ r = o)) := by
  constructor
  · rintro ⟨N, hN, ho⟩
    induction N generalizing σ with
    | zero => simp [exec] at hN; exact absurd hN.symm ho
    | succ N ih =>
      rw [exec_succ_loop] at hN
      cases hb : exec N body σ with
      | next σ' =>
        rw [hb] at hN
        exact ⟨_, .last ⟨N, hb, by simp⟩ (fun _ h => by cases h), Or.inl ⟨σ', rfl, N, hN, ho⟩⟩
      | br l' σ' =>
        rw [hb] at hN
        by_cases hl : l' = l
        · subst hl; simp only [↓reduceIte] at hN
          obtain ⟨r, hr, hc⟩ := ih hN
          exact ⟨r, .again ⟨N, hb, by simp⟩ hr, hc⟩
        · simp only [hl, ↓reduceIte] at hN; subst hN
          exact ⟨_, .last ⟨N, hb, by simp⟩ (fun σ'' h => hl (by cases h; rfl)), Or.inr ⟨trivial, rfl⟩⟩
      | ret vs σ' =>
        rw [hb] at hN; subst hN
        exact ⟨_, .last ⟨N, hb, by simp⟩ (fun _ h => by cases h), Or.inr ⟨trivial, rfl⟩⟩
      | trap r σ' =>
        rw [hb] at hN; subst hN
        exact ⟨_, .last ⟨N, hb, by simp⟩ (fun _ h => by cases h), Or.inr ⟨trivial, rfl⟩⟩
      | err => rw [hb] at hN; exact absurd hN.symm ho
  · rintro ⟨r, hr, hc⟩
    induction hr with
    | @last σ r hb hnb =>
      obtain ⟨N, hN, hne⟩ := hb
      rcases hc with ⟨σ', rfl, M, hM, ho⟩ | ⟨hs, rfl⟩
      · refine ⟨N + M + 1, ?_, ho⟩
        rw [exec_succ_loop, exec_mono N M body σ (by rw [hN]; exact hne), hN]
        simp only
        rw [Nat.add_comm]; exact (exec_mono M N rest σ' (by rw [hM]; exact ho)).trans hM
      · refine ⟨N + 1, ?_, hne⟩
        rw [exec_succ_loop, hN]
        cases r with
        | next σ' => exact absurd hs id
        | err => exact absurd hs id
        | br l' σ' =>
          have : l' ≠ l := fun he => hnb σ' (by rw [he])
          simp only [this, ↓reduceIte]
        | ret vs σ' => rfl
        | trap r σ' => rfl
    | @again σ σ' r hb _ ih =>
      obtain ⟨N, hN, hne⟩ := hb
      obtain ⟨M, hM, ho⟩ := ih hc
      refine ⟨N + M + 1, ?_, ho⟩
      rw [exec_succ_loop, exec_mono N M body σ (by rw [hN]; exact hne), hN]
      simp only [↓reduceIte]
      rw [Nat.add_comm]; exact (exec_mono M N _ σ' (by rw [hM]; exact ho)).trans hM

/-- The state an outcome carries (none for `err`). -/
def Out.state? : Out → Option State
  | .next σ | .br _ σ | .ret _ σ | .trap _ σ => some σ
  | .err => none

end Clever.Flow.FlowSem
