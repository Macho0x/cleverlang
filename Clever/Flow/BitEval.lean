import Lean.Elab.Command
import Std.Tactic.BVDecide
import Clever.Driver

/-!
# Clever.Flow.BitEval — straight-line Flow on bit vectors, for proofs about emitted code

`Clever/Tests/SignedProofs.lean` and `ViewsProofs.lean` state their facts about the code
`Flow/Lower.lean` (and `Legalize.desugarSigned`) actually emit, not about copies written by
hand. This module gives them the two pieces:

* `lowered% x [desugar] "src"` runs the front end and `Lower.lowerProgram` on `src` while
  the proof file is checked and defines `x : List Inst` as the body of its function `f`
  (with `desugar`, after `desugarSigned` with no native signed op: the wasm rewrite at every
  width). When Lower changes what it emits, the theorems are re-proved on the new code, or
  fail.
* `run` / `runN` evaluate such a body on bit vectors: every value is a 128-bit word,
  zero-extended from its width, and each `BinOp` is the `BitVec` operation of `binV`. The
  first trap is recorded by number (`code`); later instructions still run, so a statement
  about the result is only meaningful when `trap = 0`. Calls, memory and loops are not
  evaluated (`step` leaves the state alone; `straight` says a body has none of them).

Trusted: `binV` agrees with `Interp.binNat`, the interpreter's normative arithmetic. It is
checked by the `#guard` below on an edge grid of every op at every width, not proven.
-/

namespace Clever.Flow.BitEval

open _root_.Lean Elab Command



/-- `lowered% x [desugar] "src"`: `def x : List Inst :=` the body of `f` in `src`, as
lowered (and desugared) while this file is checked. -/
elab "lowered% " n:ident d:("desugar")? s:str : command => do
  let src := s.getString
  let some core := (Clever.Driver.frontend src).toOption
    | throwError s!"front end rejected: {src}"
  let m ← match Clever.Flow.Lower.lowerProgram core with
    | .ok m => pure m
    | .error e => throwError e
  let some f := m.findFunc? "f" | throwError "no function `f`"
  let f := if d.isSome then
      Clever.Flow.Legalize.desugarSigned (fun _ _ => false) (fun _ _ => false) f
    else f
  let stx ← match Parser.runParserCategory (← getEnv) `term (toString (repr f.body)) with
    | .ok t => pure t
    | .error e => throwError e
  elabCommand (← `(def $n : List Clever.Flow.Inst := $(⟨stx⟩)))

abbrev V := BitVec 128

/-- A `w`-bit value as a Flow word. -/
def up {n : Nat} (x : BitVec n) : V := x.setWidth 128

def b2v (b : Bool) : V := if b then 1 else 0

/-- `w.bits`, reducible, so that `BitVec (wb .w64)` is `BitVec 64` to instance search and
rewriting. -/
abbrev wb : W → Nat
  | .w1 => 1 | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64 | .w128 => 128

/-- `2 * w.bits` as a numeral (`bv_decide` needs numeral widths). -/
def dbl : W → Nat
  | .w1 => 2 | .w8 => 16 | .w16 => 32 | .w32 => 64 | .w64 => 128 | .w128 => 256

/-- `op` at width `w` on bit vectors. -/
def binV (op : BinOp) (w : W) (a b : V) : V :=
  let x := a.setWidth (wb w)
  let y := b.setWidth (wb w)
  match op with
  | .add => up (x + y) | .sub => up (x - y) | .mul => up (x * y)
  | .and => up (x &&& y) | .or => up (x ||| y) | .xor => up (x ^^^ y)
  | .shl => up (x <<< y) | .lshr => up (x >>> y) | .ashr => up (x.sshiftRight' y)
  | .udiv => up (x / y) | .urem => up (x % y)
  | .sdiv => up (x.sdiv y) | .srem => up (x.srem y)
  | .mulhiU => up ((x.setWidth (dbl w) * y.setWidth (dbl w)).extractLsb' (wb w) (wb w))
  | .mulhiS => up ((x.signExtend (dbl w) * y.signExtend (dbl w)).extractLsb' (wb w) (wb w))
  | .eq => b2v (x == y) | .ne => b2v (!(x == y))
  | .ult => b2v (x.ult y) | .ule => b2v (x.ule y) | .ugt => b2v (y.ult x) | .uge => b2v (y.ule x)
  | .slt => b2v (x.slt y) | .sle => b2v (x.sle y) | .sgt => b2v (y.slt x) | .sge => b2v (y.sle x)
  -- the amount is taken modulo the width (`y % k`), as `Interp.binNat` does
  | .rotl => let s := y % BitVec.ofNat _ (wb w)
             up ((x <<< s) ||| (x >>> (BitVec.ofNat _ (wb w) - s)))
  | .rotr => let s := y % BitVec.ofNat _ (wb w)
             up ((x >>> s) ||| (x <<< (BitVec.ofNat _ (wb w) - s)))

/-- The operands of the check below: the edges of width `w` and of its shift amounts, a
value with no symmetry (rotates) and, at 1 bit, both values. -/
def grid (w : W) : List Nat :=
  ([0, 1, 2, 3, w.bits / 2, w.bits - 1, w.bits, w.bits + 1, 2 * w.bits, w.minBits - 1, w.minBits,
    w.minBits + 1, 0x0123456789ABCDEF0F1E2D3C4B5A6978, w.mask - 1, w.mask].map (w.wrap ·)).eraseDups

/-- `binV` is `Interp.binNat` (the reference semantics) on `op` at width `w`, on the grid. -/
def agrees (op : BinOp) (w : W) : Bool :=
  (grid w).all fun a => (grid w).all fun b =>
    -- shifts and divisions only where Flow defines them (amount < w, divisor ≠ 0); a rotate
    -- is defined for every amount
    ([BinOp.shl, .lshr, .ashr].contains op && b ≥ w.bits) ||
    ([BinOp.udiv, .urem, .sdiv, .srem].contains op && b == 0) ||
    (binV op w (BitVec.ofNat 128 a) (BitVec.ofNat 128 b)).toNat ==
      Clever.Flow.Interp.binNat op w a b

/-- Every `BinOp` (`binOps_all`: none is missing). -/
def binOps : List BinOp :=
  [.add, .sub, .mul, .mulhiU, .mulhiS, .udiv, .urem, .sdiv, .srem, .and, .or, .xor, .shl, .lshr,
   .ashr, .rotl, .rotr, .eq, .ne, .ult, .ule, .ugt, .uge, .slt, .sle, .sgt, .sge]

theorem binOps_all (op : BinOp) : op ∈ binOps := by cases op <;> simp [binOps]

#guard [W.w1, .w8, .w16, .w32, .w64, .w128].all fun w => binOps.all (agrees · w)

/-- Trap reasons by number (`0`: no trap). -/
def code : TrapReason → BitVec 8
  | .overflow => 1 | .divByZero => 2 | .outOfBounds => 3 | .badShift => 4
  | .unreachable => 5 | .contract => 6 | .overlap => 7 | .measure => 8 | .recMeasure => 9
  | .unwrap => 10 | .outOfMemory => 11 | .deadlock => 12 | .boundary => 13
  | .stackOverflow => 14

structure St where
  env  : Nat → V
  trap : BitVec 8 := 0

def St.opv (s : St) : Operand → V
  | .local i => s.env i
  | .imm _ k => BitVec.ofNat 128 k

def St.set (s : St) (d : Nat) (v : V) : St :=
  { s with env := fun j => if j = d then v else s.env j }

/-- One straight-line instruction. Anything else leaves the state alone; the theorems below
are only stated for bodies made of these. -/
def step (s : St) : Inst → St
  | .bin d op w a b => s.set d (binV op w (s.opv a) (s.opv b))
  | .sext d f t a => s.set d (up (((s.opv a).setWidth (wb f)).signExtend (wb t)))
  | .zext d f _ a => s.set d (up ((s.opv a).setWidth (wb f)))
  | .trunc d _ t a => s.set d (up ((s.opv a).setWidth (wb t)))
  | .mov d a => s.set d (s.opv a)
  | .ite c [.trap r _] [] =>
    { s with trap := if s.trap == 0 && s.opv c != 0 then code r else s.trap }
  | _ => s

/-- Parameters are locals `0, 1, ..`. -/
def run (xs : List Inst) (args : List V) : St :=
  xs.foldl step { env := fun j => args.getD j 0 }

/-- The value returned by the body's final `ret`. -/
def retOf (xs : List Inst) (s : St) : V :=
  match xs.getLast? with
  | some (.ret [o]) => s.opv o
  | _ => 0

/-- Every body below is straight-line: only the instructions `step` knows, then `ret`. -/
def straight (xs : List Inst) : Bool :=
  xs.dropLast.all (fun
    | .bin .. | .sext .. | .zext .. | .trunc .. | .mov .. => true
    | .ite _ [.trap ..] [] => true
    | _ => false) && xs.getLast? matches some (.ret [_])

/-- `run` for bodies with nested `ite`s (each arm evaluated when its condition holds, down to
depth 8), and `trap` anywhere. -/
def exec : Nat → St → List Inst → St
  | 0, s, _ => s
  | f + 1, s, xs => xs.foldl (fun s i => match i with
      | .ite c t e =>
        -- both arms, merged per field (keeps the state a structure for `bv_decide`)
        let b := s.opv c != 0
        let s₁ := exec f s t
        let s₂ := exec f s e
        { env := fun j => if b then s₁.env j else s₂.env j,
          trap := if b then s₁.trap else s₂.trap }
      | .switch c _ as d =>
        -- the default, then each arm from the last: the first arm with the value wins
        let v := s.opv c
        as.foldr (fun (ks, b) acc =>
          let hit := ks.any fun k => v == BitVec.ofNat 128 k
          let s₁ := exec f s b
          { env := fun j => if hit then s₁.env j else acc.env j,
            trap := if hit then s₁.trap else acc.trap }) (exec f s d)
      | .trap r _ => { s with trap := if s.trap == 0 then code r else s.trap }
      | i => step s i) s

def runN (xs : List Inst) (args : List V) : St :=
  exec 8 { env := fun j => args.getD j 0 } xs

end Clever.Flow.BitEval
