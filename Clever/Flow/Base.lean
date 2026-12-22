/-!
# Clever.Flow.Base — the value-level vocabulary of Flow

Bitvector widths, value types, locals, operands and binary operators. They are documented in
`Clever/Flow/IR.lean`, which holds the instructions; they live here so that the primitive
registry (`Clever/Prim.lean`), which `Inst.prim` refers to, can be defined before `Inst`.
-/

namespace Clever.Flow

/-- Bitvector widths. -/
inductive W where
  | w1 | w8 | w16 | w32 | w64 | w128
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable, Ord

namespace W

def bits : W → Nat
  | .w1 => 1 | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64 | .w128 => 128

/-- Bytes occupied in memory (`w1` takes one byte). -/
def bytes : W → Nat
  | .w1 => 1 | .w8 => 1 | .w16 => 2 | .w32 => 4 | .w64 => 8 | .w128 => 16

def ofBits? : Nat → Option W
  | 1 => some .w1 | 8 => some .w8 | 16 => some .w16 | 32 => some .w32 | 64 => some .w64
  | 128 => some .w128 | _ => none

def modulus (w : W) : Nat := 2 ^ w.bits
def mask (w : W) : Nat := w.modulus - 1

/-- `modulus` as compiled (`@[csimp] modulus_eq_lit`): a literal per width, not a big-number
power on every use. The definition above stays what every proof unfolds. -/
def modulusLit : W → Nat
  | .w1 => 2 | .w8 => 256 | .w16 => 65536 | .w32 => 4294967296
  | .w64 => 18446744073709551616 | .w128 => 340282366920938463463374607431768211456

/-- `mask` as compiled (`@[csimp] mask_eq_lit`). -/
def maskLit : W → Nat
  | .w1 => 1 | .w8 => 255 | .w16 => 65535 | .w32 => 4294967295
  | .w64 => 18446744073709551615 | .w128 => 340282366920938463463374607431768211455

@[csimp] theorem modulus_eq_lit : @modulus = @modulusLit := by
  funext w; cases w <;> rfl

@[csimp] theorem mask_eq_lit : @mask = @maskLit := by
  funext w; cases w <;> rfl

def wrap (w : W) (n : Nat) : Nat := n % w.modulus

/-- The two's-complement reading of the bits `n < 2^w`: `n` if `n < 2^(w-1)`, else
`n - 2^w` (SPEC-v2 §2.3, `sv`). -/
def sval (w : W) (n : Nat) : Int :=
  if n < 2 ^ (w.bits - 1) then (n : Int) else (n : Int) - (w.modulus : Int)

/-- The bits of the integer `i` modulo `2^w` (inverse of `sval` on the signed range). -/
def ofInt (w : W) (i : Int) : Nat := (i % (w.modulus : Int)).toNat

/-- `2^(w-1)`: the bits of the most negative signed value. -/
def minBits (w : W) : Nat := 2 ^ (w.bits - 1)

instance : ToString W := ⟨fun w => s!"i{w.bits}"⟩

end W

/-- Types of Flow values. -/
inductive VTy where
  | bv (w : W)
  | ptr
  /-- `n` lanes of `lane` bits each (v1 §7); every lane `< 2^lane.bits`. Lane 0 is the
  lowest-addressed lane in memory. Not allowed for `Target.wasm` or `Target.w32`. -/
  | vec (lane : W) (n : Nat)
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

instance : ToString VTy := ⟨fun
  | .bv w => toString w | .ptr => "ptr" | .vec l n => s!"v{n}x{l}"⟩

def VTy.i1 : VTy := .bv .w1
def VTy.i32 : VTy := .bv .w32
def VTy.i64 : VTy := .bv .w64

/-- Local variable identifier (unique within a function). -/
abbrev LocalId := Nat

/-- A local: parameter, temp (`mutable = false`, single static write) or slot (`mutable`). -/
structure Local where
  id      : LocalId
  /-- Debug name (source variable name or `t17`); not necessarily unique; backends that print
  names should combine it with `id`. -/
  name    : String
  ty      : VTy
  mutable : Bool := false
  /-- `likely` / `unlikely` (SPEC-v3 §6.13): the value a branch on this `bv 1` local is
  expected to find. Advisory, read only by the C printer (`__builtin_expect`, which is the
  identity): no pass may depend on it, and a pass that loses it loses nothing but the hint. -/
  hint    : Option Bool := none
  deriving Repr, BEq, Inhabited

/-- Instruction operands. -/
inductive Operand where
  | local (id : LocalId)
  /-- Immediate bitvector constant; `value < 2^w`. -/
  | imm (w : W) (value : Nat)
  deriving Repr, BEq, Inhabited

def Operand.true_ : Operand := .imm .w1 1
def Operand.false_ : Operand := .imm .w1 0

/-- Binary ops (see module doc for exact semantics). -/
inductive BinOp where
  | add | sub | mul | mulhiU
  | udiv | urem
  | and | or | xor
  | shl | lshr | rotl | rotr
  | eq | ne | ult | ule | ugt | uge
  /-- Signed ops (SPEC-v2 §2.3): operands read as two's complement. `sdiv`/`srem` truncate
  toward zero (backend precondition: divisor ≠ 0 and not `MIN / -1`; the interpreter
  follows SMT-LIB `bvsdiv`/`bvsrem` outside it), `ashr` is the arithmetic shift right
  (precondition: amount < w), `mulhiS` the high half of the signed product (`w ≤ 64`). -/
  | sdiv | srem | ashr
  | slt | sle | sgt | sge
  | mulhiS
  deriving Repr, BEq, Inhabited, DecidableEq

namespace BinOp

/-- Comparisons produce `bv 1`; everything else produces `bv w`. -/
def isComparison : BinOp → Bool
  | .eq | .ne | .ult | .ule | .ugt | .uge => true
  | .slt | .sle | .sgt | .sge => true
  | _ => false

/-- Ops that read their operands as two's-complement numbers. -/
def isSigned : BinOp → Bool
  | .sdiv | .srem | .ashr | .slt | .sle | .sgt | .sge | .mulhiS => true
  | _ => false

/-- Widths at which the op is well formed (`mulhiU` only up to 64 bits). -/
def validAt : BinOp → W → Bool
  | .mulhiU, w => w.bits ≤ 64
  | .mulhiS, w => w.bits ≤ 64
  | _, _ => true

/-- Textual mnemonic (used by `Flow` pretty-printers and C comments). -/
def mnemonic : BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .mulhiU => "mulhi_u"
  | .udiv => "udiv" | .urem => "urem" | .and => "and" | .or => "or" | .xor => "xor"
  | .shl => "shl" | .lshr => "lshr" | .rotl => "rotl" | .rotr => "rotr"
  | .eq => "eq" | .ne => "ne" | .ult => "ult" | .ule => "ule" | .ugt => "ugt" | .uge => "uge"
  | .sdiv => "sdiv" | .srem => "srem" | .ashr => "ashr" | .mulhiS => "mulhi_s"
  | .slt => "slt" | .sle => "sle" | .sgt => "sgt" | .sge => "sge"

end BinOp

end Clever.Flow
