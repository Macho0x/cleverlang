import Clever.Prim.Base
import Clever.Prim.Scalar
import Clever.Prim.Vec
import Clever.Prim.Ct
import Clever.Prim.Float

/-!
# Clever.Prim — the primitive registry (SPEC-v1 §2 F3)

`Prim` is the sum of the three families. Every compiler stage handles a primitive once,
generically, through the functions below, so **adding a primitive touches only its family
file**. A family provides, for its own inductive `P`:

| Function | Used by |
|---|---|
| `names : List String` | Elab (reserved names) |
| `typeOf name form args : Option (Except String (Typing P))` | Elab |
| `flowSig : P → Sig` | Lower, the interpreter's checker, Legalize |
| `eval : P → List PVal → List PVal`, **the reference semantics** | Interp, Optimize's folder |
| `emitC p wasm dsts args`, `cPrelude wasm used` | C printer (both dialects) |
| `emitLean p args`, `leanPrelude used` | Lean model |
| `expand? p dsts args fresh` | Legalize (both wasm routes) |

The v0 intrinsics (`mulHi`, `mulWide`, `rotl`, `rotr`) are not primitives; they stay where
they were.
-/

namespace Clever

open Clever.Flow (W VTy LocalId Operand)

/-- A primitive of any family. -/
inductive Prim where
  | scalar (p : ScalarPrim)
  | vec (p : VecPrim)
  | ct (p : CtPrim)
  /-- The float operations (SPEC-v3 §5.7, `Clever/Prim/Float.lean`). -/
  | float (p : FloatPrim)
  deriving Repr, BEq

instance : Inhabited Prim := ⟨.scalar default⟩

namespace Prim

/-- Every surface name some family defines. A user declaration with one of these names is a
compile error (SPEC-v1 §1.2 rule 6). -/
def names : List String := ScalarPrim.names ++ VecPrim.names ++ CtPrim.names ++ FloatPrim.names

def name : Prim → String
  | .scalar p => p.name | .vec p => p.name | .ct p => p.name | .float p => p.name

private def lift {P : Type} (f : P → Prim) (t : Typing P) : Typing Prim :=
  { prim := f t.prim, argTys := t.argTys, constArgs := t.constArgs, ret := t.ret }

/-- Type the application `name` (written in `form`) to `args`: `none` if no family defines
it, otherwise the primitive with its argument and result types, or an error message (without
a position; Elab adds it). -/
def typeOf (name : String) (form : Form) (args : List ArgInfo) :
    Option (Except String (Typing Prim)) :=
  match ScalarPrim.typeOf name form args with
  | some r => some (r.map (lift .scalar))
  | none =>
    match VecPrim.typeOf name form args with
    | some r => some (r.map (lift .vec))
    | none =>
      match CtPrim.typeOf name form args with
      | some r => some (r.map (lift .ct))
      | none => (FloatPrim.typeOf name form args).map (·.map (lift .float))

/-- An upper bound of result `k` of the primitive, tighter than its type's (`none`: only
the type's). -/
def resultMax : Prim → Nat → Option Nat
  | .scalar p => p.resultMax | .vec p => p.resultMax | _ => fun _ => none

def flowSig : Prim → Sig
  | .scalar p => p.flowSig | .vec p => p.flowSig | .ct p => p.flowSig | .float p => p.flowSig

/-- **The reference semantics of a primitive.** -/
def eval : Prim → List PVal → List PVal
  | .scalar p => p.eval | .vec p => p.eval | .ct p => p.eval | .float p => p.evalAny

def emitC : Prim → (wasm : Bool) → (dsts args : List String) → Except String (List String)
  | .scalar p => p.emitC | .vec p => p.emitC | .ct p => p.emitC | .float p => p.emitC

/-- C definitions needed by the primitives a module uses (typedefs, helpers). -/
def cPrelude (wasm : Bool) (used : List Prim) (headers := true) : List String :=
  ScalarPrim.cPrelude wasm (used.filterMap fun | .scalar p => some p | _ => none) ++
  VecPrim.cPrelude wasm (used.filterMap fun | .vec p => some p | _ => none) headers ++
  CtPrim.cPrelude wasm (used.filterMap fun | .ct p => some p | _ => none) ++
  FloatPrim.cPrelude wasm (used.filterMap fun | .float p => some p | _ => none)

def emitLean : Prim → List String → String
  | .scalar p => p.emitLean | .vec p => p.emitLean | .ct p => p.emitLean | .float p => p.emitLean

/-- Model prelude lines for the primitives a program uses. -/
def leanPrelude (used : List Prim) : List String :=
  ScalarPrim.leanPrelude (used.filterMap fun | .scalar p => some p | _ => none) ++
  VecPrim.leanPrelude (used.filterMap fun | .vec p => some p | _ => none) ++
  CtPrim.leanPrelude (used.filterMap fun | .ct p => some p | _ => none) ++
  FloatPrim.leanPrelude (used.filterMap fun | .float p => some p | _ => none)

def expand? : Prim → List LocalId → List Operand → LocalId → Option Expansion
  | .scalar p => p.expand? | .vec p => p.expand? | .ct p => p.expand? | .float p => p.expand?

end Prim
end Clever
