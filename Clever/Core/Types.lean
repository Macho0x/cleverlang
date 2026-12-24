import Clever.Prim.SoftFloat
import Std.Data.HashMap

/-!
# Clever.Core.Types — semantic types of Clever v0

Shared by Elab, Ownership, Lower, LeanModel and the interpreter's marshalling.

* `Width` — the unsigned integer widths (`U8 … U128`).
* `Ty` — resolved types. There is **no reference type**: borrows (`&T`, `&mut T`) are a
  property of a parameter (`Core.BorrowMode`), never of a value. A borrowed parameter's `Ty`
  is the pointee type.
* `DataDef` / `RecordEnv` — record definitions, needed to compute layouts.
* Memory layout (`Ty.sizeOf`, `Ty.alignOf`, `fieldOffset`) — the single source of truth for
  how arrays and records are laid out in memory. Lower, the interpreter, the C printer and the
  wasm emitter must all use these functions so data passed across the C/wasm ABI agrees.
* `Value` — compile-time values (folded `const`s; interpreter inputs and outputs).
-/

namespace Clever.Core

/-- Unsigned integer widths. -/
inductive Width where
  | w8 | w16 | w32 | w64 | w128
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable, Ord

namespace Width

def bits : Width → Nat
  | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64 | .w128 => 128

def bytes (w : Width) : Nat := w.bits / 8

def ofBits? : Nat → Option Width
  | 8 => some .w8 | 16 => some .w16 | 32 => some .w32 | 64 => some .w64 | 128 => some .w128
  | _ => none

def all : List Width := [.w8, .w16, .w32, .w64, .w128]

/-- `2^bits`. -/
def modulus (w : Width) : Nat := 2 ^ w.bits

/-- Largest representable value, `2^bits - 1`. -/
def maxVal (w : Width) : Nat := w.modulus - 1

/-- Does the natural number `n` fit in this width? -/
def fits (w : Width) (n : Nat) : Bool := n < w.modulus

/-- Reduce modulo `2^bits` (wrapping semantics). -/
def wrap (w : Width) (n : Nat) : Nat := n % w.modulus

/-- The width with twice as many bits (used by `mulWide`); `none` for `w128`. -/
def double? : Width → Option Width
  | .w8 => some .w16 | .w16 => some .w32 | .w32 => some .w64 | .w64 => some .w128
  | .w128 => none

/-- Surface type name: `U8`, …, `U128`. -/
def typeName (w : Width) : String := s!"U{w.bits}"

/-- Signed surface type name: `I8`, …, `I128` (SPEC-v2 §2). -/
def sTypeName (w : Width) : String := s!"I{w.bits}"

/-- `2^(bits-1)`: the bits of the most negative signed value. -/
def minBits (w : Width) : Nat := 2 ^ (w.bits - 1)

/-- The two's-complement value of the bits `n < 2^bits`. -/
def sval (w : Width) (n : Nat) : Int :=
  if n < w.minBits then (n : Int) else (n : Int) - (w.modulus : Int)

/-- The bits of `i` modulo `2^bits`. -/
def ofInt (w : Width) (i : Int) : Nat := (i % (w.modulus : Int)).toNat

/-- Is the integer `i` in the signed range `[-2^(bits-1), 2^(bits-1))`? -/
def sfits (w : Width) (i : Int) : Bool := -(w.minBits : Int) ≤ i && i < (w.minBits : Int)

/-- Is `a` strictly narrower than `b`? -/
def lt (a b : Width) : Bool := a.bits < b.bits

def le (a b : Width) : Bool := a.bits ≤ b.bits

instance : ToString Width := ⟨typeName⟩

end Width

/-- Resolved Clever types. All v0 types are value types (copied on assignment / by-value pass). -/
inductive Ty where
  | bool
  | uint (w : Width)
  /-- `I8`..`I128` (SPEC-v2 §2): two's complement of width `w`. -/
  | sint (w : Width)
  /-- `F32` (`w = w32`) and `F64` (`w = w64`), IEEE 754 binary32/binary64 (SPEC-v3 §5.7).
  In memory and in Flow its bit pattern, like a `U32`/`U64`; every operation is a float
  primitive (`Clever/Prim/Float.lean`). `fast` marks `FastF32` (only with `w32`): the same
  bits and the same CPU semantics, approximate on Metal (SPEC-v3 §5.7); its operations are
  `FloatPrim.fast` primitives. -/
  | float (w : Width) (fast : Bool)
  | unit
  /-- `Array<elem, len>`: fixed length, `len` already resolved to a number. -/
  | array (elem : Ty) (len : Nat)
  /-- A record declared with `data name(...)`; look its fields up in the `RecordEnv`. -/
  | record (name : String)
  /-- `Vec<lane, n>` (v1 §7): `n` lanes of `lane`; a value type that lives in locals. -/
  | vec (lane : Width) (n : Nat)
  /-- `Slice<elem>` (v1 §3): a borrowed run of elements, `(ptr, len)`. Only the type of a
  `&` / `&mut` parameter and of slice places; never the type of a value. -/
  | slice (elem : Ty)
  /-- `(T1, ..., Tn)` (v1 §4): only the result type of a function or builtin. -/
  | tuple (elems : List Ty)
  /-- A sum type (SPEC-v3 §1): a user `enum E` (`args = []`), or the built-in generic enums
  `Option<T>` (`adt "Option" [T]`, written `T?`) and `Result<T, E>`
  (`adt "Result" [T, E]`). Its definition is `RecordEnv.enumDef?`. -/
  | adt (name : String) (args : List Ty)
  /-- `Buf<T>` (SPEC-v3 §2.2): an owned, growable, copy-on-write sequence of `elem` on the
  heap. `Bytes` in value position is `buf u8`. A value of this type is a pointer to a heap
  block (8 bytes in memory on every target); it is affine (§2.3). -/
  | buf (elem : Ty)
  /-- A type parameter `T` of a generic function (SPEC-v3 §3.2). Only in generic
  definitions; Mono (`Core/Mono.lean`) substitutes it away before Ownership and Lower. -/
  | tvar (name : String)
  /-- `String` (SPEC-v3 §2.2): UTF-8 bytes, the value class `String(val utf8: Bytes)`. Only
  Elab sees it: `Core/Strings.lean` erases it to `buf u8` before every later pass (the host
  interface keeps it in `Func.hostSig`). -/
  | str
  /-- `RawPtr` (SPEC-v3 §11.4): an address, usable only in `unsafe` code; a Flow `ptr`
  (8 bytes in memory on every target). Not affine, never dropped. -/
  | rawPtr
  deriving Repr, BEq, Inhabited, Hashable

namespace Ty

def u8 : Ty := .uint .w8
def u16 : Ty := .uint .w16
def u32 : Ty := .uint .w32
def u64 : Ty := .uint .w64
def u128 : Ty := .uint .w128

/-- The integer width, if this is an unsigned integer type. -/
def width? : Ty → Option Width
  | .uint w => some w
  | _ => none

def isUInt : Ty → Bool
  | .uint _ => true
  | _ => false

def isSInt : Ty → Bool
  | .sint _ => true
  | _ => false

/-- An integer type, signed or unsigned: `(signed, width)`. -/
def int? : Ty → Option (Bool × Width)
  | .uint w => some (false, w)
  | .sint w => some (true, w)
  | _ => none

def isInt (t : Ty) : Bool := t.int?.isSome

/-- The integer width of an integer type of either signedness. -/
def intWidth? (t : Ty) : Option Width := t.int?.map (·.2)

def isBool : Ty → Bool
  | .bool => true
  | _ => false

/-- `F32` / `F64` (SPEC-v3 §5.7). -/
def isFloat : Ty → Bool
  | .float _ _ => true
  | _ => false

/-- `FastF32` (SPEC-v3 §5.7). -/
def isFast : Ty → Bool
  | .float _ f => f
  | _ => false

/-- Does the type contain a `FastF32` anywhere? -/
partial def hasFastWith (fields : String → List Ty) : Ty → Bool
  | .float _ f => f
  | .array e _ | .slice e | .buf e => hasFastWith fields e
  | .tuple ts | .adt _ ts => ts.any (hasFastWith fields)
  | .record r => (fields r).any (hasFastWith fields)
  | _ => false

/-- Does the type contain a float anywhere (fields, elements, payloads)? Records and enums
are looked up through `fields`. -/
partial def hasFloatWith (fields : String → List Ty) : Ty → Bool
  | .float _ _ => true
  | .array e _ | .slice e | .buf e => hasFloatWith fields e
  | .tuple ts | .adt _ ts => ts.any (hasFloatWith fields)
  | .record r => (fields r).any (hasFloatWith fields)
  | _ => false

def isUnit : Ty → Bool
  | .unit => true
  | _ => false

/-- Scalars are passed in registers / SSA values: `Bool`, `U*`, `Unit`. -/
def isScalar : Ty → Bool
  | .bool | .uint _ | .sint _ | .float _ _ | .unit => true
  | _ => false

/-- Aggregates live in memory in Flow: arrays, records and enums. -/
def isAggregate : Ty → Bool
  | .array .. | .record _ | .adt .. => true
  | _ => false

def isAdt : Ty → Bool
  | .adt .. => true
  | _ => false

/-- `T?` / `Option<T>`: the payload type. -/
def option? : Ty → Option Ty
  | .adt "Option" [t] => some t
  | _ => none

/-- `Result<T, E>`: the two payload types. -/
def result? : Ty → Option (Ty × Ty)
  | .adt "Result" [t, e] => some (t, e)
  | _ => none

def option (t : Ty) : Ty := .adt "Option" [t]
def result (t e : Ty) : Ty := .adt "Result" [t, e]

def isVec : Ty → Bool
  | .vec .. => true
  | _ => false

def isSlice : Ty → Bool
  | .slice _ => true
  | _ => false

def isTuple : Ty → Bool
  | .tuple _ => true
  | _ => false

/-- The name of the generic record that a tuple of `n` components with an aggregate or heap
component is (SPEC-v3 §16.8): `Tuple$n<T0, .., Tn-1>` with fields `_0`, .., `_{n-1}`. -/
def tupleRecName (n : Nat) : String := s!"Tuple${n}"

/-- A tuple held as the generic record `Tuple$n` (before Mono; Mono makes it a record). -/
def isTupleRec : Ty → Bool
  | .adt n (_ :: _) => n.startsWith "Tuple$"
  | _ => false

/-- A tuple of either kind: scalar components (`Ty.tuple`) or the record `Tuple$n`. -/
def isTupleLike (t : Ty) : Bool := t.isTuple || t.isTupleRec

/-- `Buf<T>` / `Bytes` (SPEC-v3 §2.2). -/
def isBuf : Ty → Bool
  | .buf _ => true
  | _ => false

/-- Element type of a `Buf<T>`. -/
def buf? : Ty → Option Ty
  | .buf e => some e
  | _ => none

/-- A heap type (SPEC-v3 §2.3): a `Buf` (so `Bytes`), or anything containing one. Heap
values are affine: they move, `share()` makes a second reference, drops are implicit. -/
partial def isHeap : Ty → Bool
  | .buf _ | .str | .adt "std$Map" _ | .adt "std$Set" _ => true
  | .slice e => isHeap e
  | .tuple ts => ts.any isHeap
  | _ => false

/-- Element type of a slice type. -/
def slice? : Ty → Option Ty
  | .slice e => some e
  | _ => none

/-- Components of a result type: the elements of a tuple, nothing for `Unit`, else the type
itself. -/
def components : Ty → List Ty
  | .tuple ts => ts
  | .unit => []
  | t => [t]

/-- Element type and length, if this is an array type. -/
def array? : Ty → Option (Ty × Nat)
  | .array e n => some (e, n)
  | _ => none

/-- Surface syntax for the type, for error messages and the Lean model. -/
partial def toString : Ty → String
  | .bool => "Bool"
  | .uint w => w.typeName
  | .sint w => w.sTypeName
  | .float w f => if f then "FastF32" else s!"F{w.bits}"
  | .unit => "Unit"
  | .array e n => s!"Array<{toString e}, {n}>"
  | .record n => n
  | .vec l n => s!"Vec<{l.typeName}, {n}>"
  | .slice e => s!"Slice<{toString e}>"
  | .tuple ts => "(" ++ ", ".intercalate (ts.map toString) ++ ")"
  | .adt "Option" [t] => toString t ++ "?"
  | .adt "std$Map" [k, v] => s!"Map<{toString k}, {toString v}>"
  | .adt "std$Set" [k] => s!"Set<{toString k}>"
  | .adt n [] => n
  | .adt n as@(_ :: _) =>
    if n.startsWith "Tuple$" then "(" ++ ", ".intercalate (as.map toString) ++ ")"
    else n ++ "<" ++ ", ".intercalate (as.map toString) ++ ">"
  | .buf (.uint .w8) => "Bytes"
  | .buf e => s!"Buf<{toString e}>"
  | .tvar n => n
  | .str => "String"
  | .rawPtr => "RawPtr"

instance : ToString Ty := ⟨toString⟩

/-- Does the type mention a type parameter? -/
partial def hasTvar : Ty → Bool
  | .tvar _ => true
  | .array e _ | .slice e | .buf e => hasTvar e
  | .adt _ as => as.any hasTvar
  | .tuple ts => ts.any hasTvar
  | _ => false

/-- The type parameters the type mentions. -/
partial def tvarsOf : Ty → List String
  | .tvar n => [n]
  | .array e _ | .slice e | .buf e => tvarsOf e
  | .adt _ as => as.flatMap tvarsOf
  | .tuple ts => ts.flatMap tvarsOf
  | _ => []

/-- Substitute type parameters (SPEC-v3 §3.2); unknown ones are left alone. -/
partial def subst (σ : List (String × Ty)) : Ty → Ty
  | .tvar n => (σ.lookup n).getD (.tvar n)
  | .array e n => .array (subst σ e) n
  | .slice e => .slice (subst σ e)
  | .buf e => .buf (subst σ e)
  | .adt n as => .adt n (as.map (subst σ))
  | .tuple ts => .tuple (ts.map (subst σ))
  | t => t

/-- Number of type constructors in the type (polymorphic recursion grows it, §3.2). -/
partial def size : Ty → Nat
  | .array e _ | .slice e | .buf e => 1 + size e
  | .adt _ as => 1 + (as.map size).foldl (· + ·) 0
  | .tuple ts => 1 + (ts.map size).foldl (· + ·) 0
  | _ => 1

/-- Parse a built-in scalar type name (`Bool`, `U8`…`U128`, `Unit`). Record names and
`Array<…>` are resolved by Elab. -/
def builtin? : String → Option Ty
  | "Bool" => some .bool
  | "U8" => some u8 | "U16" => some u16 | "U32" => some u32 | "U64" => some u64
  | "U128" => some u128
  | "I8" => some (.sint .w8) | "I16" => some (.sint .w16) | "I32" => some (.sint .w32)
  | "I64" => some (.sint .w64) | "I128" => some (.sint .w128)
  | "F32" => some (.float .w32 false) | "F64" => some (.float .w64 false)
  | "FastF32" => some (.float .w32 true)
  | "Unit" => some .unit
  | _ => none

end Ty

/-- Secrecy labels of a declared type (v1 §9.5). `Secret<T>` is erased from `Ty`; the labels
of a declaration are kept beside its `Ty` in this mirror of the type's shape. The default,
`leaf false`, is "public everywhere". -/
inductive Labels where
  /-- A scalar or `Vec`: secret or public. Also stands for any wholly public type. -/
  | leaf (secret : Bool)
  /-- `Array<T, N>` / `Slice<T>`: the labels of the element type. -/
  | elems (elem : Labels)
  /-- A tuple: one entry per component. -/
  | tuple (elems : List Labels)
  deriving Repr, BEq, Inhabited

def Labels.pub : Labels := .leaf false

/-- One field of a record definition. -/
structure FieldDef where
  name : String
  ty   : Ty
  /-- Declared secrecy labels (`Secret<..>` in the field type). -/
  labels : Labels := .pub
  /-- A field of an enum whose type mentions an enum being declared (SPEC-v3 §1.7 D4): it is
  stored as a heap cell (a reference-counted block holding the value at offset 32), so the
  field itself is one 8-byte pointer. Never set on a record field. -/
  boxed : Bool := false
  /-- `private val` (SPEC-v3 §8.1, "Private fields"): Elab lets only code in the lines
  `privLines` (the declaring file) name the field or build the record; `none` with `priv`:
  a source of one file. -/
  priv : Bool := false
  privLines : Option (Nat × Nat) := none
  deriving Repr, BEq, Inhabited

/-- One variant of an enum (SPEC-v3 §1.2): its fields in declaration order, and the
discriminant stored in the tag. -/
structure VariantDef where
  name   : String
  fields : List FieldDef := []
  discr  : Nat
  deriving Repr, BEq, Inhabited

/-- A resolved `data` declaration. Field order is declaration order (also the memory order
and the positional-construction order). An `enum` (SPEC-v3 §1) is a `DataDef` with
`isEnum = true`, no fields and its `variants` (the enum and record namespaces are one). -/
structure DataDef where
  name   : String
  fields : List FieldDef
  isEnum : Bool := false
  variants : List VariantDef := []
  /-- The declared repr type (`enum E: U8 { .. }`), if any. -/
  repr : Option Width := none
  /-- `data Pair<A, B>` / `enum E<T>` (SPEC-v3 §3.2): the type parameters of a generic type;
  its field types mention them as `Ty.tvar`. Before Mono a use of it is `Ty.adt name args`;
  Mono replaces each use with concrete arguments by an instance (`instOf`). -/
  tparams : List String := []
  /-- An instance of a generic type made by Mono, named `Pair<U32, U64>`: the generic and
  its type arguments. -/
  instOf : Option (String × List Ty) := none
  /-- `@align(N)`: explicit minimum alignment in bytes (`0` = natural). -/
  align : Nat := 0
  deriving Repr, BEq, Inhabited

namespace VariantDef

def field? (v : VariantDef) (f : String) : Option (Nat × Ty) :=
  (v.fields.zipIdx.find? (·.1.name == f)).map fun (fd, i) => (i, fd.ty)

end VariantDef

namespace DataDef

/-- The tag width (SPEC-v3 §1.3): the repr width if declared, else `U8` for at most 256
variants, else `U16`. -/
def tagWidth (d : DataDef) : Width :=
  match d.repr with
  | some w => w
  | none => if d.variants.length ≤ 256 then .w8 else .w16

def variant? (d : DataDef) (v : String) : Option (Nat × VariantDef) :=
  (d.variants.zipIdx.find? (·.1.name == v)).map fun (vd, i) => (i, vd)

end DataDef

namespace DataDef

/-- Index and type of a field by name. -/
def field? (d : DataDef) (f : String) : Option (Nat × Ty) :=
  go d.fields 0
where
  go : List FieldDef → Nat → Option (Nat × Ty)
    | [], _ => none
    | x :: xs, i => if x.name == f then some (i, x.ty) else go xs (i + 1)

end DataDef

/-- All record definitions of a program, looked up by name. Elab guarantees that records are
not (directly or indirectly) recursive, so layout computations terminate. -/
abbrev RecordEnv := List DataDef

/-- What the compiled `RecordEnv.find?` and `RecordEnv.memo` keep about one record
environment. `env` is kept so that the list cannot be freed while it is cached: the same
address is then the same (immutable) list. -/
structure RecordEnv.Cached where
  env  : List DataDef
  /-- Lookups of names so far (`find?`). -/
  uses : Nat := 0
  /-- The first definition of each name: built after `RecordEnv.ixAfter` lookups, so that a
  list looked in a few times costs no more than a search. -/
  ix   : Option (Std.HashMap String DataDef) := none
  /-- Results of the layout and heap queries of types in `env` (`RecordEnv.memo`), by query
  kind and type; each value is a closure returning it (the kind determines its type). -/
  memo : Std.HashMap (UInt8 × Ty) NonScalar := {}

/-- The environments a thread slot keeps (most recently used first). -/
def RecordEnv.slotSize : Nat := 4

/-- Lookups of one environment before its index is built. -/
def RecordEnv.ixAfter : Nat := 32

/-- One cache per thread slot (by thread id): the passes that run in parallel tasks look up
records constantly, and one shared reference would be contended. A slot is taken out of its
reference (`swap`) to be changed, so its maps are updated in place. -/
initialize RecordEnv.slots : Array (IO.Ref (Array RecordEnv.Cached)) ←
  (List.range 64).toArray.mapM fun _ => IO.mkRef #[]

/-- The first definition of each name. -/
def RecordEnv.firstIx (env : List DataDef) : Std.HashMap String DataDef :=
  env.foldl (fun h d => if h.contains d.name then h else h.insert d.name d) {}

/-- Fewer than `k` elements? -/
def RecordEnv.shorter : List DataDef → Nat → Bool
  | [], _ => true
  | _ :: _, 0 => false
  | _ :: xs, k + 1 => RecordEnv.shorter xs k

/-- Do the definitions of `env` hold fewer than `k` names in all (types, fields and variants)?
A layout query walks every field of the records it meets, so it is the size of the
definitions, not their number, that makes one worth keeping. -/
def RecordEnv.light : List DataDef → Nat → Bool
  | [], _ => true
  | _ :: _, 0 => false
  | d :: ds, k + 1 =>
    RecordEnv.few d.fields k && RecordEnv.few d.variants k &&
      RecordEnv.light ds (k - d.fields.length - d.variants.length)
where
  /-- At most `k` elements? -/
  RecordEnv.few {α : Type} : List α → Nat → Bool
    | [], _ => true
    | _ :: _, 0 => false
    | _ :: xs, k + 1 => RecordEnv.few xs k

/-- The calling thread's slot. -/
def RecordEnv.slot : BaseIO (Option (IO.Ref (Array RecordEnv.Cached))) := do
  return RecordEnv.slots[((← IO.getTID) % 64).toNat]?

/-- Put `c` first in `arr` (dropping the least recently used beyond `slotSize`). -/
def RecordEnv.touch (arr : Array RecordEnv.Cached) (i? : Option Nat) (c : RecordEnv.Cached) :
    Array RecordEnv.Cached :=
  match i? with
  -- already first (nearly every query: a pass asks about one list many times): in place
  | some 0 => arr.setIfInBounds 0 c
  | some i => (#[c] ++ arr.eraseIdxIfInBounds i).extract 0 RecordEnv.slotSize
  | none => (#[c] ++ arr).extract 0 RecordEnv.slotSize

/-- `RecordEnv.find?` as compiled: equal to `List.find?` (the index keeps the first
definition of each name). A program's passes look in the same list thousands of times; a
linear search over every record made layout and heap queries of large programs quadratic. -/
unsafe def RecordEnv.findImpl (env : RecordEnv) (name : String) : Option DataDef :=
  if RecordEnv.shorter env 16 then List.find? (·.name == name) env else
  unsafeBaseIO do
    let some ref ← RecordEnv.slot | return List.find? (·.name == name) env
    let arr ← ref.swap #[]
    let i? := arr.findIdx? fun c => ptrAddrUnsafe c.env == ptrAddrUnsafe env
    let c : RecordEnv.Cached := match i? with
      | some i => arr[i]?.getD { env }
      | none => { env }
    let uses := c.uses + 1
    let ix := match c.ix with
      | some ix => some ix
      | none => if uses ≥ RecordEnv.ixAfter then some (RecordEnv.firstIx env) else none
    let r := match ix with
      | some ix => ix.get? name
      | none => List.find? (·.name == name) env
    ref.set (RecordEnv.touch arr i? { c with uses, ix })
    return r

@[implemented_by RecordEnv.findImpl]
def RecordEnv.find? (env : RecordEnv) (name : String) : Option DataDef :=
  List.find? (·.name == name) env

/-- `RecordEnv.memo` as compiled: the value of `compute` for `(env, kind, t)` is kept in the
calling thread's slot while that slot holds `env`. `compute` must be a function of
`(env, kind, t)` only, and each `kind` is used with one result type (the queries of this
file: 0 `Ty.sizeOf`, 1 `Ty.alignOf`, 2 `handleOffsets`, 3 `isHeapEnum`, 4 `holdsHeap`,
5 `dropItems`, 6 `resetOffsets`, 7 `Ty.noLayout?`). -/
unsafe def RecordEnv.memoImpl {α : Type} (env : RecordEnv) (kind : UInt8) (t : Ty)
    (compute : Unit → α) : α :=
  if RecordEnv.light env 32 then compute () else
  unsafeBaseIO do
    let some ref ← RecordEnv.slot | return compute ()
    for c in ← ref.get do
      if ptrAddrUnsafe c.env == ptrAddrUnsafe env then
        if let some v := c.memo.get? (kind, t) then
          return (unsafeCast v : Unit → α) ()
    -- (the slot is not held while computing: `compute` looks things up itself)
    let v := compute ()
    let boxed : NonScalar := unsafeCast (fun (_ : Unit) => v)
    let arr ← ref.swap #[]
    let i? := arr.findIdx? fun c => ptrAddrUnsafe c.env == ptrAddrUnsafe env
    let c : RecordEnv.Cached := match i? with
      | some i => arr[i]?.getD { env }
      | none => { env }
    -- `c` is taken out of `arr` first, so that its map is not shared
    let rest := match i? with
      | some i => arr.eraseIdxIfInBounds i
      | none => arr
    let ⟨cenv, uses, ix, memo⟩ := c
    ref.set ((#[⟨cenv, uses, ix, memo.insert (kind, t) boxed⟩] ++ rest).extract 0 RecordEnv.slotSize)
    return v

/-- `compute ()`: the layout and heap queries of a type go through it, so that the compiled
code answers each one once per environment (`memoImpl`). -/
@[implemented_by RecordEnv.memoImpl]
def RecordEnv.memo {α : Type} (_env : RecordEnv) (_kind : UInt8) (_t : Ty) (compute : Unit → α) : α :=
  compute ()

/-- A generic type's definition at the type arguments `args` (SPEC-v3 §3.2): its field types
with the type parameters substituted. -/
def DataDef.instantiate (d : DataDef) (args : List Ty) : DataDef :=
  let σ := d.tparams.zip args
  let sf := fun (f : FieldDef) => { f with ty := f.ty.subst σ }
  { d with fields := d.fields.map sf,
           variants := d.variants.map fun v => { v with fields := v.fields.map sf } }

/-- A generic record used at `args` (`Ty.adt "Pair" [U32, U64]` before Mono, SPEC-v3 §3.2):
its definition with the arguments substituted. -/
def RecordEnv.genericRecord? (env : RecordEnv) : Ty → Option DataDef
  | .adt n args@(_ :: _) => match env.find? n with
    | some d => if !d.isEnum && d.tparams.length == args.length then some (d.instantiate args)
      else none
    | none => none
  | _ => none

/-- The definition of a sum type: a user enum, or `Option<T>` (`None`, `Some(val value: T)`)
and `Result<T, E>` (`Ok(val value: T)`, `Err(val error: E)`) instantiated at their
arguments (SPEC-v3 §0.7: the built-in generic enums). -/
def RecordEnv.enumDef? (env : RecordEnv) : Ty → Option DataDef
  | .adt "Option" [t] =>
    let none_ : VariantDef := { name := "None", discr := 0 }
    let some_ : VariantDef := { name := "Some", fields := [{ name := "value", ty := t }], discr := 1 }
    some { name := "Option", fields := [], isEnum := true, variants := [none_, some_] }
  | .adt "Result" [t, e] =>
    let ok : VariantDef := { name := "Ok", fields := [{ name := "value", ty := t }], discr := 0 }
    let err : VariantDef := { name := "Err", fields := [{ name := "error", ty := e }], discr := 1 }
    some { name := "Result", fields := [], isEnum := true, variants := [ok, err] }
  | .adt n [] => match env.find? n with
    | some d => if d.isEnum then some d else none
    | none => none
  -- a generic enum at its type arguments (SPEC-v3 §3.2), before Mono
  | .adt n args => match env.find? n with
    | some d => if d.isEnum && d.tparams.length == args.length then some (d.instantiate args)
      else none
    | none => none
  | _ => none

/-! ## Memory layout

Scalars: `Bool` = 1 byte (0 or 1), `U8..U128` = `bits/8` bytes, little-endian, naturally
aligned (U128 aligned to 16). `Unit` = 0 bytes, alignment 1.
Arrays: `len` consecutive elements, stride = `sizeOf elem` (always a multiple of its alignment).
Records: fields in declaration order, each at the next offset aligned to its alignment; the
total size is rounded up to the record's alignment (= max field alignment, at least 1).
This matches C struct layout for the corresponding `uintN_t` / `unsigned __int128` fields. -/

/-- Round `n` up to a multiple of `a` (`a > 0`). -/
def alignUp (n a : Nat) : Nat := if a == 0 then n else (n + a - 1) / a * a

mutual
/-- Byte size of a value of type `t` in memory. Unknown record names have size 0
(Elab never produces them). -/
partial def Ty.sizeOf (env : RecordEnv) : Ty → Nat
  | .bool => 1
  | .uint w | .sint w | .float w _ => w.bytes
  | .unit => 0
  | .array e n => n * Ty.sizeOf env e
  | .vec l n => n * l.bytes
  | .slice _ | .tuple _ | .tvar _ => 0
  -- a heap handle is an address in an 8-byte slot on every target (SPEC-v3 §2.4)
  | .buf _ | .str | .rawPtr => 8
  | t@(.record r) => RecordEnv.memo env 0 t fun _ =>
    match env.find? r with
    | none => 0
    | some d =>
      let (end_, al) := d.fields.foldl (fun (off, al) f =>
        let fa := Ty.alignOf env f.ty
        (alignUp off fa + Ty.sizeOf env f.ty, max al fa)) (0, max d.align 1)
      alignUp end_ al
  | t@(.adt ..) => RecordEnv.memo env 0 t fun _ =>
    match env.enumDef? t with
    | none => 0
    | some d =>
      -- SPEC-v3 §1.3: tag at 0, payload at `alignUp(t, a)`, each variant laid out like a
      -- record from there; size `alignUp(p + max payload, max(t, a))`
      let tw := d.tagWidth.bytes
      let fa (f : FieldDef) : Nat := if f.boxed then 8 else Ty.alignOf env f.ty
      let fs (f : FieldDef) : Nat := if f.boxed then 8 else Ty.sizeOf env f.ty
      let a := d.variants.foldl (fun al v => v.fields.foldl (fun al f =>
        max al (fa f)) al) 1
      let p := alignUp tw a
      let payload := d.variants.foldl (fun m v =>
        let end_ := v.fields.foldl (fun off f =>
          alignUp off (fa f) + fs f) 0
        max m end_) 0
      alignUp (p + payload) (max tw a)

/-- Alignment (bytes) of type `t`. -/
partial def Ty.alignOf (env : RecordEnv) : Ty → Nat
  | .bool => 1
  | .uint w | .sint w | .float w _ => w.bytes
  | .unit => 1
  | .array e _ => Ty.alignOf env e
  | .vec l _ => l.bytes
  | .slice _ | .tuple _ | .tvar _ => 1
  | .buf _ | .str | .rawPtr => 8
  | t@(.record r) => RecordEnv.memo env 1 t fun _ =>
    match env.find? r with
    | none => 1
    | some d => d.fields.foldl (fun al f => max al (Ty.alignOf env f.ty)) (max d.align 1)
  | t@(.adt ..) => RecordEnv.memo env 1 t fun _ =>
    match env.enumDef? t with
    | none => 1
    | some d => d.variants.foldl (fun al v => v.fields.foldl (fun al f =>
        max al (if f.boxed then 8 else Ty.alignOf env f.ty)) al) d.tagWidth.bytes
end

/-- The variant whose tag is all zero bytes: the one with discriminant 0, wherever declared. -/
def DataDef.zeroVariant? (d : DataDef) : Option VariantDef :=
  d.variants.find? (·.discr == 0)

/-- The first enum in a value of type `t` made of zero bytes whose tag 0 is no variant. Only
the fields of the variant with discriminant 0 are part of such a value (`None` holds no `T`).
`none`: there is none, or it depends on a type parameter (checked again after Mono). -/
partial def Ty.noZeroEnum? (env : RecordEnv) (t : Ty) (seen : List Ty := []) : Option Ty :=
  if seen.contains t then none else
  let fields (fs : List FieldDef) := fs.findSome? fun f => Ty.noZeroEnum? env f.ty (t :: seen)
  match t with
  | .array e n => if n == 0 then none else Ty.noZeroEnum? env e seen
  | .tuple ts => ts.findSome? (Ty.noZeroEnum? env · seen)
  | .record r => (env.find? r).bind (fields ·.fields)
  | .adt .. =>
    match env.genericRecord? t with
    | some d => fields d.fields
    | none => match env.enumDef? t with
      | some d => match d.zeroVariant? with
        | some v => fields v.fields
        | none => some t
      | none => none
  -- an empty `Buf`, slice or string has no element
  | .buf _ | .slice _ | .str | .bool | .uint _ | .sint _ | .float .. | .unit | .vec ..
  | .tvar _ | .rawPtr => none

/-- The first type inside `t` that has no layout (`Ty.sizeOf` answers 0 for it), so that a
value of type `t` would overlap its neighbours in memory: an unknown record or sum type, a
type parameter, a borrow or a bare tuple. `none`: every part has its place. Boxed fields and
`Buf`s are pointers, so a recursive type ends there. -/
partial def Ty.noLayout? (env : RecordEnv) : Ty → Option Ty
  | .bool | .uint _ | .sint _ | .float .. | .unit | .vec .. | .buf _ | .str | .rawPtr => none
  | .array e _ => Ty.noLayout? env e
  | t@(.slice _) | t@(.tuple _) | t@(.tvar _) => some t
  | t@(.record r) => RecordEnv.memo env 7 t fun _ =>
    match env.find? r with
    | none => some t
    | some d => d.fields.findSome? fun f => if f.boxed then none else Ty.noLayout? env f.ty
  | t@(.adt ..) => RecordEnv.memo env 7 t fun _ =>
    match env.enumDef? t with
    | none => some t
    | some d => d.variants.findSome? fun v => v.fields.findSome? fun f =>
        if f.boxed then none else Ty.noLayout? env f.ty

/-- Alignment of a field in memory: a boxed field (SPEC-v3 §1.7 D4) is a pointer. -/
def FieldDef.alignIn (env : RecordEnv) (f : FieldDef) : Nat :=
  if f.boxed then 8 else Ty.alignOf env f.ty

/-- Size of a field in memory: a boxed field is an 8-byte pointer to its cell. -/
def FieldDef.sizeIn (env : RecordEnv) (f : FieldDef) : Nat :=
  if f.boxed then 8 else Ty.sizeOf env f.ty

/-- Byte offset of the payload of an enum (SPEC-v3 §1.3). -/
def payloadOffset (env : RecordEnv) (d : DataDef) : Nat :=
  let a := d.variants.foldl (fun al v => v.fields.foldl (fun al f =>
    max al (f.alignIn env)) al) 1
  alignUp d.tagWidth.bytes a

/-- Byte offsets (from the start of the enum) of every field of variant `v`. -/
def variantFieldOffsets (env : RecordEnv) (d : DataDef) (v : VariantDef) : List Nat :=
  let p := payloadOffset env d
  let (_, offs) := v.fields.foldl (fun (off, acc) f =>
    let o := alignUp off (f.alignIn env)
    (o + f.sizeIn env, acc ++ [o])) (0, [])
  offs.map (p + ·)

/-- Byte offsets of every field of record `d`, in declaration order. -/
def fieldOffsets (env : RecordEnv) (d : DataDef) : List Nat :=
  let (_, offs) := d.fields.foldl (fun (off, acc) f =>
    let o := alignUp off (Ty.alignOf env f.ty)
    (o + Ty.sizeOf env f.ty, o :: acc)) (0, [])
  offs.reverse

/-- Byte offset of field number `idx` of record `d` (0 if out of range). -/
def fieldOffset (env : RecordEnv) (d : DataDef) (idx : Nat) : Nat :=
  (fieldOffsets env d).getD idx 0

/-- The byte offsets of the heap handles inside a value of type `t` (SPEC-v3 §2.3): `[0]` for
a handle (`Buf`, `Bytes`, `String`, `Map`, `Set`), the handles of every field (nested
records included) for a record, nothing for any other type. A record with a handle is a
*heap record*: it moves, and dropping it drops each handle. The handles inside a heap enum
(below) depend on its variant, so they are not listed here (`dropItems`). -/
partial def RecordEnv.handleOffsets (env : RecordEnv) (t : Ty) : List Nat :=
  RecordEnv.memo env 2 t fun _ =>
  if t.isHeap then [0]
  else match t with
    | .record n => match env.find? n with
      | some d =>
        if d.isEnum then []
        else (d.fields.zip (fieldOffsets env d)).flatMap fun (f, o) =>
          (env.handleOffsets f.ty).map (o + ·)
      | none => []
    | .array e n =>
      -- a fixed array of heap values (SPEC-v3 §2.3): each element's handles, in index order
      let hs := env.handleOffsets e
      if hs.isEmpty then [] else
      let sz := Ty.sizeOf env e
      (List.range n).flatMap fun i => hs.map (i * sz + ·)
    | _ => []

/-- A *heap enum* (SPEC-v3 §1.7 D4, §2.3): a sum type with a boxed field (a recursive
enum) or a field of a heap type (a handle, a heap record, another heap enum) in some
variant. It lives in memory like any enum; which handles it holds depends on its tag, so
dropping or sharing it is a generated function (`Flow/Lower.lean`). -/
partial def RecordEnv.isHeapEnum (env : RecordEnv) (t : Ty) : Bool :=
  RecordEnv.memo env 3 t fun _ =>
  match t with
  | .adt "std$Map" _ | .adt "std$Set" _ => false
  | .adt .. => match env.enumDef? t with
    | some d => d.variants.any fun v => v.fields.any fun f => f.boxed || fieldHeap f.ty
    | none => false
  | _ => false
where
  fieldHeap (u : Ty) : Bool :=
    u.isHeap || !(env.handleOffsets u).isEmpty || env.isHeapEnum u ||
      (match u with
       | .record n => match env.find? n with
         | some d => !d.isEnum && d.fields.any fun f => fieldHeap f.ty
         | none => false
       | .array e _ => fieldHeap e
       | _ => false)

/-- What dropping a value of type `t` releases, by offset (SPEC-v3 §2.3): a handle, or a
heap enum (dropped by its generated function). Records are flattened into their fields. -/
inductive DropItem where
  | handle (off : Nat)
  | enm (off : Nat) (ty : Ty)
  /-- A boxed field (SPEC-v3 §1.7 D4): a pointer to a cell holding a value of `content`. -/
  | cell (off : Nat) (content : Ty)
  deriving Repr, BEq, Inhabited

def DropItem.shift (k : Nat) : DropItem → DropItem
  | .handle o => .handle (o + k)
  | .enm o t => .enm (o + k) t
  | .cell o t => .cell (o + k) t

/-- A heap value of any kind with a drop of its own (SPEC-v3 §2.3): a handle, a record or
an enum holding one. Used to decide whether the elements of a `Buf` are heap values. -/
partial def RecordEnv.holdsHeap (env : RecordEnv) (t : Ty) : Bool :=
  RecordEnv.memo env 4 t fun _ =>
  t.isHeap || env.isHeapEnum t || !(env.handleOffsets t).isEmpty ||
    (match t with
     | .record n => match env.find? n with
       | some d => !d.isEnum && d.fields.any fun f => env.holdsHeap f.ty
       | none => false
     | .array e n => n > 0 && env.holdsHeap e
     | _ => false)

/-- A `Buf<E>` whose elements are heap values (SPEC-v3 §2.13): dropping its last reference
drops every element, and a copy made for uniqueness shares them, so its drop is a generated
function (`Flow/HeapEnum.lean`), like a heap enum's. -/
def RecordEnv.isHeapBuf (env : RecordEnv) (t : Ty) : Bool :=
  match t with
  | .buf e => env.holdsHeap e
  | _ => false

/-- The drop items of a value of type `t` (empty for a value with no heap part). A `Buf` of
heap elements is dropped by its generated function (an `enm` item). -/
partial def RecordEnv.dropItems (env : RecordEnv) (t : Ty) : List DropItem :=
  RecordEnv.memo env 5 t fun _ =>
  if env.isHeapBuf t then [.enm 0 t]
  else if t.isHeap then [.handle 0]
  else if env.isHeapEnum t then [.enm 0 t]
  else match t with
    | .record n => match env.find? n with
      | some d =>
        if d.isEnum then []
        else (d.fields.zip (fieldOffsets env d)).flatMap fun (f, o) =>
          (env.dropItems f.ty).map (·.shift o)
      | none => []
    | .array e n =>
      -- a fixed array of heap values (SPEC-v3 §2.3): each element's items, in index order
      let its := env.dropItems e
      if its.isEmpty then [] else
      let sz := Ty.sizeOf env e
      (List.range n).flatMap fun i => its.map (·.shift (i * sz))
    | _ => []

/-- The drop items of the fields of variant `vd` of the enum `d` (offsets from the start of
the enum value); a boxed field is a handle to its cell. -/
def RecordEnv.variantDropItems (env : RecordEnv) (d : DataDef) (vd : VariantDef) :
    List (FieldDef × Nat × List DropItem) :=
  (vd.fields.zip (variantFieldOffsets env d vd)).filterMap fun (f, o) =>
    let items := if f.boxed then [DropItem.cell o f.ty] else (env.dropItems f.ty).map (·.shift o)
    if items.isEmpty then none else some (f, o, items)

/-- Every offset at which a value of type `t` may hold a handle, whatever its variants: a
moved-out heap enum gets the shared empty block at all of them, so that its drop, whatever
variant its tag says, releases nothing (SPEC-v3 §2.3). -/
partial def RecordEnv.resetOffsets (env : RecordEnv) (t : Ty) : List Nat :=
  RecordEnv.memo env 6 t fun _ =>
  if t.isHeap then [0]
  else match t with
    | .record n => match env.find? n with
      | some d =>
        if d.isEnum then []
        else (d.fields.zip (fieldOffsets env d)).flatMap fun (f, o) =>
          (env.resetOffsets f.ty).map (o + ·)
      | none => []
    | .array e n =>
      let os := env.resetOffsets e
      if os.isEmpty then [] else
      let sz := Ty.sizeOf env e
      (List.range n).flatMap fun i => os.map (i * sz + ·)
    | .adt .. =>
      if !env.isHeapEnum t then [] else
      match env.enumDef? t with
      | some d => (d.variants.flatMap fun v =>
          (v.fields.zip (variantFieldOffsets env d v)).flatMap fun (f, o) =>
            if f.boxed then [o] else (env.resetOffsets f.ty).map (o + ·)).eraseDups
      | none => []
    | _ => []

/-- A record holding a heap value, directly or in a nested record or enum (SPEC-v3 §2.3), or a
fixed array of heap values (`Array<Bytes, N>`, `Array<HeapRec, N>`): both live in memory,
move, and drop their items. -/
def RecordEnv.isHeapRecord (env : RecordEnv) (t : Ty) : Bool :=
  match t with
  | .record _ | .array _ _ => !(env.dropItems t).isEmpty
  | _ => false

/-- A heap aggregate: a heap record or a heap enum. It lives in memory, moves, and its drop
items are released when it is dropped. -/
def RecordEnv.isHeapAgg (env : RecordEnv) (t : Ty) : Bool :=
  env.isHeapRecord t || env.isHeapEnum t

/-- A heap value of any kind: a handle, a heap record or a heap enum. -/
def RecordEnv.isHeapTy (env : RecordEnv) (t : Ty) : Bool := t.isHeap || env.isHeapAgg t

/-! ## Values -/

/-- Fully evaluated values: folded constants, interpreter arguments and results.
Invariant (checked by `Value.hasType`): `uint w n` has `n < 2^w.bits`. -/
inductive Value where
  | bool (b : Bool)
  | uint (w : Width) (n : Nat)
  /-- A signed value, as its two's-complement bits `n < 2^bits` (SPEC-v2 §2). -/
  | sint (w : Width) (n : Nat)
  /-- An `F32`/`F64` as its bit pattern `bits < 2^w` (SPEC-v3 §5.7). -/
  | float (w : Width) (bits : Nat)
  | unit
  /-- Array value; `elemTy` is kept so empty arrays are still typed. -/
  | array (elemTy : Ty) (elems : List Value)
  /-- Record value; fields in declaration order. -/
  | record (name : String) (fields : List Value)
  /-- A slice argument or `&mut` slice output of the host interface (`clever run`):
  rendered and written like an array. -/
  | slice (elemTy : Ty) (elems : List Value)
  /-- A tuple result (v1 §4). -/
  | tuple (elems : List Value)
  /-- A value of a sum type `ty` (SPEC-v3 §1): variant `variant`, its fields in order. -/
  | variant (ty : Ty) (variant : String) (fields : List Value)
  /-- The contents of a `Buf<elemTy>` (`Bytes` when `elemTy = U8`), SPEC-v3 §2.2: a heap
  argument or result of the host interface. -/
  | buf (elemTy : Ty) (elems : List Value)
  /-- A `String` argument or result of the host interface (SPEC-v3 §2.2): its UTF-8 bytes. -/
  | str (bytes : List Nat)
  deriving Repr, BEq, Inhabited

namespace Value

/-- The type of a value. -/
def ty : Value → Ty
  | .bool _ => .bool
  | .uint w _ => .uint w
  | .sint w _ => .sint w
  | .float w _ => .float w false
  | .unit => .unit
  | .array e xs => .array e xs.length
  | .record n _ => .record n
  | .slice e _ => .slice e
  | .tuple xs => .tuple (xs.map ty)
  | .variant t _ _ => t
  | .buf e _ => .buf e
  | .str _ => .str

/-- Does the value fit the type (widths in range, array lengths, record field types)? -/
partial def hasType (env : RecordEnv) : Value → Ty → Bool
  | .bool _, .bool => true
  | .uint w n, .uint w' => w == w' && w.fits n
  | .sint w n, .sint w' => w == w' && w.fits n
  | .float w n, .float w' _ => w == w' && w.fits n
  | .unit, .unit => true
  | .array e xs, .array e' n => e == e' && xs.length == n && xs.all (hasType env · e)
  | .record r fs, .record r' =>
    r == r' && match env.find? r with
      | none => false
      | some d => fs.length == d.fields.length &&
          (fs.zip d.fields).all (fun (v, f) => hasType env v f.ty)
  | .slice e xs, .slice e' => e == e' && xs.all (hasType env · e)
  | .tuple xs, .tuple ts => xs.length == ts.length && (xs.zip ts).all fun (v, t) => hasType env v t
  | .variant t vn fs, t' =>
    t == t' && match env.enumDef? t with
      | none => false
      | some d => match d.variant? vn with
        | none => false
        | some (_, vd) => fs.length == vd.fields.length &&
            (fs.zip vd.fields).all (fun (v, f) => hasType env v f.ty)
  | .buf e xs, .buf e' => e == e' && xs.all (hasType env · e)
  | .str bs, .str => bs.all (· < 256)
  | _, _ => false

/-- The zero value of a type (`false`, `0`, `()`, arrays/records of zeros, the variant with
discriminant 0). -/
partial def zero (env : RecordEnv) : Ty → Value
  | .bool => .bool false
  | .uint w => .uint w 0
  | .sint w => .sint w 0
  | .float w _ => .float w 0
  | .unit => .unit
  | .array e n => .array e (List.replicate n (zero env e))
  | .record r =>
    match env.find? r with
    | none => .record r []
    | some d => .record r (d.fields.map (zero env ·.ty))
  | .vec .. => .unit
  | .slice e => .slice e []
  | .tuple ts => .tuple (ts.map (zero env))
  | t@(.adt ..) =>
    match env.enumDef? t with
    | some d => match d.zeroVariant? <|> d.variants.head? with
      | some v => .variant t v.name (v.fields.map (zero env ·.ty))
      | none => .variant t "" []
    | none => .variant t "" []
  | .buf e => .buf e []
  | .tvar _ => .unit
  | .str => .str []
  | .rawPtr => .uint .w64 0

/-- The source name of a declaration: another package's `pkg::Name` (SPEC-v3 §8.1) renders
as `Name`. -/
def srcName (n : String) : String :=
  -- an instance of a generic type, `Pair<U32, U64>`, renders as its generic (SPEC-v3 §3.2)
  let n := (n.splitOn "<").headD n
  (n.splitOn "::").getLastD n

/-- Surface-like rendering: `true`, `42`, `()`, `[1, 2]`, `R(1, 2)`. Used by `clever run`
output and test expectations, so keep it stable. -/
partial def render : Value → String
  | .bool b => if b then "true" else "false"
  | .uint _ n => s!"{n}"
  | .sint w n => s!"{w.sval n}"
  -- SPEC-v3 §0.8 F7: the bit pattern after NaN canonicalisation, `f32:0x3fc00000`
  | .float w n => Clever.SoftFloat.render (if w == .w32 then Clever.SoftFloat.f32 else Clever.SoftFloat.f64) n
  | .unit => "()"
  | .array _ xs => "[" ++ ", ".intercalate (xs.map render) ++ "]"
  | .record n fs =>
    -- a tuple holding aggregates is the record `Tuple$n` (SPEC-v3 §16.8) and renders as one
    if (srcName n).startsWith "Tuple$" then "(" ++ ", ".intercalate (fs.map render) ++ ")"
    else srcName n ++ "(" ++ ", ".intercalate (fs.map render) ++ ")"
  | .slice _ xs => "[" ++ ", ".intercalate (xs.map render) ++ "]"
  | .tuple xs => "(" ++ ", ".intercalate (xs.map render) ++ ")"
  -- a map or set as the law tools generate it (`Tools.mapEntries`): its entries
  | .variant _ "map$entries" [.buf _ ks, .buf _ vs] =>
    "Map{" ++ ", ".intercalate ((ks.zip vs).map fun (k, v) => render k ++ ": " ++ render v) ++ "}"
  | .variant _ "map$entries" [.buf _ ks] => "Set{" ++ ", ".intercalate (ks.map render) ++ "}"
  | .variant t v fs =>
    -- SPEC-v3 §0.8 F7: `E.V`, `E.V(a, b)`; `Some(x)`, `None`, `Ok(x)`, `Err(e)` unprefixed
    let pre := match t with
      | .adt "Option" _ | .adt "Result" _ => v
      | .adt n _ => srcName n ++ "." ++ v
      | _ => v
    if fs.isEmpty then pre else pre ++ "(" ++ ", ".intercalate (fs.map render) ++ ")"
  -- SPEC-v3 §0.8 F7: `Bytes` as `x"0a0b"`, any other `Buf` as `Buf[a, b]`
  | .buf (.uint .w8) xs => "x\"" ++ String.join (xs.map fun
      | .uint _ n => hex2 n
      | _ => "??") ++ "\""
  | .buf _ xs => "Buf[" ++ ", ".intercalate (xs.map render) ++ "]"
  -- SPEC-v3 §0.8 F7: `String` as a JSON string (Python's `json.dumps(s, ensure_ascii=False)`)
  | .str bs => jsonString bs
where
  jsonString (bs : List Nat) : String :=
    let s := (String.fromUTF8? (ByteArray.mk (bs.map (·.toUInt8)).toArray)).getD "\ufffd"
    let esc (c : Char) : String :=
      match c with
      | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
      | '\x08' => "\\b" | '\x0c' => "\\f"
      | c => if c.toNat < 32 then "\\u00" ++ hex2 c.toNat else c.toString
    "\"" ++ String.join (s.toList.map esc) ++ "\""
  hex2 (n : Nat) : String :=
    let d (k : Nat) : Char := "0123456789abcdef".toList.getD k '0'
    String.ofList [d (n / 16 % 16), d (n % 16)]

/-- A host-interface value of the declared type `t` (SPEC-v3 §2.2): the bytes of a `String`
(which the program sees as `Bytes`) become a `str`, wherever `t` has one. -/
partial def asHost : Ty → Value → Value
  | .str, .buf _ xs => .str (xs.map fun | .uint _ n => n | _ => 0)
  | .adt n ts, .variant t v fs =>
    match (RecordEnv.enumDef? [] (.adt n ts)).bind (·.variant? v) with
    | some (_, vd) => .variant t v ((vd.fields.zip fs).map fun (f, x) => asHost f.ty x)
    | none => .variant t v fs
  | .tuple ts, .tuple xs => .tuple ((ts.zip xs).map fun (t, x) => asHost t x)
  | .array e _, .array t xs => .array t (xs.map (asHost e))
  | _, v => v

instance : ToString Value := ⟨render⟩

end Value

end Clever.Core
