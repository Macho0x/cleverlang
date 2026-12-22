import Clever.Syntax.Token

/-! Typed graphics shader IR. Stage I/O and address spaces survive checking until target
emission. Shader values never pass through the host ABI or the scalar Flow legalizer. -/
namespace Clever.Gpu

inductive Stage where
  | vertex | fragment | compute | helper
  deriving Repr, BEq, Inhabited

def Stage.name : Stage → String
  | .vertex => "vertex" | .fragment => "fragment" | .compute => "compute" | .helper => "gpu"

inductive Attr where
  | plain | location (index : Nat) | builtin (name : String) | binding (index : Nat)
  /-- A `U32` the host fixes when it builds the pipeline, so the driver compiles away what the
  value rules out. Unset, every bit is one. -/
  | specialize (index : Nat)
  deriving Repr, BEq, Inhabited

inductive Scalar where
  | f32 | u32 | i32
  deriving Repr, BEq, Inhabited

/-- A trace runs to completion and keeps the closest opaque triangle (Metal `intersector`).
A step query visits candidates under program control (Metal `intersection_query`). -/
inductive QueryKind where
  | trace (motion : Bool) | step
  deriving Repr, BEq, Inhabited

inductive Ty where
  | unit | bool | num (scalar : Scalar) (lanes : Nat)
  /-- An instance acceleration structure. `motion` structures carry per-instance motion keys. -/
  | accel (motion : Bool) | rayQuery (kind : QueryKind)
  /-- A four-column, three-row affine transform: Metal `float4x3`, SPIR-V `mat4x3`. -/
  | mat4x3
  | record (name : String) | texture (depth : Bool) | sampler | array (elem : Ty) (count : Nat)
  /-- A buffer of host-chosen length (`Array<T>`), or a bindless table of texture handles. -/
  | runtimeArray (elem : Ty)
  deriving Repr, BEq, Inhabited

/-- What an unset `@specialize` parameter reads as: every feature bit on. -/
def specializeDefault : Nat := 0xffffffff

def f32 := Ty.num .f32 1
def u32 := Ty.num .u32 1
def i32 := Ty.num .i32 1

inductive Call where
  | construct (ty : Ty) | helper (name : String) | intrinsic (name : String)
  deriving Repr, BEq, Inhabited

inductive Expr where
  | literal (text : String) (ty : Ty) (bits : Nat) | var (name : String)
  | unary (op : String) (arg : Expr) | binary (op : String) (lhs rhs : Expr)
  | call (fn : Call) (args : List Expr) | field (base : Expr) (name : String) (swizzle : Bool)
  | index (base idx : Expr)
  /-- `e`, a read of the unsized binding `array`, or the zero of `ty` when that binding has no
  elements: with a count of 0 no index is in range, so there is nothing to clamp to. -/
  | guarded (array : String) (ty : Ty) (e : Expr)
  deriving Repr, BEq, Inhabited

inductive Stmt where
  | decl (name : String) (ty : Ty) (mutable : Bool) (init : Expr)
  | assign (dest value : Expr) | eval (e : Expr) | ret (value : Option Expr)
  | branch (cond : Expr) (yes no : List Stmt)
  | range (name : String) (lo hi : Expr) (body : List Stmt)
  /-- Evaluate `cond` before every iteration; it may have effects (`rayQueryProceed`). -/
  | loop (cond : Expr) (body : List Stmt)
  deriving Repr, BEq, Inhabited

structure Field where
  name : String
  ty : Ty
  attr : Attr := .plain
  deriving Repr, BEq, Inhabited

structure Record where
  name : String
  fields : List Field
  deriving Repr, BEq, Inhabited

structure Param extends Field where
  writable : Bool := false
  /-- A read-only buffer in the Metal `constant` address space. -/
  constant : Bool := false
  deriving Repr, BEq, Inhabited

structure Func where
  name : String
  stage : Stage
  params : List Param
  result : Ty
  workgroup : List Nat
  sharedVars : List Field
  body : List Stmt
  /-- Builtins and helpers called, used for stage restrictions and dependency order. -/
  intrinsics : List String
  callees : List String
  deriving Repr, BEq, Inhabited

structure Module where
  records : List Record := []
  funcs : List Func := []
  deriving Repr, BEq, Inhabited

/-- Shared host buffer ABI. A three-lane vector occupies its full 16-byte slot. -/
def numericBytes (lanes : Nat) := (if lanes == 3 then 4 else lanes) * 4

structure Layout where
  size : Nat
  alignment : Nat
  offsets : List Nat
  deriving Inhabited

def Record.layout (r : Record) : Layout := Id.run do
  let roundUp (n a : Nat) := (n + a - 1) / a * a
  let mut offset := 0
  let mut align := 1
  let mut offsets := #[]
  for f in r.fields do
    if let .num _ lanes := f.ty then
      let bytes := numericBytes lanes
      offset := roundUp offset bytes
      align := max align bytes
      offsets := offsets.push offset
      offset := offset + bytes
  return ⟨roundUp offset align, align, offsets.toList⟩

def Module.byteSize (m : Module) : Ty → Nat
  | .num _ n => numericBytes n
  | .record n => ((m.records.find? (·.name == n)).map (·.layout.size)).getD 0
  | .array t n => m.byteSize t * n
  | .runtimeArray t => m.byteSize t
  | _ => 0

/-- Ray-query constructors. Each returns a `RayQuery` and is the only way to make one. -/
def queryConstructors : List String :=
  ["rayQueryTrace", "rayQueryTraceMasked", "rayQueryTraceAny", "rayQueryTraceMotion", "rayQueryBegin"]

def Ty.isAccel : Ty → Bool | .accel _ => true | _ => false
def Ty.isQuery : Ty → Bool | .rayQuery _ => true | _ => false

def Module.usesIntrinsic (m : Module) (n : String) : Bool := m.funcs.any (·.intrinsics.contains n)

def Module.usesRayQuery (m : Module) : Bool :=
  m.funcs.any fun f => f.params.any (·.ty.isAccel) || queryConstructors.any f.intrinsics.contains

def Module.usesMotion (m : Module) : Bool :=
  m.funcs.any fun f => f.params.any (·.ty == .accel true) || f.intrinsics.contains "rayQueryTraceMotion"

/-- Unsized buffers and texture tables of an entry point, in parameter order. Their element
counts arrive in the hidden `cs_lengths` buffer (`Module.lengthsBinding`). -/
def Func.unsized (f : Func) : List Param :=
  f.params.filter fun a => (a.attr matches .binding _) && (a.ty matches .runtimeArray _)

/-- The binding of `cs_lengths`: one past every source binding of the module. The stages of a
pipeline share one descriptor set, so a slot that is free in one entry point may be taken in
another. -/
def Module.lengthsBinding (m : Module) : Nat :=
  ((m.funcs.flatMap (·.params)).filterMap fun a =>
    match a.attr with | .binding n => some n | _ => none).foldl max 0 + 1

def Func.lengthIndex (f : Func) (n : String) : Nat := f.unsized.findIdx (·.name == n)

def Module.usesTextureTable (m : Module) : Bool :=
  m.funcs.any fun f => f.params.any (·.ty matches .runtimeArray (.texture _))

/-- The `@specialize` indices the module's entry points use; one constant each, shared by entries. -/
def Module.specializations (m : Module) : List Nat :=
  (m.funcs.flatMap fun f => f.params.filterMap fun a =>
    match a.attr with | .specialize n => some n | _ => none).eraseDups

end Clever.Gpu
