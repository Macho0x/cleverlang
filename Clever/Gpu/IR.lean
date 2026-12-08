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
  deriving Repr, BEq, Inhabited

inductive Scalar where
  | f32 | u32 | i32
  deriving Repr, BEq, Inhabited

inductive Ty where
  | unit | bool | num (scalar : Scalar) (lanes : Nat)
  | accel | rayQuery
  | record (name : String) | texture (depth : Bool) | sampler | array (elem : Ty) (count : Nat)
  deriving Repr, BEq, Inhabited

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
  deriving Repr, BEq, Inhabited

inductive Stmt where
  | decl (name : String) (ty : Ty) (mutable : Bool) (init : Expr)
  | assign (dest value : Expr) | eval (e : Expr) | ret (value : Option Expr)
  | branch (cond : Expr) (yes no : List Stmt)
  | range (name : String) (lo hi : Expr) (body : List Stmt)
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
  | _ => 0

def Module.usesRayQuery (m : Module) : Bool :=
  m.funcs.any fun f => f.params.any (·.ty == .accel) || f.intrinsics.contains "rayQueryTrace"

end Clever.Gpu
