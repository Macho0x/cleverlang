import Clever.Flow.IR
import Clever.Backend.LaneBound

/-! Opaque-pointer LLVM printer. Flow temporaries have one dominating
definition and become SSA values. Mutable slots are hoisted into the entry
block for mem2reg. All byte-addressed loads and stores allow alignment 1. -/
namespace Clever.Backend.LLVM
open Flow

def ty : VTy → String
  | .ptr => "ptr"
  | .bv w => toString w
  | .vec l n => s!"<{n} x {l}>"

def resultTy : List VTy → String
  | [] => "void"
  | [t] => ty t
  | ts => "{ " ++ ", ".intercalate (ts.map ty) ++ " }"

def symbol (name : String) : String :=
  match name with
  | "sysio_boot" => "@clever_entry"
  | "sysio_memcpy" | "sysio_memmove" | "sysio_memset" | "sysio_memcmp" | "sysio_strlen" | "sysio_bzero" =>
    "@" ++ (name.drop 6).toString
  | _ => "@" ++ name

/-- What clang 23 prints for the target; `opt` infers the same when the line is absent. -/
def dataLayout (arm darwin : Bool) : String :=
  let common := "-p270:32:32-p271:32:32-p272:64:64"
  if darwin then "e-m:o" ++ common ++ "-i64:64-i128:128-n32:64-S128-Fn32"
  else if arm then "e-m:e" ++ common ++ "-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
  else "e-m:e" ++ common ++ "-i64:64-i128:128-f80:128-n8:16:32:64-S128"

/-- What Flow's types do not say about a word at the C boundary. -/
inductive Word where
  | unsigned | signed | float
  deriving BEq, Inhabited, Repr

/-- The words of an exported or imported function, in Flow order (a hidden result pointer
and both words of a slice included). Missing entries are unsigned. -/
structure Signature where
  params  : List Word := []
  results : List Word := []
  deriving Inhabited, Repr

structure Pointer where
  alignment : Nat := 1
  metadata : String := ""
  deriving Inhabited

structure Context where
  multiples : Std.HashMap LocalId Nat := {}
  bounds : Std.HashMap LocalId Nat := {}
  pointers : Std.HashMap LocalId Pointer := {}
  dataAlign : Std.HashMap String Nat := {}
  arm : Bool
  darwin : Bool := false
  systemImports : Std.HashMap String Import := {}
  system : Bool
  crypto : Bool := false
  single : Bool := false
  cc : Std.HashMap String String := {}
  coldFns : Std.HashSet String := {}
  names : Std.HashMap String String
  data : Std.HashMap String String
  globals : List String := []
  variadic : Std.HashMap String (Import × Signature) := {}
  locals : Std.HashMap LocalId Local := {}
  labels : List (String × String) := []
  /-- Byte minima and maxima whose comparisons become lane tests (x86-64 only). -/
  laneReds : Std.HashMap LocalId LaneBound.Reduction := {}
  /-- Vector temps whose lanes are 0 or all ones. -/
  laneMasks : Std.HashSet LocalId := {}
  /-- The x86-64 microarchitecture level (`HostOpts.x86Level`). -/
  x86Level : Nat := 1
  tail : List String := []
  exits : Bool := false
  guarded : Bool := false
  secret : Bool := false
  bare : Bool := false
  /-- Library functions that take their stack limit as a last parameter. -/
  limited : Std.HashSet String := {}
  /-- This function's own stack limit, when it has one. -/
  limit : Option String := none
  /-- Entries of secret computations: the body behind each erasing wrapper. -/
  secretBodies : Std.HashMap String String := {}
  /-- `--no-zeroize-secrets` clears it. -/
  zeroize : Bool := true
  /-- Printing the copy of a function for CPUs with the crypto instructions. -/
  hwCopy : Bool := false
  /-- Accelerated leaves which have a `.hw` symbol. -/
  leaves : Std.HashMap String String := {}
  /-- Functions whose result is storage no other pointer reaches. -/
  freshFns : Std.HashSet String := {}
  /-- Multi-CGU sharding: symbols referenced from another shard get `dso_local hidden` linkage. -/
  cguCross : Std.HashSet String := {}
  /-- Multi-CGU sharding: system exports in shard 0 get `dso_local hidden` linkage. -/
  cguSystem : Bool := false

structure State where
  out : Array String := #[]
  decls : Std.HashSet String := {}
  values : Std.HashMap LocalId String := {}
  next : Nat := 0
  nextScope : Nat := 2
  closed : Bool := false
  buffers : List (String × Nat) := []
  deriving Inhabited

abbrev M := StateT State (Except String)
def getTheState {α} (f : State → α) : M α := return f (← get)

def line (s : String) : M Unit := modify fun st => { st with out := st.out.push s }
def emit (s : String) : M Unit := line ("  " ++ s)

def fresh (tag : String) : M String := do
  let i ← getTheState (·.next)
  modify fun s => { s with next := i + 1 }
  return tag ++ toString i

def bindVal (rhs : String) : M String := do
  let x ← fresh "%t"
  emit s!"{x} = {rhs}"
  return x

def terminate (s : String) : M Unit := do
  emit s
  modify fun st => { st with closed := true }

def jump (target : String) : M Unit := do
  unless ← getTheState (·.closed) do terminate s!"br label %{target}"

def label (target : String) : M Unit := do
  jump target
  line (target ++ ":")
  modify fun st => { st with closed := false }

def declare (s : String) : M Unit := modify fun st => { st with decls := st.decls.insert s }

def intrinsic (name ret : String) (args : List (String × String)) (metadata := "") : M String := do
  declare s!"declare {ret} @llvm.{name}({", ".intercalate (args.map Prod.fst)})"
  let params := ", ".intercalate (args.map fun (t, v) => t ++ " " ++ v)
  let call := s!"call {ret} @llvm.{name}({params})"
  if ret == "void" then emit call; return ""
  bindVal (call ++ metadata)

def weights (firstCold : Bool) : M String := do
  let (a,b) := if firstCold then ("!0", "1, i32 2000") else ("!1", "2000, i32 1")
  declare (a ++ " = !{!\"branch_weights\", i32 " ++ b ++ "}")
  return ", !prof " ++ a

/-- AArch64 llc rejects coldcc, including LLVM 23. Keep the cold layout
attribute there and use its supported internal calling convention. -/
def coldCC (arm : Bool) := if arm then "fastcc " else "coldcc "

/-- Whether a function with these results may be `coldcc`. On x86-64 that convention saves and
restores nearly every register but RAX, also the others a result comes back in: RDX (the second
word of a pair or of a `U128`), RCX and XMM0 (a float or a vector). LLVM 23 does not object,
the caller reads what the register held before. So: at most one integer, in RAX. -/
def coldResults : List VTy → Bool
  | [] | [.ptr] => true
  | [.bv w] => w.bits ≤ 64
  | _ => false

def trap (arm : Bool) : M Unit := do
  declare "declare void @llvm.trap()"
  declare ("define internal " ++ coldCC arm ++ "void @clv.trap() cold noinline noreturn nounwind {\n  call void @llvm.trap()\n  unreachable\n}")
  emit ("call " ++ coldCC arm ++ "void @clv.trap()")
  terminate "unreachable"

def lookup (c : Context) (i : LocalId) : M Local := do
  let some l := c.locals.get? i | throw s!"LLVM: unknown local {i}"
  return l

def operandTy (c : Context) : Operand → M VTy
  | .imm w _ => pure (.bv w)
  | .local i => return (← lookup c i).ty

def value (c : Context) : Operand → M String
  | .imm _ n => pure (toString n)
  | .local i => do
    let l ← lookup c i
    if l.mutable then return ← bindVal s!"load {ty l.ty}, ptr %slot{i}"
    let some x ← getTheState (·.values.get? i) | throw s!"LLVM: unbound temp {i} ({l.name})"
    return x

def typed (c : Context) (a : Operand) : M String := do
  return s!"{ty (← operandTy c a)} {← value c a}"

def assign (c : Context) (i : LocalId) (x : String) : M Unit := do
  let l ← lookup c i
  if l.mutable then emit s!"store {ty l.ty} {x}, ptr %slot{i}"
  else modify fun st => { st with values := st.values.insert i x }

def cast (op src dst x : String) : M String :=
  if src == dst then pure x else bindVal s!"{op} {src} {x} to {dst}"

def resize (a b : Nat) (x : String) : M String :=
  cast (if a > b then "trunc" else "zext") s!"i{a}" s!"i{b}" x

def pointer (c : Context) (a : Addr) : Option Pointer := do
  let .local id := a.base | none
  let info ← c.pointers.get? id
  let stride := if a.index.isSome then a.scale else 0
  return { info with alignment := Nat.gcd info.alignment (Nat.gcd stride a.offset) }

/-- Only actual memory accesses through known storage qualify. Raw offset
arithmetic and formation of empty subviews may be outside an allocation. -/
def addr (c : Context) (a : Addr) (access := false) : M String := do
  let bounded := access && (pointer c a).isSome && a.offset < 2^63 && a.scale < 2^63
  let gep := if bounded then "getelementptr inbounds" else "getelementptr"
  let mut p ← value c a.base
  if let some idx := a.index then
    let .bv w ← operandTy c idx | throw "LLVM: expected integer index"
    let ix ← resize w.bits 64 (← value c idx)
    let ix ← if a.scale == 1 then pure ix else bindVal s!"mul i64 {ix}, {a.scale % 2^64}"
    p ← bindVal s!"{gep} i8, ptr {p}, i64 {ix}"
  if a.offset != 0 then
    p ← bindVal s!"{gep} i8, ptr {p}, i64 {a.offset % 2^64}"
  return p

def fill (p b n : String) (wipe := false) : M Unit := do
  discard <| intrinsic "memset.p0.i64" "void"
    [("ptr",p),("i8",b),("i64",n),("i1",if wipe then "true" else "false")]

def copy (op dst src n : String) : M Unit := do
  discard <| intrinsic (op ++ ".p0.p0.i64") "void"
    [("ptr",dst),("ptr",src),("i64",n),("i1","false")]

def byteString (bytes : Array UInt8) : String := Id.run do
  let hex := "0123456789ABCDEF".toList.toArray
  let mut s := "c\""
  for b in bytes do
    s := ((s.push '\\').push hex[b.toNat / 16]!).push hex[b.toNat % 16]!
  return s.push '"'

end Clever.Backend.LLVM
