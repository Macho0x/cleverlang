import Std.Data.HashMap
import Clever.Flow.Atomic
import Clever.Flow.Locked
import Clever.Flow.CallGraph
import Clever.Flow.IR
import Clever.Flow.TailCall
import Clever.Backend.LaneBound
import Clever.Prim.Hw
import Clever.Prim.GpuHw
import Clever.Hash.Fast
import Clever.Par

/-!
# Clever.Backend.C — Flow (legalized for `.c`) → C source

Owner: C backend component. The printer is small and trusted.

`emitC` prints a module legalized for `Target.c` as **one self-contained C11 translation unit**
(`clang -std=c11 -O2 -c out.c`; warning-free under `-Wall -Wextra -pedantic`). It needs only
`<stdint.h>` and `<stdbool.h>`; memory primitives use `__builtin_memcpy/memmove/memset`, traps
`__builtin_trap()`, 128-bit values `unsigned __int128` (clang / gcc on a 64-bit target).

A second dialect, `Dialect.wasm32` (`emitCWith .wasm32`), prints a module legalized for
`Target.wasm` as freestanding C for `clang --target=wasm32` (the LLVM wasm route,
`clever wasm`): no `unsigned __int128`, a kept `mulhiU 64` through the `clv_mulhi64` helper (four
32×32→64-bit multiplies behind an empty `asm`, so LLVM cannot fold them back into an i128
multiply, which wasm32 only has as the runtime call `__multi3`), self-contained
`memcpy`/`memmove`/`memset`/`__multi3` definitions (LLVM still calls `__multi3` for the
multiplies it introduces itself), and wasm export / import names as `export_name` /
`import_module` + `import_name` attributes on mangled C names. With `-mmultivalue` and the
experimental-mv ABI the linked module has Clever's wasm ABI (tools/README.md: U128 as an
`(lo, hi)` `i64` pair, multi-value results).

## C ABI (also written as a comment at the top of every generated file)
* `bv 1` ↦ `bool` (0/1), `bv 8/16/32/64` ↦ `uint8_t … uint64_t`, `bv 128` ↦ `clv_u128`
  (`typedef unsigned __int128`), `ptr` ↦ `uint8_t *` (ABI-identical to any object pointer).
* Aggregates follow the Flow calling convention: by-value aggregate parameters are pointers to a
  caller-owned copy (the callee may write it), `&T` / `&mut T` are pointers to the caller's
  storage, an aggregate result is a hidden first `uint8_t *` parameter (`Func.sret`) and the
  function returns `void`. Memory layout is `Core.Ty.sizeOf/alignOf/fieldOffsets`, which is
  the C struct layout of the corresponding `uintN_t` / `unsigned __int128` fields, little-endian.
* Several results (only produced by legalization for other targets, but supported) are
  returned by value in a `struct clv_ret_…` with fields `r0, r1, …`.
* Exported functions are external symbols named by `Func.export_`; all other functions are
  `static`; imports are `extern` prototypes named by `Import.name`; data segments are
  `static const uint8_t` arrays.
* A trap is `__builtin_trap()` (SIGILL / SIGTRAP); nothing about memory written before the
  trap is guaranteed.

## Code shape
* Every Flow local is a C local of the exact type, declared (and zero-initialised) at the top
  of the function as `v<id>_<name>`. Temps are thus plain locals that clang's mem2reg turns
  into SSA values.
* Arithmetic is computed in an *unsigned* operation type (`uint32_t` for widths ≤ 32, so no
  `int` promotion can overflow, `uint64_t`, `clv_u128`) and truncated explicitly to the
  result width. Signed ops (SPEC-v2 §2.4) cast their operands to `intN_t` (`clv_i128`) and
  the result back: `(uint64_t)((int64_t)a / (int64_t)b)`, `(int64_t)a >> k`,
  `(int64_t)a < (int64_t)b`; they rely on clang's two's-complement conversion and arithmetic
  `>>` (listed once in the trust report). There is no undefined behaviour even when a shift
  precondition is violated:
  shift amounts are masked to `w - 1` (a no-op under the Flow precondition `amount < w`, and
  free on x86-64 / AArch64). Division relies on the Flow precondition `divisor ≠ 0` (Lower
  emits the check).
* Memory accesses go through small `static inline` helpers (`clv_ld64`, `clv_st32`, …) built on
  `__builtin_memcpy`, which clang -O2 compiles to single loads / stores and which are
  strict-aliasing clean. `alloca` ↦ an `_Alignas` stack array declared at the top of the
  function, zero-filled by `__builtin_memset` where the `alloca` executes.
* Structured control: `block l` ↦ `{ … } l:;` (`br l` = `goto l`, jumping past the block);
  `loop l` ↦ `l:; { … }` (`br l` = `goto l`, back to the start); `ite` ↦ `if/else`;
  `brIf c l` ↦ `if (c) goto l;`. Only referenced labels are printed.
* A non-void function whose body may fall off the end gets a trailing `__builtin_trap()`
  (Flow forbids falling off; this keeps the C well defined and silences `-Wreturn-type`).

## Stack checks (SPEC-v3 §2.5)
Native code of a recursive function (a member of a call graph cycle of the emitted unit,
`CallGraph.recursive`) starts with a stack check: the frame's address against the thread's
limit, else the trap `stack overflow` (`__builtin_trap()`, status 14 with `--trap=return`).
The limit is a hidden last parameter: the function's body is the C function `clv_g_NAME`, and
`NAME` itself is a wrapper that passes `clv_stack_limit()` (`stackPrelude`), so that a call
from one recursive function to another is one compare and no thread-local access. Every other
function is printed as without the check, and so is a cycle of `@musttail` functions
(`CallGraph.tailBounded`): its calls are jumps, so it runs in one frame like a function that
is not recursive (under `-DCLEVER_NO_MUSTTAIL` they are calls again, whose stack is then
neither bounded nor checked). In the wasm32 dialect the limit is the bottom of
the module's own stack, which the linker places first (`stackPreludeWasm`); the engine's call
stack limit may end a recursion before it. Freestanding C rejects recursion. The check is tested, not proven: the reserve below the limit (`stackReserve`) is an
estimate of the frames clang makes.

## Checks
The printer also type-checks the module against the exact forms of `IR.lean` (plus the relaxed
load/store/condition/comparison forms, which C supports trivially) and reports, instead of
printing wrong C: unknown locals / functions / imports / data segments / labels, operand width
mismatches, wrong call arities, duplicate ids, invalid or reserved symbol names, and out-of-range
immediates.
-/

namespace Clever.Backend.C

open Clever.Flow

/-- Which C the printer writes (see `emitCWith`). -/
inductive Dialect where
  /-- Hosted C11 for a 64-bit target, from a module legalized for `Target.c`. -/
  | native
  /-- Freestanding C11 for `clang --target=wasm32`, from a module legalized for `Target.wasm`
  (no 128-bit values), with Clever's wasm ABI. -/
  | wasm32
  deriving BEq, Repr, Inhabited

/-! ## Names and literals -/

/-- C type of a bitvector width. -/
def wTy : W → String
  | .w1 => "bool" | .w8 => "uint8_t" | .w16 => "uint16_t" | .w32 => "uint32_t"
  | .w64 => "uint64_t" | .w128 => "clv_u128"

/-- The signed C type of the same width (SPEC-v2 §2.4); signed ops cast through it. -/
def sTy : W → String
  | .w1 => "bool" | .w8 => "int8_t" | .w16 => "int16_t" | .w32 => "int32_t"
  | .w64 => "int64_t" | .w128 => "clv_i128"

/-- C type of a vector: `clv_v<n>u<bits>`, a `vector_size` typedef
(`VecPrim.cTypedefs`, printed for every vector shape a module uses). -/
def vecTy (lane : W) (n : Nat) : String := VecPrim.cTy lane n


/-- C type of a Flow value type. -/
def vTy : VTy → String
  | .bv w => wTy w
  | .ptr => "uint8_t *"
  | .vec l n => vecTy l n

/-- `ty name` (no space after `*`). -/
def declare (t : VTy) (name : String) : String :=
  match t with
  | .ptr => "uint8_t *" ++ name
  | t => vTy t ++ " " ++ name

/-- A pointer parameter (SPEC-v1 §3.4): `restrict`, and `const` for a `&` borrow, except
for an `aliased` one (`Func.aliased`: its memory may be written through another pointer).
`restrict` is licensed by the ownership rule inside Clever (tested) and is a host
obligation at exports (assumed); see the ABI comment. -/
def declareParam (t : VTy) (name : String) (readOnly aliased : Bool) : String :=
  match t with
  | .ptr =>
    if aliased then "uint8_t *" ++ name
    else (if readOnly then "const " else "") ++ "uint8_t *restrict " ++ name
  | t => declare t name

/-- Short tag used in generated struct names. -/
def tyTag : VTy → String
  | .bv .w1 => "b" | .bv w => s!"u{w.bits}" | .ptr => "p" | .vec l n => s!"v{n}u{l.bits}"

/-- Keep `[A-Za-z0-9_]`, map everything else to `_`. -/
def sanitize (s : String) : String :=
  -- `X.d`, a member of instance `X`, becomes `X__d` (SPEC-v2 §3.3)
  String.ofList (s.toList.flatMap fun c =>
    if c.isAlphanum || c == '_' then [c] else if c == '.' then ['_', '_'] else ['_'])

/-- Text safe inside a C block comment. -/
def commentSafe (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

def hexNat (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def litNum (n : Nat) : String := if n < 65536 then toString n else hexNat n

/-- A C constant of the operation type for width `w` (value assumed `< 2^w`). -/
def lit (w : W) (n : Nat) : String :=
  match w with
  | .w1 | .w8 | .w16 | .w32 => litNum n ++ "u"
  | .w64 => s!"UINT64_C({litNum n})"
  | .w128 =>
    if n < 2 ^ 64 then s!"((clv_u128)UINT64_C({litNum n}))"
    else s!"(((clv_u128)UINT64_C({hexNat (n / 2 ^ 64)}) << 64) | UINT64_C({hexNat (n % 2 ^ 64)}))"

def cKeywords : List String :=
  ["auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else",
   "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register",
   "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef",
   "union", "unsigned", "void", "volatile", "while", "_Alignas", "_Alignof", "_Atomic", "_Bool",
   "_Complex", "_Generic", "_Imaginary", "_Noreturn", "_Static_assert", "_Thread_local",
   "asm", "typeof", "bool", "true", "false", "main", "memcpy", "memmove", "memset", "memcmp",
   "abort", "alignas", "alignof", "static_assert", "thread_local", "nullptr", "constexpr",
   "NULL", "offsetof", "unreachable", "typeof_unqual", "noreturn"]

/-- Is `s` usable as an external C symbol (export or import name) without colliding with
C keywords, `<stdint.h>`/`<stdbool.h>`/`<stddef.h>` names (typedefs `*_t`, macros `INT…`,
`UINT…`, `…_MAX`, `…_MIN`, `…_WIDTH`, `offsetof`), the libc memory functions clang may call,
reserved identifiers (`__…`, `_X…`), or the names this printer generates (`clv_…`, `CLV_…`,
`v<digits>…`)? -/
def validSymbol (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest =>
    let second (p : Char → Bool) := (rest.head?.map p).getD false
    (c.isAlpha || c == '_') && rest.all (fun c => c.isAlphanum || c == '_') &&
    !cKeywords.contains s &&
    !(c == '_' && (second Char.isUpper || second (· == '_'))) &&
    !(s.startsWith "clv_") && !(s.startsWith "CLV_") &&
    !(s.endsWith "_t") && !(s.startsWith "INT") && !(s.startsWith "UINT") &&
    !(s.endsWith "_MAX") && !(s.endsWith "_MIN") && !(s.endsWith "_WIDTH") &&
    !(c == 'v' && second Char.isDigit)

/-! ## Printer state -/

/-- A file name inside a C string literal (`#line`). -/
def escapeLineFile (f : String) : String :=
  f.foldl (fun acc c => acc ++ (if c == '\\' || c == '"' then s!"\\{c}" else c.toString)) ""

/-- Options of a build for a long-running host (SPEC-v3 §2.4, §4.6): `--caps=host` (the
capabilities are the host's: Core erases them, `Core.Caps.runHost`; the printer only names
it), `--trap=return` (a trap returns a status from the export instead of ending the process)
and `--heap=host` (wasm32: heap blocks come from the Substrate allocator imports). -/
structure HostOpts where
  caps       : Bool := false
  trapReturn : Bool := false
  heapHost   : Bool := false
  /-- `--freestanding`: pure freestanding C11 with zero libc/heap/trap/runtime dependencies. -/
  freestanding : Bool := false
  /-- `-g` (SPEC-v3 §6.6): the `.clv` file the `#line` directives name. A Flow block whose
  label starts with `line$N` (`Lower`, `Ctx.debugLines`) is printed after `#line N "file"`,
  so clang's DWARF maps its code to line `N` of the Clever source. -/
  debugFile  : Option String := none
  /-- `-g`: the name of the C file being written; the code that is not a Clever statement's
  (function prologues, the runtime) is mapped back to it. -/
  debugCFile : String := "clever.c"
  /-- Erase the stack buffers of every function that handles secret data at each of its
  returns (`Module.secretFns`, `clv_zeroize`; SPEC-v1 §9.7). On by default;
  `--no-zeroize-secrets` turns it off. A module without secrets prints the same C either way. -/
  zeroize : Bool := true
  /-- `--dit`: every exported function that handles secret data sets the ARMv8.4 DIT bit
  (data-independent timing) on entry and restores it on exit, on AArch64 CPUs that have
  FEAT_DIT (`clv_dit_enter` / `clv_dit_leave`; a no-op elsewhere). -/
  dit : Bool := false
  /-- `--sandbox` (with `--exe`; `Backend.Sandbox`): the executable installs a kernel sandbox
  of the capabilities the build can exercise before `main` runs. -/
  sandbox : Bool := false
  /-- `--cpu` (direct LLVM, x86-64 only): the microarchitecture level the code may use, 1 to 4
  (`x86-64`, `x86-64-v2`, `x86-64-v3`, `x86-64-v4`). -/
  x86Level : Nat := 1
  deriving Inhabited

/-- The CPUs of `--cpu`, by level from 1. -/
def x86Cpus : List String := ["x86-64", "x86-64-v2", "x86-64-v3", "x86-64-v4"]

/-- What is wrong with `--cpu cpu` in a build for `platform`, if anything. -/
def cpuError? (cpu : Option String) (platform : String) : Option String := do
  let c ← cpu
  if !x86Cpus.contains c then some s!"--cpu {c}: expected {", ".intercalate x86Cpus}"
  else if !platform.endsWith "x86_64" then some s!"--cpu {c}: the program is built for {platform}"
  else none

/-- The level of an accepted `--cpu`. -/
def x86LevelOf (cpu : Option String) : Nat := ((cpu.bind x86Cpus.idxOf?).getD 0) + 1

/-- The status an export returns after a trap with `--trap=return` (SPEC-v3 §2.4): the
trap's code, stable across releases (`0` is success); `255` is "trapped, reset required"
(an export called while the module still holds an earlier trap). -/
def _root_.Clever.Flow.TrapReason.status : TrapReason → Nat
  | .overflow => 1 | .divByZero => 2 | .outOfBounds => 3 | .badShift => 4
  | .unreachable => 5 | .contract => 6 | .overlap => 7 | .measure => 8
  | .recMeasure => 9 | .unwrap => 10 | .outOfMemory => 11 | .deadlock => 12 | .boundary => 13
  | .stackOverflow => 14

/-- The status of an export called while the module is in the trapped state. -/
def statusResetRequired : Nat := 255

/-- Per-function context. -/
structure FCtx where
  fname   : String
  locals  : Std.HashMap LocalId Local
  results : List VTy
  /-- Flow label ↦ C label. -/
  labels  : Std.HashMap String String
  /-- Labels that are targets of some `br` / `brIf`. -/
  used    : Std.HashMap String Unit
  /-- Printing the `wasm32` dialect. -/
  wasm    : Bool := false
  /-- Printing freestanding C11 (`--freestanding`). -/
  freestanding : Bool := false
  /-- `&` parameters, declared `const`: uses cast the qualifier away (they are only read). -/
  readOnly : List LocalId := []
  /-- `--trap=return`: a trap sets the trap flag and returns; so does every call of a function
  in `mayTrap` after the callee returned with the flag set. -/
  trapRet : Bool := false
  mayTrap : Std.HashMap String Unit := {}
  /-- The function has a stack check, so the limit is its parameter `clv_sl`. -/
  guarded : Bool := false
  /-- The wasm32 function checks its own shadow-stack pointer (`CLV_WASM_STACK_OOB()`). -/
  wasmStackCheck : Bool := false
  /-- Pointer locals whose every write is the address of a data segment, with the smallest
  alignment of those segments: a scaled index from them is printed as typed pointer
  arithmetic (`addrExpr`). -/
  aligned : Std.HashMap LocalId Nat := {}
  /-- `@musttail`: the calls of these functions, each followed by its `ret`
  (`TailCall.normalize`), are printed as guaranteed tail calls. -/
  tailCalls : List String := []
  /-- Locals held as a C float (`float`/`double` of this width) instead of their bits
  (`floatLocals`). -/
  flt : Std.HashMap LocalId W := {}
  /-- Byte minima and maxima whose comparisons with a constant are printed as a lane test
  (`LaneBound`). -/
  laneReds : Std.HashMap LocalId LaneBound.Reduction := {}
  /-- Vector temps whose lanes are 0 or all ones (`LaneBound.maskVectors`). -/
  laneMasks : Std.HashSet LocalId := {}

/-- Module-level context. -/
structure HwPlan where
  /-- The `$hw` copies (`Prim.Hw.rtTarget`). -/
  copies : Std.HashSet String := {}
  /-- The two copies of each dispatcher: never inlined into it under `CLV_HW_RT_AES`
  (`CLV_HW_SPLIT`), so the dispatcher is the probe and one call (`clever secrets
  --verify-bin` reads it so) and each copy is a function of its own. -/
  split : Std.HashSet String := {}
  /-- Dispatcher ↦ its `$ref` and `$hw` copies. -/
  dispatchers : List (String × String × String) := []

def HwPlan.isEmpty (p : HwPlan) : Bool := p.copies.isEmpty

structure MCtx where
  /-- Flow function name ↦ (C symbol, function). -/
  funcs   : Std.HashMap String (String × Func)
  /-- Flow import name ↦ (C symbol, import). -/
  imports : Std.HashMap String (String × Import)
  /-- Data segment name ↦ C name. -/
  datas   : Std.HashMap String String
  /-- Data segment name ↦ its alignment in bytes. -/
  dataAlign : Std.HashMap String Nat := {}
  /-- Printing the `wasm32` dialect. -/
  wasm    : Bool := false
  /-- Printing freestanding C11 (`--freestanding`). -/
  freestanding : Bool := false
  /-- The counting build (`clever c --count-checks`, SPEC-v2 §7.3): a counter increment
  before every guard and at every function entry. Function name ↦ entry-counter index. -/
  count   : Option (Std.HashMap String Nat) := none
  /-- `--trap=return` (see `FCtx.trapRet`). -/
  trapRet : Bool := false
  mayTrap : Std.HashMap String Unit := {}
  /-- The functions with a stack check (module doc, "Stack checks"). -/
  guarded : Std.HashSet String := {}
  /-- The wasm32 functions with a shadow-stack check (`wasmStackChecked`). -/
  wasmStackCheck : Std.HashSet String := {}
  /-- `-g`: the file of the `#line` directives (`HostOpts.debugFile`). -/
  debugFile : Option String := none
  /-- The functions of the module, for `TailCall.normalize`; empty when none is `musttail`. -/
  funcList : List Func := []
  /-- The entry points of secret computations (`secretEntries`) ↦ the bytes of stack their
  wrapper erases after the call (0: no erasure, only DIT). -/
  scrubFns : Std.HashMap String Nat := {}
  /-- The entries of `scrubFns` whose wrapper erases the stack the call actually used,
  measured at run time (`measuredEntries`); the others erase their static amount. -/
  scrubMeasured : Std.HashSet String := {}
  /-- Run-time erasure is printed (`scrubMeasured` is not empty): every function that is not
  always inlined records its stack pointer (`CLV_SCRUB_MARK`). -/
  scrubMarks : Bool := false
  /-- The entry points run with the DIT bit set (`HostOpts.dit`). -/
  ditFns : Std.HashSet String := {}
  /-- The copies compiled for the instructions of the run-time group (`hwDispatch`): printed
  with `Prim.Hw.rtTarget`, an intrinsic's copy with `Prim.Hw.selectRt`. -/
  hw : HwPlan := {}

structure PState where
  out       : Array String := #[]
  /-- Declarations of `alloca` stack buffers (hoisted to the top of the function). -/
  stackDecl : Array String := #[]
  nStack    : Nat := 0
  /-- `-g`: the Clever line of the statement being printed. -/
  dbgLine   : Option Nat := none

abbrev M := StateT PState (Except String)

/-- The attribute prefix of a function's C declarations: the `target` of a run-time copy. -/
def hwAttr (p : HwPlan) (n : String) : String :=
  (if p.split.contains n then "CLV_HW_SPLIT " else "") ++
  (if p.copies.contains n then Prim.Hw.rtTarget ++ " " else "")

/-- `-g` (SPEC-v3 §6.6): the marker after which lines are the C file's own again. -/
def lineResetMarker : String := "/*clv:line-reset*/"

/-- `-g`: give every line after a `#line N "file"` marker (until the next marker, or
`lineResetMarker`) its own `#line N "file"`, so all the C of a statement maps to its Clever
line rather than to the lines after it; after a reset the C file's own line numbers. -/
def spreadLines (file cfile : String) (lines : List String) : List String := Id.run do
  let pre := s!"#line "
  let mark (n : Nat) := s!"#line {n} \"{escapeLineFile file}\""
  let mut cur : Option Nat := none
  let mut out : Array String := #[]
  for l in lines.flatMap (·.splitOn "\n") do
    if l == lineResetMarker then
      cur := none
      out := out.push s!"#line {out.size + 2} \"{escapeLineFile cfile}\""
    else if l.startsWith pre && l.endsWith s!"\"{escapeLineFile file}\"" then
      cur := ((l.drop pre.length).toString.splitOn " ").head?.bind (·.toNat?)
    else
      if let some n := cur then
        -- a preprocessor line cannot follow `#line` mid-directive; any other line can
        unless l.startsWith "#" do out := out.push (mark n)
      out := out.push l
  return out.toList

def emit (line : String) : M Unit := modify fun s => { s with out := s.out.push line }

def fail {α} (msg : String) : M α := throw msg

/-! ## Operands -/

def localOf (fc : FCtx) (id : LocalId) : M Local :=
  match fc.locals.get? id with
  | some l => pure l
  | none => fail s!"C backend: function {fc.fname}: unknown local {id}"

/-- C name of a local: `v<id>_<sanitized debug name>` (unique since ids are). -/
def lname (l : Local) : String :=
  let s := sanitize l.name
  if s.isEmpty then s!"v{l.id}" else s!"v{l.id}_{s}"

def checkImm (fc : FCtx) (w : W) (n : Nat) : M Unit :=
  unless n < w.modulus do
    fail s!"C backend: function {fc.fname}: immediate {n} does not fit in {w}"

/-- Type of an operand. -/
def opndTy (fc : FCtx) : Operand → M VTy
  | .local id => return (← localOf fc id).ty
  | .imm w n => do checkImm fc w n; return .bv w

/-- Name of a local as an rvalue: a `const` (`&`) parameter is cast to `uint8_t *`. -/
def rname (fc : FCtx) (l : Local) : String :=
  if fc.readOnly.contains l.id then s!"((uint8_t *){lname l})" else
  match fc.flt.get? l.id with
  | some w => s!"clv_b{w.bits}({lname l})"
  | none => lname l

/-- Plain rendering (assignment / argument / condition context). -/
def plain (fc : FCtx) : Operand → M String
  | .local id => return rname fc (← localOf fc id)
  | .imm w n => do checkImm fc w n; return lit w n

/-- An operand stored into a float local of width `w` (`FCtx.flt`): a float local as it is,
anything else (bits) through `clv_f32`/`clv_f64`. -/
def fltOpnd (fc : FCtx) (w : W) : Operand → M String
  | .local id => do
    if fc.flt.contains id then return lname (← localOf fc id)
    return s!"clv_f{w.bits}({← plain fc (.local id)})"
  | o => do return s!"clv_f{w.bits}({← plain fc o})"

/-- Operand of an op of width `w`, rendered in the op type (`uint32_t` for `w ≤ 32`,
`uint64_t`, `clv_u128`); checks it is a `bv w`. -/
def opnd (fc : FCtx) (w : W) (o : Operand) (what : String := "operand") : M String := do
  let t ← opndTy fc o
  unless t == .bv w do
    fail s!"C backend: function {fc.fname}: {what} has type {t}, expected {VTy.bv w}"
  match o with
  | .local id =>
    let n := rname fc (← localOf fc id)
    return if w.bits < 32 then s!"(uint32_t){n}" else n
  | .imm w n => return lit w n

/-- Truncate an expression of the op type of `w` to width `w`. -/
def wrapTo (w : W) (e : String) : String :=
  match w with
  | .w1 => s!"(bool)(({e}) & 1u)"
  | .w8 => s!"(uint8_t)({e})"
  | .w16 => s!"(uint16_t)({e})"
  | _ => e

/-- A condition (true iff ≠ 0); any `bv` width. -/
def cond (fc : FCtx) (o : Operand) : M String := do
  match ← opndTy fc o with
  | .bv _ => plain fc o
  | _ => fail s!"C backend: function {fc.fname}: pointer or vector used as a condition"

/-- A branch condition: `cond`, with the hint of the local that holds it (`Local.hint`,
SPEC-v3 §6.13). `__builtin_expect` is its first argument, so any hint is sound. -/
def branchCond (fc : FCtx) (o : Operand) : M String := do
  let c ← cond fc o
  match o with
  | .local id => match (← localOf fc id).hint with
    | some v => return s!"__builtin_expect(!!({c}), {if v then 1 else 0})"
    | none => return c
  | _ => return c

/-- The condition of an `ite` with the given arms. With `--trap=return` a trap is a call and a
`return`, which nothing tells the C compiler apart from any other path, so the arm that
traps is marked unlikely; without it the arm ends in `__builtin_trap()`, which is. -/
def iteCond (fc : FCtx) (o : Operand) (t e : List Inst) : M String := do
  let traps (xs : List Inst) : Bool := xs.getLast? matches some (.trap ..)
  if fc.trapRet && (traps t != traps e) then
    return s!"__builtin_expect(!!({← cond fc o}), {if traps t then 0 else 1})"
  branchCond fc o

def expectDst (fc : FCtx) (id : LocalId) (t : VTy) (what : String) (fltOk : Bool := false) :
    M String := do
  let l ← localOf fc id
  -- only the writers that print a float local's C type may name one (`FCtx.flt`)
  if fc.flt.contains id && !fltOk then
    fail s!"C backend: function {fc.fname}: {what} writes the float local {lname l} as bits"
  unless l.ty == t do
    fail s!"C backend: function {fc.fname}: {what}: destination {lname l} has type {l.ty}, expected {t}"
  return lname l

/-- Address expression `base + (index*scale + offset)`. A runtime index is scaled in
`size_t`, i.e. modulo 2^64; a constant index is folded into the offset with the same
wrap-around, so the literal always fits in 64 bits (a constant beyond the array only occurs
in an access that never executes, see `Flow.Addr`). -/
def addrExpr (fc : FCtx) (a : Addr) : M String := do
  let base ← match a.base with
    | .local id => do
      let l ← localOf fc id
      unless l.ty == .ptr do
        fail s!"C backend: function {fc.fname}: address base {lname l} is not a pointer"
      pure (rname fc l)
    | .imm .. => fail s!"C backend: function {fc.fname}: address base is an immediate"
  let mut terms : List String := []
  let mut off := a.offset
  match a.index with
  | none => pure ()
  | some ix =>
    match ← opndTy fc ix with
    | .bv _ => pure ()
    | _ => fail s!"C backend: function {fc.fname}: pointer or vector used as an address index"
    if a.scale != 0 then
      match ix with
      | .imm _ n => off := off + n * a.scale
      | .local _ =>
        let i ← plain fc ix
        -- an element of a data segment (aligned to at least the element): typed pointer
        -- arithmetic, so that LLVM keeps the index and scales it in the load (`ldr x,
        -- [base, i, lsl #3]`) instead of folding a byte index's mask and shift into two
        -- instructions; nothing is accessed through the typed pointer
        let alignedBase : Option Nat := match a.base with
          | .local id => fc.aligned.get? id
          | _ => none
        let ty? : Option String := match a.scale with
          | 2 => some "uint16_t" | 4 => some "uint32_t" | 8 => some "uint64_t" | _ => none
        match alignedBase, ty? with
        | some al, some ty =>
          if al ≥ a.scale && off % a.scale == 0 then
            let base' := s!"(uint8_t *)(void *)((const {ty} *)(const void *){base} + (size_t){i})"
            off := off % 2 ^ 64
            return if off == 0 then base' else s!"{base'} + {off}u"
          else
            terms := terms ++ [s!"(size_t){i} * {a.scale}u"]
        | _, _ =>
          terms := terms ++ [if a.scale == 1 then s!"(size_t){i}" else s!"(size_t){i} * {a.scale}u"]
  off := off % 2 ^ 64
  if off != 0 then terms := terms ++ [s!"{off}u"]
  match terms with
  | [] => return base
  | [t] => return s!"{base} + {t}"
  | ts => return s!"{base} + ({" + ".intercalate ts})"

/-! ## Instructions -/

/-- Shift amount masked to `w - 1` (Flow guarantees `amount < w`; the mask only rules out UB). -/
def shiftAmt (w : W) (b : String) : String := s!"((unsigned)({b}) & {w.bits - 1}u)"

/-- Expression for a non-comparison binary op, truncated to width `w`. -/
def binExpr (fc : FCtx) (op : BinOp) (w : W) (a b : Operand) : M String := do
  let x ← opnd fc w a "left operand"
  let y ← opnd fc w b "right operand"
  let bits := w.bits
  match op with
  | .add => return wrapTo w s!"{x} + {y}"
  | .sub => return wrapTo w s!"{x} - {y}"
  | .mul => return wrapTo w s!"{x} * {y}"
  | .mulhiU =>
    if bits ≤ 32 then
      let x' ← plain fc a; let y' ← plain fc b
      let e := s!"((uint64_t){x'} * (uint64_t){y'}) >> {bits}"
      return if w == .w32 then s!"(uint32_t)({e})" else wrapTo w e
    else if bits == 64 then
      if fc.wasm then return s!"clv_mulhi64({x}, {y})"
      return s!"(uint64_t)(((clv_u128){x} * {y}) >> 64)"
    else fail s!"C backend: function {fc.fname}: mulhi_u at i128 is ill-formed"
  | .udiv => return wrapTo w s!"{x} / {y}"
  | .urem => return wrapTo w s!"{x} % {y}"
  | .and => return wrapTo w s!"{x} & {y}"
  | .or => return wrapTo w s!"{x} | {y}"
  | .xor => return wrapTo w s!"{x} ^ {y}"
  -- at `w1` the mask is `0u`: the amount is 0 and the result is `x` (as Flow requires)
  | .shl => return wrapTo w s!"{x} << {shiftAmt w y}"
  | .lshr => return wrapTo w s!"{x} >> {shiftAmt w y}"
  | .rotl | .rotr =>
    let k := shiftAmt w y
    let back := s!"((0u - {k}) & {bits - 1}u)"
    let (l, r) := if op == .rotl then ("<<", ">>") else (">>", "<<")
    return wrapTo w s!"({x} {l} {k}) | ({x} {r} {back})"
  -- signed (SPEC-v2 §2.4): through `intN_t`; Flow guarantees `y ≠ 0`, not `MIN / -1`, and
  -- `amount < w`, so no C operation below overflows
  | .sdiv => return s!"({wTy w})(({sTy w}){x} / ({sTy w}){y})"
  | .srem => return s!"({wTy w})(({sTy w}){x} % ({sTy w}){y})"
  | .ashr => return s!"({wTy w})(({sTy w}){x} >> {shiftAmt w y})"
  | .mulhiS =>
    if bits ≤ 32 then
      return s!"({wTy w})(((int64_t)({sTy w}){x} * (int64_t)({sTy w}){y}) >> {bits})"
    else if bits == 64 then
      if fc.wasm then fail s!"C backend: function {fc.fname}: mulhi_s at i64 is not legal on wasm32"
      return s!"(uint64_t)(((clv_i128)(int64_t){x} * (int64_t){y}) >> 64)"
    else fail s!"C backend: function {fc.fname}: mulhi_s at i128 is ill-formed"
  | _ => fail "C backend: internal error (comparison in binExpr)"

def cmpOp : BinOp → String
  | .eq => "==" | .ne => "!=" | .ult => "<" | .ule => "<=" | .ugt => ">" | .uge => ">="
  | .slt => "<" | .sle => "<=" | .sgt => ">" | .sge => ">="
  | _ => "?"

/-- C return type for a result list. -/
def retTyName (rs : List VTy) : String :=
  match rs with
  | [] => "void"
  | [t] => vTy t
  | ts => "struct clv_ret_" ++ "_".intercalate (ts.map tyTag)

/-- The C function holding the body of a function with a stack check, which is printed as
`cname` otherwise. No other name starts with `clv_g_` (`validSymbol`). -/
def guardName (cname : String) : String := "clv_g_" ++ cname

/-- The C function holding the body of an entry point of a secret computation, which is
printed as `cname` otherwise (`emitFunc`, SPEC-v1 §9.7). No other name starts with `clv_s_`. -/
def secretBodyName (cname : String) : String := "clv_s_" ++ cname

/-- `return` with a zero value of the results (`--trap=return`: the value is never read). -/
def zeroReturn (rs : List VTy) : String :=
  match rs with
  | [] => "return;"
  | [.vec ..] => s!"return ({retTyName rs})\{0};"
  | [_] => "return 0;"
  | _ => s!"return ({retTyName rs})\{0};"

def nextPow2 (n : Nat) : Nat := Id.run do
  let mut p := 1
  for _ in [0:64] do
    if p < n then p := p * 2
  return p

/-- An argument `x` of type `t` passed through C `...` (`@variadic(N) extern fun`, issue
#57), with the default argument promotions made explicit by the Clever type's signedness: an
`I8` of bits `0xff` arrives as the `int` -1, a `U8` as 255, a 64-bit value as one 64-bit
slot, a pointer as `void *`. -/
def varArg (t : VTy) (signed : Bool) (x : String) : String :=
  match t with
  | .bv .w1 => s!"(int){x}"
  | .bv w =>
    if signed then
      (if w.bits ≤ 32 then s!"(int)({sTy w}){x}" else s!"(long long)({sTy w}){x}")
    else if w.bits < 32 then s!"(int){x}"
    else if w.bits == 32 then s!"(unsigned){x}"
    else s!"(unsigned long long){x}"
  | .ptr => s!"(void *){x}"
  | .vec .. => x

/-- Is `im` a function of the program's host, not of Clever's own runtime? -/
def isHostImport (im : Import) : Bool :=
  !["clever_", "sysabi_", "sysio_"].any fun p => im.name.startsWith p

/-- The C name a module uses for import `im`: for a host function a private name bound to the
symbol by an assembler label (`hostImportDecl`, `variadicImportDecl`), so that a system
header's own prototype of the same function (`free` in `<stdlib.h>`, which the heap runtime
includes; `open` in `<fcntl.h>`) never conflicts with Clever's; else its symbol. -/
def importCName (im : Import) : String :=
  if im.fixed.isSome then "clv_va_" ++ im.name
  else if isHostImport im then "clv_host_" ++ im.name else im.name

/-- The C declaration of a fixed-arity import with the signature `sig`, which names it
`importCName im`. -/
def hostImportDecl (im : Import) (sig : String) : String :=
  s!"extern {sig}" ++ (if isHostImport im then s!" __asm__(CLV_ASM_SYM(\"{im.name}\"))" else "") ++ ";"

/-- The C declaration of a variadic import (native C): the fixed parameters, then `...`,
under the private name `importCName`, with the symbol's assembler label (the target's user
label prefix, `_` on Darwin, prepended as the C compiler would). -/
def variadicImportDecl (im : Import) (k : Nat) : String :=
  let fixed := (im.params.take k).zipIdx.map fun (t, i) => declare t s!"a{i}"
  s!"extern {retTyName im.results} {importCName im}({", ".intercalate (fixed ++ ["..."])}) __asm__(CLV_ASM_SYM(\"{im.name}\"));"

/-- The macros `variadicImportDecl` and `hostImportDecl` use. -/
def hostImportPrelude : List String := [
  "#define CLV_ASM_STR2(x) #x",
  "#define CLV_ASM_STR(x) CLV_ASM_STR2(x)",
  "#ifdef __USER_LABEL_PREFIX__",
  "#define CLV_ASM_SYM(s) CLV_ASM_STR(__USER_LABEL_PREFIX__) s",
  "#else",
  "#define CLV_ASM_SYM(s) s",
  "#endif"]

def callArgs (fc : FCtx) (callee : String) (ps : List VTy) (args : List Operand)
    (variadic : Option (Nat × List Bool) := none) : M String := do
  unless ps.length == args.length do
    fail s!"C backend: function {fc.fname}: call to {callee} with {args.length} arguments, expected {ps.length}"
  let mut out : List String := []
  for ((p, a), k) in (ps.zip args).zipIdx do
    let t ← opndTy fc a
    unless t == p do
      fail s!"C backend: function {fc.fname}: call to {callee}: argument of type {t}, expected {p}"
    let x ← plain fc a
    out := out ++ [match variadic with
      | some (n, signed) => if k < n then x else varArg p (signed.getD (k - n) false) x
      | none => x]
  return ", ".intercalate out

/-- The trap sites directly in a branch: the `ite` holding them is their guard. -/
def guardSites (xs : List Inst) : List Nat := xs.filterMap fun | .trap _ k => some k | _ => none

mutual
partial def insts (mc : MCtx) (fc : FCtx) (ind : String) (encl : List String) (is : List Inst) :
    M Unit :=
  match is with
  | [] => pure ()
  | .call .direct ds callee args :: .ret vs :: rest => do
    if fc.tailCalls.contains callee then
      unless vs == ds.map .local do
        fail s!"C backend: function {fc.fname}: the tail call of {callee} does not return its results"
      let some (cname, f) := mc.funcs.get? callee
        | fail s!"C backend: function {fc.fname}: call to unknown function {callee}"
      unless f.results == fc.results do
        fail s!"C backend: function {fc.fname}: tail call of {callee}: the results differ"
      let as_ ← callArgs fc callee f.paramTys args
      -- a callee in the caller's recursive group has a stack check like the caller (module
      -- doc, "Stack checks"): the call goes to its body with the limit, as `inst` does, so
      -- both prototypes end in the same hidden parameter, which `musttail` requires
      let (cname, as_) := if fc.guarded && mc.guarded.contains callee then
          (guardName cname, if as_.isEmpty then "clv_sl" else as_ ++ ", clv_sl")
        else (cname, as_)
      -- (`return f();` in a `void` function is a GNU extension)
      if fc.results.isEmpty then emit s!"{ind}CLV_MUSTTAIL_VOID(return {cname}({as_}))"
      else emit s!"{ind}CLV_MUSTTAIL return {cname}({as_});"
    else
      inst mc fc ind encl (.call .direct ds callee args)
      inst mc fc ind encl (.ret vs)
    insts mc fc ind encl rest
  | i :: rest => do
    inst mc fc ind encl i
    insts mc fc ind encl rest

partial def inst (mc : MCtx) (fc : FCtx) (ind : String) (encl : List String) : Inst → M Unit
  | .bin dst op w a b => do
    unless op.validAt w do
      fail s!"C backend: function {fc.fname}: {op.mnemonic} is not valid at {w}"
    if op.isComparison then
      let x ← opnd fc w a "left operand"
      let y ← opnd fc w b "right operand"
      let l ← localOf fc dst
      match l.ty with
      | .bv dw =>
        let e ← match LaneBound.find? fc.laneReds op a b with
          | some (r, t) => do
            let call := s!"{VecPrim.laneBoundName r.isMax r.lanes}({← plain fc (.local r.vector)}, {t.bound}u)"
            pure (if t.negate then s!"!{call}" else call)
          | none => pure (if op.isSigned then s!"({sTy w}){x} {cmpOp op} ({sTy w}){y}"
              else s!"{x} {cmpOp op} {y}")
        emit s!"{ind}{lname l} = {if dw == .w1 then e else s!"({wTy dw})({e})"};"
      | _ => fail s!"C backend: function {fc.fname}: comparison into a pointer or vector"
    else
      let d ← expectDst fc dst (.bv w) op.mnemonic
      emit s!"{ind}{d} = {← binExpr fc op w a b};"
  | .not dst w a => do
    let d ← expectDst fc dst (.bv w) "not"
    let x ← opnd fc w a
    let e := match w with
      | .w1 => s!"!{x}"
      | .w8 | .w16 => wrapTo w s!"~{x}"
      | _ => s!"~{x}"
    emit s!"{ind}{d} = {e};"
  | .zext dst fromW toW a => do
    unless fromW.bits ≤ toW.bits do
      fail s!"C backend: function {fc.fname}: zext from {fromW} to narrower {toW}"
    let d ← expectDst fc dst (.bv toW) "zext"
    let t ← opndTy fc a
    unless t == .bv fromW do
      fail s!"C backend: function {fc.fname}: zext operand has type {t}, expected {VTy.bv fromW}"
    emit s!"{ind}{d} = ({wTy toW}){← plain fc a};"
  | .trunc dst fromW toW a => do
    unless toW.bits ≤ fromW.bits do
      fail s!"C backend: function {fc.fname}: trunc from {fromW} to wider {toW}"
    let d ← expectDst fc dst (.bv toW) "trunc"
    let t ← opndTy fc a
    unless t == .bv fromW do
      fail s!"C backend: function {fc.fname}: trunc operand has type {t}, expected {VTy.bv fromW}"
    let x ← plain fc a
    let e := if toW == .w1 then s!"(bool)({x} & 1u)" else s!"({wTy toW}){x}"
    emit s!"{ind}{d} = {e};"
  | .sext dst fromW toW a => do
    unless fromW.bits ≤ toW.bits && fromW != .w1 do
      fail s!"C backend: function {fc.fname}: sext from {fromW} to {toW}"
    let d ← expectDst fc dst (.bv toW) "sext"
    let t ← opndTy fc a
    unless t == .bv fromW do
      fail s!"C backend: function {fc.fname}: sext operand has type {t}, expected {VTy.bv fromW}"
    if fc.wasm && toW == .w128 then
      fail s!"C backend: function {fc.fname}: sext to i128 is not legal on wasm32"
    emit s!"{ind}{d} = ({wTy toW})({sTy toW})({sTy fromW}){← plain fc a};"
  | .select dst ty c a b => do
    let d ← expectDst fc dst ty "select" (fltOk := true)
    let ta ← opndTy fc a; let tb ← opndTy fc b
    unless ta == ty && tb == ty do
      fail s!"C backend: function {fc.fname}: select operands have types {ta}, {tb}, expected {ty}"
    match fc.flt.get? dst with
    | some w => emit s!"{ind}{d} = {← cond fc c} ? {← fltOpnd fc w a} : {← fltOpnd fc w b};"
    | none => emit s!"{ind}{d} = {← cond fc c} ? {← plain fc a} : {← plain fc b};"
  | .mov dst src => do
    let l ← localOf fc dst
    let t ← opndTy fc src
    unless t == l.ty do
      fail s!"C backend: function {fc.fname}: mov of {t} into {lname l} : {l.ty}"
    -- `x = x` (a source self-assignment the optimizer keeps) changes nothing and is a
    -- `-Wself-assign` warning, which optimized C must not have: print nothing
    unless src == .local dst do
      match fc.flt.get? dst with
      | some w => emit s!"{ind}{lname l} = {← fltOpnd fc w src};"
      | none => emit s!"{ind}{lname l} = {← plain fc src};"
  | .alloca dst size align => do
    let d ← expectDst fc dst .ptr "alloca"
    let st ← get
    let buf := s!"clv_stack{st.nStack}"
    let al := nextPow2 (max align 1)
    set { st with nStack := st.nStack + 1,
                  stackDecl := st.stackDecl.push s!"  _Alignas({al}) uint8_t {buf}[{max size 1}];" }
    if size > 0 then
      let fn := if fc.freestanding then
          (if size ≤ 128 then "clv_memset_fixed" else "clv_memset")
        else "__builtin_memset"
      emit s!"{ind}{fn}({buf}, 0, {size});"
    emit s!"{ind}{d} = {buf};"
  | .dataAddr dst seg => do
    let d ← expectDst fc dst .ptr "dataAddr"
    match mc.datas.get? seg with
    | some n => emit s!"{ind}{d} = (uint8_t *){n};"
    | none => fail s!"C backend: function {fc.fname}: unknown data segment {seg}"
  | .addr dst a => do
    let d ← expectDst fc dst .ptr "addr"
    emit s!"{ind}{d} = {← addrExpr fc a};"
  | .load dst w a => do
    let l ← localOf fc dst
    match l.ty with
    | .bv dw =>
      unless w.bits ≤ dw.bits do
        fail s!"C backend: function {fc.fname}: load {w} into narrower {lname l} : {l.ty}"
      match fc.flt.get? dst with
      | some fw => emit s!"{ind}{lname l} = clv_f{fw.bits}(clv_ld{w.bits}({← addrExpr fc a}));"
      | none => emit s!"{ind}{lname l} = clv_ld{w.bits}({← addrExpr fc a});"
    | .ptr =>
      -- a pointer slot of a `par for` context block (IR.lean, *Typing rules*)
      unless w == .w64 do
        fail s!"C backend: function {fc.fname}: load {w} into pointer {lname l}"
      emit s!"{ind}{lname l} = (uint8_t *)(__UINTPTR_TYPE__)clv_ld64({← addrExpr fc a});"
    | _ => fail s!"C backend: function {fc.fname}: load into vector {lname l}"
  | .store w a v => do
    match ← opndTy fc v with
    | .bv vw =>
      unless w.bits ≤ vw.bits do
        fail s!"C backend: function {fc.fname}: store {w} of narrower value {VTy.bv vw}"
      let x ← plain fc v
      let x := if w == .w1 && vw != .w1 then s!"(bool)({x} & 1u)" else x
      emit s!"{ind}clv_st{w.bits}({← addrExpr fc a}, {x});"
    | .ptr =>
      unless w == .w64 do
        fail s!"C backend: function {fc.fname}: store {w} of a pointer"
      emit s!"{ind}clv_st64({← addrExpr fc a}, (uint64_t)(__UINTPTR_TYPE__)({← plain fc v}));"
    | _ => fail s!"C backend: function {fc.fname}: store of a vector"
  | .memcpy dst src size => do
    let d ← addrExpr fc dst
    let s ← addrExpr fc src
    let fn := if fc.freestanding then
        (if size ≤ 128 then "clv_memmove_fixed" else "clv_memmove")
      else "__builtin_memmove"
    if size > 0 then emit s!"{ind}{fn}({d}, {s}, {size});"
  | .memset dst byte size => do
    unless byte < 256 do fail s!"C backend: function {fc.fname}: memset byte {byte} > 255"
    let d ← addrExpr fc dst
    let fn := if fc.freestanding then
        (if size ≤ 128 then "clv_memset_fixed" else "clv_memset")
      else "__builtin_memset"
    if size > 0 then emit s!"{ind}{fn}({d}, {byte}, {size});"
  | .prim dsts p args => do
    let sig := p.flowSig
    unless sig.params.length == args.length && sig.results.length == dsts.length do
      fail s!"C backend: function {fc.fname}: primitive {p.name}: wrong number of operands"
    -- the wasm32 dialect sees relaxed widths (a Bool is a uint32_t), so only the native
    -- dialect checks the exact signature
    unless fc.wasm do
      for (a, t) in args.zip sig.params do
        let ta ← opndTy fc a
        unless ta == t do
          fail s!"C backend: function {fc.fname}: primitive {p.name}: argument of type {ta}, expected {t}"
      for (d, t) in dsts.zip sig.results do
        let _ ← expectDst fc d t s!"primitive {p.name}" (fltOk := true)
    let ds ← dsts.mapM fun d => do pure (lname (← localOf fc d))
    -- a float local (`FCtx.flt`) is passed as the C float it is where the primitive reads
    -- a float of its width, and anywhere else as its bits (`plain`)
    let fltAt (k : Nat) (o : Operand) : Bool := match p, o with
      | .float fp, .local id => (fc.flt.get? id).isSome && fp.cFloatArg k == fc.flt.get? id
      | _, _ => false
    let as_ ← (args.zipIdx).mapM fun (o, k) => match o with
      | .local id => do
        if fltAt k o then return lname (← localOf fc id) else plain fc o
      | _ => plain fc o
    let fltDst ← match dsts.filterMap fc.flt.get? with
      | [] => pure false
      | [w] => match p with
        | .float fp =>
          if dsts.length == 1 && fp.cFloatResult == some w then pure true
          else fail s!"C backend: function {fc.fname}: primitive {p.name} writes the float local {dsts} as bits"
        | _ => fail s!"C backend: function {fc.fname}: primitive {p.name} writes the float local {dsts} as bits"
      | _ => fail s!"C backend: function {fc.fname}: primitive {p.name} writes several float locals"
    let out := match p with
      | .float fp => fp.emitC fc.wasm ds as_ fltDst ((args.zipIdx).map fun (o, k) => fltAt k o)
      | .vec (.reduce .mask .w8 n) =>
        let known := args.any fun | .local v => fc.laneMasks.contains v | _ => false
        if known && VecPrim.hasKnownMask n then
          .ok [s!"{ds.head!} = {VecPrim.knownMaskName n}({as_.head!});"]
        else p.emitC fc.wasm ds as_
      -- its comparisons are lane tests of the vector: maybe nothing reads the value
      | .vec (.reduce _ .w8 _) => do
        let ls ← p.emitC fc.wasm ds as_
        pure (if dsts.any fc.laneReds.contains then ls ++ [s!"(void){ds.head!};"] else ls)
      | _ => p.emitC fc.wasm ds as_
    match out with
    | .ok lines => lines.forM fun l => emit s!"{ind}{l}"
    | .error e => fail e
  | .vload dst lane n a => do
    let d ← expectDst fc dst (.vec lane n) "vload"
    let fn := if fc.freestanding then "clv_memcpy_fixed" else "__builtin_memcpy"
    emit s!"{ind}{fn}(&{d}, {← addrExpr fc a}, {n * lane.bytes});"
  | .vstore lane n a v => do
    let t ← opndTy fc v
    unless t == .vec lane n do
      fail s!"C backend: function {fc.fname}: vstore of {t}, expected {VTy.vec lane n}"
    let fn := if fc.freestanding then "clv_memcpy_fixed" else "__builtin_memcpy"
    emit s!"{ind}{fn}({← addrExpr fc a}, &{← plain fc v}, {n * lane.bytes});"
  | .assume c origin => do
    emit s!"{ind}CLV_ASSUME({← cond fc c}); /* {commentSafe origin} */"
  | .par callee ctx count => do
    if fc.freestanding then
      fail s!"C backend (--freestanding): function {fc.fname}: `par for` is forbidden in freestanding mode"
    let some (cname, f) := mc.funcs.get? callee
      | fail s!"C backend: function {fc.fname}: par over unknown function {callee}"
    unless f.paramTys == [.ptr, .bv .w64, .bv .w64] && f.results.isEmpty do
      fail s!"C backend: function {fc.fname}: par thunk {callee} must take (ptr, i64, i64)"
    let cx ← plain fc ctx
    let n ← plain fc count
    -- wasm has no threads in v1: the thunk runs the whole range
    if fc.wasm then emit s!"{ind}{cname}({cx}, UINT64_C(0), {n});"
    else emit s!"{ind}clv_par_for({n}, {cx}, clv_par_{cname});"
    if fc.trapRet && fc.mayTrap.contains callee then emit s!"{ind}if (CLV_TRAPPED) {zeroReturn fc.results}"
  | .copyBytes dst src n => do
    let d ← addrExpr fc dst
    let s ← addrExpr fc src
    let fn := if fc.freestanding then
        match n with
        | .imm _ k => if k ≤ 64 then "clv_memcpy_fixed" else "clv_memcpy"
        | _ => "clv_memcpy"
      else "__builtin_memcpy"
    emit s!"{ind}\{ size_t clv_n = (size_t){← plain fc n}; if (clv_n > 0) {fn}({d}, {s}, clv_n); }"
  | .fillBytes dst byte n => do
    let d ← addrExpr fc dst
    let fn := if fc.freestanding then
        match n with
        | .imm _ k => if k ≤ 128 then "clv_memset_fixed" else "clv_memset"
        | _ => "clv_memset"
      else "__builtin_memset"
    emit s!"{ind}\{ size_t clv_n = (size_t){← plain fc n}; if (clv_n > 0) {fn}({d}, (uint8_t){← plain fc byte}, clv_n); }"
  | .halloc dst size al => do
    if fc.freestanding then
      fail s!"C backend (--freestanding): function {fc.fname}: heap allocation is forbidden in freestanding mode"
    let d ← expectDst fc dst .ptr "halloc"
    emit s!"{ind}{d} = clv_halloc((uint64_t){← plain fc size}, {al}u);"
    if fc.trapRet then emit s!"{ind}if (CLV_TRAPPED) {zeroReturn fc.results}"
  | .hfree p => do
    if fc.freestanding then
      fail s!"C backend (--freestanding): function {fc.fname}: heap free is forbidden in freestanding mode"
    emit s!"{ind}clv_hfree({← plain fc p});"
  | .hrealloc dst p size => do
    if fc.freestanding then
      fail s!"C backend (--freestanding): function {fc.fname}: heap reallocation is forbidden in freestanding mode"
    let d ← expectDst fc dst .ptr "hrealloc"
    let q ← match p with
      | some p => plain fc p
      | none => pure "(uint8_t *)0"
    emit s!"{ind}{d} = clv_hrealloc({q}, (uint64_t){← plain fc size});"
    if fc.trapRet then emit s!"{ind}if (CLV_TRAPPED) {zeroReturn fc.results}"
  | .arenaEnter dst => do
    if fc.freestanding then
      fail s!"C backend (--freestanding): function {fc.fname}: arenas are forbidden in freestanding mode"
    let d ← expectDst fc dst (.bv .w32) "arenaEnter"
    emit s!"{ind}{d} = clv_arena_enter();"
  | .arenaExit a => do
    if fc.freestanding then
      fail s!"C backend (--freestanding): function {fc.fname}: arenas are forbidden in freestanding mode"
    emit s!"{ind}clv_arena_exit((uint32_t){← plain fc a});"
  | .call kind dsts callee args => do
    let (cname, ps, rs) ← match kind with
      | .direct => match mc.funcs.get? callee with
        | some (n, f) => pure (n, f.paramTys, f.results)
        | none => fail s!"C backend: function {fc.fname}: call to unknown function {callee}"
      | .extern => match mc.imports.get? callee with
        | some (n, im) => pure (n, im.params, im.results)
        | none => fail s!"C backend: function {fc.fname}: call to unknown import {callee}"
    -- a variadic import (native C): the arguments after the fixed ones promoted explicitly
    let variadic := if kind == .extern && !mc.wasm then
        (mc.imports.get? callee).bind fun (_, im) => im.fixed.map (·, im.varSigned)
      else none
    let as_ ← callArgs fc callee ps args variadic
    unless dsts.length == rs.length do
      fail s!"C backend: function {fc.fname}: call to {callee} binds {dsts.length} results, it returns {rs.length}"
    let ds ← (dsts.zip rs).mapM fun (d, r) =>
      expectDst fc d r s!"call to {callee}" (fltOk := dsts.length == 1)
    -- from a function with a stack check to another one: pass the thread's limit on
    let (cname, as_) := if fc.guarded && kind == .direct && mc.guarded.contains callee then
        (guardName cname, if as_.isEmpty then "clv_sl" else as_ ++ ", clv_sl")
      else (cname, as_)
    match ds with
    | [] => emit s!"{ind}{cname}({as_});"
    | [d] => match dsts.head?.bind fc.flt.get? with
      | some w => emit s!"{ind}{d} = clv_f{w.bits}({cname}({as_}));"
      | none => emit s!"{ind}{d} = {cname}({as_});"
    | ds =>
      emit s!"{ind}\{ {retTyName rs} clv_r = {cname}({as_});"
      for (d, k) in ds.zipIdx do
        emit s!"{ind}  {d} = clv_r.r{k};"
      emit s!"{ind}}"
    if fc.trapRet && kind == .direct && fc.mayTrap.contains callee then
      emit s!"{ind}if (CLV_TRAPPED) {zeroReturn fc.results}"
  | .trap r _ =>
    if fc.freestanding then
      fail s!"C backend (--freestanding): function {fc.fname} has a remaining trap ({r})"
    else if fc.trapRet then emit s!"{ind}\{ clv_trap_set({r.status}u); {zeroReturn fc.results} } /* {r} */"
    else emit s!"{ind}__builtin_trap(); /* {r} */"
  | .block lab body => do
    let some cl := fc.labels.get? lab
      | fail s!"C backend: internal error (label {lab})"
    -- `-g` (SPEC-v3 §6.6): a statement of the Clever source starts here (`spreadLines`)
    let saved := (← get).dbgLine
    let line? : Option Nat := if mc.debugFile.isSome && lab.startsWith "line$" then
        ((lab.drop 5).toString.splitOn "$").head?.bind (·.toNat?) else none
    if let (some file, some n) := (mc.debugFile, line?) then
      modify fun s => { s with dbgLine := some n }
      emit s!"#line {n} \"{escapeLineFile file}\""
    emit s!"{ind}\{ /* block {commentSafe lab} */"
    insts mc fc (ind ++ "  ") (lab :: encl) body
    emit s!"{ind}}"
    if let (some file, some _) := (mc.debugFile, line?) then
      modify fun s => { s with dbgLine := saved }
      emit (match saved with
        | some k => s!"#line {k} \"{escapeLineFile file}\""
        | none => lineResetMarker)
    if fc.used.contains lab then emit s!"{ind}{cl}:;"
  | .loop lab body => do
    let some cl := fc.labels.get? lab
      | fail s!"C backend: internal error (label {lab})"
    if fc.used.contains lab then emit s!"{ind}{cl}:; /* loop {commentSafe lab} */"
    else emit s!"{ind}/* loop {commentSafe lab} (no back edge) */"
    emit s!"{ind}\{"
    insts mc fc (ind ++ "  ") (lab :: encl) body
    emit s!"{ind}}"
  | .ite c t e => do
    if mc.count.isSome then
      -- atomic: guards inside `par for` bodies run on several threads
      for k in guardSites t ++ guardSites e do
        emit s!"{ind}__atomic_fetch_add(&clv_cnt[{k}], 1, __ATOMIC_RELAXED);"
    emit s!"{ind}if ({← iteCond fc c t e}) \{"
    insts mc fc (ind ++ "  ") encl t
    if e.isEmpty then emit s!"{ind}}"
    else
      emit s!"{ind}} else \{"
      insts mc fc (ind ++ "  ") encl e
      emit s!"{ind}}"
  | .switch c w as d => do
    if mc.count.isSome then
      for k in as.flatMap (guardSites ·.2) ++ guardSites d do
        emit s!"{ind}__atomic_fetch_add(&clv_cnt[{k}], 1, __ATOMIC_RELAXED);"
    let sc ← opnd fc w c "switch scrutinee"
    -- a key already taken by an earlier arm never reaches a later one (`Inst.pick`), and an
    -- arm with no keys is never taken: neither is printed
    let mut seen : Std.HashSet Nat := {}
    let mut arms : Array (List Nat × List Inst) := #[]
    for (ks, b) in as do
      let ks := (ks.filter fun k => k < 2 ^ w.bits).eraseDups.filter (!seen.contains ·)
      seen := ks.foldl (·.insert ·) seen
      unless ks.isEmpty do arms := arms.push (ks, b)
    if w == .w128 then
      -- C has no portable 128-bit `switch`: a chain of comparisons
      let mut first := true
      for (ks, b) in arms do
        let cnd := " || ".intercalate (ks.map fun k => s!"{sc} == {lit w k}")
        emit s!"{ind}{if first then "" else "} else "}if ({cnd}) \{"
        insts mc fc (ind ++ "  ") encl b
        first := false
      if first then insts mc fc ind encl d
      else
        unless d.isEmpty do
          emit s!"{ind}} else \{"
          insts mc fc (ind ++ "  ") encl d
        emit s!"{ind}}"
    else
      -- `br` is printed as `goto`, so no `break` inside an arm can bind to this `switch`
      emit s!"{ind}switch ({sc}) \{"
      for (ks, b) in arms do
        for k in ks do emit s!"{ind}case {lit w k}:"
        emit s!"{ind}  \{"
        insts mc fc (ind ++ "    ") encl b
        emit s!"{ind}  }"
        emit s!"{ind}  break;"
      emit s!"{ind}default:"
      emit s!"{ind}  \{"
      insts mc fc (ind ++ "    ") encl d
      emit s!"{ind}  }"
      emit s!"{ind}  break;"
      emit s!"{ind}}"
  | .br lab => do
    unless encl.contains lab do
      fail s!"C backend: function {fc.fname}: br to {lab}, which is not an enclosing block/loop"
    emit s!"{ind}goto {fc.labels.getD lab "?"};"
  | .brIf c lab => do
    unless encl.contains lab do
      fail s!"C backend: function {fc.fname}: br_if to {lab}, which is not an enclosing block/loop"
    emit s!"{ind}if ({← branchCond fc c}) goto {fc.labels.getD lab "?"};"
  | .ret vals => do
    unless vals.length == fc.results.length do
      fail s!"C backend: function {fc.fname}: ret with {vals.length} values, function returns {fc.results.length}"
    let mut vs : List String := []
    for (v, t) in vals.zip fc.results do
      let vt ← opndTy fc v
      unless vt == t do
        fail s!"C backend: function {fc.fname}: ret value of type {vt}, expected {t}"
      vs := vs ++ [← plain fc v]
    match vs with
    | [] => emit s!"{ind}return;"
    | [v] => emit s!"{ind}return {v};"
    | many => emit s!"{ind}return ({retTyName fc.results})\{ {", ".intercalate many} };"
end

/-! ## Functions and module -/

/-- All labels defined (in order) and all labels branched to. -/
partial def collectLabels : List Inst → List String × List String
  | [] => ([], [])
  | i :: is =>
    let (d, u) := collectLabels is
    let (d', u') := match i with
      | .block l b | .loop l b => let (d, u) := collectLabels b; (l :: d, u)
      | .ite _ t e => let (d1, u1) := collectLabels t; let (d2, u2) := collectLabels e
                      (d1 ++ d2, u1 ++ u2)
      | .switch _ _ as d => collectLabels (as.flatMap (·.2) ++ d)
      | .br l | .brIf _ l => ([], [l])
      | _ => ([], [])
    (d' ++ d, u' ++ u)

def opLocals : Operand → List LocalId
  | .local id => [id]
  | .imm .. => []

def addrLocals (a : Addr) : List LocalId :=
  opLocals a.base ++ (a.index.map opLocals).getD []

/-- (locals read, locals written) by a list of instructions. -/
partial def usesDefs : List Inst → List LocalId × List LocalId
  | [] => ([], [])
  | i :: is =>
    let (r, w) := usesDefs is
    let (r', w') : List LocalId × List LocalId := match i with
      | .bin d _ _ a b => (opLocals a ++ opLocals b, [d])
      | .not d _ a | .zext d _ _ a | .trunc d _ _ a | .sext d _ _ a => (opLocals a, [d])
      | .select d _ c a b => (opLocals c ++ opLocals a ++ opLocals b, [d])
      | .mov d s => (opLocals s, [d])
      | .alloca d _ _ | .dataAddr d _ => ([], [d])
      | .addr d a | .load d _ a => (addrLocals a, [d])
      | .store _ a v => (addrLocals a ++ opLocals v, [])
      | .memcpy d s _ => (addrLocals d ++ addrLocals s, [])
      | .memset d _ _ => (addrLocals d, [])
      | .prim ds _ as_ => (as_.flatMap opLocals, ds)
      | .vload d _ _ a => (addrLocals a, [d])
      | .vstore _ _ a v => (addrLocals a ++ opLocals v, [])
      | .assume c _ => (opLocals c, [])
      | .par _ c n => (opLocals c ++ opLocals n, [])
      | .copyBytes d s n => (addrLocals d ++ addrLocals s ++ opLocals n, [])
      | .fillBytes d b n => (addrLocals d ++ opLocals b ++ opLocals n, [])
      | .halloc d n _ => (opLocals n, [d])
      | .hfree p | .arenaExit p => (opLocals p, [])
      | .arenaEnter d => ([], [d])
      | .hrealloc d p n => ((p.map opLocals).getD [] ++ opLocals n, [d])
      | .call _ ds _ as_ => (as_.flatMap opLocals, ds)
      | .block _ b | .loop _ b => usesDefs b
      | .ite c t e => let (r1, w1) := usesDefs t; let (r2, w2) := usesDefs e
                      (opLocals c ++ r1 ++ r2, w1 ++ w2)
      | .switch c _ as d => let (r1, w1) := usesDefs (as.flatMap (·.2) ++ d)
                      (opLocals c ++ r1, w1)
      | .brIf c _ => (opLocals c, [])
      | .ret vs => (vs.flatMap opLocals, [])
      | .trap .. | .br _ => ([], [])
    (r' ++ r, w' ++ w)

/-- The locals of `f` printed as a C float (`float`/`double`) instead of their bits
(`FCtx.flt`), with their width. Floats live in `uint32_t`/`uint64_t` locals and every float
operation converts with `clv_f32`/`clv_b32`; clang then keeps a value that is only ever a
float, such as the running minimum of a search, in integer registers, selects it there and
moves it between register files (a sphere raytracer was 1.16x C, 0.96x with this). A local
qualifies when it is a 32- or 64-bit bitvector, not a parameter, every write to it is a float
result of its width (`FloatPrim.cFloatResult`), a `mov`, a `select`, a `load` or the single
result of a call, and every
read is a float argument of its width (`FloatPrim.cFloatArg`) or the source of a `mov` or
`select` into another qualifying local of the same width: the greatest such set. Writes
from bits go through `clv_f32`/`clv_f64`, so only the C type of the local changes, never a
value. -/
partial def floatLocals (f : Func) : Std.HashMap LocalId W := Id.run do
  -- reads: (local, how): `some w` a float argument of width `w`, `none` anything else;
  -- copies: (source, destination) of `mov`/`select`
  let rec walk (xs : List Inst) (acc : Array (LocalId × Option W) × Array (LocalId × LocalId) × List LocalId) :
      Array (LocalId × Option W) × Array (LocalId × LocalId) × List LocalId :=
    xs.foldl (fun (rd, cp, bad) i =>
      let other (ls : List LocalId) (rd : Array (LocalId × Option W)) := ls.foldl (fun r l => r.push (l, none)) rd
      match i with
      | .block _ b | .loop _ b => walk b (rd, cp, bad)
      | .ite c t e => walk e (walk t (other (opLocals c) rd, cp, bad))
      | .switch c _ as d => walk (as.flatMap (·.2) ++ d) (other (opLocals c) rd, cp, bad)
      | .mov d src =>
        match src with
        | .local x => (rd, cp.push (x, d), bad)
        | _ => (rd, cp, bad)
      | .select d _ c a b =>
        let cp := [a, b].foldl (fun cp o => match o with | .local x => cp.push (x, d) | _ => cp) cp
        (other (opLocals c) rd, cp, bad)
      | .load d w _ =>
        let (r, _) := usesDefs [i]
        (other r rd, cp, if w == .w32 || w == .w64 then bad else d :: bad)
      | .prim ds p as_ =>
        let rd := (as_.zipIdx).foldl (fun rd (o, k) => match o with
          | .local x => rd.push (x, match p with | .float fp => fp.cFloatArg k | _ => none)
          | _ => rd) rd
        let bad := match p, ds with
          | .float fp, [d] => if fp.cFloatResult.isSome then bad else d :: bad
          | _, _ => ds ++ bad
        (rd, cp, bad)
      -- a call's single result is written as bits and converted (`clv_f32`/`clv_f64`)
      | .call _ [_] _ as_ => (other (as_.flatMap opLocals) rd, cp, bad)
      | _ =>
        let (r, w) := usesDefs [i]
        (other r rd, cp, w ++ bad)) acc
  let (reads, copies, bad) := walk f.body (#[], #[], f.params)
  let width (l : Local) : Option W := match l.ty with
    | .bv .w32 => some .w32 | .bv .w64 => some .w64 | _ => none
  -- float results of the wrong width disqualify their destination
  let rec resW (xs : List Inst) (acc : List LocalId) : List LocalId :=
    xs.foldl (fun acc i => match i with
      | .block _ b | .loop _ b => resW b acc
      | .ite _ t e => resW e (resW t acc)
      | .switch _ _ as d => resW (as.flatMap (·.2) ++ d) acc
      | .prim [d] (.float fp) _ =>
        if (f.findLocal? d).bind width == fp.cFloatResult then acc else d :: acc
      | _ => acc) acc
  let bad := (resW f.body bad).foldl (·.insert ·) ({} : Std.HashSet LocalId)
  let mut cand : Std.HashMap LocalId W := {}
  for l in f.locals do
    if let some w := width l then
      unless bad.contains l.id do cand := cand.insert l.id w
  -- a local that is never read stays as it is (`usesDefs` declares it)
  let used : Std.HashMap LocalId Unit := reads.foldl (fun m (x, _) => m.insert x ()) {}
  let used := copies.foldl (fun m (x, _) => m.insert x ()) used
  cand := cand.filter fun id _ => used.contains id
  let mut changed := true
  while changed do
    changed := false
    for (x, how) in reads do
      if let some w := cand.get? x then
        unless how == some w do
          cand := cand.erase x; changed := true
    for (x, d) in copies do
      if let some w := cand.get? x then
        unless cand.get? d == some w do
          cand := cand.erase x; changed := true
  return cand

/-- May control fall off the end of this instruction list? (Conservative: `true` unless the
last instruction is `ret` / `trap` / `br`, or an `ite` whose arms both exit.) -/
partial def mayFallOff (is : List Inst) : Bool :=
  match is.getLast? with
  | some (.ret _) | some (.trap ..) | some (.br _) => false
  | some (.ite _ t e) => mayFallOff t || mayFallOff e
  | some (.switch _ _ as d) => as.any (mayFallOff ·.2) || mayFallOff d
  | _ => true

/-- The pointer parameters of `f` printed without `restrict`: `Func.aliased`, and one the body
assigns (`TailCall.loops`): it may be given another parameter's value, which C allows
between two `restrict` pointers of one scope in no case. -/
def aliasedParams (f : Func) : List LocalId :=
  let isPtr (id : LocalId) : Bool := (f.findLocal? id).any (·.ty == .ptr)
  let ptrs := f.params.filter isPtr
  if ptrs.all f.aliased.contains then ptrs else
  -- only `TailCall.loops` assigns parameters
  let written := if f.musttail then (usesDefs f.body).2 else []
  ptrs.filter fun id => f.aliased.contains id || written.contains id

/-- The `__attribute__`s of `@cold` and `@inline(always)` (SPEC-v3 §6.13), after `unused`. -/
def layoutAttrs (f : Func) : List String :=
  (if f.cold then ["cold", "noinline"] else []) ++ (if f.alwaysInline then ["always_inline"] else [])

/-- `@preserve_none` (SPEC-v3 §6.13): clang's calling convention that saves no register
(clang 19 on x86-64 and AArch64), nothing where the compiler lacks it; `-DCLV_PRESERVE_NONE=`
turns it off. Printed when a function of a native unit has it. -/
def preserveNonePrelude : List String :=
  ["#if !defined(CLV_PRESERVE_NONE) && defined(__has_attribute)",
   "#if __has_attribute(preserve_none)",
   "#define CLV_PRESERVE_NONE __attribute__((preserve_none))",
   "#endif",
   "#endif",
   "#if !defined(CLV_PRESERVE_NONE)",
   "#define CLV_PRESERVE_NONE",
   "#endif"]

/-- C prototype of a function. -/
def signature (cname : String) (f : Func) (locals : Std.HashMap LocalId Local)
    (extra : List String := []) : Except String String := do
  let aliased := aliasedParams f
  let ps ← f.params.mapM fun id => match locals.get? id with
    | some l => .ok (declareParam l.ty (lname l) (f.readOnly.contains id) (aliased.contains id))
    | none => .error s!"C backend: function {f.name}: parameter {id} is not a declared local"
  let ps := ps ++ extra
  let ps := if ps.isEmpty then "void" else ", ".intercalate ps
  -- `@preserve_none` (SPEC-v3 §6.13) on every declaration of the function: a calling
  -- convention, so prototype and definition must agree (`preserveNonePrelude`)
  let cc := if f.preserveNone then "CLV_PRESERVE_NONE " else ""
  return s!"{cc}{retTyName f.results} {cname}({ps})"

/-- The C prototype of the body of a function with a stack check (module doc). -/
def guardSignature (cname : String) (f : Func) (locals : Std.HashMap LocalId Local) :
    Except String String := do
  let sig ← signature (guardName cname) f locals ["__UINTPTR_TYPE__ clv_sl"]
  -- A musttail edge within the recursive group calls the guarded body directly.
  -- The ordinary entry point and runtime callbacks still use the C ABI.
  return (if f.musttail then "CLV_TAIL_CC " else "") ++ sig

/-- The pointer locals of `f` written only by `dataAddr`, with the smallest alignment of the
segments they get (see `FCtx.aligned`). A local with any other write is left out. -/
partial def dataAligned (mc : MCtx) (f : Func) : Std.HashMap LocalId Nat := Id.run do
  let rec go (xs : List Inst) (acc : Std.HashMap LocalId Nat × List LocalId) :
      Std.HashMap LocalId Nat × List LocalId :=
    xs.foldl (fun (m, bad) i => match i with
      | .dataAddr d seg =>
        let al := (mc.dataAlign.get? seg).getD 1
        (m.insert d (min al ((m.get? d).getD al)), bad)
      | .block _ b | .loop _ b => go b (m, bad)
      | .ite _ t e => go e (go t (m, bad))
      | .switch _ _ as d => go (as.flatMap (·.2) ++ d) (m, bad)
      | .bin d .. | .not d .. | .zext d .. | .sext d .. | .trunc d .. | .select d ..
      | .mov d .. | .alloca d .. | .addr d .. | .load d .. | .vload d .. => (m, d :: bad)
      | .call _ ds .. | .prim ds .. => (m, ds ++ bad)
      | _ => (m, bad)) acc
  let (m, bad) := go f.body ({}, f.params)
  return bad.foldl (fun m d => m.erase d) m

def emitFunc (mc : MCtx) (cname : String) (f : Func) : Except String (List String) := do
  -- `@musttail`: each call into the recursive group followed by its `ret`. Front end errors
  -- (`Driver.checkMusttail`) come first; a build that lost a tail position is an error, never
  -- an ordinary call. wasm has no tail calls: there they stay calls.
  let (f, tailCalls) ← if f.musttail && !mc.wasm then
      let m : Flow.Module := { funcs := mc.funcList }
      match Flow.TailCall.normalize m f with
      | .ok f' => pure (f', Flow.TailCall.group m f)
      | .error bs => throw s!"C backend: `@musttail` function {f.name}: {"; ".intercalate (bs.map fun b => s!"the call of {b.callee} is not a tail call in this build: {b.why}")}"
    else pure (f, [])
  let mut locals : Std.HashMap LocalId Local := {}
  for l in f.locals do
    if locals.contains l.id then throw s!"C backend: function {f.name}: duplicate local id {l.id}"
    locals := locals.insert l.id l
  for p in f.params do
    unless locals.contains p do
      throw s!"C backend: function {f.name}: parameter {p} is not a declared local"
  if f.params.eraseDups.length != f.params.length then
    throw s!"C backend: function {f.name}: duplicate parameter"
  if f.sret then
    match f.params.head?.bind locals.get?, f.results with
    | some l, [] =>
      if l.ty != .ptr then throw s!"C backend: function {f.name}: sret parameter is not a pointer"
    | _, _ =>
      throw s!"C backend: function {f.name}: sret function needs a pointer first parameter and no results"
  let (defs, uses) := collectLabels f.body
  let mut labels : Std.HashMap String String := {}
  for (l, k) in defs.zipIdx do
    if labels.contains l then throw s!"C backend: function {f.name}: duplicate label {l}"
    labels := labels.insert l s!"L{k}_{sanitize l}"
  let used : Std.HashMap String Unit := uses.foldl (fun m l => m.insert l ()) {}
  let fc : FCtx := { fname := f.name, locals, results := f.results, labels, used, wasm := mc.wasm,
                     freestanding := mc.freestanding,
                     readOnly := f.readOnly, trapRet := mc.trapRet, mayTrap := mc.mayTrap,
                     guarded := mc.guarded.contains f.name,
                     wasmStackCheck := mc.wasmStackCheck.contains f.name,
                     aligned := dataAligned mc f, tailCalls,
                     flt := if mc.wasm then {} else floatLocals f,
                     laneReds := if mc.wasm then {} else
                       LaneBound.reductions (fun id => (locals.get? id).any (!·.mutable)) f.body,
                     laneMasks := if mc.wasm then {} else
                       LaneBound.maskVectors (fun id => (locals.get? id).any (!·.mutable)) f.body }
  let body : M Unit := do
    if let some k := mc.count.bind (·.get? f.name) then emit s!"  __atomic_fetch_add(&clv_fcnt[{k}], 1, __ATOMIC_RELAXED);"
    insts mc fc "  " [] f.body
    if !f.results.isEmpty && mayFallOff f.body then
      if fc.freestanding then
        emit "  __builtin_unreachable(); /* unreachable: fell off the end */"
      else
        emit "  __builtin_trap(); /* unreachable: fell off the end */"
  let ((), st) ← body.run {}
  let sig0 ← if fc.guarded then guardSignature cname f locals else signature cname f locals
  let hwA := hwAttr mc.hw f.name
  let sig := (if mc.freestanding then "CLV_FREESTANDING_FN " else "") ++ hwA ++ sig0
  let (reads, writes) := usesDefs f.body
  let readSet : Std.HashMap LocalId Unit := reads.foldl (fun m i => m.insert i ()) {}
  let writeSet : Std.HashMap LocalId Unit := writes.foldl (fun m i => m.insert i ()) {}
  let mut declared : Std.HashMap LocalId Unit := f.params.foldl (fun m i => m.insert i ()) {}
  let mut decls : Array String := #[]
  let mut voids : Array String := #[]
  for l in f.locals do
    if declared.contains l.id then continue
    if readSet.contains l.id || writeSet.contains l.id then
      declared := declared.insert l.id ()
      let ty := match fc.flt.get? l.id with
        | some w => if w == W.w32 then "float " ++ lname l else "double " ++ lname l
        | none => declare l.ty (lname l)
      decls := decls.push s!"  {ty} = {if l.ty matches .vec .. then "{0}" else "0"};"
      unless readSet.contains l.id do voids := voids.push s!"  (void){lname l};"
  for p in f.params do
    unless readSet.contains p do
      if let some l := locals.get? p then voids := voids.push s!"  (void){lname l};"
  let hdr := s!"/* Flow function {commentSafe f.name}{if f.sret then " (sret)" else ""} */"
  -- `-g`: the declarations (the prologue) belong to the first statement's line, where a
  -- breakpoint on the function stops
  let entryLine := if mc.debugFile.isSome then (st.out.find? (·.startsWith "#line ")).toList else []
  -- the stack check and the wrapper that passes the limit (module doc, "Stack checks")
  let check := if fc.guarded || fc.wasmStackCheck then
    let cond := if fc.wasmStackCheck then "CLV_WASM_STACK_OOB()" else "CLV_STACK_LOW(clv_sl)"
    let trap := if fc.trapRet then
        s!"\{ clv_trap_set({TrapReason.stackOverflow.status}u); {zeroReturn f.results} }"
      else "__builtin_trap();"
    [s!"  if ({cond}) {trap} /* {TrapReason.stackOverflow} */"]
  else []
  let wrapper ← if !fc.guarded then pure [] else
    let args := (f.params.filterMap fun p => (locals.get? p).map lname) ++ ["clv_stack_limit()"]
    let call := s!"{guardName cname}({", ".intercalate args});"
    pure [hwA ++ (← signature cname f locals) ++ " {", (if f.results.isEmpty then "  " else "  return ") ++ call, "}"]
  -- run-time erasure (`measuredEntries`): the function records how deep the stack went. A
  -- function that is always inlined (`Vec` in its signature, `@inline(always)`) lives in the
  -- frame of a caller that records it; a `musttail` function hands its frame on.
  let isVec (t : VTy) : Bool := t matches .vec ..
  let marked := mc.scrubMarks && !f.alwaysInline && !f.musttail &&
    !(f.results.any isVec || f.paramTys.any isVec) &&
    !(f.hw.any fun n => (Prim.Hw.find? n).any (·.alwaysInline))
  let mark := if marked then ["  CLV_SCRUB_MARK();"] else []
  let reference := entryLine ++ decls.toList ++ st.stackDecl.toList ++ check ++ voids.toList ++ mark ++ st.out.toList
  -- an entry point of a secret computation (SPEC-v1 §9.7): the function is printed under
  -- `secretBodyName`, never inlined, behind a wrapper with its own name that sets the DIT bit,
  -- calls it, erases the stack the call used and restores the DIT bit
  let entry := (mc.scrubFns.get? f.name).isSome || mc.ditFns.contains f.name
  if entry && f.hw.isNone && tailCalls.isEmpty then
    let bname := secretBodyName cname
    -- external, hidden linkage: a static body called once could have its signature rewritten
    -- (clang's argument promotion), which no reader of the object code could follow
    -- a `$hw` copy that is an entry keeps its target attribute on the body, which is what calls
    -- the always-inline intrinsics (§8.6)
    let fsAttr := (if mc.freestanding then "CLV_FREESTANDING_FN " else "") ++ hwA
    let bsig ← signature bname f locals
    let bproto := fsAttr ++ bsig ++ " __attribute__((noinline, visibility(\"hidden\")));"
    let bodyAttr := fsAttr
    let (first, guardWrap) ← if fc.guarded then
        let args := (f.params.filterMap fun p => (locals.get? p).map lname) ++ ["clv_stack_limit()"]
        let call := s!"{guardName cname}({", ".intercalate args});"
        pure ([hdr, sig ++ " {"] ++ reference ++ ["}"],
          [bproto, bodyAttr ++ bsig ++ " {", (if f.results.isEmpty then "  " else "  return ") ++ call, "}"])
      else
        pure ([hdr, bproto, bodyAttr ++ bsig ++ " {"] ++ reference ++ ["}"], [])
    let args := ", ".intercalate (f.params.filterMap fun p => (locals.get? p).map lname)
    let dit := mc.ditFns.contains f.name
    let scrub := (mc.scrubFns.get? f.name).getD 0
    let measured := scrub > 0 && mc.scrubMeasured.contains f.name
    let wsig := (if mc.freestanding then "CLV_FREESTANDING_FN " else "") ++ (← signature cname f locals)
    let wrap := [s!"/* {commentSafe f.name}: entry of a secret computation (SPEC-v1 §9.7) */", wsig ++ " {"] ++
      (if dit then ["  uint64_t clv_dit_s = clv_dit_enter();"] else []) ++
      (if measured then ["  uintptr_t clv_scrub_s = clv_scrub_enter();"] else []) ++
      [if f.results.isEmpty then s!"  {bname}({args});" else s!"  {retTyName f.results} clv_r = {bname}({args});"] ++
      (if measured then [s!"  clv_stack_scrub(CLV_SCRUB_LOW(), {scrub}u);", "  clv_scrub_leave(clv_scrub_s);"]
       else if scrub > 0 then [if mc.scrubMarks then s!"  clv_stack_scrub(0u, {scrub}u);" else s!"  clv_stack_scrub({scrub}u);"]
       else []) ++
      (if dit then ["  clv_dit_leave(clv_dit_s);"] else []) ++
      (if f.results.isEmpty then [] else ["  return clv_r;"]) ++ ["}"]
    return first ++ (if mc.debugFile.isSome then [lineResetMarker] else []) ++ guardWrap ++ wrap ++ [""]
  match f.hw with
  | none => return [hdr, sig ++ " {"] ++ reference ++ ["}"] ++
      (if mc.debugFile.isSome then [lineResetMarker] else []) ++ wrapper ++ [""]
  | some n =>
    -- a GPU intrinsic (Prim/GpuHw.lean): no CPU has the instruction, the body is the code
    if Prim.GpuHw.names.contains n then
      return [hdr, sig ++ " {"] ++ reference ++ ["}", ""]
    -- a hardware intrinsic (SPEC-v1 §8.1): the instruction, and the reference body as the
    -- fallback when the target lacks the feature or `CLEVER_NO_HW` is defined
    let some i := Prim.Hw.find? n
      | throw s!"C backend: function {f.name}: unknown hardware intrinsic `{n}`"
    let ps := f.params.filterMap fun p => (locals.get? p).map lname
    let select := if mc.hw.copies.contains f.name then Prim.Hw.selectRt else Prim.Hw.selectArm
    return [hdr, sig ++ " {"] ++
      select i (·.body ps (retTyName f.results)) reference ++ ["}", ""]

/-- The heap runtime (`runtime/clever_heap.h`, SPEC-v3 §2.4: size-class slabs and calloc
natively, calloc under sanitizers, free lists on wasm32), printed into every unit that allocates, after its limit.
Lake does not track the file: a change to it needs a change here (or a clean build of this
module) to reach the binary (rev 6). -/
def heapRuntime : String := include_str "../../runtime/clever_heap.h"

/-- The arena runtime (`runtime/clever_arena.h`, SPEC-v3 §2.6), printed right before the heap
runtime into a unit whose program has an arena (rev 2). -/
def arenaRuntime : String := include_str "../../runtime/clever_arena.h"

/-- Does the program open an arena? -/
def usesArenas (is : List Inst) : Bool := is.any fun | .arenaEnter .. | .arenaExit .. => true | _ => false

/-- Does the program use the heap runtime (an allocation, a release or an arena)? -/
def usesHeapRt (is : List Inst) : Bool :=
  is.any fun | .halloc .. | .hfree .. | .hrealloc .. | .arenaEnter .. | .arenaExit .. => true | _ => false

/-- `#define CLV_HEAP_ARENAS` and the arena runtime, for a program with arenas. -/
def arenaPrelude (arenas : Bool) : List String :=
  if arenas then ["#define CLV_HEAP_ARENAS 1"] ++ (arenaRuntime.splitOn "\n") else []

def heapPrelude (m : Flow.Module) (arenas : Bool := false) : List String :=
  [s!"#define CLV_HEAP_LIMIT UINT64_C({m.limits.heap})"] ++ arenaPrelude arenas ++
    (heapRuntime.splitOn "\n") ++ [""]

def runtimePrelude : List String := [
  "#include <stdint.h>",
  "#include <stdbool.h>",
  "#include <stddef.h>",
  "",
  "#if !defined(__SIZEOF_INT128__)",
  "#error \"Clever C backend: the C compiler must support unsigned __int128\"",
  "#endif",
  "#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__",
  "#error \"Clever C backend: little-endian target required\"",
  "#endif",
  "",
  "__extension__ typedef unsigned __int128 clv_u128;",
  "__extension__ typedef __int128 clv_i128;",
  "",
  "static inline __attribute__((unused)) bool clv_ld1(const uint8_t *p) { return *p != 0; }",
  "static inline __attribute__((unused)) uint8_t clv_ld8(const uint8_t *p) { return *p; }",
  "static inline __attribute__((unused)) uint16_t clv_ld16(const uint8_t *p) { uint16_t v; __builtin_memcpy(&v, p, 2); return v; }",
  "static inline __attribute__((unused)) uint32_t clv_ld32(const uint8_t *p) { uint32_t v; __builtin_memcpy(&v, p, 4); return v; }",
  "static inline __attribute__((unused)) uint64_t clv_ld64(const uint8_t *p) { uint64_t v; __builtin_memcpy(&v, p, 8); return v; }",
  "static inline __attribute__((unused)) clv_u128 clv_ld128(const uint8_t *p) { clv_u128 v; __builtin_memcpy(&v, p, 16); return v; }",
  "static inline __attribute__((unused)) void clv_st1(uint8_t *p, bool v) { *p = (uint8_t)v; }",
  "static inline __attribute__((unused)) void clv_st8(uint8_t *p, uint8_t v) { *p = v; }",
  "static inline __attribute__((unused)) void clv_st16(uint8_t *p, uint16_t v) { __builtin_memcpy(p, &v, 2); }",
  "static inline __attribute__((unused)) void clv_st32(uint8_t *p, uint32_t v) { __builtin_memcpy(p, &v, 4); }",
  "static inline __attribute__((unused)) void clv_st64(uint8_t *p, uint64_t v) { __builtin_memcpy(p, &v, 8); }",
  "static inline __attribute__((unused)) void clv_st128(uint8_t *p, clv_u128 v) { __builtin_memcpy(p, &v, 16); }",
  ""]

/-- Freestanding C11 prelude (`clever c --freestanding`): only `<stdint.h>`, `<stdbool.h>`,
`<stddef.h>`, self-contained `clv_memcpy`/`clv_memmove`/`clv_memset`/`clv_memcmp` with
`no_builtin`, and `no_stack_protector` so `clang -ffreestanding -nostdlib -fno-builtin` links
with 0 undefined external symbols. -/
def freestandingPrelude : List String := [
  "#include <stdint.h>",
  "#include <stdbool.h>",
  "#include <stddef.h>",
  "",
  "#if !defined(__SIZEOF_INT128__)",
  "#error \"Clever C backend: the C compiler must support unsigned __int128\"",
  "#endif",
  "#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__",
  "#error \"Clever C backend: little-endian target required\"",
  "#endif",
  "",
  "#if defined(__clang__)",
  "#define CLV_NO_BUILTIN __attribute__((no_builtin))",
  "#else",
  "#define CLV_NO_BUILTIN",
  "#endif",
  "#if defined(__has_attribute)",
  "#if __has_attribute(no_stack_protector)",
  "#define CLV_FREESTANDING_FN __attribute__((no_stack_protector))",
  "#else",
  "#define CLV_FREESTANDING_FN",
  "#endif",
  "#else",
  "#define CLV_FREESTANDING_FN",
  "#endif",
  "",
  "__extension__ typedef unsigned __int128 clv_u128;",
  "__extension__ typedef __int128 clv_i128;",
  "typedef struct __attribute__((packed, may_alias)) { uint16_t v; } clv_u16_u;",
  "typedef struct __attribute__((packed, may_alias)) { uint32_t v; } clv_u32_u;",
  "typedef struct __attribute__((packed, may_alias)) { uint64_t v; } clv_u64_u;",
  "typedef struct __attribute__((packed, may_alias)) { clv_u128 v; } clv_u128_u;",
  "",
  "static inline __attribute__((always_inline, unused)) CLV_NO_BUILTIN void clv_memcpy_fixed(void *d, const void *s, size_t n) {",
  "  uint8_t *p = (uint8_t *)d; const uint8_t *q = (const uint8_t *)s;",
  "  while (n >= 16u) { ((clv_u128_u *)p)->v = ((const clv_u128_u *)q)->v; p += 16; q += 16; n -= 16; }",
  "  if (n >= 8u) { ((clv_u64_u *)p)->v = ((const clv_u64_u *)q)->v; p += 8; q += 8; n -= 8; }",
  "  if (n >= 4u) { ((clv_u32_u *)p)->v = ((const clv_u32_u *)q)->v; p += 4; q += 4; n -= 4; }",
  "  if (n >= 2u) { ((clv_u16_u *)p)->v = ((const clv_u16_u *)q)->v; p += 2; q += 2; n -= 2; }",
  "  if (n) *p = *q;",
  "}",
  "static inline __attribute__((unused)) CLV_NO_BUILTIN void clv_memcpy(void *d, const void *s, size_t n) {",
  "  uint8_t *p = (uint8_t *)d; const uint8_t *q = (const uint8_t *)s;",
  "  while (n >= 16u) { ((clv_u128_u *)p)->v = ((const clv_u128_u *)q)->v; p += 16; q += 16; n -= 16; }",
  "  if (n >= 8u) { ((clv_u64_u *)p)->v = ((const clv_u64_u *)q)->v; p += 8; q += 8; n -= 8; }",
  "  if (n >= 4u) { ((clv_u32_u *)p)->v = ((const clv_u32_u *)q)->v; p += 4; q += 4; n -= 4; }",
  "  if (n >= 2u) { ((clv_u16_u *)p)->v = ((const clv_u16_u *)q)->v; p += 2; q += 2; n -= 2; }",
  "  if (n) *p = *q;",
  "}",
  "static inline __attribute__((always_inline, unused)) CLV_NO_BUILTIN void clv_memmove_fixed(void *d, const void *s, size_t n) {",
  "  uint8_t *p = (uint8_t *)d; const uint8_t *q = (const uint8_t *)s;",
  "  if ((__UINTPTR_TYPE__)p <= (__UINTPTR_TYPE__)q) {",
  "    while (n >= 16u) { ((clv_u128_u *)p)->v = ((const clv_u128_u *)q)->v; p += 16; q += 16; n -= 16; }",
  "    if (n >= 8u) { ((clv_u64_u *)p)->v = ((const clv_u64_u *)q)->v; p += 8; q += 8; n -= 8; }",
  "    if (n >= 4u) { ((clv_u32_u *)p)->v = ((const clv_u32_u *)q)->v; p += 4; q += 4; n -= 4; }",
  "    if (n >= 2u) { ((clv_u16_u *)p)->v = ((const clv_u16_u *)q)->v; p += 2; q += 2; n -= 2; }",
  "    if (n) *p = *q;",
  "  } else {",
  "    while (n >= 16u) { n -= 16; ((clv_u128_u *)(p + n))->v = ((const clv_u128_u *)(q + n))->v; }",
  "    if (n >= 8u) { n -= 8; ((clv_u64_u *)(p + n))->v = ((const clv_u64_u *)(q + n))->v; }",
  "    if (n >= 4u) { n -= 4; ((clv_u32_u *)(p + n))->v = ((const clv_u32_u *)(q + n))->v; }",
  "    if (n >= 2u) { n -= 2; ((clv_u16_u *)(p + n))->v = ((const clv_u16_u *)(q + n))->v; }",
  "    if (n) p[0] = q[0];",
  "  }",
  "}",
  "static inline __attribute__((unused)) CLV_NO_BUILTIN void clv_memmove(void *d, const void *s, size_t n) {",
  "  uint8_t *p = (uint8_t *)d; const uint8_t *q = (const uint8_t *)s;",
  "  if ((__UINTPTR_TYPE__)p <= (__UINTPTR_TYPE__)q) {",
  "    while (n >= 16u) { ((clv_u128_u *)p)->v = ((const clv_u128_u *)q)->v; p += 16; q += 16; n -= 16; }",
  "    while (n >= 8u) { ((clv_u64_u *)p)->v = ((const clv_u64_u *)q)->v; p += 8; q += 8; n -= 8; }",
  "    while (n--) *p++ = *q++;",
  "  } else {",
  "    while (n >= 16u) { n -= 16; ((clv_u128_u *)(p + n))->v = ((const clv_u128_u *)(q + n))->v; }",
  "    while (n >= 8u) { n -= 8; ((clv_u64_u *)(p + n))->v = ((const clv_u64_u *)(q + n))->v; }",
  "    while (n--) p[n] = q[n];",
  "  }",
  "}",
  "static inline __attribute__((always_inline, unused)) CLV_NO_BUILTIN void clv_memset_fixed(void *d, uint8_t v, size_t n) {",
  "  uint8_t *p = (uint8_t *)d;",
  "  uint64_t w = (uint64_t)v * UINT64_C(0x0101010101010101);",
  "  clv_u128 w16 = ((clv_u128)w << 64) | (clv_u128)w;",
  "  while (n >= 16u) { ((clv_u128_u *)p)->v = w16; p += 16; n -= 16; }",
  "  if (n >= 8u) { ((clv_u64_u *)p)->v = w; p += 8; n -= 8; }",
  "  if (n >= 4u) { ((clv_u32_u *)p)->v = (uint32_t)w; p += 4; n -= 4; }",
  "  if (n >= 2u) { ((clv_u16_u *)p)->v = (uint16_t)w; p += 2; n -= 2; }",
  "  if (n) *p = v;",
  "}",
  "static inline __attribute__((unused)) CLV_NO_BUILTIN void clv_memset(void *d, uint8_t v, size_t n) {",
  "  uint8_t *p = (uint8_t *)d;",
  "  uint64_t w = (uint64_t)v * UINT64_C(0x0101010101010101);",
  "  clv_u128 w16 = ((clv_u128)w << 64) | (clv_u128)w;",
  "  while (n >= 16u) { ((clv_u128_u *)p)->v = w16; p += 16; n -= 16; }",
  "  while (n >= 8u) { ((clv_u64_u *)p)->v = w; p += 8; n -= 8; }",
  "  while (n--) *p++ = v;",
  "}",
  "static inline __attribute__((unused)) CLV_NO_BUILTIN int clv_memcmp(const void *a, const void *b, size_t n) {",
  "  const uint8_t *p = (const uint8_t *)a; const uint8_t *q = (const uint8_t *)b;",
  "  for (size_t i = 0; i < n; i++) { if (p[i] != q[i]) return (int)p[i] - (int)q[i]; }",
  "  return 0;",
  "}",
  "",
  "static inline __attribute__((always_inline, unused)) bool clv_ld1(const uint8_t *p) { return *p != 0; }",
  "static inline __attribute__((always_inline, unused)) uint8_t clv_ld8(const uint8_t *p) { return *p; }",
  "static inline __attribute__((always_inline, unused)) uint16_t clv_ld16(const uint8_t *p) { return ((const clv_u16_u *)p)->v; }",
  "static inline __attribute__((always_inline, unused)) uint32_t clv_ld32(const uint8_t *p) { return ((const clv_u32_u *)p)->v; }",
  "static inline __attribute__((always_inline, unused)) uint64_t clv_ld64(const uint8_t *p) { return ((const clv_u64_u *)p)->v; }",
  "static inline __attribute__((always_inline, unused)) clv_u128 clv_ld128(const uint8_t *p) { return ((const clv_u128_u *)p)->v; }",
  "static inline __attribute__((always_inline, unused)) void clv_st1(uint8_t *p, bool v) { *p = (uint8_t)v; }",
  "static inline __attribute__((always_inline, unused)) void clv_st8(uint8_t *p, uint8_t v) { *p = v; }",
  "static inline __attribute__((always_inline, unused)) void clv_st16(uint8_t *p, uint16_t v) { ((clv_u16_u *)p)->v = v; }",
  "static inline __attribute__((always_inline, unused)) void clv_st32(uint8_t *p, uint32_t v) { ((clv_u32_u *)p)->v = v; }",
  "static inline __attribute__((always_inline, unused)) void clv_st64(uint8_t *p, uint64_t v) { ((clv_u64_u *)p)->v = v; }",
  "static inline __attribute__((always_inline, unused)) void clv_st128(uint8_t *p, clv_u128 v) { ((clv_u128_u *)p)->v = v; }",
  ""]

def isMmioSymbol (s : String) : Bool := s.startsWith "clever_mmio_"

/-- Inline volatile MMIO accessors and atomic thread fences (`Clever/Prelude/mmio.clv`). -/
def mmioPrelude : List String := [
  "/* Hardware MMIO volatile accessors and memory barriers (Clever/Prelude/mmio.clv) */",
  "static inline __attribute__((unused)) uint8_t clever_mmio_read8(uint64_t base, uint64_t off) {",
  "  return *(volatile uint8_t *)(__UINTPTR_TYPE__)(base + off);",
  "}",
  "static inline __attribute__((unused)) void clever_mmio_write8(uint64_t base, uint64_t off, uint8_t v) {",
  "  *(volatile uint8_t *)(__UINTPTR_TYPE__)(base + off) = v;",
  "}",
  "static inline __attribute__((unused)) uint32_t clever_mmio_read32(uint64_t base, uint64_t off) {",
  "  return *(volatile uint32_t *)(__UINTPTR_TYPE__)(base + off);",
  "}",
  "static inline __attribute__((unused)) void clever_mmio_write32(uint64_t base, uint64_t off, uint32_t v) {",
  "  *(volatile uint32_t *)(__UINTPTR_TYPE__)(base + off) = v;",
  "}",
  "static inline __attribute__((unused)) uint64_t clever_mmio_read64(uint64_t base, uint64_t off) {",
  "  return *(volatile uint64_t *)(__UINTPTR_TYPE__)(base + off);",
  "}",
  "static inline __attribute__((unused)) void clever_mmio_write64(uint64_t base, uint64_t off, uint64_t v) {",
  "  *(volatile uint64_t *)(__UINTPTR_TYPE__)(base + off) = v;",
  "}",
  "static inline __attribute__((unused)) void clever_mmio_fence_read(void) {",
  "  __atomic_thread_fence(__ATOMIC_ACQUIRE);",
  "}",
  "static inline __attribute__((unused)) void clever_mmio_fence_write(void) {",
  "  __atomic_thread_fence(__ATOMIC_RELEASE);",
  "}",
  "static inline __attribute__((unused)) void clever_mmio_fence_full(void) {",
  "  __atomic_thread_fence(__ATOMIC_SEQ_CST);",
  "}",
  ""]

/-- Prelude of a `wasm32` translation unit: freestanding headers, the memory helpers without
the 128-bit ones, and `memcpy` / `memmove` / `memset`. clang calls these for every
`__builtin_mem*` it does not expand inline (wasm MVP has no bulk-memory instructions);
`no_builtin` stops it from turning their loops back into such calls. -/
def wasm32Prelude : List String := [
  "#include <stdint.h>",
  "#include <stdbool.h>",
  "#include <stddef.h>",
  "",
  "#if !defined(__wasm32__)",
  "#error \"Clever wasm32 C: compile with clang --target=wasm32 (see clever wasm)\"",
  "#endif",
  "",
  "static inline __attribute__((unused)) bool clv_ld1(const uint8_t *p) { return *p != 0; }",
  "static inline __attribute__((unused)) uint8_t clv_ld8(const uint8_t *p) { return *p; }",
  "static inline __attribute__((unused)) uint16_t clv_ld16(const uint8_t *p) { uint16_t v; __builtin_memcpy(&v, p, 2); return v; }",
  "static inline __attribute__((unused)) uint32_t clv_ld32(const uint8_t *p) { uint32_t v; __builtin_memcpy(&v, p, 4); return v; }",
  "static inline __attribute__((unused)) uint64_t clv_ld64(const uint8_t *p) { uint64_t v; __builtin_memcpy(&v, p, 8); return v; }",
  "static inline __attribute__((unused)) void clv_st1(uint8_t *p, bool v) { *p = (uint8_t)v; }",
  "static inline __attribute__((unused)) void clv_st8(uint8_t *p, uint8_t v) { *p = v; }",
  "static inline __attribute__((unused)) void clv_st16(uint8_t *p, uint16_t v) { __builtin_memcpy(p, &v, 2); }",
  "static inline __attribute__((unused)) void clv_st32(uint8_t *p, uint32_t v) { __builtin_memcpy(p, &v, 4); }",
  "static inline __attribute__((unused)) void clv_st64(uint8_t *p, uint64_t v) { __builtin_memcpy(p, &v, 8); }",
  "",
  "/* mulhi_u i64: high 64 bits of the 128-bit product, from four 32x32->64-bit multiplies.",
  "   The empty asm hides one half from LLVM, which would otherwise fold the expansion back",
  "   into an i128 multiply that wasm32 can only do by calling the runtime helper __multi3. */",
  "static inline __attribute__((unused)) uint64_t clv_mulhi64(uint64_t a, uint64_t b) {",
  "  uint64_t al = a & 0xffffffffu, ah = a >> 32, bl = b & 0xffffffffu, bh = b >> 32;",
  "  __asm__(\"\" : \"+r\"(al));",
  "  uint64_t ll = al * bl, lh = al * bh, hl = ah * bl, hh = ah * bh;",
  "  uint64_t mid = (ll >> 32) + (lh & 0xffffffffu) + (hl & 0xffffffffu);",
  "  return hh + (lh >> 32) + (hl >> 32) + (mid >> 32);",
  "}",
  "",
  "/* i128 multiply (low 128 bits) for the multiplies LLVM itself introduces, e.g. the closed",
  "   form of a summation loop. wasm32 lowers them to a call of this runtime helper; it gets",
  "   (a.lo, a.hi, b.lo, b.hi) and returns (lo, hi), multi-value under experimental-mv. */",
  "struct clv_multi3 { uint64_t lo; uint64_t hi; };",
  "__attribute__((visibility(\"hidden\"), used)) struct clv_multi3 __multi3(uint64_t alo, uint64_t ahi, uint64_t blo, uint64_t bhi) {",
  "  return (struct clv_multi3){ alo * blo, clv_mulhi64(alo, blo) + alo * bhi + ahi * blo };",
  "}",
  "",
  "__attribute__((visibility(\"hidden\"), no_builtin)) void *memcpy(void *d, const void *s, size_t n) {",
  "  uint8_t *p = d; const uint8_t *q = s;",
  "  while (n--) *p++ = *q++;",
  "  return d;",
  "}",
  "__attribute__((visibility(\"hidden\"), no_builtin)) void *memmove(void *d, const void *s, size_t n) {",
  "  uint8_t *p = d; const uint8_t *q = s;",
  "  if ((uintptr_t)p <= (uintptr_t)q) { while (n--) *p++ = *q++; }",
  "  else { p += n; q += n; while (n--) *--p = *--q; }",
  "  return d;",
  "}",
  "__attribute__((visibility(\"hidden\"), no_builtin)) void *memset(void *d, int c, size_t n) {",
  "  uint8_t *p = d;",
  "  while (n--) *p++ = (uint8_t)c;",
  "  return d;",
  "}",
  ""]

def wasm32AbiComment (exports : List String) (imports : List String) : List String :=
  ["/* Generated by the Clever Zero compiler (C backend, wasm32 dialect). Do not edit.",
   " *",
   " * Freestanding C for clang --target=wasm32 -mcpu=mvp -mmultivalue",
   " * -Xclang -target-abi -Xclang experimental-mv (`clever wasm` adds the rest).",
   " * The module was legalized for wasm, so it has no 128-bit values and no runtime helpers;",
   " * the linked module has Clever's wasm ABI:",
   " *   Bool, U8, U16, U32 -> i32; U64 -> i64; U128 -> (lo, hi) i64 pair, a U128 result is",
   " *   two i64 results (multi-value: struct clv_ret_... under the experimental-mv ABI);",
   " *   arrays and records -> i32 pointer into the exported memory; an aggregate result is",
   " *   a hidden FIRST i32 parameter (sret); traps are `unreachable`.",
   " *   Exports: the functions below (export_name), memory, __heap_base, __data_end.",
   " *",
   " * Exported functions (wasm export name: C prototype):"] ++
  (if exports.isEmpty then [" *   (none)"] else exports.map (" *   " ++ ·)) ++
  [" * Imported functions (wasm imports, to be provided by the embedder):"] ++
  (if imports.isEmpty then [" *   (none)"] else imports.map (" *   " ++ · ++ ";")) ++
  [" */", ""]

def freestandingAbiComment (exports : List String) : List String :=
  ["/* Generated by the Clever Zero compiler (C backend, --freestanding). Do not edit.",
   " *",
   " * Freestanding C11 ABI",
   " *   Zero libc dependencies (<stdint.h>, <stdbool.h>, <stddef.h> only).",
   " *   Zero heap allocations, zero runtime traps, zero external symbols.",
   " *   Compiles cleanly with: clang -std=c11 -ffreestanding -nostdlib -fno-builtin -O2 -Wall -Wextra -Werror -c",
   " *",
   " * Exported functions:"] ++
  (if exports.isEmpty then [" *   (none)"] else exports.map (" *   " ++ ·)) ++
  [" */", ""]

def abiComment (exports : List String) (imports : List String) : List String :=
  ["/* Generated by the Clever Zero compiler (C backend). Do not edit.",
   " *",
   " * C ABI",
   " *   Bool -> bool (0 or 1); U8, U16, U32, U64 -> uint8_t .. uint64_t;",
   " *   U128 -> clv_u128 (= unsigned __int128); Unit -> no parameter / void result.",
   " *   Arrays and records are passed as a pointer (uint8_t *; any object pointer may be",
   " *   passed) to memory laid out like the C struct of the corresponding uintN_t fields",
   " *   (natural alignment, U128 aligned to 16, Bool one byte holding 0 or 1, little-endian):",
   " *     - by-value aggregate parameter: pointer to a caller-owned copy, which the callee",
   " *       may overwrite;",
   " *     - &T / &mut T parameter: pointer to the caller's storage (&T is never written);",
   " *     - aggregate result (sret): an extra FIRST parameter pointing to caller-allocated",
   " *       storage of the result's size; the function returns void.",
   " *   Several results are returned by value in a struct clv_ret_... { r0; r1; ... }.",
   " *   A pointer parameter declared `restrict` is noalias: the memory behind a &mut or sret
 *   pointer must not overlap the memory behind any other pointer argument of the call.
 *   Inside Clever the ownership checker enforces this; at an export it is the host's
 *   obligation. If a call traps, the memory behind its &mut pointers is unspecified.",
   " *   Traps (overflow, division by zero, out-of-bounds index, bad shift) execute",
   " *   __builtin_trap(): the process dies with SIGILL / SIGTRAP.",
   " *   Requires a little-endian target with unsigned __int128 (clang or gcc, 64-bit).",
   " *",
   " * Exported functions:"] ++
  (if exports.isEmpty then [" *   (none)"] else exports.map (" *   " ++ ·)) ++
  [" * Imported functions (to be provided by the embedder):"] ++
  (if imports.isEmpty then [" *   (none)"] else imports.map (" *   extern " ++ · ++ ";")) ++
  [" */", ""]

/-- `Inst.assume` (SPEC-v1 §6.4). `-DCLEVER_CHECK_ASSUMES` turns every assumption into a
check, so a wrong one is a trap in tests instead of undefined behaviour. -/
def assumePrelude (freestanding : Bool := false) : List String :=
  (if freestanding then
    ["#if defined(__clang__)"]
   else
    ["#ifdef CLEVER_CHECK_ASSUMES",
     "#define CLV_ASSUME(c) ((c) ? (void)0 : __builtin_trap())",
     "#elif defined(__clang__)"]) ++
  ["#define CLV_ASSUME(c) __builtin_assume(c)",
   "#elif defined(__GNUC__)",
   "#define CLV_ASSUME(c) do { if (!(c)) __builtin_unreachable(); } while (0)",
   "#else",
   "#define CLV_ASSUME(c) ((void)(c))",
   "#endif"]

/-- `@musttail` (SPEC-v3 §6.13). A compiler without the attribute is an error rather than an
ordinary call, which would grow the stack with the length of the run; `-DCLEVER_NO_MUSTTAIL`
accepts that. -/
def musttailPrelude : List String :=
  ["#if defined(CLEVER_NO_MUSTTAIL)",
   "#define CLV_MUSTTAIL",
   "#define CLV_MUSTTAIL_VOID(call) { call; }",
   "#elif defined(__has_attribute)",
   "#if __has_attribute(musttail)",
   "#define CLV_MUSTTAIL __attribute__((musttail))",
   "#if defined(__clang__)",
   "#define CLV_MUSTTAIL_VOID(call) _Pragma(\"clang diagnostic push\") _Pragma(\"clang diagnostic ignored \\\"-Wpedantic\\\"\") { __attribute__((musttail)) call; } _Pragma(\"clang diagnostic pop\")",
   "#else",
   "#define CLV_MUSTTAIL_VOID(call) { __attribute__((musttail)) call; }",
   "#endif",
   "#endif",
   "#endif",
   "#if !defined(CLV_MUSTTAIL)",
   "#error \"@musttail: this C compiler has no __attribute__((musttail)) (clang 13, gcc 15); -DCLEVER_NO_MUSTTAIL makes ordinary calls, whose stack is not bounded\"",
   "#endif"]

/-- Opt in to Clang's convention on the private entry points of a native tail-call group. -/
private def musttailCCPrelude : List String :=
  ["#if defined(CLEVER_MUSTTAIL_PRESERVE_NONE) && defined(__clang__) && (defined(__x86_64__) || defined(__aarch64__))",
   "#if __has_attribute(preserve_none)",
   "#define CLV_TAIL_CC __attribute__((preserve_none))",
   "#endif",
   "#endif",
   "#ifndef CLV_TAIL_CC",
   "#define CLV_TAIL_CC",
   "#endif"]

/-- `Inst.par` (SPEC-v1 §10.4): the runtime entry point of `runtime/clever_rt.c`. Declared
only in modules that use `par for`, so every other program stays self-contained. -/
def parPrelude : List String := [
  "void clv_par_for(uint64_t count, void *ctx, void (*fn)(void *ctx, uint64_t lo, uint64_t hi));"]

/-- The multi-core executor of suspend tasks (SPEC-v3 §10.9 C5), in `runtime/clever_rt.c`.
`CLV_HEAP_TASKS` makes the heap counter atomic (`runtime/clever_heap.h`). -/
def tasksPrelude : List String := [
  "#if !defined(CLEVER_SIM) && !defined(CLEVER_RT_SEQUENTIAL)",
  "#define CLV_TASKS_RUNTIME 1",
  "#if defined(__APPLE__)",
  "#include <os/lock.h>",
  "#endif",
  "void clv_tasks_lock(void *s);",
  "void clv_tasks_unlock(void *s);",
  "void clv_tasks_wait_key(uint64_t key);",
  "void clv_tasks_signal(uint64_t key);",
  "void clv_tasks_fd_closed(int fd);",
  "void clv_tasks_run(uint8_t *s, uint64_t (*dispatch)(uint64_t fn, uint8_t *frame, uint8_t *s));",
  "#endif"]

/-- First line of the vector section of a `wasm32` translation unit: the module holds a
`Vec`, so it must be compiled with `-msimd128` (`Driver.wasmCExtraFlags` looks for this
line). Modules without a `Vec` stay wasm MVP (SPEC-v1 §7.4). -/
def simd128Marker : String := "/* clever: this module uses Vec; compile with -msimd128 */"

/-- Marker comment prefix printed into wasm32 C when the module's static call-DAG shadow-stack
frame depth exceeds the default 64 KiB (`Driver.wasmCExtraFlags` passes `-Wl,-z,stack-size=N`). -/
def wasmStackSizePrefix : String := "/* clever:wasm-stack-size="

-- one accumulator: appending the lists of nested bodies is quadratic in the nesting
partial def flatInstsInto (acc : Array Inst) (is : List Inst) : Array Inst :=
  is.foldl (init := acc) fun acc i =>
    let acc := acc.push i
    match i with
    | .block _ b | .loop _ b => flatInstsInto acc b
    | .ite _ t e => flatInstsInto (flatInstsInto acc t) e
    | .switch _ _ as d => flatInstsInto (as.foldl (fun acc a => flatInstsInto acc a.2) acc) d
    | _ => acc

/-- Every instruction of a body, nested ones included. -/
def flatInsts (is : List Inst) : List Inst := (flatInstsInto #[] is).toList

/-- `s` as a JSON string literal (quotes included). -/
def jsonQuote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\"
    else if c.toNat < 32 then
      let h := Nat.toDigits 16 c.toNat
      "\\u" ++ String.ofList (List.replicate (4 - h.length) '0' ++ h)
    else c.toString) ++ "\""

/-- `s` as a C string literal; bytes outside printable ASCII as three-digit octal escapes. -/
def cQuote (s : String) : String :=
  let oct (b : Nat) : String :=
    "\\" ++ String.ofList [Char.ofNat (48 + b / 64), Char.ofNat (48 + b / 8 % 8), Char.ofNat (48 + b % 8)]
  "\"" ++ String.join (s.toUTF8.toList.map fun b =>
    let n := b.toNat
    if n == 34 then "\\\"" else if n == 92 then "\\\\"
    else if n == 63 then "\\077"  -- `?`: no trigraphs
    else if 32 ≤ n && n < 127 then (Char.ofNat n).toString
    else oct n) ++ "\""

/-- The runtime of the counting build (SPEC-v2 §7.3): one 64-bit counter per surviving guard
(indexed by trap site id) and per function entry, `clv_counts_reset` / `clv_counts_freeze`
for a driver that brackets its region of interest (through `clv_prof_begin` / `clv_prof_end`
of `runtime/clever_prof.c`, or directly), and an `atexit` handler that writes
`clever-counts.json` (or `$CLEVER_COUNTS`): per site its id, position, reason, text, function
and count, per function its entry count. Only the native dialect has a counting build. -/
def countingPrelude (m : Module) : List String := Id.run do
  let guards := m.funcs.flatMap fun f => (flatInsts f.body).flatMap fun
    | .ite _ t e => (guardSites t ++ guardSites e).map (f.name, ·)
    | .switch _ _ as d => (as.flatMap (guardSites ·.2) ++ guardSites d).map (f.name, ·)
    | _ => []
  let nS := max 1 m.sites.size
  let nF := max 1 m.funcs.length
  let mut rows : Array String := #[]
  for (fn, k) in guards do
    let st := m.sites.getD k {}
    let j := "{\"site\": " ++ toString k ++ ", \"line\": " ++ toString st.pos.line ++
      ", \"col\": " ++ toString st.pos.col ++ ", \"reason\": " ++ jsonQuote (toString st.reason) ++
      ", \"text\": " ++ jsonQuote st.text ++ ", \"func\": " ++ jsonQuote fn ++
      ", \"inlinedFrom\": [" ++ ", ".intercalate (st.inlinedAt.map jsonQuote) ++ "]"
    rows := rows.push s!"  \{ {k}u, {cQuote j} },"
  let fnames := m.funcs.map fun f => "  " ++ cQuote (jsonQuote f.name) ++ ","
  return [
    "/* counting build (clever c --count-checks, SPEC-v2 §7.3): never use it for timing */",
    "#include <stdio.h>",
    "#include <stdlib.h>",
    s!"static uint64_t clv_cnt[{nS}], clv_cnt_snap[{nS}];",
    s!"static uint64_t clv_fcnt[{nF}], clv_fcnt_snap[{nF}];",
    "static int clv_cnt_frozen;",
    "void clv_counts_reset(void) {",
    "  __builtin_memset(clv_cnt, 0, sizeof clv_cnt); __builtin_memset(clv_fcnt, 0, sizeof clv_fcnt);",
    "  clv_cnt_frozen = 0;",
    "}",
    "void clv_counts_freeze(void) {",
    "  __builtin_memcpy(clv_cnt_snap, clv_cnt, sizeof clv_cnt);",
    "  __builtin_memcpy(clv_fcnt_snap, clv_fcnt, sizeof clv_fcnt);",
    "  clv_cnt_frozen = 1;",
    "}",
    "static const struct { uint32_t site; const char *json; } clv_cnt_sites[] = {"] ++
    rows.toList ++ ["  { 0u, 0 }", "};",
    "static const char *const clv_cnt_funcs[] = {"] ++ fnames ++ ["  0", "};",
    "static void clv_counts_dump(void) {",
    "  const uint64_t *c = clv_cnt_frozen ? clv_cnt_snap : clv_cnt;",
    "  const uint64_t *fc = clv_cnt_frozen ? clv_fcnt_snap : clv_fcnt;",
    "  const char *p = getenv(\"CLEVER_COUNTS\");",
    "  FILE *f = fopen(p && *p ? p : \"clever-counts.json\", \"w\");",
    "  if (!f) { perror(\"clever-counts.json\"); return; }",
    "  fprintf(f, \"{\\\"sites\\\": [\");",
    "  for (int i = 0; clv_cnt_sites[i].json; i++)",
    "    fprintf(f, \"%s\\n  %s, \\\"count\\\": %llu}\", i ? \",\" : \"\", clv_cnt_sites[i].json,",
    "      (unsigned long long)c[clv_cnt_sites[i].site]);",
    "  fprintf(f, \"],\\n \\\"functions\\\": [\");",
    "  for (int i = 0; clv_cnt_funcs[i]; i++)",
    "    fprintf(f, \"%s\\n  {\\\"name\\\": %s, \\\"entries\\\": %llu}\", i ? \",\" : \"\", clv_cnt_funcs[i],",
    "      (unsigned long long)fc[i]);",
    "  fprintf(f, \"]}\\n\");",
    "  fclose(f);",
    "}",
    "__attribute__((constructor)) static void clv_counts_init(void) { atexit(clv_counts_dump); }",
    ""]

/-- Data segment as a `static const` array. -/
def emitData (cname : String) (d : DataSeg) : List String :=
  let al := nextPow2 (max d.align 1)
  let bytes := d.bytes.toList
  let rec chunks (bs : List UInt8) (fuel : Nat) : List String :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      if bs.isEmpty then [] else
      ("  " ++ ", ".intercalate ((bs.take 16).map fun b => hexNat b.toNat) ++ ",") ::
        chunks (bs.drop 16) fuel
  let body := if bytes.isEmpty then ["  0"] else chunks bytes bytes.length
  -- `unused`: a table read only on one side of a `#if` (the SHA-3 instructions or not)
  [s!"/* data segment {commentSafe d.name} ({bytes.length} bytes) */",
   s!"static _Alignas({al}) __attribute__((unused)) const uint8_t {cname}[{max bytes.length 1}] = \{"] ++ body ++
   ["};", ""]

partial def dataRefs : List Inst → List String
  | [] => []
  | i :: is => (match i with
      | .dataAddr _ s => [s]
      | .block _ b | .loop _ b => dataRefs b
      | .ite _ t e => dataRefs t ++ dataRefs e
      | .switch _ _ as d => dataRefs (as.flatMap (·.2) ++ d)
      | _ => []) ++ dataRefs is

partial def calleesInto (acc : Array String) (xs : List Inst) : Array String :=
  xs.foldl (init := acc) fun acc i => match i with
    | .call _ _ c _ | .par c .. => acc.push c
    | .block _ b | .loop _ b => calleesInto acc b
    | .ite _ t e => calleesInto (calleesInto acc t) e
    | .switch _ _ as d => calleesInto (as.foldl (fun acc a => calleesInto acc a.2) acc) d
    | _ => acc

/-- Functions named by a `call` or `par` in `xs`. -/
def callees (xs : List Inst) : List String := (calleesInto #[] xs).toList

/-- `m` keeping only the functions an export reaches through `call` / `par`, in their
order. A printed translation unit is entered through its exports alone, so the others are
dead code there: e.g. a `const fun` used only in a constant initializer (v2 §3.2), whose
`requires` already ran at compile time. The interpreter keeps the whole module, since
`clever run` may call any function. -/
def dropUnreachable (m : Flow.Module) : Flow.Module := Id.run do
  let funcs := m.funcs.toArray
  -- the walk over the bodies in parallel; the search over its results is short
  let called := Par.parMap (fun f => calleesInto #[] f.body) funcs (minChunk := 64)
  let mut byName : Std.HashMap String Nat := Std.HashMap.emptyWithCapacity funcs.size
  for f in funcs, i in [:funcs.size] do byName := byName.insert f.name i
  let mut live : Std.HashSet String := Std.HashSet.emptyWithCapacity funcs.size
  let mut todo : Array String := (m.exports.map (·.2.name)).toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if live.contains n then continue
    if let some i := byName.get? n then
      live := live.insert n
      todo := todo ++ called[i]!
  return { m with funcs := m.funcs.filter (live.contains ·.name) }

/-- Is `s` printable inside a C string literal as is (non-empty, printable ASCII, no `"` or
`\`)? Used for wasm export / import names, which need not be C identifiers. -/
def plainString (s : String) : Bool :=
  !s.isEmpty && s.all fun c => c.toNat ≥ 0x20 && c.toNat < 0x7f && c != '"' && c != '\\'

/-- The heap runtime of `--trap=return` / `--heap=host` builds
(`runtime/clever_heap_host.h`, SPEC-v3 §2.4; rev 3). -/
def heapHostRuntime : String := include_str "../../runtime/clever_heap_host.h"

def heapHostPrelude (m : Flow.Module) (host : HostOpts) (arenas : Bool := false) : List String :=
  [s!"#define CLV_HEAP_LIMIT UINT64_C({m.limits.heap})"] ++
    (if host.heapHost then ["#define CLV_HEAP_HOST 1"] else []) ++ arenaPrelude arenas ++
    (heapHostRuntime.splitOn "\n") ++ [""]

/-- The functions of the native unit `m` that get a stack check: the recursive ones.
`clv$sched$run` is printed as a call of the executor (`runtime/clever_rt.c`); the functions it
calls back are checked at their own entry. -/
def stackGuarded (m : Flow.Module) : Std.HashSet String :=
  -- a cycle of `@musttail` functions runs in one frame (`CallGraph.tailBounded`)
  let tb := CallGraph.tailBounded m
  ((CallGraph.recursive m).erase "clv$sched$run").filter (!tb.contains ·)

/-- An estimate of the stack frame clang makes for `f` without optimization: its `alloca`s, 16
bytes per local (a vector twice its size), 8 per instruction for spilled temporaries, and the
saved registers. It is not a bound: of 1104 functions measured with `-fstack-usage`
(2026-11-25) 5 had larger frames at `-O0` and 6 under ASan, the largest 1.8 times the estimate
(vector reductions), none at `-O2`; `stackReserve` doubles it. Inlining adds frames up, which
`stackReserve` does along every call path. -/
def frameEstimate (f : Func) : Nat :=
  let is := flatInsts f.body
  let allocas := is.foldl (fun n i => match i with
    | .alloca _ size al => n + size + max al 16 | _ => n) 0
  let locals := f.locals.foldl (fun n l => n + match l.ty with
    | .vec lane k => max 16 (2 * lane.bytes * k) | _ => 16) 0
  256 + allocas + locals + 8 * is.length

/-- The bytes kept free below the stack limit: at a call of a function with a stack check the
check has not run yet, and the functions without one that a checked function calls run on this
reserve. So it is twice the largest estimate of a path that starts in a function with a check
(its own frame), goes through functions without one and ends in a function without one or at
the next check, plus a fixed part for code outside the module: 64 KiB for the trap and the
runtime of `par`, 256 KiB when the module calls the host or runs tasks (the capability host's
largest frame is 64 KiB, and libc's name resolution needs more). -/
partial def stackReserve (m : Flow.Module) (guarded : Std.HashSet String) : Nat := Id.run do
  let byName : Std.HashMap String Func := m.funcs.foldl (fun h f => h.insert f.name f) {}
  -- the functions without a check form no cycle, except through `clv$sched$run` and the
  -- cycles of `@musttail` functions (`CallGraph.tailBounded`), whose frames replace each other:
  -- adding them up along a path is an overestimate
  let rec chain (n : String) (path : List String) : StateM (Std.HashMap String Nat) Nat := do
    if path.contains n then return 0
    let some f := byName.get? n | return 0
    if guarded.contains n then return frameEstimate f
    if let some k := (← get).get? n then return k
    let mut best := 0
    for c in (CallGraph.callees f).eraseDups do best := max best (← chain c (n :: path))
    let k := frameEstimate f + best
    modify (·.insert n k)
    return k
  let mut memo : Std.HashMap String Nat := {}
  let mut worst := 0
  for f in m.funcs do
    if guarded.contains f.name then
      let mut best := 0
      for c in (CallGraph.callees f).eraseDups do
        let (k, memo') := (chain c []).run memo
        memo := memo'
        best := max best k
      worst := max worst (frameEstimate f + best)
  let host := (flatInsts (m.funcs.flatMap (·.body))).any fun
    | .call .extern _ n _ => !isMmioSymbol n | _ => false
  let fixed := if host || m.funcs.any (·.name == "clv$sched$run") then 256 else 64
  return (2 * worst + 1023) / 1024 * 1024 + fixed * 1024

/-- The wasm32 functions that get a shadow-stack check: when the module has recursion (`recs`
non-empty), every function in `recs` and every callee reachable from `recs` (so a non-recursive
helper with a large frame called from deep recursion traps cleanly before touching memory).
Non-recursive modules (e.g. `@noabort`) have statically bounded stacks and get no checks. -/
def wasmStackChecked (m : Flow.Module) (recs : Std.HashSet String) : Std.HashSet String := Id.run do
  if recs.isEmpty then return {}
  let byName : Std.HashMap String Func := m.funcs.foldl (fun h f => h.insert f.name f) {}
  let mut seen := recs
  let mut work := recs.toList
  while !work.isEmpty do
    let n :: rest := work | break
    work := rest
    if let some f := byName.get? n then
      for c in CallGraph.callees f do
        if !seen.contains c then
          seen := seen.insert c
          work := c :: work
  return seen

/-- Static wasm32 shadow-stack depth along the longest acyclic call path in `m` (bytes of
`alloca`s rounded to 16 B plus alignment slack and 64 B per frame that allocates). -/
partial def wasmStaticStack (m : Flow.Module) : Nat := Id.run do
  let byName : Std.HashMap String Func := m.funcs.foldl (fun h f => h.insert f.name f) {}
  let frameOf (f : Func) : Nat :=
    let allocas := (flatInsts f.body).foldl (fun n i => match i with
      | .alloca _ size al => n + ((size + 15) / 16) * 16 + (if al > 16 then al else 0)
      | _ => n) 0
    if allocas == 0 then 0 else allocas + 64
  let rec depth (n : String) (path : List String) : StateM (Std.HashMap String Nat) Nat := do
    if path.contains n then return 0
    if let some k := (← get).get? n then return k
    let some f := byName.get? n | return 0
    let mut best := 0
    for c in (CallGraph.callees f).eraseDups do
      best := max best (← depth c (n :: path))
    let k := frameOf f + best
    modify (·.insert n k)
    return k
  let mut memo : Std.HashMap String Nat := {}
  let mut worst := 0
  for f in m.funcs do
    let (k, memo') := (depth f.name []).run memo
    memo := memo'
    worst := max worst k
  return worst

/-- The stack limit of a unit with stack checks (module doc, "Stack checks"; SPEC-v3 §2.5):
the bounds of the calling thread's stack, asked once per thread, plus the reserve. The entry
of a recursion reads two thread-locals; the recursion itself compares with its parameter.

* The reserve is at most half of the stack, so that recursion still runs on a small one.
* On a stack the thread's bounds do not describe (a host's coroutine, or a system without a
  way to ask) an entry from outside may use `CLV_STACK_FOREIGN` bytes below its frame; the
  host must provide them and can state another size with `-D`.
* Sanitizers make frames several times larger, so the reserve is. -/
def stackPrelude (reserve : Nat) : List String := [
  "/* stack checks of recursive functions (SPEC-v3 §2.5) */",
  "#if defined(__has_feature)",
  "#if __has_feature(address_sanitizer) || __has_feature(memory_sanitizer) || __has_feature(thread_sanitizer)",
  "#define CLV_STACK_SCALE 4u",
  "#endif",
  "#if __has_feature(thread_sanitizer)",
  "#define CLV_STACK_TSAN 1",
  "#endif",
  "#endif",
  "#if !defined(CLV_STACK_SCALE) && (defined(__SANITIZE_ADDRESS__) || defined(__SANITIZE_THREAD__))",
  "#define CLV_STACK_SCALE 4u",
  "#endif",
  "#if !defined(CLV_STACK_SCALE)",
  "#define CLV_STACK_SCALE 1u",
  "#endif",
  s!"#define CLV_STACK_RESERVE ((size_t)({reserve}u * CLV_STACK_SCALE))",
  "#if !defined(CLV_STACK_FOREIGN)",
  "#define CLV_STACK_FOREIGN 262144u",
  "#endif",
  "#define CLV_STACK_LOW(limit) __builtin_expect((__UINTPTR_TYPE__)__builtin_frame_address(0) < (limit), 0)",
  "#if defined(__APPLE__)",
  "/* declared here, not included: the header's other names may be names of exports, and code",
  "   after this unit (clever_io.c) sets its own feature macros before the headers */",
  "struct _opaque_pthread_t;",
  "extern struct _opaque_pthread_t *pthread_self(void);",
  "extern void *pthread_get_stackaddr_np(struct _opaque_pthread_t *);",
  "extern size_t pthread_get_stacksize_np(struct _opaque_pthread_t *);",
  "#elif defined(__linux__)",
  "/* the C library's functions under names of our own: no header, as above. pthread_t is a",
  "   word and pthread_attr_t at most 64 bytes on 64-bit Linux; RLIMIT_STACK is 3 */",
  "extern __UINTPTR_TYPE__ clv_pthread_self(void) __asm__(\"pthread_self\");",
  "extern int clv_pthread_getattr_np(__UINTPTR_TYPE__, void *) __asm__(\"pthread_getattr_np\");",
  "extern int clv_pthread_attr_getstack(const void *, void **, size_t *) __asm__(\"pthread_attr_getstack\");",
  "extern int clv_pthread_attr_destroy(void *) __asm__(\"pthread_attr_destroy\");",
  "#include <sys/syscall.h>",
  "extern long clv_syscall(long, ...) __asm__(\"syscall\");",
  "extern int clv_getpid(void) __asm__(\"getpid\");",
  "extern int clv_getrlimit(int, __UINT64_TYPE__ *) __asm__(\"getrlimit\");",
  "#endif",
  "/* this thread's limit (lowest usable address plus the reserve) and the bytes above it, and",
  "   the lowest usable address; 0 before the first use */",
  "static _Thread_local __UINTPTR_TYPE__ clv_stk_limit, clv_stk_size, clv_stk_low;",
  "static __attribute__((noinline, cold)) __UINTPTR_TYPE__ clv_stack_limit_slow(__UINTPTR_TYPE__ sp) {",
  "  if (clv_stk_low == 0) {",
  "    __UINTPTR_TYPE__ low = 0, size = 0;",
  "#if defined(__APPLE__)",
  "    size = pthread_get_stacksize_np(pthread_self());",
  "    low = (__UINTPTR_TYPE__)pthread_get_stackaddr_np(pthread_self()) - size;",
  "#elif defined(__linux__)",
  "    _Alignas(16) unsigned char a[256];",
  "    if (clv_pthread_getattr_np(clv_pthread_self(), a) == 0) {",
  "      void *p = 0; size_t n = 0;",
  "      if (clv_pthread_attr_getstack(a, &p, &n) == 0) { low = (__UINTPTR_TYPE__)p; size = n; }",
  "      clv_pthread_attr_destroy(a);",
  "      if (low && clv_syscall(SYS_gettid) == (long)clv_getpid()) { /* the main thread */",
  "#if !defined(__GLIBC__)",
  "        /* musl probes the mappings below: what the stack has grown to, and any mapping next to it */",
  "        __UINT64_TYPE__ r[2];",
  "        if (clv_getrlimit(3, r) == 0) {",
  "          __UINTPTR_TYPE__ lim = r[0] == ~(__UINT64_TYPE__)0 ? 8388608u : (__UINTPTR_TYPE__)r[0];",
  "          if (lim < low + size) { low = low + size - lim; size = lim; }",
  "        }",
  "#endif",
  "        /* the kernel stops its growth 1 MiB above the next mapping */",
  "        __UINTPTR_TYPE__ gap = size / 4 < 1048576u ? size / 4 : 1048576u;",
  "        low += gap;",
  "        size -= gap;",
  "      }",
  "    }",
  "#endif",
  "    __UINTPTR_TYPE__ res = CLV_STACK_RESERVE < size / 2 ? CLV_STACK_RESERVE : size / 2;",
  "#if defined(CLV_STACK_TSAN) || defined(__SANITIZE_THREAD__)",
  "    /* ThreadSanitizer records at most 65536 nested calls */",
  "    if (size - res > 2097152u) res = size - 2097152u;",
  "#endif",
  "    clv_stk_low = low ? low : 1;",
  "    clv_stk_limit = low + res;",
  "    clv_stk_size = size - res;",
  "    if (sp - clv_stk_limit < clv_stk_size) return clv_stk_limit;",
  "  }",
  "  /* below the limit of this thread's stack: the caller's check fails */",
  "  if (sp < clv_stk_limit && sp >= clv_stk_low) return clv_stk_limit;",
  "  /* another stack: CLV_STACK_FOREIGN bytes from here, the reserve included */",
  "  if (sp <= CLV_STACK_FOREIGN) return 0;",
  "  return sp - CLV_STACK_FOREIGN + (CLV_STACK_RESERVE < CLV_STACK_FOREIGN / 2 ? CLV_STACK_RESERVE : CLV_STACK_FOREIGN / 2);",
  "}",
  "static inline __attribute__((unused)) __UINTPTR_TYPE__ clv_stack_limit(void) {",
  "  __UINTPTR_TYPE__ sp = (__UINTPTR_TYPE__)__builtin_frame_address(0);",
  "  return __builtin_expect(sp - clv_stk_limit < clv_stk_size, 1) ? clv_stk_limit : clv_stack_limit_slow(sp);",
  "}",
  ""]

/-- The shadow-stack check of the wasm32 dialect: `wasm-ld --stack-first` places the module's
linear-memory stack at `[__stack_low, __stack_high)`. Every function's prologue subtracts its
exact frame size from `__stack_pointer` before running the body; if that subtraction crossed
below `__stack_low`, unsigned 32-bit arithmetic wraps it above `__stack_high` (so
`(sp - low) > (high - low)` is exact with zero reserve wasted and zero approximation for any
frame size, catching overflow before the body touches stack memory). `__builtin_frame_address(0)`
reads `global.get __stack_pointer` and allocates no frame of its own. -/
def stackPreludeWasm : List String := [
  "/* shadow-stack checks (SPEC-v3 §2.5): wasm-ld `--stack-first` places the module's",
  "   linear-memory stack at [__stack_low, __stack_high). If a function's prologue",
  "   subtracted past __stack_low, __stack_pointer wrapped above __stack_high (unsigned). */",
  "extern unsigned char __stack_low, __stack_high;",
  "static inline __attribute__((always_inline, unused)) int clv_wasm_stack_oob(__UINTPTR_TYPE__ sp) {",
  "  __UINTPTR_TYPE__ low = (__UINTPTR_TYPE__)&__stack_low;",
  "  return (sp - low) > ((__UINTPTR_TYPE__)&__stack_high - low);",
  "}",
  "#define CLV_WASM_STACK_OOB() __builtin_expect(clv_wasm_stack_oob((__UINTPTR_TYPE__)__builtin_frame_address(0)), 0)",
  ""]

/-- The trap flag of a `--trap=return` unit (SPEC-v3 §2.4). -/
def trapPrelude (wasm : Bool) : List String :=
  ["/* --trap=return (SPEC-v3 §2.4): a trap stores its status in clv_trapped and returns; every",
   "   call of a function that can trap is followed by a check of the flag; each export returns",
   "   the status (0 = ok, 1 overflow, 2 division by zero, 3 index out of bounds, 4 shift amount",
   "   out of range, 5 unreachable, 6 precondition failed, 7 overlapping borrows, 8 loop measure,",
   "   9 recursion measure, 10 unwrapped an empty value, 11 out of memory, 12 deadlock,",
   s!"   13 invalid value at a boundary, {TrapReason.stackOverflow.status} stack overflow,",
   s!"   {statusResetRequired} trapped, reset required) and writes its results through a last pointer parameter. */",
   "#define CLV_TRAP_RETURN 1",
   s!"#define CLV_STATUS_OUT_OF_MEMORY {TrapReason.outOfMemory.status}u",
   "static uint32_t clv_trapped;"] ++
  (if wasm then
    ["#define CLV_TRAP_LOAD() clv_trapped",
     "#define CLV_TRAP_CLEAR() (clv_trapped = 0)",
     "#define CLV_TRAPPED __builtin_expect(clv_trapped != 0, 0)",
     "static inline __attribute__((unused)) void clv_trap_set(uint32_t s) { if (!clv_trapped) clv_trapped = s; }"]
   else
    ["#define CLV_TRAP_LOAD() __atomic_load_n(&clv_trapped, __ATOMIC_RELAXED)",
     "#define CLV_TRAP_CLEAR() __atomic_store_n(&clv_trapped, 0, __ATOMIC_RELAXED)",
     "#define CLV_TRAPPED __builtin_expect(CLV_TRAP_LOAD() != 0, 0)",
     "static inline __attribute__((unused)) void clv_trap_set(uint32_t s) {",
     "  uint32_t z = 0;",
     "  __atomic_compare_exchange_n(&clv_trapped, &z, s, 0, __ATOMIC_RELAXED, __ATOMIC_RELAXED);",
     "}"]) ++ [""]

/-- The functions of `m` that can return with the trap flag set (`--trap=return`): those
with a `trap` or a `halloc`, those with a stack check (`guarded`), and their callers (direct
calls and `par`). -/
def trapClosure (m : Flow.Module) (guarded : Std.HashSet String := {}) : Std.HashMap String Unit := Id.run do
  let calls := m.funcs.map fun f =>
    let is := flatInsts f.body
    (f.name, guarded.contains f.name ||
        is.any (fun | .trap .. | .halloc .. | .hrealloc .. => true | _ => false),
      is.filterMap fun | .call .direct _ c _ => some c | .par c _ _ => some c | _ => none)
  let mut set : Std.HashMap String Unit :=
    calls.foldl (fun h (n, t, _) => if t then h.insert n () else h) {}
  let mut changed := true
  while changed do
    changed := false
    for (n, _, cs) in calls do
      if !set.contains n && cs.any set.contains then
        set := set.insert n ()
        changed := true
  return set

/-- The `--trap=return` wrapper named `name` of the export whose function is `cname`: it
refuses to run in the trapped state, calls the function, and returns the status, writing
the results through `clv_out` on success. Returns the prototype and the definition. -/
def trapWrapper (name cname : String) (f : Func) : Except String (String × List String) := do
  let locals : Std.HashMap LocalId Local := f.locals.foldl (fun h l => h.insert l.id l) {}
  let ps ← f.params.mapM fun id => match locals.get? id with
    | some l => .ok (declareParam l.ty (lname l) (f.readOnly.contains id) ((aliasedParams f).contains id), lname l)
    | none => .error s!"C backend: function {f.name}: parameter {id} is not a declared local"
  let out := match f.results with
    | [] => []
    | [t] => [declare t "*clv_out"]
    | rs => [retTyName rs ++ " *clv_out"]
  let decls := ps.map (·.1) ++ out
  let sig := s!"uint32_t {name}({if decls.isEmpty then "void" else ", ".intercalate decls})"
  let call := s!"{cname}({", ".intercalate (ps.map (·.2))})"
  let body := match f.results with
    | [] => [s!"  {call};"]
    | rs => [s!"  {retTyName rs} clv_r = {call};"]
  pure (sig, [s!"/* export {commentSafe f.name} (--trap=return) */", sig ++ " {",
    s!"  if (CLV_TRAP_LOAD()) return {statusResetRequired}u;"] ++ body ++
    ["  { uint32_t clv_ts = CLV_TRAP_LOAD(); if (clv_ts) return clv_ts; }"] ++
    (if f.results.isEmpty then [] else ["  *clv_out = clv_r;"]) ++ ["  return 0;", "}", ""])

/-- The C definition(s) of one function of the module (`emitCWith`, `emitCSplitWith`): an
atomic operation's builtin, the task runtime's mutex and executor calls, or `emitFunc`. -/
def funcDefLines (mc : MCtx) (funcs : Std.HashMap String (String × Func)) (wasm tasksPar : Bool)
    (cname : String) (f : Func) : Except String (List String) := do
  let simGuard := "#if defined(CLEVER_SIM) || defined(CLEVER_RT_SEQUENTIAL)"
  let locals : Std.HashMap LocalId Local := f.locals.foldl (fun h l => h.insert l.id l) {}
  let rtCall : Option String := match f.name with
    -- the state is passed on: a call that may write through `s` keeps the compiler from
    -- moving loads of the shared state across the lock (`s` is `aliased`, so any opaque call
    -- would; this one says so)
    | "clv$sched$lock" => some "clv_tasks_lock(STATE);"
    | "clv$sched$unlock" => some "clv_tasks_unlock(STATE);"
    | "clv$sched$waitid" => some "clv_tasks_wait_key(KEY);"
    | "clv$sched$waitptr" => some "clv_tasks_wait_key((uint64_t)(uintptr_t)KEY);"
    | "clv$sched$sigid" => some "clv_tasks_signal(KEY);"
    | "clv$sched$sigptr" => some "clv_tasks_signal((uint64_t)(uintptr_t)KEY);"
    | _ => none
  let pnames := f.params.map fun k => ((locals.get? k).map lname).getD "0"
  if f.name == Prim.Hw.rtPredName && !mc.hw.isEmpty then
    let sig ← signature cname f locals
    return [s!"/* Flow function {f.name}: does the CPU have the run-time group (SPEC-v1 §8.6) */",
      sig ++ " {", "  return (uint8_t)clv_hw_aes();", "}", ""]
  if let (false, some body) := (wasm, (Atomic.cBody? f.name pnames).orElse fun _ => Locked.cBody? f.name pnames) then
    -- an operation of `Atomic<T>` (SPEC-v3 §10.12): the C11 builtin, on every native build
    let sig ← signature cname f locals
    return [s!"/* Flow function {f.name}: one atomic step (SPEC-v3 §10.12) */",
      sig ++ " {", "  " ++ body, "}", ""]
  else if let (true, some call0) := (tasksPar, rtCall) then
    let sig ← signature cname f locals
    let key := match f.params[1]? with
      | some k => ((locals.get? k).map lname).getD "0"
      | none => "0"
    let st := match f.params[0]? with
      | some k => ((locals.get? k).map lname).getD "0"
      | none => "0"
    let call := (call0.replace "KEY" key).replace "STATE" st
    let ignores := pnames.map fun p => s!"  (void){p};"
    let elseIgnores := if (call0.splitOn "STATE").length > 1 then [] else [s!"  (void){st};"]
    return [s!"/* Flow function {f.name}: the task mutex (SPEC-v3 §10.9 C5) */",
      sig ++ " {", simGuard] ++ ignores ++ ["#else"] ++ elseIgnores ++ ["  " ++ call, "#endif", "}", ""]
  else if tasksPar && f.name == "clv$sched$waitstatus" then
    let sig ← signature cname f locals
    let st := match f.params[0]? with
      | some k => ((locals.get? k).map lname).getD "0"
      | none => "0"
    return ["/* Flow function clv$sched$waitstatus: 1 in sim/seq, 3 in native OS reactor */",
      sig ++ " {", s!"  (void){st};", simGuard, "  return 1u;", "#else", "  return 3u;", "#endif", "}", ""]
  else if tasksPar && f.name == "clv$sched$iokey" then
    -- a read wait bounded by a deadline: cleverlibc combines readiness and expiry
    -- (`clv_tasks_io_key`); the multi-core executor of `clever_rt.c` cannot, so it sleeps
    -- until the caller's poll deadline (the timer key) instead
    let sig ← signature cname f locals
    let nm (i : Nat) := match f.params[i]? with
      | some k => ((locals.get? k).map lname).getD "0"
      | none => "0"
    return ["/* Flow function clv$sched$iokey: a read wait bounded by a deadline */",
      sig ++ " {", s!"  (void){nm 0};", simGuard, s!"  (void){nm 2}; (void){nm 3};", s!"  return {nm 1};",
      "#elif defined(clv_tasks_io_key)", s!"  return clv_tasks_io_key({nm 1}, {nm 2}, {nm 3});",
      "#else", s!"  (void){nm 1}; (void){nm 2};", s!"  return {nm 3};", "#endif", "}", ""]
  else if tasksPar && f.name == "clv$sched$run" then
    let some (dname, _) := funcs.get? "clv$dispatch" | throw "C backend: a scheduler without `clv$dispatch`"
    let simName := cname ++ "_sim"
    let simSig ← signature simName f locals
    let sig ← signature cname f locals
    let some sp := f.params.head? | throw "C backend: `clv$sched$run` without a parameter"
    let some sl := locals.get? sp | throw "C backend: internal error"
    return ["static " ++ simSig ++ " __attribute__((unused));"] ++
      (← emitFunc mc simName f) ++
      ["/* clv$sched$run: seeded scheduler or native executor */",
       sig ++ " {", simGuard, s!"  {simName}({lname sl});", "#else",
       s!"  clv_tasks_run({lname sl}, (uint64_t (*)(uint64_t, uint8_t *, uint8_t *)){dname});",
       "#endif", "}", ""]
  else
    return (← emitFunc mc cname f)

/-! ## Secret data: erasure and DIT (SPEC-v1 §9.7) -/

/-- Is the Flow function `n` one of `Module.secretFns` (or code outlined from one: an
instance's `$impl` body, a `par` chunk `f$$par..`)? -/
def isSecretFn (secret : Std.HashSet String) (n : String) : Bool :=
  secret.contains n || secret.contains ((n.splitOn "$").headD n)

/-- The bytes of stack a call of `f` may use: `frameEstimate` along its deepest call path in
`m` (a recursive call counts once; `stackReserve` has the same walk). -/
partial def chainEstimate (m : Flow.Module) (f : Func) : Nat := Id.run do
  let byName : Std.HashMap String Func := m.funcs.foldl (fun h g => h.insert g.name g) {}
  let rec chain (n : String) (path : List String) : StateM (Std.HashMap String Nat) Nat := do
    if path.contains n then return 0
    let some g := byName.get? n | return 0
    if let some k := (← get).get? n then return k
    let mut best := 0
    for c in (CallGraph.callees g).eraseDups do best := max best (← chain c (n :: path))
    let k := frameEstimate g + best
    modify (·.insert n k)
    return k
  (chain f.name []).run' {}

/-- The erasure after a secret computation: at least 4 KiB, at most 64 KiB of stack. -/
def scrubBytes (est : Nat) : Nat := min 65536 (max 4096 (((est + 4095) / 4096) * 4096))

/-- The entry points of secret computations (SPEC-v1 §9.7): the functions of
`Module.secretFns` that are exported or called by a function that handles no secret data,
except `@hw` intrinsics and `@musttail` functions (whose frames are handed on). Each maps to
the bytes its wrapper erases after the call (`HostOpts.zeroize`, else 0); the second set is
those run with the DIT bit (`HostOpts.dit`, where `dit` allows it: native hosted C). Inner
secret functions need nothing of their own: their frames lie in the erased region. -/
def secretEntries (m : Flow.Module) (host : HostOpts) (dit : Bool) :
    Std.HashMap String Nat × Std.HashSet String :=
  if m.secretFns.isEmpty then ({}, {}) else
  let secret : Std.HashSet String := m.secretFns.foldl (·.insert ·) {}
  let isS (n : String) := isSecretFn secret n
  let fromPublic : Std.HashSet String := m.funcs.foldl (fun h g =>
    if isS g.name then h else (CallGraph.callees g).foldl (·.insert ·) h) {}
  let es := m.funcs.filter fun f => isS f.name && f.hw.isNone && !f.musttail &&
    (f.export_.isSome || fromPublic.contains f.name)
  let useDit := host.dit && dit
  if !host.zeroize && !useDit then ({}, {}) else
  let z : Std.HashMap String Nat := es.foldl (fun h f =>
    h.insert f.name (if host.zeroize then scrubBytes (chainEstimate m f) else 0)) {}
  let d : Std.HashSet String := if useDit then es.foldl (fun h f => h.insert f.name) {} else {}
  (z, d)

/-- The entries of `scrubFns` (with bytes to erase) whose erasure can be measured at run time
(`scrubMeasuredPrelude`): every function a call of the entry can reach is in the module and
records its stack pointer or is inlined into one that does. An entry that reaches code
outside the module (a host import, the task scheduler), the heap runtime or a `musttail`
function keeps its static amount: their frames record nothing. -/
partial def measuredEntries (m : Flow.Module) (scrubFns : Std.HashMap String Nat) : Std.HashSet String := Id.run do
  let byName : Std.HashMap String Func := m.funcs.foldl (fun h g => h.insert g.name g) {}
  let usesHeap (g : Func) : Bool := usesHeapRt (flatInsts g.body)
  -- memo: name ↦ every function it reaches is measurable
  let rec ok (n : String) (path : List String) : StateM (Std.HashMap String Bool) Bool := do
    if path.contains n then return true
    if let some b := (← get).get? n then return b
    let some g := byName.get? n | return false
    let mut good := !g.musttail && !usesHeap g
    if good then
      for c in (CallGraph.callees g).eraseDups do
        if !(← ok c (n :: path)) then good := false; break
    modify (·.insert n good)
    return good
  let mut memo : Std.HashMap String Bool := {}
  let mut out : Std.HashSet String := {}
  for (n, bytes) in scrubFns.toList do
    if bytes == 0 then continue
    let (b, memo') := (ok n []).run memo
    memo := memo'
    if b then out := out.insert n
  return out

/-- Run-time erasure (`measuredEntries`, hosted native C): the stack a secret computation
actually used, not an estimate. Every function that is not always inlined records its stack
pointer in `clv_scrub_low` (`CLV_SCRUB_MARK`, thread-local), after taking the address of a
local so that its frame is made before the read even when the compiler shrink-wraps the
prologue; the entry's wrapper sets the mark to its own stack pointer before the call
(`clv_scrub_enter`) and erases from the lowest mark, less `CLV_SCRUB_MARGIN` bytes (the
x86-64 red zone, C library leaves such as `memcpy`), up to its own frame
(`clv_stack_scrub(low, n)`), then gives an enclosing entry its mark back (`clv_scrub_leave`).
Unoptimized builds, whose frames are far larger than any estimate, are covered as well as
optimized ones. Off AArch64 and x86-64 (or with `-DCLV_SCRUB_STATIC`) the marks are empty and
`CLV_SCRUB_LOW()` is 0: the wrapper erases its static `n` bytes, as before. -/
def scrubMeasuredPrelude (wasm : Bool) : List String :=
  ["#if (defined(__aarch64__) || defined(__x86_64__)) && !defined(CLV_SCRUB_STATIC)",
   "#ifndef CLV_SCRUB_MARGIN",
   "#define CLV_SCRUB_MARGIN 512u",
   "#endif",
   "#ifdef CLV_SCRUB_SLOT",
   "#define clv_scrub_low (*CLV_SCRUB_SLOT)",
   "#else",
   "static _Thread_local uintptr_t clv_scrub_low;",
   "#endif",
   "#if defined(__aarch64__)",
   "#define CLV_SCRUB_SP(s, p) __asm__ __volatile__(\"mov %0, sp\" : \"=r\"(s) : \"r\"(p) : \"memory\")",
   "#else",
   "#define CLV_SCRUB_SP(s, p) __asm__ __volatile__(\"mov %%rsp, %0\" : \"=r\"(s) : \"r\"(p) : \"memory\")",
   "#endif",
   "/* the lower of two addresses without a branch (the checkers count every conditional branch) */",
   "static inline __attribute__((always_inline, unused)) uintptr_t clv_scrub_min(uintptr_t a, uintptr_t b) {",
   "  uintptr_t m = (uintptr_t)0 - (uintptr_t)(a < b);",
   "  return (a & m) | (b & ~m);",
   "}",
   "#define CLV_SCRUB_MARK() do { volatile uint8_t clv_sp_p = 0; uintptr_t clv_sp_s; \\",
   "  CLV_SCRUB_SP(clv_sp_s, &clv_sp_p); clv_scrub_low = clv_scrub_min(clv_sp_s, clv_scrub_low); } while (0)",
   "static inline __attribute__((always_inline, unused)) uintptr_t clv_scrub_enter(void) {",
   "  volatile uint8_t p = 0;",
   "  uintptr_t s;",
   "  CLV_SCRUB_SP(s, &p);",
   "  uintptr_t saved = clv_scrub_low;",
   "  clv_scrub_low = s;",
   "  return saved;",
   "}",
   "static inline __attribute__((always_inline, unused)) void clv_scrub_leave(uintptr_t saved) {",
   "  clv_scrub_low = clv_scrub_min(saved, clv_scrub_low);",
   "}",
   "#define CLV_SCRUB_LOW() (clv_scrub_low - CLV_SCRUB_MARGIN)",
   "#else",
   "#define CLV_SCRUB_MARK() ((void)0)",
   "static inline __attribute__((always_inline, unused)) uintptr_t clv_scrub_enter(void) { return 0; }",
   "static inline __attribute__((always_inline, unused)) void clv_scrub_leave(uintptr_t saved) { (void)saved; }",
   "#define CLV_SCRUB_LOW() ((uintptr_t)0)",
   "#endif",
   "/* `low` (run-time erasure): frames of 4 KiB below the caller, down past `low`, each erasing",
   "   its bytes at or above `low`. `low` 0: `n` bytes below the caller's stack pointer, in",
   "   frames of 4 KiB, one below the other, each zeroed on the way back. No alloca, no heap. */",
   "static __attribute__((noinline, unused)) void clv_stack_scrub(uintptr_t low, size_t n) {",
   "  uint8_t buf[4096];",
   "  if (low != 0u) {",
   "    uintptr_t b = (uintptr_t)buf;",
   "    if (b > low) clv_stack_scrub(low, 0u);",
   "    uintptr_t from = b < low ? low : b;",
   "    if (from < b + sizeof buf) clv_zeroize((void *)from, (size_t)(b + sizeof buf - from));",
   "    return;",
   "  }"] ++
  (if wasm then [
   "  size_t room = (size_t)(uintptr_t)buf;",
   "  room = room > 4096u ? room - 4096u : 0u;",
   "  if (n > room) n = room;"] else []) ++
  ["  if (n > sizeof buf) clv_stack_scrub(0u, n - sizeof buf);",
   "  clv_zeroize(buf, sizeof buf);",
   "}"]

/-- `clv_zeroize(p, n)`: `n` zero bytes at `p` that no optimizer may remove (the frame of a
function that handled secret data, erased before it returns). Hosted native C calls the C
library's erasure function, `memset_s` (Apple, C11 Annex K) or `explicit_bzero` (glibc ≥
2.25, the BSDs, musl), which the compiler cannot treat as a dead store; freestanding and
wasm32 C write the zeros with `__builtin_memset`. Either way an empty `asm` statement then
takes the pointer and clobbers memory, so the zeros are observable and stay
(`-DCLV_ZEROIZE_BUILTIN` forces the builtin route everywhere). -/
def zeroizePrelude (wasm freestanding : Bool) (measured : Bool := false) : List String :=
  let libc := !wasm && !freestanding
  ["/* Secret data (SPEC-v1 §9.7): a function that handled Secret<..> values erases its stack",
   "   buffers before every return. `clever c --no-zeroize-secrets` builds without it. */"] ++
  (if libc then [
   "#if !defined(CLV_ZEROIZE_BUILTIN) && defined(__APPLE__)",
   "extern int memset_s(void *, size_t, int, size_t);",
   "#define CLV_ZEROIZE_CALL(p, n) ((void)memset_s((p), (n), 0, (n)))",
   "#elif !defined(CLV_ZEROIZE_BUILTIN) && ((defined(__GLIBC__) && (__GLIBC__ > 2 || (__GLIBC__ == 2 && __GLIBC_MINOR__ >= 25))) || defined(__OpenBSD__) || defined(__FreeBSD__) || defined(__NetBSD__) || (defined(__linux__) && !defined(__GLIBC__)))",
   "extern void explicit_bzero(void *, size_t);",
   "#define CLV_ZEROIZE_CALL(p, n) explicit_bzero((p), (n))",
   "#else",
   "#define CLV_ZEROIZE_CALL(p, n) __builtin_memset((p), 0, (n))",
   "#endif"] else [
   "#define CLV_ZEROIZE_CALL(p, n) __builtin_memset((p), 0, (n))"]) ++
  ["static inline __attribute__((always_inline, unused)) void clv_zeroize(void *p, size_t n) {",
   "  CLV_ZEROIZE_CALL(p, n);",
   "  __asm__ __volatile__(\"\" : : \"r\"(p) : \"memory\");",
   "}"] ++
  (if measured then scrubMeasuredPrelude wasm else [
   "/* `n` bytes below the caller's stack pointer, where the frames of the call that just",
   "   returned were (every frame, spilled register and buffer of the secret computation):",
   "   frames of 4 KiB, one below the other (the call is not a tail call, so each frame stays",
   "   while the next is made), each zeroed on the way back. No alloca, no heap. */",
   "static __attribute__((noinline, unused)) void clv_stack_scrub(size_t n) {",
   "  uint8_t buf[4096];"] ++
  (if wasm then [
   "  /* wasm32 (`--stack-first`): the stack is the bottom of linear memory, so the room left",
   "     is the frame's address; keep 4 KiB of it */",
   "  size_t room = (size_t)(uintptr_t)buf;",
   "  room = room > 4096u ? room - 4096u : 0u;",
   "  if (n > room) n = room;"] else []) ++
  ["  if (n > sizeof buf) clv_stack_scrub(n - sizeof buf);",
   "  clv_zeroize(buf, sizeof buf);",
   "}"])

/-- `clv_dit_enter()` / `clv_dit_leave(s)` (`--dit`): set PSTATE.DIT (ARMv8.4 FEAT_DIT: the
CPU executes the data-processing instructions in data-independent time) and put back the
caller's value. The CPU's support is asked once (`hw.optional.arm.FEAT_DIT` on Apple
platforms, `HWCAP_DIT` on Linux); without it, or off AArch64, both are no-ops. The state
`s` is 0 when nothing was changed, else 1 plus the old DIT bit (bit 24). -/
def ditPrelude : List String := [
  "/* --dit (SPEC-v1 §9.7): exports that handle Secret<..> data run with PSTATE.DIT set. */",
  "#if defined(__aarch64__) && !defined(CLV_NO_DIT)",
  "#if defined(__APPLE__)",
  "#include <sys/sysctl.h>",
  "#elif defined(__linux__)",
  "#include <sys/auxv.h>",
  "#endif",
  "static int clv_dit_ok = -1;",
  "static __attribute__((noinline, cold, unused)) int clv_dit_probe(void) {",
  "  int ok = 0;",
  "#if defined(__APPLE__)",
  "  int v = 0; size_t n = sizeof v;",
  "  ok = sysctlbyname(\"hw.optional.arm.FEAT_DIT\", &v, &n, 0, 0) == 0 && v != 0;",
  "#elif defined(__linux__)",
  "  ok = (getauxval(AT_HWCAP) >> 24) & 1; /* HWCAP_DIT */",
  "#endif",
  "  __atomic_store_n(&clv_dit_ok, ok, __ATOMIC_RELAXED);",
  "  return ok;",
  "}",
  "static inline __attribute__((always_inline, unused)) uint64_t clv_dit_enter(void) {",
  "  int ok = __atomic_load_n(&clv_dit_ok, __ATOMIC_RELAXED);",
  "  if (__builtin_expect(ok < 0, 0)) ok = clv_dit_probe();",
  "  if (!ok) return 0;",
  "  uint64_t old;",
  "  __asm__ __volatile__(\"mrs %0, dit\" : \"=r\"(old) : : \"memory\");",
  "  __asm__ __volatile__(\"msr dit, #1\" : : : \"memory\");",
  "  return 1u | (old & (UINT64_C(1) << 24));",
  "}",
  "static inline __attribute__((always_inline, unused)) void clv_dit_leave(uint64_t s) {",
  "  if (s == 1u) __asm__ __volatile__(\"msr dit, #0\" : : : \"memory\");",
  "}",
  "#else",
  "static inline __attribute__((always_inline, unused)) uint64_t clv_dit_enter(void) { return 0; }",
  "static inline __attribute__((always_inline, unused)) void clv_dit_leave(uint64_t s) { (void)s; }",
  "#endif"]

/-! ## Hardware intrinsics chosen at run time (SPEC-v1 §8.6, `Prim.Hw.rtPrelude`) -/

/-- The name of a function's copy compiled for the instructions. -/
def hwCopyName (n : String) : String := n ++ "$hw"

/-- The name of a dispatcher's reference copy. -/
def hwRefName (n : String) : String := n ++ "$ref"

/-- Rename the callees of `xs` (`call` and `par`) by `r`. -/
partial def renameCalls (r : String → String) (xs : List Inst) : List Inst := xs.map fun i => match i with
  | .call k ds c as => .call k ds (r c) as
  | .par c x n => .par (r c) x n
  | .block l b => .block l (renameCalls r b)
  | .loop l b => .loop l (renameCalls r b)
  | .ite c t e => .ite c (renameCalls r t) (renameCalls r e)
  | .switch c w as d => .switch c w (as.map fun (ks, b) => (ks, renameCalls r b)) (renameCalls r d)
  | i => i

/-- `m` with the run-time group of `Prim.Hw.rtNames` printed twice. A function is *marked* if
it is one of those intrinsics or calls a marked function that C inlines (a `Vec` in its
signature, an `always_inline` intrinsic, `@inline(always)`: the rule of the prototypes); every
caller of an inlined marked function is then marked too, so the inlined code never crosses
from one copy to the other. Each marked `f` gets a copy `f$hw` that calls the `$hw` copies of
the marked functions and is printed with `Prim.Hw.rtTarget`. A marked function C does not
inline is a dispatcher: its body moves to `f$ref`, and `f` becomes
`if (clv$hw$aes()) return f$hw(..); return f$ref(..);` (a call, not a prologue in the
reference body, so the stack the call uses is one copy's frame and the secret-erasure
estimate, which sees both calls, holds). The copies keep the secrecy of their original.
Returns the module and the plan; `m` unchanged (and an empty plan) when no marked function
exists or one of them is `@musttail`. -/
def hwDispatch (m : Flow.Module) : Flow.Module × HwPlan := Id.run do
  let isVec (t : VTy) : Bool := t matches .vec ..
  let inlined (f : Func) : Bool := f.export_.isNone &&
    (f.results.any isVec || f.paramTys.any isVec || f.alwaysInline ||
     f.hw.any fun n => (Prim.Hw.find? n).any (·.alwaysInline))
  let byName : Std.HashMap String Func := m.funcs.foldl (fun h f => h.insert f.name f) {}
  let callers : Std.HashMap String (List String) := m.funcs.foldl (fun h f =>
    (CallGraph.callees f).eraseDups.foldl (fun h c => h.insert c (f.name :: h.getD c [])) h) {}
  let mut marked : Std.HashSet String := {}
  let mut todo : List String :=
    (m.funcs.filter fun f => f.hw.any Prim.Hw.rtMember).map (·.name)
  -- each function is expanded at most once
  for _ in [0:m.funcs.length + 1] do
    let mut next : List String := []
    for n in todo do
      if marked.contains n then continue
      marked := marked.insert n
      if (byName.get? n).any inlined then next := callers.getD n [] ++ next
    if next.isEmpty then break
    todo := next
  if marked.isEmpty || m.funcs.any (fun f => marked.contains f.name && f.musttail) then
    return (m, {})
  let dispatch : Std.HashSet String :=
    m.funcs.foldl (fun h f => if marked.contains f.name && !inlined f then h.insert f.name else h) {}
  let toHw (c : String) := if marked.contains c then hwCopyName c else c
  let toRef (c : String) := if dispatch.contains c then hwRefName c else c
  let pred : Func := { name := Prim.Hw.rtPredName, params := [], results := [.bv .w8], locals := [],
                       body := [.ret [.imm .w8 0]], alwaysInline := true }
  let secret : Std.HashSet String := m.secretFns.foldl (·.insert ·) {}
  let mut funcs : Array Func := #[]
  let mut copies : Std.HashSet String := {}
  let mut split : Std.HashSet String := {}
  let mut dispatchers : List (String × String × String) := []
  let mut secretFns := m.secretFns
  for f in m.funcs do
    if !marked.contains f.name then
      funcs := funcs.push f
      continue
    let hw : Func := { f with name := hwCopyName f.name, export_ := none,
                              body := renameCalls toHw f.body }
    copies := copies.insert hw.name
    let isS := isSecretFn secret f.name
    if isS then secretFns := secretFns ++ [hw.name]
    if !dispatch.contains f.name then
      funcs := (funcs.push { f with body := renameCalls toRef f.body }).push hw
      continue
    -- the dispatcher: the parameters, the probe's answer and the results
    let ref : Func := { f with name := hwRefName f.name, export_ := none,
                               body := renameCalls toRef f.body }
    if isS then secretFns := secretFns ++ [ref.name]
    split := (split.insert ref.name).insert hw.name
    dispatchers := dispatchers ++ [(f.name, ref.name, hw.name)]
    let paramLocals := f.locals.filter fun l => f.params.contains l.id
    let k0 := f.nextLocalId
    let p : Local := { id := k0, name := "hw", ty := .bv .w8 }
    let rs : List Local := f.results.zipIdx.map fun (t, k) => { id := k0 + 1 + k, name := s!"r{k}", ty := t }
    let args := f.params.map Operand.local
    let arm (callee : String) : List Inst :=
      [.call .direct (rs.map (·.id)) callee args, .ret (rs.map (.local ·.id))]
    let tramp : Func := { f with
      locals := paramLocals ++ [p] ++ rs, inline_ := false, alwaysInline := false, musttail := false,
      body := [.call .direct [p.id] Prim.Hw.rtPredName [], .ite (.local p.id) (arm hw.name) (arm ref.name)] }
    funcs := ((funcs.push tramp).push ref).push hw
  return ({ m with funcs := (funcs.push pred).toList, secretFns }, { copies, split, dispatchers })

/-- `m` with `@preserve_none` kept only where native C can honour it: never in the wasm32
dialect, and not on a function the runtime calls through a pointer of the default convention
(a `par` thunk, the scheduler's `clv$dispatch`). -/
def keepPreserveNone (wasm : Bool) (m : Flow.Module) : Flow.Module :=
  if !m.funcs.any (·.preserveNone) then m else
  let ptrCalled := (m.funcs.flatMap fun f => flatInsts f.body).filterMap fun
    | .par c _ _ => some c | _ => none
  { m with funcs := m.funcs.map fun f =>
      if f.preserveNone && (wasm || f.name == "clv$dispatch" || ptrCalled.contains f.name) then
        { f with preserveNone := false } else f }

/-- Print a legalized module as one self-contained C11 translation unit.

`.native` (`emitC`): the module must be legalized for `Target.c`; compiles with
`clang -std=c11 -O2 -c`.
* includes `<stdint.h>` / `<stdbool.h>` / `<stddef.h>`; `bv 1` ↦ `bool`, `bv 8/16/32/64` ↦
  `uint8_t … uint64_t`, `bv 128` ↦ `unsigned __int128`, `ptr` ↦ `uint8_t *` (memory accesses go
  through `__builtin_memcpy` helpers);
* `trap` ↦ `__builtin_trap()`; structured control ↦ `goto`/labels;
* exported functions are external symbols named by `export_`; all other functions are
  `static`, and those no export reaches are left out (`dropUnreachable`); imports become
  `extern` prototypes; data segments become `static const` arrays;
* identifiers are mangled to valid, collision-free C names.

`.wasm32`: the module must be legalized for `Target.wasm` (only `bv 32`, `bv 64`, `ptr`; no
`unsigned __int128`, no compiler runtime helpers). Same code shape, but freestanding (the
prelude defines `memcpy`/`memmove`/`memset`); every function gets a mangled C name, exports
carry `__attribute__((export_name(…)))` and imports `import_module`/`import_name`, so the
wasm names need not be C identifiers. Export names must be distinct and not `memory`,
`__heap_base` or `__data_end`, as in the direct backend.

Errors if the module was not legalized for the dialect's target, or is ill-formed (see the
module doc). -/
def emitCWith (dialect : Dialect) (m : Flow.Module) (count : Bool := false)
    (host : HostOpts := {}) (systemUnit := false) (linuxBare := false) (darwinBare := false) : Except String String := do
  let wasm := dialect == .wasm32
  let freestanding := host.freestanding
  if freestanding && wasm then throw "C backend: --freestanding is for `clever c`, not wasm32"
  if freestanding && count then throw "C backend: --freestanding cannot be combined with --count-checks"
  if freestanding && host.trapReturn then throw "C backend: --freestanding cannot be combined with --trap=return (freestanding code is trap-free)"
  if count && wasm then throw "C backend: --count-checks needs the native dialect"
  if host.heapHost && !wasm then
    throw "--heap=host is for the wasm targets (`clever wasm`, `clever wasm-c`): the heap comes from the Substrate allocator imports"
  if wasm then
    if m.target != some .wasm then throw "C backend (wasm32): module not legalized for target wasm"
  else if m.target != some .c then throw "C backend: module not legalized for target c"
  -- only what an export reaches: the unit is entered through its exports alone
  let m := keepPreserveNone wasm (dropUnreachable m)
  -- the AES group chosen at run time (SPEC-v1 §8.6): hosted native C only
  let (m, hwPlan) := if wasm || freestanding || linuxBare then (m, {}) else hwDispatch m
  let (scrubFns, ditFns) := secretEntries m host (dit := !wasm && !freestanding)
  -- run-time erasure: hosted native C in one unit (`scrubMeasuredPrelude`)
  let scrubMeasured := if wasm || freestanding then {} else measuredEntries m scrubFns
  -- `--trap=return` (SPEC-v3 §2.4): each export becomes an internal function behind a
  -- wrapper that returns the status; the heap ABI functions keep their signatures
  let abiNames := ["clv_bytes_new", "clv_bytes_data", "clv_bytes_len", "clv_drop"]
  let wrapped := if host.trapReturn then
      m.funcs.filterMap fun f => f.export_.bind fun e =>
        if abiNames.contains e then none else some (f.name, e)
    else []
  let m := if wrapped.isEmpty then m else
    { m with funcs := m.funcs.map fun f =>
        if (wrapped.lookup f.name).isSome then { f with export_ := none } else f }
  -- the recursive functions: each gets a stack check in native code (SPEC-v3 §2.5);
  -- in wasm32, recursive functions and their callees check that `__stack_pointer` stayed in
  -- `[__stack_low, __stack_high]` after the prologue (no wrapper or hidden parameter needed)
  let recs := stackGuarded m
  let guarded := if wasm then {} else recs
  let wasmStackCheck := if wasm then wasmStackChecked m recs else {}
  if freestanding && !wasm && !(CallGraph.recursive m).isEmpty then
    throw s!"C backend (--freestanding): recursion is forbidden in freestanding mode, there is no stack check (recursive: {", ".intercalate (CallGraph.recursiveNames m)})"
  let mayTrap := if host.trapReturn then trapClosure m (if wasm then wasmStackCheck else guarded) else {}
  let mut globals : Std.HashMap String Unit := {}
  let mut imports : Std.HashMap String (String × Import) := {}
  for (im, k) in m.imports.zipIdx do
    let cname ←
      if wasm then
        if imports.contains im.name then throw s!"C backend (wasm32): duplicate import `{im.name}`"
        unless plainString im.name && plainString im.module do
          throw s!"C backend (wasm32): import `{im.module}.{im.name}` has an unprintable name"
        pure s!"clv_i{k}_{sanitize im.name}"
      else
        unless validSymbol im.name do
          throw s!"C backend: import name `{im.name}` is not a usable C identifier (invalid or reserved)"
        if globals.contains im.name then throw s!"C backend: duplicate symbol `{im.name}`"
        pure (importCName im)
    globals := globals.insert cname ()
    imports := imports.insert im.name (cname, im)
  let mut funcs : Std.HashMap String (String × Func) := {}
  let mut exportNames : Std.HashMap String Unit :=
    if wasm then (["memory", "__heap_base", "__data_end"].foldl (·.insert · ())) {} else {}
  for (f, k) in m.funcs.zipIdx do
    if funcs.contains f.name then throw s!"C backend: duplicate function `{f.name}`"
    let cname ← match f.export_, wasm with
      | some e, true =>
        unless plainString e do
          throw s!"C backend (wasm32): export name `{e}` is not printable"
        if exportNames.contains e then throw s!"C backend (wasm32): duplicate export `{e}`"
        exportNames := exportNames.insert e ()
        pure s!"clv_f{k}_{sanitize f.name}"
      | some e, false =>
        -- the host ABI of heap values (SPEC-v3 §2.4) is the one `clv_` export
        let abi := ["clv_bytes_new", "clv_bytes_data", "clv_bytes_len", "clv_drop"].contains e
        if !validSymbol e && !abi then
          throw s!"C backend: export name `{e}` is not a usable C identifier (invalid or reserved)"
        else if globals.contains e then throw s!"C backend: duplicate symbol `{e}`"
        else pure e
      | none, _ => pure s!"{if systemUnit then "clv_sys" else "clv_f"}{k}_{sanitize f.name}"
    globals := globals.insert cname ()
    funcs := funcs.insert f.name (cname, f)
  let mut datas : Std.HashMap String String := {}
  for (d, k) in m.datas.zipIdx do
    if datas.contains d.name then throw s!"C backend: duplicate data segment `{d.name}`"
    datas := datas.insert d.name s!"clv_d{k}_{sanitize d.name}"
  let fidx : Std.HashMap String Nat := m.funcs.zipIdx.foldl (fun h (f, k) => h.insert f.name k) {}
  let dataAlign : Std.HashMap String Nat :=
    m.datas.foldl (fun h d => h.insert d.name (nextPow2 (max d.align 1))) {}
  let mc : MCtx := { funcs, imports, datas, dataAlign, wasm, freestanding,
                     debugFile := host.debugFile,
                     count := if count then some fidx else none,
                     trapRet := host.trapReturn, mayTrap, guarded, wasmStackCheck,
                     funcList := if m.funcs.any (·.musttail) then m.funcs else [],
                     scrubFns, ditFns, scrubMeasured, scrubMarks := !scrubMeasured.isEmpty,
                     hw := hwPlan }
  -- structs for multi-result functions / imports
  let multi := (m.funcs.map (·.results) ++ m.imports.map (·.results)).filter (·.length ≥ 2)
  let mut structNames : List String := []
  let mut structs : List String := []
  for rs in multi do
    let n := retTyName rs
    unless structNames.contains n do
      structNames := structNames ++ [n]
      let fields := rs.zipIdx.map fun (t, k) => declare t s!"r{k}" ++ ";"
      structs := structs ++ [n ++ " { " ++ " ".intercalate fields ++ " };"]
  -- prototypes
  let mut protos : List String := []
  let mut exportSigs : List String := []
  for f in m.funcs do
    let some (cname, _) := funcs.get? f.name | throw "C backend: internal error"
    let locals : Std.HashMap LocalId Local := f.locals.foldl (fun h l => h.insert l.id l) {}
    let sig ← signature cname f locals
    let fsAttr := (if freestanding then "CLV_FREESTANDING_FN " else "") ++ hwAttr hwPlan f.name
    match f.export_ with
    | some e =>
      if wasm then
        let cold := if f.cold then "cold, noinline, " else ""
        protos := protos ++ [s!"__attribute__(({cold}export_name(\"{e}\"))) {sig};"]
        exportSigs := exportSigs ++ [s!"{e}: {sig};" ++ (if f.sret then "  (sret)" else "")]
      else
        let linkage := if linuxBare && systemUnit && (e == "sysio_boot" || e == "sysio_worker" || e == "sysio_thread" || e == "sysio_bzero" ||
              ["sysio_memcpy", "sysio_memmove", "sysio_memset", "sysio_memcmp", "sysio_strlen"].contains e)
            then "__attribute__((used)) "
            else if systemUnit && e.startsWith "sysio_" then "static __attribute__((unused)) " else ""
        let asmName := if linuxBare && systemUnit && (e.startsWith "sysio_mem" || e == "sysio_strlen" || e == "sysio_bzero")
            then " __asm__(\"" ++ (if darwinBare then "_" else "") ++ (e.drop 6).toString ++ "\")" else ""
        protos := protos ++ [linkage ++ fsAttr ++ sig ++ asmName ++ (if f.cold then " __attribute__((cold, noinline));" else ";")]
        exportSigs := exportSigs ++ [sig ++ ";" ++ (if f.sret then "  (sret)" else "")]
    | none =>
      -- a function that takes or returns a `Vec` is always inlined (SPEC-v1 §4.7): a call
      -- would pass vectors through the ABI and hide them from the caller's schedule
      let isVec (t : VTy) : Bool := t matches .vec ..
      -- and so is a small `@hw` intrinsic wrapper (such as scalar CRC-32), so tight loops inline
      -- directly to the instruction with zero call overhead
      let hwInline := f.hw.any fun n => (Prim.Hw.find? n).any (·.alwaysInline)
      if f.results.any isVec || f.paramTys.any isVec || hwInline then
        protos := protos ++ ["static inline " ++ fsAttr ++ sig ++ " __attribute__((unused, always_inline));"]
      else
        let attrs := ", ".intercalate ("unused" :: layoutAttrs f)
        protos := protos ++ [(if f.alwaysInline then "static inline " else "static ") ++ fsAttr ++ sig ++
          s!" __attribute__(({attrs}));"]
    if guarded.contains f.name then
      -- the body of a function with a stack check (`guardName`) has its layout attributes too
      let attrs := ", ".intercalate ("unused" :: layoutAttrs f)
      protos := protos ++ ["static " ++ hwAttr hwPlan f.name ++ (← guardSignature cname f locals) ++ s!" __attribute__(({attrs}));"]
  let allInsts0 := m.funcs.flatMap fun f => flatInsts f.body
  let usedExt : Std.HashMap String Unit := allInsts0.foldl (fun h i => match i with
    | .call .extern _ n _ => h.insert n () | _ => h) {}
  let extImports := m.imports.filter fun im =>
    !isMmioSymbol im.name && (!(freestanding || systemUnit || linuxBare) || usedExt.contains im.name)
  if freestanding && !extImports.isEmpty then
    throw s!"C backend (--freestanding): forbidden external imports: {", ".intercalate (extImports.map (·.name))}"
  let importSig (im : Import) (cname : String) : String :=
    let ps := if im.params.isEmpty then "void"
      else ", ".intercalate (im.params.zipIdx.map fun (t, k) => declare t s!"a{k}")
    s!"{retTyName im.results} {cname}({ps})"
  let importSigs := extImports.map fun im =>
    importSig im ((imports.get? im.name).map (·.1) |>.getD im.name)
  let importDecls := if wasm then
      extImports.zip importSigs |>.map fun (im, sig) =>
        s!"__attribute__((import_module(\"{im.module}\"), import_name(\"{im.name}\"))) extern {sig};"
    else
      (if extImports.any (fun im => im.fixed.isSome || isHostImport im) then hostImportPrelude else []) ++
      (extImports.zip importSigs |>.map fun (im, sig) => match im.fixed with
        | some k => variadicImportDecl im k
        | none =>
          if darwinBare && systemUnit && im.name.startsWith "sysabi_darwin_" then
            let symbol := (im.name.drop 14).toString
            let decl := if ["openat", "fcntl"].contains symbol then
              let parts := sig.splitOn ", "
              ", ".intercalate parts.dropLast ++ ", ...)"
            else sig
            "extern " ++ decl ++ " __asm__(\"_" ++ symbol ++ "\");"
          else if systemUnit then "static " ++ sig ++ ";"
          else hostImportDecl im sig)
  let importDoc := if wasm then
      extImports.zip importSigs |>.map fun (im, sig) => s!"{im.module}.{im.name}: {sig}"
    else extImports.map fun im => match im.fixed with
      | some k =>
        let fixed := (im.params.take k).zipIdx.map fun (t, i) => declare t s!"a{i}"
        s!"{retTyName im.results} {im.name}({", ".intercalate (fixed ++ ["..."])})"
      | none => importSig im im.name
  -- data segments (only referenced ones, to stay warning-free)
  let refs := m.funcs.flatMap (dataRefs ·.body)
  let dataLines := m.datas.zipIdx.flatMap fun (d, k) =>
    if refs.contains d.name then emitData s!"clv_d{k}_{sanitize d.name}" d else []
  -- bodies
  -- the multi-core executor of suspend tasks (SPEC-v3 §10.9 C5): native C without
  -- `--trap=return` runs the tasks on the runtime's threads unless built with `-DCLEVER_SIM`
  -- (or `-DCLEVER_RT_SEQUENTIAL`), which keeps the seeded scheduler of the Flow module
  let tasksPar := !wasm && !freestanding && !host.trapReturn && m.funcs.any (·.name == "clv$sched$run")
  if freestanding && m.funcs.any (·.name == "clv$sched$run") then
    throw "C backend (--freestanding): suspend/task runtime is forbidden in freestanding mode"
  -- every function on its own, in parallel tasks, in module order (the first error is the error)
  let defs ← Par.parMapE (fun f => do
    let some (cname, _) := funcs.get? f.name | throw "C backend: internal error"
    if linuxBare && (f.name == Locked.lockFn || f.name == Locked.unlockFn) then
      let locals : Std.HashMap LocalId Local := f.locals.foldl (fun h l => h.insert l.id l) {}
      let some p := f.params.head?.bind locals.get? | throw "missing lock address"
      let op := if f.name == Locked.lockFn then "sysio_lock" else "sysio_unlock"
      pure [(← signature cname f locals) ++ " { " ++ op ++ "(" ++ lname p ++ "); }"]
    else
      funcDefLines mc funcs wasm tasksPar cname f) m.funcs.toArray
  let mut bodies : List String := defs.toList.flatten
  -- `--trap=return`: the export wrappers, `clv_trap_status` and `clv_reset`
  if host.trapReturn then
    for ((fname, e), k) in wrapped.zipIdx do
      let some (cname, f) := funcs.get? fname | throw "C backend: internal error"
      if !wasm && (!validSymbol e || globals.contains e) then
        throw s!"C backend: export name `{e}` is not a usable C identifier (invalid, reserved or taken)"
      let (sig, lines) ← trapWrapper (if wasm then s!"clv_x{k}_{sanitize e}" else e) cname f
      if wasm then
        bodies := bodies ++ [s!"__attribute__((export_name(\"{e}\"))) {sig};"] ++ lines
        exportSigs := exportSigs ++ [s!"{e}: {sig};"]
      else
        bodies := bodies ++ lines
        exportSigs := exportSigs ++ [sig ++ ";"]
    let heapReset := usesHeapRt (flatInsts (m.funcs.flatMap (·.body)))
    let arenaReset := usesArenas (flatInsts (m.funcs.flatMap (·.body)))
    let attr (e : String) := if wasm then s!"__attribute__((export_name(\"{e}\"))) " else ""
    bodies := bodies ++ [
      "/* --trap=return (SPEC-v3 §2.4): the status of the trapped call, 0 when none */",
      attr "clv_trap_status" ++ "uint32_t clv_trap_status(void) { return CLV_TRAP_LOAD(); }",
      "/* the host must call this after a trap, before the next call: it frees every live heap",
      "   block and restores the state right after initialisation */",
      attr "clv_reset" ++ "void clv_reset(void) {" ++ (if arenaReset then " clv_arena_reset();" else "") ++
        (if heapReset then " clv_heap_reset();" else "") ++
        " CLV_TRAP_CLEAR(); }", ""]
    exportSigs := exportSigs ++ ["uint32_t clv_trap_status(void);", "void clv_reset(void);"]
  let header := if wasm then wasm32AbiComment exportSigs importDoc ++ wasm32Prelude
    else if freestanding then freestandingAbiComment exportSigs ++ freestandingPrelude
    else if linuxBare then []
    else abiComment exportSigs importDoc ++ runtimePrelude
  -- v1 extras, printed only for modules that use them (v0 programs print as before)
  let allInsts := m.funcs.flatMap fun f => flatInsts f.body
  let hasMmio := allInsts.any fun | .call .extern _ n _ => isMmioSymbol n | _ => false
  let prims := (allInsts.filterMap fun | .prim _ p _ => some p | _ => none).eraseDups
  let vecPrims := prims.filterMap fun | .vec p => some p | _ => none
  let vecTys := ((m.funcs.flatMap fun f => f.locals.filterMap fun l => match l.ty with
    | .vec lane n => some (lane, n) | _ => none) ++ vecPrims.flatMap VecPrim.cTypes).eraseDups
  let parFns := (allInsts.filterMap fun | .par c _ _ => some c | _ => none).eraseDups
  let parNames := parFns.filterMap fun c => (funcs.get? c).map (·.1)
  let extras :=
    (if hasMmio then mmioPrelude else []) ++
    (if vecTys.isEmpty then [] else
      (if wasm then [simd128Marker] else []) ++
      vecTys.flatMap (fun (l, n) => VecPrim.cTypedefs l n) ++ [""]) ++
    (let p := Prim.cPrelude wasm prims (headers := !linuxBare); if p.isEmpty then [] else p ++ [""]) ++
    (if allInsts.any (· matches .assume ..) then assumePrelude freestanding ++ [""] else []) ++
    (if !wasm && m.funcs.any (·.musttail) && bodies.any (fun l => (l.splitOn "CLV_MUSTTAIL").length > 1) then
      musttailPrelude ++ [""] else []) ++
    (if m.funcs.any (fun f => f.musttail && guarded.contains f.name) then
      musttailCCPrelude ++ [""] else []) ++
    (if !wasm && m.funcs.any (·.preserveNone) then preserveNonePrelude ++ [""] else []) ++
    (if host.trapReturn then trapPrelude wasm else []) ++
    (if scrubFns.isEmpty || scrubFns.fold (fun z _ n => z && n == 0) true then [] else
      zeroizePrelude wasm (freestanding || linuxBare) (measured := !scrubMeasured.isEmpty) ++ [""]) ++
    (if ditFns.isEmpty then [] else ditPrelude ++ [""]) ++
    (if !linuxBare && usesHeapRt allInsts then
      if host.trapReturn || host.heapHost then heapHostPrelude m host (usesArenas allInsts)
      else (if tasksPar then ["#define CLV_HEAP_TASKS 1"] else []) ++ heapPrelude m (usesArenas allInsts)
     else []) ++
    -- SPEC-v2 §1.7: a `--check-elisions` build is a test build; it must check its assumptions
    (if allInsts.any (fun | .assume _ o => o.startsWith "elided:" | _ => false) then
      ["#ifndef CLEVER_CHECK_ASSUMES",
       "#error \"built with --check-elisions: compile with -DCLEVER_CHECK_ASSUMES\"",
       "#endif", ""] else []) ++
    (if !wasmStackCheck.isEmpty then stackPreludeWasm
     else if !linuxBare && !guarded.isEmpty then stackPrelude (stackReserve m guarded)
     else []) ++
    (if wasm then
       let need := wasmStaticStack m
       let eff := if host.debugFile.isSome then 2 * need else need
       -- `need` counts one turn of a recursion. Unoptimized frames are several times larger, so
       -- a depth that the program reaches without `-g` would not fit in 64 KiB: 1 MiB
       let eff := if host.debugFile.isSome && !wasmStackCheck.isEmpty then max eff 1048576 else eff
       -- SPEC-v3 §2.5: with `@limits(stack = N)` the real stack is at least 8 × N + 1 MiB
       let eff := if m.limits.abstractStack.isSome then max eff m.limits.stack else eff
       if eff > 65536 then
         let pages := ((eff + 65535) / 65536) * 65536
         [s!"{wasmStackSizePrefix}{pages} */", ""]
       else []
     else []) ++
    (if parNames.isEmpty || wasm || linuxBare then [] else parPrelude ++ [""]) ++
    (if tasksPar && !linuxBare then tasksPrelude ++ [""] else []) ++
    (let hws := (m.funcs.filterMap (·.hw)).eraseDups.filterMap Prim.Hw.find?
     if hws.isEmpty || linuxBare then [] else
       (if hwPlan.isEmpty then [] else Prim.Hw.rtPrelude) ++
       (if hws.any (·.usesNeon) then VecPrim.neonInclude else []) ++
       (if hws.any (·.usesAcle) then Prim.Hw.acleInclude else []) ++
       (if hws.any (fun h => h.x86.any (!·.usesImmintrin)) then Prim.Hw.wmmInclude else []) ++
       (if hws.any (fun h => h.x86.any (·.usesImmintrin)) then VecPrim.immintrinInclude else []) ++
       (if hws.any (·.usesSse42) then Prim.Hw.nmmInclude else []) ++
       Prim.Hw.report hws (rt := !hwPlan.isEmpty) ++ [""])
  let parTramps := if wasm then [] else parNames.flatMap fun c =>
    [s!"static void clv_par_{c}(void *ctx, uint64_t lo, uint64_t hi) \{ {c}((uint8_t *)ctx, lo, hi); }", ""]
  let header := header ++ extras ++ (if count then countingPrelude m else [])
  let lines := (if systemUnit then extras else header) ++
    (if structs.isEmpty then [] else structs ++ [""]) ++
    (if importDecls.isEmpty then [] else importDecls ++ [""]) ++
    (if protos.isEmpty then [] else protos ++ [""]) ++
    parTramps ++ dataLines ++ bodies
  let lines := match host.debugFile with
    | some f => spreadLines f host.debugCFile lines
    | none => lines
  return "\n".intercalate lines

/-- Print a module legalized for `Target.c` as hosted C11 (`emitCWith .native`). -/
def emitC (m : Flow.Module) : Except String String := emitCWith .native m

/-- The counting build of `emitC` (`clever c --count-checks`, SPEC-v2 §7.3). -/
def emitCCounting (m : Flow.Module) : Except String String := emitCWith .native m (count := true)

/-! ## Split units (`clever build`, `clever c --exe --split-units`)

`emitCSplitWith` prints the same module as `emitCWith` as several C translation units that
compile in parallel and are cached one by one (`Clever/Pkg/Build.lean`):

* `sharedH` — the prelude every unit includes: the base runtime helpers (`clv_ld*`,
  `clv_st*`, ...), the stack-check prelude, the task runtime's declarations and the prototypes
  of the heap runtime's entry points. It depends only on module-wide features (does the
  module allocate, recurse, run tasks), so it rarely changes.
* `dataC` — every data segment, named by a hash of its contents (`clv_d_<hash8>_<name>`).
* units — the functions, grouped by the package their name comes from (`pkg::...`; the root
  package's own names form `main`, compiler-made `clv$...` names `rt_fns`), large packages
  sharded into `2^k` buckets by a hash of the function name, and every function of more than
  `giantInsts` Flow instructions in a unit of its own. Each unit declares only what it
  uses: the prototypes of its callees, the data segments and imports it reads, its own
  multi-result structs, primitives and vector types; functions that are always inlined
  (vector signatures, `@inline(always)`, small `@hw` wrappers) are copied into each unit that
  calls them.
* one runtime unit `rt` (in `units`) — the heap runtime (one heap for the whole program,
  behind `clv_halloc` / `clv_hfree` / `clv_hrealloc` with hidden visibility) and the stack
  reserve.

**Content-stable names.** Every non-exported function is `clv_u_<hash8 of its name>_<name>`,
never a positional index: adding or removing a function changes no other function's
symbol, so an edit changes only the unit that holds the edited function (and the units that
copy it, when it is always inlined); every other unit's text, and so its object file, stays
byte-for-byte the same.

Not available (an error; callers fall back to `emitCWith`): the wasm32 dialect, `--trap=return`,
`--heap=host`, `--count-checks` and `-g` (`#line`).
-/

/-- The split C of a module (see the section doc). -/
structure SplitC where
  sharedH    : String
  dataC      : String
  /-- (unit stem, text), the runtime unit `rt` included. -/
  units      : List (String × String)
  exportSigs : List String
  /-- Export name ↦ its C prototype (for the entry point of an executable). -/
  exportProtos : List (String × String) := []
  /-- Does the program use `par for` or the task executor (`runtime/clever_rt.c`)? -/
  needsRt    : Bool := false
  /-- Does it run suspend tasks on the multi-core executor (`CLV_TASKS_RUNTIME`)? -/
  tasksPar   : Bool := false

/-- The unit group of a function: the package part of its global name, with the module's
path for a module of a package (`mlib::/net::f`: `pkg_mlib__net`), so editing one module
leaves the other modules' objects cached. -/
def splitGroup (name : String) : String :=
  if name.startsWith "clv$" then "rt_fns" else
  match name.splitOn "::" with
  | [_] => "main"
  | p :: m :: _ :: _ =>
    if m.startsWith "/" then "pkg_" ++ sanitize (p.replace "/" "_") ++ "_" ++ sanitize (m.replace "/" "_")
    else "pkg_" ++ sanitize (p.replace "/" "_")
  | p :: _ => "pkg_" ++ sanitize (p.replace "/" "_")
  | [] => "main"

/-- A content-stable C name for a non-exported function. -/
def splitName (name : String) : String :=
  let s := sanitize name
  let s := if s.length > 48 then (s.take 48).toString else s
  s!"clv_u_{Hash.Fast.short8 name}_{s}"

/-- `static _Alignas(..) const uint8_t` of `emitData`, with external (hidden) linkage. -/
def emitDataShared (cname : String) (d : DataSeg) : List String :=
  (emitData cname d).map fun l =>
    if l.startsWith "static _Alignas(" then
      "__attribute__((visibility(\"hidden\"))) " ++ (l.drop 7).toString
    else l

def dataDecl (cname : String) (d : DataSeg) : String :=
  s!"extern _Alignas({nextPow2 (max d.align 1)}) const uint8_t {cname}[{max d.bytes.size 1}] __attribute__((visibility(\"hidden\")));"

/-- Flow instructions above which a function gets a split unit of its own. -/
def giantInsts : Nat := 1500

def emitCSplitWith (dialect : Dialect) (m : Flow.Module) (host : HostOpts := {})
    (maxFnsPerUnit : Nat := 32) : Except String SplitC := do
  let wasm := dialect == .wasm32
  let freestanding := host.freestanding
  if wasm then throw "split units: the wasm32 dialect is one unit"
  if host.trapReturn || host.heapHost then throw "split units: not with --trap=return or --heap=host"
  if host.debugFile.isSome then throw "split units: not with -g"
  if m.target != some .c then throw "C backend: module not legalized for target c"
  let m := keepPreserveNone false (dropUnreachable m)
  let (m, hwPlan) := if freestanding then (m, {}) else hwDispatch m
  let (scrubFns, ditFns) := secretEntries m host (dit := !freestanding)
  let guarded := stackGuarded m
  if freestanding && !(CallGraph.recursive m).isEmpty then
    throw s!"C backend (--freestanding): recursion is forbidden in freestanding mode, there is no stack check (recursive: {", ".intercalate (CallGraph.recursiveNames m)})"
  let mut globals : Std.HashMap String Unit := {}
  let mut imports : Std.HashMap String (String × Import) := {}
  for im in m.imports do
    unless validSymbol im.name do
      throw s!"C backend: import name `{im.name}` is not a usable C identifier (invalid or reserved)"
    if globals.contains im.name then throw s!"C backend: duplicate symbol `{im.name}`"
    globals := globals.insert im.name ()
    imports := imports.insert im.name (importCName im, im)
  let mut funcs : Std.HashMap String (String × Func) := {}
  for f in m.funcs do
    if funcs.contains f.name then throw s!"C backend: duplicate function `{f.name}`"
    let cname ← match f.export_ with
      | some e =>
        let abi := ["clv_bytes_new", "clv_bytes_data", "clv_bytes_len", "clv_drop"].contains e
        if !validSymbol e && !abi then
          throw s!"C backend: export name `{e}` is not a usable C identifier (invalid or reserved)"
        else if globals.contains e then throw s!"C backend: duplicate symbol `{e}`"
        else pure e
      | none =>
        let n := splitName f.name
        if globals.contains n then throw s!"C backend: duplicate symbol `{n}`"
        pure n
    globals := globals.insert cname ()
    funcs := funcs.insert f.name (cname, f)
  let mut datas : Std.HashMap String String := {}
  for d in m.datas do
    if datas.contains d.name then throw s!"C backend: duplicate data segment `{d.name}`"
    let h := Hash.Fast.hexBytes (⟨d.bytes⟩ : ByteArray) ++ s!"/{d.align}/{d.name}"
    datas := datas.insert d.name s!"clv_d_{Hash.Fast.short8 h}_{sanitize d.name}"
  let dataAlign : Std.HashMap String Nat :=
    m.datas.foldl (fun h d => h.insert d.name (nextPow2 (max d.align 1))) {}
  let mc : MCtx := { funcs, imports, datas, dataAlign, wasm := false, freestanding,
                     count := none, trapRet := false, mayTrap := {}, guarded,
                     funcList := if m.funcs.any (·.musttail) then m.funcs else [],
                     scrubFns, ditFns, hw := hwPlan }
  let fsAttr0 := if freestanding then "CLV_FREESTANDING_FN " else ""
  let isVec (t : VTy) : Bool := t matches .vec ..
  -- functions copied into every unit that calls them
  let inlineCopy (f : Func) : Bool :=
    f.export_.isNone && !guarded.contains f.name &&
      (f.results.any isVec || f.paramTys.any isVec ||
       f.hw.any (fun n => (Prim.Hw.find? n).any (·.alwaysInline)) || f.alwaysInline)
  -- prototypes
  let mut protoOf : Std.HashMap String (List String) := {}
  let mut exportSigs : List String := []
  let mut exportProtos : List (String × String) := []
  for f in m.funcs do
    let some (cname, _) := funcs.get? f.name | throw "C backend: internal error"
    let locals : Std.HashMap LocalId Local := f.locals.foldl (fun h l => h.insert l.id l) {}
    let sig ← signature cname f locals
    let fsAttr := fsAttr0 ++ hwAttr hwPlan f.name
    let mut ps : List String := []
    match f.export_ with
    | some e =>
      let p := fsAttr ++ sig ++ (if f.cold then " __attribute__((cold, noinline));" else ";")
      ps := [p]
      exportSigs := exportSigs ++ [sig ++ ";" ++ (if f.sret then "  (sret)" else "")]
      exportProtos := exportProtos ++ [(e, p)]
    | none =>
      let hwInline := f.hw.any fun n => (Prim.Hw.find? n).any (·.alwaysInline)
      if inlineCopy f then
        if f.results.any isVec || f.paramTys.any isVec || hwInline then
          ps := ["static inline " ++ fsAttr ++ sig ++ " __attribute__((unused, always_inline));"]
        else
          let attrs := ", ".intercalate ("unused" :: layoutAttrs f)
          ps := ["static inline " ++ fsAttr ++ sig ++ s!" __attribute__(({attrs}));"]
      else
        let attrs := ", ".intercalate ("unused" :: "visibility(\"hidden\")" ::
          (layoutAttrs f).filter (· != "always_inline"))
        ps := [fsAttr ++ sig ++ s!" __attribute__(({attrs}));"]
    if guarded.contains f.name then
      let attrs := ", ".intercalate ("unused" :: "visibility(\"hidden\")" ::
        (layoutAttrs f).filter (· != "always_inline"))
      ps := ps ++ [hwAttr hwPlan f.name ++ (← guardSignature cname f locals) ++ s!" __attribute__(({attrs}));"]
    protoOf := protoOf.insert f.name ps
  let tasksPar := !freestanding && m.funcs.any (·.name == "clv$sched$run")
  if freestanding && m.funcs.any (·.name == "clv$sched$run") then
    throw "C backend (--freestanding): suspend/task runtime is forbidden in freestanding mode"
  let allInsts0 := m.funcs.flatMap fun f => flatInsts f.body
  let usesHeap := usesHeapRt allInsts0
  let arenas := usesArenas allInsts0
  if freestanding then
    let usedExt := allInsts0.filterMap fun | .call .extern _ n _ => some n | _ => none
    let bad := m.imports.filter fun im => !isMmioSymbol im.name && usedExt.contains im.name
    unless bad.isEmpty do
      throw s!"C backend (--freestanding): forbidden external imports: {", ".intercalate (bad.map (·.name))}"
  let importSig (im : Import) : String :=
    let ps := if im.params.isEmpty then "void"
      else ", ".intercalate (im.params.zipIdx.map fun (t, k) => declare t s!"a{k}")
    s!"{retTyName im.results} {importCName im}({ps})"
  -- the shared header
  let reserve := if guarded.isEmpty then 0 else stackReserve m guarded
  let stackLines := if guarded.isEmpty then [] else
    (stackPrelude reserve).map fun l =>
      if l.startsWith "#define CLV_STACK_RESERVE " then
        "extern const size_t clv_stack_reserve_bytes __attribute__((visibility(\"hidden\")));\n#define CLV_STACK_RESERVE ((size_t)(clv_stack_reserve_bytes * CLV_STACK_SCALE))"
      else l
  let heapDecls := if !usesHeap then [] else
    ["/* the heap runtime (one heap per program): runtime unit `rt` */",
     "#ifndef CLV_SPLIT_RT_UNIT",
     "uint8_t *clv_halloc(uint64_t size, uint32_t align) __attribute__((visibility(\"hidden\")));",
     "void clv_hfree(uint8_t *p) __attribute__((visibility(\"hidden\")));",
     "uint8_t *clv_hrealloc(uint8_t *p, uint64_t size) __attribute__((visibility(\"hidden\")));"] ++
    (if arenas then
      ["uint32_t clv_arena_enter(void) __attribute__((visibility(\"hidden\")));",
       "void clv_arena_exit(uint32_t d) __attribute__((visibility(\"hidden\")));"] else []) ++
    ["#endif", ""]
  let sharedLines :=
    ["/* Clever split-unit build: the header every unit of this program includes */",
     "#ifndef CLEVER_SPLIT_SHARED_H", "#define CLEVER_SPLIT_SHARED_H"] ++
    (if freestanding then freestandingPrelude else runtimePrelude) ++
    assumePrelude freestanding ++ [""] ++
    (if m.funcs.any (fun f => f.musttail && guarded.contains f.name) then
      musttailCCPrelude ++ [""] else []) ++
    heapDecls ++ stackLines ++
    (if tasksPar then tasksPrelude ++ [""] else []) ++
    (if scrubFns.isEmpty || scrubFns.fold (fun z _ n => z && n == 0) true then [] else
      zeroizePrelude false freestanding ++ [""]) ++
    (if ditFns.isEmpty then [] else ditPrelude ++ [""]) ++
    ["#endif"]
  let sharedH := "\n".intercalate sharedLines ++ "\n"
  -- the data unit
  let dataLines := m.datas.flatMap fun d =>
    match datas.get? d.name with
    | some c => emitDataShared c d
    | none => []
  let dataC := "\n".intercalate (["/* Clever split-unit build: data segments */",
    "#include \"shared.h\"", ""] ++ dataLines) ++ "\n"
  -- the runtime unit
  let rtLines := ["/* Clever split-unit build: the runtime unit */",
    "#define CLV_SPLIT_RT_UNIT 1", "#include \"shared.h\"", ""] ++
    (if guarded.isEmpty then [] else
      [s!"__attribute__((visibility(\"hidden\"))) const size_t clv_stack_reserve_bytes = {reserve}u;", ""]) ++
    (if !usesHeap then [] else
      ["#define clv_halloc clv_halloc_impl", "#define clv_hfree clv_hfree_impl",
       "#define clv_hrealloc clv_hrealloc_impl"] ++
      (if arenas then ["#define clv_arena_enter clv_arena_enter_impl",
        "#define clv_arena_exit clv_arena_exit_impl"] else []) ++
      (if tasksPar then ["#define CLV_HEAP_TASKS 1"] else []) ++ heapPrelude m arenas ++
      (if arenas then ["#undef clv_arena_enter", "#undef clv_arena_exit",
        "__attribute__((visibility(\"hidden\"))) uint32_t clv_arena_enter(void) { return clv_arena_enter_impl(); }",
        "__attribute__((visibility(\"hidden\"))) void clv_arena_exit(uint32_t d) { clv_arena_exit_impl(d); }"]
       else []) ++
      ["#undef clv_halloc", "#undef clv_hfree", "#undef clv_hrealloc",
       "__attribute__((visibility(\"hidden\"))) uint8_t *clv_halloc(uint64_t size, uint32_t align) { return clv_halloc_impl(size, align); }",
       "__attribute__((visibility(\"hidden\"))) void clv_hfree(uint8_t *p) { clv_hfree_impl(p); }",
       "__attribute__((visibility(\"hidden\"))) uint8_t *clv_hrealloc(uint8_t *p, uint64_t size) { return clv_hrealloc_impl(p, size); }",
       ""]) ++
    ["typedef int clv_rt_unit_nonempty;"]
  -- assign functions to units
  let byName : Std.HashMap String Func := m.funcs.foldl (fun h f => h.insert f.name f) {}
  let placed := m.funcs.filter (!inlineCopy ·)
  -- each placed function's group and whether it is giant, computed once (in parallel)
  let info : Array (Func × String × Bool) := Par.parMap (fun f =>
      (f, splitGroup f.name, (flatInsts f.body).length > giantInsts)) placed.toArray
  -- `eraseDups` (first occurrences, in order) through a set
  let dedup (xs : Array String) : Array String :=
    (xs.foldl (fun (seen, out) x => if seen.contains x then (seen, out) else (seen.insert x, out.push x))
      ((∅ : Std.HashSet String), (#[] : Array String))).2
  let groups := dedup (info.map (·.2.1))
  let mut unitOf : Std.HashMap String String := {}
  -- a very large function gets a unit of its own (named by its name's hash): it compiles in
  -- parallel with the rest, and an edit beside it does not recompile it
  for (f, g, giant) in info do
    if giant then unitOf := unitOf.insert f.name s!"{g}_x{Hash.Fast.short8 f.name}"
  -- the other functions of each group, in order
  let mut byGroup : Std.HashMap String (Array Func) := {}
  for (f, g, giant) in info do
    if !giant then byGroup := byGroup.insert g ((byGroup.getD g #[]).push f)
  for g in groups do
    let fs := byGroup.getD g #[]
    let mut b := 1
    while fs.size > b * (max maxFnsPerUnit 1) do b := b * 2
    for f in fs do
      let k := if b == 1 then 0 else ((Hash.Fast.lanes f.name.toUTF8).1.toNat % b)
      unitOf := unitOf.insert f.name (if b == 1 then g else s!"{g}_{k}")
  let unitNames := ((dedup (placed.toArray.map fun f => unitOf.getD f.name "main")).qsort (· < ·)).toList
  -- the functions of each unit, in order (each unit filtered every placed function before)
  let mut byUnit : Std.HashMap String (Array Func) := {}
  for f in placed do
    let u := unitOf.getD f.name ""
    byUnit := byUnit.insert u ((byUnit.getD u #[]).push f)
  -- each unit on its own (in parallel tasks; the units stay in name order, and the first
  -- error in that order is the error)
  let mkUnit (u : String) : Except String (String × String) := do
    let defs := ((byUnit.getD u #[]).qsort (fun a b => a.name < b.name)).toList
    -- the inline copies this unit needs, transitively
    let mut copies : Std.HashSet String := {}
    let mut todo : List String := defs.flatMap (callees ·.body)
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail
      if copies.contains n then continue
      if let some g := byName.get? n then
        if inlineCopy g then
          copies := copies.insert n
          todo := callees g.body ++ todo
    let copyFs := ((m.funcs.filter (copies.contains ·.name)).toArray.qsort (fun a b => a.name < b.name)).toList
    let here := defs ++ copyFs
    let insts := here.flatMap fun f => flatInsts f.body
    let calls := (here.flatMap (callees ·.body)).eraseDups
    let declared := ((here.map (·.name) ++ calls).eraseDups.toArray.qsort (· < ·)).toList
    let protos := declared.flatMap fun n => protoOf.getD n []
    -- structs of multi-result functions and imports the unit declares
    let extUsed := (insts.filterMap fun | .call .extern _ n _ => some n | _ => none).eraseDups
    let ims := m.imports.filter fun im => extUsed.contains im.name && !isMmioSymbol im.name
    let multi := ((declared.filterMap fun n => (byName.get? n).map (·.results)) ++ ims.map (·.results)).filter (·.length ≥ 2)
    let mut structNames : List String := []
    let mut structs : List String := []
    for rs in multi do
      let n := retTyName rs
      unless structNames.contains n do
        structNames := structNames ++ [n]
        let fields := rs.zipIdx.map fun (t, k) => declare t s!"r{k}" ++ ";"
        structs := structs ++ [n ++ " { " ++ " ".intercalate fields ++ " };"]
    let importDecls := (if ims.any (fun im => im.fixed.isSome || isHostImport im) then hostImportPrelude else []) ++
      ims.map fun im => match im.fixed with
        | some k => variadicImportDecl im k
        | none => hostImportDecl im (importSig im)
    let dataUsed := (insts.filterMap fun | .dataAddr _ s => some s | _ => none).eraseDups
    let dataDecls := m.datas.filterMap fun d =>
      if dataUsed.contains d.name then (datas.get? d.name).map (dataDecl · d) else none
    let mut bodies : List String := []
    for f in copyFs ++ defs do
      let some (cname, _) := funcs.get? f.name | throw "C backend: internal error"
      bodies := bodies ++ (← funcDefLines mc funcs false tasksPar cname f)
    let hasMmio := insts.any fun | .call .extern _ n _ => isMmioSymbol n | _ => false
    let prims := (insts.filterMap fun | .prim _ p _ => some p | _ => none).eraseDups
    let vecPrims := prims.filterMap fun | .vec p => some p | _ => none
    let vecTys := ((here.flatMap fun f => f.locals.filterMap fun l => match l.ty with
      | .vec lane n => some (lane, n) | _ => none) ++ vecPrims.flatMap VecPrim.cTypes).eraseDups
    let parFns := (insts.filterMap fun | .par c _ _ => some c | _ => none).eraseDups
    let parNames := parFns.filterMap fun c => (funcs.get? c).map (·.1)
    let hws := (here.filterMap (·.hw)).eraseDups.filterMap Prim.Hw.find?
    let extras :=
      (if hasMmio then mmioPrelude else []) ++
      (if vecTys.isEmpty then [] else vecTys.flatMap (fun (l, n) => VecPrim.cTypedefs l n) ++ [""]) ++
      (let p := Prim.cPrelude false prims; if p.isEmpty then [] else p ++ [""]) ++
      (if m.funcs.any (·.musttail) && bodies.any (fun l => (l.splitOn "CLV_MUSTTAIL").length > 1) then
        musttailPrelude ++ [""] else []) ++
      (if m.funcs.any (·.preserveNone) then preserveNonePrelude ++ [""] else []) ++
      (if insts.any (fun | .assume _ o => o.startsWith "elided:" | _ => false) then
        ["#ifndef CLEVER_CHECK_ASSUMES",
         "#error \"built with --check-elisions: compile with -DCLEVER_CHECK_ASSUMES\"",
         "#endif", ""] else []) ++
      (if parNames.isEmpty then [] else parPrelude ++ [""]) ++
      -- a unit that declares a `$hw` copy or calls the probe has the run-time prelude
      (if hwPlan.isEmpty || !(declared.any (fun n => hwPlan.copies.contains n || hwPlan.split.contains n) || declared.contains Prim.Hw.rtPredName)
       then [] else Prim.Hw.rtPrelude ++ [""]) ++
      (if hws.isEmpty then [] else
        (if hws.any (·.usesNeon) then VecPrim.neonInclude else []) ++
        (if hws.any (·.usesAcle) then Prim.Hw.acleInclude else []) ++
        (if hws.any (fun h => h.x86.any (!·.usesImmintrin)) then Prim.Hw.wmmInclude else []) ++
        (if hws.any (fun h => h.x86.any (·.usesImmintrin)) then VecPrim.immintrinInclude else []) ++
        (if hws.any (·.usesSse42) then Prim.Hw.nmmInclude else []) ++
        Prim.Hw.report hws (rt := !hwPlan.isEmpty) ++ [""])
    let parTramps := parNames.flatMap fun c =>
      [s!"static void clv_par_{c}(void *ctx, uint64_t lo, uint64_t hi) \{ {c}((uint8_t *)ctx, lo, hi); }", ""]
    let lines := [s!"/* Clever split-unit build: unit {u} */", "#include \"shared.h\"", ""] ++ extras ++
      (if structs.isEmpty then [] else structs ++ [""]) ++
      (if importDecls.isEmpty then [] else importDecls ++ [""]) ++
      (if dataDecls.isEmpty then [] else dataDecls ++ [""]) ++
      (if protos.isEmpty then [] else protos ++ [""]) ++
      parTramps ++ bodies
    return (u, "\n".intercalate lines ++ "\n")
  let units := (← Par.parMapE mkUnit unitNames.toArray (minChunk := 1)).toList
  let rtUnit := ("rt", "\n".intercalate rtLines ++ "\n")
  let needsRt := !freestanding && (allInsts0.any (· matches .par ..) || tasksPar)
  return { sharedH, dataC, units := units ++ [rtUnit], exportSigs, exportProtos, needsRt, tasksPar }

end Clever.Backend.C
