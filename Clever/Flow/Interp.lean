import Clever.Core.Core
import Clever.Flow.IR
import Std.Data.HashSet

/-!
# Clever.Flow.Interp — reference semantics of Flow

Owner: interpreter component. **This file defines what Clever programs mean**: every backend
must agree with it bit for bit (differential tests), and the Lean model must match it.

Two layers:
* the Flow machine (`Val`, `Outcome`, `callFunc`): runs any Flow module (legalized or not)
  on a flat byte memory, following exactly the semantics documented in `IR.lean`, accepting
  both the exact and the relaxed forms (*Typing rules*: result widths of comparisons and
  loads come from the dst local's type; conditions are true iff nonzero);
* the host interface (`runFunction`): calls a function with Core-level `Value` arguments,
  marshalling aggregates into memory per the Lower calling convention, and converting results
  back. This is what `clever run` and the differential test runner use.

## How it works
`callFunc` first **checks and compiles** the whole module (`compileModule`): every local,
label, callee, data segment and operand type is resolved and checked against the typing rules
of `IR.lean` (exact and relaxed forms), and every temp (`mutable = false`) must have at most
one defining instruction. An ill-formed module is an error (`"Interp: ill-formed Flow: …"`),
never a trap. The compiled form (`CInst`: labels → branch depths, callees → indices, operands
→ local indices or preconverted immediates, `zext`/`dataAddr` → `mov`) is then executed by a
tree-walking machine whose locals are an `Array RV` and whose memory is one `ByteArray`.

## Values
Bitvectors of width `w ≤ 64` are held in one `UInt64` (`RV.v lo 0`), `w = 128` in two limbs
(`RV.v lo hi`); pointers are byte addresses in `lo`. Every value written into a `bv w` local is
`< 2^w` (ops mask their result; parameters, immediates, loads and host results are checked),
so ops can assume in-range operands. A local that was never written holds `RV.undef`; reading
it is an error (it means Lower/Legalize broke the dominance rule). The readable `Nat`
definitions `binNat` / `notNat` are the specification of every op (SMT-LIB `QF_BV`); the fast
`UInt64` paths are tested against them (`Clever/Tests/Interp.lean`), and proved equal for the
ops `Clever/Flow/InterpFastProofs.lean` lists.

This machine is the reference. `clever run`, comptime and scripts run the same programs on the
fast interpreter, `Clever/Flow/InterpFast.lean` (SPEC-v3 §6.11), which gives every call it
does not finish itself back to `callFuncWith` here; `clever run --interp=spec` runs this one.
`exec` is `partial`; `Clever/Flow/SchedSem.lean` restates it as a total function on Flow
(using the value and memory functions below) for the scheduler's proofs.

## Memory model
One flat little-endian byte memory: `[0, mem.size)` holds the caller's buffers (the `mem`
argument of `callFunc`), then the data segments (each aligned to its `align`, read-only), then
the stack (16-aligned). `alloca` bumps the stack pointer (aligned to its `align`) and
zero-fills; the stack pointer is restored when the function returns. Every access must lie
below the current stack pointer (so freed frames are inaccessible), must not write a data
segment; violations are errors. No access has an alignment requirement (v1, see `IR.lean`).
Loading a `w1` requires the byte to be 0 or 1; storing a `w1` stores `v mod 2`. A `copyBytes`
whose ranges overlap and an `assume` whose condition is 0 are errors too: both mean a compiler
(or proof) bug, never a trap.

## Budget, externs, depth
Every executed instruction (and every loop back edge) costs one unit of fuel; running out is
the error `"Interp: out of fuel …"`. Calls to imports go to `Config.host` (default: error).
The call depth is bounded by `Config.maxDepth`: the call that exceeds it is the trap
`stack overflow` (SPEC-v3 §2.5). The limit is the interpreter's own, not part of a program's
meaning: compiled code takes the same trap at a depth that depends on the build.
-/

namespace Clever.Flow.Interp

/-! ## Public values -/

/-- Runtime values of the Flow machine. -/
inductive Val where
  /-- Bitvector of width `w`; invariant `n < 2^w`. -/
  | bv (w : W) (n : Nat)
  /-- A byte address in the machine's memory. -/
  | ptr (addr : Nat)
  /-- A vector: lanes of `lane` bits, lane 0 first. -/
  | vec (lane : W) (lanes : Array Nat)
  deriving Repr, BEq, Inhabited

namespace Val

/-- Does the value have Flow type `t` (and is it in range)? -/
def hasTy : Val → VTy → Bool
  | .bv w n, .bv w' => w == w' && n < w.modulus
  | .ptr _, .ptr => true
  | .vec l xs, .vec l' n => l == l' && xs.size == n && xs.all (· < l.modulus)
  | _, _ => false

def toString : Val → String
  | .bv w n => s!"{n}:{w}"
  | .ptr a => s!"ptr {a}"
  | .vec l xs => s!"{xs}:{l}"

instance : ToString Val := ⟨Val.toString⟩

end Val

/-- Result of executing a Flow function. -/
inductive Outcome where
  | returned (vals : List Val)
  | trapped (reason : TrapReason)
  deriving Repr, BEq, Inhabited

instance : ToString Outcome := ⟨fun
  | .returned vs => s!"returned {vs}"
  | .trapped r => s!"trap: {r}"⟩

/-- A host implementation of imports: called with the import's name, its arguments (typed
per the `Import`'s `params`) and the whole current memory; returns the outcome (results typed
per `results`, or a trap) and the new memory (same size). -/
abbrev ExternFn := String → List Val → ByteArray → Except String (Outcome × ByteArray)

/-- The default host: every import call is an error. -/
def noHost : ExternFn := fun n _ _ =>
  .error s!"Interp: call of extern `{n}` (no host function provided)"

/-- A directory entry which can be listed but whose contents the interpreter
must never open (a link, special file, or inaccessible file/directory). -/
structure OpaqueEntry where
  path : String
  kind : Nat
  size : Nat
  deriving Inhabited

/-- The world a run of `main` sees (SPEC-v3 §4.4, §4.9): the standard input, and the seeds
of the deterministic clock and randomness (`clever run --clock T --seed S`). The members of
the standard capabilities are the interpreter's host functions over it (`ioCall`). -/
structure World where
  input : ByteArray := .empty
  /-- For live stdin only. Preserve the boundaries of completed reads on replay. -/
  inputOpen : Bool := false
  inputEnds : Array Nat := #[]
  /-- Why the input ends where it does: 0 at its real end, else the error number of the read. -/
  inputError : Nat := 0
  /-- Standard output and error, when the host could not write them: the position of the first
  byte that did not go, and the error number. -/
  outFault : Option (Nat × Nat) := none
  errFault : Option (Nat × Nat) := none
  clock : Nat := 0
  seed  : Nat := 0
  /-- The program's arguments (`Io.args`). -/
  args  : Array ByteArray := #[]
  /-- Online logical processors, fixed for this run. -/
  cpus : Nat := 1
  opaqueEntries : Array OpaqueEntry := #[]
  links : Array (String × Nat) := #[]
  /-- The files and directories under the run's root (`clever run --root DIR` loads them;
  without it the file system starts empty), by relative path (`a/b.txt`). -/
  files : Array (String × ByteArray) := #[]
  dirs  : Array String := #[]
  /-- The network oracle (`--net FILE`): the bytes each peer sends, one entry per connection
  in the order connections are made (connected or accepted). -/
  peers : Array ByteArray := #[]
  /-- The environment (`Io.args.env`): `clever run --env NAME=VALUE`, nothing else, so a run
  does not depend on the interpreter's own environment. -/
  env : Array (String × ByteArray) := #[]
  /-- When each file and directory of `files` and `dirs` was last modified (wall-clock
  nanoseconds; `clever run --root` reads them from the tree). A file the run writes is
  modified at `clock`. -/
  mtimes : Array (String × Nat) := #[]
  /-- The permission bits of files and directories (`clever run --root` reads them from the
  tree). One without an entry has what `umask` leaves of 0o666, a directory of 0o777. The bits
  are kept and reported, not enforced: the run may open every file of the tree. -/
  modes : Array (String × Nat) := #[]
  umask : Nat := 0o022
  deriving Inhabited

/-- A network handle of the oracle network: a listener, or a connection with the peer's
bytes and how many were received. -/
inductive NetH where
  | listener (port : Nat)
  /-- A connection to the oracle's peer number `idx`; `shut` once its write half is closed. -/
  | conn (bytes : ByteArray) (pos : Nat) (idx : Nat) (shut : Bool)
  /-- A readiness poller (SPEC-v3 §4.13). -/
  | poller
  /-- A UDP socket bound to `port`. -/
  | udp (port : Nat)
  deriving Inhabited

/-- A scan belongs to the opening view. Closing only requires its identity,
but every operation that uses the directory requires a live view. -/
structure ScanHandle where
  view : Nat
  path : String
  pos : Nat := 0
  done : Bool := false
  deriving Inhabited

/-- What the standard capabilities changed in the world during a run: the file system (from
the world's, on the first file operation), the open files and directories, the network. -/
structure WState where
  /-- Nonzero when execution suspended at an unsatisfied stdin request. -/
  inputRequest : Nat := 0
  /-- The error number of the first read of standard input that failed. -/
  inFault : Nat := 0
  /-- How much was written to standard output (error) at each `Out.error` of it. The host
  writes after the run, so an answer is a guess that nothing failed, which it then checks. -/
  outAsked : Array Nat := #[]
  errAsked : Array Nat := #[]
  fsInit : Bool := false
  files  : Array (String × ByteArray) := #[]
  dirs   : Array String := #[]
  /-- Directory handle `k` ↦ its path (`""`: the root), `none` once released (`Fs.release`). -/
  dirH   : Array (Option String) := #[some ""]
  /-- File handle `k + 1` ↦ (path, position, mode), `none` once closed. -/
  fileH  : Array (Option (String × Nat × Nat)) := #[]
  /-- Listing `k + 1` (`Fs.scanOpen`), `none` once closed. -/
  scanH : Array (Option ScanHandle) := #[]
  /-- Mapping `k + 1` ↦ (path, contents) (`Fs.withMappedFile`), `none` once released; the path
  is `""` once the file has no name any more. -/
  mapH   : Array (Option (String × ByteArray)) := #[]
  /-- Network handle `k + 1`. -/
  netH   : Array (Option NetH) := #[]
  /-- The next peer of the oracle. -/
  peer   : Nat := 0
  /-- Watched network handles: handle ↦ (poller, interest). -/
  netW   : Array (Nat × Nat × Nat) := #[]
  /-- Modification times of the paths written during the run (the world's `mtimes` else). -/
  mtimes : Array (String × Nat) := #[]
  /-- Permission bits, as the world's `modes`, with those the run gave. -/
  modes  : Array (String × Nat) := #[]
  /-- Deterministic simulated MMIO register memory: physical address ↦ byte value. -/
  mmio   : Array (Nat × UInt8) := #[]
  deriving Inhabited

/-- Interpreter configuration. -/
structure Config where
  /-- Maximum number of executed instructions. -/
  fuel     : Nat := 100000000
  /-- Implementation of imports. -/
  host     : ExternFn := noHost
  /-- Maximum call depth (nested Flow calls); one more is the trap `stack overflow`. -/
  maxDepth : Nat := 100000
  /-- The world of a run of `main` (`none`: the standard capabilities are unavailable). -/
  world    : Option World := none

/-! ## Specification of the ops (SMT-LIB `QF_BV` on naturals)

Operands are assumed `< 2^w`. These definitions are normative; the fast machine below must
agree with them (tested). -/

/-- `op` at width `w` on `a b < 2^w`. Comparisons return 0/1. -/
def binNat (op : BinOp) (w : W) (a b : Nat) : Nat :=
  let m := w.modulus
  let k := w.bits
  match op with
  | .add => (a + b) % m
  | .sub => (a + (m - b % m)) % m
  | .mul => (a * b) % m
  | .mulhiU => (a * b) / m % m
  | .udiv => if b = 0 then m - 1 else a / b
  | .urem => if b = 0 then a else a % b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl => if b ≥ k then 0 else (a <<< b) % m
  | .lshr => if b ≥ k then 0 else a >>> b
  | .rotl => let s := b % k; ((a <<< s) ||| (a >>> (k - s))) % m
  | .rotr => let s := b % k; ((a >>> s) ||| (a <<< (k - s))) % m
  | .eq => (decide (a = b)).toNat
  | .ne => (decide (a ≠ b)).toNat
  | .ult => (decide (a < b)).toNat
  | .ule => (decide (a ≤ b)).toNat
  | .ugt => (decide (a > b)).toNat
  | .uge => (decide (a ≥ b)).toNat
  | .sdiv => sdivNat w a b
  | .srem => sremNat w a b
  | .ashr => w.ofInt (w.sval a >>> (min b k))
  | .slt => (decide (w.sval a < w.sval b)).toNat
  | .sle => (decide (w.sval a ≤ w.sval b)).toNat
  | .sgt => (decide (w.sval a > w.sval b)).toNat
  | .sge => (decide (w.sval a ≥ w.sval b)).toNat
  | .mulhiS => w.ofInt ((w.sval a * w.sval b) >>> k)
where
  /-- SMT-LIB `bvsdiv` (= Lean's `BitVec.sdiv`): unsigned division of the magnitudes, negated
  when exactly one operand is negative; `udiv x 0 = 2^w - 1` as for `udiv`. -/
  sdivNat (w : W) (a b : Nat) : Nat :=
    let m := w.modulus
    let neg (x : Nat) : Nat := (m - x % m) % m
    let ud (x y : Nat) : Nat := if y = 0 then m - 1 else x / y
    let na := decide (a ≥ w.minBits)
    let nb := decide (b ≥ w.minBits)
    match na, nb with
    | false, false => ud a b
    | true, false => neg (ud (neg a) b)
    | false, true => neg (ud a (neg b))
    | true, true => ud (neg a) (neg b)
  /-- SMT-LIB `bvsrem` (= `BitVec.srem`): the remainder takes the dividend's sign;
  `urem x 0 = x`. -/
  sremNat (w : W) (a b : Nat) : Nat :=
    let m := w.modulus
    let neg (x : Nat) : Nat := (m - x % m) % m
    let ur (x y : Nat) : Nat := if y = 0 then x else x % y
    let na := decide (a ≥ w.minBits)
    let nb := decide (b ≥ w.minBits)
    match na, nb with
    | false, false => ur a b
    | true, false => neg (ur (neg a) b)
    | false, true => ur a (neg b)
    | true, true => neg (ur (neg a) (neg b))

/-- `sext` from `f` to `t` of `a < 2^f`. -/
def sextNat (f t : W) (a : Nat) : Nat := t.ofInt (f.sval a)

/-- Bitwise not at width `w` (`a < 2^w`). -/
def notNat (w : W) (a : Nat) : Nat := w.mask - a % w.modulus

/-! ## Machine values -/

/-- Machine representation of a value: `v lo hi` is `lo + 2^64·hi` (`hi = 0` unless the local
is `bv 128`; pointers are `v addr 0`). `undef` marks a local not yet written. -/
inductive RV where
  | undef
  | v (lo hi : UInt64)
  /-- A `vec` local: its lanes, lane 0 first, each below `2^lane.bits`. -/
  | vec (lanes : Array Nat)
  deriving Inhabited, BEq, Repr

namespace RV

def ofNat (n : Nat) : RV := .v (UInt64.ofNat n) (UInt64.ofNat (n >>> 64))

def toNat : RV → Nat
  | .undef => 0
  | .v lo hi => (hi.toNat <<< 64) + lo.toNat
  | .vec _ => 0

def zero : RV := .v 0 0
def one : RV := .v 1 0

@[inline] def ofBool (b : Bool) : RV := if b then one else zero

@[inline] def isTrue : RV → Bool
  | .v lo hi => lo != 0 || hi != 0
  | _ => false

def ofVal : Val → RV
  | .bv _ n => ofNat n
  | .ptr a => ofNat a
  | .vec _ xs => .vec xs

def toVal : VTy → RV → Val
  | .bv w, r => .bv w r.toNat
  | .ptr, r => .ptr r.toNat
  | .vec l _, .vec xs => .vec l xs
  | .vec l _, _ => .vec l #[]

/-- As an argument of a primitive of Flow type `t`. -/
def toPVal : VTy → RV → PVal
  | .vec l _, .vec xs => .vec l xs
  | .vec l _, _ => .vec l #[]
  | .bv w, r => .bv w r.toNat
  | .ptr, r => .bv .w64 r.toNat

def ofPVal : PVal → RV
  | .bv _ n => ofNat n
  | .vec _ xs => .vec xs

end RV

/-- `2^w - 1` as a `UInt64` (for `w ≤ 64`). -/
@[inline] def maskU (w : W) : UInt64 :=
  match w with
  | .w1 => 1 | .w8 => 0xFF | .w16 => 0xFFFF | .w32 => 0xFFFFFFFF
  | .w64 | .w128 => 0xFFFFFFFFFFFFFFFF

@[inline] def bitsU (w : W) : UInt64 :=
  match w with
  | .w1 => 1 | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64 | .w128 => 128

/-- High 64 bits of the 128-bit product of two `UInt64`s (schoolbook on 32-bit halves). -/
@[inline] def mulhi64 (a b : UInt64) : UInt64 :=
  let a0 := a &&& 0xFFFFFFFF
  let a1 := a >>> 32
  let b0 := b &&& 0xFFFFFFFF
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& 0xFFFFFFFF) + (p10 &&& 0xFFFFFFFF)
  p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)

/-- A Boolean as a word (0 or 1). -/
@[inline] def b2u (b : Bool) : UInt64 := if b then 1 else 0

/-- `op` at width `w ≤ 64` on in-range operands (agrees with `binNat`). -/
def bin64 (op : BinOp) (w : W) (a b : UInt64) : UInt64 :=
  let m := maskU w
  let k := bitsU w
  match op with
  | .add => (a + b) &&& m
  | .sub => (a - b) &&& m
  | .mul => (a * b) &&& m
  | .mulhiU => if k == 64 then mulhi64 a b else (a * b) >>> k
  | .udiv => if b == 0 then m else a / b
  | .urem => if b == 0 then a else a % b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl => if b ≥ k then 0 else (a <<< b) &&& m
  | .lshr => if b ≥ k then 0 else a >>> b
  | .rotl =>
    let s := b % k
    if s == 0 then a else ((a <<< s) ||| (a >>> (k - s))) &&& m
  | .rotr =>
    let s := b % k
    if s == 0 then a else ((a >>> s) ||| (a <<< (k - s))) &&& m
  | .eq => b2u (a == b)
  | .ne => b2u (a != b)
  | .ult => b2u (a < b)
  | .ule => b2u (a ≤ b)
  | .ugt => b2u (a > b)
  | .uge => b2u (a ≥ b)
  | .slt => b2u (sx w a < sx w b)
  | .sle => b2u (sx w a ≤ sx w b)
  | .sgt => b2u (sx w a > sx w b)
  | .sge => b2u (sx w a ≥ sx w b)
  | .ashr =>
    -- `sx` is the value sign-extended to 64 bits with the sign bit flipped; undo the flip
    let v := sx w a ^^^ 0x8000000000000000
    let neg := v >>> 63 == 1
    let s := if b ≥ k then 63 else b
    let r := if neg then ~~~((~~~v) >>> s) else v >>> s
    r &&& m
  | .sdiv | .srem | .mulhiS => UInt64.ofNat (binNat op w a.toNat b.toNat)
where
  /-- The two's-complement value of `x < 2^w` as a 64-bit word with its sign bit flipped,
  so that unsigned order on the results is signed order on the inputs. -/
  sx (w : W) (x : UInt64) : UInt64 :=
    let s : UInt64 := 1 <<< (bitsU w - 1)
    (((x ^^^ s) - s) ^^^ 0x8000000000000000)

/-- `op` at width 128 (limbs `lo hi`; agrees with `binNat`). Common ops use limb arithmetic,
the rest go through `binNat`. -/
def bin128 (op : BinOp) (alo ahi blo bhi : UInt64) : RV :=
  let ltU := ahi < bhi || (ahi == bhi && alo < blo)
  let eqU := ahi == bhi && alo == blo
  match op with
  | .add =>
    let lo := alo + blo
    .v lo (ahi + bhi + b2u (lo < alo))
  | .sub => .v (alo - blo) (ahi - bhi - b2u (alo < blo))
  | .and => .v (alo &&& blo) (ahi &&& bhi)
  | .or => .v (alo ||| blo) (ahi ||| bhi)
  | .xor => .v (alo ^^^ blo) (ahi ^^^ bhi)
  | .eq => RV.ofBool eqU
  | .ne => RV.ofBool (!eqU)
  | .ult => RV.ofBool ltU
  | .ule => RV.ofBool (ltU || eqU)
  | .ugt => RV.ofBool (!(ltU || eqU))
  | .uge => RV.ofBool (!ltU)
  | _ =>
    RV.ofNat (binNat op .w128 ((ahi.toNat <<< 64) + alo.toNat) ((bhi.toNat <<< 64) + blo.toNat))

@[inline] def binRV (op : BinOp) (w : W) (alo ahi blo bhi : UInt64) : RV :=
  match w with
  | .w128 => bin128 op alo ahi blo bhi
  | _ => .v (bin64 op w alo blo) 0

@[inline] def notRV (w : W) (lo hi : UInt64) : RV :=
  match w with
  | .w128 => .v (~~~lo) (~~~hi)
  | _ => .v ((~~~lo) &&& maskU w) 0

@[inline] def truncRV (w : W) (lo hi : UInt64) : RV :=
  match w with
  | .w128 => .v lo hi
  | _ => .v (lo &&& maskU w) 0

/-- `sext` from `f` to `t` on machine limbs (agrees with `sextNat`). -/
@[inline] def sextRV (f t : W) (lo hi : UInt64) : RV :=
  if f == t then .v lo hi
  else
    -- `f < t`, so `f ≤ 64` and the value is in `lo`
    let s : UInt64 := 1 <<< (bitsU f - 1)
    let x := (lo ^^^ s) - s          -- sign-extended to 64 bits
    let neg := x >>> 63 == 1
    match t with
    | .w128 => .v x (if neg then 0xFFFFFFFFFFFFFFFF else 0)
    | _ => .v (x &&& maskU t) 0

/-! ## Compiled form -/

/-- Compiled operand: a local index or a preconverted immediate. -/
inductive COp where
  | loc (i : Nat)
  | imm (v : RV)
  deriving Inhabited

/-- Compiled address: `base + index·scale + offset`. -/
structure CAddr where
  base   : COp
  index  : Option COp
  scale  : Nat
  offset : Nat
  deriving Inhabited

/-- Compiled instructions (see the module doc). Branch targets are depths: `br 0` targets the
innermost enclosing `block`/`loop`. -/
inductive CInst where
  | bin (dst : Nat) (op : BinOp) (w : W) (a b : COp)
  | not (dst : Nat) (w : W) (a : COp)
  | trunc (dst : Nat) (w : W) (a : COp)
  | sext (dst : Nat) (f t : W) (a : COp)
  | mov (dst : Nat) (a : COp)
  | select (dst : Nat) (c a b : COp)
  | alloca (dst : Nat) (size align : Nat)
  | addr (dst : Nat) (a : CAddr)
  | load (dst : Nat) (w : W) (a : CAddr)
  | store (w : W) (a : CAddr) (v : COp)
  | memcpy (dst src : CAddr) (size : Nat)
  | memset (dst : CAddr) (byte : UInt8) (size : Nat)
  | prim (dsts : Array Nat) (p : Prim) (args : Array COp) (argTys : Array VTy)
  | vload (dst : Nat) (lane : W) (n : Nat) (a : CAddr)
  | vstore (lane : W) (n : Nat) (a : CAddr) (v : COp)
  | assume (c : COp) (origin : String)
  | copyBytes (dst src : CAddr) (n : COp)
  | fillBytes (dst : CAddr) (byte : COp) (n : COp)
  | call (dsts : Array Nat) (fi : Nat) (args : Array COp)
  | callExt (dsts : Array Nat) (ii : Nat) (args : Array COp)
  | trap (r : TrapReason)
  | block (body : Array CInst)
  | loop (body : Array CInst)
  | ite (c : COp) (t e : Array CInst)
  /-- `table` maps each key to its arm's index in `arms` (the first arm that has it). -/
  | switch (c : COp) (table : Std.HashMap Nat Nat) (arms : Array (Array CInst)) (dflt : Array CInst)
  | br (k : Nat)
  | brIf (c : COp) (k : Nat)
  | ret (vals : Array COp)
  | halloc (dst : Nat) (size : COp)
  | hfree (p : COp)
  | hrealloc (dst : Nat) (p : Option COp) (size : COp)
  | arenaEnter (dst : Nat)
  | arenaExit (a : COp)
  deriving Inhabited

structure CFunc where
  name     : String
  nLocals  : Nat
  params   : Array Nat
  paramTys : Array VTy
  results  : Array VTy
  body     : Array CInst
  /-- Debug names, indexed by local id (for error messages). -/
  names    : Array String
  deriving Inhabited

/-- A compiled module plus the run-time configuration. -/
structure Prog where
  funcs    : Array CFunc
  imports  : Array Import
  host     : ExternFn
  /-- Read-only (data segment) address range `[roLo, roHi)`. -/
  roLo     : Nat
  roHi     : Nat
  maxDepth : Nat
  fuel0    : Nat
  /-- The heap limit (`Module.limits.heap`, SPEC-v3 §2.5). -/
  heapLimit : Nat := (default : Limits).heap
  /-- The address of every data segment. -/
  dataAddrs : List (String × Nat) := []
  world    : Option World := none

/-! ## Static check and compilation -/

private structure CSt where
  writes : Array Nat
  labels : List String := []

private abbrev CM := StateT CSt (Except String)

private structure CEnv where
  fn      : Func
  locals  : Array (Option Local)
  funcs   : Array Func
  imports : Array Import
  datas   : List (String × Nat)

private def cerr (e : CEnv) (msg : String) : CM α :=
  throw s!"Interp: ill-formed Flow: function `{e.fn.name}`: {msg}"

private def localTy (e : CEnv) (id : LocalId) : CM VTy :=
  match e.locals[id]? with
  | some (some l) => pure l.ty
  | _ => cerr e s!"unknown local {id}"

/-- Compile an operand and return its type. -/
private def cop (e : CEnv) : Operand → CM (COp × VTy)
  | .local id => do pure (.loc id, ← localTy e id)
  | .imm w n => do
    unless n < w.modulus do cerr e s!"immediate {n} does not fit {w}"
    pure (.imm (RV.ofNat n), .bv w)

/-- Register a write to local `id`; returns its type. -/
private def defLocal (e : CEnv) (id : LocalId) : CM VTy := do
  let t ← localTy e id
  modify fun s => { s with writes := s.writes.modify id (· + 1) }
  pure t

private def expectBv (e : CEnv) (what : String) : VTy → CM W
  | .bv w => pure w
  | t => cerr e s!"{what}: expected a bitvector, got {t}"

private def expectTy (e : CEnv) (what : String) (want got : VTy) : CM Unit := do
  unless want == got do cerr e s!"{what}: expected {want}, got {got}"

/-- A byte count or heap size: `bv 64`, or `bv 32` in a module legalized for `w32`
(SPEC-v3 §11.1). -/
private def expectCount (e : CEnv) (what : String) (got : VTy) : CM Unit := do
  unless got == .bv .w64 || got == .bv .w32 do cerr e s!"{what}: expected bv 64, got {got}"

private def caddr (e : CEnv) (a : Addr) : CM CAddr := do
  let (b, bt) ← cop e a.base
  expectTy e "address base" .ptr bt
  let idx ← match a.index with
    | none => pure none
    | some i => do
      let (ci, it) ← cop e i
      let _ ← expectBv e "address index" it
      pure (some ci)
  pure { base := b, index := idx, scale := a.scale, offset := a.offset }

private def findIdx (xs : List String) (x : String) : Option Nat :=
  go xs 0
where
  go : List String → Nat → Option Nat
    | [], _ => none
    | y :: ys, i => if y == x then some i else go ys (i + 1)

private def wideEnough (w v : W) : Bool := w.bits ≤ v.bits

mutual
private partial def cinst (e : CEnv) (labels : List String) : Inst → CM CInst
  | .bin dst op w a b => do
    unless op.validAt w do cerr e s!"{op.mnemonic} is not valid at {w}"
    let (ca, ta) ← cop e a
    let (cb, tb) ← cop e b
    expectTy e s!"{op.mnemonic} operand" (.bv w) ta
    expectTy e s!"{op.mnemonic} operand" (.bv w) tb
    let td ← defLocal e dst
    if op.isComparison then
      let _ ← expectBv e s!"{op.mnemonic} result" td
    else expectTy e s!"{op.mnemonic} result" (.bv w) td
    pure (.bin dst op w ca cb)
  | .not dst w a => do
    let (ca, ta) ← cop e a
    expectTy e "not operand" (.bv w) ta
    expectTy e "not result" (.bv w) (← defLocal e dst)
    pure (.not dst w ca)
  | .zext dst fw tw a => do
    unless fw.bits ≤ tw.bits do cerr e s!"zext from {fw} to narrower {tw}"
    let (ca, ta) ← cop e a
    expectTy e "zext operand" (.bv fw) ta
    expectTy e "zext result" (.bv tw) (← defLocal e dst)
    pure (.mov dst ca)
  | .trunc dst fw tw a => do
    unless tw.bits ≤ fw.bits do cerr e s!"trunc from {fw} to wider {tw}"
    let (ca, ta) ← cop e a
    expectTy e "trunc operand" (.bv fw) ta
    expectTy e "trunc result" (.bv tw) (← defLocal e dst)
    pure (.trunc dst tw ca)
  | .sext dst fw tw a => do
    unless fw.bits ≤ tw.bits do cerr e s!"sext from {fw} to narrower {tw}"
    let (ca, ta) ← cop e a
    expectTy e "sext operand" (.bv fw) ta
    expectTy e "sext result" (.bv tw) (← defLocal e dst)
    pure (.sext dst fw tw ca)
  | .select dst ty c a b => do
    let (cc, tc) ← cop e c
    let _ ← expectBv e "select condition" tc
    let (ca, ta) ← cop e a
    let (cb, tb) ← cop e b
    expectTy e "select operand" ty ta
    expectTy e "select operand" ty tb
    expectTy e "select result" ty (← defLocal e dst)
    pure (.select dst cc ca cb)
  | .mov dst src => do
    let (cs, ts) ← cop e src
    expectTy e "mov" ts (← defLocal e dst)
    pure (.mov dst cs)
  | .alloca dst size align => do
    expectTy e "alloca result" .ptr (← defLocal e dst)
    pure (.alloca dst size (max align 1))
  | .dataAddr dst seg => do
    let some a := e.datas.lookup seg | cerr e s!"unknown data segment `{seg}`"
    expectTy e "dataAddr result" .ptr (← defLocal e dst)
    pure (.mov dst (.imm (RV.ofNat a)))
  | .addr dst a => do
    let ca ← caddr e a
    expectTy e "addr result" .ptr (← defLocal e dst)
    pure (.addr dst ca)
  | .load dst w a => do
    let ca ← caddr e a
    let td ← defLocal e dst
    if td == .ptr then
      -- a pointer slot (IR.lean, *Typing rules*)
      unless w == .w64 do cerr e s!"load {w} into a pointer local (a pointer slot is 64 bits)"
    else
      let v ← expectBv e "load result" td
      unless wideEnough w v do cerr e s!"load {w} into a narrower {v} local"
    pure (.load dst w ca)
  | .store w a v => do
    let ca ← caddr e a
    let (cv, tv) ← cop e v
    if tv == .ptr then
      unless w == .w64 do cerr e s!"store {w} of a pointer (a pointer slot is 64 bits)"
    else
      let u ← expectBv e "stored value" tv
      unless wideEnough w u do cerr e s!"store {w} of a narrower {u} value"
    pure (.store w ca cv)
  | .memcpy d s n => do pure (.memcpy (← caddr e d) (← caddr e s) n)
  | .memset d b n => do
    unless b < 256 do cerr e s!"memset byte {b} out of range"
    pure (.memset (← caddr e d) b.toUInt8 n)
  | .prim dsts p args => do
    -- a float primitive of a module legalized for `w32` takes and gives limbs
    let sig ← match p with
      | .float fp => do
        let fs := fp.flowSig
        if fs.params.length != args.length || fs.results.length != dsts.length then pure fp.limbSig
        else
          let ats ← args.mapM fun a => do pure (← cop e a).2
          let dts ← dsts.mapM (localTy e)
          pure (if ats == fs.params && dts == fs.results then fs else fp.limbSig)
      | _ => pure p.flowSig
    unless sig.params.length == args.length do
      cerr e s!"primitive {p.name}: {args.length} arguments, expected {sig.params.length}"
    unless sig.results.length == dsts.length do
      cerr e s!"primitive {p.name}: {dsts.length} results, expected {sig.results.length}"
    let cargs ← (args.zip sig.params).mapM fun (a, t) => do
      let (ca, ta) ← cop e a
      expectTy e s!"argument of primitive {p.name}" t ta
      pure ca
    for (d, t) in dsts.zip sig.results do
      expectTy e s!"result of primitive {p.name}" t (← defLocal e d)
    pure (.prim dsts.toArray p cargs.toArray sig.params.toArray)
  | .vload dst lane n a => do
    let ca ← caddr e a
    expectTy e "vload result" (.vec lane n) (← defLocal e dst)
    pure (.vload dst lane n ca)
  | .vstore lane n a v => do
    let ca ← caddr e a
    let (cv, tv) ← cop e v
    expectTy e "vstore value" (.vec lane n) tv
    pure (.vstore lane n ca cv)
  | .assume c origin => do
    let (cc, tc) ← cop e c
    let _ ← expectBv e "assume condition" tc
    pure (.assume cc origin)
  | .par callee ctx count => do
    let some i := e.funcs.findIdx? (·.name == callee)
      | cerr e s!"par: unknown function `{callee}`"
    let g := e.funcs[i]!
    unless g.paramTys == [.ptr, .bv .w64, .bv .w64] && g.results.isEmpty do
      cerr e s!"par: `{callee}` must take (ptr, i64, i64) and return nothing"
    let (cc, tc) ← cop e ctx
    expectTy e "par context" .ptr tc
    let (cn, tn) ← cop e count
    expectTy e "par count" (.bv .w64) tn
    pure (.call #[] i #[cc, .imm RV.zero, cn])
  | .copyBytes d s n => do
    let (cn, tn) ← cop e n
    expectCount e "copyBytes count" tn
    pure (.copyBytes (← caddr e d) (← caddr e s) cn)
  | .fillBytes d b n => do
    let (cb, tb) ← cop e b
    -- exact form `bv 8`; legalized for wasm or w32 the byte is widened to `bv 32`
    unless tb == .bv .w8 || tb == .bv .w32 do cerr e s!"fillBytes byte: expected bv 8, got {tb}"
    let (cn, tn) ← cop e n
    expectCount e "fillBytes count" tn
    pure (.fillBytes (← caddr e d) cb cn)
  | .call kind dsts callee args => do
    let (pts, rts, mk) ← match kind with
      | .direct =>
        match e.funcs.findIdx? (·.name == callee) with
        | some i => let g := e.funcs[i]!
                    pure (g.paramTys, g.results, fun ds as => CInst.call ds i as)
        | none => cerr e s!"call of unknown function `{callee}`"
      | .extern =>
        match e.imports.findIdx? (·.name == callee) with
        | some i => let g := e.imports[i]!
                    pure (g.params, g.results, fun ds as => CInst.callExt ds i as)
        | none => cerr e s!"call of unknown import `{callee}`"
    unless pts.length == args.length do
      cerr e s!"call of `{callee}`: {args.length} arguments, expected {pts.length}"
    unless rts.length == dsts.length do
      cerr e s!"call of `{callee}`: {dsts.length} results, expected {rts.length}"
    let cargs ← (args.zip pts).mapM fun (a, t) => do
      let (ca, ta) ← cop e a
      expectTy e s!"argument of `{callee}`" t ta
      pure ca
    for (d, t) in dsts.zip rts do
      expectTy e s!"result of `{callee}`" t (← defLocal e d)
    pure (mk dsts.toArray cargs.toArray)
  | .trap r _ => pure (.trap r)
  | .halloc dst size align => do
    let (cs, ts) ← cop e size
    expectCount e "halloc size" ts
    unless align ≥ 1 && align ≤ 16 do cerr e s!"halloc alignment {align} (must be 1..16)"
    expectTy e "halloc result" .ptr (← defLocal e dst)
    pure (.halloc dst cs)
  | .hfree q => do
    let (cq, tq) ← cop e q
    expectTy e "hfree operand" .ptr tq
    pure (.hfree cq)
  | .hrealloc dst q size => do
    let (cs, ts) ← cop e size
    expectCount e "hrealloc size" ts
    let cq ← match q with
      | none => pure none
      | some q => do
        let (cq, tq) ← cop e q
        expectTy e "hrealloc operand" .ptr tq
        pure (some cq)
    expectTy e "hrealloc result" .ptr (← defLocal e dst)
    pure (.hrealloc dst cq cs)
  | .arenaEnter dst => do
    expectTy e "arenaEnter result" (.bv .w32) (← defLocal e dst)
    pure (.arenaEnter dst)
  | .arenaExit q => do
    let (cq, tq) ← cop e q
    expectTy e "arenaExit operand" (.bv .w32) tq
    pure (.arenaExit cq)
  | .block l body => do
    newLabel e l
    pure (.block (← cbody e (l :: labels) body))
  | .loop l body => do
    newLabel e l
    pure (.loop (← cbody e (l :: labels) body))
  | .ite c t f => do
    let (cc, tc) ← cop e c
    let _ ← expectBv e "ite condition" tc
    pure (.ite cc (← cbody e labels t) (← cbody e labels f))
  | .switch c w as d => do
    let (cc, tc) ← cop e c
    expectTy e "switch scrutinee" (.bv w) tc
    let mut table : Std.HashMap Nat Nat := {}
    let mut arms : Array (Array CInst) := #[]
    for (ks, b) in as do
      for k in ks do
        unless k < w.modulus do cerr e s!"switch key {k} does not fit {w}"
        if table.contains k then cerr e s!"switch key {k} appears twice"
        table := table.insert k arms.size
      arms := arms.push (← cbody e labels b)
    pure (.switch cc table arms (← cbody e labels d))
  | .br l => do
    let some k := findIdx labels l | cerr e s!"br to `{l}`, which is not an enclosing label"
    pure (.br k)
  | .brIf c l => do
    let (cc, tc) ← cop e c
    let _ ← expectBv e "brIf condition" tc
    let some k := findIdx labels l | cerr e s!"brIf to `{l}`, which is not an enclosing label"
    pure (.brIf cc k)
  | .ret vals => do
    let rts := e.fn.results
    unless rts.length == vals.length do
      cerr e s!"ret of {vals.length} values, function has {rts.length} results"
    let cs ← (vals.zip rts).mapM fun (v, t) => do
      let (cv, tv) ← cop e v
      expectTy e "returned value" t tv
      pure cv
    pure (.ret cs.toArray)

private partial def newLabel (e : CEnv) (l : String) : CM Unit := do
  if (← get).labels.contains l then cerr e s!"duplicate label `{l}`"
  modify fun s => { s with labels := l :: s.labels }

private partial def cbody (e : CEnv) (labels : List String) (is : List Inst) :
    CM (Array CInst) := do
  let mut out := Array.mkEmpty is.length
  for i in is do
    out := out.push (← cinst e labels i)
  pure out
end

private def compileFunc (funcs : Array Func) (imports : Array Import)
    (datas : List (String × Nat)) (f : Func) : Except String CFunc := do
  let n := f.nextLocalId
  let mut locals : Array (Option Local) := Array.replicate n none
  for l in f.locals do
    if locals[l.id]!.isSome then
      throw s!"Interp: ill-formed Flow: function `{f.name}`: duplicate local {l.id}"
    locals := locals.set! l.id (some l)
  let e : CEnv := { fn := f, locals, funcs, imports, datas }
  let mut writes := Array.replicate n 0
  let mut ptys := #[]
  for p in f.params do
    match locals[p]? with
    | some (some l) => ptys := ptys.push l.ty
    | _ => throw s!"Interp: ill-formed Flow: function `{f.name}`: unknown parameter local {p}"
    writes := writes.modify p (· + 1)
  let (body, st) ← (cbody e [] f.body).run { writes }
  for l in f.locals do
    if !l.mutable && st.writes[l.id]! > 1 then
      throw s!"Interp: ill-formed Flow: function `{f.name}`: temp {l.name}#{l.id} is written \
        {st.writes[l.id]!} times (temps must have a single defining instruction)"
  if f.sret then
    match ptys[0]? with
    | some .ptr => pure ()
    | _ => throw s!"Interp: ill-formed Flow: function `{f.name}`: sret without a ptr first parameter"
  pure { name := f.name, nLocals := n, params := f.params.toArray, paramTys := ptys
         results := f.results.toArray, body
         names := (locals.map fun l? => (l?.map (·.name)).getD "?") }

/-- Place the data segments above `base`. Returns the memory (grown, with the segments copied
in), the segment addresses and the read-only range. -/
private def placeDatas (mem : ByteArray) (datas : List DataSeg) :
    ByteArray × List (String × Nat) × Nat × Nat := Id.run do
  let mut m := mem
  let mut addrs := []
  let lo := Core.alignUp mem.size 16
  for _ in [m.size:lo] do m := m.push 0
  for d in datas do
    let a := Core.alignUp m.size (max d.align 1)
    for _ in [m.size:a] do m := m.push 0
    for b in d.bytes do m := m.push b
    addrs := (d.name, a) :: addrs
  (m, addrs.reverse, lo, m.size)

/-! ## The heap (SPEC-v3 §2.4)

Every `halloc` makes a block of its own: a byte array, addressed `heapBase + id·2^32 +
offset`, far above the flat memory. A freed block is `none`, so any later access, a double
free or a free of something that is not a block start is an interpreter **error** (a
compiler bug), and so is a block still live when an export returns (the leak check of
`runFunctionWith`). Addresses are not observable (§2.4), so this placement is free. -/

/-- Start of the heap's address range. -/
def heapBase : Nat := 2 ^ 62

/-- Address of heap block `id`. -/
def blockAddr (id : Nat) : Nat := heapBase + (id <<< 32)

/-- The heap: its blocks (`none` once freed) and `heapUsed`, the abstract accounting of
SPEC-v3 §2.4 (the sum of `heapCost` over the live blocks, plus that of the dead blocks of
the open arenas). -/
structure Heap where
  blocks : Array (Option ByteArray) := #[]
  used   : Nat := 0
  /-- The open arenas (SPEC-v3 §2.6), outermost first (arena `k + 1` is `arenas[k]`): the
  id and cost of each block that belongs to it, live or dead. -/
  arenas : Array (Array (Nat × Nat)) := #[]
  /-- The arena (`1 ..= arenas.size`) of each block that belongs to an open one. -/
  arenaOf : Std.HashMap Nat Nat := {}
  deriving Inhabited

/-- The whole memory: the flat part (caller buffers, data segments, stack) and the heap. -/
structure Mem where
  b : ByteArray
  h : Heap := {}
  /-- What the program wrote to standard output and standard error (SPEC-v3 §4.4). -/
  out : ByteArray := .empty
  err : ByteArray := .empty
  /-- The world as the standard capabilities changed it (SPEC-v3 §4.4). -/
  ws  : WState := {}
  deriving Inhabited

/-- A host argument that stands for the shared empty heap block (`callFuncWith` replaces it
by that block's address, known only after the data segments are placed). -/
def emptyMarker : Nat := heapBase - 16

/-- `n` zero bytes. -/
def zeroBytes (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do b := b.push 0
  b

namespace Heap

/-- Make block `id` (of `size` bytes) one of arena `a` (`0`: none). -/
def claim (H : Heap) (a id size : Nat) : Heap :=
  if a == 0 || a > H.arenas.size then H
  else { H with arenas := H.arenas.modify (a - 1) (·.push (id, heapCost size)),
                arenaOf := H.arenaOf.insert id a }

/-- A fresh zero-filled block of `size` bytes, counted against the accounting (the caller
checks the limit). Inside an arena it belongs to the innermost one (SPEC-v3 §2.6). -/
def alloc (H : Heap) (size : Nat) : Heap × Nat :=
  let id := H.blocks.size
  ({ H with blocks := H.blocks.push (some (zeroBytes size)), used := H.used + heapCost size }
     |>.claim H.arenas.size id size,
   blockAddr id)

/-- The live block that starts at `x`, if any. -/
def blockAt? (H : Heap) (x : Nat) : Option (Nat × ByteArray) :=
  if x < heapBase || (x - heapBase) % (2 ^ 32) != 0 then none
  else
    let id := (x - heapBase) >>> 32
    match H.blocks[id]? with
    | some (some b) => some (id, b)
    | _ => none

/-- Free the live block that starts at `x`. A block of an arena becomes dead (any later
access is an error) but stays counted until its arena exits (SPEC-v3 §2.6). -/
def free? (H : Heap) (x : Nat) : Option Heap := do
  let (id, b) ← H.blockAt? x
  if H.arenaOf.contains id then pure { H with blocks := H.blocks.set! id none }
  else pure { H with blocks := H.blocks.set! id none, used := H.used - heapCost b.size }

/-- Block id and offset of a heap address. -/
@[inline] def loc (x : Nat) : Nat × Nat := ((x - heapBase) >>> 32, (x - heapBase) % (2 ^ 32))

/-- `n` bytes at offset `off` of block `id`, if they lie inside that live block. -/
def readAt (H : Heap) (id off n : Nat) : Option ByteArray :=
  match H.blocks[id]? with
  | some (some b) => if off + n ≤ b.size then some (b.extract off (off + n)) else none
  | _ => none

/-- `n` bytes at `x`, if they lie inside one live block. (The block lookup is a function of
its own, `readAt`, so that the Lean kernel can unfold `read` without evaluating the address
arithmetic: `Clever/Flow/SchedProofs/Mem.lean` reasons about it.) -/
def read (H : Heap) (x n : Nat) : Option ByteArray :=
  H.readAt (loc x).1 (loc x).2 n

/-- Write `bs` at offset `off` of block `id`, if it lies inside that live block. -/
def writeAt (H : Heap) (id off : Nat) (bs : ByteArray) : Option Heap :=
  match H.blocks[id]? with
  | some (some b) =>
    if off + bs.size ≤ b.size then
      let blocks := H.blocks.set! id none
      some { H with blocks := blocks.set! id (some (bs.copySlice 0 b off bs.size)) }
    else none
  | _ => none

/-- Write `bs` at `x`, if it lies inside one live block. -/
def write (H : Heap) (x : Nat) (bs : ByteArray) : Option Heap :=
  H.writeAt (loc x).1 (loc x).2 bs

/-- `hrealloc` (SPEC-v3 §2.4): a new block of `size` bytes holding the first
`min(size, size(x))` bytes of the live block at `x` (`none`: no old block), the rest zero
(their contents are unspecified; zero is this interpreter's choice), and the old block
freed; `none` when `x` is not a live block start. The caller checks the limit first. -/
def realloc? (H : Heap) (x : Option Nat) (size : Nat) : Option (Heap × Nat) :=
  match x with
  | none => some (H.alloc size)
  | some x => do
    let (id, b) ← H.blockAt? x
    let keep := min size b.size
    let nb := (b.extract 0 keep) ++ zeroBytes (size - keep)
    let nid := H.blocks.size
    match H.arenaOf.get? id with
    | some a =>
      -- a block of an arena: the new one belongs to the same arena, and the old one, dead,
      -- stays counted until that arena exits (SPEC-v3 §2.6)
      pure ({ H with blocks := (H.blocks.set! id none).push (some nb),
                     used := H.used + heapCost size }.claim a nid size, blockAddr nid)
    | none =>
      pure ({ H with blocks := (H.blocks.set! id none).push (some nb),
                     used := H.used - heapCost b.size + heapCost size }, blockAddr nid)

/-- `arenaEnter` (SPEC-v3 §2.6): open a new innermost arena; its id is its depth. -/
def enterArena (H : Heap) : Heap × Nat :=
  ({ H with arenas := H.arenas.push #[] }, H.arenas.size + 1)

/-- `arenaExit a` (SPEC-v3 §2.6): `a` must be the innermost open arena and every one of its
blocks dead (else an error: an arena block escaped, a compiler bug); their cost leaves the
accounting at once. -/
def exitArena (H : Heap) (a : Nat) : Except String Heap := do
  unless a != 0 && a == H.arenas.size do
    throw s!"arenaExit of arena {a}, which is not the innermost open arena ({H.arenas.size} open)"
  let bs := H.arenas[a - 1]!
  let mut used := H.used
  let mut arenaOf := H.arenaOf
  for (id, cost) in bs do
    if let some (some _) := H.blocks[id]? then
      throw s!"arena escape: block {id} of arena {a} is still live when the arena exits (a compiler bug)"
    used := used - cost
    arenaOf := arenaOf.erase id
  pure { H with used, arenaOf, arenas := H.arenas.pop }

/-- Ids of the live blocks. -/
def live (H : Heap) : List Nat :=
  (H.blocks.toList.zipIdx.filter (·.1.isSome)).map (·.2)

end Heap

namespace Mem

/-- `n` bytes at `x`: flat memory below the stack top, or inside one live heap block. -/
def read (M : Mem) (x n sp : Nat) : Option ByteArray :=
  if x ≥ heapBase then M.h.read x n
  else if x + n ≤ sp then some (M.b.extract x (x + n)) else none

/-- Write `bs` at `x`: flat memory below the stack top and outside the read-only data, or
inside one live heap block. -/
def write (M : Mem) (x : Nat) (bs : ByteArray) (sp roLo roHi : Nat) : Option Mem :=
  if x ≥ heapBase then (M.h.write x bs).map fun h => { M with h }
  else if x + bs.size ≤ sp && (x + bs.size ≤ roLo || roHi ≤ x) then
    some { M with b := bs.copySlice 0 M.b x bs.size }
  else none

end Mem

/-! ## The standard capabilities (SPEC-v3 §4.4)

The host functions of `Clever/Prelude/io.clv`'s members. Each receives the address of its
capability's model value and keeps it up to date, as runtime/clever_io.c does: `OutLog`
`{stream, bytes, lines}`, `InPos {stream, pos}`, `ClockAt {next, stream}`, `RngAt {next}`; a `&Bytes` is `(ptr, len)`. The clock's
`n`-th reading is `clock + n`; the `n`-th random word is SplitMix64 of `seed + (n + 1) * γ`. -/

def le64 (bs : ByteArray) (o : Nat) : Nat :=
  (List.range 8).foldl (fun a k => a + (bs.get! (o + k)).toNat * 256 ^ k) 0

def le64Bytes (n : Nat) : ByteArray :=
  ⟨((List.range 8).map fun k => UInt8.ofNat (n / 256 ^ k % 256)).toArray⟩

/-- SplitMix64 (Steele, Lea, Flood 2014): the `n`-th word of the stream seeded with `seed`. -/
def splitMix64 (seed n : Nat) : Nat :=
  let m := 2 ^ 64
  let z := (seed + (n + 1) * 0x9E3779B97F4A7C15) % m
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9 % m
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB % m
  z ^^^ (z >>> 31)

def decimal (n : Nat) : ByteArray := (toString n).toUTF8

/-- The failure answer of the file system and of `recv`/`send` (`fsFail`). -/
def fsFail : Nat := 2 ^ 64 - 1

/-- A relative path below directory `base`: components separated by `/`, none empty, `.` or
`..`, no NUL; `none` otherwise. -/
def fsJoin (base : String) (rel : ByteArray) : Option String :=
  match String.fromUTF8? rel with
  | none => none
  | some r =>
    let cs := r.splitOn "/"
    if r.isEmpty || cs.any (fun c => c.isEmpty || c == "." || c == ".." || c.contains (Char.ofNat 0)) then none
    else some (if base.isEmpty then r else base ++ "/" ++ r)

/-- The directory part of a path (`""` for a name at the root). -/
def fsParent (p : String) : String :=
  match (p.splitOn "/").dropLast with
  | [] => ""
  | cs => "/".intercalate cs

/-- `b"text"` escaping of a network transcript: printable ASCII as itself, `\n`, `\\` and
`\xHH` otherwise. -/
def netEscape (bs : ByteArray) : String :=
  bs.foldl (fun acc b =>
    if b == 10 then acc ++ "\\n" else if b == 92 then acc ++ "\\\\"
    else if b ≥ 32 && b < 127 then acc.push (Char.ofNat b.toNat)
    else
      let hex := "0123456789abcdef".toList
      ((acc ++ "\\x").push hex[b.toNat / 16]!).push hex[b.toNat % 16]!) ""

/-- The model uses the portable layout. Keep whole records together, and
distinguish the legacy zero-length EOF from the new final-batch flag. -/
private def scanBatch (w : World) (ws : WState) (scan : ScanHandle)
    (m : Nat) (slim withSize withTime : Bool) : ByteArray × ScanHandle := Id.run do
  if scan.done then return (.empty, scan)
  let mut entries : Array (String × Nat × Nat × Nat) := #[]
  for p in ws.dirs, i in [:ws.dirs.size] do
    if !p.isEmpty && fsParent p == scan.path then entries := entries.push (p, 2, 0, i + 1)
  for (p, b) in ws.files, i in [:ws.files.size] do
    if fsParent p == scan.path then entries := entries.push (p, 1, b.size, ws.dirs.size + i + 1)
  for e in w.opaqueEntries, i in [:w.opaqueEntries.size] do
    if fsParent e.path == scan.path then
      entries := entries.push (e.path, e.kind, e.size, ws.dirs.size + ws.files.size + i + 1)
  entries := entries.qsort fun a b => a.1 < b.1
  let mut out := ByteArray.empty
  let mut k := scan.pos
  for (q, kind, len, ino) in entries[scan.pos:] do
    let nm := (if scan.path.isEmpty then q else (q.drop (scan.path.length + 1)).toString).toUTF8
    if nm.size > 65535 || out.size + (if slim then 11 else 43) + nm.size > m then break
    out := out.push kind.toUInt8 ++ (le64Bytes nm.size).extract 0 2
    if slim then
      out := out ++ le64Bytes (if withSize && kind == 1 then len else 0)
    else
      let mt := if withTime then ((ws.mtimes.find? (·.1 == q)).map (·.2)).getD (w.clock % 2 ^ 64) else 0
      let links := ((w.links.find? (·.1 == q)).map (·.2)).getD 1
      -- As in scanRead, the in-memory device is 1 and files occupy their length.
      out := out ++ (le64Bytes links).extract 0 4 ++ (le64Bytes 1).extract 0 4 ++
        le64Bytes len ++ le64Bytes len ++ le64Bytes ino ++ le64Bytes mt
    out := out ++ nm
    k := k + 1
  return (out, { scan with pos := k, done := k >= entries.size })

/-- The file system of the interpreter (SPEC-v3 §4.4): the members of `Fs` over the files
and directories of `WState`, loaded from the world at the first operation. Each member
receives the address of its `FsAt {dir, ro, ops}` and counts the operation. -/
def fsCall (w : World) (name : String) (args : List Val) (M : Mem)
    (rd : Nat → Nat → Except String ByteArray)
    (wr : Mem → Nat → ByteArray → Except String Mem) : Except String (Outcome × Mem) := do
  -- nothing is written through an empty buffer (an empty `Bytes` is the static block)
  let wr (M : Mem) (x : Nat) (bs : ByteArray) : Except String Mem :=
    if bs.isEmpty then pure M else wr M x bs
  let ws := if M.ws.fsInit then M.ws else { M.ws with fsInit := true, files := w.files, dirs := w.dirs, mtimes := w.mtimes, modes := w.modes }
  let .ptr o :: rest := args | throw s!"Interp: {name}: bad arguments"
  let st ← rd o 24
  let dir := le64 st 0
  let ro := le64 st 8 != 0
  let M ← wr { M with ws } (o + 16) (le64Bytes ((le64 st 16 + 1) % 2 ^ 64))
  let ret (M : Mem) (ws : WState) (v : Nat) : Except String (Outcome × Mem) :=
    pure (.returned [.bv .w64 v], { M with ws })
  let base? : Option String := (ws.dirH[dir]?).join
  let isDir (ws : WState) (p : String) : Bool := p.isEmpty || ws.dirs.contains p
  let fileAt (ws : WState) (p : String) : Option ByteArray := (ws.files.find? (·.1 == p)).map (·.2)
  let extra (p : String) := w.opaqueEntries.find? (·.path == p)
  let scanAt (h : Nat) : Option ScanHandle := do
    guard (h != 0)
    let s ← (ws.scanH[h - 1]?).join
    guard (s.view == dir)
    return s
  let scanPath (h : Nat) (raw : ByteArray) (dot : Bool) : Option String := do
    let base ← base?
    let b ← if h == 0 then some base else (scanAt h).map (·.path)
    if dot && raw.toList == [46] then return b
    guard (raw.size <= 1023 && !raw.toList.contains 47)
    fsJoin b raw
  let emptyDir (p : String) := !ws.files.any (fsParent ·.1 == p) &&
    !ws.dirs.any (fsParent · == p) && !w.opaqueEntries.any (fsParent ·.path == p)
  let touch (ws : WState) (p : String) : WState :=
    { ws with mtimes := (ws.mtimes.filter (·.1 != p)).push (p, w.clock % 2 ^ 64) }
  let setPerm (ws : WState) (p : String) (m : Nat) : WState :=
    { ws with modes := (ws.modes.filter (·.1 != p)).push (p, m) }
  -- `p` has no name any more: a later file of that name has its own bits
  let dropPerm (ws : WState) (p : String) : WState := { ws with modes := ws.modes.filter (·.1 != p) }
  let setFile (ws : WState) (p : String) (b : ByteArray) : WState :=
    touch (if ws.files.any (·.1 == p) then { ws with files := ws.files.map fun (q, c) => if q == p then (q, b) else (q, c) }
    else { ws with files := ws.files.push (p, b) }) p
  -- `c` with `bs` at `off` (zeros between its end and `off`)
  let splice (c : ByteArray) (off : Nat) (bs : ByteArray) : ByteArray :=
    let c := if c.size < off then c ++ ⟨Array.replicate (off - c.size) 0⟩ else c
    c.extract 0 off ++ bs ++ c.extract (off + bs.size) c.size
  let handle (h : Nat) : Option (String × Nat × Nat) := if h == 0 then none else (ws.fileH[h - 1]?).join
  let path (x n : Nat) : Except String (Option String) := do
    pure (base?.bind (fsJoin · (← rd x n)))
  let mapped (p : String) : Bool := ws.mapH.any fun e => e.any (·.1 == p)
  let mapAt (id : Nat) : Option (String × ByteArray) := if id == 0 then none else (ws.mapH[id - 1]?).join
  match name, rest with
  | "clever_fs_open", [.ptr x, .bv _ n, .bv _ mode] =>
    let some p ← path x n | ret M ws 0
    if isDir ws p || (extra p).isSome then return ← ret M ws 0
    -- a mapped file is not opened for writing (SPEC-v3 §4.13)
    if mode != 0 && mapped p then return ← ret M ws 0
    match mode, fileAt ws p with
    | 0, some _ => ret M { ws with fileH := ws.fileH.push (some (p, 0, 0)) } (ws.fileH.size + 1)
    | 1, _ =>
      if ro || !isDir ws (fsParent p) then ret M ws 0
      else
        let ws := setFile ws p .empty
        ret M { ws with fileH := ws.fileH.push (some (p, 0, 1)) } (ws.fileH.size + 1)
    | 2, c | 3, c =>
      if ro || !isDir ws (fsParent p) then ret M ws 0
      else
        let ws := if c.isSome then ws else setFile ws p .empty
        let c := c.getD .empty
        ret M { ws with fileH := ws.fileH.push (some (p, if mode == 2 then c.size else 0, mode)) } (ws.fileH.size + 1)
    | _, _ => ret M ws 0
  | "clever_fs_create", [.ptr x, .bv _ n, .bv _ perm] =>
    let some p ← path x n | ret M ws 0
    if ro || perm > 0o777 || isDir ws p || (extra p).isSome || (fileAt ws p).isSome ||
        !isDir ws (fsParent p) then ret M ws 0
    else
      let ws := setPerm (setFile ws p .empty) p (perm &&& (0o777 - (w.umask &&& 0o777)))
      ret M { ws with fileH := ws.fileH.push (some (p, 0, 3)) } (ws.fileH.size + 1)
  | "clever_fs_set_mode", [.ptr x, .bv _ n, .bv _ perm] =>
    let some p ← path x n | ret M ws fsFail
    let known := (fileAt ws p).isSome || ws.dirs.contains p || (extra p).any (·.kind ≤ 2)
    if ro || perm > 0o7777 || !known then ret M ws fsFail else ret M (setPerm ws p perm) 0
  -- everything here has one owner
  | "clever_fs_copy_owner", [.ptr x, .bv _ n, .ptr y, .bv _ m] =>
    let some p ← path x n | ret M ws fsFail
    let some q ← path y m | ret M ws fsFail
    let known (p : String) := (fileAt ws p).isSome || ws.dirs.contains p || (extra p).any (·.kind ≤ 2)
    ret M ws (if ro || !known p || !known q then fsFail else 0)
  | "clever_fs_read", [.bv _ h, .ptr x, .bv _ n] =>
    match handle h with
    | some (p, pos, m) =>
      if m != 0 && m != 3 then return ← ret M ws fsFail
      let c := (fileAt ws p).getD .empty
      let bs := c.extract pos (min c.size (pos + n))
      let M ← wr M x bs
      ret M { ws with fileH := ws.fileH.set! (h - 1) (some (p, pos + bs.size, m)) } bs.size
    | _ => ret M ws fsFail
  | "clever_fs_write", [.bv _ h, .ptr x, .bv _ n] =>
    match (ws.fileH[h - 1]?).join with
    | some (p, pos, m) =>
      if m == 0 || h == 0 then return ← ret M ws fsFail
      let bs ← rd x n
      let c := (fileAt ws p).getD .empty
      -- an appending handle writes at the end, wherever the file's end is now
      let pos := if m == 2 then c.size else pos
      let ws := setFile ws p (splice c pos bs)
      ret M { ws with fileH := ws.fileH.set! (h - 1) (some (p, pos + n, m)) } n
    | _ => ret M ws fsFail
  -- files are in memory here: no operation loses data
  | "clever_fs_take_error", [] => ret M ws 0
  | "clever_fs_close", [.bv _ h] =>
    if h ≥ 1 && ((ws.fileH[h - 1]?).join).isSome then
      ret M { ws with fileH := ws.fileH.set! (h - 1) none } 0
    else ret M ws fsFail
  | "clever_fs_size", [.ptr x, .bv _ n] =>
    let some p ← path x n | ret M ws fsFail
    ret M ws (((fileAt ws p).map (·.size)).getD fsFail)
  | "clever_fs_file_size", [.ptr x, .bv _ n] =>
    let some p ← path x n | ret M ws fsFail
    if let some file := fileAt ws p then return ← ret M ws file.size
    if isDir ws p || ws.files.any (fun f => p.startsWith (f.1 ++ "/")) then
      ret M ws fsFail
    else
      ret M ws (fsFail - 1)
  | "clever_fs_is_dir", [.ptr x, .bv _ n] =>
    let some p ← path x n | ret M ws 0
    ret M ws (if ws.dirs.contains p then 1 else 0)
  | "clever_fs_mkdir", [.ptr x, .bv _ n] =>
    let some p ← path x n | ret M ws fsFail
    if ro || isDir ws p || (extra p).isSome || (fileAt ws p).isSome || !isDir ws (fsParent p) then ret M ws fsFail
    else ret M { ws with dirs := ws.dirs.push p } 0
  | "clever_fs_remove", [.ptr x, .bv _ n] =>
    let some p ← path x n | ret M ws fsFail
    if ro then return ← ret M ws fsFail
    let left := dropPerm ws p
    if (fileAt ws p).isSome then
      ret M { left with files := ws.files.filter (·.1 != p)
                        mapH := ws.mapH.map (·.map fun (r, c) => (if r == p then "" else r, c)) } 0
    else if ws.dirs.contains p && emptyDir p then
      ret M { left with dirs := ws.dirs.filter (· != p) } 0
    else ret M ws fsFail
  | "clever_fs_entry", [.ptr x, .bv _ n, .bv _ k, .ptr y, .bv _ m] =>
    -- the root itself is listed with the path `.`
    let raw ← rd x n
    let p? ← if raw.toList == [46] then pure base? else path x n
    let some p := p? | ret M ws fsFail
    if !isDir ws p then return ← ret M ws fsFail
    let names := ((ws.files.map (·.1)) ++ ws.dirs ++ w.opaqueEntries.map (·.path)).filter (fsParent · == p) |>.map fun q =>
      if p.isEmpty then q else (q.drop (p.length + 1)).toString
    let sorted := names.qsort (fun a b => compareOfLessAndEq a.toUTF8.toList b.toUTF8.toList == .lt)
    match sorted[k]? with
    | none => ret M ws fsFail
    | some nm =>
      let bs := nm.toUTF8
      let M ← wr M y (bs.extract 0 (min m bs.size))
      ret M ws bs.size
  -- `Fs.stat`: include the link itself, without resolving its target.
  | "clever_fs_stat", [.ptr x, .bv _ n, .ptr y, .bv _ m] =>
    let raw ← rd x n
    let p? ← if raw.toList == [46] then pure base? else path x n
    let some p := p? | ret M ws fsFail
    let (kind, size, mode) ← match fileAt ws p with
      | some c => pure (1, c.size, 0o666 - (w.umask &&& 0o666))
      | none =>
        if let some e := extra p then pure (e.kind, e.size, if e.kind == 3 then 0o777 else 0)
        else if isDir ws p then pure (2, 0, 0o777 - (w.umask &&& 0o777)) else return ← ret M ws fsFail
    let mode := ((ws.modes.find? (·.1 == p)).map (·.2)).getD mode
    let t := ((ws.mtimes.find? (·.1 == p)).map (·.2)).getD (w.clock % 2 ^ 64)
    let r := (ByteArray.empty.push kind.toUInt8 |>.push 0 |>.push 0 |>.push 0) ++
      (le64Bytes mode).extract 0 4 ++ le64Bytes size ++ le64Bytes t
    let M ← wr M y (r.extract 0 (min m r.size))
    ret M ws r.size
  -- The model stores no link targets.
  | "clever_fs_read_link", [.ptr _, .bv _ _, .ptr _, .bv _ _] => ret M ws fsFail
  | "clever_fs_open_dir", [.ptr x, .bv _ n] =>
    let some p ← path x n | ret M ws fsFail
    if ws.dirs.contains p then ret M { ws with dirH := ws.dirH.push (some p) } ws.dirH.size
    else ret M ws fsFail
  -- `Fs.release`: the view's handle given back; the root's is never (fsFail), nor one already
  | "clever_fs_close_dir", [] =>
    if dir != 0 && base?.isSome then ret M { ws with dirH := ws.dirH.set! dir none } 0
    else ret M ws fsFail
  | "clever_fs_scan_open", [.bv _ h, .ptr x, .bv _ n] =>
    let some p := scanPath h (← rd x n) true | ret M ws fsFail
    if !isDir ws p then return ← ret M ws fsFail
    ret M { ws with scanH := ws.scanH.push (some { view := dir, path := p }) } (ws.scanH.size + 1)
  | "clever_fs_scan_read", [.bv _ h, .ptr x, .bv _ m]
  | "clever_fs_scan_read_names", [.bv _ h, .ptr x, .bv _ m]
  | "clever_fs_scan_read_full", [.bv _ h, .ptr x, .bv _ m, .bv _ _]
  | "clever_fs_scan_read_slim", [.bv _ h, .ptr x, .bv _ m, .bv _ _] =>
    if m < 4096 || base?.isNone then return ← ret M ws fsFail
    let some scan := scanAt h | ret M ws fsFail
    let legacy := name == "clever_fs_scan_read"
    let slim := !legacy && name != "clever_fs_scan_read_full"
    let flag := match rest with
      | [_, _, _, .bv _ mode] => mode != 0
      | _ => false
    let (out, next) := scanBatch w ws scan m slim flag (legacy || flag)
    if out.isEmpty && !next.done then return ← ret M ws fsFail
    let M ← wr M x out
    let eof := if next.done && !legacy then 2 ^ 62 else 0
    ret M { ws with scanH := ws.scanH.set! (h - 1) (some next) } (out.size + eof)
  | "clever_fs_scan_close", [.bv _ h] =>
    if (scanAt h).isSome then
      ret M { ws with scanH := ws.scanH.set! (h - 1) none } 0
    else ret M ws fsFail
  | "clever_fs_scan_unlink", [.bv _ h, .ptr x, .bv _ n, .bv _ dir] =>
    if ro || dir > 1 then return ← ret M ws fsFail
    let some q := scanPath h (← rd x n) false | ret M ws fsFail
    let left := dropPerm ws q
    if dir == 1 then
      if ws.dirs.contains q && emptyDir q then
        ret M { left with dirs := ws.dirs.filter (· != q) } 0
      else ret M ws fsFail
    else if (fileAt ws q).isSome then
      ret M { left with files := ws.files.filter (·.1 != q)
                        mapH := ws.mapH.map (·.map fun (r, c) => (if r == q then "" else r, c)) } 0
    else ret M ws fsFail
  | "clever_fs_scan_open_file", [.bv _ h, .ptr x, .bv _ n]
  | "clever_fs_scan_read_file", [.bv _ h, .ptr x, .bv _ n, .ptr _, .bv _ _] =>
    let some q := scanPath h (← rd x n) false | ret M ws fsFail
    let fused := name == "clever_fs_scan_read_file"
    if let some e := extra q then
      return ← ret M ws (if e.kind == 3 || (fused && e.kind == 2) then fsFail - 3 else fsFail)
    if isDir ws q then return ← ret M ws (if fused then fsFail - 3 else fsFail)
    let some b := fileAt ws q | ret M ws (fsFail - 2)
    if let [_, _, _, .ptr y, .bv _ m] := rest then
      let bs := b.extract 0 (min b.size m)
      ret (← wr M y bs) ws bs.size
    else ret M { ws with fileH := ws.fileH.push (some (q, 0, 0)) } (ws.fileH.size + 1)
  -- `Fs.moveTo`: the entry `from` of this view into the folder of the view at `t` as `name`;
  -- one device, so never fsFail - 2
  | "clever_fs_move_to", [.ptr x, .bv _ n, .ptr t, .ptr y, .bv _ m] =>
    let tst ← rd t 24
    let M ← wr M (t + 16) (le64Bytes ((le64 tst 16 + 1) % 2 ^ 64))
    if ro || le64 tst 8 != 0 then return ← ret M ws fsFail
    let raw ← rd y m
    if raw.toList.contains 47 then return ← ret M ws fsFail
    let some tb := (ws.dirH[le64 tst 0]?).join | ret M ws fsFail
    let some q := fsJoin tb raw | ret M ws fsFail
    let some p ← path x n | ret M ws fsFail
    if (fileAt ws q).isSome || (extra q).isSome || isDir ws q then return ← ret M ws (fsFail - 1)
    if (fileAt ws p).isNone && !ws.dirs.contains p then return ← ret M ws fsFail
    if q.startsWith (p ++ "/") || w.opaqueEntries.any (·.path.startsWith (p ++ "/")) then return ← ret M ws fsFail
    let mv (r : String) : String :=
      if r == p then q else if r.startsWith (p ++ "/") then q ++ (r.drop p.length).toString else r
    let ws := { ws with files := ws.files.map fun (r, c) => (mv r, c)
                        dirs := ws.dirs.map mv
                        mtimes := ws.mtimes.map fun (r, v) => (mv r, v)
                        modes := ws.modes.map fun (r, v) => (mv r, v)
                        fileH := ws.fileH.map fun e => e.map fun (r, pos, md) => (mv r, pos, md)
                        mapH := ws.mapH.map (·.map fun (r, c) => (mv r, c))
                        scanH := ws.scanH.map (·.map fun s => { s with path := mv s.path }) }
    ret M ws 0
  | "clever_fs_read_at", [.bv _ h, .bv _ off, .ptr x, .bv _ n] =>
    match handle h with
    | some (p, _, m) =>
      if m != 0 && m != 3 then return ← ret M ws fsFail
      let c := (fileAt ws p).getD .empty
      let bs := c.extract (min off c.size) (min c.size (off + n))
      let M ← wr M x bs
      ret M ws bs.size
    | _ => ret M ws fsFail
  | "clever_fs_write_at", [.bv _ h, .bv _ off, .ptr x, .bv _ n] =>
    match handle h with
    | some (p, _, m) =>
      if m != 1 && m != 3 then return ← ret M ws fsFail
      let bs ← rd x n
      ret M (setFile ws p (splice ((fileAt ws p).getD .empty) off bs)) n
    | _ => ret M ws fsFail
  | "clever_fs_seek", [.bv _ h, .bv _ off] =>
    match handle h with
    | some (p, _, m) =>
      if m == 2 then return ← ret M ws fsFail
      ret M { ws with fileH := ws.fileH.set! (h - 1) (some (p, off, m)) } off
    | _ => ret M ws fsFail
  | "clever_fs_truncate", [.bv _ h, .bv _ len] =>
    match handle h with
    | some (p, _, m) =>
      if m == 0 then return ← ret M ws fsFail
      let c := (fileAt ws p).getD .empty
      let c := if len ≤ c.size then c.extract 0 len else c ++ ⟨Array.replicate (len - c.size) 0⟩
      ret M (setFile ws p c) 0
    | _ => ret M ws fsFail
  | "clever_fs_sync", [.bv _ h] =>
    ret M ws (if (handle h).isSome then 0 else fsFail)
  | "clever_fs_sync_dir", [.ptr x, .bv _ n] =>
    let raw ← rd x n
    let p? ← if raw.toList == [46] then pure base? else path x n
    ret M ws (match p? with | some p => if isDir ws p then 0 else fsFail | none => fsFail)
  | "clever_fs_rename", [.ptr x, .bv _ n, .ptr y, .bv _ m] =>
    let some p ← path x n | ret M ws fsFail
    let some q ← path y m | ret M ws fsFail
    let some c := fileAt ws p | ret M ws fsFail
    if ro || isDir ws q || (extra q).isSome || !isDir ws (fsParent q) then return ← ret M ws fsFail
    if p == q then return ← ret M ws 0
    let t := ((ws.mtimes.find? (·.1 == p)).map (·.2)).getD 0
    let ws := match ws.modes.find? (·.1 == p) with
      | some (_, perm) => setPerm (dropPerm ws p) q perm
      | none => dropPerm ws q
    let ws := { ws with files := (ws.files.filter fun (r, _) => r != p && r != q).push (q, c)
                        mtimes := (ws.mtimes.filter fun (r, _) => r != p && r != q).push (q, t)
                        fileH := ws.fileH.map fun e => match e with
                          | some (r, pos, md) => if r == p then some (q, pos, md) else e
                          | none => none
                        mapH := ws.mapH.map (·.map fun (r, c) =>
                          (if r == p then q else if r == q then "" else r, c)) }
    ret M ws 0
  -- the tree's count; a file of the run has one name
  | "clever_fs_links", [.ptr x, .bv _ n] =>
    let some p ← path x n | ret M ws fsFail
    if (fileAt ws p).isNone && !ws.dirs.contains p && (extra p).isNone then ret M ws fsFail
    else ret M ws (((w.links.find? (·.1 == p)).map (·.2)).getD 1)
  | "clever_fs_mtime", [.ptr x, .bv _ n] =>
    let raw ← rd x n
    let p? ← if raw.toList == [46] then pure base? else path x n
    let some p := p? | ret M ws fsFail
    if (fileAt ws p).isNone && !isDir ws p then return ← ret M ws fsFail
    ret M ws (((ws.mtimes.find? (·.1 == p)).map (·.2)).getD (w.clock % 2 ^ 64))
  | "clever_fs_map_open", [.ptr x, .bv _ n] =>
    let some p ← path x n | ret M ws fsFail
    match fileAt ws p with
    | some c =>
      if ws.fileH.any fun e => e.any fun (r, _, m) => r == p && m != 0 then ret M ws fsFail
      else ret M { ws with mapH := ws.mapH.push (some (p, c)) } (ws.mapH.size + 1)
    | none =>
      if isDir ws p || ws.files.any (fun f => p.startsWith (f.1 ++ "/")) then ret M ws fsFail
      else ret M ws (fsFail - 1)
  | "clever_fs_map_len", [.bv _ id] =>
    ret M ws (((mapAt id).map (·.2.size)).getD fsFail)
  -- the interpreter copies (`clever_fs_map_read`): it never answers `clever_fs_map_view`
  | "clever_fs_map_direct", [.bv _ _] => ret M ws 0
  | "clever_fs_map_read", [.bv _ id, .ptr x, .bv _ n] =>
    match mapAt id with
    | some (_, c) =>
      let bs := c.extract 0 n
      let M ← wr M x bs
      ret M ws bs.size
    | none => ret M ws fsFail
  | "clever_fs_map_close", [.bv _ id] =>
    if (mapAt id).isSome then ret M { ws with mapH := ws.mapH.set! (id - 1) none } 0
    else ret M ws fsFail
  | _, _ => throw s!"Interp: {name}: bad arguments"

/-- The network of the interpreter (SPEC-v3 §4.4): the oracle `World.peers`. A listener
listens on the port it asked for (any port: 40000); `connect` and `accept` each take the next
peer (0 when there is none left); `recv` gives everything the peer has left that fits; what
the program sends is written to standard error as `net H: <bytes>` (escaped), its transcript. -/
def netCall (name : String) (args : List Val) (M : Mem)
    (rd : Nat → Nat → Except String ByteArray)
    (wr : Mem → Nat → ByteArray → Except String Mem) (peers : Array ByteArray := #[]) :
    Except String (Outcome × Mem) := do
  let .ptr o :: rest := args | throw s!"Interp: {name}: bad arguments"
  let st ← rd o 16
  let M ← wr M (o + 8) (le64Bytes ((le64 st 8 + 1) % 2 ^ 64))
  let ws := M.ws
  let ret (ws : WState) (M : Mem) (v : Nat) : Except String (Outcome × Mem) :=
    pure (.returned [.bv .w64 v], { M with ws })
  let peer (ws : WState) : Except String (Outcome × Mem) :=
    match peers[ws.peer]? with
    | none => ret ws M 0
    | some b => ret { ws with peer := ws.peer + 1, netH := ws.netH.push (some (.conn b 0 ws.peer false)) } M (ws.netH.size + 1)
  match name, rest with
  | "clever_net_connect", [.ptr _, .bv _ _, .bv _ _] => peer ws
  | "clever_net_listen", [.bv _ port] =>
    ret { ws with netH := ws.netH.push (some (.listener (if port == 0 then 40000 else port))) } M (ws.netH.size + 1)
  | "clever_net_port", [.bv _ l] =>
    match (ws.netH[l - 1]?).join with
    | some (.listener port) | some (.udp port) => ret ws M (if l == 0 then 0 else port)
    | _ => ret ws M 0
  | "clever_net_accept", [.bv _ l]
  | "clever_net_accept_nb", [.bv _ l] =>
    match (ws.netH[l - 1]?).join with
    | some (.listener _) => if l == 0 then ret ws M 0 else peer ws
    | _ => ret ws M 0
  | "clever_net_set_nonblock", [.bv _ h] =>
    match (ws.netH[h - 1]?).join with
    | some (.listener _) | some (.conn _ _ _ _) | some (.udp _) => ret ws M (if h == 0 then fsFail else 0)
    | _ => ret ws M fsFail
  | "clever_net_recv", [.bv _ c, .ptr x, .bv _ n]
  | "clever_net_recv_timeout", [.bv _ c, .ptr x, .bv _ n, .bv _ _] =>
    match (ws.netH[c - 1]?).join with
    | some (.conn b pos i sh) =>
      if c == 0 then return ← ret ws M fsFail
      let bs := b.extract pos (min b.size (pos + n))
      let M ← wr M x bs
      ret { ws with netH := ws.netH.set! (c - 1) (some (.conn b (pos + bs.size) i sh)) } M bs.size
    | _ => ret ws M fsFail
  | "clever_net_send", [.bv _ c, .ptr x, .bv _ n] =>
    match (ws.netH[c - 1]?).join with
    | some (.conn _ _ _ sh) =>
      if c == 0 || sh then return ← ret ws M fsFail
      let bs ← rd x n
      let line := s!"net {c}: {netEscape bs}\n"
      ret ws { M with err := M.err ++ line.toUTF8 } n
    | _ => ret ws M fsFail
  | "clever_net_send2", [.bv _ c, .ptr a, .bv _ an, .ptr b, .bv _ bn] =>
    match (ws.netH[c - 1]?).join with
    | some (.conn _ _ _ sh) =>
      if c == 0 || sh then return ← ret ws M fsFail
      let bs := (← rd a an) ++ (← rd b bn)
      let line := s!"net {c}: {netEscape bs}\n"
      ret ws { M with err := M.err ++ line.toUTF8 } (an + bn)
    | _ => ret ws M fsFail
  | "clever_net_send_file", [.bv _ c, .bv _ fh, .bv _ off, .bv _ len] =>
    match (ws.netH[c - 1]?).join, (if fh == 0 then none else (ws.fileH[fh - 1]?).join) with
    | some (.conn _ _ _ sh), some (p, _, m) =>
      if c == 0 || sh || (m != 0 && m != 3) then return ← ret ws M fsFail
      let content := ((ws.files.find? (·.1 == p)).map (·.2)).getD .empty
      let bs := content.extract (min off content.size) (min content.size (off + len))
      let line := s!"net {c}: {netEscape bs}\n"
      ret ws { M with err := M.err ++ line.toUTF8 } bs.size
    | _, _ => ret ws M fsFail
  | "clever_net_close", [.bv _ h] =>
    if h ≥ 1 && ((ws.netH[h - 1]?).join).isSome then
      ret { ws with netH := ws.netH.set! (h - 1) none, netW := ws.netW.filter (·.1 != h) } M 0
    else ret ws M fsFail
  | "clever_net_poller", [] =>
    ret { ws with netH := ws.netH.push (some .poller) } M (ws.netH.size + 1)
  | "clever_net_watch", [.bv _ p, .bv _ h, .bv _ i] =>
    match (ws.netH[p - 1]?).join, (ws.netH[h - 1]?).join with
    | some .poller, some (.listener _) | some .poller, some (.conn _ _ _ _) | some .poller, some (.udp _) =>
      if p == 0 || h == 0 || i > 7 then return ← ret ws M fsFail
      let rw := i % 4
      let netW := ws.netW.filter (·.1 != h)
      ret { ws with netW := if rw == 0 then netW else netW.push (h, p, rw) } M 0
    | _, _ => ret ws M fsFail
  | "clever_net_watch_batch", [.bv _ p, .ptr x, .bv _ n] =>
    match (ws.netH[p - 1]?).join with
    | some .poller =>
      if p == 0 then return ← ret ws M fsFail
      let bs ← rd x n
      let cnt := n / 16
      let mut netW := ws.netW
      let mut applied := 0
      for k in List.range cnt do
        let h := le64 bs (16 * k)
        let i := le64 bs (16 * k + 8)
        if h ≥ 1 && i ≤ 7 then
          match (ws.netH[h - 1]?).join with
          | some (.listener _) | some (.conn _ _ _ _) | some (.udp _) =>
            let rw := i % 4
            netW := netW.filter (·.1 != h)
            if rw != 0 then netW := netW.push (h, p, rw)
            applied := applied + 1
          | _ => pure ()
      ret { ws with netW } M applied
    | _ => ret ws M fsFail
  | "clever_net_wait", [.bv _ p, .ptr x, .bv _ n, .bv _ _] =>
    match (ws.netH[p - 1]?).join with
    | some .poller =>
      if p == 0 then return ← ret ws M fsFail
      -- ready handles in handle order: a listener while peers are left, a connection always
      let ready := (ws.netW.qsort (·.1 < ·.1)).filterMap fun (h, q, i) =>
        if q != p then none else
        match (ws.netH[h - 1]?).join with
        | some (.listener _) => if i % 2 == 1 && ws.peer < peers.size then some (h, 1) else none
        | some (.udp _) =>
          let fl := (if i % 2 == 1 && ws.peer < peers.size then 1 else 0) + (if i / 2 % 2 == 1 then 2 else 0)
          if fl == 0 then none else some (h, fl)
        | some (.conn _ _ _ _) => some (h, i)
        | _ => none
      let evs := ready.extract 0 (n / 16)
      if evs.isEmpty then return ← ret ws M fsFail
      let bs := evs.foldl (fun acc (h, f) => acc ++ le64Bytes h ++ le64Bytes f) ByteArray.empty
      let M ← wr M x bs
      ret ws M evs.size
    | _ => ret ws M fsFail
  | "clever_net_pair", [] => ret ws M 0
  | "clever_net_listen_on", [.ptr _, .bv _ _, .bv _ port]
  | "clever_net_listen_reuseport", [.ptr _, .bv _ _, .bv _ port] =>
    ret { ws with netH := ws.netH.push (some (.listener (if port == 0 then 40000 else port))) } M (ws.netH.size + 1)
  | "clever_net_connect_timeout", [.ptr _, .bv _ _, .bv _ _, .bv _ _]
  | "clever_net_connect_start", [.ptr _, .bv _ _, .bv _ _] => peer ws
  | "clever_net_connect_check", [.bv _ c] =>
    match (ws.netH[c - 1]?).join with
    | some (.conn _ _ _ _) => ret ws M (if c == 0 then fsFail else 0)
    | _ => ret ws M fsFail
  | "clever_net_trap_signals", [] => ret ws M 0
  | "clever_net_stopped", [] => ret ws M 0
  | "clever_net_shutdown", [.bv _ c] =>
    match (ws.netH[c - 1]?).join with
    | some (.conn b pos i _) =>
      if c == 0 then return ← ret ws M fsFail
      ret { ws with netH := ws.netH.set! (c - 1) (some (.conn b pos i true)) } M 0
    | _ => ret ws M fsFail
  | "clever_net_set_nodelay", [.bv _ c, .bv _ on] =>
    match (ws.netH[c - 1]?).join with
    | some (.conn _ _ _ _) => ret ws M (if c == 0 || on > 1 then fsFail else 0)
    | _ => ret ws M fsFail
  | "clever_net_peer_addr", [.bv _ c, .ptr x, .bv _ n] =>
    match (ws.netH[c - 1]?).join with
    | some (.conn _ _ i _) =>
      if c == 0 then return ← ret ws M fsFail
      -- the oracle's peer number `i` is at 127.0.0.1, port 50000 + i
      let bs := s!"127.0.0.1:{50000 + i}".toUTF8
      let M ← wr M x (bs.extract 0 (min n bs.size))
      ret ws M bs.size
    | _ => ret ws M fsFail
  | "clever_net_udp_bind", [.ptr _, .bv _ _, .bv _ port]
  | "clever_net_udp_bind_reuseport", [.ptr _, .bv _ _, .bv _ port] =>
    if port > 65535 then ret ws M 0
    else ret { ws with netH := ws.netH.push (some (.udp (if port == 0 then 40000 else port))) } M (ws.netH.size + 1)
  | "clever_net_udp_port", [.bv _ s] =>
    match (ws.netH[s - 1]?).join with
    | some (.udp port) => ret ws M (if s == 0 then 0 else port)
    | _ => ret ws M 0
  | "clever_net_udp_send_to", [.bv _ s, .ptr hp, .bv _ hn, .bv _ port, .ptr sp, .bv _ sn] =>
    match (ws.netH[s - 1]?).join with
    | some (.udp _) =>
      if s == 0 || hn == 0 || hn ≥ 256 || port > 65535 then return ← ret ws M fsFail
      let hbs ← rd hp hn
      if hbs.data.any (· == 0) then return ← ret ws M fsFail
      let sbs ← rd sp sn
      let host := String.fromUTF8! hbs
      let line := s!"udp {s} -> {host}:{port}: {netEscape sbs}\n"
      ret ws { M with err := M.err ++ line.toUTF8 } sn
    | _ => ret ws M fsFail
  | "clever_net_udp_recv_from", [.bv _ s, .ptr bp, .bv _ bn, .ptr pp, .bv _ pn] =>
    match (ws.netH[s - 1]?).join with
    | some (.udp _) =>
      if s == 0 then return ← ret ws M fsFail
      match peers[ws.peer]? with
      | none => ret ws M (fsFail - 1)
      | some b =>
        let bs := b.extract 0 (min b.size bn)
        let M ← wr M bp bs
        let M ← if pn > 0 then do
            let ptxt := s!"127.0.0.1:{50000 + ws.peer}".toUTF8
            let pad := ptxt.extract 0 (min pn ptxt.size) ++ ByteArray.mk (Array.replicate (pn - min pn ptxt.size) 0)
            wr M pp pad
          else pure M
        ret { ws with peer := ws.peer + 1 } M bs.size
    | _ => ret ws M fsFail
  | "clever_net_udp_send_batch", [.bv _ s, .ptr mp, .bv _ mn, .ptr dp, .bv _ dn] =>
    match (ws.netH[s - 1]?).join with
    | some (.udp _) =>
      if s == 0 then return ← ret ws M fsFail
      let ms ← rd mp mn
      let ds ← rd dp dn
      let mut log := ""
      let mut done := 0
      for i in List.range (mn / 32) do
        let (a, b) := (le64 ms (32 * i + 16), le64 ms (32 * i + 24))
        let (seg, off, len) := (a / 2 ^ 32, b % 2 ^ 32, b / 2 ^ 32)
        if off + len > dn then
          return ← ret ws { M with err := M.err ++ log.toUTF8 } (if done == 0 then fsFail else done)
        let g := fun k => (ms.get! (32 * i + k)).toNat
        let v4 := (List.range 10).all (g · == 0) && g 10 == 255 && g 11 == 255
        let host := if v4 then ".".intercalate ((List.range 4).map fun k => toString (g (12 + k)))
          else ":".intercalate ((List.range 8).map fun k =>
            String.ofList (Nat.toDigits 16 (g (2 * k) * 256 + g (2 * k + 1))))
        let parts := if seg == 0 || len == 0 then 1 else (len + seg - 1) / seg
        for j in List.range parts do
          let lo := j * seg
          let hi := if seg == 0 then len else min len (lo + seg)
          log := log ++ s!"udp {s} -> {host}:{a % 65536}: {netEscape (ds.extract (off + lo) (off + hi))}\n"
        done := done + parts
      ret ws { M with err := M.err ++ log.toUTF8 } done
    | _ => ret ws M fsFail
  | "clever_net_udp_recv_batch", [.bv _ s, .ptr mp, .bv _ mn, .ptr bp, .bv _ bn] =>
    match (ws.netH[s - 1]?).join with
    | some (.udp _) =>
      if s == 0 || mn < 32 || bn < mn / 32 then return ← ret ws M fsFail
      let stride := min 65535 (bn / (mn / 32))
      let got := (peers.extract ws.peer (ws.peer + min 64 (mn / 32))).toList
      if got.isEmpty then return ← ret ws M (fsFail - 1)
      let mut mem := M
      let mut recs := ByteArray.empty
      for (b, k) in got.zipIdx do
        let bs := b.extract 0 (min b.size stride)
        if bs.size > 0 then mem ← wr mem (bp + k * stride) bs
        recs := recs ++ ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 127, 0, 0, 1]⟩ ++
          le64Bytes (50000 + ws.peer + k) ++ le64Bytes (k * stride + bs.size * 2 ^ 32)
      let M ← wr mem mp recs
      ret { ws with peer := ws.peer + got.length } M got.length
    | _ => ret ws M fsFail
  | "clever_net_udp_close", [.bv _ s] =>
    match (ws.netH[s - 1]?).join with
    | some (.udp _) =>
      if s == 0 then ret ws M fsFail
      else ret { ws with netH := ws.netH.set! (s - 1) none, netW := ws.netW.filter (·.1 != s) } M 0
    | _ => ret ws M fsFail
  | _, _ => throw s!"Interp: {name}: bad arguments"

/-- Deterministic host-simulated MMIO register operations (`Clever/Prelude/mmio.clv`).
Reads and writes a byte-addressed simulated MMIO map inside `M.ws.mmio` (little-endian,
unwritten bytes default to 0) and increments the capability's `ops` counter at offset 16.
Works both with and without `Io` (`world`), so standalone driver tests run in `clever run`. -/
def mmioCall (name : String) (args : List Val) (M : Mem) (_sp _roLo _roHi : Nat) :
    Option (Except String (Outcome × Mem)) :=
  if !name.startsWith "clever_mmio_" then none else
  let mmioGet (m : Array (Nat × UInt8)) (addr : Nat) : UInt8 :=
    match m.find? (·.1 == addr) with
    | some (_, b) => b
    | none => 0
  let mmioSet (m : Array (Nat × UInt8)) (addr : Nat) (b : UInt8) : Array (Nat × UInt8) :=
    match m.findIdx? (·.1 == addr) with
    | some idx => m.set! idx (addr, b)
    | none => m.push (addr, b)
  let readBytes (m : Array (Nat × UInt8)) (addr n : Nat) : Nat :=
    (List.range n).foldl (fun acc k =>
      acc + (mmioGet m ((addr + k) % 2 ^ 64)).toNat * 256 ^ k) 0
  let writeBytes (m : Array (Nat × UInt8)) (addr n v : Nat) : Array (Nat × UInt8) :=
    (List.range n).foldl (fun m k =>
      mmioSet m ((addr + k) % 2 ^ 64) (UInt8.ofNat (v / 256 ^ k % 256))) m
  match name, args with
  | "clever_mmio_read8", [.bv _ base, .bv _ off] => some do
    let v := readBytes M.ws.mmio ((base + off) % 2 ^ 64) 1
    pure (.returned [.bv .w8 v], M)
  | "clever_mmio_write8", [.bv _ base, .bv _ off, .bv _ v] => some do
    let mm := writeBytes M.ws.mmio ((base + off) % 2 ^ 64) 1 v
    pure (.returned [], { M with ws := { M.ws with mmio := mm } })
  | "clever_mmio_read32", [.bv _ base, .bv _ off] => some do
    let v := readBytes M.ws.mmio ((base + off) % 2 ^ 64) 4
    pure (.returned [.bv .w32 v], M)
  | "clever_mmio_write32", [.bv _ base, .bv _ off, .bv _ v] => some do
    let mm := writeBytes M.ws.mmio ((base + off) % 2 ^ 64) 4 v
    pure (.returned [], { M with ws := { M.ws with mmio := mm } })
  | "clever_mmio_read64", [.bv _ base, .bv _ off] => some do
    let v := readBytes M.ws.mmio ((base + off) % 2 ^ 64) 8
    pure (.returned [.bv .w64 v], M)
  | "clever_mmio_write64", [.bv _ base, .bv _ off, .bv _ v] => some do
    let mm := writeBytes M.ws.mmio ((base + off) % 2 ^ 64) 8 v
    pure (.returned [], { M with ws := { M.ws with mmio := mm } })
  | "clever_mmio_fence_read", []
  | "clever_mmio_fence_write", []
  | "clever_mmio_fence_full", [] => some do
    pure (.returned [], M)
  | _, _ => none

/-- A call of a standard capability member, if `name` is one. -/
def ioCall (w : World) (name : String) (args : List Val) (M : Mem) (sp roLo roHi : Nat) :
    Option (Except String (Outcome × Mem)) :=
  let rd (x n : Nat) : Except String ByteArray :=
    match M.read x n sp with
    | some b => pure b
    | none => throw s!"Interp: {name}: address {x} is not readable"
  let wr (M : Mem) (x : Nat) (bs : ByteArray) : Except String Mem :=
    match M.write x bs sp roLo roHi with
    | some M => pure M
    | none => throw s!"Interp: {name}: address {x} is not writable"
  let emit (M : Mem) (stream : Nat) (bs : ByteArray) : Mem :=
    if stream == 2 then { M with err := M.err ++ bs } else { M with out := M.out ++ bs }
  -- `OutLog` at `o`: write `bs`, counting `nl` more lines
  let out (o : Nat) (bs : ByteArray) (nl : Nat) : Except String (Outcome × Mem) := do
    let log ← rd o 24
    let M := emit M (le64 log 0) bs
    let M ← wr M (o + 8) (le64Bytes ((le64 log 8 + bs.size) % 2 ^ 64))
    let M ← wr M (o + 16) (le64Bytes ((le64 log 16 + nl) % 2 ^ 64))
    pure (.returned [], M)
  -- a counter at `o` (the oracle's position): its value, and the model advanced by one
  let next (o : Nat) : Except String (Nat × Mem) := do
    let n := le64 (← rd o 8) 0
    pure (n, ← wr M o (le64Bytes ((n + 1) % 2 ^ 64)))
  -- a read of the stream at `o` found nothing: why (`In.error`)
  let ended (o : Nat) (M : Mem) : Except String Mem := do
    let M ← wr M (o + 16) (le64Bytes w.inputError)
    pure (if M.ws.inFault != 0 then M else { M with ws := { M.ws with inFault := w.inputError } })
  match name, args with
  | "clever_io_out_error", [.ptr o] => some do
    let isErr := le64 (← rd o 24) 0 == 2
    let size := if isErr then M.err.size else M.out.size
    let ws := M.ws
    let ask (a : Array Nat) : Array Nat := if a.back? == some size then a else a.push size
    let M := { M with ws := if isErr then { ws with errAsked := ask ws.errAsked }
      else { ws with outAsked := ask ws.outAsked } }
    let why := match if isErr then w.errFault else w.outFault with
      | some (at_, why) => if size > at_ then why else 0
      | none => 0
    pure (.returned [.bv .w64 why], M)
  | "clever_io_write", [.ptr o, .ptr d, .bv _ n] => some do out o (← rd d n) 0
  | "clever_io_println", [.ptr o, .ptr d, .bv _ n] => some do out o ((← rd d n).push 10) 1
  | "clever_io_print_u64", [.ptr o, .bv _ x] => some do out o ((decimal x).push 10) 1
  | "clever_io_read_byte", [.ptr o] => some do
    let st ← rd o 16
    let pos := le64 st 8
    if le64 st 0 == 0 && pos ≥ w.input.size && w.inputOpen then
      return (.trapped .unreachable, { M with ws := { M.ws with inputRequest := 1 } })
    if le64 st 0 != 0 then return (.returned [.bv .w64 256], M)
    if pos ≥ w.input.size then return (.returned [.bv .w64 256], ← ended o M)
    let M ← wr M (o + 8) (le64Bytes (pos + 1))
    pure (.returned [.bv .w64 (w.input.get! pos).toNat], M)
  | "clever_io_clock_now", [.ptr o] | "clever_io_wall_now", [.ptr o] => some do
    let (n, M) ← next o
    pure (.returned [.bv .w64 ((w.clock + n) % 2 ^ 64)], M)
  | "clever_io_clock_deadline", [.ptr o, .bv _ ms] => some do
    let (n, M) ← next o
    pure (.returned [.bv .w64 ((w.clock + n + ms * 1000000) % 2 ^ 64)], M)
  | "clever_io_read", [.ptr o, .ptr x, .bv _ n]
  | "clever_io_read_some", [.ptr o, .ptr x, .bv _ n] => some do
    let st ← rd o 16
    let pos := le64 st 8
    if le64 st 0 != 0 then return (.returned [.bv .w64 0], M)
    if n == 0 then return (.returned [.bv .w64 0], M)
    let short := name == "clever_io_read_some"
    let stop := if short then (w.inputEnds.find? (· > pos)).getD w.input.size else w.input.size
    if w.inputOpen && n > 0 && (if short then pos ≥ stop else pos + n > stop) then
      return (.trapped .unreachable, { M with ws := { M.ws with inputRequest := pos + n - stop } })
    let bs := w.input.extract (min pos stop) (min stop (pos + n))
    let M ← wr M x bs
    let M ← wr M (o + 8) (le64Bytes (pos + bs.size))
    let M ← if bs.size == 0 || (!short && bs.size < n) then ended o M else pure M
    pure (.returned [.bv .w64 bs.size], M)
  | "ioEnvLen", [.ptr x, .bv _ n] => some do
    let k ← rd x n
    let v := (w.env.find? (·.1.toUTF8.toList == k.toList)).map (·.2.size)
    pure (.returned [.bv .w64 (v.getD fsFail)], M)
  | "ioEnvByte", [.ptr x, .bv _ n, .bv _ i] => some do
    let k ← rd x n
    let v := ((w.env.find? (·.1.toUTF8.toList == k.toList)).bind (·.2[i]?)).map (·.toNat)
    pure (.returned [.bv .w64 (v.getD 0)], M)
  | "clever_io_random", [.ptr o] => some do
    let st ← rd o 16
    let n := le64 st 0
    let stream := le64 st 8
    let seed := if stream == 0 then w.seed else w.seed ^^^ ((stream * 0xD1B54A32D192ED03) % 2 ^ 64)
    let M ← wr M o (le64Bytes ((n + 1) % 2 ^ 64))
    pure (.returned [.bv .w64 (splitMix64 seed n)], M)
  | "clever_io_random_fill", [.ptr o, .ptr bp, .bv _ len] => some do
    let st ← rd o 16
    let n := le64 st 0
    let stream := le64 st 8
    let seed := if stream == 0 then w.seed else w.seed ^^^ ((stream * 0xD1B54A32D192ED03) % 2 ^ 64)
    let words := if len == 0 then 0 else (len - 1) / 8 + 1
    let M ← wr M o (le64Bytes ((n + words) % 2 ^ 64))
    let mut out := ByteArray.emptyWithCapacity len
    for k in List.range words do
      let v := splitMix64 seed (n + k)
      let wb := le64Bytes v
      let rem := len - out.size
      out := out ++ wb.extract 0 (min 8 rem)
    let M ← wr M bp out
    pure (.returned [.bv .w64 len], M)
  -- the interpreter's output and input are not terminals (the model's `OutLog.term`, `InPos.raw`)
  | "clever_io_term", [.ptr _] => some (pure (.returned [.bv .w64 0], M))
  | "clever_io_raw", [.ptr _, .bv _ _] => some (pure (.returned [.bv .w64 fsFail], M))
  -- The interpreter never executes host machine code. All handles are invalid.
  | "clever_jit_free", .ptr j :: _ | "clever_jit_free_guarded", .ptr j :: _
  | "clever_jit_call_guarded", .ptr j :: _ | "clever_jit_call_guarded_vm", .ptr j :: _
  | "clever_jit_write_exec", .ptr j :: _ | "clever_jit_grow_guarded", .ptr j :: _
  | "clever_jit_read_guarded", .ptr j :: _ | "clever_jit_write_guarded", .ptr j :: _
  | "clever_jit_alloc", .ptr j :: _ | "clever_jit_alloc_guarded", .ptr j :: _
  | "clever_jit_call4", .ptr j :: _ | "clever_jit_call_mem", .ptr j :: _
  | "clever_jit_exec_addr", .ptr j :: _ => some do
      let ops := le64 (← rd j 16) 8
      let M ← wr M (j + 8) (le64Bytes ((ops + 1) % 2 ^ 64))
      let result : List Val := match name with
        | "clever_jit_free" => [.bv .w64 fsFail]
        | "clever_jit_free_guarded" => []
        | "clever_jit_call_guarded" | "clever_jit_call_guarded_vm" => [.bv .w64 22]
        | "clever_jit_write_exec" | "clever_jit_grow_guarded"
        | "clever_jit_read_guarded" | "clever_jit_write_guarded" => [.bv .w1 0]
        | _ => [.bv .w64 0]
      pure (.returned result, M)

  | "ioCpuCount", [] => some (pure (.returned [.bv .w64 (max 1 w.cpus)], M))
  | "ioArgCount", [] => some (pure (.returned [.bv .w64 w.args.size], M))
  | "ioArgLen", [.bv _ i] => some (pure (.returned [.bv .w64 ((w.args[i]?).map (·.size) |>.getD 0)], M))
  | "ioArgByte", [.bv _ i, .bv _ k] =>
    some (pure (.returned [.bv .w64 (((w.args[i]?).bind (·[k]?)).map (·.toNat) |>.getD 0)], M))
  | _, _ =>
    if name.startsWith "clever_fs_" then some (fsCall w name args M rd wr)
    else if name.startsWith "clever_net_" then some (netCall name args M rd wr w.peers)
    else none

/-! ## The machine -/

/-- How execution of an instruction sequence ended. -/
inductive Sig where
  /-- Fell off the end. -/
  | next
  /-- Branching to the enclosing label at this depth. -/
  | br (k : Nat)
  | ret (vals : Array RV)
  | trap (r : TrapReason)
  | err (msg : String)
  deriving Inhabited

/-- Machine state after executing a sequence. -/
structure Res where
  sig  : Sig
  L    : Array RV
  M    : Mem
  sp   : Nat
  fuel : Nat
  deriving Inhabited

@[inline] private def rd (L : Array RV) : COp → RV
  | .loc i => L[i]!
  | .imm v => v

private def opName (f : CFunc) : COp → String
  | .loc i => s!"local {f.names[i]!}#{i}"
  | .imm _ => "immediate"

private def undefMsg (f : CFunc) (L : Array RV) (ops : List COp) : String :=
  let bad := ops.find? fun o => rd L o matches .undef
  s!"Interp: in `{f.name}`: read of uninitialized {(bad.map (opName f)).getD "operand"}"

@[inline] private def evalAddr (L : Array RV) (a : CAddr) : Option Nat :=
  match rd L a.base with
  | .undef | .vec _ => none
  | .v base _ =>
    match a.index with
    | none => some (base.toNat + a.offset)
    | some i =>
      match rd L i with
      | .undef => none
      | r => some (base.toNat + r.toNat * a.scale + a.offset)

private def addrOps (a : CAddr) : List COp :=
  a.base :: a.index.toList

/-- Little-endian read of `n ≤ 8` bytes at `a` (accumulator starts at 0). -/
def loadLE (M : ByteArray) (a : Nat) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | k + 1, acc => loadLE M a k ((acc <<< 8) ||| (M.get! (a + k)).toUInt64)

/-- Little-endian write of the low `n` bytes of `v` at `a`. -/
def storeLE : ByteArray → Nat → UInt64 → Nat → ByteArray
  | M, _, _, 0 => M
  | M, a, v, k + 1 => storeLE (M.set! a v.toUInt8) (a + 1) (v >>> 8) k

def fill (M : ByteArray) (b : UInt8) (a n : Nat) : ByteArray := Id.run do
  let mut M := M
  for i in [a:a+n] do M := M.set! i b
  M

/-- A load of width `w` at offset `x` of `B` (`none`: a `w1` byte that is not 0/1). -/
@[inline] def ldRV (B : ByteArray) (x : Nat) : W → Option RV
  | .w128 => some (.v (loadLE B x 8 0) (loadLE B (x + 8) 8 0))
  | .w1 => let b := B.get! x; if b ≤ 1 then some (.v b.toUInt64 0) else none
  | w => some (.v (loadLE B x w.bytes 0) 0)

/-- The bytes a store of width `w` writes. -/
@[inline] def stBytes (w : W) (lo hi : UInt64) : ByteArray :=
  match w with
  | .w128 => storeLE (storeLE (zeroBytes 16) 0 lo 8) 8 hi 8
  | .w1 => ByteArray.mk #[(lo &&& 1).toUInt8]
  | w => storeLE (zeroBytes w.bytes) 0 lo w.bytes

private def setDsts (L : Array RV) (dsts : Array Nat) (vals : Array RV) : Array RV := Id.run do
  let mut L := L
  for h : j in [0:dsts.size] do
    L := L.set! dsts[j] vals[j]!
  L

private def evalOps (L : Array RV) (ops : Array COp) : Option (Array RV) := Id.run do
  let mut out := Array.mkEmpty ops.size
  for o in ops do
    match rd L o with
    | .undef => return none
    | r => out := out.push r
  some out

private def outOfFuel (P : Prog) (f : CFunc) : String :=
  s!"Interp: out of fuel (step budget of {P.fuel0} instructions exhausted, in `{f.name}`)"

private def memErr (f : CFunc) (what : String) (a n sp : Nat) : String :=
  s!"Interp: in `{f.name}`: invalid memory {what} of {n} bytes at address {a} \
    (stack top {sp})"

@[inline] private def errR (msg : String) (L : Array RV) (M : Mem) (sp fuel : Nat) : Res :=
  ⟨.err msg, L, M, sp, fuel⟩

mutual
/-- Execute `body` from instruction `i`. -/
partial def exec (P : Prog) (f : CFunc) (depth : Nat) (body : Array CInst) (i : Nat)
    (L : Array RV) (M : Mem) (sp fuel : Nat) : Res :=
  if h : i < body.size then
    if fuel == 0 then ⟨.err (outOfFuel P f), L, M, sp, 0⟩ else
    let fuel := fuel - 1
    match body[i] with
    | .bin dst op w a b =>
      match rd L a, rd L b with
      | .v alo ahi, .v blo bhi =>
        exec P f depth body (i + 1) (L.set! dst (binRV op w alo ahi blo bhi)) M sp fuel
      | _, _ => errR (undefMsg f L [a, b]) L M sp fuel
    | .not dst w a =>
      match rd L a with
      | .v lo hi => exec P f depth body (i + 1) (L.set! dst (notRV w lo hi)) M sp fuel
      | _ => errR (undefMsg f L [a]) L M sp fuel
    | .trunc dst w a =>
      match rd L a with
      | .v lo hi => exec P f depth body (i + 1) (L.set! dst (truncRV w lo hi)) M sp fuel
      | _ => errR (undefMsg f L [a]) L M sp fuel
    | .sext dst fw tw a =>
      match rd L a with
      | .v lo hi => exec P f depth body (i + 1) (L.set! dst (sextRV fw tw lo hi)) M sp fuel
      | _ => errR (undefMsg f L [a]) L M sp fuel
    | .mov dst a =>
      match rd L a with
      | .undef => errR (undefMsg f L [a]) L M sp fuel
      | r => exec P f depth body (i + 1) (L.set! dst r) M sp fuel
    | .select dst c a b =>
      match rd L c, rd L a, rd L b with
      | .undef, _, _ | _, .undef, _ | _, _, .undef => errR (undefMsg f L [c, a, b]) L M sp fuel
      | rc, ra, rb =>
        exec P f depth body (i + 1) (L.set! dst (if rc.isTrue then ra else rb)) M sp fuel
    | .alloca dst size align =>
      let base := Core.alignUp sp align
      let top := base + size
      let B := fill M.b 0 base (min top M.b.size - min base M.b.size)
      let B := if top ≤ B.size then B else Id.run do
        let mut B := B
        for _ in [B.size:max top (2 * B.size)] do B := B.push 0
        B
      exec P f depth body (i + 1) (L.set! dst (RV.ofNat base)) { M with b := B } top fuel
    | .addr dst a =>
      match evalAddr L a with
      | some x => exec P f depth body (i + 1) (L.set! dst (RV.ofNat x)) M sp fuel
      | none => errR (undefMsg f L (addrOps a)) L M sp fuel
    | .load dst w a =>
      match evalAddr L a with
      | none => errR (undefMsg f L (addrOps a)) L M sp fuel
      | some x =>
        let n := w.bytes
        let src : Option (ByteArray × Nat) :=
          if x ≥ heapBase then (M.h.read x n).map (·, 0)
          else if x + n ≤ sp then some (M.b, x) else none
        match src with
        | some (B, o) =>
          match ldRV B o w with
          | some r => exec P f depth body (i + 1) (L.set! dst r) M sp fuel
          | none => errR s!"Interp: in `{f.name}`: load i1 at address {x} found byte {B.get! o} (not 0/1)" L M sp fuel
        | none => errR (memErr f "load" x n sp) L M sp fuel
    | .store w a v =>
      match evalAddr L a, rd L v with
      | some x, .v lo hi =>
        let n := w.bytes
        if x ≥ heapBase then
          match M.write x (stBytes w lo hi) sp P.roLo P.roHi with
          | some M => exec P f depth body (i + 1) L M sp fuel
          | none => errR (memErr f "store" x n sp) L M sp fuel
        else if x + n ≤ sp && (x + n ≤ P.roLo || P.roHi ≤ x) then
          let B := match w with
            | .w128 => storeLE (storeLE M.b x lo 8) (x + 8) hi 8
            | .w1 => M.b.set! x (lo &&& 1).toUInt8
            | _ => storeLE M.b x lo n
          exec P f depth body (i + 1) L { M with b := B } sp fuel
        else errR (memErr f "store" x n sp) L M sp fuel
      | _, _ => errR (undefMsg f L (v :: addrOps a)) L M sp fuel
    | .memcpy d s n =>
      match evalAddr L d, evalAddr L s with
      | some xd, some xs =>
        if n == 0 then exec P f depth body (i + 1) L M sp fuel
        else match M.read xs n sp with
          | none => errR (memErr f "memcpy" xs n sp) L M sp fuel
          | some tmp =>
            match M.write xd tmp sp P.roLo P.roHi with
            | some M => exec P f depth body (i + 1) L M sp fuel
            | none => errR (memErr f "memcpy" xd n sp) L M sp fuel
      | _, _ => errR (undefMsg f L (addrOps d ++ addrOps s)) L M sp fuel
    | .memset d b n =>
      match evalAddr L d with
      | some xd =>
        if n == 0 then exec P f depth body (i + 1) L M sp fuel
        else if xd < heapBase && xd + n ≤ sp && (xd + n ≤ P.roLo || P.roHi ≤ xd) then
          exec P f depth body (i + 1) L { M with b := fill M.b b xd n } sp fuel
        else match M.write xd (fill (zeroBytes n) b 0 n) sp P.roLo P.roHi with
          | some M => exec P f depth body (i + 1) L M sp fuel
          | none => errR (memErr f "memset" xd n sp) L M sp fuel
      | none => errR (undefMsg f L (addrOps d)) L M sp fuel
    | .prim dsts p args tys =>
      match evalOps L args with
      | none => errR (undefMsg f L args.toList) L M sp fuel
      | some vals =>
        let pvs := (tys.toList.zip vals.toList).map fun (t, r) => r.toPVal t
        let rs := p.eval pvs
        -- a float primitive of a module legalized for `w32` gives limbs
        let rs := match p with
          | .float _ => if rs.length != dsts.size then FloatPrim.splitLimbs rs else rs
          | _ => rs
        if rs.length != dsts.size then
          errR s!"Interp: in `{f.name}`: primitive {p.name} returned {rs.length} values" L M sp fuel
        else exec P f depth body (i + 1) (setDsts L dsts (rs.map RV.ofPVal).toArray) M sp fuel
    | .vload dst lane n a =>
      match evalAddr L a with
      | none => errR (undefMsg f L (addrOps a)) L M sp fuel
      | some x =>
        let k := lane.bytes
        match M.read x (n * k) sp with
        | some B =>
          let lanes := (Array.range n).map fun j => (loadLE B (j * k) k 0).toNat
          exec P f depth body (i + 1) (L.set! dst (.vec lanes)) M sp fuel
        | none => errR (memErr f "vload" x (n * k) sp) L M sp fuel
    | .vstore lane n a v =>
      match evalAddr L a, rd L v with
      | some x, .vec lanes =>
        let k := lane.bytes
        let B := (List.range n).foldl
          (fun B j => storeLE B (j * k) (UInt64.ofNat (lanes.getD j 0)) k) (zeroBytes (n * k))
        match M.write x B sp P.roLo P.roHi with
        | some M => exec P f depth body (i + 1) L M sp fuel
        | none => errR (memErr f "vstore" x (n * k) sp) L M sp fuel
      | _, _ => errR (undefMsg f L (v :: addrOps a)) L M sp fuel
    | .assume c origin =>
      match rd L c with
      | .undef => errR (undefMsg f L [c]) L M sp fuel
      | rc =>
        if rc.isTrue then exec P f depth body (i + 1) L M sp fuel
        else errR s!"Interp: in `{f.name}`: assume violated: {origin}" L M sp fuel
    | .copyBytes d s cn =>
      match evalAddr L d, evalAddr L s, rd L cn with
      | some xd, some xs, .v nlo _ =>
        let n := nlo.toNat
        if n == 0 then exec P f depth body (i + 1) L M sp fuel
        else if xd < xs + n && xs < xd + n then
          errR s!"Interp: in `{f.name}`: copyBytes of {n} bytes: ranges at {xd} and {xs} overlap" L M sp fuel
        else match M.read xs n sp with
          | none => errR (memErr f "copyBytes" xs n sp) L M sp fuel
          | some tmp =>
            match M.write xd tmp sp P.roLo P.roHi with
            | some M => exec P f depth body (i + 1) L M sp fuel
            | none => errR (memErr f "copyBytes" xd n sp) L M sp fuel
      | _, _, _ => errR (undefMsg f L (cn :: addrOps d ++ addrOps s)) L M sp fuel
    | .fillBytes d cb cn =>
      match evalAddr L d, rd L cb, rd L cn with
      | some xd, .v b _, .v nlo _ =>
        let n := nlo.toNat
        if n == 0 then exec P f depth body (i + 1) L M sp fuel
        else if xd < heapBase && xd + n ≤ sp && (xd + n ≤ P.roLo || P.roHi ≤ xd) then
          exec P f depth body (i + 1) L { M with b := fill M.b b.toUInt8 xd n } sp fuel
        else match M.write xd (fill (zeroBytes n) b.toUInt8 0 n) sp P.roLo P.roHi with
          | some M => exec P f depth body (i + 1) L M sp fuel
          | none => errR (memErr f "fillBytes" xd n sp) L M sp fuel
      | _, _, _ => errR (undefMsg f L (cb :: cn :: addrOps d)) L M sp fuel
    | .call dsts fi args =>
      match evalOps L args with
      | none => errR (undefMsg f L args.toList) L M sp fuel
      | some vals =>
        let r := callF P fi vals M sp fuel (depth + 1)
        match r.sig with
        | .ret rv => exec P f depth body (i + 1) (setDsts L dsts rv) r.M sp r.fuel
        | sig => ⟨sig, L, r.M, sp, r.fuel⟩
    | .callExt dsts ii args =>
      match evalOps L args with
      | none => errR (undefMsg f L args.toList) L M sp fuel
      | some vals =>
        let imp := P.imports[ii]!
        let size := M.b.size
        let vs := (imp.params.zip vals.toList).map fun (t, r) => r.toVal t
        let builtIn := (mmioCall imp.name vs M sp P.roLo P.roHi).orElse fun _ =>
          P.world.bind (ioCall · imp.name vs M sp P.roLo P.roHi)
        match builtIn with
        | some (.error msg) => ⟨.err msg, L, M, sp, fuel⟩
        | some (.ok (.trapped r, M')) => ⟨.trap r, L, M', sp, fuel⟩
        | some (.ok (.returned rs, M')) =>
          exec P f depth body (i + 1) (setDsts L dsts (rs.map RV.ofVal).toArray) M' sp fuel
        | none =>
        match P.host imp.name vs M.b with
        | .error msg => ⟨.err msg, L, M, sp, fuel⟩
        | .ok (.trapped r, B') => ⟨.trap r, L, { M with b := B' }, sp, fuel⟩
        | .ok (.returned rs, B') =>
          let M' := { M with b := B' }
          if B'.size != size then
            ⟨.err s!"Interp: extern `{imp.name}` changed the memory size", L, M', sp, fuel⟩
          else if rs.length != imp.results.length ||
              !(rs.zip imp.results).all (fun (v, t) => v.hasTy t) then
            ⟨.err s!"Interp: extern `{imp.name}` returned {rs}, expected types {imp.results}",
              L, M', sp, fuel⟩
          else exec P f depth body (i + 1) (setDsts L dsts (rs.map RV.ofVal).toArray) M' sp fuel
    | .trap r => ⟨.trap r, L, M, sp, fuel⟩
    | .halloc dst cs =>
      match rd L cs with
      | .v lo _ =>
        let size := lo.toNat
        if M.h.used + heapCost size > P.heapLimit then ⟨.trap .outOfMemory, L, M, sp, fuel⟩
        else if size ≥ 2 ^ 32 then
          errR s!"Interp: in `{f.name}`: heap block of {size} bytes (the interpreter's blocks are below 4 GiB)" L M sp fuel
        else
          let (h, a) := M.h.alloc size
          exec P f depth body (i + 1) (L.set! dst (RV.ofNat a)) { M with h } sp fuel
      | _ => errR (undefMsg f L [cs]) L M sp fuel
    | .hfree cq =>
      match rd L cq with
      | .v lo _ =>
        match M.h.free? lo.toNat with
        | some h => exec P f depth body (i + 1) L { M with h } sp fuel
        | none => errR s!"Interp: in `{f.name}`: hfree of address {lo.toNat}, which is not a live heap block (double free or a compiler bug)" L M sp fuel
      | _ => errR (undefMsg f L [cq]) L M sp fuel
    | .hrealloc dst cq cs =>
      match rd L cs, cq.map (rd L) with
      | .v lo _, q =>
        let size := lo.toNat
        let old : Option (Option Nat) := match q with
          | none => some none
          | some (.v a _) => some (some a.toNat)
          | some _ => none
        match old with
        | none => errR (undefMsg f L (cq.toList)) L M sp fuel
        | some old =>
        if M.h.used + heapCost size > P.heapLimit then ⟨.trap .outOfMemory, L, M, sp, fuel⟩
        else if size ≥ 2 ^ 32 then
          errR s!"Interp: in `{f.name}`: heap block of {size} bytes (the interpreter's blocks are below 4 GiB)" L M sp fuel
        else
          match M.h.realloc? old size with
          | some (h, a) => exec P f depth body (i + 1) (L.set! dst (RV.ofNat a)) { M with h } sp fuel
          | none => errR s!"Interp: in `{f.name}`: hrealloc of address {old.getD 0}, which is not a live heap block (a compiler bug)" L M sp fuel
      | _, _ => errR (undefMsg f L [cs]) L M sp fuel
    | .arenaEnter dst =>
      let (h, a) := M.h.enterArena
      exec P f depth body (i + 1) (L.set! dst (RV.ofNat a)) { M with h } sp fuel
    | .arenaExit cq =>
      match rd L cq with
      | .v lo _ =>
        match M.h.exitArena lo.toNat with
        | .ok h => exec P f depth body (i + 1) L { M with h } sp fuel
        | .error msg => errR s!"Interp: in `{f.name}`: {msg}" L M sp fuel
      | _ => errR (undefMsg f L [cq]) L M sp fuel
    | .block b =>
      let r := exec P f depth b 0 L M sp fuel
      match r.sig with
      | .next | .br 0 => exec P f depth body (i + 1) r.L r.M r.sp r.fuel
      | .br (k + 1) => { r with sig := .br k }
      | _ => r
    | .loop b =>
      let r := runLoop P f depth b L M sp fuel
      match r.sig with
      | .next => exec P f depth body (i + 1) r.L r.M r.sp r.fuel
      | _ => r
    | .ite c t e =>
      match rd L c with
      | .undef => errR (undefMsg f L [c]) L M sp fuel
      | rc =>
        let r := exec P f depth (if rc.isTrue then t else e) 0 L M sp fuel
        match r.sig with
        | .next => exec P f depth body (i + 1) r.L r.M r.sp r.fuel
        | _ => r
    | .switch c tbl arms d =>
      match rd L c with
      | .undef => errR (undefMsg f L [c]) L M sp fuel
      | rc =>
        let b := match tbl.get? rc.toNat with
          | some k => arms[k]!
          | none => d
        let r := exec P f depth b 0 L M sp fuel
        match r.sig with
        | .next => exec P f depth body (i + 1) r.L r.M r.sp r.fuel
        | _ => r
    | .br k => ⟨.br k, L, M, sp, fuel⟩
    | .brIf c k =>
      match rd L c with
      | .undef => errR (undefMsg f L [c]) L M sp fuel
      | rc => if rc.isTrue then ⟨.br k, L, M, sp, fuel⟩
              else exec P f depth body (i + 1) L M sp fuel
    | .ret vals =>
      match evalOps L vals with
      | some rv => ⟨.ret rv, L, M, sp, fuel⟩
      | none => errR (undefMsg f L vals.toList) L M sp fuel
  else ⟨.next, L, M, sp, fuel⟩

/-- Run a loop body until it falls off the end (exit) or branches outward. A branch to the
loop itself restarts it (costing one unit of fuel). Returns `next` when the loop exits. -/
partial def runLoop (P : Prog) (f : CFunc) (depth : Nat) (b : Array CInst)
    (L : Array RV) (M : Mem) (sp fuel : Nat) : Res :=
  let r := exec P f depth b 0 L M sp fuel
  match r.sig with
  | .br 0 =>
    if r.fuel == 0 then { r with sig := .err (outOfFuel P f) }
    else runLoop P f depth b r.L r.M r.sp (r.fuel - 1)
  | .br (k + 1) => { r with sig := .br k }
  | _ => r

/-- Call function number `fi` with argument values `args` (already type-checked). The
result's `sig` is `ret`, `trap` or `err`; its `sp` is the caller's. -/
partial def callF (P : Prog) (fi : Nat) (args : Array RV) (M : Mem) (sp fuel depth : Nat) :
    Res :=
  let f := P.funcs[fi]!
  if depth > P.maxDepth then
    ⟨.trap .stackOverflow, #[], M, sp, fuel⟩
  else
  let L := setDsts (Array.replicate f.nLocals RV.undef) f.params args
  let r := exec P f depth f.body 0 L M sp fuel
  match r.sig with
  | .next =>
    if f.results.isEmpty then ⟨.ret #[], #[], r.M, sp, r.fuel⟩
    else ⟨.err s!"Interp: control fell off the end of `{f.name}`, which has results",
      #[], r.M, sp, r.fuel⟩
  | .br _ => ⟨.err s!"Interp: internal error: branch escaped `{f.name}`", #[], r.M, sp, r.fuel⟩
  | sig => ⟨sig, #[], r.M, sp, r.fuel⟩
end

/-! ## Constant folding of primitives -/

/-- The largest repeat count with which `foldsPrim` evaluates a primitive at compile time. -/
def foldRepeatMax : Nat := 4096

/-- May the compiler evaluate `p` on the constants `args` (`Prim.eval`)? Not when a constant says
how often to repeat: `sqrNModPM256` with a count of `2^63 - 1` would never end. The optimizer
and its validator ask this, so that both fold the same calls. -/
def foldsPrim (p : Prim) (args : List PVal) : Bool :=
  match p, args with
  | .scalar (.limb .sqrNModPM256), [_, _, _, _, _, .bv _ count] => count ≤ foldRepeatMax
  | _, _ => true

/-! ## Entry points -/

/-- A module checked and compiled once, for any number of calls whose caller buffers take at most
`base` bytes (`callPrepared`): the data segments sit at the same addresses in all of them. -/
structure Prepared where
  prog : Prog
  /-- The bytes the caller's buffers may take. -/
  base : Nat
  /-- The memory from `base` to the stack: padding and the data segments. -/
  image : ByteArray
  sp   : Nat

/-- Check and compile `m`, its data segments placed above `base` bytes for the caller. -/
def prepare (cfg : Config) (m : Module) (base : Nat) : Except String Prepared := do
  let funcs := m.funcs.toArray
  let imports := m.imports.toArray
  let mut names : Std.HashSet String := {}
  for f in funcs do
    if names.contains f.name then
      throw s!"Interp: ill-formed Flow: duplicate function `{f.name}`"
    names := names.insert f.name
  let (M, addrs, roLo, roHi) := placeDatas (zeroBytes base) m.datas
  let cfuncs ← funcs.mapM (compileFunc funcs imports addrs)
  let sp := Core.alignUp roHi 16
  pure { prog := { funcs := cfuncs, imports, host := cfg.host, world := cfg.world, roLo, roHi,
                   maxDepth := cfg.maxDepth, fuel0 := cfg.fuel, heapLimit := m.limits.heap,
                   dataAddrs := addrs },
         base, image := M.extract base M.size ++ zeroBytes (sp - M.size), sp }

/-- The initial memory of a call with the caller's buffers `mem` (at most `base` bytes; the
rest up to `base` is zero). -/
def Prepared.memory (P : Prepared) (mem : ByteArray) : ByteArray :=
  (if mem.size < P.base then mem ++ zeroBytes (P.base - mem.size) else mem) ++ P.image

/-- Full result of `callFuncWith`. -/
structure CallResult where
  outcome : Outcome
  /-- The first `mem.size` bytes of the final memory (the caller's buffers). -/
  mem     : ByteArray
  /-- Number of fuel units used. -/
  steps   : Nat
  /-- The whole memory at the end of the call: flat part and heap (SPEC-v3 §2.4). -/
  final   : Mem := default

/-- Call `fn` of a prepared module (`callFuncWith`). The configuration's host, world and depth
limit are those it was prepared with. -/
def callPrepared (P : Prepared) (fuel : Nat) (fn : String) (args : List Val) (mem : ByteArray)
    (heap : Heap := {}) (cells : List Nat := []) : Except String CallResult := do
  if mem.size > P.base then
    throw s!"Interp: internal error: {mem.size} bytes of buffers, prepared for {P.base}"
  let M := P.memory mem
  let sp := P.sp
  let P := { P.prog with fuel0 := fuel }
  -- `emptyMarker`, as an argument or in one of the 8-byte `cells` of `mem` (a heap value
  -- lent by `&`/`&mut`), stands for the shared empty block `clv$empty` (SPEC-v3 §2.4),
  -- whose address is known only now
  let empty := (P.dataAddrs.lookup "clv$empty").getD 0
  let args := args.map fun
    | .ptr a => if a == emptyMarker then .ptr empty else .ptr a
    | v => v
  let M := cells.foldl (fun M c =>
    if loadLE M c 8 0 == UInt64.ofNat emptyMarker then storeLE M c (UInt64.ofNat empty) 8
    else M) M
  let some fi := P.funcs.findIdx? (·.name == fn)
    | throw s!"Interp: no Flow function named `{fn}`"
  let f := P.funcs[fi]!
  unless args.length == f.paramTys.size do
    throw s!"Interp: `{fn}` takes {f.paramTys.size} arguments, got {args.length}"
  for (a, t) in args.zip f.paramTys.toList do
    unless a.hasTy t do throw s!"Interp: argument {a} of `{fn}` does not have type {t}"
  let r := callF P fi (args.map RV.ofVal).toArray { b := M, h := heap } sp fuel 0
  let outcome ← match r.sig with
    | .ret vals => pure (.returned ((f.results.toList.zip vals.toList).map fun (t, v) => v.toVal t))
    | .trap reason => pure (.trapped reason)
    | .err msg => throw msg
    | _ => throw "Interp: internal error: bad call result"
  pure { outcome, mem := r.M.b.extract 0 mem.size, steps := fuel - r.fuel, final := r.M }

/-- `callFunc` with an explicit configuration (fuel, host functions, depth limit). It checks and
compiles the whole module: for many calls, `prepare` it once. -/
def callFuncWith (cfg : Config) (m : Module) (fn : String) (args : List Val) (mem : ByteArray)
    (heap : Heap := {}) (cells : List Nat := []) : Except String CallResult := do
  callPrepared (← prepare cfg m mem.size) cfg.fuel fn args mem heap cells

/-- Run `fn` of module `m` on raw Flow arguments, with `mem` as the initial memory contents
(`mem` holds caller-allocated buffers that pointer arguments refer to; data segments and the
stack are placed above `mem.size` by the interpreter). Returns the outcome and the final
memory (its first `mem.size` bytes, i.e. the caller's buffers). `fuel` bounds the number of
executed instructions; running out is an error (not a trap). Calling an `Import` is an error
(no host functions by default; see `callFuncWith`/`Config.host`). -/
def callFunc (m : Module) (fn : String) (args : List Val) (mem : ByteArray)
    (fuel : Nat := 100000000) : Except String (Outcome × ByteArray) := do
  let r ← callFuncWith { fuel } m fn args mem
  pure (r.outcome, r.mem)

/-! ## Host interface: Core values -/

/-- Result of `runFunction`, at the level of Core values. -/
structure RunResult where
  /-- `.ok v` with the return value (`Value.unit` for `Unit`), or `.error r` if it trapped. -/
  outcome : Except TrapReason Core.Value
  /-- Final contents of every `&mut` argument, as `(parameter name, value)`, in parameter
  order (empty if the call trapped). -/
  mutated : List (String × Core.Value) := []
  /-- What a run of `main` wrote to standard output and standard error (SPEC-v3 §4.4). -/
  out : ByteArray := .empty
  err : ByteArray := .empty
  /-- The world a run of `main` left (its file system is written back by `clever run --root`). -/
  world : WState := {}
  /-- Instructions executed (fuel units used, `CallResult.steps`). -/
  steps : Nat := 0
  deriving Inhabited

/-- Stable textual rendering used by `clever run` and test expectations:
* returned: the rendered value (`Value.render`) on the first line, then one line
  `name = value` per `&mut` parameter;
* trapped: the single line `trap: <reason>` (`TrapReason.toString`). -/
def RunResult.render (r : RunResult) : String :=
  match r.outcome with
  | .error reason => s!"trap: {reason}"
  | .ok v => "\n".intercalate (v.render :: r.mutated.map fun (n, x) => s!"{n} = {x.render}")

namespace Marshal

open Clever.Core (Value Ty RecordEnv)

def coreW : Core.Width → W
  | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64 | .w128 => .w128

/-- Flow width of a scalar Core type (`Unit` has none). -/
def scalarW? : Ty → Option W
  | .bool => some .w1
  | .uint w | .sint w | .float w _ => some (coreW w)
  | _ => none

/-- Write `v : t` at `off` (layout from `Core.Ty.sizeOf`/`alignOf`/`fieldOffsets`). -/
partial def encode (env : RecordEnv) (t : Ty) (v : Value) (M : ByteArray) (off : Nat) :
    Except String ByteArray :=
  match t, v with
  | .bool, .bool b => pure (M.set! off (if b then 1 else 0))
  | .uint w, .uint _ n | .sint w, .sint _ n | .float w _, .float _ n =>
    pure (storeBytes M off n w.bytes)
  | .unit, .unit => pure M
  | .array e _, .array _ xs | .slice e, .slice _ xs => do
    let stride := Ty.sizeOf env e
    let mut M := M
    let mut i := 0
    for x in xs do
      M ← encode env e x M (off + i * stride)
      i := i + 1
    pure M
  | .record r, .record _ fs => do
    let some d := env.find? r | throw s!"Interp: unknown record `{r}`"
    let offs := Core.fieldOffsets env d
    let mut M := M
    for ((fd, x), o) in (d.fields.zip fs).zip offs do
      M ← encode env fd.ty x M (off + o)
    pure M
  | t@(.adt ..), .variant _ vn fs => do
    -- SPEC-v3 §1.3: the whole object zeroed, then the tag, then the variant's fields
    let some d := env.enumDef? t | throw s!"Interp: unknown enum {t}"
    let some (_, vd) := d.variant? vn | throw s!"Interp: `{t}` has no variant `{vn}`"
    let mut M := storeBytes M off 0 (Ty.sizeOf env t)
    M := storeBytes M off vd.discr d.tagWidth.bytes
    let offs := Core.variantFieldOffsets env d vd
    for ((fd, x), o) in (vd.fields.zip fs).zip offs do
      M ← encode env fd.ty x M (off + o)
    pure M
  | t, v => throw s!"Interp: cannot store {v.render} as {t}"
where
  storeBytes (M : ByteArray) (off n : Nat) : Nat → ByteArray
    | 0 => M
    | k + 1 => storeBytes (M.set! off (n % 256).toUInt8) (off + 1) (n / 256) k

/-- Read a value of type `t` at `off`. -/
partial def decode (env : RecordEnv) (t : Ty) (M : ByteArray) (off : Nat) :
    Except String Value :=
  match t with
  | .bool =>
    match M.get! off with
    | 0 => pure (.bool false)
    | 1 => pure (.bool true)
    | b => throw s!"Interp: Bool in memory at {off} holds byte {b} (not 0/1)"
  | .uint w => pure (.uint w (readBytes off w.bytes 0))
  | .sint w => pure (.sint w (readBytes off w.bytes 0))
  | .float w _ => pure (.float w (readBytes off w.bytes 0))
  | .unit => pure .unit
  | .array e n => do
    let stride := Ty.sizeOf env e
    pure (.array e (← (List.range n).mapM fun i => decode env e M (off + i * stride)))
  | .record r => do
    let some d := env.find? r | throw s!"Interp: unknown record `{r}`"
    let offs := Core.fieldOffsets env d
    pure (.record r (← (d.fields.zip offs).mapM fun (fd, o) => decode env fd.ty M (off + o)))
  | t@(.adt ..) => do
    let some d := env.enumDef? t | throw s!"Interp: unknown enum {t}"
    let tag := readBytes off d.tagWidth.bytes 0
    let some vd := d.variants.find? (·.discr == tag)
      | throw s!"Interp: enum {t} in memory at {off} holds tag {tag}, not a variant"
    let offs := Core.variantFieldOffsets env d vd
    pure (.variant t vd.name (← (vd.fields.zip offs).mapM fun (fd, o) =>
      decode env fd.ty M (off + o)))
  | t => throw s!"Interp: cannot read a value of type {t} from memory"
where
  readBytes (off : Nat) : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => readBytes off k (acc * 256 + (M.get! (off + k)).toNat)

/-- Map logical (Lower-convention) arguments onto the actual Flow parameter types of a
possibly legalized function: a `bv w` value goes into one wider-or-equal `bv v` parameter
(widened booleans / small ints), or is split into `w / v` narrower `bv v` limbs, low first
(wasm `i128 → (lo, hi)`, w32 32-bit limbs). -/
partial def adaptArgs (fn : String) : List Val → List VTy → Except String (List Val)
  | [], [] => pure []
  | .ptr a :: ls, .ptr :: ts => do pure (.ptr a :: (← adaptArgs fn ls ts))
  | .bv w n :: ls, .bv v :: ts => do
    if w.bits ≤ v.bits then pure (.bv v n :: (← adaptArgs fn ls ts))
    else if w.bits % v.bits == 0 then
      let k := w.bits / v.bits
      let more := ts.take (k - 1)
      unless more.length == k - 1 && more.all (· == .bv v) do
        throw s!"Interp: cannot split a {w} argument of `{fn}` into {v} parameters"
      let limbs := (List.range k).map fun j => Val.bv v ((n >>> (j * v.bits)) % v.modulus)
      pure (limbs ++ (← adaptArgs fn ls (ts.drop (k - 1))))
    else throw s!"Interp: cannot pass a {w} argument of `{fn}` as {v}"
  | ls, ts => throw s!"Interp: Flow parameters {ts} of `{fn}` do not match the Core \
      signature (remaining logical arguments {ls})"

/-- Inverse of `adaptArgs` for a function's results: rebuild the logical scalar results of
widths `ws` from the actual Flow results. -/
partial def combineResults (fn : String) : List W → List Val → Except String (List Nat)
  | [], [] => pure []
  | w :: ws, .bv v n :: rs => do
    if w.bits ≤ v.bits then
      unless n < w.modulus do
        throw s!"Interp: result {n} of `{fn}` does not fit its Core type width {w}"
      pure (n :: (← combineResults fn ws rs))
    else if w.bits % v.bits == 0 then
      let k := w.bits / v.bits
      let limbs := (Val.bv v n :: rs).take k
      unless limbs.length == k && limbs.all (fun l => l.hasTy (.bv v)) do
        throw s!"Interp: missing or ill-typed result limbs of `{fn}`"
      let n := limbs.foldr (fun l acc => match l with
        | .bv _ x => (acc <<< v.bits) + x
        | _ => acc) 0
      pure (n :: (← combineResults fn ws (rs.drop (k - 1))))
    else throw s!"Interp: cannot read a {w} result of `{fn}` from {v}"
  | ws, rs => throw s!"Interp: Flow results {rs} of `{fn}` do not match the Core result \
      widths {ws}"

end Marshal

namespace Marshal

open Clever.Core (Value Ty RecordEnv)

/-- A host-made heap block holding `xs : List e` (SPEC-v3 §2.4: what `clv_bytes_new` and a
copy of the elements make): `rc = 1`, `len = cap = xs.length`; `emptyMarker` (the shared
empty block) for no elements. -/
def mkBlock (env : RecordEnv) (heap : Heap) (e : Ty) (xs : List Value) :
    Except String (Heap × Nat) := do
  if xs.isEmpty then return (heap, emptyMarker)
  let esz := max 1 (Ty.sizeOf env e)
  let size := 32 + xs.length * esz
  let mut B := zeroBytes size
  B ← encode env .u64 (.uint .w64 1) B 0
  B ← encode env .u64 (.uint .w64 xs.length) B 8
  B ← encode env .u64 (.uint .w64 xs.length) B 16
  let mut i := 0
  for x in xs do
    B ← encode env e x B (32 + i * esz)
    i := i + 1
  pure ({ blocks := heap.blocks.push (some B), used := heap.used + heapCost size },
        blockAddr heap.blocks.size)

/-- Store a value of type `t` at `off` of `M`, making the heap blocks its heap parts need
(SPEC-v3 §2.3, §1.7 D4): a buffer inside an aggregate is a block of its own (a real one even
when empty, so no host marker sits in memory), a boxed field of an enum a cell (`rc = 1`, the
value at offset 32) holding its value. Everything else is `encode`. The blocks belong to the
value: a callee that takes it by value drops them. -/
partial def encodeH (env : RecordEnv) (heap : Heap) (t : Ty) (v : Value) (M : ByteArray)
    (off : Nat) : Except String (Heap × ByteArray) := do
  match t, v with
  | .buf e, .buf _ xs =>
    let (heap, a) ← realBlock heap e xs
    pure (heap, ← encode env .u64 (.uint .w64 a) M off)
  -- a `String` field (records keep the type; its value is its UTF-8 bytes)
  | .str, .str bs =>
    let (heap, a) ← realBlock heap (.uint .w8) (bs.map (.uint .w8 ·))
    pure (heap, ← encode env .u64 (.uint .w64 a) M off)
  | .record r, .record _ fs =>
    let some d := env.find? r | throw s!"Interp: unknown record `{r}`"
    let mut M := M
    let mut heap := heap
    for ((fd, x), o) in (d.fields.zip fs).zip (Core.fieldOffsets env d) do
      (heap, M) ← encodeH env heap fd.ty x M (off + o)
    pure (heap, M)
  | .array e _, .array _ xs =>
    let stride := Ty.sizeOf env e
    let mut M := M
    let mut heap := heap
    for (x, i) in xs.zipIdx do
      (heap, M) ← encodeH env heap e x M (off + i * stride)
    pure (heap, M)
  | t@(.adt ..), .variant _ vn fs =>
    let some d := env.enumDef? t | throw s!"Interp: unknown enum {t}"
    let some (_, vd) := d.variant? vn | throw s!"Interp: `{t}` has no variant `{vn}`"
    -- the object zeroed with its tag, then the fields
    let mut M := zeroAt M off (Ty.sizeOf env t)
    M ← encode env (.uint d.tagWidth) (.uint d.tagWidth vd.discr) M off
    let mut heap := heap
    for ((fd, x), o) in (vd.fields.zip fs).zip (Core.variantFieldOffsets env d vd) do
      if fd.boxed then
        let sz := Ty.sizeOf env fd.ty
        let (h1, B) ← encodeH env heap fd.ty x (zeroBytes (32 + sz)) 32
        let B ← encode env .u64 (.uint .w64 1) B 0
        heap := { blocks := h1.blocks.push (some B), used := h1.used + heapCost (32 + sz) }
        M ← encode env .u64 (.uint .w64 (blockAddr h1.blocks.size)) M (off + o)
      else
        (heap, M) ← encodeH env heap fd.ty x M (off + o)
    pure (heap, M)
  | t, v => pure (heap, ← encode env t v M off)
where
  zeroAt (M : ByteArray) (off : Nat) : Nat → ByteArray
    | 0 => M
    | k + 1 => zeroAt (M.set! off 0) (off + 1) k
  realBlock (heap : Heap) (e : Ty) (xs : List Value) : Except String (Heap × Nat) := do
    if xs.isEmpty then
      let B ← encode env .u64 (.uint .w64 1) (zeroBytes 32) 0
      pure ({ blocks := heap.blocks.push (some B), used := heap.used + heapCost 32 },
            blockAddr heap.blocks.size)
    else mkBlock env heap e xs

/-- Does a value of type `t` hold heap parts inside an aggregate (`encodeH`)? -/
def heapAgg (env : RecordEnv) (t : Ty) : Bool := env.isHeapAgg t

/-- `n` bytes at `x` of the final memory: a heap block, or flat memory (a data segment). -/
def readAny (M : Mem) (x n : Nat) : Except String ByteArray :=
  match M.read x n M.b.size with
  | some b => pure b
  | none => throw s!"Interp: a heap value at address {x} is not readable (a compiler bug)"

/-- The contents of the block at `h` as a value of the heap type `t`. -/
def readBlock (env : RecordEnv) (M : Mem) (t : Ty) (h : Nat) : Except String Value := do
  let .buf e := t | throw s!"Interp: cannot read a heap value of type {t}"
  let hdr ← readAny M h 32
  let .uint _ len ← decode env .u64 hdr 8 | throw "Interp: bad heap header"
  let esz := max 1 (Ty.sizeOf env e)
  let data ← readAny M (h + 32) (len * esz)
  pure (.buf e (← (List.range len).mapM fun i => decode env e data (i * esz)))

/-- The host drops a heap value it received (SPEC-v3 §2.4, `clv_drop`). -/
def hostDrop (M : Mem) (h : Nat) : Except String Mem := do
  if h < heapBase then return M -- an immortal block (a data segment)
  let hdr ← readAny M h 8
  let .uint _ rc ← decode {} .u64 hdr 0 | throw "Interp: bad heap header"
  if rc ≥ 2 ^ 62 then return M
  if rc == 1 then
    match M.h.free? h with
    | some heap => pure { M with h := heap }
    | none => throw s!"Interp: the heap value at {h} is not a live block (a compiler bug)"
  else
    let b ← encode {} .u64 (.uint .w64 (rc - 1)) (zeroBytes 8) 0
    match M.write h b M.b.size 0 0 with
    | some M => pure M
    | none => throw s!"Interp: the heap value at {h} is not writable (a compiler bug)"

end Marshal

/-- A low-level call: `callFuncWith`'s signature (the reference, or the fast machine of
`Clever/Flow/InterpFast.lean`, SPEC-v3 §6.11). -/
abbrev CallFn := Config → Module → String → List Val → ByteArray → Heap → List Nat →
  Except String CallResult

open Marshal in
/-- `runFunctionWith` with the low-level call `call` (the marshalling is the same for every
engine). -/
def runFunctionVia (call : CallFn) (cfg : Config) (core : Core.Program) (m : Module)
    (fn : String) (args : List Core.Value) : Except String RunResult := do
  let env := core.recordEnv
  let some cf := core.findFunc? fn | throw s!"no function named `{fn}`"
  if cf.isExtern then throw s!"`{fn}` is extern; cannot run it"
  unless args.length == cf.params.length do
    throw s!"`{fn}` takes {cf.params.length} arguments, got {args.length}"
  for (p, v) in cf.params.zip args do
    unless v.hasType env p.ty do
      throw s!"argument `{p.name}` of `{fn}`: {v.render} does not have type {p.ty}"
  let some ff := m.findFunc? fn | throw s!"Interp: no Flow function named `{fn}`"
  let retAgg := cf.ret.isAggregate
  unless ff.sret == retAgg do
    throw s!"Interp: `{fn}`: Flow sret flag ({ff.sret}) does not match Core result type {cf.ret}"
  -- Lay out the caller's buffers: sret destination first, then every aggregate or borrowed
  -- parameter, each aligned to its type. Heap arguments are blocks the host makes
  -- (SPEC-v3 §2.4); a borrowed one is lent through an 8-byte cell holding its handle.
  let mut off := 0
  let mut bufs : List (Core.Ty × Core.Value × Nat) := []
  let mut logical : List Val := []
  let mut sretOff := 0
  let mut heap : Heap := {}
  let mut cells : List (Nat × Nat) := []
  if retAgg then
    off := Core.alignUp off (Core.Ty.alignOf env cf.ret)
    sretOff := off
    off := off + Core.Ty.sizeOf env cf.ret
    logical := logical ++ [.ptr sretOff]
  let mut mutOffs : List (String × Core.Ty × Nat) := []
  for (p, v) in cf.params.zip args do
    if p.mode == .own && p.ty.isScalar then
      match v with
      | .bool b => logical := logical ++ [.bv .w1 (if b then 1 else 0)]
      | .uint w n | .sint w n | .float w n => logical := logical ++ [.bv (coreW w) n]
      | _ => pure ()
    else if p.ty.isHeap then
      let .buf e xs := v | throw s!"Interp: argument {v.render} of `{fn}` is not a heap value"
      let (h, a) ← mkBlock env heap e xs
      heap := h
      if p.mode == .own then logical := logical ++ [.ptr a]
      else
        off := Core.alignUp off 8
        cells := cells ++ [(off, a)]
        if p.mode == .refMut then mutOffs := mutOffs ++ [(p.name, p.ty, off)]
        logical := logical ++ [.ptr off]
        off := off + 8
    else if let (.slice e, .slice _ xs) := (p.ty, v) then
      -- a slice argument: its elements in a buffer of their own, passed as `(ptr, len)`.
      -- A `&mut` slice is read back as an array of the same length.
      off := Core.alignUp off (Core.Ty.alignOf env e)
      bufs := bufs ++ [(p.ty, v, off)]
      if p.mode == .refMut then mutOffs := mutOffs ++ [(p.name, .array e xs.length, off)]
      logical := logical ++ [.ptr off, .bv .w64 xs.length]
      off := off + xs.length * Core.Ty.sizeOf env e
    else
      if heapAgg env p.ty && p.mode != .own then
        throw s!"Interp: `{fn}`: a borrowed {p.ty} (a value holding heap values) cannot be passed by the host yet"
      off := Core.alignUp off (Core.Ty.alignOf env p.ty)
      bufs := bufs ++ [(p.ty, v, off)]
      if p.mode == .refMut then mutOffs := mutOffs ++ [(p.name, p.ty, off)]
      logical := logical ++ [.ptr off]
      off := off + Core.Ty.sizeOf env p.ty
  let mut M := ByteArray.mk (Array.replicate (Core.alignUp off 16) 0)
  for (t, v, o) in bufs do
    -- a by-value aggregate holding heap values: its blocks are made here, the callee drops
    -- them (SPEC-v3 §2.3)
    if heapAgg env t then
      let (h, M') ← encodeH env heap t v M o
      heap := h
      M := M'
    else
      M ← encode env t v M o
  for (c, a) in cells do
    M ← encode env .u64 (.uint .w64 a) M c
  let flowArgs ← adaptArgs fn logical ff.paramTys
  let r ← call cfg m fn flowArgs M heap (cells.map (·.1))
  match r.outcome with
  | .trapped reason =>
    pure { outcome := .error reason, out := r.final.out, err := r.final.err, world := r.final.ws,
           steps := r.steps }
  | .returned vals =>
    let mut final := r.final
    let value ← if retAgg then
        if vals.isEmpty then decode env cf.ret r.mem sretOff
        else throw s!"Interp: sret function `{fn}` returned values {vals}"
      else if cf.ret.isHeap then
        let [.ptr h] := vals | throw s!"Interp: bad heap result {vals} of `{fn}`"
        let v ← readBlock env final cf.ret h
        final ← hostDrop final h
        pure v
      else
        -- one logical result per component (a tuple has several, `Unit` none)
        let comps := cf.ret.components
        let ws ← comps.mapM fun t => match scalarW? t with
          | some w => pure w
          | none => throw s!"Interp: `{fn}`: a result of type {t} cannot be read by the host"
        let ns ← combineResults fn ws vals
        let vs ← (comps.zip ns).mapM fun (t, n) => match t with
          | .bool => pure (Core.Value.bool (n == 1))
          | .uint cw => pure (Core.Value.uint cw n)
          | .sint cw => pure (Core.Value.sint cw n)
          | .float cw _ => pure (Core.Value.float cw n)
          | t => throw s!"Interp: bad result type {t} of `{fn}`"
        match cf.ret, vs with
        | .tuple _, vs => pure (Core.Value.tuple vs)
        | .unit, [] => pure Core.Value.unit
        | _, [v] => pure v
        | _, _ => throw s!"Interp: bad results {vals} of `{fn}`"
    let mut mutated := []
    for (n, t, o) in mutOffs do
      if t.isHeap then
        let .uint _ h ← decode env .u64 final.b o | throw "Interp: bad heap cell"
        mutated := mutated ++ [(n, ← readBlock env final t h)]
      else mutated := mutated ++ [(n, ← decode env t r.mem o)]
    -- the host drops what the cells it lent hold now (SPEC-v3 §2.4)
    for (c, _) in cells do
      let .uint _ h ← decode env .u64 final.b c | throw "Interp: bad heap cell"
      final ← hostDrop final h
    -- leak check (SPEC-v3 §2.9): reference counting is exact, so nothing is left
    let live := final.h.live
    unless final.h.arenas.isEmpty do
      throw s!"Interp: {final.h.arenas.size} arena(s) still open after `{fn}` returned (a compiler bug)"
    unless live.isEmpty && final.h.used == 0 do
      throw s!"Interp: heap leak: {live.length} block(s) still live after `{fn}` returned \
        (heapUsed {final.h.used}; a compiler bug)"
    pure { outcome := .ok value, mutated, out := final.out, err := final.err, world := final.ws,
           steps := r.steps }

/-- `runFunction` with an explicit configuration (fuel, host functions, depth limit), on the
reference machine. -/
def runFunctionWith (cfg : Config) (core : Core.Program) (m : Module) (fn : String)
    (args : List Core.Value) : Except String RunResult :=
  runFunctionVia (fun cfg m fn args mem heap cells => callFuncWith cfg m fn args mem heap cells)
    cfg core m fn args

/-- Default instruction budget of `runFunction` (10^9). -/
def runFuel : Nat := 1000000000

/-- Call function `fn` with Core-level arguments.

* `core` is the program `m` was lowered from (for parameter types, borrow modes and record
  layouts); `m` may be unlegalized or legalized for any target the interpreter accepts.
* `args` must match the Core parameters in number and type (`Value.hasType`); `&`/`&mut`
  arguments are passed as their (pointee) values and copied into fresh memory.
* Errors (unknown function, ill-typed arguments, out of fuel, import called) are plain
  messages; traps are *not* errors, they are `RunResult.outcome = .error reason`.

The budget is `runFuel` instructions; use `runFunctionWith` for another budget or for host
functions. -/
def runFunction (core : Core.Program) (m : Module) (fn : String) (args : List Core.Value) :
    Except String RunResult :=
  runFunctionWith { fuel := runFuel } core m fn args

end Clever.Flow.Interp
