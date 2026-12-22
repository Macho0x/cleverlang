import Std.Data.TreeMap
import Clever.Flow.IR
import Clever.Backend.WasmSem

/-!
# Clever.Backend.WasmIsel — instruction selection of the direct emitter

Step 1 of `Clever/Backend/WasmDirect.lean` (`clever wasm --direct`): Flow legalized for
`.wasm` to the syntax of `Clever/Backend/WasmSem.lean`, every Flow local its own wasm local,
`Addr` offsets folded into `memarg`s, `mulhiU 64` as four multiplies, 128-bit vectors as
`simd128`. Proved for the scalar fragment in `Clever/Backend/WasmProofs/Isel.lean`.
-/

namespace Clever.Backend.WasmDirect

open Clever.Flow
open Clever.Backend.Wasm

/-- The error of a construct this emitter does not compile. `tools/difftest.py` counts a
target as skipped when the compiler fails with this text. -/
def unsupported (what : String) : String :=
  s!"{what} is not supported by the direct wasm emitter (use clever wasm)"

abbrev R := Except String

/-! ## Layout -/

structure Options where
  dataBase : Nat := 1024
  stackSize : Nat := 65536
  heapReserve : Nat := 65536
  /-- `memcpy` / `memset` / alloca zero-fills of at most this many bytes are unrolled. -/
  inlineMem : Nat := 64
  /-- How far back (in instructions) stackification looks for a definition. -/
  window : Nat := 512
  /-- Run the stackification, coalescing and peephole passes (`--no-opt` keeps them: they
  are part of the emitter, not of the Flow optimizer). -/
  passes : Bool := true
  names : Bool := true
  deriving Repr, Inhabited

def defaultOptions (m : Flow.Module) : Options := { stackSize := max m.limits.stack 65536 }

def alignUp (n a : Nat) : Nat := if a == 0 then n else (n + a - 1) / a * a

structure Layout where
  dataAddrs : List (String × Nat)
  /-- The heads of the heap's free lists: 32 `i32`s (`heapHelpers`). -/
  freeBase : Nat
  dataEnd : Nat
  stackTop : Nat
  heapBase : Nat
  pages : Nat
  deriving Repr, Inhabited

def computeLayout (opts : Options) (datas : List DataSeg) : Layout :=
  let (addrs, end_) := datas.foldl (fun (acc, cur) d =>
    let a := alignUp cur (max d.align 1)
    (acc ++ [(d.name, a)], a + d.bytes.size)) ([], alignUp opts.dataBase 16)
  -- the heap's 32 free lists (`heapHelpers`), then the stack
  let freeBase := alignUp end_ 16
  let dataEnd := freeBase + 128
  let stackTop := dataEnd + alignUp opts.stackSize 16
  let pages := max 1 ((stackTop + opts.heapReserve + pageSize - 1) / pageSize)
  { dataAddrs := addrs, freeBase, dataEnd, stackTop, heapBase := stackTop, pages }

/-! ## Types -/

def holder (w : W) : VT := if w == .w64 then .i64 else .i32

def vtOf? : VTy → Option VT
  | .bv .w32 => some .i32
  | .bv .w64 => some .i64
  | .ptr => some .i32
  | .vec l n => if l.bits * n == 128 && l != .w128 then some .v128 else none
  | _ => none

def shapeOf? (l : W) (n : Nat) : Option Shape :=
  match l, n with
  | .w8, 16 => some .i8x16
  | .w16, 8 => some .i16x8
  | .w32, 4 => some .i32x4
  | .w64, 2 => some .i64x2
  | _, _ => none

def iw (t : VT) : IW := if t == .i64 then .w64 else .w32

/-! ## Instruction selection -/

structure Callee where
  idx : Nat
  params : List VT
  results : List VT
  deriving Inhabited

structure Frame where
  saved : Nat
  fp : Nat
  offs : Std.TreeMap Nat Nat
  size : Nat
  align : Nat

/-- Scratch locals of a function (declared after the Flow locals). -/
structure Scratch where
  /-- Two `i64`s for `mulhi64`. -/
  p01 : Nat
  p10 : Nat
  /-- A `v128` for the vector rotations. -/
  vt : Nat
  /-- `i64`s holding the chunks of an unrolled `memcpy`. -/
  chunk : Nat
  /-- Two `i32`s for unrolled `memcpy` / `memset` addresses. -/
  a0 : Nat
  a1 : Nat

structure Env where
  fname : String
  slots : Std.TreeMap Nat (Nat × VT)
  results : List VT
  frame : Option Frame
  funcs : Std.TreeMap String Callee
  imports : Std.TreeMap String Callee
  datas : Std.TreeMap String Nat
  dataEnd : Nat
  scratch : Scratch
  inlineMem : Nat
  /-- The heap helpers `halloc`, `hfree`, `hrealloc` (`heapHelpers`), if the module allocates. -/
  heap : Option (Nat × Nat × Nat) := none

def Env.fail {α : Type} (E : Env) (msg : String) : R α :=
  throw s!"Wasm direct: function `{E.fname}`: {msg}"

def slotOf (E : Env) (id : LocalId) : R (Nat × VT) :=
  match E.slots.get? id with
  | some x => pure x
  | none => E.fail s!"unknown local {id}"

/-- Push operand `o` as a value of type `t`. -/
def opnd (E : Env) (t : VT) (o : Operand) : R (List Instr) :=
  match o with
  | .local id => do
    let (i, lt) ← slotOf E id
    if lt != t then E.fail s!"local {id} has type {lt}, expected {t}"
    pure [.get i]
  | .imm w n =>
    if t == .v128 || w.bits > t.bits then E.fail s!"immediate {n} of width {w} used as {t}"
    else pure [.const t n]

def opTy (E : Env) : Operand → R VT
  | .local id => return (← slotOf E id).2
  | .imm w _ => pure (holder w)

/-- Push the `i32` truth value of a condition (true iff `≠ 0`). -/
def condCode (E : Env) : Operand → R (List Instr)
  | .imm _ n => pure [.const .i32 (if n == 0 then 0 else 1)]
  | .local id => do
    let (i, t) ← slotOf E id
    match t with
    | .i32 => pure [.get i]
    | .i64 => pure [.get i, .num (.eqz .w64), .num (.eqz .w32)]
    | .v128 => E.fail s!"condition {id} is a vector"

def isPow2 (n : Nat) : Bool := n != 0 && n &&& (n - 1) == 0

def i32add : Instr := .num (.ibin .w32 .add)

/-- Push `base + index·scale` (an `i32`) and return the constant offset still to add: the
offset folding of `Addr`. -/
def addrBase (E : Env) (a : Addr) : R (List Instr × Nat) := do
  let b ← opnd E .i32 a.base
  match a.index with
  | none => pure (b, a.offset)
  | some (.imm _ n) => pure (b, a.offset + n * a.scale)
  | some (.local id) =>
    if a.scale == 0 then pure (b, a.offset) else
    let (i, t) ← slotOf E id
    let idx : List Instr := .get i :: (if t == .i64 then [.num .wrap] else [])
    let sc : List Instr :=
      if a.scale == 1 then []
      else if a.scale == 2 ^ a.scale.log2 && a.scale.log2 < 32 then
        [.const .i32 a.scale.log2, .num (.ibin .w32 .shl)]
      else [.const .i32 a.scale, .num (.ibin .w32 .mul)]
    pure (b ++ idx ++ sc ++ [i32add], a.offset)

/-- Push the full address `a` as an `i32`. -/
def addrFull (E : Env) (a : Addr) : R (List Instr) := do
  let (code, off) ← addrBase E a
  pure (if off == 0 then code else code ++ [.const .i32 off, i32add])

/-- A load or store at a static offset; an offset of 2^32 or more is past the end of any
memory, so the access always traps (Flow: it sits behind an always-taken check). -/
def access (i : Nat → Instr) (off : Nat) : List Instr :=
  if off ≥ 2 ^ 32 then [.unreachable] else [i off]

def loadK? : VT → W → Option LoadK
  | .i32, .w1 | .i32, .w8 => some { vt := .i32, bytes := 1 }
  | .i32, .w16 => some { vt := .i32, bytes := 2 }
  | .i32, .w32 => some { vt := .i32, bytes := 4 }
  -- a pointer slot (IR.lean): the address is the low half of the 8-byte slot
  | .i32, .w64 => some { vt := .i32, bytes := 4 }
  | .i64, .w1 | .i64, .w8 => some { vt := .i64, bytes := 1 }
  | .i64, .w16 => some { vt := .i64, bytes := 2 }
  | .i64, .w32 => some { vt := .i64, bytes := 4 }
  | .i64, .w64 => some { vt := .i64, bytes := 8 }
  | _, _ => none

def storeK? : VT → W → Option StoreK
  | .i32, .w1 | .i32, .w8 => some { vt := .i32, bytes := 1 }
  | .i32, .w16 => some { vt := .i32, bytes := 2 }
  | .i32, .w32 => some { vt := .i32, bytes := 4 }
  | .i32, .w64 => some { vt := .i32, bytes := 4 }
  | .i64, .w1 | .i64, .w8 => some { vt := .i64, bytes := 1 }
  | .i64, .w16 => some { vt := .i64, bytes := 2 }
  | .i64, .w32 => some { vt := .i64, bytes := 4 }
  | .i64, .w64 => some { vt := .i64, bytes := 8 }
  | _, _ => none

def ibinOf? : BinOp → Option IOp
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .udiv => some .divU | .urem => some .remU | .sdiv => some .divS | .srem => some .remS
  | .and => some .and | .or => some .or | .xor => some .xor
  | .shl => some .shl | .lshr => some .shrU | .ashr => some .shrS
  | .rotl => some .rotl | .rotr => some .rotr
  | _ => none

def irelOf? : BinOp → Option ROp
  | .eq => some .eq | .ne => some .ne
  | .ult => some .ltU | .ule => some .leU | .ugt => some .gtU | .uge => some .geU
  | .slt => some .ltS | .sle => some .leS | .sgt => some .gtS | .sge => some .geS
  | _ => none

/-! ### `mulhiU 64` -/

def mask32 : Nat := 2 ^ 32 - 1

def lo32 : List Instr := [.const .i64 mask32, .num (.ibin .w64 .and)]
def hi32 : List Instr := [.const .i64 32, .num (.ibin .w64 .shrU)]
def mul64 : Instr := .num (.ibin .w64 .mul)
def add64 : Instr := .num (.ibin .w64 .add)

/-- The low and high 32-bit halves of an operand, as code. -/
def halves (E : Env) (o : Operand) : R (List Instr × List Instr) := do
  match o with
  | .imm _ n => pure ([.const .i64 (n % 2 ^ 32)], [.const .i64 (n / 2 ^ 32 % 2 ^ 32)])
  | o => do
    let c ← opnd E .i64 o
    pure (c ++ lo32, c ++ hi32)

/-- The high 64 bits of the 128-bit product of `a` and `b`, from four 32×32→64-bit
multiplies (`a = a1·2^32 + a0`, `b` alike):
`a1·b1 + hi(a0·b1) + hi(a1·b0) + hi(hi(a0·b0) + lo(a0·b1) + lo(a1·b0))`. No sum wraps.
`Clever/Backend/WasmSound.lean` proves it (`mulhi64_correct`). -/
def mulhi64 (aLo aHi bLo bHi : List Instr) (p01 p10 : Nat) : List Instr :=
  aLo ++ bHi ++ [mul64, .set p01] ++
  aHi ++ bLo ++ [mul64, .set p10] ++
  aHi ++ bHi ++ [mul64, .get p01] ++ hi32 ++ [add64, .get p10] ++ hi32 ++ [add64] ++
  aLo ++ bLo ++ [mul64] ++ hi32 ++ [.get p01] ++ lo32 ++ [add64, .get p10] ++ lo32 ++
  [add64] ++ hi32 ++ [add64]

/-! ### Memory blocks -/

/-- `size` bytes as chunks `(offset, width)` of 8, then 4, 2, 1 bytes. -/
def chunks (size : Nat) : List (Nat × Nat) :=
  let n8 := size / 8
  let l8 := (List.range n8).map fun k => (8 * k, 8)
  let o := 8 * n8
  let r := size % 8
  let (l4, o, r) := if r ≥ 4 then ([(o, 4)], o + 4, r - 4) else ([], o, r)
  let (l2, o, r) := if r ≥ 2 then ([(o, 2)], o + 2, r - 2) else ([], o, r)
  let l1 := if r ≥ 1 then [(o, 1)] else []
  l8 ++ l4 ++ l2 ++ l1

def bytePattern (b n : Nat) : Nat := (List.range n).foldl (fun acc _ => acc * 256 + b) 0

/-- Fill `size` bytes at `a` with `byte`. -/
def memsetCode (E : Env) (a : Addr) (byte size : Nat) : R (List Instr) := do
  if size == 0 then return []
  let b := byte % 256
  if size ≤ E.inlineMem then
    let (base, off) ← addrBase E a
    let t := E.scratch.a0
    pure (base ++ [.set t] ++ (chunks size).flatMap fun (o, n) =>
      [.get t, .const .i64 (bytePattern b n)] ++
        access (.store { vt := .i64, bytes := n }) (off + o))
  else
    pure ((← addrFull E a) ++ [.const .i32 b, .const .i32 size, .memFill])

/-- Copy `size` bytes from `s` to `d` (memmove semantics: every chunk is loaded first). -/
def memcpyCode (E : Env) (d s : Addr) (size : Nat) : R (List Instr) := do
  if size == 0 then return []
  if size ≤ E.inlineMem then
    let (db, doff) ← addrBase E d
    let (sb, soff) ← addrBase E s
    let td := E.scratch.a0
    let ts := E.scratch.a1
    let cs := chunks size
    let loads := cs.zipIdx.flatMap fun ((o, n), k) =>
      [.get ts] ++ access (.load { vt := .i64, bytes := n }) (soff + o) ++
        [.set (E.scratch.chunk + k)]
    let stores := cs.zipIdx.flatMap fun ((o, n), k) =>
      [.get td, .get (E.scratch.chunk + k)] ++
        access (.store { vt := .i64, bytes := n }) (doff + o)
    pure (db ++ [.set td] ++ sb ++ [.set ts] ++ loads ++ stores)
  else
    pure ((← addrFull E d) ++ (← addrFull E s) ++ [.const .i32 size, .memCopy])

/-! ### Vectors -/

def vop (op : VOp) : Instr := .num (.v op)

/-- `rotl` of every lane of the vector in local `src` by `k` (`0 < k < bits`). -/
def vrotl (s : Shape) (get : List Instr) (k : Nat) : List Instr :=
  get ++ [.const .i32 k, vop (.shl s)] ++ get ++ [.const .i32 (s.bits - k), vop (.shrU s), vop .or]

/-- The byte indices of a lane shuffle. -/
def byteIdx (lb : Nat) (idx : List Nat) : List Nat :=
  idx.flatMap fun j => (List.range lb).map fun k => j * lb + k

/-- Is `p` a vector primitive this emitter maps to `simd128`? (`vecPrim`) -/
def vecPrimOk : VecPrim → Bool
  | .cons l n | .splat l n | .not l n | .lane l n _ | .withLane l n _ | .shuffle l n _
  | .shuffle2 l n _ | .blend l n => (shapeOf? l n).isSome
  | .shift _ l n _ => (shapeOf? l n).isSome
  | .bin op l n =>
    match shapeOf? l n with
    | none => false
    | some s =>
      match op with
      | .add | .sub | .and | .or | .xor | .eq | .ltS => true
      | .mul => s != .i8x16
      | .lt | .min | .max | .minS | .maxS => s != .i64x2
      | .addSat | .subSat | .addSatS | .subSatS => s == .i8x16 || s == .i16x8
      | .mulHiDblRound => s == .i16x8 || s == .i32x4
      | _ => false
  | .mulLane _ l n _ | .mulAcc _ l n _ | .mulWideS _ _ l n =>
    l.bits * n == 128 && (l == .w16 || l == .w32)
  | .mulWide _ l n => match shapeOf? l n with
    | some s => s != .i64x2
    | none => false
  | .cast l n l2 n2 => (shapeOf? l n).isSome && (shapeOf? l2 n2).isSome
  | .eor3 n | .rax1 n | .xar n _ | .bcax n => n == 2
  | .tbl16 => true
  | .lookup tn n => tn == 16 && n == 16
  | .reduce op l n => (shapeOf? l n).isSome && (op matches .any | .all | .mask)
  | .popcount l n => l == .w8 && n == 16
  | _ => false

/-- The Q31 counterpart of `i16x8.q15mulr_sat_s`. Widen first to avoid overflow in
`a * b + 2^30`. The shifted value is always above −2^31 and at most 2^31. The
exceptional 2^31 becomes `0x80000000` in the shuffle, and xor saturates it to `0x7fffffff`. -/
private def q31MulRSat (scratch : Nat) (a b : List Instr) : List Instr :=
  let half (hi : Bool) :=
    a ++ b ++ [vop (.extmulS hi .i32x4), .const .v128 (ofLanes 64 [2 ^ 30, 2 ^ 30]),
      vop (.add .i64x2), .const .i32 31, vop (.shrS .i64x2)]
  half false ++ half true ++ [vop (.shuffle (byteIdx 4 [0, 2, 4, 6])), .tee scratch, .get scratch,
    .const .v128 (ofLanes 32 (List.replicate 4 (2 ^ 31))), vop (.eq .i32x4), vop .xor]

/-- A vector primitive as `simd128` code that leaves its results on the stack, first result
deepest (`none`: not one of `vecPrimOk`). -/
def vecPrim (E : Env) (p : VecPrim) (args : List Operand) : R (List Instr) := do
  let v (o : Operand) : R (List Instr) := opnd E .v128 o
  let scal (l : W) (o : Operand) : R (List Instr) := opnd E (holder l) o
  let bad {α : Type} : R α := E.fail (unsupported s!"vector primitive `{(Prim.vec p).name}`")
  let shape (l : W) (n : Nat) : R Shape := match shapeOf? l n with
    | some s => pure s
    | none => bad
  let broadcast (l : W) (n idx : Nat) (b : Operand) : R (List Instr) := do
    let gb ← v b
    pure (gb ++ gb ++ [vop (.shuffle (byteIdx l.bytes (List.replicate n idx)))])
  let rounded (s : Shape) (a b : List Instr) : R (List Instr) :=
    match s with
    | .i16x8 => pure (a ++ b ++ [vop .q15MulRSat])
    | .i32x4 => pure (q31MulRSat E.scratch.vt a b)
    | _ => bad
  match p, args with
  | .cons l n, xs => do
    let s ← shape l n
    if xs.length != n then bad
    let imms := xs.filterMap fun | .imm _ k => some k | _ => none
    if imms.length == n then
      return [.const .v128 (ofLanes s.bits imms)]
    let x0 ← scal l (xs.headD (.imm l 0))
    let rest ← (xs.drop 1).zipIdx.mapM fun (x, i) => do
      pure ((← scal l x) ++ [vop (.replace s (i + 1))])
    pure (x0 ++ [vop (.splat s)] ++ rest.flatten)
  | .splat l n, [x] => do pure ((← scal l x) ++ [vop (.splat (← shape l n))])
  | .bin .mulHiDblRound l n, [a, b] => rounded (← shape l n) (← v a) (← v b)
  | .bin op l n, [a, b] => do
    let s ← shape l n
    let o ← match op with
      | .add => pure (VOp.add s) | .sub => pure (.sub s) | .mul => pure (.mul s)
      | .and => pure .and | .or => pure .or | .xor => pure .xor
      | .eq => pure (.eq s) | .lt => pure (.ltU s) | .ltS => pure (.ltS s)
      | .min => pure (.minU s) | .max => pure (.maxU s)
      | .minS => pure (.minS s) | .maxS => pure (.maxS s)
      | .addSat => pure (.addSatU s) | .subSat => pure (.subSatU s)
      | .addSatS => pure (.addSatS s) | .subSatS => pure (.subSatS s)
      | _ => bad
    pure ((← v a) ++ (← v b) ++ [vop o])
  | .mulLane roundHigh l n idx, [a, b] => do
    let s ← shape l n
    let ga ← v a
    let gb ← broadcast l n idx b
    if roundHigh then rounded s ga gb else pure (ga ++ gb ++ [vop (.mul s)])
  | .mulAcc sub l n idx, [acc, a, b] => do
    let s ← shape l n
    let gb ← match idx with
      | none => v b
      | some i => broadcast l n i b
    pure ((← v acc) ++ (← v a) ++ gb ++ [vop (.mul s), vop (if sub then .sub s else .add s)])
  | .not _ _, [a] => do pure ((← v a) ++ [vop .not])
  | .shift op l n k, [a] => do
    let s ← shape l n
    let k := k % s.bits
    let ga ← v a
    if k == 0 then return ga
    match op with
    | .shl => pure (ga ++ [.const .i32 k, vop (.shl s)])
    | .shr => pure (ga ++ [.const .i32 k, vop (.shrU s)])
    | .sar => pure (ga ++ [.const .i32 k, vop (.shrS s)])
    | .rotl => pure (vrotl s ga k)
    | .rotr => pure (vrotl s ga (s.bits - k))
  | .mulWide hi l n, [a, b] => do
    let s ← shape l n
    pure ((← v a) ++ (← v b) ++ [vop (.extmulU hi s)])
  | .mulWideS false hi l n, [a, b] => do
    pure ((← v a) ++ (← v b) ++ [vop (.extmulS hi (← shape l n))])
  | .mulWideS true hi l n, [acc, a, b] => do
    pure ((← v acc) ++ (← v a) ++ (← v b) ++
      [vop (.extmulS hi (← shape l n)), vop (.add (← shape (VecPrim.dbl l) (n / 2)))])
  | .lane l n i, [a] => do pure ((← v a) ++ [vop (.extract (← shape l n) i)])
  | .withLane l n i, [a, x] => do pure ((← v a) ++ (← scal l x) ++ [vop (.replace (← shape l n) i)])
  | .shuffle l n idx, [a] => do
    let _ ← shape l n
    let ga ← v a
    pure (ga ++ ga ++ [vop (.shuffle (byteIdx l.bytes idx))])
  | .shuffle2 l n idx, [a, b] => do
    let _ ← shape l n
    pure ((← v a) ++ (← v b) ++ [vop (.shuffle (byteIdx l.bytes idx))])
  | .cast .., [a] => v a
  | .eor3 2, [a, b, c] => do pure ((← v a) ++ (← v b) ++ [vop .xor] ++ (← v c) ++ [vop .xor])
  | .rax1 2, [a, b] => do pure ((← v a) ++ vrotl .i64x2 (← v b) 1 ++ [vop .xor])
  | .xar 2 k, [a, b] => do
    let k := k % 64
    let x := (← v a) ++ (← v b) ++ [vop .xor]
    if k == 0 then return x
    let t := E.scratch.vt
    pure (x ++ [.set t] ++ vrotl .i64x2 [.get t] (64 - k))
  | .bcax 2, [a, b, c] => do pure ((← v a) ++ (← v b) ++ (← v c) ++ [vop .andnot, vop .xor])
  | .lookup 16 16, [t, i] | .tbl16, [t, i] => do pure ((← v t) ++ (← v i) ++ [vop .swizzle])
  | .reduce op l n, [a] => do
    let s ← shape l n
    match op with
    | .any => pure ((← v a) ++ [vop .anyTrue])
    | .all => pure ((← v a) ++ [vop (.allTrue s)])
    -- `iNxM.bitmask` gives an i32; `laneMask` is a `U64` (an i64 slot)
    | .mask => pure ((← v a) ++ [vop (.bitmask s), .num .extendU])
    | _ => bad
  | .blend _ _, [m, a, b] => do pure ((← v a) ++ (← v b) ++ (← v m) ++ [vop .bitselect])
  | .popcount .w8 16, [a] => do pure ((← v a) ++ [vop .popcnt8])
  | _, _ => bad

/-- The wasm type of the value `vecPrim` leaves for `p`: a lane in its scalar local, the `i32`
truth value of `anyNonZero` / `allNonZero`, the `U64` of `laneMask`, else a vector. -/
def vecPrimTy : VecPrim → VT
  | .lane l _ _ => holder l
  | .reduce .mask _ _ => .i64
  | .reduce .. => .i32
  | _ => .v128

/-! ### Instructions -/

def labelDepth (E : Env) (labels : List (Option String)) (l : String) : R Nat :=
  match labels.findIdx? (· == some l) with
  | some d => pure d
  | none => E.fail s!"branch to unknown label `{l}`"

def restoreSp (E : Env) : List Instr :=
  match E.frame with
  | some fr => [.get fr.saved, .gset 0]
  | none => []

def setDst (E : Env) (d : LocalId) (t : VT) : R (List Instr) := do
  let (i, dt) ← slotOf E d
  if dt != t then E.fail s!"destination {d} has type {dt}, expected {t}"
  pure [.set i]

/-- A comparison result (an `i32` 0 or 1) into `d`, which may be an `i64`. -/
def setBool (E : Env) (d : LocalId) : R (List Instr) := do
  let (i, dt) ← slotOf E d
  match dt with
  | .i32 => pure [.set i]
  | .i64 => pure [.num .extendU, .set i]
  | .v128 => E.fail s!"comparison into vector {d}"

def selBin (E : Env) (d : LocalId) (op : BinOp) (w : W) (a b : Operand) : R (List Instr) := do
  let t := holder w
  if w != .w32 && w != .w64 then E.fail s!"{op.mnemonic} at width {w} (not legalized for wasm?)"
  if op == .mulhiU then
    match w with
    | .w32 =>
      pure ((← opnd E .i32 a) ++ [.num .extendU] ++ (← opnd E .i32 b) ++
        [.num .extendU, mul64, .const .i64 32, .num (.ibin .w64 .shrU), .num .wrap] ++
        (← setDst E d .i32))
    | _ =>
      let (al, ah) ← halves E a
      let (bl, bh) ← halves E b
      pure (mulhi64 al ah bl bh E.scratch.p01 E.scratch.p10 ++ (← setDst E d .i64))
  else if let some r := irelOf? op then
    pure ((← opnd E t a) ++ (← opnd E t b) ++ [.num (.irel (iw t) r)] ++ (← setBool E d))
  else if let some o := ibinOf? op then
    pure ((← opnd E t a) ++ (← opnd E t b) ++ [.num (.ibin (iw t) o)] ++ (← setDst E d t))
  else E.fail s!"no wasm instruction for {op.mnemonic}"

/-- Results of a call (first result deepest) into `dsts`. -/
def setDsts (E : Env) (dsts : List LocalId) (ts : List VT) : R (List Instr) := do
  if dsts.length != ts.length then E.fail "wrong number of results"
  let sets ← (dsts.zip ts).mapM fun (d, t) => setDst E d t
  pure sets.reverse.flatten

/-- The type of a stored value: its local's, or the store width's holder. -/
def storeTy (E : Env) (w : W) (v : Operand) : R VT :=
  match v with
  | .local _ => opTy E v
  | .imm _ _ => pure (holder w)

/-- Push the value a store of width `w` writes (`w1`: its low bit). -/
def storeVal (E : Env) (w : W) (vt : VT) (v : Operand) : R (List Instr) :=
  match v with
  | .imm _ n => pure [Instr.const vt (if w == .w1 then n % 2 else n)]
  | .local _ => do
    let x ← opnd E vt v
    pure (if w == .w1 then x ++ [.const vt 1, .num (.ibin (iw vt) .and)] else x)

mutual
def selInst (E : Env) (labels : List (Option String)) : Inst → R (List Instr)
  | .bin d op w a b => selBin E d op w a b
  | .not d w a => do
    -- `~a` as `(2^k - 1) - a`: the same machine code as `a xor -1`
    let t := holder w
    pure (.const t (2 ^ t.bits - 1) :: (← opnd E t a) ++ [.num (.ibin (iw t) .sub)] ++
      (← setDst E d t))
  | .zext d f t a => do
    if f.bits > t.bits then E.fail s!"zext from {f} to narrower {t}"
    let st := holder f
    let tt := holder t
    let x ← opnd E st a
    pure (x ++ (if st == .i32 && tt == .i64 then [.num .extendU] else []) ++ (← setDst E d tt))
  | .trunc d f t a => do
    if t.bits > f.bits then E.fail s!"trunc from {f} to wider {t}"
    let st := holder f
    let tt := holder t
    let x ← opnd E st a
    let w : List Instr := if st == .i64 && tt == .i32 then [.num .wrap] else []
    let m : List Instr := if t.bits < f.bits && t.bits < tt.bits then
      [.const tt (2 ^ t.bits - 1), .num (.ibin (iw tt) .and)] else []
    pure (x ++ w ++ m ++ (← setDst E d tt))
  | .sext d f t a => do
    if f == .w32 && t == .w64 then
      pure ((← opnd E .i32 a) ++ [.num .extendS] ++ (← setDst E d .i64))
    else if (f == .w8 || f == .w16) && (t == .w32 || t == .w64) then
      let tt := holder t
      let x ← opnd E .i32 a
      let x := if tt == .i64 then x ++ [.num .extendU] else x
      pure (x ++ [.num (.extS (iw tt) f.bits)] ++ (← setDst E d tt))
    else E.fail s!"sext from {f} to {t} (not legalized?)"
  | .select d ty c a b => do
    let some t := vtOf? ty | E.fail s!"select at type {ty}"
    pure ((← opnd E t a) ++ (← opnd E t b) ++ (← condCode E c) ++ [.select t] ++
      (← setDst E d t))
  | .mov d a => do
    let (i, t) ← slotOf E d
    pure ((← opnd E t a) ++ [.set i])
  | .alloca d size _ => do
    let some fr := E.frame | E.fail "alloca without a frame"
    let some off := fr.offs.get? d | E.fail s!"alloca {d} not in the frame"
    let addr : List Instr := .get fr.fp :: (if off == 0 then [] else [.const .i32 off, i32add])
    pure (addr ++ (← setDst E d .i32) ++ (← memsetCode E { base := .local d } 0 size))
  | .dataAddr d seg => do
    let some a := E.datas.get? seg | E.fail s!"unknown data segment `{seg}`"
    pure (.const .i32 a :: (← setDst E d .i32))
  | .addr d a => do pure ((← addrFull E a) ++ (← setDst E d .i32))
  | .load d w a => do
    let (i, dt) ← slotOf E d
    let some k := loadK? dt w | E.fail s!"load of width {w} into a local of type {dt}"
    let (base, off) ← addrBase E a
    pure (base ++ access (.load k) off ++ [.set i])
  | .store w a v => do
    let vt ← storeTy E w v
    let some k := storeK? vt w | E.fail s!"store of width {w} from a value of type {vt}"
    let (base, off) ← addrBase E a
    let val ← storeVal E w vt v
    pure (base ++ val ++ access (.store k) off)
  | .memcpy d s n => memcpyCode E d s n
  | .memset d b n => memsetCode E d b n
  | .vload d lane n a => do
    if lane.bytes * n != 16 then E.fail (unsupported s!"a vector of {n} x {lane}")
    let (base, off) ← addrBase E a
    pure (base ++ access (.load { vt := .v128, bytes := 16 }) off ++ (← setDst E d .v128))
  | .vstore lane n a v => do
    if lane.bytes * n != 16 then E.fail (unsupported s!"a vector of {n} x {lane}")
    let (base, off) ← addrBase E a
    pure (base ++ (← opnd E .v128 v) ++ access (.store { vt := .v128, bytes := 16 }) off)
  | .prim ds p args => do
    match p, ds, args with
    | .ct .ctBool, [d], [a] => do
      -- the value barrier: a widened boolean (0 or 1), zero-extended to the destination
      let (i, t) ← slotOf E d
      let st ← opTy E a
      let x ← opnd E st a
      let conv : List Instr ← match st, t with
        | .i32, .i64 => pure [.num .extendU]
        | .i64, .i32 => pure [.num .wrap]
        | _, _ => if st == t then pure [] else E.fail s!"`{p.name}` from {st} to {t}"
      pure (x ++ conv ++ [.set i])
    | .vec vp, _, _ => do
      pure ((← vecPrim E vp args) ++ (← setDsts E ds [vecPrimTy vp]))
    | _, _, _ => E.fail (unsupported s!"primitive `{p.name}`")
  -- an assumption is a licence, not code
  | .assume .. => pure []
  | .par callee ctx count => do
    let some c := E.funcs.get? callee | E.fail s!"par over unknown function `{callee}`"
    unless c.params == [.i32, .i64, .i64] && c.results.isEmpty do
      E.fail s!"par thunk `{callee}` must take (i32, i64, i64)"
    pure ((← opnd E .i32 ctx) ++ [.const .i64 0] ++ (← opnd E .i64 count) ++ [.call c.idx])
  | .copyBytes d s n => do
    pure ((← addrFull E d) ++ (← addrFull E s) ++ (← opnd E .i64 n) ++ [.num .wrap, .memCopy])
  | .fillBytes d b n => do
    pure ((← addrFull E d) ++ (← opnd E .i32 b) ++ (← opnd E .i64 n) ++ [.num .wrap, .memFill])
  | .call kind dsts callee args => do
    let c? := match kind with
      | .direct => E.funcs.get? callee
      | .extern => E.imports.get? callee
    let some c := c? | E.fail s!"call to unknown function `{callee}`"
    if args.length != c.params.length then
      E.fail s!"call to `{callee}` with {args.length} arguments, expected {c.params.length}"
    let pushes ← (args.zip c.params).mapM fun (a, t) => opnd E t a
    pure (pushes.flatten ++ [.call c.idx] ++ (← setDsts E dsts c.results))
  | .halloc d size align => do
    let some (ha, _, _) := E.heap | E.fail "internal: heap helpers not emitted"
    pure ((← opnd E .i64 size) ++ [.const .i32 align, .call ha] ++ (← setDst E d .i32))
  | .hfree p => do
    let some (_, hf, _) := E.heap | E.fail "internal: heap helpers not emitted"
    pure ((← opnd E .i32 p) ++ [.call hf])
  | .hrealloc d p size => do
    let some (_, _, hr) := E.heap | E.fail "internal: heap helpers not emitted"
    let pc ← match p with
      | some p => opnd E .i32 p
      | none => pure [Instr.const .i32 0]
    pure (pc ++ (← opnd E .i64 size) ++ [.call hr] ++ (← setDst E d .i32))
  | .arenaEnter .. | .arenaExit .. =>
    E.fail "arenas (SPEC-v3 §2.6) are not supported by the direct wasm emitter (use the C route)"
  | .trap .. => pure [.unreachable]
  | .block l body => do pure [.block (← selList E (some l :: labels) body)]
  | .loop l body => do pure [.loop (← selList E (some l :: labels) body)]
  | .ite c t e => do
    pure ((← condCode E c) ++ [.ite (← selList E (none :: labels) t) (← selList E (none :: labels) e)])
  | .switch .. => E.fail "internal: switch reached instruction selection (emitRaw unswitches first)"
  | .br l => do pure [.br (← labelDepth E labels l)]
  | .brIf c l => do pure ((← condCode E c) ++ [.brIf (← labelDepth E labels l)])
  | .ret vals => do
    if vals.length != E.results.length then
      E.fail s!"ret with {vals.length} values, function has {E.results.length} results"
    let pushes ← (vals.zip E.results).mapM fun (v, t) => opnd E t v
    pure (pushes.flatten ++ restoreSp E ++ [.ret])

def selList (E : Env) (labels : List (Option String)) : List Inst → R (List Instr)
  | [] => pure []
  | i :: is => do pure ((← selInst E labels i) ++ (← selList E labels is))
end

mutual
/-- Every `alloca` of a body: `(dst, size, align)`. -/
def allocasI : Inst → List (LocalId × Nat × Nat)
  | .alloca d s a => [(d, s, a)]
  | .block _ b | .loop _ b => allocasL b
  | .ite _ t e => allocasL t ++ allocasL e
  | _ => []

def allocasL : List Inst → List (LocalId × Nat × Nat)
  | [] => []
  | i :: is => allocasI i ++ allocasL is
end

/-! ## Functions -/

structure ModCtx where
  opts : Options
  layout : Layout
  funcs : Std.TreeMap String Callee
  imports : Std.TreeMap String Callee
  datas : Std.TreeMap String Nat
  heap : Option (Nat × Nat × Nat) := none

/-- Prologue of a function with a frame: trap if the frame would cross `__data_end`, then
allocate it. -/
def prologue (dataEnd : Nat) (fr : Frame) : List Instr :=
  let need := fr.size + (fr.align - 16)
  [.gget 0, .tee fr.saved, .const .i32 (dataEnd + need), .num (.irel .w32 .ltU),
   .ite [.unreachable] [], .get fr.saved, .const .i32 fr.size, .num (.ibin .w32 .sub)] ++
  (if fr.align > 16 then [.const .i32 (2 ^ 32 - fr.align), .num (.ibin .w32 .and)] else []) ++
  [.tee fr.fp, .gset 0]

/-- Strictly increasing. -/
def ascending : List Nat → Bool
  | a :: b :: rest => a < b && ascending (b :: rest)
  | _ => true

/-- No number twice (`nodup_of_nodupB`): sorted, then strictly increasing. `O(n log n)`; a
function of the crypto library has tens of thousands of locals, too many for the quadratic
`decide l.Nodup`. -/
def nodupB (l : List Nat) : Bool := ascending (l.mergeSort (· ≤ ·))

/-- What instruction selection assumes of the local map (`Clever/Backend/WasmSound.lean`):
distinct Flow locals have distinct wasm locals, all below the scratch locals, and parameter
`k` is wasm local `k`. It holds by construction; `envOf` checks it anyway, so the proof does
not depend on how the map is built. -/
def slotsOk (slots : Std.TreeMap Nat (Nat × VT)) (params : List Nat) (scratchBase : Nat) : Bool :=
  let idxs := slots.toList.map (·.2.1)
  idxs.all (· < scratchBase) && nodupB idxs &&
    params.zipIdx.all fun (p, k) => (slots.get? p).map (·.1) == some k

/-- The environment of a function: its local map, frame and scratch locals; the wasm
parameter types; the declared locals. -/
def envOf (mc : ModCtx) (f : Func) : R (Env × List VT × List VT) := do
  let err {α : Type} (msg : String) : R α := throw s!"Wasm direct: function `{f.name}`: {msg}"
  let tyOf (l : Local) : R VT :=
    match vtOf? l.ty with
    | some t => pure t
    | none => err (unsupported s!"local {l.name}#{l.id} of type {l.ty}")
  let mut slots : Std.TreeMap Nat (Nat × VT) := {}
  let mut idx := 0
  let mut params : Array VT := #[]
  for p in f.params do
    let some l := f.findLocal? p | err s!"parameter {p} is not declared"
    if slots.contains p then err s!"parameter {p} listed twice"
    let t ← tyOf l
    slots := slots.insert p (idx, t)
    params := params.push t
    idx := idx + 1
  let mut declared : Array VT := #[]
  for l in f.locals do
    unless slots.contains l.id do
      let t ← tyOf l
      slots := slots.insert l.id (idx, t)
      declared := declared.push t
      idx := idx + 1
  let results ← f.results.mapM fun r => match vtOf? r with
    | some t => pure t
    | none => err (unsupported s!"result type {r}")
  -- the static frame
  let allocas := allocasL f.body
  let mut frame : Option Frame := none
  if !allocas.isEmpty then
    let (offs, end_, al) := allocas.foldl (fun (offs, cur, al) (d, sz, a) =>
      let a := max a 1
      let o := alignUp cur a
      (if offs.contains d then offs else offs.insert d o, o + sz, max al a))
      (({} : Std.TreeMap Nat Nat), 0, 16)
    let al := if isPow2 al then al else 2 ^ (al.log2 + 1)
    frame := some { saved := idx, fp := idx + 1, offs, size := alignUp end_ 16, align := al }
    declared := (declared.push .i32).push .i32
    idx := idx + 2
  let nChunks := (chunks mc.opts.inlineMem).length
  let scratch : Scratch :=
    { p01 := idx, p10 := idx + 1, vt := idx + 2, chunk := idx + 3,
      a0 := idx + 3 + nChunks, a1 := idx + 4 + nChunks }
  -- the vector scratch local only in a function with vectors (a scalar module must not
  -- need `simd128`); otherwise its slot is an unused `i64`
  let vecScratch : VT := if f.locals.any (·.ty matches .vec ..) then .v128 else .i64
  declared := declared ++ #[.i64, .i64, vecScratch] ++ (List.replicate nChunks VT.i64).toArray ++
    #[.i32, .i32]
  unless slotsOk slots f.params idx do err "internal: inconsistent local map"
  let E : Env := { fname := f.name, slots, results, frame, funcs := mc.funcs,
                   imports := mc.imports, datas := mc.datas, dataEnd := mc.layout.dataEnd,
                   scratch, inlineMem := mc.opts.inlineMem, heap := mc.heap }
  pure (E, params.toList, declared.toList)

/-- The facts about an environment the proof of instruction selection reads
(`Clever/Backend/WasmProofs/Isel.lean`): every wasm local of a Flow local is below the scratch
locals and they are distinct, the two `mulhi64` scratch locals are adjacent, parameter `k` is
wasm local `k` of the `k`-th parameter type, and there is one result type per Flow result.
`envOf` makes them true by construction; `selNaive` checks them, so the proof need not follow
the construction. -/
def envChecks (E : Env) (f : Func) (params : List VT) : Bool :=
  slotsOk E.slots [] E.scratch.p01 && E.scratch.p10 == E.scratch.p01 + 1 &&
  f.params.length == params.length &&
  (f.params.zip params).zipIdx.all (fun ((p, t), k) => E.slots.get? p == some (k, t)) &&
  E.results.length == f.results.length

/-- Instruction selection alone: every Flow local its own wasm local (step 1). -/
def selNaive (mc : ModCtx) (f : Func) : R Fn := do
  let (E, params, declared) ← envOf mc f
  unless envChecks E f params do
    throw s!"Wasm direct: function `{f.name}`: internal: inconsistent local map"
  let body ← selList E [] f.body
  let pro := match E.frame with
    | some fr => prologue mc.layout.dataEnd fr
    | none => []
  let epi : List Instr := if E.results.isEmpty then restoreSp E else [.unreachable]
  pure { params, results := E.results, locals := declared, body := pro ++ body ++ epi }

/-! ## The heap (SPEC-v3 §2.4)

The wasm32 allocator of `runtime/clever_heap.h`, as four helper functions: size-class free
lists (powers of two from 32 bytes, their heads at `Layout.freeBase`) over a region that
starts at the end of linear memory at the first allocation and grows with `memory.grow`, a
16-byte header before every block (size class, offset from the class block, requested
size), and the abstract accounting `heapUsed` (global 3) against the module's heap limit:
an allocation that would exceed it is `unreachable`, exactly where the interpreter traps
`out of memory`. Globals 4 and 5 are the region's top and end. Not proved (the heap is
outside the fragment of `emitWasm_sound`); tested by `tools/difftest.py`. -/

def i32c (n : Nat) : Instr := .const .i32 n
def i64c (n : Nat) : Instr := .const .i64 n
def b32 (o : IOp) : Instr := .num (.ibin .w32 o)
def b64 (o : IOp) : Instr := .num (.ibin .w64 o)
def r32 (o : ROp) : Instr := .num (.irel .w32 o)
def r64 (o : ROp) : Instr := .num (.irel .w64 o)
def ld32 (off : Nat := 0) : Instr := .load { vt := .i32, bytes := 4 } off
def ld64 (off : Nat := 0) : Instr := .load { vt := .i64, bytes := 8 } off
def st32 (off : Nat := 0) : Instr := .store { vt := .i32, bytes := 4 } off
def st64 (off : Nat := 0) : Instr := .store { vt := .i64, bytes := 8 } off
def trapIf (cond : List Instr) : List Instr := cond ++ [.ite [.unreachable] []]

/-- `cost(s) = alignUp(s, 16) + 16` of the `i64` on the stack. -/
def costOf : List Instr := [i64c 15, b64 .add, i64c (2 ^ 64 - 16), b64 .and, i64c 16, b64 .add]

/-- `wblock(size: i64, align: i32, zero: i32) -> i32` (locals: 3 a, 4 extra, 5 total, 6 k,
7 blk, 8 need, 9 pages, 10 aligned). -/
def wblockBody (fl : Nat) : List Instr :=
  -- a: the alignment, a power of two of at least 16
  [.get 1, i32c 16, r32 .leU,
   .ite [i32c 16, .set 3]
     (trapIf [.get 1, i32c (2 ^ 30), r32 .gtU] ++
      [i32c 16, .set 3,
       .block [.loop [.get 3, .get 1, r32 .geU, .brIf 1, .get 3, i32c 1, b32 .shl, .set 3, .br 0]]])] ++
  [.get 3, i32c 16, r32 .gtU,
   .ite [.get 3, i32c 1, b32 .sub, .num .extendU, .set 4] [i64c 0, .set 4]] ++
  trapIf [.get 0, i64c (2 ^ 64 - 1 - 16), .get 4, b64 .sub, r64 .gtU] ++
  [.get 0, i64c 16, b64 .add, .get 4, b64 .add, .set 5,
   -- k: the smallest class of at least `total` bytes
   i32c 5, .set 6,
   .block [.loop [.get 6, i32c 32, r32 .geU, .brIf 1,
     i64c 1, .get 6, .num .extendU, b64 .shl, .get 5, r64 .geU, .brIf 1,
     .get 6, i32c 1, b32 .add, .set 6, .br 0]]] ++
  trapIf [.get 6, i32c 32, r32 .geU] ++
  [.get 6, i32c 2, b32 .shl, ld32 fl, .tee 7,
   .ite
     -- a free block of class k
     [.get 6, i32c 2, b32 .shl, .get 7, ld32 16, st32 fl,
      .get 2, .ite [.get 7, i32c 0, i32c 1, .get 6, b32 .shl, .memFill] []]
     -- a fresh one from the region's top
     ([.gget 4, .num (.eqz .w32), .ite [.memSize, i32c 16, b32 .shl, .gset 4, .gget 4, .gset 5] [],
       i32c 1, .get 6, b32 .shl, .set 8,
       .gget 5, .gget 4, b32 .sub, .get 8, r32 .ltU,
       .ite (
         -- the host has grown the memory since: those pages are its own, so the region starts
         -- again behind them (what is left of the old one is given up)
         [.gget 5, .memSize, i32c 16, b32 .shl, r32 .ne,
          .ite [.memSize, i32c 16, b32 .shl, .gset 4, .gget 4, .gset 5] [],
          .get 8, .gget 5, .gget 4, b32 .sub, b32 .sub, i32c 65535, b32 .add, i32c 16,
          b32 .shrU, .set 9] ++
         trapIf [.get 9, .memGrow, .tee 7, i32c (2 ^ 32 - 1), r32 .eq] ++
         -- `memory.grow` answers with the old size: the new pages start there
         [.get 7, .get 9, b32 .add, i32c 16, b32 .shl, .gset 5]) [],
       .gget 4, .set 7, .gget 4, .get 8, b32 .add, .gset 4])] ++
  [.get 7, i32c 16, b32 .add, .set 10,
   .get 3, i32c 16, r32 .gtU,
   .ite [.get 10, .get 3, i32c 1, b32 .sub, b32 .add, i32c 0, .get 3, b32 .sub, b32 .and, .set 10] [],
   .get 10, i32c 16, b32 .sub, .get 6, st32,
   .get 10, i32c 12, b32 .sub, .get 10, .get 7, b32 .sub, st32,
   .get 10, i32c 8, b32 .sub, .get 0, st64,
   .get 10]

/-- The limit check of an allocation of `size` (local `sz`) into local `c`: the trap
`out of memory` when `heapUsed + cost(size)` would exceed the limit. -/
def limitCheck (limit sz c : Nat) : List Instr :=
  trapIf [.get sz, i64c (2 ^ 64 - 1 - 31), r64 .gtU] ++
  [.get sz] ++ costOf ++ [.tee c] ++ trapIf [i64c limit, r64 .gtU] ++
  trapIf [.get c, i64c limit, .gget 3, b64 .sub, r64 .gtU]

/-- `halloc(size: i64, align: i32) -> i32` (local 2: cost). -/
def hallocBody (limit wblock : Nat) : List Instr :=
  limitCheck limit 0 2 ++
  [.gget 3, .get 2, b64 .add, .gset 3, .get 0, .get 1, i32c 1, .call wblock]

/-- `hfree(p: i32)` (locals 1 k, 2 blk). -/
def hfreeBody (fl : Nat) : List Instr :=
  [.get 0, .num (.eqz .w32), .ite [.ret] [],
   .get 0, i32c 16, b32 .sub, ld32, .set 1,
   .get 0, .get 0, i32c 12, b32 .sub, ld32, b32 .sub, .set 2,
   .gget 3, .get 0, i32c 8, b32 .sub, ld64] ++ costOf ++ [b64 .sub, .gset 3,
   .get 2, .get 1, i32c 2, b32 .shl, ld32 fl, st32 16,
   .get 1, i32c 2, b32 .shl, .get 2, st32 fl]

/-- `hrealloc(p: i32, size: i64) -> i32` (locals 2 cost, 3 k, 4 off, 5 old, 6 blk, 7 new,
8 alignment). -/
def hreallocBody (limit fl wblock : Nat) : List Instr :=
  limitCheck limit 1 2 ++
  [.get 0, .num (.eqz .w32),
   .ite [.gget 3, .get 2, b64 .add, .gset 3, .get 1, i32c 16, i32c 0, .call wblock, .ret] [],
   .get 0, i32c 16, b32 .sub, ld32, .set 3,
   .get 0, i32c 12, b32 .sub, ld32, .set 4,
   .get 0, i32c 8, b32 .sub, ld64, .set 5,
   .get 0, .get 4, b32 .sub, .set 6,
   .gget 3, .get 2, b64 .add, .get 5] ++ costOf ++ [b64 .sub, .gset 3,
   -- it still fits its class: keep it where it is
   .get 1, i64c 1, .get 3, .num .extendU, b64 .shl, .get 4, .num .extendU, b64 .sub, r64 .leU,
   .ite [.get 0, i32c 8, b32 .sub, .get 1, st64, .get 0, .ret] [],
   .get 4, i32c 16, r32 .gtU, .ite [.get 4, .set 8] [i32c 16, .set 8],
   .get 1, .get 8, i32c 0, .call wblock, .set 7,
   .get 5, .num (.eqz .w64), .num (.eqz .w32), .get 1, .num (.eqz .w64), .num (.eqz .w32), b32 .and,
   .ite [.get 7, .get 0, .get 5, .get 1, .get 5, .get 1, r64 .ltU, .select .i64, .num .wrap,
         .memCopy] [],
   .get 6, .get 3, i32c 2, b32 .shl, ld32 fl, st32 16,
   .get 3, i32c 2, b32 .shl, .get 6, st32 fl,
   .get 7]

/-- The four helpers, in this order (`base` is the index of the first). -/
def heapHelpers (lay : Layout) (limit base : Nat) : List (String × Fn) :=
  let fl := lay.freeBase
  [("__clever_wblock", ⟨[.i64, .i32, .i32], [.i32],
      [.i32, .i64, .i64, .i32, .i32, .i32, .i32, .i32], wblockBody fl⟩),
   ("__clever_halloc", ⟨[.i64, .i32], [.i32], [.i64], hallocBody limit base⟩),
   ("__clever_hfree", ⟨[.i32], [], [.i32, .i32], hfreeBody fl⟩),
   ("__clever_hrealloc", ⟨[.i32, .i64], [.i32], [.i64, .i32, .i32, .i64, .i32, .i32, .i32],
      hreallocBody limit fl base⟩)]

mutual
def usesHeapI : Inst → Bool
  | .halloc .. | .hfree .. | .hrealloc .. => true
  | .block _ b | .loop _ b => usesHeapL b
  | .ite _ t e => usesHeapL t || usesHeapL e
  | _ => false

def usesHeapL : List Inst → Bool
  | [] => false
  | i :: is => usesHeapI i || usesHeapL is
end

end Clever.Backend.WasmDirect
