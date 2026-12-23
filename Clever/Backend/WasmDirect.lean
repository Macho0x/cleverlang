import Std.Data.TreeMap
import Clever.Flow.IR
import Clever.Backend.WasmPasses
import Clever.Backend.WasmIsel
import Clever.Backend.WasmCheck
import Clever.Flow.Unswitch
import Clever.Flow.SplitVec

/-!
# Clever.Backend.WasmDirect — Flow (legalized for `.wasm`) → Wasm 2.0, without clang

`clever wasm F --direct -o out.wasm`. Owner: wasm backend component. The default
`clever wasm` route (wasm32 C through clang/LLVM) is unchanged; this emitter needs no
external tool and is written to be proved (`Clever/Backend/WasmSound.lean`).

## Pipeline

1. **Instruction selection** (`selFunc`): every Flow instruction becomes a short list of
   `Wasm.Instr` (`Clever/Backend/WasmSem.lean`): its operands pushed, one operation, the
   destination set. Every Flow local gets its own wasm local. Specifics:
   * native `i64` arithmetic; `mulhiU 64` (kept by the legalizer) inline as four 32×32→64
     multiplies (`mulhi64`, never `__multi3`); `mulhiU 32` through one `i64.mul`;
   * **offset folding**: an `Addr` `base + index·scale + offset` pushes `base + index·scale`
     and puts `offset` (plus a constant index times the scale) into the `memarg` of the
     load or store (`i64.load offset=N`);
   * Flow `Vec`s of 128 bits are `v128` values and every vector primitive with a `simd128`
     counterpart is that instruction (`vecPrim`); a module with another vector shape or
     primitive is scalarized before legalization instead (`vecOk`, the Driver decides);
   * `memcpy` / `memset` / alloca zero-fills of at most 64 bytes are unrolled, larger ones
     and `copyBytes` / `fillBytes` are `memory.copy` / `memory.fill` (bulk memory);
   * `sext 32→64` is `i64.extend_i32_s`; the sign-extension operators are available.
2. **Stackification** (`stackify`): a single-use local whose value is computed by a pure
   expression `E` and consumed later in the same instruction list moves `E` to its use:
   `E; local.set t; Q; local.get t` becomes `Q; E` when `Q` is straight-line code that
   does not touch `t`, write what `E` reads, or (if `E` loads) write memory. Repeated, this
   builds expression trees on the operand stack. Then `local.set x; local.get x` becomes
   `local.tee x`.
3. **Local coalescing** (`coalesce`): a local all of whose uses are at the top level of one
   instruction list, written before it is read there, is live only on an interval of that
   list. Locals of the same type with disjoint intervals share a slot (greedy interval
   colouring), lists at the same nesting depth share a pool, unused locals disappear.
4. **Peephole rewrites** (`peephole`): `iN.const 0; iN.eq` → `iN.eqz`, and a `br 0` that
   ends a `block` body or an `if` arm goes (`Clever/Backend/WasmPasses/Peephole.lean`).
5. **Validation** (`Clever/Backend/WasmCheck.lean`): the WebAssembly validation algorithm on
   every function and heap helper; an ill-typed one is an internal error, not a module.
6. **Encoding** (`encodeModule`): the binary format of WebAssembly 2.0 with multi-value
   results, bulk memory, sign extension and `simd128` (only modules with vectors use it).

## Wasm ABI (as the LLVM route, `tools/wasm_run.mjs`)

`bv 32` ↦ `i32`, `bv 64` ↦ `i64`, `ptr` ↦ `i32`, a 128-bit `Vec` ↦ `v128`; a `U128` is an
`(lo, hi)` `i64` pair (multi-value results); aggregates are `i32` pointers into the exported
`memory`, an aggregate result is a hidden first parameter. Exports: the exported functions,
`memory`, `__heap_base` (the first address free for the host) and `__data_end`.

Memory: `[0, 1024)` unused, the data segments, a shadow stack of the module's stack limit
growing down to `__data_end`, then the host area from `__heap_base`. Global 0 (not exported)
is the stack pointer: a function with `alloca`s has one static frame, allocated in its
prologue (which traps with `unreachable` if the frame would cross `__data_end`) and freed
before every `return`. Traps are `unreachable`.

The heap (`halloc`, `hfree`, `hrealloc`) is the wasm32 allocator of `runtime/clever_heap.h`,
emitted as helper functions (`heapHelpers`) when the module allocates.

Not supported (the compiler says so, and `clever wasm` compiles them): the float
primitives, and vector primitives without a `simd128` counterpart in a module that also has
128-bit vectors (such a module is scalarized as a whole instead).
-/

namespace Clever.Backend.WasmDirect

open Clever.Flow
open Clever.Backend.Wasm


/-- Steps 2 to 4: stackification, local coalescing, the peephole rewrites. -/
def optimizeFn (window : Nat) (fn : Fn) : Fn :=
  let body := stackify window fn.body
  let (locals, body) := coalesce fn.params fn.locals body
  { fn with locals, body := peephole body }

def selFunc (mc : ModCtx) (f : Func) : R Fn := do
  let fn ← selNaive mc f
  pure (if mc.opts.passes then optimizeFn mc.opts.window fn else fn)

/-! ## Encoding -/

namespace Enc

def ulebAux : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n =>
    if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: ulebAux fuel (n / 128)

def uleb (n : Nat) : List UInt8 := ulebAux (n + 1) n

def slebAux : Nat → Int → List UInt8
  | 0, _ => []
  | fuel + 1, i =>
    let b := (Int.emod i 128).toNat
    let r := Int.ediv i 128
    if (r == 0 && b < 64) || (r == -1 && b ≥ 64) then [b.toUInt8]
    else (b + 128).toUInt8 :: slebAux fuel r

def sleb (i : Int) : List UInt8 := slebAux 20 i

def toSigned (bits n : Nat) : Int :=
  let v := n % 2 ^ bits
  if v ≥ 2 ^ (bits - 1) then (v : Int) - ((2 ^ bits : Nat) : Int) else (v : Int)

def name (s : String) : List UInt8 := uleb s.utf8ByteSize ++ s.toUTF8.toList

def vec (items : List (List UInt8)) : List UInt8 := uleb items.length ++ items.flatten

def sec (id : UInt8) (content : List UInt8) : List UInt8 := id :: uleb content.length ++ content

def le (n k : Nat) : List UInt8 := (List.range k).map fun i => (n / 256 ^ i % 256).toUInt8

def simd (op : Nat) : List UInt8 := 0xFD :: uleb op

end Enc

def _root_.Clever.Backend.Wasm.IOp.code (w : IW) (op : IOp) : UInt8 :=
  let base : UInt8 := if w == .w32 then 0x6A else 0x7C
  base + match op with
    | .add => 0 | .sub => 1 | .mul => 2 | .divS => 3 | .divU => 4 | .remS => 5 | .remU => 6
    | .and => 7 | .or => 8 | .xor => 9 | .shl => 10 | .shrS => 11 | .shrU => 12
    | .rotl => 13 | .rotr => 14

def _root_.Clever.Backend.Wasm.ROp.code (w : IW) (op : ROp) : UInt8 :=
  let base : UInt8 := if w == .w32 then 0x46 else 0x51
  base + match op with
    | .eq => 0 | .ne => 1 | .ltS => 2 | .ltU => 3 | .gtS => 4 | .gtU => 5
    | .leS => 6 | .leU => 7 | .geS => 8 | .geU => 9

/-- `simd128` opcode of a shaped operation: the opcodes per shape `[i8x16, i16x8, i32x4,
i64x2]`. -/
def shaped (s : Shape) (codes : List Nat) : Nat :=
  codes.getD (match s with | .i8x16 => 0 | .i16x8 => 1 | .i32x4 => 2 | .i64x2 => 3) 0

def _root_.Clever.Backend.Wasm.VOp.code : VOp → List UInt8
  | .not => Enc.simd 0x4D | .and => Enc.simd 0x4E | .andnot => Enc.simd 0x4F
  | .or => Enc.simd 0x50 | .xor => Enc.simd 0x51 | .bitselect => Enc.simd 0x52
  | .anyTrue => Enc.simd 0x53 | .swizzle => Enc.simd 0x0E | .popcnt8 => Enc.simd 0x62
  | .q15MulRSat => Enc.simd 0x82
  | .add s => Enc.simd (shaped s [0x6E, 0x8E, 0xAE, 0xCE])
  | .sub s => Enc.simd (shaped s [0x71, 0x91, 0xB1, 0xD1])
  | .mul s => Enc.simd (shaped s [0, 0x95, 0xB5, 0xD5])
  | .eq s => Enc.simd (shaped s [0x23, 0x2D, 0x37, 0xD6])
  | .ltU s => Enc.simd (shaped s [0x26, 0x30, 0x3A, 0])
  | .ltS s => Enc.simd (shaped s [0x25, 0x2F, 0x39, 0xD8])
  | .minS s => Enc.simd (shaped s [0x76, 0x96, 0xB6, 0])
  | .minU s => Enc.simd (shaped s [0x77, 0x97, 0xB7, 0])
  | .maxS s => Enc.simd (shaped s [0x78, 0x98, 0xB8, 0])
  | .maxU s => Enc.simd (shaped s [0x79, 0x99, 0xB9, 0])
  | .addSatS s => Enc.simd (shaped s [0x6F, 0x8F, 0, 0])
  | .addSatU s => Enc.simd (shaped s [0x70, 0x90, 0, 0])
  | .subSatS s => Enc.simd (shaped s [0x72, 0x92, 0, 0])
  | .subSatU s => Enc.simd (shaped s [0x73, 0x93, 0, 0])
  | .shl s => Enc.simd (shaped s [0x6B, 0x8B, 0xAB, 0xCB])
  | .shrS s => Enc.simd (shaped s [0x6C, 0x8C, 0xAC, 0xCC])
  | .shrU s => Enc.simd (shaped s [0x6D, 0x8D, 0xAD, 0xCD])
  | .splat s => Enc.simd (shaped s [0x0F, 0x10, 0x11, 0x12])
  | .extract s i => Enc.simd (shaped s [0x16, 0x19, 0x1B, 0x1D]) ++ [i.toUInt8]
  | .replace s i => Enc.simd (shaped s [0x17, 0x1A, 0x1C, 0x1E]) ++ [i.toUInt8]
  | .shuffle idx => Enc.simd 0x0D ++ idx.map (·.toUInt8)
  | .allTrue s => Enc.simd (shaped s [0x63, 0x83, 0xA3, 0xC3])
  | .bitmask s => Enc.simd (shaped s [0x64, 0x84, 0xA4, 0xC4])
  | .extmulU hi s => Enc.simd (shaped s
      (if hi then [0x9F, 0xBF, 0xDF, 0] else [0x9E, 0xBE, 0xDE, 0]))
  | .extmulS hi s => Enc.simd (shaped s
      (if hi then [0x9D, 0xBD, 0xDD, 0] else [0x9C, 0xBC, 0xDC, 0]))

def _root_.Clever.Backend.Wasm.NumOp.code : NumOp → List UInt8
  | .ibin w op => [IOp.code w op]
  | .irel w op => [ROp.code w op]
  | .eqz w => [if w == .w32 then 0x45 else 0x50]
  | .wrap => [0xA7]
  | .extendS => [0xAC]
  | .extendU => [0xAD]
  | .extS w k => [match w, k with
      | .w32, 8 => 0xC0 | .w32, _ => 0xC1
      | .w64, 8 => 0xC2 | .w64, 16 => 0xC3 | .w64, _ => 0xC4]
  | .v op => op.code

def _root_.Clever.Backend.Wasm.LoadK.code (k : LoadK) : List UInt8 :=
  match k.vt, k.bytes, k.signed with
  | .i32, 4, _ => [0x28]
  | .i32, 1, false => [0x2D] | .i32, 1, true => [0x2C]
  | .i32, 2, false => [0x2F] | .i32, 2, true => [0x2E]
  | .i64, 8, _ => [0x29]
  | .i64, 1, false => [0x31] | .i64, 1, true => [0x30]
  | .i64, 2, false => [0x33] | .i64, 2, true => [0x32]
  | .i64, 4, false => [0x35] | .i64, 4, true => [0x34]
  | _, _, _ => Enc.simd 0x00

def _root_.Clever.Backend.Wasm.StoreK.code (k : StoreK) : List UInt8 :=
  match k.vt, k.bytes with
  | .i32, 1 => [0x3A] | .i32, 2 => [0x3B] | .i32, _ => [0x36]
  | .i64, 1 => [0x3C] | .i64, 2 => [0x3D] | .i64, 4 => [0x3E] | .i64, _ => [0x37]
  | .v128, _ => Enc.simd 0x0B

/-- Does code use `simd128`? (Decides nothing; for the module summary.) -/
def usesV128 : List Instr → Bool
  | [] => false
  | i :: is =>
    (match i with
      | .const .v128 _ | .select .v128 => true
      | .num (.v _) => true
      | .load k _ => k.vt == .v128
      | .store k _ => k.vt == .v128
      | .block b | .loop b => usesV128 b
      | .ite t e => usesV128 t || usesV128 e
      | _ => false) || usesV128 is

mutual
def encI : Instr → List UInt8
  | .const .i32 n => 0x41 :: Enc.sleb (Enc.toSigned 32 n)
  | .const .i64 n => 0x42 :: Enc.sleb (Enc.toSigned 64 n)
  | .const .v128 n => Enc.simd 0x0C ++ Enc.le n 16
  | .num op => op.code
  | .select t => if t == .v128 then [0x1C, 0x01, 0x7B] else [0x1B]
  | .drop => [0x1A]
  | .get i => 0x20 :: Enc.uleb i
  | .set i => 0x21 :: Enc.uleb i
  | .tee i => 0x22 :: Enc.uleb i
  | .gget i => 0x23 :: Enc.uleb i
  | .gset i => 0x24 :: Enc.uleb i
  -- alignment hint 0: no Flow access has an alignment requirement (IR.lean)
  | .load k off => k.code ++ [0x00] ++ Enc.uleb off
  | .store k off => k.code ++ [0x00] ++ Enc.uleb off
  | .memCopy => [0xFC, 0x0A, 0x00, 0x00]
  | .memFill => [0xFC, 0x0B, 0x00]
  | .memSize => [0x3F, 0x00]
  | .memGrow => [0x40, 0x00]
  | .block b => [0x02, 0x40] ++ encL b ++ [0x0B]
  | .loop b => [0x03, 0x40] ++ encL b ++ [0x0B]
  | .ite t e => [0x04, 0x40] ++ encL t ++ (if e.isEmpty then [] else 0x05 :: encL e) ++ [0x0B]
  | .br d => 0x0C :: Enc.uleb d
  | .brIf d => 0x0D :: Enc.uleb d
  | .ret => [0x0F]
  | .unreachable => [0x00]
  | .call f => 0x10 :: Enc.uleb f

def encL : List Instr → List UInt8
  | [] => []
  | i :: is => encI i ++ encL is
end

/-- Run-length encoded local declarations. -/
def encodeLocals (ts : List VT) : List UInt8 :=
  let groups := ts.foldl (fun (acc : List (Nat × VT)) t =>
    match acc with
    | (n, t') :: rest => if t == t' then (n + 1, t) :: rest else (1, t) :: acc
    | [] => [(1, t)]) []
  Enc.vec (groups.reverse.map fun (n, t) => Enc.uleb n ++ [t.code])

def encFn (f : Fn) : List UInt8 :=
  let content := encodeLocals f.locals ++ encL f.body ++ [0x0B]
  Enc.uleb content.length ++ content

def funcType (ps rs : List VT) : List UInt8 :=
  0x60 :: Enc.vec (ps.map fun t => [t.code]) ++ Enc.vec (rs.map fun t => [t.code])

def i32ConstExpr (n : Nat) : List UInt8 := 0x41 :: Enc.sleb (Enc.toSigned 32 n) ++ [0x0B]

/-! ## Modules -/

def firstDup? (xs : List String) : Option String :=
  go xs []
where
  go : List String → List String → Option String
    | [], _ => none
    | x :: rest, seen => if seen.contains x then some x else go rest (x :: seen)

/-- A compiled module: the wasm functions (the Flow functions in order, then the heap
helpers) with their names, every function's signature (imports first), the bytes, and the
module context they were selected in. -/
structure Out where
  named : List (String × Fn)
  sigs : List (List VT × List VT)
  bytes : ByteArray
  ctx : ModCtx

/-- The module's globals (`emitRaw`): type, and whether they can be written. -/
def globalTys : Array (VT × Bool) :=
  #[(.i32, true), (.i32, false), (.i32, false), (.i64, true), (.i32, true), (.i32, true)]

/-- Encode a module legalized for `Target.wasm` (keeping `mulhiU 64`, and 128-bit vectors
if it has any) as a Wasm 2.0 binary, without validating it (`emitWith` does). -/
def emitRaw (opts : Options) (m : Flow.Module) : R Out := do
  if m.target != some .wasm then throw "Wasm direct: module not legalized for target wasm"
  -- the proved wasm syntax has no `br_table`: a `switch` becomes its chain of `ite`s
  -- (the C route's `switch` gets clang's `br_table`)
  let m := Flow.Unswitch.unswitchModule m
  let lay := computeLayout opts m.datas
  if let some d := firstDup? (m.funcs.map (·.name) ++ m.imports.map (·.name)) then
    throw s!"Wasm direct: duplicate function name `{d}`"
  if let some d := firstDup? (m.datas.map (·.name)) then
    throw s!"Wasm direct: duplicate data segment `{d}`"
  let conv (who : String) (ts : List VTy) : R (List VT) :=
    ts.mapM fun t => match vtOf? t with
      | some v => pure v
      | none => throw s!"Wasm direct: `{who}`: {unsupported s!"type {t}"}"
  let impSigs ← m.imports.mapM fun i => do pure (← conv i.name i.params, ← conv i.name i.results)
  let funSigs ← m.funcs.mapM fun f => do pure (← conv f.name f.paramTys, ← conv f.name f.results)
  let nImp := m.imports.length
  let usesHeap := m.funcs.any fun f => usesHeapL f.body
  let helperBase := nImp + m.funcs.length
  let helpers := if usesHeap then heapHelpers lay m.limits.heap helperBase else []
  let helperSigs := helpers.map fun (_, fn) => (fn.params, fn.results)
  let allSigs := impSigs ++ funSigs ++ helperSigs
  let types := allSigs.foldl (fun (acc : List (List VT × List VT)) s =>
    if acc.contains s then acc else acc ++ [s]) []
  let typeIdx (s : List VT × List VT) : Nat := types.idxOf s
  let imports : Std.TreeMap String Callee := (m.imports.zip impSigs).zipIdx.foldl
    (fun acc ((i, (ps, rs)), k) => acc.insert i.name { idx := k, params := ps, results := rs }) {}
  let funcs : Std.TreeMap String Callee := (m.funcs.zip funSigs).zipIdx.foldl
    (fun acc ((f, (ps, rs)), k) => acc.insert f.name { idx := nImp + k, params := ps, results := rs }) {}
  let datas : Std.TreeMap String Nat := lay.dataAddrs.foldl (fun acc (n, a) => acc.insert n a) {}
  let mc : ModCtx := { opts, layout := lay, funcs, imports, datas,
                       heap := if usesHeap then some (helperBase + 1, helperBase + 2, helperBase + 3)
                         else none }
  let fns ← m.funcs.mapM (selFunc mc)
  let fnExports := m.funcs.zipIdx.filterMap fun (f, k) => f.export_.map (·, nImp + k)
  if let some d := firstDup? (fnExports.map (·.1) ++ ["memory", "__heap_base", "__data_end"]) then
    throw s!"Wasm direct: duplicate export `{d}`"
  let exportEntries :=
    fnExports.map (fun (n, k) => Enc.name n ++ [0x00] ++ Enc.uleb k) ++
    [Enc.name "memory" ++ [0x02] ++ Enc.uleb 0,
     Enc.name "__heap_base" ++ [0x03] ++ Enc.uleb 1,
     Enc.name "__data_end" ++ [0x03] ++ Enc.uleb 2]
  let typeSec := Enc.sec 1 (Enc.vec (types.map fun (ps, rs) => funcType ps rs))
  let importSec := if m.imports.isEmpty then [] else
    Enc.sec 2 (Enc.vec ((m.imports.zip impSigs).map fun (i, s) =>
      Enc.name i.module ++ Enc.name i.name ++ [0x00] ++ Enc.uleb (typeIdx s)))
  let funcSec := Enc.sec 3 (Enc.vec ((funSigs ++ helperSigs).map fun s => Enc.uleb (typeIdx s)))
  let memSec := Enc.sec 5 (Enc.vec [[0x00] ++ Enc.uleb lay.pages])
  let globalSec := Enc.sec 6 (Enc.vec [
    [VT.i32.code, 0x01] ++ i32ConstExpr lay.stackTop,
    [VT.i32.code, 0x00] ++ i32ConstExpr lay.heapBase,
    [VT.i32.code, 0x00] ++ i32ConstExpr lay.dataEnd,
    -- the heap: `heapUsed`, the region's top and end (`heapHelpers`)
    [VT.i64.code, 0x01, 0x42, 0x00, 0x0B],
    [VT.i32.code, 0x01] ++ i32ConstExpr 0,
    [VT.i32.code, 0x01] ++ i32ConstExpr 0])
  let exportSec := Enc.sec 7 (Enc.vec exportEntries)
  let codeSec := Enc.sec 10 (Enc.vec ((fns ++ helpers.map (·.2)).map encFn))
  let segs := (m.datas.zip lay.dataAddrs).filter fun (d, _) => d.bytes.size > 0
  let dataSec := if segs.isEmpty then [] else
    Enc.sec 11 (Enc.vec (segs.map fun (d, (_, a)) =>
      [0x00] ++ i32ConstExpr a ++ Enc.uleb d.bytes.size ++ d.bytes.toList))
  let fnNames := m.imports.map (·.name) ++ m.funcs.map (·.name) ++ helpers.map (·.1)
  let nameSec := if !opts.names then [] else
    let sub := Enc.vec (fnNames.zipIdx.map fun (n, k) => Enc.uleb k ++ Enc.name n)
    Enc.sec 0 (Enc.name "name" ++ [0x01] ++ Enc.uleb sub.length ++ sub)
  let header : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  let bytes := header ++ typeSec ++ importSec ++ funcSec ++ memSec ++ globalSec ++ exportSec ++
    codeSec ++ dataSec ++ nameSec
  pure { named := m.funcs.map (·.name) |>.zip fns |>.append helpers, sigs := allSigs,
         bytes := ⟨bytes.toArray⟩, ctx := mc }

/-- `emitRaw`, then the validation of every function: what it returns is well-typed
(`emitWith_checked`). -/
def emitWith (opts : Options) (m : Flow.Module) : R Out :=
  match emitRaw opts m with
  | .error e => .error e
  | .ok out =>
    match typeModule out.sigs.toArray globalTys out.named with
    | .error e => .error s!"Wasm direct: {e}"
    | .ok () => .ok out

/-- A module `clever wasm --direct` writes is well-typed. -/
theorem emitWith_checked {opts : Options} {m : Flow.Module} {out : Out}
    (h : emitWith opts m = .ok out) :
    typeModule out.sigs.toArray globalTys out.named = .ok () := by
  unfold emitWith at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hc
      cases h
      exact hc

def emit (m : Flow.Module) (passes : Bool := true) : R ByteArray := do
  pure (← emitWith { defaultOptions m with passes } m).bytes

/-! ## Vectors: which modules keep them -/

mutual
def vecOkI : Inst → Bool
  | .prim _ (.vec p) _ => vecPrimOk p
  | .vload _ lane n _ | .vstore lane n _ _ => (shapeOf? lane n).isSome
  | .block _ b | .loop _ b => vecOkL b
  | .ite _ t e => vecOkL t && vecOkL e
  | _ => true

def vecOkL : List Inst → Bool
  | [] => true
  | i :: is => vecOkI i && vecOkL is
end

/-- Can a single function keep its vectors as `v128`? -/
def vecOkFunc (f : Flow.Func) : Bool :=
  f.locals.all (fun l => match l.ty with
    | .vec lane n => (shapeOf? lane n).isSome
    | _ => true) &&
  vecOkL f.body

/-- Can the module keep its vectors as `v128`? Every vector type is 128 bits wide and every
vector primitive has a `simd128` counterpart. Otherwise the Driver scalarizes it. -/
def vecOk (m : Flow.Module) : Bool :=
  m.funcs.all vecOkFunc

/-- Does a function have any vector locals? -/
def hasVecFunc (f : Flow.Func) : Bool :=
  f.locals.any fun l => l.ty matches .vec ..

/-- Does the module have vectors at all? -/
def hasVec (m : Flow.Module) : Bool :=
  m.funcs.any hasVecFunc

/-- Does a function pass or return vectors across its call ABI? -/
def hasVecSig (f : Flow.Func) : Bool :=
  f.paramTys.any (· matches .vec ..) || f.results.any (· matches .vec ..)

mutual
def callsAnyI (names : Std.HashSet String) : Inst → Bool
  | .call _ _ callee _ => names.contains callee
  | .block _ b | .loop _ b => callsAnyL names b
  | .ite _ t e => callsAnyL names t || callsAnyL names e
  | _ => false

def callsAnyL (names : Std.HashSet String) : List Inst → Bool
  | [] => false
  | i :: is => callsAnyI names i || callsAnyL names is
end

mutual
/-- Vector primitives that move lanes (`lane`, `withLane`, building a vector from scalars)
and those that compute on whole vectors, in a body. -/
def vecMixI : Inst → Nat × Nat
  | .prim _ (.vec p) args =>
    match p with
    | .lane .. | .withLane .. | .cons .. | .splat .. =>
      -- a vector of immediates is one `v128.const`
      if args.all (· matches .imm ..) then (0, 0) else (1, 0)
    -- one `i8x16.swizzle` stands for the 16 lanes of 16-way selects the scalar lowering
    -- needs (`tbl16` must not index memory by a secret): a lookup of one lane is still
    -- far faster as a vector, and SPEC-v1 §7.1's lowering is the swizzle
    | .tbl16 => (0, 16)
    | _ => (0, 1)
  | .block _ b | .loop _ b => vecMixL b
  | .ite _ t e => let (a, b) := vecMixL t; let (c, d) := vecMixL e; (a + c, b + d)
  | _ => (0, 0)

def vecMixL : List Inst → Nat × Nat
  | [] => (0, 0)
  | i :: is => let (a, b) := vecMixI i; let (c, d) := vecMixL is; (a + c, b + d)
end

/-- Is `simd128` worth it for this module? V8 compiles lane-wise vector arithmetic well, but
not a vector built and taken apart lane by lane (it does not fold `extract_lane` of
`replace_lane` chains the way LLVM's instcombine does): such modules are faster scalarized
(docs/perf/WASM-DIRECT.md). Keep vectors when lane moves are at most half the vector
operations. -/
def vecWorthIt (m : Flow.Module) : Bool :=
  let (moves, ops) := m.funcs.foldl (fun (a, b) f => let (c, d) := vecMixL f.body; (a + c, b + d)) (0, 0)
  2 * moves ≤ ops

/-- Per-function `simd128` eligibility for `m`: functions with scalar call signatures that do
not call a vector-signature function are decided independently (`vecOkFunc && 2 * moves ≤ ops`),
so one function using an unsupported vector primitive never scalarizes the rest of the module.
Functions coupled through a vector-signature call ABI share one group decision. -/
def keepVecFns (m : Flow.Module) (simd : Bool) : Std.HashSet String :=
  if !simd then {} else
  let vecSig : Std.HashSet String :=
    m.funcs.foldl (fun s f => if hasVecSig f then s.insert f.name else s) {}
  let isCoupled (f : Flow.Func) : Bool :=
    hasVecSig f || callsAnyL vecSig f.body
  let coupled := m.funcs.filter isCoupled
  let coupledOk : Bool :=
    coupled.all vecOkFunc &&
    let (cm, co) := coupled.foldl (fun (a, b) f => let (c, d) := vecMixL f.body; (a + c, b + d)) (0, 0)
    2 * cm ≤ co
  m.funcs.foldl (fun s f =>
    if !hasVecFunc f then s
    else if isCoupled f then
      if coupledOk then s.insert f.name else s
    else
      let (moves, ops) := vecMixL f.body
      -- one or two lane moves (an `extract_lane` feeding a `splat` or a `replace_lane`) are no
      -- chain of them, which is what `vecWorthIt` is about: such a function keeps `simd128`
      if vecOkFunc f && (2 * moves ≤ ops || (moves ≤ 2 && ops ≥ 1)) then s.insert f.name else s) {}

/-- `m` with the vectors wider than 128 bits in parts (`Flow.SplitVec`), in the functions whose
vectors the emitter can then keep; the others stay as they are, for `Scalarize`. Functions
that pass wide vectors to each other are split together or not at all. -/
def splitWide (m : Flow.Module) (simd : Bool) : Except String Flow.Module := do
  if !simd || !m.funcs.any Flow.SplitVec.needed then return m
  let split ← m.funcs.mapM fun f => do
    if Flow.SplitVec.needed f && Flow.SplitVec.splittable f then return (f, ← Flow.SplitVec.func f)
    return (f, f)
  let keep := keepVecFns { m with funcs := split.map (·.2) } simd
  let wideSig (f : Flow.Func) := (f.paramTys ++ f.results).any Flow.SplitVec.isWide
  let names : Std.HashSet String :=
    m.funcs.foldl (fun s f => if wideSig f then s.insert f.name else s) {}
  if m.funcs.any fun f => (wideSig f || callsAnyL names f.body) && !keep.contains f.name then return m
  return { m with funcs := split.map fun (f, g) => if keep.contains f.name then g else f }

end Clever.Backend.WasmDirect
