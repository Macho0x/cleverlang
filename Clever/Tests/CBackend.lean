import Clever.Backend.C
import Clever.Core.Types

/-!
# Tests for the C backend (`Clever.Backend.C`)

Not part of the main pipeline (nothing imports this file). Run from the repo root:

```
lake build && lake env lean Clever/Tests/CBackend.lean      # #guard checks + writes tests/c/out/
tests/c/run.sh                                              # does the above, then clang + run
```

Elaborating this file
1. checks the printer's error handling and a few output shapes with `#guard`;
2. writes `tests/c/out/ops.c` — one exported C function per (op, width, operand form) of Flow
   — and `tests/c/out/ops_harness.c`, a C driver containing input vectors and the expected
   results computed by the small reference semantics `Ref` below (a transcription of the
   op semantics documented in `Clever/Flow/IR.lean`, independent of the printer);
3. writes `tests/c/out/progs.c` — a hand-built module exercising control flow, memory,
   calls, sret, data segments, multi-results and traps — driven by the hand-written
   `tests/c/progs_harness.c`.
-/

namespace Clever.Tests.CBackend

open Clever.Flow
open Clever.Backend.C

/-! ## Reference semantics of Flow ops (from `IR.lean`) -/

namespace Ref

def bin (op : BinOp) (w : W) (a b : Nat) : Nat :=
  let m := w.modulus
  let n := w.bits
  match op with
  | .add => (a + b) % m
  | .sub => (a + m - b) % m
  | .mul => (a * b) % m
  | .mulhiU => (a * b) / m
  | .udiv => if b == 0 then m - 1 else a / b
  | .urem => if b == 0 then a else a % b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl => if b ≥ n then 0 else (a <<< b) % m
  | .lshr => if b ≥ n then 0 else a >>> b
  | .rotl => let k := b % n; ((a <<< k) ||| (a >>> (n - k))) % m
  | .rotr => let k := b % n; ((a >>> k) ||| (a <<< (n - k))) % m
  | .eq => if a == b then 1 else 0
  | .ne => if a != b then 1 else 0
  | .ult => if a < b then 1 else 0
  | .ule => if a ≤ b then 1 else 0
  | .ugt => if a > b then 1 else 0
  | .uge => if a ≥ b then 1 else 0
  -- signed (SPEC-v2 §2.3), on the two's-complement values
  | .sdiv | .srem | .ashr | .slt | .sle | .sgt | .sge | .mulhiS =>
    let sv (x : Nat) : Int := if x < m / 2 then x else (x : Int) - m
    let bits (i : Int) : Nat := (i % (m : Int)).toNat
    match op with
    | .sdiv => bits ((sv a).tdiv (sv b))
    | .srem => bits ((sv a).tmod (sv b))
    | .ashr => bits ((sv a) / (2 ^ b : Int))
    | .slt => if sv a < sv b then 1 else 0
    | .sle => if sv a ≤ sv b then 1 else 0
    | .sgt => if sv a > sv b then 1 else 0
    | .sge => if sv a ≥ sv b then 1 else 0
    | _ => bits ((sv a * sv b) / (m : Int))

/-- `sext` from `f` to `t` bits. -/
def sext (f t : W) (a : Nat) : Nat :=
  let v : Int := if a < f.modulus / 2 then a else (a : Int) - f.modulus
  (v % (t.modulus : Int)).toNat

end Ref

/-! ## Deterministic test vectors -/

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `count` pseudo-random values below `2^w`, plus edge values first. -/
def values (w : W) (seed count : Nat) : List Nat := Id.run do
  let m := w.modulus
  let edges := [0, 1, 2, m - 1, m - 2, m / 2, m / 2 - 1, 0x5555555555555555555555555555555 % m]
  let mut s := seed
  let mut out : List Nat := edges.filter (· < m)
  for _ in [0:count] do
    s := lcg s
    let hi := s
    s := lcg s
    let lo := s
    let x := (hi * 2 ^ 64 + lo)
    -- vary magnitude: sometimes small values
    let x := if lo % 5 == 0 then x % 1000 else x
    out := out ++ [x % m]
  return out

/-- Does op `op` at width `w` accept second operand `b` (backend precondition)? -/
def precondOk (op : BinOp) (w : W) (b : Nat) : Bool :=
  match op with
  | .udiv | .urem => b != 0
  | .shl | .lshr | .ashr => b < w.bits
  -- `MIN / -1` is excluded too: never `-1` as a divisor here (tests/cases/sgn_* cover it)
  | .sdiv | .srem => b != 0 && b != w.mask
  | _ => true

/-- Second operands: shift amounts are reduced below the width; divisors made nonzero. -/
def fixB (op : BinOp) (w : W) (b : Nat) : Nat :=
  match op with
  | .shl | .lshr | .ashr => b % w.bits
  | .rotl | .rotr => b % (2 * w.bits + 3)     -- also exercise amounts ≥ w (mod semantics)
  | .udiv | .urem => if b == 0 then 1 else b
  | .sdiv | .srem => if b == 0 || b == w.mask then 1 else b
  | _ => b

/-! ## Generated op tests -/

/-- One generated test function: name, parameter widths, result width, rows of
(arguments, expected). -/
structure OpTest where
  name   : String
  params : List W
  result : W
  rows   : List (List Nat × Nat)

def mkLocal (id : Nat) (name : String) (ty : VTy) (mutable : Bool := false) : Local :=
  { id, name, ty, mutable }

def allW : List W := [.w1, .w8, .w16, .w32, .w64, .w128]

def allOps : List BinOp :=
  [.add, .sub, .mul, .mulhiU, .udiv, .urem, .and, .or, .xor, .shl, .lshr, .rotl, .rotr,
   .eq, .ne, .ult, .ule, .ugt, .uge, .sdiv, .srem, .ashr, .slt, .sle, .sgt, .sge, .mulhiS]

/-- Binary-op function; `form` 0 = both params, 1 = `b` immediate, 2 = `a` immediate. -/
def binTest (op : BinOp) (w : W) (form : Nat) (seed : Nat) : Func × OpTest :=
  let name := s!"t_{op.mnemonic}_{w.bits}" ++ (if form == 1 then "_bi" else if form == 2 then "_ai" else "")
  let rw := if op.isComparison then W.w1 else w
  let as_ := values w seed 24
  let bs := (values w (seed + 7) 24).map (fixB op w)
  let pairs := (as_.zip (bs.reverse)).filter fun (_, b) => precondOk op w b ||
    (op == .rotl || op == .rotr)
  let fixedB := (bs.filter (fun b => precondOk op w b)).getD 9 1
  let fixedA := as_.getD 3 0
  let pairs := match form with
    | 1 => as_.map (·, fixedB)
    | 2 => (bs.filter (precondOk op w)).map (fixedA, ·)
    | _ => pairs
  let opA := if form == 2 then Operand.imm w fixedA else .local 0
  let opB := if form == 1 then Operand.imm w fixedB else .local 1
  let params := (if form == 2 then [] else [0]) ++ (if form == 1 then [] else [1])
  let f : Func := {
    name, params, results := [.bv rw],
    locals := [mkLocal 0 "a" (.bv w), mkLocal 1 "b" (.bv w), mkLocal 2 "r" (.bv rw)],
    body := [.bin 2 op w opA opB, .ret [.local 2]], export_ := some name }
  let rows := pairs.map fun (a, b) =>
    ((if form == 2 then [] else [a]) ++ (if form == 1 then [] else [b]), Ref.bin op w a b)
  (f, { name, params := params.map fun _ => w, result := rw, rows })

def notTest (w : W) : Func × OpTest :=
  let name := s!"t_not_{w.bits}"
  let f : Func := {
    name, params := [0], results := [.bv w],
    locals := [mkLocal 0 "a" (.bv w), mkLocal 1 "r" (.bv w)],
    body := [.not 1 w (.local 0), .ret [.local 1]], export_ := some name }
  (f, { name, params := [w], result := w,
        rows := (values w 99 16).map fun a => ([a], w.mask - a) })

def zextTest (fw tw : W) : Func × OpTest :=
  let name := s!"t_zext_{fw.bits}_{tw.bits}"
  let f : Func := {
    name, params := [0], results := [.bv tw],
    locals := [mkLocal 0 "a" (.bv fw), mkLocal 1 "r" (.bv tw)],
    body := [.zext 1 fw tw (.local 0), .ret [.local 1]], export_ := some name }
  (f, { name, params := [fw], result := tw, rows := (values fw 5 12).map fun a => ([a], a) })

def sextTest (fw tw : W) : Func × OpTest :=
  let name := s!"t_sext_{fw.bits}_{tw.bits}"
  let f : Func := {
    name, params := [0], results := [.bv tw],
    locals := [mkLocal 0 "a" (.bv fw), mkLocal 1 "r" (.bv tw)],
    body := [.sext 1 fw tw (.local 0), .ret [.local 1]], export_ := some name }
  (f, { name, params := [fw], result := tw,
        rows := (values fw 17 12).map fun a => ([a], Ref.sext fw tw a) })

def truncTest (fw tw : W) : Func × OpTest :=
  let name := s!"t_trunc_{fw.bits}_{tw.bits}"
  let f : Func := {
    name, params := [0], results := [.bv tw],
    locals := [mkLocal 0 "a" (.bv fw), mkLocal 1 "r" (.bv tw)],
    body := [.trunc 1 fw tw (.local 0), .ret [.local 1]], export_ := some name }
  (f, { name, params := [fw], result := tw,
        rows := (values fw 11 12).map fun a => ([a], a % tw.modulus) })

/-- `select` with a condition of width `cw` (exact `bv 1` and relaxed wider conditions). -/
def selectTest (cw w : W) : Func × OpTest :=
  let name := s!"t_select_{cw.bits}_{w.bits}"
  let f : Func := {
    name, params := [0, 1, 2], results := [.bv w],
    locals := [mkLocal 0 "c" (.bv cw), mkLocal 1 "a" (.bv w), mkLocal 2 "b" (.bv w),
               mkLocal 3 "r" (.bv w)],
    body := [.select 3 (.bv w) (.local 0) (.local 1) (.local 2), .ret [.local 3]],
    export_ := some name }
  let cs := values cw 3 6
  let as_ := values w 4 6
  let bs := values w 8 6
  let rows := (cs.zip (as_.zip bs)).map fun (c, a, b) => ([c, a, b], if c != 0 then a else b)
  (f, { name, params := [cw, w, w], result := w, rows })

/-- Immediate of every width written to a result: exercises `lit` (128-bit hi/lo form). -/
def immTest (w : W) (n : Nat) (k : Nat) : Func × OpTest :=
  let name := s!"t_imm_{w.bits}_{k}"
  let f : Func := {
    name, params := [], results := [.bv w], locals := [],
    body := [.ret [.imm w n]], export_ := some name }
  (f, { name, params := [], result := w, rows := [([], n)] })

def opTests : List (Func × OpTest) := Id.run do
  let mut out := []
  let mut seed := 1
  for w in allW do
    for op in allOps do
      if op.validAt w && !(op.isSigned && w == .w1) then
        for form in [0, 1, 2] do
          out := out ++ [binTest op w form seed]
          seed := seed + 13
    out := out ++ [notTest w]
    for w2 in allW do
      if w.bits ≤ w2.bits then out := out ++ [zextTest w w2]
      if w.bits ≤ w2.bits && w != .w1 then out := out ++ [sextTest w w2]
      if w2.bits ≤ w.bits then out := out ++ [truncTest w w2]
    out := out ++ [selectTest .w1 w, selectTest .w64 w]
    for (n, k) in [(0, 0), (1, 1), (w.mask, 2), (w.modulus / 2 + 0x1234 % w.modulus, 3)] do
      out := out ++ [immTest w (n % w.modulus) k]
  return out

def opsModule : Module :=
  { funcs := opTests.map (·.1), target := some .c }

/-! ### C harness for the op tests (independent type mapping) -/

def hTy : W → String
  | .w1 => "bool" | .w8 => "uint8_t" | .w16 => "uint16_t" | .w32 => "uint32_t"
  | .w64 => "uint64_t" | .w128 => "u128"

def hex64 (n : Nat) : String := s!"0x{String.ofList (Nat.toDigits 16 n)}ull"

def opsHarness (ts : List OpTest) : String := Id.run do
  let mut s := "/* Generated by Clever/Tests/CBackend.lean: drives tests/c/out/ops.c. */\n" ++
    "#include <stdint.h>\n#include <stdbool.h>\n#include <stdio.h>\n#include <stddef.h>\n" ++
    "__extension__ typedef unsigned __int128 u128;\n" ++
    "#define MK(lo, hi) ((((u128)(hi)) << 64) | (u128)(lo))\n" ++
    "static long checks = 0, fails = 0;\n" ++
    "static void check(const char *name, size_t i, u128 got, u128 exp) {\n" ++
    "  checks++;\n" ++
    "  if (got != exp) {\n" ++
    "    fails++;\n" ++
    "    if (fails < 50) printf(\"FAIL %s row %zu: got %016llx%016llx expected %016llx%016llx\\n\", name, i,\n" ++
    "      (unsigned long long)(uint64_t)(got >> 64), (unsigned long long)(uint64_t)got,\n" ++
    "      (unsigned long long)(uint64_t)(exp >> 64), (unsigned long long)(uint64_t)exp);\n" ++
    "  }\n}\n\n"
  for t in ts do
    let ps := if t.params.isEmpty then "void" else ", ".intercalate (t.params.map hTy)
    s := s ++ s!"extern {hTy t.result} {t.name}({ps});\n"
  s := s ++ "\n"
  for t in ts do
    let ncol := 2 * (t.params.length + 1)
    s := s ++ s!"static const uint64_t V_{t.name}[][{ncol}] = \{\n"
    for (args, e) in t.rows do
      let cols := (args ++ [e]).flatMap fun n => [hex64 (n % 2 ^ 64), hex64 (n / 2 ^ 64)]
      s := s ++ "  {" ++ ", ".intercalate cols ++ "},\n"
    s := s ++ "};\n"
  s := s ++ "\nint main(void) {\n"
  for t in ts do
    let k := t.params.length
    let args := (List.range k).map fun j =>
      s!"({hTy (t.params.getD j .w64)})MK(v[{2*j}], v[{2*j+1}])"
    s := s ++ s!"  for (size_t i = 0; i < sizeof V_{t.name} / sizeof V_{t.name}[0]; i++) \{\n" ++
      s!"    const uint64_t *v = V_{t.name}[i];\n" ++
      s!"    check(\"{t.name}\", i, (u128){t.name}({", ".intercalate args}), MK(v[{2*k}], v[{2*k+1}]));\n" ++
      "  }\n"
  s := s ++ s!"  printf(\"ops: %ld checks over {ts.length} functions, %ld failures\\n\", checks, fails);\n" ++
    "  return fails != 0;\n}\n"
  return s

/-! ## Hand-built program module -/

def u64 : VTy := .bv .w64
def u32 : VTy := .bv .w32
def u128 : VTy := .bv .w128
def bool_ : VTy := .bv .w1
def lc (id : Nat) : Operand := .local id
def i64 (n : Nat) : Operand := .imm .w64 n
def i32 (n : Nat) : Operand := .imm .w32 n
def at_ (base : Nat) (off : Nat := 0) : Addr := { base := .local base, offset := off }
def atIx (base : Nat) (ix : Operand) (scale : Nat) (off : Nat := 0) : Addr :=
  { base := .local base, index := some ix, scale, offset := off }

def P : Nat := 2 ^ 64 - 2 ^ 32 + 1
def EPS : Nat := 2 ^ 32 - 1

def fn (name : String) (params : List Nat) (results : List VTy) (locals : List Local)
    (body : List Inst) (export_ : Bool := true) (sret := false) : Func :=
  { name, params, results, locals, body, export_ := if export_ then some name else none, sret }

/-- Goldilocks addition through `u128` (zext, add, uge, sub, select, trunc). -/
def glAdd : Func := fn "gl_add" [0, 1] [u64]
  [mkLocal 0 "a" u64, mkLocal 1 "b" u64, mkLocal 2 "wa" u128, mkLocal 3 "wb" u128,
   mkLocal 4 "s" u128, mkLocal 5 "ge" bool_, mkLocal 6 "s2" u128, mkLocal 7 "r128" u128,
   mkLocal 8 "r" u64]
  [.zext 2 .w64 .w128 (lc 0), .zext 3 .w64 .w128 (lc 1), .bin 4 .add .w128 (lc 2) (lc 3),
   .bin 5 .uge .w128 (lc 4) (.imm .w128 P), .bin 6 .sub .w128 (lc 4) (.imm .w128 P),
   .select 7 u128 (lc 5) (lc 6) (lc 4), .trunc 8 .w128 .w64 (lc 7), .ret [lc 8]]

/-- Goldilocks multiplication: `mul` + `mulhi_u` and the plonky2 `reduce128`, with slots. -/
def glMul : Func := fn "gl_mul" [0, 1] [u64]
  [mkLocal 0 "a" u64, mkLocal 1 "b" u64, mkLocal 2 "lo" u64, mkLocal 3 "hi" u64,
   mkLocal 4 "hh" u64, mkLocal 5 "hl" u64, mkLocal 6 "t0" u64 true, mkLocal 7 "borrow" bool_,
   mkLocal 8 "d" u64, mkLocal 9 "d2" u64, mkLocal 10 "t1" u64, mkLocal 11 "t2" u64 true,
   mkLocal 12 "s" u64, mkLocal 13 "carry" bool_, mkLocal 14 "s3" u64, mkLocal 15 "ge" bool_,
   mkLocal 16 "s4" u64]
  [.bin 2 .mul .w64 (lc 0) (lc 1), .bin 3 .mulhiU .w64 (lc 0) (lc 1),
   .bin 4 .lshr .w64 (lc 3) (i64 32), .bin 5 .and .w64 (lc 3) (i64 0xffffffff),
   .bin 7 .ult .w64 (lc 2) (lc 4), .bin 8 .sub .w64 (lc 2) (lc 4), .mov 6 (lc 8),
   .ite (lc 7) [.bin 9 .sub .w64 (lc 6) (i64 EPS), .mov 6 (lc 9)] [],
   .bin 10 .mul .w64 (lc 5) (i64 EPS),
   .bin 12 .add .w64 (lc 6) (lc 10), .mov 11 (lc 12), .bin 13 .ult .w64 (lc 12) (lc 10),
   .ite (lc 13) [.bin 14 .add .w64 (lc 11) (i64 EPS), .mov 11 (lc 14)] [],
   .bin 15 .uge .w64 (lc 11) (i64 P),
   .ite (lc 15) [.bin 16 .sub .w64 (lc 11) (i64 P), .mov 11 (lc 16)] [],
   .ret [lc 11]]

/-- `acc = Σ i*i` for `i < n`, stopping early once `acc > limit` (block/loop/brIf/br). -/
def sumSq : Func := fn "sum_sq" [0, 1] [u64]
  [mkLocal 0 "n" u64, mkLocal 1 "limit" u64, mkLocal 2 "i" u64 true, mkLocal 3 "acc" u64 true,
   mkLocal 4 "done" bool_, mkLocal 5 "sq" u64, mkLocal 6 "acc2" u64, mkLocal 7 "over" bool_,
   mkLocal 8 "i2" u64]
  [.mov 2 (i64 0), .mov 3 (i64 0),
   .block "exit" [.loop "top" [
      .bin 4 .uge .w64 (lc 2) (lc 0), .brIf (lc 4) "exit",
      .bin 5 .mul .w64 (lc 2) (lc 2), .bin 6 .add .w64 (lc 3) (lc 5), .mov 3 (lc 6),
      .bin 7 .ugt .w64 (lc 3) (lc 1), .brIf (lc 7) "exit",
      .bin 8 .add .w64 (lc 2) (i64 1), .mov 2 (lc 8), .br "top"]],
   .ret [lc 3]]

/-- Nested loops; the inner loop breaks out of the outer one (`br` to an outer block). -/
def countPairs : Func := fn "count_pairs" [0] [u32]
  [mkLocal 0 "n" u32, mkLocal 1 "i" u32 true, mkLocal 2 "j" u32 true, mkLocal 3 "c" u32 true,
   mkLocal 4 "t" bool_, mkLocal 5 "t2" bool_, mkLocal 6 "x" u32, mkLocal 7 "y" u32,
   mkLocal 8 "c2" u32, mkLocal 9 "t3" bool_, mkLocal 10 "j2" u32, mkLocal 11 "i2" u32]
  [.mov 1 (i32 0), .mov 3 (i32 0),
   .block "o exit" [.loop "o.top" [
     .bin 4 .uge .w32 (lc 1) (lc 0), .brIf (lc 4) "o exit", .mov 2 (i32 0),
     .block "i'exit" [.loop "i'top" [
       .bin 5 .uge .w32 (lc 2) (lc 0), .brIf (lc 5) "i'exit",
       .bin 6 .xor .w32 (lc 1) (lc 2), .bin 7 .and .w32 (lc 6) (i32 1),
       .ite (lc 7) [.bin 8 .add .w32 (lc 3) (i32 1), .mov 3 (lc 8)] [],
       .bin 9 .uge .w32 (lc 3) (i32 1000), .brIf (lc 9) "o exit",
       .bin 10 .add .w32 (lc 2) (i32 1), .mov 2 (lc 10), .br "i'top"]],
     .bin 11 .add .w32 (lc 1) (i32 1), .mov 1 (lc 11), .br "o.top"]],
   .ret [lc 3]]

/-- `out[7-i] = p[i]`, returns the (wrapping) sum: indexed loads/stores through pointers. -/
def revSum : Func := fn "rev_sum" [0, 1] [u64]
  [mkLocal 0 "p" .ptr, mkLocal 1 "out" .ptr, mkLocal 2 "i" u64 true, mkLocal 3 "acc" u64 true,
   mkLocal 4 "c" bool_, mkLocal 5 "v" u64, mkLocal 6 "ri" u64, mkLocal 7 "acc2" u64,
   mkLocal 8 "i2" u64]
  [.mov 2 (i64 0), .mov 3 (i64 0),
   .block "e" [.loop "t" [
     .bin 4 .uge .w64 (lc 2) (i64 8), .brIf (lc 4) "e",
     .load 5 .w64 (atIx 0 (lc 2) 8), .bin 6 .sub .w64 (i64 7) (lc 2),
     .store .w64 (atIx 1 (lc 6) 8) (lc 5),
     .bin 7 .add .w64 (lc 3) (lc 5), .mov 3 (lc 7),
     .bin 8 .add .w64 (lc 2) (i64 1), .mov 2 (lc 8), .br "t"]],
   .ret [lc 3]]

/-- sret: `[seed, 2 seed, 3 seed, 0xABAB…]` built in an alloca (memset, stores, memcpy). -/
def makeArr : Func := fn "make_arr" [0, 1] []
  [mkLocal 0 "sret" .ptr, mkLocal 1 "seed" u64, mkLocal 2 "tmp" .ptr, mkLocal 3 "v0" u64,
   mkLocal 4 "v1" u64, mkLocal 5 "v2" u64]
  [.alloca 2 32 8, .memset (at_ 2) 0xAB 32,
   .bin 3 .mul .w64 (lc 1) (i64 1), .store .w64 (at_ 2 0) (lc 3),
   .bin 4 .mul .w64 (lc 1) (i64 2), .store .w64 (at_ 2 8) (lc 4),
   .bin 5 .mul .w64 (lc 1) (i64 3), .store .w64 (at_ 2 16) (lc 5),
   .memcpy (at_ 0) (at_ 2) 32]
  (sret := true)

/-- Record `R(a: U8, b: U64, c: Bool, d: U128)` (offsets 0, 8, 16, 32; size 48) by value:
returns `a + b + c + lo(d)` and scribbles on its own copy. -/
def recSum : Func := fn "rec_sum" [0] [u64]
  [mkLocal 0 "r" .ptr, mkLocal 1 "a" (.bv .w8), mkLocal 2 "b" u64, mkLocal 3 "c" bool_,
   mkLocal 4 "d" u128, mkLocal 5 "a64" u64, mkLocal 6 "c64" u64, mkLocal 7 "dlo" u64,
   mkLocal 8 "s1" u64, mkLocal 9 "s2" u64, mkLocal 10 "s3" u64]
  [.load 1 .w8 (at_ 0 0), .load 2 .w64 (at_ 0 8), .load 3 .w1 (at_ 0 16),
   .load 4 .w128 (at_ 0 32), .zext 5 .w8 .w64 (lc 1), .zext 6 .w1 .w64 (lc 3),
   .trunc 7 .w128 .w64 (lc 4), .bin 8 .add .w64 (lc 5) (lc 2), .bin 9 .add .w64 (lc 8) (lc 6),
   .bin 10 .add .w64 (lc 9) (lc 7), .store .w8 (at_ 0 0) (.imm .w8 0xEE), .ret [lc 10]]

/-- `&mut R`: `d += 2^100 + 5`, `c = !c`. -/
def recBump : Func := fn "rec_bump" [0] []
  [mkLocal 0 "r" .ptr, mkLocal 1 "c" bool_, mkLocal 2 "d" u128, mkLocal 3 "d2" u128,
   mkLocal 4 "c2" bool_]
  [.load 1 .w1 (at_ 0 16), .load 2 .w128 (at_ 0 32),
   .bin 3 .add .w128 (lc 2) (.imm .w128 (2 ^ 100 + 5)), .store .w128 (at_ 0 32) (lc 3),
   .not 4 .w1 (lc 1), .store .w1 (at_ 0 16) (lc 4)]

def tblValue (k : Nat) : Nat := (k * k * 257 + 3) % 65536

def tblSeg : DataSeg :=
  { name := "tbl", align := 2,
    bytes := ((List.range 16).flatMap fun k => [UInt8.ofNat (tblValue k % 256),
                                                 UInt8.ofNat (tblValue k / 256)]).toArray }

/-- Checked lookup into a data segment (`outOfBounds` trap). -/
def tableLookup : Func := fn "table_lookup" [0] [.bv .w16]
  [mkLocal 0 "i" u32, mkLocal 1 "inb" bool_, mkLocal 2 "p" .ptr, mkLocal 3 "v" (.bv .w16)]
  [.bin 1 .ult .w32 (lc 0) (i32 16), .ite (lc 1) [] [.trap .outOfBounds 0],
   .dataAddr 2 "tbl", .load 3 .w16 (atIx 2 (lc 0) 2), .ret [lc 3]]

/-- A static (non-exported) helper with a name that needs mangling. -/
def sq : Func := fn "sq'1" [0] [u64]
  [mkLocal 0 "x" u64, mkLocal 1 "r" u64] [.bin 1 .mul .w64 (lc 0) (lc 0), .ret [lc 1]]
  (export_ := false)

def sumSq2 : Func := fn "sum_sq2" [0, 1] [u64]
  [mkLocal 0 "a" u64, mkLocal 1 "b" u64, mkLocal 2 "s1" u64, mkLocal 3 "s2" u64,
   mkLocal 4 "r" u64]
  [.call .direct [2] "sq'1" [lc 0], .call .direct [3] "sq'1" [lc 1],
   .bin 4 .add .w64 (lc 2) (lc 3), .ret [lc 4]]

/-- Calls the embedder's `host_mix(a, b)`. -/
def mix : Func := fn "mix" [0, 1] [u64]
  [mkLocal 0 "a" u64, mkLocal 1 "b" u32, mkLocal 2 "h" u64, mkLocal 3 "r" u64]
  [.call .extern [2] "host_mix" [lc 0, lc 1], .bin 3 .xor .w64 (lc 2) (i64 1), .ret [lc 3]]

/-- Two results (struct return), exported and also called internally. -/
def divmod2 : Func := fn "divmod2" [0, 1] [u64, u64]
  [mkLocal 0 "a" u64, mkLocal 1 "b" u64, mkLocal 2 "z" bool_, mkLocal 3 "q" u64,
   mkLocal 4 "r" u64]
  [.bin 2 .eq .w64 (lc 1) (i64 0), .ite (lc 2) [.trap .divByZero 0] [],
   .bin 3 .udiv .w64 (lc 0) (lc 1), .bin 4 .urem .w64 (lc 0) (lc 1), .ret [lc 3, lc 4]]

def useDivmod : Func := fn "use_divmod" [0, 1] [u64]
  [mkLocal 0 "a" u64, mkLocal 1 "b" u64, mkLocal 2 "q" u64, mkLocal 3 "r" u64,
   mkLocal 4 "m" u64, mkLocal 5 "s" u64]
  [.call .direct [2, 3] "divmod2" [lc 0, lc 1], .bin 4 .mul .w64 (lc 2) (i64 1000),
   .bin 5 .add .w64 (lc 4) (lc 3), .ret [lc 5]]

def boolEqv : Func := fn "bool_eqv" [0, 1] [bool_]
  [mkLocal 0 "a" bool_, mkLocal 1 "b" bool_, mkLocal 2 "x" bool_, mkLocal 3 "n" bool_]
  [.bin 2 .xor .w1 (lc 0) (lc 1), .not 3 .w1 (lc 2), .ret [lc 3]]

def isEven : Func := fn "is_even" [0] [bool_]
  [mkLocal 0 "x" u64, mkLocal 1 "t" bool_, mkLocal 2 "r" bool_]
  [.trunc 1 .w64 .w1 (lc 0), .not 2 .w1 (lc 1), .ret [lc 2]]

/-- Overlapping `memcpy` (memmove semantics): `p[1..8] = p[0..7]`. -/
def shiftBytes : Func := fn "shift_bytes" [0] []
  [mkLocal 0 "p" .ptr] [.memcpy (at_ 0 1) (at_ 0 0) 7]

def checkedAdd : Func := fn "checked_add" [0, 1] [u64]
  [mkLocal 0 "a" u64, mkLocal 1 "b" u64, mkLocal 2 "s" u64, mkLocal 3 "ov" bool_]
  [.bin 2 .add .w64 (lc 0) (lc 1), .bin 3 .ult .w64 (lc 2) (lc 0),
   .ite (lc 3) [.trap .overflow 0] [], .ret [lc 2]]

def shlChecked : Func := fn "shl_checked" [0, 1] [u64]
  [mkLocal 0 "x" u64, mkLocal 1 "k" u64, mkLocal 2 "bad" bool_, mkLocal 3 "r" u64]
  [.bin 2 .uge .w64 (lc 1) (i64 64), .ite (lc 2) [.trap .badShift 0] [],
   .bin 3 .shl .w64 (lc 0) (lc 1), .ret [lc 3]]

/-- Every path returns inside an `ite`; the printer must add a trailing trap. -/
def pick : Func := fn "pick" [0] [u64]
  [mkLocal 0 "x" u64, mkLocal 1 "c" bool_]
  [.bin 1 .ugt .w64 (lc 0) (i64 5), .ite (lc 1) [.ret [i64 1]] [.ret [i64 2]]]

def alwaysTrap : Func := fn "always_trap" [] [u64] [] [.trap .unreachable 0]

/-- 128-bit arithmetic: `rotl((a*b) / (b|1), 77)`. -/
def u128Mix : Func := fn "u128_mix" [0, 1] [u128]
  [mkLocal 0 "a" u128, mkLocal 1 "b" u128, mkLocal 2 "m" u128, mkLocal 3 "d" u128,
   mkLocal 4 "q" u128, mkLocal 5 "r" u128]
  [.bin 2 .mul .w128 (lc 0) (lc 1), .bin 3 .or .w128 (lc 1) (.imm .w128 1),
   .bin 4 .udiv .w128 (lc 2) (lc 3), .bin 5 .rotl .w128 (lc 4) (.imm .w128 77), .ret [lc 5]]

/-- A loop whose label is never branched to (prints without a C label) and an unused,
uncalled static function. -/
def noBackEdge : Func := fn "no_back_edge" [0] [u64]
  [mkLocal 0 "x" u64, mkLocal 1 "y" u64, mkLocal 2 "unused" u64]
  [.loop "l" [.bin 1 .add .w64 (lc 0) (i64 1)], .block "b" [], .ret [lc 1]]

/-- Relaxed forms (`IR.lean`, *Typing rules*): a comparison into a `bv 32`, a `bv 32`
condition, a narrow load into a `bv 32`, narrow stores of `bv 32` values (truncating; `w1`
stores the boolean held in a `bv 32`). -/
def relaxed : Func := fn "relaxed" [0, 1] [u32]
  [mkLocal 0 "p" .ptr, mkLocal 1 "x" u32, mkLocal 2 "c32" u32, mkLocal 3 "v" u32,
   mkLocal 4 "r" u32 true, mkLocal 5 "r2" u32 true, mkLocal 6 "b" u32]
  [.bin 2 .ult .w32 (lc 1) (i32 10), .load 3 .w8 (at_ 0 0), .store .w8 (at_ 0 1) (lc 1),
   .store .w1 (at_ 0 2) (lc 2), .load 6 .w1 (at_ 0 2), .store .w16 (at_ 0 4) (lc 1),
   .bin 5 .add .w32 (lc 3) (lc 6), .mov 4 (lc 5),
   .ite (lc 2) [.bin 5 .add .w32 (lc 4) (i32 1000), .mov 4 (lc 5)] [],
   .block "b" [.brIf (lc 2) "b", .mov 4 (i32 7)], .ret [lc 4]]

/-- Accesses behind an always-taken bounds trap whose constant index times `scale` needs more
than 64 bits (`Flow.Addr`: they never execute, but must print as valid C): the folded
offsets wrap modulo 2^64 like `size_t` index arithmetic. -/
def deadIndex : Func := fn "dead_index" [0] [u64]
  [mkLocal 0 "p" .ptr, mkLocal 1 "v" u64, mkLocal 2 "q" .ptr]
  [.trap .outOfBounds 0,
   .load 1 .w64 (atIx 0 (i64 (2 ^ 61)) 8),
   .store .w64 (atIx 0 (.imm .w128 (2 ^ 64 + 3)) 8 16) (lc 1),
   .addr 2 (atIx 0 (i64 (2 ^ 63)) 4),
   .memset (atIx 2 (i64 (2 ^ 62)) 8) 0 8,
   .ret [lc 1]]

def deadStatic : Func := fn "dead" [0] []
  [mkLocal 0 "x" u64, mkLocal 1 "y" u64] [.bin 1 .add .w64 (lc 0) (i64 1)] (export_ := false)

/-- Hand-built Flow functions for `tests/c/progs_harness.c`. -/
def progsModule : Module := {
  funcs := [glAdd, glMul, sumSq, countPairs, revSum, makeArr, recSum, recBump, tableLookup,
            sq, sumSq2, mix, divmod2, useDivmod, boolEqv, isEven, shiftBytes, checkedAdd,
            shlChecked, pick, alwaysTrap, u128Mix, noBackEdge, relaxed, deadIndex, deadStatic]
  imports := [{ name := "host_mix", params := [u64, u32], results := [u64] }]
  datas := [tblSeg, { name := "unused_seg", bytes := #[1, 2, 3] }]
  target := some .c }

/-! ## `#guard` checks -/

def isOk (m : Module) : Bool := match emitC m with | .ok _ => true | .error _ => false

def errOf (m : Module) : String := match emitC m with | .ok _ => "" | .error e => e

def outOf (m : Module) : String := match emitC m with | .ok s => s | .error e => "ERROR " ++ e

def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

def one (f : Func) : Module := { funcs := [f], target := some .c }

-- the generated modules print
#guard isOk opsModule
#guard isOk progsModule

-- the record layout used by `rec_sum` agrees with `Core.Ty.sizeOf` / `fieldOffsets`
open Clever.Core in
#guard
  let d : DataDef := { name := "R", fields := [{ name := "a", ty := .u8 }, { name := "b", ty := .u64 }, { name := "c", ty := .bool },
      { name := "d", ty := .u128 }] }
  fieldOffsets [d] d == [0, 8, 16, 32] && Ty.sizeOf [d] (.record "R") == 48 &&
  Ty.alignOf [d] (.record "R") == 16

-- target check
#guard contains (errOf { opsModule with target := none }) "not legalized"
#guard contains (errOf { opsModule with target := some .wasm }) "not legalized"

-- shapes of the output
#guard contains (outOf progsModule) "uint64_t gl_add(uint64_t v0_a, uint64_t v1_b)"
#guard contains (outOf progsModule) "static uint64_t clv_f9_sq_1(uint64_t v0_x)"
#guard contains (outOf progsModule) "void make_arr(uint8_t *restrict v0_sret, uint64_t v1_seed)"
#guard contains (outOf progsModule) "struct clv_ret_u64_u64 divmod2("
#guard contains (outOf progsModule) "extern uint64_t clv_host_host_mix(uint64_t a0, uint32_t a1) __asm__(CLV_ASM_SYM(\"host_mix\"));"
#guard contains (outOf progsModule) "__builtin_trap(); /* index out of bounds */"
-- a body that may fall off its end (it ends in a loop) gets a trap after it; one whose every
-- path returns or traps (each function of `progsModule`) gets none (`mayFallOff`)
def fallsOff : Func := fn "falls_off" [0] [u64]
  [mkLocal 0 "x" u64, mkLocal 1 "big" bool_]
  [.loop "l" [.bin 1 .ugt .w64 (lc 0) (i64 1), .ite (lc 1) [.ret [lc 0]] [], .br "l"]]
#guard contains (outOf (one fallsOff)) "__builtin_trap(); /* unreachable: fell off the end */"
#guard !contains (outOf progsModule) "fell off the end"
#guard contains (outOf progsModule) "static _Alignas(2) __attribute__((unused)) const uint8_t clv_d0_tbl[32]"
#guard !contains (outOf progsModule) "unused_seg"     -- unreferenced data is not printed
#guard contains (outOf progsModule) "(uint64_t)(((clv_u128)v0_a * v1_b) >> 64)"
#guard contains (outOf progsModule) "(((clv_u128)UINT64_C(0x1000000000) << 64) | UINT64_C(0x5))"
#guard !contains (outOf progsModule) "v2_unused"      -- unreferenced locals are not declared
#guard contains (outOf progsModule) "/* loop l (no back edge) */"
-- constant offsets of dead accesses wrap modulo 2^64 instead of printing literals ≥ 2^64
#guard contains (outOf (one deadIndex)) "v1_v = clv_ld64(v0_p);"
#guard contains (outOf (one deadIndex)) "clv_st64(v0_p + 40u, v1_v);"
#guard !contains (outOf (one deadIndex)) "18446744073709551616"

-- error handling
def badLocal : Func := fn "f" [0] [u64] [mkLocal 0 "a" u64] [.ret [lc 7]]
#guard contains (errOf (one badLocal)) "unknown local 7"

def badWidth : Func := fn "f" [0] [u64] [mkLocal 0 "a" u64, mkLocal 1 "r" u64]
  [.bin 1 .add .w64 (lc 0) (i32 1), .ret [lc 1]]
#guard contains (errOf (one badWidth)) "right operand has type i32, expected i64"

def badMulhi : Func := fn "f" [0] [u128] [mkLocal 0 "a" u128, mkLocal 1 "r" u128]
  [.bin 1 .mulhiU .w128 (lc 0) (lc 0), .ret [lc 1]]
#guard contains (errOf (one badMulhi)) "mulhi_u is not valid at i128"

def badImm : Func := fn "f" [] [.bv .w8] [] [.ret [.imm .w8 256]]
#guard contains (errOf (one badImm)) "immediate 256 does not fit"

def badBr : Func := fn "f" [] [] [] [.block "a" [], .br "a"]
#guard contains (errOf (one badBr)) "not an enclosing"

def dupLabel : Func := fn "f" [] [] [] [.block "a" [], .block "a" []]
#guard contains (errOf (one dupLabel)) "duplicate label a"

def badRet : Func := fn "f" [] [u64] [] [.ret []]
#guard contains (errOf (one badRet)) "ret with 0 values"

def badCall : Func := fn "g" [] [] [] [.call .direct [] "nope" []]
#guard contains (errOf (one badCall)) "unknown function nope"

def badArity : Func := fn "g" [] [u64] [mkLocal 0 "r" u64]
  [.call .direct [0] "gl_add" [i64 1], .ret [lc 0]]
#guard contains (errOf { funcs := [glAdd, badArity], target := some .c }) "with 1 arguments, expected 2"

def badSret : Func := fn "f" [0] [u64] [mkLocal 0 "p" .ptr] [.ret [i64 0]] (sret := true)
#guard contains (errOf (one badSret)) "sret"

#guard contains (errOf (one { glAdd with export_ := some "int" })) "not a usable C identifier"
#guard contains (errOf (one { glAdd with export_ := some "clv_x" })) "not a usable C identifier"
#guard contains (errOf (one { glAdd with export_ := some "v1_x" })) "not a usable C identifier"
#guard contains (errOf (one { glAdd with export_ := some "a-b" })) "not a usable C identifier"
#guard contains (errOf (one { glAdd with export_ := some "size_t" })) "not a usable C identifier"
#guard contains (errOf (one { glAdd with export_ := some "offsetof" })) "not a usable C identifier"
#guard contains (errOf (one { glAdd with export_ := some "SIZE_MAX" })) "not a usable C identifier"
#guard contains (errOf (one { glAdd with export_ := some "_Foo" })) "not a usable C identifier"
#guard contains (errOf (one { glAdd with export_ := some "" })) "not a usable C identifier"
#guard isOk (one { glAdd with export_ := some "gl_add_v2" })
#guard contains (errOf { funcs := [glAdd, { glMul with export_ := some "gl_add" }], target := some .c })
  "duplicate symbol"
#guard contains (errOf { funcs := [{ glAdd with export_ := some "host" }],
                         imports := [{ name := "host", params := [], results := [] }],
                         target := some .c }) "duplicate symbol"

/-! ## Write the C files -/

def writeAll : IO Unit := do
  IO.FS.createDirAll "tests/c/out"
  match emitC opsModule with
  | .ok s => IO.FS.writeFile "tests/c/out/ops.c" s
  | .error e => throw (IO.userError e)
  IO.FS.writeFile "tests/c/out/ops_harness.c" (opsHarness (opTests.map (·.2)))
  match emitC progsModule with
  | .ok s => IO.FS.writeFile "tests/c/out/progs.c" s
  | .error e => throw (IO.userError e)
  let rows := (opTests.map (·.2.rows.length)).foldl (· + ·) 0
  IO.println s!"wrote tests/c/out/(ops.c, ops_harness.c, progs.c): {opTests.length} op functions, {rows} vectors"

#eval writeAll

end Clever.Tests.CBackend
