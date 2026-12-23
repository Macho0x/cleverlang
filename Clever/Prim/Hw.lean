/-!
# Clever.Prim.Hw — hardware intrinsics: the instruction side (SPEC-v1 §8)

An intrinsic **is** its reference implementation, an ordinary Clever function marked
`@hw("name")` in the embedded prelude `Clever/Prelude/hw.clvr`. The interpreter, the Lean
model and both wasm routes compile that body. This file holds what only the C printer
needs: for each intrinsic name, its hardware arms: the feature macro that selects the instructions
and the C statements. The printer emits

```c
static inline R clv_fK_name(params) {   /* always_inline: it takes or returns a Vec */
#if defined(FEATURE) && !defined(CLEVER_NO_HW)
  <hardware arm>
#elif defined(FEATURE2) && !defined(CLEVER_NO_HW)     /* for each further arm */
  <hardware arm>
#else
  <the compiled reference body>
#endif
}
```

"The instruction computes the reference" is assumed; `tests/hw/run.sh` tests it (§8.4) and
`clever trust` lists it once per intrinsic used.

ACLE argument order (Arm C Language Extensions, Crypto intrinsics): `vsha256hq_u32(abcd,
efgh, wk)` returns the new `abcd` and `vsha256h2q_u32(efgh, abcd, wk)` the new `efgh`, both
from the *old* `abcd`. `vsha512hq_u64(d, n, m)` and `vsha512h2q_u64(d, n, m)` are SHA512H /
SHA512H2 `Qd, Qn, Vm.2D` with the accumulator `Qd` first. The SHA-512 two-round lowering is
derived in `docs/spec/SPEC-v1.md` §8.2.

Owner: Vector.
-/

namespace Clever.Prim.Hw

/-- `#include <hdr>`, one of the x86 intrinsic headers, under the condition `cond`. GCC's and
clang's `<xmmintrin.h>`, which every one of them includes, includes `<mm_malloc.h>` and that
`<stdlib.h>`: a libc header Clever's C does not ask for, whose prototypes (`free`, `div`, ...)
clash with host functions and exports of those names, and which a build without a libc does
not have. No generated code uses `_mm_malloc`, so the header is skipped by its include guard. -/
def x86Include (cond hdr : String) : List String :=
  [s!"#if {cond}",
   "#ifndef _MM_MALLOC_H_INCLUDED", "#define _MM_MALLOC_H_INCLUDED 1", "#endif",
   "#ifndef __MM_MALLOC_H", "#define __MM_MALLOC_H", "#endif",
   s!"#include <{hdr}>", "#endif"]

/-- The instructions of a further instruction set (x86 beside Arm). -/
structure Arm where
  /-- The C feature macro that must be defined. -/
  feature : String
  /-- The C functions the arm calls (for the build report). -/
  uses    : List String
  /-- The C statements, as `Intrinsic.body`. -/
  body    : List String → String → List String
  /-- Further feature macros that must also be defined (`aesHardware`'s x86 arm needs both
  `__AES__` and `__PCLMUL__`). -/
  also    : List String := []
  /-- Whether this arm uses AVX intrinsics from `<immintrin.h>`. -/
  usesImmintrin : Bool := false

/-- One intrinsic: its Arm hardware arm, and the arms of other instruction sets. -/
structure Intrinsic where
  name         : String
  /-- The C feature macro (ACLE) that must be defined for the hardware arm. -/
  feature      : String
  /-- The ACLE functions the arm calls (for the build report). -/
  uses         : List String
  /-- Whether the hardware arm requires `<arm_neon.h>`. -/
  usesNeon     : Bool := true
  /-- Whether the hardware arm requires `<arm_acle.h>` (CRC32 intrinsics). -/
  usesAcle     : Bool := false
  /-- Whether an x86 arm requires `<nmmintrin.h>` (the SSE4.2 CRC32 instruction). -/
  usesSse42    : Bool := false
  /-- Whether the C wrapper should be `static inline __attribute__((always_inline))`. -/
  alwaysInline : Bool := true
  /-- The C statements of the hardware arm, given the C names of the parameters (in order)
  and the C result type (`struct clv_ret_…` with fields `r0, r1, …` for a tuple). -/
  body         : List String → String → List String
  /-- The x86 arms, tried after the Arm one. -/
  x86          : List Arm := []
  /-- A build-time query rather than a computation: the arms return what the target has, and
  differ from the reference body by design (§8.2, `aesHardware`). -/
  query        : Bool := false

/-- All arms, in the order they are tried. -/
def Intrinsic.arms (i : Intrinsic) : List Arm :=
  { feature := i.feature, uses := i.uses, body := i.body } :: i.x86

private def u8x16 (x : String) : String := s!"(uint8x16_t){x}"
private def u32x4 (x : String) : String := s!"(uint32x4_t){x}"
private def u64x2 (x : String) : String := s!"(uint64x2_t){x}"
private def m128 (x : String) : String := s!"(__m128i){x}"

/-- `#include <arm_acle.h>` under its feature test (CRC32). -/
def acleInclude : List String :=
  ["#if defined(__ARM_FEATURE_CRC32) && !defined(CLEVER_NO_HW)", "#include <arm_acle.h>", "#endif"]

/-- `#include <nmmintrin.h>` (SSE4.2: the CRC32 instruction, CRC-32C) under its feature test. -/
def nmmInclude : List String :=
  x86Include "defined(__SSE4_2__) && !defined(CLEVER_NO_HW)" "nmmintrin.h"

/-- `#include <wmmintrin.h>` (AES-NI and PCLMULQDQ) under its feature test. -/
def wmmInclude : List String :=
  x86Include "(defined(__AES__) || defined(__PCLMUL__)) && !defined(CLEVER_NO_HW)" "wmmintrin.h"

def sha256Rounds4 : Intrinsic where
  name := "sha256Rounds4"
  feature := "__ARM_FEATURE_SHA2"
  uses := ["vsha256hq_u32", "vsha256h2q_u32"]
  body ps r := match ps with
    | [abcd, efgh, wk] =>
      [s!"  uint32x4_t hw_x = {u32x4 abcd}, hw_y = {u32x4 efgh}, hw_k = {u32x4 wk};",
       s!"  {r} hw_r;",
       "  hw_r.r0 = (clv_v4u32)vsha256hq_u32(hw_x, hw_y, hw_k);",
       "  hw_r.r1 = (clv_v4u32)vsha256h2q_u32(hw_y, hw_x, hw_k);",
       "  return hw_r;"]
    | _ => ["#error \"sha256Rounds4: wrong arity\""]

def sha256Sched4 : Intrinsic where
  name := "sha256Sched4"
  feature := "__ARM_FEATURE_SHA2"
  uses := ["vsha256su0q_u32", "vsha256su1q_u32"]
  body ps _ := match ps with
    | [w0, w1, w2, w3] =>
      [s!"  return (clv_v4u32)vsha256su1q_u32(vsha256su0q_u32({u32x4 w0}, {u32x4 w1}), {u32x4 w2}, {u32x4 w3});"]
    | _ => ["#error \"sha256Sched4: wrong arity\""]

/-- Two rounds, rotating: `(ab, cd, ef, gh)` becomes `(H2, ab, cd + H, ef)` where `H` holds
`(T1 of round t+1, T1 of round t)` and `H2 = (a'', a')` (§8.2). -/
def sha512Rounds2 : Intrinsic where
  name := "sha512Rounds2"
  feature := "__ARM_FEATURE_SHA512"
  uses := ["vsha512hq_u64", "vsha512h2q_u64"]
  body ps r := match ps with
    | [ab, cd, ef, gh, wk] =>
      [s!"  uint64x2_t hw_ab = {u64x2 ab}, hw_cd = {u64x2 cd}, hw_ef = {u64x2 ef}, hw_gh = {u64x2 gh}, hw_k = {u64x2 wk};",
       "  uint64x2_t hw_s = vaddq_u64(vextq_u64(hw_k, hw_k, 1), hw_gh);",
       "  uint64x2_t hw_t = vsha512hq_u64(hw_s, vextq_u64(hw_ef, hw_gh, 1), vextq_u64(hw_cd, hw_ef, 1));",
       s!"  {r} hw_r;",
       "  hw_r.r0 = (clv_v2u64)vsha512h2q_u64(hw_t, hw_cd, hw_ab);",
       s!"  hw_r.r1 = {ab};",
       "  hw_r.r2 = (clv_v2u64)vaddq_u64(hw_cd, hw_t);",
       s!"  hw_r.r3 = {ef};",
       "  return hw_r;"]
    | _ => ["#error \"sha512Rounds2: wrong arity\""]

def sha512Sched2 : Intrinsic where
  name := "sha512Sched2"
  feature := "__ARM_FEATURE_SHA512"
  uses := ["vsha512su0q_u64", "vsha512su1q_u64"]
  body ps _ := match ps with
    | [w0, w1, w4, w5, w7] =>
      [s!"  return (clv_v2u64)vsha512su1q_u64(vsha512su0q_u64({u64x2 w0}, {u64x2 w1}), {u64x2 w7}, vextq_u64({u64x2 w4}, {u64x2 w5}, 1));"]
    | _ => ["#error \"sha512Sched2: wrong arity\""]

/-! ### Keccak-f[1600] on the SHA-3 instructions

Lane (x, y) of the state (index x + 5y) is one `uint64x2_t`: the state in its low half
(`keccakP1600`), or two states in the two halves (`keccakP1600x2`). A round is

* theta: `c[x] = EOR3(EOR3(a[x,0], a[x,1], a[x,2]), a[x,3], a[x,4])`,
  `d[x] = RAX1(c[x-1], c[x+1]) = c[x-1] ^ rotl(c[x+1], 1)`;
* rho and pi: `b[y, 2x+3y] = XAR(a[x,y], d[x], 64 - r[x,y]) = rotl(a[x,y] ^ d[x], r[x,y])`
  (`EOR` for lane (0, 0), whose offset is 0);
* chi: `a[x,y] = BCAX(b[x,y], b[x+2,y], b[x+1,y]) = b[x,y] ^ (~b[x+1,y] & b[x+2,y])`;
* iota: `a[0,0] ^= RC[round]`.

ACLE (Crypto, SHA-3): `veor3q_u64(a, b, c) = a ^ b ^ c`, `vrax1q_u64(a, b) = a ^ rotl(b, 1)`,
`vxarq_u64(a, b, k) = rotr(a ^ b, k)`, `vbcaxq_u64(a, b, c) = a ^ (b & ~c)`. -/

/-- The rho offsets r[x][y] (FIPS 202 Table 2). -/
def keccakRho : Array (Array Nat) :=
  #[#[0, 36, 3, 41, 18], #[1, 44, 10, 45, 2], #[62, 6, 43, 15, 61], #[28, 55, 25, 21, 56],
    #[27, 20, 39, 8, 14]]

/-- The round constants (FIPS 202 §3.2.5). -/
def keccakRC : List String :=
  ["0x0000000000000001", "0x0000000000008082", "0x800000000000808a", "0x8000000080008000",
   "0x000000000000808b", "0x0000000080000001", "0x8000000080008081", "0x8000000000008009",
   "0x000000000000008a", "0x0000000000000088", "0x0000000080008009", "0x000000008000000a",
   "0x000000008000808b", "0x800000000000008b", "0x8000000000008089", "0x8000000000008003",
   "0x8000000000008002", "0x8000000000000080", "0x000000000000800a", "0x800000008000000a",
   "0x8000000080008081", "0x8000000000008080", "0x0000000080000001", "0x8000000080008008"]

/-- The single 24-lane Pi cycle `1 → 10 → 7 → … → 6 → 1` (`dst = y + 5*((2x+3y)%5)`). -/
private def keccakPiCycle : Array Nat :=
  #[1, 10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6]

private structure KeccakOps where
  ty : String
  splat : String → String
  low : String → String
  xor2 : String → String → String
  xor3 : String → String → String → String
  rax1 : String → String → String
  xar : String → String → Nat → String
  chi : String → String → String → String

private def call1 (f x : String) : String := s!"{f}({x})"
private def call2 (f x y : String) : String := s!"{f}({x}, {y})"
private def call3 (f x y z : String) : String := s!"{f}({x}, {y}, {z})"

private def keccakNeon : KeccakOps where
  ty := "uint64x2_t"
  splat := call1 "vdupq_n_u64"
  low := fun x => s!"vgetq_lane_u64({x}, 0)"
  xor2 := call2 "veorq_u64"
  xor3 := call3 "veor3q_u64"
  rax1 := call2 "vrax1q_u64"
  xar := fun x y k => s!"vxarq_u64({x}, {y}, {k})"
  chi := call3 "vbcaxq_u64"

private def keccakAvx512 : KeccakOps where
  ty := "__m128i"
  splat := fun x => s!"_mm_set1_epi64x((long long)({x}))"
  low := fun x => s!"(uint64_t)_mm_cvtsi128_si64({x})"
  xor2 := call2 "_mm_xor_si128"
  xor3 := fun x y z => s!"_mm_ternarylogic_epi64({x}, {y}, {z}, 0x96)"
  rax1 := fun x y => s!"_mm_xor_si128({x}, _mm_rol_epi64({y}, 1))"
  xar := fun x y k => s!"_mm_rol_epi64(_mm_xor_si128({x}, {y}), {64 - k})"
  chi := fun x y z => s!"_mm_ternarylogic_epi64({x}, {z}, {y}, 0xD2)"

private def keccakAvx2 : KeccakOps :=
  let xor := call2 "_mm256_xor_si256"
  let rot (x : String) (k : Nat) :=
    s!"_mm256_or_si256(_mm256_slli_epi64({x}, {k}), _mm256_srli_epi64({x}, {64-k}))"
  { ty := "__m256i"
    splat := fun x => s!"_mm256_set1_epi64x((long long)({x}))"
    low := fun x => s!"(uint64_t)_mm256_extract_epi64({x}, 0)"
    xor2 := xor
    xor3 := fun x y z => xor (xor x y) z
    rax1 := fun x y => xor x (rot y 1)
    xar := fun x y k => rot (xor x y) (64 - k)
    chi := fun x y z => xor x (call2 "_mm256_andnot_si256" z y) }

private def rorx (x : String) (k : Nat) : String :=
  s!"(__extension__ (\{ uint64_t hw_rot; __asm__(\"rorxq ${k}, %1, %0\" : \"=r\"(hw_rot) : \"r\"({x})); hw_rot; }))"

private def keccakBmi : KeccakOps where
  ty := "uint64_t"
  splat := id
  low := id
  xor2 := fun x y => s!"(({x}) ^ ({y}))"
  xor3 := fun x y z => s!"(({x}) ^ ({y}) ^ ({z}))"
  rax1 := fun x y => s!"({x} ^ {rorx y 63})"
  xar := fun x y k => rorx s!"({x} ^ {y})" k
  chi := fun x y z => s!"({x} ^ _andn_u64({z}, {y}))"

private def keccakAvx512Arm (body : KeccakOps → List String → List String) : Arm :=
  { feature := "__AVX512F__", also := ["__AVX512VL__", "__x86_64__"], usesImmintrin := true,
    uses := ["_mm_ternarylogic_epi64", "_mm_rol_epi64"],
    body := fun ps _ => body keccakAvx512 ps }

private def keccakX86Arms (body : KeccakOps → List String → List String) : List Arm :=
  [keccakAvx512Arm body,
   { feature := "__BMI__", also := ["__BMI2__", "__x86_64__"], usesImmintrin := true,
     uses := ["_andn_u64", "rorx"], body := fun ps _ => body keccakBmi ps }]

/-- In-place per-row Chi on `hw_a0 .. hw_a24` (at most 27 live words). -/
private def keccakChiInPlace (ops : KeccakOps) (indent : String) : List String := Id.run do
  let a (i : Nat) := s!"hw_a{i}"
  let mut out : Array String := #[]
  for y in [0:5] do
    let b := 5 * y
    out := out.push s!"{indent}\{ {ops.ty} hw_t0 = {a b}, hw_t1 = {a (b+1)};"
    out := out.push s!"{indent}  {a b} = {ops.chi "hw_t0" (a (b+2)) "hw_t1"};"
    out := out.push s!"{indent}  {a (b+1)} = {ops.chi "hw_t1" (a (b+3)) (a (b+2))};"
    out := out.push s!"{indent}  {a (b+2)} = {ops.chi (a (b+2)) (a (b+4)) (a (b+3))};"
    out := out.push s!"{indent}  {a (b+3)} = {ops.chi (a (b+3)) "hw_t0" (a (b+4))};"
    out := out.push s!"{indent}  {a (b+4)} = {ops.chi (a (b+4)) "hw_t1" "hw_t0"}; }"
  return out.toList

private def keccakTheta (ops : KeccakOps) (a : Nat → String) (x : Nat) : String :=
  ops.xor3 (ops.xor3 (a x) (a (x+5)) (a (x+10))) (a (x+15)) (a (x+20))

/-- Rounds `lo .. hi - 1` on `hw_a0 .. hw_a24`, walking the 24-lane Pi cycle in reverse
in-place so peak live SIMD vectors stay at 31. -/
private def keccakRoundsRange (ops : KeccakOps) (lo hi : Nat) : List String := Id.run do
  let a (i : Nat) := s!"hw_a{i}"
  let parity (i : Nat) := s!"hw_c{i}"
  let theta (i : Nat) := s!"hw_d{i}"
  let mut out : Array String := #[
    s!"  static const uint64_t hw_rc[24] = \{{", ".intercalate keccakRC}};",
    s!"  for (int hw_r = {lo}; hw_r < {hi}; hw_r++) \{"]
  for x in [0:5] do
    out := out.push s!"    {ops.ty} {parity x} = {keccakTheta ops a x};"
  for x in [0:5] do
    out := out.push s!"    {ops.ty} {theta x} = {ops.rax1 (parity ((x+4)%5)) (parity ((x+1)%5))};"
  out := out.push s!"    hw_a0 = {ops.xor2 "hw_a0" (theta 0)};"
  let moved (src : Nat) := ops.xar (a src) (theta (src % 5)) (64 - keccakRho[src % 5]![src / 5]!)
  out := out.push s!"    {ops.ty} hw_t = {moved keccakPiCycle[0]!};"
  -- Walk the cycle in reverse: dst = cycle[k], src = cycle[k-1] (wrapping k=0 from cycle[23]).
  for step in [0:23] do
    let dst := keccakPiCycle[(24 - step) % 24]!
    let src := keccakPiCycle[(23 - step) % 24]!
    out := out.push s!"    {a dst} = {moved src};"
  out := out.push s!"    {a keccakPiCycle[1]!} = hw_t;"
  out := out ++ keccakChiInPlace ops "    "
  out := out.push s!"    hw_a0 = {ops.xor2 "hw_a0" (ops.splat "hw_rc[hw_r]")};"
  out := out.push "  }"
  return out.toList

/-- Round 0 for a partially initialized state. It skips loads and XORs on zero lanes. -/
private def keccakShortRound0 (ops : KeccakOps) (nonzero : List Nat) : List String := Id.run do
  let input (i : Nat) := s!"hw_i{i}"
  let mut out : Array String := #[s!"  {ops.ty} hw_z = {ops.splat "0"};"]
  for x in [0:5] do
    let col := ([0, 1, 2, 3, 4].map (fun y => x + 5 * y)).filter (nonzero.contains ·)
    let expr := match col with
      | [] => "hw_z"
      | [i] => input i
      | [i, j] => ops.xor2 (input i) (input j)
      | i :: j :: k :: rest =>
        rest.foldl (fun acc m => ops.xor2 acc (input m)) (ops.xor3 (input i) (input j) (input k))
    out := out.push s!"  {ops.ty} hw_c{x} = {expr};"
  for x in [0:5] do
    out := out.push s!"  {ops.ty} hw_d{x} = {ops.rax1 s!"hw_c{(x+4)%5}" s!"hw_c{(x+1)%5}"};"
  let mut lanes : Array String := Array.replicate 25 ""
  for x in [0:5] do
    for y in [0:5] do
      let idx := x + 5 * y
      let r := keccakRho[x]![y]!
      let dst := y + 5 * ((2 * x + 3 * y) % 5)
      let theta := s!"hw_d{x}"
      let i := if nonzero.contains idx then input idx else "hw_z"
      let e := if r == 0 then
          if nonzero.contains idx then ops.xor2 i theta else theta
        else ops.xar i theta (64 - r)
      lanes := lanes.set! dst s!"  {ops.ty} hw_a{dst} = {e};"
  out := out ++ lanes
  out := out ++ keccakChiInPlace ops "  "
  out := out.push s!"  hw_a0 = {ops.xor2 "hw_a0" (ops.splat "0x0000000000000001ULL")};"
  return out.toList

/-- Round 23 for a short digest. It computes the first four words of row zero. -/
private def keccakFinalRow0 (ops : KeccakOps) : List String := Id.run do
  let a (i : Nat) := s!"hw_a{i}"
  let row (i : Nat) := s!"hw_r{i}"
  let mut out : Array String := #[]
  for x in [0:5] do
    out := out.push s!"  {ops.ty} hw_f{x} = {keccakTheta ops a x};"
  for x in [0:5] do
    out := out.push s!"  {ops.ty} hw_g{x} = {ops.rax1 s!"hw_f{(x+4)%5}" s!"hw_f{(x+1)%5}"};"
  for x in [0:5] do
    let theta := s!"hw_g{x}"
    let rho := if x == 0 then ops.xor2 (a 0) theta
      else ops.xar (a (6*x)) theta (64 - keccakRho[x]![x]!)
    out := out.push s!"  {ops.ty} {row x} = {rho};"
  for x in [0:4] do
    let chi := ops.chi (row x) (row ((x+2)%5)) (row ((x+1)%5))
    let v := if x == 0 then ops.xor2 chi (ops.splat "0x8000000080008008ULL") else chi
    out := out.push s!"  {a x} = {v};"
  return out.toList

private def keccakNeonUses : List String := ["veor3q_u64", "vrax1q_u64", "vxarq_u64", "vbcaxq_u64"]

private def keccakSingle (ops : KeccakOps) : List String → List String
  | [s] =>
    (List.range 25).map (fun i => s!"  {ops.ty} hw_a{i} = {ops.splat s!"clv_ld64({s} + {8*i})"};") ++
    keccakRoundsRange ops 0 24 ++
    (List.range 25).map (fun i => s!"  clv_st64({s} + {8*i}, {ops.low s!"hw_a{i}"});")
  | _ => ["#error \"keccakP1600: wrong arity\""]

def keccakP1600 : Intrinsic where
  name := "keccakP1600"
  feature := "__ARM_FEATURE_SHA3"
  uses := keccakNeonUses
  alwaysInline := false
  body ps _ := keccakSingle keccakNeon ps
  x86 := keccakX86Arms keccakSingle

private def keccakPair (ops : KeccakOps) (load : String → String → String) (high : String → String)
    : List String → List String
  | [s0, s1] =>
    (List.range 25).map (fun i =>
      s!"  {ops.ty} hw_a{i} = {load s!"clv_ld64({s0} + {8*i})" s!"clv_ld64({s1} + {8*i})"};") ++
    keccakRoundsRange ops 0 24 ++
    (List.range 25).flatMap (fun i =>
      [s!"  clv_st64({s0} + {8*i}, {ops.low s!"hw_a{i}"});",
       s!"  clv_st64({s1} + {8*i}, {high s!"hw_a{i}"});"])
  | _ => ["#error \"keccakP1600x2: wrong arity\""]

def keccakP1600x2 : Intrinsic where
  name := "keccakP1600x2"
  feature := "__ARM_FEATURE_SHA3"
  uses := keccakNeonUses
  alwaysInline := false
  body ps _ := keccakPair keccakNeon
    (fun x y => s!"vcombine_u64(vcreate_u64({x}), vcreate_u64({y}))")
    (fun x => s!"vgetq_lane_u64({x}, 1)") ps
  x86 := [keccakAvx512Arm fun ops =>
    keccakPair ops (fun x y => s!"_mm_set_epi64x((long long)({y}), (long long)({x}))")
      (fun x => s!"(uint64_t)_mm_extract_epi64({x}, 1)")]

/-- The interleaved buffer holds four words per Keccak lane. Loads and stores allow
unaligned buffers, as for the scalar and two-state entry points. -/
private def keccakQuadAvx2 : List String → List String
  | [s] =>
    (List.range 25).map (fun i =>
      s!"  __m256i hw_a{i} = _mm256_loadu_si256((const __m256i_u *)({s} + {32*i}));") ++
    keccakRoundsRange keccakAvx2 0 24 ++
    (List.range 25).map (fun i =>
      s!"  _mm256_storeu_si256((__m256i_u *)({s} + {32*i}), hw_a{i});")
  | _ => ["#error \"keccakP1600x4: wrong arity\""]

/-- Keep lane i in YMM i across rounds. GCC can spill the intrinsic round despite the
EVEX register file. This schedule reserves YMM25..29 for column parities, YMM30 for
the first rotated parity, and YMM31 for the carry around the Pi cycle. Chi reuses
two of the dead parity registers for the first two original words of each row. -/
private def keccakQuadAvx512 (state : String) : List String := Id.run do
  let reg (i : Nat) := s!"%%ymm{i}"
  let ins (op : String) (args : List String) := op ++ " " ++ ", ".intercalate args
  let xor (a b d : Nat) := ins "vpxorq" [reg a, reg b, reg d]
  let rot (k src dst : Nat) := ins "vprolq" [s!"${k}", reg src, reg dst]
  let tern (lut : String) (a b d : Nat) := ins "vpternlogq" [lut, reg a, reg b, reg d]
  let mov (a d : Nat) := ins "vmovdqa64" [reg a, reg d]
  let mem (i : Nat) := s!"{32*i}(%[state])"
  let theta (x : Nat) := 26 + x
  let mut code := (List.range 25).map fun i => ins "vmovdqu64" [mem i, reg i]
  code := code ++ [".p2align 5", "1:"]
  for x in [0:5] do
    code := code ++ [xor (x+5) x (25+x)]
  for x in [0:5] do
    code := code ++ [tern "$0x96" (x+15) (x+10) (25+x)]
  for x in [0:5] do
    code := code ++ [xor (x+20) (25+x) (25+x)]
  -- This order allows each parity register to be reused after its last read.
  for x in [4, 2, 0, 3, 1] do
    code := code ++ [rot 1 (25+(x+1)%5) (theta x), xor (25+(x+4)%5) (theta x) (theta x)]
  code := code ++ [xor (theta 0) 0 0]
  let rhoPi (src dst : Nat) := [xor (theta (src%5)) src dst, rot keccakRho[src%5]![src/5]! dst dst]
  code := code ++ rhoPi keccakPiCycle[0]! 31
  for step in [0:23] do
    code := code ++ rhoPi keccakPiCycle[(23-step)%24]! keccakPiCycle[(24-step)%24]!
  code := code ++ [mov 31 keccakPiCycle[1]!]
  for y in [0:5] do
    let lane (x : Nat) := 5*y + x
    code := code ++ [mov (lane 0) 25, mov (lane 1) 26]
    for x in [0:5] do
      let original (j : Nat) := if j < x then 25+j else lane j
      code := code ++ [tern "$0xD2" (original ((x+2)%5)) (original ((x+1)%5)) (lane x)]
  code := code ++ ["vpxorq (%[rc])%{1to4%}, %%ymm0, %%ymm0",
    "addq $8, %[rc]", "cmpq %[end], %[rc]", "jne 1b"]
  code := code ++ (List.range 25).map (fun i => ins "vmovdqu64" [reg i, mem i])
  let clobbers := ", ".intercalate ((List.range 32).map fun i => s!"\"ymm{i}\"")
  return [s!"  static const uint64_t hw_rc[24] = \{{", ".intercalate keccakRC}};",
    "  const uint64_t *hw_r = hw_rc;",
    "  __asm__ volatile("] ++
    code.map (fun line => s!"    \"{line}\\n\\t\"") ++
    ["    : [rc] \"+&r\"(hw_r)",
     s!"    : [state] \"r\"({state}), [end] \"r\"(hw_rc + 24)",
     s!"    : \"cc\", \"memory\", {clobbers});"]

private def keccakQuadNeon : List String → List String
  | [s] => [0, 16].flatMap fun offset =>
    let ptr (i : Nat) := s!"{s} + {32*i + offset}"
    ["  {"] ++
    (List.range 25).map (fun i =>
      s!"  uint64x2_t hw_a{i}; __builtin_memcpy(&hw_a{i}, {ptr i}, 16);") ++
    keccakRoundsRange keccakNeon 0 24 ++
    (List.range 25).map (fun i => s!"  __builtin_memcpy({ptr i}, &hw_a{i}, 16);") ++
    ["  }"]
  | _ => ["#error \"keccakP1600x4: wrong arity\""]

def keccakP1600x4 : Intrinsic where
  name := "keccakP1600x4"
  feature := "__ARM_FEATURE_SHA3"
  uses := keccakNeonUses
  alwaysInline := false
  body ps _ := keccakQuadNeon ps
  x86 :=
    [{ feature := "__AVX512F__", also := ["__AVX512VL__", "__x86_64__"], usesImmintrin := true,
       uses := ["vpternlogq", "vprolq"],
       body := fun ps _ => match ps with
         | [s] => keccakQuadAvx512 s
         | _ => ["#error \"keccakP1600x4: wrong arity\""] },
     { feature := "__AVX2__", also := ["__x86_64__"], usesImmintrin := true,
       uses := ["_mm256_xor_si256", "_mm256_slli_epi64", "_mm256_srli_epi64", "_mm256_andnot_si256"],
       body := fun ps _ => keccakQuadAvx2 ps }]

private def keccakShort (words : Nat) (ops : KeccakOps) : List String → List String
  | [src, out] =>
    (List.range words).map (fun i => s!"  {ops.ty} hw_i{i} = {ops.splat s!"clv_ld64({src} + {8*i})"};") ++
    [s!"  {ops.ty} hw_i{words} = {ops.splat "1ULL"};",
     s!"  {ops.ty} hw_i16 = {ops.splat "0x8000000000000000ULL"};"] ++
    keccakShortRound0 ops (List.range (words + 1) ++ [16]) ++
    keccakRoundsRange ops 1 23 ++
    keccakFinalRow0 ops ++
    (List.range 4).map (fun i => s!"  clv_st64({out} + {8*i}, {ops.low s!"hw_a{i}"});")
  | _ => [s!"#error \"keccak256_{8*words}: wrong arity\""]

def keccak256_32 : Intrinsic where
  name := "keccak256_32"
  feature := "__ARM_FEATURE_SHA3"
  uses := keccakNeonUses
  alwaysInline := false
  body ps _ := keccakShort 4 keccakNeon ps
  x86 := keccakX86Arms (keccakShort 4)

def keccak256_64 : Intrinsic where
  name := "keccak256_64"
  feature := "__ARM_FEATURE_SHA3"
  uses := keccakNeonUses
  alwaysInline := false
  body ps _ := keccakShort 8 keccakNeon ps
  x86 := keccakX86Arms (keccakShort 8)

/-- The carry-less product of the low lanes: PMULL `Vd.1Q, Vn.1D, Vm.1D`, whose 128-bit result
is the low 64 bits in lane 0 and the high in lane 1. ACLE: `vmull_p64(poly64_t, poly64_t)`
returns a `poly128_t`; the AES feature macro covers PMULL on 64-bit elements. -/
def clmulLo : Intrinsic where
  name := "clmulLo"
  feature := "__ARM_FEATURE_AES"
  uses := ["vmull_p64"]
  body ps _ := match ps with
    | [a, b] =>
      [s!"  return (clv_v2u64)vreinterpretq_u64_p128(vmull_p64((poly64_t)vgetq_lane_u64({u64x2 a}, 0), (poly64_t)vgetq_lane_u64({u64x2 b}, 0)));"]
    | _ => ["#error \"clmulLo: wrong arity\""]
  x86 := [{ feature := "__PCLMUL__", uses := ["_mm_clmulepi64_si128"], body := fun ps _ => match ps with
    | [a, b] => [s!"  return (clv_v2u64)_mm_clmulepi64_si128({m128 a}, {m128 b}, 0x00);"]
    | _ => ["#error \"clmulLo: wrong arity\""] }]

/-- The carry-less product of the high lanes: PMULL2 `Vd.1Q, Vn.2D, Vm.2D`. ACLE:
`vmull_high_p64(poly64x2_t, poly64x2_t)` returns a `poly128_t`. -/
def clmulHi : Intrinsic where
  name := "clmulHi"
  feature := "__ARM_FEATURE_AES"
  uses := ["vmull_high_p64"]
  body ps _ := match ps with
    | [a, b] =>
      [s!"  return (clv_v2u64)vreinterpretq_u64_p128(vmull_high_p64(vreinterpretq_p64_u64({u64x2 a}), vreinterpretq_p64_u64({u64x2 b})));"]
    | _ => ["#error \"clmulHi: wrong arity\""]
  x86 := [{ feature := "__PCLMUL__", uses := ["_mm_clmulepi64_si128"], body := fun ps _ => match ps with
    | [a, b] => [s!"  return (clv_v2u64)_mm_clmulepi64_si128({m128 a}, {m128 b}, 0x11);"]
    | _ => ["#error \"clmulHi: wrong arity\""] }]

/-- IEEE 802.3 CRC-32 byte step: CRC32B (`__crc32b`). -/
def crc32u8 : Intrinsic where
  name := "crc32u8"
  feature := "__ARM_FEATURE_CRC32"
  uses := ["__crc32b"]
  usesNeon := false
  usesAcle := true
  body ps _ := match ps with
    | [crc, data] => [s!"  return __crc32b({crc}, {data});"]
    | _ => ["#error \"crc32u8: wrong arity\""]

/-- IEEE 802.3 CRC-32 32-bit word step: CRC32W (`__crc32w`). -/
def crc32u32 : Intrinsic where
  name := "crc32u32"
  feature := "__ARM_FEATURE_CRC32"
  uses := ["__crc32w"]
  usesNeon := false
  usesAcle := true
  body ps _ := match ps with
    | [crc, data] => [s!"  return __crc32w({crc}, {data});"]
    | _ => ["#error \"crc32u32: wrong arity\""]

/-- IEEE 802.3 CRC-32 64-bit word step: CRC32X (`__crc32d`). -/
def crc32u64 : Intrinsic where
  name := "crc32u64"
  feature := "__ARM_FEATURE_CRC32"
  uses := ["__crc32d"]
  usesNeon := false
  usesAcle := true
  body ps _ := match ps with
    | [crc, data] => [s!"  return __crc32d({crc}, {data});"]
    | _ => ["#error \"crc32u64: wrong arity\""]

/-- Castagnoli CRC-32C byte step: CRC32CB (`__crc32cb`); x86 SSE4.2 `_mm_crc32_u8`. -/
def crc32cu8 : Intrinsic where
  name := "crc32cu8"
  feature := "__ARM_FEATURE_CRC32"
  uses := ["__crc32cb"]
  usesNeon := false
  usesAcle := true
  usesSse42 := true
  body ps _ := match ps with
    | [crc, data] => [s!"  return __crc32cb({crc}, {data});"]
    | _ => ["#error \"crc32cu8: wrong arity\""]
  x86 := [{ feature := "__SSE4_2__", uses := ["_mm_crc32_u8"], body := fun ps _ => match ps with
    | [crc, data] => [s!"  return _mm_crc32_u8({crc}, {data});"]
    | _ => ["#error \"crc32cu8: wrong arity\""] }]

/-- Castagnoli CRC-32C 32-bit word step: CRC32CW (`__crc32cw`); x86 SSE4.2 `_mm_crc32_u32`. -/
def crc32cu32 : Intrinsic where
  name := "crc32cu32"
  feature := "__ARM_FEATURE_CRC32"
  uses := ["__crc32cw"]
  usesNeon := false
  usesAcle := true
  usesSse42 := true
  body ps _ := match ps with
    | [crc, data] => [s!"  return __crc32cw({crc}, {data});"]
    | _ => ["#error \"crc32cu32: wrong arity\""]
  x86 := [{ feature := "__SSE4_2__", uses := ["_mm_crc32_u32"], body := fun ps _ => match ps with
    | [crc, data] => [s!"  return _mm_crc32_u32({crc}, {data});"]
    | _ => ["#error \"crc32cu32: wrong arity\""] }]

/-- Castagnoli CRC-32C 64-bit word step: CRC32CX (`__crc32cd`); x86 SSE4.2 `_mm_crc32_u64`
on x86-64, two `_mm_crc32_u32` (low word first) on 32-bit x86. -/
def crc32cu64 : Intrinsic where
  name := "crc32cu64"
  feature := "__ARM_FEATURE_CRC32"
  uses := ["__crc32cd"]
  usesNeon := false
  usesAcle := true
  usesSse42 := true
  body ps _ := match ps with
    | [crc, data] => [s!"  return __crc32cd({crc}, {data});"]
    | _ => ["#error \"crc32cu64: wrong arity\""]
  x86 := [{ feature := "__SSE4_2__", uses := ["_mm_crc32_u64"], body := fun ps _ => match ps with
    | [crc, data] =>
      ["#if defined(__x86_64__)",
       s!"  return (uint32_t)_mm_crc32_u64({crc}, {data});",
       "#else",
       s!"  return _mm_crc32_u32(_mm_crc32_u32({crc}, (uint32_t){data}), (uint32_t)({data} >> 32));",
       "#endif"]
    | _ => ["#error \"crc32cu64: wrong arity\""] }]

/-- Unsigned 8-bit 4-way dot product accumulating into 4xU32: UDOT (`vdotq_u32`). -/
def udotU8 : Intrinsic where
  name := "udotU8"
  feature := "__ARM_FEATURE_DOTPROD"
  uses := ["vdotq_u32"]
  body ps _ := match ps with
    | [acc, a, b] =>
      [s!"  return (clv_v4u32)vdotq_u32({u32x4 acc}, {u8x16 a}, {u8x16 b});"]
    | _ => ["#error \"udotU8: wrong arity\""]

/-! ### AES rounds

The round key is added last, as AESENC does. AESE adds its key first, so the Arm arm passes it
a zero key and adds the round key with EOR; LLVM folds `AESE(x ^ k, 0)` into `AESE(x, k)`, so
in a run of rounds every EOR but the last disappears into the next AESE, and AESE/AESMC stay
the adjacent pairs the cores fuse (`tests/asm/aes_ctr.toml`). ACLE: `vaeseq_u8(s, k)` is
`SubBytes(ShiftRows(s ^ k))`, `vaesdq_u8(s, k)` is `InvSubBytes(InvShiftRows(s ^ k))`,
`vaesmcq_u8` and `vaesimcq_u8` are MixColumns and InvMixColumns. -/

/-- The C expressions of one round: Arm and x86. -/
private def aesRound (dec last : Bool) : (String → String → String) × (String → String → String) :=
  let sub (s : String) := s!"{if dec then "vaesdq_u8" else "vaeseq_u8"}({u8x16 s}, vdupq_n_u8(0))"
  let mix (e : String) := if last then e else s!"{if dec then "vaesimcq_u8" else "vaesmcq_u8"}({e})"
  let x := s!"_mm_aes{if dec then "dec" else "enc"}{if last then "last" else ""}_si128"
  (fun s k => s!"(clv_v16u8)veorq_u8({mix (sub s)}, {u8x16 k})",
   fun s k => s!"(clv_v16u8){x}({m128 s}, {m128 k})")

private def aesUses (dec last : Bool) : List String × List String :=
  ((if dec then ["vaesdq_u8"] else ["vaeseq_u8"]) ++
     (if last then [] else if dec then ["vaesimcq_u8"] else ["vaesmcq_u8"]),
   [s!"_mm_aes{if dec then "dec" else "enc"}{if last then "last" else ""}_si128"])

/-- One block, one round. -/
private def aes1 (name : String) (dec last : Bool) : Intrinsic where
  name
  feature := "__ARM_FEATURE_AES"
  uses := (aesUses dec last).1
  body := emit (aesRound dec last).1
  x86 := [{ feature := "__AES__", uses := (aesUses dec last).2, body := emit (aesRound dec last).2 }]
where emit (e : String → String → String) (ps : List String) (_ : String) : List String :=
  match ps with
  | [s, k] => [s!"  return {e s k};"]
  | _ => [s!"#error \"{name}: wrong arity\""]

/-- Four blocks, one round under one key. -/
private def aes4 (name : String) (last : Bool) : Intrinsic where
  name
  feature := "__ARM_FEATURE_AES"
  uses := (aesUses false last).1
  body := emit (aesRound false last).1
  x86 := [{ feature := "__AES__", uses := (aesUses false last).2, body := emit (aesRound false last).2 }]
where emit (e : String → String → String) (ps : List String) (r : String) : List String :=
  match ps with
  | [s0, s1, s2, s3, k] =>
    [s!"  {r} hw_r;"] ++
    ([s0, s1, s2, s3].zipIdx.map fun (s, j) => s!"  hw_r.r{j} = {e s k};") ++ ["  return hw_r;"]
  | _ => [s!"#error \"{name}: wrong arity\""]

def aesEncRound := aes1 "aesEncRound" false false
def aesEncLastRound := aes1 "aesEncLastRound" false true
def aesDecRound := aes1 "aesDecRound" true false
def aesDecLastRound := aes1 "aesDecLastRound" true true
def aesEncRound4 := aes4 "aesEncRound4" false
def aesEncLastRound4 := aes4 "aesEncLastRound4" true

def aesInvMixColumns : Intrinsic where
  name := "aesInvMixColumns"
  feature := "__ARM_FEATURE_AES"
  uses := ["vaesimcq_u8"]
  body ps _ := match ps with
    | [s] => [s!"  return (clv_v16u8)vaesimcq_u8({u8x16 s});"]
    | _ => ["#error \"aesInvMixColumns: wrong arity\""]
  x86 := [{ feature := "__AES__", uses := ["_mm_aesimc_si128"], body := fun ps _ => match ps with
    | [s] => [s!"  return (clv_v16u8)_mm_aesimc_si128({m128 s});"]
    | _ => ["#error \"aesInvMixColumns: wrong arity\""] }]

/-- The last round with a zero key on four copies of the word: ShiftRows permutes equal
columns into themselves, so each column is SubWord of the word. -/
def aesSubWord : Intrinsic where
  name := "aesSubWord"
  feature := "__ARM_FEATURE_AES"
  uses := ["vaeseq_u8"]
  body ps _ := match ps with
    | [w] => [s!"  return vgetq_lane_u32(vreinterpretq_u32_u8(vaeseq_u8(vreinterpretq_u8_u32(vdupq_n_u32({w})), vdupq_n_u8(0))), 0);"]
    | _ => ["#error \"aesSubWord: wrong arity\""]
  x86 := [{ feature := "__AES__", uses := ["_mm_aesenclast_si128"], body := fun ps _ => match ps with
    | [w] => [s!"  return (uint32_t)_mm_cvtsi128_si32(_mm_aesenclast_si128(_mm_set1_epi32((int){w}), _mm_setzero_si128()));"]
    | _ => ["#error \"aesSubWord: wrong arity\""] }]

/-! ### Queries

`aesHardware()` is not a computation but a question about the build: does AES-GCM run on the
AES and carry-less multiply instructions? Its reference body returns `false`, which is what the
interpreter, the Lean model, both wasm routes and `-DCLEVER_NO_HW` run; its arms return `true`
where the AES intrinsics and `clmulLo`/`clmulHi` all take their instructions. A program uses
it to choose between equally correct paths (TLS 1.3 prefers ChaCha20-Poly1305 over AES-GCM
when AES runs on the constant-time reference, which is far slower). -/

def aesHardware : Intrinsic where
  name := "aesHardware"
  feature := "__ARM_FEATURE_AES"
  uses := []
  usesNeon := false
  query := true
  body ps _ := match ps with
    | [] => ["  return true;"]
    | _ => ["#error \"aesHardware: wrong arity\""]
  x86 := [{ feature := "__AES__", also := ["__PCLMUL__"], uses := [], body := fun ps _ => match ps with
    | [] => ["  return true;"]
    | _ => ["#error \"aesHardware: wrong arity\""] }]

def table : List Intrinsic :=
  [sha256Rounds4, sha256Sched4, sha512Rounds2, sha512Sched2, keccakP1600, keccakP1600x2,
   keccakP1600x4, keccak256_32, keccak256_64,
   clmulLo, clmulHi, aesEncRound, aesEncLastRound, aesDecRound, aesDecLastRound,
   aesInvMixColumns, aesSubWord, aesEncRound4, aesEncLastRound4,
   crc32u8, crc32u32, crc32u64, crc32cu8, crc32cu32, crc32cu64, udotU8, aesHardware]

def find? (name : String) : Option Intrinsic := table.find? (·.name == name)

/-- The condition of a hardware arm. `-DCLEVER_NO_HW` selects the reference body, which is
how the two are tested against each other. -/
def Arm.cond (a : Arm) : String :=
  " && ".intercalate ((a.feature :: a.also).map fun m => s!"defined({m})") ++ " && !defined(CLEVER_NO_HW)"

/-- The feature macros of an arm, for messages: `__AES__ and __PCLMUL__`. -/
def Arm.features (a : Arm) : String := " and ".intercalate (a.feature :: a.also)

/-- `#if arm 1 / #elif arm 2 / .. / #else otherwise / #endif`. -/
def selectArm (i : Intrinsic) (arm : Arm → List String) (otherwise : List String) : List String :=
  (i.arms.zipIdx.flatMap fun (a, k) => s!"{if k == 0 then "#if" else "#elif"} {a.cond}" :: arm a) ++
  ["#else"] ++ otherwise ++ ["#endif"]

/-! ### Selection at run time (§8.6)

A C build without the feature macros (a release build for `linux-arm64` or `linux-x86_64`, which
names no CPU) would take every reference body. For the AES rounds and the carry-less multiply
(and `aesHardware`) the C backend instead prints two versions of the code that reaches them:
the functions as always, and a copy of each, `f$hw`, compiled for the instructions with a
`target` attribute (`CLV_HW_TARGET_AES`). The first function on the way up that C does not
inline (`gcmSeal`, say) becomes a dispatcher that tests `clv_hw_aes()` once and calls `f$hw` or
`f$ref` (`Backend.C.hwDispatch`). The test is a load and a branch on a per-unit cache of one
probe of the CPU (`cpuid` leaf 1 on x86-64, `getauxval(AT_HWCAP)` on Linux AArch64; every
Apple arm64 CPU has AES and PMULL), so it depends on the CPU alone, never on data.

The same C still serves every build: with the feature macros (`-mcpu=native`, macOS arm64)
`CLV_HW_RT_AES` is not defined, `clv_hw_aes()` is `0` and the dispatcher always calls `f$ref`,
which is the code of before; `-DCLEVER_NO_HW` forces the reference bodies as before;
`-DCLEVER_HW_DETECT=0` or `=1` replaces the probe's answer (tests: both copies on one CPU).
`--freestanding` and wasm get none of this. -/

/-- The intrinsics chosen at run time: one group, the instructions AES-GCM needs. -/
def rtNames : List String :=
  ["clmulLo", "clmulHi", "aesEncRound", "aesEncLastRound", "aesDecRound", "aesDecLastRound",
   "aesInvMixColumns", "aesSubWord", "aesEncRound4", "aesEncLastRound4", "aesHardware"]

def rtMember (n : String) : Bool := rtNames.contains n

/-- The Flow function that answers whether the CPU has the group (`bv 8`, 0 or 1): its
reference body returns 0; the C printer prints `clv_hw_aes()`. -/
def rtPredName : String := "clv$hw$aes"

/-- The attribute of every `$hw` copy. -/
def rtTarget : String := "CLV_HW_TARGET_AES"

/-- File-level lines of a unit with `$hw` copies, before the includes and the report: whether
the group is chosen at run time, the target attribute, and the probe. -/
def rtPrelude : List String := [
  "/* AES and carry-less multiply chosen at run time (SPEC-v1 §8.6): where the build names no",
  "   CPU with them, the code that reaches them is printed twice and `clv_hw_aes()` picks the",
  "   copy compiled for the instructions or the reference, once per call of the dispatcher.",
  "   -DCLEVER_NO_HW forces the reference; -DCLEVER_HW_DETECT=0|1 replaces the probe. */",
  "#if !defined(CLEVER_NO_HW) && !defined(__ARM_FEATURE_AES) && !(defined(__AES__) && defined(__PCLMUL__)) && \\",
  "    (defined(__clang__) || defined(__GNUC__)) && \\",
  "    (defined(__x86_64__) || (defined(__aarch64__) && (defined(__linux__) || defined(__APPLE__))))",
  "#define CLV_HW_RT_AES 1",
  "#endif",
  "#if defined(CLV_HW_RT_AES) && defined(__x86_64__)",
  "#include <wmmintrin.h>",
  "#include <cpuid.h>",
  "#define CLV_HW_TARGET_AES __attribute__((target(\"aes,pclmul\")))",
  "#elif defined(CLV_HW_RT_AES)",
  "#include <arm_neon.h>",
  "#if defined(__linux__)",
  "#include <sys/auxv.h>",
  "#endif",
  "#if defined(__clang__)",
  "#define CLV_HW_TARGET_AES __attribute__((target(\"aes\")))",
  "#else",
  "#define CLV_HW_TARGET_AES __attribute__((target(\"+crypto\")))",
  "#endif",
  "#else",
  "#define CLV_HW_TARGET_AES",
  "#endif",
  "#if defined(CLV_HW_RT_AES)",
  "#define CLV_HW_SPLIT __attribute__((noinline))",
  "#else",
  "#define CLV_HW_SPLIT",
  "#endif",
  "#if defined(CLV_HW_RT_AES)",
  "static int clv_hw_aes_s; /* 0: not probed, 1: absent, 2: present */",
  "static __attribute__((noinline, cold)) int clv_hw_aes_probe(void) {",
  "#if defined(CLEVER_HW_DETECT)",
  "  int ok = (CLEVER_HW_DETECT) != 0;",
  "#elif defined(__x86_64__)",
  "  unsigned a = 0, b = 0, c = 0, d = 0;",
  "  int ok = __get_cpuid(1, &a, &b, &c, &d) && (c >> 25 & 1u) && (c >> 1 & 1u); /* AES, PCLMULQDQ */",
  "#elif defined(__APPLE__)",
  "  int ok = 1; /* every Apple arm64 CPU */",
  "#else",
  "  unsigned long h = getauxval(16 /* AT_HWCAP */);",
  "  int ok = (h >> 3 & 1u) && (h >> 4 & 1u); /* HWCAP_AES, HWCAP_PMULL */",
  "#endif",
  "  __atomic_store_n(&clv_hw_aes_s, ok ? 2 : 1, __ATOMIC_RELAXED);",
  "  return ok;",
  "}",
  "static inline __attribute__((always_inline, unused)) int clv_hw_aes(void) {",
  "  int s = __atomic_load_n(&clv_hw_aes_s, __ATOMIC_RELAXED);",
  "  return __builtin_expect(s != 0, 1) ? s == 2 : clv_hw_aes_probe();",
  "}",
  "#else",
  "#define clv_hw_aes() 0",
  "#endif"]

/-- The body of an intrinsic's `$hw` copy: the Arm or the x86 arm where the group is chosen at
run time (the feature macros are not defined there; the `target` attribute enables the
instructions), else what `selectArm` prints. -/
def selectRt (i : Intrinsic) (arm : Arm → List String) (otherwise : List String) : List String :=
  let x86 := match i.x86.head? with
    | some a => "#elif defined(CLV_HW_RT_AES) && defined(__x86_64__)" :: arm a
    | none => []
  match i.arms.head? with
  | some a0 => ["#if defined(CLV_HW_RT_AES) && defined(__aarch64__)"] ++ arm a0 ++ x86 ++
      ["#else"] ++ selectArm i arm otherwise ++ ["#endif"]
  | none => selectArm i arm otherwise

/-- File-level lines for the intrinsics a module uses: under `-DCLEVER_HW_REPORT` the build
log says which arm each one took (§8.4). -/
def report (used : List Intrinsic) (rt : Bool := false) : List String :=
  if used.isEmpty then [] else
  ["#if defined(CLEVER_HW_REPORT)"] ++
  used.flatMap (fun i =>
    (if rt && rtMember i.name then
      ["#if defined(CLV_HW_RT_AES)",
       (let us := ", ".intercalate (i.arms.flatMap (·.uses))
        s!"#pragma message(\"clever hw: {i.name}: chosen at run time{if us.isEmpty then "" else s!" ({us} or the reference body)"}\")"),
       "#else"] else []) ++
    selectArm i
      (fun a => [s!"#pragma message(\"clever hw: {i.name}: instructions ({", ".intercalate a.uses})\")"])
      [s!"#pragma message(\"clever hw: {i.name}: reference body\")"] ++
    (if rt && rtMember i.name then ["#endif"] else [])) ++
  ["#endif"]

/-- The trust report line of an intrinsic (§12). -/
def trustLine (i : Intrinsic) : String :=
  if i.query then
    let arms := " or ".intercalate (i.arms.map (·.features))
    s!"assumed     intrinsic {i.name}: a query of the build, or of the CPU at run time where the AES group is chosen at run time (SPEC-v1 §8.6), true under {arms} or when the CPU has the instructions, and false in its reference body in Clever/Prelude/hw.clvr (interpreter, Lean model, wasm, -DCLEVER_NO_HW), so proofs and the interpreter cover the false case only (tested by tests/hw/run.sh)"
  else
  let arms := " or ".intercalate (i.arms.map fun a => s!"{", ".intercalate a.uses} (under {a.features})")
  s!"assumed     intrinsic {i.name}: {arms} compute its reference body in Clever/Prelude/hw.clvr (tested by tests/hw/run.sh)"

end Clever.Prim.Hw
