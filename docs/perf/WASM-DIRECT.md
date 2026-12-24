# `clever wasm --direct`: the verified Wasm 2.0 emitter

`clever wasm F --direct -o out.wasm` compiles Clever to WebAssembly with no clang, no LLVM and
no wasm-opt. `clever wasm` without `--direct` is unchanged: the LLVM route (wasm32 C linked by
clang) stays the default and the consensus route of SPEC-v3 §0.4. The decision to bring a
direct emitter back is recorded in SPEC-v3 §0.4 (amendment of 2026-11-22) and §15.

## What it is

| Step | File | What it does | Proved |
|---|---|---|---|
| Flow | `Clever/Driver.lean` (`toFlowWasmDirect`) | small literal loops expanded at every depth (as on the LLVM route, so fixed arrays become scalars); loads from data segments at fixed offsets become constants (`Clever/Flow/DataFold.lean`: round constants, BLAKE2's `SIGMA`, so the indices they feed fold and the arrays they index are promoted); the wasm-only optimizer steps of the `.wasm` pipeline (helper flattening, selects, if-conversion), hardware-intrinsic reference bodies inlined (and the heuristic inliner never copies a caller of one, `Optimize.Options.inlineKeep`: its copy would keep the calls); copies of up to 64 bytes of stack buffers (256 when that lets `promote` take the buffer) split into field moves and `promote` run again (`Clever/Flow/CopySplit.lean`, LLVM's SROA on the other route); legalized by `Legalize.legalizeWasmDirect`: `mulhiU 64` kept, wider `Vec`s first split into 128-bit parts (`Clever/Flow/SplitVec.lean`), 128-bit `Vec`s kept as `v128` when they all map to `simd128` and the module computes on whole vectors more than it moves lanes (`vecWorthIt`), else scalarized; last, self tail calls become loops (`Clever/Flow/TailRec.lean`, what LLVM's tail-recursion elimination does on the LLVM route, so a recursion as deep as the interpreter runs does not overflow V8's stack) | tested |
| 1. selection | `Clever/Backend/WasmIsel.lean` | Flow → the Wasm syntax of `WasmSem.lean`: native `i64`, `mulhiU 64` as four 32×32→64 multiplies inline (never `__multi3`), `Addr` offsets folded into `memarg`s (`i64.load offset=N`), 128-bit vectors as `v128` ops, bulk memory for block copies and fills, sign extension | on the scalar fragment |
| 2. stackification | `Clever/Backend/WasmPasses/Stackify.lean` | `E; local.set t; Q; local.get t` → `Q; E; local.tee t` (expression trees on the operand stack), then dead tees removed, then `set x; get x` → `tee x` | for every function |
| 3. coalescing | `Clever/Backend/WasmPasses/Coalesce.lean` | locals live in one instruction list share typed slots (greedy interval colouring per nesting depth); a checker validates the renaming (what a branch to a `block` must leave is the meet of what the branches to it leave, `blockTarget`) and falls back to none | for every function |
| 4. peephole | `Clever/Backend/WasmPasses/Peephole.lean` | `iN.const 0; iN.eq` → `iN.eqz`; a `br 0` ending a `block` body or an `if` arm dropped (smaller modules; V8 makes the same rewrites, so no speed) | for every function |
| 5. validation | `Clever/Backend/WasmCheck.lean` | the WebAssembly validation algorithm on every function and heap helper after the passes; an ill-typed function (or an operation without an opcode) is a compile error | what `emitWith` returns is checked (`emitWith_checked`) |
| 6. encoding | `Clever/Backend/WasmDirect.lean` | the binary format (Wasm 2.0: multi-value, bulk memory, sign extension, `simd128`) | `wasm-validate` + V8 on every test program |

The ABI is the LLVM route's (`tools/wasm_run.mjs` runs both): `U64` is `i64`, `U128` an
`(lo, hi)` pair with multi-value results, aggregates are pointers into the exported
`memory`, exports `__heap_base` and `__data_end`. The heap is the wasm32 allocator of
`runtime/clever_heap.h` (size-class free lists, the same `heapUsed` accounting and
`out of memory` trap), emitted as four helper functions.

Not supported (the compiler says "not supported by the direct wasm emitter", a skip in the
differential runs): the float primitives. A module with a vector shape or primitive that has
no `simd128` counterpart is scalarized first.

Switches, for measurements: `CLEVER_WASM_DIRECT_FLOW=c|wasm` (the LLVM route's Flow, or the
old `.wasm` pipeline that expands innermost loops only; default `hybrid`),
`CLEVER_WASM_DIRECT_SIMD=0` (always scalarize), `CLEVER_WASM_DIRECT_PASSES=0` (no
stackification, coalescing or peephole rewrites). `CLEVER_FLOW_DIRECT=1 CLEVER_FLOW_FN=F
clever flow FILE` prints the Flow of function `F` as the emitter gets it.

Coalescing is what keeps the large crypto functions within V8's limit of 50,000 locals per
function. A block that sets a result and exits by `br` (an inlined helper's `return`) is
checked against the meet of the ownerships at its branches (`blockTarget`), so the checker
accepts such functions; before, it took a block's entry ownership as the target and fell
back to no coalescing on them. Largest function, without passes
(`CLEVER_WASM_DIRECT_PASSES=0`) and with them: SHA-256 6,114 and 535 locals, SHA-512 8,715
and 770, Ed448 52,284 (`Ed448Fp.sqrt`, 53 with the passes) and 589. Without the passes four
Ed448 functions exceed 50,000 and V8 rejects the module. With them the largest function of
any `lib/crypto` module has 1,495 locals (`Bls12G2.mulGlv`).

## What is proved

`Clever/Backend/WasmSound.lean`, `emitWasm_sound`: for every Flow function in the fragment
`inFragment` (no `alloca`; binary operations except signed division and `mulhiS`,
comparisons, `zext`, `mov`, `mulhiU 64`, address arithmetic, loads and stores of every
width, `block` / `loop` / `ite` / `br` / `brIf` / `ret` / `trap` / `assume`), when the emitter
compiles it, every return or trap of the function under `Clever/Backend/WasmProofs/Src.lean`
(Flow's semantics, a reading of `IR.lean` and the interpreter as `ValidateSem` is) is a return
or trap of the emitted function under `Clever/Backend/WasmSem.lean` (a total semantics of the
Wasm 2.0 subset), with the same values and the same memory, for every call oracle, every
argument list of the parameters' types and every memory of at most 4 GiB. It covers
instruction selection (including offset folding, `addrBase_run`, and the four multiplies,
`mulhi64_run`), stackification (`stackify_fref`), coalescing (`coalesce_fref`) and the
peephole rewrites (`peephole_fref`); the last three hold for every function, in the fragment or not (vectors, calls, bulk memory, frames,
the heap helpers). `Clever/Backend/WasmProofs/Base.lean` lifts per-function refinement to
whole modules (`modCall_ref`).

Axioms: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, no `native_decide`,
and the emitter has no `partial def`. Check:

```sh
lake build clever Clever.Backend.WasmSound
lake env lean proofs/wasm_audit.lean        # every theorem of the seven proof modules
```

Not proved: the encoder; selection outside the fragment; the Flow pipeline before the
emitter, including `Flow.DataFold`, `Flow.CopySplit` and `Flow.TailRec` (`emitWasm_sound` is
about the Flow after them; the optimizer between them is translation-validated); that `Src`
agrees with the interpreter (both read the same definitions, `binNat`,
`notNat`, `sextNat`, but no theorem links them). `WasmSem` is untyped (values are naturals), so
`emitWasm_sound` alone does not say that a module validates; step 5 checks that for every
function, in the fragment or not. Vector primitives are outside the fragment: their selection is
tested on every operation, lane type and result type (`tests/wasm_direct/gen.py`: the
interpreter, the LLVM route and `--direct` agree, every `simd128` opcode expected is there).
`CLEVER_WASM_DIRECT_REPORT=1 clever wasm F --direct -o out.wasm` lists the functions of a
module that are in the fragment.

## Tests

`env CLEVER_TV=strict python3 tools/difftest.py --targets interp,wasm,wasm-direct --no-cache`
on 2026-11-22: wasm-direct has no mismatch and no timeout. Of the 258 programs with calls
on the compiled targets, 241 pass on wasm-direct (among them the 18 `lib/crypto` modules
that have such calls, the heap and `lib/std` cases, `poly_generic_rec` with its `k = 10000`
recursion), 15 are a skip there, every one for a float primitive (`f32.add`, `f64.fromu64`,
`f64.toBits`, ...), and the two below fail. The other 594 have no compiled
calls on either wasm route (584 `err_` cases, which only `clever check` runs, and ten with
interpreter-only expectations, among them `lib/crypto/bn254.clvr`, whose code
`tests/cases/bn254_*` run on wasm-direct). Two
programs, `tests/cases/gpu_flt.clvr` and `gpu_reduce.clvr`, fail on wasm and wasm-direct alike
because strict translation validation rejects a GPU reduce kernel (`maxGpu1`, `minGpu1`:
"branch conditions differ"); `clever c` rejects them the same way, so it is the shared
optimizer and validator, not either wasm route. Without `CLEVER_TV=strict` both pass on
interp, C, wasm and wasm-direct.

## Measurements

`bench/wasm_direct/run.sh` (2026-11-22, Apple silicon, Node v24.14.1 / V8 13.6, one process,
the builds alternating, 15 rounds of about 150 ms, the median time per call; every build's
outputs compared after every round, then the given inputs put back). Rust: the pinned
crates of the native benchmarks built for `wasm32-unknown-unknown` (release, fat LTO), with
the crate's defaults and with `-C target-feature=+simd128`: RustCrypto `sha2` 0.11.1 (its
portable backend on wasm), `blake2b_simd` 1.0.3, RustCrypto `sha3` 0.10.8, the dalek crates
(x25519-dalek 3.0.0, ed25519-dalek 3.0.0), libcrux-ml-kem 0.0.11 (its portable
instantiation), Plonky3 p3-goldilocks 0.8.0. The `lib/std` rows (bench/hashmap, bench/vec,
10^5 elements) have no wasm Rust build. A ratio below 1 means the direct emitter is faster.
"before": the emitter of commit `deb42416`; "after": with the changes below (each ratio is
the median of the per-round ratios of one session; the absolute times of the two sessions
differ by a few percent with the host).

| Workload | direct before | direct after | LLVM route | best Rust | direct / LLVM before | direct / LLVM after (rounds won) | direct / best Rust after |
|---|---:|---:|---:|---:|---:|---:|---:|
| poseidon2 perm (lazy) | 1,441 ns/perm | 1,338 ns/perm | 1,491 ns/perm | 1,204 ns/perm | 0.924 | 0.901 (15/15) | 1.114 |
| sha256 1 MiB | 383 MiB/s | 535 MiB/s | 554 MiB/s | 598 MiB/s | 1.408 | 1.035 (0/15) | 1.118 |
| sha256 1 KiB | 355 MiB/s | 500 MiB/s | 516 MiB/s | 553 MiB/s | 1.408 | 1.035 (0/15) | 1.108 |
| sha256 64 B | 176 MiB/s | 243 MiB/s | 259 MiB/s | 261 MiB/s | 1.420 | 1.067 (0/15) | 1.073 |
| sha256_portable 1 MiB | 527 MiB/s | 535 MiB/s | 499 MiB/s | – | 0.920 | 0.930 (15/15) | – |
| sha512 1 MiB | 746 MiB/s | 845 MiB/s | 904 MiB/s | 937 MiB/s | 1.216 | 1.069 (0/15) | 1.107 |
| sha512 1 KiB | 653 MiB/s | 736 MiB/s | 783 MiB/s | 807 MiB/s | 1.206 | 1.063 (0/15) | 1.098 |
| sha512 64 B | 296 MiB/s | 337 MiB/s | 373 MiB/s | 354 MiB/s | 1.255 | 1.105 (0/15) | 1.049 |
| sha512_portable 1 MiB | 813 MiB/s | 878 MiB/s | 738 MiB/s | – | 0.884 | 0.841 (15/15) | – |
| blake2b-512 1 MiB | 1,281 MiB/s | 1,459 MiB/s | 1,574 MiB/s | 1,604 MiB/s | 1.195 | 1.080 (0/15) | 1.100 |
| blake2b-512 1 KiB | 1,211 MiB/s | 1,380 MiB/s | 1,514 MiB/s | 1,559 MiB/s | 1.216 | 1.098 (0/15) | 1.130 |
| sha3-256 1 KiB | 784 MiB/s | 777 MiB/s | 787 MiB/s | 813 MiB/s | 1.015 | 1.016 (0/15) | 1.047 |
| keccak-f[1600] | 164 ns | 165 ns | 159 ns | – | 1.036 | 1.036 (0/15) | – |
| x25519 scalar mult | 57.6 µs | 51.2 µs | 52.6 µs | 38.1 µs | 1.115 | 0.975 (14/15) | 1.358 |
| ed25519 verify (64 B) | 83.4 µs | 71.0 µs | 62.6 µs | 37.4 µs | 1.338 | 1.133 (0/15) | 1.895 |
| ml-kem-768 keygen | 18.9 µs | 18.9 µs | 17.4 µs | 12.3 µs (simd) | 1.090 | 1.088 (0/15) | 1.539 |
| ml-kem-768 encaps | 21.9 µs | 21.9 µs | 19.6 µs | 15.5 µs (simd) | 1.121 | 1.116 (0/15) | 1.404 |
| ml-kem-768 decaps | 28.0 µs | 28.1 µs | 24.5 µs | 18.4 µs (simd) | 1.152 | 1.150 (0/15) | 1.533 |
| HashMap insert 1e5 | 2.44 ms | 2.41 ms | 2.14 ms | – | 1.119 | 1.129 (0/15) | – |
| HashMap lookup 1e5 | 3.69 ms | 3.61 ms | 3.05 ms | – | 1.185 | 1.178 (0/15) | – |
| Map (B+tree) insert 1e5 | 6.93 ms | 6.88 ms | 10.82 ms | – | 0.638 | 0.636 (15/15) | – |
| Buf<Rec> sortBy 1e5 | 4.08 ms | 3.29 ms | 2.40 ms | – | 1.712 | 1.368 (0/15) | – |
| Buf<String> sort 1e5 | 22.05 ms | 24.56 ms | 16.06 ms | – | 1.639 | 1.556 (0/15) | – |
| Map<String,Buf> insert 1e5 | 11.55 ms | 11.95 ms | 10.52 ms | – | 1.170 | 1.171 (0/15) | – |

What moved, and why:
* **SHA-2** (1.41x → 1.04x, 1.22x → 1.07x). Three causes, all in the Flow before the
  emitter. The heuristic inliner copied `sha256CompressHw` into `sha256` from the module as
  it was before the intrinsics were inlined, leaving 28 multi-value calls per block
  (`Optimize.Options.inlineKeep`). The reference bodies' FIPS forms of Ch and Maj (`hw.clvr`)
  are now their 3- and 4-operation equivalents (LLVM's instcombine finds those). And a byte
  swap cost 4 operations per byte: `byteSwap` expands in log steps (`Prim/Scalar.lean`: 11
  operations at 64 bits, 6 at 32), and `Scalarize` turns a vector's big-endian load, taken
  apart into bytes and put back reversed, into one `byteSwap` per lane.
* **BLAKE2b** (1.20x → 1.08x): `Flow.DataFold`. `SIGMA[s + k]` was a table load, a bounds
  check, a shift and an indexed load per message word; folded, the indices are constants,
  the checks go, and the message words are locals (193 traps and 192 table loads per block
  removed).
* **X25519** (1.12x → 0.98x, faster than the LLVM route) and **Ed25519** (1.34x → 1.13x):
  `Flow.CopySplit`. By-value field elements were stack buffers copied by `memcpy` (x25519:
  99 buffers and 72 copies in its Flow, 900 loads and 876 stores in its Wasm); split and
  promoted, 5 buffers, 24 loads and 52 stores are left.
* **`Buf<Rec>` sort** (1.71x → 1.37x): `Flow.CopySplit` again, a record moved between a heap
  element and a stack temporary.
* Unchanged: ML-KEM (1.09-1.15x), HashMap (1.13-1.18x), `Map<String,Buf>`, SHA-3, Keccak.

Still to do: the string sort (1.56x), ML-KEM, HashMap, Ed25519. Rust stays ahead of both
Clever routes on SHA-2, BLAKE2b, the curves and ML-KEM (libcrux is fastest with
`+simd128`; `+simd128` makes the Plonky3 Poseidon2 slower).

What a Wasm-to-Wasm optimizer can still buy: Binaryen's `wasm-opt -O3` on the direct modules
(measured before `CopySplit` and `DataFold`) made them 2-4x smaller but at most 5% faster on the
crypto rows (Ed25519 4.8%, ML-KEM 2-3%, X25519 1.8%, BLAKE2b and SHA-2 nothing) and 2.5-6.5%
on the `lib/std` rows; bisected, local CSE gave Ed25519's 4.5%, and peephole rewrites, local
simplification and dead-argument elimination 1-4% each on HashMap. V8's optimizing tier
already does most of what such passes do. The proved peephole pass (step 4) is therefore a
size pass: it shrinks the crypto modules by 0.3-0.7%.

Compile time (`clever wasm` with and without `--direct`, the slowest `lib/crypto` modules,
seconds, one run each, after the changes; before them in brackets): ecdsa 30.7 (37.1) / 31.7
(LLVM), bls12381 29.9 (32.3) / 19.2, groth16 29.7 (33.0) / 19.2, bn254 24.3 (30.3) / 11.2,
montfield 10.6 (11.1) / 16.4, vesta 5.6 (6.0) / 11.4, ed448 3.5 (3.6) / 4.5, x448 2.1 (2.2) /
2.7. Coalescing's checker looks owners up through a tree map (`ownMap`): with the
association list the meets at block exits were quadratic in the slots, and the larger
functions `CopySplit` leaves took bls12381 to 110 s.
