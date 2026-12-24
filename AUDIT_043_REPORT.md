# 0.4.3 soundness audit

Branch `fix/043-soundness-audit`, from `release/0.4.3` at 397838e9. "Baseline" is the compiler
built from that commit.

## Summary

| # | Finding | Kind | Commit |
|---|---|---|---|
| 1 | Generated C with x86 SIMD and a host import named `free` or `malloc` does not compile, with gcc or clang | build failure | 403d913f |
| 2 | Direct LLVM builds hang with an empty cache and 4 or fewer worker threads | compiler deadlock | 30cc2d05 |
| 3 | `ByteLoop` reads past the end of a block in `unsafe` scans ended by a sentinel | out-of-bounds read | 9d4133ab |
| 4 | `clever wasm` puts SIMD into modules that promise wasm MVP | invalid output | b479c54a |
| 5 | Strict translation validation could not see issue #93 | validation gap | 15114a29 |
| 6 | `r.m.get(k)`, `r.m.contains(k)`, `r.m.len` on Map and Set fields are errors | missing feature | b674ff56 |
| 7 | A type without a layout has size 0 | hardening | ab5b4cc0 |
| 8 | Shapes `PushStrip`, `CoWHoist` and `SmallAgg` did not rule out | hardening | cd4cdab5 |

Findings 1 to 4 were reproduced on the baseline. **No wrong answer was found in the code
compiled from safe programs** at the baseline: #93 and #94 were already fixed there. 7 and 8
have no program known to reach them.

## 1. `<immintrin.h>` and `free` (403d913f)

*Repro:* `tests/gcc/simd_heap.clvr`: 256- and 512-bit vectors, a `Buf`, a `Map`, and host
functions with the symbols `malloc` and `free`. gcc 16, clang 23 (Linux) and Apple clang
(`-arch x86_64`) all said `conflicting types for 'malloc'`.

*Cause:* `<immintrin.h>` includes `<mm_malloc.h>`, which includes `<stdlib.h>`. The C printer
declared host functions itself, with its own integer types. Clever functions that are merely
*named* `free` were never affected, since their C names are mangled.

*Fix:* the x86 headers are included with `<mm_malloc.h>` switched off, and each host import has
a private C name bound to its symbol by an assembler label (as `@variadic` imports had).

*Test:* `tests/gcc/run.sh` (in `tests/run.sh`): with and without the heap; plain, `-mavx2`,
`-DCLEVER_NO_HW`; `-Wall -Wextra -Werror`. It fails on the baseline. This repository has no CI
on Linux, so on a Mac the gcc half needs `CLEVER_X86_SSH=host`; without it only
`clang -arch x86_64` runs.

*Remaining:* an **export** named like a function of `<stdlib.h>` (`div`) still clashes in a
module that uses the heap, because `clever_heap.h` includes that header.

## 2. Deadlock of cold direct LLVM builds (30cc2d05)

Found because the test suite hung under `LEAN_NUM_THREADS=4`.

*Repro:* `CLEVER_BUILD_CACHE=$(mktemp -d) LEAN_NUM_THREADS=4 clever c tests/io/sysfs.clvr --exe -o x`.
Baseline: 18 of 18 builds hung (1, 2 and 4 threads, 6 each). Now: 0 of 24 (also 10 threads).

*Cause:* the codegen units are printed in parallel and share one lowering of `cleverlibc`, a
`Thunk` that waits for `Par.parMap` tasks. A Lean worker that waits for a thunk spins and keeps
its place in the pool; the printers filled the pool, so those tasks never ran.

*Fix:* the thunk only starts a `Task`. Waiting for a task lets the pool grow.

*Test:* `tests/llvm/cold_threads.sh`; all three builds time out on the baseline.

## 3. `ByteLoop` out-of-bounds read (9d4133ab)

*Repro:* `tests/cases/unsafe_scan_sentinel.clvr`: `for (i in 0 until max) { if (load<U8>(p, i, perm) == 0) return i }`
with `max` larger than the block. AddressSanitizer: heap-buffer-overflow in the 16-byte load.

*Cause:* the vector loop ran while 16 bytes were left before the loop's *limit*. For safe code
the limit is checked against the length; for a raw pointer nothing says it is.

*Fix:* the preheader proves `limit <= length` for a slice, a stack array or a `Buf` (the length
is read again); any other base stays scalar. Over 355 programs of the repository, only the
unsafe scans of the new test lost their vectors.

*Test:* the case above (all lengths and lanes around 16 and 32, first of two hits), and
`loopPassTests` in `Clever/Tests/Optimize.lean`.

## 4. SIMD in MVP wasm (b479c54a)

*Repro:* `clever wasm` on `for (i in 0u64 until b.len) { if (b[i] == c) { return i } }`, with
`--wasm-features=mvp` too: 7 SIMD lines in the disassembly, and `wasm-validate --disable-simd`
rejects the module. SPEC-v1 §7.4 promises MVP for a program without `Vec`.

*Cause:* the LLVM wasm route runs the native optimizer pipeline, which includes `ByteLoop`.

*Fix:* the option `simd`, off on the wasm routes unless the program has a `Vec`.
`--wasm-features=modern` does not get these vectors either.

*Test:* the wasm target of `unsafe_scan_sentinel` (the harness validates without SIMD).

## 5. Why `CLEVER_TV=strict` missed #93 (15114a29)

`optimizeFunc` asks the validator for its verdict and *then* runs `reduceU128Mod`, `CoWHoist`,
`PushStrip`, `ByteLoop` and `LoopVersion`; `SmallAgg` runs later still, on the module. Nothing
checked their output. They cannot simply move before the verdict: the validator relates loops one
to one, and these passes make two loops of one.

`Clever/Flow/PostCheck.lean` now compares the validated function with the result of these
passes: every variable read is written on every path to the read; both versions of a loop write
the same variables of the original function; no new trap or callee. With `--tv-strict` a failure
is an error, otherwise the build uses the validated function.

This is a structural check, **not** a proof of equivalence: a wrong operand in a fast loop would
pass it. That is what the fuzzing below is for.

*Test:* eight cases in `Clever/Tests/Validate.lean`, #93 among them. No false alarm over the 803
sources under `examples`, `lib` and `tests` (715 build as C on their own; none of the other 88
fails with a validation or internal error).

## 6. Methods of Map and Set fields (b674ff56)

`r.m.get(k)` was `internal error: Map<..> is not an enum`, or `cannot move field m`. The
receiver may now be any place: a field, a nested field, an element (`l[i].inner.m.set(..)`), for
hashed, wide and ordered maps. An index with a side effect is evaluated once; changing a map
through `&R` or a `val` is an error, as is use after a move. `clear` still needs a variable.

*Test:* `tests/cases/map_field_methods.clvr`, its answers computed by a separate Python model.

## 7 and 8. Hardening (ab5b4cc0, cd4cdab5)

* `Core.Ty.sizeOf` answers 0 for a type it does not know, the root of #94. `Lower` now asks
  `Ty.noLayout?` first and stops with an internal error. Other callers of `Ty.sizeOf` are
  unchanged.
* `PushStrip`: a payload that is one of the push's own temporaries is refused.
* `CoWHoist`: a handle whose address is taken is not hoisted, and a word at offset 8 counts as a
  length only if `Lower` marked it so.
* `SmallAgg`: functions called from a `@musttail` function keep their signature. I tried to
  break the baseline here and could not.

## Audited without a finding

* **`CoWHoist` after #95:** early exits, nested loops, aliased and shared buffers, zero trips,
  record fields; about 40% of the generated loops go through a record.
* **`U128 %`:** 9633 results against Python integers, around 0, m, 2m, the largest multiple of m
  and 2^128 - 1, for moduli of 43 to 128 bits and powers of two: none wrong.
* **`SmallAgg`:** records and enums of mixed widths, padding, optional values, recursion, and
  elements of buffers.

## Differential fuzzing

`/tmp/audit043_fuzz` (`gen.py`, `run.py`, `linux.sh`, `native_linux.sh`; not in the repository).
Six kinds of function: counted loops over buffers and record fields, push loops, byte scans,
small aggregates, `U128 %`, and containers in records and enums. The interpreter is the oracle.

| Where | Programs | Routes | Mismatches |
|---|---|---|---|
| Mac (arm64) | 390 | direct LLVM `--release`; emitted C with clang, 330 of them under ASan and UBSan and 60 at `-O2` | 0 |
| Linux Zen 5 | 389 | emitted C with gcc 16 and clang 23, each plain and with `-march=native`, at `-O2` | 0 |
| Linux Zen 5 | 85 | direct LLVM `--release`, cross-built | 0 |

A program has 2 to 6 such functions, each called with 5 or more argument pairs. The compiler ran
with `CLEVER_TV=strict`. All waves ran with the optimizer fixes in place; the earlier ones ran
before the last fix (30cc2d05), which changes how modules are printed and not what is in them.

*Does it find such bugs?* With a compiler built before #95, 5 of 30 loop programs gave wrong
answers, on both routes.

*One known limit:* seed 1015 is rejected by strict translation validation (`branch conditions
differ`), on the baseline too. Its answers are right with validation off, under ASan and UBSan,
and a normal build falls back to the unoptimized form of that function. Not fixed.

*Not covered:* secrets, closures, `par for` and unsafe code are not generated.

## Test runs

* `tests/run.sh --jobs 8` on the Mac (arm64), `CLEVER_X86_SSH` set: **PASS**, 56 of 56 sections;
  1170 of 1170 programs agree on the interpreter, C, wasm and JS. 25 sections of the full tier
  were not run. It took 550 s on a busy machine, over its budget of 300 s.
* The first run of the suite failed in one section, `main(io: Io)`: that was the deadlock of
  finding 2.
* Linux Zen 5 (gcc 16.2.1, clang 23.1.7): `tests/gcc` and the fuzz corpus above. The host has no
  Lean, so `tests/run.sh` itself did not run there.
