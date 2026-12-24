# Changelog

All notable changes to Clever are documented here.
The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and Clever uses
[Semantic Versioning](https://semver.org/spec/v2.0.0.html) (`0.x.y` prior to `1.0.0`).

---

## [0.4.3] — 2026-12-24

Vector code on x86-64 is now lowered as directly as on ARM64. Times are medians on an AMD Zen 5 server (one core, C route, `clang -O3 -march=x86-64-v3`) against 0.4.2 with the same library sources.

### Language

- **`Bool` parameters of exports on wasm and JS:** a scalar `Bool` parameter is `true` for every nonzero value of the host, as in C, instead of trapping `boundary` above 1. An export that takes one can now be `@noabort(strict)` with `clever wasm --require-noabort`. A `Secret<Bool>` parameter is normalized the same way, without a branch; before, wasm passed any 32-bit value on. `Bool` bytes in memory and `extern` results are still checked (SPEC-v3 §1.3).
- **`@unroll` / `@rolled` in more than one file:** two files of a package may each have loop hints. The hints in files other than the entry were also silently ignored; they now apply.
- **Tuples of a capability and heap values** (`val (fs, bytes) = f(fs0)`) can be taken apart. The capability still moves exactly once.
- **Borrow and move in one call:** a call that borrows a capability field and moves the same field in another argument (`f(io.fs, io.fs)`) is now refused; it was accepted when the borrow came first. So is `g(x, x!!)` for an optional heap value, which let `g` see a moved value.
- **`Bytes` literals in `par for`:** a body may lend a literal, or a constant holding `Bytes` literals, to a call (`g(c, b"abc")`); it is static data, so nothing is allocated (SPEC-v3 §2.3).
- **Map and Set fields and elements** can be read and changed in place: `r.m.get(k)`, `r.m.len`, `l[i].seen.add(x)`.

### I/O

- **I/O errors are never silent.** A program that ends normally after a failed write to standard output, a failed read of standard input, or a file operation that lost data (full disk, file size limit, device error; every reason but those that say that the file cannot do this at all) now prints `error: cannot write standard output: no space left on device` (or the like) and exits with 1, even if it never checked. Before, it exited 0 with no message, and a read error passed for the end of the input. A closed pipe still ends a program quietly; where `SIGPIPE` is ignored the status is 141. A status that `main` chose stays. The same on the interpreter, C, cleverlibc / direct LLVM and wasm (SPEC-v3 §4.4).
- **`Out.error()`, `In.error()`, `Fs.takeError()`** tell a program why a stream or file operation failed. `BufWriter` and `writeAll` over `Out`, and `BufReader` over `In`, now answer `fsFail` on an error.
- **File permissions:** `Fs.create(path, perm)` makes a new file with these permission bits from its first moment and never opens one that is there; `Fs.setMode(path, perm)` sets the bits of a file or directory without following a symbolic link; `Fs.copyOwner(from, to)` gives it another one's owner and group; `Fs.links(path)` counts its hard links. A program could not do any of these, so a copy of a private file was readable by others. The same on the interpreter, C, cleverlibc / direct LLVM and wasm; with `--root` the interpreter now reads, reports and writes back the permission bits of its tree (SPEC-v3 §4.4).
- **Non-blocking standard streams** are waited for: an empty non-blocking pipe on standard input was read as its end, and through C and on wasm output to a full one was lost.
- **Reads and writes of 2 GiB and more** work on macOS, where the system refuses them in one call: a large `readSome` answered 0, the end of the input.
- **Changed for hosts:** the model `InPos` has a third field `fault`, so a host that lays out `Io` itself gives `In` 24 bytes; wasm hosts of `main` provide `clever_io_out_error` and `clever_fs_take_error`, and for programs that use them `clever_fs_create`, `clever_fs_set_mode`, `clever_fs_copy_owner` and `clever_fs_links`. A program with a closed standard output that prints now exits 1.
- **The compiler's own output:** `clever c F`, `clever fmt --stdout` and the other commands that print could lose the last buffered part on a full disk and exit 0; so could the value of `main` in `clever run` and `clever script`. They now exit 1 with a message.
- **`clever script --native`** ends with the status of the program; every status but 0 was 3, the status of a trap.
- **`Fs.withMappedFile`** of 2 GiB and more also works where the file has to be read instead of mapped.

### Networking

- **Many datagrams in one system call:** `Net.udpSendBatch` and `Net.udpRecvBatch` (`sendmmsg` and `recvmmsg` with segmentation offload on Linux, `sendmsg_x` and `recvmsg_x` on macOS), and `Net.udpBindReusePort` for one socket per worker on the same port. A plain UDP port now belongs to one socket; before, a second one could bind it and take its datagrams.
- **io_uring behind `Net.poller`, off by default:** a Linux program run with `CLEVER_NET_POLLER=uring` waits through io_uring, in the default build and with `--via-c`, without a change of its source. Without the variable, where the kernel refuses io_uring, and in a program whose tasks park on descriptors it uses epoll, as before.
- **Fewer system calls per connection:** `TCP_NODELAY` and the registration with the poller are not asked for again once they are set.

### Fixed

- **Maps with `String` keys inside arrays and lists:** `ms[f()].get(g())` ran `g` before `f`, so it could read another map when both have side effects. The index now comes first, as for every other key type.
- **Wrong results on x86-64 (direct LLVM, the default for executables; also in 0.4.2):** a `@cold` function that returns a pair, a `U128`, a float or a vector gave its caller other values, because LLVM's `coldcc` restores the registers they come back in.
- **Lost loop results (#93):** a loop that writes a copy-on-write buffer has a fast copy, and a `var` it carried from one turn to the next, or out of the loop, was read there before it was written and never written back.
- **Map and Set in records and enums (#94):** such a field had size 0 and shared its memory with the fields after it.
- **Host names:** a `cleverlibc` program whose first network call looked up a host name crashed (macOS and Linux, since 0.4.2): the lookup read the socket table for its own socket, which is not in it.
- **Secrets in several modules:** direct LLVM sharding of a large program with `@secret` entry points left `@clv.stack.scrub` undefined.
- **Direct LLVM builds no longer hang on small machines.** With an empty object cache and 4 or fewer worker threads (`LEAN_NUM_THREADS`), every build deadlocked.
- **x86 vectors next to host functions named `free` or `malloc`.** The generated C did not compile with gcc or clang: `<immintrin.h>` brings in `<stdlib.h>`. Host imports now have a private C name bound to their symbol.
- **The byte-loop vectorizer reads only inside a known length.** In `unsafe` code whose scan ends at a sentinel, it could read up to 15 bytes past the block.
- **`clever wasm` keeps its MVP promise.** A plain byte search no longer becomes SIMD in a module without `Vec`.
- **A type without a memory layout is an internal error**, never a size of 0 (the class of #94).
- **`clever wasm -g` with recursion:** a module with recursive functions gets a shadow stack of at least 1 MiB (64 KiB before), because its frames are larger than an optimized build's; a decoder of 1000 nested levels trapped only with `-g` (docs/guides/DEBUGGING.md).
- **`clever fmt`** formats the runtime's own files that use `@sys_global`, `@syscall` and the like. Every other command still refuses them outside the runtime.
- **`--release` refused correct programs (also in 0.4.2):** "translation validation: .. branch conditions differ" for a loop that writes some fields of a record on the stack and reads one it never writes, when the optimizer had used that field's value. The optimizer was right; the validator now knows such a field's value from the first walk of the loop, and checks at every back edge that the loop left it alone (`loop_keeps_cell`, SPEC-v3 §6.12.2).
- **Dependencies whose proofs use their own laws as lemmas (also in 0.4.2):** `clever build` and `clever lock` stopped with "the proof of `dep::a` uses `b`, which is not a law of this program" when a dependency had `proof by exact b` or `rewrite b`.

### Checks of the compiler

- **`CLEVER_TV=strict` checks the passes after the validator** (`Flow.PostCheck`): undefined variables, lost results, new traps and calls, the class of #93.
- **Trust report:** far fewer linear removals are listed as only assumed. The validator now shows a removal again also when a sum or product is exact because the program checked it, and through the test of a decided branch: 24 assumed in `ecdsa` (48 in 0.4.2), 0 in `keccak` (45), 162 in `vesta` (291). The rest rests on loop invariants, which it does not derive. The generated code is the same.

### Stack costs

- **`--check-stack` and `@limits(stack = ..)` count what is emitted:** the arrays and records of `inline fun`s are counted in the caller's frame during its other calls, and temporaries that hold an array, record or enum are counted. Costs can only rise, so a program close to its `@limits(stack = ..)` may need a higher limit, and one that recurses with such values may trap `stack overflow` at a smaller depth than before (the same on every target).

### Performance: builds

- **A warm build maps the last build's optimized functions instead of decoding them.** The Flow cache keeps a snapshot of the entries it used (`build/flow/snap`, about 120 MB for a 53k-line program, one per program and profile), written beside the back end; a cold build writes none. The cache keys are cheaper to compute, and the build no longer spends time freeing the lowered module.
- **An edit to a function no caller copies re-optimizes that function alone.** The Flow cache keyed each function on the bodies of everything it could reach; it now keys on what the optimizer may copy and on a summary of the rest, and `Legalize` checks only what was optimized.
- **`clever check`:** runs on one thread (`CLEVER_CHECK_JOBS=N` for more), and with `--cache` or `$CLEVER_CACHE` keeps each package file's parse, so only edited files are parsed again. On a 53k-line package after a one-line edit, about 1.1 CPU-s instead of 2.6. It exits without releasing its memory (`CLEVER_CLEAN_EXIT=1` releases it).
- **Incremental direct LLVM builds keep their object cache.** A module now holds the functions whose names hash into it, `cleverlibc` has a module of its own, and symbols, data and alias scopes no longer depend on their position, so an edit of one function recompiles one module (64 of 65 cached on the 53k-line compiler; `opt`, `llc` and the link took 0.9 s on a loaded Apple M5 Max).
- **Faster rebuilds of large programs.** Past 1024 functions there are 128 modules, not 64, and a build no longer releases the program before it exits, or walks it serially, on the way to the cached objects.
- **A clean module is not printed.** Each has a key of what its text depends on, so a build whose object is cached neither writes its IR nor, for `cleverlibc`, lowers it.
- **No ThinLTO in direct LLVM executables.** It recompiled every module after any edit. A module copies the small functions it calls in other modules, for LLVM to inline; `lld` is no longer used on macOS, and a profile's `lto` setting no longer applies to direct LLVM. The 53k-line compiler built this way ran within 3% of its ThinLTO build.
- **Direct LLVM, in process (macOS):** `--dev` and single-module builds compile through libLLVM's C API (loaded at run time: `CLEVER_LIBLLVM`, else the one beside `opt`) in place of running `opt` and `llc`, with the same objects. ThinLTO and Linux builds, and `CLEVER_LLVM_INPROC=0`, run the tools.

### Performance: generated code

- **SSE2, SSSE3, AVX2 and AVX-512 arms in the C route** for `maskBits` (it was a loop over the lanes), `laneMask`, `anyNonZero`, `allNonZero` and 32- and 64-lane `lookup16`/`32`/`64`. JSON parse and walk: twitter **123.5 → 71.3 ms**, citm_catalog **100.3 → 39.6 ms**, canada **141.0 → 88.9 ms**, gsoc-2018 **161.2 → 137.0 ms**. LZ4 and PNG do not change measurably.
- **Comparisons wider than a register** (256 and 512 bits) are made one register at a time in the C and direct LLVM routes. LLVM kept them as a vector of `i1` and took it apart lane by lane: a 64-lane kernel went from 189 to 62 instructions at x86-64-v3.
- **`minLane(v) < k` and `maxLane(v) >= k`** on bytes are one comparison and a mask on x86-64. The rewrite is proven (`LaneBound.bound_sound`).
- **`--cpu x86-64-v2|x86-64-v3|x86-64-v4`** for direct LLVM executables (`clever c --exe`, `clever build`, `--llvm`). The program then needs a CPU of that level; the default stays plain x86-64. On a 100 MB text with x86-64-v3, a `wc` took 9.2 ms, not 12.3, and a `sort` 176.5 ms, not 190.2.
- **`clever wasm --direct` splits 256- and 512-bit vectors into `v128` parts**; they were one local per lane. JSON parse in Node on an Apple M-series Mac is about 5 times as fast as with 0.4.2 on twitter and citm_catalog and 2.5 times on canada. The JSON module went from 380 to 150 KB.
- **Wasm SIMD through C** (`-msimd128`): `laneMask`, `maskBits` and the lookups are `bitmask` and `swizzle`; a 64-lane lookup and mask read 64 lanes one by one before.
- **Constant tables are read in place** when the index holds a block or a call (`T[if (..) { d[i] } else { 0 }]`); before, every read copied the whole table to the stack.
- **`inline fun` kernels stay specialised:** when a small function that calls a large `inline fun` with constant flags is copied into its callers, the copies call one version of it made for those constants (`f$with$..`), not the general one with run-time flags. Neither the caller's code nor its stack grows with the `inline fun`.
- **Less stack:** arrays of `inline fun` calls that do not run at the same time, and temporaries of arrays and records, share stack memory. Twenty calls of an `inline fun` with a 64 KiB array took 1.3 MB of stack and take 64 KiB (SPEC-v3 §2.5).
- **Branches the linear engine can decide.** A test that the facts at hand already settle (a loop condition that holds a range for the prover, the clamp of an inlined helper) is now removed like a run-time check: a checked certificate refutes the other outcome, and the translation validator checks the rewrite. At most 3 paths are kept after such a test, which bounds the compile time. `--opt-off decide` turns it off.
- **Linear engine:** a query first tries a slice of a few facts, without the ranges that need big integers, before the slices it tried until now; the facts common to joined paths are found by position.

---

## [0.4.2] — 2026-12-23

CleverLang 0.4.2 makes **Direct LLVM + `cleverlibc`** the default native executable backend, delivers a comprehensive compiler/runtime/GPU soundness overhaul (fixing all 18 audited P0s plus 100+ P1/P2 bugs across Core, Flow, Linear/Validate, LLVM, Wasm, GPU, `cleverlibc`, and Driver/Prover, and superseding PR #85 and PR #88), and ships major compiler, CLI, runtime, and codegen speedups.

### Native Executables & Direct LLVM Default

- **Direct LLVM is the default.** `clever c F --exe`, `clever build`, and `clever test-pkg` build native executables with Direct LLVM and `cleverlibc` on macOS (Apple silicon) and Linux (ARM64 and x86-64). `--via-c` or `--backend c` selects the legacy C route.
- **C fallback where needed.** `--link` and `[link]` objects, `--asan`, `-g`, `--keep-c`, `--split-units`, `--single-tu`, `--caps=host`, `--trap=return`, `--heap=host`, `--dit`, `--check-elisions`, `--count-checks`, `--trust-report`, `--freestanding`, `@sandbox(..)` policies, and hosts without LLVM 18+ automatically use the C route (or report a clear error when `--llvm` / `--backend llvm` is forced).
- **LLVM CGU sharding, caching & profiles (`clever build` / `clever c --exe`):** adds size-adaptive CGU sharding (`--cgu N`), per-shard object caching, ThinLTO cache dir on `--release`, `--dev` (`-O0` direct `llc`), `--keep-ll`, and `-mcpu=apple-m1` scheduling on Darwin.
- **`--sandbox` on Direct LLVM:** installs Seatbelt (macOS) and Landlock+seccomp (Linux) before `main` directly on LLVM + `cleverlibc` binaries.
- **Differences from C-route executables:** a failed run-time check exits with the same status without printing a `trap:` line; `CLEVER_NET` exits 126 before opening a socket.

### Performance

- **3.2× smaller CLI binary & 6.2× faster startup:** dropped all `Lean.*` imports reachable from `Main.lean` via a lightweight vendored `Clever.Util.Json`, detached soundness proof modules from the CLI binary, and made `SystemIO.program` lazy (**133 MB → 39 MiB**, `clever --version` **63.1 ms → 10.2 ms**).
- **Direct LLVM & Flow codegen:** hardware `llvm.sqrt.f64` (**108×**), fast `U128` div/rem (**33–42×**), branchless constant-time `U128 % (2^k - c)` (**3.7×**), LLVM SHA-256/512 hardware lowering (**3–9×**), `noalias` allocators & `align 16` heap headers, Flow CoW uniqueness hoisting (**3.5–13×**), `Buf.push` strip-mining (**2.3–3.1×**), SIMD early-exit byte search/compare (**6–9×**, skipped on `Secret`), small `<= 16B` register aggregate ABI (**2.9×**), `zeros(n)` length facts & loop versioning (**1.9–3.0×**), deferred narrow-sum overflow (**4.3–6.4×**), and `--wasm-features=modern` (`-msimd128 -mbulk-memory -msign-ext -mnontrapping-fptoint`).
- **Compiler, Linear solver, Prover & `clever test`:** parallel `emitLLVM`, indexed persistent `Path` & incremental `SliceState`, compact flat `FLin`, kernel-proven `@[csimp]` O(N) `Validate` write/read/label sets (0 `sorry`), binary-heap `Sched`, single-pass worklist `prune`, ordinal lambda names & token-stream build cache keys, `Interp.prepare`-once + parallel `clever test` (**180–580×**), and native SHA-256 in `clever lock`.
- **`cleverlibc` & stdlib:** folds in and hardens PR #85 (capped/charged large-block cache), per-worker 128B-padded heap credits, TLS magazines, 4 MiB arenas, unzeroed `hrealloc` capacity, nested `par for` + 8-slot Dekker chunk-counted `par`, reusable kqueue/epoll reactor + edge-triggered polling, Linux vDSO `clock_gettime`, buffered piped `stdout`, DNS TTL/negative cache + parallel A/AAAA, Darwin `getattrlistbulk` + $O(N \log N)$ cached `fs.entry(k)`, HashMap single-load SIMD probe, SIMD hex/JSON formatters, overlapping tail `memcpy`/`memmove`/`memset`, and `sumFast`/`dotFast`.

### Soundness, Security & Backend Fixes

- **Core, Moves, Secrecy & Arenas (incl. PR #88):** fixes short-circuit `&&`/`||` move join (`CORE-01`), hoisted view root invalidation (`CORE-02`), `value class` `&mut`/`zeros` invariant bypasses (`CORE-03/04`), `spawn` inner-block & mutable scalar-capture write-back (`CORE-05`), `clvtest__` & `locked`/`actor` secrecy leaks (`CORE-06/07`), `unsafe fun` values (`CORE-08`), receiver index evaluation order (`CORE-09`), `Secret` constants (`CORE-23`), arena sibling escapes (PR #88), and compile-time DoS bombs (`CORE-25/26`, `LOWER-11`, `OPT-03`).
- **Flow, Linear, Validator & Lowering:** fixes `Linear` `sext`/`trunc` source-width key miscompile (`OPT-01`), adds `Validate.Recheck` with honest `linRechecked`/`linAssumed` trust reporting (`OPT-02`), fixes early-exit heap leaks, `@noabort(strict)` holes, iterative `Buf` drop, and host-boundary `Bool` / value checks (`LOWER-01..11`, `LEG-01/02`).
- **LLVM, Wasm, Sandbox & Driver/Prover:** real System V / AAPCS64 C ABI in `LLVM/Abi.lean`, default secret stack erasure (0/64 leaked words), library stack checks, host target triple default (`CPU-16`), Linux ThinLTO `@llvm.used` entry preservation, Wasm `memory.grow` safety (`RT-09`), embedded `proof_audit.lean` (`PROOF-01`), header hashing (`SYS-01`), and `clever fetch` git option hardening (`SYS-05`).
- **GPU Backends:** fixes 23 audited issues across CUDA, Vulkan SPIR-V (separate decorated/plain types passing `spirv-val`), Metal, WGSL (exact `F32` `/` and `sqrt`), `clever_cuda.c`, and `clever_metal.m`.

---

## [0.4.1] — 2026-12-22

CleverLang 0.4.1 brings native Vulkan SPIR-V codegen, inline hardware ray tracing and kernel specialization for Metal 4 and Vulkan 1.3, unsuffixed integer-to-float literal inference, and translation-validation/runtime fixes from PR #84.

### GPU, Hardware Ray Tracing & SPIR-V (#86)

- **Native Vulkan SPIR-V backend (`clever spirv`) & shader stages:** compiles graphics and workgroup shader stages to Metal, WGSL, and native Vulkan SPIR-V 1.5 with reflection manifests (`--emit-reflection`).
- **Inline hardware ray queries & specialization:** lowers masked, motion, and step hardware ray queries, `@constant` captures, bindless tables, and function-constant kernel specialization — verified on Apple Silicon Metal 4 and NVIDIA L4 Vulkan RT cores.

### Language & Soundness (#84, #86)

- **Unsuffixed integer-to-float literal inference:** unsuffixed integer literals (including unary `-`) now elaborate cleanly when `F32`, `F64`, or `FastF32` is expected (`v3(0, -1, 1.5)`, `lens = 56`), while suffixed integer literals (`56u32`, `56i64`) remain strictly rejected.
- **`value class` method fixes:** fixed method name clash for methods named `ok` on `value class` types.
- **Validation & runtime fixes (#84):** folds unary ops on path-pinned singleton ranges in `Validate`, keeps `while`-condition and measure heap temps inside `withHeapScope`, and adds a Linux standalone-clang fallback in `runtime/driver_stdin.c`.

---

## [0.4.0] — 2026-12-20

CleverLang 0.4 brings a direct LLVM native backend (hardened Linux static PIE and macOS Apple silicon Mach-O with zero C runtime), the NatIR native backend and in-process ARM64 JIT, `@preserve_none` and total `@musttail` recursion, a `Jit` capability class, and pure-CleverLang `cleverio` concurrency/socket hardening — while retaining every `0.3.2` and `0.3.3` soundness and boundary-validation fix.

### Direct LLVM & NatIR Backends

- **Direct LLVM pipeline (`clever c --llvm`):** emits hardened Linux static PIE executables (RELRO, seccomp enforcement, noreturn fatal exits) and native macOS Apple silicon Mach-O binaries with zero C runtime dependency. Dispatches AES and carry-less multiplication to CPU intrinsics with portable fallback, uses NEON multi-register lookup and pairwise mask packing for byte vectors, and supports `clever c --llvm` cross-target builds (`linux-x86_64`, `linux-arm64`, `darwin-arm64`).
- **NatIR backend & in-process ARM64 JIT:** lowers monomorphized Flow IR directly to NatIR (`clever c`), hoists guarded buffer uniqueness and range checks while preserving carry types, recognizes staggered 256-bit carry/borrow tests, proves exact division from SSA multiples, bounds bit-count results, and links/runs NatIR code in process.
- **Native LLVM `switch` & `@preserve_none` / total `@musttail`:** lowers `switch` dispatchers natively in LLVM and NatIR; ports `@preserve_none` calling convention (`preserve_nonecc`) and total `@musttail` recursive cycle exemption in `@noabort` checks on native C.
- **Embedded runtime & memory hygiene:** resolves Darwin bulk zeroing without importing unchecked `libSystem` pattern fills; clears recycled heap blocks in complete lanes while retaining demand-zero anonymous pages; specializes slab locking and budget updates for closed single-thread Linux executables; caches the installed thread pointer in serial builds and exposes heap alignment; adds file-backed writable segments for tiny AMD64 executables under Rosetta.

### Capabilities, Concurrency & I/O

- **`@world` `Jit` capability class:** gates native executable JIT memory and guarded JIT calls / linear memory on direct LLVM `cleverlibc`.
- **Per-worker deques & concurrency hardening:** closes concurrency escapes and schedules `cleverlibc` work on per-worker work-stealing deques; grows CPU-sized teams with range and scheduler demand while honoring explicit worker counts.
- **CleverIO production hardening (zero C):** task-slot recycling, timer heap, generational socket handles, combined timed reads, and socket hygiene.
- **Streaming stdin & buffered line I/O:** streams short stdin reads across hosts and adds buffered line I/O; validates every example in the CleverLang 0.4 agent guide.

### Included from `0.3.2`–`0.3.3`

- Merges all `0.3.2` and `0.3.3` fixes (#66 LSP buffer/URI loading, #67 `&mut`/borrowed capture moves, #68 `Bool` export boundary validation, #73 `&Buf`/`&Slice`/generic/`extern` boundaries and `while`-condition moves, #78 per-parameter secrecy on Wasm, #79 `String` UTF-8 validation, parallel optimizer, `switch` folding, linear `return` search, prefix-minimal COW kill sets).

## [0.3.3] — 2026-12-19

### Compiler & Soundness

- **`&Buf<T>`, owned `Buf<T>`, `&Slice<T>`, `Array<T, N>`, and `Option<T>` host-boundary validation (#73, #80):** `Lower.hostChecks` and `checkHostValue` now exhaustively walk all `Core.Ty` constructors — including runtime-length `Buf<T>` and `Slice<T>` element loops (skipping empty buffers/slices without dereferencing data pointers) — validating enum tags, `Bool` bytes, and `value class` invariants (`C$ok`) at export boundaries before proven bounds-check elimination can rely on them. Plain buffers/slices (`Bytes`, `&Slice<U8>`, `&Slice<U32>`, freestanding hardware structs) incur zero overhead (`0` traps, `0` instructions).
- **`while`-condition heap move soundness (#75, #80):** `Core.Moves` now tracks moves performed inside `while (cond)` conditions on the loop's false-exit path (`whileLoop`), rejecting post-loop uses of moved heap bindings that previously caused proven laws to fail at runtime and `--use-proofs` to violate `__builtin_assume`.
- **Generic record & generic enum value-class boundary checks (#76, #80):** `Elab.hostValuePaths` resolves `RecordEnv.genericRecord?` fields (`Wrap<U8>`, `Wrap<U8, U8>`), and `Lower.checkHostValue` validates value-class fields inside generic/concrete enum payloads (`enum Wrap<T>`).
- **`extern fun` boundary validation (#77, #80):** `tyHasEnum`, `tyHasMap`, and `tyHasValueReq` are exhaustive over `Core.Ty` (rejecting enums inside `Buf`/`Record` and value classes in `&mut` parameters of `extern fun`); `extern fun` calls returning or mutating `Bool` aggregates/`&mut Bool` (and widened scalar `Bool` returns on JS/Wasm) now validate `{0, 1}` on return (trap `boundary`).
- **Per-parameter secrecy in Wasm `Bool` boundary checks (#78, #80):** `Flow.Func.secretParams` tracks secrecy per parameter so `Legalize.checkExportBools` only skips `Secret<Bool>` parameters on Wasm while still validating public `Bool` parameters of functions that also take another `Secret<T>` parameter.
- **`String` UTF-8 host-boundary validation (#79, #81):** `Flow.Lower` uses pre-erasure `Func.hostSig` types to validate `Ty.str` via `strIsUtf8` (trap `boundary` on invalid UTF-8: `0xFF`, overlong encodings, UTF-16 surrogates, truncated sequences) across `String`, `&String`, `&mut String`, `Option<String>`/`Result<String, E>`, and `extern` `String` returns / `&mut String` out-parameters.
- **Adversarial boundary test harness:** added `tools/fuzz_boundary.py` covering 20 hostile C (`-O0`, `-O2`, ASan+UBSan), JS, Wasm, and Wasm-direct boundary cases plus 7 compile-time rejection cases.

## [0.3.2] — 2026-12-18

### Compiler

- **Boundary validation of `Bool` export parameters (#68, #71):** `Lower.hostChecks` validates every `Bool` byte in exported record, array and `&Bool`/`&mut Bool` parameters (not only `Bool`s inside enum payloads), trapping `invalid value at a boundary` when a host passes a byte other than 0 or 1. On the JS and Wasm targets (`Legalize.checkExportBools`), widened scalar `Bool` export parameters also trap `boundary` on values outside `{0, 1}` (preserving branch-free constant-time code for `Secret<Bool>` exports on Wasm).
- **Soundness fix for moves out of `&mut` / borrowed captures (#67, #70):** moving an outer heap variable by value out of a `&mut` or borrowed lambda or `spawn` capture is rejected during elaboration instead of aliasing the outer slot and causing a heap-use-after-free / double-free.
- **LSP package & import loading (#66, #69):** `clever lsp` loads packages directly from the editor's live buffer (`Pkg.loadSourceText`), decodes all UTF-8 percent-encoded `file://` URIs, tolerates lex errors after the file header while editing, and surfaces package-loading errors as diagnostics instead of silently falling back to raw non-package parsing.
- Flow IR has a `switch` instruction (SPEC-v3 §6.15). A `when` on an enum with three branches or more lowers to one `switch` on the tag instead of a chain of nested `if`s. The `switchFold` pass turns an integer `when` or an `if`/`else if` ladder with four tests or more of one value into a `switch`; `--opt-off switch` turns it off. It runs on the whole module before inlining, so ladders in inlined helpers fold too, as do ladders that return tuples or compare with computed constants such as `K.toU8()`. The C printer emits a C `switch`, so clang can build a jump table natively and a `br_table` on wasm. Optimizer facts and the linear engine know the scrutinee inside each arm, so `@noabort` code keeps the guards it removed before. The direct wasm emitter, JS and the GPU backends lower `switch` back to the `if` chain. On a 256-case `when`, `clever c` takes 0.11 s instead of 2.10 s, and dispatch is 1.31× faster. clever-wasm's verified interpreter runs 1.11× to 1.35× faster on seven workloads (`bench/switch/README.md`).
- `clever c` is 2.6× to 8.5× faster on clever-wasm's four units on an 18-core machine (the x86_64 JIT: 3.0 s, was 25.8 s), with peak memory up by at most 7%. Functions are optimized and printed to C in parallel; the result is the one a sequential run makes. The work itself fell too, by up to half in CPU time: the inliner, the `@noabort` check and the layout queries no longer rescan the module for every function.
- Deeply nested `if`s no longer take exponential time to compile. The search for a `return` walked every nesting level twice, so 24 nested `if`s took 2 s and 50 never finished; 100 now take a tenth of a second. Generated code is unchanged.
- Lowering no longer runs out of memory on programs that lend one `&mut` record through many helper functions. The copy-on-write summaries now merge kill sets that repeat or extend a place they already name; before, they grew exponentially with call depth. Generated code is unchanged. On the clever-wasm x86_64 JIT, `clever c --require-noabort` takes 7.8 s and 240 MB; 0.3.0 was killed past 17 GB. `tests/compile_cost` sets a time and memory budget for this case.

## [0.3.0] — 2026-12-13

This release adds scoped arenas, stack budgets and streaming directory scans. Native programs share workers across parallel loops and suspend tasks. The compiler now builds the privileged part of the standard I/O library from embedded Clever source.

### Language and memory

- Generic functions and impls accept `where` clauses. Use `T: Share` to share a generic value. `Buf()` infers its element type from context (#41).
- Templates and generic calls support defaults and named arguments. A trailing lambda binds to the last function parameter even when earlier arguments are omitted (#42).
- Compound assignment uses operator overloads. Smart casts, temporary receivers, generic value classes, receiver `len` and sharing of heap fields in generic and derived code now work in more expressions. Diagnostics explain mutable smart casts and length access (#45).
- `@limits(stack = N)` sets an abstract stack budget of up to 1 MiB. The compiler diagnoses oversized call chains, and counted recursion traps on overflow. `clever c --check-stack` shows frame costs and the deepest paths (#47).
- `arena { ... }` scopes temporary allocations and releases them on normal and early exits. The compiler checks for escaping heap values. Native C, wasm-c, JavaScript and the interpreters support arenas (#50).
- Fixed arrays can contain heap values. Heap records support structural equality, including optional fields. Ordered maps and sets accept signed integers and records or enums with `Ord` as keys (#52).
- String borrows can share a call with `.utf8.len`, and temporary strings can supply `.utf8`. `Out.print`, `println` and `write` accept strings and lend variables and fields in place (#59).
- Top-level literal `Bytes`, `String` and fixed arrays of either can be constants. Their contents share immutable static storage (#60).

### Standard library and native runtime

- `@derive(Arbitrary)` checks generator availability. Tests generate and shrink maps and sets and respect value-class constructors. Derived JSON codecs support enums, recursive variants and `Result` fields (#48).
- `HashMap` probes groups of 16 slots with SIMD on supported CPUs and a portable fallback. Removal can shrink the table or clear tombstones, invalidating cursor slots (#51).
- `Fs.stat`, `Fs.readDir`, `Fs.readLink` and `Out.isTty` expose file metadata, directory contents, link targets and terminal status. `targetOs()` and `targetArch()` fold at compile time for the selected target, including cross builds (#62).
- `Fs.scanReadFull` can omit timestamps, `scanReadSlim` can omit sizes, and `scanReadNames` returns names and types. Darwin uses `getattrlistbulk` and zero-copy directory entries. Other hosts use a directory stream. `scanNameEntry` checks record boundaries. `Fs.scanReadFile` reads a bounded prefix without creating a public handle.
- Import `std.io.*` to use the streaming visitors in `std/src/io/scan.clvr` (`forEachEntry`, `forEachSizedEntry` and their `While` variants). The callbacks borrow names for one visit. `Args.cpus()` reports the online processor count captured before sandbox installation. Both interpreters model these operations.
- Parallel loops and suspend tasks share a lazily started worker pool. Apple hosts use unfair locks, with pthread mutexes on other POSIX hosts. Unprofiled native executables default to `-O3`.

### Packages, tooling and trust

- Package builds enforce consensus mode. macOS opens the filesystem root before installing the sandbox. Trust reports attribute reachable code to its defining file and retain the program's own declarations. Lean models isolate shared-state code (#46).
- The compiler checks the orphan rule across packages. Built-in text comparisons and `Show` instances for strings, bytes and arrays are available more consistently. Import hints search nested modules. Lockfiles mark proof clauses as claimed until verified, and update review rejects failed proofs (#49).
- Set `CLEVER_CACHE` to enable content-based caching for `clever check` and `clever c` (#51).
- `@variadic(N)` declares the fixed part of a variadic C extern. `@sandbox(read = [...])` grants additional read-only paths on macOS and Linux. The sandbox rejects overlap with the writable root (#61).
- `clever prove` focuses on the target package and required laws. Use `--all-deps` for every dependency. `clever c --exe` removes temporary C sources unless `--keep-c` or `-g` is used (#63).
- The compiler checks 12 embedded `std/src/sys` modules separately from user code. Native I/O keeps private platform calls behind the capability boundary. `clever trust` lists reachable privileged operations and platform assumptions. Linux executables enable the libc features required for sandbox path resolution before including system headers. Runtime exports and release archives include the generated `clever_sys.inc`, OS adapters and arena header.
- GPU floating-point checks follow the selected backend. JavaScript runs on a worker with stack overflow reporting. Test failures show structured values and shrink parameterized inputs. Script reruns, debug line locations, `clever expand --derive` and extreme Unix timestamps are fixed (#44). The printer and derive signatures were reconciled across the merged changes (#58).
- The SPEC-v3 audit updated the documented implementation status at the 0.2.3 baseline (#43).

## [0.2.3] — 2026-12-08

x86-64 hardware lowering for the 4×64-bit limb, SIMD vector and Keccak primitives that 0.2.2 brought to ARM64: zero-spill BMI2+ADX carry chains, 128/256/512-bit AVX-512 vectors with AVX2/SSSE3 fallbacks, a spill-free four-state Keccak, and an opt-in `preserve_none` convention for `@musttail` bodies. Every path is guarded by exact CPU feature macros and `!defined(CLEVER_NO_HW)`; the portable C fallback is unchanged.

### Code generation & primitives
- **Zero-spill BMI2+ADX limb arithmetic on x86-64 (#36):** `mulx` with dual `adcx`/`adox` carry chains for `add256c`, `sub256b`, `mulAdd4x1`, `mul256` and `sqr256`, and for all six pseudo-Mersenne `2^256 - c` kernels (`addModPM256`, `subModPM256`, `halfModPM256`, `mulModPM256`, `sqrModPM256`, `sqrNModPM256`). None of the 11 kernels uses a stack slot. On AMD Zen 5 with Clang 23, `mul256` takes 21.75 cycles and `sqr256` 17.22 cycles.
- **128-bit x86-64 vector lowering (#36):** AVX-512F/VL/VBMI2 (`vpternlogq`, `vprolq`/`vprorq`, `vpcompressb/w/d`, `vpmulhrsw`) with AVX2 and SSSE3 fallbacks (a constant-time `vpshufb` table for lane compaction). All are `Secret<Vec<..>>`-safe without optimization barriers.
- **x86-64 hardware Keccak (#36):** AVX-512 (`vpternlogq` + `vprolq`) and BMI1/BMI2 (`andn`/`rorx`) lowering for `keccakP1600`, `keccakP1600x2`, `keccak256_32` and `keccak256_64`, with `<immintrin.h>` included only when a guarded path needs it.
- **256-bit and 512-bit x86-64 vectors (#37):** AVX2 and AVX-512F/VL/BW/VBMI2 lowering of the wide vector types (`vpmulhrsw`, `vpcompressb/w/d`, `vpternlogq`, `vprolq`), with fallbacks and `CLEVER_NO_HW` parity.
- **Spill-free four-state Keccak (#37):** new `@hw("keccakP1600x4")` permutes four interleaved Keccak-f[1600] states (word `i` of state `j` is `s[4*i + j]`). On x86-64 it keeps all 25 lanes in YMM registers with no stack accesses: 196.91 cycles per state on Zen 5 with Clang 23. It falls back to AVX2, lowers to two `keccakP1600x2` calls on ARM64, and has a constant-time reference body in `Clever/Prelude/hw.clvr`.
- **Opt-in `preserve_none` for `@musttail` (#37):** compiling the generated C with `-DCLEVER_MUSTTAIL_PRESERVE_NONE` gives the guarded bodies of a tail-call group Clang's `preserve_none` convention on x86-64 and AArch64. Exported entry points and runtime callbacks keep the regular C ABI. Pass the flag to every translation unit of a split build. Documented in `SPEC-v3` (`@musttail`).

### Tests
- `tests/vec/check.py` covers the 256/512-bit and fallback paths (4,611 vector cases plus all 65,536 byte-compaction masks), `tests/hw/keccak.py` adds 5,000 four-state Keccak cases next to the 10,000 single- and two-state ones, and `tests/layout/run.sh` builds the deep-recursion and `--trap=return` layouts with `-DCLEVER_MUSTTAIL_PRESERVE_NONE`.
- Checked on AMD EPYC 9B45 (Zen 5) with Clang 23.1.5 and GCC 16.2, native and `CLEVER_NO_HW`: 21,100 limb, 24,546 PM256, 4,611 vector and 5,000 four-state Keccak cases, and 640/640 `clever-pq` ACVP vectors, with `objdump` confirming no spills in the limb kernels.

## [0.2.2] — 2026-12-07

Inherent `impl Type { ... }` blocks, receiver lambdas with unqualified `this` method calls, a spill-free hardware Keccak on ARM64, and NEON / Wasm SIMD128 vector and 4×64-bit multi-limb primitives for post-quantum and 256-bit elliptic-curve code.

### Language
- **Inherent `impl` blocks (#32):** `impl Type { fun m(&this, ...) ... }` groups methods on `data`, `enum`, `value class`, built-in, array and generic types (`impl<T: Eq> Box<T>`, `impl Array<U32, 4>`), at top level, inside `module`, and in `.clvs` scripts. It is parser desugaring to the same `Head$method` declarations as `fun T.m(...)`. Blanket impls (`impl<T> T`), methods without a `this` receiver, a repeated `Head.` prefix and redeclared `impl` type parameters are rejected.
- **Receiver lambdas and unqualified `this` calls (#33):** Kotlin-style receiver function types for template parameters (`(&mut T).(A) -> R`, `(&T).(..) -> R`, `T.(..) -> R`, `once` variants). Inside a receiver lambda, `this` is bound (and `it`, for one argument). `m(...)` resolves to `this.m(...)` in every `this` scope: members, extensions, inherent and trait `impl` blocks, and receiver lambdas. Locals, template parameters, builtins and top-level declarations still take precedence. Receiver and plain function types forward to each other when signatures, secrecy labels and `once` match. Stored receiver function types are rejected. Documented in `SPEC-v3` §1.8 and §3.5.

### Code generation & primitives
- **Zero-spill hardware Keccak-f[1600] on ARM64 (#31):** the `FEAT_SHA3` (`EOR3`/`RAX1`/`XAR`/`BCAX`) rounds walk the Pi cycle in place and update Chi row by row, keeping at most 31 SIMD values live. `keccak_x2` loop memory traffic drops from 3 loads and 6 stores to 1 load and 2 stores. New `@hw("keccak256_32")` and `@hw("keccak256_64")` single-block intrinsics have constant-time reference bodies in `Clever/Prelude/hw.clvr`, plus an ARM64 path that loads only the input lanes and stores only the 4 output lanes.
- **NEON vector primitives (#34):** wrapping `mla`/`mls`, indexed-lane `mulLane`/`mlaLane`/`mlsLane`/`mulHiDblRoundLane`, signed widening `mulWideSLo/Hi` and `mlaWideSLo/Hi` (`SMULL`/`SMLAL`/`SMLAL2`), and constant-time `U16`/`U32` lane compaction (`compressU16`, `compressU32`). All are `Secret<Vec<..>>`-safe without optimization barriers.
- **Direct Wasm SIMD128 (#34):** `mulHiDblRound` lowers to `i16x8.q15mulr_sat_s` in the verified Wasm backend instead of being scalarized.
- **4×64-bit carry chains and pseudo-Mersenne arithmetic (#34):** `add256c`, `sub256b`, `mulAdd4x1`, `mul256` and `sqr256` (`ADDS`/`ADCS`, `SUBS`/`SBCS` and `MUL`/`UMULH` on ARM64), and spill-free fused modular operations for `2^256 - c`: `addModPM256`, `subModPM256`, `halfModPM256`, `mulModPM256`, `sqrModPM256` and `sqrNModPM256`.

### Tests
- New: `tests/cases/inherent_impl.clvr`, receiver-lambda differential cases with Python models, and a `clever prove` law. Also 15 negative diagnostic fixtures, cross-package receiver-lambda checks in `tests/packages/run.sh`, Keccak checks across 10,000 seeded inputs (hw, no-hw, the FIPS 202 model and the interpreter must agree), 812 vector cases, and a 21,100-case limb differential and disassembly gate (`tests/limbs/run.sh`).
- Trust golden reports refreshed for the new prelude source locations.

## [0.2.1] — 2026-12-06

Modular `std` and `crypto` libraries under `src/` directory modules (`SPEC-v3 §8.10`), directory-module support in the self-hosted `cleverc` compiler, `cleverc.wasm`, `clever-pkg`, and `clever-registry`, and a cross-module trait-bound resolution fix.

### Libraries
- **Modular `lib/std` (`src/`):** Reorganized the standard library into directory modules under `lib/std/src/`: root `algebra.clvr` (`Monoid`) + `std.clvr` (`public import` re-exports for backwards compatibility with `0.1.x` packages), and 12 submodules: `std.async`, `std.base64`, `std.collections`, `std.hash`, `std.io`, `std.json`, `std.log`, `std.math` (`math`, `floattext`, `bignum`), `std.mem` (`dma`, `unsafe_buf`), `std.path`, `std.strings`, and `std.time`.
- **Grouped modular `lib/crypto` (`src/`):** Reorganized `lib/crypto` into 6 domain module groups under `lib/crypto/src/`: `crypto.hash`, `crypto.aead`, `crypto.field`, `crypto.ec`, `crypto.pq`, and `crypto.zk`, with root `crypto.clvr` re-exports. Renamed `ed25519`'s private `sha512` test export to `ed25519Sha512` to avoid a cross-module C export collision with `crypto.hash.sha512`.

### Compiler & Toolchain
- **Cross-module trait bounds & supertraits (`Clever/Pkg/Resolve.lean`):** Fixed `Resolve` to resolve trait names in `impl` type-parameter bounds (`impl <K: Eq + Hash> ...`) and `trait` supertraits across package modules.
- **Self-hosted `cleverc` & `cleverc.wasm` directory modules:** Implemented `SPEC-v3 §8.10` `src/` directory modules, `public import` transitive re-exports, `self`, `as` aliases, recursive `contentHash`, `test "..."` skipping, and virtual-FS subdirectory traversal in `cleverc.wasm`.
- **Packaging & runtime export:** Updated `Clever/Cli/Runtime.lean` (`clever runtime`) and `tools/release/pack.sh` (including recursive `pkghash`) to embed and package `lib/std/src/**`.
- **Tests:** Fixed `tests/io/sys.sh` redirecting `< /dev/null` on `sysfs links` so `tests/io/main.mjs` never blocks on interactive stdin; migrated `cleverlang` tests and examples to explicit `std.<mod>` / `crypto.<group>` imports.

## [0.2.0] — 2026-12-06

Directory modules (`src/`) and in-source tests (`test "..."`), runtime AES/carry-less CPU dispatch for portable builds, static Linux cross-compilation (`--platform`), side-by-side toolchain management (`clever toolchain`) with native `clever-pkg`, bulk confined filesystem scanning, and kernel/wasm/formatter fixes.

### Language
- **Modules** (SPEC-v3 §8.10): a package may put its sources under `src/`, and each directory below it is a module (`src/net/http/` is `pkg.net.http`). Files of one directory share one namespace. `import pkg.net.{connect, fetch as get}`, `import self.net.*` (the current package), and `public import` to re-export, with an error when two re-exports offer different declarations under one name. Visibility is public, `internal` (the package) or `private` (the file). Flat packages work as before, with the same content hashes. Mixed layouts, symlinked sources and module directories with bad names are errors. `self` is reserved as a package name.
- **In-source tests** (SPEC-v3 §8.11): `test "name" [(params)] { … }` next to the code it checks, seeing its `private` and `internal` names, with `check`, `checkEq`, `checkNe` and `checkTrap([reason,] e)`. A failed check shows both sides as values (no `Show` needed), and tests compare `Secret` values without `declassify`. Capability parameters run against their models. Every build, the lock, the gate and `clever prove` leave tests out.
- **`aesHardware(): Bool`**, a hardware query in the intrinsic prelude (SPEC-v1 §8.2): `true` where the C build compiles AES-GCM onto the instructions (`__ARM_FEATURE_AES`, or `__AES__` and `__PCLMUL__`), `false` in the interpreter, the Lean model, wasm and `-DCLEVER_NO_HW`. For choosing between equally correct paths, such as preferring ChaCha20-Poly1305 over software AES-GCM in TLS. `clever trust` lists it as a query; `tests/hw/run.sh` checks its answer in each build.

### Compiler, Kernel & Runtime
- **AES and carry-less multiply chosen at run time** (SPEC-v1 §8.6): where the C build names no CPU with them (`clever build --platform linux-arm64|linux-x86_64`, the release builds), the code that reaches `aesEncRound`, `aesEncRound4`, `clmulLo` and the rest is printed twice, once compiled for the instructions with a `target` attribute, and the first function on the way up that C calls (in TLS: `gcmSeal`, `gcmOpen`) picks a copy by the CPU: `cpuid` on x86-64, `getauxval(AT_HWCAP)` on Linux AArch64, probed once per unit. clever-tls13's AES-128-GCM records on a linux-arm64 executable: about 60 MB/s before, about 3,000 MB/s now (16 KiB records), as fast as a build for the CPU. `-DCLEVER_NO_HW` still forces the reference, `-DCLEVER_HW_DETECT=0|1` replaces the probe; builds with the feature macros (macOS, `-mcpu=native`), `--freestanding`, wasm and programs that use none of these intrinsics are unchanged. `aesHardware()` answers what the probe found. `clever secrets --verify-bin` checks both copies and counts the dispatch apart.
- **Runtime-measured secret stack erasure:** hosted native C builds measure the stack depth actually used by each secret entry point and erase that exact span on return.
- **Filesystem scanning & confined opens:** `Fs.scanOpen` / `scanRead` / `scanClose` / `scanOpenFile` / `scanUnlink` / `moveTo` / `release` with bulk directory reads (`getattrlistbulk` on macOS, `readdir`+`fstatat` elsewhere), single-syscall symlink-confined multi-component opens (`O_NOFOLLOW_ANY` on macOS 11+, `openat2` `RESOLVE_BENEATH|RESOLVE_NO_SYMLINKS` on Linux 5.6+), lock-free chunked atomic scan handles, trap reporting & raw terminal restoration for executables, and 8-byte word comparison in `lib/std/strings.clvr` (`bytesAt`).
- **Wasm shadow-stack safety:** recursive wasm32 functions and their callees perform an exact per-frame unsigned wraparound check `(sp - __stack_low) > (__stack_high - __stack_low)` (trapping cleanly with `unreachable`, or status `14` under `--trap=return`, with zero wasted stack and zero checks emitted in non-recursive `@noabort` modules); modules whose static call-DAG shadow-stack depth exceeds 64 KiB (including large `-g` crypto builds such as `groth16`) automatically request an appropriately sized `-Wl,-z,stack-size=N`.
- **Kernel normalizer:** strict unary/binary operations on `.trap` now collapse to `.trap` in `Clever/Kernel/Rec/Norm.lean`, preserving `toWord` `.assert` translation when `norm1Op2` pushes `==` into `if` branches (restoring `facts.clvr`'s `merge.invariant.0` proof alongside opaque constructor comparisons).
- **Formatter & parser:** fixed `clever fmt` token comparison for wrapped interpolated strings, `extern fun` host symbols wrapped onto a new line, and `perturb.py` back-to-back proof blocks; formatted the repository cleanly.

### Toolchain
- **`clever test [FILE|DIR] [--all]`** runs a package's tests and laws across its modules, skipping laws a fresh `clever prove` result has proven (`--all` runs them too). **`clever prove DIR`** proves each file of a package that has laws. **`clever spec-mutate`** reports mutants killed by a law, killed by a test only, and surviving.
- **`clever.lock` keys by public path:** a dependency's declaration is keyed by the path it is reached through (`mlib::fetch` for a re-export), so moving code between a package's modules behind the same re-export changes nothing in the lock. A move that changes the public path is reported as "moved to …" with the same code, spec and signature.
- **Capability budgets over modules:** a dependency's `caps` also cover the methods, trait impls and generic instances it re-exports, and records that hold a capability. Module code compiles into one C unit per module, so editing one module rebuilds only it. Source labels in receipts and `declassify.expect` include the module (`net/util.clvr`).
- **Native `clever-pkg` in the toolchain:** `install.sh` installs the native CleverLang `clever-pkg` package manager alongside the toolchain (`CLEVER_INSTALL_PKG=no` to skip), adds `~/.clever/pkgs/bin` to `~/.clever/env{,.fish}`, and wires `clever pkg ...` in the shim to `clever-pkg`.
- **`--platform linux-x86_64|linux-arm64`** (as Go's `GOOS`/`GOARCH`): `clever c F --exe --platform P` and `clever build --platform P` (into `build/P/`) build static Linux executables (musl, static PIE, RELRO and BIND_NOW, stack protector) on macOS or Linux, either CPU, including `--sandbox`/`@sandbox` programs, the task runtime and release LTO. They are compiled by the clang and lld of the Lean `clever prove` uses, against the toolchain's `lib/targets/` (musl 1.2.6 and LLVM 22.1.4's compiler-rt builtins, built from pinned sources by `tools/cross/build-linux-targets.sh`, and all of that clang's headers, intrinsics included, from lean-llvm 22.1.4; the packs are the same, byte for byte, built on macOS, Linux ARM64 and Linux x86-64, and their 755 hashes are pinned). The same program and output name give the same executable on every machine that builds it, from any directory and build cache, release LTO included. Speed matches a native gcc/glibc build (hash map and task benchmarks within a few percent). `tools/cross/test-linux.sh` runs them in containers. Native builds are unchanged, except that build units now compile from inside their work directory (so ThinLTO's symbol names do not depend on where the build cache is).
- **`clever toolchain update`, and toolchains side by side** (as rustup): `clever` and `cleverc` in `~/.clever/bin` run the version a project pins in a `clever-toolchain` file, `clever +VERSION`, `CLEVER_TOOLCHAIN_VERSION`, or else the default, with `exec`. `clever toolchain list|show|update|install|default|uninstall` and `clever self uninstall` manage them; installs go through `install.sh` (`CLEVER_VERSION`, `CLEVER_DEFAULT=no`).
- **`~/.clever/bin` on PATH:** `install.sh` asks once, then adds a line sourcing `~/.clever/env` to the shell profiles (and fish's `conf.d`); `CLEVER_MODIFY_PATH=yes|no` answers without asking. An earlier install's `~/.local/bin` links are pointed at `~/.clever/bin`.
- **Fixed:** on Linux without `libatomic1` (minimal Debian and Ubuntu images), `bin/cadical` did not load (exit 127) and `proof by bv` failed: Lean's `libc++` needs `libatomic.so.1`, which the toolchain now ships, and `pack.sh` checks that every library `cadical` needs is glibc's or in `lib/`.
- **Fixed:** on macOS, an install whose home went through a symlink (`/tmp` is `/private/tmp`) could not be sandboxed, because Seatbelt matches resolved paths, and `install.sh` unpacked with `tar` instead. It now gives `clever-install` the real path.

## [0.1.1] — 2026-12-05

Install with one command on macOS (Apple silicon) and Linux (x86-64, ARM64), through an installer that runs in the kernel sandbox; per-port network rules for `@sandbox`; and fixes for Linux, the C backend and the Rust and C++ bindings.

### Toolchain
- **Linux releases:** `linux-x86_64` and `linux-arm64` toolchains and installers, built in Ubuntu 20.04 containers (glibc 2.31; no binary needs a symbol newer than GLIBC_2.25). `install.sh` and `pack.sh` know `linux-arm64`, and fall back to `sha256sum` where `shasum` is missing. On Linux the toolchain ships the libc++, libc++abi and libunwind that `bin/cadical` loads.
- **`clever prove` finds Lean in elan's toolchains** (the version it was built with), with no `lean` on PATH needed; `install.sh` offers to install it with elan when it is missing (`CLEVER_INSTALL_LEAN=yes|no`).
- **Install with one command:** the README and the quickstart lead with `curl -fsSL https://cleverlang.org/install.sh | sh` (macOS on Apple silicon, Linux on x86-64 and ARM64); building from source is the quickstart's second section. On a platform with no release yet, `install.sh` says so and links to it, instead of failing on the checksum download.
- **An installable toolchain:** `tools/release/pack.sh` packs `clever`, `cleverc` (driver and core), the SAT solver of `proof by bv` (CaDiCaL, as Lean ships it), `lib/std`, the C runtime, the intrinsic prelude, `proof_audit.lean` and `cleverc.wasm` into `clever-PLATFORM.tar.gz` with a `toolchain.toml` of hashes; `tools/release/install.sh` installs it into `~/.clever/toolchains/VERSION-PLATFORM` and links `clever` and `cleverc` into `~/.local/bin`; `tools/release/test-install.sh` checks an archive with no source checkout readable.
- **`clever --version`** prints the version, the build and the hash of the toolchain's `std`.
- **`std` comes with the toolchain** (one version per toolchain, as Rust's `std` does): a package that imports `std` gets the toolchain's `lib/std` without a `[deps]` entry, a `std` in `[deps]` is replaced by it, and a single file that imports only `std` needs no `clever.toml`.
- The compiler finds its files from its own location (symlinks resolved, or `CLEVER_TOOLCHAIN`) instead of the layout of a source checkout; `par for` executables use the runtime embedded in `clever`.

- **An interactive, sandboxed install:** `install.sh` streams the archive into `clever-install` (written in CleverLang with clever-tui), which shows the download, the SHA-256 check, gunzip, the member check and the unpacking as they happen. It runs in the kernel sandbox with files under `~/.clever` only, no network (curl downloads) and no processes; `install.sh` moves the result into place, makes it executable and links it. A tampered archive installs nothing (status 2); any other failure of `clever-install` falls back to tar. `pack.sh` with `INSTALLER_DIR` builds it, and the archive's `.sha256` sidecar now reads `HASH SIZE TOP` (the old script reads only the hash).

### Compiler and runtime
- **Linux:** a checked 128-bit multiply no longer fails to link with clang, whose `__muloti4` is in compiler-rt but not in libgcc: the runtime has a weak fallback. `clever build --release` links its thin LTO with lld (`-fuse-ld=lld`) when `ld.lld` is on PATH, and builds without LTO otherwise, instead of failing. `cleverc` links with `-lpthread -lm` (pthreads are in libc only from glibc 2.34), and on Linux with `-lBlocksRuntime` for its lambdas.
- **C backend:** a local that is only ever a float is declared `float`/`double`, so clang keeps it in float registers (a raytracer's running minimum had become 44 integer selects, and the shading next to it was no longer vectorised). Only the C type changes, never a value.
- **Interop:** `clever rust` writes `unsafe extern "C"`, which edition 2024 requires, and puts its `allow` on each item so the file works through `include!`; `clever header` has the `extern "C"` guard for C++.

### Security
- **`@sandbox(connect = [443], listen = [8080])`:** a program names the TCP ports its executable may use, and the kernel sandbox allows only those (macOS Seatbelt port rules; Linux Landlock TCP port rules, ABI 4 or the program exits 70). A program that declares it always installs the sandbox, with or without `--sandbox`. `--print-sandbox` and `clever trust` show the ports.
- **Fixed:** `--sandbox` executables with `Net` could not resolve host names on macOS (only numeric addresses worked): the profile now allows the metadata of the `/var` and `/etc` symlinks the resolver goes through.

## [0.1.0] — 2026-12-03

First public release of Clever, a verified systems language implemented in Lean 4 (`v4.34.0`, core Lean only, no Mathlib). 0.1 is a beta: the language, standard library and tools are tested and used to build real programs, but names and interfaces may still change before 1.0.

### Language & Type System
- **Surface syntax:** Kotlin-inspired ergonomics with `val`/`var`, `fun`, `data` records with `copy`, algebraic `enum`s with exhaustive `when`, nullable `Option` (`T?`, `?.`, `?:`, `!!`, smart casts), `Result<T, E>` with `?`, tuples, string templates (`"$x"`), byte/hex literals (`b"..."`, `x"..."`), and extension methods.
- **Safe arithmetic by default:** Checked `+`, `-`, `*`, `/`, `%`, shifts, and bounds checks on `U8`..`U128` and `I8`..`I128`, with explicit wrapping operators (`+%`, `-%`, `*%`), carry/borrow ops (`addCarry`, `subBorrow`), and widening ops (`mulHi`, `mulWide`).
- **Second-class borrows & ownership without lifetimes:** Affine values with `&T` and `&mut T` parameters passed down (never stored or returned), explicit `.share()` for copy-on-write heap values (`rc == 1` in-place mutation), and state-passing elaboration for verification.
- **Generics, traits & derives:** Parametric functions/types (`fun <T: Ord>`), coherent non-searching traits (`Eq`, `Ord`, `Show`, `Hash`, `Codec`, `Monoid`), `@derive(...)` including automatic law generation (`Eq.lawful` proven in Lean for plain records/enums), and parametric modules (`module MontField(N: U32, M: Array<U64, N>)`) with zero-capability `const fun` compile-time evaluation.
- **Heap collections:** Built-in copy-on-write `Buf<T>`, `Bytes` (`Buf<U8>`), UTF-8 validated `String`, deterministic ordered B+tree `Map<K, V>` and `Set<K>`, plus `lib/std` `HashMap`, `Deque`, `MinHeap`, sorting, JSON, Base64, formatting, parsing, path, time, buffered I/O, and crash-safe logging.
- **Constant-time cryptography (`Secret<T>`):** Static information-flow checking rejecting secret-dependent branches, memory indices, divisions, and traps; branchless `select` with opaque barriers; explicit `declassify` auditing via `clever secrets`.
- **Portable SIMD & hardware intrinsics:** `Vec<T, N>` vectors with lane operations, lookups, and scalarization fallback on scalar targets; prelude `@hw` intrinsics (AES and carry-less multiplication on Arm and x86; Arm SHA-256, SHA-512, Keccak, CRC-32, dot product) with pure, constant-time reference bodies and `@native` fast paths for `std`.
- **Capabilities & deterministic simulation:** Zero ambient authority (`main(io: Io)` with `Out`, `In`, `Fs`, `Clock`, `Rng`, `Net`, `Args`); replayable runs via `--seed`, `--clock`, `--root`, `--net`, `--env`, and `clever sim`.
- **Structured concurrency & GPU:** Data-parallel `par for`, cooperative `suspend fun` with `scope`/`spawn`/`await`, `Channel<T>`, `actor class`, `locked class` (`Locked<A>`), `Atomic<T>`, and Metal GPU kernels (`par(gpu) for`) with bit-exact `F32` (soft-float on GPU) and opt-in `FastF32`.

### Verification, Trust & Supply Chain
- **Laws next to code:** `law`, `requires`, `ensures`, loop `invariant`, `decreases`, and `@noabort`.
- **Two proof engines:**
  - **Clever kernel** (`proof by bv` bit-blasting with verified LRAT certificate checking; data kernel scripts with `simp`, `decide`, `cases`, `induction`, `rewrite` over enums, `&mut`, loops, arrays, and `Bytes`).
  - **Lean 4 escape hatch** (`proof by lean:`) checked against the generated Lean model with strict axiom auditing (`propext`, `Classical.choice`, `Quot.sound` only).
- **Proof-guided optimization (`--use-proofs`):** Proven `ensures` clauses and loop invariants feed into the optimizer to eliminate runtime checks, guarded by source content hashes.
- **Translation validation (`--tv=on` / `--tv=strict`):** Per-function refinement validation of Flow optimizations and certificate-checked linear check elimination.
- **Secret hygiene:** the stack used by a secret computation is erased when it returns (on by default, `--no-zeroize-secrets` turns it off); `--dit` sets the Arm DIT bit around secret exports; `clever secrets --verify-bin` checks the AArch64 code clang produced.
- **Kernel sandbox (`--sandbox`):** an executable asks macOS Seatbelt or Linux Landlock and seccomp to deny what the capabilities reachable from `main` do not need.
- **Per-build trust reports (`clever trust`, `--trust-report`):** Deterministic text and JSON breakdown of `proven`, `checked`, `tested`, `assumed`, and `trusted` items.
- **Law quality & testing tools:** `clever test`, `clever laws --explain|--vacuity|--cex`, `clever spec-mutate`, and `clever equiv`.
- **Packages & semantic lockfile:** `clever.toml` manifests and workspaces, content-addressed `clever fetch`, `clever build` with `--dev`, `--release`, `--asan` and `--freestanding` profiles and incremental caches, capability budgets on dependencies, and trust-surface-pinning `clever.lock` (`clever lock`, `clever update --review`).

### Compilation Targets & Tooling
- **Targets from one source:** native C (`clever c`, `--exe`, `--caps=host`, `--trap=return`, `--freestanding` for code without libc), WebAssembly (`clever wasm` through freestanding wasm32 C and clang, or `--direct` through Clever's own proven emitter), ES-module JavaScript (`clever js` with 32-bit limb legalization), Apple Metal (`clever metal`, AOT `.metallib` or `--msl-source`), CUDA (`clever cuda`), WGSL compute shaders (`clever wgsl`, shader output only), and Lean 4 (`clever lean`).
- **FFI & developer tooling:** `clever header` (C headers with `_Static_assert` layout checks), `clever rust` (`#[repr(C)]` Rust bindings), `clever fmt`, `clever lsp`, `clever script` / `clever promote` (`.clvs`), `clever checks`, `clever profile`, `clever asm`, and VS Code extension (`editors/`).

### Libraries
- **`lib/std`:** Strings, Schubfach/fast `F64` & `U64` formatting/parsing, SIMD UTF-8 validation & Base64, `HashMap`, `collections` (sorting, binary search, `Deque`, `MinHeap`), `json` (arena `JsonValue` + typed `Codec<Json>`), `hash` (FoldHasher, SipHash), `math`, `path`, `time`, `io`, `log`, `bignum`.
- **`lib/crypto`:** Constant-time and high-speed implementations of SHA-256, SHA-512, BLAKE2b, BLAKE2s, Keccak/SHA3, ChaCha20-Poly1305, X25519, Ed25519, X448, Ed448, ML-KEM-768, Goldilocks / Poseidon2, secp256k1, P-256, Pasta / Vesta MSM, BN254, BLS12-381, Groth16, and SafeGCD.

### Known Limitations in v0.1
- CUDA output is run on a GPU only by `tests/cuda/run.sh`, which skips without one, so it is not part of CI. `clever wgsl` emits shaders with no host runtime, and they are not run on a device in the suite.
- `clever wasm --direct` does not emit float primitives yet.
- `Lower` loop expansion and target printers are differentially tested rather than formally verified.
- `Map<String, Buf<U64>>` trailed Rust `BTreeMap` with mimalloc (1.39–1.88×) before keys got inline prefixes; it now beats `BTreeMap` with the system allocator and has not been re-measured against mimalloc ([docs/perf/MAP.md](docs/perf/MAP.md)).
- Some standard library and crypto laws remain property-tested (`clever test`) rather than kernel/Lean-proven; full itemized status is maintained in [docs/guides/PROOF_STATUS.md](docs/guides/PROOF_STATUS.md).
