# Clever v3: specification

Status: **contract for implementers.** Nothing in this file is implemented unless §15 says
so. It extends [`SPEC-v2.md`](SPEC-v2.md), [`SPEC-v1.md`](SPEC-v1.md) and
the v0 language; where they disagree about a v3 feature, this file wins. The
reasons are in [VISION.md](../VISION.md), which merged `THESIS.md` and `DESIGN.md`.

v1 and v2 made Clever a fast, checkable language for register-resident cryptography: no
heap, no sum types, no polymorphism, no effects, one file per program. v3 is everything else
that `DESIGN.md` promises, specified so that eleven streams can build it in parallel and the
result is **feature complete**: every promise of `DESIGN.md` is either built by a section of
this file or listed in §14 with the reason it is not, and §13 says how a stage is accepted.

Contents: [0 Scope, ground rules, waves](#0-scope-ground-rules-waves) ·
[1 data](#1-data-sum-types-option-result-and-kotlin-ergonomics) ·
[2 bytes](#2-bytes-heap-memory-model-and-collections) ·
[3 poly](#3-poly-polymorphism-traits-derive-templates-recursion) ·
[4 effects](#4-effects-fragments-capabilities-interop) ·
[5 gpu](#5-gpu-metal-first) · [6 trust](#6-trust-reports-proven-passes-identity-builds) ·
[7 script](#7-script-cleverscript-comptime-tools) · [8 packages](#8-packages) ·
[9 kernel](#9-kernel-gate-1) · [10 concurrency](#10-concurrency) ·
[11 js](#11-js-js-target-unsafe-code-assembly-validation) ·
[13 Acceptance and order of work](#13-acceptance-and-order-of-work) ·
[14 Not in v3](#14-not-in-v3) · [15 Amendments](#15-amendments) ·
[16 curvekit](#16-curvekit-fields-and-curves) · [17 std](#17-std-the-standard-library) ·
[Appendix A Decisions](#appendix-a-decisions) · [Appendix B Open risks](#appendix-b-open-risks) ·
[Appendix C Review log](#appendix-c-review-log)

---

## 0. Scope, ground rules, waves

### 0.1 Where v3 starts

On `main`: v0 (scalars, arrays, records, total non-recursive functions, borrows, laws),
v1 (slices, tuples, carries, contracts, vectors, hardware intrinsics, secret data, CPU
`par for`, `clever test / spec-mutate / equiv / prove / trust`) and v2 (proof-based check
elimination, signed integers, `module`/`instance`/`const fun`, range views and record
slices, `while`/`break`, scheduling and `lanes for`, `clever profile`/`checks`), and the
Metal kickoff: `par(gpu) for` with `clever metal`, an MSL printer
(`Clever/Backend/Metal.lean`), `Clever/Flow/GpuKernel.lean`, `Clever/Cli/Metal.lean`,
`runtime/clever_metal.m` and `tests/metal/run.sh`, as described in SPEC-v1 §10.5 on
`main`. §5 builds on it.

Also on `main`, and kept dormant: a WGSL stub (`Clever/Backend/WGSL.lean`, which fails
with "not implemented"), `Target.wgsl` (the 32-bit-limb legalization target in
`Clever/Flow/IR.lean` and `LegalizeLimb.lean`) and the `clever wgsl` command. No v3 stream
extends the stub; §11.1 renames the target and §5.8 says what happens to the command.
(As built since: `clever wgsl` and `clever cuda` both print GPU code, §5.8, §5.12.)
Textual `import "file.clvr"` (10 uses) and `clever expand F` (which inlines those imports)
also exist; §8.1 says how they migrate.

What does not exist, and what v3 adds: heap memory of any kind, sum types, `Option` and
`Result`, type parameters, traits, closures, recursion, effects, capabilities, packages
(multi-file programs exist only through textual imports), a canonical formatter, an LSP
server, script mode, a JS target, Clever's own kernel, concurrency, and every tool that
depends on those.

### 0.2 Feature completeness: DESIGN.md coverage

Every promise of `DESIGN.md` (now at `c8cbad41:docs/vision/DESIGN.md`) that was not on
`main`, and where it is built. "§14" means
specified as refused or deferred, with the reason there.

| DESIGN.md | Promise | Owner | Section |
|---|---|---|---|
| §3 | `Bytes` defined as `List<U8>`, represented as a copy-on-write buffer | bytes | §2 |
| §3, §9 (kernel) | Define / accelerate / represent in the kernel evaluator (binary `Nat`, bitvectors, `Bytes`) | kernel | §9.5 |
| §4 | Logic fragment total vs `partial fun`; effects `partial`, `suspend`, `abort` in types | effects | §4.1–§4.3 |
| §4 | Capabilities as values; `&mut Storage` elaborates to state passing | effects | §4.4–§4.6 |
| §4, §9.1 | Recursion in the logic fragment (structural or measures) | poly | §3.7 |
| §5 | Mono layer: erasure and monomorphisation, erasure proven | poly (Mono), trust (validation) | §3.2, §6.3 |
| §5 | Legalization rewrites each a lemma | trust | §6.2 |
| §5 | Direct wasm emitter as the provable consensus backend | — | **changed**, §0.4 |
| §6 | Affine ownership of heap values, Perceus RC only for shared values, COW `Bytes`, arenas | bytes | §2.3–§2.6 |
| §6 | Projections and yield accessors for lending out of structures | bytes (with poly templates) | §2.8 |
| §7 | Permission tokens, fractional permissions, refinement proofs for unsafe code | js | §11.4 |
| §7 | Assembly translation-validated against ISA semantics | js (feasibility) | §11.5 |
| §7, §10 | C ABI and Rust interop through declared contracts | effects | §4.8 |
| §8 | `kernel fun` profile, launch with `&mut` partitioned by index, commutative-monoid atomics, AOT kernels | gpu | §5 |
| §8 | WGSL (u64 as u32 pairs, uniformity, async readback), CUDA | gpu (specified in v3; both built since) | §5.8, §5.12 |
| §8 | `par` blocks and parallel `let` on the CPU | concurrency | §10.4 |
| §9.1 | `T?`, `?.`, `?:`, smart casts, exhaustive `when`, data-class `copy`, value classes, extension functions, named and default arguments | data | §1 |
| §9.1 | string templates | bytes | §2.7 |
| §9.1 | operator overloading, trailing lambdas as templates, `by` delegation, traits with coherent no-search instances, `derive` generating laws | poly | §3 |
| §9.1 | `Result` + `?`, enums | data | §1 |
| §9.1 | `suspend`, structured concurrency | concurrency | §10 |
| §9.2 | Canonical formatter | script | §7.5 |
| §9.2, §10 | Content hash of elaborated Core is the definition's identity; separate compilation keyed by it | trust | §6.4, §6.5 |
| §10 | Deterministic, specified memory and stack limits | bytes | §2.5 |
| §10 | Floats: excluded from consensus code, IEEE elsewhere with deterministic and fast modes | gpu | §5.7 |
| §10 | Ordered maps by default | bytes | §2.2, §2.9 |
| §10 | Modules opaque by default, explicit unfolding | packages | §8.1 |
| §10 | Function extensionality, canonical structures for algebra | kernel | §9.4 |
| §10 | Law quality: vacuity, counterexample search, plain-language rendering (mutation testing exists) | script | §7.7 |
| §10 | Deterministic simulation testing | concurrency | §10.6 |
| §10 | Code-size budget enforced and reported | trust | §6.7 |
| §10 | Debug info and profiler attribution to source | trust | §6.6 |
| §11 | No ambient authority: only `main` receives `Io` | effects | §4.5 |
| §11 | Content-addressed per-definition dependencies, trust-surface lockfile, hermetic builds, no install scripts, semantic update review | packages | §8 |
| §11 | Key-based namespaces and a transparency log | packages (specified; built after a registry exists) | §8.7, §14 |
| §11, §12 | `comptime` with zero capabilities, macros replacing external generators | script | §7.3, §7.4 |
| §12 | CleverScript (`.clvs`), laws as property tests in script mode, promotion path | script | §7.1, §7.2 |
| §12, §13 | Trust report: proven / assumed / trusted per build, diffable, pinned by the lockfile | trust | §6.1 |
| §5, §13 | The optimizer's passes checked on every build (translation validation) instead of trusted | trust (validate) | §6.12 |
| §2.2 | Fast checker (Gate 1) and small kernel; laws proven in Clever | kernel | §9 |
| §0 | JS target | js | §11.1–§11.3 |
| §2.2 | Self-hosting compiler passes in Clever | — | §14 (not in v3) |

### 0.3 Rules that bind every feature

SPEC-v1 §1.2 and SPEC-v2 §0.3 apply unchanged: the interpreter is the semantics; checks
leave only by proof; the four status words *proven, checked, tested, assumed*; expected
values come from independent models or published vectors, never from Clever; reserved
names; unchanged output for programs that do not use a new feature; the readability gate;
measurement hygiene (for the per-batch benchmark pass of rule 8 only); hardware-intrinsic
functions are opaque. In addition:

1. **Four required backends.** Every feature is specified and built for **interp**
   (`clever run`), **C** (`clever c`), **wasm-c** (`clever wasm`, C through clang/LLVM) and
   **lean** (`clever lean`), and tested on all four by the full tier (rule 9); before its
   merge a change is tested on interp, C and wasm. Each section's lowering table has those four rows. Where the
   Lean model cannot execute a construct (program fragment, §4.2; resource traps, §2.5), the
   section says what the model does instead and `tools/difftest.py` reports the lean target
   as `skip: <reason>` with the reasons fixed in this file, never as pass.
2. **Direct wasm is frozen** (SPEC-v2 §0.3 rule 7). No v3 feature has to support
   `clever wasm --direct`. A program the emitter does not handle fails there with a message
   containing `not supported by the reference wasm emitter` (`Flow.notInReference`), which
   the harness counts as a skip. What it compiles today must keep compiling and passing.
   The wasm-direct rows of this file's tables say "skip".
3. **Metal is the only GPU target built in v3** (user decision, §5). No wgpu, no WGSL, no
   CUDA code is written in this round; §5.8 specifies them as later targets. The existing
   WGSL stub stays dormant (§0.1, §5.8). *Superseded:* both later targets have been built
   since (`clever cuda`, §5.12; `clever wgsl`, §5.8 status); wgpu is still not used.
4. **Elaboration stays local.** Every construct elaborates in one pass over its own syntax
   plus table lookups keyed by names or type heads (DESIGN §9.2). No backtracking, no
   unification across statements, no instance search. Each section states its inference
   rule; anything that needs more is an error that asks for an annotation.
5. **Generated code is printable.** Every desugaring (derive, templates, smart casts,
   defaults, state passing, coroutines) produces ordinary Core that `clever core F.clvr`
   prints and `clever expand --sugar F.clvr` prints as surface Clever (plain
   `clever expand F` keeps its current meaning, textual import expansion, until §8.1 PK1).
   A reviewer can always read what runs.
6. **Logic stays consistent.** No construct lets the logic fragment call the program
   fragment (§4.2), and no construct adds a Lean `axiom` to an emitted model except the
   guarded `extern.*` axioms of §4.7 for externs without a satisfiability proof. The trust
   report lists each as assumed, `tools/proof_audit.lean` allows them by name only, and
   every law whose proof depends on one is reported `proven (assuming extern.f.ensures_k)`,
   never plain `proven` (§4.7, §6.1).
7. **New trap reasons** (foundation F4): `unwrap` (rendered `unwrapped an empty value`),
   `outOfMemory` (`out of memory`), `stackOverflow` (`stack overflow`), `recMeasure`
   (`recursion measure did not decrease`), `boundary` (`invalid value at a boundary`: an
   export argument or extern result that violates a type invariant, §1.2, §4.8),
   `deadlock` (`deadlock`: every task of a scheduler run is blocked, §10.3, §10.8). The
   existing `TrapReason.measure` (`loop measure did not decrease`) stays for `while`
   loops; `recMeasure` is separate because the rendered text, which expected files
   compare, names recursion. Like every trap, they are observable on C and wasm only as
   "trapped".
8. **Benchmarks run per batch, not per change** (user decision 2026-11-17, replacing the
   per-landing speed guard of 2026-11-11). No benchmark gates a merge. While working on an
   optimization, a worker may time the rows it is optimizing (5 rounds, no waiting for a
   quiet host); those numbers are working notes, not results. After a set of branches has
   merged, one benchmark pass times the affected rows against Rust (`bench/scoreboard.py
   --rows PATTERNS --competitors`, or the workload's own `bench/*/run.sh`) under the
   measurement-hygiene protocol (same-session, alternating, the host benchmark lock, the
   load recorded), and the summary tables in docs/perf/*.md and docs/perf/SCOREBOARD.md are
   updated from it. A Clever row that got slower than before the batch by more than 5% is a
   regression to fix in the next batch. Only the summary tables are committed: raw result
   JSON stays out of the repository (`docs/perf/data/` is ignored except the files already
   there). `tests/run.sh` checks only that every scoreboard row still names an existing
   export (`--check`).
9. **A five-minute suite, and the rest later** (user decision, 2026-11-17: move fast, test
   later; tests/README.md "Tiers"). `tests/run.sh` (the *fast* tier, the default) is the
   only run a merge to main waits for: every `err_` case and every program on interp, C,
   wasm and JS, the standard library's laws, and every section that takes seconds. Its budget is
   five minutes of wall time at `--jobs 10`, which caps the child processes of the whole
   run; a section that outgrows the budget gets faster or moves to the full tier. It runs
   the same things whatever changed. Expected values still come from independent models.
   `tests/run.sh --tier full` runs everything else (the Lean-model target, the reference
   interpreter, the kernel sweeps, the proofs and the long sections); nothing waits for it. It is run
   when someone chooses to, after a batch of merges or before a release, and what it
   finds is fixed then. Main is *green* at a commit where the full tier passed.

### 0.4 Consensus builds and the frozen direct wasm emitter

`DESIGN.md` §5 called the direct wasm emitter "intended to be provable; used for consensus
builds". The user has frozen that emitter (SPEC-v2 §0.3 rule 7). The two cannot both stand.
**Decision:**

- **Consensus builds go through wasm-c** (Flow legalized for wasm, printed as freestanding
  C, compiled and linked by clang/LLVM for wasm32). This is the route that is tuned and that
  every v3 feature supports.
- Until it is validated, **clang/LLVM and wasm-ld are in the trusted base** of a consensus
  build, exactly as clang already is for native builds, and the trust report says so
  (§6.1). Bit-for-bit agreement with the interpreter is **tested**, as for every backend.
- The path to remove LLVM from the trusted base is **translation validation** of the
  linked wasm against the legalized Flow, function by function (§6.8, a `trust` stage with
  a feasibility gate). A function that validates is reported `validated`; one that does
  not stays `trusted (clang)`. Nothing blocks on it.
- The direct emitter stays frozen as a **differential oracle**: it keeps running in
  `tests/run.sh` on what it supports. Proving it is **withdrawn from the plan**, not
  scheduled; reopening it is a user decision recorded in §15.

`DESIGN.md` §5, §8, §14 and `ROADMAP.md` (Gate 3, risks) are updated in the same commit as
this file to say so. (Both files have since been removed; they are at
`c8cbad41:docs/vision/DESIGN.md` and `c8cbad41:docs/vision/ROADMAP.md`, and their content
was merged into `docs/VISION.md`.)

**Amendment (2026-11-14, user decision): the direct emitter is removed.** It was a
distraction: no feature needed it, and as a differential oracle it duplicated the wasm-c
route at the cost of a seventh target on every program. `Clever/Backend/Wasm.lean`,
`clever wasm --direct`, `clever trust --target wasm-direct`, the `wasm-direct` target of
`tools/difftest.py` and the fuzzer, and `tests/wasm/` are deleted (git history keeps them).
The wasm-direct rows of the tables in this file and in SPEC-v1/v2 are history. The Flow
target `.wasm` and its legalizer stay: wasm-c is legalized for it (`Legalize.legalizeWasmC`).

**Amendment (2026-11-22, user decision): a verified direct emitter returns.** `clever wasm
--direct` is a new emitter, `Clever/Backend/WasmDirect.lean`, written to be proved and fast:
Wasm 2.0 (multi-value, bulk memory, sign extension, `simd128` for 128-bit `Vec`s), no clang,
LLVM or wasm-opt. Instruction selection goes to an abstract syntax with a total semantics
(`Clever/Backend/WasmSem.lean`), three Wasm-to-Wasm passes follow (stackification, local
coalescing, peephole rewrites), then the encoder. `Clever/Backend/WasmSound.lean` proves `emitWasm_sound`
(instruction selection on a scalar fragment, with offset folding and the four-multiply
`mulhiU 64`; the three passes for every function) with only the standard axioms
(`proofs/wasm_audit.lean`). The default `clever wasm` stays the LLVM route and §0.4's
consensus decision is unchanged; `wasm-direct` is an opt-in target of `tools/difftest.py`.
The float primitives are not supported there yet (a skip). Measurements:
`docs/perf/WASM-DIRECT.md`.

### 0.5 Owner keys

| Key | Builds | Wave |
|---|---|---|
| `data` | sum types, `when`, smart casts, `Option`/`T?`, `Result`/`?`, value classes, named and default arguments, extension functions; **the foundation §0.8** | 1 |
| `bytes` | heap, RC, arenas, resource limits, `Buf<T>`, `Bytes`, `String` and templates, `Map`, yield accessors | 1 |
| `poly` | type parameters and Mono, traits, derive, templates and trailing lambdas, operators, `by`, recursion | 1 |
| `effects` | fragments, effect checking, capabilities, state passing, no ambient authority, extern contracts, C/Rust interop | 1 |
| `gpu` | `kernel fun`, Metal launches with captures, reductions over proven monoids, AOT metallib, floats; WGSL/CUDA specified only | 2 |
| `trust` | trust report v3, proven legalization, Mono validation, content hashes, separate compilation, debug info, code size, wasm translation validation | 2 |
| `script` | `.clvs`, comptime, macros, `clever fmt`, `clever lsp`, law-quality tools | 2 |
| `packages` | multi-file packages and imports, opacity, lockfile with trust surface, hermetic builds, update review | 2 |
| `concurrency` | `suspend fun`, structured concurrency, actors, parallel `let`, deterministic simulation | 3 |
| `kernel` | Gate 1: Clever's kernel and fast checker behind a calculus interface fixed by Gate 0 | 3 (interface in 2) |
| `js` | JS printer, `unsafe` with permission tokens and refinement proofs, assembly validation feasibility | 3 |

### 0.6 Waves and dependencies

```
wave 1:  data ──┬──> bytes (Box for recursive enums, Map needs Option)
         poly ──┼──> bytes (Map<K,V> generic, yield accessors need templates)
         effects┘    effects (cap class needs data + bytes; Storage model is Map<Bytes,Bytes>)
wave 2:  gpu (needs the metal kickoff on main, poly traits for reductions)
         trust (needs Mono from poly, hashes of all Core)
         script (needs bytes for strings, poly for macro/comptime values)
         packages (needs trust's hashes)
wave 3:  concurrency (needs effects, bytes heap, poly closures)
         kernel (needs Gate 0's docs/spec/GATE0.md; interface stage K0 may start in wave 2)
         js (needs bytes heap for the JS runtime; unsafe needs poly)
```

Hard dependencies (a stage may not land before): `bytes` stage B3 (`Map`) after `poly`
stage P2; `bytes` B4 (yield accessors) after `poly` P4 (templates); `data` stage D4 (recursive
enums) after `bytes` B1 (heap); `effects` stage E3 (`cap class`) after `data` D2 and
`bytes` B3 (its `MapStorage` model is a `Map<Bytes, Bytes>`); `gpu` G3 (reductions) after
`poly` P3 (traits with laws); `trust` T3 (Mono validation) after `poly` P2; `packages` PK3
after `trust` T4 (hashes); `concurrency` after `effects` E2 and `bytes` B2.
Structural recursion (§3.7, poly) may land after P1 but its tests over recursive enums
(§3.10) land after `data` D4; until then it is tested on measures only. Everything else
runs in parallel.

### 0.7 Interfaces between the wave-1 streams

The four wave-1 streams start together. They can only do that against fixed interfaces,
which the foundation (§0.8) lands as declarations before any stream fills them in:

| Interface | Provided by | Used before the provider lands by | Interim rule |
|---|---|---|---|
| `Option<T>`, `Result<T, E>` as Core types with fixed layout and Lean mapping | foundation F5 (`data`) | bytes (`get` returns `T?`), effects (`Storage.get`), poly (trait laws) | built-in generic enums, the only generic *enums* before `poly` P2 (`Buf<T>` is the builtin generic heap type, row 3); after P2 they become ordinary `enum Option<T>` in `lib/std/prelude.clvr` with the same layout and rendering (*not done:* P2 landed, but `Option` and `Result` are still compiler built-ins and no `prelude.clvr` exists; the compiler preludes are `Clever/Prelude/*.clvr`, §15); the Lean printer keeps an explicit special case keyed by the names `std.Option`/`std.Result` that maps them to Lean `Option` and `Clever.Result` (no output change) |
| Heap and affine types: `Ty.isHeap env`, `Ty.isAffine env` | foundation F2 (`bytes`; `isAffine` with `effects`) | data (enum fields of heap type), effects (cap models) | both take the type environment and are computed once per declaration (a record or `adt` is heap or affine by its declaration); total from F2 on; heap values are rejected by every construct that does not yet handle them with `not implemented yet: heap values in <construct>` |
| Generic signatures | foundation F2 (`Ty.tvar`) | bytes (`Buf<T>`, `Map<K,V>` builtin methods), data (`Option<T>`) | builtin generic types and their methods are typed by the per-type tables in `Clever/Core/Builtins.lean` with `tvar`s instantiated by first-order matching (§3.3); user generics wait for `poly` |
| Effect bits on `Core.Func` | foundation F2 (`effects`) | poly (template effects), bytes (`partial` comptime) | every function is `{abort}` until `effects` E1 infers the bits |
| Templates | `poly` P4 | bytes (yield accessors), data (none) | bytes ships `Map.get` / `Map.set` first; `update { }` waits |

Reconciliation: when a provider lands, it replaces the interim rule and must leave every
test of the consumers unchanged; the provider runs the consumers' cases in its own branch
before landing.

### 0.8 Foundation (lands first)

Owner: `data`. Each bullet is one commit; until a construct's owner fills it in, it compiles
to `not implemented yet: <construct>`. Others start in their own new files (§0.9) until
F0–F3b are on `main`.

*As built (2026-12):* F0, F3 and F3b were never done. None of the per-owner files they plan
(`Clever/Core/Elab/<Owner>.lean`, `Clever/Core/ElabExt.lean`, `Clever/Flow/Lower/<Owner>.lean`,
`Clever/Flow/LowerExt.lean`, `Clever/Backend/LeanModel/<Owner>.lean`) exists; streams added
their arms to `Clever/Core/Elab.lean` and `Clever/Flow/Lower.lean` directly, and the only
file under `Clever/Backend/LeanModel/` is `Mem.lean`. The bullets below are the plan.

- **F0. Monads out of the hot files.** Move the elaborator's state and monad (`ElabM`,
  `St`, `FState`, `Local` and the helpers `bindLocal`, `throwAt`, …, today inside
  `Clever/Core/Elab.lean`) into `Clever/Core/Elab/Monad.lean`, and Lower's monad `M` and
  its helpers into `Clever/Flow/Lower/Monad.lean`. Pure moves, no behaviour change. This is
  what lets the owner files of F3/F3b import the monads without importing `Elab.lean` or
  `Lower.lean`.
- **F1. Grammar** of the whole wave-1 surface (§1.1, §2.1, §3.1, §4.1 grammar blocks), parsed
  to new AST constructors in `Clever/Syntax/AST.lean`. New keywords: `enum`, `value`,
  `null`, `is`, `trait`, `impl`, `operator`, `partial`, `cap`, `where`, `this`,
  `This`. Contextual: `models`, `by`, `once`, `pure`, `it`, `arena` (a keyword only before `{`,
  §2.6). New tokens: `?`, `?.`, `?:`,
  `!!`, `->`, `::` (unused, reserved; as built, `::` is not lexed as a token), byte-string literals `b"…"` and `x"…"`, string
  literals with templates. The lexer takes the **longest match**, and `?.` is one token
  only when the two characters are adjacent, so `e?.f` is always a safe call (§1.2 says
  what it means on a `Result`).
- **F2. Types and Core nodes.** `Core.Ty` gains `adt (name : String) (args : List Ty)`,
  `buf (elem : Ty)`, `tvar (name : String)`, `fn (params : List Ty) (res : Ty)
  (eff : Eff) (once : Bool)`, `cap (name : String)`, and the existing
  `record (name)` gains `args : List Ty` (existing records use `[]`; this is what types
  `data Pair<A, B>`, `Decoded<This>` and `Buf<Pair<K, V>>`). `Core.Func` gains
  `eff : Eff := {abort}` with `structure Eff where partial suspend abort : Bool`,
  deriving `Repr, BEq, Hashable` like `Ty`. `Ty.isHeap (env : TypeEnv)` (true for `buf`,
  recursive `adt`, `cap` with a heap model, and anything containing them) and
  `Ty.isAffine (env : TypeEnv)` (true for every `cap`, every `Perm` token of §11.4, and
  anything containing one: values that move like heap values but have **no** `share()`,
  §2.3, §4.4), both computed once per declaration and
  cached in `env`. `Core.Value` gains `variant`, `bytes`, `buf`, `str`, `map`, `f32`,
  `f64` for host I/O. **Every wave-1 Core `Expr`/`Stmt` constructor lands here**:
  `construct`, `tag`, `match`, `variantField` (§1.4), `bufOp` (§2.9), `traitCall`, `lam`
  (§3.8), `parReduce` (§5.5), and the statement forms they need, each with an arm in every
  existing pass that fails with `not implemented yet: <construct>`. `Core/Walk.lean`'s
  `foldExpr` becomes total over all constructors, and the other walks (`Ownership`,
  `Secrecy`, `ParOutline`, `Instantiate`, `Flow/GpuKernel.stmtsHaveGpu`, `Flow/Checks`,
  `LeanModel`, `Lower`) are routed through it or get explicit arms, so a later stream
  never breaks a pass it does not own. Wave-2/3 constructors are added the same way (one
  commit that adds the constructor and a failing arm everywhere).
- **F3. Elab extension hooks.** `Clever/Core/ElabExt.lean` (importing only
  `Elab/Monad.lean`) declares `structure ElabHooks` (one field per owner: `data`, `bytes`,
  `poly`, `effects`), each a record of functions in `ElabM` taking the core elaborator's
  `elabExpr`/`elabStmt` as arguments (open recursion, so the owner files do not import
  `Elab.lean`). `Elab.lean` dispatches every new AST constructor to exactly one hook. After
  F3 an owner edits only its own `Clever/Core/Elab/<Owner>.lean`.
- **F3b. Lower extension hooks.** The same for Lower: `Clever/Flow/LowerExt.lean`
  (importing only `Lower/Monad.lean`) declares `LowerHooks` with one record per owner,
  taking `lowerExpr`/`lowerStmt` as arguments; `Lower.lean` dispatches every new Core
  constructor to one hook, implemented in `Clever/Flow/Lower/<Owner>.lean`.
- **F4. Flow additions** (semantics in §2.4, §2.5): `TrapReason.{unwrap, outOfMemory,
  stackOverflow, recMeasure, boundary}`; `Inst.halloc`, `Inst.hfree`, `Inst.arenaEnter`,
  `Inst.arenaExit`, `Inst.stackEnter`, `Inst.stackExit`; `Inst.refAssert cond msg` (§1.5:
  an interpreter-only assertion that is never a fact, is ignored by `Flow/Facts.lean` and
  the optimizer, and prints as nothing on C, wasm and Metal); `Func.stackCost : Nat := 0`;
  `Module.limits : Limits`; pointer values in memory (§2.4). Interpreter cases are filled
  by `bytes`; C and wasm printers print `not implemented yet` until `bytes` B1.
- **F5. `Option` and `Result`.** Built-in generic enums with the layout of §1.3, Lower,
  interp, C, wasm-c and Lean cases, constructors `Some`, `None`, `null`, `Ok`, `Err` and
  the `when`/`is` forms on them (the first users of §1). Rendering per F7.
- **F6. Harness.** `tools/c_harness.py`, `tools/wasm_run.mjs` and `tools/clvsig.py` learn
  enums, `Option`, `Result`, value classes, `Bytes`, `String`, `Buf`, `Map` arguments and
  results (heap arguments are built through the runtime's exported constructors, §2.4),
  and capability parameters in model mode (§4.6: the initial model value is passed in,
  the final one read back as an extra result);
  `tests/models/expects/{data,bytes,poly,effects}.py` exist as empty registries; `tools/difftest.py`
  learns the lean skip reasons `resource trap` (§2.5) and `program fragment` (§4.2).
- **F7. Rendering** (one function, `Core.Value.render`, used by every target): unit variant
  `E.V`; payload variant `E.V(a, b)` (positional, like records); `Some(x)`, `None`,
  `Ok(x)`, `Err(e)` without a type prefix; value class `C(x)`; `Bytes` as `x"0a0b"`;
  `String` as a JSON string; `Buf` as `Buf[a, b]`; `Map` as `Map{k: v, ...}` in key order;
  `F32`/`F64` as their bit pattern, `f32:0x3fc00000` / `f64:0x3ff8000000000000` (lowercase
  hex, after NaN canonicalisation, §5.7), so Python models produce expected values with
  `struct` alone.

### 0.9 File ownership

New files have one owner each (listed per section under *Files*). The *Files* lists of §1–§11
are the plan written before the streams started. Several planned files were never created
(the per-owner `Elab/`, `Lower/` and `LeanModel/` files of §0.8, `Clever/Core/{Builtins,Drops,Unsafe,Coro}.lean`,
`runtime/clever_heap.c`, `runtime/clever_sched.c`, the `lib/std` prelude, codec, capability and
scheduler modules, and others); each stream's *Status* subsection names the files as built. Shared files follow
SPEC-v2 §9.2: any stream may edit them **only additively** (new match arms, new functions,
new table rows), in small commits, rebasing on `main` first; whoever lands second resolves
the conflict. To keep the two hot spots small:

| Shared file | Rule |
|---|---|
| `Clever/Core/Elab.lean` (2,900 lines when this was written; 9,441 at v0.2.3, since F0/F3 were never done) | after F0/F3, a stream adds at most one dispatch arm per new AST constructor; all typing logic goes into `Clever/Core/Elab/<Owner>.lean` |
| `Clever/Syntax/Parser.lean` | F1 lands the whole wave-1 grammar; afterwards only bug fixes; wave-2/3 grammar goes into `Clever/Syntax/Parse/<Owner>.lean` called from one hook per statement/expression/declaration position |
| `Clever/Core/Core.lean`, `Clever/Core/Types.lean` | F2 lands all wave-1 constructors; later additions are additive |
| `Clever/Core/{Walk,Ownership,Secrecy,ParOutline,Instantiate}.lean`, `Clever/Flow/{Checks,GpuKernel}.lean` | F2 gives every pass an arm for every wave-1 constructor; streams replace their own constructors' failing arms only (additive), e.g. `bytes` in `Ownership.lean` for use after move |
| `Clever/Flow/IR.lean`, `Clever/Flow/Interp.lean` | F4 lands all v3 instructions; `bytes` fills interp; later additions additive |
| `Clever/Flow/Lower.lean` | after F0/F3b, one hook record per owner in `Clever/Flow/Lower/<Owner>.lean`; `Lower.lean` gets dispatch arms only |
| `Clever/Backend/{C,Wasm,LeanModel}.lean` | additive arms; Lean-model helpers per owner in `Clever/Backend/LeanModel/<Owner>.lean` |
| `Clever/Driver.lean`, `Main.lean` | new passes and commands through the `Cli.<Owner>.dispatch` extension point (SPEC-v1 §2 F5) |
| `tests/run.sh`, `tools/difftest.py` | F6, then additive |
| `docs/spec/SPEC-v3.md` | the owner of the section being amended (§15) |

---

## 1. data: sum types, Option, Result and Kotlin ergonomics

Owner: `data`.

### 1.1 Surface

```kotlin
enum DecodeError { Short, NonCanonical, BadTag(val tag: U8) }

enum Pallet: U8 { System = 0, Balances = 2, Utility = 9 }      // explicit discriminants

data Account(val free: U128, val reserved: U128 = 0u128) {
  fun total(this): U128 = free + reserved                      // member function
}

value class AccountId(val raw: Array<U8, 32>)
value class Percent(val v: U32) requires v <= 100              // checked at construction

fun U64.isPow2(this): Bool = this != 0u64 && this & (this - 1u64) == 0u64   // extension

fun code(e: DecodeError): U32 = when (e) {
  DecodeError.Short -> 1u32
  DecodeError.NonCanonical -> 2u32
  is DecodeError.BadTag -> 100u32 + e.tag.toU32()             // e smart-cast in this arm
}

fun find(xs: &Array<U64, 8>, x: U64): U32? {
  for (i in 0u32 until 8u32) { if (xs[i] == x) return i }
  return null
}

fun header(b: &Bytes): Result<Header, DecodeError> {
  val n = b.getLe32(0u64) ?: return Err(DecodeError.Short)    // ?: with early exit
  val h = decodeRest(b, 4u64)?                                 // propagate Err
  return Ok(Header(n, h, flags = 0u8))                         // named argument
}
```

Grammar additions (F1):

```
decl      ::= ... | enumDecl | valueClass
enumDecl  ::= 'enum' Name typeParams? (':' IntType)? '{' variant (',' variant)* ','? member* '}'
variant   ::= Name ('(' fieldDecl (',' fieldDecl)* ')')? ('=' INT)?
valueClass::= 'value' 'class' Name typeParams? '(' 'val' name ':' type ')' ('requires' expr)* ('{' member* '}')?
dataDecl  ::= 'data' Name typeParams? '(' fieldDecl (',' fieldDecl)* ')' ('{' member* '}')?
fieldDecl ::= 'val' name ':' type ('=' expr)?
member    ::= fun                                    // `this` is the first parameter
fun       ::= ... 'fun' (recvType '.')? name ...     // extension: `fun T.f(this, ...)`
param     ::= ... | 'this' | '&' 'this' | '&mut' 'this'
            | name ':' type '=' expr                 // default value
type      ::= ... | type '?'                         // Option<type>
expr      ::= ... | 'null' | expr '?.' name ('(' args ')')? | expr '?:' expr
            | expr '?' | expr '!!' | expr 'is' qualName
            | 'when' '(' expr ')' '{' whenArm+ '}'
whenArm   ::= (pattern (',' pattern)* | 'else') '->' expr
pattern   ::= qualName                // unit variant or constant
            | 'is' qualName           // payload variant, smart cast
            | literal
```

`return`, `break` and `!!` are expressions of type `Nothing` (they never produce a value),
so they may appear as the right operand of `?:` and as `when` arm bodies. `Nothing` is not
writable in source.

### 1.2 Typing

- **Enums.** `enum E { V1, V2(val f: T), ... }`, at most 2^16 variants, variant names unique
  in `E`, used as `E.V`. A payload variant is also a type, `E.V`, which only a smart cast
  produces; its fields are read as `x.f`. An enum with all unit variants may declare a
  repr type (`U8`..`U32`) and explicit discriminants (all or none; distinct; each fits the
  repr; default 0, 1, 2, ...; explicit discriminants need the repr type). `e.discriminant`
  and `E.fromDiscriminant(n): E?` exist for every enum whose variants all have no fields;
  their type is the repr type, else the tag type of §1.3 (`U8` or `U16`). `data` (records) stay as they are: one variant, fields `val`.
- **`when (s) { arms }`.** The subject is evaluated once. Arms are tried in order; the
  first match runs and no other arm body is evaluated (lazy arms). Patterns: a unit variant
  `E.V`; `is E.V` for a payload variant; integer, `Bool` or enum-constant literals. The
  `when` must be **exhaustive** (every variant, or both `Bool`s, covered, or an `else`) in
  statement and expression position alike; an unreachable arm (variant already covered) is
  an error. The arms' types must be equal, with `Nothing` arms ignored. The v0 subject-less
  `when { c -> e }` is unchanged.
- **Smart casts.** Inside an arm `is E.V`, and in the then-branch of `if (x is E.V)` or
  `if (x != null)`, the subject has the narrowed type (`E.V`, or `T` for `T?`), and in the
  rest of a block after `if (x == null) <diverging>` or `if (x !is E.V) <diverging>`. A
  branch is *diverging* when its last statement is `return`, `break`, or an expression of
  type `Nothing`. Smart casts apply only to a name
  that cannot change in the scope: a `val`, a by-value parameter, or a `&` parameter; never
  a `var` or `&mut` parameter (error: `smart cast impossible: x is mutable; bind it with
  val first`). This is a syntactic rule on the arm, branch or block; there is no flow
  analysis beyond it. Conditions compose (2026-11-13): `a && b` narrows by both when true
  and `a || b` by both when false (so `if (x == null || y == null) return` unwraps both
  afterwards), `!a` swaps the cases, and the right operand of `a && b` / `a || b` sees the
  narrowings of `a` being true / false, since it runs only then (`x != null && x > 0`,
  `x == null || x < 0`; `tests/cases/adt_narrow_logic`).
- **`T?`** is `Option<T>`. `null` has type `T?` for the expected `T?` (from an annotation,
  parameter, return type or the other branch; in `if`/`when`, a branch that is exactly
  `null` is elaborated after the other branches, whose type is then the expected one);
  with no expected type it is an error.
  `Some(x)`/`None` are the same values. `T??` is an error; `Option<Option<T>>` is allowed.
  An expression of type `T` where a `T?` is expected is `Some(e)` (so `return i` in a
  function returning `U32?`); this is the only implicit conversion, and it applies only
  where the expected type is exactly `T?`.
  `x?.f` is `when (x) { null -> null; is Some -> Some(x.value.f) }`, likewise `x?.m(args)`
  (args evaluated only when `x` is not null); when `x.value.f` is itself optional, the arm
  is `x.value.f`, not `Some(..)` of it, so a chain `a?.b?.c` stays `C?`. `?.` is defined only on `T?`; on a `Result`
  it is the error `?. needs an optional value; to propagate the error and then read the
  field, write (e?).f` (the common decoder idiom is `(T.decode(b, off)?).value`).
  `x ?: e` is `x`'s value when not null, else
  `e`; its type is `T` (`e : T` or `Nothing`). `x!!` is the value or the trap `unwrap`.
- **`Result<T, E>`** has variants `Ok(val value: T)` and `Err(val error: E)`. Postfix `e?`
  on `e : Result<T, E>` inside a function whose result type is `Result<U, E>` (the **same**
  `E`, no conversion) is the value on `Ok` and `return Err(error)` on `Err`; on
  `e : T?` inside a function returning `U?` it is the value or `return null`. Any other
  context is an error naming the required result type. `r!!` on a `Result` traps `unwrap` on
  `Err`. Methods from the prelude: `isOk`, `isErr`, `ok(): T?`, `mapErr { }` (needs poly
  templates), `unwrapOr(d)`; `isSome`, `isNull`, `unwrapOr(d)` on `T?`. `unwrapOr(d)` is a
  method call: `d` is evaluated (after the receiver) whether or not it is used; `x ?: d`
  is the lazy form.
- **`when` on `Bool` and integers.** A subject of type `Bool`, `U*` or `I*` takes literal
  patterns (and names of constants); a `when` on `Bool` is exhaustive when both values are
  covered, on an integer only with `else`. A pattern equal to an earlier one, and an `else`
  after full coverage, are unreachable-arm errors.
- **Malformed input is rejected, not trapped.** Every standard decoding API (§2.2
  `getLe32`, `fromUtf8`, `E.fromDiscriminant`, derived decoders §3.6) returns `T?` or
  `Result`; none traps on its input. `clever checks --input` (this stream) lists every trap
  site whose condition depends on bytes received through an `export`'s parameters
  (data-dependence from the parameter through Flow), so a decoder that still traps on
  malformed input is visible; `@noabort` (§4.3) turns that into a compile-time obligation.
- **Data-class `copy`** exists (`r.copy(f = v)`); v3 extends it to enum payload variants
  under a smart cast (`e.copy(tag = 1u8)` has type `E`) and to value classes.
- **Named and default arguments.** At a call (functions, constructors, `copy`), positional
  arguments come first, then named ones `name = e`; each parameter at most once; a
  parameter without an argument takes its default or is an error. **Evaluation order is
  the order the arguments are written**, then defaults in parameter order. A default is an
  expression over constants and *earlier* parameters, type-checked once at the declaration
  and copied into each call (so it is visible in Core). `extern` and `export` functions may
  have defaults (call side only; the ABI is unchanged). Function-typed parameters (§3.5)
  may not have defaults.
- **Extension and member functions.** `fun T.f(this, ...)` declares `f` for receiver head
  `T` (`U64`, `Array`, `Bytes`, a `data`, an `enum`, a value class, or a generic head
  `Buf<T>` with poly). The receiver parameter is `this` (by value), `&this` or
  `&mut this`; inside, fields are reachable unqualified. Members written inside a `data`,
  `enum` or `value class` body are extension functions of that type. `x.f(args)` resolves
  by the type of `x`, the same in every position (an argument, an operand, a condition, a
  law, ..): a field of function type (§3.5); a method `f` of a trait `x`'s type implements
  (or of its bounds); extension `(head(typeof x), f)`; a builtin method of `x`'s type. A
  method may have any name: `sub`, `len` or `parse` of a record is the record's method.
  Declaring an extension whose name is a builtin method of that head (`copy` of records,
  value classes and enums, `discriminant` of enums), or two extensions with the same head
  and name, is an error at the declaration. The compiler's own desugarings (a string template,
  derived code) call the builtin methods whatever the program declares. No implicit borrowing
  beyond the v0 rule: a `&this` receiver borrows the place `x`, a `&mut this` receiver needs a
  writable place.
- **Value classes.** `value class C(val v: T)`: a distinct type with exactly the
  representation of `T` (Flow, C, ABI, Lean `structure` with one field). No implicit
  conversion either way; `C(e)` constructs, `c.v` reads. Its `requires` clauses are checked
  at every construction (trap `precondition failed`, SPEC-v1 §6) and become facts about
  `c.v` wherever a `C` is in scope (v2 fact set). `==` exists when `T` has it. Because
  those facts remove checks, **every way a `C` can come into existence checks the
  invariant**, not only the written constructor:
  - export parameters of a type containing `C` (and host-built `Buf<C>`): checked at
    export entry, trap `boundary`;
  - results of externs and capability members (`--caps=host`): checked on return, trap
    `boundary`;
  - derived `decode` (§3.6): checked, a violation returns `Err(DecodeError.Invalid)`,
    never a trap; derived `Arbitrary` generates through the checked constructor;
  - `copy`, `by` delegation (§3.4) and every generated function that builds a `C` go
    through the checked constructor;
  - `store<C>` in `unsafe` code (§11.4) is a refinement obligation of the unsafe block.
  A `C` with no `requires` costs nothing at these points. Enum tags and `Bool` bytes
  received through an export are validated the same way (§1.3).
- **Equality.** `==` / `!=` on enums, records and value classes is structural (same
  variant, fields equal in order) and exists exactly when every field type has `==`. After
  `poly` lands it is the `Eq` instance that `@derive(Eq)` generates; before, builtin. A
  user `impl Eq` replaces it; the Lean model's `==` is always the Clever `Eq` method
  (§1.4, §3.8).

### 1.3 Semantics and layout

Values of an enum are aggregates like records. **Layout** (in `Core.Types`, the single
source of truth): tag width `t` = repr width if declared, else `U8` for at most 256
variants, else `U16`; the tag is at offset 0 and holds the discriminant (declared, or the
variant's index). Payload offset `p = alignUp(t, a)` where `a` is the largest alignment of
any payload field; each variant's fields are laid out from `p` like a record; size =
`alignUp(p + max payload size, max(t, a))`; alignment `max(t, a)`. Every byte not belonging
to the current variant's fields is **zero** (a constructor writes the whole object), so
exported enum memory is deterministic. `Option<T>` and `Result<T, E>` use exactly this
layout (no niche optimisation in v3: layout must be computable without knowing which
values are impossible). An enum value received from the host (export parameter, extern
or capability-member result) is **validated** before use: its tag must be a declared
discriminant and every `Bool` byte inside it 0 or 1, else trap `boundary` (otherwise an
out-of-range tag would fall through the dispatch into the last arm and read the
payload of the wrong variant, a value the Lean `inductive` cannot represent). Padding
bytes of received values are not read and need not be zero.

A scalar `Bool` parameter of an `export` (passed by value, not in memory) is made valid
instead of checked: 0 is `false` and every other value is `true`, which is what C does when
an integer is passed for a `bool`. On the C and LLVM targets the host's own `bool` does it; on
wasm and JS, where the host hands over a 32-bit integer, the export starts with one compare
with 0 (`Legalize.checkExportBools`), for `Secret<Bool>` too, without a branch. So such a
parameter costs no `boundary` trap and an export that takes one can be `@noabort(strict)`
(§4.3) on every target. (Up to 0.4.2 wasm and JS trapped `boundary` on a value above 1, and
wasm passed a `Secret<Bool>` on as it came.) A `Bool` in memory (`&Bool`, a record, an array,
an enum payload) and a `Bool` result of an `extern` are still checked.

Evaluation: constructor arguments left to right (as written, §1.2), then the object is
built. `when`: subject, then patterns in order (literal patterns compare, variant patterns
test the tag), then the chosen body. `x?.m(a)`: `x`, then the test, then `a` and the call.
`?:`: left, test, right only if null. `e?`: `e`, then test. `!!`: operand, then the test and
trap. A value-class `requires` is evaluated after the argument and before the object
exists. No new trap besides `unwrap`, `precondition failed` (value classes) and the traps
of the expressions involved.

### 1.4 Lowering

| Stage | Lowering |
|---|---|
| Core | `Expr.construct ty variant args`, `Expr.cases ty scrut arms default` (each arm: the variant numbers it matches and its body; `match` is a Lean keyword, and a tag test is a `cases` with two arms, so there is no separate `Expr.tag`), `Expr.variantField ty e variant i` (unchecked; only under a smart cast, on the smart-cast name itself, so no binder is needed), `Expr.unwrapFail ty pos` (the trap `unwrap`). `?.`, `?:`, `?`, `!!`, `is`, `==` on enums, defaults, named arguments and extension calls are desugared by Elab into these and ordinary calls; Core has no Kotlin sugar |
| Flow | An enum value lives in memory (`alloca`), like a record; construct = `memset 0` + tag store + field stores; `match` = tag load + one `switch` on the tag when there are three branches or more (an `ite` chain in arm order otherwise; the last arm of an exhaustive `when` is the switch's default, §6.15); field read = load at the variant's offset. By-value enum parameters and results use the record ABI (pointer / `sret`) |
| interp | nothing new (Flow loads, stores, branches) |
| C | as records; tag as `uint8_t`/`uint16_t`/repr type |
| wasm-c | as records |
| wasm-direct | skip (frozen); whatever compiles through its record path may pass |
| lean | `enum E` ↦ `inductive E` with the same constructors (variants with fields first: Lean's runtime limits the tag of a constructor with fields to 244; the order means nothing else), `deriving Repr, DecidableEq, Inhabited`, plus `BEq` derived **only** when `==` is the structural (derived or builtin) one; with a user `impl Eq` the model's `BEq` instance is that impl's method (§3.8); `variantField` ↦ `match x with \| C _ f _ => f \| _ => default`; `Option` ↦ Lean `Option`; `Result` ↦ `Result ε α` (`ok`/`err`, defined in the model prelude, inside the model's namespace; Lean's `Except` stays reserved for traps); `when` ↦ an `if` chain in arm order whose conditions are `match` tests of the frozen subject; value class ↦ one-field `structure`; `discriminant`, `fromDiscriminant` and `==` are desugared by Elab, so the model needs nothing for them; `unwrap` trap ↦ `throw Trap.unwrap` |

### 1.5 Proven, tested, trusted

| Claim | Status |
|---|---|
| Exhaustiveness, smart-cast soundness (a `variantField` is read only under its tag) | tested (Elab is not proven). *Designed, not built* (§1.8): `Inst.refAssert` does not exist, so today this rests on Elab's tests alone. The design: the interpreter reports reading a field of another variant as an **error**: Lower emits `Inst.refAssert (tag == V)` before every `variantField` in every build, the interpreter (which `tests/run.sh` runs on every case) fails on it, and it is never a fact and never reaches C, wasm or Metal, so an Elab bug cannot become a dropped check or `__builtin_assume` |
| Enum tags and `Bool` bytes from the host are valid | checked (trap `boundary` at the boundary, §1.3); a `Bool` parameter passed by value is normalized (nonzero is `true`), tested on wasm and JS by `tests/effects/noabort_bool.mjs` |
| Value-class invariants hold for every value in scope | checked at every entry point listed in §1.2; tested (planned as `adt_vc_boundary_*`, which does not exist at v0.2.3) |
| Layout identical on all targets | tested (`tools/clvsig.py` round-trips every enum case across C and wasm) |
| `?`, `?.`, `?:` desugaring equals its definition | tested by `tests/cases/adt_sugar` (one file) comparing with the hand-written `when` |
| Lean `inductive` equals Flow layout semantics | tested (lean target) |

### 1.6 Required tests

`tests/cases/adt_*.clvr` with models in `tests/models/expects/data.py`: unit, payload and repr
enums (max discriminant, 256 and 257 variants: tag width change); every pattern kind;
exhaustive `when` as statement and expression; lazy arms (a trapping arm not taken); smart
casts in `when`, `if (x is ..)`, `if (x != null)`, after `if (x == null) return`; `?.` chains
with a null in the middle; `?:` with `return`, `break` and a value; `?` on `Result` and on
`T?`; `!!` on null and on `Err` (trap); `copy` on a variant; named arguments in every
order with side-effecting argument expressions (evaluation order observable through a
`&mut` counter); defaults referring to earlier parameters; extension functions on `U64`,
arrays, records, enums with `this`, `&this`, `&mut this`; value classes with and without
`requires` (trap). Enums and `Option`/`Result` as `export` parameters and results on C and
wasm-c, including an out-of-range tag and a `Bool` byte of 2 passed by the host (trap
`boundary`); `adt_vc_boundary_*` (planned; no such case exists at v0.2.3, only
`adt_vc_facts`): a value class with `requires` used as an index, received
through an export parameter, an extern result and a derived decoder with a violating
value (trap `boundary`, trap `boundary`, `Err`). `err_adt_*.clvr`: non-exhaustive `when`,
unreachable arm, smart cast of a `var`, `null` without expected type, `T??`, `?.` on a
`Result` (message suggests `(e?).f`), `?` with a different `E`, `?` outside a
`Result`/`Option` function, field access without smart cast, duplicate extension,
extension shadowing a builtin method, default referring to a later parameter, duplicate
named argument, discriminant out of repr range, 65,537 variants. The derived-decoder
property (zero trap sites) is tested in §3.9.

### 1.7 Files and stages

Files (planned; none of the four `Data.lean` files was created, §0.9: the work went into
`Elab.lean`, `Lower.lean` and the existing backends): `Clever/Core/Elab/Data.lean`, `Clever/Flow/Lower/Data.lean`,
`Clever/Backend/LeanModel/Data.lean`, `Clever/Cli/Data.lean` (`clever checks --input`),
`tests/cases/{adt,err_adt}_*`, `tests/models/expects/data.py`.

| Stage | Content |
|---|---|
| D0 | foundation F1–F7 (§0.8) |
| D1 | enums, `when`, smart casts, equality, layout, all four backends |
| D2 | `T?`, `?.`, `?:`, `!!`, `Result`, `?`; prelude methods |
| D3 | named and default arguments, extension and member functions, value classes, `copy` on variants, `clever checks --input` |
| D4 | recursive enums (needs `bytes` B1): a field whose type mentions the enum being declared is stored as a heap cell (RC, §2.3); the enum becomes a heap type; layout of the field is one pointer. No user-visible `Box`. Drops of recursive types are iterative (§2.4) |

### 1.8 Status (stream `data`, 2026-11-11)

**Built (D1, D2, D3):** enums, `when`, smart casts,
`Option`/`T?`, `Result`/`?` and the sugar (§15, 2026-11-10); and now:

- **Named and default arguments** on functions and record constructors. A default is an
  expression over constants and the earlier by-value parameters (fields), type-checked once
  at the declaration (`checkDefaults`); a default that names a later parameter, a default on
  a borrowed parameter, and a missing argument without a default are errors. A call that
  leaves arguments out evaluates the written ones in source order into temporaries (borrowed
  ones as places), then each missing default in parameter order, elaborated in a scope that
  holds only the earlier parameters' temporaries (the caller's locals are invisible), so
  Core shows the default copied into the call (`elabWithDefaults`). Calls that give every
  argument are elaborated exactly as before. Defaults on enum variant fields, on generic
  records and generic enum variants, and on generic functions and templates (stream `core-gaps`,
  2026-11-11; named arguments and skipped middle defaults are accepted; a default whose type mentions a type
  parameter not fixed by the written arguments or the expected type fixes it) are built the
  same way (`tests/cases/{adt_variant_defaults,poly_defaults}`, `err_poly_default_later`,
  `err_adt_variant_default_type`).
- **Extension and member functions** `fun H.f(this | &this | &mut this, ..)` for every head:
  `U8`..`U128`, `I8`..`I128`, `Bool`, `Array` (the receiver type written in full,
  `fun Array<U32, 4>.sum(&this)`), `Bytes`, `Buf`, records, value classes, enums, `Option`
  and `Result`. Members written in a `data`, `enum` (after the variants) or `value class`
  body are lifted by the parser to the top-level functions `H$f` (`Decl.expandMembers`).
  Inside a function whose receiver is a record or value class, a field is reachable
  unqualified; it hides a constant of the same name (locals hide it). A duplicate extension
  and an extension named like a built-in method of its head (`U64.toU32`, `copy`, the slice
  and `Buf` methods, ...) are errors at the declaration. Unqualified method calls on `this`
  are also resolved in all `this` scopes (member functions, extension functions, inherent and
  trait `impl` blocks, and receiver lambdas) after existing lookup precedence (locals →
  template parameters → builtins/primitives → in-scope top-level declarations →
  `this.m(args...)`; a top-level declaration silently wins on collision, and `this.m(...)`
  disambiguates).
- **Value classes** `value class C(val v: T) requires .. { .. }`: a distinct one-field record
  type (`C(x)` renders like a record). Every construction (`C(e)`, `copy`) goes through the
  generated checked constructor `C$new` whose `requires` are the class's (trap
  `precondition failed`); a class without `requires` costs nothing. `==` and `!=` are
  structural on records and value classes (new for records too) and on enums with record
  fields.
- **`copy` on an enum payload variant** under a smart cast (`e.copy(tag = 1u8)`, type `E`).
- **Enums, `Option`, `Result` and value classes at `export` boundaries** (F6 for `data`),
  by value, `&` and `&mut`, as parameters and results, on interp, C, wasm-c, wasm-direct and
  the Lean model. They cross with the §1.3 layout (by-value aggregates are pointers, an
  aggregate result an `sret` pointer). An export whose parameters hold an enum is lowered as
  a checking wrapper (like a function with `requires`) that loads every tag the host passed
  and every `Bool` byte inside the current variant's payload, and traps `boundary` on a tag
  that is no discriminant or a byte above 1 (`Lower.checkHostValue`; padding and other
  variants' payloads are not read). A value class with `requires` inside an export parameter
  (directly or in record fields) is checked by `C$$ok(x.v)`, a generated function holding the
  conjunction of the clauses, as a `Requires` with `boundary := true` (trap `boundary`; the
  Lean model's `chkBnd` and `Trap.boundary`). New trap reason `TrapReason.boundary`
  (`invalid value at a boundary`).
- **Harness:** `tools/clvsig.py` has an independent model of the §1.3 layout (`Layouts`):
  enums (declared reprs and discriminants), `Option`, `Result`, `T?`, value classes and
  records holding them cross the C and wasm harnesses as their bytes, encoded from and
  decoded back to the `clever run` syntax; a byte list given for such a parameter is passed
  as it is (what a host may send). `clever run` reads enum arguments (`E.V(..)`, `Some(x)`,
  `None`, `Ok(x)`, `Err(e)`).
- **`clever checks --input`**: only the surviving trap sites whose condition is
  data-dependent on the parameters of an export (`Flow/InputDeps.lean`: a may-analysis,
  flow insensitive inside a function, memory as one cell, a fixpoint over calls; control
  dependence is not followed). Tested by `tests/checks/run.sh` on C and wasm.
- Tests: `adt_named`, `adt_ext`, `adt_value`, `adt_copy`, `adt_boundary` (with
  `adt_boundary.native.expect`: out-of-range tags, a `Bool` byte of 2, an invalid value
  class, garbage in padding and in other variants' payloads), and the errors
  `err_adt_{default_later,default_borrowed,default_type,missing_arg,named_twice,
  ext_duplicate,ext_builtin,ext_field_unqualified,value_two_fields,value_mixed,copy_nocast,
  extern,vc_extern}`. Models in `tests/models/expects/data.py`.

**Value-class invariants as facts (2026-11-13, `lang-data`).** Every value of a value class
with `requires` was built by `C$new` or checked at the boundary (`C$$ok`), so inside a function
taking one by value or by `&` (not `&mut`) Lower loads its field once at entry, reads `c.v` as
that local, and lowers the class's `requires` over it as ghost code (SPEC-v2 §1.3, as a
function's own `requires`): the fact engine then removes the checks the invariant implies
(`Percent(v) requires v <= 100`: `table[p.v]` on an `Array<_, 101>`, `100 - p.v`). Lower only;
the interpreter and the Lean model are unchanged. `tests/cases/adt_vc_facts` (all targets),
pinned in `tests/perf/expect/checks.toml` (14 trap sites without the facts, 9 with them).

**Not built (remaining for `data`):**

- **The representation of `T`** for a value class in Flow, C and the ABI: a value class is a
  one-field record, so it is passed by pointer like one (a `Percent` export parameter is a
  pointer to 4 bytes, not a `uint32_t`). The Lean model's one-field `structure` is built.
- **Value-class invariants as facts** beyond parameters: a value class read out of a record
  field, an array element, an enum payload or a local holds its invariant too, but its field
  is a load there and the fact is not stated (parameters are built, below).
- **Boundary checks on extern and capability-member results** (`--caps=host`): an extern
  whose signature holds an enum, `Option` or `Result` is rejected (`not implemented yet`,
  `err_adt_extern`). A value class with `requires` inside an array, an enum, `Option` or
  `Result` export parameter is rejected likewise. Derived `decode`/`Arbitrary` (§3.6),
  `by` delegation (§3.4) and `store<C>` in `unsafe` (§11.4) are their owners' work and must
  build a `C` through `C$new`.
- The host checks of an export run on internal calls of that export too (they are part of
  its wrapper, as `requires` are); they always pass there.
- The `Inst.refAssert` before every `variantField` (§1.5),
  enum constants, and the 65,537-variant error test.

**Built (D4, stream `lang-data`, 2026-11-12): recursive enums and heap values in enums.**

- **Declaration.** A field of an enum whose type mentions an enum being declared (the enum
  itself, or one whose declaration is in progress: `enum Rose { Node(val v: U64, val kids:
  Forest) }` with `enum Forest { Empty, More(val first: Rose, val rest: Forest) }` boxes
  `Forest`'s fields) is *boxed* (`FieldDef.boxed`): the variant holds an 8-byte pointer to a
  heap cell, a block with the §2.4 header whose value starts at offset 32. Generic recursive
  enums (`List<T>`, `Tree<T>`) box at the declaration and every Mono instance keeps it. A
  boxed field's type is an enum, `Option`/`Result` or a generic record (an array, buffer or
  tuple of the enum is `not implemented yet`); a recursive enum needs a variant without a
  boxed field (`err_adt_rec_no_base`), and a non-generic record cannot hold an enum that is
  being declared (`err_adt_rec_record`). No `Box` is written anywhere.
- **Heap enums.** An enum with a boxed field or a field of a heap type (`Bytes`, `String`,
  `Map`, `Set`, a heap record, another heap enum) is a heap type (`RecordEnv.isHeapEnum`;
  §2.3): it lives in memory like any enum, moves (a moved-out value keeps the shared empty
  block at every offset any variant holds a handle, `RecordEnv.resetOffsets`, so its drop
  releases nothing), and is dropped and shared by generated functions
  (`Flow/HeapEnum.lean`: `clv$hdrop$i`, `clv$hshare$i`, `clv$hrel$i`), one family per type,
  dispatching on the tag. Construction evaluates the fields left to right (a boxed one into
  a temporary), then allocates the cells in field order (`halloc(32 + size)`, count 1, the
  value moved in), then writes tag and fields. A record holding a heap enum is a heap record.
- **Shared cells of payload-free variants** (stream `perf`, 2026-11-13). A boxed field whose
  value is a variant without fields (`Leaf`, `Nil`, `Empty`) gets no block: such a value is its
  tag and zeros (§1.3), always the same, and a cell is never written after construction
  (payloads are `val`). The module has one immortal cell per payload-free variant of each
  cell type (`clv$nil$<cell>$<variant>`, a data segment: the §2.4 header with `rc = 2^62`, then
  the value), and construction tests the boxed temporary's tag and stores that cell's address
  instead of `halloc`ing (`HeapEnum.nilCells`). Sharing, releasing (`clv$cell$rel`) and reading
  it are those of any immortal block, so the only observable change is the accounting: such a
  field costs nothing (a tree of `n` nodes is `n - 1` cells, not `2n`; a list of `n` conses
  `n - 1`). Tested on every target by `adt_rec_nil` (the `out of memory` point of a list
  under a 1 MiB limit pins the accounting; tags 1 and 2 between payload variants; shares,
  equality and `Show` of shared cells) and all the `adt_rec_*` cases.
- **Iterative drops (§2.4).** Releasing a value pushes each boxed cell whose count reaches 0
  on a worklist threaded through the cells' `flags` words (the content type's number in the
  `cap` word); `clv$cells$drain` pops, releases the contents (pushing their cells) and frees,
  so the real stack is constant: a chain or degenerate tree of 10^6 cells is dropped on
  interp, C, wasm-c and JS (`adt_rec_deep`, its 10^6 calls in `adt_rec_deep.native.expect`;
  the reference interpreter and the Lean model run the 3000-cell calls).
- **Fields are places.** Under a smart cast, a field of a heap type is the place
  `Place.variantField` (read-only): borrowed (`&x.tail`), shared (`x.tail.share()`, and
  `share()` of any heap record or heap enum), read through (`m.body.len`, `m.body[i]`), and
  matched in place (`when (x.tail)` / `x is ..` on a heap place do not move it). Moving it
  out is the error `cannot move field f out of its enum value` (`err_adt_rec_move_field`);
  `copy` shares the fields it keeps. The `?:`, `!!`, `?` sugar moves a payload out of an
  owned value (the value keeps the empty block there; a boxed payload is shared instead).
- **Equality and derive.** `==` on a heap enum goes through its `Eq` impl (`@derive(Eq)`;
  without one it is an error naming the fix, `err_adt_rec_eq`); `@derive(Eq, Ord, Show)` work
  on recursive and generic recursive enums (their generated methods are structurally
  recursive). `Codec` on heap enums: §3.11 (needs heap values in `Result` payloads).
- **Lean model.** A recursive enum is an `inductive` (mutually recursive ones in a `mutual`
  block, `Inhabited` written by hand there); `DecidableEq` is derived except for nested
  inductives (`Tree` with `Forest` of `Tree`), which Lean cannot derive, and types holding
  one; `Render` is a `partial def`. A `when` on a heap enum variable is a Lean `match` whose
  arms bind the fields, so structural recursion is Lean structural recursion and laws are
  proved by induction (`adt_rec_laws`).
- Not built: heap enums at the host boundary, in constants, arrays and tuples (`not
  implemented yet`), recursive enums as `Buf` elements, destructuring a payload variant.
- **Heap values in `T?` and `Result` (2026-11-12).** `Bytes?`, `String?`, an optional heap
  record or heap enum, and `Result<T, E>` with heap `T` or `E` are heap enums like any other
  (built-in `Option`/`Result` at heap arguments): constructed, moved, matched, reassigned and
  dropped by the generated functions above; `String.fromUtf8(b)` is an ordinary `String?`, and
  `first()`/`last()` of a map or set with `Bytes`/`String` keys return a copy of the key. A
  smart cast `x != null` (or `x == null` then `return`) of a local whose payload is a heap value
  does not move it: `x` used as a receiver or a place (`x.len`, `x[i]`, `x.share()`, `&x`)
  stands for the payload in place (`Place.variantField`, `Elab.unwrapHeapRecv`), and `x` read as
  a value moves the whole local. `x?.f` / `x?.m(..)` on such a local reads in place too (the
  local is not moved); on any other expression the temporary's payload is moved out. `?:`, `!!`
  and `?` move the payload out (§1.8 D4). Tested on interp, C, wasm-c, JS and the Lean model
  (`tests/cases/adt_heap_opt`). Not built: `?.` on a heap optional *field* (`r.a?.len` is the
  error `cannot move field a`; match it first), and heap optionals at the host boundary.
- Tests: `adt_rec_{list,tree,expr,deep,laws,nil}`, `adt_heap_fields`, `err_adt_rec_*` (models in
  `tests/models/expects/data.py`); `err_heap_record_enum` became the positive `adt_heap_fields`.

---

## 2. bytes: heap, memory model and collections

Owner: `bytes`.

### 2.1 Surface

```kotlin
@limits(heap = 64 MiB, stack = 1 MiB)                 // per program; consensus code states it

fun encodeCompact(out: &mut Buf<U8>, n: U64) {         // growable borrow
  if (n < 64u64) { out.push((n << 2).truncU8()) } else { ... }
}

fun events(n: U32): Bytes {
  var b = Bytes()                                      // owned, empty, no allocation yet
  for (i in 0u32 until n) { b.pushLe32(i) }
  b                                                     // moved out
}

fun twice(b: Bytes): (Bytes, Bytes) {
  val c = b.share()                                    // O(1): second reference, rc = 2
  (b, c)
}

fun total(m: &Map<AccountId, Account>): U128 {
  var t = 0u128
  for ((k, a) in m) { t = t + a.free }                 // ascending key order
  t
}

fun greet(name: String, n: U32): String = "hello ${name}, you have $n messages"

fun scratch(input: &Bytes): U64 = arena {             // everything allocated here is freed at once
  val parts = split(input)                             // heap values may not escape
  parts.len
}
```

Grammar additions: types `Buf<T>`, `Bytes`, `String`, `Map<K, V>`, `Set<K>`; literals
`b"text"` (Bytes from UTF-8 text with `\n \t \\ \" \xHH` escapes), `x"0a0b"` (Bytes from
hex), `"..."` (String, templates `$name` and `${expr}`, `\$` for a dollar); `arena { }`;
`for (x in e)` and `for ((k, v) in e)` over `Buf`, `Bytes`, `Map`, `Set`; the declaration
attribute `@limits(heap = N unit, stack = N unit)` with units `B`, `KiB`, `MiB`.

### 2.2 Types and APIs

- **`Buf<T>`**: an owned, growable, copy-on-write sequence of `T` (any value type except
  borrows; heap `T` allowed). Logic meaning: `List<T>` (Lean `Array T`, §2.9).
- **`Bytes`** in value position is `Buf<U8>`. In a **parameter position `&Bytes` and
  `&mut Bytes` keep their v1 meaning**: a borrowed byte view `(ptr, len)` of fixed length
  (`Slice<U8>`), with v1's ABI. The 192 uses in `lib/`, `tests/` and `examples/` keep
  their meaning (SPEC-v1 §1.2 rule 7). An owned `Bytes` is a byte place, so it can be
  passed to them; passing it as `&mut Bytes` **first makes it unique** (§2.3).
  To grow a buffer through a borrow, the parameter is `&mut Buf<U8>` (or `&mut Buf<T>`).
  `&Buf<T>` is a read borrow of the handle (rarely needed; `&Slice<T>` is preferred).
- **`String`**: `value class String(val utf8: Bytes) requires isUtf8(utf8)` in
  `lib/std/string.clvr` (as built: a builtin type erased to `Bytes` after Elab,
  `Core/Strings.lean`, with its formatters in `Clever/Prelude/text.clvr`, §2.12, §15), so every construction validates (§1.2: `String(x"ff")` traps
  `precondition failed`; a literal is validated at compile time). Literals and templates
  build it without a run-time check (their bytes are valid by construction, and the
  elaborator proves `isUtf8` of each piece's formatter output by a lemma of the prelude);
  `String.fromUtf8(b: Bytes): String?` validates; `s.len` is the byte length; `s.utf8` the
  bytes (a second reference; of a string that is not in a variable, `mk().utf8`, the string
  is held in a temporary dropped at once, and `s.utf8.len` is `s.len`, a read that is not a
  share of `s`); `codepoints()` iterates `U32`s; `==`, `compareTo` (bytewise = codepoint order).
  No indexing by character.
- **`Map<K, V>`**: ordered map; iteration in ascending key order; `K` must have the builtin
  order (integers, `Bool`, `Bytes`/`String` lexicographic, arrays, records, enums and value
  classes lexicographically by fields, variants by discriminant) or, after `poly`, an `Ord`
  impl whose total-order laws are proven (§3.4; the sortedness lemmas of §2.10 depend on
  them). Floats are never keys (they have no `Ord`, §5.7). **No hash map exists in v3**
  (deterministic iteration, no hash-flooding). `Set<K>` is `Map<K, Unit>` with set
  methods.
- **Affine elements.** `Buf`, `Map` and `Set` take only non-affine element, key and value
  types (`Ty.isAffine` false: no capabilities, no `Perm`; ordinary heap types are fine,
  since `share()` is defined on them). Operations that return
  a second reference to an element (`get`, `resize(n, fill)`, `copyRange`, `toBuf`,
  `Map.get`) would otherwise duplicate an affine value.

| `Buf<T>` / `Bytes` method | Result | Traps |
|---|---|---|
| `Buf<T>()`, `Buf<T>.withCapacity(n)`, `Bytes()`, `Bytes.zeros(n)` | new value | `out of memory` |
| `b.len` | `U64` | |
| `b.get(i)` | `T?` (a `share` for heap `T`) | |
| `b[i]`, `b[i] = v` | element; write needs a `var`, a `&mut Buf` or a `&mut` record field | `index out of bounds` |
| `b.push(v)`, `b.append(s: &Slice<T>)`, `b.resize(n, fill)` | `Unit` (`append` also takes a value that is not a place, such as `b"\r\n"` or a call's result: it is appended from a temporary the statement drops; 2026-11-13, `tests/cases/heap_append_value`) | `out of memory` |
| `b.pop()` | `T?` | |
| `b.truncate(n)`, `b.clear()` | `Unit` (truncate to `min(n, len)`) | |
| `b.swap(i, j)` | `Unit`: exchanges elements `i` and `j` (`i` checked first, then `j`; then the block is made unique). The elements move: no reference count changes for heap elements (`SliceOp.bufSwap`, every backend and the Lean model; 2026-11-15) | `index out of bounds` |
| `a.swapWith(i, b, j)` | `Unit`: exchanges `a[i]` and `b[j]` of two buffers of one type with different roots (`b` writable; one root is rejected, use `swap`); `i < a.len` checked first, then `j < b.len`, then both blocks made unique (`a` first). A move, as `swap` (`SliceOp.bufSwap` with two places, every backend and the Lean model; 2026-11-16) | `index out of bounds` |
| `b.resizeUninit(n, fill)` (unsafe code only, §11.4) | `Unit`: `resize(n, fill)` in the reference semantics (interpreter, Lean model, kernel); compiled code (C, wasm, JS) leaves the added slots unfilled when `T` holds no heap values, so their contents are unspecified until written. A `T` holding heap values is always filled: every slot is dropped with the buffer, so it must hold a value (`SliceOp.bufResizeUninit`; 2026-11-16, `tests/cases/unsafe_resize_uninit`) | `out of memory` |
| `b.copyRange(off, n)` | `Buf<T>?` (`None` if out of range) | `out of memory` |
| `b.share()` | a second reference to the same contents | |
| `b.toArray()` (**not built**: `unknown method`), `a.toBuf()` | `Array<T, N>?` with `N` taken from the expected type (an annotation or parameter; a builtin rule, since §3.2 has no constant type parameters), `Buf<T>` | `out of memory` (toBuf) |
| byte only, also on `&Slice<U8>`/`&Bytes` views: `getLe16/32/64/128(off)`, `getBe16/32/64/128(off)` | `U16?`..`U128?` | |
| byte only: `pushLe16..128(v)`, `pushBe16..128(v)` | `Unit` | `out of memory` |
| byte only: `b.sub(off, n)` etc. | the v1 slice place operations | v1 |
| `==`, `<` (Ord) | lexicographic | |

`Map<K, V>`: `Map<K, V>()`, `m.len`, `m.get(k: &K): V?` (a share for heap `V`),
`m.contains(k)`, `m.set(k, v)` (insert or replace), `m.remove(k): V?`, `m.first()`,
`m.last()`, `m.range(lo, hi)` (iteration over `lo <= k < hi`), `m.update(k) { v -> .. }`
(§2.8). `Set<K>`: `add`, `remove`, `contains`, `len`, iteration.

### 2.3 Ownership of heap values

- A **heap type** is `Buf`, `Bytes`, `String`, `Map`, `Set`, a recursive enum (§1.7 D4), a
  capability with a heap model (§4.4), or any record, enum, array or tuple containing one.
- Heap values **move**: assignment, passing by value and returning move them.
  Using a moved name is an error: `x was moved at line:col; write x.share() before the
  move to keep a second reference`. `share()` is the only way to get a second reference;
  it is O(1) (an RC increment). There is no implicit copy. (Script mode relaxes this for
  non-affine types, §7.1.) **Affine** types (`Ty.isAffine`: capabilities, `Perm` tokens
  and anything containing one) move the same way and have **no** `share()` at all; a
  generic `T` has `share()` only under the bound `T: Share`, which the builtin marker
  trait `Share` satisfies exactly for non-affine types (a table lookup, §3.4).
- **Fields are not moved out piecemeal.** Reading a field of heap or affine type
  (`rec.f`, or `xs.next` under a smart cast) is a **borrow** of that place: it may be
  passed to a `&`/`&mut` parameter, read, or `share()`d (when not affine), but not moved;
  moving it is the error `cannot move field f out of rec; borrow it (&rec.f), share it
  (rec.f.share()), or destructure rec`. **Destructuring** `val (a, b) = rec` (a record, or
  a smart-cast payload variant, by field position, as v1 does for tuple results) moves
  every field out and consumes `rec`, so there are no partial moves and drop flags stay
  per name. `for (x in b)` and `for ((k, v) in m)` bind `&` borrows of the elements (as
  built, §2.13: over a `Buf` of heap values, `x` is a second reference to the element,
  dropped with its binding; either way the loop cannot move an element out of `b`).
- **Drops are implicit and exact**: a heap value that is not moved is dropped at the end
  of its scope, in reverse declaration order; a value overwritten by assignment is dropped
  first; a value moved on some paths only gets a *drop flag*. Drop order is part of the
  semantics only through memory accounting (§2.5).
- Borrows of heap values follow v0/v1: `&` and `&mut` parameters, never stored or returned.
  `&mut` grants element writes and, for `&mut Buf`, growth.
- **Copy-on-write happens when a mutable view is created.** Creating any `&mut` access to
  an owned heap value (passing it as `&mut Buf<T>`, `&mut Bytes`, `&mut Slice<T>`, a
  `&mut this` receiver, `withSlice` §2.8, `update` §2.8, or as the source of a `par for`
  / `par(gpu) for` / `par reduce`) **first makes it unique**: if `rc != 1` (or the block
  is immortal) the contents are copied to a fresh block and the old one's `rc` is
  decremented. Writes through the view are then in place. So `val c = b.share();
  f(&mut b, &c)` never changes `c`, which is what the Lean model (`share` = identity) says,
  and the C `restrict` qualifiers on the two parameters stay valid. A slice view
  (`&mut Bytes`, `&mut Slice<T>`) has no `share()` (slices are not heap values), so it
  stays unique for its lifetime; through a `&mut Buf<T>` handle a callee may `share()`,
  so element writes and growth through a handle check `rc` again and copy first when it
  is not 1 (the handle is a place, so the new block replaces it).
- **Static values.** `const` and literal `Bytes`/`String` live in data segments and are
  *immortal* (§2.4); sharing and dropping them costs one compare.
  A top-level constant of type `Bytes`, `String` or a fixed array of those
  (`const NAMES: Array<String, 3> = ["a", "bc", "d"]`) is written as a literal: `b".."`,
  `x".."`, a string without `${..}`, an array literal of those, or another such constant
  (anything else is an error naming the initializer). Every use of it is its literal, so it
  allocates and copies nothing. Inside a function, a lambda or a task it is read in place
  like a `val` (indexed, sliced, borrowed, `.utf8`, `.len`), and an element of an array
  constant read as a value is a second reference (`share()`, a no-op on an immortal block).
  It is never assigned or lent `&mut`, and is not yet read in place in another constant's
  initializer or a contract. Its handles are not in a data segment themselves: a body that
  reads an array constant in place stores one handle per element when it starts.
- **No heap allocation inside `par for` / `par(gpu) for` / `par reduce` bodies or parallel
  `let` components** (transitively): the allocation order would change the `out of
  memory` point between runs. Error: `par for bodies may not allocate (line:col: <what
  allocates>)`. Bodies may read captured heap values through `&`; `share()` and drops of
  captured values are errors (so reference counts are never touched from two threads).
  A `Bytes` or `String` literal, or a constant of those types, may be lent to a call
  (`g(c, b"abc")`) or bound to a `val`: it is an immortal static block (§2.3, *Static values*), so
  nothing is allocated and no count is written.

### 2.4 Reference semantics in Flow

Flow gains (foundation F4), with these interpreter semantics:

| Addition | Interpreter semantics |
|---|---|
| pointers in memory | `store w64 a v` with `v : ptr` and `load dst w64 a` with `dst : ptr` are allowed anywhere (they were only allowed in `par` context blocks): an address occupies an 8-byte slot on every target (wasm stores the 32-bit address in the low half, zero high half), so layouts are target-independent |
| `Inst.halloc dst size align` | `size : bv 64`. If `heapUsed + cost(size) > limits.heap`, trap `out of memory`. Else `heapUsed += cost(size)` and `dst : ptr` := a fresh zero-filled block of `size` bytes aligned to `align` (≤ 16). `cost(s) = alignUp(s, 16) + 16`. Inside an arena (below), the block belongs to the innermost arena |
| `Inst.hfree p` | `p` must be the start of a live non-arena block (else interpreter **error**: compiler bug). `heapUsed -= cost(size)`; the block becomes inaccessible (later access is an error). On an arena block: no effect |
| `Inst.hrealloc dst p? size` | (2026-11-17) Resize: `dst : ptr` := a block of `size : bv 64` bytes whose first `min(size, size(p))` bytes are those of the live block `p` and whose other bytes are **unspecified** (below), and `p` is released. With no `p`: a fresh block whose bytes are all unspecified. Traps `out of memory` iff `heapUsed + cost(size) > limits.heap` checked while `p` is still counted, exactly where `halloc(size)` followed by `hfree p` traps; else `heapUsed += cost(size) - cost(size(p))`. Backends may resize in place (`realloc`). The interpreter makes the unspecified bytes zero. An arena block `p` (2026-12-10): `dst` belongs to `p`'s arena (not necessarily the innermost), the trap condition is the same, and `heapUsed += cost(size)`: the old block, like one given to `hfree`, becomes inaccessible but stays counted until its `arenaExit` (a backend may still grow the arena's last block in place). With no `p`, inside an arena: a block of the innermost arena; a non-arena `p` gives a non-arena block, inside an arena or not |
| `Inst.arenaEnter dst` | push a new arena; `dst : bv 32` := its id, the number of arenas then open (1 for the outermost) |
| `Inst.arenaExit a` | `a` must be the innermost arena (else error). Every block of the arena must be dead (released by `hfree`, or the old block of an `hrealloc`; else **error**: escape bug). `heapUsed -= Σ cost` of its blocks, live or dead; pop. An export that returns with an arena open is an error (leak check) |
| `Func.stackCost c` (`c > 0`; not built, §2.5) | at entry: if `stackUsed + c > limits.stack`, trap `stack overflow`; else `stackUsed += c`; at return `stackUsed -= c` |
| `Module.limits` | `{heap, stack : Nat, abstractStack : Option Nat}`, from `@limits` or the defaults heap 64 MiB, stack 1 MiB (the real stack); `abstractStack` is `@limits(stack = N)`, and then `stack` is at least `8 × N + 1 MiB` (§2.5); printed into C and wasm as constants |

Addresses are not observable (no surface operation compares, prints or hashes them), so
each backend may place blocks anywhere; the interpreter uses its own allocator.

**Heap blocks.** Every block, of every kind, begins with the same 32-byte header
`{rc : U64, len : U64, cap : U64, flags : U64}` (`len`, `cap` and `flags` are zero and
unused in non-`Buf` cells such as recursive-enum cells and environments); data starts at
offset 32, and Lower always requests `size = 32 + payload bytes` from `halloc`, so
`cost(size)` includes the header for every block. `rc >= 2^62`
means *immortal* (static data). RC operations, COW and growth are **ordinary Flow code
generated by Lower** (helpers `clv$rc$inc`, `clv$rc$dec`, `clv$buf$reserve`,
`clv$drop$<T>`, ...) built from loads, stores, `halloc`, `hfree` and calls; backends need
nothing beyond the four instructions. Exact rules:

- `share(p)`: if `rc < 2^62`, `rc += 1` (no overflow possible below 2^62 within any heap
  limit).
- `drop(p)`: if `rc >= 2^62` nothing; else `rc -= 1`; if it reaches 0, drop each heap
  field/element in index order, then `hfree p`. For **recursive types** the generated
  `clv$drop$<T>` is iterative, not recursive: blocks whose count reaches 0 are pushed on a
  worklist threaded through the freed blocks' own `flags` words (no allocation, constant
  real stack). The order of `hfree`s inside one drop is not observable (no `halloc`
  happens during a drop, so `heapUsed` is the same at the next allocation), so the
  worklist order is free. A drop of a 10^6-deep chain therefore cannot overflow the real
  stack, and the accounting is unchanged.
- A write through a unique owner (`rc == 1`) is in place; otherwise the contents are
  copied to a new block (`rc` of the old one decremented) first (§2.3 says where this
  check happens).
- **Growth policy** (affects accounting, so it is specified): a `Buf` needing capacity
  `need` elements with current `cap` gets `newCap = max(need, 2 * cap, ceil(32 / size(T)))`;
  `Buf()` allocates nothing until the first push (`ptr` = the shared immortal empty block).
  `withCapacity(n)` allocates exactly `n`. Precisely (`Clever/Flow/Heap.lean`, reimplemented
  by `tests/models/expects/bytes.py`): `alloc(cap, len)` with `cap = 0` is the shared empty block
  (so `withCapacity(0)`, `zeros(0)` and `toBuf()` of an empty view allocate nothing) and
  with `cap ≥ 2^40` traps `out of memory` (every heap limit is below 2^40, so `halloc` would
  trap too, and `cap · size(T)` cannot overflow). `reserve(h, need)` returns `h` itself when
  `rc = 1` and `need ≤ cap`, or when `len = 0` and `need = 0`; otherwise it allocates
  `newCap = cap` when `need ≤ cap` (**a copy made for uniqueness keeps the capacity**) or
  the growth capacity above, copies the `len` elements, then drops `h` (so the old and the
  new block are both counted at the allocation). Growth of a unique block (`rc = 1`,
  `need > cap`) is instead `hrealloc(h, 32 + newCap · size(T))` (2026-11-17): the same
  capacity, the same trap point and the same `heapUsed` afterwards as the copy, and the
  block stays where it is when the allocator has room after it. A write (element store, view, `fill`,
  `copyFrom`, …) is `reserve(h, len)` first; `push` is `reserve(h, len + 1)`, `pushLe32`
  `reserve(h, len + 4)`, `append(s)` `reserve(h, len + s.len)`; `truncate(n)` with `n ≥ len`
  and `resize(n, _)` with `n = len` do nothing at all.
- **Cells** (stage B1): every owned heap binding (a `val`, a `var`, a by-value parameter)
  lives in an 8-byte stack slot holding its handle. A move stores the shared empty block in
  the slot, so the slot's drop at the end of its scope is a no-op: that store *is* the drop
  flag of §2.3, and a value moved on some paths is dropped exactly when it was not moved. A
  `&Buf<T>` / `&mut Buf<T>` parameter is the address of the caller's slot, so growth
  through it replaces the caller's handle.

**Uninitialized capacity** (2026-11-17, stream `std-alloc-hashmap`). Only the elements
`0 .. len` of a `Buf` block are ever read: every reader (an index, a view, `==`, `compareTo`,
hashing, `toBuf`, the drop and share of heap elements, a host's `clv_bytes_data`) is bounded
by `len`, and every operation that raises `len` (`push`, `pushLe*`, `append`, `resize`, the
copy in `reserve`) writes the new elements first. So `alloc(cap, len)` zero-fills (`halloc`,
`calloc`) only when `len > 0` (`zeros(n)`, `toBuf()`, `clv_bytes_new`); a block whose elements
are all spare capacity (`withCapacity(n)`, a copy made by `reserve` or a task move, whose
caller writes the `len` elements, and growth) comes from `hrealloc` (`malloc`/`realloc`, never
cleared). Unsafe `resizeUninit` (§2.2) and the private entry slots of `HashMap` (§17.11) rely
on the same rule: no slot is read before it is written. This is **tested, not proven**: a
`-DCLEVER_HEAP_POISON` build (C and wasm; `CLEVER_HEAP_POISON=1` for the JS runtime) fills
every unspecified byte with `0xA5`, and `tests/run.sh` runs every heap, std, unsafe and
HashMap program on c, wasm and js under it against the interpreter (whose unspecified bytes
are zero), so a reader of unwritten memory prints something else (section "heap poison";
`tools/difftest.py --poison`). Allocators: native slabs keep a block in place while the new
size stays in its 16-byte class, else move it; larger native blocks use `realloc`, except
that growth to 1 MiB or more, once the process has freed a malloc'd block at least that
large, allocates, copies and frees instead (below); wasm32 and the JS runtime keep a block
in place while it fits its power of two; `--heap=host` (no realloc import) allocates,
copies and frees. A zero-filled slab block's bytes past its requested size are poisoned
too, since a growth within the class hands them out. The oracle itself is tested:
`tests/heap/poison/run.sh` reads unwritten bytes through unsafe `resizeUninit` along each
allocator path (fresh slab and malloc blocks, the slack of a zero-filled slab block,
growth by `realloc` and by copy) and requires `0xA5` on c, wasm and js, zero in the
interpreter. The poison section runs the heap, std, unsafe, HashMap, `bytes_`, string,
JSON, `vec_`, view and slice programs (`sl_`), not every program.

That `reserve`'s `hrealloc` gives the same capacity, contents, trap point and `heapUsed` as
the `alloc`, copy and `drop` it replaced is **tested, not proven or validated**: the
differential runs on interp, c, wasm and js, OOM-boundary programs (`tests/heap/reset`,
`mem_limit_*`) and the poison section. Translation validation (§6.12) matches an
`hrealloc` only with an identical `hrealloc` on the other side, as an opaque operation, so it
checks nothing about this rewrite (`Heap.reserveFunc` is generated code, not an optimizer
input and output).

**Byte equality** (2026-11-17). `a == b` and `a != b` on byte sequences (`Buf<U8>`, `Bytes`,
`String`, byte views and byte arrays) compare 8 bytes at a time with `loadLe64`, the last
word overlapping the one before it when the length is not a multiple of 8 (no byte loop
for 8 bytes or more); shorter sequences keep the byte loop; other element types keep the
element loop. It is a surface desugaring, so every pipeline (interpreter, Lean model,
kernel, compiled code) runs the same loop; that its Boolean equals the byte loop's (two
sequences of one length are equal iff their words and the overlapping last word are) is
**tested, not proven**: `tests/cases/bytes_eq_words` (170 calls, lengths 0..100 around the word size, a difference
in every position class, expected values from `tests/models/expects/bytes.py`).

Buf growth (`bench/vec/run.sh`'s `u64Push` (8-byte words), `recPush` (24-byte records),
`bytePush`, `capPush` (`withCapacity(n)` then `n` pushes), `strPush`). Host Apple M5 Max,
1 thread, `clever c` + clang -O3 against Rust 1.98.1 `Vec`, 2026-11-17 08:51–08:54, bench
lock held, load 7–14. Rust ran in two configurations, `cargo --release` and fat LTO with one
codegen unit and `panic = "abort"` (now `bench/vec/rust`'s profile, as in `bench/hashmap`).
Each ratio is over the faster of the two per row; it was the LTO build on every row but two.
Three Clever builds alternate with both Rust builds: before (main 2187d47:
`alloc`, copy, `drop`), realloc (`hrealloc` always `realloc`s a malloc'd block: the first
version of this change) and final (the policy below).

Large growth is a trade-off on macOS. `realloc` extends a block in place without copying,
but the extension is fresh pages, each a zero-fill fault. Allocate, copy and free gets a
block that the process freed earlier and whose pages are still mapped. In a fresh process
nothing has been freed, so `realloc` wins: it halves `u64Push` at 10^7. A process that
builds large buffers repeatedly gets warm blocks back from `malloc`, so copying wins: plain
`realloc` was 1.33–1.41× slower there than main's copying version (the earlier rerun at load
170–190; 1.32× at u64Push 10^6 below). A size threshold alone cannot pick, because both effects come from
the same blocks of 1 MiB and more. **Final policy (native C):** growth to 1 MiB or more copies
when the process has already freed a malloc'd block at least that large, and otherwise
calls `realloc`. Thresholds of 64 KiB and 256 KiB were measured too; they lose at 10^5 in
one process, where blocks of 64 KiB to 1 MiB grow in place into warm pages.

Fresh process (best of 15 processes, one run each; growth happens once per process, as in
a program):

| op | n | before / Rust | realloc / Rust | final / Rust | final / before | final / realloc |
|---|---|---|---|---|---|---|
| u64Push | 10^5 | 2.54 | 1.71 | 1.73 | 0.68 | 1.01 |
| u64Push | 10^6 | 1.51 | 1.00 | 1.07 | 0.71 | 1.07 |
| u64Push | 10^7 | 2.42 | 1.09 | 1.05 | 0.44 | 0.97 |
| recPush | 10^6 | 2.49 | 1.59 | 1.66 | 0.67 | 1.04 |
| recPush | 10^7 | 3.35 | 1.61 | 1.59 | 0.47 | 0.99 |
| bytePush | 10^6 | 1.64 | 1.43 | 1.48 | 0.90 | 1.03 |
| bytePush | 10^7 | 1.44 | 1.17 | 1.20 | 0.83 | 1.02 |
| capPush | 10^6 / 10^7 | 1.01 / 0.95 | 0.95 / 0.98 | 0.99 / 0.98 | 0.98 / 1.04 | 1.04 / 0.99 |
| strPush | 10^6 / 10^7 | 0.66 / 0.67 | 0.66 / 0.63 | 0.65 / 0.65 | 0.98 / 0.96 | 0.99 / 1.03 |

One process (best of 7 repetitions, 4 rounds alternating order):

| op | n | before / Rust | realloc / Rust | final / Rust | final / before | final / realloc |
|---|---|---|---|---|---|---|
| u64Push | 10^5 | 0.94 | 0.45 | 0.55 | 0.58 | 1.20 |
| u64Push | 10^6 | 0.66 | 0.89 | 0.56 | 0.85 | 0.63 |
| u64Push | 10^7 | 0.97 | 1.03 | 0.78 | 0.81 | 0.76 |
| recPush | 10^6 | 1.28 | 1.59 | 1.19 | 0.93 | 0.75 |
| recPush | 10^7 | 1.63 | 1.66 | 1.41 | 0.87 | 0.85 |
| bytePush | 10^6 | 1.37 | 1.30 | 1.32 | 0.97 | 1.02 |
| bytePush | 10^7 | 1.19 | 1.20 | 1.17 | 0.99 | 0.98 |
| capPush | 10^6 / 10^7 | 1.26 / 0.79 | 1.16 / 0.72 | 1.16 / 0.73 | 0.92 / 0.93 | 1.00 / 1.01 |
| strPush | 10^6 / 10^7 | 0.58 / 0.55 | 0.55 / 0.52 | 0.54 / 0.51 | 0.93 / 0.93 | 0.98 / 0.97 |

The final policy is as fast as or faster than main on every row in both modes, ties plain
`realloc` within 5% in a fresh process (u64Push 10^6 1.07), and removes the
in-process regression. One row is still behind plain `realloc`: u64Push 10^5 in one process
(1.20×; its last growth crosses 1 MiB and copies), still 0.58× main. The 10^4 rows are dominated by a process's first
allocations (slab set-up) and are left out. Against `Vec`, `recPush` (1.2–1.7×) and
`bytePush` (1.2–1.5×) are behind. The cost is in the push itself, a copy-on-write check per
push, not in growth. Raw tables: `docs/perf/HASHMAP.md`.

**Host ABI for heap values** (exports): an owned heap parameter or result is a pointer to
its block; the C header and wasm exports provide `clv_bytes_new(len) -> ptr`,
`clv_bytes_data(ptr) -> ptr`, `clv_bytes_len(ptr) -> u64` and `clv_drop(ptr)`; ownership of
a parameter passes to Clever, of a result to the host. `&Bytes` parameters keep the
`(ptr, len)` ABI of v1. The four are ordinary Flow functions exported by every module with
an export that passes or returns an owned heap value (the C backend's only exports named
`clv_…`); `clv_bytes_new(len)` is `alloc(len, len)` of bytes, zero-filled, so a host-made
empty `Bytes` is the shared empty block. The interpreter's host interface makes argument
blocks the same way and, after a successful call, drops what the host received and checks
that no block is left (the leak check of §2.9).

**Traps in a long-running host, and reset.** By default a C or wasm-c trap is
`__builtin_trap()` and ends the process or instance. A host that keeps serving after a
failed request (a native host serving requests) builds with **`--trap=return`**: every
export returns a status word (0 = ok, else the trap reason's index) in addition to its
results, implemented with a per-module trap flag checked after each call on the C side
(no `setjmp`, so it also works freestanding on wasm). After a trap the heap may hold
leaked blocks and `heapUsed`/`stackUsed` are stale, so the module exports
**`clv_reset()`**, which frees every live block (it keeps a list of live blocks in this
mode), restores `heapUsed` and `stackUsed` to their values right after initialisation,
and must be called by the host after any trap before the next call (calling an export
in the trapped state returns the status `trapped, reset required`). So the `out of
memory` point of a request never depends on earlier failed requests. The host's
obligation to call `clv_reset` is printed in the header and listed in the trust report.

**Allocators.** C: `runtime/clever_heap.h` (printed into every unit that allocates, after
`#define CLV_HEAP_LIMIT`) with the abstract
accounting in a counter that belongs to the current task (one counter per task and actor
under `concurrency`, §10.2; a single global otherwise: there is no allocation in parallel
regions, §2.3). Native blocks of 1 to 512 bytes come from **size-class slabs** (stream
`perf`, 2026-11-13): class `c = (size - 1) / 16` takes exactly `16 (c + 1)` bytes with no
prefix (the class gives `cost(size)` at free); at the first such allocation the unit reserves
address space without backing store (`mmap`, `PROT_NONE`), one span of `2^k >= limit` bytes
per class, so a block's class is its offset in the reservation shifted by `k`; a class bumps
through its span, mapped readable and writable 1 MiB at a time, and reuses its freed blocks
first (a list threaded through their first word; a reused block is zeroed again), so a class
never outgrows its span (its live blocks cost more than they take). Larger blocks, every
block of a unit whose tasks run on several threads (`CLV_HEAP_TASKS`: the lists are not
shared), a build under AddressSanitizer or MemorySanitizer (so the sanitized differential
builds keep checking every block), a heap limit above 512 GiB, a host without anonymous `mmap` (`-std=c11` on glibc),
or a failed reservation use `calloc`/`free` with the size in a 16-byte prefix. Slabs never
return memory to the system. A recursive-enum cell of 64 bytes takes 64 bytes instead of
calloc's 80, and allocation and free are a few instructions; programs see nothing (the
accounting is unchanged). wasm-c: the same file compiled freestanding with size-class free lists
(powers of two from 32 bytes) over `__builtin_wasm_memory_grow`; its region starts at the
end of linear memory at the first allocation, so buffers a host placed above
`__heap_base` before calling in are never reused; with `--heap=host` (Substrate) it calls the imports
`ext_allocator_malloc_version_1` / `ext_allocator_free_version_1` instead. The abstract
accounting is the same in every variant, so `out of memory` happens at the same allocation
everywhere; a *real* allocation failure before the abstract limit is reached is a runtime
abort reported as `ERROR` (a bug or an undersized host), never a trap.

### 2.5 Deterministic resource limits

DESIGN §10: every node must fail the same way. Both limits are part of the program
(`@limits`, or the defaults), and both traps are defined on **abstract** quantities that
every backend computes identically:

- **Heap**: `heapUsed` as in §2.4. It depends only on the sequence of `halloc`/`hfree`/arena
  operations, which the reference semantics fixes (strict left-to-right evaluation, drops
  at specified points, specified growth policy).
- **Stack** (`@limits(stack = N)`, built 2026-12-10 as below; opt-in: a program without it
  has no abstract stack limit and keeps only the real-stack checks described after this list):
  a check point is (a) every `export` and `main`, and (b) every function in a recursive
  strongly connected component of the Core call graph. `frameCost(f) = 32 + alignUp(Σ
  slot(t), 16)` over `f`'s parameters and local bindings (`val`/`var`, tuple components,
  loop variables, chunk bindings; Core types; a heap handle or a borrow is 8, a slice 16, a
  tuple the sum of its components), plus the most bytes of temporaries that hold an array, record
  or enum at one time (`StackCost.temps`: a call's result lent to another call, the value of an
  assignment from a call, an enum being built; a by-value argument is a parameter of the callee).
  `chainCost(f)` for a check point `f` is the maximum,
  over call paths that start at `f` and stop before the next check point, of the sum of
  `frameCost`s on the path (an `extern` costs 0). A program without recursion therefore
  checks once per export, at compile time.
- An `inline fun` (and an `@inline(always)` function) is code of its caller, so its arrays, records
  and enums are in the caller's frame while that lives, not only during the call. `held(f)` is the
  most of them, in bytes, that calls expanded in `f` have at one time (calls one after another
  share them, see "Shared stack buffers" below). A path that goes from `f`, through expanded calls
  or none, to a function that is not expanded counts `held(f)` there if that is more than the
  frames of the expanded functions on the path; the report names them, `f (with k inline) -> g`.
- `N` is per program (one `@limits`, as for the heap), at least 1 B and at most 1 MiB (the
  default stack). A chain is at least 32 B, so at most 32768 recursive calls fit (65536 Flow
  calls with `requires` wrappers): the abstract check comes before the interpreter's own limit
  of 100000 nested calls. Tested at 1 KiB, 64 KiB and 1 MiB (`tests/cases/stack_limit*`) on
  every target; wasm and JS hosts must give the engine a call stack deep enough for it (the
  harness runs Node with `--stack-size=50000`), as the engine's stack is the host's.
- Costs are computed on Core **after Mono and `ParOutline`** (generic frames have no size
  before it) and before optimization (`Clever/Core/StackCost.lean`, the frontend's `stack`
  stage), so every target uses the same numbers.
- **Exports** (`Core.StackCost.run`): `chainCost(e) > N` is a compile error that names the
  deepest chain (`stack limit exceeded: `top` needs 160 B of stack, the limit is 128 B ..;
  the deepest call chain: top -> mid -> leaf`). The host's call of an export therefore starts
  the count at `chainCost(e) ≤ N` and needs no run-time check.
- **Recursive check points** (`Clever/Flow/StackLimit.lean`, run by Lower before any
  optimization): the count `stackUsed` is a value, not a global. Every function that can
  reach a recursive check point, other than an entry (export, `main`), takes one more `bv 64`
  parameter, the caller's count, and passes it on. A recursive check point `f` computes
  `s' = s + chainCost(f)` at entry and traps `stack overflow` (an ordinary `Inst.trap`, its
  site the function) iff `s' > N`. A value needs no release on return, so inlining, tail
  calls, `Legalize` and every backend keep the check where the reference interpreter takes
  it, on every thread. A tail call (`@musttail` included) counts like any call. An export that
  the module also calls gets a copy `e$stk` with the count parameter, so a call from inside
  continues the count. A function nothing in the module calls (a `test` body, a law) keeps its
  signature and starts its own count; `clever run F g` of a function that takes the count is
  an error (run an export). Lambdas and stored functions are direct calls and count as such.
  A function that reaches recursion keeps its reference body on optimized C instead of its
  `@native(g)` alternative, so C traps where the interpreter does. Callees of `requires`
  clauses are not in the chains.
- Not built yet (rejected with `not implemented yet: ..` under `@limits(stack = ..)`): a `par
  for` body that reaches a recursive function (a worker would start a new count; the design is
  that workers start with the caller's `stackUsed`), a task or `suspend` function that reaches
  recursion, and actors or locked classes in a program with recursion. Drops of recursive values (`HeapEnum`) are runtime helpers outside the count.
- **Real stacks must be at least as deep.** With `@limits(stack = N)` the wasm shadow stack
  (`--direct`), the JS runtime's stack memory and wasm-c's `-z stack-size=` are at least
  `8 × N + 1 MiB` (`Flow.Limits.stack`; the abstract limit is `Flow.Limits.abstractStack`).
  The native C build runs on the calling thread's stack, still guarded by the real-stack check
  of recursive functions below; running exports on a thread of `8 × N + 1 MiB` is not built.
  A real stack overflow before the abstract one is a bug (`ERROR`).
- **Shared stack buffers** (`Clever/Flow/StackSlots.lean`, last on every optimized route but the
  GPU kernels). `Lower` and the inliner put each stack buffer of a function in its prologue, so a
  function with twenty calls of an `inline fun` with a table had twenty tables where the costs
  count one. Buffers whose lifetimes do not meet now share memory: a lifetime goes from the first
  to the last statement that uses a pointer to the buffer, or, if its address is kept (a `par for`
  context, a record), over the whole expanded body it belongs to; a buffer is filled with zeros
  where its lifetime begins if its memory may have been used before. A function in which this
  would save less than 4 KiB keeps separate buffers, and so does a buffer of less than 256 bytes
  that is only used at fixed offsets: the C compiler and LLVM turn most of those into registers.
  By what is left separate, a real frame can be larger than its cost, as it can by scalars and
  spills. Builds without the optimizer (`--no-opt`) share nothing.
- `clever c --check-stack F` prints one line per check point: kind (`export`, `recursive`,
  `recursive export`), `frameCost`, `chainCost` and the deepest chain, `ok` or `EXCEEDS the
  limit by K B` for exports, and exits 1 if an export exceeds `N` or the program has a shape
  not built yet (0 otherwise; with no `@limits(stack = ..)` it prints the costs and exits 0).
  It checks the program without the export check, so the report is printed where `clever
  check` fails. The trust-report half
  (compiling with `-fstack-usage` and comparing the real frames along each abstract chain with
  the real stack) is not built. Tests: `tests/cases/stack_limit*`, `err_stack_limit_*`,
  `tests/stack/check_stack.sh` (with `limit_tests.clvr`, `limit_main.clvr`), and
  `tests/stack/frames.py`, which runs exports with large arrays on threads of their chain plus
  48 KiB and compares the buffers in the C and LLVM output with the chain.
- **Lean model**: resources are not modelled (a law says nothing about runs that trap
  `out of memory` or `stack overflow`). `tools/difftest.py` reports the lean target as
  `skip: resource trap` when the interpreter's result is one of these traps.

**Stack without `@limits(stack = ..)`** (2026-11-25). The heap limit is built as above. A
program without an abstract stack limit has no `stackUsed` and no check at an `export` or
`main` (a chain without recursion is not checked against the real stack). The trap `stack
overflow` exists, at (b) the recursive functions; **where it happens is not deterministic**:
it depends on the target, the C compiler's frames and the thread's stack size, so it is not
consensus-safe, and a law says nothing about it. A *recursive function* is one on a cycle of
the Flow call graph (direct calls and `par` thunks) of the emitted module, after optimization
(`Flow/CallGraph.lean`). These checks stay under `@limits(stack = ..)` as a backstop.

| Target | An unbounded recursion |
|---|---|
| interpreter | the call that makes more than 100000 nested Flow calls traps `stack overflow` (the limit is the interpreter's own) |
| native C | every recursive function compares its frame's address with the thread's limit at entry, and takes the ordinary trap: `__builtin_trap()`, or status 14 with `--trap=return`. No other function has any code for it |
| wasm | no check in the module. The engine's call stack limit ends the call (V8: `RangeError`), which the wasm specification leaves to the engine. A function with stack memory also meets the end of the module's stack: in linear memory it comes first (`--stack-first`) on the LLVM route, so an overflow is an out-of-bounds access, and `--direct` checks it at entry of every such function (`unreachable`); data segments and the heap are not reached. After it the instance must be discarded, also with `--trap=return` (the engine unwinds without setting the status or restoring the stack pointer). On the `--direct` route a self tail call is a loop |
| JS | the engine's `RangeError`; the runtime's stack memory ends in the trap `stack overflow` |
| freestanding C | recursion is a compile error (no thread bounds, no trap) |
| GPU kernels | recursion is a compile error (§5.2) |

The native check: the limit is the lowest address of the thread's stack (asked from the system
once per thread: macOS, Linux (there the main thread's lowest 1 MiB is left to the kernel's
guard gap); main thread, the runtime's 64 MiB workers of `par for` and of
tasks, any host thread) plus a **reserve**, and is passed to the recursive functions as a hidden
parameter, so a recursive call costs one compare; a call from outside the recursion reads a
thread-local. Suspend tasks run on the worker's stack, so they need nothing else (and a
`suspend` function cannot recurse). The reserve covers the code that runs without a check:
twice an estimate of the largest frames along any path from a recursive function to the next
check, plus 64 KiB (256 KiB if the module calls the host or runs tasks), times 4 under a
sanitizer, and at most half of the stack. Under ThreadSanitizer, which records at most 65536
nested calls, at most 2 MiB of the stack are used. On a stack the thread does not know (a host's
coroutines, a system without such a call) an entry may use `CLV_STACK_FOREIGN` (default
256 KiB) below its frame, which the host must provide. The check is **tested, not proven**
(`tests/stack/`, `tests/cases/stack_overflow`): an extern that needs more than the reserve, a
host stack smaller than it needs, or frames above the estimate still end in a stack fault.

Difftest: an expected `trap: stack overflow` is the trap on the interpreter and native C, and
the engine's error on wasm and JS; that error stands for no other expectation.

### 2.6 Arenas

*Not built* (§2.12): there is no `arena` keyword, and no test case names arenas. This section is the design.

`arena { body }` is a block expression. Rules (compile errors otherwise): its result type
and the type of every assignment inside it to a place declared outside it are **heap-free**;
no `share()` of a value created inside is stored outside; and **no heap place reachable
from outside the arena is mutated inside it**: no element write, growth (`push`,
`append`, `resize`, …), `Map.set`/`remove`, or other `&mut` access to a heap value
declared outside or reached through a `&mut` parameter, because each of those may
allocate (growth, or the copy of §2.3) and the new block would belong to the arena
(error: `cannot mutate outer heap value x inside arena; do it before or after the
arena`). Reading outer heap values through `&` is allowed. Inside, heap values work as
everywhere (RC, COW). Semantics: `arenaEnter` before, `arenaExit` after; every block
allocated inside belongs to the arena and is released at exit. Drops inside still run
(so heap values from outside that were moved in are released correctly); only the memory
of arena blocks is returned at exit, in one step. The interpreter checks at exit that every
arena block is dead (an escape is a compiler bug). Runtime: a bump region per arena
(C, wasm-c); `hfree` of an arena block is a no-op.

Built 2026-12-10 (`feat/v03-arenas`). `arena` is a contextual word, like `scope`: a keyword
only right before `{` (an identifier elsewhere, so existing code naming a value `arena`
keeps compiling). Elab makes `arena { body }` the Core node `sliceOp .arena [] [body]`;
`Core.Arenas` checks the rules above on the monomorphic program (after Mono, inside
`Moves.checkProgram`): a value, an assignment to an outer place and a `return` inside an
arena must have a heap-free type (no heap value, heap record or enum, `RawPtr` or slice
view, nor an array or tuple holding one); a write through a heap block, a writing buffer
or `Atomic` operation or a `&mut` borrow of an outer place that is or lies inside a heap
value is `cannot mutate outer heap value x inside arena; do it before or after the arena`;
a chunk loop over a writable outer heap value is an error too (the loop makes its source
unique first, §2.3, which may copy it into the arena: loop in a function that borrows it as
`&`). A `par for` body or parallel component may not contain an arena (heap work, §2.3). Moving
an outer value in is allowed (its block is an ordinary one: dropped or grown inside, as
everywhere). Lower opens the arena with `arenaEnter` and gives the body a heap scope of
its own whose first entry is the `arenaExit`, so it runs after the body's drops, also on a
`return` or `break` out of the body. Not built: `arena` in a `suspend` function (another
task could allocate into it while it is suspended: `not implemented yet`), in a `par for`
body (it allocates: the error of §2.3), on the direct wasm emitter and on the GPU targets
(rejected; use the C route). Runtime: `runtime/clever_arena.h` for C and wasm-c (chunks of
64 KiB doubling to 4 MiB from the heap's raw allocator, the first chunk of the last arena
kept for the next; every arena block carries a tag before it, so `hfree` and `hrealloc`
know it; `clv_reset` releases the arenas a trap left open), `clever_rt.mjs` for JS. The
accounting is that of §2.4 on every target, so `out of memory` comes at the same
allocation (`mem_limit_arena`). Tests: `heap_arena`, `mem_limit_arena`,
`err_heap_arena_*`, `tests/heap/arena/run.sh` (ASan + UBSan, `clv_heap_used == 0` after
every call, out of memory inside nested arenas then `clv_reset` on C, wasm and wasm
`--heap=host`).

### 2.7 Strings and templates

A template `"a ${e} b"` elaborates to: a new `Buf<U8>`, `pushStr` of each literal piece,
and for each `${e}` a call of the formatter of `e`'s type, left to right; the result is
wrapped in `String`. Formatters: integers in decimal (signed with `-`), `Bool` as
`true`/`false`, `String` as is, `Bytes` as lowercase hex, `Unit` as `()`, and, after
`poly`, any type with a `Show` impl (`@derive(Show)` renders like §0.8 F7). Hex and
padding are ordinary methods of `std.strings` (§17.2): `x.toStringRadix(16u32)` and
`s.padStart(8u64, 48u32)`, where the fill is a code point (there are no char literals).
For example, with `import std.strings.*`:

```kotlin
export fun t(x: U64): String {
  val d = "$x"
  "${x.toStringRadix(16u32)} ${d.padStart(8u64, 48u32)}"   // t(255) == "ff 00000255"
}
```

No locale, no floats in templates.

### 2.8 Yield accessors (after poly P4)

Lending out of a structure without lifetimes (DESIGN §6) uses templates (§3.4):
`m.update(k) { v -> v.free = v.free - x }` calls the lambda with `&mut V` for the value at
`k`, if present, and returns `Bool` (whether it was present); `b.withSlice(off, n) { s ->
.. }` lends `&mut Slice<T>`. The lambda cannot store the borrow (template rules), so no
lifetime is needed. Both make the structure unique before lending (§2.3), so neither can
write into a block another reference sees.

### 2.9 Lowering

| Stage | Lowering |
|---|---|
| Core | `Ty.buf`; `Map`, `Set`, `String` are library types (planned as `lib/std/{map,string}.clvr`; as built, `Map`/`Set` are Clever source generated by `Core/MapGen.lean` and `String` is a builtin, §2.12), written in Clever over `Buf` (Map v3.0 was a sorted `Buf<Pair<K,V>>` with binary search, O(n) insert; since 2026-11-13 a B+tree in one buffer, §17.1, behind the same API and the same Lean model); builtin `Buf` methods are `Expr.sliceOp` nodes with the `SliceOp.buf*` operations (a `Buf` place is a slice place of its elements, so `len`, indexing, `sub`, loads, stores and every pass's slice handling apply unchanged); a move is a `Expr.var` read of a heap type, every other use is a place; `Clever/Core/Moves.lean` (run after Ownership) rejects uses after a move; drops are not Core nodes in B1: Lower emits them at the end of each scope (cells, §2.4), so `clever core` shows the moves and the scopes that determine them |
| Flow | `halloc`/`hfree`/arena instructions, generated helpers (§2.4), `stackCost` |
| interp | heap region and allocator in `Interp.lean`; use-after-free, double free, arena escape and a non-zero `heapUsed` after an export returns (minus returned values) are **errors** (leak check) |
| C | `runtime/clever_heap.{c,h}`; helpers are plain C functions from Flow |
| wasm-c | the same runtime, freestanding; `--heap=builtin` (default) or `--heap=host` |
| wasm-direct | skip (frozen) |
| lean | `Buf T` ↦ `Array T`; `Bytes` ↦ `Array UInt8` (with `toList` lemmas: the logic meaning is `List UInt8`); `String` ↦ one-field `structure` with the `isUtf8` invariant as a field; `Map K V` ↦ `Clever.Map K V := { l : List (K × V) // l.StrictlySorted }` (a subtype, so laws quantify only over maps that can exist; every operation returns the subtype, given the lawful `Ord` of `K`); `share` ↦ identity; drops, arenas, limits erased; growth policy invisible |

### 2.10 Proven, tested, trusted

| Claim | Status |
|---|---|
| RC is exact: no use after free, no double free, no leak, arenas never escape (arenas are not built, §2.12) | tested (interp errors on every violation, on every test); proof target of §11.4 |
| The heap runtime (Flow helpers + allocator) refines the `Array T` model | tested (differential); proof target of §11.4 (until then the trust report lists `heap runtime refines model: tested`) |
| `out of memory` at the same point on every backend | tested (`tests/cases/mem_limit_*` on interp, C, wasm-c with `-O0` and `-O3`) |
| Unbounded recursion ends in `stack overflow`, not in a stack fault (§2.5; at a build-dependent point) | tested (`tests/cases/stack_overflow`, `tests/stack/`: C `-O0`..`-O3`, ASan, threads, `--trap=return`, wasm, JS) |
| `Map` operations keep keys sorted; `get` after `set` | (built: proven of `Clever/Model/Map.lean`; the compiled map is tested against the same laws, `tests/cases/heap_map_laws`) proven in the model prelude (`Clever.Map` lemmas, under the hypothesis that `K`'s `Ord` is a lawful total order, which a `Map<K, _>` requires to be proven, §2.2) and laws in `lib/std/map.clvr` |
| `--trap=return` + `clv_reset` restores the post-init state | tested (`tests/heap/reset/`) |

### 2.11 Required tests

`tests/cases/heap_*.clvr` with models in `tests/models/expects/bytes.py`: push/pop/append/resize
around capacity boundaries (growth policy visible through `withCapacity` + accounting);
COW after `share` (write to one, read the other), including a write through every kind
of `&mut` view (`&mut Bytes`, `&mut Slice`, `&mut Buf`, `withSlice`, `update`, a `par for`
source) of a value whose share is passed alongside or captured, reading the share
afterwards; field borrows and destructuring of records with `Bytes` fields; a 10^6-deep
recursive enum dropped (iterative drop, no real stack overflow) on interp, C and wasm-c;
immortal literals shared and dropped
10^6 times; nested heap values (`Buf<Bytes>`, `Map<Bytes, Buf<U32>>`) dropped in order;
drop flags (moved on one branch); arenas with heavy allocation; every getter at offsets
`len-k` for `k` in 0..17 returning `None` correctly; `String.fromUtf8` on the Unicode test
vectors (overlong, surrogates, truncated sequences); templates of every formatter;
`Map` with 0, 1, 1000 keys inserted in random and sorted order, iteration order, `range`,
`remove`; `Set`. `mem_limit_*`: `out of memory` exactly at the allocation the Python model
predicts, for heap limits 1 KiB..1 MiB, identical across interp, C and wasm-c; `stack
overflow` for unbounded recursion (§2.5; its point is not compared). `err_heap_*.clvr`: use after move,
`share` of a moved value, moving a field out of a record, heap value escaping an arena
(result and assignment), `push` to an outer `&mut Buf` inside an arena, allocation in a
`par for` body (direct and through a call), `&mut Bytes` used to `push` (error points to
`&mut Buf<U8>`), `Buf<Out>` (affine element), `String(x"ff")` (trap). Export tests passing
and returning `Bytes` on C and wasm-c (host frees). `--heap=host` linked against a stub
Substrate allocator in `tests/heap/host/` (not in the repository at v0.2.3). `tests/heap/reset/`: a C and a wasm-c host
that makes an export trap `out of memory` (with `--trap=return`), calls `clv_reset`, and
then sees the same `out of memory` point on the next request as on a fresh instance.
The `mem_limit_*` Python model reimplements the drop order, growth policy and the 32-byte
header cost of §2.4 independently.

### 2.12 Files and stages

Files (planned; the per-owner `Elab/`, `Lower/` and `LeanModel/` files, `Drops.lean`,
`runtime/clever_heap.c` and the `lib/std` files were never created, §0.9): `Clever/Core/Elab/Bytes.lean`, `Clever/Core/Drops.lean`, `Clever/Flow/Lower/Bytes.lean`,
`Clever/Flow/Heap.lean` (helper generation, stack costs), `runtime/clever_heap.{c,h}`,
`lib/std/{map,string,set}.clvr`, `Clever/Backend/LeanModel/Bytes.lean`, `tests/cases/{heap,
err_heap,mem_limit}_*`, `tests/heap/`, `tests/models/expects/bytes.py`.

| Stage | Content |
|---|---|
| B0 | Python models; interp heap (F4 filled) |
| B1 | `Buf<T>`, `Bytes`, `share`, drops, COW, literals, all backends, ABI |

Status (2026-11-11, stream `bytes`): **B0 and most of B1 are on `main`**, plus the heap
half of B2's limits. Built and tested on interp, C, wasm-c and the Lean model (wasm-direct
skips): `Buf<T>` / `Bytes` with `Buf<T>()`, `Bytes()`, `withCapacity`, `zeros`, literals,
`len`, `b[i]` and `b[i] = v`, `push`, `pushLe/Be16..128`, `append`, `resize`, `truncate`,
`clear`, `share`, `toBuf`, every v1 slice operation on a `Buf` place, `&Buf<T>` /
`&mut Buf<T>` parameters, owned heap parameters and results, moves with use-after-move
errors, exact drops, copy-on-write at view creation, the host ABI, the interpreter's
use-after-free / double-free / leak errors, and `@limits(heap = ..)` with `out of memory`
at the same allocation everywhere. `lib/crypto/src/hash/blake2b.clvr` (RFC 7693) is the end-to-end
test. Not yet built: `Buf` elements other than `Bool` and integers (records, arrays,
nested heap values such as `Buf<Bytes>`); the `T?` results (`get`, `pop`, `copyRange` (built
2026-11-12, `lang-data`: a new buffer, `None` out of range),
`toArray`, the `getLe…` getters), which need `data`'s `Option`; `for (x in b)`; `==` and
`<` on buffers; heap values in records, arrays, tuples, constants and laws; iterative drops
of recursive values (none exist before `data` D4); `@limits(stack = ..)` and the abstract
stack limit (built 2026-12-10, §2.5), arenas (built 2026-12-10, §2.6),
`--heap=host`, `--trap=return` and `clv_reset` (B2); `Map`, `Set`,
`String` and templates (B3); yield accessors (B4). Each is rejected with `not implemented
yet: ..` where the surface allows writing it. *(Refreshed at v0.2.3: most of this list has
been built since; see the dated notes below, §2.13 and §17. `--heap=host`, `--trap=return`
and `clv_reset` (`runtime/clever_heap_host.h`) work, and so do `for (x in b)`, the `T?`
reads, `==`/`<` on buffers, heap values in records, tuples and laws, and `Map`, `Set`,
`String` and templates, and the `Map.update` yield accessor. Still not built: arenas,
`toArray<N>()`, heap values in arrays, the abstract stack limit (`@limits(stack = ..)` is
`not implemented yet`), and `withSlice`.)*
Added 2026-11-11 (stream `v3c-bytes`, on the macOS host): `for (x in b)` over a `Buf`,
`Bytes` or slice variable (desugared to an index loop; the body may not write `b`:
`` `b` cannot be changed inside `for (.. in b)` ``); `b.get(i)`, `b.pop()` and
`getLe16..128` / `getBe16..128` returning `T?`; `==`, `!=`, `<`, `<=`, `>`, `>=` and
`compareTo` (`I32` -1/0/1) on buffers and byte views, lexicographic over integer elements
(`Bool` elements: `==`/`!=` only). All are desugared to surface code over the v1 slice
operations, so interp, C, wasm-c and the Lean model get them unchanged
(`tests/cases/heap_iter.clvr`, `err_heap_forin_write`, `err_heap_compare_elem`). Since
2026-11-17 (stream `std-vec-sort`) the desugaring for `U8` elements (`Bytes`, a `String`'s
bytes, byte views) first compares big-endian 64-bit words (`loadBe64`; the unsigned order of
a word is the bytewise order of its 8 bytes) for `min(len) / 8` words, then the remaining
bytes one at a time, then the lengths: the same result, fewer steps. Other element types keep
the element loop.
`String` and templates (B3 part, 2026-11-11, `v3c-bytes`): string literals (escapes
`\n \t \r \0 \\ \" \$ \xHH` below 0x80), templates `$name` / `${expr}` (no string literal
inside `${..}`), `String(b)` (traps `precondition failed` unless UTF-8), `b.isUtf8()`,
`String.fromUtf8(b)` (a `String?`, §1.8), `s.len`, `s.utf8` (a share), `s.share()`, `==`, `!=`, `<`.. and `compareTo`
(bytewise), and the formatters of §2.7 (integers, `Bool`, `String`, `Bytes` as hex, `Unit`)
as functions of `Clever/Prelude/text.clvr`. Elab types a string `Ty.str`; `Core/Strings.lean`
erases it to `Bytes` after elaboration and keeps the declared signature in `Func.hostSig`
for the host interface (a `String` argument or result is a JSON string for `clever run`
and the Lean model's `run`, and its UTF-8 bytes on the C and wasm ABI). So the Lean model
of a `String` is its `Array UInt8`, without the `isUtf8` field of §2.9 (not yet).
`tests/cases/heap_string.clvr` (RFC 3629 vectors: overlong, surrogates, truncated, above
U+10FFFF); `for (c in s.codepoints())` gives the `U32` scalar values. `Show` formatting in
templates: §3.11 (2026-11-11). Not built: `String` in heap places other than records
(records: below).
`Map` and `Set` (B3 part, 2026-11-11, `v3c-bytes`): `Map<K, V>()`, `m.len`, `get` (`V?`),
`contains`, `set`, `remove` (`V?`), `first()` / `last()` (`K?`), `clear()`, `share()`,
`for ((k, v) in m)` and `for ((k, v) in m.range(lo, hi))` in ascending key order;
`Set<K>()` with `add` / `remove` (`Bool`: whether it changed), `contains`, `first`, `last`,
`for (k in s)`. Keys `U8`..`U64` and `Bool`, values `Bool` and `U8`..`U64`. Map v3.0 as
§2.9 says: one byte buffer of sorted entries (key then value, little-endian), binary search,
O(n) insert and remove (replaced on 2026-11-13 by the B+tree of §17.1, same surface); the operations are Clever functions generated per key/value pair
(`Core/MapGen.lean`) and appended like the prelude; Elab types a map `adt "std$Map" [K, V]`
and erases it to `Bytes` with `String`, so moves, drops, `share()` and copy-on-write are
those of `Bytes` (`tests/cases/heap_map.clvr`, `err_heap_map_*`). Not built: other key and
value types (heap values: they need heap elements), a `Map` at the host ABI, and the use
of the `Clever.Map` model by the generated Lean model of a program (which still represents
a map by its bytes; laws over `Map` get no generator yet, while laws over `Bytes`, `Buf`,
`String` and heap records do since, §7.1).
The `Map`/`Set` model and its laws (stream `core-gaps`, 2026-11-12): `Clever/Model/Map.lean`
defines `Clever.Model.Map K V := { l : List (K × V) // l.Pairwise (·.1 < ·.1) }` and `Set K :=
Map K Unit` over any `K` with a strict total order (`StrictTotal`), with `set`, `get`,
`remove`, `update`, `contains`, `len` and `toList` (the iteration order), and proves, with no
axiom beyond `propext`/`Quot.sound` (`proofs/map_model_audit.lean`, a `tests/run.sh` section):
every operation keeps the keys strictly sorted, `get` after `set`/`remove`/`update` of the same
key and of another key, and `len` after `set` of a new or an existing key and after `remove`.
The compiled map is linked to it by testing: `tests/cases/heap_map_laws` states the same laws
as Clever `law`s over real maps (`clever test` checks them) and runs them, with an iteration
digest, against a Python model on interp, C, wasm-c, JS and the Lean model.
`Bytes` and `String` keys (stream `core-gaps`, 2026-11-11): `Map<Bytes, V>`, `Map<String, V>`,
`Set<Bytes>`, `Set<String>` with the scalar values above, bytewise key order (a prefix
first, which is codepoint order for `String`). One byte buffer `[count: U64][slots][key
bytes]`, a slot being the key's offset and length (`U32` each) and the value, in key order;
binary search over the slots, O(size) insertion and removal (`MapGen.sourceBytes`). Every
operation and `update` take the key as a borrow (a `String` key as its bytes); iteration
binds each key as a copy (`Bytes`, or a `String`); `first()`/`last()` return a copy of the key as
an optional heap value (§1.8), and `range` on `String` keys is not built
(`tests/cases/heap_map_bytes`).
`m.update(k) { v -> .. }` (B4 part, stream `core-gaps`, 2026-11-11): a generated template
`update(m: &mut Buf<U8>, k: K, f: (&mut V) -> Unit): Bool` per map type, so the lambda is
an ordinary template argument (captures, the aliasing rule that keeps it from touching `m`,
no non-local exits); it returns whether `k` was present (`tests/cases/heap_map_update`,
`err_heap_map_update_*`). `b.withSlice(off, n) { }` is not built.
Heap values in records (stream `core-gaps`, 2026-11-11): a record field may be a `Bytes`,
`Buf<T>`, `String`, `Map`, `Set` or another record holding one (a *heap record*, generic
records at heap arguments included). A heap record moves like a handle (assignment, by-value
argument, result; use after move is the §2.3 error, and so is moving one out of a borrowed
parameter); reading a field reads the record in place, so `r.f.len`, `r.f[i]`, `r.f.get..`,
`r.f.share()`, `r.f.push(..)` through a `var` or `&mut`, `&r.f`, `"${r.name}"`, `r.name.utf8`
and `r.name == ..` work, while moving a heap field out (`val x = r.f`, passing it by value)
is the error `cannot move field f out of its record`. Lower keeps a heap record in memory
like any record and makes each handle slot inside it a cell of the owning scope (a binding,
a by-value parameter, a temporary), so it is dropped exactly once; a move copies the record
and leaves the shared empty block in the source's slots; assignment of a whole record drops
the old handles after the new value is computed; a value nobody takes is dropped at once.
Programs without heap records compile to the same Flow (the C of `lib/crypto` and
`examples` is byte-identical). `tests/cases/heap_records` (interp, C, wasm-c, JS, Lean
model), `err_heap_record_*`. `r.copy(f = v)` reads `r` in place and shares each heap field
it keeps (a nested heap record must be given a new value). `val (a, b) = r` destructures a
record (any record, a generic one included) by field position and consumes it; a heap field
is bound to a second reference and the record is dropped with the scope (a nested heap
record field cannot be destructured yet; smart-cast payload variants neither). Not built:
constants and at the host boundary (each `not implemented yet`). *(Since built: heap records
in `T?`, tuple results, enum payloads, `Buf` elements (§2.13) and laws; `==` of a heap record
and heap values in fixed arrays are built as of 2026-12-10, §2.13.)*
| B2 | limits and check points (§2.5), arenas, `--heap=host`, `--trap=return` and `clv_reset` |
| B3 | `Map`, `Set` (after poly P2), `String` and templates |
| B4 | yield accessors (after poly P4), `Show` formatting |

Status of heap elements (2026-11-15, stream `std-containers`): **built**, see §2.13. `Buf<T>`
now holds records, enums (`T?` and `Result` included), fixed arrays and heap values (`String`,
`Bytes`, `Buf<U>`, `Map`, records holding them), and `Map<K, V>` takes any value type except
an optional one, on interp, interp-spec, C, wasm-c, JS and the Lean model. What is still not
built is listed at the end of §2.13.

### 2.13 Containers of any element type (stream `std-containers`, 2026-11-15)

`Buf<T>` takes any value type `T` except a slice, a bare tuple, `Unit` and (as before) a
capability or `Secret`; `Map<K, V>` takes any value type `V` except an optional one. Tuples
cannot be type arguments (§16.9.1): a `Buf` of pairs is a `Buf` of a record.

**Layout.** Elements are inline, `sizeOf(T)` bytes each (`Ty.sizeOf`, §1.3 for enums; a
handle is an 8-byte slot), after the 32-byte header of §2.4, so the growth policy, `reserve`
and the accounting of §2.4 are unchanged, with `esz = max(1, sizeOf(T))` and the minimum
capacity `⌈32 / esz⌉`. `Buf<P>` for a 24-byte record is an array of 24-byte records; a
`Buf<String>` an array of handles.

**Rules for heap elements** (`T` is a heap type, §2.3; `RecordEnv.holdsHeap`):

- `b.push(x)` moves `x` in; `b[i] = x` drops the old element after the new value is made
  (the block is made unique first); `pop()`, `removeAt(i)`, `swapRemove(i)` move the element
  out; `swap(i, j)` and `a.swapWith(i, b, j)` move both elements (no share, no drop); `truncate`, `clear` and a
  shrinking `resize` drop the removed elements, in index
  order, before the next allocation; `resize(n, fill)` moves `fill` into the first new
  element and shares it into the others (no growth: `fill` is dropped).
- `b[i]` is a place, like a heap field (§2.3): `b[i].len`, `b[i].share()`, `&b[i]` and
  `&mut b[i]` arguments, `b[i].push(..)` on a `Buf` of buffers (the outer block made unique
  first), `b[i][j] = v`, `b[i] == s`, `"${b[i]}"`, `b[i].utf8`. Reading it as a value in user
  code is the error ``cannot move an element of type T out of `b`; share it (`b[i].share()`),
  borrow it (`&b[i]`), or take it out (`pop()`, `removeAt(i)`, `swapRemove(i)`)``
  (`Core/Moves.lean`). `get(i)` and `for (x in b)` give second references (dropped with
  their binding), `copyRange`, `append` and `toBuf` share the copied elements.
  `Buf<T>.zeros(n)` is an error (a heap value has no zero bytes).
- **Generic code reads elements by sharing.** In an instance of a generic function or a
  copy of a generic template (`Func.instOf`, `Func.genericBody`), `val x = b[i]` with a heap
  `T` is a second reference (`clv$buf$share` of each handle), so the algorithms of
  `lib/std/src/collections/collections.clvr`, written once over `T`, are correct for every `T`: a copy is a
  share, an overwrite a drop. Their cost is reference-count traffic, not copies.
  The same holds for a **borrowed** variable (`x: &K`, `x: &mut K`, a lambda's `&K`
  parameter) read as a value at a heap `K` (a `val` initializer, an assigned value, a result,
  a by-value argument, an operand of a `Buf` operation, a field of a new record, enum or
  tuple): it is `x.share()` (`Core.Mono.shareBorrowedReads`, 2026-11-28). Elab cannot reject
  the move there (at the definition `K` is not a heap type), and before this rule
  `HashMap<Bytes, V>.keyList()` (`forEach { k, v -> b.push(k) }`) stored the map's handles
  without a second reference, so dropping the list freed the map's keys
  (`tests/cases/heap_generic_borrow_share`, `tests/heap/borrow_share/run.sh`: ASan + UBSan,
  `clv_heap_used == 0` after every call).
- **Drop.** The last reference to a `Buf` of heap elements drops every element and then
  frees the block: the generated function `clv$hrel$i` of the type (`Flow/HeapEnum.lean`, the
  family of the heap enums of §1.7), a loop over the elements releasing each one's handles
  into the drop worklist, so nesting costs no real stack per element (a `Buf<Buf<String>>`
  of 10^5 elements included). A reference that is not the last one only decrements `rc`.
- **Copy-on-write.** `reserve` of a shared block (`rc ≠ 1` or immortal) copies the element
  bytes and then gives every heap part of every copied element a second reference
  (`clv$eshare$i`); growth of a unique block moves the elements (the old block is freed
  without dropping them). Every `&mut` view of §2.3 goes through `reserve`, so a write to one
  reference never shows through another, at any nesting depth.
- **Copy-on-write facts** (the optimized pipeline, `Lower`, 2026-11-16). After a write to a
  `Buf` place (a variable and record fields: `b`, `this.ctrl`) has made its block unique,
  the block stays unique (or empty: `reserve(h, 0)` of an empty block is the block itself)
  until something may take a second reference or put another block in the cell: a read of
  the place or of an enclosing record as a value, `share()`, an assignment of it or of an
  enclosing place, a new binding of the name, or a call that may do one of these. Later
  writes in the same function (`b[i] = v`, `swap`, a writable view) skip the check. Each
  statement first forgets what it may kill anywhere inside it and adds no fact on those
  places; code that runs conditionally, repeatedly or elsewhere (branch arms, loop bodies)
  keeps only the facts it had on entry, so a fact reaches a loop body only from the loop's
  entry, where the body cannot kill it. A call uses the callee's summary (`CowSum`): the
  parameter places it may kill (every fact when it is unknown: an `extern`, a recursive
  call, a `suspend` function or unsafe code) and the `&mut` places it leaves unique at every
  return (a `HashMap` insertion now checks `ctrl` once, in `setCtrl`, and `ents` once). The
  reference interpreter keeps every check, so the differential tests compare the two
  (`tests/cases/heap_cow_facts`: shares between writes, through calls, callees, record
  copies, loops, branches, shadowing, lambdas, nested buffers, an empty shared block).
  Like the loop length facts of §6.4 this is an argument Lower makes, tested, not proved.
  The check of a write that keeps the length is `rc == 1` alone (`uniqueH`: a block's
  length never exceeds its capacity).

**Map of any value** (`Core/MapGen.lean`). A value of a type the tree does not store inline
(anything but `U8`..`U64` and `Bool`: records, enums, `U128`, signed integers, floats, heap
values) makes a *wide* map: the generated record
`clvMapW_K_V_R(val t: Bytes, val v: Buf<V?>, val f: Buf<U64>)`, where `t` is the B+tree of
`Map<K, U64>` (§17.1) from each key to the index of its value in `v`, and `f` lists the free
slots (`null`) of `v`. `Core/Strings.lean` erases `Map<K, V>` to that record, so its moves,
drops, `share()` (O(1): three counts) and copy-on-write are a heap record's; dropping a map
drops its values. `get` gives a second reference; `set` of an existing key drops the old
value; `remove` moves the value out and frees its slot for reuse (a map emptied by removals
releases `v` and `f`, so it is the empty map again); `update(k) { v -> .. }` lends the value
as `&mut V` (it is taken out of its slot, so it is unique, and put back); iteration is in key
order and binds each value as a second reference. Costs are §17.1's plus one indexed access;
a slot is `sizeOf(V?)` bytes. Keys: below (signed integers and `Ord` keys, 2026-12-10).

**Heap values in fixed arrays** (stream `heap-collections`, 2026-12-10). `Array<T, N>` takes
any heap `T` (`Bytes`, `String`, `Buf<U>`, `Map`, heap records and heap enums, arrays of
them). Such an array is held in place like a heap record (`RecordEnv.isHeapRecord`: its drop
items are each element's, at `i * sizeOf(T)`): it moves as a whole (use after move is the
§2.3 error), it is dropped element by element at the end of its scope, and `a = b` drops the
old elements after the new value is made. An array literal moves each element in;
`[e; N]` evaluates `e` once and gives every slot after the first a second reference
(`Lower.repeatInto`), so each slot is dropped on its own. `a[i]` is a place, like a heap
field: `a[i].len`, `a[i][j]`, `a[i].push(..)` (through a `var` or `&mut`), `a[i].name`,
`a[i] == s`, `"${a[i]}"`, `&a[i]` and `a[i].share()`; reading it as a value is the error
``cannot move an element of type T out of an array; borrow it (`&a[i]`) or share it
(`a[i].share()`)`` (`Core/Moves.lean`); `a[i] = v` drops the old element after `v` is made.
`a.share()` copies the bytes and shares every handle (Lower's `shareSlots`; the Lean model's
identity), and so does a borrowed heap array read as a value in generic code
(`Mono.shareOfPlace`). Not built: a heap array at an export or extern boundary, in a
constant, a channel, an actor's state or a task's `&mut` loan (each `not implemented yet`),
`<` on one, `for (x in a)` (no array has it), and arrays of locked objects or atomics, also
inside records or nested arrays (``not implemented yet: an array holding locked objects or
atomics``). Cost: a heap array's drop and share are unrolled per element (an
`Array<Bytes, 1000>` makes about 400 KB of C), so a large one belongs in a `Buf`. Generic
code builds arrays of a type parameter (`[x, y]`, `[x; 3]`) at heap types; reading `a[i]` of
one as a value is the move error in the instance. `tests/cases/heap_arrays`,
`err_heap_array_*`, `err_shared_locked_array`.

**`==` on heap records** (2026-12-10). `a == b` and `a != b` on a record (generic ones
included) or fixed array holding heap values, with no `Eq` impl, compare field by field
(element by element) over the operands read in place (`Elab.elabHeapEq?`): neither operand
and no heap field moves; an operand that is not a place (a call's result, a constructor) is
held in a temporary of the comparison, and an index in a place that is not a name or a
literal is evaluated once, first. Buffers and strings compare bytewise, nested heap
records and arrays recursively, other fields with their `==`; a heap enum field needs an
`Eq` impl (``` `==` on R needs `==` on its field `f` of type E (`@derive(Eq)` on it, or an
`Eq` impl)```), as do `Map`/`Set` fields; an optional heap field (`String?`) is not built
(``not implemented yet: `==` on R: its field `s` is an optional heap value``; neither
`@derive(Eq)` nor a written impl compares one yet). With `@derive(Eq)` (or a written impl) `==` is the
impl's. `<` on a heap record needs an `Ord` impl. `tests/cases/heap_record_eq`,
`err_heap_record_eq*`, `err_heap_array_lt`.

**Map and set keys** (2026-12-10). Besides `U8`..`U64`, `Bool`, `Bytes` and `String`:

- **Signed integers** `I8`..`I64` live in the B+tree like the unsigned ones, each stored with
  its sign bit flipped (`I32` `x` as the `U32` `x.truncU32() ^ 2^31`, `MapGen.keySizeOf?`):
  the unsigned order of a slot is the signed order of its key and the all-ones pad stays
  above every key, so search, iteration and `range` are unchanged.
- **Records and enums with an `Ord` impl** (derived or written) make an *ordered* map: the
  generated record `clvMapO_K_V_R(val k: Buf<K>, val v: Buf<V>)` (`clvSetO_K_R(val k:
  Buf<K>)` for a set) keeps the keys sorted by the impl's `compare`, the values at the same
  indices (`MapGen.ordSource`); `Core/Strings.lean` erases `Map<K, V>` to it, so moves,
  drops, `share()` and copy-on-write are a heap record's. Lookup is a binary search
  (O(log n) comparisons); insertion and removal move O(n) elements by `swap` (no reference
  count changes); a lookup borrows its key, `set` and `add` take theirs; iteration, `first`,
  `last` and `get` give second references. The order is the impl's own, not an encoding of
  the key's bytes, because a written `Ord` need not be lexicographic; the sortedness of the
  map rests on the impl's total-order laws (§3.4: tested by `clever test`, proven for derived
  impls in the Lean model). A key type without an impl is the error ``map and set keys of
  type P need an `Ord` impl: `@derive(Ord)` on `P`, or `impl Ord for P` ``; a generic record
  key (`Pair<U32, U64>`) is not built. Keys of a record holding a `String` need an `Ord`
  impl that compares it with `<`/`==` while `@derive(Ord)` over a `String` field depends on
  the `ord_text` prelude being present (audit item A7).

`tests/cases/heap_map_keys` (signed keys at MIN, -1, 0, MAX, negative `range` bounds, a
wide map with signed keys, `Set<I8>`; derived and written `Ord` keys, an enum key set, heap
keys and values with `update`, `share` and `clear`; every result checked against a Python
model), `err_heap_map_key`, `err_heap_map_key_ord`. `tests/heap/collections/run.sh` runs the
three test programs' C with ASan + UBSan and checks `clv_heap_used == 0` after every call.

**`Eq` and `Ord` of text** (`Clever/Prelude/ord_text.clvr`): `String` and `Bytes` implement
`Eq` and `Ord` (bytewise, codepoint order for `String`), so `Buf<String>` sorts, searches and
deduplicates through `collections.clvr`. The impls are appended to a program that names
`String` or `Bytes` as a type argument; their six trait laws each are proven in the Lean model
(`proof by lean: clever_text_laws`, 2026-11-22: the model's `==` of two byte sequences is
equality of their bytes and `compareTo` their lexicographic order, proved once for the word
loops of `Core.Elab.bufCompareSyntax` in `preludeText` of `Clever/Backend/LeanModel.lean`), and
tested (on generated random strings, which are rarely equal, and on strings of up to 3 letters
of "ab", which often are: `tiny_text_eq_ord` and `tiny_bytes_eq_ord` in
`tests/cases/std_collections.clvr`). `==` and
`<` on two buffers (§2.2) take elements with an `Eq` / `Ord` impl (records, enums, text).

**`collections.clvr` (§17.4) generalised** with minimal changes: the `less`, `keep` lambdas
take borrowed elements (`(&T, &T) -> Bool`, `(&T) -> Bool`; existing calls are unchanged),
`lowerBound`, `upperBound`, `binarySearch`, `contains` and `indexOf` borrow their argument,
`insertAt` no longer uses its argument twice, and `Deque`'s growth fills free slots with
second references to an element instead of copies of the pushed value. A `Deque` of heap
values keeps a second reference to a popped element in its vacated slot until the slot is
reused or the deque is dropped (the generic ring has no empty slot value); every other
operation drops exactly.

**Lean model and kernel.** Nothing new: a `Buf T` is `Array T` for every `T` and `share` is
the identity, so laws over these types export as before; a wide map is its record. Clever's
kernel (`Kernel/Rec`) already translated a `Buf` of any element as a list: `push` adds one
element to a `Buf<P>`, a `Buf<String>` and a `Buf<Buf<String>>` are proven
(`push_len_proven`, `push_len_string_proven`, `push_len_nested_proven`, `proof by
induction b; simp`). `pop` after `push` is not: the kernel's lengths wrap at 2^64, so the
index `len + 1 - 1` of the pushed element is not simplified (tested instead).

**Laws** (`tests/cases/heap_elem_records`, `heap_elem_strings`):

| Law | Status |
|---|---|
| `push_len_proven` (`Buf<P>`), `push_len_string_proven` (`Buf<String>`), `push_len_nested_proven` (`Buf<Buf<String>>`) | proven (Clever kernel) |
| `push_pop`: `pop` after `push` gives the record back and the buffer is unchanged | tested (`clever test`) |
| `len_after_push` (`Buf<P>` built by the law) | tested |
| `sort_by_key_sorted_permutation`: `sortBy` a field gives ascending keys and a permutation | tested |
| `string_pop_after_push`, `string_sort_sorted_permutation` | tested |

**Tests.** `tests/cases/heap_elem_records` (records, enums, options, results, arrays, U128 and
signed fields; every `Buf` operation, the sorts, searches, edits, `Deque`, `MinHeap`),
`heap_elem_strings` (`Buf<String>`, `Buf<Buf<U64>>`, `Buf<Buf<String>>`, records holding
strings and buffers, `Buf<String?>`), `heap_elem_map` (`Map<String, Buf<U64>>` as a multimap,
`Map<U64, User>`, `Map<String, String>`, record, `U128` and `I64` values, churn to empty),
`heap_elem_deep` (a `Buf<Buf<String>>` of 10^5 elements dropped), `mem_limit_heap_elem`
(`out of memory` at the predicted allocation for nested buffers: growth, copy-on-write of the
outer and inner blocks, truncation freeing elements), `err_heap_elem_{move,zeros,map_option}`;
models in `tests/models/expects/containers.py` (its own heap model with nested blocks). Every
call runs on interp, interp-spec, C (with ASan + UBSan), wasm-c, JS and the Lean model.

**Benchmark** (`bench/vec/run.sh`): 

`bench/vec/run.sh 5` (2026-11-15, Apple M5 Max, load below 8, the bench lock held):
`clever c` + clang -O3 against Rust (`cargo --release`) doing the same work, best of 5, times
in ms; both sides compute the same checksum. `recPush`: n pushes of a 24-byte record
`Rec(k: U64, v: U64, w: U32)`; `recIter`: then 10 passes; `recSort`: then a stable sort by
`k` (`sortBy`, Rust `sort_by`); `strPush`: n strings made by a template (Rust `format!`) and
pushed; `strSort`: then `sort()`; `mapInsert`: n insertions into n/4 groups of a
`Map<String, Buf<U64>>` (`update`, else `set`; Rust `BTreeMap::entry`); `mapLookup`: then n
`get`s of rebuilt keys.

| op | n = 10^4 | 10^5 | 10^6 | Rust 10^6 | Clever / Rust at 10^6 |
|---|---|---|---|---|---|
| recPush | 0.046 | 0.383 | 2.19 | 1.67 | 1.31 |
| recIter | 0.056 | 0.458 | 4.49 | 4.13 | 1.09 |
| recSort | 0.439 | 7.04 | 77.9 | 23.7 | 3.29 |
| strPush | 0.157 | 1.63 | 16.3 | 34.0 | 0.48 |
| strSort | 1.06 | 15.4 | 239 | 93.6 | 2.55 |
| mapInsert | 1.60 | 22.8 | 366 | 194 | 1.88 |
| mapLookup | 2.59 | 37.9 | 635 | 364 | 1.75 |

Pushing and iterating records is within 1.1–1.3× of `Vec` at 10^6 (more at small sizes,
where the growth policy's copies and the checked accesses dominate); making strings is twice
as fast as `format!`. The sorts are 2.2–4× slower: the generic merge sort of
`collections.clvr` moves elements through checked buffer accesses and the `less` template,
and a `Buf<String>`'s moves are shares and drops (reference-count traffic on each string's
header). The wide map is 1.4–1.9× `BTreeMap<String, Vec<u64>>`: each `update` takes the
value out of its slot and puts it back (three counts and a record rebuilt), and a key is
looked up in the tree and then its value in `v`. These are the first numbers; nothing here is
tuned beyond the single lookup per `update`/`remove`.

**After the container optimizations** (2026-11-16, stream `perf-containers`; `bench/vec/run.sh 7`,
load 0.8–0.9, the bench lock held, times in ms):

| op | n = 10^4 | 10^5 | 10^6 | Rust 10^6 | Clever / Rust at 10^4 / 10^5 / 10^6 (2026-11-15 → now, same-session A/B, load 1.3) |
|---|---|---|---|---|---|
| recPush | 0.078 | 0.408 | 2.19 | 1.62 | 2.48 / 2.98 / 1.18 → 2.09 / 2.59 / 1.18 |
| recIter | 0.047 | 0.444 | 4.33 | 3.98 | 1.77 / 1.46 / 1.08 → 1.57 / 1.46 / 1.07 |
| recSort | 0.266 | 3.99 | 44.1 | 22.9 | 3.11 / 3.40 / 2.93 → 2.36 / 2.35 / 1.93 |
| strPush | 0.169 | 1.66 | 16.5 | 31.2 | 0.53 / 0.54 / 0.52 → 0.49 / 0.56 / 0.53 (`run.sh`) |
| strSort | 0.974 | 13.5 | 181 | 92.1 | 1.89 / 2.26 / 2.62 → 1.87 / 2.06 / 2.01 |
| mapInsert | 1.55 | 23.2 | 371 | 189 | 1.66 / 1.98 / 1.99 → 1.79 / 1.93 / 1.97 (`run.sh`, untouched) |
| mapLookup | 2.58 | 39.4 | 664 | 359 | 1.55 / 1.75 / 1.98 → 1.46 / 1.72 / 1.85 (`run.sh`, untouched) |

The A/B column times the generated C of `bb79b22` (the sources `main` still has for these
programs) against this branch's, alternating, in one session. What changed and why it is sound:

- **Sorting** (§17.4 sorting row): `sortBy` is driftsort-style (natural runs, a stable
  quicksort with branch-free partitions through a separate `n`-element scratch, pairwise run
  merges), `sortUnstableBy` is pdqsort. Every move is the built-in `swap` / `swapWith`
  (§2.2), which checks both indices and makes the blocks unique and moves words without
  reference counting, so a `Buf<String>` sort costs `n` shares and `n` drops once. Any
  comparator (no strict weak order included) gives a permutation and no out-of-bounds access
  (`badOrders`, `badStrings` under ASan). recSort is 1.9× `sort_by` at 10^6 (was 2.9×).
- **Loop length facts** (`Lower.stableBufs`, SPEC-v1 §6.4 item 5): in a loop (or a body)
  that cannot change a `Buf` variable's length, its length is one ghost value, so
  `for (i in lo until b.len)`, `while (i < b.len)` and a `requires hi <= b.len` remove the
  bounds checks of `b[i]`. Ghost code, accepted by the translation validator
  (`--tv-strict`), deleted before emission; a syntactic argument, tested
  (`tests/cases/loop_buf_len`), not proved.
- **Copy-on-write facts** (above): one uniqueness check per buffer per function until a
  share, read, assignment or unknown call; the check is `rc == 1` alone. The reference
  interpreter keeps every check, so the differential runs compare the two. Tested
  (`heap_cow_facts`), not proved.
- **A record assigned a copy of itself** (`Lower.selfCopy?`, 2026-11-17): `r = r.copy(f = v,
  ..)`, `r` a variable (a `var` or a `&mut` parameter) and every new value a scalar, writes
  the fields in place: the new values are computed first, in field order, from the old
  fields, then stored; no field moves and no block of `r` is shared or dropped (before, each
  heap field was shared into a temporary record and the old one dropped), and the
  copy-on-write facts of `r`'s buffers survive it. This is Lower, so every target and the
  reference interpreter run it; the Lean model and the kernel see the ordinary `copy`. A
  record can so keep counters as fields beside its buffers (`Deque`, §17.4).
  `tests/cases/heap_self_copy` (a swap of two fields, a share taken before, a trapping new
  value, a generic record; all targets and the Lean model).
- **Kernel facts** (§9.7): with `--use-proofs`, kernel-proven loop invariants and `ensures`
  of exactly the compiled source (`source_sha256`) reach the fact engine; the bench programs
  carry none yet, so their C is unchanged by it.
- **Field shadows** (`Optimize.shadowCert`, phase `shadow`, 2026-11-18, stream
  `perf/field-facts`; `docs/guides/OPTIMIZER.md`, "Field shadows"). A stack record that stays in
  memory because its address is an argument of a call (`d.growPush(x)` beside inlined
  `pushBack`s) keeps each non-pointer field it both loads and stores in a local as well: a load reads the
  local, a store goes to memory and to the local, and whatever else may write the field (a
  store through another pointer into the record, a fill or copy, a call given the record at
  a parameter its callee may write through) makes the local stale until the next read
  reloads it. It applies to a record whose address is never *kept*: every use of a pointer
  into it is the base of an access, another pointer into it, or an argument of a direct
  call whose callee does not keep that parameter. Kept and written parameters are computed
  from the Flow of the module (never stored as a value, returned, passed to an `extern`, a
  `par` or a keeper; never the base of a write or passed to a writer), so this rests on no
  rule of the source language: only on Flow having no way to make a pointer into a stack
  buffer but to derive it from the `alloca`, and on every access staying inside the object
  its base points into (as scalar replacement already assumed). The translation validator
  checks every function (§6.12: a buffer lent to a call). Pointer fields (handles) stay in
  memory: clang proves a freshly loaded handle distinct from a `restrict` parameter's object
  but not a local merged from several definitions (`HashMap.rebuild` got 3% more instructions
  per insertion with handles shadowed). `tests/cases/field_shadow`: where the local must be
  read again (a store through a borrow of one field, of an array element, of a nested record;
  calls that write; the whole record assigned; a growing buffer; a `par for` capture), on
  every target, expected values from a Python model.

  Measured 2026-11-18 01:20 (Apple M5 Max, 1 thread, the lock held, load 15–17 from other
  sessions' compiles; `bench/vec` `deque` against Rust `VecDeque`, best of 9 per process, 6
  alternating rounds; before = main `24c56b80`): 1.89 / 1.69 / 1.73× Rust at 10^4 / 10^5 /
  10^6 before, **1.44 / 1.40 / 1.34×** after (cycles 1.87 / 1.69 / 1.73 → 1.43 / 1.39 /
  1.34); instructions per step 103.0 → 108.5 (Rust 49.8): the gain is the load of `n` and
  `head` no longer waiting for the store before it. `bench/hashmap` is unchanged to the
  instruction (§17.11). The variants measured and replaced on the way, the compile time and
  the hand-edited bounds on what is left are in `docs/guides/OPTIMIZER.md`.

**Record invariants (designed, not built; 2026-11-18, stream `perf/field-facts`).** The
bounds checks of a container whose shape ties a buffer's length to a field (`HashMap`:
`ctrl.len == HT_HDR + mask + 1`, `ents.len == 0 || ents.len == (mask + 1) << 3`; `Deque`:
`head < slots.len || slots.len == 0`, `n <= slots.len`) stay, because the shape is a fact of
the methods, not of the type (§17.11). The design that makes it one:

- **Where.** `data R(private val ..) invariant (e)`, `e` a `Bool` over the fields and the
  lengths of field buffers, allowed only when every field is private to its file (§8.1):
  then every construction, every `copy` and every operation on a field's buffer is in that
  file.
- **Assumed** (ghost code, SPEC-v2 §1.3, as a value class's `requires`, §1.8): at the entry
  of every function with a parameter of type `R`, `&R` or `&mut R`, and after every call
  that returns an `R` or was given one as `&mut`.
- **Checked** (a run-time `contract` check; the reference interpreter runs every one, the
  fact engine removes the ones it decides): where a value is built (`R(..)`, `r.copy(..)`);
  at each exit of a function of the file that has an `R` as `&mut` or as its result; and
  before each call, inside such a function, that is given the record or a borrow of one of
  its fields, since the callee assumes the invariant and the function may have broken it in
  between. A function that performs no length-changing operation (`Lower.lenOp`) on a
  field's buffer and no assignment of the record needs no check: entry and exit are the
  same state (the argument of the loop length facts above, on the function body).
- **Why it is sound.** A field's buffer changes length only by an operation on that field
  (a share of it is another value: its writes copy), fields are reachable only in the file,
  and every path from a point where the invariant may be broken to code that assumes it
  passes a check. Unsafe `resizeUninit` counts as length-changing. The Lean model and the
  kernel would take the invariant as a hypothesis of every law over `R` and as a goal at
  the same check points.
- **What it would gain, measured** (the generated C edited by hand, experiments only):
  `HashMap` at 10^6, every bounds trap removed: reserved 170 M → 159 M instructions, insert
  309 M → 264 M, cycles under 5% (docs/perf/HASHMAP.md); `deque` with field shadows and the
  uniqueness tests already gone: 88.9 → 82.2 instructions per step, 1.32× → 1.35× Rust at
  10^6 (no gain in time), 1.44× → 1.26× at 10^4.
- **What it needs besides.** The fact engine must derive `h & mask <= mask` and
  `(g << 3) + j < (mask + 1) << 3` from `g <= mask`, `j <= 7` (the linear engine has no rule
  for `and` with a variable mask or for a shift as a multiplication), and the kernel must
  prove the probe loop's invariant, which it does not yet (§17.11).

It was not built: with the checks of each exit and each call, a wrong or missing check
point is a miscompilation that only a test with a broken shape finds, and the measured gain
in time is under 5% for `HashMap`. The uniqueness tests are the larger cost that is left
(below).

strSort is still twice `sort()`: the byte-at-a-time string compare dominates (a word-wise
compare is the next step). recPush at 10^4–10^5 is the growth policy's copies (no `realloc`).


Found and worked around, not fixed (other owners): `clever fmt` fails ("fmt changed the
tokens") on a function whose result is a long sum of parenthesised `if` expressions broken
over two lines (`heap_elem_map` binds the parts to `val`s instead).

**Not built** (each an error where the surface allows writing it):

- a `Buf` of heap elements at an export or extern boundary or in a constant: ``not
  implemented yet: Buf<String>, a Buf of heap elements, at an export or extern boundary``;
  sent between tasks: ``not implemented yet: a Buf of heap elements (..) sent between tasks``;
- optional map values: ``not implemented yet: map values of type U64? (an optional value:
  wrap it in a record)``; a wide map whose value type names a type the program does not
  declare itself (a type parameter, a type of another package): ``not implemented yet: map
  values of type T here (write the type `Map<K, T>` with names the program declares)``;
- map and set keys other than integers up to 64 bits, `Bool`, `Bytes`, `String` and records
  and enums with an `Ord` impl (above): ``not implemented yet: map and set keys of type U128
  (integers up to 64 bits, Bool, Bytes, String, and records and enums with an `Ord` impl, for
  now)``;
- `&Slice<T>` parameters of heap elements (`Slice<T>` is still scalars and plain records);
- heap elements in `par for` bodies (§2.3: no reference counting in parallel regions).

---

## 3. poly: polymorphism, traits, derive, templates, recursion

Owner: `poly`.

### 3.1 Surface

```kotlin
data Pair<A, B>(val first: A, val second: B)

trait Ord {
  fun compare(&this, other: &This): Ordering
  fun lt(&this, other: &This): Bool = compare(this, other) == Ordering.Less   // default
}

trait Monoid {
  fun empty(): This
  fun combine(this, other: This): This
  law assoc(a: This, b: This, c: This): combine(combine(a, b), c) == combine(a, combine(b, c))
  law unit(a: This): combine(empty(), a) == a && combine(a, empty()) == a
}

impl Ord for AccountId { fun compare(&this, other: &AccountId): Ordering = raw.compare(other.raw) }
impl<T: Ord> Ord for Option<T> { ... }

value class Balance(val v: U128) : Ord by v               // delegation

@derive(Eq, Ord, Show, Codec<Scale>)
data Transfer(val dest: AccountId, val amount: Compact<U128>)

fun <T: Ord> max(a: T, b: T): T = if (a.lt(b)) b else a

fun <T> Buf<T>.forEachIndexed(&this, f: (U64, &T) -> Unit) {     // template parameter
  for (i in 0u64 until len) { f(i, this[i]) }
}

fun sumAmounts(xs: &Buf<Transfer>): U128 {
  var t = 0u128
  xs.forEachIndexed { i, x -> t = t + x.amount.v }                 // trailing lambda, &mut capture of t
  t
}

operator fun Fp.plus(this, other: Fp): Fp = add(this, other)

fun len(xs: &Chain): U64 = when (xs) {                               // structural recursion
  Chain.End -> 0u64
  is Chain.Link -> 1u64 + len(&xs.next)                              // field borrow, §2.3
}

fun gcd(a: U64, b: U64): U64 decreases (b) = if (b == 0u64) a else gcd(b, a % b)
```

### 3.2 Type parameters and Mono

- Type parameters on `fun`, `data`, `enum`, `value class`, `trait` methods (not on traits
  themselves in v3; *as built*, a trait may take type parameters, see §3.4), `impl` and extension functions: `<T>`, bounds `<T: Ord>`,
  `<T: Ord + Show>`, or `where T: Codec<Scale>` after the signature. Type arguments are
  types; `const` parameters remain v2 `module` parameters (no `<N: U64>` in v3).
- **Generic bodies are checked once**, against their bounds (like Rust, unlike C++
  templates): inside `max`, `a.lt(b)` is legal because `T: Ord`; `a + b` is not. Errors are
  reported at the definition, not at the instance.
- **Mono** (`Clever/Core/Mono.lean`, at the end of Elab, so Ownership, Secrecy and Lower
  check and compile every instance; amended §15): every generic
  function, type and impl used with concrete type arguments is copied with the arguments
  substituted, named `f<U64, Bytes>` (the Flow name; the C symbol is sanitized as every
  other, `clv_fK_f_U64__Bytes_`; the Lean model's definition is `f$U64$Bytes`);
  trait method calls on a type parameter become direct calls of the chosen impl's method.
  Flow, C and wasm only see monomorphic code. More than 10,000 instances, or an instance
  chain that grows a type (polymorphic recursion: three instances of one generic with
  strictly growing type arguments on one call chain), is an error showing the chain.
- **Type arguments** are `Bool`, integers, arrays of them and records (and enums, `Option`,
  `Result`, heap types as their streams land); `Vec`, slices, tuples and `Unit` are not
  values generic code holds (error at the call). `Slice<T>` with a type parameter `T` is not
  a type (slices keep their v1 element rule). A generic function cannot be `export`,
  `extern`, `const` or `@hw`; its arguments are positional.
- **`isPlain<T>()`** (2026-11-17, stream `sort-plain`): a `Bool`, true when a value of `T`
  holds no heap value, by the type's structure: `Bool`, integers, floats, `RawPtr` and `Vec`
  are plain; an array and a tuple when their elements are; a record when every field is; an
  enum (`Option` and `Result` among them) when no field is boxed and every field of every
  variant is plain; `Buf` (so `Bytes`, `String`), `Map`, `Set`, a slice and everything
  holding one are not. Generic code asks it to choose how it moves values: a plain `T` is
  copied by one load and one store (`a[i] = b[j]`), where for any other `T` that assignment
  is a share and a drop, so such code swaps instead (§17.4). It is `SliceOp.plainTy T` in
  the generic body; Mono puts the literal there in each instance (`Mono.resolvePlain`,
  after the generic types are instantiated; a `!` of it is folded too). The `if` stays, so
  an instance has the shape of its generic, and Lower compiles only the branch a literal
  condition takes: no target runs, checks or pays for the other branch. **Nothing is
  assumed**: the interpreter, C, wasm and JS all run Mono's output, and the Lean model
  gives the question a meaning of its own in the generic definition, `ElemPlain.plain T`
  (a class with one `Bool`; instances for the scalar types, `Array` (not plain), `Vector`,
  pairs, `Option`, `Result`, and one generated per record and enum from its fields; a type
  with none is not plain). A generic function that asks, or calls one that does, takes
  `[ElemPlain T]` for its type parameters, and each instance's `.mono` theorem (§3.8) then
  proves Mono's literal equal to the model's answer, so a wrong literal is a Lean error,
  not a different result. The trust report has no entry for it. A function the program
  itself names `isPlain` is an ordinary function (the question is the call with a type
  argument and no value argument; one type, else an error). Tests: `tests/cases/plain_sort`
  (20 types asked in generic code, a generic function that copies plain elements and swaps
  the others with the difference observed, on every target and in the Lean model),
  `err_isplain_args`, `err_isplain_types`. Not built: the Lean model of a trait method
  with type parameters of its own that asks (its class field has no `ElemPlain` binder).
- **`isWord<T>()`** (2026-11-18, stream `perf/sort-2`): a `Bool`, true when a value of `T`
  is one machine word: `Bool`, an integer of at most 64 bits, a float, `RawPtr`. Everything
  else is not, a 128-bit integer and a record of one word too. Generic code asks it where a
  comparison and a choice between two values must cost no branch: that holds for a word (a
  compare and a conditional move) and not for a record, so the unstable sort gives words
  sorting networks and wider plain elements a partition that moves fewer of them (§17.4).
  It is answered as `isPlain<T>()` is: `SliceOp.wordTy T` in the generic body, Mono's
  literal in each instance (`Mono.wordTy`, put there by `Mono.resolvePlain`), the `if` kept
  and only its taken branch compiled. **Nothing is assumed**: in the Lean model the question
  is `ElemWord.word T`, a class with instances for `Bool`, `UInt8` to `UInt64` (which
  `RawPtr` is there), `BitVec n` when `n ≤ 64` (the signed integers; `BitVec 128` is not a
  word), `F32` and `F64`, and any other type is not a word; a generic function that asks
  either question takes `[ElemPlain T] [ElemWord T]`, and each instance's `.mono` theorem
  proves Mono's literal equal to the model's answer. The trust report has no entry for it.
  A function the program itself names `isWord` is an ordinary function (`isScalar` was not
  free: `std.strings` has a function of that name). Tests: `tests/cases/plain_sort`
  (`words`: 18 types asked in generic code; `wordsDirect`: concrete types, negated),
  `err_isword_args`, `err_isword_types`, on interp, interp-spec, C, wasm and JS. Not yet
  run: the Lean model of a program that asks (its text is generated; Lean has not checked
  the `ElemWord` instances and the `.mono` theorems of the functions that ask).

### 3.3 Inference rule (local, no search)

At a call `f(a1, ..., an)` of `fun <T1..Tk> f(p1: P1, ..., pn: Pn): R`: elaborate the
arguments left to right; for each `i`, match `Pi` against the argument's type by
**first-order matching** (a type variable not yet fixed is fixed by its first occurrence;
later occurrences must be equal, no subtyping, no conversion). Type variables still
unfixed are taken from the expected type of the call (annotation, parameter, return type),
matched the same way. Anything still unfixed is the error `cannot infer T in f: write
f<..>(..)`. Explicit `f<U64>(x)` is always allowed. An argument that needs an expected type
(an unsuffixed integer literal) whose parameter type is not fixed yet is elaborated after the
others and after the expected type (amended, §15), so `val x: U16 = choose(c, 7, 9)` works;
evaluation order is unchanged. `f<A>(x)` is parsed as type arguments when what follows `<`
parses as types closed by `>` immediately followed by `(`; otherwise `<` is a comparison. A lambda argument is elaborated after
the other arguments, with its parameter types taken from the fixed `Pi`. `val b = Buf()`
without an annotation is therefore an error; `val b: Buf<U8> = Buf()` and `Buf<U8>()` work.

### 3.4 Traits and coherence

- `trait Name { members }`: method signatures with optional default bodies, `This` for the
  implementing type, associated constants `const SIZE: U64`, and `law`s. Supertraits:
  `trait Ord : Eq`. No associated types. Trait type parameters were specified only as markers (formats in
  `Codec<F>`, §3.6); *as built* (v0.2.3) a trait may also use them in its signatures, e.g.
  `trait Conv<T> { fun conv(&this): T }` with `impl Conv<U64> for W`, called directly or
  through a bound `fun <A: Conv<U64>> go(a: &A)`.
  A static trait method (no receiver, e.g. `decode`, `empty`) is called on a concrete type
  as `U32.decode(..)` and on a type parameter as `T.decode(..)`, legal when `T`'s bounds
  include the trait (resolution as below, after Mono).
- `impl Trait for Head<params>` gives every method without default, may override
  defaults, and proves (or leaves unproven) each law; an unproven trait law is reported
  like any law (tested by `clever test`, or `assumed`).
- **Coherence rules** (each checked at the `impl`, error otherwise):
  1. at most one impl per (trait, marker arguments, head type constructor) in the whole
     program: `Codec<Scale> for U32` and `Codec<Le> for U32` coexist, two
     `Codec<Scale> for U32` do not (marker arguments are concrete types, compared exactly);
  2. **orphan rule**: the impl is in the package (file before `packages`) of the trait or
     of the head type. The prelude's traits, the built-in types and the declarations of
     package `std` (whose names are the language's, §8.1) are the language's: an impl of a
     language trait for a language type (`impl Monoid for U64`, §5.4) is written in `std`
     or in the build's root package (the program, which no package depends on), and is an
     orphan in any other package, where two libraries could each write one
     (`Pkg.Resolve.checkOrphans`, checked at every impl of a package build, dependencies'
     included; a single file is one package; tests `tests/packages/errors/orphan_{impl,dep,lang}`,
     `tests/packages/coherence`);
  3. no blanket impls (`impl<T> Tr for T`);
  4. a generic impl's bounds are on the head's own parameters only.
- **Resolution** of `T: Tr` for a concrete `T` is a table lookup by (trait, marker
  arguments, head of `T`),
  then the same for each bound of that impl on `T`'s arguments; the argument types are
  strictly smaller, so this terminates and never backtracks. There are no trait objects:
  every call is static after Mono.
- **Builtin impls**: `Eq`, `Ord`, `Show` for integers, `Bool`, `Unit`, `Bytes`, `String`,
  arrays and tuples (not for floats, §5.7); as built, every program that has `Eq`/`Ord` has
  them for `String` and `Bytes` (`Prelude/ord_text.clvr`), `Show` renders a `String` quoted
  and escaped and `Bytes` as `x"..."`, and an `Array<T, N>` has `Eq`, `Ord` and `Show` when
  `T` does (`[a, b]`), each as a derived `Show` renders such a field (tests
  `builtin_text_eq_ord`, `builtin_show_text`); the marker `Share` for every non-affine type
  (§2.3); `Monoid`/`CommMonoid` instances are never builtin (they need laws).
- **Lawful equality and order.** Every `Eq` impl carries the model-level obligation
  `Eq.lawful` (Lean `LawfulBEq`: `a == b ↔ a = b`, stated in the generated model, not in
  Clever surface), and `trait Ord` the total-order laws; builtin and derived impls prove
  them. A user
  `impl Eq`/`impl Ord` may leave them unproven, but every use that relies on them
  (`Map`/`Set` keys §2.2, the rewrites licensed by `CommMonoid` in §5.4, generic proofs
  that turn `==` into equality) requires them **proven**, checked like §5.4's rule.
- **`by` delegation** is allowed only on value classes (and `data` with a single field):
  `value class C(val v: T) : Tr by v` generates an impl whose methods unwrap `This` and call
  `T`'s impl, and rewrap every `This` result **through the checked constructor** (so a
  `requires` on `C` is re-checked, §1.2). Laws carry over by a generated proof (`simp` on
  the unwrapping) when `C` has no `requires`; with a `requires`, the delegated laws hold
  only for runs that do not trap, and they are reported `tested` unless proven by hand.
  A trait with a method that builds a `This` other than through such a result (a static
  method returning a container of `This`) cannot be delegated (error).
- **Operators**: `operator fun T.plus(this, other: U): R` and likewise `minus`, `times`,
  `div`, `rem`, `unaryMinus`, `get` (`a[i]`), `set` (`a[i] = v`); `==`/`!=` use `Eq`;
  `< <= > >=` use `Ord.compare`. Resolution by the left operand's type head, exact; no
  operator for builtin integer, `Bool` or vector types may be declared (error); `+%`, `-%`,
  `*%`, shifts and bitwise operators are not overloadable. `a += b` is `a = a + b`.

### 3.5 Templates: lambdas and trailing lambdas

- A parameter of function type `(A1, ..., An) -> R` (optionally `partial`/`suspend`
  prefixed, §4.2; optionally `once`) makes the function a **template**. Function-typed
  values are **second class**, like borrows: they can be called, or passed on as the
  argument of another template's function parameter; they cannot be stored in a variable,
  field, collection, returned, or captured by another lambda that escapes.
- Lambda syntax `{ x, y -> body }`, `{ body }` with the implicit parameter `it` when the
  expected type has one parameter; when the last parameter has a function type (`(..) -> R`
  or `Fn<(..) -> R>`), a trailing lambda after the call's parentheses binds directly to that
  last parameter even after omitted or named arguments, and `f { .. }` / `f<T> { .. }` omits
  empty parentheses.
- **Receiver function parameters** (`(&mut T).(A1, ..) -> R`, `(&T).(A1, ..) -> R`,
  `(T).(A1, ..) -> R`, unparenthesized `T.(A1, ..) -> R`, `Box<T>.(..) -> R`,
  `Mod.T.(..) -> R`, `T?.(..) -> R`, and `once` variants) bind `this` implicitly to the
  receiver inside a lambda argument (innermost receiver only; an outer `this` is shadowed,
  and a lambda parameter cannot be named `this`). The remaining parameters bind explicitly
  (`{ a, b -> .. }`) or to implicit `it` when there is exactly one non-receiver parameter
  (a 0-arg receiver lambda does not bind `it`, so an enclosing `it` remains visible).
  Receiver function types are Kotlin-style compatible in calls and forwarding with their
  explicit-receiver counterparts (`(&mut T).(A) -> R` ↔ `(&mut T, A) -> R`: invoked as
  `f(recv, args..)` inside the template, and freely forwarded between both parameter forms).
  Receiver function types are template-parameter only and cannot be stored (`Fn<..>`).
- **Captures** are by borrow: a name read inside is a `&` capture, a `var` assigned inside
  is a `&mut` capture. The aliasing rules of call arguments apply to captures for the
  duration of the template call (a `&mut`-captured root may not be another argument).
  An owned heap or affine value moved inside the lambda makes it `once`: the template
  parameter must be declared `once (..) -> R`, and in the template body a `once` parameter
  is **used** at most once on every path, where a use is either a call or passing it on;
  it may be passed on only to another `once` parameter (passing it to a non-`once`
  parameter is an error), no use may be inside a loop, and a template with a `once`
  parameter may not be recursive (directly or through its SCC). All three are syntactic
  checks. This is the affine closure of DESIGN §4.
- Lambdas may not `return`, `break` or use `?` out of the enclosing function (error:
  `non-local exit from a lambda`); their value is their last expression.
- **Mono** specialises each template per call site: the lambda becomes a function
  `outer$lam<line>_<col>(captures..., params...)` (captures as `&`/`&mut`/by-value
  parameters) and the template copy calls it directly. No closure objects, no indirect
  calls exist in Flow.
- **Stored closures** (`Fn` values for the program fragment) are stage P6 and are
  defunctionalised: each function type that is stored gets an enum of the lambdas stored at
  that type, with a heap-allocated environment, and an `apply` match. Still no indirect
  calls. As built (stream `lang-conc`, 2026-11-12):
  - **Types.** A function type is a value type when written `Fn<(A1, ..) -> R>` anywhere,
    or `(A1, ..) -> R` anywhere but a parameter (a parameter of that type still makes a
    template): `val f: (U64) -> U64`, a field `val run: (U64) -> U64`, an element of
    `Array<(U64) -> U64, 3>`, a result `fun adder(k: U64): (U64) -> U64`, a parameter
    `f: Fn<(U64) -> U64>` of an ordinary function. Parameters may be borrows
    (`(&Array<U64, 4>, U64) -> U64`); the result may be a heap value. Each signature is
    one enum of the program, named `Fn<(A1, ..) -> R>` (so messages show the signature).
  - **Values.** A lambda `{ x -> .. }` (`{ -> .. }` without parameters, a new form that
    templates accept too) where a function type is expected, or a plain named
    function (`val g: (U64) -> U64 = sq`; not a template, generic, `suspend`, `extern`,
    `kernel` or `comptime` one, and only at its exact signature) is a value: a new variant
    of the signature's enum, holding the lambda's captures (a named function has none).
    Closed world: after every function and law is elaborated, `Fn<..>$apply(f: &Fn<..>,
    args..)` is generated, a `when` over the variants calling each lambda's function with
    the captures it holds and then the arguments. A value is copied like any enum of
    scalars.
  - **Captures are copies.** A stored lambda outlives its scope, so every capture is by
    value, taken when the lambda is evaluated (a later assignment of the variable does not
    change the function); assigning a captured variable is an error, and so is capturing a
    capability or a slice (a borrow: `err_fs_map_closure`). Not built: capturing a heap value (the environment would hold a heap value
    in an enum, which waits for heap payloads in enums, §1.7), capturing a function of the
    lambda's own type (a recursive environment, which needs the heap environment the
    first bullet describes), stored functions inside generic functions and signatures that
    mention a type parameter, and in constant initializers.
  - **Calls.** `f(args)` of a local, `r.f(args)` of a record field, and passing a stored
    function to a template's function parameter (the copy calls `apply` with `&f`). An
    array element is called through a local (`val f = ops[i]; f(x)`): a call of an
    arbitrary expression is not parsed.
  - **Rules.** Stored functions never cross an export or extern boundary (also inside
    records): their values exist only in one program. `once` stored functions do not
    exist. Logic and laws: `apply` is an ordinary function, so `Effects` infers it
    `partial` exactly when some stored lambda or function of its signature is, and logic
    may call a stored function only when none is (§4.2); laws over code that stores
    functions are stated and tested like any other. Since every target, the Lean model
    included, sees only enums, matches and direct calls, all of them run it unchanged.
  - Tests: `poly_stored` (all targets; a law), `err_poly_stored_*` (assign, heap capture,
    `once`, signature mismatch, a template, a type parameter, its own type, an untyped
    lambda, an export, logic calling a stored function whose lambda is `partial`). `err_poly_lambda_store` and `err_poly_lambda_return_type` keep
    their programs, with the new messages (an untyped lambda; a number where a function is
    returned).

### 3.6 Derive

`@derive(...)` on `data`, `enum` and `value class` generates ordinary Clever impls, printed
by `clever expand --derive F.clvr`:

| Derive | Generates | Laws |
|---|---|---|
| `Eq` | structural `==` | reflexivity, symmetry, transitivity, `Eq.lawful` (proven in the Lean model by `clever_eq_laws` for non-generic, non-recursive types over integers and `Bool`; tested otherwise) |
| `Ord` | lexicographic by field order, variants by discriminant | total order laws (proven) |
| `Show` | rendering of §0.8 F7 | none |
| `Arbitrary` | generator for `clever test` (§7.2): no Clever code; the structural generator of the law tools, a value class through its checked constructor | none |
| `Codec<F>` | `encode(&this, out: &mut Buf<U8>)`, `decode(b: &Bytes, off: U64): Result<Decoded<This>, DecodeError>` composed field by field from each field type's `Codec<F>` impl; enums encode the tag with `F.encodeTag`; value-class invariants re-checked (§1.2) | `roundtrip`, `canonical` (below) |

Derive is rejected (error at the attribute) on a type with an affine field (§2.3: it would
build or duplicate capabilities), `Eq`/`Ord`/`Codec` on a type with a float field (§5.7),
and `Codec<Scale>` on an enum with more than 256 variants (SCALE's tag is one byte).

`trait Codec<F>` is declared in `lib/std/codec.clvr`; formats are marker types
(`data Le`, `data Scale` in `lib/std/codec/{le,scale}.clvr`; as built, all of this is the
compiler prelude `Clever/Prelude/codec.clvr`, §3.11) with impls for the primitive
types (`Codec<Scale> for U32` fixed little-endian; `Compact<T>` value class with SCALE's
compact integers; `Buf<T>` with a compact length prefix; `Option`, `Result`, enums with a
one-byte tag). The laws, for every `x`, prefix `p` and suffix `s`:

```
law roundtrip: decode(p ++ enc(x) ++ s, p.len) == Ok(Decoded(x, p.len + enc(x).len))
law canonical: decode(b, off) == Ok(Decoded(x, n)) implies b[off until n] == enc(x)
```

Under `Codec<Scale>` the derive writes three field kinds out instead of calling the generic
impls: a `Buf<T>` field (compact count, `Eof` before allocating when the count exceeds the
bytes left, then each element decoded where its type is concrete; the prelude's generic
impl rejects heap elements under Mono, so a record with a `Buf<Record>` field did not
compile before), `Bytes` / `Buf<U8>` (a compact length and one append / copy) and
`Array<U8, N>` (one append; one bounds test and a copy loop). `bench/scale` (2026-11-17,
Apple M5 Max, host lock, load 6.4, one thread, best of 9 alternating rounds): a block of
transactions (compact u64 and u128, two `[u8; 32]`, u128, `Vec<u8>`, `Option<u64>`, bool,
`Vec<u32>`) against parity-scale-codec 3.7.5 with its derive (`-C target-cpu=native`, fat
LTO); Clever's bytes equal parity's, and decoding parity's bytes re-encodes to them.
10,000 transactions: encode 217 µs vs 178 µs (1.22x), decode 506 µs vs 477 µs (1.06x).
main cannot compile the benchmark (the `Buf<Record>` field), so there is no before row on
this load; development numbers at load 30-60 were encode 1.08 -> 0.49 ms and decode
1.19 -> 0.90 ms for the derive's own changes. Tested, not proven: `derive_codec_heap`
(a record with `U8`, `Buf<Packet>`, `Buf<U8>`) encoded, round-tripped with prefixes and
suffixes and decoded from good, truncated, overlong and corrupted input against the SCALE
model of `tests/models/expects/poly.py`, on every target.

A derived impl's laws are proven by the generated script `exact Codec.seq_roundtrip ..`
from the field impls' laws (lemmas in the model prelude of `lib/std/codec.clvr`); the
status of a derived law is the weakest status among the field laws it uses, and the trust
report says which. Derived decoders contain no trap site: every read goes through
`T?`-returning getters and `?` (§1.2 rule on malformed input), which `tests/cases/derive_*`
check with `clever checks`.

### 3.7 Recursion in the logic fragment

- A `fun` may call itself or functions of its strongly connected component (mutual
  recursion; declaration order never matters). Each recursive call must be justified by
  one of:
  1. **Structural** (built, stream `lang-data`, 2026-11-12: `Recursion.structuralAt`; one
     parameter position for the whole group, of any enum type, since a value is a finite tree;
     the argument is `&x.f` or `x.f.share()`; Lower emits no guard, and the Lean model's
     `when` is a `match` binding the fields, so Lean checks it as structural recursion and
     each `.mono` theorem of a self-recursive instance is proved by induction on that
     argument; mutual groups and nested inductives get no `.mono` theorem):
     the function has a parameter of a recursive enum type, and at every
     recursive call (within the SCC, at the same parameter position of the callee) the
     argument is a field of a smart-cast variant of that parameter (a strict subterm). Checked
     syntactically.
  2. **Measure**: `decreases (m)` after the signature, `m` an unsigned integer expression
     or a tuple `(m1, m2)` (lexicographic) over the parameters, given on every function of
     the SCC with the same component types. A measure reads only literals, constants and
     by-value public scalar parameters through operations that cannot trap (`+% -% *%`,
     bitwise, comparisons, unchecked conversions, `if`), and calls no function (amended,
     §15: it is then well defined before the recursion is, and the Lean model's
     termination measure is a plain term). A `decreases` on a function in no cycle is an
     error. At each recursive call, after the arguments are evaluated and before the call
     (so before the callee's `requires`), Lower evaluates the callee's measure on the new
     arguments and traps `recMeasure` unless it is strictly smaller (lexicographically) than
     the caller's measure on its own parameters. The check is a trap site like any other and
     leaves only by proof (the v2 `checks` engine removes it like a `while` measure).
     A recursive function may not be `inline` or `@hw`, a recursive call may not be inside
     a `par(gpu) for` body (a CPU `par for` or parallel `let` may hold one, §10.4: its
     outlined body joins the group and carries the measure, §10.9), and a `requires`
     clause may not call a member of its own group.
- Without either: error `recursive function needs a structural argument or decreases (..);
  or make it partial fun` (§4.2).
- **The program fragment** (fixed 2026-11-28, `Recursion.check`): a recursive SCC whose
  functions are all `partial fun` needs neither justification (§4.2: it may diverge). A
  `decreases` on them is still checked. An SCC mixing `fun` and `partial fun` is the error
  `fun f is logic and cannot call partial fun g` at the call from logic into program. Such
  recursion is still a stack check point (§2.5), so `@noabort(strict)` fails on it, and laws,
  contracts and total functions still cannot call it (`tests/cases/partial_recursion`,
  `err_partial_rec_*`, `tests/effects/noabort_partial_recursion.clvr`).
- Recursive functions are stack check points (§2.5): `decreases` bounds termination, not
  depth, and a recursion deeper than the stack traps `stack overflow`.

### 3.8 Lowering

| Stage | Lowering |
|---|---|
| Core | `Ty.tvar`, generic `Func`/`AdtDef`/`Impl` with bounds; trait method calls as `Expr.traitCall tr method tyArgs args` until Mono; lambdas as `Expr.lam` only as template arguments |
| Mono | instances, impl selection, template specialisation, derived code (already Core) |
| Flow, interp, C, wasm-c | unchanged (monomorphic, first-order); recursion is ordinary calls, with the stack checks of §2.5 in native code; `recMeasure` checks are ordinary guards |
| wasm-direct | skip (frozen) for programs using heap or recursion; monomorphic scalar code may pass |
| lean | **generic** definitions: a trait ↦ Lean `class` whose fields are the methods only; each trait law ↦ a separate generic theorem statement, and an impl's law ↦ a theorem about that instance, emitted only when proven (an unproven law is a statement listed as tested/assumed, never a class field filled with `sorry`); an impl ↦ `instance` (Lean's instance resolution is used only inside the model, where coherence is already guaranteed); `==` ↦ the `BEq` instance built from the Clever `Eq` method, and `Eq.lawful` ↦ `LawfulBEq`; a generic function ↦ a Lean def with instance-implicit arguments, so laws can be stated and proven generically. Each Mono instance used by the program also gets its own definition `f$U64`, **printed from Mono's output Core** (never an abbreviation of the generic), and a theorem `f$U64.mono : f$U64 = @f UInt64 _` (§6.3): proven by `rfl` for non-recursive definitions, by `funext` and the equation lemmas (`f.eq_def`/`unfold`, functional induction for structural and well-founded recursion) otherwise. Structural recursion ↦ Lean structural recursion; `decreases` ↦ `termination_by` with `decreasing_by` discharged from the `recMeasure` guard (`if h : m' < m then .. else throw Trap.recMeasure`); templates ↦ Lean higher-order functions (the lambda is a Lean `fun`), `&mut` captures by state passing through the lambda's result |

**Names in the Lean model.** A `proof by lean` text names the program's definitions as the
model spells them, which is their Clever name except where Lean cannot read it:

| Clever name | In the model |
|---|---|
| spelled like a token of Lean, or `rec` (`end`, `at`, `open`) | quoted: `«end»` |
| a global or a type parameter spelled like a name the emitted code mentions (`Array`, `pure`) or that the prelude part of this model declares (`aidxU`, when the program indexes slices), or starting with `_` | `u_Array` (a type parameter: `T_Array`) |
| a local spelled like one of those or like a global, or starting with `_` | `l_Array` |
| a field or a trait method spelled like a declaration Lean generates (`mk`, `rec`), or like a name the types of the same record or trait mention (for a trait with default methods: or like a name of the emitted code) | `f_mk` |
| a variant spelled like a declaration Lean generates (`casesOn`, `ofNat`) | `v_casesOn` |
| a name already taken | a `_` is added |
| an instance `f<U64>`, a definition of another package | `«f$U64»`, `«pkg::f»` |

The keyword table is generated (`tools/gen_lean_keywords.lean`), and what the prelude declares
is read from its text, so neither is a list to keep. Inside a helper (`f.run`, `L.stmt`,
`f.measure`) or a member (`X.f` of an instance, a default method), where the namespace of its
owner is open, a global that would be taken for the owner's is written with the model's module.
The model declares types in dependency order, whatever file or package they come from, through
every type a field mentions (type arguments, `Buf`, arrays, `Option`, `Result`); records that
hold themselves or each other through `Buf` fields are one group of mutual Lean `structure`s,
without `DecidableEq`. Tests: `tests/leanmodel/names.py` (every such word in every position
that declares a name), `tests/cases/lean_*`, `tests/leanmodel/packages.sh`.

### 3.9 Proven, tested, trusted

| Claim | Status |
|---|---|
| Mono preserves meaning | proven per instance in the Lean model by the `.mono` theorems (§6.3), which compare the instance printed from Mono's output with the generic definition, for logic-fragment code; Mono itself (the pass) is tested |
| Coherence and resolution terminate | tested (the rules are syntactic) |
| Derived laws | proven when the field laws are (generated scripts); status otherwise as §3.6 |
| Template specialisation | tested; the Lean model uses the unspecialised higher-order form, so a law is about the template, linked by the `.mono` theorem of the instance |
| Termination of recursion | structural: proven (Lean accepts the definition); measures: checked (trap), proven when the check is discharged |

### 3.10 Required tests

`tests/cases/poly_*.clvr`: generic functions and data with one, two and three parameters;
inference from arguments, from the expected type, and explicit; bounds with defaults and
overrides; supertraits; generic impls (`Ord for Option<T>`); associated constants; `by`
delegation; every operator; templates with `&` and `&mut` captures, `it`, trailing lambdas,
nested templates, `once` lambdas moving a `Bytes` (and passed on to another `once`
parameter); `Codec<Scale>` and `Codec<Le>` impls for the same type; `T.decode(..)` on a
type parameter; a user `impl Eq` whose `==` differs from structural equality (the Lean
model uses it); `.mono` theorems for a generic function with structural recursion and one
with `decreases`; derive of each kind on records, enums
and value classes; `Codec<Scale>` against the vectors of `parity-scale-codec` (compact
integers at every boundary 2^6, 2^14, 2^30, 2^64-1, `Vec<u8>` lengths, `Option`, enums)
recorded in `tests/vectors/scale/` from the Rust `parity-scale-codec` crate (not built, §3.11:
the directory does not exist), and
every non-canonical compact rejected with `Err`; structural recursion over a recursive
enum of depth 10^4; mutual recursion; `decreases` with lexicographic measures; a measure
that does not decrease (trap). `err_poly_*.clvr`: uninferable type argument, body using an
operation not in its bounds, two impls for one head, orphan impl, blanket impl, operator on
`U64`, storing a lambda, returning a lambda, non-local `return` in a lambda, a `once`
lambda called twice or in a loop, a `once` parameter passed to a non-`once` parameter, a
recursive template with a `once` parameter, `&mut` capture aliasing another argument,
recursion without justification, structural recursion on a non-subterm, a measure calling
its own SCC, polymorphic recursion, `by` on a multi-field `data`, derive on a type with a
capability field, `Codec<Scale>` derive on a 257-variant enum. The `.mono` theorems check
in `tests/leanmodel/` for every `poly_*` case. Structural recursion over recursive enums
(depth 10^4) lands with `data` D4 (§0.6).

### 3.11 Files and stages

Files (planned; see the status below for what was built): `Clever/Core/Elab/Poly.lean`, `Clever/Core/Mono.lean`, `Clever/Core/Traits.lean`
(impl table, coherence), `Clever/Core/Derive.lean`, `Clever/Core/Recursion.lean`,
`Clever/Backend/LeanModel/Poly.lean`, `lib/std/{prelude,ord,show,codec}.clvr`,
`lib/std/codec/{le,scale}.clvr`, `tests/cases/{poly,err_poly,derive}_*`,
`tests/vectors/scale/`, `tests/models/expects/poly.py`.

| Stage | Content |
|---|---|
| P0 | Python models, SCALE vectors |
| P1 | generic functions, inference rule, Mono for functions |
| P2 | generic `data`/`enum` (then `Option`/`Result` move to the prelude, §0.7), extension functions on generic heads |
| P3 | traits, impls, coherence, laws in traits, `by`, operators, Lean classes |
| P4 | templates, lambdas, trailing lambdas, `once` |
| P5 | derive (`Eq`, `Ord`, `Show`, `Arbitrary`, `Codec<F>`) with laws; recursion (§3.7) may land any time after P1, its structural tests over recursive enums after `data` D4 |
| P6 | stored closures (defunctionalised); needed only by `concurrency` |

**Status (stream `poly`, 2026-11-11).** Built on all four targets with tests: §3.7 recursion
with measures, and structural recursion over recursive enums (§3.7, `lang-data`); P1 (generic functions,
inference, Mono, the Lean `.mono` theorems including recursive instances); the P3 core:
traits with receiver (`this`, `&this`, `&mut this`) and static methods, default methods and
overrides, impls for records, enums and built-in scalars, bounds `T: A + B`, method calls on
type parameters and concrete types, `T.m(..)` / `H.m(..)`, coherence rules 1 and 3 (rule 2,
the orphan rule, is checked by package builds, `Pkg.Resolve.checkOrphans`; rule 4 has no
generic impls to apply to), and the operators
`plus minus times div rem unaryMinus`. A trait method `m` of `Tr` is the generic function
`Tr.m` with `This: Tr`; the method of `impl Tr for H` is the function named like its
instance, `Tr.m<H>`, so resolution is that name lookup; Mono copies a default body for an
impl that does not override it. The Lean model makes each trait a `class` whose fields all
return `Except Trap` (a field's type cannot depend on which impl traps), each impl an
`instance`, a default body the generic `Tr.m_default`, and bounded generics take
`[Tr T]`. P2 (2026-11-11): generic `data` and `enum` with any number of
type parameters, construction with explicit, expected or inferred type arguments (named
arguments and `copy` included), field reads, `when`/`is` on generic enums, generic functions
over them, constants of generic records, generic records at export boundaries, and extension
functions on generic heads (`fun <T> Box<T>.get(this)`); Mono makes one record or enum per
instance (§15). P4 (2026-11-11): templates with function-typed parameters `(A, &B) -> R`
and `once (..) -> R`; lambdas `{ x, y -> .. }` and `{ .. }` with `it`; trailing lambdas
(`f(a) { .. }`, `f { .. }`, `x.m { .. }`); captures by value (read scalars), `&` (other
reads) and `&mut` (assigned variables), with the call-argument aliasing rules; an owned
heap value moved into a lambda, which must then be `once`; nested templates passing a
function parameter on, lambdas inside templates, recursive templates, generic templates and
templates called from generic functions; the `once` rules (a use per path, none in a loop
or a lambda, passed on only to `once`, no recursion) and the errors for storing, returning
or using a function value, and for `return`, `break` and `?` out of a lambda. Each call site
calls a copy of the template made by Elab (§15). P3 rest (2026-11-11): supertraits (a bound
`T: Ord` gives the methods of `Ord`'s supertraits, an impl needs impls of the supertraits for
its head, cycles are errors), associated constants (`const W: U64` in a trait, `const W: U64
= e` in an impl, read `T.W` / `H.W`), laws in traits (stated for each plain impl as the law
`Tr.law<H>`, proven by the impl's `law name proof by ..` or else tested like any law), generic
impls `impl<T: B> Tr for H<T>` with rules 1, 3 and 4 and resolution through their bounds,
unqualified calls of a trait's own methods in its default bodies and laws, `This` inside an
impl, and the operators `get` (`a[i]`) and `set` (`a[i] = v`, `a[i] op= v`). P5 part
(2026-11-11): `Ordering`, `Eq`, `Ord` and their impls for integers and `Bool` (a prelude, §15);
`==`/`!=` through `Eq` and `<`/`<=`/`>`/`>=` through `Ord` on records, enums with an impl
and bounded type parameters (a user `impl Eq` is what `==` means, in every target and the
Lean model); `@derive(Eq, Ord)` on records, enums and generic types (fields in order,
variants in declaration order; a generic type gets `impl<T: Eq> Eq for H<T>`); `by`
delegation on a single-field `data` (`data C(val v: T): Tr by v`: `This` arguments unwrapped,
a `This` result rebuilt with `C(..)`, static methods and constants to `T`'s impl, the trait's
laws stated for `C` and tested). Stream `core-gaps` (2026-11-11): `==`/`!=` on generic records at their
arguments (structural; a field whose type is a type parameter compares through `Eq.eq`, so
`T: Eq` is needed), and `==`, `!=`, `<`, `<=`, `>`, `>=` on arrays (element by element, the
first differing element decides; elements are anything with the operator: integers,
records, enums, nested arrays), desugared by Elab to a loop over the two operands
(`tests/cases/poly_eq_values`, `err_poly_array_order_bool`). `Show` (stream `core-gaps`,
2026-11-11): `trait Show { fun show(&this, out: &mut Buf<U8>) }` with impls for integers and
`Bool` in the compiler prelude `Clever/Prelude/show.clvr` (appended when a program names or
derives `Show`); `@derive(Show)` on records, enums and generic types renders like §0.8 F7
(`R(a, b)`, `E.V(a)`, `Some(x)`/`None`, `x"hex"`, JSON strings, `[a, b]`), each field of an
integer, `Bool`, `String`, `Bytes`, array, `T?`, record, enum or type-parameter type (the
last three through their own `Show`); a string template formats any value whose type has a
`Show` impl (a type parameter needs `T: Show`) (`tests/cases/derive_show`,
`err_derive_show_field`). `Codec<F>` (stream `core-gaps`, 2026-11-12): traits with marker type
parameters (`trait Codec<F>`; each use `Codec<Scale>` in a bound, `impl`, supertrait list or
derive names a copy of the trait with `F` replaced, so coherence rule 1 and resolution are per
(trait, marker arguments, head); a marker is a type declared in the program; a method that
two such traits give one type, `x.encode(..)` on a `U32` with `Codec<Scale>` and `Codec<Le>`,
is an error that says to call it through a bounded generic function, and the laws of a marker
trait name their methods by trait). The compiler prelude `Clever/Prelude/codec.clvr` (appended
when a program names or derives `Codec`, like `show.clvr`; the spec's `lib/std/codec{,/scale}.clvr`
split waits for a std library) holds `Codec<F>` with its laws `roundtrip` and `canonical` (stated
for every plain impl, through the default methods `roundtrips` and `canonicalOn`), `Decoded<T>`,
`DecodeError { Eof, Invalid, NonCanonical, Overflow }`, the format `Scale` with impls for `Bool`,
`U8`..`U128` and `I8`..`I128` (fixed-width little-endian), `Compact<T>` (`T: CompactInt`, the
unsigned integers; SCALE's four compact modes, every non-shortest form `NonCanonical`, a value
above `T`'s range `Overflow`), and `scaleEncode` / `scaleDecode`. `@derive(Codec<F>)` on records,
enums, value classes without `requires` and generic types (`impl<T: Codec<F>> Codec<F> for
H<T>`): fields in order through their own impls, arrays element by element, `T?` a 0/1 tag
(`Bool?` one byte 0/1/2 as parity-scale-codec), `Result` a 0/1 tag, enums a one-byte tag that is
the variant's discriminant for every format (not `F.encodeTag`), an enum with more than 256
variants or a discriminant above 255 an error. Decoders have no trap site: every read is a
`T?` getter and every failure an `Err`. Tested against a Python SCALE model written from the
parity-scale-codec documentation (`tests/models/expects/poly.py`: compact integers at every boundary,
truncated, invalid and non-canonical input, a second format `Le` for the same types) on interp,
C, wasm-c, JS and the Lean model (`tests/cases/derive_codec`, `err_derive_codec_*`,
`err_poly_codec_*`); `clever test` checks both laws of every scalar impl and `canonical` of
every derived one (`roundtrip` of a derived record or enum runs on generated values, §7.2; the
case also checks it on chosen values). **Heap codecs (stream `lang-data`, 2026-11-12):** the prelude's
`impl<T: Codec<Scale>> Codec<Scale> for Buf<T>` (a compact count, then each element; so
`Bytes`, which is `Buf<U8>`, is a compact length and its bytes, SCALE's `Vec<u8>`; a count
beyond the input is `Eof` before anything is allocated), and derived impls whose fields are
`Bytes`, `Buf<T>`, `String` (written out by the derive as its UTF-8 bytes through the `Bytes`
impl; invalid UTF-8 is `Invalid`), `T?` and `Result` of them: decoders return heap values in
`Result` payloads (§1.8, §2.12) and are destructured (`val (v, next) = ..?`), so a heap value is
moved, never copied. Impls may name `Bytes` and `Buf` as heads (`Traits.heapHeads`; an impl for
both of one trait is an overlap error, and `Buf<T>` in generic code is allowed, Mono rejecting
an instance with a non-scalar element); `String` may not be a head, since the Lean model's
`String` is its bytes and would be a second instance for `Buf<U8>`. The laws of the derived
impls are tested on generated heap values (below). `tests/cases/derive_codec_heap` (interp, C,
wasm-c, JS, Lean model, against the SCALE model of `tests/models/expects/poly.py`), `tests/tools/cases/
test_heap_codec.clvr`, `err_derive_codec_heap`. **Recursive enums (2026-11-13, `lang-data`):**
`@derive(Codec<Scale>)` on a recursive enum (§1.7 D4), generic ones included, encodes a field of
the enum itself in place and decodes through a generated `E$codecDec(b, off, fuel)` whose
`decreases` measure is `fuel`: `decode` starts it at the bytes left plus one, and a field of the
enum is decoded with one less. Every value takes at least its tag byte, so the fuel never runs
out before the input does (the format is SCALE's, unchanged), the decoder terminates by
construction, and the Lean model proves the instance equal to its generic by induction on the
measure. `tests/cases/derive_codec_rec` (all targets; truncated input `Eof`, a bad tag
`Invalid`, 150 levels deep), the `Tx` laws of `test_heap_codec.clvr`. Not built: the `Map` codec (no impl; the
derive names the missing `Map<K, V>: Codec<Scale>`), the recorded vectors of
`tests/vectors/scale/`, the generated proofs of the derived laws (they are tested), and
`Codec` derive on a value class with `requires`. Laws of `Eq` and `Ord` (stream `core-gaps`,
2026-11-12): `trait Eq` states `reflexive`, `symmetric` and `transitive`, `trait Ord` states
`consistent` (`compare(a, b)` is `Equal` exactly when `eq(a, b)`), `antisymmetric` (`Less` one
way exactly when `Greater` the other, which with `compare` being a function is also totality)
and `leTransitive`, so every impl, derived, user or prelude, gets the six as laws
`Eq.reflexive<H>`.. (§3.4 trait laws) and `clever test` checks them; `clever test` and the
law tools now generate enums, `Option` and `Result` (each variant, fields from their own
generators; a recursive sum type at most 0..6 nested values deep, depth 0 taking a variant
without a boxed field), so derived laws on enums are tested too
(`tests/laws/eq_ord.clvr`: the derived and scalar impls pass, a `compare` that disagrees with `eq`
and a cyclic order are found). The three `Eq` laws of the prelude impls for `Bool` and
`U8`..`U128` are proven by Clever's kernel (`law reflexive proof by bv` in the impl, stream
`lang-proofs`, 2026-11-12: `fromCore` now passes a shared borrow of a scalar by value).
`Eq.lawful` (stream `lang-proofs`, 2026-11-13): the Lean model states and proves
`Eq.lawful<T> : ∀ a b, Eq.eq<T> a b = .ok (decide (a = b))` for the signed impls and for every
derived `Eq` on a non-generic record or enum whose fields are integers, `Bool` or such types
(`Core.Derive.lawfulEq`; a recursive type is never one), and their three `Eq` laws are proven
from it by the prelude tactic `clever_eq_laws` (`law reflexive proof by lean: clever_eq_laws`,
written in `ord.clvr` for the signed impls and added by `Core.Derive` to such derived impls);
`clever prove` reports `Eq.lawful<T>` like any law (docs/guides/PROOF_STATUS.md; `proofs/eq_lawful.py`,
`tests/cases/derive_eq_lawful.clvr`). The three `Ord` laws of the prelude impls for `Bool`,
`U8`..`U128` and `I8`..`I128` are proven by the data kernel (`law consistent proof by simp`
in the impl, stream `kernel`, 2026-11-15, §9.7: `Ordering` is an enum). The rest are tested,
not proven: the `Ord` laws of derived and hand-written impls, the `Eq` laws of derived impls on generic or
recursive types or with other fields, of hand-written impls, and of a generic impl
(`Eq for Box<T>`), which are stated only through its users' instances, not generically.
**Not built yet:** `Option`/`Result` as
ordinary prelude enums (they stay the built-in generic enums of §0.7, which behave the same;
the move is cosmetic and waits for a prelude file), the generic statement of a trait law (each impl's instance is stated) and laws
of generic impls, `Eq.lawful` and the proofs of the derived laws beyond the types above (they are stated and tested, above), the heap codecs (above), `by` on value classes (they wait for `data` D3) and on generic records,
the generated proofs of delegated laws (built since, not part of this list: `Eq`/`Ord` for
arrays and tuples, associated constants in constant expressions and unqualified static calls
in impls, §16.9.4); for P4: `partial`/`suspend` function
types, templates in constant initializers, trait methods and operators that are templates,
`Secret` in the type of a stored function (P6: one enum per signature, which would have to
carry the labels), and the higher-order Lean form of a template (§15); for P6
(built 2026-11-12, §3.5), heap captures, recursive environments, generic signatures and
calling an arbitrary expression (a `Buf` of functions and a `Buf` of enums, once on this list,
work since: checked at v0.2.3 on interp, C, wasm and JS, and `clever lean` models them);
`clever expand --sugar` (no stream has built it).

**`Secret` in function types (stream `lang-effects`, 2026-11-12).** A template's function
parameter may take and return `Secret` values: `f: (Secret<U64>, Secret<U64>) ->
Secret<U64>`. The labels are the lambda function's (its parameters' declared labels and its
`retLabels`), so the secrecy checker (SPEC-v1 §9.2) checks the lambda's body against them
(no branch, index or trap on a secret parameter) and its callers against them (a secret
result stays secret; a public result computed from a secret is `no leak by typing`). A
capture keeps the declared labels of the parameter or annotated binding it captures, through
the template copy's capture parameters; a capture of an unannotated binding is public (write
its type `Secret<..>` to capture a secret). A function parameter passed on must agree in its
labels as in its types (`err_sec_fn_pass`). Tests: `tests/cases/sec_fn_types.clvr` (a
constant-time comparison and a keyed sum folded through a template, every target),
`err_sec_fn_{branch,leak,pass}`.

---

## 4. effects: fragments, capabilities, interop

Owner: `effects`.

### 4.1 Surface

```kotlin
// A model of storage: plain data, provable.
data MapStorage(val kv: Map<Bytes, Bytes>, val layers: Buf<Map<Bytes, Bytes?>>)
fun MapStorage.get(&this, key: &Bytes): Bytes? = ...
fun MapStorage.set(&mut this, key: &Bytes, value: &Bytes) { ... }

// The deployed storage: the host's, refined by the model.
cap class HostStorage models MapStorage {
  extern fun get(&this, key: &Bytes): Bytes?          = "ext_storage_get_version_1"
  extern fun set(&mut this, key: &Bytes, value: &Bytes) = "ext_storage_set_version_1"
}

// Logic fragment: total, provable, state passing through &mut.
fun transfer(s: &mut HostStorage, from: AccountId, to: AccountId, amount: U128): Result<Unit, Error>
  requires amount > 0u128
{ ... }

law transfer_conserves(s: MapStorage, f: AccountId, t: AccountId, x: U128):
  total(s) == total(transfer(s, f, t, x).after.s)    // model instance and post-state, §4.6
  proof by ...

pure extern fun blake2b256(data: &Bytes): Array<U8, 32> models Blake2b.hash256  // C accelerator

partial fun serve(out: &mut Out, inp: &mut In) { while (true) { ... } }  // may diverge

fun main(io: Io) {                                        // the only root of authority
  val (out, err, inp, fs, clock, rng, net, args) = io     // Io is a record of capabilities
  out.println("hello")                                    // println takes &mut this and a &Bytes (or a String)
}
```

### 4.2 The two fragments

| Declaration | Fragment | May | May call |
|---|---|---|---|
| `fun` | logic | terminate (bounded `for`, `while .. decreases`, justified recursion §3.7), trap | logic only |
| `partial fun` | program | additionally diverge: `while (c)` without `decreases` (e.g. `while (true) { .. }`), unjustified recursion; `loop { }` was planned here but is not built (no `loop` keyword) | logic and `partial` |
| `suspend fun` | program | additionally suspend (§10) | everything |

- **Program may call logic; logic never calls program** (error at the call:
  `fun f is logic and cannot call partial fun g`). Laws, contracts, `const fun` and
  `comptime` are logic. Templates inherit the effects of their lambda arguments: a template
  declared `fun` with a parameter `f: partial (A) -> B` is `partial`.
- Capabilities (§4.4) are values and are usable in **both** fragments: their effects are
  modelled by state passing, so they do not make code partial.
- **Lean model**: logic functions are `def`s as today. Program-fragment functions are
  emitted as `partial def` (executable by the lean target, opaque to proofs). Since laws
  are logic and cannot mention them, no proof ever depends on them, and they may not
  carry `ensures` (error: `ensures on a partial fun can be neither proven nor checked`);
  their `requires` is a run-time check as everywhere (SPEC-v1 §6). A program-fragment
  function that the lean target cannot run (`suspend`, world I/O) is reported
  `skip: program fragment`.
- **comptime** is logic in what it may observe, but `comptime partial fun` (§7.3) may run
  in it; the Lean model then receives the **computed literal** (the value the reference
  interpreter produced), never a call to the `partial def`, so no definition in the
  logic unfolds to program-fragment code.

### 4.3 Effects in types

`Eff = {abort, partial, suspend}` (foundation F2). For every function the elaborator
infers the set bottom-up over the call graph (SCCs together): `abort` if any trap site
remains in its Core or a callee has `abort`; `partial`/`suspend` from the declaration and
callees. The declared form bounds the inferred one (`fun` excludes `partial`, `suspend`).
Function types write `partial`/`suspend` explicitly; `abort` is always allowed in a
function type. `clever check --effects F.clvr` prints every function's set.

`@noabort` on a declaration is an obligation: after the v2 `checks` engine has run with the
proof manifest, the function and everything it calls must have **no remaining trap site**
(every check removed by proof or analysis, no `!!`, no `trap`). It is checked by
`clever prove` and `clever trust`, not by `clever check` (which cannot see proofs). It
does **not** cover resource traps (`out of memory` at a `halloc`, `stack overflow` at a
check point, §2.5), `boundary` traps, or traps inside host externs and capability
members, so the trust report states exactly that: `noabort (excluding resource, boundary
and host traps): proven`, followed by the count of each excluded kind of site the function
can reach (`allocates: yes/no`, `check points: n`, `host calls: n`), or
`noabort: FAILED (sites ...)`. `check points` counts the `boundary` traps and the functions
of recursive strongly connected components the function can reach (each a stack check
point, §2.5: `decreases` bounds termination, not depth). So a function reported `noabort
(excluding resource, boundary and host traps): proven` with `check points: n > 0` can still
trap `stack overflow` (its native code has the check; on wasm and JS the engine ends it). The
chain of a function without recursion has a size known at compile time; nothing checks it
against the real stack (§2.5). A self call of a `@musttail` function (§6.13) is a loop in the
build, hence no check point; the functions of a mutual cycle are check points with or without
it. The obligation is checked on the code of the build, so it fails
(`no code in this build to check`) for a `suspend` function that no entry point, task or actor
makes the build compile; that of a `suspend` function covers its frame's allocation and its
step function. `@noabort(strict)` additionally requires
all three counts to be zero, and only then is the report line plain `noabort: proven` (a
strict failure on recursion names the functions: `recursive: f, g`). `clever c` and
`clever wasm` with `--require-noabort` fail the build on a failed obligation, checked on the
module the command emits (after its route's passes: C, `--exe`, `--freestanding`, wasm by C or
`--direct`), so with its optimizer options, validator mode and proof manifest, whatever the order of
the arguments; the obligation agrees with `clever trust --use-proofs` and the emitted code. Any
other command rejects the flag. The manifest is trusted input unless `--verify` is given (SPEC-v1 §11.4).
With `--direct` that build has turned self tail calls into loops, which are no recursion; the LLVM
and C routes count them.

What `noabort: proven` rests on (2026-11-17, stream `std-proofs`; the word is the report's,
the obligation is a check of the build, not a theorem of the Lean model): the obligation is
evaluated on the optimized Flow (`Flow/NoAbort.lean`), so a site counts as gone when (a) Elab's
range analysis never emitted its check (its rules are proven sound against the Core evaluator,
`Clever/Core/RangeProofs.lean`, with the trusted links listed there), (b) the linear engine removed
it with a certificate its checker accepted (the checker is proven sound in Lean, SPEC-v2
§1.6), (c) another optimizer pass removed it (interval analysis, constant folding, a proven
`ensures` or loop invariant used as a fact), which the per-build translation validator
checked (§6.12: its value rules are proven, its walker is proven on scalar code with branches and
joins, `checkFunc_sound`, and trusted beyond), or (d) a proof in the
manifest removed it (proven by the kernel or Lean). Lower and the C/wasm backends are tested.
So the line means: no trap site is left in what this build emits, as far as (a), (c)'s
walker, Lower and the backends are right.

### 4.4 Capabilities

- A **capability** is a value of a `cap class` type. User code can never construct one: a
  `cap class` has no constructor. Capabilities enter a program only as parameters of `main`
  and of `export` functions (§4.5), and are passed down by value (moved), by `&` or by
  `&mut`.
- **One host resource, one model value.** State passing is sound only if every host
  resource is represented by exactly one model value at any time. So:
  - every capability is **affine** (`Ty.isAffine`, §2.3), whatever its model, and so is
    anything containing one; there is **no** `share()` of a capability (a capability whose
    model is `Unit` gains nothing from one either); script mode never inserts one (§7.1);
  - capabilities are never elements of `Buf`/`Map`/`Set` (§2.2) and never fields of a
    type with a `derive` (§3.6); concurrent tasks use them only as §10.2 allows;
  - every member whose model function changes the model (state writes, and every read of
    an oracle, which consumes an answer) takes `&mut this`; `&this` is allowed only when
    the model function does not change the model (such as `HostStorage.get`);
  - an **attenuation consumes its parent** (`fun under(this, path: Path): Fs`): the
    result's model is the parent's model together with the restriction, so it still is
    the one model value of that resource. Code that needs the parent back uses the
    template form `fs.withUnder(path) { sub -> .. }` (after poly P4), which lends the
    attenuated view of the `&mut` parent for the call;
  - `Io` is a record of capabilities, not a factory: `data Io(val out: Out, val err:
    Out, val inp: In, val fs: Fs, val clock: Clock, val rng: Rng, val net: Net, val args:
    Buf<String>)` with a private constructor; `main` destructures it or borrows its fields (`&mut io.out`), so
    each stream exists once;
  - an oracle is split for concurrent use by consuming it: `net.split(): (Net, Net)`,
    whose model divides the answer sequence into two independent sequences (§10.2).
- `cap class C models M { members }`: `M` is an ordinary data type (the **model**). Every
  member is an `extern fun` with a `this`/`&this`/`&mut this` receiver and a host symbol, or
  an ordinary function (an *attenuation*: it consumes this capability and returns another
  built from it, as above). For every `extern` member, an extension function of `M` with
  the same name and the same signature (with `M` for `C`) must exist: it is the member's
  meaning.
- **Private members** (2026-11-25): `private extern fun m(..)` or `private fun m(..)` in a
  `cap class C` is called only by the members of `C` themselves (not by extension functions
  `fun C.f(..)`, lambdas passed to a member, contracts or laws): ``m is a private member of
  `cap class C` ``. It is for the host half of a member whose pieces are not safe alone
  (`Fs.withMappedFile`, §4.13).
- **Two kinds of model**:
  - *state* models (storage, output logs, counters): the model is the state itself
    (`MapStorage`); the host implementation is assumed to refine it (§4.7).
  - *oracle* models (clock, randomness, input, network): the model is the sequence of
    answers the outside world will give (`data ClockModel(val readings: Buf<U64>, val
    next: U64)`); reading consumes one. Code that uses an oracle is deterministic given the
    oracle, so laws quantify over it.
- **Standard capabilities** (planned as `lib/std/cap.clvr`; as built, the compiler prelude
  `Clever/Prelude/io.clvr`, §15): `Io` (root; the record above; a `gpu:
  Gpu` field is reserved), `Fs` (attenuations
  `under(path)`, `readOnly()`, consuming), `Out`, `In`, `Clock`, `Rng`, `Net` (with
  `split()`). Their externs are provided by
  `runtime/clever_io.c` (C), by the interpreter (`clever run` with a sandbox root and
  seeded oracles: `--clock`, `--seed`), and by host imports on wasm.
- **Amended 2026-11-15 (stream `std-sys`): the system half.** The capabilities grow, each
  new member with its model function (an oracle answer, like the old ones), so the rule
  above holds unchanged: one host resource, one model value, and the interpreter, the C
  host and the wasm host give the same answers.
  - `Fs`: mode 3 of `open` (read and write, created if missing, not truncated); random
    access `readAt(h, off, buf)` / `writeAt(h, off, src)` (pread/pwrite: the position does
    not move; `writeAt` refuses an appending handle, whose writes always go to the end),
    `seek(h, off)`; `truncate(h, len)`; `sync(h)` (fsync; `F_FULLFSYNC` on macOS) and
    `syncDir(path)` (`.`: the view's own directory); `rename(from, to)` (files, both paths
    confined to the view, replacing `to` atomically); `mtime(path)` (wall-clock
    nanoseconds). Paths keep the rule of §4.13: relative, no empty, `.` or `..` component.
  - `Clock.wallNow()`: the wall clock (`SystemTime`), nanoseconds since the Unix epoch.
    Its model is the oracle `ioWall(stream, n)`; a reading of either clock counts in the one
    sequence `next`. The monotonic `now()` stays the only clock for durations.
  - `In.read(buf)` fills the buffer unless standard input ends.
    `In.readSome(buf)` waits for a single chunk and returns its length, which can be
    shorter than the buffer. Both return zero at EOF or for an empty buffer.
    A closed model snapshot makes all remaining bytes available. The live interpreter
    preserves the observed chunk boundaries on deterministic replay.
  - `Net.listenOn(addr, port)`: a listener on an explicitly named IPv4 or IPv6 address
    (`0.0.0.0`, `::`, a host address); `listen(port)` stays loopback-only, so binding beyond
    loopback is always written out. `connect` takes IPv6 literals; `connectTimeout(host,
    port, ms)`, `recvTimeout(c, buf, ms)` (`netAgain` when the time passed; poll(2));
    `shutdown(c)` (the write half); `setNoDelay(c, on)`; `peerAddr(c, buf)` (`1.2.3.4:5`,
    `[::1]:5`).
  - `Args.env(name): Bytes?` over the pure externs `ioEnvLen` / `ioEnvByte` (read only,
    fixed for a run like the arguments). `Io.env(..)` as a method is not possible: a
    function taking an `Io` other than `main` is refused (§4.5 rule 1), so the String form is
    `io.args.envString(name)` (lib/std/src/io/io.clvr).
  - `main(io: Io): U8`: the value is the process's exit status (interpreter, native, wasm);
    `main(io: Io)` without a result exits 0 as before.
- **Amended 2026-12-10 (issue #56): metadata.** So that programs need no `@symbol` libc
  bindings with per-system struct offsets:
  - `Fs.stat(path): FsStat?`, `data FsStat(val kind: U8, val size: U64, val mode: U32, val
    mtime: U64)`: the entry itself, a symbolic link in the last component not followed
    (`lstat`); `kind` is `fsKindFile` (1), `fsKindDir` (2), `fsKindLink` (3) or `fsKindOther`
    (4), the codes of `scanRead`; `mode` the permission bits (`st_mode & 0o7777`); `mtime` as
    `Fs.mtime`. `.` is the view's own directory. `null` when there is no such entry or the
    path breaks §4.13's rules. Over the private host half `statInto(path, rec)` (a 24-byte
    little-endian record, model `answerInto`).
  - `Fs.readDir(path): Buf<Bytes>?`: the names of a directory's entries in byte order, as
    `entry` lists them (and over it); `null` unless `stat` says directory (a link to one is
    not followed).
  - `Fs.readLink(path): Bytes?`: a symbolic link's target as written (read with
    `readlinkat`, never followed or resolved), `null` for anything else; over the private
    host half `readLinkInto(path, buf)`.
  - `Out.isTty()`: whether the stream (descriptor 1, or 2 for `io.err`) is a terminal:
    `term() != 0`, so no new host member; never in the model, the interpreter or wasm.
  - The environment is `Args.env(name): Bytes?` (above; `io.args.env(b"HOME")`), not a new
    capability: `Io` keeps its fields (each host builds that record by layout).
  Every path is confined exactly as the other members' (§4.13: each component but the last
  opened `O_NOFOLLOW` beneath the view), so neither member reaches or describes anything
  outside the root; the kernel sandbox counts them as `Fs` (`clever_fs_stat`,
  `clever_fs_read_link`).
- **Amended 2026-12-24: permissions.** So that a program can replace a file safely, or write
  one that nobody else may read. `perm` is POSIX permission bits, as `FsStat.mode`; there are no
  octal literals, so 0o600 (`rw-------`) is written 384 and 0o644 is 420.
  - `Fs.create(path, perm): U64`: a new file, open to read and write (a handle as of `open` with
    mode 3), 0 on failure. It never opens what is there: any entry of that name, a symbolic link
    to nothing too, is a failure. The file has the bits `perm` less the process's umask from the
    call that makes it (`O_CREAT | O_EXCL` with that mode), so no other program can open a file
    made with 0o600 even at its start. `perm` is at most 0o777. `Fs.open` still gives a new file
    0o666 less the umask.
  - `Fs.setMode(path, perm): U64`: the bits of a file or directory set to `perm`, at most
    0o7777, whatever the umask: 0, or `fsFail`. A symbolic link in the last component is refused:
    neither it nor what it names changes, also when another program puts one there during the
    call. An open handle keeps what it may do. The system decides who may (the
    owner, or root), and may leave out the set-ID bits without an error (for a group the program
    is not in; in a program with `--sandbox` on macOS).
  - `Fs.copyOwner(from, to): U64`: the owner and group of the file or directory `from` given to
    `to`, no link followed: 0 when `to` has both afterwards, `fsFail - 1` when it has only the
    group, else `fsFail`. The system lets only root give a file away; when that is refused the
    group alone is tried. It may clear set-ID bits, so `setMode` comes after it.
  - `Fs.links(path): U64`: how many names (hard links) an entry has, a symbolic link itself and
    not what it names; `fsFail` when there is none. A rename over a file with several names
    leaves the others with the old text. In the interpreter it is the count of the tree, 1 for
    what the run made.
  - The first three fail in a read-only view (`create` with 0) and confine the path as the other members
    do. None of them is an I/O error in the sense of the next item: no data is lost.
  - A replacement that keeps a private file private: `create(beside, 384)`, write, `sync`,
    `copyOwner(path, beside)`, `setMode(beside, old.mode)`, `close`, `rename(beside, path)`. When
    `copyOwner` answers `fsFail`, the bits of the group would be for another group.
  - The interpreter keeps the bits of its tree and reports them, and does not enforce them. With
    `--root` it reads them and the process's umask, and gives them to the files it writes back; a
    file the run made with bits of its own has them there from its first moment. Without `--root`
    the umask is 0o022. It has one owner, so `copyOwner` of two entries is 0. `clever js` has no
    `main(io: Io)` (§4.5).
  - Tested by `tests/io/modes.py` on the routes of `faults.py`, under several umasks.
- **Amended, unreleased: I/O errors.** An I/O error is never silent. A program that ends
  normally (`main` returns) after an error that lost data reports it, whether or not it ever
  looked:

  | what failed | line on standard error | exit status when `main` gave 0 |
  |---|---|---|
  | a write to standard output | `error: cannot write standard output: REASON` | 1 |
  | the same, because nobody reads the pipe (`EPIPE`) | none | 141 |
  | a read of standard input | `error: cannot read standard input: REASON` | 1 |
  | a read, write, `truncate`, `sync` or `close` of an open file, or a read of a mapped one, for any reason but those below | `error: a file operation failed: REASON` | 1 |

  There is one line for each kind, for its first error, in this order: input, output, files.
  A status other than 0 that `main` chose stays. `REASON` is `input/output error`, `bad file
  descriptor`, `is a directory`, `file too large`, `no space left on device`, or `error
  number N`. A file operation is not reported when the error says that the file cannot do this at
  all, or not now: `EINTR`, `EAGAIN`, `EBADF`, `EISDIR`, `ESPIPE` (a pipe has no offsets) and
  `EPIPE`, and for `truncate` and `sync` also `EINVAL`, `ENOTSUP`, `EOPNOTSUPP` and `EROFS`.
  Every other error is. Up to 0.4.2 the native and simulated programs ended with status 0 and no
  message, and a failed read looked like the end of the input.
  - **Closed pipes** end a program quietly, as for other command-line tools: `SIGPIPE` keeps
    its default action, so the signal ends the program. Where it is ignored (by the parent
    process, by the runtime once a program uses the network, in Node), the write fails, the
    program goes on, and its normal end is quiet with status 141 (128 + `SIGPIPE`).
  - `Out.error(): U64` hands everything written so far to the system and answers 0, or why the
    first write to this stream that failed did. Model: `ioOutError(stream, bytes)`, an oracle
    over what was written. As it takes `&mut this`, bind its answer before it is printed to the
    same stream.
  - `In.error(): U64` is why the last read that found nothing did: 0 at the end of the input,
    else the reason. `readByte` answers 256 and `read` and `readSome` answer 0 in both cases, so
    a program that does not ask treats an error as the end, and its own end reports it. `InPos`
    keeps the answer in a third field, `fault`; its model is `ioInputError(stream, pos)`. A
    host that builds `Io` itself gives `In` 24 bytes instead of 16.
  - `Fs.takeError(): U64` is why the first file operation that lost data did since the last
    call, in any view (0: none did), and takes it over: the end of the program does not report
    it any more. The operations answer `fsFail` as before; an operation the file cannot do at
    all (`readAt` of a pipe) is only that answer. A count smaller than the buffer means the end
    of the file or an error: the next call tells which.
  - Reasons are the system's error numbers. The prelude names those that macOS and Linux share:
    `ioFailed` (5), `ioBadHandle` (9), `ioIsDir` (21), `ioTooLarge` (27), `ioNoSpace` (28),
    `ioClosedPipe` (32).
  - A failed write to standard error can be asked for (`io.err.error()`) but does not change the
    status: there is nowhere to report it, and the output is whole.
  - A descriptor that is only not ready (`O_NONBLOCK`, set by whoever shares it) is waited for;
    this is neither an error nor the end of the input. One transfer is at most 1 GiB, as macOS
    refuses 2 GiB and more; `readSome` may answer less than the buffer in any case.
  - The interpreter keeps its files in memory, so there `takeError` answers 0 and an error of
    writing `--root` back ends the run. It writes output after a run or before it waits for
    input; when that fails before an `Out.error`, it replays the run with the answer. Lean and
    Node open `/dev/null` or fail differently on standard descriptors that are closed at the
    start, so a closed one is a tested error only for native programs.
  - The compiler keeps the same rule for its own output (`clever c F`, `clever fmt --stdout`, the
    value of `main` in `clever run` and `clever script`): it checks the last write too, and exits
    with 1 and a message when it failed.
  - Tested by `tests/io/faults.py` on the interpreter, direct LLVM, cleverlibc through C, libc
    through C, and wasm through clang and `--direct`.

### 4.5 No ambient authority

1. Only `main(io: Io)` receives `Io`. `main` exists only in programs built as executables
   (`clever c --exe`, `clever run`, scripts).
2. An `export` may take capability parameters of any `cap class` except `Io`, **at most one
   per `cap class`** (in host mode two parameters of one class would be the same host
   resource behind two independent model values, and the alias check could not see it).
   In host mode they take no argument on the ABI (the host is the authority for the
   module it loads). In model mode (tests, difftest) a capability parameter is passed as
   its model value (a heap handle), and the final model value is returned as an extra
   result after the declared ones, so the harness can supply the initial state and read
   the final one (F6). The module's export table lists them (`clever trust` prints them
   per export; the lockfile records them, §8.4).
3. Every `extern fun` that is not a capability member must be `pure extern`: deterministic,
   no side effects, its meaning given by `models f` (a Clever function with the same
   signature) or by `ensures` clauses. An effectful extern outside a `cap class` is a
   compile error: `extern fun f has effects only a capability can grant; declare it in a
   cap class, or pure extern with a model`.
4. Consequently a function whose parameters contain no capability performs no I/O,
   transitively, by typing: a dependency that is not passed a capability cannot use it.
5. **The kernel enforces it too** (`--sandbox`, 2026-11-28, `Clever/Backend/Sandbox.lean`).
   The capabilities a build *can exercise* are the classes whose runtime symbols
   (`clever_fs_*`, `clever_net_*`, `clever_io_random*`, `clever_io_read*`, ...) occur in the
   code reachable from `main` (`main` receives all of `Io`; what its code can reach is the
   static fact). `clever c F --exe --sandbox`, `clever build --sandbox` and `sandbox = true`
   in a `[[bin]]` print `clv_install_sandbox()` into the executable and call it first in
   `main`. macOS: a Seatbelt profile, `(deny default)` plus, with `Fs`, read/write beneath the
   real path of `$CLEVER_ROOT` (the directory `Fs` is confined to) and, with `Net`,
   `network*` and the resolver's files; no `process-fork`/`process-exec` ever (no capability
   starts a process). Linux: Landlock (every file right of the running ABI handled, allowed
   beneath the root with `Fs`; TCP bind/connect handled without `Net`), `no_new_privs`, and a
   seccomp filter (`execve`, `execveat`, `fork`, `vfork`, `clone` without `CLONE_THREAD`:
   `EPERM`; `clone3`: `ENOSYS`; without `Net`, `socket` of anything but `AF_UNIX`: `EPERM`).
   Fail-closed: if the sandbox cannot be installed the process exits 70 before `main`.
   `--print-sandbox` prints the capabilities and the profile; the trust report lists them.
   Tested: tests/sandbox/run.sh (macOS 27.3: a probe linked into four programs gets `EPERM`
   for every operation its program has no capability for, and succeeds without
   `--sandbox`; Seatbelt does not mediate `socket(AF_INET)` itself, only its use) and
   tests/sandbox/linux.sh (the same programs on Linux 7.2 in a container, `SANDBOX_LINUX=1`).
   Not covered: what the runtime opened before `main` (the standard descriptors); a custom
   `cap class` linked with `--caps=host` gets no kernel permission of its own, so its host
   code runs under the standard capabilities' profile; other platforms refuse to run.
6. **`@sandbox`: the network, port by port** (2026-12-04). A top-level
   `@sandbox(connect = [443], listen = [8080])` names the TCP ports the program's executable
   may connect to and listen on (each list optional, ports 1 to 65535, each once; at most one
   `@sandbox` per program). A program that declares it always installs the kernel sandbox
   (`clever c --exe` and `clever build` need no `--sandbox`). With `Net` reachable from
   `main`, macOS allows `network-outbound (remote tcp "*:P")` for each `connect` port and
   `network-bind`/`network-inbound (local tcp "*:P")` for each `listen` port instead of
   `network*`; Linux adds Landlock `LANDLOCK_RULE_NET_PORT` rules (`CONNECT_TCP`,
   `BIND_TCP`) with TCP handled, and a kernel without Landlock ABI 4 (Linux 6.7) makes the
   program exit 70. Without `Net` the ports are moot: the network is denied as in item 5.
   Name resolution keeps working (macOS: mDNSResponder; Linux: the resolver's files).
   Hosts are not filtered, only ports; Linux does not restrict UDP. Tested:
   tests/sandbox/ports.clvr in run.sh and linux.sh (the allowed port works by name, the probe's
   bind of another port and connect to port 9 are denied).
7. **`@sandbox(read = [..])`: read-only paths** (2026-12-10, issue #57). `read = ["/etc",
   "/proc", "/sys"]` in the program's `@sandbox` names absolute paths its executable may read
   beneath and never write (each normalized: no empty, `.` or `..` component, a trailing `/`
   dropped; printable ASCII without `"` or `\`; each once). macOS adds
   `(allow file-read* (subpath P))` for each path as written and for its real path (Seatbelt
   matches resolved paths: `/etc` is `/private/etc`), and `file-read-metadata` of each symlink
   on the way; no `file-write*` rule names them. Linux adds Landlock `READ_FILE` (and
   `READ_DIR` on a directory) beneath each, and no other right. A path that does not exist
   where the program runs allows nothing (`/proc` on macOS). Writing stays confined to the
   `Fs` root: a `read` path inside the root (`CLEVER_ROOT=/`, say) cannot be read-only
   (Landlock rights only add up), so the executable exits 70 then; a root inside a `read`
   path (`read = ["/"]`) stays writable. Like the ports, a key left out allows nothing, so
   `@sandbox(read = [..])` alone also denies TCP. `Fs` paths are still relative to the root:
   the paths are for host code (`--caps=host` members, `@variadic` externs such as `open`).
   Tested: tests/sandbox/read.clvr with probe_read.c in run.sh (Seatbelt: reading and listing
   a listed directory reached through `/tmp` works, write, create, unlink and mkdir there are
   `EPERM`, an unlisted directory is `EPERM`, the root stays writable; `read = ["/"]`; the
   control without `@sandbox`; exit 70 for a path inside the root) and linux.sh (the same on
   Linux 7.2, `EACCES`).

### 4.6 State passing: `&mut Storage` is provable

`&mut` parameters are already state passing in the Lean model (`f(&mut x)` is
`x := f'(x)`). For a capability, the Lean model replaces the capability type by its model
type and every extern member by the model's function of the same name. So `transfer` above
is, in the model, `transfer : MapStorage → AccountId → AccountId → BitVec 128 →
Except Trap (Clever.Result Unit Error × MapStorage)`, and laws about it are laws about the
STF. The surface name for the model instance in laws is `f` itself with model-typed
arguments: a law parameter of type `MapStorage` where `f` takes `&mut HostStorage` is
accepted (the elaborator applies the model substitution).

**Post-states in laws.** In a law (and only there), a call of a function with `&mut`
parameters on values, `f(s, a)`, has the generated record type `Post<R, ..>` with
`.result : R` and `.after.<p>` for each `&mut` parameter `p` (its final value), so
`transfer(s, f, t, x).after.s` is the storage after the transfer. Elaboration is local
(the callee's signature gives the record). Properties of one function can equally be
written as `ensures` with `old(s)` on the function itself (SPEC-v1 §6), which `clever
prove` proves like a law.

Execution modes: `clever run`, `tests/run.sh` and every backend by default link the
**model** (the capability value is a model value, members call the model functions;
deterministic and differentially testable). `clever c --caps=host` and
`clever wasm --caps=host` link the externs (for deployment). The agreement of host and model
is **assumed** and listed (§4.7); `tests/caps/` tests it for the standard capabilities
against the runtime.

### 4.7 Extern contracts

- `pure extern fun f(...) models g`: in the Lean model and in `--caps=model` builds, `f` is
  `g` (no axiom). In C/wasm `--caps=host` builds it is the foreign symbol. Assumed: `f = g`.
- `pure extern fun f(...) requires R ensures P` (v1 forbade `ensures` on externs; v3
  allows it). Two forms:
  - **With a satisfiability proof** (`ensures P exists by <proof>`, a proof of `∀ args,
    R → ∃ r, P`): the Lean model declares `opaque f_impl : (args) → {r // R → P}` (Lean
    requires the `Nonempty` witness, which the proof provides) and `f args :=
    (f_impl args).1`. **No axiom**; inconsistency is impossible. The assumption that the
    foreign code meets `P` is still listed (assumed), but no law's status changes.
  - **Without one**: the model declares `opaque f` and the **guarded** axiom
    `axiom extern.f.ensures_k : ∀ args, R → P` (guarded by the extern's `requires`, so a
    correct extern whose `ensures` only holds inside its precondition is not a false
    axiom). These are the only axioms an emitted model may contain; each is listed as
    assumed, allowed by name in the axiom audit, and `tools/proof_audit.lean` reports
    for every law the `extern.*` axioms it depends on: such a law's status is
    `proven (assuming extern.f.ensures_k)`, never plain `proven`. An unsatisfiable
    `ensures` would make those laws vacuous, which is exactly what the qualified status
    says.
- Capability members take their meaning from the model (§4.4); the refinement is assumed.
- `requires` on externs is checked as in v1 (§6.3 of SPEC-v1).

### 4.8 C and Rust interop

- **Clever calling C/Rust**: an `extern` (in a `cap class`, or `pure extern`) names a C
  symbol; the C ABI is v1's (scalars, `(ptr, len)` slices, records by pointer, tuples by
  `sret`) plus heap handles (§2.4). Link inputs are listed in the package manifest
  (`[link] objects`, `libs`, §8.2), never discovered.
- **C/Rust calling Clever**: `clever header F.clvr -o F.h` writes the C declarations of every
  export, the record and enum layouts as C structs with `_Static_assert`s on size and
  offsets, and the heap runtime API. `clever rust F.clvr -o f.rs` writes the same as Rust
  `extern "C"` declarations and `#[repr(C)]` types with layout assertions. A Rust crate
  links the C that `clever c` emits (built by its own `build.rs`, outside Clever's
  hermetic build).
- **Contracts at the boundary**: every export's host obligations (valid non-overlapping
  buffers, ownership transfer of heap values, discard the instance or call `clv_reset`
  after a trap, §2.4) are printed in the generated header as comments and listed in the
  trust report as assumed. What Clever can check at the boundary it checks: enum tags and
  `Bool` bytes (§1.3) and value-class invariants (§1.2) of export arguments and of extern
  results, trap `boundary`.
- **Host functions with a foreign ABI (Substrate).** A host import whose ABI is not the
  Clever one, such as `ext_storage_get_version_1` (an `i64` packed `(ptr, len)` argument,
  an `i64` result pointing at a SCALE-encoded `Option<Vec<u8>>` allocated with
  `ext_allocator_malloc_version_1`), is never bound directly to a capability member.
  It is declared as a **raw import** (`@raw extern fun ext_storage_get_version_1(key:
  U64): U64`, allowed only inside a `cap class` body, private to it, and linked only with
  `--caps=host`), and the member is an ordinary Clever function over it that
  decodes the result into the Clever value (`Bytes?` with the §2.4 block layout) and
  frees the host buffer with `ext_allocator_free_version_1`; who allocates and frees each
  buffer is stated in the adapter's comment. The adapters for the Substrate storage,
  transaction-layer and allocator imports live in `lib/std/substrate/host.clvr` (not built,
  §4.13; Clever,
  so they are differentially tested in model mode against `MapStorage`) with the raw
  imports as their only trusted part; the trust report lists `substrate adapter: tested`
  and each raw import as trusted.

### 4.9 Lowering

| Stage | Lowering |
|---|---|
| Core | `Func.eff`; `Ty.cap name`; `CapDef {name, model, members}`; externs carry `pure`, `models`, `ensures` |
| Flow | a capability value is its model value in model mode, and a zero-size token (no Flow value) in host mode; extern members are `call extern`; nothing new |
| interp | model mode always; `Io` members are interpreter host functions (stdout, args, sandboxed fs, seeded oracles) |
| C | model mode by default; `--caps=host` declares and calls the externs; `runtime/clever_io.c` for `Io` |
| wasm-c | model mode by default; `--caps=host` imports the externs (module `env`) |
| wasm-direct | skip (frozen) |
| lean | capability ↦ model type; members ↦ model functions; `pure extern models g` ↦ `g`; `ensures` externs ↦ `opaque` subtype (with `exists by`) or `opaque` + guarded `axiom extern.*`; program fragment ↦ `partial def` |

### 4.10 Proven, tested, trusted

| Claim | Status |
|---|---|
| Logic never calls program; effect sets correct | tested (Elab); the rule's soundness for the logic is a Gate 0 question (DESIGN §14) |
| No ambient authority | tested (typing rules §4.5); a capability cannot be forged by typing |
| Host capability refines its model | **assumed**, listed per capability and per member |
| `pure extern` equals its model / satisfies its `ensures` | **assumed**, listed; laws that use a guarded `extern.*` axiom are reported `proven (assuming …)` |
| One model value per host resource (affinity of capabilities, consuming attenuations, one capability per class per export) | tested (typing rules); it is what makes the next row meaningful |
| `@noabort` | checked on the optimized Flow of each build (the report says `proven`), excluding resource, boundary and host traps unless `strict`; it rests on the proofs and certificates that removed each site, and also on Elab's range analysis (rules proven, `Clever/Core/RangeProofs.lean`), the translation validator's walker (proven on scalar code with branches and joins, `checkFunc_sound`; trusted beyond) and Lower (tested) (§4.3) |
| Laws about STFs written with `&mut Storage` | proven about the model (state passing); hold for the deployed code modulo the assumed refinement and the Substrate adapter (tested) |

### 4.11 Required tests

`tests/cases/eff_*.clvr`: effect inference across SCCs; templates with `partial` lambdas;
`while (true)` with `break` in a `partial fun`; a law over a function taking
`&mut MapStorage`-modelled capability proven in the Lean model; a `cap class` with state
and oracle models; `main` printing through `Out` (interp and C executables, output compared
with the expect file); `--caps=host` builds of `tests/caps/storage_host.c` (a C hash-map
storage) agreeing with model mode on 1,000 random operation sequences; `pure extern`
with `models` in both modes; `clever header` and `clever rust` outputs compiled against a C
and a Rust test driver (`tests/interop/`), with layout assertions. `err_eff_*.clvr`: logic
calling `partial`, constructing a capability, `Io` in a non-`main` function signature,
effectful `extern` outside a `cap class`, missing model function, model signature mismatch,
`share` of any capability (including `Out` and `Clock`), using `fs` after `fs.under(p)`,
using `io` after destructuring it, an oracle read through `&this`, two `&mut HostStorage`
parameters on one export, a capability as a `Buf` element, `ensures` on a `partial fun`,
`@noabort` with a remaining site (via `clever prove`). Also: a law using a guarded
`extern.*` axiom reported `proven (assuming …)`; an `ensures` extern with `exists by`
emitting no axiom (checked by `proof_audit`); the Substrate adapter in model mode against
`MapStorage` and in host mode against `tests/caps/substrate_stub.c`.

### 4.12 Files and stages

Files (planned; see §4.13 for what was built): `Clever/Core/Elab/Effects.lean`, `Clever/Core/Effects.lean` (inference, fragment
rule), `Clever/Core/Caps.lean`, `Clever/Backend/LeanModel/Effects.lean`,
`Clever/Cli/Interop.lean` (`header`, `rust`), `lib/std/cap.clvr` (built as
`Clever/Prelude/io.clvr`), `runtime/clever_io.{c,h}` (built: `runtime/clever_io.c` only),
`lib/std/substrate/host.clvr` (not built), `tests/cases/{eff,err_eff}_*`, `tests/caps/`,
`tests/interop/`, `tests/models/expects/effects.py`.

| Stage | Content |
|---|---|
| E1 | `partial fun`, effect inference, fragment rule, `@noabort`, Lean `partial def` |
| E2 | `pure extern` with `models`/`ensures`, `main(io: Io)`, standard capabilities on interp and C |
| E3 | `cap class` with models, affinity, attenuation, model/host modes, export capability parameters and their model-mode ABI, `@raw` imports and the Substrate adapter (needs data D2, bytes B3) |
| E4 | `clever header`, `clever rust`, `tests/interop` |

### 4.13 Status (stream `effects`)

Landed (interp, C, wasm-c, Lean model; wasm-direct passes too):

- **E1.** `partial fun` and `export partial fun`; the unmeasured `while (c)` (only in the
  program fragment; Lean `Lean.Loop`, Flow `loop` without the measure check); effect
  inference (`Core/Effects.lean`, least fixpoint over the call graph) and the fragment rule
  for bodies, `requires`, `ensures`, laws and constant initializers; `ensures` on a
  `partial fun` refused; Lean `partial def`; `clever check --effects`; `@noabort` and
  `@noabort(strict)` checked by `clever prove` (exit 4 on a failure) and reported by
  `clever trust` (`Flow/NoAbort.lean`: reachability over the optimized Flow module);
  `clever c --require-noabort` fails the build on a failed obligation.
- **E2 (part).** `pure extern fun`, with `models g` (model mode: every call of `f` is a call
  of `g`; signature and fragment checked) and with `ensures` (Lean: the guarded axiom
  `extern.f.ensures_k`; a law that uses it is `proven (assuming extern.f.ensures_k)`).
  An extern outside a `cap class` that is not `pure` is refused (§4.5 rule 3); the v1
  tests that declared plain externs now declare `pure extern`.
- **E3 (part).** `cap class C models M { extern fun m(&this | &mut this, ..) }` with a plain
  `data` model; extension functions `fun M.m(&this, ..)` as the members' meaning (and as
  methods on `M`); construction, field reads, `copy`, locals, results, array elements and
  record fields of a capability refused; at most one parameter per cap class on an export;
  model mode on every target (`Core/Caps.lean` substitutes `M` for `C` and `M$m` for the
  member, so the Lean model is state passing); contracts see a capability parameter as its
  model (§4.6); export capability parameters are passed as the model value and the final
  value comes back like any `&mut` argument. The end-to-end example
  `tests/cases/eff_stf.clvr` is a transfer STF over `&mut Storage` whose conservation law
  (`ensures total(s) == total(old(s))`) `clever prove` proves (`tests/effects/check.sh`).

Landed by stream `v3c-effects` (2026-11-11):

- **E2 `exists by`.** `ensures P exists by <tactics>` after the last clause of a `pure
  extern` proves the clauses satisfiable; the model then has no axiom for them (§4.7 as
  amended in §15): the law `f.exists` is checked by `clever prove`, the clauses
  `extern.f.ensures_k` are theorems, and a law resting on them is plain `proven` exactly
  when `f.exists` is (`tests/effects/extern_exists*.clvr`).
- **E3 host mode.** `clever c|wasm|wasm-c --caps=host` (`Core/Caps.lean`, `runHost`):
  capability parameters and arguments are erased, a member call is a call of its host
  symbol, given by `@symbol("sym")` on the member (default `C_m`); an `ensures` that names
  a capability parameter is dropped, a `requires` that does is an error, laws are left out.
  `tests/caps/run.sh`: `tests/cases/eff_storage.clvr` (a storage over a 16-entry table
  model) in model mode and in host mode against `tests/caps/storage_host.c` (a C hash map)
  and a JS map on wasm agree on 1,000 random operation sequences.
- **§2.4 for long-running hosts** (the B2 items assigned to this stream): `--trap=return`,
  `clv_trap_status`, `clv_reset` (C and wasm-c) and `--heap=host` (wasm-c, the Substrate
  allocator imports), `runtime/clever_heap_host.h`; `tests/heap/reset/run.sh`.

- **E2 `main(io: Io)`.** The standard capabilities are the compiler's prelude
  `Clever/Prelude/io.clvr` (appended to a program that names any of its declarations):
  `Out` (`write`, `print`, `println`, `printU64`; `write`, `print` and `println` take
  `&Bytes` or a `String`, `out.println("hello")`; model `OutLog(stream, bytes, lines)`), `In`
  (`readByte`; model `InPos(stream, pos)` over the opaque oracle `ioInput`), `Clock` and
  `Rng` (oracles `ioClock`, `ioRandom`) and `data Io(out, err, inp, clock, rng)`. They are
  *world* capabilities (`@world cap class`, allowed only there): on every target a member
  runs the host, which keeps the model value up to date, and the Lean model calls the model
  functions instead (`Program.worldModels`). `main` borrows the run's one `Io`; an `Io`
  cannot be made, copied, stored, or passed to anything but `main`; `main` may take further
  capability parameters (their model's zero value in model mode, the host's with
  `--caps=host`). Hosts: the interpreter (`clever run F main [--clock T] [--seed S]`),
  `runtime/clever_io.c` (`clever c F --exe -o prog [--link host.c]`; the generated C is
  written to a temporary directory and removed once `$CC` has run, unless `--keep-c` or `-g`
  keeps it as `prog.c`, with the parallel runtime in `prog.rt/`) and wasm imports
  (`tests/io/main.mjs`). `tests/io/run.sh` runs hello, the oracles and the end-to-end example
  `tests/io/ledger.clvr` (commands read through `io.inp` drive a `Storage` capability, results
  printed through `io.out`) on all of them and native `--caps=host`; the example's transfer
  law is proven in model mode.
- **Post-states in laws (§4.6).** `f(args).result` and `f(args).after.q` in a law; a
  capability parameter takes its model there (`tests/effects/post_state.clvr`, proven).
- **E4.** `clever header` and `clever rust` (`Clever/Cli/Interop.lean`, also for
  `--caps=host` / `--trap=return`); `tests/interop/run.sh` builds a C and a Rust driver
  against them and the C of `clever c`.
- The trust report of a host build (`--caps=host`, `--trap=return`, `--heap=host`) lists the
  reset obligation, the host symbols and the allocator.

Landed by stream `lang-effects` (2026-11-12):

- **Moves of capabilities (§4.4).** A capability (and a record holding capabilities, such as
  `Io`, and a tuple of capabilities) may be a by-value parameter, a local and a result. Reading
  it by value moves it: `Core/Caps.lean` (`affine`) runs the move checker of §2.3
  (`Core/Moves.lean`) in its capability mode before the model is substituted, so a use after a
  move (on any path, loops to a fixed point) is ``x was moved at L:C: a capability is affine, so
  it cannot be used after a move``; moving a capability out of a borrow (`&`/`&mut` parameter)
  or out of a field or an element is refused. One call cannot borrow a capability, or a field
  that holds one, and move it in another argument (`f(io.fs, io.fs)`, whatever the order and the
  borrow); sibling fields are independent (`f(io.out, io.fs)`). A binding that owns a capability (a `val`, a
  by-value parameter, a destructured component) may lend it `&mut` to its members, as §4.1's
  `val (out, ..) = io; out.println(..)` does (Elab binds it as a `var`; it cannot be reassigned
  through a `val` name). There is still no `share()` and no copy.
- **Attenuations.** A `cap class` body may hold ordinary functions `fun m(this | &this | &mut
  this, ..)` besides its `extern fun` members; only they may build the class
  (`Budget(used, limit)`, the model's fields) and read its fields. `fun capped(this, n): Budget`
  consumes its parent; `fun split(this): (Budget, Budget)` returns a tuple of capabilities,
  bound by destructuring (`tests/cases/eff_moves.clvr`). Destructuring a tuple moves its
  capabilities out one by one and leaves the rest, so a tuple may mix capabilities and heap
  values (`tests/io/cap_tuple.clvr`, `tests/cases/err_cap_heap_tuple_*`). In model mode the instance of a
  generic record over capabilities is renamed to its models' (`Tuple$2<Quota, Quota>`).
  `--caps=host` builds refuse a non-world capability passed, bound or returned by value (an
  erased capability has no value to move; not built).
- **`main(io: Io)` takes `Io` by value**, so `val (out, err, inp, fs, clock, rng, net, args) = io`
  destructures it (`io` is moved; `err_eff_io_destructured`), and its fields can be borrowed
  as before (`io.out.println(..)`).
- **`extern fun m(..) = "sym"`** names a member's host symbol (§4.1), like `@symbol("sym")`.
- **`@variadic(N) extern fun`** (2026-12-10, issue #57): the host function is C variadic, its
  first `N` parameters fixed (a capability member's receiver not counted; `1 ≤ N ≤` the
  parameter count) and the rest passed through `...`, as the platform ABI requires (on Apple
  arm64 variadic arguments go on the stack, fixed ones in registers, so `open`, `fcntl`,
  `ioctl` or `snprintf` called through a fixed-arity prototype read garbage). On a cap class
  member it goes with `@symbol("sym")`, in either order; on a `pure extern fun` before
  `pure`. A parameter after the fixed ones is an integer of at most 64 bits, a `Bool`, a
  `RawPtr` or a borrow of an array or record (no float: C would promote it to `double`, Clever
  passes its bits; no slice, no heap value). Native C declares the import
  `extern R clv_va_f(fixed.., ...) __asm__("f")` (the symbol by an assembler label, so the
  system headers' own prototype never conflicts) and promotes each variadic argument by its
  Clever type (`(int)(int8_t)x` for an `I8`, `(unsigned long long)x` for a `U64`); wasm keeps
  the fixed-arity import (no C varargs across the wasm boundary); model mode runs the model.
  Tested: tests/variadic/run.sh (a C variadic function reads back every kind of argument,
  `snprintf`, `open` creating a file of mode 0640; the fixed-arity control reads the stack on
  Apple arm64), `eff_extern_variadic`, `err_variadic_*`.
- **`Io` is §4.4's record** `Io(out, err, inp, fs, clock, rng, net, args)` (prelude
  `Clever/Prelude/io.clvr`). `Fs` (model `FsAt(dir, ro, ops)`, an oracle of answers
  `ioFsAnswer`/`ioFsByte`): `open(path, mode)` (0 read, 1 write, 2 append; a handle, 0 on
  failure), `read(h, buf: &mut Bytes)`, `write(h, src)`, `close`, `size`, `isDir`, `mkdir`,
  `remove` (a file or an empty directory), `entry(path, k, name)` (the `k`-th name of a
  directory in byte order; `.` is the view's own directory), `openDir`; failures answer
  `fsFail` (`2^64 - 1`). Paths are relative, their components neither empty, `.` nor `..`, so
  a view cannot leave its directory. Attenuations `under(path)` (confined to a directory) and
  `readOnly()` (writes, `mkdir` and `remove` fail) consume the view. `Net` (model
  `NetAt(stream, ops)`): TCP `connect(host, port)`, `listen(port)` (loopback interface),
  `port(l)`, `accept(l)`, `recv(c, buf)`, `send(c, src)`, `close`, and `split(): (Net, Net)`,
  whose model gives the halves the answer streams `2s + 1` and `2s + 2`. `args: Args` with
  `len()` and `bytes(i): Bytes` (pure externs `ioArgCount`, `ioArgLen`, `ioArgByte`; a
  `Buf<String>` as §4.4 says waits for `Buf` of heap elements, §2.12).
  `Fs.fileSize(path): FileSize` reads a regular file's size and distinguishes an absent
  path from other failures. `FileSize.Found(bytes)` carries its size, including zero.
  `FileSize.Missing` means the host lookup reported an absent path. Invalid paths,
  path components that are files, unusable final symbolic links, directories and other
  lookup errors give `FileSize.Failed`. Native and Wasm hosts follow symbolic links
  to regular files. They report absence only when both `stat` and `lstat` report
  `ENOENT`, so a dangling final link is a failure. `Fs.size` still reports `fsFail`
  for all lookup failures.
  Hosts: the interpreter (`clever run F main --root DIR --net FILE -- ARGS`: the tree below
  `--root` is loaded, changed in memory and written back after the run; without `--root` the
  file system starts empty and stays in memory; the network is always the **oracle** of
  `--net`, one peer per line in the order connections are made, `listen` succeeding, `recv`
  giving what the peer has left, what the program sends written to standard error as
  `net H: <bytes>`); `runtime/clever_io.c` (POSIX files below `CLEVER_ROOT`, else the current
  directory; real sockets, or the same oracle with `CLEVER_NET=FILE`; an executable built with
  `--via-c`: the default one, on cleverlibc, has no oracle and exits 126 when asked for it); wasm
  (`tests/io/main.mjs`: Node's files; the oracle only, since Node has no blocking sockets, so
  without `CLEVER_NET` every network operation fails). The JS target does not run `main(io:
  Io)` programs (none of the standard capabilities is built for it). The Lean model of these
  programs checks (their members are the model functions; `main` is program fragment).
  `tests/io/world.sh` runs a file-copy tool (`copy.clvr`, a file or a directory's files), a
  line-count tool (`wc.clvr`, through `readOnly()` and `under`), a TCP echo server and client
  (`echo_server.clvr`, `echo_client.clvr`, the client over `split()`) on the three hosts with
  the oracle (outputs, standard error and the files left compared with hand-written
  expectations), then the server and client natively over TCP on localhost.
- Fixed on the way (§2.3): `break` out of the unmeasured `while` of a `partial fun` dropped
  the heap values declared before the loop (a double drop at the function's end;
  `tests/cases/eff_partial_heap.clvr`).

- **Readiness: non-blocking sockets and a poller** (stream `kv`, 2026-11-13). A server
  that serves many connections from one thread needs to know which are ready. `Net` gains
  `poller()` (a kqueue, or epoll on Linux; a handle, 0 on failure), `watch(p, h, interest)`
  (what poller `p` reports for handle `h`: 1 readable, 2 writable, 3 both, 0 nothing; it
  makes `h` non-blocking), `wait(p, events, ms)` (waits at most `ms` milliseconds,
  `netForever` for no limit, and writes one 16-byte event per ready handle into `events`:
  the handle, then the flags 1 readable, 2 writable, 4 the peer closed, 8 an error, as
  little-endian words, at most `events.len / 16` of them; it answers how many, 0 when the time
  passed, `fsFail` on an error) and `pair()` (two connected local handles `(a << 32) | b`,
  for links between event loops of one process). On a non-blocking handle `recv` and `send`
  answer the new constant `netAgain` (`2^64 - 2`) instead of blocking, `send` may answer a
  partial count, and `accept` answers 0 when no connection is pending. Every accepted
  connection has `TCP_NODELAY`, the listen backlog is 1024 (it was 16), and the C host ignores
  `SIGPIPE`, so a peer that goes away is an `fsFail` of `send`, not the end of the process.
  The models are oracle answers like the other members (`wait` writes the oracle's event
  bytes). **The oracle keeps the simulated network deterministic**: on every host (the
  interpreter, `runtime/clever_io.c` with `CLEVER_NET`, `tests/io/main.mjs`) a watched
  listener is readable while the oracle has peers left, a watched connection is readable
  (and writable, when asked) until it is closed, events come in handle order, and `wait`
  answers `fsFail` when no watched handle will ever be ready again (the network has ended,
  so an event loop stops); `pair()` answers 0 there. `tests/io/poll_echo.clvr` (an echo
  server on one poller that reads in chunks of CHUNK bytes and keeps what the peer has not
  taken) runs in `world.sh` on the three hosts under the oracle, interleaving four peers in
  chunks of 4 bytes, and natively over TCP with `echo_client`.
- `clever c F --exe` links `runtime/clever_rt.c` for a program with suspend functions too
  (it linked it only for `par for`, so a `suspend fun main(io: Io)` whose tasks share the
  executor's lock failed to link with `clv_tasks_lock` undefined).
- **`fs.withUnder(path) { sub -> .. }`** (§4.4): a template member of `Fs` that lends the view
  confined to `path` to the lambda as `&mut Fs` and returns the lambda's `U64`; the parent
  view is usable afterwards and counts the loan's operations (`tests/io/du.clvr` in
  `world.sh`). The result is `U64`, not a type parameter: a template's type argument is not
  inferred from its lambda's result (§3.3). Inside its cap class an attenuation reads the
  fields of a borrowed `this` in place (not a move).

Not built yet: `Post<..>` as a value (only the two projections,
applied to the call itself, exist); `@raw` imports and the Substrate adapter (needs `Bytes?`
results and `Map`); templates with `partial` lambdas (needs poly P4); `suspend` (concurrency).
(Enums at the boundary of `clever header`, once on this list, are built since: the header
declares the enum and exports that take one.) The capability
model is a plain record until `bytes` lands `Map<Bytes, Bytes>`; then `MapStorage` of §4.1 is
an ordinary model.

- **System I/O** (stream `std-sys`, 2026-11-15; the surface is §4.4's amendment, the
  libraries §17.12). Models and hosts:

  | member | model (oracle) | interpreter | C (`runtime/clever_io.c`) | wasm (`tests/io/main.mjs`) |
  |---|---|---|---|---|
  | `Fs.readAt/writeAt/seek/truncate/sync/syncDir/rename/mtime`, mode 3 | `answer`/`answerInto` | in-memory tree (`fsCall`) | POSIX (pread, pwrite, lseek, ftruncate, fsync, rename, stat) | Node `fs`, a position per handle |
  | `Clock.wallNow` | `ioWall(stream, n)` | `--clock T`: `T + n` | `CLEVER_CLOCK=T`: `T + n`, else `CLOCK_REALTIME` | the same |
  | `In.read` | `ioInput` bytes | standard input | repeated `read` | repeated `readSync` |
  | `In.readSome` | available prefix | one chunk | one `read` with EINTR retry | one `readSync` with EINTR retry |
  | `Args.env` | `ioEnvLen`/`ioEnvByte` | only `--env NAME=VALUE` (hermetic) | `getenv` | `process.env` |
  | `Fs.stat/readDir/readLink` (2026-12-10) | `answerInto` (`readDir` over `entry`) | in-memory tree: its permission bits (without `--root` new files 0o644, directories 0o755), directories of size 0, no links | `fstatat(AT_SYMLINK_NOFOLLOW)`, `readlinkat` beneath the view | `lstatSync`, `readlinkSync` |
  | `Fs.create/setMode/copyOwner/links` (2026-12-24) | `answer` | in-memory tree: bits kept, not enforced; one owner | `openat(O_CREAT \| O_EXCL)`; `fchmodat2`, on older Linux `chmod` through an `O_PATH` descriptor, on macOS `fchmodat(AT_SYMLINK_NOFOLLOW)`; `fchownat`; `fstatat` | `openSync`, `chmodSync`, `lchownSync`, `lstatSync` |
  | `Out.isTty` (2026-12-10) | `term() == 0`: never | never | `isatty` | never |
  | `Out.error`, `In.error`, `Fs.takeError` (unreleased; §4.4, "I/O errors") | `ioOutError`, `ioInputError`, `answer` | errors of the interpreter's own descriptors; files never fail | `errno` | `errno` of the exception |
  | `Net.listenOn/connectTimeout/recvTimeout/shutdown/setNoDelay/peerAddr` | `answer`, `recv` | oracle | sockets, or the oracle (`CLEVER_NET`) | oracle only |
  | exit status of `main(io: Io): U8` | — | exit code | `return` of `main` | `process.exitCode` |

  **Determinism.** Under the oracles every new member is a function of the world: the
  interpreter's file times are the tree's (`--root` reads them) and `T` for a file the run
  writes; a crash never happens there; under the network oracle peer `k` is at
  `127.0.0.1:(50000 + k)`, `listenOn` binds nothing, `recvTimeout` never times out (the
  oracle's peer has sent everything it will), `shutdown` makes later `send`s fail. A
  native run without `CLEVER_CLOCK` / `CLEVER_NET` is the real world and not replayable,
  as before. `tests/io/sys.sh` (in `tests/io/run.sh`) runs `sysfs.clvr` (every `Fs` member,
  the readers and writers, the log over `Fs`, the clocks, the environment, standard input,
  exit status 5) and `sysnet.clvr` under the oracle on the interpreter (twice), native and
  wasm with byte-identical output and files, then natively over TCP on 127.0.0.1 and `::1`
  (skipped when the host has no IPv6 loopback) on ephemeral ports. **JS** does not run
  `main(io: Io)` programs (unchanged, above), so none of this is on JS; the libraries of
  §17.12 run on JS over in-memory streams. The Lean model calls the model functions
  (§4.6).
- **Mapped files: `fs.withMappedFile(path) { b -> .. }`** (2026-11-25). A template member of
  `Fs` that lends the bytes of a regular file to the lambda as `&Bytes`, without copying them
  natively, and answers `FileMapping.Done(v)` (`v : U64` what the lambda returned),
  `FileMapping.Missing` (no such file, as `fileSize`) or `FileMapping.Failed` (an invalid path,
  a directory, a symbolic link in the last component, a file that is not regular or not
  readable, one this program has open for writing, one whose size changed while it was being
  mapped, or the host could not map it). An empty file gives an empty slice.
  - **Scoped, not owned.** The lambda's parameter is a slice (SPEC-v1 §3.2), so it cannot be
    returned, stored in a variable, a record, a `Buf` or a stored function, shared, or passed
    as `&mut`; sub-slices of it neither; lambdas cannot leave the function early, so the
    mapping is released exactly once, on the only way out, and nothing can name it afterwards
    (`tests/cases/err_fs_map_*`). An owned `MappedBytes` handle is **not** offered: a
    capability is affine, so one that is never closed is accepted, and a drop runs no host
    call, so it would leak; and a function cannot return the borrow `asSlice()` would need.
    The bytes are an ordinary `&Bytes`: `b[i]`, `loadLe64`, `sub`, `chunksExact`, check
    elimination and `@noabort` see nothing special.
  - **This program does not write a mapped file.** The view itself is borrowed for the call;
    a sibling view (`split`) that opens the file for writing (modes 1, 2, 3; compared by device
    and inode, so through hard links too) gets 0, and a file with a handle open for writing is
    not mapped. Removing or replacing it (`remove`, `rename`) is allowed: the mapped file is
    the old one. Not excluded: a `write` already inside the kernel in another task when a
    third task closes its handle.
  - **Host assumption** (listed by `clever trust`, `mapped files`, for a C build that uses it).
    While a file is mapped, **no other process writes or truncates it** (nor does this one
    through standard output redirected to it). Truncated: a read past
    the new end is `SIGBUS`, the end of the process. Written: the bytes change behind a
    `&Bytes`, which the optimizer (Clever's and the C compiler's) takes as constant, so a
    value may be read twice and differ, also one that was just checked against a bound: the
    program's behaviour is then undefined. `MAP_PRIVATE` does not prevent it. Where the
    assumption does not hold, read the file (`readAt`, `BufReader`): the copy is the program's.
    Files whose size the host does not report (`/proc`) are empty here.
  - **Hosts.** C: files of more than 64 KiB (`CLV_MAP_MIN`) are mapped (`PROT_READ`,
    `MAP_PRIVATE`; one page more for the block header, so the bytes are the block of an
    immortal `Bytes`, §2.4; the descriptor is closed at once), smaller ones are read into
    memory, which is cheaper (their descriptor stays open for the call, so that their inode
    is not reused). Neither counts against `@limits(heap)`. `-DCLEVER_SIM` builds,
    the interpreter and wasm (`tests/io/main.mjs`) lend a copy in the program's own heap, which
    does count: there a file larger than the limit is the trap `out of memory`. (`Fs` has no
    simulated file system of its own in a `-DCLEVER_SIM` build: it reads `CLEVER_ROOT`, as the
    other members do.) All of them keep the write exclusion. The JS target runs
    no `main(io: Io)` program; `--freestanding` refuses host calls, these too. A trap inside the lambda ends the process; a build that returns traps to its
    host (`--trap=return`) keeps the mapping, and the exclusion, until the process ends.
  - **Model.** Oracle answers (the open, the length, the release) and the bytes `ioFsByte` of
    the given length, like `readAt`'s: a law about a function that maps a file holds for
    every contents and length. The host members behind it are private to `Fs` (§4.4).
  - Tests: `tests/io/mapfile.sh` (in `tests/io/run.sh`).
- Fixed on the way: the Lean model printed an `impl` for a capability (`impl Read for Fs`)
  as an instance for the capability type, which the model does not have; it is now the
  instance for its model (`Read FsAt`).
- Not built: rename of directories; `mtime` of a file the interpreter writes is `T`, not a
  reading of its clock; a non-blocking `connect` through the poller
  (`connectTimeout` blocks the caller up to its limit).

---

## 5. gpu: Metal first

Owner: `gpu`. **User decision: Metal is the first and, in v3, the only GPU target.** All
of this section builds on the Metal kickoff, which is on `main` (`par(gpu) for`,
`clever metal`, `Clever/Flow/GpuKernel.lean`, `Clever/Backend/Metal.lean`,
`Clever/Cli/Metal.lean`, `runtime/clever_metal.m`, `tests/metal/run.sh`; SPEC-v1 §10.5 on
`main` describes it as built). Everything is built and measured on
the macOS host (`mac sh -c ...`); the Linux VM has no Metal and runs only the
interp/C/wasm-c meaning of each construct.

### 5.1 Surface

```kotlin
kernel fun mix(i: U64, out: &mut U32, a: &Slice<U32>, k: U32) {   // profile checked here
  out = a[i] *% k ^ (i.truncU32())
}

export fun run(out: &mut Slice<U32>, a: &Slice<U32>, k: U32) {
  par(gpu) for (i, o in out.elements()) { mix(i, o, a, k) }          // & captures of slices
}

value class MaxU64(val v: U64)
impl Monoid for MaxU64 { ... }                         // empty, combine; laws optional
impl CommMonoid for MaxU64 { ... law comm(..) proof by ...; law assoc ...; law unit ... }

fun maxOf(xs: &Slice<U64>): U64 =
  (par(gpu) reduce for (i, x in xs.elements()) { MaxU64(x) }).v
```

### 5.2 `kernel fun`

`kernel fun` is an ordinary logic function (callable from CPU code, where it means what it
says) whose body and callees must satisfy the **kernel profile** at the declaration,
not only at a launch (error `kernel fun f: <rule> at line:col`). The profile is the one
the `metal` stream checks on `par(gpu)` bodies (no `extern`, no `par`, no `Vec`, no
hardware intrinsic or primitive without a scalar expansion, no pointer stored or chosen at
run time between arrays) plus: no heap type, no capability, no recursion, no `partial`.
`par(gpu) for` bodies are checked against the same profile; a body may call `kernel fun`s
and ordinary functions that pass the profile.

### 5.3 Launches

- `par(gpu) for (i, c1 in X1.chunksExact(N1), ...)` as built by `metal`, plus
  `X.elements()` (= `chunksExact(1)` with `c : &mut T` instead of `&mut Array<T, 1>`).
- **Captures** extend the `metal` rules: besides by-value scalars, a body may read
  `&Slice<T>`, `&Array<T, N>` and `&` records from outside (as Metal `device const`
  buffers; constant tables as `constant` data). Writes stay limited to the chunks: **the
  only `&mut` a kernel sees is its own partition**, so a launch is provably the sequential
  loop (DESIGN §8), on the same argument as SPEC-v1 §10.3.
- **Meaning**: the sequential chunk loop, on every target. Only `clever metal` launches.
- **Kernels are AOT-compiled** (DESIGN §8): `clever metal` runs `xcrun metal` and
  `xcrun metallib` (present on the host: Metal toolchain 27.1) and embeds the `.metallib`
  in the launch stub; the runtime uses `newLibraryWithData`. Source compilation at first
  launch (today's `newLibraryWithSource`) stays available as `--msl-source` for machines
  without the toolchain and is reported in the trust report as `runtime MSL compilation`.

### 5.4 Reductions: a fixed tree; proven monoids license more

*As built (§5.11):* the tree semantics below holds on every target, but the mechanism
described here is **superseded**. There is no `Clever.treeFold`, `Expr.parReduce` Core node,
`Clever/Flow/Reduce.lean` or `clv_par_reduce`: Elab desugars a reduction to ordinary loops
with a stack of subtrees, and Metal uses no threadgroup-memory or SIMD-group levels (they
were prototyped and not needed). Read the mechanism below as the original design.

`par reduce for (i, c ...) { body }` and `par(gpu) reduce for (...) { body }` are
expressions of the body's type `M`, which must have an impl of `Monoid` (`empty`,
`combine`; `lib/std/src/algebra.clvr`). Laws are **not** needed for the construct to have a
meaning or to run in parallel; they license further rewrites. Value classes make this
cheap: `MaxU64(x)` is a `U64`.

- **Meaning: a fixed, specified tree.** The grain size `G` is a compile-time power of two
  (`par reduce(grain = G)`, default 1024). The `n` indices are split into `⌈n / G⌉`
  consecutive grains; each grain is folded in index order (`acc = empty(); acc =
  combine(acc, body(i))`); the grain results are then combined by a **balanced pairwise
  tree in index order**: at each level, adjacent pairs `(r0, r1), (r2, r3), ...` become
  `combine(left, right)`, and an odd last element is carried to the next level unchanged,
  until one value remains. An empty range gives `empty()`. This value does not depend on
  the thread count, the threadgroup size or the schedule, and **every target computes
  exactly this tree**: interp, C and wasm-c sequentially, the Lean model as
  `Clever.treeFold G`, CPU `par reduce` with grains on the pool and the levels in the
  caller, Metal with one thread per grain, the first `log2 T` levels in threadgroup memory
  (threadgroups of `T` grains, `T` a power of two, start at multiples of `T`, so their
  pairs are exactly the global pairs and the odd carry happens only in the last group),
  and the host continuing the same pairwise levels on the per-threadgroup partials. So
  `tests/run.sh`, which runs without a proof manifest, exercises the parallel meaning on
  every target, and a non-associative `combine` (for example projective elliptic-curve
  point addition, where different bracketings give different but equivalent
  coordinates) still has one deterministic result.
- `combine` must be a total `kernel fun` (no trap site after analysis), so the trap
  behaviour of a parallel run cannot differ from the reference.
- **What proven laws add.** When `M` has a `CommMonoid` impl (`trait CommMonoid : Monoid {
  law comm(a: This, b: This): combine(a, b) == combine(b, a) }`) whose `assoc`, `unit`,
  `comm` and `Eq.lawful` (§3.4) are all **proven** (status `proven` in the manifest given
  with `--use-proofs`, or in the same build), then (a) the tree equals the sequential fold
  `acc = empty(); for i in order: acc = combine(acc, body(i))` (`CommMonoid.treeFold_eq_foldl`,
  which needs only `assoc`, `unit` and `Eq.lawful`), so laws may use the sequential
  meaning, and (b) the lowering may use any bracketing, permutation or run-time grain size
  and hardware atomics (`CommMonoid.fold_perm`, `fold_tree`). Atomics are used only when
  `combine` is recognised as one of `+%`, `min`, `max`, `&`, `|`, `^` on `U32` (Metal
  `atomic_uint`), whose laws the prelude proves. With any of these laws merely tested or
  assumed, the build uses the fixed tree; nothing is an error, and `clever trust` reports
  which reductions ran as the fixed tree and which used the licence.

### 5.5 Lowering

*Superseded where it concerns reductions* (§5.4 note, §5.11): the `Expr.parReduce`,
`clv_par_reduce` and `Clever.treeFold` rows below were never built.

| Stage | Lowering |
|---|---|
| Core | `Func.kernel : Bool`; `Stmt.parFor` with mode `gpu`; `Expr.parReduce monoid grain mode src body` |
| Flow | as `metal` (kernel outlining by `GpuKernel.extract`); reductions add a partials buffer and the host's remaining pairwise levels (§5.4) |
| interp | sequential loop / the fixed tree computed sequentially |
| C, wasm-c | sequential loop / fixed tree (`par reduce` on CPU through `clv_par_reduce` in `runtime/clever_rt.c`, C only, same tree) |
| metal | MSL printer + launch stub + AOT metallib; reductions as above |
| wasm-direct | skip (frozen) |
| lean | sequential `for` loop / `Clever.treeFold G` over the index range; `treeFold_eq_foldl` and the order-independence theorems live in the algebra prelude |

### 5.6 Proven, tested, trusted

| Claim | Status |
|---|---|
| `par(gpu) for` equals the sequential loop | tested (`tests/metal/run.sh` on the host); rests on the profile and capture rules (tested) and MSL printer, Metal compiler and driver (**trusted**) |
| Every target computes the fixed tree of §5.4 | tested (difftest on every target, Metal on the host) |
| Reduction equals the sequential fold | proven at the algebra level (`treeFold_eq_foldl`, `fold_perm`, `fold_tree`) when the monoid's laws and `Eq.lawful` are proven; otherwise not claimed (the meaning is the tree); that a licensed lowering is a bracketing/permutation is tested |
| Kernel profile | tested (compile-time rules) |

### 5.7 Floats

Owner `gpu` (floats matter first on GPUs). Types `F32`, `F64`; literals `1.5f32`,
`2.0f64`; `+ - * /`, `sqrt`, `fma`, comparisons, conversions `toF64`, `truncU32` (trap
`overflow` when out of range or NaN), `toBits()`/`F64.fromBits()`.

- **Excluded from consensus**: a module or package marked `@consensus` (or a build with
  `--consensus`) rejects every float type and operation (compile error naming the site).
- **Deterministic mode (default)**: IEEE 754 binary32/binary64, round to nearest even, no
  contraction (`-ffp-contract=off`, no fast math), `fma` only when written; `toBits` of a
  NaN returns the canonical quiet NaN (`0x7FC00000` / `0x7FF8000000000000`), so NaN
  payloads are never observable. On Metal, `F32` is the same arithmetic, bit-identical to C
  on the device, subnormals included: every F32 operation is allowed in kernels, `+ - *
  fma / sqrt` computed as the next bullet but one says. Fast math must be
  off on **both** routes, because the `metal` compiler enables it by default: the AOT
  route (§5.3) passes `-fno-fast-math` (and, where the installed compiler accepts them,
  `-fmetal-math-mode=safe` and `-ffp-contract=off`; G4 records on the host which flags
  the toolchain accepts, in §15), and the `--msl-source` route sets the math mode
  explicitly in `MTLCompileOptions` (`mathMode = MTLMathModeSafe` where available, else
  `fastMathEnabled = NO`). A test checks that AOT and source builds give bit-identical
  results on the float kernels.
- **No `F64` on the GPU.** Apple GPUs have no `double` in MSL, so `F64` anywhere in a
  `kernel fun` or `par(gpu)` body is a compile error (`F64 is not available in Metal
  kernels`). `F32` only.
- **Subnormals on Metal** are measured, not assumed: G4 runs the `flt_*` subnormal cases
  as Metal kernels on the device in safe mode, and the outcome is recorded in §15. **Measured (G4, 2026-11-12, Apple M5 Max, safe
  math, AOT and `--msl-source` alike): the GPU flushes F32 subnormals to zero**, as
  operands and results of `+ - * fma` and in its comparisons (`gpu_flt`'s first version:
  `0 + 2^-149` gave `+0`, `1 * (2^-126 - 2^-149)` gave `+0`, `0 < 2^-149` was false).
  **Exact F32 on the device** (user decision 2026-11-12, replacing the rejection): the MSL
  printer computes each F32 `+ - * fma / sqrt` as the hardware operation plus an integer
  test of the bits, and when the test fails, as an exact routine in integer code (round to
  nearest even, subnormals kept, canonical NaN; `Metal.floatHelpers`), so kernels are
  bit-identical to C, subnormals included:
  - `+` (and `-`, which is `+` of the negation): the hardware sum is kept when its magnitude
    is at least 2^-101 (a flushed subnormal operand is then below half an ulp of the sum, so
    flushing it changes nothing); otherwise the exact routine.
  - `*`: kept when the magnitude is in [2^-125, ∞] (a flushed operand makes the product ±0,
    or NaN with ±∞, and a subnormal or flushed product lies below 2^-125).
  - `fma`: kept when no operand is subnormal, neither factor is zero, the factors' exponent
    fields sum to at least 129 (the exact product is at least 2^-125) and the result is at
    least 2^-101 and not NaN.
  - `/` and `sqrt` (Metal's are not correctly rounded in every mode): `precise::divide` /
    `precise::sqrt`, kept when the operands and result are normal, the result is not a
    power of two, and a remainder test proves it correctly rounded: for `/`,
    `|fma(-q, y, x)| < |y|·ulp(q)/2`; for `sqrt`, `-(q - u)·u < fma(-q, q, x) < q·u` with
    `u = ulp(q)` (both bounds are floats, computed exactly, and a rounded remainder lies
    strictly inside them only if the exact one does; a quotient or root is never a
    midpoint).
  The routines and tests are checked against the host FPU on 10^8 random and edge operands
  with a simulated flushing GPU whose `/` and `sqrt` are off by up to two ulps (every F32
  for `sqrt`), and on the device: `gpu_flt_arith` in `tests/metal/run.sh`, 6.4·10^7 random
  operands per operation and every F32 for `sqrt` (a one-off check, not in the suite).
  Comparisons are computed on the bits as integers (NaN unordered, ±0 equal, otherwise
  sign-magnitude order); `-x`, `abs`, `toBits`/`fromBits` and the conversions to and from
  integers need no FPU (an integer never converts to a subnormal, and a subnormal
  truncates to 0 either way; Metal's conversions round to nearest even, checked on the
  device).
- **No `Eq`/`Ord` impl for floats.** The comparison operators exist as IEEE primitives,
  but floats implement neither `Eq` nor `Ord` (NaN breaks reflexivity and totality), so
  they cannot be `Map`/`Set` keys, and derive rejects float fields for `Eq`, `Ord` and
  `Codec` (§3.6).
- **`FastF32`, the approximate float** (user decision 2026-11-12; it replaces the `@fast`
  annotation planned here before). A type, not a mode: the same 32 bits as `F32`, but no
  promise about exact results.
  - Semantics per target: on the CPU targets (interp, C, wasm, JS, the Lean model) IEEE
    binary32, exactly as `F32` (contraction would be allowed, none is done today, so the
    CPU targets agree bit for bit). On Metal, native fast math: the hardware `+ - *`
    (subnormals flushed to zero), `fma`, `fast::divide`, `fast::sqrt`, comparisons on the
    FPU; none of the integer tests of exact `F32`.
  - Surface: `+ - * /` and `+= -= *= /=` on two `FastF32`, `-x`, the comparisons (IEEE
    primitives, as for `F32`), `x.sqrt()`, `x.abs()`, `x.fma(y, z)`; unsuffixed literals
    where a `FastF32` is expected (`var s: FastF32 = 0.0`; a suffixed `1.5f32` is an `F32`).
    Conversions only explicit: `x.fast()` (`F32` → `FastF32`) and `y.exact()` (`FastF32`
    → `F32`), the identity on the bits. Not defined on `FastF32` (each a compile error
    that says to convert with `.exact()` first): `toBits`, `toF64`, `trunc*`, `par reduce`
    over it. Math functions beyond `sqrt`/`fma`/`abs` do not exist for any float yet, so
    Metal's fast math functions have nothing to map to.
  - Rejected under `@consensus`/`--consensus` (it is a float); no `Eq`/`Ord` (by hand or
    derived); a `law` cannot take a `FastF32` parameter (no law about exact values).
  - Tests compare within a stated tolerance: an expected block whose first line is
    `~ulp N` (written by `tools/gen_case_expects.py` from its `ULP` table) matches when
    every float in it is within N ulps of the expected one (two NaNs match) and every
    other character is equal; `tools/difftest.py` (every target) and
    `tools/metal_test.py` (against the expectation and against the interpreter) apply it.
  - In Flow a `FastF32` is a `bv 32` and each of its operations the primitive
    `FloatPrim.fast p` (`p` the exact operation), which every CPU backend prints as `p`;
    the conversions are `FloatPrim.relabel`. No optimizer stage looks inside either.
  - **No `FastF64`**: the GPU, the only target where an approximate float is faster, has no
    `F64`; on the CPU targets it would be `F64` under another name. Revisit with a target
    whose fast `F64` differs (CUDA, §5.8).
- **Reference semantics, interp and Lean model** (as built): not Lean's `Float` (whose
  operations are opaque and run on the host FPU) but `Clever/Prim/SoftFloat.lean`, IEEE 754
  on bit patterns written in core Lean with no imports: each operation computes its exact
  result (an integer times a power of two; for `/` and `sqrt` a truncated quotient or root
  with a sticky bit) and rounds it once, to nearest even, subnormals kept, every NaN result
  the canonical quiet NaN. The interpreter evaluates the float primitives with it
  (`Clever/Prim/Float.lean`, `FloatPrim.eval`), and the Lean model prints the same file into
  every model that uses floats (`F32`/`F64` are structures over their `UInt32`/`UInt64`
  bits), so the interpreter, the model and constant folding run one definition and no
  hardware float is trusted on those targets. Float laws are therefore computable in the
  model, but no float law is proved yet; they are tested only.
- **Targets** (as built): C uses `float`/`double` with `#pragma STDC FP_CONTRACT OFF`, one
  operation per statement, `__builtin_sqrt[f]`, hardware `fma` where the target has one
  (`__aarch64__`, `__FMA__`) and otherwise an integer fused multiply-add (`clv_fma_bits`,
  128-bit products as pairs of `uint64_t`); wasm-c the same, always the integer `fma` (wasm
  has none); JS (`w32`) keeps each float primitive with its 64-bit operands and results as
  `(lo, hi)` limbs (Legalize `keepFloat`) and calls the runtime's helpers
  (`runtime/clever_rt.mjs`: binary64 operators, `Math.fround` for `F32` `+ - * / sqrt`, which
  is the correctly rounded result because binary64 has more than `2·24 + 2` significand
  bits; `fma` and 64-bit integer to `F32` rounded once in BigInt); the interpreter runs the
  limb form too (`clever run --target js`). The direct wasm emitter (frozen) skips programs
  with floats. In memory and in Flow a float is its bit pattern (`bv 32`/`bv 64`); every
  float operation is a primitive, so no optimizer stage looks inside one.
- **Surface** (as built): literals `1.5f32`, `2.5e-3f64`, `7f32`, and unsuffixed `1.5` /
  `1e9` typed by context (an `F64` in script mode, otherwise an error without context),
  rounded to nearest even at compile time; `-` on a literal sets the sign bit, so `-0.0` is
  negative zero. `+ - * /` and `+= -= *= /=` on two floats of the same type; `-x`;
  comparisons `== != < <= > >=` (IEEE: false with a NaN, except `!=`); `x.sqrt()`,
  `x.abs()`, `x.fma(y, z)` (`x * y + z` rounded once); `x.toF32()`/`x.toF64()` on floats
  and on integers of at most 64 bits (rounded to nearest even); `x.truncU8()` ..
  `x.truncI64()` (toward zero, trap `overflow` on NaN, ±∞ and out of range; `toU32()` on
  a float is an error naming `truncU32`); `x.toBits()` and `F32.fromBits(b)` /
  `F64.fromBits(b)`. Floats are scalars: parameters, results, tuple components, record
  fields, array, slice and `Buf` elements, and type arguments of generic code (which they
  cannot satisfy an `Eq` or `Ord` bound for). No `%`, bit operators or `+%` on floats; no
  implicit conversion between `F32` and `F64`. `clever run` reads a float argument as its
  bits (`f32:0x3fc00000`) or a decimal (`-2.5e3`), rounded to nearest even; the JS typed
  API passes JS numbers. `clever fmt` lexes float literals as literals (a `-` after one is
  binary).
- `@consensus` (a top-level declaration of the program, or of the root package's entry
  file) and `--consensus` (any command) are built: every float type, literal and
  conversion is a compile error naming its site.

### 5.8 Later targets (WGSL and CUDA)

**Status (2026-11-25).** This section is the plan of the v3 round; both targets have been
built since. `clever cuda` is §5.12. `clever wgsl` prints compute shaders for every
`par(gpu) for` and `kernel fun` (`Backend/WGSL.lean`, `tests/wgsl/run.sh`); it has no host
runtime, and the suite does not run the shaders on a device.

Shader entry points (`@compute`, `@vertex`, `@fragment`) take three further tools in 0.4:

- `@specialize(n) mask: U32` is a constant the host fixes when it builds the pipeline (Metal
  function constant `n`, SPIR-V `SpecId n`, WGSL `@id(n) override`). The driver then removes the code
  the value rules out. Unset, it reads as all ones, so a feature mask defaults to every feature.
- `atomicAdd(buffer[i], x): U32` adds to a `U32` element of a writable binding or `@shared` array and
  returns the old value (relaxed order). Metal and SPIR-V; `clever wgsl` rejects it.
- A shift amount is a constant below 32 or `n & c` with such a constant `c`.
- `rayQueryTraceAny(scene, origin, direction, tmin, tmax, mask)` stops at the first opaque hit, for
  visibility rays; which hit it reports is unspecified. Metal and SPIR-V.

Round v3: no wgpu, WGSL or CUDA code is written in this round. The WGSL stub on `main` stays
dormant: `clever wgsl` is changed (by `js` J1, with the target rename of §11.1) to fail
with `WGSL is not built in v3 (SPEC-v3 §5.8)`, and `Clever/Backend/WGSL.lean` is not
extended.

- **WGSL**: `Target.w32` (today's `Target.wgsl`, renamed in §11.1) legalizes to 32-bit limbs (`bv 32` and `bv 1` only); `U64`
  becomes a `vec2<u32>` pair through the same limb rewrites as the JS target (§11.1), so
  the proofs of §6.2 cover both; `U128` four limbs. A static **uniformity** analysis
  rejects barriers and workgroup-uniform builtins under non-uniform control flow (WGSL's
  rule). Readback is asynchronous in WebGPU: a `par(gpu)` in a WGSL build is a `suspend`
  point and needs `concurrency` (§10). Run through Dawn or a browser, never a fallback.
- **CUDA**: PTX through NVRTC or `nvcc`; `mulhi` as `__umul64hi`; the same profile,
  captures and reductions (`atomicAdd` only for the recognised monoids).
- Both reuse §5.2–§5.4 unchanged; only the printer, the legalization and the runtime are
  new.

### 5.9 Required tests

On the host, through `tests/metal/run.sh` (skips without a device): `gpu_*` cases for
`elements()`, slice/array/record captures, constant tables, chunk sizes 1..64, counts that
are not multiples of the threadgroup width, traps in one thread; `reduce` with `+%`, `min`,
`max`, `^` on `U32` (atomic path) and `U64` (tree path), a user monoid on records, a
**non-associative** `combine` without laws (its result must equal a Python model of the
fixed tree of §5.4, not the sequential fold), grain sizes 1, 2, 1024, counts that are not
multiples of the grain or of the threadgroup, empty ranges (result `empty()`), 1 and 2^24
elements, on interp, C, wasm-c (in `tests/run.sh`) and Metal; the expected values of every
user-monoid case come from a Python fold model in `tests/models/expects/gpu.py`; AOT and
`--msl-source` builds identical; `kernel fun` called from CPU code. `err_gpu_*`: profile
violations at the declaration, `&mut` capture from outside, a trapping `combine`,
allocation in a kernel, `F64` in a kernel. Floats: `flt_*` cases against Python
`struct`/`math` models (edge values, NaN canonicalisation, signed zeros, subnormals,
overflow to infinity, `truncU32` traps), deterministic Metal kernels bit-identical to C
including the subnormal cases run on the device (the exact routines of §5.7 on this host),
AOT and `--msl-source` float kernels bit-identical (fast math really off); `err_flt_*`:
floats in a `@consensus` module, `F64` in a kernel, a float `Map` key, derive
`Eq` on a record with a float field.

### 5.10 Files and stages

Files (planned; `Clever/Flow/Reduce.lean` and `Clever/Core/Elab/Float.lean` were never created,
§5.4 note, §0.9): `Clever/Core/Kernel.lean` (profile at declarations; not to be confused with §9's
`Clever/Kernel/`), `Clever/Flow/Reduce.lean`, additions to `Clever/Backend/Metal.lean`
and `runtime/clever_metal.m` (owned by `gpu` once `metal` has landed), `lib/std/src/algebra.clvr`,
`Clever/Core/Elab/Float.lean`, `tests/cases/{gpu,err_gpu,flt,err_flt}_*`,
`tests/models/expects/gpu.py`.

| Stage | Content |
|---|---|
| G1 | `kernel fun`, `elements()`, read-only captures |
| G2 | AOT metallib |
| G3 | reductions as the fixed tree, the proven-law licence (after poly P3), CPU `par reduce` |
| G4 | floats, `@consensus`, `FastF32`, the Metal math flags and the subnormal measurement (§5.7) |

### 5.11 Status (stream `gpu`)

**G1 is built** on interp, C, wasm-c and the Lean model (wasm-direct runs what it already
compiled; `kernel fun` adds nothing it has to support), and on Metal on the host:

- `kernel fun f(..)` (also contextual: `kernel` is an identifier elsewhere). The profile is
  checked at the declaration in two halves: `Core/Kernel.lean` on elaborated Core before
  `Caps.run` (through every reachable call: no `extern`, no `partial fun`, no recursive
  group, no heap value or capability in any signature) and
  `Backend/Metal.checkKernelFun` on the program's unoptimized lowering (the §10.5 Flow
  profile: no `par for`, `Vec`, hardware intrinsic, pointer in memory, pointer chosen at
  run time between two arrays, plus no `halloc`/`hfree`). Errors read
  `line:col: kernel fun f: <rule>` at the declaration of `f`; the offending callee is
  named in the rule.
- `X.elements()` is a source of `par for` and `par(gpu) for` only (a sequential loop is
  an error: it can `break`, which would skip the copy back). It elaborates to
  `c$e in X.chunksExact(1)` with `var c = c$e[0]` (`val` for a read-only source) before
  the body and `c$e[0] = c` after it; a parallel body has no `break` or `return`, so the
  element behaves as a `&mut T` / `&T` borrow of `X[i]` and every backend is unchanged.
- Read-only captures: a `par(gpu)` body may read slice, `&Array`, `&` record and
  aggregate parameters of the enclosing function and its local arrays and records. Lower
  records each pointer parameter's extent (`GpuLoop.extents`: a slice's length local times
  its element size, an aggregate's size); a local array or record is copied with its
  `alloca` size. Anything else from outside (a pointer derived before the loop) is an
  error asking for a parameter or a chunk source. The kernel takes each capture as a
  `device` buffer after the chunk buffers; the launch stub passes it with its byte length
  (`clv_metal_buf.bytes`, `stride = 0`) and never copies it back.
- Writes: `ParOutline` rejects, in a `par(gpu)` body, any write to, `&mut` borrow of or
  write through memory from outside (`par(gpu): the body writes x, which is declared
  outside the loop; memory from outside is read-only in a kernel`) and naming a source's
  root in the body; `GpuKernel` repeats the check on the Flow (no store, copy, fill or
  `&mut` argument through a captured pointer or one derived from it). Assignments to
  outside scalars keep the §10.5 Flow error.
- Tests: `gpu_elements` (elements of written and read-only sources, slice, array-parameter,
  record and local-array captures, a constant table, chunk sizes 1, 3, 64, counts 33, 100
  and 1,000, one trapping thread by an index and by an overflow, a `kernel fun` called from
  CPU code, `I64` elements, `elements()` in a CPU `par for`), `gpu_poseidon2` (the
  Poseidon2 permutations of `examples/poseidon2.clvr`, now `kernel fun`s, batched one state
  per thread) and `gpu_msm` (Pasta Fq Montgomery products and Vesta MSM bucket sums, one
  bucket per thread, over captured point tables and bucket lists; the Python model's
  Jacobian sums are checked against textbook affine addition); `err_gpu_kernel_{extern,rec,heap,alloc,partial}`,
  `err_gpu_capture_{array,slice,borrow}` (the first two replace the v1 tests that capture
  was refused: capture is allowed, writing is not), `err_gpu_source_named`,
  `err_gpu_elements_seq`. Expected values: `tests/models/expects/gpu.py`.

**Measured** (host, Apple M5 Max, `bench/gpu/kernels/run.sh` and `run_msm.sh`; C and MSL
generated in the VM; GPU and CPU variants alternate in one process and must agree; the
CPU side is the same Clever source as a `par for`, `clang -O3 -mcpu=native`, on
`CLEVER_THREADS` threads; 2026-11-11, load average 4-7):

| Workload | GPU | CPU, 18 threads | CPU, 1 thread | GPU vs 18 threads |
|---|---:|---:|---:|---:|
| Poseidon2, 262,144 states x 4 chained perms, lazy kernel | 9.6 ns/perm | 51.1 ns/perm | 596 ns/perm | 5.3x faster |
| the same, canonical kernel | 12.7 ns/perm | 64.0 ns/perm | 748 ns/perm | 5.0x faster |
| Fq Montgomery product, 262,144 elements x 64 chained | 0.18 ns/mul | 0.75 ns/mul | 10.1 ns/mul | 4.1x faster |
| Vesta bucket sums, 65,536 points x 32 windows x 256 buckets | 15.1 ms | 16.8 ms | 207 ms | 1.11x faster |

Medians; the GPU time includes wrapping the shared buffers, the launch and the wait (the
kernel is compiled in a warm-up call). The bucket kernel has only 8,192 threads (one per
bucket) of unequal length, so the GPU is underoccupied: splitting buckets is future work.

**G2 is built**: `clever metal` compiles every kernel ahead of time with
`xcrun -sdk macosx metal -fno-fast-math -fmetal-math-mode=safe -ffp-contract=off` and
`xcrun -sdk macosx metallib` and embeds the `.metallib` bytes next to the MSL source in the
launch stub (`clv_metal_kernel.lib`, `lib_len`); the runtime loads them with
`newLibraryWithData`. Without the toolchain `clever metal` fails and names
`--msl-source`, which embeds the source only; the runtime then compiles it with
`mathMode = MTLMathModeSafe` (`fastMathEnabled = NO` before macOS 15).
`tests/metal/run.sh` builds every program three ways (AOT, `--msl-source`, `--no-opt`),
checks that the AOT build embeds a metallib and the source build does not, and requires
every call of each to equal the expected output and the interpreter. The trust-report line
`runtime MSL compilation` is not written yet (no build-mode field in `clever trust`).

**G3 is partly built** (the fixed-tree meaning, CPU `par reduce`, `par(gpu) reduce` on
Metal; no law licence):

- `par reduce [(grain = G)] for (i, x in X.elements()) { body }` and the `par(gpu)` form
  are expressions; `trait Monoid { fun empty(): This; fun combine(a: This, b: This): This }`
  is in `lib/std/src/algebra.clvr` (a textual import until packages). `G` is a compile-time
  power of two from 1 to 2^20, default 1024. One `elements()` source; the body's type `M`
  must have an `impl Monoid` and be an unsigned integer below `U128`, `Bool`, or a record
  of those (anything else is `not implemented yet`). `combine` must have no trap site
  (its inferred effects lack `abort`; checked after effect inference).
- **As built, there is no Core node**: Elab (`elabParReduce`) finds `M` by elaborating the
  body once in a discarded state and emits ordinary Core: grains are computed in batches
  of 1,024 by a `par for` (CPU) or `par(gpu) for` (GPU) whose index folds one grain in
  index order and stores the value as `U64` words in a local `Array<U64, 1024 k>`; the
  caller pushes each grain value on a 65-entry stack of subtrees, merges the top two while
  their sizes are equal, and finally folds the stack from the top. This is the tree of
  §5.4: both build complete trees over the aligned power-of-two blocks of grains, and the
  level-by-level odd carry combines the leftover blocks right to left, as the final fold
  does. Every target therefore runs the tree (interp, C, wasm-c, wasm-direct and the Lean
  model run the desugared loops; there is no `Clever.treeFold`, `Flow/Reduce.lean` or
  `clv_par_reduce`), and the CPU form runs its grains on the thread pool. **The `par(gpu)`
  form** (built in G4's round) runs every grain in one launch: the block values go to a
  heap `Buf<U64>` of `⌈g / T⌉ · k` words, and thread `j` computes the subtree of the
  aligned block of `T = max(1, 1024 / G)` grains `[jT, jT + T)` (about 1,024 indices per
  thread): each grain folded in index order and pushed on a local stack of `log2 T + 2`
  subtrees that merges equal sizes, then folded from the top. Because blocks are aligned
  and `T` is a power of two, a block's value is the node of the global tree above it
  (the last, partial block included: its odd carries are the global ones), and the host
  continues the same stack over the block values. The runtime maps memory from
  `clv_metal_alloc` for the GPU once, at allocation, and binds that mapping (at an offset)
  to every launch on memory inside it; wrapping 128 MiB afresh cost about 1 ms per launch.
  Threadgroup-memory and SIMD-group levels were prototyped and not needed: with every
  grain in one launch the leaf folds dominate (a hand-written kernel that stages the
  grains through threadgroup memory ran about as fast as one thread per block), and the
  host levels over `n / 1024` values take microseconds. Threadgroups stay one SIMD group
  (`CLEVER_METAL_TPG=N` overrides): 256 threads made no difference to reductions and cost
  Poseidon2 about 15%. Only the GPU form allocates, so a function with a `par(gpu)
  reduce` is a heap function.
- Tests: `gpu_reduce` (max, min with grain 1, xor with grain 2, wrapping sums on a scalar
  monoid with grains 4 and 1024, a non-associative `3a + b` with grains 1, 2 and 1024 on
  CPU and GPU, a record monoid with `U64`, `U32` and `Bool` fields, a trapping body;
  empty ranges, 1 element and counts around the grain and the batch), expected values from
  a Python model of the tree exactly as §5.4 words it (level by level, not a stack), and
  `err_gpu_reduce_{trap,monoid,grain}`. `bench/gpu/kernels/run_reduce.sh` checks 2^24
  elements on the host against C models (max, sums, and the non-associative tree).
- Measured before G4's round (host, load 8-9): max of 2^24 `U64` took 33 ms on the GPU
  against 1.9 ms for the CPU `par reduce` (18 threads), **a loss of about 16x**: one thread
  per grain in launches of 1,024 grains, and the 128 MiB input mapped afresh at each of
  the 16 launches.
- Measured after it (2026-11-12, Apple M5 Max, bench lock, `bench/gpu/kernels`, the old
  build (main at e78840f, compiler and runtime) and the new one alternating in the same
  session, 18 CPU threads, medians of 9): max of 2^24 `U64`, old GPU 26.8 and 28.4 ms
  (load 4.8), new GPU 3.8 and 2.0 ms before the mapping registry, then with it 1.26 and
  1.99 ms against 2.28 and 2.14 ms for the CPU `par reduce` in the same processes (load
  6.7 rising to 16; old GPU 42.9 and 48.2 ms there). **The GPU reduction now beats the
  18-thread CPU (1.1-1.8x) instead of losing 16x**; on one CPU thread it is 2.21 ms
  against 3.46 ms. The 2^24-element checks (max, wrapping sum, `3a + b` with grains 1,024
  and 1) equal the C models. Poseidon2 (65,536 states, 4 rounds) and the MSM bucket sums
  and Fq products are unchanged within the noise (GPU Poseidon2 16-23 ns/perm against
  47-57 on 18 CPU threads at load 5; bucket sums 15.3-15.9 ms on the GPU against 15.4 on
  the CPU, a tie); threadgroups of 256 threads made Poseidon2 slower (canon 18.3 against
  16.1 ns/perm, lazy 16.7-18.5 against 14.1), so they stay one SIMD group.
- Quiet re-run (2026-11-13, main at 46b599a, every agent stream paused, load 3.8-5.5, two
  runs, docs/perf/SCOREBOARD.md "Quiet run"): max of 2^24 `U64`, GPU medians 1.13-2.38 ms
  over the four processes (best 0.96-0.98 ms in three, 2.28 in one) against 0.82-0.83 ms
  (best 0.69-0.71) for the 18-thread CPU `par reduce`, and 1.86-2.11 ms on one CPU thread.
  **On a quiet host the 18-thread CPU wins (1.4-2.3x on medians)**: the 1.1-1.8x GPU win
  above was measured while the CPU threads were contended. The GPU beats one CPU thread in
  run 1 (1.13 against 2.11 ms) but not in run 2 (2.38 against 1.86 ms): its time varies
  between processes.
- Not built: `CommMonoid`, laws in traits (poly), the licence (other bracketings,
  atomics), the trust-report line for reductions, several sources, `chunksExact` sources.

**G4, floats on the CPU targets, is built** (§5.7 as built): `F32`/`F64` on interp, C,
wasm-c, JS and the Lean model, `@consensus` and `--consensus`, no `Eq`/`Ord` for floats
(derive rejects float fields for `Eq`, `Ord` and `Codec`; a float fails `T: Eq`/`T: Ord`
bounds). Tests: `flt_arith_32`, `flt_arith_64` (every operator on an edge grid: signed
zeros, ±1, 0.1, ±∞, quiet, signalling and negative NaNs, the largest finite, the smallest
normal, the largest and smallest subnormals, one ulp above 2^24/2^53, squared, plus seeded
values of moderate exponent so sums cancel and products round, `fma` against the unfused
pair on cancelling products), `flt_conv` (both float conversions with the halfway and
overflow cases of narrowing, every integer type of at most 64 bits in both directions,
truncation around each range bound and its traps), `flt_misc` (literals, including
halfway, subnormal and overflowing ones; float slices and arrays; loop state; `fma`
chains; comparisons as conditions), expected values from `tests/models/floatmodel.py` (exact
rationals) through `tests/models/expects/floats.py`; `err_flt_{consensus,consensus_lit,
derive_eq,derive_ord,key,rem,mixed,literal,toint,int_literal}`; the `interp-w32` run of
`tests/js/run.sh` on `flt_*`; the JS typed API (`tests/js/api.clvr`); `--consensus` in
`tests/effects/check.sh`; `err_flt_impl_eq` (no hand-written `impl Eq`/`Ord` for a float;
other traits, such as `Monoid`, may be implemented for `F32`/`F64`).

**G4 on Metal is built** (§5.7, the measurement): `F32` in kernels, exact and
bit-identical to C, subnormals included: `+ - * fma / sqrt` as the hardware operation plus
an integer test, else an exact integer routine; comparisons on the bits, `-x`, `abs`,
`toBits`/`fromBits` and integer conversions. Every `F64` operation is a compile error at
the declaration or launch (`err_gpu_f64`). `par reduce` takes `F32`/`F64` and records with
float fields (their words are the canonical bits). `gpu_flt` runs the comparison,
sign and conversion kernels elementwise over the edge grid (subnormals included), an F32
max reduction with grains 1 and 1,024 on the GPU and F32 sums on the CPU; `gpu_flt_arith`
runs `+ - * / sqrt fma` and an unfused `a * x + o` elementwise over the edge grid, seeded
values, sums and products among the subnormals and at the smallest normals, quotients
that need every bit and cancelling fused products; both on every target and on the device
with AOT, `--msl-source` and `--no-opt` builds. bench/gpu/run.sh times all-pairs n-body
accelerations (16,384 bodies, 20 F32 operations per pair with a `/` and a `sqrt`) on the
GPU and checks the checksum against `clever c` on the CPU (equal: exact).

**`FastF32` is built** (§5.7) on interp, C, wasm-c, JS, the Lean model and Metal, with
`~ulp N` expectations in `tools/difftest.py` and `tools/metal_test.py`. Tests: `flt_fast`
(every operator, comparisons, literals from context, compound assignment, a slice loop, on
the edge grid and seeded values, `~ulp 4`..`~ulp 16`), `gpu_fast` (`+ - * / sqrt fma <` in
kernels on moderate normal values, `~ulp 3`: measured on the device, `/` and `sqrt` were
within 1 ulp and the rest exact), `err_fast_{consensus,mixed,eq,tobits,law,f64,literal}`.
Measured (bench/gpu/run.sh, 2026-11-12, host lock, load 7.4-7.6, all-pairs n-body
accelerations of 16,384 bodies, 20 F32 operations per pair with a `/` and a `sqrt`, best of
7, three runs): exact `F32` 10.50-10.53 ms (25.5 pairs/ns), checksum equal to `clever c`'s;
`FastF32` 2.29-2.33 ms (115-117 pairs/ns), 4.5x faster, its accelerations up to 20,224 ulps
from the exact ones (sums of 16,384 terms that nearly cancel); one CPU core (`clever c`,
-O3) 231-240 ms. Before landing, a hand-edited kernel with the hardware `precise::divide`/
`precise::sqrt` and no tests ran in 3.0 ms, so the per-operation tests of exact `F32`, not
the software routines, cost most of the 4.5x; inlined routines made it 14 ms, and before
the result-only tests of `+` and `*` it was 56 ms.

Not built: contraction for `FastF32` on any target; replaying a
whole thread in the exact routines when any of its operations fails the test (the
per-operation tests cost most of the slowdown above); a trust-report line listing the float
functions, `Show` and `Codec` for floats, math functions beyond `sqrt`/`fma`/`abs` (§5.7
lists none), and wasm-direct (frozen). `kernel fun` inside generic code is checked per
instance only.

### 5.12 CUDA: device buffers, queued launches, warp reductions, GPU intrinsics (stream `qwen-cuda`, 2026-11-22)

Built on the CUDA backend (`clever cuda`, `Clever/Backend/Cuda.lean`, `runtime/clever_cuda.c`).
Nothing here changes the meaning of a program: every target computes the reference
semantics, and CUDA computes it faster.

- **Device buffers.** `clv_cuda_device_alloc(bytes)` (runtime C API) returns zeroed CUDA
  managed memory that prefers the device; host C fills it through the pointer,
  `clv_cuda_device_prefetch` moves it to the device, `clv_cuda_device_free` releases it. A
  launch uses a chunk source or captured buffer that lies inside a device buffer in place
  (no copy either way). A launch whose buffers are all device buffers is **queued** on the
  runtime's stream; any other launch copies, waits for itself and everything queued, and
  traps if any of them trapped, as before. Captured scalars are kernel parameters (by value),
  so queued launches never share a capture buffer. A launch too small to give every SM a
  block of `CLEVER_CUDA_TPB` threads (default 256) gets smaller blocks of whole warps, so it
  spreads over more SMs. `clv_cuda_device_write(dst, src, bytes)` copies host bytes into a
  device buffer, queued like a launch (the host never touches the buffer's pages).
- **Launch graphs** (runtime C API, `clv_cuda_graph_*`). Between `clv_cuda_graph_begin` and
  `clv_cuda_graph_end` the runtime records every launch while running it as usual (fences
  included); `clv_cuda_graph_end` captures the recorded launches into a CUDA graph
  (`cuStreamBeginCapture` on a private stream, then `cuGraphInstantiate`), and
  `clv_cuda_graph_launch` replays them with their recorded arguments, queued like one launch.
  A replay equals running the recorded calls again when they would launch the same kernels
  with the same pointers and scalars; buffer contents may differ. `clv_cuda_graph_same` tells
  whether two recordings launched exactly that, e.g. two calls whose inputs differ only in
  device memory written with `clv_cuda_device_write`. Recording a launch that copies host
  buffers aborts. (Recording while running, not stream capture alone: the fences of a
  recorded call wait, which a capturing stream may not.)
- **Programmatic dependent launch** (sm_90 and later; `CLEVER_CUDA_PDL=0` turns it off). The
  runtime compiles kernels with `CLV_PDL` and launches them with the programmatic stream
  serialization attribute, so a launch may begin while the kernel before it finishes; in a
  graph the dependency is a programmatic edge. Every kernel then starts with
  `griddepcontrol.launch_dependents` (the next launch may begin once all of this one's blocks
  have started) and `griddepcontrol.wait` (no memory access before the kernels ahead of it
  have finished and their writes are visible), and its pointers are not `__restrict__`: a
  non-coherent load (`ld.global.nc`) is outside the PTX memory model and could be moved above
  the wait. So the memory effects of a stream of launches are those of plain stream order; only
  a launch's start overlaps the tail of the one before.
- **Fences** (`Clever/Flow/GpuFence.lean`). `clever cuda` inserts a call of `clv_cuda_sync`
  (wait for every queued launch; trap if one trapped) into host code wherever a launch may
  be queued and the next instruction could observe it: a memory access, a call of a function
  that touches memory (calls of memory-free functions, transitively, do not wait), a `par`
  region, a trap or the function's end. Scalar code and control flow between launches wait
  for nothing, so a loop of launches over device buffers is one queue and the host waits
  once (tests: `Clever/Tests/GpuFence.lean`). `CLEVER_CUDA_PROFILE=1` waits for every
  launch instead and prints each kernel's launches and GPU time (CUDA events around the
  launch) at exit. No function returns with a launch queued. The analysis follows the
  structured control flow (a block's end joins its branches; a loop head assumes a queued
  launch when its body launches).
- **Warp reductions** (`Clever/Prelude/gpu.clvr`). `warpSumF32 { l -> e }`, `warpMaxF32` and
  `warpMaxU64` mean `e(0) .. e(31)` combined by the fixed tree of §5.4 with grain 1 (`+` on
  `F32`; for the maxima, the right operand when the left is smaller, else the left). They are
  `@hw` templates: each call's copy is an intrinsic whose body is that loop and tree, which
  every target but CUDA runs. Rules, checked on every target (`Flow.GpuWarp.check`): the
  lane function may not assign a variable or memory from outside it, and may not run a warp
  reduction. On CUDA (`Flow.GpuWarp.rewrite`, before `Optimize`), a kernel with a warp
  reduction runs one warp per iteration: lane `l` evaluates the lane function at `l`,
  `__shfl_down_sync` at offsets 1, 2, 4, 8, 16 combines exactly the tree's pairs in lane 0,
  and `__shfl_sync` gives every lane lane 0's value; a trap in any lane is every lane's before
  the shuffles. Outside the lane functions all 32 lanes compute the same values, so lane 0
  alone writes the iteration's chunks, between `__syncwarp()`s that order the write after
  every lane's earlier reads and before their later ones.
- **Warp updates** (`Clever/Prelude/gpu.clvr`). `warpUpdateF32(c) { i, v -> e }` and
  `warpUpdateU32` set `c[i] = e(i, c[i])` for every `i < c.len`. The reference body runs, for
  each lane `l`, the worker that updates `c[l]`, `c[l + 32]`, ...; the function may assign
  nothing from outside it, and cannot see `c`'s memory (`c` is passed `&mut`, so §2.3 forbids
  another borrow of it in the call), so the elements are independent and every order gives
  the same `c`. On CUDA the kernel runs a warp per iteration and each lane runs its own
  worker, then a `__syncwarp()`; the worker writes the chunk itself (`Kernel.laneWriters`),
  not lane 0.
- **GPU intrinsics** (`Clever/Prelude/gpu.clvr`, `Clever/Prim/GpuHw.lean`): `f16ToF32` and
  `f32ToF16` (IEEE binary16, rounded to nearest even, NaN to `0x7e00`; CUDA: one `cvt`),
  `bf16ToF32` and `f32ToBF16` (integer code everywhere), `dp4a(a, b, c)` (`c` plus the dot
  product of the four signed bytes of `a` and `b`, wrapping; CUDA: `__dp4a`). Like §8's
  intrinsics, "the instruction computes the body" is tested (`gpu_half`, `gpu_dp4a` on the
  device), not proven. `GpuKernel.checkProfile` accepts them; CPU intrinsics stay rejected.
- **Math in kernels**: `F32.exp`, `F32.ln` and the new `F32.tanh` of `lib/std/src/math/math.clvr`
  compute in `F32` arithmetic only (§17.3), so kernels can call them and compute the CPU's
  bits on every GPU.
- **`clever runtime DIR`** writes the C runtime embedded in the compiler (`clever_cuda.c`,
  `clever_rt.c`, ...) and package `std` (`DIR/std`) into `DIR` and prints `DIR`, so a project
  outside this repository builds against exactly its compiler's runtime and library.

Tests: `gpu_warp` (GEMV, two reductions and stores per iteration, argmax on packed keys,
reductions in a loop of the body, lane traps, row counts that leave partial blocks, warp
updates of rows of 40 and of 3 `F32` and of 8 `U32`, read back across lanes),
`tests/cuda/graph` (a step recorded while running, replayed after device writes, compared
with the host),
`gpu_half`, `gpu_dp4a`, `gpu_math`, `err_gpu_warp_{assign,nested}`; `tools/cuda_test.py`
runs every `gpu_*` case a second time with its arguments in device buffers (queued launches,
fences), on interp, C, wasm, JS, Metal and CUDA. Measured on an RTX PRO 6000 Blackwell
(sm_120, 2026-11-22): managed device buffers read at the same bandwidth as `cuMemAlloc`
memory (1536 GB/s); an F32 GEMV over an 8192x8192 matrix with `warpSumF32` runs at 1355
GB/s (30 registers, no spills). Not built: warp updates of other types or with a second
input (the function's other inputs are indexed, with their checks), warp reductions over
other types or widths, graphs over launches that copy host memory.

---

## 6. trust: reports, proven passes, identity, builds

Owner: `trust`.

### 6.1 Per-build trust report

`clever trust F.clvr [--target c|wasm] [--use-proofs M] [--json]` keeps SPEC-v1 §12
and adds, per build. (The design also named `metal` and `js` targets; as built, `--target`
takes only `c` and `wasm`, the latter the wasm-c route, §6.10.)

```
build    sha256:4c1e…  (Core hash of the program, §6.4)   compiler sha256:91aa…
target   wasm-c (consensus route, §0.4)   limits heap 64 MiB, stack 1 MiB
proven     laws 41 (of which 2 assuming extern.f.ensures_1), removed checks 212,
           noabort 3 (excluding resource, boundary and host traps; strict 1),
           mono instances 17, derived laws 12
           (all about the model: no resource traps, program fragment opaque, §2.5, §4.2)
checked    trap sites 88 (overflow 40, bounds 31, unwrap 0, out of memory 9, stack 1,
           boundary 3, ...); optimizer 53 of 53 functions refine their input (§6.12)
tested     laws 6 (clever test); passes: Elab, Ownership, Drops, Mono, Lower, Optimize, ...;
           LeanModel printer (links "proven about the model" to the code);
           heap runtime refines model; Substrate adapter; reductions as fixed tree 1
assumed    extern contracts 4 (blake2b256 models Blake2b.hash256, ...)
           capability refinements 2 (HostStorage ⊑ MapStorage: get, set)
           host obligations per export 5 (incl. clv_reset after a trap), axioms extern.* 1
trusted    Lean kernel; Lean compiler (bv_decide native: 3 laws);
           clang 21.0.0 sha256:… (VM) / Apple clang … sha256:… (host), each where used;
           wasm-ld; the runtimes clever_rt.c, clever_heap.c, clever_io.c, clever_sched.c,
           clever_metal.m (incl. the host levels of GPU reductions); libc malloc and
           thread stacks; Metal compiler 27.1 (AOT) and xcrun metallib; Metal driver and
           GPU; host wasm engine / Substrate executor and its allocator imports
           (consensus builds); raw host imports 6; legalization rewrites without lemma: 2
size       code 118,402 B (budget 200 KiB), per function in --json
```

Rows appear only when the build uses the component (no Metal rows for a wasm-c build).
An optimized C build that calls a native alternative (`@native`, SPEC-v1 §8.5: today the
vector UTF-8 validator, in every program that checks UTF-8) has the row `assumed  native
alternatives N: … strIsUtf8 = strIsUtf8Vec`, next to `intrinsics`; `--json` gives each
pair's reference, alternative and the laws of the program that run both bodies. The row is
absent for wasm-c, JS and `--no-opt`, which run the reference.
Each proven law's row in `--json` names the `extern.*` axioms it depends on (from
`tools/proof_audit.lean`) and states that it is a statement about the model.

Every row links to items (`--json`). The three DESIGN §13 headings map to the vocabulary:
*Proven* = proven; *Assumed* = assumed (incl. unproven laws, which are `tested` or
`assumed`); *Trusted* = the trusted base, now itemised with tool identities. The report is
deterministic (sorted, no timestamps), so `diff` between builds is meaningful, and
`clever trust --surface` prints the subset the lockfile pins (§8.4).

### 6.2 Proven legalization

Every rewrite in `Clever/Flow/Legalize.lean` gets a lemma in `Clever/Flow/LegalizeProofs.lean`
(the U128-pair rewrites are proven today). Remaining, in order: the "not proved here" gap of
that file (the emitted instruction sequence evaluates in `Interp` to the `bvOps`
computation: a symbolic-execution lemma for straight-line Flow over single-assignment
temps); narrow widths (masking of `bv 8/16` in `bv 32`); the 4-limb high product; rotates;
division; loads and stores of narrow widths; the **32-bit-limb** legalization shared by JS
and WGSL (§11.1; the pair algorithms are generalised to an arbitrary limb width `k` and
proven once). Each rewrite carries the name of its lemma; the trust report lists the
lemmas a build used and every rewrite that has none as `trusted (no lemma)`. Proofs use
`omega`/`grind`/bit extensionality where possible; a `bv_decide` proof is listed as
`proven-native`.

### 6.3 Mono validation and erasure

- **Mono**: for every instance the program uses, the Lean model emits the instance's own
  definition, **printed from Mono's output Core** (not an abbreviation of the generic, which
  would make the theorem vacuous), and `theorem <inst>.mono : <inst> = @<generic> <args> _`
  (§3.8), proven by `rfl` for non-recursive definitions and by `funext` plus the equation
  lemmas or functional induction for structural and well-founded (`decreases`) recursion,
  where `rfl` fails because Lean makes those definitions irreducible. The build fails if
  one does not check. Monomorphisation is then **proven per build** for the logic
  fragment.
- **Erasure**: types, laws, contracts' ghost parts, `Secret` labels and permission tokens
  (§11.4) have no Flow representation by construction (Lower has no case for them; a Core
  node of ghost type reaching Lower is an internal error). Tested.
- Neither makes Lower or the backends proven: they remain tested.

### 6.4 Content-hash identity

- The identity of a definition is `sha256` of a canonical serialization of its
  **elaborated Core** (after Elab, before Mono): constructors tagged, integers in LEB128,
  local variables as de Bruijn indices (names do not matter), source positions, comments
  and formatting excluded, references to other definitions replaced by **their** hashes
  (a Merkle DAG; a recursive SCC is hashed as one unit, members by index). The **code
  hash covers everything that affects run-time behaviour**, including `requires` (it
  compiles to a run-time check) and value-class invariants. Laws, `ensures` and proofs
  are in a separate *spec hash*, so editing a proof or a law does not change the code's
  identity. That is not enough for caching, because proofs decide which checks are
  dropped; §6.5 adds them to the cache key.
- `clever hash F.clvr` prints `name sha256:… spec sha256:…` per definition. SHA-256 is the
  existing, tested `Clever/Proof/Sha256.lean` (moved, not rewritten, if a shared location
  is wanted).
- Invariance tests: reformatting (`clever fmt`), renaming locals, reordering declarations
  and adding comments do not change any hash; changing one literal changes exactly the
  hashes of that definition and its dependents.

### 6.5 Separate compilation

- The compilation unit is a definition hash. A cache (`$CLEVER_CACHE`, default
  `~/.cache/clever`) stores, per key, its Mono instances, Flow and generated C. The key is
  (definition code hash, compiler hash, target, options) **plus everything the output
  depends on that the code hash does not cover**: the code hashes of the callees the
  optimizer inlined; the code hashes of the impls Mono resolved for that instance (an
  impl is found by table lookup, not referenced by hash); the spec hash and proof status
  of every callee whose `ensures` facts were used to drop a check; and the hash of the
  `--use-proofs` manifest entries consulted. Each unit records this dependency list.
- A build is the link of cached units plus the units it has to build; the C backend emits
  one translation unit per SCC under `--split`, so clang work is also incremental.
- Required: a cached build is **byte-identical** to a clean build (test on every example
  and `lib/`); editing one function rebuilds only it and its dependents (test counts units).
- **Status (2026-12-10).** Two caches exist. `clever build` and `clever c --exe
  --split-units|--cache` (`Pkg/Build.lean`, `$CLEVER_CACHE/build`): the whole build by
  source, the optimizer per function (`Flow/Cache.lean`, keyed by the function's Flow and
  its callees') and one object per C unit; `tests/buildsys` counts units. `clever c` and
  `clever check` (`Build/Cache.lean`, `$CLEVER_CACHE/units`, opt-in: `$CLEVER_CACHE` set, or
  `--cache` for `~/.cache/clever`; `--no-cache` and `-g` bypass it): per program, at two
  levels: the exact combined source (a hit skips the front end and replays the stored
  output and warnings), then the checked program by its named canonical form
  (`Proof.DepKey.defForm` of every declaration in order, the program's tables, the
  compiler's hash, every output option and the `--use-proofs` manifest), which a
  reformatted or re-commented program hits after the front end. Names stay in the key
  because the C prints them (locals, lambdas named by line). Errors and builds with
  warnings of their own are not stored. `tests/buildcache` checks hits, misses on 9 kinds of
  edit, 5 options and an edit of std, and byte-identical output against uncached builds.
  Not done: units smaller than a program with the dependency lists above, and their link.

### 6.6 Debug information and profiler attribution

- `clever c -g` / `clever wasm -g` emit `#line N "file.clvr"` before every statement's C,
  so clang's DWARF maps machine code to Clever lines; wasm keeps a name section and DWARF.
- `clever profile` (SPEC-v2 §7.1) attributes samples through DWARF lines to Clever
  functions and lines (`--by line`), including inlined code (`inlinedAt` chains of trap
  sites, SPEC-v2 §8 F1).
- `clever c --check-stack` (§2.5): compiles with `-fstack-usage`, reads the `.su` files and
  checks every abstract stack chain against the real stack size; fails with the chain.

As built (stream `diagnostics`, 2026-11-13; how to use it: `docs/guides/DEBUGGING.md`). `clever c
-g`, `clever wasm -g` (the C route) and `clever js -g`: `Lower` (`Ctx.debugLines`, carried
in `Optimize.Options.debugLines`) wraps each statement's code in a Flow block labelled
`line$N$k`, and the Flow optimizer is off, so every statement keeps its own code. The C
printer puts `#line N "F.clvr"` (the absolute path) before **every** C line of such a block
(`Backend.C.spreadLines`: a single `#line` would number the statement's later C lines
`N+1, N+2, ..`), maps a function's declarations to its first statement (where a breakpoint on
the function stops) and the code of no statement back to the C file. `--exe` compiles with
`-g -O0`; wasm with `-g -O1` (at `-O0` deep recursion overflowed the wasm32 shadow stack in
four cases of the suite), which keeps DWARF and a `name` section. The JS printer marks each
statement block (`// clv:line N`) and `Driver.withSourceMap` appends an inline source map
(v3) mapping each line of a statement's JS to its `.clvr` line, and every other line to
nothing. Locals are the C names `v<N>_<name>`; functions `clv_f<k>_<name>` (exports keep
theirs). Tests (`tests/debug/run.sh`, a `tests/run.sh` section): `#line` present; the `-g`
executable prints what `clever run` prints; under lldb a line breakpoint, `next` through a
loop (6 → 5 → 6), the locals before and after an iteration, the backtrace, a breakpoint on
the function, and a trap's line; the JS trap's stack under `node --enable-source-maps`; the
wasm DWARF and names; the whole differential run with `-g` (`tools/difftest.py
--debug-info`, C, wasm, wasm-direct unoptimized, JS: 702/702 programs). Not built: Clever
names in the debug information, columns, `-g` with the optimizer, `clever profile` by line.

### 6.7 Code size

`@budget(code = 200 KiB)` on the program (or `[budget] code` in the manifest): after
linking, the build reports code size per function and in total and fails when the total
exceeds the budget. Measured for C objects (`size`) and wasm (code section bytes).

### 6.8 Translation validation of wasm-c (feasibility, §0.4)

Stage T6. A Lean semantics of the wasm subset clang emits for Clever code (integer ops,
locals, structured control, linear memory, calls), and a validator that, per function,
symbolically executes the wasm and the legalized Flow on the same inputs and proves the
results and memory effects equal (`bv_decide` on loop-free regions, loops matched by
structure). **Feasibility gate**: on `examples/poseidon2.clvr` and three `lib/crypto`
functions, at least half of the functions validate within 60 s each. If the gate fails,
the attempt and its numbers are recorded in §15 and clang stays trusted; nothing else
changes.

### 6.9 Required tests and stages

Tests: golden trust reports (text and JSON) for `examples/goldilocks_contracts.clvr`, a
data/bytes/effects program (these goldens are produced by
Clever, so they are **regression tests**, reviewed by hand when they change, not
oracles); hash invariance (§6.4); cache byte-identity and incrementality (§6.5),
including a rebuild after editing only a `requires`, only a proof status in the
manifest, and only an impl body used through a bound, each of which must change the
output exactly as a clean build does; `#line` mapping (a trap's DWARF line equals the
site's line); `--check-stack` failing on a planted deep frame; the budget failing.

Files: `Clever/Trust/{Report,Json}.lean` (replacing the v1 report code, which moves),
`Clever/Hash/Canon.lean` (using `Clever/Proof/Sha256.lean`), `Clever/Build/Cache.lean`, `Clever/Cli/Trust.lean`,
`Clever/Flow/LegalizeProofs.lean` (extended), `Clever/Wasm/{Sem,Validate}.lean` (T6). (Never
created: `Clever/Build/Cache.lean` and `Clever/Wasm/`, since T6 was not attempted, §6.10.)

| Stage | Content |
|---|---|
| T1 | report v3 (all rows from the streams that exist; new rows appear as streams land) |
| T2 | legalization lemmas (§6.2) |
| T3 | Mono `.mono` theorems (after poly P2) |
| T4 | content hashes; `clever hash` |
| T5 | separate compilation, `-g`, profiler attribution, `--check-stack`, budget |
| T6 | wasm translation-validation feasibility |

### 6.10 Status (stream `trust`)

Built (2026-11-11), on every route the report covers (`c`, `wasm-c`, `wasm-direct`; the
first direct emitter and `--target wasm-direct` were deleted on 2026-11-14, §0.4; the new
direct emitter of the 2026-11-22 amendment did not restore the trust target, so today
`clever trust` takes `--target c|wasm` only):

- **T1, report v3** (`Clever/Trust/{Report,Json}.lean`, `Clever/Cli/Trust.lean`; the v1
  report moved out of `Clever/Proof/Prove.lean`). `clever trust F [--target c|wasm|wasm-direct]
  [--use-proofs M] [--json] [--no-env]`; `--target wasm` is now the LLVM route (`wasm-c`,
  the consensus route of §0.4) and `wasm-direct` the frozen emitter. `clever c` and
  `clever wasm` write the report of the build they made with `--trust-report R` (JSON when
  `R` ends in `.json`); `clever wasm` adds the code-section size of the module it linked.
  Rows: `build` (program Core hash, compiler SHA-256), `target` (route, heap limit when the
  module allocates), `proven` (laws whose manifest entry is for this code, removed checks,
  discharged preconditions, `@noabort`, Mono instances when a matching manifest shows the
  model checked, legalization rewrites with a lemma), `failed`, `checked` (trap sites by
  reason, scheduled regions), `tested` (passes and printers used, the LeanModel printer,
  rewrites without a lemma, the heap runtime), `assumed` (laws not proven, extern
  contracts, capability refinements, host obligations, `extern.*` axioms, hardware
  intrinsics), `trusted` (Lean kernel and compiler where used, the C compiler or
  clang/LLVM and `wasm-ld` with version and SHA-256, runtimes, libc, the wasm engine, the
  CPU), `size`, `manifest`; then the per-function blocks of SPEC-v1 §12. `--no-env`
  leaves out the machine-dependent identities and the size (for goldens). Golden reports
  of every `lib/crypto` program on `c` and `wasm` (from `--trust-report`), of
  `examples/goldilocks_contracts.clvr` and `tests/cases/eff_stf.clvr` with their manifests
  (text and JSON), and of a Mono, an extern-models and a `Result` program are in
  `tests/trust/golden/`; `tests/trust/check.sh` (in `tests/run.sh`) compares them, checks
  the compiler hash against `sha256sum` and the size row against an independent reader of
  the wasm binary format (`tests/trust/wasm_code_size.py`).
- **T2, in part.** `Clever/Trust/Legalize.lean` names every wasm rewrite and its lemma and
  counts the uses in the module before legalization; the report lists rewrites with a lemma
  under `proven` (the algorithm; its emission as Flow stays tested, the gap stated in
  `LegalizeProofs.lean`) and the others under `tested`. New lemmas in
  `Clever/Flow/LegalizeProofs.lean` (audited by `proofs/check.sh` like the rest):
  `narrow_masked` (narrow `add sub mul shl`), `narrow_unmasked` (narrow `udiv urem and or
  xor lshr` and comparisons; division needs the divisor nonzero, which Lower's check
  guarantees), `narrow_mulhi`, `narrow_not`, `mulhi32_correct`, `pairBitwise_correct`.
  The C route needs no rewrite. Still without a lemma: the symbolic-execution gap, narrow
  rotates, width conversions, 128-bit and narrow loads and stores, pair rotates and
  division, signed desugaring, primitive expansion, scalarization, the 32-bit-limb
  legalization.
- **T4, content hashes** (`Clever/Hash/Canon.lean`, `clever hash F`). As specified, with
  these choices: a Mono instance is hashed as its generic's code hash and its type
  arguments; type parameters are indices like locals; a recursive group's members are
  sorted by name; a `law`'s code hash is its statement (parameters and claim) and its spec
  hash its proof; the code hash of a `data` covers its name and variant names (they render
  in output) and field types but not field names; export and extern names are in the code
  hash (they are symbols); leaf enumerations (`BinOp`, `SliceOp`, `Prim`, ...) are written
  as their `repr`, deterministic for one compiler (whose hash is in every cache key).
  `tests/trust/hash/check.sh`: reformatting, renaming locals and type parameters,
  reordering and comments change no hash; one literal (or a `requires`) changes exactly the
  definition and its dependents (hand-written sets); an edit of a recursive group changes
  every member; an `ensures` edit changes only the spec hash.
  `clever.lock` (§8.3) records these hashes (`Pkg.defHashes`), replacing the packages
  stream's interim hash.

- **T5, the budget only.** `@budget(code = N B|KiB|MiB)` (one per program): `clever wasm -o`
  measures the code section of the linked module, `clever c -o` the text of the object
  `$CC -O3 -c` makes (first column of `size`: `text` in binutils, `__TEXT` on macOS); a
  build over budget fails (exit 1) after writing its output, one within budget prints the
  size on stderr; the report has a `size budget` row. Programs without `@budget` are not
  measured. Tested by `tests/trust/check.sh` (`tests/trust/budget/`) and two `err_trust_*`
  cases.

Not built: T3 beyond what `poly` P1 already emits (`.mono` theorems; P2 has not landed);
the rest of T5 (the cache and `--split`, profiler attribution by line (`-g`/`#line` is
built, §6.6),
`--check-stack` (needs the abstract stack limit of §2.5), per-function sizes in `--json`); T6 (translation validation: not attempted,
clang/LLVM stay trusted); `clever trust --surface`; the `stack` limit row (no stack limits
yet); per-law `extern.*` axioms come from the manifest's axiom lists (written by
`tools/proof_audit.lean`), so they appear only with `--use-proofs`. Recursion (2026-11-25): a
native build with recursive functions has the row `checked  stack checks  N recursive functions
..`, which names them (§2.5: the same functions `@noabort` counts as check points); a wasm build
has the row `trusted  engine call stack`.

### 6.11 The fast interpreter (stream `interp-fast`)

The reference interpreter (`Clever/Flow/Interp.lean`) stays **the semantics** (§0.3): a
tree walk over checked Flow with boxed values. Programs, comptime and scripts run on a
second machine with the same meaning, `Clever/Flow/InterpFast.lean`, that is exact by
construction where it runs and hands everything else back to the reference.

**6.11.1 Engines.** `Flow.InterpFast.Engine`: `fast` (the default of `clever run`,
`clever run F main`, `clever script`, comptime evaluation, and therefore of the difftest
`interp` column and the fuzzer's `interp` target), `spec` (the reference: `clever run
--interp=spec`, `clever script --interp=spec`), `check` (the reference's result, after the
fast machine's result was compared with it in every part: outcome, caller memory, step
count, final flat memory, heap blocks and accounting, output; a difference is an error
naming the part), `fast-only` (no fallback; a call the fast machine gives up on is an error:
the diagnostic that shows which calls it runs itself). `clever run --stats` prints the
engine, the instructions executed (the reference's fuel units), the time of the run (after
compilation) and the time per instruction on standard error. Comptime has no switch: it is
exact by the fallback below.

**6.11.2 The machine.** Each function of the checked module (`compileModule`, shared with
the reference, so every ill-formed-Flow error is the reference's) is translated once into
flat bytecode: structured control becomes jumps with resolved targets; locals get byte
offsets into a register window (8-byte slots in one `ByteArray`, two slots for `bv 128`,
vectors in a side array); immediates become constant slots written at frame entry; calls
push a frame record and open the callee's window above the caller's. Memory is the
reference's (flat `ByteArray`, heap blocks, the same stack and growth rules), accessed in
place. Superinstructions (`peephole`): compare-and-trap (`ite c [trap] []` with the
comparison that computes `c`), compare-and-branch, zero extension to 128 bits, and the
widening product `zext; zext; mul 128`; `addCarry`/`subBorrow`/`select` at word widths are
single instructions; checks whose then-arm is only a trap do not end a basic block.

**6.11.3 Exactness.** Fuel is charged once per basic block: the number of reference
instructions on the block's path, plus one per loop back edge, exactly as the reference
counts. When a block's charge exceeds the remaining fuel the fast machine gives up, before
running any of it. It also gives up on every error of the reference (a read of a local not
proved written, an invalid memory access, a `w1` load of a byte above 1, a violated
`assume`, an overlapping `copyBytes`, a heap free of a non-block, a heap block of 2^32
bytes or more, the depth limit, falling off a function with results, a host or capability
error), on an address or `alloca` that does not fit its 64-bit fast path, and on host
values that do not fit their registers. Giving up re-runs the whole call on the reference,
which is deterministic and whose hosts are pure, so the outcome, memory, step count and
error message are the reference's. When the fast machine does not give up it never ran
short of fuel, so neither does the reference (which charges the same instructions no
earlier), and the step counts agree: a trap in the middle of a block refunds the block's
remaining charge (per instruction, `FFunc.rest`, summed over the frames being unwound).
Reads of uninitialized locals: a forward must-analysis over the structured code proves
which reads see a written local (in compiler output, all of them, by the dominance rule of
`IR.lean`); a read it cannot prove gets a flag slot (cleared at frame entry, set after each
write, tested before the read).

**6.11.4 Tested.** The difftest `interp` column runs the fast machine and the `interp-spec`
column `--interp=check` (the reference's text, after the whole-result comparison) on every
suite program and call; the fuzzer's `ispec` target is the same, compared exactly with
`interp` (and `interp` with the model). Before landing, the suite also ran with
`--interp=fast-only`: the fast machine runs every call of the suite itself.

**6.11.5 Proven, trusted.** `Clever/Flow/InterpFastProofs.lean` (axiom audit
`proofs/interpfast_audit.lean`, in `proofs/check.sh`): for all inputs in range, `bin64`
equals `binNat` for `add sub mul and or xor shl lshr eq ne ult ule ugt uge` at every width
below 128 and for `mulhiU` at every width (`mulhi64`, the schoolbook 64-bit high product,
is `⌊a·b / 2^64⌋`); `notRV` equals `notNat`; the `trunc` mask is `mod 2^w`; the 128-bit
limb `add`, `sub` and `mul` of the fast machine equal `binNat` at `w128`; its 64-bit
`addCarry`/`subBorrow` equal `ScalarPrim.eval`. Tested only (differentially): the 128-bit
shifts, rotations, the signed ops, division, `sext`, and the translation and machine
themselves.
Trusted: the register and memory accessors are `@[extern c inline]` functions (an 8-, 16-,
32- or 64-bit little-endian load or store, `memset`, `memmove` on a `ByteArray`) whose Lean
bodies are their specification and which the machine only calls on in-bounds offsets
(register slots are below the window size; memory accesses are checked against the stack
top or the heap block first); and the Lean compiler, as for every compiled part of Clever.

**6.11.6 The trust report.** The interpreter is not part of a compiled build, but comptime
constants are computed by it. Until the simulation proof below exists, a build whose
constants were evaluated at compile time reports under `tested`: `comptime: the fast
interpreter (SPEC-v3 §6.11), tested against the reference interpreter; exact by fallback`.

**6.11.7 Plan: the simulation proof and the `@[csimp]` switch.** The goal is the theorem
`InterpFast.callFuncWith = Interp.callFuncWith` (as functions), registered with
`@[csimp]`, so that compiled code calling the reference runs the fast machine and the
report can say `proven` instead of `tested`. Steps, in order:
1. make both machines total: the reference's `exec`/`runLoop`/`callF` and the fast `go` are
   `partial`; recast each as structural recursion on a step budget (the fuel already bounds
   every run: each basic block, back edge and call costs at least one unit), with the
   current definitions as the compiled implementations of the total ones;
2. state the invariant relating the states: the register window holds, for every local
   the reference has written, its value (`RV.v lo hi` as one or two slots, vectors in the
   side array); every local the analysis of 6.11.3 proves written is written in the
   reference; memory, heap, output and the stack pointer are equal; the fast fuel is the
   reference fuel minus the charged-but-unexecuted rest of the current block (and of each
   frame's block);
3. prove `translate` correct by induction on the structured body: each `CInst` maps to a
   code segment whose execution from the segment start, under the invariant, ends at the
   segment end (or at the label the reference's `br k` names, or in a `ret`/`trap`) in a
   related state; the peephole fusions are local lemmas (each superinstruction equals the
   sequence it replaces);
4. per instruction, the word paths: the lemmas of 6.11.5 plus the open ones (128-bit
   shifts, rotations, signed ops, division) — the remaining `binNat` agreement;
5. the fallback: every `bail` is either an error of the reference or a total re-run, so
   `callFuncWith` is the reference's result whenever the fast run gives up;
6. the raw accessors: replace the `extern c inline` bodies by Lean's `ByteArray.uget`
   compositions if the compiled speed allows it, or keep them as a stated trusted item.

**6.11.8 Status (stream `interp-fast`, 2026-11-11).** Built: 6.11.1–6.11.5 as described;
the `--interp` switch for `clever run` and `clever script`; comptime on `fast`. Not built:
the 6.11.6 trust-report row (the report does not list comptime yet); 6.11.7 (the plan);
the open lemmas of 6.11.5. Measured on the macOS host (Apple M5 Max), single thread, time of
the run after compilation (`--stats`): *the table of these measurements was never recorded*
(the stream's commit, `91e7e1b9`, has none, and the placeholder was left in the file). To
measure, compare `clever run F fn args --stats` (fast, the default) with the same call and
`--interp=spec` (reference); `--stats` prints instructions, time and ns per instruction.

### 6.12 Translation validation of the optimizer (stream `validate`)

The Flow optimizer (`Clever/Flow/Optimize.lean`, `docs/guides/OPTIMIZER.md`) is not proven. Instead
of trusting it, **every optimized build checks its result**: for each function,
`Validate.checkFunc` (`Clever/Flow/Validate.lean`) decides whether the optimizer's output
*refines* its input, and the trust report lists the verdicts. This is translation
validation in the sense of the scheduler's validator (SPEC-v2 §6.2): a checker that shares
no code with the pass, run on that build's input and output.

**6.12.1 What is checked.** The input is the function as Lower made it, before inlining;
the output is the function at the end of `Optimize.optimizeFunc` (before the wasm-only
steps). Between them run the passes the checker covers: the two inliners (`inlineAlways`,
`inlineBody`), constant and interval
folding with the fact set (`fold`, three times), dead-definition removal (`prune`), scalar
replacement of stack buffers (`promote`), shadows of the fields of stack records that stay
in memory (`shadow`, §2.13), the linear engine's removals (`linear`), the
deletion of ghost code (`stripGhost`) and of redundant zero fills (`dropZeroFills`).
Refinement means: on every input, if the input returns, the output returns the same values
with the same memory; if the input traps, the output traps with the same reason and the same
memory; every call, `halloc`, `hfree` and `par` happens in the same order, with the same
arguments and the same memory. (An input that is an interpreter error, such as a violated
`assume`, constrains nothing.)

**6.12.2 How.** Both functions are evaluated symbolically side by side:

- Values are nodes of a hash-consed term graph: parameters are symbols, each operation a node
  over its operands, so equal computations are the same node whatever locals hold them.
  Constants fold with `Interp.binNat`; intervals and order facts (`binRng`, `refineRng`,
  `cmpRel`, the chain rules) decide comparisons on the path, as the folder does, but on
  values, not on locals (a fact about a value never goes stale).
- Memory is one state term per stack buffer that never escapes (a *region*: its pointer is
  only ever the base of an address, through temps or slots that point into it alone, or an
  argument lent to a call, below; arms of branches on constants are skipped when this is
  computed) and one for everything else (the *world*). A region also keeps the value of each
  fixed-offset cell and looks through every write of a fixed range that does not overlap the
  cell (stores, fills, fixed-size copies, vector stores) and through joins (the load from a
  joined state is the join of the loads from the incoming states), so a load of a cell is the
  stored value, 0 while the buffer is zero or inside a zero fill, and two loads of an
  unchanged cell are the same term however many other writes lie between. A whole-buffer zero
  fill makes the region's state the initial one again. A pointer into a region that reaches
  a store, a `select`, a return, an `extern` or a callee that keeps it is a rejection.
- **A buffer lent to a call** (2026-11-18). An argument that points into a region is allowed
  when the callee keeps no pointer to that parameter. The validator decides that itself,
  from the module (`Validate.paramUse`, sharing no code with the optimizer's `paramSets`): a
  parameter is *kept* when a pointer derived from it (by `mov` or `addr`: Flow has no other
  way to make one) is stored as a value, returned, selected, used in arithmetic or as an
  index, freed, or passed to an `extern`, a `par`, a function outside the module, a function
  whose Flow body is not what runs (an intrinsic, the task lock, an atomic operation) or a
  kept parameter; *written* when it is the base of a store, a fill or a copy's destination,
  is passed to a written parameter, or is kept (least sets over the calls). The call is then
  an event whose operands include the contents of every buffer it is given (the two sides
  must agree on them), and the contents of a buffer given at a written parameter are a fresh
  result of the event afterwards; a buffer given only at parameters the callee neither keeps
  nor writes is unchanged. A buffer the call is not given is unchanged too: nothing else
  holds its address.
- Calls, heap operations, `par`, traps and returns are *events*: both sides must reach them
  in the same order with equal operands and equal world state. A call's results and the
  world after it are fresh symbols shared by both sides.
- Control flow is matched by structure. A branch a side decides is followed on that side
  only; otherwise both sides branch on the same condition term, each arm with the condition
  as a path fact. A guard the linear engine removed (by a certificate its proven checker
  accepted, SPEC-v2 §1.6; the optimizer passes the removed sites) adds its negation as a fact
  to both sides at that point, before the output side runs on past it: the terms either side
  builds after the guard are built with that fact (a term the fact folds on the input side
  would otherwise meet the same term built without it on the output side). Ghost blocks
  (SPEC-v2 §1.3) are skipped on the input side.
- Inlining: each inliner reports, for every call it inlined, the call's index in the order
  it visits direct calls, the base its callee's locals were renamed by (`base + id`) and the
  first trap site of the copy. The checker expands exactly those calls in the input itself,
  by the meaning of a call (the callee's body over the fresh locals, parameters bound to
  the arguments, each `ret` a copy of the results and a branch to the end of the copy, the
  callee's stack buffers moved to the prologue and zero-filled in place), and inlining is
  validated when the expansion is exactly the inliners' output: a wrong callee, argument,
  renaming, return or trap site makes them differ. The rest is then checked symbolically
  from the inlined function (`Validate.checkFunc` can also take the logs and compare the
  expanded input symbolically; the tests use it).
- A dropped `assume` of the input is a fact on both sides from that point (an input that
  violates it is an interpreter error and constrains nothing).
- A join gives each slot, region and the world a node `phi(join, values on the incoming
  paths)`, so both sides agree after the join exactly when they agree on every path.
- A loop gives what its body may write a symbol for "its value at the head of this
  iteration": shared by both sides for a slot the output reads, and checked equal on entry
  and at every back edge; per side otherwise. What no back edge changes is walked again with
  its entry value (an arm that never runs in this loop, a loop that runs once). A buffer
  `promote` replaced by scalars is related cell by cell through the certificate `promote`
  emits (each new slot with its buffer, offset and width). A field shadow (`shadow`) has the
  same certificate, but may be stale: it is related to its cell at a loop's head only where
  the optimizer claims so (its certificate lists, per loop, the shadows valid at the head),
  and the claim is checked on entry and at every back edge like the others; anywhere else a
  shadow is an ordinary local, so a read of a stale one makes the sides differ. A
  certificate cell that every back edge leaves as the head had it keeps its entry value (a
  field the loop never writes, in a record it does write). The cells that no instruction
  of the body seems to write have it from the first walk on, because the output may have been
  folded with it (`entryKeep`, a guess from the addresses). Whichever way a cell was chosen,
  the last walk checks that every back edge leaves it with its entry value (`checkKeep`).

Anything the checker cannot match is a rejection with a reason (`clever c --tv=log` prints
both functions and the last decisions of each side). The checker never repairs or guesses.

**6.12.3 What is proven, what is trusted.** The value rules are proven against
`Interp.binNat` in `Clever/Flow/ValidateProofs.lean` (22 theorems, standard axioms only,
audited by `proofs/validate_audit.lean` in `proofs/check.sh` and the suite): every result
fits its width, `binRng` holds the result for every operator, the refinement of an interval
by a comparison with a constant, `x op x`, comparisons as order facts and the transitivity
and symmetry rules, and the rewrites of the term builder (commutation, re-association of
constants, `x + 0`, `zext(c) * y`). The rule for the cells a loop keeps has its lemmas in
`Clever/Flow/ValidateMemSem.lean`: `loop_keeps_cell` (a value held on entry and kept by every
iteration that starts with it is held at every head) and `regCacheOK_head_cell` (a region with
that cell recorded still describes the bytes). The walker is proven on a fragment, in
`Clever/Flow/ValidateSound.lean` against `FlowSem` (`Clever/Flow/ValidateSem.lean`, a total
semantics of Flow written from `Interp`, whose machine is a `partial def`; 231 theorems of
both files in the same audit, standard axioms only): `checkFunc_sound` says that when the
checker accepts two well-typed functions made of scalar operations (`bin`, `not`, `zext`,
`trunc`, `sext`, `mov`, `select`), `ret`, `trap` and nested `ite` of these, with no inlining
log and no trap sites removed by the linear engine, the output refines the input
(`FlowSem.Refines`); this covers straight-line code (`checkFunc_sound_straight`), both arms
of every branch (the arm a run takes, `walk_br`, and the arm it skips, `walk_ip`) and joins
(`join_live`; a `phi` takes the value of the path the run took). That `FlowSem` means what
`Interp` runs is a reading of the same definitions, not a theorem. Beyond that fragment
(`block`, `br`, `brIf`, `switch`, loops, memory, calls and the other events, `assume`, the guards the
linear engine removed, ghost blocks, the replay of inlining) the walker is **not** proven:
it relies on each instruction's symbolic meaning matching `Interp`, on the region discipline (a non-escaping buffer is
reached only through the pointers it tracks; a callee lent one, and what it calls, reach it
only through that argument and only until the call returns, which rests on the scan of
`paramUse` and on every executed access lying inside the object its base points into, the
guarantee of `Flow/IR.lean` that `promote` already relied on; pointer parameters do not
alias the function's own buffers, as for the scheduler), on the join and loop constructions above, on moving an
inlined callee's stack buffer to the caller's prologue and zero-filling it where the callee
allocated it (a buffer never outlives the call: the expansion does the same), on ghost code
having no run-time meaning (Lower's contract: the reference path has none), and on the
linear engine's fact extraction (its certificate checker is proven). Verdicts in the report
are therefore "validated (unproved checker, proven value rules)".

**6.12.4 Per pass.**

| Pass | Status |
|---|---|
| `fold` (constants, intervals, fact set, self operations, `zext(c)*y`) | validated (unproved checker, proven value rules) |
| `prune` | validated (unproved checker) |
| `promote` | validated (unproved checker; the pass emits a certificate) |
| `shadow` (field shadows, §2.13) | validated (unproved checker; the pass emits a certificate: each shadow's cell and the loop heads it is valid at; kept and written parameters are recomputed by the checker) |
| `linear` | validated: each removal by a certificate the proven checker accepted; the facts it reads are trusted (SPEC-v2 §1.6) |
| `stripGhost` | validated (ghost code skipped: Lower's contract) |
| `dropZeroFills` | validated (unproved checker) |
| `sched` (C) | validated per build by its own unproved checker (SPEC-v2 §6.2) |
| inlining (`inlineAlways`, `inlineBody`) | validated (unproved checker: the passes emit a certificate, the checker re-expands the calls and requires the same function) |
| loop expansion (Lower, SPEC-v2 §7.2) | not validated (tested): it happens while lowering, so there is no Flow input to compare with |
| `switchFold` (§6.15) | not validated (tested): it runs before the validator's input is taken; the report names it for a function it changed |
| `inlineScalars`, `ifConvert` (wasm direct, JS) | not validated (tested) |
| `cleanup` (folding after legalization, wasm) | not validated (tested) |
| `Legalize` | the rewrites with a lemma are proven (§6.2), their emission and the rest tested |

There is no common-subexpression pass in `Optimize`; value numbering is the validator's,
not the optimizer's.

**6.12.5 Use.** `clever c|wasm|js|wgsl ... --tv=off|on|strict|log` (default `$CLEVER_TV`,
else `on`): `on` records the verdicts, `strict` makes a rejected function a compile error,
`log` prints each rejection as a note with both functions. `tests/run.sh` runs with
`CLEVER_TV=strict`, so every optimized build of the suite (every program on C, wasm, the
direct emitter and JS) must validate. The trust report (§6.1) has a `checked optimizer` row
(`N of M functions ...` with the per-pass statuses of 6.12.4, the verdicts in `--json`) and,
when a function is rejected, a `tested not validated` row naming it; the `tested passes`
row names the optimizer steps that are not validated.

**6.12.6 Tests.** `Clever/Tests/Validate.lean` (`test-validate`, a suite section): correct
rewrites the checker must accept (folding and pruning, a range-removed guard, scalar
replacement across a loop with its certificate, a dropped zero fill, ghost code and a linear
removal, a slot a loop never changes) and wrong ones it must reject (a wrong constant, an
interval off by one, a guard dropped without a reason, stores swapped or dropped, a value
cached across a call, a loop-carried value treated as invariant, a wrong certificate offset,
a zero fill dropped on a written buffer, a changed trap reason or call argument), then the
optimizer in strict mode on Clever programs. A mutant of the folder's interval refinement
(`i < n` read as `i ≤ n - 2`) is rejected on every route (`edge: the sides differ`) where
`clever run --target c` shows the miscompilation.

**6.12.7 Status (stream `validate`, 2026-11-13).** Built as above. Every function of every
program in `lib/crypto`, `examples/`, `tests/cases/` and `tests/fuzz/regressions/` validates
on the C, wasm (LLVM), direct wasm and JS routes, inlining included (2,714 functions in
`lib/crypto` on each of C and wasm). Compile time of
`clever c` on `lib/crypto` (the 20 programs, summed; mean of 3 runs alternating `--tv=off`
and `--tv=on`, load below 3, Apple M5 Max): 26.0 s without the validator, 30.8 s with it
(+18%; the budget is +20%). Not built: validation of loop expansion (needs a
lowering without expansion to compare with), of the wasm-only steps and of `cleanup`; a
proof of the walker beyond scalar code with branches and joins (`checkFunc_sound` against
`FlowSem`, 6.12.3: loops, memory, calls, `assume`, ghost code and inlining are not proven).

### 6.13 Code layout: branch hints, cold functions, tail calls

What the programmer knows about where a program spends its time, and nothing about what it
computes: the reference interpreter, the Lean model, the kernel and every backend give the same
results with and without these.

| Form | Meaning |
|---|---|
| `likely(c)`, `unlikely(c)` | `c` (`Bool`), and a branch on it is expected to find `true` / `false` |
| `@cold fun f` | calls of `f` are rare: never inlined, and kept away from the code of its callers |
| `@inline(always) fun f` | the C compiler inlines every call of `f` |
| `@musttail fun f` | the calls `f` makes inside its own recursive group take no stack |

**Hints.** `likely` and `unlikely` are reserved names, the primitive `ScalarPrim.expect` in
Core, whose `eval` is its argument. `Lower` erases it: the operand is the value, and the Flow
local that holds it carries the hint (`Local.hint`; a mutable variable is copied first, a
negation carries the opposite, two hints that disagree cancel). No Flow instruction, fact, range
or certificate changes, so check elimination, the translation validator and every backend see
the program without it; only the C printer reads the hint, at an `if` or a conditional jump on
that local, as `__builtin_expect(!!(c), k)`, which is `c` whatever `k` is. A pass that replaces
the condition loses the hint (constant folding, common subexpressions, the wasm legalization of
`Bool`s, `--direct`, JS and the GPU targets, which have no use for one). `x != null` and `is`
under a hint smart-cast as without it. A `Secret` operand stays secret: `if (likely(s))` is
rejected as `if (s)` is, and `select(likely(s), a, b)` is masked as without it. Hints in laws,
contract clauses, invariants and measures are removed after elaboration
(`Core.Hints.eraseClaims`), and the kernel translations see programs without any
(`Core.Hints.erase`), so `proof by bv` and Lean proofs state what they state without them; the
Lean model prints the argument.

**Trap arms.** clang lays out a path to `__builtin_trap()` as cold by itself. Under
`--trap=return` (§2.4) a trap is an ordinary call and `return`, so the printer marks the arm of
a guard that traps as unlikely. The default build's text is unchanged.

**`@cold`, `@inline(always)`.** On a plain `fun` (not `extern`, `@hw`, `suspend`, `kernel`,
`comptime` or `macro`). In C a `@cold` function is `__attribute__((cold, noinline))`, an export
included, and an `@inline(always)` one is `static inline` with `always_inline`; the Flow
optimizer inlines no `@cold` function on any target; otherwise both do nothing on the other
targets. `inline fun` is separate: the compiler itself expands it, before its fact analysis.
Errors: `@cold` with `inline` or `@inline(always)`; `@inline(always)` with `inline`, `export` or
on a recursive function. Of a function with `requires` they concern the body, not the checks its
callers inline.

**`@musttail`.** For interpreters and decoders written as functions that call each other. The
function must be recursive, every function of its recursive group must be `@musttail` (one that
is not would grow the stack each time round), and every call it makes into the group must be a
tail call, which `clever check` decides on the unoptimized Flow code of the function
(`Flow/TailCall.lean`), the same for every target and option:

- nothing is left to do after the call but to return its result: no operation on it, no drop of
  an owned value, no copy of an aggregate (aggregate results are rejected);
- no argument points into the caller's frame (a borrow of a local, a by-value aggregate, which
  is a copy there); a borrow the caller was itself given may be handed on;
- caller and callee have the same parameter and result types in Flow, and no `Vec`.

C prints `__attribute__((musttail)) return g(..);`, which clang (13) and gcc (15) either compile
to a jump at every optimization level or reject. A compiler without the attribute is an
`#error`; `-DCLEVER_NO_MUSTTAIL` accepts ordinary calls, whose stack is not bounded. Under
`--trap=return` the trap check after the call is the caller's own: the value of a trapped call
is never read, and whoever called the function checks the flag. A **self** call is a loop
instead (`TailCall.loops`, the pass `--direct` uses, §11) on C, both wasm routes and JS, so it
needs no C compiler support; a pointer parameter the loop assigns is not `restrict`. A function
the loop cannot express (it has an `alloca`) keeps the C tail call. `decreases` and its check
stay as they are: they bound the number of calls, `@musttail` the stack.

Compiling the generated C with `-DCLEVER_MUSTTAIL_PRESERVE_NONE` opts into Clang's
`preserve_none` convention for the guarded bodies in a tail-call group. The compiler
must advertise the attribute on x86-64 or AArch64. Exported entry points and runtime callback
signatures use the regular C ABI. Pass the flag to every translation unit of a split build.

**Not built.** Tail calls on wasm (the tail-call proposal) and JS: a mutual cycle is ordinary
calls there, on the interpreter and in the Lean model. A check of the optimized build that fails
(`the call of g is not a tail call in this build`) is a compile error; no program is known to
reach it. `@noabort(strict)` still rejects a mutual cycle (§4.3).

**Trusted.** The C printer (the hint and the attributes, and that `return g(..)` after
`TailCall.normalize` is the call and the `ret` that follows it), `TailRec`'s argument (its
module doc; not a theorem), and the C compiler's `musttail`.

**Tests.** `tests/cases/layout_hints`, `musttail_cycle` (every target, against a Python model),
`err_layout_*`, `err_musttail_*`; `tests/layout/run.sh`: the attributes in the C, cycles and a
dispatcher 10^8 calls deep at `-O0`, the `#error`, `--trap=return`, the laws;
`tests/asm/layout_*.toml`, `musttail.toml`; `tests/effects/noabort_musttail.{clvr,prove}`.

### 6.14 The gate: `clever gate` (stream `gate`)

`clever gate F.clvr [-o receipt.json] [--json] [--declassify FILE] [--write-declassify]
[--allow CHECK,..] [--wasm-route c|direct] [--cache DIR] [--stamp]` runs the checks below on one
build of `F` and writes a **trust receipt** (`Clever/Cli/Gate.lean`; docs/guides/GATE.md). The
build is that of `clever c` / `clever wasm` with the proofs of this run (the gate proves
within the run; it takes no `--use-proofs` and rejects the flag); the optimizer options are
the defaults and the translation validator is on.

| Check | What it counts |
|---|---|
| `noabort` | `@noabort` obligations that fail on the C build (`Flow.NoAbort.verdicts`, §4.3) |
| `prove` | laws, `ensures` clauses and invariants that are not proven |
| `axioms` | proofs that rest on an axiom other than `propext`, `Classical.choice`, `Quot.sound` (`Model.kernel.*` axioms are resolved by the prover first, §9.3): native evaluation, extern contracts |
| `c-traps` | identifiers of the emitted C that end the program, outside the heap runtime (`Trust.CScan`: tokens, not text; a macro counts at its uses; the `CLEVER_CHECK_ASSUMES` branch is off) |
| `c-heap` | identifiers of the emitted C that allocate or free, the thread runtime's entry points included |
| `wasm-imports` | imports of the module |
| `wasm-unreachable` | `unreachable` instructions not known to be dead: in a function reachable from the exports, the start function, the element segments or the globals, and not after an unconditional branch (`Trust.WasmScan`, a reader of Wasm 2.0 and tail calls that stops at any other instruction) |
| `unsafe`, `sorry`, `axiom` | tokens of the sources, proof texts read as Lean (`sorryAx` and `admit` count as `sorry`); files of other packages where the program uses the declaration |
| `declassify` | lines of the inventory `FILE FUNCTION COUNT` that differ from the expectation file |

A check is `pass`, `fail`, `not-applicable` or `not-run`. `fail` and `not-run` refuse the program
unless `--allow` names the check, which the receipt records (`relaxed`, verdict
`pass-relaxed`). When none of `noabort`, `prove` and `c-traps` applies the verdict is
`nothing-checked`, which refuses too. Exit 0 for `pass` and `pass-relaxed`, 4 refused, 1 compile
error, 2 usage or I/O.

The receipt (`clever-trust-receipt/1`) is JSON with a fixed key order: `schema`, `verdict`,
`relaxed`, `entry`, `sources` (SHA-256 per file), `core` (§6.4), `compiler`, `proofs`, `c`
(`built` and the SHA-256 of the generated C text; the gate does not compile it, so no C
compiler is recorded) and `wasm` (`built`, SHA-256 and, on the clang route, the route and
clang's version line), `checks` (id, status, relaxed, count, summary,
places), `laws` (status, axioms, message), `declassify`, `not_checked`. It is deterministic;
`--stamp` adds the time and paths. Lean verdicts are asked of Lean again unless `--cache` is
given, and the receipt says which.

Not covered, and listed in `not_checked`: the C compiler, linker, CPU and wasm engine; external
functions; wasm traps other than `unreachable`; the prelude and runtime as source; whether a law
says what is meant (`clever mutate`, SPEC-v1 §11.2).


---

### 6.15 `switch` in Flow (0.3.2)

`switch x : w { case K1: B1 … default: D }` runs the first arm whose key list holds the value
of `x` (a `bv w`), else `D`. Keys are below `2^w` and distinct across the arms; an arm may
have several keys and no arm needs any. Arms nest like `ite`'s: a `br` inside one leaves to
an enclosing `block`, and control that falls off an arm continues after the switch.

Who makes one:

- Lower, for `when` on an enum with three branches or more (the tag load, then one switch on
  the tag; the keys of an arm are the discriminants of its variants; the last arm of an
  exhaustive `when` is the default, an absent one a `trap unreachable`).
- `switchFold` (`Clever/Flow/SwitchFold.lean`, `--opt-off switch` turns it off), run on every
  function of the module before any function is optimized, so a ladder in a helper is
  already a switch when the helper is inlined: a chain of four tests or more of one local against constants, as an
  integer `when` or an `if`/`else if` ladder makes it, at one width. A test is `x == c` or
  `c == x`, an unsigned comparison with a constant, and `||` / `&&` of tests; an interval of at
  most 256 values becomes that many keys (`op >= 0x10 && op <= 0x13 || op == 0xE0`), a wider
  one ends the chain. The constant may be computed from constants (`K.toU8()`, `(K +% 1)`).
  It folds a test only when the locals the test computes are read nowhere else in the
  function: the chain ends at a condition used again later, and the levels above it still
  fold. The `outer := inner` copies a value `when` leaves after each level (one per component
  of a tuple, at most 16) are collapsed into one set per arm. Proven
  (`Clever/Flow/SwitchFoldProofs.lean`): the key set of a comparison, of an interval and of
  `||` / `&&` is the condition's, against the normative arithmetic, and the switch's arms run
  the code of the first test that holds. The walk over the chain's instructions is tested.

Who reads one: the optimizer's facts give each arm the incoming facts and the scrutinee's
value (one key) or the interval of its keys, the default only the incoming facts, and the
arms join after the switch; the linear engine does the same with its order facts. The
validator (§6.12) compares a switch with a switch of the same scrutinee term and keys, arm
by arm. The C printer emits a C `switch` (an `if` chain at 128 bits), so the LLVM routes
(native and wasm) get a jump table or a `br_table`; the direct wasm emitter, JS, CUDA, Metal,
WGSL, the GPU kernel extraction, the coroutine transform and the split width of `Legalize`
first turn it back into the `ite` chain it stands for (`Clever/Flow/Unswitch.lean`). The
scheduler's validator and the memory-semantics proofs cover `switch`; the value proofs of
the validator (§6.12.3) and of `Legalize` (§6.2) leave it outside their fragment.

## 7. script: CleverScript, comptime, tools

Owner: `script`.

### 7.1 CleverScript (`.clvs`)

- Same language; a `.clvs` file may have **top-level statements**, which form an implicit
  `main(io: Io)` with `io` in scope. Declarations may be mixed with statements.
- **Relaxed ownership**: where Clever would report "used after move" for a value of a
  non-affine heap type, a script inserts `share()` at the move instead and continues
  (Perceus dup). For affine types (capabilities, anything containing one, §2.3) it never
  does: the move error is reported as in `.clvr`, because a second reference would be a
  second model value of one host resource (§4.4). Borrow rules and everything else are
  unchanged.
- **Literal defaults**: an unsuffixed integer literal with no expected type is `U64`
  (an error in `.clvr`).
- `clever script F.clvs [args...]` runs it in the interpreter; compiled Flow is cached by
  content hash (§6.5); `--native` builds through C and caches the binary.
- **Laws run as property tests**: `clever script --test F.clvs` runs `clever test`
  (SPEC-v1 §11.1) on every law, with generators from `@derive(Arbitrary)` or the builtin
  ones for scalars, arrays, `Bytes`, `String`, `Buf`, `Map`.
- **Promotion**: `clever promote F.clvs -o F.clvr` writes the typed program: inserted
  `share()`s become explicit, literals get suffixes, top-level statements become `main`.
  The result must check; promotion is script → typed → proven, one file at a time.
- As built (S3, `Clever/Script/*.lean`): the top-level statements form `fun main(io: Io)`
  whose result type is inferred (when they name `io`; otherwise `fun main()`, the same
  program without the unused parameter). `clever script F.clvs [--root DIR] [--net FILE] [--
  ARGS]` runs it with the world as `clever run F main` does (standard input, files below
  `--root`, the network oracle, the arguments), prints what it writes, then its value unless
  it is `Unit`; `--native` builds the `main(io: Io)` executable (`clever c --exe`) and runs it
  with `CLEVER_ROOT`/`CLEVER_NET` (its `main` must return `Unit`; as built, `main(io: Io)`
  may also return a `U8`: the run exits with that status, interpreted or `--native`, and with 3
  after a trap); `clever promote` writes
  `fun main(io: Io)` (stream `lang-effects`, 2026-11-12; `tests/script/io.clvs`). Relaxed
  ownership is share insertion during Elab: a by-value read of a heap variable becomes
  `x.share()` when the variable's name occurs again later in the script or the read is in
  a loop the variable was declared before (`Script/Mode.lean`); that covers every "used
  after move" and may share where no error would have been reported (only a reference
  count more: heap values are copy-on-write). No heap type is affine yet, so nothing
  affine is ever shared. `--test` runs `clever test` on the script's laws, with its generators
  (§7.2: heap values, `@derive(Arbitrary)`, `Map` and `Set`). A script cannot be part of a package or import one yet.
  `--native` (`Script/Native.lean`) exports `main` as `clever_script_main`, appends a C
  `main` that prints the result like `clever run` (results of type `Bool`, `U8`..`U128`,
  `I8`..`I128`, `Unit`; others are refused), compiles with `$CC -O2` and caches the binary
  under `$CLEVER_CACHE` (else `~/.cache/clever/script`) keyed by a hash of the compiler
  command and the C text; a hit also compares the stored C text, so a collision rebuilds.
  A native trap is `__builtin_trap()` and carries no reason: it prints `trap` and exits 3.
  Not built: the content-hash cache of compiled *Flow* for interpreted runs (needs §6.5).

### 7.2 Generators for property tests

`@derive(Arbitrary)` produces a generator from field generators; enums choose variants
uniformly; collections choose sizes 0..16 with edge sizes (0, 1, 2^k) weighted up.
Shrinking: integers toward 0 and edges, collections by halving. All seeded and
reproducible (`--seed`).

As built (2026-12-10, `Core/Derive.lean`, `Tools/Gen.lean`, `Tools/Test.lean`): the derive
on a `data` record, an `enum` or a `value class` emits no declaration (`clever expand
--derive` prints nothing for it); it checks that every field has a generator (an error at
the attribute naming the field otherwise: a function, a tuple, `Vec`, `Slice`, `RawPtr`, or
a `Map`/`Set` inside a record, which the host cannot pass yet). The generator is the law
tools' structural one, by the type the law names after Mono, so a generic record or enum is
generated at its instance (`Box<Even>`: `Even`'s generator in `v`). A value class with
`requires` is generated through its checked constructor `C$new` (§1.2): `clever test` draws
its fields, calls `C$new` in the reference interpreter and drops an input on which it traps,
wherever the class sits (a field, an array element, an enum payload). Such a law draws eight
times as many inputs and runs as many valid ones as an unfiltered run would; when it finds fewer
than a tenth of those the law is `untested` (`the requires of `C` too narrow for random
generation`). Shrinking keeps only valid inputs. This applies to every value class with
`requires` in `clever test`, derived or not (it used to report false counterexamples such as
`Even(1)`); the other law tools (`spec-mutate`, `equiv`, `laws --cex`) generate as before.

**`Map<K, V>` and `Set<K>`** law parameters (`clever test`; keys `Bool`, `U8`..`U64`, `Bytes`,
`String`; values the scalars a map holds inline): a generated map is its entries, 0..16 distinct
keys, one time in four 0..80 (more than a node's 32, so the tree has internal nodes), with the
empty map, one entry and four edge keys as edge candidates. Each input is built by the
program's own `clvMap_K_V_set` / `clvSet_K_add` from the empty map, entry by entry, in the
reference interpreter, so a law only sees maps the program could make. Shrinking drops
entries (halving), then shrinks keys and values like scalars and merges keys that met; a
counterexample prints as `Map{1: 7, 4: 0}` / `Set{"a", "b"}`. An `ensures` or a test whose
function takes a map is generated the same way (its parameter types from `Func.hostSig`). Not
yet: maps with wide values (§2.13), a map inside a record or enum, and buffers of elements
holding heap values (the host cannot pass those yet: `untested: no generator`).

### 7.3 comptime

`comptime` generalises v2's `const fun` evaluation: a `const` initializer, an array size or
a module argument may call any **logic** function whose transitive callees use no
capability (there is no way to obtain one: comptime code gets **zero capabilities**),
including heap types, loops and recursion; `comptime partial fun` may diverge and is
stopped by the budget (10^8 Flow instructions per constant, v2 §3.2). Heap results become
immortal static data. The Lean model and every backend receive the computed value as a
literal, never a call to the comptime function (§4.2), so a `partial` comptime function
never reaches the logic. Evaluation is by the reference interpreter, so the value is by
definition the reference value. This replaces `tools/gen_poseidon2_consts.py`: the
Poseidon2 round constants are computed by a `const` initializer in `examples/poseidon2.clvr`
(acceptance for this stage: the generator script is deleted and the C/wasm output is
byte-identical).

As built (S2, `Clever/Comptime.lean`): `comptime fun` and `comptime partial fun` are
declarations (the contextual prefix `comptime`); only constant initializers (so array
sizes and module arguments) and other comptime functions may call them, and
`Driver.frontend` removes them after every check has run, so no backend and no model
sees one. A constant initializer may now call any function except an `extern` (also a
`pure extern`: the interpreter has no meaning for it), a capability member and a
non-comptime `partial fun`, checked over everything the evaluation reaches; recursion is
allowed (each reached function is elaborated once). A constant computed through a
comptime function gets no `#guard` in the Lean model (v2 §3.2 had one per `const fun`
constant), since its initializer calls a function the model does not have. A heap value
may be used inside the evaluation; a constant *of* heap type is a literal (§2.3, Static
values), so a computed `Bytes` or `String` constant is still rejected.
`clever const F NAME` prints a constant's value. The Poseidon2 round constants are
`comptime fun`s in `examples/poseidon2_rc.clvr` (ChaCha20Rng seeded through PCG32 and
Plonky3's rejection sampler, as the crate draws them), a file of the `examples` package
that both Poseidon2 examples call; `tools/check_poseidon2_consts.py` compares them, the DIAG table and the Lean
table of `Clever/Tests/LazyFieldConstants.lean` with `tests/vectors/poseidon2_constants.json`, and
the generator is deleted. The C, wasm-c and Lean outputs of `examples/poseidon2.clvr` and
`examples/poseidon2_lazy.clvr` are byte-identical to the generated version's.

**Target queries** (amended 2026-12-10, issue #56; `Clever/Core/Platform.lean`). `targetOs():
String` and `targetArch(): String` name the target of the build: `"darwin"` or `"linux"` and
`"aarch64"` or `"x86_64"` for a native build (this machine's, or the `--platform` of `clever
build`: `linux-arm64` answers `"linux"`, `"aarch64"`), `"wasm"` and `"wasm32"` for `clever
wasm` / `wasm-c`, `"js"` and `"js"` for `clever js`. The interpreter (`clever run`, `sim`,
`script`), the Lean model and `clever prove` answer as the native build of the machine they
run on, so `clever run` takes the branches the executable of `clever c --exe` takes. They are
builtins, not functions: Elab replaces each call by a `String` literal (a program's own
declaration of the name hides the builtin), and a test of one against a literal or the other
query (`==`, `!=`, under `!`, `&&`, `||`; not through a variable) by a `Bool` literal. An `if`
or `when` whose condition (or arm) is such a test keeps only the branch it takes: every branch
is elaborated (so type-checked), but ownership, moves and the later checks see only the kept
one, and only it is compiled: a function reached only from a dropped branch is not emitted, so
a dropped branch may call an extern this machine does not have, and a program needs no
run-time `uname()` to tell systems apart, also with `--no-opt` and `-g`. A test of them may
initialize a constant (`const IS_MAC: Bool = targetOs() == "darwin"`); a `String` constant is
a heap value (§2.12). Commands that build for a named target (`clever flow`, `checks`, `trust`
with `--target`, `clever run --target`) answer as that target's build. The lock's trust
surface (`clever lock`) is elaborated for this machine. `tests/cases/target_query.clvr`
(difftest, every target) checks that the folded tests and constants agree with comparing the
strings at run time; `tests/platform/run.sh` checks each target's values, that the C of a
function with one branch per system is that system's `return` alone, and a dropped branch
calling a missing extern.

### 7.4 Macros

```kotlin
macro fun field(name: String, m: Array<U64, 4>): String = "instance $name = PastaField(...)"
generate field("Fp", FP_MODULUS)
```

- A `macro fun` is a comptime function returning `String` (Clever source). `generate
  m(args)` at top level invokes it at compile time with zero capabilities.
- The expansion is **materialised**: all expansions of `F.clvr` are written, formatted by
  `clever fmt`, to `F.gen.clvr`, which is checked in. A build re-expands and fails if
  `F.gen.clvr` differs (`clever gen --update F.clvr` rewrites it). So generated code is
  reviewed as text, diffs show in review, and the build stays hermetic.
- The expansion is parsed and elaborated like any source (the kernel and the checker see
  it); a declaration it introduces must start with a name given in the arguments (no
  hidden names). Macros may not invoke `generate` (no recursion).
- As built (S4, `Clever/Macro.lean`): `String` and templates were not built yet (bytes B3),
  so a macro returns `Bytes` holding the UTF-8 source text (built with `b".."` literals,
  `append` and `push`); when `String` lands, `macro fun .. : String` is the same with a
  different result type. (`String` and templates exist since, §17.2, but at v0.2.3 a macro
  must still return `Bytes`, and a template inside a macro body fails at expansion.) `macro` marks a plain `fun` (it becomes a comptime function, §7.3).
  `generate m(args)` must be on a line of its own at top level of a single-file program
  (package builds do not run macros yet); the name rule takes the byte-string literal
  arguments as the allowed name prefixes. `Driver.loadSource` re-expands on every command
  that reads the program and fails with "F.gen.clvr is out of date ... run `clever gen
  --update F.clvr`"; `clever gen F.clvr` prints the expansions.

### 7.5 `clever fmt`

- One canonical layout, no options: 2-space indentation, line width 100, one statement per
  line, spaces around binary operators, none inside parentheses, trailing lambdas on the
  call line, arguments broken one per line when over width, blank lines preserved (at most
  one), comments preserved and attached to the following token (the lexer keeps trivia).
- Laws: `fmt(fmt(x)) = fmt(x)`; the Core hash of `fmt(x)` equals that of `x`;
  `proof by` text is kept verbatim. `clever fmt --check` exits 1 on a difference.
- As built (S1, `Clever/Fmt/Format.lean`): the formatter works on the token stream of
  the ordinary lexer and recovers comments from the gaps between tokens (no second
  lexer). Indentation comes from the brackets alone (2 per open bracket, several opened
  on one line count once; a `{` on the line that closes a wrapped parameter list indents
  from the declaration's line) plus 2 for a continuation line (after a binary operator,
  `=`, `->`, `:`, `else`, an `if`/`for`/`while` header; before `.`, `?.`, `?:`, `&&`,
  `||`, `requires`, `ensures`, `decreases`). Line breaks are the author's: `fmt` never
  joins lines, and does not split `a; b` (both are a later refinement). A line over 100
  columns is split after its first top-level `=`, else after an operator of the lowest
  precedence on it, when both parts then fit; else at the commas of its widest bracket
  group (one argument per line, the closing bracket on its own line); the parts are
  then formatted as lines of their own. A trailing comment keeps its column (moved right
  if the code grew). `fmt` checks its own output: the same tokens, new line breaks only
  inside `(`/`[` or after an operator, none removed; otherwise it fails instead of
  printing, so it cannot change a program. The "Core hash" is tested as equality of the
  Lean model (the text proof keys hash, SPEC-v1 §11.4), since `trust`'s Core hash (§6.4)
  has not landed. Files that do not lex (one error test) are listed in
  `tests/fmt/unlexable.txt` and skipped.
- The whole repository is formatted in one commit once `fmt` lands; afterwards
  `tests/run.sh` runs `clever fmt --check` on every `.clvr`.

### 7.6 `clever lsp`

Language Server Protocol over stdio, implemented with Lean's `Lean.Data.Lsp`/`Lean.Json`
(no new dependency): `initialize`; `textDocument/didOpen|didChange|didClose` →
`publishDiagnostics` (parse, Elab, Ownership, effect errors with ranges); `hover` (the
Core type of the expression at the position; for a function, its signature, contracts,
effect set and the status of each law from the last `clever prove` manifest);
`definition` (the declaration site, across files after `packages`); `documentSymbol`.
Elab records a position index (`Clever/Core/Index.lean`: ranges → type, definition) behind
a flag, at no cost when off. Tested by a scripted LSP session (`tests/lsp/`, JSON
transcripts; the transcripts are Clever's own output, so they are regression goldens,
with the diagnostics' positions and types checked by hand when first recorded).

As built (S5, `Clever/Lsp/Server.lean`): full document sync; diagnostics are the
compiler's first error (it stops at the first), on the range of the token it names
(*superseded*: the server now publishes every error the lexer, the parser and Elab find,
since they recover, §7.10, or else the first error of the later checks);
hover on a name gives its Core type (locals and parameters as `val x: T`, constants), on a
function (call or declaration name) the signature, the source lines of its contract
clauses, the inferred effect set and, for each law that calls it and each of its `ensures`
laws, the status in `F.proofs.json` (or "no manifest"); on any other expression start the
Core type of the expression; definition goes to the declaration's first token, also in
another file of a package build (§8.1); symbols are the top-level declarations. The index records
expression types, name uses and binding positions (`Core.Index`); it is off unless
`Driver.frontendWith src true` asks.

As built (`vscode`, `Clever/Lsp/Server.lean`, `editors/vscode/`): the index also records
each binding of a source name (`what = "decl"`: parameter, `val`, `var`, loop variable,
with its type and `kind`), the kind of each local use, and the root of each assignment
target. On that the server adds `textDocument/formatting` (`Fmt.format`, one whole-document
edit; a text that does not lex is a `RequestFailed` error); `semanticTokens/full` (legend
`namespace type struct enum interface typeParameter parameter variable property enumMember
function method law`, modifiers `declaration readonly mutable defaultLibrary`): names the
index resolves by what they are (a `var` or `&mut` parameter is `mutable`, a `val`, loop
variable or constant `readonly`, a call recorded at its receiver is the method name after
the `.`), declarations from the AST, the rest by spelling (declared and built-in type names,
`E.V` variants, `.f` properties, `.m(` methods); `completion`: locals bound earlier in the
enclosing declaration, top-level names, built-in types and keywords, after `x.` the fields
and methods of `x`'s type (generated `Map`/`Set` methods included), after `X.` an instance's
members or an enum's variants; `signatureHelp`: the function, method, instance member or
record constructor whose `(` encloses the cursor, with the active parameter; `references`,
`prepareRename` and `rename` within the file: locals, parameters, constants and functions
through the index, types, enums, traits, modules, instances and laws declared in the file by
spelling; fields are not supported. Completion and signature help use the last version of
the document that elaborated, so they work while the text being typed does not compile.
Rename needs a compiling file (a fresh index), refuses a name that is not an identifier, a
top-level name already taken, a name bound in a declaration where the renamed name occurs,
and a top-level name of a package file (the build's other files are not edited).
Diagnostics: every error the lexer, the parser or Elab found (§7.10), each on the range of
the token it names, or the front end's warnings (SPEC-v1 §12.1, such as a `val` shadowing a
`var`). After `x.` on an integer, completion lists its conversions (`toT` where every value
fits, `checkedT`, `truncT`), on a `Bool` its `toUN`. A `.clvs` script (§7.1) is analysed as
`clever script` elaborates it (`Script.elaborate`: its top-level statements in an implicit
`main`), so hover, diagnostics and completion work in scripts too (not exact yet: in the
top-level statements completion also offers the locals of the declaration above them, as
the enclosing declaration is found by line). Tested by a
second transcript (`tests/lsp/features.json`, checked by hand when recorded). The VS Code
extension (`editors/vscode`, a TextMate grammar generated from the lexer's word lists and
checked against `Clever/Syntax` by its tests, snippets, commands for `run`, `test`, `prove`,
`trust`, `fmt` and `c`) is the client; `tests/run.sh` runs its grammar tests when `node` is
installed.

### 7.7 Law-quality tools

`clever laws F.clvr` (mutation testing already exists as `clever spec-mutate`):

- `--vacuity`: for a law of the form `H → C`, `!H || C`, or `A || B` where the
  disjuncts guard a precondition, searches for an input making the guard false (random,
  edge grid, and `bv_decide` for scalar-only laws); a law whose guard is never false
  (always vacuous) or never true is reported.
- `--cex`: counterexample search: SPEC-v1 `clever test`, plus `bv_decide` on scalar-only
  laws over the Lean model, printing the model's counterexample as Clever values.
- `--explain`: a deterministic plain-language rendering of each law from its AST
  ("for all a, b of type U64: if a < P and b < P, then add(a, b) as a 128-bit number equals
  (a + b) mod P"). Template-based, no language model; golden-tested (regression goldens,
  not oracles).
- As built (S6, `Clever/Tools/Laws.lean`): `--explain` renders `G1 || .. || Gk || C` as
  "if not G1 and .., then C" with negated comparisons turned around, and a comparison of
  widened terms as "x equals y (as 128-bit numbers)"; `--vacuity` evaluates the guard
  `G1 || .. || Gk` in the reference interpreter on `clever test`'s edge grid and random
  inputs and reports a guard that is never false as vacuous (exit 4); `--cex` is
  `clever test`'s search (exit 4 on a counterexample). The bit-blasting halves (stream
  `lang-proofs`, 2026-11-12; `bv` lines after the tested ones): for every law and `ensures`
  clause in the kernel fragment (§9.7), the claim (`--cex`) or the guard (`--vacuity`) is
  bit-blasted exactly as `proof by bv` does it (Lean's verified `BVLogicalExpr` bit-blaster
  on the kernel's translation of the same Core, rather than `bv_decide` on the Lean model,
  which would trust Lean's native code) and given to CaDiCaL. A satisfying assignment is read
  back through the bit-blaster's labelling of input bits as Clever values and **checked by
  evaluating the kernel term there** (`den`), so a reported counterexample is one (`bv FAIL law
  needle: the claim is false at x = ..`, or `traps at`); an unsatisfiable answer comes with
  its LRAT refutation, which the Clever kernel checks, so "no counterexample", "the guard is
  true on every input" (`bv VACUOUS`, exit 4) and "the guard is never true" are proofs, not
  samples. `--bv-timeout N` bounds each solver call (10 s); a law outside the fragment says
  why (`not decided (not in the kernel fragment: ..)`). Tests: `tests/laws/bv.clvr` (a law false
  at one 64-bit input behind a multiplication, a guard true at one input, a guard never true,
  a trapping claim, a signed law outside the fragment) and the goldens of `tests/laws/`.

### 7.8 Required tests and stages

Tests: scripts with top-level code, implicit shares (and their promotion), `--test` on
laws over heap types, the Poseidon2 constants by comptime (byte-identical output),
`generate` with a stale `.gen.clvr` (build fails), `fmt` idempotence and hash invariance on
every file in the repository, LSP transcripts, `laws --vacuity/--cex/--explain` golden
files. Files: `Clever/Script/*.lean`, `Clever/Comptime.lean`, `Clever/Macro.lean`,
`Clever/Fmt/*.lean`, `Clever/Lsp/*.lean`, `Clever/Tools/Laws.lean`, `tests/{script,fmt,
lsp,laws}/`.

| Stage | Content |
|---|---|
| S1 | `clever fmt` (needs a trivia-keeping lexer; lands early to reduce later churn) |
| S2 | comptime, delete `gen_poseidon2_consts.py` |
| S3 | `.clvs`, relaxed ownership, `--test`, `promote` |
| S4 | macros and `.gen.clvr` |
| S5 | `clever lsp` |
| S6 | law-quality tools |

### 7.10 Diagnostics: several errors per file

As built (stream `diagnostics`, 2026-11-13). A program with several errors reports all of
them, not only the first, from the three stages that recover; each later pass (ownership,
moves, effects, secrecy, Mono, ...) still stops at its first error and runs only on a
program those three accepted.

- **Lexer**: after a malformed literal the rest of its line is skipped (the rest of the
  word for a number), after an unexpected character that character; an unterminated block
  comment ends the file. If any lexical error was found the parser does not run.
- **Parser**: an error in a statement skips to the end of that statement (the first newline
  or `;` outside brackets after the error, or the `}` closing the block, which the block
  then reads); an error elsewhere in a declaration skips to the next line that starts at or
  left of the declaration's column with a declaration keyword. If any syntax error was found,
  Elab does not run (no type errors from a half-parsed program).
- **Elab**: each declaration (records and enums, constants, functions, laws, and the
  duplicate-name checks) is elaborated on its own; an error in one does not stop the
  others. Inside a body, an error in a statement drops that statement and Elab goes on with
  the next. The names the dropped statement binds are **poisoned**: a later use of one
  drops the statement using it without a message, so `val y = x + missing` reports
  `missing` once and not every later use of `y`. The block's final expression is still
  elaborated, and "missing final expression or `return`" is not reported for a block that had
  an error. The whole-program steps after the declarations (impl signatures, recursion,
  `@limits`, Mono) run only when there was no error.

The errors of one stage travel as one `Except String` message joined by U+001E
(`Diag.join`, `Clever/Syntax/Token.lean`); `Driver.formatError` and the language server
split them (`Diag.forDisplay`): sorted by position, only the first at each position (a
derived instance and its declaration may find the same fault), at most 25 shown and then
`FILE: N more errors not shown`. `clever check` prints one `FILE:L:C: message` line per
error; `clever lsp` publishes each with the range of the token it names (§7.6). Tests:
`tests/cases/err_multi_{lex,parse,elab,cap}.clvr`, whose `.err` lists every expected error
in order with `# errors: N`, the exact count (no cascade; `tools/difftest.py`), and the
LSP transcripts (`tests/lsp/broken.clvr` has two errors). Every existing `err_*` case still
reports the error it reported before (checked against the previous compiler's output when
this landed: 485 cases, none lost; 3 now report a second, real error).

**Help lines.** A message may end in a line `  help: ...` with a suggested fix (the message's
position and first line are unchanged, so a `.err` substring still matches; the language
server sends both lines). The common errors that have one:

| Error | Help |
|---|---|
| unknown name, function, type, method; record without the field; enum without the variant; call with a named argument that is not a parameter | `did you mean `x`?`: the closest name in scope (locals, constants, functions, records, enums, traits, built-in types, the built-in scalar methods and conversions, extension functions, the fields, the variants, the parameters): equal ignoring case, or within an edit distance (adjacent transpositions count one) of a third of the name's length; never for names of one or two characters |
| unknown function or type that a library package declares (`lib/*/clever.toml`, next to the compiler's checkout or in the working directory) | `package `crypto` declares `sha256` (src/hash/sha256.clvr): `import crypto.hash.{sha256}``, with the package in `[deps]`: the package's files are searched recursively (its `src/` modules, §8.10, in sorted order) and the import names the declaring module (`import P.x` for the root module) (`Driver.withImportHelp`, added by `clever check` and the other commands that report through `Main.reportError`) |
| unknown function `switch`/`match`, `println`/`print`, `assert`, `sizeof`; unknown type `int`, `usize`, `bool`, `string`, `void`, .. | the Clever construct (`when`, the `io` capability, contracts, `U64`, `Bool`, `String`/`Bytes`, `Unit`) |
| type mismatch between integer types | `.toT()` when every value fits, else `.checkedT()` / `.truncT()` |
| type mismatch: `Bool` expected, an integer found | a comparison |
| integer literal does not fit | the smallest unsigned type that holds it |
| field `length`/`size`/`count` of a `String`, `Buf`, slice | `.len` (a field) |
| missing argument(s), too many arguments | the parameter list |
| syntax: `fn`/`func`/`def`, `struct`/`class`/`interface`, `let x`, `-> T` after the parameters, `x++`, `e as T`, `c ? a : b`, `*p`, a `}` that closes nothing | `fun`, `data`/`enum`/`trait`, `val`/`var`, `: T`, `x += 1`, the conversions, `if (c) a else b`, the name itself, the braces |

Tests: `tests/cases/err_help_{names,syntax,import}.clvr` (every help line, with the exact
error count).

### 7.9 Status (stream `script`, 2026-11-11)

Built (each on interp, C, wasm-c and the Lean model where it produces code; wasm-direct
passes what it supports): **S1** `clever fmt` and the formatted repository (§7.5, checked by
`tests/fmt/run.sh` in `tests/run.sh`); **S2** comptime, with the Poseidon2 round constants
computed by `examples/poseidon2_rc.clvr` and `tools/gen_poseidon2_consts.py` deleted (§7.3);
**S3** `.clvs` scripts, `clever script [--test | --native]` and `clever promote` (§7.1); **S4** macros
with checked-in `F.gen.clvr` (§7.4); **S5** `clever lsp` (§7.6); **S6** `clever laws
--explain/--vacuity/--cex` (§7.7). Each subsection's "As built" paragraph records the
details and deviations.

Not built:

- The cache of compiled Flow for interpreted runs (needs §6.5;
  `--native` caches its binary by a hash of its C text), and `--native` results other than
  scalars and `Unit`.
- User-written generators (`@derive(Arbitrary)` and `Map`/`Set` generators are built, §7.2).
  Built (stream `lang-data`, 2026-11-12):
  law parameters of heap types (`Bytes`, `Buf<T>` of scalars, `String`, records and enums
  holding them, recursive enums) elaborate and are generated by the law tools
  (`Tools/Gen.lean`): buffers of length 0..16, one time in four 0..64, with the empty, the
  one-element and the 64-element buffer as edge candidates, shrunk by halving their length;
  strings valid UTF-8 of 0..16 scalar values (one- to four-byte sequences), shrunk as wholes;
  recursive enums 0..6 deep. The reference interpreter takes a by-value aggregate holding
  heap values from the host (`Interp.encodeH`: a block per buffer, a cell per boxed field), and
  checks that every block is released (a leak or double free is an error, not a pass); a
  borrowed one is not taken yet. A law whose parameters mention `String` keeps the types
  before erasure (`Law.hostParams`) for generation. `tests/tools/run.sh heap` (a `tests/run.sh`
  section): true laws pass and false ones are found, with counterexamples, over each kind.
- `String` results for macros (a macro returns `Bytes` until bytes B3), macros and scripts in
  package builds, and `private comptime fun` (the package pass reads `private` only before
  `fun`/`const`/..; `examples/poseidon2_rc.clvr` uses distinct public names instead).
- `fmt` joining lines and splitting `a; b` (it keeps the author's line breaks).

---

## 8. packages

Owner: `packages`.

### 8.1 Files, packages, imports, opacity

- A **package** is a directory with `clever.toml`; each `.clvr` file starts with
  `package a.b` (matching its directory). `import a.b.name`, `import a.b.{x, y}`,
  `import a.b.*` (a name visible from two wildcard imports is an error where used).
- Visibility: declarations are public by default (Kotlin); `private` restricts to the
  file, `internal` to the package.
- **Modules** (2026-12, §8.10): a package may keep its sources in `src/`, one module per
  directory (`src/net/tls/` is module `net.tls`); `import pkg.net.tls.{x}`,
  `import self.net.{x}`, `import a.{x as y}` and `public import` (re-exports).
- **Private fields** (2026-11-17, stream `std-alloc-hashmap`): `data R(private val f: T, ..)`.
  Only code written in the file that declares `R` names `f` (reads it, borrows it, writes
  `r.f[i]`, `r.f.push(..)`), and only that code builds, copies (`copy`) or destructures an
  `R` with a private field, so every `R` value comes from that file's functions and an
  invariant those functions keep holds for every value (no other file can break it).
  Resolution records the declaring file's lines on the field (`FieldDecl.privLines`); Elab
  checks each field access, construction, `copy` and destructuring against the position of
  the code (`Elab.checkPrivate`); the error names the field and the record. A source of one
  file has no other file, so the modifier changes nothing there. Generic records, derived
  code (written at the declaration) and every target are unaffected: the check is in the
  front end only. `tests/cases/err_hashmap_private`, `err_private_field_build`.
- **Opacity** (DESIGN §10): across packages, a function's body is opaque to **proofs**:
  laws in another package see its signature, contracts and laws, not its definition, unless
  the function is declared `transparent fun`. `@[irreducible]` would not enforce this
  (proof text can still `unfold`, `delta`, `simp [f]`, `unseal` or use
  `with_unfolding_all`), so the Lean model emits each package as a Lean **module** (the
  module system of Lean v4.34: a file starting with `module`), in which a definition's
  body is not exported to importing modules unless marked `@[expose]`; `transparent fun`
  is emitted with `@[expose]`. Proof text in another package then cannot unfold the body
  by any tactic, because the importing module does not have it. PK2 first verifies this
  on the toolchain with a test that tries each of the tactics above; if any of them
  succeeds, the fallback is that `tools/proof_audit.lean` rejects proof text that
  unfolds a cross-package name, and §15 records the outcome. Code generation is
  unaffected (inlining still happens).
- `lib/std` becomes package `std`, imported implicitly (`std.prelude.*`); until this stage
  lands, wave-1 streams use the prelude concatenation (as the `@hw` prelude works today).
- **Existing textual imports.** The 10 uses of `import "file.clvr"` on `main` are migrated
  to package imports in PK1's commit; afterwards the textual form is an error naming the
  package import to write. `clever expand F` (which inlines textual imports today) then
  prints the package-expanded program, and the desugared view is `clever expand --sugar`
  (§0.3 rule 5).

### 8.2 Manifest

```toml
[package]
name = "ledger.balances"
[deps]
std   = { hash = "sha256:…" }                       # the content hash pins it
codec = { path = "../codec", hash = "sha256:…" }
[link]                                               # foreign inputs, never discovered
objects = ["c/blake2b.c"]
[build]
limits = { heap = "64 MiB", stack = "1 MiB" }
budget = { code = "200 KiB" }
consensus = true
```

### 8.3 Content-addressed, per-definition dependencies

A dependency is resolved to a store entry `~/.clever/store/sha256-<hash>` (the package's
sources). What a program depends on is the set of **definition hashes** (§6.4) it uses,
transitively; `clever.lock` records them. An update of a dependency that changes none of
the used definitions' hashes (code or spec), the impls Mono resolves for them, or the
proof statuses their callers' facts rely on (the dependency lists of §6.5) is a no-op for
the build and the review.

### 8.4 The lockfile records the trust surface

For each dependency, `clever.lock` records the hashes above and its **trust surface**:
every `extern` (symbol, signature, `models`/`ensures` text hash), every `cap class` and
its model, every `unsafe` block (§11.4, by hash), every primitive family and hardware
intrinsic used, every law with its status (claimed / tested / assumed; a proof clause is `claimed`, checked
by `clever prove`, not by the lock, §8.9) and the axioms it
uses, the capabilities requested by its exports, use of comptime/macros, floats and
`FastF32`. `clever build` computes the surface and **fails if it differs from the lock**,
printing the difference (e.g. `codec: new extern ext_foo_version_1`, `std.map: law
get_set changed from claimed to tested`). `clever lock --accept` records the new surface;
it is the only command that writes the lock.

A public declaration of a module (§8.10) is named in the lock by its **public path**, the
module nearest the package's root that offers it (`mlib::fetch` for `mlib::/net::fetch`
re-exported by `mlib`); names inside signatures likewise. Moving it between modules behind
the same re-export changes no lock. A definition that keeps its kind, code, spec and
signature under another name is reported as moved (`mlib: definition mlib::/net::scale
moved to mlib::/net/v2::scale (the same code, spec and signature)`), not as a new definition
and a removed one. Keys of flat packages and of root modules are their names as before.

### 8.5 Hermetic builds, no install scripts

- A build reads only the package directory, the store and the toolchain; no network, no
  clock, no environment variables except `CLEVER_CC`, `CLEVER_CACHE` and `PATH`, whose
  toolchain identities (version string and binary hash) are recorded in the lock; a
  different toolchain is a lock change.
- Outputs are reproducible: two builds in different directories are byte-identical (test).
- There are no build hooks of any kind. Foreign C listed under `[link]` is compiled by the
  build with fixed flags. `comptime` and macros have zero capabilities (§7.3).
- `clever fetch` is the only networked command: it downloads by hash (path, git commit or
  tarball URL with hash) into the store and verifies the hash.

### 8.6 Semantic update review

`clever update <dep> --review` (as built: `clever update DEP --to PATH [--dir DIR] --review`,
§8.9; there is no registry to fetch from) fetches the new version and prints, for every used
definition whose hash changed: the signature diff, the law and contract statement diffs
(added, removed, changed), status changes, and the trust-surface diff; it re-runs
`clever prove` on the dependency's laws (the laws are re-proven, not trusted from the
publisher) and reports the result. The lock changes only on `--accept`.

### 8.7 Namespaces and transparency log (specified; built when a registry exists)

Published package names are `<key fingerprint>/<name>`; publishing appends
`(name, version, hash, signature)` to an append-only transparency log (a Merkle log in the
style of Certificate Transparency); `clever fetch` of a published name verifies the
signature and an inclusion proof. No registry exists, so this is not built in v3 (§14).

### 8.8 Required tests and stages

`tests/packages/`: a multi-package workspace with imports of every form, visibility errors,
an opaque function a law cannot unfold and a `transparent` one it can; the lock blocking a
build on each kind of surface change (one fixture per kind) and `--accept`; hermeticity
(network disabled, different directory, byte-identical outputs); update review golden
output. Files: `Clever/Pkg/*.lean`, `Clever/Cli/Pkg.lean`.

| Stage | Content |
|---|---|
| PK1 | packages, imports, visibility (replaces the prelude concatenation) |
| PK2 | opacity in the Lean model |
| PK3 | store, `fetch`, lockfile with hashes (needs trust T4) |
| PK4 | trust surface in the lock; build blocking; `--accept` |
| PK5 | hermetic build checks; update review |

### 8.9 Status (stream `packages`)

Built (interp, C, wasm-c and the Lean model all compile package programs; wasm-direct too):
PK1, PK3 with an interim hash, PK4, PK5, PK2's feasibility test and opacity by sealing
in a one-file model. Not built: PK2's emission of packages as Lean modules (below), the implicit import of `std` (it is listed in
`[deps]` and imported like any package), tarball `url`
sources, the `[build]` limits and budget of the manifest (parsed, not applied).

- **Files** (PK1). `Clever/Syntax/Parse/Packages.lean` (the `package`/`import` header and
  the `private`/`internal`/`transparent` modifiers, a token pass before the shared parser),
  `Clever/Pkg/Manifest.lean` (the TOML subset of §8.2; unknown keys are errors),
  `Clever/Pkg/Load.lean` (IO: manifests, dependencies, the store), `Clever/Pkg/Resolve.lean`
  (pure: names, visibility, what a program contains), `Clever/Pkg/Lock.lean` and
  `Clever/Cli/Pkg.lean` (`build`, `lock`, `fetch`, `update`).
- **Which package a file is in.** A file starting with `package a.b` is in the package of
  the `clever.toml` in its own directory, which must say `name = "a.b"`; every `.clvr` file of
  that directory is in it. A file without a header that has `import` lines is a single-file
  program whose imports name the dependencies of the nearest `clever.toml` above it (a
  *workspace manifest*: `[deps]` without `[package]`; `tests/clever.toml` is one). A file
  with neither is an ordinary single-file program, unchanged.
- **The program of a file** is that file's declarations and every declaration they reach,
  transitively, across the files of its package and its dependencies; an `impl` comes with
  its type (for a built-in type, with any kept declaration of its package), an extension
  function or operator with its receiver type. Only the entry file's `export`s are exports.
  Another file's laws are not part of it and its `ensures` proofs are dropped (the claims
  stay): proofs are checked where they are written, when that file is the entry. The
  exception (amendment, 2026-11-23): an `ensures` proof of another file of the entry's own
  package whose text names none of that package's declarations (`bv`, `linear`, `ring`, ..:
  renaming to `pkg::name` cannot break it) is kept, so `clever prove` of the entry proves it
  as `pkg::f.ensures.k` for this program and the entry's build can assume it with that
  manifest (`--use-proofs`). A manifest written with another file as the entry does not
  apply: its keys and `source_sha256` are of another program. The laws of
  an `impl` come with it, whoever declares it, because they say what a generic bound on its
  trait may assume; the proofs of another file's impl (derived or written) are dropped in the
  same way. `clever prove` lists such a law as `unproven`, not as `proven`: nothing in this run
  checked it, and a Lean proof here that uses it is FAILED (it rests on `sorryAx`). It is no
  failure of this file, so the exit code stays 0; `clever prove` of the declaring file decides
  it. When a type of the entry file derives `Eq` over a type of a sibling file or of `std`, that
  type's derived laws are proven here too, since the entry's need them; over a type of another
  package, whose definitions are sealed, the entry's derived `Eq` laws are stated and tested,
  not proven. `clever
  build` builds a whole package: every file is a root and every file's exports are exports.
- **Names.** The entry file keeps its source names, so single-file programs compile exactly
  as before. Every other declaration is `pkg::name` (`pkg::file::name` when `private`; a
  dotted package `a.b` is written `a/b`, because later passes read `.` as `X.d` or `E.V`),
  except externs, which keep their symbol. C prints `::` as `__`, the Lean model quotes the
  name, `clever run` renders a record or variant by its source name.
- **Resolution order** in a file: locals; the file's own declarations (a `private` one
  shadows the package's); the package's other files (public or `internal`); explicit
  imports; `.*` imports (a name public in two of them is an error where used). A public or
  `internal` name is declared once per package; `private` names are per file. Importing a
  name that the package also declares, importing the own package, and importing a package
  that is not in `[deps]` are errors.
- **Migration.** `lib/crypto` is package `crypto`, `examples` package `examples`; names that
  repeated across their files are `private` (SHA-2's `compressHw` is public as
  `sha256CompressHw` / `sha512CompressHw`, `poseidon2_lazy`'s `permuteFast` is
  `permuteLazy`); `lib/std` is package `std`, whose public declarations keep their source
  names in every program (they are the language's: `par reduce` looks up `Monoid`). The textual `import "file.clvr"` is an error naming the package import to
  write; `clever expand F` prints the entry file followed by every other file of its build
  after a `// ---- clever ...` marker line.
- **Store** (PK3). A package's content hash is SHA-256 over its `clever.toml`, `.clvr` files
  and `[link]` C files, sorted by relative path, each `path NUL size NUL bytes`; a `hash` in
  `[deps]` is checked against it, and a dependency with only a `hash` is read from
  `$CLEVER_CACHE/store/sha256-<hex>` (else `~/.clever/store`). `clever fetch` fills it from a
  `path` or from `git` + `rev`.
- **Interim definition hash** (until trust's §6.4 lands): SHA-256 of the definition's
  elaborated Core printed by `repr` without source positions or clause texts, references by
  name. Because the lock lists every used definition, a callee's change shows on its own
  line; switching to §6.4 changes the hash values, not the lock's shape.
- **The lock** (PK4) is line-based: `toolchain <tool> <identity>` (the compiler binary's
  hash; the C compiler's hash and version line when the build has `[link]` objects), then per
  dependency `def` (code hash, spec hash, signature), `requires`/`ensures` (text as written),
  `extern` (purity, `models`, signature), `cap` (model), `intrinsic` (`@hw` intrinsics,
  `mulHi`-style intrinsics and primitive families) and `law` (`claimed` when it has a proof
  clause, `tested` otherwise, and its statement), for what the package uses. The lock is a
  pure function of the sources and does not run the prover, so it never records `proven`: a
  proof clause is a claim until `clever prove` checks it, and `clever update --review`
  re-proves a new version's laws (refusing `--accept` when one fails). The lemmas a
  dependency's proof script names are looked up in the files of the build. (As built at v0.2.3:
  float operations are recorded as the `intrinsic prim.float` family and `unsafe` blocks have
  their own entries; comptime and macros are not in the lock yet.) `clever build` prints one line
  per difference (`dep: new extern ext_foo_version_1`, `dep: law dep::scale_zero changed from
  claimed to tested`) and fails; a change to an unused definition is no difference.
- **Hermetic** (PK5): the build reads `CLEVER_CC`, `CLEVER_CACHE`, `HOME` (default store) and
  `PATH` only; `[link]` C is compiled in its package directory with fixed flags
  (`-O2 -std=c11 -ffreestanding -fno-ident -c`). Tested: the same workspace in two
  directories, without network and with different environments, gives byte-identical
  locks, C and objects.
- **Update review**: `clever update DEP --to PATH --review` prints the surface difference and
  re-proves the new version's laws with `clever prove`; `--accept` writes the lock and points
  `DEP` in `clever.toml` at `PATH` with its content hash.
- **Opacity** (PK2). Tested on Lean 4.34 (`tests/packages/opacity/check.sh`): from a module
  that imports (and `meta import`s, to `#eval`) a module, `rfl`, `decide`, `unfold`, `delta`,
  `simp [f]`, `f.eq_1`, `f.eq_def`, `with_unfolding_all` and `unseal` cannot see an
  unexposed body; `@[expose]` (for `transparent fun`) can; theorems proven inside the module
  are usable. `native_decide` succeeds (it runs compiled code) and stays `proven-native`.
  A non-module importer sees bodies, so the importing model must be a module too.
  **Built instead, for now: sealing in one file.** `clever lean` still writes one file, so
  in a package program's model every non-generic, non-recursive function of another package
  that is not `transparent fun` is *sealed* (`Driver.sealPackages`, `LeanModel.sealFunc`):
  its body becomes `f.impl` and `f` is `Classical.choose (⟨f.impl, trivial⟩ : ∃ _g, True)`
  with `@[implemented_by f.impl]`. The kernel has no definition of `f` to unfold, so no
  tactic sees the body (`native_decide` included: `f` is noncomputable), while `#eval` and
  `#guard` run `f.impl`, so the lean target still computes what the program computes.
  The methods of an impl belong to the package of the impl, not to that of its trait or its
  head: the root package's `impl geom::Area for Mine` is not sealed, and the lock lists an
  impl's methods and laws under the dependency that declares the impl.
  Tested by `tests/packages/opacity/app` (a law needing geom's `area` fails; one using the
  `transparent` `double`, and one using the package's own function, are proven). Limits of
  sealing: the other package's contracts are not usable either (their proofs are checked
  in their own package, and here they stay unproved); generic functions, their instances
  and recursive functions are not sealed. **Not built:** the module emission that removes
  those limits: one Lean module per package of the build, with dotted Lean names
  (`geom.area`, so a package's proof text resolves inside its namespace), its laws and
  `ensures` proofs kept and checked there; the entry model a module that imports them; the
  lean target of `tools/difftest.py` and `clever prove` compiling the dependency modules
  first.

---

### 8.10 Modules

2026-12, stream `modules` (`Clever/Pkg/Load.lean`, `Resolve.lean`, `Lock.lean`,
`Cli/Pkg.lean`; `tests/packages/run.sh` section 9).

- **Layouts.** A package is *flat* (its `.clvr`/`.clv` files beside `clever.toml`, all in
  the root module, as before) or keeps its sources in **`src/`**: `src/` is the root module
  and every directory below it is a module, named by its path (`src/net/tls/` is
  `net.tls`). All files of one directory share one namespace. A package has one layout:
  source files both beside `clever.toml` and below `src/` are an error naming the stray
  file. Module directory names are `[a-z][a-z0-9_]*`; a directory with another name may hold
  other files, never a source file. Symbolic links (to directories or to source files) are
  errors; a directory with its own `clever.toml` is another package. The default binary is
  `src/main.clvr` (then `src/main.clv`). A file outside `src/` (`tests/t.clvr`) whose
  `clever.toml` is above it is an entry of the package.
- **Imports.** `import P.M.{x, y}`, `import P.M.*` and `import P.M.x`, where `P` is a
  dependency (or the file's own package, or `self`) and `M` a module path. The path is split
  where a package ends; a path that could be split two ways (a dotted package name that is
  also a module path) is an error. `import P.M` without `.{..}` or `.*` is an error saying
  `M` is a module. `x as y` renames one name for this file. Qualified uses (`tls.connect`)
  do not exist: `as` resolves every clash.
- **Lookup** of a name in a file: the file's own declarations; its module's non-private
  ones; explicit imports; wildcard imports (a name two wildcards offer is an error where
  used). A name of a sibling module needs an import; the error names the module.
- **Visibility.** Public (the default), `internal` (every module of the package), `private`
  (the file). A public or internal name is declared once per module.
- **Re-exports.** `public import P.M.{x}` / `public import P.M.*` in a file of module `S`:
  whoever imports `S` sees those names. Only public declarations are re-exported. A
  module's own declaration wins over its wildcard re-exports; two re-exports that offer
  different declarations under one name (two wildcards, or by name in two files) are an
  error where the name is used, never decided by file order.
- **Names.** A module's declarations are `pkg::/net/tls::x` (private: `pkg::/net/tls::file::x`);
  a flat package's and the root module's are as before (`pkg::x`), so their content hashes,
  locks and proofs do not change. An `export fun` is a symbol of the program, one per
  package: two modules exporting one name, or a module exporting a name the root module
  declares, are errors. C units are split per module.
- **Content hash** of a `src/` package: `clever.toml`, every source file below `src/` and
  the `[link]` objects, by relative path (`path NUL size NUL bytes`, sorted).
- **Budgets** (`caps = [..]` of a dependency `k`): `k`'s budget covers its own functions,
  every function of another package that `k` re-exports with its generic instances
  (`f<Net>`), the methods and trait impls of a type `k` re-exports (`T$m`), and the methods
  of any type of a package `k` re-exports from (a value of the type can come from a
  re-exported function). A function taking a record that holds a capability (`data
  Env(val clk: Clock)`, transitively) uses that capability.
- **Isolation** (two versions of one package): a `public import` of an isolated version's
  type is a public-API clash like a signature that mentions it.
- **Proofs.** `clever prove DIR` and `clever test DIR` take each source file of the package
  that states a law (or a test) as the entry, so every module's laws are proven (and
  tested). Lean modules per package module are later (§8.9).
- **Labels.** Receipts, `clever gate` and `declassify.expect` name a module's file by its
  module path (`net/util.clvr`, `mlib/net/util.clvr` for a dependency); a flat package's
  labels are as before. The expectation of an entry below `src/` is the package's `tests/`.

### 8.11 In-source tests

2026-12 (`Clever/Syntax/Tests.lean`, `Clever/Tools/Test.lean`; `tests/tools/run.py`
section `insource`).

```
test "clamp keeps small values" {
  checkEq(clamp(7u64), 7u64)
  check(clamp(500u64) <= 100u64)
  checkTrap("overflow", add(0xFFFFFFFFFFFFFFFFu64, 1u64))
}
test "round trip" (x: U64) { checkEq(decode(encode(x)), x) }
```

- `test "name" [(params)] { body }` is a top-level declaration (`test` is contextual: only
  followed by a string literal). It sees what its file sees, `private` names included.
- Checks, as statements of a test body: `check(c)`, `checkEq(got, want)`, `checkNe(a, b)`,
  `checkTrap(e)` / `checkTrap("reason", e)` (a statement of the test's own block: `e` must
  trap, with a reason containing `reason`). A program's own function named like a check is
  a call.
- A failure prints the check's position and both values (`got 10`, `want 11`, or the
  operands of a comparison in `check`), rendered by the interpreter: no `Show` or `String`
  is needed, so tests work for records, arrays and `Secret` values. With parameters a test
  runs on generated inputs like a law and prints the failing input; a capability is stated
  by its model, as in a law (§4.6).
- Secrets: a test body is checked like a law's claim (lenient): it compares `Secret` values
  without `declassify`, and nothing of it reaches `clever secrets` or the gate.
- Tests are in no build, no lock, no Lean model and not in `clever gate`'s law count; laws
  stay the specification. `clever check` does not check test bodies; `clever test` does.
- `clever test [F | DIR] [--all]` runs the tests, then the laws and `ensures` of each file
  (each source file of the package for `DIR`). A law the manifest beside the file
  (`F.proofs.json`) lists as proven for exactly this source is skipped (`proven law L
  (skipped)`); `--all` runs it.
- `clever spec-mutate` uses the tests too: a mutant no law kills but a test does is
  *killed by a test only*, reported apart from the laws' kills.

## 9. kernel: Gate 1

Owner: `kernel`. This section fixes the **interface and the staging** only. The calculus
(the terms, typing rules and their metatheory) is decided by the Gate 0 stream, running in
parallel, in `docs/spec/GATE0.md`; wherever Gate 0 decides, this section is parametric and says
so. Lean stays the metatheory root permanently (DESIGN §2.2): the consistency of the
calculus and the soundness of the kernel's checking function are Lean theorems.

### 9.1 Goal

Laws are proven **in Clever** (`proof by` in a Clever proof language) and checked by
Clever's own small kernel, rechecking the output of a fast checker, instead of being
exported to Lean as today. The definitions checked are the elaborated Core of the code
that ships (§6.4 hashes identify them), not a copy.

### 9.2 Interface (parametric in Gate 0)

```lean
-- Clever/Kernel/Calculus.lean
class Calculus where
  Term    : Type
  Ctx     : Type
  empty   : Ctx
  falseTy : Term                                     -- the empty type (Gate 0)
  Axioms  : Ctx → Prop                               -- ctx holds only allowed axioms (§9.4)
  Typing  : Ctx → Term → Term → Prop                 -- the declarative rules (Gate 0)
  infer   : Ctx → Term → Except KErr Term            -- the kernel (executable)
  defEq   : Ctx → Term → Term → Bool

class LawfulCalculus extends Calculus where
  sound      : ∀ Γ t T, infer Γ t = .ok T → Typing Γ t T          -- proven in Lean
  consistent : ∀ Γ, Axioms Γ → ¬ ∃ t, Typing Γ t falseTy           -- proven (Gate 0)

-- Clever/Kernel/FromCore.lean
def fromCore [Calculus] : Core.Program → Except String (List (Name × Term × Term))
```

The split matters: K0's `infer` calls Lean's kernel externally, so neither `sound` nor
`consistent` can be proven for it without `sorry`. K0 is therefore a `Calculus` instance
only, with status `trusted (Lean kernel)`; only a calculus that is a `LawfulCalculus`
instance yields the status `proven (clever kernel)`. Consistency is stated for every
context made only of allowed axioms (`Axioms`: Gate 0's choice, function extensionality,
and the guarded `extern.*` axioms of §4.7 if any), not only the empty one.

Gate 0 decides, and this section takes as parameters: the universe structure (DESIGN §1.1:
`Type : Type` guarded by a live/dead wall, or a hierarchy); whether the logic is affine;
the recursion principle (eliminators, structural recursion with a guard checker, or
well-founded recursion) that `fromCore` targets for §3.7; the equality and its
definitional rules; the fragment-boundary and state-passing rules (§4.2, §4.6); and
whether acceleration agreement (§9.5) is stated per type or per operation (DESIGN §14).

### 9.3 Staging

| Stage | Content | Depends on |
|---|---|---|
| K0 | `Calculus`/`LawfulCalculus` interface; a `Calculus` (not lawful) instance that *is* today's route (Lean export: `infer` calls Lean's kernel on the emitted model), so `clever prove` goes through the interface with no behaviour change | — (wave 2) |
| K1 | `fromCore` for the logic fragment of v0–v3 Core to Gate 0's terms; the kernel type-checks every definition of `lib/` and `examples/` | GATE0.md |
| K2 | Clever proof terms and a small tactic layer producing them (`intro`, `exact`, `cases`, `induction`, `rewrite`, `simp` with a fixed lemma set, `decide`, `bv` = certificate-checked bit-blasting where feasible); `proof by` text is Clever unless it starts with `lean:`, which keeps the export route | K1 |
| K3 | fast checker (optimised, not proven, in Lean) whose results the small kernel rechecks; **Gate 1 measurement**: within ~3x of Bend's checker on comparable input (the corpus is `lib/` and `examples/`, ≥ 10,000 definitions; Bend's 12,800-definition figure is the reference point, re-measured on the host in the same session where Bend is available) | K2 |
| K4 | `clever prove` defaults to the Clever kernel; Lean export kept as a cross-check (`--via lean`) | K3 |

Gate 1's kill criterion (ROADMAP) applies to K3: not within ~10x means stop and
investigate before more surface language.

### 9.4 Axioms and algebra

Allowed axioms: Gate 0's choice, plus function extensionality (DESIGN §10) where the
calculus does not derive it. Canonical structures for algebra are provided by `poly`
traits: a trait with laws (`Monoid`, `CommMonoid`, `Field`) and its unique impl per type
(coherence, §3.4) is the canonical structure; the kernel sees it as a record of operations
and proofs.

### 9.5 Define, accelerate, represent

The kernel evaluator accelerates binary `Nat`, the machine-integer bitvectors and `Bytes`
(`List U8` as an array) with an **agreement proof in Lean** per accelerated operation
(or per type, as Gate 0 decides): `evalAccel t = evalRef t`. The consistency proof is
unchanged because the logic is unchanged (DESIGN §3). This is what makes curve-modulus
facts and `2^64` arithmetic checkable by evaluation.

### 9.6 Status and tests

New status word `proven (clever kernel)`, with the trusted base: Lean's kernel (for the
metatheory), the Clever kernel implementation (tested until `sound` is proven, then
proven), the accelerators' agreement proofs, and `fromCore` (the Core → Term translation;
for the word layer now **proven** against `CoreSem`, which is tested, §9.7; for data
**tested** and trusted: a wrong translation would prove laws about a different
definition, so it is differentially tested by evaluating translated terms against the
interpreter on every `lib/` and `examples/` function). Tests: every `lib/` law proven both ways
during K3–K4 (results must agree); planted false lemmas rejected; the Gate 1 benchmark
script `bench/compiler/bench_checker.py` with the same-session rule. Files: `Clever/Kernel/*.lean`,
`Clever/Proof/Tactic/*.lean`, `tests/kernel/`.

### 9.7 Status (stream `kernel`, 2026-11-11)

*`apps/kv` (2026-12-03, `ab788235`):* the key-value server this section cites left the
repository; it lives in the clever-redis repository as `legacy/kv`. Its mentions below are
historical, and totals that include it cannot be re-measured in this repository.

**Built** (interp, C, wasm-c and lean are untouched by the kernel: it checks laws, it does
not compile code; every program still runs on all four, and wasm-direct as before):

- **The interface** (§9.2), `Clever/Kernel/Calculus.lean`, exactly as written. Two instances:
  `Kernel.kernel : LawfulCalculus` (Clever's kernel) and `Kernel.leanRoute : Calculus` (K0,
  `Clever/Kernel/LeanRoute.lean`: the Lean export route as a calculus whose context is the
  audit's verdicts; not lawful). `clever prove`'s Lean path still calls Lean and the audit
  directly; it does not go through `leanRoute.infer`.
- **The calculus is Gate 0's semantic route, not BendTT** (deviation from GATE0.md "Kernel
  design for Gate 1", recorded in §15). Terms (`Clever/Kernel/Term.lean`) are first-order and
  intrinsically typed over `Bool` and `w`-bit words, with `ite`, short-circuit `&&`/`||`,
  `assert` (the one trap construct) and `seq`; `den` is the meaning (`none` = trap), a law
  is valid when its claim denotes `true` for every assignment. Machine words are values of
  the model (`BitVec w`), so no agreement lemma is needed for them (§9.5 holds trivially:
  the representation is the definition). The kernel admits **no axioms**
  (`Axioms Γ := Γ = []`); function extensionality is not needed by a first-order logic and
  is not admitted. `sound` (`infer_sound`) and `consistent` (`consistent_kernel`) are
  proved; `#print axioms` lists `propext`, `Classical.choice`, `Quot.sound` only
  (`tests/kernel/audit.lean`).
- **One rule, `bv`** (`Clever/Kernel/BV.lean`): the claim is translated to Lean's verified
  bit-blaster input, and the formula `(no trap & claim) == 0` must be refuted by an LRAT
  certificate that `Std.Tactic.BVDecide.Reflect.verifyBVExpr` accepts. The translation
  (`Blast.trans`) is one pass over the term that builds its value and its trap condition as
  word expressions (`BVExpr`; a Boolean is a 1-bit word), each carrying its meaning in its
  type, so there is no separate correctness proof: `(c̄ & a) | (~c̄ & b)` for a word-valued
  `if` (`c̄` the condition's bit repeated), the carry of `~a + b` for `a < b`, a conjunction of
  bits for `==`, the operands of `& | ^ +% *%` in one order. Equal expressions are one object
  in memory (`Blast.share`, a table of the expressions built so far, proved to return an equal
  one), because the bit-blaster's cache compares keys as trees unless they are the same
  object, and caches word expressions only: so the work is linear in the size of the term as
  a tree and the circuit in its size as a graph. (Until 2026-11-26 the translation lifted a
  word-valued `if` to the Boolean level by copying its continuation once per branch; a bit
  length by binary search or a decoder of an encoder, terms of 6,000 nodes, passed 4 GB.)
  `checkBV_sound` derives validity from Lean's own `unsat_of_verifyBVExpr_eq_true`. Trusted:
  Lean's kernel (for these proofs) and the Lean compiler and runtime that run the kernel
  inside `clever`.
- **The untrusted half** (`Clever/Proof/Tactic/BV.lean`): the same CNF in DIMACS, CaDiCaL
  (the solver Lean ships; `CLEVER_CADICAL` overrides) with `--lrat`, the certificate handed
  to the kernel. A timeout or a satisfying assignment fails the law; nothing the solver says
  is trusted. A claim whose circuit is estimated above 10,000,000 gates (`bvMaxGates`, about
  3.5 GB) is refused before it is bit-blasted.
- **`fromCore`** (`Clever/Kernel/FromCore.lean`), Core to kernel terms for the scalar
  fragment: `Bool` and `U8`..`U128`, every unsigned and Boolean operator with its trap,
  casts, `mulHi`/`mulWide`/`rotl`/`rotr`, `clz`/`ctz` (2026-11-26; an `if` per bit), `if`,
  blocks, `val`/`var`/assignment to locals,
  calls of non-recursive functions with by-value scalar parameters (unfolded; `requires`
  traps), `for` over literal bounds (unrolled, at most 64 iterations), `return` as the last
  statement. Terms above 100,000 nodes are refused. Signed integers, arrays, records,
  slices, enums, heap values, `while`, early `return`, recursion and externs are refused
  with `not in the kernel fragment: …`. It is **proven** (2026-11-15, stream `kernel-trust`,
  below: *The word translation, proven*) against `CoreSem`, and `CoreSem` is **trusted and
  tested**: `clever kernel diff` runs every translatable function of `lib/`, `examples/` and
  `tests/cases/` through `den`, through `CoreSem` and through the interpreter on 40 inputs
  each (edge values, then pseudo-random): 1,398 function translations, 55,920 calls, no
  mismatch, no call `CoreSem` leaves undescribed. `suspend` functions (the program
  fragment, which the Lean model leaves out as well) are refused: the interpreter runs them
  only as state machines, so `diff` could not test their translation.
- **Surface** (K2, part): `proof by bv` and `proof by bv(timeout = N)` (seconds, default 60)
  are Clever proofs; a text starting with `lean:` keeps the export route; anything else is a
  compile error naming both (`Driver.checkAstWith`, `Clever/Kernel/Script.lean`). Every
  existing Lean proof in the repository now starts with `lean:`. The Lean model states a
  Clever-proved law with `sorry` (it is not a Lean proof); `clever prove` checks it with the
  kernel and reports **`proven (clever kernel)`**; the trust report counts those laws in the
  `proven` row and lists the Clever kernel under `trusted`. `clever kernel fragment | diff |
  eval | cnf | check` (`Clever/Cli/Kernel.lean`).
- **Laws moved from Lean to the kernel** (old Lean proofs are in git history):
  `examples/goldilocks_laws.clvr` 8 of 10 (`canon_lt`, `canon_idem`, `mulHi_spec`,
  `add_spec`, `add_lt`, `sub_spec`, `sub_lt`, `mul_lt`; `reduce128_spec` and `mul_spec` keep
  Lean proofs: CaDiCaL does not refute the 128-bit reduction mod p in 10 minutes);
  `lib/crypto/src/hash/sha256.clvr` and `sha512.clvr` 7 of 8 each (`ch`, `maj`, Σ0, Σ1, σ0, σ1,
  `schedule`; `round.ensures.0` stays Lean, with the facts it used re-proved inside its
  proof); `lib/crypto/src/pq/mlkem768.clvr` 5 of 7 (`fqCsub`, `fqBarrett`, `compress10/4/1`;
  `fqShoup` and `fqMontRed` stay Lean). Newly proven (previously stated without proof):
  the five laws of `examples/goldilocks.clvr` (`add_comm`, `mul_comm`, `canon_lt`, `mul_one`,
  `sub_add`) and the two of `examples/u128.clvr`. docs/guides/PROOF_STATUS.md marks them **kernel**.
- **Tests**: `tests/kernel/run.sh` (in `tests/run.sh`): the metatheory's axioms; the kernel
  laws of `goldilocks.clvr` and `u128.clvr`; six planted false laws (off by one, a checked `+`
  that overflows, division by zero, lost shift bits, a failing `requires`, wrapping
  monotonicity) refused next to one true law; certificates checked, not trusted (the
  solver's certificate accepted, the same one with the last step's hints cut and another
  law's certificate rejected); `clever kernel diff` as above. The moved laws are rechecked
  with their mutants by `proofs/check.sh` and `tests/crypto/sha2_proofs.py` (every mutant
  is still killed: 4 Goldilocks, 8 + 8 SHA-2, 7 ML-KEM); `tests/cases/err_kernel_tactic`.

- **K2: proof scripts and laws as lemmas** (stream `lang-proofs`, 2026-11-12). A `proof by`
  text that does not start with `lean:` is a script of tactics separated by new lines or `;`
  (`Clever/Kernel/Script.lean`): `bv`, `decide`, `rfl`, `exact L`, `use L(e, ..)`,
  `rewrite L, ..`, `simp [L, ..]`, `intro`, `cases e`, `induction x`; `e` is a Clever expression
  over the law's parameters (elaborated by the front end, must not trap) and `L` a law of the
  program. The kernel (`Clever/Kernel/Kernel.lean`) has one rule per step, each proved valid in
  the set model (`derives_valid`): `bv`; `hyp` (a law of the **context**: the laws proven
  before, `checkLaws` builds it in dependency order and `checkLaws_sound` proves every law it
  accepts valid); `mp` (a hypothesis); `inst` (a lemma at an argument that cannot trap,
  `den_replace`: substitution is evaluation under the updated assignment); `rw` (rewriting
  with an equation, `den_replace_congr`); `cases` on a condition that cannot trap; `enum`
  (every value of a `w`-bit input); `induct` (base and `!P || P[x := x +% 1]` over a `w`-bit
  word); `eval` (a closed claim); `refl`. The proof terms are trees of these rules over
  kernel terms; equality of terms is decided structurally (`DecidableEq Tm`). The tactics
  (`Clever/Proof/Tactic/Script.lean`, untrusted) match a law's left side in the goal
  (first-order matching on an erased copy of the terms), instantiate the lemma, abstract the
  instance to a fresh variable and emit `rw`; `decide` splits up to 16 input bits. `ensures`
  clauses are proven the same way: `fromCore` states clause k of `f` as
  `!ok(f(x̄)) || claim[result := f(x̄)]` (`FromCore.ensuresLaw`, scalar results and by-value
  parameters; `ok` and the trap-free value are terms, `okTm`/`strip`), as the Lean model
  states it. **Laws as lemmas across the two routes**: the Lean model states a law proven by a
  script as the axiom `kernel.L` (and `theorem L := kernel.L`), so a Lean proof can use it;
  `clever prove` accepts such a Lean proof only if the kernel proved every `kernel.L` its
  audit lists in the same run, and reports the lemmas it used (`proven … uses ch_spec,
  maj_spec (clever kernel)`); a script can name a law Lean proved (its `fromCore` translation
  joins the kernel's context). Dependencies are the laws a script names and the law names a
  Lean text contains; the front end rejects a cycle (`law cycle: a -> b -> a`, also through
  Lean proofs) and a script naming something that is not a law, and the Lean model emits
  every law after the laws its proof names (otherwise in source order). The proof manifest
  records each kernel law's lemmas (`script; uses ...`). Tests: `tests/kernel/lemmas.clvr`
  (14 laws: rewrite, simp, use with a call as argument, cases + decide over 2^16 inputs,
  induction over U16, a closed `decide`, a kernel `ensures`, a Lean proof using two kernel
  laws, and three planted wrong proofs refused), `tests/kernel/rules.lean` (hand-built wrong
  proof objects refused by the kernel), `tests/cases/kernel_scripts` (all targets),
  `err_kernel_cycle`, `err_kernel_cycle_lean`, `err_kernel_tactic`, `err_kernel_tactic_unknown`.
- **Whole-algorithm proofs in the Lean route** (stream `lang-proofs`, 2026-11-12). The model
  prelude (`Clever/Backend/LeanModel.lean`) states the loop lemmas a proof about a whole
  function needs: a `for` whose body never breaks is a fold, `loopNat_yield` (`foldNat i n b F`;
  a proof reasons about it with these lemmas and never unfolds a long fold); `foldNat_add` splits a fold;
  `foldNat_sim` relates n passes of one loop to k·n steps of another through an invariant
  (simulation); `foldNat_writeOnce` characterises a fold that writes index t at step t from
  indices below t (a schedule): every word of the result is its recurrence over the result;
  `idxU_vset`, `idxU_replicate` and `UInt64.toNat_and_15` evaluate array reads, `Range64.forIn_eq`
  (each width) unfolds a range loop without Lean generating an equation lemma inside the proof
  (`clever prove` refuses proof text that adds a declaration). A Lean proof text
  may start with `set_option maxHeartbeats N in`, which the model moves in front of the theorem
  (inside a tactic block the option does not change a declaration's budget). With these,
  `compress_spec` of `lib/crypto/src/hash/sha256.clvr` and `sha512.clvr` is proven (the optimized
  compression function, 16-word rolling window and renamed working variables, equals the FIPS
  180-4 one for every state and block; docs/guides/PROOF_STATUS.md), using the kernel law `schedule_spec` and
  the Lean `ensures` of `round`; `tests/crypto/sha2_proofs.py` plants three loop-structure
  mutants per file that only this law catches. `compressHw_spec` too (2026-11-13): the hardware
  path (`sha256Rounds4`/`sha256Sched4`, `sha512Rounds2`/`sha512Sched2` as their reference bodies)
  equals `specCompress` as a function, sixteen rounds per pass by `foldNat_sim`, using the kernel
  laws for Σ/σ and `compress_spec`; three more mutants per file. No SHA-2 law is `sorry` any more;
  that each instruction computes its reference body stays an assumption (SPEC-v1 §8.4).
- **The kernel recheck of cached certificates** (K3's "fast checker whose results the small
  kernel rechecks"; the fast checker is CaDiCaL, unproven, outside Lean): `clever prove`
  keeps the certificate the kernel accepted in the proof cache (`bv<hash of the claim>.lrat`, so an
  edit elsewhere in the file leaves it; trimmed to the steps the refutation uses) and on a later
  run hands it to the kernel, starting the solver only if the kernel rejects it. The **proof
  objects of the data kernel** are kept the same way (`<key>.proof`, `Proof/Tactic/RecFile.lean`:
  functions and lemmas by name, so that a proof survives others being added), the totality lemmas
  and derived instances' laws included: the tactics run only when the kernel rejects the kept
  object. Every run that writes a manifest, and `--verify` and the trust report's inputs with it,
  checks every law with the kernel; the verdicts `clever prove --incremental` keeps license
  nothing (SPEC-v1 §11.4). Tested by `tests/kernel/run.sh` (both laws of `u128.clvr` rechecked
  from the cache; a cached certificate replaced by the other law's is rejected and the solver
  runs again) and `tests/proof/cache.py` (proof objects exchanged; forged verdicts).
  `CLEVER_KERNEL_TIMES=1` prints, per law, the solver or cache and the kernel time.
- **The checker measurement** (K3, §9.6): `clever kernel bench F...` (per `bv` law: term
  nodes, CNF size, certificate size, translation, solver and kernel time; and the
  translation of every definition) and `bench/compiler/bench_checker.py`, which runs it over
  `lib/crypto/` and `examples/`, Bend's checker on its `defs_12800` corpus in the same
  session, and the compile-time comparison below.

Measured on the host (Apple M5 Max, 2026-11-11, `bench/compiler/bench_checker.py --runs 3`, best of
three, under the host lock): the 34 `bv` laws check in **5.66 s of kernel time** in all
(median 10 ms per law; `goldilocks.sub_add` 3.30 s, `sha512.schedule_spec` 0.79 s, every other
law under 0.3 s), after 17.64 s of solving (11.15 s of it `sub_add`); with the certificates
cached, a re-run of `clever prove` costs the kernel time only. Translating the 294 of 748
definitions of `lib/crypto/` and `examples/` that are in the kernel fragment takes 0.011 s
(about 26,000 definitions/s). In the same session Bend's checker (`7dadf868`) checked
`defs_12800` in 0.283 s (about 45,000 definitions/s). **No ratio is claimed** (see Not built).
**Compile time without proofs**: `clever c` over the 19 compilable programs of the corpus,
this branch against the commit before the kernel (`f651092`), alternating, best of three:
31.07 s against 31.23 s (0.995; worst file `blake2b.clvr`, 2.485 s against 2.467 s, +0.7%,
within noise), with byte-identical C. The kernel is not on the compile path: `clever c` only
checks that each `proof by` text is `lean:` or a known Clever tactic.

- **K1 for data: the data kernel** (stream `kernel-full`, 2026-11-13). Laws over enums and
  recursive functions are outside the word kernel (it unfolds every call and knows `Bool` and
  words only). A second layer, `Clever/Kernel/Rec/`, proves them; `clever prove` hands it every
  law with a Clever script that the word translation refuses, and reports the same status,
  `proven (clever kernel)` (message `script (data)`).
  - **Terms and meaning** (`Rec/Term.lean`). Values are words, Booleans, `unit`, pairs and
    constructor applications; types say what a law quantifies over (`HasTy`). Terms are
    first order and untyped: variables, literals, `trap`, strict operations of one and two
    operands (`op1`, `op2`), the lazy `ite`, and `call f a` of a function of the **signature**
    (`Sig`: datatypes as lists of constructor payload types, functions as argument type,
    result type and a body over variable 0). `&&`, `||`, `assert` and `seq` are `ite`,
    `trap` and `snd (pair ..)`. Recursion gets its meaning from fuel: `den S n A t` evaluates
    with calls nested at most `n` deep and answers a value, a trap, or `more`; a claim
    **holds** when some fuel evaluates it to `true`. An answer that is not `more` never
    changes with more fuel (`den_stable`), so this is the least fixed point of the
    definitions. Nothing is assumed about termination: a law about a function that does not
    end, or traps, is simply not provable.
  - **Rules** (`Rec/Check.lean`): a goal is lemmas, variable types, hypotheses and a claim.
    `hyp`, `cut`, `eval` (a closed claim, by evaluation), `simpleDef` (a well-typed term
    without calls, traps and payload reads evaluates), `defSub` (a term in an evaluated
    position of a proved claim evaluates), `cases`, `intro`, `mp`, `absurd`, `inst` (a lemma
    at well-typed terms shown to evaluate), `rw` (a proved equation), `rwBool` (a proved or
    refuted condition), `unfold` (a call whose argument is shown to evaluate is its body),
    `norm` (two claims with one normal form of `Tm.norm`, a simplifier that is exact: same
    answer under every assignment, no typing assumption), `gnorm` (the same around subterms
    shown to evaluate), `gen` (generalize a term shown to evaluate to a new variable), `bv`
    (a claim over words and Booleans alone, translated to the word kernel and decided by its
    certificate-checked bit-blasting; `Rec/Word.lean` proves the translation exact), and
    `induct`: **structural induction** on a variable of a datatype, one case per constructor,
    the constructor's fields new variables, and the claim at each field of the datatype
    itself as a lemma. The induction may generalize other variables; the ones it does not
    stay fixed in the hypothesis (a lemma's `rigid` variables). Added 2026-11-15 (stream
    `kernel`): `measure`, **well-founded induction on a `w`-bit measure** (a term over the
    goal's variables, shown to evaluate): the case has the measure's value as a new variable
    `z`, the hypothesis `m == z`, and as a lemma the claim at every assignment of the
    generalized variables whose measure is below `z` (the lemma's hypothesis `m <u z`);
    induction over a word is the measure `x`, a function's `decreases` measure is the
    measure the recursive calls' guard compares. `minduct`, **mutual structural
    induction**: a family of datatypes with a claim each (the goal's among them), one case per
    constructor of every member, and the member's claim at every field of a member datatype as
    a lemma, so an enum that reaches itself through another enum gets hypotheses for those
    fields. `ecases`, **case analysis of a term** of a datatype shown to evaluate: one case per
    constructor, its fields new variables and `e == C(fields)` a hypothesis. `norm` also moves
    a strict operation of one operand into the branches of an `if` (`isTag k (if c then x
    else y)`), exact like the rest of `Tm.norm`.
  - **Soundness** (`Rec/Sound.lean`): `check_sound` (every goal the checker accepts is valid,
    in a signature whose bodies have their declared types, `Sig.ok`), `checkLaws_sound` (what
    `clever prove` runs: laws in order, each with the laws before it as lemmas) and
    `consistent` (no proof of the closed claim `false` is accepted) are Lean theorems;
    `#print axioms` lists `propext`, `Classical.choice`, `Quot.sound` only
    (`tests/kernel/audit.lean`, then 39 declarations, 115 `#print axioms` at v0.2.3; the new rules' `valid_measure`,
    `valid_minduct`, `valid_ecases` and `checkGoals_sound` among them; no `sorry`, no new
    axiom, no `native_decide` or `bv_decide` in these proofs). Trusted as before: Lean's kernel for
    these proofs, the compiled checker, and the translation.
  - **`fromCore` for data** (`Rec/FromCore.lean`), trusted and tested like the word one:
    `Bool`, `U8`..`U128`, `I8`..`I128` (every signed operator with its trap, sign extension,
    checked casts between any two integer types, `mulHi`/`mulWide`/`uabs` of signed words:
    written with the unsigned operations, two's complement, so the kernel has no signed
    operation and nothing to prove for them; `FromCore.Signed`, 2026-11-15), `Unit`, tuples and records (nested pairs), enums including
    recursive and generic instances, `T?` and `Result` (datatypes), `when`, smart-cast
    fields, constructors, `x.share()`, calls of functions with by-value and `&` parameters
    (a function is a function of the tuple of its parameters; `requires` traps at entry),
    structural recursion, and measured recursion with the `recMeasure` guard `Lower` emits.
    Refused: externs, `suspend` (and, until the imperative translation below: `&mut`
    parameters, heap values, arrays, slices, `while`, `for` over run-time bounds, early
    `return`).
    **Sharing** (2026-11-15): at the top level of a function body, a `val` or an assignment
    bound to a term with a call or of more than 32 nodes, and locals grown large in the
    branches of an `if`, are passed to the rest of the body, which becomes a function of the
    signature (`f.kN`, a continuation of the locals in scope and the value; in a measured
    group also of the parameters the measure guard reads); a `for` over literal bounds is
    unrolled in place first. This needs no kernel rule: a continuation is an ordinary
    function, unfolded by `unfold` like any other, and the translation stays trusted and
    tested. Inside the branches of an `if` and in laws a local is still substituted.
    `clever kernel rec F` prints the signature and the laws; `clever kernel rec-diff F`
    evaluates every translated function with `Rec.run` and with the interpreter (enum
    arguments nested up to 4 deep; a borrowed enum goes through a by-value wrapper, which the
    host can pass; a function that cannot reach itself gets fuel 4,096 when 32 does not
    suffice, as continuations nest): 3,188 function translations, 62,405 calls, no mismatch
    over `lib/`, `examples/`, `tests/cases/`, `apps/kv/` and `tests/kernel/data.clvr` (20
    inputs each), and no function refused for its size (2026-11-15; before: 3,006
    translations, signed arithmetic added 145, mostly `tests/cases/sgn_*.clvr`, whose inputs
    include `MIN`, `-1` and `MAX`; sharing 23, among them `examples/goldilocks.clvr`'s `pow`,
    `tests/cases/divrem.clvr`'s digit loops and `lib/std/src/time/time.clvr`'s calendar, whose law
    `unix_roundtrip` now translates; 11 were refused as too large). The first run of this
    test found a wrong translation (a checked conversion `U8 → I8` did not trap), then
    refused, now translated with its range.
  - **Tactics** (`Clever/Proof/Tactic/Rec.lean`, untrusted): `induction x`,
    `induction x generalizing y, z`, `cases x` (an enum or a `Bool` parameter), `simp`,
    `simp [L, ..]`, `rfl`, `decide`, `intro`. `simp` closes, normalizes, rewrites with
    hypotheses, instantiates the induction hypotheses and the named laws where their left
    side matches, unfolds a call when the function is not recursive or the unfolded body's
    first test is decided, hands a goal over words (its evaluating calls taken as unknown
    words) to the SAT solver, and splits the remaining `if`s. A failed proof prints the goal
    it stopped at. Added 2026-11-15: `induction x` on a **word** parameter and `induction
    decreasing e` (a word measure, every parameter generalized) emit `measure`; `induction x
    with L, ..` emits `minduct`, the laws `L` naming the claims for the other enums (their
    parameters matched by name with the goal's, the one of another enum type becoming `x`;
    two laws can name each other); `cases e` on a Boolean or enum **expression** (`ecases`
    for an enum: the hypothesis `e == C(fields)`, which `simp` rewrites with); `exact L` and
    `exact L(e, ..)` (by matching, or at the arguments), `use L(e, ..)` (the instance becomes
    a hypothesis) and `rewrite L, ..` (every instance of the left side of an equation, a few
    rounds). Script expressions are Clever expressions over the law's parameters, elaborated
    with a helper law and translated in the laws' signature (`FromCore.exprM`). `simp` also
    proves the hypotheses of a measure's induction hypothesis (by `simp`), unfolds a
    recursive call at variables in a measure induction, matches an induction hypothesis at
    its calls, closes a goal whose word hypotheses contradict each other, and abstracts
    constructor payloads and dropped tuple components that evaluate. The totality lemmas of
    mutually recursive functions are proven by mutual induction.
  - **Lemmas nobody writes.** Before the scripts run, the kernel is asked to prove, for every
    function of the signature, that it evaluates at every argument (`f.total`: by `simp`,
    or induction on an enum parameter and `simp`); `simp` needs these to unfold a call whose
    argument contains a call. The facts of derived instances over enums without a proof text
    (`Eq.reflexive<E>`) are tried the same way and reported `proven (clever kernel)`, message
    `auto (data)`. Both are ordinary laws checked by the kernel; none is assumed.
  - **Tests**: `tests/kernel/data.clvr` (12 laws over a list, a tree and an enum without
    recursion: append is associative, `app(a, Nil) == a` through the derived `==`, lengths
    and sums of appends, reverse with an accumulator by a generalized induction, a law used
    as a lemma, a mirror with two induction hypotheses, case analysis; and 5 planted false
    laws or wrong proofs, all refused), `tests/kernel/data_rules.lean` (42 hand-built proof
    objects: every wrong one refused), both in `tests/kernel/run.sh`. 2026-11-15:
    `data.clvr` has 28 laws proven and 18 refused (30 and 19 at v0.2.3, `tests/kernel/data.expect`) (with the derived `Eq.reflexive<L>`): signed arithmetic (negation, truncating
    division and remainder, the arithmetic shift, a checked conversion, signed `mulHi` against
    `mulWide`), Gauss's sum by induction over a `U8`, a count on its own `decreases` measure,
    two mutually inductive laws over a rose tree and its forest (2026-11-17: and one whose
    companion is only stated, with no proof of its own: `clever prove` keeps it in the data
    kernel's signature; 29 proven since), `exact`, `use`, `rewrite`,
    `cases` on an enum and on a Boolean expression, and sharing (a continuation unfolded by
    `simp`, a loop whose copied term would have 3^40 nodes evaluated); planted: four signed
    laws that trap or are false, a false claim by word induction, a measure that does not
    decrease, a mutual law without the companion and with a false one, a wrong `exact`,
    `use`, `rewrite` and `cases`, a false closed claim. `data_rules.lean` has 61 proof
    objects (the new rules: a measure of the wrong width or not shown to evaluate, the
    hypothesis at the measure itself, a fixed variable; cases missing, the goal's claim not a
    member, the hypothesis of the wrong field; a term that is not of a datatype or not shown
    to evaluate; a test moved into an `if` whose condition is not a Boolean).
  - **Laws moved from tested to proven** (2026-11-15): the `Ord` laws of the prelude impls
    (`consistent`, `antisymmetric`, `leTransitive` for `Bool`, `U8`..`U128`, `I8`..`I128`:
    33 laws, `proof by simp` in `Clever/Prelude/ord.clvr`; `Ordering` is an enum), proven
    in every program that includes the prelude. `lib/std/src/time/time.clvr`'s `unix_roundtrip` now
    translates (signed arithmetic and sharing) but stays tested: `simp` does not prove it in
    5 minutes (64-bit division by the calendar's constants, bit-blasted; proven in Lean on
    2026-11-22, §17.6); `iso_roundtrip` reads `Bytes`. The other laws of `lib/std`, `apps/kv` and `examples` that are not proven
    read heap values or floats (below).

- **The word translation, proven** (stream `kernel-trust`, 2026-11-15). `fromCore` is out of
  the trusted base, replaced by a smaller and readable one: `CoreSem`
  (`Clever/Kernel/CoreSem.lean`), a total big-step semantics of the scalar fragment of Core
  (values `Bool` and words below `2^w`, each operator its `Nat` arithmetic as in
  `Eval.evalBin`, `requires` checked at every call, an outcome that is a value, a **trap**, or
  `err` = not described: outside the fragment, ill-typed, a failed elided check, out of fuel).
  Why a semantics of its own: the reference interpreter runs Flow, after `Lower`, so a theorem
  against it would have to prove lowering; Core's evaluator `Eval.evalE` is `partial` and
  does not check `requires`. `CoreSem` is tested against the interpreter by `clever kernel
  diff` (above). To be reasoned about, the translation became a total function (structural
  recursion on a nesting budget of 100,000, the loops of the old `partial` block made
  functions of the mutual block; same terms on the whole corpus). Theorems
  (`Clever/Kernel/FromCoreSound.lean`): `all` (one induction over the translation: for every
  expression, statement list, argument, `requires` list, body and unrolled loop, whenever
  the translation succeeds, the translated state and `CoreSem` agree: a value is denoted by the
  term, a trap makes the term or a recorded effect trap, and the locals correspond);
  `law_sound` (the claim's `den` is `CoreSem.law`'s Boolean, or both trap); `law_valid` (a
  valid kernel claim is true in `CoreSem` at every well-typed argument, or the run is not
  described); `ensures_sound`, `ensures_valid` (the same for `ensures` clauses,
  `CoreSem.ensures`: the call `f(x̄)`, then the clause with `result`; a trapping call satisfies
  it). Covered: every construct `fromCore` accepts (literals, constants, locals, every
  unsigned and Boolean operator with its trap, short-circuit `&&`/`||`, casts, `mulHi`,
  `mulWide`, `rotl`, `rotr`, `clz`, `ctz`, `if` with the merge of its locals, blocks, `val`/`var`/assignment,
  calls with `requires`, `for` over literal bounds, `return` last). `#print axioms`: `propext`,
  `Classical.choice`, `Quot.sound` (`tests/kernel/audit.lean`); no `sorry`, no
  `native_decide`. The proof found two faults of the old translation, both fixed: the trap of
  an `if`'s condition was dropped when the branches merged (`if (x / 0 == 1) 5 else 5`
  translated to `5`: the kernel proved `pick(x) == 5` of a function that always traps;
  `tests/kernel/false_laws.clvr` plants it; found first by `--via lean`, below), and the
  locals the right operand of `&&`/`||` assigns were dropped. `clever trust` reports the
  kernel laws whose translation is proven under `proven` (`kernel translation`) and `CoreSem`
  under `trusted`; the data kernel's translation stays `trusted (tested)`.
- **K4: `clever prove --via lean`** (stream `kernel-trust`, 2026-11-15,
  `Clever/Proof/ViaLean.lean`). Opt-in: after the usual run, every law the Clever kernel
  proved is stated in the Lean model as a theorem (instead of the axiom `kernel.L`) with a
  generated proof (unfold what the statement reaches, rewrite the `Except` plumbing,
  `bv_decide`; a law over data proved by `induction x` gets the same induction first), checked
  by Lean and the audit. Each law is reported `both ways`, `DISAGREE` (Lean refutes it: a
  counterexample, or the statement simplifies to `False`; exit 4) or `lean: no proof` (no
  verdict). `bv_decide` checks its certificate by evaluation, so the Lean side is
  `proven-native` where it is used: it is a test of the two translations, and the verdict of
  `clever prove` stays the kernel's. Over the repository's kernel laws (`examples/`, `lib/crypto/`,
  `tests/cases/kernel_scripts.clvr`, `tests/kernel/`): 131 laws, **103 both ways, 0 disagree**,
  28 without a Lean proof: of the word laws 49 of 52 (`goldilocks.mul_comm`: `bv_decide`
  times out on the 64-bit products; `goldilocks.mul_one` and `goldilocks_laws.mul_lt`: Lean's
  kernel hits its recursion limit on the reduction), of `tests/kernel/data.clvr` 54 of 79 (the
  derived `Eq`/`Ord` facts over words; the inductions over lists and trees are not proven by
  the generic text). Before the fix of the `if`-condition trap (above) the cross-check
  reported `DISAGREE` on a law of that shape: it is how the fault was found.
  `tests/kernel/run.sh` cross-checks `examples/u128.clvr`.
- **K1 for imperative and heap code** (stream `kernel-imperative`, 2026-11-15). The data
  kernel's translation (`Rec/FromCore.lean`, new sections "Sequences" and "The
  continuation-passing translation"; the kernel, its rules and `Sound.lean` are unchanged:
  every construct is translated to terms and functions of the existing language, so
  `check_sound`, `checkLaws_sound` and `consistent` hold as before and `#print axioms` is
  unchanged) now covers:
  - **`&mut` parameters, by state passing** (DESIGN.md): a function with `&mut` parameters
    answers the tuple of its result and the final values of those parameters, in order; a
    call writes each value back to its place (a local, an element `a[i]`, a sub-slice
    `b.sub(o, n)` by splicing, a record field). A call at the top of a statement is bound by
    a join point (below), so it is evaluated once.
  - **Early `return` and `break`**, by a continuation-passing translation: a body that needs
    it (a `return` before the end, a `break`, a loop, a `&mut` call, a local bound to a call)
    is translated with a continuation that builds the rest of the function; where two paths
    continue into the same code, the rest becomes a **join point**, a new function of the
    signature taking the locals in scope (and a value), so nothing is translated twice and
    every local is computed once. A continuation reads the locals only from the state, never a
    captured term, so it stays valid inside the join points and loop functions it ends up in
    (a loop's counter, bound and measure and the parameters at entry for the measure guard
    are hidden locals). A `when` on a call (`f(x)?`) binds the call once.
  - **Loops**: `for (x in lo until hi)` (any bounds, also literal ones in this translation)
    and `while (c) decreases (m)` become recursive functions of the locals; the counter of a
    `for` and the measure of a `while` are state (`first`, `prev` as SPEC-v2 §5.2: the
    measure is evaluated on every pass and the loop traps unless it decreased). A loop whose
    body can `return` answers a datatype `[Done(locals), Ret(result)]`. Nothing is assumed
    about termination: the fuel semantics is the least fixed point, the same treatment the
    Lean model's fuel gets (SPEC-v2 §5.4: its fuel branch is dead for a loop that decreases;
    a `while` without a measure, in a `partial fun`, never reaches a law).
  - **Arrays, slices, `Buf<T>`, `Bytes`, `String` and `Map`** (the last two erased to
    `Bytes`, so `Map`'s B+tree is ordinary code over bytes) are **lists**, one datatype
    `[Nil, Cons(T, list)]` per element type (a `Buf` is copy-on-write: value semantics). The
    operations are functions of the signature: `len`, `get` and `set` (trap past the end, as
    the interpreter), `app`, `take`, `drop`, `rep`, the integer loads and stores of `Bytes`
    with the bounds check `SliceOp` states (`off > len || k > len - off`), `push`,
    `pushLe/Be`, `append`, `resize`, `truncate`, `copyFrom` (lengths equal), `fill`,
    `sub` (bounds checked), the `disjoint` check, literals and `zeros`. An array parameter of
    a law gets the hypothesis that its length is its type's. The scalar and constant-time
    primitives (`addCarry`, `subBorrow`, `select`, `clz`, `ctz`, `byteSwap`, `ctBool`,
    `ctSelect`) are translated by their reference semantics. Memory is unbounded, as in the
    Lean model (an out-of-memory trap of a program with a heap limit is not a value).
  - **Tested** like the rest of the translation: `clever kernel rec-diff` passes sequences
    (up to 9 elements, a third of the bytes from the RESP and glob syntax), small integers as
    well, compares the `&mut` outputs (`RunResult.mutated`), gives fuel 400 when 32 does not
    suffice for a function that loops, runs the interpreter with 2·10^7 steps and stops a
    function after 4 s: over `lib/`, `examples/`, `tests/cases/`, `apps/kv/` and `tests/kernel/` (239 programs,
    20 inputs each), **9,133 function translations, 160,542 calls, no mismatch** (before:
    3,188 and 62,405); 102 refusals for size (counted per program), and 7 programs cut by the
    sweep's 60 s timeout (the elliptic-curve libraries `bls12381`, `ecdsa`, `ed448`,
    `montfield`, `x448`, whose field loops the evaluator runs slowly, and two recursion tests),
    2026-11-15. The sweep found two wrong translations, fixed: a
    `while` measure that trapped on the first pass did not (the check short-circuits on
    `first`), and a record field typed `String` keyed a second datatype (an ill-typed
    signature). **A soundness fault of the data kernel's translation, fixed**: the fault the
    word translation's proof found (`kernel-trust`, above) was in `Rec/FromCore.lean` too: an
    `if` whose branches give one term (or assign the same values) dropped the trap of its
    condition, so `(if (b[i] == 0) 5 else 5) == 5` was proven; the condition is now recorded
    as an effect, and `tests/kernel/imperative.clvr` plants it three ways (an expression, a
    statement whose branches assign alike, a `return`), all refused.
  - **Tests**: `tests/kernel/imperative.clvr` (in `tests/kernel/run.sh`; 15 proven and 17
    refused at v0.2.3, `tests/kernel/imperative.expect`; at the time): 10 laws proven
    (state passing with one and two `&mut` values, an early `return`, a `for` over a
    run-time bound, a `while` with a measure, `break`, `return` inside a loop, an index into
    an array, a load from `Bytes`, the length of a push by induction over `Bytes`) and 7
    planted false laws or wrong proofs refused (a forgotten `&mut` update, an off-by-one
    return, wrong values of a `while` and of a loop's `return`, an index out of bounds, a
    load past the end, a push that keeps the length), and the three `if`-condition traps. The tactics (untrusted) gained two
    steps: a projection of a pair keeps its evaluating component as a value, and `simp`
    unfolds a recursive call whose first test is decided after the solver fails.
  - **Laws moved from tested to proven**: none of `apps/kv` or `lib/std` (Not built, below).
    All 15 laws of `apps/kv` and the heap laws of `lib/std` now translate.

- **Loop invariants** (stream `kernel-invariant`, 2026-11-15). Laws about loops whose number
  of passes is known only at run time are proven by the kernel.
  - **Surface.** After a `for (i in lo until hi)` header or a `while (c)` condition (before
    or after `decreases (m)`):

    ```kotlin
    for (i in 0u64 until b.len)
      invariant (s == sumTo(b, i))            // default proof: `simp` for both goals
    { s = s +% b[i].toU64() }

    while (i > 0u64)
      invariant (c +% i == n)
        proof by simp                        // one script for start and step
      decreases (i)
    { .. }

    for (i in 0u64 until b.len)
      invariant (c == countTo(b, x, i) && c <= i)
        proof
          start by simp                      // the goals separately
          step by simp
    { .. }
    ```

    `e` is a `Bool` over the locals in scope at the loop and the loop variable (elaborated
    there, `Func.loopInvs`, by the position of the loop's keyword; it cannot assign). A loop
    has one clause (join claims with `&&`); a `while` needs its `decreases`; `for (x in buf)`
    and chunk loops have none. `invariant` is a contextual word (the lexer reads `proof by`
    and `proof` + a block of `start by` / `step by` lines after it, as after `ensures`;
    `clever fmt` keeps the block verbatim). **Erased**: no backend reads `loopInvs`, so the C,
    wasm, JS and interpreter code is the same with or without one; the Lean model shows each
    as a comment (`-- Clever loop invariant (loop at L:C, erased; proven by the Clever kernel)`)
    above the function, since the kernel, not Lean, proves it (`--via lean` leaves the laws
    that use it to the kernel's verdict).
  - **Translation** (`Rec/FromCore.lean`, `loopInvK`; trusted and tested like the rest). The
    loop is the same loop as `loopK` makes, factored so that its laws can be stated: the
    locals are split into those no pass changes (`ro`: no assignment, `&mut` argument,
    sequence operation or chunk loop of the body is rooted at them, `writeRoots`) and the
    others (`rw`); the body is a function `pass(ro, i, rw)` answering `Next(rw')`,
    `Brk(rw')` or `Ret(v)`; `loop(ro, i, rw) = if (i < hi) next(ro, i, pass(..)) else (i, rw)`
    (a `while`: `if (c) { m; if (first || m < prev) next(ro, m, pass(..)) else trap } else rw`),
    `next` continuing at `i + 1` (`first = false, prev = m`), answering at `Brk` and
    returning at `Ret`; the rest of the function is a join point of `ro` at entry and the
    loop's answer. A bound (or start) that reads only `ro` is the same term at every pass: the
    loop function computes it from `ro` and the laws state `i < b.len`, not `i < hi`.
    The laws read the condition, the measure and the claim as terms of the locals at the
    start of a pass, so a loop whose condition (measure, claim) assigns a local
    (`while ({ j = j +% 1u64; j < n })`, `while (bump(j) && ..)` with `bump(n: &mut U64)`)
    is refused (`not in the kernel fragment: a loop invariant on a loop whose condition
    assigns a local (j)`): a pass would start from the locals before the condition ran, and
    the kernel would prove laws about a loop whose `j` never changes (review finding,
    2026-11-16; `tests/cases/loop_inv_cond_assign.clvr`, checked by `tests/kernel/run.sh`
    with `--use-proofs`). A bound or start that assigns is evaluated once, before the loop,
    and is not taken as the same term at every pass.
  - **An argument that writes the place.** The translation of a slice operation reads its
    places before its arguments, but compiled code runs a `Buf` operation's arguments before
    it reads the handle (the ownership check, `Core/Moves.lean`, allows `b.truncate(f(b))`
    and `b.push(g(b))` for a `Buf`), and an inline array is stored through its address. So an operation
    whose argument writes a local that its places read is refused (`not in the kernel
    fragment: an argument of a slice operation changes `b`, which its place reads`).
    Before this, `clever prove` accepted `truncAfter() == 0` for `b.truncate(pushTwo(b))`,
    which is 2 (review finding, 2026-11-17, stream `std-text`; the planted law
    `trunc_arg_first` in `tests/kernel/false_laws.clvr`). Write the argument to a `val`
    first.
  - **The goals.** Two laws per invariant, over one variable per local (`InvGen`):
    - **step** (`f.invariant.k.step`): hypotheses the invariant, the test (`i < hi`, or
      `c`) and `lo <= i` (a `for` from a fixed start); claim: the pass answers `Next(rw')`
      with the invariant at `(ro, i + 1, rw')` (a `while`: and, if `c` holds again, the measure
      below this pass's), or `Brk(rw')` with the invariant at `(ro, i, rw')` (`false` when the
      body has no `break`), or `Ret(v)` with the function's `ensures` at `v` (`false` without
      a `return`; `true` when the function has no `ensures`). Proven by the `step` script
      (default `simp`).
    - **exit** (`f.invariant.k`): hypotheses the invariant and `i <= hi` (`lo <= i`), or for
      a `while` "`c` evaluates, and unless `first` the measure is below `prev`"; claim: the
      loop's answer satisfies the invariant at `i = hi` (without `break`; with `break` at its
      counter), for a `while` also `!c` (without `break`), and at `Ret(v)` the `ensures`.
      Proven, by a fixed proof (`Tactic.Rec.proveExit`), by **induction on the loop's
      measure** (`hi -% i`; a `while`'s `first ? 2^w : prev` at `w + 1` bits) under the
      hypotheses: unfold the loop at the variables, split on the test, use the step law,
      split on the pass's answer, and close `Next` with the induction hypothesis.
    - **start**: wherever a law reaches the loop (`simp` meets `loop(args)`), the exit law at
      `args`: its hypotheses are the invariant on entry (by the `start` script, default
      `simp`) and `lo <= hi` (when it does not follow, `simp` splits on it: otherwise the loop
      does not run); the exit facts become hypotheses, split at their conjunctions.

    Example, `sum` above: step `s == sumTo(b, i), i < b.len, 0 <= i ⊢ pass(b, i, s) is
    Next(s') && s' == sumTo(b, i + 1)`; exit `s == sumTo(b, i), i <= b.len ⊢ loop(b, i, s).1
    == sumTo(b, b.len)`; start, in `sum.ensures.0`: `0 == sumTo(b, 0)`.
  - **Soundness.** No new rule and no axiom. One rule is generalized, proven in Lean: `measure`
    keeps the goal's hypotheses `H` (the case has `H ++ [m == z]`, the induction hypothesis
    holds at the assignments where `H` holds and the measure is smaller; `valid_measure`,
    `check_sound`), which an induction over a loop needs (the invariant is a hypothesis, and
    may trap where it is not meant to hold). Every existing proof object is still accepted
    (with `H = []` the rule is the old one). The step and exit laws are ordinary laws of the
    signature, checked by `checkLaw` before any law that uses them, so `checkLaws_sound`
    covers them; a law that uses an exit law is valid because the exit law is. What is
    trusted is what was: the translation of the loop (now factored), tested by `rec-diff`
    (`tests/kernel/invariant.clvr` is in its sweep). An invariant that is false, not kept, or
    not true at a `break` fails its step law or the start where it is used; it never makes a
    false law provable. `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`
    (`tests/kernel/audit.lean`); `tests/kernel/data_rules.lean` has hand-built objects for the
    rule under hypotheses (the case's hypotheses in order, the induction hypothesis needs
    them at its instance, a hypothesis over a variable the goal does not have), all refused.
  - **`ensures` over data** (needed by these laws): an `ensures` clause the word kernel cannot
    state is a law of the data kernel (`FromCore.ensuresM`): under its `requires` clauses
    (hypotheses), the claim with `result` the call; where the claim reads `result` the call
    must evaluate.
  - **Tactics** (untrusted, `Clever/Proof/Tactic/Rec.lean`). `simp` gained: the exit law at
    a loop call; conjunctions and implications among the hypotheses split or applied (their
    premise a hypothesis or shown over words by the solver); a hypothesis `if a then x else
    y` with `a` known; element reads whose bound follows from the hypotheses (the bound cut,
    then the in-bounds lemma); calls of one function whose word arguments the solver shows
    equal made one; a recursive call unfolded when the solver decides its first test; a
    condition that is itself an `if` shown Boolean by cases. `bv` closes a goal over data
    (its calls words). Lemmas nobody writes: `get` in bounds evaluates (`$get.inbounds`, by
    induction), and a measured function evaluates (`f.total`, by induction on its
    `decreases`). The solver's answers are kept per claim, a claim false at one of 24 fixed
    or pseudo-random assignments is not sent to it, and its timeout inside `simp` is 4 s.

  - **Tests.** `tests/kernel/invariant.clvr` (in `tests/kernel/run.sh`, about 20 s of CPU):
    15 laws proven, the 8 invariants and 7 laws over the loops (`sum` against a recursive
    `sumTo`, `isSorted` against `sortedFrom` with a `return` in the loop, `lowerBound`'s
    result splitting the buffer (a `while` with `decreases`), `contains` with a `return`,
    `countDown` (a `while`), the first zero byte by `break`, Adler-32 against its recursive
    definition, as `ensures` or laws); 9 refused: an invariant false on entry (two, one with
    the law that uses it), not kept by a pass (an off-by-one `lowerBound`), false at a
    `break`, a `return` that does not prove the `ensures`, a wrong result (Adler-32's sums
    swapped), a wrong proof script. `tests/kernel/data_rules.lean`: the `measure` rule under
    hypotheses. `tests/cases/kernel_invariants.clvr`: invariants (a proof block, a `while`, a
    `break`, a `return`) on every target, same answers as without them. `rec-diff` over
    both: no mismatch (27 functions, 262 calls). `clever fmt` keeps the clause and its block
    (`tests/fmt/perturb.py` leaves a `proof` block alone).
  - **Laws moved from tested to proven: none** of `lib/std` or `apps/kv`. Their laws need
    more than invariants over one loop: `sort`'s and `dedup`'s permutation and order
    (a multiset and pointwise order over a whole buffer, quantified), `split`/`join`,
    `trim`, `replace` and `find` (loops over two buffers and a spec of the found index),
    `radix_roundtrip` (two loops, digits and parsing), the float laws (no floats in the
    kernel), `glob` (a dynamic program; its length guard overflows, above), the RESP codec
    (recursive decoding of nested values) and the table (a model over operation lists). The
    tactics fall short before the calculus does; what is missing, by what the attempts hit:
    a lemma library over lists (`get` of `set`, `take`/`append`, extensionality), `simp`
    keeping a recursive call folded when a hypothesis is about it (the `count` and `indexOf`
    variants of the tests' loops unfold their spec function instead of using the
    invariant), and quantified invariants (a `forall` over indices, or the user's own
    recursive `allBelow(b, i)`, with the lemmas that relate it to `get`). `reverse` twice
    needs the list lemmas.
  - **Kernel facts** (stream `perf-containers`, 2026-11-16). With `--use-proofs M` the
    optimized pipeline (C, wasm, JS; never the interpreter or `--no-opt`) uses the kernel's
    verdicts as facts, as it uses Lean-proven `ensures` (SPEC-v1 §6.4):
    - a **loop invariant** whose step was proven and whose start was proven on every path
      (not `start where used`) is assumed at the start of each pass: its conjuncts without a
      call are lowered as ghost code in a `ghost$inv` block (`Lower.assumeInvariant`; the
      fact engine reads it, the optimizer deletes it). Sound because the start and step laws
      say the invariant evaluates to `true`, without a trap, at every loop head, and the
      loop's test changes no local; the checks inside a conjunct become assumptions, as in a
      `requires`'s ghost code;
    - an **`ensures`** clause `proven (clever kernel)` is assumed after each call, through the
      same usable conjuncts as a Lean-proven one (`assumeEnsures`).
    **Staleness.** `clever prove` records `source_sha256`, the SHA-256 of the source it read
    (imports included). `Proof.accepted` takes a kernel verdict only if that hash is the one
    of the source being compiled, its key matches (the model key for an `ensures`;
    `invariantKey`, over the source, the name and the scripts, for an invariant) and its
    status is `proven (clever kernel)`: any edit of the source drops every kernel fact, a
    refused or unproven claim never yields one, and a manifest written before this change
    (no `source_sha256`) yields only its Lean verdicts. Lean verdicts keep their key check
    alone. Not covered: a change of the compiler itself between `clever prove` and the
    build (the manifest records the Lean version, not Clever's), as for Lean verdicts.
    Tests: `tests/kernel/facts.clvr` (in `tests/kernel/run.sh`): a merge whose `a[i]` is in
    bounds only through its invariant and a call whose `b[k]` is in bounds only through the
    callee's `ensures` lose their checks (4 bounds checks without the manifest, 2 with it); a
    refused invariant (`sumAhead`, whose read past the end must still trap), an invariant
    proven with `start where used` and the manifest of the same file with one more comment
    remove none; every target agrees with the interpreter, and the C with the facts passes
    ASan + UBSan with every removed guard checked (`--check-elisions`).
  - **Not built**: a `--via lean` route for the invariant laws (the model has the comment
    only); an invariant on `for (x in buf)` and chunk loops; a `for` over literal bounds
    inside a nested block is unrolled, its invariant unused; facts from an `ensures` over a
    field of a `&` record (`result < this.ents.len`: `assumeEnsures` reads by-value scalars,
    slice lengths and the result only).

- **Actor invariants: design, not built** (stream `kernel-invariant`, 2026-11-15). Surface:
  `actor class A(var f: T, ..) invariant (e) { .. }`, `e` a `Bool` over the state fields.
  The cheap route exists because `Core/Actors.lean` already makes every member an ordinary
  function of the state by `&mut` (`A$m(f: &mut T, .., args)`), which the data kernel
  translates by state passing: the desugaring would add, per member `m`, the law
  `law A$m$invariant(f: T, .., args): !(e) || { var f' = f; ..; A$m(f', .., args); e[f := f'] }`
  (one pass of the member keeps it; `e` evaluated where it holds), proven by the clause's
  script, and for the initial state a `requires e` on the record constructor `A(..)` (the
  value-class mechanism of §1.2), so every `A(..).start()` proves or checks it. A `suspend`
  member (an `await` inside) is in the program fragment, which the kernel refuses: such a
  member would need its invariant at each suspension point too, and is left out of the
  design. Not built for want of time; nothing in the kernel needs to change for it.

**Not built**:

- **The data kernel's translation, proven.** `Rec/FromCore.lean` stays trusted and tested
  (`rec-diff`); only the word layer is proven. The same method applies (a total translator
  and a `CoreSem` for enums and recursion), with the fuel of `Rec.den` in the statement.
- **K1 for imperative and heap code, what is left.** The translation (above) covers `&mut`,
  early `return`, loops, arrays, slices and heap values, but the laws of `apps/kv` and the
  heap laws of `lib/std` stay tested: every one of them runs a loop over a run-time bound
  (`globMatch`, `parseI64`, the RESP decoder, the table's probes and the `Map` B+tree, sorting,
  splitting), and a proof about a loop needs a lemma about its loop function, which no source
  text can name. **Built since** (2026-11-15, *Loop invariants* above): `invariant (e)` on a
  `for` or `while`, its step and exit laws, the start at each use. What the laws of `apps/kv`
  and `lib/std` still need is listed there. Also left: a law over
  a `Bytes`/`Buf` quantifies over every list, so a list of `2^64` or more elements is a value
  of the law's type: where a program's arithmetic on a length can overflow
  (`globMatch`'s guard `(pl + 2) * (sl + 2)`, checked), the law is false in the kernel at
  those lengths and unprovable as stated (a length hypothesis would need a rule that moves a
  hypothesis into the claim before `induction`); vector, float and raw-pointer operations,
  `forChunks` loops and `val (a, b) =` of a loop's or `&mut` call's result are refused; the
  kernel's evaluator has no sharing across calls, so `rec-diff` stops a function after 4 s
  (its remaining inputs undecided). The kernel does not type-check every definition of
  `lib/` and `examples/`. `clever kernel fragment F` and `clever kernel rec F` list what the
  two layers cover.
- **Induction, what is left.** Signed arithmetic, induction over a word and on a measure,
  mutual induction, the tactics with arguments and sharing are built (above, 2026-11-15).
  Still not: a lexicographic measure in one step (`decreases (a, b)`: nest two measure
  inductions), a measure that is not a word, a mutual family found without naming its laws
  (`induction x with L` names them), `rewrite` with an equation through a derived `==` of an
  enum (a call of `Eq.eq<E>`, not the kernel's `==`: no lemma says the derived `eq` is
  equality) and `cases e` on an expression of a type other than `Bool` or an enum. A
  function that recurses deeper than 32 calls on random inputs (`tri(n)` for large `n`) is
  left undecided by `rec-diff`. Sharing applies at the top level of a function body only:
  a local inside an `if`'s branches or a law's claim is substituted, so the 100,000-node
  refusal stays (no function of the corpus hits it).
- **Gate 1's ratio against Bend.** Both checkers are measured in one session (above), but
  on inputs that are not comparable: this kernel rechecks LRAT certificates of bit-vector
  laws; Bend's checker type-checks dependent definitions (and cannot evaluate `2^16`,
  GATE0.md), and neither can check the other's corpus. The corpus §9.3 names (≥ 10,000
  definitions type-checked) needs K1 in full. No ratio is claimed, so Gate 1's kill criterion
  is not evaluated. The fast checker is CaDiCaL (C++), not an optimised checker in Lean.
- **K4, the default.** `clever prove` checks a law with the Clever kernel when its proof is
  a Clever script and with Lean when it is `lean:`; the Lean route of a kernel law is the
  opt-in cross-check `--via lean` (above), whose generic proof does not prove most laws over
  data (inductions whose steps need the callee's totality in `Except`).
- **GATE0.md's Gate 1 design**: BendTT's calculus with `Lit` and the accelerator table, its
  erasure lemma and the per-operation reduction-agreement lemmas. A dependent kernel would
  need a bit-vector library inside it before it could state these laws; the semantic
  first-order kernel proves them now. Moving to BendTT stays open.
- **"Proven both ways" for every law** (§9.6): `--via lean` proves most word laws both ways
  (above); the ones it does not are listed there.

### 9.8 Word-arithmetic tactics: `linear`, `ring`, `modp` (2026-11-21)

Three tactics of Clever's kernel decide word-arithmetic laws without SAT bit-blasting and
without starting Lean. They extend the **trusted base** the same way the other kernel rules
do: each checker is a Lean function with a soundness theorem, and the compiled checker that
runs during `clever prove` is trusted like the rest of the kernel (Lean's kernel for the
soundness proofs, the compiled checker and the translation, §9.7). A law selects one
with `proof by linear`, `proof by ring` or `proof by modp`; the proof manifest and
`clever prove` report the law as `proven (clever kernel)` with the tactic's name.

| Tactic | Decides | Checker and soundness theorem |
|---|---|---|
| `linear` | linear integer arithmetic over words: checked and wrapping `+`/`-`, multiplication, division, modulo and shifts by constants, widening and truncating casts, bit extraction, comparisons, `ite`, `&&`, `\|\|`, `!` and `assert` traps. The negated claim is split into conjunctive linear branches, and each branch is refuted by a Farkas certificate. | `Clever/Kernel/Linear.lean`, `checkLinear` and `checkLinear_sound`. It reuses the proven certificate checker of the optimizer's linear engine (`Clever.Flow.Linear.check_sound`). |
| `ring` | polynomial identities over `ℤ / 2^w ℤ` for any word width (64- and 128-bit multiplications included), and conditional identities through ideal-membership certificates (`h₁ == k₁ ∧ … → lhs == rhs`). Shifts, bitwise operators, casts and divisions are opaque atoms. | `Clever/Kernel/Ring.lean`, `checkRing` and `checkRing_sound`. |
| `modp` | modular and quotient-witness arithmetic, built on `linear`: masks as modulo powers of two, disjoint-bit `or`, bit slices, `mulHi` and widened products tied to one exact product, degree-2 bilinear cuts checked by an exact `Int` polynomial identity, and congruences modulo `p` through exact quotient witnesses (for example the Goldilocks `reduce128` and `mul` specifications and ML-KEM's Montgomery and Shoup reductions). | `Clever/Kernel/ModP.lean`, `checkModP` and `checkModP_sound`. |

Certificates come from untrusted producers (`proveLinear?` and the like); only the checkers
are trusted. All three soundness theorems use only Lean's standard axioms and have no `sorry`;
`tests/kernel/audit.lean` prints their axioms.

Tests and demos are in `tests/kernel/`:
- `linear_ring_demo.clvr` (14 laws) and `modp_demo.clvr` (9 laws) are all proven;
- `err_linear_mutant.clvr`, `err_ring_mutant.clvr`, `err_modp_mutant_goldilocks.clvr` and
  `err_modp_mutant_mlkem.clvr` are one-token mutants that the tactic must refuse;
- `linear_ring.lean` holds executable checks of the two checkers.

At v0.2.3 no test script runs these files (neither `tests/run.sh` nor `tests/kernel/run.sh`
names them); `clever prove` on each gives the results above. A tactic that cannot verify its claim fails the law with a message
that names the tactic, for example `ring: could not verify the polynomial ring identity: ..`.

---

## 10. concurrency

Owner: `concurrency`.

### 10.1 Surface

```kotlin
suspend fun fetchBoth(net: Net, a: Url, b: Url): (Bytes, Bytes) = scope {
  val (n1, n2) = net.split()                    // one oracle per task, §4.4
  val x = spawn { n1.get(a) }                   // Task<Bytes>; n1 moved in (once)
  val y = spawn { n2.get(b) }
  (x.await(), y.await())
}

actor class Counter(var n: U64) {
  fun inc(by: U64) { n = n + by }
  fun get(): U64 = n
}

suspend fun use(): U64 {
  val c = Counter(0u64).start()                 // ActorRef<Counter>
  c.inc(1u64)                                   // a message; suspends until processed
  c.get()
}

fun digest(m: &Bytes): Array<U8, 32> {         // crypto.hash.sha256 writes into `out`
  var h: Array<U8, 32> = [0; 32]
  sha256(h, m)
  h
}

fun hashBoth(a: &Bytes, b: &Bytes): (Array<U8, 32>, Array<U8, 32>) {
  val (x, y) = par(digest(a), digest(b))        // parallel let: fork-join, no suspend
  (x, y)                                        // bind the components: a tuple-valued
}                                               // `par(..)` holds scalars only (§10.8 C1)
```

### 10.2 Rules

- `suspend fun` (§4.2) may call `await`, `scope`, actor messages and other `suspend`
  functions; logic and `partial` code may not.
- **Structured concurrency**: `spawn` is only legal directly inside a `scope { }`; a scope
  returns only after every task spawned in it has finished; a task's lambda captures like a
  template lambda (§3.5) with the scope as its extent: `&` captures may be shared between
  tasks, a `&mut` capture belongs to one task, owned values are moved in (`once`). A
  capability is used by at most one task: it is moved in or `&mut`-captured, never
  `&`-captured by two tasks (an oracle read consumes an answer, §4.4, so even reads are
  mutations); concurrent tasks get split capabilities (`net.split()`) or go through an
  actor. So tasks of one scope never share mutable state, including model state of
  capabilities, and a scope's result does not depend on the schedule.
- **Reference counts across threads.** Inside a task, `share()` and drops of a value
  captured by `&` are errors (as in `par for`, §2.3), so a non-atomic count is only ever
  touched by the task that owns the value; values moved into a task belong to it. The one
  heap value shared across tasks is `ActorRef<A>`, whose count is **atomic**
  (`clv_rc_atomic_inc/dec` in `runtime/clever_sched.c`; `Clever/Flow/Heap.lean` generates
  atomic helpers for that type only). Coroutine frames and task-local allocations are
  ordinary blocks of the task's own heap.
- **Actors**: `actor class` state is owned by the actor; `start()` returns an
  `ActorRef<A>` (shareable, RC); calling a member through the ref sends a message and is a
  `suspend` call; members run one at a time in mailbox (FIFO per sender) order; arguments
  and results are moved (no borrows across actors). Actors are where nondeterminism lives:
  messages from different senders interleave.
- **Channels**: `Channel<T>(capacity)` with `send`/`receive` (`suspend`), bounded.
- **Heap and limits**: every task and actor has its own heap budget and its own
  `heapUsed` counter (`spawn(heap = 1 MiB)`; default: **half of the parent's remaining
  budget** at the moment of the spawn, which the parent loses until the task ends) and its
  own abstract stack, so `out of memory` is per task and deterministic given the
  schedule; the C runtime keeps the counter in the task, not in a global (§2.4).

### 10.3 Semantics

The reference is the interpreter with a **deterministic scheduler**: runnable tasks in a
queue, the next one chosen by `splitmix64` from a seed (`clever run --seed S`, default 0);
time and network come from the `Clock`/`Net` oracle models (§4.4). A run is determined by
(program, inputs, seed, oracles). Claims: for programs without actors and channels, the
result is the same for every seed (structured concurrency, no shared mutation, and no
capability used by two tasks, §10.2); a real runtime execution of any program corresponds
to *some* schedule.

### 10.4 Parallel `let` and `par` blocks (CPU)

`par(e1, ..., en)` with **n ≥ 2** evaluates to the tuple `(e1, ..., en)`; its meaning is
left-to-right sequential evaluation. `par` becomes a contextual keyword: followed by `(`
it starts either `par(gpu) for` (exactly one component, the word `gpu`, then `for`, as
parsed today in `Parser.lean`) or a parallel `let` (at least two components), so the two
never overlap; a variable named `par` stays legal elsewhere. Each `ei` may read captured
places through `&` and may not assign outer places, allocate on the heap, use a
capability, or call non-`pure` `extern`s (`pure extern` calls such as `sha256` are
allowed; the rules of SPEC-v1 §10.2 and §2.3). The C runtime runs the components on the
work-stealing pool (§10.9); other targets run them in order. Trap: the first trap in
sequential order is the meaning; in a parallel run any trap aborts (unobservable, as
SPEC-v1 §10.3).

**Nested fork-join** (2026-11-12). A parallel `let` or a CPU `par for` may appear inside a
component, inside a `par for` body, and in any function they call, **including recursive
functions** (a recursive call may sit in a component or a body). So recursive
divide-and-conquer is written directly:

```kotlin
fun fib(n: U64): U64 decreases (n) =
  if (n < 2u64) n else { val (a, b) = par(fib(n - 1u64), fib(n - 2u64)); a + b }

fun msort(a: &mut Slice<U64>, t: &mut Slice<U64>, d: U64) decreases (d) {
  if (a.len <= 24u64 || d == 0u64) { isort(a) } else {
    val h = a.len - a.len / 2u64
    par for (i, ca in a.chunks(h), ct in t.chunks(h)) { msort(ca, ct, d - 1u64) }
    merge(a, h, t)
    a.copyFrom(t)
  }
}
```

Every rule above and in SPEC-v1 §10.2 stays, applied to each construct on its own: a
nested component or body may not write what the enclosing one declared (its locals, its
chunk variables, its `&mut` parameters), may not allocate, and so on; the borrow and
capture rules are unchanged (a capture of an enclosing outlined body is a `&` there, so
the ownership checker sees the nesting too). Disjoint writes into one buffer go through
`par for` chunks, which may now be zipped: several `chunks(n)` sources, each with its own
size, whose counts must agree (SPEC-v1 §10.1; the mergesort above splits `a` and its
scratch `t` together). The meaning is still the sequential left-to-right reading, so the
interpreter, the Lean model and every target agree and the differential tests apply
unchanged. A recursive measure is checked exactly where the sequential call checks it
(§10.9). Not nested: `par(gpu) for` (a kernel holds no `par`, and no recursion).

### 10.5 Lowering

The table is the plan; as built (§10.8, §10.11), the frame transformation is
`Clever/Flow/Coro.lean`, the seeded scheduler is generated Flow (`Clever/Flow/Executor.lean`)
rather than `lib/std/sched.clvr`, and there is no `lib/std/task.clvr` or
`runtime/clever_sched.c`.

| Stage | Lowering |
|---|---|
| Core | `Coro.lean` (Core → Core, after Mono): every `suspend fun` becomes a frame type (a heap record of its live locals and a state number) and a `step(frame): Poll<T>` function, a state machine over its suspension points; `scope`/`spawn`/`await`/actors/channels become calls of `lib/std/task.clvr` over frames |
| Flow | ordinary functions, heap, a `Task` enum; no new instruction (no indirect calls: the scheduler dispatches on a defunctionalised task enum, §3.5 P6) |
| interp | the seeded scheduler (written in Clever, `lib/std/sched.clvr`, run by the interpreter) |
| C | `runtime/clever_sched.c`: a work-stealing executor on the `par for` pool; `-DCLEVER_SIM` uses the seeded scheduler instead (as built: `clv_tasks_run` in `runtime/clever_rt.c`, since 2026-11-25 a Chase-Lev work-stealing executor with a kqueue/epoll reactor, §10.11) |
| wasm-c | the seeded scheduler on one thread (wasm has no threads in v3) |
| wasm-direct | skip (frozen) |
| lean | program fragment: `partial def` for `step` functions; `suspend` entry points are `skip: program fragment`; the logic they call is modelled as usual (as built, §10.11: the Lean model omits suspend functions outright, so there are no `step` definitions) |

### 10.6 Deterministic simulation testing

`clever sim F.clvr --entry f --seeds 1000 [--faults net,clock]`: runs `f` under the seeded
scheduler for each seed (and with fault-injecting oracle models: dropped/reordered/delayed
messages, clock jumps), evaluates every law and `assert` of the program on each run, and
prints the first failing seed with a replayable command. A C build with `-DCLEVER_SIM`
gives the same results for the same seed (tested), so long simulations run natively.

### 10.7 Proven, tested; tests; stages

Status: schedule-independence of structured code rests on the capture rules (tested);
the coroutine transformation is tested (differential: a `suspend` program with one task
equals its synchronous version); the C executor is trusted and tested under TSan.
Tests `tests/cases/conc_*`, `tests/sim/` (a bank-transfer actor system with a planted
interleaving bug that `clever sim` must find within 1,000 seeds), `err_conc_*` (spawn
outside scope, `&mut` captured by two tasks, a capability `&`-captured by two tasks,
`share()` of a captured value in a task, borrow sent to an actor, suspend call from
logic, `par(x)` with one component). The C executor runs the `conc_*` cases under TSan,
including `ActorRef`s dropped concurrently from several workers. Files (planned; as built `Clever/Flow/Coro.lean`, `Clever/Flow/Executor.lean`,
`runtime/clever_rt.c` and `Clever/Cli/Sim.lean`): `Clever/Core/Coro.lean`,
`lib/std/{task,sched,actor,channel}.clvr`, `runtime/clever_sched.c`, `Clever/Cli/Sim.lean`.

| Stage | Content |
|---|---|
| C1 | parallel `let` (needs only v1 runtime) |
| C2 | `suspend fun`, coroutine transformation, `scope`/`spawn`/`await`, seeded scheduler |
| C3 | actors, channels, per-task budgets |
| C4 | `clever sim`, fault models, `-DCLEVER_SIM` |
| C5 | C work-stealing executor |

### 10.8 Status (stream `concurrency`, 2026-11-11)

**Built** on interp, C, wasm-c and the Lean model (wasm-direct skips: frames and the
scheduler are heap allocations):

- **C1, parallel `let`.** `par(e1, ..., en)` as specified, with these details. Elab writes
  component `k` into a one-element cell `par$rK: Array<T, 1>` and leaves a `par for`
  without sources over the component index; `ParOutline.outlineParLet` checks each
  component (no assignment, `&mut` borrow or write of an outer place, no `return`, no
  nested `par for` or parallel `let`, no non-`pure` extern reached) and outlines it into
  `f$$parK(k, &mut cells.., captures..)`, which Lower runs through `Inst.par` like a
  `par for`; `Moves.lean`'s par-body rule refuses heap work (reads through `&` are
  allowed, §10.9). (The "no nested `par for` or
  parallel `let`" check was dropped on 2026-11-12: nested fork-join, §10.4, §10.9.) `val (a, b) = par(..)` binds
  the components directly, so they may be arrays and records; `par(..)` as a value is a
  tuple, and tuples hold scalars (v1 §4), so a tuple-valued `par` has scalar components.
  The model is the left-to-right reading, so the Lean model runs it.
- **C2, `suspend fun`, `scope`, `spawn`, `await`.** Parsed as contextual words (`scope { }`
  and `spawn { }` are calls with a block argument). `Task<T>` is a record `Task$T` holding
  the task's id; a task returns a scalar or `Unit`; it cannot leave its scope (the scope's
  value may not contain one; a scope whose last statement is a `spawn` has value `Unit`).
  Captures (`Core/Tasks.lean`): written → `&mut`; a scalar of the parent's own → copied at
  the spawn; anything else → `&`; a capability is exclusive even when only read. Lending is
  checked over the whole function, every loop body taken twice (the second copy is the next
  iteration): while a scope is open an exclusive capture is not captured by another task,
  used by the parent or declared again; a `&` capture is not written or captured
  exclusively. `share()` of a captured heap value inside a task is an error; moving an
  owned flat heap value into a task and a `&mut` capture of one are built (2026-11-12,
  §10.11); a `&mut` capture of a record holding heap values is *not implemented yet*. `return` inside `spawn` or `scope` is an error. `Effects` infers `suspend` and
  refuses calls of suspend functions from logic and from `partial fun`.
- **§10.5 as built, a deviation.** The coroutine transformation is a **Flow** pass,
  `Clever/Flow/Coro.lean`, run at the end of `Lower.lowerProgramWith`, not a Core pass:
  Core keeps the scheduler operations as calls of externs (`clv$scopeBegin`,
  `clv$scopeEnd`, `clv$await$T`, `f$taskK$spawn`, `clv$start$A`, `clv$send$A$m`,
  `clv$channel$new`, `clv$chsend$T`, `clv$chrecv$T`), and every suspend function becomes
  `f$new` (allocates the frame: a header, its `alloca`s, one save slot per local a step may
  read before writing it) and `f$step(frame, s) -> {0 done, 1 progressed, 2 blocked}`. A
  step restores those locals, dispatches into the structured code by point ranges (each
  list that holds points jumps over its prefix; an `ite` takes the branch holding the
  point), and saves them before a pending return. A local written once, at the top of an
  instruction list, and read only after that in the list needs no slot: no suspension point
  and no resumed entry lies between the write and the reads. The ghost code of a suspend
  function (SPEC-v2 §1.3) is dropped: a resumed step skips the ghost blocks before its point,
  and saving their locals would make ghost code observable. The scheduler is not `lib/std/sched.clvr` but generated Flow
  (`Clever/Flow/Executor.lean`): a task table, `splitmix64` over the runnable tasks in id
  order, blocked tasks woken whenever any task makes progress, and the new trap
  `deadlock` when none is runnable (§0.3 rule 7). Since it is ordinary Flow, the
  interpreter, C and wasm run the same schedule for the same seed. An exported
  `suspend fun f` is the plain export `f(..)`, which runs `f$seeded(seed, ..)` (seed from
  `--seed S` on `clever run`, `clever c` and `clever wasm`; default 0).
- **C3, actors and channels.** `actor class A(var f: T, ..) { fun m(..) }`
  (`Core/Actors.lean`) is the record `A` of its state plus members `A$m(f: &mut T, ..,
  params..)`, ordinary logic functions; `A(..).start()` is an `ActorRef<A>` (record
  `ActorRef$A`, the actor's task id); `r.m(args)` in a suspend fun posts a message (scalar
  arguments and results, moved; a borrow parameter is an error) and suspends until the
  actor has handled it; an actor handles one message per poll, in mailbox (global FIFO)
  order. Actors live until the end of the scheduler run (no reference counts: an
  `ActorRef` is an id, and the run frees every actor at its end), which replaces the atomic
  count of §10.2. `Channel<T>(capacity)` for scalar `T`, `send` / `receive` suspend while
  full / empty; channels also live until the end of the run.
- **C4, `clever sim F --entry f [--seeds N] [--from S] [--expect V] [args]`.** Runs the
  entry for each seed on the interpreter; a run fails if it traps (a helper's `requires`
  is the assertion) or, with `--expect V`, if its output is not `V`; prints the first
  failing seed and the `clever run .. --seed S` that replays it. Every C and wasm build is
  the deterministic simulation (the `-DCLEVER_SIM` of §10.5 is their only mode).
- **Tests.** `conc_parlet`, `conc_tasks` (with a synchronous twin), `conc_actors`
  (an actor, a channel pipeline, a deadlock) against `tests/models/expects/concurrency.py`;
  `conc_nested` (§10.9); `err_conc_*` (`par(x)`, a component assigning or allocating,
  a nested `par for` writing the enclosing body's local, zipped chunks of one root, a
  recursive component writing the function's `&mut`, spawn outside a
  scope, `&mut` captured by two tasks or in a loop, the parent using or writing what it
  lent, a capability captured by two tasks, `share()` of a captured value, a borrow sent
  to an actor, logic and `partial` calling suspend, `scope` outside a suspend fun, a task
  leaving its scope, `return` in `spawn`); `tests/sim/run.sh`: `clever sim` finds the
  planted bank bug within 1,000 seeds and the seed replays on the interpreter and
  natively, the atomic bank passes 1,000 seeds, every `conc_*` call gives its expected
  value for 200 seeds, interp / C / wasm agree seed by seed on a schedule-dependent
  program, and parallel `let` runs under ThreadSanitizer on the pthread pool.

**Not built:**
- ~~**C5**, the C work-stealing executor~~: built 2026-11-12, §10.11, first as a multi-core
  executor with one lock and a FIFO queue; since 2026-11-25 (`4413ee98`) it is work
  stealing (Chase-Lev deques per worker), §10.11. No reference count is shared between
  tasks yet, so none is atomic.
- Per-task heap budgets and stack (`spawn(heap = ..)`); every task shares the program's
  heap limit, and frames count against it.
- `--faults` and the `Clock`/`Net` oracle models (they need effects §4.4's models),
  evaluating laws on each run.
- ~~Task results, message arguments and results, and channel elements other than
  scalars~~: flat heap values (`Bytes`, `String`, `Buf<T>` of a scalar) built 2026-11-12,
  §10.11; records, arrays, tuples and recursive enums are not;
  suspend functions with `requires`, type parameters or recursion; members that suspend;
  ~~writing the types `Task<T>`, `ActorRef<A>`, `Channel<T>` in source~~ (built
  2026-11-12, §10.11); ~~`net.split()`~~ (built: `Net.split` in `Clever/Prelude/io.clvr`, §4.4).
- When several tasks trap with different reasons, the reason the interpreter reports
  depends on the schedule (that a trap happens does not).

### 10.9 Nested fork-join and the work-stealing runtime (stream `par`, 2026-11-12)

**Front end** (`Core/ParOutline.lean`, `Core/Recursion.lean`, `Core/Elab.lean`).

- `ParOutline` no longer refuses a `par for` or parallel `let` inside a body, nor one
  reached through a call. Outlining recurses: the body of `f$$parK` is rewritten in turn,
  so a nested construct becomes `f$$parJ` called from `f$$parK`. The arguments and chunk
  sources left in the enclosing body are rewritten with that body's capture modes (a
  variable captured by the outer body is a `&` parameter there), and the outer modes are
  restored after the inner body is outlined; so the ownership checker checks every level.
- **Recursion.** `Recursion.check` refuses a recursive call only inside a `par(gpu) for`
  body. A body outlined from a member of a recursive group joins the group
  (`Func.recGroup`) and carries the measure: every member's `decreases` gets one more
  component, `2^32` for the written functions and `2^32 - d` for a body at nesting depth
  `d`, over the same parameters (every outlined body of a recursive function receives the
  by-value parameters its measure reads, as extra captures). A call into a body keeps the
  written components and lowers the last, so it always passes; a call from a body back
  into a member compares the written components exactly as the direct call did (on
  equality the last component is `2^32`, not below `2^32 - d`), so it traps `recMeasure`
  exactly when the sequential call would. Lower's guard and the Lean model's
  `decreasing_by` treat the outlined bodies like any other member.
- **Zipped `chunks(n)`.** Elab accepts up to three `chunks(n)` sources (SPEC-v1 §10.1);
  `ParOutline` emits, per source in order, its length, size and count (`n = 0` traps
  `division by zero`), then for every source after the first `[0][count != count0]`
  (trap `index out of bounds` exactly when the counts differ), then the loop over the
  first count passing one `sub` per source.

**C runtime** (`runtime/clever_rt.c`, the interface of SPEC-v1 §10.4 unchanged). A pool of
the calling (root) thread and `CLEVER_THREADS - 1` workers (default: the online CPUs),
started on first use, parked on a condition variable when no root runs. Each thread owns
a fixed Chase-Lev deque (1024 entries) of tasks; a task is `(fn, ctx, lo, hi, grain,
done)` in the stack frame of the call that forked it, so a fork allocates nothing.
`clv_par_for(count, ctx, fn)` on a pool thread runs `[0, count)` by **lazy binary
splitting**: while more than a grain is left and its deque holds fewer than
`CLEVER_SLACK` tasks (default 8), it pushes the upper half and continues with the lower
half; otherwise it runs one grain and checks again. A thread joining a task that was
stolen runs other stolen tasks until it is done (no blocking). Idle workers steal from
random victims. So a fork costs a push and a pop when nothing is stolen, and a call deep
in a recursion while every thread is busy (the deque already has slack) costs a size
check and direct calls: the sequential fallback below the grain size is decided at run
time from the observed load, not from a fixed depth. Grain: `max(1, count / (threads *
8))`, so a parallel `let` forks per component and a flat `par for` per grain as before.
A second host thread entering while a root runs gets a sequential run. Results are
deterministic: the components cannot race (§10.2, SPEC-v1 §10.2), and the meaning is the
sequential reading; the only schedule-dependent outcome is *which* trap ends a trapping
run, unobservable as before.

**Other targets.** The interpreter and the Lean model run the sequential reading. wasm-c,
wasm-direct and JS run it sequentially too (`thunk(ctx, 0, count)`: no wasm threads in
v3, and the JS target is single-threaded), which the meaning allows.

**Tests.** `tests/cases/conc_nested` (all seven targets): fork-join Fibonacci, a tree sum
with checked additions, a component whose recursive call does not decrease, mergesort
over zipped chunks (with scratch buffers of the wrong length), zipped sources of
different sizes and counts, N-Queens by a `par for` in a recursive function, a `par for`
in a `par for` body directly and through two calls, a parallel `let` and a `par for`
inside components; models in `tests/models/expects/concurrency.py`. `err_conc_nested_write`,
`err_conc_zip_alias`, `err_conc_rec_mut` (above). The three tests that pinned the old
"no nesting" error (`err_par_nested`, `err_par_nested_call`, `err_conc_par_nested`) are
removed: their programs are legal now and their shapes run in `conc_nested` (`nest`,
`nestCall`, `mixed`). `tests/par/run.sh` (now a section of `tests/run.sh`) runs
`conc_nested` through `tests/par/nested_driver.c` at sizes that fork deeply, on 1, 2, 16
and all threads, with and without ThreadSanitizer, against the sequential build.

**Parallel radix sort** (2026-11-18, `bench/forkjoin`). For U64, up to 64 chunks of
size ceil(n/64) use independent LSD radix sorts, counting all eight digits in one
pass and skipping constant digits. Six parallel levels merge from one buffer into the
other. Each output chunk uses a co-rank search to find its input cursors and merges with
ties from the left. The sixth level writes back to the original buffer.

On 10M U64s (2026-11-18, `bench/forkjoin/run.sh 7`, paired runs in both orders
on the 18-core M-series host), the original mergesort took 921–954 ms on one
thread and 165–178 ms on 18. The new sort took 247–249 ms and 68–69 ms, or
0.92–0.98× and 1.78–1.88× the paired Rayon `par_sort_unstable` times. Both
drivers replenish the input outside the timer. In the same session, the 18-thread
stage measurements were 18 ms for the leaves, 29 ms through the first merge and
56 ms through the second. A later trial on 18 threads measured 14.6–17.0 ms for
the two-way sort, 17.0–18.2 ms for the four-way prototype and 30.2 ms for Rayon.
The benchmark keeps the two-way sort. The `psort_matches_sequential` law is tested
by `clever test`, and `run.sh --check-psort` compares both runtime builds with
sequential `qsort` over 20 lengths and four input patterns.

**Measured** (2026-11-12, `bench/forkjoin/run.sh 7`, the 18-core M-series host: 6
performance and 12 efficiency cores, load below 8 under the bench lock; best of 7; Clever
through `clever c` + `clang -O3` on this runtime, Rust 1.98.1 `--release`, LTO, rayon 1.12;
the same algorithm and cutoff on both sides; results checked equal):

| Program | Clever 1 thr | Clever 18 | speedup | rayon 1 | rayon 18 | speedup | Clever/rayon at 18 |
|---|---|---|---|---|---|---|---|
| fib 30, a fork per call | 6.08 ms | 0.67 ms | 9.1x | 9.08 ms | 0.82 ms | 11.1x | 0.81 |
| fib 35, a fork per call | 67.9 ms | 6.60 ms | 10.3x | 101.0 ms | 6.92 ms | 14.6x | 0.95 |
| fib 35, sequential below 22 | 20.5 ms | 1.22 ms | 16.8x | 14.3 ms | 1.03 ms | 13.9x | 1.19 |
| mergesort 1M U64 (join above 8192) | 52.8 ms | 8.63 ms | 6.1x | 51.2 ms | 8.71 ms | 5.9x | 0.99 |
| mergesort 10M U64 (above 16384) | 623 ms | 97.5 ms | 6.4x | 598 ms | 91.4 ms | 6.5x | 1.07 |
| 10M U64, rayon `par_sort_unstable` | (as above) | 91.4 ms | | 199 ms | 22.4 ms | 8.9x | 4.08 |
| tree sum, height 22, index links | 3.21 ms | 0.27 ms | 11.8x | 5.72 ms | 0.44 ms | 13.0x | 0.62 |
| tree sum, height 24, index links | 12.9 ms | 1.14 ms | 11.3x | 23.0 ms | 2.06 ms | 11.2x | 0.55 |
| tree sum, height 24, rayon over `Box` enum | (index links) | 1.28 ms | | 35.2 ms | 3.97 ms | 8.9x | 0.32 |
| tree sum, height 22, recursive enum (D4) / rayon `Box` enum | 29.0 ms | 2.36 ms | 12.3x | 9.35 ms | 1.18 ms | 7.9x | 2.00 |
| tree sum, height 24, recursive enum / rayon `Box` enum | 112 ms | 12.8 ms | 8.8x | 48.4 ms | 4.67 ms | 10.4x | 2.73 |
| the same, height 22, shared `Leaf` cells and slabs (2026-11-13) | 6.11 ms | 0.95 ms | 6.4x | 8.06 ms | 1.19 ms | 6.8x | 0.80 |
| the same, height 24 (2026-11-13) | 27.6 ms | 3.71 ms | 7.4x | 32.3 ms | 3.92 ms | 8.2x | 0.94 |
| N-Queens 12 (rows 0-2 parallel) | 3.79 ms | 0.28 ms | 13.5x | 4.01 ms | 0.38 ms | 10.5x | 0.73 |
| N-Queens 13 | 22.6 ms | 3.30 ms | 6.9x | 23.5 ms | 3.07 ms | 7.7x | 1.07 |
| N-Queens 14 | 134 ms | 10.4 ms | 12.9x | 132 ms | 10.2 ms | 13.0x | 1.02 |

So on the same programs Clever's fork-join is within about 20% of rayon either way
(0.55x-1.19x of rayon's all-core time): the fork itself is as cheap (fib with a fork per
call is 6.6 vs 6.9 ms) and the scaling is the same (6-17x on 6 P + 12 E cores; mergesort
is memory-bound). The recursive-enum rows (2026-11-12 19:04, load 5.2, best of 5 and 3;
the build cannot be left out of the exported call, so the time is a tenth of
`best(build + 11 sums) - best(build + 1 sum)`) scale as the index-linked tree does
(8.8-12.3x) but are 2-3x slower than rayon over `Box` nodes at any thread count: a Clever
cell is 80 bytes of heap accounting (32-byte header, tag, value, two links) plus the
allocator's 16-byte prefix, a leaf included, against 32 bytes and no leaf allocation in
Rust, so the walk touches about 3x the memory; it is a layout cost, not a fork cost.
Fixed 2026-11-13 (stream `perf`, the last two rows: `bench/forkjoin/run.sh 7`, load 6.0 to
6.8, under the bench lock): a boxed `Leaf` is the shared immortal cell of its variant
(§1.7 D4), so the tree is 2^h - 1 cells instead of 2^(h+1) - 1, and native cells come from
size-class slabs (§2.4 "Allocators"), 64 bytes each with no allocator prefix, laid out in
allocation order. The walk is now 0.80-0.94x of rayon's time on 1 and 18 threads (it was
2.0-2.7x), and the bench's heap accounting needs about 1.3 GiB instead of 2.6 GiB. Single-thread
time fell 4.1-4.7x; the other rows are unchanged within noise. The
other large gap is not the runtime but the algorithm: rayon's
`par_sort_unstable` (pattern-defeating quicksort, in-place) is 4.1x faster than the
top-down mergesort both sides run. `CLEVER_SLACK` was swept (1, 2, 4, 8, 16, 32, 64): 1-2
fork too little in recursions (fib 35: 18-38 ms), 4-8 were best, 8 is the default. Bend 2
is not installed on the host (`command -v bend` is empty), so it is not compared.

**Heap reads in components** (stream `lang-conc`, 2026-11-12). A component or `par for`
body reads captured heap values through `&`, as §2.3 allows: a `Buf`, `Bytes` or a record
holding them, indexed, measured, compared, iterated with `for (x in b)`, passed to `&`
parameters (also through recursive calls), and a `&mut` parameter that the components only
read. `Moves.lean` refuses only heap *work* in a parallel body: an expression of heap type,
which a read never is (a read goes through a place), so a `share()`, a move (and with it a
drop) or an allocation, directly or through a call; the error names which
(`par for bodies may not allocate (they read heap values through `&` but may not allocate,
move, share or drop one: a `share()`; ..)`). No reference count is touched in a parallel
region, so the counts stay non-atomic. Found on the way and fixed: `par for (i, c in
X.chunks(n))` over a `Buf` `X` made `X` unique (§2.3) at each chunk, inside the thunk, so
with `rc > 1` several workers copied the buffer and stored its handle at once (wrong sums
and TSan reports in `conc_heapread.chunked`); Lower now makes every `Buf` source of
`chunks(n)` unique right before the region (where the sequential reading does it, at the
first chunk; with no chunk every source is empty and `reserve(h, 0)` does nothing) and the
views inside the region do not check again. Tests: `conc_heapread` (all seven targets, the
C run also under TSan), `err_conc_par_share`, `err_conc_par_move`.

**Recursive enums in components** (stream `lang-conc`, 2026-11-12, after D4). A component
or body also reads a borrowed recursive enum: the scrutinee of a `when` and the receiver of
a field read, when it is a borrowed variable or a field chain from one, are reads in place
(Lower loads the tag and the fields through the pointer; no count changes), so
`Moves.heapWorkE` no longer counts them as heap work (it still counts a heap value passed
by value, assigned, bound, returned or lent as a temporary, which Lower drops after the
call). So divide-and-conquer over a tree is written directly:

```kotlin
fun sum(t: &Tree, d: U64): U64 = when (t) {
  Tree.Leaf -> 0u64
  is Tree.Node -> if (d == 0u64) sum(t.left, 0u64) + t.v + sum(t.right, 0u64) else {
    val (a, b) = par(sum(t.left, d - 1u64), sum(t.right, d - 1u64))
    a + t.v + b
  }
}
```

**The Lean model** is built from the sequential reading of every parallel `let`
(`ParOutline.sequential`, `Driver.frontendModel`: the components in order, its meaning;
the checks still run on the outlined program, and `par for` bodies are still outlined). An
outlined component receives the tree as a capture and projects its fields with a default
for the other variants, so a structurally recursive function forking on its subtrees would
not be structurally recursive there; its sequential reading is. Tests: `conc_enumtree`
(all seven targets, wasm-direct skips heap programs; the C run also under TSan: a
checked tree sum forking to a depth, a `when` on a subtree through a call, a rose tree of
two mutually recursive enums whose components trap in two ways, where the first in
sequential order is the meaning, a `par for` reading one tree per chunk),
`err_conc_par_enum_share` (`share()` of a subtree in a component). `bench/forkjoin` sums a
recursive enum tree (`enumtree`) against rayon over a `Box` enum (`boxtree`).

**Not built.** Heap allocation in components (the `out of memory` point would depend on the
schedule; it needs per-task budgets, §10.2). The suspend-task executor (C5, §10.11) does
not use this pool.

### 10.10 Automatic parallelism of independent pure calls (design only)

Nested fork-join makes the next step a compiler decision rather than a runtime one:
turning `val a = f(x); val b = g(y)` into `par(f(x), g(y))` when that cannot change the
meaning. Design:

1. **Independence** is already decided by the checks of §10.4: two adjacent `val`s (or
   two arguments of one call, or the operands of a binary operator, all evaluated left to
   right) may run in parallel when neither reads what the other writes (no `&mut`
   argument, no assignment, no capability, `Effects` (§4.3) says neither allocates nor
   calls a non-`pure` extern) and the second does not use the first's result. A pass after
   `Effects` and before `ParOutline` rewrites such a pair into a parallel `let`, which the
   existing outlining and checks then handle; a pair that fails the checks is left alone
   (no error: the programmer did not ask for it).
2. **Traps** keep their meaning: the parallel `let`'s meaning is the left-to-right one, so
   the first trap in sequential order is still the meaning and a parallel run that traps
   aborts, exactly as for a written `par`.
3. **Profitability** is the hard part: a fork costs about the price of a few calls when no
   thread is idle, far more when it splits a tiny computation. Only calls whose cost is
   unbounded or large are candidates: a call into a recursive group (the shape of
   divide-and-conquer), or a call whose static cost (`Flow/ExpandCost`) exceeds a
   threshold measured per target. The runtime's lazy splitting (§10.9) already makes a
   wrong guess cheap when the machine is busy, so the static threshold can be coarse.
4. **Where it is off**: inside `par(gpu)` kernels, in `const fun`/comptime code, under
   `@noauto` (a function attribute to opt out), and on targets that run `par`
   sequentially (no change in meaning, so nothing to gain or lose).
5. **Tests**: every differential case compiled with and without the pass must give the
   same results on every target (the pass only rewrites into constructs with the same
   meaning), plus counting tests of which pairs it rewrote.

### 10.11 The multi-core task executor (C5) and concurrency types (stream `lang-conc`, 2026-11-12)

**Types.** `Task<T>`, `ActorRef<A>` (`A` an `actor class`) and `Channel<T>` may be written
in types, so tasks, actors and channels are passed to suspend functions, held in locals and
records (`suspend fun feed(a: ActorRef<Acc>, n: U64)`, `suspend fun drain(ch: Channel<U64>,
n: U64): U64`, `suspend fun both(t: Task<U64>, u: Task<U64>): U64`). They are the records of
one id that `spawn`, `start()` and `Channel<T>(..)` make, and they never cross an export or
extern boundary (also inside records). Found on the way and fixed: a task assigned to a
variable declared outside its `scope { }` outlived the scope (`var x = spawn {..}; scope {
x = spawn {..} }; x.await()` read a freed frame in the interpreter); assigning a value that
holds a task to a variable the scope does not declare is now an error. Tests:
`conc_types` (interp, C on the executor and under TSan, wasm, JS; the Lean model skips
suspend functions, §10.5; `herd`: four senders and four receivers on a channel of
capacity 1, which exercises the one-waiter wake-ups of both channel keys), `err_conc_task_export`, `err_conc_task_assign_out`,
`err_conc_channel_heap`.

**As built since 2026-11-25** (`4413ee98`; this supersedes the *Scheduling* and *Threads*
bullets below, and the measurements after them were taken before it). `clv_tasks_run` in
`runtime/clever_rt.c` is a work-stealing runtime:

- each worker owns a lock-free Chase-Lev deque of runnable tasks and a one-slot LIFO fast
  path (with delayed stealing), and a global injection queue backs them; idle workers steal;
- a task that blocks waits on a per-key FIFO waitlist (an open-addressing map from wait key
  to waitlist), so a signal wakes only that key's waiters;
- per-task metadata is written once when a spawned task is absorbed and read lock-free from
  a doubling-bucket table;
- timers are a min-heap under their own lock;
- I/O readiness comes from one shared OS reactor, kqueue (`EV_CLEAR`) or epoll (`EPOLLET`),
  with per-fd edge-triggered slots, batched delivery and adaptive parking.

Shared program state (the task table, scopes, mailboxes, channels) is still bracketed by the
task lock (`clv_tasks_lock`/`clv_tasks_unlock`, below), and `CLEVER_THREADS=1` skips the
atomics. The runtime's comment calls this "§10.9 C5"; it is this section. No measurements
of this executor are recorded in this file.

**Executor** (`runtime/clever_rt.c` `clv_tasks_run`; `Flow/Executor.lean`, `Flow/Coro.lean`,
`Backend/C.lean`). The native C build of a program with suspend functions runs its tasks on
the calling thread and `CLEVER_THREADS - 1` more (default: the online CPUs); `-DCLEVER_SIM`
(or `-DCLEVER_RT_SEQUENTIAL`) keeps the seeded scheduler of §10.8, which the interpreter,
wasm, `clever sim` and seed replays use, and `--trap=return` builds always use it. So the C
unit of such a program links `runtime/clever_rt.c`. How:

- **Shared state under one lock.** Every read or write of state several tasks share — the
  task table, scopes, actor mailboxes, a message's `done` word, channels — is generated
  between `clv$sched$lock(s)` and `clv$sched$unlock(s)`, Flow functions that do nothing in
  Flow and that the C backend prints as the runtime's task lock (a test-and-test-and-set
  lock that yields after a short spin). The lock calls take the state pointer: while every C
  pointer parameter was `restrict`, clang without it moved loads of the task table across
  the lock (found as crashes of `bench/tasks` at `-O3` on 4 threads; `tests/sim/run.sh`
  now runs those programs at `-O3`). The state and frame parameters are no longer `restrict`
  (SPEC-v1 §3.4). A task's own frame is touched only by the poll that
  runs it; a parent reads a child's result after `taskDone` under the lock.
- **Scheduling.** Runnable tasks wait in a FIFO queue; each thread takes one, polls it
  outside the lock (`clv$dispatch`) and records the outcome as the seeded run loop does
  (done, runnable, blocked). A task that blocks names what it waits on (`clv$sched$waitid`
  / `waitptr`: a task's end, a scope's end, a channel, an actor's mailbox, a message's
  answer), every change of such a thing is signalled (`clv$sched$sigid` / `sigptr`, and the
  runtime itself for a task's end and its scope), and a signal wakes only the tasks waiting
  on it; a poll whose key was signalled after it looked stays runnable. No task runnable and
  none being polled is the trap `deadlock`, as in the seeded run.
- **Fewer wake-ups** (2026-11-13). A channel has two keys, `keyChan` (an element arrived;
  receivers wait on it) and `keyChanSpace` (a slot freed; senders wait on it), and a signal
  of either wakes the one task waiting longest instead of all of them: one element serves
  one receiver, and a woken receiver that finds the element taken by a task that was not
  blocked blocks again, so an element is never left with all its receivers blocked (each
  send woke one, which takes an element or saw another task take one). A task's end
  signals its scope's key only when it was the scope's last task not done (the runtime
  counts them per scope as tasks are added), so a parent at the end of a scope of n tasks
  is woken once instead of up to n times, each a scan of the task table (`scopeDone`).
  The last signal of each task's and scope's end is kept in arrays indexed by the (dense)
  ids, not hashed. The seeded scheduler ignores keys, so none of this changes a seeded run.
- **Threads.** The helper threads are started on the first run and parked on a condition
  variable between runs (a run on another host thread meanwhile runs alone), so a call
  does not create threads. An idle thread spins on counters that every unlock publishes
  (runnable tasks, polls running, stop) instead of on the lock; no more idle threads head
  for the lock than there are runnable tasks; and every idle thread but one parks. A
  spinning idle thread holds a core, on this hybrid host often a performance core that a
  thread with work then lacks (the 4-stage pipeline on 18 threads ran at half the speed
  it has on 4); and waking a parked thread is a system call, which the polling threads
  never pay: the one spinning thread, when it leaves to take a task, wakes a parked one
  to spin in its place.
- **Heap.** The heap counter is updated with atomic operations (`CLV_HEAP_TASKS`,
  `runtime/clever_heap.h`: the check and the addition are one compare-and-swap).

**What is deterministic.** For a program without actors and channels the result is the
same for every schedule (§10.3: structured tasks, no shared mutation), so the native result
equals the interpreter's for every seed; with actors and channels the native run is *some*
schedule of §10.3 (a seed names one only under `-DCLEVER_SIM`). That a run traps is
deterministic for the former; *which* trap ends it, when several tasks would trap, depends on
the schedule (as for parallel `let`), and so does the allocation at which `out of memory`
happens (§10.2: per-task budgets are not built). No reference count is touched by two
tasks: a task reads its parent's heap values through `&` (`share()` of them is an error),
and a heap value that crosses to another task is unique first (below), so the counts stay
non-atomic.

**Heap values between tasks** (2026-11-12). A task result, a channel element and a
message argument or result may be a *flat* heap value: `Bytes`, `String` or `Buf<T>` of a
scalar `T` (`Channel<Bytes>`, `Task<Buf<U64>>`, `actor class S { fun put(b: Bytes): U64;
fun make(n: U64): Bytes }`). The value is moved, as before; what keeps every block in one
task:

- **A send makes it unique.** `ch.send(v)` and a message `r.m(v)` pass `v` through
  `clv$buf$unique(h, esz)` (`Flow/Heap.lean`, called by Lower before the scheduler
  operation): `h` itself when its count is 1 (or it is immortal), else a copy, and `h`'s
  count is dropped in the sending task. The sender may hold other references to the block
  (`val keep = b.share(); ch.send(b)`), and it drops them on its own thread; the receiver's
  block is its alone. A received value is owned by the receiver.
- **A move into a task makes it unique too.** A flat heap value of the parent's own that
  the task body moves (`val mine = b`, `ch.send(b)`, returning it) is captured by value
  (`Tasks.captures`) instead of `&`: the spawn moves it out of the parent (using it after
  the spawn, or moving it in every iteration of a loop, is the usual "was moved" error) and
  passes it through `clv$buf$unique`, as a send does.
- **An `&mut` loan makes the buffers unique.** A task can exclusively borrow a flat
  heap value or a record containing flat heap values, including nested records. Buffer
  elements can be scalars or fixed arrays of them. At spawn, Lower passes each buffer
  through `clv$buf$unique` and updates its slot before the task runs. A uniquely owned
  block keeps its allocation. This lets the parent's other references be used and
  dropped independently of the task's copy-on-write and growth. The parent gets
  access to the borrowed value back at the end of the scope.
- **Every `await` copies.** Several tasks may await one task (a `Task<T>` is passed to
  suspend functions), so `t.await()` returns `clv$buf$clone(h, esz)`, a new block, reading
  the result without touching its count; the result stays in the task's frame, which the
  frame header marks (word 8), and the scope that frees the frame drops it. A task's result
  is unique when the task ends: its other references were the task's own (a captured value
  cannot be shared, and what it received was unique).
- **An actor's state** may hold flat heap values (`actor class Log(var buf: Buf<U8>, ..)`):
  `start()` makes each heap field unique as the state moves into the actor (Lower), a
  heap message result is made unique in the actor's thread before the sender sees it
  (`Coro.actorStep`: a member may return `buf.share()`), and the run's end drops the heap
  fields of every live actor (`clv$actor$dropstate`, generated per actor, called by the
  executor's `free`). A record holding heap values in the state is not built.
- **Leftovers.** A channel that carried heap values is marked (word 24 of its block); the
  run's end drops the elements nobody received.

The interpreter's leak check (§2.9) holds on every run. Not deep: a record, array or
recursive enum holding heap values is not carried (a recursive enum may share subtrees
with the sender, so making it unique would be a deep copy). Tests: `conc_heapmsg` (results
awaited twice and by sibling tasks, a sender that keeps, reads and drops a reference to
every buffer it sends while the receiver reads and drops its own, a buffer changed after
its send, messages carrying and returning `Bytes`, a channel of `String`s, leftovers, a
buffer moved into a task while the parent keeps a reference, a fresh buffer moved into each
task of a loop, buffers lent `&mut` to tasks that append while the parent shares and
drops its other reference, an actor whose buffer state starts as a buffer its starter
keeps, grows from three tasks' messages and is returned as shares;
interp, C on the executor and under TSan, wasm, JS; `tests/sim/check.py` runs it for seeds
0-199), `err_conc_channel_heap` (a channel of a recursive enum), `err_conc_msg_record`,
`err_conc_task_record`, `err_conc_move_used`, `err_conc_move_loop`, `err_conc_mut_heap_record`, `err_conc_actor_heap_record`. With `clv$buf$unique` replaced by the identity in the generated C,
TSan reports races on the `keepdrop` shape; with it, none.

**Tests.** The `conc_*` cases run natively on the executor in the differential run, also
under ThreadSanitizer; `tests/sim/run.sh` runs `tests/sim/workers.clvr` (four tasks
reporting to an actor, a three-stage channel pipeline) and the atomic bank on 1, 4 and 16
threads with and without TSan and under `-DCLEVER_SIM`, 20 runs each, and the
`bench/tasks` programs at `-O3` on 1, 4 and 18 threads; seed replays build with
`-DCLEVER_SIM`.

**Measured on the single-lock FIFO executor** (before `4413ee98`; 2026-11-13 04:17, `bench/tasks/run.sh 5`, the 18-core host (6 P + 12 E
cores), load 6.2 before and 6.5 after, under the bench lock; best of 5; Clever through
`clever c` + `clang -O3` on this executor, `sim` the seeded single-thread scheduler
(`-DCLEVER_SIM`); Rust 1.98.1, tokio 1.54.1 `rt-multi-thread`, fat LTO, the same
algorithms over bounded `mpsc` channels (a multi-consumer channel is an `mpsc` receiver
behind an async mutex); results checked equal on all five; "before" is the executor of
2026-11-12, measured then at load 7):

| Program | sim | Clever 1 thr | Clever 18 | speedup | tokio 1 | tokio 18 | speedup | Clever/tokio at 18 | before: Clever 18, /tokio |
|---|---|---|---|---|---|---|---|---|---|
| crawl: 20,000 pages, 16 crawlers, an actor, 2 channels, ~2 us a page | 48.2 ms | 41.9 ms | 39.5 ms | 1.1x | 41.6 ms | 54.8 ms | 0.8x | 0.72 | 33.1 ms, 0.62 |
| crawl, ~0.2 us a page | 12.2 ms | 6.03 ms | 17.7 ms | 0.3x | 5.34 ms | 13.7 ms | 0.4x | 1.29 | 20.8 ms, 1.51 |
| pipeline: 4 stages, 20,000 items, ~2 us a stage | 152 ms | 161 ms | 43.2 ms | 3.7x | 161 ms | 87.0 ms | 1.8x | 0.50 | 76.1 ms, 0.92 |
| fan-out: 2,000 tasks of ~20 us | 42.0 ms | 41.0 ms | 2.60 ms | 15.8x | 42.7 ms | 2.75 ms | 15.5x | 0.94 | 2.69 ms, 1.05 |
| fan-out: 20,000 tasks of ~0.2 us | 260 ms | 3.92 ms | 6.22 ms | 0.6x | 7.70 ms | 7.44 ms | 1.0x | 0.84 | 10.1 ms, 1.12 |

The two runs of the table a minute apart differ by up to 25% on 18 threads for the rows
bound by the one lock (tiny fan-out 6.44 / 6.22 ms against tokio 9.27 / 7.44; the 0.2 us
crawl 19.2 / 17.7 against 13.8 / 13.7), so the old and new executors were also compared
side by side (2026-11-13 04:20, load below 7, both binaries from one generated C file
and the same runtime source but for the executor, ten interleaved rounds of best-of-5 on
18 threads, median): crawl ~2 us 33.0 -> 34.2 ms, crawl ~0.2 us 19.5 -> 19.3 ms,
pipeline 89.1 -> 54.3 ms, 20,000 tiny tasks 8.45 -> 6.12 ms (tokio 9.77), 2,000 tasks of
20 us 3.05 -> 2.88 ms; on one thread every row within 2%. So: independent tasks scale like
tokio's (fan-out of 2,000 tasks 15.8x vs 15.5x), 20,000 tiny tasks are now faster than
tokio on 18 threads as on one (the parent woken once per scope, not per task, and the
task-end signals in arrays), and the pipeline gains 3.7x from its 4 stages because the
idle threads park (it gained 2.0x while 14 idle threads spun, 3.9x on 4 threads). Where
every message goes through one actor or one channel the single lock dominates on many
threads, as for tokio: the crawler with ~0.2 us of work a page is 3x slower on 18
threads than on 1 and 1.3x behind tokio there, unchanged by this round within the noise
(waking one receiver per element, the run-next slot for a woken task (tried and dropped:
it serialized the pipeline's stages on one thread) and the lock's spin length did not
move it measurably); what would is less shared state per message: per-worker queues and
a lock per channel and per actor instead of one. The seeded scheduler (`sim`), which
picks among all runnable tasks, is 65x slower than the executor on 20,000 tasks: it is
the reference, not a runtime.

**Not built.** Records, arrays, tuples and recursive enums as task results, message
arguments and results and channel elements, and moved into a task at its spawn; `&mut`
captures of records holding heap values, and records holding heap values in an actor's
state; a lock per channel or actor (one lock orders all shared state; the polls themselves
run in parallel). Work stealing and per-worker queues, once on this list, are built since
2026-11-25 (above).

**Per-task heap budgets** (`spawn(heap = ..)`, §10.2) are not built, and with them heap
allocation in parallel components (§10.4, §10.9). Both need the allocating task known at
every `halloc` and `hfree`: an account per task (its budget and its `heapUsed`), the
current account of each thread set by the executor around each poll (and by the pool
around each component), and the paying account recorded in the block's allocator prefix,
so a block moved to another task is credited back to the account that paid for it when it
is freed; the default budget is half the parent's remaining one, which the parent gets
back when the task ends. That changes the meaning of the two Flow heap primitives on
every target: both interpreters and the proofs that relate them (`InterpFastProofs`), the C
and wasm heap runtime (`runtime/clever_heap.h`) and the JS allocator, which is more than
this stream changed safely. Until then the program's one limit holds across all tasks
(atomically on the executor), so *which* allocation of which task crosses it depends on the
schedule; and a component may not allocate, because components that allocate side by side
can exceed a limit that the sequential reading (§10.4) stays under.

---

### 10.12 Shared state: locked classes and atomics (stream `shared`, design 2026-11-13)

*`apps/kv` (2026-12-03, `ab788235`):* the key-value server this section uses as its example (`apps/kv/stripes.clvr`, its README) left the
repository; it lives in the clever-redis repository as `legacy/kv`. Its mentions below are
historical, and totals that include it cannot be re-measured in this repository.

**Why.** Share-nothing tasks (§10.2) make every touch of another task's data a message. For a
key-value server with random keys that is most commands: `apps/kv`'s sharded mode
(`--threads N`, one shard per loop, cross-shard commands sent as frames over socket pairs)
peaked at 2 loops (2.79M ops/s with 16-command pipelines on the 18-core host) and slowed
with more (8 loops: 1.66M), while Garnet, whose threads run their own clients' commands on
one shared store, reached 5.5M on 8 cores (Linux VM). Counters, caches, pools, rate limiters,
histograms and the runtime's own queues need the same thing: state that several threads
change in place. This section adds it without a new memory model.

**Surface.**

```kotlin
locked class Shard(var t: Table, var hits: U64) {
  fun get(k: &Bytes, out: &mut Buf<U8>) { .. }     // borrows: the caller waits
  fun put(k: &Bytes, v: &Bytes): Bool { .. }
}

val s = Shard(newTable(1u64), 0u64).share()        // Locked<Shard>: an id, shareable
scope {
  spawn { s.put(b"a", b"1") }                      // takes s's lock, runs on this thread
  spawn { var out = Buf<U8>(); s.get(b"a", out) }
}

val n = Atomic<U64>(0u64)                          // shareable
n.fetchAdd(1u64); n.load(); n.store(5u64); n.compareAndSwap(5u64, 6u64)
```

- `locked class A(var ..) { fun .. }` is an `actor class` (§10.2) whose members run **on the
  calling thread under the object's lock** instead of as messages: `A(..).share()` gives a
  `Locked<A>`, and `r.m(args)` locks, runs member `m` against the state, unlocks and
  returns. It is not a suspension point, so any function may call it (logic and `partial`
  functions too: a locked call is a function of the state, §10.3), not only `suspend` code;
  contracts, laws, invariants and constants may not (Rules, below).
- `Atomic<T>` for `T` in `U64`, `I64`, `U32`, `I32`: `load`, `store`, `swap`,
  `fetchAdd`, `fetchSub`, `fetchAnd`, `fetchOr`, `compareAndSwap(expected, new): Bool`, all
  sequentially consistent.
- `Locked<A>` and `Atomic<T>` are **shareable**: they may be `&`-captured by any number of
  tasks of a scope and passed to and held by suspend functions, tasks, actors and records
  (like `ActorRef<A>`, §10.11); every other rule of §10.2 stands.

**Rules** (as built).

- A member's parameters may be scalars, owned values, `&` and `&mut` borrows of the
  caller's values (the caller waits for the call, so a borrow outlives it); its result is a
  scalar, `Unit`, `Bytes` or a `Buf` of scalars. A member is a plain `fun` (no `suspend`,
  `partial`, `export`, `extern`; §10.2's rule for actor members), so every call ends.
- **No heap block is shared between the state and anything else when the lock is
  released.** The member's glue makes every heap value of the state unique
  (`clv$buf$unique`) after the member returns and before it unlocks, and `share()` makes
  the state's values unique as the object is made. So whatever a member does, also through
  the functions it calls (keeps an argument, returns `state.share()`, writes a share of the
  state into an out-parameter), the caller and the state end up with blocks of their own: a
  count is only touched by the thread that holds the lock or by the task that owns the block,
  and the counts stay non-atomic. A block shared by two fields of one state is copied by the
  rule (a cost, not an error).
- **No lock inside a lock.** A member takes no `Locked<_>` or `Atomic<_>` parameter and the
  state holds none, so no thread waits for a lock while holding one.
- **Not in claims or `par`.** A contract (`requires`, `ensures`), law, loop invariant or
  constant may not use a `Locked<_>` or `Atomic<_>`, directly or through a function it calls
  (a claim over shared mutable state would not be a claim about values), and neither may a
  `par for` / `par(..)` region. The Lean model leaves the functions that use shared state out,
  as it does `suspend` code (§10.5), so the laws of the rest of a file are modelled and proven.
- The state holds scalars, flat heap values and records and arrays of those.
- `Locked<A>` is the record `Locked$A` (a lock word, then `A`'s state), kept where its maker
  keeps it; tasks reach it through `&` (structured concurrency, §10.2, makes the maker
  outlive them, and a borrowed value does not move). Its fields are not readable.
- **Not built:** arrays (and tuples) of locked objects and atomics, like every array of a
  record holding heap values (`apps/kv` keeps its 16 stripes in a record); a locked object
  made from anything but its state written out (`A(..).share()`); `Atomic<Bool>`.

**Semantics.** A locked member call is **one atomic step** of the deterministic scheduler
(§10.3): the member runs to its end with no other task running, exactly as an actor runs one
message. An `Atomic` operation is one atomic step too. So the reference interpreter needs no
lock (a non-suspend call is never interleaved) and the claims of §10.3 extend unchanged: with
only tasks, results are schedule-independent; with actors, channels, locked classes or
atomics, a native run is *some* schedule of the seeded scheduler. Laws see a member as the
logic function it is (`A$m`, with the state as `&mut` parameters, §10.2) and a `Locked<A>`'s
history as a sequence of such calls.

**What is proven, what is trusted.**

- Each member is ordinary Clever: its laws (e.g. `apps/kv`'s table against its `Map` model)
  hold per call. A program whose shared state is `Locked<_>` and `Atomic<_>` behaves as some
  interleaving of whole calls (linearizability is the semantics, not a theorem per program).
- A striped structure (`apps/kv/stripes.clvr`: 16 `Locked<Stripe>`, each `table.clvr`'s
  `Table` with its laws against the `Map` model) holds disjoint keys, because a key's stripe
  is a function of the key (`shardOf`): every command of one key reaches one table, so the
  key space is the union of the stripes' maps. That argument is written here, not yet as a
  law over the stripes' models (a `lib/std/striped.clvr` with it is not built).
- **Trusted** (the assumptions the executor's lock, §10.11, already rests on): the C lock of
  `clv$locked$lock`/`unlock` excludes and orders (acquire/release), and the C compiler's
  `__atomic` builtins are sequentially consistent. Tested by ThreadSanitizer and on the
  seeded scheduler (`tests/sim/run.sh`). The trust report of a C build lists them (2026-11-17,
  stream `std-proofs`): the row `assumed  shared state  N locked members, M atomic
  operations: ...` appears when the module has a `clv$locked$A$m` or `clv$atomic$<op>$<bits>`
  function, with their names as items (`tests/trust/check.sh`, goldens of `shared_locked` and
  `shared_atomic`). Flow, wasm and JS builds run them as plain code on one thread: no row.
- Not claimed: fairness (a lock may starve a thread), progress under a member that runs
  forever (members are total), anything about lock-free structures (not offered).

**Lowering.** `A(..).share()` is the record `Locked$A` with the lock word 0, its heap
values made unique as it is stored (`Lower`). `r.m(args)` is a call of the extern
`clv$locked$A$m(&r, args)` (`Elab`), to which `Flow/Locked.lean` gives its body:
`clv$locked$lock(&r)`, a call of `A$m` with `&mut` places of the state's fields, the state's
heap values made unique, `clv$locked$unlock(&r)`. The two lock functions do nothing in Flow
(every Flow host runs one thread and a call never yields); the C backend prints a
test-and-test-and-set lock (acquire exchange, relaxed spinning, `sched_yield` after 256
spins, release store). `Atomic<T>` is the record `Atomic$T` of one `Buf<T>` cell, never
shared; its operations are the Core slice operation `atomic` on the cell, lowered to the
Flow functions `clv$atomic$<op>$<bits>` (`Flow/Atomic.lean`), plain operations in Flow and
`__atomic_*` builtins with sequential consistency in C (wasm keeps the Flow bodies). The
optimizer never inlines the lock and atomic functions.

**Tests.** `shared_atomic` (every operation on U64, U32, I32 and I64 against a Python
model, and sums from three tasks) and `shared_locked` (members with scalar, borrowed, owned
and out-parameter heap arguments and a heap result, on one task and from three; a buffer
kept by the state and changed by the caller afterwards) on every host;
`tests/sim/shared.clvr` (fetch-add and compare-and-swap counters and a locked ledger from four
tasks) natively on 1, 4 and 16 threads, at -O3, under ThreadSanitizer and on the seeded
scheduler, 20 runs each, against the interpreter; `apps/kv`'s TCP tests on the striped
table. Errors: `err_shared_atomic_field`, `err_shared_atomic_type`,
`err_shared_locked_field`, `err_shared_locked_start`, `err_shared_locked_nested`,
`err_shared_locked_state`, `err_shared_locked_array`.

**Stages.** S1 `Atomic<T>` and S2 `locked class` are built as described. S3 (a striped
map in `lib/std` with its law) is not built; `apps/kv` has its own stripes. S4: `apps/kv`
`--threads N` runs N event loops on 16 locked stripes (`apps/kv/README.md` has the
measurements against Garnet, Valkey and the share-nothing `--shards N`).

## 11. js: JS target, unsafe code, assembly validation

Owner: `js`.

### 11.1 The 32-bit limb legalization

The existing `Target.wgsl` (only `bv 32` and `bv 1`; 64/128-bit split into 32-bit limbs)
is **renamed `Target.w32`** (shared with WGSL later, §5.8) and gains `ptr` (32-bit) for JS;
`bv 8/16` widened with masking as for wasm; `bv 64` as `(lo, hi)` and `bv 128` as four
32-bit limbs; `mulhiU 32` expanded through 16-bit halves; division and shifts on limbs.
No new legalization file: `Clever/Flow/LegalizeLimb.lean` is already generic in the limb
width (`LimbOps.bits`), so J1 extends it with the missing cases and instantiates it at
32; the proofs of §6.2 are stated over the generic `LimbOps` and shared. The rename
updates `clever flow --target`, and `clever wgsl` fails as §5.8 says. (*Superseded:*
`clever wgsl` prints WGSL compute shaders since, §5.8 status.)

### 11.2 The JS printer

`clever js F.clvr -o f.mjs` prints the `w32`-legalized Flow as an ES module: locals as
`let` numbers kept in `uint32` range (`>>> 0`), `Math.imul` for the low product, memory as
one growable `ArrayBuffer` with a `DataView` (little-endian), structured control as
labelled blocks/loops, traps as `throw new CleverTrap(reason)`, the heap runtime (§2.4)
as the same Lower-generated helpers plus a JS free-list allocator, `par for` sequential.
Exports take and return `number` for widths ≤ 32, `bigint` for `U64`/`U128` (split into
limbs at the boundary), `Uint8Array` for `&Bytes`/`Bytes` (copied in and out). The JS
target is a portability target: its speed is measured against wasm-c and reported, never
tuned at the expense of clarity.

| Backend row | |
|---|---|
| interp | runs the `w32`-legalized module too (as it runs wasm-legalized Flow), so legalization is differentially tested in the reference |
| C, wasm-c, lean | unchanged |
| js | `tools/difftest.py` target `js` (node), every program |

### 11.3 Required tests

Every `tests/cases`, `examples` and `lib/crypto` program on the `js` target, bit-identical
(traps included); exports with `bigint` and `Uint8Array`; `w32` legalization lemmas in
`LegalizeProofs.lean`.

### 11.4 Unsafe code: permission tokens, fractional permissions, refinement

```kotlin
unsafe fun bufPush(p: RawPtr, perm: Perm, v: U8): Perm      // perm: the right to touch [p, p+n)
```

*As built (§11.7), the operations take the pointer and the token explicitly:*
`alloc(n): (RawPtr, Perm)`, `free(p, perm)`, `load<T>(p, off, perm)` and
`store<T>(p, off, v, perm)`. The design below writes them `load<T>(off)` and
`store<T>(off, v)`; read it with the as-built signatures.

- `unsafe fun` and `unsafe { }` blocks may use `RawPtr` and its operations
  (`load<T>(off)`, `store<T>(off, v)`, `alloc(n)`, `free`), which no safe code can.
- **Permission tokens**: `Perm<p, n>` (and its fractional form `Perm<p, n, q>`, `q` a
  positive rational ≤ 1) is an **erased affine ghost value**: every `load`/`store` needs
  a token covering the bytes (full for `store`, any fraction for `load`); `alloc` returns
  `Perm<p, n, 1>`, `free` consumes it; tokens split and join (`perm.split(at)`,
  `join(a, b)`, `frac(q)`). Tokens are affine (`Ty.isAffine`, §0.8 F2, §2.3: moved, never
  shared or copied, checked by the ownership checker extended to affine non-heap types in
  `bytes` B1), which makes this separation logic: holding a full token is exclusive
  access. Tokens erase at Mono (§6.3).
- **Fractional permissions model RC**: a heap block with `rc = k` has its permission split
  in `k` fractions; `rc == 1` implies the holder has the full permission, so the in-place
  update of COW (§2.4) is sound. This depends on §2.3's rule that every `&mut` view is
  created only after the block is made unique: a view of a shared block would hold write
  access with only a fraction of the permission.
- **Refinement proofs**: an unsafe implementation is proven to refine a safe model:
  `law refines_push(m: Buf<U8>, ...): abs(bufPush(...)) == m.push(v)` with an abstraction
  function from (memory, token) to the model. The Lean model of unsafe code runs over an
  explicit memory `Mem := Nat → UInt8` with tokens as predicates over it.
- **Target**: rewrite the heap runtime's `Buf<U8>` helpers (§2.4, today Flow generated by
  Lower) as an unsafe Clever module `lib/std/unsafe/buf.clvr`, prove push/get/len/drop refine
  `Array UInt8`, and have Lower call it; then the trust report's `heap runtime refines
  model` becomes proven for those operations.
- Stages: U1 syntax, typing and erasure of `unsafe`/tokens; U2 the Lean memory model and
  token predicates; U3 the `Buf<U8>` refinement. The lockfile records every `unsafe` block
  (§8.4).

### 11.5 Assembly translation validation (feasibility)

Target: the `@hw` intrinsic functions (SPEC-v1 §8) and small straight-line hot loops on
AArch64. Use a Lean AArch64 semantics (LNSym, Apache-2.0, covers the SHA/AES instruction
classes; else a minimal subset written for this), symbolically execute the `clever asm`
output of one function and the Flow, and prove equality with `bv_decide` per basic block.
**Feasibility gate**: the SHA-256 compression function with SHA2 instructions validates
within 10 minutes. If it fails, record the result in §15 and stop; assembly stays trusted
(through clang) as today.

### 11.6 Files and stages

Files (planned): `Clever/Flow/LegalizeLimb.lean` (extended), `Clever/Backend/Js.lean`, `runtime/clever_rt.mjs`,
`Clever/Core/Unsafe.lean`, `Clever/Backend/LeanModel/Mem.lean`, `lib/std/unsafe/`,
`Clever/Asm/*.lean`, `tests/{js,unsafe,asm-tv}/`. Never created: `Clever/Core/Unsafe.lean`,
`lib/std/unsafe/` (the buffer module is `lib/std/src/mem/unsafe_buf.clvr`, the prelude
`Clever/Prelude/unsafe.clvr`), `Clever/Asm/` and `tests/asm-tv/`.

| Stage | Content |
|---|---|
| J1 | rename `wgsl` to `w32`, `w32` legalization completed in `LegalizeLimb` with lemmas, interp on it, `clever wgsl` disabled (§5.8; re-enabled since as a WGSL printer) |
| J2 | JS printer, difftest target |
| J3 | unsafe U1–U3 (U1 after poly P2) |
| J4 | assembly validation feasibility |

### 11.7 Status (stream `js`)

**J1 built.** `Target.wgsl` is renamed `Target.w32` (`clever flow --target w32`). The w32
legalization is two passes of the existing rewrite (`Clever/Flow/Legalize.lean`): the wasm
pass (`bv 1/8/16` widened, `bv 128` split into `bv 64` pairs, `mulhiU 64` kept), then
`w32Cfg`, which splits every `bv 64` into `(lo, hi) : bv 32` with the same `LegalizeLimb`
definitions at limb width 32. So a `bv 128` is four 32-bit limbs and the wasm
`__clever_udivmod128` helper is itself split; `mulhiU 64` is the high pair of a 4-limb
product, `mulhiU 32` stays one instruction (the JS printer computes it exactly with two
float products below 2^48, the interpreter natively), signed ops and `sext` at 64 bits are desugared
first. In the second pass a `par` becomes a call of its body over the whole range (JS runs
`par for` sequentially), and the counts of `copyBytes`/`fillBytes` and the size of
`halloc` are their low limb (`halloc`: `2^32 - 1` when the high limb is not zero, which
exceeds every heap limit the target accepts; a heap limit of 4 GiB or more is refused).
The interpreter accepts `bv 32` counts and sizes. `clever run --target js` interprets the
w32 module. Lemmas in `LegalizeProofs.lean`, section "The `w32` limb width": add, sub,
mul (for both high-product expansions at 16-bit halves), the six comparisons, shifts and
bitwise ops on 32-bit-limb pairs, and the agreement of the 32-bit limb operations with
`Interp.binNat` (`proofs/legalize_audit.lean` requires them). Not proved, as for the
64-bit limbs: rotates, division, the 4-limb high product, and that the emitted
instructions compute what the lemma's operations compute. `clever wgsl` failed with
`WGSL is not built in v3 (SPEC-v3 §5.8)` at the time; that message is gone, and `clever wgsl`
prints WGSL since (§5.8 status).

**J2 built.** `clever js F.clvr -o f.mjs` (`Clever/Backend/Js.lean`, runtime
`runtime/clever_rt.mjs` printed into the module). The module exports `CleverTrap` and
`instantiate(imports)`, which returns `{ exports, memory, api }`: `exports` in the w32 ABI
(one number per 32-bit limb, several results as an array; this is what
`tools/wasm_run.mjs` drives, like a wasm instance, when its SPEC JSON has a `"js"` key; the
tool has no `--js` flag), `api` the typed API of §11.2 for
exports whose parameters and result are `Bool`, integers, `&Bytes`, `&mut Bytes`, owned
`Bytes` or `Unit` (other exports are raw only). The layout is `[16 bytes unused][data
segments][stack, Limits.stack bytes][__heap_base: host buffers][heap from the end of memory
at the first allocation]`, as on wasm32; the heap is size-class free lists with the
§2.4 accounting. The JS pipeline is optimized like wasm but without loop expansion, the
heuristic inliner, and `inline fun`s whose Flow body costs more than 60 instructions
(`Optimize.Options.inlineCap`): with 32-bit limbs that code is four times larger, and
V8 needed over 6 GB to compile the expanded ed25519 module. The cost of an `inline fun` is
counted with the `inline fun`s it calls inlined (`Optimize.inlinedCost`), so no generated
function exceeds what V8's optimizing tier accepts (60 KiB of bytecode). Inside the
module every value is a JS `int32` (unboxed in V8); the sign-sensitive operations read
`x >>> 0`, the exports convert to and from the `uint32` w32 ABI, memory is capped at 2 GiB
so every address is a non-negative `int32`, rotations by constants are inline, and a
function returns its extra results in instance variables `R1`, `R2`, … (no array per
call); no `bigint` is on a hot path. `node f.mjs FN ARGS...` runs the module as a script:
it prints what `clever run F.clvr FN ARGS...` prints (exit 3 after a trap), for the exports
of the typed API. Speed (`bench/js/`, docs/perf/JS.md, host, node 24, one thread): JS
is 1.6x to 45x the time of the same source on wasm-c; against @noble 2.4 it ties on
SHA-256, wins on BLAKE2b (0.94x), SHA3-256 (0.59x) and Keccak-f (0.54x), and loses on
X25519 (1.74x) and Ed25519 verify (5.1x), whose 64-bit field code runs as 32-bit limbs
while @noble uses `bigint`. difftest's `js` target runs
every program (traps compared with the interpreter's reason, exactly), and the optional
`interp-w32` target runs the interpreter on the w32 module (`tests/js/run.sh` runs it on
the programs with limbs, narrow and signed widths, the heap and `par for`). Node runs with
a 60 MB thread stack where the hard limit allows it, for 10^4-deep recursion.

**J3: U1, U2 and the proof half of U3 built.** `Clever/Backend/LeanModel/Mem.lean`
holds the memory model `Mem := Nat → UInt8` (64-bit fields, copies, frame lemmas) and
permission tokens `Perm` (a byte range with a fraction `num / den`) as predicates:
`store8`/`store64` take a proof that the token is full and covers the bytes, so code
written with them cannot write without the right. A `World` (memory, allocation frontier,
the handle of every live reference) gives each reference the token `1 / rc` of its block,
and the invariant `Inv` says each mortal block's `rc` counts its references, blocks are
disjoint and below the frontier, `len ≤ cap < 2^40`. `tok_full_iff`: a reference's
token is full exactly when it is the only reference (fractional permissions model RC,
§11.4). The `Buf<U8>` operations of `Clever/Flow/Heap.lean` and Lower's push are
transcribed over it (`push` writes in place only with the full token, else through
`reserve`'s copy; `share`; `drop`; `len`; `get`), and proved to refine `Array UInt8`:
`push_self` (`abs (push i v) i = (abs i).push v`), `push_other` (every other reference
keeps its value, copy-on-write included), `push_inv`/`share_inv`/`drop_inv` (the
invariant is kept), `share_abs`, `drop_abs`, `len_refines`, `get_refines`; only
`propext`, `Classical.choice`, `Quot.sound` (`tests/unsafe/check.sh`). The model's
allocator is a bump allocator (addresses are unobservable) and the `flags` field is not
modeled.

**U1 built (stream `lang-effects`, 2026-11-12).** §0.6 ordered U1 after poly P2 (generic
`data`); generic records and enums are on `main` (§3 status), so it is no longer blocked.
- `unsafe fun f(..)` (also `export unsafe fun`, `unsafe partial fun`) and the expression
  `unsafe { .. }`. Only unsafe code may call an `unsafe fun` (`` `f` is an `unsafe fun`: call
  it from unsafe code ``) and use the operations below; outside it they are refused.
- `RawPtr` (`Ty.rawPtr`): an address, a Flow `ptr` (8 bytes in memory). A value like any
  other (parameters, locals, results, record fields, tuple components), never across an
  export or extern boundary. Its operations, in unsafe code only, are written as calls:
  `alloc(n): (RawPtr, Perm)` (a zeroed heap block, `halloc`; traps `out of memory` like it),
  `free(p, perm)` (`hfree`; consumes the token), `load<T>(p, off, perm)` (borrows `&Perm`),
  `store<T>(p, off, v, perm)` (needs `&mut Perm`, the full permission: a `&Perm` is refused),
  `offset(p, k)`; `T` an integer type of at most 64 bits or `RawPtr`, little-endian. Core
  `SliceOp.rawAlloc/rawFree/rawLoad/rawStore/rawOffset`; Lower emits `halloc`, `hfree`,
  `load`, `store`, `addr`; nothing is checked at run time (an access outside a live block is
  undefined: the interpreter stops with an error, not a trap). Secrecy (§9): no secret
  address, offset or size, no secret stored into unsafe memory.
- `Perm` (`Clever/Prelude/unsafe.clvr`): a capability of the standard prelude, so it is affine
  by the capability rules (moves checked, never copied, shared or constructed by safe code;
  unsafe code mints one with `Perm()`), with the attenuations `perm.split(at): (Perm, Perm)`
  and `a.join(b): Perm`. Its model has no field, so a token occupies no memory and no code
  reads it (erased in effect; Mono does not remove the zero-size parameters). It carries no
  range or fraction: `Perm<p, n, q>` and the checks that a token covers the bytes touched
  are the Lean model's (`Mem.lean`, U2), not the type checker's.
- `lib/std/src/mem/unsafe_buf.clvr` (one directory: a package is the files of its directory, §8.1):
  §2.4's `Buf<U8>` alloc, len, cap, get, share (splits the token), drop (consumes it),
  reserve and push as unsafe Clever, tested against the built-in `Bytes` on every target
  (`tests/cases/unsafe_buf.clvr`: lengths, capacities and contents after every push, a second
  reference kept across copy-on-write). The refinement statements are U3's theorems about
  the transcription in `Mem.lean` (`push_self`, `push_other`, `get_refines`, `len_refines`,
  `drop_abs`, the invariant lemmas); that the module follows the same rules is tested.
- Tests: `tests/cases/unsafe_raw.clvr` (bytes, a linked list through `load<RawPtr>`, split
  and join, signed values) and `unsafe_buf.clvr` on interp, C, wasm and JS; `err_unsafe_*`
  (operations outside unsafe code, calling an `unsafe fun` from safe code, a token used after
  `free`, a second holder, minting outside unsafe code, `store` through `&Perm`, `RawPtr` at
  an export, a secret offset).

- `b.resizeUninit(n, fill)` (2026-11-16, §2.2): a `Buf` operation of unsafe code only
  (`` `resizeUninit` leaves slots unfilled: use it in `unsafe { .. }` ``), `resize` in the
  reference semantics, the added slots unfilled in compiled code when the elements hold no
  heap values. Restricted that way because a slot of a heap element type is dropped with
  the buffer and must hold a value. `HashMap.fillSlots` used it for a day and went back to
  `resize` (§17.11): an unfilled slot that safe code can reach (there, through a public
  field) gives different results on different targets, so `resizeUninit` belongs only where
  every slot is written before anything can read it.
  `tests/cases/unsafe_resize_uninit`, `err_unsafe_resize_uninit`.

**Not built:** the Lean model of unsafe code (U2's memory model is not wired to the
emitter: a program with unsafe code reports `skip: unsafe code` in the Lean column); Lower
calling `lib/std/src/mem/unsafe_buf.clvr` instead of the Flow helpers of `Clever/Flow/Heap.lean` (the
switch is worth making when the emitted module's Lean model runs over `Mem`, so that U3's
theorems are about the code Lower calls; until then it would change every heap program's
code and trust report for no proof); the trust report's `heap runtime refines model` row and
the lockfile's record of `unsafe` blocks; `frac(q)`.

**J4 not attempted.** LNSym (`leanprover/LNSym`, main) needs Lean v4.35.0 and its own
dependency set, while Clever is on v4.34.0, so it cannot be a dependency of this package
without a toolchain change; the validation would be a separate project that consumes
`clever asm` output and the Flow of `@hw` functions. Assembly stays trusted (through
clang), as today.

---

## 12. (removed) application port

This section specified an application port as v3's acceptance test. The port is not part of
this repository: it lives in its own project, and this file no longer depends on it. The
section number is kept so that the cross-references of §15 and the appendices still resolve;
nothing in v3 waits on it. v3's acceptance is §13 alone.

---

## 13. Acceptance and order of work

A stage is done when its required tests pass on every backend it names, `tests/run.sh`
and `tests/run.sh --no-opt` pass, and, for features motivated by existing code, the rewrite
of that code is merged and is plainer (SPEC-v2 §0.3 rule 4). Readability rewrites:

| Stream | Rewrite that must get plainer |
|---|---|
| data | trap-on-malformed helpers in `lib/crypto` decoders (Ed25519 point/scalar decoding) return `Result` |
| poly | `lib/crypto/src/zk/pasta.clvr` field ops through `operator fun` and a `Field` trait; v2 `module` stays for constants |
| effects | `clever run` drivers that fake I/O through exports become `main(io)` programs |
| script | `tools/gen_poseidon2_consts.py` deleted (comptime) |
| gpu | `examples/par_hash.clvr` GPU form uses `elements()` and captures instead of copying tables into chunks |

Order (columns run in parallel; a row is roughly a week of one stream, an estimate):

| Step | data | bytes | poly | effects | wave 2 / 3 |
|---|---|---|---|---|---|
| 0 | foundation F0–F7, F3b | models, interp heap | models, SCALE vectors | models | `metal` kickoff lands; trust T1, script S1 |
| 1 | D1 enums, `when` | B1 `Buf`, `Bytes` | P1 generic funs | E1 fragments | trust T2, kernel K0 |
| 2 | D2 `T?`, `Result` | B2 limits, arenas | P2 generic data | E2 externs, `main` | gpu G1–G2, trust T3–T4 |
| 3 | D3 ergonomics | B3 `Map`, strings | P3 traits | E3 `cap class` | packages PK1–PK3, script S2–S3, js J1–J2 |
| 4 | D4 recursive enums | B4 accessors | P4 templates, P5 derive | E4 interop | gpu G3–G4, concurrency C1–C2, kernel K1 (after GATE0.md) |
| 5 | | | P6 closures | | packages PK4–PK5, concurrency C3–C5, trust T5–T6, script S4–S6, js J3–J4, kernel K2–K4 |

---

## 14. Not in v3

Stated so that nobody builds them by accident and reports can say "refused" or "deferred"
rather than "missing":

- **Proving the direct wasm emitter** (withdrawn, §0.4); new features in it (frozen).
- **wgpu** (the WGSL printer has no host runtime, §5.8); threadgroup memory and barriers in
  user kernels (race freedom across barrier phases is not designed yet); GPU atomics beyond
  the recognised `U32` monoids.
- **Trait objects, associated types, higher-kinded types, specialisation, blanket impls,
  implicit conversions, subtyping, inheritance, exceptions, reflection** (THESIS refusals
  and DESIGN §9.1 "deliberately not taken").
- **Stored references and lifetimes**; borrows inside data; returning borrows.
- **Non-local exits from lambdas**; closures stored outside P6's defunctionalised form.
- **Self-hosting compiler passes in Clever** (DESIGN §2.2 "may later"): no stream owns it.
- **Package registry, key-based namespaces and the transparency log** (specified §8.7;
  needs a registry).
- **Floats in consensus code** (DESIGN §10).
- **Threads in wasm**; heap allocation inside parallel regions (§2.3, §10.4).
- **Bounded/refinement types in the surface** (SPEC-v2 §0.2 reasoning unchanged).
- **Language-model-based tooling** in the compiler (law explanations are templates, §7.7).

Removed from this list since it was written, because they were built:
- **WGSL and CUDA code**: `clever wgsl` (§5.8 status) and `clever cuda` (§5.12).
- **Hash maps**: `HashMap`/`HashSet` in std (§17.11). Their iteration order is unspecified
  but deterministic (slot order, the same for the same seed, hasher and history of
  operations); the ordered `Map`/`Set` of §17.1 remain the default.
- **Run-time CPU feature dispatch**: a function that reaches a hardware path is printed twice
  and dispatches once on a probe (`clv_hw_aes()`, `Clever/Prim/Hw.lean`).

---

## 15. Amendments

A change to this contract is a commit `spec: <what changed>` that edits the section and
adds a dated line here, as in SPEC-v1 §17 and SPEC-v2 §11. The owner of a section amends
it; §0 is amended by whoever needs a cross-stream change, with every affected owner named
in the commit.

- 2026-11-10: first version (stream `spec3`). DESIGN.md §0, §2.3, §5, §8, §14 and ROADMAP.md
  (Gate 3, risks) updated for §0.4 and the Metal-first decision.
- 2026-11-10 (`data`): §1 as built in D1–D2: `T` → `T?` where `T?` is expected; `?.`
  flattens an optional member; `when` on Bool/integers; `unwrapOr` is eager;
  `discriminant`/`fromDiscriminant` for every field-less enum; the Core nodes are
  `construct`/`cases`/`variantField`/`unwrapFail` (no `Expr.tag`, no binder); the Lean
  encoding of §1.4. Not built yet: F0, F3, F3b (the hook files; the data code sits in
  `Elab.lean`/`Lower.lean` like the v2 features), F2 for the other streams' types, F4
  except `TrapReason.unwrap`, F6 (enums at export/extern boundaries are rejected with
  `not implemented yet` until the harness and the boundary validation exist), D3, D4, the
  `refAssert` before `variantField` (§1.5), and the 65,537-variant error test (the
  parser takes 35 s on such a file).
- 2026-11-11 (`bytes`): §2.4 states the growth and copy rules exactly (a copy for uniqueness
  keeps the capacity; capacity 0 is the shared empty block; `cap ≥ 2^40` traps), the cells
  of owned heap bindings (the drop flag is the empty block left by a move), the wasm-c
  allocator (size classes from the end of memory) and how the ABI functions are emitted;
  §2.9 uses `Expr.sliceOp` with `SliceOp.buf*` instead of an `Expr.bufOp` node and has
  Lower emit drops (no `Drops.lean` in B1); §2.12 records what B1 built and what remains.
- 2026-11-10: revision after two adversarial reviews (soundness and buildability; stream
  `spec3fix`); every accepted defect is fixed in place and Appendix C logs each one,
  with a one-line rationale for each rejection. ROADMAP.md week 4 now targets Metal.
  Affects every owner; the larger changes: §0.8 (F0, F2 Core nodes, F3b), §2.3–§2.6
  (moves, COW at view creation, arenas, header, iterative drops, trap reset), §4.4–§4.8
  (affine capabilities, export ABI in model mode, guarded externs, Substrate adapters),
  §5.4 (fixed-tree reductions), §5.7 (Metal floats), §6.1, §6.5, §8.1, §9.2, §10.2, §12.
- 2026-11-10: `effects` (§4.13 status). Amended: the guarded axiom of an extern `ensures`
  is `∀ args r, f args = .ok r → P` (§4.7): a result exists only when the extern's
  `requires` held (its model checks them first), so it is guarded as specified and is
  satisfiable whatever `P` is (`f` always trapping is a model), hence never a source of
  inconsistency; `@noabort(strict)` is a bare-word attribute argument (the lexer accepts
  `@name(word)`); extension functions and capability members are the Core functions
  `R$m` / `C$m`; contracts see capability parameters as their model, which is how
  `ensures` states STF laws until `Post<..>` lands.

- 2026-11-10: §3.7 (stream `poly`): a `decreases` measure cannot trap and calls no function
  (it was "may call logic functions outside the SCC"); the measure check runs before the
  callee's `requires`; recursion restrictions (`inline`, `@hw`, `par for`, `requires`)
  written down. The Lean model packs a lexicographic measure into one `Nat`
  (`m1 * 2^(w2+..+wk) + .. + mk`), which orders exactly like the tuple.
- 2026-11-10: §3.2, §3.3 (stream `poly`, P1): Mono runs at the end of Elab (before
  Ownership, which therefore checks instances); instance names, C symbols and Lean names
  written down; the allowed type arguments; literal arguments are elaborated after the
  expected type; the polymorphic-recursion rule made precise.
- 2026-11-11: §5 (stream `gpu`, G1, §5.11): the error format of the kernel profile is
  `line:col: kernel fun f: <rule>` at the declaration (the rule names the callee); the
  profile also rejects heap allocation; `elements()` is a source of parallel loops only and
  is defined by its desugaring; captures are parameters and local aggregates of the
  enclosing function (a pointer derived before the loop is an error); naming a source's
  root in a `par(gpu)` body is an error, as for `par for`.
- 2026-11-11: §5.3, §5.7 (stream `gpu`, G2): the host's Metal toolchain 27.1
  (metalfe-32023.921.6) accepts all three of `-fno-fast-math`, `-fmetal-math-mode=safe`
  and `-ffp-contract=off`; the AOT route passes all three. The stub embeds the MSL source
  as well as the metallib (for reading; the runtime ignores it when a metallib is present).
- 2026-11-11: §5.4, §5.5 (stream `gpu`, G3 part): reductions are elaborated to ordinary
  Core (no `Expr.parReduce` Core node; the AST has one), so the Lean model is the
  desugared loop rather than `Clever.treeFold`; the tree is computed with a stack of
  subtrees, which equals the level-by-level tree (argument in §5.11); `combine` must have
  no trap site by effect inference; one `elements()` source and word-sized monoid fields
  for now.
- 2026-11-11: §3.4, §3.11 (stream `poly`, P3 core): the representation of trait methods
  and impls as generic functions and their instances, the Lean class shape (every field
  `Except Trap`), and the status of §3 written down.
- 2026-11-11: §3.2, §3.11 (stream `poly`, P2): until Mono a generic type at arguments is
  `Ty.adt name args` (a generic record too; `Ty.record` keeps no arguments, so F2's `args`
  on `record` is not needed); Mono then makes one instance per use, the record
  `Ty.record "Pair<U32, U64>"` or the enum `Ty.adt "E<U32>" []`, whose `DataDef` has
  `instOf = (generic, args)`. An instance renders as its generic (`Pair(1, 2)`,
  `E.V(3)`). The Lean model emits one parametrised `structure`/`inductive` per generic type
  and an instance is that type applied (`Pair UInt32 UInt64`), so the `.mono` theorems of
  generic functions over generic types stay `rfl`. A generic enum has no repr type and no
  `fromDiscriminant`; type parameters of a type take no bounds.
- 2026-11-11: §3.5, §3.8, §3.9 (stream `poly`, P4): templates are specialised by Elab, not
  Mono. A template's body is checked once at its definition, with its function parameters
  standing for no function; a call site elaborates a copy `t$tplK` of it whose function
  parameters are bound to the functions its lambdas became, `outer$lam<line>_<col>`
  (captures first, then the lambda's parameters; when the caller is generic, both are
  generic in the caller's type parameters and Mono instantiates them). Copies are memoised
  by (template, type arguments, lambda functions), so a recursive template calls its own
  copy. A lambda's body is elaborated where it is written and its captures are computed on
  Core like a `spawn` body's (§10.2). There is no `Expr.lam` and no `Ty.fn` in Core, so the
  Lean model sees the copies and lambda functions as ordinary first-order definitions:
  laws are stated about uses of a template, not about the template (the higher-order
  form of §3.8 and its `.mono` link are not built). A `once` parameter's rules are checked
  on the template's syntax; a template with one is rejected if it reaches itself.
- 2026-11-11: §3.4 (stream `poly`, P3): an associated constant is a method without receiver
  (`const W: U64` declares `W()`; an impl's `const W: U64 = e` defines it) read as `T.W`, so
  it is not a constant expression. A trait law is stated once per plain impl, as the law
  `Tr.law<H>` with `This` = `H`, and an impl proves it with `law name proof by ..` (no
  claim: the trait's); the generic statement over a class is not emitted. A generic impl's
  methods are generic functions named like their instance at the written head,
  `Tr.m<Box<T>>`, and it gets the trait's default bodies as methods of its own; Mono finds
  the impl by matching the head (`Program.genericImpls`), and the Lean model emits it as an
  instance with the impl's binders, before the functions that use it. In a trait's default
  bodies and laws an unqualified call of one of its (or its supertraits') methods is that
  method (`compare(this, o)` is `this.compare(o)`, `empty()` is `This.empty()`).
- 2026-11-11: §3.4, §3.6, §3.11 (stream `poly`, P5 part): `Ordering`, `Eq` and `Ord` (with
  impls for integers and `Bool`, which call the built-in operators) live in
  `Clever/Prelude/ord.clvr`, embedded in the compiler, not `lib/std/{prelude,ord}.clvr`; a
  program gets it when it names `Eq`, `Ord` or `Ordering` or derives a trait and declares none
  of the three, so other programs are unchanged. `trait Ord: Eq` has only `compare`; `l < r`
  is `Ord.compare(l, r) == Ordering.Less` (and so on) for a type with an `Ord` impl, `l == r`
  is `Eq.eq(l, r)` for one with an `Eq` impl; integers and `Bool` keep the built-in operators,
  and an enum without an impl keeps structural `==`. `@derive` is expanded on the surface AST
  (`Core/Derive.lean`) into ordinary impls.
- 2026-11-11: §8 (stream `packages`, §8.9): what a program of a package contains (the
  entry file and what it reaches; other files' laws are checked where they are written);
  the `pkg::name` naming; workspace manifests for single files that import packages; the
  content hash covers `[link]` C files; the lock's line format and the interim definition
  hash until §6.4; the outcome of PK2's opacity test (the module system hides bodies from
  every kernel tactic; `native_decide` is accepted and stays `proven-native`).
- 2026-11-11: §6.10 (stream `trust`): T1, T4, part of T2 and the `@budget` part of T5 built
  as recorded there (C size: `$CC -O3 -c` and `size`);
  `clever trust --target wasm` is the `wasm-c` route (`wasm-direct` names the frozen
  emitter); the report is also written by `clever c|wasm --trust-report R`, and
  `--no-env` omits the machine-dependent identities; §6.4's hash choices written down
  (instances, type parameters, groups, laws, data names, leaf `repr`).
- 2026-11-11 (`script`): §7.1, §7.3, §7.4, §7.5, §7.6, §7.7 record what S1-S6 built
  ("As built" paragraphs) and §7.9 what is not built. Changes to the contract: a constant
  initializer may call any function except an extern, a capability member and a
  non-comptime `partial fun` (v2 allowed only `const fun`s; `err_gen_arg_not_const` now
  uses a `pure extern`), and a constant computed through a comptime function has no
  `#guard` in the Lean model; a macro returns `Bytes` until `String` exists; the "Core hash"
  invariance of `fmt` is tested on the Lean model text until §6.4's hash lands.
- 2026-11-11 (`data`, §1.8): D3, and enums, `Option`,
  `Result` and value classes at export boundaries with the harness support of F6. Changes to
  the contract: a value class is a one-field record in Core and Flow (the representation of
  `T` in Flow and the ABI is not built); its invariant is checked by the generated `C$new`
  (constructions) and `C$$ok` (export parameters, a `Requires` with `boundary`), and the
  host checks of an export are part of its wrapper, so they also run on internal calls;
  inside a member or extension function a field hides a constant of the same name; `==` is
  structural on records as well; defaults are elaborated per call in a scope of the
  earlier parameters' temporaries, and a borrowed parameter cannot have one; extension
  receivers with type arguments are written in full (`fun Array<U32, 4>.sum(&this)`).
- 2026-11-11 (`v3c-effects`): §4.7, §4.13. A satisfiable extern contract (`exists by`) is
  modelled as `opaque f.host : Except Trap {r // f.pre args = .ok () → f.post args r}` rather
  than a value subtype: the foreign function may still trap, the opaque needs no `Nonempty`
  witness (its default is a trap), and the existence proof `f.satisfiable` is a law that the
  clause theorems mention, which keeps a law that uses an unproven contract from being
  `proven`. A member's host symbol is `@symbol("sym")` on the member until string literals
  exist. `--trap=return` (§2.4) returns the status from a wrapper export that writes its
  results through a last pointer parameter; the statuses are 1 overflow, 2 division by zero,
  3 index out of bounds, 4 shift, 5 unreachable, 6 precondition, 7 overlap, 8 loop measure,
  9 recursion measure, 10 unwrap, 11 out of memory, 12 deadlock, 13 boundary (an invalid
  value at an export boundary, §1.3), 14 stack overflow (native C, §2.5) and 255 "trapped, reset
  required"; the heap ABI functions (`clv_bytes_new`, ...) keep their signatures and return 0
  after a trap. `--heap=host` is a wasm-c option only (on native C there is no Substrate
  allocator). Building in host mode drops the program's laws: they are about the model.
  The standard capabilities are a compiler prelude (`Clever/Prelude/io.clvr`) rather than
  `lib/std/cap.clvr`, because every program with a `main` needs them without a package
  dependency; they are *world* capabilities, whose members run the host on every target,
  model mode included (§4.9's "model mode always" for the interpreter's `Io`), while the Lean
  model uses their model functions. `main(io: Io)` borrows its `Io` (the parameter is
  `&mut Io`), and the host symbols of the standard members are `clever_io_*`. An `&Bytes`
  argument of an extern is `(ptr, len)` as in v1. `Post<..>` exists only as the projections
  `f(args).result` and `f(args).after.q` of a call written in a law.
- 2026-11-11 (`concurrency`): §10.8 records what C1-C4 built. Changes to the contract: the
  coroutine transformation is a Flow pass (`Flow/Coro.lean`) and the scheduler generated
  Flow (`Flow/Executor.lean`), not Core and `lib/std/*.clvr`; a new trap `deadlock`;
  `ActorRef` is a task id with run-scoped lifetime instead of an atomically counted heap
  value; a tuple-valued `par(..)` has scalar components (destructuring takes any); a scope
  whose last statement is a `spawn` has value `Unit`.
- 2026-11-11 (`bytes`, stream `v3c-bytes`): `for (x in b)`, the `T?` reads and buffer
  comparison are surface desugarings (§2.12); `compareTo` returns `I32`; `for ((k, v) in
  m)` parses and is rejected with `not implemented yet` until `Map`.
- 2026-11-11 (`kernel`): §9.7 records what was built. Deviation from GATE0.md's "Kernel
  design for Gate 1": the kernel is Gate 0's semantic first-order calculus over words (a set
  model; every rule proved sound against it), not BendTT with `Lit` and accelerators, so §9.5
  holds without agreement lemmas and the kernel admits no axioms (the funext question of
  GATE0.md does not arise). §9.3 K2: the Clever proof language has one tactic, `bv`; every
  existing Lean proof text now starts with `lean:`. New status word as in §9.6:
  `proven (clever kernel)`.
- 2026-11-11 (`kernel`, second pass): §9.7 adds the kernel recheck of cached certificates
  (`clever prove` caches the solver's certificate, never a verdict, and the kernel rechecks
  it on every run), `clever kernel bench` and `bench/compiler/bench_checker.py` with host numbers
  (34 laws, 5.66 s of kernel time; Bend's `defs_12800` 0.283 s in the same session; no ratio,
  the inputs are not comparable), compile time without proofs unchanged (0.995, identical C),
  and `fromCore` refusing `suspend` functions (found by `clever kernel diff` on
  `tests/cases/conc_tasks.clvr`, which landed with §10).
- 2026-11-11 (`bytes`, `v3c-bytes`): `String` is a builtin type erased to `Bytes` after Elab
  (`Core/Strings.lean`, `Func.hostSig`) rather than a library value class, until value
  classes over heap fields exist; its Lean model is `Array UInt8` (no `isUtf8` field yet);
  `T?` of a heap type is rejected (`not implemented yet`) except `String.fromUtf8(b)` as the
  operand of `?:` / `!!`, because optional heap values are not dropped yet; `b.isUtf8()`
  added; `${..}` holds no string literal.
- 2026-11-11 (`bytes`, `v3c-bytes`): `Map`/`Set` are generated Clever functions over a byte
  buffer of sorted entries (`Core/MapGen.lean`), not `lib/std/map.clvr` over
  `Buf<Pair<K, V>>` (no generic records, no heap or record `Buf` elements yet); scalar keys
  and values only; `Set.add`/`remove` return whether the set changed; the Lean model of a
  map is its bytes, so the `Clever.Map` model of §2.9 and its lemmas are not built.
- 2026-11-11 (`js`): §11.1, §11.7: `w32` is the wasm legalization followed by a second
  limb split, so `bv 128` is four limbs through `bv 64` pairs; `par` is a sequential call
  and byte counts and heap sizes are `bv 32` on w32; the JS module's ABI and typed API
  (`instantiate(..).exports` / `.api`) written down; the JS pipeline keeps calls (no loop
  expansion, no heuristic inlining, `inline fun`s above 60 Flow instructions stay calls).
- 2026-11-11 (`js`): §11.4, §11.7: U2 and the refinement proofs of U3 are built over a Lean
  transcription of the heap helpers before U1 (the surface) exists; a reference's
  permission is the fraction `1 / rc` of its block. J4 recorded as not attempted (LNSym
  needs Lean v4.35.0).
- 2026-11-11 (`js`): §11.1, §11.2, §11.7: `mulhiU 32` stays one instruction on w32; the JS
  module keeps values as `int32` inside (the w32 ABI stays `uint32`), caps memory at 2 GiB,
  counts `inline fun` costs transitively for the cap, and runs as a script
  (`node f.mjs FN ARGS`); the speed against wasm-c and @noble is reported in
  docs/perf/JS.md. U1 stays blocked on poly P2.
- 2026-11-11 (`core-gaps`): §1.8, §3.11: defaults on generic functions (a trailing run of
  parameters, positional arguments only, as every generic call), on enum variant fields and
  on generic records and variants; `==` on generic records; the comparison operators on
  arrays (lexicographic). A `String`, `Map` or `Set` record field is now rejected like a
  `Bytes` one (`not implemented yet: heap values in records`): it was accepted and never
  dropped (a leak the interpreter reported only at run time).
- 2026-11-11 (`core-gaps`): §2.12: heap values in records (records holding `Bytes`,
  `String`, `Map`, `Set` or such records), with moves, in-place field reads, and drops of
  each handle slot as a cell of the owning scope; `Ty.isHeap` keeps meaning "a handle", and
  `RecordEnv.handleOffsets` / `isHeapRecord` (on the record environment, as §0.7's
  `Ty.isHeap env` intended) say where a record's handles are.
  `m.update(k) { v -> .. }` on maps (§2.8) as a generated template per map type. `Bytes` and
  `String` map and set keys, with their own layout (§2.12), not a `Buf<Pair<K, V>>`.
  `Show` (§3.4, §3.6, §2.7): the trait and its integer and `Bool` impls are the compiler
  prelude `Clever/Prelude/show.clvr`, not `lib/std/show.clvr`, and its method appends to a
  buffer (`show(&this, out: &mut Buf<U8>)`) rather than returning a `String`, so nested
  values render without intermediate strings; `Buf`, `Map`, `Set` and `Result` fields are
  not derived yet.
- 2026-11-11 (`scoreboard`): §0.3 rule 8, the speed guard: `bench/scoreboard.py` times
  every crypto workload (SHA-256, SHA-512, BLAKE2b, SHA3-256, X25519, Ed25519 verify,
  ML-KEM-768, Poseidon2, the Pasta fields, the Vesta MSM and fixed-base MSM, one thread)
  for Clever at several checkouts and, with `--competitors`, the state of the art in its
  fastest configuration; results in docs/perf/SCOREBOARD.md. Its first run found one
  regression of more than 5% between the start of wave 1 and now, bisected to 37aa90b
  (`sched: keep the input order unless an item would stall`): SHA3-256 1.17-1.19x and
  ML-KEM-768 1.10-1.21x slower, while the same commit made X25519, the Pasta multiply
  throughput and the Vesta MSM 6-10% faster; wave 2 and wave 3 changed no row by more
  than 5%. The fix belongs to the Sched owner and is not made here (SCOREBOARD.md states
  the cause). Not covered yet: the threaded MSMs, the Metal kernels, SHAKE and SHA3-512.
- 2026-11-11 (`suite`): §0.3 rule 9, two test tiers. `clever run F --calls CALLS` runs many
  calls on one elaboration (per call: `>>> CODE NOUT NERR MS` and what `clever run F fn args`
  prints); `tools/difftest.py` batches the interpreter calls with it and runs programs in
  parallel (same table with `-v` as before on all 524 programs; 609 s instead of 1096 s
  for `--jobs 6` on a loaded host, 40% less CPU); `tests/run.sh` runs its sections in
  parallel (`tools/run_sections.py`) and takes `--tier land|full` (`tools/tiers.py`, mapping
  documented in tests/README.md). Not built: a result cache keyed by the binary's and the
  program's hashes (task item 4), which would let an unchanged (program, target) pair skip a
  rerun; the Lean model already runs one process per program.
- 2026-11-11 (`interp-fast`): new §6.11, the fast interpreter
  (`Clever/Flow/InterpFast.lean`): a register bytecode translated once per function, an
  unboxed register file, fuel per basic block, superinstructions, exact by falling back to
  the reference for every call it does not finish. It is the default of `clever run`,
  `clever script`, comptime and the difftest/fuzzer `interp` column; `--interp=spec` runs
  the reference, `--interp=check` compares the two in every part (the new difftest column
  `interp-spec` and fuzzer target `ispec`), `clever run --stats` reports instructions and
  time. `Clever/Flow/InterpFastProofs.lean` proves the word paths of the common ops equal
  `binNat` (audited by `proofs/check.sh`). Not built: the comptime row of the trust report
  (§6.11.6), the simulation proof and `@[csimp]` switch (§6.11.7, the plan), the lemmas for
  128-bit shifts, rotations, signed ops and division.
- 2026-11-12 (`core-gaps`): §3.4, §3.6, §3.11: traits with marker type parameters
  (`trait Codec<F>`, one trait per marker argument list), `Codec<F>` in the compiler prelude
  `Clever/Prelude/codec.clvr` (not `lib/std/`), SCALE for integers, `Bool` and `Compact<T>`, and
  `@derive(Codec<F>)` on records, enums, value classes and generic types; a derived enum's tag
  is one byte (its discriminant) in every format, since no format defines `encodeTag` yet.
- 2026-11-12 (`core-gaps`): §3.11: the laws of `Eq` and `Ord` are stated in the traits, so
  every impl carries them as tested laws (proofs not built); `clever test` generates sum types.
- 2026-11-12 (`core-gaps`): §16.9.4, §3.11: `Eq`/`Ord` for arrays, tuple comparisons,
  unqualified trait methods in impls, associated constants in constants; `clever fmt` keeps
  `if (c) !x`.
- 2026-11-12 (`core-gaps`): §16.9.3, SPEC-v2 §3.1: a `const fun` calls any logic function;
  compile-time evaluation runs Mono first.
- 2026-11-12 (`core-gaps`): §16.9.2, SPEC-v2 §3.1: `type E = T` members of modules.
- 2026-11-12 (`core-gaps`): §16.9.1, SPEC-v1 §4.2: tuples hold any value generic code
  holds; a tuple with a non-scalar component is the record `Tuple$n`.
- 2026-11-12 (`core-gaps`): §2.10, §2.12: the `Clever.Map` model is a standalone Lean module
  with its laws proven; the generated Lean model of a program does not use it yet, so the
  compiled map is linked to it by tests.
- 2026-11-12 (`gpu`): §5.7 as built for the CPU targets: the reference semantics is the
  soft float of `Clever/Prim/SoftFloat.lean` (not Lean's `Float`, so nothing float is
  trusted on interp or the model), JS runs floats through runtime helpers on limbs, the
  surface and `@consensus`/`--consensus` are stated; `@fast` is not built.
- 2026-11-12 (`gpu`): §5.7 G4 measurement: the host's GPU (Apple M5 Max) flushes F32
  subnormals to zero in safe math mode, so deterministic kernels reject F32 `+ - * fma`
  and keep comparisons (on the bits), sign operations, bits and conversions. §5.4, §5.11:
  `par(gpu) reduce` runs every grain in one launch, each thread folding an aligned block of
  `max(1, 1024 / G)` grains, the block values in a heap buffer; `clv_metal_alloc` memory is
  mapped for the GPU once. Measured: max of 2^24 `U64` on the GPU went from 27-28 ms to
  1.3-2.0 ms, ahead of the 18-thread CPU (2.1-2.3 ms in the same processes).
- 2026-11-12 (`gpu`, user decision): §5.7, §5.9, §5.11, A17, risks: F32 stays exact IEEE
  on every target, Metal included. Kernels no longer reject F32 `+ - * fma / sqrt`: each is
  the hardware operation plus an integer test of the bits, else an exact integer routine,
  bit-identical to C with subnormals. `err_gpu_flt_{add,div,sqrt}` became the positive
  case `gpu_flt_arith`; bench/gpu (n-body) measures the cost.
- 2026-11-12 (`gpu`, user decision): §5.7, §5.10, §5.11, §8.2: the planned `@fast`
  annotation is removed in favour of the type `FastF32` (native fast math on Metal, IEEE on
  the CPU targets; explicit `.fast()`/`.exact()`; rejected under `@consensus`; no `Eq`/`Ord`;
  no law over it) and `~ulp N` expectations. No `FastF64` (the GPU has no `F64`).
- 2026-11-12 (`vscode`): §7.6 as built: formatting, semantic tokens, completion, signature
  help, references and rename in `clever lsp`, warnings as diagnostics; the index records
  bindings; the VS Code extension `editors/vscode`.
- 2026-11-12 (`lang-data`): §1.8, §2.3, §3.7: D4 built. A boxed field is chosen by
  mentioning any enum whose declaration is in progress (so mutually recursive enums box
  where the cycle closes), not only the enum being declared; cells are allocated after all
  fields are evaluated, in field order; structural recursion accepts any enum parameter
  (one position for the group) and a `share()` of the field for a by-value parameter;
  `==` on a heap enum needs its `Eq` impl; `Place.variantField` is new in Core.
- 2026-11-12 (`lang-data`): §1.8, §2.12: optional heap values are built (the 2026-11-11
  restriction on `T?` of a heap type is lifted); a smart cast `x != null` of a heap payload
  reads it in place instead of moving it, as does `x?.f` on such a local.
- 2026-11-12 (`lang-data`): §3.11: `Codec` for heap values is one generic impl for `Buf<T>`
  (covering `Bytes`) plus a derive-time rule for `String` fields, not separate `Bytes`,
  `String` and `Buf` impls: `Bytes` is `Buf<U8>` (two impls would overlap) and the Lean model's
  `String` is its bytes. In the Lean model a `when` on any generic sum type or instance of one
  is a binding `match`, like a heap enum's, so a generic body and its Mono instance compile
  alike. JS heap memory grows geometrically (it grew by one block at a time, which copied the
  whole memory per 64 KiB: quadratic in the heap size).
- 2026-11-13 (`lang-data`): §3.11: `Codec` derives on recursive enums through a fuelled
  decoder `E$codecDec` (the 2026-11-12 `not implemented yet` is lifted; `err_derive_codec_rec`
  became the positive `derive_codec_rec`).
- 2026-11-13 (`lang-data`): §1.2: a value-class invariant is a fact about the field of a
  by-value or `&` parameter (SPEC-v2 §1.3 gains the row); other places a value class is read
  from are still not covered.
- 2026-11-13 (`kv`): §4.13: readiness on `Net` (`poller`, `watch`, `wait`, `pair`,
  `netAgain`, `netForever`), non-blocking `recv`/`send`/`accept`, `TCP_NODELAY`, backlog 1024,
  `SIGPIPE` ignored; the oracle's rules for them on every host. `clever c --exe` links the
  task runtime for suspend programs.
- 2026-11-13 (`kv`): §1.2: smart casts compose through `&&`, `||` and `!`, and the right
  operand of `&&`/`||` sees the left operand's case. §2.2: `append` takes a value as well as
  a place (a literal, a call's result). §4.13: the C host reads `CLEVER_CLOCK` and
  `CLEVER_SEED` once instead of at every reading.
- 2026-11-13 (`kv`): §3.4: `==`/`!=` on a smart-cast `x != null` of a type with an `Eq`
  impl (a heap enum) compares through the impl (it was refused as if there were none).
- 2026-11-13 (`quietbench`): §0.3 rule 8, §5.4, §5.7, §10.9, §6.12.7: the full scoreboard
  with competitors, fork-join against rayon, tasks against tokio, GPU n-body and reduction,
  and the compile time of `lib/crypto` re-measured at 46b599a on a quiet host (load 3.8-5.9;
  docs/perf/SCOREBOARD.md "Quiet run", superseding the provisional 2026-11-11 table).
  SHA3-256 and ML-KEM-768 are now a win or tie against Rust `sha3` and libcrux (they were
  losses of 1.23-1.60x); the remaining losses are SHA-256 64 B and SHA-512 1 MiB against
  Rust's hardware `sha2` (about 6%), X25519 against AWS-LC `_alt` (6.7%), canonical Poseidon2
  (3.5x), P-256 against AWS-LC's assembly (1.62x) and the BLS12-381 pairing against `blst`
  (1.28x). The §5.4 GPU reduction win over 18 CPU threads does not hold on a quiet host
  (note added there). Translation validation costs +18.5-19.1% of compile time.
- 2026-11-13 (`kernel-full`): §9.3 K1, §9.7: the data kernel (`Clever/Kernel/Rec/`): values of
  enums, records and tuples, functions called instead of unfolded, a fuel semantics for
  recursion, structural induction with generalization, the bridge to the word kernel's `bv`;
  soundness and consistency proved in Lean. `clever prove` uses it for laws the word
  translation refuses. Deviation from §9.3: the calculus is again semantic and first order
  (as §9.7's word kernel), not BendTT; `fromCore` for data is a second translation, tested by
  `clever kernel rec-diff`. `proof by` scripts over data: `induction x [generalizing ..]`,
  `cases x`, `simp [..]`, `rfl`, `decide`, `intro`.
- 2026-11-14: §12 removed, with every reference to it (the overview, the stream and wave
  tables, the order of work, the decisions, risks and review rows): the application port that was v3's acceptance test is a separate
  project and not part of this repository; v3's acceptance is §13. The Poseidon2 reference the
  differential tests compare against is `bench/poseidon2/oracle` (qp-poseidon-core 3.1.0; at
v0.2.3 it is the `oracle` binary of `bench/poseidon2/rust`, `src/bin/oracle.rs`, pinned to
Plonky3).

- 2026-11-14: Poseidon2 (examples/poseidon2*.clvr, the GPU case, the lazy-field Lean table) is
  Plonky3's width-12 Goldilocks instance, `default_goldilocks_poseidon2_12` of p3-goldilocks
  0.8.0, instead of `qp-poseidon-core` 3.1.0's: the same round structure, Plonky3's round
  constants (computed at compile time by examples/poseidon2_rc.clvr from the Grain LFSR of the
  Poseidon paper, as Plonky3's generator does) and internal diagonal. The tests compare with
  Plonky3's recorded outputs (tests/vectors/) and build no Rust; the one Rust crate left is the
  benchmark competitor, bench/poseidon2/rust. Poseidon2 timings before this date are of the
  other instance and are not comparable with later ones.
- 2026-11-15 (`std-containers`): §2.13 (new) and §2.12's status: `Buf<T>` of records, enums,
  `Option`, `Result`, arrays and heap values (exact drops, element sharing at copy-on-write,
  moves out by `pop`/`removeAt`/`swapRemove`, elements as places, generic code reading
  elements by sharing), `Map<K, V>` of any non-optional value (a wide map: a tree of slot
  indices and a `Buf<V?>`), `Eq`/`Ord` of `String` and `Bytes` (`Clever/Prelude/ord_text.clvr`),
  `==`/`<` on buffers through `Eq`/`Ord`, and the minimal generalisation of
  `lib/std/src/collections/collections.clvr` (borrowed lambda and search parameters). `bench/vec`.

---
- 2026-11-15 (`kernel-invariant`): §9.7 "Loop invariants": `for (..) invariant (e)` and
  `while (c) invariant (e) decreases (m)` with `proof by T` or a `start by` / `step by`
  block; the data kernel states a step and an exit law per invariant (and a start law when
  the loop is reached on every path) and uses the exit law wherever a law reaches the loop;
  `measure` keeps the goal's hypotheses (proven, no new axiom); `ensures` over data; the
  invariant is erased (a comment in the Lean model). The proposal of §9.7 "Not built" is
  replaced by it; actor invariants designed, not built.
- 2026-11-16 (`perf-containers`): §9.7 "Kernel facts": with `--use-proofs`, kernel-proven
  loop invariants (start on every path) are ghost assumptions at each pass and kernel-proven
  `ensures` assumptions after each call; the manifest records `source_sha256`, and a kernel
  verdict counts only for exactly that source. §17.11: why the HashMap's shape checks stay.
- 2026-11-16 (`perf-containers`, landing): §2.2 `swap`, `swapWith` (moves, no reference
  counting) and unsafe `resizeUninit`; §2.13 loop length facts and copy-on-write facts in
  Lower (ghost or syntactic arguments, tested differentially against the reference
  interpreter, not proved) and the benchmark after them (recSort 2.9× → 1.9× Rust at 10^6,
  strSort 2.6× → 2.0×); §17.4 driftsort-style `sortBy` and pdqsort `sortUnstableBy`;
  §17.11 the HashMap benchmark after them (insert/lookup/remove 1.4–1.6× hashbrown with
  foldhash, 2–6% better), `fillSlots` back to filled slots (public fields).
- 2026-11-17 (process): §0.3 rules 1, 8 and 9: per change, the land tier (interp + C, other
  targets where the change reaches), independent expected values, checked proofs and one
  review pass; no benchmark per merge (the per-landing speed guard is removed). Per batch,
  the full tier once (it decides green) and one benchmark pass against Rust for the
  affected rows, then the summary tables. Raw benchmark JSON is no longer committed.
  `tools/tiers.py` scopes `Clever/Prelude/` and `lib/std/` as libraries: interp + C for
  every program and the sections that name them, not every section on every target.

- 2026-11-17 (process, later the same day): §0.3 rules 1 and 9: two tiers. The fast tier
  (`tests/run.sh`, five-minute budget: interp, C, wasm and JS for every program, the std laws, the
  sections that take seconds) is the only gate before a merge; the full tier runs later,
  on demand. `--jobs` caps the whole run (it capped the differential run only), the
  standard library's laws run in parallel (`tools/par.py`), and what changed in the tree
  no longer selects what runs. The land and quick tiers are gone.

- 2026-11-17 (`std-proofs`): proofs and trust of `lib/std` (docs/guides/PROOF_STATUS.md,
  section `lib/std`, has every law's verdict). Overclaims fixed: §17.11 `probe_covers_1/2/4`
  evaluated a table of 16 groups (now 1, 2, 4); §4.3 says what `noabort: proven` rests on;
  §10.12's lock and `__atomic` assumptions are a trust-report row; the prelude's `String`
  and `Bytes` `Eq`/`Ord` laws, called tested, were run by no test (now `tests/std/run.sh`).
  New proofs: probe coverage of every table (`probe_closed`, `probe_distinct`, Lean, k <= 57);
  UTF-8
  (`utf8_roundtrip`, `utf8_encodes_table`, kernel). `clever prove` (`Proof/Prove.lean`): the
  data kernel's signature holds only the laws it can use (a Clever proof, named by a script,
  or a derived instance's), so a tested law no longer makes the translation run for hours
  (`collections.clvr`: over 600 s, now about 160 s); the expressions of `cases`/`use` are
  elaborated inside the entry file of a package build (they were appended after the combined
  source's entry marker and failed in every `lib/std` module).
  The branch's `lower_bound_spec` / `upper_bound_spec` proofs were of the old `lo`/`hi`
  loop and are not carried over: main's branch-free searches keep their own proven bounds
  invariant (§17.4), and their result is tested by `bounds_split` and `binary_search_spec`.
- 2026-11-18 (`perf/field-facts`): §2.13 "Field shadows" (optimizer phase `shadow`: the
  non-pointer fields of a stack record lent to calls live in locals; kept and written
  parameters computed per module) and §6.12 (a buffer lent to a call is a region; loads look
  through disjoint writes and joins; a certificate cell no back edge changes keeps its entry
  value); §17.4 deque 1.89 / 1.69 / 1.73× → 1.44 / 1.40 / 1.34× Rust at 10^4 / 10^5 / 10^6; §17.11 HashMap unchanged by it (numbers and why).
- 2026-11-18 (`perf/curves`): §16.2 the wide domain (`mulW`, `sqW`, `addW`, `subW`, `redc`),
  `half`, `fullOrder`, P-256's reduction without a product; §16.3 [k] P in Jacobian
  coordinates on curves of cofactor 1 (`mulJac`, the incomplete addition and why it is
  enough); §16.4 products of the towers reduced once per coefficient, operands by
  reference; §16.7 the numbers: P-256 ECDH 1.62 to 1.12 of AWS-LC's assembly (1.10 by
  cycles; the goal of 1.1 not met), the BLS12-381 pairing 1.28 to 0.99 and 1.02 of blst
  (a tie).
- 2026-11-22 (user decision, `feat/verified-fast-wasm`): §0.4 amended: `clever wasm --direct`
  returns as a verified Wasm 2.0 emitter (`Clever/Backend/WasmDirect.lean`, proofs in
  `Clever/Backend/WasmSound.lean`, `proofs/wasm_audit.lean`); the default route and the
  consensus decision are unchanged.
- 2026-11-22 (`feat/v01-sweep`): §16.2 P-256's reduction without its fifth word
  (`redc_p256_top_word`) and the secret twins (`redcP256Secret`, `wideSqSecret`,
  `condSubP256Secret`); §16.3 the Jacobian windows and the endomorphism on secret scalars
  (`mulJacSecret`, `mulGlvSecret`), the public ones removed; §16.4 projective Miller steps,
  compressed squarings, the one-pass p^2-power map; §16.7 the numbers: the BLS12-381 pairing
  0.90 of blst (a win), P-256 ECDH 2.84 to 1.15 of AWS-LC, secp256k1 1.97 to 1.20 of k256.

## 16. curvekit: fields and curves

Owner key `curvekit` (user decision 2026-11-11: "write and test almost any crypto curve").
A library in `lib/crypto/` plus one generics extension in `Clever/Core/Instantiate.lean`.
Expected values come from Python models and published vectors (§0.3), as for every
`lib/crypto` file: `tests/crypto/<name>_ref.py` (now `tests/models/crypto/<name>_ref.py`) writes `<name>.expect` (every target) and
`<name>.native.expect` (C and the wasm routes).

### 16.1 Module parameters that are instances (functors)

SPEC-v2 §3 modules take constants. A curve is generic over its field, so a module
parameter may also be **an instance**: `module ShortWeierstrass(F: MontField, S: MontField,
A: Array<U64, F.W>, ...)`, `instance P256 = ShortWeierstrass(P256Fp, P256Fn, ...)`.

- A parameter whose type names a module is an instance parameter. Its argument must be the
  name of an instance declared before the instance being made (so there are no cycles);
  any other argument is an error `module parameter F of M takes an instance`. *As built*,
  the argument may also be declared later: instances are expanded in dependency order, and
  a cycle is an error (`tests/cases/gen_functor_order`).
- In the body, `F.d` is a member of the argument instance. The body of the module is
  checked once against the **declared** module's member names (an unknown `F.d` is an error
  even if the module is never instantiated); each copy is then elaborated against the
  argument's actual members. So the argument may be an instance of a different module that
  has the members the body uses ("duck typing" over the declared signature): the curve
  module declared over `MontField` is instantiated over the quadratic extension field for
  BLS12-381's G2.
- An array size in a parameter's type may name an earlier parameter (`M: Array<U64, N>`)
  or a member of an earlier instance parameter (`A: Array<U64, F.W>`).
- An instance parameter is not a constant: no `const X.F` is emitted for it.
- Instantiation stays surface-level monomorphization (SPEC-v2 §3.2): no code is shared
  between instances, every backend sees ordinary top-level declarations, nothing in
  Elab, Lower, the backends or the Lean model changes.

Tests: `tests/cases/gen_functor` (a module over a module's instance and over its own
instance, sizes from `F.W`; model in `tests/models/expects/generics.py`),
`err_gen_functor_arg`, `err_gen_functor_member`.

### 16.2 `MontField(N, M)`: prime fields of any size

`lib/crypto/src/field/montfield.clvr`. Elements are N little-endian 64-bit limbs in Montgomery form,
canonical between operations; every operation is constant time in the elements (square
roots and `pow` branch on public exponents only). The field interface, which the curve
and tower modules use: `W`, `BITS`, `BYTES`, `ZERO`, `ONE`, `add`, `sub`, `neg`, `dbl`,
`half`, `mul`, `sq`, `inv` (safegcd), `invFermat`, `pow`, `sqrt` and `legendre`, `sgn0`,
`choose`, `eq`, `isZero`, `toMont`/`fromMont`, `toBytes`/`fromBytes` (big-endian,
canonical; `Checked(ok, v)` for what can fail), the wide domain below (`WW`, `HASW`,
`mulW`, `sqW`, `addW`, `subW`, `subWK`, `redc`), the compile-time twins `cmont`,
`cofU64`, `cadd`, `csub`, `cneg`, `cmul`, `cpow`, `ceq`, and `fullOrder(n)`: whether a
curve over the field with a subgroup of prime order n has cofactor 1, by Hasse's bound
(2 n > m + 1 + 2 sqrt(m)), evaluated at compile time.

- Products: CIOS Montgomery multiplication written as two carry chains per row (low
  halves of the products through one, `mulHi` through the other). Moduli whose top limb is
  below 2^63 - 1 use the "no-carry" form (no word above the N limbs); others keep one
  carry word. Two prime shapes are specialised at compile time from M alone:
  pseudo-Mersenne m = 2^(64 N) - c with c < 2^62 (secp256k1's p) keeps plain residues
  (R = 1, so `toMont`/`fromMont` are the identity and every constant goes through
  R = 2^RB with RB = 0) and reduces the full product by two folds by c, with a dedicated
  squaring (cross products once, doubled); M[0] = 2^64 - 1 (P-256, Ed448, P-521) has
  -m^-1 = 1 mod 2^64, so each CIOS round adds k ((m + 1) >> 64) to t >> 64 with k the low
  word (P-256: two products per round instead of eight). For P-256's prime itself the
  round has no product at all (`redcP256`): k ((m + 1) >> 64) is the words k << 32,
  k >> 32, k - (k << 32) and k - (k >> 32) - borrow, added in one carry chain (the
  reduction of OpenSSL's ecp_nistz256, Gueron and Krasnov 2014); the top word of
  k (2^64 - 2^32 + 1) is at most 2^64 - 2^32, so the chain never carries out of it (law
  `redc_p256_top_word`, proven by bv). Other moduli square by the
  product (a dedicated squaring was not faster on Pasta). The final conditional
  subtraction selects by a mask (no `&&`: clang compiled that into a branch on the
  secret comparison).
- Secret limbs (`Array<Secret<U64>, N>`, SPEC-v1 §9): `mulSecret`, `sqSecret` and the rest
  repeat the public functions over secret words, since functions are not polymorphic in
  secrecy. For P-256's prime they inline the full product or square (`wideSqSecret`) and
  the shift reduction (`redcP256Secret`) at every use, and the conditional subtraction
  subtracts m and adds it back under one mask (`condSubP256Secret`: on secret values a
  select per limb is three instructions, where public code gets one `csel`); every other
  modulus calls one function per instance (`mulSecretCall`).
- The wide domain (lazy reduction; Aranha, Karabina, Longa, Gebotys and Lopez, EUROCRYPT
  2011, as in blst's `fp12_tower.c`), offered when 4 m < R (`HASW`; BLS12-381's p): a
  wide value is 2N words, an integer below m R that stands for itself modulo m. `mulW`
  and `sqW` are the full products, `addW` and `subW` add and subtract modulo m R (a
  conditional subtraction or addition of m in the high half), `subWK` is the plain
  difference for Karatsuba's middle term (which cannot borrow), and `redc` is one
  Montgomery reduction, w / R mod m: N rounds on the low half, then the high half and one
  conditional subtraction. A sum of products pays one reduction instead of one per
  product. The bounds are kept by construction and stated at each function; nothing is
  checked at run time and nothing is assumed (no entry in a trust report).
- Inversion: Bernstein-Yang safegcd generalised to L = BITS / 62 + 1 signed 62-bit limbs
  with libsecp256k1's half-delta divsteps in batches of 59: 590 divsteps up to 256 bits
  (libsecp256k1's bound), else Bernstein-Yang Theorem 11.2's floor((49 d + 57) / 17) + 1,
  in whole batches (19 batches for 381- and 384-bit moduli). Fermat's a^(m-2) as a
  second, obviously correct path.
- Square roots: one exponentiation for p = 3 mod 4 and p = 5 mod 8 (Atkin), otherwise the
  constant-time Tonelli-Shanks of RFC 9380 Appendix I.4 with z^Q computed at compile time
  from the smallest non-square.
- All constants (-m^-1 mod 2^64, R, R^2, R^3, the safegcd constants, the square-root
  exponents and roots of unity) are `const fun` results.

Pasta's Fp and Fq (lib/crypto/src/zk/pasta.clvr) stay on the shape-specialised `PastaField`
module: rebuilt as `MontField(4, ...)` instances they were 5% slower per multiply and
square and 15% slower in the Vesta MSM (bench/scoreboard.py speed guard against main,
2026-11-12, 9 rounds, load 5), because `PastaField` spells out the zero limb and the
2^62 limb of both moduli in each Montgomery round. `MontField`'s test instances include
Pasta's p.

### 16.3 Short Weierstrass curves

`lib/crypto/src/ec/weierstrass.clvr`: `module ShortWeierstrass(F, S, A, B, GX, GY, BETA, LAMBDA,
MB1, MB2, G1, G2)` over a field instance F with scalars in S. Projective coordinates and
the complete addition formulas of Renes, Costello and Batina (EUROCRYPT 2016): Algorithm 7
for a = 0, 4 for a = -3, 1 otherwise, and their complete doublings (Algorithms 9, 6, 3:
6 to 8 products instead of 12). In the windowed multiplications the five doublings of a
window run in Jacobian coordinates for a = 0 and a = -3 (dbl-2009-l, and dbl-2001-b
arranged as 4M + 4S with ten small operations in the order of OpenSSL's ecp_nistz256;
doubling has no exceptional case in a group of odd order, and the identity, which has
Z = 0 there, is mapped back explicitly). Scalar multiplication by signed 5-bit windows (Booth
recoding, digits in [-16, 16], a 16-entry table of [1] P .. [16] P read by a full scan and
a conditional negation; constant time; on secret points every entry is ANDed with a mask
that is all ones for the digit's entry only and ORed in), Shamir's trick for [k1] P + [k2] Q, SEC 1 point
encodings (uncompressed and compressed), ECDSA verification (SEC 1 §4.1.4) and ECDH
(SEC 1 §3.3.1).

Two forms of the windows. ECDH and [k] G multiply by a secret scalar (`mulSecret`, on
secret coordinates); the public `mul` and [k1] P + [k2] Q keep the projective form. With
the endomorphism, for [k1] P + [k2] Q, on a curve with a cofactor (BLS12-381's G1 and
G2) and for every public `mul`, the accumulator is projective between windows, the
doublings are entered and left once per window, and the table additions are the complete
formulas. On a curve of cofactor 1 with a = 0 or a = -3 and n >= 2^(64 S.W - 1) (`JAC`,
decided at compile time by `F.fullOrder`: P-256 and P-384), [k] P for a secret k stays in
Jacobian coordinates (`mulJacSecret`): the scalar is reduced modulo n by one conditional
subtraction, the table is Jacobian, and a window is five doublings and the 12M + 4S addition
add-1998-cmo-2, which is not complete. It is enough: with A_i = floor(k / 32^i) +
b(5 i - 1) the accumulator's scalar after window i, window i adds [d_i] P to
[32 A_(i+1)] P, and for a point of prime order n the two are equal or opposite only if
32 A_(i+1) = +-d_i modulo n; as integers that forces both to be the identity (Z = 0,
selected without a branch), and modulo n it needs 32 A_(i+1) >= n - 16, impossible for
i >= 1 since 32 A_(i+1) <= k / 32^i + 32. Only the last window can meet it (k = n + 2 d_0
on curves with n mod 32 in 1 .. 16), so the last addition is the complete one. The
argument is in the source at `mulJacSecret`; it rests on the curve's parameters (n prime, the
order of the group) like everything else in the kit, and on nothing checked or assumed
at run time. Its a = -3 doublings (`dblsJSecret`) run on (X, 2 Y, Z): each returns
2 Y3 = 2 alpha (4 X Y^2 - X3) - 16 Y^4 directly, nine small operations instead of ten and
no halving (which the extension fields do not offer on secret values), and the chain ends
by doubling every coordinate, since (X, 2 Y, Z) is the point (4 X, 4 (2 Y), 2 Z). The
generated arm64 code of `mulJacSecret`, `addJSecret` and `dblsJSecret` has no conditional
branch other than loop counters and the stack check.

The GLV endomorphism (Gallant, Lambert and Vanstone 2001): BETA, a cube root of unity in
F, with LAMBDA in S such that (x, y) -> (beta x, y) is [lambda], and libsecp256k1's split
basis (MB1 = -b1, MB2 = -b2, G1, G2: c_i = round(k g_i / 2^(64 (S.W + 2))), k2 = c1 MB1 +
c2 MB2, k1 = k - k2 lambda). All zero means no endomorphism. With one, [k] P for a secret
k (`mulGlvSecret`) splits k in constant time into halves of magnitude below 2^(32 S.W)
(conditionally negated with their tables) and runs both through one chain of 32 S.W
doublings (each window's five in Jacobian coordinates, entered and left once, the table
additions complete). secp256k1 has it;
`tests/models/crypto/ecdsa_ref.py` checks the split's bound on its scalars and 20,000 random
ones, and calls the curve at the split's extremes.

`lib/crypto/src/ec/ecdsa.clvr`: secp256k1, P-256 and P-384; tests: every Wycheproof ECDSA P1363
vector of the three curves whose signature has the right size and every ECDH ecpoint
vector of P-256 and P-384 (`tests/models/crypto/ecdsa_ref.py`, 1,940 calls on the compiled
targets, a sample on every target).

### 16.4 Extension fields and BLS12-381

`lib/crypto/src/field/towers.clvr`: `QuadExt(F, BETA, BK)` = F[u] / (u^2 - beta) and
`CubicExt(F, XI, XK)` = F[v] / (v^3 - xi) over any instance with the field interface, and
they provide it themselves, so they stack. Squares: complex squaring in `QuadExt` (two
products of F), Chung and Hasan's SQR2 in `CubicExt` (two products and three squares).
`QuadExt` feeds its products' sums unreduced (`F.addLazy`) when the prime field has
4 m < R (BLS12-381's p): a Montgomery product of operands below 2 m is then still below
2 m before its final subtraction; the extension fields' `addLazy` is the reduced sum.
Over a field with a wide domain (§16.2) the towers have one too (a wide value is the wide
values of the coefficients; `QuadExt` for beta = -1 and beta = the generator below,
`CubicExt` for xi = 1 + that generator) and reduce a product once per coefficient: an Fp2
product is three full products and two reductions of Fp, an Fp6 product eighteen and six
(blst's `mul_fp6x2`), an Fp12 product fifty-four and twelve instead of fifty-four
Montgomery products; Fp2 squares by `sqW` and two reductions in one function. The tower
functions take their operands by reference (by value, every call copied them). An element is the flat array of its
coefficients' words (`Array<U64, W>`, c0 first). BK and XK pick how to multiply by beta
and xi (a negation for beta = -1, a coefficient shuffle for beta = the generator of the
field below, a multiplication by 1 + that generator, or a general product). Products are
Karatsuba (3 base products for Fp2, 6 for Fp6); inverses go through the norm to the base
field; the Frobenius map multiplies by beta^((p-1)/2) or xi^((p-1)/3), xi^(2(p-1)/3),
constants computed at compile time. `QuadExt.sqrt` is Adj and Rodriguez-Henriquez
(2012) Algorithm 9 for beta = -1 and p = 3 mod 4 (enough for Fp2 of BLS12-381;
`ok = false` otherwise); `CubicExt.sqrt` always reports failure (no curve here needs it).

`lib/crypto/src/zk/bls12381.clvr`: Fp and Fr as `MontField(6, ...)` and `MontField(4, ...)`,
Fp2 = Fp[u] / (u^2 + 1), Fp6 = Fp2[v] / (v^3 - (1 + u)), Fp12 = Fp6[w] / (w^2 - v), G1
and G2 (the M-type sextic twist over Fp2) as `ShortWeierstrass` instances over Fp and
Fp2, and the optimal ate pairing: the Miller loop over |x| = 0xd201000000010000 with T
in homogeneous projective coordinates on the twist (the steps of Costello, Lange and
Naehrig, PKC 2010, as Aranha, Barreto, Longa and Ricardini arrange them, ePrint 2013/722
§4.3: a doubling is 3 Fp2 products and 6 squares, the Jacobian one 3 and 8; no inversion),
the first doubling's line taken as f, and each line multiplied in as a 014-sparse element
(13 Fp2 products instead of 18, kept
unreduced until the two Fp6 coefficients are complete: 12 reductions of Fp),
conjugated for x < 0, then the final exponentiation: the easy part by a conjugation, an inversion and
the Frobenius map, the hard part as (x - 1)^2 (x + p) (x^2 + p^2 - 1) + 3 (Hayashida,
Hayasaka and Teruya, ePrint 2020/875), which raises to 3 (p^4 - p^2 + 1) / r. Its
exponentiations by x square in the cyclotomic subgroup compressed (Karabina, Math. Comp.
2013: an element is determined by four of its six Fp2 coefficients, and a compressed
squaring is two Fp4 squarings): one chain of 57 compressed squarings gives t^(2^16),
t^(2^48) and s = t^(2^57), decompressed together with one Fp2 inversion (Aranha, Karabina,
Longa, Gebotys and Lopez, EUROCRYPT 2011 §5, Montgomery's trick), and s^105 is
s^((8 - 1)(16 - 1)), conjugation being the inverse there (law `bls_x_bits`: |x| =
105 2^57 + 2^48 + 2^16). The other cyclotomic squarings (those of s, and t^2) are Granger
and Scott's (PKC 2010: three Fp4 squarings instead of a full Fp12 squaring; each Fp4
squaring is three unreduced Fp2 squares and four reductions). The Frobenius map of Fp12
multiplies by its constant in Fp2 (three Fp2 products, `mulFrobGen`) instead of as an Fp6
element, and the p^2-power map is one pass (`blsFrob2`: the coefficient of v^i w^j times
w6^(2 i + j), w6 a sixth root of unity in Fp computed at compile time). `bls_pair`, which pairs two decoded
points, takes their affine coordinates as decoded (`blsPairing` would invert Z = 1 twice). So the
result is the cube of the reduced pairing, as in zkcrypto/bls12_381 and blst (cubing is
a bijection on GT), and e(G1, G2) equals zkcrypto's published `Gt::generator`.

Tests (`tests/models/crypto/bls12381_ref.py`, model independent of the tower: Fp12 as
Fp[X] / (X^12 - 2 X^6 + 2), G2 untwisted into E(Fp12), the textbook Miller loop): scalar
multiples of both generators, pairings of multiples (bilinearity e([a] P, [b] Q) =
e(P, Q)^(a b) asserted on the model, and the published value), the pairing from point
encodings with off-curve and malformed ones rejected, and G2 decompression (the square
root in Fp2) with a non-square x rejected; every target. The pairing's Fp12 values
are 576 bytes and G2 points 288, passed by value through deep call chains: the direct
wasm emitter's shadow stack is now the module's `@limits(stack)` (default 1 MiB, the C
and JS size) instead of 64 KiB (`Clever/Backend/Wasm.lean` `defaultOptions`; now
`Clever/Backend/WasmIsel.lean` `defaultOptions`; `@limits(stack = ..)` is `not implemented
yet` at v0.2.3, §2.12, so a user cannot set it).

### 16.5 Twisted Edwards and Montgomery curves

`lib/crypto/src/ec/edwards.clvr`: `TwistedEdwards(F, S, A, D, GX, GY)`, a x^2 + y^2 = 1 + d x^2 y^2
in extended coordinates (X : Y : Z : T) with the unified addition of Hisil, Wong, Carter
and Dawson (complete when a is a square and d is not, as for Ed448 and Ed25519), the same
constant-time fixed-window scalar multiplication and two-scalar form as §16.3, and RFC 8032
encodings (y little-endian, the sign of x in the top bit; decoding rejects y >= p and
x = 0 with sign 1). `lib/crypto/src/ec/ed448.clvr`: Ed448 over `MontField(7, ...)` fields:
RFC 8032 §5.2.7 verification with SHAKE256 (lib/crypto/src/hash/keccak.clvr) and contexts, cofactored
([4][S]B = [4]R + [4][k]A); tested with the nine RFC 8032 §7.4 vectors and every Wycheproof
Ed448 case whose key and signature have the right sizes, and [k]B against the model.
Signing is not built (it needs SHAKE256 of the secret and nothing new from the kit).

`lib/crypto/src/ec/montcurve.clvr`: `MontgomeryLadder(F, A24, BITS)`, the x-only ladder of RFC
7748 §5 with constant-time swaps, any field instance and scalar length, RFC 7748 u
encodings (bits above the field masked, values >= p reduced). `lib/crypto/src/ec/x448.clvr`: X448
and, as a second instance, X25519; tested with RFC 7748 §5.2 and §6.2 (including the
1,000-step iteration) and every Wycheproof X448 and X25519 case of the right size.
Ed448 has no wasm-direct run: it uses `Bytes`, which the frozen direct emitter does not
support (SPEC-v2 §0.3 rule 7).

Not built: hash to curve (RFC 9380 simplified SWU), ECDSA and Ed448 signing, compressed
G1 / G2 serialisation with the BLS12-381 flag bits and subgroup checks, the GLV
endomorphism of BLS12-381's G1 (only secp256k1 has one, §16.3).

### 16.6 Laws

The field operations' laws (commutativity, associativity, distributivity, inverses,
canonical results) are tested per instance on every target through the models (§16.2);
`proof by bv` is not attempted for N-limb Montgomery products (the solver does not manage
256-bit nonlinear goals). The field operations' laws are not proven. Three helper laws of
`lib/crypto/src/field/montfield.clvr` are (checked at v0.2.3 with `clever prove`):
`condsub_mask_spec` and `sub_borrow_mask_spec` by the data kernel, and `redc_p256_top_word`
by `bv`.

### 16.7 Status (stream `curvekit`, 2026-11-12)

*Names at v0.2.3:* the public `mulJac`, `addJ` and `mulGlv` cited below were removed; only
`mulJacSecret`, `addJSecret` and `mulGlvSecret` remain. `blsHalf` (§16.8) is gone too.
`mulFrobGen` and `partW` are in `lib/crypto/src/field/towers.clvr`, not `bls12381.clvr`.

Built: §16.1 to §16.5 (what §16.5 lists as not built is not). Speed, `bench/scoreboard.py
--rows curves --competitors --checkout base=<main at 63a6049>` on the macOS host (one
thread, 15 alternating rounds, load 6.5; Clever time / competitor time, below 1 is a
Clever win):

| Row | Clever (was) | Competitor (fastest configuration) | Ratio |
|---|---|---|---|
| secp256k1 ECDH | 17.4 us (46.7) | RustCrypto k256 0.13.4, target-cpu=native: 20.1 us | 0.87 (win) |
| secp256k1 ECDH | 17.4 us | AWS-LC 0.47 (generic code for this curve): 77.5 us | 0.23 (win) |
| P-256 ECDH | 32.9 us (54.1) | RustCrypto p256 0.13.2: 64.4 us | 0.51 (win) |
| P-256 ECDH | 32.9 us | AWS-LC 0.47 (P-256 assembly): 19.7 us | 1.67 (loss) |
| BLS12-381 pairing | 365 us (733) | blst 0.3.16 with assembly: 289 us | 1.27 (loss) |

Where the time went: secp256k1, signed windows and complete doublings (-26%), the GLV
endomorphism (-33%), the pseudo-Mersenne field and the branch-free conditional
subtraction; P-256, the same windows, Jacobian doubling chains and the
Montgomery-friendly reduction; the pairing, the projective Miller loop with sparse lines
(the affine loop's 68 Fp2 inversions were about half its time), the tower squarings and
the conditional subtraction (-15%). What is left for P-256 is the field product itself:
the generic two-chain CIOS code is about 9.5 ns a product (latency) against AWS-LC's
hand-scheduled assembly, and a third of a group operation is additions; for the pairing,
the 6-limb product (about 19 ns, a call per product) and the copies of the flattened
tower elements (§16.8 items 1 and 2).

**P-256 product and square** (stream `perf`, 2026-11-13). `MontField` now multiplies a
Montgomery-friendly 4-limb field as the full 8-word product (`wide`) followed by a separate
reduction of its low half (`redcFriendly`: four rounds of one real product each, then the
high half added and one conditional subtraction), and squares with `wideSq` (the cross
products once) and the same reduction (`sqFriendly`). In the interleaved CIOS each row of
products waited for the previous reduction round; separated, clang schedules the 16
independent products as one block and the reduction as a short chain. Measured on the host
(`out`-built latency chains, 3x10^6 dependent operations, best of 7, load below 8): product
9.15 to 8.33 ns (-9%), square 9.10 to 7.19 ns (-21%; 24 instead of 39 multiplies). P-256
ECDH, `bench/scoreboard.py --rows p256-ecdh --competitors --checkout old=<main at b3ae011>`,
15 alternating rounds, load 7.2: 31.9 us against 33.2 us (0.962x, won 15/15), AWS-LC 19.7 us
(1.62x, was 1.68x in the same session), RustCrypto 65.6 us. The whole guard
(`--guard`, every row against the same base) shows no regression. Hand-scheduled carry
chains in the C (`adcs`/`umulh` patterns) were not tried further: clang already emits
`adds`/`adcs` chains and `umulh` for these loops, and the remaining gap to AWS-LC is the
latency of the dependent reduction and the group formulas, not the instruction selection.
Other shapes (N > 4, Ed448 and P-521) keep `mulFriendly` through `mulCall`. Pasta stays on `PastaField` (§16.2): neither
specialised shape covers its primes. Remaining work: those, hash to curve, signing, the
GLV endomorphism of BLS12-381's G1, the laws of §16.6 as proofs.

**Unreduced towers, Jacobian windows** (stream `perf/curves`, 2026-11-18). The pairing
reduces once per coefficient (§16.2 the wide domain, §16.4), and [k] P on P-256 and P-384
stays in Jacobian coordinates with ecp_nistz256's reduction, doubling and addition
(§16.2, §16.3). `bench/scoreboard.py --rows p256-ecdh,k256-ecdh` and `--rows
bls12381-pairing`, each with `--competitors --checkout before=<the sources of 9bc6b43
through the same compiler>`, 15 alternating rounds, run twice on a host that was not quiet
(the ratios are paired; the times are inflated and differ between the runs): at 953ebbf9,
load 184 to 197 for the ECDH rows and 83 to 86 for the pairing, and at 8ecbec41 (the same
code with `mul` choosing `mulJac` itself), load 146 to 150 and 134.

| Row | Run | now | before | Competitor | now / it |
|---|---|---|---|---|---|
| P-256 ECDH | 1 | 55.10 us | 71.01 us (0.720x, 15/15) | AWS-LC (P-256 assembly): 47.79 us | 1.131 (loss, 4/15) |
| P-256 ECDH | 2 | 38.61 us | 54.47 us (0.703x, 15/15) | AWS-LC: 34.84 us | 1.121 (loss, 3/15; was 1.62) |
| P-256 ECDH | 2 | 38.61 us | | RustCrypto p256: 112.0 us | 0.340 (win; run 1: 0.370) |
| secp256k1 ECDH | 1 | 44.96 us | 45.53 us (1.038x, 6/15: the same) | RustCrypto k256: 54.88 us | 0.898 (win) |
| secp256k1 ECDH | 2 | 28.25 us | 28.56 us (0.986x, 9/15: the same) | RustCrypto k256: 34.75 us | 0.834 (win) |
| BLS12-381 pairing | 1 | 793.6 us | 1,084 us (0.746x, 15/15) | blst 0.3.16 with assembly: 812.8 us | 0.986 (tie, 10/15) |
| BLS12-381 pairing | 2 | 510.6 us | 647.0 us (0.780x, 15/15) | blst: 498.1 us | 1.016 (tie, 4/15; was 1.28) |

Hardware counters of the same workload (`/usr/bin/time -l`: the fewest cycles of 15
alternating short runs under the host lock, load 60 to 67, per call), which the load
disturbs less than it does the times: P-256 ECDH 96.5k cycles and 444k instructions against
AWS-LC's 87.4k and 434k (1.104 and 1.023; before: 139.1k and 542k, 1.591 and 1.248); the
pairing 1.291M cycles and 7.16M instructions against blst's 1.264M and 7.00M (1.022 and
1.023; before: 1.596M and 9.76M, 1.263 and 1.394); secp256k1 ECDH 72.3k against 73.1k
before. Where it came from, one step at a time, in the same run:

| P-256 ECDH | Cycles | Instructions | Cycles / AWS-LC |
|---|---:|---:|---:|
| base | 139.1k | 542k | 1.591 |
| Jacobian windows alone | 122.1k | 488k | 1.397 |
| the shift reduction alone | 131.4k | 572k | 1.503 |
| both | 117.1k | 516k | 1.340 |
| the doubling as 4M + 4S with ten small operations, in ecp_nistz256's order | 104.7k | 484k | 1.198 |
| the reduction round as one 128-bit difference | 96.5k | 444k | 1.104 |

| BLS12-381 pairing | Cycles | Instructions | Cycles / blst |
|---|---:|---:|---:|
| base | 1.596M | 9.76M | 1.263 |
| unreduced Fp2, Fp6, Fp12 products, the sparse line product, the Fp4 squarings | 1.368M | 7.54M | 1.083 |
| operands by reference | 1.326M | 7.45M | 1.049 |
| no inversions for decoded points | 1.303M | 7.34M | 1.031 |
| Fp2 squaring through `sqW`, Fp12 squaring combined after the reductions, the Frobenius constant in Fp2 | 1.291M | 7.16M | 1.022 |

The pieces, in the same locked run (cycles, the fewest of 15 or 9 runs of a loop; the
competitors' own primitives called through their C symbols): a P-256 product in four
independent chains 20 cycles and 115 instructions (AWS-LC's `mul_mont` 23 and 137; before
the last step 23 and 130), a square 17 and 93 (19 and 109), five doublings 1,140 (five
`point_double`: 1,182), an addition 421 (`point_add`: 405), [k] P 88.6k; the inversion
4,925 (s2n-bignum's `bignum_montinv_p256`: 3,160). The Miller loop 539k cycles and 3.05M
instructions (blst's 513k and 2.93M), the final exponentiation 727k and 4.09M (723k and
3.99M), an Fp12 product 4,306 (3,896), an Fp12 square 2,952 (2,808), a cyclotomic square
1,756 (1,784), the sparse product 2,638 (2,582), an Fp2 product 199 (214).

Tried and not kept (same run unless a load is given): the five doublings inlined into
the window loop (time over AWS-LC's 1.328 against 1.229 as a call, a locked A/B at load
40, and a megabyte more of C); the P-256 product with the reduction interleaved row by
row, as the assembly has it (five doublings 1,197 cycles against 1,134; alone it is 23
cycles against 20); the field products as calls inside the doubling (1,214); ecp_nistz256's
statement order for the addition (440 cycles against 421), the addition without the
identity selection (447) and with reference parameters (430); the Fp12 squaring combined
in the wide domain (17,669 instructions against 16,894, a count, which the load does not
change). The formula's textbook order of
the doubling cost 5% under the scheduling pass (1,303 cycles against 1,247 with `--opt-off
sched`, measured outside the lock before the last step); ecp_nistz256's order is the same
either way (1,237 and 1,238). Not built because the count does not pay: an affine table
(one inversion and the normalisation cost what the 51 mixed additions save), a table with
a common Z (one product per window), cached Z^2 and Z^3 (the scan of 20 words instead of
12 costs what the two products save).

What is left for P-256 against the assembly (the goal of 1.1 is not met by the scoreboard's
times): the inversion (4.9k cycles against 3.2k; s2n-bignum's divsteps keep f, g and the
matrix in one word; `lib/crypto/src/field/safegcd.clvr` is shared with X25519 and Vesta), the
addition's 421 cycles against 405 at fewer instructions (2,059 against 2,130; the cause is
not found), and the table scan (about 470 instructions a window against 228 with NEON, at
about the same cycles). For the pairing: the towers still copy coefficients in and out of
flat arrays (§16.8 item 2: an Fp12 product is 24.0k instructions against blst's 22.9k),
the modulus is rematerialised as immediates in every product and wide addition (106 of
the 450 instructions of the 6-limb Montgomery product), the Fp12 inverse and Frobenius map
are 83k and 10.8k instructions against blst's 68k and 7.4k, and compressed cyclotomic
squarings (Karabina) are not tried. [k1] P + [k2] Q and secp256k1's endomorphism keep the
projective accumulator. The complete last addition of `mulJac` is never needed on P-256
(n mod 32 = 17) or P-384 (19), so no test reaches its exceptional case; a curve that
needs it (n mod 32 in 1 .. 16, cofactor 1, no endomorphism) is not instantiated.

Constant time and trust: `mulJac`, `addJ`, `dbl5JJ` and the field code they inline compile
to arm64 with no conditional branch other than loop counters and the stack check (read
from clang's assembly of the final sources; the ECDH exports keep the base's one branch
on the result flag; `clever secrets` has nothing to check, §16.8 item 8). `clever trust`
lists no new assumption. Checked trap sites: 327 to 336 in `ecdsa.clvr`, the `x + 1` of
`lookup` at the three lookups of `mulJac` on each curve (x is the six window bits, so it
is below 64, but it comes from the scalar and the compiler does not see the bound; the
base has the same site twice in `mulPlain`, and clang folds it: no branch in the
generated code); 140 to 149 in `bls12381.clvr`, the same six in the `mulJac` of G1 and G2,
which is not called there, and three on the public coefficient index of `partW`, as
`part` has. The trust goldens of `tests/trust/golden` for the programs over these modules
are not regenerated in this stream (they need the merged compiler). Tests: the strict
differential run on interp, C, wasm and JS of `ecdsa`, `bls12381`, `montfield`, `x448`,
`ed448`, `towers` and `weierstrass`; 75 new [k] G calls on the edges of the Jacobian
windows (k = n - 2 j, k below 32, zero low digits, the top window's digit 2). The Lean
model target and `tests/run.sh` were not run in this stream (left to the batch run).
`x25519.clvr` compiles to the same C as before.

**Secret Jacobian windows, compressed squarings** (`feat/v01-sweep`, 2026-11-22). Since the
`Secret<..>` migration ECDH had run on the complete projective formulas over secret
coordinates, with none of the work above (the public `mulJac` and `mulGlv` had no caller
left): P-256 2.84x and secp256k1 1.97x their competitor. The Jacobian windows, P-256's
shift reduction and secp256k1's endomorphism now run on secret values (§16.2, §16.3), and
the pairing has projective Miller steps, compressed squarings and the one-pass p^2-power
map (§16.4). `bench/scoreboard.py --rows bls12381-pairing,p256-ecdh,k256-ecdh --competitors
--checkout before=<f2cd19cb>`, 15 rounds in one locked session, load 3.5 to 3.9:

| Row | now | before | Competitor | now / it |
|---|---|---|---|---|
| BLS12-381 pairing | 262.41 us | 296.95 us (0.884x, 15/15) | blst 0.3.16 with assembly: 290.80 us | 0.902 (win, 15/15) |
| P-256 ECDH | 22.53 us | 55.89 us (0.404x, 15/15) | AWS-LC (s2n-bignum's `p256_montjscalarmul_alt`): 19.67 us | 1.153 (loss, 0/15) |
| P-256 ECDH | | | RustCrypto p256: 64.68 us | 0.349 (win) |
| secp256k1 ECDH | 23.12 us | 38.23 us (0.609x, 15/15) | RustCrypto k256: 19.38 us | 1.195 (loss, 0/15) |

Per call (`/usr/bin/time -l`, the fewest cycles of alternating runs under the lock): the
pairing 1.131M cycles and 6.290M instructions against blst's 1.255M and 6.963M (0.902 and
0.903), P-256 ECDH 97.7k and 478.6k against AWS-LC's 84.7k and 426.7k (1.153 and 1.122),
secp256k1 ECDH 99.9k and 437.9k against k256's 83.2k and 435.6k. The pairing, one step at
a time (21 runs per step, blst in the same run):

| BLS12-381 pairing | Cycles | Instructions | Cycles / blst |
|---|---:|---:|---:|
| f2cd19cb | 1.277M | 7.136M | 1.021 |
| compressed squarings in the exponentiation by x (all six powers, one inversion) | 1.198M | 6.655M | 0.958 |
| Miller steps in homogeneous projective coordinates (3M + 6S doubling) | 1.179M | 6.539M | 0.937 |
| the first line taken as f | 1.176M | 6.516M | 0.935 |
| the p^2-power map in one pass | 1.168M | 6.481M | 0.929 |
| the compressed chain to 2^57, three decompressions | 1.162M | 6.415M | 0.926 |
| t^2 by the cyclotomic squaring; the Fp4 squaring returns a tuple | 1.155M | 6.377M | 0.920 |
| s^105 as s^(7 · 15) | 1.142M | 6.310M | 0.910 |
| the wide `redc` round's low carry as the carry of t[0] + k M[0] (`neg`, `cmn` for `cmp`, `cset`, `cmp`) | 1.130M | 6.292M | 0.899 |

The Miller loop is 504k cycles against blst's 515k, the final exponentiation 610k against
725k, a doubling step 1,803 cycles (2,214 in Jacobian coordinates), a compressed squaring
1,144. P-256 ECDH, each step in its own run: the secret Jacobian windows with
`redcP256Secret` and `wideSqSecret` inlined 241.9k to 105.6k cycles (1,216k to 547k
instructions); no fifth word in the reduction round 107.5k to 105.8k; the add-back
conditional subtraction 105.8k to 100.9k; the masked OR table scan 100.9k to 99.4k (499k to
486k instructions). secp256k1's endomorphism on secret scalars: 142.5k to 100.4k (166.1k at
f2cd19cb). The doubling on (X, 2 Y, Z) costs 105.6k against 105.2k for the halving form, which
the extension fields cannot offer on secret values (the plain no-halving formula: 108.2k).
The pieces against AWS-LC: five doublings 1,171 cycles (`point_double` five times: 1,191),
an addition 458 (`point_add`: 417), the inversion 4,964 (`bignum_montinv_p256`: 3,172),
[k] P 92.4k (`EC_POINT_mul`: 80.8k).

Tried and not kept: the Fp2 squaring as two Montgomery products for N > 4 (no gain, 97k
more instructions); six decompressions in the exponentiation by x (the chain to 2^57 saves
6.0k cycles); an explicit subtract-with-borrow pair in P-256's reduction round (103.2k
against 98.0k); carry folding in `wideSqSecret` (the same cycles, 5k fewer instructions, so
it stays the twin of `wideSq`) and in `wideSecret` (5k more instructions); doubling orders
with a shorter critical path (97.7k, 101.8k and 106.3k against 98.0k: the doubling is bound
by instructions, not latency); the add-back conditional subtraction for every modulus
(secp256k1 the same cycles, 36k fewer instructions; not kept in the generic path). Not
built: blst's (-2 x P, 2 y P) line folding (`groth16.clvr` relies on the line convention),
lazy Fp2 sums as Karatsuba operands (needs 8 m < R), a variable-time inversion (not
constant time).

What is left. For P-256 against s2n-bignum's `p256_montjscalarmul_alt` (4-bit windows and a
3M + 5S doubling that folds several additions into one reduction, which the field interface
cannot express for every instance): the inversion (1.8k cycles, about 2%; `safegcd.clvr` is
shared) and the addition (458 against 417). For secp256k1 the product of a secret element
is a call per use (`mulSecretCall`), where P-256's is inlined. For the pairing, six Fp
inversions at about 10.1k cycles (about 5%: montfield's safegcd against blst's assembly)
and the towers' Fp12 product (4.17k against 3.91k cycles) and squaring (2.95k against
2.81k). Constant time: `Bls12Fp2.isZero`'s `&&` compiled to a branch on secret data, so
the decompression's zero test ORs the words; the pairing, `mulJacSecret`, `addJSecret`,
`dblsJSecret` and `mulGlvSecret` branch only on loop counters, public constants and the
stack check in the generated arm64 code, and `clever secrets lib/crypto/src/ec/ecdsa.clvr` lists
the same 12 declassify sites as before. Tests: the strict differential run on every
target (4,238 ECDSA and ECDH calls on C), the trust goldens, the laws (`redc_p256_top_word`
and `bls_x_bits` proven by bv). The z2 = 0 branch of the decompression is not reached by a
test; its identity was checked numerically on random points of the subgroup.

### 16.8 What the language made awkward (findings of the curve kit)

1. **Tuples hold scalars only.** A function cannot return two field elements: BLS12-381's
   Fp4 squaring returns one 24-word array and the caller copies the halves out
   (`blsFp4Sq`, `blsHalf`). Fixed: §16.9.1.
2. **No abstract element type in a module's interface.** Every field instance's element
   must be `Array<U64, W>`, so the towers flatten Fp12 into 72 words; every coefficient
   access copies (`c0`, `part`) and every result is re-joined (`join`, `join3`). A
   `type E` member in the module signature (with records of the base's E) would remove
   the copies and the index arithmetic. Fixed in the language: §16.9.2 (the towers are not rewritten yet).
3. **`const fun` may call only `const fun`s.** The runtime operations take references and
   are `inline fun`s, so every compile-time constant (R^2, Frobenius coefficients, square
   root constants, the curve constants in Montgomery form) needs a second, by-value copy of
   the arithmetic: `cmul`, `cadd`, `cneg`, `cpow`, `ceq`, ... in `MontField`, `QuadExt`
   and `CubicExt` (about 250 lines). Fixed in the language: §16.9.3 (the duplicates are not removed yet).
4. **Instance parameters are duck-typed, with no default or optional members.** The next
   layer's uses decide the interface, so `MontField` carries identity stubs (`frob`,
   `mulByGen`), `QuadExt` a `cgenPowHalfChar` and `CubicExt` a `sqrt` that always fails.
   A declared module signature with defaults would make the interface explicit.
5. **Monomorphization has no sharing.** Each instance is a full copy: `clever c` of
   `ecdsa.clvr` (three curves, six fields) writes 134k lines of C in 2.8 s, and
   `bls12381.clvr` 90k; the reference interpreter's run of the BLS12-381 tests takes about
   100 s. Instances that differ only in constants could share code.
6. **Large values by value.** Fp12 values (576 bytes) and G2 points (3 x 96 bytes) are
   passed and returned by value through deep call chains; the direct wasm emitter's fixed
   64 KiB shadow stack overflowed (now the module's stack limit, §16.4).
7. **Exports take fixed-size arrays.** Test inputs of other sizes (Wycheproof signatures
   of the wrong length, 57-byte X448 keys) cannot be passed at all, and variable-length
   point encodings travel as a full-size buffer plus a `len` argument.
8. **Constant time is by convention.** The kit is written branch-free in secrets (masks,
   scanning lookups) but does not use `Secret<..>` types, so nothing checks it. Still so after
   `Secret` in function types (§3.11 status, 2026-11-12): checking the scalar path means
   secret coordinates (`Point` of `Array<Secret<U64>, F.W>`), so every `MontField` operation
   over secret limbs, while the public paths (decoding, `ecdsaVerify`, `toAffine`'s
   validity) branch on results of the same operations. A function is not polymorphic in
   secrecy (SPEC-v1 §9.2), so the kit would need either label-polymorphic functions or a
   secret copy of the field and group code beside the public one: neither is a small change.
9. **Specialisation is manual.** The generic `MontField` loses 5% per Pasta product and 15%
   in the MSM against the module that spells out Pasta's limb shape (§16.2): the compiler
   folds the constant limbs but does not restructure the reduction.

### 16.9 Language fixes for the curve kit (stream `core-gaps`, 2026-11-12)

#### 16.9.1 Tuples hold any value

SPEC-v1 §4.2 as amended: a tuple component may be anything generic code holds (§3.2):
`Bool`, integers, floats, arrays, records (heap records included), enums, `Option`,
`Result`, `Bytes`, `Buf<T>`, `String`, `Map`, `Set`. Still: 2 to 8 components, no nested
tuples, no `Vec` or slice component next to a non-scalar one, no `Secret` component next to
a non-scalar one (`not implemented yet`), and a tuple type is still only a function result
(no tuple parameters, variables, fields, array elements, payloads or type arguments). So
`fun mul2(a: E, b: E): (E, E)` returns two field elements.

- A tuple whose components are all scalars or `Vec`s is v1's multi-result function,
  unchanged on every target and at exports.
- Any other tuple is the generic record `Tuple$n<T0, .., Tn-1>` with fields `_0`, ..,
  `_{n-1}`, which Elab declares on first use; error messages print it as `(T0, T1)`. A
  tuple literal builds it (components left to right), `val (a, _, c) = e` destructures it
  like a record: `e` is evaluated into a temporary, each named component is bound to a copy
  of its field (a heap handle to a second reference, a heap record to a record of second
  references), and the temporary, with every component not named, is dropped at the end of
  the scope, so each heap value is dropped exactly once (§2.3: destructuring moves the
  whole tuple). `result.k` in `ensures` reads field `_k`.
- Since it is a record, Mono, Ownership, Lower, the C, wasm-c, JS and Lean-model backends
  treat it as one (a struct by value in C, a structure in the model). An exported function
  may return it; every target renders it as a tuple, `([1, 2], P(1, 7))`. The direct wasm
  emitter (frozen, SPEC-v2 §0.3 rule 7) runs such a tuple when it holds no heap value.

Tests: `tests/cases/tup_values` (two field elements, mixed scalar, record, enum and
`Option` components through `if`, `when` and `return`, heap components moved in and out
and dropped by `_`, a generic `(T, T)`, eight components, evaluation order with a trap,
`result.0`, a `String` and a heap record, an exported tuple; model in
`tests/models/expects/poly.py`), `err_tup_rec_{param,var,array,vec,typearg,option,secret,arity,field}`.

#### 16.9.2 Type members of modules

SPEC-v2 §3.1 as amended: a module may declare `type E = T`, a member that names the type
`T` (written with the module's parameters and members, e.g. `type E = Array<U64, N>`), so a
module parameter's interface has an element type: a module over `F: MontField` writes its
parameters, results, locals and records over `F.E`, and the size of `F.E` is whatever the
argument instance makes it.

- Inside the module, `E` means the member; from outside an instance `X`, `X.E`; through an
  instance parameter `F`, `F.E` (checked against the declared module's members, like every
  `F.d`, and against the argument's in each copy: `module parameter F (an instance of B,
  here Bi) has no member E`).
- Instantiation replaces every use by the type, renamed in its instance (`Array<U64, X.N>`),
  so a `type` member is not a declaration after `Core/Instantiate.lean`: nothing in Elab,
  the backends or the Lean model changes, and every target runs it. A `type` member may use
  the members declared before it and the `type` members of its instance arguments, so
  towers stack: `Quad(F)` with `data E(val c0: F.E, val c1: F.E)` over `Limbs(N, P)` with
  `type E = Array<U64, N>`, and `Quad` over that `Quad`.
- It names a type, not a constructor: `E(..)` builds an `E` only when `E` is a `data`.
  `type` at top level is an error (`type E is a module member`); `type` is a contextual
  keyword.

Tests: `tests/cases/gen_type_member` (array and record element types, a tower of three
levels, a `type` member using an earlier one, a tuple of two `E`s; model in
`tests/models/expects/generics.py`), `err_gen_type_{toplevel,missing,unknown}`.

#### 16.9.3 `const fun` calls any logic function

SPEC-v2 §3.1 as amended: the body of a `const fun` may call any function that compile-time
code may call (§7.3): any logic function, including `inline fun`s with `&` parameters,
recursion with a measure and other modules' members, but no `extern` (not even a `pure
extern`), no capability member, no non-comptime `partial fun` and no `comptime fun` (a
`const fun` also runs at run time). The error names the callee and why:
`a const fun may be evaluated at compile time, so it cannot call host: ...`. Everything the
evaluation reaches is checked as before, and a `const fun` is still by-value in its
parameters and free of `Secret`. So a constant such as R^2 or a Frobenius coefficient is
computed by the run-time `mul` and `pow`.

A constant initializer (and so a `const fun` it calls) may also call generic functions,
trait methods and associated constants: the compile-time evaluation runs Mono over the
functions it reaches before lowering them (it lowered generic bodies before, and failed with
`load of aggregate type T` or `function Tr.m has no body`), adding each impl function an
instance resolves to.

Tests: `tests/cases/gen_constfun_calls` (a `const fun` over a module's `inline fun` with
`&` parameters, a constant initializer calling a run-time function, a recursive logic
function under a `const fun`, generic calls in a `const fun` and an initializer; model in
`tests/models/expects/generics.py`), `err_gen_const_calls_{extern,partial}`. The v2 test
`err_gen_const_calls_fun` (a `const fun` calling a plain `fun`) is now a valid program and
was removed.

#### 16.9.4 Leftovers of §3.11

- **Arrays have `Eq` and `Ord`** when their elements do: a type parameter bounded by `Eq`
  or `Ord` may be instantiated at `Array<E, n>`. Elab writes the impl the first time a
  bound needs it, as the functions `Eq.eq<Array<E, n>>` (`a == b`, element by element) and
  `Ord.compare<Array<E, n>>` (the `compare` of the first elements that differ, `Equal` if
  none do; `Ord` brings `Eq`), so Mono and the Lean model (an `instance` of the class)
  see an ordinary impl. Nested arrays and arrays of records with impls work; an array of
  `F64` or of a record without the impl does not implement the trait (the usual error).
  The laws of `Eq` and `Ord` are not stated for these impls (they follow from the
  elements').
- **Tuples compare**: `t1 == t2`, `!=`, `<`, `<=`, `>`, `>=` where both operands are tuples
  (calls or literals; tuples are still not values). Both are evaluated, left first, and
  destructured, then compared component by component with each component's operator:
  `==` when all are equal, the order lexicographic. Different arities are the
  destructuring error; a component without the operator is that operator's error.
  A tuple still cannot be a type argument, so `T: Eq` never meets one.
- **Unqualified trait methods in impls**: inside an `impl` (plain or generic), `m(..)` for a
  method `m` of the trait or its supertraits calls it at `This` (`zero()` is `This.zero()`,
  `isZero(x)` is `x.isZero()`), as in the trait's default bodies, unless a top-level
  function is named `m`.
- **Associated constants and generic functions in constant expressions**: `U64.W` and
  `T.W` (in a generic body) are calls of the impl's constant, and a constant initializer,
  array size or `const fun` may use them: the compile-time evaluation runs Mono over what it
  reaches (§16.9.3), adding the impl functions the reached trait methods resolve to.
- **`clever fmt`** wrote `if (c) !x` as `if (c)! x`: a `!` after a `)` was taken for the
  postfix `!`. The `)` that closes the condition of `if`, `while`, `for` or `when` ends no
  value, so a `!` after it is the prefix operator (golden `tests/fmt/cases/prefix_bang`).

Tests: `tests/cases/poly_eq_more` (arrays, nested arrays and arrays of derived records
through `T: Eq` / `T: Ord`, every tuple operator, evaluation order, a tuple with an array,
`zero()` in a plain and a generic impl, `U64.W` in constants and an array size, `T.W` in a
generic impl; model in `tests/models/expects/poly.py`), `err_poly_array_{eq_elem,ord_float}`,
`err_tup_compare_{arity,order}`.

Not done: `MontField`, `QuadExt` and `CubicExt` still carry their by-value twins (`cmul`,
`cadd`, `cpow`, ...); deleting them in favour of the run-time operations is left to the
curvespeed stream with the tower rewrite below.

Not done: `lib/crypto/src/field/towers.clvr` still flattens its elements into `Array<U64, W>`.
Rewriting it over `F.E` (`MontField` gets `type E = Array<U64, N>`, `QuadExt` and `CubicExt`
get `data E(val c0: F.E, ..)`, the `c0`/`c1`/`join`/`part` copies go) is left to the
curvespeed stream, which owns the tower's speed and is changing those files.

---

## 17. std: the standard library

Owner: `stdlib` (2026-11-13). What ordinary programs need beyond the language: collections,
text, math, encodings, time. Each module is a subsection with its surface, its laws (stated as
Clever `law`s where a law makes sense, tested by `clever test` and by the differential run)
and the targets it runs on. The rule of §0.3 holds: every module works on interp, C, wasm-c,
JS and the Lean model, or says here why not. Which laws are proven (by Clever's kernel or by
Lean), which are tested and which properties have no law yet is in
`docs/guides/PROOF_STATUS.md`, section `lib/std`, from `clever prove` on each module.

*Numbering:* the subsections run §17.1–§17.6, then §17.11–§17.13. Numbers §17.7–§17.10 were
never used (no version of this file had them), and nothing in the repository cites them; the later numbers are
kept because code comments and commit messages cite §17.11–§17.13.

### 17.1 `Map` and `Set` as a B+tree

§2.9 planned it: Map v3.0 (one sorted buffer, O(n) insertion and removal) is replaced by a
B+tree **in the same single byte buffer**, behind the same surface (§2.2) and the same model
(`Clever/Model/Map.lean`), so nothing else in the language changes: a map is still erased to
`Bytes` (moves, drops, `share()`, copy-on-write), the empty map is the empty buffer and
allocates nothing, and iteration order is ascending key order.

- **Costs.** `get`, `contains`, `set`, `add`, `remove`, `update`: O(log n) node visits (a
  scan of at most 32 key slots per node for scalar keys, a binary search for byte-string
  keys); `remove` finds the key and its value on one descent. `first()`: O(1); `last()`:
  O(log n). Iteration: O(1) per entry (the leaves are linked); `range(lo, hi)`: O(log n) to
  find both ends. Removal is O(log n); the rebuild below is O(n) and runs after Ω(n)
  removals, so it adds O(1) amortised.
- **Layout** (`Core/MapGen.lean`; all words little-endian). A 48-byte header (`count`,
  `root`, `height`, `free`, `garbage`, `first`), then nodes and key blobs. A node has room
  for 33 keys (at most 32 between operations; every node but the root keeps at least 16):
  `n`, `next` (the next leaf), the key slots, then 33 values (a leaf) or 34 child offsets (an
  internal node). A scalar key slot holds the key's bytes (`Bool` 0/1); a `Bytes`/`String`
  key slot holds the offset of a blob `[rc: U32][len: U32][bytes]`, shared by the leaf entry
  and every separator copied from it. Insertion splits a full node (16 keys stay, the rest
  move right, a separator goes up; a full root gets a new root above it); removal borrows from
  a sibling with more than 16 keys, else merges with it, and a root left with one child is
  replaced by it. Freed nodes go to a free list; when the garbage (free nodes and dead blobs)
  is more than half of a buffer of at least 8 KiB, the map is rebuilt by bulk loading: the
  `count` entries fill `⌈count / 32⌉` leaves evenly in key order (each at least 16 when there
  are two or more), then each internal level puts its `c` nodes under `⌈c / 33⌉` parents
  evenly, the separator before a child being the least key of its subtree; O(count), no
  searching (it was `count` insertions before 2026-11-17). A map whose last key is removed is
  the empty buffer again.
- **Pad** (scalar keys, 2026-11-17). Every key slot of a node at or past its count holds
  all ones (the *pad*), which is at least every key of the key type. Every edit that empties
  a slot pads it (a removal, a borrow and `drop` pad the one slot freed; a split pads the
  moved-out half; a node taken from the free list or appended is padded whole), so the
  in-node search is a scan of the slots that stops at the first key not below the search
  key: `lb` (the slot of `k` in a leaf) counts keys `< k`, `ub` (the child for `k`) counts
  keys `<= k` and takes the minimum with the count, since a pad equals the greatest key. The
  scan never tests the count; it is a `for` loop with `break` over the 32 slots, which clang
  unrolls. The node moves (`mv`) and the scans take a `requires` that their ranges lie in the
  buffer, checked once per call (or discharged at it), so their loops carry no bounds checks
  (SPEC-v2 §1). Byte-string keys keep the binary search over blobs and are not padded; each
  step compares a *prefix word* first (2026-11-17): the blob's first 8 bytes read big-endian
  and masked to its length against the search key's first 8 bytes zero-padded (computed once
  per node), and reads the bytes after the 8th only when the words are equal and both keys are
  longer. A short blob at the very end of the buffer, without 8 readable bytes, is compared
  bytewise; the bytes read past a short blob are initialized buffer bytes, masked off.
- **Iteration** (`for ((k, v) in m)`, `for (k in s)`, `m.range(lo, hi)`): Elab desugars it to
  a cursor loop (`leaf << 6 | slot`) bounded by `len` steps, so the Lean model's `while` has
  its measure; `range` with `hi <= lo` is empty. A `&Map` / `&Set` parameter can be iterated
  (it could not before: the loop's view of the map lost the parameter's borrow mode).
- **Model.** Unchanged: `Clever.Model.Map` is the sorted association list, and its laws
  (`get` after `set`/`remove`/`update`, `len`, sorted iteration) are proven there (§2.10).
  `Clever.Model.MapTree` proves, in Lean and with the generator's constants (`MapGen.cap`,
  `MapGen.half`), the algorithmic facts the tree code relies on, over a list model of a
  node: the padded scan computes `lb` and `ub` exactly (`scan_lt`, `scan_le`); a removal
  that pads its freed slot, an insertion into the first pad and a split that pads from `h`
  keep the slots padded (`slots_erase`, `slots_insert`, `slots_take`); the rebuild's leaves
  hold at most 32 and, with two leaves or more, at least 16 entries, `count` in all
  (`leafShare_le`, `leafShare_ge`, `leafShare_sum`), and each internal level gives every
  parent at most 33 and, with two parents or more, at least 17 children, a lone root at
  least 2, with fewer parents than nodes (`childShare_le`, `childShare_ge`,
  `level_shrinks`); for byte-string keys, different zero-padded 8-byte prefixes read
  big-endian order two keys as the bytewise order with a proper prefix first does
  (`be_lt_iff`, `pad_ne_lt`, `word_lt`), and equal ones with a key of at most 8 bytes leave
  the order to the lengths (`pad_eq_short`). `proofs/map_model_audit.lean` audits both
  modules (59 theorems; axioms `propext`, `Classical.choice`, `Quot.sound`).
  The compiled tree is linked to them by testing: `tests/cases/heap_map_laws` states the same
  laws over real maps of six keys and of up to 1500 scrambled keys (`set_get_big` …, trees
  with internal nodes, splits, borrows and merges), run by `clever test` in the `tests/tools`
  heap section and on chosen inputs by the differential run on every target;
  `tests/cases/heap_map_tree` checks trees of height 2 and 3 against a Python model (scrambled
  churn, draining from either end to empty and refilling, ranges across leaves, every key
  width, byte-string keys with shared blobs and the rebuild, copy-on-write of a deep tree);
  `heap_map`, `heap_map_bytes`, `heap_map_update` and `apps/kv`'s table laws (`apps/kv` has
  since moved to clever-redis, §9.7) are unchanged and pass. `tests/cases/heap_map_edges` (2026-11-17, Python model) puts the greatest key of
  `U64`, `U32`, `U16`, `U8` and `Bool` (equal to the pad) in trees of several levels and
  looks it up, ranges to it, removes it and puts it back, and follows rebuilds with more
  insertions and removals (splits, borrows, merges of a bulk-loaded tree) for scalar and
  byte-string keys, and (`odd`) byte-string keys of 0 to 12 bytes from {00, 01, 7f, 80, ff}
  (zero bytes, proper prefixes, keys on both sides of the prefix word); `oddTail` looks keys
  up right after each insertion, so the comparison meets a short blob at the very end of the
  buffer (fewer than 8 bytes after its length) and takes its bytewise path, not the prefix
  word (making that path skip a byte fails both `odd` and `oddTail`).
- **Not proven:** that the B+tree code refines `Clever.Model.Map` (the model is proven, the
  compiled code tested), and that the generated Clever code performs the list operations of
  `Clever.Model.MapTree` on its bytes (tested by the cases above on every target). Heap accounting changes (a map's buffer is larger than the sorted
  array: about 1.6 times for random insertions of `U64` keys), which no test pins.

#### 17.1.1 Benchmark

`bench/map/run.sh 5 OLD_CLEVER` (2026-11-13, Apple M5 Max, load below 8, the bench lock held):
`Map<U64, U64>` with random keys from splitmix64, `clever c` + clang -O3, best of 5, against
Rust's `std::collections::BTreeMap` (`cargo --release`) doing the same work, and against the
same file compiled by the compiler before the B+tree (Map v3.0's sorted array, best of 1).
Every row builds the map first (`insert` is only that; `lookup` adds n lookups, half hits;
`remove` removes every key in another order; `iterate` adds 10 full iterations).

| op | n | B+tree | sorted array | Rust BTreeMap | tree / Rust | sorted / tree |
|---|---|---|---|---|---|---|
| insert | 10^3 | 0.047 ms | 0.328 ms | 0.020 ms | 2.35 | 7.0 |
| insert | 10^4 | 0.653 ms | 23.9 ms | 0.466 ms | 1.40 | 36.5 |
| insert | 10^5 | 8.87 ms | 2474 ms | 7.04 ms | 1.26 | 279 |
| insert | 10^6 | 144 ms | – | 124 ms | 1.15 | – |
| lookup | 10^5 | 14.7 ms | 2486 ms | 13.1 ms | 1.12 | 169 |
| lookup | 10^6 | 242 ms | – | 247 ms | 0.98 | – |
| remove | 10^5 | 27.6 ms | 2936 ms | 15.0 ms | 1.83 | 107 |
| remove | 10^6 | 377 ms | – | 231 ms | 1.63 | – |
| iterate | 10^5 | 9.92 ms | 2433 ms | 9.05 ms | 1.10 | 245 |
| iterate | 10^6 | 157 ms | – | 181 ms | 0.87 | – |

(The sorted array is not run at 10^6: quadratic insertion.) At 10^5–10^6 keys the B+tree is
within 0.9–1.3× of Rust's `BTreeMap` for insertion, lookup and iteration and 1.6–1.8× for
removal (rebalancing moves 8-byte words through checked buffer accesses); small maps pay a
fixed cost per operation (the 48-byte header, a node of 552 bytes for the first key).

**After the padded nodes** (2026-11-17, stream `std-ordered-map`; `docs/perf/MAP.md` has the
full table, the fresh-key rows and what was tried): `bench/map/run.sh 7 OLD`, the bench lock
held, load 8.4 → 6.3, one thread, ms; *before* is the compiler of `main` at 2187d47; Rust is
now built with fat LTO, one codegen unit, `target-cpu=native`, twice (system allocator and
mimalloc), the faster taken per cell. 10^3 rows: best of 301, three alternating rounds, load
12.6. The `lookup`, `remove` and `iterate` rows (and the fresh-key ones) each **build the
n-key map first**, in Rust as in Clever. A row is the build plus the operation, not the
operation alone. By subtracting the `insert` row (derived, not measured), at 10^6 the lookups
alone are 0.68×, the removals 0.74× and ten iterations 0.46× Rust.

| op | n | before | after | Rust BTreeMap | before / Rust | after / Rust |
|---|---|---|---|---|---|---|
| insert | 10^3 | 0.040 | 0.015 | 0.016 | 2.50 | 0.94 |
| insert | 10^6 | 132.0 | 85.3 | 113.8 | 1.16 | 0.75 |
| lookup | 10^3 | 0.060 | 0.024 | 0.024 | 2.50 | 1.00 |
| lookup | 10^6 | 228.5 | 168.0 | 234.9 | 0.97 | 0.72 |
| remove | 10^3 | 0.117 | 0.032 | 0.031 | 3.77 | 1.03 |
| remove | 10^6 | 382.1 | 176.7 | 237.3 | 1.61 | 0.74 |
| iterate | 10^3 | 0.050 | 0.025 | 0.022 | 2.27 | 1.14 |
| iterate | 10^6 | 147.9 | 125.9 | 201.5 | 0.73 | 0.62 |
| insert, fresh keys | 10^3 | 0.053 | 0.035 | 0.038 | 1.39 | 0.92 |
| remove, fresh keys | 10^5 | 26.74 | 11.49 | 14.04 | 1.91 | 0.82 |

`Map<U64, U64>` ties `BTreeMap` at 10^3 (iteration of a 1,000-key map excepted: 1.14×) and is
0.6–0.9× at 10^4–10^6 for every operation. Byte-string keys (`bench/vec`, `Map<String,
Buf<U64>>` against `BTreeMap<String, Vec<u64>>`, one thread) are slower. Against the fastest
of four Rust builds (stock and LTO + `target-cpu=native`, each with the system allocator and
with mimalloc; mimalloc won every cell; load 12.1 → 6.7), at 10^3 / 10^4 / 10^5 / 10^6
`mapInsert` is 1.49 / 1.65 / 1.71 / 1.88× and `mapLookup` 1.39 / 1.44 / 1.55 / 1.78×. Against
the system allocator only, they are 1.19–1.59× and 1.07–1.53×. The prefix word improved
these; the padded scan does not apply to byte-string keys. The open gaps are in MAP.md.

### 17.2 Strings: `lib/std/src/strings/strings.clvr`, `floattext.clvr`, `bignum.clvr`

Text over the built-in `String` (§2.2: valid UTF-8 bytes; offsets are byte offsets into
`s.utf8`, a length in characters says so). Everything is ordinary Clever in package `std`,
so it runs on interp, C, wasm-c, JS and the Lean model (`tests/cases/std_strings`, 218 calls when written, 653 at v0.2.3
against `tests/models/expects/stdlib.py`, an independent Python model: Python's codec, integers,
`Fraction`s and `tests/models/floatmodel.py`).

| Area | Surface |
|---|---|
| UTF-8 | `utf8DecodeAt(b, i): Utf8Char?` (`c`, `len`; RFC 3629: shortest form, no surrogates, ≤ U+10FFFF), `utf8Encode(out, c): Bool` (false, nothing written, for a non-scalar), `utf8ErrorAt(b): U64?`, `isScalar(c)`, `fromUtf8Lossy(b)` (each maximal subpart of an invalid sequence becomes one U+FFFD, Unicode §3.9, as WHATWG and Python), `s.charCount()`, `s.isBoundary(i)`; validation and `for (c in s.codepoints())` are §2.2's |
| building | `data StringBuilder`: `stringBuilder()`, `add(&String)`, `addChar(U32)` (U+FFFD for a non-scalar), `addU64`, `addI64`, `addF64`, `size()`, `build(): String` |
| integers | `x.toStringRadix(base)` on `U64` and `I64` (`requires 2 <= base <= 36`, lowercase); `parseU64(s, base)`, `parseI64(s, base)`: `Result<_, ParseError>`, an optional sign (`+` for unsigned), digits of the base in either case, nothing else; `ParseError` = `Empty`, `InvalidDigit(at)` (byte offset), `Overflow`, `BadBase` |
| floats | `x.toStr()` on `F64`/`F32`: the shortest digits that read back to the same float, the closest such, a tie to the even digit (Burger–Dybvig free-format on big integers), laid out as ECMAScript's `Number::toString` (`1e+21`, `1e-7`, `0.000025`), with `-0`, `NaN`, `Infinity`; `x.toFixed(d)`: the exact value rounded half away from zero to `d` places, never an exponent, no sign on a result that is zero; `parseF64(s)`, `parseF32(s)`: correctly rounded (to nearest, ties to even, rounded once for `F32`, not through `F64`), an optional sign, digits with an optional point (at least one digit), an optional exponent, or `inf`/`infinity`/`nan` in any case |
| search | `s.find(n)`, `s.findFrom(n, i)`, `s.rfind(n)`: `U64?`; `contains`, `startsWith`, `endsWith` |
| pieces | `s.slice(from, to): String?` (null unless both are character boundaries, `from <= to <= len`), `trim`, `trimStart`, `trimEnd` (Unicode `White_Space`), `replace(from, to)` (all, left to right, not overlapping; an empty `from` changes nothing), `repeat(n)`, `toUpperAscii`, `toLowerAscii`, `padStart(width, fill)` / `padEnd` (width in characters) |
| lists | `data StringList` (the strings' bytes one after another and their ends: `Buf` holds no heap elements yet, §2.12): `stringList()`, `size()`, `at(i)`, `add(&String)`, `join(sep)`; `s.split(sep)` (n occurrences give n + 1 pieces, empty ones included; an empty separator gives the characters), `s.lines()` (`\n`, a `\r` before it dropped, no empty line after a final `\n`) |

Laws (in `strings.clvr`, tested by `clever test` in the `tests/std` section and on chosen
inputs by `std_strings.laws` on every target; **proven** by Clever's kernel (2026-11-17):
`utf8_roundtrip`, for every `U32`, by a case per sequence length, and `utf8_encodes_table`:
the bytes `utf8Encode` writes are those of `utf8TableSays`, RFC 3629's table written out
without a buffer (with the same shifts and masks: that it is the RFC's table is read, not
proven; generated inputs are vacuous for this law, so only the proof checks it);
the converse, `utf8_decode_canonical` (what `utf8DecodeAt` accepts is an encoding), is
proven by the kernel too (2026-11-22, one law per class of lead byte, the encoder rewritten
by `utf8_encodes_table`)): `parseU64(x.toStringRadix(b), b) == Ok(x)` and
the signed one for every base; `parseF64(x.toStr())` gives `x`'s bits for every `F64` and
`parseF32(x.toStr())` for every `F32` (NaN: the canonical NaN); `s.split(t).join(t) == s` for a
non-empty `t`; `trim` idempotent; `s.replace(a, a) == s`; `find` finds the first occurrence;
`utf8Encode` then `utf8DecodeAt` gives every scalar value back and refuses the rest. The
shortest form is checked against the model's own definition (the fewest digits that round
back, the closest of them) for edge values: subnormals, the largest finite value, powers of
ten and of two, halfway inputs of `parseF64` and `parseF32`.

Found 2026-11-17 by the review of `work/std-json-hash`, and fixed on main independently
(0455dea, with signed scaling: a long `d` shifts the divisor `10^k` up instead of `d`):
`ftFromDecimal` scaled only the numerator before its 64-bit quotient, so a text whose digits
outnumber the divisor's by more than about 60 bits (21 or more integer digits and a
fraction, `100000000000000000000.5`) lost the quotient's high bits and read as 7.77e18. The
branch's own fix was dropped on landing in favour of main's; `parse64` / `parse32` keep its
ten extra texts (up to 330 integer digits) against Python's `float`.

Language changes this needed (2026-11-13): `String` is the head of extension functions
(`fun String.trim(&this)`; `tyHead?`, the built-in names `len`, `utf8`, `share`, `compareTo`,
`codepoints` stay the built-in methods); a method call `x.m(..)` keeps, across packages, the
extension functions `m` of built-in receiver types (`F64.toStr`, `String.trim`: no type name in
the text brings them in, `Pkg/Resolve.lean`); `tools/clvsig.py` looks for `unsafe` code only in
the entry file of a package program, so a program that imports `std` (which holds the unsafe
`Buf<U8>` module of §11.4) is no longer left out of the Lean target (this also turned the Lean
target on for `gpu_reduce` and `gpu_flt`). Found and worked around, not fixed: `clever fmt`
fails ("fmt changed the tokens") on a long template with a two-argument method call inside
`${..}`; a template `"$x"` does not see a smart cast of `x` (`if (x != null) { "$x" }` is an
error about `U64?`); `return "text"` did not parse (a string literal after `return`; it
parses since); a heap
field cannot be passed as a `&mut` argument from a `&mut this` member (`this.f.append(..)` works).

#### 17.2.1 Fast paths, their references and the benchmark (stream `std-text`, 2026-11-17)

Every function above keeps its surface and its results (except the fix below); the hot
ones have a fast path, and the code they replaced stays in the module as the **reference**
that a law compares them with. **Fixed 2026-11-17** (review finding): `ftFromDecimal`, the
big-integer path of `parseF64` / `parseF32` and also the reference `parseF64Ref`, divided
with a quotient that had to stay below 2^64; for more than 19 significant digits and a
value of 2^64 or more with a fraction part (`100000000000000000000.0` gave
7766279631452242000) the quotient was truncated. Fast path and reference shared the bug, so
the comparisons below could not see it. Now the divisor is shifted instead when the digits
are long (a quotient of p + 3 or p + 4 bits), and two oracles that do not use the
reference check it: Python's exact model on 48 long decimals per format in `std_strings`
(every target) and `textcheck`'s `parse long D.000 vs D` (`D.000`, the division path,
against `D`, exact multiplication; the old code fails 115,064 of 2·10^5). New surface: `parseF64In(b, from, to)`, `parseF32In`, `parseU64In(b, from, to, base)`,
`parseI64In` (a number inside a larger byte buffer, no copy; `requires from <= to <=
b.len`; an `InvalidDigit` offset is an offset into `b`) and `StringBuilder.clear()`.

| Function | Fast path | Reference (law) |
|---|---|---|
| `toStr`, `addF64`, `json` numbers | F64 (2026-11-18, `perf/number-text`): the digits of a regular double from **one 192-bit product** (zmij's `to_decimal`; the scaling by 10^-(k+1) is Xiang JunBo's): x = v / 10^(k+1) in fixed point with 64 fraction bits, from `FT_G`'s power as 128 bits; `floor(x) + 1` or `floor(x)` when it lies in the rounding interval (frac(x) + hu >= 1, frac(x) <= hu, hu the half ulp), else `10 floor(x) + round(10 frac(x))`. A comparison within 16 units of 2^-64 of its threshold (256 for the rounding of the last digit), an exact tie included, is left to Schubfach, as are powers of two, subnormals and the largest exponent: the digits are Schubfach's for every input. The 16 digits by doubling multiply-high in vector lanes (`ftDigits16`: `Vec<U32, 4>`, `Vec<U16, 8>`; lane by lane on the JS target), the point inserted into the two digit words by masks and shifts, the text written in a local array and appended as one 32-byte copy, the length cut back. F32 and the fallback: Schubfach (Giulietti 2021, as the JDK's `DoubleToDecimal` / `FloatToDecimal`, except that one digit fewer is tried from `s >= 10`, not the JDK's two-digit minimum), 126-bit table `FT_G` (617 powers), digits 8 at a time (`ftDigits8`) into a local array, appended once. Both: the integer fast path; the least 2 (F64) / 7 (F32) subnormals and NaN / infinities / zeros keep the reference | `ftFormatRef` = Burger–Dybvig on big integers (`f64_shortest_ref`, `f32_shortest_ref`); Schubfach for the one-product digits (`f64_fast_schubfach`), `ftDigits8` for the vector digits (`digits16_ref`) |
| `F64.toFixed(d)` | (2026-11-18, `perf/json-2`) `ftFixed64`, for a double below 2^64 with at most 22 digits (a double without a fraction bit prints as its integer by `ftPushDec` and d zeros, any d): with the value f / 2^sh, m = f 10^d is one U128 (a widening product by at most 10^19, then times 10, 100 or 1000 by halves; below 2^127), n = (m + 2^(sh-1)) >> sh for sh up to 127 and 0 beyond, split once by 10^19 (not at all below 2^64), written with zeros first to max(its digits, d + 1) places in a local array, the last d moved up one place for the point (whole words, loaded before any is stored), appended as one 48-byte copy and the length cut back: no allocation but the output's. F32, a magnitude of 2^64 or more and more than 22 digits keep the big integers | `ftFixedRef`, the big integers (`f64_fixed_ref`: both signs, 0 to 25 digits, exponents drawn from where the fast path branches (the shifts 120 to 135, the fields 1070 to 1089, subnormals), fractions within 64 of the least and the largest, and doubles of few binary places with the digit count that leaves exactly one half) |
| `parseF64`, `parseF32`, `…In` | digit runs by words (2026-11-18, `perf/number-text`): the leading digits of 8 bytes (`digitRun`: the first byte that is not a digit, by a SWAR test whose lowest mark is exact), all 8 or the last ones; after a full word the next 16 bytes at once (a fraction of 15 or of 16 digits takes one path); one digit and a point without a word; an exponent of up to 6 digits from one word; within 8 bytes of the end of the buffer one digit at a time. Then F64 with a value v <= 2^53 and an exponent -22 .. 22: Clinger's fast path (one IEEE multiply or divide by an exact `FT_EXACT10[k]`); otherwise up to 19 significant digits: Eisel–Lemire as fast_float computes it (table `FT_P5`, 5^q for q = -342..308; no fallback, Mushtak and Lemire 2023), in unsigned arithmetic on q + 342; more digits keep the big integers. The core is inlined per format and returns one status word and the bits, so the `Result` is built once | `parseF64Ref` / `parseF32Ref` = `ftFromDecimal` (`f64_parse_ref`, `f64_parse_text_ref`, and on a range of a buffer with arbitrary bytes around it `f64_parse_in_ref`: same bits or the same error at the same offset) |
| `parseU64`, `parseI64`, `…In` | base 10, 1 to 20 digits (2026-11-18, `perf/number-text`): three words of eight digits (the last 8 bytes, the 8 before them, the first ones; the bytes that are not their digits zeroed by shifts), one test that every byte is a digit, no branch on the length; `parseU64In` tries this before it looks for a `+`. Everything else (other bases, more digits, any error, fewer than 8 digits within 8 bytes of the buffer's end): the loop, overflow against one precomputed cutoff (base 10: the first 18 digits unchecked) | a division per digit (`int_parse_ref`; on a range of a buffer `int_parse_in_ref`) |
| `addU64`, `addI64`, `toStringRadix(10)`, templates `"$x"` | std (2026-11-18, `perf/number-text`): 20 digits in a local array (`ftDigits16` for the low 16, two divisions for the 4 high ones), the last n appended as one 24-byte copy and the length cut back, no branch on the length. Templates (the prelude's `strFmtU64`): 8 digits per word by reciprocal multiplies, `pushLe64` | the digit loop `sbRadixGen` (`dec_ref`; the template's text in `tests/std/textcheck`) |
| `String(b)`, `String.fromUtf8`, `b.isUtf8()`, `utf8ErrorAt` | an ASCII prefix 64 bytes at a time (eight words or-ed); then the prelude's shift-based state machine (9 states as bit offsets in one 256-entry `U64` table) on the two halves in lockstep (the second from the first non-continuation byte after the middle), 16 bytes of each skipped while both are ASCII between characters | `utf8DecodeAt` one character at a time (`utf8_valid_ref`) |
| the same, on the optimized C build (since 2026-11-17, night) | `strIsUtf8Vec`, the **native alternative** of the state machine (`@native`, SPEC-v1 §8.5): the Keiser–Lemire lookup algorithm in `Vec<U8, 16>` code (three 16-entry tables per byte, as `bench/utf8`), 128 bytes a step with one test when all are ASCII, a block of 64, a zero-padded tail; under 64 bytes the state machine | the state machine above, which every other target runs (`utf8_native_ref`: the two agree, and agree with the decoder, on generated bytes and on texts of 64 bytes or more built from a seed) |
| `find`, `findFrom`, `contains`, `replace`, `split`, `lines` | 8 starting offsets per step (32 while none matches): the words at `i` and `i + len - 1` against the needle's first and last byte repeated (`zeroBytes`, exact), candidates verified; pieces copied whole | byte loops (`find_finds`, `pieces_ref`) |

**Proven, tested, trusted.** Nothing here is kernel- or Lean-proven: every law above is
**tested**, by `clever test` (`tests/std/run.sh`, 60 generated inputs each in the suite) and
natively by `tests/std/textcheck` (compiled by `clever c`; `textcheck quick` in the suite):
Schubfach against Burger–Dybvig on 2·10^5 random F64, 16 bit patterns either side of every
power of two and of ten, every F32 below 2^24; Eisel–Lemire against big integers on random
`m e x` texts, Clinger's path on `m e x` with m below 2^53 + 2 and x in -24 .. 24 (the four m
around 2^53 for every x; a mutant bound at 2^55 fails it), exact F64 and F32 ties in the round-to-even ranges and random texts of the
whole syntax (errors included); the parsers, the validator, the decimal text and
find / replace / split / lines against their references. Run once on this source
(`textcheck`'s sweeps, 2026-11-17, 0 disagreements): **every positive F32** (2,139,095,040
values), 10^8 random F64, 10^8 random and 10^8 tie decimal texts, 2·10^7 random texts and
integers, 2·10^7 UTF-8 texts, 10^7 search / split texts, every x below 10^8. The tables are
generated from exact integers and checked by `tests/models/floattext_tables.py` (FT_G's
first entry equals the JDK's; FT_EXACT10 built from the integers 10^k) and `tests/models/utf8_dfa.py` (the state machine accepts
exactly Python's UTF-8 on 472,436 short sequences); `std_strings` and `heap_string` pass
on every target (interp, interp-spec, C, wasm, JS, Lean). Trusted: the correctness proofs
of Schubfach and of Eisel–Lemire without fallback are the papers'; the code is tested
against references, not proven to implement them. The references are exact big-integer
algorithms, but they are code too: the sweeps above compare the parsers with
`parseF64Ref`, which had the long-decimal bug, so parsing of more than 19 digits rests on
the two independent oracles named above, not on those sweeps.

**Numbers, second pass (stream `perf/number-text`, 2026-11-18).** The four number rows of the
table are this pass. Measured as above (7 rounds alternating, 1-minute load 14.9–36.4 under the
host lock; before = the main checkout, whose number code is 17a76692's), Clever / competitor,
before -> after: F64 text 1.22 -> 0.52 (ryu), 1.59 -> 0.68 (zmij) on random bits, 0.77 -> 0.35
(ryu), 2.05 -> 0.94 (zmij) on cents; U64 text 0.86 -> 0.43 (itoa) uniform, 0.64 -> 0.29 (itoa)
mixed lengths; F64 parse 1.02 -> 0.90 (std), 1.11 -> 0.94 (fast-float2) on random bits, 1.03 ->
0.91 (std), 1.15 -> 1.03 (fast-float2) on cents; U64 parse 0.97 -> 0.59 (std), 1.41 -> 0.86
(atoi_simd) uniform, 1.04 -> 0.85 (std), 1.19 -> 0.96 (atoi_simd) mixed lengths. Executed
checks per value (a `--count-checks` build of `bench/text/text.clvr`): F64 text 73 / 61 -> 2,
U64 text 35 / 21 -> 2, F64 parse 61 / 42 -> 16, U64 parse 43 / 23 -> 0. On the JS and wasm
targets the same code is not slower (100,000 doubles as text under Node: JS 150 -> 42 ms on
random bits and 84 -> 67 ms on cents, wasm 5.3 -> 3.0 and 4.6 -> 3.5 ms; the vector digits run
lane by lane there). One visible difference: the fixed-size copies ask the buffer for 32 bytes
(integers: 24) before the length is cut back, so its capacity can grow one step before the
text needs it (`heapUsed`, and the trap point of a buffer at its limit, move with it, the same
on every target).
*Tested, not proven*, as the rest of this section: the new laws `f64_fast_schubfach` (the
one-product text is Schubfach's), `digits16_ref`, `int_parse_in_ref` and `f64_parse_in_ref`
(`tests/std/run.sh`), and in `textcheck`: the one-product digits against Schubfach's on
2·10^6 doubles (random bits, significands of three set bits or next to the least and the
largest one, the neighbours of m / 10^j: `textcheck fmt64 N` for more), every 8-digit
number in both lanes of `ftDigits16` (`textcheck digits`; 2·10^6 of them in the suite),
10^6 integers and 10^6 floats parsed **inside a buffer** whose bytes on both sides
are digits, points, signs and `e` half of the time (the word reads see them), the integers
near 2^63 and 2^64, the fractions with leading zeros (a digit read past the range changes
the value). `std_strings` adds 132 doubles for every layout and path of the formatter and
82 numbers in buffers, expectations from the Python model, on every target. Mutants of
each new path (no fallback, a wrong reciprocal, a wrong pad, `>=` for `>` in the overflow
test, an unbounded second word, a wrong length) fail these sweeps or trap; two changed
reciprocals are equivalent on their ranges. Run once on this source (0 disagreements):
`textcheck quick 20` (4·10^6 random F64 and the edge patterns against the big integers,
2·10^7 integers and 2·10^7 floats in buffers, 4·10^6 inputs of every other parse sweep),
`textcheck fmt64 1000000000` (10^9 doubles: the one-product digits against Schubfach's) and
`textcheck digits` (every x below 10^8 through `ftPushDec` and through both lanes of
`ftDigits16`).
*Trusted* (added): that the one-product digits equal Schubfach's rests on the argument in
the comment of `ftFormat64Fast` (the fraction of the product and the half ulp are each
within one unit of 2^-64 of the exact values, every decision nearer than 16 units to its
threshold goes to Schubfach, and the three cases are Schubfach's candidates), which is not
machine-checked; its exponent arithmetic (the table index, the shift taken `& 7`, the
scale of the product, 4 g within 4 of the exact power, the half ulp in [1/20, 1/2)) is
checked for every exponent field against exact integers by
`tests/models/floattext_tables.py check`. No check was removed by assumption: the ones that
went were decided by the compiler from masks, shifts and branch facts, or their code is
gone (`clever checks bench/text/text.clvr` lists the rest with their reasons).

**Benchmark** (`bench/text/run.py`, [docs/perf/TEXT.md](../perf/TEXT.md)). Current, after
the review fixes: host, 1 thread, 9 rounds alternating, **load 8.6**. Clever / competitor,
below 1 faster: F64 text 1.25 (ryu) / 1.63 (zmij) on random bits, 0.78 / 2.07 on cents;
F64 parse 1.02 / 1.08 (Rust std, a tie / fast-float2), cents 1.05 / 1.15; U64 text 0.90 /
0.74 (itoa, wins); U64 parse 0.97 / 1.05 (Rust std, ties), 1.43 / 1.18 (atoi_simd); UTF-8
ASCII 1 MiB 0.57 of Rust std and 1.07 of simdutf8, non-ASCII 0.24–0.33 of Rust std and
2.65–2.82 of simdutf8; search 0.51 of Rust `str::find` for a rare needle (memmem 3.79) and
0.62 of memmem for a common one; Base64 encode 0.82 (win) / decode 1.29 of the base64 crate,
2.42 / 2.64 of base64-simd. The first run: host, 1 thread,
9 rounds alternating, load 40–76 (other streams building and testing; it stayed above 10, so
measured anyway). Clever / competitor, below 1 faster: F64 text 1.29 (ryu) / 1.69 (zmij) on
random bits, 0.78 / 2.11 on cents, was 60 / 85; F64 parse 1.05 / 1.11 (Rust std /
fast-float2), was 48; U64 text 0.95 / 0.87 (itoa: a tie, a win), was 5.6; U64 parse 0.98
(Rust std, a tie), was 3.4; UTF-8 ASCII 0.55 of Rust std (was 20) and 1.45–1.72 of simdutf8,
non-ASCII 0.35–0.48 of Rust std (was 1.0–1.1) and 3.1–3.9 of simdutf8; search 0.56 of Rust `str::find` for a rare needle (memmem 3.7) and 0.60 of
memmem for a common one; Base64 0.94 / 1.29 (base64 crate), 2.8 / 2.7 (base64-simd).
That paragraph's reason for the SIMD gap ("`w32` has no vectors") was out of date:
`Flow/Scalarize.lean` has run `Vec` code on the JS target lane by lane since 2026-11-10, so
`std` can use vectors and every target still computes the same result. **Since 2026-11-17
(evening)** `String.find` filters 64 starting offsets at a time (`Vec<U8, 64>`, `maskBits`)
and `base64Encode` runs `bench/base64`'s 48-byte vector block (§17.13). Same runner, 5–7
rounds, load 8–12, the pair before/after on the same host: search for a rare needle 94.5 ->
26–34 us, 3.7 -> **1.2** of memmem (0.17 of Rust `str::find`); a common needle 192 -> 110–131
us, 0.77 -> **0.45** of memmem (a win). What is left to memmem on a rare needle: it picks the
two rarest bytes of the needle, `std` its first and last. UTF-8 validation (the prelude's
`strIsUtf8`) and Base64 decoding are still scalar: `bench/utf8`'s vector code would make
`String(b)` slower on the JS target, where each lane is a scalar, so it needs a choice per
target first.

**Since 2026-11-17 (night, stream `utf8-native`)** the choice per target exists
(`@native`, SPEC-v1 §8.5) and the validator is its first use: the optimized C build calls
`strIsUtf8Vec`; the interpreter, the Lean model, wasm and JS run the state machine as
before (the printed JS module and wasm C of a program that checks UTF-8 are byte-identical
to main's). `bench/text --rows utf8`, 7 rounds, the pair before / after run twice in one
lock hold (load 12–14) and the after once more (load 3), Clever / simdutf8: ASCII 16 KiB
1.79 -> **0.94**; ASCII 1 MiB 1.10 -> **1.02–1.07** (one call of 9 us per sample in a cold
process; 1.01 at 2000 calls per process); Latin 2.71–2.76 -> **1.02**; CJK 2.73–2.74 ->
**1.02**; emoji 2.96–3.14 -> **1.02**; against Rust std 0.09–0.13 on non-ASCII (was
0.25–0.36). JS, Node 24: 76.1 -> 76.1 us on ASCII 1 MiB and 0.98–1.02 on the others, the
same module timed twice; the vector code there would take 45–56 times as long
([docs/perf/TEXT.md](../perf/TEXT.md)). **Assumed, tested:** that `strIsUtf8Vec` computes
`strIsUtf8` is not proven (the kernel does not translate vector code). It is tested by the
law `utf8_native_ref` (`clever test`, the interpreter runs both bodies), by
`tests/cases/utf8_long` on every target (766 inputs of 63 to 1000 bytes against Python's
strict decoder: both outcomes at 63, 64, 65, 127, 128, 129 and 1000 bytes, a character cut
off by the end and at every 16-byte boundary, split around skipped ASCII blocks, overlong
forms, surrogates, values above U+10FFFF, a stray continuation byte in each of the 16
lanes), and natively by `textcheck`'s 2·10^5 texts against the decoder. Five mutants of
the vector code (a table entry, a lane constant, the mark of an unfinished character
dropped in three places) each fail the law and the case; the first version of both missed
one (a character split around a skipped ASCII block), which is why those inputs exist.
`clever trust` lists the pair under `assumed` for a C build (§6.1). Not done: the wasm
route (a module without a `Vec` in its source stays MVP), `parseU64` against atoi_simd.

**Buffered I/O and text scans (2026-11-18, branch `perf/io-text`).** `Bytes.findByte(c, from)`
returns the first matching byte offset at or after `from`, with the byte length as the
sentinel. Reverse substring search tests first-and-last candidates from right to left,
verifying each candidate against the full needle. `StringBuilder.addFixed(x, digits)`
appends fixed-point F64 text with the same rounding as `x.toFixed(digits)`.
`hexEncode(b)` emits lowercase hex. `hexDecode(text)` accepts either case and
returns the first invalid byte offset, or the offset of the final unpaired digit.

The owned formatting baselines time 100,000 values with one fresh string per value:
seven alternating rounds, best of five per round, Apple M5 Max, Clever base `43dc4840`
and the same cached compiler. Ratios are paired median Clever time divided by Rust time.
F64 shortest output uses each formatter's own display conventions.

| Owned format | Rust | Before | After |
|---|---|---:|---:|
| U64 decimal, uniform | `std` | 0.834× | 0.880× |
| U64 decimal, uniform | `itoa` | 0.818× | 0.874× |
| U64 decimal, mixed lengths | `std` | 0.658× | 0.643× |
| U64 decimal, mixed lengths | `itoa` | 0.677× | 0.682× |
| F64 shortest, random bits | `std` | 0.174× | 0.170× |
| F64 shortest, random bits | `ryu` | 0.773× | 0.764× |
| F64 shortest, cents | `std` | 0.396× | 0.376× |
| F64 shortest, cents | `ryu` | 0.555× | 0.564× |
| U128 decimal, uniform | `std` | 43.813× | 43.306× |
| U128 decimal, uniform | `itoa` | 45.707× | 46.334× |
| U128 decimal, mixed lengths | `std` | 11.421× | 11.562× |
| U128 decimal, mixed lengths | `itoa` | 11.756× | 11.790× |
| F64 fixed, cents to two places | `std` | 1.013× | 1.013× |

The short ASCII rows time Clever's owned `String.fromUtf8` beside Rust's borrowed
`str::from_utf8` and allocating `String::from_utf8`. The latter also copies its input.
The times per call are medians and the ratios are paired medians.

| Bytes | Clever after | Before / Rust borrowed | After / Rust borrowed | Before / Rust owned | After / Rust owned |
|---|---:|---:|---:|---:|---:|
| 8 | 14.2 ns | 3.288× | 3.287× | 0.505× | 0.509× |
| 16 | 17.4 ns | 5.680× | 5.668× | 0.658× | 0.667× |
| 24 | 21.5 ns | 4.324× | 4.361× | 0.701× | 0.748× |
| 48 | 17.6 ns | 4.754× | 4.733× | 0.616× | 0.616× |

Reverse search on a 1 MiB corpus with a single six-byte needle at the front took
60.0 µs, a 9.82× speedup. It went from 4.354× to 0.439× `memrmem` and from 5.007×
to 0.498× Rust `str::rfind`. On Node, the 64 KiB reverse-search workload was 6.3×
faster (`bench/text/js/run.py --scans`, five alternating rounds).

An experimental delimiter mask for one-byte `lines`, `split` and `replace` gained
1.06×, 1.13× and 1.23×, respectively, on short pieces on the C target. The paths
were dropped at the 30% native cutoff. Their 64 KiB Node workloads ran 6.8×, 7.6×
and 5.3× faster, respectively. `Bytes.findByte` uses the same bounded byte search as
the buffered reader.

ASCII case conversion copies the bytes once, then changes ASCII letters in place.
Power-of-two radix formatting derives the digit count from the leading zeros, then
extracts digits with shifts and masks. Valid input to `fromUtf8Lossy` uses
`String.fromUtf8`; malformed input uses the scalar repair path. Hex conversion
uses 16-lane blocks and word tails, and decode reruns the scalar reference to
localize a bad digit. The conversion reference laws are tested.

The conversion rows use the same paired host protocol. The hex "before" rows use
a scalar reference with the base library, which predates the public hex API.

| Workload | Rust | Before | After |
|---|---|---:|---:|
| upper ASCII 1 MiB | `std` | 17.167× | 1.538× |
| lower ASCII 1 MiB | `std` | 17.058× | 1.568× |
| lossy valid latin 1 MiB | `std` | 2.942× | 0.116× |
| lossy invalid latin 1 MiB | `std` | 3.035× | 2.484× |
| fmt_radix base 2 | `std` | 5.031× | 0.658× |
| fmt_radix base 8 | `std` | 2.058× | 0.751× |
| fmt_radix base 16 | `std` | 3.785× | 0.617× |
| hex encode 1 MiB | `hex` | 0.634× | 0.046× |
| hex encode 1 MiB | `faster_hex` | 2.305× | 0.164× |
| hex encode 1 MiB | `const_hex` | 31.111× | 2.216× |
| hex decode 1 MiB | `hex` | 1.026× | 0.024× |
| hex decode 1 MiB | `faster_hex` | 5.934× | 0.138× |
| hex decode 1 MiB | `const_hex` | 56.673× | 1.316× |

The combined 64 KiB ASCII case workload on Node ran 2.1× faster.
The malformed UTF-8 row measures the fallback. The valid-input row measures the
shortcut and gained 25.3×.
**JSON numbers and `toFixed` (2026-11-18, `perf/json-2`).** `lib/std/src/json/json.clvr` prints a
regular double with `ftFormat64At`: `ftFormat64Fast`'s digits and layout, line for line,
written in place into the printer's output view (it `requires` 32 bytes of room, which
`jsonNumAt` checks once per number; the three word stores of the plain layouts then carry
no bounds check, the exponent form's last store keeps its own).
*Trusted* (extended): the text of a JSON number therefore rests on the argument named
above, that the one-product digits equal Schubfach's, where it rested on Schubfach's own
digits; `ftFormat64Fast` is unchanged (the generated C of its body is byte for byte what
it was, so the F64 text rows above stand). Nothing else is trusted: no `unsafe`, no
assumption, no check removed by hand. Laws, all tested, none proven:
`f64_format_at_ref` (the in-place writer gives the appending one's text and gives up on
the same doubles; `textcheck quick`: 800,000 texts, both signs, and 4·10^6 in a longer run
of the sweep), `json_num_text_ref` (§17.5), `f64_fixed_ref` (the table's row; `textcheck
quick`: 200,000 draws, and 10^6 in a longer run; `tests/cases/std_fixed`: 533
calls against the model's exact rationals on every target, with the fast path's limits
from both sides, ties, negative values that round to zero and the result at 10^19 and
2^64). Mutants: 4 of the in-place writer (an exponent's length, a zero count, the point's
shift, a give-up not taken) and 10 of `ftFixed64` (no rounding, the shift's and the
digits' limit off by one, 2^64 let in, no carry into the high half, the point moved by
too few words, the sign of a zero result, the place count, the zeros of an integer) each
fail the sweeps or trap. Measured in one process with the cycle counters of
`proc_pid_rusage` (the host busy, no lock; values appended to one buffer): `toFixed(2)`
of prices, of uniform values below 10^6 and of doubles between 2^-20 and 2^40 takes
55-70 cycles a value where the big integers took 260-290 (4 to 5 times), `toFixed(6)`
71-91 against 295-316, `toFixed(22)` 171-201 against 534-557 (its split by 10^19 is a
128-bit division). Not measured against Rust's `{:.2}`: the `StringBuilder` method and the
`bench/text` row are stream 5's, whose entry point is `ftFixed(out, bits, 64, 53, -1074,
digits)` (internal to `std`; it appends to a `Buf<U8>`).

**Change log.**
- 2026-11-17 (night, stream `utf8-native`): `@native(g)` (SPEC-v1 §8.5); the vector UTF-8
  validator `strIsUtf8Vec` on the C target, law `utf8_native_ref`, `tests/cases/utf8_long`,
  `err_native_user`, `Clever/Tests/Native.lean`; the numbers above.
- 2026-11-18 (branch `perf/io-text`): reverse search, byte search, fixed-point appending,
  text conversion fast paths and paired Rust measurements.
- 2026-11-18 (`perf/json-2`): `ftFormat64At` (the one-product digits written in place, for
  JSON numbers) and `ftFixed64` (`F64.toFixed` in one U128; the big integers are
  `ftFixedRef`); laws `f64_format_at_ref`, `f64_fixed_ref`; `tests/cases/std_fixed`;
  `textcheck` sweeps `fmt64At`, `jsonNumText`, `fixedRef`.

### 17.3 Math: `lib/std/src/math/math.clvr`

Elementary functions as extension functions of `F64` and `F32`, in Clever over the IEEE
operations of §5.7, so every target (interp, C, wasm-c, JS, the Lean model) computes the same
bits. Rejected under `@consensus` like every float.

| Function | `F64` algorithm | Bound (ulps) | Measured max (20 000 random inputs each, `tests/models/mathref.py acc`) |
|---|---|---|---|
| `x.exp()` | fdlibm `e_exp.c`: `x = k ln2 + r`, a rational approximation of `e^r`, scaled once | 1 | 0.824 |
| `x.ln()` | fdlibm `e_log.c` | 1 | 0.717 |
| `x.log2()`, `x.log10()` | `ln` times a double-double constant | 2 | 1.694, 1.545 |
| `x.pow(y)` | fdlibm `e_pow.c` (`log2 x` in extra precision, `2^(y log2 x)`), C99 Annex F special cases | 1 | 0.817 |
| `x.sin()`, `x.cos()`, `x.tan()` | fdlibm kernels on `|r| <= pi/4`; reduction by Cody–Waite with pi/2 in three parts below `2^20 pi/2`, above it Payne–Hanek: the exact product of the significand with 1280 bits of 2/pi (`bignum.clvr`; the table is generated and checked by `tests/models/mathref.py`), so `sin(1e300)` is right | 1 | 0.725, 0.725, 0.802 |
| `x.atan()` | fdlibm `s_atan.c` | 1 | 0.773 |
| `y.atan2(x)` | fdlibm `e_atan2.c`, Annex F signed zeros and infinities | 2 | 1.099 |
| `floor`, `ceil`, `trunc`, `round` (half away from zero), `roundEven` | on the bits | exact | exact |
| `x.scaleB(n)` | `x · 2^n` rounded once (two exact steps first when it would underflow) | exact | exact |

`F32` has the same functions (`exp ln log2 log10 pow sin cos tan atan atan2 floor ceil trunc
round roundEven`) and `tanh`. `exp`, `ln` and `tanh` compute in `F32` arithmetic only, so GPU
kernels (§5.7: no `F64` on Metal) can call them and every GPU computes the CPU's bits:
`exp` reduces by `ln 2` in three parts (TwoSum keeps the reduced argument's rounding error)
and sums `1 + r + r^2 q(r)` in two parts; `ln` is fdlibm's `e_logf.c`; `tanh` is an odd
Taylor polynomial below 0.4, `(e - 1) / (e + 1)` with `e = exp(2|x|)` below 1, `1 - 2 / (e +
1)` below 20, else ±1. Bounds 1, 1 and 2 ulps; measured over 330 million sampled inputs
against double-precision references: 0.771 (99.94 % correctly rounded), 0.814 (99.69 %) and
1.368 ulps. The others compute in `F64` and round once: bound 1 ulp; measured 0.500 (every
sampled `F32` result was correctly rounded); they are CPU-only. `FastF32` has no math
functions yet, so Metal's fast-math functions are still unmapped.

The bound is the documented maximum error; the measurement is what `tests/models/mathref.py acc N`
found against references computed with Python's `decimal` module at 80 digits (pi from
Machin's formula, sine and cosine by their series after an exact reduction, atan by argument
halving), rounded once by `tests/models/floatmodel.py`. Tests: `tests/cases/std_math` (394 calls when written, 407 at v0.2.3:
the special values of C99 Annex F, overflow and underflow boundaries, subnormals, huge
trigonometric arguments, exact rounding cases) compares every target within each function's
bound (`~ulp N` blocks) against those references; the `tests/std` section checks the 2/pi
table and every function's bound on 300 random inputs each, and runs the laws of `math.clvr`
(`floor_bounds`, `round_nearest`: integers at most a half away, `roundEven` to the even one;
`sin_cos`: `sin² + cos² = 1` within 2^-50.0 and both in [-1, 1]; `atan2_quadrant`).

### 17.4 Collections and algorithms: `lib/std/src/collections/collections.clvr`

Extension functions of `Buf<T>` for any element type a `Buf` holds (integers, `Bool`, floats;
heap elements wait for §2.12), and two containers. `Bytes` is `Buf<U8>`, so it has them too:
a method call on a `Bytes` receiver falls back to the `Buf<T>` extension of that name
(`Elab.elabExtMethod?`, 2026-11-13).

| Area | Surface |
|---|---|
| vector completeness | `Buf` already has `len`, `get`, `[]`, `push`, `pop`, `append`, `resize`, `truncate`, `clear`, `copyRange`, `share`, `withCapacity`, `swap` (built in since 2026-11-15: a move of both elements), `==`, `<`, `for (x in b)` (§2.2); added: `isEmpty`, `first`, `last` (`T?`), `contains`, `indexOf` (`T: Eq`), `insertAt(i, x)` (trap past `len`), `removeAt(i)` (null past the end, otherwise returns the removed element and shifts the tail), `swapRemove(i)` (`T?`, null past the end), `extend(&Buf<T>)`, `retain { x -> Bool }`, `reverse` |
| sorting | `sort()` (`T: Ord`) and `sortBy { a, b -> a < b }`: **stable**, Rust's driftsort design (2026-11-15): natural runs of at least about sqrt(n) elements (64 up to 4096) are kept, a strictly descending one reversed; the stretches between them are sorted by a **stable quicksort** (median of three, a pseudo-median of nine from 64 elements; branch-free stable partitions into a separate scratch buffer of exactly `n` elements (`swapWith`: the left part from its start, the right part from its end; since 2026-11-17 the next level partitions back the other way instead of moving the parts back, see below), so a sort needs the buffer plus `n` elements and leaves the buffer's capacity unchanged (2026-11-16: a scratch pushed behind the buffer doubled its capacity, 3x the data live during the sort and 2x after it; `tests/cases/heap_sort_memory`); the elements equal to the pivot partitioned off when it is not above its left ancestor pivot; insertion sort up to 20 elements; a bottom-up merge sort after 2 log2(n) partitions), and then the runs are merged pairwise (both runs moved to the scratch, merged back); O(n log n). `sortUnstable()` / `sortUnstableBy`: in place, **pattern-defeating quicksort** (one natural run over everything kept; median of three, of three medians from 64 elements; branch-free Lomuto partitions; insertion sort up to 20; equal keys partitioned left when the pivot equals the element before the range, so many duplicates cost linear time; heapsort after 2 log2(n) unbalanced partitions, so O(n log n) worst case; an explicit stack instead of recursion). Every move in both is a `swap` (§2.2), so sorting heap elements costs no reference counting except the scratch's second references (`n` shares and `n` drops, once). `sortBy` takes a `less` lambda (floats, reversed and keyed orders); one that is no strict weak order gives some permutation and never an out-of-bounds access (`tests/cases/std_collections` `badOrders`, `badStrings`; both quicksorts stop after 4n + 64 steps, which only such a comparator can reach, and the stable one then moves every pending range back from the scratch, so the permutation holds there too: tested with the budget cut to 3 steps in a copy of `std`, not reachable in the shipped code by any comparator tried). Since 2026-11-17 (stream `std-vec-sort`): the stable quicksort partitions **ping-pong** between the buffer and the scratch (`partitionInto`: an element moves once per level, the right part written backward and read back in that direction), a range carries its left ancestor pivot as a second reference on a value stack, both quicksorts are loops over explicit work stacks (the Lean model's `.mono` theorems run out of heartbeats on recursive versions of this size), the insertion sort scans for the place first and then swaps down, and the helpers' `requires` let the fact engine remove every check of the partition, insertion and merge loops. **`sortByKey { x -> k }`** (`k: U64`): a stable LSD radix sort (one counting pass over the 8 key bytes, then a scatter pass per byte whose keys are not all equal there; each element moved by one `swap` between the buffer and an `n`-element scratch; up to 64 elements it is `sortBy`), O(n), the same result as `sortBy { a, b -> k(a) < k(b) }` when `k` is a function of the element (deterministic, no side effects). A key that returns different values for one element between the counting and scatter passes traps `index out of bounds` (the scatter's destination index stays checked, so memory stays safe). **Plain elements** (2026-11-17, stream `sort-plain`; `isPlain<T>()`, §3.2: no heap value inside, so `a[i] = b[j]` is one load and one store): the stable partition, `homeRange`, the merges and the radix scatter **copy each element once** and leave the source as it is (the swaps stay for every other `T`, whose copies would be a share and a drop); ranges of up to 32 go to a **small sort** with no branch on the data except in its insertions (Rust's `small_sort_general`: `sort4Plain`, five comparisons choosing offsets; `mergeBi`, a merge from both ends at once; `insertTail`), where other elements keep insertion sort up to 20; `sortUnstableBy` uses the same small sort with a scratch of 32 elements (its only memory besides the buffer). A comparator that is no strict weak order still gives a permutation: `sort4Plain` writes a permutation of its four whatever the answers, and `mergeBi` copies its source unmerged when the two ends do not meet. For every `T` since that date: the stable partition of plain elements and the Lomuto partition handle two elements a pass, and both quicksorts keep the current range in locals and the waiting ranges in a local array (at most 128 and 64 of them: the stable one's wait with strictly decreasing budgets, the unstable one continues with the smaller part), where each range used to cost 12 to 14 `Buf` pushes and pops |
| searching | on a sorted buffer: `lowerBound(x)`, `upperBound(x)` (indices; Rust's `partition_point`: a `[base, base + size)` window halved by a conditional move, no branch on the data; the loop invariant `base <= len && size <= len - base` is **proven by the kernel** at `U64`, so with `--use-proofs` `this[mid]` loses its check, see below), `binarySearch(x): U64?` (the first equal element); `isSorted()`, `isSortedBy(less)`; `dedup()` (`T: Eq`: consecutive equal elements kept once) |
| `Deque<T>` | `dequeOf<T>()`, `pushBack`, `pushFront`, `popBack`, `popFront` (`T?`), `get(i): T?`, `size()`: a ring buffer, amortised O(1) at both ends. The head and count are fields, written in place by `this = this.copy(head = .., n = ..)` (§2.13, "a record assigned a copy of itself"; until 2026-11-17 they lived in a two-word `Buf<U64>`), so an operation writes one slot and the counters and only growth (capacity `2n + 1`, out of line so that the pushes inline) builds a new buffer; an index wraps by one conditional subtraction |
| `MinHeap<T>` | `minHeapOf<T>()`, `push(x)`, `pop(): T?` (the least first), `peek()`, `size()` (`T: Ord`): a binary heap, O(log n) |

Laws (in `collections.clvr`, over generated `Buf<U64>` values by `clever test` in the
`tests/std` section; **tested, not proven**): `sort` and `sortUnstable` give a sorted
permutation (`isSorted` and equal multisets, counted with a `Map`); `sort_by_stable` (keys with
their index below them come out strictly increasing); `sort_unstable_matches_sort` (on
integers); `sort_by_key_matches_sort_by` (inputs stretched past 64 elements so the radix path
runs); `bounds_split` (`lowerBound` and `upperBound` split a sorted buffer around `x`,
`binarySearch` finds the first occurrence exactly when there is one); `deque_matches_buf` (a
`Deque` against a `Buf` model after every operation); `dedup` of a sorted buffer is strictly
increasing with the same set of values; popping a `MinHeap` gives the values in ascending
order. Tests: `tests/cases/std_collections` (145 calls on every target against
`tests/models/expects/stdlib.py`): both sorts and `sortByKey` on random, ascending,
descending, constant, sawtooth and nearly sorted inputs of up to 2000 elements, a stability
witness (keys with their index, sorted by key), floats through `sortBy`, bounds with
duplicates, the deque against Python's `deque` over 5000 random operations, the heap against
`heapq`, the vector operations, and `Bytes` sorted with the same methods;
`heap_elem_records`, `heap_elem_strings`, `heap_sort_memory`, `mem_limit_heap_elem` for heap
elements; `tests/cases/plain_sort` (297 calls on every target and in the Lean model, against
Python's `sorted`) for plain elements: records of two fields and of 32 bytes through the
stable, unstable and radix sorts at every length around 4, 8, 16, 32, 64 and up to 5000, U64
through both sorts, and comparators that are no order on plain records.

**Proven** (2026-11-17), for the `U64` instances only (`Buf$lowerBound<U64>`, `Buf$upperBound<U64>`; other element types keep the check): the loop invariants of `lowerBound` and `upperBound` (`invariant
(data)`, start on every path and step, by the Clever kernel through `clever prove` on a program
that imports `std`; `tests/kernel/std_bounds.clvr`, checked by `tests/kernel/run.sh`). With
`--use-proofs` the program's C has 2 bounds checks instead of 4 (the `this[mid]` of both
searches), every target agrees with Python's `bisect`, and ASan + UBSan pass with each removed
guard kept as a checked assumption. **Proven** too (2026-11-22, data kernel, U64): `lower_bound_spec`
(`lowerBound(x) <= len`, for every buffer) and `binary_search_spec` by `simp [lower_bound_spec]`,
which keeps `lowerBound` opaque and rewrites its call (`tests/kernel/std_search.clvr`; stated in
`collections.clvr` too). The step's word-arithmetic question goes to CaDiCaL with
`simp`'s 4 s limit: proven at load 8, refused at load 40+ (the test says SKIPPED above load 16
rather than failing). That the sorts return a sorted permutation, stability, and the deque and
heap laws are tested, not proven: the kernel's loop invariants have no list lemmas
(permutation, `get` of `swap`) yet (§9.7). Removed run-time checks elsewhere come from the
linear fact engine over the helpers' `requires` (SPEC-v1 §6.4), not from proofs about the sort.

**Benchmarks** (2026-11-17, stream `std-vec-sort`; `bench/vec`, Apple M5 Max, 1 thread on both
sides, the bench lock held). Rust: `cargo --release` with fat LTO, codegen-units=1,
panic=abort, target-cpu=native, the system allocator (`run.sh` has since gained a mimalloc
build from `2c0dc89`; these numbers predate it, and predate `hrealloc` buffer growth,
`e2423ff`); Clever: `clever c` + clang `-O3 -mcpu=native`. "Before" is
`main` at `2187d47` (std and compiler) running the same benchmark program, except that the
`sortByKey` rows call `sortBy` / `sort` there (main has no `sortByKey`):
`BASE=<that build> bench/vec/run.sh 7`, the three programs' order rotating per cell. Each
cell is the median of 5 passes (strSort, strSortU: 7) of best-of-7; the load was 28-117
during the passes (other streams building; the host never got quiet), so a single pass moves
by up to 30% and a 5% difference is not significant here: compare the medians, and treat
anything under about 10% as a tie. Wall time, Clever / Rust at 10^4 / 10^5 / 10^6 (median,
the fewest cycles agree within 0.1 except where stated):

| op (Rust competitor) | before | after |
|---|---|---|
| recSort (`sort_by`, driftsort) | 2.58 / 2.49 / 2.01 | 1.74 / 1.59 / 1.28 |
| recSortU (`sort_unstable_by`, ipnsort) | 1.64 / 1.46 / 1.36 | 1.51 / 1.28 / 1.28 |
| recSortKey (radsort 0.1.1, the fastest Rust radix sort for records) | 3.60 / 5.22 / 5.51 | 1.85 / 1.85 / 1.83 (cycles 1.54) |
| strSort (`sort`) | 1.72 / 2.12 / 1.31 | 1.07 / 1.32 / 0.82 (single passes 0.62-1.06) |
| strSortU (`sort_unstable`) | 1.56 / 2.12 / 2.15 | 1.07 / 1.31 / 1.23 |
| u64Sort (`sort`) | 3.31 / 3.05 / 2.99 | 1.96 / 1.72 / 1.59 |
| u64SortU (`sort_unstable`) | 2.46 / 2.26 / 2.29 | 1.59 / 1.58 / 1.46 |
| u64SortKey (voracious_radix_sort 1.2.1, the fastest here) | 6.15 / 6.78 / 7.17 | 2.13 / 1.79 / 1.55 |
| dupSort (`sort`, many duplicates) | 3.01 / 2.93 / 2.77 | 1.54 / 1.31 / 1.22 |
| binSearch (`partition_point` twice) | 1.91 / 2.52 / 1.79 | 1.16 / 1.29 / 1.08 (single passes 0.71-1.48 at 10^6) |
| extend (`extend_from_slice`) | 3.26 / 2.31 / 1.17 | 1.76 / 1.32 / 0.64 (cycles 0.77) |
| retain | 0.83 / 1.22 / 1.00 | 0.90 / 1.21 / 0.96 (same code: noise) |
| dedup | 1.30 / 1.37 / 0.88 | 1.41 / 1.48 / 0.84 (same code: noise) |
| insRem (`insert` / `remove`, memmove) | 3.32 / 2.45 / 2.34 | 1.78 / 1.45 / 1.52 |
| deque (`VecDeque`) | 4.59 / 4.46 / 3.85 | 3.39 / 3.26 / 2.62 (cycles 2.98); with the counters as fields (2026-11-17 evening, load 3.6, Rust with the system allocator, best of 3 × 9 alternating): 2.19 / 1.68 / 1.66 (cycles 1.95 / 1.69 / 1.67), the same binaries' "before" 3.04 / 2.57 / 2.79; with field shadows (§2.13; 2026-11-18 01:20, load 15–17, best of 9 × 6 alternating): **1.44 / 1.40 / 1.34** (cycles 1.43 / 1.39 / 1.34), the same session's "before" 1.89 / 1.69 / 1.73 |
| heap (`BinaryHeap<Reverse>`) | 1.18 / 1.17 / 1.21 | 1.23 / 1.18 / 1.31 (same code: noise) |
| mixPush (`push` of mixed words; `u64Push` before the merge with `e2423ff`) | 1.27 / 1.07 / 0.81 | 1.20 / 1.09 / 0.70 (same code: noise) |
| recPush (`push` of 24-byte records) | 2.46 / 2.05 / 1.15 | 2.91 / 2.06 / 1.13 (same code: noise) |
| strPush (`format!`) | 0.60 / 0.61 / 0.57 | 0.60 / 0.62 / 0.55 |
| recIter | 1.41 / 1.35 / 1.05 | 1.47 / 1.34 / 1.10 (same code: noise) |

Rows whose code did not change (retain, dedup, heap, the pushes, recIter) move by up to 18%
(recPush at 10^4) between the two builds: that is the noise floor of these runs. strSort at
10^6 is a tie or a small win (median 0.82, cycles 0.83); an earlier single pass reported 0.46,
which did not reproduce (a disturbed Rust run). Part of the strSort and strSortU gain over
"before" is the 8-byte comparison of `U8` buffers (`1a1bdab`, §2.2), part the sort itself.

**The sorts after `isPlain`** (2026-11-17 night, stream `sort-plain`; the same host, programs
and Rust builds, now the faster of the system-allocator and mimalloc builds per cell).
"Before" is `main` at `17a7669` (compiler and std) on the same benchmark program:
`OPS="recSort recSortU u64Sort u64SortU u64SortKey recSortKey dupSort strSort"
BASE=<that build> tools/heavy.sh bench/vec/run.sh 7`, the programs' order rotating per cell,
run three times; each cell is the median of the three passes' best-of-7. The host lock was
held but other sessions kept the load at 9-12, so single wall times moved (one recSort cell
read 0.38 and 2.01 in two passes); the fewest cycles of a run, which the load disturbs
little, agree with the medians within 0.02 on every cell. Wall time, Clever / Rust at
10^4 / 10^5 / 10^6:

| op (Rust competitor) | before | after |
|---|---|---|
| recSort (`sort_by`, driftsort) | 1.31 / 1.66 / 1.25 | **1.01 / 0.93 / 0.76** |
| u64Sort (`sort`) | 1.58 / 1.51 / 1.41 | **1.09 / 0.94 / 0.97** |
| dupSort (`sort`, many duplicates) | 1.28 / 1.21 / 1.09 | 1.19 / 1.17 / 1.06 |
| recSortU (`sort_unstable_by`, ipnsort) | 1.23 / 1.32 / 1.25 | 1.15 / 1.13 / 1.10 |
| u64SortU (`sort_unstable`) | 1.41 / 1.61 / 1.45 | 1.19 / 1.24 / 1.15 |
| recSortKey (radsort 0.1.1) | 1.56 / 1.70 / 1.85 | 1.21 / 1.25 / 1.27 |
| u64SortKey (voracious_radix_sort 1.2.1) | 1.94 / 1.46 / 1.50 | 1.62 / 1.27 / 1.33 |
| strSort (`sort`; heap elements: only the driver changed) | 1.00 / 1.37 / 1.23 | 1.04 / 1.31 / 1.20 (noise) |

What each step gave (Clever / Rust at 10^4 / 10^6; each pair from one alternating run, the
first two steps by wall time at load 3-4, the others by the fewest cycles): one copy per
element in the partition, merges and scatter: recSort 1.28 -> 1.29 / 1.25 -> 0.98, u64Sort
1.62 -> 1.46 / 1.43 -> 1.29, recSortKey 1.56 -> 1.20 / 1.80 -> 1.29; then the small sort (a
later run): u64Sort 1.23 / 1.02, recSort 1.04 / 0.79, and dupSort lost, 1.16 -> 1.32 / 0.95
-> 1.11 (ranges of 21 to 32 elements with two distinct keys used to be finished by one more
partition); two elements a pass in the stable partition: u64Sort 1.18 -> 1.13 and recSort
1.04 -> 1.00 at 10^4, nothing at 10^6; the drivers' local stacks: u64Sort 1.17 -> 1.09 /
0.99 -> 0.96, recSort 1.04 -> 0.98 at 10^4, dupSort 1.23 -> 1.16 / 1.08 -> 1.05; two
elements a pass in the Lomuto partition: u64SortU 1.27 -> 1.20 / 1.15 -> 1.13, records
unchanged. The small sort alone is level with Rust's: before the drivers changed, a whole
u64Sort run of 16, 32 and 64 elements took 158, 150 and 264 cycles more than Rust's (of
2,300 to 3,700, the scratch's allocation included); the gap opened from 200 elements on.

Tried and dropped: **four elements a pass** in the stable partition (the fact engine joins
past 8 paths, so the third and fourth copies kept their checks and clang compiled the
selection as branches: u64Sort 2.68x Rust at 10^4 and 3.67x at 10^6; three a pass keeps two
checks; two a pass keeps none, with the T2 template of SPEC-v2 §1.5 extended to a counter
bumped several times a pass); a **larger pivot sample** (a median of medians over 27 to 729
elements from 512 elements on, as Rust's `median3_rec`): u64Sort 1.16 against 1.08 at 10^4,
1.03 against 0.97 at 10^5, 0.99 against 0.98 at 10^6, strSort 1.38 against 1.34 at 10^5 (the
sampling costs more than the levels it saves here); Mono **folding the `if`** on `isPlain`
(the instances then differ in shape from their generic and the `.mono` proofs, which are
`rfl` after unfolding, do not go through: the literal stays and Lower drops the branch).

Where Clever is still behind, and why:

- **The unstable sorts (1.10-1.24x)**: the Lomuto partition's step is a swap for every `T`
  (two loads, two stores), as many moves as ipnsort's cyclic partition makes, and the stable
  ping-pong partition (one copy a step) is as fast on plain elements as the in-place one, so
  what is left is ipnsort's sorting networks for integers (9 and 13 elements in registers;
  `isPlain` does not tell a word from a record, and a record's compare-exchange is no
  `csel`) and the driver's work per range (the helpers' `requires` are checked again after
  each call that took the buffer by `&mut`, which may have changed its length for all the
  fact engine knows; the small sort has 26 such checks).
- **`sortByKey` (1.2-1.3x; 1.6x at 10^4 against voracious)**: the scatter loop is 11
  instructions an element with its destination check; of recSortKey's time at 10^6 the
  scatter is 65%, counting 13%, the benchmark's own record pushes 14% (Rust's: 6%) and the
  scratch's first copy 6% (plain elements need no initial contents, but safe code has no
  uninitialised `Buf`). What voracious does differently on `u64` was not examined.
- **dupSort (1.06-1.19x)**: see the small sort above; a range with two distinct keys is
  cheaper to partition once more than to sort, at 21 to 32 elements too.
- **strSort (1.2-1.3x from 10^5)**: unchanged code paths (swaps); the ratio is against the
  mimalloc build of Rust, which makes the benchmark's n strings faster.
- **`Deque` (2.6-3.4x)**: each operation reloads the two buffers from the record, checks the
  counter buffer's length and uniqueness and calls `pushBack` (not inlined, it contains the
  growth path). A guard on `meta.len` was tried (2026-11-17): the fact engine does not use
  facts about a record field's buffer, so nothing changed and it was dropped. Mutable record
  fields or record invariants are the fix.
  **Now 1.3-1.45x** (2026-11-18): the counters are fields (§17.4 table) and the optimizer
  keeps them in locals across the inlined operations (field shadows, §2.13). What is left,
  bounded by hand-edited C (`docs/guides/OPTIMIZER.md`): the uniqueness test of each write
  (1.50 → 1.32 at 10^6 without it), then the bounds check of each access (nothing at 10^6,
  1.44 → 1.26 at 10^4) and the option each `pop` builds; with all checks gone the loop still
  retires 82 instructions per step against Rust's 50.
- **insRem** (2026-11-18): `insertAt` copies the tail backwards for plain elements and
  `removeAt` copies it forwards, one load and one store per element. The helper's self-swap
  checks uniqueness before the loop. Apple clang 21 vectorizes both directions. Heap elements
  move by swaps, preserving their references.
- **retain and dedup** (2026-11-18): the plain paths always write to the next output slot,
  then advance it only when keeping the element. Dedup compares with the last kept value,
  including for user-defined equality without transitivity. Heap elements compact by swaps.
  The laws `insert_at_matches_swaps`, `remove_at_matches_swaps`, `retain_matches_ref` and
  `dedup_matches_ref` compare against the earlier loops on U64. The corresponding String
  laws are `retain_strings_matches_ref` and `dedup_strings_matches_ref`.
- **binSearch (1.1-1.3x)**: the same branch-free loop as Rust; not explained yet (at 10^6 the
  passes range from 0.71 to 1.48: cache-bound and very load-sensitive).

**Heap and deque growth (2026-11-18, `perf/heap-deque-s`).** For plain elements, a heap sift
carries one value and moves one parent or child per level. Pop follows the smaller children
to a leaf, choosing the left child on a tie. It handles the possible lone left child after
the two-child loop, then sifts the carried value back up. Ascending past equal-priority
children restores the same layout as stopping above them on the way down. The pop helper
takes the buffer by mutable borrow and checks its length precondition. Deque growth appends
the live suffix and wrapped prefix in order and fills the spare slots with `resize`. Front
and back growth each consume the new element once, including when it owns heap storage.

On the Apple M5 Max, `bench/vec` rotated the starting and final Clever builds with Rust
using both allocators. The before build used main's compiler and standard library at
`9bc6b433`. Each number is the median of five rotations, with the best of seven runs per
binary in each rotation. Time and cycles are ratios to the faster Rust build for that metric.

| Operation | Elements | Time before | Time after | Cycles before | Cycles after |
|---|---:|---:|---:|---:|---:|
| Heap | 10,000 | 1.12× | 1.04× | 1.21× | 1.05× |
| Heap | 100,000 | 1.16× | 1.05× | 1.15× | 1.04× |
| Heap | 1,000,000 | 1.18× | 1.01× | 1.17× | 1.01× |
| Deque | 10,000 | 2.00× | 1.31× | 1.98× | 1.24× |
| Deque | 100,000 | 1.84× | 1.16× | 1.76× | 1.15× |
| Deque | 1,000,000 | 1.89× | 1.06× | 1.96× | 1.06× |

The single rotating `bench/vec/run.sh 7` pass put the 10,000-element heap at 1.57× in time.
The five-rotation median puts it at 1.04×. A top-down hole sift measured 1.15×, 1.14×, and
1.05× in the separate variant comparison. Expressing the non-plain fallback as an `else`
instead of an early return enlarged clang's heap assembly and measured 1.11×, 1.11×, and
1.06× in the same five rotations as the final build.
Paired measurements on the 18-core M-series host (2026-11-18, single-threaded,
`bench/vec/run.sh 11`, best of 11 with rotating order). The same Clever compiler used the
base commit's standard library and this version. Ratios are against the faster Rust Vec
build at each size, with host load 53–57.

| Row | Base at 10K / 100K / 1M | Updated at 10K / 100K / 1M |
|---|---|---|
| insRem | 2.15 / 1.62 / 1.50 | 1.08 / 1.07 / 1.04 |
| retain | 0.75 / 0.82 / 0.86 | 0.56 / 0.25 / 0.26 |
| dedup | 0.91 / 1.01 / 0.81 | 0.82 / 0.93 / 0.81 |
**The radix sort and the unstable sorts** (2026-11-18, stream `perf/sort-2`; this paragraph
replaces what the table of surfaces and the list above say of `sortByKey`, of the unstable
sorts and of the scratch of plain elements).

- **`sortByKey` is a diverting LSD radix sort.** One pass finds the bits in which the keys
  differ at all (the OR and the AND of every key). The 8-bit digits are taken from the
  highest differing bit down, and only as many as make the groups of equal digits small:
  the least `p` with 256^p >= 4n (2 up to 16,383 elements, 3 up to 4,194,303), where the
  sort used to count all 8 bytes and scatter once per byte that differed. One pass counts
  those `p` digits, `p` stable scatter passes follow (one skipped when every key has the
  same digit there), and the buffer is then sorted by the keys' top bits. A last scan
  compares each key with the one before it; where one is below, the group of equal top
  bits around the two is sorted by the whole key: two elements by one comparison, up to 20
  by insertion, up to 512 by the stable quicksort, a larger group (keys crowding into few
  groups: small numbers and one huge one) by radix passes over the bits in which its own
  keys differ. Keys whose differing bits fit `p` digits get no last scan. The result is the
  one of `sortBy { a, b -> key(a) < key(b) }` as before; `key` is called about 3 + `p`
  times per element. A key that gives one element different values still cannot reach
  memory outside the buffers (the scatter's destination index stays checked; the scans and
  the group sorts index within their loops' bounds): it traps, or the buffer comes back in
  some order, and for plain elements, which are copied and whose scratch starts as copies
  of the first element, possibly with elements duplicated and others lost (as before this
  stream, when the scratch started as a copy of the buffer). No test gives such a key.
- **The scratch of plain elements has no first copy**, in `sortByKey` and in `sortBy`: it
  is `resize(n, this[0])`, n copies of one element, where it was a copy of the buffer
  (every slot is written before it is read, so its contents do not matter; a
  `Buf<T>.zeros(n)` in generic code is refused at the instances whose `T` holds a heap
  value, and unsafe `resizeUninit` would make an inconsistent key read different bytes on
  different targets).
- **`sortUnstableBy` asks `isWord<T>()`** (§3.2). Ranges of up to 32 machine words go to
  `smallSortNet`, Rust's `small_sort_network`: up to 17 elements in place, from 18 on the
  two halves in the scratch and a merge back; each region by a sorting network over its
  first 13 or 9 elements (`net13`, `net9`: 45 and 25 compare-exchanges, the orders of
  Rust's `sort13_optimal` and `sort9_optimal`, checked on every 0/1 input by the script
  that wrote them, each a conditional swap of two locals, which compiles to a compare and
  two conditional moves) and the rest inserted. Plain elements wider than a word keep the
  general small sort and are partitioned, from 256 elements on, by `blockPartition`
  (BlockQuicksort): a block of 64 at each end is compared with the pivot without a branch
  on the data, the offsets of the elements on the wrong side are paired off by swaps, and
  the last stretch under 128 elements is finished by Lomuto steps. Only an element on the
  wrong side moves, where the Lomuto partition swaps for every element (two records read
  and written). Every move in both is a swap or a conditional swap, so any `less` still
  gives a permutation.

- **The stable sort splits equal elements off short ranges too.** A range of 21 to 32
  plain elements that has an ancestor pivot and whose middle element is not above it holds
  elements equal to the ancestor; they are split off in one pass (`splitEqual`) and only
  what is above them goes to the small sort. Keys that repeat pay one partition where they
  paid a small sort of the whole range; distinct keys pay one comparison per such range.

Tests: `tests/cases/plain_sort` (390 calls against Python's `sorted`, on interp,
interp-spec, C, wasm and JS; not yet in the Lean model): `ptKeyWide`,
`taggedKey` (records with a `String`: every move a swap) and `wordsKey` put random 64-bit
keys, small keys with huge outliers (one crowded group), 16 clusters and two-valued keys
through `sortByKey` at 65 to 17,000 elements (three digits from 16,384), with the index in
the digest so a wrong order of equal keys shows; `wordsNarrow` sorts `U8`, `I32` and `F64`
through the networks at every length around 9, 13, 18 and 32; `wideUnstable` sorts 32-byte
records through the block partition around 256 elements; `ptBad` and `std_collections`'
`badOrders` give comparators that are no order to the networks and the block partition
(a permutation comes back). The laws of `collections.clvr` pass unchanged.

**Benchmarks** (2026-11-18, stream `perf/sort-2`; `bench/vec`, the same host, programs and
Rust builds as above). One compiler on both sides (this stream's): "before" is its build of
the benchmark against the base commit's `lib/std` (`9bc6b43`), "after" against this
stream's. The method is `bench/vec/run.sh`'s (best of 7 runs per process, the faster of the
two Rust builds, the programs' order rotating per cell), by a script of this stream that
is not in the repository, with every build in one loop
(`before`, the code before the stable sort's split, and the final code), a row run at least
2,000,000 / n times per process, the median of five passes. The lock was held, but the host
load was 104 to 120 throughout (other sessions), so two builds with the same code for a row
differ by up to 0.07 in wall time; "cycles" is the fewest cycles of a run, which the load
disturbs less. Clever / Rust at 10^4 / 10^5 / 10^6:

| op (Rust competitor) | before | after | after, cycles |
|---|---|---|---|
| u64SortKey (voracious_radix_sort 1.2.1) | 1.50 / 1.26 / 1.41 | **0.68 / 0.72 / 0.83** | 0.78 / 0.68 / 0.72 |
| recSortKey (radsort 0.1.1) | 1.11 / 1.19 / 0.98 | **0.50 / 0.71 / 0.69** | 0.53 / 0.78 / 0.87 |
| u64SortU (`sort_unstable`, ipnsort) | 1.22 / 1.27 / 1.27 | 1.09 / 1.08 / 1.08 | 1.06 / 0.98 / 1.05 |
| recSortU (`sort_unstable_by`) | 1.27 / 1.11 / 1.14 | 1.19 / 1.07 / 0.94 | 1.02 / 0.97 / 0.91 |
| dupSort (`sort`, many duplicates) | 1.31 / 1.10 / 1.15 | 1.07 / 1.07 / 1.02 | 1.07 / 1.02 / 0.95 |
| u64Sort (`sort`) | 1.12 / 1.12 / 1.18 | 1.11 / 1.08 / 1.11 | 1.09 / 1.00 / 1.11 |
| recSort (`sort_by`) | 0.92 / 0.93 / 0.84 | 1.02 / 0.97 / 0.79 | 0.97 / 0.98 / 0.82 |
| strSort (heap elements: code unchanged; three passes at load 30-50, before the split) | 1.18 / 1.59 / 1.07 | 0.94 / 1.48 / 1.21 (noise) | 0.92 / 1.51 / 1.17 |
| strSortU (the same) | 1.00 / 1.46 / 1.64 | 1.01 / 1.47 / 1.61 (noise) | 0.76 / 1.64 / 1.65 |

A quieter run the night before (load 7, three passes, 7 runs per process, "before" built by
the main checkout's compiler of the same commit) gave u64SortKey 1.62 / 1.28 / 1.33 ->
0.75 / 0.71 / 0.76 and recSortKey 1.19 / 1.26 / 1.28 -> 0.51 / 0.78 / 0.80, and on trial
builds (before `isWord`: the networks for every plain type, the block partition for every
plain type) u64SortU 1.22 / 1.19 / 1.18 -> 1.06 / 1.04 / 1.00 and recSortU 1.13 / 1.14 /
1.10 -> 1.01 / 0.97 / 0.90. The stable sort's split, in the two runs that have it: dupSort
1.35 / 1.18 / 1.19 -> 1.27 / 1.13 / 1.12 (load 40-100) and 1.38 / 1.16 / 1.13 -> 1.07 / 1.07
/ 1.02 (the table's run; cycles 1.14 / 1.12 / 0.98 -> 1.07 / 1.02 / 0.95), u64Sort and
recSort within the noise of the two runs. The scratch without its first copy, alone:
neutral (the quieter run read u64Sort 1.12 -> 1.03 at 10^4 and nothing elsewhere; the
table's run, whose "before" has the copy, reads 1.12 -> 1.11 there).

`sortByKey` on other key shapes (`Buf<U64>`, identity key; after / before in wall time at
10^4 / 10^5 / 10^6, three passes at load 38-40): keys of 16 bits 0.76 / 0.79 / 0.75, of 32
bits 0.74 / 0.83 / 0.84, numbers below 2^20 with every thousandth key huge 0.70 / 0.80 /
0.86, 1000 distinct values 0.78 / 0.83 / 0.84, already sorted 0.94 / 0.95 / 0.99, and
**slower** on 16 clusters (4 high bits, 24 low bits, constant bits between): 1.11 / 1.06 /
1.06. There the digits from the top differing bit fall on the constant bits (one pass
separates the clusters, the other two are skipped), each cluster is then a large group
sorted by radix passes over its own bits, and the scans that find the groups and their
differing bits are passes the old sort did not make.

Tried and dropped:

- **Radix scatter with buffered writes** (software write-combining: 4, 8 or 16 elements
  staged per bucket and flushed in blocks). A C prototype of both scatters with no checks
  (the flush an inlined block copy), under the lock: an 8-pass sort of U64 takes 4.2 / 4.5 /
  4.9 ns an element with the direct scatter and 5.6 / 8.7 / 10.9 with 8 staged (16 staged:
  5.9 / 6.5 / 7.9); 24-byte records 7.9 / 7.4 / 8.0 against 10.7 / 12.6 / 15.0; on the
  3-pass diverting sort 2.9 / 2.9 / 3.2 against 3.4 / 3.3 / 5.5. The direct scatter costs
  about 0.6 ns per element and pass on this host, so staging only adds work here. This is
  a ceiling from C, not a pair of Clever builds: it was not written in Clever.
- **Sorting networks for every plain type**: recSortU 1.11 / 1.25 / 1.17 against 1.13 / 1.14
  / 1.10 with the general small sort; hence `isWord`. **The block partition for words**:
  u64SortU 1.48 / 1.41 / 1.37 against 1.22 / 1.19 / 1.18 with Lomuto. Block partition from
  130 or from 600 elements instead of 256: within 5% by cycle counts, 256 the best or tied.
- **A scratch with no initial contents at all**: `Buf<T>.zeros(n)` in generic code is an
  error at the instances whose `T` holds a heap value even in a branch they never take, and
  unsafe `resizeUninit` would let a key that is no function of the element read slots no
  pass wrote, with different bytes on different targets. `resize(n, this[0])` writes the
  scratch once without reading the buffer.
- **The helpers' `requires` checked again after each call** (the small sort has 26 such
  checks in its C): `inline fun` would substitute the helpers before the fact analysis, but
  a function that takes a function (`less`) is a template and cannot be `inline`, and a
  local `Array<T, 32>` scratch (whose length is static) is refused at the instances whose
  `T` holds a heap value. What the checks cost is not settled: a build with every
  precondition check deleted from the generated C (a ceiling, not a legal build) was
  measured once, at load 40-100, where the noise was larger than any difference (u64SortU
  1.08 / 1.11 / 1.26 with the checks, 1.09 / 1.20 / 1.13 without).

What is left. The aim of 1.05 is **not met by wall time** in the table's run for u64SortU
(1.09 / 1.08 / 1.08; cycles 1.06 / 0.98 / 1.05), dupSort at 10^4 and 10^5 (1.07; cycles 1.07 /
1.02) and recSortU at 10^4 (1.19; cycles 1.02; the trial build read 1.01 on the quieter
host); a run on a quiet host has to settle these. The record rows carry the benchmark's
own record pushes, which cost about twice Rust's in quick single readings (recPush row).
Also left: the cost of the repeated `requires` checks (above); the **clustered keys** of `sortByKey` above (digits
that skip the constant bits between the differing ones would make four passes and no group
scans); the **Lean model** of `isWord` (generated, not yet checked by Lean: the `ElemWord`
instances and the `.mono` theorems of the new functions, `net13` with its 45 conditional
swaps among them).

**Change log.**

- 2026-11-18 (`perf/heap-deque-s`): bottom-up pop and hole-based push for plain heap elements,
  plus bulk copy and fill for plain deque growth. Median heap times reached 1.04×, 1.05×, and
  1.01× Rust at 10,000, 100,000, and 1,000,000 elements.
- 2026-11-18 (`perf/sort-2`): `sortByKey` a diverting radix sort, `isWord<T>()` (§3.2) with
  sorting networks for words and a block partition for wider plain elements in
  `sortUnstableBy`, no first copy of the plain scratch, equal elements split off short
  ranges of the stable sort: u64SortKey 1.50 / 1.26 / 1.41 -> 0.68 / 0.72 / 0.83, recSortKey
  1.11 / 1.19 / 0.98 -> 0.50 / 0.71 / 0.69, u64SortU 1.22 / 1.27 / 1.27 -> 1.09 / 1.08 /
  1.08, recSortU 1.27 / 1.11 / 1.14 -> 1.19 / 1.07 / 0.94, dupSort 1.31 / 1.10 / 1.15 ->
  1.07 / 1.07 / 1.02 of Rust at 10^4 / 10^5 / 10^6 (host load 104-120; the paragraph above
  has the cycle counts and a quieter run).
- 2026-11-17 (`sort-plain`): `isPlain<T>()` (§3.2) and the sorts' paths for plain elements
  (one copy a move, a small sort up to 32, partitions of two elements a pass, local range
  stacks): recSort 1.31 / 1.66 / 1.25 -> 1.01 / 0.93 / 0.76 and u64Sort 1.58 / 1.51 / 1.41
  -> 1.09 / 0.94 / 0.97 of Rust at 10^4 / 10^5 / 10^6; the table above has every row.
- 2026-11-18 (`perf/buf-moves`): plain tail copies and branch-free compaction (§17.4), and parallel radix sorting with co-ranked merges (§10.9).

### 17.5 JSON: `@derive(Codec<Json>)` and `lib/std/src/json/json.clvr`

Two halves: typed JSON through the `Codec` trait of §3.6, and a dynamic value for any JSON
text.

- **`@derive(Codec<Json>)`** on a `data` record (`Core/Derive.lean`, `deriveJsonData`):
  `encode` writes a compact JSON object of the fields in declaration order
  (`{"name":"ann","age":42,"tags":[1,300],"home":{"x":-3,"y":4},"key":"0aff"}`): integers
  (`U8`..`U64`, `I8`..`I64`) as decimal numbers, `Bool`, `String` (escapes `\" \\ \n \r \t
  \b \f`, `\u00xx` for the other control characters, everything else as its UTF-8),
  `Bytes` as a lowercase hex string, `T?` as `null` or the value, arrays and `Buf`s of these
  as JSON arrays, records and type parameters through their own `Codec<Json>` impl. `decode`
  accepts exactly what `encode` writes (no whitespace, keys in order, no leading zeros, no
  `-0`, the escapes above only), so the trait's `roundtrip` and `canonical` laws hold;
  failures are `DecodeError` (`Eof`, `Invalid`, `NonCanonical`, `Overflow`), never a trap.
  A JSON number alone is not self-delimiting (`12` followed by `3` reads as `123`), which
  would break `roundtrip`, so integers get no `Codec<Json>` impl: the derive writes them
  out inline. The marker type `Json` and the helpers the derived code calls are the
  embedded prelude `Clever/Prelude/json.clvr` (added to a program that names `Json` or
  derives `Codec<Json>`; `Driver.withJsonPrelude` also hands its tokens to the other
  preludes, so the codec prelude comes with it).
  **Enums and `Result`** (2026-12-10, `deriveJsonEnum`): serde's external tagging. A variant
  without fields is its name as a JSON string (`"Dot"`), a variant with fields a one-member
  object whose key is the name and whose value is the object of its fields, as a record's
  (`{"Circle":{"r":5}}`); declared discriminants do not appear. A `Result<T, E>` field (also
  inside `T?`, `Buf` and arrays) is `{"Ok":v}` or `{"Err":e}`. Every name ends at its quote,
  so no variant's opening is a prefix of another's and the encoding stays self-delimiting.
  `decode` tries each variant's opening in declaration order without consuming
  (`jsonMatchRaw`): `Eof` when the input ends inside one of them, `Invalid` when none
  matches; then the fields as in a record. A recursive enum decodes through
  `E$jsonDec(b, off, fuel)` with the bytes left plus one as fuel, as `Codec<Scale>`'s (§3.6);
  a generic enum's impl is bounded by `Codec<Json>`. `tests/cases/derive_json_enum`
  (round trips and truncated, unknown, reordered, non-canonical and overflowing text,
  against a decoder model in `tests/models/expects/stdlib.py`) on every target; the derived
  laws run under `clever test` on generated values (§7.2, `tests/tools/cases/test_arbitrary`).
  Not built: a value class with `requires` (its decoder must check the invariant without
  trapping), floats (rejected by every `Codec`, §5.7), and a lenient typed decoder
  (whitespace, any key order): read such text with `parseJson` below.
- **`JsonValue`** (`lib/std/src/json/json.clvr`): one value of a JSON document, of kind
  `JsonKind` (`Null`, `Bool`, `Num`, `Str`, `Arr`, `Obj`; members keep their order and
  repeated keys). `parseJson(s): Result<JsonValue, JsonError>` accepts RFC 8259 text:
  whitespace, `\u` escapes with surrogate pairs (a lone surrogate is `BadEscape`), numbers
  by the RFC grammar, correctly rounded (`1e400` is infinite), nesting to 128 levels
  (`TooDeep` beyond); `JsonError(at, kind)` gives the byte offset and one of `Eof`,
  `Unexpected`, `BadNumber`, `BadString`, `BadEscape`, `TooDeep`, `Trailing`. Exponent
  digits past 10^6 saturate (the exponent alone then decides: 0 or beyond the doubles);
  no valid text traps.
  `parseJsonBytes(b)` parses bytes as they are (serde_json's `from_slice`): structure,
  numbers and literals are ASCII (any other byte outside a string is `Unexpected`) and each
  string's bytes are checked as UTF-8 (`BadString` at its opening quote); `parseJson(s)` is
  `parseJsonBytes(s.utf8)`. `v.stringify()` prints compact text; `v.writeTo(out)` appends
  the same text to a `Buf<U8>` without making a `String` (serde's `to_vec`). Numbers print
  as the shortest text that reads back, in `F64.toStr`'s layout (NaN and infinities as
  `null`). Reading: `kind`, `isNull`, `asBool`, `asF64`, `asStr` (`T?`; a string is copied
  out), `size`, `at(i)`, `keyAt(i)`, `get(key)` (the first member of that name). Building:
  `jsonNull()`, `jsonBool(b)`, `jsonNum(x)`, `jsonStr(s)`, `jsonArray()`, `jsonObject()`,
  `a.plus(x)`, `o.with(key, x)` (new documents; O(n) each).
- **The representation** (branch `perf/json-arena`, 2026-11-17; before it the value was an
  enum whose arrays and objects were linked lists, one heap cell with a reference count per
  element and member). A document is two buffers, whatever its size, and a `JsonValue` is
  both of them shared plus the index of one node:
  - `nodes: Buf<U64>`, two words per value in document order (a member's key is a node of
    its own before its value). The first word holds the kind in bits 0..2 (null, false,
    true, number, string, array, object, key) and, from bit 4, a string's length or a
    container's number of elements or members; the second word is a number's bits, a
    string's offset in `text`, or a container's **span**: the number of nodes of its
    subtree, itself included. So the node after a value is `span` further, a subtree is one
    contiguous run with no absolute index in it (copying one into another document only
    moves its strings), and `size` is one load. Bit 3 of a string's or key's first word
    says that it prints as it is (no `"`, `\` or control character in it).
  - `text: Bytes`, the bytes of the strings. For a parsed document it is the parser's copy
    of the input followed by 64 zero bytes: a string without escapes is a range of that
    copy, and one with escapes is unescaped **in place** (an escape is longer than its
    character, so the bytes written are always behind the bytes still to be read).
  A parse is therefore two allocations (the copy and the nodes) however many values the
  text has, and the node buffer grows by doubling if the guess of a quarter word per byte
  was low; the old one made one per value, string, element and member.
  **API change:** `JsonValue` is no longer an enum, so `JsonValue.Null`, `.Bool(b)`,
  `.Num(x)`, `.Str(s)` became `jsonNull()`, `jsonBool(b)`, `jsonNum(x)`, `jsonStr(s)`, a
  `when` over its variants became `v.kind()`, and `JsonItems` / `JsonMembers` are gone.
  Every other function kept its name, signature and results (the 1,009 earlier calls of
  `tests/cases/std_json` give what they gave), and every refusal is the same (below).
- **Walking a document: node ids.** Making a `JsonValue` shares two buffers (two reference
  counts up, two down when it is dropped), and compiled code moves such a handle through
  the stack; a loop that made one per element spent more time on handles than the parser
  spent parsing (measured: the count of canada.json's 167,179 values took 43% of the
  profile, the parse 40%). So every reader also takes a node id, a plain `U64` naming a
  value of the handle's document: `v.node()` is the handle's own, `v.firstOf(n)` and
  `v.nextOf(p)` give an array's elements and an object's members' values in order,
  `v.sizeOf(n)`, `kindOf`, `isNullOf`, `boolOf`, `f64Of`, `strOf`, `keyOf(p)` (the key of
  the member whose value is `p`), `atOf(n, i)`, `getOf(n, key)` (`U64?`), `valueOf(n)`
  (a handle), and `weightOf(n)`, the node's span. A walk is
  `var p = v.firstOf(n)`, then `v.sizeOf(n)` times the work on `p` and `p = v.nextOf(p)`;
  a recursion over a document has no structural argument any more (§3.7), so it takes the
  weight as its measure: `fun f(v: &JsonValue, n: U64, m: U64) decreases (m)`, called
  `f(v, p, v.weightOf(p))` (every element and member weighs less than its container). An
  id is meaningful only as these functions return it, for the document it came from: any
  other is read as whatever node is there, or traps `index out of bounds` past the last.
- **How it is fast.** Parsing is one loop with a stack of the open arrays and objects in a
  local array (two words a level), so it never recurses; it writes nodes into the node
  buffer as a fixed view whose length grows 8,192 words at a time ahead of it (no capacity
  test per node). Whitespace (2026-11-18, `perf/json-2`; before it 16 bytes at a time in a
  vector): the next byte is tested first and the one after it second (the one space after
  a colon or a comma), then the spaces of a longer run are skipped 8 at a time: a word XOR
  eight spaces is 0 when all are, and else its lowest set bit is in the first byte that is
  not a space, which ends the run unless it is other whitespace, which is stepped over.
  Strings (the same date): the first 8 bytes as one word (`jsonStrStops8`, a borrow test
  for `"`, `\`, control characters and bytes that are not ASCII, whose lowest flag is
  exact), three more words, then 64 bytes at a time (`Vec<U8, 64>`: `"`, `\` and, with one
  signed comparison, control characters and bytes that are not ASCII together), so a plain
  ASCII string (the usual key) is not copied and needs no UTF-8 check; a string with other bytes is
  checked as UTF-8 once it is known to end (the validator of `String`), one with escapes is
  unescaped in place, its plain runs found 32 bytes at a time and moved down by whole words.
  The padding ends every scan: a zero byte is no whitespace, digit, quote or letter.
  Numbers in: each run of digits is read 8 bytes at a time and gathered as it is checked,
  the last 1 to 7 digits of a run by one more word whose digits are shifted to its top
  (`jsonLeadingDigits`: the lowest flag of a borrow-and-carry test), while they fit in 19
  significant digits, then Eisel-Lemire with the 128-bit powers of five of `bench/json`;
  past 19 digits or beyond the doubles, `parseF64`. Printing is one loop over the nodes of
  a subtree (no recursion; the open containers on a stack) that writes into the output as a
  fixed view: one test of the room per node, the buffer's length kept 64 KiB ahead of the
  text and cut back at the end, its capacity taken at once from the document's size. A
  string marked plain is copied between quotes (one 32-byte load and store when it is that
  short), any other goes through the escaping scan. Numbers out (2026-11-18,
  `perf/json-2`): a regular double by `ftFormat64At` (§17.2.1: the one-product digits of
  `F64.toStr`, laid out in the output buffer by three word stores); when that gives up (a
  decision too close to call), and for powers of two and subnormals: Schubfach (Giulietti 2020)
  without Java's two-digit minimum, its four candidates all computed and chosen by `select`
  (which one is right depends on the float's low bits, and a branch on that mispredicts),
  a shorter candidate returned without its zero; the digit count from the bit length
  (`t = bitlen · 1233 >> 12`, then one comparison with 10^t); for `ddd.ddd` with at most 7
  digits before the point, the layout of most doubles that are not integers, the digits are
  made 16 at once in vector lanes (`jsonDigits16`: four 4-digit parts, then pairs, then
  digits, each by a multiply-high), the leading zeros dropped by one table lookup
  (`lookup32`) whose index depends on the digit count, so there is one path for 1 to 17
  digits, and the point put in by a second store of the first eight; integers below 2^53
  and the other layouts print 8 digits a word (`jsonDigits8`). `@derive(Codec<Json>)`
  writes integers the same way (`jsonPutU64`) and copies plain string runs at once
  (`jsonRunEnd`).
- **Laws.** `json_normal_form`: the compact text of any JSON text parses to a value with the
  same compact text; `json_string_roundtrip`: every `String` survives `stringify` and
  `parseJson` (both in `json.clvr`, tested by `clever test` in `tests/std`); the derived
  impls' `Codec<Json>.roundtrip` and `canonical` for the records of `tests/cases/std_json` (a
  record with a `String`, integers, `Bool`, a `Buf<U16>`, an optional nested record, `Bytes`,
  an array), tested by `clever test` in `tests/std`.

  | Fact | Status |
  |---|---|
  | `json_not_digits_exact`: the digit scan's flags (`jsonNotDigits`, a borrow and a carry test on 8 bytes at once) are exact up to and including the first byte that is not a digit, so the lowest flag is that byte | proven (kernel, `bv`; 2026-11-18) |
  | `json_str_stops_exact`: the flags of the string scan's word (`jsonStrStops8`: `"`, `\`, a control character or a byte that is not ASCII, by three borrow tests and the top bits) are exact up to and including the first byte that ends a plain ASCII run, so the lowest flag is that byte | proven (kernel, `bv`; 2026-11-18) |
  | `json_scans_ref`, `json_scans_seeded`: the parser's two scans (`jsonWs`: two bytes, then spaces by words with other whitespace stepped over; `jsonAsciiEnd`: four words, then 64-byte vectors) find, from every offset of a padded text of runs, what a scan byte by byte finds (`jsonWsRef`, `jsonAsciiEndRef`); the texts are runs of spaces, letters, every kind of whitespace and every kind of byte that ends a string's plain run, 1 to 8 bytes each from generated bytes and up to hundreds from a seed | tested (`clever test`, tests/std; 2026-11-18: four mutants, a tab that ends a run, no top-bit test, a word's last byte unflagged, no backslash in the vector step, each fail both) |
  | `json_num_text_ref`: a number's text is `F64.toStr`'s (`null` for NaN and the infinities), whichever of `ftFormat64At` and `jsonToDecimal` makes its digits | tested (`clever test`; `tests/std/textcheck quick`: 400,000 texts of the one-product sweep's kinds, both signs, 10^6 in a longer run; `numAgrees` of `tests/cases/std_json` on every target) |
  | `json_leading_digits_spec`: the number of digits before the first byte that is not one (`ctz` of the flags, 8 when there is none) equals its bytewise statement | tested (`clever test`, tests/std); `bv` refuses the claim (it is no claim over words: `ctz`), which is why the flags have their own law above |
  | `jsonDigits8(x)` is the 8 ASCII digits of x, and `jsonEightValue` reads them back, for every x < 10^8 | tested exhaustively on a C transcription (`bench/jsonstd/digits8_check.c`); `bv` timed out at 60 s, so not proven |
  | `json_digits16_spec`: `jsonDigits16(x)` (vector lanes) equals `jsonDigits8` on the two halves of x, for x < 10^16 | tested (`clever test`, tests/std; 3,216 inputs in one run here) and by every printed number of the suite; its quotients by 100 and by 10 are exact for the lanes' ranges (below 10^4 and below 100) by the bounds in the code's comment, not proven |
  | the digit count `t` or `t + 1` from the bit length | tested at both ends of all 64 bit lengths (Python) |
  | the printer's digits equal Python's `repr` (Schubfach model `bench/jsonstd/schubfach.py`: 9.3 million doubles, every power of two and its neighbours); 352 printed doubles against the float model, 600 random doubles against `F64.toStr` | tested |
  | parsed numbers equal Python's `float` (538 texts: 1..24-digit runs at every offset of the 19, leading fraction zeros, exponents, halfway cases, exponents from 999,999 to 99,999,999,999 with fractions on both signs, 20-40 integer digits with fractions) | tested on every target |
  | the same on 3,000 random texts (0-41 integer digits, 0-300 leading fraction zeros, 1-30 fraction digits, exponents to 10^9) and on fractions of 99,990-100,000 zeros at the exponent cap | tested on interp and C (2026-11-17), not in the suite (the Lean model times out on 100 KB literals); the digit-run reader of 2026-11-18 on 3,000 such texts and 624 runs of 1 to 26 digits (integer, fraction, after 0 to 12 leading zeros) on interp |
  | every refusal is what it was before the node buffer: the old library (main, 17a76692) and the new one give the same answer on the 1,707 calls of the suite that both can run (texts, errors, `parseJsonBytes`, queries, numbers), 698 of them new: texts cut at every length, single bytes replaced, strings and errors at and around the scanners' block ends | tested (2026-11-18, interp); the same answers come from a reference parser written from this section's rules (`_jref_error` in `tests/models/expects/stdlib.py`) |

  Fixed 2026-11-17 (review): the exponent was capped at 9,999,999, and
  `qb = (10^7 - ex) - frac` then underflowed, so `"0.12e-9999999"` trapped with `overflow`
  (main returned 0): any service parsing untrusted JSON could be stopped. The exponent now
  saturates at 10^6, and `10^7 - 10^6 - 10^5 > 0` bounds `qb`. Numbers past 19 significant
  digits go to `parseF64`, whose long-quotient bug (§17.2) made them wrong for 21+ integer
  digits with a fraction; fixed there.

- **Tests.** `tests/cases/std_json` (1,871 calls when written, 2,815 at v0.2.3, on every target against Python's `json`
  module and, for the errors, a reference parser written from the rules above): texts with
  every kind of value, escapes (at every offset of a word), duplicate keys, deep nesting,
  3,000-element arrays and 1,500-member objects, numbers at the edges; malformed texts with
  their exact error; `parseJsonBytes` on bad UTF-8 inside strings and non-ASCII outside;
  queries; built values; typed records encoded, decoded and re-encoded (every digit count
  1..20); canonical decoding refusing spaces, reordered keys, leading zeros, `-0` and
  out-of-range numbers. Added with the node buffer (862 calls): empty containers with and
  without whitespace, nesting of arrays and objects to exactly 128 levels and one beyond,
  strings and keys whose plain runs end at and around every block end of the scanners (0
  to 145 bytes before a quote, an escape, a byte that is not ASCII, a surrogate pair, a
  control character or the end of the text), whitespace runs of 0 to 100 bytes at every
  place whitespace may stand, strings that print with escapes their text did not have
  (`\u0022`, `\u000a`) and without ones it had (`\/`, `\u0041`), three texts cut at every length
  and with single bytes replaced, strings that are not UTF-8 before and after an escape;
  `shape` (the node walk: kinds, sizes, keys, weights, with a recursion on the weight),
  `probe` (`getOf`, `atOf`, `valueOf`, `keyOf` against the handle's readers) and `grow`
  (`plus` and `with` on parsed values and sub-values, whose strings move to a new
  document).
  Added with the word scans and the in-place numbers (2026-11-18, `perf/json-2`; 944 calls,
  2,815 in all): whitespace runs of a line feed, CR LF or nothing and 0 to 34 spaces at
  every place whitespace may stand, runs with one tab, line feed or carriage return at
  every offset of 18 bytes, runs of pairs; strings and keys whose plain run is 0 to 41 and
  94 to 98 bytes before each kind of byte that ends it; texts the scans must stop in (a
  control character, a byte that is not ASCII or a letter after 0 to 17 spaces; a control
  character or the end of the text after a plain run of every such length), each with the
  reference parser's error; 360 doubles of 1, 2, 8, 9, 16 and 17 digits with the point at
  every place from `0.0000001` to 22 digits before it, both signs (every layout of the
  number writer); `numAgrees` on 1,500 more doubles; through `parseBytes`, a byte that
  differs from the whitespace byte being skipped in its top bit only (0xA0 after spaces,
  0x89 after tabs, 0x8A after line feeds) after runs of 2 to 19.
- **Benchmark** (`bench/jsonstd/run.py --rounds 7`, 2026-11-18, Apple M5 Max, the host
  lock of `tools/heavy.sh` held (no other build, test run or benchmark on the host; other
  sessions were editing), load 9.8-11.6; one thread everywhere). Clever: `clever c` + clang
  -O3 -mcpu=native. Competitors in their fastest configuration: serde_json 1.0.154 and
  sonic-rs 0.5.11 (`-C target-cpu=native`, fat LTO, codegen-units 1, rustc 1.98.1), from
  bytes (`from_slice`) to their `Value`, and `to_vec`. Each row is the best of 7 rounds of
  fresh processes in alternating order, each the best of 10 reps. Both sides use the same
  estimator: parse is one call per rep, a recursive count of the values included (the
  node walk above for Clever); stringify, encode and decode run the work 1 and 11 times
  per rep and one call is (best T(11) - best T(1)) / 10. `before` is main (17a76692: its
  compiler and its `lib/std`, the linked-list `JsonValue`) in the same rounds, built from
  that commit's `bench/jsonstd/jsonstd.clvr` (`--base-compiler`, `--base-std`,
  `--base-src`). Before timing, the script checks that each output parses to the input's
  value and that the typed encode equals serde_json's text byte for byte.

  | row | before | Clever | serde_json | sonic-rs | before / serde | Clever / serde | before / sonic | Clever / sonic |
  |---|---|---|---|---|---|---|---|---|
  | parse twitter | 1.039 ms | 0.426 ms | 0.990 ms | 0.272 ms | 1.05 | **0.43** | 3.82 | 1.57 |
  | parse canada | 5.926 ms | 1.689 ms | 3.725 ms | 1.522 ms | 1.59 | **0.45** | 3.89 | 1.11 |
  | parse citm_catalog | 2.302 ms | 0.934 ms | 1.788 ms | 0.625 ms | 1.29 | **0.52** | 3.68 | 1.49 |
  | stringify twitter | 0.320 ms | 0.078 ms | 0.239 ms | 0.132 ms | 1.34 | **0.33** | 2.42 | **0.59** |
  | stringify canada | 3.032 ms | 1.472 ms | 1.379 ms | 1.430 ms | 2.20 | 1.07 | 2.12 | 1.03 (tie) |
  | stringify citm_catalog | 0.712 ms | 0.183 ms | 0.285 ms | 0.271 ms | 2.50 | **0.64** | 2.63 | **0.68** |
  | typed encode, 10,000 records | 0.835 ms | 0.837 ms | 1.019 ms | 0.816 ms | 0.82 | **0.82** | 1.02 | 1.03 (tie) |
  | typed decode, 10,000 records (not like-for-like, below) | 1.343 ms | 1.332 ms | 2.653 ms | 2.070 ms | 0.51 | 0.50 | 0.65 | 0.64 |

  A run of 5 rounds an hour earlier at load 17.3-19.4 gave the same picture (Clever /
  serde 0.36, 0.52, 0.38 for parse and 0.33, 1.06, 0.64 for stringify; Clever / sonic 1.35,
  1.09, 1.23 and 0.58, 1.03, 0.67). So the dynamic value is 2.1 to 4.1 times faster than
  the linked list, faster than serde_json's `Value` on five of the six rows and within
  1.07 of it on the sixth, faster than sonic-rs at printing twitter and citm_catalog, even
  with it at printing canada, and 1.1 to 1.6 times sonic-rs at parsing.
  What is left, and why. **canada stringify** is all numbers: 111,080 doubles, 68% of
  them with 16 digits, 18% with 17. Per number the time was (until `perf/json-2`, below,
  which prints them from one product) Schubfach's three 128-bit products and the digit
  conversion; serde_json prints with the `zmij` crate (1.0.23 in
  the lock file). **Parsing against sonic-rs**: by instruction counts the parse
  is 6.0 M, 14.6 M and 62.5 M instructions per call (the count left out) on twitter,
  citm_catalog and canada with the first node-buffer parser and 5.0 M, 11.8 M and 40.9 M
  now, but against serde_json in the same run only canada moved (0.57 to 0.45; twitter
  stayed at 0.43, citm_catalog at 0.51-0.52), so those two are not bound by the number of
  instructions: one value costs about 90 instructions of dispatch, checks and bookkeeping
  (89 traced for an element `true` of an array) whose branches depend on the document.
  The recursive count is 8-11% of the twitter row, 10-13% of citm_catalog and 19-20% of
  canada (a call and a measure check per value; measured in one process on a busy host).
  Tried and taken back (instruction counts per call, or times in one process on a host
  that was not quiet): offsets and node indices added modulo 2^64 in the hot loops, which
  would have needed the bound of every one stated as trusted (stringify canada 47.36 M to
  46.70 M instructions, parse canada 40.93 M to 41.26 M: nothing); the digit conversions
  with modular arithmetic (stringify canada 1.82 ms against 1.85 ms checked: 2%, so the
  checks stayed); the table index of Schubfach by a shift where the checked product is
  (no change); a test for a comma straight after an array's element before the general
  closing loop (-17% on an array of 300,000 `true`, but canada -1.3%, citm_catalog +0.6%,
  twitter +2.2%); a counting walk that does not call itself for a value of weight 1
  (canada -5%, the others within noise: the benchmark keeps the plain recursion, as the
  Rust side has). Kept, with its measurement: the printer's first version wrote digits
  with a variable division and removed trailing zeros by five tests, and its candidates
  were chosen by branches (2.03 ms on canada, one process, no lock); `select` (1.83 ms),
  the shorter candidate returned without its zero and the stack as a fixed view (1.80
  ms), then 16 digits in vector lanes with one path for every digit count (1.47 ms in the
  locked run).

  (serde_json's default float parser is not correctly rounded: its canada text differs, so
  its canada stringify output is not compared; Clever's and sonic-rs's are.) Typed JSON
  (`@derive(Codec<Json>)` against `#[derive(Serialize, Deserialize)]`) beats serde_json on
  encode, the same work on both sides (the bytes are checked equal). The decode row is
  **not like-for-like**: Clever's derived decoder accepts only canonical text (no
  whitespace, keys in declaration order, compared in place, no unknown fields), while
  `serde_json` / `sonic-rs` `from_slice::<People>` skip whitespace, match field names in any
  order and handle unknown fields. It is the speed of each library's typed decoder on its own
  contract, not a win on equal work. (2026-11-17, the linked list after the review fixes,
  at load 9.7-19.5: parse 1.14, 1.80, 1.31 of serde_json and 3.4-4.2 of sonic-rs, stringify
  1.51, 2.26, 2.72 of serde_json.)
- **Word scans and in-place numbers** (2026-11-18, branch `perf/json-2`; same host and
  competitors). *Why.* Without their whitespace (`twitter.min`, `citm_catalog.min`, made by
  `bench/jsonstd/wsruns.py`; `run.py` has the rows) the old parser was level with
  sonic-rs (0.87-0.88 and 1.00 of its time in the two runs below) where the whole files
  took 1.57 and 1.49. So the gap was the whitespace: twitter has 28,826 runs (13,346 of
  one byte, 15,088 of 5 to 16, 388 longer), citm_catalog 76,337 (25,870 of one byte,
  44,957 of 17 to 29), and the copy of the larger text is 2% of the parse. What a run
  cost was the *latency* of the vector scan: the offset of the next token waits for a
  load, four comparisons, `maskBits` and `ctz`, however short the run, and the same for
  every string (a wider vector step changed nothing, below). *What was built.* One or two
  whitespace bytes are tested as bytes; a longer run is skipped by words (a word XOR the
  run's byte eight times; a tab, a line feed or a carriage return inside it becomes the
  byte to skip next); a string's plain run ends at the lowest flag of a borrow test on
  its first 8 bytes. A number prints through `ftFormat64At` (§17.2.1). *Measured.* Before is this
  compiler with the standard library of the branch's base (43dc4840); `run.py --rounds 7
  --base-std`, the host lock held, load 38.6 to 47.8 (other sessions' builds and proofs
  were queued behind the lock, and something on the host was not behind it: the rows
  that did not change moved by up to 15%, so a difference below that says nothing):

  | row | before | Clever | serde_json | sonic-rs | before / sonic | Clever / sonic | Clever / serde |
  |---|---|---|---|---|---|---|---|
  | parse twitter | 0.528 ms | 0.316 ms | 1.546 ms | 0.425 ms | 1.24 | **0.74** | **0.20** |
  | parse citm_catalog | 1.235 ms | 0.803 ms | 3.050 ms | 0.916 ms | 1.35 | **0.88** | **0.26** |
  | parse canada | 2.718 ms | 2.831 ms | 5.826 ms | 2.546 ms | 1.07 | 1.11 | **0.49** |
  | parse twitter.min | 0.279 ms | 0.260 ms | 1.370 ms | 0.322 ms | 0.87 | **0.81** | **0.19** |
  | parse citm_catalog.min | 0.651 ms | 0.609 ms | 2.411 ms | 0.648 ms | 1.00 | 0.94 | **0.25** |
  | stringify twitter | 0.121 ms | 0.119 ms | 0.321 ms | 0.198 ms | 0.61 | **0.60** | **0.37** |
  | stringify canada | 2.188 ms | 1.928 ms | 1.957 ms | 1.743 ms | 1.26 | 1.11 | 0.99 (tie) |
  | stringify citm_catalog | 0.205 ms | 0.220 ms | 0.329 ms | 0.301 ms | 0.68 | **0.73** | **0.67** |
  A second run (`--rounds 9 --rows parse,stringify`, the lock held, load 103 to 121; its
  times for the unchanged printer and the Rust libraries on canada, 1.462, 1.456 and
  1.491 ms, are the quiet run's of the table further up):

  | row | before | Clever | serde_json | sonic-rs | before / sonic | Clever / sonic | Clever / serde |
  |---|---|---|---|---|---|---|---|
  | parse twitter | 0.485 ms | 0.305 ms | 1.672 ms | 0.405 ms | 1.20 | **0.75** | **0.18** |
  | parse citm_catalog | 1.014 ms | 0.654 ms | 2.683 ms | 0.776 ms | 1.31 | **0.84** | **0.24** |
  | parse canada | 1.977 ms | 2.038 ms | 4.683 ms | 1.873 ms | 1.06 | 1.09 | **0.44** |
  | parse twitter.min | 0.257 ms | 0.238 ms | 1.246 ms | 0.291 ms | 0.88 | **0.82** | **0.19** |
  | parse citm_catalog.min | 0.588 ms | 0.557 ms | 2.197 ms | 0.590 ms | 1.00 | 0.94 | **0.25** |
  | stringify twitter | 0.114 ms | 0.113 ms | 0.307 ms | 0.189 ms | 0.60 | **0.60** | **0.37** |
  | stringify canada | 1.462 ms | 1.247 ms | 1.456 ms | 1.491 ms | 0.98 | **0.84** | **0.86** |
  | stringify citm_catalog | 0.255 ms | 0.239 ms | 0.339 ms | 0.405 ms | 0.63 | **0.59** | **0.71** |

  Clever before and after in **cycles per call** (`proc_pid_rusage` in one process,
  (best T(11 calls) - best T(1)) / 10, best of 3 processes; no lock, the host busy, which
  the counters show less than the clock does; the Rust libraries are not in this table
  because their only estimator here, a whole-process mean, is not this one), in millions,
  with the instructions per call: parse twitter 1.755 -> 0.878 (5.52 M -> 5.96 M
  instructions), citm_catalog 4.041 -> 2.114 (14.54 M -> 15.14 M), canada 7.023 -> 7.200
  (52.35 M -> 52.72 M: unchanged), twitter.min 0.917 -> 0.726, citm_catalog.min 1.742 ->
  1.586; stringify twitter 0.338 -> 0.326, citm_catalog 0.774 -> 0.800 (unchanged), canada
  6.197 -> 4.932 (43.8 M -> 34.9 M instructions). With the mean over 100 calls in place of
  the best: parse twitter 1.846 -> 1.045, citm_catalog 4.167 -> 2.238, stringify canada
  8.102 -> 7.135.

  So parsing twitter and citm_catalog went from 1.57 and 1.49 of sonic-rs (the quiet run
  above; 1.20-1.35 in these two) to 0.74-0.75 and 0.84-0.88, with half the cycles; a run
  of 7 rounds at load 214 with the parser before its last change gave 0.75 and 0.77.
  Printing canada takes 12 to 20% fewer cycles and is 1.13 and 1.17 times faster by the
  clock; against the Rust libraries the first run did not settle (it has the unchanged
  printer at 1.26 of sonic-rs where the quiet run had 1.03), the second has it at 0.84 of
  sonic-rs and 0.86 of serde_json: the row is won there, and a quiet host should confirm
  it. `bench/text`'s F64 rows, whose code did not change, read the same before and after
  in one locked run at load 147-153 (random bits 0.85 -> 0.80 of zmij, cents 1.21 -> 1.19).
  The printed text is the same: the three files print byte for byte what the base
  printed, and canada's 111,126 numbers are Python's `repr` digit for digit. Tab-indented
  and CR LF copies of the two files parse as fast (cycles: twitter 0.871 M with tabs and
  0.902 M with CR LF, citm_catalog 1.988 M and 2.161 M; the base took 1.75 M and
  3.95-4.05 M on them).
  **The other targets** (Node 24, fresh processes, best of 150 calls after 30, best of 3
  processes; before -> after): JS parse twitter 3.88 -> 2.37 ms, citm_catalog 7.96 -> 5.09,
  canada 20.0 -> 19.8, twitter.min 2.71 -> 2.08; wasm 1.92 -> 0.80, 3.83 -> 1.57, 4.78 -> 4.65,
  1.23 -> 0.72. JS stringify canada 160 -> 55.7 ms, wasm 11.5 -> 5.9.
  **Tried and taken back** (cycles per parse call in one process, twitter / citm_catalog,
  from 1.76 M / 4.06 M): the byte test of the second byte alone, 1.38-1.45 / 3.36 (-18%:
  kept as the first step); a 32-byte vector step after it, 1.42 / 3.48, and instead of it,
  1.82 / 4.24 (nothing: the latency is the vector's); **block masks**, the masks of two
  aligned 64-byte blocks (bytes that are not whitespace, bytes that end a string's plain
  run) kept by the parser and asked with a shift and a `ctz`, the second block's computed
  a block ahead: 0.80 / 2.07, the best native numbers (-55%, -49%), but on the JS target,
  where a vector runs lane by lane and the masks classify every byte, parse went from 4.27
  to 7.89 ms on twitter, 9.80 to 13.79 on citm_catalog and 3.19 to 5.57 on twitter.min,
  and wasm lost 33% on citm_catalog: taken back for that (commit 79b101a5 of the branch
  has it; it needs a choice per target, `@native`, to come back). As locals of the
  parser's loop the masks also cost canada 5 M instructions a call (the optimizer's field
  shadows of a local array are carried through every step; an array of the caller's is
  not). An exact word test for all four whitespace bytes (16 operations a word) gave 1.00
  / 2.68, and two or four of those words joined by `select` without a branch 1.04 / 2.72
  and 1.23 / 3.10 (the loop's predicted branch is cheaper than the wider dependency).
  Skipping spaces only (the first form of the XOR) was 0.874 / 2.10 but made tab-indented
  text slower than the base (citm_catalog with tabs 4.32 M against 3.89 M), so the byte to
  skip follows the run.
  **Left.** Parse canada is where it was (1.11 of sonic-rs by the clock): a number of
  its kind (17 digits) takes about 300 instructions of the parser's loop (traced: three
  digit words, Eisel-Lemire, the dispatch and the node), with no step that stands out.
  The typed rows were not touched.
- **Trusted.** Nothing new: no `unsafe` block, no assumption, no check removed by hand.
  Every index into `nodes`, `text` and the output is checked where it is used, the
  arithmetic on offsets and counts is the checked kind, and bytes are only read after they
  were written (the text's padding and the buffers' growth are zero-filled; `difftest
  --poison` on `std_json` passes on C, wasm and JS).
  Since 2026-11-18 (`perf/json-2`) a number's digits come from `ftFormat64At`, so their
  equality with Schubfach's rests on the hand argument of §17.2.1 (listed there as
  trusted, as for `F64.toStr`); the room it `requires` is one executed check per number.
  The word scans removed no check and added none to the parser's loop (66 check sites in
  `jsonParse` before and after).
- **Change log.** 2026-11-18, branch `perf/json-arena`: `JsonValue` is a node buffer over a
  copy of the text (was an enum with linked lists); `jsonNull/jsonBool/jsonNum/jsonStr`
  and `kind()` replace the variants, node ids (`firstOf`, `nextOf`, `sizeOf`, ...) walk a
  document; parse 2.4-3.5x and stringify 2.1-4.1x faster, every refusal unchanged.
  2026-11-18, branch `perf/json-2`: whitespace and string ends scanned by words (parse
  twitter and citm_catalog 1.5-1.7x faster, 0.74-0.75 and 0.84-0.88 of sonic-rs), numbers
  printed by `ftFormat64At` (stringify canada 1.13-1.17x faster); laws `json_str_stops_exact` (proven),
  `json_scans_ref`, `json_scans_seeded`, `json_num_text_ref`; `bench/jsonstd`: `.min` rows,
  `wsruns.py`, `--rows`, `--std`.
- Found: a 256-deep recursion of the parser overflowed the real stack on wasm-c
  (`memory access out of bounds`) where interp, C and JS were fine, although §2.5 says the
  real stack is at least as deep as the abstract one; the parser stops at 128 levels.

### 17.6 Time: `lib/std/src/time/time.clvr`

- **`Duration`** (`nanos: U64`, `Eq`, `Ord`, `Show`): `durationOfNanos/Micros/Millis/Secs`,
  `durationBetween(t0, t1)` of two readings of the monotonic `Clock` (`io.clock.now()` is in
  nanoseconds, §4.4; 0 when `t1 < t0`), `secs`, `millis`, `subsecNanos`, `plus` (traps
  `overflow` past 2^64 ns), `minus` (saturating at 0), `toIso()`: ISO-8601 duration text
  (`PT0S`, `PT1.5S`, `P1DT2H3M4.5S`; days of 24 hours, no years or months). `lib/std` does
  not name `Clock` itself: naming it would add the io prelude to every program that imports
  `std`.
- **`DateTime`** (UTC; `year: I64`, `month`, `day`, `hour`, `minute`, `second`: `U8`,
  `nanos: U32`; `Eq`, `Ord`, `Show`), the proleptic Gregorian calendar, no leap seconds:
  `dateTimeOfUnix(secs, nanos)` and `toUnix()` (Howard Hinnant's `civil_from_days` /
  `days_from_civil`, any `I64` second count), `weekday()` (0 = Monday), `daysFromCivil`,
  `isLeapYear`, `daysInMonth`; `toIso()`: RFC 3339 `2026-11-13T07:21:05Z` with the
  fraction's trailing zeros dropped (`requires` a year in 0..9999); `parseIso(s)`: RFC 3339
  (`T`, `t` or a space; `Z`, `z` or `±HH:MM`, converted to UTC; at most nanosecond digits
  kept), every field range-checked (the day against its month and leap year, seconds
  0..59), errors `ParseError.InvalidDigit(at)` at the first wrong byte, or `Empty`.
- **Laws** (`clever test` in `tests/std`): `unix_roundtrip` (seconds → calendar → seconds is
  the identity, every field in range; **proven** in Lean against the model since 2026-11-22,
  docs/guides/PROOF_STATUS.md) and `iso_roundtrip` (calendar → text → calendar for
  years 0000..9999 with nanoseconds). **Tests:** `tests/cases/std_time` (77 calls on every
  target against Python's `datetime` and integer arithmetic): eras from year -4713 to 9999
  and beyond 2^31 seconds, leap days and centuries, weekdays, offsets, fractions, 13 malformed
  texts with their offsets, durations from 0 to 2^64 - 1 ns.

### 17.11 Hashing and HashMap: `lib/std/src/hash/hash.clvr`, `lib/std/src/collections/hashmap.clvr`

Owner: `std-hash` (2026-11-15). A `Hash` trait with two hashers, and `HashMap<K, V>` /
`HashSet<K>` in the SwissTable layout (Abseil's `flat_hash_map`, Rust's hashbrown). This
section supersedes the sentence "No hash map exists in v3" of §2.2: `Map` stays the ordered,
deterministic map; `HashMap` is the fast one, with deterministic iteration for a given seed,
hasher and history. Everything is ordinary Clever in package `std`, so it runs on interp,
interp-spec, C, wasm-c, JS and the Lean model (`tests/cases/std_hash`, `std_hashmap`).

**Hashing (`hash.clvr`).**

| Item | Surface |
|---|---|
| traits | `trait Hasher { writeWord(&mut this, x: U64, n: U64)` (the `n` low bytes of `x`, little-endian), `writeBytes(&mut this, b: &Bytes)`, `finish(&this): U64 }`; `trait Hash { fun <H: Hasher> hash(&this, h: &mut H) }`: one impl per type serves every hasher (a trait method with type parameters of its own, below) |
| impls | `Bool` (1 byte), `U8`..`U128`, `I8`..`I64` (their little-endian bytes, `U128` two words), `Bytes` and `String` (the length as 8 bytes, then the bytes: prefix-free); Rust's byte stream for the same values. Not `I128` (the Lean model's `I128` and `U128` are both `BitVec 128`, two instances would collide: hash `x.truncU128()`), not tuples (no impl head, §3.4), not floats |
| derive | `@derive(Hash)` on records (the fields in order) and enums (the variant index as an 8-byte word, then its fields), generic types with `T: Hash` bounds (`Core/Derive.lean`) |
| `FoldHasher` | the fast default: foldhash 0.2's fast hasher (Orson Peters), keyed by a seed: the accumulator starts at the seed and foldhash's six keys (its fixed shared seeds) are masked by `foldKeyOf(seed) = hashFin(seed)`, as foldhash's `RandomState` randomizes its shared keys. Every folded multiply has a key-side factor (word ^ key); with public keys a key family zeroes it under every seed (a `U128` whose high word is `0xc0ac29b7c97c50dd`, a 16-byte string ending in `0x3f84d5b5b5470917`), which the mask makes as secret as the seed (found by review, 2026-11-17; `std_hash.zeroFamilies` tests 300 keys of each family). `foldHasherKeyed(seed, key)` takes the mask; `foldHasherKeyed(s ^ 0x082efa98ec4e6c89, 0)` computes `foldhash::fast::FixedState::with_seed(s)` (`bench/hash` checks equal sums on every row; `bench/hash/check_model.py` checks the Python model against foldhash on 1100 byte lengths, 600 `[u8]` and 600 `u64` keys). Integer words go into a 128-bit sponge, two `U64`s per folded multiply (`foldMul`: the 128-bit product's halves xor-ed); byte strings by `hashFoldBytes` in foldhash's layout (the state rotated by the length; up to 16 bytes two overlapping words and one multiply; 17..128 two lanes of front and back word pairs; past 128 four lanes of 64 bytes, past 256 six lanes of 96). `finish` folds the sponge in and applies no finalizer, as foldhash; `hashFin` (a bijection of `U64`, `(x ^ x >> 32) *% M` then `^ >> 29`, inverse `hashUnfin` exhibited) derives the mask (so distinct seeds give distinct masks). `foldHash(x, seed)`, `foldHashKeyed(x, seed, key)` |
| `SipHasher` | streaming SipHash-c-d: `sipHasher13(k0, k1)` (Rust's default), `sipHasher24(k0, k1)` (the reference); `sipHash13(k0, k1, msg)`, `sipHash24(..)` over bytes; the word loop runs on four locals and the tail is two overlapping loads (siphasher's `u8to64_le`); words are read with `loadLe64` / `loadLe32` (a bounds test that traps, never taken: every read is in range by construction); `sipHashOf(x, k0, k1)` |

**Hasher benchmark** (`bench/hash/run.py --rounds 9`, 2026-11-17 after the review fixes,
Apple M5 Max, host lock, load 5.0-5.8, one thread; best of 9 alternating rounds of fresh
processes, each the best of 3 calls; ns per hash of a stream of keys of that length).
Competitors (`-C target-cpu=native`, fat LTO): foldhash 0.2 fast (`FixedState`, its fastest
configuration, and `RandomState`, its default), rapidhash 4, ahash 0.8, the siphasher crate
and std's `DefaultHasher`. Neither side hides its keys behind an optimization barrier (until
the review the Rust loops had `std::hint::black_box` around every key and the Clever loop
none, which made the earlier "wins" of 0.71-0.93x). `fold` is `foldHasherKeyed(seed, 0)`,
whose sums equal foldhash `FixedState`'s on every row; `seeded` is `foldHasherOf(seed)` with
the seed read at run time (the work of `hashMapWithSeed`), in a binary of its own
(`bench/hash/seeded.clvr`: a second caller of the byte path changes clang's inlining of the
first, 1.15 → 1.9 ns at 4 bytes). The SipHash sums equal siphasher's on every row.

| key | fold | foldhash fast | fold / foldhash | seeded | foldhash RandomState | seeded / RandomState | rapidhash | sip13 | siphasher 1-3 / std | sip13 / best | sip24 / siphasher 2-4 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 4 B | 0.72 | 0.73 | 0.98 | 0.71 | 0.75 | 0.95 | 0.71 | 4.15 | 2.71 / 4.05 | 1.53 | 1.37 |
| 8 B | 0.72 | 0.69 | 1.05 | 0.72 | 0.66 | 1.08 | 0.68 | 4.66 | 3.45 / 5.28 | 1.35 | 1.26 |
| 16 B | 0.72 | 0.68 | 1.06 | 0.72 | 0.67 | 1.06 | 0.68 | 5.55 | 4.27 / 6.14 | 1.30 | 1.24 |
| 32 B | 1.67 | 1.55 | 1.08 | 1.65 | 1.57 | 1.06 | 1.21 | 7.70 | 6.19 / 8.19 | 1.24 | 1.19 |
| 64 B | 2.17 | 1.99 | 1.09 | 2.15 | 1.99 | 1.08 | 2.00 | 12.2 | 10.3 / 12.5 | 1.19 | 1.14 |
| 256 B | 4.94 | 4.50 | 1.10 | 4.91 | 4.49 | 1.09 | 4.92 | 43.2 | 39.5 / 42.5 | 1.09 | 1.07 |
| 1 KiB | 16.0 | 15.5 | 1.04 | 16.0 | 15.8 | 1.01 | 15.0 | 178 | 163 / 167 | 1.09 | 1.05 |
| 4 KiB | 58.3 | 57.6 | 1.01 | 58.8 | 57.0 | 1.03 | 52.1 | 725 | 662 / 674 | 1.09 | 1.05 |
| `u64` | 0.21 | 0.21 | 1.02 | 0.21 | 0.21 | 1.00 | 0.21 | 2.30 | 2.13 / 3.82 | 1.08 | 1.13 |

FoldHasher ties foldhash at 4-16 bytes, 1-4 KiB and `u64` (both configurations) and is 5-10%
slower at 32-256 bytes; the key mask costs nothing measurable (seeded equals fold). SipHash-1-3
loses to the siphasher crate on every length (1.53x at 4 bytes, 1.08-1.09x from 256 bytes);
against std's `DefaultHasher` (the same algorithm, Rust's default) it ties or wins up to 64
bytes and loses 6-8% from 1 KiB. The HashMap's FoldHasher path with the mask kept in the
header ties main's (`bench/hashmap/hashmap.clvr` mode 0, insert / lookup / remove / byte keys
at 10^3, 10^5, 10^6, 6 alternating rounds, load 8.1-10.5: 0.975-1.021x, 1.05x at 10^3 lookups
of 0.02 ms). The laws above are unchanged and still proven; the byte layout, sponge and key
mask are tested (`tests/cases/std_hash`, 292 calls on every target against
`tests/models/expects/hashing.py`, whose model is checked against foldhash and siphasher
themselves), not proven.

**HashMap and HashSet (`hashmap.clvr`).** Keys are any type with `Hash` and `Eq`, values any
type a `Buf` holds (§2.13: records, `String`, `Bytes`, buffers).

| Item | Surface |
|---|---|
| construction | `hashMapOf<K, V>()` (FoldHasher under a fixed, public seed and mask: deterministic across runs, and therefore not for keys an adversary chooses: a `U128` whose low word is `HASH_DEFAULT_SEED` hashes to 0 there, so 20,000 such keys make insertion quadratic: 159 s in the interpreter instead of 1 s, measured by the 2026-11-17 review; the key mask does not change this, the factor on the seed's side is 0), `hashMapWithSeed(seed)` (e.g. `io.rng.nextU64()`; the map keeps the seed and its mask `foldKeyOf(seed)` in its private `k0`, `k1` fields, so a lookup derives nothing; `lib/std` does not name `Rng` itself, §17.6), `hashMapSip(k0, k1)` (SipHash-1-3, for adversarial keys); `hashSetOf`, `hashSetWithSeed`, `hashSetSip` |
| map | `insert(k, v): V?` (the old value), `set(k, v)`, `get(&k): V?`, `contains(&k)`, `remove(&k): V?`, `update(&k) { v -> .. }: Bool` (the value lent `&mut`), `getOrInsert(k, v): V`, `len()`, `isEmpty()`, `capacity()`, `clear()` (keeps the table), `reserve(n)`, `forEach { k, v -> }`, `keyList()`, `valueList()`, the cursor `slotCount()` / `nextFull(s)` / `keyAt(s)` / `valueAt(s)`, `retain { k, v -> Bool }`, `sameAs(&other)` and `impl Eq` (the same items, whatever the seeds, hashers and slot orders) |
| set | `add(k): Bool` (new?), `contains`, `remove(&k): Bool`, `len`, `isEmpty`, `clear`, `reserve`, `forEach`, `toBuf`, `retain`, `sameAs`, `impl Eq` |
| iteration | slot order, group by group: unspecified, deterministic for the same seed, hasher and history |

- **Layout** (2026-11-17; 16-slot groups 2026-12-10). A record of private fields (§8.1):
  `ctrl: Bytes` (one control byte per slot, groups of 16 slots: `EMPTY` 0xFF, `DELETED` 0x80
  or the tag, H2: the top 7 bits of the hash; slot `k` of group `g` has byte
  `16g + (k >> 1) + 8 · (k & 1)`, `ctrlPos`: the even slots in the group's first 8 bytes,
  the odd ones in its last 8, so a group's 16 matches interleave into one mask with bit
  `4k + 3` for slot `k`, cheap on every target), `growth` and `tombs` (the growth left and
  the tombstones), `ents: Buf<HEntry<K, V>>` (key and value side by side, as
  hashbrown's buckets, one element per slot after the first insertion), and the scalars
  `mask` (groups − 1), `k0`, `k1` and `mode` (the hash keys and the hasher), fixed for a
  table: a rebuild makes a new record, so hashing and probing read no header word and pay
  no bounds check for them. The items are `14 · groups − growth − tombstones`, so an
  insertion or removal writes one counter. The empty map is two empty buffers and
  allocates nothing. **Unwritten slots.** Only full slots are read; since no other file
  can name `ents`, compiled code leaves the other slots unwritten when `K` and `V` hold no
  heap values (`unsafe { resizeUninit }`, §2.2: their contents are unspecified; the
  reference semantics fills them with the first entry); with heap values every slot holds
  shares of an entry, as before. That no unfilled slot is read is **tested, not proven**:
  the heap-poison run of §2.4 runs `std_hashmap` and `hashmap_slots_hidden` (clear then
  insert, a first insertion, growth after removals, `reserve` after `clear`) on c, wasm and
  js with unwritten bytes 0xA5 against the interpreter, and `keyAt`/`valueAt` (public cursor
  reads) carry `requires this.isFull(s)`, so a slot that is not full fails the
  precondition instead of showing its entry.
- **Probing** (16 slots per step since 2026-12-10). H1 = the low bits of the hash pick the
  first group; a group's 16 control bytes are matched at once (`groupProbe`: the tag's
  slots and the empty ones from one read; `groupMatchEmpty`, `groupMatchFree`,
  `groupMatchFull`). Each is an `@native` pair (SPEC-v1 §8.5): the optimized C build
  compares the group as one `Vec<U8, 16>` (NEON `cmeq` + `and` + the two halves or-ed, 5
  instructions; SSE2 `pcmpeqb`), the interpreter, the Lean model, JS and wasm run the
  reference, the SWAR word matches on the group's two words (`matchByte`:
  `zeroBytes(g ^ repeatByte(tag))`, exact, no false positives) joined by `groupMask(lo, hi) =
  (lo >> 4) | hi`. The reference is proven against the bytewise specification slot by slot;
  the native one is tested against the reference (`group_native_ref`, run by `clever test`).
  The sequence is triangular over groups (g, g+1, g+3, ...), which visits every group of a
  power-of-two table. Insertion probes once (`findOrFree`: the key's slot or the first free
  one). Growth when the growth budget (14 of 16 slots) is spent: doubling when more than
  half the slots would be live, else a rebuild in place that clears the tombstones. A
  rebuild places the items by a count of filled slots per group, without reading control
  bytes back. Removal leaves `EMPTY` (growth back) when the slot's group still has an empty
  slot (no probe passes such a group), else a tombstone.
- **Shrinking** (2026-12-10). A removal that leaves fewer items than groups (under 1/16
  full) rebuilds the table at the smallest size that holds twice the items (at most 7/16
  full), and one that leaves 7/2 tombstones per group or more (a quarter of the budget)
  rebuilds it in place. Hysteresis: after a shrink, the table grows again only after the
  items more than double, and shrinks again only after they halve, so alternating inserts
  and removals at any size do not resize (`std_hashmap.shrink` counts 0 resizes in 1000
  alternations). The work is amortized: at most 2/5 of an item rehashed per removal.
  `clear` keeps the table; `retain` does not shrink (it needs no `K: Hash`), the next
  removal does; a removal may give back a `reserve`. Since a removal may move the items, a
  cursor slot (`nextFull`, `keyAt`, `valueAt`) is valid until the next `set` or `remove`
  (before, a removal kept every other item in its slot; no caller in this repository
  removes while walking a cursor).
- **Model.** The logical meaning of a `HashMap<K, V>` is the finite map `Clever.Model.Map`
  denotes (the same as `Map`'s, §17.1): `hmAgrees(m, r)` relates a table to a `Map`.

**Laws.**

| Law | Where | Status |
|---|---|---|
| `hash_xs32_inv`, `hash_xs29_inv`, `hash_xs29_inv2`: the xorshift steps undo each other | hash.clvr | proven (kernel, `bv`) |
| `hash_mul_inv`, `hash_mul_inv2`: `*% M` and `*% M⁻¹` undo each other | hash.clvr | proven (Lean: `UInt64.mul_assoc`, `M · M⁻¹ = 1`); CaDiCaL does not refute two 64-bit multipliers in 120 s |
| `hash_fin_inv`, `hash_fin_inv2`: `hashUnfin ∘ hashFin = id = hashFin ∘ hashUnfin`, so the finalizer is a bijection of `U64` | hash.clvr | proven (kernel script: `rewrite` with the five laws above) |
| `sip_round_spec0..3`: the closed-form SipRound the code runs equals the paper's statement-by-statement round, word by word | hash.clvr | proven (kernel, `bv`) |
| SipHash-2-4 and SipHash-1-3 equal the published vectors (64 messages each), streaming in pieces too | tests/cases/std_hash | tested on every target |
| `match_byte_spec`, `match_empty_spec` (for words of valid control bytes), `match_empty_or_deleted_spec`, `match_full_spec`: each word match equals its bytewise specification | hashmap.clvr | proven (kernel, `bv`) |
| `group_match_{byte,empty,free,full}_bits` and `_spec`: each 16-slot group match (the reference, on the group's two words) sets only slot bits, and slot `k`'s bit exactly when its control byte `ctrlPos(k)` qualifies (stated per slot, `k` a variable: `bv` does not refute the 16-iteration loop of a whole-mask statement) | hashmap.clvr | proven (kernel, `bv`) |
| `ctrl_pos_group`, `ctrl_pos_distinct`, `lowest_slot_first`: `ctrlPos` keeps a slot in its group and is injective; `lowestSlot` of a mask is its first set slot | hashmap.clvr | proven (kernel, `bv`) |
| `group_native_ref`: the `@native` `Vec<U8, 16>` group matches equal the reference on 32 generated control bytes (valid ones), at both groups | hashmap.clvr | tested (`clever test`, the C build runs the native bodies) |
| `hash_tag_full`, `hash_split`, `hash_group_range`, `hash_group_tag_free`: H2 is a full control byte, H2 and the low 57 bits give the hash back, H1 is in the table and independent of the tag bits for up to 2^57 groups | hashmap.clvr | proven (kernel, `bv`) |
| `set_ctrl_byte`: writing a control byte changes that byte only | hashmap.clvr | proven (kernel, `bv`) |
| `probe_covers_1..32`: the step function `probeNext` visits every group of a table of 1, 2, 4, .., 32 groups in that many steps, from each first group | hashmap.clvr | proven (kernel, `decide`; larger tables unroll past the 100,000-node limit). **Corrected 2026-11-17:** until then `probe_covers_1`, `_2` and `_4` evaluated a table of 16 groups (a copy error the proof audit found), so nothing was proven about 1, 2 or 4 groups; each now evaluates its own size and is proven |
| `probe_closed`: for every table of 2^k groups (k <= 57) the group after step s is (g0 + s(s+1)/2) mod 2^k, given the group before it in that form | hashmap.clvr | proven (Lean: `toNat`, `Nat.mod_mul_right_div_self`, `omega`) |
| `probe_distinct`: for every k <= 57, every start g0 and i != j < 2^k, (g0 + i(i+1)/2) mod 2^k differ, so 2^k probes visit all 2^k groups | hashmap.clvr | proven (Lean: 2^(k+1) divides (i-j)(i+j+1), one factor is odd, `Nat.Coprime.dvd_of_dvd_mul_left`) |
| `tri_distinct_pow2`: for every table of 2^k groups, k ≤ 16, the first 2^k triangular numbers are distinct modulo 2^k (so the probe sequence of every table up to 2^16 groups visits every group; `tri_distinct_16` was the case k = 16 alone) | hashmap.clvr | proven (kernel, `bv`, 2026-11-17) |
| `tri_distinct_pow2_18`: the same for every table of 2^k groups, k ≤ 18, with the products in 64 bits (the 10^6-key benchmark tables have 2^18 groups). Larger tables (up to the 2^57 groups `hash_group_range` allows) are covered by `probe_distinct` above, not by `bv`: k ≤ 20 gave no answer in 12 minutes. This is number theory about the probe step; that `findSlot`, `findOrFree`, `freeSlot` and the rebuild follow that step is tested, not proven | hashmap.clvr | proven (kernel, `bv`, about 4 minutes, 2026-11-17) |
| `ctrl_byte_read`: `ctrlByte(w, j)`, the control-byte read of the probe and insertion paths, is byte `j` of the word | hashmap.clvr | proven (kernel, `bv`, 2026-11-17) |
| no slot that is not full is read (the unwritten slots above) | hashmap.clvr | tested (heap poison, §2.4), not proven |
| `tri_distinct_16`: the triangular numbers i(i+1)/2 for i < 2^16 are distinct modulo 2^16 (the number theory behind coverage of 2^16 groups) | hashmap.clvr | proven (kernel, `bv`); `probe_distinct` covers it |
| `hm_model`: the table built by a sequence of sets and removes holds the items of the `Map` built by the same operations | tests/cases/std_hashmap.clvr | tested (`clever test`, tests/std) |
| `hm_get_after_set`, `hm_get_after_remove`, `hm_len_new_key`, `hm_iter_once` (iteration visits each key exactly once) | tests/cases/std_hashmap.clvr | tested |

The probe sequence covers every table the map can build (2^k groups, k <= 57, since H1 has
57 bits, `hash_group_range`): `findSlot`, `findOrFree` and `freeSlot` start at `g0 < 2^k` and
take `probeNext` for step = 1, 2, ..; by induction on the step with `probe_closed` the group
after s steps is (g0 + s(s+1)/2) mod 2^k, and by `probe_distinct` the first 2^k of them are
2^k distinct groups, that is all of them. The induction and the counting are by hand (not
checked); the two laws are checked (2026-11-17, stream `std-proofs`; before, only tables of 8,
16 and 32 groups were checked, and 2^16 groups for the bare triangular numbers).

The whole-table laws are still tested. Loop invariants exist now (§9.7), but the table's
shape (`ctrl.len == 16 · groups`, `ents.len == 16 · groups`) is no invariant of the type (the
fields are public), and the kernel's `simp` does not yet see through the generic table code;
the per-step pieces they need are separate functions already (`findSlot`, `findOrFree`, `freeSlot`,
`putAt`, `eraseAt`, `probeNext`, the matches). The tested laws are stated in the test
program, not in `hashmap.clvr`: there their functions joined the data kernel's signature of
`clever prove lib/std/src/collections/hashmap.clvr`, whose translation of them (`Kernel/Rec`, `Tm.size`) did
not finish in 80 minutes. `tests/std/run.sh` runs the tested laws and checks with
`clever prove` that every law with a proof is proven.

**Tests.** `tests/cases/std_hash` (277 calls when written, 292 at v0.2.3, on every target against
`tests/models/expects/hashing.py`, which holds the reference vectors and an independent
SipHash and fold model checked against them): both SipHash vectors tables, the streaming
hasher fed a byte, a word and the rest, the byte stream of every impl, derived records and
enums, the fold hash, the finalizer and its inverse. `tests/cases/std_hashmap` (46 calls
against Python's `dict` and `set`): random churn under each hasher (up to 5,000 operations),
a key type with a constant hash (every key collides), growth across resizes (up to 5,000
keys: length, capacity, slots), `String` keys and values, `Bytes` keys under SipHash, record
keys with `Buf` values, set churn, the surface, and the whole-table laws on chosen inputs.

**16-slot groups and shrinking** (2026-12-10, Apple M5 Max, load 10–12, `bench/hashmap`'s
driver built against main `a48eafac` and against this layout, 7 alternating rounds, best of
3 per process; after/before, FoldHasher / SipHash): insert 0.82 / 0.91 at 10^5, 0.88 / 0.98
at 10^6; lookup 0.81 / 0.90 at 10^5, 0.81 / 0.88 at 10^6; remove (every key, so the table
shrinks on the way) 0.97 / 1.00 at 10^5, 1.05 / 1.09 at 10^6; iterate 1.12 / 1.09 at 10^5,
0.90 / 0.95 at 10^6; byte-string keys and `reserve`d inserts 0.94–1.05; 10^3 rows within
0.85–1.17 (noise at 20 µs). JS (the SWAR reference, 2·10^5 inserts, lookups and removals):
70–77 ms either way. The numbers below are from before.

**Benchmark** (`bench/hashmap/run.sh 5`, 2026-11-15, Apple M5 Max, load 2.4–2.8, the bench
lock held): `HashMap<U64, U64>` with random keys (splitmix64), `clever c` + clang -O3,
best of 5, against Rust 1.98.1 `std::collections::HashMap` (hashbrown) under its default
SipHash-1-3, under `foldhash::fast::FixedState` and under `ahash::RandomState`
(`cargo --release`), and against Clever's own `Map`. As in §17.1.1 every row builds the map
first (`lookup`: n lookups, half hits; `remove`: every key in another order; `iterate`: 10
full iterations; `bytes`: 16-byte `Bytes` keys, n insertions and n lookups).

| op | n | fold | sip | Map | Rust sip | Rust foldhash | fold / foldhash | sip / Rust sip | Map / fold |
|---|---|---|---|---|---|---|---|---|---|
| insert | 10^4 | 0.161 ms | 0.202 ms | 0.639 ms | 0.250 ms | 0.086 ms | 1.87 | 0.81 | 3.97 |
| insert | 10^5 | 1.54 ms | 1.96 ms | 8.29 ms | 2.17 ms | 0.910 ms | 1.69 | 0.90 | 5.38 |
| insert | 10^6 | 22.2 ms | 27.7 ms | 111 ms | 31.7 ms | 13.7 ms | 1.62 | 0.87 | 5.00 |
| lookup | 10^5 | 2.19 ms | 2.95 ms | 13.5 ms | 3.26 ms | 1.37 ms | 1.60 | 0.91 | 6.17 |
| lookup | 10^6 | 27.5 ms | 37.7 ms | 193 ms | 44.5 ms | 17.1 ms | 1.60 | 0.85 | 7.00 |
| remove | 10^5 | 2.75 ms | 3.51 ms | 24.9 ms | 3.81 ms | 1.87 ms | 1.47 | 0.92 | 9.06 |
| remove | 10^6 | 33.5 ms | 43.4 ms | 328 ms | 50.5 ms | 22.1 ms | 1.51 | 0.86 | 9.78 |
| iterate | 10^5 | 2.18 ms | 2.47 ms | 9.15 ms | 3.33 ms | 2.10 ms | 1.04 | 0.74 | 4.20 |
| iterate | 10^6 | 38.8 ms | 43.0 ms | 130 ms | 50.4 ms | 32.2 ms | 1.21 | 0.85 | 3.34 |
| bytes | 10^5 | 4.33 ms | 5.93 ms | 30.7 ms | 5.54 ms | 3.72 ms | 1.16 | 1.07 | 7.08 |
| bytes | 10^6 | 120 ms | 149 ms | 620 ms | 105 ms | 66.7 ms | 1.79 | 1.42 | 5.18 |

(ahash is 2–15% slower than foldhash on every row; the full table, 10^3 included, is what
`run.sh` prints.) With SipHash-1-3 on both sides the Clever map is 0.7–0.9× Rust's default
`HashMap`; against hashbrown with foldhash it is 1.5–1.9× for insertion, lookup and
removal, at parity to 1.2× for iteration, 1.1–1.8× with byte-string keys; it is 3–10×
faster than the B+tree `Map`. The row of a 10^5-key insertion into a reserved table (no
growth), timed alone, is 2.3× hashbrown: the gap is in the insertion path, and it is code
generation, not the algorithm:

- **Copy-on-write checks on every write.** Each `b[i] = v` reloads the buffer's handle and
  checks `rc == 1 && len <= cap` (Lower's inline fast case of `reserve`), so an insertion
  pays it three times (control word, header word, entry). A Flow fact "this block is
  unique and its length unchanged since the last write to it in this function" (no `share`,
  call or store of the handle in between) would keep the first check and drop the others.
- **Bounds checks the table's invariant implies.** `ctrl[6 + g]` with `g <= groups - 1`,
  `ents[8g + j]`: every access is checked, because the relation `ctrl.len == 6 + groups`,
  `ents.len == 8 · groups` lives in no type. Record invariants (a `requires` over fields,
  proven preserved, once the kernel has loop invariants) would let the linear engine
  remove them.
- **No uninitialised slots.** The first insertion and every rebuild fill all `8 · groups`
  entries (16 bytes each for `U64` → `U64`) before use; hashbrown writes only the control
  bytes. An unsafe `Buf.reserveUninit` with a written-before-read discipline (§11.4) would
  remove that traffic.

One of these is done (2026-11-16): the copy-on-write facts of §2.13 leave one check per
buffer per insertion (`ctrl` in `setCtrl`, `ents` at the entry). The uninitialised slots
were tried and reverted the same day: `fillSlots` grew `ents` with
`unsafe { resizeUninit(n, f) }` (§2.2), but `HashMap`'s fields are public `val`s, so safe
code can read `m.ents[s]` for every slot; the interpreter and the Lean model filled the
slots with the first entry while compiled code left zeros, or entries from before a
`clear` (removed data), so safe code got different results per target
(`tests/cases/hashmap_slots_public`). Doing it soundly needs the slots out of safe reach:
field visibility (`private val`) or a slot type that safe code cannot read. Done
2026-11-17: the fields are private (§8.1) and the slots are unwritten again (Layout above).

The bounds checks the table's shape implies stay (2026-11-16, stream `perf-containers`),
although kernel-proven invariants and `ensures` now reach the fact engine (§9.7, *Kernel
facts*). Two things stand in the way, the first one of soundness:

- **The shape is no fact of the type.** `ctrl.len == 6 + groups` and `ents.len == 8 · groups`
  (or `0`, before the first insertion and after `clear`) hold for every map the methods
  build, but the fields were public then (private since 2026-11-17, below), so safe code
  could break them (`m.ctrl.push(0)`); a
  method cannot assume them, only check them. Checked as a `requires` of the probe (the
  caller pays one comparison per term per call), they replace about as many checks as they
  add at this load (one group probed, about one tag match per lookup). Record invariants need
  field visibility first, as the uninitialised slots do.
- **The probe loop is not provable yet.** Even with that `requires`
  (`groups >= 1 && groups < 2^32 && t.ctrl.len == 6 + groups && t.ents.len == groups << 3`)
  and the invariant `g < groups && t.ctrl.len == 6 +% groups && t.ents.len == groups << 3 &&
  groups < 2^32` on the outer loop, the kernel proves the inner (tag-matching) loop's
  invariant in 0.3 to 0.5 s but not the outer one's step: `simp` leaves the case where the
  inner loop found the key unreduced, with the goal
  `(#2(scanGroup$loop$4(..).0).as#0 < groups)` when the inner loop's answer is a state, and
  `(L.as#1, probe$12(L.as#1, ..)).1 is #0` (`L` the inner loop's call) when it `return`s:
  the payload of a loop's answer is not shown to evaluate, so the constructor test is not
  decided. With `ctz` in the slot index (`lowestSlot`) the same attempt ran out of memory (over
  4 GB in 17 s); `m & 7` stood in for it in these attempts. `lib/std/src/collections/hashmap.clvr` is
  unchanged.

**Benchmark after the container optimizations** (2026-11-16, stream `perf-containers`):
fold / Rust foldhash, `bench/hashmap/run.sh 7` at load 0.8–1.1, and a same-session A/B of
the generated C of `bb79b22` against this branch (load 1.3, best of 7, alternating):

| op | 10^3 (`run.sh`) | 10^4 | 10^5 | 10^6 | A/B 10^4 / 10^5 / 10^6, before → after |
|---|---|---|---|---|---|
| insert | 2.26 | 2.09 | 1.63 | 1.59 | 2.29 / 1.68 / 1.62 → 2.15 / 1.63 / 1.60 |
| lookup | 1.75 | 1.84 | 1.49 | 1.57 | 1.74 / 1.58 / 1.59 → 1.74 / 1.49 / 1.58 |
| remove | 1.57 | 1.58 | 1.39 | 1.39 | 1.70 / 1.47 / 1.52 → 1.59 / 1.40 / 1.43 |
| iterate | 1.67 | 0.99 | 1.01 | 1.19 | 1.14 / 0.99 / 1.19 → 1.14 / 1.00 / 1.18 |

The copy-on-write facts of §2.13 gain 2–6% on insertion, lookup and removal (removal most:
one check instead of two); sip / Rust sip is 0.71–0.94 (bytes 1.35 at 10^6). The 1.4–1.6×
gap to hashbrown stays: the shape bounds checks above (removing all of them would gain at
most 5–12%, measured with every bounds trap made unreachable), the filled slots, and growth
by allocate-copy-free instead of `realloc`. `bench/scoreboard.py --guard` on the SHA-2,
BLAKE2b, SHA3 and ML-KEM rows shows no change (0.986–1.004×, all ties, load 1.2–1.9).

**Benchmark after private fields and the rebuild** (2026-11-17, stream `std-alloc-hashmap`).
Changes: the private-field layout above (no header loads or bounds checks to hash and
probe), unwritten entry slots, a rebuild that probes the new table in local buffers
(no per-item first-entry test, one copy-on-write check per buffer), an insertion that reads
the control word once and touches the growth counter only when the slot was EMPTY,
`eraseAt` reading and writing the control word once, `Buf` growth by `hrealloc` (§2.4) and
8-byte key comparison (§2.2). Host Apple M5 Max, 1 thread, the bench lock held, load 17–32
(other streams building; above 10 throughout, so measured anyway: absolute times are
inflated about 1.8× against the quiet table above, ratios less so). Competitors: Rust
1.98.1 `std::collections::HashMap` with SipHash-1-3, foldhash, ahash and FxHash, and the
hashbrown 0.16 crate with foldhash and FxHash, all with fat LTO and one codegen unit;
`best` is the fastest fast-hasher configuration of each row.

Same-session A/B (`HashMap<U64, U64>` FoldHasher; before = main 2187d47's compiler and
`lib/std`; best of 7 per run, 4 alternating rounds, against hashbrown + FxHash):

| op | 10^4 after / before | 10^5 | 10^6 | after / hashbrown-fx 10^4 / 10^5 / 10^6 |
|---|---|---|---|---|
| insert | 0.73 | 0.69 | 0.72 | 1.25 / 1.17 / 1.16 |
| lookup | 0.70 | 0.76 | 0.70 | 1.24 / 1.22 / 1.23 |
| remove | 0.84 | 0.88 | 0.74 | 1.48 / 1.59 / 1.26 |
| iterate | 0.73 | 0.76 | 0.80 | 0.78 / 0.70 / 0.95 |
| bytes (16-byte keys) | 0.84 | 0.80 | 0.87 | 1.08 / 1.22 / 1.39 |
| reserved (no growth) | 0.76 | 0.79 | 0.84 | 1.82 / 1.83 / 1.65 |

`bench/hashmap/run.sh 7` in the same session, Clever FoldHasher over the best Rust
configuration (fold / best) and both SipHash-1-3 (sip / Rust sip):

| op | fold / best 10^3 / 10^4 / 10^5 / 10^6 | sip / Rust sip 10^4 / 10^5 / 10^6 |
|---|---|---|
| insert | 1.31 / 1.20 / 1.20 / 1.07 | 0.93 / 0.69 / 0.79 |
| lookup | 1.14 / 1.21 / 1.43 / 1.46 | 0.87 / 0.66 / (a load spike) |
| remove | 1.38 / 1.66 / 1.55 / 1.56 | 0.83 / 0.92 / 0.84 |
| iterate | 1.38 / 0.73 / 0.76 / 1.01 | 0.74 / 0.59 / 0.97 |
| bytes | 0.82 / 1.08 / 1.56 / 1.76 | 0.77 / 1.02 / 1.93 |
| reserved | 1.67 / 1.79 / 1.78 / 1.28 | 0.67 / 0.66 / 0.57 |

Rerun (2026-11-17 07:00, same binaries, bench lock held, load 170–190: the load stayed
above 10 for the 10-minute wait, so measured anyway; `bench/hashmap`, best of 7 per process,
4 rounds alternating forward and reverse order, every Rust configuration in each round;
`best` = the fastest of std with foldhash, ahash, FxHash and hashbrown 0.16 with foldhash,
FxHash, named per row in `docs/perf/HASHMAP.md`). FoldHasher after / before and after / best:

| op | after / before 10^4 / 10^5 / 10^6 | after / best 10^4 / 10^5 / 10^6 | SipHash after / Rust sip 10^4 / 10^5 / 10^6 |
|---|---|---|---|
| insert | 0.62 / 0.68 / 0.67 | 1.24 / 1.18 / 1.12 | 0.86 / 0.72 / 0.56 |
| lookup | 0.81 / 0.78 / 0.73 | 1.59 / 1.29 / 1.21 | 0.87 / 0.71 / 0.63 |
| remove | 0.84 / 0.81 / 0.77 | 1.64 / 1.64 / 1.29 | 0.96 / 0.89 / 0.73 |
| iterate | 0.69 / 0.77 / 0.81 | 0.73 / 0.81 / 1.03 | 0.57 / 0.66 / 0.71 |
| bytes | 0.86 / 0.89 / 0.87 | 1.09 / 1.61 / 1.42 | 1.11 / 1.07 / 1.03 |
| reserved | 0.74 / 0.82 / 0.61 | 1.79 / 2.06 / 1.56 | 0.90 / 0.73 / 0.63 |

Both runs agree: after/before 0.6–0.9 on every row, FoldHasher 1.1–1.3× the best Rust
configuration on insert and lookup at 10^5–10^6 and 1.3–1.6× on remove, ahead on iteration,
and SipHash ahead of std's SipHash except on `bytes` (a tie). The `lookup` and `remove` times
include building the map: the lookup phase alone at 10^6 retires 60 M instructions against
hashbrown + FxHash's 42 M, the removal phase 99 M against 59 M.

Quiet rerun (2026-11-17 08:51, bench lock held, load 7–12, the lowest of the three runs;
the same method, with the final runtime of §2.4, which changes only large `Buf` growth;
the HashMap code is unchanged):

| op | after / before 10^4 / 10^5 / 10^6 | after / best 10^4 / 10^5 / 10^6 | SipHash after / Rust sip 10^4 / 10^5 / 10^6 |
|---|---|---|---|
| insert | 0.62 / 0.69 / 0.66 | 1.16 / 1.17 / 1.04 | 0.63 / 0.63 / 0.62 |
| lookup | 0.68 / 0.80 / 0.71 | 1.28 / 1.20 / 1.16 | 0.68 / 0.72 / 0.65 |
| remove | 0.69 / 0.82 / 0.75 | 1.26 / 1.66 / 1.24 | 0.73 / 0.86 / 0.69 |
| iterate | 0.70 / 0.77 / 0.81 | 0.75 / 0.76 / 0.95 | 0.64 / 0.59 / 0.71 |
| bytes | 0.83 / 0.86 / 0.85 | 1.06 / 1.16 / 1.51 | 0.85 / 0.89 / 1.20 |
| reserved | 0.76 / 0.83 / 0.80 | 1.96 / 1.80 / 1.64 | 0.78 / 0.65 / 0.76 |

It agrees with the loaded runs: FoldHasher insertion at 10^6 is a tie with the best Rust
configuration (1.04), and insertion and lookup at 10^4–10^5 are 1.16–1.28×. Remove is
1.24–1.66×, reserved insertion 1.64–1.96×, and `bytes` at 10^6 1.42–2.09× across the three
runs. That last row is memory-bound (100–150 ms) and the noisiest. SipHash beats std's SipHash on every row
except `bytes` at 10^6, which the runs put anywhere from a tie (1.03) to a loss (1.20, 1.35).

**Field shadows do not reach the HashMap** (2026-11-18 01:20, stream `perf/field-facts`;
§2.13). Same-session A/B at `HashMap<U64, U64>` FoldHasher, before = main `24c56b80`, best
of 7 per process, 4 alternating rounds against std + FxHash and hashbrown 0.16 + FxHash
(load 12–15, the lock held): before and after retire the same instructions per item at
10^6 (reserved 134.3 / 134.3, insert 249.9 / 249.8, lookup 303.4 / 303.7, remove 342.8 /
343.3; hashbrown + FxHash 68.2, 136.5, 179.9, 197.4, as 20-run process totals) and take the
same time (Clever / hashbrown + FxHash at 10^4 / 10^5 / 10^6: reserved 1.58 / 1.64 / 1.47,
insert 1.04 / 1.02 / 0.99, lookup 1.05 / 1.05 / 1.12, remove 1.11 / 1.50 / 1.13). Why: in
the hot functions (`set`, `findOrFree`, `insertFree`, `eraseAt`) the record is the `&mut
this` parameter, whose fields clang already forwards across the stores into the table's
blocks (a `restrict` parameter against a freshly loaded handle), and its fields are handles
and a mask that those functions never store to; in the benchmark loops the record is only
passed on. Two earlier variants of the pass did reach it and made it worse (shadows of
handles: +3% instructions per insertion; a reload after every call: +3%), and were replaced
(`docs/perf/HASHMAP.md`). What separates the HashMap from hashbrown is unchanged: the
checks of the table above (a sixth to a quarter of the instructions, under 5% of the
cycles for the bounds checks) and the shape of the generated code. Record invariants for
the bounds checks are designed in §2.13 and not built.
The review's independent run (load 11–12) gave insert 1.16 / 1.08 and lookup 1.24 / 1.18 at
10^5 / 10^6, and reserved 1.84 / 1.67.

Instructions retired at 10^6 (`/usr/bin/time -l`, 5 runs, load-independent): insert 2.07 G
→ 1.35 G (Rust foldhash 0.79 G), lookup 2.39 G → 1.64 G (1.01 G), remove 2.55 G → 1.85 G
(1.12 G), reserved 0.92 G → 0.73 G (0.40 G). What is left: every `ctrl[..]` and `ents[..]`
access keeps its bounds check and every write its copy-on-write check. One run at 10^6
with every bounds trap of the generated C replaced by `__builtin_unreachable()`: insert
309 M → 264 M instructions, reserved 170 M → 159 M; with the copy-on-write tests also
forced true and the overflow traps gone: 238 M and 142 M (hashbrown + FxHash: 189 M and
99 M), so the checks are a sixth (reserved) to a quarter (insert) of the instructions and the rest is the shape of
the generated code (register spills in `set`, which is not inlined into its caller even
when forced, with no measurable change). Insertion into a reserved table retires 1.7× the
instructions of hashbrown + FxHash (170–173 M against 99–103 M, reproduced exactly by the
review), but it is not simply instruction-bound: an earlier statement here that both run at
2.8 instructions per cycle, so that the cycle ratio is the instruction ratio, was wrong (its
own cycle ratio, 258 M / 132 M = 1.95, is not 1.72), and an independent 5-run check gave
IPC 2.5–3.7 for Clever and 1.9–2.8 for Rust, cycle ratios from 1.0 to 1.9. Fewer
instructions should still help, but by an amount that only measurement will tell. Growth and lookups at
10^6 are closer to memory-bound (insert: 425 M cycles against 399 M); the 32-byte header and the 32-byte minimum capacity of each `Bytes` key
(64-byte blocks against Rust's 16-byte `Vec` allocations, so 4× the key memory at 10^6);
FoldHasher's finalizer (a multiply and two xor-shifts more than foldhash; its outputs are
pinned by `tests/cases/std_hash`); and the two buffers (hashbrown's buckets and control bytes
are one allocation). Raw tables: `docs/perf/HASHMAP.md`.

**Compiler changes made for this section** (each with its tests, all targets):

- **`r.f[i] = v`** (`Elab.elabBufFieldLValue`): an element of a `Buf` field of a record
  held in a `var` or a `&mut` parameter (or a field of such a field, generic records
  included) is assignable, as `r.f.push(v)` already was; record fields themselves stay
  immutable. Lower's `Buf` place makes the block unique first (copy-on-write holds).
  `tests/cases/heap_field_write`.
- **Trait methods with type parameters of their own** (`Core/Traits.lean`, `Core/Mono.lean`,
  `Backend/LeanModel.lean`): `fun <H: Hasher> hash(&this, h: &mut H)` in a trait; the impl
  method has the same type parameters by name (error otherwise); Mono maps
  `Hash.hash<U64, Fold>` to the impl's generic method at `H = Fold` (plain and generic
  impls); the Lean class field is polymorphic in `H` with its instances, a call at a
  concrete head inside a generic body names the impl's generic directly (and depends on
  it), and plain instances come as early as their methods. A default body for such a
  method is not built (an error). `tests/cases/poly_trait_method_generic`,
  `err_poly_trait_method_tparams`, `err_poly_trait_method_default`.
- **`@derive(Hash)`** (`Core/Derive.lean`); `err_derive_unknown` now derives `Default`.
- **The Flow inliner never inlines `clv$buf$reserve`**, the slow path of a `Buf` write (it
  inlined a copy at every write, which pushed callers past LLVM's inlining threshold). C
  changes only where a `Buf` is written (`lib/crypto/src/hash/blake2b.clvr`, `ed448`, `bench/map` among
  `lib/crypto`, `examples` and the benches); speed guard on `blake2b-*` against main: same
  (1.006×, 0.998×, 0.997×); `bench/map` (§17.1.1) is as fast or faster on every row. The
  trust goldens of `blake2b` and `ed448` record fewer scheduled regions (the slow path's
  regions are gone).

**Not built.** `HashMap` ↔ `Map` conversions in the library (a `Map<K, V>` whose value is a
type parameter is not supported yet, §2.13; the laws build both in concrete code); the
`==` operator on maps (`==` on a heap record is not built, §2.3, and does not dispatch to
the `Eq` impl: use `sameAs` or `Eq.eq` through a bound); 16-lane SIMD groups; DoS
resistance of `FoldHasher` (it is seeded, not a pseudorandom function: use `hashMapSip` for adversarial
keys); the inverse of SipRound as a law (stated, it unfolds four rounds into one term that
the word kernel does not finish; the round's equality with the paper is proven instead);
`Hash` for `I128`, tuples, floats, `Option`; shrinking the table; laws over the compiled
tables proven (tested, above).

**HashMap hot path** (2026-11-18, `perf/hashmap-hot`). The map now holds the
growth budget and tombstone count in private scalar fields updated through
the in-place record copy of §2.13. The control buffer holds one byte per slot,
with its group count derived from its length. Probes load eight control bytes
at a time with checked `loadLe64`, and insertion and removal write one checked
byte. An insertion decides whether to rebuild before the byte store can
detach the control buffer. Probing checks the first group before calling the
multi-group continuation. An empty byte ends the probe after any matching
tags have been compared, even if an earlier group offered a tombstone.
The group order and growth policy are the same as above. The slot allocation
continues to use the existing `resizeUninit` path and full-slot reads.

In a same-host alternating run on the Apple M5 Max, both sides used the
worktree compiler, with the archived base library (`9bc6b433ed16`) as before.
Against the faster of hashbrown 0.16 with foldhash or FxHash, Clever's
before → after ratios at 10^5 / 10^6 were insertion 1.038 → 0.928 / 0.911 → 0.875,
reserved insertion 1.637 → 1.203 / 1.556 → 1.076, lookup 1.094 → 1.086 /
1.099 → 1.109, and removal 1.434 → 1.466 / 1.131 → 1.058. Reserved insertion
at 10^6 retired 164.5 → 120.3 M instructions (101.2 M for hashbrown + FxHash).
The shared-table workload at 10^6 took 7.302 → 5.742 ms. Byte keys at 10^5
went from 0.904× to 0.887× and at 10^6 from 1.292× to 1.250×. Full results
and rejected variants are in `docs/perf/HASHMAP.md`. `tests/cases/std_hashmap_share`
covers growth, removal, heap value replacement, clear and tombstone reuse
across snapshots.

**Branch-free erase** (2026-11-22, `feat/v01-sweep`). `eraseAt` moves both counters, the
growth budget by `e` and the tombstones by `1 - e` (`e`: the slot's group still has an
empty byte), instead of branching on the table's contents. Paired against f2cd19cb, 11
rounds: removal at 10^5 0.712× of before (11/11), from 1.458× to 1.038× the faster
hashbrown (FxHash); every other row runs the same code (insertion 0.94 / 0.92× hashbrown
at 10^5 / 10^6, iteration 0.75 / 0.90×, lookup 1.01 / 1.07×, removal at 10^6 1.14×,
reserved insertion 1.22 / 1.07×, byte keys 1.30 / 1.59×). The table, what was tried and
what is left are in `docs/perf/HASHMAP.md`.

**Change log.**
- 2026-11-15: §17.11 added (stream `std-hash`): `hash.clvr`, `hashmap.clvr`, the four
  compiler changes above, `bench/hashmap`.
- 2026-11-17 (stream `std-alloc-hashmap`): private fields (§8.1) and the layout above;
  unwritten entry slots; the rebuild, insertion and removal paths; `keyAt`/`valueAt`
  require a full slot; `probe_covers_1/2/4` corrected (they evaluated 16 groups) and
  `tri_distinct_pow2`, `ctrl_byte_read` added (proven); the benchmark above (0.69–0.88× of
  before on every row; 1.07–1.8× the best Rust configuration except iteration);
  `tests/cases/hashmap_slots_public` replaced by `hashmap_slots_hidden` (the same scenarios
  through the public surface, expected values from `tests/models/expects/hashing.py`) and
  `err_hashmap_private`, since no other file can read the slots now.
- 2026-11-17, after review (stream `std-alloc-hashmap`): `tri_distinct_pow2_18` (proven,
  covers the 10^6-key tables); the instruction-bound remark corrected; the quiet rerun
  above; `Buf` growth policy (§2.4) fixes the in-process regression of plain `realloc`.
- 2026-11-18 (stream `perf/hashmap-hot`): scalar counters, byte control stores, first-group probing and shared-table coverage.
- 2026-11-22 (`feat/v01-sweep`): branch-free counters in `eraseAt`; the benchmark above.

### 17.12 System I/O: `lib/std/src/io/io.clvr`, `path.clvr`, `log.clvr`

Owner: `std-sys`. Motivation: a long-running server (a database, a network node) written
entirely in Clever. The capabilities are §4.4 (amended 2026-11-15); these modules build on
them and are pure Clever over trait parameters, so they run on every target over streams in
memory.

- **`io.clvr`.** Traits `Read { readSome(h, buf) }` and `Write { writeSome(h, src) }` with
  impls for `Fs`, `Net`, `In` (read) and `Out` (write), and `MemStream` (bytes as a stream,
  at most `chunk` bytes per call, for short reads and writes). `BufReader` (`bufReader(h)`,
  `bufReaderWith(h, cap)`): `read`, `readUntil(byte)`, `readLine` (keeps the `\n`),
  `readExact(n)`, `readAll`; `BufWriter`: `write`, `flush`; `writeAll` loops over short
  writes and stops at `fsFail` / `netAgain` with the count written. The stream is an
  argument of every call (`r.readLine(fs, line)`): a record cannot hold a capability.
  For stdin, `lineReader()` creates a 64 KiB `LineReader`. Its `next(inp, line)` replaces
  the destination, keeping LF and accepting an unterminated final line. `stdoutWriter()`
  creates a 64 KiB `BufWriter`. Flush before waiting for a reply and at the end.
  Errors are the stream's answers (`fsFail`, `netAgain`), never traps. Standard streams answer
  `fsFail` too (unreleased; before, a failed read of `In` was its end and a write to `Out`
  always succeeded): `In` when `In.error` is not 0, `Out` when `Out.error` is not, which it
  asks after every write. `LineReader.next` answers false on an error. Also
  `Args.envString`, `dateTimeOfNanos(ns)` and `Clock.wallDateTime()` (the wall clock as
  §17.6's `DateTime`). Loops are bounded (by the input, or a budget of 2^64 - 1 steps), so
  everything is in the logic fragment.
- **`path.clvr`.** `pathJoin`, `pathParent`, `pathFileName`, `pathExtension`, `pathStem`,
  `pathComponents`, `pathIsAbsolute`, `pathNormalize` (drops empty and `.` components,
  resolves `..` lexically, never above the start: a leading `..` is dropped) and `pathToFs`
  (the normalized path as an `Fs` path, or null). Rust's `std::path` conventions where they
  agree.
- **`log.clvr`.** A crash-safe record log over a trait `Store` (impls: `Fs`, and `MemDisk`, a
  file system in memory that loses every change after a budget of units: one per created
  or truncated file, per byte written, per rename). Records are framed `len (u32 LE),
  CRC-32 of the len's bytes and the payload (u32 LE), payload`; `commit` syncs, writes the
  committed length and its CRC to `B.tmp`, syncs it, renames it over `B.ptr`, syncs the
  directory; `logOpen` keeps the whole valid records inside the committed length and
  truncates the file after them (a torn tail and uncommitted records go).

**Buffered I/O (2026-11-18, branch `perf/io-text`).** `MemStream` overwrites in place
and appends only the suffix that grows the stream. `BufReader` refills in place, searches
only the valid bytes, and appends or copies contiguous ranges. A successful `BufWriter.flush`
keeps the existing storage for reuse. On partial success it retains the unwritten suffix in
order. Construction reserves up to 64 KiB while keeping the requested flush threshold.

Seven alternating rounds on the Apple M5 Max host (`bench/io/run.py`, the same cached compiler
for both libraries, base `43dc4840`). Each round writes one million 13-byte records or reads
one million 60-byte lines. Ratios are median paired Clever time divided by Rust time.

| Workload | Rust | Before | After |
|---|---|---:|---:|
| Memory writes | `BufWriter<Vec<u8>>` | 108.31× | 1.35× |
| File writes | `BufWriter<File>` | 12.88× | 1.13× |
| Memory reads | `BufReader<Cursor<_>>::read_until` | 9.41× | 0.63× |
| File reads | `BufReader<File>::read_until` | 7.65× | 0.68× |
| Memory reads | `BufReader<Cursor<_>>::lines` | 3.31× | 0.23× |
| File reads | `BufReader<File>::lines` | 3.12× | 0.30× |

On Node, reading 64 KiB of 60-byte lines from memory went from 854.8 to 180.8 µs
(`bench/text/js/run.py --scans`, five alternating rounds).

**Proven, tested.** No law here is proven: the Clever kernel's fragment is scalar (§9.7:
no strings, buffers or run-time loops), and loop invariants are another stream's (§9.7);
until they land these are tested `law`s, `clever test` (tests/std/run.sh), plus the chosen
and exhaustive inputs of the cases below on every target.

| law | statement | status |
|---|---|---|
| `path_normalize_idempotent` | normalizing twice is normalizing once | tested |
| `path_normalize_clean` | no empty, `.` or `..` component; absolute stays absolute | tested |
| `path_join_parent_name` | a normalized path is `join(parent, fileName)` | tested |
| `path_stem_extension` | `stem + "." + ext` (or `stem`) is the file name | tested |
| `path_join_name` | joining a name gives that file name and that parent | tested |
| `path_components_join` | the components, joined, are the normalized path | tested |
| `path_to_fs`, `path_laws_seeded` | `pathToFs` is accepted by `Fs`; all of the above over seeded paths of `a b . /` | tested; every path of up to 6 characters over `a . /` in `std_path` |
| `io_lines_concat`, `io_lines_seeded` | the lines read, concatenated, are the stream (any chunk, any buffer) | tested |
| `io_exact_rest` | `readExact(n)` then `readAll` is the stream | tested |
| `io_writer_concat`, `io_write_all` | buffered or `writeAll` writes leave exactly the bytes | tested |
| `io_mem_overwrite_ref` | a memory write overwrites and extends like scalar byte writes | tested |
| `log_crash_recovers` | after a crash after any number of units, recovery gives exactly the records committed before it, and the log takes a new commit | tested; every crash point of eight workloads in `std_log`; a mutant recovery that ignores the pointer is refuted |

**Tests.** `tests/cases/std_path.clvr`, `std_io_buf.clvr`, `std_log.clvr` on interp, C, wasm,
JS and Lean, expectations from `tests/models/expects/sysio.py` (Python string code for
paths; the records independent of chunking; a Python model of the disk, the cost rules and
recovery with zlib's CRC-32 for the log: it agrees with Clever on the number of crash
points and on the records recovered summed over all of them). `tests/io/sys.sh` (§4.13)
for the capabilities on the three hosts.

**Change log.**
- 2026-11-15: §17.12 added (stream `std-sys`).
- 2026-11-18 (branch `perf/io-text`): in-place buffer updates, partial-flush retry coverage
  and paired buffered I/O measurements.



### 17.13 Base64: `lib/std/src/base64/base64.clvr`

RFC 4648 §4: the standard alphabet with `=` padding.

| Function | Result |
|---|---|
| `base64Encode(b: &Bytes): String` | the encoding: 4 characters per 3 bytes, the last group padded |
| `base64Decode(t: &Bytes): Bytes?` | the bytes, or null unless `t` is an encoding: length a multiple of 4, characters of the alphabet, `=` only as the last one or two, the bits the padding leaves unused 0 (strict, as the `base64` crate's `STANDARD` engine; so each byte string has exactly one encoding) |

Encoding reads six bytes with one 8-byte load and writes eight characters with one 8-byte
store through a table of the 4096 character pairs; decoding reads eight characters through
a table of their 6-bit values, where a byte outside the alphabet is all ones, so bits 24-31
stay set after its shift by 0, 6, 12 or 18 (one test for the whole input), and writes six
bytes with one store. Both run in vectors first, 48 bytes and 64 characters at a time (the
paragraphs dated 2026-11-17 below); these scalar loops finish the rest. **Fixed 2026-11-17** (review finding): the marker was 0x1000000, which
the shifts by 12 and 18 pushed out of 32 bits, so a bad byte at offset 0 or 1 of any group
but the last decoded as 0 (`!AAAAAAA` gave six zero bytes): decoding was not strict.

**Laws** (tested, not proven: `clever test`, and on chosen inputs on every target by
`tests/cases/std_base64.clvr`'s `laws`): `base64_roundtrip` (decode after encode gives the
bytes back), `base64_canonical` (a text that decodes is the encoding of what it decodes
to), `base64_ref` (the table encoder writes what a bit-group-at-a-time reference writes).
**Tests**: `tests/cases/std_base64.clvr` on interp, interp-spec, C, wasm, JS and Lean: RFC
4648 §10's vectors, all 256 byte values, 119 decoding cases (bad lengths, padding inside,
non-canonical last bits, bytes outside the alphabet, the URL alphabet, and `!`, 0x80, 0xff
or `=` at every offset of every group but the last in texts of 2, 3 and 4 groups, 48 of
which the old marker decoded) against Python's `base64` (a text is valid exactly when it
re-encodes to itself); `tests/std/textcheck`'s `base64 one byte changed`: 2·10^5 encodings
of random bytes with one byte replaced, each checked with `base64_canonical` (the old
marker fails 55,396).

**Benchmark** (`bench/text/run.py`, 1 MiB of random bytes, 1 thread, after the fix, load
8.6): encode 200 us, decode 313 us: 0.82 (9/9, a win) and 1.29 of the `base64` crate 0.22.1
(`STANDARD`), 2.42 and 2.64 of `base64-simd` 0.8.0 (NEON), for the reason at the end of
§17.2.1. (The first run, load ~40: 0.94 and 1.29; decode 1.04 once at load ~31.)
**Since 2026-11-17 (evening)** encoding takes 48 bytes to 64 characters at a time in vectors
(`b64Encode48`: `deinterleave3`, four `lookup64`, `interleave4`, from `bench/base64`), the
scalar loops finishing the rest: 189 -> 57 us (5 rounds, load 11), **0.25** of the `base64`
crate and **0.74** of `base64-simd` (5/5, a win; was 2.43). Decoding is unchanged (1.29 and
2.7): it needs the inverse primitives (`deinterleave4`, `interleave3`).
**Since 2026-11-17 (night, branch `perf/base64-decode`)** decoding takes 64 characters to 48
bytes at a time in vectors (`b64Decode64`) while the 16 groups are before the last one, so
`=` never belongs to a block and the last group and what the blocks leave go through the
scalar loops, unchanged. A block is `deinterleave4` (the first to fourth characters of the
16 groups; SPEC-v1 §7.1), each character's 6-bit value by two `lookup64` (the characters
below 64 in one table, 64 to 127 in the other with the index `c ^ 64`; a lookup beyond a
table gives 0, an entry outside the alphabet is 128), the three bytes `(a << 2) | (b >> 4)`,
`(b << 4) | (c >> 2)`, `(c << 6) | d`, and `interleave3`. The values and the characters
themselves (a byte of 128 or more is beyond both tables) are or-ed into one vector across
the blocks, and its bit 7 is tested once after them: a character outside the alphabet in any
block gives null, as before; nothing is assumed and no check was removed (the block loop is
`chunksExact` over both buffers). On NEON the loop is one `LD4`, eight `TBL`, one `ST3`.
Same runner, 7 rounds, load 3.3, the pair on one host: decode 310.2 -> **81.2 us**, 1.29 ->
**0.33** of the `base64` crate and 2.68 -> **0.69** of `base64-simd` (7/7, a win); encode
(not changed) 61.4 us, 0.72 of `base64-simd`. Raw data:
`docs/perf/data/text-base64-decode-before.json`, `-after.json` (never committed: neither file
is in the repository's history).
**The JS target** (`bench/text/js/run.py`: `clever js`, Node, 1 MiB, 7 rounds, the pair
alternating): decode 1.83 -> 1.93 ms (**1.06**: the block does two table loads per
character where the scalar loop does one, and `std` has no choice per target), encode 97.8
-> **1.05 ms** (0.011): the vector encoder's `lookup64` was 63 selects per byte there, and a
lookup in a constant table is now one load (SPEC-v1 §7.1), without which the vector decoder
measured 185 ms.
**Tests** added to `tests/cases/std_base64` (602 calls, against Python's `base64`; every
target): texts of 64, 128 and 200 characters and the lengths around one and two blocks with
0, 1 and 2 `=`; each of the 256 byte values inside a block (the byte `c` at offset `c mod
64`); `=` at each of the 64 offsets of a full block; an invalid character at each offset of
the second block; bad characters, padding and unused bits in the groups after the blocks;
the three laws on the long inputs. The decoder was also run on 34,304 texts with one byte
changed with NEON, with `-DCLEVER_NO_HW` and as x86-64 with SSSE3 under Rosetta 2: the same
counts of refused and decoded texts on all three.

**Change log.**
- 2026-11-17: §17.2.1 and §17.13 added (stream `std-text`).
- 2026-11-17 (evening, branch `perf/get-there`): `String.find` and `base64Encode` use
  vectors (§17.2.1, §17.13); `Deque` keeps its head and count as fields (§17.4) through
  §2.13's in-place `r = r.copy(..)`.
- 2026-11-18 (branch `perf/field-facts`): §17.4 deque 1.89 / 1.69 / 1.73 → 1.44 / 1.40 /
  1.34× `VecDeque` with the optimizer's field shadows (§2.13); §17.11 HashMap unchanged by
  them, and why.
- 2026-11-17: review fixes (stream `std-text`): strict Base64 decoding (the invalid-byte
  marker), long-decimal parsing (`ftFromDecimal`'s quotient), and the data kernel refuses a
  slice operation whose argument writes its place (§9, the loop-invariant notes).
- 2026-11-17 (night, branch `perf/base64-decode`): `base64Decode` uses vectors (§17.13);
  `deinterleave4` and `interleave3`, and a constant lookup table as one load on the targets
  without vectors (SPEC-v1 §7.1).
- 2026-11-18 (stream `perf/number-text`): §17.2.1's number rows: F64 text from one
  192-bit product with vector digits, integer text written once, decimal integers and float
  digit runs by words; the laws `f64_fast_schubfach`, `digits16_ref`, `int_parse_in_ref`,
  `f64_parse_in_ref`.


---

## Appendix A. Decisions

Choices this specification makes that the design documents left open, with the reason.

| # | Decision | Why |
|---|---|---|
| A1 | Consensus builds use wasm-c; LLVM trusted until translation validation; direct emitter frozen as an oracle, its proof withdrawn (§0.4) | resolves DESIGN §5 vs the user's freeze; keeps one tuned wasm route |
| A2 | `&Bytes`/`&mut Bytes` keep the v1 slice meaning; owned `Bytes` is `Buf<U8>`; growth through a borrow is `&mut Buf<U8>`; a `&mut` view is created only after making the value unique (§2.2, §2.3) | 192 existing uses keep meaning and ABI (SPEC-v1 §1.2 rule 7); mirrors Rust's `&mut [u8]` vs `&mut Vec<u8>`; COW at view creation keeps `restrict` and the model's `share` = identity valid |
| A3 | Heap values move, with explicit `share()`; capabilities and `Perm` are affine with no `share()`; no partial moves (field reads borrow, destructuring moves all); drops implicit and exact; script mode inserts shares for non-affine types only (§2.3, §7.1) | DESIGN §6 "one owner unless explicitly shared", and "RC only for shared values" falls out; one model value per host resource |
| A4 | RC, COW and growth are Lower-generated Flow; backends add only `halloc`/`hfree`/arena/stack instructions (§2.4) | every backend agrees by construction; the refinement target of §11.4 is Clever code |
| A5 | Resource limits are abstract quantities with specified costs and check points (§2.5) | the only way "every node fails the same way" survives different allocators, stacks and optimisation |
| A6 | No heap allocation in parallel regions (§2.3, §10.4); tasks allocate from their own budgets; only `ActorRef` has an atomic count (§10.2). *As built:* per-task budgets are not built (every task shares the program's heap limit, §10.8), and `ActorRef` has no count (no count is shared between tasks, §10.11) | allocation order would make the `out of memory` point schedule-dependent; non-atomic counts are touched by one thread only |
| A7 | Enum layout fixed, no niche optimisation (§1.3) | layout computable locally and identical on every target and ABI |
| A8 | Smart casts only on immutable names, syntactic scopes (§1.2) | no flow analysis, DESIGN §9.2 |
| A9 | Generic bodies checked once against bounds; first-order local inference; coherence by head-keyed table with orphan rule (§3.2–§3.4) | no search, errors at definitions, deterministic resolution |
| A10 | Lambdas are second-class templates; stored closures defunctionalised (§3.5) | no closure objects or indirect calls; Flow stays first-order |
| A11 | Lean model keeps generics as classes (methods only; laws as separate theorems), with per-instance `.mono` theorems linking the instance printed from Mono's output to the generic (§3.8, §6.3) | laws can be generic, Mono is validated per build, and no unproven law needs `sorry` |
| A12 | Capabilities usable in the logic fragment via state/oracle models, affine, attenuations consuming, `Io` a record of capabilities; only divergence and suspension are program-fragment (§4.2, §4.4) | makes STFs and I/O code provable; one model value per host resource keeps state passing sound |
| A13 | Effectful externs only as capability members; others `pure extern` with a model, an `ensures` with a satisfiability proof (no axiom), or a `requires`-guarded `ensures` axiom whose dependent laws are reported conditional (§4.5, §4.7) | no ambient authority by typing; no axiom can silently make the model inconsistent |
| A14 | `abort` inferred, `@noabort` as a prove-time obligation excluding resource, boundary and host traps, `@noabort(strict)` including them (§4.3) | almost every function can trap (checked arithmetic); writing `abort` everywhere would be noise; the label says exactly what is excluded |
| A15 | Metal AOT through `xcrun metal`/`metallib`; runtime source compile as an option (§5.3) | DESIGN §8 "no runtime JIT"; the toolchain exists on the host |
| A16 | A reduction means a fixed pairwise tree over fixed-size grains, for any `Monoid` with a total `combine`; proven `CommMonoid` laws (with lawful `==`) license the sequential meaning, other bracketings and atomics (§5.4) | deterministic for every thread count with or without proofs; difftest exercises the parallel meaning; non-associative operations such as projective curve addition still work |
| A17 | Floats owned by `gpu`; NaN canonicalised at `toBits`; Metal `F32` exact: the hardware operation with an integer test, else an exact integer routine (§5.7) | determinism across C, wasm, Metal; the test is cheaper than software floats for every op |
| A18 | Definition identity hashes code (including `requires`) and spec separately, locals de Bruijn; the cache key adds resolved impls, used callee facts and proof statuses (§6.4, §6.5) | formatting is identity-neutral, and a cached unit is never stale |
| A19 | Macros return source text, materialised in checked-in `.gen.clvr` files (§7.4) | generated code is reviewed as text; builds stay hermetic; no AST API to stabilise |
| A20 | Maps are sorted arrays in v3.0 behind a stable API and model (§2.9). *Superseded 2026-11-13:* `Map`/`Set` are a B+tree behind the same API and model (§17.1) | simplest correct implementation in Clever; replaceable without changing semantics |
| A21 | Cross-package bodies opaque to proofs, `transparent fun` to unfold (§8.1) | DESIGN §10 modules opaque by default |
| A22 | Kernel interface parametric (`Calculus` class) with a K0 instance that is today's Lean route (§9.2) | lets Gate 1 work start before Gate 0 lands without guessing the calculus |
| A23 | JS via the existing width-generic limb legalization, its 32-bit target renamed `w32` (§11.1) | one set of proofs for JS and the later WGSL; no duplicate legalization file |
| A24 | (removed with §12: a decision about the application port) | — |
| A25 | Foundation lands every wave-1 Core constructor with failing arms in every pass, and moves the Elab and Lower monads out first (F0, F2, F3b) | streams add no constructor that breaks another stream's pass, and hook files avoid import cycles |
| A26 | Boundary validation: enum tags, `Bool` bytes and value-class invariants are checked where values enter from the host (trap `boundary`) or from decoders (`Err`) (§1.2, §1.3) | facts derived from invariants remove checks, so every entry point must establish them |
| A27 | `--trap=return` and `clv_reset` for hosts that keep serving after a trap (§2.4) | the `out of memory` point must not depend on earlier failed requests |
| A28 | Substrate host functions reached through Clever adapters over `@raw` imports (§4.8) | their ABI is not Clever's; the adapter is testable in model mode |
| A29 | Cross-package opacity through the Lean module system (`@[expose]` for `transparent fun`) (§8.1) | `@[irreducible]` can be unfolded by tactics |
| A30 | `Calculus` split from `LawfulCalculus`; K0 is unlawful and trusted (§9.2) | K0 cannot prove `sound` or `consistent` without `sorry` |

## Appendix B. Open risks

| Risk | Why it matters | Mitigation | Status (v0.2.3) |
|---|---|---|---|
| Wave-1 merge pressure on `Elab.lean`, `Parser.lean`, `Lower.lean` and the Core passes | four streams edit the same files | foundation moves the monads out (F0), lands the whole grammar, every wave-1 Core constructor with failing arms in every pass, and the Elab and Lower hook records first (§0.8 F1–F3b); owner files per stream (§0.9) | **Past.** Wave 1 landed without the mitigation: F0, F3 and F3b were never done (§0.8), and `Elab.lean` grew to 9,441 lines. |
| Heap correctness (RC, drop flags, COW) is tested, not proven | a use-after-free in generated code would be a memory-safety bug | interp checks every free, escape and leak on every test; sanitizer builds of C heap tests; refinement proofs (§11.4) | **Open.** Still tested, not proven; the refinement proofs of §11.4 are not built. |
| Abstract stack bound vs real stack | clang frames can exceed the abstract cost | real stack sized at 8x plus `--check-stack` per build (§2.5, §6.6) | **Open.** The mitigation is not built: there is no abstract stack limit, `@limits(stack)` or `--check-stack` (§2.12, §6.10). Only the stack checks of recursive functions exist (§2.5). |
| Lean model gaps: resource traps, program fragment, floats | proofs say nothing about those runs | stated per law in the trust report; lean target reports `skip` with the reason, never pass | **Open.** Floats are still missing from the Lean model, and suspend functions are omitted (§10.11). |
| Gate 0 may change the fragment or state-passing rules | §4.2/§4.6 assume they are sound | kernel stays parametric; if Gate 0 rejects a rule, §4 is amended before E3 lands | **Closed.** The kill criterion did not fire (`docs/spec/GATE0.md`, Verdict). |
| SCALE parity requires traps where DESIGN prefers `Err` | consensus parity wins over style | explicit, commented traps at the entry points that need them | **Accepted** by design. |
| Exact F32 on Metal is slow | the device flushes subnormals, so every F32 operation is tested and may run in software; no `F64` on the GPU | measured (§5.11); the hardware path is kept whenever the test proves it exact; `FastF32` with tolerance tests | **Open.** Measured in §5.11; no change since is recorded here. |
| Translation validation of LLVM output may be infeasible | clang stays in the consensus TCB | feasibility gate with a recorded outcome (§6.8); the decision of §0.4 does not depend on it | **Open.** The T6 feasibility gate was not attempted (§6.10), so clang stays trusted. |
| Template specialisation can blow up code size | one copy per call site | code-size budget (§6.7); Mono instance limit | **Open.** At v0.2.3, `clever c lib/crypto/src/ec/ecdsa.clvr` (from the repository root) prints 295,912 lines of C. |
| Mono `.mono` theorems may be slow for large programs, and the recursive ones need equation-lemma proofs | build time; a generator bug would fail builds | they are checked with the Lean model, per instance, cached by hash (§6.5); the recursive forms are tested in `poly_*` first | **Open.** |
| `Map` is a sorted array with O(n) insert in v3.0 | quadratic for sets of 10^6 or more keys (nullifier or UTXO sets of a future consumer) | the API and Lean model are fixed so a B-tree can replace it without semantic change; a consumer that needs it waits for that replacement. **Closed 2026-11-13:** the B+tree of §17.1 replaced it | **Closed 2026-11-13** (§17.1). |
| Capability rules are stricter than v3's first draft (no `share()` of `Out`, consuming attenuations, `Io` destructured) | some I/O code gets more verbose | the price of one model value per host resource; template forms such as `withUnder` recover the common cases | **Accepted.** |
| Lean module system behaviour may not hide bodies from every tactic | §8.1 opacity would then not be enforced by the kernel | PK2 tests each tactic first; fallback is a `proof_audit` rejection, outcome recorded in §15 | **Tested** on Lean 4.34 (§8.9, `tests/packages/opacity/check.sh`). The models still use sealing in one file. |

## Appendix C. Review log

Two adversarial reviews of the first version (main at 9f56a77): a soundness and
consistency review (S1–S24) and a buildability review (B1–B19 and a list of needs of a
further consumer, Z). Each item: the outcome and where it is fixed, or why it is rejected.

| Item | Outcome |
|---|---|
| S1 one capability as several model values | fixed: `Ty.isAffine`, no `share()` of capabilities, affine collections/derive banned, script mode never shares affine values, consuming attenuations, `Io` as a record, one capability per class per export (§0.8 F2, §2.2, §2.3, §3.6, §4.4, §4.5, §7.1) |
| S2 `&mut` view of a shared buffer skips COW | fixed: every `&mut` view is created after making the value unique (§2.3, §2.8, §11.4); tests in §2.11 |
| S3 arenas leave outer buffers dangling | fixed in the specification: mutating any outer heap place inside an arena is a compile error (§2.6). Arenas themselves are **not built** (§2.12), so neither is this rule |
| S4 `extern.*` axioms can be inconsistent | fixed: `exists by` form with an `opaque` subtype and no axiom; otherwise `requires`-guarded axioms with dependent laws reported `proven (assuming …)` (§0.3 rule 6, §4.7, §6.1) |
| S5 hash and cache key miss dependencies | fixed: `requires` in the code hash; cache key adds inlined callees, resolved impls, used facts' spec hashes and proof statuses, manifest entries; §8.3 no-op narrowed (§6.4, §6.5, §8.3) |
| S6 value-class facts unsound at boundaries; `String` unchecked | fixed: invariants checked at export entry, extern results, decoders, `copy`, `by`, generated code; `String` has `requires isUtf8` (§1.2, §2.2, §3.4, §3.6) |
| S7 `==` in laws may differ from what runs; NaN | fixed: model `==` is the Clever `Eq` method, `BEq` derived only for structural equality, `Eq.lawful`/lawful `Ord` required where relied on, no `Eq`/`Ord` for floats (§1.2, §1.4, §3.4, §3.8, §5.4, §5.7) |
| S8 `once` lambdas can run twice | fixed: a use is a call or a pass, `once` passes only to `once`, no recursive `once` templates (§3.5) |
| S9 partial moves unspecified | fixed: field reads borrow, destructuring moves all fields; example rewritten with `&Chain` (§2.3, §3.1) |
| S10 concurrency vs heap runtime | specified; *as built*, per-task heap counters are not built (one shared counter, atomic under threads, §10.11) and `ActorRef` has no count (§10.11); the rest holds. Specified fix: per-task heap counters, no `share()`/drop of `&` captures in tasks, atomic count for `ActorRef` only, capabilities used by one task, `net.split()` (§2.4, §10.1–§10.3) |
| S11 `@noabort` label | fixed: the label names the excluded resource, boundary and host traps; `@noabort(strict)` for none (§4.3, §4.10) |
| S12 Mono `rfl` theorems | fixed: instances printed from Mono output, equation-lemma proofs for recursion, laws as separate theorems emitted only when proven (§3.8, §6.3) |
| S13 `assume tag == V` hides bugs | specified, **not built** (§1.8): `Inst.refAssert`, interpreter-only, never a fact, in every build difftest runs (§0.8 F4, §1.5) |
| S14 fragment rule contradictions | fixed: `ensures` on `partial fun` is an error; comptime results enter the model as literals; measures may not call their SCC or `partial` code (§3.7, §4.2, §7.3) |
| S15 `Calculus` not instantiable | fixed: `Calculus`/`LawfulCalculus`, `falseTy` a field, consistency relative to allowed axioms, K0 trusted, `fromCore` listed as tested and trusted (§9.2, §9.3, §9.6) |
| S16 opacity not enforced | fixed: Lean module system with `@[expose]`, verified by a test in PK2, `proof_audit` fallback (§8.1) |
| S17 trust report omits components | fixed: runtimes, Metal compiler/driver/GPU, `metallib`, Lean `Float`, LeanModel printer, wasm engine/executor and allocator imports, libc and thread stacks, heap refinement row, both clang identities, per-law axiom dependence and model-only scope (§6.1) |
| S18 Metal floats | fixed: AOT and source math flags, AOT/source agreement test, `F64` rejected in kernels, subnormals measured (§5.7, §5.9) |
| S19 `by` delegation | fixed: only value classes and single-field `data`, results through the checked constructor, laws `tested` when a `requires` exists (§3.4) |
| S20 exported enum tags | fixed: tags and `Bool` bytes validated at the boundary, trap `boundary` (§1.3) |
| S21 §5.4 self-contradictory | fixed: the meaning is the fixed tree with or without proofs; laws only license more (§5.4) |
| S22 Codec tag over 256 variants | fixed: derive rejected (§3.6) |
| S23 Lean `Map` not a subtype | fixed: subtype (§2.9) |
| S24 small errors | fixed: rule 6 cites §4.2; SHA-256 reuses `Clever/Proof/Sha256.lean` (§0.3, §6.4, §6.9) |
| S, WGSL stub note | fixed: rule 3 and §5.8 say the stub stays dormant |
| B1 parallel wave-1 interfaces | fixed: F0 monad moves, all wave-1 Core constructors with failing arms in F2, total `foldExpr`, F3b Lower hooks, more shared files in §0.9 (§0.8, §0.9) |
| B2 generic records, `isHeap` | fixed: `record` gains `args`; `isHeap env`/`isAffine env`; `Eff` derives; Option/Result special case explicit (§0.7, §0.8) |
| B3 reductions vs MSM | fixed: fixed-tree meaning without laws (§5.4) |
| B4 trap and reset contract | fixed: `--trap=return`, `clv_reset` (§2.4, §4.8, §2.11) |
| B5 Substrate ABI | fixed: `@raw` imports and Clever adapters, buffer ownership stated, adapter in the trust report (§4.8) |
| B6 application-port pipeline gaps | moot: §12 removed |
| B7 WGSL leftovers, stale Metal text | fixed then (WGSL and CUDA have been built since: §5.8, §5.12): stub dormant and `clever wgsl` disabled in J1, `.wgsl` renamed `.w32` and `LegalizeLimb` extended, ROADMAP week 4 targets Metal, §0.1 and §5 state that the kickoff is on `main` (§0.1, §5, §5.8, §11.1, ROADMAP) |
| B8 Metal floats, rendering | fixed with S18; floats render as bit patterns (§0.8 F7) |
| B9 `?.` vs `?` | fixed: longest match stated; `?.` on a `Result` is an error suggesting `(e?).f` (§0.8 F1, §1.2). Rejected alternative: making `e?.f` propagate on `Result` would give one spelling two meanings by type |
| B10 coherence breaks `Codec<F>` | fixed: impls keyed by marker arguments; static calls `T.decode` (§3.4) |
| B11 dependency graph | fixed: E3 after B3, structural-recursion tests after D4 (§0.6, §3.10, §3.11) |
| B12 recursive drops overflow the stack | fixed: iterative drops for recursive types, 10^6-deep test (§2.4, §2.11) |
| B13 moving out of a record field | fixed with S9; `for` binds borrows (§2.3) |
| B14 header size ambiguous | fixed: 32 bytes for every block, `size` includes it (§2.4) |
| B15 Mono `rfl` | fixed with S12 |
| B16 capability sharing contradictions | fixed with S1 and S10 |
| B17 export capabilities in model mode | fixed: passed as model values, final value returned as an extra result (§4.5, F6) |
| B18 laws cannot name the post-state | fixed: `Post` record in laws (`.result`, `.after.p`) or `ensures … old(s)` (§4.1, §4.6) |
| B19 `par` parsing | fixed: contextual keyword, at least two components, `pure extern` allowed (§10.4) |
| B19 stack costs before Mono | fixed: computed after Mono (§2.5) |
| B19 `toArray<N>()` | specified: `N` from the expected type, builtin rule (§2.2); **not built** (`unknown method toArray`) |
| B19 `Array<U8>` in §11.4 | fixed: `Buf<U8>` |
| B19 slice getters | fixed: listed on `&Slice<U8>`/`&Bytes` (§2.2) |
| B19 use count | fixed: 192 (§2.2, A2) |
| B19 existing imports and `clever expand` | fixed: migration in PK1; `clever expand --sugar` is specified (§0.1, §0.3 rule 5, §8.1) but **not built** (§3.11) |
| B19 `recMeasure` duplicates `measure` | rejected: kept separate because the rendered text, which expected files compare, names recursion rather than a loop; rationale stated in §0.3 rule 7 |
| B19 heap split at spawn | specified: half of the remaining budget (§10.2); **not built**, since per-task budgets are not (§10.8) |
| B19 `null` branch order | fixed: elaborated after the other branches (§1.2) |
| B tests: Clever-produced goldens | fixed: trust reports, LSP transcripts and `laws --explain` labelled regression goldens (§6.9, §7.6, §7.7) |
| B tests: `mem_limit_*` model, user-monoid oracle | fixed: independent Python model of drops, growth and header (§2.11); Python fold/tree model in `tests/models/expects/gpu.py` (§5.9) |
| Z BLAKE2b parameter block | accepted: `lib/crypto/src/hash/blake2b.clvr` is the full RFC 7693 function with key, salt, personalization and incremental update |
| Z deterministic reduction for MSM | accepted with B3 (§5.4) |
| Z O(log n) map | rejected for v3: the sorted-array `Map` stays (A20); recorded as a risk (Appendix B) because no v3 consumer needs 10^6-key maps. *Superseded 2026-11-13:* the B+tree of §17.1 replaced the sorted array (A20, Appendix B) |
| Z CompactSize `Codec` format | rejected for v3: no consumer named in DESIGN.md, ROADMAP.md or §12; any package can add it as a `Codec` marker with its canonicality law without a spec change |
