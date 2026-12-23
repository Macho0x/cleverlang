# Flow optimizer (`Clever/Flow/Optimize.lean`)

The optimizer runs on Flow, after lowering and before scheduling and legalization, for every
target. Every optimized function is checked by the translation validator (see the end of this
guide); `--no-opt` skips the optimizer and `--opt-off P1,P2,...` turns off single phases
(`inline`, `fold`, `facts`, `linear`, `decide`, `promote`, `shadow`, `expand`, `sched`). Native C is then
compiled by clang.

## What it does

Pipeline: `Lower ─▶ Optimize ─▶ Legalize(t) ─▶ [wasm: cleanup] ─▶ backend`, for `clever c`,
`clever wasm`, `clever wgsl` and `clever flow`. `clever run` (the reference interpreter) and
`clever lean` (built from Core) are never optimized, so the differential suite always
compares optimized code against an unoptimized oracle.

- **Loop expansion** (Lower): a literal loop of at most 16 iterations is expanded when
  the cost model of `Flow/ExpandCost.lean` says it pays (below, "Loop expansion");
  `@unroll` / `@rolled` on the loop override it (SPEC-v2 §7.2). Bounds keep left-to-right,
  once-only evaluation; each iteration gets fresh temporaries. Wasm expands only innermost
  loops.
- **Helper inlining**: direct calls to small helpers that take a pointer and have no stack
  allocation or loop. Local ids, labels and early returns are remapped. Depth 2, callee cost
  180 and a per-function budget of 4000 bound the growth.
- **Interval / constant propagation**: forward unsigned intervals and known values simplify
  arithmetic, guard branches and fixed array offsets. Mutable locals are invalidated at loop
  heads; facts from inside a block or branch do not escape it; branch facts are recorded only
  for immutable scalar operands. Facts never come from memory or from source laws.
- **Scalar replacement of buffers**: a prologue stack buffer of at most 256 bytes becomes
  scalar locals only if every access has a known, aligned, in-range offset and the pointer
  does not escape. Dynamic indices, memcpy/memset, escaping aliases and differently sized or
  overlapping accesses keep the memory form. Zero initialization is preserved.
- **Field shadows** (`shadowCert`, phase `shadow`, 2026-11-18; below, "Field shadows"): a
  stack buffer that scalar replacement leaves in memory because its address goes to a call
  (a record with inlined methods and one that stays a call, a `&mut` argument, an aggregate
  result) keeps each fixed-offset word it loads in a mutable local as well. Loads read the
  local; stores still go to memory. Pointer cells (handles) are left alone.
- **Self operations**: `x != x`, `x < x`, `x - x`, `x ^ x` (and their duals) fold to
  constants whatever `x` holds, so no self-comparison guard reaches the C (clang's
  `-Wtautological-compare`; the differential run compiles the optimized C with `-Wall
  -Werror`).
- **Redundant zero fills** (`dropZeroFills`, with the `fold` phase): `[c; N]` with a
  constant whose bytes are all equal lowers to one `memset` (Lower); a whole-buffer
  `memset 0` of a stack buffer that is still all zero (just allocated, or zeroed before
  and not written since) is dropped. Only buffers whose pointer never leaves the address
  operands of memory instructions (and of `x := &buf[…]` sub-views) qualify; loops and
  branches are conservative.
- **Decided branches** (phase `decide`): the linear engine also asks of every other `if` and
  `brIf` whether the facts on the path refute one value of its condition, with a checked
  certificate as for a guard. The source often tests something again that is already known: a
  loop condition written to hold a range for the prover, the clamp of an inlined helper. The
  arm that runs takes the branch's place. The validator checks the step from the function with
  each such branch behind a guard on the refuted value, which it treats, re-derives and counts
  in the trust report as it does a guard the engine removed; a function it rejects keeps its
  branches. A branch query is small and runs once. The engine does not walk the dead arms; where
  that walk, or the folder after it, keeps a check that goes with every arm in place, the branches
  stay. With
  `--check-elisions` the dead side becomes `assume false`.
- **Always-failing checks** are reported, not removed: a guard the folder reduces to
  "traps" outside an undecided branch is a `clever c` warning with its position (SPEC-v1
  §12.1).
- **Dead scalar definitions** are removed (pure definitions only; loads, stores, calls and
  control flow are kept).
- **Wasm post-legalization folding** (`Optimize.cleanup`): constant limbs and the generated
  128-bit shift cases are folded again after splitting.
- **Wasm only** (`optimize m (wasm := true)`; LLVM does its own equivalents for C): small
  scalar helpers are flattened callee first (`inlineScalars`, at most 48 Flow instructions),
  `zext(c) * y` becomes `select c y 0`, and small speculatable `ite`s are if-converted with
  their trap guards re-guarded (`ifConvert`). They were written for the first direct wasm
  emitter, removed on 2026-11-14; see [the two wasm routes](../internals/wasm.md).
- **C only: scheduling** (`Flow/Sched.lean`, SPEC-v2 §6, after `Optimize` and before
  `Legalize`): list scheduling of each straight-line region by latency height, interleaving
  independent chains; inlined calls move whole. Every reordered function is checked by an
  independent translation validator (`Flow/SchedCheck.lean`) before the C is printed.
  `--opt-off sched` turns it off; `tests/sched/bench.py` measures it on X25519.

Wasm originally kept every loop rolled: on the original branch, aggressive expansion grew
the Poseidon2 module from 8,765 to 27,231 bytes for little speed. On `perf/direct-wasm`,
with helper flattening in place, expanding only innermost loops is worth 15-20% and gives
19.5 KB (noncanonical) and 46.7 KB (canonical) modules; the numbers below predate it.

`--no-opt` restores the original compilation path. The C text and wasm bytes of `--no-opt`
were compared with `main`'s compiler for every non-error program in `tests/cases/`,
`examples/` and `tests/fuzz/regressions/`: all are byte-identical, both when the replay sat on
`e12f5bb` and after rebasing onto `caef766` (36 programs, 72 outputs).

A check is removed only where the analysis decides its guard: e.g. in
`tests/cases/optimizer.clvr`, `guarded` (`if (i < 4) a[i]`) loses its bounds check, while
`guardedOffByOne` (`if (i <= 4) a[i]`) keeps it. No trap is disabled by a flag.

## Field shadows

`promote` needs a buffer whose address never leaves the function. A record whose methods
are partly inlined and partly called stays in memory, and each inlined method loads its
fields and stores them back. In `bench/vec`'s `deque` loop the count `n` was stored at the
end of one operation and loaded at the start of the next: a dependency through memory in
every operation, which clang cannot remove because the record's address is passed to
`growPush`, so it cannot replace the record by scalars.

**Which buffers.** A prologue `alloca` of at most 256 bytes whose address is never *kept*.
Flow makes a pointer into a stack buffer only by deriving it from the `alloca` (`addr`,
`mov`); there is no cast. So the function scans its own uses of every such pointer and
qualifies the buffer when each use is the base of a memory access, another derived pointer
that points into this buffer alone, or an argument of a direct call whose callee does not
keep that parameter. Whether a callee keeps a parameter is computed once per module
(`paramSets`): a parameter is kept when a pointer derived from it is stored as a value,
returned, selected, used in arithmetic or as an index, freed, or passed to an `extern`, a
`par`, a function outside the module, a function whose Flow body is not what runs (an
intrinsic, the task lock, an atomic operation) or a parameter that is kept; the least such
sets, closed over the calls. The same scan gives the parameters a callee may *write
through* (a store, fill or copy destination based on it, a parameter passed on to a writer,
or a kept one). No source-level borrow rule is assumed: a `suspend` function's spawn
(`X$new` stores its captures in the frame) keeps its arguments by this scan, so a buffer
lent to it does not qualify.

**Which cells.** A fixed-offset scalar the function both loads from a qualifying buffer and
stores to (a scalar store of exactly that cell, by its own or by inlined code). That is
where memory costs: a load that waits for the store before it. A cell only callees write
is loaded after each of them either way, and clang merges repeated loads of it itself.
Shadowing every loaded cell gave every limb of every big-integer temporary a shadow (2,400
in one function of `lib/crypto/bls12381.clvr`, 15,593 in the file) and made `clever c` 30%
slower on it (9.1 s to 11.8 s) for nothing.

**What it does.** Each such cell gets a *shadow*, a mutable local that is *valid* (it holds
the cell's value) or *stale*:

- a load of the cell reads the shadow, after a reload when the shadow is stale;
- a store of the cell keeps the store and copies the value into the shadow;
- a store at an unknown or overlapping offset, a fill, a copy into the buffer, or a call
  given the address at a parameter the callee may write through makes the shadows it may
  have changed stale. A call that only reads the record (`&this`) changes nothing.

Memory is never changed, so a callee sees every store. Where paths meet, a shadow is valid
only if it is on all of them; when it is stale on some and a read follows, those paths
reload it before they arrive, so the common path pays nothing (the slow path of
`pushBack` reloads the three fields after `growPush`; the fast path keeps them in
registers). A loop decides before its body which shadows hold at its head (those read in
the body before they are written, and those valid before the loop that the body never
makes stale); its entry and every back edge reload the others on demand. A shadow nobody
reads again is never reloaded: `for (..) { m.set(k, v) }` does not load `m`'s fields each
time round. No reload is placed in ghost code (it is deleted after the fact engines ran):
what a ghost block reads is reloaded before it.

Pointer cells are not shadowed. A handle that clang loads from a stack slot whose address
it never gave away is provably distinct from a `restrict` parameter's object; the same
handle in a local that merges several definitions is not, and `HashMap.rebuild` then
reloaded `this.ctrl` in its loop (+3% instructions per insertion, measured; reverted to
memory for pointers).

**Validation.** The translation validator (`Validate`) treats a stack buffer lent to a
callee that keeps none of its address as a *region* still: the call is an event whose
inputs include the buffer's contents (both sides must hand it the same) and, when the
callee may write through that parameter, whose results include the contents afterwards. It
decides kept and written parameters itself (`Validate.paramUse`, its own code; the two
summaries are compared on a module in `Clever/Tests/Validate.lean`). The pass emits a
certificate: each shadow with its buffer, offset and width, and for each loop the shadows
it claims valid at the head, which the validator checks on entry and at every back edge.
A stale shadow is an ordinary local to the validator, so a read of one makes the two sides
differ. This found two bugs while the pass was written (a reload placed in a ghost block and
deleted with it; a shadow of a field the loop never writes folded to its entry value, which
the validator could not follow until it learnt that a certificate cell no back edge changes
keeps its entry value).

**Tests.** `tests/cases/field_shadow` (fields read before and after a store through a
borrow of one field, through an element of an array field, through a nested record; calls
that write, that only read, that write the record's buffer; the whole record assigned; a
buffer that grows; the first read after a call inside an inlined helper; a record captured
by a `par for`; the deque script), expected values from a Python model
(`tests/models/expects/containers.py`), on every target. `Clever/Tests/Optimize.lean`
(which buffers qualify), `Clever/Tests/Validate.lean` (a shadow not reloaded after a call,
after a store through another pointer, at a back edge, read stale after a loop, claimed
valid at a head where it is not, kept across a call that writes: all rejected).

**Measured** (2026-11-18, Apple M5 Max, bench lock held; `bench/vec` `deque`, clang -O3
-mcpu=native, against Rust `VecDeque`, alternating):

| n | before / Rust (cycles) | after / Rust (cycles) | after / before |
|---|---|---|---|
| 10^4 | 1.89 (1.87) | 1.44 (1.43) | 0.76 |
| 10^5 | 1.69 (1.69) | 1.40 (1.39) | 0.83 |
| 10^6 | 1.73 (1.73) | 1.34 (1.34) | 0.78 |

Best of 9 runs per process, 6 alternating rounds, 01:20, load 15–17 (other sessions'
compiles; the lock excludes only builds, test runs and benchmarks); before = main `24c56b80`'s
compiler and `lib/std`. `bench/vec/run.sh 9` in the same session, against the faster of the
two Rust builds: 1.96 / 1.69 / 1.85 → 1.43 / 1.46 / 1.43 (cycles 1.96 / 1.69 / 1.83 → 1.41 /
1.44 / 1.43). Instructions per step at 10^6: 103.0 → 108.5 (Rust 49.8): more instructions
and fewer cycles, because what went is the wait of each load of `n` and `head` for the
store before it, not work. `bench/hashmap` is unchanged to the instruction (reserved 134.3,
insert 249.9 / 249.8, lookup 303.4 / 303.7, remove 342.8 / 343.3 per item at 10^6): its
record is a `&mut this` parameter in the hot functions, and in the benchmark loop its
fields are never stored to.

What was tried on the way, each measured on `bench/vec` `deque` and `bench/hashmap` at
10^6 and replaced:

| variant | deque / Rust 10^4 / 10^5 / 10^6 | HashMap instructions per item, before → after |
|---|---|---|
| a reload right after every write of a cell (no stale state) | 1.43 / 1.29 / 1.40 (cycles 1.39 / 1.28 / 1.36; before 1.91 / 1.66 / 1.66) | insert 249.0 → 256.1, lookup 302.9 → 310.0, remove 342.4 → 347.5: a loop calling `m.set` reloaded `m`'s fields each time |
| lazy reloads, pointer cells shadowed too | 1.59 / 1.29 / 1.43 (before 2.00 / 1.74 / 1.77) | insert 249.7 → 256.9, lookup 303.4 → 310.5, remove 343.2 → 354.9: clang reloads `this.ctrl` in `rebuild`'s loop |
| lazy reloads, no pointer cells, every loaded cell | 1.50 / 1.49 / 1.30 (before 2.00 / 1.73 / 1.62) | insert 249.3 → 249.2, remove 342.9 → 352.1 (`m`'s scalar fields reloaded after `findSlot`, which only reads them); `clever c lib/crypto/bls12381.clvr` 9.1 s → 11.8 s |
| final: no pointer cells, only cells the function stores to, stale only after a callee that may write | the table above | unchanged |

Compile time (CPU seconds of `clever c --tv=strict`, alternating with main's compiler, 3
runs each, the lock held): `bench/vec/vec.clvr` 2.81–2.87 against 2.84–2.93;
`lib/crypto/bls12381.clvr` 8.2–8.3 against 7.5–7.7 (19 shadows in the file); `ecdsa.clvr`
12.8–13.2 against 11.5–12.2 (1,336 shadows). The two module scans and the per-function
pointer scan cost 6–10% on the largest files; single runs on this host vary by as much.

The pass also reaches crypto code that stores limbs itself (`ecdsa`, `montfield`,
`bls12381`, `x448`, `ed448`: their trust reports' scheduled regions change). The scoreboard
guard against main's checkout (`bench/scoreboard.py --rounds 5 --checkout before=.. --guard`,
02:30, load 7.5–8.2, median of paired ratios now / before, rounds won): SHA-256 0.999,
SHA-512 0.999, SHA3-256 1.002 (1 KiB each), X25519 1.000, Ed25519 verify 0.985, ML-KEM-768
keygen 0.994, encaps 1.010, decaps 0.946 (4/5), Vesta MSM 2,048 0.988, secp256k1 ECDH 1.048
(2/5: a tie by the guard's 5% rule), P-256 ECDH 0.979 (5/5), BLS12-381 pairing 0.942 (4/5).
No row regressed. The collections rows of the guard were not timed: its calibration chose
888,040 sorts for `vec-sort-records` and the run was stopped.

The bounds that hand-edited C puts on what is left (2026-11-17 22:20, load 4.4–4.6, best of
9 × 4 alternating rounds; experiments only, `deque` / Rust at 10^4 / 10^5 / 10^6, and
instructions per step at 10^6, Rust 49.7):

| generated C of `deque` | time / Rust | instructions |
|---|---|---|
| as built | 2.00 / 1.67 / 1.77 | 102.9 |
| the three fields in locals, reloaded after `growPush` | 1.70 / 1.37 / 1.50 | 102.5 |
| and the buffer's length in a local | 1.70 / 1.40 / 1.54 | 99.3 |
| and no uniqueness tests | 1.44 / 1.18 / 1.32 | 88.9 |
| and no bounds checks | 1.26 / 1.15 / 1.35 | 82.2 |
| as built without uniqueness tests | 2.04 / 1.68 / 1.81 | 96.5 |
| as built without bounds checks | 2.04 / 1.67 / 1.76 | 96.2 |

So forwarding the block's length word across payload stores (the second half of the plan)
would save 3 instructions per step and no time, and was not built; the checks only matter
once the fields are out of memory; and the uniqueness test of each write is the largest
cost left (1.50 → 1.32 at 10^6). The optimizer cannot remove that test by forwarding: the
second write's block comes from a join of the first write's block (tested unique) and the
result of `clv$buf$reserve` (a call), so its header is unknown without a statement about
what `reserve` returns. Lower's copy-on-write facts (SPEC-v3 §2.13) make that statement
inside one function; they stop at an inlined callee, whose body was lowered on its own.

## Loop expansion

Lower expands `for (i in a until b)` with literal bounds into `b - a` copies of the body.
That pays when the copies turn the loop variable into constants that index a table or an
array the function owns (scalar replacement, constant table entries, fixed offsets), or
when the body is so small that the loop overhead matters. It costs compile time, since
every later phase and Clang run on the copies, and it can cost run time: a fully expanded
round loop with a large body is one long straight-line block in which LLVM may hoist and
sink work that the source interleaved by hand.

The finding behind the cost model: a ChaCha20-Poly1305 seal written blind from RFC 8439
(now `lib/crypto/chacha20poly1305.clvr`) interleaves Poly1305 blocks with the ChaCha20
rounds of the next chunk. With every 10-iteration round loop expanded, `clever c` took 3.3 s
and printed 45k lines of C, and the seal ran at about 2.0 GB/s; with `--opt-off expand`,
0.33 s, 7k lines and 3.1 GB/s, because in the expanded build LLVM had moved the Poly1305
work out of the rounds and lost the overlap of the integer and vector units.

`Flow/ExpandCost.lean` decides per loop, before lowering it:

* **Size.** The body's estimated size in Flow instructions (`stmtsCost`): the Core nodes
  that become instructions, each call of an `inline fun` counted at its callee's size (it
  is inlined after lowering), a nested literal loop of at most 16 iterations counted once
  per iteration.
* **Gain** (`gainOf`): *strong* when the variable, or a `val` computed from it by
  arithmetic or `if`, is an index into a `const` table or an array the function owns, a
  plain argument of a call, the length of a view or a bound of a nested loop (the loops
  over it get a known trip count); *weak* when it is only an offset into borrowed memory or
  a branch condition; *none* otherwise.
* **Rule** (`decide`): at most 16 iterations, and the copies (iterations × size) fit in
  what is left of the function's budget of 12,000; then a body of at most 48 is expanded,
  one of at most 300 with any gain, a larger one only with a strong gain. Loops nested in
  an expanded loop were paid for with it.
* **Hints** (SPEC-v2 §7.2): `@rolled` keeps a loop, `@unroll` expands one of at most 64
  iterations whatever its size.

On `lib/crypto`, `examples/` and `tests/` the rules keep every expansion the old rule (16
iterations, 128 expanded iterations per function) made, except the last three doublings of
X25519's ladder (3 copies of 1,500 instructions without a gain); the C of every other
program is byte-identical. The blind AEAD's round loops (bodies of 152 to 680 without a
gain) stay rolled. The scalar seal the same agent wrote first keeps its bulk round loop
expanded: each round there absorbs a constant-length slice of Poly1305 blocks (`if (r < 4)
{ 112 } else { 96 }`), and rolling it cost 3-5%.

## Compile time

`lake exe phase-profile F.clvr [--opt-off P] [--top N]` (`Clever/Tools/PhaseProfile.lean`)
runs the `clever c` pipeline step by step and prints the time of each phase (front end,
Lower, every step of the optimizer per function, scheduler, Legalize, C printer) with each
function's size before and after optimization; it checks that its copy of the pipeline
still prints what `clever c` prints. Fixed with it:

* folding looked up every local in the function's local list at every instruction
  (`findLocal?`, quadratic in the function's size) and appended its output list one
  instruction at a time; it now uses a map and an array (`LocalIx`);
* scalar replacement walked the whole function once per stack buffer and looked up locals
  by list; one walk now finds the uses of every buffer (`accessesAll`) and one rewrite
  promotes them all;
* dead-code pruning always ran 8 passes; it stops at the first pass that removes nothing;
* the front end lexed the source four times (the program and each of three preludes) and,
  for a package, resolved every file twice; `clever c` then ran the whole front end again
  to look for a `@budget` the source did not contain. The lexer also tried every operator
  as a fresh list at each operator character.

What remains is the linear fact engine (SPEC-v2 §1): bounded per query (2,000 queries,
8 paths, slices of 96 facts) and linear in the number of guards, but it is most of the
time on the largest programs (2.8 s of Vesta's 3.5 s, in three MSM functions).

## Correctness and proof status

- `tests/cases/optimizer.clvr` covers early returns in expanded loops, escaping buffers, the
  inlining depth limit, branch-refined bounds checks, constant `U128` shifts and narrowing. Its
  `.expect` comes from a Python model in `tools/gen_case_expects.py`, not from the interpreter.
- `Clever/Tests/Optimize.lean` samples the interval rules and runs raw against optimized Flow in
  the interpreter; `Clever/Tests/OptimizeProofs.lean` proves six interval transfer rules (`add`,
  `mul`, `sub`, `and`, `urem`, `ult`).
- The differential fuzzer (`tools/fuzz/fuzz.py`) and the suite run with the optimizer on, and
  the suite also runs without it (`tests/run.sh --no-opt`).

The optimizer is not formally verified. The lemmas cover individual arithmetic transfer
rules, not control-flow analysis, inlining, loop expansion, scalar replacement or backend
correctness. Instead, every optimized build is **translation-validated** (SPEC-v3 §6.12,
`Clever/Flow/Validate.lean`): for each function, a checker that shares no code with the
passes evaluates the function before inlining and the optimizer's output symbolically and
accepts only if the output refines the input. It covers inlining (the inliners report which
calls they inlined; the checker expands them itself), folding, pruning, scalar replacement
(`promote` emits a certificate: each new slot's buffer, offset and width), field shadows
(`shadowCert`'s certificate: each shadow's cell and the loop heads it is valid at; above),
the zero fills, ghost code and the linear engine's removals and decided branches; its value rules are proven
(`Clever/Flow/ValidateProofs.lean`), and the walker is proven on scalar code with branches
and joins (`checkFunc_sound` in `Clever/Flow/ValidateSound.lean`), not yet beyond. Loop expansion, the wasm-only
steps and `cleanup` are still checked only by differential testing. `--tv=log`
prints a rejection with both functions; the suite runs with `CLEVER_TV=strict`, so a
rejection anywhere fails it. The verdicts are in the trust report (`checked optimizer`).

## Reproduce

```sh
export PATH=$HOME/.elan/bin:$PATH
lake build
lake env lean --run Clever/Tests/Optimize.lean
lake build Clever.Tests.OptimizeProofs
tests/run.sh                 # optimized C / wasm
SKIP_BUILD=1 tests/run.sh --no-opt
python3 bench/compiler/bench_optimizer.py   # writes out/optimizer-bench/
```
