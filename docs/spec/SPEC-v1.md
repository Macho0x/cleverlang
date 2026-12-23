# Clever v1: specification

Status: **contract for implementers.** Nothing in this file is implemented yet unless §1 says
so. It extends the v0 language (`SPEC-v0.md`, removed; its rules are in the book's
[reference chapter](../book/08-v01-reference.md)); where the two disagree about a
v1 feature, this file wins. The reason for every choice is in [VISION.md](../VISION.md).

The goal of v1 is the smallest language that makes real cryptography fast and checkable:
hashes over byte buffers, 255/256/381-bit field arithmetic, lattice NTTs and AEADs, measured
against the best Rust.

Contents: [1 Ground rules](#1-ground-rules) · [2 Foundation](#2-foundation-lands-first) ·
[3 Slices](#3-slices) · [4 Tuples](#4-tuples-and-multiple-results) ·
[5 Carries and scalar builtins](#5-carry-arithmetic-and-scalar-builtins) ·
[6 Contracts](#6-contracts) · [7 Vectors](#7-vectors) ·
[8 Hardware intrinsics](#8-hardware-intrinsics) · [9 Secret data](#9-secret-data) ·
[10 Parallelism](#10-parallelism) · [11 Tooling](#11-tooling) ·
[12 Trust report](#12-trust-report) · [13 File ownership](#13-file-ownership) ·
[14 Benchmarks and acceptance](#14-benchmarks-and-acceptance) ·
[15 Order of work](#15-order-of-work) · [16 Not in v1](#16-not-in-v1) ·
[17 Amendments](#17-amendments) · [Appendix A Decisions](#appendix-a-decisions)

---

## 1. Ground rules

### 1.1 What exists today (v0, on `main`)

Scalars `Bool`, `U8`..`U128`, `Unit`; `Array<T, N>`; records; total non-recursive functions;
`&T` / `&mut T` parameters; `for (i in a until b)`; checked `+ - *`, wrapping `+% -% *%`,
`/ %`, bitwise, shifts; `mulHi`, `mulWide`, `rotl`, `rotr`; `law ... proof by`. Pipeline:
`Syntax → Core (Elab, Ownership) → Flow (Lower, Optimize, Legalize) → C | wasm | Lean model`,
with `Clever/Flow/Interp.lean` as the reference semantics. `clever wasm` goes through C and
clang; `clever wasm --direct` is the reference emitter.

### 1.2 Rules that bind every feature

1. **The interpreter is the semantics.** Every construct below is defined by what
   `Flow/Interp.lean` does on the Flow that `Lower` produces *without* optimization and
   without proofs. Every backend agrees with it bit for bit, traps included
   (`tests/run.sh`). On C and wasm a trap is only observable as "trapped": natively the
   process dies with the signal of `__builtin_trap()`, on wasm with `unreachable`. Any other
   crash (SIGSEGV, SIGBUS, a wasm memory fault) is a compiler bug, and the harness reports
   it as `ERROR`, never as a trap (§2 F6). After a trap, the contents of memory reachable
   through `&mut` arguments are **unspecified**: the reference stops at the trap, generated
   code may have written more or less. The host must discard that memory and, on wasm, the
   instance (§3.5).
2. **Checks leave only by proof.** A trap check is removed only when (a) the compiler's
   analysis proves it cannot fire, or (b) a proven law or a `requires` discharges it. Each
   removal is recorded (§12). No flag disables checks; generated code is never patched.
3. **Direct wasm stays correct, not fast.** It must compile a feature exactly or reject it
   with the error text given here. No tuning.
4. **Vocabulary.** These four words have one meaning each in code comments, docs and reports:
   - **proven**: a theorem checked by Lean's kernel about the emitted Lean model, with its
     axioms listed.
   - **checked**: enforced at run time by a trap in the generated code.
   - **tested**: established only by tests. This includes every compiler analysis and pass
     (none is proven) and every law that passes `clever test` without a proof.
   - **assumed**: nothing checks it.

   **Trusted base** (printed once per report, never per function): Lean's kernel; the Lean
   compiler where a proof uses `bv_decide`'s native path (such a law is `proven-native`,
   §11.4); *the Lean model means the same as
   the interpreter* (tested); every compiler pass and printer (tested); clang/LLVM and the
   linker; the C runtime (§10); the CPU.
5. **Expected values come from somewhere else.** A `.expect` file is produced by an
   independent Python model or by published test vectors (cite them), never by running
   `clever run` and pasting the output.
6. **Reserved names.** Every builtin function named below is reserved the way `mulHi` is: a
   user declaration with that name is a compile error. `requires`, `ensures`, `result`,
   `old`, `par`, `inline`, `chunks` and `chunksExact` are contextual keywords and stay usable as identifiers
   elsewhere, so no v0 program changes meaning.
7. **Unchanged output for v0 programs.** A program that uses no v1 feature must compile to
   the same C and wasm as before the feature landed (compare `out/difftest` before and
   after; state it in the commit). Three deliberate exceptions change the C of v0 programs
   and nothing else about them: `restrict` (§3.4), scalarized small arrays (§4.6) and
   `always_inline` on `Vec` functions (§4.7). Each lands as its own commit that shows the
   diff.

### 1.3 Backend names used below

| Name | Command | Notes |
|---|---|---|
| **C** | `clever c` + clang `-O3` | native fast path |
| **wasm-c** | `clever wasm` | wasm32 C dialect + clang, the fast wasm path |
| **wasm-direct** | `clever wasm --direct` | reference emitter |
| **interp** | `clever run` | reference semantics |
| **lean** | `clever lean` | model for proofs; must `#eval` to the interpreter's output |

---

## 2. Foundation (lands first)

Three implementers work in parallel (§13). They can only do that if the shared types exist
first. The **Core implementer lands the foundation before anything else** and announces the
commit; Vector and Safety/Parallel start in their own new files (§13.3) until it is in.

The foundation contains *declarations and generic plumbing only*. Every construct it
introduces compiles to the error `not implemented yet: <construct>` until its owner fills it
in. Each bullet is one commit.

**F1. Grammar (whole v1 surface).** Additions to the v0 grammar:

```
type      ::= Name
            | Name '<' typeArg (',' typeArg)* '>'      // Array, Slice, Vec, Secret
            | '(' type (',' type)+ ')'                 // tuple (result types only)
typeArg   ::= type | INT | ConstName
fun       ::= ['export' | 'extern' | 'inline'] 'fun' name '(' params ')' [':' type] contract* body
contract  ::= 'requires' expr
            | 'ensures' expr ['proof' 'by' leanText]   // leanText lexed as for `law`
stmt      ::= ...
            | 'val' '(' pat (',' pat)+ ')' '=' expr
            | 'par' 'for' '(' name ',' name 'in' expr '.' 'chunks' '(' expr ')' ')' block
            | ['par'] 'for' '(' name ',' chunkSrc (',' chunkSrc)* ')' block
chunkSrc  ::= name 'in' expr '.' 'chunksExact' '(' expr ')'
pat       ::= name | '_'
primary   ::= ...
            | '(' expr (',' expr)+ ')'                 // tuple
            | 'Vec' '<' type ',' INT '>' '(' args ')'  // vector from lanes
            | 'Vec' '<' type ',' INT '>' '.' name '(' args ')'   // splat, load, from, ...
            | expr '.' INT                             // only `result.0` inside `ensures`
```

`Vec` followed by `<` in expression position always starts a vector constructor (`Vec` is a
reserved type name, so this is not a comparison). `Bytes` is a built-in alias for
`Slice<U8>`. Contract clauses sit between the signature and the body, one per line; the
lexer's `proof by` capture, today enabled only inside a `law`, is also enabled after
`ensures`.

**F2. Types.** `Core.Ty` gains `vec (lane : Width) (n : Nat)`, `slice (elem : Ty)` and
`tuple (elems : List Ty)`. Secrecy is *not* part of `Core.Ty` (§9.5): `Secret<T>` resolves to
`T`, and the declared type with its labels is kept in a side field on parameters, results,
record fields and annotated bindings.

**F3. Primitive registry.** A new module `Clever/Prim.lean` defines

```lean
inductive Prim | scalar (p : ScalarPrim) | vec (p : VecPrim) | ct (p : CtPrim)
inductive PVal | bv (w : Flow.W) (n : Nat) | vec (lane : Flow.W) (lanes : Array Nat)
```

with one file per family, each owned by one implementer: `Clever/Prim/Scalar.lean` (Core),
`Clever/Prim/Vec.lean` (Vector), `Clever/Prim/Ct.lean` (Safety). A *primitive* is a pure,
total operation that never traps and touches no memory. Each family file provides, for its
own constructors:

| Function | Used by |
|---|---|
| surface name, form (`f(..)`, `x.f(..)` or `Vec<T,N>.f(..)`), which arguments must be compile-time constants | Elab |
| `typeOf`: argument types (and constant values) → result type or an error message | Elab |
| `flowSig`: Flow argument and result types | Lower, interpreter's checker |
| `eval : List PVal → List PVal`, **the reference semantics** | interp, Elab's constant folder |
| `emitC`: C expression or statements, per dialect (native, wasm32) | C printer |
| `emitLean`: model term | Lean model |
| `expand?`: optional rewrite into plain scalar Flow | Legalize for wasm-direct |

Core gets `Expr.prim ty p args`; Flow gets `Inst.prim (dsts) (p : Prim) (args)`. Elab, Lower,
Interp, Optimize (pure, results unconstrained unless `eval` folds constants), the C printer,
the Lean model and Legalize each handle `prim` once, generically, by calling the table. After
the foundation, **adding a primitive touches only its family file**. The v0 intrinsics
(`mulHi`, `mulWide`, `rotl`, `rotr`) stay where they are.

`eval` is the semantics, but proofs are about `emitLean` and wasm-direct runs `expand?`. So
each family's test module (`Clever/Tests/{Carry,VecPrim,Secrecy}.lean`) must, **for every
primitive**, `#eval` the `emitLean` term and the interpreted `expand?` rewrite against `eval`
on the same edge grid and seeded random inputs that §5.3 and §7.6 use for C. A primitive
without this test does not merge: a wrong model would let a false law be proven and a check
be removed.

**F4. Flow additions** (`Clever/Flow/IR.lean`); the semantics column is what `Interp` does.

| Addition | Interpreter semantics |
|---|---|
| `VTy.vec (lane : W) (n : Nat)` | A local holding `n` lanes, each `< 2^lane.bits`. Not allowed for `Target.wasm` or `Target.wgsl` |
| `Inst.prim dsts p args` | `dsts := p.eval args`. Never traps |
| `Inst.vload dst lane n addr` | Lane `i` := the little-endian `lane.bytes`-byte value at `addr + i * lane.bytes` |
| `Inst.vstore lane n addr v` | The inverse of `vload` |
| `Inst.assume cond origin` | If `cond ≠ 0`, nothing. If `cond = 0`, an interpreter **error** `assume violated: <origin>` (a compiler or proof bug, never a trap). Never emitted on the reference path (§6.4) |
| `Inst.par callee ctx count` | `callee(ctx, 0, count)`: one call over the whole index range; the callee holds the loop (§10) |
| `Inst.copyBytes dst src n`, `Inst.fillBytes dst byte n` | `memcpy` / `memset` with a run-time byte count `n : bv 64`. The ranges of `copyBytes` never overlap (different roots, §3.2) |
| `TrapReason.contract` | Renders as `precondition failed` |
| `Func.hw : Option String` | Marks a hardware-intrinsic reference function (§8). Ignored by the interpreter |

**Alignment.** From v1 on, `load`, `store`, `vload` and `vstore` have **no alignment
requirement**: the interpreter's alignment check is removed, the C printer already goes
through `__builtin_memcpy`, and the direct wasm emitter writes alignment hint 0. Reason:
byte buffers hold words at arbitrary offsets, and one unaligned load is the fast lowering.

**F5. Extension points in shared files.** `Main.lean` falls through to
`Clever.Cli.Vector.dispatch` and `Clever.Cli.Safety.dispatch` (each returns
`Option (IO UInt32)`), so new commands do not edit `Main.lean`. `Clever.lean` imports every
module named in §13 as a stub. `Driver.frontend` runs, in order: parse (with the prelude of
§8 when needed), Elab, `Secrecy.check` (§9), `ParOutline.run` (§10), Ownership.
`tools/gen_case_expects.py` loads models from `tests/models/expects/{core,vector,safety}.py`.

**F6. Harness.** `tools/c_harness.py`, `tools/wasm_run.mjs` and `tools/clvsig.py` learn
arrays, slices and tuple results on exports (§3.5, §4.4), so calls with buffers run on C and
both wasm routes, not only in the interpreter and the model. `tests/run.sh` reports a target
as `skip` (not fail) when the compiler exits 1 with a message containing
`not supported by the reference wasm emitter`, and prints the number of skips.

The harnesses stop counting every crash as a trap. `c_harness.py` prints `TRAP` only when
the child died of the signal `__builtin_trap()` raises on that target (SIGTRAP on arm64,
SIGILL on x86-64); `wasm_run.mjs` only for a `RuntimeError` whose message is `unreachable`.
Everything else is `ERROR <signal or message>` and fails the case. `tests/run.sh` also builds
the `sl_*`, `vec_*`, `req_*` and `par_*` cases with `-fsanitize=address,undefined` and
requires the same results with no sanitizer report.

---

## 3. Slices

Owner: Core.

### 3.1 Surface

```kotlin
fun sum(xs: &Slice<U32>): U64 {
  var t = 0u64
  for (i in 0u64 until xs.len) { t = t + xs[i].toU64() }
  t
}

export fun sha256(out: &mut Array<U8, 32>, msg: &Bytes) {
  var st = IV
  for (k, block in msg.chunksExact(64)) {    // block: &Array<U8, 64>, no check per block
    compress(st, block)
  }
  ...                                        // tail: msg.sub(msg.len / 64 * 64, msg.len % 64)
}

fun xorInto(dst: &mut Bytes, src: &Bytes)
  requires dst.len <= src.len                // makes src[i] check-free (§3.6)
{
  for (i in 0u64 until dst.len) { dst[i] = dst[i] ^ src[i] }
}
```

| Form | Meaning |
|---|---|
| `&Slice<T>`, `&mut Slice<T>` | Parameter types only. `T` is `U8`, `U16`, `U32` or `U64` (optionally `Secret<..>`). `Bytes` = `Slice<U8>` |
| `s.len` | `U64`, the element count. Also on `Array<T, N>`, where it is the constant `N` |
| `s[i]`, `s[i] = e` | Element read; write needs `&mut`. `i` is `U8`..`U64` |
| `X.sub(off, n)` | Sub-borrow of `n` elements starting at `off` (both `U64`) |
| `b.loadLe16(off)`, `loadLe32`, `loadLe64`, `loadBe16`, `loadBe32`, `loadBe64` | Read an integer from a byte place at byte offset `off: U64` |
| `b.storeLe32(off, v)` etc. (same six) | Write an integer to a `&mut` byte place |
| `dst.copyFrom(src)` | Copy all elements; lengths must match |
| `dst.fill(v)` | Set every element to `v` |
| `for (i, c in X.chunksExact(N)) { .. }` | Loop over the whole `N`-element chunks of `X`; up to three sources (§3.3). With `par` in front: §10 |

A **slice place** is one of: a slice parameter; an array place (`var` array, array
parameter, array `const` for read-only use, or an index/field path to an array) viewed as a
slice of its elements; or `X.sub(off, n)` of a slice place. A **byte place** is a slice
place with element type `U8`.

### 3.2 Typing and ownership

- Slices are second-class, like every borrow: `Slice<T>` may not be the type of a `val`,
  `var`, record field, array element, tuple component or result. Error:
  `slices are borrows: pass it to a function instead of storing it`.
- A slice place may appear only (a) as the argument for a `&Slice<T>` / `&mut Slice<T>`
  parameter, (b) as the receiver of the methods in §3.1, (c) as a source of a chunk loop
  (§3.3, §10), or (d), when it has the form `X.sub(off, N)` with `N` a literal or integer `const`,
  as the argument for a `&Array<T, N>` / `&mut Array<T, N>` parameter. Forms (c) and (d)
  are the way to get check-free inner loops: the callee indexes a fixed-size array.
- `&mut` needs a writable root: a `var` array or a `&mut` parameter (the v0 rule).
- Aliasing is the v0 rule, by root variable: in one call, the root of a `&mut` argument may
  not be the root of any other argument, even for disjoint `.sub` ranges. `copyFrom`
  requires different roots. This is conservative on purpose (no range reasoning in the
  checker); the way to work on two halves of one buffer is a chunk loop or index arithmetic
  in one function. Field elements that want `r = f(r)` use by-value arrays (§4.6).
- Slices may appear in `export` and `extern` signatures (§3.5).

### 3.3 Semantics and traps

A slice value is a pair `(ptr, len)` with `len : U64` counting elements. Evaluation is left
to right; a check happens after its operands are evaluated and before the access.

| Operation | Traps `index out of bounds` iff | Result |
|---|---|---|
| `s[i]` (read or write) | `i >= s.len` | element at `ptr + i * size` |
| `X.sub(off, n)` | `off > X.len \|\| n > X.len - off` | `(X.ptr + off * size, n)` |
| `b.loadLeW(off)` | `off > b.len \|\| W/8 > b.len - off` | `Σ b[off + j] << 8j` |
| `b.loadBeW(off)` | same | `byteSwap` of the little-endian load |
| `b.storeLeW(off, v)` / `storeBeW` | same; operands are evaluated `off`, then `v`, then the check | bytes written |
| `dst.copyFrom(src)` | `dst.len != src.len` | elementwise copy |
| `dst.fill(v)` | never | |

Both comparison forms are written so that no intermediate overflows. Array-to-slice
conversion never traps.

**Chunk loop.** `for (i, c1 in X1.chunksExact(N1), ..., ck in Xk.chunksExact(Nk)) body`,
`1 <= k <= 3`, each `Nj` a literal or integer `const` (0 is a compile error). Evaluate the
places left to right; let `count_j = Xj.len / Nj`. If the counts are not all equal, trap
`index out of bounds`. Then for `i = 0 .. count-1` (`i: U64`), bind `cj` to elements
`i*Nj .. i*Nj + Nj - 1` of `Xj` as `&mut Array<T, Nj>` when `Xj` has a writable root and as
`&Array<T, Nj>` otherwise, and run the body. Elements past `count_j * Nj` are not visited.
The one count comparison is the only check: there is none per iteration, and none is
"removed", because none exists in the reference either. Ownership: inside the body the
roots of the sources may not be named, and a writable source's root must differ from every
other source's root.

### 3.4 Lowering

| Backend | Lowering |
|---|---|
| Core | Slice parameters have `Ty.slice e`. `Place` gains `sub` (base, off, n, checked) and array-as-slice / slice-as-array views. Load/store helpers are Core nodes with a `checked` flag, like `index` |
| Flow | A slice is two values: `ptr` and `len : bv 64`. No new instruction. Checks are the usual `ult`/`ugt` + `trap outOfBounds`. `loadLe64` is one `load w64` at `base + off` (scale 1); big-endian adds `byteSwap` (§5). `copyFrom` is the length check, then `copyBytes`; `fill` of `U8` is `fillBytes`, wider elements are a loop. A chunk loop is a counted loop over `ptr + i * N * size` |
| C | Two parameters, `uint8_t *` and `uint64_t`. `copyBytes` / `fillBytes` are `__builtin_memcpy` / `__builtin_memset`. **`restrict` is mandatory** (printed from the foundation on): every `&mut` parameter is `uint8_t *restrict`, every `&` parameter `const uint8_t *restrict`, exports included, except the pointers below. Without it every store through a byte pointer forces round keys and tables to be reloaded. It is licensed by the ownership rule of §3.2 inside Clever and by §3.5 at exports; two `&` arguments with one root stay legal C because neither is written. The trust report lists it once as `noalias: ownership checker (tested), host (assumed)`. **Not `restrict`** (`Func.aliased`, 2026-11-25): memory that may be written through another pointer during the call. A `&` or `&mut` of a type that holds a `Locked<A>` (SPEC-v3 §10.12: a member call writes through a shared borrow, so `f(c, c)` writes the object through both parameters; the LLVM wasm route, where the lock is no code, moved a read across the write); a heap handle passed by value (two may be shares of one block, whose count both write); the parameters of the runtime helpers (blocks, locks, atomics, the scheduler's state and task frames); and a pointer parameter the body assigns (a `@musttail` self call made a loop, SPEC-v3 §6.13). An `&Atomic<T>` stays `restrict`: the parameter points at the handle, which nothing writes while it is shared, and the word is behind it. The scheduler (SPEC-v2 §6.1) gives an `aliased` parameter no root |
| wasm-c | Same, `(i32, i64)` |
| wasm-direct | Same, `(i32, i64)`; the index is truncated to `i32` after its bounds check |
| lean | `&Slice<T>` is a Lean `Array`; `&mut Slice<T>` is state passing (the function returns the array). `X.sub` for `&` is `extract` after the check; for `&mut` it is extract, call, splice back. `sub` as an array borrow converts to `Vector` |
| interp host (`clever run`) | A slice argument is written `[1,2,3]`; a `&mut` slice prints after the call as `name = [...]` |

### 3.5 Export ABI and host obligations

An exported slice parameter is `(ptr, len)` in that order, `len` in elements, 64 bits wide
on every target. The host must pass `ptr` valid for `len * size` bytes, and memory behind a
`&mut` parameter must not overlap any other argument. These are **assumed** and listed in
the trust report for every export that takes a borrow. No alignment is required. If the
call traps, the host must treat every `&mut` buffer as garbage and, on wasm, drop the
instance (§1.2 rule 1); this is listed with the other host obligations.

### 3.6 Removing slice checks

Clever removes a slice check in exactly two ways, both in `Flow/Optimize` and both logged
(§12):

1. interval analysis, as in v0;
2. the **fact set** (new, §6.5): comparisons known true at this point, from enclosing
   branch and loop conditions, dominating guards, and `assume`. A guard whose condition is
   in the set, or follows by one step of `<` / `<=` transitivity, folds.

So `for (i in 0u64 until s.len) { s[i] }` has no check (loop condition `i < s.len`), and
after `requires n <= s.len`, `for (i in 0u64 until n) { s[i] }` has none either. The fact
set does no arithmetic, so `s.sub(k * 64, 64)` under `k < s.len / 64` keeps its check:
block loops are written with `chunksExact` (§3.3), which has no check to remove, and
constant offsets into the resulting `&Array<T, N>` fold by interval analysis. Anything
subtler stays a branch for LLVM to remove or keep; `clever trust` counts what remains.

### 3.7 Proven, tested, trusted

| Claim | Status |
|---|---|
| Out-of-range access traps | checked (every access, unless removed per §3.6) |
| No `&mut` aliasing inside Clever code | tested (ownership checker is not proven) |
| Host passes valid, non-overlapping buffers | assumed |
| All backends agree | tested (`tests/run.sh`) |

### 3.8 Required tests

`tests/cases/sl_*.clvr` with Python models: index and `sub` at 0, `len-1`, `len`, `len+1`,
`2^64-1`; empty slices; nested `sub`; `sub` passed as `&Array<U8, 64>`; all twelve load/store
helpers at every offset 0..8 of a 16-byte buffer and at the last valid offset; `copyFrom`
with equal and unequal lengths; `fill`; `&mut` results visible to the caller; an array
`const` as `&Slice`; chunk loops with one, two and three sources, `len` not a multiple of
`N`, `len < N`, empty sources, unequal counts (trap), a `&mut` chunk written and a read-only
one. `err_sl_*.clvr`: `chunksExact(0)`, a non-constant chunk size, one writable root in two
sources, the source root named in the body; slice in `val`, in a record, as a result; `&mut` slice
of a `val`; same root passed twice; `Slice<U128>`; store through `&`. A wasm test that calls
an export with a buffer placed above `__heap_base`. One Flow-optimizer test that counts trap
sites for the two loops of §3.6, `xorInto` and a `chunksExact` block loop (expected: zero).
`tests/asm/restrict.toml`: a cursor behind `&mut` is loaded once and stored once around a loop
that stores bytes behind another `&mut`. `tests/cases/shared_locked_alias` and
`tests/layout/run.sh`: the pointers that are not `restrict`.

---

## 4. Tuples and multiple results

Owner: Core.

### 4.1 Surface

```kotlin
fun divMod(a: U64, b: U64): (U64, U64) = (a / b, a % b)

fun use(x: U64): U64 {
  val (q, r) = divMod(x, 10)
  val (lo, _) = split(x)
  q + r + lo
}
```

### 4.2 Typing

- `(T1, ..., Tn)`, `2 <= n <= 8`. Components are scalars (`Bool`, `U8`..`U128`, optionally
  `Secret<..>`) or `Vec<..>`. No nesting, no aggregates.
- A tuple type appears only as the **result type** of a function (including `extern` and
  `export`) or of a builtin.
- A tuple-typed expression is a tuple literal, a call, or an `if` / `when` / block whose
  result expressions are tuple-typed. It may be used only as (a) the initializer of
  `val (..) = e`, (b) the operand of `return`, or (c) the tail expression of a function
  body. There are no tuple variables, no `.0` projections (except `result.k` in `ensures`,
  §6), no tuples in arrays, records or parameters.
- Patterns bind immutable names; `_` discards. The number of patterns must equal `n`.

### 4.3 Semantics

Components are evaluated left to right. `val (a, b) = e` evaluates `e` once and binds each
component. No tuple operation traps by itself.

### 4.4 Lowering

| Backend | Lowering |
|---|---|
| Core | `Expr.tuple`, `Stmt.letTuple` |
| Flow | A tuple result is a multi-result function (`Func.results`, which already exists). Tuple-typed `if` arms assign one slot per component |
| C | Result `struct clv_ret_...` by value (already printed for multi-result functions). An exported tuple function returns that struct; the harness declares the same struct |
| wasm-c, wasm-direct | wasm multi-value results in component order; a `U128` component is its `(lo, hi)` pair in place |
| lean | Lean product. A trapping function returns `Except Trap (A × B)`; with `&mut` parameters, `((a, b), m1, ...)` |
| interp host | Renders `(1, true)` |

### 4.5 Status and tests

Everything is tested. `tests/cases/tup_*.clvr`: two to eight components of mixed widths
including `Bool` and `U128`; tuple through `if`, `when`, early `return`; evaluation order
with a trapping second component; tuple-returning `export` on every target; `_` patterns.
`err_tup_*.clvr`: tuple parameter, tuple `var`, arity mismatch, nested tuple, tuple in array.

### 4.6 Small arrays by value (optimized pipeline only)

`fun mul(a: Fe, b: Fe): Fe` with `Fe = Array<U64, 4>` is the natural way to write field
arithmetic and has no aliasing question (§3.2), but v0 passes such arrays through stack
copies. In the optimized pipeline (never on the reference path or under `--no-opt`),
`Flow/Optimize` rewrites every function that is neither `export` nor `extern`: a by-value
parameter or result of type `Array<T, N>`, `T` in `U8`..`U64`, `N <= 8`, becomes `N` scalar
parameters or `N` results (the multi-result form of §4.4). The callee keeps a stack slot
only if it indexes the array with a non-constant. Semantics do not change; `tests/run.sh`
against `--no-opt` is the test. This is a step-5 performance item: it merges only with a
same-run measurement (§14.1) on the 256-bit and 381-bit multiplies showing a gain, and is
otherwise dropped with an amendment.

### 4.7 `inline fun`

`inline fun f(..)` (not `export`, not `extern`). Reference semantics: an ordinary call. In
the optimized pipeline every call is replaced by the body in Flow **before** interval and
fact analysis, with no size budget and including bodies with loops and stack slots, so
constant arguments and the caller's facts reach the body's checks:
`nttLayer(a, 128)` then has no bounds or overflow check that depends on `len`. The heuristic
inliner, which runs next, copies the body a small function had *before* this step. Where that body
calls an `inline fun` that has, itself or through others, a loop or more than 180 instructions,
with a constant argument, the call goes to a function `f$with$..` made for these constants
(`Optimize.specialiseKernels`; `clever checks` and C show the name): the small function itself has
the `inline fun` expanded as before, and its copies, which give the caller's facts to its checks,
keep one call of the specialised function. So a copy costs what the small function costs, adds no
stack to its caller, and calls no shared code with run-time flags. Stack arrays of expanded calls
that are not live at the same time share memory (SPEC-v3 §2.5). In C a
function is printed `static inline __attribute__((always_inline))` if it is an `inline fun`
with a remaining copy, a `clv_hw_*` wrapper (§8), or a non-exported function with a `Vec`
parameter or result (256- and 512-bit vectors are otherwise passed in memory on arm64).
Tests: `tests/cases/inl_*.clvr` (results equal the non-inline copy; a trap inside an inlined
body), `err_inl_*.clvr` (`inline export`), and a Flow test that the NTT layer above has zero
trap sites.

---

## 5. Carry arithmetic and scalar builtins

Owner: Core. All of these are primitives (§2 F3): pure, total, never trap.

### 5.1 Surface and semantics

| Builtin | Type (`W` is `U32` or `U64` unless noted) | Result |
|---|---|---|
| `addCarry(a, b, c)` | `(W, W, Bool) → (W, Bool)` | `t = a + b + c` over the naturals; `(t mod 2^w, t >= 2^w)` |
| `subBorrow(a, b, c)` | `(W, W, Bool) → (W, Bool)` | `(a - b - c) mod 2^w`, and the borrow `a < b + c` over the naturals |
| `select(c, x, y)` | `(Bool, T, T) → T`, `T` scalar or `Vec` | `x` if `c` else `y`. **Both** `x` and `y` are evaluated, in order, before the choice |
| `byteSwap(x)` | `U16`, `U32`, `U64` | Bytes reversed |
| `ctz(x)`, `clz(x)` | `U8` .. `U64`, result the same type | Trailing / leading zero bits; the width for `x = 0` (2026-11-10, `perf`) |
| `likely(c)`, `unlikely(c)` | `Bool` → `Bool` | `c`; a branch on it is laid out for `true` / `false` (SPEC-v3 §6.13) |
| `mulWide(a, b)`, `mulHi(a, b)` | exist in v0 | unchanged |

```kotlin
// r = a + b over four 64-bit limbs; returns the carry out.
fun add4(r: &mut Array<U64, 4>, a: &Array<U64, 4>, b: &Array<U64, 4>): Bool {
  val (s0, c0) = addCarry(a[0], b[0], false)
  val (s1, c1) = addCarry(a[1], b[1], c0)
  val (s2, c2) = addCarry(a[2], b[2], c1)
  val (s3, c3) = addCarry(a[3], b[3], c2)
  r[0] = s0; r[1] = s1; r[2] = s2; r[3] = s3
  c3
}
```

The multiply-accumulate rows of schoolbook and Montgomery multiplication are written with
what exists, as **two carry chains**: the low products `a[j] *% b` through one `addCarry`
chain and the high products `mulHi(a[j], b)` through a second. No new builtin is added. The
128-bit form `mulWide(a, b) +% c.toU128() +% d.toU128()` is legal and cannot wrap
(`(2^64-1)^2 + 2(2^64-1) = 2^128 - 1`), but do not use it in hot rows: in review a 6-limb
CIOS in that form compiled on arm64 to 23 `adds`, 10 `adc` and 12 `cset` (every carry
materialized), the two-chain form to 21 `adcs`, 3 `cinc` and no `cset`. That is LLVM's
limit, not something Clever can fix. `tools/check_asm.py` pins the good form (§5.3).

### 5.2 Lowering

| Backend | `addCarry` / `subBorrow` | `select` | `byteSwap` |
|---|---|---|---|
| Flow | `prim` with two results | existing `Inst.select` | `prim` |
| C | `__builtin_addcll` / `__builtin_subcll` (`__builtin_addc` / `__builtin_subc` at 32 bits) | ternary | `__builtin_bswap16/32/64` |
| wasm-c | the same builtins (clang lowers them without a runtime call) | ternary | builtin |
| wasm-direct | `expand?`: `t = a + b; c1 = t < a; s = t + c; c2 = s < t; (s, c1 \| c2)`, and the mirror image for borrow | `select` | shifts and masks |
| lean | `UInt64 × Bool` defined with `BitVec` operations so `bv_decide` applies | `if` | shifts and masks |

`ctz` / `clz`: Flow `prim`; C `x == 0 ? w : __builtin_ctzll(x)` (`__builtin_clzll(x) - (64 - w)`),
which clang lowers to `rbit` + `clz` / `clz` on AArch64; both wasm routes and the Lean model
use the same branch-free binary search (`expand?`: for k = 32, 16, .., 1 below the width, if
the low (high) k bits are zero, count k and shift them out; a 0 left at the end counts one
more); interp `Prim.eval`. Tests: `tests/cases/bitcount.clvr` (every width, 0, 1, powers of
two, all ones) against Python's `bit_length`. Rejected on a secret operand (§9.2: the C
lowering tests for zero).
| interp | `Prim.eval` over naturals | existing | `Prim.eval` |

### 5.3 Status and tests

Tested; the lowering to add-with-carry instructions is a performance expectation, not a
semantic one. Tests: `tests/cases/carry_*.clvr` with Python models over the edge grid
`{0, 1, 2^w-2, 2^w-1, 2^(w-1)} × same × {false, true}` plus 200 fixed random triples, both
widths; a 4-limb and a 6-limb add, sub and Montgomery multiply against Python big integers
(`examples/fe25519.clvr`, `examples/mont.clvr`); `select` evaluating a trapping unselected
operand (must trap); `byteSwap` at each width. `tools/check_asm.py` (new): compile `add4`
with clang `-O3` for arm64 and fail unless the function body is one `adds` and three `adcs`
with no `cset` between them; the same for `sub4` with `subs` / `sbcs`; and no `cset`
inside a multiplication row of `examples/mont.clvr` at 4 and at 6 limbs. `Clever/Tests/Carry`
holds the `emitLean` and `expand?` differentials of §2 F3 (a borrow computed as `a < b`,
dropping `c`, must fail there).

---

## 6. Contracts

Owner: Core.

### 6.1 Surface

```kotlin
const P: U64 = 0xFFFF_FFFF_0000_0001

fun add(a: U64, b: U64): U64
  requires a < P
  requires b < P
  ensures result < P
    proof by
      intro a b r h
      ...
{
  val s = a +% b
  if (s < a || s >= P) { s -% P } else { s }
}

fun bump(x: &mut U64, d: U64)
  requires d < 16
  ensures x == old(x) +% d
{ x = x +% d }
```

- A clause is a `Bool` expression over the parameters and top-level constants. It may call
  functions. It may not assign, and may not mention `Secret` values in `requires` (§9).
- A top-level `&&` in a `requires` clause is the same as two clauses, in order. An
  `ensures` clause is never split: it is one law with one name and one proof, and `&&` in
  it short-circuits as usual (`ensures i < a.len && a[i] == result`).
- In `ensures`: `result` is the returned value (`result.0`, `result.1`, ... for a tuple);
  `old(p)` is the value a `&mut` parameter had at entry; a bare `&mut` parameter name is its
  value at exit.
- `ensures` on an `extern fun` is a compile error in v1 (nothing could justify it).
  `requires` on an `extern fun` is allowed and checked like any other.

### 6.2 Semantics

**`requires`.** A call evaluates its arguments, then the callee's `requires` clauses in
source order with the parameters bound. If a clause evaluates to `false`, the call traps
`precondition failed`. If evaluating a clause traps, that trap is the result. Then the body
runs. This holds for every call, including calls from the host to an `export`.

**`ensures`.** No run-time effect, ever. Each clause is a *law about the function*:

> for all arguments, if the call returns (does not trap), the clause is true of the
> arguments, the result and the final values of the `&mut` parameters.

The law is named `f.ensures.k` (`k` counts the function's `ensures` keywords from 0), carries the clause's `proof by` text if there
is one, and is treated exactly like a `law` by `clever test`, `clever prove`, `clever
spec-mutate` and `clever trust`. If evaluating the clause traps on a returned call, the law
is false.

### 6.3 Lowering on the reference path

Lower turns a function `f` with `requires` into two Flow functions: `f`, which evaluates the
clauses, traps `contract` on a false one and then calls `f$impl`; and `f$impl`, the body.
`f` keeps the export name. Functions without `requires` are not split. The interpreter and
the unoptimized pipeline run exactly this. The Lean model's `f` begins with the same checks
(`Trap.contract`), so the model equals the reference semantics, and the `ensures` statement
(emitted as `f.ensures.0.stmt`, §11.4) is

```lean
∀ a b r, f a b = .ok r → (clause a b r) = true
```

(for a function whose model cannot trap: `clause a b (f a b) = true`).

### 6.4 What the optimized pipeline may do

These apply to `clever c`, `clever wasm`, `clever wasm --direct` (not to `clever run`, not
to `clever lean`):

1. The wrapper `f` is always inlined into its callers, so the checks sit in the caller.
2. `f$impl` starts with `assume(clause)` for each `requires` clause. This is sound without
   any proof: every path into `f$impl` passes the check or a discharged copy of it.
3. **With `--use-proofs M`**: after each call to `g`, for each `ensures` clause of `g` whose
   law is recorded `proven` (kernel only, not `proven-native`) in manifest `M` under a key
   that matches the code being compiled (§11.4), Lower splits the clause at its top-level
   `&&` and emits `assume(c)` for each **usable** conjunct `c`. A conjunct is usable iff it
   is a single unsigned comparison whose sides are by-value scalar parameters, `p.len`,
   scalar `result` / `result.k`, literals and constants, all with public labels (§9.2), or
   (amendment, 2026-11-23) such operands combined by `+ - * & | ^ << >>` (checked or
   wrapping) on one unsigned type, e.g. `result < (1u64 << hl)`. The operators are emitted
   unchecked: a proven claim denotes `true`, never a trap (`Kernel.Valid`), so on a run that
   reaches the assumption (the call returned, its `requires` held) none of them traps and the
   unchecked operation computes the same value; division and remainder are not usable (no
   instruction that can fault is emitted). Such a conjunct has no call, no load and no trap
   site, and splitting is sound because the
   proven clause is true and `&&` then implies every conjunct. The operands are the values
   passed: a by-value argument whose variable the call also writes (`f(v, v)` with a `&mut`
   second parameter) is copied before the call. Every other conjunct
   (anything with `old`, a call, an index, division, or a secret) is logged as
   `proven, not used: <reason>` and emits nothing. Without the flag, or without a matching
   entry, nothing is emitted. So an `assume` never adds code, calls or trap sites that the
   reference lacks, and never computes on a secret.
4. `Optimize` folds guards with the fact set (§6.5) and interval analysis. A `requires`
   guard that folds is a **discharged precondition**; any other guard that folds is a
   removed check. Both are logged with their justification.
5. **Loops that keep a `Buf`'s length** (2026-11-15, `Lower.stableBufs`). A `Buf` variable's
   length changes only by `push`/`pushLe…`/`pushBe…`/`append`/`resize`/`truncate`/`clear`
   on the variable itself, an assignment of the whole variable, or passing it as `&mut` to a
   call (element writes, `swap`, `&mut b[i]`, `b.sub(..)` and copy-on-write keep it). For a
   loop (its bounds or condition and measure, and its body) that does none of these to `b`,
   and has no unsafe code, Lower loads `b.len` once at the loop's entry and asserts after
   every load of `b.len` inside that it equals that value; for a parameter the body never
   resizes, the same holds over the whole body (so a `requires … <= b.len` reaches the
   loops). Both are ghost code (SPEC-v2 §1.3): the fact engines read them, and they are
   deleted before C, wasm or JS is emitted, so no code is added. `b[i]` under
   `for (i in lo until b.len)` or `while (i < b.len)` then needs no bounds check
   (`tests/cases/loop_buf_len`, pinned in `tests/perf/expect/checks.toml`).

The interpreter stays total: when it runs optimized Flow (`clever run --target c
[--use-proofs M]`), a false `assume` is an error, not a trap. That run is part of the test
suite, so a wrong discharge is caught on every tested input.

**C emission of `assume`.**

```c
#ifdef CLEVER_CHECK_ASSUMES
#define CLV_ASSUME(c) ((c) ? (void)0 : __builtin_trap())
#else
#define CLV_ASSUME(c) __builtin_assume(c)
#endif
```

`tests/run.sh` builds every program that contains an `assume` both ways and requires
identical results. wasm-direct emits nothing for `assume`.

Honest limit: clang may remove further checks using an emitted assumption. Those removals
are not listed one by one; **every emitted assumption is listed** with its justification
(§12), and that list is what a reader audits.

### 6.5 The fact set

A fact is a comparison `(op, a, b)` over Flow operands, `op ∈ {eq, ne, ult, ule}` after
normalization (`ugt`/`uge` swap operands). Facts are **scoped by the structure of Flow**, so
that a fact is used only where its source dominates:

- Entering an `ite` arm adds the condition (negated in the else arm); entering a loop body
  adds the loop test; an `assume` adds its condition.
- Leaving an arm or a loop body **drops every fact added inside it**. One exception: when
  one arm of an `ite` ends in `trap` or `ret` on every path, the facts at the end of the
  other arm survive the join. That is the guard `if (!c) trap`, which leaves `c`.
- A fact dies when a slot among its operands is assigned. At **loop entry**, before the
  test, every fact naming a slot assigned anywhere in the body is killed (not at the back
  edge: the first iteration must not see it either).

So in `if (p) { x = a[i] }; y = a[i]` the second check stays. A guard condition folds to true when it is syntactically a fact after copy
propagation and constant normalization, or when it follows from two facts by
`a < b ∧ b <= c ⇒ a < c`, `a <= b ∧ b < c ⇒ a < c`, `a <= b ∧ b <= c ⇒ a <= c`, or
`a < b ⇒ a <= b`, `a < b ⇒ a != b`. Nothing else. No arithmetic reasoning: that is what
interval analysis and LLVM are for.

This small engine is what makes "a proven law removes a check" real this week:
`mul(add(a, b), c)` with `add ensures result < P` (proven) and `mul requires a < P` has no
check between the two calls.

### 6.6 Status

| Claim | Status |
|---|---|
| `requires` holds in the body | checked at each call, or discharged (logged: `range`, `fact`, or `ensures g #k [key]`) |
| `ensures` holds | proven if the manifest says so; otherwise tested (`clever test`) or assumed if never tested. Never relied on by the compiler unless proven |
| Fact engine and inliner are correct | tested |
| A proof about the model licenses a change in generated code | rests on *model = interpreter*, which is tested, not proven |

### 6.7 Required tests

`tests/cases/req_*.clvr`: a false `requires` traps `precondition failed` from an internal call
and from an export; clause order (first false clause wins; a trapping clause reports its own
reason); `requires` reading a `&` array; `ensures` with `result`, `result.1`, `old`; a
function with only `ensures` is not split (inspect `clever flow`). `err_req_*.clvr`:
assignment in a clause, `ensures` on `extern`, `old` of a by-value parameter, `result` in
`requires`. `tests/contracts/run.sh`: for `examples/goldilocks_contracts.clvr` (the field code
with contracts and proofs), run `clever prove`, then compile with and without
`--use-proofs`, and check (a) both builds agree on all vectors, (b) the trust report lists
the discharged preconditions, (c) the number of trap sites drops, (d) editing one token of
`add` makes the manifest entry stop matching and the checks return, (e) a manifest with a
forged `proven` status under the wrong key is ignored, (f) `CLEVER_CHECK_ASSUMES` builds
pass, (g) a `proven-native` entry and an unusable conjunct (`old`, a call, a secret) emit no
assume and are logged. Unit tests for the fact engine: each inference rule; fact death on
reassignment; a fact from inside an `ite` arm or a loop body is not used after it; a guard
arm ending in `trap` keeps its fact; a slot assigned late in a loop body kills the fact for
the whole body.

---

## 7. Vectors

Owner: Vector.

### 7.1 Surface

```kotlin
fun quarter(a: Vec<U32, 4>, b: Vec<U32, 4>, c: Vec<U32, 4>, d: Vec<U32, 4>)
    : (Vec<U32, 4>, Vec<U32, 4>, Vec<U32, 4>, Vec<U32, 4>) {
  val a1 = a +% b;  val d1 = rotl(d ^ a1, 16)
  val c1 = c +% d1; val b1 = rotl(b ^ c1, 12)
  val a2 = a1 +% b1; val d2 = rotl(d1 ^ a2, 8)
  val c2 = c1 +% d2; val b2 = rotl(b1 ^ c2, 7)
  (a2, b2, c2, d2)
}

fun xorBlock(out: &mut Bytes, inp: &Bytes, ks: Vec<U8, 16>, off: U64) {
  val x = Vec<U8, 16>.loadLe(inp, off)
  (x ^ ks).storeLe(out, off)
}
```

`Vec<T, N>`: `T ∈ {U8, U16, U32, U64}`, `N` a power of two, `N * bits(T) ∈ {128, 256, 512}`;
and `Vec<U8, 48>` (below, `deinterleave3` and `interleave3`).
Lane 0 is the lowest-addressed lane in memory.

| Form | Type | Meaning (lanewise unless stated) |
|---|---|---|
| `Vec<T,N>(e0, ..., eN-1)` | | lanes, lane 0 first |
| `Vec<T,N>.splat(x)` | | every lane `x` |
| `a +% b`, `a -% b`, `a *% b` | same | modulo `2^bits` |
| `a & b`, `a \| b`, `a ^ b`, `~a` | same | |
| `a << k`, `a >> k`, `rotl(a, k)`, `rotr(a, k)` | same | `k` is a literal or `const`, `k < bits` |
| `mulHi(a, b)` | same, `T <= U32` | high half of each lane product |
| `mulWideLo(a, b)`, `mulWideHi(a, b)` | `Vec<2T, N/2>`, `T <= U32` | full products of lanes `0..N/2-1` / `N/2..N-1` |
| `mulHiDbl(a, b)`, `mulHiDblRound(a, b)` | same, `T` is `U16` or `U32` | lanes read as two's complement: `sat((2ab) >> bits)` and `sat((2ab + 2^(bits-1)) >> bits)`, where `sat` clamps to the signed range (only `a = b = -2^(bits-1)` saturates) |
| `sar(a, k)` | same | arithmetic right shift of the two's-complement lane; `k` constant, `k < bits` |
| `a.eq(b)`, `a.lt(b)` | same | lane is all ones if true, else 0 (unsigned `<`) |
| `a.ltS(b)` | same | lane is all ones if `a < b` with the lanes read as two's complement, else 0 |
| `min(a, b)`, `max(a, b)`, `minS(a, b)`, `maxS(a, b)` | same | the smaller / the larger lane: unsigned, and (`S`) with the lanes read as two's complement |
| `addSat(a, b)`, `subSat(a, b)`, `addSatS(a, b)`, `subSatS(a, b)` | same | the sum / the difference clamped to `0 .. 2^bits - 1`, and (`S`) of the lanes read as two's complement, clamped to `-2^(bits-1) .. 2^(bits-1) - 1` |
| `blend(m, a, b)` | same; `m` has the type of `a` and `b` | bit by bit, not lanewise: the bit of `a` where the bit of `m` is 1, the bit of `b` where it is 0: `(m & a) \| (~m & b)` |
| `countBits(a)` | same | the number of set bits of the lane |
| `concat(a, b)` | `Vec<T, 2N>`; `a`, `b` of 128 or 256 bits | lanes `0..N-1` = `a`, lanes `N..2N-1` = `b` |
| `lowHalf(a)`, `highHalf(a)` | `Vec<T, N/2>`; `a` of 256 or 512 bits | lanes `0..N/2-1` / lanes `N/2..N-1` of `a` |
| `anyNonZero(a)`, `allNonZero(a)` | `Bool` | is some lane / is every lane non-zero |
| `orLanes(a)`, `maxLane(a)`, `minLane(a)` | `T` | the bitwise or, the unsigned maximum and the unsigned minimum of all lanes |
| `laneMask(a)` | `U64` | bit `i` is the top bit of lane `i`, for `i < N`; bits `N .. 63` are 0 |
| `maskBits(a)` | `U64`; `a: Vec<U8, N>`, `N` = 16, 32, 64 | bit `i` is bit `i mod 8` of lane `i`, for `i < N`; bits `N .. 63` are 0 |
| `a.lane(i)`, `a.withLane(i, x)` | `T` / same | `i` constant, `i < N` |
| `a.shuffle(i0, ..., iN-1)` | same | result lane `j` = `a` lane `ij`; constants `< N` |
| `shuffle2(a, b, i0, ..., iN-1)` | same | index `< N` picks from `a`, `N..2N-1` from `b`; constants |
| `lookup16(table, idx)`, `lookup32(table, idx)`, `lookup64(table, idx)` | `Vec<U8, N>`; `table: Vec<U8, M>` (`M` = 16, 32, 64), `idx: Vec<U8, N>` | result lane `j` = `table` lane `idx[j]` when `idx[j] < M`, else 0; the indices are run-time values |
| `tbl16(table, idx)` | `Vec<U8, 16>`; both operands `Vec<U8, 16>` | the value of `lookup16`: result lane `j` = `table` lane `idx[j]` when `idx[j] < 16`, else 0; `Secret` operands are accepted (below) |
| `deinterleave3(w)` | `(Vec<U8, 16>, Vec<U8, 16>, Vec<U8, 16>)`; `w: Vec<U8, 48>` | results `a`, `b`, `c` with `a[i] = w[3i]`, `b[i] = w[3i+1]`, `c[i] = w[3i+2]` |
| `interleave4(a, b, c, d)` | `Vec<U8, 64>`; four `Vec<U8, 16>` | result lane `4i + k` = lane `i` of the `k`-th operand |
| `deinterleave4(w)` | `(Vec<U8, 16>, Vec<U8, 16>, Vec<U8, 16>, Vec<U8, 16>)`; `w: Vec<U8, 64>` | results `a`, `b`, `c`, `d` with `a[i] = w[4i]`, `b[i] = w[4i+1]`, `c[i] = w[4i+2]`, `d[i] = w[4i+3]`: the inverse of `interleave4` |
| `interleave3(a, b, c)` | `Vec<U8, 48>`; three `Vec<U8, 16>` | result lane `3i + k` = lane `i` of the `k`-th operand: the inverse of `deinterleave3` |
| `compressLanes(v, keep)`, `compressU16(v, keep)`, `compressU32(v, keep)` | `(Vec<T, N>, U64)`; `v: Vec<T, N>` of 128, 256 or 512 bits, `keep: U64` | lanes with bit `i` of `keep` set move to the front in order, followed by zeros. The count is the population count of the low `N` mask bits. |
| `Vec<U,M>.from(a)` | `Vec<U,M>`, same total bits | reinterpret the little-endian byte image |
| `select(c, a, b)` | same | scalar `Bool` condition (§5) |
| `Vec<T,N>.loadLe(b, off)`, `Vec<T,N>.loadBe(b, off)` | | from a byte place; each lane little/big-endian |
| `a.storeLe(b, off)`, `a.storeBe(b, off)` | | to a `&mut` byte place |
| `Vec<T,N>.load(s, i)`, `a.store(s, i)` | | lanes ↔ elements `i..i+N-1` of a slice place of `T` |
| `Vec<T,N>.loadPartial(s, i, k)` | | lanes `0..k-1` = elements `i..i+k-1` of a slice place of `T`; lanes `k..N-1` = 0; `k <= N` |
| `a.storePartial(s, i, k)` | | elements `i..i+k-1` of a `&mut` slice place of `T` = lanes `0..k-1`; no other element is written; `k <= N` |
| `eor3(a, b, c)`, `rax1(a, b)`, `xar(a, b, k)`, `bcax(a, b, c)` | matching `Vec<U64, N>` with `N = 2, 4, 8`; `eor3` also `U64` | `a^b^c`; `a ^ rotl(b, 1)`; `rotr(a ^ b, k)`, constant `k`; `a ^ (b & ~c)` |

The spellings are exactly these: the forms written `f(a, …)` are functions, not methods
(`a.rotl(7)` is a compile error that names `rotl(a, 7)`), and shuffle indices are separate
constant arguments, not an array (`shuffle2(a, b, [1, 2, 3, 0])` is a compile error that
names `shuffle2(a, b, 1, 2, 3, 0)`; tests `err_vec_rotl_method`, `err_vec_shuffle2_array`).

`lookup16`, `lookup32` and `lookup64` are the operations whose lane selection is a run-time
value (amendment, 2026-11-13): byte-table lookups, for character classes and alphabets
(Base64, hex, UTF-8 validation). They never trap: an index beyond the table gives 0, on
every target. In C each is one `TBL` per 16 indices on NEON, over one, two or four table
registers (`vqtbl1q_u8`, `vqtbl2q_u8`, `vqtbl4q_u8`, whose out-of-range result is the same
0), and a lane-by-lane loop elsewhere; with `-DCLEVER_NO_HW` the loop is used on NEON too.
On x86 with SSSE3 (amendment, 2026-11-14; `#if defined(__SSSE3__)`, so also under AVX2)
each is one `PSHUFB` per 16 table bytes and 16 indices, the results of the table's parts
or-ed. `PSHUFB` has another rule for a large index (it reads the low four bits unless the
top bit is set), so each index is first reduced by the part's offset and `0x70` is added
with unsigned saturation (`PADDUSB`): an index inside the part becomes `0x70 .. 0x7F` and
selects its entry, every other index gets its top bit set and selects 0. The x86 arm is
tested by compiling the vector cases with `clang -arch x86_64` and running them under
Rosetta 2; the AVX-512 VBMI form (`VPERMB`) is not written, because it cannot be run here.
The table size is part of the name because it is the cost: a 16-entry table written as a
64-entry one with zeros costs four table registers per lookup. The targets without vectors
get a tree of selects per index and a range test; **since 2026-11-17** a constant table
there is read from memory instead (`Flow/Scalarize.lean`): when the table is a temp written
by a `Vec<U8, M>(..)` of literals (a temp is written by one instruction and read only where
that write dominates, so it holds those bytes at every lookup), it becomes a data segment of
256 bytes, the table and then zeros, and each lane one load at its index: the index is a
byte, so every index is inside the segment and one beyond the table reads 0. The 63 selects
per byte of `lookup64` made `base64Encode` 97.8 ms per MiB on the JS target; it is 1.05 ms
(SPEC-v3 §17.13). A table computed at run time, a variable written twice or the value of an
`if` keeps the selects. `N` is 16, 32 or 64. Tests:
`tests/cases/vec_lookup` (every backend, against a Python model in
`tests/models/expects/vector.py`; `constTables`: constant tables of 16, 32 and 64 bytes
with each of the 256 byte values as an index; `pickTable`: tables chosen at run time),
`err_vec_lookup_table`, `err_vec_lookup16_table`, `err_vec_lookup_index`,
`err_vec_lookup_name`.

`tbl16` (amendment, 2026-11-25) is `lookup16` at 16 indices with one more promise: no
lowering reads memory at an address, or takes a branch, that depends on the table or the
indices. It is a primitive of its own, so the promise does not rest on the labels of a
program (they are gone after Core), and it is the one lookup the secrecy checker accepts with
a secret index (§9.2). The value is the same on every target for all 256 index values; an
index of 16 or more gives 0.

| Target | `tbl16` |
|---|---|
| C, AArch64 | one `TBL` (`vqtbl1q_u8`) |
| C, x86 with SSSE3 | `PADDUSB` with `0x70`, then one `PSHUFB`: an index below 16 keeps its low four bits and a clear top bit, every other one gets its top bit set, which selects 0 |
| C, wasm SIMD (the default wasm route) and `wasm --direct` with SIMD | one `i8x16.swizzle`. Its timing is the engine's: the wasm specification promises nothing |
| C otherwise (x86 without SSSE3, wasm without SIMD, `-DCLEVER_NO_HW`) | eight lanes at a time in a `uint64_t`: the four low index bits and "the high four bits are 0" become masks, a fixed tree of 15 masked selects `a ^ ((a ^ b) & m)` over the 16 splatted table bytes, the range mask last. The masks pass through the value barrier of `ctBool` (§9.5) |
| JS, `wasm --direct` without SIMD, the reference wasm emitter | the same tree on 32-bit words, four lanes at a time (`Flow/Scalarize.lean`): shifts, `&`, `\|`, `^` and subtraction only. The constant-table load of `lookup16` is never used. What a JavaScript or wasm engine makes of integer arithmetic is not controlled |
| GPU (Metal, WGSL, CUDA) | not available: `Vec` values cannot be used on the GPU |
| interp, Lean model | `VecPrim.eval`; a case per table lane (`clvTbl16`) |

Tests: `tests/cases/vec_tbl16` and `tests/cases/sec_tbl16` (every backend against the Python
model: each byte value as the index of each lane, tables loaded and constant);
`tests/sec/check_tbl16.py` (the C arms, each compiled and compared with the rule on random
tables, on x86-64 under Rosetta 2 too; no conditional branch and no data-dependent address in
the code clang makes of any arm, in both wasm routes or in the JS);
`tests/asm/tbl16.toml`. The laws `tree_in_range` and `tree_out_of_range` (the tree of masked
selects, one lane) and `pshufb_index` (the x86 rule) of `tests/cases/vec_tbl16.clvr` are proven by the Clever kernel;
they are about scalar Clever copies of the two forms, which the tests tie to the generated
code.

`eor3(a, b, c)` on three `U64` (amendment, 2026-11-25) is `(a ^ b) ^ c`, two exclusive-ors of
general registers on every target (`EOR3` works on vector registers only); it exists so that code over `U64` and over `Vec<U64, 2>` reads the
same. An untyped literal takes the type `U64` when another operand is a `U64`.

The reductions (amendment, 2026-11-14) turn a vector into a scalar, which is how a vector
result reaches control flow: `if (anyNonZero(errors))`, `if (maxLane(v) >= 128)`,
`ctz(laneMask(v.eq(x)))` for the position of the first match. They are pure and never
trap, and are defined on every vector type, `Vec<U8, 48>` included. `laneMask` is the
`movemask` of other languages with one fixed layout: lane 0 is bit 0, whatever the lane
type, and only the top bit of a lane counts, so on the result of a comparison (lanes of
all ones or 0) it is one bit per true lane. In C, under
`#if defined(__clang__) && __clang_major__ >= 15 && !defined(CLEVER_NO_HW)`, they are
clang's vector builtins: `__builtin_reduce_or(a) != 0` and `__builtin_reduce_min(a) != 0`
(NEON: one `UMAXV` / `UMINV` and a test), `__builtin_reduce_max` / `_min` (`UMAXV` /
`UMINV`), `__builtin_reduce_or` (no instruction does this: the halves or-ed, then scalar
shifts), and for `laneMask` the comparison `a < 0` of every 128 bits converted to a vector
of `_Bool`, whose bytes are the mask (x86: `PMOVMSKB`; NEON has no such instruction, and
LLVM's multiply-free sequence is `CMLT`, `AND` with the bit of each lane, `EXT`, `ZIP1`,
`ADDV`; of a comparison the `CMLT` goes away). For 32 and 64 byte lanes on NEON the same
`CMLT` and `AND` per 16 bytes are followed by three rounds of pairwise `ADDP` over all of
them and one move, written with intrinsics under `#if defined(__ARM_NEON)`. The other arm
is a loop over the lanes. The targets without vectors fold the lanes. Tests:
`tests/cases/vec_reduce` (every backend; every lane type, 128 to 512 bits, a set and a
clear lane at every position), `err_vec_reduce_type`, `err_vec_reduce_method`,
`err_vec_reduce_reserved`.

`min`, `max`, the saturating `addSat` and `subSat`, their signed forms and `a.ltS(b)`
(amendment, 2026-11-14) are lanewise, pure and never trap. Lanes have no signed type; as
with `sar` and `mulHiDbl`, a name ending in `S` reads both operands as two's complement.
`blend` is the bitwise select: with a mask from a comparison it picks whole lanes
(`blend(a.lt(b), a, b)` is `min(a, b)`), with any other mask it picks bits. It differs
from `select(c, a, b)`, whose condition is one `Bool` for the whole vector. In C `ltS` is
`<` on the signed vector type (NEON `CMGT`) and `blend` is `(m & a) | (~m & b)`, which
LLVM makes one `BSL` (or `BIF` / `BIT`); the others are `__builtin_elementwise_min` /
`_max` / `_add_sat` / `_sub_sat` on the unsigned or the signed vector type under the
condition above (NEON: `UMIN`, `UMAX`, `SMIN`, `SMAX`, `UQADD`, `UQSUB`, `SQADD`, `SQSUB`,
one instruction each; 64-bit lanes have no `UMIN` and get a compare and a `BIF`), and
plain vector arithmetic in the other arm: a comparison and a bitwise select for `min` /
`max`, `(a + b) | (a + b < a)` and `(a - b) & (a > b)` for the unsigned saturations, and
for the signed ones the wrapped result replaced, where the signs show an overflow, by the
bound on the side of `a`'s sign. Tests: `tests/cases/vec_minmax` (every backend; every
lane type, with every pair of the edge lanes of §7.6), `err_vec_blend_bool`,
`err_vec_blend_type`, `err_vec_min_scalar`, `err_vec_max_method`, `err_vec_addsat_mixed`.

`loadPartial` and `storePartial` (amendment, 2026-11-14) are the load and the store for the
end of a buffer: `k` elements, where `k` is a run-time value from 0 to `N`. They read and
write the `k` elements `i .. i+k-1` and nothing else, so a tail needs no padding and no
copy by hand, and the bounds guarantee is the usual one: the trap `index out of bounds`
iff `k > N` or the `k` elements are not inside the place (§7.3). They exist in the element
form only (a place with elements of the lane type; bytes for `Vec<U8, N>`); wider lanes
over bytes are `Vec<T, N>.from(Vec<U8, M>.loadPartial(b, i, k))`. They are not
primitives but blocks of existing operations, which every backend already has:

```
Vec<T, N>.loadPartial(s, i, k)          v.storePartial(s, i, k)
{ val o = i; val c = k                  { val x = v; val o = i; val c = k
  var t: Array<T, N> = [0; N]             var t: Array<T, N> = [0; N]
  t.sub(0, c).copyFrom(s.sub(o, c))       x.store(t, 0)
  Vec<T, N>.load(t, 0) }                  s.sub(o, c).copyFrom(t.sub(0, c)) }
```

The index is evaluated before the count, and both before the checks; a store evaluates
the vector first. In C this is a `memcpy` of `k` elements into or out of a vector on the
stack: NEON has no load or store with a run-time length, so there is no single
instruction to name (AVX-512 and SVE have masked ones; they are not used). Tests:
`tests/cases/vec_partial` (every backend; every count from 0 to `N + 1`, places that end
inside the vector), `err_vec_loadpartial_args`, `err_vec_loadpartial_elems`,
`err_vec_storepartial_ref`, `err_vec_storepartial_type`, `err_vec_storepartial_elems`.

`countBits`, `concat`, `lowHalf` and `highHalf` (amendment, 2026-11-14) are pure and never
trap. `countBits` (the population count) is lanewise on every vector type; in C it is
`__builtin_elementwise_popcount` where clang has it (NEON: `CNT` on bytes, and for wider
lanes `CNT` followed by pairwise adds) and a loop of `__builtin_popcountll` over the
lanes otherwise or with `-DCLEVER_NO_HW`; the targets without vectors count pairs, nibbles
and bytes in place. `concat` and the halves move whole lanes between the vector sizes
(128, 256 and 512 bits; `Vec<U8, 48>` takes no part); in C they are
`__builtin_shufflevector`, which costs nothing on NEON, where a wide vector is already a
group of 128-bit registers. Tests: `tests/cases/vec_split` (every backend),
`err_vec_concat_size`, `err_vec_concat_mixed`, `err_vec_half_size`, `err_vec_half_type`,
`err_vec_countbits_method`.

`compressLanes` (amendment, 2026-11-14) is the stream compaction of a minifier or a
tokenizer: the bytes to keep move to the front, in order, and the count says how far the
output advances; a loop stores all lanes at its running offset and adds the count, so
the next store overwrites the zero lanes. It is pure and never traps. The lanes to keep are
a `U64` bit mask, bit `i` for lane `i` (AVX-512's `VPCOMPRESSB` takes the same mask), not a
vector, because that is the form a scanner has them in: a byte class of 64 bytes is one
`U64` built from `laneMask` and combined with other masks, such as the inside of strings
from `clmulLo`, in scalar code; of a comparison `v.eq(x)` the mask is `laneMask(v.eq(x))`.
The name is not `compress`, which `lib/crypto` and the examples use for their own block
functions. The 128-bit C lowering on NEON uses two `TBL`, as in simdjson's minifier:
each byte of the mask selects from a 256-entry table the eight indices of its kept lanes
followed by `0x80` (beyond the table, so `TBL` gives 0), the high byte's with 8 added, and
the first `TBL` packs each half of `v` in place; the second, by a row chosen by the low
byte's count, moves the high half's lanes down next to the low half's and gives 0 above
them. The count, and the low byte's count that picks the row, are loads from a 256-entry
table of byte population counts (one load each, instead of `CNT` and `ADDV` and two moves
between register files; measured on `bench/json`'s minifier). On x86
with SSSE3 the same tables drive two `PSHUFB`, whose rule for an index with the top bit
set is the same 0. Elsewhere, and with `-DCLEVER_NO_HW`, it is a loop over the lanes. The
targets without vectors compare the running count of kept lanes below each lane with each
result lane. All 65,536 masks (with random upper bits) on four vectors give the same lanes
and count on the NEON, x86-64 (Rosetta 2) and portable arms as a scalar reference, also
under ASan and UBSan; `tests/asm/compress.toml` pins the two `TBL`. Tests:
`tests/cases/vec_compress` (every backend, against a Python model; every single lane, every
prefix, masks with upper bits set, a compaction loop that runs out of room),
`err_vec_compress_type`, `err_vec_compress_mask`, `err_vec_compress_width`,
`err_vec_compress_method`, `err_vec_compress_reserved`, `err_vec_compress_result`.

AVX-512 compacts vectors with `VPCOMPRESSD` for U32 lanes and `VPCOMPRESSB/W` for U8/U16
lanes with VBMI2. The AVX2 wide lowering compacts each 128-bit chunk and joins them at their
prefix counts. `compressU16` and `compressU32` accept secret operands and use fixed-address
shuffles or masked insertion in their fallbacks.

`maskBits` (amendment, 2026-11-15) packs a byte mask whose lanes are 0 or 0xFF into a
`U64`, as `laneMask` does, but reads bit `i mod 8` of lane `i` instead of its top bit, so on
NEON it is the AND with the lanes' bit weights and three pairwise adds, without the `CMLT`
that `laneMask` needs for a mask LLVM cannot see to be 0 or 0xFF (a table lookup's result:
the whitespace of `bench/json`'s minifier is one `lookup16`, one comparison and
`maskBits`). On lanes of 0 or 0xFF both give the same; on others `maskBits` is still
defined, by its bits. It is pure and never traps; the other arm and `-DCLEVER_NO_HW` are a
loop over the lanes; the targets without vectors shift, mask and or the lanes. 200,000
random vectors agree on the NEON, portable, ASan/UBSan and x86-64 (Rosetta 2) builds.
Tests: `tests/cases/vec_maskbits` (every backend, against a Python model; 16, 32 and 64
lanes, every lane alone, a table-lookup mask compared with `laneMask`),
`err_vec_maskbits_type`, `err_vec_maskbits_shape`, `err_vec_maskbits_method`,
`err_vec_maskbits_reserved`.

`deinterleave3` and `interleave4` (amendment, 2026-11-13) split and merge byte streams that
take turns in memory (RGB pixels, the 3-to-4 regrouping of Base64). Both are pure and never
trap. `Vec<U8, 48>` is a vector shape for this purpose alone (384 bits, bytes only; every
operation of §7.1 works on it, and it is loaded and stored like any vector, with the bounds
check of 48 bytes). In C both are `__builtin_shufflevector` with a strided mask; LLVM makes
`deinterleave3` of a loaded vector one `LD3` and a stored `interleave4` one `ST4` on NEON,
and shuffles elsewhere. Tests: `tests/cases/vec_interleave` (every backend),
`err_vec_deinterleave_type`, `err_vec_interleave_type`, `err_vec_shape48`.

`deinterleave4` and `interleave3` (amendment, 2026-11-17) are their inverses, for the
4-to-3 regrouping of Base64 decoding (SPEC-v3 §17.13): four byte streams out of a
`Vec<U8, 64>`, and three `Vec<U8, 16>` into a `Vec<U8, 48>`. Pure, never trapping, and
done the same way everywhere: `VecPrim.eval` is the reference; in C strided
`__builtin_shufflevector`s, of which LLVM makes one `LD4` for a loaded `deinterleave4` and
one `ST3` for a stored `interleave3` on NEON (checked in the assembly of `base64Decode`)
and shuffles elsewhere; lane moves on the targets without vectors; tuples of lanes in the
Lean model. Tests: `tests/cases/vec_interleave` (`split4`, `join3`, `regroup43`, and
`roundTrips`: each pair undoes the other; every backend), `err_vec_deinterleave4_type`,
`err_vec_interleave3_type`.

### 7.2 Typing

- `Vec` is a value type. Allowed: `val` / `var`, by-value parameters and results of
  functions that are neither `export` nor `extern`, tuple components, `select`.
- **Local vector arrays.** `var x: Array<Vec<T, N>, M>` is allowed as a local variable and
  nowhere else: not as a parameter (by value or borrowed), result, record field, `const` or
  array element. `x[i]` reads and writes with the usual bounds check (constant indices
  fold). It is a zero-filled stack slot accessed with `vload` / `vstore`; LLVM promotes it
  to registers once loops unroll. This is what wide states need (16 state vectors of 4-way
  ChaCha20, BLAKE3's `m[SCHEDULE[r][i]]`). wasm-direct rejects it like any `Vec`.
- Not allowed in v1: `Vec` in any other array, in records, slices, `const`, `export` /
  `extern` signatures, `&` / `&mut` parameters. Keep round keys and tables in byte or word arrays and
  load them. Error: `Vec values live in locals; store them with .storeLe / .store`.
- Checked `+ - *`, `/`, `%`, comparison operators and `==` on `Vec` are compile errors that
  name the wrapping or method form. Both operands of a binary operator have the same vector
  type; there is no implicit splat.
- A non-constant shift, rotate, lane or shuffle index is a compile error.

### 7.3 Semantics and traps

Every operation except load and store is a primitive: lanewise over naturals as in the
table, total, never traps. Reference: `VecPrim.eval`.

| Operation | Traps `index out of bounds` iff |
|---|---|
| `loadLe` / `loadBe` / `storeLe` / `storeBe` at byte offset `off` | `off > b.len \|\| N * bytes(T) > b.len - off` |
| `load` / `store` at element `i` | `i > s.len \|\| N > s.len - i` |
| `loadPartial` / `storePartial` of `k` elements at element `i` | `k > N \|\| i > s.len \|\| k > s.len - i` |

Store evaluates the vector, then the place and offset, then checks, then writes.

### 7.4 Lowering

| Backend | Lowering |
|---|---|
| Flow | Locals of `VTy.vec`; `prim` for operations; `vload` / `vstore` after the usual bounds check; big-endian forms add a byte shuffle |
| C | `typedef uint32_t clv_v4u32 __attribute__((vector_size(16)));` and the like. Operators and `__builtin_shufflevector`, `__builtin_convertvector`; lane access `v[i]`; load/store and `from` through `__builtin_memcpy`. `sar` is `>>` on the signed vector type. `mulHiDbl` / `mulHiDblRound` on 128-bit vectors use `vqdmulhq_s16/s32` / `vqrdmulhq_s16/s32` under `#if defined(__ARM_NEON)` and the plain widening expression otherwise (and for wider vectors). `eor3` / `rax1` / `xar` / `bcax` use `veor3q_u64` etc. under `#if defined(__ARM_FEATURE_SHA3)` and the plain expression otherwise. The reductions, `min` / `max` and the saturating operations use clang's `__builtin_reduce_*` and `__builtin_elementwise_*` under `#if defined(__clang__) && __clang_major__ >= 15` and plain vector arithmetic or a loop over the lanes otherwise (§7.1). `-DCLEVER_NO_HW` selects the plain arm of every such `#if`. The file `#error`s on a big-endian target. No NEON intrinsic appears outside such `#if` blocks |
| wasm-c | The same C; `-msimd128` is added to the clang flags **only** for modules that contain a `Vec`, so scalar modules stay wasm MVP. Wider vectors are split by LLVM |
| wasm-direct | `Flow/Scalarize.lean`, before the wasm legalizer: every `vec l n` local, parameter and result becomes `n` scalar lanes, `vload` / `vstore` one access per lane, each primitive its `VecPrim.eval` lane by lane (implemented with §8; until then a compile error `Vec is not supported by the reference wasm emitter`) |
| lean | `Vector UIntN n`; operations are `Vector.zipWith` / `map` helpers in the model prelude; `from` goes through `BitVec` |
| interp | `PVal.vec`, `VecPrim.eval`, `vload` / `vstore` per §2 F4 |

Clever does not auto-vectorize; LLVM still may. A `Vec` operation is an instruction the
programmer asked for.

### 7.5 Status

All tested. "The C vector operation equals `VecPrim.eval`" is tested per primitive. Proofs
about vector code are expected to go through `clever equiv` against a scalar version (random
testing first); tactic support for `Vector` goals is not promised. Vector operations are
outside the Clever kernel's fragment (SPEC-v3 §9): `proof by bv` on a `law` over vector values
fails with `not in the kernel fragment`, naming `Vec`. Such a law is tested (`clever test`),
or proven against the Lean model by `proof by lean:` (`tbl16_rule`, every lane of `tbl16`, and
`eor3_vec_is_xor` in `tests/cases/vec_tbl16.clvr`).

### 7.6 Required tests

`tests/vec/run.sh`: for every primitive and every allowed `(T, N)`, a generated program
applies it to 1,000 seeded random inputs plus the edge lanes `{0, 1, 2^b-1, 2^(b-1)}`, and
the C result (native, `-O0` and `-O3`), the wasm-c result and `VecPrim.eval` must agree.
`tests/cases/vec_*.clvr` with Python models: each row of §7.1; loads and stores at offsets
0..3 and at the last valid offset; out-of-range load traps; `from` between every pair of
lane widths; shuffles including duplicates; local `Array<Vec<..>, M>` with constant and
variable indices and an out-of-range index. `mulHiDbl*` and `sar` include the lanes
`2^(b-1)` and `2^(b-1) ± 1` in every position. `Clever/Tests/VecPrim` holds the `emitLean`
differential of §2 F3 for every vector primitive. `err_vec_*.clvr`: each rule of §7.2.
`examples/chacha20.clvr` against RFC 8439 vectors on interp, C, wasm-c and lean.

---

## 8. Hardware intrinsics

Owner: Vector.

### 8.1 Design

A hardware intrinsic **is its reference implementation**: an ordinary Clever function in the
prelude `Clever/Prelude/hw.clvr`, marked `@hw("name")`. The prelude is embedded in the
compiler and added to a program only when the program names one of its functions, so other
programs are unaffected. `@hw` is rejected in user files.

- The interpreter, the Lean model, wasm-c and wasm-direct compile the reference body like
  any other code. There is no second definition to keep in sync.
- The C backend prints, for each used intrinsic,

  ```c
  static inline clv_v16u8 clv_hw_aesEncRound(clv_v16u8 s, clv_v16u8 k) {
  #if defined(__ARM_FEATURE_AES) && !defined(CLEVER_NO_HW)
    return (clv_v16u8)veorq_u8(vaesmcq_u8(vaeseq_u8((uint8x16_t)s, vdupq_n_u8(0))), (uint8x16_t)k);
  #elif defined(__AES__) && !defined(CLEVER_NO_HW)
    return (clv_v16u8)_mm_aesenc_si128((__m128i)s, (__m128i)k);
  #else
    /* the compiled reference body */
  #endif
  }
  ```

  and the Flow optimizer never inlines a function with `Func.hw` set on the C path. The
  wrapper is `always_inline` (§4.7).
- **A reference body cannot trap**, because the instruction cannot. `Clever/Tests/Hw.lean`
  fails the compiler build if any `@hw` function has a trap site left after `Optimize`
  (write the bodies with `+%`, constant loop bounds and constant shifts). "No trap site" rests on interval analysis, so it is *tested*.
- The instruction is chosen at C compile time from the target's feature macros, except
  for the AES and carry-less multiply intrinsics where the build names no CPU with them:
  there the code that reaches them is printed twice and the CPU picks a copy at run time
  (§8.6).
- **"The instruction computes the reference" is assumed.** It is tested (§8.4) and listed in
  the trust report once per intrinsic used.
- **Queries** are the exception: `aesHardware()` (§8.2) does not compute anything; its arms
  answer a question about the build and differ from its reference body by design. The
  reference answer (`false`) is what the interpreter, the Lean model and wasm see, so proofs
  cover that answer only, and a program may use a query only to choose between paths that
  are each correct.

### 8.2 The intrinsics

Byte and lane conventions: lane `i` of a `Vec<U8, 16>` is byte `i` of the AES block as it
lies in memory (FIPS 197 `in[i]`, state `s[r][c] = in[r + 4c]`). In SHA state vectors lane 0
is the first variable named.

| Intrinsic | Type | Reference | arm64 lowering | Feature macro |
|---|---|---|---|---|
| `aesEncRound(s, k)` | `(Vec<U8,16>, Vec<U8,16>) → Vec<U8,16>` | `MixColumns(ShiftRows(SubBytes(s))) ^ k` | `veorq_u8(vaesmcq_u8(vaeseq_u8(s, 0)), k)` | `__ARM_FEATURE_AES` |
| `aesEncLastRound(s, k)` | same | `ShiftRows(SubBytes(s)) ^ k` | `veorq_u8(vaeseq_u8(s, 0), k)` | `__ARM_FEATURE_AES` |
| `aesDecRound(s, k)` | same | `InvMixColumns(InvSubBytes(InvShiftRows(s))) ^ k` | `veorq_u8(vaesimcq_u8(vaesdq_u8(s, 0)), k)` | `__ARM_FEATURE_AES` |
| `aesDecLastRound(s, k)` | same | `InvSubBytes(InvShiftRows(s)) ^ k` | `veorq_u8(vaesdq_u8(s, 0), k)` | `__ARM_FEATURE_AES` |
| `aesInvMixColumns(s)` | `Vec<U8,16> → Vec<U8,16>` | `InvMixColumns(s)` | `vaesimcq_u8(s)` | `__ARM_FEATURE_AES` |
| `aesEncRound4(s0, s1, s2, s3, k)` | `(Vec<U8,16>)⁵ → (Vec<U8,16>)⁴` | `aesEncRound(s_i, k)` for each block | four times the above | `__ARM_FEATURE_AES` |
| `aesEncLastRound4(s0, s1, s2, s3, k)` | same | `aesEncLastRound(s_i, k)` for each block | four times the above | `__ARM_FEATURE_AES` |
| `aesSubWord(w)` | `U32 → U32` | the S-box on each byte of `w` (FIPS 197 §5.2 SubWord) | `vaeseq_u8(vdupq_n_u32(w), 0)`, lane 0 | `__ARM_FEATURE_AES` |
| `clmulLo(a, b)` | `(Vec<U64,2>, Vec<U64,2>) → Vec<U64,2>` | carry-less product of lane 0 of `a` and lane 0 of `b`; low 64 bits in lane 0, high in lane 1 | `vmull_p64` | `__ARM_FEATURE_AES` |
| `clmulHi(a, b)` | same | the same for lane 1 of each | `vmull_high_p64` | `__ARM_FEATURE_AES` |
| `crc32u8(crc, data)` | `(U32, U8) → U32` | IEEE 802.3 CRC-32 (reflected polynomial `0xEDB88320`) update with 1 byte | `__crc32b(crc, data)` | `__ARM_FEATURE_CRC32` |
| `crc32u32(crc, data)` | `(U32, U32) → U32` | IEEE 802.3 CRC-32 update with 4 little-endian bytes | `__crc32w(crc, data)` | `__ARM_FEATURE_CRC32` |
| `crc32u64(crc, data)` | `(U32, U64) → U32` | IEEE 802.3 CRC-32 update with 8 little-endian bytes | `__crc32d(crc, data)` | `__ARM_FEATURE_CRC32` |
| `crc32cu8(crc, data)` | `(U32, U8) → U32` | Castagnoli CRC-32C (RFC 3720, reflected polynomial `0x82F63B78`) update with 1 byte; x86: `_mm_crc32_u8` under `__SSE4_2__` | `__crc32cb(crc, data)` | `__ARM_FEATURE_CRC32` |
| `crc32cu32(crc, data)` | `(U32, U32) → U32` | CRC-32C update with 4 little-endian bytes; x86: `_mm_crc32_u32` | `__crc32cw(crc, data)` | `__ARM_FEATURE_CRC32` |
| `crc32cu64(crc, data)` | `(U32, U64) → U32` | CRC-32C update with 8 little-endian bytes; x86-64: `_mm_crc32_u64` (32-bit x86: two `_mm_crc32_u32`, low word first) | `__crc32cd(crc, data)` | `__ARM_FEATURE_CRC32` |
| `udotU8(acc, a, b)` | `(Vec<U32,4>, Vec<U8,16>, Vec<U8,16>) → Vec<U32,4>` | 4-way unsigned byte dot product per `U32` lane, wrapping accumulate | `vdotq_u32(acc, a, b)` | `__ARM_FEATURE_DOTPROD` |
| `sha256Rounds4(abcd, efgh, wk)` | `(Vec<U32,4>)³ → (Vec<U32,4>, Vec<U32,4>)` | four rounds of FIPS 180-4 §6.2.2 step 3 with `wk` lane `i` = `W[t+i] + K[t+i]`; returns the new `(abcd, efgh)` | `vsha256hq_u32(abcd, efgh, wk)`, `vsha256h2q_u32(efgh, abcd, wk)` | `__ARM_FEATURE_SHA2` |
| `sha256Sched4(w0, w1, w2, w3)` | `(Vec<U32,4>)⁴ → Vec<U32,4>` | `W[16..19]` from `w_i = W[4i..4i+3]` (§6.2.2 step 1) | `vsha256su1q_u32(vsha256su0q_u32(w0, w1), w2, w3)` | `__ARM_FEATURE_SHA2` |
| `sha512Rounds2(ab, cd, ef, gh, wk)` | `(Vec<U64,2>)⁵ → (Vec<U64,2>)⁴` | two rounds of FIPS 180-4 §6.4.2 step 3 with `wk` lane `i` = `W[t+i] + K[t+i]`; returns the new `(ab, cd, ef, gh)` | `x = vaddq_u64(vextq_u64(wk, wk, 1), gh)`, `T = vsha512hq_u64(x, vextq_u64(ef, gh, 1), vextq_u64(cd, ef, 1))`; result `(vsha512h2q_u64(T, cd, ab), ab, vaddq_u64(cd, T), ef)` (derivation below) | `__ARM_FEATURE_SHA512` |
| `sha512Sched2(w0, w1, w4, w5, w7)` | `(Vec<U64,2>)⁵ → Vec<U64,2>` | `W[16..17]` from `w_i = W[2i..2i+1]` (§6.4.2 step 1) | `vsha512su1q_u64(vsha512su0q_u64(w0, w1), w7, vextq_u64(w4, w5, 1))` | `__ARM_FEATURE_SHA512` |
| `aesHardware()` | `() → Bool` | `false` (a query, below) | `true` | `__ARM_FEATURE_AES`; x86: `__AES__` and `__PCLMUL__` |

**The SHA lowerings** (confirmed by §8.4 on the M5). ACLE passes SHA512H / SHA512H2
`Qd, Qn, Vm.2D` as `vsha512h(2)q_u64(x, n, m)`, the accumulator `x` first. From the Arm ARM
pseudocode, with lane 0 the low half: SHA512H computes `hi = x.hi + Σ1(m.hi) + Ch(m.hi,
n.lo, n.hi)`, then `u = hi + m.lo` and `lo = x.lo + Σ1(u) + Ch(u, m.hi, n.lo)`; SHA512H2
computes `hi = x.hi + Σ0(m.lo) + Maj(n.lo, m.hi, m.lo)` and `lo = x.lo + Σ0(hi) + Maj(hi,
m.lo, m.hi)`. Take `m = ext(cd, ef) = (d, e)`, `n = ext(ef, gh) = (f, g)` and `x = (wk[1] +
g, wk[0] + h)`. Then SHA512H's high lane is round `t`'s `T1`, `u = d + T1` is the new `e`,
and its low lane is round `t+1`'s `T1'` (that round's `e, f, g, h` are `u, e, f, g`). So
`T = (T1', T1)`, `cd + T = (c + T1', d + T1)` is `(e, f)` after two rounds, and SHA512H2 on
`(T, cd, ab)` gives `(a'', a')`, the new `(a, b)`. After two rounds the new `(c, d)` is the
old `(a, b)` and the new `(g, h)` the old `(e, f)`. SHA-256 needs no such work:
`vsha256hq_u32(abcd, efgh, wk)` and `vsha256h2q_u32(efgh, abcd, wk)` are four rounds on the
named state, both from the old `abcd`.

**The AES rounds.** The shape is the x86 one (round key added last), so one source maps to
both instruction sets. On arm64 the `EOR` of a round folds into the `AESE` of the next one
(`AESE(x ^ k, 0)` is `AESE(x, k)`; LLVM has that rewrite), and the compiled rounds are adjacent
`AESE`/`AESMC` pairs: eight blocks of AES-128-CTR through `aesEncRound4` are 80 `AESE` and 72
`AESMC` with no `EOR` between them (`tests/asm/aes_ctr.toml`), and one block of decryption is
10 `AESD` and 9 `AESIMC` (`aes_dec.toml`). Decryption is the equivalent inverse cipher of FIPS
197 §5.3.5: `aesDecRound` takes `aesInvMixColumns` of the middle round keys. Key expansion uses
`aesSubWord`; RotWord and Rcon are ordinary code.

The reference is constant time: no table, no branch. SubBytes is the 115-gate Boolean circuit of
Boyar and Peralta on bit planes in `U64` words. One block fills a quarter of the word bits and
four blocks fill them all, so `aesEncRound4` costs about a third of four `aesEncRound` where the
reference is the code. AES-128-ECB over 16 KiB on an M5 Max, MB/s, one block and four blocks
per round call: `-DCLEVER_NO_HW` 88 and 273, `clever wasm` (Node 24) 91 and 270, `clever wasm
--direct` 89 and 269. With the instructions, AES-128-CTR over 16 KiB (`lib/crypto/aes.clvr`,
`aes128_ctr32`): 18.6 GB/s, OpenSSL 18.4, a loop of eight blocks in C with the same
instructions 20.0.

**The query `aesHardware`** (2026-12-05). Whether AES-GCM built from the AES intrinsics and
`clmulLo`/`clmulHi` runs on the instructions: `true` under `__ARM_FEATURE_AES` (which covers
PMULL) or under both `__AES__` and `__PCLMUL__`, `false` in the reference body, which is what
the interpreter, the Lean model, both wasm routes and `-DCLEVER_NO_HW` run. It is not
"instruction equals reference": the arms differ from the body by design, the trust report says
so, and `tests/hw/check.py` checks the answer of each build instead (1 in the Arm and the
`-maes -mpclmul` x86 builds; 0 with `-DCLEVER_NO_HW` and in the interpreter). Where the
build names no CPU with both (a Linux release build, or `-maes` alone) it is one of the
intrinsics chosen at run time (§8.6) and answers what the CPU probe found, which is also the
path AES-GCM then takes. Use it only to choose between correct paths: TLS 1.3
prefers ChaCha20-Poly1305 when it is `false`, because the reference AES-GCM is about 16 times
slower.

**x86.** The AES intrinsics use `AESENC`, `AESENCLAST`, `AESDEC`, `AESDECLAST` and `AESIMC`
(`<wmmintrin.h>`) under `__AES__`, and `clmulLo` / `clmulHi` use `PCLMULQDQ` (selectors `0x00`,
`0x11`) under `__PCLMUL__`. The other intrinsics have no x86 arm; x86 runs their reference
bodies.

The SHA-3 helpers (`eor3`, `rax1`, `xar`, `bcax`) are vector primitives (§7), not prelude
functions, because their references are one-line expressions.

### 8.3 Constant time

Every intrinsic of `Clever/Prelude/hw.clvr` is constant time: there is no variable-time
exemption. A call takes secrets in any parameter, without `declassify`. **If one argument is
secret** (a value, or memory borrowed by `&` or `&mut`), **every result is secret**, each
component of a tuple too, and all memory the call borrows by `&mut` must be declared secret.
With only public arguments the results are public. Labels have no run-time form, so both
calls are the same instruction (`tests/sec/run.sh` compares the C). Only the intrinsic
itself is label-polymorphic: a function that wraps one declares its labels (§9.2), and so do
the prelude's helpers (`hw...`) and the GPU intrinsics.

`Secrecy.checkConstantTime` makes this sound: it checks the body of each intrinsic a program uses, and the
helpers it calls, with **every parameter, result and annotated variable secret**. It rejects
what §9.2 rejects, and also a `declassify` and a secret `Bool` that becomes data (§9.5: the body
is compiled without the barrier such a place needs). `Clever/Tests/Hw.lean` runs it on the whole
prelude and on mutants that it must reject. That the instructions take data-independent time is
assumed (§9.4).

### 8.4 Status and required tests

| Claim | Status |
|---|---|
| Reference body is the AES / SHA / CRC / DotProd primitive | AES: tested against a FIPS 197 model built from the definition of the S-box, which is checked against FIPS 197 appendices B and C and SP 800-38A F.1 and F.5. SHA: tested against an independent FIPS 180-4 model and, through `lib/crypto`, the NIST vectors. `clmulLo`/`clmulHi`: tested against a schoolbook GF(2) product. `crc32u8`/`crc32u32`/`crc32u64`: tested against `zlib.crc32`. `crc32cu8`/`crc32cu32`/`crc32cu64`: tested against a bitwise RFC 3720 model (itself checked on the RFC's `123456789` vector), on the Arm instructions and, under Rosetta 2, the x86 SSE4.2 instruction. `udotU8`: tested against exact integer lane dot products |
| Instruction equals reference | **assumed**, tested as below; listed by `clever trust` (C target) |
| Fallback is used when the feature is absent | tested with `-DCLEVER_NO_HW` |

**Landed (SHA only).** The prelude `Clever/Prelude/hw.clvr` holds `sha256Rounds4`,
`sha256Sched4`, `sha512Rounds2` and `sha512Sched2`; `Clever/Prim/Hw.lean` holds their C arms.
`lib/crypto/sha256.clvr` and `sha512.clvr` use them in `compressHw`, which the exports call;
the scalar `compress` stays as the portable reference (`sha256_portable`,
`sha512_portable`, law `compressHw_spec`, tested). On the M5 (OrbStack Linux VM) the hardware
path hashes 1 MiB 5.7x (SHA-256) and 2.0x (SHA-512) faster than the scalar code and ties
Rust's `sha2` with its hardware backend and OpenSSL (`docs/perf/SHA2.md`). Where the target has no feature macro the reference
body runs at the speed of the scalar code. Status of the tests below:

- `tests/hw/run.sh` (and `tests/run.sh`): `Clever/Tests/Hw.lean` (prelude and table agree,
  no trap site after `Optimize`, `Secrecy` with every value secret, `@hw` rejected in user
  files), `tests/hw/check.py` (both builds and a Python model agree on 10,000 seeded inputs
  per intrinsic, the interpreter on 200; the `CLEVER_HW_REPORT` messages name the arm each
  build took), `tests/crypto/sha2_kat.py` (the full NIST files and Monte Carlo through
  `lib/crypto` with the instructions, with `-DCLEVER_NO_HW` and on wasm), and
  `tests/asm/sha256_hw.toml`, `sha512_hw.toml` (exact `sha256h/h2/su0/su1` and
  `sha512h/h2/su0/su1` counts of one block). The known answers use `lib/crypto` instead of
  separate `examples/sha*_hw.clvr`.
- On Linux aarch64 clang targets plain armv8-a, so the hardware builds name
  `-march=armv8.2-a+sha2+sha3`; Apple clang's default arm64 CPU has the extensions.
- **`clmulLo` (2026-11-14).** The prelude's `clmulLo` is the carry-less product of the low
  lanes, a constant-time loop of 64 masked shift-and-xor steps; its C arm under
  `__ARM_FEATURE_AES` is one `vmull_p64` (PMULL). It is the prefix xor of a JSON scanner's
  quote bits (`bench/json`). Tested by `tests/hw/check.py` (10,000 records against a
  schoolbook model, both builds, and the interpreter on 200; the hardware build now names
  `-march=armv8.2-a+sha2+sha3+aes`), `tests/cases/vec_clmul` (every backend) and
  `tests/asm/clmul.toml` (the prefix xor is one `pmull`, no loop). `clmulHi` is not
  written; nothing uses it yet.
- **Keccak (2026-11-11, `crypto-speed`).** `keccakP1600(s)` and `keccakP1600x2(s0, s1)`
  on `&mut Array<U64, 25>`: reference body the scalar FIPS 202 round; C arm (under
  `__ARM_FEATURE_SHA3`) one `uint64x2_t` per lane, a round in 10 EOR3, 5 RAX1, 24 XAR, 25
  BCAX and 2 EOR, the second state of `x2` in the upper halves. `lib/crypto/keccak.clvr`'s
  `keccakF1600` and `keccakF1600x2` are these intrinsics; ML-KEM-768 samples its matrix and
  noise two polynomials at a time. Tested by `tests/hw/keccak.py` (both builds and the
  FIPS 202 model of `tests/models/crypto/keccak_ref.py` on 10,000 pairs of states, the
  interpreter on 10, the arm each build took) and `tests/asm/keccak_x1.toml`,
  `keccak_x2.toml` (the instruction counts of a round). These are intrinsics with
  `&mut` array parameters rather than the one-line vector primitives the paragraph above
  §8.3 names: a reference body that is the scalar round keeps wasm, JS and the Lean model
  on exactly the code they had (the vector primitives' fallbacks cost 2x there).

  `keccakP1600x4(s: &mut Array<U64, 100>)` permutes four states in place. Word `i` of
  state `j` is `s[4*i + j]`. The AVX-512F/VL arm holds a word from each state in each
  of 25 YMM registers. AVX2 uses XOR, AND-NOT and shift-based rotates, and Arm SHA-3
  processes two pairs. The reference body applies the scalar permutation to each state.
- **AES (2026-11-25).** The eight intrinsics above, with Arm and x86 arms. Tested by
  `tests/hw/check.py` (10,000 records each: every byte value in every lane, then random ones;
  the Arm build, the `-DCLEVER_NO_HW` build, an x86-64 build run by Rosetta 2 on a Mac, the
  model; the interpreter on 518), `tests/cases/hw_aes` (every target: the FIPS 197 and SP
  800-38A vectors for the three key sizes, both directions, the whole S-box) and the two
  assembly checks above. `clever prove tests/hw/aes_kernel.clvr` proves `@noabort(strict)`.
- **Secret operands (2026-11-25).** `tests/cases/sec_hw` (every intrinsic family on secrets,
  every target) and `err_sec_hw_*`: a result that decides a branch, indexes, is returned as
  public, is stored in public memory or enters checked arithmetic; one secret operand of
  several; a tuple component; a public `&mut` state beside a secret one; a wrapper, a helper
  and a GPU intrinsic, which stay monomorphic. ML-KEM-768 hashes its secrets this way
  (`lib/crypto/keccak.clvr`, the `..Secret` functions).
- **`aesHardware` (2026-12-05).** A query (§8.2), not a computation: `tests/hw/check.py`
  checks its answer per build (hw 1, `-DCLEVER_NO_HW` 0, x86 `-maes -mpclmul` 1, x86 `-maes`
  0, interpreter 0) instead of comparing it with the reference; `Clever/Tests/Hw.lean` checks
  that its x86 arm needs both macros and that its trust line calls it a query.
- Not done: x86 arms of the SHA, CRC and dot product intrinsics; AES on a GPU (`Vec` values
  and CPU intrinsics are outside the kernel profile, §10.5).

`tests/hw/run.sh`: every intrinsic is exported through a byte-buffer wrapper and built
with the instructions and with `-DCLEVER_NO_HW`. The builds must agree with each other and with
an independent model on 10,000 seeded random inputs, with the interpreter on at least 200 of
them, and with known answers (above). The build log must show which path each build took (a
`#pragma message` under `CLEVER_HW_REPORT`). An intrinsic's hardware mapping does not merge
without this test passing on the M5.

### 8.5 Native alternatives: `@native(g)` (2026-11-17, stream `utf8-native`)

`@hw` replaces a function by an *instruction* on the C target. `@native` replaces it by
another *Clever function* there:

```
@native(strIsUtf8Vec)
fun strIsUtf8(b: &Bytes): Bool { /* the state machine: the reference */ }

fun strIsUtf8Vec(b: &Bytes): Bool { /* Vec<U8, 16> code, 64 bytes a step */ }
```

The function keeps its body, which is **the reference**: what the function means. The
attribute names an **alternative**, an ordinary function of the program with the same
signature, written for what only a native target runs well (vectors: on the JS target and
in the direct wasm backend a `Vec<U8, 16>` is 16 scalars, `Flow/Scalarize.lean`).

- **Which target runs which body.** The optimized C build (`clever c`, `--exe`, the host
  of `clever metal`) calls the alternative wherever the program calls the function, in
  bodies and in `requires` clauses: `Core.Native.apply` renames the calls in
  `Driver.buildFlow`, before lowering, so nothing after it knows the attribute. The
  interpreter, the Lean model, the kernel, JS (`w32`), both wasm routes and `--no-opt`
  builds run the reference: for them the attribute means nothing, and their output is
  what it was without it (the alternative is dead code there and is not printed).
  The LLVM wasm route keeps the reference because a module whose source holds no `Vec` is
  promised to be wasm MVP plus multi-value (§7.4); an alternative with vectors would make
  every program that checks UTF-8 a SIMD module. Calling the alternative in modules that
  are built with `-msimd128` anyway is open.
- **Where it may be written.** Only in the compiler's prelude and in package `std`
  (`Driver.finishParse`, `Pkg.resolve`): its claim is assumed, like an intrinsic's, and a
  user's own pair would put an unproven claim of theirs into every build. Anywhere else
  it is the error "`@native` is reserved for the compiler's prelude and the standard
  library". The prelude brings the alternative into a program together with its reference.
- **The pair** (`Core.Native.check`, after effect inference). The reference is a plain
  `fun`: no `export`, `extern`, `inline`, `const`, `@hw`, `partial`, `suspend`, `kernel`,
  `comptime`, type parameters, `requires` or `ensures`, and not recursive. The alternative
  is a function of the program, not the reference itself, with the same parameters
  (mode, type, secrecy labels) and result, and plain too: no `export`, `extern`,
  `partial`, `suspend`, `kernel`, `@hw`, `@native`, type parameters or `requires`. It is
  logic, and it has a trap site only if the reference has one, so a "cannot trap" claim
  about a caller is still a claim about the C build. It does not reach the reference
  through its calls: on the C target that call would be a call of itself. (So the rewrite
  adds no cycle to the call graph, which `Recursion.check` examined before it. An
  alternative that wants the reference's code for short inputs calls the reference's
  helpers, as `strIsUtf8Vec` calls `strUtf8Run` under 64 bytes.)
- **"The alternative computes the reference" is assumed**, as "the instruction computes
  the reference" is in §8.1. It is tested three ways: a law of the library states it
  (`utf8_native_ref` in `lib/std/strings.clvr`) and `clever test` runs it in the
  interpreter, where each name is its own body; every differential test compares the two,
  since the interpreter, wasm and JS run the reference and C the alternative; and the C
  build is compared natively with an independent decoder (`tests/std/textcheck`).
  `clever trust` lists every pair of an optimized C build under `assumed`, with the laws
  of the program that run both bodies (SPEC-v3 §6.1). A proof of the law would move the
  row to `proven`; the kernel does not translate vector code yet.
- **Identity.** The code hash of a function with an alternative covers the alternative's
  hash (`Hash/Canon.lean`); functions without one hash as before.

| Claim | Status |
|---|---|
| Each target calls the body named above | tested: `Clever/Tests/Native.lean` (`test-native`: a pair that disagrees on purpose, run from each target's Flow module; the printed JS and wasm C of a UTF-8 program hold no alternative and no vector) |
| The rules of the pair, the attribute outside prelude and `std` | tested: `test-native` (one rejected program per rule), `tests/cases/err_native_user` (a single file), `tests/packages/errors/native_package` (a package that is not `std`). A pair inside `std` was run by hand (one added to a copy of `lib/std`: the interpreter and JS ran the reference, C called the alternative, `clever trust` listed it); no pair lives in `lib/std` yet, so no suite test covers that path |
| The alternative computes the reference | **assumed**, tested as above; listed by `clever trust` (C target) |

The one pair so far is the UTF-8 validator (SPEC-v3 §17.2.1): `tests/cases/utf8_long`
(766 inputs of 63 to 1000 bytes against Python's strict decoder, on every target) and the
law were each checked against five mutants of the vector code (a table entry, a lane
constant, the mark of an unfinished character dropped in three places): the case and the
law fail on every one.

---

### 8.6 Run-time selection of the AES group (2026-12-05)

A C build that names no CPU (`clever build --platform linux-arm64` or `linux-x86_64`, the
release builds) has none of the feature macros, so §8.1 alone would run every reference body:
AES-GCM about 45x slower than on the instructions. For the intrinsics of
`Prim.Hw.rtNames` (the AES rounds, `aesInvMixColumns`, `aesSubWord`, `clmulLo`, `clmulHi`,
and `aesHardware` where it exists) the C backend chooses at run time instead
(`Backend.C.hwDispatch`, after `dropUnreachable`, on hosted native C only):

- **Marking.** A function is marked if it is one of those intrinsics or calls a marked
  function that C inlines (a `Vec` in its signature, an `always_inline` intrinsic,
  `@inline(always)`, as the prototypes decide). Every caller of an inlined marked function is
  marked, so inlined code never crosses between the copies below; the marking stops at the
  first function C calls (in TLS: `gcmSeal`, `gcmOpen`, `gcmExpand`).
- **Copies.** Each marked `f` gets a copy `f$hw` whose calls go to the `$hw` copies, printed
  with `__attribute__((target("aes,pclmul")))` on x86-64 and `target("aes")` (GCC:
  `"+crypto"`) on AArch64; an intrinsic's copy takes its Arm or x86 arm by architecture,
  since the target attribute defines no feature macro. A marked function C does not inline is
  a **dispatcher**: its body moves to `f$ref` and `f` becomes
  `if (clv$hw$aes()) return f$hw(..); return f$ref(..)`, a call rather than a prologue, so a
  call uses one copy's frame and the stack-erasure estimate (§9.7), which sees both calls,
  holds. Copies keep their original's secrecy (`Module.secretFns`).
- **The probe.** `clv_hw_aes()` reads a per-unit cache, filled once by `cpuid` leaf 1 (ECX
  bits 25 and 1: AES-NI and PCLMULQDQ) on x86-64, `getauxval(AT_HWCAP)` (`HWCAP_AES` and
  `HWCAP_PMULL`) on Linux AArch64, and is 1 on Apple arm64 (every such CPU has both). The
  choice depends on the CPU alone, never on data; the cost is a load and a predictable branch
  per call of a dispatcher (one per TLS record).
- **One C file for every build.** The preprocessor decides: with `-DCLEVER_NO_HW`, or with the
  feature macros (`__ARM_FEATURE_AES`, or `__AES__` and `__PCLMUL__`: macOS arm64,
  `-mcpu=native`), or on another architecture or compiler, `CLV_HW_RT_AES` is not defined,
  `clv_hw_aes()` is the constant 0 and the dispatcher always calls `f$ref`, which is §8.1's
  code (clang folds the rest away). `-DCLEVER_HW_DETECT=0|1` replaces the probe's answer
  (the tests run both copies on one machine). Under `CLV_HW_RT_AES` the two copies of a
  dispatcher are `noinline`, so a dispatcher is the probe and one call.
- **Unchanged.** `--freestanding`, wasm and the interpreter keep §8.1. A module that uses no
  intrinsic of the group prints the same C as before, byte for byte (checked on the 295
  programs of `tests/cases`, `tests/hw`, `tests/sec`, `lib/crypto` and `bench/json` that
  compile); only the eight that use the group differ. The other intrinsics (SHA, CRC, Keccak, UDOT) stay
  compile-time; they would need a run-time group of their own each, and a function marked by
  two groups a combined target.
- **`clever secrets --verify-bin`** builds the module as the printer does, checks each copy as
  a function of its own (judged as its original), and counts a dispatcher's forward branches
  to a block whose first call is the probe or one of its copies apart (`cpu`), as it counts the
  stack protector's.
- **Tests.** `tests/hw/check.py` builds `rt` and `rt-ref` (no CPU named; the probe, and
  `-DCLEVER_HW_DETECT=0`) beside the others, and on a Mac `x86-rt` and `x86-rt-ref` under
  Rosetta 2; all agree with the model, and the binaries have AES and carry-less instructions
  exactly when the probe can pick them. `tests/hw/run.sh` builds `tests/hw/rt_pkg` (split
  units, `--release`) both ways. `tests/sec/run.sh` runs `--verify-bin` on `lib/crypto/aes`
  and `tests/cases/sec_hw` with no CPU named.
- **Measured** (clever-tls13 `ea89440`, a static linux-arm64 executable of its records
  workload in an OrbStack VM on the M5, the host under load): 16 KiB records 58 to 67 MB/s
  before (the reference bodies), 2,830 to 3,460 MB/s with the probe, 63 MB/s with
  `-DCLEVER_HW_DETECT=0`, 3,320 MB/s for the same C built with `-march=armv8-a+crypto` (no
  dispatch); 1 KiB records 50 to 55, 1,480 to 1,610 and 1,620 MB/s. The linux-x86_64
  executable under Rosetta 2: 38 MB/s before, about 1,500 MB/s with the probe. Baseline:
  `-O2 -march=armv8-a` (no CPU named), as a `--platform` release build compiles. At
  `6a51e7a`, which prefers ChaCha20-Poly1305 when `aesHardware()` is false, the probe build
  negotiates AES-128-GCM (3,470 MB/s for 16 KiB records) and the forced reference
  ChaCha20-Poly1305 (1,320 MB/s). Its handshake functions that call `aesHardware()` are
  cloned with the rest (three more dispatchers): the object's text grows by 28.5 KB (5%).
- **Entries.** A copy can be the entry of a secret computation (§9.7) when a public marked
  function calls a secret one; its body keeps the target attribute (`tests/hw/rt_pkg`,
  `encSecret`).

## 9. Secret data

Owner: Safety/Parallel.

### 9.1 Surface

```kotlin
fun ctEq(a: &Array<Secret<U8>, 32>, b: &Array<Secret<U8>, 32>): Secret<Bool> {
  var acc: Secret<U8> = 0
  for (i in 0u32 until 32) { acc = acc | (a[i] ^ b[i]) }
  acc == 0
}

fun cswap(swap: Secret<Bool>, x: &mut Array<Secret<U64>, 5>, y: &mut Array<Secret<U64>, 5>) {
  for (i in 0u32 until 5) {
    val xi = x[i]; val yi = y[i]
    x[i] = select(swap, yi, xi)
    y[i] = select(swap, xi, yi)
  }
}

export fun verify(tag: &Array<Secret<U8>, 32>, want: &Array<Secret<U8>, 32>): Bool =
  declassify(ctEq(tag, want))
```

`Secret<T>` for `T` = `Bool`, `U8`..`U128` or `Vec<..>`. It may be an array element, slice
element, record field, parameter, result or tuple component. `Secret<Secret<T>>` and
`Secret` of an aggregate are errors (label the elements).

### 9.2 Rules

Two labels, `public ⊑ secret`. A public value is accepted wherever a secret one is expected.
The label of an expression is the join of its operands' labels. A `val` takes its
initializer's label; an unannotated `var` takes its initializer's label and may not later be
assigned something more secret (error: `annotate the variable as Secret<..>`).

**Allowed on secrets:** `+% -% *%`; `& | ^ ~`; `<< >>`, `rotl`, `rotr` with a public
amount; comparisons and `!`, `&`, `|`, `^` on `Bool` (result secret); casts; `mulHi`,
`mulWide`, `addCarry`, `subBorrow`, `byteSwap` (not `ctz` / `clz`); `select` (a secret condition is fine);
every `Vec` operation but the four of the next table (`tbl16` takes secret indices, §7.1); hardware intrinsics; storing into and loading from secret-typed
memory; passing to parameters declared `Secret`.

**Rejected at compile time**, each with a message naming the rule:

| Rule | Rejected |
|---|---|
| no secret control flow | secret condition of `if`, `when`, `&&`, `\|\|`; secret `for` bound; secret `chunks` size |
| no secret addresses | secret index, `sub` offset or length, load/store offset; secret indices of `lookup16`, `lookup32`, `lookup64`; a secret operand of `compressLanes` |
| no secret traps | checked `+ - *` with a secret operand (write `+%`); `/` or `%` with any secret operand; shift or rotate by a secret amount |
| no secret in `requires` | a `requires` clause that mentions a secret value |
| no leak by typing | secret value where a public one is expected: assignment, argument, return, store into public memory, `extern` argument declared public |

Because no control flow or trap can depend on a secret, there are no implicit flows to
track, and a trap never reveals secret data.

`declassify(e)` returns `e` with the public label. It is the only downgrade. Inside `law`
claims and `ensures` clauses the rejection table does not apply (a claim is not executed),
but labels are still inferred: a conjunct of a proven `ensures` that mentions a secret is
never emitted as an `assume` (§6.4), because an assume is code in the build and its
`CLEVER_CHECK_ASSUMES` form is a branch to a trap.

Functions are not polymorphic in secrecy in v1: a function over `Secret<U64>` accepts public
arguments and returns secret results. Builtins are label-polymorphic (join), and so are the
hardware intrinsics: one secret argument makes every result secret and requires every `&mut`
argument to be secret memory (§8.3).

### 9.3 Semantics

`Secret<T>` has the values, representation and operations of `T`; `declassify` is the
identity. The interpreter, the Lean model and the ABI do not know about labels.

### 9.4 What the guarantee is

> In a program accepted by the checker, the sequence of branches taken, the memory addresses
> accessed and whether and where the program traps are the same for any two runs that differ
> only in secret inputs, **as executed by the reference interpreter**, up to `declassify`.

Not claimed, and listed as trusted or assumed in the report: that clang preserves this
property; that the CPU's multiply, shift and vector instructions take data-independent time
(Clever sets the DIT bit only with `--dit`, §9.7); speculation. Erasure of the stack is §9.7
(amended 2026-11-28; until then it was not claimed).

### 9.5 Implementation and lowering

- Elab erases `Secret<..>` when it resolves a type and keeps the declared labelled type in a
  side field (§2 F2). `Clever/Core/Secrecy.lean` is a pass over elaborated Core that infers
  labels and enforces §9.2. It runs in `Driver.frontend` after Elab.
- Generated code is the same as for public values except for two primitives. The first is
  `ctBool(c): Bool → Bool`. Its reference semantics is the identity; in **both C dialects**
  (native and wasm-c; clang accepts the form for wasm32) it passes the 0/1 value through a
  value barrier, after which LLVM no longer knows where it came from or that it is 0 or 1:

  ```c
  static inline uint64_t clv_ct_bool(uint64_t c) { __asm__("" : "+r"(c)); return c; }
  ```

  `Secrecy` inserts `ctBool` at three places, unless the value already is a `ctBool`
  result: (a) the result of every comparison with a secret operand; (b) the condition of
  every `select` whose condition is secret; (c) every cast of a secret `Bool` to an
  integer. For (b) and (c), when the `Bool` is a `val` or a parameter, the barrier goes at
  its definition (function entry for a parameter), so a loop that selects on one condition
  pays for one barrier, not one per select. The carry of `addCarry` / `subBorrow` is *not*
  barriered unless it reaches (b) or (c), so carry chains stay `adcs` chains.
- A `select` with a secret condition becomes the primitive `ctSelect`, lowered in C as the
  plain masked expression on the barriered condition, with no barrier of its own:
  `b ^ ((a ^ b) & m)` with `m = 0 - c` at the operand width (`unsigned __int128` for `U128`
  natively, two limbs on wasm-c; `c` itself for `Bool`; the mask splatted to every lane for
  `Vec`). The condition is always a scalar in a general register, so no vector-register
  barrier exists. Hand-written masks (`0u64 -% bit.toU64()`) are covered by (a) and (c).
  Every other backend lowers `ctBool` as the identity and `ctSelect` as `select`.
- `declassify` is dropped by Lower.

### 9.6 Status and required tests

| Claim | Status |
|---|---|
| §9.4 on the reference semantics | tested (checker is not proven) |
| Machine code keeps it | assumed (clang); the `ctBool` barrier reduces the risk |
| Each `declassify` is justified | assumed, listed by position |

`tests/cases/sec_*.clvr`: the three examples above; public-to-secret coercion at every
position; secret arrays, slices, records, tuples, vectors. `err_sec_*.clvr`: one program per
row of the rejection table and per construct in it (at least 20), plus `Secret<Secret<U8>>`,
unannotated `var` assigned a secret, secret returned from a public function. A test that the
C for a secret-labelled copy of `examples/goldilocks.clvr` (with `+%` where needed) is
byte-identical to the public copy. `tools/check_asm.py`: `cswap`, `ctEq` and a hand-written
mask select (`m = 0u64 -% (x < y).toU64(); b ^ ((a ^ b) & m)`) compiled at `-O3` contain no
conditional branch other than the loop back edge, natively and in the wasm-c output (no
`if` / `br_if` besides the loop); the 5-limb `cswap` contains exactly one barrier.
`Clever/Tests/Secrecy` holds the `emitLean` and `expand?` differentials of §2 F3 for
`ctBool` and `ctSelect`.

### 9.7 Erasure and DIT (2026-11-28)

**Which code.** `Flow.Lower.secretFuncs`: every function with a secret parameter, result or
binding (the labels `Secrecy` leaves, inferred ones included) or a parameter, result or `val`
of a record type with a `Secret<..>` field; `Module.secretFns`. An *entry* of a secret
computation (`Backend.C.secretEntries`) is such a function that is exported or called from a
function that handles no secret data (not `@hw`, not `@musttail`).

**Erasure (default on; `--no-zeroize-secrets` turns it off; `clever c`, `wasm`, `wasm-c`,
`build`).** The C printer emits each entry `f` as `clv_s_f` (`noinline`) behind a wrapper with
`f`'s own name that calls it and then `clv_stack_scrub(N)`: a `noinline` function with a
4 KiB frame that calls itself (not as a tail call) until its frames cover `N` bytes below the
caller's stack pointer, where the frames of the call just were, zeroing each with
`clv_zeroize` on the way back (no `alloca`, no heap: `clever gate`'s `c-heap` stays clean). `clv_zeroize` is `memset_s` (Apple,
C11 Annex K) or `explicit_bzero` (glibc ≥ 2.25, the BSDs, musl) in hosted native C and
`__builtin_memset` in freestanding and wasm32 C, followed by `__asm__ volatile("" : : "r"(p)
: "memory")`, so no optimizer may treat the zeros as dead stores. `N` is the deepest call
path's `frameEstimate` sum, rounded up to 4 KiB and clamped to [4 KiB, 64 KiB]; on wasm32
(`--stack-first`, 64 KiB stack) it is further clamped to the room left minus 4 KiB. Inner
secret functions need nothing of their own: their frames, buffers and spilled registers lie in
the erased region.

**Measured erasure (hosted native C in one unit, AArch64 and x86-64).** `N` is an estimate,
and not a bound: unoptimized code gives every temporary its own slot, and the record path of
a TLS engine used about 92 KiB at `-O0` against `N` = 64 KiB, leaving its traffic key below
the erased region. Where every function a call of the entry can reach is in the module and is
neither `@musttail` nor allocating (`Backend.C.measuredEntries`), the erasure is measured
instead: every function that is not always inlined starts with `CLV_SCRUB_MARK()`, which takes
the address of a local (so the frame exists, even under shrink-wrapping), reads the stack
pointer and lowers a thread-local mark to it without a branch; the wrapper sets the mark to its
own stack pointer before the call (`clv_scrub_enter`) and calls `clv_stack_scrub(low, N)` with
`low` the mark less `CLV_SCRUB_MARGIN` (512 bytes: the x86-64 red zone and C library leaves
such as `memcpy`), which erases every byte from `low` up to its caller's frame, then gives an
enclosing entry its mark back (`clv_scrub_leave`). The erasure then covers what the call used
at every optimization level, and costs what it used: a few KiB for a TLS record instead of
64 KiB. On other targets, with `-DCLV_SCRUB_STATIC`, in split units, freestanding and wasm32
C, and for the other entries, `N` is erased as above. A program without secret data prints the same C as before, byte for byte.
Buffers on the heap cannot hold secrets (`Buf<Secret<T>>` is rejected, §2.13 of SPEC-v3).

Not covered (stated in the report): registers that still hold secret values after the return
(caller-saved general and vector registers); memory owned by the caller (the arguments and
results, which the caller handed in or asked for); a frame deeper than `N`; a trap that
aborts the process (`__builtin_trap`); the frame of a `@musttail` entry; copies the OS makes
(swap, core dumps); erasure at an inner scope's exit (the frame is erased once, when control
leaves the secret computation). Each of these is a later concern, not a claim.

**DIT (`--dit`, `clever c` and `clever build`, hosted native C).** Every entry's wrapper calls
`clv_dit_enter()` first and `clv_dit_leave(s)` last: on AArch64 with FEAT_DIT (asked once,
`hw.optional.arm.FEAT_DIT` / `HWCAP_DIT`) they read PSTATE.DIT (`mrs x, dit`), set it
(`msr dit, #1`) and restore the caller's value (`msr dit, #0` only if it was clear); elsewhere
they are no-ops. DIT is the architecture's promise that the data-processing instructions it
lists take data-independent time; Clever relies on Arm's list, it does not check timing.

**Tests** (`tests/sec/run.sh`): the label erasure comparison of §9.6 under
`--no-zeroize-secrets`, and the default build identical for code without secrets; a stack
scan after `seal` (`tests/sec/zeroize.clvr`) finds all 64 words of the expanded key with
`--no-zeroize-secrets` and none by default, at -O1, -O2, -O3, -Os; the scrub and its
`memset_s` call survive `clang -O3` in x25519 and in ed25519's secret scalar multiplication;
`--dit` reads DIT inside and after a call, and x25519 and ed25519 give their reference values
with it. `clever secrets F --verify-bin` checks the same in the object code of any program.

---

## 10. Parallelism

Owner: Safety/Parallel.

### 10.1 Surface

```kotlin
// One SHA-256 per 64-byte leaf, written into 32-byte chunks of `out`.
export fun hashLeaves(out: &mut Bytes, leaves: &Bytes) {
  par for (i, digest in out.chunksExact(32), leaf in leaves.chunksExact(64)) {
    sha256Block(digest, leaf)            // &mut Array<U8, 32>, &Array<U8, 64>: no checks
  }
}
```

Two forms:

- `par for (i, c1 in X1.chunksExact(N1), ...) { body }`: the chunk loop of §3.3 (constant
  sizes, array borrows, one count check up front). The first source must have a writable
  root. This is the form to use.
- `par for (i, c in X.chunks(n)) { body }`: `X` is a slice place with a writable root, `n`
  is a run-time `U64`. `i: U64` is the chunk number; `c` is a `&mut Slice<T>` borrow of
  chunk `i`; the last chunk may be short. Since SPEC-v3 §10.4 up to three `chunks(n)`
  sources zip their chunks (`par for (i, a1 in A.chunks(h), t1 in T.chunks(h))`): the first
  has a writable root, the others are `&mut` or `&` by their roots, each has its own size,
  and their chunk counts must be equal (trap `index out of bounds` otherwise, as for
  `chunksExact`). `chunks(n)` and `chunksExact(N)` sources do not mix.

### 10.2 Rules (compile errors otherwise)

Inside the body:

- A chunk variable is used like a parameter of its borrow type. The roots of the sources
  may not be named.
- Everything else from outside the body is **read-only**: constants; `val`s, `var`s and
  by-value parameters (read); `&` and `&mut` parameters (read, or passed as `&`). No
  assignment to an outer `var`, no outer place as a `&mut` argument.
- The body may declare its own locals and call functions.
- No `return`, no `extern` calls. The latter is **transitive**: it is checked on the
  outlined function and everything it calls, since a host function called from workers
  would see concurrent, out-of-order calls.
- A `par for` (or a parallel `let`, SPEC-v3 §10.4) *may* sit inside a body, directly or in
  a function the body calls, including a recursive one (nested fork-join, SPEC-v3 §10.4;
  until then it was an error). The nested construct obeys these rules for its own body, so
  it cannot write what the enclosing body declared either.

### 10.3 Semantics

The `chunksExact` form means exactly the sequential chunk loop of §3.3. For `chunks(n)`:
evaluate `X` (with its checks), then `n`. If `n == 0`, trap `division by zero`. Let
`count = X.len / n + (if X.len % n != 0 then 1 else 0)` (this formula, because
`(len + n - 1) / n` wraps for large `n`). Then, **in order** for `i = 0 .. count-1`: bind `c` to
`X.sub(i * n, min(n, X.len - i * n))` and run the body. The meaning of `par for` is exactly
this sequential loop; the interpreter and the Lean model run it that way. If an iteration
traps, the construct traps.

Parallel execution is indistinguishable: iterations write only their own chunk and locals
and read only memory no iteration writes, so they commute; and a trap aborts the program, so
which iteration trapped first is not observable outside the interpreter. What other
iterations had already written when one trapped is covered by §1.2 rule 1: memory after a
trap is unspecified and the host discards it.

### 10.4 Lowering

| Stage | What happens |
|---|---|
| `Clever/Core/ParOutline.lean` (Core → Core) | Checks §10.2. Outlines the body into a function `f$$parK(i: U64, chunks..., captures...)` (one `&mut Slice<T>`, or one array borrow per `chunksExact` source), each capture a by-value scalar or `Vec`, or a `&` borrow. Leaves the sequential loop whose body is the call of `f$$parK` (§17, 2026-11-10 Safety/Parallel). The outlined function is ordinary Core, so Ownership, Secrecy, the Lean model and every backend handle it unchanged |
| Lower + `Clever/Flow/ParThunk.lean` | Lowers that loop over `lo .. hi-1` and moves it into the Flow function `f$thunkK(ctx: ptr, lo: bv 64, hi: bv 64)`; the locals it captures (chunk bases, lengths, `n`, captures) go into a context block (`alloca`) that the thunk unpacks once. The loop is inside the thunk so the body inlines into it and the runtime pays one indirect call per grain, not per chunk. Emits `Inst.par thunk ctx count` |
| interp | `thunk(ctx, 0, count)` (§2 F4) |
| C | `clv_par_for(count, ctx, thunk)` from `runtime/clever_rt.c`. The generated file declares it only if the module uses `par for`; programs without it stay self-contained |
| wasm-c, wasm-direct | `thunk(ctx, 0, count)`. No wasm threads in v1 |
| lean | A `for` loop over chunks: extract, call, splice back |

**Runtime** (`runtime/clever_rt.h`, `runtime/clever_rt.c`, C11, no dependencies):

```c
void clv_par_for(uint64_t count, void *ctx,
                 void (*fn)(void *ctx, uint64_t lo, uint64_t hi));
```

`count <= 1`, `CLEVER_THREADS=1`, or a build with `-DCLEVER_RT_SEQUENTIAL` calls
`fn(ctx, 0, count)`. Otherwise the range is cut into grains of `max(1, count / (threads *
8))` indices and run on the **work-stealing pool** of SPEC-v3 §10.9 (since 2026-11-12, on
every OS; it replaced `dispatch_apply_f` on macOS and the shared-counter pthread pool
elsewhere): per-thread deques, lazy binary splitting of the range, and a call from inside
a range (a nested `par for` or parallel `let`) forks on the calling thread's deque instead
of running sequentially. (One `dispatch_apply` index per chunk measured 10–11 ns of
overhead per 64-byte leaf in review, which would cap the §14.2 leaf workload near 5x; the
grain keeps that cost per grain.) A trap in a worker is `__builtin_trap()` and ends the
process, the same as anywhere else.

### 10.5 GPU launch

`par(gpu) for (i, c1 in X1.chunksExact(N1), ...) { body }` asks for a Metal launch. Only the
`chunksExact` form exists. Its **meaning is the sequential chunk loop of §3.3**, and that is
what the interpreter, the Lean model, `clever c` and both wasm routes run (in a program
compiled by them the construct is that loop, nothing else). Only `clever metal` launches:

```sh
clever metal F.clvr -o out.c        # host C; each par(gpu) for is a call of its launch stub
clever metal F.clvr --msl           # the MSL of every kernel, to read
clang -O3 out.c runtime/clever_metal.m -fobjc-arc -framework Metal -framework Foundation
```

In a `clever metal` build the launch is explicit and there is **no fallback**: a machine
without a Metal device aborts at run time with a message (so do a kernel the Metal compiler
rejects, which is a compiler bug, and a GPU error). A body the GPU cannot run is a
**compile error on every target** (`Driver.frontend` builds the Metal form of any program
that contains the construct and discards it), so a source that passes `clever check` runs
everywhere.

*Rules*, checked on the Flow of the body by `Clever/Flow/GpuKernel.lean` (errors are
`line:col: par(gpu): ...`): the first source is writable (§10.1); the body assigns nothing
declared outside it; it has no `return`; no `par(gpu) for` inside it or in a function it
calls; from outside it reads only by-value **scalars** (`Bool`, `U8`..`U64`; the captures),
the index and its chunks. Arrays, records and slices from outside cannot be captured yet
(a constant table is fine: it is a data segment, not a capture).

*Kernel profile*, checked on the outlined function and everything it calls: no `extern`
call, `par for`, `Vec`, hardware intrinsic or primitive without a scalar expansion; no
pointer stored in or loaded from memory; no pointer chosen at run time between different
arrays. `U128` is allowed (the kernel goes through `Legalize.legalizeWasmC`, which splits
it into two `ulong`s), and so are loops with run-time bounds, records, local arrays, calls
and traps.

*Lowering*: `GpuKernel.extract` runs on the module straight out of Lower, outlines each
body into `gpu$K$f(i, chunks..., captures...)` and replaces the loop by a call of the
import `clever_metal_f_kK(count, bases..., captures...)`. `Clever/Backend/Metal.lean`
prints the kernel module (optimized, then legalized) as an MSL compute kernel with one
thread per chunk, and the C launch stub that embeds the MSL source. `runtime/clever_metal.m`
compiles the source on the first launch (`newLibraryWithSource`; the Xcode `metal` tool is
not needed), shares page-aligned buffers with the GPU (`newBufferWithBytesNoCopy`) and
copies others in and out, dispatches in batches of 2^30 threads and waits.

*Memory in MSL*: pointers carry an address space and an element type and the Metal compiler
assumes strict aliasing, so the printer never casts between element types. A buffer, data
segment or stack array whose every access has one width is typed with it; any other is
`uchar` and wider accesses are assembled from bytes. Functions are printed once per
combination of address space and element type of their pointer arguments.

*Traps*: a trap sets a per-thread flag and unwinds; the kernel writes 1 to a one-word trap
buffer; the launch stub raises the trap signal after the dispatch if it is set. Other
threads run to completion: memory after a trap is unspecified (§1.2 rule 1).

*Status*: the Flow checks above, the MSL printer, the Metal compiler, the GPU driver and
the runtime are **trusted**; that a GPU run equals the interpreter is **tested**, on
`tests/cases/gpu_*.clvr` and the examples that use the construct, by `tests/metal/run.sh`
(optimized and `--no-opt` kernels, every call compared with the independent `.expect` and
with `clever run`, traps included; the no-device abort; `clever metal` equal to `clever c`
for a program without the construct). It skips on a machine without a Metal device.

### 10.6 Status

| Claim | Status |
|---|---|
| Parallel run equals the sequential loop | tested (`tests/cases/par_*`, `tests/par/run.sh`); rests on the §10.2 checker and the ownership checker (not proven) and on the runtime (trusted) |
| Runtime has no races of its own | tested under ThreadSanitizer (the pthread pool; see §17 for `dispatch_apply`) |

### 10.7 Required tests

`tests/cases/par_*.clvr` (run on every target; sequential there except native C): chunk sizes
that divide and do not divide the length; `n > len`; `n = len + 1`; `n = 2^64 - 1` with
`len = 5` (one chunk); `len == 0`; `n == 0` traps; a body that traps in chunk 3 of 8;
captures of every allowed kind; the `chunksExact` form with one and two sources and with
unequal counts (trap). `err_par_*.clvr`: each rule of §10.2, including an `extern` call and a
`par for` reached through a called function.
`tests/par/run.sh`: build `examples/par_hash.clvr` with the runtime, with
`-DCLEVER_RT_SEQUENTIAL`, and with `-fsanitize=thread`; for 50 seeded sizes from 0 to 2^20
bytes all three outputs must be identical and TSan silent; run with `CLEVER_THREADS` 1, 2
and 16; the pthread pool is also built and tested on macOS with `-DCLEVER_RT_FORCE_PTHREAD`.

---

## 11. Tooling

Exit codes for all tools: 0 success; 1 compile error; 2 usage or I/O error; 3 trap
(`clever run`); **4** counterexample found; **5** surviving mutants; **6** unknown.

### 11.1 `clever test F.clvr [--law NAME] [--n 1000] [--seed S]`

Owner: Safety/Parallel. Runs every law (and every `ensures` law) in the reference
interpreter on generated inputs and prints counterexamples.

- **Law as a function.** Each law is lowered, for tooling only, to a Flow function returning
  `Bool`. A law passes on an input iff it returns `true`. Returning `false` or trapping is a
  failure. An `ensures` law is run in three steps that follow §6.2: (1) the function's
  `requires`: an input that fails them is discarded; (2) the call: if it **traps, the input
  is discarded** too, because the law only speaks about calls that return
  (`fun inc(x: U64): U64 ensures result > x { x + 1 }` is true); (3) the clause on the
  returned values: `false` **or a trap here** is a counterexample. If fewer than 1% of the
  inputs reach step 3 the tool says
  `requires too narrow for random testing (k of n accepted)` and reports the law as
  **untested**.
- **Inputs.** For an integer of width `w` the edge set is `{0, 1, 2, 2^w-1, 2^w-2, 2^(w-1),
  2^(w-1) ± 1}` plus `c - 1, c, c + 1` for every integer literal and constant in the file
  that fits. First all combinations of edge values across parameters, capped at 256 (sampled
  beyond that); then `n` random inputs from a seeded xorshift generator where each scalar is
  an edge value with probability 1/4, a value below 16 with probability 1/8, and uniform
  otherwise. Arrays are filled per element; slices get a length in 0..64.
- **Output.** `ok law NAME (N inputs)` or

  ```
  FAIL law add_spec: claim is false
    a = 18446744069414584320
    b = 1
    rerun: clever test F.clvr --law add_spec --seed 7 --n 1000
  ```

  and exit code 4. Counterexamples are shrunk by trying, per parameter, 0, then halving.

### 11.2 `clever spec-mutate F.clvr [--fn NAME] [--max 200] [--n 300] [--seed S]`

Owner: Safety/Parallel. Asks whether the laws would notice a wrong implementation.

- **Mutants** are made on the surface AST, in function bodies only (never in laws,
  contracts or constants): swap an operator within its class (`+%`↔`-%`, `+`↔`-`, `&`↔`|`↔`^`,
  `<<`↔`>>`, `<`↔`<=`, `>`↔`>=`, `==`↔`!=`, `&&`↔`||`, `rotl`↔`rotr`); integer literal ± 1;
  rotate and shift amounts ± 1 (a computed shift amount `n` becomes `n ^ 1`); a mask literal
  (an operand of `&`, `|`, `^`) with its highest or lowest set bit cleared or shifted by one
  place; one side of `&&` / `||` dropped; `!` or `~` dropped; swap two neighbouring arguments
  of a call; replace a condition by `true` / `false`; swap the branches of an `if`; delete an
  assignment or call statement. One change per mutant, enumerated in source order,
  sampled down to `--max` with the seed.
- **Classification.** *stillborn*: does not compile. *killed*: some law fails under
  `clever test` with the given `--n` and seed. *likely equivalent*: no law fails **and** the
  mutated function agrees with the original on the same inputs. *survived*: no law fails
  but the function's results differ from the original on at least one input.
- **Output.** A table per function and, for each survivor, the line, the change and one
  input on which the behaviors differ. Exit 5 if anything survived. A survivor means the
  specification is weak there; the fix is a law, not a change to the tool.

#### `clever mutate F.clvr [--fn NAME] [--max N] [--timeout 60] [--n 100] [--seed S] [--all] [--json] [-o FILE] [--cache DIR]`

The same mutants, decided by proof (`Clever/Tools/ProveMutate.lean`; docs/guides/GATE.md).

- **Scope.** Functions of the entry file that a law proven on the unmutated program reaches.
  The program is proven first; laws not proven there are excluded and listed, as are the
  functions no proven law reaches and the declarations the mutator does not enter (`impl` and
  `module` members, compile-time functions).
- **Verdict.** A mutant that does not compile is *stillborn*; one whose Core program is the
  same (`Hash.programHash`), or whose function is proved equal to the original on every
  argument, is *equivalent* (kernel terms of both, values and traps compared, the solver's
  refutation checked by the kernel: the word fragment only). Then the laws are run on
  generated inputs, and then proved on the mutated program by the prover of `clever prove`:
  a child process per mutant, stopped after `--timeout` seconds. *Killed (disproved)*: an
  input makes a law false. *Killed (proof no longer holds)*: a proof does not check, no
  counterexample is known, and `bv` does not prove the claim either; this says that the
  specification with its proof noticed the change, not that the law is false. *Timeout* /
  *undecided*: the time, a step budget, or a prover that ended without a verdict. *Survived*:
  every law is still proven.
- **Slices.** Only the laws whose content hash the mutation changes, or that reach the
  function, are proved, with the laws their proofs name. The slice must prove on the unmutated
  program; otherwise the whole program is proved for the mutant.
- **Output.** `file:line:col: change  [SURVIVED, in f]` per survivor, with an input that tells
  it apart when one is known; counts per function; everything that was not run. Exit 0 when
  every mutant run is killed or equivalent, 5 with a survivor, 6 when none survives but some
  mutant is undecided or none is killed. JSON (`clever-mutate/1`) with `--json` or `-o`.

The proofs of a mutant are checked against the mutated program in every step: the texts
scripts name are elaborated by a front end that makes the same change
(`Proof.kernelEntries`, `elab_`).

### 11.3 `clever equiv F.clvr f g [--n 10000] [--timeout 60]`

Owner: Safety/Parallel. `f` and `g` must have identical signatures.

1. **Test.** Run both in the interpreter on `clever test`-style inputs. Results, `&mut`
   outputs and trap/no-trap must agree. A difference prints `counterexample: ...`, exit 4.
2. **Prove.** Emit the Lean model plus `theorem equiv : ∀ args, f args = g args` (trapping
   functions compare as `Except` values, so a proof covers traps) and try, each in its own
   Lean process with the timeout, at most four at a time: `decide`; `simp [f, g]`;
   `unfold f g; bv_decide`; `unfold f g; simp; omega`; `unfold f g; grind`. The first
   success prints `proven by <tactic>` with the axioms used, exit 0.
3. Otherwise `unknown: N inputs agree, no tactic closed the goal`, exit 6.

Functions with slice parameters skip step 2 in v1 and can only answer `counterexample` or
`unknown`.

### 11.4 `clever prove F.clvr [-o F.proofs.json] [--cache DIR] [--verify M] [--incremental] [--all-deps]`

Owner: Core. Runs Lean on the model and writes the **proof manifest**.

- **Scope.** By default the laws of `F`'s own package are decided: not the laws of the impls
  of the prelude (`impl Eq for I32`, ..) and of other packages, `std` included, which are
  checked where they are written. An impl's law `Tr.l<H>` is outside when neither `Tr` nor
  `H` names a declaration of `F`'s package (nor is the impl written there); a law the
  decided laws' proofs name (as a Lean lemma or in a Clever script) is decided too, and a law
  with nothing to prove is listed `unproven` as before. `ensures` clauses and loop invariants
  are always decided. `--all-deps` decides every law of the program. The manifest lists the
  laws the run decided; `--verify M` checks in the same scope, and `--use-proofs M --verify`
  (§6.4) tries the default scope, then every law.

- **Key of a law** = SHA-256 of: the string `clever-proof-key-v1`; the Lean version
  (`clever prove` takes it from `lean --version` of the Lean it runs, `CLEVER_LEAN` or the
  one on `PATH`; with `--use-proofs` the compiler does not run Lean and uses the manifest's
  `lean` field, so an entry is bound to the version it claims); the
  model prelude text; the model text of every declaration the law's statement depends on
  (transitively: functions, constants, records, in emission order); the theorem statement;
  the proof text; and the keys of earlier laws whose names occur in the proof text. The key
  changes iff something the proof could depend on changes. SHA-256 is implemented in
  `Clever/Proof/Sha256.lean` and tested against the NIST vectors.
- **Checked file.** Proof text is free Lean, so it must not be able to change what is being
  proven or how the result is read. The model file is laid out as: prelude; model
  declarations; one `def L.stmt : Prop := <statement>` per law; and only then, per law,
  `theorem L : L.stmt := by unfold L.stmt; <proof text>`. No user text precedes any
  statement.
- **Audit.** The verdict is not read from Lean's output. `tools/proof_audit.lean`, run with
  `lean --run`, imports only `Lean` (never the model, so no syntax from proof text reaches
  it), loads the compiled model with `importModules` and requires, per law: `L` is a theorem
  whose type is the constant `L.stmt`; `collectAxioms L` is within the whitelist; and every
  constant of the model module is one the compiler emitted or extends an emitted name
  (auxiliaries such as `L.proof_1`). Any other constant makes the run fail with
  `proof text adds declaration X`.
- **Status.** `proven`: axioms within `propext`, `Classical.choice`, `Quot.sound`
  (`"native": false`). `proven-native`: additionally `Lean.ofReduceBool` and/or
  `Lean.trustCompiler` (`"native": true`); the Lean compiler is then trusted, an attribute
  such as `implemented_by` could have steered it, and so **a `proven-native` law never
  licenses an `assume`** (§6.4); it only shows in the report. `sorryAx` or any other axiom:
  `failed`. This is the rule `proofs/check.sh` already applies.
- **Run.** A law Lean proves whose **cache key** (below) has an entry is not checked again; if
  every such law has one, Lean is not started. Otherwise the model is checked once (cached
  proofs no other names replaced by `sorry`), then audited; a law of this run that fails there,
  or rests on `sorryAx`, is decided again on the model with every proof (a proof may use a law
  it does not name, as `clever_eq_laws` does), and only that verdict is reported or cached; error
  messages are attributed to laws by position. Cached results need no Lean at all: when
  `lean --version` cannot be run, the keys are computed with the Lean version `clever` was
  built with (the version a cache entry under that key was checked by), and only a law
  missing from the cache fails, with `lean not found: …` naming the command that failed,
  the version to install with elan and `CLEVER_LEAN` (test: `tests/contracts/run.sh`).
- **Cache** (`Clever/Proof/Cache.lean`, `Clever/Proof/DepKey.lean`). The directory is `--cache`,
  default `out/proof-cache/`; `CLEVER_PROVE_CACHE` names a second, shared one, read when the
  first has no entry (whatever `--cache` says) and written too. `--verify` reads neither. Files
  are written under a temporary name and renamed; an entry holds its key and a digest of itself,
  and a damaged, truncated or renamed one is a miss.
  - The **cache key** of a verdict covers what the verdict depends on, so that an edit elsewhere
    in the program, or of comments and layout, leaves it. Every field is length-prefixed, and
    every key starts with the **compiler's fingerprint**, a digest of the running executable's
    bytes (a rebuild with uncommitted changes is another compiler). For a law Lean proves: the
    Lean version, `tools/proof_audit.lean`, the model's prelude and options, and the printed text
    of the statement, the proof and, transitively, every declaration and law whose name the text
    mentions. When a proof text of the program could reach or change more than it names
    (metaprogramming, commands, library search: `DepKey.opaqueWords`), the key of every such law
    is the whole model with every proof. For a law, clause or loop invariant of Clever's kernel:
    the canonical form of everything reachable in Core (functions with their contracts, measures
    and invariants, constants, records, enums, generics, impls, models, and what the scripts
    name). Each module states why its key covers its verdict.
  - `failed` is stored only under the key of the whole model or program, and only when the
    failure cannot be one of time or memory.
  - **What is trusted.** A cached verdict is a claim of whoever can write the directory. A run
    that writes a manifest takes Lean's verdicts from the local directory only (trusted input, as
    below), never from the shared one, and no verdict of Clever's kernel or of `@noabort` from
    either: the kernel checks every law in every such run (SPEC-v3 §9.3 K3). What it takes for
    the kernel are certificates and proof objects, which the kernel checks; a wrong one costs the
    search it would have saved. So write access to the shared directory cannot license an
    assumption; write access to the local one can, for a law Lean proves.
  - **`--incremental`** takes every verdict either directory has, marked `cached`, computes the
    rest, and writes no manifest (it cannot be combined with `-o`, `--verify` or `--via`):
    nothing it prints licenses anything. A verdict `proven (clever kernel + lean)` is not kept
    under a law's own key, which does not cover the Lean verdicts of the lemmas it uses: it is
    decided again. The `@noabort` report has the whole program as its key
    (a comment keeps it, any other edit does not), and only one in which every obligation holds
    is stored. `CLEVER_PROVE_STATS=1` prints hits and times.

  Tests: `tests/proof/cache.py` (edits that must hit and edits that must miss, each compared with
  an empty cache; damaged, renamed and forged entries; another compiler; the shared directory).
- **Manifest.**

  ```json
  { "version": 1, "lean": "4.34.0", "source": "examples/goldilocks_contracts.clvr",
    "laws": [
      { "name": "add.ensures.0", "kind": "ensures", "function": "add",
        "key": "sha256:9f2c…", "status": "proven",
        "axioms": ["propext"], "native": false },
      { "name": "mul.ensures.0", "kind": "ensures", "function": "mul",
        "key": "sha256:c0de…", "status": "proven-native",
        "axioms": ["propext", "Lean.ofReduceBool"], "native": true },
      { "name": "mul_comm", "kind": "law", "key": "sha256:41aa…", "status": "unproven" },
      { "name": "sub_spec", "kind": "law", "key": "sha256:7b10…", "status": "failed",
        "message": "line 212: unsolved goals" } ] }
  ```

- **Use.** `--use-proofs M` on `clever c`, `wasm`, `wasm-c`, `run --target`, `trust`: the
  compiler recomputes each `ensures` law's key from the source in front of it and accepts
  only entries with that exact key and `status: proven`. A stale or edited manifest
  therefore cannot apply to changed code. The manifest's and the cache's honesty (that Lean
  really ran) is **trusted input**: a hand-written entry with the right key is accepted.
  `clever prove --verify M` reruns Lean and the kernel ignoring the cache and fails on any
  difference in a verdict or in what the manifest licenses; `clever
  c|wasm|wasm-c|js|wgsl|trust --use-proofs M --verify` does that first. Without `--verify` the
  trust report says `manifest not re-verified` (§12). An entry for a clause without a
  `proof by` is never accepted.

Exit 0 if no law is `failed`; 4 if any is.

### 11.5 `clever trust F.clvr [--use-proofs M] [--target c|wasm] [--json] [--lines]`

Owner: Core. Prints the trust report (§12). `--lines` adds the north-star metric of
`THESIS.md`, using a `clever spec-mutate` result file if one is given (`--mutants R.json`),
and otherwise counting every function body as unpinned.

### 11.6 Required tests

`tests/tools/run.sh`: `clever test` finds the planted counterexample in each of the five
mutants `proofs/check.sh` already uses, within the default budget, and passes the unmutated
files; a law that traps is reported as failing; an `ensures` law whose body traps on some
inputs passes, and one whose clause traps fails; seeds are reproducible. `clever spec-mutate`
on `examples/goldilocks_laws.clvr` kills every non-equivalent mutant of `add`, `sub`, `mul`,
and reports survivors for a copy of the file with the `_spec` laws removed. `clever equiv`
answers `proven` for `canon` against a rewritten `canon`, `counterexample` for `add` against
`addRaw`, and `unknown` for two Poseidon2 variants. `clever prove` twice in a row starts
Lean once; editing a proof or a function invalidates exactly the affected keys. Three
forgeries are rejected: proof text that ends its tactic block and adds a declaration or an
`axiom`; proof text that redefines `#print axioms` or `theorem` by macro; and a false
`ensures` closed by `native_decide` after an `implemented_by` (it may end `proven-native`,
it must not produce an assume).

---

## 12. Trust report

`clever trust` prints, for the chosen target:

```
function add  (examples/goldilocks_contracts.clvr:12)
  laws        add.ensures.0  proven  [sha256:9f2c…; axioms: propext]
              add_comm       tested  (1256 inputs)
  checks      remaining      overflow 0, bounds 0, shift 0, div 0, precondition 2
              removed        overflow 1  (range)
  preconds    discharged     mul@41: a < P   by ensures add.ensures.0 [sha256:9f2c…]
                             mul@41: b < P   by fact (enclosing requires)
  assumptions emitted        requires a < P (checked at 3 call sites, discharged at 1)
              not used       bump.ensures.0  proven, not used: old
  assumed     none
```

followed once by: every `extern` and its contract; every `declassify` with its position;
every hardware intrinsic used ("instruction = reference, tested by tests/hw");
host obligations for each export with borrows (§3.5:
valid non-overlapping buffers; discard `&mut` memory and the wasm instance after a trap);
`noalias: ownership checker (tested), host (assumed)`; with `--use-proofs`, either
`manifest verified` or `manifest not re-verified`; and the fixed trusted base (§1.2).
`--json` emits the same data.

Every obligation has exactly one status:

| Obligation | proven | checked | tested | assumed |
|---|---|---|---|---|
| Law / `ensures` | manifest entry with matching key (`proven-native` is printed as `proven (native: Lean compiler trusted)`) | | passes `clever test`, no proof | never tested |
| Trap site | removed using a proven `ensures`, shown as `by ensures … [key]` (the fact is proven; the pass that applies it is tested) | still in the generated code | removed by analysis alone (`range`, `fact`) | |
| `requires` at a call | discharged using a proven `ensures`, as above | guard present | discharged by analysis alone | |
| `extern` contract, `declassify`, intrinsic mapping, host ABI | | | | always |

The data comes from: the Core program (laws, Elab's elided checks), an elision log that
`Flow/Optimize` returns alongside the module (function, trap reason, justification), the
final Flow (remaining trap sites by reason), and the manifest.

Required test: a golden-file test of the report for `examples/goldilocks_contracts.clvr` with
and without `--use-proofs`, and a check that the counts of remaining trap sites equal the
number of `__builtin_trap()` reachable sites in the emitted C for three programs.

### 12.1 Warnings

Warnings go to standard error as `FILE:LINE:COL: warning: …` and never fail a build. There
are two.

**A `val` that shadows a `var`.** `val acc = acc +% i` in a loop body declares a new `acc`
for the rest of the body and leaves the outer `var acc` unchanged; it is legal (an inner
scope may redeclare a name) and is almost always meant as `acc = acc +% i`. `clever check`
and `clever c` warn when a `val` declares the name of a `var` of an enclosing scope of the
same function (not for a `val` over a `val` or a parameter):

```
f.clvr:6:5: warning: `val acc` shadows the `var acc` declared at 4:3; to update that variable write `acc = …`
```

Test: `tests/checks/run.sh` (`tests/checks/shadow.clvr`).

**A check that always fails.** A trap is defined behaviour (§1.2): a program whose check fails whenever it is reached is
still a valid program, it compiles, and reaching the check traps exactly as the interpreter
does. Such a check is almost always a mistake (`inp.loadLe64(640)` on a 640-byte array), so
`clever c` reports it as a **warning** on standard error, one per source position:

```
aead.clvr:41:12: warning: `inp.load(640)` always fails its bounds check: it traps whenever it runs (in seal)
```

The rule: the optimizer's folder (`Flow/Optimize.foldBody`, the `fold` phase) reduces the
check's condition to the constant "fails" at a point that is not inside an arm of a
conditional it could not decide. Checks in such arms are not reported (the arm may be dead:
`i < 5 && t[i]` in an expanded loop); a check in a loop body is reported even though the
loop may run zero times (the warning says "whenever it runs"). It is a warning, not an error,
because the folder sees inlined bodies and constant arguments that are not in the source of
the function holding the check, and because rejecting a program for a trap on a path that
never runs would make the language depend on the optimizer. `clever check` runs no
optimizer and prints no such warning. Test: `tests/checks/run.sh` (two warned sites, one
guarded site not warned).

---

## 13. File ownership

Three implementers, three branches: `v1/core`, `v1/vector`, `v1/safety`. A file has **one
owner**, and only the owner commits to it. If you need a change in someone else's file, ask
the owner (or send the patch for them to commit); do not edit it. The foundation (§2) exists
so that this is rarely needed.

### 13.1 Existing files

| File | Owner | Others reach it through |
|---|---|---|
| `Clever/Syntax/*` | Core | grammar is fixed by §2 F1 |
| `Clever/Core/{Types,Core,Elab,Ownership}.lean` | Core | primitive registry; `Secrecy` and `ParOutline` passes |
| `Clever/Flow/{IR,Lower,Optimize,Interp}.lean` | Core | `Inst.prim`, `vload`/`vstore`, `par`; `ParThunk` |
| `Clever/Flow/Legalize.lean` | Vector | `Prim.expand?` for scalar and ct primitives |
| `Clever/Backend/C.lean` | Vector | `Prim.emitC`; Core supplies the `assume`, `par`, `copyBytes` / `fillBytes` and `restrict` printing in the foundation; Vector adds `always_inline` (§4.7) |
| `Clever/Backend/Wasm.lean` | Core | |
| `Clever/Backend/LeanModel.lean` | Core | `Prim.emitLean` |
| `Clever/Backend/WGSL.lean` | nobody (unchanged) | |
| `Clever/Driver.lean`, `Main.lean`, `Clever.lean`, `lakefile.toml` | Core | `Clever/Cli/{Vector,Safety}.lean` |
| `tools/{difftest,c_harness,clvsig,gen_case_expects}.py`, `tools/wasm_run.mjs`, `tests/run.sh` | Core | `tests/models/expects/<owner>.py` |
| `tools/fuzz/*` | Core | |
| `README.md`, `docs/spec/SPEC-v0.md`, `docs/perf/PERF.md`, `docs/guides/PROOF_STATUS.md` | integrator, at the end | each owner writes the facts into their final report |
| `docs/spec/SPEC-v1.md` | the owner of the section being amended (§17) | |

### 13.2 New files

| Owner | Files |
|---|---|
| **Core** (slices and chunk loops, tuples, carries, contracts, `inline fun`, small arrays by value, local vector arrays in Elab/Lower, proofs) | `Clever/Prim.lean`, `Clever/Prim/Scalar.lean`, `Clever/Flow/Facts.lean`, `Clever/Proof/{Sha256,Key,Manifest,Prove,Trust}.lean`, `tools/proof_audit.lean`, `Clever/Cli/Core.lean`, `Clever/Tests/{Slices,Tuples,Carry,Contracts,Facts,Inline}.lean`, `tests/models/expects/core.py`, `tools/check_asm.py`, `tests/asm/{add4,sub4,mont,restrict}.toml`, `tests/cases/{sl,tup,carry,req,inl}_*`, `tests/cases/err_{sl,tup,req,inl}_*`, `tests/contracts/`, `examples/{fe25519,mont,sha256,goldilocks_contracts}.clvr`, `tests/perf/crypto/{x25519,fp256,fp381,sha256_scalar}/` |
| **Vector** (SIMD, hardware intrinsics) | `Clever/Prim/Vec.lean`, `Clever/Prelude.lean`, `Clever/Prelude/hw.clvr`, `Clever/Backend/CVec.lean`, `Clever/Cli/Vector.lean`, `Clever/Tests/{VecPrim,Hw}.lean`, `tests/models/expects/vector.py`, `tests/cases/{vec,hw}_*`, `tests/cases/err_vec_*`, `tests/vec/`, `tests/hw/`, `examples/{chacha20,poly1305,aes,ghash,aes_gcm,sha256_hw,sha512_hw,keccak,mlkem_ntt}.clvr`, `tools/bench_crypto.py`, `tests/perf/crypto/{sha256,sha512,keccak,chacha20poly1305,aes256gcm,mlkem_ntt}/` |
| **Safety/Parallel** (secret types, parallel construct, runtime, law tooling) | `Clever/Prim/Ct.lean`, `Clever/Core/{Secrecy,ParOutline}.lean`, `Clever/Flow/ParThunk.lean`, `Clever/Tools/{Gen,Test,Mutate,Equiv}.lean`, `Clever/Cli/Safety.lean`, `Clever/Backend/Metal.lean` (stage 2), `runtime/*`, `Clever/Tests/{Secrecy,Par,Tools}.lean`, `tests/models/expects/safety.py`, `tests/cases/{sec,par}_*`, `tests/cases/err_{sec,par}_*`, `tests/par/`, `tests/tools/`, `examples/{par_hash,x25519_secret}.clvr`, `tests/perf/crypto/par_hash/` |

`tools/check_asm.py` takes its expectations from one file per check under
`tests/asm/<name>.toml`, so Vector and Safety add checks without editing the tool.
`tools/bench_crypto.py` discovers benchmarks as directories under `tests/perf/crypto/`, each
with a `bench.toml`, a `.clvr` source (or a path into `examples/`) and a `rust/` crate
exporting the same C signature (§14).

### 13.3 Dependencies between implementers

| Needs | From | Until then |
|---|---|---|
| Vector, Safety: everything in shared files | Core: foundation (§2) | work in own new files: `VecPrim.eval` and its tests, the prelude references as plain Clever over arrays, the runtime and its tests, the input generator, Rust baselines |
| Vector: `Vec.loadLe` / `load` / `store` | Core: slice places and the bounds-check helper in Lower | build vectors from lanes |
| Vector: tuple results for `sha256Rounds4` etc. | Core: tuples | |
| Vector: local `Array<Vec<..>, M>` (§7.2), `inline fun` (§4.7) | Core: Elab/Lower (step 2), Optimize (step 3) | named locals; hand-copied layers |
| Safety: `par for` over `chunksExact` | Core: the sequential chunk loop (§3.3) | the `chunks(n)` form |
| Safety: `par for` over `.chunks` | Core: slices | `ParOutline` on a hand-built Core test |
| Safety: `ensures` laws in `clever test` | Core: contracts | plain laws |
| Safety: secret hardware intrinsics (§8.3) | Vector: prelude | |
| Core: `clever trust --lines` | Safety: `spec-mutate` result file | count all bodies as unpinned |

### 13.4 Commits and merging

Rules of the repository apply: many small commits, subject `<area>: <imperative summary>`
of at most 72 characters, a wrapped body saying why and what, every commit builds. Rebase
your branch on `main` before each merge; `main` moves by fast-forward only. Before a merge:
`lake build`, `tests/run.sh`, `tests/run.sh --no-opt`, `proofs/check.sh`,
`python3 tools/fuzz/regress.py`, and your own test scripts. At most four parallel build
jobs; no fuzz or mutation run longer than two minutes or 300 programs.

---

## 14. Benchmarks and acceptance

The user asked for jaw-dropping cryptographic performance, measured honestly. This section
says what is measured and what may be claimed.

### 14.1 Protocol

One tool, `tools/bench_crypto.py`, modelled on `bench/poseidon2/bench_perf.py`:

- Clever and Rust are built and timed **in the same run**, as fresh processes in alternating
  order that reverses every other round, after one discarded warmup round, at least 7 samples
  (default 15).
- Both sides are called through the same C driver with the same buffers; every timed result
  must be bit-identical to the others and to a known answer.
- Reported per benchmark: median, fastest sample, median of paired ratios, rounds won, the
  load average at start, and the toolchain versions. **Verdict**: *win* if the paired median
  is below 0.95 and Clever is faster in at least two thirds of rounds; *loss* above 1.05;
  otherwise *tie*. Losses and ties go in the table like wins.
- Never compare with a number from another run. Say that the machine is shared and noisy.

### 14.2 Workloads and baselines

For each workload two Rust baselines are measured when both exist: the best **pure Rust**
crate and the best implementation **callable from Rust** (which may be assembly underneath).
The implementer must confirm which code path the baseline takes on this CPU (hardware
instructions or not) and record it; crate versions are pinned by `Cargo.lock`.

| Workload | Clever features exercised | Candidate baselines |
|---|---|---|
| SHA-256, 64 B / 1 KiB / 1 MiB | slices, hardware intrinsics | `sha2`; `ring` or `aws-lc-rs` |
| SHA-512, same sizes | same | `sha2`; `aws-lc-rs` |
| Keccak-f[1600], SHA3-256 1 MiB | slices, scalar and `Vec<U64,2>` with SHA-3 helpers | `sha3` / `keccak`; `aws-lc-rs` |
| ChaCha20-Poly1305, 1 KiB / 64 KiB | vectors, carries | `chacha20poly1305`; `ring` |
| AES-256-GCM, 1 KiB / 64 KiB | AES and `clmul` intrinsics | `aes-gcm`; `ring` or `aws-lc-rs` |
| X25519 scalar multiplication | carries, `mulWide`, secret types | `x25519-dalek`; `aws-lc-rs` |
| 256-bit and 381-bit Montgomery multiplication | carries, contracts | `p256` / `ark-ff`; `blst` |
| ML-KEM-768 NTT and inverse NTT | vectors (`mulHiDblRound`, `sar`), `inline fun` | `ml-kem`; `libcrux-ml-kem` |
| Hash 2^20 64-byte leaves (SHA-256) | `par for` over `chunksExact` | the SHA-256 baseline under `rayon` |
| Poseidon2 (existing) | contracts removing checks | Plonky3 (`bench/poseidon2/rust`) |

### 14.3 What may be claimed

- Single-stream SHA-2 and AES-GCM with hardware instructions are bounded by instruction
  latency; against tuned assembly the realistic ceiling is a tie. A tie there is reported as
  a tie.
- Expect **losses** against hand-written assembly: `blst` (381-bit multiply) and
  `aws-lc-rs` X25519. They are measured and reported as losses, with the remaining gap in
  instructions per multiply.
- Wins are most plausible where the Rust baseline is scalar or generic and Clever can be
  specialized and check-free (field arithmetic, NTT, Keccak, multi-buffer and parallel
  hashing). Whether they materialize is an empirical question; the spec does not promise a
  number.
- Each win must name its cause (which instruction selection, which removed checks, which
  parallelism), as `docs/perf/PERF.md` does for the wasm multiply, and say whether Rust could do
  the same.
- "Proofs pay rent" is demonstrated only by a pair of builds of the same source with and
  without `--use-proofs`, timed in the same run, with the trust report showing which checks
  the proofs removed.

---

## 15. Order of work

Each line is mergeable on its own. "Done" means the required tests of that section pass on
every backend the section lists, and v0 programs still produce identical output (§1.2).

| Step | Core | Vector | Safety/Parallel |
|---|---|---|---|
| 0 | Foundation F1–F6 (strict harness, `restrict`) | `VecPrim.eval` + unit tests; Rust baselines and `bench_crypto.py` skeleton | runtime + `tests/par` on hand-written C; input generator |
| 1 | Tuples (§4), carries (§5) | Vec types and primitives on interp, C, lean (§7) | `clever test` (§11.1) |
| 2 | Slices and chunk loops (§3), harness with buffers, local vector arrays (§7.2) | Vec load/store; wasm-c with simd128; ChaCha20 | `Secrecy` with `ctBool` (§9) |
| 3 | Contracts on the reference path (§6.1–6.3), `inline fun` (§4.7) | Prelude and hardware intrinsics (§8); SHA-256, AES-GCM | `par for` on CPU (§10.1–10.4) |
| 4 | Fact set, `--use-proofs`, `clever prove` (§6.4–6.5, §11.4) | Keccak, ML-KEM NTT, Poly1305; benchmarks | `spec-mutate`, `equiv` (§11.2–11.3) |
| 5 | `clever trust` (§12); field-arithmetic examples and benchmarks; small arrays by value (§4.6, only if measured) | wasm-direct scalarization (optional) | secret X25519; parallel benchmark; Metal (optional) |

---

## 16. Not in v1

Stated so that nobody builds them by accident, and so that reports can say "refused" rather
than "missing":

- Slices stored in variables, records or results; disjoint `&mut` sub-borrows of one buffer
  in one call; slices of records, `Bool`, `U128` or `Vec`.
- Tuple variables, tuple parameters, nested tuples.
- `Vec` in records, constants, exported signatures or any array other than a local
  (§7.2), and vector arrays behind `&` / `&mut`; variable shift, lane or shuffle indices;
  signed lane *types* (`sar`, `mulHiDbl`, `mulHiDblRound` and the functions whose name ends
  in `S` read lanes as signed).
- Run-time CPU feature dispatch; x86 hardware mappings beyond optional.
- Secrecy-polymorphic user functions; wiping secrets; setting the DIT bit; any claim about
  the timing of machine code.
- Run-time checking of `ensures`; contracts on `extern` results; quantifiers in clauses;
  discharging a `requires` by anything beyond the fact set; arithmetic (affine) reasoning in
  the fact set; using a `proven-native` law or a non-comparison conjunct as an assumption.
- `while` loops, recursion, heap allocation.
- Threads in wasm; nested or reducing parallel loops (`par` with accumulation); atomics.
- Proven compiler passes. Every pass remains tested, and the trust report says so.

---

## 17. Amendments

A change to this contract is a commit `spec: <what changed>` that edits the section and adds
a dated line here saying what changed and why. Implementation never silently diverges from
the text: if a rule turns out wrong or unimplementable, amend first, then implement.

- 2026-11-10: first version.
- 2026-11-10: revised after the soundness and performance reviews; every change and every
  rejection is recorded in Appendix A.
- 2026-11-10 (Core, while implementing §2–§6, §11.4, §12). What the implementation does
  where it differs from the text above:
  - §1.2 rule 7: a fourth deliberate change to the C of v0 programs. The fact set (§6.5)
    also folds guards in v0 code (a loop test, a repeated divisor check); Poseidon2 goes
    from 74 to 72 trap sites. Shown in the commit that adds `Flow/Facts.lean`.
  - §5.2: **wasm-c** expands `addCarry` / `subBorrow` / `byteSwap` / `select` with `expand?`
    before legalization, like wasm-direct, instead of printing the builtins. wasm has no
    carry flag, and one path is tested instead of two.
  - §5.2: C prints `select` as `__builtin_unpredictable(c) ? a : b` under clang, so that a
    group of selects on one condition stays `csel` (it became a branch in the final
    subtraction of a 6-limb Montgomery multiplication). A hint, not a §9 guarantee.
  - §5.3: `tests/asm/mont.toml` allows up to 12 `cset` in `mont6` (measured: 11, with 72
    `mul`, 72 `umulh`, 103 `adcs`, 6 `csel`, no branch). "No `cset` in a row" is not what
    Apple clang 21 emits: the carry that leaves a row's low chain is materialized while
    the high chain runs.
  - §6.3: the checking wrapper of an `extern` with `requires` is the Flow function
    `f$checked`; the import keeps the name `f`.
  - §6.4 item 2: `f$impl` assumes only the *usable* `requires` conjuncts (the rule of item
    3), so that an assumption never contains a call, a load or a trap site.
  - §11.4: a key hashes **all** records, constants and functions of the model, not only
    those the statement depends on. Coarser (any change to the program invalidates every
    key), never more permissive. `--timeout` is not implemented.
  - §11.5, §12: `clever trust` has no `--json` and no `--lines` yet; discharged
    preconditions are listed per function with their justification, not per call site.
  - Not done in the Core part: §4.6 (small arrays by value: no measurement was made, so
    nothing was merged), the unit-test modules
    `Clever/Tests/{Slices,Tuples,Carry,Contracts,Facts,Inline}.lean` (the differential
    cases cover the features; the `emitLean` and `expand?` forms of the scalar primitives
    are checked against the Python models through the lean and wasm targets of
    `carry_basic`), and the fuzzer generator. `par for` is rejected by Elab ("not
    implemented yet") until `ParOutline` exists.
- 2026-11-10 (Safety/Parallel, the CPU `par for` of §10). What the implementation does
  where it differs from §10.4 and §10.7:
  - There is no `Stmt.parCall`. `ParOutline` outlines the body into `f$$parK` and leaves a
    loop whose body is exactly that call: the `chunksExact` form stays a `forChunks` with
    the `par` flag; `X.chunks(n)` becomes the plain Core loop of §10.3 (`val`s for the
    length, `n` and the count, then `for (i in 0 until count)` over an unchecked `sub`).
    Lower recognizes such a loop by its body (a call of a `$$par` function) and lowers it
    through `Inst.par`. Every other pass sees ordinary Core, so the interpreter and the Lean
    model run the sequential loop without knowing about `par`.
  - The thunk is built on Flow by closure conversion (`Flow/ParThunk.lean`): Lower lowers
    the loop once over `lo .. hi-1` inside the enclosing function, and `build` moves that
    code into `f$thunkK(ctx, lo, hi)`; every local of the enclosing function it mentions is
    a capture, stored into the context block by the caller and loaded back once by the
    thunk. `build` fails if the moved code writes an outer local, so a checker bug cannot
    become a miscompilation. The context block holds pointers in 8-byte slots (a new
    `load` / `store w64` form on `ptr`, IR.lean).
  - The source of `chunks(n)` may not contain a call (it is evaluated once per chunk), and
    the `par` keyword's position is where §10.2 errors are reported.
  - Runtime: the pthread pool has `threads - 1` workers and the caller is the last thread;
    a call while another host thread holds the pool runs sequentially on the calling thread
    instead of waiting. `clv_rt_threads()` reports the thread count the grains are planned
    for (`CLEVER_THREADS` only sets the grain size under `dispatch_apply`, which picks its
    own threads).
  - §10.7: on macOS ThreadSanitizer does not report races between `dispatch_apply`
    iterations (a deliberate race is reported only in the pthread build), so
    `tests/par/run.sh` also builds the pthread pool under TSan, and that build is the race
    check. The differential runner builds every native C program that uses `par for` with
    the runtime, under ASan + UBSan and under TSan. `tests/par/run.sh` also runs a unit
    test of the runtime (`tests/par/rt_test.c`): every index exactly once around the grain
    boundaries, counts near 2^64, a nested launch, and four host threads at once.

- 2026-11-10 (Vector, the SHA intrinsics of §8). What the implementation does where it
  differs from §7.4 and §8:
  - §8.1: `@hw("name")` is one lexer token; `Driver.parse` rejects it outside the prelude
    and appends the prelude declarations a program names (by identifier tokens), with
    their helpers. A program that declares an intrinsic's name keeps its own declaration;
    one that declares a helper's name while using the intrinsic is an error.
  - §8.2: the `sha512Rounds2` lowering is derived above from the Arm ARM pseudocode and
    confirmed on the M5.
  - §8.4: the SHA known answers go through `lib/crypto` (`sha2_kat.py`, built with and
    without the instructions) rather than `examples/sha*_hw.clvr`.
  - §7.4: wasm-direct scalarizes vectors (`Flow/Scalarize.lean`) instead of rejecting
    them, so the programs that use the prelude run on all five targets.

- 2026-11-10 (Metal, §10.5, rewritten above). What changed against the first text, and why:
  - `par(gpu) for` landed **before** the CPU `par for` (stage 2 before stage 1), because the
    two were built in parallel. It does not depend on `ParOutline` / `ParThunk`: the body is
    outlined from the lowered sequential chunk loop, in `Clever/Flow/GpuKernel.lean`. After
    the rebase onto the CPU `par for`, `ParOutline` leaves a `par(gpu) for` a chunk loop
    (keeping its mode) and Lower runs it sequentially on the other targets, not through
    `Inst.par`; a `par for` inside a `par(gpu) for` body, or a `par(gpu) for` reached from a
    `par for` body, is a nested-`par` error.
  - "No fallback" is a property of a `clever metal` build. On every other target the
    construct is the sequential loop, so one source runs on CPU, wasm and GPU.
  - The kernel profile allows `U128` (split by the existing wasm legalization) and loops
    with run-time bounds (every Clever loop is bounded; MSL has loops). It forbids
    pointers chosen at run time, which the first text did not mention: MSL pointers are
    typed by address space.
  - Captures are **scalars only**. Read-only slices and arrays from outside the loop are
    rejected for now: at the Flow level their length is not known to the launch stub.
  - The kernel is not "the outlined function printed as MSL" one to one: memory is typed
    per root because the Metal compiler assumes strict aliasing (measured on the M5 Max).
  - New files: `Clever/Flow/GpuKernel.lean`, `Clever/Cli/Metal.lean`,
    `runtime/clever_metal.{h,m}`, `tools/metal_test.py`, `tests/models/expects/metal.py`,
    `tests/metal/run.sh`, `tests/cases/{gpu,err_gpu}_*`. Shared files touched: `ParMode`
    replaces the `Bool` of `forChunks` (no coercion to `Bool`: every pass names the mode), Lower reports
    the gpu loops in `Notes`, `Driver.frontend` runs the Metal check, `Main.lean` falls
    through to `Cli.Metal.dispatch`.

- 2026-11-14 (Vector, for `bench/json`): `compressLanes` (§7.1, with its reason for a bit
  mask and for its name) and the intrinsic `clmulLo` of §8.2, which was specified and not
  implemented (§8.4).
- 2026-11-14 (Vector, for `bench/json`): the bounds of primitive results. The optimizer's
  intervals, the linear engine (as the result atom's axiom) and the translation validator
  took every primitive result as ranging over its whole type. `Prim.resultMax` gives the
  bound the reference semantics guarantees where it is tighter: `ctz` and `clz` at most the
  width, the count of `compressLanes` at most 16, `laneMask` of `n` lanes below `2^n`.
  With it a check such as `t[ctz(m)]` on a 65-entry table, or a store at an offset summed
  from counts, is removed by the existing range rules. The bound is *proven* against `eval`
  (amended 2026-11-15): `Clever/Prim/BoundsProofs.lean` (`resultMax_sound`, standard axioms
  only, in `proofs/validate_audit.lean`), for `laneMask` on vectors of at most `n` lanes
  each below `2^bits`, which the interpreter's checker guarantees of every well-typed
  program. `Clever/Tests/PrimBounds.lean` still checks it at and around the inputs where it
  is reached (every width, every 16-bit mask, every lane).

- 2026-11-15 (Vector, for `bench/json`): `maskBits` (§7.1). The C backend prints a scaled
  index into a data segment aligned to at least the element as typed pointer arithmetic,
  `(uint8_t *)(void *)((const uint64_t *)(const void *)base + i)` (likewise 2- and 4-byte
  elements), when every write of the base pointer is the segment's address: the access
  itself is still the `memcpy` helper through `uint8_t *`, so aliasing is unchanged, and
  the pointer converted is aligned. LLVM then keeps the index and scales it in the load
  (`ldr x, [base, w, uxtw #3]` after `ubfx`) instead of folding a byte index's mask and
  shift into two instructions; `bench/json`'s minifier loses 8 instructions per 64 bytes.

---

## Appendix A. Decisions

Outcome of the two reviews of the first version. S = soundness finding, P = performance
finding, numbered as in the reviews. The text of soundness finding 14 and performance
finding 10 arrived cut off; both were resolved from the part that was readable, and
anything after them was not seen.

**Accepted**

| Finding | Decision | Where |
|---|---|---|
| S1 `ensures` assumes ran on secrets | labels are inferred in `ensures`; a secret conjunct is never emitted | §6.4, §9.2 |
| S2 forged `proven` | only kernel-only proofs license an assume (`proven-native` never does); statements precede all proof text; verdict from an import-free audit script; extra declarations fail; `manifest not re-verified`; Lean version source stated | §11.4, §12 |
| S3 model untested per primitive | `emitLean` and `expand?` differentials against `eval` required for every primitive | §2 F3, §5.3, §7.6, §9.6 |
| S4 any crash counted as a trap | only the `__builtin_trap` signal / wasm `unreachable` is `TRAP`; ASan+UBSan builds of `sl_`, `vec_`, `req_`, `par_` | §1.2, §2 F6 |
| S5 AES guard, prelude secrecy | guard also covers `CLEVER_NO_HW`; prelude checked with all parameters secret at build time; AES exception stated (guard and exception dropped 2026-11-25: the AES references are constant time) | §8.3, §9.4 |
| S6a/b hand-written masks, wasm-c | `ctBool` barrier on secret comparisons, select conditions and Bool casts, in both C dialects; asm checks extended | §9.5, §9.6 |
| S7 trapping hardware reference | build fails if an `@hw` body keeps a trap site after `Optimize` | §8.1 |
| S8 splitting `&&` in `ensures` | only `requires` is split; one `ensures`, one law | §6.1, §6.2 |
| S9 emitted `ensures` is code | assume only for single-comparison conjuncts over scalars; the rest `proven, not used`; `old` is never snapshotted | §6.4 |
| S10 facts past a join | facts scoped by Flow structure; loop-assigned slots killed at loop entry; tests added | §6.5, §6.7 |
| S11 chunk count overflow | `len / n + (len % n != 0)`; edge tests | §10.3, §10.7 |
| S12 `extern` under `par` | rule is transitive | §10.2 |
| S13 memory after a trap | unspecified; host obligation | §1.2, §3.5, §12 |
| S14 body trap in `clever test` | body trap discards the input, clause trap is a counterexample | §11.1 |
| P1 one call per chunk | thunk takes `(ctx, lo, hi)`; runtime hands out grains | §2 F4, §10.4 |
| P2 slow multiply-accumulate form | guidance is the two-chain form; `check_asm` on `mont` rows; likely losses named | §5.1, §5.3, §14.3 |
| P3 no doubling high multiply | `mulHiDbl`, `mulHiDblRound`, `sar` vector primitives | §7.1, §7.4 |
| P4 no vector aggregates | local `Array<Vec<T,N>, M>` only | §7.2 |
| P5 array copies per field op | small by-value arrays as scalars, optimized pipeline only, gated on a measurement | §4.6 |
| P6 `restrict` optional | mandatory on every borrow, exports included | §3.4, §12 |
| P7 no `inline fun` | added; `always_inline` on hw wrappers and `Vec` functions | §4.7 |
| P8 block loops keep checks | `chunksExact` chunk loop with up to three sources, for `for` and `par for`; `xorInto` gets its `requires` | §3.1, §3.3, §10.1 |
| P9 barrier per select | one barrier per condition value; `ctSelect` is a plain masked expression at every width | §9.5 |
| P10 `copyFrom` / `fill` as loops | `copyBytes` / `fillBytes` with run-time length | §2 F4, §3.4 |

**Rejected**

| Finding | Reason |
|---|---|
| S2: reject proof text that adds any *attribute* | attributes leave no constant to compare; they cannot affect a kernel-only proof, and native proofs no longer license anything |
| S6c / P9: vector-register (`"+w"`) barrier and a `Vec` or `U128` barrier form | the barrier sits on the scalar `Bool` condition, so no wide value is ever barriered |
| S6: barrier on *every* secret `Bool` (including carries) | it would break `adcs` chains in secret field arithmetic; carries are barriered only when used as a select condition or cast |
| S7: check trap sites in *unoptimized* Flow | checks that only interval analysis removes (a loop index into a fixed table) are still present there; the test runs after `Optimize` and is labelled tested |
| P4: `&mut Array<Vec<..>, M>` parameters | not needed once the local form exists and round helpers return tuples; kept in §16 |
| P5: drop the zero `memset` before a full overwrite | LLVM's dead-store elimination already does it; no assembly evidence that it survives |
| P8: an affine rule in the fact set | `chunksExact` removes the checks at the source; arithmetic stays with interval analysis and LLVM |
| P8: more than three chunk sources | no workload in §14.2 needs it |
