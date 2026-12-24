# 8. v0.1 Single-Page Reference

A concise cheatsheet for Clever v0.1 syntax, types, operators, attributes, proofs, and CLI commands. The implementer specifications are in [`docs/spec/`](../spec/README.md).

---

## Types & Literals

| Category | Types | Literals / Construction |
|---|---|---|
| **Booleans & Unit** | `Bool`, `Unit` | `true`, `false`, `()` |
| **Unsigned ints** | `U8`, `U16`, `U32`, `U64`, `U128` | `42`, `0xFF`, `1_000u64`, `0u128` |
| **Signed ints** | `I8`, `I16`, `I32`, `I64`, `I128` | `-7i32`, `100i64`, `0i128` |
| **Floats** | `F32`, `F64`, `FastF32` | `1.5f32`, `3.14`, `x.fast()`, `x.exact()` *(forbidden under `--consensus`)* |
| **Fixed arrays & slices** | `Array<T, N>`, `&Slice<T>`, `&mut Slice<T>` | `[1, 2, 3]`, `[0u64; 64]` |
| **Tuples** | `(T1, T2, ...)` | `(a, b)`, `val (x, y) = pair` |
| **Heap values (CoW)** | `Buf<T>`, `Bytes` (`Buf<U8>`), `String`, `Map<K, V>`, `Set<K>` | `Buf<U64>()`, `Bytes()`, `Bytes.zeros(n)`, `b"abc"`, `x"01ff"`, `"hi $name"`, `Map<U64, U64>()` |
| **Options & Results** | `Option<T>` (`T?`), `Result<T, E>` | `null`, `Some(v)`, `Ok(v)`, `Err(e)` |
| **SIMD vectors** | `Vec<T, N>` | `Vec<U32, 4>(a, b, c, d)` |
| **Secrecy** | `Secret<T>` | `declassify(expr)`, `select(cond, a, b)` |
| **Capabilities** | `Io`, `Out`, `In`, `Fs`, `Clock`, `Rng`, `Net`, `Args` | Passed to `main(io: Io)` |
| **Concurrency** | `Task<T>`, `Channel<T>`, `Locked<A>`, `Atomic<T>` | `scope { spawn { ... } }`, `Channel<T>(cap)`, `Atomic<U64>(0u64)` |

---

## Operators

| Kind | Operators | Behavior |
|---|---|---|
| **Checked arithmetic** | `+`, `-`, `*`, `/`, `%`, unary `-` | Traps on overflow or div-by-zero (`trap: overflow`, `trap: div`) |
| **Wrapping arithmetic** | `+%`, `-%`, `*%` | Modular wrap mod `2^W` (never traps) |
| **Bitwise & shifts** | `&`, `\|`, `^`, `~`, `<<`, `>>` | Shifts trap if count `>= W` (`trap: shift`) |
| **Comparisons & logic** | `==`, `!=`, `<`, `<=`, `>`, `>=`, `!`, `&&`, `\|\|` | `&&` and `\|\|` short-circuit left-to-right |
| **Null / Error ops** | `?.`, `?:`, `?`, `!!`, `is`, `!is` | `!!` traps (`trap: unwrap`); `?` propagates `null` / `Err` |
| **Casts & intrinsics** | `.toU8()`..`.toU128()`, `.toI8()`..`.toI128()`, `.truncU8()`..`.truncU64()`, `.checkedU8()`..`.checkedU64()` | `to*` only widens (a narrowing `to*` is a compile error); `trunc*` keeps the low bits; `checked*` traps when the value does not fit (`trap: overflow`) |
| **Math / bit helpers** | `addCarry`, `subBorrow`, `mulHi`, `mulWide`, `rotl`, `rotr`, `clz`, `ctz`, `popcnt`, `select`, `uabs` | Constant-time friendly where noted |
| **Branch hints** | `likely(c)`, `unlikely(c)` | The condition itself; lays out the branch in C |

---

## Declarations & Control Flow

```clever
// Constants & compile-time functions
const N: U32 = 4u32
const fun doubleConst(x: U64): U64 = x *% 2u64

// Records, enums, traits, impls
@derive(Eq, Ord)
data Vec2(val x: I32, val y: I32)

@derive(Eq)
enum Msg { Ping, Data(val v: U64) }

trait Tag { fun tag(&this): U8 }
impl Tag for Msg {
  fun tag(&this): U8 = when (this) {
    Msg.Ping -> 0u8
    is Msg.Data -> 1u8
  }
}

// Functions, contracts, loops
fun helper(x: U64): U64 = x +% 1u64

@noabort
export fun sumTo(n: U64): U64 {
  val lim = if (n < 1000u64) { n } else { 1000u64 }
  var acc = 0u64
  for (i in 0u64 until lim) {
    acc = acc +% helper(i)
  }
  acc
}
```

Evaluation is strict and left to right. A newline ends a statement. A `val` may reuse the name of a local from an enclosing scope; reusing the name of a `var` that way is a warning (`acc = acc +% i` updates the `var`, `val acc = ...` declares a new one).

Other top-level declarations:
- `package name` / `import pkg.item` / `private fun ...` (in packages)
- `module M(N: U32, ...) { ... }` / `instance Alias = M(...)`
- `partial fun ...` (unmeasured loops/recursion allowed; opaque to proofs)
- `suspend fun ...` (`scope { spawn { ... } }`, `.await()`)
- `actor class A(...) { ... }` / `locked class L(...) { ... }`
- `cap class C models M { ... }` / `[pure] extern fun ... [models g]`
- `inline fun ...` / `unsafe fun ...` / `unsafe { ... }`

---

## Attributes

| Attribute | Purpose |
|---|---|
| `@derive(Eq, Ord, Show, Hash, Codec)` | Auto-generates trait impls (and Lean-proven `Eq.lawful` for plain types) |
| `@noabort` | Verifies zero trap sites survive optimization (enforced by `--require-noabort`) |
| `@cold` / `@inline(always)` | Never inlined / always inlined by the C compiler; no effect on results |
| `@musttail` | Calls inside the function's recursive group take no stack (C; a self call is a loop on every target) |
| `@limits(heap = 64 MiB)` | Sets deterministic heap resource ceiling for the build |
| `@budget(code = 16384)` | Enforces maximum compiled code size in bytes (`clever c|wasm -o`) |
| `@symbol("c_name")` | Sets external C/Wasm symbol name on `export` or `extern` |
| `@variadic(N)` | On an `extern fun`: a C variadic host function, N fixed parameters then `...` (`@variadic(2)` for `open`) |
| `@sandbox(connect = [443], listen = [8080], read = ["/etc"])` | The executable's kernel sandbox: TCP ports, read-only paths |
| `@hw("name")` / `@native(alt)` | Prelude/std hardware intrinsics and native SIMD fast paths (listed in `clever trust`) |

---

## Proof Tactics (`law` / `ensures` / `invariant`)

| Proof form | Engine | Best for |
|---|---|---|
| `proof by bv` / `proof by bv(timeout = N)` | Clever word kernel (bit-blast + LRAT) | Bitwise identities, carries, masking, 64-bit reductions |
| `proof by decide` | Clever data kernel (evaluation) | Closed/concrete claims |
| `proof by simp` / `simp [L1, L2]` | Clever data kernel (simplifier) | `&mut` state passing, small loops, unfolding + lemmas |
| `proof by cases e; ...` | Clever data kernel | Case splitting on booleans, enums, comparisons |
| `proof by induction x [generalizing y]; ...` | Clever data kernel | Structural induction on recursive enums / `Bytes` |
| `proof by rewrite L` / `use L(...)` / `exact L` | Clever kernel | Composing previously proven laws as lemmas |
| `proof by lean: <tactics>` | Lean 4.34 kernel (audited) | Wide nonlinear arithmetic (`omega`), loop simulations |

---

## CLI Command Reference

### Core Compile & Run
```sh
clever check F.clvr [--effects]                       # Parse, elaborate, ownership, secrecy check
clever run F.clvr fn args... [--target c|wasm|js] [--interp=fast|spec|check] [--stats]
clever run F.clvr main [--clock T] [--seed S] [--root DIR] [--net FILE] [--env K=V] [-- ARGS...]
clever c F.clvr [-o out.c] [--use-proofs M [--verify]] [--require-noabort] [--trust-report R] [-g]
clever c F.clvr --exe -o prog [--dev|--release] [--cgu N] [--cpu x86-64-v3] [--keep-ll] [--sandbox] [--platform P]  # Executable, by direct LLVM + cleverlibc
clever c F.clvr --exe --via-c -o prog [--keep-c] [--link host.c] [--asan] [-g]                    # Executable, through C
clever c F.clvr --llvm [-o out.ll]                    # LLVM IR
clever wasm F.clvr -o out.wasm [--direct] [--use-proofs M [--verify]] [--require-noabort] [--caps=host] [--trap=return] [--heap=host] [--trust-report R]
clever wasm-c F.clvr [-o out.c]                       # Freestanding wasm32 C fed to clang
clever js F.clvr [-o out.mjs] [-g]                    # ES module (32-bit limb legalization)
clever metal F.clvr [-o out.c] [--msl | --msl-source] # Metal Shading Language / host C stubs
clever lean F.clvr [-o Model.lean] [--calls CALLS]    # Lean 4 model + theorem stubs
```
*(Add `--consensus` to forbid floats; `--tv=on|strict|log|off` controls translation validation; `--no-opt` / `--opt-off P1,P2` control Flow optimization.)*

### Verification, Trust & Law Tools
```sh
clever prove F.clvr [-o F.proofs.json] [--cache DIR] [--verify M] [--via lean] [--incremental] [--all-deps]
clever trust F.clvr [--target c|wasm] [--use-proofs M] [--json] [--no-env]
clever hash F.clvr                                    # Canonical Core code/spec SHA-256 per def
clever secrets F.clvr                                 # Secret<T> & declassify audit report
clever checks F.clvr [--target c|wasm] [--fn NAME] [--counts C.json] [--input] [--json]
clever test F.clvr [--law NAME] [--n 1000] [--seed S] [--json]
clever laws F.clvr (--explain | --vacuity | --cex) [-n N] [--seed S]
clever spec-mutate F.clvr [--fn NAME] [--max 200] [--n 300]
clever mutate F.clvr [--fn NAME] [--max N] [--timeout 60] [--all] [--json] [-o FILE] [--cache DIR]
clever gate F.clvr [-o receipt.json] [--json] [--allow CHECK,..] [--declassify FILE] [--write-declassify]
clever equiv F.clvr f g [--n 10000] [--timeout 60]
clever sim F.clvr --entry f [--seeds 1000] [--from S] [--expect V] [args...]
```

### Packages, Interop & Developer Tools
```sh
clever fetch [DIR]                                   # Fetch deps to content-addressed store
clever lock [DIR] [--accept]                         # Diff or write trust-surface clever.lock
clever build [DIR] [-o OUT] [--target c|exe|wasm-c] [--dev|--release] [--via-c]  # Hermetic package build (enforces clever.lock)
clever update DEP --to PATH [--review] [--accept]    # Diff surface & re-prove dep laws locally
clever header F.clvr [-o F.h] [--caps=host] [--trap=return]
clever rust F.clvr [-o f.rs] [--caps=host] [--trap=return]
clever fmt [--check | --stdout] F...                 # Canonical formatter
clever lsp                                           # Language Server Protocol over stdio
clever script [--test | --native] F.clvs             # Script mode & promotion (`clever promote`)
clever const F.clvr NAME                              # Print compile-time constant value
clever profile F.clvr --driver D.c | clever asm F.clvr --fn NAME
```

Exit codes: `0` success, `1` compile/check error, `2` usage/IO error, `3` runtime trap (`clever run`), `4` law counterexample / review failure / `gate` refuses, `5` surviving mutants (`spec-mutate`, `mutate`), `6` unknown (`equiv`, `mutate`).
