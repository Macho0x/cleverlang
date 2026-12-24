# Token-frugal syntax: eight measured proposals

Status: proposal for discussion. This note changes no compiler, standard-library or proof
code.

Clever is written and reviewed by agents as much as by people, so every token a program costs
is paid repeatedly: in the prompt, in the diff, and in the context a reviewer reads. This
note measures where the token budget of Clever source goes in `lib/std/src`, then lists eight
changes ranked by the tokens they save. Some are style and tooling and work today; some need
a small language change. Each has the evidence, a before/after example, and implementation
notes.

## How to read the examples

A trailing `// #1`, `// #2` marks a line that changes; the notes under the block say what
changed at each marker. Unmarked lines are unchanged. `// before` / `// after` separate paired
snippets in one block where used. The markers and labels are editorial only: token counts
exclude them (and the whitespace used to align them).

Counts are model tokens (BPE), not lexer tokens: they use `tiktoken`'s `o200k_base` encoding
on the exact snippets shown. For example, `0u64` is one Clever lexer token but three BPE
tokens (`0`, `u`, `64`). BPE merges adjacent whitespace, so the per-category totals below
overlap slightly and are approximate. The full method and a reproduction script are in the
[appendix](#appendix-measurement).

## Where the tokens go

Measured at commit `3193573c5afe3aeb70f06a87a6e5a3a2288534d5`: `lib/std/src` has 53 `.clvr`
files and 26,056 lines. Raw tokens: 431,072. With comments stripped: 378,373 code tokens
(comments add about 52,699 tokens, 12.2% of raw).

| Slice of code | Tokens | Share of code |
|---|---:|---:|
| Identifiers | 117.6k | 31.1% |
| Numeric literal suffixes (`14,398` literals) | 26.5k | 7.0% |
| Commas (calls, params, generics, arrays) | 21.4k | 5.6% |
| Parens (4,225 control heads = 8.5k) | 18.8k | 5.0% |
| Keywords | 17.6k | 4.7% |
| Signature `: type` annotations | 17.4k | 4.6% |
| Braces | 11.2k | 3.0% |

Signature annotations split into 3,971 parameter annotations (about 12.8k tokens, 3.4%) and
1,492 return annotations (about 4.6k tokens, 1.2%). Other counts used below: `if (` 3,529,
`while (` 287, `for (` 372, `when (` 37, `else if` 217, `is Variant` patterns 60, data/enum
field `val` 100, `decreases (` 138, `invariant (` 2, `law` 155, `proof by bv` 44, single-line
braced `if` statements 2,031, `private fun` lines 210, `impl` blocks 26.

## Ranked summary

| # | Change | Stdlib ceiling | Status |
|---:|---|---:|---|
| 1 | Strip redundant literal suffixes | up to 26.5k (7.0%) | Works today; needs a typed lint/fix and sweep |
| 2 | Paren-free control heads | about 8.7k (2.3%) | Parser and printer change |
| 3 | `when` as dispatch default, plus binding patterns and `.Variant` | 20–39% per dispatch function; 1–3% of stdlib | `when` works today; bindings and `.Variant` are proposed |
| 4 | Expression-first style and braceless single-statement branches | up to 4.1k (1.1%) for braces; 20% on `clamp` | Expression style works today; statement printing needs a formatter change |
| 5 | Omit annotations another declaration fixes | about 5 tokens per impl method; ≤0.5% of stdlib | Return inference works today; impl parameter inheritance is proposed |
| 6 | `elif` | 217 tokens (0.06%) | Proposed; trivial |
| 7 | `val` default on record fields | 100 tokens (0.03%) | Proposed; cosmetic |
| 8 | `proof by bv` → `by bv` | 44 tokens (0.01%) | Proposed; optional, do not infer law binders |

---

## 1. Strip redundant literal suffixes

Numeric literal suffixes cost 26,547 tokens (7.0% of code tokens): 14,398 literals, each
suffix adding exactly two BPE tokens. By suffix: `u64` 8,593 literals (16,058 tokens), `u16`
4,118 (7,212), `u8` 703 (1,398), `u32` 491 (926), `i64` 447 (861), `i32` 40 (80), `u128` 6
(12).

Most are already redundant: the compiler has an expected type from the annotation, parameter,
loop, array or the other operand. `elabArrayLit` gives declared `Array<T, N>` elements their
`T`; `elabPair` gives one operand's type to the other for comparisons and arithmetic;
`elabForRange` gives loop bounds their type (both unsuffixed literals default to `U64`); and
`elabBranches`/`elabBranchesN` infer literal branches from the non-literal one. The one
stdlib file with a 4,096-entry table shows the size of the effect: `B64_PAIRS` is declared
`Array<U16, 4096>`, yet every entry is written `0x4141u16`.

**Before** (`lib/std/src/base64/base64.clvr:253`, **222 tokens**)
```clever no-check
fun base64EncodeRef(b: &Bytes): Bytes {
  val alpha = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
  var out = Bytes()
  var i = 0u64
  while (i < b.len) decreases (b.len - i) {
    val r = if (b.len - i >= 3u64) { 3u64 } else { b.len - i }                 // #1
    var x = 0u64
    for (k in 0u64 until 3u64) {                                              // #1
      x = (x << 8) | (if (k < r) { b[i + k].toU64() } else { 0u64 })          // #1
    }
    for (k in 0u64 until 4u64) {                                              // #1
      if (k <= r) { out.push(alpha[(x >> (18u64 - 6u64 * k)) & 63u64]) } else { out.push(61u8) }  // #1
    }
    i = i + r
  }
  out
}
```

**After — valid today, 200 tokens (−22, 9.9%)**
```clever no-check
fun base64EncodeRef(b: &Bytes): Bytes {
  val alpha = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
  var out = Bytes()
  var i = 0u64
  while (i < b.len) decreases (b.len - i) {
    val r = if (b.len - i >= 3) { 3 } else { b.len - i }                 // #1
    var x = 0u64
    for (k in 0 until 3) {                                              // #1
      x = (x << 8) | (if (k < r) { b[i + k].toU64() } else { 0 })       // #1
    }
    for (k in 0 until 4) {                                              // #1
      if (k <= r) { out.push(alpha[(x >> (18 - 6 * k)) & 63]) } else { out.push(61) }  // #1
    }
    i = i + r
  }
  out
}
```

Notes:
- `#1` — Drop each suffix where context fixes the type: `3` from the `U64` comparison; `0`,
  `3`, `4` from `for` bounds; `8` from the shift amount; `0` from the other `if` branch;
  `18`, `6`, `63` from the typed operand and index; `61` from `out.push`'s `U8` parameter.
- `var i = 0u64` and `var x = 0u64` keep their suffixes: with no expected type,
  `var i: U64 = 0` costs 8 tokens against 7. A suffix is cheaper than an annotation on a
  local.
- **Do not** default unsuffixed integer literals in `.clvr`: the `U64` default is script mode
  (`.clvs`) only. A suffix-free literal with no expected type must still be an error that
  asks for a suffix or annotation.

Smaller measurements from the same tree:
- `jsonIsWs` (`lib/std/src/json/json.clvr:79`), **40 → 32** (−8, 20.0%):

  ```clever no-check
  // before
  private inline fun jsonIsWs(c: U8): Bool = c == 32u8 || c == 10u8 || c == 13u8 || c == 9u8  // #1
  // after
  private inline fun jsonIsWs(c: U8): Bool = c == 32 || c == 10 || c == 13 || c == 9        // #1
  ```
  `#1` — `c: U8` fixes every comparison literal.

- `B64_PAIRS` line with eight entries, **65 → 49** (−16, 24.6%):

  ```clever no-check
  // before
    0x4141u16, 0x4241u16, 0x4341u16, 0x4441u16, 0x4541u16, 0x4641u16, 0x4741u16, 0x4841u16,  // #1
  // after
    0x4141, 0x4241, 0x4341, 0x4441, 0x4541, 0x4641, 0x4741, 0x4841,  // #1
  ```
  `#1` — Drop `u16` on each entry; `B64_PAIRS: Array<U16, 4096>` already fixes the type.
  The whole 4,096-entry table accounts for most of the file's 4,486 suffixed literals:
  **7,920 suffix tokens, 20.2% of `base64.clvr`'s 39,147 code tokens**.

- `tests/fmt/cases/layout.in.clvr` already writes `const K: Array<U64, 4> = [1u64, 2, 3, 4]`
  (25 tokens; `[1, 2, 3, 4]` is 23). The style is mixed today.

Why do it: largest single token pool, no semantic change, and it removes noise while keeping
widths explicit. Implement as a typed lint/fix or a `clever check --fix` pass, not in
syntax-only `clever fmt`, then sweep `lib/std/src` and the docs. Add positive tests for
suffix-free literals in each context and keep the existing "cannot infer the type of integer
literal" diagnostic for contexts without one.

---

## 2. Parentheses-free control heads

`if` 3,529, `while` 287, `for` 372 and `when` 37 give 4,225 heads, each with a required `(`
and `)`: 8,450 tokens (2.2%). `decreases (` (138) and `invariant (` (2) add about 280 more.
The Kotlin-style parentheses are pure overhead.

Clever can drop them without new keywords. The parser already has `noTrailing` and
`withoutTrailing` (used for contract clauses) so that `{` cannot start a trailing lambda
there. Clever has no juxtaposition application, so an expression ends at the next token that
cannot continue it. A condition that really needs a top-level trailing lambda keeps explicit
parentheses: `if (f { x }) ...`. This matches Rust, Swift, F# and OCaml.

**Before** `gcd` (`docs/book/02-language-tour.md`, **71 tokens**)
```clever no-check
export fun gcd(a0: U64, b0: U64): U64 {
  var a = a0
  var b = b0
  while (b > 0u64) decreases (b) {   // #1, #2
    val r = a % b
    a = b
    b = r
  }
  a
}
```

**After — proposed, 67 tokens (−4, 5.6%)**
```clever no-check
export fun gcd(a0: U64, b0: U64): U64 {
  var a = a0
  var b = b0
  while b > 0u64 decreases b {   // #1, #2
    val r = a % b
    a = b
    b = r
  }
  a
}
```

Notes:
- `#1` — Drop the parentheses around the `while` condition.
- `#2` — Drop the parentheses around a single `decreases` measure. Keep them for a tuple
  measure (`decreases (m1, m2)`); optionally keep `invariant (e)` as-is.

Second example, `findFirst` (`docs/book/02-language-tour.md`), **57 → 53** (−4, 7.0%):

```clever no-check
// before
fun findFirst(xs: &Array<U64, 4>, target: U64): U32? {
  for (i in 0u32 until 4u32) {          // #1
    if (xs[i] == target) { return i }   // #2
  }
  null
}
// after
fun findFirst(xs: &Array<U64, 4>, target: U64): U32? {
  for i in 0u32 until 4u32 {            // #1
    if xs[i] == target { return i }     // #2
  }
  null
}
```
`#1` — `for` header parentheses; `#2` — `if` condition parentheses.

Why do it: no new keywords or semantics; 2 tokens per head, about 8,730 tokens (2.3%) in
stdlib; combines with #4 so `clamp`'s expression form goes 47 → 41. Implementation:
`parseCond` currently calls `expect_ .lparen` after `if` and `when`; `parseFor` and
`parseWhile` do the same. Parse the condition with `withoutTrailing` until the branch or
`decreases` starts, keep accepting optional parentheses, and have `Print.lean` print the
paren-free form. Update `SPEC-v3` §1.1 and §9.7. Tests: positive for `if x < y {`, `for i in
0 until n {`, `while b > 0 decreases b`, `when x {`; a trailing-lambda condition written with
explicit parens; formatter round-trips; negative tests for missing condition or branch.

---

## 3. Make `when` the dispatch default; add binding patterns and `.Variant`

`when` is already exhaustive on enums and `Bool`, requires `else` on integers, rejects
duplicate and unreachable arms, uses lazy arms, smart-casts, and lowers to a switch. That
saves tokens elsewhere (no default branch, no forgotten variant). In stdlib, though, `if (`
is used 3,529 times and `when (` 37 times. Dispatch chains should use `when`; the missing
piece is pattern syntax.

**Example A: `jsonErrorKind`** (`lib/std/src/json/json.clvr:60`)

**Before — if-chain, 127 tokens**
```clever no-check
private fun jsonErrorKind(code: U64): JsonErrorKind {            // #1
  if (code == JE_EOF) { return JsonErrorKind.Eof }               // #1
  if (code == JE_UNEXPECTED) { return JsonErrorKind.Unexpected }  // #1
  if (code == JE_BAD_NUMBER) { return JsonErrorKind.BadNumber }   // #1
  if (code == JE_BAD_STRING) { return JsonErrorKind.BadString }   // #1
  if (code == JE_BAD_ESCAPE) { return JsonErrorKind.BadEscape }   // #1
  if (code == JE_TOO_DEEP) { return JsonErrorKind.TooDeep }       // #1
  JsonErrorKind.Trailing                                         // #1
}
```

**After — `when (code)`, valid today: 98 tokens (−29, 22.8%)**
```clever no-check
private fun jsonErrorKind(code: U64): JsonErrorKind = when (code) {  // #1
  JE_EOF -> JsonErrorKind.Eof                                       // #1
  JE_UNEXPECTED -> JsonErrorKind.Unexpected                         // #1
  JE_BAD_NUMBER -> JsonErrorKind.BadNumber                          // #1
  JE_BAD_STRING -> JsonErrorKind.BadString                          // #1
  JE_BAD_ESCAPE -> JsonErrorKind.BadEscape                          // #1
  JE_TOO_DEEP -> JsonErrorKind.TooDeep                              // #1
  else -> JsonErrorKind.Trailing                                    // #1
}
```

**After — paren-free `when` + `.Variant`, proposed: 78 tokens (−20 more; 127 → 78 total,
−49, 38.6%)**
```clever no-check
private fun jsonErrorKind(code: U64): JsonErrorKind = when code {  // #1, #2
  JE_EOF -> .Eof                                                  // #1, #2
  JE_UNEXPECTED -> .Unexpected                                    // #1, #2
  JE_BAD_NUMBER -> .BadNumber                                     // #1, #2
  JE_BAD_STRING -> .BadString                                     // #1, #2
  JE_BAD_ESCAPE -> .BadEscape                                     // #1, #2
  JE_TOO_DEEP -> .TooDeep                                         // #1, #2
  else -> .Trailing                                               // #1, #2
}
```

Notes:
- `#1` — Replace the early-return chain with exhaustive `when` arms. This is valid today
  (`when (code)`), uses `else` because `code` is an integer, and is 29 tokens shorter.
- `#2` — Drop the subject parentheses (#2 above) and use `.Variant` where the expected type
  fixes the enum: another 20 tokens. `.Variant` also shortens constructors:
  `Err(ParseErr.BadDigit(pos, b))` 9 → `Err(.BadDigit(pos, b))` 8; `Ok(ParseErr.Empty)` 5 →
  `Ok(.Empty)` 4.

**Example B: nested `Result`/`ParseErr` match** — **66 → 51 tokens (−15, 22.7%)**

**Before** (valid today)
```clever no-check
fun badByte(r: Result<U32, ParseErr>): U8 {               // #1
  when (r) {                                              // #1
    is Ok -> 0u8                                          // #2, #3
    is Err -> when (r.error) {                            // #2
      ParseErr.Empty -> 0u8                               // #2, #3
      is ParseErr.BadDigit -> r.error.byte                // #2
    }
  }
}
```

**After — proposed, 51 tokens**
```clever no-check
fun badByte(r: Result<U32, ParseErr>): U8 = when r {        // #1
  Ok(_) -> 0                                              // #2, #3
  Err(e) -> when e {                                      // #2
    Empty -> 0                                            // #2, #3
    BadDigit(_, byte) -> byte                             // #2
  }
}
```

Notes:
- `#1` — Expression body and paren-free `when` (valid today with `when (r)`).
- `#2` — Binding/destructuring patterns `Ok(_)`, `Err(e)`, `BadDigit(_, byte)`, `_` for an
  ignored payload, and unqualified variants resolved from the scrutinee type. These replace
  `is Ok` / `is Err` and repeated `r.value` / `r.error.byte` projections. Both `when`s stay
  exhaustive: `Result` has two variants, `ParseErr` has two.
- `#3` — `0` needs no suffix because the branch type is `U8`.

The same changes take `boundingArea` (`docs/book/02-language-tour.md`) from **74 → 62**
(−12, 16.2%) with `Circle(r)`, `Rect(w, h)`, unqualified `Dot` and per-arm bindings.

Why do it: exhaustiveness is already enforced, so the only remaining cost is notation.
Stdlib uses 37 `when (` against 3,529 `if (`; `jsonErrorKind` alone drops 29 tokens with
syntax that compiles today. Keep newline-separated arms; do not copy OCaml/F#'s `|`
separator, which adds a token per arm. Do not add guards as part of this: they add tokens
and are rare in the current tree.

Implementation: extend `WhenPat` in `Clever/Syntax/Parser.lean` with `Variant(bindings)` and
`_`; allow `.Variant` or unqualified names where the scrutinee or expected type fixes the
enum; keep `is Variant` accepted. The exhaustiveness check treats a variant with bindings as
covering that variant; unreachable-arm checks are unchanged. Smart casts still apply to names
not changed in the arm. The Lean model maps the new patterns to `match`; Flow lowering and
the switch path do not change. Tests: bindings on enums/`Option`/`Result`, nested matches,
`_`, constructor `.Variant`, duplicate-arm and missing-arm errors, and formatter round-trip.

---

## 4. Expression-first style and braceless single-statement branches

Braces cost two tokens. Expression bodies and single-expression branches already need none,
and the formatter preserves that; statement branches are wrapped in a one-statement block by
`parseBranch` and printed with braces by `Print.lean`. Single-line braced `if` statements
occur 2,031 times in stdlib: 4,062 tokens (1.1%).

**Example A: `clamp`** (`docs/book/01-quickstart.md`), **59 → 47 tokens (−12, 20.3%) —
valid today, style only**

**Before**
```clever no-check
export fun clamp(x: U64, lo: U64, hi: U64): U64 {   // #1
  if (lo > hi) { lo }                              // #1
  else if (x < lo) { lo }                          // #1
  else if (x > hi) { hi }                          // #1
  else { x }                                       // #1
}
```

**After**
```clever no-check
export fun clamp(x: U64, lo: U64, hi: U64): U64 =  // #1
  if (lo > hi) lo else if (x < lo) lo else if (x > hi) hi else x  // #1
```
`#1` — Use an expression body and single-expression branches. This has no semantic change;
`clampOrd` in the tour already uses this shape, and the formatter already prints
non-block expression branches without braces. The quickstart should follow it.

**Example B: braceless single-statement branch** — **65 → 63 tokens (−2, 3.1%)**

**Before**
```clever no-check
fun parseDigit(b: U8, pos: U32): Result<U32, ParseErr> {
  if (b < 48u8 || b > 57u8) { return Err(ParseErr.BadDigit(pos, b)) }  // #1
  Ok((b - 48u8).toU32())
}
```

**After — parser accepts today; formatter prints braces back**
```clever no-check
fun parseDigit(b: U8, pos: U32): Result<U32, ParseErr> {
  if (b < 48u8 || b > 57u8) return Err(ParseErr.BadDigit(pos, b))  // #1
  Ok((b - 48u8).toU32())
}
```
`#1` — Drop the braces around a single `return`. `parseBranch` already accepts this and
wraps it in a one-statement block; `Print.lean` prints every block with braces. A printer
change can print a one-statement block braceless in branch position for `return`, `break`,
`continue` and assignments. Keep braces around a nested `if` so `else` cannot bind to the
inner `if`. `findFirst`'s `if (xs[i] == target) { return i }` is **12 → 10** tokens the same
way.

Why do it: the expression form is free today and removes 12 tokens from every `clamp`-shaped
function; braceless statement branches save up to 4,062 tokens (1.1%) in stdlib. The parser
already accepts them, so the work is a printer/formatter rule plus docs style. Tests: add
formatter cases for `if (c) return x`, nested `if`/`else`, and expression branches; keep the
`if`/`when` arm semantics unchanged.

---

## 5. Omit annotations another declaration fixes

Signature annotations are 17.4k tokens (4.6%): 12.8k on parameters and 4.6k on returns.
Most of that is earned: stdlib functions are package-public by default and only 210 `fun`
lines are `private`; parameter types are the contract, ABI and proof interface. Do not infer
public parameter types: that would need search beyond Clever's local elaboration rule
(`SPEC-v3` §0 rule 4), weaken the interface, and grow the Lean model. Save only where another
declaration already fixes the type.

**Example A: trait impl inherits the signature — proposed, 54 → 49 tokens (−5, 9.3%)**

**Before**
```clever no-check
trait Scale {
  fun scale(&this, factor: U64): U64
}

impl Scale for Pair<U64> {
  fun scale(&this, factor: U64): U64 = this.first *% factor +% this.second *% factor  // #1
}
```

**After**
```clever no-check
trait Scale {
  fun scale(&this, factor: U64): U64
}

impl Scale for Pair<U64> {
  fun scale(&this, factor) = this.first *% factor +% this.second *% factor  // #1
}
```
`#1` — Take the parameter and return types from the trait method. Return-type inference for
expression-bodied non-recursive functions already exists (`getSig` in `Clever/Core/Elab.lean`
infers it; `tests/cases/calls.clvr` uses `fun lowBit(n: U32) = n & 1u32`). The impl signature
check (`Elab.lean:10671`) compares the elaborated impl method against the trait method, so the
`&this`-only `fun score(&this) = ...` form should elaborate; add a test to pin it. Copying
omitted **parameter** types from the trait signature is the new step. Keep `Secret` labels
checked as today.

**Example B: expression-body return inference — valid today**
```clever no-check
// before
private inline fun jsonIsWs(c: U8): Bool = c == 32u8 || c == 10u8 || c == 13u8 || c == 9u8  // #1
// after
private inline fun jsonIsWs(c: U8) = c == 32u8 || c == 10u8 || c == 13u8 || c == 9u8        // #1
```
`#1` — Drop `: Bool`; the expression body fixes the return type. **40 → 39** tokens (−1,
2.5%); `lowBit` is **17 → 15** (−2, 11.8%). 551 stdlib `fun` lines already omit a return
type, 1,411 still spell `):`.

Why do it: removes duplicated types only where the compiler already knows them. The stdlib
ceiling is small (26 `impl` blocks; most functions are public), while agent-written
application code, which is mostly private helpers, gains more. Do not extend this to public
function parameters.

---

## 6. `elif`

`else if` occurs 217 times in stdlib: 217 tokens (0.06%). `elif` is one token against two;
it is familiar from F# and Python and costs nothing to parse once `if` is being touched for
#2. OCaml does not have it, so it is not needed for parity.

**Before — 47 tokens**
```clever no-check
export fun clamp(x: U64, lo: U64, hi: U64): U64 =
  if (lo > hi) lo else if (x < lo) lo else if (x > hi) hi else x  // #1
```

**After — 45 tokens (−2, 4.3%)**
```clever no-check
export fun clamp(x: U64, lo: U64, hi: U64): U64 =
  if (lo > hi) lo elif (x < lo) lo elif (x > hi) hi else x  // #1
```
`#1` — Replace each `else if` with `elif` (two tokens to one).

Why do it: tiny win; do it only while changing the `if` parser for #2, and keep `else if`
accepted. Update the lexer, parser, printer and `SPEC-v3`; add formatter cases.

---

## 7. `val` default on record fields

`data` fields are value-immutable, yet `parseField` requires `val` or `var` on every one:
100 field `val`s in stdlib, 100 tokens (0.03%). Make `val` the default and keep `var` as the
marked case if mutable fields exist.

**Before — 14 tokens**
```clever no-check
data Point(val x: I32, val y: I32)  // #1
```

**After — 12 tokens (−2, 14.3%)**
```clever no-check
data Point(x: I32, y: I32)  // #1
```
`#1` — Omit the default `val`.

Enum payload fields likewise, **29 → 26** (−3, 10.3%):
```clever no-check
// before
enum Shape {
  Dot,
  Circle(val radius: U32),      // #1
  Rect(val w: U32, val h: U32)  // #1
}
// after
enum Shape {
  Dot,
  Circle(radius: U32),          // #1
  Rect(w: U32, h: U32)          // #1
}
```

Why do it: clarity and consistency with OCaml/F# record syntax, not token count. Keep `val`
accepted for source compatibility and print without it; keep `var` exactly as today.
Implementation: `parseField` (`Parser.lean`) makes the leading `val` optional, `Print.lean`
omits it, `SPEC-v3` §1.2 and the book examples update.

---

## 8. Law tactic shorthand (`proof by bv` → `by bv`)

Laws are specifications; keep their binder types and claims explicit. The only expendable
part is the repeated word `proof`.

**Before — 50 tokens**
```clever no-check
law clamp_in_bounds(x: U64, lo: U64, hi: U64):
  lo > hi || (clamp(x, lo, hi) >= lo && clamp(x, lo, hi) <= hi)
  proof by bv  // #1
```

**After — 49 tokens (−1, 2.0%)**
```clever no-check
law clamp_in_bounds(x: U64, lo: U64, hi: U64):
  lo > hi || (clamp(x, lo, hi) >= lo && clamp(x, lo, hi) <= hi)
  by bv  // #1
```
`#1` — `proof by bv` is three tokens, `by bv` two. There are 44 `proof by bv` clauses in
stdlib (155 laws), so the total win is 44 tokens (0.01%).

Do **not** infer law binder types to save more. `law clamp_in_bounds(x, lo, hi)` is 50 → 41
(−9, 18%) on this example, but hidden quantifier types make specs harder to review and feed
vacuity/type diagnostics (`clever laws --vacuity`). The real proof token cost is inside
`proof by lean:` tactic bodies, not these keywords. Make `by bv` accepted only if the proof
clause grammar is already being changed; otherwise skip this item.

---

## Not token savers

- **`|>` piping.** A method chain is 19 tokens (`xs.filter { it > 0 }.map { it * 2 }.len`)
  against 22 for the same pipeline with `|>`, and 31 for F# with `Seq.`/`fun`/parentheses.
  Dot is already one token; extension functions, methods and trailing lambdas cover the use
  case. F#'s `|>` is a first-class function taking a function; Clever's function values are
  second-class templates, so it cannot be a library operator and would be compiler sugar
  only. Stdlib functions are data-first. Skip.
- **F# computation expressions (`result { let! ... }`) and `Result.bind |> ...`.** The body
  of `parsePair` is 29 tokens with Clever's `?`, 29 with F# `let!`, 33 with OCaml `let*` and
  29 with Rust `?`. With explicit result types the full function is 50 (Clever), 54 (F#
  typed), 52 (OCaml typed), 52 (Rust); F# reaches 43 only by dropping the type contract.
  Computation expressions add builder syntax, desugaring and a proof path for no body-token
  gain. Clever's `?` compiles to a branch and an early return, with no closure.
  A real gap is template callbacks: lambdas may not `return`, `break` or use `?` out of the
  enclosing function (`SPEC-v3` §3.5 line 2237). The builtin Result/Option methods are
  `isOk`, `isErr`, `ok()`, `unwrapOr` and `isSome`, `isNull`, `unwrapOr`
  (`Clever/Core/Elab.lean:2378,9015`). `SPEC-v3` §1.2 also lists `mapErr { }`, but no builtin
  dispatch or prelude `.clvr` implements it. Adding `map`, `mapErr` and `andThen` template
  methods is a capability fix for callbacks, not a token saving.
- **Indentation-only layout.** Braces total 11,182 tokens (3.0%); removing them buys at most
  about 3% and adds grammar ambiguity and copy/paste fragility. F# itself allows braces.
- **Currying and juxtaposition application (`f x y`).** Commas are 21,373 tokens (5.6%) and
  call parentheses sit inside the 5.0% paren total, so this is the biggest tempting jackpot.
  It conflicts with the C ABI and FFI exports, second-class borrows and function templates,
  and proof lowering. Reject.
- **Global or public parameter inference.** Parameters are about 12.8k tokens (3.4%), but
  inferring public parameter types violates local elaboration (`SPEC-v3` §0 rule 4), weakens
  interfaces and complicates the Lean model. Only #5's impl/private cases apply.
- **Comments and names.** Comments add about 52.7k tokens (12.2% of raw) and identifiers are
  117.6k (31.1% of code): both are larger pools than any single syntax change. A doc-comment
  policy or summary tool is the bigger lever if total agent context is the target. This note
  stays scoped to syntax.

## Suggested order

1. #1 suffix lint/fix and stdlib sweep (largest, no semantic change).
2. #2 paren-free control heads (with #6 `elif` if touching the same grammar).
3. #3 use `when` for dispatch today (valid syntax), then add binding patterns and
   `.Variant`.
4. #4 expression-first style now (valid today); braceless statement branches in the printer.
5. #5 trait-impl signature inheritance and inferred expression-body returns; never public
   parameters.
6. #7 field `val` default; #8 `by bv` only as an optional cleanup; skip law binder inference.

The first four account for about 9–12% of stdlib code tokens, with larger gains in
ADT/Result-heavy agent-written code from #3 and #5. Judge changes by accept-first-try and
retry tokens as well as final source length: inference that makes an agent guess a type can
cost more than it saves.

## Appendix: measurement

The stdlib figures were produced at commit
`3193573c5afe3aeb70f06a87a6e5a3a2288534d5` with `tiktoken` 0.x (`o200k_base`) on the sorted
`lib/std/src/**/*.clvr` files. Comments were stripped for the code-only figures; the snippet
counts use the exact snippet text without `// #N` markers. Re-run with:

```python
# pip install tiktoken
import pathlib, re, collections, tiktoken

enc = tiktoken.get_encoding("o200k_base")
tok = lambda s: len(enc.encode(s))

def strip_comments(src):
    out, i, n = [], 0, len(src)
    while i < n:
        c = src[i]
        if c == "/" and i + 1 < n and src[i + 1] == "/":
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif c == "/" and i + 1 < n and src[i + 1] == "*":
            j = src.find("*/", i + 2)
            j = n if j < 0 else j + 2
            out.append("\n" * src.count("\n", i, j))
            i = j
        elif c == '"':
            j = i + 1
            while j < n:
                if src[j] == "\\":
                    j += 2
                    continue
                if src[j] == '"':
                    j += 1
                    break
                j += 1
            out.append(src[i:j])
            i = j
        else:
            out.append(c)
            i += 1
    return "".join(out)

files = sorted(pathlib.Path("lib/std/src").rglob("*.clvr"))
raw = "\n".join(p.read_text() for p in files)
code = strip_comments(raw)
print("files", len(files), "lines", raw.count("\n"), "raw", tok(raw), "code", tok(code))

lit = re.compile(r"(?<![\w.])(0x[0-9a-fA-F_]+|\d[\d_]*)([uif](?:8|16|32|64|128))?\b")
suf = [m for m in lit.finditer(code) if m.group(2)]
print("suffixed literals", len(suf),
      "suffix tokens", sum(tok(m.group(0)) - tok(m.group(1)) for m in suf))

for label, pat in [
    ("control heads", r"\b(?:if|while|for|when)\s*\("),
    ("if (", r"\bif\s*\("),
    ("while (", r"\bwhile\s*\("),
    ("for (", r"\bfor\s*\("),
    ("when (", r"\bwhen\s*\("),
    ("else if", r"\belse\s+if\b"),
    ("decreases (", r"\bdecreases\s*\("),
    ("invariant (", r"\binvariant\s*\("),
    ("is Variant", r"\bis\s+[A-Z][A-Za-z0-9_.]*"),
    ("law", r"\blaw\s+[A-Za-z_]"),
    ("proof by bv", r"\bproof\s+by\s+bv\b"),
]:
    print(f"{label:14s}", len(re.findall(pat, code)))
```

The remaining figures come from tokenising the same `code` stream (identifiers and
punctuation classes by decoded token text) and from counting the relevant source patterns
(`private fun` lines, `impl` blocks, data/enum fields, single-line braced `if` statements).
BPE counts depend on the tokenizer; relative comparisons hold for `cl100k_base` as well.
