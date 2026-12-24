import Clever.Gpu.IR
import Clever.Core.Types
import Clever.Prim

/-!
# Clever.Core.Core — typed Core IR

Produced by `Elab.elabProgram`, checked by `Ownership.checkProgram`, consumed by
`Flow.Lower.lowerProgram` and `Backend.LeanModel.emitLeanModel`.

## Invariants Elab guarantees (later passes may rely on them)
1. **Every `Expr` carries its type** (first constructor argument, read with `Expr.ty`).
2. **Names are resolved.** `var` refers to a parameter, a `let`, or a `for` variable of the
   enclosing function; `const` to a top-level constant; `call` to a `Func`; record names to a
   `DataDef`. Inside one function, **every binder name is unique** (Elab alpha-renames shadowed
   bindings), so later passes need no scope handling. Names may contain characters that are not
   valid identifiers in C/wasm/Lean (Elab uses `x'1` for renamed binders); backends mangle.
3. **Operands are well typed.** Binary arithmetic/bitwise/comparison operands have the same
   type (`uint w`, or `bool` for `eq`/`ne`/`and`/`or`/`band`/`bor`/`bxor`). Shift and rotate
   amounts have the **same type as the shifted value** (Elab zero-extends narrower amounts and
   types integer literals from context; a wider amount is a type error).
4. **No implicit conversions remain.** Every width change is an explicit `cast`.
5. **Literals are in range** for their type.
6. **Desugaring done by Elab:**
   * `when { c1 -> e1 … else -> e }` ⇒ nested `ite`.
   * `-e` ⇒ `binary (subChecked) (lit 0) e` (traps unless `e = 0`; v0 integers are unsigned).
     On a signed `e` it is `binary ssubChecked (lit 0) e` (traps iff `e = MIN`, SPEC-v2 §2.1),
     and `-` applied to an integer literal of a signed type is folded into the literal.
   * Compound assignment `x op= e` ⇒ `assign x (binary op x e)` (the place is a variable or an
     index whose index expression Elab first binds to a temporary if it has effects).
   * `r.copy(f = v)` ⇒ `block [let tmp = r] (record R [tmp.f1, v, …])`.
   * Record construction with named arguments ⇒ fields in **declaration order**; if the source
     order differs, Elab first binds the arguments to temporaries in source order, so
     evaluation stays strictly left-to-right.
   * `if` without `else` (statement form) ⇒ `ite unit c t (block unit [] unit)`.
   * `Stmt.brk` (SPEC-v2 §5) never falls through: like `Stmt.ret` it ends a block, and a
     non-`Unit` block or branch ending in it gets an `unreachable` tail (invariant 8).
   * Expression-bodied functions `fun f(..): T = e` ⇒ `body = some e`.
7. **Check elision.** Every runtime check has exactly one representation, and Elab is the
   only pass that decides to drop one in Core. Flow optimizations may subsequently prove
   explicit guard branches unreachable; they must preserve every reachable trap. A trapping op (`BinOp.canTrap`) or an
   `index`/`Place.index` with `checked = true` traps at runtime on failure. Elab may replace a
   trapping op by its non-trapping form `BinOp.elide op` (`addChecked ↦ addWrap`,
   `subChecked ↦ subWrap`, `mulChecked ↦ mulWrap`, `udivChecked ↦ udivNZ`,
   `uremChecked ↦ uremNZ`, `shlChecked ↦ shlInRange`, `lshrChecked ↦ lshrInRange`), or set
   `checked = false`, **only** when it has proved the check cannot fail (v0: constant operands,
   a nonzero literal divisor, a literal shift amount `< w`, literal indices `< length`, `for`
   variables whose constant bounds fit). Lower never re-derives elision: it emits a check for
   every trapping op / `checked = true` node and none for the others. The Lean model treats
   both forms identically (the proved precondition makes them equal).
8. **Divergence.** `Expr.unreachable ty` marks a point Elab has proved control never reaches
   (every path before it executed `Stmt.ret`, or `Stmt.brk` inside a loop, SPEC-v2 §5). A
   loop statement itself diverges only when its header does (a `break` leaves only its loop).
   Elab uses it (a) as the tail of a block whose
   every path returns, when the block must have a non-`unit` type `ty` (e.g. a function body
   `{ if (c) { return 1 } else { return 2 } }` ⇒ `block U64 [ite … ] (unreachable U64)`), and
   (b) as the tail of a diverging `ite` branch, so both branches have type `ty`
   (`if (c) { return 0 } else { 5 }` ⇒ `ite U64 c (block U64 [ret 0] (unreachable U64)) (lit 5)`).
   It never appears where control can reach it. Lower emits `trap .unreachable`; the Lean
   model treats it as dead code (any value of `ty`, e.g. `default`).
9. **Borrow arguments.** Call sites borrow implicitly (the surface has no `&e`). For a `ref`
   parameter Elab emits `CallArg.ref p` when the argument is a place (a variable, an index /
   field of one, or a top-level `const` via `Place.const`), and `CallArg.refTemp e` otherwise.
   For a `refMut` parameter the argument must be a place whose root is a `var` local or a
   `&mut` parameter (`CallArg.refMut p`). No argument hoisting is needed: every argument kind
   is evaluated in its own position (see Evaluation order).

## v1 additions (SPEC-v1 §3–§6)
10. **Slices.** A slice is a borrow `(ptr, len)`; it exists only as a *place*: a `Place.var`
    of type `Ty.slice e` (a slice parameter) or a `Place.sub`. An array place is accepted
    wherever a slice place is expected (its length is the constant `N`); Core has no
    conversion node for that. A slice place appears only as a `CallArg.ref` / `refMut`
    (for a parameter of type `slice e`, or of type `array e n` when the place is a `sub`
    typed `array e n`), under `Expr.sliceOp`, as the base of `Place.index` / `Place.sub`, or
    as a chunk-loop source. Reading an element is `Expr.ofPlace t (Place.index ..)`.
11. **Tuples.** `Ty.tuple` is the type of `Expr.tuple`, of a call or primitive with several
    results, and of an `ite` / `block` whose results are such expressions. A tuple-typed
    expression occurs only as the initializer of `Stmt.letTuple`, the operand of `Stmt.ret`
    or the result of a function body.
12. **Contracts.** `Func.requires` are checked at every call, in order, before the body
    (`trap contract`); `Func.ensures` are laws and have no run-time effect. Their clauses
    are expressions over the parameters; in an `ensures` clause a `&mut` parameter is its
    value at exit, `old.p` (a variable named so) its value at entry, and `result` /
    `result.k` the returned value or its `k`-th component.
13. **Chunk loops** bind each chunk as a variable of type `array e n` with the borrow mode
    of `ChunkBind` (like a `ref` / `refMut` parameter).

## v2 additions (SPEC-v2 §4)
14. **Range views of one root.** A call (or `copyFrom`) that borrows two range views of one
    root (`Place.rangeRoot?`), at least one `&mut`, is elaborated as a `block` that binds
    every argument operand to a `val` in source order, runs each bounds check as a probe
    (`sliceOp .len` of the place with that check on), then one `sliceOp .disjoint` per such
    pair in argument order, and ends in the call itself, whose places have every check off.
    The ownership checker accepts the shared root only in that shape.

15. **Record slices.** `slice (record R)` for a plain record `R` (v2 §4.3: integer, array
    and plain-record fields only, and no padding in its layout, so the layout is the packed
    little-endian one). Such a slice is a parameter or a `Place.records` view. Element `i`
    is `Place.index (record R) .. base i true`; a whole record is read with
    `Expr.ofPlace (record R) ..`, a field with `Expr.ofPlace` of a `Place.field` of it, and
    fields of an element of a `&mut` record slice may be assigned (the one exception to
    record fields being immutable).

## Evaluation order
Strict, left to right: operands of `binary` (except `and`/`or`, which short-circuit), call
arguments, array/record literal elements, then the operation itself. `index` evaluates the
array, then the index, then checks bounds.

**Places** are evaluated root first, then outward: for `a[i][j]` the root is resolved, then
`i` is evaluated and (if checked) bounds-checked, then `j` is evaluated and bounds-checked.
`Place.field` and `Place.var` / `Place.const` evaluate nothing.

**`Stmt.assign place value`**: (1) evaluate the place (its index expressions and bounds checks,
as above), (2) evaluate `value`, (3) store. So in `a[i] = e`, an out-of-bounds `i` traps
before `e` is evaluated, and `outOfBounds` is reported even if `e` would overflow.

**Call arguments**, each fully in its position, left to right: `val e` evaluates `e`;
`ref p` / `refMut p` evaluate the place `p` (index expressions + bounds checks) at that
position; `refTemp e` evaluates `e` at that position into a fresh caller-owned temporary.
After all arguments, the call happens.
-/

namespace Clever.Core

open Clever (Pos)

/-- How a parameter (and the matching call argument) is passed.
* `own` — by value; aggregates are copied.
* `ref` — `&T`: read-only borrow, passed by pointer.
* `refMut` — `&mut T`: exclusive borrow, passed by pointer; writes are visible to the caller. -/
inductive BorrowMode where
  | own | ref | refMut
  deriving Repr, BEq, Inhabited, DecidableEq

def BorrowMode.toString : BorrowMode → String
  | .own => "" | .ref => "&" | .refMut => "&mut "

/-- Binary operators. All integer ops are on unsigned values of one width `w`. -/
inductive BinOp where
  /-- `+ - *`: trap (`overflow`) if the exact result is ≥ 2^w (or < 0 for `sub`). -/
  | addChecked | subChecked | mulChecked
  /-- `+% -% *%`: result modulo 2^w. -/
  | addWrap | subWrap | mulWrap
  /-- `/ %`: unsigned; trap (`divByZero`) if the divisor is 0. -/
  | udivChecked | uremChecked
  /-- `/ %` whose divisor Elab proved nonzero (invariant 7); never trap, no check emitted.
  Not surface syntax. -/
  | udivNZ | uremNZ
  /-- `& | ^`: bitwise on `uint w`, or logical (non-short-circuit) on `bool`. -/
  | band | bor | bxor
  /-- `<< >>` (logical right shift): trap (`badShift`) if the amount ≥ w. -/
  | shlChecked | lshrChecked
  /-- `<< >>` whose amount Elab proved `< w` (invariant 7); never trap, no check emitted.
  Not surface syntax. -/
  | shlInRange | lshrInRange
  /-- Comparisons, result `bool`. `eq`/`ne` also on `bool`. Ordering is unsigned. -/
  | eq | ne | ult | ule | ugt | uge
  /-- `&& ||` on `bool`, short-circuit. -/
  | and | or
  /-- Signed (SPEC-v2 §2.1), on `sint w` operands. `+ - *`: trap (`overflow`) iff the exact
  result is outside `[-2^(w-1), 2^(w-1))` (the wrapping forms are the unsigned ones, which
  agree bit for bit). `/ %`: truncating; trap `divByZero` iff the divisor is 0, else
  `overflow` iff `MIN / -1`. `>>`: arithmetic; trap `badShift` iff the amount ≥ w
  (`ashrInRange`: Elab proved it `< w`). Comparisons: signed order. (`<<`, `& | ^`, `== !=`
  and the wrapping ops are shared with the unsigned types.) -/
  | saddChecked | ssubChecked | smulChecked
  | sdivChecked | sremChecked
  | ashrChecked | ashrInRange
  | slt | sle | sgt | sge
  deriving Repr, BEq, Inhabited, DecidableEq

namespace BinOp

def isComparison : BinOp → Bool
  | .eq | .ne | .ult | .ule | .ugt | .uge => true
  | .slt | .sle | .sgt | .sge => true
  | _ => false

/-- Ops that can trap at runtime. -/
def canTrap : BinOp → Bool
  | .addChecked | .subChecked | .mulChecked | .udivChecked | .uremChecked
  | .shlChecked | .lshrChecked => true
  | .saddChecked | .ssubChecked | .smulChecked | .sdivChecked | .sremChecked
  | .ashrChecked => true
  | _ => false

/-- The signed op for an unsigned surface op (`addChecked ↦ saddChecked`, `ult ↦ slt`,
`lshrChecked ↦ ashrChecked`, ...); identity on sign-agnostic ops (`+% & << ==`). -/
def toSigned : BinOp → BinOp
  | .addChecked => .saddChecked | .subChecked => .ssubChecked | .mulChecked => .smulChecked
  | .udivChecked => .sdivChecked | .uremChecked => .sremChecked
  | .lshrChecked => .ashrChecked | .lshrInRange => .ashrInRange
  | .ult => .slt | .ule => .sle | .ugt => .sgt | .uge => .sge
  | op => op

def isShortCircuit : BinOp → Bool
  | .and | .or => true
  | _ => false

/-- The non-trapping form Elab may substitute once it has proved the check cannot fail
(invariant 7). Identity on ops that cannot trap. -/
def elide : BinOp → BinOp
  | .addChecked => .addWrap | .subChecked => .subWrap | .mulChecked => .mulWrap
  | .udivChecked => .udivNZ | .uremChecked => .uremNZ
  | .shlChecked => .shlInRange | .lshrChecked => .lshrInRange
  | .saddChecked => .addWrap | .ssubChecked => .subWrap | .smulChecked => .mulWrap
  | .ashrChecked => .ashrInRange
  | op => op

/-- Surface spelling. -/
def toString : BinOp → String
  | .addChecked => "+" | .subChecked => "-" | .mulChecked => "*"
  | .addWrap => "+%" | .subWrap => "-%" | .mulWrap => "*%"
  | .udivChecked => "/" | .uremChecked => "%"
  | .udivNZ => "/" | .uremNZ => "%"
  | .band => "&" | .bor => "|" | .bxor => "^"
  | .shlChecked => "<<" | .lshrChecked => ">>"
  | .shlInRange => "<<" | .lshrInRange => ">>"
  | .eq => "==" | .ne => "!=" | .ult => "<" | .ule => "<=" | .ugt => ">" | .uge => ">="
  | .and => "&&" | .or => "||"
  | .saddChecked => "+" | .ssubChecked => "-" | .smulChecked => "*"
  | .sdivChecked => "/" | .sremChecked => "%"
  | .ashrChecked | .ashrInRange => ">>"
  | .slt => "<" | .sle => "<=" | .sgt => ">" | .sge => ">="

end BinOp

/-- Unary operators (negation is desugared, see invariant 6). -/
inductive UnOp where
  /-- `~x` bitwise complement on `uint w`. -/
  | bnot
  /-- `!b` on `bool`. -/
  | not
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Explicit conversions. The result type is the `Expr.cast` node's type. -/
inductive CastKind where
  /-- `x.toUN()` with N ≥ width(x): zero extension (N = width is the identity). -/
  | zext
  /-- `x.truncUN()` with N ≤ width(x): keep the low N bits. -/
  | trunc
  /-- `b.toUN()` for `b : Bool`: `false ↦ 0`, `true ↦ 1`. -/
  | boolToUInt
  /-- `x.toIN()` for a signed `x` of width ≤ N: sign extension (SPEC-v2 §2.1). (An unsigned
  `x` converted to a wider signed type is a `zext`; `truncT` between equal widths is a
  `trunc` that keeps every bit, i.e. reinterprets.) -/
  | sext
  /-- `x.checkedT()`: the same number in the node's type; traps `overflow` iff it does not
  fit. Source and target may each be signed or unsigned, of any width. -/
  | checked
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Built-in operations with fixed semantics (never trap). For width `w`:
* `mulHi a b : uint w` — high `w` bits of the exact `2w`-bit product. Elab accepts
  `w ∈ {8, 16, 32, 64}` (the v0 surface types it at `w = 64`) and **rejects `U128`**, so Flow
  never needs a 256-bit product.
* `mulWide a b : uint (2w)` — the exact product (`w ∈ {8, 16, 32, 64}`).
* `rotl x k`, `rotr x k : uint w` — rotation by `k mod w` (no trap). -/
inductive Intrinsic where
  | mulHi | mulWide | rotl | rotr
  /-- Signed (SPEC-v2 §2.1): `smulHi a b : sint w` (`w ≤ 64`) the high half and
  `smulWide a b : sint (2w)` (`w ≤ 64`) the whole of the exact signed product; `uabs x :
  uint w` for `x : sint w` is `|x|` (`uabs(MIN) = 2^(w-1)`). Surface names `mulHi`,
  `mulWide`, `uabs`. -/
  | smulHi | smulWide | uabs
  deriving Repr, BEq, Inhabited, DecidableEq

def Intrinsic.name : Intrinsic → String
  | .mulHi => "mulHi" | .mulWide => "mulWide" | .rotl => "rotl" | .rotr => "rotr"
  | .smulHi => "mulHi" | .smulWide => "mulWide" | .uabs => "uabs"

def Intrinsic.ofName? : String → Option Intrinsic
  | "mulHi" => some .mulHi | "mulWide" => some .mulWide
  | "rotl" => some .rotl | "rotr" => some .rotr
  | "uabs" => some .uabs
  | _ => none

/-- The operations of `Atomic<T>` (SPEC-v3 §10.12), each one atomic step. -/
inductive AtomicOp where
  | load | swap | add | sub | and | or | cas
  deriving Repr, BEq, Inhabited

/-- Operations on slice places (v1 §3). `places` and `args` of `Expr.sliceOp` are listed
per constructor; `off` is a `U64` offset. All traps are `outOfBounds`, and happen after the
places and arguments are evaluated, left to right (places first). -/
inductive SliceOp where
  /-- `p.len : U64`. Places `[p]`. Never traps. -/
  | len
  /-- `b.loadLe<w>(off)` / `loadBe`: places `[b]` (a byte place), args `[off]`.
  Traps iff `off > b.len || w/8 > b.len - off`. -/
  | load (w : Width) (bigEndian : Bool)
  /-- `b.storeLe<w>(off, v)` / `storeBe`: places `[b]`, args `[off, v]`. Same trap. -/
  | store (w : Width) (bigEndian : Bool)
  /-- `dst.copyFrom(src)`: places `[dst, src]`. Traps iff the lengths differ. -/
  | copyFrom
  /-- `dst.fill(v)`: places `[dst]`, args `[v]`. Never traps. -/
  | fill
  /-- `Vec<T,N>.loadLe(b, off)` / `loadBe` (`elems = false`: `b` is a byte place and `off`
  a byte offset; each lane little/big-endian) and `Vec<T,N>.load(s, i)` (`elems = true`:
  `s` has elements of the lane type, `i` counts elements). Places `[b]`, args `[off]`.
  Traps iff `off > len || need > len - off`, where `need` is `N * bytes(T)` bytes or `N`
  elements (v1 §7.3). -/
  | vload (lane : Width) (n : Nat) (bigEndian : Bool) (elems : Bool)
  /-- `v.storeLe(b, off)` / `storeBe` / `v.store(s, i)`: places `[b]`, args `[v, off]`.
  The vector is evaluated first, then the place and the offset; same trap as `vload`. -/
  | vstore (lane : Width) (n : Nat) (bigEndian : Bool) (elems : Bool)
  /-- The overlap check of two range views of one root (v2 §4.2): places `[v1, v2]` (the two
  views, for the ownership checker; never evaluated), args `[a1, n1, a2, n2]`: the start and
  length of each view in elements of the root (`U64`, pure). Traps `overlapping borrows`
  unless `n1 = 0 ∨ n2 = 0 ∨ a1 + n1 ≤ a2 ∨ a2 + n2 ≤ a1`; the sums cannot overflow, because
  each view's bounds check precedes it. Elab inserts it right before a call (or `copyFrom`)
  that borrows both views; `checked = false` when it was proved never to fire. -/
  | disjoint
  -- The `Buf<T>` operations of SPEC-v3 §2.2 (owner `bytes`). A `Buf` place is a variable
  -- of type `buf e` (a local, or a `&`/`&mut Buf<T>` parameter); it is also a slice place
  -- of its elements (`Place.index`, `sub`, the slice operations above, slice arguments).
  -- The result type of the constructors and of `bufShare` / `bufOfSlice` is `buf e`; the
  -- others are `unit`. Arguments are evaluated first, then the buffer's handle is read; an
  -- operation that writes makes the buffer unique first (copy-on-write) and may grow it
  -- (§2.4).
  /-- `Buf<T>()`, `Bytes()`: places `[]`, args `[]`. Allocates nothing (§2.4). -/
  | bufNew
  /-- `Buf<T>.withCapacity(n)`: args `[n : U64]`; allocates exactly `n` elements. -/
  | bufWithCap
  /-- `Bytes.zeros(n)` (and `Buf<T>.zeros(n)`): args `[n : U64]`; `n` zero elements, capacity
  exactly `n`. -/
  | bufZeros
  /-- `b"text"` / `x"0a0b"`: an immortal static `Bytes` (§2.3), the bytes as numbers. -/
  | bufLit (bytes : List Nat)
  /-- `b.share()`: places `[b]`; a second reference (rc + 1). -/
  | bufShare
  /-- `b.push(v)`: places `[b]`, args `[v]`. -/
  | bufPush
  /-- `b.pushLe<w>(v)` / `pushBe<w>` (bytes only): places `[b]`, args `[v : uint w]`. -/
  | bufPushInt (w : Width) (bigEndian : Bool)
  /-- `b.append(s)`: places `[b, s]`, `s` a slice place of the element type with another
  root. -/
  | bufAppend
  /-- `b.resize(n, fill)`: places `[b]`, args `[n : U64, fill]`. -/
  | bufResize
  /-- `b.resizeUninit(n, fill)` (unsafe code only, SPEC-v3 §11.4): `resize` in the reference
  semantics (the interpreter, the Lean model, the kernel); compiled code (the optimized
  pipeline: C, wasm, JS) leaves the slots it adds unfilled when the elements hold no heap
  values, so their contents are unspecified until written. Elements holding heap values
  are always filled (a slot is dropped with the buffer, so it must hold a value). -/
  | bufResizeUninit
  /-- `b.truncate(n)` (`b.clear()` is `truncate(0)`): places `[b]`, args `[n : U64]`; the
  length becomes `min(n, len)`. -/
  | bufTruncate
  /-- `b.swap(i, j)`: places `[b]`, args `[i, j : U64]`; makes `b` unique (copy-on-write),
  traps `outOfBounds` unless `i < len` and then unless `j < len`, and exchanges elements
  `i` and `j`. The elements move: no reference count changes (SPEC-v3 §2.13), so permuting
  a `Buf` of heap values (sorting it) costs no refcount traffic. With places `[a, b]` (two
  different roots, `a.swapWith(i, b, j)`): `i < a.len` then `j < b.len` checked, both made
  unique, and `a[i]` exchanged with `b[j]`. -/
  | bufSwap
  /-- `s.toBuf()`: places `[s]`, a slice or array place; a new `Buf` with a copy of its
  elements (capacity exactly the length). -/
  | bufOfSlice
  /-- `isPlain<T>()` (SPEC-v3 §3.2): does a value of type `ty` hold no heap value
  (`!RecordEnv.holdsHeap ty`: no `Buf`, `String`, `Map`, heap record or heap enum inside), so
  that copying it is a plain copy of its bytes? No places, no arguments, never traps, pure.
  It exists only in generic bodies: Mono replaces it by the literal at each instance
  (`Mono.resolvePlain`), so nothing after Mono sees it; the Lean model's generic definition
  reads the type's `ElemPlain` instance. -/
  | plainTy (ty : Ty)
  /-- `isWord<T>()` (SPEC-v3 §3.2): is a value of type `ty` one machine word: a `Bool`, an
  integer of at most 64 bits, a float or a `RawPtr`? No places, no arguments, never traps,
  pure. As `plainTy`, it exists only in generic bodies: Mono replaces it by the literal at
  each instance (`Mono.resolvePlain`), and the Lean model's generic definition reads the
  type's `ElemWord` instance. -/
  | wordTy (ty : Ty)
  -- The operations of unsafe code on `RawPtr` (SPEC-v3 §11.4, U1). Places `[perm]`: the
  -- permission token the operation needs (a ghost borrow, for the ownership checks; never
  -- evaluated), or `[]`. Nothing is checked at run time: an access outside a live block is
  -- undefined (an interpreter error, not a trap).
  /-- `alloc(n)`: args `[n : U64]`; a fresh zeroed heap block of `n` bytes (`halloc`), its
  address. Traps `out of memory` as `halloc` does. -/
  | rawAlloc
  /-- `free(p, perm)`: args `[p]`; releases the block `p` (`hfree`). -/
  | rawFree
  /-- `load<T>(p, off, perm)`: places `[perm]`, args `[p, off : U64]`; the `T` (`uint w` or
  `sint w`, `w ≤ 64`, or `RawPtr`) at `p + off`, little-endian. -/
  | rawLoad
  /-- `store<T>(p, off, v, perm)`: places `[perm]`, args `[p, off, v]`. -/
  | rawStore
  /-- `p.offset(k)`: args `[p, k : U64]`; the address `p + k`. Pure. -/
  | rawOffset
  /-- An operation of `Atomic<T>` (SPEC-v3 §10.12) on element 0 of the `Buf` place `[cell]`
  (an atomic's cell, never shared), one atomic step: `load` args `[]`; `swap`, `add`, `sub`,
  `and`, `or` args `[v]`, the old value; `cas` args `[expected, new]`, whether it stored.
  Not a write of the place (the cell is changed through `&`), but never pure. -/
  | atomic (op : AtomicOp)
  /-- `arena { body }` (SPEC-v3 §2.6): places `[]`, args `[body]`, the type the body's (heap
  free, checked by `Clever/Core/Arenas.lean`). Lower opens an arena (`Inst.arenaEnter`), runs
  the body as a scope of its own (its drops, then `Inst.arenaExit`, also on every `return` or
  `break` that leaves it), and closes it; everywhere else the body is just evaluated. -/
  | arena
  deriving Repr, BEq, Inhabited

/-- Does the operation write its first place? -/
def SliceOp.writes : SliceOp → Bool
  | .store .. | .copyFrom | .fill | .vstore .. => true
  | .bufPush | .bufPushInt .. | .bufAppend | .bufResize | .bufResizeUninit | .bufTruncate
  | .bufSwap => true
  -- not a write of the place, but never pure: memory changes, or a new block each time
  | .rawAlloc | .rawFree | .rawStore => true
  | _ => false

/-- An operation of unsafe code (SPEC-v3 §11.4)? -/
def SliceOp.isRaw : SliceOp → Bool
  | .rawAlloc | .rawFree | .rawLoad | .rawStore | .rawOffset => true
  | _ => false

/-- An operation of `Atomic<T>` (SPEC-v3 §10.12)? -/
def SliceOp.isAtomic : SliceOp → Bool
  | .atomic _ => true
  | _ => false

/-- A `Buf` operation (SPEC-v3 §2.2)? -/
def SliceOp.isBuf : SliceOp → Bool
  | .bufNew | .bufWithCap | .bufZeros | .bufLit _ | .bufShare | .bufPush | .bufPushInt ..
  | .bufAppend | .bufResize | .bufResizeUninit | .bufTruncate | .bufSwap | .bufOfSlice => true
  | _ => false

/-- Does the operation allocate heap memory (or may it, when it grows)? -/
def SliceOp.allocates : SliceOp → Bool
  | .bufWithCap | .bufZeros | .bufPush | .bufPushInt .. | .bufAppend | .bufResize
  | .bufResizeUninit | .bufTruncate | .bufSwap | .bufOfSlice | .rawAlloc => true
  -- opening an arena takes memory of its own (its first chunk)
  | .arena => true
  | _ => false

mutual
/-- Typed expressions. The first argument of every constructor is the expression's type. -/
inductive Expr where
  /-- Integer literal: `ty = uint w`, `value < 2^w`. -/
  | lit (ty : Ty) (value : Nat)
  /-- `true` / `false` (`ty = bool`). -/
  | boolLit (ty : Ty) (value : Bool)
  /-- `()` (`ty = unit`). -/
  | unit (ty : Ty)
  /-- Read of a parameter / local / `for` variable. `mode` is the binder's borrow mode
  (`own` for locals); for `ref`/`refMut` parameters `ty` is the pointee type and the read
  copies the pointee. -/
  | var (ty : Ty) (name : String) (mode : BorrowMode)
  /-- Reference to a top-level `const`. -/
  | const (ty : Ty) (name : String)
  | unary (ty : Ty) (op : UnOp) (arg : Expr)
  /-- `pos` is used in trap messages and diagnostics. -/
  | binary (ty : Ty) (pos : Pos) (op : BinOp) (lhs rhs : Expr)
  /-- Explicit conversion of `arg` to `ty`. -/
  | cast (ty : Ty) (kind : CastKind) (arg : Expr)
  | intrinsic (ty : Ty) (op : Intrinsic) (args : List Expr)
  /-- Call of a user (or `extern`) function. `args` match the callee's parameters in order
  and mode. -/
  | call (ty : Ty) (pos : Pos) (callee : String) (args : List CallArg)
  /-- `recv.field` — `index` is the field's position in the record's declaration. -/
  | field (ty : Ty) (recv : Expr) (record : String) (name : String) (index : Nat)
  /-- `arr[idx]`; `idx` is any `uint`. If `checked`, traps (`outOfBounds`) when
  `idx ≥ length`. -/
  | index (ty : Ty) (pos : Pos) (arr : Expr) (idx : Expr) (checked : Bool)
  /-- `R(f1, f2, …)`: all fields, declaration order. -/
  | record (ty : Ty) (name : String) (fields : List Expr)
  /-- `[e1, …, en]` (`ty = array elem n`). -/
  | arrayLit (ty : Ty) (elems : List Expr)
  /-- `[e; n]`: `elem` evaluated **once**, then copied `n` times (`ty = array elem n`). -/
  | arrayRepeat (ty : Ty) (elem : Expr) (count : Nat)
  /-- `if (cond) thenE else elseE` (both branches have type `ty`). -/
  | ite (ty : Ty) (cond : Expr) (thenE elseE : Expr)
  /-- `{ stmts; result }` — `result`'s type is `ty`; `unit` when the block has no tail. -/
  | block (ty : Ty) (stmts : List Stmt) (result : Expr)
  /-- A point Elab proved unreachable (invariant 8), typed `ty` so that it can stand where a
  value of `ty` is required. Lower: `trap .unreachable`. -/
  | unreachable (ty : Ty)
  /-- Application of a primitive (`Clever/Prim.lean`): pure, total, never traps. `args` are
  the run-time arguments (constant arguments are part of `p`). `ty` is a `tuple` for a
  primitive with several results. -/
  | prim (ty : Ty) (p : Prim) (args : List Expr)
  /-- `(e1, ..., en)` (`ty = tuple [..]`), components evaluated left to right. -/
  | tuple (ty : Ty) (elems : List Expr)
  /-- The value stored at a place whose path goes through a slice (`s[i]`, `s.sub(..)[i]`):
  evaluate the place (indices and checks, root first), then load. -/
  | ofPlace (ty : Ty) (p : Place)
  /-- A slice operation (v1 §3; see `SliceOp` for `places`, `args` and the trap). `checked =
  false` when Elab proved the check cannot fail. `ty` is `u64`, `uint w` or `unit`. -/
  | sliceOp (ty : Ty) (pos : Pos) (op : SliceOp) (places : List Place) (args : List Expr)
      (checked : Bool)
  /-- Variant number `variant` of the sum type `ty` (SPEC-v3 §1.4), its fields evaluated left
  to right in declaration order. -/
  | construct (ty : Ty) (variant : Nat) (args : List Expr)
  /-- `when (scrut) { .. }` on a sum type (SPEC-v3 §1.4): evaluate `scrut` once, then the first
  arm one of whose variant numbers is the scrutinee's variant runs; `default` (the `else`
  arm) when none matches. Without `default` the arms are exhaustive. -/
  | cases (ty : Ty) (scrut : Expr) (arms : List CaseArm) (default : Option Expr)
  /-- Field `field` of variant `variant` of `e : adt ..` (unchecked: Elab emits it only under
  a smart cast, where `e`'s variant is `variant`). -/
  | variantField (ty : Ty) (e : Expr) (variant : Nat) (field : Nat)
  /-- The trap `unwrap` (`x!!` on `null` or `Err`, SPEC-v3 §0.3 rule 7), typed `ty`. -/
  | unwrapFail (ty : Ty) (pos : Pos)

/-- An arm of `Expr.cases`: the variant numbers it matches, and its body. -/
inductive CaseArm where
  | mk (variants : List Nat) (body : Expr)

/-- A call argument, matching the callee parameter's `BorrowMode`. -/
inductive CallArg where
  /-- By value (`own`). -/
  | val (e : Expr)
  /-- `&place` for a `ref` parameter. -/
  | ref (p : Place)
  /-- `&mut place` for a `refMut` parameter (root: a `var` local or a `&mut` parameter;
  never `Place.const`). -/
  | refMut (p : Place)
  /-- `&(e)` for a `ref` parameter when the argument is not a place (invariant 9): `e` is
  evaluated in its argument position into a fresh caller-owned temporary, which is borrowed
  for the duration of the call. -/
  | refTemp (e : Expr)

/-- A memory location: the target of an assignment or a borrow. -/
inductive Place where
  /-- A variable: a `var` local (`own`), or a borrowed parameter (`ref` for reading/
  re-borrowing as `&`, `refMut` for writing). -/
  | var (ty : Ty) (name : String) (mode : BorrowMode)
  /-- A top-level `const` (read-only; Lower maps an aggregate const to its data segment,
  `dataAddr`). Valid only under `CallArg.ref` (`&RC`, `&RC[r]`); never the root of an
  assignment or of a `CallArg.refMut`. `rootMode` reports it as `ref`. -/
  | const (ty : Ty) (name : String)
  /-- `base[idx]`; bounds-checked when `checked`. -/
  | index (ty : Ty) (pos : Pos) (base : Place) (idx : Expr) (checked : Bool)
  /-- `base.name` (field number `index` of `record`). Not assignable in v0 (fields are `val`)
  but may appear in borrows (`&r.f`). -/
  | field (ty : Ty) (base : Place) (record : String) (name : String) (index : Nat)
  /-- `base.sub(off, n)` (v1 §3): `n` elements of the slice (or array) place `base` starting
  at `off` (both `U64`). `ty` is `slice e`, or `array e k` when `n` is the constant `k` and
  the place is borrowed as an array. Traps (`outOfBounds`, if `checked`) iff
  `off > base.len || n > base.len - off`, after `off` and `n` are evaluated. -/
  | sub (ty : Ty) (pos : Pos) (base : Place) (off n : Expr) (checked : Bool)
  /-- `base.records<R>(off, n)` (v2 §4.4): `n` records of the plain record `R` (`ty = slice
  (record R)`) starting at element `off` of the slice (or array) place `base`, whose element
  size divides `R.SIZE`; `k = R.SIZE / elemSize` elements per record. Traps (`outOfBounds`,
  if `checked`) iff `off > base.len || n > (base.len - off) / k`, after `off` and `n` are
  evaluated. -/
  | records (ty : Ty) (pos : Pos) (base : Place) (off n : Expr) (checked : Bool)
  /-- Field `field` of variant `variant` of the sum type at `base` (SPEC-v3 §1.7 D4, §2.3):
  only under a smart cast of `base`'s root, and only for a field of a heap type, which is
  borrowed in place (`&x.tail`, `x.tail.share()`, `x.name.len`) rather than moved out.
  Read-only: enum fields are `val`, and a boxed field's cell may be shared. -/
  | variantField (ty : Ty) (base : Place) (variant : Nat) (field : Nat)

/-- Statements. -/
inductive Stmt where
  /-- `val name: ty = init` (`mutable = false`) or `var name: ty = init` (`mutable = true`). -/
  | «let» (pos : Pos) (name : String) (ty : Ty) (mutable : Bool) (init : Expr)
  /-- `place = value` (the place's root is a `var` local or a `&mut` parameter, never a
  `const`). Evaluation: place, then `value`, then the store (see Evaluation order). -/
  | assign (pos : Pos) (place : Place) (value : Expr)
  /-- `for (var in lo until hi) body`: `lo` and `hi` (type `uint w`, `w ∈ {32, 64}`) are
  evaluated once, in that order; the body runs for `var = lo, lo+1, …, hi-1` (no iterations
  if `lo ≥ hi`). `var` is immutable inside the body. -/
  | forRange (pos : Pos) (var : String) (w : Width) (lo hi : Expr) (body : List Stmt)
  /-- `return value` (`unit` expression for a bare `return`). -/
  | ret (pos : Pos) (value : Expr)
  /-- Expression evaluated for its effects (calls, traps, nested assignments). -/
  | expr (pos : Pos) (e : Expr)
  /-- `val (a, _, c) = init` (v1 §4): `init` is tuple-typed and evaluated once; each named
  component is bound like a `val` (`none` discards it). -/
  | letTuple (pos : Pos) (names : List (Option String × Ty)) (init : Expr)
  /-- `for (idx, c1 in X1.chunksExact(n1), ...) body` (v1 §3.3). Evaluate the source places
  left to right; `count_j = X_j.len / n_j`; trap `outOfBounds` unless all counts are equal;
  then for `idx = 0 .. count-1` (`U64`) bind every chunk and run `body`. No check per
  iteration. `par`: written `par for` or `par(gpu) for` (v1 §10); the meaning is the same
  loop. -/
  | forChunks (pos : Pos) (par : ParMode) (idx : String) (srcs : List ChunkBind) (body : List Stmt)
  /-- `while (cond) decreases (measure) body` (SPEC-v2 §5.2): `cond : bool`, `measure : uint w`
  (`w ≤ 64`). Each iteration evaluates `cond` (exit if false), then `measure`, then traps
  `measure` unless this is the first iteration or the value is below the previous
  iteration's; then runs `body`. `measure = none` (only in a `partial fun`, SPEC-v3 §4.2):
  no measure, the loop may run forever. -/
  | «while» (pos : Pos) (cond : Expr) (measure : Option Expr) (body : List Stmt)
  /-- `break` (SPEC-v2 §5.1): leave the innermost enclosing `forRange`, `forChunks` or
  `while`. Never in a `par` chunk loop's body unless inside a loop nested in it. -/
  | brk (pos : Pos)

/-- One source of a chunk loop: `name` is bound, per iteration, to elements
`idx*n .. idx*n + n - 1` of the slice place `src` as a variable of type `array elem n` with
borrow mode `mode` (`refMut` iff the source's root is writable). -/
inductive ChunkBind where
  | mk (name : String) (src : Place) (elem : Ty) (n : Nat) (mode : BorrowMode)
end

deriving instance Repr for Expr, CaseArm, CallArg, Place, Stmt, ChunkBind
deriving instance BEq for Expr, CaseArm, CallArg, Place, Stmt, ChunkBind

instance : Inhabited Expr := ⟨.unit .unit⟩
instance : Inhabited CallArg := ⟨.val default⟩
instance : Inhabited CaseArm := ⟨.mk [] default⟩
def CaseArm.variants : CaseArm → List Nat | .mk vs _ => vs
def CaseArm.body : CaseArm → Expr | .mk _ b => b
instance : Inhabited Place := ⟨.var .unit "" .own⟩
instance : Inhabited Stmt := ⟨.expr {} default⟩
instance : Inhabited ChunkBind := ⟨.mk "" default .unit 0 .ref⟩

def ChunkBind.name : ChunkBind → String | .mk n .. => n
def ChunkBind.src : ChunkBind → Place | .mk _ s .. => s
def ChunkBind.elem : ChunkBind → Ty | .mk _ _ e .. => e
def ChunkBind.n : ChunkBind → Nat | .mk _ _ _ n _ => n
def ChunkBind.mode : ChunkBind → BorrowMode | .mk _ _ _ _ m => m

/-- The type of an expression. -/
def Expr.ty : Expr → Ty
  | .lit t .. | .boolLit t .. | .unit t | .var t .. | .const t .. | .unary t .. | .binary t ..
  | .cast t .. | .intrinsic t .. | .call t .. | .field t .. | .index t .. | .record t ..
  | .arrayLit t .. | .arrayRepeat t .. | .ite t .. | .block t .. | .unreachable t
  | .prim t .. | .tuple t .. | .ofPlace t .. | .sliceOp t .. | .construct t .. | .cases t ..
  | .variantField t .. | .unwrapFail t .. => t

/-- The type stored at a place. -/
def Place.ty : Place → Ty
  | .var t .. | .const t .. | .index t .. | .field t .. | .sub t .. | .records t ..
  | .variantField t .. => t

/-- The place `p` seen as a `t` (a map as the bytes or the record it is in memory). -/
def Place.withTy (t : Ty) : Place → Place
  | .var _ n m => .var t n m
  | .const _ n => .const t n
  | .index _ p b i c => .index t p b i c
  | .field _ b r n i => .field t b r n i
  | .sub _ p b o n c => .sub t p b o n c
  | .records _ p b o n c => .records t p b o n c
  | .variantField _ b v f => .variantField t b v f

/-- The variable (or `const`) at the root of a place (`a` in `a[i][j]`). -/
def Place.root : Place → String
  | .var _ n _ => n
  | .const _ n => n
  | .index _ _ b _ _ | .field _ b _ _ _ | .sub _ _ b _ _ _ | .records _ _ b _ _ _ => b.root
  | .variantField _ b _ _ => b.root

/-- The places the operation writes: its first one when it `writes`, both for the two-buffer
`bufSwap` (`a.swapWith(i, b, j)`). -/
def SliceOp.written (op : SliceOp) (ps : List Place) : List Place :=
  if !op.writes then []
  else match op with
    | .bufSwap => ps.take 2
    | _ => ps.take 1

/-- Borrow mode of the root: the binder's mode for a variable, `ref` (read-only) for a
`const`. -/
def Place.rootMode : Place → BorrowMode
  | .var _ _ m => m
  | .const .. => .ref
  | .index _ _ b _ _ | .field _ b _ _ _ | .sub _ _ b _ _ _ | .records _ _ b _ _ _ =>
    b.rootMode
  | .variantField _ b _ _ => b.rootMode

/-- Whether the root is a top-level `const` (such a place is never assignable). -/
def Place.isConstRoot : Place → Bool
  | .var .. => false
  | .const .. => true
  | .index _ _ b _ _ | .field _ b _ _ _ | .sub _ _ b _ _ _ | .records _ _ b _ _ _ =>
    b.isConstRoot
  | .variantField _ b _ _ => b.isConstRoot

/-- The root variable of a **range view** (v2 §4.2): a chain of `sub` whose innermost base
is the root variable itself (`X.sub(a, n)`, `X.sub(a, n).sub(b, m)`). `none` for any other
place (the whole root, an index or field path, a view of an element). -/
def Place.rangeRoot? : Place → Option String
  | .sub _ _ (.var _ n _) _ _ _ | .records _ _ (.var _ n _) _ _ _ => some n
  | .sub _ _ b _ _ _ | .records _ _ b _ _ _ => b.rangeRoot?
  | _ => none

/-- Element type of a slice place (an array place counts as a slice of its elements). -/
def Place.elemTy? (p : Place) : Option Ty :=
  match p.ty with
  | .slice e => some e
  | .array e _ => some e
  | .buf e => some e
  | _ => none

/-- Does the place's path go through a slice (a slice variable or a `sub`)? Such a place
has no `Expr` form other than `Expr.ofPlace`. -/
def Place.viaSlice : Place → Bool
  | .var t .. => t.isSlice || t.isBuf
  | .const .. => false
  | .sub .. | .records .. => true
  -- an element of a `Buf` or slice field of a record (SPEC-v3 §2.13)
  | .index _ _ b _ _ => b.ty.isSlice || b.ty.isBuf || b.viaSlice
  | .field _ b _ _ _ | .variantField _ b _ _ => b.viaSlice

def CallArg.mode : CallArg → BorrowMode
  | .val _ => .own | .ref _ => .ref | .refMut _ => .refMut | .refTemp _ => .ref

def Stmt.pos : Stmt → Pos
  | .let p .. | .assign p .. | .forRange p .. | .ret p .. | .expr p .. | .letTuple p ..
  | .forChunks p .. | .while p .. | .brk p => p

/-- Convenience constructors. -/
def Expr.u64 (n : Nat) : Expr := .lit Ty.u64 n
def Expr.litW (w : Width) (n : Nat) : Expr := .lit (.uint w) n
def Expr.tt : Expr := .boolLit .bool true
def Expr.ff : Expr := .boolLit .bool false
def Expr.unitE : Expr := .unit .unit

/-! ## Declarations -/

/-- A function parameter. For `ref`/`refMut`, `ty` is the pointee type. -/
structure Param where
  pos  : Pos := {}
  name : String
  ty   : Ty
  mode : BorrowMode := .own
  /-- Declared secrecy labels (`Secret<..>` in the parameter type, v1 §9.5). -/
  labels : Labels := .pub
  deriving Repr, BEq, Inhabited

/-- One `requires` clause (after splitting at top-level `&&`, v1 §6.1): a `Bool` expression
over the parameters. `text` is the clause as written, for reports. -/
structure Requires where
  pos    : Pos := {}
  clause : Expr
  text   : String := ""
  /-- A check of a value received from the host (SPEC-v3 §1.2: a value-class invariant of
  an export parameter, `C$ok(x.v)`), made by Elab, not written: a false one traps
  `boundary` instead of `precondition failed`. -/
  boundary : Bool := false
  deriving Repr, BEq, Inhabited

/-- One `ensures` clause (never split): the law `f.ensures.k`. In `claim`, a `&mut`
parameter is its value at exit, the variable `old.p` its value at entry and `result` /
`result.k` the returned value (invariant 12). -/
structure Ensures where
  pos      : Pos := {}
  claim    : Expr
  text     : String := ""
  proof    : Option String := none
  proofPos : Pos := {}
  deriving Repr, BEq, Inhabited

/-- A loop invariant (SPEC-v3 §9.7): `claim` (a `Bool` over the locals in scope at the loop
`pos`, the position of its `for`/`while` keyword, and the loop variable) holds on entry and
after every pass. No run-time effect: no backend reads it; the data kernel proves it
(`Kernel/Rec/FromCore.lean`, "Loop invariants") and the Lean model shows it as a comment. -/
structure LoopInv where
  pos      : Pos := {}
  claim    : Expr
  text     : String := ""
  start    : Option String := none
  step     : Option String := none
  proofPos : Pos := {}
  deriving Repr, BEq, Inhabited

/-- The effects of a function (SPEC-v3 §4.3): `partial` (may diverge: the program fragment),
`suspend` (may suspend, §10) and `abort` (may trap). Inferred bottom-up over the call graph by
`Core.Effects.infer`; until then every function is `{abort}`. -/
structure Eff where
  «partial» : Bool := false
  suspend   : Bool := false
  abort     : Bool := true
  deriving Repr, BEq, Inhabited, DecidableEq

/-- The set as written by `clever check --effects`: `{}`, `{abort}`, `{partial, abort}`. -/
def Eff.render (e : Eff) : String :=
  let xs := (if e.partial then ["partial"] else []) ++ (if e.suspend then ["suspend"] else []) ++
    (if e.abort then ["abort"] else [])
  "{" ++ ", ".intercalate xs ++ "}"

/-- Union of two effect sets. -/
def Eff.join (a b : Eff) : Eff :=
  { «partial» := a.partial || b.partial, suspend := a.suspend || b.suspend,
    abort := a.abort || b.abort }

/-- A function. `body = none` iff `isExtern`. Every control path either reaches the end of
`body` (whose value is the result) or executes `Stmt.ret`; a body whose every path returns
ends in `Expr.unreachable ret` (invariant 8). -/
structure Func where
  origin : ModuleOrigin := .user
  pos      : Pos := {}
  name     : String
  params   : List Param
  ret      : Ty
  body     : Option Expr
  /-- `export fun`: visible as a C symbol / wasm export under its source name. -/
  isExport : Bool := false
  /-- `extern fun`: imported (C `extern`, wasm import from module `"env"`). -/
  isExtern : Bool := false
  /-- `inline fun` (v1 §4.7): an ordinary call in the reference semantics. -/
  isInline : Bool := false
  /-- `@hw("name")` (v1 §8): the body is the reference of hardware intrinsic `name`. -/
  hw       : Option String := none
  /-- `@native(g)` (SPEC-v1 §8.5): in the optimized C build every call of this function is
  a call of `g` (`Core.Native.apply`, from `Driver.buildFlow`); every other target and
  every model runs the body. `Core.Native.check` checked the pair. -/
  native   : Option String := none
  /-- Checked at every call, in order, before the body (v1 §6.2). -/
  requires : List Requires := []
  /-- Laws about the function; no run-time effect (v1 §6.2). -/
  ensures  : List Ensures := []
  /-- The invariants of the body's loops (SPEC-v3 §9.7); no run-time effect. -/
  loopInvs : List LoopInv := []
  /-- Declared secrecy labels of the result (v1 §9.5). -/
  retLabels : Labels := .pub
  /-- Declared secrecy labels of annotated `val` / `var` bindings, by (unique) binder name. -/
  bindLabels : List (String × Labels) := []
  /-- `decreases (m1, ..., mk)` (SPEC-v3 §3.7): unsigned, trap-free expressions over the
  by-value scalar parameters; lexicographic. `[]` for a function that is not recursive. -/
  decreases : List Expr := []
  /-- The functions of this function's recursive strongly connected component (itself
  included), set by `Core.Recursion.check`; `[]` when it is not recursive. Every call from
  this function to a member is guarded by the measure check (`recMeasure`). -/
  recGroup : List String := []
  /-- Effects (SPEC-v3 §4.3). `eff.partial` is set by the declaration (`partial fun`) and
  by inference; the declaration bounds the inferred set. -/
  eff      : Eff := {}
  /-- `partial fun` as declared (the program fragment, SPEC-v3 §4.2). -/
  isPartial : Bool := false
  /-- `suspend fun` as declared, a task body lifted from `spawn { }`, or a scheduler
  operation (`clv$...`, an extern standing for one) (SPEC-v3 §10.2): the program fragment;
  `Flow.Coro` makes it a state machine and the Lean model leaves it out (§10.5). -/
  isSuspend : Bool := false
  /-- `kernel fun` (SPEC-v3 §5.2): the body and everything it calls satisfy the GPU kernel
  profile, checked at the declaration (`Core.Kernel`, `Flow.GpuKernel.checkKernelFuns`). -/
  isKernel : Bool := false
  /-- `comptime fun` (SPEC-v3 §7.3): removed from the program after the checks
  (`Driver.frontend`), so no backend and no model sees it. -/
  comptime : Bool := false
  /-- `@noabort` (SPEC-v3 §4.3): checked by `clever prove` / `clever trust`. -/
  noabort  : Bool := false
  /-- `@noabort(strict)` (SPEC-v3 §4.3). -/
  noabortStrict : Bool := false
  /-- `@cold` (SPEC-v3 §6.13): no meaning, only how the code is laid out. -/
  cold     : Bool := false
  /-- `@inline(always)` (SPEC-v3 §6.13): no meaning, only how the code is laid out. -/
  inlineAlways : Bool := false
  /-- `@musttail` (SPEC-v3 §6.13): no meaning; a stack bound (`Flow.TailCall`). -/
  musttail : Bool := false
  /-- `@preserve_none` (SPEC-v3 §6.13): no meaning; the C calling convention. -/
  preserveNone : Bool := false
  /-- `pure extern fun` (SPEC-v3 §4.5): deterministic, no side effects. -/
  isPure   : Bool := false
  /-- `pure extern fun f(..) models g` (SPEC-v3 §4.7): in model mode (the default) every
  call of `f` is a call of `g` (`Core.Effects.run`); in host mode the foreign symbol. -/
  models   : Option String := none
  /-- `ensures .. exists by <tactics>` (SPEC-v3 §4.7): the satisfiability proof of a
  `pure extern`'s `ensures` clauses; the Lean model then needs no axiom for them. -/
  existsProof : Option String := none
  /-- The host symbol of a capability member (`@symbol("sym")`, SPEC-v3 §4.6). -/
  hostSymbol : Option String := none
  /-- `@variadic(N)` on an extern (issue #57): `some k`, the host function is C variadic and
  its last `k` parameters are passed through `...` (counted from the end, so the count stays
  right when a `--caps=host` build erases the receiver). -/
  varArgs : Option Nat := none
  /-- Type parameters (SPEC-v3 §3.2): `[]` for a monomorphic function. A generic function
  is kept in `Program.generics`; `Program.funcs` holds its instances, made by Mono. -/
  tparams : List String := []
  /-- For an instance made by Mono: the generic function and the type arguments. -/
  instOf : Option (String × List Ty) := none
  /-- A copy of a generic template at concrete types (SPEC-v3 §3.5): its body is generic
  code, like an instance's (SPEC-v3 §2.13: a heap element read there is a share). -/
  genericBody : Bool := false
  /-- `<T: A + B>` (SPEC-v3 §3.4): the traits each type parameter implements. -/
  bounds : List (String × List String) := []
  /-- The parameter and result types as declared, when they mention `String` (SPEC-v3 §2.2):
  `Core.Strings.erase` makes them `Bytes` for every pass; the host interface (`clever run`,
  the harnesses, the Lean model's `run`) reads and renders the strings from this. -/
  hostSig : Option (List Ty × Ty) := none
  deriving Repr, BEq, Inhabited

/-- Name of the Flow function holding the body of a function with `requires` clauses; the
function's own name is then the checking wrapper (v1 §6.3). -/
def implName (f : String) : String := f ++ "$impl"

/-- Name of the law of the `k`-th `ensures` clause of `f`. -/
def ensuresName (f : String) (k : Nat) : String := s!"{f}.ensures.{k}"

/-- A law: `∀ params, claim = true`. Parameters are all `own`. `proof` is raw Lean tactic text
(emitted verbatim after `by` in the Lean model); `none` means the law is stated without a
proof. How an unproved law is emitted (e.g. a `def` of the proposition plus a test, or a
`sorry` listed in `docs/guides/PROOF_STATUS.md`) is decided by the LeanModel backend. -/
structure Law where
  pos      : Pos := {}
  name     : String
  params   : List Param
  claim    : Expr
  proof    : Option String := none
  proofPos : Pos := {}
  /-- The parameter types before `String` was erased (`Strings.erase`), when one mentions
  it: the law tools generate valid strings for them. -/
  hostParams : Option (List Ty) := none
  deriving Repr, BEq, Inhabited

/-- A top-level constant. `value` is the folded value (Elab evaluates the initializer at
compile time; it must not trap); `init` keeps the elaborated initializer for the Lean model. -/
structure Const where
  pos   : Pos := {}
  name  : String
  ty    : Ty
  init  : Expr
  value : Value
  deriving Repr, BEq, Inhabited

/-- `@sandbox(connect = [..], listen = [..], read = [..])`: what the kernel sandbox allows the
program's executable beyond its capabilities (`Backend.Sandbox`): the TCP ports, and the
absolute paths it may read beneath (never write). A key left out allows nothing. -/
structure NetPolicy where
  connect : List Nat := []
  listen : List Nat := []
  /-- `read = ["/etc", ..]`: absolute, normalized paths, readable (not writable) beneath. -/
  read : List String := []
  deriving Repr, BEq, Inhabited

/-- A stack check point of the abstract stack limit (SPEC-v3 §2.5, `Core.StackCost`): an
`export`, `main`, or a member of a recursive strongly connected component of the Core call
graph. `chain` is `chainCost(f)`: the largest sum of `frameCost`s over the call paths that
start at `f` and stop before the next check point; `path` is one such path, `f` first. -/
structure StackPoint where
  name      : String
  pos       : Pos := {}
  frame     : Nat
  chain     : Nat
  path      : List String
  isExport  : Bool := false
  recursive : Bool := false
  deriving Repr, BEq, Inhabited

/-- The largest `@limits(stack = ..)`: 1 MiB, the default stack (SPEC-v3 §2.5). A chain is at
least 32 B, so an abstract stack this deep has at most 32768 recursive calls (65536 Flow
calls with `requires` wrappers): the abstract check comes before the interpreter's limit of
100000 nested calls, and the real stacks of 8 × the limit + 1 MiB stay small. -/
def StackPoint.maxLimit : Nat := 1024 * 1024

/-- An elaborated program. Each list is in source order. Names are unique across
`consts`, `datas`, `funcs` and `laws`. -/
structure Program where
  shaders : Gpu.Module := {}
  /-- `@constant` parameters of host functions, `(function, parameter)`: a `par(gpu) for`
  that captures one reads it through the Metal `constant` address space. -/
  constantParams : List (String × String) := []
  /-- Warnings of the front end, `LINE:COL: warning: …` (`clever check` and `clever c` print
  them; they never fail a build). -/
  warnings : List String := []
  consts : List Const := []
  datas  : List DataDef := []
  funcs  : List Func := []
  laws   : List Law := []
  /-- Constants computed at compile time by a `const fun` (v2 §3.2), each with the function
  `C$ct` whose body is its initializer; the Lean model checks them (`#guard`). Not part of
  the compiled program. -/
  ctFuncs : List (String × Func) := []
  /-- The heap limit of `@limits(heap = ..)` in bytes (SPEC-v3 §2.5); `none`: the default. -/
  heapLimit : Option Nat := none
  /-- The abstract stack limit of `@limits(stack = ..)` in bytes (SPEC-v3 §2.5); `none`: no
  abstract stack limit (no check point is instrumented). -/
  stackLimit : Option Nat := none
  /-- The stack check points and their costs (`Core.StackCost.run`, after `ParOutline`), set
  only when `stackLimit` is; `Flow.StackLimit` instruments them. -/
  stackPoints : List StackPoint := []
  /-- The seed of the deterministic scheduler for the exported `suspend` functions
  (SPEC-v3 §10.3: `clever run --seed S`, default 0). -/
  concSeed : Nat := 0
  /-- The code-size budget of `@budget(code = ..)` in bytes (SPEC-v3 §6.7). -/
  codeBudget : Option Nat := none
  /-- `@sandbox(..)`: the program's network, enforced by the kernel sandbox its executable
  always installs; `none`: no `@sandbox` (then `--sandbox` allows all of `Net`, if used). -/
  netPolicy : Option NetPolicy := none
  /-- `@unroll` (`true`) and `@rolled` (`false`) range loops, by the position of their `for`
  (SPEC-v2 §7.2): hints to loop expansion in `Flow.Lower`; no meaning of their own. -/
  loopHints : List (Pos × Bool) := []
  /-- Capability classes and their models, `(C, M)` (SPEC-v3 §4.4); `Core.Caps.run`
  substitutes the models (model mode). -/
  caps : List (String × String) := []
  /-- The world capabilities among `caps` (`@world cap class`, the standard `Io` ones). -/
  worldCaps : List String := []
  /-- After `Caps.run`: each world member's host symbol and its model function, which the
  Lean model calls instead (SPEC-v3 §4.6). -/
  worldModels : List (String × String) := []
  /-- Generic functions as elaborated (SPEC-v3 §3.2), checked once against their bounds.
  Not compiled: Mono puts one instance per use into `funcs` (`Func.instOf`); the Lean model
  emits both and proves each instance equal to its generic (`.mono`). -/
  generics : List Func := []
  /-- Every instance name used in the program or in a generic body (`f<U64>`, `f<T>`), with
  its generic function and type arguments. -/
  instances : List (String × String × List Ty) := []
  /-- Traits (SPEC-v3 §3.4): name and methods, each with "has a default". The method `m` of
  trait `Tr` is the generic function `Tr.m` (in `generics`; no body when it has no default). -/
  traits : List (String × List (String × Bool)) := []
  /-- Impls: (trait, type). The method `m` is the function `Tr.m<H>` in `funcs`. -/
  impls : List (String × Ty) := []
  /-- Generic impls `impl<T: B> Tr for Box<T>` (SPEC-v3 §3.4): trait, head (with the type
  parameters as `Ty.tvar`), type parameters, bounds. The method `m` is the generic function
  `Tr.m<Box<T>>` in `generics`; Mono instantiates it for `Tr.m<Box<U32>>`. -/
  genericImpls : List (String × Ty × List String × List (String × List String)) := []
  /-- Every `par reduce` (SPEC-v3 §5.4) with the `combine` function of its monoid, which
  must not trap (`Driver.frontend` checks it after effect inference). -/
  reduces : List (Pos × String) := []
  /-- Functions of other packages whose bodies the Lean model hides from this program's
  proofs (SPEC-v3 §8.1 opacity, §8.9); set by `Driver.frontend` for a package build. -/
  sealed : List String := []
  deriving Repr, BEq, Inhabited

namespace Program

def recordEnv (p : Program) : RecordEnv := p.datas

def findFunc? (p : Program) (n : String) : Option Func := p.funcs.find? (·.name == n)
/-- `findFunc?` as a table, for a pass that looks up every call. -/
def funcIndex (p : Program) : Std.HashMap String Func :=
  p.funcs.foldr (fun f m => m.insert f.name f) {}
def findConst? (p : Program) (n : String) : Option Const := p.consts.find? (·.name == n)
def findData? (p : Program) (n : String) : Option DataDef := RecordEnv.find? p.datas n
def findLaw? (p : Program) (n : String) : Option Law := p.laws.find? (·.name == n)

def exports (p : Program) : List Func := p.funcs.filter (·.isExport)
def externs (p : Program) : List Func := p.funcs.filter (·.isExtern)

end Program

end Clever.Core
