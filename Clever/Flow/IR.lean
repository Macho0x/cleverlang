import Clever.Flow.Base
import Clever.Prim
import Clever.Syntax.Token
import Std.Data.HashMap

/-!
# Clever.Flow.IR — Flow, the structured low-level IR

Produced by `Lower.lowerProgram` (from Core), rewritten by `Legalize.legalize` (per target),
consumed by `Interp` (reference semantics) and the C / wasm / JS backends.

## Values
Flow values are **bitvectors** `bv w` with `w ∈ {1, 8, 16, 32, 64, 128}` or **pointers**
`ptr`. There is no signedness: every op says how it interprets bits (all v0 ops are unsigned).
`bv 1` is the boolean type (results of comparisons, conditions of `ite`/`brIf`/`select`);
after legalization a boolean may live in a wider `bv` holding 0 or 1 (see *Typing rules*).
Pointers are opaque addresses into a flat byte-addressed memory; the only pointer arithmetic
is `Addr` (base + index·scale + offset).

## Locals
All values live in function-local variables (`Local`), identified by `LocalId` (a `Nat`,
unique within a function; parameters are locals too). A local with `mutable = false` is a
**temp**: it is written by exactly one instruction (statically), and only read at program
points dominated by that write — i.e. after it within the same `List Inst` or inside nested
bodies that follow. A `mutable = true` local is a **slot**: it may be written many times (by
`mov` or any defining instruction); slots carry values across `ite` branches and loop
iterations. Locals are not addressable; aggregates live in memory (`alloca`).

## Instruction semantics (the interpreter is normative)
Ops mirror SMT-LIB `QF_BV`, all on operands of the instruction's width `w`:
* `add sub mul` — modulo 2^w (`bvadd bvsub bvmul`).
* `mulhiU` — high w bits of the 2w-bit unsigned product. **Only valid for `w.bits ≤ 64`**
  (`mulhiU` at `w128` is ill-formed in every module, so no target needs a 256-bit product).
  Lower implements checked `mul` at w128 without it (e.g. `a ≠ 0 ∧ udiv (mul a b) a ≠ b`, or
  a 64-bit-limb expansion using `mulhiU w64`); Core's `mulHi` is never `U128` (Elab rejects).
* `udiv urem` — unsigned; **backend precondition: divisor ≠ 0**. (Interp, to stay total,
  follows SMT-LIB: `udiv x 0 = 2^w - 1`, `urem x 0 = x`.)
* `and or xor`, unary `not`.
* `shl lshr` — **backend precondition: amount < w** (amount has width w). (Interp: result 0
  when amount ≥ w, as in SMT-LIB.)
* `rotl rotr` — rotate by `amount mod w` (total; no precondition).
* `eq ne ult ule ugt uge` — result 0 or 1 (in a `bv 1` dst, or a wider one; see below).
* `zext` / `trunc` — to a wider / narrower width.
* Signed (SPEC-v2 §2.3; `sv(n)` is `n` if `n < 2^(w-1)` else `n - 2^w`): `sdiv srem` —
  bits of `Int.tdiv`/`Int.tmod` of `sv a`, `sv b`; **backend precondition: `b ≠ 0` and not
  (`a = MIN ∧ b = -1`)** (Interp follows SMT-LIB `bvsdiv`/`bvsrem` outside it). `ashr` —
  bits of `⌊sv a / 2^k⌋`; **backend precondition: amount < w** (Interp: all sign bits when
  amount ≥ w). `slt sle sgt sge` — signed comparisons. `mulhiS` — high w bits of
  `sv a · sv b`, **only valid for `w.bits ≤ 64`**. `sext` — bits of `sv a` at a wider width.
* `select c a b` — `a` if `c ≠ 0` else `b` (both evaluated — they are operands).
Lower guarantees the preconditions by emitting the explicit checks Core demands
(`ult amount w` / `ne divisor 0` then `trap`); for Core's elided forms (`udivNZ`, `shlInRange`,
…) the precondition was proved by Elab and no check is emitted. Legalize must preserve the
preconditions in every rewrite. C and wasm printers may therefore emit raw `/ % << >>`.

## Typing rules (exact and relaxed forms)
Lower emits only the **exact** forms; Legalize may additionally use the **relaxed** forms (and
must, for wasm, since `bv 1/8/16` locals are not allowed there). The interpreter accepts both
in any module, so legalized modules are differentially testable against unlegalized ones.
* `bin dst op w a b` (non-comparison), `not dst w a`: `a b : bv w`, `dst : bv w`.
* `bin dst cmp w a b` (comparison): `a b : bv w`. Exact: `dst : bv 1`. Relaxed: `dst : bv v`
  for any `v`, holding 0 or 1.
* Conditions (`ite c`, `brIf c`, `select c`): exact `c : bv 1`; relaxed `c : bv v` for any
  `v`. In both forms the condition is **true iff `c ≠ 0`**.
* `load dst w a`: reads `w.bytes` bytes. Exact: `dst : bv w`. Relaxed: `dst : bv v` with
  `v.bits ≥ w.bits`, and the loaded value is zero-extended (wasm `i32.load8_u`/`load16_u`,
  `i64.load32_u`; for `w = w1` the byte is 0 or 1 and is loaded as that number).
* `store w a v`: writes `w.bytes` bytes. Exact: `v : bv w`. Relaxed: `v : bv u` with
  `u.bits ≥ w.bits`, and the low `w.bits` bits of `v` are stored (truncation; wasm
  `i32.store8`/`store16`, `i64.store32`). For `w = w1` the stored byte is `v mod 2` (Legalize
  only stores widened booleans that hold 0 or 1, so this is the boolean's value).
* Pointer slots (v1 §10.4): `load dst w64 a` with `dst : ptr` and `store w64 a v` with
  `v : ptr` read and write an address in an 8-byte slot. Only a `par for` context block
  holds pointers (`Flow/ParThunk.lean`): the slot is written by the function that owns the
  block and read back by the thunk, never as anything but a pointer. (wasm stores the
  4-byte address in the low half of the slot.)
* Widened booleans: whenever Legalize widens a `bv 1` local it keeps the value 0 or 1, so
  `and/or/xor/eq/ne` on widened booleans stay correct; it rewrites `not w1 x` to
  `xor x 1` and every `imm .w1 n` operand to an immediate of the wider width.

## Control flow (wasm-style structured control)
* `block l body` — `br l` inside jumps to just **after** the block.
* `loop l body` — `br l` inside jumps back to the **start** of the loop; falling off the end
  of `body` exits the loop.
* `ite c thenB elseB` — two-armed conditional.
* `switch s w arms dflt` — multi-way conditional on `s : bv w` (exact, like a `bin` operand;
  Legalize rewrites `w` with the local when it widens one): runs the first arm whose key list
  contains the value of `s`, or `dflt` if none does (`Inst.pick`). Keys are below `2^w`, and
  no key appears twice in one switch (C `case` labels must be distinct). `br` inside an arm
  leaves the switch like any nested code.

* `br l` / `brIf c l` — `l` must name an enclosing `block` or `loop`.
* `ret vals` — return from the function (`vals` match `Func.results`).
* `trap r` — abort execution (C: `__builtin_trap()`, wasm: `unreachable`).
Falling off the end of a function body is only allowed when `results = []`.
Labels are `String`s, unique within a function (the wasm emitter converts them to depths;
the C printer to `goto` labels).

## Memory
Flat, byte-addressed, little-endian. Three kinds of storage:
* `alloca dst size align` — fresh stack memory owned by the current call, **zero-filled**,
  freed when the function returns. Lower emits all allocas at the start of the function body
  (never inside loops), so stack use per call is static.
* data segments (`Module.datas`), read-only, address obtained with `dataAddr`.
* memory reachable through pointer parameters (borrows / by-value aggregates, see ABI).
`load w addr` / `store w addr v` access `w/8` bytes (`bv 1` occupies one byte holding 0 or 1;
loading a `bv 1` reads that byte and it must be 0 or 1). From v1 on **no access has an
alignment requirement** (`load`, `store`, `vload`, `vstore`): byte buffers hold words at any
offset, so backends must emit unaligned accesses (C: `__builtin_memcpy`; wasm: alignment
hint 0). `memcpy dst src size` has memmove semantics (overlap allowed);
`memset dst byte size` fills bytes. `copyBytes` / `fillBytes` are their forms with a run-time
byte count; the two ranges of a `copyBytes` never overlap.

## Calling convention (Lower ⇄ backends)
* Scalar params/results: one `bv w` each (`Bool` → `bv 1`, `Unit` → no value at all).
* Aggregate (array/record) **by-value parameter**: a `ptr` to a caller-owned copy (the caller
  `alloca`s and `memcpy`s; the callee may read and write it freely).
* `&T` / `&mut T` parameter: a `ptr` to the caller's storage.
* Aggregate **result**: the function gets an extra *first* parameter `ptr` (the destination,
  allocated by the caller) and returns nothing; `Func.sret = true` records this.
* Multiple results (`List VTy`) are allowed so legalized code can return value pairs (e.g.
  wasm i128 → two i64, via wasm multi-value). Lower itself produces at most one result.

## Targets
`Target` says which instruction subset a legalized module uses (`Target.supports`):
* `c` — everything (C uses `unsigned __int128`, `_Bool`/`uint8_t` for `bv 1`); exact forms
  only (`legalize .c` is the identity). Since `mulhiU` is never at w128, the C printer needs
  no 256-bit helper (`mulhiU w64` prints via `unsigned __int128`).
* `wasm` — only `bv 32`, `bv 64` and `ptr` (= i32) values: `bv 1/8/16` are widened to
  `bv 32` (with masking where needed), `bv 128` split into `(lo, hi) : bv 64` pairs, `mulhiU`
  at 64 bits expanded to 32-bit-half multiplies, `rotl/rotr` kept (wasm has them).
  Comparisons write a `bv 32` dst and conditions are `bv 32` (relaxed forms above).
  Loads/stores of width 1/8/16 stay narrow in memory and use the relaxed forms with a `bv 32`
  value (wasm `i32.load8_u`, `i32.store8`, etc.). `Inst.bin/not/zext/trunc` at widths 1/8/16
  do not appear (Legalize rewrites them at 32 bits with masking).
* `w32` — the 32-bit-limb target of the JS printer (SPEC-v3 §11.1; WGSL later, §5.8):
  only `bv 32` and `ptr` (a 32-bit address) values. It is the wasm legalization followed by
  a second limb split: `bv 1/8/16` widened to `bv 32` as for wasm, `bv 128` first split into
  `bv 64` pairs, then every `bv 64` into `(lo, hi) : bv 32` pairs (so a `bv 128` is four
  32-bit limbs, lowest first); `mulhiU 32` expanded through 16-bit halves; conditions and
  comparison results are `bv 32`; `par` becomes a plain call of its body over the whole
  range; the byte counts of `copyBytes`/`fillBytes` and the size of `halloc`/`hrealloc` are `bv 32`
  (a size of 2^32 or more is clamped to `2^32 - 1`, which always exceeds the heap limit).
* `interp` — everything; `legalize .interp` is the identity.
-/

namespace Clever.Flow

-- `W`, `VTy`, `LocalId`, `Local`, `Operand` and `BinOp` live in `Clever/Flow/Base.lean`, so
-- that the primitive registry (`Clever/Prim.lean`), which `Inst.prim` names, can use them.

/-- Why execution aborted. All traps behave identically on real targets (`abort`); the reason
is reported by the interpreter and used by differential tests ("traps" vs "returns"). -/
inductive TrapReason where
  | overflow
  | divByZero
  | outOfBounds
  | badShift
  /-- Control reached a point proved unreachable (Core `Expr.unreachable`, e.g. the tail of
  a non-unit function whose every path returns). -/
  | unreachable
  /-- A `requires` clause evaluated to `false` (v1 §6.2). -/
  | contract
  /-- Two range views of one root passed to one call overlap (v2 §4.2). -/
  | overlap
  /-- A `while` measure did not decrease (v2 §5.2). -/
  | measure
  /-- A recursive call's `decreases` measure did not decrease (SPEC-v3 §3.7). -/
  | recMeasure
  /-- `x!!` on `null` or on an `Err` (SPEC-v3 §0.3 rule 7, §1.2). -/
  | unwrap
  /-- A heap allocation would exceed the program's heap limit (SPEC-v3 §2.5). -/
  | outOfMemory
  /-- Every live task is blocked: no schedule can make progress (SPEC-v3 §10.3). -/
  | deadlock
  /-- A value received from the host violates its type (SPEC-v3 §1.3: an enum tag that is
  no discriminant, a `Bool` byte above 1 inside an enum; §1.2: a value-class invariant). -/
  | boundary
  /-- The call stack is exhausted at a stack check point, a recursive function (SPEC-v3 §2.5).
  The interpreter takes it at its call depth limit, the C printer at the stack check of a
  recursive function; with `@limits(stack = ..)` it is also the `Inst.trap` of the abstract
  check that `Flow.StackLimit` puts at the entry of every recursive check point. -/
  | stackOverflow
  deriving Repr, BEq, Inhabited, DecidableEq

def TrapReason.toString : TrapReason → String
  | .overflow => "overflow" | .divByZero => "division by zero"
  | .outOfBounds => "index out of bounds" | .badShift => "shift amount out of range"
  | .unreachable => "unreachable"
  | .contract => "precondition failed"
  | .overlap => "overlapping borrows"
  | .measure => "loop measure did not decrease"
  | .recMeasure => "recursion measure did not decrease"
  | .unwrap => "unwrapped an empty value"
  | .outOfMemory => "out of memory"
  | .deadlock => "deadlock"
  | .boundary => "invalid value at a boundary"
  | .stackOverflow => "stack overflow"

instance : ToString TrapReason := ⟨TrapReason.toString⟩

/-- A memory address: `base + zext(index) * scale + offset` (bytes). `base` is a `ptr`
operand; `index`, if present, is a `bv` operand.

Every access that executes is in bounds: Lower emits the bounds check before it, so on any
run that reaches the access, `index * scale + offset` lies inside the object. An access that
can never execute may still carry any constant, e.g. a constant out-of-range index behind
its always-taken check (`a[1 << 61]`: Elab only elides checks that cannot fail, and the
dead access after the `trap` stays). Backends therefore must not assume that an `imm` index
times `scale`, plus `offset`, fits their address encoding; they must emit valid code for
any value (C: the folded constant is taken modulo 2^64, as `size_t` index arithmetic
computes it at run time; wasm: a constant offset ≥ 2^32 cannot be a memarg, and the access
always traps there, so it is emitted as `unreachable`). -/
structure Addr where
  base   : Operand
  index  : Option Operand := none
  scale  : Nat := 0
  offset : Nat := 0
  deriving Repr, BEq, Inhabited

/-- A trap site (SPEC-v2 §8 F1): the source position of the statement or expression that
produced a check, the checked expression's text, the trap's reason, and the chain of
functions it was inlined from (innermost first). Flow calls carry no position, so the chain
names functions, not call positions. -/
structure Site where
  pos       : Pos := {}
  text      : String := ""
  reason    : TrapReason := .unreachable
  inlinedAt : List String := []
  deriving Repr, BEq, Inhabited

/-- Direct call to a function of this module, or to an import. -/
inductive CallKind where
  | direct | extern
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Flow instructions. `dst` is always a local of the instruction's result type. -/
inductive Inst where
  /-- `dst := op_w a b` (`dst : bv 1` for comparisons, `bv w` otherwise; relaxed comparison
  dst see *Typing rules*). `mulhiU` requires `w.bits ≤ 64`. -/
  | bin (dst : LocalId) (op : BinOp) (w : W) (a b : Operand)
  /-- `dst := ~a` (bitwise not at width `w`). -/
  | not (dst : LocalId) (w : W) (a : Operand)
  /-- `dst := zext_{to} a` where `a : bv from`, `from.bits ≤ to.bits`. -/
  | zext (dst : LocalId) (fromW toW : W) (a : Operand)
  /-- `dst := trunc_{to} a` (low `to` bits), `to.bits ≤ from.bits`. -/
  | trunc (dst : LocalId) (fromW toW : W) (a : Operand)
  /-- `dst := sext_{to} a` (the two's-complement value of `a : bv from` at width `to`),
  `from.bits ≤ to.bits` (SPEC-v2 §2.3). -/
  | sext (dst : LocalId) (fromW toW : W) (a : Operand)
  /-- `dst := c ≠ 0 ? a : b` (`a b dst : ty`). -/
  | select (dst : LocalId) (ty : VTy) (c a b : Operand)
  /-- `dst := src` (copy; the usual way to write a slot). -/
  | mov (dst : LocalId) (src : Operand)
  /-- `dst : ptr` := fresh zero-filled stack memory of `size` bytes, aligned to `align`. -/
  | alloca (dst : LocalId) (size : Nat) (align : Nat)
  /-- `dst : ptr` := start address of data segment `seg`. -/
  | dataAddr (dst : LocalId) (seg : String)
  /-- `dst : ptr` := the address `a` (pointer arithmetic, e.g. for `&mut a[i]` sub-borrows). -/
  | addr (dst : LocalId) (a : Addr)
  /-- `dst` := memory at `a` (`w.bytes` bytes, little-endian). Exact: `dst : bv w`; relaxed:
  a wider `dst`, zero-extended (see *Typing rules*). -/
  | load (dst : LocalId) (w : W) (a : Addr)
  /-- memory at `a` := `v` (`w.bytes` bytes). Exact: `v : bv w`; relaxed: a wider `v`,
  truncated to its low `w.bits` bits (see *Typing rules*). -/
  | store (w : W) (a : Addr) (v : Operand)
  /-- Copy `size` bytes from `src` to `dst` (memmove semantics). -/
  | memcpy (dst src : Addr) (size : Nat)
  /-- Fill `size` bytes at `dst` with `byte`. -/
  | memset (dst : Addr) (byte : Nat) (size : Nat)
  /-- `dsts := p.eval args` (v1 §2 F3). `args` and `dsts` have the types of `p.flowSig`.
  Pure, total, never traps. -/
  | prim (dsts : List LocalId) (p : Prim) (args : List Operand)
  /-- `dst : vec lane n` := the `n` lanes at `a`; lane `i` is the little-endian
  `lane.bytes`-byte value at `a + i * lane.bytes`. -/
  | vload (dst : LocalId) (lane : W) (n : Nat) (a : Addr)
  /-- The inverse of `vload`: store the lanes of `v : vec lane n` at `a`. -/
  | vstore (lane : W) (n : Nat) (a : Addr) (v : Operand)
  /-- A fact the compiler may rely on (v1 §6.4): `cond ≠ 0` here. Never emitted on the
  reference path. The interpreter checks it: `cond = 0` is the **error**
  `assume violated: <origin>` (a compiler or proof bug), never a trap. -/
  | assume (cond : Operand) (origin : String)
  /-- `callee(ctx, 0, count)` (v1 §10): `callee` is a function of this module with parameters
  `(ptr, bv 64, bv 64)` and no results that runs indices `lo .. hi-1`; `count : bv 64`.
  Backends with a runtime may split the range. -/
  | par (callee : String) (ctx : Operand) (count : Operand)
  /-- Copy `n : bv 64` bytes from `src` to `dst`; the ranges do not overlap (v1 §3.2). -/
  | copyBytes (dst src : Addr) (n : Operand)
  /-- Fill `n : bv 64` bytes at `dst` with the low 8 bits of `byte : bv 8`. -/
  | fillBytes (dst : Addr) (byte : Operand) (n : Operand)
  /-- `dsts := callee(args)`. `dsts` match the callee's `results` in number and type. -/
  | call (kind : CallKind) (dsts : List LocalId) (callee : String) (args : List Operand)
  /-- Abort with `reason`. `site` indexes `Module.sites` (SPEC-v2 §8 F1): where the check
  came from. Backends ignore it; only the trust report, `clever checks` and the counting
  build read it. -/
  | trap (reason : TrapReason) (site : Nat)
  | block (label : String) (body : List Inst)
  | loop (label : String) (body : List Inst)
  /-- Condition true iff `cond ≠ 0`. -/
  | ite (cond : Operand) (thenB elseB : List Inst)
  /-- Run the first arm whose keys contain the value of `scrut : bv w`, else `dflt`
  (`Inst.pick`; keys `< 2^w`, distinct). The flat form of a chain of `ite (scrut == k)`. -/
  | switch (scrut : Operand) (w : W) (arms : List (List Nat × List Inst)) (dflt : List Inst)
  | br (label : String)
  /-- Branch iff `cond ≠ 0`. -/
  | brIf (cond : Operand) (label : String)
  | ret (vals : List Operand)
  /-- `dst : ptr` := a fresh zero-filled heap block of `size : bv 64` bytes aligned to `align`
  (≤ 16) (SPEC-v3 §2.4). Traps `outOfMemory` iff `heapUsed + cost(size) > limits.heap`, with
  `cost(s) = alignUp(s, 16) + 16`; otherwise `heapUsed += cost(size)`. -/
  | halloc (dst : LocalId) (size : Operand) (align : Nat)
  /-- Release the heap block that starts at `p` (a live block made by `halloc`):
  `heapUsed -= cost(size)`, and the block becomes inaccessible. Anything else is an
  interpreter **error** (a compiler bug), never a trap. -/
  | hfree (p : Operand)
  /-- Resize a heap block (SPEC-v3 §2.4): `dst : ptr` := a block of `size : bv 64` bytes
  whose first `min(size, size(p))` bytes are those of the block at `p` and whose other bytes
  are **unspecified** (no reader may depend on them; the interpreter makes them zero, a
  `CLEVER_HEAP_POISON` build `0xA5`), and `p` is released. `p` must be a live block made
  by `halloc` or `hrealloc`; `none` releases nothing (a fresh block whose contents are all
  unspecified: `malloc`). Traps `outOfMemory` iff `heapUsed + cost(size) > limits.heap`,
  checked while `p` is still counted: exactly where `halloc(size)` followed by `hfree p`
  traps; otherwise `heapUsed += cost(size) - cost(size(p))`. Backends may resize in place
  (`realloc`). -/
  | hrealloc (dst : LocalId) (p : Option Operand) (size : Operand)
  /-- Open an arena (SPEC-v3 §2.6): `dst : bv 32` := its id (its depth, 1 for the outermost
  open arena). Every block `halloc` (or `hrealloc` of nothing) makes until the matching
  `arenaExit` belongs to it; `hfree` of an arena block has no effect, and `hrealloc` of one
  makes a new block of the same arena (the old one, like a freed one, is released at exit). -/
  | arenaEnter (dst : LocalId)
  /-- Close the arena `a : bv 32`, which must be the innermost open one: `heapUsed -= Σ cost`
  of its blocks, all released at once. Every block of the arena must be dead (freed) by then:
  a live one is an interpreter **error** (a value escaped the arena: a compiler bug). -/
  | arenaExit (a : Operand)
  deriving Repr, BEq, Inhabited

/-- The code `switch _ _ arms dflt` runs when its scrutinee holds `v`: the first arm whose keys
contain `v`, else `dflt`. Every semantics of `switch` (interpreters, `FlowSem`, the proofs'
models) is "`ite`, with the branch chosen by `pick`". -/
def Inst.pick (v : Nat) : List (List Nat × List Inst) → List Inst → List Inst
  | [], d => d
  | (ks, b) :: rest, d => if ks.contains v then b else Inst.pick v rest d

/-- What a switch's default knows of its scrutinee, given that it lies in `[lo, hi]`: it is
none of the keys, so the interval shrinks past keys at either end (`none`: no value is left,
the default is never run). The analyses use it as an `ite` chain's last `else` used the
failed tests (`x != 0`, `!(x < 16)`). -/
def switchDefaultRange (keys : List Nat) (lo hi : Nat) : Option (Nat × Nat) :=
  let lo' := up keys.length lo
  let hi' := down keys.length hi
  if lo ≤ hi && lo' ≤ hi' && hi' ≤ hi then some (lo', hi') else none
where
  up : Nat → Nat → Nat
    | 0, v => v
    | n + 1, v => if keys.contains v then up n (v + 1) else v
  down : Nat → Nat → Nat
    | 0, v => v
    | n + 1, v => if keys.contains v then (if v == 0 then 1 else down n (v - 1)) else v

/-- The code a switch picks is its default or one of its arms. -/
theorem Inst.pick_mem (v : Nat) : ∀ (as : List (List Nat × List Inst)) (d : List Inst),
    Inst.pick v as d = d ∨ ∃ a ∈ as, Inst.pick v as d = a.2
  | [], _ => .inl rfl
  | (ks, b) :: rest, d => by
    unfold Inst.pick; split
    · exact .inr ⟨(ks, b), List.mem_cons_self .., rfl⟩
    · rcases Inst.pick_mem v rest d with h | ⟨a, ha, h⟩
      · exact .inl h
      · exact .inr ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- A property of every arm and of the default holds of the code a switch picks. -/
theorem Inst.pick_of {P : List Inst → Prop} (v : Nat) {as : List (List Nat × List Inst)}
    {d : List Inst} (ha : ∀ a ∈ as, P a.2) (hd : P d) : P (Inst.pick v as d) := by
  rcases Inst.pick_mem v as d with h | ⟨a, hm, h⟩
  · rw [h]; exact hd
  · rw [h]; exact ha a hm

/-- Mapping every arm's code and the default's (keys kept) maps the code picked. -/
theorem Inst.pick_map (g : List Inst → List Inst) (v : Nat) :
    ∀ (as : List (List Nat × List Inst)) (d : List Inst),
    Inst.pick v (as.map fun a => (a.1, g a.2)) (g d) = g (Inst.pick v as d)
  | [], _ => rfl
  | (ks, b) :: rest, d => by
    simp only [List.map, Inst.pick]
    split
    · rfl
    · exact Inst.pick_map g v rest d

/-- What a list function `F` finds in the code a switch picks, it finds in the arms (`FA`,
which concatenates `F` over them) or in the default. -/
theorem Inst.pick_sub {α : Type} (F : List Inst → List α)
    (FA : List (List Nat × List Inst) → List α)
    (hFA : ∀ ks b rest, FA ((ks, b) :: rest) = F b ++ FA rest) (v : Nat) (d : List Inst) :
    ∀ (as : List (List Nat × List Inst)) {x : α}, x ∈ F (Inst.pick v as d) → x ∈ FA as ∨ x ∈ F d
  | [], _, h => .inr h
  | (ks, b) :: rest, x, h => by
    rw [hFA]
    unfold Inst.pick at h
    split at h
    · exact .inl (List.mem_append_left _ h)
    · rcases Inst.pick_sub F FA hFA v d rest h with h | h
      · exact .inl (List.mem_append_right _ h)
      · exact .inr h

/-- A Flow function. `params` are the ids of parameter locals, in order; every local
(parameters included) is declared in `locals`. -/
structure Func where
  name    : String
  params  : List LocalId
  results : List VTy
  locals  : List Local
  body    : List Inst
  /-- Export name (C symbol / wasm export), if exported. -/
  export_ : Option String := none
  /-- The first parameter is a hidden destination pointer for an aggregate result. -/
  sret    : Bool := false
  /-- Marks a hardware-intrinsic reference function (v1 §8). Ignored by the interpreter. -/
  hw      : Option String := none
  /-- Pointer parameters that are `&` borrows: never written through. The C printer
  declares them `const`. (Every pointer parameter not in `aliased` is `restrict`, v1 §3.4.) -/
  readOnly : List LocalId := []
  /-- Pointer parameters whose memory may be written through another pointer during the call
  (v1 §3.4): heap handles passed by value (two of them may be shares of one block, whose count
  both write), borrows of a `Locked<A>` (a member call writes through `&`) and the pointers of
  the runtime helpers. The C printer declares them neither `restrict` nor `const`. -/
  aliased : List LocalId := []
  /-- Parameters that carry secret data (used by `Legalize.checkExportBools` so only
  `Secret<Bool>` parameters skip boundary branches on Wasm, not public `Bool` parameters
  of functions that also take another `Secret` parameter; issue #78). -/
  secretParams : List LocalId := []
  /-- Parameter storage as (pointer, element count, stride). A dynamic
  count may be zero. Even a typed slice can be unaligned at the ABI. -/
  extents : List (LocalId × Operand × Nat) := []
  /-- Exclusive unsigned upper bounds for specific typed loads. Never
  attach to the unchecked load that validates a foreign input. -/
  loadBounds : List (LocalId × Nat) := []
  /-- `inline fun` (v1 §4.7): the optimized pipeline replaces every call by the body. -/
  inline_ : Bool := false
  /-- Never inlined: a backend calls this function by name (the lane body of a GPU warp
  reduction, `Flow.GpuWarp`). -/
  noinline : Bool := false
  /-- `@cold` (SPEC-v3 §6.13): never inlined by the optimizer; `cold, noinline` in C. -/
  cold     : Bool := false
  /-- `@inline(always)` (SPEC-v3 §6.13): `always_inline` in C. -/
  alwaysInline : Bool := false
  /-- `@musttail` (SPEC-v3 §6.13): every call into the function's own recursive group is a
  tail call (`Flow.TailCall`). -/
  musttail : Bool := false
  /-- `@preserve_none` (SPEC-v3 §6.13): `__attribute__((preserve_none))` in native C, where
  the compiler has it; nothing on any other target. -/
  preserveNone : Bool := false
  deriving Repr, BEq, Inhabited

namespace Func

def findLocal? (f : Func) (id : LocalId) : Option Local := f.locals.find? (·.id == id)

def paramTys (f : Func) : List VTy :=
  f.params.map fun id => (f.findLocal? id).map (·.ty) |>.getD .ptr

/-- One more than the largest local id (for allocating fresh locals in rewrites). -/
def nextLocalId (f : Func) : LocalId := f.locals.foldl (fun m l => max m (l.id + 1)) 0

end Func

/-- An imported (`extern`) function. C: an `extern` declaration named `name`;
wasm: import `module`.`name` (module `"env"`). -/
structure Import where
  name    : String
  module  : String := "env"
  params  : List VTy
  results : List VTy
  /-- A C variadic host function (`@variadic(N) extern fun`, issue #57): `some k`, its first
  `k` entries of `params` are the prototype's fixed parameters and the rest go through
  `...`. Only the native C backend uses it (a wasm import has no C varargs). -/
  fixed   : Option Nat := none
  /-- For each parameter passed through `...`: is its Clever type signed? The C backend
  promotes it by that (`(int)(int8_t)x`, not `(int)x` of the unsigned bits). -/
  varSigned : List Bool := []
  deriving Repr, BEq, Inhabited

/-- A read-only constant data segment (folded array/record `const`s). -/
structure DataSeg where
  name  : String
  bytes : Array UInt8
  align : Nat := 16
  deriving Repr, BEq, Inhabited

/-- Compilation targets for `Legalize`. -/
inductive Target where
  | c | wasm | w32 | interp
  deriving Repr, BEq, Inhabited, DecidableEq

namespace Target

def toString : Target → String
  | .c => "c" | .wasm => "wasm" | .w32 => "w32" | .interp => "interp"

instance : ToString Target := ⟨Target.toString⟩

def ofString? : String → Option Target
  | "c" => some .c | "wasm" => some .wasm | "w32" => some .w32 | "interp" => some .interp
  | _ => none

/-- Value types a legalized module for this target may use (see module doc). -/
def supports : Target → VTy → Bool
  | .c, _ => true
  | .interp, _ => true
  | .wasm, .bv w => w == .w32 || w == .w64
  | .wasm, .ptr => true
  | .wasm, .vec .. => false
  | .w32, .bv w => w == .w32
  | .w32, .ptr => true
  | .w32, .vec .. => false

/-- Size of a pointer in bytes on the target (interp uses 8). -/
def ptrBytes : Target → Nat
  | .wasm => 4 | .w32 => 4 | .c => 8 | .interp => 8

end Target

/-- The deterministic resource limits of a program (SPEC-v3 §2.5), in bytes. -/
structure Limits where
  heap  : Nat := 64 * 1024 * 1024
  /-- The real stack the backends reserve where they size one (the wasm shadow stack, the JS
  runtime's stack memory, wasm-c's `-z stack-size`). -/
  stack : Nat := 1024 * 1024
  /-- `@limits(stack = N)` (SPEC-v3 §2.5): the abstract limit the check points compare against
  (`Flow.StackLimit`); `stack` is then at least `8 × N + 1 MiB`. `none`: no abstract limit. -/
  abstractStack : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- `alignUp(s, 16) + 16`: what a heap block of `s` bytes counts against `Limits.heap`
(SPEC-v3 §2.4). Every backend computes exactly this. -/
def heapCost (s : Nat) : Nat := (s + 15) / 16 * 16 + 16

/-- A Flow module. -/
structure Module where
  funcs   : List Func := []
  imports : List Import := []
  datas   : List DataSeg := []
  /-- `none` straight out of Lower; `some t` after `legalize t`. -/
  target  : Option Target := none
  /-- The trap sites (`Inst.trap _ site` indexes this table). -/
  sites   : Array Site := #[]
  /-- The heap and stack limits (SPEC-v3 §2.5); printed into C and wasm as constants. -/
  limits  : Limits := {}
  /-- The functions that handle secret data (SPEC-v1 §9; a `Secret<..>` parameter, result,
  binding or record field, as labelled after `Core.Secrecy`): the C printer erases their
  stack buffers at every return (`--no-zeroize-secrets` turns it off) and, with `--dit`, runs
  the exported ones with the DIT bit set. Set by `Lower`; not part of the Flow cache's
  per-function entries (rebuilt from Core on every build). -/
  secretFns : List String := []
  deriving Repr, BEq, Inhabited

namespace Module

def findFunc? (m : Module) (n : String) : Option Func := m.funcs.find? (·.name == n)
def findImport? (m : Module) (n : String) : Option Import := m.imports.find? (·.name == n)
def findData? (m : Module) (n : String) : Option DataSeg := m.datas.find? (·.name == n)

/-- `(exportName, function)` for every exported function. -/
def exports (m : Module) : List (String × Func) :=
  m.funcs.filterMap fun f => f.export_.map (·, f)

end Module

/-- Message for a construct only the LLVM wasm route can compile. `tests/run.sh` counts a
target as skipped when the compiler fails with this text (SPEC-v1 §2 F6). -/
def notInReference (what : String) : String :=
  s!"{what} is not supported by the reference wasm emitter (use clever wasm)"

/-- The origin of the `assume` that ends a `while` loop's measure probe (SPEC-v2 §5.3,
`Lower` and `Linear.Query`). -/
def measureProbe : String := "measure probe"

/-- Renumber the trap sites of `xs` by `f`. -/
partial def mapSites (f : Nat → Nat) (xs : List Inst) : List Inst := xs.map fun i => match i with
  | .trap r k => .trap r (f k)
  | .block l b => .block l (mapSites f b)
  | .loop l b => .loop l (mapSites f b)
  | .ite c t e => .ite c (mapSites f t) (mapSites f e)
  | .switch s w as d => .switch s w (as.map fun (ks, b) => (ks, mapSites f b)) (mapSites f d)
  | i => i

-- (`siteIds`, `writes` and `reads` fill one array: appending the lists of nested bodies is
-- quadratic in the nesting)
partial def siteIdsInto (acc : Array Nat) (xs : List Inst) : Array Nat :=
  xs.foldl (init := acc) fun acc i => match i with
    | .trap _ k => acc.push k
    | .block _ b | .loop _ b => siteIdsInto acc b
    | .ite _ t e => siteIdsInto (siteIdsInto acc t) e
    | .switch _ _ as d => siteIdsInto (as.foldl (fun acc a => siteIdsInto acc a.2) acc) d
    | _ => acc

/-- The trap sites named in `xs`, in order. -/
def siteIds (xs : List Inst) : List Nat := (siteIdsInto #[] xs).toList

/-- Is `l` the label of a ghost block (SPEC-v2 §1.3: code `Lower` emits only for the
optimizer's fact engines)? -/
def isGhost (l : String) : Bool := (l.splitOn "ghost$").length > 1

/-- Delete the ghost blocks: they exist only for the fact engines. -/
partial def stripGhost (xs : List Inst) : List Inst := xs.filterMap fun i => match i with
  | .block l b => if isGhost l then none else some (.block l (stripGhost b))
  | .loop l b => some (.loop l (stripGhost b))
  | .ite c t e => some (.ite c (stripGhost t) (stripGhost e))
  | .switch s w as d => some (.switch s w (as.map fun (ks, b) => (ks, stripGhost b)) (stripGhost d))
  | i => some i

partial def writesInto (acc : Array LocalId) (xs : List Inst) : Array LocalId :=
  xs.foldl (init := acc) fun acc i => match i with
    | .bin d .. | .not d .. | .zext d .. | .trunc d .. | .sext d .. | .select d .. | .mov d ..
    | .alloca d .. | .dataAddr d .. | .addr d .. | .load d .. | .vload d .. | .halloc d .. | .hrealloc d .. | .arenaEnter d => acc.push d
    | .call _ ds .. | .prim ds .. => acc.appendList ds
    | .block _ b | .loop _ b => writesInto acc b
    | .ite _ t e => writesInto (writesInto acc t) e
    | .switch _ _ as d => writesInto (as.foldl (fun acc a => writesInto acc a.2) acc) d
    | _ => acc

/-- The locals `xs` writes, at any depth, once per write. -/
def writes (xs : List Inst) : List LocalId := (writesInto #[] xs).toList

/-- The operands an address reads. -/
def addrReads (a : Addr) : List Operand := a.base :: a.index.toList

partial def readsInto (acc : Array LocalId) (xs : List Inst) : Array LocalId :=
  xs.foldl (init := acc) fun acc i =>
  let os := match i with
    | .bin _ _ _ a b => [a, b]
    | .not _ _ a | .zext _ _ _ a | .trunc _ _ _ a | .sext _ _ _ a | .mov _ a => [a]
    | .select _ _ c a b => [c, a, b]
    | .addr _ a | .load _ _ a | .memset a .. | .vload _ _ _ a => addrReads a
    | .store _ a v | .vstore _ _ a v => v :: addrReads a
    | .memcpy a b _ => addrReads a ++ addrReads b
    | .copyBytes a b n => n :: addrReads a ++ addrReads b
    | .fillBytes a b n => b :: n :: addrReads a
    | .halloc _ n _ => [n]
    | .hfree p | .arenaExit p => [p]
    | .hrealloc _ p n => n :: p.toList
    | .call _ _ _ vs | .ret vs | .prim _ _ vs => vs
    | .par _ c n => [c, n]
    | .ite c .. | .brIf c _ | .assume c _ | .switch c .. => [c]
    | _ => []
  let acc := os.foldl (fun acc o => match o with | .local id => acc.push id | _ => acc) acc
  match i with
    | .block _ b | .loop _ b => readsInto acc b
    | .ite _ t e => readsInto (readsInto acc t) e
    | .switch _ _ as d => readsInto (as.foldl (fun acc a => readsInto acc a.2) acc) d
    | _ => acc

/-- The locals `xs` reads, at any depth, once per read. -/
def reads (xs : List Inst) : List LocalId := (readsInto #[] xs).toList

partial def calleesOfInto (acc : Array String) (xs : List Inst) : Array String :=
  xs.foldl (init := acc) fun acc i => match i with
    | .call _ _ c _ => acc.push c
    | .block _ b | .loop _ b => calleesOfInto acc b
    | .ite _ t e => calleesOfInto (calleesOfInto acc t) e
    | .switch _ _ as d => calleesOfInto (as.foldl (fun acc a => calleesOfInto acc a.2) acc) d
    | _ => acc

/-- The callees named in `xs`, in order. -/
def callees (xs : List Inst) : List String := (calleesOfInto #[] xs).toList

/-- A function of `m` that can call itself (directly or through others), if any: recursion
(SPEC-v3 §3.7), which the frozen reference wasm emitter does not support. -/
partial def Module.recursiveFunc? (m : Module) : Option String := Id.run do
  let names := m.funcs.map (·.name)
  let succ : Std.HashMap String (List String) :=
    m.funcs.foldl (fun h f => h.insert f.name ((callees f.body).filter names.contains)) {}
  -- depth-first search with colours: 1 = on the stack, 2 = finished; a back edge is a cycle
  let mut colour : Std.HashMap String Nat := {}
  for root in names do
    if colour.contains root then continue
    let mut stack : List (String × List String) := [(root, succ.getD root [])]
    colour := colour.insert root 1
    while true do
      match stack with
      | [] => break
      | (v, []) :: rest => colour := colour.insert v 2; stack := rest
      | (v, w :: ws) :: rest =>
        stack := (v, ws) :: rest
        match colour.get? w with
        | some 1 => return some w
        | some _ => pure ()
        | none =>
          colour := colour.insert w 1
          stack := (w, succ.getD w []) :: stack
  return none

/-- An expansion instruction (`Prim.expand?`) as the Flow instruction it stands for. -/
def xinst : Prim.XInst → Inst
  | .bin d op w a b => .bin d op w a b
  | .not d w a => .not d w a
  | .zext d f t a => .zext d f t a
  | .trunc d f t a => .trunc d f t a
  | .select d ty c a b => .select d ty c a b
  | .mov d s => .mov d s

end Clever.Flow
