import Std.Data.HashMap
import Std.Data.HashSet
import Clever.Par
import Clever.Core.Core
import Clever.Core.Strings
import Clever.Core.ParOutline
import Clever.Core.Walk
import Clever.Flow.IR
import Clever.Flow.ParThunk
import Clever.Flow.Heap
import Clever.Flow.Atomic
import Clever.Flow.Locked
import Clever.Flow.HeapEnum
import Clever.Flow.Coro
import Clever.Flow.ExpandCost
import Clever.Flow.StackLimit

/-!
# Clever.Flow.Lower — typed Core → Flow

Owner: lowering component. Target-independent: the result uses any widths (`bv 1 … bv 128`)
and has `Module.target = none`. Only the **exact** typing forms of `IR.lean` are produced.

## Storage of Core bindings
* own scalar parameters and immutable scalar `val`s: plain operands (a temp or an immediate);
* `var` scalars: a *slot* (mutable local). Reading one yields the slot itself; wherever a later
  evaluation step could overwrite it before the value is used (a later operand containing a
  call or a block), the value is first copied into a temp ("snapshot");
* aggregates (`let` of an array/record, any by-value aggregate parameter) and every `&`/`&mut`
  parameter: memory, addressed by a `ptr` local;
* `Unit` values do not exist at all (no local, no parameter, no result), whatever their mode.

## Calling convention (see `IR.lean`)
* aggregate by-value argument: the caller `alloca`s a fresh copy and passes its address;
* `&p` / `&mut p` of a memory place: the address of the place;
* `&x` of a scalar that lives in a local (or an immediate / scalar `const`): the caller stores the
  current value in a fresh `alloca` and passes its address (read-only, so copying is exact);
* `&mut x` of a scalar `var` slot: copy-in / copy-out through a fresh `alloca`; the slot is
  reloaded right after the call (the borrow is exclusive and cannot escape, so this is exact);
* `refTemp e`: `e` is evaluated into a fresh `alloca` (scalars too);
* aggregate results: hidden first parameter (`sret`). The destination passed by a caller never
  aliases anything the callee can read (fresh `let` storage or a temp), so callees build their
  result in place.

## Memory
All `alloca`s and the `dataAddr`s of aggregate `const`s are hoisted into a prologue at the start
of the function body (one per static program point, zero-filled once per call). A temporary is
dead by the time its program point executes again, so re-use across loop iterations is safe.
Layouts come from `Core.Ty.sizeOf` / `alignOf` / `fieldOffsets`.

## Checks (Core invariant 7: Lower never decides elision)
* `+` : `r = add a b; trap overflow if r <u a`
* `-` : `trap overflow if a <u b; r = sub a b`
* `*` (w ≤ 64): `trap overflow if mulhi_u a b ≠ 0; r = mul a b`;
  (w = 128): `r = mul a b; if a ≠ 0 { trap overflow if udiv r a ≠ b }` (no `mulhiU w128`)
* `/ %`: `trap divByZero if b = 0`
* `<< >>`: `trap badShift if b ≥u w`
* checked index `i` into `Array<_, n>`: `trap outOfBounds if i ≥u n` (omitted when `n ≥ 2^width(i)`,
  where it can never fail)
A trap is emitted as `ite c [trap r] []`.
-/

namespace Clever.Flow.Lower

open Clever.Core (Ty Width Value RecordEnv)

/-- Core width ↦ Flow width. -/
def wOf : Width → W
  | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64 | .w128 => .w128

/-- Flow width of a scalar non-`Unit` Core type (`Bool` ↦ `w1`). -/
def scalarW? : Ty → Option W
  | .bool => some .w1
  | .uint w | .sint w | .float w _ => some (wOf w)
  | _ => none

/-- Flow type of a Core value that lives in a local: `Bool`, `U*`, `Vec`, and the handle
of a heap value (`Buf<T>`, SPEC-v3 §2.4: a pointer to its block). -/
def valTy? : Ty → Option VTy
  | .vec l n => some (.vec (wOf l) n)
  | .buf _ | .rawPtr => some .ptr
  | t => (scalarW? t).map VTy.bv

/-- How a Core binding is stored. -/
inductive Binding where
  /-- Immutable scalar value (`none` for `Unit`). -/
  | val (op : Option Operand)
  /-- `var` scalar (or `Vec`) in a slot. `w` is the width of a scalar; it is unused for a
  `Vec`, which can never be borrowed. -/
  | slot (id : LocalId) (w : W)
  /-- In memory at this pointer (aggregates, borrowed parameters). -/
  | mem (ptr : Operand)
  /-- A slice parameter: pointer to the first element and element count (`bv 64`). -/
  | slice (ptr len : Operand)
  deriving Inhabited

/-- Result of evaluating a `Core.Place`. -/
inductive Loc where
  | val (op : Option Operand)
  | slot (id : LocalId) (w : W)
  | mem (a : Addr)
  deriving Inhabited

/-- A place as a variable and record field names. -/
abbrev CowKey := List String

/-- One place is a prefix of the other: changing one may change the other. -/
def cowRelated (a b : CowKey) : Bool := a.isPrefixOf b || b.isPrefixOf a

/-- What a piece of code may kill: every key related to one of `keys`, or everything.

`keys` is kept an antichain under `isPrefixOf` (no key extends another), and empty once
`top` holds. That loses nothing: when `k₁` is a prefix of `k₂`, every key related to `k₂` is
related to `k₁` (`hits` answers the same), and a key of length one is never dropped. It keeps
kill sets small: a call copies its callee's kills into the caller (`cowCall`), so without it
the same `st.field` keys of a `&mut` record threaded through hundreds of helpers multiplied
down the call graph (11-30 GB in `cowSummaries` for a large JIT dispatcher, 0.3.0). -/
structure CowKill where
  top : Bool := false
  keys : List CowKey := []
  deriving Inhabited

def CowKill.add (k : CowKill) (key : CowKey) : CowKill :=
  if k.top || k.keys.any (·.isPrefixOf key) then k
  else { k with keys := key :: k.keys.filter (!key.isPrefixOf ·) }
def CowKill.union (a b : CowKill) : CowKill :=
  if a.top || b.top then { top := true } else b.keys.foldl CowKill.add a
def CowKill.hits (k : CowKill) (key : CowKey) : Bool := k.top || k.keys.any (cowRelated key)

/-- A function's copy-on-write summary (above). Keys start with a parameter name. -/
structure CowSum where
  top : Bool := false
  kills : List CowKey := []
  est : List CowKey := []
  deriving Inhabited

structure Ctx where
  env    : RecordEnv
  funcs  : Std.HashMap String Core.Func
  consts : Std.HashMap String Core.Const
  sret   : Option Operand := none
  fname  : String := ""
  /-- Expand small literal loops to expose fixed array accesses to Optimize. -/
  unroll : Bool := false
  /-- With `unroll`, expand only innermost loops (wasm: outer round loops stay rolled, so
  the module does not grow by the product of the trip counts). -/
  unrollInnermost : Bool := false
  /-- The estimated size of every `inline fun` (`ExpandCost.inlineCosts`). -/
  inlineCost : Std.HashMap String Nat := {}
  /-- Estimated call cost of every module function (`ExpandCost.callCosts`). -/
  callCost : Std.HashMap String Nat := {}
  /-- `@unroll` / `@rolled` by the position of the `for` (SPEC-v2 §7.2). -/
  loopHints : Std.HashMap Clever.Pos ExpandCost.Hint := {}
  /-- Emit `Inst.assume` (the optimized pipeline, SPEC-v1 §6.4): the usable `requires`
  conjuncts at the start of an `f$impl`, and after a call the usable conjuncts of the
  callee's `ensures` clauses listed in `proven`. Never set on the reference path. -/
  assumes : Bool := false
  /-- `(function, k, key)` for every `ensures` clause accepted as proven (`--use-proofs`:
  a manifest entry with `status: proven` whose key matches the code being compiled). -/
  proven : List (String × Nat × String) := []
  /-- `(function, k)` for every loop invariant (`Func.loopInvs`) Clever's kernel proved, with
  its start on every path, for exactly this source (`Proof.accepted`: the entries whose key
  starts with `invariant `). -/
  provenInvs : List (String × Nat) := []
  /-- In the body of a function: its proven loop invariants, by the position of the loop, with
  the origin the assumptions name. At the start of each pass the invariant holds (its start
  and step laws, checked by the kernel, say that it is true, without a trap, at every loop
  head), so its conjuncts are ghost code there (`assumeInvariant`). -/
  loopInvsHere : List (Clever.Pos × Core.Expr × String) := []
  /-- The label a `break` branches to: the exit of the innermost loop (SPEC-v2 §5.3). -/
  brk : Option String := none
  /-- The recursive group of the function being lowered (`Core.Func.recGroup`, SPEC-v3
  §3.7): a call to a member is guarded by the measure check. -/
  recGroup : List String := []
  /-- The function's own `decreases` measure, evaluated once on entry (its parameters are
  immutable), with each component's width. -/
  measure : List (Operand × W) := []
  /-- The number of heap scopes (`St.heapScopes`) open at the innermost loop's body: a
  `break` drops the ones above it (SPEC-v3 §2.3). -/
  brkScopes : Nat := 0
  /-- Lowering the body of a `par for (i, c in X.chunks(n))` region: every `Buf` source
  was made unique before the region (`parChunkSources`), so a writable view of a `Buf`
  here does not check its count again (that check would store the handle from several
  threads at once, SPEC-v3 §2.3). -/
  parUniqueBufs : Bool := false
  /-- With `assumes`: the `Buf` variables whose length no code of an enclosing loop (or of
  the function's body, for a parameter) can change (`stableBufs`), each with its length
  loaded at that loop's entry in ghost code. Every load of such a variable's length inside
  is followed by the ghost `assume(len == bound)`, so a `b[i]` under
  `for (i in lo until b.len)` or `while (i < b.len)`, or one a `requires … <= b.len` bounds,
  loses its bounds check. The ghost code is gone before C, wasm or JS is emitted. -/
  stableLens : List (String × Operand) := []
  /-- The data segment of each `Bytes` literal, by contents (SPEC-v3 §2.3: immortal). -/
  lits : List (List Nat × String) := []
  /-- `lits` by contents: a body looks up one for each literal it uses. -/
  litNames : Std.HashMap (List Nat) String := {}
  /-- The heap enums and cell types of the module, numbered (`Flow/HeapEnum.lean`). -/
  heapTb : HeapEnum.Tables := { env := [], heap := [], cells := [] }
  /-- `-g` (SPEC-v3 §6.6): wrap each statement's code in a block labelled `line$N$k` (`N`
  its line), which the C printer precedes with `#line N "file"`. -/
  debugLines : Bool := false
  /-- Copy-on-write facts are used (the optimized pipeline, not a `suspend` function): a
  write to a `Buf` place another write already made unique skips the check (below). -/
  cowOn : Bool := false
  /-- The copy-on-write summary of every function (`cowSummaries`). -/
  cowSums : Std.HashMap String CowSum := {}
  /-- Inside a statement: everything the enclosing statements may kill. No fact on such a
  place is added (`none`: outside every statement, none is added at all). -/
  cowPoison : Option CowKill := none
  /-- Scalar local variables captured by `&mut` in a `$spawn` call in this function: kept in
  memory (frame-promoted `alloca`) so writes by the spawned task are observed after the scope
  ends instead of being lost to a premature copy-out at spawn time. -/
  spawnMutVars : Std.HashSet String := {}

mutual
/-- Does a `break` in these statements (or their expression blocks) leave the loop whose body
they are, i.e. one not inside a nested loop? -/
partial def stmtsBreak (ss : List Core.Stmt) : Bool := ss.any fun
  | .brk _ => true
  | .forRange _ _ _ lo hi _ => exprBreaks lo || exprBreaks hi
  | .forChunks _ _ _ srcs _ => srcs.any fun s => Core.foldPlace blockBreaks false s.src
  | .while _ c m _ => exprBreaks c || m.any exprBreaks
  | .let _ _ _ _ e | .assign _ _ e | .ret _ e | .expr _ e | .letTuple _ _ e => exprBreaks e

partial def blockBreaks (b : Bool) : Core.Expr → Bool
  | .block _ ss _ => b || stmtsBreak ss
  | _ => b

partial def exprBreaks (e : Core.Expr) : Bool := Core.foldExpr blockBreaks false e
end

mutual
/-- Does any statement (or nested expression block) contain a `for` loop? -/
partial def stmtsHaveLoop (ss : List Core.Stmt) : Bool := ss.any fun
  | .forRange .. | .forChunks .. | .while .. => true
  | .let _ _ _ _ e | .assign _ _ e | .ret _ e | .expr _ e | .letTuple _ _ e => exprHasLoop e
  | .brk _ => false

partial def exprHasLoop : Core.Expr → Bool
  | .block _ ss r => stmtsHaveLoop ss || exprHasLoop r
  | .ite _ c t e => exprHasLoop c || exprHasLoop t || exprHasLoop e
  | .unary _ _ a | .cast _ _ a | .field _ a .. | .arrayRepeat _ a _ => exprHasLoop a
  | .binary _ _ _ a b | .index _ _ a b _ => exprHasLoop a || exprHasLoop b
  | .intrinsic _ _ es | .record _ _ es | .arrayLit _ es | .prim _ _ es | .tuple _ es =>
    es.any exprHasLoop
  -- `fill` of a wide element type is a loop
  | .sliceOp _ _ op _ es _ => op == .fill || es.any exprHasLoop
  | .call _ _ _ args => args.any fun
    | .val e | .refTemp e => exprHasLoop e
    | _ => false
  | _ => false
end

/-- A lowered `par(gpu) for` (SPEC-v1 §10.5). Lower emits it as the sequential chunk loop
`block exit [loop loop [...]]` of §3.3, which is its meaning on every target; this record
lets `Flow.GpuKernel` find that loop again and outline its body for the Metal path. -/
structure GpuLoop where
  /-- The Flow function that contains the loop. -/
  func : String := ""
  /-- Label of the `block` around the loop, and of the `loop`. -/
  exit : String
  loop : String
  pos  : Clever.Pos
  /-- Per source, in order: is the chunk a `&mut` borrow? -/
  writable : List Bool
  /-- The extent of every pointer parameter of `func` (SPEC-v3 §5.3, read-only captures):
  `(pointer, units, bytes per unit)`; a slice's units are its length local, an aggregate's
  `imm 1` with its size. -/
  extents : List (LocalId × Operand × Nat) := []
  deriving Repr, Inhabited

structure St where
  /-- What is left of the function's expansion budget (`ExpandCost.funcBudget`). -/
  unrollLeft : Nat := ExpandCost.funcBudget
  locals   : Array Local := #[]
  prologue : Array Inst := #[]
  code     : Array Inst := #[]
  labels   : Nat := 0
  vars     : Std.HashMap String Binding := {}
  varSlots : Std.HashSet LocalId := {}
  dataPtrs : Std.HashMap String LocalId := {}
  /-- Origins of the assumptions emitted (for the trust report). -/
  assumed  : Array String := #[]
  /-- `(law, reason)` for proven `ensures` conjuncts that are not usable as assumptions. -/
  notUsed  : Array (String × String) := #[]
  /-- Thunks of the `par for` loops of this function (`Flow/ParThunk.lean`). -/
  thunks   : Array Func := #[]
  /-- Trap sites created so far (SPEC-v2 §8 F1), numbered from 0 within this function and
  its thunks; `lowerProgramWith` renumbers them into `Module.sites`. -/
  sites    : Array Site := #[]
  /-- Position and text of the statement or expression whose checks are being emitted. -/
  here     : Pos × String := ({}, "")
  /-- Lowering a `requires` clause as ghost code (SPEC-v2 §1.3): its guards become
  assumptions, since the checking wrapper already trapped on any of them. -/
  ghost    : Bool := false
  /-- The `par(gpu) for` loops lowered so far (`GpuLoop.func` is filled in by `lowerFunc`). -/
  gpuLoops : Array GpuLoop := #[]
  /-- Extents of the pointer parameters (`GpuLoop.extents`). -/
  ptrExtents : Array (LocalId × Operand × Nat) := #[]
  loadBounds : Array (LocalId × Nat) := #[]
  /-- The cells (8-byte stack slots holding a handle) of the heap values bound in each open
  scope, innermost scope first, each in declaration order (SPEC-v3 §2.3: dropped at the
  end of the scope in reverse order). A heap enum's entry names the function that drops
  the value at its address (`Flow/HeapEnum.lean`); a handle's entry has none. -/
  heapScopes : List (Array (Operand × Option String)) := []
  /-- The field of each by-value or `&` parameter of a value class with `requires`, loaded
  once at entry (SPEC-v3 §1.2): `p.v` reads this local, so the invariant, assumed as ghost
  code on it, is a fact about every read (the parameter's memory is never written). -/
  vcFields : Std.HashMap String Operand := {}
  /-- The `Buf` places whose block is unique or empty here (copy-on-write facts). -/
  cowFacts : List CowKey := []
  /-- The `Buf` variables whose length is known here (`val b = Buf<T>.zeros(n)`: `n`), each
  with an operand that never changes (PERF-CG-12). Kept by `lenScope` alone, statement by
  statement, and used by `assumeStableLen`. -/
  lenFacts : List (String × Operand) := []
  /-- The length of the last block `zeros(n)` allocated, for `lenScope`. -/
  lastZeros : Option Operand := none

abbrev M := ReaderT Ctx (StateT St (Except String))

instance {α : Type} : Inhabited (M α) := ⟨throw "Lower: internal error"⟩

def fail {α : Type} (msg : String) : M α := do
  throw s!"Lower: in function `{(← read).fname}`: {msg}"

def fresh (ty : VTy) (name : String := "t") (mutable : Bool := false) : M LocalId := do
  let s ← get
  let id := s.locals.size
  set { s with locals := s.locals.push { id, name, ty, mutable } }
  pure id

def emit (i : Inst) : M Unit := modify fun s => { s with code := s.code.push i }

/-- Run `k` with an empty instruction buffer; return what it emitted. The code may run
conditionally, repeatedly or elsewhere: afterwards only the copy-on-write facts that held
before and still hold are kept (`cowFacts`). -/
def collect {α : Type} (k : M α) : M (α × List Inst) := do
  let saved := (← get).code
  let facts := (← get).cowFacts
  modify fun s => { s with code := #[] }
  let r ← k
  let body := (← get).code
  modify fun s => { s with code := saved, cowFacts := facts.filter s.cowFacts.contains }
  pure (r, body.toList)

/-- `collect` of code that is emitted right away, in place, and entered only at its start
(a block that only wraps it): its facts are kept. -/
def collectSeq {α : Type} (k : M α) : M (α × List Inst) := do
  let saved := (← get).code
  modify fun s => { s with code := #[] }
  let r ← k
  let body := (← get).code
  modify fun s => { s with code := saved }
  pure (r, body.toList)

/-- Forget the copy-on-write facts `k` may kill. -/
def cowKill (k : CowKill) : M Unit :=
  modify fun s => { s with cowFacts := s.cowFacts.filter (!k.hits ·) }

/-- Is the block of place `key` known to be unique (or empty)? -/
def cowKnown (key : Option CowKey) : M Bool := do
  let some key := key | return false
  unless (← read).cowOn do return false
  if (← get).ghost then return false
  return (← get).cowFacts.contains key

/-- The block of place `key` was just made unique (or is empty): a fact, unless an
enclosing statement may kill it. -/
def cowAdd (key : Option CowKey) : M Unit := do
  let some key := key | return
  unless (← read).cowOn do return
  if (← get).ghost || (← read).parUniqueBufs then return
  let some poison := (← read).cowPoison | return
  if poison.hits key then return
  modify fun s => { s with cowFacts := if s.cowFacts.contains key then s.cowFacts else key :: s.cowFacts }

def newLabel (pfx : String) : M String := do
  let s ← get
  set { s with labels := s.labels + 1 }
  pure s!"{pfx}{s.labels}"

/-- The first source position inside `e`, in source order (Core keeps positions on the nodes
that can trap or call): the line of an expression body or a block's tail value under `-g`. -/
def firstPos? (e : Core.Expr) : Option Pos :=
  Core.foldExpr (fun acc x => if acc.isSome then acc else
    let p? : Option Pos := match x with
      | .binary _ p .. | .call _ p .. | .index _ p .. | .sliceOp _ p .. | .unwrapFail _ p => some p
      | _ => none
    p?.filter (!·.isNone)) none e

/-- `-g` (SPEC-v3 §6.6, §6.9): `k`, the code of an expression body or of a block's tail value
`e`, in a block labelled with `e`'s line, as `stmt` wraps a statement, so that a trap in
`fun f(x) = x * x` maps to its line. A tail that is a block has its own statements. `dflt`:
the line when nothing in `e` has a position (a conversion such as `x.checkedU8()`); an
expression body gives its function's. -/
def atLine {α : Type} (e : Core.Expr) (k : M α) (dflt : Pos := {}) : M α := do
  if !(← read).debugLines || e matches .block .. then return ← k
  let p := (firstPos? e).getD dflt
  if p.isNone then return ← k
  let lab ← newLabel s!"line${p.line}$"
  let (r, body) ← collectSeq k
  emit (.block lab body)
  pure r

def bindVar (n : String) (b : Binding) : M Unit :=
  modify fun s => { s with vars := s.vars.insert n b, vcFields := s.vcFields.erase n }

def localTy (id : LocalId) : M VTy := do
  match (← get).locals[id]? with
  | some l => pure l.ty
  | none => fail s!"unknown local {id}"

def wOfTy (t : Ty) : M W :=
  match scalarW? t with
  | some w => pure w
  | none => fail s!"expected a scalar type, got {t}"

/-- Flow type of a value type (`Bool`, `U*`, `Vec`). -/
def vtyOf (t : Ty) : M VTy :=
  match valTy? t with
  | some v => pure v
  | none => fail s!"expected a scalar or Vec type, got {t}"

/-- Zero-extend an index of width `w` to `bv 64` (for comparisons with a slice length). -/
def zext64 (o : Operand) (w : W) : M Operand := do
  if w == .w64 then pure o
  else match o with
    | .imm _ n => pure (.imm .w64 n)
    | _ =>
      let d ← fresh (.bv .w64) "ix"
      emit (.zext d w .w64 o)
      pure (.local d)

def need (o : Option Operand) : M Operand :=
  match o with
  | some o => pure o
  | none => fail "expected a value, got Unit"

/-- `dst := a op_w b` into a fresh temp (`bv 1` for comparisons). -/
def bin (op : BinOp) (w : W) (a b : Operand) (name : String := "t") : M Operand := do
  let d ← fresh (if op.isComparison then .bv .w1 else .bv w) name
  emit (.bin d op w a b)
  pure (.local d)

/-- Record that a branch on `o` is expected to find `v` (`likely` / `unlikely`, SPEC-v3 §6.13).
The hint goes on the local that holds the condition; a variable of the program (which other
branches may read) is copied first. Two hints that disagree cancel. -/
def hinted (v : Bool) (o : Operand) : M Operand := do
  let .local id := o | return o
  let s ← get
  let some l := s.locals[id]? | return o
  if l.mutable && s.varSlots.contains id then
    let d ← fresh l.ty "hint"
    emit (.mov d o)
    modify fun s => { s with locals := s.locals.modify d ({ · with hint := some v }) }
    return .local d
  let h := match l.hint with
    | none => some v
    | some u => if u == v then some v else none
  set { s with locals := s.locals.modify id ({ · with hint := h }) }
  return o

/-- The hints of negated conditions: `d := not c` expects the opposite of `c`. -/
partial def negHints (xs : List Inst) (ls : Array Local) : Array Local :=
  xs.foldl (fun ls i => match i with
    | .not d .w1 (.local c) =>
      match (ls[c]?).bind (·.hint) with
      | some v => ls.modify d fun l => if l.hint.isNone then { l with hint := some !v } else l
      | none => ls
    | .block _ b | .loop _ b => negHints b ls
    | .ite _ t e => negHints e (negHints t ls)
    | _ => ls) ls

/-- A fresh trap site for a check with reason `r` at the current position (`St.here`). -/
def newSite (r : TrapReason) : M Nat := do
  let s ← get
  set { s with sites := s.sites.push { pos := s.here.1, text := s.here.2, reason := r } }
  pure s.sites.size

/-- `trap r` with a fresh site. -/
def trapNow (r : TrapReason) : M Unit := do
  if (← get).ghost then return
  emit (.trap r (← newSite r))

def trapIf (c : Operand) (r : TrapReason) : M Unit := do
  if (← get).ghost then
    -- ghost code: the check passed in the wrapper, so its negation holds here
    let s ← get
    let id := s.locals.size
    set { s with locals := s.locals.push { id, name := "ghost", ty := .bv .w1 } }
    emit (.not id .w1 c)
    emit (.assume (.local id) "ghost")
    return
  emit (.ite c [.trap r (← newSite r)] [])

/-- Run `k` with `here` set to `(pos, text)` (when `pos` is a real position). -/
def atSite {α : Type} (pos : Pos) (text : String) (k : M α) : M α := do
  if pos.isNone then return (← k)
  let saved := (← get).here
  modify fun s => { s with here := (pos, text) }
  let r ← k
  modify fun s => { s with here := saved }
  pure r

/-- The size of a `t` in memory. A type without a layout is an error here and never a size
of 0, which would lay the value over its neighbours (issue #94). -/
def sizeOf (t : Ty) : M Nat := do
  let env := (← read).env
  let inner := match t with | .buf e => e | t => t
  if let some u := Core.Ty.noLayout? env inner then
    fail s!"internal error: no memory layout for type {u}{if u == t then "" else s!" (in {t})"}"
  pure (Core.Ty.sizeOf env t)
def alignOf (t : Ty) : M Nat := do pure (max 1 (Core.Ty.alignOf (← read).env t))

/-- Fresh zero-filled stack memory for a value of type `t` (hoisted to the prologue). -/
def allocaTy (t : Ty) (name : String := "tmp") : M Operand := do
  let size ← sizeOf t
  let al ← alignOf t
  let d ← fresh .ptr name
  modify fun s => { s with prologue := s.prologue.push (.alloca d size al) }
  pure (.local d)

/-- Address of an aggregate `const`'s data segment (one `dataAddr` per function). -/
def dataPtr (name : String) : M Operand := do
  match (← get).dataPtrs[name]? with
  | some id => pure (.local id)
  | none =>
    let d ← fresh .ptr name
    modify fun s => { s with prologue := s.prologue.push (.dataAddr d name),
                             dataPtrs := s.dataPtrs.insert name d }
    pure (.local d)

def materialize (a : Addr) : M Operand := do
  if a.index.isNone && a.offset == 0 then pure a.base
  else
    let d ← fresh .ptr "p"
    emit (.addr d a)
    pure (.local d)

def addOffset (a : Addr) (k : Nat) : Addr := { a with offset := a.offset + k }

def indexAddr (a : Addr) (i : Operand) (scale : Nat) : M Addr := do
  if a.index.isNone then pure { a with index := some i, scale }
  else
    let p ← materialize a
    pure { base := p, index := some i, scale }

/-- Copy a `var` slot into a temp so that later writes to the slot do not affect it. -/
def stabilize (o : Operand) : M Operand := do
  match o with
  | .local id =>
    if (← get).varSlots.contains id then
      let ty ← localTy id
      let d ← fresh ty "snap"
      emit (.mov d o)
      pure (.local d)
    else pure o
  | _ => pure o

def valueOperand : Value → Option Operand
  | .bool b => some (.imm .w1 (if b then 1 else 0))
  | .uint w n | .sint w n | .float w n => some (.imm (wOf w) n)
  | _ => none

def constOperand (n : String) : M (Option Operand) := do
  match (← read).consts[n]? with
  | none => fail s!"unknown const {n}"
  | some c =>
    if c.ty.isUnit then pure none
    else match valueOperand c.value with
      | some o => pure (some o)
      | none => fail s!"const {n} is not a scalar"

def fieldOffs (rname : String) : M (List Nat) := do
  let env := (← read).env
  match env.find? rname with
  | some d => pure (Core.fieldOffsets env d)
  | none => fail s!"unknown record {rname}"

def fieldOff (rname : String) (idx : Nat) : M Nat := do
  pure ((← fieldOffs rname).getD idx 0)

/-- The definition of a sum type (SPEC-v3 §1.3). -/
def enumDef (t : Ty) : M Core.DataDef := do
  match (← read).env.enumDef? t with
  | some d => pure d
  | none => fail s!"unknown enum {t}"

/-- Byte offset of field `k` of variant number `v` of the sum type `t`. -/
def variantFieldOff (t : Ty) (v k : Nat) : M Nat := do
  let d ← enumDef t
  let some vd := d.variants[v]? | fail s!"{t} has no variant number {v}"
  pure ((Core.variantFieldOffsets (← read).env d vd).getD k 0)

/-- Address of field `k` of variant `v` of the sum type `t` whose value is at `a`: in place,
or for a boxed field (SPEC-v3 §1.7 D4) the value inside its cell. -/
def variantFieldAddr (a : Addr) (t : Ty) (v k : Nat) : M Addr := do
  let d ← enumDef t
  let some vd := d.variants[v]? | fail s!"{t} has no variant number {v}"
  let fa := addOffset a ((Core.variantFieldOffsets (← read).env d vd).getD k 0)
  if (vd.fields[k]?.map (·.boxed)).getD false then
    let c ← fresh .ptr "cell"
    emit (.load c .w64 fa)
    pure { base := .local c, offset := Heap.offData }
  else pure fa

def loadTy (t : Ty) (a : Addr) : M (Option Operand) := do
  match valTy? t with
  | some (.bv w) =>
    let d ← fresh (.bv w) "ld"
    emit (.load d w a)
    pure (some (.local d))
  | some (.vec l n) =>
    let d ← fresh (.vec l n) "vld"
    emit (.vload d l n a)
    pure (some (.local d))
  | some .ptr =>
    let d ← fresh .ptr "hd"
    emit (.load d .w64 a)
    pure (some (.local d))
  | _ => if t.isUnit then pure none else fail s!"load of aggregate type {t}"

def storeTy (t : Ty) (a : Addr) (v : Option Operand) : M Unit := do
  match valTy? t, v with
  | some (.bv w), some v => emit (.store w a v)
  | some (.vec l n), some v => emit (.vstore l n a v)
  | some .ptr, some v => emit (.store .w64 a v)
  | some _, none => fail "store of a missing value"
  | _, _ => if t.isUnit then pure () else fail s!"store of aggregate type {t}"

def boundsCheck (i : Operand) (iw : W) (len : Nat) : M Unit := do
  if len ≥ iw.modulus then pure ()
  else
    let c ← bin .uge iw i (.imm iw len) "oob"
    trapIf c .outOfBounds

/-- Dummy value for a point that was just made unreachable by a `trap`. -/
def dummy (t : Ty) : M (Option Operand) := do
  match valTy? t with
  | some (.bv w) => pure (some (.imm w 0))
  -- there is no vector immediate: a temp that is never written (the point is unreachable)
  | some vt => do pure (some (.local (← fresh vt "dead")))
  | none => if t.isUnit then pure none else fail s!"dummy of aggregate type {t}"

/-! ### Heap values (SPEC-v3 §2.3, §2.4)

A heap value is a handle (a `ptr` to its block, `Flow/Heap.lean`). Every binding of one
(a `val`/`var`, a by-value parameter) lives in an 8-byte *cell* on the stack, so that a
move can leave the shared empty block behind (whose drop is a no-op) and `&mut` borrows
can pass the cell's address. Each cell is dropped at the end of its scope, in reverse
order; `return` drops every open scope, `break` the scopes of the loop body. -/

/-- The shared empty block (`Buf<T>()`). -/
def emptyBlock : M Operand := dataPtr Heap.emptySeg

/-- `drop(h)`. -/
def dropHandle (h : Operand) : M Unit := emit (.call .direct [] Heap.dropFn [h])

/-- The handle held by a cell. -/
def cellHandle (cell : Addr) : M Operand := do
  let d ← fresh .ptr "hd"
  emit (.load d .w64 cell)
  pure (.local d)

/-- The drop function of the entry an arena puts first in its scope (SPEC-v3 §2.6): not a
function; dropping the entry (its operand the arena's id) is `Inst.arenaExit`, so it comes
after every drop of the scope and runs on every `return` / `break` that leaves the arena. -/
def arenaExitMark : String := "$arenaExit"

/-- Drop the cells of one scope, last declared first. -/
def dropCells (cells : Array (Operand × Option String)) : M Unit := do
  for (c, fn) in cells.reverse do
    match fn with
    | none => dropHandle (← cellHandle { base := c })
    | some f =>
      if f == arenaExitMark then emit (.arenaExit c)
      else emit (.call .direct [] f [c])

/-- Register `entry` in the innermost heap scope. -/
def pushCell (entry : Operand × Option String) : M Unit :=
  modify fun s => { s with heapScopes := match s.heapScopes with
    | sc :: rest => sc.push entry :: rest
    | [] => [#[entry]] }

/-- Run `k`, which registers cells in the innermost heap scope; the cells it registered. -/
def parked (k : M Unit) : M (List Operand) := do
  let n := ((← get).heapScopes.headD #[]).size
  k
  let sc := (← get).heapScopes.headD #[]
  pure ((sc.extract n sc.size).toList.map (·.1))

/-- Take the cells `cells` out of the innermost heap scope: their values have a new owner. -/
def unpark (cells : List Operand) : M Unit := do
  if cells.isEmpty then return
  modify fun s => { s with heapScopes := match s.heapScopes with
    | sc :: rest => sc.filter (fun (c, _) => !cells.contains c) :: rest
    | [] => [] }

/-- The generated drop and share functions of the heap enum `t`. -/
def heapEnumFns (t : Ty) : M (String × String) := do
  let tb := (← read).heapTb
  unless tb.heap.contains t do fail s!"no drop function for the heap enum {t}"
  let i := tb.idx t
  pure (HeapEnum.dropName i, HeapEnum.shareName i)

/-- Open a heap scope, run `k`, drop the scope's cells (unless control cannot reach the end,
which the caller knows) and close it. -/
def withHeapScope {α : Type} (k : M α) : M α := do
  modify fun s => { s with heapScopes := #[] :: s.heapScopes }
  let r ← k
  let st ← get
  let cells := st.heapScopes.headD #[]
  set { st with heapScopes := st.heapScopes.drop 1 }
  dropCells cells
  pure r

/-- `arena { .. }` (SPEC-v3 §2.6): open an arena, run `k` (the body) in a heap scope of its
own whose first entry closes the arena, so the body's drops come first and then
`arenaExit`, also on a `return` or `break` out of the body (`dropScopes`). -/
def withArena {α : Type} (k : M α) : M α := do
  let a ← fresh (.bv .w32) "arena"
  emit (.arenaEnter a)
  modify fun s => { s with heapScopes := #[(.local a, some arenaExitMark)] :: s.heapScopes }
  let r ← k
  let st ← get
  let cells := st.heapScopes.headD #[]
  set { st with heapScopes := st.heapScopes.drop 1 }
  dropCells cells
  pure r

/-- The generated drop and share functions of a `Buf` of heap elements (SPEC-v3 §2.13), or
`none` for any other handle (dropped by `clv$buf$drop`). -/
def heapBufFns? (t : Ty) : M (Option (String × String)) := do
  if (← read).env.isHeapBuf t then some <$> heapEnumFns t else pure none

/-- Drop the handle `h` of type `t` (a `Buf` of heap elements drops its elements). -/
def dropHandleTy (t : Ty) (h : Operand) : M Unit := do
  match ← heapBufFns? t with
  | some (d, _) =>
    let tmp ← allocaTy (.buf .u8) "drop"
    emit (.store .w64 { base := tmp } h)
    emit (.call .direct [] d [tmp])
  | none => dropHandle h

/-- A fresh cell for a heap binding of type `t` in the innermost scope, holding `h`. -/
def newCell (h : Operand) (name : String) (t : Ty := .buf .u8) : M Operand := do
  let cell ← allocaTy (.buf .u8) name
  emit (.store .w64 { base := cell } h)
  pushCell (cell, (← heapBufFns? t).map (·.1))
  pure cell

/-! A *heap record* (a record holding heap handles, `RecordEnv.isHeapRecord`) lives in
memory like any record; each handle slot inside it is a cell of the scope that owns the
record (a binding, a by-value parameter, a temporary), so it is dropped like one. Moving
the record copies it and leaves the shared empty block in every slot of the source. -/

/-- Is `t` a heap aggregate: a record holding heap handles or a heap enum (SPEC-v3 §1.7 D4)? -/
def isHeapRec (t : Ty) : M Bool := do pure ((← read).env.isHeapAgg t)

/-- Make the handle slots of the heap record at `a` cells of the innermost scope (a heap
enum, also inside a record, is one entry dropped by its function). -/
def registerSlots (a : Addr) (t : Ty) : M Unit := do
  for it in (← read).env.dropItems t do
    match it with
    | .handle o | .cell o _ =>
      let c ← fresh .ptr "slot"
      emit (.addr c (addOffset a o))
      pushCell (.local c, none)
    | .enm o et =>
      let c ← fresh .ptr "slot"
      emit (.addr c (addOffset a o))
      pushCell (.local c, some (← heapEnumFns et).1)

/-! **Owned operands and early exits.** An operand that owns a heap value (an argument, a
field of a literal) has no owner between its evaluation and the call or constructor that
takes it. When a later operand can leave the expression (a `return`, a propagated `?`, a
`break`), the value is *parked* meanwhile: it is a cell of the innermost heap scope while the
later operands are lowered, so every exit among them drops it (`dropScopes`), and it leaves
the scope at the hand-over (`unpark`). Nothing is stored or reset at run time for that: the
code after the hand-over simply has no drop of it. -/

/-- Does a value of type `t` own heap blocks (a handle, or an aggregate holding handles)? -/
def ownsHeap (t : Ty) : M Bool := do
  if t.isHeap then pure true else if t.isAggregate then isHeapRec t else pure false

/-- Park the owned handle `h` of type `t` (above) in a cell of its own. -/
def parkHandle (h : Operand) (t : Ty) : M (List Operand) :=
  parked do let _ ← newCell h "held" t

/-- Park the owned value of type `t` at `a`, whose memory nothing writes until `unpark`. -/
def parkAt (a : Addr) (t : Ty) : M (List Operand) := parked (registerSlots a t)

/-- Leave the shared empty block in every handle slot of the heap value at `a` (it moved);
for a heap enum, at every offset any of its variants holds a handle, so that its drop
releases nothing whatever its tag. -/
def resetSlots (a : Addr) (t : Ty) : M Unit := do
  for o in (← read).env.resetOffsets t do
    emit (.store .w64 (addOffset a o) (← emptyBlock))

/-- Drop every handle of the heap value at `a`. -/
def dropSlots (a : Addr) (t : Ty) : M Unit := do
  for it in (← read).env.dropItems t do
    match it with
    | .handle o | .cell o _ => dropHandle (← cellHandle (addOffset a o))
    | .enm o et =>
      let c ← fresh .ptr "slot"
      emit (.addr c (addOffset a o))
      emit (.call .direct [] (← heapEnumFns et).1 [.local c])

/-- A second reference to every handle of the heap value at `a` (its bytes were just
copied): `share` of each handle, the generated share function of each heap enum. -/
def shareSlots (a : Addr) (t : Ty) : M Unit := do
  for it in (← read).env.dropItems t do
    match it with
    | .handle o | .cell o _ =>
      emit (.call .direct [] Heap.shareFn [← cellHandle (addOffset a o)])
    | .enm o et =>
      let c ← fresh .ptr "slot"
      emit (.addr c (addOffset a o))
      emit (.call .direct [] (← heapEnumFns et).2 [.local c])

/-- Drop the cells of the `n` innermost scopes (without closing them): before a `break`
(`n` scopes inside the loop) or a `return` (all of them). -/
def dropScopes (n : Nat) : M Unit := do
  for sc in (← get).heapScopes.take n do dropCells sc

/-- The size of an element of `Buf<t>`. -/
def elemSize (t : Ty) : M Nat := do pure (max 1 (← sizeOf t))

/-- `taskEsz` outside the lowering monad. -/
def flatEsz (env : RecordEnv) (t : Ty) : Nat :=
  match t with
  | .buf e => max 1 (Core.Ty.sizeOf env e)
  | _ => 1

/-- The element size of a heap value moved between tasks (`Buf<T>` of a scalar, `String`). -/
def taskEsz (t : Ty) : M Nat := do
  match t with
  | .buf e =>
    if (← read).env.holdsHeap e then
      fail s!"not implemented yet: a Buf of heap elements ({t}) sent between tasks"
    elemSize e
  | _ => pure 1

/-- `reserve(h, need)` for elements of type `t`, with its first case inline: a unique
block that is big enough is used in place without a call. -/
def reserveH (h : Operand) (need : Operand) (t : Ty) : M Operand := do
  let esz ← elemSize t
  let rc ← fresh (.bv .w64) "rc"
  emit (.load rc .w64 { base := h, offset := Heap.offRc })
  let cap ← fresh (.bv .w64) "cap"
  emit (.load cap .w64 { base := h, offset := Heap.offCap })
  let uniq ← bin .eq .w64 (.local rc) (.imm .w64 1) "uniq"
  let fits ← bin .ule .w64 need (.local cap) "fits"
  let ok ← bin .and .w1 uniq fits "inplace"
  let d ← fresh .ptr "hd" (mutable := true)
  let mut slow : List Inst :=
    [.call .direct [d] Heap.reserveFn [h, need, .imm .w64 esz, .imm .w64 (Heap.minCap esz)]]
  if (← read).env.holdsHeap t then
    -- heap elements (SPEC-v3 §2.13): a copy of a shared block shares them; a copy of a
    -- unique one (growth) moves them, the old block being freed without its elements
    let bt := Ty.buf t
    let (_, more) ← collect do
      let i := (← read).heapTb.idx bt
      let shared ← bin .ne .w64 (.local rc) (.imm .w64 1) "shared"
      let len ← fresh (.bv .w64) "blen"
      emit (.load len .w64 { base := .local d, offset := Heap.offLen })
      emit (.ite shared [.call .direct [] (HeapEnum.eshareName i) [.local d, .imm .w64 0, .local len]] [])
    slow := slow ++ more
  emit (.ite ok [.mov d h] slow)
  pure (.local d)

/-- The block `h` of the `Buf` in `cell`, made unique for a write that keeps its length
(`b.swap`): `reserve(h, len)` (which copies a shared block) unless its count is 1. The
capacity test of `reserveH` is left out (a block's length never exceeds its capacity), and
the cell is stored only when the block changed. -/
def uniqueH (cell : Addr) (h : Operand) (len : Operand) (t : Ty) : M Operand := do
  let esz ← elemSize t
  let rc ← fresh (.bv .w64) "rc"
  emit (.load rc .w64 { base := h, offset := Heap.offRc })
  let uniq ← bin .eq .w64 (.local rc) (.imm .w64 1) "uniq"
  let d ← fresh .ptr "hd" (mutable := true)
  let mut slow : List Inst :=
    [.call .direct [d] Heap.reserveFn [h, len, .imm .w64 esz, .imm .w64 (Heap.minCap esz)]]
  if (← read).env.holdsHeap t then
    -- a copy of the shared block shares its heap elements (as in `reserveH`)
    let bt := Ty.buf t
    let i := (← read).heapTb.idx bt
    slow := slow ++ [.call .direct [] (HeapEnum.eshareName i) [.local d, .imm .w64 0, len]]
  slow := slow ++ [.store .w64 cell (.local d)]
  emit (.ite uniq [.mov d h] slow)
  pure (.local d)

/-- The words a `b.swap` exchanges an element of `n` bytes in: 8 bytes at a time, then 4, 2
and 1 for the rest, as (offset, width). -/
def swapChunks (n : Nat) : List (Nat × W) :=
  let w8 := (List.range (n / 8)).map fun k => (8 * k, W.w64)
  let r := n % 8
  let o := n - r
  let w4 := if r ≥ 4 then [(o, W.w32)] else []
  let o2 := o + (if r ≥ 4 then 4 else 0)
  let r2 := r % 4
  let w2 := if r2 ≥ 2 then [(o2, W.w16)] else []
  let w1 := if r2 % 2 == 1 then [(o2 + (if r2 ≥ 2 then 2 else 0), W.w8)] else []
  w8 ++ w4 ++ w2 ++ w1

/-- `alloc(cap, len)` for elements of type `t`. -/
def allocH (cap len : Operand) (t : Ty) : M Operand := do
  let d ← fresh .ptr "hd"
  emit (.call .direct [d] Heap.allocFn [cap, len, .imm .w64 (← elemSize t)])
  pure (.local d)

/-- The length field of a block. -/
def lenOf (h : Operand) : M Operand := do
  let d ← fresh (.bv .w64) "blen"
  emit (.load d .w64 { base := h, offset := Heap.offLen })
  -- A live Buf has len ≤ cap < maxCap (Heap.alloc and reserve).
  modify fun s => { s with loadBounds := s.loadBounds.push (d, Heap.maxCap) }
  pure (.local d)

/-- After a load `len` of the length of `Buf` place `p`: the length `p` was allocated with,
when nothing can have changed it since (`St.lenFacts`); else, inside a loop that keeps the
length of `p` (`Ctx.stableLens`), the length is the one loaded at the loop's entry. -/
def assumeStableLen (p : Core.Place) (len : Operand) : M Unit := do
  let .var _ n _ := p | return
  unless (← read).assumes do return
  let known := (← get).lenFacts.lookup n
  let some b := known <|> (← read).stableLens.lookup n | return
  if b == len then return
  -- ghost code (SPEC-v2 §1.3): read by the fact engines, deleted before code is emitted
  let lbl ← newLabel "ghost$len"
  let (_, code) ← collect do
    let d ← fresh (.bv .w1) "samelen"
    emit (.bin d .eq .w64 len b)
    emit (.assume (.local d) (if known.isSome then s!"ghost: `{n}.len` is the length of its `zeros`"
      else s!"ghost: `{n}.len` unchanged in the loop"))
  emit (.block lbl code)

/-- The `Buf` places whose chunks the loop `ParOutline` leaves for `par for (i, c in
X.chunks(n))` passes as `&mut` slices, in argument order. -/
def parChunkBufs : List Core.Stmt → List Core.Place
  | [.expr _ (.call _ _ _ args)] => args.filterMap fun
    | .refMut (.sub _ _ b _ _ _) => match b.ty with
      | .buf _ => some b
      | _ => none
    | _ => none
  | _ => []

/-- A `par for` (v1 §10.4): run `body i` for `i = 0 .. count-1` through `Inst.par`.

The loop is lowered here, in the enclosing function, over a range `lo .. hi-1`; then
`ParThunk.build` moves it into `f$thunkK(ctx, lo, hi)` and tells us which locals of this
function it captured. They are stored into a context block, and `Inst.par thunk ctx count`
runs the thunk. Everything the loop created (locals, allocas, data addresses, variable
bindings) leaves this function with it. -/
def parRegion (count : Operand) (idxName : String) (body0 : Operand → M Unit) : M Unit := do
  -- no `break` leaves a `par for` body (SPEC-v2 §5.1)
  let body (i : Operand) : M Unit := withReader ({ · with brk := none }) (body0 i)
  let s0 ← get
  let outer := s0.locals.size
  -- (a length named inside would be captured into the region's context)
  modify fun s => { s with lenFacts := [] }
  let lo ← fresh (.bv .w64) "lo"
  let hi ← fresh (.bv .w64) "hi"
  let i ← fresh (.bv .w64) idxName true
  let exit ← newLabel "par_end"
  let lp ← newLabel "par"
  let (_, code) ← collect do
    emit (.mov i (.local lo))
    let (_, b) ← collect do
      let c ← bin .uge .w64 (.local i) (.local hi)
      emit (.brIf c exit)
      body (.local i)
      -- cannot wrap: i < hi ≤ 2^64 - 1
      emit (.bin i .add .w64 (.local i) (.imm .w64 1))
      emit (.br lp)
    emit (.block exit [.loop lp b])
  let s1 ← get
  let name := s!"{(← read).fname}$thunk{s1.thunks.size}"
  let moved := (s1.prologue.extract s0.prologue.size s1.prologue.size).toList
  let t ← match ParThunk.build name s1.locals outer lo hi moved code with
    | .ok t => pure t
    | .error e => throw e
  set { s1 with locals := s1.locals.extract 0 outer, prologue := s0.prologue, vars := s0.vars
                varSlots := s0.varSlots, dataPtrs := s0.dataPtrs, lenFacts := s0.lenFacts
                thunks := s1.thunks.push t.func }
  let ctx ← fresh .ptr "parctx"
  modify fun s => { s with prologue := s.prologue.push (.alloca ctx t.size 16) }
  (t.pack (.local ctx)).forM emit
  emit (.par name (.local ctx) count)

/-! ### Loops that keep a `Buf`'s length

A `Buf` variable's length changes only by `push`, `pushLe…`/`pushBe…`, `append`,
`resize`, `truncate`/`clear` on the variable itself, by an assignment of the whole variable,
or by passing the variable as `&mut` to a call (Core has no other way to write a variable;
`b[i] = v`, `b.swap(i, j)` and a write through `&mut b[i]` or `b.sub(..)` keep its length,
and copy-on-write copies keep the length). Unsafe code is excluded altogether. A loop whose
condition, bounds and body do none of these to `b` sees one length of `b` from its entry to
its exit. -/

/-- Does `op` change the length of its first place? -/
def lenOp : Core.SliceOp → Bool
  | .bufPush | .bufPushInt .. | .bufAppend | .bufResize | .bufResizeUninit | .bufTruncate => true
  | _ => false

/-- The `Buf` variables a place names: itself, or the base of an element or a view of it. -/
partial def bufVarsP : Core.Place → List (String × Ty × Core.BorrowMode)
  | .var t n m => if t.isBuf then [(n, t, m)] else []
  | .index _ _ b _ _ | .field _ b .. | .variantField _ b _ _ | .sub _ _ b _ _ _
  | .records _ _ b _ _ _ => bufVarsP b
  | .const .. => []

/-- What a loop does to variables: the places it names, the variables whose length it may
change, the names it binds, and whether it contains unsafe code. -/
structure LenScan where
  places : List Core.Place := []
  changed : List String := []
  binds : List String := []
  raw : Bool := false

/-- The statement-level part of the scan (assignment targets, bound names, chunk sources),
through nested loop bodies; expressions are scanned by `lenScanE`. -/
partial def lenScanStmts (acc : LenScan) (ss : List Core.Stmt) : LenScan :=
  ss.foldl (fun acc s => match s with
    | .assign _ p _ =>
      let acc := { acc with places := p :: acc.places }
      match p with
      | .var _ m _ => { acc with changed := m :: acc.changed }
      | _ => acc
    | .let _ m .. => { acc with binds := m :: acc.binds }
    | .letTuple _ ns _ => { acc with binds := ns.filterMap (·.1) ++ acc.binds }
    | .forRange _ v _ _ _ b => lenScanStmts { acc with binds := v :: acc.binds } b
    | .forChunks _ _ idx srcs b =>
      let acc := srcs.foldl (fun acc (Core.ChunkBind.mk n src _ _ _) =>
        { acc with places := src :: acc.places, binds := n :: acc.binds }) acc
      lenScanStmts { acc with binds := idx :: acc.binds } b
    | .while _ _ _ b => lenScanStmts acc b
    | _ => acc) acc

/-- The expression-level part of the scan, for one node (`Core.foldStmt` visits them all). -/
partial def lenScanE (acc : LenScan) (e : Core.Expr) : LenScan :=
  match e with
  | .sliceOp _ _ op ps _ _ =>
    let acc := { acc with places := ps ++ acc.places, raw := acc.raw || op.isRaw }
    match lenOp op, ps with
    | true, .var _ m _ :: _ => { acc with changed := m :: acc.changed }
    | _, _ => acc
  | .ofPlace _ p => { acc with places := p :: acc.places }
  | .call _ _ _ args => args.foldl (fun acc a => match a with
      | .ref p => { acc with places := p :: acc.places }
      | .refMut p =>
        let acc := { acc with places := p :: acc.places }
        match p with
        | .var _ m _ => { acc with changed := m :: acc.changed }
        | _ => acc
      | _ => acc) acc
  | .block _ ss _ => lenScanStmts acc ss
  | _ => acc

/-- The `Buf` variables the loop statement `s` reads or indexes whose length nothing in
`s` (its bounds or condition and measure, and its body) can change. -/
def stableBufs (s : Core.Stmt) : List (String × Ty × Core.BorrowMode) := Id.run do
  let sc := Core.foldStmt lenScanE (lenScanStmts {} [s]) s
  if sc.raw then return []
  let mut out : List (String × Ty × Core.BorrowMode) := []
  for (n, t, m) in sc.places.flatMap bufVarsP do
    if sc.changed.contains n || sc.binds.contains n || out.any (·.1 == n) then continue
    out := out ++ [(n, t, m)]
  return out

/-- Lower the statement `s` (by `k`) keeping `St.lenFacts`. A fact on a variable that `s` may
resize, reassign, pass as `&mut` or bind again, at any depth (the scan of `stableBufs`), is
forgotten before `s` is lowered, so none is used after the change, whatever order `s` runs in
and however often. What statements inside `s` learnt ends with `s` (their variables do), and
`b`, bound by `s` itself to `zeros(n)`, has length `n` from here on. -/
def lenScope (s : Core.Stmt) (k : M Unit) : M Unit := do
  let facts := (← get).lenFacts
  let facts := if facts.isEmpty then [] else
    let sc := Core.foldStmt lenScanE (lenScanStmts {} [s]) s
    if sc.raw then [] else
      facts.filter fun (n, _) => !sc.changed.contains n && !sc.binds.contains n
  modify fun st => { st with lenFacts := facts, lastZeros := none }
  k
  let made : List (String × Operand) := match s, (← get).lastZeros with
    | .let _ n ty _ (.sliceOp _ _ .bufZeros [] _ _), some len => if ty.isBuf then [(n, len)] else []
    | _, _ => []
  modify fun st => { st with lenFacts := made ++ facts, lastZeros := none }

/-! ### Copy-on-write facts (the optimized pipeline, SPEC-v3 §2.13)

A write to a `Buf` place (`b[i] = v`, `b.swap`, a writable view) first makes its block
unique: `reserve(h, len)` unless `rc = 1` (`reserveH`, `uniqueH`). Afterwards the block in
the place's cell is unique, or its length is 0 (`reserve(h, 0)` of an empty block is the
block itself, Heap.lean). That stays true until something takes a second reference to the
block or puts another block in the cell: a read of the place (or of a record containing it)
as a value, `bufShare`, an assignment of the place (or of an enclosing place), a new binding
of its variable, or a call that may do one of these. Every later write to the place may then
skip the check: with `rc = 1` it would do nothing, and with length 0 no element is written.

A place is a variable followed by record fields (`CowKey`: `[root, field, ...]`); elements
of buffers are not tracked. The facts live in `St.cowFacts`; Lower adds one after the check
of a write and consults them at the next one. A statement first forgets every fact it may
kill anywhere in it (`cowS`, its kill set), and no fact on a key in the kill set of an
enclosing statement is added inside it (`Ctx.cowPoison`), so nothing between the check and
a write that skips it can share the block. Code lowered by `collect` (branch arms, loop
bodies, code placed elsewhere) keeps the facts it had before and lost nothing of, never
what it added: a fact reaches a loop body from the loop's entry only, and the body cannot
kill it (it is in the loop statement's kill set otherwise).

Calls: `CowSum` summarizes a function: the parameter places its code may kill (`top`: it
may reach anything, an `extern`, a recursive call, a `suspend` function or unsafe code),
and the `&mut` parameter places it leaves unique at every return (`est`). -/

/-- A variable and its fields, as an expression. -/
partial def cowChainE : Core.Expr → Option CowKey
  | .var _ n _ => some [n]
  | .field _ r _ name _ => (cowChainE r).map (· ++ [name])
  | _ => none

/-- A variable and its fields, as a place. -/
partial def cowChainP : Core.Place → Option CowKey
  | .var _ n _ => some [n]
  | .field _ b _ name _ => (cowChainP b).map (· ++ [name])
  | _ => none

/-- `r = r.copy(f = v, ..)`, `r` a variable of a record type (and the same record literal
written out): the record's name and the fields given a new value, when each of those is a
scalar and every other field is the old value's own (`r.g`, or a share of the heap field
`r.g`). Such an assignment writes the new scalars in place (`assign`): no field moves, no
block is shared or dropped, and a buffer field stays as unique as it was. -/
def selfCopy? (p : Core.Place) (v : Core.Expr) : Option (String × List (Nat × Core.Expr)) :=
  match p with
  | .var (.record pr) pn pm =>
    let body := match v with
      | .block _ [] r => r
      | e => e
    match body with
    | .record _ rname fields =>
      if rname != pr then none else
      let own (i : Nat) (e : Core.Expr) : Bool := match e with
        | .field _ (.var _ n m) r _ k => n == pn && m == pm && r == rname && k == i
        | .sliceOp _ _ .bufShare [.field _ (.var _ n m) r _ k] [] _ =>
          n == pn && m == pm && r == rname && k == i
        | _ => false
      let news := (fields.zipIdx).filter fun (e, i) => !own i e
      if news.all (fun (e, _) => e.ty.isScalar) then some (rname, news.map fun (e, i) => (i, e))
      else none
    | _ => none
  | _ => none

/-- Operations that neither share nor replace the blocks of their places (a write makes a
block unique, growth replaces it by a unique one). -/
def cowKeeps : Core.SliceOp → Bool
  | .len | .load .. | .store .. | .copyFrom | .fill | .vload .. | .vstore .. | .disjoint => true
  | .bufPush | .bufPushInt .. | .bufAppend | .bufResize | .bufResizeUninit | .bufTruncate
  | .bufSwap => true
  | _ => false

/-- The parameters and the summary of a callee, when known. -/
abbrev CowLook := String → Option (List Core.Param × CowSum)

mutual
/-- The kill set of evaluating `e`, added to `acc`. -/
partial def cowE (look : CowLook) (acc : CowKill) (e : Core.Expr) : CowKill :=
  match cowChainE e with
  | some c => acc.add c
  | none =>
  match e with
  | .lit .. | .boolLit .. | .unit _ | .const .. | .unreachable _ | .unwrapFail .. | .var .. => acc
  | .field _ a .. | .unary _ _ a | .cast _ _ a | .arrayRepeat _ a _ | .variantField _ a _ _ =>
    cowE look acc a
  | .index _ _ a i _ =>
    -- an element read: no second reference to the buffer itself
    let acc := if (cowChainE a).isSome then acc else cowE look acc a
    cowE look acc i
  | .binary _ _ _ l r => cowE look (cowE look acc l) r
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as
  | .construct _ _ as => as.foldl (cowE look) acc
  | .ite _ c t f => cowE look (cowE look (cowE look acc c) t) f
  | .block _ ss r => cowE look (ss.foldl (cowS look) acc) r
  | .ofPlace _ p =>
    match cowChainP p with
    | some c => acc.add c
    | none => cowPl look acc p
  | .sliceOp _ _ op ps as _ =>
    let acc := if op.isRaw then { top := true } else acc
    let acc := ps.foldl (fun acc p =>
      let acc := cowPl look acc p
      if cowKeeps op then acc else
      match cowChainP p with
      | some c => acc.add c
      | none => acc) acc
    as.foldl (cowE look) acc
  | .cases _ sc arms d =>
    let acc := arms.foldl (fun acc a => match a with
      | .mk _ b => cowE look acc b) (cowE look acc sc)
    match d with
    | some d => cowE look acc d
    | none => acc
  | .call _ _ g args => cowCall look acc g args

/-- The kill set of the expressions inside place `p` (its indices, offsets and lengths), not
of `p` itself. -/
partial def cowPl (look : CowLook) (acc : CowKill) : Core.Place → CowKill
  | .var .. | .const .. => acc
  | .index _ _ b i _ => cowE look (cowPl look acc b) i
  | .field _ b .. | .variantField _ b .. => cowPl look acc b
  | .sub _ _ b o n _ | .records _ _ b o n _ => cowE look (cowE look (cowPl look acc b) o) n

/-- The kill set of a call of `g`: its arguments, then what `g` kills of the places lent to
it (everything when `g` is unknown or may reach anything). -/
partial def cowCall (look : CowLook) (acc : CowKill) (g : String) (args : List Core.CallArg) :
    CowKill :=
  match look g with
  | none => { top := true }
  | some (ps, sum) =>
    if sum.top || ps.length != args.length then { top := true } else
    (ps.zip args).foldl (fun acc (p, a) => match a with
      | .val e | .refTemp e => cowE look acc e
      | .ref pl | .refMut pl =>
        let acc := cowPl look acc pl
        match cowChainP pl with
        | some q => sum.kills.foldl (fun acc k =>
            if k.head? == some p.name then acc.add (q ++ k.drop 1) else acc) acc
        | none => acc) acc

/-- The kill set of statement `s` (through nested bodies and blocks). -/
partial def cowS (look : CowLook) (acc : CowKill) : Core.Stmt → CowKill
  | .let _ n _ _ e => cowE look (acc.add [n]) e
  | .letTuple _ ns e => cowE look (ns.foldl (fun acc (n?, _) => match n? with
      | some n => acc.add [n]
      | none => acc) acc) e
  | .assign _ p v =>
    -- `r = r.copy(f = v)`: scalars written in place; the blocks of `r` are untouched
    if let some (_, news) := selfCopy? p v then news.foldl (fun acc (_, e) => cowE look acc e) acc else
    let acc := cowPl look acc p
    -- a whole place replaced (an element written is not a new block)
    let acc := match cowChainP p with
      | some c => acc.add c
      | none => acc
    cowE look acc v
  | .forRange _ v _ lo hi body => body.foldl (cowS look) (cowE look (cowE look (acc.add [v]) lo) hi)
  | .forChunks _ _ idx srcs body =>
    let acc := srcs.foldl (fun acc (Core.ChunkBind.mk n src _ _ _) =>
      cowPl look (acc.add [n]) src) (acc.add [idx])
    body.foldl (cowS look) acc
  | .while _ c m body =>
    let acc := cowE look acc c
    let acc := match m with
      | some m => cowE look acc m
      | none => acc
    body.foldl (cowS look) acc
  | .ret _ e | .expr _ e => cowE look acc e
  | .brk _ => acc
end

/-- Is `s` a `return`, or a loop with one in its body, outside any expression? -/
partial def cowRetHere : Core.Stmt → Bool
  | .ret .. => true
  | .forRange _ _ _ _ _ b | .forChunks _ _ _ _ b | .while _ _ _ b => b.any cowRetHere
  | _ => false

/-- The visitor of `cowRetE`/`cowRetS`. The fold reaches the blocks inside a block by itself:
looking further than the block's own statements here would walk every level twice, 2^depth
steps for nested `if`s. -/
def cowRetV (b : Bool) : Core.Expr → Bool
  | .block _ ss _ => b || ss.any cowRetHere
  | _ => b

/-- Does `e` contain a `return`? -/
def cowRetE (e : Core.Expr) : Bool := Core.foldExpr cowRetV false e

/-- Does `s` contain a `return`? -/
def cowRetS (s : Core.Stmt) : Bool := cowRetHere s || Core.foldStmt cowRetV false s

/-- Can evaluating `e` leave the expression it is an operand of: does it contain a `return`
(a propagated `?` is one) or a `break`? (`true` is conservative.) -/
def exitsE (e : Core.Expr) : Bool := cowRetE e || exprBreaks e

/-- `exitsE` of the expressions inside a place. -/
def exitsP (p : Core.Place) : Bool :=
  Core.foldPlace cowRetV false p || Core.foldPlace blockBreaks false p

def exitsArg : Core.CallArg → Bool
  | .val e | .refTemp e => exitsE e
  | .ref p | .refMut p => exitsP p

/-- For each of `es`: can a later one exit early? -/
def laterExits (es : List Core.Expr) : List Bool :=
  (es.foldr (fun e (bs, x) => (x :: bs, x || exitsE e)) ([], false)).1

/-- The `Buf` place a write to `p` makes unique (its outermost buffer with a chain). -/
partial def cowWriteChain : Core.Place → Option CowKey
  | .index _ _ b _ _ | .sub _ _ b _ _ _ | .records _ _ b _ _ _ =>
    if b.ty.isBuf then
      match cowChainP b with
      | some c => some c
      | none => cowWriteChain b
    else cowWriteChain b
  | .field _ b .. => cowWriteChain b
  | _ => none

/-- The keys a top-level statement leaves unique when it completes (none for one whose
writes may not all happen: branches, loops). -/
def cowAdds (look : CowLook) : Core.Stmt → List CowKey
  | .assign _ p _ => (cowWriteChain p).toList
  | .expr _ (.call _ _ g args) => match look g with
    | some (ps, sum) =>
      (ps.zip args).flatMap fun (q, a) => match a with
        | .refMut pl => match cowChainP pl with
          | some c => (sum.est.filter (·.head? == some q.name)).map (c ++ ·.drop 1)
          | none => []
        | _ => []
    | none => []
  | .expr _ (.sliceOp _ _ op ps _ _) =>
    match op with
    | .bufSwap | .bufPush | .bufPushInt .. | .store .. | .fill | .copyFrom | .vstore .. =>
      (op.written ps).filterMap fun p => if p.ty.isBuf then cowChainP p else none
    | _ => []
  | _ => []

/-- The summary of `f` (a function with a body), from those of its callees (`look`). -/
def cowSummary (look : CowLook) (f : Core.Func) : CowSum := Id.run do
  let some body := f.body | return { top := true }
  if f.isSuspend || f.isExtern then return { top := true }
  let k := cowE look {} body
  if k.top then return { top := true }
  let ps := f.params.filter (·.mode != .own)
  let kills := k.keys.filter fun key => ps.any fun q => key.head? == some q.name
  let .block _ ss r := body | return { kills }
  let mut est : List CowKey := []
  let mut cap : Option (List CowKey) := none
  for s in ss do
    let ks := cowS look {} s
    est := est.filter (!ks.hits ·)
    if cowRetS s then cap := some ((cap.getD est).filter est.contains)
    est := est ++ (cowAdds look s).filter (!ks.hits ·)
  let kr := cowE look {} r
  est := est.filter (!kr.hits ·)
  if cowRetE r then cap := some ((cap.getD est).filter est.contains)
  let atExit := match cap with
    | some c => est.filter c.contains
    | none => est
  -- `&mut` parameters only, and not names a binding inside reuses
  let bound := (k.keys.filter (·.length == 1)).filterMap (·.head?)
  let est' := atExit.filter fun key => f.params.any fun q =>
    q.mode == .refMut && key.head? == some q.name && !bound.contains q.name
  return { kills, est := est' }

/-- Summarize `n` after its callees (a callee still being summarized, i.e. a recursive call,
counts as `top`). -/
partial def cowVisit (funcs : Std.HashMap String Core.Func) (n : String)
    (st : Std.HashMap String CowSum × Std.HashSet String) :
    Std.HashMap String CowSum × Std.HashSet String :=
  if st.1.contains n || st.2.contains n then st else
  match funcs[n]? with
  | none => st
  | some f =>
    let st := (st.1, st.2.insert n)
    let cs := match f.body with
      | some b => b.callees
      | none => []
    let st := cs.foldl (fun st c => cowVisit funcs c st) st
    let look : CowLook := fun g => do
      let gf ← funcs[g]?
      let s ← st.1[g]?
      pure (gf.params, s)
    (st.1.insert n (cowSummary look f), st.2)

/-- The summaries of every function. -/
def cowSummaries (funcs : Std.HashMap String Core.Func) : Std.HashMap String CowSum :=
  (funcs.fold (fun st n _ => cowVisit funcs n st) ({}, {})).1

mutual
/-- Can evaluating `e` write a local slot? (`false` is conservative: calls and blocks.)
Total (structural), so `Clever/Flow/LowerSound.lean` can use what it says. -/
def pureE : Core.Expr → Bool
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. | .unreachable _ => true
  | .unary _ _ a | .cast _ _ a | .field _ a _ _ _ => pureE a
  | .binary _ _ _ a b => pureE a && pureE b
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as => pureEs as
  | .arrayRepeat _ e _ => pureE e
  | .index _ _ a i _ => pureE a && pureE i
  | .ite _ c a b => pureE c && pureE a && pureE b
  | .prim _ _ as | .tuple _ as => pureEs as
  | .ofPlace _ p => placePure p
  | .sliceOp _ _ op ps as _ => !op.writes && !op.isAtomic && placePures ps && pureEs as
  | .construct _ _ as => pureEs as
  | .variantField _ x _ _ => pureE x
  | .unwrapFail .. => true
  | .call .. | .block .. | .cases .. => false

/-- `es.all pureE`. -/
def pureEs : List Core.Expr → Bool
  | [] => true
  | e :: es => pureE e && pureEs es

def placePure : Core.Place → Bool
  | .var .. | .const .. => true
  | .index _ _ b i _ => placePure b && pureE i
  | .field _ b _ _ _ | .variantField _ b _ _ => placePure b
  | .sub _ _ b o n _ => placePure b && pureE o && pureE n
  | .records _ _ b o n _ => placePure b && pureE o && pureE n

/-- `ps.all placePure`. -/
def placePures : List Core.Place → Bool
  | [] => true
  | p :: ps => placePure p && placePures ps
end

def argPure : Core.CallArg → Bool
  | .val e | .refTemp e => pureE e
  | .ref p | .refMut p => placePure p

/-- Reads of memory places whose value can be copied straight into another place. -/
partial def isPlaceRead : Core.Expr → Bool
  | .var .. | .const .. => true
  | .field _ r _ _ _ => isPlaceRead r
  | .index _ _ a i _ => isPlaceRead a && pureE i
  | _ => false

/-- Flow parameter types of a Core parameter: none for `Unit`, `(ptr, len)` for a slice. -/
def paramVTys (p : Core.Param) : List VTy :=
  if p.ty.isUnit then []
  else if p.ty.isSlice then [.ptr, .bv .w64]
  else if p.mode == .own then
    match valTy? p.ty with
    | some t => [t]
    | none => [.ptr]
  else [.ptr]

/-- The conjuncts of a top-level `&&` chain. -/
partial def conjuncts : Core.Expr → List Core.Expr
  | .binary _ _ .and l r => conjuncts l ++ conjuncts r
  | e => [e]

mutual
/-- Why a conjunct cannot be an assumption (SPEC-v1 §6.4: only a single unsigned comparison
whose sides are by-value scalar parameters, `p.len`, the scalar result, literals and
constants, combined by `+ - * & | ^ << >>`, is usable). -/
partial def unusableWhy (e : Core.Expr) : String :=
  if mentionsOld e then "old" else if hasCall e then "a call" else if hasLoad e then "an index"
  else "not a comparison of arithmetic over parameters, results and constants"

partial def mentionsOld : Core.Expr → Bool
  | .var _ n _ => n.startsWith "old."
  | .unary _ _ a | .cast _ _ a | .field _ a .. => mentionsOld a
  | .binary _ _ _ a b | .index _ _ a b _ => mentionsOld a || mentionsOld b
  | .intrinsic _ _ as | .prim _ _ as | .tuple _ as => as.any mentionsOld
  | .ofPlace _ p | .sliceOp _ _ _ [p] _ _ => p.root.startsWith "old."
  | .ite _ c a b => mentionsOld c || mentionsOld a || mentionsOld b
  | _ => false

partial def hasCall : Core.Expr → Bool
  | .call .. => true
  | .unary _ _ a | .cast _ _ a | .field _ a .. => hasCall a
  | .binary _ _ _ a b | .index _ _ a b _ => hasCall a || hasCall b
  | .intrinsic _ _ as | .prim _ _ as | .tuple _ as => as.any hasCall
  | .ite _ c a b => hasCall c || hasCall a || hasCall b
  | .block .. | .sliceOp _ _ .arena .. => true
  | _ => false

partial def hasLoad : Core.Expr → Bool
  | .index .. | .ofPlace .. => true
  | .sliceOp _ _ op .. => op != .len
  | .unary _ _ a | .cast _ _ a | .field _ a .. => hasLoad a
  | .binary _ _ _ a b => hasLoad a || hasLoad b
  | .intrinsic _ _ as | .prim _ _ as | .tuple _ as => as.any hasLoad
  | _ => false
end

/-- A `while` condition or measure the probe may evaluate again (SPEC-v2 §5.3): no call,
no block, no load. -/
def probeable (e : Core.Expr) : Bool := pureE e && !hasCall e && !hasLoad e


mutual
/-- Source-like text of a Core expression, for trap sites (`clever checks`). Bounded: deep
subterms are elided as `..`. -/
partial def exprText (d : Nat) (e : Core.Expr) : String :=
  if d == 0 then ".." else
  match e with
  | .lit _ n => toString n
  | .boolLit _ b => toString b
  | .unit _ => "()"
  | .var _ n _ | .const _ n => n
  | .unary _ op a => (if op == .bnot then "~" else "!") ++ exprText (d - 1) a
  | .binary _ _ op l r =>
    let side (x : Core.Expr) : String := match x with
      | .binary .. => s!"({exprText (d - 1) x})"
      | _ => exprText (d - 1) x
    s!"{side l} {op.toString} {side r}"
  | .cast _ _ a => exprText (d - 1) a
  | .intrinsic _ op as => s!"{op.name}({", ".intercalate (as.map (exprText (d - 1)))})"
  | .call _ _ f as => s!"{f}({", ".intercalate (as.map (argText (d - 1)))})"
  | .field _ r _ n _ => s!"{exprText (d - 1) r}.{n}"
  | .index _ _ a i _ => s!"{exprText (d - 1) a}[{exprText (d - 1) i}]"
  | .ofPlace _ p => placeText (d - 1) p
  | .sliceOp _ _ op ps as _ =>
    let p := match ps with
      | p :: _ => placeText (d - 1) p
      | [] => ""
    let nm := match op with
      | .len => "len" | .load .. => "load" | .store .. => "store" | .copyFrom => "copyFrom"
      | .fill => "fill" | .vload .. => "vload" | .vstore .. => "vstore" | _ => "disjoint"
    if nm == "len" then s!"{p}.len"
    else s!"{p}.{nm}({", ".intercalate (as.map (exprText (d - 1)))})"
  | .ite _ c _ _ => s!"if ({exprText (d - 1) c}) .."
  | .block _ _ r => "{ .. " ++ exprText (d - 1) r ++ " }"
  | .unreachable _ => "unreachable"
  | _ => ".."

partial def placeText (d : Nat) (p : Core.Place) : String :=
  if d == 0 then ".." else
  match p with
  | .var _ n _ | .const _ n => n
  | .index _ _ b i _ => s!"{placeText (d - 1) b}[{exprText (d - 1) i}]"
  | .field _ b _ n _ => s!"{placeText (d - 1) b}.{n}"
  | .variantField _ b _ k => s!"{placeText (d - 1) b}.#{k}"
  | .sub _ _ b o n _ => s!"{placeText (d - 1) b}.sub({exprText (d - 1) o}, {exprText (d - 1) n})"
  | .records t _ b o n _ =>
    let r := match t with | .slice (.record r) => r | _ => "?"
    s!"{placeText (d - 1) b}.records<{r}>({exprText (d - 1) o}, {exprText (d - 1) n})"

partial def argText (d : Nat) : Core.CallArg → String
  | .val e => exprText d e
  | .ref p => "&" ++ placeText d p
  | .refMut p => "&mut " ++ placeText d p
  | .refTemp e => "&" ++ exprText d e
end

/-- Is `f` an inline hardware MMIO extern (`Clever/Prelude/mmio.clv`)? Every MMIO extern gets
a checking/state-preserving wrapper so `Optimize` and translation validation know `base` and
`size` are unchanged across volatile MMIO calls and fences. -/
def isMmioExtern (f : Core.Func) : Bool :=
  f.isExtern && f.name.startsWith "clever_mmio_"

/-- Pre-erasure parameter type of `f`'s `i`-th parameter (preserves `Ty.str`, SPEC-v3 §2.2). -/
def hostParamTy (f : Core.Func) (i : Nat) (q : Core.Param) : Ty :=
  (f.hostSig.bind fun (ps, _) => ps[i]?).getD q.ty

/-- Pre-erasure return type of `f` (preserves `Ty.str`, SPEC-v3 §2.2). -/
def hostRetTy (f : Core.Func) : Ty :=
  (f.hostSig.map (·.2)).getD f.ret

/-- Does `t` contain any `Bool` byte, `String` UTF-8 invariant, enum, or value-class that must
be validated when received back from an `extern fun` (return value or `&mut` out-parameter,
issues #77, #79)? Exhaustive over `Core.Ty`. -/
partial def externTypeNeedsCheck (env : RecordEnv) (t : Ty) (seen : List String := []) : Bool :=
  match t with
  | .bool | .adt .. | .str => true
  | .record r =>
    if seen.contains r then false
    else match env.find? r with
      | some d => d.fields.any fun f => externTypeNeedsCheck env f.ty (r :: seen)
      | none => false
  | .array e _ | .slice e | .buf e => externTypeNeedsCheck env e seen
  | .tuple ts => ts.any fun x => externTypeNeedsCheck env x seen
  | .uint _ | .sint _ | .float _ _ | .unit | .vec _ _ | .tvar _ | .rawPtr => false

/-- An `extern` the compiler itself supplies: the scheduler's and the locks' operations
(`clv$..`) and the platform symbols of the embedded I/O runtime, names no program may declare
(`Core.Caps.checkPlatformNames`). -/
def isRuntimeExtern (f : Core.Func) : Bool :=
  f.origin.isSystem ||
    ["clv$", "sysabi_", "sysio_", "clever_io_", "clever_fs_", "clever_net_", "clever_jit_"].any
      (f.name.startsWith ·)

/-- Does the host function `f` return `Bool`s by value (a `Bool`, or a tuple with one)? Such a
result is received as the byte it is (`importResults`), since a C `bool` that is neither 0 nor
1 is undefined before any check can read it, and checked in the `$checked` wrapper. -/
def boolResultBytes (f : Core.Func) : Bool :=
  f.isExtern && !isRuntimeExtern f && f.ret.components.any (·.isBool)

/-- Does `extern fun f` need a `$checked` wrapper to validate its return value or `&mut`
out-parameters (e.g. `Bool`, `(Bool, U8)`, `Record(Bool)`, `Buf<Bool>`, `String`, `&mut Bool`,
`&mut String`, issues #77, #79)? -/
def externNeedsCheck (env : RecordEnv) (f : Core.Func) : Bool :=
  f.isExtern && !f.name.startsWith "clv$" &&
  (boolResultBytes f ||
   ((f.ret.isAggregate || f.ret.isHeap) && externTypeNeedsCheck env (hostRetTy f)) ||
   f.params.zipIdx.any fun (q, i) => q.mode == .refMut && externTypeNeedsCheck env (hostParamTy f i q))

/-- How a call of `f` is emitted. A function with `requires` clauses (or an extern whose
return/`&mut` out-params need boundary validation) is called through its checking wrapper,
which is a Flow function even for an `extern` (v1 §6.3). -/
def callKind (env : RecordEnv) (f : Core.Func) : CallKind :=
  if f.isExtern && f.requires.isEmpty && !isMmioExtern f && !externNeedsCheck env f then .extern else .direct

/-- The Flow function a call of `f` goes to: `f`, or for an `extern` with `requires`/MMIO/
boundary checks its checking wrapper `f$checked` (the import itself keeps the name `f`). -/
def callTarget (env : RecordEnv) (f : Core.Func) : String :=
  if f.isExtern && (!f.requires.isEmpty || isMmioExtern f || externNeedsCheck env f) then f.name ++ "$checked" else f.name

/-- The Flow operation of a Core operator usable in an assumption's side: the arithmetic,
bitwise and shift operators, checked or not, as the operation without a check. A proven
`ensures` claim denotes `true` (`Kernel.Valid`: never a trap), so on a run that reaches the
assumption (the call returned, its `requires` held) none of its operations traps, and the
unchecked one computes the same value. Division and remainder are left out (no instruction
that can fault is emitted). -/
def assumeBinOp : Core.BinOp → Option BinOp
  | .addChecked | .addWrap => some .add
  | .subChecked | .subWrap => some .sub
  | .mulChecked | .mulWrap => some .mul
  | .band => some .and | .bor => some .or | .bxor => some .xor
  | .shlChecked | .shlInRange => some .shl
  | .lshrChecked | .lshrInRange => some .lshr
  | _ => none

/-- Is `e` a usable side of an assumed comparison: a literal, a scalar constant, a name that
`var` resolves (a by-value scalar parameter, the result) or whose length `len` resolves (a
slice parameter), or an `assumeBinOp` operator over such sides of the same unsigned type? -/
partial def assumable (var len : String → Option Operand) : Core.Expr → Bool
  | .lit t _ => t.isUInt
  | .const t _ => t.isUInt
  | .var t n .own => t.isUInt && (var n).isSome
  | .sliceOp _ _ .len [.var _ n _] [] _ => (len n).isSome
  | .binary t _ op a b =>
    t.isUInt && (assumeBinOp op).isSome && a.ty == t && b.ty == t &&
      assumable var len a && assumable var len b
  | _ => false

/-- The operand of a side that `assumable` accepts, emitting the unchecked operations of its
operators. `none`: not usable. -/
partial def assumeOperand (var len : String → Option Operand) (e : Core.Expr) : M (Option Operand) := do
  match e with
  | .lit t n => do pure (some (.imm (← wOfTy t) n))
  | .const t n => if t.isUInt then constOperand n else pure none
  | .var t n .own => pure (if t.isUInt then var n else none)
  | .sliceOp _ _ .len [.var _ n _] [] _ => pure (len n)
  | .binary t _ op a b =>
    let some fop := assumeBinOp op | pure none
    let some x ← assumeOperand var len a | pure none
    let some y ← assumeOperand var len b | pure none
    pure (some (← bin fop (← wOfTy t) x y "asm"))
  | _ => pure none

/-- Emit `assume c` for the conjunct `c` if it is usable: one unsigned comparison whose
sides `assumable` accepts (checked first, so nothing is emitted for an unusable one), without
operators unless `arith`. It has no call, no load and no trap site, so an assumption never
adds code the reference lacks. Returns whether it was emitted. -/
def assumeConjunct (var len : String → Option Operand) (c : Core.Expr) (origin : String)
    (arith : Bool := false) : M Bool := do
  let .binary _ _ op l r := c | pure false
  let fop? : Option BinOp := match op with
    | .eq => some .eq | .ne => some .ne | .ult => some .ult | .ule => some .ule
    | .ugt => some .ugt | .uge => some .uge
    | _ => none
  let some fop := fop? | pure false
  unless l.ty.isUInt do return false
  unless assumable var len l && assumable var len r do return false
  if !arith && (l matches .binary .. || r matches .binary ..) then return false
  let some a ← assumeOperand var len l | pure false
  let some b ← assumeOperand var len r | pure false
  let d ← bin fop (← wOfTy l.ty) a b "asm"
  emit (.assume d origin)
  modify fun s => { s with assumed := s.assumed.push origin }
  pure true

/-- After a call of `f` (optimized pipeline with `--use-proofs`): assume the usable
conjuncts of its proven `ensures` clauses (SPEC-v1 §6.4 item 3). `ops` are the argument
operands in Flow parameter order (without `sret`), `results` the call's destinations. A
parameter or result with a secret label is never used (§9.2). -/
def assumeEnsures (f : Core.Func) (ops : List Operand) (results : List Operand) : M Unit := do
  let ctx ← read
  unless ctx.assumes do return
  let proven := ctx.proven.filter (·.1 == f.name)
  if proven.isEmpty then return
  -- the operands of the by-value scalar parameters and the lengths of the slice parameters
  let mut vars : List (String × Operand) := []
  let mut lens : List (String × Operand) := []
  let mut rest := ops
  for p in f.params do
    let n := (paramVTys p).length
    let here := rest.take n
    rest := rest.drop n
    if p.labels != .pub then continue
    match here with
    | [o] => if p.mode == .own && p.ty.isUInt then vars := vars ++ [(p.name, o)]
    | [_, l] => lens := lens ++ [(p.name, l)]
    | _ => pure ()
  if f.retLabels == .pub then
    match f.ret, results with
    | .tuple ts, rs =>
      for ((t, r), k) in (ts.zip rs).zipIdx do
        if t.isUInt then vars := vars ++ [(s!"result.{k}", r)]
    | t, [r] => if t.isUInt then vars := vars ++ [("result", r)]
    | _, _ => pure ()
  for (_, k, key) in proven do
    let some e := f.ensures[k]? | continue
    let law := Core.ensuresName f.name k
    for c in conjuncts e.claim do
      let used ← assumeConjunct (fun n => vars.lookup n) (fun n => lens.lookup n) c
        s!"ensures {law} [{key}]" (arith := true)
      unless used do
        modify fun s => { s with notUsed := s.notUsed.push (law, unusableWhy c) }

/-- The operands `assumeEnsures` reads for the arguments `ops` of a call of `f`: a clause is
about the values passed, and `post`, the code that writes `&mut` scalars back after the call,
may change the slot a by-value argument was read from (`f(v, v)` with a `&mut` second
parameter). Such slots are copied before the call; without a proven clause nothing is. -/
def ensuresOps (f : Core.Func) (ops : List Operand) (post : List Inst) : M (List Operand) := do
  let ctx ← read
  if !ctx.assumes || post.isEmpty || !ctx.proven.any (·.1 == f.name) then return ops
  ops.mapM stabilize

/-- The callees' parameters and copy-on-write summaries. -/
def cowLookM : M CowLook := do
  let ctx ← read
  pure fun g => do
    let f ← ctx.funcs[g]?
    let s ← ctx.cowSums[g]?
    pure (f.params, s)

/-- Run `k`, the code of a statement or of an expression evaluated on its own (`kill`, its
kill set): the facts it may kill are forgotten first, and none is added inside. -/
def cowScope {α : Type} (kill : CowKill) (k : M α) : M α := do
  cowKill kill
  let poison := match (← read).cowPoison with
    | some p => p.union kill
    | none => kill
  withReader ({ · with cowPoison := some poison }) k

/-- `k`, the evaluation of `e` outside any statement of its own (a function body, the result
of a block); a block's statements are scopes themselves. -/
def cowUnit {α : Type} (e : Core.Expr) (k : M α) : M α := do
  if !(← read).cowOn || e matches .block .. then return ← k
  cowScope (cowE (← cowLookM) {} e) k

/-- After a call of `g`: the `&mut` places it leaves unique (`CowSum.est`). -/
def cowAfterCall (g : String) (args : List Core.CallArg) : M Unit := do
  unless (← read).cowOn do return
  let some (ps, sum) := (← cowLookM) g | return
  for (q, a) in ps.zip args do
    let .refMut pl := a | continue
    let some c := cowChainP pl | continue
    for k in sum.est do
      if k.head? == some q.name then cowAdd (some (c ++ k.drop 1))

/-! ### Emission schemes of the scalar fragment

The code each construct of the scalar fragment emits, once its operands are lowered: the
recursive functions below (`scalar`, `binary`, `stmtLower`) call these, with the lowering
of the subexpressions passed in where a scheme needs it (`shortCircuit`, `iteScheme`,
`forScheme`). They are total, so `Clever/Flow/LowerSound.lean` proves them against
`Clever/Kernel/CoreSem.lean`. -/

/-- `lv op_w rv` for every non-short-circuit operator, with its checks (module doc,
*Checks*). -/
def binScheme (op : Core.BinOp) (w : W) (lv rv : Operand) : M Operand := do
  match op with
  | .addChecked =>
    let s ← bin .add w lv rv
    let c ← bin .ult w s lv "ovf"
    trapIf c .overflow
    pure s
  | .subChecked =>
    let c ← bin .ult w lv rv "ovf"
    trapIf c .overflow
    bin .sub w lv rv
  | .mulChecked =>
    if w == .w128 then
      let p ← bin .mul w lv rv
      let nz ← bin .ne w lv (.imm w 0)
      let (_, chk) ← collect do
        let q ← bin .udiv w p lv
        let c ← bin .ne w q rv "ovf"
        trapIf c .overflow
      emit (.ite nz chk [])
      pure p
    else
      let h ← bin .mulhiU w lv rv
      let c ← bin .ne w h (.imm w 0) "ovf"
      trapIf c .overflow
      bin .mul w lv rv
  | .addWrap => bin .add w lv rv
  | .subWrap => bin .sub w lv rv
  | .mulWrap => bin .mul w lv rv
  | .udivChecked | .uremChecked =>
    let c ← bin .eq w rv (.imm w 0) "dz"
    trapIf c .divByZero
    bin (if op == .udivChecked then .udiv else .urem) w lv rv
  | .udivNZ => bin .udiv w lv rv
  | .uremNZ => bin .urem w lv rv
  | .band => bin .and w lv rv
  | .bor => bin .or w lv rv
  | .bxor => bin .xor w lv rv
  | .shlChecked | .lshrChecked =>
    let c ← bin .uge w rv (.imm w w.bits) "bs"
    trapIf c .badShift
    bin (if op == .shlChecked then .shl else .lshr) w lv rv
  | .shlInRange => bin .shl w lv rv
  | .lshrInRange => bin .lshr w lv rv
  | .eq => bin .eq w lv rv
  | .ne => bin .ne w lv rv
  | .ult => bin .ult w lv rv
  | .ule => bin .ule w lv rv
  | .ugt => bin .ugt w lv rv
  | .uge => bin .uge w lv rv
  -- signed (SPEC-v2 §2.3): the trap first, then the result
  | .saddChecked =>
    let s ← bin .add w lv rv
    let x ← bin .xor w lv s
    let y ← bin .xor w rv s
    let a ← bin .and w x y
    let c ← bin .slt w a (.imm w 0) "ovf"
    trapIf c .overflow
    pure s
  | .ssubChecked =>
    let s ← bin .sub w lv rv
    let x ← bin .xor w lv rv
    let y ← bin .xor w lv s
    let a ← bin .and w x y
    let c ← bin .slt w a (.imm w 0) "ovf"
    trapIf c .overflow
    pure s
  | .smulChecked =>
    if w.bits ≤ 32 then
      let sa ← fresh (.bv .w64); emit (.sext sa w .w64 lv)
      let sb ← fresh (.bv .w64); emit (.sext sb w .w64 rv)
      let p ← bin .mul .w64 (.local sa) (.local sb)
      let t ← fresh (.bv w); emit (.trunc t .w64 w p)
      let st ← fresh (.bv .w64); emit (.sext st w .w64 (.local t))
      let c ← bin .ne .w64 p (.local st) "ovf"
      trapIf c .overflow
      pure (.local t)
    else if w == .w64 then
      let r ← bin .mul w lv rv
      let h ← bin .mulhiS w lv rv
      let s ← bin .ashr w r (.imm w 63)
      let c ← bin .ne w h s "ovf"
      trapIf c .overflow
      pure r
    else
      -- 128 bits: the checked unsigned product of the magnitudes, then the signed bound
      let mag (x : Operand) : M Operand := do
        let n ← bin .slt w x (.imm w 0) "neg"
        let m ← bin .sub w (.imm w 0) x
        let d ← fresh (.bv w)
        emit (.select d (.bv w) n m x)
        pure (.local d)
      let ua ← mag lv
      let ub ← mag rv
      let p ← bin .mul w ua ub
      let nz ← bin .ne w ua (.imm w 0)
      let (_, chk) ← collect do
        let q ← bin .udiv w p ua
        let c ← bin .ne w q ub "ovf"
        trapIf c .overflow
      emit (.ite nz chk [])
      let na ← bin .slt w lv (.imm w 0)
      let nb ← bin .slt w rv (.imm w 0)
      let ng ← bin .xor .w1 na nb
      let ngw ← fresh (.bv w); emit (.zext ngw .w1 w ng)
      let lim ← bin .add w (.imm w (w.minBits - 1)) (.local ngw)
      let c ← bin .ugt w p lim "ovf"
      trapIf c .overflow
      bin .mul w lv rv
  | .sdivChecked | .sremChecked =>
    let c ← bin .eq w rv (.imm w 0) "dz"
    trapIf c .divByZero
    let m ← bin .eq w lv (.imm w w.minBits)
    let n1 ← bin .eq w rv (.imm w w.mask)
    let c2 ← bin .and .w1 m n1 "ovf"
    trapIf c2 .overflow
    bin (if op == .sdivChecked then .sdiv else .srem) w lv rv
  | .ashrChecked =>
    let c ← bin .uge w rv (.imm w w.bits) "bs"
    trapIf c .badShift
    bin .ashr w lv rv
  | .ashrInRange => bin .ashr w lv rv
  | .slt => bin .slt w lv rv
  | .sle => bin .sle w lv rv
  | .sgt => bin .sgt w lv rv
  | .sge => bin .sge w lv rv
  | .and | .or => fail "unreachable: short-circuit op"

/-- `lv && rhs` / `lv || rhs`: `rhs` (the lowering of the right operand) runs only in the arm
that needs it. -/
def shortCircuit (op : Core.BinOp) (lv : Operand) (rhs : M Operand) : M Operand := do
  let s ← fresh (.bv .w1) (if op == .and then "and" else "or") true
  let (_, rb) ← collect (do emit (.mov s (← rhs)))
  if op == .and then emit (.ite lv rb [.mov s .false_])
  else emit (.ite lv [.mov s .true_] rb)
  pure (.local s)

/-- `~v` (`bnot`, at the width of `t`) or `!v` (`not`, a `bv 1`). -/
def unaryScheme (t : Ty) (op : Core.UnOp) (v : Operand) : M (Option Operand) := do
  let w ← match op with
    | .bnot => wOfTy t
    | .not => pure .w1
  let d ← fresh (.bv w)
  emit (.not d w v)
  pure (some (.local d))

/-- A conversion of `v : bv fw` (source type `aty`) to `t : bv tw` (not from a float). -/
def castScheme (t aty : Ty) (k : Core.CastKind) (fw tw : W) (v : Operand) :
    M (Option Operand) := do
  if k == .checked then
    -- `x.checkedT()` (SPEC-v2 §2.3): overflow iff the number is outside `T`, decided at
    -- the source width, then the bits are converted
    let ss := aty.isSInt
    let ts := t.isSInt
    let cs : List Operand ← if ss then do
        let neg ← bin .slt fw v (.imm fw 0) "ovf"
        if ts then
          if tw.bits < fw.bits then
            let lo ← bin .slt fw v (.imm fw (fw.ofInt (-(tw.minBits : Int)))) "ovf"
            let hi ← bin .sgt fw v (.imm fw (tw.minBits - 1)) "ovf"
            pure [lo, hi]
          else pure []
        else
          if tw.bits < fw.bits then
            pure [neg, ← bin .ugt fw v (.imm fw tw.mask) "ovf"]
          else pure [neg]
      else
        -- an unsigned source: one upper bound, if the target's maximum is below the source's
        let mx := if ts then tw.minBits - 1 else tw.mask
        if mx < fw.mask then pure [← bin .ugt fw v (.imm fw mx) "ovf"] else pure []
    for c in cs do trapIf c .overflow
    if fw == tw then return some v
    let d ← fresh (.bv tw)
    if tw.bits < fw.bits then emit (.trunc d fw tw v)
    else if ss then emit (.sext d fw tw v)
    else emit (.zext d fw tw v)
    return some (.local d)
  if fw == tw then pure (some v)
  else
    let d ← fresh (.bv tw)
    match k with
    | .zext | .boolToUInt => emit (.zext d fw tw v)
    | .trunc => emit (.trunc d fw tw v)
    | .sext => emit (.sext d fw tw v)
    | .checked => pure ()
    pure (some (.local d))

/-- `if (cv) th else el` with the lowered arms `th`, `el`: a unit `ite`, or both arms move
their value into one mutable slot. -/
def iteScheme (t : Ty) (cv : Operand) (th el : M (Option Operand)) : M (Option Operand) := do
  if t.isUnit then
    let (_, tb) ← collect (do let _ ← th)
    let (_, eb) ← collect (do let _ ← el)
    emit (.ite cv tb eb)
    pure none
  else
    let s ← fresh (← vtyOf t) "ite" true
    let (_, tb) ← collect (do emit (.mov s (← need (← th))))
    let (_, eb) ← collect (do emit (.mov s (← need (← el))))
    emit (.ite cv tb eb)
    pure (some (.local s))

/-- `val name = v` / `var name = v` of a scalar: a `var` gets a slot, a `val` the value
(copied out of a slot, `stabilize`). -/
def letScheme (name : String) (ty : Ty) (mutable : Bool) (v : Operand) : M Unit := do
  if mutable then
    let vt ← vtyOf ty
    let sl ← fresh vt name true
    emit (.mov sl v)
    modify fun s => { s with varSlots := s.varSlots.insert sl }
    bindVar name (.slot sl (match vt with | .bv w => w | _ => .w1))
  else
    bindVar name (.val (some (← stabilize v)))

/-- `for (var in lv until hv) body` once the bounds are lowered: a counter slot, the exit
test at the top of each pass, the body (`inner`, given the exit label `break` goes to),
the increment (it cannot wrap: `i < hv ≤ 2^w - 1`). -/
def forScheme (fw : W) (var : String) (lv hv : Operand) (inner : String → M Unit) : M Unit := do
  let i ← fresh (.bv fw) var true
  emit (.mov i lv)
  let exit ← newLabel "for_end"
  let lp ← newLabel "for"
  let (_, b) ← collect do
    let c ← bin .uge fw (.local i) hv
    emit (.brIf c exit)
    bindVar var (.val (some (.local i)))
    inner exit
    -- cannot wrap: i < hi ≤ 2^w - 1
    emit (.bin i .add fw (.local i) (.imm fw 1))
    emit (.br lp)
  emit (.block exit [.loop lp b])

/-- Does `is` call a function or loop (at any depth)? -/
partial def callsOrLoops (is : List Inst) : Bool := is.any fun
  | .call .. | .loop .. => true
  | .block _ b => callsOrLoops b
  | .ite _ t e => callsOrLoops t || callsOrLoops e
  | _ => false

mutual

/-- Evaluate a scalar (or `Unit`) expression. -/
partial def scalar (e : Core.Expr) : M (Option Operand) := do
  match e with
  | .lit t n => pure (some (.imm (← wOfTy t) n))
  | .boolLit _ b => pure (some (.imm .w1 (if b then 1 else 0)))
  | .unit _ => pure none
  | .var t n m =>
    match (← get).vars[n]? with
    | some (.val o) => pure o
    | some (.slot id _) => pure (some (.local id))
    | some (.mem p) =>
      let v ← loadTy t { base := p }
      -- a heap value moves (SPEC-v3 §2.3): its cell keeps the shared empty block
      if t.isHeap && m == .own then
        emit (.store .w64 { base := p } (← emptyBlock))
      pure v
    | some (.slice ..) => fail s!"slice {n} used as a value"
    | none => fail s!"unbound variable {n}"
  | .const _ n => constOperand n
  | .unary t op a =>
    let v ← need (← scalar a)
    unaryScheme t op v
  | .binary _ pos op l r => atSite pos (exprText 4 e) (binary op l r)
  | .cast t k a =>
    let v ← need (← scalar a)
    let tw ← wOfTy t
    let fw ← wOfTy a.ty
    if a.ty.isFloat then
      -- a float truncated toward zero (SPEC-v3 §5.7): `overflow` unless it fits, then the
      -- conversion (total: `0` where it does not fit, so the optimizer may move it)
      let sg := t.isSInt
      let ok ← fresh (.bv .w1)
      emit (.prim [ok] (.float (.toIntOk sg fw tw)) [v])
      let bad ← fresh (.bv .w1)
      emit (.not bad .w1 (.local ok))
      trapIf (.local bad) .overflow
      let d ← fresh (.bv tw)
      emit (.prim [d] (.float (.toInt sg fw tw)) [v])
      return some (.local d)
    castScheme t a.ty k fw tw v
  | .intrinsic t op args =>
    let vs ← scalarsInOrder args
    let tw ← wOfTy t
    match op, vs with
    | .mulHi, [a, b] =>
      if tw.bits > 64 then fail "mulHi at 128 bits is not supported"
      some <$> bin .mulhiU tw a b
    | .mulWide, [a, b] =>
      let aw ← wOfTy (args.headD default).ty
      let za ← fresh (.bv tw); emit (.zext za aw tw a)
      let zb ← fresh (.bv tw); emit (.zext zb aw tw b)
      some <$> bin .mul tw (.local za) (.local zb)
    | .rotl, [x, k] => some <$> bin .rotl tw x k
    | .rotr, [x, k] => some <$> bin .rotr tw x k
    | .smulHi, [a, b] =>
      if tw.bits > 64 then fail "mulHi at 128 bits is not supported"
      some <$> bin .mulhiS tw a b
    | .smulWide, [a, b] =>
      let aw ← wOfTy (args.headD default).ty
      let sa ← fresh (.bv tw); emit (.sext sa aw tw a)
      let sb ← fresh (.bv tw); emit (.sext sb aw tw b)
      some <$> bin .mul tw (.local sa) (.local sb)
    | .uabs, [x] =>
      -- branch-free (the masked form, also for a secret `x`): `m = x >> (w-1)` is all ones
      -- iff `x < 0`, and `(x ^ m) - m` negates exactly then
      let m ← bin .ashr tw x (.imm tw (tw.bits - 1))
      let t ← bin .xor tw x m
      some <$> bin .sub tw t m
    | _, _ => fail s!"intrinsic {op.name}: wrong number of arguments"
  | .call t pos callee args => atSite pos (exprText 4 e) (callE t callee args none)
  | .field t recv rname _ idx =>
    if let .var _ n _ := recv then
      if let some o := (← get).vcFields[n]? then return some o
    let a ← aggPtr recv
    loadTy t (addOffset a (← fieldOff rname idx))
  | .index t pos arr idx chk =>
    let a ← atSite pos (exprText 4 e) (elemAddr arr idx chk)
    loadTy t a
  -- a literal condition (`isPlain<T>()` after Mono, SPEC-v3 §3.2): only the branch taken
  | .ite _ (.boolLit _ b) th el => scalar (if b then th else el)
  | .ite t c th el =>
    let cv ← need (← scalar c)
    iteScheme t cv (withHeapScope (scalar th)) (withHeapScope (scalar el))
  | .block _ ss r => cowBlock ss r scalar
  | .unreachable t =>
    trapNow .unreachable
    dummy t
  | .record .. | .arrayLit .. | .arrayRepeat .. =>
    fail "aggregate expression in scalar position"
  | .prim _ (.scalar (.expect v)) [a] => some <$> (do hinted v (← need (← scalar a)))
  | .prim t p args =>
    let rs ← primE p args
    if t.isUnit then pure none
    else match rs with
      | [r] => pure (some r)
      | _ => fail s!"primitive {p.name} with {rs.length} results in scalar position"
  | .tuple .. => fail "tuple expression in scalar position"
  | .ofPlace t p =>
    match ← placeLoc p with
    | .mem a =>
      let v ← loadTy t a
      -- a heap element read as a value is a second reference (SPEC-v3 §2.13: generic code
      -- copies elements; user code reaches here through `share()` only)
      if t.isHeap then emit (.call .direct [] Heap.shareFn [← need v])
      pure v
    | .val o => pure o
    | .slot id _ => pure (some (.local id))
  | .sliceOp _ _ .arena [] [b] _ => withArena (scalar b)
  | .sliceOp t pos op places args chk => atSite pos (exprText 4 e) do
    if op.isBuf then bufOp t op places args
    else if op.isRaw then rawOp t op args
    else if op.isAtomic then atomicOp t op places args
    else sliceOp op places args chk
  | .construct .. => fail "aggregate expression in scalar position"
  | .variantField t x v k =>
    let a ← aggPtr x
    let fa ← variantFieldAddr a x.ty v k
    let h ← loadTy t fa
    -- a handle moved out of an owned enum value (SPEC-v3 §2.3): the value keeps the shared
    -- empty block there, so its own drop does not release it again
    if t.isHeap && (x matches .var _ _ .own) then emit (.store .w64 fa (← emptyBlock))
    pure h
  | .unwrapFail t _ =>
    trapNow .unwrap
    dummy t
  | .cases t scrut arms dflt =>
    if t.isUnit then
      casesChain scrut arms dflt fun b => do let _ ← scalar b
      pure none
    else
      let s ← fresh (← vtyOf t) "when" true
      casesChain scrut arms dflt fun b => do emit (.mov s (← need (← scalar b)))
      pure (some (.local s))

/-- `when` on a sum type (SPEC-v3 §1.4): load the tag once, then one `switch` on it (three
branches or more) or an `ite` chain in arm order; the last arm of an exhaustive `when` (no
`default`) is taken without a test, as the switch's default. `body` lowers an arm body into
the current block. -/
partial def casesChain (scrut : Core.Expr) (arms : List Core.CaseArm)
    (dflt : Option Core.Expr) (body : Core.Expr → M Unit) : M Unit := do
  let d ← enumDef scrut.ty
  let tw := wOf d.tagWidth
  let a ← aggPtr scrut
  let tag ← fresh (.bv tw) "tag"
  emit (.load tag tw a)
  -- Use the maximum discriminant, since explicit values may have holes.
  let hi := d.variants.foldl (fun n v => max n (v.discr + 1)) 0
  if hi > 0 && hi < tw.modulus then
    modify fun s => { s with loadBounds := s.loadBounds.push (tag, hi) }
  casesArms d tw tag arms dflt body

partial def casesArms (d : Core.DataDef) (tw : W) (tag : LocalId) (arms : List Core.CaseArm)
    (dflt : Option Core.Expr) (body : Core.Expr → M Unit) : M Unit := do
  if arms.length + (if dflt.isSome then 1 else 0) ≥ 3 then
    -- a flat dispatch on the tag: O(1) depth however many variants (a C `switch`)
    let (keyed, last) := match dflt with
      | some e => (arms, some e)
      | none => (arms.dropLast, arms.getLast?.map (Core.CaseArm.body ·))
    let mut seen : List Nat := []
    let mut swArms : Array (List Nat × List Inst) := #[]
    for arm in keyed do
      let ks := (arm.variants.map fun v => ((d.variants[v]?).map (Core.VariantDef.discr ·)).getD 0).eraseDups
      -- a variant an earlier arm takes never reaches this one (switch keys are distinct)
      let ks := ks.filter (!seen.contains ·)
      seen := seen ++ ks
      let (_, b) ← collect (withHeapScope (body arm.body))
      if !ks.isEmpty then swArms := swArms.push (ks, b)
    let (_, db) ← collect (withHeapScope (match last with
      | some e => body e
      | none => trapNow .unreachable))
    emit (.switch (.local tag) tw swArms.toList db)
    return
  match arms with
  | [] => match dflt with
    | some e => body e
    | none => trapNow .unreachable
  | arm :: rest =>
    if rest.isEmpty && dflt.isNone then body arm.body
    else
      let mut c : Option Operand := none
      for v in arm.variants do
        let discr := ((d.variants[v]?).map (·.discr)).getD 0
        let cv ← bin .eq tw (.local tag) (.imm tw discr) "is"
        c ← match c with
          | none => pure (some cv)
          | some c0 => some <$> bin .or .w1 c0 cv "is"
      let cond ← need c
      let (_, tb) ← collect (withHeapScope (body arm.body))
      let (_, eb) ← collect (withHeapScope (casesArms d tw tag rest dflt body))
      emit (.ite cond tb eb)

/-- Apply a primitive: one fresh temp per result. -/
partial def primE (p : Prim) (args : List Core.Expr) : M (List Operand) := do
  let vs ← scalarsInOrder args
  let sig := p.flowSig
  let ds ← sig.results.mapM fun t => fresh t "pr"
  emit (.prim ds p vs)
  pure (ds.map Operand.local)

/-- Evaluate a tuple-typed (or any value-typed) expression to its component operands,
left to right (v1 §4.3). A non-tuple gives one operand, `Unit` none. -/
partial def multi (e : Core.Expr) : M (List Operand) := do
  match e.ty with
  | .tuple ts =>
    match e with
    | .tuple _ es => scalarsInOrder es
    | .call _ _ callee args => callMulti ts callee args
    | .prim _ p args => primE p args
    | .ite _ c th el =>
      let cv ← need (← scalar c)
      let slots ← ts.mapM fun t => do fresh (← vtyOf t) "ite" true
      let arm (x : Core.Expr) : M Unit := do
        let vs ← multi x
        for (s, v) in slots.zip vs do emit (.mov s v)
      let (_, tb) ← collect (withHeapScope (arm th))
      let (_, eb) ← collect (withHeapScope (arm el))
      emit (.ite cv tb eb)
      pure (slots.map Operand.local)
    | .block _ ss r => cowBlock ss r multi
    | .sliceOp _ _ .arena [] [b] _ => withArena (multi b)
    | .unreachable _ =>
      trapNow .unreachable
      (← ts.mapM dummy).mapM need
    | _ => fail "unsupported tuple-typed expression"
  | _ => do pure (← scalar e).toList

/-- Call a function with a tuple result: one destination per component. -/
partial def callMulti (ts : List Ty) (callee : String) (args : List Core.CallArg) :
    M (List Operand) := do
  let some f := (← read).funcs[callee]? | fail s!"unknown function {callee}"
  if f.params.length != args.length then
    fail s!"call of {callee}: expected {f.params.length} arguments, got {args.length}"
  let (ops, post) ← callArgs (f.params.zip args)
  recGuard f ops
  let ds ← ts.mapM fun t => do fresh (← vtyOf t) "call"
  let aops ← ensuresOps f ops post
  emit (.call (callKind (← read).env f) ds (callTarget (← read).env f) ops)
  post.forM emit
  assumeEnsures f aops (ds.map Operand.local)
  pure (ds.map Operand.local)

/-- Evaluate a slice place (v1 §3.3): address of its first element and its element count
(`bv 64`). An array place is a slice of its `N` elements. Checks of `sub` and of index
expressions happen here, root first. -/
partial def slicePlace (p : Core.Place) (write : Bool := false) : M (Addr × Operand) := do
  match p with
  | .sub _ pos base off n chk => atSite pos (placeText 4 p) do
    let (a, len) ← slicePlace base write
    let some et := base.elemTy? | fail s!"`sub` of a non-slice of type {base.ty}"
    let o ← need (← scalar off)
    let o ← if pureE n then pure o else stabilize o
    let k ← need (← scalar n)
    let k ← stabilize k
    if chk then
      -- off > len || n > len - off, written so that nothing overflows
      let c1 ← bin .ugt .w64 o len "oob"
      trapIf c1 .outOfBounds
      let room ← bin .sub .w64 len o "room"
      let c2 ← bin .ugt .w64 k room "oob"
      trapIf c2 .outOfBounds
    pure (← indexAddr a o (← sizeOf et), k)
  | .records ty _ base off n chk =>
    -- v2 §4.4: `n` records of `k` elements each from element `off`
    let (a, len) ← slicePlace base write
    let some et := base.elemTy? | fail s!"`records` of a non-slice of type {base.ty}"
    let .slice rt := ty | fail s!"`records` view of type {ty}"
    let es ← sizeOf et
    let kk := (← sizeOf rt) / es
    let o ← need (← scalar off)
    let o ← if pureE n then pure o else stabilize o
    let k ← need (← scalar n)
    let k ← stabilize k
    if chk then
      -- off > len || n > (len - off) / k, written so that nothing overflows
      let c1 ← bin .ugt .w64 o len "oob"
      trapIf c1 .outOfBounds
      let room ← bin .sub .w64 len o "room"
      let fit ← if kk == 1 then pure room else bin .udiv .w64 room (.imm .w64 kk) "fit"
      let c2 ← bin .ugt .w64 k fit "oob"
      trapIf c2 .outOfBounds
    pure (← indexAddr a o es, k)
  | _ =>
    match p.ty with
    | .slice _ =>
      match p with
      | .var _ n _ =>
        match (← get).vars[n]? with
        | some (.slice ptr len) => pure ({ base := ptr }, len)
        | _ => fail s!"slice variable {n} is not bound to a slice"
      | _ => fail "slice place that is neither a parameter nor a `sub`"
    | .array _ len =>
      let .mem a ← placeLoc p write | fail "array place that is not in memory"
      pure (a, .imm .w64 len)
    | .buf et =>
      -- a `Buf` is a slice of its elements; a writable view makes it unique first
      -- (SPEC-v3 §2.3: copy-on-write when a mutable view is created)
      -- (an element of a `Buf` of buffers: the outer block is made unique first, §2.13)
      let .mem cell ← placeLoc p write | fail "Buf place that is not in memory"
      let h ← cellHandle cell
      -- (the optimized pipeline: not when an earlier write made it unique, `cowFacts`)
      let key := cowChainP p
      let h ← if write && !(← read).parUniqueBufs && !(← cowKnown key) then do
          let h' ← uniqueH cell h (← lenOf h) et
          cowAdd key
          pure h'
        else pure h
      let len ← lenOf h
      assumeStableLen p len
      pure ({ base := h, offset := Heap.offData }, len)
    | t => fail s!"slice place of type {t}"

/-- The operations of unsafe code on `RawPtr` (SPEC-v3 §11.4): heap blocks, loads and stores
at an address and an offset. The permission token is a ghost (not an argument). -/
partial def rawOp (t : Ty) (op : Core.SliceOp) (args : List Core.Expr) : M (Option Operand) := do
  let vs ← scalarsInOrder args
  match op, vs with
  | .rawAlloc, [n] =>
    let d ← fresh .ptr "raw"
    emit (.halloc d n 16)
    pure (some (.local d))
  | .rawFree, [p] => emit (.hfree p); pure none
  | .rawLoad, [p, off] =>
    loadTy t { base := p, index := some off, scale := 1 }
  | .rawStore, [p, off, v] =>
    storeTy (args.getD 2 default).ty { base := p, index := some off, scale := 1 } (some v)
    pure none
  | .rawOffset, [p, k] =>
    let d ← fresh .ptr "raw"
    emit (.addr d { base := p, index := some k, scale := 1 })
    pure (some (.local d))
  | _, _ => fail "unsafe operation: bad arguments"

/-- An operation of `Atomic<T>` (SPEC-v3 §10.12) on element 0 of its cell (a `Buf` place):
a call of the `Flow.Atomic` helper of its operation and width. -/
partial def atomicOp (t : Ty) (op : Core.SliceOp) (places : List Core.Place) (args : List Core.Expr) :
    M (Option Operand) := do
  let .atomic aop := op | fail "atomic operation expected"
  let [p] := places | fail "an atomic operation takes its cell"
  let .buf et := p.ty | fail s!"atomic operation on a value of type {p.ty}"
  let w ← match ← elemSize et with
    | 4 => pure W.w32
    | 8 => pure W.w64
    | n => fail s!"atomic operation on {n}-byte elements"
  let .mem a ← placeLoc p | fail "an atomic's cell that is not in memory"
  let h ← cellHandle a
  let at_ ← fresh .ptr "cell"
  emit (.addr at_ { base := h, offset := Heap.offData })
  let vs ← scalarsInOrder args
  let d ← fresh (if aop == .cas then .bv .w1 else .bv w) "atomic"
  emit (.call .direct [d] (Atomic.fnName aop w) (.local at_ :: vs))
  let _ := t
  pure (some (.local d))

/-- The slice operations of v1 §3 (`Core.SliceOp`). -/
partial def sliceOp (op : Core.SliceOp) (places : List Core.Place) (args : List Core.Expr)
    (chk : Bool) : M (Option Operand) := do
  -- off > len || bytes > len - off
  let rangeCheck (off len : Operand) (bytes : Nat) : M Unit := do
    let c1 ← bin .ugt .w64 off len "oob"
    trapIf c1 .outOfBounds
    let room ← bin .sub .w64 len off "room"
    let c2 ← bin .ult .w64 room (.imm .w64 bytes) "oob"
    trapIf c2 .outOfBounds
  let swap (w : W) (v : Operand) : M Operand := do
    let d ← fresh (.bv w) "bsw"
    emit (.prim [d] (.scalar (.byteSwap w)) [v])
    pure (.local d)
  -- reverse the bytes of every lane: the big-endian loads and stores are the little-endian
  -- ones plus this byte shuffle (v1 §7.4)
  let vswap (lw : W) (n : Nat) (v : Operand) : M Operand := do
    if lw == .w8 then return v
    let k := lw.bytes
    let nb := n * k
    let bytes ← fresh (.vec .w8 nb) "vbytes"
    emit (.prim [bytes] (.vec (.cast lw n .w8 nb)) [v])
    let idx := (List.range nb).map fun i => (i / k) * k + (k - 1 - i % k)
    let rev ← fresh (.vec .w8 nb) "vrev"
    emit (.prim [rev] (.vec (.shuffle .w8 nb idx)) [.local bytes])
    let d ← fresh (.vec lw n) "vbsw"
    emit (.prim [d] (.vec (.cast .w8 nb lw n)) [.local rev])
    pure (.local d)
  match op, places, args with
  | .len, [p], [] => do pure (some (← slicePlace p).2)
  | .load w be, [p], [off] =>
    let (a, len) ← slicePlace p
    let o ← need (← scalar off)
    if chk then rangeCheck o len w.bytes
    let fw := wOf w
    let d ← fresh (.bv fw) "ld"
    emit (.load d fw (← indexAddr a o 1))
    if be then some <$> swap fw (.local d) else pure (some (.local d))
  | .store w be, [p], [off, v] =>
    let (a, len) ← slicePlace p true
    let o ← need (← scalar off)
    let o ← if pureE v then pure o else stabilize o
    let x ← need (← scalar v)
    if chk then rangeCheck o len w.bytes
    let fw := wOf w
    let x ← if be then swap fw x else pure x
    emit (.store fw (← indexAddr a o 1) x)
    pure none
  | .vload w n be elems, [p], [off] =>
    let (a, len) ← slicePlace p
    let o ← need (← scalar off)
    let lw := wOf w
    if chk then rangeCheck o len (if elems then n else n * lw.bytes)
    let d ← fresh (.vec lw n) "vld"
    emit (.vload d lw n (← indexAddr a o (if elems then lw.bytes else 1)))
    if be then some <$> vswap lw n (.local d) else pure (some (.local d))
  | .vstore w n be elems, [p], [v, off] =>
    -- the vector first, then the place and the offset (v1 §7.3)
    let x ← need (← scalar v)
    let x ← if placePure p && pureE off then pure x else stabilize x
    let (a, len) ← slicePlace p true
    let o ← need (← scalar off)
    let lw := wOf w
    if chk then rangeCheck o len (if elems then n else n * lw.bytes)
    let x ← if be then vswap lw n x else pure x
    emit (.vstore lw n (← indexAddr a o (if elems then lw.bytes else 1)) x)
    pure none
  | .copyFrom, [dst, src], [] =>
    let (da, dlen) ← slicePlace dst true
    let dp ← materialize da
    let (sa, slen) ← slicePlace src
    if chk then
      let c ← bin .ne .w64 dlen slen "oob"
      trapIf c .outOfBounds
    let some et := dst.elemTy? | fail "copyFrom: destination is not a slice"
    let sz ← sizeOf et
    let bytes ← if sz == 1 then pure dlen else bin .mul .w64 dlen (.imm .w64 sz) "nbytes"
    emit (.copyBytes { base := dp } sa bytes)
    pure none
  | .fill, [dst], [v] =>
    let (da, dlen) ← slicePlace dst true
    let dp ← materialize da
    let x ← need (← scalar v)
    let x ← stabilize x
    let some et := dst.elemTy? | fail "fill: destination is not a slice"
    let sz ← sizeOf et
    if sz == 1 then emit (.fillBytes { base := dp } x dlen)
    else
      let i ← fresh (.bv .w64) "fill" true
      emit (.mov i (.imm .w64 0))
      let exit ← newLabel "fill_end"
      let lp ← newLabel "fill"
      let (_, body) ← collect do
        let c ← bin .uge .w64 (.local i) dlen
        emit (.brIf c exit)
        storeTy et { base := dp, index := some (.local i), scale := sz } (some x)
        emit (.bin i .add .w64 (.local i) (.imm .w64 1))
        emit (.br lp)
      emit (.block exit [.loop lp body])
    pure none
  | .disjoint, _, [a1, n1, a2, n2] =>
    -- v2 §4.2: nested guards reach `trap overlap` only when all four disjuncts are false
    -- (`n1 = 0`, `n2 = 0`, `a1 + n1 ≤ a2`, `a2 + n2 ≤ a1`). The places are not evaluated.
    let vs ← scalarsInOrder [a1, n1, a2, n2]
    let [x1, k1, x2, k2] := vs | fail "disjoint: four operands expected"
    if chk then
      let c1 ← bin .ne .w64 k1 (.imm .w64 0) "ovl"
      let (_, inner) ← collect do
        let c2 ← bin .ne .w64 k2 (.imm .w64 0) "ovl"
        let (_, inner2) ← collect do
          let e1 ← bin .add .w64 x1 k1 "end"
          let c3 ← bin .ugt .w64 e1 x2 "ovl"
          let (_, inner3) ← collect do
            let e2 ← bin .add .w64 x2 k2 "end"
            let c4 ← bin .ugt .w64 e2 x1 "ovl"
            trapIf c4 .overlap
          emit (.ite c3 inner3 [])
        emit (.ite c2 inner2 [])
      emit (.ite c1 inner [])
    pure none
  | _, _, _ => fail "malformed slice operation"

/-- The `Buf<T>` operations (SPEC-v3 §2.2, `Core.SliceOp.buf*`): arguments first, then the
buffer's handle; writes make it unique (and grow it) through `Heap.reserveFn`. -/
partial def bufOp (ty : Ty) (op : Core.SliceOp) (places : List Core.Place) (args : List Core.Expr) :
    M (Option Operand) := do
  -- the cell of a `Buf` place (a local, or the caller's cell behind a `&`/`&mut` parameter;
  -- an element of a `Buf` of buffers is a cell in a block made unique first, §2.13)
  let cellOf (p : Core.Place) : M Addr := do
    let write := op != .bufShare
    let .mem a ← placeLoc p write | fail "Buf place that is not in memory"
    pure a
  let elemOf (t : Ty) : M Ty := match t with
    | .buf e => pure e
    | t => fail s!"Buf operation on a value of type {t}"
  -- element `i` of the block `h`
  let elemAddr (h : Operand) (i : Operand) (et : Ty) : M Addr := do
    pure { base := h, index := some i, scale := ← elemSize et, offset := Heap.offData }
  -- heap elements (SPEC-v3 §2.13): a second reference to, or a drop of, the heap parts of
  -- the elements `from ≤ k < to` of the block `h` (nothing for other elements)
  let heapRange (share : Bool) (h : Operand) (from_ to : Operand) (et : Ty) : M Unit := do
    if (← read).env.holdsHeap et then
      let i := (← read).heapTb.idx (Ty.buf et)
      emit (.call .direct [] (if share then HeapEnum.eshareName i else HeapEnum.edropName i)
        [h, from_, to])
  -- an element value (in a local or a temporary) parked while the place is evaluated
  let parkElem (et : Ty) (x : Option Operand) (tmp : Option Addr) : M (List Operand) := do
    match tmp, x with
    | some t, _ => if ← isHeapRec et then parkAt t et else pure []
    | none, some h => if et.isHeap then parkHandle h et else pure []
    | none, none => pure []
  match op, places, args with
  | .bufNew, [], [] => some <$> emptyBlock
  | .bufLit bytes, [], [] =>
    match (← read).litNames[bytes]? with
    | some seg => some <$> dataPtr seg
    | none => fail "a Bytes literal without a data segment"
  | .bufWithCap, [], [n] =>
    let k ← need (← scalar n)
    some <$> allocH k (.imm .w64 0) (← elemOf ty)
  | .bufZeros, [], [n] =>
    let k ← need (← scalar n)
    -- the length as a fact (`lenScope`): a value no later assignment of a `var` changes
    let len ← if (← read).cowOn && !(← get).ghost then some <$> stabilize k else pure none
    let h ← allocH k k (← elemOf ty)
    modify fun s => { s with lastZeros := len }
    pure (some h)
  | .bufShare, [p], [] =>
    let h ← cellHandle (← cellOf p)
    emit (.call .direct [] Heap.shareFn [h])
    pure (some h)
  | .bufPush, [p], [v] =>
    let et ← elemOf p.ty
    -- the element first (an aggregate into a temporary, moved into the buffer after the
    -- reserve: its handles change owner, so the temporary is not a cell)
    let x ← if et.isAggregate then pure none else some <$> (stabilize (← need (← scalar v)))
    let tmp ← if et.isAggregate then some <$> aggCopy v else pure none
    let held ← if exitsP p then parkElem et x tmp else pure []
    let cell ← cellOf p
    unpark held
    let h ← cellHandle cell
    let len ← lenOf h
    let len1 ← bin .add .w64 len (.imm .w64 1) "len"
    let h ← reserveH h len1 et
    emit (.store .w64 cell h)
    cowAdd (cowChainP p)
    match tmp with
    | some t =>
      let n ← sizeOf et
      if n > 0 then emit (.memcpy (← elemAddr h len et) t n)
    | none => storeTy et (← elemAddr h len et) x
    emit (.store .w64 { base := h, offset := Heap.offLen } len1)
    pure none
  | .bufPushInt w be, [p], [v] =>
    let x ← need (← scalar v)
    let x ← stabilize x
    let fw := wOf w
    let x ← if be then do
        let d ← fresh (.bv fw) "bsw"
        emit (.prim [d] (.scalar (.byteSwap fw)) [x])
        pure (Operand.local d)
      else pure x
    let cell ← cellOf p
    let h ← cellHandle cell
    let len ← lenOf h
    let len1 ← bin .add .w64 len (.imm .w64 w.bytes) "len"
    let h ← reserveH h len1 .u8
    emit (.store .w64 cell h)
    cowAdd (cowChainP p)
    emit (.store fw { base := h, index := some len, scale := 1, offset := Heap.offData } x)
    emit (.store .w64 { base := h, offset := Heap.offLen } len1)
    pure none
  | .bufAppend, [p, src], [] =>
    let et ← elemOf p.ty
    let (sa, slen) ← slicePlace src
    let sp ← materialize sa
    let cell ← cellOf p
    let h ← cellHandle cell
    let len ← lenOf h
    let total ← bin .add .w64 len slen "len"
    let h ← reserveH h total et
    emit (.store .w64 cell h)
    let esz ← elemSize et
    -- nothing to write when the source is empty: `h` may then be the immortal empty block
    -- (`reserve(empty, 0)` is the block itself, §2.4), whose header must not be stored to
    let some_ ← bin .ne .w64 slen (.imm .w64 0) "nonempty"
    let (_, body) ← collect do
      let bytes ← if esz == 1 then pure slen else bin .mul .w64 slen (.imm .w64 esz) "nbytes"
      let dst ← materialize (← elemAddr h len et)
      emit (.copyBytes { base := dst } { base := sp } bytes)
      emit (.store .w64 { base := h, offset := Heap.offLen } total)
      heapRange true h len total et
    emit (.ite some_ body [])
    pure none
  | .bufResize, [p], [n, fill] | .bufResizeUninit, [p], [n, fill] =>
    let et ← elemOf p.ty
    let k ← need (← scalar n)
    let k ← stabilize k
    let agg := et.isAggregate
    let hp := (← read).env.holdsHeap et
    -- `resizeUninit` (unsafe code, SPEC-v3 §11.4): compiled code leaves the new slots of
    -- plain elements unfilled; the reference path fills them as `resize`
    let uninit := op == .bufResizeUninit && (← read).assumes && !hp
    -- the fill value: a scalar or handle in a local, an aggregate in a temporary
    let f ← if agg then pure none else some <$> (stabilize (← need (← scalar fill)))
    let ftmp ← if agg then some <$> aggCopy fill else pure none
    -- a fill value no element takes (no growth) is dropped (SPEC-v3 §2.13)
    let dropFill : M Unit := do
      if hp then
        match ftmp, f with
        | some t, _ => dropSlots t et
        | none, some x => dropHandleTy et x
        | _, _ => pure ()
    let held ← if exitsP p then parkElem et f ftmp else pure []
    let cell ← cellOf p
    unpark held
    let h ← cellHandle cell
    let len ← lenOf h
    let shrink ← bin .ult .w64 k len "shrink"
    let grow ← bin .ugt .w64 k len "grow"
    let (_, sb) ← collect do
      let h' ← reserveH h len et
      emit (.store .w64 cell h')
      emit (.store .w64 { base := h', offset := Heap.offLen } k)
      heapRange false h' k len et
      dropFill
    let (_, gb) ← collect do
      let h' ← reserveH h k et
      emit (.store .w64 cell h')
      let esz ← elemSize et
      if uninit then pure ()
      else if esz == 1 && et != .bool && !agg then
        let cnt ← bin .sub .w64 k len "cnt"
        let at_ ← materialize (← elemAddr h' len et)
        emit (.fillBytes { base := at_ } (f.getD (.imm .w8 0)) cnt)
      else
        let i ← fresh (.bv .w64) "fill" true
        emit (.mov i len)
        let exit ← newLabel "resize_end"
        let lp ← newLabel "resize"
        let (_, body) ← collect do
          let c ← bin .uge .w64 (.local i) k
          emit (.brIf c exit)
          match ftmp with
          | some t =>
            let sz ← sizeOf et
            if sz > 0 then emit (.memcpy (← elemAddr h' (.local i) et) t sz)
          | none => storeTy et (← elemAddr h' (.local i) et) f
          emit (.bin i .add .w64 (.local i) (.imm .w64 1))
          emit (.br lp)
        emit (.block exit [.loop lp body])
      emit (.store .w64 { base := h', offset := Heap.offLen } k)
      -- the fill value moved into the first new element; the others are second references
      if hp then
        let l1 ← bin .add .w64 len (.imm .w64 1) "first"
        heapRange true h' l1 k et
    let (_, eqb) ← collect dropFill
    emit (.ite shrink sb [.ite grow gb eqb])
    pure none
  | .bufTruncate, [p], [n] =>
    let et ← elemOf p.ty
    let k ← need (← scalar n)
    let k ← stabilize k
    let cell ← cellOf p
    let h ← cellHandle cell
    let len ← lenOf h
    let shrink ← bin .ult .w64 k len "shrink"
    let (_, sb) ← collect do
      let h' ← reserveH h len et
      emit (.store .w64 cell h')
      -- the length first, so that the dropped elements are gone from the buffer
      emit (.store .w64 { base := h', offset := Heap.offLen } k)
      heapRange false h' k len et
    emit (.ite shrink sb [])
    pure none
  | .bufSwap, [p], [] =>
    -- `b.makeUnique()`: detach a shared buffer in place so subsequent writes skip CoW checks
    let et ← elemOf p.ty
    let cell ← cellOf p
    let h ← cellHandle cell
    let len ← lenOf h
    assumeStableLen p len
    let _ ← if ← cowKnown (cowChainP p) then pure h else uniqueH cell h len et
    cowAdd (cowChainP p)
    pure none
  | .bufSwap, [p], [i, j] =>
    -- both indices checked against the length (`i` first), then the block made unique, then
    -- the two elements exchanged as bytes: a move, no reference count changes (§2.13)
    let et ← elemOf p.ty
    let ops ← scalars [i, j]
    let iv ← stabilize (← need (ops.getD 0 none))
    let jv ← stabilize (← need (ops.getD 1 none))
    let cell ← cellOf p
    let h ← cellHandle cell
    let len ← lenOf h
    assumeStableLen p len
    let ci ← bin .uge .w64 iv len "oob"
    trapIf ci .outOfBounds
    let cj ← bin .uge .w64 jv len "oob"
    trapIf cj .outOfBounds
    let h ← if ← cowKnown (cowChainP p) then pure h else uniqueH cell h len et
    cowAdd (cowChainP p)
    let n ← sizeOf et
    if n > 0 then
      let ai ← elemAddr h iv et
      let aj ← elemAddr h jv et
      if et.isAggregate then
        -- word by word, both words loaded before either is stored (`i = j` is a no-op)
        for (off, w) in swapChunks n do
          let x ← fresh (.bv w) "swx"
          let y ← fresh (.bv w) "swy"
          emit (.load x w (addOffset ai off))
          emit (.load y w (addOffset aj off))
          emit (.store w (addOffset ai off) (.local y))
          emit (.store w (addOffset aj off) (.local x))
      else
        let x ← loadTy et ai
        let y ← loadTy et aj
        storeTy et ai y
        storeTy et aj x
    pure none
  | .bufSwap, [p, q], [i, j] =>
    -- `p.swapWith(i, q, j)` (two different roots): `i < p.len` then `j < q.len` checked,
    -- both blocks made unique (`p` first), then `p[i]` and `q[j]` exchanged: a move (§2.13)
    let et ← elemOf p.ty
    let ops ← scalars [i, j]
    let iv ← stabilize (← need (ops.getD 0 none))
    let jv ← stabilize (← need (ops.getD 1 none))
    let cp ← cellOf p
    let cq ← cellOf q
    let hp ← cellHandle cp
    let lp ← lenOf hp
    assumeStableLen p lp
    let hq ← cellHandle cq
    let lq ← lenOf hq
    assumeStableLen q lq
    let ci ← bin .uge .w64 iv lp "oob"
    trapIf ci .outOfBounds
    let cj ← bin .uge .w64 jv lq "oob"
    trapIf cj .outOfBounds
    let hp ← if ← cowKnown (cowChainP p) then pure hp else uniqueH cp hp lp et
    cowAdd (cowChainP p)
    let hq ← if ← cowKnown (cowChainP q) then pure hq else uniqueH cq hq lq et
    cowAdd (cowChainP q)
    let n ← sizeOf et
    if n > 0 then
      let ai ← elemAddr hp iv et
      let aj ← elemAddr hq jv et
      if et.isAggregate then
        for (off, w) in swapChunks n do
          let x ← fresh (.bv w) "swx"
          let y ← fresh (.bv w) "swy"
          emit (.load x w (addOffset ai off))
          emit (.load y w (addOffset aj off))
          emit (.store w (addOffset ai off) (.local y))
          emit (.store w (addOffset aj off) (.local x))
      else
        let x ← loadTy et ai
        let y ← loadTy et aj
        storeTy et ai y
        storeTy et aj x
    pure none
  | .bufOfSlice, [p], [] =>
    let et ← elemOf ty
    let (sa, slen) ← slicePlace p
    let sp ← materialize sa
    let h ← allocH slen slen et
    let esz ← elemSize et
    let bytes ← if esz == 1 then pure slen else bin .mul .w64 slen (.imm .w64 esz) "nbytes"
    emit (.copyBytes { base := h, offset := Heap.offData } { base := sp } bytes)
    heapRange true h (.imm .w64 0) slen et
    pure (some h)
  | _, _, _ => fail "malformed Buf operation"

/-- Evaluate scalar expressions left to right, snapshotting slot reads that a later operand
could overwrite and parking heap values a later operand could leave behind. -/
partial def scalars (es : List Core.Expr) : M (List (Option Operand)) := do
  match es with
  | [] => pure []
  | e :: rest =>
    let v ← scalar e
    let v ← if rest.all pureE then pure v else v.mapM stabilize
    let held ← match v with
      | some h => if e.ty.isHeap && rest.any exitsE then parkHandle h e.ty else pure []
      | none => pure []
    let vs ← scalars rest
    unpark held
    pure (v :: vs)

/-- `scalars` of operands that all have a value: the one way to lower several operands of an
operation (a bare `mapM scalar` reads a `var` after a later operand changed it). -/
partial def scalarsInOrder (es : List Core.Expr) : M (List Operand) := do
  (← scalars es).mapM need

partial def binary (op : Core.BinOp) (l r : Core.Expr) : M (Option Operand) := do
  match op with
  | .and | .or =>
    let lv ← need (← scalar l)
    some <$> shortCircuit op lv (withHeapScope (do need (← scalar r)))
  | _ =>
    let lv ← need (← scalar l)
    let lv ← if pureE r then pure lv else stabilize lv
    let rv ← need (← scalar r)
    let w ← wOfTy l.ty
    let res ← binScheme op w lv rv
    pure (some res)

/-- Is `e` (part of) a constant at a fixed offset? Its memory is a data segment that nothing
writes, and its address depends on no variable. -/
partial def constPlace : Core.Expr → Bool
  | .const .. => true
  | .field _ r _ _ _ => constPlace r
  | .index _ _ a (.lit ..) _ => constPlace a
  | _ => false

/-- Address of `arr[idx]` (with its bounds check). -/
partial def elemAddr (arr idx : Core.Expr) (chk : Bool) : M Addr := do
  let some (et, len) := arr.ty.array? | fail s!"indexing a non-array of type {arr.ty}"
  -- the array is evaluated before the index; copy it if the index could modify it
  let a ← if pureE idx || constPlace arr then aggPtr arr else aggCopy arr
  let i ← need (← scalar idx)
  let iw ← wOfTy idx.ty
  if chk then boundsCheck i iw len
  indexAddr a i (← sizeOf et)

/-- A fresh copy of an aggregate value. -/
partial def aggCopy (e : Core.Expr) : M Addr := do
  let tmp ← allocaTy e.ty "cpy"
  aggInto e { base := tmp } true
  pure { base := tmp }

/-- Address of memory holding the value of aggregate `e` (may alias a variable: use it before
anything else can write that variable). -/
partial def aggPtr (e : Core.Expr) : M Addr := do
  match e with
  | .var _ n _ =>
    match (← get).vars[n]? with
    | some (.mem p) => pure { base := p }
    | _ => fail s!"aggregate variable {n} is not in memory"
  | .const _ n => pure { base := ← dataPtr n }
  | .field _ recv rname _ idx =>
    let a ← aggPtr recv
    pure (addOffset a (← fieldOff rname idx))
  | .index _ _ arr idx chk => elemAddr arr idx chk
  | .variantField _ x v k =>
    let a ← aggPtr x
    variantFieldAddr a x.ty v k
  | .unwrapFail t _ =>
    trapNow .unwrap
    pure { base := ← allocaTy t "dead" }
  | .ofPlace _ pl =>
    -- an aggregate behind a slice (an element of a record slice, v2 §4.4)
    let .mem a ← placeLoc pl | fail "aggregate place that is not in memory"
    pure a
  | .block _ ss r => cowBlock ss r aggPtr
  | .unreachable t =>
    trapNow .unreachable
    pure { base := ← allocaTy t "dead" }
  | _ =>
    let a ← aggCopy e
    -- a heap record computed here is a temporary owned by the innermost scope
    if ← isHeapRec e.ty then registerSlots a e.ty
    pure a

/-- Evaluate aggregate `e` into memory at `dst`. `fresh`: nothing else can read `dst` (so it
may be built in place, e.g. passed as a callee's `sret`). -/
partial def aggInto (e : Core.Expr) (dst : Addr) (isFresh : Bool) : M Unit := do
  match e with
  | .var t _ .own =>
    let src ← aggPtr e
    let n ← sizeOf e.ty
    if n > 0 then emit (.memcpy dst src n)
    -- a heap record moves (SPEC-v3 §2.3): its slots keep the shared empty block
    if ← isHeapRec t then resetSlots src t
  | .variantField t x v k =>
    let src ← aggPtr e
    let n ← sizeOf e.ty
    if n > 0 then emit (.memcpy dst src n)
    -- a heap payload moved out of an owned enum value (SPEC-v3 §2.3): reset there, or for a
    -- boxed field (a cell other references may share) a second reference to its contents
    if (x matches .var _ _ .own) && (← isHeapRec t) then
      let d ← enumDef x.ty
      let boxed := ((d.variants[v]?).bind (·.fields[k]?)).any (·.boxed)
      if boxed then shareSlots dst t else resetSlots src t
  | .ofPlace .. =>
    let src ← aggPtr e
    let n ← sizeOf e.ty
    if n > 0 then emit (.memcpy dst src n)
    -- a heap element copied out is a second reference to each of its handles (§2.13)
    if ← isHeapRec e.ty then shareSlots dst e.ty
  | .var .. | .const .. | .field .. | .index .. =>
    let src ← aggPtr e
    let n ← sizeOf e.ty
    if n > 0 then emit (.memcpy dst src n)
  | .record _ rname fields =>
    fieldsInto e.ty (fields.zip (← fieldOffs rname)) dst isFresh
    -- a locked object's state (SPEC-v3 §10.12): its heap values made unique as it is made,
    -- so no block is shared between the state and its maker
    if rname.startsWith "Locked$" then
      for (o, esz) in Locked.heapLeaves (← read).env (.record rname) do
        let h ← cellHandle (addOffset dst o)
        let u ← fresh .ptr "unique"
        emit (.call .direct [u] Heap.uniqueFn [h, .imm .w64 esz])
        emit (.store .w64 (addOffset dst o) (.local u))
  | .arrayLit t elems =>
    let some (et, _) := t.array? | fail "array literal of non-array type"
    let sz ← sizeOf et
    fieldsInto t (elems.zipIdx.map fun (fe, k) => (fe, k * sz)) dst isFresh
  | .arrayRepeat _ elem n => repeatInto elem n dst isFresh
  | .construct t v fields =>
    -- SPEC-v3 §1.3: the fields left to right, then the object: zero, tag, fields (every byte
    -- not of the variant's fields is zero)
    let d ← enumDef t
    let some vd := d.variants[v]? | fail s!"{t} has no variant number {v}"
    let offs := Core.variantFieldOffsets (← read).env d vd
    let size ← sizeOf t
    if vd.fields.any (·.boxed) then
      -- a recursive enum (SPEC-v3 §1.7 D4): the fields left to right (a boxed one into a
      -- temporary of its own), then the object: zero, the cells of the boxed fields in field
      -- order (each `halloc(32 + size)`, count 1, the value moved in), tag, fields
      let tmp ← allocaTy t "enm"
      let ta : Addr := { base := tmp }
      emit (.memset ta 0 size)
      let mut boxes : Array (Nat × Operand × Nat × Ty) := #[]
      let mut held : List Operand := []
      for (((fe, o), fd), later) in ((fields.zip offs).zip vd.fields).zip (laterExits fields) do
        let at_ : Addr ← if fd.boxed then do
            let bt ← allocaTy fe.ty "box"
            boxes := boxes.push (o, bt, ← sizeOf fe.ty, fe.ty)
            pure { base := bt }
          else pure (addOffset ta o)
        elemInto fe at_ true
        if later && (← ownsHeap fe.ty) then held := (← parkAt at_ fe.ty) ++ held
      unpark held
      for (o, bt, sz, ft) in boxes do
        let alloc (c : LocalId) : M Unit := do
          emit (.halloc c (.imm .w64 (Heap.offData + sz)) 16)
          emit (.store .w64 { base := .local c, offset := Heap.offRc } (.imm .w64 1))
          if sz > 0 then
            emit (.memcpy { base := .local c, offset := Heap.offData } { base := bt } sz)
        let nils := HeapEnum.nilCells (← read).heapTb ft
        if nils.isEmpty then
          let c ← fresh .ptr "cell"
          alloc c
          emit (.store .w64 (addOffset ta o) (.local c))
        else
          -- a payload-free variant goes in its shared immortal cell (`Flow/HeapEnum.lean`)
          let fd ← enumDef ft
          let fw := wOf fd.tagWidth
          let tag ← fresh (.bv fw) "btag"
          emit (.load tag fw { base := bt })
          let c ← fresh .ptr "cell" (mutable := true)
          let mut chain ← (·.2) <$> collect (alloc c)
          for (discr, seg) in nils.reverse do
            let isNil ← bin .eq fw (.local tag) (.imm fw discr) "isnil"
            let shared ← dataPtr seg
            chain := [.ite isNil [.mov c shared] chain]
          chain.forM emit
          emit (.store .w64 (addOffset ta o) (.local c))
      let tw := wOf d.tagWidth
      emit (.store tw ta (.imm tw vd.discr))
      if size > 0 then emit (.memcpy dst ta size)
    else if fields.all fun f => pureE f && !f.ty.isAggregate then
      let vs ← fields.mapM scalar
      emit (.memset dst 0 size)
      let tw := wOf d.tagWidth
      emit (.store tw dst (.imm tw vd.discr))
      for ((fe, o), v) in (fields.zip offs).zip vs do storeTy fe.ty (addOffset dst o) v
    else
      -- build in a fresh temporary so that a field reading `dst` sees its old value
      let tmp ← allocaTy t "enm"
      let ta : Addr := { base := tmp }
      -- the temporary is reused when this point runs again (a loop): zero it each time
      emit (.memset ta 0 size)
      partsInto (fields.zip offs) ta true
      let tw := wOf d.tagWidth
      emit (.store tw ta (.imm tw vd.discr))
      if size > 0 then emit (.memcpy dst ta size)
  | .cases _ scrut arms dflt => casesChain scrut arms dflt fun b => aggInto b dst isFresh
  | .sliceOp t _ .bufShare [pl] _ _ =>
    -- `x.share()` of a heap enum (SPEC-v3 §2.3): its bytes, then a second reference to each
    -- handle and cell it holds
    let .mem src ← placeLoc pl | fail "share of a value that is not in memory"
    let n ← sizeOf t
    if n > 0 then emit (.memcpy dst src n)
    shareSlots dst t
  | .unwrapFail .. => trapNow .unwrap
  | .call t _ callee args =>
    if isFresh then
      let _ ← callE t callee args (some dst)
    else
      let tmp ← allocaTy t "ret"
      let _ ← callE t callee args (some { base := tmp })
      let n ← sizeOf t
      if n > 0 then emit (.memcpy dst { base := tmp } n)
  | .ite _ (.boolLit _ b) th el => aggInto (if b then th else el) dst isFresh
  | .ite _ c th el =>
    let cv ← need (← scalar c)
    let (_, tb) ← collect (withHeapScope (aggInto th dst isFresh))
    let (_, eb) ← collect (withHeapScope (aggInto el dst isFresh))
    emit (.ite cv tb eb)
  | .block _ ss r => cowBlock ss r (aggInto · dst isFresh)
  | .sliceOp _ _ .arena [] [b] _ => withArena (aggInto b dst isFresh)
  | .unreachable _ => trapNow .unreachable
  | _ => fail "scalar expression in aggregate position"

/-- Build an object of type `t` at `dst` from its parts `es` (each with its offset), left to
right. When a part that owns heap values waits for a later one that can exit early, the object
is built in a temporary first: the exit may write `dst` itself (a `return` builds its value in
the function's result) before it drops the parts already built. -/
partial def fieldsInto (t : Ty) (es : List (Core.Expr × Nat)) (dst : Addr) (isFresh : Bool) :
    M Unit := do
  let waits ← (es.zip (laterExits (es.map (·.1)))).anyM fun ((e, _), later) => do
    if later then ownsHeap e.ty else pure false
  if waits then
    let tmp ← allocaTy t "held"
    partsInto es { base := tmp } true
    let n ← sizeOf t
    if n > 0 then emit (.memcpy dst { base := tmp } n)
  else for (e, o) in es do elemInto e (addOffset dst o) isFresh

/-- Evaluate the parts `es` in order into the private memory at `a`, each part that owns heap
values parked until the last one is there. -/
partial def partsInto (es : List (Core.Expr × Nat)) (a : Addr) (isFresh : Bool) : M Unit := do
  let mut held : List Operand := []
  for ((e, o), later) in es.zip (laterExits (es.map (·.1))) do
    elemInto e (addOffset a o) isFresh
    if later && (← ownsHeap e.ty) then held := (← parkAt (addOffset a o) e.ty) ++ held
  unpark held

partial def elemInto (e : Core.Expr) (a : Addr) (isFresh : Bool) : M Unit := do
  if e.ty.isAggregate then aggInto e a isFresh
  else storeTy e.ty a (← scalar e)

/-- `[elem; n]`: evaluate `elem` once into element 0, then copy it to the others (unrolled up
to 16 copies, a loop beyond). A constant whose bytes are all equal is one `memset`. -/
partial def repeatInto (elem : Core.Expr) (n : Nat) (dst : Addr) (isFresh : Bool) : M Unit := do
  if n == 0 then effect elem
  else
    let sz ← sizeOf elem.ty
    let agg := elem.ty.isAggregate
    let v ← if agg then do aggInto elem dst isFresh; pure none
            else scalar elem
    -- heap elements (SPEC-v3 §2.3): every copy after the first is a second reference to
    -- each handle of the value, so that each slot is dropped on its own
    let hp ← isHeapRec elem.ty
    let shareAt (a : Addr) : M Unit := do
      if elem.ty.isHeap then emit (.call .direct [] Heap.shareFn [← need v])
      else if hp then shareSlots a elem.ty
    -- a constant whose bytes are all equal (`[0u32; 128]`): one memset of the whole array
    let fill : Option Nat := if elem.ty.isHeap || hp then none else match v with
      | some (.imm w k) =>
        let b := k % 256
        if !agg && w.bits % 8 == 0 && w.bytes == sz &&
            (List.range sz).all (fun j => (k >>> (8 * j)) % 256 == b) then some b else none
      | _ => none
    if let some b := fill then
      emit (.memset dst b (n * sz))
      return
    if !agg then storeTy elem.ty dst v
    if sz == 0 || n == 1 then pure ()
    else if n ≤ 17 then
      for k in [1:n] do
        if agg then emit (.memcpy (addOffset dst (k * sz)) dst sz)
        else storeTy elem.ty (addOffset dst (k * sz)) v
        shareAt (addOffset dst (k * sz))
    else
      let base ← materialize dst
      let iw : W := if n < 2 ^ 32 then .w32 else .w64
      let i ← fresh (.bv iw) "rep" true
      emit (.mov i (.imm iw 1))
      let exit ← newLabel "rep_end"
      let lp ← newLabel "rep"
      let (_, body) ← collect do
        let c ← bin .uge iw (.local i) (.imm iw n)
        emit (.brIf c exit)
        let at_ : Addr := { base, index := some (.local i), scale := sz }
        if agg then emit (.memcpy at_ { base } sz) else storeTy elem.ty at_ v
        shareAt at_
        emit (.bin i .add iw (.local i) (.imm iw 1))
        emit (.br lp)
      emit (.block exit [.loop lp body])

/-- Evaluate for effects only. -/
partial def effect (e : Core.Expr) : M Unit := do
  if ← isHeapRec e.ty then
    -- a heap record nobody takes is dropped right away (SPEC-v3 §2.3)
    let a ← aggCopy e
    dropSlots a e.ty
  else if e.ty.isAggregate then let _ ← aggPtr e
  else if e.ty.isTuple then let _ ← multi e
  else if e.ty.isHeap then
    -- a heap value nobody takes is dropped right away (SPEC-v3 §2.3)
    dropHandleTy e.ty (← need (← scalar e))
  else let _ ← scalar e

/-- Call `callee`. For an aggregate result, `dst` (if given) receives it in place and the
returned operand is the destination pointer. -/
partial def callE (t : Ty) (callee : String) (args : List Core.CallArg) (dst : Option Addr) :
    M (Option Operand) := do
  let some f := (← read).funcs[callee]? | fail s!"unknown function {callee}"
  if f.params.length != args.length then
    fail s!"call of {callee}: expected {f.params.length} arguments, got {args.length}"
  let (ops, post) ← callArgs (f.params.zip args)
  -- SPEC-v3 §10.11: a heap value sent to another task (a channel element, a message
  -- argument, a value moved into a task at its spawn) is made unique first, so no block is
  -- referenced from two tasks
  let crossing := callee.startsWith "clv$chsend$" || callee.startsWith "clv$send$" ||
    (f.isExtern && f.isSuspend && callee.endsWith "$spawn")
  -- an actor's state (§10.11): each heap field made unique as the state moves in
  if callee.startsWith "clv$start$" && f.isExtern then
    if let ([q], [o]) := (f.params, ops) then
      if let .record rn := q.ty then
        if let some d := (← read).env.find? rn then
          for (fd, off) in d.fields.zip (Core.fieldOffsets (← read).env d) do
            if fd.ty.isHeap then
              let h ← fresh .ptr "state"
              emit (.load h .w64 { base := o, offset := off })
              let u ← fresh .ptr "stateu"
              emit (.call .direct [u] Heap.uniqueFn [.local h, .imm .w64 (← taskEsz fd.ty)])
              emit (.store .w64 { base := o, offset := off } (.local u))
  let ops ← if crossing then do
    let mut remaining := ops
    let mut crossed := []
    for q in f.params do
      let arity := (paramVTys q).length
      let here := remaining.take arity
      remaining := remaining.drop arity
      if let [o] := here then
        if q.ty.isHeap && q.mode == .own then
          let u ← fresh .ptr "sent"
          emit (.call .direct [u] Heap.uniqueFn [o, .imm .w64 (← taskEsz q.ty)])
          crossed := crossed ++ [.local u]
          continue
        else if q.mode == .refMut then
          -- The parent detaches every lent buffer before the worker can write or drop it.
          for (off, esz) in Locked.heapLeaves (← read).env q.ty do
            let slot := { base := o, offset := off : Addr }
            let h ← cellHandle slot
            let u ← fresh .ptr "lentu"
            emit (.call .direct [u] Heap.uniqueFn [h, .imm .w64 esz])
            emit (.store .w64 slot (.local u))
      crossed := crossed ++ here
    pure crossed
  else pure ops
  recGuard f ops
  let env := (← read).env
  let kind := callKind env f
  let tgt := callTarget env f
  let aops ← ensuresOps f ops post
  if t.isAggregate then
    let p ← match dst with
      | some d => materialize d
      | none => allocaTy t "ret"
    emit (.call kind [] tgt (p :: ops))
    post.forM emit
    cowAfterCall callee args
    assumeEnsures f aops []
    pure (some p)
  else if t.isUnit then
    emit (.call kind [] tgt ops)
    post.forM emit
    cowAfterCall callee args
    assumeEnsures f aops []
    pure none
  else
    let d ← fresh (← vtyOf t) "call"
    emit (.call kind [d] tgt ops)
    post.forM emit
    cowAfterCall callee args
    assumeEnsures f aops [.local d]
    if callee.startsWith "clv$await$" && t.isHeap then
      -- every `await` of a task gets its own copy of the result (SPEC-v3 §10.11): several
      -- tasks may await one task, and the result stays in its frame until its scope ends
      let c ← fresh .ptr "awaited"
      emit (.call .direct [c] Heap.cloneFn [.local d, .imm .w64 (← taskEsz t)])
      return some (.local c)
    pure (some (.local d))

/-- The measure check of a call of `f` into the caller's own recursive group (`recCheck`);
every form of call (`callE`, `callMulti`) goes through it. -/
partial def recGuard (f : Core.Func) (ops : List Operand) : M Unit := do
  if (← read).recGroup.contains f.name && !f.decreases.isEmpty then recCheck f ops

/-- SPEC-v3 §3.7: before a call of `f`, a member of the caller's recursive group, with
argument operands `ops` (Flow parameter order, no `sret`): evaluate `f`'s measure on them
and trap `recMeasure` unless it is lexicographically below the caller's. A measure reads
only by-value scalar parameters (`Recursion.measureProblem`), each one operand. -/
partial def recCheck (f : Core.Func) (ops : List Operand) : M Unit := do
  let mine := (← read).measure
  if f.decreases.length != mine.length then
    fail s!"call of `{f.name}`: its measure has {f.decreases.length} components, the caller's {mine.length}"
  let saved := (← get).vars
  let mut rest := ops
  for p in f.params do
    let vts := paramVTys p
    let here := rest.take vts.length
    rest := rest.drop vts.length
    match here with
    | [] => bindVar p.name (.val none)
    | [o] => bindVar p.name (.val (some o))
    | _ => pure ()
  let news ← f.decreases.mapM fun m => do need (← scalar m)
  modify fun s => { s with vars := saved }
  -- lexicographic `<`, from the last component: lt_i = n_i < o_i ∨ (n_i = o_i ∧ lt_{i+1})
  let mut acc : Option Operand := none
  for (n, (o, w)) in (news.zip mine).reverse do
    let lt ← bin .ult w n o "rlt"
    acc ← match acc with
      | none => pure (some lt)
      | some a => do
        let eq ← bin .eq w n o "req"
        let both ← bin .and .w1 eq a "rand"
        some <$> bin .or .w1 lt both "rlex"
  let some ok := acc | fail s!"call of `{f.name}`: empty measure"
  let bad ← fresh (.bv .w1) "rbad"
  emit (.not bad .w1 ok)
  trapIf (.local bad) .recMeasure

/-- Arguments, each fully evaluated in its position. Returns the operands and the
instructions to run after the call (copy-back of `&mut` scalar slots). An argument that owns
heap values is parked while the later ones are evaluated, if one of those can exit early. -/
partial def callArgs : List (Core.Param × Core.CallArg) → M (List Operand × List Inst)
  | [] => pure ([], [])
  | (p, a) :: rest => do
    let restPure := rest.all fun (_, a) => argPure a
    let waits (t : Ty) : M Bool := do
      if restPure then pure false
      else if ← ownsHeap t then pure (rest.any (exitsArg ·.2)) else pure false
    let (here, post, held) ← match a with
      | .val e =>
        if p.ty.isUnit || e.ty.isUnit then do effect e; pure ([], [], [])
        else if e.ty.isAggregate then do
          let c ← aggCopy e
          pure ([c.base], [], ← if ← waits e.ty then parkAt c e.ty else pure [])
        else do
          let v ← need (← scalar e)
          let v ← if restPure then pure v else stabilize v
          pure ([v], [], ← if ← waits e.ty then parkHandle v e.ty else pure [])
      | .ref pl | .refMut pl =>
        if p.ty.isSlice then do
          -- a slice argument is `(ptr, len)`; an array place is a slice of its elements
          let (sa, len) ← slicePlace pl (a matches .refMut _)
          pure ([← materialize sa, len], [], [])
        else match a with
          | .refMut _ => do
            let (os, post) ← refMutPtr pl
            pure (os, post, [])
          | _ => do
            let o ← refPtr pl
            pure (o.toList, [], [])
      | .refTemp e =>
        if e.ty.isUnit then do effect e; pure ([], [], [])
        else if p.ty.isSlice && e.ty.isHeap then do
          -- a heap temporary lent as a view: its elements, dropped after the call
          let h ← need (← scalar e)
          let len ← lenOf h
          let d ← materialize { base := h, offset := Heap.offData }
          let (_, post) ← collect (dropHandleTy e.ty h)
          pure ([d, len], post, ← if ← waits e.ty then parkHandle h e.ty else pure [])
        else do
          let tmp ← allocaTy e.ty "reft"
          if e.ty.isAggregate then aggInto e { base := tmp } true
          else storeTy e.ty { base := tmp } (← scalar e)
          -- a heap temporary lent to the call is dropped after it (SPEC-v3 §2.3)
          let hr ← isHeapRec e.ty
          let (_, post) ← collect do
            if e.ty.isHeap then dropHandleTy e.ty (← cellHandle { base := tmp })
            if hr then dropSlots { base := tmp } e.ty
          pure ([tmp], post, ← if ← waits e.ty then parkAt { base := tmp } e.ty else pure [])
    let (ops, post') ← callArgs rest
    unpark held
    pure (here ++ ops, post ++ post')

partial def refPtr (pl : Core.Place) : M (Option Operand) := do
  match ← placeLoc pl with
  | .mem a => some <$> materialize a
  | .val none => pure none
  | .val (some o) =>
    let tmp ← allocaTy pl.ty "ref"
    storeTy pl.ty { base := tmp } (some o)
    pure (some tmp)
  | .slot id _ =>
    let tmp ← allocaTy pl.ty "ref"
    storeTy pl.ty { base := tmp } (some (.local id))
    pure (some tmp)

partial def refMutPtr (pl : Core.Place) : M (List Operand × List Inst) := do
  match ← placeLoc pl true with
  | .mem a => do pure ([← materialize a], [])
  | .slot id w =>
    let tmp ← allocaTy pl.ty "mut"
    emit (.store w { base := tmp } (.local id))
    pure ([tmp], [.load id w { base := tmp }])
  | .val none => pure ([], [])
  | .val (some _) => fail "`&mut` borrow of an immutable value"

/-- Evaluate a place: index expressions and bounds checks, root first. -/
partial def placeLoc (p : Core.Place) (write : Bool := false) : M Loc := do
  match p with
  | .var _ n _ =>
    match (← get).vars[n]? with
    | some (.val o) => pure (.val o)
    | some (.slot id w) => pure (.slot id w)
    | some (.mem ptr) => pure (.mem { base := ptr })
    | some (.slice ..) => fail s!"slice {n} used where a single location is expected"
    | none => fail s!"unbound variable {n}"
  | .const t n =>
    if t.isAggregate then pure (.mem { base := ← dataPtr n })
    else pure (.val (← constOperand n))
  | .index _ pos base idx chk => atSite pos (placeText 4 p) do
    if let some et := (match base.ty with
        | .slice et | .buf et => some et
        | _ => none) then
      -- an element of a slice (or a `Buf`): the length is a run-time value
      let (a, len) ← slicePlace base write
      let i ← need (← scalar idx)
      let i ← stabilize i
      let iw ← wOfTy idx.ty
      if chk then
        let c ← bin .uge .w64 (← zext64 i iw) len "oob"
        trapIf c .outOfBounds
      pure (.mem (← indexAddr a i (← sizeOf et)))
    else
    let .mem a ← placeLoc base write | fail "indexing a place that is not in memory"
    let some (et, len) := base.ty.array? | fail s!"indexing a non-array of type {base.ty}"
    let i ← need (← scalar idx)
    let i ← stabilize i
    let iw ← wOfTy idx.ty
    if chk then boundsCheck i iw len
    pure (.mem (← indexAddr a i (← sizeOf et)))
  | .sub t .. =>
    -- `X.sub(off, N)` borrowed as `Array<T, N>`: the address of its first element
    unless t.array?.isSome do fail "a slice-typed `sub` is not a single location"
    pure (.mem (← slicePlace p write).1)
  | .records .. => fail "a `records` view is not a single location"
  | .field _ base rname _ idx =>
    let .mem a ← placeLoc base write | fail "field of a place that is not in memory"
    pure (.mem (addOffset a (← fieldOff rname idx)))
  | .variantField _ base v k =>
    if write then fail "a variant field is not writable"
    let .mem a ← placeLoc base | fail "variant field of a place that is not in memory"
    pure (.mem (← variantFieldAddr a base.ty v k))

partial def assign (p : Core.Place) (v : Core.Expr) : M Unit := do
  if let some (rname, news) := selfCopy? p v then
    -- `r = r.copy(f = v, ..)`: every new value first, in field order (they may read the old
    -- fields), then one store each; the other fields stay where they are
    if let .mem a ← placeLoc p true then
      let offs ← fieldOffs rname
      let mut vals : Array (Ty × Nat × Option Operand) := #[]
      for (i, e) in news do
        let some off := offs[i]? | fail s!"record {rname} has no field number {i}"
        vals := vals.push (e.ty, off, ← scalar e)
      for (t, off, o) in vals do
        unless t.isUnit do storeTy t (addOffset a off) o
      return
  if p.ty.isHeap then
    -- a whole heap variable (SPEC-v3 §2.3): the new value, then the old one is dropped
    -- (an element of a `Buf` is written through a unique block, SPEC-v3 §2.13)
    let .mem a ← placeLoc p true | fail "heap place that is not in memory"
    let h ← need (← scalar v)
    dropHandleTy p.ty (← cellHandle a)
    emit (.store .w64 a h)
    return
  if ← isHeapRec p.ty then
    -- a whole heap record: the new value, then the old one's handles are dropped
    let .mem a ← placeLoc p true | fail "heap place that is not in memory"
    let tmp ← aggCopy v
    dropSlots a p.ty
    let n ← sizeOf p.ty
    if n > 0 then emit (.memcpy a tmp n)
    return
  let loc ← placeLoc p true
  if p.ty.isUnit then effect v
  else match loc with
    | .slot id _ => emit (.mov id (← need (← scalar v)))
    | .val _ => fail "assignment to an immutable binding"
    | .mem a =>
      if v.ty.isAggregate then
        let n ← sizeOf v.ty
        if isPlaceRead v then
          let src ← aggPtr v
          if n > 0 then emit (.memcpy a src n)
        else
          let tmp ← aggCopy v
          if n > 0 then emit (.memcpy a tmp n)
      else storeTy v.ty a (← scalar v)

partial def retE (v : Core.Expr) : M Unit := do
  -- every open heap scope is dropped after the value is computed (SPEC-v3 §2.3)
  let dropAll : M Unit := do dropScopes (← get).heapScopes.length
  match (← read).sret with
  | some p =>
    aggInto v { base := p } true
    dropAll
    emit (.ret [])
  | none =>
    if v.ty.isUnit then
      effect v
      dropAll
      emit (.ret [])
    else
      let vs ← multi v
      dropAll
      emit (.ret vs)

/-- A statement; its checks get the statement's position unless an expression inside gives
a more precise one. -/
partial def stmt (s : Core.Stmt) : M Unit := do
  let text := match s with
    | .let _ n _ m e => s!"{if m then "var" else "val"} {n} = {exprText 3 e}"
    | .assign _ p v => s!"{placeText 3 p} = {exprText 3 v}"
    | .ret _ v => s!"return {exprText 3 v}"
    | .expr _ e => exprText 3 e
    | .forRange _ v _ lo hi _ => s!"for ({v} in {exprText 3 lo} until {exprText 3 hi})"
    | .while _ c m _ => match m with
      | some m => s!"while ({exprText 3 c}) decreases ({exprText 3 m})"
      | none => s!"while ({exprText 3 c})"
    | _ => ""
  let outer := (← read).cowPoison
  let lower : M Unit := do
    if (← read).debugLines && !s.pos.isNone then
      let lab ← newLabel s!"line${s.pos.line}$"
      let (_, body) ← collectSeq (atSite s.pos text (stmt1 s))
      emit (.block lab body)
    else atSite s.pos text (stmt1 s)
  if !(← read).cowOn then return ← lower
  cowScope (cowS (← cowLookM) {} s) (lenScope s lower)
  -- `var b = Buf<T>()`, `withCapacity(n)`, `zeros(n)`: a new block (or the empty one)
  if let .let _ n ty _ (.sliceOp _ _ op [] _ _) := s then
    if ty.isBuf && (op matches .bufNew | .bufWithCap | .bufZeros) then
      withReader ({ · with cowPoison := some (outer.getD {}) }) (cowAdd (some [n]))

/-- A block expression: its statements, then its result `k r`; its bindings end with it. -/
partial def cowBlock {α : Type} (ss : List Core.Stmt) (r : Core.Expr) (k : Core.Expr → M α) :
    M α := withHeapScope do
  ss.forM stmt
  let v ← atLine r (cowUnit r (k r))
  if (← read).cowOn then
    let names := ss.flatMap fun
      | .let _ n .. => [n]
      | .letTuple _ ns _ => ns.filterMap (·.1)
      | _ => []
    cowKill { keys := names.map ([·]) }
  pure v

partial def stmt1 (s : Core.Stmt) : M Unit := do
  -- a loop that keeps the length of some `Buf` variables (`stableBufs`): their lengths
  -- loaded at its entry, for `assumeStableLen` (the optimized pipeline only)
  let loopOf : Option (List Core.Stmt) := match s with
    | .forRange _ _ _ _ _ b | .while _ _ _ b => some b
    | _ => none
  if let some body := loopOf then
    if (← read).assumes && !Core.ParOutline.isParBody body then
      let bounds ← stableBounds s
      if !bounds.isEmpty then
        return ← withReader (fun c => { c with stableLens := bounds ++ c.stableLens }) (stmtLower s)
  stmtLower s

/-- The lengths, loaded here, of the `Buf` variables in scope that `s` keeps
(`stableBufs`) and no enclosing loop has loaded already. -/
partial def stableBounds (s : Core.Stmt) : M (List (String × Operand)) := do
  let mut bounds : List (String × Operand) := []
  for (n, t, m) in stableBufs s do
    let some (.mem _) := (← get).vars[n]? | continue
    if (← read).stableLens.any (·.1 == n) then continue
    -- (the length it was allocated with is a better bound: `lenScope`)
    if (← get).lenFacts.any (·.1 == n) then continue
    -- ghost code, like the `assume`s that use it (`assumeStableLen`)
    let lbl ← newLabel "ghost$len"
    let wasGhost := (← get).ghost
    let (len, code) ← collect do
      modify fun s => { s with ghost := true }
      let (_, len) ← slicePlace (.var t n m)
      modify fun s => { s with ghost := wasGhost }
      pure len
    emit (.block lbl code)
    bounds := bounds ++ [(n, len)]
  return bounds

/-- The conjunct `c`, known to hold here, as ghost code (SPEC-v2 §1.3): a block labelled
`pfx…` that the fact engines read and the optimizer deletes, in which `c`'s own checks are
assumptions and its value is assumed (`note`). A conjunct with a call is skipped (`false`):
the call's result would be an opaque atom, and the translation validator (SPEC-v3 §6.12)
lets the optimizer delete only ghost code that cannot be observed, which a call can be. -/
partial def assumeGhost (pfx : String) (c : Core.Expr) (note : String) : M Bool := do
  if hasCall c then return false
  let lbl ← newLabel pfx
  let wasGhost := (← get).ghost
  let (_, code) ← collect do
    modify fun s => { s with ghost := true }
    let v ← scalar c
    modify fun s => { s with ghost := wasGhost }
    if let some v := v then emit (.assume v note)
  if callsOrLoops code then return false
  emit (.block lbl code)
  return true

/-- At the start of a pass of the loop at `pos` (the optimized pipeline): the conjuncts of
its proven invariant (`Ctx.loopInvsHere`) as ghost code, each in a `ghost$inv` block the
fact engine reads and the optimizer deletes. The kernel proved that the invariant evaluates
to `true`, without trapping, at every loop head (start and step laws, SPEC-v3 §9.7), and the
test that let this pass run changed no local, so lowering a conjunct as ghost code (its own
checks become assumptions, as for a `requires`) assumes only what holds. A conjunct with a
call or `old` is skipped. -/
partial def assumeInvariant (pos : Clever.Pos) : M Unit := do
  let ctx ← read
  unless ctx.assumes do return
  let some (_, claim, origin) := ctx.loopInvsHere.find? (·.1 == pos) | return
  for c in conjuncts claim do
    if mentionsOld c then continue
    if ← assumeGhost "ghost$inv" c s!"ghost {origin}: {exprText 3 c}" then
      modify fun s => { s with assumed := s.assumed.push origin }

partial def stmtLower (s : Core.Stmt) : M Unit := do
  match s with
  | .let _ name ty mutable init =>
    if ty.isUnit then
      effect init
      bindVar name (.val none)
    else if ty.isHeap then
      let h ← need (← scalar init)
      bindVar name (.mem (← newCell h name ty))
    else if ty.isAggregate then
      let p ← allocaTy ty name
      aggInto init { base := p } true
      if ← isHeapRec ty then registerSlots { base := p } ty
      bindVar name (.mem p)
    else
      let v ← need (← scalar init)
      if mutable && (← read).spawnMutVars.contains name then
        let p ← allocaTy ty name
        storeTy ty { base := p } (some v)
        bindVar name (.mem p)
      else
        letScheme name ty mutable v
  | .letTuple _ names init =>
    let vs ← multi init
    for ((n?, _), v) in names.zip vs do
      if let some n := n? then bindVar n (.val (some (← stabilize v)))
  | .forChunks pos par idx srcs body =>
    -- the places, left to right; then one comparison of the chunk counts; no check per
    -- iteration (v1 §3.3)
    let mut bases : List (Core.ChunkBind × Operand × Nat) := []
    let mut count : Option Operand := none
    let mut checks : List Operand := []
    for s in srcs do
      let (a, len) ← slicePlace s.src (s.mode == .refMut)
      let base ← materialize a
      let cnt ← if s.n == 1 then pure len else bin .udiv .w64 len (.imm .w64 s.n) "chunks"
      match count with
      | none => count := some cnt
      | some c0 => checks := checks ++ [← bin .ne .w64 c0 cnt "oob"]
      bases := bases ++ [(s, base, s.n * (← sizeOf s.elem))]
    for c in checks do trapIf c .outOfBounds
    let some hv := count | fail "chunk loop without a source"
    if par == .cpu then
      -- v1 §10.4: the same loop, as a thunk the runtime may run in pieces
      parRegion hv idx fun i => do
        bindVar idx (.val (some i))
        for (s, base, stride) in bases do
          let p ← fresh .ptr s.name
          emit (.addr p { base, index := some i, scale := stride })
          bindVar s.name (.mem (.local p))
        body.forM stmt
      return
    let i ← fresh (.bv .w64) idx true
    emit (.mov i (.imm .w64 0))
    let exit ← newLabel "chunk_end"
    let lp ← newLabel "chunk"
    if par == .gpu then
      let g : GpuLoop := { exit, loop := lp, pos, writable := srcs.map (·.mode == .refMut) }
      modify fun st => { st with gpuLoops := st.gpuLoops.push g }
    let (_, b) ← collect do
      let c ← bin .uge .w64 (.local i) hv
      emit (.brIf c exit)
      bindVar idx (.val (some (.local i)))
      for (s, base, stride) in bases do
        let p ← fresh .ptr s.name
        emit (.addr p { base, index := some (.local i), scale := stride })
        bindVar s.name (.mem (.local p))
      let n ← pure (← get).heapScopes.length
      withReader ({ · with brk := some exit, brkScopes := n }) (withHeapScope (body.forM stmt))
      -- cannot wrap: i < count ≤ 2^64 - 1
      emit (.bin i .add .w64 (.local i) (.imm .w64 1))
      emit (.br lp)
    emit (.block exit [.loop lp b])
  | .assign _ p v => assign p v
  | .forRange pos var w lo hi body =>
    let fw := wOf w
    let lv ← need (← scalar lo)
    let lv ← if pureE hi then pure lv else stabilize lv
    let hv ← need (← scalar hi)
    let hv ← stabilize hv
    -- the loop `ParOutline` leaves for `par for (i, c in X.chunks(n))` (v1 §10.4)
    if Core.ParOutline.isParBody body && w == .w64 && lv == .imm .w64 0 then
      -- the `Buf` sources of `chunks(n)` are made unique here, before the region (the
      -- sequential reading does it at the first chunk: when there is none, every source
      -- is empty and `reserve(h, 0)` of an empty buffer does nothing, §2.4), so no chunk
      -- writes a buffer's handle or count from a worker thread
      for src in parChunkBufs body do
        let _ ← slicePlace src true
      parRegion hv var fun i => do
        bindVar var (.val (some i))
        withReader ({ · with parUniqueBufs := true }) (body.forM stmt)
      return
    if (← read).unroll then
      if let .imm _ a := lv then
        if let .imm _ b := hv then
          -- The bounds were evaluated above, exactly once and left-to-right.
          -- Every iteration gets fresh temps; return/trap retain their original order.
          let ctx ← read
          let hint := ctx.loopHints.get? pos
          let cost := ExpandCost.stmtsCost (fun g => (ctx.callCost.get? g).getD 0) body
          let gain := ExpandCost.gainOf var body (fun g => ctx.inlineCost.contains g)
          let left := (← get).unrollLeft
          let yes := ExpandCost.decide hint (b - a) cost gain left
          if yes && !(ctx.unrollInnermost && stmtsHaveLoop body) then
            -- the nested loops were paid for with the copies (`cost` counts them expanded)
            let after := left - min left ((b - a) * cost)
            let copies : M Unit := do
              for k in [a:b] do
                bindVar var (.val (some (.imm fw k)))
                withHeapScope (body.forM stmt)
            if stmtsBreak body then
              -- `break` leaves the expanded copies, like an early return (SPEC-v2 §5.3)
              let ex ← newLabel "unroll_end"
              let n ← pure (← get).heapScopes.length
              let (_, code) ← collect
                (withReader ({ · with brk := some ex, brkScopes := n }) copies)
              emit (.block ex code)
            else withReader ({ · with brk := none }) copies
            modify fun s => { s with unrollLeft := after }
            return
    forScheme fw var lv hv fun exit => do
      assumeInvariant pos
      let n ← pure (← get).heapScopes.length
      withReader ({ · with brk := some exit, brkScopes := n }) (withHeapScope (body.forM stmt))
  | .ret _ v => retE v
  | .expr _ e => effect e
  | .brk _ =>
    let some l := (← read).brk | fail "`break` outside a loop"
    -- the heap scopes inside the loop body end here (SPEC-v3 §2.3)
    dropScopes ((← get).heapScopes.length - (← read).brkScopes)
    emit (.br l)
  | .while _ c none body =>
    -- an unmeasured loop of a `partial fun` (SPEC-v3 §4.2): condition, body
    let exit ← newLabel "while_end"
    let lp ← newLabel "while"
    let (_, b) ← collect do
      let cv ← withHeapScope (do need (← scalar c))
      let nc ← fresh (.bv .w1) "stop"
      emit (.not nc .w1 cv)
      emit (.brIf (.local nc) exit)
      -- `break` drops only what the body's own scopes hold
      let n ← pure (← get).heapScopes.length
      withReader ({ · with brk := some exit, brkScopes := n }) (withHeapScope (body.forM stmt))
      emit (.br lp)
    emit (.block exit [.loop lp b])
  | .while wpos c (some m) body =>
    -- SPEC-v2 §5.3: condition, measure, the measure check (not on the first iteration),
    -- body. `break` is `br exit`.
    let mw ← wOfTy m.ty
    let first ← fresh (.bv .w1) "first" true
    let prev ← fresh (.bv mw) "prev" true
    emit (.mov first (.imm .w1 1))
    emit (.mov prev (.imm mw 0))
    let exit ← newLabel "while_end"
    let lp ← newLabel "while"
    let (_, b) ← collect do
      let cv ← withHeapScope (do need (← scalar c))
      let nc ← fresh (.bv .w1) "stop"
      emit (.not nc .w1 cv)
      emit (.brIf (.local nc) exit)
      let curT ← fresh (.bv mw) "cur"
      emit (.mov curT (← withHeapScope (do need (← scalar m))))
      let cur : Operand := .local curT
      let (_, chk) ← collect do
        let bad ← bin .uge mw cur (.local prev) "bad"
        trapIf bad .measure
      emit (.ite (.local first) [] chk)
      emit (.mov prev cur)
      emit (.mov first (.imm .w1 0))
      assumeInvariant wpos
      let n ← pure (← get).heapScopes.length
      withReader ({ · with brk := some exit, brkScopes := n }) (withHeapScope (body.forM stmt))
      -- the optimized pipeline: a probe for removing the measure check (SPEC-v2 §5.3), the
      -- condition and the measure again as ghost code at the back edge, which the fact
      -- engine reads and the optimizer deletes
      if (← read).assumes && probeable c && probeable m then
        let lbl ← newLabel "ghost$measure"
        let (_, code) ← collect do
          modify fun s => { s with ghost := true }
          let c' ← need (← scalar c)
          let nc' ← fresh (.bv .w1) "stop"
          emit (.not nc' .w1 c')
          emit (.brIf (.local nc') lbl)
          let m' ← need (← scalar m)
          modify fun s => { s with ghost := false }
          let dec ← bin .ult mw m' cur "dec"
          emit (.assume dec measureProbe)
        emit (.block lbl code)
      emit (.br lp)
    emit (.block exit [.loop lp b])

end

/-! ## Functions, imports, data -/

def resultVTys (t : Ty) : List VTy :=
  t.components.filterMap valTy?

/-- The Flow results of the import of `f`: `resultVTys`, with each `Bool` a byte when the
`$checked` wrapper checks it (`boolResultBytes`). -/
def importResults (f : Core.Func) : List VTy :=
  let vts := resultVTys f.ret
  if boolResultBytes f then vts.map fun t => if t == .bv .w1 then .bv .w8 else t else vts

/-- The clause `c` negated, as a guard condition: a comparison is emitted as its opposite
(one instruction, the form the fact engine of `Optimize` reads), anything else as `not c`. -/
def negated (c : Core.Expr) : M Operand := do
  let neg? : Option BinOp := match c with
    | .binary _ _ op _ _ => match op with
      | .eq => some .ne | .ne => some .eq | .ult => some .uge | .ule => some .ugt
      | .ugt => some .ule | .uge => some .ult
      | _ => none
    | _ => none
  match c, neg? with
  | .binary _ _ _ l r, some op =>
    if l.ty.isBool then
      let v ← need (← scalar c)
      let d ← fresh (.bv .w1) "nreq"
      emit (.not d .w1 v)
      pure (.local d)
    else
      let lv ← need (← scalar l)
      let lv ← if pureE r then pure lv else stabilize lv
      let rv ← need (← scalar r)
      bin op (← wOfTy l.ty) lv rv "nreq"
  | _, _ =>
    let v ← need (← scalar c)
    let d ← fresh (.bv .w1) "nreq"
    emit (.not d .w1 v)
    pure (.local d)

/-- Any secret label in `l`. -/
partial def labelsSecret : Core.Labels → Bool
  | .leaf s => s
  | .elems e => labelsSecret e
  | .tuple ls => ls.any labelsSecret

/-- A type whose declaration labels some part secret: a record with a `Secret<..>` field, at
any depth, or an array or tuple of one. -/
partial def tySecret (env : Core.RecordEnv) (seen : List String := []) : Core.Ty → Bool
  | .record n =>
    if seen.contains n then false else
    match env.find? n with
    | some d => d.fields.any fun f => labelsSecret f.labels || tySecret env (n :: seen) f.ty
    | none => false
  | .array e _ | .slice e => tySecret env seen e
  | .tuple ts => ts.any (tySecret env seen)
  | _ => false

/-- Does `r` have a generated value-class invariant checker `r$$ok` (SPEC-v3 §1.2)? -/
def vcOkFunc? (funcs : Std.HashMap String Core.Func) (r : String) : Option Core.Func :=
  funcs[r ++ "$$ok"]?

/-- Does checking a value of type `t` received from the host emit code (SPEC-v3 §1.2, §1.3, §2.2)?
Exhaustive over `Core.Ty`: validates every enum tag, every `Bool` byte, every `String` UTF-8
invariant (`strIsUtf8`), and (when `checkVc` is set, i.e. inside containers/enums not already
checked by `Elab.hostValuePaths`) every value-class invariant `C$ok`, at any depth inside
records, arrays, slices, buffers, tuples and enum payloads. -/
partial def hostChecks (env : RecordEnv) (funcs : Std.HashMap String Core.Func)
    (checkVc : Bool) : Ty → Bool
  | .bool | .adt .. | .str => true
  | .record r =>
    (checkVc && (vcOkFunc? funcs r).isSome) ||
    match env.find? r with
    | some d => d.fields.any (hostChecks env funcs checkVc ·.ty)
    | none => false
  | .array e _ | .slice e | .buf e => hostChecks env funcs true e
  | .tuple ts => ts.any (hostChecks env funcs true)
  | .uint _ | .sint _ | .float _ _ | .unit | .vec _ _ | .tvar _ | .rawPtr => false

/-- The labels of an element of an array, slice or `Buf` labelled `l`. -/
def elemLabels : Core.Labels → Core.Labels
  | .elems e => e
  | l => l

/-- The labels of a field declared with labels `fl`, in a value labelled `l`. -/
def partLabels (l fl : Core.Labels) : Core.Labels := if l == .leaf true then l else fl

/-- Does a value of type `t` (labels `l`) hold a `Secret<Bool>` in its own memory, not behind a
handle? -/
partial def holdsSecretBool (env : RecordEnv) (l : Core.Labels) (t : Ty)
    (seen : List String := []) : Bool :=
  match t with
  | .bool => labelsSecret l
  | .array e n => n > 0 && holdsSecretBool env (elemLabels l) e seen
  | .record r =>
    !seen.contains r && match env.find? r with
      | some d => d.fields.any fun f => holdsSecretBool env (partLabels l f.labels) f.ty (r :: seen)
      | none => false
  | .adt .. => match env.enumDef? (Core.Strings.eraseTy t) with
    | some d => !seen.contains d.name && d.variants.any fun v => v.fields.any fun f =>
        !f.boxed && holdsSecretBool env (partLabels l f.labels) f.ty (d.name :: seen)
    | none => false
  | _ => false

/-- The scalar or record elements of nested fixed arrays: what unrolling their check costs. -/
def arrayLeaves : Ty → Nat
  | .array e n => n * arrayLeaves e
  | _ => 1

/-- Up to this many elements of a fixed array are checked one after the other, more in a loop
(`checkHostValue`): every copy of the check goes through all later passes. -/
def hostUnrollMax : Nat := 16

mutual
/-- Validate `len` contiguous elements of type `e` (labels `l`) starting at `dataBase` (SPEC-v3
§1.2, §1.3, §2.2). When `len == 0` the loop runs zero iterations and never dereferences
`dataBase`. `ro`: see `checkHostValue`. -/
partial def checkHostElements (e : Ty) (dataBase : Addr) (len : Operand)
    (l : Core.Labels := .pub) (ro : Bool := false) : M Unit := do
  let ctx ← read
  unless hostChecks ctx.env ctx.funcs true e do return
  let esz ← elemSize (Core.Strings.eraseTy e)
  let idx ← fresh (.bv .w64) "hi" (mutable := true)
  emit (.mov idx (.imm .w64 0))
  let exit ← newLabel "hchk_end"
  let lp ← newLabel "hchk"
  let (_, body) ← collect do
    let done ← bin .uge .w64 (.local idx) len "hdone"
    emit (.brIf done exit)
    let ea ← indexAddr dataBase (.local idx) esz
    checkHostValue true e ea l ro
    let next ← bin .add .w64 (.local idx) (.imm .w64 1) "hnext"
    emit (.mov idx next)
    emit (.br lp)
  emit (.block exit [.loop lp body])

/-- Check a value of type `t` at `a` received from the host (SPEC-v3 §1.2, §1.3, §2.2): every
enum tag in it is a declared discriminant, every `Bool` byte is 0 or 1, every `String` holds
valid UTF-8, and (when `checkVc` is set) every value-class invariant `C$ok` holds; otherwise
trap `boundary`. The payload of a variant is checked only under its tag; padding is not read.
Exhaustive over `Core.Ty`.

`l`: the declared labels of the value. A `Secret<Bool>` byte is never tested, since a trap on it
would be a branch on a secret (SPEC-v1 §9): it is replaced by its low bit, so a host that passes
0 or 1 sees no difference and any other byte still becomes a `Bool`. `ro`: the memory may not
be written (elements of a `&Slice`), and such a byte is left as it is. -/
partial def checkHostValue (checkVc : Bool) (t : Ty) (a : Addr) (l : Core.Labels := .pub)
    (ro : Bool := false) : M Unit := do
  let ctx ← read
  let env := ctx.env
  unless hostChecks env ctx.funcs checkVc t do return
  match t with
  | .bool =>
    if labelsSecret l then
      unless ro do
        let b ← fresh (.bv .w8) "byte"
        emit (.load b .w8 a)
        emit (.store .w8 a (← bin .and .w8 (.local b) (.imm .w8 1) "bit"))
      return
    let b ← fresh (.bv .w8) "byte"
    emit (.load b .w8 a)
    trapIf (← bin .ugt .w8 (.local b) (.imm .w8 1) "bad") .boundary
  | .str =>
    -- SPEC-v3 §2.2 (issue #79): `String` is `value class String(val utf8: Bytes) requires isUtf8(utf8)`.
    -- `strIsUtf8(b: &Bytes)` takes `(dataPtr, len)` (the `&Bytes` slice ABI).
    unless ctx.funcs.contains "strIsUtf8" do
      fail "Lower: `strIsUtf8` missing for String host-boundary validation"
    let h ← cellHandle a
    let len ← lenOf h
    let dataPtr ← materialize { base := h, offset := Heap.offData }
    let ok ← fresh (.bv .w1) "utf8ok"
    emit (.call .direct [ok] "strIsUtf8" [dataPtr, len])
    let bad ← fresh (.bv .w1) "utf8bad"
    emit (.not bad .w1 (.local ok))
    trapIf (.local bad) .boundary
  | .record r =>
    let some d := env.find? r | fail s!"unknown record {r}"
    let offs := Core.fieldOffsets env d
    for (fd, o) in d.fields.zip offs do
      checkHostValue checkVc fd.ty (addOffset a o) (partLabels l fd.labels) ro
    if checkVc then
      if let some okFn := vcOkFunc? ctx.funcs r then
        let [fp] := okFn.params | fail s!"Lower: malformed value-class checker {okFn.name}"
        let fOff := offs.headD 0
        let fAddr := addOffset a fOff
        let args ←
          if fp.ty.isUnit then pure []
          else if fp.ty.isHeap then
            let h ← cellHandle fAddr
            match ← heapBufFns? fp.ty with
            | some (_, sh) =>
              let tmp ← allocaTy (.buf .u8) "vcsh"
              emit (.store .w64 { base := tmp } h)
              emit (.call .direct [] sh [tmp])
            | none => emit (.call .direct [] Heap.shareFn [h])
            pure [h]
          else if fp.ty.isAggregate then
            if ← isHeapRec fp.ty then
              let tmp ← allocaTy fp.ty "vcarg"
              let sz ← sizeOf fp.ty
              emit (.memcpy { base := tmp } fAddr sz)
              shareSlots { base := tmp } fp.ty
              pure [tmp]
            else
              pure [← materialize fAddr]
          else
            let some v ← loadTy fp.ty fAddr
              | fail s!"Lower: cannot load value-class field of {r}"
            pure [v]
        let ok ← fresh (.bv .w1) "vcok"
        emit (.call .direct [ok] okFn.name args)
        let bad ← fresh (.bv .w1) "vcbad"
        emit (.not bad .w1 (.local ok))
        trapIf (.local bad) .boundary
  | .array e n =>
    if arrayLeaves t > hostUnrollMax then
      checkHostElements e { base := ← materialize a } (.imm .w64 n) (elemLabels l) ro
    else
      let stride := Core.Ty.sizeOf env (Core.Strings.eraseTy e)
      for i in List.range n do
        checkHostValue true e (addOffset a (i * stride)) (elemLabels l) ro
  | .buf e =>
    let h ← cellHandle a
    let len ← lenOf h
    checkHostElements e { base := h, offset := Heap.offData } len (elemLabels l)
  | .adt adtName adtArgs =>
    let d ← enumDef (Core.Strings.eraseTy t)
    let tw := wOf d.tagWidth
    let tag ← fresh (.bv tw) "tag"
    emit (.load tag tw a)
    let mut bad : Option Operand := none
    for vd in d.variants do
      let c ← bin .ne tw (.local tag) (.imm tw vd.discr) "bad"
      bad ← match bad with
        | none => pure (some c)
        | some b0 => some <$> bin .and .w1 b0 c "bad"
    trapIf (← need bad) .boundary
    for vd in d.variants do
      -- Preserve pre-erasure `Ty.str` inside `Option<T>` and `Result<T, E>` payloads (issue #79).
      let fTys := vd.fields.zipIdx.map fun (fd, idx) =>
        match adtName, vd.name, idx, adtArgs with
        | "Option", "Some", 0, [oa] => oa
        | "Result", "Ok", 0, [oa, _] => oa
        | "Result", "Err", 0, [_, oe] => oe
        | _, _, _, _ => fd.ty
      unless fTys.any (hostChecks env ctx.funcs true) do continue
      let isV ← bin .eq tw (.local tag) (.imm tw vd.discr) "is"
      let (_, code) ← collect do
        for ((fty, fd), o) in (fTys.zip vd.fields).zip (Core.variantFieldOffsets env d vd) do
          checkHostValue true fty (addOffset a o) (partLabels l fd.labels) ro
      emit (.ite isV code [])
  | .slice _ | .tuple _ => pure ()
  | .uint _ | .sint _ | .float _ _ | .unit | .vec _ _ | .tvar _ | .rawPtr => pure ()
end

/-- Does export parameter `q` (with pre-erasure host type `hostTy`) carry enum tags, `Bool`
bytes, `String` UTF-8 bytes, or container-nested value-class invariants in memory/heap to
validate on entry? Owned scalar `Bool` parameters travel by value (`.bv .w1`) and are checked
after widening in `Flow.Legalize.checkExportBools`. -/
def hostCheckedParam (env : RecordEnv) (funcs : Std.HashMap String Core.Func)
    (q : Core.Param) (hostTy : Ty := q.ty) : Bool :=
  hostChecks env funcs false hostTy && (q.mode != .own || q.ty.isAggregate || q.ty.isHeap)

/-- Does the export `f` check what the host passes in memory/heap? -/
def hostChecked (env : RecordEnv) (funcs : Std.HashMap String Core.Func) (f : Core.Func) : Bool :=
  f.isExport && f.params.zipIdx.any fun (q, i) => hostCheckedParam env funcs q (hostParamTy f i q)

/-- Does a value of type `t` hold a `Locked<A>` (the record `Locked$A`, SPEC-v3 §10.12)? -/
partial def holdsLocked (env : RecordEnv) (t : Ty) : Bool :=
  -- (the common case: the program has no locked class)
  env.any (·.name.startsWith "Locked$") && go [] t
where
  go (seen : List String) : Ty → Bool
    | .record r => r.startsWith "Locked$" || inDef seen r (env.find? r)
    | t@(.adt n ts) => ts.any (go seen) || inDef seen n (env.enumDef? t)
    | .array e _ | .buf e | .slice e => go seen e
    | .tuple ts => ts.any (go seen)
    | _ => false
  inDef (seen : List String) (n : String) : Option Core.DataDef → Bool
    | some d => !seen.contains n &&
        (d.fields.any (go (n :: seen) ·.ty) ||
          d.variants.any fun v => v.fields.any (go (n :: seen) ·.ty))
    | none => false

/-- What a Flow function for `f` contains. -/
inductive Part where
  /-- The body (a function without `requires`, or the `$impl` of one with). -/
  | body (e : Core.Expr)
  /-- The checking wrapper of a function with `requires` (v1 §6.3): evaluate the clauses in
  order, trap `contract` on a false one, then call `target` with the same arguments. -/
  | wrapper (target : String) (kind : CallKind)

/-- What Lower reports beside the module (SPEC-v1 §12): the assumptions it emitted, as
`(function, origin)`, and the proven `ensures` conjuncts it could not use, as
`(law, reason)`. -/
structure Notes where
  assumed : List (String × String) := []
  notUsed : List (String × String) := []
  /-- Every `par(gpu) for` of the module, for `Flow.GpuKernel` (§10.5). -/
  gpuLoops : List GpuLoop := []
  deriving Repr, Inhabited

/-- Collect the root variable names of `&mut` captures passed to `$spawn` calls in `e`. -/
private def collectSpawnMutVars (e : Core.Expr) : Std.HashSet String :=
  let rec placeRoot : Core.Place → Option String
    | .var _ n _ => some n
    | .index _ _ b _ _ | .field _ b _ _ _ | .variantField _ b _ _
    | .sub _ _ b _ _ _ | .records _ _ b _ _ _ => placeRoot b
    | .const .. => none
  Core.foldExpr (fun acc e => match e with
    | .call _ _ callee args =>
      if callee.endsWith "$spawn" then
        args.foldl (fun acc a => match a with
          | .refMut pl => match placeRoot pl with
            | some n => acc.insert n
            | none => acc
          | _ => acc) acc
      else acc
    | _ => acc) {} e

def lowerFunc (ctx : Ctx) (f : Core.Func) (name : String) (part : Part) (exported : Bool) :
    Except String (Func × Notes × List Func × Array Site) := do
  let sret := f.ret.isAggregate
  -- the sret pointer, if any, is the first local allocated (id 0)
  let ctx := { ctx with sret := if sret then some (.local 0) else none, fname := name
                        cowOn := ctx.assumes && !f.isSuspend
                        spawnMutVars := match part with
                          | .body b => collectSpawnMutVars b
                          | .wrapper .. => {}
                        loopInvsHere := if !ctx.assumes then [] else
                          f.loopInvs.zipIdx.filterMap fun (li, k) =>
                            if ctx.provenInvs.contains (f.name, k) then
                              some (li.pos, li.claim, s!"invariant {f.name}.invariant.{k}")
                            else none }
  let act : M (List LocalId × List LocalId × List LocalId × List LocalId) := do
    let mut ps : Array LocalId := #[]
    let mut ro : Array LocalId := #[]
    let mut al : Array LocalId := #[]
    let mut sp : Array LocalId := #[]
    if sret then ps := ps.push (← fresh .ptr "sret")
    -- the function's own heap scope: its by-value heap parameters (SPEC-v3 §2.3)
    modify fun s => { s with heapScopes := [#[]] }
    for p in f.params do
      let pSecret := labelsSecret p.labels || tySecret (← read).env [] p.ty
      if p.mode == .own && p.ty.isHeap then
        let id ← fresh .ptr p.name
        bindVar p.name (.mem (← newCell (.local id) p.name p.ty))
        ps := ps.push id
        if pSecret then sp := sp.push id
        -- another handle may be a share of the same block, whose count both write
        al := al.push id
        continue
      -- an address of unsafe code is a value, not a pointer to one (SPEC-v3 §11.4)
      if p.mode == .own && p.ty == .rawPtr then
        let id ← fresh .ptr p.name
        bindVar p.name (.val (some (.local id)))
        ps := ps.push id
        if pSecret then sp := sp.push id
        al := al.push id
        continue
      match paramVTys p with
      | [] => bindVar p.name (.val none)
      | [.ptr, .bv .w64] =>
        let id ← fresh .ptr p.name
        let ln ← fresh (.bv .w64) (p.name ++ "_len")
        bindVar p.name (.slice (.local id) (.local ln))
        ps := (ps.push id).push ln
        if pSecret then sp := (sp.push id).push ln
        if let some et := p.ty.slice? then
          let eb ← sizeOf et
          modify fun s => { s with ptrExtents := s.ptrExtents.push (id, .local ln, eb) }
        if p.mode == .ref then ro := ro.push id
      | [.ptr] =>
        let id ← fresh .ptr p.name
        bindVar p.name (.mem (.local id))
        ps := ps.push id
        if pSecret then sp := sp.push id
        -- a by-value heap record belongs to the callee (SPEC-v3 §2.3)
        if p.mode == .own && (← isHeapRec p.ty) then registerSlots { base := .local id } p.ty
        let sz ← sizeOf p.ty
        modify fun s => { s with ptrExtents := s.ptrExtents.push (id, .imm .w64 1, sz) }
        -- `&` parameters are never written through (the C printer declares them `const`)
        if p.mode == .ref then ro := ro.push id
        -- a member call writes a locked object through any of its `&` borrows
        if holdsLocked (← read).env p.ty then al := al.push id
      | [ty] =>
        let id ← fresh ty p.name
        bindVar p.name (.val (some (.local id)))
        ps := ps.push id
        if pSecret then sp := sp.push id
      | _ => fail s!"parameter {p.name}: unsupported type {p.ty}"
    match part with
    | .body b =>
      -- the `Buf` parameters whose length the body never changes: one length for the whole
      -- body (`assumeStableLen`), so a `requires` on it reaches every loop
      -- §6.4 item 2: every path into `f$impl` passed the checks (or a discharged copy), so
      -- the body may assume the usable `requires` conjuncts. Sound without any proof.
      if (← read).assumes then
        let st ← get
        let var (n : String) : Option Operand := match st.vars[n]? with
          | some (.val o) => o
          | _ => none
        let len (n : String) : Option Operand := match st.vars[n]? with
          | some (.slice _ l) => some l
          | _ => none
        for r in f.requires do
          let _ ← assumeConjunct var len r.clause s!"requires {r.text}"
      -- (after those `assume`s: the translation validator matches them first)
      let fb ← if (← read).assumes then stableBounds (.expr {} b) else pure []
      withReader (fun c => { c with stableLens := fb ++ c.stableLens }) do
        if (← read).assumes then
          -- SPEC-v3 §1.2: a value class's invariant holds of every value of it (each one is
          -- built by `C$new` or checked at the boundary): for a parameter that is not `&mut`,
          -- its field is loaded once and the class's `requires`, over that local, is ghost code
          -- (an aggregate field is not loaded: the `requires` reads it in place)
          for q in f.params do
            let .record rn := q.ty | continue
            if q.mode == .refMut then continue
            let some nf := (← read).funcs[rn ++ "$new"]? | continue
            let [fp] := nf.params | continue
            if nf.requires.isEmpty then continue
            let some (.mem ptr) := (← get).vars[q.name]? | continue
            let fAddr := addOffset { base := ptr } (← fieldOff rn 0)
            let saved := (← get).vars
            let savedVc := (← get).vcFields
            let mut vcs := savedVc
            if fp.ty.isAggregate then bindVar fp.name (.mem (← materialize fAddr))
            else
              let some v ← loadTy fp.ty fAddr | continue
              bindVar fp.name (.val (some v))
              vcs := savedVc.insert q.name v
            for r in nf.requires do
              for c in conjuncts r.clause do
                let _ ← assumeGhost "ghost$" c s!"ghost invariant {rn}: {r.text}"
            modify fun s => { s with vars := saved, vcFields := vcs }
          -- SPEC-v2 §1.3: every conjunct without a call or loop, lowered as the wrapper lowers it,
          -- as ghost code that the optimizer reads and then deletes (no code is emitted)
          for r in f.requires do
            for c in conjuncts r.clause do
              let _ ← assumeGhost "ghost$" c s!"ghost requires {r.text}"
        if f.recGroup.isEmpty then atLine b (cowUnit b (retE b)) f.pos
        else
          -- SPEC-v3 §3.7: the caller's measure, compared at every call into the group
          let ms ← f.decreases.mapM fun m => do
            let v ← need (← scalar m)
            pure (← stabilize v, ← wOfTy m.ty)
          withReader ({ · with recGroup := f.recGroup, measure := ms }) (atLine b (cowUnit b (retE b)) f.pos)
    | .wrapper target kind =>
      -- an export first checks the enum tags and `Bool` bytes the host passed (SPEC-v3 §1.2, §1.3)
      let mut copies : List (LocalId × Operand) := []
      if exported then
        for (q, i) in f.params.zipIdx do
          let hty := hostParamTy f i q
          if hostCheckedParam (← read).env (← read).funcs q hty then
            -- secret `Bool` bytes are normalized in place (`checkHostValue`); what a `&`
            -- parameter points to is the host's, so that is done on a copy, passed on instead
            if q.mode == .ref && holdsSecretBool (← read).env q.labels hty then
              if let some (.mem (.local p)) := (← get).vars[q.name]? then
                let c ← allocaTy q.ty "norm"
                emit (.memcpy { base := c } { base := .local p } (← sizeOf q.ty))
                bindVar q.name (.mem c)
                copies := (p, c) :: copies
            atSite f.pos s!"parameter {q.name} from the host" do
              match (← get).vars[q.name]? with
              | some (.mem ptr) => checkHostValue false hty { base := ptr } q.labels
              | some (.slice ptr len) =>
                match hty with
                | .slice et =>
                  checkHostElements et { base := ptr } len (elemLabels q.labels) (q.mode == .ref)
                | _ => fail s!"Lower: slice parameter {q.name} of {f.name} has non-slice type {hty}"
              | _ => fail s!"Lower: parameter {q.name} of {f.name} is not in memory"
      for r in f.requires do
        atSite (if r.pos.isNone then f.pos else r.pos) s!"requires {r.text}" do
          let c ← negated r.clause
          trapIf c (if r.boundary then .boundary else .contract)
      let isMmio := kind == .extern && target.startsWith "clever_mmio_"
      let rs ← (resultVTys f.ret).mapM fun t => fresh t "ret"
      if isMmio then
        -- Pass `base` by value (zero pointer arguments to the extern!) and increment `ops`
        -- in Flow, so local `Mmio` windows never escape and stay fully scalar-shadowed.
        let p0 := ps[0]!
        let ops ← fresh (.bv .w64) "mmio_ops"
        emit (.load ops .w64 { base := .local p0, offset := 16 })
        let isFence := target.startsWith "clever_mmio_fence_"
        let callArgs ← if isFence then pure [] else do
          let b ← fresh (.bv .w64) "mmio_base"
          emit (.load b .w64 { base := .local p0, offset := 0 })
          pure (.local b :: (ps.toList.drop 1).map Operand.local)
        emit (.call .extern (if sret then [] else rs) target callArgs)
        let ops1 ← fresh (.bv .w64) "mmio_ops1"
        emit (.bin ops1 .add .w64 (.local ops) (.imm .w64 1))
        emit (.store .w64 { base := .local p0, offset := 16 } (.local ops1))
      else
        -- the `Bool` results of a host function arrive as bytes (`importResults`)
        let raws ← if kind == .extern && boolResultBytes f then
            (importResults f).mapM fun t => fresh t "raw"
          else pure rs
        emit (.call kind (if sret then [] else raws) target
          (ps.toList.map fun p => (copies.lookup p).getD (.local p)))
        if raws != rs then
          let labels := match f.retLabels with
            | .tuple ls => ls
            | l => [l]
          atSite f.pos s!"result of extern `{f.name}`" do
            for (((raw, r), t), k) in ((raws.zip rs).zip (importResults f)).zipIdx do
              if (← localTy r) == .bv .w1 && t == .bv .w8 then
                -- a secret byte is normalized without a branch (its low bit), a public one checked
                unless labelsSecret (labels.getD k .pub) do
                  trapIf (← bin .ugt .w8 (.local raw) (.imm .w8 1) "bad") .boundary
                emit (.trunc r .w8 .w1 (.local raw))
              else emit (.mov r (.local raw))
        -- Validate values written or returned by an `extern fun` (issue #77): aggregate/heap
        -- returns and `&mut` out-parameters carrying `Bool`/enum/value-class bytes.
        if kind == .extern then
          let env := (← read).env
          let funcs := (← read).funcs
          let retHost := hostRetTy f
          if sret && hostChecks env funcs true retHost then
            atSite f.pos s!"result of extern `{f.name}`" do
              checkHostValue true retHost { base := .local ps[0]! } f.retLabels
          else if f.ret.isHeap && hostChecks env funcs true retHost then
            if let [r0] := rs then
              atSite f.pos s!"result of extern `{f.name}`" do
                let tmp ← allocaTy (.buf .u8) "extret"
                emit (.store .w64 { base := tmp } (.local r0))
                checkHostValue true retHost { base := tmp } f.retLabels
          for (q, i) in f.params.zipIdx do
            let hty := hostParamTy f i q
            if q.mode == .refMut && hostChecks env funcs true hty then
              atSite f.pos s!"`&mut` parameter {q.name} of extern `{f.name}`" do
                match (← get).vars[q.name]? with
                | some (.mem ptr) => checkHostValue true hty { base := ptr } q.labels
                | some (.slice ptr len) =>
                  match hty with
                  | .slice et => checkHostElements et { base := ptr } len (elemLabels q.labels)
                  | _ => pure ()
                | _ => pure ()
      emit (.ret (if sret then [] else rs.map Operand.local))
    pure (ps.toList, ro.toList, al.toList, sp.toList)
  let ((ps, readOnly, aliased, secretParams), st) ← (act.run ctx).run {}
  let locals := if st.locals.any (·.hint.isSome) then negHints st.code.toList st.locals else st.locals
  pure ({
    name
    readOnly
    aliased
    secretParams
    extents := st.ptrExtents.toList
    loadBounds := st.loadBounds.toList
    -- `@cold` and `@inline(always)` are about the body, not the checks in front of it
    cold := f.cold && part matches .body _
    alwaysInline := f.inlineAlways && part matches .body _
    musttail := f.musttail
    preserveNone := f.preserveNone
    params := ps
    results := if sret then [] else resultVTys f.ret
    locals := locals.toList
    body := st.prologue.toList ++ st.code.toList
    export_ := if exported then some f.name else none
    -- an `inline fun`, and the checking wrapper of a function with `requires`, whose
    -- guards the optimized pipeline moves into the callers (v1 §4.7, §6.4)
    inline_ := f.isInline || (part matches .wrapper ..)
    hw := f.hw
    sret }, { assumed := st.assumed.toList.map (name, ·), notUsed := st.notUsed.toList
              gpuLoops := st.gpuLoops.toList.map ({ · with func := name, extents := st.ptrExtents.toList }) },
    st.thunks.toList, st.sites)

/-- An `extern` function. An aggregate result uses the same hidden first `ptr` parameter as
`Func.sret` (the `Import` record has no flag for it; see `docs/internals/lower.md`).
Hardware MMIO externs (`clever_mmio_*`) take `base: U64` by value instead of `&mut Mmio`. -/
def lowerImport (f : Core.Func) : Import :=
  if isMmioExtern f then
    let ps :=
      if f.name.startsWith "clever_mmio_fence_" then []
      else .bv .w64 :: (f.params.drop 1).flatMap paramVTys
    { name := f.name, params := ps, results := resultVTys f.ret }
  else
    let params := (if f.ret.isAggregate then [VTy.ptr] else []) ++ f.params.flatMap paramVTys
    match f.varArgs with
    | none => { name := f.name, params, results := importResults f }
    | some k =>
      -- `@variadic(N)`: the last `k` parameters go through `...` (Elab allowed only one-word
      -- types there: integers, Bool, RawPtr and borrows)
      let vps := f.params.drop (f.params.length - k)
      let signed := vps.flatMap fun q =>
        (paramVTys q).map fun _ => q.mode == .own && q.ty matches .sint _
      { name := f.name, params, results := importResults f
        fixed := some (params.length - (vps.flatMap paramVTys).length), varSigned := signed }

/-- Serialize a folded value with the layout of `Types.lean`. -/
partial def writeValue (env : RecordEnv) (buf : Array UInt8) (off : Nat) (v : Value) :
    Array UInt8 :=
  match v with
  | .bool b => buf.set! off (if b then 1 else 0)
  | .uint w n | .sint w n | .float w n =>
    (List.range w.bytes).foldl (fun b k => b.set! (off + k) (UInt8.ofNat ((n >>> (8 * k)) % 256)))
      buf
  | .unit => buf
  | .array et xs =>
    let sz := Core.Ty.sizeOf env et
    (xs.foldl (fun (b, k) x => (writeValue env b (off + k * sz) x, k + 1)) (buf, 0)).1
  | .record r fs =>
    match env.find? r with
    | none => buf
    | some d =>
      (fs.zip (Core.fieldOffsets env d)).foldl (fun b (x, o) => writeValue env b (off + o) x) buf
  -- never the value of a `const`
  | .slice .. | .tuple .. | .variant .. | .buf .. | .str .. => buf

def constSeg (env : RecordEnv) (c : Core.Const) : DataSeg :=
  let size := Core.Ty.sizeOf env c.ty
  { name := c.name
    bytes := writeValue env (Array.replicate size 0) 0 c.value
    align := max 1 (Core.Ty.alignOf env c.ty) }

/-- Does the program use heap values (SPEC-v3 §2)? -/
def usesHeap (p : Core.Program) : Bool :=
  let h := RecordEnv.isHeapTy p.datas
  p.funcs.any fun f =>
    h f.ret || f.params.any (h ·.ty) ||
      f.codeExprs.any (Core.foldExpr (fun b e => b || h e.ty) false)

/-- The heap enums of the program and the types held in cells (SPEC-v3 §1.7 D4), from
every type its functions mention. -/
def heapTables (p : Core.Program) : HeapEnum.Tables :=
  let env := p.recordEnv
  let tys := p.funcs.flatMap fun f =>
    f.params.map (·.ty) ++ [f.ret] ++ f.codeExprs.flatMap fun e =>
      Core.foldExpr (fun acc x => match x with
        | .block _ ss _ => ss.foldl (fun acc s => match s with
            | .let _ _ t _ _ => t :: acc
            | _ => acc) (x.ty :: acc)
        | _ => x.ty :: acc) [] e
  -- `tys.eraseDups` (first occurrences, in order), through a hash set
  let tys := (tys.foldl (fun (seen, acc) t =>
      if seen.contains t then (seen, acc) else (seen.insert t, t :: acc))
    ((∅ : Std.HashSet Core.Ty), ([] : List Core.Ty))).2.reverse
  let (heap, cells) := HeapEnum.collectTypes env tys
  { env, heap, cells }

/-- The contents of every `Bytes` literal, each once, in order of first occurrence. -/
def bytesLiterals (p : Core.Program) : List (List Nat) :=
  let all : Array (List Nat) := p.funcs.foldl (fun all f => f.codeExprs.foldl (fun all e =>
    Core.foldExpr (fun acc x => match x with
      | .sliceOp _ _ (.bufLit bs) _ _ _ => acc.push bs
      | _ => acc) all e) all) #[]
  -- the first occurrences, in order, through a hash set (`eraseDups` is quadratic)
  (all.foldl (fun (seen, out) bs =>
      if seen.contains bs then (seen, out) else (seen.insert bs, out.push bs))
    ((∅ : Std.HashSet (List Nat)), (#[] : Array (List Nat)))).2.toList

/-- The functions of `p` that handle secret data (`Module.secretFns`): a secret parameter,
result or binding (the labels `Core.Secrecy` leaves), or a parameter, result or `val` of a
type with a secret field. -/
def secretFuncs (p : Core.Program) : List String :=
  let env := p.recordEnv
  let letTys (e : Core.Expr) : List Core.Ty := Core.foldExpr (fun acc x => match x with
    | .block _ ss _ => acc ++ ss.filterMap fun | .let _ _ t _ _ => some t | _ => none
    | _ => acc) [] e
  (p.funcs.filter fun f =>
    f.params.any (fun q => labelsSecret q.labels || tySecret env [] q.ty) ||
    labelsSecret f.retLabels || tySecret env [] f.ret ||
    f.bindLabels.any (labelsSecret ·.2) ||
    ((f.body.map letTys).getD []).any (tySecret env [])).map (·.name)

/-- Lower an elaborated, ownership-checked program to Flow.

Contract (see `Clever/Flow/IR.lean` for the IR rules):
* one Flow `Func` per Core `Func` with a body; `extern` functions become `Import`s;
  `export` functions get `export_ = some name`;
* `Bool` ↦ `bv 1`, `U<n>` ↦ `bv n`, `Unit` ↦ no value; arrays and records live in memory
  with the layout from `Core.Ty.sizeOf` / `alignOf` / `fieldOffset`, following the IR's
  calling convention (by-value aggregates as pointers to caller copies, `sret` results);
* every Core check becomes explicit Flow code: checked `+ - *` (overflow), `/ %` (divisor ≠ 0),
  `<< >>` (amount < width), and checked indexing (`index < length`) each emit the test and a
  `trap` with the matching `TrapReason`; the elided forms (`…Wrap`, `udivNZ`, `uremNZ`,
  `shlInRange`, `lshrInRange`, `checked = false`) emit no check. Lower never decides elision
  itself (Core invariant 7);
* checked `*` at U128 must not use `mulhiU w128` (ill-formed, see `IR.lean`);
* `Expr.unreachable` ↦ `trap .unreachable`;
* evaluation order exactly as in `Core.lean` (*Evaluation order*): places before the
  assigned value, each call argument (including its bounds checks) in its own position;
* `CallArg.ref (Place.const ..)` ↦ pointer into the const's data segment (`dataAddr` +
  `addr`); `CallArg.refTemp e` ↦ evaluate `e` into a fresh caller `alloca` (scalars are
  stored there too) and pass its address;
* `&&`/`||` short-circuit via `ite`; `for` loops become `block`+`loop`;
* `mulWide a b` ↦ `zext` both operands to `2w` then `mul` (or `mul` + `mulhiU` recombined);
* array/record `const`s become `DataSeg`s; scalar `const`s become immediates;
* names (functions, imports, data segments) are preserved; locals get fresh ids.

Laws are not lowered. Errors (only for unsupported constructs) are plain messages. -/
def lowerProgramWith (p : Core.Program) (unroll : Bool := false) (unrollInnermost : Bool := false)
    (assumes : Bool := false) (proven : List (String × Nat × String) := [])
    (debugLines : Bool := false) :
    Except String (Module × Notes) := do
  let env := p.recordEnv
  -- the kernel's loop invariants travel in the same list, marked by their key
  let provenInvs := proven.filterMap fun (f, k, key) =>
    if key.startsWith "invariant " then some (f, k) else none
  let proven := proven.filter fun (_, _, key) => !key.startsWith "invariant "
  -- the analyses of the whole program are independent of each other: side by side
  let inlineT := Task.spawn fun _ => if unroll then ExpandCost.inlineCosts p else {}
  let callT := Task.spawn fun _ => if unroll then ExpandCost.callCosts p else {}
  let cowT := Task.spawn fun _ =>
    if assumes then cowSummaries (p.funcs.foldl (fun m f => m.insert f.name f) {}) else {}
  let litsT := Task.spawn fun _ => (bytesLiterals p).zipIdx.map fun (bs, k) => (bs, s!"clv$bytes{k}")
  let heapT := Task.spawn fun _ => heapTables p
  let secretT := Task.spawn fun _ => secretFuncs p
  let ctx : Ctx := {
    env, unroll, unrollInnermost, assumes, proven, provenInvs, debugLines
    inlineCost := inlineT.get
    callCost := callT.get
    loopHints := p.loopHints.foldl (fun m (q, u) =>
      m.insert q (if u then ExpandCost.Hint.unroll else .rolled)) {}
    funcs := p.funcs.foldl (fun m f => m.insert f.name f) {}
    cowSums := cowT.get
    consts := p.consts.foldl (fun m c => m.insert c.name c) {}
    lits := litsT.get
    litNames := litsT.get.foldl (fun m (bs, n) => m.insert bs n) {}
    heapTb := heapT.get }
  -- each function is lowered on its own (`lowerFunc` numbers its sites locally), in
  -- parallel tasks; the results are added in program order (which renumbers the sites), and
  -- the first error in that order is the error, as when lowered one after the other
  let lowerOne (f : Core.Func) :
      Except String (Option Import × List (Func × Notes × List Func × Array Site)) := do
    if f.isExtern then
      -- an extern with `requires`, MMIO, or boundary-checked return/`&mut` out-params is called through a wrapper
      if f.requires.isEmpty && !isMmioExtern f && !externNeedsCheck env f then
        return (some (lowerImport f), [])
      return (some (lowerImport f), [← lowerFunc ctx f (callTarget env f) (.wrapper f.name .extern) false])
    match f.body with
    | some b =>
      if f.requires.isEmpty && !hostChecked env ctx.funcs f then
        return (none, [← lowerFunc ctx f f.name (.body b) f.isExport])
      else
        -- v1 §6.3: `f` checks the clauses and calls `f$impl`, the body; `f` keeps the
        -- export name
        let impl := Core.implName f.name
        if (p.findFunc? impl).isSome then
          throw s!"Lower: function name `{impl}` is reserved for the body of `{f.name}`"
        let w ← lowerFunc ctx f f.name (.wrapper impl .direct) f.isExport
        return (none, [w, ← lowerFunc ctx f impl (.body b) false])
    | none => throw s!"Lower: function `{f.name}` has no body"
  let mut imps : Array Import := #[]
  let mut parts : Array (Func × Notes × List Func × Array Site) := #[]
  for (im?, rs) in ← Par.parMapE lowerOne p.funcs.toArray (minChunk := 2) do
    if let some im := im? then imps := imps.push im
    for r in rs do parts := parts.push r
  -- where each result's trap sites start in the module's table, so that all of them can be
  -- renumbered at once: a function, then the thunks of its `par for` loops
  let mut sites : Array Site := #[]
  let mut bases : Array Nat := Array.mkEmpty parts.size
  for r in parts do
    bases := bases.push sites.size
    sites := sites ++ r.2.2.2
  let placed := Par.parMap (fun ((r, base) : (Func × Notes × List Func × Array Site) × Nat) =>
    let sh (g : Func) : Func := { g with body := mapSites (base + ·) g.body }
    (sh r.1, r.2.1) :: r.2.2.1.map fun t => (sh t, ({} : Notes))) (parts.zip bases)
  let mut fs : Array (Func × Notes) := Array.mkEmpty parts.size
  for l in placed do
    for x in l do fs := fs.push x
  -- (each constant's bytes on its own, in parallel tasks)
  let datas := (Par.parMap (fun c => constSeg env c)
    (p.consts.filter (·.ty.isAggregate)).toArray (minChunk := 1)).toList
  -- heap values (SPEC-v3 §2.4): the shared empty block, the literals, the helpers and, when
  -- an export passes or returns one, the host ABI
  let mut datas := datas
  if usesHeap p then
    let site : Site := { reason := .outOfMemory, text := "Buf capacity" }
    let hostAbi := p.funcs.any fun f =>
      f.isExport && (f.ret.isHeap || f.params.any fun q => q.mode == .own && q.ty.isHeap)
    let crosses := p.funcs.any fun f => f.isExtern && f.isSuspend &&
      (f.ret.isHeap || f.params.any (fun q => env.holdsHeap q.ty))
    let locked := p.datas.any (·.name.startsWith "Locked$")
    let extra := Heap.helpers sites.size ++ (if hostAbi then Heap.abiFuncs else []) ++
      (if crosses || locked then Heap.taskHelpers else []) ++
      (if ctx.heapTb.heap.isEmpty then [] else HeapEnum.funcs ctx.heapTb)
    datas := datas ++ [Heap.emptyData] ++ ctx.lits.map (fun (bs, n) => Heap.litData n bs) ++
      HeapEnum.nilDatas ctx.heapTb
    fs := fs ++ (extra.map fun g => (g, ({} : Notes))).toArray
    sites := sites.push site
  -- the operations of `Atomic<T>` the program calls (SPEC-v3 §10.12)
  let called := (Par.parMap (fun (x : Func × Notes) =>
    (Atomic.calledNames x.1.body).filter (·.startsWith Atomic.prefix_)) fs).toList.flatten
  fs := fs ++ ((Atomic.funcsFor called).map fun g => (g, ({} : Notes))).toArray
  let limits : Clever.Flow.Limits :=
    match p.heapLimit with
    | some h => { heap := h }
    | none => {}
  -- SPEC-v3 §2.5: the real stacks are at least 8 × the abstract limit + 1 MiB
  let limits := match p.stackLimit with
    | some n => { limits with abstractStack := some n, stack := max limits.stack (8 * n + 1024 * 1024) }
    | none => limits
  let m : Module := { funcs := fs.map (·.1) |>.toList, imports := imps.toList, datas, sites, limits,
                      secretFns := secretT.get }
  -- SPEC-v3 §2.5: the abstract stack count through the functions that reach recursion
  let m ← match p.stackLimit with
    | some n =>
      let pts : Std.HashMap String StackLimit.Point := p.stackPoints.foldl (fun h sp =>
        h.insert sp.name { cost := sp.chain, recursive := sp.recursive,
                           site := { pos := sp.pos, reason := .stackOverflow,
                                     text := s!"stack limit {n} B at `{sp.name}` (chain {sp.chain} B)" } }) {}
      StackLimit.run m n pts
    | none => pure m
  -- SPEC-v3 §10.5: `suspend` functions become state machines run by the seeded scheduler
  let susp := (p.funcs.filter fun f => f.isSuspend && !f.isExtern).map (·.name)
  let tasks := susp.filter fun n => p.funcs.any (·.name == n ++ "$spawn")
  let actors : List Coro.ActorInfo := p.funcs.filterMap fun f =>
    if f.isExtern && f.name.startsWith "clv$start$" then
      let a := String.ofList (f.name.toList.drop "clv$start$".length)
      let pre := s!"clv$send${a}$"
      (p.findData? a).map fun d =>
        let sends := p.funcs.filter (·.name.startsWith pre)
        { name := a, size := Core.Ty.sizeOf env (.record a), offsets := Core.fieldOffsets env d
          members := sends.map fun g => String.ofList (g.name.toList.drop pre.length)
          resultEsz := sends.map fun g => if g.ret.isHeap then some (flatEsz env g.ret) else none
          heapFields := (d.fields.zip (Core.fieldOffsets env d)).filterMap fun (fd, o) =>
            if fd.ty.isHeap then some (o, flatEsz env fd.ty) else none }
    else none
  -- locked classes (SPEC-v3 §10.12): the bodies of the member externs
  let m ← Locked.run env m
  let mut ownRecs : Std.HashMap String (List (Nat × Nat)) := {}
  for f in p.funcs do
    if f.isSuspend && !f.isExtern then
      if let some lf := m.findFunc? f.name then
        let mut pidx : Nat := if f.ret.isAggregate then 1 else 0
        let mut recs : List (Nat × Nat) := []
        for q in f.params do
          if q.mode == .own && (q.ty.isHeap || q.ty == .rawPtr) then
            pidx := pidx + 1
          else
            let vtys := paramVTys q
            if q.mode == .own && q.ty.isAggregate then
              if let some lid := lf.params[pidx]? then
                recs := recs ++ [(lid, Core.Ty.sizeOf env q.ty)]
            pidx := pidx + vtys.length
        if !recs.isEmpty then
          ownRecs := ownRecs.insert f.name recs
  let m ← Coro.run m susp tasks p.concSeed actors ownRecs (unroll && !debugLines)
  pure (m,
        { assumed := fs.toList.flatMap (·.2.assumed)
          notUsed := (fs.toList.flatMap (·.2.notUsed)).eraseDups
          gpuLoops := fs.toList.flatMap (·.2.gpuLoops) })

/-- `lowerProgramWith` on the reference path: no assumptions (`Core.lean` invariants only). -/
def lowerProgram (p : Core.Program) (unroll : Bool := false) (unrollInnermost : Bool := false) :
    Except String Module := do
  pure (← lowerProgramWith p unroll unrollInnermost).1

end Clever.Flow.Lower
