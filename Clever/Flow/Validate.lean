import Clever.Par
import Clever.Flow.ValidateRules
import Clever.Flow.Linear.Search
import Std.Data.TreeMap
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Flow.Validate — per-build translation validation of the optimizer (SPEC-v3 §6.12)

`checkFunc` decides, for one function, whether the optimizer's output refines its input:
on every input, if the input returns, the output returns the same values with the same
memory; if the input traps, the output traps with the same reason and memory; and every
call, heap operation and `par` happens in the same order with the same arguments. It runs on
every optimized build (`Optimize.optimizeFull`) and its verdicts are in the trust report.

## How

Both functions are evaluated **symbolically**, side by side. A value is a node of a
hash-consed term graph (`Node`): parameters are symbols, every operation is a node over its
operands, so two computations of the same value from the same inputs are the same node
whatever locals hold them (value numbering). Constants fold with the interpreter's own
`Interp.binNat`; intervals, comparisons and order facts use `ValidateRules`, proven in
`ValidateProofs`.

* Memory has a state term per stack buffer that never escapes (a **region**: the `alloca`'s
  pointer only appears as the base of memory accesses) and one for everything else (the
  **world**: parameters' memory, heap, escaping buffers). Stores, fills and copies make new
  state terms; a region also keeps the value of each fixed-offset cell, so a load of a cell
  is the value stored there (or 0 while the buffer is still zero). That is what lets scalar
  replacement (`promote`) and the redundant zero fills (`dropZeroFills`) validate.
* Calls, `halloc`, `hfree`, `par`, `trap` and `ret` are **events**: both sides must reach
  them in the same order with equal arguments and equal world state; a call's results are
  fresh symbols shared by both sides.
* Control flow is matched by structure. A branch whose condition the validator decides on a
  side (a constant, or settled by intervals and the path facts) is followed on that side
  only; otherwise both sides must branch on the same condition term, and each arm is
  checked with the condition as a path fact. A guard the linear engine removed (by a
  certificate its proven checker accepted, SPEC-v2 §1.6) is skipped on the input side, and
  both sides learn that it does not fire before the output side runs on past it. The validator
  tries to show it from its own terms too (`Recheck`); the verdict names the removals for
  which it could not and relies on the engine (`Verdict.linAssumed`).
* Joins (after an `ite`, at the end of a `block`) give each mutable local and memory state
  that differs between paths a `phi` node of the join and of the incoming terms, so the two
  sides agree exactly when they agree on every path.
* Loops: every local and memory state a loop body writes gets a symbol for "its value at the
  head of this iteration". The symbol is shared by both sides, for a local the output reads,
  and checked: equal on entry and at every back edge (the induction that makes sharing it
  sound). A buffer the output replaced by scalars is related cell by cell through the
  certificate `promote` emits (output local ↦ buffer, offset, width). A certificate
  cell the loop does not change keeps its entry value (`entryKeep`), checked at every back
  edge (`checkKeep`).

Anything the validator cannot match is a rejection, with a reason: it never guesses.

## What is proven, what it relies on

The walker is total (structural recursion on fuel, maps with lemmas: `Std.TreeMap` for each
side, `Std.HashMap` for the hash-consing index), so Lean can reason about it.
`Clever/Flow/ValidateSound.lean` proves it against `FlowSem`
(`Clever/Flow/ValidateSem.lean`), a total semantics of Flow written from `Interp` (whose
machine is a `partial def`, so a theorem cannot mention it):

* `checkFunc_sound`: for two well-typed functions made of scalar operations (`bin`, `not`,
  `zext`, `trunc`, `sext`, `mov`, `select`), `ret`, `trap` and nested `ite` of these, with
  no inlining log and no trap sites removed by the linear engine, acceptance means the
  output refines the input (`FlowSem.Refines`). This covers both arms of every branch: the
  arm the run takes (`walk_br`, which follows the run and relates both sides through the
  join, `join_live`) and the arm it skips, where the walker must still keep the graph's
  invariant (`walk_ip`). A join's `phi` takes the value of the path the run took
  (`Env.pick`; joins are numbered by `fresh`, so choosing a join's path changes no earlier
  term, `Fresh.setPick`). `checkFunc_sound_straight` is the same theorem without `ite`;
* `checkFunc_sound_cf`: the same with `block`, `br`, `brIf` and `assume` (of either side or
  both), ghost blocks of the input that the output dropped, and the guards the linear engine
  removed: acceptance means the output refines the input with those guards ruled out
  (`FlowSem.dropGuards`: an error where such a guard would fire), so that, with the linear
  engine's claim that they never fire, the output refines the input (`checkFunc_sound_lin`;
  `checkFunc_sound_blocks` when none were removed). A branch out is a path recorded in
  `St.exits` and joined by its block (`walk_cf`, `blockBoth_cf`);
* on the way, for every function: the term graph's meaning (`val`), its invariant
  (`Inv`) and hash-consing (`mk_spec`); the term builder (`binT_spec`, `unT_spec`: folding,
  intervals, `x op x`, commutation, `x + 0`, constants re-associated, `zext(c) * y`,
  comparisons the path decides); conditions (`decideCond_spec`, `assumeCond_spec`) and path
  facts (`holdsRelL_sound`, `decideCmpL_sound`); one scalar instruction on either side
  (`exec1_spec`), a run of them (`advanceF_spec`, `advanceF_br` with decided branches), and
  a join (`joinSide_spec`).

Checks exist for these proofs: an input ghost block is skipped only if it cannot be observed
(`ghostPure`: no trap, store, call, loop or branch out of it), and the locals it writes are
forgotten; the output may not read a local the walker has not bound
(`use`: an interpreter error the input need not have), the parameters have the same types
on both sides (the arguments are checked against them), and a join keeps a local only if
every path binds it to the same term or the local is joined with a `phi` (a temp written on
one path only is unbound after the join, `joinSide`).

Not proven yet: loops, memory (regions and the world), calls and the other events, and the
replay of inlining. For those the walker relies, as before, on each
construct's symbolic meaning matching `Interp`, on the region discipline (a non-escaping
`alloca` can only be reached through the pointers it tracks; distinct regions never
overlap), and on the loop and join constructions above. Like the scheduler's validator
(SPEC-v2 §6), it trusts that pointer parameters do not alias the function's own stack
buffers. That `FlowSem` means what `Interp` runs is a reading of the same definitions, not a
theorem.
-/

namespace Clever.Flow.Validate


/-! ## Terms -/

def opTag : BinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .mulhiU => 3 | .udiv => 4 | .urem => 5
  | .and => 6 | .or => 7 | .xor => 8 | .shl => 9 | .lshr => 10 | .rotl => 11 | .rotr => 12
  | .eq => 13 | .ne => 14 | .ult => 15 | .ule => 16 | .ugt => 17 | .uge => 18
  | .sdiv => 19 | .srem => 20 | .ashr => 21 | .slt => 22 | .sle => 23 | .sgt => 24
  | .sge => 25 | .mulhiS => 26

instance : Hashable BinOp := ⟨fun o => hash (opTag o)⟩

/-- A node of the term graph. Operands are node ids. -/
inductive Node where
  | imm (n : Nat)
  /-- A parameter (`k` its position) or another input of the function. -/
  | sym (k : Nat) (bits : Nat)
  /-- A local read before any write (an interpreter error on both sides). -/
  | undef (x : Nat)
  | bin (op : BinOp) (w : W) (a b : Nat)
  /-- `k`: 0 not, 1 zext, 2 trunc, 3 sext. -/
  | un (k : Nat) (fw tw : W) (a : Nat)
  | sel (c a b : Nat)
  /-- The address of stack buffer `a` (its `alloca` local). -/
  | alloc (a : Nat)
  | data (seg : String)
  /-- `root + off` (an address that is not a root itself). -/
  | ptr (root off : Nat)
  /-- The contents of buffer `a` right after its `alloca`: all zero. -/
  | zero (a : Nat)
  /-- A memory state made from `args` by operation `k` (store, fill, copy, …). -/
  | mem (k : Nat) (args : List Nat) (nums : List Nat)
  | load (state addr : Nat) (bits lanes : Nat)
  /-- The value after join `j` of the values `ins` on its incoming paths, in order. -/
  | phi (j : Nat) (ins : List Nat)
  /-- The value of `key` at the head of the current iteration of loop `j` (`side` 2: shared
  by both sides). -/
  | lphi (j key side : Nat)
  /-- An event (call, heap operation, `par`) or a primitive application. -/
  | op (name : String) (args : List Nat) (nums : List Nat)
  /-- Result `k` of event or primitive `e`. -/
  | res (e k : Nat)
  deriving DecidableEq, Hashable, Inhabited

structure Store where
  nodes : Array Node := #[]
  ix    : Std.HashMap Node Nat := {}
  /-- The interval every value of the node lies in (from its width and structure). -/
  srng  : Array Rng := #[]

/-- A stack buffer that does not escape. -/
structure Reg where
  state : Nat
  /-- Fixed-offset cells: offset ↦ (width, value). -/
  cells : Std.TreeMap Nat (W × Nat) := {}
  /-- Every byte outside `cells` is zero. -/
  clean : Bool := true
  size  : Nat
  deriving Inhabited

/-- One side's symbolic state at a program point. -/
structure Side where
  vals  : Std.TreeMap Nat Nat := {}
  regs  : Std.TreeMap Nat Reg := {}
  world : Nat
  /-- Intervals refined on this path (default: the node's `srng`). -/
  rng   : Std.TreeMap Nat Rng := {}
  /-- Conditions known true or false on this path. -/
  truth : Std.TreeMap Nat Bool := {}
  /-- Order facts on this path: `a ↦ [(rel, b)]` for `a rel b`. -/
  rel   : Std.TreeMap Nat (List (Rel × Nat)) := {}
  deriving Inhabited

/-- What is fixed for one function pair. -/
structure Cfg where
  /-- Local types and mutability, per side (0 input, 1 output). -/
  ty      : Array (Std.HashMap LocalId VTy)
  mut_    : Array (Std.HashSet LocalId)
  /-- Stack buffers that never escape, per side, and the buffer each pointer temp points
  into. -/
  regions : Array (Std.HashSet LocalId)
  roots   : Array (Std.HashMap LocalId LocalId)
  /-- Locals the output reads anywhere. -/
  outReads : Std.HashSet LocalId
  /-- `promote`'s certificate: output local ↦ (buffer, offset, width) of the input. -/
  cert    : Std.HashMap LocalId (LocalId × Nat × W)
  /-- Trap sites the linear engine removed with a checked certificate. -/
  linSites : Std.HashSet Nat
  /-- The step budget (instructions walked, both sides). -/
  budget  : Nat := 4000000
  /-- For each function of the module, the parameters it may keep a pointer to (bit `k`;
  `keptParams`). A function that is not listed keeps every one. -/
  kept    : Std.HashMap String Nat := {}
  /-- The parameters each function may write through (`ParamUse.written`); a function that
  is not listed may write through every one. -/
  written : Std.HashMap String Nat := {}
  /-- The locals of `cert` that are field shadows (`Optimize.shadowCert`): unlike a
  promoted buffer's scalar, a shadow may be stale, so it is related to its cell at the head
  of a loop only where the optimizer says so (`heads`: loop label ↦ shadows), which is
  then checked on entry and at every back edge like any other. -/
  shadows : Std.HashSet LocalId := {}
  heads   : Std.HashMap String (Std.HashSet LocalId) := {}

structure St where
  store : Store := {}
  exits : Std.HashMap String (Array (Side × Side)) := {}
  next  : Nat := 0
  steps : Nat := 0
  /-- The last decisions each side took (diagnostics). -/
  trail : Array String := #[]
  /-- `loadState` results: (state, offset, bits) ↦ value. A state term never changes. -/
  loads : Std.HashMap (Nat × Nat × Nat) Nat := {}
  /-- The guards the linear engine removed that the walk passed: site ↦ did the validator show
  by itself, every time it passed one, that the guard cannot fire (`Recheck`)? -/
  linear : Std.HashMap Nat Bool := {}

abbrev M := ReaderT Cfg (ExceptT String (StateM St))

def fullBits (bits : Nat) : Rng := ⟨0, 2 ^ bits - 1⟩
/-- No claim (pointers, memory states). -/
def anyRng : Rng := ⟨0, 340282366920938463463374607431768211456⟩

def mk (n : Node) (r : Rng) : M Nat := modifyGet fun st =>
  match st.store.ix.get? n with
  | some i => (i, st)
  | none =>
    let { nodes, ix, srng } := st.store
    let st := { st with store := {} }
    let i := nodes.size
    (i, { st with store := { nodes := nodes.push n, ix := ix.insert n i, srng := srng.push r } })

def node (i : Nat) : M Node := return (← get).store.nodes[i]!
def srngOf (i : Nat) : M Rng := return (← get).store.srng[i]?.getD anyRng

def mkImm (n : Nat) : M Nat := mk (.imm n) (Rng.exact n)

def fresh : M Nat := modifyGet fun st => (st.next, { st with next := st.next + 1 })

def immOf? (i : Nat) : M (Option Nat) := do
  match ← node i with
  | .imm n => return some n
  | _ => return none

def tyOf (side : Nat) (x : LocalId) : M (Option VTy) := return (← read).ty[side]!.get? x

def bitsOfTy : Option VTy → Nat
  | some (.bv w) => w.bits
  | _ => 0

def rngOfTy (t : Option VTy) : Rng := match t with
  | some (.bv w) => Rng.full w
  | _ => anyRng

def rangeOf (s : Side) (t : Nat) : M Rng := do
  match s.rng.get? t with
  | some r => return r
  | none => srngOf t

/-- Record a path interval for `t` (kept only when it says more than the node's own). -/
def noteRng (s : Side) (t : Nat) (r : Rng) : M Side := do
  let old ← rangeOf s t
  let r := Rng.meet old r
  if r.lo > r.hi || (r.lo == old.lo && r.hi == old.hi) then return s
  return { s with rng := s.rng.insert t r }

def note (msg : String) : M Unit :=
  modify fun st => { st with trail := (if st.trail.size ≥ 10 then st.trail.extract 1 10 else st.trail).push msg }

def step : M Unit := do
  let st ← get
  if st.steps ≥ (← read).budget then throw "step budget exhausted"
  set { st with steps := st.steps + 1 }

/-! ## Facts -/

/-- The order facts of the path about term `a`: `a r b` as `(r, b)`. -/
def facts (s : Side) (a : Nat) : List (Rel × Nat) := (s.rel.get? a).getD []

/-- Decide `x r y` from the order facts of the path (`holdsRelL`, `holdsRelL_sound`). -/
def holdsRel (s : Side) (r : Rel) (x y : Nat) : Bool := holdsRelL (facts s) r x y

/-- Decide `a op b` (an unsigned comparison) from the order facts of the path
(`decideCmpL_sound`). -/
def decideCmp (s : Side) (op : BinOp) (a b : Nat) : Option Bool := decideCmpL (facts s) op a b

/-- Is condition `c` (true iff `c ≠ 0`) settled on this path? -/
def decideCond (s : Side) (c : Nat) : M (Option Bool) := do
  match ← node c with
  | .imm n => return some (n != 0)
  | nd =>
    if let some t := s.truth.get? c then return some t
    let r ← rangeOf s c
    if r.lo > 0 then return some true
    if r.hi == 0 then return some false
    match nd with
    | .bin op _ a b => return decideCmp s op a b
    | _ => return none

def addRel (s : Side) (r : Rel) (x y : Nat) : Side :=
  { s with rel := s.rel.insert x ((r, y) :: (s.rel.get? x).getD []) }

/-- The path from here on knows that condition `c` is `truth`. -/
def assumeCond (s : Side) (c : Nat) (truth : Bool) : M Side := do
  let mut s := { s with truth := s.truth.insert c truth }
  s ← noteRng s c (if truth then ⟨1, 340282366920938463463374607431768211456⟩ else ⟨0, 0⟩)
  if let .bin op _ a b ← node c then
    if let some (r, flip) := cmpRel op truth then
      s := if flip then addRel s r b a else addRel s r a b
      if r == .eq || r == .ne then
        s := if flip then addRel s r a b else addRel s r b a
    match ← immOf? b, ← immOf? a with
    | some n, _ => s ← noteRng s a (refineRng op n truth (← rangeOf s a))
    | none, some n =>
      if let some op' := swapCmp op then
        s ← noteRng s b (refineRng op' n truth (← rangeOf s b))
    | none, none => pure ()
  return s

/-! ## Values -/

def opnd (side : Nat) (s : Side) (o : Operand) : M Nat := do
  match o with
  | .imm _ n => mkImm n
  | .local x =>
    match s.vals.get? x with
    | some t => return t
    | none => mk (.undef x) (rngOfTy (← tyOf side x))

/-- An operand an instruction reads. Neither side may read a local the walker has not bound:
for the output that is an interpreter error (`Interp`) the input need not have; for the
input, a local that is unbound after a join may hold a value in the run (it was written on
the path taken), which an `undef` term does not stand for. -/
def use (side : Nat) (s : Side) (o : Operand) : M Nat := do
  if let .local x := o then
    unless s.vals.contains x do
      throw s!"the {if side == 0 then "input" else "output"} reads %{x} before writing it"
  opnd side s o

/-- `a op b` once no rewrite applies: a constant if the intervals settle it, a comparison
the path decides, or the node itself. -/
def binNode (s : Side) (op : BinOp) (w : W) (a b : Nat) : M (Nat × Rng) := do
  let ra ← rangeOf s a
  let rb ← rangeOf s b
  let r := binRng op w ra rb
  if r.lo == r.hi then return (← mkImm r.lo, r)
  let t ← mk (.bin op w a b) (binRng op w (← srngOf a) (← srngOf b))
  if op.isComparison then
    if let some v := s.truth.get? t then
      let n := if v then 1 else 0
      return (← mkImm n, Rng.exact n)
    if let some v := decideCmp s op a b then
      let n := if v then 1 else 0
      return (← mkImm n, Rng.exact n)
  return (t, r)

/-- `zext(c) * y` with a boolean `c` is `c ? y : 0`; otherwise `binNode`. -/
def binMul (s : Side) (op : BinOp) (w : W) (a b : Nat) : M (Nat × Rng) := do
  if op == .mul then
    if let .un 1 .w1 _ c ← node a then
      return (← mk (.sel c b (← mkImm 0)) (Rng.hull (← srngOf b) (Rng.exact 0)),
        Rng.hull (← rangeOf s b) (Rng.exact 0))
  binNode s op w a b

/-- `a + 0` is `a` itself when `a`'s interval `r` here fits the width, unless the path pins `a`
to one value: then the sum is that constant (`binNode` folds it), as the optimizer writes it
(`for (i in x until 1) { f(0 + i) }` is `f(0)`). -/
def addZeroKeeps (r : Rng) (w : W) : Bool := decide (r.hi ≤ w.mask) && r.lo != r.hi

/-- The rewrites of `a + b` (`ib`: `b`'s constant): `a + 0`, and constants re-associated to
the right, recursing with `rec`; otherwise the node. -/
def binAdd (rec : Side → BinOp → W → Nat → Nat → M (Nat × Rng)) (s : Side) (w : W) (a b : Nat)
    (ib : Option Nat) : M (Nat × Rng) := do
  if ib == some 0 && addZeroKeeps (← rangeOf s a) w then return (a, ← rangeOf s a)
  if let some c₂ := ib then
    if let .bin .add w' x c₁ ← node a then
      if w' == w then
        if let some c₁ := ← immOf? c₁ then
          return ← rec s .add w x (← mkImm (addConst w c₁ c₂))
  else if let .bin .add w' x c ← node a then
    if w' == w && (← immOf? c).isSome then
      let (xb, _) ← rec s .add w x b
      return ← rec s .add w xb c
  binMul s .add w a b

/-- `a op b` at width `w`, simplified on this path; with the interval it has here. `fuel`
bounds the rewrites' recursion (re-association descends the left operand); when it runs
out the node is built as it is. -/
def binTF : Nat → Side → BinOp → W → Nat → Nat → M (Nat × Rng)
  | 0, s, op, w, a, b => binNode s op w a b
  | fuel + 1, s, op, w, a, b => do
  let ia ← immOf? a
  let ib ← immOf? b
  if let (some x, some y) := (ia, ib) then
    let v := Interp.binNat op w x y
    return (← mkImm v, Rng.exact v)
  if a == b then
    if let some v := selfOp op then return (← mkImm v, Rng.exact v)
  -- constants of `add` and of a commutative op go right; `add` re-associates its constants
  if (op == .add || op == .mul || op == .and || op == .or || op == .xor || op == .eq || op == .ne)
      && ia.isSome then
    return ← binTF fuel s op w b a
  if op == .add then return ← binAdd (binTF fuel) s w a b ib
  binMul s op w a b

/-- The recursion bound of `binTF` (far above any chain of re-associations). -/
def termFuel : Nat := 1 <<< 16

def binT (s : Side) (op : BinOp) (w : W) (a b : Nat) : M (Nat × Rng) := binTF termFuel s op w a b

def unT (s : Side) (k : Nat) (fw tw : W) (a : Nat) : M (Nat × Rng) := do
  if let some n ← immOf? a then
    let v := match k with
      | 0 => Interp.notNat tw n
      | 1 => n
      | 2 => truncNat tw n
      | _ => Interp.sextNat fw tw n
    return (← mkImm v, Rng.exact v)
  let ra ← rangeOf s a
  if ra.lo == ra.hi && (k != 1 || ra.lo < tw.modulus) then
    let v := match k with
      | 0 => Interp.notNat tw ra.lo
      | 1 => ra.lo
      | 2 => truncNat tw ra.lo
      | _ => Interp.sextNat fw tw ra.lo
    return (← mkImm v, Rng.exact v)
  match k with
  | 1 => return (← mk (.un 1 fw tw a) (← srngOf a), ra)
  | 2 =>
    let r := if ra.hi ≤ tw.mask then ra else Rng.full tw
    let sr ← srngOf a
    return (← mk (.un 2 fw tw a) (if sr.hi ≤ tw.mask then sr else Rng.full tw), r)
  | _ => return (← mk (.un k fw tw a) (Rng.full tw), Rng.full tw)

def bindR (s : Side) (d : LocalId) (t : Nat) (r : Rng) : M Side := do
  noteRng { s with vals := s.vals.insert d t } t r

def bind (s : Side) (d : LocalId) (t : Nat) : Side := { s with vals := s.vals.insert d t }

/-! ## Addresses and memory -/

def add64 (s : Side) (a b : Nat) : M Nat := return (← binT s .add .w64 a b).1

/-- `(root, offset)` of an address. -/
def addrT (side : Nat) (s : Side) (a : Addr) : M (Nat × Nat) := do
  let base ← use side s a.base
  let (root, off) ← match ← node base with
    | .ptr r o => pure (r, o)
    | _ => pure (base, ← mkImm 0)
  let mut off := off
  if let some ix := a.index then
    let i ← use side s ix
    let tys := (← read).ty[side]!
    let iw : W := match ix with
      | .imm w _ => w
      | .local x => match tys.get? x with
        | some (.bv w) => w
        | _ => .w64
    let i ← if iw == .w64 then pure i else pure (← unT s 1 iw .w64 i).1
    let (sc, _) ← binT s .mul .w64 i (← mkImm a.scale)
    off ← add64 s off sc
  off ← add64 s off (← mkImm (a.offset % 18446744073709551616))
  return (root, off)

/-- The pointer value `root + off`. -/
def mkPtr (root off : Nat) : M Nat := do
  if (← immOf? off) == some 0 then return root
  mk (.ptr root off) anyRng

/-- The region an address falls in, if its root is a non-escaping buffer of this side. -/
def regionOf (s : Side) (root : Nat) : M (Option LocalId) := do
  match ← node root with
  | .alloc a => return if s.regs.contains a then some a else none
  | _ => return none

/-- A region pointer (`alloc g` or an address into it) for a non-escaping `g`. -/
def regionPtr? (s : Side) (t : Nat) : M (Option LocalId) := do
  match ← node t with
  | .alloc g => return if s.regs.contains g then some g else none
  | .ptr r _ => regionOf s r
  | _ => return none

/-- A pointer into a non-escaping buffer must never leave the address operands (the static
scan, `regionScan`, skipped this path as dead; the walker did not). -/
def noEscape (s : Side) (ts : List Nat) (what : String) : M Unit := do
  for t in ts do
    if let some g ← regionPtr? s t then throw s!"buffer {g} escapes through {what}"

/-- `(root, offset, region)` of an address: the region from the address's root term, or from
the buffer the base local always points into (`Cfg.roots`; a pointer slot merged at a join
has a `phi` term): then the offset is the whole address, not a fixed one. -/
def addrR (side : Nat) (s : Side) (a : Addr) : M (Nat × Nat × Option LocalId) := do
  let (root, off) ← addrT side s a
  if let some g ← regionOf s root then return (root, off, some g)
  if let .local x := a.base then
    if let some g := (← read).roots[side]!.get? x then
      if s.regs.contains g then
        let p ← mkPtr root off
        return (← mk (.alloc g) anyRng, ← mk (.op "at" [p] []) anyRng, some g)
  return (root, off, none)

def memK (k : Nat) (args : List Nat) (nums : List Nat) : M Nat := mk (.mem k args nums) anyRng

/-- Kinds of `Node.mem`. -/
def kStore := 0
def kFill := 1
def kCopy := 2
def kVStore := 3
def kAlloca := 4
def kCopyN := 5
def kFillN := 6

/-- Can a cell stored at width `stored` be forwarded directly to a load of width `loaded`?
A `w1` store writes byte 0 or 1, which is also a valid `w8` value; a `w8` store may write
any byte `0..255`, which is not safe to forward to a `w1` load (the interpreter rejects bytes
above 1). -/
def widthCompat (stored loaded : W) : Bool :=
  stored == loaded || (stored == .w1 && loaded == .w8)

/-- What a region state made by a write says about it: the state before it and, when the
write covers a fixed range, that range (offset, bytes), with the bit-width and value of a
scalar store and whether the range was filled with zeros. -/
def writeOf (nd : Node) : M (Option (Nat × Option (Nat × Nat) × Option (Nat × Nat) × Bool)) := do
  match nd with
  | .mem k (prev :: off :: rest) nums =>
    let some o ← immOf? off | return some (prev, none, none, false)
    if k == kStore then
      match rest, nums with
      | [v], [n, bits] => return some (prev, some (o, n), some (bits, v), false)
      | [v], [n] => return some (prev, some (o, n), some (n * 8, v), false)
      | _, _ => return some (prev, none, none, false)
    else if k == kFill then
      match nums with
      | [byte, n] => return some (prev, some (o, n), none, byte == 0)
      | _ => return some (prev, none, none, false)
    else if k == kVStore then
      match nums with
      | [lane, n] => return some (prev, some (o, lane * n), none, false)
      | _ => return some (prev, none, none, false)
    else if k == kCopy then
      match rest with
      | [_, _, nT] =>
        match ← immOf? nT with
        | some n => return some (prev, some (o, n), none, false)
        | none => return some (prev, none, none, false)
      | _ => return some (prev, none, none, false)
    else return some (prev, none, none, false)
  | _ => return none

/-- Load `w` at the fixed offset `o` from the region state `st`: the value a scalar store
put there, 0 in a buffer still zero or inside a zero fill, the join of the loads from the
incoming states of a join, or the load from the first state the search cannot look
through. It looks through every write of a fixed range that does not overlap the cell
(stores, fills, copies and vector stores), so the result does not depend on how many such
writes lie between: two loads of an unchanged cell are the same term. -/
def loadFound (st o : Nat) (w : W) (passed : Array Nat) (found : Option Nat) : M Nat := do
  let v ← match found with
    | some v => pure v
    | none => mk (.load st (← mkImm o) w.bits 0) (Rng.full w)
  modify fun s => { s with loads := (passed.push st).foldl (fun m x => m.insert (x, o, w.bits) v) s.loads }
  return v

/-- `loadState` from state `st`, having looked through the states `passed`. `fuel` bounds
the search; when it runs out the load is a node of `st`. -/
def loadGo : Nat → Nat → Nat → W → Array Nat → M Nat
  | 0, st, o, w, passed => loadFound st o w passed none
  | fuel + 1, st, o, w, passed => do
    if let some v := (← get).loads.get? (st, o, w.bits) then
      return ← loadFound st o w passed (some v)
    let nd ← node st
    match nd with
    | .zero _ => loadFound st o w passed (some (← mkImm 0))
    | .phi j ins =>
      let vs ← ins.mapM fun s => loadGo fuel s o w #[]
      loadFound st o w passed
        (some (← if vs.all (· == vs.head!) then pure vs.head! else mk (.phi j vs) (Rng.full w)))
    | _ =>
      match ← writeOf nd with
      | some (prev, some (o', n), val, zeroFill) =>
        if o' + n ≤ o || o + w.bytes ≤ o' then loadGo fuel prev o w (passed.push st)
        else match val with
          | some (bits, v) =>
            if o' == o && n == w.bytes && (bits == w.bits || (bits == 1 && w == .w8)) then
              loadFound st o w passed (some v)
            else loadFound st o w passed none
          | none =>
            if zeroFill && o' ≤ o && o + w.bytes ≤ o' + n then
              loadFound st o w passed (some (← mkImm 0))
            else loadFound st o w passed none
      | _ => loadFound st o w passed none

def loadState (st0 : Nat) (o : Nat) (w : W) : M Nat := loadGo (1 <<< 20) st0 o w #[]

/-- Load `bytes` at offset `off` of region `r`. -/
def loadReg (r : Reg) (off : Nat) (w : W) : M Nat := do
  if let some o ← immOf? off then
    if let some (wc, v) := r.cells.get? o then
      if widthCompat wc w then return v
    let overl := r.cells.foldl (fun acc o' (wc', _) => acc || (o' < o + w.bytes && o < o' + wc'.bytes)) false
    if !overl && r.clean then return ← mkImm 0
    return ← loadState r.state o w
  mk (.load r.state off w.bits 0) (Rng.full w)

/-- Drop the cells that overlap `[o, o + n)` (all of them when `o` is not fixed).
`covered`: the caller makes the whole range known (a store that becomes a cell, a zero
fill); otherwise the range's bytes are unknown and the region is no longer clean. -/
def dropCells (r : Reg) (o : Option Nat) (n : Option Nat) (covered : Bool) : Reg := Id.run do
  let mut cells := r.cells
  let mut clean := r.clean
  for (o', (wc', _)) in r.cells.toList do
    let n' := wc'.bytes
    let hit := match o, n with
      | some o, some n => o' < o + n && o < o' + n'
      | _, _ => true
    if hit then
      cells := cells.erase o'
      let inside := match o, n with
        | some o, some n => o ≤ o' && o' + n' ≤ o + n
        | _, _ => false
      unless covered && inside do clean := false
  let known := covered && o.isSome && n.isSome
  return { r with cells, clean := clean && known }

def setReg (s : Side) (a : LocalId) (r : Reg) : Side := { s with regs := s.regs.insert a r }


/-- `memcpy` / `copyBytes` of `n` bytes from `src` to `d`. -/
def copyOp (side : Nat) (s : Side) (d src : Addr) (nT : Nat) (nFix : Option Nat) (k : Nat) :
    M Side := do
  let (sroot, soff, rg_src) ← addrR side s src
  let srcState ← match rg_src with
    | some g => pure (s.regs.get? g).get!.state
    | none => match ← node sroot with
      | .data _ => pure sroot
      | _ => pure s.world
  let sp ← mkPtr sroot soff
  let (root, off, rg_root) ← addrR side s d
  match rg_root with
  | some g =>
    let r := dropCells (s.regs.get? g).get! (← immOf? off) nFix false
    return setReg s g { r with state := ← memK k [r.state, off, srcState, sp, nT] [] }
  | none =>
    return { s with world := ← memK k [s.world, ← mkPtr root off, srcState, sp, nT] [] }

/-- The buffers of this side a call is given, in order of their ids: the arguments that
point into a region, by their terms and by the buffer each local always points into
(`Cfg.roots`: a pointer slot merged at a join). Only a direct call of a function that keeps
no pointer to that parameter may be given one (`Cfg.kept`, `keptParams`); anything else is
a rejection, as for every other way a buffer's address could leave the function. -/
def callRegions (side : Nat) (s : Side) (kind : CallKind) (callee : String)
    (args : List Operand) (ts : List Nat) : M (List LocalId × List LocalId) := do
  let cfg ← read
  let mut gs : Array LocalId := #[]
  -- the ones the callee may write (`Cfg.written`)
  let mut ws : Array LocalId := #[]
  let mut k := 0
  for (v, t) in args.zip ts do
    let byRoot : Option LocalId := match v with
      | .local x => (cfg.roots[side]!.get? x).filter s.regs.contains
      | _ => none
    let g? ← match byRoot with
      | some g => pure (some g)
      | none => regionPtr? s t
    if let some g := g? then
      let keeps := kind != .direct || match cfg.kept.get? callee with
        | some km => km.testBit k
        | none => true
      if keeps then throw s!"buffer {g} escapes through the call of {callee}"
      unless gs.contains g do gs := gs.push g
      let writes := match cfg.written.get? callee with
        | some wm => wm.testBit k
        | none => true
      if writes && !ws.contains g then ws := ws.push g
    k := k + 1
  return ((gs.qsort (· < ·)).toList, (ws.qsort (· < ·)).toList)

/-- A term, to depth `d` (diagnostics). -/
def showTerm : Nat → Nat → M String
  | 0, t => return s!"#{t}"
  | d + 1, t => do
  let r := showTerm d
  match ← node t with
  | .imm n => return toString n
  | .sym k _ => return s!"p{k}"
  | .undef x => return s!"undef%{x}"
  | .bin op w a b => return s!"({op.mnemonic}.{w.bits} {← r a} {← r b})"
  | .un k _ _ a => return s!"(un{k} {← r a})"
  | .sel c a b => return s!"(sel {← r c} {← r a} {← r b})"
  | .alloc a => return s!"buf{a}"
  | .data g => return s!"data:{g}"
  | .ptr a o => return s!"({← r a}+{← r o})"
  | .zero a => return s!"zero{a}"
  | .mem k as _ => return s!"(mem{k} {← as.mapM r})"
  | .load st a b _ => return s!"(load{b} {← r st} {← r a})"
  | .phi j as => return s!"(phi{j} {← as.mapM r})"
  | .lphi j k sd => return s!"lphi{j}.{k}.{sd}"
  | .op n as _ => return s!"({n} {← as.mapM r})"
  | .res e k => return s!"{← r e}.{k}"

/-! ## One side: the instructions between synchronisation points -/

/-- A guard `ite c [trap _ k] []`, with its site. -/
def guardSite? : Inst → Option Nat
  | .ite _ [.trap _ k] [] => some k
  | _ => none

/-- The site and condition of the guard the input stopped at, if the linear engine removed
it. -/
def removedGuard? : Option Inst → M (Option (Nat × Operand))
  | some (.ite c [.trap _ k] []) => do
    return if (← read).linSites.contains k then some (k, c) else none
  | _ => return none

/-- The instructions `exec1` runs: everything but control flow and events. -/
def isLocal : Inst → Bool
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .mov .. | .select .. | .alloca ..
  | .dataAddr .. | .addr .. | .load .. | .vload .. | .store .. | .vstore .. | .memset ..
  | .fillBytes .. | .memcpy .. | .copyBytes .. | .prim .. => true
  | _ => false

/-! ### The linear engine's removals, checked again

The engine removes a guard by a certificate over *its* atoms. The proven checker shows that the
certificate's premises contradict each other, not that the premises describe the program: two
values wrongly given one atom make a valid certificate for a live check. So the validator
derives the contradiction again from its own term graph, which shares no value numbering with
the engine: linear forms over term ids, the order facts, intervals and conditions of the path.
Only the search and the proven certificate checker are common to both.

It knows less than the engine (no loop invariants, a join keeps an interval and not its paths),
so a removal it cannot derive is no error: it is recorded (`St.linear`), and the verdict says
how many removals rest on the engine's reading of the program (`Verdict.linAssumed`). Nothing
here is part of the soundness theorem, which rules the removed guards out by hypothesis. -/

namespace Recheck

open Linear (Lin LFact)

/-- The interval of term `t` on this path. -/
def rng (st : Store) (s : Side) (t : Nat) : Rng :=
  match s.rng.get? t with
  | some r => r
  | none => st.srng[t]?.getD anyRng

def immAt? (st : Store) (t : Nat) : Option Nat := match st.nodes[t]? with
  | some (.imm n) => some n
  | _ => none

/-- Did the path pass the overflow check of `a * b`: is the product's high half 0 on it
(`mul_exact`)? -/
def mulPassed (st : Store) (s : Side) (w : W) (a b : Nat) : Bool :=
  let zero (n : Node) : Bool := match st.ix.get? n with
    | some h => (rng st s h).hi == 0
    | none => false
  zero (.bin .mulhiU w a b) || zero (.bin .mulhiU w b a)

/-- Term `t` as a linear form over terms, where the intervals and order facts of the path show
that its operations are exact; otherwise itself. -/
def form (st : Store) (s : Side) : Nat → Nat → Lin
  | 0, t => Lin.atom t
  | fuel + 1, t =>
    let hi (x : Nat) : Nat := (rng st s x).hi
    match st.nodes[t]? with
    | some (.imm n) => Lin.ofInt n
    | some (.bin .add w a b) =>
      -- exact by the intervals, or because the path passed the overflow check: the sum is at
      -- least one of its operands (`add_exact`)
      if hi a + hi b ≤ w.mask || decideCmp s .ult t a == some false
          || decideCmp s .ult t b == some false then
        form st s fuel a + form st s fuel b
      else Lin.atom t
    | some (.bin .sub _ a b) =>
      if hi b ≤ (rng st s a).lo || decideCmp s .ule b a == some true then
        form st s fuel a - form st s fuel b
      else Lin.atom t
    | some (.bin .mul w a b) =>
      match immAt? st a, immAt? st b with
      | some k, _ => if hi b * k ≤ w.mask || mulPassed st s w a b then (form st s fuel b).scale k else Lin.atom t
      | _, some k => if hi a * k ≤ w.mask || mulPassed st s w a b then (form st s fuel a).scale k else Lin.atom t
      | _, _ => Lin.atom t
    | some (.bin .shl w a b) =>
      match immAt? st b with
      | some k => if k < w.bits && hi a * 2 ^ k ≤ w.mask then (form st s fuel a).scale (2 ^ k : Nat)
          else Lin.atom t
      | none => Lin.atom t
    | some (.un 1 _ _ a) => form st s fuel a
    | some (.un 2 _ tw a) => if hi a ≤ tw.mask then form st s fuel a else Lin.atom t
    | _ => Lin.atom t

def formFuel : Nat := 64

/-- What the operation of atom `t` says about it and its operands. -/
def defFacts (st : Store) (s : Side) (t : Nat) : List LFact :=
  let x := Lin.atom t
  let f := form st s formFuel
  match st.nodes[t]? with
  | some (.bin op w a b) => match op, immAt? st b with
    | .lshr, some k =>
      if k < w.bits then
        let p : Nat := 2 ^ k
        [LFact.le (x.scale p) (f a), LFact.le (f a) ((x.scale p).addConst (p - 1))]
      else []
    | .udiv, some k =>
      if k > 0 then [LFact.le (x.scale k) (f a), LFact.le (f a) ((x.scale k).addConst (k - 1))]
      else []
    | .urem, some k =>
      if k > 0 then [LFact.le x (Lin.ofInt (k - 1)), LFact.le x (f a)] else []
    | .and, _ => [LFact.le x (f a), LFact.le x (f b)]
    | .or, _ => [LFact.le (f a) x, LFact.le (f b) x]
    | _, _ => []
  | _ => []

/-- What condition `a op b` says if it is the overflow check of a sum (`a + y < a`, `add_wraps`)
or of a product by a constant (high half not 0, `mul_wraps`) and true: the exact result does not
fit the width. -/
def wrapCase (st : Store) (s : Side) (op : BinOp) (a b : Nat) : List LFact :=
  let f := form st s formFuel
  match op, st.nodes[a]? with
  | .ult, some (.bin .add w x y) =>
    if b == x || b == y then [LFact.le (Lin.ofInt (2 ^ w.bits : Nat)) (f x + f y)] else []
  | .ne, some (.bin .mulhiU w x y) =>
    if immAt? st b != some 0 then [] else
      match immAt? st x, immAt? st y with
      | some k, _ => [LFact.le (Lin.ofInt (2 ^ w.bits : Nat)) ((f y).scale k)]
      | _, some k => [LFact.le (Lin.ofInt (2 ^ w.bits : Nat)) ((f x).scale k)]
      | _, _ => []
  | _, _ => []

/-- The ways in which condition `c` can be `truth`: each a list of facts, all of them together
covering every case. `fuel` bounds the structure looked into; past it a case says nothing. -/
def cases (st : Store) (s : Side) : Nat → Nat → Bool → List (List LFact)
  | 0, _, _ => [[]]
  | fuel + 1, c, truth =>
    let self : List LFact := if truth then [LFact.le (Lin.ofInt 1) (Lin.atom c)]
      else [LFact.le (Lin.atom c) (Lin.ofInt 0)]
    let f := form st s formFuel
    let both (xs ys : List (List LFact)) := xs.flatMap fun x => ys.map (x ++ ·)
    match st.nodes[c]? with
    | some (.imm n) => if (n != 0) == truth then [[]] else []
    | some (.un 0 .w1 .w1 a) => cases st s fuel a (!truth)
    -- a condition compared with 0, as the guard of a decided branch does (`Linear.guardDecided`)
    | some (.bin .eq .w1 a b) => match immAt? st b with
      | some 0 => cases st s fuel a (!truth)
      | _ => [self]
    | some (.bin .and .w1 a b) =>
      if truth then both (cases st s fuel a true) (cases st s fuel b true)
      else cases st s fuel a false ++ cases st s fuel b false
    | some (.bin .or .w1 a b) =>
      if truth then cases st s fuel a true ++ cases st s fuel b true
      else both (cases st s fuel a false) (cases st s fuel b false)
    | some (.bin op _ a b) =>
      let wrap := if truth then wrapCase st s op a b else []
      match cmpRel op truth with
      | some (.ne, _) => [wrap ++ [LFact.lt (f a) (f b)], wrap ++ [LFact.lt (f b) (f a)]]
      | some _ => match Linear.cmpFacts op (f a) (f b) truth with
        | some fs => [wrap ++ fs]
        | none => [self]
      | none => [self]
    | _ => [self]

/-- The most facts of a path a check looks at, and the most it takes. -/
def scanMax : Nat := 512
def takeMax : Nat := 48

/-- The facts of the path: its order facts and what its conditions say, if in one way only. -/
def pathFacts (st : Store) (s : Side) : Array LFact := Id.run do
  let f := form st s formFuel
  -- the interval of a term that `form` takes apart: nothing else says it (`refuted` adds those of
  -- the atoms)
  let bound (t : Nat) : List LFact :=
    let l := f t
    if l.terms.isEmpty || l == Lin.atom t then [] else [LFact.le l (Lin.ofInt (rng st s t).hi)]
  let mut out : Array LFact := #[]
  for (a, rs) in s.rel do
    unless rs.isEmpty do out := out ++ (bound a).toArray
    for (r, b) in rs do
      if out.size ≥ scanMax then return out
      out := out ++ (bound b).toArray
      match r with
      | .lt => out := out.push (LFact.lt (f a) (f b))
      | .le => out := out.push (LFact.le (f a) (f b))
      | .eq => out := (out.push (LFact.le (f a) (f b))).push (LFact.le (f b) (f a))
      | .ne => pure ()
  for (c, t) in s.truth do
    if out.size ≥ scanMax then return out
    if let some (.bin op .w1 _ _) := st.nodes[c]? then
      if op == .and || op == .or then
        if let [fs] := cases st s 8 c t then out := out ++ fs.toArray
  return out

/-- Do the facts `goal` contradict the path? The path facts connected to them, the definitions and
the intervals of the terms met, refuted by a checked certificate. -/
def refuted (st : Store) (s : Side) (path : Array LFact) (goal : List LFact) : Bool := Id.run do
  let mut atoms : Std.HashSet Nat := {}
  let mut facts : Array LFact := goal.toArray
  let mut pending : Array Nat := (goal.flatMap LFact.atoms).toArray
  let mut taken : Array Bool := Array.replicate path.size false
  let mut n := 0
  for _ in [0:4] do
    while !pending.isEmpty do
      let x := pending.back!
      pending := pending.pop
      if atoms.contains x then continue
      atoms := atoms.insert x
      let r := rng st s x
      facts := (facts.push (LFact.le (Lin.ofInt r.lo) (Lin.atom x))).push
        (LFact.le (Lin.atom x) (Lin.ofInt r.hi))
      for d in defFacts st s x do
        facts := facts.push d
        for (y, _) in d.lin.terms do
          unless atoms.contains y do pending := pending.push y
    for h : i in [0:path.size] do
      if n ≥ takeMax then break
      if !taken[i]! && path[i].lin.terms.any (fun (y, _) => atoms.contains y) then
        taken := taken.set! i true
        n := n + 1
        facts := facts.push path[i]
        for (y, _) in path[i].lin.terms do
          unless atoms.contains y do pending := pending.push y
    if pending.isEmpty then break
  return match Linear.refute facts { rows := 256 } with
    | .inl (.ok (some _)) => true
    | _ => false

/-- `goal` for each way in which its sums that may wrap (two at most) can come out: exact, or
one `2^w` less (`add_split`). -/
def splitSums (st : Store) (s : Side) (goal : List LFact) : List (List LFact) :=
  let f := form st s formFuel
  let sums := (goal.flatMap LFact.atoms).eraseDups.filterMap fun (t : Nat) =>
    match st.nodes[t]? with
    | some (Node.bin .add w a b) => some (Lin.atom t, f a + f b, (2 ^ w.bits : Nat))
    | _ => none
  (sums.take 2).foldl (init := [goal]) fun gs (t, l, m) => gs.flatMap fun g =>
    let eq (x y : Lin) : List LFact := [LFact.le x y, LFact.le y x]
    [g ++ eq t l, g ++ eq (t.addConst m) l]

/-- Can condition `c` not be true on this path? -/
def neverTrue (st : Store) (s : Side) (c : Nat) : Bool :=
  let path := pathFacts st s
  let cs := (cases st s 8 c true).flatMap (splitSums st s)
  cs.length ≤ 8 && cs.all (refuted st s path)

end Recheck

/-- Both sides pass the guard at site `k`, removed by the linear engine, whose condition is `c`
(printed `shown`): for the diagnostics, and whether the validator can show itself that `c` is
false (`Recheck`). `s` is the input's side before it learns that. -/
def noteRemoved (k : Nat) (s : Side) (c : Nat) (shown : String) : M Unit :=
  modify fun st =>
    let msg := s!"guard #{k} removed by the linear engine: {shown} is false"
    { st with
      trail := (if st.trail.size ≥ 10 then st.trail.extract 1 10 else st.trail).push msg
      linear := if st.linear.get? k == some false then st.linear
        else st.linear.insert k (Recheck.neverTrue st.store s c) }

/-- Fast injective string tag for `Prim` (avoids `Std.Format.pretty` on hot scalar primitives). -/
def primKey : Prim → String
  | .scalar (.addCarry .w64) => "p:adc64"
  | .scalar (.addCarry .w32) => "p:adc32"
  | .scalar (.addCarry w) => s!"p:adc{w.bits}"
  | .scalar (.subBorrow .w64) => "p:sbb64"
  | .scalar (.subBorrow .w32) => "p:sbb32"
  | .scalar (.subBorrow w) => s!"p:sbb{w.bits}"
  | .scalar (.byteSwap w) => s!"p:bswap{w.bits}"
  | .scalar (.ctz w) => s!"p:ctz{w.bits}"
  | .scalar (.clz w) => s!"p:clz{w.bits}"
  | .scalar (.expect true) => "p:likely"
  | .scalar (.expect false) => "p:unlikely"
  | p => "prim:" ++ toString (repr p)

/-- One instruction that is not a synchronisation point (`isLocal`), on one side. -/
def exec1 (side : Nat) (i : Inst) (s : Side) : M Side := do
  let mut s := s
  match i with
  | .bin d op w a b =>
    let (t, r) ← binT s op w (← use side s a) (← use side s b)
    s ← bindR s d t r
  | .not d w a => let (t, r) ← unT s 0 w w (← use side s a); s ← bindR s d t r
  | .zext d f t a => let (v, r) ← unT s 1 f t (← use side s a); s ← bindR s d v r
  | .trunc d f t a => let (v, r) ← unT s 2 f t (← use side s a); s ← bindR s d v r
  | .sext d f t a => let (v, r) ← unT s 3 f t (← use side s a); s ← bindR s d v r
  | .mov d a => s := bind s d (← use side s a)
  | .select d _ c a b =>
    let c ← use side s c
    let a ← use side s a
    let b ← use side s b
    match ← decideCond s c with
    | some true => s := bind s d a
    | some false => s := bind s d b
    | none =>
      noEscape s [a, b] "a select"
      if a == b then s := bind s d a
      else
        let r := Rng.hull (← rangeOf s a) (← rangeOf s b)
        s ← bindR s d (← mk (.sel c a b) (Rng.hull (← srngOf a) (← srngOf b))) r
  | .alloca d size _ =>
    let p ← mk (.alloc d) anyRng
    s := bind s d p
    -- a fresh buffer is not an effect: a buffer that escapes is part of the world
    -- from here on, reached only through its (fresh) address
    if (← read).regions[side]!.contains d then
      s := setReg s d { state := ← mk (.zero d) anyRng, size }
  | .dataAddr d seg => s := bind s d (← mk (.data seg) anyRng)
  | .addr d a =>
    let (root, off) ← addrT side s a
    s := bind s d (← mkPtr root off)
  | .load d w a =>
    let (root, off, rg_root) ← addrR side s a
    let rt := rngOfTy (← tyOf side d)
    match rg_root with
    | some g =>
      let r := (s.regs.get? g).get!
      if let some o ← immOf? off then
        if side == 1 && o + w.bytes > r.size then
          throw s!"load from buffer {g} at {o} ({w.bytes}B) is outside it (size {r.size})"
      let v ← loadReg r off w
      s ← bindR s d v rt
    | none =>
      let st ← match ← node root with
        | .data _ => pure root
        | _ => pure s.world
      s ← bindR s d (← mk (.load st (← mkPtr root off) w.bits 0) (Rng.full w)) rt
  | .vload d lane n a =>
    let (root, off, rg_root) ← addrR side s a
    match rg_root with
    | some g =>
      let r := (s.regs.get? g).get!
      if let some o ← immOf? off then
        if side == 1 && o + lane.bytes * n > r.size then
          throw s!"vload from buffer {g} at {o} is outside it (size {r.size})"
      s := bind s d (← mk (.load r.state off lane.bits n) anyRng)
    | none =>
      let st ← match ← node root with
        | .data _ => pure root
        | _ => pure s.world
      s := bind s d (← mk (.load st (← mkPtr root off) lane.bits n) anyRng)
  | .store w a v =>
    let (root, off, rg_root) ← addrR side s a
    noEscape s [← use side s v] "a store"
    -- a relaxed store keeps the low `w` bits. An operand whose type is no wider than
    -- the store is stored whole (an address fills its 8-byte slot), whatever interval
    -- this path happens to know for its term
    let whole : Bool ← match v with
      | .imm vw _ => pure (decide (vw.bits ≤ w.bits))
      | .local x => match ← tyOf side x with
        | some (.bv vw) => pure (decide (vw.bits ≤ w.bits))
        | some .ptr => pure (w == .w64)
        | _ => pure false
    let v ← use side s v
    let v ← if whole || (← rangeOf s v).hi ≤ w.mask then pure v
      else pure (← unT s 2 .w128 w v).1
    match rg_root with
    | some g =>
      let r := (s.regs.get? g).get!
      let o ← immOf? off
      if let some ov := o then
        if side == 1 && ov + w.bytes > r.size then
          throw s!"store to buffer {g} at {ov} ({w.bytes}B) is outside it (size {r.size})"
      let r := dropCells r o (some w.bytes) o.isSome
      let r := match o with
        | some o => { r with cells := r.cells.insert o (w, v) }
        | none => r
      s := setReg s g { r with state := ← memK kStore [r.state, off, v] [w.bytes, w.bits] }
    | none =>
      s := { s with world := ← memK kStore [s.world, ← mkPtr root off, v] [w.bytes, w.bits] }
  | .vstore lane n a v =>
    let (root, off, rg_root) ← addrR side s a
    let v ← use side s v
    match rg_root with
    | some g =>
      let r := (s.regs.get? g).get!
      let o ← immOf? off
      if let some ov := o then
        if side == 1 && ov + lane.bytes * n > r.size then
          throw s!"vstore to buffer {g} at {ov} is outside it (size {r.size})"
      let r := dropCells r o (some (lane.bytes * n)) false
      s := setReg s g { r with state := ← memK kVStore [r.state, off, v] [lane.bytes, n] }
    | none =>
      s := { s with world := ← memK kVStore [s.world, ← mkPtr root off, v] [lane.bytes, n] }
  | .memset a byte n =>
    let (root, off, rg_root) ← addrR side s a
    match rg_root with
    | some g =>
      let r := (s.regs.get? g).get!
      let o ← immOf? off
      if let some ov := o then
        if side == 1 && n > 0 && ov + n > r.size then
          throw s!"memset of buffer {g} at {ov} ({n}B) is outside it (size {r.size})"
      if o == some 0 && n == r.size && byte == 0 then
        s := setReg s g { r with state := ← mk (.zero g) anyRng, cells := {}, clean := true }
      else
        let r := dropCells r o (some n) (byte == 0)
        let r := if byte == 0 then r else { r with clean := false }
        s := setReg s g { r with state := ← memK kFill [r.state, off] [byte, n] }
    | none =>
      s := { s with world := ← memK kFill [s.world, ← mkPtr root off] [byte, n] }
  | .fillBytes a byte n =>
    let (root, off, rg_root) ← addrR side s a
    let byte ← use side s byte
    let n ← use side s n
    match rg_root with
    | some g =>
      let r := dropCells (s.regs.get? g).get! none none false
      s := setReg s g { r with state := ← memK kFillN [r.state, off, byte, n] [] }
    | none =>
      s := { s with world := ← memK kFillN [s.world, ← mkPtr root off, byte, n] [] }
  | .memcpy d src n => s ← copyOp side s d src (← mkImm n) (some n) kCopy
  | .copyBytes d src n => s ← copyOp side s d src (← use side s n) none kCopyN
  | .prim ds p args =>
    let ts ← args.mapM (use side s)
    let tys := (← read).ty[side]!
    let mut consts : Array PVal := #[]
    let mut allConst := true
    for (a, t) in args.zip ts do
      match ← immOf? t with
      | some n =>
        let w : Option W := match a with
          | .imm w _ => some w
          | .local x => match tys.get? x with
            | some (.bv w) => some w
            | _ => none
        match w with
        | some w => consts := consts.push (PVal.bv w n)
        | none => allConst := false; break
      | none => allConst := false; break
    let folded : Option (List Nat) :=
      if !allConst then none else
      let cs := consts.toList
      if !Interp.foldsPrim p cs then none else
      let rs := p.eval cs
      if rs.length != ds.length then none else
      rs.mapM fun | .bv _ n => some n | .vec .. => none
    match folded with
    | some vs =>
      for (d, v) in ds.zip vs do s := bind s d (← mkImm v)
    | none =>
      let e ← mk (.op (primKey p) ts []) anyRng
      let mut k := 0
      for d in ds do
        -- the bound of the primitive's semantics, where it is tighter (`Prim.resultMax`)
        let r := rngOfTy (← tyOf side d)
        let r := match p.resultMax k with
          | some m => Rng.meet r ⟨0, m⟩
          | none => r
        s := bind s d (← mk (.res e k) r)
        k := k + 1
  | _ => pure ()
  return s

/-- Run `xs` on one side until an instruction both sides must meet together: an event, a
branch the side cannot decide, a `block`, a `loop`, a `br`, an `assume`, or the end. `fuel`
bounds the instructions run (each also costs a `step` of the budget, which runs out first). -/
def advanceF : Nat → Nat → List Inst → Side → M (Option Inst × List Inst × Side)
  | 0, _, _, _ => throw "step budget exhausted"
  | _ + 1, _, [], s => return (none, [], s)
  | fuel + 1, side, i :: rest, s => do
    step
    match i with
    | .ite c t e =>
      -- a guard the linear engine removed: both sides learn that it does not fire, at
      -- this point (`walk`)
      if side == 0 then
        if let some k := guardSite? i then
          if (← read).linSites.contains k then return (some i, rest, s)
      let ct ← use side s c
      match ← decideCond s ct with
      | some v =>
        let cs := match c with | .local x => s!"%{x}" | .imm _ n => toString n
        note s!"{if side == 0 then "input" else "output"}: {cs} = {← showTerm 3 ct} decided {v}"
        advanceF fuel side ((if v then t else e) ++ rest) s
      | none => return (some i, rest, s)
    | .brIf c l =>
      match ← decideCond s (← use side s c) with
      | some true => return (some (.br l), rest, s)
      | some false => advanceF fuel side rest s
      | none => return (some i, rest, s)
    | .switch c _ as d =>
      -- a scrutinee that folded to a constant picks its arm on this side
      match ← immOf? (← use side s c) with
      | some v =>
        note s!"{if side == 0 then "input" else "output"}: switch on {v} decided"
        advanceF fuel side (Inst.pick v as d ++ rest) s
      | none => return (some i, rest, s)
    | i =>
      if isLocal i then advanceF fuel side rest (← exec1 side i s)
      else return (some i, rest, s)

def advance (side : Nat) (xs : List Inst) (s : Side) : M (Option Inst × List Inst × Side) := do
  advanceF ((← read).budget + 1) side xs s

/-- The condition "term `t` (a `bv w`) is one of `ks`" (nonempty): an `eq` per key, `or`ed. -/
def keysCond (s : Side) (w : W) (t : Nat) : List Nat → M Nat
  | [] => mkImm 0
  | [k] => do return (← binT s .eq w t (← mkImm k)).1
  | k :: ks => do
    let e := (← binT s .eq w t (← mkImm k)).1
    return (← binT s .or .w1 e (← keysCond s w t ks)).1

/-! ## Both sides -/

mutual
/-- The locals instruction `i` may write, at any depth. -/
def writesOfI : Inst → List LocalId
  | .bin d .. | .not d .. | .zext d .. | .trunc d .. | .sext d .. | .select d .. | .mov d ..
  | .alloca d .. | .dataAddr d .. | .addr d .. | .load d .. | .vload d .. | .halloc d .. | .hrealloc d ..
  | .arenaEnter d => [d]
  | .call _ ds .. | .prim ds .. => ds
  | .block _ b | .loop _ b => writesOf b
  | .ite _ t e => writesOf t ++ writesOf e
  | .switch _ _ as d => writesOfArms as ++ writesOf d
  | _ => []

/-- The locals `xs` may write, at any depth. -/
def writesOf : List Inst → List LocalId
  | [] => []
  | i :: rest => writesOfI i ++ writesOf rest

/-- The locals the arms of a switch may write. -/
def writesOfArms : List (List Nat × List Inst) → List LocalId
  | [] => []
  | (_, b) :: rest => writesOf b ++ writesOfArms rest
end

private theorem foldl_push_toList {α : Type} : ∀ (ds : List α) (acc : Array α),
    (ds.foldl Array.push acc).toList = acc.toList ++ ds
  | [], acc => by simp
  | d :: ds, acc => by
    rw [List.foldl_cons, foldl_push_toList ds (acc.push d), Array.toList_push, List.append_assoc]
    rfl

mutual
/-- O(N) array-accumulating `writesOfI` (no repeated `List.append`). -/
def writesOfIAcc : Inst → Array LocalId → Array LocalId
  | .bin d .., acc | .not d .., acc | .zext d .., acc | .trunc d .., acc | .sext d .., acc
  | .select d .., acc | .mov d .., acc | .alloca d .., acc | .dataAddr d .., acc
  | .addr d .., acc | .load d .., acc | .vload d .., acc | .halloc d .., acc
  | .hrealloc d .., acc | .arenaEnter d, acc => acc.push d
  | .call _ ds .., acc | .prim ds .., acc => ds.foldl Array.push acc
  | .block _ b, acc | .loop _ b, acc => writesOfAcc b acc
  | .ite _ t e, acc => writesOfAcc e (writesOfAcc t acc)
  | .switch _ _ as d, acc => writesOfAcc d (writesOfArmsAcc as acc)
  | _, acc => acc

def writesOfAcc : List Inst → Array LocalId → Array LocalId
  | [], acc => acc
  | i :: rest, acc => writesOfAcc rest (writesOfIAcc i acc)

def writesOfArmsAcc : List (List Nat × List Inst) → Array LocalId → Array LocalId
  | [], acc => acc
  | (_, b) :: rest, acc => writesOfArmsAcc rest (writesOfAcc b acc)
end

mutual
private theorem writesOfIAcc_toList : ∀ (i : Inst) (acc : Array LocalId),
    (writesOfIAcc i acc).toList = acc.toList ++ writesOfI i
  | .bin d .., acc | .not d .., acc | .zext d .., acc | .trunc d .., acc | .sext d .., acc
  | .select d .., acc | .mov d .., acc | .alloca d .., acc | .dataAddr d .., acc
  | .addr d .., acc | .load d .., acc | .vload d .., acc | .halloc d .., acc
  | .hrealloc d .., acc | .arenaEnter d, acc => by
    simp [writesOfIAcc, writesOfI]
  | .call _ ds .., acc | .prim ds .., acc => by
    simp [writesOfIAcc, writesOfI]
  | .block _ b, acc | .loop _ b, acc => by
    simp [writesOfIAcc, writesOfI, writesOfAcc_toList]
  | .ite _ t e, acc => by
    simp [writesOfIAcc, writesOfI, writesOfAcc_toList]
  | .switch _ _ as d, acc => by
    simp [writesOfIAcc, writesOfI, writesOfAcc_toList, writesOfArmsAcc_toList, List.append_assoc]
  | .store .., acc | .vstore .., acc | .memcpy .., acc | .memset .., acc
  | .copyBytes .., acc | .fillBytes .., acc | .hfree .., acc | .arenaExit .., acc
  | .par .., acc | .br .., acc | .brIf .., acc | .ret .., acc | .trap .., acc
  | .assume .., acc => by
    simp [writesOfIAcc, writesOfI]

private theorem writesOfAcc_toList : ∀ (xs : List Inst) (acc : Array LocalId),
    (writesOfAcc xs acc).toList = acc.toList ++ writesOf xs
  | [], acc => by simp [writesOfAcc, writesOf]
  | i :: rest, acc => by
    rw [writesOfAcc, writesOfAcc_toList rest, writesOfIAcc_toList i, writesOf, List.append_assoc]

private theorem writesOfArmsAcc_toList : ∀ (as : List (List Nat × List Inst)) (acc : Array LocalId),
    (writesOfArmsAcc as acc).toList = acc.toList ++ writesOfArms as
  | [], acc => by simp [writesOfArmsAcc, writesOfArms]
  | (_, b) :: rest, acc => by
    rw [writesOfArmsAcc, writesOfArmsAcc_toList rest, writesOfAcc_toList b, writesOfArms, List.append_assoc]
end

def writesOfFast (xs : List Inst) : List LocalId := (writesOfAcc xs #[]).toList

@[csimp] theorem writesOf_eq_writesOfFast : writesOf = writesOfFast := by
  funext xs
  simp [writesOfFast, writesOfAcc_toList]

mutual
/-- The buffers (regions of `side`) that instruction `i` may write, and whether it may write
the world (a store through anything else, a call, a heap operation, `par`). -/
def memWritesI (roots : Std.HashMap LocalId LocalId) (written : Std.HashMap String Nat) :
    Inst → Array LocalId × Bool → Array LocalId × Bool
  | .store _ a _, (gs, w) | .vstore _ _ a _, (gs, w) | .memset a .., (gs, w)
  | .fillBytes a .., (gs, w) | .memcpy a .., (gs, w) | .copyBytes a .., (gs, w) =>
    match a.base with
    | .local x => match roots.get? x with
      | some g => (gs.push g, w)
      | none => (gs, true)
    | _ => (gs, true)
  | .call _ _ callee args, (gs, _) =>
    let wm := written.get? callee
    (args.zipIdx.foldl (fun gs (v, k) => match v with
      | .local x => match roots.get? x with
        | some g => if (wm.map fun m => m.testBit k).getD true then gs.push g else gs
        | none => gs
      | _ => gs) gs, true)
  | .halloc .., (gs, _) | .hfree .., (gs, _) | .hrealloc .., (gs, _) | .par .., (gs, _)
  | .arenaEnter .., (gs, _) | .arenaExit .., (gs, _) => (gs, true)
  | .alloca d .., (gs, w) => match roots.get? d with
    | some g => (gs.push g, w)
    | none => (gs, w)
  | .block _ b, acc | .loop _ b, acc => memWritesL roots written b acc
  | .ite _ t e, acc => memWritesL roots written e (memWritesL roots written t acc)
  | .switch _ _ as d, acc => memWritesL roots written d (memWritesA roots written as acc)
  | _, acc => acc

def memWritesL (roots : Std.HashMap LocalId LocalId) (written : Std.HashMap String Nat) :
    List Inst → Array LocalId × Bool → Array LocalId × Bool
  | [], acc => acc
  | i :: rest, acc => memWritesL roots written rest (memWritesI roots written i acc)

def memWritesA (roots : Std.HashMap LocalId LocalId) (written : Std.HashMap String Nat) :
    List (List Nat × List Inst) → Array LocalId × Bool → Array LocalId × Bool
  | [], acc => acc
  | (_, b) :: rest, acc => memWritesA roots written rest (memWritesL roots written b acc)
end

/-- The buffers (regions of `side`) that `xs` may write, and whether it may write the world
(a store through anything else, a call, a heap operation, `par`). -/
def memWrites (roots : Std.HashMap LocalId LocalId) (xs : List Inst)
    (written : Std.HashMap String Nat := {}) : List LocalId × Bool :=
  let (gs, w) := memWritesL roots written xs (#[], false)
  (gs.toList, w)

/-- `xs` without repetitions, first occurrences in order (linear, unlike `eraseDups`). -/
def dedup (xs : List Nat) : List Nat :=
  (xs.foldl (fun (seen, out) x => if seen.contains x then (seen, out) else (seen.insert x, out.push x))
    ((({} : Std.HashSet Nat)), (#[] : Array Nat))).2.toList

def setOf (xs : List Nat) : Std.HashSet Nat := xs.foldl (·.insert ·) {}

def mutWrites (side : Nat) (xs : List Inst) : M (List LocalId) := do
  let m := (← read).mut_[side]!
  return dedup ((writesOf xs).filter m.contains)

/-- The locals after a join of `paths`, merged into the state `base` (which carries the
pre-join facts). `written`: every local the paths may write (they agree on the others);
`keys`: the slots among them. A local every path binds to one term keeps it; a slot every
path binds gets a phi of the paths' terms; any other local a path wrote is unbound, as it
is in a run that takes a path which leaves it unwritten (reading it there is an error the
walker must not take for a value: a temp defined in one arm only). -/
def joinSide (side : Nat) (j : Nat) (base : Side) (paths : List Side) (keys written : List LocalId) :
    M Side := do
  let mut s := base
  let first := paths.head!
  s := { s with vals := first.vals }
  for x in written do
    let ts := paths.map fun p => p.vals.get? x
    unless ts.all (· == ts.head!) && ts.head!.isSome do s := { s with vals := s.vals.erase x }
  for x in keys do
    if paths.all (·.vals.contains x) then
      let vs ← paths.mapM fun p => opnd side p (.local x)
      if vs.all (· == vs.head!) then s := bind s x vs.head!
      else s := bind s x (← mk (.phi j vs) (rngOfTy (← tyOf side x)))
  -- memory
  let ws := paths.map (·.world)
  s := { s with world := ← if ws.all (· == ws.head!) then pure ws.head! else mk (.phi j ws) anyRng }
  let mut regs := first.regs
  for (g, r0) in first.regs.toList do
    let rs := paths.map fun p => (p.regs.get? g).getD r0
    if rs.all (·.state == r0.state) then continue
    let state ← mk (.phi j (rs.map (·.state))) anyRng
    -- the cells every path can still read; overlapping cells from different paths
    -- (including different widths at the same offset) cannot stay nor keep the region clean
    let mut cells : Std.TreeMap Nat (W × Nat) := {}
    let offs := (rs.flatMap fun r => r.cells.toList.map fun (o, (wc, _)) => (o, wc)).eraseDups
    let bad := offs.any fun (o, wc) => offs.any fun (o', wc') =>
      (o != o' || wc != wc') && o < o' + wc'.bytes && o' < o + wc.bytes
    if !bad then
      for (o, w) in offs do
        let off ← mkImm o
        let vs ← rs.mapM fun r => loadReg r off w
        -- a value that did not resolve is a load node: fine as a phi input
        let v ← if vs.all (· == vs.head!) then pure vs.head! else mk (.phi j vs) (Rng.full w)
        cells := cells.insert o (w, v)
    let clean := rs.all (·.clean)
    regs := regs.insert g { r0 with state, cells, clean := clean && !bad }
  return { s with regs }

/-- Join the incoming paths (input side, output side) of a program point. -/
def joinPaths (pre : Side × Side) (paths : List (Side × Side)) (kIn kOut wIn wOut : List LocalId) :
    M (Option (Side × Side)) := do
  match paths with
  | [] => return none
  | [p] => return some p
  | _ =>
    let j ← fresh
    let a ← joinSide 0 j pre.1 (paths.map (·.1)) kIn wIn
    let b ← joinSide 1 j pre.2 (paths.map (·.2)) kOut wOut
    return some (a, b)

/-- Join incoming paths, skipping write-set computation when fewer than two paths reach the join
and computing `writesOf` once per side (deduplicated). -/
def joinPathsLazy (pre : Side × Side) (paths : List (Side × Side)) (bIn bOut : List Inst) :
    M (Option (Side × Side)) := do
  match paths with
  | [] => return none
  | [p] => return some p
  | _ =>
    let cfg ← read
    let wIn := dedup (writesOf bIn)
    let wOut := dedup (writesOf bOut)
    let kIn := wIn.filter cfg.mut_[0]!.contains
    let kOut := wOut.filter cfg.mut_[1]!.contains
    joinPaths pre paths kIn kOut wIn wOut

/-- Two-arm variant of `joinPathsLazy` that avoids even concatenating `t ++ e` when fewer than
two paths reach the join. -/
def joinPathsLazy2 (pre : Side × Side) (paths : List (Side × Side))
    (t e t' e' : List Inst) : M (Option (Side × Side)) := do
  match paths with
  | [] => return none
  | [p] => return some p
  | _ =>
    let cfg ← read
    let wIn := dedup (writesOfAcc e (writesOfAcc t #[])).toList
    let wOut := dedup (writesOfAcc e' (writesOfAcc t' #[])).toList
    let kIn := wIn.filter cfg.mut_[0]!.contains
    let kOut := wOut.filter cfg.mut_[1]!.contains
    joinPaths pre paths kIn kOut wIn wOut

theorem writesOfAcc_two (t e : List Inst) :
    (writesOfAcc e (writesOfAcc t #[])).toList = writesOf (t ++ e) := by
  rw [writesOfAcc_toList, writesOfAcc_toList, Array.toList_empty, List.nil_append]
  induction t with
  | nil => simp [writesOf]
  | cons i rest ih => simp [writesOf, ih, List.append_assoc]

theorem joinPathsLazy2_eq (pre : Side × Side) (paths : List (Side × Side)) (t e t' e' : List Inst) :
    joinPathsLazy2 pre paths t e t' e' = joinPathsLazy pre paths (t ++ e) (t' ++ e') := by
  unfold joinPathsLazy2 joinPathsLazy
  cases paths with
  | nil => rfl
  | cons p ps =>
    cases ps with
    | nil => rfl
    | cons q qs => simp only [writesOfAcc_two]

def eqTerms (what : String) (xs ys : List Nat) : M Unit := do
  unless xs == ys do throw s!"{what} differ"

def pushBack (i : Option Inst) (xs : List Inst) : List Inst := match i with
  | some i => i :: xs
  | none => xs

mutual
/-- Can instruction `i` of a ghost block do nothing observable? `bound`: the labels of the
blocks around it inside the ghost block (a branch may only go to one of them). -/
def ghostPureI (bound : List String) : Inst → Bool
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .mov .. | .addr ..
  | .dataAddr .. | .load .. | .vload .. | .prim .. | .assume .. => true
  | .br l | .brIf _ l => bound.contains l
  | .block l b => ghostPure (l :: bound) b
  | .ite _ t e => ghostPure bound t && ghostPure bound e
  -- (a `switch` in ghost code is not skippable: conservative, `when` is not ghost code)
  | _ => false

/-- A ghost block the output dropped is skippable if it can do nothing observable: it only
writes locals (which the walker forgets), reads memory, assumes, and branches inside
itself; no store, call, heap operation, `par`, loop, trap or return. -/
def ghostPure (bound : List String) : List Inst → Bool
  | [] => true
  | i :: rest => ghostPureI bound i && ghostPure bound rest
end

def instName : Inst → String
  | .call _ _ n _ => s!"call {n}" | .ite .. => "ite" | .switch .. => "switch" | .loop l _ => s!"loop {l}"
  | .block l _ => s!"block {l}" | .br l => s!"br {l}" | .brIf _ l => s!"brIf {l}"
  | .trap r _ => s!"trap {r}" | .ret _ => "ret" | .halloc .. => "halloc" | .hfree .. => "hfree"
  | .hrealloc .. => "hrealloc" | .arenaEnter .. => "arenaEnter" | .arenaExit .. => "arenaExit"
  | .par .. => "par" | .assume .. => "assume" | _ => "an instruction"

def describe (side : Nat) (s : Side) (i : Inst) : M String := do
  match i with
  | .ite c .. | .brIf c _ | .switch c .. =>
    let t ← opnd side s c
    let rg ← rangeOf s t
    return s!"{instName i} on {← showTerm 4 t} in [{rg.lo}, {rg.hi}]"
  | _ => return instName i

def worldDiff (a b : Side) (what : String) : M Unit := do
  unless a.world == b.world do
    throw s!"memory differs {what}: {← showTerm 5 a.world} against {← showTerm 5 b.world}"

def addExit (l : String) (p : Side × Side) : M Unit :=
  modify fun st => { st with exits := st.exits.insert l ((st.exits.getD l #[]).push p) }

def takeExits (l : String) : M (Array (Side × Side)) := modifyGet fun st =>
  (st.exits.getD l #[], { st with exits := st.exits.erase l })

/-- Keys the two sides share at a loop head, and how each side sees them. -/
structure LoopKeys where
  /-- Locals shared by both sides (checked on entry and at back edges). -/
  joint  : List LocalId
  /-- Output locals related to an input cell through `promote`'s certificate. -/
  certd  : List (LocalId × LocalId × Nat × W)
  /-- Regions present on both sides. -/
  regs   : List LocalId

def checkLoopRel (k : LoopKeys) (a b : Side) (where_ : String) : M Unit := do
  for x in k.joint do
    let some ta := a.vals.get? x | throw s!"local {x} unbound on input {where_}"
    let some tb := b.vals.get? x | throw s!"local {x} unbound on output {where_}"
    unless ta == tb do
      throw s!"local {x} differs {where_}: {← showTerm 4 ta} against {← showTerm 4 tb}"
  for (s, g, o, w) in k.certd do
    let some r := a.regs.get? g | throw s!"buffer {g} missing {where_}"
    let some vo := b.vals.get? s | throw s!"scalar {s} unbound {where_}"
    let vi ← loadReg r (← mkImm o) w
    unless vo == vi do
      throw s!"scalar {s} (buffer {g} at {o}) differs {where_}: {← showTerm 4 vi} against {← showTerm 4 vo}"
  for g in k.regs do
    unless ((a.regs.get? g).map (·.state)) == ((b.regs.get? g).map (·.state)) do
      let sa ← match a.regs.get? g with | some r => showTerm 7 r.state | none => pure "-"
      let sb ← match b.regs.get? g with | some r => showTerm 7 r.state | none => pure "-"
      throw s!"buffer {g} differs {where_}: {sa} against {sb}"
  worldDiff a b where_

mutual
/-- `xs` as one list: every instruction, at any depth, in order. -/
def flatI : Inst → Array Inst → Array Inst
  | .block _ b, acc | .loop _ b, acc => flatL b acc
  | .ite _ t e, acc => flatL e (flatL t acc)
  | .switch _ _ as d, acc => flatL d (flatA as acc)
  | i, acc => acc.push i

def flatL : List Inst → Array Inst → Array Inst
  | [], acc => acc
  | i :: rest, acc => flatL rest (flatI i acc)

def flatA : List (List Nat × List Inst) → Array Inst → Array Inst
  | [], acc => acc
  | (_, b) :: rest, acc => flatA rest (flatL b acc)
end

/-- The ranges (offset, bytes) that the instructions `is` of `side` write in each of its
buffers; `none`: somewhere, or a number of bytes, that is not fixed. `s`: the side before
them, for the pointers they take from there. Only a guess (`entryKeep`): what it lets
through is checked at the back edges. -/
def cellWrites (side : Nat) (s : Side) (is : Array Inst) :
    M (Array (LocalId × Option (Nat × Nat))) := do
  let cfg ← read
  let roots := cfg.roots[side]!
  -- the fixed offset of each pointer in its buffer, if it has one; a pointer the
  -- instructions do not make has the term it has in `s`
  let mut offs : Std.HashMap LocalId (Option Nat) := {}
  let mut out : Array (LocalId × Option (Nat × Nat)) := #[]
  for i in is do
    let offOf (o : Operand) : M (Option Nat) := do
      let .local x := o | return none
      if let some k := offs.get? x then return k
      let some t := s.vals.get? x | return none
      match ← node t with
      | .alloc _ => return some 0
      | .ptr _ k => immOf? k
      | _ => return none
    let addrOf (a : Addr) : M (Option Nat) := do
      if a.index.isSome then return none
      return (← offOf a.base).map (· + a.offset)
    let write (a : Addr) (n : Option Nat) : M (Array (LocalId × Option (Nat × Nat))) := do
      let .local x := a.base | return #[]
      let some g := roots.get? x | return #[]
      match ← addrOf a, n with
      | some k, some n => return #[(g, some (k, n))]
      | _, _ => return #[(g, none)]
    match i with
    | .mov d o =>
      if roots.contains d then
        let k ← offOf o
        offs := offs.insert d (match offs.get? d with
          | some k' => if k' == k then k else none
          | none => k)
    | .addr d a =>
      if roots.contains d then offs := offs.insert d (← addrOf a)
    | .alloca d .. => out := out.push (d, none)
    | .store w a _ => out := out ++ (← write a (some w.bytes))
    | .vstore lane n a _ => out := out ++ (← write a (some (lane.bytes * n)))
    | .memset a _ n | .memcpy a _ n => out := out ++ (← write a (some n))
    | .fillBytes a .. | .copyBytes a .. => out := out ++ (← write a none)
    | .call _ _ callee args =>
      for (v, k) in args.zipIdx do
        if let .local x := v then
          if let some g := roots.get? x then
            if ((cfg.written.get? callee).map fun m => m &&& (1 <<< k) != 0).getD true then
              out := out.push (g, none)
    | _ => pure ()
  return out

/-- The cells of the certificate in the buffers `gIn` that no instruction of the loop
bodies seems to write, on either side. The output may have been folded with the value such
a cell has before the loop, so the walk needs that value the first time already: a walk with
a symbol for it stops at the first branch the output decided by it. -/
def entryKeep (body body' : List Inst) (a b : Side) (gIn : List LocalId) :
    M (List (LocalId × Nat × W)) := do
  let gs := setOf gIn
  let cells := (← read).cert.toList.filterMap fun (_, (g, o, w)) =>
    if gs.contains g && a.regs.contains g then some (g, o, w) else none
  if cells.isEmpty then return []
  let ws := (← cellWrites 0 a (flatL body #[])) ++ (← cellWrites 1 b (flatL body' #[]))
  let mut keep : List (LocalId × Nat × W) := []
  for (g, o, w) in cells do
    let hit := ws.any fun (g', r) => g' == g && match r with
      | some (o', n) => o' < o + w.bytes && o < o' + n
      | none => true
    -- (cells of one buffer may overlap: only disjoint ones are kept)
    let over := keep.any fun (g', o', w') => g' == g && o' < o + w.bytes && o < o' + w'.bytes
    unless hit || over do keep := (g, o, w) :: keep
  return keep

/-- Every back edge of a loop leaves each cell of `keep` with the value it had on entry (in
the states `a`, `b`), which is the value the walk gave it at the head: so every iteration
starts with that value (`loop_keeps_cell`, `regCacheOK_head_cell`). -/
def checkKeep (keep : List (LocalId × Nat × W)) (a b : Side) (backs : Array (Side × Side))
    (l : String) : M Unit := do
  for (g, o, w) in keep do
    let off ← mkImm o
    for (s0, side) in [(a, 0), (b, 1)] do
      let some r0 := s0.regs.get? g | continue
      let v ← loadReg r0 off w
      for (ba, bb) in backs do
        let some r := (if side == 0 then ba else bb).regs.get? g
          | throw s!"buffer {g} missing at a back edge of loop {l}"
        let v' ← loadReg r off w
        unless v' == v do
          throw s!"buffer {g} at {o} changes in loop {l}: {← showTerm 4 v} against {← showTerm 4 v'}"

mutual

/-- Walk both sides from here to the end of these lists: the fallthrough states, if
control can fall through. Branches out are recorded in `St.exits`. -/
def walk : Nat → List Inst → List Inst → Side → Side → M (Option (Side × Side))
  | 0, _, _, _, _ => throw "step budget exhausted"
  | fuel + 1, xs, ys, a, b => do
  let mut xs := xs
  let mut ys := ys
  let mut a := a
  let mut b := b
  let (ia, xs', a') ← advance 0 xs a
  a := a'
  -- a guard the linear engine removed: both sides learn that it does not fire before the
  -- output runs on, so that both build the terms after it with that fact (folded by it,
  -- an input term would otherwise meet an output term the output built without it)
  if let some (k, c) ← removedGuard? ia then
    let ca ← use 0 a c
    let a2 ← assumeCond a ca false
    let b2 ← assumeCond b ca false
    noteRemoved k a ca (← showTerm 3 ca)
    return ← walk fuel xs' ys a2 b2
  let (ib, ys', b') ← advance 1 ys b
  b := b'
  match ia, ib with
  | none, none => return some (a, b)
  | some (.assume c _), _ =>
    let ca ← use 0 a c
    match ib with
    | some (.assume c' _) =>
      if ca == (← use 1 b c') then
        a ← assumeCond a ca true
        b ← assumeCond b ca true
        xs := xs'; ys := ys'
        return ← walk fuel xs ys a b
    | _ => pure ()
    -- the output dropped it: an assume only ever adds an error, and an input that fails
    -- one constrains nothing, so both sides may rely on it from here
    a ← assumeCond a ca true
    b ← assumeCond b ca true
    xs := xs'; ys := pushBack ib ys'
  | _, some (.assume c _) =>
    let cb ← use 1 b c
    unless (← decideCond b cb) == some true do throw "an assume of the output is not justified"
    xs := pushBack ia xs'; ys := ys'
  | some (.block l body), _ =>
    match ib with
    | some (.block l' body') =>
      if l == l' then
        match ← blockBoth fuel l body body' a b with
        | some (a', b') => a := a'; b := b'; xs := xs'; ys := ys'; return ← walk fuel xs ys a b
        | none => return none
    | _ => pure ()
    -- ghost code (SPEC-v2 §1.3) is not code: Lower emits it only for the optimizer's
    -- analyses (the reference path has none) and the optimizer deletes it. It still runs
    -- on the input side, so it may be skipped only if it cannot be observed (`ghostPure`:
    -- no trap, store, call or branch out), and the locals it writes are forgotten (a
    -- ghost block that rewrote a live local would otherwise leave a stale term)
    unless isGhost l do throw s!"block {l}: the sides differ"
    unless ghostPure [l] body do throw s!"ghost block {l} may be observed"
    a := (writesOf body).foldl (fun s x => { s with vals := s.vals.erase x }) a
    xs := xs'; ys := pushBack ib ys'
  | some i, some j =>
    match i, j with
    | .ite c t e, .ite c' t' e' =>
      let ca ← use 0 a c
      let cb ← use 1 b c'
      unless ca == cb do
        throw s!"branch conditions differ: {← showTerm 4 ca} against {← showTerm 4 cb}"
      let pt ← walk fuel t t' (← assumeCond a ca true) (← assumeCond b ca true)
      let pe ← walk fuel e e' (← assumeCond a ca false) (← assumeCond b ca false)
      match ← joinPathsLazy2 (a, b) ([pt, pe].filterMap id) t e t' e' with
      | some (a', b') => a := a'; b := b'; xs := xs'; ys := ys'
      | none => return none
    | .switch c w as d, .switch c' w' as' d' =>
      -- the same scrutinee term and the same keys: each arm is checked against its
      -- counterpart knowing the scrutinee is one of its keys, the default knowing nothing
      -- more, and every path that falls through joins after the switch
      let ca ← use 0 a c
      let cb ← use 1 b c'
      unless ca == cb && w == w' && as.map (·.1) == as'.map (·.1) do
        throw s!"switches differ: {← showTerm 4 ca} against {← showTerm 4 cb}"
      let mut paths : Array (Side × Side) := #[]
      for ((ks, arm), (_, arm')) in as.zip as' do
        if ks.isEmpty then continue
        let k ← keysCond a w ca ks
        -- the scrutinee is between the least and the greatest key (an `or` of tests gives
        -- no interval by itself)
        let r : Rng := ⟨ks.foldl min (ks.headD 0), ks.foldl max 0⟩
        let sa ← noteRng (← assumeCond a k true) ca r
        let sb ← noteRng (← assumeCond b k true) ca r
        if let some p ← walk fuel arm arm' sa sb then
          paths := paths.push p
      -- the default: the scrutinee is none of the keys, so its interval shrinks past them
      -- at either end (`switchDefaultRange`)
      let rd ← rangeOf a ca
      let (da, db) ← match switchDefaultRange (as.flatMap (·.1)) rd.lo rd.hi with
        | some (lo, hi) => pure (← noteRng a ca ⟨lo, hi⟩, ← noteRng b ca ⟨lo, hi⟩)
        | none => pure (a, b)
      if let some p ← walk fuel d d' da db then paths := paths.push p
      match paths.toList with
      | [] => return none
      | [(a', b')] => a := a'; b := b'; xs := xs'; ys := ys'
      | ps =>
        let bodyIn := as.flatMap (·.2) ++ d
        let bodyOut := as'.flatMap (·.2) ++ d'
        match ← joinPathsLazy (a, b) ps bodyIn bodyOut with
        | some (a', b') => a := a'; b := b'; xs := xs'; ys := ys'
        | none => return none
    | .loop l body, .loop l' body' =>
      unless l == l' do throw s!"loops {l} and {l'}"
      match ← loopBoth fuel l body body' a b with
      | some (a', b') => a := a'; b := b'; xs := xs'; ys := ys'
      | none => return none
    | .br l, .br l' =>
      unless l == l' do throw s!"branches to {l} and {l'}"
      addExit l (a, b)
      return none
    | .brIf c l, .brIf c' l' =>
      unless l == l' do throw s!"branches to {l} and {l'}"
      let ca ← use 0 a c
      unless ca == (← use 1 b c') do throw s!"conditions of the branch to {l} differ"
      addExit l (← assumeCond a ca true, ← assumeCond b ca true)
      a ← assumeCond a ca false
      b ← assumeCond b ca false
      xs := xs'; ys := ys'
    | .trap r _, .trap r' _ =>
      unless r == r' do throw s!"traps {r} and {r'}"
      unless a.world == b.world do throw "memory differs at a trap"
      return none
    | .ret vs, .ret vs' =>
      let ta ← vs.mapM (use 0 a)
      noEscape a ta "a return"
      noEscape b ta "a return"
      eqTerms "returned values" ta (← vs'.mapM (use 1 b))
      worldDiff a b "at a return"
      return none
    | .call k ds n args, .call k' ds' n' args' =>
      unless k == k' && n == n' && ds.length == ds'.length do throw s!"calls of {n} and {n'}"
      let ta ← args.mapM (use 0 a)
      eqTerms s!"arguments of {n}" ta (← args'.mapM (use 1 b))
      -- the buffers the call is given (a callee that keeps none of them, `callRegions`):
      -- it reads them, so both sides must hand it the same contents, and what the ones
      -- it may write hold afterwards is a result of the call
      let (gs, ws) ← callRegions 0 a k n args ta
      unless (gs, ws) == (← callRegions 1 b k' n' args' ta) do
        throw s!"the call of {n} is given different buffers"
      worldDiff a b s!"at the call of {n}"
      let mut sts : Array Nat := #[]
      for g in gs do
        let some ra := a.regs.get? g | throw s!"buffer {g} missing at the call of {n}"
        let some rb := b.regs.get? g | throw s!"buffer {g} missing at the call of {n}"
        unless ra.state == rb.state do
          throw s!"buffer {g} differs at the call of {n}: {← showTerm 6 ra.state} against {← showTerm 6 rb.state}"
        sts := sts.push ra.state
      let e ← mk (.op ("call:" ++ n) (ta ++ [a.world] ++ sts.toList) gs) anyRng
      let mut k := 0
      for (d, d') in ds.zip ds' do
        a := bind a d (← mk (.res e k) (rngOfTy (← tyOf 0 d)))
        b := bind b d' (← mk (.res e k) (rngOfTy (← tyOf 1 d')))
        k := k + 1
      let w ← mk (.res e ds.length) anyRng
      a := { a with world := w }
      b := { b with world := w }
      -- a buffer the callee cannot write keeps its contents
      k := ds.length + 1
      for g in ws do
        let st ← mk (.res e k) anyRng
        a := setReg a g { (a.regs.get? g).get! with state := st, cells := {}, clean := false }
        b := setReg b g { (b.regs.get? g).get! with state := st, cells := {}, clean := false }
        k := k + 1
      xs := xs'; ys := ys'
    | .halloc d n al, .halloc d' n' al' =>
      let ta ← use 0 a n
      unless ta == (← use 1 b n') && al == al' do throw "heap allocations differ"
      unless a.world == b.world do throw "memory differs at a heap allocation"
      let e ← mk (.op "halloc" [ta, a.world] [al]) anyRng
      let p ← mk (.res e 0) anyRng
      let w ← mk (.res e 1) anyRng
      a := { bind a d p with world := w }
      b := { bind b d' p with world := w }
      xs := xs'; ys := ys'
    | .hfree p, .hfree p' =>
      let ta ← use 0 a p
      noEscape a [ta] "a heap free"
      noEscape b [ta] "a heap free"
      unless ta == (← use 1 b p') do throw "heap frees differ"
      unless a.world == b.world do throw "memory differs at a heap free"
      let w ← mk (.res (← mk (.op "hfree" [ta, a.world] []) anyRng) 0) anyRng
      a := { a with world := w }
      b := { b with world := w }
      xs := xs'; ys := ys'
    | .arenaEnter d, .arenaEnter d' =>
      unless a.world == b.world do throw "memory differs at an arena entry"
      let e ← mk (.op "arenaEnter" [a.world] []) anyRng
      let r ← mk (.res e 0) anyRng
      let w ← mk (.res e 1) anyRng
      a := { bind a d r with world := w }
      b := { bind b d' r with world := w }
      xs := xs'; ys := ys'
    | .arenaExit q, .arenaExit q' =>
      let tq ← use 0 a q
      unless tq == (← use 1 b q') do throw "arena exits differ"
      unless a.world == b.world do throw "memory differs at an arena exit"
      let w ← mk (.res (← mk (.op "arenaExit" [tq, a.world] []) anyRng) 0) anyRng
      a := { a with world := w }
      b := { b with world := w }
      xs := xs'; ys := ys'
    | .hrealloc d p n, .hrealloc d' p' n' =>
      let ta ← use 0 a n
      unless ta == (← use 1 b n') do throw "heap reallocations differ"
      let tp ← match p, p' with
        | some p, some p' => do
          let tp ← use 0 a p
          noEscape a [tp] "a heap reallocation"
          noEscape b [tp] "a heap reallocation"
          unless tp == (← use 1 b p') do throw "heap reallocations differ"
          pure [tp]
        | none, none => pure []
        | _, _ => throw "heap reallocations differ"
      unless a.world == b.world do throw "memory differs at a heap reallocation"
      let e ← mk (.op "hrealloc" ([ta] ++ tp ++ [a.world]) [tp.length]) anyRng
      let q ← mk (.res e 0) anyRng
      let w ← mk (.res e 1) anyRng
      a := { bind a d q with world := w }
      b := { bind b d' q with world := w }
      xs := xs'; ys := ys'
    | .par g c n, .par g' c' n' =>
      let tc ← use 0 a c
      let tn ← use 0 a n
      noEscape a [tc] "a par"
      noEscape b [tc] "a par"
      unless g == g' && tc == (← use 1 b c') && tn == (← use 1 b n') do throw "par differs"
      unless a.world == b.world do throw "memory differs at a par"
      let w ← mk (.res (← mk (.op ("par:" ++ g) [tc, tn, a.world] []) anyRng) 0) anyRng
      a := { a with world := w }
      b := { b with world := w }
      xs := xs'; ys := ys'
    | i, j => throw s!"the sides differ: {← describe 0 a i} against {← describe 1 b j}"
  | some i, none => throw s!"the input goes on with {← describe 0 a i}"
  | none, some j => throw s!"the output goes on with {← describe 1 b j}"
  walk fuel xs ys a b

def blockBoth : Nat → String → List Inst → List Inst → Side → Side → M (Option (Side × Side))
  | 0, _, _, _, _, _ => throw "step budget exhausted"
  | fuel + 1, l, body, body', a, b => do
  let saved ← takeExits l
  let p ← walk fuel body body' a b
  let es ← takeExits l
  modify fun st => if saved.isEmpty then st else { st with exits := st.exits.insert l saved }
  let paths := p.toList ++ es.toList
  joinPathsLazy (a, b) paths body body'

def loopBoth : Nat → String → List Inst → List Inst → Side → Side → M (Option (Side × Side))
  | 0, _, _, _, _, _ => throw "step budget exhausted"
  | fuel + 1, l, body, body', a, b => do
  let cfg ← read
  let (gIn, worldIn) := memWrites cfg.roots[0]! body cfg.written
  let (gOut, worldOut) := memWrites cfg.roots[1]! body' cfg.written
  -- what the body may change, per side; narrowed below to what it does change
  let mut wIn ← mutWrites 0 body
  let mut wOut ← mutWrites 1 body'
  let mut gIn := (dedup gIn).filter a.regs.contains
  let mut gOut := (dedup gOut).filter b.regs.contains
  let mut world := worldIn || worldOut
  let mut round := 0
  -- cells of the certificate (buffer, offset, width) that no iteration changes, although
  -- their buffer is written in the loop: they keep the value they had on entry
  let keep ← if gIn.isEmpty || cfg.cert.isEmpty then pure [] else entryKeep body body' a b gIn
  loopRound fuel l body body' a b wIn wOut gIn gOut world round keep

/-- One round of `loopBoth`: walk the body with the head symbols for what it may change
(`wIn`, `wOut`, `gIn`, `gOut`, `world`) and the certificate cells it keeps (`keep`). -/
def loopRound : Nat → String → List Inst → List Inst → Side → Side → List LocalId →
    List LocalId → List LocalId → List LocalId → Bool → Nat → List (LocalId × Nat × W) →
    M (Option (Side × Side))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => throw "step budget exhausted"
  | fuel + 1, l, body, body', a, b, wIn, wOut, gIn, gOut, world, round, keep => do
  let cfg ← read
  let mut wIn := wIn
  let mut wOut := wOut
  let mut gIn := gIn
  let mut gOut := gOut
  let mut world := world
  let mut round := round
  let mut keep := keep
  round := round + 1
  let j ← fresh
  -- a field shadow is related to its cell at this head only if the optimizer claims it
  let related (x : LocalId) : Bool :=
    !cfg.shadows.contains x || ((cfg.heads.get? l).any (·.contains x))
  let certd := (wOut.filterMap fun x => (cfg.cert.get? x).map fun (g, o, w) => (x, g, o, w)).filter
    fun (x, _, _, _) => cfg.outReads.contains x && related x
  -- a buffer the certificate relates whose input side changes in the loop, while the
  -- output side does not write the scalar: the scalar must still match each iteration
  let wInS := setOf wIn
  let wOutS := setOf wOut
  let gInS := setOf gIn
  let certIdle := if cfg.cert.isEmpty then [] else
    cfg.cert.toList.filterMap fun (x, (g, o, w)) =>
      if gInS.contains g && !wOutS.contains x && cfg.outReads.contains x && related x then some (x, g, o, w) else none
  -- a buffer an inlined callee allocates inside the loop does not exist at its head on
  -- the input side: the scalars standing for it are rewritten before they are read
  let certd := (certd ++ certIdle).filter fun (_, g, _, _) => a.regs.contains g
  let tInL := (writesOf body).filter (!cfg.mut_[0]!.contains ·)
  let tOutL := (writesOf body').filter (!cfg.mut_[1]!.contains ·)
  let tempIn := setOf tInL
  let tempOut := setOf tOutL
  let wBoth := dedup (wIn ++ wOut)
  let joint := wBoth.filter fun x =>
    cfg.outReads.contains x && !cfg.cert.contains x && cfg.ty[0]!.contains x &&
    a.vals.contains x && b.vals.contains x && !tempIn.contains x && !tempOut.contains x
  let jointS := setOf joint
  let gBoth := dedup (gIn ++ gOut)
  let regsBoth := gBoth.filter fun g => a.regs.contains g && b.regs.contains g
  let keys : LoopKeys := { joint, certd, regs := regsBoth }
  if round == 1 then checkLoopRel keys a b s!"on entry to loop {l}"
  -- head states
  let mut a' := a
  let mut b' := b
  for x in wBoth do
    if jointS.contains x then
      let t ← mk (.lphi j x 2) (rngOfTy (← tyOf 0 x))
      a' := bind a' x t
      b' := bind b' x t
    else
      if wInS.contains x && a.vals.contains x then
        a' := bind a' x (← mk (.lphi j x 0) (rngOfTy (← tyOf 0 x)))
      if wOutS.contains x && b.vals.contains x then
        b' := bind b' x (← mk (.lphi j x 1) (rngOfTy (← tyOf 1 x)))
  for g in gBoth do
    let shared := regsBoth.contains g
    if let some r := a'.regs.get? g then
      if gIn.contains g || shared then
        a' := setReg a' g { r with state := ← mk (.lphi j (2 ^ 40 + g) (if shared then 2 else 0)) anyRng,
                                   cells := {}, clean := false }
    if let some r := b'.regs.get? g then
      if gOut.contains g || shared then
        b' := setReg b' g { r with state := ← mk (.lphi j (2 ^ 40 + g) (if shared then 2 else 1)) anyRng,
                                   cells := {}, clean := false }
  if world then
    let w ← mk (.lphi j (2 ^ 41) 2) anyRng
    a' := { a' with world := w }
    b' := { b' with world := w }
  -- a local the body writes that is not a slot (a temp) has, at the head of a later
  -- iteration, the value the body wrote, not its value before the loop: it is unbound at the
  -- head (a well-formed temp has one defining instruction, so it is not bound there anyway;
  -- one written before the loop and in it would otherwise keep a stale term)
  a' := tInL.foldl (fun s x => { s with vals := s.vals.erase x }) a'
  b' := tOutL.foldl (fun s x => { s with vals := s.vals.erase x }) b'
  for (g, o, w) in keep do
    if let (some r0, some r) := (a.regs.get? g, a'.regs.get? g) then
      a' := setReg a' g { r with cells := r.cells.insert o (w, ← loadReg r0 (← mkImm o) w) }
    if let (some r0, some r) := (b.regs.get? g, b'.regs.get? g) then
      b' := setReg b' g { r with cells := r.cells.insert o (w, ← loadReg r0 (← mkImm o) w) }
  for (x, g, o, w) in certd do
    let some r := a'.regs.get? g | throw s!"buffer {g} missing at loop {l}"
    b' := bind b' x (← loadReg r (← mkImm o) w)
  let before := (← get).exits
  let saved ← takeExits l
  let p ← walk fuel body body' a' b'
  let backs ← takeExits l
  modify fun st => if saved.isEmpty then st else { st with exits := st.exits.insert l saved }
  -- what no back edge changed keeps its value from the entry: walk again without the
  -- symbols for it (an `if` that never writes in this loop, a counter of a loop that
  -- runs once), so that what follows the loop knows it
  let same (side : Nat) (x : LocalId) : Bool :=
    match (if side == 0 then a' else b').vals.get? x with
    | some h => backs.all fun (ba, bb) => (if side == 0 then ba else bb).vals.get? x == some h
    | none => false
  let fixIn := wIn.filter fun x =>
    if jointS.contains x then same 0 x && same 1 x else same 0 x
  let fixOut := wOut.filter fun x =>
    if jointS.contains x then same 0 x && same 1 x else same 1 x
  let regSame (side : Nat) (g : LocalId) : Bool :=
    let h := ((if side == 0 then a' else b').regs.get? g).map (·.state)
    backs.all fun (ba, bb) => ((if side == 0 then ba else bb).regs.get? g).map (·.state) == h
  let fixGIn := gIn.filter fun g => regSame 0 g && (!regsBoth.contains g || regSame 1 g)
  let fixGOut := gOut.filter fun g => regSame 1 g && (!regsBoth.contains g || regSame 0 g)
  let fixWorld := world && backs.all fun (ba, bb) => ba.world == a'.world && bb.world == b'.world
  -- a certificate cell that every back edge leaves as the head had it, whatever that
  -- was (the head's value of it is a symbol in this walk), is the same in every
  -- iteration: walk again with its value on entry in place of the symbol, so that what
  -- follows knows it (a field the loop never writes, beside one it does)
  let mut more : List (LocalId × Nat × W) := []
  for (_, (g, o, w)) in (if gIn.isEmpty || cfg.cert.isEmpty then [] else cfg.cert.toList) do
    if !gIn.contains g || keep.contains (g, o, w) || more.contains (g, o, w) then continue
    -- (cells of one buffer may overlap: only disjoint ones are kept)
    if (keep ++ more).any fun (g', o', w') => g' == g && o' < o + w.bytes && o < o' + w'.bytes then continue
    let some ra := a'.regs.get? g | continue
    let off ← mkImm o
    let ha ← loadReg ra off w
    let mut same := true
    for (ba, bb) in backs do
      match ba.regs.get? g with
      | some r => if (← loadReg r off w) != ha then same := false
      | none => same := false
      if let some rb := b'.regs.get? g then
        let hb ← loadReg rb off w
        match bb.regs.get? g with
        | some r => if (← loadReg r off w) != hb then same := false
        | none => same := false
    if same then more := (g, o, w) :: more
  if !more.isEmpty then
    keep := keep ++ more
    modify fun st => { st with exits := before }
    return ← loopRound fuel l body body' a b wIn wOut gIn gOut world round keep
  let asym := joint.any fun x => !wInS.contains x || !wOutS.contains x
  if (round < 4 || asym) && !(fixIn.isEmpty && fixOut.isEmpty && fixGIn.isEmpty && fixGOut.isEmpty && !fixWorld) then
    let fi := setOf fixIn
    let fo := setOf fixOut
    wIn := wIn.filter (!fi.contains ·)
    wOut := wOut.filter (!fo.contains ·)
    gIn := gIn.filter (!fixGIn.contains ·)
    gOut := gOut.filter (!fixGOut.contains ·)
    if fixWorld then world := false
    modify fun st => { st with exits := before }
    return ← loopRound fuel l body body' a b wIn wOut gIn gOut world round keep
  checkKeep keep a b backs l
  for (ba, bb) in backs do
    checkLoopRel keys ba bb s!"at a back edge of loop {l}"
  return p

end

/-! ## Functions -/

mutual
def readsOfI : Inst → List LocalId
  | .bin _ _ _ a b => [a, b].filterMap fun | .local x => some x | _ => none
  | .not _ _ a | .zext _ _ _ a | .trunc _ _ _ a | .sext _ _ _ a | .mov _ a =>
    [a].filterMap fun | .local x => some x | _ => none
  | .select _ _ c a b => [c, a, b].filterMap fun | .local x => some x | _ => none
  | .addr _ a | .load _ _ a | .memset a .. | .vload _ _ _ a =>
    (a.base :: a.index.toList).filterMap fun | .local x => some x | _ => none
  | .store _ a v | .vstore _ _ a v =>
    (v :: a.base :: a.index.toList).filterMap fun | .local x => some x | _ => none
  | .memcpy a b _ =>
    (a.base :: a.index.toList ++ b.base :: b.index.toList).filterMap fun | .local x => some x | _ => none
  | .copyBytes a b n =>
    (n :: a.base :: a.index.toList ++ b.base :: b.index.toList).filterMap fun | .local x => some x | _ => none
  | .fillBytes a b n =>
    (b :: n :: a.base :: a.index.toList).filterMap fun | .local x => some x | _ => none
  | .halloc _ n _ => [n].filterMap fun | .local x => some x | _ => none
  | .hfree p | .arenaExit p => [p].filterMap fun | .local x => some x | _ => none
  | .hrealloc _ p n => (n :: p.toList).filterMap fun | .local x => some x | _ => none
  | .call _ _ _ vs | .ret vs | .prim _ _ vs =>
    vs.filterMap fun | .local x => some x | _ => none
  | .par _ c n => [c, n].filterMap fun | .local x => some x | _ => none
  | .ite c t e =>
    ([c].filterMap fun | .local x => some x | _ => none) ++ readsOf t ++ readsOf e
  | .switch c _ as d =>
    ([c].filterMap fun | .local x => some x | _ => none) ++ readsOfArms as ++ readsOf d
  | .brIf c _ | .assume c _ => [c].filterMap fun | .local x => some x | _ => none
  | .block _ b | .loop _ b => readsOf b
  | _ => []

def readsOf : List Inst → List LocalId
  | [] => []
  | i :: rest => readsOfI i ++ readsOf rest

def readsOfArms : List (List Nat × List Inst) → List LocalId
  | [] => []
  | (_, b) :: rest => readsOf b ++ readsOfArms rest
end

@[inline] private def pushOp (o : Operand) (acc : Array LocalId) : Array LocalId :=
  match o with | .local x => acc.push x | _ => acc

@[inline] private def pushAddr (a : Addr) (acc : Array LocalId) : Array LocalId :=
  let acc := pushOp a.base acc
  match a.index with | some ix => pushOp ix acc | none => acc

private theorem pushOp_toList (o : Operand) (acc : Array LocalId) :
    (pushOp o acc).toList = acc.toList ++ ([o].filterMap fun | .local x => some x | _ => none) := by
  cases o <;> simp [pushOp]

private theorem pushOp_foldl_toList : ∀ (os : List Operand) (acc : Array LocalId),
    (os.foldl (fun a o => pushOp o a) acc).toList =
      acc.toList ++ os.filterMap (fun | .local x => some x | _ => none)
  | [], acc => by simp
  | o :: os, acc => by
    rw [List.foldl_cons, pushOp_foldl_toList os (pushOp o acc)]
    cases o <;> simp [pushOp, List.append_assoc]

private theorem pushAddr_toList (a : Addr) (acc : Array LocalId) :
    (pushAddr a acc).toList =
      acc.toList ++ (a.base :: a.index.toList).filterMap (fun | .local x => some x | _ => none) := by
  rcases a with ⟨base, index, scale, offset⟩
  cases index with
  | none => cases base <;> simp [pushAddr, pushOp]
  | some ix => cases base <;> cases ix <;> simp [pushAddr, pushOp, List.append_assoc]

mutual
/-- O(N) array-accumulating `readsOfI`. -/
def readsOfIAcc : Inst → Array LocalId → Array LocalId
  | .bin _ _ _ a b, acc => pushOp b (pushOp a acc)
  | .not _ _ a, acc | .zext _ _ _ a, acc | .trunc _ _ _ a, acc | .sext _ _ _ a, acc
  | .mov _ a, acc => pushOp a acc
  | .select _ _ c a b, acc => pushOp b (pushOp a (pushOp c acc))
  | .addr _ a, acc | .load _ _ a, acc | .memset a .., acc | .vload _ _ _ a, acc => pushAddr a acc
  | .store _ a v, acc | .vstore _ _ a v, acc => pushAddr a (pushOp v acc)
  | .memcpy a b _, acc => pushAddr b (pushAddr a acc)
  | .copyBytes a b n, acc => pushAddr b (pushAddr a (pushOp n acc))
  | .fillBytes a b n, acc => pushAddr a (pushOp n (pushOp b acc))
  | .halloc _ n _, acc => pushOp n acc
  | .hfree p, acc | .arenaExit p, acc => pushOp p acc
  | .hrealloc _ p n, acc =>
    let acc := pushOp n acc
    match p with | some x => pushOp x acc | none => acc
  | .call _ _ _ vs, acc | .ret vs, acc | .prim _ _ vs, acc => vs.foldl (fun a o => pushOp o a) acc
  | .par _ c n, acc => pushOp n (pushOp c acc)
  | .ite c t e, acc => readsOfAcc e (readsOfAcc t (pushOp c acc))
  | .switch c _ as d, acc => readsOfAcc d (readsOfArmsAcc as (pushOp c acc))
  | .brIf c _, acc | .assume c _, acc => pushOp c acc
  | .block _ b, acc | .loop _ b, acc => readsOfAcc b acc
  | _, acc => acc

def readsOfAcc : List Inst → Array LocalId → Array LocalId
  | [], acc => acc
  | i :: rest, acc => readsOfAcc rest (readsOfIAcc i acc)

def readsOfArmsAcc : List (List Nat × List Inst) → Array LocalId → Array LocalId
  | [], acc => acc
  | (_, b) :: rest, acc => readsOfArmsAcc rest (readsOfAcc b acc)
end

mutual
private theorem readsOfIAcc_toList : ∀ (i : Inst) (acc : Array LocalId),
    (readsOfIAcc i acc).toList = acc.toList ++ readsOfI i
  | .bin _ _ _ a b, acc => by
    cases a <;> cases b <;> simp [readsOfIAcc, readsOfI, pushOp, List.append_assoc]
  | .not _ _ a, acc | .zext _ _ _ a, acc | .trunc _ _ _ a, acc | .sext _ _ _ a, acc
  | .mov _ a, acc => by
    simp [readsOfIAcc, readsOfI, pushOp_toList]
  | .select _ _ c a b, acc => by
    cases c <;> cases a <;> cases b <;> simp [readsOfIAcc, readsOfI, pushOp, List.append_assoc]
  | .addr _ a, acc | .load _ _ a, acc | .memset a .., acc | .vload _ _ _ a, acc => by
    simp [readsOfIAcc, readsOfI, pushAddr_toList]
  | .store _ a v, acc | .vstore _ _ a v, acc => by
    rw [readsOfIAcc, pushAddr_toList, pushOp_toList, readsOfI]
    cases v <;> simp [List.append_assoc]
  | .memcpy a b _, acc => by
    rw [readsOfIAcc, pushAddr_toList, pushAddr_toList, readsOfI, List.append_assoc, ← List.filterMap_append]
  | .copyBytes a b n, acc => by
    rw [readsOfIAcc, pushAddr_toList, pushAddr_toList, pushOp_toList, readsOfI,
      List.append_assoc, List.append_assoc, ← List.filterMap_append, ← List.filterMap_append]
    rfl
  | .fillBytes a b n, acc => by
    rw [readsOfIAcc, pushAddr_toList, pushOp_toList, pushOp_toList, readsOfI]
    cases b <;> cases n <;> simp [List.append_assoc]
  | .halloc _ n _, acc | .hfree n, acc | .arenaExit n, acc | .brIf n _, acc | .assume n _, acc => by
    simp [readsOfIAcc, readsOfI, pushOp_toList]
  | .hrealloc _ p n, acc => by
    cases p with
    | none => cases n <;> simp [readsOfIAcc, readsOfI, pushOp]
    | some x => cases n <;> cases x <;> simp [readsOfIAcc, readsOfI, pushOp, List.append_assoc]
  | .call _ _ _ vs, acc | .ret vs, acc | .prim _ _ vs, acc => by
    simp [readsOfIAcc, readsOfI, pushOp_foldl_toList]
  | .par _ c n, acc => by
    cases c <;> cases n <;> simp [readsOfIAcc, readsOfI, pushOp, List.append_assoc]
  | .ite c t e, acc => by
    simp [readsOfIAcc, readsOfI, readsOfAcc_toList, pushOp_toList, List.append_assoc]
  | .switch c _ as d, acc => by
    simp [readsOfIAcc, readsOfI, readsOfAcc_toList, readsOfArmsAcc_toList, pushOp_toList, List.append_assoc]
  | .block _ b, acc | .loop _ b, acc => by
    simp [readsOfIAcc, readsOfI, readsOfAcc_toList]
  | .alloca .., acc | .dataAddr .., acc | .arenaEnter .., acc | .br .., acc | .trap .., acc => by
    simp [readsOfIAcc, readsOfI]

private theorem readsOfAcc_toList : ∀ (xs : List Inst) (acc : Array LocalId),
    (readsOfAcc xs acc).toList = acc.toList ++ readsOf xs
  | [], acc => by simp [readsOfAcc, readsOf]
  | i :: rest, acc => by
    rw [readsOfAcc, readsOfAcc_toList rest, readsOfIAcc_toList i, readsOf, List.append_assoc]

private theorem readsOfArmsAcc_toList : ∀ (as : List (List Nat × List Inst)) (acc : Array LocalId),
    (readsOfArmsAcc as acc).toList = acc.toList ++ readsOfArms as
  | [], acc => by simp [readsOfArmsAcc, readsOfArms]
  | (_, b) :: rest, acc => by
    rw [readsOfArmsAcc, readsOfArmsAcc_toList rest, readsOfAcc_toList b, readsOfArms, List.append_assoc]
end

def readsOfFast (xs : List Inst) : List LocalId := (readsOfAcc xs #[]).toList

@[csimp] theorem readsOf_eq_readsOfFast : readsOf = readsOfFast := by
  funext xs
  simp [readsOfFast, readsOfAcc_toList]

mutual
/-- Every `block` / `loop` label declared in `i`. -/
def labelsOfI : Inst → List String
  | .block l b | .loop l b => l :: labelsOf b
  | .ite _ t e => labelsOf t ++ labelsOf e
  | .switch _ _ as d => labelsOfArms as ++ labelsOf d
  | _ => []

/-- Every `block` / `loop` label declared in `xs`. -/
def labelsOf : List Inst → List String
  | [] => []
  | i :: rest => labelsOfI i ++ labelsOf rest

def labelsOfArms : List (List Nat × List Inst) → List String
  | [] => []
  | (_, b) :: rest => labelsOf b ++ labelsOfArms rest
end

mutual
/-- O(N) array-accumulating `labelsOfI`. -/
def labelsOfIAcc : Inst → Array String → Array String
  | .block l b, acc | .loop l b, acc => labelsOfAcc b (acc.push l)
  | .ite _ t e, acc => labelsOfAcc e (labelsOfAcc t acc)
  | .switch _ _ as d, acc => labelsOfAcc d (labelsOfArmsAcc as acc)
  | _, acc => acc

def labelsOfAcc : List Inst → Array String → Array String
  | [], acc => acc
  | i :: rest, acc => labelsOfAcc rest (labelsOfIAcc i acc)

def labelsOfArmsAcc : List (List Nat × List Inst) → Array String → Array String
  | [], acc => acc
  | (_, b) :: rest, acc => labelsOfArmsAcc rest (labelsOfAcc b acc)
end

mutual
private theorem labelsOfIAcc_toList : ∀ (i : Inst) (acc : Array String),
    (labelsOfIAcc i acc).toList = acc.toList ++ labelsOfI i
  | .block l b, acc | .loop l b, acc => by
    simp [labelsOfIAcc, labelsOfI, labelsOfAcc_toList]
  | .ite _ t e, acc => by
    simp [labelsOfIAcc, labelsOfI, labelsOfAcc_toList, List.append_assoc]
  | .switch _ _ as d, acc => by
    simp [labelsOfIAcc, labelsOfI, labelsOfAcc_toList, labelsOfArmsAcc_toList, List.append_assoc]
  | .bin .., acc | .not .., acc | .zext .., acc | .trunc .., acc | .sext .., acc
  | .select .., acc | .mov .., acc | .alloca .., acc | .dataAddr .., acc | .addr .., acc
  | .load .., acc | .vload .., acc | .store .., acc | .vstore .., acc | .memcpy .., acc
  | .memset .., acc | .copyBytes .., acc | .fillBytes .., acc | .halloc .., acc
  | .hfree .., acc | .hrealloc .., acc | .arenaEnter .., acc | .arenaExit .., acc
  | .call .., acc | .prim .., acc | .par .., acc | .br .., acc | .brIf .., acc
  | .ret .., acc | .trap .., acc | .assume .., acc => by
    simp [labelsOfIAcc, labelsOfI]

private theorem labelsOfAcc_toList : ∀ (xs : List Inst) (acc : Array String),
    (labelsOfAcc xs acc).toList = acc.toList ++ labelsOf xs
  | [], acc => by simp [labelsOfAcc, labelsOf]
  | i :: rest, acc => by
    rw [labelsOfAcc, labelsOfAcc_toList rest, labelsOfIAcc_toList i, labelsOf, List.append_assoc]

private theorem labelsOfArmsAcc_toList : ∀ (as : List (List Nat × List Inst)) (acc : Array String),
    (labelsOfArmsAcc as acc).toList = acc.toList ++ labelsOfArms as
  | [], acc => by simp [labelsOfArmsAcc, labelsOfArms]
  | (_, b) :: rest, acc => by
    rw [labelsOfArmsAcc, labelsOfArmsAcc_toList rest, labelsOfAcc_toList b, labelsOfArms, List.append_assoc]
end

def labelsOfFast (xs : List Inst) : List String := (labelsOfAcc xs #[]).toList

@[csimp] theorem labelsOf_eq_labelsOfFast : labelsOf = labelsOfFast := by
  funext xs
  simp [labelsOfFast, labelsOfAcc_toList]

/-- The constant an operand has from constant temps (`known`). -/
def constOf (known : Std.HashMap LocalId Nat) : Operand → Option Nat
  | .imm _ n => some n
  | .local x => known.get? x

/-- The instructions of `xs` in order, skipping the arms of `ite`s whose condition is a
constant computed from constants, as the walker folds it (`binT`; a slot holds a constant
until it is written again, and loops and blocks forget the slots they write). -/
partial def liveInsts (mutable : Std.HashSet LocalId) (known : Std.HashMap LocalId Nat)
    (xs : List Inst) (acc : Array Inst) : Std.HashMap LocalId Nat × Array Inst :=
  xs.foldl (fun (known, acc) i =>
    let acc := acc.push i
    let def_ (d : LocalId) (v : Option Nat) : Std.HashMap LocalId Nat :=
      match v with
      | some n => known.insert d n
      | none => known.erase d
    let forgetList (k : Std.HashMap LocalId Nat) (ws : List LocalId) : Std.HashMap LocalId Nat :=
      ws.foldl (fun k d => if mutable.contains d then k.erase d else k) k
    match i with
    | .loop _ b =>
      let ws := writesOf b
      let k := forgetList known ws
      let (k', acc) := liveInsts mutable k b acc
      (forgetList k' ws, acc)
    | .block _ b =>
      let (k', acc) := liveInsts mutable known b acc
      (forgetList k' (writesOf b), acc)
    | .ite c t e =>
      match constOf known c with
      | some n => liveInsts mutable known (if n != 0 then t else e) acc
      | none =>
        let (k1, acc) := liveInsts mutable known t acc
        let (k2, acc) := liveInsts mutable known e acc
        (k1.fold (fun m x v => if k2.get? x == some v then m.insert x v else m) {}, acc)
    | .switch c _ as d =>
      match constOf known c with
      | some n => liveInsts mutable known (Inst.pick n as d) acc
      | none =>
        let (k0, acc) := liveInsts mutable known d acc
        as.foldl (fun (k, acc) (_, b) =>
          let (kb, acc) := liveInsts mutable known b acc
          (k.fold (fun m x v => if kb.get? x == some v then m.insert x v else m) {}, acc)) (k0, acc)
    | .mov d a => (def_ d (constOf known a), acc)
    | .bin d op w a b =>
      (def_ d (match constOf known a, constOf known b with
        | some x, some y => some (Interp.binNat op w x y)
        | _, _ => none), acc)
    | .zext d _ _ a => (def_ d (constOf known a), acc)
    | .trunc d _ t a => (def_ d ((constOf known a).map (truncNat t)), acc)
    | .not d w a => (def_ d ((constOf known a).map (Interp.notNat w)), acc)
    | i => ((writesOfI i).foldl (fun k d => k.erase d) known, acc)) (known, acc)

/-! ## Buffers lent to calls

A stack buffer whose address is an argument of a call is still a region when the callee
keeps no pointer to it: then the callee, and what it calls, can read and write the buffer
during the call and nothing can afterwards, so the buffer's contents are an input and a
result of that call and of no other (`callRegions`, `walk`). Whether a function keeps a
parameter is decided here, from the module, without the optimizer: a parameter is **kept**
when a pointer derived from it (by `mov` or `addr`) is used as anything but the base of a
memory access or an argument the callee does not keep; that is, when it is stored as a
value, returned, selected, used in arithmetic or as an index, freed, or passed to an
`extern`, a `par`, a function outside the module, a function whose body is not what runs
(an intrinsic, the lock, an atomic operation) or a parameter that is kept. Flow has no
other way to make a pointer into a buffer than to derive it, so a parameter that is not
kept is gone when the call returns. A parameter is **written** when a pointer derived from
it is the base of a store, a fill or the destination of a copy, is passed to a parameter
that is written, or is kept: a callee that neither keeps nor writes a parameter leaves the
buffer as it found it, so the buffer is an input of the call and not a result. -/

/-- Where the operands of one instruction (not of its nested ones) go: copied into another
local, handed to a direct call, or anything else a pointer could be kept by. The base of an
address is none of these. -/
structure PtrFlow where
  copies : List (LocalId × Operand) := []
  call   : Option (String × List Operand) := none
  leaks  : List Operand := []
  /-- The bases of the addresses the instruction writes at. -/
  writes : List Operand := []

def ptrFlow : Inst → PtrFlow
  | .mov d a => { copies := [(d, a)] }
  | .addr d a => { copies := [(d, a.base)], leaks := a.index.toList }
  | .load _ _ a | .vload _ _ _ a => { leaks := a.index.toList }
  | .memset a .. => { leaks := a.index.toList, writes := [a.base] }
  | .store _ a v | .vstore _ _ a v => { leaks := v :: a.index.toList, writes := [a.base] }
  | .memcpy a b _ => { leaks := a.index.toList ++ b.index.toList, writes := [a.base] }
  | .copyBytes a b n => { leaks := n :: a.index.toList ++ b.index.toList, writes := [a.base] }
  | .fillBytes a b n => { leaks := b :: n :: a.index.toList, writes := [a.base] }
  | .call .direct _ g vs => { call := some (g, vs) }
  | .call .extern _ _ vs | .ret vs | .prim _ _ vs => { leaks := vs }
  | .bin _ _ _ a b => { leaks := [a, b] }
  | .not _ _ a | .zext _ _ _ a | .trunc _ _ _ a | .sext _ _ _ a => { leaks := [a] }
  | .select _ _ c a b => { leaks := [c, a, b] }
  | .halloc _ n _ => { leaks := [n] }
  | .hfree p | .arenaExit p => { leaks := [p] }
  | .hrealloc _ p n => { leaks := n :: p.toList }
  | .par _ c n => { leaks := [c, n] }
  | .ite c .. | .brIf c _ | .assume c _ | .switch c .. => { leaks := [c] }
  | _ => {}

partial def everyInst (xs : List Inst) (acc : Array Inst) : Array Inst :=
  xs.foldl (fun acc i => match i with
    | .block _ b | .loop _ b => everyInst b (acc.push i)
    | .ite _ t e => everyInst e (everyInst t (acc.push i))
    | .switch _ _ as d => everyInst d (as.foldl (fun acc a => everyInst a.2 acc) (acc.push i))
    | i => acc.push i) acc

/-- Is `f`'s Flow body not what a backend runs (so that it says nothing about the
function's arguments)? -/
def bodyReplaced (f : Func) : Bool :=
  f.hw.isSome || f.name == "clv$dispatch" ||
    ["clv$atomic$", "clv$locked$", "clv$sched$"].any fun pre => f.name.startsWith pre

/-- `1 <<< k`, the set holding parameter `k` alone. In machine words below 62: compiled
`Nat` shifts go through GMP even when the result is small, and the fixpoints over these
sets showed it (read a bit with `Nat.testBit`, which shifts right and does not). -/
@[inline] def paramBit (k : Nat) : Nat :=
  if k < 62 then ((1 : UInt64) <<< k.toUInt64).toNat else 1 <<< k

/-- What the functions of a module may do with their pointer parameters, as sets of
positions (bit `k`). `kept`: keep a pointer derived from the parameter. `written`: write
memory through one, or keep it (then the write can come later). -/
structure ParamUse where
  kept    : Std.HashMap String Nat := {}
  written : Std.HashMap String Nat := {}

/-- Close a per-function set under the calls: an argument position the callee has in its
set puts the parameters that reach that argument into the caller's set. -/
def closeUnderCalls (own : Std.HashMap String Nat) (calls : Array (String × String × List Nat)) :
    Std.HashMap String Nat := Id.run do
  let mut set := own
  let mut grew := true
  while grew do
    grew := false
    for (caller, callee, srcs) in calls do
      let ck := set.get? callee
      let mut add := 0
      let mut k := 0
      for src in srcs do
        let has := match ck with
          | some km => km.testBit k
          | none => true
        if has then add := add ||| src
        k := k + 1
      let have_ := set.getD caller 0
      if have_ ||| add != have_ then
        set := set.insert caller (have_ ||| add)
        grew := true
  return set

/-- One function's part of `paramUse`: the positions its own instructions keep and write
through, and for each direct call the positions that reach each argument. -/
def paramUseOf (f : Func) : Nat × Nat × Array (String × String × List Nat) := Id.run do
  if bodyReplaced f then
    return (2 ^ f.params.length - 1, 2 ^ f.params.length - 1, #[])
  let insts := everyInst f.body #[]
  -- which parameters each local may point into
  let mut from_ : Std.HashMap LocalId Nat := {}
  let mut k := 0
  for p in f.params do
    from_ := from_.insert p (from_.getD p 0 ||| paramBit k)
    k := k + 1
  let mut grew := true
  while grew do
    grew := false
    for i in insts do
      for (d, a) in (ptrFlow i).copies do
        let .local x := a | continue
        let have_ := from_.getD d 0
        let all := have_ ||| from_.getD x 0
        if all != have_ then
          from_ := from_.insert d all
          grew := true
  let srcOf (o : Operand) : Nat := match o with
    | .local x => from_.getD x 0
    | _ => 0
  let mut kp := 0
  let mut wr := 0
  let mut calls : Array (String × String × List Nat) := #[]
  for i in insts do
    let fl := ptrFlow i
    for o in fl.leaks do kp := kp ||| srcOf o
    for o in fl.writes do wr := wr ||| srcOf o
    if let some (g, vs) := fl.call then
      calls := calls.push (f.name, g, vs.map srcOf)
  return (kp, wr ||| kp, calls)

def paramUse (m : Module) : ParamUse := Id.run do
  -- every function on its own (`paramUseOf`, in parallel tasks), then the results in
  -- module order
  let fs := m.funcs.toArray
  let per := Par.parMap paramUseOf fs
  let mut keeps : Std.HashMap String Nat := {}
  let mut writes : Std.HashMap String Nat := {}
  let mut calls : Array (String × String × List Nat) := #[]
  for (f, (kp, wr, cs)) in fs.zip per do
    keeps := keeps.insert f.name kp
    writes := writes.insert f.name wr
    calls := calls ++ cs
  return { kept := closeUnderCalls keeps calls, written := closeUnderCalls writes calls }

/-- The parameters each function of `m` may keep a pointer to (bit `k`). -/
def keptParams (m : Module) : Std.HashMap String Nat := (paramUse m).kept

/-- The stack buffers of `f` that never escape, and the pointer temps into each: a buffer
escapes when a pointer into it is anything but the base of a memory access or the source
of another such pointer temp. -/
partial def regionScan (f : Func) (kept : Std.HashMap String Nat := {}) :
    Std.HashSet LocalId × Std.HashMap LocalId LocalId := Id.run do
  let mutable : Std.HashSet LocalId := f.locals.foldl (fun s l => if l.mutable then s.insert l.id else s) {}
  let mut roots : Std.HashMap LocalId LocalId := {}
  let mut esc : Std.HashSet LocalId := {}
  let mut allocas : Array LocalId := #[]
  let mut allocaSet : Std.HashSet LocalId := {}
  -- the instructions, in order (temps are defined before their uses), leaving out the arms
  -- of branches on constants: the validator's own folding never enters them (inlining
  -- leaves `if 0:` arms that pass a buffer to a call, which would make it escape)
  let insts := (liveInsts mutable {} f.body #[]).2
  -- every write of each local: `some y` for a copy of (or address into) local `y`.
  -- parameters come from the caller, so a mutable parameter overwritten with a stack buffer
  -- address must not be mistaken for always pointing into that buffer.
  let mut srcs : Std.HashMap LocalId (List (Option LocalId)) := {}
  for p in f.params do srcs := srcs.insert p [none]
  for i in insts do
    let add (d : LocalId) (src : Option LocalId) (m : Std.HashMap LocalId (List (Option LocalId))) :=
      m.insert d (src :: m.getD d [])
    match i with
    | .alloca d .. =>
      if allocaSet.contains d || mutable.contains d then esc := esc.insert d
      unless allocaSet.contains d do
        allocaSet := allocaSet.insert d
        allocas := allocas.push d
      roots := roots.insert d d
    | .addr d { base := .local y, .. } | .mov d (.local y) => srcs := add d (some y) srcs
    | .block .. | .loop .. | .ite .. | .switch .. => pure ()
    | i => for d in writesOfI i do srcs := add d none srcs
  -- Filter to locals whose writes are all pointer copies (`some _`) for the fixed-point loop,
  -- and locals that have at least one pointer copy (`some _`) for the escape check.
  let mut pureCands : Array (LocalId × List LocalId) := #[]
  let mut ptrSrcs : Array (LocalId × List (Option LocalId)) := #[]
  for (d, ss) in srcs do
    let mut hasSome := false
    let mut allSome := true
    let mut ys : List LocalId := []
    for s in ss do
      match s with
      | some y => hasSome := true; ys := y :: ys
      | none => allSome := false
    if hasSome then
      ptrSrcs := ptrSrcs.push (d, ss)
      if allSome && !roots.contains d then
        pureCands := pureCands.push (d, ys)
  -- a local points into buffer `g` when every write copies a pointer into `g` (to a fixed
  -- point: copies of copies)
  let mut changed := true
  while changed do
    changed := false
    for (d, ys) in pureCands do
      if roots.contains d then continue
      match ys with
      | y0 :: rest =>
        if let some g := roots.get? y0 then
          if rest.all (fun y => roots.get? y == some g) then
            roots := roots.insert d g
            changed := true
      | [] => pure ()
  -- a local that mixes a pointer into `g` with anything else lets `g` escape
  for (d, ss) in ptrSrcs do
    let rs := ss.map fun | some y => roots.get? y | none => none
    let gs := rs.filterMap id
    if gs.isEmpty then continue
    if !(rs.all (· == rs.head!)) || (roots.get? d).isNone || allocaSet.contains d then
      for g in gs do esc := esc.insert g
      if let some g := roots.get? d then esc := esc.insert g
  -- uses outside address bases
  let rootOf (o : Operand) : Option LocalId := match o with
    | .local x => roots.get? x
    | _ => none
  for i in insts do
    let bad : List Operand := match i with
      | .bin _ _ _ a b => [a, b]
      | .not _ _ a | .zext _ _ _ a | .trunc _ _ _ a | .sext _ _ _ a => [a]
      | .mov d s => if roots.contains d then [] else [s]
      | .select _ _ c a b => [c, a, b]
      | .addr d a => (if roots.contains d then [] else [a.base]) ++ a.index.toList
      | .load _ _ a | .vload _ _ _ a | .memset a .. => a.index.toList
      | .store _ a v | .vstore _ _ a v => v :: a.index.toList
      | .memcpy a b _ => a.index.toList ++ b.index.toList
      | .copyBytes a b n => n :: a.index.toList ++ b.index.toList
      | .fillBytes a b n => b :: n :: a.index.toList
      | .halloc _ n _ => [n]
      | .hfree p | .arenaExit p => [p]
      | .hrealloc _ p n => n :: p.toList
      -- an argument of a direct call whose callee keeps no pointer to that parameter is
      -- the buffer lent for the call (`callRegions`): not an escape
      | .call .direct _ g vs => match kept.get? g with
        | some km => (vs.zipIdx.filter fun (_, k) => km.testBit k).map (·.1)
        | none => vs
      | .call _ _ _ vs | .ret vs | .prim _ _ vs => vs
      | .par _ c n => [c, n]
      | .ite c .. | .brIf c _ | .assume c _ | .switch c .. => [c]
      | _ => []
    for o in bad do
      if let some g := rootOf o then esc := esc.insert g
  let regs : Std.HashSet LocalId := allocas.foldl (fun s g => if esc.contains g then s else s.insert g) {}
  let live : Std.HashMap LocalId LocalId := roots.fold (fun m x g => if esc.contains g then m else m.insert x g) {}
  return (regs, live)

/-! ## Inlining

The inliners (`Optimize.inlineAlways`, `Optimize.inlineBody`) report which calls they
inlined: for each, its index among the direct calls in the order they visit them (a call's
inlined body right after the call), the base its callee's locals were renamed by and the
first of the trap sites given to the copy. The validator expands those calls in the input
itself, by the meaning of a call: the callee's body over fresh locals (`base + id`), its
parameters bound to the arguments, each `ret` a copy of the results followed by a branch to
the end of the copy. The expanded input is then compared with the output like any other: a
wrong inlining (a wrong callee, argument, renaming or return) makes the two differ. Stack
buffers stay where the callee allocates them; the inliner moves them to the prologue and
zero-fills them in place, which the regions model as the same state. -/

/-- One inlined call: visit index, renaming base, first trap site of the copy. -/
abbrev InlinedCall := Nat × Nat × Nat

structure Replay where
  visits : Nat := 0
  todo   : List InlinedCall
  locals : Array Local := #[]
  /-- Call results the copies assign more than once: slots. -/
  slots  : List LocalId := []
  /-- The copies' stack buffers, moved to the prologue. -/
  hoisted : Array Inst := #[]
  /-- Local ids already in use by the caller or earlier inlined copies. -/
  usedLocals : Std.HashSet LocalId := {}
  /-- Block/loop labels already in use by the caller or earlier inlined copies. -/
  usedLabels : Std.HashSet String := {}

private structure ReplayFast where
  visits : Nat := 0
  todo   : List InlinedCall
  locals : Array Local := #[]
  slots  : Std.HashSet LocalId := {}
  hoisted : Array Inst := #[]
  usedLocals : Std.HashSet LocalId := {}
  usedLabels : Std.HashSet String := {}
  calleeCache : Std.HashMap String (List LocalId × List String × List Nat) := {}

mutual
def renameCopyI (base : Nat) (pfx : String) (exit : String) (ds : List LocalId) : Inst → List Inst
  | .bin d k w a b =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.bin (base + d) k w (op a) (op b)]
  | .not d w a =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.not (base + d) w (op a)]
  | .zext d a b x =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.zext (base + d) a b (op x)]
  | .trunc d a b x =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.trunc (base + d) a b (op x)]
  | .sext d a b x =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.sext (base + d) a b (op x)]
  | .select d ty c a b =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.select (base + d) ty (op c) (op a) (op b)]
  | .mov d x =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.mov (base + d) (op x)]
  | .alloca d n a => [.alloca (base + d) n a]
  | .dataAddr d g => [.dataAddr (base + d) g]
  | .addr d a =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    let ad : Addr → Addr := fun a => { a with base := op a.base, index := a.index.map op }
    [.addr (base + d) (ad a)]
  | .load d w a =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    let ad : Addr → Addr := fun a => { a with base := op a.base, index := a.index.map op }
    [.load (base + d) w (ad a)]
  | .store w a x =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    let ad : Addr → Addr := fun a => { a with base := op a.base, index := a.index.map op }
    [.store w (ad a) (op x)]
  | .memcpy a b n =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    let ad : Addr → Addr := fun a => { a with base := op a.base, index := a.index.map op }
    [.memcpy (ad a) (ad b) n]
  | .memset a b n =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    let ad : Addr → Addr := fun a => { a with base := op a.base, index := a.index.map op }
    [.memset (ad a) b n]
  | .prim ds' p vs =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.prim (ds'.map (base + ·)) p (vs.map op)]
  | .vload d l n a =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    let ad : Addr → Addr := fun a => { a with base := op a.base, index := a.index.map op }
    [.vload (base + d) l n (ad a)]
  | .vstore l n a x =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    let ad : Addr → Addr := fun a => { a with base := op a.base, index := a.index.map op }
    [.vstore l n (ad a) (op x)]
  | .assume c o =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.assume (op c) o]
  | .par g c n =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.par g (op c) (op n)]
  | .copyBytes a b n =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    let ad : Addr → Addr := fun a => { a with base := op a.base, index := a.index.map op }
    [.copyBytes (ad a) (ad b) (op n)]
  | .fillBytes a b n =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    let ad : Addr → Addr := fun a => { a with base := op a.base, index := a.index.map op }
    [.fillBytes (ad a) (op b) (op n)]
  | .halloc d n a =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.halloc (base + d) (op n) a]
  | .hfree p =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.hfree (op p)]
  | .hrealloc d p n =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.hrealloc (base + d) (p.map op) (op n)]
  | .arenaEnter d => [.arenaEnter (base + d)]
  | .arenaExit q =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.arenaExit (op q)]
  | .call k ds' g vs =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.call k (ds'.map (base + ·)) g (vs.map op)]
  | .block l b => [.block s!"{pfx}_{base}_{l}" (renameCopy base pfx exit ds b)]
  | .loop l b => [.loop s!"{pfx}_{base}_{l}" (renameCopy base pfx exit ds b)]
  | .ite c t e =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.ite (op c) (renameCopy base pfx exit ds t) (renameCopy base pfx exit ds e)]
  | .switch c w as d =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.switch (op c) w (renameCopyA base pfx exit ds as) (renameCopy base pfx exit ds d)]
  | .br l => [.br s!"{pfx}_{base}_{l}"]
  | .brIf c l =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    [.brIf (op c) s!"{pfx}_{base}_{l}"]
  | .ret vs =>
    let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
    (ds.zip vs).map (fun (d, x) => Inst.mov d (op x)) ++ [.br exit]
  | .trap k n => [.trap k n]

def renameCopy (base : Nat) (pfx : String) (exit : String) (ds : List LocalId) :
    List Inst → List Inst
  | [] => []
  | i :: rest => renameCopyI base pfx exit ds i ++ renameCopy base pfx exit ds rest

def renameCopyA (base : Nat) (pfx : String) (exit : String) (ds : List LocalId) :
    List (List Nat × List Inst) → List (List Nat × List Inst)
  | [] => []
  | (k, b) :: rest => (k, renameCopy base pfx exit ds b) :: renameCopyA base pfx exit ds rest
end

mutual
/-- Replace each `alloca` of a copy by a zero fill of the same bytes, the `alloca` itself
moving to the caller's prologue. -/
def hoistI : Inst → StateT Replay (Except String) (List Inst)
  | .alloca d n a => do
    modify fun s => { s with hoisted := s.hoisted.push (.alloca d n a) }
    return if n > 0 then [.memset { base := .local d } 0 n] else []
  | .block l b => return [.block l (← hoist b)]
  | .loop l b => return [.loop l (← hoist b)]
  | .ite c t e => do
    let t ← hoist t
    let e ← hoist e
    return [.ite c t e]
  | .switch c w as d => do
    let as ← hoistA as
    let d ← hoist d
    return [.switch c w as d]
  | i => return [i]

def hoist : List Inst → StateT Replay (Except String) (List Inst)
  | [] => return []
  | i :: rest => do
    let h ← hoistI i
    let t ← hoist rest
    return h ++ t

def hoistA : List (List Nat × List Inst) → StateT Replay (Except String) (List (List Nat × List Inst))
  | [] => return []
  | (k, b) :: rest => do
    let b ← hoist b
    let rest ← hoistA rest
    return (k, b) :: rest
end

/-- All local ids of function `f` (declared locals, parameters, reads and writes in its body). -/
def funcLocalIds (f : Func) : List LocalId :=
  dedup (f.locals.map (·.id) ++ f.params ++ writesOf f.body ++ readsOf f.body)

mutual
/-- Total trap-site id collector for `replayI`. -/
def siteIdsVI : Inst → List Nat
  | .trap _ k => [k]
  | .block _ b | .loop _ b => siteIdsV b
  | .ite _ t e => siteIdsV t ++ siteIdsV e
  | .switch _ _ as d => siteIdsVA as ++ siteIdsV d
  | _ => []

def siteIdsV : List Inst → List Nat
  | [] => []
  | i :: rest => siteIdsVI i ++ siteIdsV rest

def siteIdsVA : List (List Nat × List Inst) → List Nat
  | [] => []
  | (_, b) :: rest => siteIdsV b ++ siteIdsVA rest
end

mutual
private def siteIdsVIAcc : Inst → Array Nat → Array Nat
  | .trap _ k, acc => acc.push k
  | .block _ b, acc | .loop _ b, acc => siteIdsVAcc b acc
  | .ite _ t e, acc => siteIdsVAcc e (siteIdsVAcc t acc)
  | .switch _ _ as d, acc => siteIdsVAcc d (siteIdsVAAcc as acc)
  | _, acc => acc

private def siteIdsVAcc : List Inst → Array Nat → Array Nat
  | [], acc => acc
  | i :: rest, acc => siteIdsVAcc rest (siteIdsVIAcc i acc)

private def siteIdsVAAcc : List (List Nat × List Inst) → Array Nat → Array Nat
  | [], acc => acc
  | (_, b) :: rest, acc => siteIdsVAAcc rest (siteIdsVAcc b acc)
end

private def siteIdsVFast (xs : List Inst) : List Nat := (siteIdsVAcc xs #[]).toList

/-- Single-pass fused `renameCopy` + `mapSitesV` + optional `hoist`, accumulating into `Array Inst`. -/
private partial def copyBodyFast (base : Nat) (pfx exit : String) (ds : List LocalId)
    (siteTbl : Std.HashMap Nat Nat) (doHoist : Bool) (xs : List Inst)
    (hoisted : Array Inst) : List Inst × Array Inst := Id.run do
  let op : Operand → Operand := fun | .local n => .local (base + n) | o => o
  let ad : Addr → Addr := fun a => { a with base := op a.base, index := a.index.map op }
  let mut out : Array Inst := Array.mkEmpty xs.length
  let mut ho := hoisted
  for i in xs do
    match i with
    | .bin d k w a b => out := out.push (.bin (base + d) k w (op a) (op b))
    | .not d w a => out := out.push (.not (base + d) w (op a))
    | .zext d a b x => out := out.push (.zext (base + d) a b (op x))
    | .trunc d a b x => out := out.push (.trunc (base + d) a b (op x))
    | .sext d a b x => out := out.push (.sext (base + d) a b (op x))
    | .select d ty c a b => out := out.push (.select (base + d) ty (op c) (op a) (op b))
    | .mov d x => out := out.push (.mov (base + d) (op x))
    | .alloca d n a =>
      let nd := base + d
      if doHoist then
        ho := ho.push (.alloca nd n a)
        if n > 0 then out := out.push (.memset { base := .local nd } 0 n)
      else
        out := out.push (.alloca nd n a)
    | .dataAddr d g => out := out.push (.dataAddr (base + d) g)
    | .addr d a => out := out.push (.addr (base + d) (ad a))
    | .load d w a => out := out.push (.load (base + d) w (ad a))
    | .store w a x => out := out.push (.store w (ad a) (op x))
    | .memcpy a b n => out := out.push (.memcpy (ad a) (ad b) n)
    | .memset a b n => out := out.push (.memset (ad a) b n)
    | .prim ds' p vs => out := out.push (.prim (ds'.map (base + ·)) p (vs.map op))
    | .vload d l n a => out := out.push (.vload (base + d) l n (ad a))
    | .vstore l n a x => out := out.push (.vstore l n (ad a) (op x))
    | .assume c o => out := out.push (.assume (op c) o)
    | .par g c n => out := out.push (.par g (op c) (op n))
    | .copyBytes a b n => out := out.push (.copyBytes (ad a) (ad b) (op n))
    | .fillBytes a b n => out := out.push (.fillBytes (ad a) (op b) (op n))
    | .halloc d n a => out := out.push (.halloc (base + d) (op n) a)
    | .hfree p => out := out.push (.hfree (op p))
    | .hrealloc d p n => out := out.push (.hrealloc (base + d) (p.map op) (op n))
    | .arenaEnter d => out := out.push (.arenaEnter (base + d))
    | .arenaExit q => out := out.push (.arenaExit (op q))
    | .call k ds' g vs => out := out.push (.call k (ds'.map (base + ·)) g (vs.map op))
    | .block l b =>
      let (b', ho') := copyBodyFast base pfx exit ds siteTbl doHoist b ho
      ho := ho'
      out := out.push (.block s!"{pfx}_{base}_{l}" b')
    | .loop l b =>
      let (b', ho') := copyBodyFast base pfx exit ds siteTbl doHoist b ho
      ho := ho'
      out := out.push (.loop s!"{pfx}_{base}_{l}" b')
    | .ite c t e =>
      let (t', ho1) := copyBodyFast base pfx exit ds siteTbl doHoist t ho
      let (e', ho2) := copyBodyFast base pfx exit ds siteTbl doHoist e ho1
      ho := ho2
      out := out.push (.ite (op c) t' e')
    | .switch c w as d =>
      let mut arms : Array (List Nat × List Inst) := Array.mkEmpty as.length
      for (ks, b) in as do
        let (b', ho') := copyBodyFast base pfx exit ds siteTbl doHoist b ho
        ho := ho'
        arms := arms.push (ks, b')
      let (d', ho') := copyBodyFast base pfx exit ds siteTbl doHoist d ho
      ho := ho'
      out := out.push (.switch (op c) w arms.toList d')
    | .br l => out := out.push (.br s!"{pfx}_{base}_{l}")
    | .brIf c l => out := out.push (.brIf (op c) s!"{pfx}_{base}_{l}")
    | .ret vs =>
      for (d, x) in ds.zip vs do out := out.push (.mov d (op x))
      out := out.push (.br exit)
    | .trap k n => out := out.push (.trap k (siteTbl.getD n n))
  return (out.toList, ho)

mutual
/-- Total trap-site renumberer for `replayI`. -/
def mapSitesVI (f : Nat → Nat) : Inst → Inst
  | .trap r k => .trap r (f k)
  | .block l b => .block l (mapSitesV f b)
  | .loop l b => .loop l (mapSitesV f b)
  | .ite c t e => .ite c (mapSitesV f t) (mapSitesV f e)
  | .switch c w as d => .switch c w (mapSitesVA f as) (mapSitesV f d)
  | i => i

def mapSitesV (f : Nat → Nat) : List Inst → List Inst
  | [] => []
  | i :: rest => mapSitesVI f i :: mapSitesV f rest

def mapSitesVA (f : Nat → Nat) : List (List Nat × List Inst) → List (List Nat × List Inst)
  | [] => []
  | (k, b) :: rest => (k, mapSitesV f b) :: mapSitesVA f rest
end

mutual
/-- Expand the calls the log names, visiting calls in the inliner's order.
`fuel` bounds the nesting depth of inlined calls. -/
def replayI (fuel : Nat) (m : Module) (pfx : String) : Inst → StateT Replay (Except String) (List Inst)
  | .call .direct ds name args => do
    let st ← get
    let visit := st.visits
    set { st with visits := visit + 1 }
    match st.todo with
    | (v, base, siteBase) :: rest =>
      if v == visit then
        let some f := m.findFunc? name | throw s!"the inliner names a call of {name}, not in the module"
        unless f.params.length == args.length do throw s!"inlined call of {name}: arity"
        unless f.results.length == ds.length do throw s!"inlined call of {name}: result arity"
        unless dedup f.params == f.params do throw s!"inlined call of {name}: duplicate parameter"
        let exit := s!"{pfx}_{base}_exit"
        let calleeIds := funcLocalIds f
        let mut ul := st.usedLocals
        for id in calleeIds do
          let nid := base + id
          if ul.contains nid then throw s!"inlined call of {name}: local {nid} collides"
          ul := ul.insert nid
        let calleeLabs := labelsOf f.body
        let mut ub := st.usedLabels
        if ub.contains exit then throw s!"inlined call of {name}: label {exit} collides"
        ub := ub.insert exit
        for lb in calleeLabs do
          let nlb := s!"{pfx}_{base}_{lb}"
          if nlb == exit || ub.contains nlb then throw s!"inlined call of {name}: label {nlb} collides"
          ub := ub.insert nlb
        let body := renameCopy base pfx exit ds f.body
        let ids := (siteIdsV body).eraseDups
        let tbl : Std.HashMap Nat Nat := ids.zipIdx.foldl (fun t (k, j) => t.insert k (siteBase + j)) {}
        let body := mapSitesV (fun k => tbl.getD k k) body
        let fresh := (f.locals.map fun l => Local.mk (base + l.id) l.name l.ty l.mutable l.hint).toArray
        modify fun s => { s with todo := rest, slots := s.slots ++ ds, locals := s.locals ++ fresh,
                                 usedLocals := ul, usedLabels := ub }
        let init := (f.params.zip args).map fun (p, a) => Inst.mov (base + p) a
        -- `inline fun` copies: each stack buffer becomes one buffer of the caller, zeroed
        -- where the callee allocated it
        let body ← if pfx == "inl" then hoist body else pure body
        let body ← match fuel with
          | 0 => throw s!"inlined call of {name}: replay depth exhausted"
          | fuel' + 1 => replayL fuel' m pfx body
        return init ++ [.block exit body]
      else return [.call .direct ds name args]
    | [] => return [.call .direct ds name args]
  | .block l b => return [.block l (← replayL fuel m pfx b)]
  | .loop l b => return [.loop l (← replayL fuel m pfx b)]
  | .ite c t e => do
    let t ← replayL fuel m pfx t
    let e ← replayL fuel m pfx e
    return [.ite c t e]
  | .switch c w as d => do
    let as ← replayA fuel m pfx as
    let d ← replayL fuel m pfx d
    return [.switch c w as d]
  | i => return [i]
termination_by i => (fuel, sizeOf i)

def replayL (fuel : Nat) (m : Module) (pfx : String) : List Inst → StateT Replay (Except String) (List Inst)
  | [] => return []
  | i :: rest => do
    let h ← replayI fuel m pfx i
    let t ← replayL fuel m pfx rest
    return h ++ t
termination_by xs => (fuel, sizeOf xs)

def replayA (fuel : Nat) (m : Module) (pfx : String) :
    List (List Nat × List Inst) → StateT Replay (Except String) (List (List Nat × List Inst))
  | [] => return []
  | (k, b) :: rest => do
    let b ← replayL fuel m pfx b
    let rest ← replayA fuel m pfx rest
    return (k, b) :: rest
termination_by as => (fuel, sizeOf as)
end

/-- Expand the calls the log names, visiting calls in the inliner's order. -/
def replay (m : Module) (pfx : String) (xs : List Inst) :
    StateT Replay (Except String) (List Inst) := do
  let st ← get
  replayL st.todo.length m pfx xs

/-- Tail-recursive, cached inlining replay over `xs`. -/
private partial def replayFast (fuel : Nat) (fm : Std.HashMap String Func) (pfx : String)
    (xs : List Inst) : StateT ReplayFast (Except String) (List Inst) := do
  if (← get).todo.isEmpty then return xs
  let mut out : Array Inst := Array.mkEmpty xs.length
  for i in xs do
    match i with
    | .call .direct ds name args =>
      let st ← get
      let visit := st.visits
      set { st with visits := visit + 1 }
      match st.todo with
      | (v, base, siteBase) :: rest =>
        if v == visit then
          let some f := fm.get? name | throw s!"the inliner names a call of {name}, not in the module"
          unless f.params.length == args.length do throw s!"inlined call of {name}: arity"
          unless f.results.length == ds.length do throw s!"inlined call of {name}: result arity"
          unless dedup f.params == f.params do throw s!"inlined call of {name}: duplicate parameter"
          let exit := s!"{pfx}_{base}_exit"
          let (calleeIds, calleeLabs, calleeSites, cc') := match st.calleeCache.get? name with
            | some info => (info.1, info.2.1, info.2.2, st.calleeCache)
            | none =>
              let cids := funcLocalIds f
              let clabs := labelsOf f.body
              let csites := dedup (siteIdsVFast f.body)
              (cids, clabs, csites, st.calleeCache.insert name (cids, clabs, csites))
          let mut ul := st.usedLocals
          for id in calleeIds do
            let nid := base + id
            if ul.contains nid then throw s!"inlined call of {name}: local {nid} collides"
            ul := ul.insert nid
          let mut ub := st.usedLabels
          if ub.contains exit then throw s!"inlined call of {name}: label {exit} collides"
          ub := ub.insert exit
          for lb in calleeLabs do
            let nlb := s!"{pfx}_{base}_{lb}"
            if nlb == exit || ub.contains nlb then throw s!"inlined call of {name}: label {nlb} collides"
            ub := ub.insert nlb
          let tbl : Std.HashMap Nat Nat :=
            calleeSites.zipIdx.foldl (fun t (k, j) => t.insert k (siteBase + j)) {}
          let (body, hoisted') := copyBodyFast base pfx exit ds tbl (pfx == "inl") f.body st.hoisted
          let mut locals' := st.locals
          for l in f.locals do
            locals' := locals'.push (Local.mk (base + l.id) l.name l.ty l.mutable l.hint)
          let slots' := ds.foldl (fun s d => s.insert d) st.slots
          set { st with visits := visit + 1, todo := rest, slots := slots', locals := locals',
                        hoisted := hoisted', usedLocals := ul, usedLabels := ub, calleeCache := cc' }
          let body ← match fuel with
            | 0 => throw s!"inlined call of {name}: replay depth exhausted"
            | fuel' + 1 => replayFast fuel' fm pfx body
          for (p, a) in f.params.zip args do
            out := out.push (.mov (base + p) a)
          out := out.push (.block exit body)
        else
          out := out.push (.call .direct ds name args)
      | [] => out := out.push (.call .direct ds name args)
    | .block l b => out := out.push (.block l (← replayFast fuel fm pfx b))
    | .loop l b => out := out.push (.loop l (← replayFast fuel fm pfx b))
    | .ite c t e =>
      let t ← replayFast fuel fm pfx t
      let e ← replayFast fuel fm pfx e
      out := out.push (.ite c t e)
    | .switch c w as d =>
      let mut arms : Array (List Nat × List Inst) := Array.mkEmpty as.length
      for (k, b) in as do
        arms := arms.push (k, ← replayFast fuel fm pfx b)
      let d ← replayFast fuel fm pfx d
      out := out.push (.switch c w arms.toList d)
    | i => out := out.push i
  return out.toList

/-- The input with the inlined calls expanded: first those of `inlineAlways` (`inl_`), then
those of `inlineBody` (`opt_inline_`) over the result. -/
def expandInlined (m : Module) (f : Func) (always body : List InlinedCall) : Except String Func := do
  let mut f := f
  for (pfx, log) in [("inl", always), ("opt_inline", body)] do
    if log.isEmpty then continue
    let ul := (funcLocalIds f).foldl (fun s x => s.insert x) {}
    let ub := (labelsOf f.body).foldl (fun s l => s.insert l) {}
    let (b, st) ← (replay m pfx f.body).run { todo := log, usedLocals := ul, usedLabels := ub }
    unless st.todo.isEmpty do throw s!"the inliner names {st.todo.length} calls the input does not have"
    let locals := (f.locals ++ st.locals.toList).map fun l =>
      if st.slots.contains l.id then { l with mutable := true } else l
    f := { f with body := st.hoisted.toList ++ b, locals }
  return f

/-- Fast cached equivalent of `expandInlined` (indexed callee lookup, per-callee local/label/site
cache, single-pass fused copy/remap/hoist, O(1) slot set). -/
def expandInlinedFast (m : Module) (f : Func) (always body : List InlinedCall) : Except String Func := do
  if always.isEmpty && body.isEmpty then return f
  let fm : Std.HashMap String Func :=
    m.funcs.foldl (fun mp fn => if mp.contains fn.name then mp else mp.insert fn.name fn) {}
  let mut f := f
  let mut cc : Std.HashMap String (List LocalId × List String × List Nat) := {}
  for (pfx, log) in [("inl", always), ("opt_inline", body)] do
    if log.isEmpty then continue
    let ul := (funcLocalIds f).foldl (fun s x => s.insert x) {}
    let ub := (labelsOf f.body).foldl (fun s l => s.insert l) {}
    let (b, st) ← (replayFast log.length fm pfx f.body).run
      { todo := log, usedLocals := ul, usedLabels := ub, calleeCache := cc }
    cc := st.calleeCache
    unless st.todo.isEmpty do throw s!"the inliner names {st.todo.length} calls the input does not have"
    let locals := (f.locals ++ st.locals.toList).map fun l =>
      if st.slots.contains l.id then { l with mutable := true } else l
    f := { f with body := st.hoisted.toList ++ b, locals }
  return f

/-- What the optimizer hands the validator besides the two functions. -/
structure Hints where
  /-- `promote`'s certificate: output local ↦ (buffer, offset, width). -/
  cert : List (LocalId × LocalId × Nat × W) := []
  /-- Trap sites the linear engine removed (each by a checked certificate). -/
  linSites : List Nat := []
  /-- The module the input's callees come from, and the inliners' logs: the input is then
  the function before inlining. -/
  module : Option Module := none
  inlAlways : List InlinedCall := []
  inlBody : List InlinedCall := []
  /-- The parameters each function of the module may keep a pointer to (`keptParams`,
  computed by the validator): a stack buffer handed to a callee that keeps none is still a
  region. Empty: every call keeps its arguments (as before `shadowCert`). -/
  kept : Std.HashMap String Nat := {}
  /-- The parameters each function may write through (`ParamUse.written`). Empty: every
  call may write the buffers it is given. -/
  written : Std.HashMap String Nat := {}
  /-- The locals of `cert` that are field shadows, and for each loop (by label) the shadows
  that hold their cell's value at its head (`Cfg.shadows`, `Cfg.heads`). -/
  shadows : List LocalId := []
  shadowHeads : List (String × LocalId) := []
  deriving Inhabited

/-- What an accepting run of the validator reports. -/
structure Checked where
  steps  : Nat
  /-- `St.linear` at the end. -/
  linear : Std.HashMap Nat Bool := {}
  deriving Inhabited

/-- Does `g` refine `f`? `.ok r`: yes, after `r.steps` steps, if the guards the linear engine
removed never fire (`r.linear`: which of them were shown again); `.error why`: not shown. -/
def checkFunc (f g : Func) (h : Hints := {}) : Except String Checked := do
  let f ← match h.module with
    | some m => expandInlinedFast m f h.inlAlways h.inlBody
    | none => pure f
  unless f.params == g.params && f.results == g.results do throw "signatures differ"
  let tyOf (f : Func) : Std.HashMap LocalId VTy :=
    f.locals.foldl (fun m l => if m.contains l.id then m else m.insert l.id l.ty) {}
  -- the arguments are values of the parameters' types on both sides
  unless f.params.all (fun p => decide ((tyOf f).get? p = (tyOf g).get? p)) do
    throw "parameter types differ"
  let mutOf (f : Func) : Std.HashSet LocalId :=
    f.locals.foldl (fun s l => if l.mutable then s.insert l.id else s) {}
  let (rIn, oIn) := regionScan f h.kept
  let (rOut, oOut) := regionScan g h.kept
  let cfg : Cfg := {
    ty := #[tyOf f, tyOf g], mut_ := #[mutOf f, mutOf g], regions := #[rIn, rOut],
    roots := #[oIn, oOut],
    outReads := (readsOf g.body).foldl (fun s x => s.insert x) {},
    cert := h.cert.foldl (fun m (x, gg, o, w) => m.insert x (gg, o, w)) {},
    linSites := h.linSites.foldl (fun s k => s.insert k) {}, kept := h.kept, written := h.written,
    shadows := h.shadows.foldl (fun s x => s.insert x) {},
    heads := h.shadowHeads.foldl (fun m (l, x) => m.insert l ((m.getD l {}).insert x)) {} }
  let act : M Unit := do
    let world ← mk (.op "world" [] []) anyRng
    let mut a : Side := { world }
    let mut k := 0
    for p in f.params do
      let t ← mk (.sym k (bitsOfTy (cfg.ty[0]!.get? p))) (rngOfTy (cfg.ty[0]!.get? p))
      a := bind a p t
      k := k + 1
    match ← walk (cfg.budget + 1) f.body g.body a a with
    | some (ea, eb) =>
      unless f.results.isEmpty do throw "falls off the end of a function with results"
      unless ea.world == eb.world do throw "memory differs at the end"
    | none => pure ()
  match ((act.run cfg).run).run {} with
  | (.ok _, st) => return { steps := st.steps, linear := st.linear }
  | (.error e, st) => throw (e ++ String.join (st.trail.toList.map ("\n    after " ++ ·)))

/-- The validator's verdict on one function: `ok` (the output refines the input, given that the
guards of `linAssumed` never fire), or the reason it could not show it. -/
structure Verdict where
  func  : String
  /-- The passes after inlining were validated. -/
  ok    : Bool
  /-- Why not; for an accepted function, what the verdict rests on besides the validator
  (`linearNote`), if anything. -/
  why   : String := ""
  /-- Inlining was validated too (the input is the function before inlining). -/
  inlining : Bool := false
  /-- Why inlining was not validated, if it was attempted. -/
  inlWhy : String := ""
  steps : Nat := 0
  /-- The input and output, kept for diagnostics (`--tv=log`). -/
  pair  : Option (Func × Func) := none
  /-- `SwitchFold` changed the function before the validator's input was taken: that rewrite
  is tested, not validated. -/
  switchFold : Bool := false
  /-- The guards the linear engine removed that the validator showed again from its own terms
  (`Recheck`), and those it did not: for these it relies on the engine's walk over the program. -/
  linRechecked : List Nat := []
  linAssumed   : List Nat := []
  deriving Inhabited

/-- `Verdict.why` of an accepted function with removals the validator did not show again. -/
def linearNote (rechecked assumed : List Nat) : String :=
  if assumed.isEmpty then "" else
    s!"assumed: {assumed.length} of {assumed.length + rechecked.length} linear removals rest on \
      the linear engine's walk (certificate checked, premises not re-derived)"

/-- The verdict on `g`, the optimizer's output, given `f0`, the function before inlining,
and `f`, the function after it. The passes after inlining are checked symbolically from
`f`. Inlining is checked by expanding the calls the inliners' logs name in `f0`
(`expandInlined`, the meaning of a call): it is validated when that gives `f` exactly. -/
def verdict (f0 f g : Func) (h : Hints := {}) (keep : Bool := false) : Verdict :=
  let (inlining, inlWhy) : Bool × String := match h.module with
    | some m => match expandInlinedFast m f0 h.inlAlways h.inlBody with
      | .ok e => if e.body == f.body && e.locals == f.locals then (true, "")
          else (false, "the expansion of the logged calls differs from the inliners' output")
      | .error e => (false, e)
    | none => (false, "no log")
  let h' := { h with module := none, inlAlways := [], inlBody := [] }
  match checkFunc f g h' with
  | .ok r =>
    let known (k : Nat) : Bool := r.linear.get? k == some true
    let (linRechecked, linAssumed) := h.linSites.eraseDups.partition known
    { func := f.name, ok := true, why := linearNote linRechecked linAssumed, inlining, inlWhy,
      steps := r.steps, linRechecked, linAssumed }
  | .error e => { func := f.name, ok := false, why := e, inlining, inlWhy,
                  pair := if keep then some (f, g) else none }

/-! ## Printing Flow (diagnostics) -/

def showOp : Operand → String
  | .local x => s!"%{x}"
  | .imm _ n => toString n

def showAddr (a : Addr) : String :=
  let ix := match a.index with
    | some i => s!" + {showOp i}*{a.scale}"
    | none => ""
  s!"[{showOp a.base}{ix} + {a.offset}]"

partial def showInsts (ind : String) (xs : List Inst) : List String := xs.flatMap fun i =>
  let o := showOp
  match i with
  | .bin d op w a b => [s!"{ind}%{d} = {op.mnemonic}.{w.bits} {o a}, {o b}"]
  | .not d w a => [s!"{ind}%{d} = not.{w.bits} {o a}"]
  | .zext d f t a => [s!"{ind}%{d} = zext.{f.bits}.{t.bits} {o a}"]
  | .trunc d f t a => [s!"{ind}%{d} = trunc.{f.bits}.{t.bits} {o a}"]
  | .sext d f t a => [s!"{ind}%{d} = sext.{f.bits}.{t.bits} {o a}"]
  | .select d _ c a b => [s!"{ind}%{d} = select {o c}, {o a}, {o b}"]
  | .mov d a => [s!"{ind}%{d} = {o a}"]
  | .alloca d n _ => [s!"{ind}%{d} = alloca {n}"]
  | .dataAddr d g => [s!"{ind}%{d} = data {g}"]
  | .addr d a => [s!"{ind}%{d} = addr {showAddr a}"]
  | .load d w a => [s!"{ind}%{d} = load.{w.bits} {showAddr a}"]
  | .store w a v => [s!"{ind}store.{w.bits} {showAddr a}, {o v}"]
  | .memcpy a b n => [s!"{ind}memcpy {showAddr a}, {showAddr b}, {n}"]
  | .memset a b n => [s!"{ind}memset {showAddr a}, {b}, {n}"]
  | .call _ ds n as => [s!"{ind}{ds.map (s!"%{·}")} = call {n}({as.map o})"]
  | .prim ds p as => [s!"{ind}{ds.map (s!"%{·}")} = prim {p.name}({as.map o})"]
  | .trap r k => [s!"{ind}trap {r} #{k}"]
  | .ret vs => [s!"{ind}ret {vs.map o}"]
  | .br l => [s!"{ind}br {l}"]
  | .brIf c l => [s!"{ind}brIf {o c} {l}"]
  | .assume c _ => [s!"{ind}assume {o c}"]
  | .block l b => s!"{ind}block {l}:" :: showInsts (ind ++ "  ") b
  | .loop l b => s!"{ind}loop {l}:" :: showInsts (ind ++ "  ") b
  | .ite c t e => s!"{ind}if {o c}:" :: showInsts (ind ++ "  ") t ++ [s!"{ind}else:"] ++
      showInsts (ind ++ "  ") e
  | .switch c w as d => s!"{ind}switch {o c} : {w}:" :: (as.flatMap fun (ks, b) =>
      s!"{ind}case {ks}:" :: showInsts (ind ++ "  ") b) ++ [s!"{ind}default:"] ++
      showInsts (ind ++ "  ") d
  | _ => [s!"{ind}{instName i}"]

/-! ### Switch arms: the list functions over arms, as `map`s and concatenations -/

theorem renameCopyA_eq (base : Nat) (pfx exit : String) (ds : List LocalId) :
    ∀ as : List (List Nat × List Inst),
    renameCopyA base pfx exit ds as = as.map fun a => (a.1, renameCopy base pfx exit ds a.2)
  | [] => by simp [renameCopyA]
  | (k, b) :: rest => by simp [renameCopyA, renameCopyA_eq base pfx exit ds rest]

theorem mapSitesVA_eq (f : Nat → Nat) :
    ∀ as : List (List Nat × List Inst), mapSitesVA f as = as.map fun a => (a.1, mapSitesV f a.2)
  | [] => by simp [mapSitesVA]
  | (k, b) :: rest => by simp [mapSitesVA, mapSitesVA_eq f rest]

theorem pick_reads {v : Nat} {as : List (List Nat × List Inst)} {d : List Inst} {x : LocalId}
    (h : x ∈ readsOf (Inst.pick v as d)) : x ∈ readsOfArms as ∨ x ∈ readsOf d :=
  Inst.pick_sub readsOf readsOfArms (fun _ _ _ => by simp [readsOfArms]) v d as h

theorem pick_writes {v : Nat} {as : List (List Nat × List Inst)} {d : List Inst} {x : LocalId}
    (h : x ∈ writesOf (Inst.pick v as d)) : x ∈ writesOfArms as ∨ x ∈ writesOf d :=
  Inst.pick_sub writesOf writesOfArms (fun _ _ _ => by simp [writesOfArms]) v d as h

theorem pick_labels {v : Nat} {as : List (List Nat × List Inst)} {d : List Inst} {x : String}
    (h : x ∈ labelsOf (Inst.pick v as d)) : x ∈ labelsOfArms as ∨ x ∈ labelsOf d :=
  Inst.pick_sub labelsOf labelsOfArms (fun _ _ _ => by simp [labelsOfArms]) v d as h

theorem renameCopy_pick (base : Nat) (pfx exit : String) (ds : List LocalId) (v : Nat)
    (as : List (List Nat × List Inst)) (d : List Inst) :
    Inst.pick v (renameCopyA base pfx exit ds as) (renameCopy base pfx exit ds d) =
      renameCopy base pfx exit ds (Inst.pick v as d) := by
  rw [renameCopyA_eq]; exact Inst.pick_map _ v as d

theorem mapSitesV_pick (f : Nat → Nat) (v : Nat) (as : List (List Nat × List Inst))
    (d : List Inst) :
    Inst.pick v (mapSitesVA f as) (mapSitesV f d) = mapSitesV f (Inst.pick v as d) := by
  rw [mapSitesVA_eq]; exact Inst.pick_map _ v as d

end Clever.Flow.Validate
