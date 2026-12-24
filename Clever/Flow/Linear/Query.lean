import Clever.Flow.Linear.Search
import Clever.Flow.Linear.Invariant
import Clever.Flow.Interp
import Std.Data.TreeMap

/-!
# Clever.Flow.Linear.Query — the linear fact engine (SPEC-v2 §1.2–1.5)

One forward walk over a function's Flow. The state at a program point is a **disjunction
of paths** (at most 8), each a list of facts that hold on that path, and a map from locals
to linear forms over atoms (`Lin`, shared by the paths). A write never invalidates a fact:
facts are about atoms, and a write gives the local a new form (§1.2's versions).

* Exact arithmetic (§1.3) maps the result to a linear form; an operation the engine cannot
  prove exact gives a fresh **term** atom, hash-consed on the operation and its operands'
  forms, so equal expressions are one atom (value numbering, P2). Loads and call results
  are fresh atoms. Atoms carry their range axiom. The axioms of a definition (`lshr`,
  `udiv`, `urem`, `and`, `or`, `mulhiU` by a constant, carries) are written over the
  operands' forms, and a form may be exact only on the current paths (`7 - p` under
  `p <= 7`). So they belong to the atom, and reach every query, only when every operand
  form lies in its range by the atom ranges alone; otherwise they are facts of the current
  paths (`setTerm`). Why the first case is sound: on a path that never computes the term,
  the atom is unconstrained except by these axioms, and for every value of in-range
  operands some value of the atom satisfies them (SPEC-v2 §1.3).
* Comparisons record their operands; a branch, a passed guard, a `brIf` or an `assume`
  adds the comparison (or its negation) to every path.
* An `ite` whose arms write slots is joined by splitting: each written slot gets a fresh
  join atom, equal to the arm's value on that arm's paths (§1.4). An arm that cannot fall
  through drops out. Past 8 paths the paths are weakened to the facts common to all of them
  (sound; later queries say *join* when they fail). Blocks join their exits the same way.
* A loop head gets a fresh atom per slot the body writes. Facts from before the loop stay
  (they are about atoms the loop cannot change); invariants come from the templates of
  §1.5, kept only if initiation and consecution are proven (Houdini, at most 4 rounds).
* A guard `ite c [trap] []` is removed when every path, with `c` added, is refuted by a
  checked certificate (§1.6).
* Any other branch is *decided* when a condition value is refuted the same way: the source
  tests a condition again that the facts at hand already settle (a loop condition that holds a
  range for the prover, a clamp the inlined helper repeats). The walk only marks it
  (`decidedMark`) and goes on in the arm that runs; the optimizer then puts that arm in the
  branch's place (`takeDecided`).

The walk over Flow's structure is tested, not proven (§1.11). Each fact rule is a lemma of
`Linear/Lemmas.lean`; each refutation is checked by the proven `Cert.check`.
-/

namespace Clever.Flow.Linear

/-- What an atom stands for; used to say why a check was kept (§1.9). -/
inductive AKind where
  | param (name : String)
  | load | call | wrap | nonlinear | opaque | phi | head | bool
  /-- A term with definition axioms (`lshr`, `udiv`, `urem`, `and`, `or`, `mulhiU` and
  carries by constants): linear facts relate it to its operands. -/
  | derived
  deriving BEq, Inhabited, Repr

/-- Taint bits: what a value depends on. -/
def tLoad : UInt8 := 1
def tCall : UInt8 := 2
def tNonlin : UInt8 := 4
def tWrap : UInt8 := 8
def tOpaque : UInt8 := 16

def AKind.taint : AKind → UInt8
  | .load => tLoad | .call => tCall | .nonlinear => tNonlin | .wrap => tWrap
  | .opaque => tOpaque | _ => 0

structure TermKey where
  op   : String
  w    : Nat
  args : List Lin
  deriving BEq, Hashable

/-- Is `l` the label of a measure probe (`Lower` names them `ghost$measure<k>`)? -/
def isMeasureProbe (l : String) : Bool := (l.splitOn "ghost$measure").length > 1

/-- A path of facts with a persistent atom → `(pos, fact)` index.
`facts` is newest-first (`head` has position `len - 1`); each `byAtom[x]` list is strictly
descending in `pos` (also newest-first), so branching copies in O(1) and slicing visits only
facts mentioning reachable atoms within `scanFacts`. -/
structure Path where
  facts  : List LFact := []
  len    : Nat := 0
  byAtom : Std.TreeMap Nat (List (Nat × LFact)) := {}
  deriving Inhabited

namespace Path

@[inline] def push (p : Path) (f : LFact) : Path :=
  let pos := p.len
  let byAtom := f.lin.terms.foldl (fun m (x, _) => m.insert x ((pos, f) :: m.getD x [])) p.byAtom
  { facts := f :: p.facts, len := pos + 1, byAtom }

/-- Prepend `fs` so `fs.head!` is the newest fact (same order as `fs ++ p.facts`). -/
def prepend (p : Path) (fs : List LFact) : Path :=
  if fs.isEmpty then p else fs.foldr (fun f acc => acc.push f) p

def ofList (fs : List LFact) : Path :=
  prepend {} fs

end Path

/-- A program point: a disjunction of paths (`[]`: unreachable) and the form of each local. -/
structure S where
  paths  : List Path := [{}]
  cur    : Std.HashMap LocalId Lin := {}
  /-- Some join on the way here dropped facts (more than 8 paths). -/
  joined : Bool := false
  deriving Inhabited

/-- Why a guard stayed (SPEC-v2 §1.9) and, for `missing`, a suggested `requires`. -/
structure Kept where
  why  : String
  hint : String := ""
  deriving Repr, Inhabited

/-- Boolean structure of a 1-bit atom (for splitting `&&`, `||` and `!` in branch,
loop and assumption conditions). -/
inductive BoolDef where
  | not (a : Lin)
  | and (a b : Lin)
  | or  (a b : Lin)
  deriving Repr, Inhabited

/-- An atom in a `CandKey`, named so that a later walk of the same code gives it the same
name although atoms are numbered anew. -/
inductive KeyAtom where
  /-- An atom by number (for one made before the outermost loop: walks keep those). -/
  | atom (x : Nat)
  /-- The value of slot `x` at the head of loop `l`. -/
  | head (l : String) (x : LocalId)
  /-- The `k`-th other atom of the fact. -/
  | other (k : Nat)
  deriving BEq, Hashable

/-- A candidate invariant of a loop, across the walks of that loop (`Env.failedInv`). -/
structure CandKey where
  label : String
  /-- The template: 0 for an entry fact (T1), else the slot and which bound of it (T2). -/
  tag   : Nat
  /-- The number of atoms at the loop, when `lin` names one that is only stable while that
  is the same; else 0. -/
  size  : Nat
  terms : List (KeyAtom × Int)
  const : Int
  deriving BEq, Hashable

/-- The block around a branch whose condition is known to be `truth`. No branch names it. -/
def decidedMark (truth : Bool) : String := if truth then "decided$1" else "decided$0"

def markDecided (known : Option Bool) (i : Inst) : List Inst := match known with
  | some truth => [.block (decidedMark truth) [i]]
  | none => [i]

structure Env where
  widths  : Array Nat := #[]
  kinds   : Array AKind := #[]
  taints  : Array UInt8 := #[]
  axioms  : Array (List LFact) := #[]
  terms   : Std.HashMap TermKey Nat := {}
  /-- Definition axioms added to paths (`addAxioms`): a slice takes them without counting
  them against its cap, as the atom's own axioms were. -/
  axFacts : Std.HashSet LFact := {}
  /-- `y ↦ xs`: the atoms `xs` whose definition axioms mention `y`. -/
  axUsers : Std.HashMap Nat (List Nat) := {}
  cmpOf   : Std.HashMap Nat (BinOp × Lin × Lin) := {}
  boolDef : Std.HashMap Nat BoolDef := {}
  pendAdd : Std.HashMap Nat (Lin × Lin) := {}
  exits   : Std.HashMap String (List S) := {}
  queries : Nat := 0
  budgetHit : Bool := false
  /-- Queries spent on branches: apart from `queries`, so that no check stays for them. -/
  branchQueries : Nat := 0
  /-- Conditions no fact decided. As for `failedInv`: a loop is walked again with fewer facts,
  so they are not tried again. Kept when a walk is undone. -/
  openConds : Std.HashSet LocalId := {}
  /-- Branches decided (`decidedMark`). -/
  decided : Nat := 0
  /-- Removed guards: site, reason, number of facts in the certificate. -/
  removed : Array (Nat × TrapReason × Nat) := #[]
  kept    : Std.HashMap Nat Kept := {}
  errors  : Array String := #[]
  trace   : Array String := #[]
  /-- Measure probes (SPEC-v2 §5.3), by block label: whether every query of the probe
  succeeded, and the largest certificate. -/
  probes  : Std.HashMap String (Bool × Nat) := {}
  /-- The loop head atoms: atom ↦ (loop label, slot). -/
  headAtoms : Std.HashMap Nat (String × LocalId) := {}
  /-- Candidate invariants that failed in an earlier walk of their loop. A loop is walked
  again only because an enclosing loop dropped candidates, so with fewer facts than before:
  what failed then is not tried again (`loopStep`). Kept when a walk is undone. -/
  failedInv : Std.HashSet CandKey := {}
  deriving Inhabited

structure Ctx where
  locals : Std.HashMap LocalId Local
  checkElisions : Bool := false
  maxQueries : Nat := 2000
  maxBranchQueries : Nat := 1000
  maxPaths : Nat := 8
  /-- Paths kept after a decided branch, else only their common facts. An open branch nearly
  always ends in a join that passes `maxPaths` and leaves one path; without this bound the paths
  of a decided one stayed, and made every later query dearer (lz4 took 16% more instructions). -/
  maxPathsDecided : Nat := 3
  sliceFacts : Nat := 96
  scanFacts : Nat := 1024
  /-- Inside a ghost block (a `requires` clause, SPEC-v2 §1.3): its guards passed in the
  checking wrapper, so they are only read, never removed or reported. -/
  ghost : Bool := false
  /-- A Houdini round that will be repeated (§1.5): only the facts matter, so guards are
  passed without a query. -/
  dry : Bool := false
  /-- Walk only the arm of a decided branch that runs (`runFunc`). -/
  prune : Bool := true
  /-- Sites whose queries are traced into `Env.trace` (debugging). -/
  traceSites : List Nat := []
  /-- Inside the measure probe with this label (SPEC-v2 §5.3). -/
  probe : Option String := none
  /-- Inside a loop: the number of atoms at the outermost one's head. Those below it keep
  their numbers in every walk of its body. -/
  loopBase : Option Nat := none

abbrev WM := ReaderT Ctx (StateM Env)

/-! ## Atoms -/

def newAtom (w : Nat) (k : AKind) (ax : Nat → List LFact := fun _ => []) (taint : UInt8 := 0) :
    WM Nat := do
  let e ← get
  let x := e.widths.size
  let axs := ax x
  let users := (axs.flatMap LFact.atoms).eraseDups.foldl (fun m y =>
    if y == x then m else m.insert y (x :: m.getD y [])) e.axUsers
  set { e with widths := e.widths.push w, kinds := e.kinds.push k,
               taints := e.taints.push (taint ||| k.taint), axioms := e.axioms.push axs,
               axUsers := users }
  pure x

def taintOf (l : Lin) : WM UInt8 := do
  let e ← get
  pure (l.terms.foldl (fun t (x, _) => t ||| (e.taints[x]?.getD 0)) 0)

/-- The atom for `op(args)` at width `w`: the same atom for the same operation on equal
forms (hash-consing). `op` must name everything the result depends on besides `w` and the
forms: a conversion names its source width, since equal forms may come from operands of
different widths. -/
def termAtom (op : String) (w : Nat) (args : List Lin) (k : AKind)
    (ax : Nat → List LFact := fun _ => []) : WM Nat := do
  let key : TermKey := { op, w, args }
  if let some x := (← get).terms.get? key then return x
  let t ← args.foldlM (fun t a => do pure (t ||| (← taintOf a))) 0
  let x ← newAtom w k ax t
  modify fun e => { e with terms := e.terms.insert key x }
  pure x

def widthOf (id : LocalId) : WM (Option Nat) := do
  match (((← read).locals.get? id).map (·.ty) : Option VTy) with
  | some (.bv w) => pure (some w.bits)
  | _ => pure none

def isSlot (id : LocalId) : WM Bool := do
  pure (((← read).locals.get? id).any fun l => l.mutable && l.ty matches .bv _)

def opLin (s : S) (o : Operand) : Option Lin := match o with
  | .imm _ n => some (Lin.ofInt n)
  | .local id => s.cur.get? id

/-- The form of operand `o`, or a fresh atom when the engine knows nothing about it. -/
def opLinOr (s : S) (o : Operand) (w : Nat) : WM Lin := do
  match opLin s o with
  | some l => pure l
  | none => pure (Lin.atom (← newAtom w .opaque))

/-- `2^w - 1`; literals for the widths of Flow, so that no bignum power is taken per call. -/
def maxOf (w : Nat) : Int := match w with
  | 64 => 18446744073709551615
  | 1 => 1 | 8 => 255 | 16 => 65535 | 32 => 4294967295
  | w => (2 ^ w : Nat) - 1

#guard [1, 8, 16, 32, 64, 128, 7, 0].all fun w => maxOf w == ((2 ^ w : Nat) : Int) - 1

def rangeAxioms (e : Env) (x : Nat) : List LFact :=
  [LFact.le (Lin.ofInt 0) (Lin.atom x), LFact.le (Lin.atom x) (Lin.ofInt (maxOf (e.widths[x]?.getD 64)))]

/-- Upper and lower bound of a form from the atoms' ranges alone. -/
def bounds (e : Env) (l : Lin) : Int × Int :=
  l.terms.foldl (fun (lo, hi) (x, c) =>
    let m := maxOf (e.widths[x]?.getD 64)
    if c > 0 then (lo, hi + c * m) else (lo + c * m, hi)) (l.const, l.const)

/-! ## Queries -/

/-- Incremental BFS state for `slice`, reused when raising `cap` from `sliceFacts / 3` to
`sliceFacts / 2` and `sliceFacts`. -/
private structure SliceState where
  atoms      : Std.HashSet Nat := {}
  /-- Atoms whose `axUsers` were not expanded yet because `axs.size ≥ cap` when added. -/
  unexpUsers : Array Nat := #[]
  taken      : Std.HashSet Nat := {}
  chosen     : Array LFact := #[]
  best       : Std.HashMap LinTerms Int := {}
  axs        : Array LFact := #[]
  pending    : Array Nat := #[]
  /-- Candidate facts skipped only because `chosen` or `axs` hit `cap`. -/
  deferred   : Array (Nat × LFact) := #[]
  rounds     : Nat := 0

/-- Advance an incremental slice up to `cap` facts using `p.byAtom` (nearest facts first). -/
private def sliceExpand (e : Env) (p : Path) (scanFacts : Nat) (cap : Nat) (st0 : SliceState)
    (resetRounds : Bool := false) : SliceState := Id.run do
  let minPos := if p.len > scanFacts then p.len - scanFacts else 0
  let mut atoms := st0.atoms
  let mut unexpUsers := st0.unexpUsers
  let mut taken := st0.taken
  let mut chosen := st0.chosen
  let mut best := st0.best
  let mut axs := st0.axs
  let mut pending := st0.pending
  let mut deferred := st0.deferred
  let mut rounds := if resetRounds then 0 else st0.rounds
  if axs.size < cap && !unexpUsers.isEmpty then
    for x in unexpUsers do
      for u in e.axUsers.getD x [] do
        unless atoms.contains u do pending := pending.push u
    unexpUsers := #[]
  let mut changed := true
  while changed && rounds < 6 do
    changed := false
    rounds := rounds + 1
    let mut newAtoms : Array Nat := #[]
    while !pending.isEmpty do
      let x := pending.back!
      pending := pending.pop
      if atoms.contains x then continue
      atoms := atoms.insert x
      newAtoms := newAtoms.push x
      for a in e.axioms[x]?.getD [] do
        axs := axs.push a
        for (y, _) in a.lin.terms do
          unless atoms.contains y do pending := pending.push y
      if axs.size < cap then
        for u in e.axUsers.getD x [] do
          unless atoms.contains u do pending := pending.push u
      else if !(e.axUsers.getD x []).isEmpty then
        unexpUsers := unexpUsers.push x
    let mut cands : Array (Nat × LFact) := deferred
    deferred := #[]
    let mut seenPos : Std.HashSet Nat := {}
    if !cands.isEmpty then
      for (pos, _) in cands do
        seenPos := seenPos.insert pos
    for x in newAtoms do
      for (pos, f) in p.byAtom.getD x [] do
        if pos < minPos then break
        if !taken.contains pos && !seenPos.contains pos then
          seenPos := seenPos.insert pos
          cands := cands.push (pos, f)
    if cands.size > 1 then
      cands := cands.qsort (fun a b => a.1 > b.1)
    let mut stopIdx := cands.size
    for h : i in [0:cands.size] do
      if chosen.size ≥ cap && axs.size ≥ cap then
        stopIdx := i
        break
      let (pos, f) := cands[i]
      if taken.contains pos then continue
      let ax := e.axFacts.contains f
      if (if ax then axs.size ≥ cap else chosen.size ≥ cap) then
        deferred := deferred.push (pos, f)
        continue
      taken := taken.insert pos
      let tk := f.lin.termsKey
      if let some k := best.get? tk then
        if k ≥ f.lin.const then continue
      best := best.insert tk f.lin.const
      if ax then axs := axs.push f else chosen := chosen.push f
      changed := true
      for (y, _) in f.lin.terms do
        unless atoms.contains y do pending := pending.push y
    if stopIdx < cands.size then
      for j in [stopIdx:cands.size] do
        deferred := deferred.push cands[j]!
    if !pending.isEmpty then changed := true
  return { atoms, unexpUsers, taken, chosen, best, axs, pending, deferred, rounds }

private def sliceInit (e : Env) (p : Path) (goal : List LFact) (scanFacts cap : Nat) : SliceState := Id.run do
  let mut pending : Array Nat := #[]
  for g in goal do
    for (x, _) in g.lin.terms do
      pending := pending.push x
  sliceExpand e p scanFacts cap { pending }

/-- Was nothing held back for the cap, neither facts nor axioms? A larger cap then gives the same
slice. -/
private def SliceState.whole (st : SliceState) : Bool := st.deferred.isEmpty && st.unexpUsers.isEmpty

/-- The slice as a query's facts. Without `upper`, the atoms of 64 bits come without `x ≤ 2^64 - 1`:
fewer facts refute less, and those rows are the only ones with constants past a machine word. -/
private def SliceState.toFacts (e : Env) (goal : List LFact) (st : SliceState) (upper : Bool := true) :
    Array LFact := Id.run do
  let mut out : Array LFact := Array.mkEmpty (goal.length + st.chosen.size + st.axs.size + st.atoms.size * 2)
  for g in goal do out := out.push g
  for f in st.chosen do out := out.push f
  for f in st.axs do out := out.push f
  for x in st.atoms do
    out := out.push (LFact.le (Lin.ofInt 0) (Lin.atom x))
    let w := e.widths[x]?.getD 64
    if upper || w < 64 then out := out.push (LFact.le (Lin.atom x) (Lin.ofInt (maxOf w)))
  return out

/-- The facts of `path` connected to the atoms of `goal` (nearest first, at most `cap`,
plus up to `cap` path definition axioms), the definition axioms of their atoms, and range
axioms; and how many path facts it took. -/
def slice (path : Path) (goal : List LFact) (cap : Nat) : WM (Array LFact × Nat) := do
  let ctx ← read
  let e ← get
  let st := sliceInit e path goal ctx.scanFacts cap
  pure (st.toFacts e goal, st.chosen.size)

/-- Is `hyps` (a slice) refuted? `some n`: by a checked certificate using `n` facts. -/
def refuteSlice (hyps : Array LFact) : WM (Option Nat) := do
  match refute hyps with
  | .inl (.ok r) => pure (r.map (·.2))
  | .inl (.error msg) =>
    modify fun e => { e with errors := e.errors.push msg }
    pure none
  | .inr budget =>
    if budget then modify fun e => { e with budgetHit := true }
    pure none

/-- The slice every query tries first. -/
def tinySlice (ctx : Ctx) : Nat := ctx.sliceFacts / 12

/-- Refute `goal` on path `p`; `st0` is its first slice (`tinySlice`). Most refutations need few
facts, so that one is tried first, without the ranges that need big numbers. It only comes
before the others and changes none of them: a slice depends on how it grew, and one grown from
the tiny slice can miss a proof that these find. -/
def refutePath (e : Env) (p : Path) (goal : List LFact) (st0 : SliceState) : WM (Option Nat) := do
  let ctx ← read
  if let some k ← refuteSlice (st0.toFacts e goal (upper := false)) then return some k
  -- nothing held back (facts or axioms): a larger slice has the same facts
  if st0.whole then return ← refuteSlice (st0.toFacts e goal)
  -- a small slice (Fourier–Motzkin stays small), grown if it was cut off and did not suffice
  let small := ctx.sliceFacts / 3
  let mut st := sliceInit e p goal ctx.scanFacts small
  if let some k ← refuteSlice (st.toFacts e goal) then return some k
  if st.chosen.size < small then return none
  for cap in [ctx.sliceFacts / 2, ctx.sliceFacts] do
    st := sliceExpand e p ctx.scanFacts cap st (resetRounds := true)
    if let some k ← refuteSlice (st.toFacts e goal) then return some k
    if st.chosen.size < cap then return none
  return none

/-- One query (§1.4): is `goal` contradictory on every path of `s`? An exactness query
(`exact`) whose slices hold no path fact is not run: the ranges were already tried, and it
would only spend the budget. -/
def query (s : S) (goal : List LFact) (exact : Bool := false) : WM (Option Nat) := do
  if s.paths.isEmpty then return some 0
  let ctx ← read
  let e ← get
  let mut slices : Array (SliceState × Path) := Array.mkEmpty s.paths.length
  let mut any := false
  for p in s.paths do
    let st := sliceInit e p goal ctx.scanFacts (tinySlice ctx)
    slices := slices.push (st, p)
    -- a slice cut off among the axioms may only not have got to a path fact yet
    any := any || st.chosen.size > 0 || (exact && !st.whole &&
      (sliceInit e p goal ctx.scanFacts (ctx.sliceFacts / 3)).chosen.size > 0)
  if exact && !any then return none
  if e.queries ≥ ctx.maxQueries then
    set { e with budgetHit := true }
    return none
  set { e with queries := e.queries + 1 }
  let mut n := 0
  for (st0, p) in slices do
    let some k ← refutePath e p goal st0 | return none
    n := max n k
  pure (some n)

def implies (s : S) (f : LFact) (exact : Bool := false) : WM Bool := do
  if f.trivial then return true
  pure (← query s [f.neg] exact).isSome

/-- `l ≤ m` on every path (exactness, §1.3): by the ranges, or by a query. -/
def provedLe (s : S) (l : Lin) (m : Int) : WM Bool := do
  let (_, hi) := bounds (← get) l
  if hi ≤ m then return true
  implies s (LFact.le l (Lin.ofInt m)) (exact := true)

def provedNonneg (s : S) (l : Lin) : WM Bool := do
  let (lo, _) := bounds (← get) l
  if lo ≥ 0 then return true
  implies s (LFact.le (Lin.ofInt 0) l) (exact := true)

/-! ## Facts of conditions -/

def condFacts (s : S) (c : Operand) (truth : Bool) : WM (Option (List LFact)) := do
  match c with
  | .imm _ n => pure (some (if (n != 0) == truth then [] else [⟨Lin.ofInt 1⟩]))
  | .local _ =>
    let some l := opLin s c | return none
    let some x := l.isAtom? | return none
    match (← get).cmpOf.get? x with
    | some (op, a, b) => pure (cmpFacts op a b truth)
    | none =>
      -- a boolean known only as an atom: `x ≠ 0` / `x = 0`
      if (← get).widths[x]? == some 1 then
        pure (some [if truth then LFact.le (Lin.ofInt 1) l else LFact.le l (Lin.ofInt 0)])
      else pure none

def addFacts (s : S) (fs : List LFact) : S :=
  if fs.isEmpty then s else { s with paths := s.paths.map (·.prepend fs) }

/-- `x = l` as two facts. -/
def eqFacts (x : Lin) (l : Lin) : List LFact := [LFact.le x l, LFact.le l x]

/-! ## Joins -/

/-- Is `f` a fact of `p`? -/
def Path.has (p : Path) (f : LFact) : Bool := match f.lin.terms with
  | (x, _) :: _ => (p.byAtom.getD x []).any (·.2 == f)
  | [] => p.facts.contains f

/-- The facts of `fs` (with their positions, newest first) that `q` has too. Paths that meet
again were one path up to where they split, so most facts sit at the same position of both:
`qs`, the facts of `q` from position `n - 1` down, is walked along. -/
def Path.keep (q : Path) (fs : List (Nat × LFact)) : List (Nat × LFact) := Id.run do
  let mut qs := q.facts
  let mut n := q.len
  let mut out : Array (Nat × LFact) := #[]
  for (pos, f) in fs do
    if n > pos + 1 then
      qs := qs.drop (n - (pos + 1))
      n := pos + 1
    let here := n == pos + 1 && (match qs with | g :: _ => g == f | [] => false)
    if here || q.has f then out := out.push (pos, f)
  return out.toList

/-- The facts common to all paths. -/
def common (paths : List Path) : List LFact :=
  match paths with
  | [] => []
  | [p] => p.facts
  | p :: rest =>
    let all := (p.facts.foldl (fun (out, n) f => (out.push (n - 1, f), n - 1)) ((#[] : Array (Nat × LFact)), p.len)).1
    (rest.foldl (fun fs q => q.keep fs) all.toList).map (·.2)

def weaken (s : S) (maxPaths : Nat) : S :=
  if s.paths.length ≤ maxPaths then s
  else { s with paths := [Path.ofList (common s.paths)], joined := true }

/-- Join states at a control-flow merge; `slots` are the locals that may differ. -/
def join (states : List S) (slots : List LocalId) : WM S := do
  let live := states.filter (!·.paths.isEmpty)
  match live with
  | [] => pure { (states.headD {}) with paths := [] }
  | [x] => pure x
  | first :: _ =>
    let mut cur := first.cur
    let mut per : List (List Path) := live.map (·.paths)
    for x in slots.eraseDups do
      let vals := live.map (·.cur.get? x)
      let same := match vals with
        | some v :: rest => rest.all (· == some v)
        | _ => false
      if same then
        if let some (some v) := vals.head? then cur := cur.insert x v
        continue
      let some w ← widthOf x | continue
      -- a join of values inherits what they depend on (for the report of §1.9)
      let t ← vals.foldlM (fun t v? => do match v? with
        | some v => pure (t ||| (← taintOf v))
        | none => pure t) (0 : UInt8)
      let φ ← newAtom w .phi (taint := t)
      per := (per.zip vals).map fun (ps, v?) => match v? with
        | some v =>
          let eqs := eqFacts (Lin.atom φ) v
          ps.map (·.prepend eqs)
        | none => ps
      cur := cur.insert x (Lin.atom φ)
    let maxP := (← read).maxPaths
    let total := per.foldl (fun n ps => n + ps.length) 0
    let (paths, collapsed) :=
      if total ≤ maxP then (per.flatten, false)
      else
        -- if some arms are small (e.g. a long `&&`/`||` chain where one arm has 1 path
        -- and the other collects short-circuit exits), collapse only multi-path arms first:
        -- every path in such an arm shares its phi assignment, so `common` preserves it
        let per' := per.map fun ps => if ps.length > 1 then [Path.ofList (common ps)] else ps
        let flat := per'.flatten
        if flat.length ≤ maxP then (flat, true) else ([Path.ofList (common flat)], true)
    pure { paths, cur, joined := collapsed || live.any (·.joined) }

/-- Give each of `slots` that holds a compound form an atom of its own, equal to it, as a join
would: a loop's entry facts (§1.5, T1) are about the atoms its slots hold. -/
def nameSlots (s : S) (slots : List LocalId) : WM S := do
  let mut s := s
  for x in slots.eraseDups do
    let some v := s.cur.get? x | continue
    if v.isAtom?.isSome then continue
    let some w ← widthOf x | continue
    let φ ← newAtom w .phi (taint := ← taintOf v)
    let eqs := eqFacts (Lin.atom φ) v
    s := { s with paths := s.paths.map (·.prepend eqs), cur := s.cur.insert x (Lin.atom φ) }
  pure s

/-- Does `xs` end by leaving (a branch, a return, a trap)? -/
def leaves (xs : List Inst) : Bool := match xs.getLast? with
  | some (.br _) | some (.ret _) | some (.trap ..) => true
  | _ => false

/-! ## The walk -/

/-- Record that `d` holds form `l` (an exact result). A compound form gets its range as a
fact, since no atom carries it. -/
def define (s : S) (d : LocalId) (l : Lin) (w : Nat) : WM S := do
  let s := { s with cur := s.cur.insert d l }
  if l.isAtom?.isSome || l.isConst?.isSome then return s
  let (lo, hi) := bounds (← get) l
  let mut fs := []
  if hi > maxOf w then fs := LFact.le l (Lin.ofInt (maxOf w)) :: fs
  if lo < 0 then fs := LFact.le (Lin.ofInt 0) l :: fs
  pure (addFacts s fs)

def fresh (s : S) (d : LocalId) (k : AKind) (ax : Nat → List LFact := fun _ => []) : WM S := do
  let some w ← widthOf d | return { s with cur := s.cur.erase d }
  let x ← newAtom w k ax
  pure { s with cur := s.cur.insert d (Lin.atom x) }

/-- Definition axioms that hold on the current paths only: added to them like any fact. -/
def addAxioms (s : S) (fs : List LFact) : WM S := do
  modify fun e => { e with axFacts := fs.foldl (·.insert ·) e.axFacts }
  pure (addFacts s fs)

/-- Does form `l` lie in `[0, 2^w)` by the atom ranges alone, so on every path? -/
def inRange (e : Env) (l : Lin) (w : Nat) : Bool :=
  let (lo, hi) := bounds e l
  lo ≥ 0 && hi ≤ maxOf w

/-- `d := op(args)` as a term atom with definition axioms `ax`. They are the atom's own
(added to every query that meets it) only when every operand form is in range on every
path; otherwise only the current paths get them, since a form like `7 - p` is exact here
but may be negative on another path, and the axioms would then prove `p <= 7` there. A
hash-consed atom met again gets path axioms again on its new paths. -/
def setTerm (s : S) (d : LocalId) (op : String) (w : Nat) (args : List Lin) (k : AKind)
    (ax : Nat → List LFact := fun _ => []) : WM S := do
  let e ← get
  if args.all (inRange e · w) then
    let x ← termAtom op w args k ax
    pure { s with cur := s.cur.insert d (Lin.atom x) }
  else
    let x ← termAtom op w args k
    addAxioms { s with cur := s.cur.insert d (Lin.atom x) } (ax x)

/-- `sd, cd := addCarry/subBorrow(..)` with carry atom `co` and sum axioms `ax`: the sum
atom's own when every operand is in range on every path, else facts of the current paths
(as in `setTerm`). -/
def carryDef (s : S) (sd cd : LocalId) (co w : Nat) (ops : List (Lin × Nat))
    (ax : Nat → List LFact) : WM S := do
  let e ← get
  if ops.all fun (l, v) => inRange e l v then
    let sx ← newAtom w .derived ax
    pure { s with cur := (s.cur.insert sd (Lin.atom sx)).insert cd (Lin.atom co) }
  else
    let sx ← newAtom w .derived
    addAxioms { s with cur := (s.cur.insert sd (Lin.atom sx)).insert cd (Lin.atom co) } (ax sx)

/-- Bounds of a form on one path: atom ranges, tightened by the path's single-atom facts
(`c·x + k ≤ 0`) among its nearest `scanFacts`. -/
def pathBounds (e : Env) (p : Path) (l : Lin) : Int × Int := Id.run do
  let minPos := if p.len > 1024 then p.len - 1024 else 0
  let mut lo := l.const
  let mut hi := l.const
  for (x, lc) in l.terms do
    let mut xlo : Int := 0
    let mut xhi : Int := maxOf (e.widths[x]?.getD 64)
    for (pos, f) in p.byAtom.getD x [] do
      if pos < minPos then break
      match f.lin.terms with
      | [(_, c)] =>
        let k := f.lin.const
        if c > 0 then xhi := min xhi ((-k) / c)
        else if c < 0 then xlo := max xlo (-((-k) / (-c)))
      | _ => pure ()
    if lc > 0 then
      lo := lo + lc * xlo
      hi := hi + lc * xhi
    else
      lo := lo + lc * xhi
      hi := hi + lc * xlo
  return (lo, hi)

/-- `d := op_w a b` for a non-comparison. -/
def binDef (s : S) (d : LocalId) (op : BinOp) (w : W) (a b : Operand) : WM S := do
  let wb := w.bits
  let la ← opLinOr s a wb
  let lb ← opLinOr s b wb
  let m := maxOf wb
  let pow (k : Nat) : Int := (2 ^ k : Nat)
  let wrapTerm (name : String) (args : List Lin) : WM S := setTerm s d name wb args .wrap
  match op with
  | .add =>
    let sum := la + lb
    if ← provedLe s sum m then define s d sum wb
    else
      let x ← termAtom "add" wb [la, lb] .wrap
      modify fun e => { e with pendAdd := e.pendAdd.insert x (la, lb) }
      pure { s with cur := s.cur.insert d (Lin.atom x) }
  | .sub =>
    let diff := la - lb
    if ← provedNonneg s diff then define s d diff wb else wrapTerm "sub" [la, lb]
  | .mul =>
    match la.isConst?, lb.isConst? with
    | some k, _ | _, some k =>
      let other := if la.isConst?.isSome then lb else la
      let prod := other.scale k
      if ← provedLe s prod m then define s d prod wb else wrapTerm "mul" [la, lb]
    | none, none => setTerm s d "mul" wb [la, lb] .nonlinear
  | .shl =>
    match lb.isConst? with
    | some k =>
      if k < wb then
        let prod := la.scale (pow k.toNat)
        if ← provedLe s prod m then define s d prod wb else wrapTerm "shl" [la, lb]
      else define s d (Lin.ofInt 0) wb
    | none =>
      let s ← setTerm s d "shl" wb [la, lb] .opaque
      -- a constant shifted by a bounded amount: on each path where the amount lies in
      -- [lo, hi] with hi < w and k·2^hi < 2^w, `k·2^lo ≤ d ≤ k·2^hi` (Lemmas.shl_bounds)
      match la.isConst?, (s.cur.get? d) with
      | some k, some ld =>
        if k ≤ 0 then return s
        let e ← get
        let paths := s.paths.map fun p =>
          let (lo, hi) := pathBounds e p lb
          if lo ≥ 0 && hi < wb && k * pow hi.toNat ≤ m then
            p.prepend [LFact.le ld (Lin.ofInt (k * pow hi.toNat)),
              LFact.le (Lin.ofInt (k * pow lo.toNat)) ld]
          else p
        pure { s with paths }
      | _, _ => pure s
  | .lshr =>
    match lb.isConst? with
    | some k =>
      if k < wb then
        let p := pow k.toNat
        -- 2^k d ≤ a ≤ 2^k d + 2^k - 1
        setTerm s d "lshr" wb [la, lb] .derived fun x =>
          [LFact.le ((Lin.atom x).scale p) la, LFact.le la (((Lin.atom x).scale p).addConst (p - 1))]
      else define s d (Lin.ofInt 0) wb
    | none => setTerm s d "lshr" wb [la, lb] .opaque
  | .udiv =>
    match lb.isConst? with
    | some k =>
      if k > 0 then
        setTerm s d "udiv" wb [la, lb] .derived fun x =>
          [LFact.le ((Lin.atom x).scale k) la, LFact.le la (((Lin.atom x).scale k).addConst (k - 1))]
      else setTerm s d "udiv" wb [la, lb] .opaque
    | none => setTerm s d "udiv" wb [la, lb] .opaque
  | .urem =>
    match lb.isConst? with
    | some k =>
      if k > 0 then
        setTerm s d "urem" wb [la, lb] .derived fun x =>
          [LFact.le (Lin.atom x) (Lin.ofInt (k - 1)), LFact.le (Lin.atom x) la]
      else setTerm s d "urem" wb [la, lb] .opaque
    | none => setTerm s d "urem" wb [la, lb] .opaque
  | .and =>
    let s' ← setTerm s d "and" wb [la, lb] .derived fun x =>
      [LFact.le (Lin.atom x) la, LFact.le (Lin.atom x) lb]
    if wb == 1 then
      if let some x := (s'.cur.get? d).bind Lin.isAtom? then
        modify fun e => { e with boolDef := e.boolDef.insert x (.and la lb) }
    pure s'
  | .or =>
    let s' ← setTerm s d "or" wb [la, lb] .derived fun x =>
      [LFact.le la (Lin.atom x), LFact.le lb (Lin.atom x)]
    if wb == 1 then
      if let some x := (s'.cur.get? d).bind Lin.isAtom? then
        modify fun e => { e with boolDef := e.boolDef.insert x (.or la lb) }
    pure s'
  | .mulhiU =>
    match la.isConst?, lb.isConst? with
    | some k, _ | _, some k =>
      let other := if la.isConst?.isSome then lb else la
      let p := pow wb
      -- 2^w h ≤ k a ≤ 2^w h + 2^w - 1
      setTerm s d "mulhi" wb [la, lb] .derived fun x =>
        [LFact.le ((Lin.atom x).scale p) (other.scale k),
         LFact.le (other.scale k) (((Lin.atom x).scale p).addConst (p - 1))]
    | none, none => setTerm s d "mulhi" wb [la, lb] .nonlinear
  | _ => setTerm s d (op.mnemonic) wb [la, lb] .opaque

/-- Does list `p` directly record `x ≤ 0` (`x = 0` for unsigned `x`)? -/
def listHasZero (p : List LFact) (x : Nat) : Bool :=
  p.any fun f => f.lin.terms == [(x, 1)] && f.lin.const ≥ 0

/-- Does list `p` directly record `x ≥ 1` (`1 - x ≤ 0`)? -/
def listHasOne (p : List LFact) (x : Nat) : Bool :=
  p.any fun f => f.lin.terms == [(x, -1)] && f.lin.const ≥ 1

/-- Does path `p` directly record `x ≤ 0` (`x = 0` for unsigned `x`)? -/
def pathHasZero (p : Path) (x : Nat) : Bool :=
  (p.byAtom.getD x []).any fun (_, f) => f.lin.terms == [(x, 1)] && f.lin.const ≥ 0

/-- Does path `p` directly record `x ≥ 1` (`1 - x ≤ 0`)? -/
def pathHasOne (p : Path) (x : Nat) : Bool :=
  (p.byAtom.getD x []).any fun (_, f) => f.lin.terms == [(x, -1)] && f.lin.const ≥ 1

/-- Atoms `y` known equal to `x` via `eqFacts (Lin.atom x) (Lin.atom y)` on path `p`. -/
def pathEqAtoms (p : Path) (x : Nat) : List Nat := Id.run do
  let mut leOut : Std.HashSet Nat := {}
  let mut geOut : Std.HashSet Nat := {}
  for (_, f) in p.byAtom.getD x [] do
    if f.lin.const != 0 then continue
    match f.lin.terms with
    | [(a, c1), (b, c2)] =>
      if a == x && c1 == 1 && c2 == -1 then leOut := leOut.insert b
      else if b == x && c2 == 1 && c1 == -1 then leOut := leOut.insert a
      else if a == x && c1 == -1 && c2 == 1 then geOut := geOut.insert b
      else if b == x && c2 == -1 && c1 == 1 then geOut := geOut.insert a
    | _ => pure ()
  let mut out : List Nat := []
  for y in leOut do
    if geOut.contains y then out := y :: out
  return out

/-- Expand the boolean assertion `l == truth` on one path `p`, decoding `cmpOf`,
`pendAdd` exactness, boolean equalities (`b == 0/1`), `phi` equalities from short-circuit
`&&`/`||`, and `boolDef` (`!`, `&&`, `||`). Returns `(addedFacts, ok)` per surviving branch:
- when `dropDead` is true, immediately contradictory branches are dropped (`[]`);
- when `dropDead` is false (used by `queryCond` so `Cert.check` certifies every branch),
  contradictions emit the clashing linear fact (`ok = true`). -/
partial def expandBoolPath (e : Env) (p : Path) (l : Lin) (truth : Bool)
    (splitBudget : Nat) (dropDead : Bool)
    (seen : Std.HashSet (Nat × Bool) := {}) (acc : List LFact := []) (ok : Bool := false)
    (fuel : Nat := 32) : List (List LFact × Bool) := Id.run do
  if fuel == 0 then return [(acc, ok)]
  match l.isConst? with
  | some n =>
    if (n != 0) == truth then return [(acc, ok)]
    else if dropDead then return []
    else return [([⟨Lin.ofInt 1⟩], true)]
  | none =>
    let some x := l.isAtom? | return [(acc, ok)]
    if seen.contains (x, truth) then return [(acc, ok)]
    if seen.contains (x, !truth) then
      return if dropDead then [] else [([⟨Lin.ofInt 1⟩], true)]
    let seen := seen.insert (x, truth)
    let bf : LFact := if truth then LFact.le (Lin.ofInt 1) l else LFact.le l (Lin.ofInt 0)
    let isBool := e.widths[x]? == some 1
    let contra :=
      if truth then pathHasZero p x || listHasZero acc x
      else pathHasOne p x || listHasOne acc x
    if contra then
      return if dropDead then [] else [(bf :: acc, true)]
    let mut acc := acc
    let mut ok := ok
    let mut extraBools : List (Lin × Bool) := []
    if let some (op, a, b) := e.cmpOf.get? x then
      match cmpFacts op a b truth with
      | some fs =>
        if fs.any (fun f => f.lin.terms.isEmpty && f.lin.const > 0) then
          return if dropDead then [] else [(fs ++ acc, true)]
        acc := fs ++ acc
        ok := true
      | none => pure ()
      -- exactness of a checked `add` (`d := a + b` wrapping and `d ≥ a` known: `Lemmas.add_exact_of_ge`)
      let ge : Option (Lin × Lin) := match op, truth with
        | .ult, false | .uge, true => some (a, b)
        | .ugt, false | .ule, true => some (b, a)
        | _, _ => none
      if let some (big, small) := ge then
        if let some dx := big.isAtom? then
          if let some (pa, pb) := e.pendAdd.get? dx then
            if small == pa || small == pb then
              acc := eqFacts big (pa + pb) ++ acc
              ok := true
      -- boolean comparison against 0 / 1 (`b == false`, `b != false`, etc.)
      if op == .eq || op == .ne then
        let eqT := (op == .eq) == truth
        let checkSide (u v : Lin) : Option (Lin × Bool) :=
          match u.isAtom? with
          | some ua =>
            if e.widths[ua]? == some 1 then
              match v.isConst? with
              | some 0 => some (u, !eqT)
              | some 1 => some (u, eqT)
              | _ => none
            else none
          | none => none
        if let some eb := checkSide a b then extraBools := eb :: extraBools
        if let some eb := checkSide b a then extraBools := eb :: extraBools
    if isBool then
      let isPlainLeaf := (e.cmpOf.contains x) && !(e.boolDef.contains x)
      let xFacts := p.byAtom.getD x []
      if !isPlainLeaf then
        acc := if acc.contains bf || xFacts.any (fun (_, f) => f == bf) then acc else bf :: acc
        if !e.cmpOf.contains x then ok := true
      else if !ok && !xFacts.isEmpty then
        acc := bf :: acc
        ok := true
    if isBool then
      for y in pathEqAtoms p x do
        if e.widths[y]? == some 1 then
          extraBools := (Lin.atom y, truth) :: extraBools
    let applyAll (bs : List (List LFact × Bool)) (reqs : List (Lin × Bool)) :
        List (List LFact × Bool) :=
      reqs.foldl (fun cur (rl, rt) =>
        cur.flatMap fun (a, o) =>
          expandBoolPath e p rl rt splitBudget dropDead seen a o (fuel - 1)) bs
    let branches := applyAll [(acc, ok)] extraBools
    match e.boolDef.get? x with
    | some (.not a) => return applyAll branches [(a, !truth)]
    | some (.and a b) =>
      if truth then return applyAll branches [(a, true), (b, true)]
      else if splitBudget > 0 then
        let sub := splitBudget - 1
        return branches.flatMap fun (aAcc, aOk) =>
          expandBoolPath e p a false sub dropDead seen aAcc aOk (fuel - 1) ++
          expandBoolPath e p b false sub dropDead seen aAcc aOk (fuel - 1)
      else return branches
    | some (.or a b) =>
      if !truth then return applyAll branches [(a, false), (b, false)]
      else if splitBudget > 0 then
        let sub := splitBudget - 1
        return branches.flatMap fun (aAcc, aOk) =>
          expandBoolPath e p a true sub dropDead seen aAcc aOk (fuel - 1) ++
          expandBoolPath e p b true sub dropDead seen aAcc aOk (fuel - 1)
      else return branches
    | none => return branches

/-- Condition `c` is known to be `truth`: propagate its linear facts, compound `&&`/`||`/`!`
structure, `phi` boolean equalities, and checked-`add` exactness across every path of `s`. -/
def knowCond (s : S) (c : Operand) (truth : Bool) : WM S := do
  if s.paths.isEmpty then return s
  match c with
  | .imm _ n =>
    if (n != 0) == truth then return s
    else return { s with paths := [] }
  | .local _ =>
    let some l := opLin s c | return s
    let e ← get
    let maxP := (← read).maxPaths
    let allowSplit := if s.paths.length < maxP then maxP - s.paths.length else 0
    let mut out : List Path := []
    for p in s.paths do
      let bs := expandBoolPath e p l truth allowSplit (dropDead := true)
      for (added, _) in bs do
        out := (p.prepend added) :: out
    let paths := out.reverse
    if paths.length ≤ maxP then pure { s with paths }
    else pure (weaken { s with paths } maxP)

/-- Query whether `c == truth` is contradictory on every path of `s` (expanding compound
`&&`/`||`/`!` and `phi` boolean conditions per path). Every branch is certified by
`Cert.check`. -/
def queryCond (s : S) (c : Operand) (truth : Bool) (traceSite : Option Nat := none) :
    WM (Option Nat) := do
  if s.paths.isEmpty then return some 0
  let e ← get
  let ctx ← read
  let goalsPerPath : Option (Array (List LFact × Path)) := Id.run do
    match c with
    | .imm _ n =>
      if (n != 0) == truth then return none
      else return some (s.paths.toArray.map fun p => ([⟨Lin.ofInt 1⟩], p))
    | .local _ =>
      let some l := opLin s c | return none
      let mut out : Array (List LFact × Path) := #[]
      for p in s.paths do
        let bs := expandBoolPath e p l truth ctx.maxPaths (dropDead := false)
        if bs.isEmpty then continue
        for (g, ok) in bs do
          if !ok || g.isEmpty then return none
          out := out.push (g, p)
      return some out
  let some pairs := goalsPerPath | return none
  if pairs.isEmpty then return some 0
  if let some k := traceSite then
    if ctx.traceSites.contains k then
      let nm (x : Nat) : String := match (e.kinds[x]? : Option AKind) with
        | some (.param n) => n
        | some k => s!"{(repr k).pretty}{x}"
        | none => s!"?{x}"
      for (g, p) in pairs do
        let (h, n) ← slice p g ctx.sliceFacts
        let msg := s!"site {k}: path with {p.len} facts, slice {n}:\n" ++
          "\n".intercalate (h.toList.map fun f => "  " ++ f.lin.toString nm ++ " <= 0")
        modify fun e => { e with trace := e.trace.push msg }
  if e.queries ≥ ctx.maxQueries then
    modify fun e => { e with budgetHit := true }
    return none
  modify fun e => { e with queries := e.queries + 1 }
  let mut n := 0
  for (g, p) in pairs do
    let some k ← refutePath e p g (sliceInit e p g ctx.scanFacts (tinySlice ctx)) | return none
    n := max n k
  pure (some n)

/-- Is `c == truth` refuted on every path? As `queryCond`, for a branch: most are not decided,
so it stops at the first path that does not refute it, and looks at each once, at a small slice,
with few rows. A path that knows nothing about the condition's atoms decides nothing (the
folder has tried the ranges alone). -/
def branchRefuted (s : S) (l : Lin) (truth : Bool) : WM Bool := do
  let e ← get
  let ctx ← read
  for p in s.paths do
    for (g, ok) in expandBoolPath e p l truth ctx.maxPaths (dropDead := false) do
      if !ok || g.isEmpty then return false
      let st := sliceInit e p g ctx.scanFacts (ctx.sliceFacts / 4)
      if st.chosen.isEmpty && !g.any (fun f => f.lin.terms.isEmpty) then return false
      match refuteQuick (st.toFacts e g (upper := false)) with
      | .ok true => pure ()
      | .ok false => return false
      | .error msg =>
        modify fun e => { e with errors := e.errors.push msg }
        return false
  return true

/-- The value branch condition `c` has on every path of `s`, if a checked certificate refutes
the other one. -/
def decided? (c : Operand) (s : S) : WM (Option Bool) := do
  let ctx ← read
  if ctx.dry || ctx.ghost || s.paths.isEmpty then return none
  let .local x := c | return none
  if (← get).openConds.contains x then return none
  let some l := opLin s c | return none
  if l.isAtom?.isNone then return none
  if (← get).branchQueries ≥ ctx.maxBranchQueries then return none
  modify fun e => { e with branchQueries := e.branchQueries + 1 }
  for truth in [false, true] do
    if ← branchRefuted s l (!truth) then
      modify fun e => { e with decided := e.decided + 1 }
      return some truth
  modify fun e => { e with openConds := e.openConds.insert x }
  return none

def passGuard (s : S) (c : Operand) (trapWhen : Bool) : WM S := knowCond s c (!trapWhen)

/-- Why a guard on `c` stayed (§1.9). -/
def keptWhy (s : S) (c : Operand) (trapWhen : Bool) (budget : Bool) : WM Kept := do
  let some fs ← condFacts s c trapWhen | return { why := "nonlinear" }
  let atoms := (fs.flatMap LFact.atoms).eraseDups
  let e ← get
  let t := atoms.foldl (fun t x => t ||| (e.taints[x]?.getD 0)) 0
  if t &&& tLoad != 0 then return { why := "memory" }
  if budget then return { why := "budget" }
  if t &&& tNonlin != 0 then return { why := "nonlinear" }
  if t &&& tWrap != 0 then return { why := "wrap" }
  if t &&& (tCall ||| tOpaque) != 0 then return { why := "opaque" }
  if s.joined then return { why := "join" }
  -- over the parameters only: the negated trap condition is a precondition that suffices
  let names : List (Option String) := atoms.map fun x => match (e.kinds[x]? : Option AKind) with
    | some (.param n) => some n
    | _ => none
  if !atoms.isEmpty && names.all Option.isSome then
    let nm (x : Nat) : String := match (e.kinds[x]? : Option AKind) with
      | some (.param n) => n
      | _ => s!"a{x}"
    let conds := (fs.map LFact.neg).map fun f =>
      -- `lin ≤ 0`, printed as `positive part <= negative part`
      let pos : Lin := { terms := f.lin.terms.filter (·.2 > 0) }
      let neg : Lin := ({ terms := f.lin.terms.filter (·.2 < 0) } : Lin).scale (-1)
      let k := f.lin.const
      let lhs := if k > 0 then pos.addConst k else pos
      let rhs := if k < 0 then neg.addConst (-k) else neg
      s!"{lhs.toString nm} <= {rhs.toString nm}"
    return { why := "missing", hint := s!"requires {" || ".intercalate conds}" }
  return { why := "missing" }

mutual

partial def walk (xs : List Inst) (s : S) : WM (List Inst × S) := do
  let mut out : Array Inst := #[]
  let mut s := s
  for i in xs do
    if s.paths.isEmpty then
      out := out.push i
      continue
    let (is, s') ← step i s
    out := out ++ is.toArray
    s := s'
  pure (out.toList, s)

partial def step (i : Inst) (s : S) : WM (List Inst × S) := do
  match i with
  | .bin d op w a b =>
    if op.isComparison then
      let la ← opLinOr s a w.bits
      let lb ← opLinOr s b w.bits
      let x ← newAtom 1 .bool
      modify fun e => { e with cmpOf := e.cmpOf.insert x (op, la, lb) }
      pure ([i], { s with cur := s.cur.insert d (Lin.atom x) })
    else pure ([i], ← binDef s d op w a b)
  | .not d w a =>
    if w == .w1 then
      let la ← opLinOr s a 1
      if let some n := la.isConst? then
        return ([i], ← define s d (Lin.ofInt (if n == 0 then 1 else 0)) 1)
      if let some x := la.isAtom? then
        let negCmp : Option (BinOp × Lin × Lin) :=
          (← get).cmpOf.get? x |>.bind fun (op, p, q) =>
            let nop? : Option BinOp := match op with
              | .eq => some .ne | .ne => some .eq | .ult => some .uge | .uge => some .ult
              | .ule => some .ugt | .ugt => some .ule | _ => none
            nop?.map (·, p, q)
        let t ← taintOf la
        let y ← newAtom 1 .bool (taint := t)
        modify fun e => { e with
          cmpOf := match negCmp with | some c => e.cmpOf.insert y c | none => e.cmpOf
          boolDef := e.boolDef.insert y (.not la) }
        return ([i], { s with cur := s.cur.insert d (Lin.atom y) })
    let la ← opLinOr s a w.bits
    pure ([i], ← setTerm s d "not" w.bits [la] .opaque)
  | .zext d fw _ a => pure ([i], ← define s d (← opLinOr s a fw.bits) fw.bits)
  | .sext d fw tw a =>
    let la ← opLinOr s a fw.bits
    -- the source width is part of the operation: `sext 8→32 x` and `sext 16→32 (zext 8→16 x)`
    -- have the same operand form (`zext` is transparent) and differ for `x ≥ 0x80`
    pure ([i], ← setTerm s d s!"sext{fw.bits}" tw.bits [la] .opaque)
  | .trunc d fw tw a =>
    let la ← opLinOr s a fw.bits
    if ← provedLe s la (maxOf tw.bits) then pure ([i], ← define s d la tw.bits)
    else pure ([i], ← setTerm s d s!"trunc{fw.bits}" tw.bits [la] .wrap)
  | .mov d a =>
    match ← widthOf d with
    | some w => pure ([i], { s with cur := s.cur.insert d (← opLinOr s a w) })
    | none => pure ([i], s)
  | .select d _ c a b =>
    match ← widthOf d with
    | some w =>
      let lc ← opLinOr s c 1
      let la ← opLinOr s a w
      let lb ← opLinOr s b w
      pure ([i], ← setTerm s d "select" w [lc, la, lb] .opaque)
    | none => pure ([i], s)
  | .load d .. | .vload d .. => pure ([i], ← fresh s d .load)
  | .alloca d .. | .dataAddr d .. | .addr d .. => pure ([i], { s with cur := s.cur.erase d })
  | .call _ ds .. =>
    let s ← ds.foldlM (fun s d => fresh s d .call) s
    pure ([i], s)
  | .prim ds p args =>
    match p, ds, args with
    | .scalar (.addCarry w), [sd, cd], [a, b, ci] =>
      let la ← opLinOr s a w.bits
      let lb ← opLinOr s b w.bits
      let lc ← opLinOr s ci 1
      let co ← newAtom 1 .derived
      -- s + 2^w co = a + b + ci
      let ax (x : Nat) :=
        eqFacts ((Lin.atom x) + (Lin.atom co).scale ((2 ^ w.bits : Nat) : Int)) (la + lb + lc)
      pure ([i], ← carryDef s sd cd co w.bits [(la, w.bits), (lb, w.bits), (lc, 1)] ax)
    | .scalar (.subBorrow w), [sd, bd], [a, b, bi] =>
      let la ← opLinOr s a w.bits
      let lb ← opLinOr s b w.bits
      let lc ← opLinOr s bi 1
      let bo ← newAtom 1 .derived
      -- s - 2^w bo = a - b - bi
      let ax (x : Nat) :=
        eqFacts ((Lin.atom x) - (Lin.atom bo).scale ((2 ^ w.bits : Nat) : Int)) (la - lb - lc)
      pure ([i], ← carryDef s sd bd bo w.bits [(la, w.bits), (lb, w.bits), (lc, 1)] ax)
    | _, _, _ =>
      -- a result with a bound from the primitive's semantics (`Prim.resultMax`) gets it as
      -- the atom's axiom
      let s ← ds.zipIdx.foldlM (fun s (d, k) => match p.resultMax k with
        | some m => fresh s d .opaque fun x => [LFact.le (Lin.atom x) (Lin.ofInt (m : Int))]
        | none => fresh s d .opaque) s
      pure ([i], s)
  | .assume c o =>
    match (← read).probe with
    | some l =>
      if o == measureProbe then
        -- SPEC-v2 §5.3: prove `c` (the measure decreased) on every path; a fact for nothing
        unless (← read).dry do
          let ok ← queryCond s c false
          modify fun e =>
            let (ok0, n0) := (e.probes.get? l).getD (true, 0)
            { e with probes := e.probes.insert l (ok0 && ok.isSome, max n0 (ok.getD 0)) }
        pure ([i], s)
      else pure ([i], ← knowCond s c true)
    | none => pure ([i], ← knowCond s c true)
  | .ite c [.trap r k] [] => guard i c true r k s
  | .ite c [] [.trap r k] => guard i c false r k s
  | .ite c t e =>
    let known ← decided? c s
    if let (some truth, true) := (known, (← read).prune) then
      let (arm, dead) := if truth then (t, e) else (e, t)
      let (a, sa) ← walk arm (← knowCond s c truth)
      -- the state after it is the one the branch would leave if it were open, less the dead
      -- arm: with no slot written, the state before it already holds after it, and a slot an
      -- arm wrote holds an atom
      let ws ← (writesOf t ++ writesOf e).filterM isSlot
      let s' ← if ws.isEmpty && !sa.paths.isEmpty && !leaves dead then pure s else
        nameSlots (weaken sa (← read).maxPathsDecided) ws
      return (markDecided known (if truth then .ite c a e else .ite c t a), s')
    let st0 ← knowCond s c true
    let se0 ← knowCond s c false
    let (t', st) ← walk t st0
    let (e', se) ← walk e se0
    let ws ← (writesOf t ++ writesOf e).filterM isSlot
    let s' ← if ws.isEmpty && !st.paths.isEmpty && !se.paths.isEmpty then pure s
      else join [st, se] ws
    pure (markDecided known (.ite c t' e'), s')
  | .switch c w as d =>
    -- an arm knows its scrutinee is one of its keys (`c = k`, or between the least and the
    -- greatest of several); the default that it is none of them, kept as the interval of
    -- the width shrunk past the keys at either end (`switchDefaultRange`). Every arm that
    -- falls through joins after the switch.
    let mut arms : Array (List Nat × List Inst) := #[]
    let mut outs : Array S := #[]
    for (ks, b) in as do
      let s0 := match ks.min?, ks.max?, opLin s c with
        | some lo, some hi, some l =>
          if lo == hi then addFacts s (eqFacts l (Lin.ofInt lo))
          else addFacts s [LFact.le (Lin.ofInt lo) l, LFact.le l (Lin.ofInt hi)]
        | _, _, _ => s
      -- an arm no key reaches (none, or every key outside the width) is never run
      let s0 := if ks.all (· ≥ 2 ^ w.bits) then { s0 with paths := [] } else s0
      let (b', sb) ← walk b s0
      arms := arms.push (ks, b'); outs := outs.push sb
    let sd0 := match opLin s c, switchDefaultRange (as.flatMap (·.1)) 0 (2 ^ w.bits - 1) with
      | some l, some (lo, hi) =>
        addFacts s ((if lo > 0 then [LFact.le (Lin.ofInt lo) l] else []) ++
          (if hi < 2 ^ w.bits - 1 then [LFact.le l (Lin.ofInt hi)] else []))
      | _, none => { s with paths := [] }
      | none, _ => s
    let (d', sd) ← walk d sd0
    let ws ← (writesOf [i]).filterM isSlot
    -- as for `ite`: with no slot written, the state before the switch already holds after
    -- it (the arms only add facts). Joining N + 1 arms would multiply its paths past
    -- `maxPaths` and collapse them to their common facts, losing its disjunctions. One arm
    -- left falling through keeps its own facts (a guard: `switch .. default: trap`).
    let live := (outs.toList ++ [sd]).filter (!·.paths.isEmpty)
    let s' ← if ws.isEmpty && live.length ≥ 2 then pure s
      else join (outs.toList ++ [sd]) ws
    pure ([.switch c w arms.toList d'], s')
  | .block l b =>
    if isMeasureProbe l then
      -- SPEC-v2 §5.3: the probe's own facts (its ghost guards, its condition) are about the
      -- next iteration's head, so none of them leaves the block
      let (b', _) ← withReader (fun c => { c with ghost := true, probe := some l }) (walk b s)
      modify fun e => { e with exits := e.exits.erase l }
      return ([.block l b'], s)
    modify fun e => { e with exits := e.exits.erase l }
    let g := isGhost l
    let (b', se) ← withReader (fun c => { c with ghost := c.ghost || g }) (walk b s)
    let ex := ((← get).exits.get? l).getD []
    modify fun e => { e with exits := e.exits.erase l }
    let ws ← (writesOf b).filterM isSlot
    let s' ← if ex.isEmpty then pure se
      else if !se.paths.isEmpty && ex.all (·.paths.isEmpty) then nameSlots se ws
      else join (se :: ex) ws
    pure ([.block l b'], s')
  | .loop l b => loopStep l b s
  | .br l =>
    modify fun e => { e with exits := e.exits.insert l (s :: (e.exits.get? l).getD []) }
    pure ([i], { s with paths := [] })
  | .brIf c l =>
    let known ← decided? c s
    if let (some truth, true) := (known, (← read).prune) then
      let s ← knowCond s c truth
      if truth then return (markDecided known i, (← step (.br l) s).2)
      -- an exit all the same, a dead one: the block's end is a join (`nameSlots`)
      modify fun e => { e with exits := e.exits.insert l ({ s with paths := [] } :: (e.exits.get? l).getD []) }
      return (markDecided known i, s)
    let taken ← knowCond s c true
    modify fun e => { e with exits := e.exits.insert l (taken :: (e.exits.get? l).getD []) }
    let fall ← knowCond s c false
    pure (markDecided known i, fall)
  | .ret _ | .trap .. => pure ([i], { s with paths := [] })
  | _ =>
    -- anything else that writes a local (a construct added later) gives it a fresh atom
    let s ← (writesOf [i]).foldlM (fun s d => fresh s d .opaque) s
    pure ([i], s)

/-- A guard: `trap r` when `c` is `trapWhen`. -/
partial def guard (i : Inst) (c : Operand) (trapWhen : Bool) (r : TrapReason) (k : Nat) (s : S) :
    WM (List Inst × S) := do
  if (← read).ghost || (← read).dry then return ([i], ← passGuard s c trapWhen)
  modify fun e => { e with budgetHit := false }
  match ← queryCond s c trapWhen (traceSite := some k) with
  | some n =>
    modify fun e => { e with removed := e.removed.push (k, r, n), kept := e.kept.erase k }
    let out : List Inst :=
      if (← read).checkElisions then
        let a := Inst.assume (.imm .w1 0) s!"elided: site {k}"
        [if trapWhen then .ite c [a] [] else .ite c [] [a]]
      else []
    pure (out, ← passGuard s c trapWhen)
  | none =>
    let budget := (← get).budgetHit
    let kp ← keptWhy s c trapWhen budget
    modify fun e => { e with kept := e.kept.insert k kp }
    pure ([i], ← passGuard s c trapWhen)

/-- A loop (§1.5): head atoms, candidate invariants, Houdini. Every walk of the body walks the
loops inside it, so trying the candidates of an inner loop again on each walk of an outer one
would cost a factor per nesting level: `Env.failedInv` remembers those that failed, and an
inner loop settles on its second walk at once. -/
partial def loopStep (l : String) (b : List Inst) (s : S) : WM (List Inst × S) := do
  let ws := ((← (writesOf b).filterM isSlot)).eraseDups
  let mut heads : List (LocalId × Nat) := []
  let mut curH := s.cur
  for x in ws do
    let some w ← widthOf x | continue
    let t ← match s.cur.get? x with
      | some v => taintOf v
      | none => pure 0
    let h ← newAtom w .head (taint := t)
    modify fun e => { e with headAtoms := e.headAtoms.insert h (l, x) }
    heads := heads ++ [(x, h)]
    curH := curH.insert x (Lin.atom h)
  let entryOf (x : LocalId) : Option Lin := s.cur.get? x
  let headOf (x : LocalId) : Option Nat := (heads.find? (·.1 == x)).map (·.2)
  -- the candidates, each with its template (`CandKey.tag`)
  let mut cands : List (Nat × LFact) := []
  -- T1: entry facts about the entry atom of a written slot, restated at the head
  let entryAtoms : List (Nat × Nat) := heads.filterMap fun (x, h) =>
    (entryOf x).bind fun e => e.isAtom?.map (·, h)
  if !entryAtoms.isEmpty then
    let com := common s.paths
    let t1 := com.filter fun f => f.atoms.any fun a => entryAtoms.any (·.1 == a)
    cands := cands ++ (t1.take 16).map fun f =>
      (0, f.subst fun a => (entryAtoms.find? (·.1 == a)).map fun (_, h) => Lin.atom h)
  -- T2: counters
  let nested := writesInLoops b
  let defs := addDefs b
  let counter := forHead? b
  for (x, h) in heads do
    if nested.contains x then continue
    let some ex := entryOf x | continue
    let some k := incrStep? defs x b | continue
    let hx := Lin.atom h
    let tag (j : Nat) : Nat := 4 * x + j + 1
    cands := cands ++ [(tag 0, LFact.le ex hx)]
    if let some (i, hiOp) := counter then
      if i == x then
        -- the counter does not pass its bound
        if let some hl := opLin s hiOp then
          if !(hl.atoms.any fun a => heads.any (·.2 == a)) then
            cands := cands ++ [(tag 1, LFact.le hx hl)]
      else if let (some hi, some ei) := (headOf i, entryOf i) then
        let some (lo, hiN) := incrCount defs x k b | continue
        let steps := (Lin.atom hi - ei).scale k
        if hiN ≤ 1 then cands := cands ++ [(tag 2, LFact.le hx (ex + steps))]
        -- at most `hiN` increments a pass (a body that handles several elements a pass, each
        -- bumping the counter at most once): `x ≤ entry + hiN k (i - entry_i)`
        else if hiN ≤ 8 then cands := cands ++ [(tag 2, LFact.le hx (ex + steps.scale hiN))]
        if lo ≥ 1 then cands := cands ++ [(tag 3, LFact.le (ex + steps) hx)]
  cands := (cands.foldl (fun (acc, seen) (c : Nat × LFact) =>
    if seen.contains c.2 then (acc, seen) else (acc.push c, seen.insert c.2))
    ((#[] : Array (Nat × LFact)), ({} : Std.HashSet LFact))).1.toList
  -- what the candidate is called in every walk of this loop
  let env ← get
  let base := (← read).loopBase.getD env.widths.size
  let keyOf (c : Nat × LFact) : CandKey := Id.run do
    let mut others : List Nat := []
    let mut terms : List (KeyAtom × Int) := []
    for (a, k) in c.2.lin.terms do
      let ka ← match env.headAtoms.get? a with
        | some (l, x) => pure (KeyAtom.head l x)
        | none =>
          if a < base then pure (.atom a)
          else do
            others := others ++ [a]
            -- a counter template has one candidate per slot, whatever its atoms are called; an
            -- entry fact is told apart by them
            pure (if c.1 == 0 then .atom a else .other (others.length - 1))
      terms := (ka, k) :: terms
    return { label := l, tag := c.1, terms, const := c.2.lin.const,
             size := if c.1 == 0 && !others.isEmpty then env.widths.size else 0 }
  cands := cands.filter fun c => !env.failedInv.contains (keyOf c)
  let forgetCands (cs : List (Nat × LFact)) : WM Unit :=
    modify fun e => { e with failedInv := cs.foldl (fun m c => m.insert (keyOf c)) e.failedInv }
  -- initiation
  let σe : Nat → Option Lin := fun a => (heads.find? (·.2 == a)).bind fun (x, _) => entryOf x
  let mut kept : Array (Nat × LFact) := #[]
  for c in cands do
    if ← implies s (c.2.subst σe) then kept := kept.push c else forgetCands [c]
  cands := kept.toList
  -- Houdini. The first round is a real walk; if a candidate fails, later rounds are dry
  -- (guards passed without queries) and the stable set gets one more, real, walk.
  let mut round := 0
  let snapshot ← get
  -- the state before the loop again, but for the queries spent and the failures learnt
  let undo : WM Unit := modify fun e =>
    { snapshot with queries := e.queries, branchQueries := e.branchQueries, openConds := e.openConds
                    failedInv := e.failedInv }
  let outerDry := (← read).dry
  let inLoop (dry : Bool) (c : Ctx) : Ctx := { c with dry, loopBase := some base }
  repeat
    let facts := cands.map (·.2)
    let sH : S := { s with cur := curH, paths := s.paths.map (·.prepend facts) }
    modify fun e => { e with exits := e.exits.erase l }
    let dry := outerDry || round > 0
    let (b', sEnd) ← withReader (inLoop dry) (walk b sH)
    let backs := ((← get).exits.get? l).getD []
    modify fun e => { e with exits := e.exits.erase l }
    let mut failed : List (Nat × LFact) := []
    for c in cands do
      for be in backs do
        let σ : Nat → Option Lin := fun a =>
          (heads.find? (·.2 == a)).bind fun (x, _) => be.cur.get? x
        unless ← implies be (c.2.subst σ) do
          failed := c :: failed
          break
    if failed.isEmpty then
      if dry == outerDry then
        return ([.loop l b'], sEnd)
      -- the candidates are stable: the real walk, from the state before the loop
      undo
      modify fun e => { e with exits := e.exits.erase l }
      let (b', sEnd) ← withReader (inLoop outerDry) (walk b sH)
      modify fun e => { e with exits := e.exits.erase l }
      return ([.loop l b'], sEnd)
    round := round + 1
    -- start over from the state before the loop (log, exits, kept reasons)
    undo
    -- at the last round every candidate is given up
    let lost := if round ≥ 4 then cands else failed
    forgetCands lost
    cands := cands.filter (!lost.contains ·)
  return ([.loop l b], s)

end

/-! ## Measure checks (SPEC-v2 §5.3)

Lower gives a `while` whose condition and measure are pure a *probe* before its back edge:
a ghost block that evaluates the condition and the measure again on the state at the back
edge (their guards as assumptions: a guard that would fail traps at the next head, before
the measure check) and ends in `assume (m' < cur)` with origin `measureProbe`. The walk
queries that comparison instead of assuming it. When it holds on every path of every walk
of the probe, the next iteration's measure check cannot fire: nothing runs between the
probe and the head but `br`, the condition and the measure are pure, so `m` at the head is
`m'`, and the check compares it with `prev = cur`. The check is then removed here. -/

/-- The trap guards of reason `measure` in `xs`, outside nested loops, removed (or, with
`checkElisions`, turned into `assume false`). Returns their sites. -/
partial def dropMeasure (ce : Bool) (xs : List Inst) : List Inst × List Nat := Id.run do
  let mut out : Array Inst := #[]
  let mut ks : List Nat := []
  for i in xs do
    match i with
    | .ite c [.trap .measure k] [] =>
      ks := ks ++ [k]
      if ce then out := out.push (.ite c [.assume (.imm .w1 0) s!"elided: site {k}"] [])
    | .ite c t e =>
      let (t', kt) := dropMeasure ce t
      let (e', ke) := dropMeasure ce e
      ks := ks ++ kt ++ ke
      out := out.push (.ite c t' e')
    | .switch c w as d =>
      let mut as' := #[]
      for (kk, b) in as do
        let (b', kb) := dropMeasure ce b
        ks := ks ++ kb; as' := as'.push (kk, b')
      let (d', kd) := dropMeasure ce d
      ks := ks ++ kd
      out := out.push (.switch c w as'.toList d')
    | .block l b =>
      let (b', kb) := dropMeasure ce b
      ks := ks ++ kb
      out := out.push (.block l b')
    | i => out := out.push i
  return (out.toList, ks)

/-- Branches to `l` anywhere in `xs`. -/
partial def branchesTo (l : String) (xs : List Inst) : Nat := xs.foldl (fun n i => n + match i with
  | .br l' | .brIf _ l' => if l' == l then 1 else 0
  | .block _ b | .loop _ b => branchesTo l b
  | .ite _ t e => branchesTo l t + branchesTo l e
  | .switch _ _ as d => branchesTo l (as.flatMap (·.2) ++ d)
  | _ => 0) 0

/-- Remove the measure check of every loop whose probe was proven. The probe must be the
last instruction before the loop's only back edge. Returns `(site, certificate size)`. -/
partial def measurePass (probes : Std.HashMap String (Bool × Nat)) (ce : Bool)
    (xs : List Inst) : List Inst × List (Nat × Nat) := Id.run do
  let mut out : Array Inst := #[]
  let mut done : List (Nat × Nat) := []
  for i in xs do
    match i with
    | .loop l b =>
      let (b, d) := measurePass probes ce b
      done := done ++ d
      let proven : Option Nat := match b.reverse with
        | .br l' :: .block pl _ :: _ =>
          if l' == l && isMeasureProbe pl && branchesTo l b == 1 then
            match probes.get? pl with
            | some (true, n) => some n
            | _ => none
          else none
        | _ => none
      match proven with
      | some n =>
        let (b', ks) := dropMeasure ce b
        done := done ++ ks.map (·, n)
        out := out.push (.loop l b')
      | none => out := out.push (.loop l b)
    | .block l b =>
      let (b, d) := measurePass probes ce b
      done := done ++ d
      out := out.push (.block l b)
    | .ite c t e =>
      let (t, dt) := measurePass probes ce t
      let (e, de) := measurePass probes ce e
      done := done ++ dt ++ de
      out := out.push (.ite c t e)
    | .switch c w as d =>
      let mut as' := #[]
      for (ks, b) in as do
        let (b, db) := measurePass probes ce b
        done := done ++ db; as' := as'.push (ks, b)
      let (d, dd) := measurePass probes ce d
      done := done ++ dd
      out := out.push (.switch c w as'.toList d)
    | i => out := out.push i
  return (out.toList, done)

/-! ## Decided branches -/

/-- Rewrite every block of a decided branch (`decidedMark`), inner ones first. -/
partial def mapDecided (f : Bool → List Inst → List Inst) (xs : List Inst) : List Inst :=
  xs.flatMap fun i => match i with
    | .block l b =>
      let b := mapDecided f b
      if l == decidedMark true then f true b
      else if l == decidedMark false then f false b
      else [.block l b]
    | .loop l b => [.loop l (mapDecided f b)]
    | .ite c t e => [.ite c (mapDecided f t) (mapDecided f e)]
    | .switch c w as d => [.switch c w (as.map fun (ks, b) => (ks, mapDecided f b)) (mapDecided f d)]
    | i => [i]

/-- The branches as they were. -/
def dropDecided (f : Func) : Func := { f with body := mapDecided (fun _ b => b) f.body }

/-- What the engine claims of each decided branch, said as it says it of a check: the marked
branches of `f`, each behind a guard that traps when its condition has the refuted value, at a
trap site of its own (from `base` up; the sites are the second result). The validator takes
these guards for removed ones (`Validate.Hints.linSites`), so that what it checks of the
rewrite is relative to the same assumption: none of them fires. -/
partial def guardDecided (base : Nat) (f : Func) : Func × List Nat :=
  let rec go (xs : List Inst) : StateM (Array Local × Nat) (List Inst) := do
    let mut out : Array Inst := #[]
    for i in xs do
      match i with
      | .block l b =>
        let b ← go b
        let truth := l == decidedMark true
        let cond? : Option Operand := match b with
          | [.ite c ..] | [.brIf c _] => some c
          | _ => none
        match cond?, truth || l == decidedMark false with
        | some c, true =>
          let (ls, n) ← get
          let k := base + n
          if truth then
            let x := f.nextLocalId + ls.size
            set (ls.push { id := x, name := "undecided", ty := .bv .w1 }, n + 1)
            out := out.push (.block l (.bin x .eq .w1 c (.imm .w1 0) :: .ite (.local x) [.trap .unreachable k] [] :: b))
          else
            set (ls, n + 1)
            out := out.push (.block l (.ite c [.trap .unreachable k] [] :: b))
        | _, _ => out := out.push (.block l b)
      | .loop l b => out := out.push (.loop l (← go b))
      | .ite c t e => out := out.push (.ite c (← go t) (← go e))
      | .switch c w as d =>
        out := out.push (.switch c w (← as.mapM fun (ks, b) => do pure (ks, ← go b)) (← go d))
      | i => out := out.push i
    pure out.toList
  let (body, ls, n) := (go f.body).run (#[], 0)
  ({ f with body, locals := f.locals ++ ls.toList }, (List.range n).map (base + ·))

/-- `xs` without what follows an instruction that leaves (the rest of a list whose exit test was
decided). -/
partial def cutDead (xs : List Inst) : List Inst := Id.run do
  let mut out : Array Inst := #[]
  for i in xs do
    out := out.push (match i with
      | .block l b => .block l (cutDead b)
      | .loop l b => .loop l (cutDead b)
      | .ite c t e => .ite c (cutDead t) (cutDead e)
      | .switch c w as d => .switch c w (as.map fun (ks, b) => (ks, cutDead b)) (cutDead d)
      | i => i)
    if leaves [i] then break
  return out.toList

/-- `f` is a result of `guardDecided`: the arm that runs in place of each decided branch and its
guard. With `ce` (`checkElisions`) the guard becomes `assume false`, as a removed one does. -/
def takeDecided (ce : Bool) (f : Func) : Func :=
  let note (c : Operand) (k : Nat) : List Inst :=
    if ce then [.ite c [.assume (.imm .w1 0) s!"elided: branch {k}"] []] else []
  let arm (truth : Bool) (i : Inst) : List Inst := match i with
    | .ite _ t e => if truth then t else e
    | .brIf _ l => if truth then [.br l] else []
    | i => [i]
  { f with body := cutDead <| mapDecided (fun truth b => match b with
      | [n, .ite g [.trap _ k] [], i] => n :: note g k ++ arm truth i
      | [.ite g [.trap _ k] [], i] => note g k ++ arm truth i
      | b => b) f.body }

/-- Result of the engine on one function. -/
structure Result where
  /-- The function without the guards removed; its decided branches are marked
  (`dropDecided`, `guardDecided`). -/
  func    : Func
  decided : Nat := 0
  /-- `func` of the walk through every arm, if `runFunc` made one. -/
  full    : Option Func := none
  queries : Nat := 0
  removed : List (Nat × TrapReason × Nat)
  kept    : List (Nat × Kept)
  errors  : List String
  trace   : List String := []

/-- One run of the engine over `f`. With `prune`, only the arm of a decided branch that runs is
walked. -/
def runOnce (f : Func) (checkElisions : Bool) (traceSites : List Nat) (prune : Bool) :
    Result := Id.run do
  let locals : Std.HashMap LocalId Local := f.locals.foldl (fun m l => m.insert l.id l) {}
  let ctx : Ctx := { locals, checkElisions, traceSites, prune }
  let act : WM (List Inst) := do
    let mut s : S := {}
    for p in f.params do
      match ((locals.get? p).map (·.ty) : Option VTy) with
      | some (.bv w) =>
        let name := ((locals.get? p).map (·.name)).getD s!"p{p}"
        let x ← newAtom w.bits (.param name)
        s := { s with cur := s.cur.insert p (Lin.atom x) }
      | _ => pure ()
    pure (← walk f.body s).1
  let (body, e) := (act.run ctx).run {}
  let (body, measured) := measurePass e.probes checkElisions body
  let removed := e.removed.toList ++ measured.map fun (k, n) => (k, TrapReason.measure, n)
  let kept := measured.foldl (fun m (k, _) => m.erase k) e.kept
  return { func := { f with body }, queries := e.queries, removed, decided := e.decided
           -- by site: a map's own order depends on the numbers, which shift with the functions
           -- optimized before this one
           kept := kept.toList.mergeSort (fun a b => a.1 ≤ b.1), errors := e.errors.toList, trace := e.trace.toList }

/-- Run the engine over `f`. With `branches`, for a caller that takes the decided branches
(`takeDecided`): it leaves out the arms that do not run, whose guards are then neither removed
nor `kept`. That mostly helps the walk, but the slices and paths it looks at are bounded, so
another set of facts can also lose a proof. So when a guard stays and some branch was decided,
`f` is walked again with every arm (`Result.full`), and the first walk counts only if it keeps no
guard the second removes. The second result is the walk through every arm, where one was made:
what `runFunc` answers without `branches`. -/
def runBoth (f : Func) (checkElisions : Bool := false) (traceSites : List Nat := [])
    (branches : Bool := true) : Result × Option Result :=
  let r := runOnce f checkElisions traceSites branches
  if !branches then (r, some r) else
  if r.decided == 0 || r.kept.isEmpty then (r, none) else
    let r' := runOnce f checkElisions traceSites false
    if r.kept.all fun (k, _) => r'.kept.any (·.1 == k) then ({ r with full := some r'.func }, some r')
    else ({ r' with full := some r'.func }, some r')

@[inherit_doc runBoth]
def runFunc (f : Func) (checkElisions : Bool := false) (traceSites : List Nat := [])
    (branches : Bool := true) : Result :=
  (runBoth f checkElisions traceSites branches).1

end Clever.Flow.Linear
