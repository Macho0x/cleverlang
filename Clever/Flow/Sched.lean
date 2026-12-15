import Clever.Par
import Clever.Flow.SchedCheck

/-!
# Clever.Flow.Sched — list scheduling of straight-line regions (SPEC-v2 §6.1)

Runs on the C path after `Optimize` and before `Legalize`. Inside every region (a maximal
run of items: straight-line instructions, guards and units, see `SchedCheck`) it reorders
the items, top down, by one of two policies (`policyOf`). A region with a multiply is
ordered against a simple issue model: items issue in order, `issueWidth`
instructions a cycle, and an item starts once its predecessors have finished (latency
`mul`/`mulhiU`/`mulhiS` 3, `load`/`vload` 4, a unit its internal critical path, everything
else 1). The next item is the first one **in input order** that can start without waiting;
if every ready item would wait, the one that can start soonest (then the highest: the
longest latency path to the end of the region, then input order). So code whose order
already keeps the machine busy stays as written, and a stall is filled with independent
work. The bodies of units that have a unit of another data component beside them (lanes:
`lanes for` copies, independent field operations) keep their own order: the C compiler
interleaves such units itself, and reordering inside them costs registers (SPEC-v2 §6.1).
A region without a multiply is ordered highest first, ties to the item whose data component
was scheduled least recently, then to input order (the pass before 37aa90b): that
interleaves the independent chains of Keccak-f and keeps clang's spills down there.
Nothing else changes, and every scheduled function is checked by the independent validator
`SchedCheck.checkFunc` before it is used.

Dependencies are built from the table of `SchedCheck.depends` with the usual reductions
(last writer, reads since the last write, the chain of guards and calls, barriers, calls
against memory accesses since the last call); every pair the table orders is ordered by the
transitive closure of these edges, and the validator re-checks the pairs themselves.
-/

namespace Clever.Flow.Sched

/-- Regions larger than this are left as they are (SPEC-v2 §6.1). -/
def maxRegion : Nat := 20000

/-- Instructions the issue model starts per cycle (SPEC-v2 §6.1). Measured on the M5 with
2, 3, 4, 6 and 8 (docs/perf/VESTA-GAP.md): 2 leaves the X25519 ladder unscheduled, 3 to 8
tie on the Vesta MSM, 4 is the best on the ladder. -/
def issueWidth : Nat := 4

/-- What the pass did to one function. -/
structure FuncLog where
  func     : String
  /-- Regions whose order changed, and the items in them. -/
  regions  : Nat := 0
  items    : Nat := 0
  /-- Regions over `maxRegion` items, left unchanged. -/
  skipped  : Nat := 0
  deriving Repr, Inhabited

def latencyOf (i : Inst) (unitLat : Nat) : Nat :=
  match i with
  | .bin _ .mul .. | .bin _ .mulhiU .. | .bin _ .mulhiS .. => 3
  | .load .. | .vload .. => 4
  | .block .. => max 1 unitLat
  | _ => 1

private def rootKey : Root → Option String
  | .alloca id => some s!"a{id}"
  | .param id => some s!"p{id}"
  | .data s => some s!"d{s}"
  | .unknown => none

private partial def find (parent : Array Nat) (x : Nat) : Nat :=
  let p := parent[x]!
  if p == x then x else find parent p

/-- How a region is ordered (SPEC-v2 §6.1). `issue`: the in-order issue model (the next item
is the first in input order that can start without waiting). `height`: highest first, ties
to the data component scheduled least recently, then input order (the pass before 37aa90b). -/
inductive Policy where
  | issue
  | height
  deriving BEq, Repr, Inhabited

/-- The data components of a region: classes of items connected by data dependencies. -/
def dataComps (env : Env) (items : Array Inst) : Array Nat := Id.run do
  let n := items.size
  let mut parent : Array Nat := Array.range n
  let mut lastWrite : Std.HashMap LocalId Nat := {}
  let mut readsSince : Std.HashMap LocalId (Array Nat) := {}
  for b in [0:n] do
    let ib := info env items[b]!
    let mut ps : Array Nat := #[]
    for r in ib.reads do
      if let some a := lastWrite.get? r then ps := ps.push a
    for w in ib.writes do
      if let some a := lastWrite.get? w then ps := ps.push a
      ps := ps ++ readsSince.getD w #[]
    for a in ps do
      if a != b then
        let ra := find parent a
        let rb := find parent b
        if ra != rb then parent := parent.set! ra rb
    for w in ib.writes do
      lastWrite := lastWrite.insert w b
      readsSince := readsSince.insert w #[]
    for r in ib.reads do
      readsSince := readsSince.insert r ((readsSince.getD r #[]).push b)
  return (Array.range n).map (find parent)

/-- The `height` policy: list scheduling, top down, highest first; ties go to the item whose
data component was scheduled least recently, then to input order. -/
def heightOrder (succs : Array (Array Nat)) (npreds0 : Array Nat) (height : Array Nat)
    (comp : Array Nat) : Array Nat := Id.run do
  let n := succs.size
  let mut npreds := npreds0
  let mut lastTime : Array Int := Array.replicate n (-1)
  let mut ready : Array Nat := (Array.range n).filter (npreds[·]! == 0)
  let mut order : Array Nat := Array.mkEmpty n
  let mut time : Int := 0
  while !ready.isEmpty do
    let mut best := 0
    for k in [1:ready.size] do
      let x := ready[k]!
      let y := ready[best]!
      let hx := height[x]!
      let hy := height[y]!
      let tx := lastTime[comp[x]!]!
      let ty := lastTime[comp[y]!]!
      if hx > hy || (hx == hy && (tx < ty || (tx == ty && x < y))) then best := k
    let x := ready[best]!
    ready := ready.swapAt! best ready.back! |>.2 |>.pop
    order := order.push x
    lastTime := lastTime.set! comp[x]! time
    time := time + 1
    for s in succs[x]! do
      npreds := npreds.modify s (· - 1)
      if npreds[s]! == 0 then ready := ready.push s
  if order.size != n then return Array.range n
  return order

/-- The scheduled order of one region (a permutation of `0..n`) and its critical path.
`lats` are the items' latencies, `sizes` their instruction counts. -/
def scheduleRegion (env : Env) (items : Array Inst) (lats sizes : Array Nat)
    (policy : Policy := .issue) : Array Nat × Nat :=
  Id.run do
  let n := items.size
  let infos := items.map (info env)
  let mut succs : Array (Array Nat) := Array.replicate n #[]
  let mut npreds : Array Nat := Array.replicate n 0
  -- state for the reduced dependency edges
  let mut lastWrite : Std.HashMap LocalId Nat := {}
  let mut readsSince : Std.HashMap LocalId (Array Nat) := {}
  let mut lastTrapper : Option Nat := none
  let mut writesSinceTrapper : Array Nat := #[]
  let mut lastBarrier : Option Nat := none
  let mut sinceBarrier : Array Nat := #[]
  let mut lastCall : Option Nat := none
  let mut memSinceCall : Array Nat := #[]
  let mut memByRoot : Std.HashMap String (Array (Nat × Access)) := {}
  let mut memUnknown : Array (Nat × Access) := #[]
  let mut memAll : Array (Nat × Access) := #[]
  for b in [0:n] do
    let ib := infos[b]!
    let mut preds : Array Nat := #[]
    let mut dataPreds : Array Nat := #[]
    -- data
    for r in ib.reads do
      if let some a := lastWrite.get? r then dataPreds := dataPreds.push a
    for w in ib.writes do
      if let some a := lastWrite.get? w then dataPreds := dataPreds.push a
      dataPreds := dataPreds ++ readsSince.getD w #[]
    -- trap order
    if ib.ordered then if let some a := lastTrapper then preds := preds.push a
    if ib.trapper then preds := preds ++ writesSinceTrapper
    -- barriers
    if ib.barrier then
      preds := preds ++ sinceBarrier
      if let some a := lastBarrier then preds := preds.push a
    else if let some a := lastBarrier then preds := preds.push a
    -- calls against memory
    if ib.call then
      preds := preds ++ memSinceCall
      if let some a := lastCall then preds := preds.push a
    if !ib.mem.isEmpty then if let some a := lastCall then preds := preds.push a
    -- memory
    for x in ib.mem do
      let cands := match rootKey x.root with
        | none => memAll
        | some k => memByRoot.getD k #[] ++ memUnknown
      for (a, y) in cands do
        if a != b && (x.write || y.write) && env.mayOverlap x y then preds := preds.push a
    -- record the edges
    for a in preds ++ dataPreds do
      if a != b then
        succs := succs.modify a (·.push b)
        npreds := npreds.modify b (· + 1)
    -- update the state
    for w in ib.writes do
      lastWrite := lastWrite.insert w b
      readsSince := readsSince.insert w #[]
    for r in ib.reads do
      readsSince := readsSince.insert r ((readsSince.getD r #[]).push b)
    if ib.trapper then
      lastTrapper := some b
      writesSinceTrapper := #[]
    if ib.mem.any (·.write) then writesSinceTrapper := writesSinceTrapper.push b
    if ib.barrier then
      lastBarrier := some b
      sinceBarrier := #[]
    else sinceBarrier := sinceBarrier.push b
    if ib.call then
      lastCall := some b
      memSinceCall := #[]
    if !ib.mem.isEmpty then
      memSinceCall := memSinceCall.push b
      for x in ib.mem do
        memAll := memAll.push (b, x)
        match rootKey x.root with
        | none => memUnknown := memUnknown.push (b, x)
        | some k => memByRoot := memByRoot.insert k ((memByRoot.getD k #[]).push (b, x))
  -- heights, bottom up
  let mut height : Array Nat := Array.replicate n 0
  for k in [0:n] do
    let i := n - 1 - k
    let below := succs[i]!.foldl (fun m s => max m height[s]!) 0
    height := height.set! i (lats[i]! + below)
  let crit := height.foldl max 0
  let mut preds : Array (Array Nat) := Array.replicate n #[]
  for a in [0:n] do
    for b in succs[a]! do preds := preds.modify b (·.push a)
  if policy == .height then
    return (heightOrder succs npreds height (dataComps env items), crit)
  -- list scheduling, top down, against the issue model (times in 1/issueWidth cycles)
  let w := issueWidth
  let mut fin : Array Nat := Array.replicate n 0
  let mut cursor := 0
  let mut ready : Array Nat := (Array.range n).filter (npreds[·]! == 0)
  let mut order : Array Nat := Array.mkEmpty n
  while !ready.isEmpty do
    let mut best := 0
    let mut bestStart := 0
    for k in [0:ready.size] do
      let x := ready[k]!
      let start := max cursor (preds[x]!.foldl (fun m q => max m fin[q]!) 0)
      let better := k == 0 || (
        let y := ready[best]!
        if start ≤ cursor && bestStart ≤ cursor then x < y
        else start < bestStart ||
          (start == bestStart && (height[x]! > height[y]! || (height[x]! == height[y]! && x < y))))
      if better then
        best := k
        bestStart := start
    let x := ready[best]!
    ready := ready.swapAt! best ready.back! |>.2 |>.pop
    order := order.push x
    fin := fin.set! x (bestStart + lats[x]! * w)
    cursor := bestStart + sizes[x]!
    for s in succs[x]! do
      npreds := npreds.modify s (· - 1)
      if npreds[s]! == 0 then ready := ready.push s
  -- a dependency cycle cannot happen (edges go forward); keep the input order if it did
  if order.size != n then return (Array.range n, crit)
  return (order, crit)

/-- The instructions of `i`, recursively: what a unit occupies in the issue model. -/
partial def instCount : Inst → Nat
  | .block _ b | .loop _ b => b.foldl (fun n j => n + instCount j) 0
  | .ite _ t e => 1 + (t ++ e).foldl (fun n j => n + instCount j) 0
  | .switch _ _ as d => 1 + (as.flatMap (·.2) ++ d).foldl (fun n j => n + instCount j) 0
  | _ => 1

/-- Whether `i` multiplies, recursively. -/
partial def hasMul : Inst → Bool
  | .bin _ .mul .. | .bin _ .mulhiU .. | .bin _ .mulhiS .. => true
  | .block _ b | .loop _ b => b.any hasMul
  | .ite _ t e => t.any hasMul || e.any hasMul
  | .switch _ _ as d => as.any (·.2.any hasMul) || d.any hasMul
  | _ => false

/-- The policy of a region: `issue` where it multiplies, `height` where it does not. The
issue model was made for multiply-heavy limb code (the X25519 ladder, the Pasta and Vesta
kernels), where the highest-first order made clang spill; on code without a multiply
(Keccak-f, ML-KEM's sampling and coding) the highest-first order is the faster one, and
input order costs clang registers instead: SHA3-256 0.85x and ML-KEM-768 keygen 0.64x with
`height` there, every multiply-heavy row the same (docs/perf/SCOREBOARD.md). -/
def policyOf (items : Array Inst) : Policy :=
  if items.any hasMul then .issue else .height

mutual
/-- Schedule every region of `xs`; returns the new list and its critical path. -/
partial def schedList (env : Env) (xs : List Inst) (keep : Bool := false) :
    StateM FuncLog (List Inst × Nat) := do
  let mut out : Array Inst := #[]
  let mut crit := 0
  for s in segments xs do
    match s with
    | .other i =>
      let (i, c) ← schedOther env i keep
      out := out.push i
      crit := crit + c
    | .region items =>
      -- units first: their bodies are regions of their own, left in their order when a
      -- unit of another data component is beside them (lanes)
      let comps := dataComps env items
      let unitComps := (List.range items.size).filter (fun k => match items[k]! with
        | .block .. => true | _ => false) |>.map (comps[·]!)
      let mut items' : Array Inst := #[]
      let mut lats : Array Nat := #[]
      let mut sizes : Array Nat := #[]
      for k in [0:items.size] do
        let i := items[k]!
        match i with
        | .block l b =>
          let lane := unitComps.any (· != comps[k]!)
          let (b, c) ← schedList env b (keep || lane)
          items' := items'.push (.block l b)
          lats := lats.push (latencyOf i c)
          sizes := sizes.push (instCount i)
        | _ =>
          items' := items'.push i
          lats := lats.push (latencyOf i 0)
          sizes := sizes.push 1
      if keep then
        out := out ++ items'
        crit := crit + items'.size
      else if items'.size > maxRegion then
        modify fun g => { g with skipped := g.skipped + 1 }
        out := out ++ items'
        crit := crit + items'.size
      else
        let (order, c) := scheduleRegion env items' lats sizes (policyOf items')
        if order != Array.range items'.size then
          modify fun g => { g with regions := g.regions + 1, items := g.items + items'.size }
        out := out ++ order.map (items'[·]!)
        crit := crit + c
  return (out.toList, crit)

partial def schedOther (env : Env) (i : Inst) (keep : Bool) : StateM FuncLog (Inst × Nat) := do
  match i with
  | .block l b => let (b, c) ← schedList env b keep; return (.block l b, c)
  | .loop l b => let (b, c) ← schedList env b keep; return (.loop l b, c)
  | .ite c t e =>
    let (t, ct) ← schedList env t keep
    let (e, ce) ← schedList env e keep
    return (.ite c t e, 1 + max ct ce)
  | .switch c w as d =>
    let mut arms := #[]
    let mut crit := 0
    for (ks, b) in as do
      let (b, cb) ← schedList env b keep
      arms := arms.push (ks, b)
      crit := max crit cb
    let (d, cd) ← schedList env d keep
    return (.switch c w arms.toList d, 1 + max crit cd)
  | _ => return (i, 1)
end

/-- Schedule one function. -/
def schedFunc (m : Module) (f : Func) : Func × FuncLog :=
  let ((body, _), log) := (schedList (envOf m f) f.body).run { func := f.name }
  ({ f with body }, log)

/-- `schedFunc m` with `hwFuncsOf m` computed once. -/
def schedFuncWith (hwFuncs : Std.HashSet String) (f : Func) : Func × FuncLog :=
  let ((body, _), log) := (schedList (envOfWith hwFuncs f) f.body).run { func := f.name }
  ({ f with body }, log)

/-- Schedule one function and validate the result (`checkFunc`, through `checkFuncWith_eq`). -/
def schedCheckedWith (hwFuncs : Std.HashSet String) (f : Func) : Except String (Func × FuncLog) := do
  let (g, log) := schedFuncWith hwFuncs f
  if log.regions > 0 then checkFuncWith hwFuncs f g
  return (g, log)

/-- Schedule every function of `m` and validate each against its input (§6.2); a rejection
is an internal compiler error. -/
def run (m : Module) : Except String (Module × List FuncLog) := do
  -- every function on its own (in parallel tasks); the first rejection in module order is
  -- the error, as when they are scheduled one after the other
  let hw := hwFuncsOf m
  let rs ← Par.parMapE (schedCheckedWith hw) m.funcs.toArray
  return ({ m with funcs := (rs.map (·.1)).toList }, (rs.map (·.2)).toList)

end Clever.Flow.Sched
