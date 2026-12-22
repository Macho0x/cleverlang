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

private partial def heapSiftUp {α : Type} [Inhabited α] (lt : α → α → Bool) (v : α)
    (i : Nat) (h : Array α) : Array α :=
  if i == 0 then h.set! 0 v
  else
    let p := (i - 1) >>> 1
    let pv := h[p]!
    if lt v pv then heapSiftUp lt v p (h.set! i pv)
    else h.set! i v

@[inline] private def heapPush {α : Type} [Inhabited α] (h : Array α) (v : α) (lt : α → α → Bool) :
    Array α :=
  let h := h.push v
  heapSiftUp lt v (h.size - 1) h

private partial def heapSiftDown {α : Type} [Inhabited α] (lt : α → α → Bool) (last : α) (m : Nat)
    (i : Nat) (h : Array α) : Array α :=
  let l := (i <<< 1) + 1
  if l ≥ m then h.set! i last
  else
    let r := l + 1
    let lv := h[l]!
    let (c, cv) := if r < m then
        let rv := h[r]!
        if lt rv lv then (r, rv) else (l, lv)
      else (l, lv)
    if lt cv last then heapSiftDown lt last m c (h.set! i cv)
    else h.set! i last

@[inline] private def heapPop {α : Type} [Inhabited α] (h : Array α) (lt : α → α → Bool) : Array α :=
  let n := h.size
  if n ≤ 1 then #[]
  else
    let last := h[n - 1]!
    let h := h.pop
    heapSiftDown lt last h.size 0 h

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
        if ra != b then parent := parent.set! ra b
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
  let mut stamp : Array Int := Array.replicate n (-1)
  let mut heap : Array Nat := Array.mkEmpty n
  let ltH (st : Array Int) (x y : Nat) : Bool :=
    let hx := height[x]!
    let hy := height[y]!
    hx > hy || (hx == hy && (st[x]! < st[y]! || (st[x]! == st[y]! && x < y)))
  for i in [0:n] do
    if npreds[i]! == 0 then
      heap := heapPush heap i (ltH stamp)
  let mut order : Array Nat := Array.mkEmpty n
  let mut time : Int := 0
  while !heap.isEmpty do
    let x := heap[0]!
    heap := heapPop heap (ltH stamp)
    let cur := lastTime[comp[x]!]!
    if stamp[x]! != cur then
      stamp := stamp.set! x cur
      heap := heapPush heap x (ltH stamp)
      continue
    order := order.push x
    lastTime := lastTime.set! comp[x]! time
    time := time + 1
    for s in succs[x]! do
      let rem := npreds[s]! - 1
      npreds := npreds.set! s rem
      if rem == 0 then
        stamp := stamp.set! s lastTime[comp[s]!]!
        heap := heapPush heap s (ltH stamp)
  if order.size != n then return Array.range n
  return order

/-- The scheduled order of one region (a permutation of `0..n`) and its critical path.
`lats` are the items' latencies, `sizes` their instruction counts. -/
def scheduleRegion (env : Env) (items : Array Inst) (lats sizes : Array Nat)
    (policy : Policy := .issue) (comps? : Option (Array Nat) := none) : Array Nat × Nat :=
  Id.run do
  let n := items.size
  let infos := items.map (info env)
  let mut succs : Array (Array Nat) := Array.replicate n #[]
  let mut npreds : Array Nat := Array.replicate n 0
  let needComps := policy == .height && comps?.isNone
  let mut parent : Array Nat := if needComps then Array.range n else #[]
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
    if needComps then
      for a in dataPreds do
        if a != b then
          let ra := find parent a
          if ra != b then parent := parent.set! ra b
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
  if policy == .height then
    let comp := match comps? with
      | some c => c
      | none => (Array.range n).map (find parent)
    return (heightOrder succs npreds height comp, crit)
  -- list scheduling, top down, against the issue model (times in 1/issueWidth cycles)
  let w := issueWidth
  let mut earliest : Array Nat := Array.replicate n 0
  let mut cursor := 0
  -- `avail`: ready items with `earliest[x] ≤ cursor`, min-heap by input order `x`.
  -- `wait`: ready items with `earliest[x] > cursor`, min-heap by `(earliest, -height, x)`.
  let mut avail : Array Nat := Array.mkEmpty n
  let mut wait : Array Nat := Array.mkEmpty n
  for i in [0:n] do
    if npreds[i]! == 0 then
      avail := avail.push i -- ascending input order is already a valid min-heap
  let ltNat (a b : Nat) : Bool := a < b
  let ltWait (ear : Array Nat) (x y : Nat) : Bool :=
    let ex := ear[x]!
    let ey := ear[y]!
    ex < ey || (ex == ey && (height[x]! > height[y]! || (height[x]! == height[y]! && x < y)))
  let mut order : Array Nat := Array.mkEmpty n
  while !avail.isEmpty || !wait.isEmpty do
    while !wait.isEmpty do
      let top := wait[0]!
      if earliest[top]! ≤ cursor then
        wait := heapPop wait (ltWait earliest)
        avail := heapPush avail top ltNat
      else break
    let mut x := 0
    let mut bestStart := 0
    if !avail.isEmpty then
      x := avail[0]!
      avail := heapPop avail ltNat
      bestStart := cursor
    else
      x := wait[0]!
      wait := heapPop wait (ltWait earliest)
      bestStart := earliest[x]!
    order := order.push x
    let finX := bestStart + lats[x]! * w
    cursor := bestStart + sizes[x]!
    for s in succs[x]! do
      if finX > earliest[s]! then earliest := earliest.set! s finX
      let rem := npreds[s]! - 1
      npreds := npreds.set! s rem
      if rem == 0 then
        if earliest[s]! ≤ cursor then
          avail := heapPush avail s ltNat
        else
          wait := heapPush wait s (ltWait earliest)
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
      let mut nBlocks := 0
      for i in items do
        if i matches .block .. then nBlocks := nBlocks + 1
      let comps? : Option (Array Nat) := if nBlocks ≥ 2 then some (dataComps env items) else none
      let unitComps : List Nat := match comps? with
        | some comps =>
          (List.range items.size).filter (fun k => match items[k]! with
            | .block .. => true | _ => false) |>.map (comps[·]!)
        | none => []
      let mut items' : Array Inst := Array.mkEmpty items.size
      let mut lats : Array Nat := Array.mkEmpty items.size
      let mut sizes : Array Nat := Array.mkEmpty items.size
      for k in [0:items.size] do
        let i := items[k]!
        match i with
        | .block l b =>
          let lane := match comps? with
            | some comps => unitComps.any (· != comps[k]!)
            | none => false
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
        let (order, c) := scheduleRegion env items' lats sizes (policyOf items') comps?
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
