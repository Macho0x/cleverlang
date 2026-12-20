import Clever.Core.Core
import Clever.Flow.CallGraph

/-!
# Clever.Flow.NoAbort — the `@noabort` obligation (SPEC-v3 §4.3)

`@noabort` on a function is an obligation: after the v2 checks engine has run (with the
proof manifest, when one is given), the function and everything it calls must have **no
remaining trap site**. It is evaluated on the optimized, legalized Flow module of the
target, so it sees exactly the checks the emitted code keeps: every site the linear engine,
the interval pass or a proven `ensures` removed is gone, every other one is counted.

Reachability follows the module's direct calls from the function's Flow entry points (the
function itself and, for a function with `requires`, its body `f$impl`; a callee that was
inlined contributes its sites to the caller's body). The obligation does not cover
resource traps (`out of memory`, `stack overflow`), `boundary` traps, or traps inside host
externs and capability members: those are counted separately (`allocates`, `check points`,
`host calls`), and `@noabort(strict)` requires all three counts to be zero.

`check points` counts the `boundary` traps and the reachable functions of recursive
strongly connected components of the call graph (SPEC-v3 §2.5: each is a stack check point;
`decreases` bounds termination, not depth, so a recursive function's stack is not bounded
at compile time). The exception is a total cycle of `@musttail` functions on the C target
(`tailExempt`): its calls are jumps, so it runs in one frame and has no stack check. The C printer puts its stack check at the entry of exactly these functions
(`Backend.C`, "Stack checks"); they are no Flow instructions, so they are counted here from
the call graph.

Owner: `effects`.
-/

namespace Clever.Flow.NoAbort

/-- One remaining trap site: the Flow function it is in, its reason and its `Site`. -/
structure SiteRef where
  func   : String
  reason : TrapReason
  info   : Site
  deriving Inhabited

/-- What a function can reach. -/
structure Reach where
  sites      : List SiteRef := []
  /-- resource traps (`out of memory`) and allocation instructions -/
  allocates  : Bool := false
  /-- boundary and stack check points -/
  checkPoints : Nat := 0
  /-- calls of host externs (and capability members in host mode) -/
  hostCalls  : Nat := 0
  /-- the Flow functions reached, in the order they were visited -/
  funcs      : List String := []
  deriving Inhabited

/-- Hardware MMIO ops (`Clever/Prelude/mmio.clv`) are emitted inline as volatile accesses and
CPU fences by the C backend, not external hosted runtime calls. -/
def isMmioSymbol (n : String) : Bool := n.startsWith "clever_mmio_"

/-- Is this trap reason excluded from the plain `@noabort` obligation (resource and boundary traps)? -/
def excluded : TrapReason → Bool
  | .outOfMemory | .stackOverflow | .boundary => true
  | _ => false

mutual
partial def scan (m : Module) (fn : String) (acc : Reach × List String) :
    List Inst → Reach × List String × List String
  | [] => (acc.1, acc.2, [])
  | i :: rest =>
    let (r, seen) := acc
    let (r, seen, next) : Reach × List String × List String := match i with
      | .trap .outOfMemory _ => ({ r with allocates := true }, seen, [])
      | .trap .boundary _ => ({ r with checkPoints := r.checkPoints + 1 }, seen, [])
      | .trap reason site =>
        if excluded reason then (r, seen, [])
        else
          let info := (m.sites[site]?).getD {}
          ({ r with sites := r.sites ++ [{ func := fn, reason, info }] }, seen, [])
      | .call .extern _ callee _ =>
        if isMmioSymbol callee then (r, seen, [])
        else ({ r with hostCalls := r.hostCalls + 1 }, seen, [])
      | .halloc .. | .hfree .. | .hrealloc .. | .arenaEnter .. | .arenaExit .. =>
        ({ r with allocates := true }, seen, [])
      | .call .direct _ callee _ => (r, seen, [callee])
      | .par callee _ _ => (r, seen, [callee])
      | .block _ b | .loop _ b =>
        let (r, seen, n) := scan m fn (r, seen) b
        (r, seen, n)
      | .ite _ t e =>
        let (r, seen, n1) := scan m fn (r, seen) t
        let (r, seen, n2) := scan m fn (r, seen) e
        (r, seen, n1 ++ n2)
      | .switch _ _ as d =>
        let (r, seen, n) := scan m fn (r, seen) (as.flatMap (·.2) ++ d)
        (r, seen, n)
      | _ => (r, seen, [])
    -- what follows a `ret` or a `br` in the same list never runs: a branch goes to the end of
    -- its block or the start of its loop, never into a list (Lower leaves a `trap unreachable`
    -- after the `ret` of a `return` statement)
    if i matches .ret _ | .br _ then (r, seen, next) else
    let (r, seen, more) := scan m fn (r, seen) rest
    (r, seen, next ++ more)
end

/-- What each function contributes to a `Reach` on its own, and the functions it calls (each
once, in order of first call). Computed once per module: the obligations of a module's
functions walk the same callees again and again. -/
abbrev Scans := Std.HashMap String (Reach × List String)

def scans (m : Module) : Scans :=
  m.funcs.foldl (fun h f =>
    let (r, _, next) := scan m f.name ({}, []) f.body
    h.insertIfNew f.name (r, next.eraseDups)) {}

/-- Everything reachable from the Flow functions `roots`, breadth first. -/
partial def reachIn (t : Scans) (roots : List String) : Reach :=
  let (r, sites, funcs) := go roots.toArray 0 {} {} #[] #[]
  { r with sites := sites.toList, funcs := funcs.toList }
where
  go (work : Array String) (i : Nat) (seen : Std.HashSet String) (r : Reach)
      (sites : Array SiteRef) (funcs : Array String) : Reach × Array SiteRef × Array String :=
    match work[i]? with
    | none => (r, sites, funcs)
    | some n =>
      if seen.contains n then go work (i + 1) seen r sites funcs
      else match t.get? n with
        | none => go work (i + 1) (seen.insert n) r sites funcs
        | some (own, next) =>
          go (work ++ next) (i + 1) (seen.insert n)
            { r with allocates := r.allocates || own.allocates
                     checkPoints := r.checkPoints + own.checkPoints
                     hostCalls := r.hostCalls + own.hostCalls }
            (sites ++ own.sites) (funcs.push n)

/-- Everything reachable from the Flow functions `roots`. -/
def reach (m : Module) (roots : List String) : Reach := reachIn (scans m) roots

/-- The recursive Flow functions of `m` that are no stack check point (SPEC-v3 §2.5, §6.13):
on the native C target, a cycle made only of `@musttail` functions runs in one frame
(`CallGraph.tailBounded`; the C printer gives it no stack check), and when none of them is a
`partial fun` the group is also total (a `decreases` measure or structural recursion,
`Core.Recursion`), so the cycle neither grows the stack nor runs without end. A `partial`
`@musttail` cycle, and every cycle on wasm, JS and the interpreter (no tail calls there),
stays a check point. -/
def tailExempt (core : Core.Program) (m : Module) : Std.HashSet String :=
  if m.target != some .c then {} else
  let base (n : String) : String := if n.endsWith "$impl" then (n.dropEnd 5).toString else n
  let tb := CallGraph.tailBounded m
  let total (n : String) : Bool :=
    match core.funcs.find? (·.name == base n) with
    | some f => f.musttail && !f.isPartial && !f.recGroup.isEmpty
    | none => false
  -- a Core recursive group is all `partial` or none (`Core.Recursion`), so a component is
  -- exempt as a whole
  tb.filter total

/-- The Flow entry points of Core function `f`. A `suspend` function is its frame's
constructor and its step function (`Flow.Coro`; `f$body` for an exported one, whose own name
is the wrapper that runs the scheduler). -/
def roots (f : Core.Func) : List String :=
  let entry := [f.name, Core.implName f.name]
  if f.isSuspend then entry ++ [f.name ++ "$new", f.name ++ "$step", f.name ++ "$body$new", f.name ++ "$body$step"]
  else entry

/-- What the obligation of one `@noabort` function came to. -/
structure Verdict where
  func   : String
  strict : Bool
  ok     : Bool
  /-- The remaining trap sites (the recursive functions are counted in `checkPoints`). -/
  reach  : Reach
  /-- The line of the report. -/
  line   : String
  deriving Inhabited

/-- The verdict of every `@noabort` function of `core` on the module `m`. -/
def verdicts (core : Core.Program) (m : Module) : List Verdict :=
  let fs := core.funcs.filter (·.noabort)
  if fs.isEmpty then [] else
  let table := scans m
  let cyclic := CallGraph.recursive m
  let exempt := tailExempt core m
  fs.map fun f =>
    let r := reachIn table (roots f)
    let recs := r.funcs.filter fun n => cyclic.contains n && !exempt.contains n
    let r := { r with checkPoints := r.checkPoints + recs.length }
    let recNote := if recs.isEmpty then "" else s!"; recursive: {", ".intercalate recs}"
    let counts := s!"allocates: {if r.allocates then "yes" else "no"}, check points: {r.checkPoints}, host calls: {r.hostCalls}"
    let mk (ok : Bool) (line : String) : Verdict :=
      { func := f.name, strict := f.noabortStrict, ok, reach := r, line }
    if r.funcs.isEmpty then
      -- nothing to check is not a proof (a `suspend` function no task or entry point uses)
      mk false s!"noabort     {f.name}: FAILED (no code in this build to check)"
    else if !r.sites.isEmpty then
      let sites := r.sites.map fun s =>
        let whereAt := if s.info.pos.line == 0 then "" else s!" at {s.info.pos.line}:{s.info.pos.col}"
        s!"{s.func}: {s.reason}{whereAt}"
      mk false s!"noabort     {f.name}: FAILED (sites {"; ".intercalate sites})"
    else if f.noabortStrict then
      if r.allocates || r.checkPoints > 0 || r.hostCalls > 0 then
        mk false s!"noabort     {f.name}: FAILED (strict: {counts}{recNote})"
      else
        mk true s!"noabort     {f.name}: noabort: proven"
    else
      mk true s!"noabort     {f.name}: noabort (excluding resource, boundary and host traps): proven ({counts})"

/-- One report line per `@noabort` function, and whether every obligation holds. -/
def report (core : Core.Program) (m : Module) : List String × Bool :=
  let vs := verdicts core m
  (vs.map (·.line), vs.all (·.ok))

/-- Check every exported function (and everything reachable from it in `m`) for `--freestanding`:
zero remaining traps (including boundary/resource traps), no recursion (a stack check point:
freestanding code has no thread stack bounds to check against and no trap to take), zero heap
allocations, zero `par`/task runtime calls, and zero non-MMIO external calls. -/
def checkFreestanding (m : Module) : List String × Bool := Id.run do
  let mut errs : List String := []
  let recSet := CallGraph.recursive m
  let table := scans m
  for (_, f) in m.exports do
    let r := reachIn table [f.name]
    if !r.sites.isEmpty then
      let sites := r.sites.map fun s =>
        let whereAt := if s.info.pos.line == 0 then "" else s!" at {s.info.pos.line}:{s.info.pos.col}"
        s!"{s.func}: {s.reason}{whereAt}"
      errs := errs ++ [s!"freestanding {f.name}: remaining trap sites ({" ; ".intercalate sites})"]
    if r.allocates then
      errs := errs ++ [s!"freestanding {f.name}: heap allocation is forbidden in `--freestanding` mode"]
    let recs := r.funcs.filter recSet.contains
    unless recs.isEmpty do
      errs := errs ++ [s!"freestanding {f.name}: recursion is forbidden in `--freestanding` mode, there is no stack check (recursive: {", ".intercalate recs})"]
    if r.checkPoints > 0 then
      errs := errs ++ [s!"freestanding {f.name}: boundary/stack traps ({r.checkPoints}) are forbidden in `--freestanding` mode"]
    if r.hostCalls > 0 then
      errs := errs ++ [s!"freestanding {f.name}: external host calls ({r.hostCalls}) are forbidden in `--freestanding` mode"]
  return (errs, errs.isEmpty)

end Clever.Flow.NoAbort
