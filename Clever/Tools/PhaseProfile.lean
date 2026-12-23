import Clever.Driver

/-!
# Clever.Tools.PhaseProfile — where `clever c` spends its time

`lake exe phase-profile F.clv [--opt-off P1,P2] [--top N]` runs the `clever c` pipeline
(`Driver.buildFlow` for the C target, then `Backend.C.emitCWith`) step by step and prints
the time of each phase: the front end, Lower, every step of `Optimize.optimizeFunc` per
function, the scheduler, Legalize and the C printer, with each function's size (Flow
instructions, `Optimize.cost`) after lowering and after optimization, and the C size.

It mirrors `Optimize.optimizeFunc` step by step (a change there must be copied here) and
checks that its module equals the one `buildFlow` makes, so a drifted copy is reported,
not timed. Timings are wall clock of one run; run it on a quiet machine.

Owner: optimizer (a measuring tool; nothing in the compiler depends on it).
-/

open Clever Clever.Flow

namespace Clever.Tools.PhaseProfile

/-- Run `f ()` and return its result and the elapsed milliseconds. -/
def timed {α : Type} (f : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  pure (r, (t1 - t0).toFloat / 1.0e6)

/-- Milliseconds with one decimal. -/
def ms0 (x : Float) : String :=
  let t := (x * 10).round.toUInt64.toNat
  s!"{t / 10}.{t % 10}"

/-- This process's resident set size in MB (via `ps`), for the progress lines. -/
def rssMB : IO Nat := do
  let pid ← IO.Process.getPID
  let out ← IO.Process.output { cmd := "ps", args := #["-o", "rss=", "-p", toString pid] }
  pure ((out.stdout.trimAscii.toString.toNat?.getD 0) / 1024)

/-- A progress line on stderr: the phase just finished, its time and the RSS now. -/
def progress (what : String) (t : Float) : IO Unit := do
  IO.eprintln s!"[phase-profile] {what}: {ms0 t} ms, rss {← rssMB} MB"

def ms (x : Float) : String :=
  let t := (x * 10).round.toUInt64.toNat
  s!"{t / 10}.{t % 10}"

def pad (n : Nat) (s : String) : String :=
  if s.length ≥ n then s else "".pushn ' ' (n - s.length) ++ s

def padR (n : Nat) (s : String) : String :=
  if s.length ≥ n then s else s.pushn ' ' (n - s.length)

/-- One function's row: name, size after Lower, size after Optimize, and per step ms. -/
structure Row where
  name   : String
  before : Nat
  after  : Nat
  steps  : Array (String × Float)

def Row.total (r : Row) : Float := r.steps.foldl (fun a (_, t) => a + t) 0

/-- `Optimize.optimizeFunc` for the C target, step by step (keep in step with it). -/
def profileFunc (m : Module) (opts : Optimize.Options) (sites : Array Site) (f : Func)
    (kept : Optimize.ParamSets) (vkept : Validate.ParamUse) (ix : Optimize.FuncIx) :
    IO (Func × Array Site × Row) := do
  let open_ := Optimize.Options.on opts
  let facts : Optimize.Facts := { boolSelect := false, useFacts := open_ "facts" }
  let foldFunc := fun (facts : Optimize.Facts) (f : Func) =>
    if open_ "fold" then (Optimize.foldFunc facts f).1 else f
  let mut steps : Array (String × Float) := #[]
  let before := Optimize.cost f.body
  let ((body, st), t) ← timed fun _ => (Optimize.inlineAlways ix 64 f.body).run
    { locals := f.locals, next := f.nextLocalId, sites, alwaysMax := opts.inlineCap }
  steps := steps.push ("inlineAlways", t)
  let pre0 := f
  let inlAlways := st.log.toList
  let f := { f with body := st.hoisted ++ body, locals := st.locals }
  let ((body, st), t) ← timed fun _ => if open_ "inline" then (Optimize.inlineBody ix 2 f.body).run
      { locals := f.locals, next := f.nextLocalId, budget := 4000, sites := st.sites,
        keep := opts.inlineKeep, copied := st.copied }
    else (f.body, { st with log := #[] })
  steps := steps.push ("inline", t)
  let sites := st.sites
  let inlBody := st.log.toList
  let f := { f with body, locals := st.locals }
  let pre := f
  let (f, t) ← timed fun _ => foldFunc facts f
  steps := steps.push ("fold1", t)
  let (f, t) ← timed fun _ => Optimize.prune f
  steps := steps.push ("prune1", t)
  let ((f, cert), t) ← timed fun _ => if open_ "promote" then Optimize.promoteCert f else (f, [])
  steps := steps.push ("promote", t)
  let ((f, shadowC, shadowHeads), t) ← timed fun _ =>
    if open_ "shadow" then Optimize.shadowCert kept f else (f, [], [])
  steps := steps.push ("shadow", t)
  let (f, t) ← timed fun _ => Optimize.prune (foldFunc facts f)
  steps := steps.push ("fold2", t)
  let ((f, linSites, decided), t) ← timed fun _ => if opts.linear && open_ "linear" then
      let r := Linear.runFunc f opts.checkElisions (branches := open_ "decide")
      (r.func, r.removed.map (·.1), r.decided) else (f, [], 0)
  steps := steps.push ("linear", t)
  -- the optimizer drops this step for a function whose validation fails or that would keep a
  -- check; the comparison with `clever c` in `run` would show it
  let decide := decided > 0 && open_ "decide"
  let (d, ks) := if decide then Linear.guardDecided sites.size f else (f, [])
  let whole := Optimize.withoutGhost (Linear.dropDecided f)
  let f := if decide then Linear.takeDecided opts.checkElisions d else Linear.dropDecided f
  let (f, t) ← timed fun _ => Optimize.prune (foldFunc facts { f with body := stripGhost f.body })
  steps := steps.push ("fold3", t)
  let (f, t) ← timed fun _ => if open_ "fold" then Optimize.dropZeroFills f else f
  steps := steps.push ("zeroFills", t)
  let callees : Module := { m with funcs := st.copied.filterMap ix.find? }
  let (_, t) ← timed fun _ => Validate.verdict pre0 pre (if decide then whole else f)
    { cert := cert ++ shadowC, linSites, module := some callees, inlAlways, inlBody,
      kept := vkept.kept, written := vkept.written, shadows := shadowC.map (·.1), shadowHeads }
  steps := steps.push ("validate", t)
  let (_, t) ← timed fun _ => if decide then
      let d := Optimize.withoutGhost (Linear.dropDecided d)
      (Validate.verdict d d f { linSites := ks, kept := vkept.kept, written := vkept.written }).ok
    else true
  steps := steps.push ("validDecide", t)
  pure (f, sites, { name := f.name, before, after := Optimize.cost f.body, steps })

def run (file : String) (off : List String) (top : Nat) : IO UInt32 := do
  let src ← Driver.loadSource file
  let opts : Optimize.Options := { off, sched := !off.contains "sched" }
  let (core, tFront) ← timed fun _ => Driver.frontend src
  let core ← match core with
    | .ok c => pure c
    | .error e => IO.eprintln e; return 1
  progress "front" tFront
  let core := { core with concSeed := opts.seed }
  let (lowered, tLower) ← timed fun _ =>
    Flow.Lower.lowerProgramWith core (opts.on "expand") false true []
  let (m, _) ← match lowered with
    | .ok r => pure r
    | .error e => IO.eprintln e; return 1
  progress "lower" tLower
  let ((m, _), tSwitch) ← timed fun _ => Optimize.switchFoldModule opts m
  progress "switch" tSwitch
  let vkept := Validate.paramUse m
  let ix := Optimize.FuncIx.of m
  let mut rows : Array Row := #[]
  let mut funcs : Array Func := #[]
  let mut sites := m.sites
  let (kept, tKept) ← timed fun _ => if opts.on "shadow" then Optimize.paramSets m else ({} : Optimize.ParamSets)
  for f in m.funcs do
    let (g, s, row) ← profileFunc m opts sites f kept vkept ix
    sites := s
    funcs := funcs.push g
    rows := rows.push row
    if row.total > 2000 then progress s!"optimize {row.name} ({row.before} → {row.after})" row.total
  let m := { m with funcs := funcs.toList, sites }
  progress "optimize" (rows.foldl (fun a r => a + r.total) 0)
  let (sm, tSched) ← timed fun _ => if opts.sched then Flow.Sched.run m else pure (m, [])
  let m ← match sm with
    | .ok (m, _) => pure m
    | .error e => IO.eprintln e; return 1
  let (lm, tLegal) ← timed fun _ => Flow.Legalize.legalize .c m true
  let m ← match lm with
    | .ok m => pure m
    | .error e => IO.eprintln e; return 1
  let (c, tEmit) ← timed fun _ => Backend.C.emitCWith .native m false {}
  let c ← match c with
    | .ok c => pure c
    | .error e => IO.eprintln e; return 1
  -- the copy above must make what `clever c` makes
  match Driver.compileC src true [] opts with
  | .ok c' => unless c' == c do
      IO.eprintln "phase-profile: warning: the profiled pipeline no longer matches `clever c` (update profileFunc)"
  | .error e => IO.eprintln e; return 1
  let names := (rows[0]?.map (·.steps.map (·.1))).getD #[]
  let sum (k : String) : Float := rows.foldl (fun a r =>
    a + ((r.steps.find? (·.1 == k)).map (·.2)).getD 0) 0
  let tOpt := rows.foldl (fun a r => a + r.total) 0
  IO.println s!"{file}: {(c.splitOn "\n").length - 1} lines, {c.utf8ByteSize} bytes of C"
  IO.println s!"phase ms: front {ms tFront}  lower {ms tLower}  optimize {ms tOpt}  sched {ms tSched}  legalize {ms tLegal}  emitC {ms tEmit}"
  IO.println ("optimize ms by step: " ++ " ".intercalate (names.toList.map fun k => s!"{k} {ms (sum k)}") ++
    s!" (kept parameters, once per module: {ms tKept})")
  IO.println ""
  IO.println (padR 32 "function" ++ pad 8 "lowered" ++ pad 8 "optim" ++ pad 9 "total" ++
    String.join (names.toList.map fun k => pad 13 k))
  let sorted := rows.qsort (fun a b => a.total > b.total)
  for r in sorted.toList.take top do
    IO.println (padR 32 r.name ++ pad 8 (toString r.before) ++ pad 8 (toString r.after) ++ " " ++
      pad 9 (ms r.total) ++ String.join (r.steps.toList.map fun (_, t) => pad 13 (ms t)))
  return 0

end Clever.Tools.PhaseProfile

def main (args : List String) : IO UInt32 := do
  let rec opts (xs : List String) (off : List String) (top : Nat) (file : Option String) :
      Option (String × List String × Nat) :=
    match xs with
    | "--opt-off" :: p :: rest => opts rest (off ++ (p.splitOn ",").filter (· != "")) top file
    | "--top" :: n :: rest => opts rest off (n.toNat?.getD top) file
    | f :: rest => opts rest off top (some f)
    | [] => file.map (·, off, top)
  match opts args [] 15 none with
  | some (f, off, top) => Clever.Tools.PhaseProfile.run f off top
  | none =>
    IO.eprintln "usage: phase-profile F.clv [--opt-off P1,P2] [--top N]"
    return 2
