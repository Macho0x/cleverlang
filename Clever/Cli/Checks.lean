import Clever.Driver
import Clever.Flow.Checks
import Clever.Flow.InputDeps
import Clever.Util.Json

/-!
# Clever.Cli.Checks — `clever checks` (SPEC-v2 §1.9)

    clever checks F.clv [--target c|wasm] [--fn NAME] [--counts COUNTS.json] [--json] [--input]

Every trap site that survives the optimized pipeline for the target, one per line, sorted
by estimated dynamic cost when counts are given (`--counts`, from a counting build), by
static cost otherwise. Exit code 0 (1 on a compile error, 2 on a usage or IO error).

With `--input` (SPEC-v3 §1.2): only the sites whose condition depends on what the host passes
to an export (`Flow.InputDeps`), so a decoder that still traps on malformed input is visible.

The counts file is JSON: either `{"sites": [{"site": K, "count": N}, ...]}`, a bare list of
such records, or an object `{"K": N, ...}`.
-/

namespace Clever.Cli.Checks

open Clever.Util (Json)

def usage : List String :=
  ["clever checks F [--target c|wasm] [--fn NAME] [--counts COUNTS.json] [--json] [--input]"]

/-- `site ↦ count` from a counts file. -/
def parseCounts (j : Json) : Std.HashMap Nat Nat :=
  let ofRec (r : Json) : Option (Nat × Nat) := do
    let k ← (r.getObjValAs? Nat "site").toOption
    let n ← (r.getObjValAs? Nat "count").toOption
    pure (k, n)
  let recs : List Json := match j.getObjVal? "sites" with
    | .ok (.arr a) => a.toList
    | _ => match j with
      | .arr a => a.toList
      | _ => []
  if !recs.isEmpty then recs.filterMap ofRec |>.foldl (fun h (k, n) => h.insert k n) {}
  else match j with
    | .obj kvs => kvs.toList.foldl (fun h (k, v) =>
        match k.toNat?, (v.getNat?).toOption with
        | some k, some n => h.insert k n
        | _, _ => h) {}
    | _ => {}

def fmtNat (n : Nat) : String :=
  let s := toString n
  let cs := s.toList.reverse
  let groups := (List.range ((cs.length + 2) / 3)).map fun i => (cs.drop (3 * i)).take 3
  ",".intercalate ((groups.map fun g => String.mk g.reverse).reverse)

def cmdChecks (file : String) (target : Option String) (fn : Option String)
    (counts : Option String) (json : Bool) (input : Bool := false) : IO UInt32 := do
  let t ← match target.getD "c" with
    | "c" => pure Flow.Target.c
    | "wasm" => pure Flow.Target.wasm
    | s => IO.eprintln s!"clever checks: unknown target {s}"; return 2
  let src ← try Driver.loadSource file catch e => IO.eprintln s!"clever: cannot read {file}: {e}"; return 2
  let built ← match (do Driver.buildFlow (← Driver.frontend src (platform := Driver.platformOf t)) t) with
    | .ok b => pure b
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  let cnt : Option (Std.HashMap Nat Nat) ← match counts with
    | none => pure none
    | some p =>
      try
        match Json.parse (← IO.FS.readFile p) with
        | .ok j => pure (some (parseCounts j))
        | .error e => IO.eprintln s!"clever checks: {p}: {e}"; return 2
      catch e => IO.eprintln s!"clever checks: cannot read {p}: {e}"; return 2
  -- `order`: the site's place among the traps of the emitted code (functions in module
  -- order, instructions in order), which is the order of `__builtin_trap()` in the C
  let rows := (Flow.Checks.report built.module built.linear).zipIdx.map (fun (r, i) =>
    { r with order := i })
  let inputSites := if input then some (Flow.InputDeps.sites built.module) else none
  let rows := rows.filter fun r => inputSites.all (·.contains r.site)
  let rows := rows.filter fun r =>
    match fn with
    | some n => r.func == n || r.func == n ++ "$impl" || r.info.inlinedAt.contains n
    | none => true
  let dyn (r : Flow.Checks.Row) : Option Nat := cnt.map fun h => h.getD r.site 0
  let key (r : Flow.Checks.Row) : Nat := match dyn r with
    | some n => n * r.cost
    | none => r.cost
  let posKey (r : Flow.Checks.Row) : Nat := (r.info.pos.line * 100000 + r.info.pos.col) * 100000 + r.site
  let rows := rows.toArray.qsort (fun a b =>
    key a > key b || (key a == key b && posKey a < posKey b)) |>.toList
  if json then
    let recs := rows.map fun r => Json.mkObj ([
      ("site", Json.num r.site), ("file", Json.str file), ("line", Json.num r.info.pos.line),
      ("col", Json.num r.info.pos.col), ("kind", Json.str (Flow.Checks.kindName r.info.reason)),
      ("text", Json.str r.info.text), ("func", Json.str r.func),
      ("inlinedFrom", Json.arr (r.info.inlinedAt.map Json.str).toArray),
      ("cost", Json.num r.cost), ("why", Json.str r.why), ("hint", Json.str r.hint),
      ("order", Json.num r.order)] ++
      (match dyn r with
        | some n => [("count", Json.num n)]
        | none => []))
    IO.println (Json.arr recs.toArray).pretty
    return (0 : UInt32)
  let mut execs := 0
  let mut est := 0
  for r in rows do
    let via := if r.info.inlinedAt.isEmpty then "" else
      s!" (via {", ".intercalate r.info.inlinedAt.reverse})"
    IO.println s!"{file}:{r.info.pos.line}:{r.info.pos.col}  {Flow.Checks.kindName r.info.reason}  {r.info.text}   in {r.func}{via}"
    let mut costS := s!"cost {r.cost}"
    if let some n := dyn r then
      execs := execs + n
      est := est + n * r.cost
      costS := s!"cost {r.cost}/exec x {fmtNat n} = {fmtNat (n * r.cost)}"
    let hint := if r.hint.isEmpty then "" else s!" (holds under: {r.hint})"
    IO.println s!"    {costS}   kept: {r.why}{hint}"
  if cnt.isSome then
    IO.println s!"total: {rows.length} sites, {fmtNat execs} executions, est. {fmtNat est} Flow instructions"
  else
    IO.println s!"total: {rows.length} sites, static cost {fmtNat (rows.foldl (· + ·.cost) 0)} Flow instructions"
  return 0

/-- The value of option `name` and the remaining arguments. -/
def takeOpt (name : String) : List String → Option String × List String
  | a :: v :: rest =>
    if a == name then (some v, rest)
    else let (r, xs) := takeOpt name (v :: rest); (r, a :: xs)
  | xs => (none, xs)

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "checks" :: rest =>
    let (t, rest) := takeOpt "--target" rest
    let (fn, rest) := takeOpt "--fn" rest
    let (cnt, rest) := takeOpt "--counts" rest
    let json := rest.contains "--json"
    let input := rest.contains "--input"
    match rest.filter (fun a => a != "--json" && a != "--input") with
    | [file] => some (cmdChecks file t fn cnt json input)
    | _ => none
  | _ => none

end Clever.Cli.Checks
