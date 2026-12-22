import Clever.Cli.Opts
import Clever.Hash.Canon
import Clever.Trust.Report
import Clever.Sec.VerifyBin

/-!
# Clever.Cli.Trust — `clever trust`, `clever hash`, `--trust-report` (SPEC-v3 §6.1, §6.4)

    clever hash F.clv        name sha256:<code> spec sha256:<spec>, one line per definition
    clever trust F.clv [--target c|wasm] [--use-proofs M [--verify]] [--json] [--no-env]
                       [--no-opt] [--opt-off P1,..] [--check-elisions]
                       [--dit] [--no-zeroize-secrets] [--verify-bin] [--sandbox]
    clever c F.clv ... --trust-report R [--no-env]
    clever wasm F.clv -o F.wasm ... --trust-report R [--no-env]

`--trust-report R` writes the report of exactly the build the command made (same route,
manifest and optimizer options) to `R`, as JSON when `R` ends in `.json`. `clever wasm`
adds the code size of the module it linked. `--no-env` leaves out what depends on the
machine (compiler and C compiler identities, code size): the golden reports of
`tests/trust/` use it. `--target wasm` is the LLVM route (`wasm-c`, the consensus route
of SPEC-v3 §0.4), as for `clever wasm`.

Owner: `trust`.
-/

namespace Clever.Cli.Trust

open Clever.Trust

def usage : List String :=
  ["clever hash F",
   "clever trust F [--target c|wasm] [--use-proofs M [--verify]] [--json] [--no-env] [--no-opt]",
   "clever c F ... --trust-report R [--no-env]   (also clever wasm; R.json for JSON)"]

/-- The value of option `name` and the remaining arguments. -/
def takeOpt (name : String) : List String → Option String × List String
  | a :: v :: rest =>
    if a == name then (some v, rest)
    else let (r, xs) := takeOpt name (v :: rest); (r, a :: xs)
  | xs => (none, xs)

def takeFlag (name : String) (xs : List String) : Bool × List String :=
  (xs.contains name, xs.filter (· != name))

def cmdHash (file : String) : IO UInt32 := do
  let src ← try Driver.loadSource file
    catch e => IO.eprintln s!"clever: cannot read {file}: {e}"; return 2
  match Driver.frontend src with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core =>
    IO.print (Hash.render (Hash.hashProgram core))
    return 0

/-- Does `cc --print-targets` list wasm32? -/
def hasWasm32 (cc : String) : IO Bool := do
  try
    let o ← IO.Process.output { cmd := cc, args := #["--print-targets"] }
    return o.exitCode == 0 && (o.stdout.splitOn "wasm32").length > 1
  catch _ => return false

/-- The C compiler a route uses: `clever wasm`'s choice (`CLEVER_CC`, else the first clang
with wasm32), or `CC` (default `clang`) for the C route. -/
def ccOf (r : Route) : IO String := do
  match r with
  | .c => pure (((← IO.getEnv "CC").filter (· != "")).getD "clang")
  | _ =>
    if let some cc ← IO.getEnv "CLEVER_CC" then
      if cc != "" then return cc
    for cc in ["/opt/homebrew/opt/llvm/bin/clang", "/usr/local/opt/llvm/bin/clang", "clang"] do
      if ← hasWasm32 cc then return cc
    return "clang"

structure Opts where
  route    : Route := .c
  manifest : Option String := none
  /-- `--verify` (SPEC-v1 §11.4): prove everything again and compare the manifest first. -/
  verify   : Bool := false
  json     : Bool := false
  noEnv    : Bool := false
  optimize : Bool := true
  /-- The optimizer's options, the translation validator's mode included. -/
  flow     : Flow.Optimize.Options := {}
  /-- The linked output whose code size the report gives (`clever wasm -o`). -/
  output   : Option String := none
  /-- `--caps=host`, `--trap=return`, `--heap=host` (SPEC-v3 §2.4, §4.6). -/
  host     : Backend.C.HostOpts := {}

/-- Build the report of `file` for `o`. -/
def makeReport (file : String) (o : Opts) : IO (Except String String) := do
  let src ← try Driver.loadSource file
    catch e => return .error s!"clever: cannot read {file}: {e}"
  -- `targetOs()` folds as the route's build does (`Core.Platform`)
  let pf := if o.route == .c then Core.Platform.host else Core.Platform.wasm
  let core ← match Driver.frontend src o.host.caps (platform := pf) with
    | .ok c => pure c
    | .error e => return .error (Driver.formatError file e)
  -- a manifest is about the program in model mode, as `clever prove` reads it
  let lawCore := if o.host.caps then (Driver.frontend src).toOption.getD core else core
  let (proven, manifest) ← match o.manifest with
    | none => pure ([], none)
    | some m =>
      try
        let text ← IO.FS.readFile m
        if o.verify then
          if let some why ← Proof.verifyManifest file src lawCore m then
            return .error s!"clever trust: --verify: {why}"
        match Proof.accepted lawCore text src with
        | .ok ps => pure (ps, some (m, text))
        | .error e => return .error s!"clever trust: {e}"
      catch e => return .error s!"clever trust: cannot read {m}: {e}"
  let b ← match Trust.build core o.route o.optimize proven o.flow with
    | .ok b => pure b
    | .error e => return .error (Driver.formatError file e)
  let env ← if o.noEnv then pure none else some <$> envOf (← ccOf o.route) (o.route != .c)
  let size ← if o.noEnv then pure none else
    match o.output with
    | some p =>
      try
        let bytes ← IO.FS.readBinFile p
        pure ((wasmCodeSize bytes).map fun n => ("wasm code section", n))
      catch _ => pure none
    | none => pure none
  let i : Input := { file, core, route := o.route, build := b, manifest, env, size,
                     optimize := o.optimize, host := o.host, src := some src,
                     verified := o.verify }
  return .ok (report i o.json)

/-- The host-build options of a command line (SPEC-v3 §2.4, §4.6). -/
def hostOf (args : List String) : Backend.C.HostOpts :=
  { caps := args.contains "--caps=host", trapReturn := args.contains "--trap=return",
    heapHost := args.contains "--heap=host", dit := args.contains "--dit", sandbox := args.contains "--sandbox",
    zeroize := !args.contains "--no-zeroize-secrets" }

/-- `clever trust F ...`. -/
def cmdTrust (args : List String) : IO UInt32 := do
  let host := hostOf args
  let args := args.filter fun a => !["--caps=host", "--trap=return", "--heap=host", "--dit", "--no-zeroize-secrets", "--sandbox"].contains a
  let (t, args) := takeOpt "--target" args
  let (m, args) := takeOpt "--use-proofs" args
  let (off, args) := takeOpt "--opt-off" args
  let (json, args) := takeFlag "--json" args
  let (verify, args) := takeFlag "--verify" args
  let (noEnv, args) := takeFlag "--no-env" args
  let (noOpt, args) := takeFlag "--no-opt" args
  let (ce, args) := takeFlag "--check-elisions" args
  let (vbin, args) := takeFlag "--verify-bin" args
  let [file] := args
    | IO.eprintln "usage: clever trust F [--target c|wasm] [--use-proofs M] [--json] [--no-env]"
      return 2
  let some route := (t.getD "c") |> Route.ofString?
    | IO.eprintln s!"clever trust: unknown target {t.getD ""} (c, wasm)"; return 2
  let off := ((off.getD "").splitOn ",").filter (· != "")
  -- the validator's mode as the compile commands take it (SPEC-v3 §6.12)
  let tv := (← IO.getEnv "CLEVER_TV").getD "on"
  let flow := ({ checkElisions := ce, optOff := off } : Cli.Opts).flow tv
  let o : Opts := { route, manifest := m, verify, json, noEnv, optimize := !noOpt, flow, host }
  match ← makeReport file o with
  | .ok s =>
    IO.print s
    -- `--verify-bin` (SPEC-v1 §9.7): the AArch64 code of the secret functions, at -O3
    if vbin && !json then
      IO.println ""
      return ← Sec.VerifyBin.cmd file ["O3"] host.dit false
    return 0
  | .error e => IO.eprintln e; return 1

/-- `clever c|wasm ... --trust-report R`: run the compile (`k`, the rest of the command
line), then write the report of the same build to `R`. -/
def withReport (argv : List String) (k : List String → IO UInt32) : IO UInt32 := do
  let (path, rest) := takeOpt "--trust-report" argv
  let (noEnv, rest) := takeFlag "--no-env" rest
  let some path := path
    | IO.eprintln "clever: --trust-report needs a path"; return 2
  let route ← match (parseOpts rest).1.head? with
    | some "c" =>
      let o := (parseOpts rest).2
      if o.forcesLLVM then
        IO.eprintln s!"clever c {o.llvmFlag}: the trust report covers only c and wasm-c; use --backend c (or --via-c)"
        return 2
      pure Route.c
    | some "wasm" =>
      if (parseOpts rest).2.direct then
        IO.eprintln "clever wasm --direct: --trust-report needs the C route (the report covers c and wasm-c)"
        return 2
      pure Route.wasmC
    | _ => IO.eprintln "clever: --trust-report is an option of `clever c` and `clever wasm`"; return 2
  -- the report is about C: an executable is built through it
  let viaC := let o := (parseOpts rest).2; route == .c && o.exe && !o.natir
  let code ← k (if viaC then "--via-c" :: rest else rest)
  if code != 0 then return code
  let (pos, c) := parseOpts rest
  let some f := (pos.drop 1).head?
    | IO.eprintln "clever: --trust-report: no source file"; return 2
  let o : Opts := { route, manifest := c.useProofs, verify := c.verify, json := path.endsWith ".json", noEnv,
                    optimize := c.optimizes, flow := c.flow (← c.tvMode),
                    output := if route == .c then none else c.out, host := c.host }
  match ← makeReport f o with
  | .ok s => IO.FS.writeFile path s; return 0
  | .error e => IO.eprintln e; return 1

/-- Code size of a C file as the host compiler builds it: `$CC -O3 -c`, then the first column
of `size` (`text` in GNU binutils, `__TEXT` on macOS). -/
def cCodeSize (cfile : String) : IO (Except String Nat) := do
  let cc := ((← IO.getEnv "CC").filter (· != "")).getD "clang"
  let obj := cfile ++ ".budget.o"
  try
    let o ← IO.Process.output { cmd := cc, args := #["-O3", "-c", cfile, "-o", obj] }
    if o.exitCode != 0 then return .error s!"{cc} -c failed: {o.stderr}"
    let sz ← IO.Process.output { cmd := "size", args := #[obj] }
    try IO.FS.removeFile obj catch _ => pure ()
    match (sz.stdout.splitOn "\n")[1]? with
    | some l =>
      -- columns are separated by spaces (GNU) or tabs (macOS)
      match ((l.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")).head? >>= (·.toNat?) with
      | some n => return .ok n
      | none => return .error s!"cannot read `size` output: {sz.stdout}"
    | none => return .error s!"cannot read `size` output: {sz.stdout}"
  catch e => return .error s!"cannot measure the code size: {e}"

/-- `@budget(code = ..)` (SPEC-v3 §6.7): after `clever c -o F.c` or `clever wasm -o F.wasm`
(`k`, the compile), measure the code (the wasm code section; for C the object `$CC -O3 -c`
makes; for `--exe` the executable) and fail when it exceeds the program's budget. Programs without `@budget` are not
measured. -/
def checkBudget (argv : List String) (k : List String → IO UInt32) : IO UInt32 := do
  let code ← k argv
  if code != 0 then return code
  let (pos, o) := parseOpts argv
  let wasm := pos.head? == some "wasm"
  unless wasm || pos.head? == some "c" do return 0
  let some f := (pos.drop 1).head? | return 0
  let some src ← (try some <$> Driver.loadSource f catch _ => pure none) | return 0
  -- (the front end has run on `src`, or its result came from a cache; it does not run again)
  let some budget := Driver.codeBudgetOf src | return 0
  let some out := o.out
    | IO.eprintln "clever: `@budget` needs the output file (-o) to measure the code"; return 2
  let size ← if wasm then
      match wasmCodeSize (← IO.FS.readBinFile out) with
      | some n => pure (Except.ok n)
      | none => pure (.error "no code section in the wasm module")
    else if o.exe then pure (.ok (← IO.FS.readBinFile out).size)
    else if o.llvm then pure (.error "LLVM code budgets require --exe")
    else cCodeSize out
  match size with
  | .error e => IO.eprintln s!"clever: @budget: {e}"; return 2
  | .ok n =>
    let what := if wasm then "wasm code section" else if o.exe then "executable" else "C object text"
    if n > budget then
      IO.eprintln s!"clever: code size {n} B ({what}) exceeds the budget of {budget} B (@budget, SPEC-v3 §6.7)"
      return 1
    IO.eprintln s!"code size {n} B ({what}), budget {budget} B"
    return 0

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | ["hash", file] => some (cmdHash file)
  | "trust" :: rest => some (cmdTrust rest)
  | _ => none

end Clever.Cli.Trust
