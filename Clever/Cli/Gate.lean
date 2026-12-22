import Clever.Tools.ProveRun
import Clever.Tools.SourceMap
import Clever.Trust.CScan
import Clever.Trust.WasmScan
import Clever.Trust.SourceScan
import Clever.Cli.Trust

/-!
# Clever.Cli.Gate — `clever gate` (SPEC-v3 §6.14)

    clever gate F.clv [-o receipt.json] [--json] [--declassify FILE] [--write-declassify]
                      [--allow CHECK,..] [--wasm-route c|direct] [--cache DIR] [--stamp]

One command for "is this program in the state it claims": every check below on one build of
`F`, and a JSON receipt of what each came to. The build is the one `clever c` / `clever wasm`
makes with `--use-proofs` and the laws this run proved; the receipt has the SHA-256 of the C
and of the wasm, so a file made by those commands can be matched with it.

Each check is **pass**, **fail**, **not-applicable** (the program has nothing it is about) or
**not-run** (a tool is missing, or the compiler refuses the target). `fail` and `not-run`
refuse the program unless `--allow CHECK` names the check; the receipt then says so, and
the verdict is `pass-relaxed`. A program to which none of `noabort`, `prove` and `c-traps`
applies has the verdict `nothing-checked`, which refuses too.

Exit codes: 0 `pass` or `pass-relaxed`; 4 the gate refuses; 1 compile error; 2 usage or I/O.

The receipt is deterministic: no times, no paths of this machine (`--stamp` adds both), the
same bytes for the same sources, compiler and tools. What it does not cover is listed in it
(`not_checked`).

Owner: `gate`.
-/

namespace Clever.Cli.Gate

open Clever.Trust
open Clever.Tools

def usage : List String :=
  ["clever gate F [-o receipt.json] [--json] [--declassify FILE] [--write-declassify] [--allow CHECK,..] [--wasm-route c|direct] [--cache DIR] [--stamp]"]

/-- The checks, in the order they run. -/
def checkIds : List String :=
  ["noabort", "prove", "axioms", "c-traps", "c-heap", "wasm-imports", "wasm-unreachable",
   "unsafe", "sorry", "axiom", "declassify"]

inductive Status where
  | pass | fail | notApplicable | notRun
  deriving BEq, Inhabited

def Status.text : Status → String
  | .pass => "pass" | .fail => "fail" | .notApplicable => "not-applicable" | .notRun => "not-run"

/-- One place a check is about. -/
structure Place where
  file : String := ""
  line : Nat := 0
  col  : Nat := 0
  what : String
  deriving Inhabited

def Place.json (p : Place) : J := .obj [("file", .str p.file), ("line", .num p.line),
  ("col", .num p.col), ("what", .str p.what)]

def Place.text (p : Place) : String :=
  (if p.file.isEmpty then "" else if p.line == 0 then s!"{p.file}: " else
    if p.col == 0 then s!"{p.file}:{p.line}: " else s!"{p.file}:{p.line}:{p.col}: ") ++ p.what

structure Check where
  id      : String
  status  : Status
  /-- How many things the check counted against the program. -/
  count   : Nat := 0
  summary : String
  places  : List Place := []
  /-- More facts for the receipt. -/
  extra   : List (String × J) := []
  deriving Inhabited

structure Opts where
  out      : Option String := none
  json     : Bool := false
  expect   : Option String := none
  write    : Bool := false
  allow    : List String := []
  route    : String := "c"
  cache    : Option String := none
  stamp    : Bool := false

def compilerVersion : String := "0.4.1"

/-- What every check needs. -/
structure Env where
  file  : String
  src   : String
  files : List SrcFile
  core  : Core.Program

/-- A position of the program's text as a place. -/
def Env.place (e : Env) (p : Clever.Pos) (what : String) : Place :=
  if p.line == 0 then { what } else
  match locate e.files p with
  | some (f, q) => { file := f.label, line := q.line, col := q.col, what }
  | none => { what }

/-! ## Proofs -/

def proveChecks (e : Env) (run : Except String ProveRun) : List Check :=
  match run with
  | .error m =>
    [{ id := "prove", status := .notRun, summary := s!"the prover did not run: {m}" },
     { id := "axioms", status := .notRun, summary := "the prover did not run" }]
  | .ok r =>
    let place (n : Proof.Entry) (what : String) : Place :=
      let pos : Option Clever.Pos := match ensuresOf n, invariantOf n with
        | some (f, k), _ => ((e.core.findFunc? f).bind (·.ensures[k]?)).map (·.pos)
        | _, some (f, k) => ((e.core.findFunc? f).bind (·.loopInvs[k]?)).map (·.pos)
        | _, _ => (e.core.findLaw? n.name).map (·.pos)
      e.place (pos.getD {}) what
    let open_ := r.entries.filter (!isProvenEntry ·)
    let prove : Check :=
      if r.entries.isEmpty then
        { id := "prove", status := .notApplicable, summary := "the program has no law, ensures or invariant" }
      else if open_.isEmpty then
        { id := "prove", status := .pass, summary := s!"{r.entries.length} of {r.entries.length} laws proven" }
      else { id := "prove", status := .fail, count := open_.length
             summary := s!"{open_.length} of {r.entries.length} laws are not proven"
             places := open_.map fun n => place n s!"{n.name}: {n.status}" }
    -- kernel axioms were resolved by the prover (`Proof.kernelDeps`)
    let foreign (n : Proof.Entry) : List String :=
      n.axioms.filter fun a => !Proof.kernelAxioms.contains a && !Proof.isKernelAxiom a
    let bad := r.entries.filter fun n => isProvenEntry n && !(foreign n).isEmpty
    let axs := (r.entries.flatMap (·.axioms)).eraseDups.mergeSort (· ≤ ·)
    let ax : Check :=
      if r.entries.all (!isProvenEntry ·) then
        { id := "axioms", status := .notApplicable, summary := "no law is proven" }
      else if bad.isEmpty then
        { id := "axioms", status := .pass
          summary := "no proof rests on an axiom other than propext, Classical.choice and Quot.sound" }
      else { id := "axioms", status := .fail, count := bad.length
             summary := s!"{bad.length} proofs rest on other axioms"
             places := bad.map fun n => place n s!"{n.name}: {", ".intercalate (foreign n)}" }
    [prove, { ax with extra := [("used", .arr (axs.map .str))] }]

/-! ## Code -/

def noabortCheck (e : Env) (m : Except String Flow.Module) : Check :=
  if e.core.funcs.all (!·.noabort) then
    { id := "noabort", status := .notApplicable, summary := "no function is declared @noabort" }
  else match m with
  | .error x => { id := "noabort", status := .notRun, summary := s!"no C build: {x}" }
  | .ok m =>
    let vs := Flow.NoAbort.verdicts e.core m
    let bad := vs.filter (!·.ok)
    let strict := (vs.filter (·.strict)).length
    let pos (f : String) : Clever.Pos := ((e.core.findFunc? f).map (·.pos)).getD {}
    let why (v : Flow.NoAbort.Verdict) : List Place :=
      if !v.reach.sites.isEmpty then
        v.reach.sites.map fun s => e.place s.info.pos s!"{v.func}: {s.reason} in {s.func}"
      else [e.place (pos v.func) s!"{v.func}: strict, but allocates: {v.reach.allocates}, check points: {v.reach.checkPoints}, host calls: {v.reach.hostCalls}"]
    let counts := s!"{strict} strict, {vs.length - strict} plain (resource, boundary and host traps excluded)"
    if bad.isEmpty then
      { id := "noabort", status := .pass, summary := s!"{vs.length} obligations hold on the C build: {counts}"
        extra := [("strict", .num strict), ("plain", .num (vs.length - strict))] }
    else { id := "noabort", status := .fail, count := bad.length
           summary := s!"{bad.length} of {vs.length} @noabort obligations fail ({counts})"
           places := bad.flatMap why
           extra := [("strict", .num strict), ("plain", .num (vs.length - strict))] }

/-- Trap and heap identifiers of the emitted C (`Trust.CScan`). `m` is the module the C was
printed from, for the positions of the trap sites. -/
def cChecks (e : Env) (m : Flow.Module) (c : Except String String) : List Check :=
  if m.exports.isEmpty then
    let why := "the program has no export, so no C code is entered from outside"
    [{ id := "c-traps", status := .notApplicable, summary := why },
     { id := "c-heap", status := .notApplicable, summary := why }]
  else match c with
  | .error x =>
    [{ id := "c-traps", status := .notRun, summary := s!"no C: {x}" },
     { id := "c-heap", status := .notRun, summary := s!"no C: {x}" }]
  | .ok text =>
    -- the heap runtime is printed into the file; its traps are the heap's
    let runtime := Backend.C.heapRuntime
    let (own, hasRuntime) := match text.splitOn runtime with
      | [_] => (text, false)
      | parts => (("\n".intercalate (List.replicate ((runtime.splitOn "\n").length) "")).intercalate parts, true)
    let traps := Clever.Trust.CScan.occurrences own Clever.Trust.CScan.trapIdents
    let heap := Clever.Trust.CScan.occurrences text Clever.Trust.CScan.heapIdents
    let r := Flow.NoAbort.reach m (m.exports.map (·.2.name))
    let byName (xs : List Clever.Trust.CScan.Ident) : String := Clever.Trust.countBy (xs.map (·.name))
    let fns := s!"{r.funcs.length} functions reachable from {m.exports.length} exports"
    let t : Check :=
      if traps.isEmpty then { id := "c-traps", status := .pass, summary := s!"0 trap sites ({fns})" }
      else { id := "c-traps", status := .fail, count := traps.length
             summary := s!"{traps.length} trap sites in the C: {byName traps} ({fns})"
             places := (r.sites.map fun s => e.place s.info.pos s!"{s.reason} in {s.func}") ++
               (traps.map fun i => { file := "emitted C", line := i.line, what := i.name }) }
    let t := if hasRuntime then { t with summary := t.summary ++ "; the heap runtime's own traps are under c-heap" } else t
    let h : Check :=
      if heap.isEmpty then { id := "c-heap", status := .pass, summary := s!"0 heap identifiers ({fns})" }
      else { id := "c-heap", status := .fail, count := heap.length
             summary := s!"{heap.length} heap identifiers in the C: {byName heap}" ++
               (if hasRuntime then s!"; the heap runtime has {(Clever.Trust.CScan.occurrences runtime Clever.Trust.CScan.trapIdents).length} traps of its own" else "")
             places := heap.map fun i => { file := "emitted C", line := i.line, what := i.name } }
    [t, h]

/-! ## Wasm -/

/-- The module `clever wasm` makes (`Main.cmdWasmViaC`, `cmdWasmDirect`) and what made it. -/
def buildWasm (e : Env) (route : String) (proven : List (String × Nat × String)) :
    IO (Except String (ByteArray × List (String × J))) := do
  if route == "direct" then
    let built : Except String ByteArray := do
      let m ← Driver.toFlowWasmDirect e.core true proven {}
      Backend.WasmDirect.emit m
    return built.map fun b => (b, [("route", J.str "direct (Clever's emitter)")])
  let csrc : Except String String := do
    Backend.C.emitCWith .wasm32 (← Driver.toFlowWasmC e.core true proven {}) false {}
  match csrc with
  | .error m => return .error m
  | .ok csrc =>
    let cc ← Cli.Trust.ccOf .wasmC
    unless ← Cli.Trust.hasWasm32 cc do
      return .error "no clang with the wasm32 target (set CLEVER_CC, or use --wasm-route direct)"
    let opt := match ← IO.getEnv "CLEVER_WASM_CFLAGS" with
      | some s => (s.splitOn " ").filter (· != "")
      | none => Driver.wasmCOptFlags
    let dir ← IO.FS.createTempDir
    try
      IO.FS.writeFile (dir / "gate.c") csrc
      let args := Driver.wasmCFlags ++ Driver.wasmCExtraFlags csrc ++ opt ++
        ["-x", "c", "gate.c", "-o", "gate.wasm"]
      let r ← IO.Process.output { cmd := cc, args := args.toArray, cwd := some dir }
      if r.exitCode != 0 then
        return .error s!"{baseName cc} failed (exit {r.exitCode}): {(r.stderr.splitOn "\n").headD ""}"
      let ver ← IO.Process.output { cmd := cc, args := #["--version"] }
      return .ok (← IO.FS.readBinFile (dir / "gate.wasm"),
        [("route", .str "c (wasm32 C, clang/LLVM)"), ("cc", .str (((ver.stdout.splitOn "\n").headD "").trimAscii.toString)),
         ("flags", .str (" ".intercalate opt))])
    catch x => return .error s!"cannot run {baseName cc}: {x}"
    finally IO.FS.removeDirAll dir

def wasmChecks (hasExports : Bool) (w : Except String ByteArray) : List Check :=
  let both (st : Status) (why : String) : List Check :=
    [{ id := "wasm-imports", status := st, summary := why },
     { id := "wasm-unreachable", status := st, summary := why }]
  if !hasExports then both .notApplicable "the program has no export, so no wasm code is entered from outside"
  else match w with
  | .error m => both .notRun s!"no wasm: {m}"
  | .ok bytes =>
    match Clever.Trust.WasmScan.scan bytes with
    | .error m => both .notRun s!"the wasm reader stopped: {m}"
    | .ok r =>
      let live := r.unreachable.filter (·.reachable)
      let dead := r.unreachable.length - live.length
      let fns := s!"{r.reachable} of {r.functions} functions reachable"
      let imports : Check :=
        if r.imports.isEmpty then { id := "wasm-imports", status := .pass, summary := "0 imports" }
        else { id := "wasm-imports", status := .fail, count := r.imports.length
               summary := s!"{r.imports.length} imports"
               places := r.imports.map fun (n, k) => { file := "wasm", what := s!"{n} ({k})" } }
      let unreachable : Check :=
        if live.isEmpty then
          { id := "wasm-unreachable", status := .pass
            summary := s!"0 reachable `unreachable` ({fns}; {dead} in dead code)" }
        else { id := "wasm-unreachable", status := .fail, count := live.length
               summary := s!"{live.length} `unreachable` not known to be dead ({fns}; {dead} more in dead code)"
               places := live.map fun u => { file := "wasm", what := s!"{r.nameOf u.func}, byte {u.offset}" } }
      let bytes : List (String × J) := [("bytes", .num bytes.size)]
      [{ imports with extra := bytes }, { unreachable with extra := bytes }]

/-! ## Source words -/

def wordCheck (e : Env) (id : String) (w : Except String Clever.Trust.SourceScan.FileWords) : Check :=
  match w with
  | .error m => { id, status := .notRun, summary := m }
  | .ok w =>
    let hits := w.hits.filter (·.word == id)
    let files := s!"{e.files.length} files"
    if hits.isEmpty then { id, status := .pass, summary := s!"0 `{id}` in {files}" }
    else { id, status := .fail, count := hits.length, summary := s!"{hits.length} `{id}` in {files}"
           places := hits.map fun h => { file := h.file, line := h.pos.line, col := h.pos.col, what := s!"in {h.decl}" } }

/-! ## declassify -/

def dirOf (file : String) : System.FilePath := ((file : System.FilePath).parent).getD "."

/-- The expectation next to the entry. -/
def findExpect (file : String) : IO (Option String) := do
  let dir := dirOf file
  let stem := ((file : System.FilePath).fileStem).getD "entry"
  for p in [dir / s!"{stem}.declassify.expect", dir / "declassify.expect",
            dir / "tests" / "declassify.expect", dir / ".." / "tests" / "declassify.expect"] do
    if ← p.pathExists then return some p.toString
  -- an entry in a module of a package with modules: the package's tests/
  if let some (root, _) ← Clever.Pkg.srcRootOf dir then
    let p := root / "tests" / "declassify.expect"
    if ← p.pathExists then return some p.toString
  return none

/-- The lines of an expectation: no blank lines, no `#` comments. -/
def expectLines (text : String) : List String :=
  ((text.splitOn "\n").map (·.trimAscii.toString)).filter fun l => !l.isEmpty && !l.startsWith "#"

/-- The inventory (`FILE FUNCTION COUNT`): the tokens of the sources, and every function the
secrecy checker saw a `declassify` in that they do not name (the prelude's). -/
def declassifyInventory (e : Env) (w : Clever.Trust.SourceScan.FileWords) : Except String (List String) := do
  let rows := Clever.Trust.SourceScan.inventory w.declassify
  let (_, reps) ← Core.Secrecy.checkWithReport (← Core.Elab.elabProgram (← Driver.parse e.src))
  let named := w.declassify.map fun h => (h.decl.splitOn ".").getLastD h.decl
  -- `pkg::file::f`, an instance `f<T>`, an extension function `T$f`
  let parts (n : String) : List String := ((((n.splitOn "::").getLastD n).splitOn "<").headD n).splitOn "$"
  let extra := reps.filter fun r => !r.declassify.isEmpty && !(parts r.name).any named.contains
  return rows ++ extra.map fun r => s!"(compiled) {r.name} {r.declassify.length}"

def declassifyCheck (e : Env) (o : Opts) (w : Except String Clever.Trust.SourceScan.FileWords) :
    IO (Check × List String) := do
  match (do declassifyInventory e (← w) : Except String (List String)) with
  | .error m => return ({ id := "declassify", status := .notRun, summary := m }, [])
  | .ok inv =>
    let found ← match o.expect with
      | some p => pure (some p)
      | none => findExpect e.file
    if o.write then
      -- an entry below src/ (a package with modules): the package's tests/, beside src/
      let base ← match ← Clever.Pkg.srcRootOf (dirOf e.file) with
        | some (root, _) => pure root
        | none => pure (dirOf e.file)
      let path := found.getD (base / "tests" / "declassify.expect").toString
      if let some d := (path : System.FilePath).parent then IO.FS.createDirAll d
      IO.FS.writeFile path (String.join (inv.map (· ++ "\n")))
      IO.eprintln s!"wrote {path}"
    let found ← if o.write then
        (match o.expect with | some p => pure (some p) | none => findExpect e.file)
      else pure found
    let places (lines : List String) (pre : String) : List Place := lines.map fun l => { what := pre ++ l }
    match found with
    | some p =>
      let text ← try IO.FS.readFile p
        catch x => return ({ id := "declassify", status := .notRun, summary := s!"cannot read the expectation: {x}" }, inv)
      let want := expectLines text
      if want.isEmpty && inv.isEmpty then
        return ({ id := "declassify", status := .notApplicable, summary := "no `declassify`, none expected" }, inv)
      if want == inv then
        return ({ id := "declassify", status := .pass, summary := s!"{inv.length} functions declassify, as expected" }, inv)
      let new := inv.filter (!want.contains ·)
      let gone := want.filter (!inv.contains ·)
      let why := if new.isEmpty && gone.isEmpty then "the order of the lines differs from the expectation"
        else s!"{new.length} lines are not in the expectation, {gone.length} lines of it are not in the program"
      return ({ id := "declassify", status := .fail, count := max 1 (new.length + gone.length)
                summary := s!"{why} (after a review: --write-declassify)"
                places := places new "not expected: " ++ places gone "missing: " }, inv)
    | none =>
      if inv.isEmpty then
        return ({ id := "declassify", status := .notApplicable, summary := "no `declassify`" }, inv)
      return ({ id := "declassify", status := .fail, count := inv.length
                summary := s!"{inv.length} functions declassify and there is no expectation; after a review, write tests/declassify.expect with --write-declassify"
                places := places inv "not expected: " }, inv)

/-! ## The receipt -/

/-- What no check is about. -/
def notChecked : List String :=
  ["the C compiler, the linker, the CPU and the wasm engine (`clever trust` lists the trusted base)",
   "traps and allocations of external functions and of the host",
   "wasm traps other than `unreachable` (a division, a memory access out of bounds)",
   "the compiler's prelude and runtime as source (they are part of the compiler)",
   "that a law says what is meant: `clever mutate` shows what the laws leave open",
   "side channels beyond the secrecy rules (`clever secrets` lists them)"]

def receipt (e : Env) (o : Opts) (checks : List Check) (run : Except String ProveRun)
    (inv : List String) (verdict : String) (compiler : String)
    (c : Except String String) (w : Except String ByteArray) (wasmTool : List (String × J))
    (stamp : List (String × J)) : J :=
  let sha (s : String) : J := .str s!"sha256:{Proof.Sha256.hexOfString s}"
  let relaxed (c : Check) : Bool :=
    o.allow.contains c.id && (c.status == .fail || c.status == .notRun)
  let laws := match run with
    | .error _ => []
    | .ok r => r.entries.map fun n => J.obj [
        ("name", .str n.name), ("kind", .str n.kind),
        ("function", match n.function with | some f => .str f | none => .null),
        ("status", .str n.status), ("axioms", .arr (n.axioms.map .str)), ("message", .str n.message)]
  .obj ([
    ("schema", .str "clever-trust-receipt/1"),
    ("verdict", .str verdict),
    ("relaxed", .arr ((checks.filter relaxed).map (.str ·.id))),
    ("entry", .str (baseName e.file)),
    ("sources", .arr (e.files.map fun f => .obj [("file", .str f.label), ("sha256", sha f.text)])),
    ("core", .str s!"sha256:{Hash.programHash (Hash.hashProgram e.core)}"),
    ("compiler", .obj [("version", .str compilerVersion), ("sha256", .str s!"sha256:{compiler}"),
      ("lean", .str Lean.versionString)]),
    ("proofs", .obj [
      ("lean", match run with | .ok r => .str r.lean | .error _ => .null),
      ("lean_verdicts", .str (if o.cache.isSome then "read from a cache where it has them" else "checked by Lean in this run")),
      ("kernel_verdicts", .str "checked by Clever's kernel in this run")]),
    ("c", .obj [("built", .bool c.toOption.isSome), ("sha256", match c with | .ok t => sha t | .error _ => .null)]),
    ("wasm", .obj ([("built", .bool w.toOption.isSome),
      ("sha256", match w with | .ok b => .str s!"sha256:{Proof.Sha256.hex b}" | .error _ => .null)] ++ wasmTool)),
    ("checks", .arr (checks.map fun c => .obj ([
      ("id", .str c.id), ("status", .str c.status.text), ("relaxed", .bool (relaxed c)),
      ("count", .num c.count), ("summary", .str c.summary),
      ("places", .arr (c.places.map (·.json)))] ++ c.extra))),
    ("laws", .arr laws),
    ("declassify", .arr (inv.map .str)),
    ("not_checked", .arr (notChecked.map .str))] ++ stamp)

/-- `clever gate F`. -/
def cmdGate (file : String) (o : Opts) : IO UInt32 := do
  if let some a := o.allow.find? (!checkIds.contains ·) then
    IO.eprintln s!"clever gate: --allow {a}: no such check ({", ".intercalate checkIds})"
    return 2
  unless ["c", "direct"].contains o.route do
    IO.eprintln s!"clever gate: --wasm-route {o.route}: c or direct"
    return 2
  let src ← try Driver.loadSource file catch x => IO.eprintln s!"clever: cannot read {file}: {x}"; return 2
  let core ← match Driver.frontend src with
    | .ok c => pure c
    | .error x => IO.eprintln (Driver.formatError file x); return 1
  let e : Env := { file, src, files := sourceFiles file src, core }
  -- the proofs, then the build they license
  let run : Except String ProveRun ← try
      pure (.ok (← proveProgram src core (o.cache.getD "out/proof-cache") o.cache.isNone))
    catch x => pure (.error (toString x))
  let proven := match run with
    | .ok r => (Proof.accepted core (Proof.manifestText r.lean file r.entries (Proof.sourceHash src)) src).toOption.getD []
    | .error _ => []
  let built := (Driver.buildFlow core .c true proven).map (·.module)
  let c : Except String String := do Backend.C.emitCWith .native (← built) false {}
  let hasExports := core.funcs.any (·.isExport)
  let wasm ← if hasExports then
      (try buildWasm e o.route proven catch x => pure (.error (toString x)))
    else pure (.error "no export")
  let w := wasm.map (·.1)
  let words := Clever.Trust.SourceScan.scan e.files src
  let (dc, inv) ← declassifyCheck e o words
  let cs := match built with
    | .ok m => cChecks e m c
    | .error x => [{ id := "c-traps", status := .notRun, summary := s!"no C build: {x}" },
                   { id := "c-heap", status := .notRun, summary := s!"no C build: {x}" }]
  let checks := [noabortCheck e built] ++ proveChecks e run ++ cs ++ wasmChecks hasExports w ++
    ["unsafe", "sorry", "axiom"].map (wordCheck e · words) ++ [dc]
  let open_ := checks.filter fun c => c.status == .fail || c.status == .notRun
  let refused := open_.filter (!o.allow.contains ·.id)
  let decided := checks.any fun c => c.status != .notApplicable && ["noabort", "prove", "c-traps"].contains c.id
  let verdict := if !refused.isEmpty then "fail" else if !decided then "nothing-checked"
    else if !open_.isEmpty then "pass-relaxed" else "pass"
  let code : UInt32 := if verdict == "pass" || verdict == "pass-relaxed" then 0 else 4
  let compiler ← Clever.Trust.fileSha (← IO.appPath).toString
  let stamp ← if !o.stamp then pure [] else do
    let d ← try pure (← IO.Process.output { cmd := "date", args := #["-u", "+%Y-%m-%dT%H:%M:%SZ"] }).stdout.trimAscii.toString
      catch _ => pure ""
    pure [("stamp", J.obj [("time", .str d), ("entry", .str (← IO.FS.realPath file).toString),
      ("directory", .str (← IO.currentDir).toString)])]
  let r := receipt e o checks run inv verdict compiler c w ((wasm.toOption.map (·.2)).getD []) stamp
  if let some p := o.out then
    if let some d := (p : System.FilePath).parent then
      unless d.toString.isEmpty do IO.FS.createDirAll d
    IO.FS.writeFile p (r.render ++ "\n")
  if o.json then IO.println r.render
  else
    let pad (s : String) (n : Nat) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')
    for c in checks do
      let st := c.status.text ++ (if open_.any (·.id == c.id) && o.allow.contains c.id then " (allowed)" else "")
      IO.println s!"{pad c.id 18}{pad st 18}{c.summary}"
      if c.status == .fail then
        for p in c.places.take 10 do IO.println s!"    {p.text}"
        if c.places.length > 10 then IO.println s!"    ({c.places.length - 10} more in the receipt)"
    IO.println s!"gate: {verdict}"
    unless refused.isEmpty do
      IO.println s!"refused by: {", ".intercalate (refused.map (·.id))}"
    if let some p := o.out then IO.println s!"wrote {p}"
  return code

partial def parse (o : Opts) : List String → Option (Opts × List String)
  | [] => some (o, [])
  | "-o" :: p :: rest => parse { o with out := some p } rest
  | "--json" :: rest => parse { o with json := true } rest
  | "--declassify" :: p :: rest => parse { o with expect := some p } rest
  | "--write-declassify" :: rest => parse { o with write := true } rest
  | "--allow" :: a :: rest =>
    parse { o with allow := o.allow ++ (a.splitOn ",").filter (· != "") } rest
  | "--wasm-route" :: r :: rest => parse { o with route := r } rest
  | "--cache" :: d :: rest => parse { o with cache := some d } rest
  | "--stamp" :: rest => parse { o with stamp := true } rest
  | a :: rest =>
    if a.startsWith "-" then none
    else (parse o rest).map fun (o, ps) => (o, a :: ps)

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "gate" :: rest => some <| match parse {} rest with
    | some (o, [file]) => cmdGate file o
    | _ => do
      IO.eprintln s!"usage: {usage.headD ""}"
      IO.eprintln s!"checks: {", ".intercalate checkIds}"
      return 2
  | _ => none

end Clever.Cli.Gate
