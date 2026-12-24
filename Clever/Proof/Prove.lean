import Clever.Driver
import Clever.Proof.Key
import Clever.Proof.DepKey
import Clever.Flow.NoAbort
import Clever.Kernel.FromCore
import Clever.Kernel.Script
import Clever.Proof.Tactic.BV
import Clever.Proof.Tactic.Script
import Clever.Proof.Tactic.Rec
import Clever.Proof.Tactic.RecFile

/-!
# Clever.Proof.Prove — `clever prove` (SPEC-v1 §11.4, §11.5)

`prove` runs Lean on the model and writes the proof manifest. The verdict is not read from
Lean's output: `tools/proof_audit.lean`, which never imports the model, loads the compiled
model and reports per law whether it is a theorem of its own `L.stmt` and which axioms it
uses, and any declaration the proof text added.

`prove` is the whole of it as a function, from a checked program to verdicts with an open proof
cache (`Cache`); it prints and writes nothing but the cache. `cmdProve` is the command.

The trust report (`clever trust`) moved to `Clever/Trust/Report.lean` (SPEC-v3 §6.1).
-/

namespace Clever.Proof

open Clever.Backend.LeanModel (ModelParts LawPart modelParts)

def kernelAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]
def nativeAxioms : List String := ["Lean.ofReduceBool", "Lean.trustCompiler"]

private def stripQuotes (s : String) : String :=
  (s.replace "«" "").replace "»" ""

/-- The guarded axioms of `pure extern` contracts (SPEC-v3 §4.7): must start with the exact
prefix `<Model>.extern.` AND name an actual `pure extern` declared in `core` with an unproved
`ensures` clause at index `k`. -/
def isExternAxiom (core : Core.Program) (a : String) : Bool :=
  let pfx := s!"{modelName}.extern."
  if !a.startsWith pfx then false
  else
    let rest := (a.drop pfx.length).toString
    match rest.splitOn ".ensures_" with
    | [fnName, kStr] =>
      match kStr.toNat? with
      | some k =>
        if toString k != kStr then false
        else
          let cleanFn := stripQuotes fnName
          let direct := core.funcs.any fun f =>
            f.isExtern && f.isPure && f.existsProof.isNone && k < f.ensures.length &&
              (f.name == fnName || stripQuotes f.name == cleanFn)
          if direct then true
          else
            match Backend.LeanModel.buildEnv (Backend.LeanModel.modelProgram core) modelName with
            | .ok (env, _) =>
              core.funcs.any fun f =>
                f.isExtern && f.isPure && f.existsProof.isNone && k < f.ensures.length &&
                  stripQuotes (env.gname f.name) == cleanFn
            | .error _ => false
      | none => false
    | _ => false

/-- Status of a law from the audit's axiom list (§11.4). A law that rests on extern
contracts is `proven (assuming extern.f.ensures_k, ...)`, never plain `proven`. -/
def statusOfCore (axioms : List String) (core : Core.Program := {}) : String :=
  let ext := axioms.filter (isExternAxiom core)
  if !ext.isEmpty && !axioms.contains "sorryAx" &&
      (axioms.filter (!isExternAxiom core ·)).all kernelAxioms.contains then
    let pfx := s!"{modelName}.extern."
    let names := ext.map fun a => "extern." ++ (a.drop pfx.length).toString
    s!"proven (assuming {", ".intercalate names})"
  else if axioms.contains "sorryAx" then "failed"
  else if axioms.all kernelAxioms.contains then "proven"
  else if axioms.all (fun a => kernelAxioms.contains a || nativeAxioms.contains a) then "proven-native"
  else "failed"

def isKernelAxiom (a : String) : Bool := a.startsWith s!"{modelName}.kernel."

/-- The law a kernel axiom stands for (`Model.kernel.round.ensures_0` ↦ `round.ensures_0`). -/
def kernelAxiomLaw (a : String) : String := (a.drop (modelName.length + 8)).toString

/-- Status of a law from the audit's axiom list (§11.4). The axioms `kernel.L` of laws proven
by Clever's kernel (SPEC-v3 §9.3) are allowed here; `kernelDeps` then requires that the
kernel proved each of them in this run. -/
def statusOf (axioms : List String) (core : Core.Program := {}) : String :=
  statusOfCore (axioms.filter (!isKernelAxiom ·)) core

/-- The proof text of an entry (a law or an `ensures` clause). -/
def proofTextOf (core : Core.Program) (e : Entry) : Option String :=
  if e.kind == "law" then (core.findLaw? e.name).bind (·.proof)
  else match e.function with
    | some f => (core.findFunc? f).bind fun fn =>
        ((e.name.splitOn ".ensures.").getLast?.bind (·.toNat?)).bind fun k =>
          (fn.ensures[k]?).bind (·.proof)
    | none => none

/-- Post-audit cross-kernel verification and global DAG check over Lean and Clever kernel
dependencies:
1. Maps every `Model.kernel.<lean>` axiom to its Clever law name using `parts.laws` (the
   exact LeanModel name mapping, never string-replacing `.ensures.`).
2. Requires every `Model.kernel.*` axiom used by a Lean-proven law to correspond to a law
   that Clever's kernel actually proved in this run.
3. Enforces acyclicity (strict DAG) over the combined Lean + Clever kernel dependency graph
   so no circular proof across kernels can ever be accepted. -/
def kernelDeps (core : Core.Program) (parts : ModelParts) (entries : List Entry) : List Entry := Id.run do
  let leanToClever : List (String × String) :=
    parts.laws.map fun l => (stripQuotes l.lean, l.name)
  let resolveKernel (k : String) : Option String :=
    leanToClever.lookup (stripQuotes k)
  let invScriptDeps (e : Entry) : List String :=
    if e.kind != "invariant" then []
    else match e.function, (e.name.splitOn ".invariant.").getLast?.bind (·.toNat?) with
      | some f, some idx =>
        match (core.findFunc? f).bind (·.loopInvs[idx]?) with
        | some li =>
          ([li.start, li.step].filterMap id).flatMap fun t =>
            match Kernel.parseScript t with
            | .ok ts => Kernel.scriptLaws ts
            | .error _ => []
        | none => []
      | _, _ => []
  -- Step 1: validate Lean laws' `Model.kernel.*` axioms against exact LeanModel mapping
  let mut checked : List Entry := []
  for e in entries do
    let ks := (e.axioms.filter isKernelAxiom).map kernelAxiomLaw
    if ks.isEmpty || !e.status.startsWith "proven" || isKernelStatus e.status then
      checked := checked ++ [e]
    else
      let mut resolved : List String := []
      let mut bad : List String := []
      for k in ks do
        match resolveKernel k with
        | some cn =>
          if entries.any fun d => d.name == cn && isKernelStatus d.status then
            resolved := resolved ++ [cn]
          else bad := bad ++ [cn]
        | none => bad := bad ++ [k]
      if bad.isEmpty then
        checked := checked ++ [{ e with message := s!"uses {", ".intercalate resolved} (clever kernel)" }]
      else
        let msg := s!"uses {", ".intercalate bad}, which the Clever kernel did not prove"
        checked := checked ++ [{ e with status := "failed", message := msg }]
  -- Step 2: global DAG check over combined Lean (kernel.* axioms) + Clever kernel (script lemmas)
  let depsOf (e : Entry) : List String :=
    if isKernelStatus e.status then
      if e.kind == "invariant" then invScriptDeps e
      else match Kernel.route (proofTextOf core e) with
        | .ok (.clever ts) => Kernel.scriptLaws ts
        | _ => []
    else if e.status.startsWith "proven" then
      ((e.axioms.filter isKernelAxiom).map kernelAxiomLaw).filterMap resolveKernel
    else []
  let entryMap : Std.HashMap String Entry :=
    checked.foldl (fun m e => m.insert e.name e) {}
  let hasCycleOrBadDep (start : String) : Option String := Id.run do
    -- DFS tracking active path for cycle detection and checking all reachable deps are proven
    let mut visited : Std.HashSet String := {}
    let mut stack : List (String × List String) := [(start, [start])]
    while !stack.isEmpty do
      let (cur, path) := stack.head!
      stack := stack.tail
      let some ce := entryMap.get? cur | continue
      for d in depsOf ce do
        if path.contains d then
          return some s!"circular proof dependency: {" -> ".intercalate (path ++ [d])}"
        match entryMap.get? d with
        | some de =>
          if !de.status.startsWith "proven" then
            return some s!"depends on unproven or failed law {d}"
          if !visited.contains d then
            visited := visited.insert d
            stack := (d, path ++ [d]) :: stack
        | none => pure ()
    return none
  return checked.map fun e =>
    if !e.status.startsWith "proven" then e
    else match hasCycleOrBadDep e.name with
      | some why => { e with status := "failed", message := why }
      | none => e

/-- The error when a law needs Lean and Lean cannot be run. -/
def leanNotFound (why : String) : String :=
  s!"lean not found: {why}. `clever prove` runs Lean {Lean.versionString} (the version this \
  clever was built with) on the laws it has no cached result for. Install it with elan \
  (`elan toolchain install leanprover/lean4:v{Lean.versionString}`: clever finds it in elan's \
  toolchains), or set CLEVER_LEAN to a lean executable. Laws whose results are in the cache need no Lean."

/-- `leanVersion?`, or the error `leanNotFound`. -/
def leanVersion : IO String := do
  match ← leanVersion? with
  | .ok v => pure v
  | .error why => throw (IO.userError (leanNotFound why))

/-- What `leanBinary` answered in this process, by the command it asked. -/
initialize leanBinaryMemo : IO.Ref (List (String × String)) ← IO.mkRef []

/-- The Lean executable itself (not elan's proxy, which picks a toolchain by working
directory): `<lean --print-prefix>/bin/lean`, resolved where `clever` runs. Asked once per
process. -/
def leanBinary : IO String := do
  let cmd ← leanCmd
  if let some b := (← leanBinaryMemo.get).lookup cmd then return b
  let o ← IO.Process.output { cmd, args := #["--print-prefix"] }
  let pre := o.stdout.trimAscii.toString
  let bin := if o.exitCode == 0 && !pre.isEmpty then s!"{pre}/bin/lean" else cmd
  leanBinaryMemo.modify ((cmd, bin) :: ·)
  return bin

/-- Compile `dir/Model.lean` to `dir/Model.olean`; returns Lean's diagnostics. Lean wants
the file inside its working directory, so it runs in `dir`. -/
def compileModel (dir : System.FilePath) : IO String := do
  let o ← IO.Process.output {
    cmd := ← leanBinary, args := #["-o", "Model.olean", "Model.lean"], cwd := some dir,
    env := ← Toolchain.leanEnv }
  pure (o.stdout ++ o.stderr)

/-- Lines `(line, message)` of the errors in Lean's output for `Model.lean`. -/
def errorLines (out : String) : List (Nat × String) :=
  (out.splitOn "\n").filterMap fun l =>
    match l.splitOn "Model.lean:" with
    | _ :: rest :: _ =>
      match rest.splitOn ": error" with
      | loc :: msg :: _ =>
        ((loc.splitOn ":").headD "").toNat?.map fun n =>
          (n, ((msg.splitOn ": ").drop 1 |> ": ".intercalate).trimAscii.toString)
      | _ => none
    | _ => none

/-- What Lean says about a model: the laws whose proofs failed (with the first error), the
audit's lines for the laws `laws` (Clever name, Lean name), and the declarations proof text
added (`EXTRA`). A law that fails is replaced by `sorry` so that the rest can be audited; an
error outside every proof is a compiler bug.

The model and its skeleton (every proof a `sorry`) are compiled at the same time, each in its
own directory: elaborating proof text can run code, and the skeleton is what the audit measures
the model against. The audit script is this compiler's own (`auditText`), written only once
both are done, and run outside the user's working directory. -/
def runModel (parts : ModelParts) (laws : List (String × String)) :
    IO (List (String × String) × List String × List String) :=
  IO.FS.withTempDir fun real => IO.FS.withTempDir fun skel => do
  let text := parts.render
  IO.FS.writeFile (real / "Model.lean") text
  if let some keep ← IO.getEnv "CLEVER_KEEP_MODEL" then IO.FS.writeFile keep text
  IO.FS.writeFile (skel / "Model.lean") (parts.render true)
  -- (asked for once, before both need it)
  discard leanBinary
  let skelT ← IO.asTask (compileModel skel) .dedicated
  let compiled : IO (List (String × String)) := do
    let out ← compileModel real
    -- attribute errors to laws by position: a theorem's text runs to the next theorem
    let lines := text.splitOn "\n"
    let starts := laws.filterMap fun (n, lean) =>
      (lines.findIdx? (·.startsWith s!"theorem {lean} :")).map fun i => (i + 1, n)
    let lawAt (n : Nat) : Option String :=
      (starts.filter (·.1 ≤ n)).getLast?.map (·.2)
    let mut failed : List (String × String) := []
    for (n, msg) in errorLines out do
      match lawAt n with
      | some l => unless failed.any (·.1 == l) do failed := failed ++ [(l, s!"line {n}: {msg}")]
      | none =>
        throw (IO.userError s!"the Lean model does not check outside any proof (line {n}: {msg}); this is a compiler bug")
    -- laws that failed are replaced by `sorry`, so that the rest can be audited
    unless failed.isEmpty do
      let bad := failed.map (·.1)
      let laws2 := parts.laws.map fun (l : LawPart) =>
        if bad.contains l.name then { l with unproved := true } else l
      IO.FS.writeFile (real / "Model.lean") ({ parts with laws := laws2 } : ModelParts).render
      let out2 ← compileModel real
      unless (errorLines out2).isEmpty do
        throw (IO.userError s!"the Lean model still fails after removing the failing proofs:\n{out2}")
    return failed
  let r ← compiled.toBaseIO
  -- (the skeleton's process ends before its directory goes)
  let outS ← IO.wait skelT
  let failed ← IO.ofExcept r
  let outS ← IO.ofExcept outS
  unless (errorLines outS).isEmpty do
    throw (IO.userError s!"the Lean model does not check (compiler bug):\n{outS}")
  IO.FS.withTempDir fun auditDir => do
    let script := auditDir / "proof_audit.lean"
    IO.FS.writeFile script (← auditText)
    -- the Lean that compiled the model, whatever the directory: the script asks for its
    -- sysroot, which elan's `lean` on `PATH` would answer by working directory
    let bin : System.FilePath := ← leanBinary
    let sysroot := if bin.isAbsolute then bin.parent.bind (·.parent) else none
    let audit ← IO.Process.output {
      cmd := bin.toString
      cwd := some auditDir
      env := (← Toolchain.leanEnv) ++
        (sysroot.map fun r => ("LEAN_SYSROOT", some r.toString)).toArray
      args := #["--run", script.toString, real.toString, skel.toString] ++
        (laws.map fun (_, lean) => s!"{modelName}.{lean}").toArray }
    let alines := audit.stdout.splitOn "\n"
    let extras := alines.filterMap fun l =>
      if l.startsWith "EXTRA " then some (l.drop 6).toString else none
    if audit.exitCode != 0 then
      throw (IO.userError s!"proof audit failed: {audit.stderr}")
    pure (failed, alines, extras)

/-! ## The scope of a run: the target's own laws

`clever prove F` checks the laws of `F`'s own package by default, not those of the prelude
and of the other packages the build reaches (`impl Eq for I32`, `std`'s impls: 80-odd laws
for any file that names `Eq` or `Ord`), which are checked where they are written;
`--all-deps` checks every one. Only laws of impls are ever outside: a top-level law of
another file is not part of the program (`Pkg.Resolve`), and `ensures` clauses and loop
invariants are always decided. A law is outside when its name is an impl's, `Tr.l<H>`, and
neither the trait `Tr` nor the head `H` names a declaration of the target's package (nor is
the impl written there). What cannot be read is inside: a wrong guess costs time, never a
law of the target. -/

/-- The trait part and the head of an impl's law name `Tr.l<H>` (`Codec<Scale>.roundtrip<U32>`:
`Codec<Scale>` and `U32`); `none` for any other name. -/
def implLawParts? (n : String) : Option (String × String) := Id.run do
  let cs := n.toList.toArray
  unless cs.size > 0 && cs[cs.size - 1]! == '>' do return none
  let mut depth : Nat := 0
  let mut opening : Option Nat := none
  for k in [0:cs.size] do
    let i := cs.size - 1 - k
    if cs[i]! == '>' then depth := depth + 1
    else if cs[i]! == '<' then
      depth := depth - 1
      if depth == 0 then
        opening := some i
        break
  let some i := opening | return none
  let segs := (String.ofList (cs.extract 0 i).toList).splitOn "."
  if segs.length < 2 then return none
  return some (".".intercalate segs.dropLast, String.ofList (cs.extract (i + 1) (cs.size - 1)).toList)

/-- The identifiers of a type or trait text, each without its package (`eq::R` is `R`). -/
def scopeIdents (s : String) : List String := Id.run do
  let mut out : List String := []
  let mut cur := ""
  for c in s.toList ++ [' '] do
    if c.isAlphanum || c == '_' || c == ':' then cur := cur.push c
    else
      if !cur.isEmpty then out := ((cur.splitOn "::").getLastD cur) :: out
      cur := ""
  return out.filter (· != "")

/-- The names a declaration of the target's package declares that an impl's law can be about. -/
partial def scopeDeclNames : Syntax.Decl → List String
  | .module _ n _ ds => n :: ds.flatMap scopeDeclNames
  | .data d => [d.name]
  | .enum d => [d.name]
  | .trait d => [d.name]
  | .inst d => [d.name]
  | .typeAlias _ n _ => [n]
  | _ => []

/-- Which laws are the target's (see above): from the files of the entry's package in the
program's source `src` (`Pkg.segments`; the whole text of a program of one file). Every law
when a file does not parse. -/
def targetScope (src : String) : String → Bool := Id.run do
  let texts : List String :=
    if Pkg.isCombined src then
      let (segs, _) := Pkg.segments src
      match segs.find? (·.isEntry) with
      | some e => (segs.filter (·.pkg == e.pkg)).map (·.text)
      | none => [src]
    else [src]
  -- the first identifier of a trait or type text (`Codec<Scale>`: `Codec`; `eq::R`: `R`)
  let lead (s : String) : String := (scopeIdents s).getLastD ""
  let mut names : Std.HashSet String := {}
  let mut impls : List (String × String) := []
  for t in texts do
    let parsed : Except String Syntax.Program := do
      let toks ← Syntax.Lexer.tokenize t
      let (_, rest) ← Syntax.Parse.Packages.splitHeader toks
      let (rest, _) ← Syntax.Parse.Packages.stripModifiers rest
      Syntax.Parser.parseTokens rest
    let .ok prog := parsed | return fun _ => true
    for d in prog.decls do
      names := (scopeDeclNames d).foldl (·.insert ·) names
      if let .impl i := d then
        -- (a head that is not a plain name matches every head of the trait)
        let head := match i.head with
          | .named _ x | .app _ x _ => lead x
          | _ => "*"
        impls := (lead i.trait, head) :: impls
  return fun n => match implLawParts? n with
    | none => true
    | some (tr, h) =>
      (scopeIdents tr ++ scopeIdents h).any names.contains ||
        impls.any fun (t, x) => t == lead tr && (x == "*" || x == lead h)

/-- The laws a run with `scope` decides: those in it, every law with nothing to prove (listed
`unproven` as before, at no cost), and, transitively, the laws their proofs name (Lean's, and
the lemmas of Clever's scripts, by name; for `Eq.l<H>` proven by `clever_eq_laws`, the
`Eq.lawful<H>` it uses without naming; the full-model rerun of `checkLawsWithParts` catches
any other use of a law cut out). Independent of the cache, so a manifest lists the same laws whatever it
holds. The `ensures` proofs and loop invariant scripts, always decided, are roots too. -/
def decidedLaws (core : Core.Program) (parts : ModelParts) (scope : String → Bool) :
    Std.HashSet String := Id.run do
  -- (a law Clever's kernel proves is `unproved` in the model too: it has something to prove)
  let mut r : Std.HashSet String := parts.laws.foldl (fun s l =>
    if (l.unproved && !l.kernel) || l.kind != "law" || scope l.name then s.insert l.name else s) {}
  if r.size == parts.laws.length then return r
  let has (hay needle : String) : Bool := !needle.isEmpty && (hay.splitOn needle).length > 1
  let names (txt : String) (d : LawPart) : Bool :=
    has txt d.name || has txt d.lean || has txt (stripQuotes d.lean)
  let rootTexts := core.funcs.flatMap fun f =>
    f.ensures.filterMap (·.proof) ++ f.loopInvs.flatMap fun li => [li.start, li.step].filterMap id
  let textOf (l : LawPart) : String :=
    "\n".intercalate (l.proof ++ (((core.findLaw? l.name).bind (·.proof)).toList))
  -- `clever_eq_laws` proves `Eq.l<H>` from `Eq.lawful<H>`, which it does not name
  let lawfulOf (l : LawPart) (txt : String) : String :=
    match implLawParts? l.name with
    | some ("Eq", h) => if has txt "clever_eq_laws" then s!"Eq.lawful<{h}>" else ""
    | _ => ""
  let mut todo : List String := rootTexts ++ (parts.laws.filter (r.contains ·.name)).map fun l =>
    let t := textOf l
    t ++ "\n" ++ lawfulOf l t
  while !todo.isEmpty do
    let txt := todo.head!
    todo := todo.tail
    for d in parts.laws do
      if !r.contains d.name && names txt d then
        r := r.insert d.name
        let t := textOf d
        todo := (t ++ "\n" ++ lawfulOf d t) :: todo
  return r

/-- Check every law of `core` with Lean and the audit. Returns the Lean version, manifest
entries, whether Lean was started, the emitted `ModelParts` and the laws' keys, and the names of
the laws whose verdict came from the cache. `withShared`: also from the shared cache (for a run
that licenses nothing). `scope`: the laws to decide (`decidedLaws`); the others are cut out of
the model like cached ones and have no entry. -/
def checkLawsWithParts (core : Core.Program) (cache : Cache) (withShared : Bool := false)
    (scope : String → Bool := fun _ => true) :
    IO (String × List Entry × Bool × ModelParts × List Keyed × List String) := do
  let parts ← match modelParts core modelName with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  -- the laws this run decides; the keys are those of the whole model
  let decided := decidedLaws core parts scope
  let inRun (k : Keyed) : Bool := decided.contains k.law.name
  -- Fast path: if every law is unproved or discharged by Clever's kernel, never start Lean.
  if parts.laws.all (fun l => l.unproved || !decided.contains l.name) then
    let ver := Lean.versionString
    let ks := (keys ver parts).filter inRun
    let entries := ks.map fun k =>
      { name := k.law.name, kind := k.law.kind, function := k.law.function, key := k.key,
        status := "unproven", axioms := [], message := "" : Entry }
    return (ver, entries, false, parts, ks, [])
  -- without a runnable Lean the cache is still read, under the version clever was built
  -- with (its results were checked by that Lean); a law missing from it then needs Lean
  let found ← cache.leanVersion
  let ver := match found with
    | .ok v => v
    | .error _ => Lean.versionString
  let ksAll := keys ver parts
  let entryOf (k : Keyed) (status : String) (axioms : List String) (message : String := "") : Entry :=
    { name := k.law.name, kind := k.law.kind, function := k.law.function, key := k.key,
      status, axioms, message }
  -- what each verdict depends on (`DepKey`): `none` without a fingerprint
  let dksAll : List (Option DepKey.LeanKey) := match cache.off, cache.fingerprint.get with
    | false, some fp => DepKey.leanKeys fp ver cache.audit.get parts
    | _, _ => ksAll.map fun _ => none
  let (ks, dks) := ((ksAll.zip dksAll).filter (inRun ·.1)).unzip
  let refused (k : Keyed) : Bool := DepKey.setsDebugOption ("\n".intercalate k.law.proof)
  -- unproved laws need no Lean; the others may be in the cache
  let mut cached : List (Option Entry) := []
  for (k, dk?) in ks.zip dks do
    if k.law.unproved then cached := cached ++ [some (entryOf k "unproven" [])]
    -- (refused unread: cut out of the model below, so a proof that uses it rests on `sorry`)
    else if refused k then
      cached := cached ++ [some (entryOf k "failed" []
        "proof text sets a `debug.*` option, which can switch off Lean's checks")]
    else
      let hit ← match dk? with
        | none => pure none
        | some dk =>
          match ← cache.get? "lean" dk.fine withShared with
          | some v => pure (some v)
          | none => if dk.fineIsWhole then pure none else cache.get? "lean" dk.whole withShared
      cached := cached ++ [match hit with
        | some { entries := [e], .. } =>
          if e.name == k.law.name && e.kind == k.law.kind then some (entryOf k e.status e.axioms e.message)
          else none
        | _ => none]
  let hits := (ks.zip cached).filterMap fun (k, c?) =>
    if c?.isSome && !k.law.unproved && !refused k then some k.law.name else none
  if cached.all (·.isSome) then return (ver, cached.filterMap id, false, parts, ks, hits)
  if let .error why := found then throw (IO.userError (leanNotFound why))
  -- Slice `Model.lean` to keep only uncached Lean proofs and their transitive proven dependencies
  -- so already-cached independent Lean theorems are not re-elaborated.
  let cachedProven : Std.HashSet String :=
    (ks.zip cached).foldl (fun s (k, c?) =>
      match c? with
      | some e => if !k.law.unproved && e.status.startsWith "proven" then s.insert k.law.name else s
      | none => s) {}
  let mut keepProofs : Std.HashSet String :=
    (ks.zip cached).foldl (fun s (k, c?) =>
      match c? with
      | none => s.insert k.law.name
      | some _ => if k.law.early && cachedProven.contains k.law.name then s.insert k.law.name else s) {}
  let hasSubstr (hay needle : String) : Bool :=
    !needle.isEmpty && (hay.splitOn needle).length > 1
  let mut changed := true
  while changed do
    changed := false
    for (u, ui) in parts.laws.zipIdx do
      if keepProofs.contains u.name then
        let txt := "\n".intercalate u.proof
        for (d, di) in parts.laws.zipIdx do
          if di < ui && !d.unproved && !d.kernel && !keepProofs.contains d.name &&
              cachedProven.contains d.name then
            if hasSubstr txt d.lean || hasSubstr txt (stripQuotes d.lean) then
              keepProofs := keepProofs.insert d.name
              changed := true
  let slicedParts : ModelParts := { parts with
    laws := parts.laws.map fun l =>
      if l.unproved || l.kernel || keepProofs.contains l.name then l
      else { l with unproved := true } }
  -- every law of the model, decided or not: the audit allows the declarations each one's
  -- proof adds (`L._simp_1_1`), and the full-model rerun below elaborates all of them
  let lawNames := ksAll.map fun k => (k.law.name, k.law.lean)
  let (failed0, alines0, extras0) ← runModel slicedParts lawNames
  -- A proof may use a cut-out law without naming it (`clever_eq_laws` builds `Eq.lawful$T`):
  -- in the sliced model it then rests on `sorry` and fails, which says nothing about the law.
  -- So a law decided in this run that fails, or whose axioms have `sorryAx`, is decided again
  -- on the model with every proof; only that verdict is reported or cached.
  let sliced := parts.laws.any fun l => !(l.unproved || l.kernel || keepProofs.contains l.name)
  let fresh := (ks.zip cached).filterMap fun (k, c?) =>
    if c?.isNone && !k.law.unproved then some k.law else none
  let suspect := fresh.any fun l =>
    failed0.any (·.1 == l.name) ||
      match alines0.find? (·.startsWith s!"LAW {modelName}.{l.lean} ") with
      | some line =>
        let rest := (line.drop s!"LAW {modelName}.{l.lean} ".length).toString
        !rest.startsWith "ok" || (rest.splitOn "sorryAx").length > 1
      | none => true
  let (failed, alines, extras) ← if sliced && suspect then runModel parts lawNames
    else pure (failed0, alines0, extras0)
  let mut entries : List Entry := []
  let mut toCache : List (DepKey.LeanKey × Keyed × Entry) := []
  for ((k, c?), dk?) in (ks.zip cached).zip dks do
    match c? with
    | some e => entries := entries ++ [e]
    | none =>
      let e :=
        if k.law.unproved then entryOf k "unproven" []
        else if (failed.find? (·.1 == k.law.name)).isSome then
          let msg := ((failed.find? (·.1 == k.law.name)).map (·.2)).getD ""
          entryOf k "failed" [] msg
        else if !extras.isEmpty then
          -- proof text must not declare anything: nothing in this model is trusted then
          entryOf k "failed" [] s!"proof text adds declaration {extras.headD ""}"
        else
          let pfx := s!"LAW {modelName}.{k.law.lean} "
          match alines.find? (·.startsWith pfx) with
          | some l =>
            let rest := (l.drop pfx.length).toString
            if rest.startsWith "ok" then
              let axioms := ((rest.drop 2).toString.splitOn " ").filter (· != "")
              let st := statusOf axioms core
              entryOf k st axioms
                (if st == "failed" then s!"axioms: {" ".intercalate axioms}" else "")
            else entryOf k "failed" [] (rest.drop 4).toString
          | none => entryOf k "failed" [] "not reported by the audit"
      entries := entries ++ [e]
      if let some dk := dk? then
        unless k.law.unproved do toCache := toCache ++ [(dk, k, e)]
  -- cache what was freshly decided by Lean (`DepKey`: what may be kept under which key)
  for (dk, k, e) in toCache do
    if e.status == "failed" then
      -- (an opaque proof may have missed the proofs cut out of this run's model)
      if (hits.isEmpty || !dk.fineIsWhole) && extras.isEmpty &&
          DepKey.deterministicFailure ("\n".intercalate k.law.proof) e.message then
        cache.put "lean" dk.whole { entries := [e] }
    else if DepKey.coversAxioms modelName dk e.axioms then
      cache.put "lean" dk.fine { entries := [e] }
    else cache.put "lean" dk.whole { entries := [e] }
  pure (ver, entries, true, parts, ks, hits)

/-- Check every law of `core` with Lean and the audit. Returns the manifest entries and
whether Lean was started. -/
def checkLaws (core : Core.Program) (cacheDir : System.FilePath) (verify : Bool) :
    IO (String × List Entry × Bool) := do
  let cache ← Cache.openDir (some cacheDir.toString) (off := verify)
  let (ver, entries, ranLean, _) ← checkLawsWithParts core cache
  pure (ver, entries, ranLean)

/-- The kernel translation of an entry's statement. -/
def kernelLaw (core : Core.Program) (e : Entry) : Except String Kernel.FromCore.KLaw :=
  if e.kind == "law" then
    match core.findLaw? e.name with
    | some l => Kernel.FromCore.law core l
    | none => .error s!"unknown law {e.name}"
  else match e.function with
    | some f => match (e.name.splitOn ".ensures.").getLast?.bind (·.toNat?) with
      | some k => Kernel.FromCore.ensuresLaw core f k
      | none => .error s!"bad ensures name {e.name}"
    | none => .error s!"bad ensures name {e.name}"

/-- The type of a kernel parameter as Clever source. -/
def kernelTySrc : Kernel.Ty → String
  | .bool => "Bool"
  | .bv w => s!"U{w}"

/-- Translate a Clever expression over the parameters `ps` of a law of `src` (the tactics'
arguments, SPEC-v3 §9.3): the program is elaborated again with the law
`law clever_kernel_expr(ps): (e) == (e)` appended, and the left operand of its claim is the
term. An expression that may trap is refused. `elab_` reads a program's text (see
`kernelEntries`). -/
def elabKernelExpr (src : String) (ps : List (String × Kernel.Ty)) (e : String)
    (elab_ : String → Except String Core.Program := (Driver.frontend ·)) :
    IO (Except String Kernel.FromCore.KT) := do
  let name := "clever_kernel_expr"
  let bs := ", ".intercalate (ps.map fun (n, t) => s!"{n}: {kernelTySrc t}")
  let text := src ++ s!"\nlaw {name}({bs}): ({e}) == ({e})\n"
  match elab_ text with
  | .error err => return .error ((err.splitOn "\n").headD err)
  | .ok core =>
    let core := Core.Hints.erase core
    let some l := core.findLaw? name | return .error "the expression did not elaborate"
    match Kernel.FromCore.law core l with
    | .error m => return .error m
    | .ok kl =>
      match kl.claim with
      | .cmp (w := w) .eq a _ => return .ok ⟨.bv w, a⟩
      | .beq a _ => return .ok ⟨.bool, a⟩
      | _ => return .error "the expression may trap (a lemma argument or a case must not)"

def recExprPrefix : String := "clever_kernel_expr_"

/-- The expression arguments of a script (`use L(e, ..)`, `exact L(e, ..)`, `cases e`,
`induction decreasing e`). -/
def scriptExprs (ts : List Kernel.Tactic) : List String :=
  (ts.flatMap fun t => match t with
    | .use _ as => as
    | .exact _ (some as) => as
    | .cases e => [e]
    | .induction spec => if spec.startsWith "decreasing " then [(spec.drop 11).toString] else []
    | _ => []).eraseDups

/-- The text of a law's parameter list in the source (`law NAME(..)`). -/
def lawParamText (src : String) (name : String) : Option String := do
  let pre := s!"law {name}("
  let parts := src.splitOn pre
  let rest ← parts[1]?
  let mut depth := 1
  let mut out : List Char := []
  for c in rest.toList do
    if c == '(' then depth := depth + 1
    if c == ')' then depth := depth - 1
    if depth == 0 then return String.ofList out.reverse
    out := c :: out
  none

/-- The data kernel's view of the scripts' expressions: the program elaborated again with one
helper law per expression, `law clever_kernel_expr_i(<the law's parameters>): { val clever_e =
(e); true }` (`Rec.FromCore.exprM` translates the `val`), and the helpers as (law, expression,
helper name). An expression that does not elaborate is left out (the tactic naming it fails). -/
def recScriptExprs (src : String) (core : Core.Program) (scripts : List (String × List Kernel.Tactic))
    (elab_ : String → Except String Core.Program := (Driver.frontend ·)) :
    IO (Core.Program × List (String × String × String)) := do
  let mut reqs : List (String × String × String × String) := []
  for (n, ts) in scripts do
    let some ps := lawParamText src n | continue
    for e in scriptExprs ts do
      let h := s!"{recExprPrefix}{reqs.length}"
      reqs := reqs ++ [(n, e, h, s!"\nlaw {h}({ps}): \{ val clever_e = ({e}); true }\n")]
  if reqs.isEmpty then return (core, [])
  -- the helpers go at the end of the entry file's own text: in the combined source of a
  -- package build (`Pkg.combine`) the entry file comes first, then the other files and the
  -- entry marker, after which a declaration would belong to no file
  let withHelpers (add : String) : String :=
    let mark := "\n" ++ Pkg.markerPrefix
    match src.splitOn mark with
    | first :: rest@(_ :: _) => first ++ add ++ mark ++ mark.intercalate rest
    | _ => src ++ add
  let all := withHelpers (String.join (reqs.map (·.2.2.2)))
  match elab_ all with
  | .ok c => return (c, reqs.map fun (n, e, h, _) => (n, e, h))
  | .error _ =>
    -- keep the ones that elaborate on their own
    let good := reqs.filter fun (_, _, _, txt) => (elab_ (withHelpers txt)).toOption.isSome
    match elab_ (withHelpers (String.join (good.map (·.2.2.2)))) with
    | .ok c => return (c, good.map fun (n, e, h, _) => (n, e, h))
    | .error _ => return (core, [])

/-- One more than the largest variable of a word term. -/
def wordVars : {t : Kernel.Ty} → Kernel.Tm t → Nat
  | _, .var i _ => i + 1
  | _, .lit .. | _, .blit _ => 0
  | _, .bin _ a b | _, .cmp _ a b | _, .band a b | _, .bor a b | _, .beq a b | _, .assert a b
  | _, .seq a b => max (wordVars a) (wordVars b)
  | _, .not a | _, .cast _ a | _, .extract _ _ a | _, .bnot a => wordVars a
  | _, .ite c a b => max (wordVars c) (max (wordVars a) (wordVars b))

/-- An assignment under which the claim is false or traps, among a few fixed and pseudo-random
ones (edge values, small numbers): then the solver cannot refute its negation, and is not
asked. Only ever skips a solver call that would fail. -/
def quickFalse (t : Kernel.Tm .bool) : Bool := Id.run do
  let n := wordVars t
  if h : n = 0 then return Kernel.den (Lean.RArray.leaf ⟨(0 : BitVec 1)⟩) t != some true else
  let mut seed : Nat := 0x9e3779b97f4a7c15
  for k in [0:24] do
    let vals : Array Nat := (Array.range n).map fun j =>
      match k with
      | 0 => 0 | 1 => 1 | 2 => 2 ^ 128 - 1 | 3 => j | 4 => j + 1 | 5 => 2 ^ 63
      | _ =>
        let h := (seed * (j + 1) * 0x5851f42d4c957f2d + k * 0x14057b7ef767814f) % (2 ^ 128)
        if k % 3 == 0 then h % 8 else if k % 3 == 1 then h % 300 else h
    seed := (seed * 6364136223846793005 + 1442695040888963407) % (2 ^ 64)
    let A : Kernel.Env := Lean.RArray.ofFn (n := n) (fun j => ⟨(BitVec.ofNat 128 (vals[j.val]!))⟩) (by omega)
    if Kernel.den A t != some true then return true
  return false

/-- A law without a proof that Clever's kernel tries by itself: a derived instance's
(`Eq.reflexive<E>`; not `Eq.lawful<E>`, which only the Lean model states). -/
def isAutoLaw (core : Core.Program) (e : Entry) : Bool :=
  e.kind == "law" && e.name.contains '<' && (core.findLaw? e.name).any (·.proof.isNone)

/-- How many laws are decided at once: `CLEVER_PROVE_JOBS`, else half the machine's processors, at
most 8 (each law may run a solver with a time limit, and holds its circuit in memory;
`Tactic.withGates` bounds those). -/
def proveJobs : IO Nat := do
  if let some n := (← IO.getEnv "CLEVER_PROVE_JOBS").bind (·.toNat?) then return max 1 n
  let cpus ← try pure (← Std.Internal.UV.System.cpuInfo).size catch _ => pure 4
  return max 1 (min 8 (cpus / 2))

/-- `act` on every item, at most `jobs` at a time and started in order; an exception is kept with
its item. -/
def eachParallel {α β : Type} (jobs : Nat) (xs : Array α) (act : α → IO β) :
    IO (Array (Except IO.Error β)) := do
  if xs.size ≤ 1 || jobs ≤ 1 then return ← xs.mapM fun x => (act x).toBaseIO
  let next ← IO.mkRef 0
  let out ← IO.mkRef (Array.replicate xs.size (none : Option (Except IO.Error β)))
  let worker : IO Unit := do
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      let some x := xs[i]? | break
      let r ← (act x).toBaseIO
      out.modify (·.set! i (some r))
  let ws ← (List.range (min jobs xs.size)).mapM fun _ => IO.asTask worker .dedicated
  for w in ws do IO.ofExcept (← IO.wait w)
  return (← out.get).map (·.getD (.error (IO.userError "internal error: a law was not decided")))

/-- What the word kernel said of a law: a refusal, or the solver's times and the kernel's. -/
abbrev WordVerdict := Except String (String × Nat)

/-- Laws and `ensures` clauses whose `proof by` text is a Clever proof (SPEC-v3 §9.3): the
Lean model states them as kernel axioms, and here Clever's kernel checks them, in an order
where every law a script names (a lemma) comes first. A law named as a lemma that Lean
proved is added to the kernel's context too (its translation by `fromCore`); the entry
records the lemmas used. `CLEVER_KERNEL_TIMES` prints the solver and kernel times.

Every certificate the kernel accepted is kept in `cache` under a hash of its claim
(`Tactic.claimHash`); a later run that meets the claim hands it to the kernel, which rechecks it,
and starts the solver only if the kernel rejects it (SPEC-v3 §9.3 K3: the fast, untrusted side is
skipped, the kernel's check never is).

Laws are decided on `proveJobs` threads. A law over words sees no law but those its script names, so
each waits for those only. A law over data may use any law proven before it: the laws that name none
of the undecided ones are tried together with the lemmas proven so far, and one that fails is
tried again in its place in the order, with all that was proven before it, before its verdict
stands. The verdicts do not depend on the number of threads.

`known` holds verdicts that are not decided again, by law or invariant name (`prove` with
`incremental`, which licenses nothing; empty otherwise): a proven one is a lemma to the rest
without a proof, and when every verdict is known nothing is translated. Also returns whether an
answer could be another one in another run (a solver that timed out or could not run).

The expressions scripts name are elaborated in `src` with helper laws appended; `elab_` is how
such a text becomes a program. It must give the program `core` was elaborated from: `clever
mutate`, whose programs are changed after parsing, passes a front end that makes the same
change (with the plain one the proofs would be checked against the unchanged program). -/
def kernelEntries (src : String) (core : Core.Program) (entries : List Entry)
    (cache : Cache) (known : Std.HashMap String Entry := {})
    (elab_ : String → Except String Core.Program := (Driver.frontend ·)) (inScope : Bool := false) :
    IO (List Entry × Bool) := do
  -- a branch hint means its argument (SPEC-v3 §6.13); the translations see programs without
  let core := Core.Hints.erase core
  -- the scripts
  let mut scripts : List (String × List Kernel.Tactic) := []
  let mut out : Std.HashMap String Entry := {}
  for e in entries do
    match Kernel.route (proofTextOf core e) with
    | .error m => out := out.insert e.name { e with status := "failed", axioms := [], message := m }
    | .ok (.clever ts) => scripts := scripts ++ [(e.name, ts)]
    | .ok _ => pure ()
  let keep (e k : Entry) : Entry := { e with status := k.status, axioms := k.axioms, message := k.message }
  -- every verdict known: nothing to translate
  let invNames := core.funcs.flatMap fun f =>
    f.loopInvs.zipIdx.map fun (li, k) => (f.name, s!"{f.name}.invariant.{k}", li)
  if scripts.all (known.contains ·.1) && invNames.all (known.contains ·.2.1) &&
      entries.all (fun e => !isAutoLaw core e || known.contains e.name) then
    let laws := entries.map fun e =>
      if out.contains e.name then out.getD e.name e
      else if scripts.any (·.1 == e.name) || isAutoLaw core e then
        match known[e.name]? with
        | some k => keep e k
        | none => e
      else e
    let invs := invNames.filterMap fun (f, n, li) => known[n]?.map fun k =>
      { k with name := n, kind := "invariant", function := some f
               key := invariantKey src n li.start li.step }
    return (laws ++ invs, false)
  -- order: lemmas first (cycles were rejected by the front end; a leftover one fails here)
  let names := scripts.map (·.1)
  let deps (n : String) : List String :=
    ((scripts.lookup n).map Kernel.scriptLaws).getD [] |>.filter names.contains
  let mut order : List String := []
  let mut pending := names
  let mut guard := names.length + 1
  while !pending.isEmpty && guard > 0 do
    guard := guard - 1
    let ready := pending.filter fun n => (deps n).all order.contains
    if ready.isEmpty then break
    order := order ++ ready
    pending := pending.filter (!ready.contains ·)
  for n in pending do
    if let some e := entries.find? (·.name == n) then
      out := out.insert n { e with status := "failed", axioms := [], message := "law cycle through its lemmas" }
  -- the kernel's context: proven laws, by name
  let mut ctx : Array (String × Kernel.FromCore.KLaw) := #[]
  -- Lean-proven laws a script names
  let used := (scripts.flatMap fun (_, ts) => Kernel.scriptLaws ts).eraseDups
  -- the data kernel (SPEC-v3 §9.3 K1): the laws outside the word fragment, in one signature,
  -- with the expressions the scripts name (`recExprsOf`)
  let (core', helpers) ← recScriptExprs src core scripts elab_
  let core' := Core.Hints.erase core'
  -- the `ensures` clauses with Clever proofs, as laws over data too (the word kernel takes
  -- the ones it can state)
  let recEns := core'.funcs.flatMap fun f => (f.ensures.zipIdx.filter fun (e, _) =>
      match Kernel.route e.proof with
      | .ok (.clever _) => true
      | _ => false).map fun (_, k) => (f.name, k)
  -- (only the laws the kernel can use: those with a Clever proof, those a script names (as a
  -- lemma or as an induction's companion), and
  -- the derived instances' laws it proves automatically; a law with no proof, or a Lean one
  -- no script names, would only add its functions to the signature: a law tested by
  -- `clever test` over a whole sort or hash table made the translation run for hours)
  -- (the claims `induction x with L, ..` names for the other enums of a mutual induction)
  let companions := scripts.flatMap fun (_, ts) => ts.flatMap fun
    | .induction x => match x.splitOn " with " with
      | [_, ls] => (ls.splitOn ",").map (·.trim)
      | _ => []
    | _ => []
  -- (`inScope`, a run of `prove` with a `scope`: an impl's law it does not decide has no
  -- verdict to give, and translating the prelude's took most of the kernel's time)
  let listed : Std.HashSet String := entries.foldl (fun s e => s.insert e.name) {}
  let kernelUses (l : Core.Law) : Bool :=
    names.contains l.name || used.contains l.name || companions.contains l.name ||
      (l.name.contains '<' && (!inScope || listed.contains l.name))
  let (recSig, recRes, recFns, recExprRes, recInvs, invRefused, recMeasures) := Kernel.Rec.FromCore.lawsAndExprsInv core'
    (core'.laws.filter fun l => !l.name.startsWith recExprPrefix && kernelUses l)
    (helpers.filterMap fun (_, _, h) => core'.findLaw? h) recEns
  let recExprsOf (n : String) : List (String × Kernel.Rec.Tm) :=
    helpers.filterMap fun (ln, e, h) =>
      if ln != n then none else
      match recExprRes.lookup h with
      | some (.ok t) => some (e, t)
      | _ => none
  let recSigOk := recSig.ok
  -- the solver's answers, by claim (`simp` asks the same question on many paths)
  let bvMemo ← IO.mkRef (∅ : Std.HashMap String (Option String))
  let unsure ← IO.mkRef false
  -- an answer that is not a fact about the claim: the time limit, a solver that cannot run
  let noteAnswer (r : Except String Unit) : IO Unit := do
    if let .error m := r then
      unless m.startsWith "false:" || m.startsWith "too large" do unsure.set true
  let recBV (t : Kernel.Tm .bool) : IO (Option String) := do
    let key := toString (repr t)
    if let some r := (← bvMemo.get).get? key then return r
    if quickFalse t then
      bvMemo.modify (·.insert key none)
      return none
    let t0 ← IO.monoMsNow
    -- (a short timeout: `simp` asks many questions it can do without; the answers it needs
    -- come fast)
    let h := Tactic.claimHash t
    let kept ← match h with
      | some h => cache.text? h ".lrat"
      | none => pure none
    let (r, _, _, cert) ← Tactic.proveBV t 4 kept
    noteAnswer r
    let ans := if r.isOk then cert else none
    if let (some h, some c) := (h, ans) then
      if kept != ans then cache.putText h ".lrat" c
    bvMemo.modify (·.insert key ans)
    if (← IO.getEnv "CLEVER_SOLVER_TRACE").isSome then
      IO.eprintln s!"solver: {(← IO.monoMsNow) - t0} ms, {if ans.isSome then "unsat" else "no"}, {(toString (repr t)).length} chars"
    pure ans
  let recCx := { Tactic.Rec.mkCx recSig recFns recBV with
    stmts := recRes.filterMap (fun (n, r) => match r with
      | .ok rl => some (n, rl)
      | .error _ => none)
    invs := recInvs, measures := recMeasures }
  let recLaw? (n : String) : Option Kernel.Rec.FromCore.RLaw :=
    match recRes.lookup n with
    | some (.ok r) => some r
    | _ => none
  -- proofs found before (`Tactic.RecFile`), and the searches that find none
  let sigIx := Tactic.Rec.sigIndex recSig recFns
  let store (extra : List String) : Tactic.Rec.ProofStore := {
    get := fun n Δ L => do
      match ← cache.text? (sigIx.key n extra L) ".proof" with
      | some t => return Tactic.Rec.decodeProof recFns (Δ.map (·.1)) t
      | none => return none
    put := fun n Δ L p => do
      if let some t := Tactic.Rec.encodeProof recFns (Δ.map (·.1)) p then
        cache.putText (sigIx.key n extra L) ".proof" t
    -- another compiler may search better; an answer of the solver that is one of time may have
    -- decided a search
    failed := fun n Δ L => do
      let some fp := cache.fingerprint.get | return false
      return (← cache.text? (sigIx.key n (fp :: extra ++ Δ.map (·.1)) L) ".none" false).isSome
    putFailed := fun n Δ L => do
      let some fp := cache.fingerprint.get | return
      unless ← unsure.get do
        cache.putText (sigIx.key n (fp :: extra ++ Δ.map (·.1)) L) ".none" "" false }
  -- the one way a data proof is accepted: the kernel checks it, whether it was found before
  -- or is found now
  let checked (n : String) (extra : List String) (Δ : List (String × Kernel.Rec.Law))
      (L : Kernel.Rec.Law) (search : IO (Except String Kernel.Rec.Proof)) : IO (Except String Unit) := do
    if let some p ← (store extra).get n Δ L then
      if Kernel.Rec.checkLaw recSig (Δ.map (·.2)) L p then
        if (← IO.getEnv "CLEVER_KERNEL_TIMES").isSome then IO.eprintln s!"kernel: {n}: proof object from the cache"
        return .ok ()
    match ← search with
    | .error m => return .error m
    | .ok p =>
      if Kernel.Rec.checkLaw recSig (Δ.map (·.2)) L p then
        (store extra).put n Δ L p
        return .ok ()
      else return .error "the kernel rejected the proof"
  -- lemmas nobody wrote, each checked by the kernel: every function that evaluates at every
  -- argument, then the laws of derived instances over enums (`Eq.reflexive<E>`, ..)
  let mut recCtx : Array (String × Kernel.Rec.Law) := #[]
  -- the laws over words, translated once
  let klaws : Std.HashMap String (Except String Kernel.FromCore.KLaw) := entries.foldl (fun m e =>
    if names.contains e.name || used.contains e.name then m.insert e.name (kernelLaw core e) else m) {}
  let isWordLaw (n : String) : Bool := match klaws[n]? with | some (.ok _) => true | _ => false
  -- the functions the statements this run asks the data kernel about call, with the lemmas and
  -- companions their scripts name and the expressions in them: only those get automatic lemmas
  let lawTerms (L : Kernel.Rec.Law) : List Kernel.Rec.Tm := L.claim :: L.hyps
  let named (n : String) : List Kernel.Rec.Tm := ((recLaw? n).map (lawTerms ·.law)).getD []
  let autoLaws := entries.filter fun e => isAutoLaw core e && !known.contains e.name &&
    (recLaw? e.name).any (·.law.tys.any (· matches .data _))
  let dataLaws := scripts.filter fun (n, _) => !known.contains n && !isWordLaw n && (recLaw? n).isSome
  let invsToDo := recInvs.filter fun ig => !known.contains ig.name
  let roots : List Nat :=
    if autoLaws.isEmpty && dataLaws.isEmpty && invsToDo.isEmpty then [] else
    let ts := autoLaws.flatMap (fun e => named e.name) ++
      dataLaws.flatMap (fun (n, _) => named n ++ (recExprsOf n).map (·.2)) ++
      (used ++ companions).flatMap named ++
      invsToDo.flatMap fun ig => ((ig.start.toList ++ [ig.step, ig.exit]).flatMap lawTerms) ++
        [ig.hiT, ig.inv, ig.cond, ig.meas] ++ ig.retFact.toList
    (ts.flatMap Tactic.Rec.callees ++ invsToDo.flatMap fun ig => [ig.lf, ig.pass, ig.disp]).eraseDups
  if recSigOk && !roots.isEmpty then
    recCtx := (← Tactic.Rec.autoTotals recCx (store []) (some roots)).toArray
  if (← IO.getEnv "CLEVER_KERNEL_TIMES").isSome then
    IO.eprintln s!"kernel: automatic lemmas: {", ".intercalate (recCtx.toList.map (·.1))}"
  if recSigOk then
    for e in entries do
      if isAutoLaw core e then
        if let some k := known[e.name]? then
          if isKernelStatus k.status then
            if let some rl := recLaw? e.name then recCtx := recCtx.push (e.name, rl.law)
            out := out.insert e.name (keep e k)
          continue
        if let some rl := recLaw? e.name then
          if rl.law.tys.any (fun T => match T with | .data _ => true | _ => false) then
            unless ← (store ["auto"]).failed e.name recCtx.toList rl.law do
              let r ← checked e.name ["auto"] recCtx.toList rl.law do
                match ← Tactic.Rec.autoProve recCx recCtx.toList rl.law (rl.params.map (·.1)) with
                | some p => pure (.ok p)
                | none => pure (.error "")
              if r.isOk then
                recCtx := recCtx.push (e.name, rl.law)
                out := out.insert e.name { e with status := kernelStatus, axioms := [], message := "auto (data)" }
              else (store ["auto"]).putFailed e.name recCtx.toList rl.law
  -- Only inject pure Lean-proven laws (NEVER any Lean law whose axioms include a
  -- `Model.kernel.*` axiom, preventing cross-kernel circular proofs).
  let mut leanLemmas : Std.HashMap String (List String) := {}
  let mut blockedLeanLemmas : Std.HashSet String := {}
  for e in entries do
    if used.contains e.name && !names.contains e.name && e.status == "proven" then
      if e.axioms.any isKernelAxiom then
        blockedLeanLemmas := blockedLeanLemmas.insert e.name
      else
        let mut added := false
        if let some (.ok kl) := klaws[e.name]? then
          ctx := ctx.push (e.name, kl)
          added := true
        if let some r := recLaw? e.name then
          recCtx := recCtx.push (e.name, r.law)
          added := true
        if added then
          leanLemmas := leanLemmas.insert e.name e.axioms
  -- For each kernel-proven law/invariant, track any Lean-proven lemmas (direct or transitive)
  -- it depends on, so we surface it honestly instead of hiding it as pure `proven (clever kernel)`.
  let mut kernelLeanDeps : Std.HashMap String (List String × List String) := {}
  let leanDepsOf (kDeps : Std.HashMap String (List String × List String)) (lem : List String) :
      List String × List String :=
    let directNames := lem.filter (leanLemmas.contains ·)
    let directAxs := directNames.flatMap fun d => leanLemmas.getD d []
    let transNames := lem.flatMap fun d => (kDeps.getD d ([], [])).1
    let transAxs := lem.flatMap fun d => (kDeps.getD d ([], [])).2
    ((directNames ++ transNames).eraseDups, (directAxs ++ transAxs).eraseDups)
  let formatLemmas (kDeps : Std.HashMap String (List String × List String)) (lem : List String) :
      String :=
    ", ".intercalate (lem.map fun d =>
      if leanLemmas.contains d then s!"{d} (lean)"
      else if !(kDeps.getD d ([], [])).1.isEmpty then s!"{d} (uses lean)"
      else d)
  -- loop invariants (SPEC-v3 §9.7): each is proven before the first law in `order` that is
  -- not a law its scripts name, so that the laws after it can use its exit law
  let invKey (ig : Kernel.Rec.FromCore.InvGen) : String :=
    invariantKey src ig.name ig.start? ig.step?
  let invDeps (ig : Kernel.Rec.FromCore.InvGen) : List String :=
    ([ig.start?, ig.step?].filterMap id).flatMap fun t =>
      match Kernel.parseScript t with
      | .ok ts => Kernel.scriptLaws ts
      | .error _ => []
  let mut invOut : Array Entry := #[]
  for (nm, why) in invRefused do
    let fe : Entry := { name := nm, kind := "invariant", function := some ((nm.splitOn ".invariant.").headD nm),
                        key := "sha256:" ++ Sha256.hexOfString (src ++ nm), status := "failed", message := why }
    invOut := invOut.push fe
  let mut invPending := if recSigOk then recInvs else []
  -- a budget of `simp` steps per law (a planted false law makes `simp` search long)
  let budget := ((← IO.getEnv "CLEVER_SIMP_BUDGET").bind (·.toNat?)).getD 1500
  let withBudget : IO Tactic.Rec.Cx := do
    pure { recCx with steps := some (← IO.mkRef 0), stepLimit := budget }
  let jobs ← proveJobs
  let showTimes := (← IO.getEnv "CLEVER_KERNEL_TIMES").isSome
  let blockedOf (ts : List Kernel.Tactic) : List String :=
    (Kernel.scriptLaws ts).filter (blockedLeanLemmas.contains ·)
  -- the laws over words, on their own threads: each with the lemmas its script names, once those
  -- are decided (`order` has them first, so a law waits only for one another worker has begun)
  let wordLaws : Array (Entry × List Kernel.Tactic × Kernel.FromCore.KLaw) := (order.filterMap fun n => do
    let ts ← scripts.lookup n
    if known.contains n || !(blockedOf ts).isEmpty then none
    let .ok kl ← klaws[n]? | none
    return (← entries.find? (·.name == n), ts, kl)).toArray
  let wordAt : Std.HashMap String Nat := wordLaws.zipIdx.foldl (fun m ((e, _, _), i) => m.insert e.name i) {}
  let wordPromises ← wordLaws.mapM fun _ => IO.Promise.new (α := Except IO.Error WordVerdict)
  let wordVerdict (i : Nat) : IO WordVerdict := do
    let some p := wordPromises[i]? | throw (IO.userError "internal error: no such law")
    IO.ofExcept (← IO.wait p.result!)
  -- proven before this run, or by Lean
  let given : List (String × Kernel.FromCore.KLaw) := ctx.toList ++ order.filterMap fun n => do
    if !(known[n]?).any (isKernelStatus ·.status) then none
    let .ok kl ← klaws[n]? | none
    return (n, kl)
  let decideWord (ts : List Kernel.Tactic) (kl : Kernel.FromCore.KLaw) : IO WordVerdict := do
    let mut mine : List (String × Kernel.FromCore.KLaw) := []
    for l in Kernel.scriptLaws ts do
      if let some g := given.lookup l then mine := mine ++ [(l, g)]
      else if let some i := wordAt[l]? then
        if (← wordVerdict i).isOk then
          if let some (_, _, g) := wordLaws[i]? then mine := mine ++ [(l, g)]
    let lemmas := mine.zipIdx.map fun ((ln, l), i) =>
      ({ name := ln, idx := i, claim := l.claim, params := l.params } : Tactic.Lemma)
    let bvCount ← IO.mkRef 0
    let times ← IO.mkRef ""
    let gates ← IO.mkRef 0
    -- at first a certificate, from the cache or the solver, is taken unchecked: the kernel checks
    -- it once, in the law's proof below. The solver's go to the cache when that is accepted
    let optimist ← IO.mkRef true
    let unchecked ← IO.mkRef false
    let fresh ← IO.mkRef ([] : List (String × String))
    let runBV (claim : Kernel.Tm .bool) (timeout : Nat) : IO (Except String String) := do
      let i ← bvCount.modifyGet fun i => (i, i + 1)
      let nodes := claim.sizeUpTo Kernel.FromCore.maxSize
      let h := Tactic.claimHash claim
      let cached ← match h with
        | some h => cache.text? h ".lrat"
        | none => pure none
      let trust ← optimist.get
      if trust then
        if let some c := cached then
          unchecked.set true
          gates.modify (max · ((Tactic.goalGates? claim).getD 0))
          times.modify (· ++ s!" bv#{i}: {nodes} nodes, certificate from the cache;")
          return .ok c
      let (r, ts, tk, cert) ← Tactic.proveBV claim timeout cached (check := !trust)
        (note := fun n => gates.modify (max · n))
      noteAnswer r
      match r, cert with
      | .ok (), some c =>
        if trust then unchecked.set true
        if let some h := h then
          if cert != cached then fresh.modify ((h, c) :: ·)
        let how := if cert == cached then "certificate from the cache" else s!"solver {ts} ms"
        times.modify (· ++ s!" bv#{i}: {nodes} nodes, {how}{if trust then "" else s!", kernel {tk} ms"};")
        return .ok c
      | .ok (), none => return .error "no certificate"
      | .error m, _ => return .error m
    let cx : Tactic.Cx := {
      params := kl.params, lemmas
      elabExpr := (elabKernelExpr src kl.params · elab_)
      bv := runBV }
    -- the tactics' error, or the kernel's verdict on their proof and its time
    let attempt : IO (Except String (Except String Unit × Nat)) := do
      bvCount.set 0
      times.set ""
      fresh.set []
      match ← (Tactic.run cx ts kl.claim).run with
      | .error m => return .error m
      | .ok proof =>
        Tactic.withGates (← gates.get) do
          let t0 ← IO.monoMsNow
          let verdict ← Tactic.checkQuietly (mine.map (·.2.claim)) kl.claim proof
          return .ok (verdict, (← IO.monoMsNow) - t0)
    let r ← attempt
    let r ← match r with
      | .ok (.ok (), _) => pure r
      | _ =>
        -- perhaps a certificate that does not prove its claim: now each is checked by itself,
        -- and the solver runs for those the kernel refuses
        if ← unchecked.get then do optimist.set false; attempt else pure r
    match r with
    | .error m => return .error m
    | .ok (.error m, _) => return .error s!"the kernel rejected the proof: {m}"
    | .ok (.ok (), checkMs) =>
      for (h, c) in ← fresh.get do cache.putText h ".lrat" c
      return .ok (← times.get, checkMs)
  let nextWord ← IO.mkRef 0
  let wordWorker : IO Unit := do
    repeat
      let i ← nextWord.modifyGet fun i => (i, i + 1)
      let some (_, ts, kl) := wordLaws[i]? | break
      let r ← (decideWord ts kl).toBaseIO
      if let some p := wordPromises[i]? then p.resolve r
  let wordTasks ← (List.range (min jobs wordLaws.size)).mapM fun _ => IO.asTask wordWorker .dedicated
  -- when a data proof fails: the automatic lemmas of the whole signature too, once
  let allTotals ← IO.mkRef false
  let widen (Δ : Array (String × Kernel.Rec.Law)) : IO (Array (String × Kernel.Rec.Law)) := do
    if ← allTotals.get then return Δ
    allTotals.set true
    return (← Tactic.Rec.autoTotals recCx (store []) none Δ.toList).toArray
  -- a loop invariant with the lemmas `Δ`: does its start hold where the loop is (else it is proven
  -- where a law reaches the loop)?
  let tryInv (Δ : Array (String × Kernel.Rec.Law)) (ig : Kernel.Rec.FromCore.InvGen) :
      IO (Except String Bool) := do
    let texts := [ig.start?.getD "", ig.step?.getD ""]
    let mut startHere := false
    if let some L := ig.start then
      if let .error m ← checked (ig.name ++ ".start") texts Δ.toList L do
          (Tactic.Rec.proveStart (← withBudget) Δ.toList ig L).run then
        return .error s!"start: {m}"
      startHere := true
    if let .error m ← checked (ig.name ++ ".step") texts Δ.toList ig.step do
        (Tactic.Rec.proveStep (← withBudget) Δ.toList ig).run then
      return .error s!"step: {m}"
    let ctx1 := Δ.toList ++ [(ig.name ++ ".step", ig.step)]
    if let .error m ← checked (ig.name ++ ".exit") texts ctx1 ig.exit do
        (Tactic.Rec.proveExit (← withBudget) ctx1 Δ.size ig []).run then
      return .error s!"exit: {m}"
    return .ok startHere
  let tryData (Δ : Array (String × Kernel.Rec.Law)) (n : String) : IO (Except String Unit) := do
    let some rl := recLaw? n | return .error "internal error: no such law"
    let some ts := scripts.lookup n | return .error "internal error: no such script"
    let some e := entries.find? (·.name == n) | return .error "internal error: no such entry"
    let exprs := recExprsOf n
    let script := (proofTextOf core e).getD "" :: exprs.map fun (x, t) =>
      x ++ " = " ++ (Tactic.Rec.encodeTm recFns t).getD "?"
    checked n script Δ.toList rl.law do
      (Tactic.Rec.prove (← withBudget) Δ.toList rl ts exprs).run
  -- the attempts made together so far, by name, with the number of lemmas they had
  let mut tried : Std.HashMap String (Except String Bool × Nat) := {}
  let loopsOf : Std.HashMap String (Std.HashSet Nat) := invsToDo.foldl (fun m ig =>
    m.insert ig.name (Tactic.Rec.reachFns recCx [ig.lf])) {}
  let mut undecided : Std.HashSet String := order.foldl (·.insert ·) {}
  for n in order ++ [""] do
    -- the invariants whose scripts' laws are done (all of them before the end)
    let ready := invPending.filter fun ig => n == "" || !(invDeps ig).contains n
    invPending := invPending.filter fun ig => !(ready.any (·.name == ig.name))
    let mut waiting := ready
    for ig in ready do
      let fail (msg : String) : Entry :=
        { name := ig.name, kind := "invariant", function := some ig.fname,
          key := invKey ig, status := "failed", message := msg }
      if let some k := known[ig.name]? then
        waiting := waiting.drop 1
        if isKernelStatus k.status then
          recCtx := recCtx.push (ig.name ++ ".step", ig.step) |>.push (ig.name, ig.exit)
          let (lNames, lAxs) := leanDepsOf kernelLeanDeps (invDeps ig)
          unless lNames.isEmpty do kernelLeanDeps := kernelLeanDeps.insert ig.name (lNames, lAxs)
        invOut := invOut.push { k with name := ig.name, kind := "invariant", function := some ig.fname
                                       key := invKey ig }
        continue
      let t0 ← IO.monoMsNow
      if !tried.contains ig.name then
        -- with it, those after it whose loops reach no loop still waiting before them
        let mut batch : Array Kernel.Rec.FromCore.InvGen := #[]
        let mut before : List Nat := []
        for jg in waiting do
          if !known.contains jg.name && !tried.contains jg.name &&
              !before.any (fun l => (loopsOf[jg.name]?).any (·.contains l)) then
            batch := batch.push jg
          before := jg.lf :: before
        let Δ := recCtx
        for (jg, r) in batch.zip (← eachParallel jobs batch (tryInv Δ)) do
          tried := tried.insert jg.name (← IO.ofExcept r, Δ.size)
      waiting := waiting.drop 1
      let mut r := .error "internal error: not tried"
      let mut size := 0
      if let some (r', k) := tried[ig.name]? then r := r'; size := k
      if !r.isOk && recCtx.size > size then
        size := recCtx.size
        r ← tryInv recCtx ig
      if !r.isOk then
        recCtx ← widen recCtx
        if recCtx.size > size then r ← tryInv recCtx ig
      match r with
      | .error m =>
        if showTimes then
          IO.eprintln s!"kernel: {ig.name}: {((m.splitOn ":").headD "")} failed after {(← IO.monoMsNow) - t0} ms"
        invOut := invOut.push (fail m)
      | .ok startHere =>
        recCtx := recCtx.push (ig.name ++ ".step", ig.step) |>.push (ig.name, ig.exit)
        if showTimes then
          IO.eprintln s!"kernel: {ig.name}: invariant proven in {(← IO.monoMsNow) - t0} ms"
        let lem := invDeps ig
        let (lNames, lAxs) := leanDepsOf kernelLeanDeps lem
        unless lNames.isEmpty do
          kernelLeanDeps := kernelLeanDeps.insert ig.name (lNames, lAxs)
        let ok : Entry :=
          { name := ig.name, kind := "invariant", function := some ig.fname,
            key := invKey ig,
            status := if lNames.isEmpty then kernelStatus else kernelLeanStatus,
            axioms := if lNames.isEmpty then [] else lAxs,
            message := "invariant (data)" ++ (if startHere then "" else ", start where used") ++
              (if lem.isEmpty then "" else s!"; uses {formatLemmas kernelLeanDeps lem}") }
        invOut := invOut.push ok
    if n == "" then continue
    let before := undecided
    undecided := undecided.erase n
    let some e := entries.find? (·.name == n) | continue
    let some ts := scripts.lookup n | continue
    if let some k := known[n]? then
      if isKernelStatus k.status then
        if let some r := recLaw? n then recCtx := recCtx.push (n, r.law)
        let (lNames, lAxs) := leanDepsOf kernelLeanDeps (Kernel.scriptLaws ts)
        unless lNames.isEmpty do kernelLeanDeps := kernelLeanDeps.insert n (lNames, lAxs)
      out := out.insert n (keep e k)
      continue
    let blocked := blockedOf ts
    if !blocked.isEmpty then
      let msg := s!"cannot use Lean lemma(s) {", ".intercalate blocked} that depend on Clever kernel axioms"
      out := out.insert n { e with status := "failed", axioms := [], message := msg }
      continue
    let fail (msg : String) : Entry := { e with status := "failed", axioms := [], message := msg }
    -- the entry of a proven law, with the Lean-proven lemmas it rests on; `label` is how
    let lem := Kernel.scriptLaws ts
    let (lNames, lAxs) := leanDepsOf kernelLeanDeps lem
    let proven (label : String) : Entry := { e with
      status := if lNames.isEmpty then kernelStatus else kernelLeanStatus,
      axioms := if lNames.isEmpty then [] else lAxs,
      message := label ++ (if lem.isEmpty then "" else s!"; uses {formatLemmas kernelLeanDeps lem}") }
    let mut label? : Option String := none
    if let some i := wordAt[n]? then
      match ← wordVerdict i with
      | .error m => out := out.insert n (fail m)
      | .ok (times, checkMs) =>
        if showTimes then IO.eprintln s!"kernel: {n}:{times} proof checked in {checkMs} ms"
        label? := some (match ts with
          | [.bv _] => "bv"
          | [.linear] => "linear"
          | [.ring] => "ring"
          | [.modp] => "modp"
          | _ => "script")
    else
      -- not a law over words alone: the data kernel
      match recRes.lookup n with
      | some (.ok _) =>
        if !recSigOk then
          out := out.insert n (fail "internal error: the data kernel's signature does not type-check (`clever kernel rec F` shows it)")
        else
          let tt0 ← IO.monoMsNow
          if !tried.contains n then
            -- with it, the data laws that name no law still undecided
            let batch := (order.filter fun m => m == n || (before.contains m && !tried.contains m &&
              !known.contains m && !wordAt.contains m && (recLaw? m).isSome &&
              ((scripts.lookup m).any fun ts => (blockedOf ts).isEmpty &&
                !(Kernel.scriptLaws ts).any before.contains))).toArray
            let Δ := recCtx
            for (m, r) in batch.zip (← eachParallel jobs batch (tryData Δ)) do
              tried := tried.insert m ((← IO.ofExcept r).map fun _ => true, Δ.size)
          let mut r := .error "internal error: not tried"
          let mut size := 0
          if let some (r', k) := tried[n]? then r := r'.map fun _ => (); size := k
          if !r.isOk && recCtx.size > size then
            size := recCtx.size
            r ← tryData recCtx n
          if !r.isOk then
            recCtx ← widen recCtx
            if recCtx.size > size then r ← tryData recCtx n
          match r with
          | .error m =>
            if showTimes then IO.eprintln s!"kernel: {n}: failed after {(← IO.monoMsNow) - tt0} ms"
            out := out.insert n (fail m)
          | .ok () =>
            if showTimes then IO.eprintln s!"kernel: {n}: data proof checked in {(← IO.monoMsNow) - tt0} ms"
            label? := some "script (data)"
      | some (.error m) => out := out.insert n (fail m)
      | none =>
        out := out.insert n (fail (match klaws[n]? with
          | some (.error m) => m
          | _ => "internal error: the law was not translated"))
    if let some label := label? then
      if let some r := recLaw? n then recCtx := recCtx.push (n, r.law)
      unless lNames.isEmpty do kernelLeanDeps := kernelLeanDeps.insert n (lNames, lAxs)
      out := out.insert n (proven label)
  for t in wordTasks do IO.ofExcept (← IO.wait t)
  pure (entries.map (fun e => (out.get? e.name).getD e) ++ invOut.toList, ← unsure.get)

def describe (e : Entry) : String :=
  let key := s!"[{e.key.take 19}…"
  match e.status with
  | "proven" => s!"proven         {e.name}  {key}; axioms: {", ".intercalate e.axioms}]{if e.message.isEmpty then "" else "; " ++ e.message}"
  | "proven-native" =>
    s!"proven-native  {e.name}  {key}; axioms: {", ".intercalate e.axioms}] (Lean compiler trusted; licenses no assumption)"
  | "unproven" => s!"unproven       {e.name}"
  | "proven (clever kernel)" => s!"proven (clever kernel)  {e.name}  {key}; {e.message}]"
  | "proven (clever kernel + lean)" =>
    s!"proven (clever kernel + lean)  {e.name}  {key}; {e.message}; axioms: {", ".intercalate e.axioms}]"
  | st =>
    if st.startsWith "proven (assuming" then
      s!"{st}  {e.name}  {key}; axioms: {", ".intercalate e.axioms}]"
    else s!"FAILED         {e.name}  {e.message}"

/-! ## The whole run -/

/-- What a run decided. -/
structure Verdicts where
  incremental : Bool
  /-- The Lean version the keys are bound to. -/
  leanVersion : String
  /-- Every law, `ensures` clause and loop invariant: what a manifest lists. -/
  entries : List Entry
  ranLean : Bool
  parts   : ModelParts
  /-- The model keys (`accepted`). -/
  keys    : List Keyed
  /-- The `@noabort` report and whether every obligation holds; `none`: there is none, or it was
  not asked for; an error is the build's. -/
  noabort : Option (Except String (List String × Bool)) := none
  /-- The laws and invariants whose verdict is from the cache and was not checked in this run,
  by Lean or (`incremental` only) by Clever's kernel. -/
  cachedLean   : List String := []
  cachedKernel : List String := []
  /-- The `@noabort` report is from the cache (`incremental` only). -/
  cachedNoabort : Bool := false

/-- May these verdicts be written in a manifest? Not those of an `incremental` run. -/
def Verdicts.licensing (v : Verdicts) : Bool := !v.incremental

/-- The `@noabort` obligations (SPEC-v3 §4.3), on the C pipeline with the facts `proven`. -/
def noabortReport (core : Core.Program) (proven : List (String × Nat × String)) :
    Except String (List String × Bool) := do
  let built ← Driver.buildFlow core .c true proven
  return Flow.NoAbort.report core built.module

/-- Prove the program `core`, elaborated from `src` (`Driver.frontend`; the two must belong
together: script expressions are elaborated from the text), with an open cache. Prints nothing
and writes nothing but the cache, so several programs can be proven in one process with one
handle (the fingerprint, Lean's version and the audit's digest are asked for once). Throws what
`clever prove` prints as an error (Lean not found, a model that does not check).

With `incremental := false` the verdicts are the ones a manifest may hold: Lean's may come from
the local cache directory, Clever's kernel checks every law, the `@noabort` obligations are
computed. With `incremental := true` the kernel's and the `@noabort` verdicts come from the cache
too when their key (`DepKey`) is there, from either directory: to look at, never to license
(`Verdicts.licensing`). `elab_` is the front end `core` came from (`kernelEntries`).

`scope` (`targetScope`, `clever prove` without `--all-deps`): the laws to decide, with those
`decidedLaws` adds; the others have no entry. A law of the scope that then rests on a verdict
the run did not decide (a kernel axiom its Lean proof uses without naming it) makes the run
start again with every law. -/
partial def prove (cache : Cache) (src : String) (core : Core.Program) (incremental : Bool := false)
    (noabort : Bool := true)
    (elab_ : String → Except String Core.Program := (Driver.frontend ·))
    (scope : Option (String → Bool) := none) : IO Verdicts := do
  let trace := (← IO.getEnv "CLEVER_PROVE_STATS").isSome
  let t0 ← IO.monoMsNow
  let (ver, leanEntries, ranLean, parts, ks, cachedLean) ←
    checkLawsWithParts core cache incremental (scope.getD fun _ => true)
  let t1 ← IO.monoMsNow
  -- the keys over Core, for the runs that may use them
  let ix? := match incremental && !cache.off, cache.fingerprint.get with
    | true, some fp => some (DepKey.coreIndex fp core)
    | _, _ => none
  let scripted (e : Entry) : Bool := match Kernel.route (proofTextOf core e) with
    | .ok (.clever _) => true
    | _ => false
  let invs : List (String × String) := core.funcs.flatMap fun f =>
    (List.range f.loopInvs.length).map fun k => (s!"{f.name}.invariant.{k}", f.name)
  -- a verdict's name and the declaration its key starts from
  let targets : List (String × String) := (leanEntries.filterMap fun e =>
    if scripted e || isAutoLaw core e then some (e.name, e.function.getD e.name) else none) ++ invs
  let mut memo : DepKey.Chunks := {}
  let mut known : Std.HashMap String Entry := {}
  let mut keyOf : Std.HashMap String String := {}
  let mut wholeKey := ""
  if let some ix := ix? then
    for (n, root) in targets do
      let (key?, memo') := ix.key n root memo
      memo := memo'
      let some key := key? | continue
      keyOf := keyOf.insert n key
      if let some { entries := [e], .. } ← cache.get? "kernel" key true then
        -- a verdict that uses lemmas Lean proved rests on their verdicts too, which this key
        -- does not cover (the Lean version, the audit, the lemmas' own proofs): decided again
        if e.name == n && e.status != kernelLeanStatus then known := known.insert n e
    if targets.any fun (n, _) => !known.contains n then
      -- the whole answer of an earlier run, failures included
      let budget := (← IO.getEnv "CLEVER_SIMP_BUDGET").getD ""
      let (key, memo') := ix.programKey "kernel"
        ([ver, cache.audit.get, budget] ++ leanEntries.flatMap fun e => [e.name, e.status]) memo
      memo := memo'
      wholeKey := key
      if let some v ← cache.get? "kernel-run" key true then
        known := v.entries.foldl (fun m e => m.insert e.name e) known
  let t2 ← IO.monoMsNow
  let (entries, unsure) ← kernelEntries src core leanEntries cache known elab_ scope.isSome
  let entries := kernelDeps core parts entries
  let has (hay needle : String) : Bool := (hay.splitOn needle).length > 1
  let absent := (parts.laws.map (·.name)).filter fun n => !entries.any (·.name == n)
  if scope.isSome && !absent.isEmpty && entries.any (fun e => e.status == "failed" &&
      (has e.message "which the Clever kernel did not prove" ||
        has e.message "depends on unproven or failed law") && absent.any (has e.message ·)) then
    if trace then IO.eprintln "prove: a law of the scope rests on one outside it; every law again"
    return ← prove cache src core incremental noabort elab_ none
  let cachedKernel := targets.filterMap fun (n, _) => if known.contains n then some n else none
  let t3 ← IO.monoMsNow
  if ix?.isSome then
    let mine := entries.filter fun e => keyOf.contains e.name
    for e in mine do
      -- proven, and a derived law the kernel tried and could not prove (a weaker answer than
      -- another run might give, never a stronger one)
      unless known.contains e.name do
        if e.status == kernelStatus || (e.status == "unproven" && !unsure) then
          if let some key := keyOf[e.name]? then cache.put "kernel" key { entries := [e] }
    if !unsure && wholeKey != "" && cachedKernel.length < targets.length &&
        !(mine.any fun e => ["timed out", "SAT solver"].any fun t => (e.message.splitOn t).length > 1) then
      cache.put "kernel-run" wholeKey { entries := mine }
  let mut v : Verdicts :=
    { incremental, leanVersion := ver, entries, ranLean, parts, keys := ks, cachedLean, cachedKernel }
  if noabort && core.funcs.any (·.noabort) then
    let proven := acceptedOf core ks (!src.isEmpty) entries src
    let mut done := false
    let mut key := ""
    if let some ix := ix? then
      -- the facts, without the keys of the source: which clauses and invariants they are
      let facts := proven.flatMap fun (f, k, key) =>
        [f, toString k, if key.startsWith invMark then "invariant" else "ensures"]
      let (key', _) := ix.programKey "noabort" facts memo
      key := key'
      if let some r ← cache.get? "noabort" key true then
        v := { v with noabort := some (.ok (r.lines, true)), cachedNoabort := true }
        done := true
    unless done do
      let r := noabortReport core proven
      v := { v with noabort := some r }
      if let .ok (lines, true) := r then
        if key != "" then cache.put "noabort" key { lines }
  let t4 ← IO.monoMsNow
  if trace then
    IO.eprintln s!"prove: lean part {t1 - t0} ms ({cachedLean.length} cached), keys {t2 - t1} ms, kernel {t3 - t2} ms ({cachedKernel.length} of {targets.length} cached), noabort {t4 - t3} ms{if v.cachedNoabort then " (cached)" else ""}"
  return v

/-- What a manifest licenses and says: the assumptions `accepted` takes from it, and each
entry's name, key and verdict. -/
def manifestClaims (core : Core.Program) (src text : String) :
    List (String × Nat × String) × List (String × String × String) :=
  ((accepted core text src).toOption.getD [],
   (parseManifest text).2.map fun e => (e.name, e.key, e.status))

/-- Why the manifest `text` is not what `clever prove` says of `src` now (`entries`, under
Lean `ver`); `none`: it is. Besides the verdicts, what it licenses must be equal: an edited
message or `source_sha256` changes that alone. -/
def manifestDiff? (core : Core.Program) (file src text ver : String) (entries : List Entry) :
    Option String :=
  let now := manifestText ver file entries (sourceHash src)
  if (parseManifest text).1 == ver && manifestClaims core src text == manifestClaims core src now then
    none
  else some s!"the manifest does not match what Lean {ver} and Clever's kernel report for {file}"

/-- `clever c|wasm|trust --use-proofs M --verify` (SPEC-v1 §11.4): prove every law of `src`
again, reading no cache (Lean included), and compare with the manifest file `m`. `clever prove`
writes a manifest of the target's laws by default and of every law with `--all-deps`: the
target's are proven first, and when they are not what `m` says, every law. -/
def verifyManifest (file src : String) (core : Core.Program) (m : String) : IO (Option String) := do
  let text ← IO.FS.readFile m
  let cache ← Cache.openDir none (off := true)
  let v ← prove cache src core (noabort := false) (scope := some (targetScope src))
  if (manifestDiff? core file src text v.leanVersion v.entries).isNone then return none
  let v ← prove cache src core (noabort := false)
  pure ((manifestDiff? core file src text v.leanVersion v.entries).map (s!"{m}: " ++ ·))

/-- `clever prove DIR`: each source file of the package in `DIR` that states a law, an
`ensures` or an invariant, as the entry (so the laws of every module are proven, SPEC-v3
§8.1), each with its manifest beside it. The worst exit code. -/
def cmdProveDir (dir : System.FilePath) (one : String → IO UInt32) : IO UInt32 := do
  unless ← (dir / Pkg.manifestFile).pathExists do
    IO.eprintln s!"clever prove: {dir} is a directory without {Pkg.manifestFile}"
    return 2
  let mut code : UInt32 := 0
  let mut n := 0
  for (f, _) in ← Pkg.sourcesOf dir do
    let text ← IO.FS.readFile f
    unless ["law ", "ensures", "invariant"].any (fun w => (text.splitOn w).length > 1) do continue
    n := n + 1
    IO.println s!"== {f}"
    let c ← one f.toString
    if c > code then code := c
  if n == 0 then IO.println s!"no source file of {dir} states a law"
  return code

/-- `clever prove F.clv [-o M] [--cache DIR] [--verify M] [--incremental] [--all-deps]`. Exit 0
if no law failed, 4 if one did (and, with `--verify`, if the manifest differs from what Lean
says). `after` runs on the verdicts (`--via lean`, `Clever/Proof/ViaLean.lean`); `false` makes
the exit code 4. `--incremental` takes every verdict the cache has (marked `cached`), and writes
no manifest. Without `allDeps` (`--all-deps`) only the laws of `F`'s package are decided
(`targetScope`): not the prelude's and other packages' impl laws. -/
def cmdProve (file : String) (out cache verifyAgainst : Option String)
    (after : Core.Program → List Entry → IO Bool := fun _ _ => pure true)
    (incremental : Bool := false) (allDeps : Bool := false) : IO UInt32 := do
  let trace := (← IO.getEnv "CLEVER_PROVE_STATS").isSome
  let t0 ← IO.monoMsNow
  -- the compiler's fingerprint and Lean's version are computed while the front end runs
  let cache ← Cache.openDir cache (off := verifyAgainst.isSome)
  let src ← Driver.loadSource file
  if (src.splitOn "lean:").length > 1 || (src.splitOn "@derive").length > 1 then cache.startLean
  let core ← match Driver.frontend src with
    | .ok c => pure c
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  let t1 ← IO.monoMsNow
  let scope := if allDeps then none else some (targetScope src)
  let v ← try prove cache src core incremental (scope := scope)
    catch e => IO.eprintln s!"clever prove: {e}"; return 1
  let entries := v.entries
  let ver := v.leanVersion
  for e in entries do
    IO.println (describe (if v.cachedKernel.contains e.name || (incremental && v.cachedLean.contains e.name) then
      { e with message := if e.message.isEmpty then "cached" else e.message ++ "; cached" } else e))
  IO.println s!"{entries.length} laws; Lean {ver} {if v.ranLean then "ran" else "was not started (all keys cached)"}"
  let afterOk ← try after core entries
    catch e => IO.eprintln s!"clever prove: {e}"; pure false
  -- `@noabort` obligations (SPEC-v3 §4.3), on the C pipeline with the laws just proven
  let mut noabortOk := true
  match v.noabort with
  | none => pure ()
  | some (.error e) => IO.eprintln (Driver.formatError file e); return 1
  | some (.ok (lines, ok)) =>
    for l in lines do IO.println (if v.cachedNoabort then l ++ " (cached)" else l)
    noabortOk := ok
  if trace then IO.eprintln s!"prove: front end {t1 - t0} ms, the rest {(← IO.monoMsNow) - t1} ms"
  match verifyAgainst with
  | some m =>
    let text ← IO.FS.readFile m
    match manifestDiff? core file src text ver entries with
    | none => IO.println s!"manifest verified: {m}"
    | some why =>
      let more := (parseManifest text).2.any fun me => !entries.any (·.name == me.name)
      let hint := if scope.isSome && more then
        "; it lists laws outside the target's package: written with `clever prove --all-deps`? verify with --all-deps"
        else ""
      IO.eprintln s!"clever prove: {m}: {why}{hint}"; return 4
  | none =>
    if !v.licensing then
      IO.println s!"incremental: {v.cachedLean.length} Lean and {v.cachedKernel.length} kernel verdicts from the cache, not rechecked; no manifest written"
    else
      let path := out.getD (Driver.stripSourceExt file ++ ".proofs.json")
      IO.FS.writeFile path (manifestText ver file entries (sourceHash src))
      IO.println s!"wrote {path}"
  return (if entries.any (·.status == "failed") || !noabortOk || !afterOk then 4 else 0)

/-- The `ensures` clauses (and, for the kernel's verdicts, the loop invariants) of `core` a
manifest file proves for the source `src` (`Proof.accepted`). -/
def loadProven (core : Core.Program) (manifest : String) (src : String := "") :
    IO (List (String × Nat × String) × List Entry) := do
  let text ← IO.FS.readFile manifest
  match accepted core text src with
  | .ok ps => pure (ps, (parseManifest text).2)
  | .error e => throw (IO.userError e)

end Clever.Proof
