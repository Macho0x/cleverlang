import Clever.Hash.Canon
import Clever.Kernel.Script
import Clever.Proof.Cache

/-!
# Clever.Proof.DepKey — what a cached verdict depends on (SPEC-v1 §11.4)

The key of a cached verdict covers everything the verdict depends on and nothing else the rule
below does not force in, so that an edit elsewhere in the program leaves it. There are three
kinds. All start with the compiler's fingerprint (`Cache`), so a change of the compiler, the
front end, the model printer, the translations or a checker misses. These keys name cache files
only; a manifest's keys are `Key.keys`, over the whole model.

## Lean-proven laws (`leanKeys`)

A law Lean proves depends on text: Lean checks `theorem L : L.stmt` against the printed model and
sees nothing else. The key hashes that text (not Core: the printer's choices are whole-program in
places), with the Lean version and the digest of `tools/proof_audit.lean`:

* the imports and options of the model and its **whole prelude**;
* every law printed among the declarations (an extern's existence proof, SPEC-v3 §4.7): its
  proof text stands before later declarations;
* the **closure** of the law: its statement and proof, and, transitively, every declaration and
  every other law (statement and proof) whose name the closure's text mentions. A name is
  mentioned when every one of its components (`Eq.eq$Point`: `Eq`, `eq`, `Point`) occurs as a word
  somewhere in the closure, in any order: Lean resolves `x.norm`, `open A in b` and `«a.b»` to
  names whose parts stand apart, and all of those are caught. A trait instance has no name; it is
  in the closure when its class is.

*Why this is enough for a positive verdict.* `L.stmt` means what its definitions say, and they are
all in the closure, since Lean finds a definition only by its name in the text of another one (or
by instance resolution from a class named there). A theorem of that statement, once checked, stays
one. Of the axioms it rests on, Lean's own do not change; `kernel.M` and `extern.f.ensures_k` are
statements of the model, so a verdict that rests on one whose statement is not in the closure is
not stored under this key (`coversAxioms`), and `kernelDeps` still requires the kernel's verdict
for each `kernel.M` in the run.

*Proof text is free Lean.* It can reach declarations it does not name (`exact?`), add to the
environment (`run_tac`, a command after the tactic block) or build names. Whatever it does, the
argument above holds for the law it proves, but two things fail: a rerun might not repeat the
verdict, and a hostile text could tamper with the environment other laws are checked in. So when
**any** proof text of the program has a word of `opaqueWords`, every law's key is the whole model
with every proof (`wholeLean`): one edit anywhere misses.

`clever_eq_laws` and the other tactics of the prelude find laws and functions by names they build:
a proof that uses one has the whole prelude's words in its closure, and every `Eq.lawful<T>`.

*Negative verdicts* (`failed`) are stored under the whole model's key: a proof may fail for want
of something it does not name. And only when the failure is not one of time: not if the message
speaks of a timeout, heartbeats or memory, nor if the proof uses `bv_decide` (it runs a SAT solver
with a time limit, whose expiry a combinator can hide).

## Laws and invariants of Clever's kernel (`coreKey`)

The kernel checks a law's translation from Core (`Kernel.FromCore`, `Kernel.Rec.FromCore`), which
reads functions, constants and data types by name. The key hashes the canonical form
(`Hash.Canon`, named mode: no comments, layout or positions) of the closure over Core: from the
law (or the function an `ensures` clause or invariant belongs to), every function called, from
bodies, `requires`, `ensures`, `decreases` and loop invariants; every constant (its value and its
initializer), record and enum in an expression or type (fields and variants in order, with their
names); the generic a monomorphic instance was made from, and the instance's own body, where
trait calls are already calls of the impl's functions; `models` and `@native` functions. Each is
hashed with **all** its attributes (the derived `Repr` of the declaration without its
expressions), so an attribute added to Core later is covered without being listed here.

The scripts of the closure add what they name: a declaration or law whose last name component
occurs as a word in a script (`use L(f(x))`, `simp [L]`, `induction x with L`, `x.norm()`), and,
since an expression in a script is elaborated and an operator names nothing, the trait impls and
member functions of every data type in the closure. The program's traits, impls and capability
tables are in every key.

*Why this is enough.* A kernel proof is of the translated statement in a signature whose
functions are the closure's; lemmas the tactics use unnamed (totality lemmas, derived instances'
laws, the exit laws of invariants, proven for the same signature) are themselves kernel-checked, so
what they say is true of those functions. Which of them exist depends on the other laws of the
program, so they can decide whether a *search* succeeds: that is why only `proven` is stored under
this key. `--incremental` shows such a verdict; no manifest is ever written from one (`Cache`).

## The whole program (`programKey`)

The canonical form of every declaration and table of the program. Under it are stored: the
complete answer of a run (with its failures, if none was one of time or memory), and the
`@noabort` report. `@noabort` is a statement about the optimized Flow module
(`Flow.NoAbort`): inlining reads callees only, but `Lower` and `Optimize` also build tables over
the whole module (parameter summaries, heap type tables, inline costs), and an error in any
function fails the build, so no smaller key was argued for. Only a report in which every
obligation holds is stored (a failed one names source positions, which the key does not cover),
and the key adds the facts the build was given (`accepted`).
-/

namespace Clever.Proof.DepKey

open Clever.Backend.LeanModel (ModelParts LawPart)
open Clever.Core

/-! ## Words -/

@[inline] private def isWordByte (b : UInt8) : Bool :=
  (b ≥ 97 && b ≤ 122) || (b ≥ 65 && b ≤ 90) || (b ≥ 48 && b ≤ 57) || b == 95

/-- The maximal runs of ASCII letters, digits and `_` of a text. Everything else separates,
on the side of names and on the side of texts alike. -/
def words (s : String) : Array String := Id.run do
  let b := s.toUTF8
  let mut out := #[]
  let mut start := 0
  let mut i := 0
  while i < b.size do
    if isWordByte (b.get! i) then
      i := i + 1
    else
      if i > start then out := out.push (String.fromUTF8! (b.extract start i))
      i := i + 1
      start := i
  if i > start then out := out.push (String.fromUTF8! (b.extract start i))
  return out

/-- `words`, each once. -/
def wordSet (s : String) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for w in words s do
    unless seen.contains w do
      seen := seen.insert w
      out := out.push w
  return out

/-! ## Names and texts: the closure -/

/-- Something a closure can contain: it is in when all the words of one of its names are among
the closure's words (or when `always`). -/
structure Node where
  /-- Alternative name word lists. -/
  names  : Array (Array String)
  always : Bool := false
  /-- The words it adds. -/
  adds   : Array String
  deriving Inhabited

/-- Nodes, indexed by the words of their names. -/
structure Index where
  nodes  : Array Node
  /-- A word's occurrences in names: (node, name number). -/
  byWord : Std.HashMap String (Array (Nat × Nat))

def mkIndex (nodes : Array Node) : Index := Id.run do
  let mut m : Std.HashMap String (Array (Nat × Nat)) := {}
  for h : i in [0:nodes.size] do
    for (ws, k) in nodes[i].names.toList.zipIdx do
      for w in ws.toList.eraseDups do
        m := m.alter w fun o => some ((o.getD #[]).push (i, k))
  return { nodes, byWord := m }

/-- Which nodes the words `seed` (and then the words of the nodes themselves) reach. -/
def Index.closure (ix : Index) (seed : Array String) (start : List Nat := []) : Array Bool := Id.run do
  let mut inSet := Array.replicate ix.nodes.size false
  let mut seen : Std.HashSet String := {}
  -- how many words of a name are still missing
  let mut missing : Std.HashMap (Nat × Nat) Nat := {}
  let mut work : Array String := seed
  let mut todo : List Nat := start
  for h : i in [0:ix.nodes.size] do
    if ix.nodes[i].always then todo := i :: todo
  while !(work.isEmpty && todo.isEmpty) do
    for i in todo do
      unless inSet[i]! do
        inSet := inSet.set! i true
        work := work ++ ix.nodes[i]!.adds
    todo := []
    let ws := work
    work := #[]
    for w in ws do
      if seen.contains w then continue
      seen := seen.insert w
      for (i, k) in ix.byWord.getD w #[] do
        if inSet[i]! then continue
        let left := missing.getD (i, k) (ix.nodes[i]!.names[k]!.toList.eraseDups.length)
        missing := missing.insert (i, k) (left - 1)
        if left == 1 then todo := i :: todo
  return inSet

/-! ## Lean-proven laws -/

/-- Words of Lean that let a proof text reach or change more than it names: commands,
metaprogramming, attributes, options. (`set_option` is judged by `isOpaque`.) -/
def opaqueWords : Std.HashSet String := Std.HashSet.ofList [
  "run_tac", "run_cmd", "run_elab", "run_meta", "by_elab", "elab", "elab_rules", "macro",
  "macro_rules", "syntax", "notation", "infix", "infixl", "infixr", "prefix", "postfix",
  "declare_syntax_cat", "declare_config_elab", "register_simp_attr", "simproc", "dsimproc",
  "simproc_decl", "dsimproc_decl", "builtin_initialize", "initialize", "builtin_simproc",
  "attribute", "instance", "import", "open", "namespace", "section", "universe", "variable",
  "axiom", "constant", "opaque", "def", "theorem", "lemma", "example", "abbrev", "inductive",
  "structure", "class", "mutual", "end", "private", "protected", "noncomputable", "unsafe",
  "partial", "public", "meta", "deriving", "export", "include", "omit", "local", "scoped",
  "Lean", "Elab", "Meta", "MetaM", "TacticM", "TermElabM", "CommandElabM", "CoreM", "evalTactic",
  "eval", "implemented_by", "csimp", "reduceBool", "ofReduceBool", "reduceNat",
  "unsafeCast", "lcProof", "grind_pattern", "library_search", "solve_by_elim", "hint", "aesop",
  "unseal", "seal", "alias", "irreducible_def", "initialize_simps_projections", "library_note"]

/-- The options a proof text may set: budgets, which change no meaning. -/
def budgetOptions : List String := ["maxHeartbeats", "maxRecDepth"]

/-- A proof text without the lines that are only a `--` comment. A line with a quote or a comment's
end stays: it could close a string or a block comment it stands in, and go on as code. -/
def dropCommentLines (proof : String) : String :=
  "\n".intercalate ((proof.splitOn "\n").filter fun l =>
    !(l.trimAscii.toString.startsWith "--" && !l.contains '"' && (l.splitOn "-/").length == 1))

/-- Does the text have a `#command` (`#eval`)? Not `64#128`, `(x)#w` or `#v[..]`. -/
def hasHashCommand (text : String) : Bool := Id.run do
  let b := text.toUTF8
  let isLetter (x : UInt8) : Bool := (x ≥ 97 && x ≤ 122) || (x ≥ 65 && x ≤ 90) || x == 95
  for i in [0:b.size] do
    if b.get! i == 35 && i + 1 < b.size && isLetter (b.get! (i + 1)) then
      let after := i > 0 && (isWordByte (b.get! (i - 1)) || b.get! (i - 1) == 41)
      let vec := b.get! (i + 1) == 118 && i + 2 < b.size && b.get! (i + 2) == 91
      unless after || vec do return true
  return false

/-- May the proof text reach or change more than it names? -/
def isOpaque (proof : String) : Bool := Id.run do
  let text := dropCommentLines proof
  let ws := words text
  for h : i in [0:ws.size] do
    if opaqueWords.contains ws[i] then return true
    if ws[i] == "set_option" && !budgetOptions.contains (ws[i + 1]?.getD "") then return true
  -- library search (`exact?`, `rw?`, ..; `simp?` names what it used and adds nothing), attributes
  for t in ["exact?", "apply?", "rw?", "rewrite?", "try?", "have?", "observe?", "refine?", "hint?",
            "@["] do
    if (text.splitOn t).length > 1 then return true
  return hasHashCommand text

/-- Does the text write `set_option debug.*`? Those options can switch Lean's checks off
(`debug.skipKernelTC`), and no proof needs one. This is only an early, clear refusal: a
metaprogram sets options without this syntax, and what stops it is the audit's kernel replay. -/
def setsDebugOption (proof : String) : Bool := Id.run do
  let ws := words (dropCommentLines proof)
  for h : i in [0:ws.size] do
    if ws[i] == "set_option" && ws[i + 1]? == some "debug" then return true
  return false

/-- A compiler-printed declaration without its comment lines (a doc comment on one line, `-- ..`):
they carry source text and positions and mean nothing. -/
def stripComments (text : String) : String :=
  "\n".intercalate ((text.splitOn "\n").filter fun l =>
    let t := l.trimAscii.toString
    !(t.startsWith "--" || (t.startsWith "/--" && t.endsWith "-/" && (t.splitOn "-/").length == 2)))

private def declKeywords : List String :=
  ["def", "theorem", "structure", "inductive", "class", "abbrev", "axiom", "opaque"]

/-- The names a printed declaration defines, as word lists, and the classes of the unnamed
instances it declares. -/
def definedNames (text : String) : Array (Array String) × Array (Array String) := Id.run do
  let mut names := #[]
  let mut insts := #[]
  for l in text.splitOn "\n" do
    -- top-level lines only (a group's members are printed flush left too)
    if l.startsWith " " then continue
    let toks := (l.splitOn " ").filter (· != "")
    -- past the modifiers
    let rec go : List String → Option (String × List String)
      | t :: rest =>
        if t.startsWith "@[" || ["private", "protected", "noncomputable", "partial", "unsafe"].contains t then go rest
        else if declKeywords.contains t || t == "instance" then some (t, rest) else none
      | [] => none
    match go toks with
    | some ("instance", rest) =>
      -- `instance [binders] : Class Head where`
      match rest.dropWhile (· != ":") with
      | _ :: cls :: _ => insts := insts.push (words cls)
      | _ => insts := insts.push #[]
    | some (_, n :: _) => names := names.push (words n)
    | _ => pure ()
  return (names, insts)

/-- The node of a printed declaration. -/
def itemNode (text : String) : Node :=
  let (names, insts) := definedNames text
  let adds := wordSet text
  -- an instance printed with a type is that type's, and comes with it; one that stands alone
  -- (a trait impl) comes with its class; what is neither, or registers itself with a tactic,
  -- always
  if (text.splitOn "@[simp").length > 1 || (text.splitOn "attribute").length > 1 ||
      (text.splitOn "@[grind").length > 1 || (text.splitOn "@[ext").length > 1 then
    { names := #[], always := true, adds }
  else if !names.isEmpty then { names, adds, always := names.any (·.isEmpty) }
  else if !insts.isEmpty then { names := insts, adds, always := insts.any (·.isEmpty) }
  else { names := #[], always := true, adds }

/-- The keys of a Lean-proven law. -/
structure LeanKey where
  /-- For `proven`. -/
  fine  : String
  /-- For `failed`, and for everything when some proof text is opaque. -/
  whole : String
  /-- The closure covers the statements of the laws with these Lean names. -/
  stmts : List String
  /-- The closure mentions these words (extern axioms are among its declarations). -/
  fineIsWhole : Bool

/-- What every Lean key starts with: the compiler, Lean, the audit, the model's options and
prelude, and the laws printed among the declarations. -/
private def leanStart (fp ver audit : String) (m : ModelParts) : Sha256.Ctx :=
  -- the header without its comment, which counts functions and laws
  let opts := match m.header.splitOn "\n-/\n" with
    | [_, rest] => rest
    | _ => m.header
  let early := m.laws.filter (·.early)
  fields {} (["clever-lean-verdict-v1", fp, ver, audit, opts, m.prelude, toString early.length] ++
    early.flatMap fun l => [l.lean, l.stmt, l.extra, "\n".intercalate l.proof])

/-- The keys of every law of the model whose verdict Lean gives. (Laws of Clever's kernel and
laws without a proof get none.) -/
def leanKeys (fp ver audit : String) (m : ModelParts) : List (Option LeanKey) := Id.run do
  let proofOf (l : LawPart) : String := "\n".intercalate l.proof
  let mine (l : LawPart) : Bool := !l.unproved && !l.kernel
  unless m.laws.any mine do return m.laws.map fun _ => none
  let start := leanStart fp ver audit m
  let model := (fields start (["whole", m.decls, toString m.laws.length] ++
    m.laws.flatMap fun l =>
      [l.name, l.lean, l.kind, toString l.unproved, toString l.kernel, l.stmt, l.extra, proofOf l])).hex
  let wholeOf (l : LawPart) : String := keyOf ["clever-lean-verdict-v1 whole", model, l.name, l.lean, l.kind]
  if m.laws.any fun l => mine l && isOpaque (proofOf l) then
    return m.laws.map fun l => if mine l then
      some { fine := wholeOf l, whole := wholeOf l, stmts := m.laws.map (·.lean), fineIsWhole := true } else none
  -- the declarations (a model not split into them is one)
  let items := if m.items.isEmpty then [m.decls] else m.items
  let itemTexts := (items.map stripComments).toArray
  let itemNodes := itemTexts.map itemNode
  let usesBuilt (l : LawPart) : Bool :=
    (words (proofOf l)).any fun w => w.startsWith "clever_" || w.startsWith "clv"
  let preludeWords := if m.laws.any fun l => mine l && usesBuilt l then wordSet m.prelude else #[]
  let lawTexts := m.laws.toArray.map fun l =>
    (l.name, stripComments l.stmt, l.extra, if l.kernel || l.unproved then "" else proofOf l, l.lean)
  let lawNodes := (m.laws.toArray.zip lawTexts).map fun (l, (_, stmt, extra, proof, _)) =>
    ({ names := #[words l.lean]
       adds := wordSet (stmt ++ "\n" ++ extra ++ "\n" ++ proof) ++
         (if mine l && usesBuilt l then preludeWords else #[]) } : Node)
  let ix := mkIndex (itemNodes ++ lawNodes)
  let n := itemNodes.size
  -- every declaration and law is hashed once
  let itemHash := itemTexts.map fun t => Sha256.hexOfString t
  let lawHash := (m.laws.toArray.zip lawTexts).map fun (l, (name, stmt, extra, proof, lean)) =>
    keyOf [name, lean, l.kind, toString l.unproved, toString l.kernel, stmt, extra, proof]
  let eqLawful := (List.range m.laws.length).filter fun i =>
    (m.laws[i]?.map fun l => l.name.startsWith "Eq.lawful<").getD false
  let mut out := #[]
  for (l, i) in m.laws.zipIdx do
    if !mine l then
      out := out.push none
      continue
    let inSet := ix.closure #[] ((n + i) :: (if usesBuilt l then eqLawful.map (n + ·) else []))
    let its := (List.range n).filter (inSet[·]!)
    let laws := (List.range m.laws.length).filter fun j => inSet[n + j]!
    let fine := "sha256:" ++ (fields start (["fine", lawHash[i]!, toString its.length] ++
      its.map (itemHash[·]!) ++ laws.map (lawHash[·]!))).hex
    out := out.push (some {
      fine, whole := wholeOf l, stmts := laws.filterMap (fun j => (m.laws[j]?).map (·.lean)), fineIsWhole := false })
  return out.toList

/-- Does the closure of `k` hold the statement of every axiom of the model the verdict rests on?
(`Model.kernel.L`: law `L`. An `extern` axiom is asked for by name: not answered, so `false`.) -/
def coversAxioms (modelName : String) (k : LeanKey) (axioms : List String) : Bool :=
  let strip (s : String) := (s.replace "«" "").replace "»" ""
  let stmts := k.stmts.map strip
  k.fineIsWhole || axioms.all fun a =>
    let pk := s!"{modelName}.kernel."
    if a.startsWith pk then stmts.contains (strip (a.drop pk.length).toString)
    else !a.startsWith s!"{modelName}."

/-- Is a `failed` verdict of this proof the same in every run (no clock, no memory limit)? -/
def deterministicFailure (proof message : String) : Bool :=
  let has (t : String) : Bool := (message.splitOn t).length > 1
  !(words proof).contains "bv_decide" &&
    !["timeout", "timed out", "time limit", "eartbeat", "memory", "interrupt", "stack overflow",
      "recursion depth", "exited", "killed", "solver", "adds declaration",
      "kernel rejects"].any has

/-! ## Core -/

/-- One declaration of the program: its name, what it names, its canonical bytes' hash. -/
structure Chunk where
  name : String
  refs : List String
  hash : String
  /-- The scripts in it (proofs of `ensures`, invariants, a law's proof). -/
  scripts : List String

private def repr0 {α : Type} [Repr α] (x : α) : String := (reprPrec x 0).pretty (width := 1000000)

open Hash in
/-- The named canonical form of a definition: `Hash.Canon`'s for types and expressions, and every
other attribute of the declaration. -/
def defForm (loops : List (Pos × String)) : Hash.Def → W Unit
  | .func f | .generic f => do
    tag "K.fun"; text f.name
    -- everything that is not an expression and has no position, by `Repr`: a new attribute of
    -- `Func` is covered as soon as it exists
    text (repr0 { f with pos := {}, params := [], body := none, requires := [], ensures := [],
                         loopInvs := [], decreases := [] })
    modify fun s => { s with loops := loops ++ f.loopInvs.zipIdx.map fun (li, k) => (li.pos, s!"invariant {k}") }
    if let some (g, args) := f.instOf then do tag "inst"; ref g; list args ty
    opt f.models ref
    opt f.native ref
    list f.bounds fun (v, trs) => do text v; list trs ref
    list f.recGroup ref
    list f.params fun p => do
      param p; labels p.labels; bind p.name; text p.name
    ty f.ret
    list f.requires fun r => do expr r.clause; bool r.boundary
    list f.decreases expr
    opt f.body expr
    list f.ensures fun e => do expr e.claim; opt e.proof text
    list f.loopInvs fun li => do expr li.claim; opt li.start text; opt li.step text
  | .const c => do tag "K.const"; text c.name; ty c.ty; value c.value; expr c.init
  | .data d => do
    tag "K.data"; text (repr0 { d with fields := [], variants := [] })
    if let some (g, args) := d.instOf then do tag "inst"; ref g; list args ty
    let fld (fd : FieldDef) : W Unit := do text fd.name; ty fd.ty; labels fd.labels; bool fd.boxed
    list d.fields fld
    list d.variants fun v => do text v.name; nat v.discr; list v.fields fld
  | .law l => do
    tag "K.law"; text l.name
    list l.params fun p => do param p; labels p.labels; bind p.name; text p.name
    expr l.claim
    opt l.proof text
    opt l.hostParams (list · ty)

private def scriptsOf : Hash.Def → List String
  | .func f | .generic f =>
    f.ensures.filterMap (·.proof) ++ f.loopInvs.flatMap fun li => [li.start, li.step].filterMap id
  | .law l => l.proof.toList
  | _ => []

instance : Inhabited Hash.Def := ⟨.law { name := "", params := [], claim := .unit .unit }⟩

/-- The program's declarations, hashed when asked for. -/
structure CoreIndex where
  prog   : Program
  fp     : String
  defs   : Array Hash.Def
  /-- A name's declarations. -/
  byName : Std.HashMap String (List Nat)
  /-- The last component of a name, without type arguments. -/
  byLast : Std.HashMap String (List Nat)
  /-- The words of the type arguments in an impl's name (`Eq.eq<Point>`), and of the owner of a
  member (`Point.norm`). -/
  byType : Std.HashMap String (List Nat)
  /-- Tables every key holds. -/
  tables : String
  loops  : List (Pos × String)

private def isFunc : Hash.Def → Bool
  | .func _ | .generic _ => true
  | _ => false

private def lastOf (n : String) : String :=
  let base := (n.splitOn "<").headD n
  (words base).back?.getD base

private def push (m : Std.HashMap String (List Nat)) (k : String) (i : Nat) :
    Std.HashMap String (List Nat) := m.alter k fun o => some (i :: o.getD [])

def coreIndex (fp : String) (p : Program) : CoreIndex := Id.run do
  let defs := (Hash.defsOf p ++ p.ctFuncs.map fun (c : String × Func) => Hash.Def.func c.2).toArray
  let mut byName : Std.HashMap String (List Nat) := {}
  let mut byLast : Std.HashMap String (List Nat) := {}
  let mut byType : Std.HashMap String (List Nat) := {}
  let datas : Std.HashSet String := p.datas.foldl (fun s d => s.insert d.name) {}
  for h : i in [0:defs.size] do
    let n := defs[i].name
    byName := push byName n i
    byLast := push byLast (lastOf n) i
    if isFunc defs[i] then
      let base := (n.splitOn "<").headD n
      let args := ((n.drop base.length).toString)
      for w in (wordSet args) do byType := push byType w i
      let owner := (base.splitOn ".").headD base
      if owner != base || datas.contains owner then
        for w in wordSet owner do byType := push byType w i
  let tables := keyOf ["clever-core-tables-v1", repr0 p.traits, repr0 p.impls, repr0 p.genericImpls,
    repr0 p.caps, repr0 p.worldCaps, repr0 p.worldModels]
  return { prog := p, fp, defs, byName, byLast, byType, tables
           loops := p.loopHints.map fun (q, u) => (q, if u then "@unroll" else "@rolled") }

def CoreIndex.chunk (ix : CoreIndex) (i : Nat) : Chunk :=
  let d := ix.defs[i]!
  let st := (((defForm ix.loops d).run fun _ => none).run { named := true }).2
  { name := d.name, refs := st.seen.eraseDups
    hash := Sha256.hex st.out, scripts := scriptsOf d }

/-- The chunks computed so far (several keys share most of theirs). -/
abbrev Chunks := Std.HashMap Nat Chunk

/-- The declarations in the closure of the declarations named `roots`, in program order. -/
def CoreIndex.closure (ix : CoreIndex) (roots : List String) (memo : Chunks) :
    List Nat × Chunks := Id.run do
  let mut memo := memo
  let mut inSet : Std.HashSet Nat := {}
  let mut todo : List Nat := roots.flatMap fun r => ix.byName.getD r []
  -- the scripts' words, once a script can name something
  let mut scriptWords : Std.HashSet String := {}
  let mut haveScript := false
  let mut datas : List String := []
  while !todo.isEmpty do
    let batch := todo
    todo := []
    for i in batch do
      if inSet.contains i then continue
      inSet := inSet.insert i
      let c ← match memo[i]? with
        | some c => pure c
        | none => pure (ix.chunk i)
      memo := memo.insert i c
      for r in c.refs do
        for j in ix.byName.getD r [] do
          unless inSet.contains j do todo := j :: todo
      for s in c.scripts do
        haveScript := true
        for w in words s do
          unless scriptWords.contains w do
            scriptWords := scriptWords.insert w
            for j in ix.byLast.getD w [] do
              unless inSet.contains j do todo := j :: todo
      if let .data d := ix.defs[i]! then
        datas := ((d.name.splitOn "<").headD d.name) :: datas
    -- an expression of a script may use an operator, method or index of a type of the closure
    if haveScript then
      for d in datas do
        for w in wordSet d do
          for j in ix.byType.getD w [] do
            unless inSet.contains j do todo := j :: todo
      datas := []
  return ((inSet.toList.mergeSort (· ≤ ·)), memo)

/-- The key of the verdict of Clever's kernel on `what` (a law's, clause's or invariant's name),
whose declaration is `root`; `none` when the program declares no `root`. -/
def CoreIndex.key (ix : CoreIndex) (what root : String) (memo : Chunks) :
    Option String × Chunks := Id.run do
  if (ix.byName.getD root []).isEmpty then return (none, memo)
  let (is, memo) := ix.closure [root] memo
  let mut out : List String := []
  for i in is do
    if let some c := memo[i]? then out := c.hash :: c.name :: out
  return (some (keyOf (["clever-kernel-verdict-v1", ix.fp, what, root, ix.tables] ++ out)), memo)

/-- The key of the whole program (with `extra` facts). -/
def CoreIndex.programKey (ix : CoreIndex) (kind : String) (extra : List String) (memo : Chunks) :
    String × Chunks := Id.run do
  let mut memo := memo
  let mut out : List String := []
  for i in [0:ix.defs.size] do
    let c ← match memo[i]? with
      | some c => pure c
      | none => pure (ix.chunk i)
    memo := memo.insert i c
    out := c.hash :: out
  let p := ix.prog
  -- every other table, by `Repr`; positions are left out (hints are at their loops)
  let rest := repr0 { p with
    warnings := [], consts := [], datas := [], funcs := [], laws := [], generics := []
    loopHints := [], ctFuncs := [], reduces := [] }
  return (keyOf (["clever-program-v1", kind, ix.fp, rest, repr0 (p.reduces.map (·.2)),
    repr0 (p.ctFuncs.map (·.1)), toString extra.length] ++ extra ++ out), memo)

end Clever.Proof.DepKey
