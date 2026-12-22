import Clever.Driver
import Clever.Tools.Gen
import Clever.Proof.Key

/-!
# Clever.Tools.Test — `clever test` (SPEC-v1 §11.1)

Runs every law, and every `ensures` law, in the reference interpreter on generated inputs
(`Tools/Gen.lean`) and reports a shrunk counterexample.

**A law as a function.** For tooling only, each law becomes a Core function that returns
`Bool`, added to a copy of the program and lowered with it on the reference path (no
optimizer, no proofs):

* `law L(params): claim` becomes `law$L(params): Bool = claim`. The law passes on an input
  iff the call returns `true`; `false` **or a trap** is a counterexample.
* The `k`-th `ensures` clause of `f` becomes `ensures$f$k(params, old.q.., result..): Bool`.
  An input is run in the three steps of §6.2 and §11.1: (1) and (2) call `f` itself, which
  checks its `requires` and runs the body; if that call **traps the input is discarded**
  (the law only speaks about calls that return). (3) The clause is evaluated on the
  arguments, the returned value and the final `&mut` values; `false` or a trap here is a
  counterexample. If fewer than 1% of the inputs reach step 3 the law is reported
  **untested**.

A law that passes here is *tested*, never *proven* (§1.2 rule 4).

Owner: tooling.
-/

namespace Clever.Tools

open Clever.Core (Ty Value Func Law Param Ensures Program)
open Clever.Flow (Module)

/-- One law the tools can run. -/
structure LawCase where
  /-- `L`, or `f.ensures.k`. -/
  name    : String
  /-- `law` or `ensures`. -/
  kind    : String
  /-- The function an `ensures` law is about, and the clause's index. -/
  func    : Option Func := none
  index   : Nat := 0
  /-- The synthesized Core function that evaluates the claim. -/
  checker : String
  /-- The parameters inputs are generated for (the law's, or the function's). -/
  params  : List Param
  /-- Their types before `String` was erased, when one mentions it (inputs are generated at
  these types, then passed as their bytes). -/
  genTys  : Option (List Ty) := none
  pos     : Clever.Pos := {}
  deriving Inhabited

def lawCheckerName (l : String) : String := "law$" ++ l
def ensuresCheckerName (f : String) (k : Nat) : String := s!"ensures${f}${k}"

/-- `law$L(params): Bool = claim`. -/
def lawChecker (l : Law) : Func :=
  { pos := l.pos, name := lawCheckerName l.name, params := l.params, ret := .bool,
    body := some l.claim }

/-- Parameters that carry the result of `f` into an `ensures` checker, named as Elab names
them inside the clause. -/
def resultParams (f : Func) : List Param :=
  match f.ret with
  | .tuple ts => ts.zipIdx.map fun (t, j) => { name := s!"result.{j}", ty := t }
  | .unit => []
  | t => [{ name := "result", ty := t }]

/-- `ensures$f$k(params, old.q.., result..): Bool = clause`. -/
def ensuresChecker (f : Func) (k : Nat) (e : Ensures) : Func :=
  let olds := (f.params.filter (·.mode == .refMut)).map fun q =>
    { q with name := s!"old.{q.name}", mode := .ref }
  { pos := e.pos, name := ensuresCheckerName f.name k,
    params := f.params ++ olds ++ resultParams f, ret := .bool, body := some e.claim }

/-- Does the type mention a map or a set? -/
partial def mentionsMap : Ty → Bool
  | .adt "std$Map" _ | .adt "std$Set" _ => true
  | .array e _ | .slice e | .buf e => mentionsMap e
  | .tuple ts | .adt _ ts => ts.any mentionsMap
  | _ => false

/-- The parameter types of `f` as written when one is a map or a set (inputs are generated at
those, `Harness.materialize`); otherwise `none`, the erased types as before. -/
def mapSig (f : Func) : Option (List Ty) :=
  match f.hostSig with
  | some (ts, _) => if ts.any mentionsMap then some ts else none
  | none => none

/-- The laws of a program, in the order `clever prove` lists them: laws, then `ensures`. -/
def lawCases (p : Program) : List LawCase :=
  p.laws.map (fun l =>
    { name := l.name, kind := "law", checker := lawCheckerName l.name, params := l.params,
      pos := l.pos, genTys := l.hostParams }) ++
  p.funcs.flatMap fun f => f.ensures.zipIdx.map fun (e, k) =>
    { name := Core.ensuresName f.name k, kind := "ensures", func := some f, index := k,
      checker := ensuresCheckerName f.name k, params := f.params, pos := e.pos,
      genTys := mapSig f }

/-- A program with its law checkers, lowered for the reference interpreter. -/
structure Harness where
  /-- The program as written. -/
  source : Program
  /-- The program plus one checker function per law. -/
  core   : Program
  module : Module
  cases  : List LawCase
  gen    : GenEnv
  /-- Instruction budget of one call. -/
  fuel   : Nat := 50000000
  /-- `module` compiled for the interpreter, once: entry `k` for calls whose buffers take at most
  `bufBytes k` bytes, made when the first such call comes (tasks share it). -/
  prepared : Array (Thunk (Except String Flow.Interp.Prepared)) := #[]

/-- The buffer sizes modules are compiled for (`Harness.prepared`): 256 bytes to 16 MiB. -/
def bufBytes (k : Nat) : Nat := 256 * 4 ^ k

def Harness.build (p : Program) (fuel : Nat := 50000000) : Except String Harness := do
  let checkers := p.laws.map lawChecker ++
    p.funcs.flatMap fun f => f.ensures.zipIdx.map fun (e, k) => ensuresChecker f k e
  let core := { p with funcs := p.funcs ++ checkers }
  let module ← Driver.toFlow core .interp
  pure { source := p, core, module, cases := lawCases p,
         gen := { GenEnv.ofProgram p with maps := true }, fuel
         prepared := (Array.range 9).map fun k =>
           Thunk.mk fun _ => Flow.Interp.prepare { fuel } module (bufBytes k) }

/-- Run `fn` in the reference interpreter. -/
def Harness.call (h : Harness) (fn : String) (args : List Value) :
    Except String Flow.Interp.RunResult :=
  Flow.Interp.runFunctionVia (fun cfg m fn args mem heap cells => do
    -- the data segments sit above the space for the buffers, not right above the buffers: no
    -- program can tell
    let some (k : Nat) := (List.range h.prepared.size).find? (mem.size ≤ bufBytes ·)
      | Flow.Interp.callFuncWith cfg m fn args mem heap cells
    let some P := h.prepared[k]? | Flow.Interp.callFuncWith cfg m fn args mem heap cells
    Flow.Interp.callPrepared (← P.get) cfg.fuel fn args mem heap cells)
    { fuel := h.fuel } h.core h.module fn args

/-- What one input says about a law. -/
inductive Verdict where
  | pass
  /-- `ensures` only: the call did not return (a `requires` failed or the body trapped). -/
  | discard
  /-- A counterexample; `shown` are extra `name = value` lines (the result of the call). -/
  | fail (why : String) (shown : List (String × Value))
  deriving Inhabited

/-- A `&mut` slice comes back as an array of the same length. -/
private def likeParam (p : Param) (v : Value) : Value :=
  match p.ty, v with
  | .slice e, .array _ xs => .slice e xs
  | _, v => v

def Harness.runCase (h : Harness) (c : LawCase) (args : List Value) : Except String Verdict := do
  let judge (r : Flow.Interp.RunResult) (shown : List (String × Value)) : Verdict :=
    match r.outcome with
    | .ok (.bool true) => .pass
    | .ok _ => .fail "claim is false" shown
    | .error reason => .fail s!"evaluating the claim traps ({reason})" shown
  match c.func with
  | none => pure (judge (← h.call c.checker args) [])
  | some f =>
    let r ← h.call f.name args
    match r.outcome with
    | .error _ => pure .discard
    | .ok v =>
      let finals := (f.params.zip args).map fun (p, a) =>
        if p.mode == .refMut then ((r.mutated.lookup p.name).map (likeParam p)).getD a else a
      let olds := (f.params.zip args).filterMap fun (p, a) =>
        if p.mode == .refMut then some a else none
      let results := match f.ret, v with
        | .tuple _, .tuple vs => vs
        | .unit, _ => []
        | _, v => [v]
      let shown := ((resultParams f).map (·.name)).zip results ++
        r.mutated.map fun (n, x) => (s!"{n} (at exit)", x)
      pure (judge (← h.call c.checker (finals ++ olds ++ results)) shown)

/-- The outcome of testing one law. -/
structure LawResult where
  name     : String
  kind     : String
  /-- `ok`, `fail`, `untested` or `error`. -/
  status   : String
  /-- Inputs run. -/
  inputs   : Nat := 0
  /-- Inputs on which the claim was evaluated (all of them for a plain law). -/
  accepted : Nat := 0
  why      : String := ""
  /-- The shrunk counterexample: parameters, then what the call returned. -/
  cex      : List (String × Value) := []
  deriving Inhabited

/-- A generated value fitted to the type the erased program takes (`Strings.erase` turns
`String` into `Bytes` in signatures and type arguments, while records and enums keep their
`String` fields): a `String` where `Bytes` is expected becomes its bytes. -/
partial def fitTo (env : Core.RecordEnv) (t : Ty) (v : Value) : Value :=
  match t, v with
  | .buf (.uint .w8), .str bs => .buf (.uint .w8) (bs.map (.uint .w8 ·))
  | .buf e, .buf _ xs => .buf e (xs.map (fitTo env e))
  | .array e _, .array _ xs => .array e (xs.map (fitTo env e))
  | .record r, .record _ xs => match env.find? r with
    | some d => .record r ((xs.zip d.fields).map fun (x, f) => fitTo env f.ty x)
    | none => v
  | t@(.adt ..), .variant _ vn xs => match env.enumDef? t with
    | some d => match d.variant? vn with
      | some (_, vd) => .variant t vn ((xs.zip vd.fields).map fun (x, f) => fitTo env f.ty x)
      | none => v
    | none => v
  | _, v => v

/-- A generated value of the type `t` as written, its maps and sets (`mapEntries`) built by
the program's own helpers in the reference interpreter (`clvMap_K_V_set`, `clvSet_K_add`, or a
wide map's `clvMapW_..set`, SPEC-v3 §17.1), one entry after the other from the empty map, so
every map a law sees is one the program could have made. -/
partial def Harness.materialize (h : Harness) (t : Ty) (v : Value) : Except String Value := do
  let env := h.core.recordEnv
  let fit (t : Ty) (x : Value) : Except String Value := do
    pure (fitTo env (Core.Strings.eraseTy t) (← h.materialize t x))
  match t, v with
  | .adt "std$Map" [_, _], .variant _ _ [.buf _ _, .buf _ _]
  | .adt "std$Set" [_], .variant _ _ [.buf _ _] =>
    let (ks, vs?) := match v with
      | .variant _ _ [.buf _ ks, .buf _ vs] => (ks, some vs)
      | .variant _ _ [.buf _ ks] => (ks, none)
      | _ => ([], none)
    let (kt, vt?) := match t with
      | .adt _ [k, v] => (k, some v)
      | .adt _ [k] => (k, none)
      | _ => (t, none)
    let some (pre, _) := Core.MapGen.info? t | throw s!"internal error: no map helpers for {t}"
    -- the empty map is the empty buffer (`GenEnv.canGen`: no wide map)
    let mut m : Value := .buf (.uint .w8) []
    let fn := pre ++ (if vs?.isSome then "set" else "add")
    for (k, j) in ks.zipIdx do
      -- a byte-string key is passed as `&Bytes`, a borrowed view
      let kx ← match ← fit kt k with
        | .buf (.uint .w8) bs => pure (Value.slice (.uint .w8) bs)
        | x => pure x
      let args ← match vs?, vt? with
        | some vs, some vt => do pure [m, kx, ← fit vt (vs.getD j .unit)]
        | _, _ => pure [m, kx]
      let r ← h.call fn args
      match r.outcome, r.mutated.lookup "m" with
      | .ok _, some m' => m := m'
      | .error e, _ => throw s!"building a generated {t} traps in `{fn}` ({e})"
      | .ok _, none => throw s!"internal error: `{fn}` returned no map"
    pure m
  | .record r, .record n xs => match env.find? r with
    | some d => pure (.record n (← (xs.zip d.fields).mapM fun (x, f) => h.materialize f.ty x))
    | none => pure v
  | t@(.adt ..), .variant ty vn xs => match env.enumDef? t with
    | some d => match d.variant? vn with
      | some (_, vd) => pure (.variant ty vn (← (xs.zip vd.fields).mapM fun (x, f) => h.materialize f.ty x))
      | none => pure v
    | none => pure v
  | .buf e, .buf ee xs => pure (.buf ee (← xs.mapM (h.materialize e)))
  | .array e _, .array ee xs => pure (.array ee (← xs.mapM (h.materialize e)))
  | .slice e, .slice ee xs => pure (.slice ee (← xs.mapM (h.materialize e)))
  | _, v => pure v

/-- The value classes with `requires` of the program: those with a checked constructor
`C$new` (SPEC-v3 §1.2). -/
def Harness.checkedClasses (h : Harness) : List String :=
  (h.core.recordEnv.filter (!·.isEnum) |>.map (·.name)).filter fun r => (h.core.findFunc? (r ++ "$new")).isSome

/-- Does a value of the type `t` (as written) hold a value class of `cs`? -/
partial def holdsClass (env : Core.RecordEnv) (cs : List String) (seen : List String) : Ty → Bool
  | .array e _ | .slice e | .buf e => holdsClass env cs seen e
  | .adt "std$Map" [_, v] => holdsClass env cs seen v
  | .record r => cs.contains r || (!seen.contains r &&
      (((env.find? r).map (·.fields.any (holdsClass env cs (r :: seen) ·.ty))).getD false))
  | t@(.adt n _) => !seen.contains n && match env.enumDef? t with
    | some d => d.variants.any (·.fields.any (holdsClass env cs (n :: seen) ·.ty))
    | none => false
  | _ => false

/-- Is every value class with `requires` inside the (erased, materialized) value `v` valid:
does its checked constructor `C$new` return on its fields (SPEC-v3 §1.2: derived `Arbitrary`
generates through the checked constructor)? `cs`: the classes to check. -/
partial def Harness.valid (h : Harness) (cs : List String) (v : Value) : Except String Bool := do
  match v with
  | .record r xs =>
    for x in xs do
      unless ← h.valid cs x do return false
    if cs.contains r then
      let res ← h.call (r ++ "$new") xs
      if let .error _ := res.outcome then return false
    pure true
  | .array _ xs | .slice _ xs | .buf _ xs | .variant _ _ xs | .tuple xs =>
    for x in xs do
      unless ← h.valid cs x do return false
    pure true
  | _ => pure true

/-- The arguments a call takes for the generated `args` (of the written types `tys`, the
parameters' erased types `ps`): maps built, strings as their bytes (`fitTo`); `none` when a
value class in them breaks its `requires` (the input is then not one the law speaks about). -/
def Harness.prepare (h : Harness) (cs : List String) (tys : List Ty) (ps : List Param)
    (args : List Value) : Except String (Option (List Value)) := do
  let env := h.core.recordEnv
  let mut out := #[]
  for ((t, q), a) in (tys.zip ps).zip args do
    let x := fitTo env q.ty (← h.materialize t a)
    unless cs.isEmpty do
      unless ← h.valid cs x do return none
    out := out.push x
  pure (some out.toList)

/-- The inputs of a run over the written types `tys`, and the classes whose `requires` filter
them. When a parameter holds a value class with `requires`, eight times as many random
inputs are drawn, and `run` stops after as many valid ones as an unfiltered run has; fewer than a tenth of
that is `untested`. -/
def Harness.inputsFor (h : Harness) (tys : List Ty) (n seed : Nat) :
    List (List Value) × List String × Nat :=
  let cs := h.checkedClasses.filter fun c => tys.any (holdsClass h.core.recordEnv [c] [])
  let plain := h.gen.inputs tys n seed
  if cs.isEmpty then (plain, [], plain.length)
  else (h.gen.inputs tys (n * 8) seed, cs, plain.length)

/-- Test one law on the edge inputs and `n` random inputs of `seed`. -/
def Harness.testLaw (h : Harness) (c : LawCase) (n seed : Nat) : LawResult := Id.run do
  let base : LawResult := { name := c.name, kind := c.kind, status := "ok" }
  let tys := c.genTys.getD (c.params.map (·.ty))
  if let some (p, t) := (c.params.zip tys).find? fun (_, t) => !h.gen.canGen t then
    return { base with status := "untested"
                       why := s!"no generator for parameter `{p.name}: {t}`" }
  let (inputs, cs, want) := if c.params.isEmpty then ([[]], [], 1) else h.inputsFor tys n seed
  -- a generated `String` is passed as its bytes (the program sees `Bytes`, `Strings.erase`),
  -- a map built (`materialize`); shrinking works on the strings (whose characters it leaves
  -- alone) and on a map's entries. An input whose value class breaks its `requires` is
  -- skipped, and so is a shrunk one.
  let run (a : List Value) : Except String (Option Verdict) := do
    match ← h.prepare cs tys c.params a with
    | some xs => pure (some (← h.runCase c xs))
    | none => pure none
  let mut ran := 0
  let mut accepted := 0
  let mut invalid := 0
  for args in inputs do
    if ran ≥ want then break
    match run args with
    | .error e => return { base with status := "error", inputs := ran, accepted, why := e }
    | .ok none => invalid := invalid + 1
    | .ok (some .pass) => ran := ran + 1; accepted := accepted + 1
    | .ok (some .discard) => ran := ran + 1
    | .ok (some (.fail ..)) =>
      ran := ran + 1
      let bad (a : List Value) : Bool := match run a with
        | .ok (some (.fail ..)) => true
        | _ => false
      let small := shrink bad args
      let (why, shown) := match run small with
        | .ok (some (.fail w s)) => (w, s)
        | _ => ("claim is false", [])
      return { base with status := "fail", inputs := ran, accepted := accepted + 1, why,
                         cex := (c.params.map (·.name)).zip small ++ shown }
  if ran * 10 < want then
    return { base with status := "untested", inputs := ran, accepted,
                       why := s!"the requires of {", ".intercalate (cs.map (s!"`{Value.srcName ·}`"))} too narrow for random generation ({ran} of {ran + invalid} generated inputs valid)" }
  if accepted * 100 < ran then
    return { base with status := "untested", inputs := ran, accepted,
                       why := s!"requires too narrow for random testing ({accepted} of {ran} accepted)" }
  return { base with inputs := ran, accepted }

/-- `testLaw` for each of `cases`, in tasks of their own; the results in the order of `cases`. The
inputs depend on the seed alone, so scheduling cannot show in a result. -/
def Harness.testLaws (h : Harness) (cases : List LawCase) (n seed : Nat) : List LawResult :=
  (Par.parMap (h.testLaw · n seed) cases.toArray (minChunk := 1)).toList

/-- Test every law (or only `only`). -/
def Harness.testAll (h : Harness) (n seed : Nat) (only : Option String := none) : List LawResult :=
  h.testLaws (h.cases.filter fun c => only.all (· == c.name)) n seed

/-- The report lines of one law (SPEC-v1 §11.1). `cmd` is the command whose rerun line is
printed: `clever test`, or `clever script --test` for a script (`clever test` does not
elaborate a `.clvs`). -/
def LawResult.lines (r : LawResult) (file : String) (n seed : Nat) (cmd : String := "clever test") :
    List String :=
  match r.status with
  | "ok" =>
    [if r.kind == "ensures" && r.accepted != r.inputs then
       s!"ok law {r.name} ({r.inputs} inputs, {r.accepted} returned)"
     else s!"ok law {r.name} ({r.inputs} inputs)"]
  | "fail" =>
    [s!"FAIL law {r.name}: {r.why}"] ++ r.cex.map (fun (x, v) => s!"  {x} = {v.render}") ++
    [s!"  rerun: {cmd} {file} --law {r.name} --seed {seed} --n {n}"]
  | "untested" => [s!"untested law {r.name}: {r.why}"]
  | _ => [s!"error law {r.name}: {r.why}"]

def jsonStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
    else if c.toNat < 32 then " " else c.toString) ++ "\""

def LawResult.json (r : LawResult) : String :=
  let cex := ", ".intercalate (r.cex.map fun (x, v) => s!"{jsonStr x}: {jsonStr v.render}")
  "{ " ++ ", ".intercalate
    ([s!"\"name\": {jsonStr r.name}", s!"\"kind\": {jsonStr r.kind}",
      s!"\"status\": {jsonStr r.status}", s!"\"inputs\": {r.inputs}",
      s!"\"accepted\": {r.accepted}"] ++
     (if r.why.isEmpty then [] else [s!"\"message\": {jsonStr r.why}"]) ++
     (if r.cex.isEmpty then [] else ["\"counterexample\": { " ++ cex ++ " }"])) ++ " }"

/-! ## In-source tests (SPEC-v3 §8.11) -/

/-- The program of `src` with its tests lowered (`Syntax.Tests.lower`), checked, and the tests. -/
def frontendTests (src : String) : Except String (Program × List Syntax.Tests.TestCase) :=
  (do
    let (ast, r?) ← Driver.parseResolved src (keepTests := true)
    let (ast', cases) ← Syntax.Tests.lower ast
    let core ← Driver.checkAst ast'
    pure (← Driver.sealPackages src core r?, cases)).mapError (Pkg.relocate src)

/-- `line:col` of a position of the program's text, in its own file (`Pkg.relocate`). -/
def placeOf (src : String) (p : Clever.Pos) (what : String) : String :=
  Pkg.relocate src s!"{p.line}:{p.col}: {what}"

/-- The outcome of one test. -/
structure TestResult where
  name   : String
  /-- `ok`, `fail`, `untested` or `error`. -/
  status : String
  inputs : Nat := 0
  lines  : List String := []
  deriving Inhabited

/-- Run test `t` (on `n` generated inputs of `seed` when it has parameters). -/
def Harness.runTest (h : Harness) (src : String) (t : Syntax.Tests.TestCase) (n seed : Nat) :
    TestResult := Id.run do
  let base : TestResult := { name := t.name, status := "ok" }
  let some f := h.core.findFunc? t.fn | return { base with status := "error", lines := ["the lowered test is missing (a compiler bug)"] }
  let tys := (mapSig f).getD (f.params.map (·.ty))
  if let some (q, t) := (f.params.zip tys).find? fun (_, t) => !h.gen.canGen t then
    return { base with status := "untested", lines := [s!"no generator for parameter `{q.name}: {t}`"] }
  let (inputs, cs, want) := if f.params.isEmpty then ([[]], [], 1) else h.inputsFor tys n seed
  let shownArgs (args : List Value) : List String :=
    (f.params.zip args).map fun (q, a) => s!"  {q.name} = {a.render}"
  -- the two sides of a check, as its probe returns them: a pair of scalars is a `tuple`, a
  -- pair with an aggregate (record, array, enum) the record `Tuple$2<..>` (SPEC-v3 §8.11:
  -- both values are printed, whatever their type)
  let sidesOf (v : Value) : Option (Value × Value) := match v with
    | .tuple [a, b] => some (a, b)
    | .record r [a, b] => if r.startsWith (Core.Ty.tupleRecName 2 ++ "<") then some (a, b) else none
    | _ => none
  -- one prepared input: `none` if the test passes on it, else its result
  let runOne (args : List Value) : Option TestResult := Id.run do
    match h.call t.fn args with
    | .error e => return some { base with status := "error", lines := [e] }
    | .ok r =>
      match r.outcome with
      | .error reason =>
        return some { base with status := "fail",
                                lines := [placeOf src t.pos s!"the test traps ({reason})"] ++ shownArgs args }
      | .ok (.uint _ 0) => pure ()
      | .ok (.uint _ code) =>
        let c := (t.checks.find? (·.code == code)).getD default
        let mut ls := [placeOf src c.pos s!"{c.kind} failed"]
        if let some pr := c.probe then
          if let .ok { outcome := .ok v, .. } := h.call pr args then
            if let some (a, b) := sidesOf v then
              ls := ls ++ (if c.kind == "checkEq" then [s!"  got  {a.render}", s!"  want {b.render}"]
                else [s!"  left  {a.render}", s!"  right {b.render}"])
        return some { base with status := "fail", lines := ls ++ shownArgs args }
      | .ok v => return some { base with status := "error", lines := [s!"the test returned {v.render} (a compiler bug)"] }
    -- each `checkTrap`: its probe must trap
    for c in t.checks.filter (·.kind == "checkTrap") do
      let some pr := c.probe | continue
      match h.call pr args with
      | .error e => return some { base with status := "error", lines := [e] }
      | .ok r =>
        match r.outcome with
        | .error reason =>
          if let some want := c.reason then
            unless (toString reason).contains want do
              let ls := [placeOf src c.pos s!"checkTrap: it trapped with `{reason}`, not `{want}`"] ++ shownArgs args
              return some { base with status := "fail", lines := ls }
        | .ok v =>
          let ls := [placeOf src c.pos s!"checkTrap: the expression did not trap (it gave {v.render})"] ++ shownArgs args
          return some { base with status := "fail", lines := ls }
    return none
  let mut ran := 0
  for args0 in inputs do
    if ran ≥ want then break
    let args ← match h.prepare cs tys f.params args0 with
      | .ok (some xs) => pure xs
      | .ok none => continue
      | .error e => return { base with status := "error", inputs := ran, lines := [e] }
    ran := ran + 1
    match runOne args with
    | none => pure ()
    | some r =>
      if r.status != "fail" || f.params.isEmpty then return { r with inputs := ran }
      -- SPEC-v3 §8.11: a test with parameters runs like a law, so its failing input is
      -- shrunk as a law's is (§7.2: integers toward 0 and the edges)
      let bad (a : List Value) : Bool := match h.prepare cs tys f.params a with
        | .ok (some xs) => (runOne xs).any (·.status == "fail")
        | _ => false
      let small := shrink bad args0
      let smallRes := match h.prepare cs tys f.params small with
        | .ok (some xs) => (runOne xs).getD r
        | _ => r
      return { smallRes with inputs := ran }
  return { base with inputs := ran }

/-- The laws `clever prove` proved for exactly this source: the proven entries of the
manifest beside `file` (`F.proofs.json`) when its source hash is `src`'s. -/
def provenLaws (file src : String) : IO (List String) := do
  let m := Driver.stripSourceExt file ++ ".proofs.json"
  unless ← System.FilePath.pathExists m do return []
  let (_, h, entries) := Proof.parseManifestFull (← IO.FS.readFile m)
  if h != Proof.sourceHash src then return []
  return (entries.filter (·.status.startsWith "proven")).map (·.name)

/-- Counts of a run of `clever test`. -/
structure TestTotals where
  laws    : Nat := 0
  lawsOk  : Nat := 0
  proven  : Nat := 0
  tests   : Nat := 0
  failed  : Nat := 0
  errors  : Nat := 0
  untested : Nat := 0

/-- `clever test` of one file: its tests, then its laws (those `clever prove` proved for this
source are skipped unless `all`). Prints the report; returns the counts. -/
def testFile (file : String) (law : Option String) (n seed : Nat) (json all : Bool) :
    IO (Option TestTotals) := do
  let src ← try Driver.loadSource file catch e => IO.eprintln s!"clever: cannot read {file}: {e}"; return none
  let (core, tests) ← match frontendTests src with
    | .ok r => pure r
    | .error e => IO.eprintln (Driver.formatError file e); return some { errors := 1 }
  let h ← match Harness.build core with
    | .ok h => pure h
    | .error e => IO.eprintln (Driver.formatError file e); return some { errors := 1 }
  if let some l := law then
    unless h.cases.any (·.name == l) || tests.any (·.name == l) do
      IO.eprintln s!"clever test: {file} has no law named `{l}` (nor a test)"
      return none
  let proven ← if all then pure [] else provenLaws file src
  let mut tot : TestTotals := {}
  -- tests
  let tests := tests.filter fun t => law.all (· == t.name)
  let tres := (Par.parMap (h.runTest src · n seed) tests.toArray (minChunk := 1)).toList
  -- laws
  let cases := h.cases.filter fun c => law.all (· == c.name) && !c.name.startsWith Syntax.Tests.fnPrefix
  let skipped := cases.filter (proven.contains ·.name)
  let results := h.testLaws (cases.filter (!proven.contains ·.name)) n seed
  if json then
    let tj := tres.map fun r =>
      "{ " ++ s!"\"test\": {jsonStr r.name}, \"status\": {jsonStr r.status}, \"inputs\": {r.inputs}" ++
      (if r.lines.isEmpty then "" else s!", \"message\": {jsonStr ("\n".intercalate r.lines)}") ++ " }"
    IO.println ("{ \"source\": " ++ jsonStr file ++ s!", \"seed\": {seed}, \"n\": {n},\n  \"tests\": [\n    " ++
      ",\n    ".intercalate tj ++ " ],\n  \"proven\": [" ++ ", ".intercalate (skipped.map (jsonStr ·.name)) ++
      "],\n  \"laws\": [\n    " ++ ",\n    ".intercalate (results.map (·.json)) ++ " ] }")
  else
    for r in tres do
      match r.status with
      | "ok" => IO.println s!"ok test \"{r.name}\"{if r.inputs > 1 then s!" ({r.inputs} inputs)" else ""}"
      | "fail" =>
        IO.println s!"FAIL test \"{r.name}\""
        for l in r.lines do
          -- a position in a file of its own (`3:5: ..`) gets the file's name
          let l := if (l.get 0).isDigit then file ++ ":" ++ l else l
          IO.println (if l.startsWith " " then l else "  " ++ l)
      | st => IO.println s!"{st} test \"{r.name}\": {"; ".intercalate r.lines}"
    for c in skipped do IO.println s!"proven law {c.name} (skipped; --all runs it)"
    for r in results do
      for l in r.lines file n seed do IO.println l
  tot := { tot with tests := tres.length, laws := results.length, proven := skipped.length,
                    lawsOk := (results.filter (·.status == "ok")).length,
                    failed := (tres.filter (·.status == "fail")).length + (results.filter (·.status == "fail")).length,
                    errors := (tres.filter (·.status == "error")).length + (results.filter (·.status == "error")).length,
                    untested := (tres.filter (·.status == "untested")).length + (results.filter (·.status == "untested")).length }
  return some tot

/-- `clever test [F | DIR] [--law NAME] [--n 1000] [--seed S] [--json] [--all]`: the tests
and laws of one file, or of every source file of the package in `DIR` (each file as the entry,
so each module's tests and laws, SPEC-v3 §8.1). Exit 0 if nothing fails, 4 if something does,
2 if something could not be run (1: a compile error). -/
def cmdTest (path : String) (law : Option String) (n seed : Nat) (json : Bool) (all : Bool := false) :
    IO UInt32 := do
  let files ← if ← System.FilePath.isDir path then
      let dir : System.FilePath := path
      unless ← (dir / Pkg.manifestFile).pathExists do
        IO.eprintln s!"clever test: {path} is a directory without {Pkg.manifestFile}"
        return 2
      pure ((← Pkg.sourcesOf dir).map (·.1.toString))
    else pure [path]
  let mut tot : TestTotals := {}
  let mut compileErr := false
  for f in files do
    if files.length > 1 && !json then IO.println s!"== {f}"
    match ← testFile f law n seed json all with
    | none => return 2
    | some t =>
      if t.errors > 0 && t.tests + t.laws == 0 then compileErr := true
      tot := { tot with laws := tot.laws + t.laws, lawsOk := tot.lawsOk + t.lawsOk, proven := tot.proven + t.proven, tests := tot.tests + t.tests,
                        failed := tot.failed + t.failed, errors := tot.errors + t.errors, untested := tot.untested + t.untested }
  unless json do
    if tot.tests == 0 && tot.proven == 0 then
      -- a file of laws only: the summary as before tests
      IO.println (s!"{tot.laws} laws: {tot.lawsOk} ok, {tot.failed} failed, " ++
        s!"{tot.untested} untested" ++
        (if tot.errors > 0 then s!", {tot.errors} could not be run" else "") ++
        " (tested, not proven)")
    else
    IO.println (s!"{tot.tests} tests, {tot.laws} laws tested, {tot.proven} proven laws skipped: {tot.failed} failed" ++
      (if tot.untested > 0 then s!", {tot.untested} untested" else "") ++
      (if tot.errors > 0 then s!", {tot.errors} could not be run" else "") ++ " (tested, not proven)")
  if tot.failed > 0 then return 4
  if compileErr then return 1
  if tot.errors > 0 then return 2
  return 0

end Clever.Tools
