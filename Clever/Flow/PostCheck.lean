import Clever.Flow.IR
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Flow.PostCheck — a structural check of the passes after the translation validator

`Flow.Validate` proves each function's optimized form against its input, but it relates loops
one to one, so the passes that version, strip-mine or vectorize a loop (`CoWHoist`,
`PushStrip`, `ByteLoop`, `LoopVersion`) and the one that changes signatures (`SmallAgg`) run
after it. `check before after` holds their output to what such a pass can never break:

* **assignment**: no local is read where some path has not written it, unless `before` read it
  so too. A copy of a loop that renames a variable the loop carries (issue #93) reads a local
  nothing initialised;
* **versions**: when a fresh condition picks one of two copies of a loop, both copies write the
  same variables of `before`. A copy that keeps a result to itself fails here;
* **events**: every trap (its reason and site) and every callee of `after` is one of `before`
  (or a pass's own, `extra`).

It is not a proof of equivalence: a wrong bound or address passes. It runs on every function
these passes change, in every build that validates; `--tv=strict` makes a failure an error,
else the function keeps its validated form. Linear in the function, with sets of locals as
bit sets. -/

namespace Clever.Flow.PostCheck

private def bit (s : Nat) (i : LocalId) : Bool := s.testBit i
private def put (s : Nat) (i : LocalId) : Nat := s ||| (1 <<< i)

private structure St where
  /-- Locals read where they may be unwritten. -/
  bad   : Nat := 0
  /-- Per enclosing label: the locals written on every path that branches to it. -/
  exits : List (String × Option Nat) := []

private def meet : Option Nat → Option Nat → Option Nat
  | none, s | s, none => s
  | some a, some b => some (a &&& b)

private def use (cur : Nat) (xs : List LocalId) : StateM St Unit :=
  for x in xs do
    unless bit cur x do modify fun s => { s with bad := put s.bad x }

private def leave (l : String) (cur : Nat) : StateM St Unit :=
  modify fun s =>
    let rec go : List (String × Option Nat) → List (String × Option Nat)
      | [] => []
      | (k, v) :: rest => if k == l then (k, meet v (some cur)) :: rest else (k, v) :: go rest
    { s with exits := go s.exits }

private def opIds : Operand → List LocalId
  | .local x => [x]
  | .imm .. => []

/-- Walk `xs` with `cur`, the locals written on every path here (`none`: unreachable). -/
private partial def walk (cur : Option Nat) (xs : List Inst) : StateM St (Option Nat) := do
  let mut cur := cur
  for i in xs do
    let some c := cur | return none
    match i with
    | .block l b =>
      modify fun s => { s with exits := (l, none) :: s.exits }
      let r ← walk (some c) b
      let s ← get
      let out := (s.exits.head?.map (·.2)).getD none
      set { s with exits := s.exits.drop 1 }
      cur := meet r out
    | .loop l b =>
      -- a branch back brings at least what the entry had
      modify fun s => { s with exits := (l, none) :: s.exits }
      cur ← walk (some c) b
      modify fun s => { s with exits := s.exits.drop 1 }
    | .ite x t e =>
      use c (opIds x)
      cur := meet (← walk (some c) t) (← walk (some c) e)
    | .switch x _ as d =>
      use c (opIds x)
      let mut r ← walk (some c) d
      for (_, b) in as do r := meet r (← walk (some c) b)
      cur := r
    | .br l => leave l c; cur := none
    | .brIf x l => use c (opIds x); leave l c
    | .ret .. => use c (reads [i]); cur := none
    | .trap .. => cur := none
    | i =>
      use c (reads [i])
      cur := some ((writes [i]).foldl put c)
  return cur

/-- The locals `f` reads where some path may not have written them, as a bit set. -/
def unassigned (f : Func) : Nat :=
  ((walk (some (f.params.foldl put 0)) f.body).run {}).2.bad

private partial def hasLoop (xs : List Inst) : Bool := xs.any fun
  | .loop .. => true
  | .block _ b => hasLoop b
  | .ite _ t e => hasLoop t || hasLoop e
  | .switch _ _ as d => as.any (hasLoop ·.2) || hasLoop d
  | _ => false

/-- Two copies of a loop behind a condition not in `old` that do not write the same variables
of the original (`slots`): the first such variable. -/
private partial def unevenVersions (old slots : Nat) (xs : List Inst) : Option LocalId :=
  let kept (b : List Inst) : Nat := (writes b).foldl put 0 &&& slots
  xs.findSome? fun
    | .ite (.local c) t e =>
      let d := if !bit old c && hasLoop t && hasLoop e then kept t ^^^ kept e else 0
      if d != 0 then some d.log2
      else (unevenVersions old slots t).or (unevenVersions old slots e)
    | .ite _ t e => (unevenVersions old slots t).or (unevenVersions old slots e)
    | .block _ b | .loop _ b => unevenVersions old slots b
    | .switch _ _ as d =>
      (as.findSome? fun a => unevenVersions old slots a.2).or (unevenVersions old slots d)
    | _ => none

private partial def traps (xs : List Inst) (s : Std.HashSet (String × Nat)) :
    Std.HashSet (String × Nat) := xs.foldl (fun s i => match i with
  | .trap r k => s.insert (toString r, k)
  | .block _ b | .loop _ b => traps b s
  | .ite _ t e => traps e (traps t s)
  | .switch _ _ as d => traps d (as.foldl (fun s a => traps a.2 s) s)
  | _ => s) s

/-- Is `after` a form of `before` the passes after the validator may make (see the module
comment)? `extra`: callees they may add. -/
def check (before after : Func) (extra : List String := []) : Except String Unit := do
  let nameOf (i : LocalId) : String :=
    s!"{((after.locals.find? (·.id == i)).map (·.name)).getD "?"} (%{i})"
  let bad := unassigned after
  if bad != 0 then
    let new := bad ^^^ (bad &&& unassigned before)
    if new != 0 then
      throw s!"local {nameOf new.log2} is read where some path has not written it"
  let old := before.locals.foldl (fun s l => put s l.id) 0
  let slots := before.locals.foldl (fun s l => if l.mutable then put s l.id else s) 0
  if let some x := unevenVersions old slots after.body then
    throw s!"variable {nameOf x} is written by one version of a loop and not by the other"
  let ts := traps before.body {}
  for (r, k) in traps after.body {} do
    unless ts.contains (r, k) do throw s!"a trap `{r}` (site {k}) the function did not have"
  let cs := (callees before.body).foldl (·.insert ·) ({} : Std.HashSet String)
  for c in callees after.body do
    unless cs.contains c || extra.contains c do
      throw s!"a call of `{c}` the function did not make"

end Clever.Flow.PostCheck
