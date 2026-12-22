import Clever.Core.Core
import Clever.Core.Walk
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Core.Recursion — recursion in the logic fragment (SPEC-v3 §3.7)

Owner: `poly`.

A function may call itself or the functions of its strongly connected component of the
call graph (mutual recursion; declaration order never matters). This module decides which
functions are recursive and whether each recursive group is justified:

* **Measures.** `decreases (m1, ..., mk)` after the signature, on every function of the
  group, with the same number of components and the same type per component across the
  group. A measure is an unsigned integer expression that cannot trap, over the by-value
  scalar parameters (`measureProblem`). At each call from `f` to a member `g` of its group
  the callee's measure on the new arguments must be lexicographically smaller than the
  caller's measure on its own parameters, or the call traps `recMeasure`. Lower emits that
  check as an ordinary guard; the Lean model turns the same comparison into the
  `decreasing_by` proof of a well-founded definition (`Backend/LeanModel.lean`).
* **Structural recursion** over a recursive enum (`data` D4): a group without measures is
  accepted when some parameter position holds a recursive enum (a type with a boxed field)
  in every member, and at every call inside the group the argument at that position is a
  field of a smart-cast variant of the caller's own parameter there (`&x.tail`, or
  `x.tail.share()` for a by-value parameter): a strict subterm, so the recursion ends. The
  check is syntactic (`structuralAt`); Lower emits no guard and the Lean model's definition is
  structural recursion, which Lean checks again.

* **The program fragment** (SPEC-v3 §4.2): a group whose members are all `partial fun`s
  needs neither; a group mixing `fun` and `partial fun` is the error ``fun f is logic and
  cannot call partial fun g``.

Elab elaborates the measures (`Func.decreases`); `check` runs once all functions are
elaborated and fills in `Func.recGroup`. A function in no cycle keeps `recGroup = []`; its
`decreases` clause is an error (it would never be checked).
-/

namespace Clever.Core.Recursion

open Clever

/-- Why `e` cannot be (part of) a `decreases` measure of a function with parameters `ps`,
or `none` when it can: only literals, constants, by-value scalar parameters, and the
operations that cannot trap (`+% -% *%`, bitwise operations, comparisons, shifts proved in
range, unchecked conversions, `if`). Measures are evaluated at every recursive call, also
by the Lean model's termination proof, so they must be pure and total. -/
partial def measureProblem (ps : List Param) : Expr → Option String
  | .lit .. | .boolLit .. | .const .. => none
  | .var _ n _ =>
    match ps.find? (·.name == n) with
    | some p =>
      if p.mode != .own then
        some s!"parameter `{n}` is borrowed; a measure may only use parameters passed by value"
      else if !(p.ty.isInt || p.ty == .bool) then
        some s!"parameter `{n}` has type {p.ty}; a measure may only use integer and Bool parameters"
      else if p.labels != .pub then
        some s!"parameter `{n}` is secret; the measure check would trap on secret data"
      else none
    | none => some s!"`{n}` is not a parameter"
  | .unary _ _ a => measureProblem ps a
  | .binary _ _ op l r =>
    if op.canTrap then
      some s!"`{op.toString}` can trap; a measure must not (use `+%`, `-%`, `*%`, or compare first)"
    else (measureProblem ps l).orElse fun _ => measureProblem ps r
  | .cast _ k a =>
    if k == .checked then some "a checked conversion can trap; a measure must not"
    else measureProblem ps a
  | .ite _ c t e =>
    ((measureProblem ps c).orElse fun _ => measureProblem ps t).orElse fun _ => measureProblem ps e
  | .call _ _ f _ => some s!"a measure cannot call a function (`{f}`)"
  | _ => some "a measure may only use literals, constants, by-value parameters and operations that cannot trap"

/-- Calls made by `e`, with their positions, in source order. -/
def callsOf (e : Expr) : List (String × Pos) :=
  foldExpr (fun acc x => match x with
    | .call _ p c _ => acc ++ [(c, p)]
    | _ => acc) [] e

mutual
/-- Calls made inside the body of a `par(gpu) for` (a Metal kernel, which cannot recurse).
A CPU `par for` or parallel `let` may make recursive calls (SPEC-v3 §10.4): its outlined
body joins the recursive group and carries the measure (`ParOutline.run`). -/
partial def parCallsS : Stmt → List (String × Pos)
  | .forChunks _ par _ _ body =>
    if par == .gpu then body.flatMap fun s => foldStmt (fun acc x => match x with
        | .call _ p c _ => acc ++ [(c, p)]
        | _ => acc) [] s
    else body.flatMap parCallsS
  | .forRange _ _ _ _ _ body | .while _ _ _ body => body.flatMap parCallsS
  | .let _ _ _ _ e | .assign _ _ e | .ret _ e | .expr _ e | .letTuple _ _ e => parCallsE e
  | .brk _ => []

partial def parCallsE (e : Expr) : List (String × Pos) :=
  foldExpr (fun acc x => match x with
    | .block _ ss _ => acc ++ ss.flatMap parCallsS
    | _ => acc) [] e
end

/-- Calls made by `e` with their arguments, in source order. -/
def callArgsOf (e : Expr) : List (String × Pos × List CallArg) :=
  foldExpr (fun acc x => match x with
    | .call _ p c args => acc ++ [(c, p, args)]
    | _ => acc) [] e

/-- Is the call argument `a` a strict subterm of the parameter `pn`: a field of a smart-cast
variant of it, borrowed (`&pn.f`) or shared (`pn.f.share()`)? (Elab produces a variant
field only under a smart cast of its root.) -/
def strictSub (pn : String) (a : CallArg) : Bool :=
  let rootIs : Place → Bool
    | .variantField _ (.var _ n _) _ _ => n == pn
    | _ => false
  match a with
  | .ref pl | .refMut pl => rootIs pl
  | .val e | .refTemp e => match e with
    | .sliceOp _ _ .bufShare [pl] _ _ => rootIs pl
    | .variantField _ (.var _ n _) _ _ => n == pn
    | _ => false

/-- Is the type a sum type? Structural recursion descends into the fields of its smart-cast
variants; a value is a finite tree (SPEC-v3 §1.7 D4: a recursive enum, or an enum of a group
of mutually recursive ones whose own fields need no cell), so the descent ends. -/
def isRecursiveEnum (env : RecordEnv) (t : Ty) : Bool :=
  (env.enumDef? t).isSome

/-- Is the group `members` structurally recursive on parameter position `i`: a recursive
enum there in every member, and a strict subterm of the caller's parameter there at every
call inside the group? Returns the first offending call otherwise. -/
def structuralAt (env : RecordEnv) (norm : String → String) (members : List Func) (i : Nat) :
    Except (Option Pos) Unit := do
  for f in members do
    let some q := f.params[i]? | throw none
    unless isRecursiveEnum env q.ty do throw none
  for f in members do
    let some q := f.params[i]? | throw none
    for (c, p, args) in ((f.body.map callArgsOf).getD []) do
      if members.any (·.name == norm c) then
        match args[i]? with
        | some a => unless strictSub q.name a do throw (some p)
        | none => throw (some p)

/-- Strongly connected components of a graph given by `succ`, Tarjan's algorithm. Each
component lists its members in `names` order. -/
partial def sccs (names : List String) (succ : String → List String) : List (List String) :=
  Id.run do
    let mut index : Std.HashMap String Nat := {}
    let mut low : Std.HashMap String Nat := {}
    let mut onStack : Std.HashSet String := {}
    let mut stack : List String := []
    let mut next := 0
    let mut out : Array (List String) := #[]
    -- `names.contains` and, per name, the indices of its occurrences in `names` (a component
    -- is reported as `names.filter comp.contains`: those occurrences, in order)
    let namesArr := names.toArray
    let mut occ : Std.HashMap String (Array Nat) := {}
    for i in [0:namesArr.size] do
      let n := namesArr[i]!
      occ := occ.insert n ((occ.getD n #[]).push i)
    -- iterative DFS: frames of (node, remaining successors)
    for root in names do
      if index.contains root then continue
      let mut frames : List (String × List String) := [(root, succ root)]
      index := index.insert root next; low := low.insert root next; next := next + 1
      stack := root :: stack; onStack := onStack.insert root
      while true do
        match frames with
        | [] => break
        | (v, ws) :: rest =>
          match ws with
          | w :: ws' =>
            frames := (v, ws') :: rest
            if !occ.contains w then continue
            if !index.contains w then
              index := index.insert w next; low := low.insert w next; next := next + 1
              stack := w :: stack; onStack := onStack.insert w
              frames := (w, succ w) :: frames
            else if onStack.contains w then
              low := low.insert v (min (low.getD v 0) (index.getD w 0))
          | [] =>
            frames := rest
            if let (u, _) :: _ := rest then
              low := low.insert u (min (low.getD u 0) (low.getD v 0))
            if low.getD v 0 == index.getD v 0 then
              let comp := stack.takeWhile (· != v) ++ [v]
              stack := (stack.dropWhile (· != v)).drop 1
              for c in comp do onStack := onStack.erase c
              let idx := (comp.eraseDups.foldl (fun a c => a ++ occ.getD c #[]) #[]).qsort (· < ·)
              out := out.push (idx.toList.map (namesArr[·]!))
    return out.toList

/-- A shortest path `[src, .., dst]` along `succ` that stays inside `within` (breadth
first); `[src, dst]` when there is none (never for two members of one component). -/
partial def pathTo (within : List String) (succ : String → List String) (src dst : String) :
    List String := Id.run do
  -- each frontier entry is a path, most recent node first
  let mut frontier : List (List String) := [[src]]
  let mut seen : List String := [src]
  while !frontier.isEmpty do
    let mut next : List (List String) := []
    for path in frontier do
      let v := path.headD src
      if v == dst then return path.reverse
      for w in succ v do
        if within.contains w && !seen.contains w then
          seen := w :: seen
          next := next ++ [w :: path]
    frontier := next
  return [src, dst]

/-- Check the recursive groups of `funcs` (source order) and set `recGroup`. `norm` maps a
callee to the function it stands for (an instance `g<T>` to its generic `g`, when checking
generic functions among themselves). Errors are `"line:col: message"`. -/
def check (funcs : List Func) (norm : String → String := id) (env : RecordEnv := []) :
    Except String (List Func) := do
  let names := funcs.map (·.name)
  -- `find?` (the first function of a name) and each one's callees, through maps built once
  let ix : Std.HashMap String Func :=
    funcs.foldl (fun h f => if h.contains f.name then h else h.insert f.name f) {}
  let find (n : String) : Option Func := ix.get? n
  -- the calls a call of `f` runs: its body's, and those of its `requires` clauses, which are
  -- checked at every call
  let requiresCalls (f : Func) : List (String × Pos) :=
    (f.requires.flatMap (callsOf ·.clause)).map fun (c, p) => (norm c, p)
  let bodyCalls (f : Func) : List (String × Pos) :=
    ((f.body.map callsOf).getD []).map (fun (c, p) => (norm c, p)) ++ requiresCalls f
  let succIx : Std.HashMap String (List String) :=
    ix.fold (fun h n f => h.insert n ((bodyCalls f).map (·.1))) {}
  let succ (n : String) : List String := succIx.getD n []
  let comps := sccs names succ
  let mut groups : List (String × List String) := []
  for comp in comps do
    let recursive := match comp with
      | [f] => (succ f).contains f
      | _ => true
    if !recursive then continue
    let members := comp.filterMap find
    -- the member declared first, and its first call into the group
    let some first := members.head? | continue
    let callIn (f : Func) := (bodyCalls f).find? fun (c, _) => comp.contains c
    -- a `requires` clause runs in the callee, after the caller's measure check: no measure or
    -- structural argument guards a call in it (a group of `partial fun`s may diverge anyway)
    unless members.all (·.isPartial) do
      for f in members do
        if let some (c, p) := (requiresCalls f).find? fun (c, _) => comp.contains c then
          throw (p.errorAt s!"the `requires` clause of `{f.name}` calls `{c}`, which is in its own recursive group: a `requires` clause runs at every call, so the recursion would not end (SPEC-v3 §3.7)")
    -- structural recursion over a recursive enum (no member has a measure)
    let arity := (members.map (·.params.length)).foldl min (first.params.length)
    let structural := members.all (·.decreases.isEmpty) &&
      (List.range arity).any fun i => (structuralAt env norm members i).toBool
    if structural then
      for f in members do
        if f.isInline then
          throw (f.pos.errorAt s!"`inline fun {f.name}` is recursive; an inline function cannot be")
        if f.hw.isSome then
          throw (f.pos.errorAt s!"`@hw fun {f.name}` is recursive; an intrinsic cannot be")
        for (c, p) in ((f.body.map parCallsE).getD []) do
          if comp.contains (norm c) then
            throw (p.errorAt s!"a recursive call (`{c}`) cannot be inside a `par(gpu) for` body")
      for f in members do groups := (f.name, comp) :: groups
      continue
    -- the program fragment (SPEC-v3 §4.2): a group of `partial fun`s may recurse without a
    -- justification (it may diverge anyway); it is still a stack check point (§2.5), so
    -- `@noabort(strict)` rejects it, and logic never calls it (a group mixing logic and
    -- program functions is the error of `Effects`, given here at a call from logic into
    -- program, since that check runs later)
    if members.any (·.isPartial) then
      if let some f := members.find? (!·.isPartial) then
        let into := (bodyCalls f).find? fun (c, _) =>
          comp.contains c && (find c).any (·.isPartial)
        let (c, p) := into.getD ((callIn f).getD (f.name, f.pos))
        throw (p.errorAt s!"fun {f.name} is logic and cannot call partial fun {c}")
      if members.all (·.decreases.isEmpty) then
        for f in members do
          if f.isInline then
            throw (f.pos.errorAt s!"`inline fun {f.name}` is recursive; an inline function cannot be")
          if f.hw.isSome then
            throw (f.pos.errorAt s!"`@hw fun {f.name}` is recursive; an intrinsic cannot be")
          for (c, p) in ((f.body.map parCallsE).getD []) do
            if comp.contains (norm c) then
              throw (p.errorAt s!"a recursive call (`{c}`) cannot be inside a `par(gpu) for` body")
        for f in members do groups := (f.name, comp) :: groups
        continue
    -- every member needs a measure
    if let some f := members.find? (·.decreases.isEmpty) then
      -- a structural candidate whose call is not on a subterm: say which call
      let bad := (List.range arity).findSome? fun i =>
        match structuralAt env norm members i with
        | .error (some p) => some p
        | _ => none
      if let some p := bad then
        if members.all (·.decreases.isEmpty) then
          throw (p.errorAt s!"structural recursion: this call's argument must be a field of a smart-cast variant of the parameter it recurses on (`&x.tail` or `x.tail.share()`), or give every function of the group `decreases (..)` (SPEC-v3 §3.7)")
      let some (c, p) := callIn f | throw s!"internal error: `{f.name}` makes no recursive call"
      let hint := "a recursive function needs a structural argument or `decreases (..)`, or must be a `partial fun` (SPEC-v3 §3.7)"
      if c == f.name then
        throw (p.errorAt s!"`{f.name}` calls itself; {hint}")
      -- a shortest path back from `c` to `f` inside the group: an actual cycle
      let cyc := f.name :: pathTo comp succ c f.name
      let shown := " → ".intercalate (cyc.map fun n => s!"`{n}`")
      throw (p.errorAt s!"call from `{f.name}` to `{c}` is part of a recursive cycle ({shown}); {hint}")
    -- same shape of measure across the group
    let shape (f : Func) := f.decreases.map (·.ty)
    for f in members do
      if shape f != shape first then
        throw (f.pos.errorAt s!"`decreases` of `{f.name}` has type ({", ".intercalate ((shape f).map toString)}) but `{first.name}`, in the same recursive group, has ({", ".intercalate ((shape first).map toString)}); measures of mutually recursive functions are compared, so they need the same components")
      if f.isInline then
        throw (f.pos.errorAt s!"`inline fun {f.name}` is recursive; an inline function cannot be")
      if f.hw.isSome then
        throw (f.pos.errorAt s!"`@hw fun {f.name}` is recursive; an intrinsic cannot be")
      -- a `requires` clause runs in the callee, after the caller's measure check; a call
      -- in it would not be guarded
      for r in f.requires do
        if let some (c, p) := (callsOf r.clause).find? fun (c, _) => comp.contains (norm c) then
          throw (p.errorAt s!"the `requires` clause of `{f.name}` calls `{c}`, which is in its own recursive group")
      for (c, p) in ((f.body.map parCallsE).getD []) do
        if comp.contains (norm c) then
          throw (p.errorAt s!"a recursive call (`{c}`) cannot be inside a `par(gpu) for` body")
    for f in members do groups := (f.name, comp) :: groups
  for f in funcs do
    if !f.decreases.isEmpty && (groups.lookup f.name).isNone then
      throw (f.pos.errorAt s!"`{f.name}` has a `decreases` measure but is not recursive; remove it")
  return funcs.map fun f => { f with recGroup := (groups.lookup f.name).getD [] }

end Clever.Core.Recursion
