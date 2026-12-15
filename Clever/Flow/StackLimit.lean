import Clever.Flow.IR
import Clever.Flow.CallGraph
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Flow.StackLimit — the abstract stack count (SPEC-v3 §2.5)

With `@limits(stack = N)`, `Lower` runs this pass on the module it built, before any
optimization. `points` are the check points of `Core.StackCost` with their `chainCost`s.

The count `stackUsed` is a value, not a global: every function that can reach a recursive
check point (and is not an entry the host or the runtime calls) gets one more parameter, a
`bv 64` that holds the caller's count, and passes it on to every such callee. A check point
`f` adds its chain at entry and traps `stack overflow` if the sum is above `N`:

```
s' = s + chainCost(f);  if (s' >u N) trap stackOverflow;  ... calls pass s' ...
```

A value needs no release on return, so tail calls, inlining, `Legalize` and every backend
keep the check where the reference interpreter takes it, and threads share nothing.

Entries keep their signatures: an `export` (or `main`) starts at its own chain, which
`Core.StackCost` proved to be at most `N`; a function nothing in the module calls (a `test`
body, a law) starts at its chain if it is a check point, else at 0. An export that is also called inside the module gets a copy
`f$stk` with the count parameter, and the module's calls go to the copy, so the count
continues across them. `par` thunks, task bodies and the runtime's helpers are rejected by
`Core.StackCost.run` when they can reach a recursive check point; this pass checks again.
-/

namespace Clever.Flow.StackLimit

/-- A check point: its `chainCost` and whether it is recursive. -/
structure Point where
  cost      : Nat
  recursive : Bool
  site      : Site

/-- The name of the count parameter (`Driver.runPrepared` recognizes it). -/
def paramName : String := "stackUsed"

/-- The suffix of the internal copy of an export that the module calls. -/
def copySuffix : String := "$stk"

partial def mapCalls (g : String → List Operand → Option (String × List Operand)) :
    List Inst → List Inst :=
  List.map fun i => match i with
    | .call .direct ds c as => match g c as with
      | some (c', as') => .call .direct ds c' as'
      | none => i
    | .block l b => .block l (mapCalls g b)
    | .loop l b => .loop l (mapCalls g b)
    | .ite c t e => .ite c (mapCalls g t) (mapCalls g e)
    | .switch c w as d => .switch c w (as.map fun (ks, b) => (ks, mapCalls g b)) (mapCalls g d)
    | _ => i

partial def parCallees (is : List Inst) : List String :=
  is.flatMap fun i => match i with
    | .par c _ _ => [c]
    | .block _ b | .loop _ b => parCallees b
    | .ite _ t e => parCallees t ++ parCallees e
    | .switch _ _ as d => parCallees (as.flatMap (·.2) ++ d)
    | _ => []

/-- The functions the host or `clever run` calls by name: they keep their signatures. -/
def isEntry (f : Func) : Bool :=
  f.export_.isSome || f.name == "main" || f.name == "clever_main"

partial def directCallees (is : List Inst) : List String :=
  is.flatMap fun i => match i with
    | .call .direct _ c _ => [c]
    | .block _ b | .loop _ b => directCallees b
    | .ite _ t e => directCallees t ++ directCallees e
    | .switch _ _ as d => directCallees (as.flatMap (·.2) ++ d)
    | _ => []

def run (m : Module) (limit : Nat) (points : Std.HashMap String Point) : Except String Module := do
  let edges := CallGraph.edges m
  let parCs : Std.HashSet String := m.funcs.foldl (fun s f =>
    (parCallees f.body).foldl (·.insert ·) s) {}
  -- the functions that reach a recursive check point
  let mut pred : Std.HashMap String (List String) := {}
  for (n, cs) in edges.toList do
    for c in cs do pred := pred.insert c (n :: pred.getD c [])
  let have_ : Std.HashSet String := m.funcs.foldl (·.insert ·.name) {}
  let mut reach : Std.HashSet String := {}
  let mut work : List String := []
  for (n, pt) in points.toList do
    if pt.recursive && have_.contains n then reach := reach.insert n; work := n :: work
  while true do
    match work with
    | [] => break
    | n :: rest =>
      work := rest
      for q in pred.getD n [] do
        if !reach.contains q then reach := reach.insert q; work := q :: work
  if reach.isEmpty then return m
  -- entries that keep their signatures
  let entries : Std.HashSet String := m.funcs.foldl (fun s f =>
    if isEntry f then s.insert f.name else s) {}
  let isExport (n : String) : Bool := entries.contains n
  for n in reach.toList do
    if parCs.contains n then
      throw s!"not implemented yet: `@limits(stack = ..)` with a recursive call inside a `par for` body (`{n}`, SPEC-v3 §2.5)"
  -- exports called inside the module get a copy with the count
  let called : Std.HashSet String := m.funcs.foldl (fun s f =>
    (directCallees f.body).foldl (·.insert ·) s) {}
  let copied : Std.HashSet String := reach.fold (fun s n =>
    if isExport n && called.contains n then s.insert n else s) {}
  -- a function nothing in the module calls (a `test` body, a law, one `clever run` names)
  -- keeps its signature too and starts its own count
  let counted (n : String) : Bool := reach.contains n && !isExport n && called.contains n
  let target (c : String) : Option String :=
    if copied.contains c then some (c ++ copySuffix)
    else if counted c then some c else none
  let mut sites := m.sites
  let mut funcs : List Func := []
  for f in m.funcs do
    let mkCopy := copied.contains f.name
    for (g, takes) in (if mkCopy then [(f, false), ({ f with name := f.name ++ copySuffix, export_ := none }, true)]
                       else [(f, counted f.name)]) do
      let base := if takes then f.name else g.name
      if !reach.contains base then funcs := funcs ++ [g]; continue
      let pt? := points.get? base
      let mut next := g.nextLocalId
      let mut locals := g.locals
      let mut params := g.params
      let mut pre : List Inst := []
      let cur ← if takes then do
          let s := next
          next := next + 1
          locals := locals ++ [{ id := s, name := paramName, ty := .bv .w64 }]
          params := params ++ [s]
          match pt? with
          | some pt =>
            let s' := next
            let c := next + 1
            next := next + 2
            locals := locals ++ [{ id := s', name := "stackUsed", ty := .bv .w64 },
                                 { id := c, name := "stackOver", ty := .bv .w1, hint := some false }]
            let k := sites.size
            sites := sites.push pt.site
            pre := [.bin s' .add .w64 (.local s) (.imm .w64 pt.cost),
                    .bin c .ugt .w64 (.local s') (.imm .w64 limit),
                    .ite (.local c) [.trap .stackOverflow k] []]
            pure (Operand.local s')
          | none => pure (Operand.local s)
        else
          -- an entry: it starts at its own chain (at most the limit, `Core.StackCost.run`)
          match pt? with
          | some pt =>
            if pt.cost > limit then
              throw s!"stack limit exceeded: `{base}` needs {pt.cost} B of stack, the limit is {limit} B (SPEC-v3 §2.5)"
            pure (Operand.imm .w64 pt.cost)
          | none => pure (Operand.imm .w64 0)
      let body := mapCalls (fun c as => (target c).map fun c' => (c', as ++ [cur])) g.body
      funcs := funcs ++ [{ g with params, locals, body := pre ++ body }]
  return { m with funcs, sites }

end Clever.Flow.StackLimit
