import Clever.Core.Core
import Clever.Core.Walk
import Clever.Core.Recursion
import Clever.Core.ParOutline
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Core.StackCost — the abstract stack limit (SPEC-v3 §2.5)

`@limits(stack = N)` bounds an **abstract** stack, computed on Core after Mono and
`ParOutline`, before any optimization, so every backend traps at the same call:

- `frameCost(f) = 32 + alignUp(Σ slot(t), 16)` over `f`'s parameters and local bindings
  (`val`/`var`, tuple components, loop variables, chunk bindings). A heap handle or a borrow
  is 8 bytes, a slice 16.
- The **check points** are every `export`, `main`, and every member of a recursive strongly
  connected component of the Core call graph.
- `chainCost(f)` for a check point `f` is the largest sum of `frameCost`s over the call paths
  that start at `f` and stop before the next check point. Without recursion the functions
  below a check point form a DAG, so it is finite.

An export's chain is checked here, at compile time (`run`): a chain above the limit is a
compile error that names the path. A recursive check point is checked when it is called
(`Flow.StackLimit`): `stackUsed + chainCost(f) > N` traps `stack overflow`.

The check is opt-in: without `@limits(stack = ..)` nothing is computed and nothing is
instrumented.
-/

namespace Clever.Core.StackCost

/-- The bytes a binding of type `t` takes in the abstract frame. -/
partial def slot (env : RecordEnv) : Ty → Nat
  | .slice _ => 16
  | .tuple ts => ts.foldl (fun a t => a + slot env t) 0
  | t => Ty.sizeOf env t

/-- The slot of a parameter: by value its type's, borrowed a pointer (a slice, pointer and
length). -/
def paramSlot (env : RecordEnv) (q : Param) : Nat :=
  if q.mode == .own then slot env q.ty
  else match q.ty with
    | .slice _ => 16
    | _ => 8

mutual
/-- The bindings a statement makes itself, nested loop bodies included (blocks inside its
expressions are found by `bindsOf`). -/
partial def stmtBinds (env : RecordEnv) : Stmt → Nat
  | .let _ _ t _ _ => slot env t
  | .letTuple _ ns _ => ns.foldl (fun a (n, t) => if n.isSome then a + slot env t else a) 0
  | .forRange _ _ w _ _ body => w.bytes + stmtsBinds env body
  | .forChunks _ _ _ srcs body => 8 + 8 * srcs.length + stmtsBinds env body
  | .while _ _ _ body => stmtsBinds env body
  | _ => 0

partial def stmtsBinds (env : RecordEnv) (ss : List Stmt) : Nat :=
  ss.foldl (fun a s => a + stmtBinds env s) 0
end

/-- The bytes of every local binding of `e`: the statements of each block in it. -/
def bindsOf (env : RecordEnv) (e : Expr) : Nat :=
  foldExpr (fun a x => match x with
    | .block _ ss _ => a + stmtsBinds env ss
    | _ => a) 0 e

/-- `frameCost(f)` (SPEC-v3 §2.5). -/
def frameCost (env : RecordEnv) (f : Func) : Nat :=
  let params := f.params.foldl (fun a q => a + paramSlot env q) 0
  -- a `requires` clause runs in the callee's frame, at every call
  let locals := (f.body.map (bindsOf env)).getD 0 +
    f.requires.foldl (fun a r => a + bindsOf env r.clause) 0
  32 + alignUp (params + locals) 16

/-- The call graph and the costs of a program. -/
structure Graph where
  names : List String
  funcs : Std.HashMap String Func
  succ  : Std.HashMap String (List String)
  frame : Std.HashMap String Nat
  /-- The members of recursive strongly connected components. -/
  recursive : Std.HashSet String

def graph (p : Program) : Graph := Id.run do
  let env := p.recordEnv
  let funcs : Std.HashMap String Func :=
    p.funcs.foldl (fun h f => if h.contains f.name then h else h.insert f.name f) {}
  let names := p.funcs.map (·.name)
  let succ : Std.HashMap String (List String) := funcs.fold (fun h n f =>
    h.insert n ((((f.body.map Expr.callees).getD []) ++
      f.requires.flatMap (·.clause.callees)).filter funcs.contains)) {}
  let frame : Std.HashMap String Nat := funcs.fold (fun h n f =>
    h.insert n (if f.body.isNone then 0 else frameCost env f)) {}
  let mut recursive : Std.HashSet String := {}
  for comp in Recursion.sccs names (succ.getD · []) do
    let isRec := match comp with
      | [f] => (succ.getD f []).contains f
      | _ => true
    if isRec then for c in comp do recursive := recursive.insert c
  return { names, funcs, succ, frame, recursive }

def Graph.isPoint (g : Graph) (n : String) : Bool :=
  g.recursive.contains n || n == "main" || n == "clever_main" || (g.funcs.get? n).any (·.isExport)

/-- The largest sum of frames from `n` (not a check point) down to the next check points, and
the path. Below check points the graph is acyclic; `visiting` guards anyway. -/
partial def below (g : Graph) (visiting : List String) (memo : Std.HashMap String (Nat × List String))
    (n : String) : Std.HashMap String (Nat × List String) × Nat × List String :=
  match memo.get? n with
  | some r => (memo, r)
  | none =>
    if visiting.contains n then (memo, 0, []) else
    let (memo, best, path) := (g.succ.getD n []).foldl (fun (memo, best, path) c =>
      if g.isPoint c then (memo, best, path) else
      let (memo, k, pth) := below g (n :: visiting) memo c
      if k > best then (memo, k, pth) else (memo, best, path)) (memo, 0, [])
    let r := (g.frame.getD n 0 + best, n :: path)
    (memo.insert n r, r)

/-- Every check point with its `frameCost` and `chainCost`, in program order. -/
def analyze (p : Program) : List StackPoint := Id.run do
  let g := graph p
  let mut memo : Std.HashMap String (Nat × List String) := {}
  let mut out : Array StackPoint := #[]
  let mut seen : Std.HashSet String := {}
  for n in g.names do
    if seen.contains n || !g.isPoint n then continue
    seen := seen.insert n
    let some f := g.funcs.get? n | continue
    if f.body.isNone then continue
    -- the chain of a check point: its frame, then the deepest callee that is not one
    let mut best := 0
    let mut path : List String := []
    for c in g.succ.getD n [] do
      if g.isPoint c then continue
      let (m, k, pth) := below g [n] memo c
      memo := m
      if k > best then best := k; path := pth
    let frame := g.frame.getD n 0
    out := out.push { name := n, pos := f.pos, frame, chain := frame + best, path := n :: path,
                      isExport := f.isExport || n == "main" || n == "clever_main", recursive := g.recursive.contains n }
  return out.toList

/-- The functions from which a recursive one can be reached (themselves included). -/
def reaching (g : Graph) : Std.HashSet String := Id.run do
  let mut pred : Std.HashMap String (List String) := {}
  for (n, cs) in g.succ.toList do
    for c in cs do pred := pred.insert c (n :: pred.getD c [])
  let mut out : Std.HashSet String := {}
  let mut work := g.recursive.toList
  for r in work do out := out.insert r
  while true do
    match work with
    | [] => break
    | n :: rest =>
      work := rest
      for q in pred.getD n [] do
        if !out.contains q then
          out := out.insert q
          work := q :: work
  return out

/-- `a -> b -> c`, with the outlined `par for` bodies under their function's name. -/
def showPath (path : List String) : String :=
  " -> ".intercalate (path.map ParOutline.displayName)

/-- The shapes of a program with `@limits(stack = ..)` the instrumentation does not reach
yet, where the stack count would start again at 0: a task body that reaches recursion, the
bodies of actors and locked classes (made in Flow, after this graph) in a program with
recursion, and a `par for` body that reaches recursion. -/
def unsupported (p : Program) (g : Graph) (reach : Std.HashSet String) : Except String Unit := do
  if let some f := p.funcs.find? (fun f => f.isSuspend && reach.contains f.name) then
    throw (f.pos.errorAt s!"not implemented yet: `@limits(stack = ..)` where the task or `suspend` function `{ParOutline.displayName f.name}` reaches a recursive function (SPEC-v3 §2.5)")
  if !g.recursive.isEmpty &&
      p.datas.any (fun d => d.name.startsWith "Locked$" || d.name.startsWith "ActorRef$") then
    throw ((((p.funcs.head?).map (fun (f : Func) => f.pos)).getD {}).errorAt "not implemented yet: `@limits(stack = ..)` in a program with recursion and actors or locked classes (SPEC-v3 §2.5)")
  for f in p.funcs do
    if ParOutline.isParName f.name && reach.contains f.name then
      let r := (g.recursive.toList.find? fun r => (g.succ.getD f.name []).contains r ||
        r == f.name).getD ""
      let owner := ParOutline.displayName ((f.name.splitOn ParOutline.parMark).headD f.name)
      let what := if r.isEmpty then "reaches a recursive function" else s!"calls the recursive `{ParOutline.displayName r}`"
      throw (f.pos.errorAt s!"not implemented yet: `@limits(stack = ..)` where a `par for` body of `{owner}` {what} (a worker would start a new stack count; SPEC-v3 §2.5)")

/-- SPEC-v3 §2.5 with `@limits(stack = N)`: the check points and their costs, the static check
of every export's chain against `N`, and the shapes not built yet. Without a stack limit the
program is returned unchanged. -/
def run (p : Program) : Except String Program := do
  let some limit := p.stackLimit | return p
  let g := graph p
  let reach := reaching g
  unsupported p g reach
  let points := analyze p
  for sp in points do
    if sp.isExport && sp.chain > limit then
      throw (sp.pos.errorAt s!"stack limit exceeded: `{sp.name}` needs {sp.chain} B of stack, the limit is {limit} B (`@limits(stack = ..)`, SPEC-v3 §2.5); the deepest call chain: {showPath sp.path}")
  -- `@native(g)` replaces calls on optimized C only (`Native.apply`, before Lower): a function
  -- that reaches recursion keeps its reference body, so C traps where the interpreter does
  let funcs := p.funcs.map fun f =>
    if f.native.isSome && reach.contains f.name then { f with native := none } else f
  return { p with stackPoints := points, funcs }

/-- `clever c --check-stack` (SPEC-v3 §2.5): one line per check point, and whether every
export's chain is within `limit`. -/
def report (p : Program) (limit : Option Nat) : Except String (List String × Bool) := do
  if limit.isSome then
    let g := graph p
    unsupported p g (reaching g)
  let points := analyze p
  let mut lines : List String := [match limit with
    | some n => s!"stack limit: {n} B (@limits(stack = ..))"
    | none => "stack limit: none (no @limits(stack = ..); costs only)"]
  let mut ok := true
  for sp in points do
    let over := sp.isExport && limit.any (sp.chain > ·)
    if over then ok := false
    let kind := if sp.recursive && sp.isExport then "recursive export"
      else if sp.recursive then "recursive" else "export"
    let verdict :=
      if over then s!"  EXCEEDS the limit by {sp.chain - limit.getD 0} B"
      else if sp.recursive then "  (checked at every call: stackUsed + chain ≤ limit)"
      else if limit.isSome then "  ok" else ""
    lines := lines ++ [s!"{kind} {ParOutline.displayName sp.name}: frame {sp.frame} B, chain {sp.chain} B: {showPath sp.path}{verdict}"]
  pure (lines, ok)

end Clever.Core.StackCost
