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
  (`val`/`var`, tuple components, loop variables, chunk bindings), plus the most bytes of
  temporaries that hold an array or record at one time (`temps`: the result of a call that is
  an argument of another, a by-value copy). A heap handle or a borrow is 8 bytes, a slice 16.
- The **check points** are every `export`, `main`, and every member of a recursive strongly
  connected component of the Core call graph.
- `chainCost(f)` for a check point `f` is the largest sum of `frameCost`s over the call paths
  that start at `f` and stop before the next check point. Without recursion the functions
  below a check point form a DAG, so it is finite.
- An `inline fun` is code of its caller (SPEC-v1 §4.7): its arrays and records lie in the
  caller's frame, for as long as that lives. `held(f)` is the most such bytes the bodies
  inlined into `f` have at one time (one call after another shares them, `Flow.StackSlots`),
  and a path that leaves `f` for a function that is not inlined counts at least `held(f)` on
  the way. `@inline(always)`, which the C compiler expands, counts the same.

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

mutual
/-- The most bytes of temporaries evaluating `e` has at one time: the memory `Flow.Lower` gives
an array or record that is not a variable, without the memory for the value of `e` itself.
`fresh`: that memory is new (a binding, a temporary), so a call writes its result there. -/
partial def temps (env : RecordEnv) (e : Expr) (fresh : Bool := false) : Nat :=
  let own (e : Expr) : Nat := if e.ty.isAggregate then slot env e.ty else 0
  match e with
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. | .unreachable _ | .unwrapFail .. => 0
  | .unary _ _ a | .cast _ _ a | .field _ a _ _ _ | .variantField _ a _ _ => operand env a
  | .arrayRepeat _ a _ => temps env a true
  | .binary _ _ _ l r => max (operand env l) (operand env r)
  | .index _ _ a i _ => match a with
    -- the index runs while the array waits, in a copy if the index could change it
    | .const .. => temps env i
    | _ => max (operand env a) ((if noCall i && isVar a then 0 else own a) + temps env i)
  | .intrinsic _ _ as | .prim _ _ as => as.foldl (max · <| operand env ·) 0
  | .record _ _ as | .arrayLit _ as | .tuple _ as => as.foldl (max · <| temps env · true) 0
  | .construct _ _ as => own e + as.foldl (max · <| temps env · true) 0
  | .call _ _ _ args =>
    -- the arguments wait for each other and for the call. A by-value copy is a parameter of
    -- the callee and in its frame (`paramSlot`): it counts here only while a later argument
    -- is evaluated that makes calls itself. `lent`, `all`: the temporaries so far, without
    -- and with those copies
    let (peak, _, _) := args.foldl (fun (peak, lent, all) a =>
      let at_ (x : Expr) (k : Nat) := if noCall x then lent + k else all + k + temps env x true
      match a with
      | .val x => (max peak (at_ x 0), lent, all + own x)
      | .refTemp x => (max peak (at_ x (own x)), lent + own x, all + own x)
      | .ref p | .refMut p =>
        let k := placeTemps env p
        (if k == 0 then peak else max peak (all + k), lent, all)) (0, 0, 0)
    (if fresh then 0 else own e) + peak
  | .ite _ c t f => max (temps env c) (max (temps env t fresh) (temps env f fresh))
  | .block _ ss r => max (stmtsTemps env ss) (temps env r fresh)
  | .ofPlace _ p => placeTemps env p
  | .sliceOp _ _ _ ps as _ =>
    max (ps.foldl (max · <| placeTemps env ·) 0) (as.foldl (max · <| operand env ·) 0)
  | .cases _ sc arms d =>
    max (operand env sc) (max (arms.foldl (max · <| temps env ·.body fresh) 0)
      ((d.map (temps env · fresh)).getD 0))
where
  isVar : Expr → Bool
    | .var .. => true
    | .field _ a _ _ _ => isVar a
    | _ => false
  /-- Nothing that calls a function or writes a variable. -/
  noCall (e : Expr) : Bool := foldExpr (fun ok x => ok && match x with
    | .call .. | .block .. | .sliceOp .. => false
    | _ => true) true e

/-- `temps`, with the memory of the value of `e` when it is an array or record that no
variable holds. -/
partial def operand (env : RecordEnv) (e : Expr) : Nat := match e with
  | .var .. | .const .. | .field .. | .variantField .. | .index .. | .ofPlace .. => temps env e
  | .block _ ss r => max (stmtsTemps env ss) (operand env r)
  | _ => if e.ty.isAggregate then slot env e.ty + temps env e true else temps env e

partial def placeTemps (env : RecordEnv) : Place → Nat
  | .var .. | .const .. => 0
  | .index _ _ b i _ => max (placeTemps env b) (temps env i)
  | .field _ b _ _ _ | .variantField _ b _ _ => placeTemps env b
  | .sub _ _ b o n _ | .records _ _ b o n _ => max (placeTemps env b) (max (temps env o) (temps env n))

partial def stmtsTemps (env : RecordEnv) (ss : List Stmt) : Nat :=
  ss.foldl (fun a s => max a (match s with
    | .let _ _ _ _ e | .letTuple _ _ e => temps env e true
    | .ret _ e => temps env e
    | .expr _ e => operand env e
    | .assign _ p v => max (placeTemps env p) (temps env v)
    | .forRange _ _ _ lo hi b => max (max (temps env lo) (temps env hi)) (stmtsTemps env b)
    | .forChunks _ _ _ srcs b => max (srcs.foldl (max · <| placeTemps env ·.src) 0) (stmtsTemps env b)
    | .while _ c m b => max (max (temps env c) ((m.map (temps env ·)).getD 0)) (stmtsTemps env b)
    | .brk _ => 0)) 0
end

/-- The bytes of the arrays and records among the by-value parameters and bindings of `f`, with
its temporaries: what of its frame is memory. -/
def memory (env : RecordEnv) (f : Func) : Nat :=
  let agg (t : Ty) : Nat := if t.isAggregate then slot env t else 0
  let rec stmts : List Stmt → Nat
    | [] => 0
    | s :: rest => (match s with
      | .let _ _ t _ _ => agg t
      | .letTuple _ ns _ => ns.foldl (fun a (n, t) => if n.isSome then a + agg t else a) 0
      | .forRange _ _ _ _ _ b | .forChunks _ _ _ _ b | .while _ _ _ b => stmts b
      | _ => 0) + stmts rest
  let params := f.params.foldl (fun a q => if q.mode == .own then a + agg q.ty else a) 0
  match f.body with
  | some b => foldExpr (fun a x => match x with
      | .block _ ss _ => a + stmts ss
      | _ => a) params b + temps env b
  | none => 0

/-- `frameCost(f)` (SPEC-v3 §2.5). -/
def frameCost (env : RecordEnv) (f : Func) : Nat :=
  let params := f.params.foldl (fun a q => a + paramSlot env q) 0
  -- a `requires` clause runs in the callee's frame, at every call
  let locals := (f.body.map (bindsOf env)).getD 0 +
    f.requires.foldl (fun a r => a + bindsOf env r.clause) 0
  32 + alignUp (params + locals + (f.body.map (temps env)).getD 0) 16

/-- The call graph and the costs of a program. -/
structure Graph where
  names : List String
  funcs : Std.HashMap String Func
  succ  : Std.HashMap String (List String)
  frame : Std.HashMap String Nat
  /-- The members of recursive strongly connected components. -/
  recursive : Std.HashSet String
  /-- `held(f)`, and the inlined functions it is for, outermost first. -/
  held  : Std.HashMap String (Nat × List String)

/-- Is a call of `f` expanded in the caller? -/
def inlined (f : Func) : Bool := (f.isInline || f.inlineAlways) && f.body.isSome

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
  -- callees first, so that each one's own value is there
  let mut held : Std.HashMap String (Nat × List String) := {}
  for comp in Recursion.sccs names (succ.getD · []) do
    for n in comp do
      let mut best : Nat × List String := (0, [])
      for c in (succ.getD n []) do
        if let some g := funcs.get? c then
          if inlined g && !recursive.contains c then
            let (k, path) := held.getD c (0, [])
            let k := k + alignUp (memory env g) 16
            if k > best.1 then best := (k, c :: path)
      held := held.insert n best
  return { names, funcs, succ, frame, recursive, held }

def Graph.isPoint (g : Graph) (n : String) : Bool :=
  g.recursive.contains n || n == "main" || n == "clever_main" || (g.funcs.get? n).any (·.isExport)

def Graph.isInlined (g : Graph) (n : String) : Bool :=
  (g.funcs.get? n).any inlined && !g.isPoint n

/-- What `chains` remembers of a function: the largest sum below it (`chain`: from its own frame
on), and the largest `chain` of a function that is not inlined and that it calls, itself or
through inlined ones (`out`); each with its path. -/
structure Below where
  chain : Nat × List String
  out   : Nat × List String
  deriving Inhabited

/-- The chain of `n`, down to the next check points (`n` itself may be one). Below check points
the graph is acyclic; `visiting` guards anyway. -/
partial def chains (g : Graph) (visiting : List String) (memo : Std.HashMap String Below)
    (n : String) : Std.HashMap String Below × Below := Id.run do
  if let some r := memo.get? n then return (memo, r)
  if visiting.contains n then return (memo, { chain := (0, []), out := (0, []) })
  let mut memo := memo
  let mut best : Nat × List String := (0, [])
  let mut out : Nat × List String := (0, [])
  for c in g.succ.getD n [] do
    if g.isPoint c then continue
    let (m, b) := chains g (n :: visiting) memo c
    memo := m
    if b.chain.1 > best.1 then best := b.chain
    let o := if g.isInlined c then (b.out.1, if b.out.2.isEmpty then [] else c :: b.out.2) else b.chain
    if o.1 > out.1 then out := o
  let frame := g.frame.getD n 0
  let mut r : Nat × List String := (frame + best.1, n :: best.2)
  -- the frame of `n` holds what is inlined into it during every call it makes
  if !g.isInlined n then
    let (h, what) := g.held.getD n (0, [])
    if h > 0 && !out.2.isEmpty && frame + h + out.1 > r.1 then
      r := (frame + h + out.1, s!"{ParOutline.displayName n} (with {" and ".intercalate (what.map ParOutline.displayName)} inline)" ::
        out.2.filter (!g.isInlined ·))
  let b : Below := { chain := r, out }
  return (memo.insert n b, b)

/-- Every check point with its `frameCost` and `chainCost`, in program order. -/
def analyze (p : Program) : List StackPoint := Id.run do
  let g := graph p
  let mut memo : Std.HashMap String Below := {}
  let mut out : Array StackPoint := #[]
  let mut seen : Std.HashSet String := {}
  for n in g.names do
    if seen.contains n || !g.isPoint n then continue
    seen := seen.insert n
    let some f := g.funcs.get? n | continue
    if f.body.isNone then continue
    -- the chain of a check point: its frame, then the deepest callee that is not one
    let (m, b) := chains g [] memo n
    memo := m
    out := out.push { name := n, pos := f.pos, frame := g.frame.getD n 0, chain := b.chain.1, path := b.chain.2,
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
