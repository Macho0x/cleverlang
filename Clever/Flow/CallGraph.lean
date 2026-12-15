import Clever.Flow.IR
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Flow.CallGraph — the recursive functions of a Flow module (SPEC-v3 §2.5)

The call graph has an edge for every direct call and every `par` (its thunk runs on the
caller's behalf). A function is **recursive** when it lies on a cycle: it calls itself, or its
strongly connected component has two or more members. These are the stack check points of
§2.5: `NoAbort` counts them, and the C printer puts a stack check at their entry.

Linear in the size of the module (Tarjan's algorithm), since every `clever c` runs it.
-/

namespace Clever.Flow.CallGraph

/-- The direct and `par` callees of a body, in order, added to `acc`. -/
partial def calleesInto (acc : Array String) (is : List Inst) : Array String :=
  is.foldl (fun acc i => match i with
    | .call .direct _ c _ => acc.push c
    | .par c _ _ => acc.push c
    | .block _ b | .loop _ b => calleesInto acc b
    | .ite _ t e => calleesInto (calleesInto acc t) e
    | .switch _ _ as d => calleesInto (as.foldl (fun acc a => calleesInto acc a.2) acc) d
    | _ => acc) acc

def callees (f : Func) : List String := (calleesInto #[] f.body).toList

/-- Function name ↦ its callees. -/
def edges (m : Module) : Std.HashMap String (List String) :=
  m.funcs.foldl (fun h f => h.insert f.name (callees f)) {}

structure St where
  next    : Nat := 0
  num     : Std.HashMap String Nat := {}
  low     : Std.HashMap String Nat := {}
  stack   : List String := []
  onStack : Std.HashSet String := {}
  /-- The functions on a cycle. -/
  out     : Std.HashSet String := {}

/-- Tarjan's algorithm from `v`. -/
partial def visit (succ : Std.HashMap String (List String)) (v : String) : StateM St Unit := do
  let n := (← get).next
  modify fun s => { s with next := n + 1, num := s.num.insert v n, low := s.low.insert v n,
                           stack := v :: s.stack, onStack := s.onStack.insert v }
  for w in succ.getD v [] do
    unless succ.contains w do continue
    if w == v then modify fun s => { s with out := s.out.insert v }
    match (← get).num.get? w with
    | none =>
      visit succ w
      modify fun s => { s with low := s.low.insert v (min (s.low.getD v n) (s.low.getD w n)) }
    | some k =>
      if (← get).onStack.contains w then
        modify fun s => { s with low := s.low.insert v (min (s.low.getD v n) k) }
  if (← get).low.getD v n == n then
    let s ← get
    let comp := s.stack.takeWhile (· != v)
    let out := if comp.isEmpty then s.out else (v :: comp).foldl (·.insert ·) s.out
    set { s with stack := s.stack.drop (comp.length + 1),
                 onStack := (v :: comp).foldl (·.erase ·) s.onStack, out }

/-- The recursive functions of `m`: the members of call graph cycles. -/
def recursive (m : Module) : Std.HashSet String :=
  let succ := edges m
  let go : StateM St Unit := m.funcs.forM fun f => do
    unless (← get).num.contains f.name do visit succ f.name
  (go.run {}).2.out

/-- `recursive`, in module order. -/
def recursiveNames (m : Module) : List String :=
  let r := recursive m
  (m.funcs.map (·.name)).filter r.contains

end Clever.Flow.CallGraph
