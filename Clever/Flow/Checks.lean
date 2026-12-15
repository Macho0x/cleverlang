import Clever.Flow.Optimize

/-!
# Clever.Flow.Checks — the surviving-check report of `clever checks` (SPEC-v2 §1.9)

For an optimized, legalized module: every `trap` that is left, with its site (position,
text, inlining chain), its **static cost** (the Flow instructions that exist only for it:
the backward slice of its condition through temps with no other reader, plus the branch),
and why the linear engine kept it.
-/

namespace Clever.Flow.Checks

/-- One surviving trap site. -/
structure Row where
  func   : String
  site   : Nat
  info   : Site
  cost   : Nat
  why    : String
  hint   : String := ""
  /-- Position among all traps of the module, in emission order. -/
  order  : Nat := 0
  deriving Repr, Inhabited

def kindName : TrapReason → String
  | .outOfBounds => "bounds" | .overflow => "overflow" | .divByZero => "division"
  | .badShift => "shift" | .contract => "contract" | .unreachable => "unreachable"
  | r => toString r

/-- Definitions of temps (immutable locals) in `xs`. -/
partial def tempDefs (f : Func) (xs : List Inst) : List (LocalId × Inst) := xs.flatMap fun i =>
  let isTemp (d : LocalId) : Bool := !(f.findLocal? d).any (·.mutable)
  match i with
  | .bin d .. | .not d .. | .zext d .. | .trunc d .. | .sext d .. | .select d .. | .mov d ..
  | .addr d .. | .load d .. =>
    if isTemp d then [(d, i)] else []
  | .prim ds .. => ds.filterMap fun d => if isTemp d then some (d, i) else none
  | .block _ b | .loop _ b => tempDefs f b
  | .ite _ t e => tempDefs f t ++ tempDefs f e
  | .switch _ _ as d => tempDefs f (as.flatMap (·.2) ++ d)
  | _ => []

def instReads : Inst → List LocalId
  | .bin _ _ _ a b => [a, b].filterMap fun | .local x => some x | _ => none
  | .not _ _ a | .zext _ _ _ a | .trunc _ _ _ a | .sext _ _ _ a | .mov _ a =>
    [a].filterMap fun | .local x => some x | _ => none
  | .select _ _ c a b => [c, a, b].filterMap fun | .local x => some x | _ => none
  | .addr _ a | .load _ _ a => (a.base :: a.index.toList).filterMap fun | .local x => some x | _ => none
  | .prim _ _ args => args.filterMap fun | .local x => some x | _ => none
  | _ => []

/-- The guards of `xs`: `(site, condition)` of every `ite c [trap] []` (either arm), and
`(site, none)` for a bare `trap`. -/
partial def guards (xs : List Inst) : List (Nat × TrapReason × Option Operand) := xs.flatMap fun i =>
  match i with
  | .ite c [.trap r k] [] | .ite c [] [.trap r k] => [(k, r, some c)]
  | .trap r k => [(k, r, none)]
  | .block _ b | .loop _ b => guards b
  | .ite _ t e => guards t ++ guards e
  -- a trap directly in an arm is guarded by the switch: listed as a bare trap
  | .switch _ _ as d => guards (as.flatMap (·.2) ++ d)
  | _ => []

/-- The surviving trap sites of `m`, with the engine's reasons from `lg`. -/
def report (m : Module) (lg : Optimize.LinearLog) : List Row := Id.run do
  let kept : Std.HashMap Nat Linear.Kept := lg.kept.foldl (fun h (_, k, kp) => h.insert k kp) {}
  let mut rows : Array Row := #[]
  for f in m.funcs do
    let gs := guards f.body
    if gs.isEmpty then continue
    let defs : Std.HashMap LocalId Inst := (tempDefs f f.body).foldl (fun h (d, i) => h.insert d i) {}
    let uses : Std.HashMap LocalId Nat :=
      (reads f.body).foldl (fun h x => h.insert x (h.getD x 0 + 1)) {}
    for (k, r, c?) in gs do
      -- the instructions only this guard needs
      let mut cost := 1
      let mut todo : List LocalId := match c? with
        | some (.local x) => [x]
        | _ => []
      let mut seen : Std.HashSet LocalId := {}
      let mut fuel := 64
      while !todo.isEmpty && fuel > 0 do
        fuel := fuel - 1
        let x := todo.head!
        todo := todo.tail!
        if seen.contains x then continue
        seen := seen.insert x
        if uses.getD x 0 != 1 then continue
        let some d := defs.get? x | continue
        cost := cost + 1
        todo := todo ++ instReads d
      let info := m.sites[k]?.getD {}
      let (why, hint) := match kept.get? k with
        | some kp => (kp.why, kp.hint)
        | none => if r == .unreachable then ("unreachable", "") else ("opaque", "")
      rows := rows.push { func := f.name, site := k, info, cost, why, hint }
  return rows.toList

end Clever.Flow.Checks
