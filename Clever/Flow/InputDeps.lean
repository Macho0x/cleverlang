import Clever.Flow.IR

/-!
# Clever.Flow.InputDeps — trap sites that depend on what the host passes (SPEC-v3 §1.2)

Owner: `data`. Used by `clever checks --input`.

A decoder should reject malformed input with `T?` or `Result`, never trap on it. This pass
finds every guard `ite c [trap] []` whose condition `c` is data-dependent on the parameters
of an exported function: the values and bytes the host passes. It is a may-analysis, flow
insensitive inside a function and a fixpoint over the module:

* every parameter of an export is input;
* a definition is input when one of its operands is (for an address, its base or index);
* a load is input when its address is, or when the function has stored an input value to
  memory (memory is one cell, so a value that went through memory stays input);
* a call passes input to the callee's parameters at the positions of input arguments (all
  of them when memory holds input), and its results are input when an argument is.

Control dependence is not followed: a guard inside a branch on input is listed only when
its own condition is input. Over-approximation lists more sites than strictly depend on
input, never fewer.
-/

namespace Clever.Flow.InputDeps

/-- The locals an operand reads. -/
def opLocals : Operand → List LocalId
  | .local x => [x]
  | _ => []

def addrLocals (a : Addr) : List LocalId := opLocals a.base ++ (a.index.map opLocals).getD []

/-- The input locals of one function, given which of its parameters are input; and, for
every call it makes, the callee with the positions of its input arguments. -/
partial def analyze (f : Func) (inputParams : List Nat) :
    Std.HashSet LocalId × List (String × List Nat) := Id.run do
  let mut t : Std.HashSet LocalId := {}
  for (p, k) in f.params.zipIdx do
    if inputParams.contains k then t := t.insert p
  let mut mem := false
  let mut calls : List (String × List Nat) := []
  -- flow insensitive: iterate until nothing changes (each round only adds)
  for _ in [:64] do
    let (t', mem', calls') := step f.body t mem
    let done := t'.size == t.size && mem' == mem
    t := t'
    mem := mem'
    calls := calls'
    if done then break
  pure (t, calls)
where
  anyIn (t : Std.HashSet LocalId) (xs : List LocalId) : Bool := xs.any t.contains
  step (xs : List Inst) (t : Std.HashSet LocalId) (mem : Bool) :
      Std.HashSet LocalId × Bool × List (String × List Nat) := Id.run do
    let mut t := t
    let mut mem := mem
    let mut calls : List (String × List Nat) := []
    for i in xs do
      match i with
      | .bin d _ _ a b => if anyIn t (opLocals a ++ opLocals b) then t := t.insert d
      | .not d _ a | .zext d _ _ a | .trunc d _ _ a | .sext d _ _ a | .mov d a =>
        if anyIn t (opLocals a) then t := t.insert d
      | .select d _ c a b =>
        if anyIn t (opLocals c ++ opLocals a ++ opLocals b) then t := t.insert d
      | .addr d a => if anyIn t (addrLocals a) then t := t.insert d
      | .load d _ a | .vload d _ _ a =>
        if mem || anyIn t (addrLocals a) then t := t.insert d
      | .store _ _ v | .vstore _ _ _ v => if anyIn t (opLocals v) then mem := true
      | .memcpy _ src _ => if anyIn t (addrLocals src) then mem := true
      | .copyBytes _ src n =>
        if anyIn t (addrLocals src ++ opLocals n) then mem := true
      | .fillBytes _ b n => if anyIn t (opLocals b ++ opLocals n) then mem := true
      | .prim ds _ vs => if anyIn t (vs.flatMap opLocals) then t := ds.foldl (·.insert ·) t
      | .halloc d n _ => if anyIn t (opLocals n) then t := t.insert d
      | .hrealloc d _ n => if anyIn t (opLocals n) then t := t.insert d
      | .call _ ds callee vs =>
        let ins := vs.zipIdx.filterMap fun (v, k) =>
          if mem || anyIn t (opLocals v) then some k else none
        unless ins.isEmpty do
          calls := calls ++ [(callee, ins)]
          t := ds.foldl (·.insert ·) t
      | .block _ b | .loop _ b =>
        let (t', m', c') := step b t mem
        t := t'; mem := m'; calls := calls ++ c'
      | .ite _ a b =>
        let (t1, m1, c1) := step a t mem
        let (t2, m2, c2) := step b t1 m1
        t := t2; mem := m2; calls := calls ++ c1 ++ c2
      | .switch _ _ as d =>
        let (t1, m1, c1) := step (as.flatMap (·.2) ++ d) t mem
        t := t1; mem := m1; calls := calls ++ c1
      | _ => pure ()
    pure (t, mem, calls)

/-- The guards of `xs` whose condition is in `t`: their trap sites. -/
partial def inputGuards (t : Std.HashSet LocalId) (xs : List Inst) : List Nat :=
  xs.flatMap fun i => match i with
    | .ite (.local c) [.trap _ k] [] | .ite (.local c) [] [.trap _ k] =>
      if t.contains c then [k] else []
    | .block _ b | .loop _ b => inputGuards t b
    | .ite _ a b => inputGuards t a ++ inputGuards t b
    | .switch _ _ as d => inputGuards t (as.flatMap (·.2) ++ d)
    | _ => []

/-- The trap sites of `m` whose condition depends on the parameters of an export. -/
def sites (m : Module) : Std.HashSet Nat := Id.run do
  let funcs : Std.HashMap String Func := m.funcs.foldl (fun h f => h.insert f.name f) {}
  -- function ↦ its input parameter positions
  let mut inputs : Std.HashMap String (List Nat) := m.funcs.foldl (fun h f =>
    if f.export_.isSome then h.insert f.name (List.range f.params.length) else h) {}
  let mut out : Std.HashSet Nat := {}
  for _ in [:64] do
    let mut changed := false
    for (fn, ps) in inputs.toList do
      let some f := funcs.get? fn | continue
      let (t, calls) := analyze f ps
      for k in inputGuards t f.body do out := out.insert k
      for (callee, ks) in calls do
        let cur := inputs.getD callee []
        let more := ks.filter (!cur.contains ·)
        unless more.isEmpty do
          inputs := inputs.insert callee (cur ++ more)
          changed := true
    if !changed then break
  pure out

end Clever.Flow.InputDeps
