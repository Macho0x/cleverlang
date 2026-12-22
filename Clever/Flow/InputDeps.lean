import Clever.Flow.IR

/-!
# Clever.Flow.InputDeps — trap sites that depend on what the host passes (SPEC-v3 §1.2)

Owner: `data`. Used by `clever checks --input`.

A decoder should reject malformed input with `T?` or `Result`, never trap on it. This pass
finds every guard `ite c [trap] []` whose condition `c` is data-dependent on the parameters
of an exported function: the values and bytes the host passes. It is a may-analysis, flow
insensitive, a fixpoint over the functions the exports reach:

* every parameter of an export is input;
* a definition is input when one of its operands is (for an address, its base or index);
* memory is one cell for the whole module: once any function has stored an input value, or
  stored anything at an address that is input (which place changed then depends on input),
  every load in every function is input, as is every load at an input address. A callee that
  writes input through a `&mut` parameter thus marks what its caller loads afterwards;
* a call passes input to the callee's parameters at the positions of input arguments, and its
  results are input when an argument is or when the callee can return input. A host function
  given input may also write it to memory;
* `par` calls its thunk with the context block and a part of the index range.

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

/-- What is known of the whole module so far; it only grows. -/
structure Facts where
  /-- Memory holds input. -/
  mem    : Bool := false
  /-- Function ↦ its input parameter positions; the keys are the functions reached. -/
  params : Std.HashMap String (Std.HashSet Nat) := {}
  /-- The functions that can return input. -/
  rets   : Std.HashSet String := {}
  /-- Something was added since this was last cleared. -/
  grew   : Bool := false

def Facts.setMem (g : Facts) : Facts := if g.mem then g else { g with mem := true, grew := true }

def Facts.setRet (g : Facts) (f : String) : Facts :=
  if g.rets.contains f then g else { g with rets := g.rets.insert f, grew := true }

/-- `callee` is called with input at the positions `ks`. -/
def Facts.reach (g : Facts) (callee : String) (ks : List Nat) : Facts :=
  match g.params.get? callee with
  | none => { g with params := g.params.insert callee (ks.foldl (·.insert ·) {}), grew := true }
  | some cur =>
    if ks.all cur.contains then g
    else { g with params := g.params.insert callee (ks.foldl (·.insert ·) cur), grew := true }

/-- One pass over the code `xs` of function `fn`: the input locals `t` and the module's facts
`g`, extended. -/
partial def step (fn : String) (xs : List Inst) (t : Std.HashSet LocalId) (g : Facts) :
    Std.HashSet LocalId × Facts := Id.run do
  let mut t := t
  let mut g := g
  for i in xs do
    let input (os : List Operand) : Bool := os.any fun o => (opLocals o).any t.contains
    let at_ (a : Addr) : Bool := (addrLocals a).any t.contains
    match i with
    | .bin d _ _ a b => if input [a, b] then t := t.insert d
    | .not d _ a | .zext d _ _ a | .trunc d _ _ a | .sext d _ _ a | .mov d a =>
      if input [a] then t := t.insert d
    | .select d _ c a b => if input [c, a, b] then t := t.insert d
    | .addr d a => if at_ a then t := t.insert d
    | .load d _ a | .vload d _ _ a => if g.mem || at_ a then t := t.insert d
    | .store _ a v | .vstore _ _ a v => if input [v] || at_ a then g := g.setMem
    | .memcpy dst src _ => if at_ dst || at_ src then g := g.setMem
    | .memset dst _ _ => if at_ dst then g := g.setMem
    | .copyBytes dst src n => if at_ dst || at_ src || input [n] then g := g.setMem
    | .fillBytes dst b n => if at_ dst || input [b, n] then g := g.setMem
    | .prim ds _ vs => if input vs then t := ds.foldl (·.insert ·) t
    | .halloc d n _ => if input [n] then t := t.insert d
    | .hrealloc d p n => if input (n :: p.toList) then t := t.insert d
    | .call kind ds callee vs =>
      let ks := vs.zipIdx.filterMap fun (v, k) => if input [v] then some k else none
      match kind with
      | .direct => g := g.reach callee ks
      | .extern => unless ks.isEmpty do g := g.setMem
      if !ks.isEmpty || g.rets.contains callee then t := ds.foldl (·.insert ·) t
    | .par callee ctx count =>
      -- the thunk's parameters are `(ctx, lo, hi)`, `lo` and `hi` cut from the count
      g := g.reach callee ((if input [ctx] then [0] else []) ++ if input [count] then [1, 2] else [])
    | .ret vs => if input vs then g := g.setRet fn
    | .block _ b | .loop _ b => (t, g) := step fn b t g
    | .ite _ a b =>
      (t, g) := step fn a t g
      (t, g) := step fn b t g
    | .switch _ _ as d => (t, g) := step fn (as.flatMap (·.2) ++ d) t g
    | .alloca .. | .dataAddr .. | .assume .. | .trap .. | .br .. | .brIf .. | .hfree ..
    | .arenaEnter .. | .arenaExit .. => pure ()
  return (t, g)

/-- The input locals of `f`, whose input parameters `g` lists, and the module's facts with what
`f` adds: repeated until nothing changes, since a loop carries input backwards (each round only
adds, so it ends). -/
partial def analyze (f : Func) (g : Facts) : Std.HashSet LocalId × Facts :=
  let ps := g.params.getD f.name {}
  go (f.params.zipIdx.foldl (fun t (p, k) => if ps.contains k then t.insert p else t) {}) g
where
  go (t : Std.HashSet LocalId) (g : Facts) : Std.HashSet LocalId × Facts :=
    let (t', g') := step f.name f.body t g
    if t'.size == t.size && g'.mem == g.mem then (t', g') else go t' g'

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
partial def sites (m : Module) : Std.HashSet Nat :=
  let start : Facts := m.funcs.foldl (fun g f =>
    if f.export_.isSome then g.reach f.name (List.range f.params.length) else g) {}
  let g := fix start
  -- the facts are final: one last look at every function reached
  m.funcs.foldl (fun out f =>
    if g.params.contains f.name then (inputGuards (analyze f g).1 f.body).foldl (·.insert ·) out
    else out) {}
where
  /-- Rounds over the functions reached until the module's facts stop growing. -/
  fix (g : Facts) : Facts :=
    let g' := m.funcs.foldl (fun g f => if g.params.contains f.name then (analyze f g).2 else g)
      { g with grew := false }
    if g'.grew then fix g' else g'

end Clever.Flow.InputDeps
