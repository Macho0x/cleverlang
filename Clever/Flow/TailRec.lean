import Clever.Flow.IR

/-!
# Clever.Flow.TailRec — self tail calls become loops

Used by `clever wasm --direct` (`Driver.toFlowWasmDirect`), last step before the emitter.
A call `dsts := f(args)` inside `f` whose continuation is only copies (`mov`), block exits
and `ret dsts` becomes `params := args; br l`, and the body of `f` is wrapped in `loop l`.
LLVM does the same on the `clever wasm` route (tail-recursion elimination), so a recursion
the interpreter runs to any depth (`tests/cases/poly_generic_rec.clv`, `nth` with
`k = 10000`) does not overflow V8's stack on the direct route either.

Why the loop computes what the recursion does, for a function without `alloca`:
* a call owns no memory then, so the next iteration clobbers nothing the caller could read;
* the continuation skipped after the call only writes locals and then returns them, which
  the loop's next iteration returns instead (the copies are folded into the continuation
  `ret rs` as a substitution, `substCont`);
* every Flow function reads only locals it wrote before in the same invocation (reading an
  uninitialized local is an interpreter error, IR.lean *Locals*), so the values the previous
  iteration left in the locals are never observed;
* the call depth is a resource (SPEC-v3 §2.5): where `stack overflow` traps is not part of a
  program's meaning, and a loop only traps later, or never.

The arguments are assigned in parallel: an argument that reads a parameter is first copied
to a fresh temp. The parameters written become slots (`mutable := true`).

One pass, right to left over every list: `rwL` returns the rewritten list and the
continuation before it, so the cost is linear in the size of the function.
-/

namespace Clever.Flow.TailRec

/-- What runs from a program point on: `some rs` — only copies and branches, then
`ret rs` (the operands as read at that point); `none` — anything else. -/
abbrev Cont := Option (List Operand)

/-- The continuation before `mov d s`, given the one after it. -/
def substCont (d : LocalId) (s : Operand) : Cont → Cont
  | some rs => some (rs.map fun o => if o == .local d then s else o)
  | none => none

structure Ctx where
  self : String
  params : List LocalId
  label : String
  ty : LocalId → VTy

/-- Fresh local ids from `next`, the temps made so far, whether a call was rewritten. -/
structure St where
  next : Nat
  temps : List Local := []
  changed : Bool := false

/-- `ps := as`, in parallel: the arguments that read a parameter go through fresh temps
first. Arguments that already are their parameter are skipped. -/
def assign (c : Ctx) (as : List Operand) (st : St) : List Inst × St :=
  let pairs := (c.params.zip as).filter fun (p, a) => a != .local p
  let (pre, post, st) := pairs.foldl (fun (pre, post, (st : St)) (p, a) =>
    match a with
    | .local x =>
      if c.params.contains x then
        (pre ++ [.mov st.next a], post ++ [.mov p (.local st.next)],
         { st with next := st.next + 1,
                   temps := st.temps ++ [{ id := st.next, name := "tre", ty := c.ty p }] })
      else (pre, post ++ [.mov p a], st)
    | _ => (pre, post ++ [.mov p a], st)) ([], [], st)
  (pre ++ post, st)

mutual
/-- Rewrite one instruction whose continuation is `k`; also returns the continuation before
it. `env` maps the enclosing labels to the continuation of a branch to them. -/
def rwI (c : Ctx) (env : List (String × Cont)) (k : Cont) : Inst → St → List Inst × Cont × St
  | .mov d s, st => ([.mov d s], substCont d s k, st)
  | .ret vs, st => ([.ret vs], some vs, st)
  | .br l, st => ([.br l], (env.lookup l).getD none, st)
  | .brIf cnd l, st =>
    let kb := (env.lookup l).getD none
    ([.brIf cnd l], if kb == k then k else none, st)
  | .call .direct ds f as, st =>
    if f == c.self && as.length == c.params.length && k == some (ds.map .local) then
      let (code, st) := assign c as st
      (code ++ [.br c.label], none, { st with changed := true })
    else ([.call .direct ds f as], none, st)
  | .block l b, st =>
    let (b', kb, st) := rwL c ((l, k) :: env) k b st
    ([.block l b'], kb, st)
  | .loop l b, st =>
    let (b', _, st) := rwL c ((l, none) :: env) k b st
    ([.loop l b'], none, st)
  | .ite cnd t e, st =>
    let (t', kt, st) := rwL c env k t st
    let (e', ke, st) := rwL c env k e st
    ([.ite cnd t' e'], if kt == ke then kt else none, st)
  | .switch cnd w as d, st =>
    let (as', ks, st) := rwA c env k as st
    let (d', kd, st) := rwL c env k d st
    ([.switch cnd w as' d'], if ks.all (· == kd) then kd else none, st)
  | i, st => ([i], none, st)

/-- `rwI` over a list whose end continuation is `k`. -/
def rwL (c : Ctx) (env : List (String × Cont)) (k : Cont) : List Inst → St → List Inst × Cont × St
  | [], st => ([], k, st)
  | i :: is, st =>
    let (is', ka, st) := rwL c env k is st
    let (i', kb, st) := rwI c env ka i st
    (i' ++ is', kb, st)

/-- `rwL` on each arm of a switch, all continuing with `k`. -/
def rwA (c : Ctx) (env : List (String × Cont)) (k : Cont) :
    List (List Nat × List Inst) → St → List (List Nat × List Inst) × List Cont × St
  | [], st => ([], [], st)
  | (ks, b) :: rest, st =>
    let (b', kb, st) := rwL c env k b st
    let (rest', kr, st) := rwA c env k rest st
    ((ks, b') :: rest', kb :: kr, st)
end

mutual
/-- Does the code have an `alloca`, or name the label `l`? -/
def blockerI (l : String) : Inst → Bool
  | .alloca .. => true
  | .block l' b | .loop l' b => l' == l || blockerL l b
  | .ite _ t e => blockerL l t || blockerL l e
  | .switch _ _ as d => blockerA l as || blockerL l d
  | _ => false

def blockerL (l : String) : List Inst → Bool
  | [] => false
  | i :: is => blockerI l i || blockerL l is

def blockerA (l : String) : List (List Nat × List Inst) → Bool
  | [] => false
  | (_, b) :: rest => blockerL l b || blockerA l rest
end

/-- The self tail calls of `f` as a loop (`f` unchanged when it has none, has an `alloca`,
or is a hardware-intrinsic reference function). -/
def tailRecFn (f : Func) : Func :=
  let label := "tre_loop"
  if f.hw.isSome || blockerL label f.body then f else
  let c : Ctx := { self := f.name, params := f.params, label,
                   ty := fun x => ((f.findLocal? x).map (·.ty)).getD .ptr }
  let kEnd : Cont := if f.results.isEmpty then some [] else none
  let (body, _, st) := rwL c [] kEnd f.body { next := f.nextLocalId }
  if !st.changed then f else
  { f with body := [.loop label body],
           locals := f.locals.map (fun l => if f.params.contains l.id then { l with mutable := true } else l)
             ++ st.temps }

def tailRec (m : Module) : Module := { m with funcs := m.funcs.map tailRecFn }

end Clever.Flow.TailRec
