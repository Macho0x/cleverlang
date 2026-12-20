import Clever.Flow.TailRec
import Std.Data.HashSet

/-!
# Clever.Flow.TailCall — `@musttail` (SPEC-v3 §6.13)

`Func.musttail` says that every call the function makes into its own recursive group (a callee
from which a chain of calls leads back to the function) needs no stack: the call is the last
thing the function does, and nothing it is given lives in the function's frame. `check`
decides that on a Flow module; `normalize` rewrites the function for the C printer, which
then prints `__attribute__((musttail)) return g(..);` (`Backend/C.lean`).

**Tail position** is decided as `Flow.TailRec` does: what runs after the call is only copies
(`mov`), block exits and a `ret` of the call's own results. A drop of an owned value, a copy of
an aggregate result, an unlock, a conversion: each is an instruction after the call, so the call
is not a tail call. `normalize` puts that `ret` right after the call, which changes nothing
(the skipped copies only write locals the `ret` already replaced, `TailRec.substCont`).

**Frame pointers.** A pointer that may be derived from one of the function's own `alloca`s
must not be an argument: the frame is gone when the callee runs. Pointers are derived only by
`addr`, `mov` and `select` (`IR.lean`); one loaded from memory is a heap handle.

A *self* tail call does not need any of it: `loops` makes it a branch (`TailRec`), so it
takes no stack on any compiled target, whatever the C compiler.
-/

namespace Clever.Flow.TailCall

open TailRec (Cont substCont)

/-- The direct and `par` callees of a body. -/
partial def callees : List Inst → List String
  | [] => []
  | i :: rest =>
    (match i with
      | .call .direct _ c _ => [c]
      | .par c _ _ => [c]
      | .block _ b | .loop _ b => callees b
      | .ite _ t e => callees t ++ callees e
      | .switch _ _ as d => callees (as.flatMap (·.2) ++ d)
      | _ => []) ++ callees rest

/-- Is `target` reached from `work` along `succ`? -/
partial def reaches (succ : String → List String) (target : String) :
    List String → Std.HashSet String → Bool
  | [], _ => false
  | n :: more, seen =>
    if n == target then true
    else if seen.contains n then reaches succ target more seen
    else reaches succ target (succ n ++ more) (seen.insert n)

/-- The callees of `f` that lead back to `f`. -/
def group (m : Module) (f : Func) : List String :=
  let succ (n : String) : List String :=
    match m.findFunc? n with
    | some g => (callees g.body).eraseDups
    | none => []
  (callees f.body).eraseDups.filter fun c => reaches succ f.name [c] {}

/-- The locals of `xs` that may point into an `alloca` of the function, given the ones known
so far. -/
partial def frameStep (s : Std.HashSet LocalId) (xs : List Inst) : Std.HashSet LocalId :=
  xs.foldl (fun s i =>
    let is (o : Operand) : Bool := match o with
      | .local x => s.contains x
      | _ => false
    match i with
    | .alloca d .. => s.insert d
    | .mov d a => if is a then s.insert d else s
    | .addr d a => if is a.base then s.insert d else s
    | .select d .ptr _ a b => if is a || is b then s.insert d else s
    | .block _ b | .loop _ b => frameStep s b
    | .ite _ t e => frameStep (frameStep s t) e
    | .switch _ _ as d => frameStep (as.foldl (fun s a => frameStep s a.2) s) d
    | _ => s) s

/-- `frameStep` to its fixed point. -/
partial def frameLocals (xs : List Inst) (s : Std.HashSet LocalId := {}) : Std.HashSet LocalId :=
  let s' := frameStep s xs
  if s'.size == s.size then s else frameLocals xs s'

structure Ctx where
  group : List String
  frame : Std.HashSet LocalId

/-- A call that is not a tail call, and why. -/
structure Bad where
  callee : String
  why : String
  deriving Repr, Inhabited

mutual
/-- Rewrite one instruction whose continuation is `k` (see `TailRec.rwI`): a call of the group
in tail position gets its `ret`, any other call of the group is recorded. -/
def rwI (c : Ctx) (env : List (String × Cont)) (k : Cont) :
    Inst → List Bad → List Inst × Cont × List Bad
  | .mov d s, bad => ([.mov d s], substCont d s k, bad)
  | .ret vs, bad => ([.ret vs], some vs, bad)
  | .br l, bad => ([.br l], (env.lookup l).getD none, bad)
  | .brIf cnd l, bad =>
    let kb := (env.lookup l).getD none
    ([.brIf cnd l], if kb == k then k else none, bad)
  | .call .direct ds f as, bad =>
    if !c.group.contains f then ([.call .direct ds f as], none, bad)
    else if k != some (ds.map .local) then
      ([.call .direct ds f as], none,
        { callee := f, why := "the function still has something to do after it (an operation on the result, a drop of an owned value, a copy of an aggregate)" } :: bad)
    else if as.any (fun | .local x => c.frame.contains x | _ => false) then
      ([.call .direct ds f as], none,
        { callee := f, why := "an argument is a borrow or a by-value aggregate in the caller's frame, which the tail call gives up" } :: bad)
    else ([.call .direct ds f as, .ret (ds.map .local)], none, bad)
  | .par f ctx n, bad =>
    if c.group.contains f then
      ([.par f ctx n], none, { callee := f, why := "it is made by a `par for`" } :: bad)
    else ([.par f ctx n], none, bad)
  | .block l b, bad =>
    let (b', kb, bad) := rwL c ((l, k) :: env) k b bad
    ([.block l b'], kb, bad)
  | .loop l b, bad =>
    let (b', _, bad) := rwL c ((l, none) :: env) k b bad
    ([.loop l b'], none, bad)
  | .ite cnd t e, bad =>
    let (t', kt, bad) := rwL c env k t bad
    let (e', ke, bad) := rwL c env k e bad
    ([.ite cnd t' e'], if kt == ke then kt else none, bad)
  | .switch cnd w as d, bad =>
    let (as', ks, bad) := rwA c env k as bad
    let (d', kd, bad) := rwL c env k d bad
    ([.switch cnd w as' d'], if ks.all (· == kd) then kd else none, bad)
  | i, bad => ([i], none, bad)

def rwL (c : Ctx) (env : List (String × Cont)) (k : Cont) :
    List Inst → List Bad → List Inst × Cont × List Bad
  | [], bad => ([], k, bad)
  | i :: is, bad =>
    let (is', ka, bad) := rwL c env k is bad
    let (i', kb, bad) := rwI c env ka i bad
    (i' ++ is', kb, bad)

/-- `rwL` on each arm of a switch, all continuing with `k`: the arms and their entry
continuations. -/
def rwA (c : Ctx) (env : List (String × Cont)) (k : Cont) :
    List (List Nat × List Inst) → List Bad → List (List Nat × List Inst) × List Cont × List Bad
  | [], bad => ([], [], bad)
  | (ks, b) :: rest, bad =>
    let (b', kb, bad) := rwL c env k b bad
    let (rest', kr, bad) := rwA c env k rest bad
    ((ks, b') :: rest', kb :: kr, bad)
end

/-- Why the C prototypes of `f` and its callee `g` cannot be the ends of a tail call. -/
def protoProblem (f g : Func) : Option String :=
  let isVec (t : VTy) : Bool := t matches .vec ..
  if f.sret || g.sret then some "an aggregate result is written through the caller's memory"
  else if f.paramTys != g.paramTys then
    some s!"its parameters ({", ".intercalate (g.paramTys.map toString)}) are not the caller's ({", ".intercalate (f.paramTys.map toString)})"
  else if f.results != g.results then
    some s!"its result ({", ".intercalate (g.results.map toString)}) is not the caller's ({", ".intercalate (f.results.map toString)})"
  else if (f.paramTys ++ f.results).any isVec then some "`Vec` parameters and results are passed inline"
  else if f.preserveNone != g.preserveNone then some "one of the two is `@preserve_none` and the other is not"
  else none

/-- `f` with every call into its group followed by its `ret`, or the calls that are not tail
calls. A callee that is not in `m` is not of the group. -/
def normalize (m : Module) (f : Func) : Except (List Bad) Func := do
  let gs := group m f
  if gs.isEmpty then return f
  let protos := gs.filterMap fun n => do
    let g ← m.findFunc? n
    let why ← protoProblem f g
    some ({ callee := n, why } : Bad)
  unless protos.isEmpty do throw protos
  let c : Ctx := { group := gs, frame := frameLocals f.body }
  let kEnd : Cont := if f.results.isEmpty then some [] else none
  let (body, _, bad) := rwL c [] kEnd f.body []
  unless bad.isEmpty do throw bad
  return { f with body }

/-- The calls of `m`'s `musttail` functions that are not tail calls: `(function, call)`. -/
def check (m : Module) : List (String × Bad) :=
  (m.funcs.filter (·.musttail)).flatMap fun f => match normalize m f with
    | .ok _ => []
    | .error bs => bs.map (f.name, ·)

/-- The self tail calls of the `musttail` functions as loops (`TailRec.tailRecFn`). -/
def loops (m : Module) : Module :=
  if m.funcs.any (·.musttail) then
    { m with funcs := m.funcs.map fun f => if f.musttail then TailRec.tailRecFn f else f }
  else m

end Clever.Flow.TailCall
