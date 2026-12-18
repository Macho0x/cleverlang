import Clever.Flow.IR
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Flow.SchedCheck — the dependency table of SPEC-v2 §6.1 and its validator (§6.2)

The scheduler (`Flow/Sched.lean`) reorders the **items** of each **region** of a function.
This file defines what an item and a region are, what each item reads, writes and may do
(`Info`), when two items depend on each other (`depends`, the table of §6.1), and the
translation validator `checkFunc`: given a function body before and after scheduling, it
accepts iff every region of the output is a permutation of the corresponding input region
(units matched by label, their bodies validated as regions of their own) in which every pair
of items that depends on each other keeps its input order.

The validator uses nothing from the scheduler. It is deliberately simple: for each pair of
input items whose order the output inverts it evaluates `depends` directly (no transitive
shortcuts), so its cost is O(n²) integer comparisons plus one `depends` per inverted pair.
It walks the output items in order (`matchItems`), matching each with an unused input item
and checking that no unused input item before that one depends on it; the pairs checked are
exactly the inverted pairs.

Every function here that the validator runs is total, so that `Clever/Flow/SchedProofs.lean`
can prove it sound (`checkFunc_sound`): whatever it accepts behaves as its input does, given
only that distinct roots' objects are disjoint and data segments read-only (the facts below).
The theorem holds for every `Env`; `envOf` is not trusted.

What the table relies on, and why it holds for Flow out of `Optimize`:
- A temp (`mutable = false`) is written by one instruction and read only where that write
  dominates (IR invariant, `Legalize.validate` checks the single write); parameters are never
  written. So inside one region (straight-line, no loop) every read of such a local sees one
  value, and two addresses built from the same such locals are the same address.
- Every pointer parameter is `restrict` (SPEC-v1 §3.4) and an `alloca` is fresh memory, so
  accesses through different such roots never overlap. Data segments are never written.
-/

namespace Clever.Flow.Sched

/-- Where a pointer points: an `alloca` (by the local holding it), a pointer parameter, a
data segment, or anything else. -/
inductive Root where
  | alloca (id : LocalId)
  | param (id : LocalId)
  | data (seg : String)
  | unknown
  deriving BEq, Repr, Inhabited

/-- Per-function facts the dependency table needs. -/
structure Env where
  /-- The root of each pointer local whose value is fixed (written once, or a parameter). -/
  roots  : Std.HashMap LocalId Root := {}
  /-- Locals that hold one value wherever they are read: parameters and temps. -/
  stable : Std.HashSet LocalId := {}
  /-- Functions of the module marked `hw` (calls to them are barriers, §0.3 rule 6). -/
  hwFuncs : Std.HashSet String := {}

/-- One memory access of an item: `size` bytes (unknown for `copyBytes`/`fillBytes`) at
`base + index·scale + off`. -/
structure Access where
  write : Bool
  root  : Root
  base  : Operand
  index : Option (Operand × Nat)
  off   : Nat
  size  : Option Nat
  deriving Repr, Inhabited

/-- What an item does, as far as ordering is concerned. -/
structure Info where
  reads   : Array LocalId := #[]
  writes  : Array LocalId := #[]
  mem     : Array Access := #[]
  /-- A guard or a call (or a unit containing one): it may trap. -/
  trapper : Bool := false
  /-- Must stay after a `trapper` before it: a guard, a call, a store-like instruction or an
  operation with a backend precondition. -/
  ordered : Bool := false
  call    : Bool := false
  /-- A call to an `extern` or `hw` function, or an `assume`: nothing moves across it. -/
  barrier : Bool := false
  deriving Repr, Inhabited

def Info.union (a b : Info) : Info :=
  { reads := a.reads ++ b.reads, writes := a.writes ++ b.writes, mem := a.mem ++ b.mem,
    trapper := a.trapper || b.trapper, ordered := a.ordered || b.ordered,
    call := a.call || b.call, barrier := a.barrier || b.barrier }

/-! ## Items, guards and units -/

/-- A guard: `ite c [trap] []` or `ite c [] [trap]`. -/
def isGuard : Inst → Bool
  | .ite _ [.trap ..] [] => true
  | .ite _ [] [.trap ..] => true
  | _ => false

mutual
/-- An instruction a unit may contain, given the labels `bound` inside the unit: no `loop`,
`ret`, `par` or `alloca`, and branches only to labels in `bound` (the blocks it is in). -/
def instOk (bound : List String) : Inst → Bool
  | .loop .. | .ret _ | .par .. | .alloca .. => false
  | .br l | .brIf _ l => bound.contains l
  | .block l b => unitOk (l :: bound) b
  | .ite _ t e => unitOk bound t && unitOk bound e
  -- a switch ends a region (`checkOther`); kept out of units so that their footprint stays
  -- that of straight-line code, guards and blocks (`SchedProofs.Footprint`)
  | .switch .. => false
  | _ => true

/-- Every instruction of the list is `instOk` (a unit's own label is added by the caller). -/
def unitOk (bound : List String) : List Inst → Bool
  | [] => true
  | i :: rest => instOk bound i && unitOk bound rest
end

/-- A unit: a `block` whose body contains no `loop`, `ret`, `par` or `alloca`, and branches
only to labels bound inside it (its own, or a nested block's): an inlined call. -/
def isUnit : Inst → Bool
  | .block l b => unitOk [l] b
  | _ => false

/-- Items are what a region holds (§6.1): straight-line instructions, guards and units. -/
def isItem (i : Inst) : Bool :=
  match i with
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .mov ..
  | .prim .. | .addr .. | .dataAddr .. | .load .. | .store .. | .vload .. | .vstore ..
  | .memcpy .. | .memset .. | .copyBytes .. | .fillBytes .. | .assume .. | .call .. => true
  | .ite .. => isGuard i
  | .block .. => isUnit i
  | _ => false

/-! ## What an item reads, writes and may do -/

def opLocals : Operand → Array LocalId
  | .local id => #[id]
  | .imm .. => #[]

def addrLocals (a : Addr) : Array LocalId :=
  opLocals a.base ++ (a.index.map opLocals).getD #[]

def Env.rootOf (env : Env) : Operand → Root
  | .local id => env.roots.getD id .unknown
  | .imm .. => .unknown

def Env.access (env : Env) (write : Bool) (a : Addr) (size : Option Nat) : Access :=
  { write, root := env.rootOf a.base, base := a.base, index := a.index.map (·, a.scale),
    off := a.offset, size }

/-- Binary operations with a backend precondition (§6.1): division and remainder, shifts by
a non-constant amount, and shifts by an out-of-range constant (`n ≥ w.bits`). -/
def precondBin : BinOp → W → Operand → Bool
  | .udiv, _, _ | .urem, _, _ | .sdiv, _, _ | .srem, _, _ => true
  | .shl, _, .local _ | .lshr, _, .local _ | .ashr, _, .local _ => true
  | .shl, w, .imm _ n | .lshr, w, .imm _ n | .ashr, w, .imm _ n => n ≥ w.bits
  | _, _, _ => false

mutual
/-- `Info` of one instruction, units and nested lists included (a container is the union of
its contents plus what its own fields read). -/
def info (env : Env) : Inst → Info
  | .bin d op w a b =>
    { reads := opLocals a ++ opLocals b, writes := #[d], ordered := precondBin op w b }
  | .not d _ a | .zext d _ _ a | .trunc d _ _ a | .sext d _ _ a | .mov d a =>
    { reads := opLocals a, writes := #[d] }
  | .select d _ c a b => { reads := opLocals c ++ opLocals a ++ opLocals b, writes := #[d] }
  | .prim ds _ args => { reads := args.toArray.flatMap opLocals, writes := ds.toArray }
  -- pointer arithmetic out of its object is undefined in C even when unused: an address
  -- stays after the guards before it (its bounds check), like a load
  | .addr d a => { reads := addrLocals a, writes := #[d], ordered := true }
  | .dataAddr d _ => { writes := #[d] }
  | .alloca d _ _ => { writes := #[d], barrier := true }
  | .load d w a =>
    { reads := addrLocals a, writes := #[d], mem := #[env.access false a (some w.bytes)],
      ordered := true }
  | .vload d lane n a =>
    { reads := addrLocals a, writes := #[d], mem := #[env.access false a (some (lane.bytes * n))],
      ordered := true }
  | .store w a v =>
    { reads := addrLocals a ++ opLocals v, mem := #[env.access true a (some w.bytes)],
      ordered := true }
  | .vstore lane n a v =>
    { reads := addrLocals a ++ opLocals v, mem := #[env.access true a (some (lane.bytes * n))],
      ordered := true }
  | .memcpy d s n =>
    { reads := addrLocals d ++ addrLocals s,
      mem := #[env.access true d (some n), env.access false s (some n)], ordered := true }
  | .memset d _ n =>
    { reads := addrLocals d, mem := #[env.access true d (some n)], ordered := true }
  | .copyBytes d s n =>
    { reads := addrLocals d ++ addrLocals s ++ opLocals n,
      mem := #[env.access true d none, env.access false s none], ordered := true }
  | .fillBytes d b n =>
    { reads := addrLocals d ++ opLocals b ++ opLocals n,
      mem := #[env.access true d none], ordered := true }
  | .assume c _ => { reads := opLocals c, barrier := true }
  | .call k ds callee args =>
    { reads := args.toArray.flatMap opLocals, writes := ds.toArray, trapper := true,
      ordered := true, call := true, barrier := k == .extern || env.hwFuncs.contains callee }
  | .par .. => { barrier := true, trapper := true, ordered := true, call := true }
  -- heap allocation and release (SPEC-v3 §2.4): the accounting is ordered state
  | .halloc d n _ => { reads := opLocals n, writes := #[d], barrier := true, trapper := true,
                       ordered := true }
  | .hfree p => { reads := opLocals p, barrier := true, ordered := true }
  | .arenaEnter d => { writes := #[d], barrier := true, ordered := true }
  | .arenaExit a => { reads := opLocals a, barrier := true, ordered := true }
  | .hrealloc d p n => { reads := (p.map opLocals).getD #[] ++ opLocals n, writes := #[d], barrier := true,
                         trapper := true, ordered := true }
  | .trap .. => { trapper := true, ordered := true }
  | .ite c t e =>
    let inner := infoList env (infoList env {} t) e
    { inner with reads := opLocals c ++ inner.reads }
  | .switch c _ as d =>
    let inner := infoArms env (infoList env {} d) as
    { inner with reads := opLocals c ++ inner.reads }
  | .brIf c _ => { reads := opLocals c }
  | .ret vs => { reads := vs.toArray.flatMap opLocals, barrier := true }
  | .block _ b => infoList env {} b
  | .loop _ b => infoList env {} b
  | .br _ => {}

/-- `acc` united with the `Info` of every instruction of a list, first to last (the fold
`l.foldl (fun acc j => acc.union (info env j)) acc`). -/
def infoList (env : Env) (acc : Info) : List Inst → Info
  | [] => acc
  | j :: js => infoList env (acc.union (info env j)) js

/-- `acc` united with the `Info` of every arm of a switch. -/
def infoArms (env : Env) (acc : Info) : List (List Nat × List Inst) → Info
  | [] => acc
  | (_, b) :: rest => infoArms env (infoList env acc b) rest
end

/-! ## The dependency table -/

def intersects (a b : Array LocalId) : Bool :=
  a.any fun x => b.contains x

def Root.distinct : Root → Root → Bool
  | .alloca a, .alloca b => a != b
  | .param a, .param b => a != b
  | .alloca _, .param _ | .param _, .alloca _ => true
  | _, _ => false

/-- An operand whose value is the same at every read inside a region. -/
def Env.stableOp (env : Env) : Operand → Bool
  | .local id => env.stable.contains id
  | .imm .. => true

/-- The address as `base + nonconst + const` when its value is fixed: `nonconst` is the
index local and its scale (absent for a constant index). -/
def Env.splitAddr (env : Env) (a : Access) : Option (Operand × Option (LocalId × Nat) × Nat) :=
  if !env.stableOp a.base then none else
  match a.index with
  | none => some (a.base, none, a.off)
  | some (.imm _ v, s) => some (a.base, none, v * s + a.off)
  | some (.local id, s) => if env.stable.contains id then some (a.base, some (id, s), a.off) else none

/-- §6.1: two accesses do not overlap when their roots are distinct `restrict` parameters or
`alloca`s, when one of them is a data segment (never written; the caller asks only when one
of the two writes), or when they are at the same base and non-constant part with disjoint
constant byte ranges. -/
def Env.mayOverlap (env : Env) (a b : Access) : Bool :=
  if a.root.distinct b.root then false
  else if a.root matches .data _ then false
  else if b.root matches .data _ then false
  else
    match env.splitAddr a, env.splitAddr b, a.size, b.size with
    | some (ba, na, ca), some (bb, nb, cb), some sa, some sb =>
      if ba == bb && na == nb && ca + sa ≤ 2 ^ 64 && cb + sb ≤ 2 ^ 64 then
        !(ca + sa ≤ cb || cb + sb ≤ ca)
      else true
    | _, _, _, _ => true

/-- `B` (later in the input) must stay after `A`: the table of SPEC-v2 §6.1. -/
def depends (env : Env) (a b : Info) : Bool :=
  -- data
  intersects b.reads a.writes || intersects b.writes a.writes || intersects b.writes a.reads ||
  -- barrier
  a.barrier || b.barrier ||
  -- trap order and guarded operations (symmetric trap-store ordering: neither hoist a store
  -- above a trap nor hoist a trap above a preceding store)
  (a.trapper && b.ordered) || (b.trapper && a.mem.any (·.write)) ||
  -- calls against memory
  (a.call && !b.mem.isEmpty) || (b.call && !a.mem.isEmpty) ||
  -- memory
  a.mem.any (fun x => b.mem.any fun y => (x.write || y.write) && env.mayOverlap x y)

/-! ## Function environment -/

private partial def countWrites (env : Env) (m : Std.HashMap LocalId Nat) :
    List Inst → Std.HashMap LocalId Nat
  | [] => m
  | i :: rest =>
    let m := match i with
      | .block _ b | .loop _ b => countWrites env m b
      | .ite _ t e => countWrites env (countWrites env m t) e
      | .switch _ _ as d => as.foldl (fun m a => countWrites env m a.2) (countWrites env m d)
      | _ => (info env i).writes.foldl (fun m d => m.insert d (m.getD d 0 + 1)) m
    countWrites env m rest

private partial def defsOf (acc : Std.HashMap LocalId Inst) : List Inst → Std.HashMap LocalId Inst
  | [] => acc
  | i :: rest =>
    let acc := match i with
      | .alloca d .. | .dataAddr d _ | .addr d _ | .mov d _ => acc.insert d i
      | .block _ b | .loop _ b => defsOf acc b
      | .ite _ t e => defsOf (defsOf acc t) e
      | .switch _ _ as d => as.foldl (fun acc a => defsOf acc a.2) (defsOf acc d)
      | _ => acc
    defsOf acc rest

/-- The `@hw` functions of `m` (`envOf`). -/
def hwFuncsOf (m : Module) : Std.HashSet String :=
  m.funcs.foldl (fun s g => if g.hw.isSome then s.insert g.name else s) {}

/-- `envOf m f`, given `hwFuncsOf m` (computed once per module by `Sched.run`). -/
def envOfWith (hwFuncs : Std.HashSet String) (f : Func) : Env := Id.run do
  let base : Env := { hwFuncs }
  let writes := countWrites base {} f.body
  let mut stable : Std.HashSet LocalId := {}
  for p in f.params do stable := stable.insert p
  for l in f.locals do
    if !l.mutable && writes.getD l.id 0 ≤ 1 && !f.params.contains l.id then
      stable := stable.insert l.id
  let defs := defsOf {} f.body
  let mut roots : Std.HashMap LocalId Root := {}
  for p in f.params do
    -- an `aliased` parameter is not `restrict`: its accesses have no known root
    if (f.findLocal? p).any (·.ty == .ptr) && !f.aliased.contains p then
      roots := roots.insert p (.param p)
  -- resolve chains `addr`/`mov` of a fixed pointer, a few levels deep
  for _ in [0:8] do
    for (d, i) in defs.toList do
      if stable.contains d && !roots.contains d then
        match i with
        | .alloca .. => roots := roots.insert d (.alloca d)
        | .dataAddr _ s => roots := roots.insert d (.data s)
        | .addr _ { base := .local s, .. } | .mov _ (.local s) =>
          if let some r := roots.get? s then roots := roots.insert d r
        | _ => pure ()
  pure { roots, stable, hwFuncs }

/-- The environment of `f` in module `m`. -/
def envOf (m : Module) (f : Func) : Env := envOfWith (hwFuncsOf m) f

/-! ## The validator (§6.2) -/

/-- A list of instructions cut into regions (maximal runs of items) and the instructions
that end them. -/
inductive Seg where
  | region (items : Array Inst)
  | other (i : Inst)
  deriving Inhabited

def segments (xs : List Inst) : Array Seg := Id.run do
  let mut out : Array Seg := #[]
  let mut cur : Array Inst := #[]
  for i in xs do
    if isItem i then cur := cur.push i
    else
      unless cur.isEmpty do out := out.push (.region cur)
      cur := #[]
      out := out.push (.other i)
  unless cur.isEmpty do out := out.push (.region cur)
  return out

/-- A cheap key for matching input and output items: equal items have equal keys. -/
def itemKey : Inst → String
  | .block l _ => "U" ++ l
  | .bin d .. | .not d .. | .zext d .. | .trunc d .. | .sext d .. | .select d .. | .mov d ..
  | .addr d .. | .dataAddr d .. | .load d .. | .vload d .. => s!"d{d}"
  | .prim ds .. | .call _ ds .. => s!"p{ds}"
  | .store _ a _ | .vstore _ _ a _ | .memset a .. | .fillBytes a .. =>
    s!"s{repr a.base}/{a.offset}"
  | .memcpy a .. | .copyBytes a .. => s!"c{repr a.base}/{a.offset}"
  | .ite (.local c) .. => s!"g{c}"
  | .assume (.local c) _ => s!"a{c}"
  | _ => "?"

def fail (fn msg : String) : Except String α :=
  throw s!"internal compiler error: the scheduler's output for `{fn}` was rejected by the validator: {msg}"

/-! The validator compares instructions with `Inst.eqb`, a field-by-field decision of
equality (`Inst` derives only `BEq`; `SchedProofs.eqb_sound` proves `eqb a b → a = b`). -/

deriving instance DecidableEq for Operand
deriving instance DecidableEq for Addr
deriving instance DecidableEq for Clever.ScalarPrim
deriving instance DecidableEq for Clever.VBin
deriving instance DecidableEq for Clever.VRed
deriving instance DecidableEq for Clever.VShift
deriving instance DecidableEq for Clever.VecPrim
deriving instance DecidableEq for Clever.CtPrim
deriving instance DecidableEq for Clever.FloatPrim
deriving instance DecidableEq for Clever.Prim

mutual
/-- `a = b`, decided field by field. -/
def Inst.eqb : Inst → Inst → Bool
  | .bin d op w a b, .bin d' op' w' a' b' =>
    decide (d = d' ∧ op = op' ∧ w = w' ∧ a = a' ∧ b = b')
  | .not d w a, .not d' w' a' => decide (d = d' ∧ w = w' ∧ a = a')
  | .zext d f t a, .zext d' f' t' a' => decide (d = d' ∧ f = f' ∧ t = t' ∧ a = a')
  | .trunc d f t a, .trunc d' f' t' a' => decide (d = d' ∧ f = f' ∧ t = t' ∧ a = a')
  | .sext d f t a, .sext d' f' t' a' => decide (d = d' ∧ f = f' ∧ t = t' ∧ a = a')
  | .select d ty c a b, .select d' ty' c' a' b' =>
    decide (d = d' ∧ ty = ty' ∧ c = c' ∧ a = a' ∧ b = b')
  | .mov d a, .mov d' a' => decide (d = d' ∧ a = a')
  | .alloca d n al, .alloca d' n' al' => decide (d = d' ∧ n = n' ∧ al = al')
  | .dataAddr d g, .dataAddr d' g' => decide (d = d' ∧ g = g')
  | .addr d a, .addr d' a' => decide (d = d' ∧ a = a')
  | .load d w a, .load d' w' a' => decide (d = d' ∧ w = w' ∧ a = a')
  | .store w a v, .store w' a' v' => decide (w = w' ∧ a = a' ∧ v = v')
  | .memcpy d s n, .memcpy d' s' n' => decide (d = d' ∧ s = s' ∧ n = n')
  | .memset d b n, .memset d' b' n' => decide (d = d' ∧ b = b' ∧ n = n')
  | .prim ds p as, .prim ds' p' as' => decide (ds = ds' ∧ p = p' ∧ as = as')
  | .vload d l n a, .vload d' l' n' a' => decide (d = d' ∧ l = l' ∧ n = n' ∧ a = a')
  | .vstore l n a v, .vstore l' n' a' v' => decide (l = l' ∧ n = n' ∧ a = a' ∧ v = v')
  | .assume c o, .assume c' o' => decide (c = c' ∧ o = o')
  | .par f c n, .par f' c' n' => decide (f = f' ∧ c = c' ∧ n = n')
  | .copyBytes d s n, .copyBytes d' s' n' => decide (d = d' ∧ s = s' ∧ n = n')
  | .fillBytes d b n, .fillBytes d' b' n' => decide (d = d' ∧ b = b' ∧ n = n')
  | .call k ds f as, .call k' ds' f' as' => decide (k = k' ∧ ds = ds' ∧ f = f' ∧ as = as')
  | .trap r n, .trap r' n' => decide (r = r' ∧ n = n')
  | .block l b, .block l' b' => decide (l = l') && Inst.eqbList b b'
  | .loop l b, .loop l' b' => decide (l = l') && Inst.eqbList b b'
  | .ite c t e, .ite c' t' e' => decide (c = c') && Inst.eqbList t t' && Inst.eqbList e e'
  | .switch c w as d, .switch c' w' as' d' =>
    decide (c = c' ∧ w = w') && Inst.eqbArms as as' && Inst.eqbList d d'
  | .br l, .br l' => decide (l = l')
  | .brIf c l, .brIf c' l' => decide (c = c' ∧ l = l')
  | .ret vs, .ret vs' => decide (vs = vs')
  | .halloc d n a, .halloc d' n' a' => decide (d = d' ∧ n = n' ∧ a = a')
  | .hfree p, .hfree p' => decide (p = p')
  | .arenaEnter d, .arenaEnter d' => decide (d = d')
  | .arenaExit a, .arenaExit a' => decide (a = a')
  | .hrealloc d p n, .hrealloc d' p' n' => decide (d = d' ∧ p = p' ∧ n = n')
  | _, _ => false

/-- `as = bs`, decided element by element. -/
def Inst.eqbList : List Inst → List Inst → Bool
  | [], [] => true
  | a :: as, b :: bs => Inst.eqb a b && Inst.eqbList as bs
  | _, _ => false

/-- The arms of two switches are equal, decided arm by arm. -/
def Inst.eqbArms : List (List Nat × List Inst) → List (List Nat × List Inst) → Bool
  | [], [] => true
  | (ks, a) :: as, (ks', b) :: bs => decide (ks = ks') && Inst.eqbList a b && Inst.eqbArms as bs
  | _, _ => false
end

/-- The maximal run of items at the head of a list, and the rest. -/
def splitItems : List Inst → List Inst × List Inst
  | [] => ([], [])
  | i :: is =>
    if isItem i then
      let r := splitItems is
      (i :: r.1, r.2)
    else ([], i :: is)

theorem splitItems_snd_sizeOf (l : List Inst) : sizeOf (splitItems l).2 ≤ sizeOf l := by
  induction l with
  | nil => simp [splitItems]
  | cons i is ih =>
    simp only [splitItems]
    split
    · simp only [List.cons.sizeOf_spec]; omega
    · exact Nat.le_refl _

theorem splitItems_fst_sizeOf (l : List Inst) : sizeOf (splitItems l).1 ≤ sizeOf l := by
  induction l with
  | nil => simp [splitItems]
  | cons i is ih =>
    simp only [splitItems]
    split
    · simp only [List.cons.sizeOf_spec]; omega
    · simp only [List.nil.sizeOf_spec, List.cons.sizeOf_spec]; omega

/-- An output item matches an input item: the same instruction, or a unit with the same
label (its body is validated as a region list of its own). -/
def sameItem (x y : Inst) : Bool :=
  match x, y with
  | .block l _, .block l' _ => decide (l = l')
  | _, _ => Inst.eqb x y

/-- `p a` for every `a < k` (scanned from `k - 1` down; a loop). -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => p k && allBelow p k

/-- The least `a < k` with `p a = false` (for the error message). -/
def firstFail (p : Nat → Bool) (k : Nat) : Nat :=
  ((List.range k).find? (fun a => !p a)).getD 0

mutual
/-- Validate one function body (`inp` before scheduling, `out` after): the same sequence of
regions (maximal runs of items) and other instructions; regions validated by `checkRegion`,
other instructions by `checkOther`. -/
def checkList (env : Env) (fn : String) (inp out : List Inst) : Except String Unit :=
  match inp, out with
  | [], [] => pure ()
  | x :: xs, y :: ys =>
    if isItem x then
      if isItem y then do
        checkRegion env fn (x :: (splitItems xs).1) (splitItems (y :: ys)).1
        checkList env fn (splitItems xs).2 (splitItems (y :: ys)).2
      else fail fn "the regions differ"
    else if isItem y then fail fn "the regions differ"
    else do
      checkOther env fn x y
      checkList env fn xs ys
  | _, _ => fail fn "the regions differ"
termination_by (sizeOf inp, 2, 0)
decreasing_by
  · have := splitItems_fst_sizeOf xs
    simp only [List.cons.sizeOf_spec]
    by_cases h : sizeOf (splitItems xs).1 = sizeOf xs
    · rw [h]; exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    · exact Prod.Lex.left _ _ (by omega)
  · have := splitItems_snd_sizeOf xs
    exact Prod.Lex.left _ _ (by simp only [List.cons.sizeOf_spec]; omega)
  · exact Prod.Lex.left _ _ (by simp only [List.cons.sizeOf_spec]; omega)
  · exact Prod.Lex.left _ _ (by simp only [List.cons.sizeOf_spec]; omega)

/-- Two instructions that end regions: same instruction, bodies validated. -/
def checkOther (env : Env) (fn : String) (x y : Inst) : Except String Unit :=
  match x, y with
  | .block l b, .block l' b' => do
    unless l == l' do fail fn s!"block {l} became {l'}"
    checkList env fn b b'
  | .loop l b, .loop l' b' => do
    unless l == l' do fail fn s!"loop {l} became {l'}"
    checkList env fn b b'
  | .ite c t e, .ite c' t' e' => do
    unless decide (c = c') do fail fn "an `ite` condition changed"
    checkList env fn t t'
    checkList env fn e e'
  | .switch c w as d, .switch c' w' as' d' => do
    unless decide (c = c' ∧ w = w') do fail fn "a `switch` scrutinee changed"
    checkArms env fn as as'
    checkList env fn d d'
  | _, _ => unless Inst.eqb x y do fail fn s!"an instruction that ends a region changed"
termination_by (sizeOf x, 2, 0)
decreasing_by
  all_goals exact Prod.Lex.left _ _ (by simp only [Inst.block.sizeOf_spec, Inst.loop.sizeOf_spec, Inst.ite.sizeOf_spec, Inst.switch.sizeOf_spec]; omega)

/-- The arms of two switches: the same keys, bodies validated pairwise. -/
def checkArms (env : Env) (fn : String) (as as' : List (List Nat × List Inst)) :
    Except String Unit :=
  match as, as' with
  | [], [] => pure ()
  | (ks, b) :: rest, (ks', b') :: rest' => do
    unless decide (ks = ks') do fail fn "the keys of a `switch` arm changed"
    checkList env fn b b'
    checkArms env fn rest rest'
  | _, _ => fail fn "a `switch` gained or lost an arm"
termination_by (sizeOf as, 2, 0)
decreasing_by
  all_goals exact Prod.Lex.left _ _ (by simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega)


/-- One region: a permutation of the input (units matched by label and validated inside)
that keeps the input order of every dependent pair. -/
def checkRegion (env : Env) (fn : String) (xs ys : List Inst) : Except String Unit := do
  unless xs.length == ys.length do
    fail fn s!"a region of {xs.length} items has {ys.length} after scheduling"
  if Inst.eqbList xs ys then return
  -- candidates for each output item: the input items with its key, in input order
  let xa := xs.toArray
  let mut byKey : Std.HashMap String (Array Nat) := {}
  for h : k in [0:xa.size] do
    let key := itemKey xa[k]
    byKey := byKey.insert key ((byKey.getD key #[]).push k)
  matchItems env fn xa (xa.map (info env)) byKey (Array.replicate xa.size false) ys
termination_by (sizeOf xs, 1, 0)
decreasing_by exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))

/-- Match the output items `ys`, in order, against the input items `xa` not yet `used`: each
is the first unused input item it matches (`sameItem`; a unit's body is validated against
the input unit's), and no unused input item before that one depends on it (`depends`): that
is, every pair of items whose order the output inverts is independent. -/
def matchItems (env : Env) (fn : String) (xa : Array Inst) (infos : Array Info)
    (byKey : Std.HashMap String (Array Nat)) (used : Array Bool) :
    List Inst → Except String Unit
  | [] => pure ()
  | y :: ys => do
    let cands := byKey.getD (itemKey y) #[]
    match cands.find? (fun k => decide (k < xa.size) && !used[k]! && sameItem xa[k]! y) with
    | none => fail fn s!"an item of a region is not in its input (added or duplicated)"
    | some k =>
      match hk : xa[k]?, y with
      | some (.block l b), .block _ b' =>
        have : sizeOf b < sizeOf xa.toList := by
          have hm : Inst.block l b ∈ xa.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hk)
          have := List.sizeOf_lt_of_mem hm
          simp only [Inst.block.sizeOf_spec] at this
          omega
        checkList env fn b b'
      | _, _ => pure ()
      let ok := fun a => used[a]! || !depends env infos[a]! infos[k]!
      unless allBelow ok k do
        fail fn s!"items {firstFail ok k} and {k} of a region depend on each other but were swapped"
      matchItems env fn xa infos byKey (used.set! k true) ys
termination_by l => (sizeOf xa.toList, 0, l.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (by assumption)
    | exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

/-- Validate a scheduled function against the original. -/
def checkFunc (m : Module) (before after : Func) : Except String Unit :=
  checkList (envOf m before) before.name before.body after.body

/-- `checkFunc m` with `hwFuncsOf m` computed once (`checkFuncWith_eq`). -/
def checkFuncWith (hwFuncs : Std.HashSet String) (before after : Func) : Except String Unit :=
  checkList (envOfWith hwFuncs before) before.name before.body after.body

theorem checkFuncWith_eq (m : Module) (before after : Func) :
    checkFuncWith (hwFuncsOf m) before after = checkFunc m before after := rfl

end Clever.Flow.Sched
