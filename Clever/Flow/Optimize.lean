import Clever.Flow.Interp
import Clever.Flow.Legalize
import Clever.Flow.Facts
import Clever.Flow.Linear.Query
import Clever.Flow.Validate
import Clever.Flow.SwitchFold
import Clever.Flow.CoWHoist
import Clever.Flow.PushStrip
import Clever.Flow.ByteLoop
import Clever.Flow.SmallAgg
import Clever.Par
import Std.Data.HashMap

/-!
Bounded, target-independent Flow optimizations, implemented in Lean.

Small pointer helpers are inlined to expose fixed stack-buffer accesses. Forward unsigned
interval analysis and constant folding simplify arithmetic and branches. Non-escaping,
fixed-offset stack buffers are promoted to mutable scalar locals. The reference interpreter
path stays unoptimized, allowing differential tests to compare the two independently.

These passes are tested, not yet proved semantics-preserving. They never treat a source law
as an assumption. Unknown aliases, mixed-width overlapping accesses and loops are conservative.
-/
namespace Clever.Flow.Optimize

partial def cost (xs : List Inst) : Nat := xs.foldl (fun n i => n + match i with
  | .block _ b | .loop _ b => 1 + cost b
  | .ite _ t e => 1 + cost t + cost e
  | .switch _ _ as d => 1 + as.foldl (fun n a => n + cost a.2) 0 + cost d
  | _ => 1) 0

def mapAddr (op : Operand → Operand) (a : Addr) : Addr :=
  { a with base := op a.base, index := a.index.map op }

partial def rename (id : LocalId → LocalId) (label : String → String)
    (xs : List Inst) : List Inst := xs.map fun i =>
  let op : Operand → Operand := fun | .local n => .local (id n) | o => o
  let ad := mapAddr op
  match i with
  | .bin d k w a b => .bin (id d) k w (op a) (op b)
  | .not d w a => .not (id d) w (op a)
  | .zext d a b v => .zext (id d) a b (op v)
  | .trunc d a b v => .trunc (id d) a b (op v)
  | .sext d a b v => .sext (id d) a b (op v)
  | .select d ty c a b => .select (id d) ty (op c) (op a) (op b)
  | .mov d v => .mov (id d) (op v)
  | .alloca d n a => .alloca (id d) n a
  | .dataAddr d s => .dataAddr (id d) s
  | .addr d a => .addr (id d) (ad a)
  | .load d w a => .load (id d) w (ad a)
  | .store w a v => .store w (ad a) (op v)
  | .memcpy a b n => .memcpy (ad a) (ad b) n
  | .memset a b n => .memset (ad a) b n
  | .prim ds p vs => .prim (ds.map id) p (vs.map op)
  | .vload d l n a => .vload (id d) l n (ad a)
  | .vstore l n a v => .vstore l n (ad a) (op v)
  | .assume c o => .assume (op c) o
  | .par f c n => .par f (op c) (op n)
  | .copyBytes a b n => .copyBytes (ad a) (ad b) (op n)
  | .fillBytes a b n => .fillBytes (ad a) (op b) (op n)
  | .halloc d n a => .halloc (id d) (op n) a
  | .hfree p => .hfree (op p)
  | .hrealloc d p n => .hrealloc (id d) (p.map op) (op n)
  | .arenaEnter d => .arenaEnter (id d)
  | .arenaExit a => .arenaExit (op a)
  | .call k ds f vs => .call k (ds.map id) f (vs.map op)
  | .block l b => .block (label l) (rename id label b)
  | .loop l b => .loop (label l) (rename id label b)
  | .ite c t e => .ite (op c) (rename id label t) (rename id label e)
  | .switch c w as d =>
    .switch (op c) w (as.map fun (ks, b) => (ks, rename id label b)) (rename id label d)
  | .br l => .br (label l)
  | .brIf c l => .brIf (op c) (label l)
  | .ret vs => .ret (vs.map op)
  | .trap r k => .trap r k

partial def inlineReturns (ds : List LocalId) (exit : String) (xs : List Inst) : List Inst :=
  xs.flatMap fun i => match i with
  | .ret vs => (ds.zip vs).map (fun (d, v) => Inst.mov d v) ++ [.br exit]
  | .block l b => [.block l (inlineReturns ds exit b)]
  | .loop l b => [.loop l (inlineReturns ds exit b)]
  | .ite c t e => [.ite c (inlineReturns ds exit t) (inlineReturns ds exit e)]
  | .switch c w as d =>
    [.switch c w (as.map fun (ks, b) => (ks, inlineReturns ds exit b)) (inlineReturns ds exit d)]
  | _ => [i]

partial def hasStackOrLoop (xs : List Inst) : Bool := xs.any fun i => match i with
  | .alloca .. | .loop .. => true
  | .block _ b => hasStackOrLoop b
  | .ite _ t e => hasStackOrLoop t || hasStackOrLoop e
  | .switch _ _ as d => as.any (hasStackOrLoop ·.2) || hasStackOrLoop d
  | _ => false

structure InlineState where
  locals : List Local
  next : Nat
  budget : Nat := 4000
  /-- Stack buffers of inlined callees, hoisted to the caller's prologue (`inlineAlways`). -/
  hoisted : List Inst := []
  /-- The module's trap-site table, extended by every inlined copy (SPEC-v2 §8 F1). -/
  sites : Array Site := #[]
  /-- `Options.inlineCap`: `inline fun`s costlier than this (`inlinedCost`) stay calls. -/
  alwaysMax : Option Nat := none
  /-- `Options.inlineKeep`: `inlineBody` leaves a callee that calls one of these alone. -/
  keep : List String := []
  /-- Direct calls visited so far, in the order the inliner visits them (an inlined body is
  visited right after its call). -/
  visits : Nat := 0
  /-- The certificate for the translation validator (SPEC-v3 §6.12): for each inlined call,
  its visit index, the base its callee's locals were renamed by, and the first trap site
  of the cloned sites. -/
  log : Array (Nat × Nat × Nat) := #[]
  /-- The functions whose bodies were copied. -/
  copied : List String := []

/-- What the inliners look up in a module, computed once for all its functions: they ask for a
callee at every call, and `Module.findFunc?` walks the function list. -/
structure FuncIx where
  fns : Std.HashMap String Func := {}
  /-- The `Mmio.withWindow` instances: `inlineBody` leaves their callers alone. -/
  mmio : List String := []

def FuncIx.of (m : Module) : FuncIx where
  fns := m.funcs.foldl (fun h f => h.insertIfNew f.name f) {}
  mmio := m.funcs.filterMap fun g => if g.name.startsWith "Mmio$withWindow" then some g.name else none

def FuncIx.find? (ix : FuncIx) (n : String) : Option Func := ix.fns.get? n

/-- Give the trap sites of an inlined copy of `callee`'s body new sites, each recording the
callee in its inlining chain. -/
def cloneSites (callee : String) (xs : List Inst) : StateM InlineState (List Inst) := do
  let ids := (siteIds xs).eraseDups
  if ids.isEmpty then return xs
  let st ← get
  let base := st.sites.size
  let fresh := ids.map fun k =>
    let s := st.sites[k]?.getD {}
    { s with inlinedAt := s.inlinedAt ++ [callee] }
  set { st with sites := st.sites ++ fresh.toArray }
  let tbl : Std.HashMap Nat Nat := (ids.zipIdx).foldl (fun m (k, j) => m.insert k (base + j)) {}
  return mapSites (fun k => tbl.getD k k) xs

/-- Replace every `alloca` of an inlined body by a `memset` of the same bytes and collect the
allocations, which move to the caller's prologue. An `alloca` is zero-filled where it
executes; the hoisted buffer is zeroed at the same point, so the meaning is unchanged and
stack use stays static even when the call site is in a loop. -/
partial def hoistAllocas (xs : List Inst) : List Inst × List Inst :=
  xs.foldl (fun (out, hs) i => match i with
    | .alloca d size al =>
      (out ++ (if size > 0 then [Inst.memset { base := .local d } 0 size] else []),
       hs ++ [.alloca d size al])
    | .block l b => let (b', h) := hoistAllocas b; (out ++ [.block l b'], hs ++ h)
    | .loop l b => let (b', h) := hoistAllocas b; (out ++ [.loop l b'], hs ++ h)
    | .ite c t e =>
      let (t', h1) := hoistAllocas t
      let (e', h2) := hoistAllocas e
      (out ++ [.ite c t' e'], hs ++ h1 ++ h2)
    | .switch c w as d =>
      let (as', hs') := as.foldl (fun (acc, hs) (ks, b) =>
        let (b', h) := hoistAllocas b
        (acc ++ [(ks, b')], hs ++ h)) ([], hs)
      let (d', h) := hoistAllocas d
      (out ++ [.switch c w as' d'], hs' ++ h)
    | i => (out ++ [i], hs)) ([], [])

/-- The cost of `xs` after `inlineAlways` with the cap `cap` (`Options.inlineCap`): a call of
an `inline fun` counts as that function's body, itself counted so, unless that exceeds
`cap` (then it stays a call and counts 1). Counting stops once the total exceeds `cap`. -/
partial def inlinedCost (m : FuncIx) (cap : Nat) (depth : Nat) (xs : List Inst) : Nat :=
  xs.foldl (fun n i => if n > cap then n else n + match i with
    | .block _ b | .loop _ b => 1 + inlinedCost m cap depth b
    | .ite _ t e => 1 + inlinedCost m cap depth t + inlinedCost m cap depth e
    | .switch _ _ as d =>
      1 + as.foldl (fun n a => n + inlinedCost m cap depth a.2) 0 + inlinedCost m cap depth d
    | .call .direct _ name _ => match m.find? name with
      | some f =>
        if f.inline_ && f.hw.isNone && !f.noinline && depth > 0 then
          let c := inlinedCost m cap (depth - 1) f.body
          if c > cap then 1 else c
        else 1
      | none => 1
    | _ => 1) 0

/-- Replace every call of a function marked `inline_` by its body (SPEC-v1 §4.7, §6.4):
`inline fun`s and the checking wrappers of functions with `requires`. No size budget;
bodies with loops and stack slots included. It runs before interval and fact analysis, so
constant arguments and the caller's facts reach the body's checks, and a wrapper's
`requires` guards sit in the caller. Functions are total (no recursion), so this ends;
`depth` only bounds a malformed module. -/
partial def inlineAlways (m : FuncIx) (depth : Nat) (xs : List Inst) :
    StateM InlineState (List Inst) := do
  let mut out : Array Inst := #[]
  for i in xs do
    match i with
    | .call .direct ds name args =>
      let visit := (← get).visits
      modify fun s => { s with visits := s.visits + 1 }
      if let some f := m.find? name then
        let isVec (t : VTy) : Bool := t matches .vec ..
        let capped := match (← get).alwaysMax with
          | some cap => inlinedCost m cap depth f.body > cap &&
              !(f.paramTys.any isVec || f.results.any isVec)
          | none => false
        if f.inline_ && f.hw.isNone && !f.noinline && depth > 0 && !capped then
          let st : InlineState ← get
          let base := st.next
          let newLocals := f.locals.map fun l => { l with id := base + l.id }
          let locals := st.locals.map fun l =>
            if ds.contains l.id then { l with mutable := true } else l
          set ({ st with locals := locals ++ newLocals, next := base + f.nextLocalId } : InlineState)
          let exit := s!"inl_{base}_exit"
          let body := rename (base + ·) (fun l => s!"inl_{base}_{l}") f.body
          modify fun s => { s with log := s.log.push (visit, base, s.sites.size),
                                   copied := if s.copied.contains name then s.copied else name :: s.copied }
          let body ← cloneSites name body
          let (body, hs) := hoistAllocas (inlineReturns ds exit body)
          modify fun s => { s with hoisted := s.hoisted ++ hs }
          let init := (f.params.zip args).map fun (p, a) => Inst.mov (base + p) a
          let body ← inlineAlways m (depth - 1) body
          out := (out ++ init).push (.block exit body)
          continue
      out := out.push i
    | .block l b => out := out.push (.block l (← inlineAlways m depth b))
    | .loop l b => out := out.push (.loop l (← inlineAlways m depth b))
    | .ite c t e => out := out.push (.ite c (← inlineAlways m depth t) (← inlineAlways m depth e))
    -- arms in order, then the default: the order `Validate.replayA` visits them
    | .switch c w as d =>
      let as ← as.mapM fun (ks, b) => do pure (ks, ← inlineAlways m depth b)
      out := out.push (.switch c w as (← inlineAlways m depth d))
    | _ => out := out.push i
  return out.toList

/-- Does the code call one of `names`? -/
partial def callsAny (names : List String) : List Inst → Bool
  | [] => false
  | i :: is =>
    (match i with
      | .call .direct _ name _ => names.contains name
      | .block _ b | .loop _ b => callsAny names b
      | .ite _ t e => callsAny names t || callsAny names e
      | .switch _ _ as d => as.any (callsAny names ·.2) || callsAny names d
      | _ => false) || callsAny names is

partial def inlineBody (m : FuncIx) (depth : Nat) (xs : List Inst) :
    StateM InlineState (List Inst) := do
  let mut out : Array Inst := #[]
  for i in xs do
    match i with
    | .call .direct ds name args =>
      let visit := (← get).visits
      modify fun s => { s with visits := s.visits + 1 }
      let st : InlineState ← get
      if let some f := m.find? name then
        -- never an intrinsic (v1 §8.1): the C printer replaces its body by the instruction
        -- nor the task lock and dispatch (SPEC-v3 §10.9 C5): the C printer gives the lock the
        -- runtime mutex and hands the dispatch to the runtime
        -- nor an atomic operation (SPEC-v3 §10.12): the C printer makes it one atomic step
        let lockName := name == "clv$dispatch" || name.startsWith "clv$atomic$" ||
          name == "clv$locked$lock" || name == "clv$locked$unlock" ||
          ["lock", "unlock", "waitid", "waitptr", "sigid", "sigptr", "waitstatus", "iokey"].any (name == "clv$sched$" ++ ·)
        -- nor the slow path of a Buf write (`clv$buf$reserve`: copy a shared block or grow
        -- it, SPEC-v3 §2.3): Lower already inlines its fast case (a unique block that fits),
        -- so a copy of the rest at every write only grows the caller, which LLVM then
        -- declines to inline (SPEC-v3 §17.11)
        let coldName := name == "clv$buf$reserve"
        -- nor a callee that calls a function of `keep` (`Options.inlineKeep`): the copy
        -- would keep those calls (`inlineAlways` has run), where the callee's own body has
        -- them inlined
        let keepAll := st.keep ++ m.mmio
        let partial_ := !keepAll.isEmpty && callsAny keepAll f.body
        -- nor a `@musttail` function (SPEC-v3 §6.13): the handlers of a threaded interpreter
        -- are jump targets, and copying one into another (and its successors into it) only
        -- multiplies the code by the number of handlers per level; LLVM decides as it likes
        if depth > 0 && f.hw.isNone && !f.noinline && !f.cold && !f.musttail && !lockName && !coldName && !partial_ && cost f.body ≤ 180 &&
            cost f.body ≤ st.budget && f.paramTys.contains .ptr && !hasStackOrLoop f.body then
          let base := st.next
          let newLocals := f.locals.map fun l => { l with id := base + l.id }
          let locals := st.locals.map fun l =>
            if ds.contains l.id then { l with mutable := true } else l
          set ({ st with locals := locals ++ newLocals, next := base + f.nextLocalId,
                         budget := st.budget - cost f.body } : InlineState)
          let exit := s!"opt_inline_{base}_exit"
          let body := rename (base + ·) (fun l => s!"opt_inline_{base}_{l}") f.body
          modify fun s => { s with log := s.log.push (visit, base, s.sites.size),
                                   copied := if s.copied.contains name then s.copied else name :: s.copied }
          let body ← cloneSites name body
          let body := inlineReturns ds exit body
          let init := (f.params.zip args).map fun (p, a) => Inst.mov (base + p) a
          let body ← inlineBody m (depth - 1) body
          out := (out ++ init).push (.block exit body)
          continue
      out := out.push i
    | .block l b => out := out.push (.block l (← inlineBody m depth b))
    | .loop l b => out := out.push (.loop l (← inlineBody m depth b))
    | .ite c t e => out := out.push (.ite c (← inlineBody m depth t) (← inlineBody m depth e))
    -- arms in order, then the default: the order `Validate.replayA` visits them
    | .switch c w as d =>
      let as ← as.mapM fun (ks, b) => do pure (ks, ← inlineBody m depth b)
      out := out.push (.switch c w as (← inlineBody m depth d))
    | _ => out := out.push i
  return out.toList

/-! ## Scalar helper inlining (wasm)

The wasm backend emits each Flow function as a wasm function, and V8's own inliner runs out
of budget long before the Poseidon2 field helpers (`mulRaw`, `reduceRaw`, ...) are all
inlined. Native C leaves this to LLVM. For wasm, small helpers without pointer parameters,
stack memory or loops are therefore inlined here, callee first, as straight-line code: the
callee's single `ret` is its last top-level instruction, so the call becomes the callee's
renamed body followed by one `mov` per result. Each call result keeps its single static
write, so the folder can still forward it. -/

partial def retCount (xs : List Inst) : Nat := xs.foldl (fun n i => n + match i with
  | .ret _ => 1
  | .block _ b | .loop _ b => retCount b
  | .ite _ t e => retCount t + retCount e
  | .switch _ _ as d => as.foldl (fun n a => n + retCount a.2) 0 + retCount d
  | _ => 0) 0

/-- Does `xs` contain a ghost block (`ghost$`, emitted for `requires`/`invariant`)? -/
partial def hasGhost (xs : List Inst) : Bool := xs.any fun i => match i with
  | .block l b => isGhost l || hasGhost b
  | .loop _ b => hasGhost b
  | .ite _ t e => hasGhost t || hasGhost e
  | .switch _ _ as d => as.any (hasGhost ·.2) || hasGhost d
  | _ => false

/-- Body and returned operands of an inlinable scalar helper. -/
def scalarHelper? (f : Func) (limit : Nat) : Option (List Inst × List Operand) := do
  guard (!f.cold && !f.sret && !f.paramTys.contains .ptr && !hasStackOrLoop f.body && !hasGhost f.body &&
    cost f.body ≤ limit && retCount f.body == 1)
  let .ret vs ← f.body.getLast? | none
  return (f.body.dropLast, vs)

/-- Inline the scalar helpers found by `look` into `xs`, one level: `look` returns callees
that were already flattened themselves, so inlined bodies are not revisited. -/
partial def inlineScalarBody (look : String → Option Func) (limit : Nat) (xs : List Inst) :
    StateM InlineState (List Inst) := do
  let mut out : Array Inst := #[]
  for i in xs do
    match i with
    | .call .direct ds name args =>
      let st : InlineState ← get
      if let some f := look name then
        if let some (body, vs) := scalarHelper? f limit then
          if cost body ≤ st.budget && vs.length == ds.length then
            let base := st.next
            let newLocals := f.locals.map fun l => { l with id := base + l.id }
            set ({ st with locals := st.locals ++ newLocals, next := base + f.nextLocalId,
                           budget := st.budget - cost body } : InlineState)
            let body := rename (base + ·) (fun l => s!"opt_scalar_{base}_{l}") body
            let body ← cloneSites name body
            let shift : Operand → Operand := fun | .local n => .local (base + n) | o => o
            let init := (f.params.zip args).map fun (p, a) => Inst.mov (base + p) a
            let fin := (ds.zip vs).map fun (d, v) => Inst.mov d (shift v)
            out := out ++ init ++ body ++ fin
            continue
      out := out.push i
    | .block l b => out := out.push (.block l (← inlineScalarBody look limit b))
    | .loop l b => out := out.push (.loop l (← inlineScalarBody look limit b))
    | .ite c t e =>
      out := out.push (.ite c (← inlineScalarBody look limit t) (← inlineScalarBody look limit e))
    | .switch c w as d =>
      let as ← as.mapM fun (ks, b) => do pure (ks, ← inlineScalarBody look limit b)
      out := out.push (.switch c w as (← inlineScalarBody look limit d))
    | _ => out := out.push i
  return out.toList

partial def directCallees (xs : List Inst) : List String := xs.flatMap fun
  | .call .direct _ n _ => [n]
  | .block _ b | .loop _ b => directCallees b
  | .ite _ t e => directCallees t ++ directCallees e
  | .switch _ _ as d => as.flatMap (directCallees ·.2) ++ directCallees d
  | _ => []

/-- Callee size limit, in Flow instructions after the callee's own flattening. A helper
larger than this stays a call (e.g. Poseidon2's `exp7Raw`, four inlined multiplies). -/
def scalarLimit : Nat := 48

/-- Flatten `name` callee first (memoized in the state). Recursive cycles are cut: a
function under construction is never inlined into itself or its callees. -/
partial def flattenFunc (m : FuncIx) (visiting : List String) (name : String) :
    StateM (Std.HashMap String Func × Array Site) Unit := do
  if (← get).1.contains name || visiting.contains name then return
  let some f := m.find? name | return
  for c in (directCallees f.body).eraseDups do flattenFunc m (name :: visiting) c
  let (done, sites) ← get
  let (body, st) := (inlineScalarBody done.get? scalarLimit f.body).run
    { locals := f.locals, next := f.nextLocalId, budget := 2000, sites }
  set (done.insert name { f with body, locals := st.locals }, st.sites)

def inlineScalars (m : Module) : Module :=
  let ix := FuncIx.of m
  let (done, sites) := ((m.funcs.forM fun f => flattenFunc ix [] f.name).run ({}, m.sites)).2
  { m with funcs := m.funcs.map (fun f => (done.get? f.name).getD f), sites }

structure Range where
  lo : Nat := 0
  hi : Nat
  deriving Repr, BEq

def full (w : W) : Range := ⟨0, w.mask⟩
def exact (n : Nat) : Range := ⟨n, n⟩

structure Facts where
  values : Std.HashMap LocalId Operand := {}
  ranges : Std.HashMap LocalId Range := {}
  comparisons : Std.HashMap LocalId (BinOp × W × Operand × Operand) := {}
  /-- `d ↦ c` for an immutable `d := zext_{1→w} c` with an immutable or constant `c`. -/
  bools : Std.HashMap LocalId Operand := {}
  /-- Rewrite `zext(c) * y` to a select (wasm; C leaves this to LLVM). -/
  boolSelect : Bool := false
  /-- Decide comparisons from the fact set (off under `--opt-off facts`, SPEC-v2 §7.2). -/
  useFacts : Bool := true
  /-- The fact set (SPEC-v1 §6.5, `Flow/Facts.lean`). -/
  fs : FactSet := {}
  /-- `d ↦ (op, a, b)` for every comparison `d := op a b` whose operands still hold the
  values compared (removed when one of them is written). -/
  cmps : Std.HashMap LocalId (BinOp × Operand × Operand) := {}
  /-- Why a comparison result was folded to a constant: `range` or the origins of facts. -/
  why : Std.HashMap LocalId String := {}
  /-- Trap sites removed so far in this function (`Elision.func` is filled in later). -/
  log : Array (TrapReason × String) := #[]
  /-- Trap sites whose guard folded to "always traps": the check fails whenever execution
  reaches it (reported as a warning, SPEC-v1 §12.1). -/
  always : Array Nat := #[]
  /-- Inside an arm of an `ite` whose condition is not a constant: a failing check here is
  not reported (`always`), since the arm may be dead in a way the folder cannot see (the
  short-circuit `i < 5 && t[i]` of an expanded loop). -/
  inArm : Bool := false

def resolve (s : Facts) (o : Operand) : Operand := match o with
  | .local id => (s.values.get? id).getD o
  | _ => o

def range (s : Facts) (w : W) (o : Operand) : Range := match resolve s o with
  | .imm _ n => exact n
  | .local id => (s.ranges.get? id).getD (full w)

def forget (s : Facts) (ids : List LocalId) : Facts :=
  if ids.isEmpty then s else
  let s := ids.foldl (fun s id => { s with
    values := s.values.erase id, ranges := s.ranges.erase id,
    comparisons := s.comparisons.erase id, bools := s.bools.erase id,
    cmps := s.cmps.erase id, why := s.why.erase id }) s
  -- a written local invalidates the facts and the remembered comparisons that name it
  let hit (o : Operand) : Bool := match o with
    | .local id => ids.contains id
    | _ => false
  let stale := s.cmps.fold (fun acc d (_, a, b) => if hit a || hit b then d :: acc else acc) []
  { s with fs := s.fs.kill ids, cmps := stale.foldl (fun m d => m.erase d) s.cmps }

/-- Add the fact "condition `c` is `truth`", when `c` is a remembered comparison. -/
def addFact (s : Facts) (c : Operand) (truth : Bool) (origin : String) : Facts :=
  match c with
  | .local id =>
    match s.cmps.get? id with
    | some (op, a, b) => { s with fs := s.fs.add op a b truth origin }
    | none => s
  | _ => s

/-- The comparison with its operands swapped: `n op x ↔ x (swapCmp op) n`. -/
def swapCmp : BinOp → Option BinOp
  | .ult => some .ugt | .ugt => some .ult | .ule => some .uge | .uge => some .ule
  | .eq => some .eq | .ne => some .ne
  | _ => none

/-- Refine the interval of `x` from a comparison `x op n` (or `n op x`) with a constant that
is known to be `truth`. A later assignment must not make an earlier comparison describe a
new value: `comparisons` holds comparisons of immutable operands only, and `cmps` holds a
comparison of a mutable local (a loop counter) only until that local is written (`forget`),
which also drops the refined interval. Intervals are never refined on memory. -/
def refine (s : Facts) (c : Operand) (truth : Bool) : Facts := Id.run do
  let .local id := c | return s
  let cmp : Option (BinOp × W × LocalId × Nat) := match s.comparisons.get? id with
    | some (k, w, .local x, .imm _ n) => some (k, w, x, n)
    | some (k, w, .imm _ n, .local x) => (swapCmp k).map fun k' => (k', w, x, n)
    | some _ => none
    | none => match s.cmps.get? id with
      | some (k, .local x, .imm w n) => some (k, w, x, n)
      | some (k, .imm w n, .local x) => (swapCmp k).map fun k' => (k', w, x, n)
      | _ => none
  let some (k, w, x, n) := cmp | return s
  let r := range s w (.local x)
  let r' := match k, truth with
    | .ult, true | .uge, false => if n == 0 then r else ⟨r.lo, min r.hi (n - 1)⟩
    | .ule, true | .ugt, false => ⟨r.lo, min r.hi n⟩
    | .ugt, true | .ule, false => ⟨max r.lo (n + 1), r.hi⟩
    | .uge, true | .ult, false => ⟨max r.lo n, r.hi⟩
    | .eq, true | .ne, false => ⟨max r.lo n, min r.hi n⟩
    | .ne, true | .eq, false => if n == 0 then ⟨max r.lo 1, r.hi⟩ else r
    | _, _ => r
  if r'.lo ≤ r'.hi then return { s with ranges := s.ranges.insert x r' }
  return s

def resultRange (op : BinOp) (w : W) (a b : Range) : Range :=
  let truth (yes no : Bool) : Range := if yes then exact 1 else if no then exact 0 else ⟨0, 1⟩
  match op with
  | .add => if a.hi + b.hi ≤ w.mask then ⟨a.lo + b.lo, a.hi + b.hi⟩ else full w
  | .sub => if b.hi ≤ a.lo then ⟨a.lo - b.hi, a.hi - b.lo⟩ else full w
  | .mul => if a.hi * b.hi ≤ w.mask then ⟨a.lo * b.lo, a.hi * b.hi⟩ else full w
  | .mulhiU => ⟨a.lo * b.lo / w.modulus, a.hi * b.hi / w.modulus⟩
  | .and => ⟨0, min a.hi b.hi⟩
  | .lshr => ⟨a.lo >>> b.hi, a.hi >>> b.lo⟩
  | .shl => if b.hi < w.bits && a.hi <<< b.hi ≤ w.mask then
      ⟨a.lo <<< b.lo, a.hi <<< b.hi⟩ else full w
  | .udiv => if b.lo > 0 then ⟨a.lo / b.hi, a.hi / b.lo⟩ else full w
  | .urem => if b.lo > 0 then ⟨0, min a.hi (b.hi - 1)⟩ else full w
  | .ult => truth (a.hi < b.lo) (a.lo ≥ b.hi)
  | .ule => truth (a.hi ≤ b.lo) (a.lo > b.hi)
  | .ugt => truth (a.lo > b.hi) (a.hi ≤ b.lo)
  | .uge => truth (a.lo ≥ b.hi) (a.hi < b.lo)
  | .eq => truth (a.lo == a.hi && b.lo == b.hi && a.lo == b.lo)
      (a.hi < b.lo || b.hi < a.lo)
  | .ne => truth (a.hi < b.lo || b.hi < a.lo)
      (a.lo == a.hi && b.lo == b.hi && a.lo == b.lo)
  | _ => full w

def foldAddr (s : Facts) (a : Addr) : Addr :=
  let a := mapAddr (resolve s) a
  match a.index with
  | some (.imm _ n) => { a with index := none, offset := a.offset + n * a.scale }
  | _ => a

/-- The locals of a function by id, for the folder's per-instruction lookups (a `Func`
keeps its locals in a list; searching it at every instruction made folding quadratic in
the function's size). -/
structure LocalIx where
  map : Std.HashMap LocalId Local

def LocalIx.of (f : Func) : LocalIx :=
  ⟨f.locals.foldl (fun m l => if m.contains l.id then m else m.insert l.id l) {}⟩

def LocalIx.findLocal? (f : LocalIx) (id : LocalId) : Option Local := f.map.get? id

def known (f : LocalIx) (s : Facts) (d : LocalId) (v : Operand) (r : Option Range := none) : Facts := Id.run do
  let mut s := forget s [d]
  let stable : Bool := match v with
    | .imm .. => true
    | .local id => !(f.findLocal? id).any (·.mutable)
  if stable then s := { s with values := s.values.insert d v }
  if let some r := r then s := { s with ranges := s.ranges.insert d r }
  return s

partial def foldBody (f : LocalIx) (xs : List Inst) : StateM Facts (List Inst) := do
  let mut out : Array Inst := #[]
  for i in xs do
    let s ← get
    let op := resolve s
    let ad := foldAddr s
    let mut emitted := [i]
    match i with
    | .bin d k w a b =>
      let a := op a
      let b := op b
      let r := resultRange k w (range s w a) (range s w b)
      let rw := if k.isComparison then
          match (f.findLocal? d).map (·.ty) with
          | some (.bv dw) => dw
          | _ => W.w1
        else w
      -- both operands the same local: `x != x` is false, `x - x` is 0 (and so on), whatever
      -- `x` holds (the C printer would otherwise emit a self-comparison clang warns about)
      let same : Option Nat := match a, b with
        | .local x, .local y =>
          if x != y then none else match k with
            | .eq | .ule | .uge | .sle | .sge => some 1
            | .ne | .ult | .ugt | .slt | .sgt | .sub | .xor => some 0
            | _ => none
        | _, _ => none
      let v := match a, b, same with
        | .imm _ x, .imm _ y, _ => some (Operand.imm rw (Interp.binNat k w x y))
        | _, _, some n => some (.imm rw n)
        | _, _, none => if r.lo == r.hi then some (.imm rw r.lo) else none
      -- a comparison the intervals do not settle may follow from the fact set (§6.5)
      let byFact := if s.useFacts && k.isComparison then s.fs.decide k a b else none
      let v := match v, byFact with
        | some v, _ => some v
        | none, some (t, _) => some (Operand.imm rw (if t then 1 else 0))
        | none, none => none
      let just := match byFact with
        | some (_, o) => o
        | none => "range"
      -- `zext(c) * y` is `c ? y : 0`: a branch-free select instead of a multiply on the
      -- carry fixups of field arithmetic (`(s < a).toU64() *% EPSILON`).
      let boolOf : Operand → Option Operand := fun
        | .local x => s.bools.get? x
        | _ => none
      let sel := if !s.boolSelect || k != .mul || v.isSome then none else
        match boolOf a, boolOf b with
        | some c, _ => some (c, b)
        | none, some c => some (c, a)
        | none, none => none
      if let some (c, y) := sel then
        emitted := [.select d (.bv w) c y (.imm w 0)]
        set { (forget s [d]) with ranges := s.ranges.insert d ⟨0, (range s w y).hi⟩ }
      else if let some v := v then
        emitted := [.mov d v]
        set (known f s d v (some (match v with | .imm _ n => exact n | _ => r)))
        if k.isComparison then modify fun s => { s with why := s.why.insert d just }
      else
        emitted := [.bin d k w a b]
        set { (forget s [d]) with ranges := s.ranges.insert d r }
        let stable : Operand → Bool := fun
          | .imm .. => true
          | .local id => !(f.findLocal? id).any (·.mutable)
        if k.isComparison && stable a && stable b then
          modify fun s => { s with comparisons := s.comparisons.insert d (k, w, a, b) }
        if k.isComparison && a != .local d && b != .local d then
          modify fun s => { s with cmps := s.cmps.insert d (k, a, b) }
    | .mov d a =>
      let a := op a
      let r := match (f.findLocal? d).map (·.ty) with
        | some (.bv w) => some (range s w a)
        | _ => none
      emitted := [.mov d a]
      set (known f s d a r)
      -- what is known about the source now also holds of the copy
      modify fun s => { s with fs := s.fs.copy a (.local d) }
    | .zext d fw tw a | .trunc d fw tw a =>
      let a := op a
      let r := range s fw a
      let r := if r.hi ≤ tw.mask then r else full tw
      let v := if r.lo == r.hi then some (Operand.imm tw r.lo) else none
      if let some v := v then
        emitted := [.mov d v]
        set (known f s d v (some r))
      else
        emitted := [match i with | .zext .. => .zext d fw tw a | _ => .trunc d fw tw a]
        set { (forget s [d]) with ranges := s.ranges.insert d r }
        let stable : Operand → Bool := fun
          | .imm .. => true
          | .local id => !(f.findLocal? id).any (·.mutable)
        if fw == .w1 && (i matches .zext ..) && stable a && stable (.local d) then
          modify fun s => { s with bools := s.bools.insert d a }
    | .sext d fw tw a =>
      let a := op a
      match a with
      | .imm _ n =>
        let v := Operand.imm tw (Interp.sextNat fw tw n)
        emitted := [.mov d v]
        set (known f s d v (some (exact (Interp.sextNat fw tw n))))
      | _ => emitted := [.sext d fw tw a]; set (forget s [d])
    | .not d w a =>
      let a := op a
      match a with
      | .imm _ n =>
        let v := Operand.imm w (Interp.notNat w n)
        emitted := [.mov d v]
        set (known f s d v (some (exact (Interp.notNat w n))))
      | _ => emitted := [.not d w a]; set (forget s [d])
    | .addr d a =>
      let a := ad a
      if a.index.isNone && a.offset == 0 then
        emitted := [.mov d a.base]
        set (known f s d a.base)
      else emitted := [.addr d a]; set (forget s [d])
    | .load d w a => emitted := [.load d w (ad a)]; set (forget s [d])
    | .store w a v => emitted := [.store w (ad a) (op v)]
    | .memcpy a b n => emitted := [.memcpy (ad a) (ad b) n]
    | .memset a b n => emitted := [.memset (ad a) b n]
    | .prim ds p args =>
      let args := args.map op
      -- constant arguments: fold through the reference semantics (`Prim.eval`)
      let consts := args.filterMap fun | .imm w n => some (PVal.bv w n) | _ => none
      let folded : Option (List Operand) :=
        if consts.length != args.length || !Interp.foldsPrim p consts then none else
        let rs := p.eval consts
        if rs.length != ds.length then none else
        rs.mapM fun | .bv w n => some (Operand.imm w n) | .vec .. => none
      match folded with
      | some vs =>
        emitted := (ds.zip vs).map fun (d, v) => Inst.mov d v
        set ((ds.zip vs).foldl (fun s (d, v) =>
          known f s d v (some (match v with | .imm _ n => exact n | _ => ⟨0, 0⟩))) s)
      | none =>
        emitted := [.prim ds p args]
        -- the bounds the primitive's semantics put on its results (`Prim.resultMax`)
        set (ds.zipIdx.foldl (fun s (d, k) => match p.resultMax k with
          | some m => { s with ranges := s.ranges.insert d ⟨0, m⟩ }
          | none => s) (forget s ds))
    | .vload d l n a => emitted := [.vload d l n (ad a)]; set (forget s [d])
    | .vstore l n a v => emitted := [.vstore l n (ad a) (op v)]
    | .assume c o =>
      match op c with
      | .imm _ n => emitted := if n == 0 then [i] else []
      | c =>
        emitted := [.assume c o]
        -- the condition holds from here to the end of this sequence
        set (addFact (refine s c true) c true o)
    | .par g c n => emitted := [.par g (op c) (op n)]
    | .copyBytes a b n => emitted := [.copyBytes (ad a) (ad b) (op n)]
    | .fillBytes a b n => emitted := [.fillBytes (ad a) (op b) (op n)]
    | .halloc d n a => emitted := [.halloc d (op n) a]; set (forget s [d])
    | .hfree p => emitted := [.hfree (op p)]
    | .hrealloc d p n => emitted := [.hrealloc d (p.map op) (op n)]; set (forget s [d])
    | .arenaEnter d => set (forget s [d])
    | .arenaExit a => emitted := [.arenaExit (op a)]
    | .select d ty c a b =>
      let c := op c
      if let .imm _ n := c then
        let v := op (if n == 0 then b else a)
        emitted := [.mov d v]; set (known f s d v)
      else emitted := [.select d ty c (op a) (op b)]; set (forget s [d])
    | .call k ds name args =>
      emitted := [.call k ds name (args.map op)]
      set (forget s ds)
    | .ite c0 t e =>
      let c := op c0
      if let .imm _ n := c then
        -- a guard whose condition is known false is a removed check: log it (§6.4, §12)
        if n == 0 then
          if let ([.trap r _], []) := (t, e) then
            let just := match c0 with
              | .local id => (s.why.get? id).getD "range"
              | _ => "range"
            set { s with log := s.log.push (r, just) }
        else if let ([.trap _ k], []) := (t, e) then
          unless s.inArm do set { s with always := s.always.push k }
        emitted ← foldBody f (if n == 0 then e else t)
      else
        let (t', st) := (foldBody f t).run
          (addFact (refine { s with inArm := true } c true) c true "branch")
        let (e', se) := (foldBody f e).run
          (addFact (refine { s with log := st.log, always := st.always, inArm := true } c false)
            c false "branch")
        emitted := [.ite c t' e']
        let s' := { (forget s (writes t ++ writes e)) with log := se.log, always := se.always }
        -- §6.5: what was added inside an arm is dropped, except that when one arm ends in
        -- `trap` or `ret` on every path the facts at the end of the other arm survive
        -- (the guard `if (!c) trap` leaves `c`)
        if endsInTrapOrRet t' then
          set { (refine s' c false) with fs := se.fs }
        else if endsInTrapOrRet e' then
          set { (refine s' c true) with fs := (st.fs.kill (writes e)) }
        else set s'
    | .switch c0 w as d =>
      let c := op c0
      if let .imm _ n := c then
        emitted ← foldBody f (Inst.pick n as d)
      else
        -- each arm from the facts here (what an arm adds is dropped at the join)
        let mut log := s.log
        let mut always := s.always
        let mut as' : Array (List Nat × List Inst) := #[]
        for (ks, b) in as do
          -- the arm knows its scrutinee is between its least and greatest key, as an `ite`
          -- arm knows `x == k` (`refine`): an interval, not a value the validator would have
          -- to substitute into addresses
          let sa : Facts := match c, ks.min?, ks.max? with
            | .local x, some lo, some hi =>
              let r := range s w c
              let r' : Range := ⟨max r.lo lo, min r.hi hi⟩
              if r'.lo ≤ r'.hi then { s with ranges := s.ranges.insert x r' } else s
            | _, _, _ => s
          let (b', sb) := (foldBody f b).run { sa with log, always, inArm := true }
          log := sb.log; always := sb.always
          as' := as'.push (ks, b')
        -- the default knows its scrutinee is none of the keys: the interval shrinks past
        -- the keys at either end
        let sd0 : Facts := match c with
          | .local x =>
            let r := range s w c
            match switchDefaultRange (as.flatMap (·.1)) r.lo r.hi with
            | some (lo, hi) => { s with ranges := s.ranges.insert x ⟨lo, hi⟩ }
            | none => s
          | _ => s
        let (d', sd) := (foldBody f d).run { sd0 with log, always, inArm := true }
        emitted := [.switch c w as'.toList d']
        set { (forget s (writes [i])) with log := sd.log, always := sd.always }
    | .loop l b =>
      -- before the test: every fact naming a slot assigned in the body is killed
      let s := forget s (writes b)
      let (b', sb) := (foldBody f b).run s
      emitted := [.loop l b']
      set { s with log := sb.log, always := sb.always }
    | .block l b =>
      -- Branches can skip writes, so facts from the lexical tail do not escape a block.
      let (b', sb) := (foldBody f b).run s
      emitted := [.block l b']
      set { (forget s (writes b)) with log := sb.log, always := sb.always }
    | .brIf c l =>
      match op c with
      | .imm _ 0 => emitted := []
      | .imm _ _ => emitted := [.br l]
      | c =>
        emitted := [.brIf c l]
        -- falling through means the condition was false (the test of a `for` loop); the
        -- counter's interval is refined too, so `for (i in 0 until n)` with a constant
        -- `n` that only appears after inlining still bounds `i`
        set (addFact (refine s c false) c false "loop")
    | .ret vs => emitted := [.ret (vs.map op)]
    | .alloca d .. | .dataAddr d .. => set (forget s [d])
    | _ => pure ()
    out := out ++ emitted
  return out.toList

def mentions (id : LocalId) (o : Operand) : Bool := o == .local id
def addrMentions (id : LocalId) (a : Addr) : Bool :=
  mentions id a.base || a.index.any (mentions id)

/-- The number of instructions, nested ones included. -/
partial def instCount (xs : List Inst) : Nat := xs.foldl (fun n i => n + 1 + match i with
  | .block _ b | .loop _ b => instCount b
  | .ite _ t e => instCount t + instCount e
  | .switch _ _ as d => as.foldl (fun n a => n + instCount a.2) 0 + instCount d
  | _ => 0) 0

partial def pruneBody (live : Std.HashSet LocalId) (xs : List Inst) : List Inst :=
  xs.filterMap fun i => match i with
  | .bin d .. | .not d .. | .zext d .. | .trunc d .. | .sext d .. | .mov d ..
  | .select d .. | .addr d .. | .dataAddr d .. =>
    if live.contains d then some i else none
  -- primitives are pure and total
  | .prim ds .. => if ds.any live.contains then some i else none
  | .block l b => some (.block l (pruneBody live b))
  | .loop l b => some (.loop l (pruneBody live b))
  | .ite c t e => some (.ite c (pruneBody live t) (pruneBody live e))
  | .switch c w as d =>
    some (.switch c w (as.map fun (ks, b) => (ks, pruneBody live b)) (pruneBody live d))
  | _ => some i

/-- Remove dead scalar definitions, including pointer snapshots left by inlining. -/
def prune (f : Func) : Func := Id.run do
  let mut body := f.body
  let mut size := instCount body
  for _ in [:8] do
    let live := (reads body).foldl (fun s id => s.insert id) ({} : Std.HashSet LocalId)
    body := pruneBody live body
    -- a pass that removed nothing leaves the same live set: the next ones would too
    let size' := instCount body
    if size' == size then break
    size := size'
  return { f with body }

/-- The uses of the candidate stack buffers (prologue `alloca`s of at most 256 bytes), all
in one walk: for each buffer its fixed-offset scalar loads and stores (`out`, in program
order, reversed within each sequence), and the buffers some other use rules out (`bad`):
an address with an index, a misaligned or out-of-range offset, a pointer stored or loaded,
the buffer's address used as a value, a partial `memset`. (Checking one buffer at a time
walked the whole function once per buffer.) -/
structure AccSt where
  out : Std.HashMap LocalId (List (Nat × W)) := {}
  bad : Std.HashSet LocalId := {}

partial def accessesAll (isPtr : Operand → Bool) (size : Std.HashMap LocalId Nat)
    (xs : List Inst) : StateM AccSt Unit := do
  let cand (o : Operand) : Option LocalId := match o with
    | .local x => if size.contains x then some x else none
    | _ => none
  let bad (o : Operand) : StateM AccSt Unit := do
    if let some c := cand o then modify fun s => { s with bad := s.bad.insert c }
  let badAddr (a : Addr) : StateM AccSt Unit := do
    bad a.base
    if let some x := a.index then bad x
  for i in xs do
    match i with
    | .load _ w a | .store w a _ =>
      -- the buffers the address names: its base and its index
      for o in addrReads a do
        let some c := cand o | continue
        let ptr := match i with
          | .load d _ _ => isPtr (.local d)
          | .store _ _ v => isPtr v
          | _ => false
        if ptr || !(a.base == .local c && a.index.isNone &&
            a.offset % w.bytes == 0 && a.offset + w.bytes ≤ size.getD c 0) then
          modify fun s => { s with bad := s.bad.insert c }
        else modify fun s => { s with out := s.out.insert c ((a.offset, w) :: s.out.getD c []) }
      if let .store _ _ v := i then bad v
    | .block _ b | .loop _ b => nest b
    | .ite c t e =>
      bad c
      nest t
      nest e
    | .switch c _ as d =>
      bad c
      for (_, b) in as do nest b
      nest d
    | .bin _ _ _ a b => bad a; bad b
    | .not _ _ a | .zext _ _ _ a | .trunc _ _ _ a | .sext _ _ _ a | .mov _ a => bad a
    | .memset a b n =>
      for o in addrReads a do
        let some c := cand o | continue
        unless a.base == .local c && a.index.isNone && a.offset == 0 && b == 0 &&
            n == size.getD c 0 do
          modify fun s => { s with bad := s.bad.insert c }
    | .addr _ a | .vload _ _ _ a => badAddr a
    | .vstore _ _ a v => badAddr a; bad v
    | .memcpy a b _ => badAddr a; badAddr b
    | .copyBytes a b n => badAddr a; badAddr b; bad n
    | .fillBytes a b n => badAddr a; bad b; bad n
    | .halloc _ n _ => bad n
    | .hfree p | .arenaExit p => bad p
    | .hrealloc _ p n => bad n; if let some p := p then bad p
    | .par _ c n => bad c; bad n
    | .assume c _ => bad c
    | .call _ _ _ vs | .ret vs | .prim _ _ vs => for v in vs do bad v
    | .select _ _ c a b => bad c; bad a; bad b
    | .brIf c _ => bad c
    | _ => pure ()
where
  /-- A nested sequence's accesses go after the ones before it. -/
  nest (b : List Inst) : StateM AccSt Unit := do
    let before := (← get).out
    modify fun s => { s with out := {} }
    accessesAll isPtr size b
    let inner := (← get).out
    modify fun s => { s with out := inner.fold (fun m c l => m.insert c (m.getD c [] ++ l)) before }

/-- Replace the loads and stores of each promoted buffer by its scalar slots, and its
`alloca` and whole-buffer `memset` by zeroing them. -/
partial def promoteAll (slots : Std.HashMap LocalId (List (Nat × W × LocalId)))
    (xs : List Inst) : List Inst := xs.flatMap fun i => match i with
  | .alloca d .. => match slots.get? d with
    | some ss => ss.map (fun (_, w, s) => Inst.mov s (.imm w 0))
    | none => [i]
  | .memset a .. => match a.base with
    | .local c => match slots.get? c with
      | some ss => ss.map (fun (_, w, s) => Inst.mov s (.imm w 0))
      | none => [i]
    | _ => [i]
  | .load d w a => match a.base with
    | .local c => match slots.get? c with
      | some ss => match ss.find? (fun (o, v, _) => o == a.offset && v == w) with
        | some (_, _, s) => [.mov d (.local s)]
        | none => [i]
      | none => [i]
    | _ => [i]
  | .store w a v => match a.base with
    | .local c => match slots.get? c with
      | some ss => match ss.find? (fun (o, t, _) => o == a.offset && t == w) with
        | some (_, _, s) => [.mov s v]
        | none => [i]
      | none => [i]
    | _ => [i]
  | .block l b => [.block l (promoteAll slots b)]
  | .loop l b => [.loop l (promoteAll slots b)]
  | .ite c t e => [.ite c (promoteAll slots t) (promoteAll slots e)]
  | .switch c w as d =>
    [.switch c w (as.map fun (ks, b) => (ks, promoteAll slots b)) (promoteAll slots d)]
  | _ => [i]

/-- `promote`, with its certificate for the translation validator (`Validate.Hints.cert`):
each new scalar local with the buffer, offset and width it stands for. -/
def promoteCert (f : Func) : Func × List (LocalId × LocalId × Nat × W) := Id.run do
  -- Lower puts stack allocations in the prologue. Do not promote nested allocations.
  let cands : List (LocalId × Nat) := f.body.filterMap fun
    | .alloca id size _ => if size == 0 || size > 256 then none else some (id, size)
    | _ => none
  if cands.isEmpty then return (f, [])
  let size : Std.HashMap LocalId Nat := cands.foldl (fun m (id, n) =>
    if m.contains id then m else m.insert id n) {}
  -- a local's first declaration decides its type (as for `findLocal?`)
  let ptrs := f.locals.foldl (fun (s, seen) (l : Local) =>
    if seen.contains l.id then (s, seen)
    else ((if l.ty == .ptr then s.insert l.id else s), seen.insert l.id))
    (({} : Std.HashSet LocalId), ({} : Std.HashSet LocalId)) |>.1
  let isPtr : Operand → Bool := fun
    | .local x => ptrs.contains x
    | _ => false
  let ((), acc) := (accessesAll isPtr size f.body).run {}
  let mut next := f.nextLocalId
  let mut locals := f.locals
  let mut slots : Std.HashMap LocalId (List (Nat × W × LocalId)) := {}
  for (id, _) in cands do
    if acc.bad.contains id || slots.contains id then continue
    -- (an unused buffer has no fields: its `alloca` just goes)
    let fields := (acc.out.getD id []).eraseDups
    -- Different widths or partially overlapping accesses must stay in memory.
    if fields.any (fun (a, w) => fields.any fun (b, v) =>
        (a != b || w != v) && a < b + v.bytes && b < a + w.bytes) then continue
    let ss := fields.zipIdx |>.map fun ((off, w), k) => (off, w, next + k)
    locals := locals ++ ss.map fun (off, w, id) =>
      ({ id, name := s!"scalar_{off}", ty := .bv w, mutable := true } : Local)
    next := next + ss.length
    slots := slots.insert id ss
  if slots.isEmpty then return (f, [])
  let cert := slots.toList.flatMap fun (buf, ss) => ss.map fun (off, w, x) => (x, buf, off, w)
  return ({ f with locals, body := promoteAll slots f.body }, cert)

def promote (f : Func) : Func := (promoteCert f).1

/-! ## Shadow scalars for the fields of stack records (SPEC-v3 §2.13, "Field shadows")

`promote` replaces a stack buffer whose address never leaves the function. A record that
is passed to a call (`d.growPush(x)`, a `&mut` argument, an aggregate result) stays in
memory, and every method inlined into the caller loads its fields again and stores them
back: C cannot keep them in registers across the stores into the heap block between them,
because a pointer loaded from memory might point into the record.

It cannot, when the record's address is never *kept*. Flow makes a pointer into a stack
buffer only from the `alloca` itself (`addr`, `mov`); there is no cast, so the only way one
reaches memory or outlives a call is an instruction that puts it there. A buffer qualifies
when every use of every pointer into it is

* the base of a memory access (the pointer is dereferenced, not copied),
* another pointer derived from it (`x := d`, `x := &d[..]`) that points into this buffer
  alone, or
* an argument of a direct call whose callee does not keep that parameter (`paramSets`:
  never stores it as a value, returns it, passes it to an `extern`, a `par` or a callee
  that keeps it, or uses it as anything but an address).

Then nothing but this function's own accesses and the calls it hands the address to can
read or write the buffer, and only for the duration of each such call. So each
fixed-offset scalar the function loads from it gets a *shadow*: a mutable local that is
either *valid* (it holds the cell's value) or *stale*. A load of the cell reads the
shadow, after a reload if it is stale; a store keeps the store and copies the value into
the shadow; whatever else may write the cell (a store at an unknown or overlapping offset,
a fill, a copy, a call given the address whose callee may write through that parameter)
makes the shadow stale. Memory stays as it was,
so callees see every store. Stores through other pointers and calls that are not given the
address change nothing: that is the rule above, not an assumption about the source
language. Where a stale path meets a valid one and a read follows, the stale path reloads
before it arrives (`shadowWalk`), so the common path keeps the field in a register; a
shadow nobody reads again is never reloaded (a loop that only calls with the record does
not load its fields each time round).

The translation validator checks each function (`Validate`: such a buffer is a region
that a call receiving it may rewrite), from the certificate this pass emits, the shadow of
each cell with its buffer, offset and width, as for `promote`. -/

/-- How an instruction uses an operand that may be a pointer. -/
inductive PUse where
  /-- The base of a memory access: dereferenced, not copied. `write`: the access writes. -/
  | base (write : Bool)
  /-- `d := x` or `d := &x[..]`: `d` points into the same object, `delta` bytes further
  when the distance is fixed. -/
  | derive (d : LocalId) (delta : Option Nat)
  /-- Argument `k` of a direct call of `callee`. -/
  | arg (callee : String) (k : Nat)
  /-- Anything else: the value leaves the pointers the pass follows. -/
  | other

/-- Every operand of `i` itself (not of nested instructions) with its use. -/
def ptrUses (i : Inst) : List (Operand × PUse) :=
  let o (xs : List Operand) : List (Operand × PUse) := xs.map (·, PUse.other)
  let ad (a : Addr) (write : Bool := false) : List (Operand × PUse) :=
    (a.base, PUse.base write) :: o a.index.toList
  match i with
  | .bin _ _ _ a b => o [a, b]
  | .not _ _ a | .zext _ _ _ a | .trunc _ _ _ a | .sext _ _ _ a => o [a]
  | .mov d a => [(a, .derive d (some 0))]
  | .select _ _ c a b => o [c, a, b]
  | .addr d a => (a.base, .derive d (if a.index.isNone then some a.offset else none)) :: o a.index.toList
  | .load _ _ a | .vload _ _ _ a => ad a
  | .memset a .. => ad a true
  | .store _ a v | .vstore _ _ a v => ad a true ++ o [v]
  | .memcpy a b _ => ad a true ++ ad b
  | .copyBytes a b n => ad a true ++ ad b ++ o [n]
  | .fillBytes a b n => ad a true ++ o [b, n]
  | .halloc _ n _ => o [n]
  | .hfree p | .arenaExit p => o [p]
  | .hrealloc _ p n => o (n :: p.toList)
  | .call .direct _ f vs => vs.zipIdx.map fun (v, k) => (v, .arg f k)
  | .call .extern _ _ vs | .ret vs | .prim _ _ vs => o vs
  | .par _ c n => o [c, n]
  | .ite c .. | .brIf c _ | .assume c _ | .switch c .. => o [c]
  | _ => []

/-- Every instruction of `xs`, nested ones included (a `block`, `loop` or `ite` before its
bodies). -/
partial def allInsts (xs : List Inst) (acc : Array Inst) : Array Inst :=
  xs.foldl (fun acc i =>
    let acc := acc.push i
    match i with
    | .block _ b | .loop _ b => allInsts b acc
    | .ite _ t e => allInsts e (allInsts t acc)
    | .switch _ _ as d => allInsts d (as.foldl (fun acc a => allInsts a.2 acc) acc)
    | _ => acc) acc

/-- A function whose Flow body is not what a backend runs (an intrinsic, the task lock and
dispatch, an atomic operation: the C printer substitutes the runtime's), so its body says
nothing about what it does with its arguments. -/
def opaqueBody (f : Func) : Bool :=
  f.hw.isSome || f.name == "clv$dispatch" || f.name.startsWith "clv$atomic$" ||
  f.name.startsWith "clv$locked$" || f.name.startsWith "clv$sched$"

/-- What one function does with its parameters: the ones an instruction of its own keeps
(bit `k` for parameter `k`), the ones it writes through, and the calls that receive a
pointer into one (the parameters it may point into, the callee, the argument position). -/
structure KeepInfo where
  direct : Nat := 0
  writes : Nat := 0
  calls  : List (Nat × String × Nat) := []

def keepInfo (f : Func) : KeepInfo := Id.run do
  if opaqueBody f then return { direct := (1 <<< f.params.length) - 1, writes := (1 <<< f.params.length) - 1 }
  let insts := allInsts f.body #[]
  -- the parameters each local may point into (through `mov`, `addr`)
  let mut taint : Std.HashMap LocalId Nat := {}
  for (p, k) in f.params.zipIdx do taint := taint.insert p (taint.getD p 0 ||| (1 <<< k))
  let maskOf (t : Std.HashMap LocalId Nat) (o : Operand) : Nat := match o with
    | .local x => t.getD x 0
    | _ => 0
  let mut changed := true
  while changed do
    changed := false
    for i in insts do
      for (o, u) in ptrUses i do
        if let .derive d _ := u then
          let old := taint.getD d 0
          let new := old ||| maskOf taint o
          if new != old then
            taint := taint.insert d new
            changed := true
  let mut info : KeepInfo := {}
  for i in insts do
    for (o, u) in ptrUses i do
      let m := maskOf taint o
      if m == 0 then continue
      match u with
      | .other => info := { info with direct := info.direct ||| m }
      | .arg g k => info := { info with calls := (m, g, k) :: info.calls }
      | .base true => info := { info with writes := info.writes ||| m }
      | _ => pure ()
  return info

/-- The least sets closed under the calls between the functions: an argument position the
callee has in its set puts the parameters that reach the argument into the caller's. A
callee outside the module has every position. -/
def closeParams (infos : List (String × KeepInfo)) (own : KeepInfo → Nat) : Std.HashMap String Nat := Id.run do
  let mut set : Std.HashMap String Nat := infos.foldl (fun h (n, i) => h.insert n (own i)) {}
  let mut changed := true
  while changed do
    changed := false
    for (n, i) in infos do
      let old := set.getD n 0
      let mut k := old
      for (mask, g, pos) in i.calls do
        let has := match set.get? g with
          | some km => km &&& (1 <<< pos) != 0
          | none => true
        if has then k := k ||| mask
      if k != old then
        set := set.insert n k
        changed := true
  return set

/-- What the functions of a module may do with their pointer parameters (bit `k`:
parameter `k`). `kept`: keep a pointer derived from it after the call returns. `written`:
write memory through a pointer derived from it (or keep it: then anything may write
later). A function whose parameter is in neither set leaves a buffer it is lent unchanged. -/
structure ParamSets where
  kept    : Std.HashMap String Nat := {}
  written : Std.HashMap String Nat := {}

def paramSets (m : Module) : ParamSets :=
  let infos := m.funcs.map fun f => (f.name, keepInfo f)
  { kept := closeParams infos (·.direct)
    written := closeParams infos fun i => i.direct ||| i.writes }

/-- For each function of `m`, the parameters whose pointer it may keep (bit `k`). -/
def keptParams (m : Module) : Std.HashMap String Nat := (paramSets m).kept

/-- One shadowed cell: `slot` holds the `w` at offset `off` of its buffer. -/
structure ShadowCell where
  off  : Nat
  w    : W
  ty   : VTy
  slot : LocalId

structure ShadowCx where
  /-- Each pointer into a qualifying buffer: the buffer and its fixed offset in it, if any. -/
  root  : Std.HashMap LocalId (LocalId × Option Nat)
  cells : Std.HashMap LocalId (List ShadowCell)
  tys   : LocalIx
  /-- The parameters each function may write through (`ParamSets.written`). -/
  written : Std.HashMap String Nat := {}

/-- The qualifying stack buffers of `f` (prologue `alloca`s of at most 256 bytes whose
address is never kept) with the pointers into each. -/
def shadowRoots (kept : Std.HashMap String Nat) (f : Func) :
    Std.HashMap LocalId Nat × Std.HashMap LocalId (LocalId × Option Nat) := Id.run do
  let insts := allInsts f.body #[]
  let ix := LocalIx.of f
  let isMut (d : LocalId) : Bool := (ix.findLocal? d).any (·.mutable)
  -- every write of each local: a derivation from another local, or something else
  let mut srcs : Std.HashMap LocalId (List (Option (LocalId × Option Nat))) := {}
  for i in insts do
    match i with
    | .block .. | .loop .. | .ite .. | .switch .. => pure ()
    | .mov d (.local y) => srcs := srcs.insert d (some (y, some 0) :: srcs.getD d [])
    | .addr d { base := .local y, index, offset, .. } =>
      srcs := srcs.insert d (some (y, if index.isNone then some offset else none) :: srcs.getD d [])
    | i => for d in writes [i] do srcs := srcs.insert d (none :: srcs.getD d [])
  let mut size : Std.HashMap LocalId Nat := {}
  let mut root : Std.HashMap LocalId (LocalId × Option Nat) := {}
  for i in f.body do
    if let .alloca d n _ := i then
      -- written by this `alloca` alone
      if n > 0 && n ≤ 256 && !isMut d && (srcs.getD d []).length == 1 then
        size := size.insert d n
        root := root.insert d (d, some 0)
  if size.isEmpty then return ({}, {})
  -- a local points into buffer `g` when every write of it derives a pointer into `g`
  let mut changed := true
  while changed do
    changed := false
    for (d, ss) in srcs.toList do
      if root.contains d then continue
      let rs := ss.map fun
        | some (y, delta) => (root.get? y).map fun (g, o) => (g, match o, delta with
          | some o, some k => some (o + k)
          | _, _ => none)
        | none => none
      match rs with
      | some (g, o) :: rest =>
        if rest.all fun | some (g', _) => g' == g | none => false then
          root := root.insert d (g, if rest.isEmpty then o else none)
          changed := true
      | _ => pure ()
  let mut bad : Std.HashSet LocalId := {}
  -- a local that only sometimes points into `g` is a pointer the pass cannot follow
  for (d, ss) in srcs.toList do
    if size.contains d then continue
    for s in ss do
      if let some (y, _) := s then
        if let some (g, _) := root.get? y then
          unless (root.get? d).any (·.1 == g) do bad := bad.insert g
  for i in insts do
    for (o, u) in ptrUses i do
      let .local x := o | continue
      let some (g, _) := root.get? x | continue
      let fine : Bool := match u with
        | .base _ => true
        | .derive d _ => (root.get? d).any (·.1 == g)
        | .arg callee k => match kept.get? callee with
          | some km => km &&& (1 <<< k) == 0
          | none => false
        | .other => false
      if !fine then bad := bad.insert g
  let okSize : Std.HashMap LocalId Nat :=
    size.fold (fun m g n => if bad.contains g then m else m.insert g n) {}
  let okRoot : Std.HashMap LocalId (LocalId × Option Nat) :=
    root.fold (fun m x (g, o) => if bad.contains g then m else m.insert x (g, o)) {}
  return (okSize, okRoot)

/-- What one instruction (not a nested one) does to the shadowed cells: the cell it loads,
the cell a store sets with the value stored, and the cells it may change otherwise. -/
structure ShEff where
  read  : Option (LocalId × ShadowCell) := none
  set   : Option (ShadowCell × Operand) := none
  stale : List LocalId := []

def shEff (cx : ShadowCx) (i : Inst) : ShEff :=
  let rootOf (o : Operand) : Option (LocalId × Option Nat) := match o with
    | .local x => cx.root.get? x
    | _ => none
  let tyOk (c : ShadowCell) (v : Operand) : Bool := match v with
    | .imm w _ => c.ty == .bv w
    | .local x => (cx.tys.findLocal? x).any (·.ty == c.ty)
  -- a write of `n` bytes (`none`: unknown) at `a`; a store of exactly one cell sets it
  let wrote (a : Addr) (n : Option Nat) (stored : Option (W × Operand)) : ShEff :=
    match rootOf a.base with
    | some (g, k) =>
      let cells := cx.cells.getD g []
      match k, a.index, n with
      | some k, none, some n =>
        let lo := k + a.offset
        let hit := cells.filter fun c => c.off < lo + n && lo < c.off + c.w.bytes
        let exact := match stored with
          | some (w, v) => (hit.find? fun c => c.off == lo && c.w == w && tyOk c v).map (·, v)
          | none => none
        { set := exact
          stale := (hit.filter fun c => !exact.any (·.1.slot == c.slot)).map (·.slot) }
      | _, _, _ => { stale := cells.map (·.slot) }
    | none => {}
  match i with
  | .alloca d .. => { stale := (cx.cells.getD d []).map (·.slot) }
  | .load d w a =>
    match rootOf a.base, a.index with
    | some (g, some k), none =>
      match (cx.cells.getD g []).find? fun c => c.off == k + a.offset && c.w == w with
      | some c => if (cx.tys.findLocal? d).any (·.ty == c.ty) then { read := some (g, c) } else {}
      | none => {}
    | _, _ => {}
  | .store w a v => wrote a (some w.bytes) (some (w, v))
  | .vstore lane n a _ => wrote a (some (lane.bytes * n)) none
  | .memset a _ n => wrote a (some n) none
  | .memcpy a _ n => wrote a (some n) none
  | .copyBytes a .. | .fillBytes a .. => wrote a none none
  | .call .direct _ callee args =>
    -- only a callee that may write through that parameter changes the buffer
    let wr := cx.written.get? callee
    let gs := (args.zipIdx.filterMap fun (v, k) =>
      let may := match wr with
        | some wm => wm &&& (1 <<< k) != 0
        | none => true
      if may then (rootOf v).map (·.1) else none).eraseDups
    { stale := gs.flatMap fun g => (cx.cells.getD g []).map (·.slot) }
  | _ => {}

abbrev SlotSet := Std.HashSet LocalId

def SlotSet.union (a b : SlotSet) : SlotSet := b.fold (fun s x => s.insert x) a
def SlotSet.minus (a b : SlotSet) : SlotSet := a.fold (fun s x => if b.contains x then s else s.insert x) {}
def SlotSet.inter (a b : SlotSet) : SlotSet := a.fold (fun s x => if b.contains x then s.insert x else s) {}

/-- The shadows `xs` may make stale (a store that sets a cell does not). -/
partial def shClobbers (cx : ShadowCx) (xs : List Inst) (acc : SlotSet) : SlotSet :=
  xs.foldl (fun acc i => match i with
    | .block _ b | .loop _ b => shClobbers cx b acc
    | .ite _ t e => shClobbers cx e (shClobbers cx t acc)
    | .switch _ _ as d => shClobbers cx d (as.foldl (fun acc a => shClobbers cx a.2 acc) acc)
    | i => (shEff cx i).stale.foldl (fun s x => s.insert x) acc) acc

/-- Of the shadows `und`, the ones read before they are set or made stale on some path
through `xs` (a conditional branch is followed on its fall-through side, a loop into its
body); with the ones still undecided at the end and the instructions left to look at.
Only where reloads go depends on this, never whether a read sees the cell's value. -/
partial def shWanted (cx : ShadowCx) (xs : List Inst) (und yes : SlotSet) (fuel : Nat) :
    SlotSet × SlotSet × Nat := Id.run do
  let mut und := und
  let mut yes := yes
  let mut fuel := fuel
  for i in xs do
    if und.isEmpty || fuel == 0 then return (und, yes, fuel)
    fuel := fuel - 1
    match i with
    | .block _ b | .loop _ b =>
      let (u, y, f) := shWanted cx b und yes fuel
      und := u; yes := y; fuel := f
    | .ite _ t e =>
      let (ut, yt, f) := shWanted cx t und yes fuel
      let (ue, ye, f) := shWanted cx e und yt f
      yes := ye
      und := (ut.union ue).minus yes
      fuel := f
    | .switch _ _ as d =>
      let (ud, yd, f) := shWanted cx d und yes fuel
      let (u, y, f) := as.foldl (fun (u, y, f) a =>
        let (ua, ya, f) := shWanted cx a.2 und y f
        (u.union ua, ya, f)) (ud, yd, f)
      yes := y
      und := u.minus yes
      fuel := f
    | .ret _ | .trap .. => return ({}, yes, fuel)
    | .br _ => return (und, yes, fuel)
    | i =>
      let eff := shEff cx i
      if let some (_, c) := eff.read then
        if und.contains c.slot then
          yes := yes.insert c.slot
          und := und.erase c.slot
      if let some (c, _) := eff.set then und := und.erase c.slot
      for x in eff.stale do und := und.erase x
  return (und, yes, fuel)

structure ShSt where
  /-- For each open `block`: the stale shadows of the paths that branch to its end. -/
  exits : Std.HashMap String SlotSet := {}
  /-- For each open label: the shadows that must hold their cell's value on arrival. -/
  need  : Std.HashMap String SlotSet := {}
  /-- (loop, shadow): the shadow holds its cell's value at the head of that loop. -/
  heads : Array (String × LocalId) := #[]
  /-- The labels of the open loops. -/
  loops : Std.HashSet String := {}

/-- Rewrite `xs`, entered with the shadows `st` stale (a shadow that is not stale holds the
value of its cell): the code, and the stale shadows where control falls off the end, if it
can. A load of a cell reads its shadow, after a reload when the shadow is stale; a store
of a cell also sets its shadow; anything else that may write a cell makes its shadow
stale. Where paths meet, a shadow is stale if it is on one of them, unless a read follows
(`shWanted`): then the stale paths reload it before they arrive, so the others pay nothing.
A loop decides before its body which shadows hold at its head, and its entry and every
back edge reload those that do not. -/
partial def shadowWalk (cx : ShadowCx) (all : SlotSet) (xs : List Inst) (st : SlotSet) :
    StateM ShSt (List Inst × Option SlotSet) := do
  let cellOf : Std.HashMap LocalId (LocalId × ShadowCell) :=
    cx.cells.fold (fun m g cs => cs.foldl (fun m c => m.insert c.slot (g, c)) m) {}
  let reloads (xs : SlotSet) : List Inst :=
    -- in slot order: the output does not depend on the order of a hash set
    (xs.toList.mergeSort (· ≤ ·)).filterMap fun x => (cellOf.get? x).map fun (g, c) =>
      Inst.load c.slot c.w { base := .local g, offset := c.off }
  let mut out : Array Inst := #[]
  -- `none`: this point cannot be reached (after a `br`, `ret` or `trap`)
  let mut st : Option SlotSet := some st
  let mut rest := xs
  while !rest.isEmpty do
    let i := rest.head!
    rest := rest.tail!
    -- dead code is rewritten as if every shadow were stale
    let cur := st.getD all
    match i with
    | .block l b =>
      -- ghost code (SPEC-v2 §1.3) is deleted after the fact engines have read it, so no
      -- reload may live in it: whatever it reads is reloaded before it. It writes nothing.
      let ghost := isGhost l
      let cur ← if ghost then do
          let reads : SlotSet := (allInsts b #[]).foldl (fun s j => match (shEff cx j).read with
            | some (_, c) => s.insert c.slot
            | none => s) {}
          out := out ++ (reloads (cur.inter reads)).toArray
          pure (cur.minus reads)
        else pure cur
      -- only a shadow that is stale here or that the block may make stale can arrive stale
      -- at its end: the look ahead is for those (most blocks have none)
      let cand : SlotSet := if ghost then {} else shClobbers cx b cur
      let want : SlotSet := if cand.isEmpty then {} else (shWanted cx rest cand {} 400).2.1
      let saved ← get
      modify fun s => { s with exits := s.exits.erase l, need := s.need.insert l want }
      let (b', endSt) ← shadowWalk cx all b cur
      let exits := (← get).exits.get? l
      modify fun s => { s with
        exits := match saved.exits.get? l with | some e => s.exits.insert l e | none => s.exits.erase l
        need := match saved.need.get? l with | some e => s.need.insert l e | none => s.need.erase l }
      -- falling off the end is one more arrival
      let (b', endSt) := match endSt with
        | some s => (b' ++ reloads (s.inter want), some (s.minus want))
        | none => (b', none)
      out := out.push (.block l b')
      st := match endSt, exits with
        | some a, some b => some (a.union b)
        | some a, none => some a
        | none, e => e
    | .loop l b =>
      let clob := shClobbers cx b {}
      -- (a shadow valid here that the body never makes stale needs no look ahead)
      let cand := cur.union clob
      let wantIn : SlotSet := if cand.isEmpty then {} else (shWanted cx b cand {} 400).2.1
      -- valid at the head: read in the loop before it is written, or valid before the
      -- loop and never made stale in it
      let head := all.fold (fun h x =>
        if wantIn.contains x || (!cur.contains x && !clob.contains x) then h.insert x else h) ({} : SlotSet)
      out := out ++ (reloads (cur.inter head)).toArray
      let saved ← get
      modify fun s => { s with need := s.need.insert l head, loops := s.loops.insert l,
                               heads := s.heads ++ ((head.toList.mergeSort (· ≤ ·)).map (l, ·)).toArray }
      let (b', endSt) ← shadowWalk cx all b (all.minus head)
      modify fun s => { s with
        loops := if saved.loops.contains l then s.loops else s.loops.erase l
        need := match saved.need.get? l with | some e => s.need.insert l e | none => s.need.erase l }
      out := out.push (.loop l b')
      st := endSt
    | .ite c t e =>
      let (t', a) ← shadowWalk cx all t cur
      let (e', b) ← shadowWalk cx all e cur
      match a, b with
      | some a, some b =>
        let onlyT := a.minus b
        let onlyE := b.minus a
        let want := if onlyT.isEmpty && onlyE.isEmpty then {} else (shWanted cx rest (onlyT.union onlyE) {} 400).2.1
        out := out.push (.ite c (t' ++ reloads (onlyT.inter want)) (e' ++ reloads (onlyE.inter want)))
        st := some ((a.union b).minus want)
      | a, b =>
        out := out.push (.ite c t' e')
        st := a.orElse fun _ => b
    | .switch c w as d =>
      -- as `ite`, with every arm a path: a shadow stale on some arriving path but not on
      -- all, and read after the join, is reloaded at the end of the paths where it is stale
      let mut arms : Array (List Nat × List Inst × Option SlotSet) := #[]
      for (ks, b) in as do
        let (b', e) ← shadowWalk cx all b cur
        arms := arms.push (ks, b', e)
      let (d', ed) ← shadowWalk cx all d cur
      let ends := (arms.toList.map (·.2.2) ++ [ed]).filterMap id
      match ends with
      | [] =>
        out := out.push (.switch c w (arms.toList.map fun (ks, b, _) => (ks, b)) d')
        st := none
      | e0 :: es =>
        let some_ := es.foldl SlotSet.union e0
        let all_ := es.foldl SlotSet.inter e0
        let cand := some_.minus all_
        let want := if cand.isEmpty then {} else (shWanted cx rest cand {} 400).2.1
        let fin (b : List Inst) (e : Option SlotSet) : List Inst := match e with
          | some e => b ++ reloads (e.inter want)
          | none => b
        out := out.push (.switch c w (arms.toList.map fun (ks, b, e) => (ks, fin b e)) (fin d' ed))
        st := some (some_.minus want)
    | .br l =>
      let need := (← get).need.getD l {}
      out := out ++ (reloads (cur.inter need)).toArray
      out := out.push i
      if st.isSome then
        modify fun s => { s with exits := s.exits.insert l ((s.exits.getD l {}).union (cur.minus need)) }
      st := none
    | .brIf _ l =>
      -- to a loop's head: what the head needs is reloaded before the test (on both
      -- outcomes; the instruction stays what it was). To the end of a block: nothing, the
      -- shadow arrives stale and whoever reads it there reloads it (a loop's exit test).
      let ss ← get
      if ss.loops.contains l then
        let need := ss.need.getD l {}
        out := out ++ (reloads (cur.inter need)).toArray
        out := out.push i
        if st.isSome then st := some (cur.minus need)
      else
        out := out.push i
        if st.isSome then
          modify fun s => { s with exits := s.exits.insert l ((s.exits.getD l {}).union cur) }
    | .ret _ | .trap .. =>
      out := out.push i
      st := none
    | i =>
      let eff := shEff cx i
      -- (the set is taken out of `st` while it is changed, so that it is changed in place)
      let live := st.isSome
      st := none
      let mut cur := cur
      match eff.read, i with
      | some (_, c), .load d _ _ =>
        if cur.contains c.slot then
          out := out ++ (reloads (({} : SlotSet).insert c.slot)).toArray
          cur := cur.erase c.slot
        out := out.push (.mov d (.local c.slot))
      | _, _ =>
        out := out.push i
        if let some (c, v) := eff.set then
          out := out.push (.mov c.slot v)
          cur := cur.erase c.slot
        for x in eff.stale do cur := cur.insert x
      if live then st := some cur
  return (out.toList, st)

/-- Give every fixed-offset scalar loaded from a qualifying stack buffer a shadow local;
with the certificate for the translation validator: each shadow with its buffer, offset
and width (as `promoteCert`), and the loops at whose head each shadow holds its cell's
value. -/
def shadowCert (ps : ParamSets) (f : Func) :
    Func × List (LocalId × LocalId × Nat × W) × List (String × LocalId) := Id.run do
  let (size, root) := shadowRoots ps.kept f
  if size.isEmpty then return (f, [], [])
  let ix := LocalIx.of f
  -- the cells: every in-range fixed-offset scalar load, by buffer, offset and width
  let mut seen : Std.HashMap (LocalId × Nat × Nat) (Option VTy) := {}
  let mut order : Array (LocalId × Nat × W) := #[]
  for i in allInsts f.body #[] do
    let .load d w { base := .local x, index := none, offset, .. } := i | continue
    let some (g, some k) := root.get? x | continue
    let off := k + offset
    unless off + w.bytes ≤ size.getD g 0 do continue
    let some ty := (ix.findLocal? d).map (·.ty) | continue
    -- a handle stays in its cell: a C compiler knows that a pointer it has just loaded
    -- from a stack slot whose address it never gave away is not a `restrict` parameter's
    -- object, and loses that for a local that merges several definitions (measured:
    -- `HashMap.rebuild` reloaded `this.ctrl` in its loop, +3% instructions per insertion)
    if ty == .ptr then continue
    let key := (g, off, w.bits)
    match seen.get? key with
    | none =>
      seen := seen.insert key (some ty)
      order := order.push (g, off, w)
    | some (some ty') => if ty' != ty then seen := seen.insert key none
    | some none => pure ()
  -- Only a cell this function itself stores to (a scalar store of exactly the cell) is
  -- worth a shadow: that is where memory costs, a load that waits for the store before it
  -- (a counter written at the end of one inlined operation and read at the start of the
  -- next). A cell only callees write is loaded after each of them either way, and a C
  -- compiler already merges repeated loads of it: shadows of every limb of every
  -- big-integer temporary (2,400 in one function of lib/crypto/bls12381.clv) made the
  -- compiler 30% slower on that file for nothing.
  let mut storedTo : Std.HashSet (LocalId × Nat × Nat) := {}
  for i in allInsts f.body #[] do
    let .store w { base := .local x, index := none, offset, .. } v := i | continue
    let some (g, some k) := root.get? x | continue
    let key := (g, k + offset, w.bits)
    let some (some ty) := seen.get? key | continue
    let fits : Bool := match v with
      | .imm vw _ => ty == VTy.bv vw
      | .local y => (ix.findLocal? y).any (·.ty == ty)
    if fits then storedTo := storedTo.insert key
  let mut next := f.nextLocalId
  let mut locals := f.locals
  let mut cells : Std.HashMap LocalId (List ShadowCell) := {}
  let mut cert : List (LocalId × LocalId × Nat × W) := []
  for (g, off, w) in order do
    unless storedTo.contains (g, off, w.bits) do continue
    -- a cell loaded at two types (a handle and a word) stays in memory
    let some (some ty) := seen.get? (g, off, w.bits) | continue
    locals := locals ++ [({ id := next, name := s!"field_{off}", ty, mutable := true } : Local)]
    cells := cells.insert g (cells.getD g [] ++ [{ off, w, ty, slot := next }])
    cert := cert ++ [(next, g, off, w)]
    next := next + 1
  if cells.isEmpty then return (f, [], [])
  let all : SlotSet := cert.foldl (fun s (x, _, _, _) => s.insert x) {}
  let ((body, _), st) := (shadowWalk { root, cells, tys := ix, written := ps.written } all f.body all).run {}
  return ({ f with locals, body }, cert, st.heads.toList)

/-! ## If-conversion (wasm)

Canonical field code branches on carries and borrows (`if (s < a) { s + EPSILON } else
{ canon(s) }`). On random data those branches mispredict; LLVM if-converts them, while the
direct wasm backend emitted each one as a wasm `if`. Here a two-armed `ite` whose arms are
small and *speculatable* becomes straight-line code ending in one `select` per written slot.

An arm is speculatable if every instruction is one of
* a pure scalar instruction that cannot trap or violate a backend precondition on any input
  (`bin` except `udiv`/`urem`/`sdiv`/`srem`, shifts only by an immediate below the width; `not`,
  `zext`, `trunc`, `select`, `mov`), or
* a guard `ite g [trap r] []` (e.g. a checked add's overflow test).

Both arms are then executed: writes to slots go to fresh temps (later reads in the same arm
see them), temps are fresh already (each is read only inside its own arm), and each guard is
re-guarded by its arm's condition, `ite (armCond ∧ g) [trap r] []`, so it fires exactly when
it fired before. Finally every slot written by either arm gets
`select slot c thenValue elseValue`. The two arms' guards cannot both be active, and real
targets do not distinguish trap reasons, so the observable behaviour is unchanged.

A slot written by one arm only keeps its old value on the other path, so the `select`
reads it there. That is only allowed if the slot is definitely assigned before the `ite`
(threaded through the pass as `da`, an under-approximation). Otherwise the slot must be
local to the arm (every mention of it in the function is inside this arm, and the arm
writes it before reading it): its value after the `ite` is never read, so it gets no
`select` at all. In every other case the `ite` is kept. -/

def speculatable : Inst → Bool
  | .bin _ op w _ b => match op with
    | .udiv | .urem | .sdiv | .srem => false
    | .shl | .lshr | .ashr => match b with
      | .imm _ n => n < w.bits
      | _ => false
    | _ => true
  | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .mov .. => true
  | _ => false

def setDst (d : LocalId) : Inst → Inst
  | .bin _ k w a b => .bin d k w a b
  | .not _ w a => .not d w a
  | .zext _ x y a => .zext d x y a
  | .trunc _ x y a => .trunc d x y a
  | .sext _ x y a => .sext d x y a
  | .select _ ty c a b => .select d ty c a b
  | .mov _ a => .mov d a
  | i => i

def dstOf? : Inst → Option LocalId
  | .bin d .. | .not d .. | .zext d .. | .trunc d .. | .sext d .. | .select d .. | .mov d .. => some d
  | _ => none

/-- Largest arm (in instructions) that is executed unconditionally. -/
def ifConvertLimit : Nat := 12

structure ConvSt where
  locals : Array Local
  next : Nat

def freshConv (ty : VTy) (name : String := "ifc") : StateM ConvSt LocalId := do
  let s ← get
  set { s with locals := s.locals.push { id := s.next, name, ty }, next := s.next + 1 }
  return s.next

def tyOf (st : ConvSt) (id : LocalId) : Option Local := st.locals.find? (·.id == id)

/-- Speculate one arm under `armCond`: rewritten code and the final value of each slot it
writes, or `none` if the arm is not speculatable. -/
def specArm (armCond : Operand) (xs : List Inst) :
    StateM ConvSt (Option (List Inst × List (LocalId × Operand))) := do
  let mut out : Array Inst := #[]
  let mut slots : List (LocalId × Operand) := []
  for i in xs do
    let sub : Operand → Operand := fun o => match o with
      | .local id => ((slots.find? (·.1 == id)).map (·.2)).getD o
      | _ => o
    let i : Inst := match i with
      | .bin d k w a b => .bin d k w (sub a) (sub b)
      | .not d w a => .not d w (sub a)
      | .zext d x y a => .zext d x y (sub a)
      | .trunc d x y a => .trunc d x y (sub a)
      | .sext d x y a => .sext d x y (sub a)
      | .select d ty c a b => .select d ty (sub c) (sub a) (sub b)
      | .mov d a => .mov d (sub a)
      | .ite g t e => .ite (sub g) t e
      | i => i
    match i with
    | .ite g [.trap r k] [] =>
      let gc ← freshConv (.bv .w1) "ifc_guard"
      out := out.push (.bin gc .and .w1 armCond g) |>.push (.ite (.local gc) [.trap r k] [])
    | _ =>
      unless speculatable i do return none
      let some d := dstOf? i | return none
      let some l := tyOf (← get) d | return none
      if l.mutable then
        let t ← freshConv l.ty "ifc_slot"
        out := out.push (setDst t i)
        slots := (d, .local t) :: slots.filter (·.1 != d)
      else out := out.push i
  return some (out.toList, slots)

/-- Does `xs` contain a branch (`br` / `brIf`) anywhere? -/
partial def hasBranch (xs : List Inst) : Bool := xs.any fun
  | .br _ | .brIf .. => true
  | .block _ b | .loop _ b => hasBranch b
  | .ite _ t e => hasBranch t || hasBranch e
  | .switch _ _ as d => as.any (hasBranch ·.2) || hasBranch d
  | _ => false

/-- How often each local is read or written in `xs` (once per mention). -/
def mentionCounts (xs : List Inst) : Std.HashMap LocalId Nat :=
  (reads xs ++ writes xs).foldl (fun m id => m.insert id (m.getD id 0 + 1)) {}

/-- Is the first instruction of the straight-line `xs` that mentions `id` a write of it
that does not also read it? -/
def firstIsWrite (id : LocalId) (xs : List Inst) : Bool :=
  match xs.find? fun i => (reads [i]).contains id || (writes [i]).contains id with
  | some i => !(reads [i]).contains id
  | none => false

/-- If-convert `xs`. `da` is a set of slots definitely assigned on entry to `xs`; the
result carries the code and a set definitely assigned at its end (when it falls through).
`occ` counts every mention of each local in the original function. -/
partial def ifConvertBody (occ : Std.HashMap LocalId Nat) (da : Std.HashSet LocalId)
    (xs : List Inst) : StateM ConvSt (List Inst × Std.HashSet LocalId) := do
  let mut out : Array Inst := #[]
  let mut da := da
  for i in xs do
    match i with
    | .block l b =>
      let (b', db) ← ifConvertBody occ da b
      out := out.push (.block l b')
      if !hasBranch b then da := db
    | .loop l b =>
      let (b', _) ← ifConvertBody occ da b
      out := out.push (.loop l b')
    | .switch c w as d =>
      -- arms are converted inside; the switch itself stays. Definitely assigned after it:
      -- what every arm and the default assign (a `br` out of an arm leaves no fall-through)
      let mut as' : Array (List Nat × List Inst) := #[]
      let mut acc : Option (Std.HashSet LocalId) := none
      for (ks, b) in as do
        let (b', db) ← ifConvertBody occ da b
        as' := as'.push (ks, b')
        acc := some (match acc with | none => db | some a => a.fold (fun s x => if db.contains x then s.insert x else s) {})
      let (d', dd) ← ifConvertBody occ da d
      out := out.push (.switch c w as'.toList d')
      if !hasBranch [i] then
        let all := match acc with | none => dd | some a => a.fold (fun s x => if dd.contains x then s.insert x else s) {}
        da := all.fold (fun s x => s.insert x) da
    | .ite c t0 e0 =>
      let (t, dt) ← ifConvertBody occ da t0
      let (e, de) ← ifConvertBody occ da e0
      let daIn := da
      da := dt.fold (fun s x => if de.contains x then s.insert x else s) da
      let keep := Inst.ite c t e
      let guardOnly := match t, e with
        | [.trap ..], [] => true
        | _, _ => false
      if guardOnly || cost t > ifConvertLimit || cost e > ifConvertLimit then
        out := out.push keep; continue
      let saved ← get
      -- The arms may overwrite a slot used as the condition: snapshot it.
      let c' ← freshConv (.bv .w1) "ifc_cond"
      let nc ← freshConv (.bv .w1) "ifc_ncond"
      let some (t', ts) ← specArm (.local c') t | set saved; out := out.push keep; continue
      let some (e', es) ← specArm (.local nc) e | set saved; out := out.push keep; continue
      let st ← get
      let written := ((ts.map (·.1)) ++ (es.map (·.1))).eraseDups.mergeSort (· ≤ ·)
      let mut sels : Array Inst := #[]
      let mut ok := true
      for sl in written do
        let some l := tyOf st sl | ok := false; break
        let vt? := (ts.find? (·.1 == sl)).map (·.2)
        let ve? := (es.find? (·.1 == sl)).map (·.2)
        match vt?, ve? with
        | some vt, some ve => sels := sels.push (.select sl l.ty (.local c') vt ve)
        | _, _ =>
          -- one arm keeps the old value: it must exist, or nobody may read it afterwards
          if daIn.contains sl then
            sels := sels.push
              (.select sl l.ty (.local c') (vt?.getD (.local sl)) (ve?.getD (.local sl)))
          else
            let (arm0, arm) := if vt?.isSome then (t0, t) else (e0, e)
            let local_ := occ.getD sl 0 == (mentionCounts arm0).getD sl 0
            unless local_ && firstIsWrite sl arm do ok := false; break
      unless ok do set saved; out := out.push keep; continue
      out := out.push (.mov c' c) |>.push (.bin nc .xor .w1 (.local c') (.imm .w1 1))
      out := out ++ t'.toArray ++ e'.toArray ++ sels
    | _ =>
      out := out.push i
      for w in writes [i] do da := da.insert w
  return (out.toList, da)

def ifConvert (f : Func) : Func :=
  let da := f.params.foldl (fun s p => s.insert p) ({} : Std.HashSet LocalId)
  let ((body, _), st) := (ifConvertBody (mentionCounts f.body) da f.body).run
    ⟨f.locals.toArray, f.nextLocalId⟩
  { f with body, locals := st.locals.toList }

/-! ## Redundant zero fills

An `alloca` is zero-filled where it executes, and `[0u32; 128]` lowers to a `memset` of the
whole buffer, so `var x = [0u32; 128]` zeroed the buffer twice (the inliner's hoisted
`alloca`s become `memset`s too). A whole-buffer `memset 0` of a buffer that is still all zero
is dropped. Only buffers whose pointer never leaves the address operands of memory
instructions qualify (no copy, no call argument: no alias can write them unseen); a buffer
stays zero until an instruction writes through it. Loops and branches are conservative. -/

/-- `x := d` or `x := &d[…]` (a sub-view of a buffer) defines a pointer into `d`. -/
partial def derivations (xs : List Inst) : List (LocalId × LocalId) := xs.flatMap fun i =>
  match i with
  | .addr x { base := .local d, .. } | .mov x (.local d) => [(x, d)]
  | .block _ b | .loop _ b => derivations b
  | .ite _ t e => derivations t ++ derivations e
  | .switch _ _ as d => as.flatMap (derivations ·.2) ++ derivations d
  | _ => []

/-- The locals used anywhere except as the base of a memory instruction's address or as
the source of a pointer derivation in `alias`. -/
partial def nonBaseUses (alias : Std.HashMap LocalId LocalId) (xs : List Inst) :
    List LocalId := xs.flatMap fun i =>
  let loc : Operand → List LocalId := fun | .local id => [id] | _ => []
  let idx (a : Addr) := a.index.toList.flatMap loc
  match i with
  | .load _ _ a | .memset a .. | .vload _ _ _ a => idx a
  | .store _ a v | .vstore _ _ a v => idx a ++ loc v
  | .memcpy a b _ => idx a ++ idx b
  | .copyBytes a b n => idx a ++ idx b ++ loc n
  | .fillBytes a b n => idx a ++ loc b ++ loc n
  | .addr x a => if alias.contains x then idx a else reads [i] ++ writes [i]
  | .mov x _ => if alias.contains x then [] else reads [i] ++ writes [i]
  | .alloca .. => []
  | .block _ b | .loop _ b => nonBaseUses alias b
  | .ite c t e => loc c ++ nonBaseUses alias t ++ nonBaseUses alias e
  | .switch c _ as d => loc c ++ as.flatMap (nonBaseUses alias ·.2) ++ nonBaseUses alias d
  | i => reads [i] ++ writes [i]

/-- The buffers `xs` may write (an alias's writes count for its buffer, `root`). -/
partial def bufWrites (root : LocalId → LocalId) (xs : List Inst) : List LocalId :=
  xs.flatMap fun i =>
  let base (a : Addr) : List LocalId := match a.base with | .local id => [root id] | _ => []
  match i with
  | .store _ a _ | .vstore _ _ a _ | .memset a .. | .fillBytes a .. => base a
  | .memcpy a .. | .copyBytes a .. => base a
  | .block _ b | .loop _ b => bufWrites root b
  | .ite _ t e => bufWrites root t ++ bufWrites root e
  | .switch _ _ as d => as.flatMap (bufWrites root ·.2) ++ bufWrites root d
  | _ => []

/-- Walk `xs` with `z`, the buffers known to be all zero here. -/
partial def zeroFillsBody (sizes : Std.HashMap LocalId Nat) (root : LocalId → LocalId)
    (z : List LocalId) (xs : List Inst) : List Inst × List LocalId := Id.run do
  let mut z := z
  let mut out : Array Inst := #[]
  for i in xs do
    let wr (xs : List Inst) (z : List LocalId) : List LocalId :=
      let w := bufWrites root xs
      if w.isEmpty then z else z.filter (!w.contains ·)
    match i with
    | .alloca d .. =>
      out := out.push i
      if sizes.contains d then z := d :: z
    | .memset { base := .local d, index := none, offset := 0, .. } 0 n =>
      -- the whole buffer, named by the buffer itself (an alias may start inside it)
      if sizes.get? d == some n then
        if z.contains d then continue
        out := out.push i
        z := d :: z
      else
        out := out.push i
        z := wr [i] z
    | .block l b =>
      -- a `br` out of the block may skip a fill inside it: afterwards only the buffers zero
      -- at the entry that nothing in the block writes
      let (b', _) := zeroFillsBody sizes root z b
      out := out.push (.block l b')
      z := wr b z
    | .loop l b =>
      z := wr b z
      let (b', _) := zeroFillsBody sizes root z b
      out := out.push (.loop l b')
    | .ite c t e =>
      let (t', _) := zeroFillsBody sizes root z t
      let (e', _) := zeroFillsBody sizes root z e
      out := out.push (.ite c t' e')
      z := wr [i] z
    | .switch c w as d =>
      let as' := as.map fun (ks, b) => (ks, (zeroFillsBody sizes root z b).1)
      out := out.push (.switch c w as' (zeroFillsBody sizes root z d).1)
      z := wr [i] z
    | _ =>
      out := out.push i
      z := wr [i] z
  return (out.toList, z)

/-- Drop the whole-buffer `memset 0`s of stack buffers that are already all zero. -/
def dropZeroFills (f : Func) : Func := Id.run do
  let rec allocas : List Inst → List (LocalId × Nat)
    | [] => []
    | .alloca d n _ :: rest => (d, n) :: allocas rest
    | _ :: rest => allocas rest
  let found := allocas f.body
  if found.isEmpty then return f
  -- pointer derivations whose target is defined exactly once
  let defs := (writes f.body).foldl (fun m d => m.insert d (m.getD d 0 + 1))
    ({} : Std.HashMap LocalId Nat)
  let alias : Std.HashMap LocalId LocalId := (derivations f.body).foldl (fun m (x, d) =>
    if defs.getD x 0 == 1 && x != d then m.insert x d else m) {}
  let root (x : LocalId) : LocalId := Id.run do
    let mut r := x
    for _ in [:64] do
      match alias.get? r with
      | some d => r := d
      | none => break
    return r
  let escaped := (nonBaseUses alias f.body).map root
  let mut sizes : Std.HashMap LocalId Nat := {}
  for (d, n) in found do
    if (found.filter (·.1 == d)).length == 1 && !escaped.contains d && root d == d then
      sizes := sizes.insert d n
  if sizes.isEmpty then return f
  return { f with body := (zeroFillsBody sizes root [] f.body).1 }

/-- Options of the optimized pipeline that change what it removes or how. -/
structure Options where
  /-- Keep every guard the linear engine removes as `assume(¬c)` (SPEC-v2 §1.7). -/
  checkElisions : Bool := false
  /-- Run the linear fact engine (SPEC-v2 §1). -/
  linear : Bool := true
  /-- Schedule straight-line regions on the C path (SPEC-v2 §6; `--opt-off sched`). -/
  sched : Bool := true
  /-- Optimizer phases turned off by `--opt-off P1,P2,...` (SPEC-v2 §7.2): `inline`, `fold`,
  `facts`, `linear`, `promote`, `shadow`, `expand`, `sched`. A phase only ever removes checks, so
  turning one off can keep checks but never drops one. -/
  off : List String := []
  /-- The seed of the deterministic task scheduler (SPEC-v3 §10.3, `--seed S`); not an
  optimizer option, but carried with the build options to `Lower`. -/
  seed : Nat := 0
  /-- Keep an `inline fun` whose body costs more than this, counted with the `inline fun`s
  it calls inlined (`inlinedCost`), as a call (the JS target,
  SPEC-v3 §11.2: its 32-bit limb code is four times larger, and V8 compiles huge functions
  with gigabytes of memory). `none`: inline every one (SPEC-v1 §4.7). -/
  inlineCap : Option Nat := none
  /-- `inline fun`s whose callers the heuristic inliner (`inlineBody`) does not copy: the
  copy would keep their calls, since `inlineAlways` ran before (`clever wasm --direct`: the
  hardware intrinsics, made `inline fun`s there; on the C route the C compiler inlines). -/
  inlineKeep : List String := []
  /-- `-g` (SPEC-v3 §6.6): `Lower` wraps the code of every statement in a block labelled
  `line$N` (N its source line) for the C printer's `#line`; not an optimizer option, but
  carried with the build options to `Lower` like `seed`. -/
  debugLines : Bool := false
  /-- Run the translation validator on every optimized function (SPEC-v3 §6.12). -/
  validate : Bool := true
  /-- A function the validator rejects is a compile error (tests; `--tv-strict`). -/
  tvStrict : Bool := false
  /-- Print each rejection as a note with the build's warnings (`--tv=log`). -/
  tvLog : Bool := false

/-- The phase names `--opt-off` accepts (SPEC-v2 §7.2). -/
def phases : List String := ["switch", "inline", "fold", "facts", "linear", "promote", "shadow", "expand", "sched"]

/-- Is phase `p` enabled? -/
def Options.on (o : Options) (p : String) : Bool :=
  !o.off.contains p && (p != "sched" || o.sched)

/-- One folding pass over `f`; returns the function, the trap sites it removed and the
sites whose check now always fails (`Facts.always`). -/
def foldFuncAlways (facts : Facts) (f : Func) : (Func × List Elision) × List Nat :=
  let (body, st) := (foldBody (LocalIx.of f) f.body).run facts
  (({ f with body }, st.log.toList.map fun (r, by_) => { func := f.name, reason := r, by_ }),
    st.always.toList)

/-- One folding pass over `f`; returns the function and the trap sites it removed. -/
def foldFunc (facts : Facts) (f : Func) : Func × List Elision :=
  (foldFuncAlways facts f).1

/-- What the linear engine reports for a module: why each guard it saw stayed, and its
internal errors (a rejected certificate). -/
structure LinearLog where
  kept   : List (String × Nat × Linear.Kept) := []
  errors : List String := []
  /-- `(function, site)`: a check that fails whenever it is reached (`Facts.always`); the
  driver prints a warning for each (SPEC-v1 §12.1). Not from the linear engine: the folder. -/
  always : List (String × Nat) := []
  /-- The translation validator's verdict on each optimized function (SPEC-v3 §6.12). -/
  tv : List Validate.Verdict := []

/-- `SwitchFold` over the whole module (`--opt-off switch`: none), and the names of the
functions it changed. It runs before any function is optimized, not on each as its turn comes:
the inliners copy callees out of the module, so an inlined helper's ladder is a `switch` only
if the helper was folded first. The validator then sees the switch on both sides. -/
def switchFoldModule (opts : Options) (m : Module) : Module × Std.HashSet String := Id.run do
  if !opts.on "switch" then return (m, {})
  let rs := Par.parMap (fun f =>
    let g := SwitchFold.foldFunc f
    (g, g.body != f.body)) m.funcs.toArray
  let changed := rs.foldl (fun s (g, c) => if c then s.insert g.name else s) {}
  return ({ m with funcs := rs.toList.map (·.1) }, changed)

/-! ## Strength-reduce constant `U128 % m` for Mersenne and pseudo-Mersenne moduli (PERF-CG-14)

Rewrites `urem .w128 x (.imm .w128 m)` using purely branchless shift/mask/add/`select`
instructions (safe for `Secret<T>` constant-time functions as well as public code):
- `m = 2^k` (`1 <= k <= 127`): `x & (m - 1)`
- `m = 2^128 - c` (`1 <= c <= 2^127`): `select (x >= m) (x - m) x`
- `m = 2^127 - c` (`1 <= c <= 2^125`, incl. `2^127 - 1`): one fold + `select`
- `m = 2^k - 1` (`64 <= k <= 126`, incl. `2^107 - 1`, `2^89 - 1`, `2^64 - 1`): two folds + `select`
- `m = 2^k - 1` (`43 <= k <= 63`, incl. `2^61 - 1`): 3-limb fold + fold + `select`
- `m = 2^k - c` (`65 <= k <= 126`, `c * 2^(128 - k) <= 2^(k - 1)`): two folds + `select` -/

private inductive U128ModKind where
  | pow2 (mask : Nat)
  | near128 (m : Nat)
  | near127 (m c : Nat)
  | mersenneHi (k m : Nat)         -- 64 <= k <= 126, m = 2^k - 1
  | mersenneMid (k m : Nat)        -- 43 <= k <= 63, m = 2^k - 1
  | pseudoMersenne (k m c : Nat)   -- 65 <= k <= 126, m = 2^k - c

private def classifyU128Mod (m : Nat) : Option U128ModKind := Id.run do
  if m ≤ 1 then return none
  let pow128 : Nat := 1 <<< 128
  if m ≥ pow128 then return none
  -- Power of 2: m & (m - 1) == 0
  if (m &&& (m - 1)) == 0 then
    return some (.pow2 (m - 1))
  -- 2^128 - c with 1 <= c <= 2^127 (so x < 2^128 <= 2*m)
  let pow127 : Nat := 1 <<< 127
  if m ≥ pow127 then
    return some (.near128 m)
  -- 2^127 - c with 1 <= c <= 2^125 (includes 2^127 - 1!)
  let c127 := pow127 - m
  if c127 ≥ 1 && c127 ≤ (1 <<< 125) then
    return some (.near127 m c127)
  -- Exact Mersenne 2^k - 1: check if (m + 1) is a power of 2
  let mp1 := m + 1
  if (mp1 &&& m) == 0 then
    -- Compute k = log2(m + 1)
    let mut k := 0
    let mut v := mp1
    while v > 1 do
      v := v >>> 1
      k := k + 1
    if k ≥ 64 && k ≤ 126 then return some (.mersenneHi k m)
    if k ≥ 43 && k ≤ 63 then return some (.mersenneMid k m)
    return none
  -- Pseudo-Mersenne 2^k - c with 65 <= k <= 126 and c * 2^(128 - k) <= 2^(k - 1)
  -- Find smallest k with 2^k > m (i.e. k = bitLength(m))
  let mut k := 0
  let mut v := m
  while v > 0 do
    v := v >>> 1
    k := k + 1
  if k ≥ 65 && k ≤ 126 then
    let c := (1 <<< k) - m
    if c ≥ 1 && (c <<< (128 - k)) ≤ (1 <<< (k - 1)) then
      return some (.pseudoMersenne k m c)
  return none

private structure ModState where
  locals  : Array Local
  nextId  : LocalId
  changed : Bool := false

private def modFresh (ty : VTy) (name : String) : StateM ModState LocalId := do
  let s ← get
  let id := s.nextId
  set { s with locals := s.locals.push { id, name, ty, mutable := false }, nextId := id + 1 }
  pure id

private def emitU128Mod (d : LocalId) (x : Operand) (kind : U128ModKind) :
    StateM ModState (List Inst) := do
  let i128 (n : Nat) : Operand := .imm .w128 n
  let mkBin (op : BinOp) (a b : Operand) (nm : String) : StateM ModState (LocalId × Inst) := do
    let r ← modFresh (if op.isComparison then .bv .w1 else .bv .w128) nm
    pure (r, .bin r op .w128 a b)
  modify fun s => { s with changed := true }
  match kind with
  | .pow2 mask =>
    return [.bin d .and .w128 x (i128 mask)]
  | .near128 m =>
    let (ge, i1) ← mkBin .uge x (i128 m) "um_ge"
    let (sub, i2) ← mkBin .sub x (i128 m) "um_sub"
    return [i1, i2, .select d (.bv .w128) (.local ge) (.local sub) x]
  | .near127 m c =>
    let mask := (1 <<< 127) - 1
    let (lo, i1) ← mkBin .and x (i128 mask) "um_lo"
    let (hi, i2) ← mkBin .lshr x (i128 127) "um_hi"
    if c == 1 then
      let (y, i3) ← mkBin .add (.local lo) (.local hi) "um_y"
      let (ge, i4) ← mkBin .uge (.local y) (i128 m) "um_ge"
      let (sub, i5) ← mkBin .sub (.local y) (i128 m) "um_sub"
      return [i1, i2, i3, i4, i5, .select d (.bv .w128) (.local ge) (.local sub) (.local y)]
    else
      let (hc, i3) ← mkBin .mul (.local hi) (i128 c) "um_hc"
      let (y, i4) ← mkBin .add (.local lo) (.local hc) "um_y"
      let (ge, i5) ← mkBin .uge (.local y) (i128 m) "um_ge"
      let (sub, i6) ← mkBin .sub (.local y) (i128 m) "um_sub"
      return [i1, i2, i3, i4, i5, i6, .select d (.bv .w128) (.local ge) (.local sub) (.local y)]
  | .mersenneHi k m =>
    let (lo1, i1) ← mkBin .and x (i128 m) "um_lo1"
    let (hi1, i2) ← mkBin .lshr x (i128 k) "um_hi1"
    let (y1, i3) ← mkBin .add (.local lo1) (.local hi1) "um_y1"
    let (lo2, i4) ← mkBin .and (.local y1) (i128 m) "um_lo2"
    let (hi2, i5) ← mkBin .lshr (.local y1) (i128 k) "um_hi2"
    let (y2, i6) ← mkBin .add (.local lo2) (.local hi2) "um_y2"
    let (eq, i7) ← mkBin .eq (.local y2) (i128 m) "um_eq"
    return [i1, i2, i3, i4, i5, i6, i7, .select d (.bv .w128) (.local eq) (i128 0) (.local y2)]
  | .mersenneMid k m =>
    let (lo1, i1) ← mkBin .and x (i128 m) "um_lo1"
    let (s1, i2) ← mkBin .lshr x (i128 k) "um_s1"
    let (mid1, i3) ← mkBin .and (.local s1) (i128 m) "um_mid1"
    let (hi1, i4) ← mkBin .lshr x (i128 (2 * k)) "um_hi1"
    let (y0, i5) ← mkBin .add (.local lo1) (.local mid1) "um_y0"
    let (y1, i6) ← mkBin .add (.local y0) (.local hi1) "um_y1"
    let (lo2, i7) ← mkBin .and (.local y1) (i128 m) "um_lo2"
    let (hi2, i8) ← mkBin .lshr (.local y1) (i128 k) "um_hi2"
    let (y2, i9) ← mkBin .add (.local lo2) (.local hi2) "um_y2"
    let (ge, i10) ← mkBin .uge (.local y2) (i128 m) "um_ge"
    let (sub, i11) ← mkBin .sub (.local y2) (i128 m) "um_sub"
    return [i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11,
            .select d (.bv .w128) (.local ge) (.local sub) (.local y2)]
  | .pseudoMersenne k m c =>
    let mask := (1 <<< k) - 1
    let (lo1, i1) ← mkBin .and x (i128 mask) "um_lo1"
    let (hi1, i2) ← mkBin .lshr x (i128 k) "um_hi1"
    let (hc1, i3) ← mkBin .mul (.local hi1) (i128 c) "um_hc1"
    let (y1, i4) ← mkBin .add (.local lo1) (.local hc1) "um_y1"
    let (lo2, i5) ← mkBin .and (.local y1) (i128 mask) "um_lo2"
    let (hi2, i6) ← mkBin .lshr (.local y1) (i128 k) "um_hi2"
    let (hc2, i7) ← mkBin .mul (.local hi2) (i128 c) "um_hc2"
    let (y2, i8) ← mkBin .add (.local lo2) (.local hc2) "um_y2"
    let (ge, i9) ← mkBin .uge (.local y2) (i128 m) "um_ge"
    let (sub, i10) ← mkBin .sub (.local y2) (i128 m) "um_sub"
    return [i1, i2, i3, i4, i5, i6, i7, i8, i9, i10,
            .select d (.bv .w128) (.local ge) (.local sub) (.local y2)]

private partial def reduceU128ModBody (xs : List Inst) : StateM ModState (List Inst) := do
  let mut out : Array Inst := #[]
  for i in xs do
    match i with
    | .bin d .urem .w128 x (.imm .w128 m) =>
      if let some kind := classifyU128Mod m then
        let seq ← emitU128Mod d x kind
        out := out ++ seq.toArray
      else
        out := out.push i
    | .block l b => out := out.push (.block l (← reduceU128ModBody b))
    | .loop l b => out := out.push (.loop l (← reduceU128ModBody b))
    | .ite c t e => out := out.push (.ite c (← reduceU128ModBody t) (← reduceU128ModBody e))
    | .switch c w as d =>
      let as' ← as.mapM fun (ks, b) => do pure (ks, ← reduceU128ModBody b)
      out := out.push (.switch c w as' (← reduceU128ModBody d))
    | other => out := out.push other
  return out.toList

def reduceU128Mod (f : Func) : Func × Bool :=
  let (body, st) := (reduceU128ModBody f.body).run { locals := f.locals.toArray, nextId := f.nextLocalId }
  if !st.changed then (f, false)
  else ({ f with body, locals := st.locals.toList }, true)

private def isSecretFunc (m : Module) (name : String) : Bool :=
  m.secretFns.contains name || m.secretFns.contains ((name.splitOn "$").headD name)

/-- `f` without its ghost blocks (`stripGhost`): the form a backend may print. -/
def withoutGhost (f : Func) : Func := { f with body := stripGhost f.body }

/-- Optimize one function of `m`, a module `switchFoldModule` has been over (`folded`: the
functions it changed). -/
def optimizeFunc (m : Module) (wasm : Bool) (opts : Options) (sites : Array Site) (f : Func)
    (kept : ParamSets := {}) (vkept : Validate.ParamUse := {}) (folded : Std.HashSet String := {})
    (ix : FuncIx := FuncIx.of m) :
    ((Func × List Elision) × LinearLog) × Array Site := Id.run do
  let facts : Facts := { boolSelect := wasm, useFacts := opts.on "facts" }
  -- `--opt-off fold` skips the folding passes (SPEC-v2 §7.2)
  let foldFunc := fun (facts : Facts) (f : Func) =>
    if opts.on "fold" then foldFuncAlways facts f else ((f, []), [])
  -- `inline fun`s and `requires` wrappers first, so that everything below sees their bodies
  -- (always: `--opt-off inline` turns off only the heuristic inliner below)
  -- the inputs the validator compares the result with (SPEC-v3 §6.12): before inlining,
  -- and after it
  let pre0 := f
  let (body, st) := (inlineAlways ix 64 f.body).run
    { locals := f.locals, next := f.nextLocalId, sites, alwaysMax := opts.inlineCap }
  let inlAlways := st.log.toList
  let copied := st.copied
  let f := { f with body := st.hoisted ++ body, locals := st.locals }
  let (body, st, inlBody) := if opts.on "inline" then
      let (b, st') := (inlineBody ix 2 f.body).run
        { locals := f.locals, next := f.nextLocalId, budget := 4000, sites := st.sites,
          keep := opts.inlineKeep, copied }
      (b, st', st'.log.toList)
    else (f.body, st, [])
  let sites := st.sites
  let copied := st.copied
  let f := { f with body, locals := st.locals }
  let pre := f
  let ((f, l1), a1) := foldFunc facts f
  let f := prune f
  let (f, cert) := if opts.on "promote" then promoteCert f else (f, [])
  -- the fields of stack records that stay in memory (their address goes to a call)
  let (f, cert, shadows, shadowHeads) := if opts.on "shadow" then
      let (f, c, heads) := shadowCert kept f
      (f, cert ++ c, c.map (·.1), heads)
    else (f, cert, [], [])
  let ((f, l2), a2) := foldFunc facts f
  let f := prune f
  -- SPEC-v2 §1: the linear fact engine, for the guards interval analysis and the fact set
  -- left; then the ghost `requires` code goes and the folder cleans up after it
  let (f, ll, lg, linSites) := if opts.linear && opts.on "linear" then
      let r := Linear.runFunc f opts.checkElisions
      (r.func, r.removed.map (fun (_, reason, n) =>
          ({ func := f.name, reason, by_ := s!"linear ({n} facts, certificate checked)" } : Elision)),
        ({ kept := r.kept.map fun (k, kp) => (f.name, k, kp), errors := r.errors } : LinearLog),
        r.removed.map (·.1))
    else (f, [], {}, [])
  let f := withoutGhost f
  let ((f, l3), a3) := foldFunc facts f
  let f := prune f
  let f := if opts.on "fold" then dropZeroFills f else f
  let ls := l1 ++ l2 ++ ll ++ l3
  -- the callees the validator expands again are the ones copied: it needs no other function
  -- (a call its log names that is not among them is an error there)
  let callees : Module := { m with funcs := copied.filterMap ix.find? }
  let tv := if opts.validate then [{ Validate.verdict pre0 pre f { cert, linSites, module := some callees, inlAlways, inlBody, kept := vkept.kept, written := vkept.written, shadows, shadowHeads } opts.tvLog with switchFold := folded.contains f.name || copied.any folded.contains }] else []
  let tvRejected := tv.any fun v => !v.ok || !v.inlining
  if tvRejected && !opts.tvStrict then
    -- `pre0` was taken before any pass, so its ghost code goes here: its `assume`s (a measure
    -- probe states what is still to be proved) would be undefined behaviour in C and LLVM
    return (((withoutGhost pre0, []), { errors := lg.errors, tv }), sites)
  let lg := { lg with always := (a1 ++ a2 ++ a3).map (f.name, ·), tv }
  -- Post-TV structural & strength-reduction passes (PERF-CG-05, 06, 07, 14):
  -- Preserve exact semantics, `--tv=strict`, `@noabort`, and `Secret<T>` CT.
  let (f, ls, lg) := if opts.on "fold" then
      let (f, c14) := reduceU128Mod f
      let (f, c05) := CoWHoist.runFunc f
      let (f, c06) := PushStrip.runFunc ix.find? f
      let (f, c07) := if !wasm then ByteLoop.runFunc (isSecretFunc m f.name) f else (f, false)
      if c14 || c05 || c06 || c07 then
        let ((f, lp), ap) := foldFunc facts f
        (prune f, ls ++ lp, { lg with always := lg.always ++ ap.map (f.name, ·) })
      else (f, ls, lg)
    else (f, ls, lg)
  if !wasm then return (((f, ls), lg), sites)
  let f := ifConvert f
  let ((f, l4), a4) := foldFunc facts f
  return (((prune f, ls ++ l4), { lg with always := lg.always ++ a4.map (f.name, ·) }), sites)

/-- A result of `optimizeFunc` whose appended trap sites (from `base` up) move up by `d`. -/
def shiftSites (base d : Nat) (r : (Func × List Elision) × LinearLog) :
    (Func × List Elision) × LinearLog :=
  if d == 0 then r else
  let k (n : Nat) : Nat := if n < base then n else n + d
  let fn (f : Func) : Func := { f with body := mapSites k f.body }
  let ((f, es), lg) := r
  ((fn f, es), { lg with
    kept := lg.kept.map fun (n, s, why) => (n, k s, why)
    always := lg.always.map fun (n, s) => (n, k s)
    tv := lg.tv.map fun v => { v with pair := v.pair.map fun (a, b) => (fn a, fn b) } })

/-- `optimize` with the elision log (SPEC-v1 §12): every trap site the optimizer removed,
with the function it was in and the justification. -/
def optimizeFull (m : Module) (wasm : Bool := false) (opts : Options := {}) :
    Except String (Module × List Elision × LinearLog) := do
  let m := if wasm then inlineScalars m else m
  let (m, folded) := switchFoldModule opts m
  -- which parameters each function may keep a pointer to: once per module, for the pass
  -- (`shadowCert`) and, computed by the validator itself, for its check of it
  let kept : ParamSets := if opts.on "shadow" then paramSets m else {}
  let vkept : Validate.ParamUse := if opts.validate then Validate.paramUse m else {}
  -- every function in its own task, against the module's own site table: `optimizeFunc` reads
  -- only the sites its inputs name, all in that table, and appends after whatever table it is
  -- given. Placed in module order, the sites each one appended move up by what the functions
  -- before it appended (`shiftSites`), so the module is the one a sequential run makes
  let base := m.sites
  let ix := FuncIx.of m
  let results := Par.parMapBig (fun f => cost f.body) (fun f =>
    let (r, sites) := optimizeFunc m wasm opts base f kept vkept folded ix
    (r, sites.extract base.size sites.size)) m.funcs.toArray
  let (rs, sites) := results.foldl (fun (rs, sites) (r, fresh) =>
    (rs.push (shiftSites base.size (sites.size - base.size) r), sites ++ fresh))
    ((#[] : Array ((Func × List Elision) × LinearLog)), base)
  let rs := rs.toList
  let m := { m with funcs := rs.map (·.1.1), sites }
  let lg : LinearLog := { kept := rs.flatMap (·.2.kept), errors := rs.flatMap (·.2.errors),
                          always := rs.flatMap (·.2.always), tv := rs.flatMap (·.2.tv) }
  unless lg.errors.isEmpty do
    throw s!"internal error: {lg.errors.headD ""}"
  if opts.tvStrict then
    if let some v := lg.tv.find? (fun v => !v.ok || !v.inlining) then
      let why := if !v.ok then v.why else s!"inlining: {v.inlWhy}"
      throw s!"translation validation: {v.func}: {why}"
  -- Module-level small-aggregate register-return / scalar-param pass (PERF-CG-11)
  let m := if opts.on "fold" then
      let (m', changed) := SmallAgg.runModule m
      if changed.isEmpty then m'
      else
        let facts : Facts := { boolSelect := wasm, useFacts := opts.on "facts" }
        { m' with funcs := m'.funcs.map fun f =>
            if changed.contains f.name then prune (foldFunc facts f).1 else f }
    else m
  Legalize.validate none m
  return (m, rs.flatMap (·.1.2), lg)

def optimizeWithLog (m : Module) (wasm : Bool := false) (opts : Options := {}) :
    Except String (Module × List Elision) := do
  let (m, l, _) ← optimizeFull m wasm opts
  return (m, l)

/-- `wasm` enables the wasm-only steps: flattening small scalar helpers (`inlineScalars`),
rewriting boolean-times-value products to selects and if-conversion (`ifConvert`). -/
def optimize (m : Module) (wasm : Bool := false) (opts : Options := {}) : Except String Module := do
  pure (← optimizeWithLog m wasm opts).1

/-- Legalization introduces constant limbs and shift cases. Fold those after splitting,
without re-running inlining or memory promotion on the target's relaxed instruction forms. -/
def cleanup (m : Module) (allowIdx64 : Bool := false) : Except String Module := do
  let fs := Par.parMap (fun f => prune (foldFunc {} f).1) m.funcs.toArray
  let m := { m with funcs := fs.toList }
  Legalize.validate m.target m (allowVec := true) (allowIdx64 := allowIdx64)
  return m

/-- Number of `trap` instructions left in a function, by reason (SPEC-v1 §12). -/
partial def trapSites (xs : List Inst) : List TrapReason := xs.flatMap fun i => match i with
  | .trap r _ => [r]
  | .block _ b | .loop _ b => trapSites b
  | .ite _ t e => trapSites t ++ trapSites e
  | .switch _ _ as d => as.flatMap (trapSites ·.2) ++ trapSites d
  | _ => []

end Clever.Flow.Optimize
