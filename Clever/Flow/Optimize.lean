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
import Clever.Flow.PostCheck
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
  /-- The kernels specialised to constants (`specialiseKernels`): `inlineBody` keeps their calls. -/
  kernels : Std.HashSet String := {}

/-- What the name of a kernel specialised to constants has after the kernel's own. -/
def kernelMark : String := "$with$"

/-- `inlineBody` copies a callee of at most this many instructions (`cost`), without loops. -/
def bodyLimit : Nat := 180

partial def containsLoop (xs : List Inst) : Bool := xs.any fun
  | .loop .. => true
  | .block _ b => containsLoop b
  | .ite _ t e => containsLoop t || containsLoop e
  | .switch _ _ as d => as.any (containsLoop ·.2) || containsLoop d
  | _ => false

/-- The functions `xs` calls directly, once per call. -/
partial def directCallees (xs : List Inst) : List String := xs.flatMap fun
  | .call .direct _ n _ => [n]
  | .block _ b | .loop _ b => directCallees b
  | .ite _ t e => directCallees t ++ directCallees e
  | .switch _ _ as d => as.flatMap (directCallees ·.2) ++ directCallees d
  | _ => []

/-- The parameters of `f` that are the length of a slice (`x_len` after the pointer `x`): a
constant there is the size of a view (`b.sub(p, 64)`), not a flag that selects code. -/
def sliceLens (f : Func) : List Nat :=
  let names := f.params.map fun p => ((f.locals.find? (·.id == p)).map (·.name)).getD ""
  (names.zip (names.drop 1)).zipIdx.filterMap fun ((x, y), i) =>
    if y == x ++ "_len" then some (i + 1) else none

def FuncIx.of (m : Module) : FuncIx :=
  { fns := m.funcs.foldl (fun h f => h.insertIfNew f.name f) {}
    mmio := m.funcs.filterMap fun g => if g.name.startsWith "Mmio$withWindow" then some g.name else none
    kernels := m.funcs.foldl (fun s g => if (g.name.splitOn kernelMark).length > 1 then s.insert g.name else s) {} }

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

/-- May the heuristic inliner copy `f`, a small function not marked `inline_`, into its caller? -/
def smallCallee (m : FuncIx) (keep : List String) (f : Func) : Bool :=
  -- never an intrinsic (v1 §8.1): the C printer replaces its body by the instruction
  -- nor the task lock and dispatch (SPEC-v3 §10.9 C5): the C printer gives the lock the
  -- runtime mutex and hands the dispatch to the runtime
  -- nor an atomic operation (SPEC-v3 §10.12): the C printer makes it one atomic step
  let lockName := f.name == "clv$dispatch" || f.name.startsWith "clv$atomic$" ||
    f.name == "clv$locked$lock" || f.name == "clv$locked$unlock" ||
    ["lock", "unlock", "waitid", "waitptr", "sigid", "sigptr", "waitstatus", "iokey"].any (f.name == "clv$sched$" ++ ·)
  -- nor the slow path of a Buf write (`clv$buf$reserve`: copy a shared block or grow
  -- it, SPEC-v3 §2.3): Lower already inlines its fast case (a unique block that fits),
  -- so a copy of the rest at every write only grows the caller, which LLVM then
  -- declines to inline (SPEC-v3 §17.11)
  let coldName := f.name == "clv$buf$reserve"
  -- nor a callee that calls a function of `keep` (`Options.inlineKeep`): the copy
  -- would keep those calls (`inlineAlways` has run), where the callee's own body has
  -- them inlined
  let keepAll := keep ++ m.mmio
  let partial_ := !keepAll.isEmpty && callsAny keepAll f.body
  -- nor a `@musttail` function (SPEC-v3 §6.13): the handlers of a threaded interpreter
  -- are jump targets, and copying one into another (and its successors into it) only
  -- multiplies the code by the number of handlers per level; LLVM decides as it likes
  f.hw.isNone && !f.noinline && !f.cold && !f.musttail && !lockName && !coldName && !partial_ &&
    cost f.body ≤ bodyLimit && f.paramTys.contains .ptr &&
    !hasStackOrLoop f.body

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
        if depth > 0 && !m.kernels.contains name && smallCallee m st.keep f && cost f.body ≤ st.budget then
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

/-- What `prune` knows of a function: how often each local is read, and, for each instruction
that may go when nothing reads what it writes, the number of its results still read and the
locals it reads (`defs`: the instructions that write a local). -/
structure PruneSt where
  uses : Array Nat
  defs : Array (List Nat)
  insts : Array (Nat × List LocalId) := #[]

/-- The results of an instruction that has no effect but them (primitives are pure and total). -/
def pureDsts? : Inst → Option (List LocalId)
  | .bin d .. | .not d .. | .zext d .. | .trunc d .. | .sext d .. | .mov d ..
  | .select d .. | .addr d .. | .dataAddr d .. => some [d]
  | .prim ds .. => some ds
  | _ => none

partial def pruneScan (st : PruneSt) (xs : List Inst) : PruneSt := xs.foldl (init := st) fun st i =>
  let use (st : PruneSt) (rs : List LocalId) : PruneSt :=
    { st with uses := rs.foldl (fun u r => u.modify r (· + 1)) st.uses }
  match i with
  | .block _ b | .loop _ b => pruneScan st b
  | .ite c t e => pruneScan (pruneScan (use st (reads [.ite c [] []])) t) e
  | .switch c w as d =>
    pruneScan (as.foldl (fun st a => pruneScan st a.2) (use st (reads [.switch c w [] []]))) d
  | i =>
    let rs := reads [i]
    let st := use st rs
    match pureDsts? i with
    | none => st
    | some ds =>
      let k := st.insts.size
      { st with insts := st.insts.push (ds.length, rs)
                defs := ds.foldl (fun m d => m.modify d (k :: ·)) st.defs }

partial def pruneBody (dead : LocalId → Bool) (xs : List Inst) : List Inst :=
  xs.filterMap fun i => match i with
  | .block l b => some (.block l (pruneBody dead b))
  | .loop l b => some (.loop l (pruneBody dead b))
  | .ite c t e => some (.ite c (pruneBody dead t) (pruneBody dead e))
  | .switch c w as d =>
    some (.switch c w (as.map fun (ks, b) => (ks, pruneBody dead b)) (pruneBody dead d))
  | i => match pureDsts? i with
    | some ds => if ds.all dead then none else some i
    | none => some i

/-- Remove dead scalar definitions, including pointer snapshots left by inlining: a definition
goes when nothing that stays reads it. One walk counts the reads, a worklist takes away those
of each definition that goes (so a chain of any length goes at once), and one walk rebuilds the
body; it is not walked again for every link of a chain. -/
def prune (f : Func) : Func := Id.run do
  let n := f.nextLocalId
  let st := pruneScan { uses := Array.replicate n 0, defs := Array.replicate n [] } f.body
  let mut uses := st.uses
  let mut insts := st.insts
  let mut work : Array LocalId := #[]
  let mut found := false
  for d in [0:n] do
    if uses[d]! == 0 && !st.defs[d]!.isEmpty then work := work.push d; found := true
  unless found do return f
  while !work.isEmpty do
    let d := work.back!
    work := work.pop
    for k in st.defs[d]! do
      let (left, rs) := insts[k]!
      insts := insts.set! k (left - 1, rs)
      if left == 1 then
        for r in rs do
          let u := uses[r]?.getD 0
          uses := uses.setIfInBounds r (u - 1)
          if u == 1 && !st.defs[r]!.isEmpty then work := work.push r
  let final := uses
  return { f with body := pruneBody (fun d => final[d]? == some 0) f.body }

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
  if opaqueBody f then return { direct := Validate.paramBit f.params.length - 1, writes := Validate.paramBit f.params.length - 1 }
  let insts := allInsts f.body #[]
  -- the parameters each local may point into (through `mov`, `addr`)
  let mut taint : Std.HashMap LocalId Nat := {}
  for (p, k) in f.params.zipIdx do taint := taint.insert p (taint.getD p 0 ||| Validate.paramBit k)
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
          | some km => km.testBit pos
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
  let infos := (Par.parMap (fun f => (f.name, keepInfo f)) m.funcs.toArray).toList
  let written := Task.spawn fun _ => closeParams infos fun i => i.direct ||| i.writes
  { kept := closeParams infos (·.direct)
    written := written.get }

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
          | some km => !km.testBit k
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
        | some wm => wm.testBit k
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
  /-- May `ByteLoop` put vectors into scalar loops? Off for the wasm routes when the program
  has no `Vec` of its own: such a module promises wasm MVP (SPEC-v1 §7.4). -/
  simd : Bool := true

/-- The phase names `--opt-off` accepts (SPEC-v2 §7.2). -/
def phases : List String := ["switch", "inline", "fold", "facts", "linear", "decide", "promote", "shadow", "expand", "sched"]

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
    if !SwitchFold.hasChain SwitchFold.minTests f.body then (f, false) else
    let g := SwitchFold.foldFunc f
    (g, g.body != f.body)) m.funcs.toArray
  let changed := rs.foldl (fun s (g, c) => if c then s.insert g.name else s) {}
  return ({ m with funcs := rs.toList.map (·.1) }, changed)

/-! ## Inline kernels with constant arguments

A *kernel* is an `inline fun` with a loop or of more than `bodyLimit` instructions.
`inlineAlways` puts it into a small caller `at(h, i) = kern(h, 97u8, true) +% h[i]` with its
constants, but the copies `inlineBody` makes of `at` are copies of the body `at` had *before*
that, and `inlineAlways` has run: they would call the shared kernel, with the constants as
run-time flags tested in its loops. Expanding the kernel in every copy instead has no bound: its
code and its stack arrays once per copy.

So the call goes to a function of its own, `kern$with$..(h, c, m) = kern(h, 97u8, true)`, one for each
kernel and set of constants. It is an `inline fun` too: `inlineAlways` expands both in `at`
itself, where the facts of `at` reach the kernel, and the kernel with its constants in
`kern$with$..`; a copy of `at` keeps one call of that specialised kernel, costs what `cost` says and
adds nothing to the stack frame it goes into. The new function holds a call and nothing else, so
the translation validator sees every expansion. -/

/-- The name of kernel `g` for the constants `cs` (parameter position, value). -/
def kernelName (g : String) (cs : List (Nat × Nat)) : String :=
  g ++ kernelMark ++ "_".intercalate (cs.map fun (i, v) => s!"{i}_{v}")

/-- `kernelName g cs`: `g` with the parameters in `cs` replaced by those constants. The signature
stays (`sret`, slices and their facts); the constant parameters are not read. -/
def kernelFor (g : Func) (cs : List (Nat × Operand)) (name : String) : Func :=
  let base := g.nextLocalId
  let rs : List Local := g.results.zipIdx.map fun (t, i) => { id := base + i, name := s!"r{i}", ty := t }
  let args : List Operand := g.params.zipIdx.map fun (p, i) => (cs.lookup i).getD (.local p)
  { g with
    name
    locals := g.locals.filter (fun l => g.params.contains l.id) ++ rs
    body := [.call .direct (rs.map (·.id)) g.name args, .ret (rs.map (.local ·.id))]
    export_ := none, loadBounds := [] }

/-- Send the calls of kernels with a constant argument (`sliceLens` aside) in the functions
`inlineBody` may copy to `kernelFor` the kernel, and add those functions to the module. An
`inline fun` that calls a kernel is one itself: the constants go through it. -/
partial def specialiseKernels (opts : Options) (m : Module) : Module := Id.run do
  let big (g : Func) : Bool := g.inline_ && (containsLoop g.body || cost g.body > bodyLimit)
  if !opts.on "inline" || !m.funcs.any big then return m
  let ix := FuncIx.of m
  let expanded (g : Func) : Bool := g.inline_ && g.hw.isNone && !g.noinline
  -- memoized; an `inline fun` is never recursive, `seen` cuts the rest
  let rec kernel (seen : List String) (g : Func) : StateM (Std.HashMap String Bool) Bool := do
    if !expanded g then return false
    if let some r := (← get).get? g.name then return r
    if seen.contains g.name then return false
    let mut r := big g
    if !r then
      for c in directCallees g.body do
        if let some h := ix.find? c then
          if ← kernel (g.name :: seen) h then r := true; break
    modify (·.insert g.name r)
    return r
  let called : Std.HashSet String := m.funcs.foldl (fun s f =>
    (directCallees f.body).foldl (·.insert ·) s) {}
  let mut memo : Std.HashMap String Bool := {}
  let mut made : Std.HashSet String := {}
  let mut fresh : Array Func := #[]
  let mut secret : List String := []
  let mut out : Array Func := #[]
  for f in m.funcs do
    let mut to : Std.HashSet String := {}
    if called.contains f.name && smallCallee ix opts.inlineKeep f then
      for c in directCallees f.body do
        if let some g := ix.find? c then
          let (k, memo') := (kernel [] g).run memo
          memo := memo'
          if k then to := to.insert c
    if to.isEmpty then
      out := out.push f
      continue
    let consts (c : String) (args : List Operand) : List (Nat × Operand × Nat) := match ix.find? c with
      | some g =>
        let cs := args.zipIdx.filterMap fun (a, i) => match a with
          | .imm _ v => some (i, a, v)
          | _ => none
        if to.contains c && cs.any (!(sliceLens g).contains ·.1) then cs else []
      | none => []
    let named (c : String) (cs : List (Nat × Operand × Nat)) : String :=
      kernelName c (cs.map fun (i, _, v) => (i, v))
    for (c, args) in callArgs f.body do
      let cs := consts c args
      let name := named c cs
      if let some g := ix.find? c then
        if !cs.isEmpty && !made.contains name then
          made := made.insert name
          fresh := fresh.push (kernelFor g (cs.map fun (i, a, _) => (i, a)) name)
          if m.secretFns.contains c then secret := name :: secret
    out := out.push { f with body := redirect (fun c args =>
      let cs := consts c args
      if cs.isEmpty then c else named c cs) f.body }
  if fresh.isEmpty then return m
  return { m with funcs := (out ++ fresh).toList, secretFns := m.secretFns ++ secret.reverse }
where
  callArgs (xs : List Inst) : List (String × List Operand) := xs.flatMap fun
    | .call .direct _ n args => [(n, args)]
    | .block _ b | .loop _ b => callArgs b
    | .ite _ t e => callArgs t ++ callArgs e
    | .switch _ _ as d => as.flatMap (callArgs ·.2) ++ callArgs d
    | _ => []
  redirect (to : String → List Operand → String) (xs : List Inst) : List Inst := xs.map fun
    | .call .direct ds n args => .call .direct ds (to n args) args
    | .block l b => .block l (redirect to b)
    | .loop l b => .loop l (redirect to b)
    | .ite c t e => .ite c (redirect to t) (redirect to e)
    | .switch c w as d => .switch c w (as.map fun (ks, b) => (ks, redirect to b)) (redirect to d)
    | i => i

/-- The module the per-function optimizer works on: `switchFoldModule`, then
`specialiseKernels`; with the functions the former changed. -/
def prepareModule (opts : Options) (m : Module) : Module × Std.HashSet String :=
  let (m, folded) := switchFoldModule opts m
  (specialiseKernels opts m, folded)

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

/-! ## Loop versioning and deferred sums (PERF-CG-12, PERF-CG-13)

An innermost loop that starts with a test `x ≥ L` (`L` the same in every iteration) and keeps
trap guards is copied once. The copy has no guards and runs only when a *preheader*, evaluated
once, shows that no guard can fire in any iteration; otherwise the original loop runs, so the
reason, the site and the order of a trap, and every effect before it, are the original's.

**The preheader** is made by walking the body with, for each local, its value when that is the
same in every iteration (`Val.inv`, recomputed in the preheader) and an upper bound over all
iterations (`Val.ub`). In the body after the test `x < L`, so `x ≤ L - 1` until `x` is written,
whatever its step. A bound of a sum or product is the sum or product of the bounds, with the
condition that it does not wrap; when it does not, the operation wraps in no iteration, which
is what the overflow guard of that very operation asks. A bounds guard `i ≥ n` never fires when
the bound of `i` is below the (invariant) `n`. All of it is in the width of the operation.

**What runs early.** Pure total operations may be computed in the preheader wherever they stand.
A load, or an operation with a precondition (a division, a shift), only if the first iteration
is certain to run it: at the top level of the body, before any other way out, and behind the
conditions of every guard before it (the preheader's `Stage`s are nested for this). A load is
invariant in a loop that writes no memory; in one that does, only the length of a `Buf`'s block
and the cell that holds the block's address are (`Cx.lenKept`, `Cx.cellKept`).

**Deferred sums.** A guard that cannot be discharged is the overflow check of a running sum,
`n := s + z; if (n < s) trap; s := n`. With no other guard left, no effect on memory, no other
way out and no other use of `s` in the loop, the copy adds the `z`s into a zero-based 64-bit
partial sum `p` and makes one check after the loop. The unsigned `z`s only make a sum grow, so
`s + p` passes the width exactly when some step would have. `p` itself cannot wrap: with
`z ≤ M`, the preheader requires the iteration count to be at most `(2^64 - 1) / M` (less the
room `s` needs when it is narrower than 64 bits). The copy may read elements the original would
not have reached, so there every load must be shown in bounds *by the preheader itself*
(`checkLoad`), not by whatever removed its guard: that proof may have used that the sum had not
overflowed. For the same reason such a loop has no division or shift by a variable, and no
assumption an earlier pass left.

Never applied to a function that handles secrets, nor to a GPU kernel. Like the other passes
after the translation validator, it is tested, not validated. -/
namespace LoopVersion

/-- What is known of a local at a point of the loop's body. -/
structure Val where
  /-- Its value in every iteration, as an operand of the preheader. -/
  inv : Option Operand := none
  /-- An upper bound over all iterations (same width), valid when none of the given
  preheader conditions is true. -/
  ub : Option (Operand × List LocalId) := none
  deriving Inhabited

/-- Preheader code, then the conditions that send the loop to its original. The next stage
runs only when all of them are false. -/
structure Stage where
  insts : Array Inst := #[]
  conds : List LocalId := []

/-- The running sum of a loop: `n := add w s z; o := ult w n _; if (o) trap r site; s := n`. -/
structure Acc where
  s : LocalId
  n : LocalId
  o : LocalId
  w : W
  z : Operand
  r : TrapReason
  site : Nat
  /-- How often these instructions read `s`. -/
  uses : Nat

/-- What is known of a function before its loops are walked. -/
structure FnInfo where
  ix : LocalIx
  extents : List (LocalId × Operand × Nat)
  bounds : Std.HashMap LocalId Nat
  params : List LocalId
  /-- Parameters whose memory nothing writes during the call: `&` borrows not in `aliased`. -/
  constParams : List LocalId
  allocas : Std.HashSet LocalId := {}
  /-- Locals that hold the address of a `Buf`'s block (the function loads its length). -/
  handles : Std.HashSet LocalId := {}

/-- The load of a block's length: only `Lower.lenOf` loads a word with this bound there. -/
def isLenLoad (bounds : Std.HashMap LocalId Nat) (d : LocalId) (w : W) (a : Addr) : Bool :=
  w == .w64 && a.index.isNone && a.offset == Heap.offLen && bounds.get? d == some Heap.maxCap

def FnInfo.of (f : Func) : FnInfo := Id.run do
  let mut r : FnInfo := { ix := LocalIx.of f, extents := f.extents, params := f.params,
                          bounds := Std.HashMap.ofList f.loadBounds,
                          constParams := f.readOnly.filter (!f.aliased.contains ·) }
  for i in allInsts f.body #[] do
    match i with
    | .alloca d .. => r := { r with allocas := r.allocas.insert d }
    | .load d w a@{ base := .local h, .. } =>
      if isLenLoad r.bounds d w a then r := { r with handles := r.handles.insert h }
    | _ => pure ()
  return r

/-- What stays the same during the walk of one loop. -/
structure Cx extends FnInfo where
  written : Std.HashSet LocalId
  /-- Where the loop writes memory: each instruction's address. -/
  stores : List Addr
  back : String
  checkElisions : Bool
  acc : Option Acc := none
  /-- The partial sum of `acc`. -/
  part : LocalId := 0
  /-- The body's own list (the increment of the counter is looked up in it). -/
  body : List Inst

/-- No length of a block changes in the loop. A write of the program goes to an element, a
stack object or a borrowed place, never to a block's header; Lower's own code changes a length
only by storing the word at `offLen` (the runtime helpers do too, but no loop with a call is
versioned). -/
def Cx.lenKept (cx : Cx) : Bool :=
  cx.stores.all fun a => a.index.isSome || a.offset != Heap.offLen

/-- No write of the loop reaches the memory at `base` (of a `Buf` variable's cell): `base` is
a stack object or a parameter nobody writes, and each write is into the elements of a block,
through a parameter, or into another stack object. -/
def Cx.cellKept (cx : Cx) (base : Operand) : Bool := Id.run do
  let .local c := base | return false
  unless cx.allocas.contains c || cx.constParams.contains c do return false
  return cx.stores.all fun a => match a.base with
    | .local q => q != c && (cx.params.contains q || cx.allocas.contains q ||
        (cx.handles.contains q && a.offset ≥ Heap.offData))
    | _ => false

structure St where
  locals : Array Local
  nextId : LocalId
  loadBounds : Array (LocalId × Nat)
  nextLabel : Nat := 0
  /-- Instructions copied so far in this function. -/
  grown : Nat := 0
  changed : Bool := false
  env : Std.HashMap LocalId Val := {}
  /-- `d ↦ d := op a b` while both operands hold what they held then. -/
  defs : Std.HashMap LocalId (BinOp × W × Operand × Operand) := {}
  nots : Std.HashMap LocalId Operand := {}
  /-- `h ↦` the invariant length of the heap block `h`. -/
  heapLen : Std.HashMap LocalId Operand := {}
  stages : Array Stage := #[]
  cur : Stage := {}
  /-- The loop's counter and its limit, once its test has been walked. -/
  head : Option (LocalId × W × Operand) := none
  /-- Code from here on may be skipped in the first iteration. -/
  exited : Bool := false
  guards : Nat := 0

/-- `failure`: this loop is not versioned (and what was allocated for it is forgotten). -/
abbrev M := ReaderT Cx (StateT St Option)

def fresh (ty : VTy) (name : String) (mutable : Bool := false) : M LocalId :=
  modifyGet fun s => (s.nextId, { s with
    locals := s.locals.push { id := s.nextId, name, ty, mutable }, nextId := s.nextId + 1 })

/-- Emit one preheader instruction defining a new temp. -/
def emit (ty : VTy) (name : String) (mk : LocalId → Inst) : M LocalId := do
  let d ← fresh ty name
  modify fun s => { s with cur := { s.cur with insts := s.cur.insts.push (mk d) } }
  return d

def require (cs : List LocalId) : M Unit :=
  modify fun s => { s with cur := { s.cur with conds := s.cur.conds ++ cs } }

def closeStage : M Unit :=
  modify fun s => { s with stages := s.stages.push s.cur, cur := {} }

def valOf (o : Operand) : M Val := do
  match o with
  | .imm .. => return { inv := some o, ub := some (o, []) }
  | .local id =>
    if let some v := (← get).env.get? id then return v
    -- a slot of the loop before its first write: whatever the last iteration left
    if (← read).written.contains id then return {}
    let isBv := ((← read).ix.findLocal? id).any (·.ty matches .bv _)
    return { inv := some o, ub := if isBv then some (o, []) else none }

/-- `d` is written: `v` is what is known of it now. -/
def define (d : LocalId) (v : Val) : M Unit := do
  let slot := ((← read).ix.findLocal? d).any (·.mutable)
  modify fun s =>
    let s := { s with env := s.env.insert d v, defs := s.defs.erase d, nots := s.nots.erase d,
                      heapLen := s.heapLen.erase d }
    if !slot then s else
    { s with defs := s.defs.filter fun _ (_, _, a, b) => !mentions d a && !mentions d b
             nots := s.nots.filter fun _ a => !mentions d a }

def tyOf (d : LocalId) : M VTy := do
  let some l := (← read).ix.findLocal? d | failure
  return l.ty

/-- The invariant value of every operand of `os`, if all have one. -/
def invs (os : List Operand) : M (Option (List Operand)) := do
  let vs ← os.mapM valOf
  return vs.mapM (·.inv)

/-- A bound of `a + b` from bounds of `a` and `b`, with the condition that it wraps. -/
def addBound (w : W) (a b : Operand × List LocalId) : M (Option (Operand × List LocalId)) := do
  let cs := a.2 ++ b.2
  match a.1, b.1 with
  | .imm _ x, .imm _ y => return if x + y ≤ w.mask then some (.imm w (x + y), cs) else none
  | x, .imm _ 0 | .imm _ 0, x => return some (x, cs)
  | x, y =>
    let d ← emit (.bv w) "lv_sum" (.bin · .add w x y)
    let c ← emit (.bv .w1) "lv_ovf" (.bin · .ult w (.local d) x)
    return some (.local d, cs ++ [c])

/-- A bound of `a * b`, with the condition that it wraps. -/
def mulBound (w : W) (a b : Operand × List LocalId) : M (Option (Operand × List LocalId)) := do
  if w.bits > 64 then return none
  let cs := a.2 ++ b.2
  match a.1, b.1 with
  | .imm _ x, .imm _ y => return if x * y ≤ w.mask then some (.imm w (x * y), cs) else none
  | _, .imm _ 0 | .imm _ 0, _ => return some (.imm w 0, cs)
  | x, .imm _ 1 | .imm _ 1, x => return some (x, cs)
  | x, y =>
    let d ← emit (.bv w) "lv_prod" (.bin · .mul w x y)
    let h ← emit (.bv w) "lv_hi" (.bin · .mulhiU w x y)
    let c ← emit (.bv .w1) "lv_ovf" (.bin · .ne w (.local h) (.imm w 0))
    return some (.local d, cs ++ [c])

/-- The conditions under which `a op l` (`uge` or `ugt`) is false in every iteration. -/
def belowBound (op : BinOp) (w : W) (a : Operand × List LocalId) (l : Operand) :
    M (Option (List LocalId)) := do
  match a.1, l with
  | .imm _ x, .imm _ y =>
    return if (if op == .uge then x < y else x ≤ y) then some a.2 else none
  | x, l => return some (a.2 ++ [← emit (.bv .w1) "lv_oob" (.bin · op w x l)])

def negCmp : BinOp → Option BinOp
  | .ult => some .uge | .uge => some .ult | .ule => some .ugt | .ugt => some .ule
  | .eq => some .ne | .ne => some .eq
  | _ => none

/-- `c` as a comparison (through `not`s). -/
partial def asCmp (c : LocalId) (truth : Bool := true) :
    M (Option (BinOp × W × Operand × Operand)) := do
  if let some (.local c') := (← get).nots.get? c then return ← asCmp c' !truth
  let some (op, w, a, b) := (← get).defs.get? c | return none
  return if truth then some (op, w, a, b) else (negCmp op).map (·, w, a, b)

/-- Preheader conditions that, all false, make `c` differ from `bad` in every iteration. -/
partial def never (c : LocalId) (bad : Bool) : M (Option (List LocalId)) := do
  match (← valOf (.local c)).inv with
  | some (.imm _ n) => return if (n != 0) == bad then none else some []
  | some (.local c') =>
    if bad then return some [c']
    return some [← emit (.bv .w1) "lv_not" (.bin · .eq .w1 (.local c') (.imm .w1 0))]
  | none => pure ()
  let some (op, w, a, b) ← asCmp c bad | return none
  if op == .or && w == .w1 then
    let (.local a, .local b) := (a, b) | return none
    let some ca ← never a true | return none
    let some cb ← never b true | return none
    return some (ca ++ cb)
  -- `n < s` (or `s > n`) after `n := s + z`: the sum wrapped
  let carry (n s : Operand) : M (Option (List LocalId)) := do
    let .local d := n | return none
    let some (.add, w', x, y) := (← get).defs.get? d | return none
    if w' != w || (s != x && s != y) then return none
    return (← valOf n).ub.map (·.2)
  -- the high half of a product is not 0: the product wrapped
  let high (h : Operand) : M (Option (List LocalId)) := do
    let .local d := h | return none
    let some (.mulhiU, w', x, y) := (← get).defs.get? d | return none
    let (some bx, some by_) := ((← valOf x).ub, (← valOf y).ub) | return none
    return (← mulBound w' bx by_).map (·.2)
  let below (op : BinOp) (x l : Operand) : M (Option (List LocalId)) := do
    let some l := (← valOf l).inv | return none
    let some bx := (← valOf x).ub | return none
    belowBound op w bx l
  match op, a, b with
  | .ne, h, .imm _ 0 | .ne, .imm _ 0, h => high h
  | .uge, x, l | .ule, l, x => below .uge x l
  | .ugt, x, y | .ult, y, x =>
    if let some cs ← carry y x then return some cs
    if y matches .imm _ 0 then if let some cs ← high x then return some cs
    below .ugt x y
  | _, _, _ => return none

/-- Operations whose result a backend may compute only under a precondition. -/
def partialOp : BinOp → Bool
  | .udiv | .urem | .sdiv | .srem | .shl | .lshr | .ashr => true
  | _ => false

/-- Is the precondition of `op _ b` plain from a constant `b`? -/
def constOk (op : BinOp) (w : W) (b : Operand) : Bool := match op, b with
  | .udiv, .imm _ n | .urem, .imm _ n => n != 0
  | .shl, .imm _ n | .lshr, .imm _ n | .ashr, .imm _ n => n < w.bits
  | _, _ => false

/-- A pure instruction writing `d`: computed in the preheader when its operands are
invariant (`ok`: it may be). -/
def pureInst (d : LocalId) (os : List Operand) (ok : Bool) (mk : LocalId → List Operand → Inst)
    (ub : M (Option (Operand × List LocalId)) := pure none) : M Unit := do
  let isBv := (← tyOf d) matches .bv _
  if ok then
    if let some os' ← invs os then
      let d' ← emit (← tyOf d) "lv_inv" (mk · os')
      define d { inv := some (.local d'), ub := if isBv then some (.local d', []) else none }
      return
  define d { ub := ← ub }

/-- The bound of `op a b` for operands that vary. -/
def binBound (op : BinOp) (w : W) (a b : Operand) : M (Option (Operand × List LocalId)) := do
  if op.isComparison then return some (.imm .w1 1, [])
  let ua := (← valOf a).ub
  let ub := (← valOf b).ub
  match op, ua, ub with
  | .add, some x, some y => addBound w x y
  | .mul, some x, some y => mulBound w x y
  -- the smaller operand bounds the result: a constant mask, else either one
  | .and, _, some y@(.imm .., _) => return some y
  | .and, some x, _ | .and, none, some x => return some x
  | .urem, _, some (.imm _ (m + 1), _) => return some (.imm w m, [])
  | .urem, _, _ =>
    -- below an invariant divisor, which is not 0 where the remainder is computed
    let some m := (← valOf b).inv | return none
    let z ← emit (.bv .w1) "lv_div0" (.bin · .eq w m (.imm w 0))
    return some (.local (← emit (.bv w) "lv_rem" (.bin · .sub w m (.imm w 1))), [z])
  | .udiv, some x, some (.imm _ (_ + 1), _) => return some x
  | .lshr, some x, some (.imm _ k, _) =>
    if k ≥ w.bits then return none
    match x.1 with
    | .imm _ n => return some (.imm w (n >>> k), x.2)
    | o => return some (.local (← emit (.bv w) "lv_shr" (.bin · .lshr w o (.imm w k))), x.2)
  | _, _, _ => return none

/-- The loop's test `if (c) leave`: from here on the counter is below the limit. -/
def loopHead (c : LocalId) : M Unit := do
  let some (op, w, a, b) ← asCmp c | failure
  let (x, l) ← match op with
    | .uge => pure (a, b)
    | .ule => pure (b, a)
    | _ => failure
  let .local x := x | failure
  -- a slot not written yet in this iteration: at the loop's entry, `x` is its first value
  unless (← read).written.contains x && !(← get).env.contains x do failure
  let some l := (← valOf l).inv | failure
  -- a loop of a few constant iterations is not worth a preheader
  if let .imm _ n := l then if n ≤ 8 then failure
  require [← emit (.bv .w1) "lv_empty" (.bin · .uge w (.local x) l)]
  closeStage
  let last ← match l with
    | .imm _ n => pure (Operand.imm w (n - 1))
    | l => .local <$> emit (.bv w) "lv_last" (.bin · .sub w l (.imm w 1))
  modify fun s => { s with env := s.env.insert x { ub := some (last, []) }, head := some (x, w, l) }

/-- In a loop whose sum is deferred: show, from the preheader alone, that the load at `a` is
in bounds in every iteration of the count the test gives. -/
def checkLoad (first : Bool) (w : W) (a : Addr) : M Unit := do
  let some base := (← valOf a.base).inv | failure
  let some i := a.index | if first then return else failure
  let some ui := (← valOf i).ub | failure
  let within (len : Operand) : M Unit := do
    let some cs ← belowBound .uge .w64 ui len | failure
    require cs
  -- the elements of a slice parameter
  if let .local p := base then
    if let some (_, len, stride) := (← read).extents.find? (·.1 == p) then
      if a.scale == stride && a.offset + w.bytes ≤ stride then
        let some len := (← valOf len).inv | failure
        return ← within len
  -- the elements of a heap block whose length the loop reads
  let .local h := a.base | failure
  let some len := (← get).heapLen.get? h | failure
  unless a.offset ≥ Heap.offData && a.offset - Heap.offData + w.bytes ≤ a.scale do failure
  within len

/-- The step of the deferred sum in the copy. -/
def accStep (acc : Acc) : M (List Inst) := do
  let some (x, .w64, l) := (← get).head | failure
  -- the counter goes up by one in every iteration, so there are `l - x` of them
  let body := (← read).body
  unless body.contains (.bin x .add .w64 (.local x) (.imm .w64 1)) &&
    (writes body).count x == 1 do failure
  let most ← match (← valOf acc.z).ub with
    | some (.imm _ n, []) => pure n
    | _ => if acc.w.bits < 64 then pure acc.w.mask else failure
  let room := W.w64.mask - (if acc.w.bits < 64 then acc.w.mask else 0)
  let maxTrips := room / max most 1
  unless (match l with | .imm _ n => n ≤ maxTrips | _ => false) || maxTrips ≥ W.w64.mask do
    let n ← emit (.bv .w64) "lv_trips" (.bin · .sub .w64 l (.local x))
    require [← emit (.bv .w1) "lv_many" (.bin · .ugt .w64 (.local n) (.imm .w64 maxTrips))]
  let p := (← read).part
  let (z, ext) ← match acc.z with
    | .imm _ n => pure (Operand.imm .w64 n, [])
    | z => if acc.w == .w64 then pure (z, []) else
        let e ← fresh (.bv .w64) "lv_wide"
        pure (.local e, [Inst.zext e acc.w .w64 z])
  define acc.s {}
  -- the original may trap here: what follows need not run in the first iteration
  modify fun s => { s with exited := true }
  return ext ++ [.bin p .add .w64 (.local p) z]

mutual

/-- Walk a sequence of the body: the copy's code for it. `top`: every iteration that gets
here runs it to its end. -/
partial def walk (top : Bool) (xs : List Inst) : M (List Inst) := do
  match xs with
  | [] => return []
  | i :: rest =>
    if let some acc := (← read).acc then
      if let .bin n .add .. := i then
        if n == acc.n then
          let ys ← accStep acc
          return ys ++ (← walk top (rest.drop 3))
    let ys ← step top rest.isEmpty i
    return ys ++ (← walk top rest)

/-- Leaving a nested sequence: nothing is known any more of what it wrote. -/
partial def nested (bodies : List (List Inst)) : M (List (List Inst)) := do
  let s0 ← get
  let mut out : Array (List Inst) := #[]
  for b in bodies do
    modify fun s => { s with env := s0.env, defs := s0.defs, nots := s0.nots, heapLen := s0.heapLen }
    out := out.push (← walk false b)
  modify fun s => { s with env := s0.env, defs := s0.defs, nots := s0.nots, heapLen := s0.heapLen }
  for b in bodies do
    for d in writes b do define d {}
  return out.toList

partial def step (top last : Bool) (i : Inst) : M (List Inst) := do
  let cx ← read
  let first := top && !(← get).exited
  match i with
  | .bin d op w a b =>
    if cx.acc.isSome && partialOp op && !constOk op w b then failure
    let val := binBound op w a b
    -- (`define` forgets what named `d`; an operation on `d` itself describes its old value)
    pureInst d [a, b] (!partialOp op || first || constOk op w b)
      (fun d os => .bin d op w (os.getD 0 a) (os.getD 1 b)) val
    if a != .local d && b != .local d then
      modify fun s => { s with defs := s.defs.insert d (op, w, a, b) }
    return [i]
  | .not d w a =>
    pureInst d [a] true fun d os => .not d w (os.getD 0 a)
    if w == .w1 && a != .local d then modify fun s => { s with nots := s.nots.insert d a }
    return [i]
  | .zext d fw tw a =>
    pureInst d [a] true (fun d os => .zext d fw tw (os.getD 0 a)) do
      match (← valOf a).ub with
      | some (.imm _ n, cs) => return some (.imm tw n, cs)
      | some (o, cs) => return some (.local (← emit (.bv tw) "lv_zx" (.zext · fw tw o)), cs)
      | none => return some (.imm tw fw.mask, [])
    return [i]
  | .trunc d fw tw a => pureInst d [a] true fun d os => .trunc d fw tw (os.getD 0 a)
                        return [i]
  | .sext d fw tw a => pureInst d [a] true fun d os => .sext d fw tw (os.getD 0 a)
                       return [i]
  | .select d ty c a b =>
    pureInst d [c, a, b] true fun d os => .select d ty (os.getD 0 c) (os.getD 1 a) (os.getD 2 b)
    return [i]
  | .mov d a => define d (← valOf a); return [i]
  | .dataAddr d n => pureInst d [] true fun d _ => .dataAddr d n
                     return [i]
  | .addr d a =>
    pureInst d (addrReads a) true fun d os =>
      .addr d { a with base := os.getD 0 a.base, index := a.index.map fun x => os.getD 1 x }
    return [i]
  | .load d w a =>
    if cx.acc.isSome then checkLoad first w a
    let isLen := isLenLoad cx.bounds d w a
    let kept := cx.stores.isEmpty || (isLen && cx.lenKept) || (a.index.isNone && cx.cellKept a.base)
    pureInst d (addrReads a) (first && kept) fun d os =>
      .load d w { a with base := os.getD 0 a.base, index := a.index.map fun x => os.getD 1 x }
    if let some (.local d') := (← valOf (.local d)).inv then
      if let some hi := cx.bounds.get? d then
        modify fun s => { s with loadBounds := s.loadBounds.push (d', hi) }
        if let .local h := a.base then
          if isLen then
            modify fun s => { s with heapLen := s.heapLen.insert h (.local d') }
    return [i]
  | .vload d .. => if cx.acc.isSome then failure
                   define d {}; return [i]
  | .prim ds .. => for d in ds do define d {}
                   return [i]
  | .assume .. => if cx.acc.isSome then failure
                  return [i]
  | .store .. | .vstore .. | .memcpy .. | .memset .. | .copyBytes .. | .fillBytes .. =>
    if cx.acc.isSome then failure
    return [i]
  | .brIf (.local c) _ =>
    if top && (← get).head.isNone then loopHead c else
      if cx.acc.isSome then failure
      modify fun s => { s with exited := true }
    return [i]
  | .br l =>
    unless top && last && l == cx.back do
      if cx.acc.isSome then failure
      modify fun s => { s with exited := true }
    return [i]
  | .ret _ =>
    if cx.acc.isSome then failure
    modify fun s => { s with exited := true }
    return [i]
  | .ite (.local c) [.trap ..] [] => guard i c true
  | .ite (.local c) [] [.trap ..] => guard i c false
  | .ite c t e =>
    let [t', e'] ← nested [t, e] | failure
    return [.ite c t' e']
  | .switch c w as d =>
    let bs ← nested (as.map (·.2) ++ [d])
    return [.switch c w ((as.map (·.1)).zip bs.dropLast) (bs.getLastD [])]
  | .block l b =>
    let [b'] ← nested [b] | failure
    return [.block l b']
  -- a call, a nested loop, a heap operation, a bare trap: not this kind of loop
  | _ => failure

/-- A guard that traps when `c` is `bad`: gone from the copy, on the preheader's conditions. -/
partial def guard (i : Inst) (c : LocalId) (bad : Bool) : M (List Inst) := do
  let some cs ← never c bad | failure
  require cs
  modify fun s => { s with guards := s.guards + 1 }
  -- what the preheader computes from here on, it computes only if this guard never fires
  closeStage
  if !(← read).checkElisions then return []
  -- `--check-elisions` (SPEC-v2 §1.7): kept as a checked assumption
  let site := match i with
    | .ite _ [.trap _ k] _ | .ite _ _ [.trap _ k] => k
    | _ => 0
  let a := Inst.assume (.imm .w1 0) s!"elided: site {site}"
  return [if bad then .ite (.local c) [a] [] else .ite (.local c) [] [a]]

end

/-- The running sums of `xs` (`Acc`), outside nested loops. -/
partial def sums (ix : LocalIx) (xs : List Inst) : List Acc :=
  match xs with
  | [] => []
  | .bin n .add w x y :: rest@(.bin o .ult w' (.local n') x' ::
      .ite (.local o') [.trap r k] [] :: .mov s (.local n'') :: _) =>
    let slot (d : LocalId) : Bool := (ix.findLocal? d).any (·.mutable)
    let uses := if x' == .local s then 2 else 1
    let here := if w' != w || n' != n || n'' != n || o' != o || (x' != x && x' != y) ||
        w.bits > 64 || !slot s || slot n || slot o then none else
      if x == .local s then some { s, n, o, w, z := y, r, site := k, uses : Acc }
      else if y == .local s then some { s, n, o, w, z := x, r, site := k, uses } else none
    here.toList ++ sums ix rest
  | .ite _ t e :: rest => sums ix t ++ sums ix e ++ sums ix rest
  | _ :: rest => sums ix rest

/-- `s`, `n` and `o` appear in the loop only where the sum itself names them. -/
def Acc.alone (a : Acc) (body : List Inst) : Bool :=
  let rs := reads body
  rs.count a.s == a.uses && rs.count a.n == 2 && rs.count a.o == 1 && (writes body).count a.s == 1

/-- The preheader's code without what no condition needs. -/
def dropUnused (stages : Array Stage) : Array Stage := Id.run do
  let mut live : Std.HashSet LocalId := {}
  let mut out : Array Stage := #[]
  for st in stages.reverse do
    for c in st.conds do live := live.insert c
    let mut kept : Array Inst := #[]
    for i in st.insts.reverse do
      if (writes [i]).any live.contains then
        kept := kept.push i
        for r in reads [i] do live := live.insert r
    out := out.push { st with insts := kept.reverse }
  return out.reverse

/-- The labels `xs` defines. -/
partial def labels (xs : List Inst) : List String := xs.flatMap fun
  | .block l b | .loop l b => l :: labels b
  | .ite _ t e => labels t ++ labels e
  | .switch _ _ as d => as.flatMap (labels ·.2) ++ labels d
  | _ => []

/-- The versioned form of `block exit [loop back body]`. -/
def version (exit back : String) (body : List Inst) : M (List Inst) := do
  let cx ← read
  let copy ← walk true body
  closeStage
  if (← get).head.isNone || ((← get).guards == 0 && cx.acc.isNone) then failure
  -- the copy: its own temps (each is written by one instruction) and labels
  let k ← modifyGet fun s => (s.nextLabel, { s with nextLabel := s.nextLabel + 1 })
  let mut ids : Std.HashMap LocalId LocalId := {}
  for d in writes copy do
    let some l := cx.ix.findLocal? d | continue
    if l.mutable || ids.contains d then continue
    let d' ← fresh l.ty l.name
    ids := ids.insert d d'
    if let some hi := cx.bounds.get? d then
      modify fun s => { s with loadBounds := s.loadBounds.push (d', hi) }
  let loop := Inst.block exit [.loop back copy]
  let own : Std.HashSet String := (labels [loop]).foldl (·.insert ·) {}
  let fast := rename (fun d => ids.getD d d) (fun l => if own.contains l then s!"{l}_lv{k}" else l) [loop]
  -- the one check of a deferred sum
  let (pre, post) ← match cx.acc with
    | none => pure ([], [])
    | some a =>
      let p := cx.part
      let n ← fresh (.bv .w64) "lv_total"
      let o ← fresh (.bv .w1) "lv_ovf"
      let check := Inst.ite (.local o) [.trap a.r a.site] []
      let post ← if a.w == .w64 then
          pure [.bin n .add .w64 (.local a.s) (.local p), .bin o .ult .w64 (.local n) (.local a.s),
                check, .mov a.s (.local n)]
        else do
          let s64 ← fresh (.bv .w64) "lv_wide"
          pure [.zext s64 a.w .w64 (.local a.s), .bin n .add .w64 (.local s64) (.local p),
                .bin o .ugt .w64 (.local n) (.imm .w64 a.w.mask), check,
                .trunc a.s .w64 a.w (.local n)]
      pure ([Inst.mov p (.imm .w64 0)], post)
  let ok ← fresh (.bv .w1) "lv_ok" (mutable := true)
  let mut code : List Inst := [.mov ok (.imm .w1 1)]
  -- (a condition is tested once, by the first stage that has it)
  let mut tested : List LocalId := []
  let mut stages : Array Stage := #[]
  for st in dropUnused (← get).stages do
    let cs := st.conds.eraseDups.filter (!tested.contains ·)
    stages := stages.push { st with conds := cs }
    tested := cs ++ tested
  for st in stages.reverse do
    match st.conds with
    | [] => code := st.insts.toList ++ code
    | c :: cs =>
      let mut any := c
      let mut ors : Array Inst := #[]
      for c in cs do
        let d ← fresh (.bv .w1) "lv_bad"
        ors := ors.push (.bin d .or .w1 (.local any) (.local c))
        any := d
      code := st.insts.toList ++ ors.toList ++ [.ite (.local any) [] code]
  return [.mov ok (.imm .w1 0)] ++ code ++
    [.ite (.local ok) (pre ++ fast ++ post) [.block exit [.loop back body]]]

partial def hasLoop (xs : List Inst) : Bool := xs.any fun
  | .loop .. => true
  | .block _ b => hasLoop b
  | .ite _ t e => hasLoop t || hasLoop e
  | .switch _ _ as d => as.any (hasLoop ·.2) || hasLoop d
  | _ => false

/-- The addresses `xs` writes to. -/
partial def stores (xs : List Inst) : List Addr := xs.flatMap fun
  | .store _ a _ | .vstore _ _ a _ | .memcpy a .. | .memset a .. | .copyBytes a .. | .fillBytes a .. => [a]
  | .block _ b | .loop _ b => stores b
  | .ite _ t e => stores t ++ stores e
  | .switch _ _ as d => as.flatMap (stores ·.2) ++ stores d
  | _ => []

/-- The largest loop body copied, and the most copied in one function (`cost`). -/
def maxBody : Nat := 200
def maxGrowth : Nat := 800

/-- Version one innermost loop, if it can be. -/
def loop? (fn : FnInfo) (checkElisions : Bool)
    (exit back : String) (body : List Inst) (s : St) : Option (List Inst × St) := do
  let size := cost body
  if (siteIds body).isEmpty || size > maxBody || s.grown + size > maxGrowth then none
  let s0 : St := { locals := s.locals, nextId := s.nextId, loadBounds := s.loadBounds,
                   nextLabel := s.nextLabel, grown := s.grown + size, changed := true }
  let cx : Cx := { fn with back, checkElisions, body, stores := stores body,
                           written := (writes body).foldl (·.insert ·) {} }
  if let some r := (version exit back body).run cx |>.run s0 then return r
  unless cx.stores.isEmpty do none
  let [acc] := (sums fn.ix body).filter (·.alone body) | none
  let run : M (List Inst) := do
    let part ← fresh (.bv .w64) "lv_part" (mutable := true)
    withReader ({ · with acc := some acc, part }) (version exit back body)
  run.run cx |>.run s0

partial def walkBody (fn : FnInfo) (ce : Bool)
    (xs : List Inst) : StateM St (List Inst) := do
  let mut out : Array Inst := #[]
  for i in xs do
    match i with
    | .block exit [.loop back body] =>
      if hasLoop body then
        out := out.push (.block exit [.loop back (← walkBody fn ce body)])
      else match loop? fn ce exit back body (← get) with
        | some (ys, s) => set s; out := out ++ ys.toArray
        | none => out := out.push i
    | .block l b => out := out.push (.block l (← walkBody fn ce b))
    | .loop l b => out := out.push (.loop l (← walkBody fn ce b))
    | .ite c t e =>
      -- `CoWHoist` has versioned this loop: its second arm is the original, one is enough
      let done := t matches [.block _ [.loop ..]] && e matches [.block _ [.loop ..]]
      let t ← walkBody fn ce t
      out := out.push (.ite c t (← if done then pure e else walkBody fn ce e))
    | .switch c w as d =>
      let as' ← as.mapM fun (ks, b) => do pure (ks, ← walkBody fn ce b)
      out := out.push (.switch c w as' (← walkBody fn ce d))
    | i => out := out.push i
  return out.toList

/-- Version the innermost loops of `f`. -/
def runFunc (isSecret checkElisions : Bool) (f : Func) : Func × Bool :=
  if isSecret || !f.secretParams.isEmpty || f.name.startsWith "gpu$" ||
      !(hasLoop f.body && !(siteIds f.body).isEmpty) then (f, false) else
  let (body, st) := (walkBody (FnInfo.of f) checkElisions f.body).run
    { locals := f.locals.toArray, nextId := f.nextLocalId, loadBounds := f.loadBounds.toArray }
  if !st.changed then (f, false) else
  ({ f with body, locals := st.locals.toList, loadBounds := st.loadBounds.toList }, true)

end LoopVersion

/-- `f` without its ghost blocks (`stripGhost`): the form a backend may print. -/
def withoutGhost (f : Func) : Func := { f with body := stripGhost f.body }

/-- May `inlineAlways` or `inlineBody` copy `g` into a caller? Every condition the two put on
`g` itself, and none that depends on the caller or the budget, so it is true whenever either
copies `g`. Where it is false, `optimizeFunc` of a caller reads no more of `g` than its
signature, its flags, its parameter sets and `PushStrip.isPureFunc` (`Flow.Cache` keys on
this: a change of a condition here or in the inliners belongs in both). -/
def mayCopy (opts : Options) (g : Func) : Bool :=
  g.hw.isNone && !g.noinline &&
    (g.inline_ || (opts.on "inline" && !g.cold && !g.musttail && g.paramTys.contains .ptr &&
      !hasStackOrLoop g.body && cost g.body ≤ bodyLimit))

/-- Optimize one function of `m`, a module `prepareModule` has been over (`folded`: the
functions `switchFoldModule` changed). -/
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
  let engine (branches : Bool) : Linear.Result × Option Linear.Result :=
    if opts.linear && opts.on "linear" then
      Linear.runBoth f opts.checkElisions (branches := branches)
    else ({ func := f, removed := [], kept := [], errors := [] }, none)
  let clean (f : Func) : (Func × List Elision) × List Nat :=
    let ((f, l), a) := foldFunc facts (withoutGhost f)
    let f := prune f
    ((if opts.on "fold" then dropZeroFills f else f, l), a)
  -- the callees the validator expands again are the ones copied: it needs no other function
  -- (a call its log names that is not among them is an error there)
  let callees : Module := { m with funcs := copied.filterMap ix.find? }
  let verdict (r : Linear.Result) (g : Func) : Validate.Verdict := { Validate.verdict pre0 pre g { cert, linSites := r.removed.map (·.1), module := some callees, inlAlways, inlBody, kept := vkept.kept, written := vkept.written, shadows, shadowHeads } opts.tvLog with switchFold := folded.contains f.name || copied.any folded.contains }
  -- the branches the engine decided, each by a checked certificate like a guard it removed. The
  -- validator checks this step apart from the ones before it: from the function with the
  -- branches still there, each behind a guard that says what the engine found
  -- (`Linear.guardDecided`), which counts as a guard removed by the engine. A function it
  -- rejects keeps its branches, and so does one where the folder needs what a branch says to
  -- remove a check the engine kept; the engine then walks every arm
  let (r, everyArm?) := engine (opts.on "decide")
  let taken : Option (((Func × List Elision) × List Nat) × List Validate.Verdict) :=
    if r.decided == 0 || !opts.on "decide" then none else
      let (d, ks) := Linear.guardDecided sites.size r.func
      let g := clean (Linear.takeDecided opts.checkElisions d)
      let left (f : Func) : List Nat := siteIds (clean (Linear.dropDecided f)).1.1.body
      if !(r.full.all fun f => (siteIds g.1.1.body).all (left f).contains) then none
      else if !opts.validate then some (g, []) else
        let d := withoutGhost (Linear.dropDecided d)
        let vd := Validate.verdict d d g.1.1 { linSites := ks, kept := vkept.kept, written := vkept.written }
        if !vd.ok then none else
        let v := verdict r (withoutGhost (Linear.dropDecided r.func))
        if v.ok && v.inlining then
          let linRechecked := v.linRechecked ++ vd.linRechecked
          let linAssumed := v.linAssumed ++ vd.linAssumed
          some (g, [{ v with linRechecked, linAssumed, why := Validate.linearNote linRechecked linAssumed, steps := v.steps + vd.steps }])
        else none
  let (r, ((f, l3), a3), tv) := match taken with
    | some g => (r, g)
    | none =>
      let r := if r.decided > 0 && opts.on "decide" then everyArm?.getD (engine false).1 else r
      let g := clean (Linear.dropDecided r.func)
      (r, g, if opts.validate then [verdict r g.1.1] else [])
  let ll : List Elision := r.removed.map fun (_, reason, n) =>
    { func := f.name, reason, by_ := s!"linear ({n} facts, certificate checked)" }
  let lg : LinearLog := { kept := r.kept.map fun (k, kp) => (f.name, k, kp), errors := r.errors }
  let ls := l1 ++ l2 ++ ll ++ l3
  let tvRejected := tv.any fun v => !v.ok || !v.inlining
  if tvRejected && !opts.tvStrict then
    -- `pre0` was taken before any pass, so its ghost code goes here: its `assume`s (a measure
    -- probe states what is still to be proved) would be undefined behaviour in C and LLVM
    return (((withoutGhost pre0, []), { errors := lg.errors, tv }), sites)
  let lg := { lg with always := (a1 ++ a2 ++ a3).map (f.name, ·), tv }
  -- Post-TV structural & strength-reduction passes (PERF-CG-05, 06, 07, 12, 13, 14):
  -- Preserve exact semantics, `--tv=strict`, `@noabort`, and `Secret<T>` CT. The validator
  -- relates loops one to one, so what it can say of these is `PostCheck`, below.
  let validated := (f, ls, lg)
  let (f, ls, lg) := if opts.on "fold" then
      let (f, c14) := reduceU128Mod f
      let (f, c05) := CoWHoist.runFunc f
      let (f, c06) := PushStrip.runFunc ix.find? f
      let (f, c07) := if !wasm && opts.simd then ByteLoop.runFunc (isSecretFunc m f.name) f else (f, false)
      let (f, ls, lg) := if c14 || c05 || c06 || c07 then
          let ((f, lp), ap) := foldFunc facts f
          (prune f, ls ++ lp, { lg with always := lg.always ++ ap.map (f.name, ·) })
        else (f, ls, lg)
      -- last: it wants the guards and the moves the passes above leave behind folded. What the
      -- folder settles in the copy or its preheader is no removed (or failing) source check
      let (f, c12) := LoopVersion.runFunc (isSecretFunc m f.name) opts.checkElisions f
      let (f, ls, lg) := if c12 then (prune (foldFunc facts f).1.1, ls, lg) else (f, ls, lg)
      if !opts.validate || !(c14 || c05 || c06 || c07 || c12) then (f, ls, lg) else
      match PostCheck.check validated.1 f with
      | .ok _ => (f, ls, lg)
      | .error e =>
        if opts.tvStrict then (f, ls, { lg with errors := lg.errors ++
          [s!"translation validation: {f.name}: after the loop passes: {e}"] })
        else validated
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
  let (m, folded) := prepareModule opts m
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
  let m ← if !opts.on "fold" then pure m else
      let (m', changed) := SmallAgg.runModule m
      let bad := if !opts.validate then none else (m.funcs.zip m'.funcs).findSome? fun (f, g) =>
        if !changed.contains g.name then none else
        match PostCheck.check f g with
        | .ok _ => none
        | .error e => some s!"translation validation: {g.name}: after SmallAgg: {e}"
      if let some e := bad then
        if opts.tvStrict then throw e else pure m
      else if changed.isEmpty then pure m'
      else
        let facts : Facts := { boolSelect := wasm, useFacts := opts.on "facts" }
        pure { m' with funcs := m'.funcs.map fun f =>
            if changed.contains f.name then prune (foldFunc facts f).1 else f }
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
