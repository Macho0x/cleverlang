import Clever.Flow.Optimize
import Clever.Flow.Sched
import Clever.Flow.CallGraph
import Clever.Flow.Serial
import Clever.Hash.Fast
import Clever.Par

/-!
# Clever.Flow.Cache — the per-function cache of the Flow optimizer

Owner: `packages` (build system). On large programs most of `clever c` is
`Optimize.optimizeFunc` (inlining, folding, the linear fact engine, promotion, the
translation validator). `optimizeFunc` is a function of

* the function itself;
* the functions it may copy into itself (`Optimize.mayCopy`), whole, and theirs in turn;
* of every other function it or those call, only what the optimizer reads of a callee it does
  not copy (`summaryBytes`): signature, flags, parameter sets, whether it is pure;
* the module-wide parameter analyses (`Optimize.paramSets`, `Validate.paramUse`) of those;
* the trap sites the cone references (inlining clones them), the imports and limits;
* the options and the compiler itself;
* and the length of the module's site table when it runs (new sites are appended there).

So a function's **key** is a hash of all of those except the last: the functions are hashed as
a Merkle DAG over the strongly connected components of the *copy* graph (the calls of
functions that may be copied; each component's hash covers its members' encodings, the
summaries of the other functions they call and the hashes of the components they copy from), every function's encoding numbers the sites *it* references locally
(`Serial.encodeFunc`), and the compiler binary's hash and the options prefix every key. An
edit to the body of a function that is never copied changes its own key alone (its callers'
only if its summary changes), one to a function that may be copied also the keys of those
that could copy it; a function added elsewhere (which renumbers the module's sites) changes no
key.

An **entry** stores the optimized function with its trap sites split into two kinds: sites
of the input function (by local index) and sites the optimizer appended (by index from the
table's length when it ran). Each appended site is stored as a *derivation*: inlining copies
a site and appends the callee to its inlining chain (`Optimize.cloneSites`), so each is "site
S of function G (or appended site j) with callee C appended". Replaying an entry rebuilds the
appended sites from the current module's sites, so positions and texts (which are not in the
key) are always the current ones, and the result is exactly what `optimizeFunc` returns.

Before an entry is written it is decoded again against the same state and compared with the
function and sites `optimizeFunc` produced; an entry that does not reproduce them exactly is
not written. A function whose optimization logged an internal error is never cached.

With `sched` the entry holds the function *after* the scheduler (`Flow.Sched`, which the
caller then leaves out): scheduling reads only the function and the module's `@hw` names
(part of every key), moves no trap site in or out and never looks at a site's number, so a
hit skips the scheduler and its validator as well.

What a hit skips: the elision log and the linear engine's log of that function (used by the
warnings and the trust report, which the cached build paths do not print).
-/

namespace Clever.Flow.Cache

open Clever.Flow
open Clever.Flow.Serial

/-- Statistics of one cached optimization. -/
structure Stats where
  funcs  : Nat := 0
  hits   : Nat := 0
  misses : Nat := 0
  stored : Nat := 0
  /-- The functions that were optimized (no usable entry). -/
  missed : Std.HashSet String := {}
  deriving Repr, Inhabited

/-- The trap sites `f` references, ascending: local index `i` is the `i`-th. -/
def localSites (f : Func) : Array Nat :=
  ((siteIds f.body).toArray.qsort (· < ·))

/-- Absolute site ↦ local index. -/
def localIndex (tbl : Array Nat) : Std.HashMap Nat Nat :=
  tbl.zipIdx.foldl (fun h (k, i) => h.insert k i) {}

/-- Tarjan: the strongly connected components of the call graph, callees before callers. -/
structure TSt where
  next    : Nat := 0
  num     : Std.HashMap String Nat := {}
  low     : Std.HashMap String Nat := {}
  stack   : List String := []
  onStack : Std.HashSet String := {}
  comps   : Array (List String) := #[]

partial def visit (succ : Std.HashMap String (List String)) (v : String) : StateM TSt Unit := do
  let n := (← get).next
  modify fun s => { s with next := n + 1, num := s.num.insert v n, low := s.low.insert v n,
                           stack := v :: s.stack, onStack := s.onStack.insert v }
  for w in succ.getD v [] do
    unless succ.contains w do continue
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
    set { s with stack := s.stack.drop (comp.length + 1),
                 onStack := (v :: comp).foldl (·.erase ·) s.onStack,
                 comps := s.comps.push (v :: comp) }

def sccs (m : Module) (succ : Std.HashMap String (List String)) : Array (List String) :=
  let go : StateM TSt Unit := m.funcs.forM fun f => do
    unless (← get).num.contains f.name do visit succ f.name
  (go.run {}).2.comps

/-- Everything an optimized function is keyed by, computed once per module. -/
structure Prep where
  m      : Module
  wasm   : Bool
  opts   : Optimize.Options
  kept   : Optimize.ParamSets
  vkept  : Validate.ParamUse
  /-- The functions `switchFoldModule` changed (`m` is the module after `prepareModule`). -/
  folded : Std.HashSet String
  ix     : Optimize.FuncIx
  /-- Key of each function, in `m.funcs` order. -/
  keys   : Array String
  prims  : Std.HashMap String Prim
  /-- Entries hold scheduled functions; `hw` is `Sched.hwFuncsOf m`. -/
  sched  : Bool := false
  hw     : Std.HashSet String := {}

def optionsText (o : Optimize.Options) : String :=
  s!"ce={o.checkElisions} lin={o.linear} sched={o.sched} off={o.off} seed={o.seed} cap={o.inlineCap} keep={o.inlineKeep} dbg={o.debugLines} simd={o.simd} tv={o.validate}/{o.tvStrict}/{o.tvLog}"

/-- The bytes of one function for its key: its encoding with locally numbered sites, the
reason and inlining chain of each of those sites, and its parameter analyses. -/
def selfBytes (p : Optimize.ParamSets) (v : Validate.ParamUse) (sites : Array Site) (f : Func) :
    ByteArray := Id.run do
  let tbl := localSites f
  let ix := localIndex tbl
  let mut b := encodeFunc (fun k => ix.getD k 0) f
  for k in tbl do
    let s := sites[k]?.getD {}
    b := b.push (trapIdx s.reason).toUInt8
    b := pushList b s.inlinedAt pushStr
  b := pushNat b (p.kept.getD f.name 0)
  b := pushNat b (p.written.getD f.name 0)
  b := pushNat b (v.kept.getD f.name 0)
  b := pushNat b (v.written.getD f.name 0)
  return b

/-- What the optimizer reads of a callee `g` it does not copy: the flags `Optimize.mayCopy`
and the inliners test, the signature, the parameter sets (`shadowCert`, the validator) and
`PushStrip.isPureFunc`. -/
def summaryBytes (p : Optimize.ParamSets) (v : Validate.ParamUse) (g : Func) : ByteArray := Id.run do
  let mut b := pushStr .empty g.name
  b := pushList b g.paramTys pushTy
  b := pushList b g.results pushTy
  b := pushIds b g.params
  b := pushIds b g.readOnly
  b := pushIds b g.aliased
  for x in [g.hw.isSome, g.sret, g.inline_, g.noinline, g.cold, g.alwaysInline, g.musttail,
      g.preserveNone, PushStrip.isPureFunc (fun _ => some g) g.name] do
    b := pushBool b x
  b := pushNat b (p.kept.getD g.name 0)
  b := pushNat b (p.written.getD g.name 0)
  b := pushNat b (v.kept.getD g.name 0)
  b := pushNat b (v.written.getD g.name 0)
  return b

/-- The primitives the optimizer adds to a function that had none of them (`Flow.ByteLoop`):
the module's own table cannot decode them. (An entry that does not decode is not stored.) -/
def optimizerPrims : List Prim :=
  [.vec (.bin .eq .w8 16), .vec (.bin .xor .w8 16), .vec (.not .w8 16), .vec (.splat .w8 16),
   .vec (.reduce .mask .w8 16), .vec (.reduce .any .w8 16), .scalar (.ctz .w64)]

/-- Keys for every function of `m` (the module `optimizeFull` optimizes, after
`inlineScalars` for wasm and `prepareModule`). `compiler` identifies the compiler binary. -/
def prepare (m0 : Module) (wasm : Bool) (opts : Optimize.Options) (compiler : String)
    (sched : Bool := false) : Prep := Id.run do
  let m := if wasm then Optimize.inlineScalars m0 else m0
  let (m, folded) := Optimize.prepareModule opts m
  -- the whole-module analyses, beside each other
  let keptT := Task.spawn fun _ =>
    if opts.on "shadow" then Optimize.paramSets m else ({} : Optimize.ParamSets)
  let vkeptT := Task.spawn fun _ =>
    if opts.validate then Validate.paramUse m else ({} : Validate.ParamUse)
  let primsT := Task.spawn fun _ => optimizerPrims.foldl (fun h p => h.insert (primText p) p) (primTable m.funcs)
  let ixT := Task.spawn fun _ => Optimize.FuncIx.of m
  let fs := m.funcs.toArray
  -- the call and copy graphs, in a task beside the hashes
  let graphT := Task.spawn fun _ =>
    let per := Par.parMap (fun f => ((CallGraph.callees f).eraseDups, Optimize.mayCopy opts f)) fs
    let calls : Std.HashMap String (List String) :=
      (fs.zip per).foldl (fun h (f, gs, _) => h.insert f.name gs) {}
    let copyable : Std.HashSet String :=
      (fs.zip per).foldl (fun h (f, _, c) => if c then h.insert f.name else h) {}
    let copies : Std.HashMap String (List String) :=
      calls.fold (fun h f gs => h.insert f (gs.filter copyable.contains)) {}
    (calls, copyable, sccs m copies)
  let kept := keptT.get
  let vkept := vkeptT.get
  -- each function's own hash, in parallel tasks
  let hs := Par.parMap (fun f => Hash.Fast.hexBytes (selfBytes kept vkept m.sites f)) fs
  let selfH : Std.HashMap String String := (fs.zip hs).foldl (fun h (f, x) => h.insert f.name x) {}
  let summary : Std.HashMap String String :=
    (fs.zip (Par.parMap (fun g => Hash.Fast.hexBytes (summaryBytes kept vkept g)) fs)).foldl
      (fun h (g, x) => h.insert g.name x) {}
  let (calls, copyable, comps) := graphT.get
  -- components come callees first, so each one's callees are hashed already
  let mut compOf : Std.HashMap String Nat := {}
  let mut compH : Array String := #[]
  for (c, i) in comps.zipIdx do
    for n in c do compOf := compOf.insert n i
    let members := (c.toArray.qsort (· < ·)).toList
    let mut ext : Array String := #[]
    for n in c do
      for g in calls.getD n [] do
        if copyable.contains g then
          if let some j := compOf.get? g then
            if j != i then ext := ext.push compH[j]!
        else if let some x := summary.get? g then ext := ext.push ("call " ++ x)
    let extL := (ext.qsort (· < ·)).toList.eraseDups
    let text := "\n".intercalate (members.map fun n => n ++ " " ++ selfH.getD n "") ++ "\n--\n" ++
      "\n".intercalate extL
    compH := compH.push (Hash.Fast.hexStr text)
  let hw := if sched then Sched.hwFuncsOf m else {}
  let hwText := "\n".intercalate (m.funcs.filterMap fun f => if hw.contains f.name then some f.name else none)
  let global := Hash.Fast.hexStr (s!"clever-flow-cache v6\nsched={sched} hw={Hash.Fast.hexStr hwText}\n{compiler}\nwasm={wasm}\n{optionsText opts}\n" ++
    s!"limits={m.limits.heap},{m.limits.stack},{m.limits.abstractStack}\n" ++ reprStr m.imports)
  let keys := Par.parMap (fun f =>
    Hash.Fast.hexStr (global ++ " " ++ f.name ++ " " ++ (compH[(compOf.getD f.name 0)]?.getD ""))) fs
  return { m, wasm, opts, kept, vkept, folded, ix := ixT.get, keys, prims := primsT.get, sched, hw }

/-- The steps after `optimizeFunc` that an entry also holds. -/
def finish (p : Prep) (g : Func) : Except String Func :=
  if p.sched then (·.1) <$> Sched.schedCheckedWith p.hw g else .ok g

/-! ## Entries -/

/-- Where an appended site comes from. -/
inductive Src where
  | own (k : Nat)
  | cone (fn : String) (k : Nat)
  | new (j : Nat)

def pushSrc (b : ByteArray) : Src → ByteArray
  | .own k => pushNat (b.push 0) k
  | .cone fn k => pushNat (pushStr (b.push 1) fn) k
  | .new j => pushNat (b.push 2) j

/-- The functions whose bodies `f` could copy, through any depth (`Optimize.mayCopy`; not `f`
unless it is recursive): the only ones besides `f` whose sites its optimized form can clone,
and all of them are in `f`'s key. -/
def cone (opts : Optimize.Options) (byName : Std.HashMap String Func) (f : Func) : List Func :=
  Id.run do
  let mut seen : Std.HashSet String := {}
  let mut todo : List String := (CallGraph.callees f).eraseDups
  let mut out : Array Func := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    if let some g := byName.get? n then
      unless Optimize.mayCopy opts g do continue
      out := out.push g
      todo := (CallGraph.callees g).eraseDups ++ todo
  return out.toList

/-- An entry's header: the sites the function appends, rebuilt from their derivations against
`sites` (`own`: the input function's). -/
def replayHead (bytes : ByteArray) (byName : Std.HashMap String Func) (sites : Array Site)
    (own : Array Nat) : D (Array Site) := do
  let magic ← str bytes
  unless magic == "CFC1" do throw "bad magic"
  let nOwn ← nat bytes
  unless nOwn == own.size do throw "own sites differ"
  let nNew ← nat bytes
  let mut fresh : Array Site := #[]
  for _ in [0:nNew] do
    let tag ← byte bytes
    let src : Site ← match tag with
      | 0 =>
        let k ← nat bytes
        let some a := own[k]? | throw "bad own site"
        pure (sites[a]?.getD {})
      | 1 =>
        let fn ← str bytes
        let k ← nat bytes
        let some g := byName.get? fn | throw "cone function missing"
        let some a := (localSites g)[k]? | throw "bad cone site"
        pure (sites[a]?.getD {})
      | 2 =>
        let j ← nat bytes
        let some s := fresh[j]? | throw "bad new site"
        pure s
      | _ => throw "bad site source"
    let callee ← str bytes
    fresh := fresh.push { src with inlinedAt := src.inlinedAt ++ [callee] }
  return fresh

/-- The bytes of an entry's header (`replayHead`), without the function. -/
def headOf (bytes : ByteArray) (byName : Std.HashMap String Func) (sites : Array Site)
    (own : Array Nat) : ByteArray :=
  match (replayHead bytes byName sites own).run 0 with
  | .ok _ pos => bytes.extract 0 pos
  | .error _ _ => bytes

/-- Rebuild appended sites from their derivations and decode the function. -/
def replay (p : Prep) (byName : Std.HashMap String Func) (sites : Array Site) (f : Func)
    (bytes : ByteArray) (base? : Option Nat := none) : Except String (Func × Array Site) := do
  let own := localSites f
  let d : D (Func × Array Site) := do
    let fresh ← replayHead bytes byName sites own
    let nNew := fresh.size
    -- `base?`: the table's length when the function is placed (`replayAll`), when `sites` is
    -- only the original table (own and cone sites are in it)
    let base := base?.getD sites.size
    let site (k : Nat) : Option Nat :=
      if k % 2 == 0 then own[k / 2]? else
        let j := k / 2
        if j < nNew then some (base + j) else none
    let g ← func bytes site p.prims
    return (g, fresh)
  match d.run 0 with
  | .ok r _ => .ok r
  | .error e _ => .error e

/-! ## The snapshot

The same entries as objects (`Pkg.Build` keeps them in `Lean.CompactedRegion`s it maps back
in): a hit there decodes nothing. -/

/-- An entry as objects: its header bytes, and the optimized function with its sites numbered
for a table where the input's were `own` and the appended ones started at `base`. -/
structure Snap where
  key  : String
  head : ByteArray
  own  : Array Nat
  base : Nat
  func : Func
  deriving Inhabited

/-- `xs` with every trap site `k` renamed `σ k`. -/
partial def mapSites (σ : Nat → Nat) (xs : List Inst) : List Inst :=
  xs.map fun i => match i with
    | .trap r k => .trap r (σ k)
    | .block l b => .block l (mapSites σ b)
    | .loop l b => .loop l (mapSites σ b)
    | .ite c t e => .ite c (mapSites σ t) (mapSites σ e)
    | .switch c w as d => .switch c w (as.map fun (ks, b) => (ks, mapSites σ b)) (mapSites σ d)
    | i => i

/-- `replay` for a snapshot entry. The function is used as it is while the sites it names
are where they were. -/
def replaySnap (byName : Std.HashMap String Func) (sites : Array Site) (f : Func) (s : Snap)
    (base? : Option Nat := none) : Except String (Func × Array Site) := do
  let own := localSites f
  let fresh ← match (replayHead s.head byName sites own).run 0 with
    | .ok r _ => pure r
    | .error e _ => throw e
  unless s.own.size == own.size do throw "own sites differ"
  let base := base?.getD sites.size
  if s.own == own && (fresh.isEmpty || s.base == base) then return (s.func, fresh)
  let ix := localIndex s.own
  let σ (k : Nat) : Nat :=
    if k ≥ s.base then base + (k - s.base) else (ix.get? k).elim k fun i => own[i]?.getD k
  return ({ s.func with body := mapSites σ s.func.body }, fresh)

/-- The number of sites an entry appends (its header), without decoding the function. -/
def entryFresh (bytes : ByteArray) : Option Nat :=
  let d : D Nat := do
    let magic ← str bytes
    unless magic == "CFC1" do throw "bad magic"
    let _ ← nat bytes
    nat bytes
  match d.run 0 with
  | .ok n _ => some n
  | .error _ _ => none

deriving instance Hashable for Pos, TrapReason, Site

/-- The entry of `f` optimized to `g`, with `fresh` the sites appended (from `sites.size`),
or `none` when some appended site has no derivation. -/
def entryOf (opts : Optimize.Options) (byName : Std.HashMap String Func) (sites : Array Site)
    (f g : Func)
    (fresh : Array Site) : Option ByteArray := Id.run do
  let own := localSites f
  let ownIx := localIndex own
  let base := sites.size
  -- sources by the site they would become with the callee dropped
  let mut srcs : Std.HashMap Site Src := {}
  for (a, k) in own.zipIdx do
    let t := sites[a]?.getD {}
    unless srcs.contains t do srcs := srcs.insert t (.own k)
  for h in cone opts byName f do
    for (a, k) in (localSites h).zipIdx do
      let t := sites[a]?.getD {}
      unless srcs.contains t do srcs := srcs.insert t (.cone h.name k)
  let mut b := pushStr .empty "CFC1"
  b := pushNat b own.size
  b := pushNat b fresh.size
  for (s, j) in fresh.zipIdx do
    let some callee := s.inlinedAt.getLast? | return none
    let t := { s with inlinedAt := s.inlinedAt.dropLast }
    let some src := srcs.get? t | return none
    b := pushSrc b src
    b := pushStr b callee
    unless srcs.contains s do srcs := srcs.insert s (.new j)
  -- the function, its sites as 2k (own) or 2j+1 (appended)
  let mut bad := false
  let site (k : Nat) : Nat :=
    if k ≥ base then 2 * (k - base) + 1 else
      match ownIx.get? k with
      | some i => 2 * i
      | none => 0
  -- every site the result references must be its own or appended
  for i in allInsts g.body do
    if let .trap _ k := i then
      if k < base && !ownIx.contains k then bad := true
      if k ≥ base + fresh.size then bad := true
  if bad then return none
  return some (encodeFuncInto site primText b g)

/-- A function optimized against the module's *own* site table (`p.m.sites`), as the parallel
optimizer runs it: the result and logs, the sites it appended, and the entry that replays it
(when an entry reproduces the result exactly). -/
structure Miss where
  res   : (Func × List Elision) × Optimize.LinearLog
  fresh : Array Site
  entry : Option ByteArray
  /-- The scheduler's validator rejected its output. -/
  err   : Option String := none

def optimizeMiss (p : Prep) (byName : Std.HashMap String Func) (f : Func) : Miss :=
  let base := p.m.sites
  let (((g, e), l), sites') := Optimize.optimizeFunc p.m p.wasm p.opts base f p.kept p.vkept p.folded p.ix
  let fresh := sites'.extract base.size sites'.size
  let (g, err) := match finish p g with
    | .ok g => (g, none)
    | .error e => (g, some e)
  let entry := if !l.errors.isEmpty || err.isSome then none else
    match entryOf p.opts byName base f g fresh with
    | some bytes => match replay p byName base f bytes with
      | .ok (g', fresh') => if g' == g && fresh' == fresh then some bytes else none
      | .error _ => none
    | none => none
  { res := ((g, e), l), fresh, entry, err }

/-- `Optimize.optimizeFull` with the cache: `hits` holds the entries found for the keys of
`p`. Returns the module, the elisions and linear log of the functions it optimized, the
statistics and the entries to store (key, bytes).

With `parallel`, the functions without a hit are optimized concurrently (Lean tasks), each
against the module's own site table, and then placed in module order by replaying their
entries — the same replay as a cache hit, so the module is the one the sequential optimizer
makes (`optimizeFunc` reads only the sites its inputs reference, which are all in the
original table, and appends after whatever table it is given). A function whose result has
no entry is optimized again, in order, exactly as `optimizeFull` does. The linear engine's
`kept` log of a parallel function numbers appended sites from the original table's end (the
log is only read by the trust report, which this path does not make). -/
def optimizeCached (p : Prep) (hits : Std.HashMap String ByteArray) (parallel : Bool := true)
    (snaps : Std.HashMap String Snap := {}) :
    Except String (Module × List Elision × Optimize.LinearLog × Stats × Array (String × ByteArray) ×
      Array Snap) := do
  let m := p.m
  let byName : Std.HashMap String Func := m.funcs.foldl (fun h f => h.insert f.name f) {}
  -- the misses, in parallel against the original site table
  let tasks : Array (Option (Task Miss)) := if !parallel then #[] else
    m.funcs.toArray.zipIdx.map fun (f, i) =>
      let key := p.keys[i]?.getD ""
      if hits.contains key || snaps.contains key then none
      else some (Task.spawn fun _ => optimizeMiss p byName f)
  -- the usual case: every function has an entry (a hit, or a parallel miss whose entry
  -- reproduces it). The table's length where each function is placed follows from the
  -- entries' headers, so all of them are replayed at once, each with its own base (`replay`
  -- reads the table only at own and cone sites, which are in the original table); this is
  -- the loop below, step for step, whenever every replay succeeds
  let fast : Option (Array Func × Array Site × Array Elision × Optimize.LinearLog × Stats ×
      Array (String × ByteArray) × Array Snap) := Id.run do
    if !parallel then return none
    let fs := m.funcs.toArray
    let orig := m.sites
    -- each function's entry: its header (all of it unless it comes from the snapshot), the
    -- snapshot's, the miss that made it
    let mut srcs : Array (ByteArray × Option Snap × Option Miss) := Array.mkEmpty fs.size
    for (f, i) in fs.zipIdx do
      let key := p.keys[i]!
      match snaps.get? key, hits.get? key with
      | some s, _ => srcs := srcs.push (s.head, some s, none)
      | none, some b => srcs := srcs.push (b, none, none)
      | none, none =>
        let some t := (tasks[i]?).bind id | return none
        let miss := t.get
        let some b := miss.entry | return none
        srcs := srcs.push (b, none, some miss)
    let mut bases : Array Nat := Array.mkEmpty fs.size
    let mut n := orig.size
    for (b, _, _) in srcs do
      let some k := entryFresh b | return none
      bases := bases.push n
      n := n + k
    let rs := Par.parMap (fun ((f, (b, snap?, _)), base) =>
        -- (a site past the table: left to the loop below)
        let own := localSites f
        if own.any (· ≥ orig.size) then Except.error "site out of range" else
        let r : Except String (Func × Array Site) := match snap? with
          | some s => replaySnap byName orig f s (some base)
          | none => replay p byName orig f b (some base)
        r.map fun ((g, fr) : Func × Array Site) =>
          let head := match snap? with
            | some s => s.head
            | none => headOf b byName orig own
          (g, fr, ({ key := "", head, own, base, func := g } : Snap)))
      ((fs.zip srcs).zip bases)
    let mut out : Array Func := Array.mkEmpty fs.size
    let mut fresh : Array Site := #[]
    let mut els : Array Elision := #[]
    let mut lg : Optimize.LinearLog := {}
    let mut st : Stats := { funcs := m.funcs.length }
    let mut store : Array (String × ByteArray) := #[]
    let mut snap : Array Snap := Array.mkEmpty fs.size
    for ((r, (b, _, miss?)), i) in (rs.zip srcs).zipIdx do
      let .ok (g, fr, s) := r | return none
      snap := snap.push { s with key := p.keys[i]! }
      out := out.push g
      fresh := fresh ++ fr
      match miss? with
      | none => st := { st with hits := st.hits + 1 }
      | some miss =>
        st := { st with missed := st.missed.insert (fs[i]!).name }
        let ((_, e), l) := miss.res
        els := els ++ e.toArray
        lg := { kept := lg.kept ++ l.kept, errors := lg.errors ++ l.errors,
                always := lg.always ++ l.always, tv := lg.tv ++ l.tv }
        store := store.push (p.keys[i]!, b)
        st := { st with misses := st.misses + 1, stored := st.stored + 1 }
    return some (out, orig ++ fresh, els, lg, st, store, snap)
  let mut sites := m.sites
  let mut out : Array Func := #[]
  let mut els : Array Elision := #[]
  let mut lg : Optimize.LinearLog := {}
  let mut st : Stats := { funcs := m.funcs.length }
  let mut store : Array (String × ByteArray) := #[]
  let mut schedErr : Option String := none
  let mut snap : Array Snap := #[]
  if let some (o, si, e, l, s', sto, sn) := fast then
    out := o; sites := si; els := e; lg := l; st := s'; store := sto; snap := sn
  else
    for (f, i) in m.funcs.zipIdx do
      let key := p.keys[i]!
      let replayed : Option (Func × Array Site) := match snaps.get? key, hits.get? key with
        | some s, _ => (replaySnap byName sites f s).toOption
        | none, some bytes => (replay p byName sites f bytes).toOption
        | none, none => none
      match replayed with
      | some (g, fresh) =>
        out := out.push g
        sites := sites ++ fresh
        st := { st with hits := st.hits + 1 }
      | none =>
        st := { st with misses := st.misses + 1, missed := st.missed.insert f.name }
        -- the parallel result, placed by its entry
        let placed : Option (Func × Array Site × Miss × ByteArray) :=
          match (tasks[i]?).bind id with
          | some t =>
            let miss := t.get
            match miss.entry with
            | some bytes => match replay p byName sites f bytes with
              | .ok (g, fresh) => some (g, fresh, miss, bytes)
              | .error _ => none
            | none => none
          | none => none
        match placed with
        | some (g, fresh, miss, bytes) =>
          let ((_, e), l) := miss.res
          out := out.push g
          sites := sites ++ fresh
          els := els ++ e.toArray
          lg := { kept := lg.kept ++ l.kept, errors := lg.errors ++ l.errors,
                  always := lg.always ++ l.always, tv := lg.tv ++ l.tv }
          store := store.push (key, bytes)
          st := { st with stored := st.stored + 1 }
        | none =>
          -- in order, exactly as `optimizeFull`
          let base := sites
          let (((g, e), l), sites') := Optimize.optimizeFunc m p.wasm p.opts sites f p.kept p.vkept p.folded p.ix
          let (g, err) := match finish p g with
            | .ok g => (g, none)
            | .error e => (g, some e)
          if schedErr.isNone then schedErr := err
          out := out.push g
          els := els ++ e.toArray
          lg := { kept := lg.kept ++ l.kept, errors := lg.errors ++ l.errors,
                  always := lg.always ++ l.always, tv := lg.tv ++ l.tv }
          sites := sites'
          if l.errors.isEmpty && err.isNone then
            let fresh := sites'.extract base.size sites'.size
            if let some bytes := entryOf p.opts byName base f g fresh then
              -- the entry must reproduce exactly this result
              match replay p byName base f bytes with
              | .ok (g', fresh') =>
                if g' == g && fresh' == fresh then
                  store := store.push (key, bytes)
                  st := { st with stored := st.stored + 1 }
              | .error _ => pure ()
  let m := { m with funcs := out.toList, sites }
  unless lg.errors.isEmpty do
    throw s!"internal error: {lg.errors.headD ""}"
  if p.opts.tvStrict then
    if let some v := lg.tv.find? (fun v => !v.ok || !v.inlining) then
      let why := if !v.ok then v.why else s!"inlining: {v.inlWhy}"
      throw s!"translation validation: {v.func}: {why}"
  -- with `sched`, the caller's `Legalize` validates the scheduled module
  if let some e := schedErr then throw e
  unless p.sched do Legalize.validate none m
  return (m, els.toList, lg, st, store, snap)

/-- `Legalize.legalize .c` for the module `optimizeCached` returned, checking only the functions
in `missed`. An entry is written only after the build that made it passed these checks on it,
and what they read besides the function (the signatures of its callees, the imports, the
limits, the data it names) is in its key or comes with it, so they would pass again. -/
def legalizeC (missed : Std.HashSet String) (m : Module) : Except String Module := do
  let part := { m with funcs := m.funcs.filter (missed.contains ·.name) }
  Legalize.checkMulhi part
  let fix := Legalize.funcsByName m
  discard <| Par.parMapE (fun f => Legalize.validateFunc m (some .c) true fix f) part.funcs.toArray
  for i in m.imports do
    for ty in i.params ++ i.results do
      unless Target.supports .c ty do throw s!"import {i.name}: type {ty} not supported by {Target.c}"
  pure { m with target := some .c }

end Clever.Flow.Cache
