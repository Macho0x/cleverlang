import Clever.Backend.LLVM

/-!
# Clever.Backend.LLVM.CGU — Parallel LLVM Codegen Unit (CGU) Sharding

Ports the `cleverc/src/flow/llvm_cgu.clvr` sharding architecture to the Lean direct LLVM
backend while reusing `LLVM.function` and every codegen feature (Darwin/Linux, crypto
leaves, secret scrubbing, borrow metadata, `musttail` / `cc 21`, coroutines, `par`).

* When `numShards ≤ 1` (or for tiny modules under the auto threshold), callers use
  `emitLLVM` directly so hello-world pays zero sharding overhead.
* For `numShards > 1`, `app.funcs` is partitioned across `N` shards by deterministic LPT
  bin-packing weighted by recursive instruction count, keeping `@musttail` call groups
  atomically in the same shard.
* Shard 0 owns `app.datas`, the `cleverlibc` system runtime unit (if bare), runtime globals,
  and entry stubs. Cross-shard symbols are emitted with `dso_local hidden` linkage and
  declared in every shard that references them; shard-local functions remain `internal`.
-/

namespace Clever.Backend.LLVM.CGU
open Flow Backend.LLVM

/-! ## Instruction weighting and automatic shard count -/

mutual
partial def countBody (xs : List Inst) : Nat :=
  xs.foldl (fun acc i => acc + countInst i) 0

partial def countInst : Inst → Nat
  | .block _ b | .loop _ b => 1 + countBody b
  | .ite _ t e => 1 + countBody t + countBody e
  | .switch _ _ arms d => 1 + arms.foldl (fun acc (_, b) => acc + countBody b) (countBody d)
  | _ => 1
end

/-- Total recursive Flow instruction weight of a module. -/
def moduleWeight (m : Flow.Module) : Nat :=
  m.funcs.foldl (fun acc f => acc + max 1 (countBody f.body)) 0

/-- Automatic CGU count: `1` for small modules (`< 4000` instructions) so hello-world has
zero sharding overhead, scaling up to `min(cores, 16)` on medium/large programs. -/
def autoShards (m : Flow.Module) (cores : Nat) : Nat :=
  let total := moduleWeight m
  min (min (max 1 cores) 16) (max 1 (total / 4000))

/-! ## Deterministic LPT partitioning preserving `@musttail` call groups -/

private def ufFind (parent : Array Nat) (x : Nat) : Nat × Array Nat := Id.run do
  let mut p := parent
  let mut r := x
  while p[r]! != r do
    r := p[r]!
  let mut cur := x
  while p[cur]! != r do
    let nxt := p[cur]!
    p := p.set! cur r
    cur := nxt
  return (r, p)

private def ufUnion (parent : Array Nat) (a b : Nat) : Array Nat :=
  let (ra, p) := ufFind parent a
  let (rb, p) := ufFind p b
  if ra == rb then p
  else if ra < rb then p.set! rb ra else p.set! ra rb

/-- Partition `m.funcs` across at most `numShards` shards using greedy LPT bin-packing,
keeping every `@musttail` call group in a single shard. `shard0Seed` accounts for the
runtime/entry cost owned by shard 0 so shard 0 is not overloaded. Returns
`(effectiveShards, shardOf)` where `shardOf[i]` is the shard index of `m.funcs[i]`. -/
def partition (m : Flow.Module) (numShards : Nat) (shard0Seed : Nat := 0) : Nat × Array Nat := Id.run do
  let n := m.funcs.length
  if numShards ≤ 1 || n ≤ 1 then
    return (1, Array.replicate n 0)
  let funcs := m.funcs.toArray
  let mut nameToIdx : Std.HashMap String Nat := {}
  for i in [:n] do
    nameToIdx := nameToIdx.insert funcs[i]!.name i
  let mut weights : Array Nat := Array.mkEmpty n
  for i in [:n] do
    weights := weights.push (max 1 (countBody funcs[i]!.body))
  -- Union-find grouping for `@musttail` call groups so tail-call cycles never split across shards.
  let mut parent : Array Nat := Array.ofFn (n := n) (·.val)
  for i in [:n] do
    let f := funcs[i]!
    if f.musttail then
      for peer in TailCall.group m f do
        if let some j := nameToIdx.get? peer then
          parent := ufUnion parent i j
      for callee in directCalls f.body do
        if let some j := nameToIdx.get? callee then
          if funcs[j]!.musttail then
            parent := ufUnion parent i j
  -- Collect atomic groups: `(leaderIdx, members, groupWeight)`.
  let mut groupMembers : Std.HashMap Nat (Array Nat × Nat) := {}
  for i in [:n] do
    let (r, p) := ufFind parent i
    parent := p
    let w := weights[i]!
    match groupMembers.get? r with
    | some (ms, tw) => groupMembers := groupMembers.insert r (ms.push i, tw + w)
    | none => groupMembers := groupMembers.insert r (#[i], w)
  let mut items : Array (Nat × Array Nat × Nat) := #[]
  for (r, (ms, tw)) in groupMembers.toList do
    items := items.push (r, ms, tw)
  let eff := min numShards (max 1 items.size)
  if eff ≤ 1 then
    return (1, Array.replicate n 0)
  -- Deterministic LPT: largest weight first, tie-break by lowest leader index.
  items := items.qsort fun (r1, _, w1) (r2, _, w2) =>
    if w1 != w2 then w1 > w2 else r1 < r2
  let mut loads := (Array.replicate eff 0).set! 0 shard0Seed
  let mut shardOf := Array.replicate n 0
  for (_, ms, tw) in items do
    let mut best := 0
    for k in [1:eff] do
      if loads[k]! < loads[best]! then best := k
    for idx in ms do
      shardOf := shardOf.set! idx best
    loads := loads.set! best (loads[best]! + tw)
  return (eff, shardOf)

/-! ## Cross-shard symbol scanning and declarations -/

private structure ShardNeeds where
  funcs : Std.HashSet String := {}
  secretBodies : Std.HashSet String := {}
  hwLeaves : Std.HashSet String := {}
  datas : Std.HashSet String := {}
  externs : Std.HashSet String := {}
  halloc : Bool := false
  hrealloc : Bool := false
  hfree : Bool := false
  arenaEnter : Bool := false
  arenaExit : Bool := false
  par : Bool := false
  rtHooks : Std.HashSet String := {}
  needsLocal : Bool := false
  needsCrypto : Bool := false
  needsStackLimit : Bool := false
  needsScrub : Bool := false
  deriving Inhabited

private partial def scanInsts (bare : Bool) (isSecretFn hasHwCopy : Bool)
    (secretBodies : Std.HashMap String String) (leaves : Std.HashMap String String)
    (xs : List Inst) (acc : ShardNeeds) : ShardNeeds :=
  xs.foldl (fun a i =>
    match i with
    | .block _ b | .loop _ b => scanInsts bare isSecretFn hasHwCopy secretBodies leaves b a
    | .ite _ t e =>
      let a := scanInsts bare isSecretFn hasHwCopy secretBodies leaves t a
      scanInsts bare isSecretFn hasHwCopy secretBodies leaves e a
    | .switch _ _ arms d =>
      let a := arms.foldl (fun a (_, b) => scanInsts bare isSecretFn hasHwCopy secretBodies leaves b a) a
      scanInsts bare isSecretFn hasHwCopy secretBodies leaves d a
    | .call .direct _ name _ =>
      let a := { a with funcs := a.funcs.insert name }
      let a := if isSecretFn && secretBodies.contains name then
          { a with secretBodies := a.secretBodies.insert name } else a
      if hasHwCopy && leaves.contains name then
        { a with hwLeaves := a.hwLeaves.insert name } else a
    | .call .extern _ name _ => { a with externs := a.externs.insert name }
    | .dataAddr _ name => { a with datas := a.datas.insert name }
    | .halloc .. => { a with halloc := true }
    | .hrealloc .. => { a with hrealloc := true }
    | .hfree .. => { a with hfree := true }
    | .arenaEnter .. => { a with arenaEnter := true }
    | .arenaExit .. => { a with arenaExit := true }
    | .par name .. => { a with funcs := a.funcs.insert name, par := true }
    | _ => a) acc

private def scanRuntimeHook (bare : Bool) (f : Func) (acc : ShardNeeds) : ShardNeeds :=
  if !bare then acc
  else match f.name with
    | "clv$locked$lock" => { acc with rtHooks := acc.rtHooks.insert "sysio_lock" }
    | "clv$locked$unlock" => { acc with rtHooks := acc.rtHooks.insert "sysio_unlock" }
    | "clv$sched$lock" => { acc with rtHooks := acc.rtHooks.insert "sysio_taskLock" }
    | "clv$sched$unlock" => { acc with rtHooks := acc.rtHooks.insert "sysio_taskUnlock" }
    | "clv$sched$waitid" | "clv$sched$waitptr" => { acc with rtHooks := acc.rtHooks.insert "sysio_waitKey" }
    | "clv$sched$sigid" | "clv$sched$sigptr" => { acc with rtHooks := acc.rtHooks.insert "sysio_signal" }
    | "clv$sched$iokey" => { acc with rtHooks := acc.rtHooks.insert "sysio_ioKey" }
    | "clv$sched$run" =>
      { acc with rtHooks := acc.rtHooks.insert "sysio_tasks", funcs := acc.funcs.insert "clv$dispatch" }
    | _ => acc

/-- Canonical `declare` for a `cleverlibc` system export referenced from shard `k > 0`. -/
private def declareSysExport (name : String) (params results : List VTy) : M Unit := do
  match name with
  | "sysio_alloc" =>
    declare "declare hidden noalias noundef nonnull align 16 ptr @sysio_alloc(i64, i32) nounwind allocsize(0)"
  | "sysio_resize" =>
    declare "declare hidden align 16 ptr @sysio_resize(ptr, i64) nounwind"
  | _ =>
    let ps := ", ".intercalate (params.map ty)
    declare s!"declare hidden {resultTy results} {symbol name}({ps}) nounwind"

/-- Rewrite `internal ` lines emitted by helpers (`Crypto.probe`, `stackLimit`, `scrubber`)
to `dso_local hidden ` in shard 0 so shards `k > 0` can reference them. -/
private def promotePrefix (startIdx : Nat) (oldPfx newPfx : String) : M Unit :=
  modify fun st => Id.run do
    let mut out := st.out
    for i in [startIdx:out.size] do
      let ln := out[i]!
      if ln.startsWith oldPfx then
        out := out.set! i (newPfx ++ (ln.drop oldPfx.length).toString)
    return { st with out }

private def promoteGlobalInternal (startIdx : Nat) : M Unit :=
  modify fun st => Id.run do
    let mut out := st.out
    for i in [startIdx:out.size] do
      let ln := out[i]!
      let replaced := ln.replace " = internal global " " = dso_local hidden global "
      if replaced != ln then
        out := out.set! i replaced
    return { st with out }

/-! ## Multi-shard emission -/

/-- Emit `app` (and optional `cleverlibc` `runtime`) as `N ≤ numShards` independent LLVM IR
modules that link cleanly into one executable or library. When `numShards ≤ 1` or the module
cannot split, returns a 1-element array from `emitLLVM`. -/
def emitLLVMShards (app : Flow.Module) (arm : Bool) (runtime : Option Runtime := none)
    (darwin := false) (opts : Options := {}) (numShards : Nat := 1) :
    Except String (Array String) := do
  -- Seed shard 0 with an estimate of the live cleverlibc runtime cost (~1000 instructions)
  -- so shard 0 stays balanced against shards 1..N-1.
  let shard0Seed := if runtime.isSome then 1000 else 0
  let (eff, shardOf) := partition app numShards shard0Seed
  if eff ≤ 1 then
    return #[← emitLLVM app arm runtime darwin opts]
  let bare := runtime.isSome
  let crypto := (bare || darwin) && app.funcs.any (Crypto.supported arm)
  let funcs := app.funcs.toArray
  let n := funcs.size
  -- Validate exports and build global symbol/data tables once for all shards.
  let (cc, coldFns) := conventions app arm false
  let mut names : Std.HashMap String String := {}
  let mut funcByName : Std.HashMap String (Nat × Func) := {}
  let taken := Std.HashSet.ofList (app.funcs.filterMap (·.export_))
  for i in [:n] do
    let f := funcs[i]!
    let sym ← match f.export_ with
      | some exp => do
        unless validName exp do throw s!"LLVM: invalid export {exp}"
        let body := "clv_f_" ++ exp
        pure (if taken.contains body then s!"@app.f{i}" else "@" ++ body)
      | none => pure s!"@app.f{i}"
    names := names.insert f.name sym
    funcByName := funcByName.insert f.name (i, f)
  let mut dataMap : Std.HashMap String String := {}
  let mut dataByName : Std.HashMap String (Nat × DataSeg) := {}
  for (d, i) in app.datas.zipIdx do
    dataMap := dataMap.insert d.name s!"@app.d{i}"
    dataByName := dataByName.insert d.name (i, d)
  let dataAlign := Std.HashMap.ofList (app.datas.map fun d => (d.name, max 1 d.align))
  let tb := CallGraph.tailBounded app
  let recs := ((CallGraph.recursive app).erase "clv$sched$run").filter (!tb.contains ·)
  let thunks := Std.HashSet.ofList ("clv$dispatch" :: app.funcs.flatMap (callbacks ·.body))
  let limited := if bare then {} else Std.HashSet.ofList (app.funcs.filterMap fun f =>
    if recs.contains f.name && !f.musttail && !thunks.contains f.name then some f.name else none)
  let secretFns := Std.HashSet.ofList app.secretFns
  let isSecret (nm : String) := secretFns.contains nm || secretFns.contains (nm.splitOn "$").head!
  let secretBodies := Std.HashMap.ofList (app.funcs.filterMap fun f =>
    if opts.scrub.getD f.name 0 == 0 then none else some (f.name, names.getD f.name "" ++ ".secret"))
  let leaves := if !crypto || darwin then {} else Std.HashMap.ofList (app.funcs.filterMap fun f =>
    if Crypto.supported arm f then some (f.name, names.getD f.name "" ++ ".hw") else none)
  let mut freshFns : Std.HashSet String := {}
  for _ in [:2] do
    freshFns := app.funcs.foldl (fun h f => if returnsFresh h f then h.insert f.name else h) freshFns
  -- System export lookup table (for bare mode declarations in shards k > 0).
  let mut sysExports : Std.HashMap String Func := {}
  let mainInfo? ← match runtime with
    | some rt => do
      for sf in rt.flow.funcs do
        if let some exp := sf.export_ then
          sysExports := sysExports.insert exp sf
      let some (_, main) := app.exports.find? (·.1 == "clever_main") | throw "LLVM: missing main"
      let some (mainIdx, _) := funcByName.get? main.name | throw "LLVM: missing main function"
      pure (some (mainIdx, main))
    | none => pure none
  -- Precompute deterministic alias scope base for each function.
  let mut scopeOf : Array Nat := Array.mkEmpty n
  let mut nextScope : Nat := 2
  for i in [:n] do
    scopeOf := scopeOf.push nextScope
    nextScope := nextScope + funcs[i]!.extents.length + 1
  -- Group function indices by shard, scan needs per shard, and compute global `crossShard`.
  let mut shardFuncs : Array (Array Nat) := Array.replicate eff #[]
  for i in [:n] do
    let k := shardOf[i]!
    shardFuncs := shardFuncs.set! k (shardFuncs[k]!.push i)
  let mut shardNeeds : Array ShardNeeds := Array.mkEmpty eff
  let mut crossShard : Std.HashSet String := {}
  let mut crossSys : Std.HashSet String := {}
  for k in [:eff] do
    let mut needs : ShardNeeds := {}
    for i in shardFuncs[k]! do
      let f := funcs[i]!
      let isSec := isSecret f.name && !f.musttail
      let group := if crypto then Crypto.group? arm f else none
      let hasHwCopy := !leaves.isEmpty && group.isNone && !recs.contains f.name && !f.musttail
      needs := scanInsts bare isSec hasHwCopy secretBodies leaves f.body needs
      needs := scanRuntimeHook bare f needs
      if bare && recs.contains f.name then
        if let some rt := runtime then
          if rt.single || darwin then needs := { needs with needsLocal := true }
      if !bare && recs.contains f.name then
        needs := { needs with needsStackLimit := true }
      if secretBodies.contains f.name then
        needs := { needs with needsScrub := true }
      if crypto && !darwin then
        if group.isSome || (hasHwCopy && (directCalls f.body).any leaves.contains) then
          needs := { needs with needsCrypto := true }
    -- Record cross-shard app functions referenced by shard `k`.
    for callee in needs.funcs.toList do
      if let some (ci, _) := funcByName.get? callee then
        if shardOf[ci]! != k then
          crossShard := crossShard.insert callee
    for callee in needs.secretBodies.toList do
      if let some (ci, _) := funcByName.get? callee then
        if shardOf[ci]! != k then
          crossShard := crossShard.insert (callee ++ ".secret")
    for callee in needs.hwLeaves.toList do
      if let some (ci, _) := funcByName.get? callee then
        if shardOf[ci]! != k then
          crossShard := crossShard.insert (callee ++ ".hw")
    -- Record only the `cleverlibc` system exports actually referenced from shards k > 0
    -- so unreferenced runtime functions remain `internal` and are dead-stripped by `opt`.
    if k > 0 && bare then
      for ext in needs.externs.toList do crossSys := crossSys.insert ext
      for h in needs.rtHooks.toList do crossSys := crossSys.insert h
      if needs.halloc then crossSys := crossSys.insert "sysio_alloc"
      if needs.hrealloc then crossSys := crossSys.insert "sysio_resize"
      if needs.hfree then crossSys := crossSys.insert "sysio_free"
      if needs.arenaEnter then crossSys := crossSys.insert "sysio_enter"
      if needs.arenaExit then crossSys := crossSys.insert "sysio_leave"
      if needs.par then crossSys := crossSys.insert "sysio_parallel"
    shardNeeds := shardNeeds.push needs
  -- Emit all shards in parallel!
  let renderShard (k : Nat) : Except String String := do
    let needs := shardNeeds[k]!
    let render : M Unit := do
      line s!"target datalayout = \"{dataLayout arm darwin}\""
      line s!"target triple = \"{triple arm darwin}\""
      if k == 0 then
        if crypto && !darwin then
          let idx ← getTheState (·.out.size)
          Crypto.probe arm
          promoteGlobalInternal idx
        if let some rt := runtime then
          let mut usedSyms : List String := []
          unless arm do
            line "@clv.writable = internal global i8 1"
            usedSyms := usedSyms ++ ["ptr @clv.writable"]
          unless darwin do
            -- `_start` and `sysabi_clone` call these from inline asm; keep them alive under ThinLTO.
            if rt.flow.funcs.any (·.export_ == some "sysio_boot") then
              usedSyms := usedSyms ++ ["ptr @clever_entry"]
            if rt.flow.funcs.any (·.export_ == some "sysio_worker") then
              usedSyms := usedSyms ++ ["ptr @sysio_worker"]
          unless usedSyms.isEmpty do
            line s!"@llvm.used = appending global [{usedSyms.length} x ptr] [{", ".intercalate usedSyms}], section \"llvm.metadata\""
          for (gname, bytes, _) in rt.globals do
            line s!"@{gname} = internal global [{bytes} x i8] zeroinitializer, align 64"
          if rt.single then line "@clv.local = dso_local hidden global ptr null, align 8"
          else if darwin then line "@clv.local = dso_local hidden thread_local global ptr null, align 8"
          unit rt.flow arm darwin true true rt.single crypto (rt.globals.map Prod.fst) {} (cguSystem := true) (cguCross := crossSys)
          if let some (mainIdx, main) := mainInfo? then
            entry arm darwin rt.args main.results rt.sandbox
            if shardOf[mainIdx]! != 0 then
              let ps := ", ".intercalate (rt.args.map fun _ => "ptr")
              declare s!"declare hidden {resultTy main.results} @clever_main({ps}) nounwind"
        else
          if app.funcs.any (recs.contains ·.name) then
            let idx ← getTheState (·.out.size)
            stackLimit arm darwin opts.stackReserve
            promotePrefix idx "define internal " "define dso_local hidden "
          if !secretBodies.isEmpty then
            declare "declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)"
            let idx ← getTheState (·.out.size)
            line scrubber
            promotePrefix idx "define internal " "define dso_local hidden "
        -- Shard 0 owns all application data segments with hidden linkage.
        for (d, i) in app.datas.zipIdx do
          line s!"@app.d{i} = dso_local hidden unnamed_addr constant [{d.bytes.size} x i8] {byteString d.bytes}, align {max 1 d.align}"
      else
        -- Shards k > 0 declare referenced app data segments and runtime globals/exports.
        for dname in needs.datas.toList do
          if let some (di, d) := dataByName.get? dname then
            declare s!"@app.d{di} = external hidden unnamed_addr constant [{d.bytes.size} x i8], align {max 1 d.align}"
        if let some rt := runtime then
          if needs.needsLocal then
            if rt.single then declare "@clv.local = external hidden global ptr, align 8"
            else declare "@clv.local = external hidden thread_local global ptr, align 8"
          if needs.needsCrypto then
            for g in Crypto.groups do
              declare s!"{g.flag} = external hidden global i1"
          if needs.halloc then declareSysExport "sysio_alloc" [.bv .w64, .bv .w32] [.ptr]
          if needs.hrealloc then declareSysExport "sysio_resize" [.ptr, .bv .w64] [.ptr]
          if needs.hfree then declareSysExport "sysio_free" [.ptr] []
          if needs.arenaEnter then declareSysExport "sysio_enter" [] [.bv .w32]
          if needs.arenaExit then declareSysExport "sysio_leave" [.bv .w32] []
          if needs.par then declareSysExport "sysio_parallel" [.bv .w64, .bv .w64, .bv .w64] []
          for h in needs.rtHooks.toList do
            match h with
            | "sysio_lock" | "sysio_unlock" | "sysio_taskLock" | "sysio_taskUnlock" =>
              declareSysExport h [.ptr] []
            | "sysio_waitKey" | "sysio_signal" =>
              declareSysExport h [.bv .w64] []
            | "sysio_ioKey" =>
              declareSysExport h [.bv .w64, .bv .w64, .bv .w64] [.bv .w64]
            | "sysio_tasks" =>
              declareSysExport h [.ptr, .bv .w64] []
            | _ => pure ()
          for ext in needs.externs.toList do
            if let some sf := sysExports.get? ext then
              declareSysExport ext sf.paramTys sf.results
        else
          if needs.needsStackLimit then
            declare "declare hidden i64 @clv.stack.limit() nounwind"
          if needs.needsScrub then
            declare "declare hidden void @clv.stack.scrub(i64) nounwind"
          if needs.needsCrypto then
            for g in Crypto.groups do
              declare s!"{g.flag} = external hidden global i1"
      -- Library mode: declare embedder heap/par hooks and host import shims used by this shard.
      let mut hostVar : Std.HashMap String (Import × Signature) := {}
      if !bare then
        if needs.halloc then
          declare "declare noalias noundef nonnull ptr @sysio_alloc(i64 noundef, i32 noundef) nounwind allocsize(0)"
        if needs.hrealloc then
          declare "declare noalias noundef nonnull ptr @sysio_resize(ptr noundef, i64 noundef) nounwind allocsize(1)"
        if needs.hfree then declare "declare void @sysio_free(ptr) nounwind"
        if needs.arenaEnter then declare "declare i32 @sysio_enter() nounwind"
        if needs.arenaExit then declare "declare void @sysio_leave(i32) nounwind"
        if needs.par then declare "declare void @sysio_parallel(i64, i64, i64) nounwind"
        for im in app.imports do
          unless needs.externs.contains im.name do continue
          unless validName im.name do throw s!"LLVM: unsupported import {im.name}"
          let sig := opts.imports.getD im.name {}
          if im.fixed.isSome then
            unless im.results.length < 2 do throw s!"LLVM: variadic import {im.name} returns a tuple"
            declare s!"declare {resultTy im.results} @{im.name}{prototype im sig} nobuiltin"
            hostVar := hostVar.insert im.name (im, sig)
          else
            importShim { arm, darwin, system := false, names, data := dataMap } im sig
      -- Declare cross-shard app functions referenced from shard `k`.
      for callee in needs.funcs.toList do
        if let some (ci, g) := funcByName.get? callee then
          if shardOf[ci]! != k then
            let sym := names.getD callee ""
            let gCC := cc.getD callee ""
            let gParams := g.paramTys.map ty ++ (if limited.contains callee then ["i64"] else [])
            let gOwn := if freshFns.contains callee then
                "noalias noundef nonnull " ++ (if bare then "align 16 " else "")
              else if bare && (callee == Heap.reserveFn || callee == Heap.cloneFn || callee == Heap.uniqueFn) then
                "align 16 "
              else ""
            let gAttr := (if coldFns.contains callee then "cold " else "") ++ "nounwind"
            declare s!"declare hidden {gCC}{gOwn}{resultTy g.results} {sym}({", ".intercalate gParams}) {gAttr}"
      for callee in needs.secretBodies.toList do
        if let some (ci, g) := funcByName.get? callee then
          if shardOf[ci]! != k then
            if let some ssym := secretBodies.get? callee then
              let gCC := cc.getD callee ""
              let gParams := g.paramTys.map ty ++ (if limited.contains callee then ["i64"] else [])
              declare s!"declare hidden {gCC}{resultTy g.results} {ssym}({", ".intercalate gParams}) nounwind"
      for callee in needs.hwLeaves.toList do
        if let some (ci, g) := funcByName.get? callee then
          if shardOf[ci]! != k then
            if let some hsym := leaves.get? callee then
              let gParams := g.paramTys.map ty
              declare s!"declare hidden fastcc {resultTy g.results} {hsym}({", ".intercalate gParams}) nounwind"
      -- Emit every function assigned to shard `k`.
      for i in shardFuncs[k]! do
        let f := funcs[i]!
        let scope := scopeOf[i]!
        let c : Context := {
          arm, darwin, system := false, single := false, crypto, names, data := dataMap,
          globals := [], bare, variadic := hostVar, cc, coldFns, dataAlign,
          limited, secretBodies, leaves, freshFns, zeroize := opts.zeroize, x86Level := opts.x86Level,
          cguCross := crossShard, cguSystem := true,
          exits := false, guarded := recs.contains f.name, secret := isSecret f.name }
        match (function c app opts f).run { nextScope := scope } with
        | .error e => throw s!"in {f.name}: {e}"
        | .ok (_, st) =>
          if st.nextScope > scope + f.extents.length + 1 then
            throw s!"in {f.name}: LLVM: alias scope count"
          modify fun s => {
            s with
            out := s.out.push ("\n".intercalate st.out.toList),
            decls := st.decls.fold (·.insert ·) s.decls }
    let (_, st) ← render.run {}
    return "\n".intercalate (st.out.toList ++ st.decls.toList.mergeSort) ++ "\n"
  Par.parMapE renderShard (Array.ofFn (n := eff) (·.val))

end Clever.Backend.LLVM.CGU
