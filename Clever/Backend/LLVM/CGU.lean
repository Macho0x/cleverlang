import Clever.Backend.LLVM
import Clever.Hash.Fast
import Clever.Flow.Serial

/-!
# Clever.Backend.LLVM.CGU — Parallel, cache-stable LLVM Codegen Units

Splits an executable into modules that `opt`/`llc` compile and cache one by one, reusing
`LLVM.function` and every codegen feature. A module's text depends only on what it holds, so
that an edit changes few modules:

* Module 0 is `cleverlibc` and the entry stubs; no application code is in it.
* A function goes to the module picked by a hash of its name (a `@musttail` group moves
  together), never by its size or its position.
* Symbols of functions and data are named by content, and alias scopes are numbered in each
  module, so that a new function or literal does not rename anything else.
* With `mirror`, a small function of another module is also printed here as
  `available_externally`, so that LLVM can inline it without link-time optimization.
* When `numShards ≤ 1` callers use `emitLLVM`, so hello-world pays no sharding overhead.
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
  (Par.parMap (fun f => max 1 (countBody f.body)) m.funcs.toArray (minChunk := 64)).foldl (· + ·) 0

/-- Automatic module count: `1` for small programs (`< 4000` instructions), else the runtime
module and a power of two of application modules, about 24 functions each and at most 64; past
1024 functions, 128. An edit recompiles one module, and on a program that size halving them
halves that for a few milliseconds of linking. A power of two so that the count, which decides
where every function goes, rarely changes. -/
def autoShards (m : Flow.Module) : Nat := Id.run do
  if moduleWeight m < 4000 then return 1
  let n := m.funcs.length
  if n > 1024 then return 129
  let mut k := 4
  while k < 64 && k * 24 < n do k := 2 * k
  return k + 1

/-! ## Partitioning by name, preserving `@musttail` call groups -/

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

private def nameHash (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- The module, in `[0, shards)`, of every function: the FNV-1a hash of its name, or of the
least name of its `@musttail` group, so that tail-call cycles never split. -/
def partition (m : Flow.Module) (shards : Nat) : Array Nat := Id.run do
  let funcs := m.funcs.toArray
  let n := funcs.size
  let mut nameToIdx : Std.HashMap String Nat := {}
  for i in [:n] do
    nameToIdx := nameToIdx.insert funcs[i]!.name i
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
  let mut leader : Std.HashMap Nat String := {}
  let mut roots : Array Nat := Array.mkEmpty n
  for i in [:n] do
    let (r, p) := ufFind parent i
    parent := p
    roots := roots.push r
    let name := funcs[i]!.name
    if (leader.get? r).all (name < ·) then leader := leader.insert r name
  return roots.map fun r => (nameHash (leader.getD r "")).toNat % max 1 shards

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

/-! ## Stable names -/

private def short (s : String) : String := (s.take 16).toString

/-- The symbol of a function without an exported name: readable, and unique by its hash. -/
private def funcSymbol (name : String) : String :=
  let plain := String.ofList ((name.toList.take 48).map fun c =>
    if c.isAlphanum || c == '_' || c == '.' then c else '.')
  s!"@app.f.{plain}.{short (Hash.Fast.hexStr name)}"

/-- The symbol of a data segment: its content, so that equal segments are one symbol. -/
private def dataSymbol (d : DataSeg) : String :=
  s!"@app.d.{Hash.Fast.hexStr s!"{max 1 d.align} {byteString d.bytes}"}"

/-! ## Mirrored functions -/

/-- A function of at most this weight is printed in the modules that call it. -/
private def mirrorWeight (f : Func) : Nat := if f.alwaysInline then 200 else 40

/-! ## Module keys

A module is printed only when no object is cached for its key, so the key holds everything
its text depends on: the compiler's identity (added by the caller) and what `keyOf` writes. -/

/-- One module: its text, printed on demand, and a key of everything that text depends on.
Without a key, the text itself is the key. -/
structure Part where
  key : Option String := none
  text : Unit → Except String String

/-- `xs` with every data segment named by `sym`: lowering numbers literals in program order. -/
private partial def renameData (sym : String → String) (xs : List Inst) : List Inst :=
  xs.map fun
    | .dataAddr d n => .dataAddr d (sym n)
    | .block l b => .block l (renameData sym b)
    | .loop l b => .loop l (renameData sym b)
    | .ite c t e => .ite c (renameData sym t) (renameData sym e)
    | .switch x w arms d =>
      .switch x w (arms.map fun (ks, b) => (ks, renameData sym b)) (renameData sym d)
    | i => i

private def tyKey (ts : List VTy) : String :=
  Hash.Fast.hexBytes (Flow.Serial.pushList .empty ts Flow.Serial.pushTy)

/-! ## Multi-module emission -/

/-- Emit `app` and the `cleverlibc` runtime as `numShards` LLVM IR modules that link into one
executable: the runtime module and `numShards - 1` application modules. When `numShards ≤ 1`
or `app` has one function, a 1-element array from `emitLLVM`.

`runtime` is lowered only if a module is printed that needs it, in a task of its own: a thread
that waits for a thunk keeps its place in the pool, so when the thunk itself waited for tasks
(`Par.parMap`) and the modules printed in parallel all waited for it, nothing could run them. `envKey` must determine it,
`single` is its field of that name, and `args` and `sandbox` are its others. -/
def emitLLVMShards (app : Flow.Module) (arm : Bool) (runtime : Thunk (Task (Except String Runtime)))
    (envKey : String) (single : Bool) (args : List (Array UInt8)) (sandbox : Option Sandbox)
    (darwin := false) (opts : Options := {}) (numShards : Nat := 1) (mirror := true) :
    Except String (Array Part) := do
  if numShards ≤ 1 || app.funcs.length ≤ 1 then
    return #[{ text := fun _ => do emitLLVM app arm (some (← runtime.get.get)) darwin opts }]
  let eff := min (numShards - 1) app.funcs.length
  let shardOf := partition app eff
  let crypto := app.funcs.any (Crypto.supported arm)
  let funcs := app.funcs.toArray
  let n := funcs.size
  -- Symbol and data tables, shared by all modules.
  -- the whole-module analyses, side by side
  let convTask := Task.spawn fun _ => conventions app arm false
  let recsTask := Task.spawn fun _ =>
    let tb := CallGraph.tailBounded app
    ((CallGraph.recursive app).erase "clv$sched$run").filter (!tb.contains ·)
  let freshTask := Task.spawn fun _ => Id.run do
    let mut fresh : Std.HashSet String := {}
    for _ in [:2] do
      fresh := app.funcs.foldl (fun h f => if returnsFresh h f then h.insert f.name else h) fresh
    return fresh
  let mut names : Std.HashMap String String := {}
  let mut funcByName : Std.HashMap String (Nat × Func) := {}
  let taken := Std.HashSet.ofList (app.funcs.filterMap (·.export_))
  for i in [:n] do
    let f := funcs[i]!
    let sym ← match f.export_ with
      | some exp => do
        unless validName exp do throw s!"LLVM: invalid export {exp}"
        let body := "clv_f_" ++ exp
        pure (if taken.contains body then funcSymbol f.name else "@" ++ body)
      | none => pure (funcSymbol f.name)
    names := names.insert f.name sym
    funcByName := funcByName.insert f.name (i, f)
  let mut dataMap : Std.HashMap String String := {}
  let mut dataByName : Std.HashMap String DataSeg := {}
  for d in app.datas, sym in Par.parMap dataSymbol app.datas.toArray (minChunk := 64) do
    dataMap := dataMap.insert d.name sym
    dataByName := dataByName.insert d.name d
  let dataAlign := Std.HashMap.ofList (app.datas.map fun d => (d.name, max 1 d.align))
  let thunks := Std.HashSet.ofList
    ("clv$dispatch" :: (Par.parMap (fun f => callbacks f.body) funcs (minChunk := 64)).toList.flatten)
  let secretFns := Std.HashSet.ofList app.secretFns
  let isSecret (nm : String) := secretFns.contains nm || secretFns.contains (nm.splitOn "$").head!
  let secretBodies := Std.HashMap.ofList (app.funcs.filterMap fun f =>
    if opts.scrub.getD f.name 0 == 0 then none else some (f.name, names.getD f.name "" ++ ".secret"))
  let leaves := if !crypto || darwin then {} else Std.HashMap.ofList (app.funcs.filterMap fun f =>
    if Crypto.supported arm f then some (f.name, names.getD f.name "" ++ ".hw") else none)
  let some (_, main) := app.exports.find? (·.1 == "clever_main") | throw "LLVM: missing main"
  let (cc, coldFns) := convTask.get
  let recs := recsTask.get
  let freshFns := freshTask.get
  -- A function that another module may print: a plain one, printed as one definition.
  let mirrorable (f : Func) : Bool :=
    f.export_.isNone && !f.musttail && !f.noinline && !coldFns.contains f.name &&
    !recs.contains f.name && !thunks.contains f.name && !freshFns.contains f.name &&
    !isSecret f.name && !secretBodies.contains f.name &&
    !f.name.startsWith "clv$sched$" && !f.name.startsWith "clv$locked$" &&
    !(crypto && (Crypto.group? arm f).isSome) &&
    countBody f.body ≤ mirrorWeight f && !(directCalls f.body).any leaves.contains
  -- The functions of every module, in the order of their symbols.
  let mut shardFuncs : Array (Array Nat) := Array.replicate eff #[]
  let syms := funcs.map fun f => names.getD f.name ""
  let order := (Array.range n).qsort fun i j => syms[i]! < syms[j]!
  for i in order do
    let k := shardOf[i]!
    shardFuncs := shardFuncs.set! k (shardFuncs[k]!.push i)
  -- Scan what each module needs, mirrored bodies included.
  let scanShard (k : Nat) : Array Nat × ShardNeeds := Id.run do
    let scan (needs : ShardNeeds) (i : Nat) : ShardNeeds := Id.run do
      let f := funcs[i]!
      let isSec := isSecret f.name && !f.musttail
      let group := if crypto then Crypto.group? arm f else none
      let hasHwCopy := !leaves.isEmpty && group.isNone && !recs.contains f.name && !f.musttail
      let mut needs := scanInsts true isSec hasHwCopy secretBodies leaves f.body needs
      needs := scanRuntimeHook true f needs
      if recs.contains f.name && (single || darwin) then needs := { needs with needsLocal := true }
      if secretBodies.contains f.name then needs := { needs with needsScrub := true }
      if crypto && !darwin then
        if group.isSome || (hasHwCopy && (directCalls f.body).any leaves.contains) then
          needs := { needs with needsCrypto := true }
      return needs
    let mut needs : ShardNeeds := {}
    for i in shardFuncs[k]! do needs := scan needs i
    -- Small callees of other modules, and theirs.
    let mut mirrors : Array Nat := #[]
    let mut seen : Std.HashSet Nat := {}
    let mut frontier := shardFuncs[k]!
    if mirror then
      for _ in [:2] do
        let mut next : Array Nat := #[]
        for i in frontier do
          for callee in directCalls funcs[i]!.body do
            if let some (ci, g) := funcByName.get? callee then
              if shardOf[ci]! != k && !seen.contains ci && mirrorable g then
                seen := seen.insert ci
                next := next.push ci
        mirrors := mirrors ++ next
        frontier := next
    mirrors := mirrors.qsort fun i j => syms[i]! < syms[j]!
    for i in mirrors do needs := scan needs i
    return (mirrors, needs)
  let scans := (Array.range eff).map fun k => Task.spawn fun _ => scanShard k
  -- What crosses modules.
  let mut shardMirrors : Array (Array Nat) := Array.mkEmpty eff
  let mut shardNeeds : Array ShardNeeds := Array.mkEmpty eff
  let mut crossShard : Std.HashSet String := {}
  let mut crossSys : Std.HashSet String := {}
  for k in [:eff] do
    let (mirrors, needs) := scans[k]!.get
    for callee in needs.funcs.toList do
      if let some (ci, _) := funcByName.get? callee then
        if shardOf[ci]! != k then crossShard := crossShard.insert callee
    for callee in needs.secretBodies.toList do
      if let some (ci, _) := funcByName.get? callee then
        if shardOf[ci]! != k then crossShard := crossShard.insert (callee ++ ".secret")
    for callee in needs.hwLeaves.toList do
      if let some (ci, _) := funcByName.get? callee then
        if shardOf[ci]! != k then crossShard := crossShard.insert (callee ++ ".hw")
    -- Runtime exports no module asks for stay `internal`, and `opt` drops them.
    for ext in needs.externs.toList do crossSys := crossSys.insert ext
    for h in needs.rtHooks.toList do crossSys := crossSys.insert h
    if needs.halloc then crossSys := crossSys.insert "sysio_alloc"
    if needs.hrealloc then crossSys := crossSys.insert "sysio_resize"
    if needs.hfree then crossSys := crossSys.insert "sysio_free"
    if needs.arenaEnter then crossSys := crossSys.insert "sysio_enter"
    if needs.arenaExit then crossSys := crossSys.insert "sysio_leave"
    if needs.par then crossSys := crossSys.insert "sysio_parallel"
    shardMirrors := shardMirrors.push mirrors
    shardNeeds := shardNeeds.push needs
  let header : M Unit := do
    line s!"target datalayout = \"{dataLayout arm darwin}\""
    line s!"target triple = \"{triple arm darwin}\""
  let text (st : State) : String :=
    "\n".intercalate (st.out.toList ++ st.decls.toList.mergeSort) ++ "\n"
  let runtimeModule (rt : Runtime) : M Unit := do
    header
    if crypto && !darwin then
      let idx ← getTheState (·.out.size)
      Crypto.probe arm
      promoteGlobalInternal idx
    let mut usedSyms : List String := []
    unless arm do
      line "@clv.writable = internal global i8 1"
      usedSyms := usedSyms ++ ["ptr @clv.writable"]
    unless darwin do
      -- `_start` and `sysabi_clone` call these from inline asm; keep them alive.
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
    entry arm darwin rt.args main.results rt.sandbox
    let ps := ", ".intercalate (rt.args.map fun _ => "ptr")
    declare s!"declare hidden {resultTy main.results} @clever_main({ps}) nounwind"
  let appModule (k : Nat) : M Unit := do
    -- What the runtime exports, for the declarations of this module.
    let mut sysExports : Std.HashMap String Func := {}
    unless shardNeeds[k]!.externs.isEmpty do
      let rt ← match runtime.get.get with
        | .ok rt => pure rt
        | .error e => throw e
      for sf in rt.flow.funcs do
        if let some exp := sf.export_ then
          sysExports := sysExports.insert exp sf
    let needs := shardNeeds[k]!
    let mirrored := Std.HashSet.ofList (shardMirrors[k]!.toList.map fun i => funcs[i]!.name)
    header
    -- Each module has its own copy of the data it reads; the linker keeps one.
    let datas := needs.datas.toList.filterMap dataByName.get?
    for ln in (datas.map fun d =>
        s!"{dataMap.getD d.name ""} = linkonce_odr hidden unnamed_addr constant [{d.bytes.size} x i8] {byteString d.bytes}, align {max 1 d.align}").mergeSort.eraseReps do
      line ln
    if needs.needsScrub then
      declare "declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)"
      line scrubber
    if needs.needsLocal then
      if single then declare "@clv.local = external hidden global ptr, align 8"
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
    -- Declare the functions of other modules that this one calls and does not print.
    for callee in needs.funcs.toList do
      if let some (ci, g) := funcByName.get? callee then
        if shardOf[ci]! != k && !mirrored.contains callee then
          let sym := names.getD callee ""
          let gCC := cc.getD callee ""
          let gParams := g.paramTys.map ty
          let gOwn := if freshFns.contains callee then "noalias noundef nonnull align 16 "
            else if callee == Heap.reserveFn || callee == Heap.cloneFn || callee == Heap.uniqueFn then
              "align 16 "
            else ""
          let gAttr := (if coldFns.contains callee then "cold " else "") ++ "nounwind"
          declare s!"declare hidden {gCC}{gOwn}{resultTy g.results} {sym}({", ".intercalate gParams}) {gAttr}"
    for callee in needs.secretBodies.toList do
      if let some (ci, g) := funcByName.get? callee then
        if shardOf[ci]! != k then
          if let some ssym := secretBodies.get? callee then
            let gCC := cc.getD callee ""
            declare s!"declare hidden {gCC}{resultTy g.results} {ssym}({", ".intercalate (g.paramTys.map ty)}) nounwind"
    for callee in needs.hwLeaves.toList do
      if let some (ci, g) := funcByName.get? callee then
        if shardOf[ci]! != k then
          if let some hsym := leaves.get? callee then
            declare s!"declare hidden fastcc {resultTy g.results} {hsym}({", ".intercalate (g.paramTys.map ty)}) nounwind"
    for (i, copy) in shardFuncs[k]!.map (·, false) ++ shardMirrors[k]!.map (·, true) do
      let f := funcs[i]!
      let scope ← getTheState (·.nextScope)
      let c : Context := {
        arm, darwin, system := false, single := false, crypto, names, data := dataMap,
        globals := [], bare := true, cc, coldFns, dataAlign,
        secretBodies, leaves, freshFns, zeroize := opts.zeroize, x86Level := opts.x86Level,
        cguCross := crossShard, cguSystem := true,
        exits := false, guarded := recs.contains f.name, secret := isSecret f.name }
      match (function c app opts f).run { nextScope := scope } with
      | .error e => throw s!"in {f.name}: {e}"
      | .ok (_, st) =>
        if st.nextScope > scope + f.extents.length + 1 then
          throw s!"in {f.name}: LLVM: alias scope count"
        let out := if !copy then st.out else st.out.map fun ln =>
          if ln.startsWith "define dso_local hidden " then
            "define available_externally hidden " ++ (ln.drop "define dso_local hidden ".length).toString
          else ln
        modify fun s => {
          s with
          nextScope := scope + f.extents.length + 1
          out := s.out.push ("\n".intercalate out.toList),
          decls := st.decls.fold (·.insert ·) s.decls }
  -- What the text of a module depends on. Keep in step with `appModule` and `runtimeModule`.
  let sorted (s : Std.HashSet String) : String := " ".intercalate s.toList.mergeSort
  let shared := s!"{envKey}|{arm} {darwin} {crypto} {leaves.isEmpty} {single} {opts.zeroize} {opts.x86Level}"
  let facts (name : String) : String :=
    match funcByName.get? name with
    | none => name
    | some (i, f) =>
      let group := if crypto then (Crypto.group? arm f).map (·.flag) else none
      let export_ := if f.export_.isSome then
          let sig := opts.exports.getD name {}
          s!"{f.export_} {reprStr sig}"
        else ""
      let flags := [coldFns.contains name, recs.contains name, isSecret name, freshFns.contains name,
        leaves.contains name, crossShard.contains name, crossShard.contains (name ++ ".secret"),
        crossShard.contains (name ++ ".hw")]
      s!"{name} {names.getD name ""} {cc.getD name ""}|{flags} {opts.scrub.get? name} {group} {export_} {tyKey f.paramTys} {tyKey f.results} {shardOf[i]!}"
  let factsOf : Std.HashMap String String := (Par.parMap (fun f => (f.name, facts f.name)) funcs
    (minChunk := 64)).foldl (fun h (name, x) => h.insert name x) (Std.HashMap.emptyWithCapacity n)
  let keyOf (k : Nat) : String := Id.run do
    let needs := shardNeeds[k]!
    let datas := (needs.datas.toList.filterMap dataByName.get?).map fun d =>
      s!"{dataMap.getD d.name ""} {max 1 d.align}"
    let callees := needs.funcs.toList ++ needs.secretBodies.toList ++ needs.hwLeaves.toList
    let mut b : ByteArray := .empty
    let text := [shared, s!"app {k}",
      s!"{[needs.halloc, needs.hrealloc, needs.hfree, needs.arenaEnter, needs.arenaExit, needs.par,
        needs.needsLocal, needs.needsCrypto, needs.needsStackLimit, needs.needsScrub]}",
      sorted needs.externs, sorted needs.rtHooks, "\n".intercalate datas.mergeSort,
      sorted needs.secretBodies, sorted needs.hwLeaves,
      "\n".intercalate (callees.map fun c => factsOf.getD c c).mergeSort.eraseReps]
    for t in text do b := Flow.Serial.pushStr b t
    let dataSym (n : String) := dataMap.getD n n
    for (i, copy) in shardFuncs[k]!.map (·, false) ++ shardMirrors[k]!.map (·, true) do
      let f := funcs[i]!
      b := Flow.Serial.pushBool b copy
      b := Flow.Serial.pushStr b (factsOf.getD f.name f.name)
      if f.musttail then b := Flow.Serial.pushStr b (" ".intercalate (TailCall.group app f))
      -- local names are only in error messages, and name literals by their number
      b := b.append (Flow.Serial.encodeFunc (fun _ => 0)
        { f with body := renameData dataSym f.body, locals := f.locals.map ({ · with name := "" }) })
    return Hash.Fast.hexBytes b
  let runtimeKey := Hash.Fast.hexStr
    s!"{shared}|runtime|{sorted crossSys}|{args}|{reprStr main.results}|{sandbox.map fun x => (x.fs, x.net, x.profile)}"
  -- numbered from 0: the key of a module does not change with the number before it
  let keys := (Array.range eff).map fun k => Task.spawn fun _ => keyOf k
  let render (m : M Unit) : Except String String := do
    let (_, st) ← m.run {}
    return text st
  let runtimePart : Part :=
    { key := some runtimeKey, text := fun _ => do render (runtimeModule (← runtime.get.get)) }
  return #[runtimePart] ++ (Array.range eff).map fun k =>
    { key := some keys[k]!.get, text := fun _ => render (appModule k) }

end Clever.Backend.LLVM.CGU
