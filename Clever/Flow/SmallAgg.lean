import Clever.Flow.IR
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Flow.SmallAgg — Register-return / scalarize small internal aggregates (PERF-CG-11)

For non-exported, non-address-taken, non-`par`, non-secret internal functions:
1. `sret` (`<= 16B`, 1..4 disjoint scalar slots) definitely written on all return paths:
   converts the hidden `sret` pointer parameter into multi-value scalar results
   (`Func.results`), rewriting all call sites in the module to store the returned
   scalars into the caller's destination buffer.
2. Read-only by-value aggregate parameters (`<= 16B`, 1..4 disjoint scalar slots,
   known extent >= max accessed byte, non-aliased):
   converts the pointer parameter into scalar parameters, rewriting all call sites
   in the module to load the slots before the call.

Strictly preserves soundness, `--tv=strict`, `@noabort`, and `Secret<T>` zeroization.
-/

namespace Clever.Flow.SmallAgg

private structure Slot where
  off : Nat
  w   : W
  deriving Repr, BEq, Inhabited

private structure FuncPlan where
  sretSlots  : Option (LocalId × List Slot) := none
  paramSlots : List (LocalId × List Slot) := []

private def isScalarSlotW : W → Bool
  | .w1 | .w8 | .w16 | .w32 | .w64 => true
  | .w128 => false

private def isSecretFn (secretSet : Std.HashSet String) (name : String) : Bool :=
  secretSet.contains name || secretSet.contains ((name.splitOn "$").headD name)

/-- Collect all `par` callees and direct-call counts across the whole module. -/
private partial def scanModuleCalls (xs : List Inst)
    (parSet : Std.HashSet String) (callCounts : Std.HashMap String Nat) :
    Std.HashSet String × Std.HashMap String Nat :=
  xs.foldl (fun (ps, cc) i => match i with
    | .par callee .. => (ps.insert callee, cc)
    | .call .direct _ callee _ => (ps, cc.insert callee (cc.getD callee 0 + 1))
    | .block _ b | .loop _ b => scanModuleCalls b ps cc
    | .ite _ t e =>
      let (ps, cc) := scanModuleCalls t ps cc
      scanModuleCalls e ps cc
    | .switch _ _ as d =>
      let (ps, cc) := as.foldl (fun (p, c) (_, b) => scanModuleCalls b p c) (ps, cc)
      scanModuleCalls d ps cc
    | _ => (ps, cc)) (parSet, callCounts)

/-- Collect `(allocaId -> size)` for all `alloca`s in `xs`. -/
private partial def allocaSizes (xs : List Inst) : Std.HashMap LocalId Nat :=
  xs.foldl (fun m i => match i with
    | .alloca d sz _ => m.insert d sz
    | .block _ b | .loop _ b => m.union (allocaSizes b)
    | .ite _ t e => (m.union (allocaSizes t)).union (allocaSizes e)
    | .switch _ _ as d =>
      let m := as.foldl (fun acc (_, b) => acc.union (allocaSizes b)) m
      m.union (allocaSizes d)
    | _ => m) {}

/-- Sort and validate a list of `(off, w)` slots: 1..4 slots, `off + w.bytes <= 16`,
consistent width per offset, and pairwise non-overlapping. -/
private def validateSlots (raw : List (Nat × W)) : Option (List Slot) := do
  guard (!raw.isEmpty)
  let mut byOff : Std.HashMap Nat W := {}
  for (off, w) in raw do
    guard (isScalarSlotW w && off + w.bytes ≤ 16)
    match byOff.get? off with
    | some w' => guard (w == w')
    | none => byOff := byOff.insert off w
  let sorted := byOff.toList.mergeSort (fun a b => a.1 ≤ b.1)
  guard (sorted.length ≥ 1 && sorted.length ≤ 4)
  -- Verify pairwise non-overlapping
  let mut prevEnd := 0
  let mut slots : Array Slot := #[]
  for (off, w) in sorted do
    guard (off ≥ prevEnd)
    prevEnd := off + w.bytes
    slots := slots.push { off, w }
  some slots.toList

/-- Check that operand `v` has exact bitvector type `.bv w` (rejects `.ptr` pointer slots!). -/
private def opHasExactBv (f : Func) (w : W) : Operand → Bool
  | .imm w' _ => w' == w
  | .local id => (f.findLocal? id).map (·.ty) == some (.bv w)

/-- Analyze `sretP` in `f.body`: check that `sretP` is ONLY used as `base` of fixed-offset
scalar stores (`<= 16B`, exact `.bv w` value — never `.ptr` pointer slots), collect all written slots. -/
private partial def analyzeSretUses (f : Func) (sretP : LocalId) (xs : List Inst) :
    Option (List (Nat × W)) := do
  let mut acc : List (Nat × W) := []
  let hasP (o : Operand) : Bool := o == .local sretP
  for i in xs do
    match i with
    | .store w a v =>
      guard (!hasP v)
      guard (!(a.index.any hasP))
      if hasP a.base then
        guard (a.index.isNone && a.scale == 0 && opHasExactBv f w v)
        acc := (a.offset, w) :: acc
    | .block _ b | .loop _ b =>
      acc := acc ++ (← analyzeSretUses f sretP b)
    | .ite c t e =>
      guard (!hasP c)
      acc := acc ++ (← analyzeSretUses f sretP t) ++ (← analyzeSretUses f sretP e)
    | .switch c _ as d =>
      guard (!hasP c)
      for (_, b) in as do acc := acc ++ (← analyzeSretUses f sretP b)
      acc := acc ++ (← analyzeSretUses f sretP d)
    | other =>
      guard (!(reads [other]).contains sretP && !(writes [other]).contains sretP)
  some acc

/-- Check if `xs` contains any `br` or `brIf` targeting `lbl`. -/
private partial def branchesTo (lbl : String) (xs : List Inst) : Bool :=
  xs.any fun i => match i with
    | .br l | .brIf _ l => l == lbl
    | .block _ b | .loop _ b => branchesTo lbl b
    | .ite _ t e => branchesTo lbl t || branchesTo lbl e
    | .switch _ _ as d => as.any (branchesTo lbl ·.2) || branchesTo lbl d
    | _ => false

/-- Check whether every path to every `ret []` (and fallthrough) definitely writes all `slotOffs`.
Returns `(allRetsOk, definitelyWrittenOnFallthrough, canFallthrough)`. -/
private partial def checkDefiniteWrites (sretP : LocalId) (slotOffs : List Nat)
    (initW : Std.HashSet Nat) (xs : List Inst) : Bool × Std.HashSet Nat × Bool := Id.run do
  let allDone (w : Std.HashSet Nat) : Bool := slotOffs.all w.contains
  let intersect (a b : Std.HashSet Nat) : Std.HashSet Nat :=
    a.fold (fun acc k => if b.contains k then acc.insert k else acc) {}
  let mut w := initW
  for i in xs do
    match i with
    | .store _ a _ =>
      if a.base == .local sretP && a.index.isNone then
        w := w.insert a.offset
    | .ret _ =>
      return (allDone w, w, false)
    | .trap .. =>
      return (true, w, false)
    | .br _ =>
      return (true, w, false)
    | .brIf .. =>
      pure ()
    | .block l b =>
      let (ok, wb, ft) := checkDefiniteWrites sretP slotOffs w b
      if !ok then return (false, w, true)
      if !branchesTo l b then
        if !ft then return (true, wb, false)
        w := wb
      -- else conservative: keep `w` from before the block
    | .loop _ b =>
      let (ok, _, _) := checkDefiniteWrites sretP slotOffs w b
      if !ok then return (false, w, true)
      -- conservative: keep `w` from before the loop
    | .ite _ t e =>
      let (okT, wt, ftT) := checkDefiniteWrites sretP slotOffs w t
      let (okE, we, ftE) := checkDefiniteWrites sretP slotOffs w e
      if !okT || !okE then return (false, w, true)
      match ftT, ftE with
      | false, false => return (true, w, false)
      | true, false => w := wt
      | false, true => w := we
      | true, true => w := intersect wt we
    | .switch _ _ as d =>
      let (okD, wd, ftD) := checkDefiniteWrites sretP slotOffs w d
      if !okD then return (false, w, true)
      let mut anyFt := ftD
      let mut joined := wd
      for (_, b) in as do
        let (okA, wa, ftA) := checkDefiniteWrites sretP slotOffs w b
        if !okA then return (false, w, true)
        if ftA then
          joined := if anyFt then intersect joined wa else wa
          anyFt := true
      if !anyFt then return (true, w, false)
      w := joined
    | _ => pure ()
  return (true, w, true)

/-- Analyze read-only pointer param `p` in `f`: check that `p` is ONLY used as `base` of
fixed-offset scalar loads (`<= 16B`, exact `bv w` destination type, not `.ptr`). -/
private partial def analyzeParamLoads (f : Func) (p : LocalId) (xs : List Inst) :
    Option (List (Nat × W)) := do
  let mut acc : List (Nat × W) := []
  let hasP (o : Operand) : Bool := o == .local p
  for i in xs do
    match i with
    | .load d w a =>
      guard (!(a.index.any hasP))
      if hasP a.base then
        guard (a.index.isNone && a.scale == 0)
        let some loc := f.findLocal? d | none
        guard (loc.ty == .bv w)
        acc := (a.offset, w) :: acc
    | .block _ b | .loop _ b =>
      acc := acc ++ (← analyzeParamLoads f p b)
    | .ite c t e =>
      guard (!hasP c)
      acc := acc ++ (← analyzeParamLoads f p t) ++ (← analyzeParamLoads f p e)
    | .switch c _ as d =>
      guard (!hasP c)
      for (_, b) in as do acc := acc ++ (← analyzeParamLoads f p b)
      acc := acc ++ (← analyzeParamLoads f p d)
    | other =>
      guard (!(reads [other]).contains p && !(writes [other]).contains p)
  some acc

/-- Known extent of parameter `p` in bytes from `f.extents`, if static. -/
private def paramExtentBytes? (f : Func) (p : LocalId) : Option Nat :=
  f.extents.findSome? fun (pid, cnt, stride) =>
    if pid == p then
      match cnt with
      | .imm _ n => some (n * stride)
      | _ => none
    else none

/-- Check call-site safety for candidate `sret` and `paramSlots` across all functions in `m`. -/
private partial def checkCallSitesInBody (callee : String) (sretOk : Bool)
    (paramReqs : List (Nat × Nat)) (caller : Func) (allocs : Std.HashMap LocalId Nat)
    (xs : List Inst) : Bool × List (Nat × Bool) := Id.run do
  let mut sOk := sretOk
  let mut pOk : Array (Nat × Bool) := paramReqs.toArray.map fun (idx, _) => (idx, true)
  let callerSret? : Option LocalId := if caller.sret then caller.params.head? else none
  let rec go (ys : List Inst) : Bool × Array (Nat × Bool) := Id.run do
    let mut s := sOk
    let mut p := pOk
    for i in ys do
      match i with
      | .call .direct _ name args =>
        if name == callee then
          -- Check sret arg: must be a local alloca or caller sret, distinct from other args
          if s then
            match args with
            | .local id :: rest =>
              let freshDst := allocs.contains id || callerSret? == some id
              if !freshDst || rest.contains (.local id) then
                s := false
            | _ => s := false
          -- Check each param requirement: arg must be local pointer with sufficient known size
          for k in [:p.size] do
            let (pIdx, ok) := p[k]!
            if ok then
              let minBytes := (paramReqs[k]!).2
              match args[pIdx]? with
              | some (.local id) =>
                let szOk := match allocs.get? id with
                  | some sz => sz ≥ minBytes
                  | none =>
                    match paramExtentBytes? caller id with
                    | some sz => sz ≥ minBytes
                    | none => false
                if !szOk then p := p.set! k (pIdx, false)
              | _ => p := p.set! k (pIdx, false)
      | .block _ b | .loop _ b =>
        let (s', p') := go b; s := s && s'
        for k in [:p.size] do p := p.set! k (p[k]!.1, p[k]!.2 && p'[k]!.2)
      | .ite _ t e =>
        let (s1, p1) := go t; let (s2, p2) := go e
        s := s && s1 && s2
        for k in [:p.size] do p := p.set! k (p[k]!.1, p[k]!.2 && p1[k]!.2 && p2[k]!.2)
      | .switch _ _ as d =>
        let (sd, pd) := go d
        s := s && sd
        for k in [:p.size] do p := p.set! k (p[k]!.1, p[k]!.2 && pd[k]!.2)
        for (_, b) in as do
          let (sa, pa) := go b
          s := s && sa
          for k in [:p.size] do p := p.set! k (p[k]!.1, p[k]!.2 && pa[k]!.2)
      | _ => pure ()
    return (s, p)
  let (s, p) := go xs
  return (s, p.toList)

/-- Compute scalarization plans for all eligible internal functions in `m`. -/
private def buildPlans (m : Module) : Std.HashMap String FuncPlan := Id.run do
  let secretSet : Std.HashSet String := m.secretFns.foldl (·.insert ·) {}
  let mut parSet : Std.HashSet String := {}
  let mut callCounts : Std.HashMap String Nat := {}
  for f in m.funcs do
    let (ps, cc) := scanModuleCalls f.body parSet callCounts
    parSet := ps; callCounts := cc
    -- a tail call must stay the last thing its function does: no stores after it
    if f.musttail then parSet := (callees f.body).foldl (·.insert ·) parSet
  let funcAllocs : Array (Func × Std.HashMap LocalId Nat) :=
    m.funcs.toArray.map fun f => (f, allocaSizes f.body)
  let mut plans : Std.HashMap String FuncPlan := {}
  for f in m.funcs do
    if f.export_.isSome || f.hw.isSome || f.musttail then continue
    if f.name.startsWith "clv$" || f.name.startsWith "gpu$" then continue
    if isSecretFn secretSet f.name || !f.secretParams.isEmpty then continue
    if parSet.contains f.name then continue
    if callCounts.getD f.name 0 == 0 then continue
    -- 1. Candidate `sret` scalarization
    let mut sretCand : Option (LocalId × List Slot) := none
    if f.sret && f.results.isEmpty then
      if let sretP :: _ := f.params then
        if !f.aliased.contains sretP then
          if let some raw := analyzeSretUses f sretP f.body then
            if let some slots := validateSlots raw then
              let offs := slots.map (·.off)
              let (okRets, wFt, ft) := checkDefiniteWrites sretP offs {} f.body
              if okRets && (!ft || offs.all wFt.contains) then
                sretCand := some (sretP, slots)
    -- 2. Candidate read-only aggregate param scalarizations
    let sretId? := sretCand.map (·.1)
    let mut paramCands : Array (Nat × LocalId × List Slot × Nat) := #[]
    for (pid, pIdx) in f.params.zipIdx do
      if sretId? == some pid then continue
      if f.sret && pIdx == 0 then continue
      let some loc := f.findLocal? pid | continue
      if loc.ty != .ptr || f.aliased.contains pid then continue
      if let some raw := analyzeParamLoads f pid f.body then
        if let some slots := validateSlots raw then
          let maxEnd := slots.foldl (fun acc sl => max acc (sl.off + sl.w.bytes)) 0
          paramCands := paramCands.push (pIdx, pid, slots, maxEnd)
    if sretCand.isNone && paramCands.isEmpty then continue
    -- 3. Verify call-site safety across all callers in `m`
    let mut sretOk := sretCand.isSome
    let paramReqs : List (Nat × Nat) := paramCands.toList.map fun (idx, _, _, me) => (idx, me)
    let mut paramOk : Array Bool := Array.replicate paramCands.size true
    -- Note: if `f.extents` already proves extent >= maxEnd for a param, call-site check is guaranteed
    let mut needSiteCheck : Array Bool := paramCands.map fun (_, pid, _, me) =>
      match paramExtentBytes? f pid with
      | some ext => ext < me
      | none => true
    for (caller, allocs) in funcAllocs do
      if (callees caller.body).contains f.name then
        let (sOk, pOks) := checkCallSitesInBody f.name sretOk paramReqs caller allocs caller.body
        sretOk := sretOk && sOk
        for k in [:paramOk.size] do
          if needSiteCheck[k]! then
            paramOk := paramOk.set! k (paramOk[k]! && (pOks[k]!).2)
    let finalSret := if sretOk then sretCand else none
    -- Respect max parameter count (<= 10)
    let baseParams := f.params.length - (if finalSret.isSome then 1 else 0)
    let mut curParams := baseParams
    let mut finalParams : Array (LocalId × List Slot) := #[]
    for k in [:paramCands.size] do
      if paramOk[k]! then
        let (_, pid, slots, _) := paramCands[k]!
        let delta := slots.length - 1
        if curParams + delta ≤ 10 then
          curParams := curParams + delta
          finalParams := finalParams.push (pid, slots)
    if finalSret.isSome || !finalParams.isEmpty then
      plans := plans.insert f.name { sretSlots := finalSret, paramSlots := finalParams.toList }
  return plans

private structure RWState where
  locals     : Array Local
  nextId     : LocalId
  loadBounds : Array (LocalId × Nat)

private abbrev RWM := StateM RWState

private def rwFresh (ty : VTy) (name : String) (mutable : Bool := false) : RWM LocalId := do
  let s ← get
  let id := s.nextId
  set { s with
    locals := s.locals.push { id, name, ty, mutable }
    nextId := id + 1 }
  pure id

private partial def rwCalleeBody (sretId? : Option LocalId) (sretMap : Std.HashMap Nat LocalId)
    (paramMap : Std.HashMap LocalId (Std.HashMap Nat LocalId))
    (hasSret : Bool) (retOps : List Operand) (xs : List Inst) :
    List Inst × Std.HashSet LocalId := Id.run do
  let mut out : Array Inst := #[]
  let mut dl : Std.HashSet LocalId := {}
  for i in xs do
    match i with
    | .store _ a v =>
      if let some sid := sretId? then
        if a.base == .local sid && a.index.isNone then
          if let some r := sretMap.get? a.offset then
            out := out.push (.mov r v)
            continue
      out := out.push i
    | .load d _ a =>
      if let .local pid := a.base then
        if a.index.isNone then
          if let some smap := paramMap.get? pid then
            if let some sp := smap.get? a.offset then
              out := out.push (.mov d (.local sp))
              dl := dl.insert d
              continue
      out := out.push i
    | .ret [] =>
      if hasSret then out := out.push (.ret retOps)
      else out := out.push (.ret [])
    | .block l b =>
      let (b', dl') := rwCalleeBody sretId? sretMap paramMap hasSret retOps b
      out := out.push (.block l b'); dl := dl.union dl'
    | .loop l b =>
      let (b', dl') := rwCalleeBody sretId? sretMap paramMap hasSret retOps b
      out := out.push (.loop l b'); dl := dl.union dl'
    | .ite c t e =>
      let (t', d1) := rwCalleeBody sretId? sretMap paramMap hasSret retOps t
      let (e', d2) := rwCalleeBody sretId? sretMap paramMap hasSret retOps e
      out := out.push (.ite c t' e'); dl := (dl.union d1).union d2
    | .switch c w as d =>
      let mut as' : Array (List Nat × List Inst) := #[]
      for (ks, b) in as do
        let (b', db) := rwCalleeBody sretId? sretMap paramMap hasSret retOps b
        as' := as'.push (ks, b'); dl := dl.union db
      let (d', dd) := rwCalleeBody sretId? sretMap paramMap hasSret retOps d
      out := out.push (.switch c w as'.toList d'); dl := dl.union dd
    | other => out := out.push other
  return (out.toList, dl)

private partial def rwCallBody (origParams : Std.HashMap String (List LocalId))
    (plans : Std.HashMap String FuncPlan) (xs : List Inst) : RWM (List Inst) := do
  let mut out : Array Inst := #[]
  for i in xs do
    match i with
    | .call .direct ds callee args =>
      if let some plan := plans.get? callee then
        let some origPs := origParams.get? callee | out := out.push i; continue
        let sretId? := plan.sretSlots.map (·.1)
        let mut sretArg? : Option Operand := none
        let mut preLoads : Array Inst := #[]
        let mut newArgs : Array Operand := #[]
        for (pid, arg) in origPs.zip args do
          if sretId? == some pid then
            sretArg? := some arg
          else if let some (_, slots) := plan.paramSlots.find? (·.1 == pid) then
            for (sl, idx) in slots.zipIdx do
              let tmp ← rwFresh (.bv sl.w) s!"carg_{idx}"
              preLoads := preLoads.push (.load tmp sl.w { base := arg, offset := sl.off })
              newArgs := newArgs.push (.local tmp)
          else
            newArgs := newArgs.push arg
        out := out ++ preLoads
        match plan.sretSlots, sretArg? with
        | some (_, slots), some sretArg =>
          let mut retIds : Array LocalId := #[]
          let mut postStores : Array Inst := #[]
          for (sl, idx) in slots.zipIdx do
            let r ← rwFresh (.bv sl.w) s!"cret_{idx}"
            retIds := retIds.push r
            postStores := postStores.push (.store sl.w { base := sretArg, offset := sl.off } (.local r))
          out := out.push (.call .direct retIds.toList callee newArgs.toList)
          out := out ++ postStores
        | _, _ =>
          out := out.push (.call .direct ds callee newArgs.toList)
      else
        out := out.push i
    | .block l b => out := out.push (.block l (← rwCallBody origParams plans b))
    | .loop l b => out := out.push (.loop l (← rwCallBody origParams plans b))
    | .ite c t e => out := out.push (.ite c (← rwCallBody origParams plans t) (← rwCallBody origParams plans e))
    | .switch c w as d =>
      let as' ← as.mapM fun (ks, b) => do pure (ks, ← rwCallBody origParams plans b)
      out := out.push (.switch c w as' (← rwCallBody origParams plans d))
    | other => out := out.push other
  return out.toList

/-- Rewrite callee `f` according to its `FuncPlan`. -/
private def rewriteCallee (plan : FuncPlan) (f : Func) : Func := Id.run do
  let act : RWM Func := do
    -- Allocate return slots if sret is scalarized
    let mut sretMap : Std.HashMap Nat LocalId := {}
    let mut retSlots : Array (LocalId × W) := #[]
    let mut initInsts : Array Inst := #[]
    let sretId? := plan.sretSlots.map (·.1)
    if let some (_, slots) := plan.sretSlots then
      for (sl, idx) in slots.zipIdx do
        let r ← rwFresh (.bv sl.w) s!"sret_{idx}" (mutable := true)
        sretMap := sretMap.insert sl.off r
        retSlots := retSlots.push (r, sl.w)
        initInsts := initInsts.push (.mov r (.imm sl.w 0))
    -- Allocate scalar params for scalarized pointer params
    let mut paramMap : Std.HashMap LocalId (Std.HashMap Nat LocalId) := {}
    let mut newParams : Array LocalId := #[]
    let mut droppedParams : Std.HashSet LocalId := {}
    if let some sid := sretId? then droppedParams := droppedParams.insert sid
    for p in f.params do
      if sretId? == some p then
        continue
      else if let some (_, slots) := plan.paramSlots.find? (·.1 == p) then
        droppedParams := droppedParams.insert p
        let mut smap : Std.HashMap Nat LocalId := {}
        for (sl, idx) in slots.zipIdx do
          let sp ← rwFresh (.bv sl.w) s!"sp_{p}_{idx}"
          smap := smap.insert sl.off sp
          newParams := newParams.push sp
        paramMap := paramMap.insert p smap
      else
        newParams := newParams.push p
    -- Rewrite body instructions
    let retOps := retSlots.toList.map fun (r, _) => Operand.local r
    let (body', droppedLoads) := rwCalleeBody sretId? sretMap paramMap plan.sretSlots.isSome retOps f.body
    -- If sret was converted to multi-value return, ensure fallthrough ends in `ret`
    let bodyFinal :=
      if plan.sretSlots.isSome then
        let needsRet := match body'.getLast? with
          | some (.ret _) | some (.trap ..) => false
          | _ => true
        initInsts.toList ++ body' ++ (if needsRet then [.ret retOps] else [])
      else
        body'
    let st ← get
    let newResults :=
      if plan.sretSlots.isSome then retSlots.toList.map fun (_, w) => VTy.bv w
      else f.results
    let newLoadBounds := st.loadBounds.toList.filter fun (id, _) => !droppedLoads.contains id
    return { f with
      params := newParams.toList
      results := newResults
      locals := st.locals.toList
      body := bodyFinal
      sret := if plan.sretSlots.isSome then false else f.sret
      readOnly := f.readOnly.filter (!droppedParams.contains ·)
      aliased := f.aliased.filter (!droppedParams.contains ·)
      extents := f.extents.filter fun (id, _, _) => !droppedParams.contains id
      loadBounds := newLoadBounds
    }
  (act.run { locals := f.locals.toArray, nextId := f.nextLocalId, loadBounds := f.loadBounds.toArray }).1

/-- Rewrite call sites in `f` for all callees present in `plans`. -/
private def rewriteCallSites (origParams : Std.HashMap String (List LocalId))
    (plans : Std.HashMap String FuncPlan) (f : Func) : Func × Bool := Id.run do
  let hasPlanCall := (callees f.body).any plans.contains
  if !hasPlanCall then return (f, false)
  let (body', st) := (rwCallBody origParams plans f.body).run {
    locals := f.locals.toArray, nextId := f.nextLocalId, loadBounds := f.loadBounds.toArray
  }
  return ({ f with body := body', locals := st.locals.toList }, true)

/-- Run small-aggregate register-return and scalar-param pass on `m`.
Returns `(m', changedFuncs)`. -/
def runModule (m : Module) : Module × Std.HashSet String := Id.run do
  let plans := buildPlans m
  if plans.isEmpty then return (m, {})
  let origParams : Std.HashMap String (List LocalId) :=
    m.funcs.foldl (fun h f => h.insert f.name f.params) {}
  let mut changed : Std.HashSet String := {}
  let mut out : Array Func := #[]
  for f in m.funcs do
    let (f1, ch1) := match plans.get? f.name with
      | some p => (rewriteCallee p f, true)
      | none => (f, false)
    let (f2, ch2) := rewriteCallSites origParams plans f1
    if ch1 || ch2 then changed := changed.insert f2.name
    out := out.push f2
  return ({ m with funcs := out.toList }, changed)

end Clever.Flow.SmallAgg
