import Clever.Gpu.Emit
import Clever.Backend.SPIRV.Words

/-! Native SPIR-V 1.5 for Vulkan. IDs, typed constants, and types are shared by the
module. Each entry point owns its interface variables. Function variables are hoisted
to the entry block while initializers stay at their source execution point. -/
namespace Clever.Backend.SPIRV
open Clever.Gpu

-- SPIR-V storage classes and interface decorations used by Vulkan.
private abbrev uniformConstant := 0
private abbrev inputStorage := 1
private abbrev outputStorage := 3
private abbrev workgroupStorage := 4
private abbrev functionStorage := 7
private abbrev storageBuffer := 12

private abbrev blockDecoration := 2
private abbrev arrayStrideDecoration := 6
private abbrev specIdDecoration := 1
private abbrev builtInDecoration := 11
private abbrev flatDecoration := 14
private abbrev nonWritableDecoration := 24
private abbrev locationDecoration := 30
private abbrev bindingDecoration := 33
private abbrev descriptorSetDecoration := 34
private abbrev offsetDecoration := 35
private abbrev nonUniformDecoration := 5300

private structure Value where
  ty : Ty
  id : Nat
  /-- A storage class denotes an address. Ordinary values have no storage class. -/
  storage : Option Nat := none
  deriving Inhabited

private structure Builder where
  m : Gpu.Module
  next : Nat := 1
  entries : Array Nat := #[]
  modes : Array Nat := #[]
  debug : Array Nat := #[]
  decorations : Array Nat := #[]
  types : Array Nat := #[]
  globals : Array Nat := #[]
  functions : Array Nat := #[]
  interned : List ((Op × List Nat) × Nat) := []
  /-- Records, by name, and whether the type carries a buffer layout. -/
  records : List ((String × Bool) × Nat) := []
  /-- Arrays with an `ArrayStride`. -/
  laidArrays : List (Ty × Nat) := []
  funcs : List (String × Nat) := []
  -- Per-function state.
  bindings : List (String × Value) := []
  vars : Array Nat := #[]
  body : Array Nat := #[]
  label : Nat := 0
  outVars : List (Field × Nat) := []
  /-- The entry point's element counts for `Array<T>` bindings, and the binding names in order. -/
  lengths : Option Value := none
  unsized : List String := []
  /-- Specialization constants by index. -/
  specs : List (Nat × Nat) := []
  /-- Images loaded from a texture table with a possibly divergent index. -/
  nonUniform : List Nat := []
  deriving Inhabited

private abbrev M := StateT Builder (Except String)
private def fresh : M Nat := do
  let n := (← get).next
  modify fun s => { s with next := n + 1 }
  return n

private def inst (op : Op) (args : List Nat) : M Unit :=
  modify fun s => { s with body := s.body ++ instruction op args }

private def mark (id : Nat) : M Unit := do
  inst .Label [id]
  modify fun s => { s with label := id }

private def nameId (id : Nat) (n : String) : M Unit :=
  modify fun s => { s with debug := s.debug ++ instruction .Name (id :: stringWords n) }

private def decorate (id deco : Nat) (args : List Nat := []) : M Unit :=
  modify fun s => { s with decorations := s.decorations ++ instruction .Decorate (id :: deco :: args) }

private def memberOffset (id index bytes : Nat) : M Unit := modify fun s =>
  { s with decorations := s.decorations ++ instruction .MemberDecorate [id, index, offsetDecoration, bytes] }

private def intern (op : Op) (args : List Nat) (constTy : Option Nat := none) : M Nat := do
  let key := (op, constTy.toList ++ args)
  if let some n := (← get).interned.lookup key then return n
  let n ← fresh
  modify fun s => { s with interned := (key, n) :: s.interned,
                           types := s.types ++ instruction op (constTy.toList ++ [n] ++ args) }
  return n

private def recordOf (n : String) : M Record := do
  let some r := (← get).m.records.find? (·.name == n) | throw s!"unknown shader record {n}"
  return r

/-- The type of `t`. Vulkan wants explicit layouts (`Offset`, `ArrayStride`) on what a storage
buffer holds and forbids them in every other storage class, so an aggregate has two types:
`laid` for buffers and a plain one for values, variables and `@shared` arrays. `loadVal` and
`store` convert between them. -/
private partial def typeId (t : Ty) (laid := false) : M Nat := do
  match t with
  | .unit => intern .TypeVoid []
  | .bool => intern .TypeBool []
  | .num scalar lanes =>
    let base ← match scalar with
      | .f32 => intern .TypeFloat [32]
      | .u32 => intern .TypeInt [32, 0]
      | .i32 => intern .TypeInt [32, 1]
    if lanes == 1 then return base else intern .TypeVector [base, lanes]
  | .sampler => intern .TypeSampler []
  | .texture depth => intern .TypeImage [← typeId f32, 1, depth.toNat, 0, 0, 1, 0]
  | .accel _ => intern .TypeAccelerationStructureKHR []
  | .rayQuery _ => intern .TypeRayQueryKHR []
  | .mat4x3 => intern .TypeMatrix [← typeId (.num .f32 3), 4]
  -- An array of descriptors has no stride either.
  | .runtimeArray (.texture d) => intern .TypeRuntimeArray [← typeId (.texture d)]
  | .array .. | .runtimeArray _ =>
    let (op, el, count) ← match t with
      | .array el count => pure (Op.TypeArray, el, [← intern .Constant [count] (← typeId u32)])
      | .runtimeArray el => pure (.TypeRuntimeArray, el, [])
      | _ => throw "expected an array"
    let args := (← typeId el laid) :: count
    unless laid do return ← intern op args
    if let some id := (← get).laidArrays.lookup t then return id
    let id ← fresh
    modify fun s => { s with laidArrays := (t, id) :: s.laidArrays, types := s.types ++ instruction op (id :: args) }
    decorate id arrayStrideDecoration [(← get).m.byteSize el]
    return id
  | .record n =>
    if let some id := (← get).records.lookup (n, laid) then return id
    let r ← recordOf n
    let args ← r.fields.mapM (typeId ·.ty)
    let id ← fresh
    modify fun s => { s with records := ((n, laid), id) :: s.records,
                             types := s.types ++ instruction .TypeStruct (id :: args) }
    nameId id (typeName .wgsl t)
    for ((field, off), i) in (r.fields.zip r.layout.offsets).zipIdx do
      if laid then memberOffset id i off
      modify fun s => { s with debug := s.debug ++ instruction .MemberName ([id, i] ++ stringWords (fieldName field.name)) }
    return id

private def constant (t : Ty) (bits : Nat) : M Value := do
  let id ← if t == .bool then intern (if bits == 0 then .ConstantFalse else .ConstantTrue) [] (← typeId t)
    else intern .Constant [bits] (← typeId t)
  return ⟨t, id, none⟩

private def resultId (op : Op) (ty : Nat) (args : List Nat) : M Nat := do
  let n ← fresh
  inst op ([ty, n] ++ args)
  return n

private def result (op : Op) (ty : Ty) (args : List Nat) : M Value := do
  return ⟨ty, ← resultId op (← typeId ty) args, none⟩

private def loadVal (v : Value) : M Value := do
  if v.storage == some storageBuffer && (v.ty matches .record _) then
    let raw ← resultId .Load (← typeId v.ty true) [v.id]
    return ← result .CopyLogical v.ty [raw]
  if v.storage.isSome && !v.ty.isQuery then result .Load v.ty [v.id] else return v

private def store (dest v : Value) : M Unit := do
  let mut id := v.id
  if dest.storage == some storageBuffer && (v.ty matches .record _) then
    id ← resultId .CopyLogical (← typeId v.ty true) [v.id]
  inst .Store [dest.id, id]

private def ptr (sc ty : Nat) := intern .TypePointer [sc, ty]

private def newVar (t : Ty) (sc : Nat) : M Value := do
  let pt ← ptr sc (← typeId t)
  let id ← fresh
  let words := instruction .Variable [pt, id, sc]
  if sc == functionStorage then modify fun s => { s with vars := s.vars ++ words }
  else modify fun s => { s with globals := s.globals ++ words }
  return ⟨t, id, some sc⟩

private def access (base : Value) (t : Ty) (index : Nat) : M Value := do
  let some sc := base.storage | throw "expected a storage address"
  let id ← resultId .AccessChain (← ptr sc (← typeId t (sc == storageBuffer))) [base.id, index]
  return ⟨t, id, some sc⟩

private def bind (n : String) (v : Value) : M Unit :=
  modify fun s => { s with bindings := (n, v) :: s.bindings }

private def lookupVar (n : String) : M Value := do
  let some v := (← get).bindings.lookup n | throw s!"unbound shader local {n}"
  return v

private def splat (v : Value) (lanes : Nat) : M Value := do
  let .num s 1 := v.ty | throw "expected scalar"
  result .CompositeConstruct (.num s lanes) (List.replicate lanes v.id)

/-- `v` as an integer, saturating, with NaN as 0: what Metal computes. SPIR-V leaves a value
outside the integer's range undefined, so the conversion only ever sees one inside it. -/
private def floatToInt (scalar : Scalar) (lanes : Nat) (v : Value) : M Value := do
  let to := Ty.num scalar lanes
  let bools ← if lanes == 1 then typeId .bool else intern .TypeVector [← typeId .bool, lanes]
  let const (t : Ty) (bits : Nat) : M Nat := do
    let c ← constant t bits
    return (← if lanes == 1 then pure c else splat c lanes).id
  let signed := scalar == .i32
  -- The range [lo, hi) in binary32, and the integers at and beyond its ends.
  let lo ← const f32 (if signed then 0xcf000000 else 0)
  let hi ← const f32 (if signed then 0x4f000000 else 0x4f800000)
  let atLeast ← resultId .FOrdGreaterThanEqual bools [v.id, lo]
  let below ← resultId .FOrdLessThan bools [v.id, hi]
  let inside ← resultId .LogicalAnd bools [atLeast, below]
  let safe ← result .Select v.ty [inside, v.id, ← const f32 0]
  let int ← result (if signed then .ConvertFToS else .ConvertFToU) to [safe.id]
  let above ← resultId .FOrdGreaterThanEqual bools [v.id, hi]
  let int ← result .Select to [above, ← const (.num scalar 1) (if signed then 0x7fffffff else 0xffffffff), int.id]
  if !signed then return int
  let under ← resultId .FOrdLessThan bools [v.id, lo]
  result .Select to [under, ← const i32 0x80000000, int.id]

private def construct (t : Ty) (args : List Value) : M Value := do
  if let .num scalar lanes := t then
    if let [v] := args then
      if v.ty == t then return v
      if let .num src count := v.ty then
        if count == 1 && lanes > 1 then return ← splat v lanes
        if src == .f32 && scalar != .f32 then return ← floatToInt scalar lanes v
        let op := match src, scalar with
          | .u32, .f32 => Op.ConvertUToF | .i32, .f32 => .ConvertSToF | _, _ => .Bitcast
        return ← result op t [v.id]
  result .CompositeConstruct t (args.map (·.id))

private def binary (op : String) (a b : Value) : M Value := do
  let float := a.ty matches .num .f32 _
  let signed := a.ty == i32
  if op == "*" && a.ty == .mat4x3 then return ← result .MatrixTimesVector (.num .f32 3) [a.id, b.id]
  if op == "*" && b.ty == .mat4x3 then return ← result .VectorTimesMatrix (.num .f32 4) [a.id, b.id]
  if op == "*" && a.ty != b.ty then
    let (v, scalar) := if a.ty == f32 then (b, a) else (a, b)
    return ← result .VectorTimesScalar v.ty [v.id, scalar.id]
  let code ← match op with
    | "+" => pure (if float then Op.FAdd else .IAdd)
    | "-" => pure (if float then .FSub else .ISub)
    | "*" => pure (if float then .FMul else .IMul)
    | "/" => pure .FDiv
    | "<<" => pure .ShiftLeftLogical | ">>" => pure .ShiftRightLogical
    | "&" => pure .BitwiseAnd | "|" => pure .BitwiseOr | "^" => pure .BitwiseXor
    | "==" => pure (if float then .FOrdEqual else if a.ty == .bool then .LogicalEqual else .IEqual)
    | "!=" => pure (if float then .FUnordNotEqual else if a.ty == .bool then .LogicalNotEqual else .INotEqual)
    | "<" => pure (if float then .FOrdLessThan else if signed then .SLessThan else .ULessThan)
    | "<=" => pure (if float then .FOrdLessThanEqual else if signed then .SLessThanEqual else .ULessThanEqual)
    | ">" => pure (if float then .FOrdGreaterThan else if signed then .SGreaterThan else .UGreaterThan)
    | ">=" => pure (if float then .FOrdGreaterThanEqual else if signed then .SGreaterThanEqual else .UGreaterThanEqual)
    | _ => throw s!"unsupported shader operator {op}"
  let cmp := ["==", "!=", "<", "<=", ">", ">="].contains op
  result code (if cmp then .bool else a.ty) [a.id, b.id]

private def barrier : M Unit := do
  -- Workgroup execution and memory scope, AcquireRelease | WorkgroupMemory.
  let scope := (← constant u32 2).id
  inst .ControlBarrier [scope, scope, (← constant u32 264).id]

/-- Traces force opaque triangle traversal (ray flag `Opaque`), so AABBs are never
confirmed and OpRayQueryProceedKHR runs to completion to find the nearest triangle. A step
query (`rayQueryBegin`, no ray flags) honors geometry opacity and leaves Proceed to the
program, which confirms candidates itself. Vulkan ray queries have no time operand: a
motion trace drops `time`, and the manifest reports it. The query stays in Function memory. -/
private def traceRay (n : String) (args : List Value) : M Value := do
  let (scene, origin, dir, tmin, tmax, mask) ← match n, args with
    | "rayQueryTrace", [scene, origin, tmin, dir, tmax] => pure (scene, origin, dir, tmin, tmax, none)
    | _, scene :: origin :: dir :: tmin :: tmax :: mask :: _ => pure (scene, origin, dir, tmin, tmax, some mask)
    | _, _ => throw "invalid ray query"
  let step := n == "rayQueryBegin"
  let q ← newVar (.rayQuery (if step then .step else .trace (n == "rayQueryTraceMotion"))) functionStorage
  -- Opaque; `rayQueryTraceAny` also stops at the first hit (TerminateOnFirstHit).
  let flags ← constant u32 (if step then 0 else if n == "rayQueryTraceAny" then 5 else 1)
  let mask ← match mask with | some v => pure v | none => constant u32 255
  inst .RayQueryInitializeKHR [q.id, scene.id, flags.id, mask.id, origin.id, tmin.id, dir.id, tmax.id]
  if step then return q
  let header ← fresh
  let next ← fresh
  let doneId ← fresh
  inst .Branch [header]
  mark header
  let more ← result .RayQueryProceedKHR .bool [q.id]
  inst .LoopMerge [doneId, next, 0]
  inst .BranchConditional [more.id, next, doneId]
  mark next
  inst .Branch [header]
  mark doneId
  return q

private def intrinsic (n : String) (args : List Value) : M Value := do
  let ids := args.map (·.id)
  if n == "workgroupBarrier" then
    barrier
    return ⟨.unit, 0, none⟩
  if queryConstructors.contains n then return ← traceRay n args
  let first := args.head!
  match n with
  | "rayQueryProceed" => return ← result .RayQueryProceedKHR .bool [first.id]
  | "rayQueryConfirmIntersection" | "rayQueryTerminate" =>
    inst (if n == "rayQueryTerminate" then .RayQueryTerminateKHR else .RayQueryConfirmIntersectionKHR) [first.id]
    return ⟨.unit, 0, none⟩
  | _ => pure ()
  if n.startsWith "rayQuery" then
    -- Intersection 1 reads committed state, 0 the current candidate.
    let candidate := n.startsWith "rayQueryCandidate"
    let ops := [first.id, (← constant u32 (if candidate then 0 else 1)).id]
    let field := if candidate then n.drop "rayQueryCandidate".length else
      if n.startsWith "rayQueryCommitted" then n.drop "rayQueryCommitted".length else n.drop "rayQuery".length
    match field.toString with
    | "Hit" =>
      -- Committed type 1 is a triangle; candidate type 0 is a triangle.
      let kind ← result .RayQueryGetIntersectionTypeKHR u32 ops
      return ← binary "==" kind (← constant u32 (if candidate then 0 else 1))
    | "T" => return ← result .RayQueryGetIntersectionTKHR f32 ops
    | "InstanceId" => return ← result .RayQueryGetIntersectionInstanceIdKHR u32 ops
    | "UserInstanceId" => return ← result .RayQueryGetIntersectionInstanceCustomIndexKHR u32 ops
    | "PrimId" => return ← result .RayQueryGetIntersectionPrimitiveIndexKHR u32 ops
    | "Bary" => return ← result .RayQueryGetIntersectionBarycentricsKHR (.num .f32 2) ops
    | "FrontFace" => return ← result .RayQueryGetIntersectionFrontFaceKHR .bool ops
    | "ObjectToWorld" => return ← result .RayQueryGetIntersectionObjectToWorldKHR .mat4x3 ops
    | "WorldToObject" => return ← result .RayQueryGetIntersectionWorldToObjectKHR .mat4x3 ops
    | _ => throw s!"unknown ray operation {n}"
  if n.startsWith "tex" then
    let .texture depth := first.ty | throw "expected texture"
    let color := Ty.num .f32 4
    let v ← if n == "texLoad" then result .ImageFetch color [first.id, ids[1]!, 2, ids[2]!]
      else do
        let combined ← resultId .SampledImage (← intern .TypeSampledImage [← typeId first.ty]) [first.id, ids[1]!]
        if (← get).nonUniform.contains first.id then decorate combined nonUniformDecoration
        if n == "texSample" then result .ImageSampleImplicitLod color [combined, ids[2]!]
        else
          let lod ← construct f32 [args[3]!]
          result .ImageSampleExplicitLod color [combined, ids[2]!, 2, lod.id]
    if depth then return ← result .CompositeExtract f32 [v.id, 0]
    return v
  match n with
  | "dpdx" => result .DPdx first.ty ids | "dpdy" => result .DPdy first.ty ids
  | "fwidth" => result .Fwidth first.ty ids | "dot" => result .Dot f32 ids
  | "simdShuffle" => result .GroupNonUniformShuffle first.ty ((← constant u32 3).id :: ids)
  | _ =>
    let code ← match n with
      | "abs" => pure 4 | "floor" => pure 8 | "fract" => pure 10 | "pow" => pure 26
      | "exp2" => pure 29 | "log2" => pure 30 | "sqrt" => pure 31
      | "min" => pure (if first.ty == u32 then 38 else 37) | "max" => pure 40
      | "clamp" => pure 43 | "mix" => pure 46 | "smoothstep" => pure 49 | "normalize" => pure 69
      | _ => throw s!"unsupported shader intrinsic {n}"
    let mut operands := ids
    if n == "mix" && first.ty != args[2]!.ty then
      if let .num _ lanes := first.ty then operands := ids.take 2 ++ [(← splat args[2]! lanes).id]
    result .ExtInst first.ty ([1, code] ++ operands)

/-- The host's element count of the unsized binding `n`. -/
private def elementCount (n : String) : M Value := do
  let s ← get
  let some lengths := s.lengths | throw "missing element counts"
  let some k := s.unsized.idxOf? n | throw s!"unknown unsized binding {n}"
  loadVal (← access lengths u32 (← constant u32 k).id)

private partial def expression (e : Expr) (address : Bool := false) : M Value := do
  match e with
  | .call (.intrinsic "$nonEmpty") [.var n] => binary "!=" (← elementCount n) (← constant u32 0)
  | .guarded n t e =>
    let test ← binary "!=" (← elementCount n) (← constant u32 0)
    let empty ← if t == .unit then pure 0 else intern .ConstantNull [] (← typeId t)
    let fromId := (← get).label
    let run ← fresh
    let merge ← fresh
    inst .SelectionMerge [merge, 0]
    inst .BranchConditional [test.id, run, merge]
    mark run
    let v ← expression e
    let predId := (← get).label
    inst .Branch [merge]
    mark merge
    if t == .unit then return v
    result .Phi t [empty, fromId, v.id, predId]
  | .literal _ t bits => constant t bits
  | .var n =>
    let v ← lookupVar n
    if address then return v else loadVal v
  | .call (.intrinsic "$lastIndex") [.var n] => binary "-" (← elementCount n) (← constant u32 1)
  | .index a i =>
    let base ← expression a true
    let el ← match base.ty with
      | .array el _ | .runtimeArray el => pure el
      | _ => throw "expected array"
    let p ← access base el (← expression i).id
    if el matches .texture _ then
      -- The index may diverge, so every handle derived from it is NonUniform.
      decorate p.id nonUniformDecoration
      let v ← loadVal p
      decorate v.id nonUniformDecoration
      modify fun s => { s with nonUniform := v.id :: s.nonUniform }
      return v
    if address then return p else loadVal p
  | .field a n false =>
    -- A field of a record in a buffer is loaded alone, not taken out of a load of the record.
    let v ← match a with
      | .var _ | .index .. => expression a true
      | _ => expression a
    let .record rn := v.ty | throw "expected a record"
    let fs := (← recordOf rn).fields
    let i := fs.findIdx (·.name == n)
    if v.storage == some storageBuffer then
      loadVal (← access v fs[i]!.ty (← constant u32 i).id)
    else result .CompositeExtract fs[i]!.ty [(← loadVal v).id, i]
  | .field a n sw =>
    let v ← expression a
    if sw then
      let .num s _ := v.ty | throw "expected a vector"
      let lanes := n.toList.map fun c => "xyzw".toList.idxOf c
      if lanes.length == 1 then result .CompositeExtract (.num s 1) [v.id, lanes.head!]
      else result .VectorShuffle (.num s lanes.length) ([v.id, v.id] ++ lanes)
    else
      let .record rn := v.ty | throw "expected a record"
      let fs := (← recordOf rn).fields
      let i := fs.findIdx (·.name == n)
      result .CompositeExtract fs[i]!.ty [v.id, i]
  | .unary op a =>
    let v ← expression a
    result (if op == "!" then .LogicalNot else .FNegate) v.ty [v.id]
  | .binary op a b =>
    let lhs ← expression a
    if op == "&&" || op == "||" then
      let fromId := (← get).label
      let rhs ← fresh
      let merge ← fresh
      inst .SelectionMerge [merge, 0]
      inst .BranchConditional ([lhs.id] ++ (if op == "&&" then [rhs, merge] else [merge, rhs]))
      mark rhs
      let v ← expression b
      let predId := (← get).label
      inst .Branch [merge]
      mark merge
      result .Phi .bool [lhs.id, fromId, v.id, predId]
    else binary op lhs (← expression b)
  | .call (.intrinsic "atomicAdd") [dest, x] =>
    let p ← expression dest true
    let v ← expression x
    -- Relaxed; Device scope for buffers, Workgroup for @shared arrays.
    let scope ← constant u32 (if p.storage == some storageBuffer then 1 else 2)
    result .AtomicIAdd u32 [p.id, scope.id, (← constant u32 0).id, v.id]
  | .call fn xs =>
    let vs ← xs.mapM fun x => expression x
    match fn with
    | .construct t => construct t vs
    | .intrinsic n => intrinsic n vs
    | .helper n =>
      let some f := (← get).m.funcs.find? (·.name == n) | throw s!"unknown shader helper {n}"
      let some id := (← get).funcs.lookup n | throw s!"missing function ID for {n}"
      result .FunctionCall f.result (id :: vs.map (·.id))


private partial def block (f : Gpu.Func) (ss : List Stmt) : M Unit := do
  let env := (← get).bindings
  for s in ss do
    match s with
    | .decl n t mutVar x =>
      let v ← expression x
      if mutVar then
        let p ← newVar t functionStorage
        inst .Store [p.id, v.id]
        bind n p
      else bind n v
    | .assign dest x =>
      let p ← expression dest true
      store p (← expression x)
    | .eval x => discard <| expression x
    | .ret none => inst .Return []
    | .ret (some x) =>
      let v ← expression x
      if f.stage == .helper then inst .ReturnValue [v.id]
      else
        for ((field, outId), i) in (← get).outVars.zipIdx do
          let mut value ← if f.result matches .record _ then result .CompositeExtract field.ty [v.id, i] else pure v
          if field.attr == .builtin "position" then
            -- Vulkan's positive-height viewport has its Y axis opposite Metal/WebGPU.
            let coords ← (List.range 4).mapM fun j => result .CompositeExtract f32 [value.id, j]
            let y ← result .FNegate f32 [coords[1]!.id]
            value ← construct field.ty [coords[0]!, y, coords[2]!, coords[3]!]
          inst .Store [outId, value.id]
        inst .Return []
    | .branch cond yes no =>
      let test ← expression cond
      let left ← fresh
      let right ← fresh
      let joinId ← fresh
      inst .SelectionMerge [joinId, 0]
      inst .BranchConditional [test.id, left, right]
      mark left
      block f yes
      inst .Branch [joinId]
      mark right
      block f no
      inst .Branch [joinId]
      mark joinId
    | .range n lo hi ss =>
      let p ← newVar u32 functionStorage
      inst .Store [p.id, (← expression lo).id]
      let header ← fresh
      let cond ← fresh
      let runId ← fresh
      let stepId ← fresh
      let doneId ← fresh
      inst .Branch [header]
      mark header
      inst .LoopMerge [doneId, stepId, 0]
      inst .Branch [cond]
      mark cond
      let test ← binary "<" (← loadVal p) (← expression hi)
      inst .BranchConditional [test.id, runId, doneId]
      mark runId
      let outer := (← get).bindings
      bind n p
      block f ss
      modify fun s => { s with bindings := outer }
      inst .Branch [stepId]
      mark stepId
      let next ← binary "+" (← loadVal p) (← constant u32 1)
      inst .Store [p.id, next.id]
      inst .Branch [header]
      mark doneId
    | .loop c ss =>
      let header ← fresh
      let condId ← fresh
      let runId ← fresh
      let stepId ← fresh
      let doneId ← fresh
      inst .Branch [header]
      mark header
      inst .LoopMerge [doneId, stepId, 0]
      inst .Branch [condId]
      mark condId
      let test ← expression c
      inst .BranchConditional [test.id, runId, doneId]
      mark runId
      block f ss
      inst .Branch [stepId]
      mark stepId
      inst .Branch [header]
      mark doneId
  modify fun s => { s with bindings := env }

private def ioVar (f : Gpu.Func) (field : Field) (out : Bool) : M Value := do
  let v ← newVar field.ty (if out then outputStorage else inputStorage)
  nameId v.id (entryName f ++ (if out then "_out_" else "_in_") ++ fieldName field.name)
  match field.attr with
  | .location n =>
    decorate v.id locationDecoration [n]
    if (f.stage == .fragment && !out || f.stage == .vertex && out) && !(field.ty matches .num .f32 _) then
      decorate v.id flatDecoration
  | .builtin n =>
    let kind ← match n with
      | "position" => pure (if out then 0 else 15)
      | "vertex_index" => pure 42 | "instance_index" => pure 43
      | "workgroup_id" => pure 26 | "local_invocation_id" => pure 27
      | "global_invocation_id" => pure 28 | "local_invocation_index" => pure 29
      | _ => throw s!"unsupported shader builtin {n}"
    decorate v.id builtInDecoration [kind]
  | _ => throw "missing stage interface decoration"
  return v

/-- Wrap a buffer in a Block whose sole member starts at byte zero. The same source
record can then be used as an array element, a value, or a storage buffer. -/
private def resource (p : Param) (bindingId : Nat) : M (Nat × Value) := do
  let (id, value) ← if bindingKind p.ty == "buffer" then do
      let t ← typeId p.ty true
      let key := (Op.TypeStruct, [t])
      let known := (← get).interned.lookup key
      let wrap ← intern .TypeStruct [t]
      if known.isNone then
        decorate wrap blockDecoration
        memberOffset wrap 0 0
      let address ← ptr storageBuffer wrap
      let id ← fresh
      modify fun s => { s with globals := s.globals ++ instruction .Variable [address, id, storageBuffer] }
      unless p.writable do decorate id nonWritableDecoration
      let value ← access ⟨p.ty, id, some storageBuffer⟩ p.ty (← constant u32 0).id
      pure (id, value)
    else do
      let value ← newVar p.ty uniformConstant
      pure (value.id, value)
  decorate id descriptorSetDecoration [0]
  decorate id bindingDecoration [bindingId]
  nameId id p.name
  return (id, value)

private def interface (f : Gpu.Func) : M (List Nat) := do
  let m := (← get).m
  let mut ids := #[]
  let mut wires := []
  for field in inputs m f do
    let v ← ioVar f field false
    wires := (field.attr, v) :: wires
    ids := ids.push v.id
  for field in outputs m f do
    let v ← ioVar f field true
    modify fun s => { s with outVars := s.outVars ++ [(field, v.id)] }
    ids := ids.push v.id
  for p in f.params do
    match p.attr with
    | .binding n =>
      let (id, v) ← resource p n
      bind p.name v
      ids := ids.push id
    | .specialize n => bind p.name ⟨u32, (← get).specs.lookup n |>.getD 0, none⟩
    | .plain =>
      let .record n := p.ty | throw "expected stage input record"
      let vals ← (← recordOf n).fields.mapM fun field => loadVal (wires.lookup field.attr).get!
      bind p.name (← construct p.ty vals)
    | attr => bind p.name (← loadVal (wires.lookup attr).get!)
  if !f.unsized.isEmpty then
    let counts : Param := { name := "cs_lengths", ty := .runtimeArray u32, attr := .binding (← get).m.lengthsBinding, constant := true }
    let (id, v) ← resource counts (← get).m.lengthsBinding
    modify fun s => { s with lengths := some v, unsized := f.unsized.map (·.name) }
    ids := ids.push id
  if !f.sharedVars.isEmpty then
    let lane ← match wires.lookup (.builtin "local_invocation_index") with
      | some v => pure v
      | none => ioVar f ⟨"lane", u32, .builtin "local_invocation_index"⟩ false
    if !ids.contains lane.id then ids := ids.push lane.id
    let test ← binary "==" (← loadVal lane) (← constant u32 0)
    let initId ← fresh
    let doneId ← fresh
    inst .SelectionMerge [doneId, 0]
    inst .BranchConditional [test.id, initId, doneId]
    mark initId
    for a in f.sharedVars do
      let v ← newVar a.ty workgroupStorage
      bind a.name v
      ids := ids.push v.id
      inst .Store [v.id, ← intern .ConstantNull [] (← typeId a.ty)]
    inst .Branch [doneId]
    mark doneId
    barrier
  return ids.toList

private def function (f : Gpu.Func) : M Unit := do
  let helper := f.stage == .helper
  let ret ← typeId (if helper then f.result else .unit)
  let params := if helper then f.params else []
  let fnTy ← intern .TypeFunction (ret :: (← params.mapM (typeId ·.ty)))
  let id ← fresh
  nameId id (if helper then f.name else entryName f)
  modify fun s => {s with funcs := (f.name, id) :: s.funcs, bindings := [], outVars := [],
                          body := #[], vars := #[], lengths := none, unsized := []}
  let mut head := instruction .Function [ret, id, 0, fnTy]
  for a in params do
    let arg ← fresh
    head := head ++ instruction .FunctionParameter [← typeId a.ty, arg]
    -- A helper may receive a handle loaded from a texture table with a divergent index.
    if (a.ty matches .texture _) && (← get).m.usesTextureTable then
      decorate arg nonUniformDecoration
      modify fun s => { s with nonUniform := arg :: s.nonUniform }
    bind a.name ⟨a.ty, arg, none⟩
  let firstLabel ← fresh
  head := head ++ instruction .Label [firstLabel]
  modify fun s => {s with label := firstLabel}
  if !helper then
    let ids ← interface f
    let model := match f.stage with | .vertex => 0 | .fragment => 4 | _ => 5
    modify fun s => {s with entries := s.entries ++ instruction .EntryPoint ([model, id] ++ stringWords (entryName f) ++ ids)}
    if f.stage == .fragment then
      modify fun s => {s with modes := s.modes ++ instruction .ExecutionMode [id, 7]}
    if f.stage == .compute then
      modify fun s => {s with modes := s.modes ++ instruction .ExecutionMode ([id, 17] ++ f.workgroup)}
  block f f.body
  unless f.body.getLast?.any (· matches .ret _) do inst .Return []
  inst .FunctionEnd []
  modify fun s => {s with functions := s.functions ++ head ++ s.vars ++ s.body}

private def build (m : Gpu.Module) : M ByteArray := do
  unless m.funcs.any (·.stage != .helper) do throw "SPIR-V needs a vertex, fragment or compute entry point"
  -- Reserve ID 1 for GLSL.std.450, used for portable math instructions.
  discard fresh
  for n in m.specializations do
    let ty ← typeId u32
    let id ← fresh
    modify fun s => { s with specs := (n, id) :: s.specs
                             globals := s.globals ++ instruction .SpecConstant [ty, id, specializeDefault] }
    decorate id specIdDecoration [n]
    nameId id s!"cs_spec{n}"
  for f in m.funcs do function f
  let s ← get
  let mut words := #[0x07230203, 0x00010500, 0, s.next, 0] ++ instruction .Capability [1]
  if m.funcs.any (·.intrinsics.contains "simdShuffle") then
    words := words ++ instruction .Capability [61] ++ instruction .Capability [65]
  if m.usesTextureTable then
    -- RuntimeDescriptorArray, ShaderNonUniform, SampledImageArrayNonUniformIndexing.
    words := words ++ instruction .Capability [5302] ++ instruction .Capability [5301] ++ instruction .Capability [5307]
  if m.usesRayQuery then
    words := words ++ instruction .Capability [4472] ++ instruction .Extension (stringWords "SPV_KHR_ray_query")
  if m.usesTextureTable then
    words := words ++ instruction .Extension (stringWords "SPV_EXT_descriptor_indexing")
  words := words ++ instruction .ExtInstImport (1 :: stringWords "GLSL.std.450") ++ instruction .MemoryModel [0, 1]
  return encode (words ++ s.entries ++ s.modes ++ s.debug ++ s.decorations ++ s.types ++ s.globals ++ s.functions)

def emit (m : Gpu.Module) : Except String ByteArray := (build m).run' {m}

end Clever.Backend.SPIRV
