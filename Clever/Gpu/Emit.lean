import Clever.Gpu.IR

/-! MSL and WGSL printers for checked shader modules. Entry wrappers flatten the source
records: Metal vertex attributes, user varyings, and color attachments need different
decorations even when a source record is reused. -/
namespace Clever.Gpu

inductive Target where
  | metal | wgsl
  deriving BEq, Inhabited

/-- An injective escape for source and package-resolved identifiers. Generated identifiers
always have a role prefix, so a source identifier can never shadow a target intrinsic. -/
private def ident (s : String) : String := String.join (s.toList.map fun c =>
  if c == 'Z' then "ZZ" else if c.isAlphanum && c.toNat < 128 then String.singleton c
  else s!"Z{c.toNat}Z")

def entryName (f : Func) := "cs_entry_" ++ ident f.name
private def recName (n : String) := "cs_type_" ++ ident n
private def varName (n : String) := "v_" ++ ident n
def fieldName (n : String) := "f_" ++ ident n
private def helperName (n : String) := "cs_fn_" ++ ident n

def typeName (g : Target) : Ty → String
  | .unit => "void"
  | .bool => "bool"
  | .num s n =>
    let base := match g, s with
      | .metal, .f32 => "float" | .metal, .u32 => "uint" | .metal, .i32 => "int"
      | .wgsl, .f32 => "f32" | .wgsl, .u32 => "u32" | .wgsl, .i32 => "i32"
    if n == 1 then base else if g == .metal then s!"{base}{n}" else s!"vec{n}<{base}>"
  | .record n => recName n
  | .array el n => s!"array<{typeName g el}, {n}>"
  | .texture false => if g == .metal then "texture2d<float>" else "texture_2d<f32>"
  | .texture true => if g == .metal then "depth2d<float>" else "texture_depth_2d"
  | .sampler => "sampler"
  | .accel false => if g == .metal then "metal::raytracing::instance_acceleration_structure" else "AccelStruct"
  | .accel true => if g == .metal then "metal::raytracing::acceleration_structure<metal::raytracing::instancing, metal::raytracing::instance_motion>" else "MotionAccelStruct"
  | .rayQuery _ => if g == .metal then "auto" else "RayQuery"
  | .mat4x3 => if g == .metal then "float4x3" else "mat4x3<f32>"
  | .runtimeArray (.texture _) => if g == .metal then "cs_texture2d" else "binding_array<texture_2d<f32>>"
  | .runtimeArray el => s!"array<{typeName g el}>"

private def typed (g : Target) (name ty : String) :=
  if g == .metal then s!"{ty} {name}" else s!"{name}: {ty}"

private def recordFields (m : Module) (t : Ty) : List Field :=
  match t with
  | .record n => ((m.records.find? (·.name == n)).map (·.fields)).getD []
  | _ => []

def inputs (m : Module) (f : Func) : List Field :=
  f.params.flatMap fun a => match a.attr with
    | .plain => recordFields m a.ty
    | .binding _ | .specialize _ => []
    | _ => [a.toField]

def outputs (m : Module) (f : Func) : List Field :=
  if f.stage == .fragment && (f.result matches .num ..) then [⟨"color", f.result, .location 0⟩]
  else recordFields m f.result

private def slot : Attr → String
  | .builtin n => "io_" ++ n | .location n => s!"io_loc{n}" | _ => ""

/-- The attribute is applied to a wire field or a builtin argument, never to a buffer field. -/
private def attr (g : Target) (st : Stage) (out : Bool) (f : Field) : String :=
  match f.attr with
  | .builtin n =>
    if g == .wgsl then s!"@builtin({n})" else
    let metal := match n with
      | "vertex_index" => "vertex_id" | "instance_index" => "instance_id"
      | "local_invocation_index" => "thread_index_in_threadgroup"
      | "local_invocation_id" => "thread_position_in_threadgroup"
      | "global_invocation_id" => "thread_position_in_grid"
      | "workgroup_id" => "threadgroup_position_in_grid" | _ => n
    s!"[[{metal}]]"
  | .location n =>
    let varying := (st == .vertex && out) || (st == .fragment && !out)
    let flat := varying && !(f.ty matches .num .f32 _)
    if g == .wgsl then s!"@location({n})" ++ (if flat then " @interpolate(flat)" else "")
    else if varying then s!"[[user(locn{n})" ++ (if flat then ", flat]]" else "]]")
    else if out then s!"[[color({n})]]" else s!"[[attribute({n})]]"
  | _ => ""

private def decorated (g : Target) (st : Stage) (out : Bool) (f : Field) :=
  let decl := typed g (slot f.attr) (typeName g f.ty)
  if g == .metal then decl ++ " " ++ attr g st out f else attr g st out f ++ " " ++ decl

private def structDecl (g : Target) (name : String) (fields : List String) : String :=
  let sep := if g == .metal then ";" else ","
  s!"struct {name} \{\n" ++ String.join (fields.map ("  " ++ · ++ sep ++ "\n")) ++
    (if g == .metal then "};" else "}")

private def construct (g : Target) (t : Ty) (args : List String) : String :=
  let braces := g == .metal && (t matches .record _)
  typeName g t ++ (if braces then "{" else "(") ++ ", ".intercalate args ++ (if braces then "}" else ")")

/-- `text` in exactly one pair of parentheses; Metal's compiler warns about `((a == b))`. -/
private def parenthesized (text : String) : String :=
  let closes := (text.toList.foldl (fun (depth, early, i) c =>
    let depth := if c == '(' then depth + 1 else if c == ')' then depth - 1 else depth
    (depth, early || (depth == 0 && i + 1 < text.length), i + 1)) ((0 : Int), false, 0)).2.1
  if text.startsWith "(" && text.endsWith ")" && !closes then text else s!"({text})"

private def resourceName (f : Func) (n : String) := entryName f ++ "_" ++ varName n

private def valueName (g : Target) (f : Func) (n : String) :=
  if g == .wgsl && (f.sharedVars.any (·.name == n) ||
       f.params.any (fun a => a.name == n && (a.attr matches .binding _))) then resourceName f n
  else varName n

private def call (g : Target) (n : String) (args : List String) : String :=
  let fn := match g, n with
    | .metal, "dpdx" => "dfdx" | .metal, "dpdy" => "dfdy"
    | .metal, "simdShuffle" => "simd_shuffle" | .wgsl, "simdShuffle" => "subgroupShuffle"
    | .wgsl, "texSample" => "textureSample" | .wgsl, "texSampleLevel" => "textureSampleLevel"
    | .wgsl, "texLoad" => "textureLoad" | _, _ => n
  match g, n, args with
  | .metal, "rayQueryTrace", _ => "cs_trace(" ++ ", ".intercalate args ++ ")"
  | .metal, "rayQueryTraceMasked", _ => "cs_trace_masked(" ++ ", ".intercalate args ++ ")"
  | .metal, "rayQueryTraceAny", _ => "cs_trace_any(" ++ ", ".intercalate args ++ ")"
  | .metal, "rayQueryTraceMotion", _ => "cs_trace_motion(" ++ ", ".intercalate args ++ ")"
  | .metal, "atomicAdd", _ => "cs_atomic_add(" ++ ", ".intercalate args ++ ")"
  | .metal, "workgroupBarrier", _ => "threadgroup_barrier(mem_flags::mem_threadgroup)"
  | .metal, "texSample", [tex, smp, uv] => s!"{tex}.sample({smp}, {uv})"
  | .metal, "texSampleLevel", [tex, smp, uv, lod] => s!"{tex}.sample({smp}, {uv}, level({lod}))"
  | .metal, "texLoad", [tex, xy, lod] => s!"{tex}.read(uint2({xy}), uint({lod}))"
  | _, _, _ => fn ++ "(" ++ ", ".intercalate args ++ ")"

/-- The kind of a query local. Queries are immutable and declared in the function body. -/
partial def queryKind (f : Func) (q : String) : QueryKind :=
  let rec go : List Stmt → Option QueryKind
    | [] => none
    | s :: rest =>
      let here := match s with
        | .decl n (.rayQuery k) _ _ => if n == q then some k else none
        | .branch _ yes no => (go yes).orElse fun _ => go no
        | .range _ _ _ b | .loop _ b => go b
        | _ => none
      here.orElse fun _ => go rest
  (go f.body).getD (.trace false)

private def metalQuery (k : QueryKind) (n q : String) : Option String :=
  let tri := "metal::raytracing::intersection_type::triangle"
  match k, n with
  | .step, "rayQueryCommittedHit" => some s!"({q}.get_committed_intersection_type() == {tri})"
  | .step, "rayQueryCommittedFrontFace" => some s!"{q}.is_committed_triangle_front_facing()"
  | .step, "rayQueryCommittedT" => some s!"{q}.get_committed_distance()"
  | .step, "rayQueryCommittedInstanceId" => some s!"{q}.get_committed_instance_id()"
  | .step, "rayQueryUserInstanceId" => some s!"{q}.get_committed_user_instance_id()"
  | .step, "rayQueryCommittedPrimId" => some s!"{q}.get_committed_primitive_id()"
  | .step, "rayQueryCommittedBary" => some s!"{q}.get_committed_triangle_barycentric_coord()"
  | .step, "rayQueryObjectToWorld" => some s!"{q}.get_committed_object_to_world_transform()"
  | .step, "rayQueryWorldToObject" => some s!"{q}.get_committed_world_to_object_transform()"
  | .step, "rayQueryCandidateHit" => some s!"({q}.get_candidate_intersection_type() == {tri})"
  | .step, "rayQueryCandidateFrontFace" => some s!"{q}.is_candidate_triangle_front_facing()"
  | .step, "rayQueryCandidateT" => some s!"{q}.get_candidate_triangle_distance()"
  | .step, "rayQueryCandidateInstanceId" => some s!"{q}.get_candidate_instance_id()"
  | .step, "rayQueryCandidateUserInstanceId" => some s!"{q}.get_candidate_user_instance_id()"
  | .step, "rayQueryCandidatePrimId" => some s!"{q}.get_candidate_primitive_id()"
  | .step, "rayQueryCandidateBary" => some s!"{q}.get_candidate_triangle_barycentric_coord()"
  | .step, "rayQueryProceed" => some s!"{q}.next()"
  | .step, "rayQueryConfirmIntersection" => some s!"{q}.commit_triangle_intersection()"
  | .step, "rayQueryTerminate" => some s!"{q}.abort()"
  | _, "rayQueryCommittedHit" => some s!"({q}.type == {tri})"
  | _, "rayQueryCommittedFrontFace" => some s!"{q}.triangle_front_facing"
  | _, "rayQueryCommittedT" => some s!"{q}.distance"
  | _, "rayQueryCommittedInstanceId" => some s!"{q}.instance_id"
  | _, "rayQueryUserInstanceId" => some s!"{q}.user_instance_id"
  | _, "rayQueryCommittedPrimId" => some s!"{q}.primitive_id"
  | _, "rayQueryCommittedBary" => some s!"{q}.triangle_barycentric_coord"
  | _, "rayQueryObjectToWorld" => some s!"{q}.object_to_world_transform"
  | _, "rayQueryWorldToObject" => some s!"{q}.world_to_object_transform"
  | _, _ => none

/-- The value a read of an empty unsized binding yields. -/
private def zeroValue (t : Ty) : String :=
  match t with
  | .unit => "void()"
  | .bool => "false"
  | .record _ => typeName .metal t ++ "{}"
  | _ => typeName .metal t ++ "(0)"

private def isTable (f : Func) (n : String) : Bool :=
  f.params.any fun a => a.name == n && (a.ty matches .runtimeArray (.texture _))

/-- What WGSL calls a const-expression, as this printer writes it. The validator evaluates one and
rejects an overflow, an infinity or a NaN, which are ordinary values everywhere else. -/
private partial def isConst : Expr → Bool
  | .literal .. => true
  | .unary _ a | .field a _ _ => isConst a
  | .binary op l r => ["==", "!=", "<", "<=", ">", ">=", "&&", "||"].contains op && isConst l && isConst r
  | .call (.construct _) args => args.all isConst
  | _ => false

/-- `e` with its first number passed through a function, which is not a const-expression. -/
private partial def runtimeValue : Expr → Expr
  | e@(.literal _ (.num s _) _) => .call (.intrinsic (match s with | .f32 => "cs_f32" | .u32 => "cs_u32" | .i32 => "cs_i32")) [e]
  | .unary op a => .unary op (runtimeValue a)
  | .field a n sw => .field (runtimeValue a) n sw
  | .binary op l r => .binary op (runtimeValue l) r
  | .call fn (a :: rest) => .call fn (runtimeValue a :: rest)
  | e => e

/-- An operation WGSL would evaluate at compile time, computed at run time instead. -/
private def runtimeOp : Expr → Expr
  | e@(.binary op l r) => if !isConst e && isConst l && isConst r then .binary op (runtimeValue l) r else e
  | .call (.intrinsic n) args =>
    if ["cs_f32", "cs_u32", "cs_i32"].contains n || args.isEmpty then .call (.intrinsic n) args
    else if args.all isConst then .call (.intrinsic n) (args.map runtimeValue)
    else match n, args with
      -- Constant bounds in the wrong order are an error even when the value is not constant.
      | "clamp", [x, lo, hi] => if inOrder lo hi then .call (.intrinsic n) args else .call (.intrinsic n) [x, runtimeValue lo, hi]
      | "smoothstep", [lo, hi, x] => if inOrder lo hi then .call (.intrinsic n) args else .call (.intrinsic n) [runtimeValue lo, hi, x]
      | _, _ => .call (.intrinsic n) args
  | e@(.call (.construct (.num s n)) [a]) =>
    -- A constant that changes its scalar type must be in range.
    if isConst a && scalar a != some s then .call (.construct (.num s n)) [runtimeValue a] else e
  | e => e
where
  inOrder : Expr → Expr → Bool
    | .literal _ _ a, .literal _ _ b => a < b
    | lo, hi => !(isConst lo && isConst hi)
  scalar : Expr → Option Scalar
    | .literal _ (.num t _) _ | .call (.construct (.num t _)) _ => some t
    | .unary _ a | .field a _ _ => scalar a
    | _ => none

private partial def expression (g : Target) (f : Func) (source : Expr) : String :=
  match if g == .wgsl then runtimeOp source else source with
  | .literal s _ _ => s
  | .var n => valueName g f n
  | .call (.intrinsic "$lastIndex") [.var n] =>
    if g == .metal then s!"(cs_lengths[{f.lengthIndex n}] - 1u)"
    else s!"(arrayLength(&{valueName g f n}) - 1u)"
  | .call (.intrinsic "$nonEmpty") [.var n] => s!"(cs_lengths[{f.lengthIndex n}] != 0u)"
  | .guarded n t e =>
    -- WebGPU binds at least one element of an unsized buffer.
    if g == .metal then s!"(cs_lengths[{f.lengthIndex n}] == 0u ? {zeroValue t} : {expression g f e})"
    else expression g f e
  | .index (.var n) i =>
    let base := s!"{valueName g f n}[{expression g f i}]"
    if g == .metal && isTable f n then base ++ ".handle" else base
  | .call (.intrinsic n) (.var q :: rest) =>
    if let some text := (if g == .metal then metalQuery (queryKind f q) n (varName q) else none) then text
    else call g n ((Expr.var q :: rest).map (expression g f))
  | .unary op x => s!"({op}{expression g f x})"
  | .binary op l r => s!"({expression g f l} {op} {expression g f r})"
  | .field base n sw => expression g f base ++ "." ++ (if sw then n else fieldName n)
  | .index a i => s!"{expression g f a}[{expression g f i}]"
  | .call fn args =>
    let xs := args.map (expression g f)
    match fn with
    | .construct t => construct g t xs
    | .helper n => call g (helperName n) xs
    | .intrinsic n => call g n xs

private def decl (g : Target) (mutable : Bool) (n t init : String) : String :=
  let kw := if g == .wgsl then (if mutable then "var " else "let ") else (if mutable then "" else "const ")
  kw ++ typed g n t ++ " = " ++ init ++ ";"

private def outName (f : Func) := entryName f ++ "_out"

/-- Intersector tags shared by every trace of a module. Transforms need world-space data. -/
def worldSpaceTag (m : Module) : String :=
  if m.usesIntrinsic "rayQueryObjectToWorld" || m.usesIntrinsic "rayQueryWorldToObject" then ", world_space_data" else ""

private def traceResult (m : Module) (motion : Bool) : String :=
  let tags := ["triangle_data", "instancing"] ++ (if motion then ["instance_motion"] else []) ++
    (if (worldSpaceTag m).isEmpty then [] else ["world_space_data"])
  "metal::raytracing::intersection_result<" ++ ", ".intercalate (tags.map ("metal::raytracing::" ++ ·)) ++ ">"

private partial def statements (g : Target) (m : Module) (f : Func) (indent : String)
    (ss : List Stmt) : List String := Id.run do
  let e := expression g f
  let mut lines := #[]
  for s in ss do
    match s with
    | .decl n (.rayQuery .step) _ (.call _ [scene, origin, dir, tmin, tmax, mask]) =>
      if g == .metal then
        let v := varName n
        lines := lines.push s!"{indent}metal::raytracing::intersection_query<metal::raytracing::triangle_data, metal::raytracing::instancing> {v};"
        lines := lines.push s!"{indent}{v}.reset(metal::raytracing::ray({e origin}, {e dir}, {e tmin}, {e tmax}), {e scene}, {e mask} & 0xffu, cs_step_params());"
    | .decl n (.rayQuery (.trace motion)) _ x =>
      lines := lines.push (indent ++ decl g false (varName n) (if g == .metal then traceResult m motion else "RayQuery") (e x))
    | .decl n t mutVar x => lines := lines.push (indent ++ decl g mutVar (varName n) (typeName g t) (e x))
    | .assign l r => lines := lines.push s!"{indent}{e l} = {e r};"
    | .eval x => lines := lines.push s!"{indent}{e x};"
    | .ret none => lines := lines.push (indent ++ "return;")
    | .ret (some x) =>
      if f.stage == .helper then lines := lines.push s!"{indent}return {e x};"
      else
        lines := lines.push (indent ++ decl g false "cs_result" (typeName g f.result) (e x))
        let args := (outputs m f).map fun a => if f.result matches .record _ then "cs_result." ++ fieldName a.name else "cs_result"
        let val := outName f ++ (if g == .metal then "{" else "(") ++ ", ".intercalate args ++ (if g == .metal then "}" else ")")
        lines := lines.push s!"{indent}return {val};"
    | .branch (.call (.intrinsic "$nonEmpty") xs) yes _ =>
      if g == .wgsl then lines := lines ++ (statements g m f indent yes).toArray
      else
        lines := lines.push s!"{indent}if {parenthesized (e (.call (.intrinsic "$nonEmpty") xs))} \{"
        lines := lines ++ (statements g m f (indent ++ "  ") yes).toArray
        lines := lines.push (indent ++ "}")
    | .branch c yes no =>
      lines := lines.push s!"{indent}if {parenthesized (e c)} \{"
      lines := lines ++ (statements g m f (indent ++ "  ") yes).toArray
      if !no.isEmpty then
        lines := lines.push (indent ++ "} else {")
        lines := lines ++ (statements g m f (indent ++ "  ") no).toArray
      lines := lines.push (indent ++ "}")
    | .loop c body =>
      lines := lines.push s!"{indent}while ({e c}) \{"
      lines := lines ++ (statements g m f (indent ++ "  ") body).toArray
      lines := lines.push (indent ++ "}")
    | .range n l h body =>
      let v := varName n
      let start := decl g true v (typeName g u32) (e l)
      lines := lines.push s!"{indent}for ({start} {v} < {e h}; {v}++) \{"
      lines := lines ++ (statements g m f (indent ++ "  ") body).toArray
      lines := lines.push (indent ++ "}")
  return lines.toList

def bindingKind (t : Ty) := match t with
  | .texture _ => "texture" | .sampler => "sampler" | .accel _ => "acceleration_structure"
  | .runtimeArray (.texture _) => "texture_array" | _ => "buffer"

/-- Read-only buffers use `const device` or, with `@constant`, the `constant` address space.
Texture tables are Metal 3 argument buffers holding one resource ID per texture. -/
private def mslResource (a : Param) (n : Nat) : String :=
  let space := if a.writable then "device " else if a.constant then "constant " else "const device "
  let ty := match a.ty with
    | .array el _ | .runtimeArray el => (if el matches .texture _ then "constant cs_texture2d" else space ++ typeName .metal el) ++ "*"
    | .record _ => space ++ typeName .metal a.ty ++ "&"
    | _ => typeName .metal a.ty
  let ns := match bindingKind a.ty with
    | "texture" => "texture" | "sampler" => "sampler" | _ => "buffer"
  s!"{ty} {varName a.name} [[{ns}({n})]]"

private def inputExpr (g : Target) (a : Attr) :=
  (if g == .metal && (a matches .location _) then "cs_in." else "") ++ slot a

private def emitFunc (g : Target) (m : Module) (f : Func) : String := Id.run do
  let mut globals := #[]
  let mut params := #[]
  let mut prologue := #[]
  let ins := inputs m f
  let locs := ins.filter (·.attr matches .location _)
  let outs := outputs m f
  let name := if f.stage == .helper then helperName f.name else entryName f
  let mut ret := typeName g f.result
  if f.stage != .helper then
    if g == .metal && !locs.isEmpty then
      globals := globals.push (structDecl g (name ++ "_in") (locs.map (decorated g f.stage false)))
      params := params.push (name ++ "_in cs_in [[stage_in]]")
    for a in ins do
      if g == .wgsl || (a.attr matches .builtin _) then params := params.push (decorated g f.stage false a)
    if !outs.isEmpty then
      ret := outName f
      globals := globals.push (structDecl g ret (outs.map (decorated g f.stage true)))
  for a in f.params do
    if f.stage == .helper then params := params.push (typed g (varName a.name) (typeName g a.ty))
    else if let .binding n := a.attr then
      if g == .metal then params := params.push (mslResource a n)
      else
        let space := if bindingKind a.ty == "buffer" then
          (if a.writable then "<storage, read_write>" else "<storage, read>") else ""
        globals := globals.push s!"@group(0) @binding({n}) var{space} {resourceName f a.name}: {typeName g a.ty};"
    else if let .specialize n := a.attr then
      prologue := prologue.push ("  " ++ decl g false (varName a.name) (typeName g a.ty) s!"cs_spec{n}")
    else
      let value := if a.attr == .plain then
          construct g a.ty ((recordFields m a.ty).map fun v => inputExpr g v.attr)
        else inputExpr g a.attr
      prologue := prologue.push ("  " ++ decl g false (varName a.name) (typeName g a.ty) value)
  if f.stage != .helper && !f.unsized.isEmpty then
    if g == .metal then params := params.push s!"constant uint* cs_lengths [[buffer({m.lengthsBinding})]]"
  if !f.sharedVars.isEmpty then
    let lane := slot (.builtin "local_invocation_index")
    if g == .metal && !(ins.any (·.attr == .builtin "local_invocation_index")) then
      params := params.push s!"uint {lane} [[thread_index_in_threadgroup]]"
    if g == .metal then
      params := params.push "uint3 cs_group_size [[threads_per_threadgroup]]"
      prologue := prologue.push "  const uint cs_group_count = cs_group_size.x * cs_group_size.y * cs_group_size.z;"
    for a in f.sharedVars do
      if let .array el count := a.ty then
        if g == .metal then
          let v := varName a.name
          prologue := prologue.push s!"  threadgroup {typeName g el} {v}[{count}];"
          prologue := prologue.push s!"  for (uint i = {lane}; i < {count}u; i += cs_group_count) {v}[i] = {typeName g el}(0);"
        else globals := globals.push s!"var<workgroup> {resourceName f a.name}: {typeName g a.ty};"
    if g == .metal then prologue := prologue.push ("  " ++ call g "workgroupBarrier" [] ++ ";")
  let head := match g with
    | .wgsl =>
      let attrs := match f.stage with
        | .helper => "" | .compute => s!"@compute @workgroup_size({", ".intercalate (f.workgroup.map toString)})\n"
        | s => "@" ++ s.name ++ "\n"
      let result := if f.result == .unit then "" else " -> " ++ ret
      s!"{attrs}fn {name}({", ".intercalate params.toList}){result} \{"
    | .metal =>
      let kind := match f.stage with | .helper => "inline" | .compute => "kernel" | s => s.name
      s!"{kind} {ret} {name}({", ".intercalate params.toList}) \{"
  return "\n".intercalate (globals.toList ++ [head] ++ prologue.toList ++ statements g m f "  " f.body ++ ["}"])

def emit (g : Target) (m : Module) : String := Id.run do
  if m.funcs.isEmpty then return ""
  let mut parts := #[]
  if g == .metal then parts := parts.push "#include <metal_stdlib>\nusing namespace metal;"
  if g == .metal && m.usesRayQuery then
    parts := parts.push "#include <metal_raytracing>"
    -- Transforms need world-space data from the intersector. Masks keep the 8 bits Vulkan honors.
    let world := worldSpaceTag m
    let tracer (name tags params call : String) (setup : String := "") :=
      s!"inline auto {name}({params}) \{\n  using namespace metal::raytracing;\n  intersector<triangle_data, instancing{tags}{world}> tracer;\n  tracer.assume_geometry_type(geometry_type::triangle);\n  tracer.force_opacity(forced_opacity::opaque);\n{setup}  return tracer.intersect({call});\n}"
    if m.usesIntrinsic "rayQueryTrace" then
      parts := parts.push (tracer "cs_trace" "" "metal::raytracing::instance_acceleration_structure scene, float3 origin, float tmin, float3 direction, float tmax" "ray(origin, direction, tmin, tmax), scene, 0xffu")
    if m.usesIntrinsic "rayQueryTraceMasked" then
      parts := parts.push (tracer "cs_trace_masked" "" "metal::raytracing::instance_acceleration_structure scene, float3 origin, float3 direction, float tmin, float tmax, uint mask" "ray(origin, direction, tmin, tmax), scene, mask & 0xffu")
    if m.usesIntrinsic "rayQueryTraceAny" then
      parts := parts.push (tracer "cs_trace_any" "" "metal::raytracing::instance_acceleration_structure scene, float3 origin, float3 direction, float tmin, float tmax, uint mask" "ray(origin, direction, tmin, tmax), scene, mask & 0xffu" "  tracer.accept_any_intersection(true);\n")
    if m.usesIntrinsic "rayQueryTraceMotion" then
      parts := parts.push (tracer "cs_trace_motion" ", instance_motion" (typeName .metal (.accel true) ++ " scene, float3 origin, float3 direction, float tmin, float tmax, uint mask, float time") "ray(origin, direction, tmin, tmax), scene, mask & 0xffu, time")
    if m.usesIntrinsic "rayQueryBegin" then
      parts := parts.push "inline metal::raytracing::intersection_params cs_step_params() {\n  metal::raytracing::intersection_params params;\n  params.assume_geometry_type(metal::raytracing::geometry_type::triangle);\n  return params;\n}"
  if g == .metal && m.usesIntrinsic "atomicAdd" then
    for space in ["device", "threadgroup"] do
      parts := parts.push s!"inline uint cs_atomic_add({space} uint& place, uint value) \{\n  return metal::atomic_fetch_add_explicit(reinterpret_cast<{space} metal::atomic_uint*>(&place), value, metal::memory_order_relaxed);\n}"
  if g == .metal && m.usesTextureTable then
    parts := parts.push "struct cs_texture2d {\n  texture2d<float> handle;\n};"
  if g == .wgsl && m.funcs.any (·.intrinsics.contains "simdShuffle") then parts := parts.push "enable subgroups;"
  for n in m.specializations do
    parts := parts.push (if g == .metal then
        s!"constant uint cs_host_spec{n} [[function_constant({n})]];\nconstant uint cs_spec{n} = is_function_constant_defined(cs_host_spec{n}) ? cs_host_spec{n} : {specializeDefault}u;"
      else s!"@id({n}) override cs_spec{n}: u32 = {specializeDefault}u;")
  let bodies := "\n\n".intercalate (m.funcs.map (emitFunc g m))
  if g == .wgsl then
    for t in ["f32", "u32", "i32"] do
      if bodies.contains s!"cs_{t}(" then parts := parts.push s!"fn cs_{t}(x: {t}) -> {t} \{ return x; }"
  for r in m.records do
    let fields := r.fields.map fun a =>
      -- Metal float3 occupies a whole 16-byte slot. Give its WGSL field the same size.
      let pad := if g == .wgsl && (a.ty matches .num _ 3) then "@size(16) " else ""
      pad ++ typed g (fieldName a.name) (typeName g a.ty)
    parts := parts.push (structDecl g (recName r.name) fields)
  parts := parts.push bodies
  return "\n\n".intercalate parts.toList ++ "\n"

end Clever.Gpu
