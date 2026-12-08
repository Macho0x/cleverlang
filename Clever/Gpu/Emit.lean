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
  | .accel => if g == .metal then "metal::raytracing::instance_acceleration_structure" else "AccelStruct"
  | .rayQuery => if g == .metal then "metal::raytracing::intersection_result<metal::raytracing::triangle_data, metal::raytracing::instancing>" else "RayQuery"

private def typed (g : Target) (name ty : String) :=
  if g == .metal then s!"{ty} {name}" else s!"{name}: {ty}"

private def recordFields (m : Module) (t : Ty) : List Field :=
  match t with
  | .record n => ((m.records.find? (·.name == n)).map (·.fields)).getD []
  | _ => []

def inputs (m : Module) (f : Func) : List Field :=
  f.params.flatMap fun a => match a.attr with
    | .plain => recordFields m a.ty
    | .binding _ => []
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
  | .metal, "rayQueryCommittedHit", [q] => s!"({q}.type == metal::raytracing::intersection_type::triangle)"
  | .metal, "rayQueryCommittedT", [q] => q ++ ".distance"
  | .metal, "rayQueryCommittedInstanceId", [q] => q ++ ".instance_id"
  | .metal, "rayQueryCommittedPrimId", [q] => q ++ ".primitive_id"
  | .metal, "rayQueryCommittedBary", [q] => q ++ ".triangle_barycentric_coord"
  | .metal, "workgroupBarrier", _ => "threadgroup_barrier(mem_flags::mem_threadgroup)"
  | .metal, "texSample", [tex, smp, uv] => s!"{tex}.sample({smp}, {uv})"
  | .metal, "texSampleLevel", [tex, smp, uv, lod] => s!"{tex}.sample({smp}, {uv}, level({lod}))"
  | .metal, "texLoad", [tex, xy, lod] => s!"{tex}.read(uint2({xy}), uint({lod}))"
  | _, _, _ => fn ++ "(" ++ ", ".intercalate args ++ ")"

private partial def expression (g : Target) (f : Func) : Expr → String
  | .literal s _ _ => s
  | .var n => valueName g f n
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

private partial def statements (g : Target) (m : Module) (f : Func) (indent : String)
    (ss : List Stmt) : List String := Id.run do
  let e := expression g f
  let mut lines := #[]
  for s in ss do
    match s with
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
    | .branch c yes no =>
      lines := lines.push s!"{indent}if ({e c}) \{"
      lines := lines ++ (statements g m f (indent ++ "  ") yes).toArray
      if !no.isEmpty then
        lines := lines.push (indent ++ "} else {")
        lines := lines ++ (statements g m f (indent ++ "  ") no).toArray
      lines := lines.push (indent ++ "}")
    | .range n l h body =>
      let v := varName n
      let start := decl g true v (typeName g u32) (e l)
      lines := lines.push s!"{indent}for ({start} {v} < {e h}; {v}++) \{"
      lines := lines ++ (statements g m f (indent ++ "  ") body).toArray
      lines := lines.push (indent ++ "}")
  return lines.toList

def bindingKind (t : Ty) := match t with
  | .texture _ => "texture" | .sampler => "sampler" | .accel => "acceleration_structure" | _ => "buffer"

private def mslResource (a : Param) (n : Nat) : String :=
  let ty := match a.ty with
    | .array el _ => (if a.writable then "device " else "const device ") ++ typeName .metal el ++ "*"
    | .record _ => "const device " ++ typeName .metal a.ty ++ "&"
    | _ => typeName .metal a.ty
  s!"{ty} {varName a.name} [[{if a.ty == .accel then "buffer" else bindingKind a.ty}({n})]]"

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
    else
      let value := if a.attr == .plain then
          construct g a.ty ((recordFields m a.ty).map fun v => inputExpr g v.attr)
        else inputExpr g a.attr
      prologue := prologue.push ("  " ++ decl g false (varName a.name) (typeName g a.ty) value)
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
    if m.funcs.any (·.intrinsics.contains "rayQueryTrace") then
      parts := parts.push "inline auto cs_trace(metal::raytracing::instance_acceleration_structure scene, float3 origin, float tmin, float3 direction, float tmax) {\n  using namespace metal::raytracing;\n  intersector<triangle_data, instancing> tracer;\n  tracer.assume_geometry_type(geometry_type::triangle);\n  tracer.force_opacity(forced_opacity::opaque);\n  return tracer.intersect(ray(origin, direction, tmin, tmax), scene, 0xffu);\n}"
  if g == .wgsl && m.funcs.any (·.intrinsics.contains "simdShuffle") then parts := parts.push "enable subgroups;"
  for r in m.records do
    let fields := r.fields.map fun a =>
      -- Metal float3 occupies a whole 16-byte slot. Give its WGSL field the same size.
      let pad := if g == .wgsl && (a.ty matches .num _ 3) then "@size(16) " else ""
      pad ++ typed g (fieldName a.name) (typeName g a.ty)
    parts := parts.push (structDecl g (recName r.name) fields)
  for f in m.funcs do parts := parts.push (emitFunc g m f)
  return "\n\n".intercalate parts.toList ++ "\n"

end Clever.Gpu
