import Clever.Backend.WGSL
import Clever.Gpu.Emit
import Clever.Util.Json

/-! Host-visible shader interfaces. All indices are those used by the selected target.
Offsets and sizes describe buffer memory, independently of vertex attribute packing. -/
namespace Clever.Backend.GpuReflection

open Clever.Util (Json toJson)
open Clever.Gpu

private def fieldJson (f : Field) : Json :=
  Json.mkObj ([("name", toJson f.name), ("type", toJson (typeName .wgsl f.ty))] ++
    match f.attr with
    | .location i => [("location", toJson i)] | .builtin n => [("builtin", toJson n)] | _ => [])

private def binding (i : Nat) (name kind access : String) := Json.mkObj [
  ("binding", toJson i), ("name", toJson name), ("kind", toJson kind), ("access", toJson access)]

private def entry (name stage : String) (size : Option (List Nat)) (bindings : List Json) :=
  Json.mkObj [("name", toJson name), ("stage", toJson stage), ("workgroupSize", toJson size),
    ("bindings", toJson bindings)]

/-- Keys beyond the Phase 2 schema appear only on bindings that use the new features. -/
private def shaderEntry (m : Gpu.Module) (f : Gpu.Func) : Json := Id.run do
  let mut bs := #[]
  for a in f.params do
    if let .binding i := a.attr then
      let b := binding i a.name (bindingKind a.ty) (if a.writable then "read_write" else "read")
      let mut b := b.setObjVal! "type" (toJson (typeName .wgsl a.ty))
      if bindingKind a.ty == "buffer" then b := b.setObjVal! "minBindingSize" (toJson (m.byteSize a.ty))
      match a.ty with
      | .array el _ => b := b.setObjVal! "arrayStride" (toJson (m.byteSize el))
      | .runtimeArray el =>
        unless el matches .texture _ do b := b.setObjVal! "arrayStride" (toJson (m.byteSize el))
        b := (b.setObjVal! "runtimeSized" true).setObjVal! "lengthIndex" (toJson (f.lengthIndex a.name))
      | _ => pure ()
      if a.constant then b := b.setObjVal! "addressSpace" "constant"
      bs := bs.push b
  if !f.unsized.isEmpty then
    let n := f.unsized.length
    let b := binding m.lengthsBinding "cs_lengths" "buffer" "read"
    bs := bs.push (((((((b.setObjVal! "type" "array<u32>").setObjVal! "minBindingSize" (toJson (4 * n))).setObjVal!
      "arrayStride" 4).setObjVal! "runtimeSized" true).setObjVal! "addressSpace" "constant").setObjVal!
      "hidden" "elementCounts").setObjVal! "lengthsOf" (toJson (f.unsized.map (·.name))))
  let d := entry (entryName f) f.stage.name (if f.stage == .compute then some f.workgroup else none) bs.toList
  let d := d.setObjVal! "sourceName" (toJson f.name)
  let d := d.setObjVal! "inputs" (toJson ((inputs m f).map fieldJson))
  let specs := f.params.filterMap fun a => match a.attr with
    | .specialize n => some (Json.mkObj [("id", toJson n), ("name", toJson a.name), ("type", "u32"), ("default", toJson specializeDefault)])
    | _ => none
  let d := if specs.isEmpty then d else d.setObjVal! "specializations" (toJson specs)
  let d := d.setObjVal! "outputs" (toJson ((outputs m f).map fieldJson))
  return d.setObjVal! "workgroupStorageBytes" (toJson ((f.sharedVars.map (m.byteSize ·.ty)).sum))

/-- Legacy WGSL buffers use group zero, with the optional return, params, and trap
bindings immediately after the source buffers, as in `WGSL.emitOneKernel`. -/
def wgslKernel (k : WGSL.WgslKernel) : Json := Id.run do
  let mut bs := k.bufs.zipIdx.map fun (b, i) =>
    binding i b.name "buffer" (if b.writable then "read_write" else "read")
  if (k.module.findFunc? k.entry).any (!·.results.isEmpty) then
    bs := bs ++ [binding bs.length "result" "buffer" "read_write"]
  let fields := ["count"] ++ (if k.hasBase then ["base_lo", "base_hi"] else []) ++
    (k.uniforms.zipIdx.map fun (n, i) => WGSL.sanitizeWgsl s!"u{i}_{n}")
  let layout := fields.zipIdx.map fun (n, i) => Json.mkObj [("name", toJson n), ("offset", toJson (4*i))]
  bs := bs ++ [(binding bs.length "params" "uniform" "read").setObjVal! "fields" (toJson layout)]
  if (WGSL.trapSet k.module).contains k.entry then bs := bs ++ [binding bs.length "trap" "buffer" "read_write"]
  return entry k.name "compute" (some [64, 1, 1]) bs

/-- Metal's outlined compute kernels have a host-selected threadgroup size. -/
def metalKernel (k : Flow.GpuKernel.Kernel) : Json := Id.run do
  let mut bs := (k.writable ++ k.capBufs.map (fun _ => false)).zipIdx.map fun (w, i) =>
    binding i s!"clv_b{i}" "buffer" (if w then "read_write" else "read")
  let fields := ("base" :: (k.caps.zipIdx.map fun (_, i) => s!"capture{i}")).zipIdx.map fun (n, i) =>
    Json.mkObj [("name", toJson n), ("offset", toJson (8*i))]
  bs := bs ++ [(binding bs.length "clv_caps" "buffer" "read").setObjVal! "fields" (toJson fields),
               binding (bs.length + 1) "clv_trap" "buffer" "read_write"]
  return entry k.name "compute" none bs

inductive Target where
  | metal | wgsl | spirv
  deriving BEq

/-- Source features a Vulkan module cannot honor exactly. -/
def spirvWarnings (m : Gpu.Module) : List String :=
  if m.usesIntrinsic "rayQueryTraceMotion" then
    ["rayQueryTraceMotion: Vulkan ray queries have no time operand (SPV_NV_ray_tracing_motion_blur covers only pipeline traces). The time argument is ignored; instances are traversed at the transforms the TLAS was built with."]
  else []

def manifest (target : Target) (m : Gpu.Module) (legacy : List Json) : String :=
  let records := m.records.map fun r =>
    let layout := r.layout
    let fields := (r.fields.zip layout.offsets).map fun (f, off) =>
      ((fieldJson f).setObjVal! "emittedName" (toJson (fieldName f.name))).setObjVal! "offset" (toJson off)
    Json.mkObj [("name", toJson r.name), ("type", toJson (typeName .wgsl (.record r.name))),
      ("size", toJson layout.size), ("alignment", toJson layout.alignment), ("fields", toJson fields)]
  let entries := (m.funcs.filter (·.stage != .helper)).map (shaderEntry m) ++ legacy
  let obj := Json.mkObj [("version", 1), ("target", match target with | .metal => "msl" | .wgsl => "wgsl" | .spirv => "spirv"),
    ("structs", toJson records), ("entryPoints", toJson entries)]
  let obj := match target with
    | .wgsl =>
      let features : List String := if m.funcs.any (·.intrinsics.contains "simdShuffle") then ["subgroups"] else []
      (obj.setObjVal! "bindGroup" 0).setObjVal! "requiredFeatures" (toJson features)
    | .metal =>
      let obj := if m.usesRayQuery then obj.setObjVal! "requiresRaytracing" true else obj
      let obj := if m.usesMotion then obj.setObjVal! "requiresInstanceMotion" true else obj
      -- Metal 3 argument buffer: one 8-byte MTLResourceID (`gpuResourceID`) per texture.
      if m.usesTextureTable then obj.setObjVal! "textureTable" (Json.mkObj [
        ("encoding", "MTLResourceID"), ("entryBytes", 8), ("namespace", "buffer")]) else obj
    | .spirv =>
      -- A writable storage buffer outside compute is a device feature, whether or not it is stored to.
      let writes (st : Stage) := m.funcs.any fun f => f.stage == st && f.params.any (·.writable)
      let obj := (obj.setObjVal! "descriptorSet" 0).setObjVal! "spirvVersion" "1.5"
      let exts : List String := if m.usesRayQuery then
        ["VK_KHR_deferred_host_operations", "VK_KHR_acceleration_structure", "VK_KHR_ray_query"] else []
      let features : List String := (if m.usesRayQuery then ["accelerationStructure", "rayQuery"] else []) ++
        (if m.usesTextureTable then ["runtimeDescriptorArray", "shaderSampledImageArrayNonUniformIndexing",
          "descriptorBindingPartiallyBound", "descriptorBindingVariableDescriptorCount"] else []) ++
        (if writes .vertex then ["vertexPipelineStoresAndAtomics"] else []) ++
        (if writes .fragment then ["fragmentStoresAndAtomics"] else []) ++
        (if m.usesIntrinsic "simdShuffle" then ["subgroups"] else [])
      let obj := (obj.setObjVal! "requiredExtensions" (toJson exts)).setObjVal! "requiredFeatures" (toJson features)
      match spirvWarnings m with
      | [] => obj
      | ws => obj.setObjVal! "warnings" (toJson ws)
  obj.pretty ++ "\n"

end Clever.Backend.GpuReflection
