import Clever.Backend.WGSL
import Clever.Gpu.Emit
import Lean.Data.Json

/-! Host-visible shader interfaces. All indices are those used by the selected target.
Offsets and sizes describe buffer memory, independently of vertex attribute packing. -/
namespace Clever.Backend.GpuReflection

open Lean (Json toJson)
open Clever.Gpu

private def fieldJson (f : Field) : Json :=
  Json.mkObj ([("name", toJson f.name), ("type", toJson (typeName .wgsl f.ty))] ++
    match f.attr with
    | .location i => [("location", toJson i)] | .builtin n => [("builtin", toJson n)] | _ => [])

private def alignTo (n a : Nat) := (n + a - 1) / a * a

private def recordLayout (r : Record) : Nat × Nat × List Json := Id.run do
  let mut offset := 0
  let mut align := 1
  let mut fields := #[]
  for f in r.fields do
    if let .num _ lanes := f.ty then
      let bytes := if lanes == 3 then 16 else lanes * 4
      offset := alignTo offset bytes
      align := max align bytes
      let field := (fieldJson f).setObjVal! "emittedName" (toJson (fieldName f.name))
      fields := fields.push (field.setObjVal! "offset" (toJson offset))
      offset := offset + bytes
  return (alignTo offset align, align, fields.toList)

private def byteSize (m : Gpu.Module) : Ty → Nat
  | .num _ n => (if n == 3 then 4 else n) * 4
  | .record n => ((m.records.find? (·.name == n)).map (recordLayout · |>.1)).getD 0
  | .array t n => byteSize m t * n
  | _ => 0

private def binding (i : Nat) (name kind access : String) := Json.mkObj [
  ("binding", toJson i), ("name", toJson name), ("kind", toJson kind), ("access", toJson access)]

private def entry (name stage : String) (size : Option (List Nat)) (bindings : List Json) :=
  Json.mkObj [("name", toJson name), ("stage", toJson stage), ("workgroupSize", toJson size),
    ("bindings", toJson bindings)]

private def shaderEntry (m : Gpu.Module) (f : Gpu.Func) : Json := Id.run do
  let mut bs := #[]
  for a in f.params do
    if let .binding i := a.attr then
      let b := binding i a.name (bindingKind a.ty) (if a.writable then "read_write" else "read")
      let mut b := b.setObjVal! "type" (toJson (typeName .wgsl a.ty))
      if bindingKind a.ty == "buffer" then b := b.setObjVal! "minBindingSize" (toJson (byteSize m a.ty))
      if let .array el _ := a.ty then b := b.setObjVal! "arrayStride" (toJson (byteSize m el))
      bs := bs.push b
  let d := entry (entryName f) f.stage.name (if f.stage == .compute then some f.workgroup else none) bs.toList
  let d := d.setObjVal! "sourceName" (toJson f.name)
  let d := d.setObjVal! "inputs" (toJson ((inputs m f).map fieldJson))
  let d := d.setObjVal! "outputs" (toJson ((outputs m f).map fieldJson))
  return d.setObjVal! "workgroupStorageBytes" (toJson ((f.sharedVars.map (byteSize m ·.ty)).sum))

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

def manifest (target : Gpu.Target) (m : Gpu.Module) (legacy : List Json) : String :=
  let records := m.records.map fun r =>
    let (size, align, fields) := recordLayout r
    Json.mkObj [("name", toJson r.name), ("type", toJson (typeName .wgsl (.record r.name))),
      ("size", toJson size), ("alignment", toJson align), ("fields", toJson fields)]
  let entries := (m.funcs.filter (·.stage != .helper)).map (shaderEntry m) ++ legacy
  let obj := Json.mkObj [("version", 1), ("target", if target == .metal then "msl" else "wgsl"),
    ("structs", toJson records), ("entryPoints", toJson entries)]
  let features : List String := if m.funcs.any (·.intrinsics.contains "simdShuffle") then ["subgroups"] else []
  let obj := if target == .wgsl then (obj.setObjVal! "bindGroup" 0).setObjVal! "requiredFeatures" (toJson features) else obj
  obj.pretty ++ "\n"

end Clever.Backend.GpuReflection
