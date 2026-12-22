# CleverFX v3 compiler features: ray queries, constant buffers and bindless tables

One CleverLang source compiles to Metal Shading Language (`clever metal --msl`) and to Vulkan 1.3 SPIR-V (`clever spirv`). Each command can also write the JSON reflection manifest (`--emit-reflection`). This branch adds the five compiler features that the CleverFX v3 hardware ray-tracing kernels need, so that those kernels can be written in CleverLang instead of hand-written `.metal`. Apple's Metal compiler accepts every new fixture with `-Werror`, and Khronos `spirv-val` accepts every one under `--target-env vulkan1.3`. On an Apple M5 Max, a test harness binds the compiled kernel using only its manifest, runs it on the ray-tracing hardware, and checks 64 rays against known answers.

`@constant` also works on the existing `par(gpu) for` path. When `sc` is annotated in `renderPass` and `renderPrimaryGbuf`, CleverFX's own engine compiles to MSL that is byte for byte what its `upgrade_constant_scene` rewrite produced, so that rewrite can be deleted.

Open limitations:

- **Vulkan has no ray-query motion blur.** Vulkan ray queries take no time operand, and `SPV_NV_ray_tracing_motion_blur` covers only pipeline traces. On Vulkan, `rayQueryTraceMotion` ignores `time` and traverses each instance at the transform its acceleration structure was built with. The compiler prints a warning, and the SPIR-V manifest records it under `warnings`.
- **Metal step queries cannot use a motion structure.** `intersection_query` accepts no `instance_motion` tag. Step queries therefore require a static `AccelStruct`; alpha-tested foliage lives in its own static TLAS. The checker rejects a step query on a `MotionAccelStruct`.
- **The SPIR-V path has not run on a Vulkan device.** `spirv-val` and the test's binary checks validate it, but no local Vulkan driver was available, so step-query traversal and `cs_lengths` clamping are verified by execution on Metal only.
- **`@gpu` helpers cannot take buffer or table parameters.** Helpers take values, textures, samplers and acceleration structures. An entry point indexes its buffers and tables, then passes records or texture handles to helpers. A software BVH traversal written as helpers over the scene buffer still belongs on the `par(gpu) for` path.
- **Bindless arrays hold textures only.** `Array<T>` is one unsized buffer, and `Array<Texture2D>` is a table of texture handles. There are no arrays of buffers (Metal buffer pointers in an argument buffer, or Vulkan descriptor arrays of storage buffers).
- **`rayQueryUserInstanceId` needs user IDs in the TLAS.** On Metal, the host must build the instance acceleration structure with user-ID or motion instance descriptors, as the test harness does. With plain instance descriptors, `user_instance_id` is undefined.
- **CleverFX still runs `runtime/hwrt_xform.py`.** That script rewrites the software-BVH kernels to use hardware ray tracing. The ray queries added here let those kernels be written directly in CleverLang, but porting them is CleverFX work, not part of this branch.

## 1. Source interface

All new operations are `@gpu` builtins. They are valid in `@ray` entry points and in the helpers those entry points call. WGSL rejects ray queries, unsized `Array<T>` bindings and texture tables, with a diagnostic that names `spirv` and `metal --msl` as the supported targets.

### Types

| Type | Meaning | Metal | SPIR-V |
| --- | --- | --- | --- |
| `AccelStruct` | static instance TLAS | `instance_acceleration_structure` | `OpTypeAccelerationStructureKHR` |
| `MotionAccelStruct` | TLAS with instance motion keys | `acceleration_structure<instancing, instance_motion>` | `OpTypeAccelerationStructureKHR` |
| `RayQuery` | immutable query local | `intersection_result<…>` or `intersection_query<…>` | `OpTypeRayQueryKHR` (Function storage) |
| `Float4x3` | affine transform, 4 columns × 3 rows | `float4x3` | `OpTypeMatrix` of 4 `vec3` |
| `Array<T>` | buffer whose length the host chooses (`&` or `&mut`); `T` is a number or record | `device T*`, `const device T*` or `constant T*` | `OpTypeRuntimeArray` in a `Block` |
| `Array<Texture2D>` | bindless texture table, passed by value | `constant cs_texture2d*` (Metal 3 argument buffer) | `OpTypeRuntimeArray` of images, `UniformConstant` |

`Texture2D` alone now names a float texture, like `Texture2DF32`.

### 1. Masked and motion traces

```
rayQueryTrace(tlas: AccelStruct, origin: Float3, tmin: F32, dir: Float3, tmax: F32): RayQuery          // existing, mask 0xff
rayQueryTraceMasked(tlas: AccelStruct, origin: Float3, dir: Float3, tmin: F32, tmax: F32, mask: U32): RayQuery
rayQueryTraceMotion(tlas: MotionAccelStruct, origin: Float3, dir: Float3, tmin: F32, tmax: F32, mask: U32, time: F32): RayQuery
```

A trace runs to completion and keeps the closest triangle. Every triangle counts as opaque. The new traces take their arguments in the order `origin, dir, tmin, tmax`. The existing `rayQueryTrace` keeps the order `origin, tmin, dir, tmax`. Mixing the two orders is a type error, because `dir` and `tmin` have different types.

| | Metal | Vulkan |
| --- | --- | --- |
| Static | `intersector<triangle_data, instancing[, world_space_data]>`, `force_opacity(opaque)`, `intersect(ray(o, d, tmin, tmax), tlas, mask & 0xff)` | `OpRayQueryInitializeKHR` with ray flags `Opaque` and the mask as `CullMask`, then `OpRayQueryProceedKHR` until it returns false |
| Motion | adds `instance_motion` and calls `intersect(…, mask & 0xff, time)` | the same as static; `time` is ignored (see above) |

Vulkan honors only the low 8 bits of a cull mask. Metal compares all 32 bits, so the Metal lowering masks with `0xff`, and both targets select the same instances. Hosts should use 8-bit instance masks.

### 2. Instance IDs and transforms

```
rayQueryUserInstanceId(q): U32        // Metal user_instance_id, Vulkan OpRayQueryGetIntersectionInstanceCustomIndexKHR
rayQueryCommittedInstanceId(q): U32   // existing: TLAS instance index
rayQueryCommittedFrontFace(q): Bool
rayQueryObjectToWorld(q): Float4x3    // Metal object_to_world_transform, Vulkan OpRayQueryGetIntersectionObjectToWorldKHR
rayQueryWorldToObject(q): Float4x3    // Metal world_to_object_transform, Vulkan OpRayQueryGetIntersectionWorldToObjectKHR
Float4x3 * Float4 -> Float3           // OpMatrixTimesVector: points (w = 1) and directions (w = 0)
Float3 * Float4x3 -> Float4           // OpVectorTimesMatrix: normals, (n * rayQueryWorldToObject(q)).xyz
```

A Vulkan custom index has 24 bits. Metal user IDs have 32 bits. Use IDs below 2^24 on both. A module that reads either transform adds `world_space_data` to its Metal intersectors. Sibling scopes may reuse a query name: the checker gives the later query a unique internal name. Every accessor also takes no arguments; it then reads the most recent query in its lexical scope, like the existing accessors.

### 3. Step queries for non-opaque triangles

```
rayQueryBegin(tlas: AccelStruct, origin: Float3, dir: Float3, tmin: F32, tmax: F32, mask: U32): RayQuery
rayQueryProceed(q): Bool                  // Metal q.next(), Vulkan OpRayQueryProceedKHR
rayQueryCandidateHit(q): Bool             // the candidate is a triangle
rayQueryCandidateT(q): F32
rayQueryCandidateBary(q): Float2
rayQueryCandidatePrimId(q): U32
rayQueryCandidateInstanceId(q): U32
rayQueryCandidateUserInstanceId(q): U32
rayQueryCandidateFrontFace(q): Bool
rayQueryConfirmIntersection(q)            // Metal commit_triangle_intersection(), Vulkan OpRayQueryConfirmIntersectionKHR
rayQueryTerminate(q)                      // Metal abort(), Vulkan OpRayQueryTerminateKHR
while (cond) { … }                        // new shader statement; cond is evaluated before every iteration
```

A step query uses each triangle's own opacity. Metal uses `intersection_query<triangle_data, instancing>` with `assume_geometry_type(triangle)`. Vulkan initializes with no ray flags. Opaque triangles commit on their own. The loop sees each non-opaque triangle as a candidate. Committed accessors work on both kinds of query. Candidate accessors, proceed, confirm and terminate require a step query, and the checker enforces this. Read candidate data only after `rayQueryCandidateHit` returns true.

```
val leaf: RayQuery = rayQueryBegin(foliage, origin, dir, 0.001, 1000.0, camera.mask)
while (rayQueryProceed(leaf)) {
  if (rayQueryCandidateHit(leaf)) {
    val m = materials[rayQueryCandidateUserInstanceId(leaf)]
    if (coverage(textures[m.alphaTexture], smp, uvAt(leaf)) >= camera.alphaCutoff) {
      rayQueryConfirmIntersection(leaf)
    }
  }
}
```

The body of a `while` counts as divergent control flow, so derivatives and barriers inside it are rejected.

### 4. `@constant`

```
@ray @compute fun shade(@constant @binding(0) camera: &Camera, @constant @binding(3) materials: &Array<Material>, …)
export fun renderPass(acc: &mut Slice<F32>, @constant sc: &Array<U32, 65568>, …) { par(gpu) for … }
```

- **Explicit shader bindings.** A read-only `&` record or array binding becomes `constant T&` or `constant T*` in Metal. Vulkan and WGSL keep a read-only storage buffer (`NonWritable` in SPIR-V; `var<storage, read>` in WGSL), so the host's descriptor type stays the same. The manifest adds `"addressSpace": "constant"` to the binding. `@constant` on `&mut`, or on any binding that is not a buffer, is an error.
- **Host functions that launch `par(gpu) for`.** A captured `@constant` parameter becomes `constant uint* clv_bN` on the kernel, and on every helper instance it reaches, because the Metal backend already specializes helpers by pointer address space. This is exactly what CleverFX's `upgrade_constant_scene` does to `renderPass_k0` and `renderPrimaryGbuf_k2`. Annotate `sc` and delete the rewrite. `@constant` on a host parameter that is not a `&` borrow is a parse error. `clever metal` rejects a `@constant` parameter that no `par(gpu) for` in the same function captures, so the annotation never silently has no effect on Metal. Other targets ignore it. Annotate the function that contains the loop.

### 5. Unsized buffers and bindless texture tables

```
@binding(4) uvs: &Array<Float2>              // read-only, unsized
@binding(7) hits: &mut Array<Hit>            // writable, unsized
@binding(5) textures: Array<Texture2D>       // bindless table
texSample(textures[i], smp, uv)              // any index expression; the handle can also be passed to a helper
```

Every index into an unsized binding is clamped to the element count the host supplies. The counts are stored in the hidden buffer `cs_lengths`, at binding *highest source binding + 1*, as one `U32` per unsized binding, in parameter order. If that binding would be 31 or higher, the checker rejects the shader. Each count must be at least 1.

- **Metal.** A table is a buffer of 8-byte `MTLResourceID`s. Write `texture.gpuResourceID` for each texture, bind the buffer at the table's binding in the buffer namespace, and call `useResource(_:usage:)` for every texture.
- **Vulkan.** A table is a runtime descriptor array of sampled images at its binding. The module declares `RuntimeDescriptorArray`, `ShaderNonUniform`, `SampledImageArrayNonUniformIndexing` and `SPV_EXT_descriptor_indexing`. The index may diverge, so every access chain, loaded handle, helper texture parameter and `OpSampledImage` derived from a table is decorated `NonUniform`.

## 2. Reflection manifest

The keys below are added only when a shader uses the feature. Manifests of existing shaders are unchanged, byte for byte. Entry points and struct layouts are identical in the Metal and SPIR-V manifests.

Binding objects:

| Key | When | Value |
| --- | --- | --- |
| `kind` | always | adds `"texture_array"` (bindless table) to `buffer`, `texture`, `sampler`, `acceleration_structure` |
| `type` | always | adds `"MotionAccelStruct"`, `"array<T>"` and `"binding_array<texture_2d<f32>>"` |
| `addressSpace` | `@constant` and `cs_lengths` | `"constant"` |
| `runtimeSized` | unsized buffer or table | `true` |
| `lengthIndex` | unsized buffer or table | index of its count in `cs_lengths` |
| `arrayStride` | unsized buffer | bytes per element. `minBindingSize` is one element |
| `hidden` | `cs_lengths` only | `"elementCounts"` |
| `lengthsOf` | `cs_lengths` only | binding names whose counts it holds, in order |

Module keys:

| Target | Key | Value |
| --- | --- | --- |
| `msl` | `requiresRaytracing` | `true` when any query or acceleration structure is used (existing) |
| `msl` | `requiresInstanceMotion` | `true` when a `MotionAccelStruct` or motion trace is used |
| `msl` | `textureTable` | `{"encoding": "MTLResourceID", "entryBytes": 8, "namespace": "buffer"}` |
| `spirv` | `requiredFeatures` | adds `runtimeDescriptorArray`, `shaderSampledImageArrayNonUniformIndexing`, `descriptorBindingPartiallyBound`, `descriptorBindingVariableDescriptorCount` for tables |
| `spirv` | `warnings` | list of strings; the motion-time note |

Example: the hidden count buffer of `shade` in [`tests/gpu/cfx3_hwrt_features.clvr`](tests/gpu/cfx3_hwrt_features.clvr).

```json
{"binding": 8, "name": "cs_lengths", "kind": "buffer", "access": "read", "type": "array<u32>",
 "addressSpace": "constant", "runtimeSized": true, "arrayStride": 4, "minBindingSize": 16,
 "hidden": "elementCounts", "lengthsOf": ["materials", "uvs", "textures", "hits"]}
```

## 3. Verification

| Check | Result |
| --- | --- |
| Build | `lake build clever`: `Build completed successfully (484 jobs).` with no errors. |
| Feature suite | `python3 tests/gpu/cfx3_features.py --require-tools` passed. It runs Apple `metal -Werror` on the MSL, with `static_assert`s for every record and for the 8-byte table entry. It runs `spirv-val --target-env vulkan1.3` on four modules and Naga on the portable one. It decodes the binaries to check opcodes, ray flags, cull masks, capabilities, extensions, `NonUniform` coverage, runtime-array strides and binding decorations against the manifest. It also checks 14 diagnostics, the WGSL rejections, the motion warning, sibling queries that reuse a name, and the `par(gpu)` constant capture with and without optimization. |
| Metal hardware run | `Metal Apple M5 Max: 64 rays matched. Masks, user IDs, 32 alpha-rejected and 32 confirmed candidates, any-hit termination, 32 motion hits at time 0.5 and none at time 0, instance transforms, clamped table indices.` |
| Harness mutation tests | The harness failed, as it should, on each of four broken versions of the generated MSL: without `commit_triangle_intersection`, with the motion time forced to 0, with a clamp past the table end, and without `abort`. |
| Existing GPU suites | `stages.py`: `Shader interfaces and reflection passed.` `spirv_ray.py --require-tools`: `Native shader binaries, reflection and query scope passed. spirv-val=True, Naga=True, Metal=True`. |
| Unchanged output | Every GPU source in `tests/`, `examples/` and `lib/` (46 files) was compiled for Metal and WGSL with the optimizer on and off, and for SPIR-V: 230 compilations. The base compiler (`333b5b82`) and this branch produced identical output, diagnostics and exit status in all of them. The six shaders of the CleverFX `cleverfx_gpu` package also compiled identically, for MSL with its manifest and for SPIR-V. |
| CleverFX `@constant` | With `@constant sc` in `renderPass` and `renderPrimaryGbuf`, `clever metal engine/src/main.clvr --msl` emits kernels 1 and 3 (24,046 and 11,958 lines) that are identical to the output of `upgrade_constant_scene` applied to the unannotated build. Kernel 2 is unchanged. The same holds for the mesh variant produced by `runtime/mesh_variant.py`. Both kernels compile with the `build.sh` flags, and `clever build engine --target exe --release` builds the annotated host. The annotated engine still passes `clever check` and `clever c`. |
| Package path | The feature fixture, added to the `cleverfx_gpu` package, passes `clever check`, Metal `-Werror` and `spirv-val`. |
| Fast tier (`tests/run.sh`) | 38 of 44 sections passed, including 968 of 969 differential programs and all 154 32-bit interpreter programs. Five failures are on the known pre-existing list: `err_help_import`, the std `textcheck`, the SHA-512 assembly count, the optimizer axiom audit, and the scoreboard rows. The sixth was the new CleverFX section: the sibling-query test had been added while the run was in progress, before its fix was built. After the rebuild, that section passes on its own (above). |

Validators: Khronos SPIRV-Tools v2025.1 `spirv-val`, Naga 31.0.1, Apple `metal` 32023.921. `spirv-val` and Naga are not on `PATH` here. Pass them in with `SPIRV_VAL` and `NAGA_SPV`/`NAGA`.

```sh
lake build clever
export SPIRV_VAL=…/spirv-val NAGA_SPV=…/naga NAGA=…/naga
python3 tests/gpu/cfx3_features.py --require-tools   # needs a ray-tracing Metal device and swiftc
python3 tests/gpu/stages.py
python3 tests/gpu/spirv_ray.py --require-tools
C=.lake/build/bin/clever F=tests/gpu/cfx3_hwrt_features.clvr
"$C" metal "$F" --msl -o out/f.metal --emit-reflection out/f.msl.json
xcrun -sdk macosx metal -Werror -c out/f.metal -o out/f.air
"$C" spirv "$F" -o out/f.spv --emit-reflection out/f.spv.json
spirv-val --target-env vulkan1.3 out/f.spv
```

Without `--require-tools`, the suite skips any validator that is not installed. It also skips the hardware run when no Metal 3 ray-tracing device is present: the harness exits with status 2.

## 4. Files

| File | Change |
| --- | --- |
| `Clever/Gpu/IR.lean` | query kinds, `accel (motion)`, `mat4x3`, `runtimeArray`, `loop`, `Param.constant`, the hidden count binding |
| `Clever/Gpu/Check.lean` | new builtins and their typing, the step-only accessor check, `while`, clamped unsized indexing, `@constant` and binding-range checks |
| `Clever/Gpu/Emit.lean` | Metal tracers, `intersection_query` lowering, accessors, `constant` address space, argument-buffer tables, `while` in MSL and WGSL |
| `Clever/Backend/SPIRV.lean`, `SPIRV/Words.lean` | masked, motion and step initialization, candidate and committed accessors, matrices, structured `while`, runtime arrays, `NonUniform`, capabilities, `cs_lengths` |
| `Clever/Backend/GpuReflection.lean` | the manifest keys above, SPIR-V warnings |
| `Clever/Backend/Metal.lean`, `Clever/Flow/GpuKernel.lean`, `Clever/Core/Core.lean`, `Clever/Driver.lean` | `@constant` on captured `par(gpu)` buffers |
| `Clever/Syntax/*.lean`, `Clever/Core/Elab.lean`, `Main.lean` | `Array<T>`, `@constant`, the host diagnostic for unsized arrays, warning output |
| `tests/gpu/cfx3_*.clvr`, `cfx3_features.py`, `cfx3_metal_run.swift`, `spirv_ray.py`, `tests/run.sh` | fixtures, binary, manifest and diagnostic checks, the hardware run, the new test section |
| `editors/vscode/` | `@constant` and the new type names |
