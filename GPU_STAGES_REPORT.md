# GPU graphics stages

The façade compiles from one CleverLang source to a vertex shader, a fragment shader and a 64-lane compute kernel. The fragment shader intersects a view ray with a unit room, filters the window grid with `fwidth`, combines the room and sky with Schlick Fresnel, and applies the AgX Rec.709 transform. [Showcase shader](tests/gpu/storeylab_facade_glass.clvr)

| Emitted entry point | Stage | Host bindings |
| --- | --- | --- |
| `cs_entry_facadeVertex` | vertex | 0 scene buffer |
| `cs_entry_facadeGlass` | fragment | 0 scene buffer, 1 room texture, 2 sampler, 3 depth texture |
| `cs_entry_reduceLuminance` | compute, 64 × 1 × 1 | 0 input buffer of 1,024 floats, 1 output buffer of 16 floats |

## Phase 2 · Native Vulkan and hardware ray queries

`clever spirv F -o F.spv --emit-reflection F.json` compiles the explicit GPU stages directly to a little-endian SPIR-V 1.5 module for Vulkan 1.3. The compiler is written in Lean. Shader builds require no external translator. Descriptor set zero, binding numbers, member offsets, array strides, and workgroup dimensions come from the same checked module as the JSON. Vertex output uses the Vulkan convention for a positive-height viewport.

`@ray fun` declares a compute entry point. Use `@ray @fragment` or `@ray @vertex` for a graphics entry. A trace finds the closest opaque triangle in an instance acceleration structure within the supplied distance interval and with visibility mask `0xff`. Bind the result to an immutable `RayQuery` to keep several traces live. Zero-argument accessors read the most recent trace in their lexical scope. Check `rayQueryCommittedHit` before reading distance, instance index, primitive index, or barycentrics. Metal uses its intersector API. Vulkan uses `SPV_KHR_ray_query` and lists the required Vulkan extensions and shader features in the manifest. WGSL reports an unsupported-target diagnostic for ray queries. [Shadow shader](tests/gpu/hwrt_shadow_query.clvr) · [Khronos ray-query specification](https://github.khronos.org/SPIRV-Registry/extensions/KHR/SPV_KHR_ray_query.html)

| Verification | Result |
| --- | --- |
| Build and regressions | `lake build clever` completed all 484 jobs. Both GPU suites passed. The Phase 1 façade’s MSL, WGSL, and both JSON manifests matched the original artifacts byte for byte. |
| Binary validation | Khronos `spirv-val` v2025.1 accepted the modules under `--target-env vulkan1.3`, including the ray-query extension. Naga 30.0.2 independently validated the façade and intrinsics binaries, three entry points each. Tests decoded the binary decorations and compared them with the manifest. |
| Metal ray query | Apple’s `metal -Werror -c` compiled the shadow shader, including compile-time assertions for the 24-byte hit record and every field offset. |
| Direct Vulkan rendering and compute | SwiftShader executed the native binary. All 1,024 RGBA bytes of a 16 × 16 façade render matched the independently translated WGSL reference. The shared-memory reduction produced all 16 expected sums for inputs 0–1,023. |
| Direct Vulkan ray query | Mesa Lavapipe executed 64 rays against two instances of a two-triangle mesh. All 48 hits returned the nearest distance of 2, instance index 1, primitive index 1, and the expected barycentrics. All 16 misses returned the shader’s visible flag and zero payload. Execution used software Vulkan devices. |

### Reproduce the compiler and validator checks

```sh
lake build clever
C=.lake/build/bin/clever
F=tests/gpu/storeylab_facade_glass.clvr
R=tests/gpu/hwrt_shadow_query.clvr
mkdir -p out
"$C" spirv "$F" -o out/facade.spv --emit-reflection out/facade.spv.json
"$C" spirv "$R" -o out/shadow.spv --emit-reflection out/shadow.spv.json
spirv-val --target-env vulkan1.3 out/facade.spv
spirv-val --target-env vulkan1.3 out/shadow.spv
"$C" metal "$R" --msl -o out/shadow.metal
xcrun -sdk macosx metal -fmodules-cache-path=out/metal-cache -Werror -c out/shadow.metal -o out/shadow.air
python3 tests/gpu/stages.py
python3 tests/gpu/spirv_ray.py --require-tools
```

The strict test requires `spirv-val`, a Naga CLI with SPIR-V input, and Apple Metal. Set `SPIRV_VAL` or `NAGA_SPV` to use a validator outside `PATH`. The ordinary fast-tier run exercises binary, reflection, and diagnostic checks and invokes each installed validator. [Phase 2 tests](tests/gpu/spirv_ray.py)

## Phase 1 build and reproduction

```sh
lake build clever
C=.lake/build/bin/clever
F=tests/gpu/storeylab_facade_glass.clvr
mkdir -p out
"$C" check "$F"
"$C" metal "$F" --msl -o out/facade.metal --emit-reflection out/facade.msl.json
"$C" wgsl "$F" -o out/facade.wgsl --emit-reflection out/facade.wgsl.json
xcrun -sdk macosx metal -fmodules-cache-path=out/metal-cache -Werror -c out/facade.metal -o out/facade.air
xcrun -sdk macosx metallib out/facade.air -o out/facade.metallib
python3 tests/gpu/stages.py
```

## Shader interface

`@gpu fun` declares a shader helper. Stage parameters accept I/O records or individual annotated inputs. Use `@gpu data` for buffer records, `@binding(N)` for resources, and `@shared var` at the start of a compute body for zero-initialized workgroup arrays. The checker follows helper calls when enforcing stage and uniform-control restrictions. Fixed-array indexing rejects out-of-range literals and clamps dynamic indices to the declared extent.

The JSON records the emitted entry name, stage, I/O, bindings, access, minimum buffer sizes, struct byte offsets and compute group dimensions. WGSL uses group zero. Metal uses the reflected index in the buffer, texture or sampler namespace. Type strings use WGSL notation. The scene record has 16-byte alignment, a 48-byte stride and field offsets 0, 16, 24 and 32. The host chooses vertex buffer slots and strides. For Metal dispatch, use the manifest’s workgroup dimensions. WGSL embeds the dimensions in the entry point.

## Phase 1 verification

- `lake build clever` completed all 480 jobs with zero errors.
- Apple Metal compiled the showcase with warnings treated as errors and linked the metallib. Metal compile-time assertions checked the record sizes, alignment and individual offsets.
- Naga 30.0.2 parsed and validated the unmodified showcase WGSL. Its independently calculated struct layouts matched reflection. SwiftShader linked the vertex and fragment stages into a Vulkan render pipeline. The compute dispatch on inputs 0 through 1,023 matched all 16 reference sums.
- The complementary fixture covers integer interpolation, both derivative axes, texture overloads and SIMD shuffle. Metal compiled it. Naga validated its subgroup body in its own dialect. This Naga release rejects the standard `enable subgroups;` directive. The emitter includes the directive and records the required WebGPU feature. [WGSL subgroups](https://www.w3.org/TR/WGSL/#extension-subgroups)

## Phase 1 regression results

The repository’s default fast tier passed 36 of 43 sections, including the new graphics section. All seven failing sections reproduced on the base revision under the same environment.

The existing WGSL suite passed its interpreter, 32-bit interpreter and compiled-C comparisons. Naga also validated all six emitted files. Across 42 pre-existing GPU sources, the base and feature compilers produced identical output, diagnostics and exit status for all 168 Metal/WGSL compilations with optimization on and off. The editor grammar and all five tokenization snapshots passed. The Metal runtime suite skipped because the sandbox exposed no Metal device. The CUDA runtime suite skipped because CUDA headers were unavailable.

The standalone Lean parser and GPU fence tests passed. The standalone core checker test produced the same five diagnostics as base commit `a48eafac`, including a missing native interpreter symbol.

The fast-tier differential run passed 968 of 969 programs across the interpreter, C, Wasm and JavaScript. The separate 32-bit interpreter run passed all 154. The single differential failure expects an import hint for `sha256`. The compiler on the base commit also emits only the unknown-function diagnostic.

The other failing checks reproduced on the base commit. The SHA-512 assembly count differs from its fixture, the optimizer proof audit references a missing theorem, the standard-library text fixture calls three missing functions, and the benchmark scoreboard references old crypto paths. The managed sandbox denies both macOS Seatbelt initialization and the localhost TCP echo test.
