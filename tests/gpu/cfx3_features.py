#!/usr/bin/env python3
"""CleverFX v3 compiler features through the public CLI: masked and motion traces, user
instance IDs and transforms, step queries with candidate confirmation, `@constant` buffers,
unsized buffers and bindless texture tables. Both targets compile from one source. Apple
Metal compiles the MSL with -Werror; spirv-val checks the Vulkan 1.3 binary when available.
With a ray-tracing Metal device and swiftc, the kernels also run on hardware."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from stages import CLEVER, METAL, ROOT, compile_shader, run
from spirv_ray import NAGA, SPIRV_VAL, compile_binary, instructions, literal, rejection

HERE = Path(__file__).resolve().parent
FEATURES = HERE / "cfx3_hwrt_features.clvr"
CONSTANT = HERE / "cfx3_constant.clvr"
CAPTURE = HERE / "cfx3_constant_capture.clvr"
RUNTIME = HERE / "cfx3_hwrt_runtime.clvr"
HARNESS = HERE / "cfx3_metal_run.swift"
SWIFTC = shutil.which("swiftc")

# SPIR-V opcodes, capabilities and decorations used below (Khronos unified grammar).
OP_DECORATE, OP_CAPABILITY, OP_EXTENSION = 71, 17, 10
OP_ACCESS_CHAIN, OP_LOAD, OP_SAMPLED_IMAGE, OP_VARIABLE, OP_RUNTIME_ARRAY = 65, 61, 86, 59, 29
OP_INIT, OP_PROCEED, OP_TERMINATE, OP_CONFIRM = 4473, 4477, 4474, 4476
OP_CUSTOM_INDEX, OP_FRONT_FACE, OP_OBJECT_TO_WORLD, OP_WORLD_TO_OBJECT = 6019, 6025, 6031, 6032
OP_VECTOR_TIMES_MATRIX, OP_MATRIX_TIMES_VECTOR, OP_TYPE_MATRIX = 144, 145, 24
NON_UNIFORM = 5300


def bindings(abi, entry):
    [ep] = [e for e in abi["entryPoints"] if e["sourceName"] == entry]
    return {b["name"]: b for b in ep["bindings"]}


def check_spirv(out):
    spv, ops, abi = compile_binary(FEATURES, out, ray=True)
    codes = {op for op, _ in ops}
    assert {OP_PROCEED, OP_TERMINATE, OP_CONFIRM, OP_CUSTOM_INDEX, OP_FRONT_FACE, OP_OBJECT_TO_WORLD,
            OP_WORLD_TO_OBJECT, OP_VECTOR_TIMES_MATRIX, OP_MATRIX_TIMES_VECTOR, OP_TYPE_MATRIX,
            OP_RUNTIME_ARRAY} <= codes
    caps = {args[0] for op, args in ops if op == OP_CAPABILITY}
    assert {4472, 5301, 5302, 5307} <= caps, caps
    assert {literal(a)[0] for op, a in ops if op == OP_EXTENSION} == {"SPV_KHR_ray_query", "SPV_EXT_descriptor_indexing"}
    constants = {a[1]: a[2] for op, a in ops if op == 43}
    # Traces force opacity (flags 1); the step queries use the geometry's opacity (flags 0).
    inits = [a for op, a in ops if op == OP_INIT]
    assert sorted(constants[a[2]] for a in inits) == [0, 0, 1, 1]
    # The motion trace and both step queries pass the camera mask; only the shadow ray is literal.
    assert sorted(constants.get(a[3], "dynamic") for a in inits if a[3] in constants) == [2, 255]
    # Every handle derived from the texture table, or reaching a helper, is NonUniform.
    nonuniform = {a[0] for op, a in ops if op == OP_DECORATE and a[1] == NON_UNIFORM}
    tables = {a[1] for op, a in ops if op == OP_VARIABLE and a[2] == 0 and
              any(op2 == 32 and b[0] == a[0] and b[2] in {r[0] for o, r in ops if o == OP_RUNTIME_ARRAY}
                  for op2, b in ops)}
    chains = [a[1] for op, a in ops if op == OP_ACCESS_CHAIN and a[2] in tables]
    loads = [a[1] for op, a in ops if op == OP_LOAD and a[2] in chains]
    sampled = [a[1] for op, a in ops if op == OP_SAMPLED_IMAGE]
    assert len(tables) == 2 and len(chains) == 3 and len(loads) == 3 and len(sampled) == 3
    assert set(chains + loads + sampled) <= nonuniform
    assert set(abi["requiredFeatures"]) == {
        "accelerationStructure", "rayQuery", "runtimeDescriptorArray",
        "shaderSampledImageArrayNonUniformIndexing", "descriptorBindingPartiallyBound",
        "descriptorBindingVariableDescriptorCount"}
    [warning] = abi["warnings"]
    assert warning.startswith("rayQueryTraceMotion: Vulkan ray queries have no time operand")
    r = subprocess.run([CLEVER, "spirv", FEATURES, "-o", out / "warn.spv"], text=True, capture_output=True, cwd=ROOT)
    assert r.returncode == 0 and "warning: rayQueryTraceMotion" in r.stderr
    return abi


def check_metal(out, spirv_abi):
    msl, abi = compile_shader(FEATURES, out, "metal")
    assert abi["entryPoints"] == spirv_abi["entryPoints"] and abi["structs"] == spirv_abi["structs"]
    assert abi["requiresRaytracing"] and abi["requiresInstanceMotion"]
    assert abi["textureTable"] == {"encoding": "MTLResourceID", "entryBytes": 8, "namespace": "buffer"}
    for text in [
        "intersector<triangle_data, instancing, instance_motion, world_space_data> tracer;",
        "intersector<triangle_data, instancing, world_space_data> tracer;",
        "tracer.intersect(ray(origin, direction, tmin, tmax), scene, mask & 0xffu, time);",
        "metal::raytracing::intersection_query<metal::raytracing::triangle_data, metal::raytracing::instancing> v_leaf;",
        "v_leaf.reset(metal::raytracing::ray(v_camera.f_origin, v_dir, 0.001f, 1000.0f), v_foliage, v_camera.f_mask & 0xffu, cs_step_params());",
        "while (v_leaf.next()) {", "v_leaf.commit_triangle_intersection();", ".abort();",
        "v_leaf.get_candidate_user_instance_id()", "v_body.user_instance_id", "v_body.world_to_object_transform *",
        "* v_body.world_to_object_transform).xyz", "v_body.triangle_front_facing",
        "constant cs_type_Camera& v_camera [[buffer(0)]]", "constant cs_type_Material* v_materials [[buffer(3)]]",
        "const device float2* v_uvs [[buffer(4)]]", "constant cs_texture2d* v_textures [[buffer(5)]]",
        "device cs_type_Hit* v_hits [[buffer(7)]]", "constant uint* cs_lengths [[buffer(8)]]",
        "acceleration_structure<metal::raytracing::instancing, metal::raytracing::instance_motion> v_bodies [[buffer(2)]]",
        "v_textures[min(v_m.f_alphaTexture, (cs_lengths[2] - 1u))].handle",
    ]:
        assert text in msl, text
    # The table entry is one resource ID; check the size the manifest promises with Metal itself.
    if METAL:
        checked = out / "table_size.metal"
        checked.write_text(msl + '\nstatic_assert(sizeof(cs_texture2d) == 8, "MTLResourceID entry");\n')
        run("xcrun", "-sdk", "macosx", "metal", "-Werror", f"-fmodules-cache-path={out / 'modules'}",
            "-c", checked, "-o", out / "table_size.air")


def check_manifest(abi):
    shade = bindings(abi, "shade")
    assert {n for n, b in shade.items() if b.get("addressSpace") == "constant"} == {"camera", "materials", "cs_lengths"}
    assert [n for n, b in shade.items() if b.get("runtimeSized")] == ["materials", "uvs", "textures", "hits", "cs_lengths"]
    assert [shade[n]["lengthIndex"] for n in ["materials", "uvs", "textures", "hits"]] == [0, 1, 2, 3]
    assert shade["textures"]["kind"] == "texture_array" and "arrayStride" not in shade["textures"]
    assert shade["bodies"]["type"] == "MotionAccelStruct" and shade["foliage"]["type"] == "AccelStruct"
    lengths = shade["cs_lengths"]
    assert lengths["binding"] == 8 and lengths["hidden"] == "elementCounts" and lengths["minBindingSize"] == 16
    assert lengths["lengthsOf"] == ["materials", "uvs", "textures", "hits"]
    assert shade["materials"]["arrayStride"] == 32 and shade["hits"]["arrayStride"] == 64
    shadow = bindings(abi, "foliageShadow")
    assert shadow["cs_lengths"]["binding"] == 4 and shadow["cs_lengths"]["lengthsOf"] == ["materials", "textures"]


def check_constant(out):
    """`@constant` and `while` stay portable: Metal, WGSL with Naga, and SPIR-V."""
    msl, mt = compile_shader(CONSTANT, out, "metal")
    wgsl, wg = compile_shader(CONSTANT, out, "wgsl")
    _, _, sp = compile_binary(CONSTANT, out)
    assert mt["entryPoints"] == wg["entryPoints"] == sp["entryPoints"]
    assert "constant cs_type_Scene& v_scene [[buffer(0)]]" in msl and "constant float* v_weights [[buffer(1)]]" in msl
    assert "while ((v_i < v_scene.f_count)) {" in msl and "while ((v_i < cs_entry_expose_v_scene.f_count)) {" in wgsl
    b = bindings(mt, "expose")
    assert b["scene"]["addressSpace"] == b["weights"]["addressSpace"] == "constant" and "addressSpace" not in b["out"]


def check_capture(out):
    """`@constant` on a captured `par(gpu)` buffer changes only its address space, in the kernel
    and in each helper instance, which is what CleverFX's `upgrade_constant_scene` patched."""
    plain = out / "capture_plain.clvr"
    plain.write_text(CAPTURE.read_text().replace("@constant sc", "sc"))
    texts = []
    optimized = out / "capture_opt.metal"
    run(CLEVER, "metal", CAPTURE, "--msl", "-o", optimized)
    assert "constant uint* clv_b1 [[buffer(1)]]" in optimized.read_text()
    for src in (CAPTURE, plain):
        msl = out / (src.stem + ".metal")
        run(CLEVER, "metal", src, "--msl", "--no-opt", "-o", msl)
        texts.append(msl.read_text())
        if METAL:
            run("xcrun", "-sdk", "macosx", "metal", "-Werror", "-Wno-unused-function",
                f"-fmodules-cache-path={out / 'modules'}", "-c", msl, "-o", msl.with_suffix(".air"))
    annotated, base = texts
    assert "constant uint* clv_b1 [[buffer(1)]]" in annotated and "device uint* clv_b0 [[buffer(0)]]" in annotated
    assert "static uint clv_f1_lookup(constant uint* l0, ulong l1)" in annotated
    expected = base.replace("device uint* clv_b1", "constant uint* clv_b1").replace(
        "device uint* l2", "constant uint* l2").replace("clv_f1_lookup(device uint*", "clv_f1_lookup(constant uint*")
    assert annotated == expected


def sibling_queries(out):
    """Sibling scopes may reuse a query name for queries of different kinds."""
    src = out / "siblings.clvr"
    src.write_text("""@ray fun f(@binding(0) a: AccelStruct, @binding(1) o: &mut Array<F32, 3>, @binding(2) n: &Array<U32, 1>) {
  if (n[0u32] == 0u32) {
    val q = rayQueryBegin(a, Float3(0.0), Float3(1.0), 0.0, 1.0, 1u32)
    while (rayQueryProceed(q)) { rayQueryConfirmIntersection(q) }
    o[0u32] = rayQueryCommittedT(q)
  } else {
    val q = rayQueryTraceMasked(a, Float3(0.0), Float3(1.0), 0.0, 1.0, 1u32)
    o[1u32] = rayQueryCommittedT(q) + rayQueryCommittedT()
  }
  val q = rayQueryBegin(a, Float3(0.0), Float3(1.0), 0.0, 1.0, 1u32)
  rayQueryTerminate(q)
  o[2u32] = rayQueryCommittedT(q)
}
""")
    msl, _ = compile_shader(src, out, "metal")
    assert msl.count("get_committed_distance()") == 2 and msl.count(".distance") == 2, msl
    compile_binary(src, out, ray=True)


def diagnostics(out):
    src = out / "bad.clvr"
    head = "@gpu data D(val x: U32)\n"
    cases = [
        ("@ray fun f(@binding(0) a: AccelStruct) {\n  rayQueryTraceMotion(a, Float3(0.0), Float3(1.0), 0.0, 1.0, 1u32, 0.5)\n}",
         "rayQueryTraceMotion needs a MotionAccelStruct"),
        ("@ray fun f(@binding(0) a: MotionAccelStruct) {\n  rayQueryBegin(a, Float3(0.0), Float3(1.0), 0.0, 1.0, 1u32)\n}",
         "step queries traverse a static AccelStruct"),
        ("@ray fun f(@binding(0) a: AccelStruct) {\n  rayQueryTraceMasked(a, Float3(0.0), Float3(1.0), 0.0, 1.0, 1u32)\n"
         "  while (rayQueryProceed()) { }\n}", "`rayQueryProceed` needs a step query from rayQueryBegin"),
        ("@compute fun f(@constant @binding(0) a: &mut Array<U32, 4>) { }", "@constant applies to a read-only `&` buffer binding"),
        ("@compute fun f(@constant @binding(0) t: Texture2D) { }", "@constant applies to a read-only `&` buffer binding"),
        ("@compute fun f(@binding(30) a: &Array<U32>) { }", "needs @binding(31), past the portable Metal range"),
        ("@compute fun f(@binding(0) a: &mut Array<U32, 4>) {\n  var i = 0u32\n  while (i) { i = 1u32 }\n}",
         "while condition must be Bool"),
        ("@compute fun f(@binding(0) a: &Array<Texture2D>) { }", "pass shader resource handles by value"),
        ("@compute fun f(@binding(0) a: Array<Sampler>) { }", "`Array<T>` holds numbers, records or `Texture2D` handles"),
        ("@ray fun f(@binding(0) a: AccelStruct) {\n  val q: RayQuery = rayQueryBegin(a, Float3(0.0), Float3(1.0), 0.0, 1.0, 1u32)\n"
         "  var r = q\n}", "RayQuery must be an immutable local"),
        ("export fun host(a: Array<U32>): U32 = 1u32", "without a length is a shader buffer type"),
        ("export fun host(@constant a: &mut Array<U32, 4>) { }", "`@constant` marks a read-only `&` buffer parameter"),
    ]
    for body, expect in cases:
        src.write_text(head + body + "\n")
        rejection(["check", src], expect)
    src.write_text("@fragment fun f(@builtin(position) p: Float4): F32 {\n  var i = 0u32\n  var d = 0.0\n"
                   "  while (i < 2u32) {\n    d = dpdx(p.x)\n    i = i +% 1u32\n  }\n  d\n}\n")
    rejection(["check", src], "`dpdx` requires uniform control flow")
    src.write_text("export fun f(@constant a: &Array<U32, 4>, b: &mut Slice<U32>) {\n"
                   "  par(gpu) for (i, x in b.chunksExact(1)) { x[0] = 1u32 }\n}\n")
    rejection(["metal", src, "--msl", "-o", out / "unused.metal"],
              "`@constant` parameter `a` of `f` is not a buffer captured by a `par(gpu) for` in `f`")
    target = out / "unsupported.wgsl"
    rejection(["wgsl", FEATURES, "-o", target], "WebGPU WGSL does not support hardware ray queries")
    src.write_text("@compute fun f(@binding(0) a: &Array<U32>, @binding(1) b: &mut Array<U32, 4>) {\n  b[0u32] = a[3u32]\n}\n")
    rejection(["wgsl", src, "-o", target], "does not support `Array<T>` bindings or bindless texture tables")
    assert not target.exists()


def run_metal(out):
    """Execute the runtime fixture on the Metal device through the manifest alone."""
    msl = out / "runtime.metal"
    manifest = out / "runtime.json"
    run(CLEVER, "metal", "--msl", RUNTIME, "-o", msl, "--emit-reflection", manifest)
    exe = out / "cfx3_metal_run"
    run(SWIFTC, "-O", HARNESS, "-o", exe)
    r = subprocess.run([exe, msl, manifest], capture_output=True, text=True)
    if r.returncode == 2:
        print(f"Metal hardware run skipped: {r.stderr.strip()}")
        return False
    assert r.returncode == 0, r.stdout + r.stderr
    print(r.stdout.strip())
    return True


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--require-tools", action="store_true", help="require spirv-val, Metal and a Metal RT device")
    strict = parser.parse_args().require_tools
    if strict and not (SPIRV_VAL and METAL and SWIFTC):
        parser.error("--require-tools needs spirv-val, the Metal compiler and swiftc")
    (ROOT / "out").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="cfx3-", dir=ROOT / "out") as d:
        out = Path(d)
        abi = check_spirv(out)
        compile_binary(RUNTIME, out, ray=True)
        check_metal(out, abi)
        check_manifest(abi)
        check_constant(out)
        check_capture(out)
        sibling_queries(out)
        diagnostics(out)
        ran = bool(SWIFTC and METAL and os.environ.get("CFX3_SKIP_DEVICE") != "1") and run_metal(out)
        if strict and not ran:
            raise SystemExit("--require-tools: no Metal ray-tracing device run")
    print(f"CleverFX v3 compiler features passed. spirv-val={bool(SPIRV_VAL)}, Naga={bool(NAGA)}, "
          f"Metal={bool(METAL)}, device run={ran}")


if __name__ == "__main__":
    main()
