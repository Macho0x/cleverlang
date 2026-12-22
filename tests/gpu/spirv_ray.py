#!/usr/bin/env python3
"""Verify native Vulkan modules and the hardware ray-query interface through the CLI."""
import argparse
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from stages import CLEVER, METAL, ROOT, compile_shader, run

HERE = Path(__file__).resolve().parent
SPIRV_VAL = os.environ.get("SPIRV_VAL") or shutil.which("spirv-val")
NAGA = os.environ.get("NAGA_SPV") or shutil.which("naga")


def instructions(binary):
    data = binary.read_bytes()
    words = struct.unpack(f"<{len(data) // 4}I", data)
    assert words[:2] == (0x07230203, 0x00010500) and words[3] > 1 and words[4] == 0
    i = 5
    while i < len(words):
        size, opcode = divmod(words[i], 1 << 16)
        assert size and i + size <= len(words)
        yield opcode, words[i + 1:i + size]
        i += size


def literal(words):
    data = struct.pack(f"<{len(words)}I", *words)
    end = data.index(0)
    return data[:end].decode(), (end + 4) // 4


def check_interface(ops, abi):
    names = {args[0]: literal(args[1:])[0] for op, args in ops if op == 5}
    decorations = {(args[0], args[1]): args[2:] for op, args in ops if op == 71}
    offsets = {(args[0], args[1]): args[3] for op, args in ops if op == 72 and args[2] == 35}
    for record in abi["structs"]:
        all_ids = [i for i, name in names.items() if name == record["type"]]
        assert all_ids, f"missing SPIR-V struct for {record['type']}"
        laid_out = [i for i in all_ids if (i, 0) in offsets]
        for rid in laid_out:
            assert [offsets[rid, i] for i in range(len(record["fields"]))] == [f["offset"] for f in record["fields"]]

    stages = {"vertex": 0, "fragment": 4, "compute": 5}
    entries = {e["name"]: e for e in abi["entryPoints"]}
    pointers = {a[0]: a[2] for op, a in ops if op == 32}
    structs = {a[0]: a[1:] for op, a in ops if op == 30}
    variables = {a[1]: a[0] for op, a in ops if op == 59}
    arrays = {a[0]: a[2] for op, a in ops if op == 28}
    runtime = {a[0]: a[1] for op, a in ops if op == 29}
    images = {a[0] for op, a in ops if op == 25}
    storage = {a[0]: a[1] for op, a in ops if op == 32}
    constants = {a[1]: a[2] for op, a in ops if op == 43}
    sizes = {a[0]: list(a[2:]) for op, a in ops if op == 16 and a[1] == 17}
    for op, args in ops:
        if op != 15:
            continue
        model, entry_id = args[:2]
        name, length = literal(args[2:])
        entry = entries.pop(name)
        assert stages[entry["stage"]] == model and entry["workgroupSize"] == sizes.get(entry_id)
        resources = {decorations[i, 33][0]: i for i in args[2 + length:] if (i, 33) in decorations}
        assert set(resources) == {b["binding"] for b in entry["bindings"]}
        for b in entry["bindings"]:
            var = resources[b["binding"]]
            assert decorations[var, 34] == (0,) and names[var] == b["name"]
            if b["kind"] == "buffer":
                wrapper = pointers[variables[var]]
                assert (wrapper, 2) in decorations and offsets[wrapper, 0] == 0
                assert ((var, 24) in decorations) == (b["access"] == "read")
                if "arrayStride" in b:
                    array, = structs[wrapper]
                    stride, = decorations[array, 6]
                    assert stride == b["arrayStride"]
                    if b.get("runtimeSized"):
                        assert array in runtime and b["minBindingSize"] == stride * len(b.get("lengthsOf", [0]))
                    else:
                        assert stride * constants[arrays[array]] == b["minBindingSize"]
            if b["kind"] == "texture_array":
                # A runtime descriptor array of sampled images, without an ArrayStride.
                array = pointers[variables[var]]
                assert storage[variables[var]] == 0 and runtime[array] in images and (array, 6) not in decorations
    assert not entries


def compile_binary(source, out, ray=False):
    spv = out / (source.stem + ".spv")
    manifest = spv.with_suffix(".json")
    run(CLEVER, "spirv", source, "-o", spv, "--emit-reflection", manifest)
    if SPIRV_VAL:
        run(SPIRV_VAL, "--target-env", "vulkan1.3", spv)
    # Naga's SPIR-V reader currently lacks the KHR ray-query instructions.
    if NAGA and not ray:
        run(NAGA, spv)
    ops, abi = list(instructions(spv)), json.loads(manifest.read_text())
    assert abi["target"] == "spirv" and abi["spirvVersion"] == "1.5" and abi["descriptorSet"] == 0
    assert ((17, (4472,)) in ops) == ray
    check_interface(ops, abi)
    return spv, ops, abi


def rejection(args, expected):
    r = subprocess.run([CLEVER, *args], text=True, capture_output=True, cwd=ROOT)
    assert r.returncode and expected in r.stderr, (r.returncode, r.stderr)


def check_ray(source, out):
    spv, ops, abi = compile_binary(source, out, ray=True)
    assert {4472, 4473, 4477, 4479, 5341, 6018, 6020, 6023, 6024} <= {op for op, _ in ops}
    assert [literal(args)[0] for op, args in ops if op == 10] == ["SPV_KHR_ray_query"]
    assert set(abi["requiredExtensions"]) == {
        "VK_KHR_ray_query", "VK_KHR_acceleration_structure", "VK_KHR_deferred_host_operations",
    }
    assert set(abi["requiredFeatures"]) == {"accelerationStructure", "rayQuery"}
    msl, metal_abi = compile_shader(source, out, "metal")
    assert metal_abi["requiresRaytracing"]
    assert abi["entryPoints"] == metal_abi["entryPoints"] and abi["structs"] == metal_abi["structs"]
    assert "intersector<triangle_data, instancing>" in msl and "instance_acceleration_structure" in msl
    target = out / "unsupported.wgsl"
    rejection(["wgsl", source, "-o", target], "WebGPU WGSL does not support hardware ray queries")
    assert not target.exists()
    copy = out / "repeat.spv"
    run(CLEVER, "spirv", source, "-o", copy)
    assert copy.read_bytes() == spv.read_bytes()


def query_scope(out):
    src = out / "scope.clvr"
    src.write_text("""@gpu fun rayQueryCommittedHelper(): U32 = 1u32
@gpu fun shadow(scene: AccelStruct): Bool {
  rayQueryTrace(scene, Float3(0.0), 0.0, Float3(1.0), 1.0)
  rayQueryCommittedHit()
}
@ray fun probe(@binding(2) scene: AccelStruct, @binding(3) buf: &mut Array<U32, 2>) {
  val a = rayQueryTrace(scene, Float3(0.0), 0.0, Float3(1.0), 1.0)
  rayQueryTrace(scene, Float3(0.5), 0.0, Float3(1.0), 1.0)
  if (rayQueryCommittedHit(a) && rayQueryCommittedHit()) { buf[0u32] = 1u32 }
  if (shadow(scene)) { buf[1u32] = rayQueryCommittedHelper() }
}
@ray @fragment fun light(@binding(0) scene: AccelStruct): F32 {
  var intensity = 1.0
  if (shadow(scene)) { intensity = 0.0 }
  intensity
}
""")
    _, ops, _ = compile_binary(src, out, ray=True)
    assert sum(op == 4473 for op, _ in ops) == 3
    compile_shader(src, out, "metal")
    rejection(["spirv", src], "requires -o")
    rejection(["spirv", src, "-o", out / "same", "--emit-reflection", out / "same"], "distinct")
    trace = "rayQueryTrace(a, Float3(0.0), 0.0, Float3(1.0), 1.0)"
    bad = [
        ("val hit = rayQueryCommittedHit()", "no preceding ray query"),
        (f"if (true) {{ {trace} }}\nval x = rayQueryCommittedT()", "no preceding ray query"),
        (f"var q = {trace}", "immutable local"),
        (f"val q = {trace}\nval copy = q", "immutable local"),
        ("val q = rayQueryTrace(a, 0.0, 0.0, Float3(1.0), 1.0)", "incompatible operands"),
        ("val t = rayQueryCommittedT(1u32)", "incompatible operands"),
    ]
    for body, expect in bad:
        src.write_text("@ray fun bad(@binding(0) a: AccelStruct) {\n" + body + "\n}\n")
        rejection(["check", src], expect)
    src.write_text("export fun cpu(): U32 = 1u32\n")
    rejection(["spirv", src, "-o", out / "empty.spv"], "needs a vertex, fragment or compute entry point")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--require-tools", action="store_true", help="require spirv-val, Naga and Metal")
    strict = parser.parse_args().require_tools
    if strict and not (SPIRV_VAL and NAGA and METAL):
        parser.error("--require-tools needs spirv-val, Naga and the Metal compiler")
    (ROOT / "out").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="spirv-", dir=ROOT / "out") as d:
        out = Path(d)
        _, ops, _ = compile_binary(HERE / "storeylab_facade_glass.clvr", out)
        assert {87, 88, 95, 209, 224, 246, 247} <= {op for op, _ in ops}
        _, ops, _ = compile_binary(HERE / "intrinsics.clvr", out)
        assert {207, 208, 345} <= {op for op, _ in ops}
        check_ray(HERE / "hwrt_shadow_query.clvr", out)
        query_scope(out)
    print(f"Native shader binaries, reflection and query scope passed. spirv-val={bool(SPIRV_VAL)}, "
          f"Naga={bool(NAGA)}, Metal={bool(METAL)}")


if __name__ == "__main__":
    main()
