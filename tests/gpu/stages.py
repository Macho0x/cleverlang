#!/usr/bin/env python3
"""Exercise the shader profile through the public CLI, including target ABI checks."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CLEVER = ROOT / ".lake/build/bin/clever"
NAGA = os.environ.get("NAGA") or shutil.which("naga")
TINT = shutil.which("tint")
METAL = shutil.which("xcrun") and subprocess.run(
    ["xcrun", "-sdk", "macosx", "-f", "metal"], capture_output=True
).returncode == 0


def run(*args):
    result = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    assert result.returncode == 0, f"{args}\n{result.stdout}{result.stderr}"
    return result.stdout


def compile_shader(source, out, target):
    shader = out / f"{source.stem}.{target}"
    manifest = shader.with_suffix(f".{target}.json")
    cmd = ["metal", "--msl"] if target == "metal" else ["wgsl"]
    run(CLEVER, *cmd, source, "-o", shader, "--emit-reflection", manifest)
    abi = json.loads(manifest.read_text())
    text = shader.read_text()
    for ep in abi["entryPoints"]:
        assert ep["name"] + "(" in text, ep
    if target == "metal" and METAL:
        # Compile independent layout assertions with the actual Metal ABI.
        assertions = []
        for record in abi["structs"]:
            ty = record["type"]
            assertions.extend([
                f'static_assert(sizeof({ty}) == {record["size"]}, "size");',
                f'static_assert(alignof({ty}) == {record["alignment"]}, "alignment");',
            ])
            for field in record["fields"]:
                assertions.append(
                    f'static_assert(__builtin_offsetof({ty}, {field["emittedName"]}) == '
                    f'{field["offset"]}, "offset");'
                )
        checked = shader.with_suffix(".layout.metal")
        checked.write_text(text + "\n" + "\n".join(assertions))
        run("xcrun", "-sdk", "macosx", "metal", "-Werror",
            f"-fmodules-cache-path={out / 'modules'}", "-c", checked, "-o", shader.with_suffix(".air"))
    if target == "wgsl":
        if "subgroups" in abi.get("requiredFeatures", []) and TINT:
            run(TINT, "--format", "wgsl", shader)
        elif NAGA and "subgroups" in abi.get("requiredFeatures", []):
            # Some Naga versions implement subgroupShuffle but reject the standard enable
            # directive. Report that distinction and validate the body in their dialect.
            r = subprocess.run([NAGA, shader], capture_output=True, text=True)
            if r.returncode and "subgroups` enable-extension is not yet supported" in r.stderr + r.stdout:
                assert text.startswith("enable subgroups;\n")
                compat = shader.with_suffix(".naga.wgsl")
                compat.write_text(text.removeprefix("enable subgroups;\n"))
                run(NAGA, compat)
                print("Naga validated the subgroup body; this version cannot validate the enable directive")
            else:
                assert r.returncode == 0, r.stderr + r.stdout
        elif NAGA:
            run(NAGA, shader)
        elif TINT:
            run(TINT, "--format", "wgsl", shader)
    return text, abi


def showcase(out):
    src = ROOT / "tests/gpu/storeylab_facade_glass.clvr"
    run(CLEVER, "check", src)
    wgsl, wg = compile_shader(src, out, "wgsl")
    msl, mt = compile_shader(src, out, "metal")
    assert mt["target"] == "msl" and wg["target"] == "wgsl" and wg["bindGroup"] == 0
    assert mt["entryPoints"] == wg["entryPoints"] and mt["structs"] == wg["structs"]
    entries = {ep["sourceName"]: ep for ep in wg["entryPoints"]}
    assert {name: ep["stage"] for name, ep in entries.items()} == {
        "facadeVertex": "vertex", "facadeGlass": "fragment", "reduceLuminance": "compute",
    }
    scene = next(r for r in wg["structs"] if r["name"] == "Scene")
    assert [f["offset"] for f in scene["fields"]] == [0, 16, 24, 32]
    assert (scene["size"], scene["alignment"]) == (48, 16)
    frag = entries["facadeGlass"]
    assert [(b["binding"], b["kind"]) for b in frag["bindings"]] == [
        (0, "buffer"), (1, "texture"), (2, "sampler"), (3, "texture"),
    ]
    assert frag["bindings"][0]["minBindingSize"] == 48
    compute = entries["reduceLuminance"]
    assert compute["workgroupSize"] == [64, 1, 1] and compute["workgroupStorageBytes"] == 256
    assert [(b["binding"], b["access"], b["minBindingSize"]) for b in compute["bindings"]] == [
        (0, "read", 4096), (1, "read_write", 64),
    ]
    for needle in ("@vertex", "@fragment", "@builtin(vertex_index)", "@builtin(instance_index)",
                   "textureSample(", "textureSampleLevel(", "textureLoad(", "fwidth(",
                   "var<workgroup>", "workgroupBarrier();"):
        assert needle in wgsl, needle
    for needle in ("[[stage_in]]", "[[position]]", "[[vertex_id]]", "[[instance_id]]",
                   "[[texture(1)]]", "[[sampler(2)]]", "threadgroup_barrier("):
        assert needle in msl, needle


def intrinsics(out):
    src = ROOT / "tests/gpu/intrinsics.clvr"
    wgsl, abi = compile_shader(src, out, "wgsl")
    msl, _ = compile_shader(src, out, "metal")
    assert "enable subgroups;" in wgsl and "subgroupShuffle(" in wgsl and "simd_shuffle(" in msl
    assert "dpdx(" in wgsl and "dfdx(" in msl and "dpdy(" in wgsl and "dfdy(" in msl
    assert "@interpolate(flat)" in wgsl and abi["requiredFeatures"] == ["subgroups"]
    assert next(e for e in abi["entryPoints"] if e["stage"] == "compute")["workgroupSize"] == [8, 4, 1]


def diagnostics(out):
    bad = [
        ("@fragment fun bad(): Float4 = Float4(workgroupBarrier())", "constructor"),
        ("@gpu fun deriv(x: F32): F32 = fwidth(x)\n@compute fun bad() { val x = deriv(1.0) }", "fragment"),
        ("@compute fun bad(@binding(0) t: Texture2DF32, @binding(0) s: Sampler) {}", "duplicate @binding"),
        ("@compute fun bad(@binding(2) t: Texture2DF32, @binding(3) s: Sampler) { val c = texSample(t,s,Float2(0.0)) }", "fragment"),
        ("@fragment fun bad(@builtin(vertex_index) n: U32): Float4 = Float4(F32(n))", "builtin"),
        ("data V(@location(0) val uv: Float2)\n@vertex fun bad(): V = V(Float2(1.0))", "position"),
        ("data V(@location(0) val x: F32, @location(0) val y: F32)\n@fragment fun bad(v: V): F32 = v.x", "duplicate stage I/O"),
        ("@fragment fun bad(): F32 {\n@shared var a: Array<F32, 2>\n0.0 }", "compute"),
        ("@gpu fun sync() { workgroupBarrier() }\n@compute fun bad(@builtin(local_invocation_index) n: U32) { if (n == 0u32) { sync() } }", "uniform control flow"),
        ("@compute fun bad(@binding(0) a: &Array<U32, 2>) { a[0u32] = 1u32 }", "immutable"),
        ("@compute fun bad(@binding(0) a: &mut Array<U32, 2>) { a[2u32] = 1u32 }", "out of bounds"),
        ("@gpu fun a(): F32 = b()\n@gpu fun b(): F32 = a()", "recursive"),
        ("@workgroup_size(512) @compute fun bad() {}", "workgroup"),
        ("@compute fun bad() {\n@shared var a: Array<Float4, 1025>\n}", "16 KiB"),
        ("@fragment fun bad(): F32 = 9.9e999f32", "finite F32"),
    ]
    for index, (source, expected) in enumerate(bad):
        path = out / f"bad{index}.clvr"
        path.write_text(source + "\n")
        result = subprocess.run([CLEVER, "check", path], capture_output=True, text=True)
        assert result.returncode == 1 and expected in result.stderr, (source, result.stderr)
    print(f"{len(bad)} shader diagnostics passed")


def mixed_module(out):
    src = out / "mixed.clvr"
    src.write_text("@fragment fun color(): Float4 = Float4(1.0)\n"
                   "kernel fun copyScalar(out: &mut U32, x: U32) { out = x }\n"
                   "export fun cpu(x: U32): U32 = x +% 1u32\n")
    assert run(CLEVER, "run", src, "cpu", "4").strip() == "5"
    _, abi = compile_shader(src, out, "wgsl")
    assert [e["stage"] for e in abi["entryPoints"]] == ["fragment", "compute"]
    params = next(b for b in abi["entryPoints"][1]["bindings"] if b["kind"] == "uniform")
    assert [f["offset"] for f in params["fields"]] == [0, 4]


def package_scope(out):
    lib, app = out / "samples", out / "scene"
    lib.mkdir()
    app.mkdir()
    (lib / "clever.toml").write_text('[package]\nname = "samples"\n')
    (lib / "value.clvr").write_text("package samples\nconst VALUE: U32 = 99u32\n")
    (app / "clever.toml").write_text('[package]\nname = "scene"\n[deps]\nsamples = { path = "../samples" }\n')
    src = app / "main.clvr"
    src.write_text("""package scene
import samples.{VALUE as tile}
@compute fun fill(@builtin(local_invocation_index) lane: U32, @binding(0) out: &mut Array<U32, 64>) {
  @shared var tile: Array<U32, 64>
  tile[lane] = lane
  workgroupBarrier()
  out[lane] = tile[lane]
}
""")
    _, abi = compile_shader(src, out, "wgsl")
    assert abi["entryPoints"][0]["workgroupStorageBytes"] == 256


if __name__ == "__main__":
    (ROOT / "out").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="stages-", dir=ROOT / "out") as tmp:
        dest = Path(tmp)
        showcase(dest)
        intrinsics(dest)
        mixed_module(dest)
        package_scope(dest)
        diagnostics(dest)
    print("Shader interfaces and reflection passed. Metal compiler:", bool(METAL),
          "WGSL validator:", NAGA or TINT or "unavailable")
