#!/usr/bin/env python3
"""Shader-stage and kernel-text regressions through the public CLI, on Metal, SPIR-V and WGSL.
With a Metal device and swiftc the compute shaders also run on the GPU; spirv-val and Naga check the
other targets when available (SPIRV_VAL, NAGA)."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CLEVER = Path(os.environ.get("CLEVER", ROOT / ".lake/build/bin/clever"))
SPIRV_VAL = os.environ.get("SPIRV_VAL") or shutil.which("spirv-val")
NAGA = os.environ.get("NAGA") or shutil.which("naga")
SWIFTC = shutil.which("swiftc")
CS = "@compute @workgroup_size(1) fun main(@builtin(global_invocation_id) id: UInt3, "

RUNNER = r"""
import Foundation
import Metal
let a = CommandLine.arguments
guard let device = MTLCreateSystemDefaultDevice() else { exit(2) }
let library = try device.makeLibrary(source: String(contentsOfFile: a[1], encoding: .utf8), options: nil)
let pipeline = try device.makeComputePipelineState(function: library.makeFunction(name: a[2])!)
let commands = device.makeCommandQueue()!.makeCommandBuffer()!
let encoder = commands.makeComputeCommandEncoder()!
encoder.setComputePipelineState(pipeline)
var buffers: [(MTLBuffer, Int)] = []
for (i, s) in a[3...].enumerated() {
  let words = s.split(separator: ",").map { UInt32($0)! }
  let b = device.makeBuffer(bytes: words, length: words.count * 4)!
  buffers.append((b, words.count))
  encoder.setBuffer(b, offset: 0, index: i)
}
let one = MTLSize(width: 1, height: 1, depth: 1)
encoder.dispatchThreadgroups(one, threadsPerThreadgroup: one)
encoder.endEncoding()
commands.commit()
commands.waitUntilCompleted()
if let e = commands.error { print(e); exit(1) }
for (b, n) in buffers {
  let p = b.contents().assumingMemoryBound(to: UInt32.self)
  print((0..<n).map { String(p[$0]) }.joined(separator: ","))
}
"""

F10, F15, F20 = 0x41200000, 0x41700000, 0x41A00000

# name, source, [(buffers in binding order, buffers after)]
RUNS = [
    # the bound of a `for` is evaluated once, before the loop
    ("loop_bound", CS + """@binding(0) d: &mut Array<U32, 4>) {
  var n = 4u32
  var trips = 0u32
  for (i in 0u32 until n) { trips = trips +% 1u32
    if (n < 100u32) { n = n +% 1u32 } }
  d[0u32] = trips
  for (i in 0u32 until d[0u32]) { d[1u32] = d[1u32] +% 1u32
    if (d[0u32] < 50u32) { d[0u32] = d[0u32] +% 1u32 } }
}""", [([[0] * 4], [[8, 4, 0, 0]])]),
    # a compound assignment evaluates its place once
    ("compound", CS + """@binding(0) a: &mut Array<F32, 4>, @binding(1) c: &mut Array<U32, 1>) {
  a[atomicAdd(c[0u32], 1u32) & 3u32] += 5.0
}""", [([[F10, F20, 0, 0], [0]], [[F15, F20, 0, 0], [1]])]),
    # the place comes before the value, on every target
    ("order", CS + """@binding(0) a: &mut Array<U32, 4>, @binding(1) c: &mut Array<U32, 1>) {
  a[atomicAdd(c[0u32], 1u32) & 3u32] = atomicAdd(c[0u32], 1u32) +% 100u32
}""", [([[0] * 4, [0]], [[101, 0, 0, 0], [2]])]),
    # an unsized buffer clamps to its last element, and an empty one is not touched (counts last)
    ("empty", CS + """@binding(0) i: &Array<U32, 1>, @binding(1) d: &mut Array<U32>, @binding(2) r: &mut Array<U32, 1>) {
  r[0u32] = d[i[0u32]] +% 1u32
  d[i[0u32]] = 9u32
}""", [([[5], [1, 2, 3, 4, 5, 6, 7, 8], [0], [2] * 4], [[5], [1, 9, 3, 4, 5, 6, 7, 8], [3], [2] * 4]),
       ([[5], [1, 2, 3, 4, 5, 6, 7, 8], [0], [0] * 4], [[5], [1, 2, 3, 4, 5, 6, 7, 8], [1], [0] * 4])]),
    # float to integer saturates; NaN is 0
    ("convert", CS + """@binding(0) x: &Array<F32, 4>, @binding(1) d: &mut Array<U32, 8>) {
  for (i in 0u32 until 4u32) { d[i] = U32(x[i])
    d[i +% 4u32] = U32(I32(x[i])) }
}""", [([[0xBFC00000, 0x7FC00000, 0x7F800000, 0xFF800000], [7] * 8],
        [[0xBFC00000, 0x7FC00000, 0x7F800000, 0xFF800000],
         [0, 0, 2**32 - 1, 0, 2**32 - 1, 0, 2**31 - 1, 2**31]])]),
]

STAGES = """data V(@builtin(position) val p: Float4)
@vertex fun vs(@builtin(vertex_index) i: U32, @binding(0) pts: &Array<Float4>, @binding(3) o: &mut Array<U32, 4>): V {
  o[0u32] = i
  V(pts[i])
}
@fragment fun fs(v: V, @binding(0) k: &Array<F32, 4>, @binding(1) tex: Texture2DF32, @binding(2) smp: Sampler): Float4 {
  texSample(tex, smp, v.p.xy)
}
"""
# a record laid out in a storage buffer and plain in Function memory, plus a @shared array in Workgroup memory
SHARED = """@gpu data P(val a: Float3, val b: F32)
@compute @workgroup_size(4) fun main(@builtin(local_invocation_index) l: U32, @binding(0) d: &mut Array<P, 4>) {
  @shared var s: Array<Float4, 4>
  var p: P = d[l]
  s[l] = Float4(p.a.x, p.a.y, p.a.z, p.b)
  workgroupBarrier()
  val q = s[3u32 -% l]
  d[l] = P(Float3(q.x, q.y, q.z), q.w)
}
"""
LOCATION = """data V(@builtin(position) val p: Float4)
data O(@location(8) val c: Float4)
@fragment fun fs(v: V): O { O(v.p) }
"""
# constant expressions that WGSL rejects when it can evaluate them, and names it reserves
WGSL = """kernel fun varying(o: &mut U32, x: U32) { o = (0xffffffffu32 << 4) +% x }
kernel fun k0_b0(o: &mut U32) { o = 1u32 }
kernel fun clv_f32_add(o: &mut F32, x: F32) { o = x + 1.0f32 }
"""
CONSTANT = CS + "@binding(0) d: &mut Array<F32, 1>) {\n  d[0u32] = 1.0 / 0.0\n}\n"


def run(*args, ok=True):
    r = subprocess.run([str(a) for a in args], cwd=ROOT, capture_output=True, text=True)
    if ok:
        assert r.returncode == 0, f"{args}\n{r.stdout}{r.stderr}"
        return r.stdout
    assert r.returncode != 0, f"accepted: {args}"
    return r.stdout + r.stderr


def spirv(out, name, text):
    src, spv, abi = out / f"{name}.clvr", out / f"{name}.spv", out / f"{name}.json"
    src.write_text(text)
    run(CLEVER, "spirv", src, "-o", spv, "--emit-reflection", abi)
    if SPIRV_VAL:
        run(SPIRV_VAL, "--target-env", "vulkan1.3", spv)
    return json.loads(abi.read_text())


def main():
    failures = []

    def test(name, body):
        try:
            body()
            print(f"ok   {name}")
        except AssertionError as e:
            failures.append(name)
            print(f"FAIL {name}: {e}")

    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        runner = None
        if SWIFTC and sys.platform == "darwin":
            (out / "run.swift").write_text(RUNNER)
            run(SWIFTC, "-O", out / "run.swift", "-o", out / "run")
            runner = out / "run"

        def execute(name, text, cases):
            spirv(out, name, text)
            msl, abi = out / f"{name}.metal", out / f"{name}.mjson"
            run(CLEVER, "metal", "--msl", out / f"{name}.clvr", "-o", msl, "--emit-reflection", abi)
            if not runner:
                return
            shaders = [(msl, json.loads(abi.read_text())["entryPoints"][0]["name"])]
            # The SPIR-V binary runs through Naga's MSL, which numbers buffers in binding order. It
            # takes the length of an unsized buffer from a buffer of its own: `empty` is left out.
            if NAGA and name != "empty":
                converted = out / f"{name}.spv.metal"
                run(NAGA, out / f"{name}.spv", converted)
                shaders.append((converted, re.search(r"kernel void (\w+)", converted.read_text())[1]))
            for before, after in cases:
                for path, entry in shaders:
                    got = run(runner, path, entry, *[",".join(map(str, b)) for b in before]).split()
                    assert got == [",".join(map(str, b)) for b in after], f"{path.name} {before}: want {after}, got {got}"

        for name, text, cases in RUNS:
            test(name, lambda: execute(name, text, cases))

        def stages():
            abi = spirv(out, "stages", STAGES)
            assert "vertexPipelineStoresAndAtomics" in abi["requiredFeatures"], abi["requiredFeatures"]
            [vs] = [e for e in abi["entryPoints"] if e["sourceName"] == "vs"]
            [lengths] = [b for b in vs["bindings"] if b["name"] == "cs_lengths"]
            assert lengths["binding"] == 4, lengths

        def location():
            (out / "loc.clvr").write_text(LOCATION)
            for target in (["spirv"], ["wgsl"], ["metal", "--msl"]):
                assert "0..7" in run(CLEVER, *target, out / "loc.clvr", "-o", out / "loc.out", ok=False)

        def wgsl(name, text, *flags):
            (out / f"{name}.clvr").write_text(text)
            run(CLEVER, "wgsl", *flags, out / f"{name}.clvr", "-o", out / f"{name}.wgsl")
            if NAGA:
                run(NAGA, out / f"{name}.wgsl")

        test("stages", stages)
        test("shared_record", lambda: spirv(out, "shared", SHARED))
        test("fragment_location", location)
        test("wgsl_names", lambda: wgsl("names", WGSL))
        test("wgsl_shift", lambda: wgsl("shift", WGSL, "--no-opt"))
        test("wgsl_constant", lambda: wgsl("constant", CONSTANT))
    print(f"{len(failures)} failures. Metal={bool(runner)}, spirv-val={bool(SPIRV_VAL)}, Naga={bool(NAGA)}")
    sys.exit(bool(failures))


if __name__ == "__main__":
    main()
