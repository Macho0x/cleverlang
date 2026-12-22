#!/usr/bin/env python3
"""Check vector primitives against integer arithmetic, including every indexed lane."""
import ctypes
import json
import os
from pathlib import Path
import platform
import random
import re
import shlex
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "sec"))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_tbl16 import arm_scan, body_of
from clvsig import signatures

OUT = Path("out/vec")
CLEVER = os.environ.get("CLEVER", ".lake/build/bin/clever")
CC = os.environ.get("CC", "clang")
CFLAGS = shlex.split(os.environ.get("CFLAGS", ""))
ARM = platform.machine() in ("arm64", "aarch64")


def run(*args, **env):
    result = subprocess.run(args, capture_output=True, text=True, env={**os.environ, **env})
    if result.returncode:
        sys.exit(f"{' '.join(map(str, args))}\n{result.stdout}{result.stderr}")
    return result.stdout


def signed(x, bits):
    return x - (1 << bits) if x >> (bits - 1) else x


def encode(xs, bits):
    return b"".join((x % (1 << bits)).to_bytes(bits // 8, "little") for x in xs)


def mul_cases(bits, lanes, rng):
    top = 1 << (bits - 1)
    edge = [top, 1, top - 1, 2 * top - 1, 0, top + 1, top // 2, top + top // 2]
    edge *= max(1, lanes // len(edge))
    mixed = [edge[i:i + lanes] for i in range(0, len(edge), lanes)]
    yield [mixed[0], [top] * lanes, [top] * lanes]
    yield [[2 * top - 1] * lanes, mixed[-1], mixed[0]]
    yield [[0] * lanes, [1, 2 * top - 1] * (lanes // 2), [top // 2] * lanes]
    for _ in range(6):
        yield [[rng.getrandbits(bits) for _ in range(lanes)] for _ in range(3)]


def arithmetic_source(name, bits, expr, acc_bits=None, high_half=False, width=128):
    vec = f"Vec<U{bits}, {width // bits}>"
    size = width // 8
    out_size = 2 * size if high_half else size
    source = f"""@noabort(strict)
export fun {name}(out: &mut Array<Secret<U8>, {out_size}>, inp: &Array<Secret<U8>, {3 * size}>) {{
  val a = {vec}.loadLe(inp, {size})
  val b = {vec}.loadLe(inp, {2 * size})
"""
    if acc_bits:
        source += f"  val acc = Vec<U{acc_bits}, {width // acc_bits}>.loadLe(inp, 0)\n"
    source += f"  ({expr}).storeLe(out, 0)\n"
    if high_half:
        # Keep both halves live so Clang uses a full register load and the high-half instruction.
        source += f"  mulWideSLo(a, b).storeLe(out, {size})\n"
    return source + "}"


def multiply_functions(bits, width=128):
    lanes = width // bits
    for op, mnemonic, indexed in [("mla", "mla", False), ("mls", "mls", False),
                                 ("mulLane", "mul", True), ("mlaLane", "mla", True),
                                 ("mlsLane", "mls", True), ("mulHiDblRoundLane", "sqrdmulh", True)]:
        accumulates = mnemonic in ("mla", "mls")
        for idx in range(lanes) if indexed else [None]:
            name = f"{op}{bits}" + (f"x{lanes}" if width != 128 else "") + (f"_{idx}" if indexed else "")
            args = ["acc", "a", "b"] if accumulates else ["a", "b"]
            if indexed:
                args.append(f"LAST{bits}" if width == 128 and idx == lanes - 1 else str(idx))
            expr = f"{op}({', '.join(args)})"
            yield name, mnemonic, idx, arithmetic_source(name, bits, expr, bits if accumulates else None, width=width)


def result(bits, mnemonic, idx, operands):
    acc, a, b = operands
    if idx is not None:
        b = [b[idx]] * len(a)
    if mnemonic == "sqrdmulh":
        top = 1 << (bits - 1)
        return [min(top - 1, (signed(x, bits) * signed(y, bits) + top // 2) // top)
                for x, y in zip(a, b)]
    prod = [x * y for x, y in zip(a, b)]
    if mnemonic == "mul":
        return prod
    sign = 1 if mnemonic == "mla" else -1
    return [z + sign * p for z, p in zip(acc, prod)]


def widening_tests(bits, rng, width=128):
    half = width // (2 * bits)
    for accumulate, stem, mnemonic in [(False, "mulWideS", "smull"), (True, "mlaWideS", "smlal")]:
        for hi, suffix in [(False, "Lo"), (True, "Hi")]:
            name = f"{stem}{suffix}{bits}" + (f"x{2 * half}" if width != 128 else "")
            args = "acc, a, b" if accumulate else "a, b"
            expr = f"{stem}{suffix}({args})"
            source = arithmetic_source(name, bits, expr, 2 * bits if accumulate else None, high_half=hi, width=width)
            function = (name, mnemonic + ("2" if hi else ""), None, source)
            cases = []
            start = half if hi else 0
            for i, (_, a, b) in enumerate(mul_cases(bits, 2 * half, rng)):
                acc = [(1 << (2 * bits)) - 1] * half if i < 3 else [rng.getrandbits(2 * bits) for _ in range(half)]
                data = encode(acc, 2 * bits) + encode(a, bits) + encode(b, bits)
                result = [signed(a[start + j], bits) * signed(b[start + j], bits) + (acc[j] if accumulate else 0)
                          for j in range(half)]
                want = encode(result, 2 * bits)
                if hi:
                    want += encode([signed(a[j], bits) * signed(b[j], bits) for j in range(half)], 2 * bits)
                cases.append((name, data, want))
            yield function, cases


def compression_test(bits, rng):
    lanes = 128 // bits
    name = f"pack{bits}"
    source = f"""@noabort(strict)
export fun {name}(out: &mut Array<Secret<U8>, 32>, inp: &Array<Secret<U8>, 48>) {{
  val v = Vec<U{bits}, {lanes}>.loadLe(inp, 0)
  val keep = Vec<U64, 2>.loadLe(inp, 16).lane(0)
  val (packed, count) = compressU{bits}(v, keep)
  packed.storeLe(out, 0)
  Vec<U64, 2>(count, 0).storeLe(out, 16)
}}"""
    cases = []
    for keep in range(1 << lanes):
        v = [rng.getrandbits(bits) for _ in range(lanes)]
        packed = [x for i, x in enumerate(v) if keep >> i & 1]
        want = encode(packed + [0] * (lanes - len(packed)), bits) + encode([len(packed), 0], 64)
        data = encode(v, bits) + encode([keep | (rng.getrandbits(64 - lanes) << lanes), 0, 0, 0], 64)
        cases.append((name, data, want))
    return (name, "tbl", None, source), cases


def clvr_bytes(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def check_models(src, cases):
    calls = OUT / "calls.txt"
    inp = [f"{name} {clvr_bytes(bytes(len(want)))} {clvr_bytes(data)}" for name, data, want in cases]
    calls.write_text("\n".join(inp) + "\n")
    expect = [f"out = {list(want)}" for _, _, want in cases]
    ref = run(CLEVER, "run", src, "--interp=spec", "--calls", calls)
    assert re.findall(r"^out = .*", ref, re.M) == expect, "reference evaluator"
    model = OUT / "VecModel.lean"
    run(CLEVER, "lean", src, "-o", model, "--calls", calls)
    got = run("lake", "env", "lean", model)
    assert re.findall(r"^out = .*", got, re.M) == expect, "Lean model"


def check_wasm(src, cases):
    if not shutil.which("node"):
        print("vector Wasm: skipped (node unavailable)")
        return
    sigs = signatures(src.read_text())
    calls = [[name, [clvr_bytes(bytes(len(want))), clvr_bytes(data)]] for name, data, want in cases]
    expect = [f"R () ; out = {list(want)}" for _, _, want in cases]
    for simd in ("1", "0"):
        wasm = OUT / f"vec-{simd}.wasm"
        run(CLEVER, "wasm", "--direct", src, "--require-noabort", "-o", wasm, CLEVER_WASM_DIRECT_SIMD=simd)
        spec = OUT / "wasm.json"
        spec.write_text(json.dumps({"wasm": str(wasm), "sigs": {k: v.json() for k, v in sigs.items()}, "calls": calls}))
        got = run("node", "tools/wasm_run.mjs", spec).splitlines()
        assert got == expect, next(((call, w, g) for call, w, g in zip(calls, expect, got) if w != g), len(got))
    print(f"vector Wasm: {len(cases)} cases each with direct SIMD enabled and disabled")


def check_native(src, functions, cases):
    c = OUT / "multiply.c"
    # Keep erasure and its wrapper out of the straight-line assembly scan.
    run(CLEVER, "c", src, "--require-noabort", "--no-zeroize-secrets", "-o", c)
    for label, flags in native_builds():
        shared = OUT / f"multiply-{label}.so"
        run(CC, "-O3", "-shared", "-fPIC", *CFLAGS, *flags, c, "-o", shared)
        lib = ctypes.CDLL(str(shared))
        for name, _, _, _ in functions:
            fn = getattr(lib, name)
            fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
            fn.restype = None
        for name, data, want in cases:
            out = ctypes.create_string_buffer(len(want))
            getattr(lib, name)(out, data)
            assert out.raw == want, (label, name, data.hex(), out.raw.hex(), want.hex())
        print(f"vector {label} C: {len(cases)} cases agree", flush=True)
        if ARM:
            asm = OUT / f"multiply-{label}.s"
            run(CC, "-O3", "-S", *CFLAGS, *flags, c, "-o", asm)
            code = asm.read_text()
            for name, mnemonic, idx, _ in functions:
                if not mnemonic:
                    continue
                body = body_of(code, name)
                assert body and not arm_scan(body, 2), (label, name, body)
                if label == "default":
                    matches = [line for line in body if line.split()[0].split(".")[0] == mnemonic]
                    count = {"pack16": 3, "pack32": 2}.get(name, 1)
                    assert len(matches) == count, (name, body)
                    if idx is not None:
                        has_ld1r = idx == 0 and any(line.split()[0].startswith("ld1r") for line in body)
                        assert matches[0].endswith(f"[{idx}]") or has_ld1r, (name, matches, body)


def native_builds():
    yield "default", []
    yield "portable", ["-DCLEVER_NO_HW"]
    if platform.machine() == "x86_64":
        macros = run(CC, *CFLAGS, "-dM", "-E", "-x", "c", os.devnull)
        if "#define __AVX512F__ " in macros:
            yield "avx2", ["-march=x86-64-v3"]


def wide_compaction(bits, width, rng):
    n, size = width // bits, width // 8
    name = f"compress{bits}x{n}"
    op = "compressLanes" if bits == 8 else f"compressU{bits}"
    label = "U8" if bits == 8 else "Secret<U8>"
    source = f"""@noabort(strict)
export fun {name}(out: &mut Array<{label}, {size + 16}>, inp: &Array<{label}, {size + 16}>) {{
  val v = Vec<U{bits}, {n}>.loadLe(inp, 0)
  val keep = Vec<U64, 2>.loadLe(inp, {size}).lane(0)
  val (packed, count) = {op}(v, keep)
  packed.storeLe(out, 0)
  Vec<U64, 2>(count, 0).storeLe(out, {size})
}}"""
    masks = {0, (1 << n) - 1, *[1 << i for i in range(n)],
             *[((1 << n) - 1) ^ (1 << i) for i in range(n)],
             *[rng.getrandbits(n) for _ in range(64)]}
    cases = []
    for keep in sorted(masks):
        v = [rng.getrandbits(bits) for _ in range(n)]
        packed = [x for i, x in enumerate(v) if keep >> i & 1]
        count = len(packed)
        data = encode(v, bits) + encode([keep | rng.getrandbits(64 - n) << n, 0], 64)
        want = encode(packed + [0] * (n - count), bits) + encode([count, 0], 64)
        cases.append((name, data, want))
    return (name, "", None, source), cases


def wide_sha3(width, rng):
    n, size = width // 64, width // 8
    vec = f"Vec<U64, {n}>"
    name = f"sha3x{n}"
    source = f"""@noabort(strict)
export fun {name}(out: &mut Array<Secret<U8>, {6 * size}>, inp: &Array<Secret<U8>, {3 * size}>) {{
  val a = {vec}.loadLe(inp, 0)
  val b = {vec}.loadLe(inp, {size})
  val c = {vec}.loadLe(inp, {2 * size})
  eor3(a, b, c).storeLe(out, 0)
  bcax(a, b, c).storeLe(out, {size})
  rax1(a, b).storeLe(out, {2 * size})
  xar(a, b, 17).storeLe(out, {3 * size})
  xar(a, b, 0).storeLe(out, {4 * size})
  xar(a, b, 63).storeLe(out, {5 * size})
}}"""
    cases = []
    mask = (1 << 64) - 1
    for c, a, b in mul_cases(64, n, rng):
        rotate = lambda v, k: ((v >> k) | (v << (64 - k))) & mask
        result = ([x ^ y ^ z for x, y, z in zip(a, b, c)] +
                  [x ^ (y & ~z) for x, y, z in zip(a, b, c)] +
                  [x ^ rotate(y, 63) for x, y in zip(a, b)] +
                  [rotate(x ^ y, k) for k in (17, 0, 63) for x, y in zip(a, b)])
        cases.append((name, encode(a + b + c, 64), encode(result, 64)))
    return (name, "", None, source), cases


def fixtures():
    functions, cases = [], []
    rng = random.Random(0xCAC7)
    for width in (128, 256, 512):
        for bits in (8, 16, 32, 64):
            if width == 128 and bits not in (16, 32):
                continue
            lanes = width // bits
            batch = []
            if bits in (16, 32):
                batch.extend(multiply_functions(bits, width))
                for fn, batch_cases in widening_tests(bits, rng, width):
                    functions.append(fn if width == 128 else (fn[0], "", fn[2], fn[3]))
                    cases.extend(batch_cases)
            for operands in mul_cases(bits, lanes, rng):
                data = b"".join(encode(xs, bits) for xs in operands)
                cases.extend((name, data, encode(result(bits, op, idx, operands), bits))
                             for name, op, idx, _ in batch)
            functions.extend(fn if width == 128 else (fn[0], "", fn[2], fn[3]) for fn in batch)

            if width > 128:
                ops = [("add", "a +% b", lambda x, y: x + y),
                       ("sub", "a -% b", lambda x, y: x - y),
                       ("mul", "a *% b", lambda x, y: x * y)]
                if bits in (16, 32):
                    top = 1 << (bits - 1)
                    ops.append(("round", "mulHiDblRound(a, b)",
                                lambda x, y: min(top - 1, (signed(x, bits) * signed(y, bits) + top // 2) // top)))
                for op, expr, model in ops:
                    name = f"{op}{bits}x{lanes}"
                    functions.append((name, "", None, arithmetic_source(name, bits, expr, width=width)))
                    for acc, a, b in mul_cases(bits, lanes, rng):
                        cases.append((name, encode(acc + a + b, bits), encode([model(x, y) for x, y in zip(a, b)], bits)))
            if bits != 64:
                fn, batch_cases = (compression_test(bits, rng) if width == 128 else
                                   wide_compaction(bits, width, rng))
                functions.append(fn)
                cases.extend(batch_cases)
        if width > 128:
            fn, batch_cases = wide_sha3(width, rng)
            functions.append(fn)
            cases.extend(batch_cases)
    return functions, cases


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    src = OUT / "multiply.clvr"
    functions, cases = fixtures()
    src.write_text("const LAST16: U64 = 7\nconst LAST32: U64 = 3\n\n" +
                   "\n\n".join(text for _, _, _, text in functions) + "\n")
    for body, diagnostic in [("mulLane(a, b, i)", "must be a literal or a `const`"),
                             ("mlaLane(a, a, b, 8)", "out of range"),
                             ("mls(a, b, c)", "needs matching Vec<U16, 8> or Vec<U32, 4>"),
                             ("mlaWideSHi(a, a, b)", "needs an accumulator of type Vec<U32, 4>")]:
        bad = OUT / "invalid.clvr"
        bad.write_text(f"fun f(a: Vec<U16, 8>, b: Vec<U16, 8>, c: Vec<U32, 4>, i: U64): Vec<U16, 8> = {body}\n")
        check = subprocess.run([CLEVER, "check", bad], capture_output=True, text=True)
        assert check.returncode and diagnostic in check.stderr, check.stderr
    check_native(src, functions, cases)
    check_models(src, cases)
    check_wasm(src, cases)
    print(f"vector multiply and compaction: {len(cases)} cases each in reference, Lean, native C and portable C")


if __name__ == "__main__":
    main()
