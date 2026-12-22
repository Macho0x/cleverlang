#!/usr/bin/env python3
"""CUDA kernels without a GPU: the text `clever cuda --cu` prints, run on the host.

fix6_simt.hpp supplies threads, barriers and intrinsics; the inline PTX (carry chains, multiply
rows, Goldilocks folds) is translated here, instruction by instruction, with an explicit carry
flag. Each call of a program's .expect file must give the expected output, optimized and with
--no-opt. This checks what the compiler prints, not NVRTC or the hardware.

  python3 tests/gpu/fix6_cuda.py [filter...] [--clever PATH] [-v]
"""
import argparse
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import c_harness  # noqa: E402
import clvsig  # noqa: E402
from cuda_test import programs, run_call  # noqa: E402
from difftest import native_expect, parse_expect, sh, short  # noqa: E402

ASM = re.compile(r'asm(?: volatile)?\("([^"]*)"((?:[^;"]|"[^"]*")*)\);')
OPERAND = re.compile(r'"([^"]+)"\s*\(')
WIDTH = {"u32": 32, "s32": 32, "b32": 32, "u64": 64, "s64": 64, "b64": 64}


def operands(text):
    """`"=&l"(l1), "l"((clv_u64)l2)` as (constraint, expression) pairs."""
    out, at = [], 0
    while m := OPERAND.search(text, at):
        depth, at = 1, m.end()
        while depth:
            depth += {"(": 1, ")": -1}.get(text[at], 0)
            at += 1
        out.append((m.group(1), text[m.end():at - 1]))
    return out


def translate(m):
    """One `asm` statement as a C++ block. Operand %i is the variable `op_i`."""
    ptx, rest = m.group(1), m.group(2)
    if "griddepcontrol" in ptx or not ptx:
        return ""
    parts = rest.split(" : ") if rest.strip() else ["", "", ""]
    outs, ins = operands(parts[1]), operands(parts[2])
    if re.fullmatch(r"cvt\.(f32\.f16|rn\.f16\.f32) %0, %1;", ptx):
        half = ptx.startswith("cvt.rn")
        return f"{outs[0][1]} = " + (f"pun<unsigned short>((_Float16)({ins[0][1]}));" if half
                                     else f"(float)pun<_Float16>({ins[0][1]});")
    code, written = ["{ uint64_t cf = 0;"], set()
    for i, (c, e) in enumerate(outs):
        code.append(f"{'uint64_t' if 'l' in c else 'uint32_t'} op_{i} = 0;")
    for i, (c, e) in enumerate(ins, len(outs)):
        code.append(f"const {'uint64_t' if 'l' in c else 'uint32_t'} op_{i} = {e};")

    def use(o):
        # an output without `&` may share its register with an input still to be read
        if o.startswith("%") and int(o[1:]) >= len(outs):
            for w in written:
                if "&" not in outs[w][0]:
                    raise ValueError(f"%{w} is written before {o} is read, but is not early-clobber: {ptx}")
        return re.sub(r"^%", "op_", o)

    for ins_ in filter(None, (s.strip() for s in ptx.strip().removeprefix("{").removesuffix("}").split(";"))):
        op, args = ins_.split(None, 1)
        pair = re.fullmatch(r"(?:\{(\w+), (\w+)\}|(\S+)), (?:\{(\w+), (\w+)\}|(\S+))", args)
        a = [x.strip() for x in args.split(",")]
        if op == ".reg":
            code.append(f"uint32_t {args.split(None, 1)[1]};")
            continue
        name, *mods, ty = op.split(".")
        w = WIDTH[ty]
        T, W = f"uint{w}_t", "unsigned __int128"
        dst = a[0]
        if op == "mov.b64" and pair and pair.group(1):
            code.append(f"{{ uint64_t t = {use(pair.group(6))}; {pair.group(1)} = (uint32_t)t; {pair.group(2)} = (uint32_t)(t >> 32); }}")
            continue
        if op == "mov.b64" and pair and pair.group(4):
            dst = pair.group(3)
            value = f"((uint64_t){pair.group(5)} << 32) | {pair.group(4)}"
        else:
            src = [f"({T})({use(x)})" for x in a[1:]]
            cin = " + cf" if name in ("addc", "madc", "subc") else ""
            if name in ("add", "addc"):
                value = f"({W}){src[0]} + {src[1]}{cin}"
            elif name in ("sub", "subc"):
                value = f"({W}){src[0]} - (({W}){src[1]}{cin})"
            elif name in ("mad", "madc") and mods[0] in ("lo", "hi"):
                value = f"({W})({T})((({W}){src[0]} * {src[1]}) >> {0 if mods[0] == 'lo' else w}) + {src[2]}{cin}"
            elif name == "mul" and mods[0] in ("lo", "hi"):
                value = f"(({W}){src[0]} * {src[1]}) >> {0 if mods[0] == 'lo' else w}"
            elif name == "mov":
                value = src[0]
            elif op == "neg.s32":
                value = f"0u - {src[0]}"
            elif op == "shr.s32":
                value = f"(uint32_t)((int32_t){src[0]} >> {src[1]})"
            else:
                raise ValueError(f"PTX not known here: {ins_}")
        flag = f" cf = (uint64_t)(t >> {w}) & 1;" if "cc" in mods else ""
        code.append(f"{{ {W} t = {value}; {use(dst)} = ({T})t;{flag} }}")
        if dst.startswith("%"):
            written.add(int(dst[1:]))
    code += [f"{e} = op_{i};" for i, (_, e) in enumerate(outs)]
    return " ".join(code) + " }"


def host_kernels(cu):
    """The .cu text as C++ for fix6_simt.hpp, with its table of kernels."""
    table, start = [], 0
    for m in re.finditer(r'extern "C" __global__ void (\w+)\(([^)]*)\)', cu):
        end = cu.index("\n}\n", m.end())
        types = [re.sub(r"\s*(CLV_RESTRICT)?\s*\w+$", "", p.strip()) for p in m.group(2).split(",")]
        call = ", ".join(f"({t})a[{i}]" for i, t in enumerate(types))
        barriers = bool(re.search(r"__sync|__shfl|__any_sync", cu[start:end]))
        if "clv_trap" in m.group(2) and "clv_base" in m.group(2):
            table.append(f'  {{"{m.group(1)}", [](const uint64_t *a) {{ {m.group(1)}({call}); }}, {len(types)}, {str(barriers).lower()}}},')
        start = end
    # the host's launch stub has the kernel's name
    cu = cu.replace('extern "C" __global__', "static")
    return '#include "fix6_simt.hpp"\n' + ASM.sub(translate, cu) + \
        "\nconst Kernel kernels[] = {\n" + "\n".join(table) + f"\n}};\nconst unsigned nkernels = {len(table)};\n"


def build(o, src, tag, flags, tmp):
    stem = os.path.join(tmp, os.path.splitext(os.path.basename(src))[0] + tag)
    for out, extra in ((".c", []), (".cu", ["--cu"])):
        code, so, se = sh([o.clever, "cuda", src, *extra, *flags, "-o", stem + out])
        if code != 0:
            return None, short(se or so)
    sigs = clvsig.signatures(clvsig.load_source(src))
    exports = [s for s in sigs.values() if s.kind == "export" and s.native]
    externs = [s for s in sigs.values() if s.kind == "extern"]
    open(stem + "_harness.c", "w").write(c_harness.generate(exports, externs, bench=True))
    open(stem + "_kernels.cpp", "w").write(host_kernels(open(stem + ".cu").read()))
    objs = []
    rt = [os.path.join(ROOT, "runtime", "clever_rt.c")] if "clv_par_for(" in open(stem + ".c").read() else []
    for f, cc in [(stem + ".c", ["cc", "-std=c11"]), (stem + "_harness.c", ["cc", "-std=c11"]),
                  (stem + "_kernels.cpp", ["c++", "-std=c++20", "-I", HERE]), *((r, ["cc"]) for r in rt)]:
        objs.append(os.path.join(tmp, os.path.basename(f) + tag + ".o"))
        code, so, se = sh([*cc, "-O1", "-w", "-ffp-contract=off", "-c", f, "-o", objs[-1]])
        if code != 0:
            return None, short(se, 1500)
    code, so, se = sh(["c++", *objs, "-lm", "-o", stem])
    return (None, short(se, 1500)) if code != 0 else (stem, None)


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("filter", nargs="*", default=["fix6_"])
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake", "build", "bin", "clever"))
    ap.add_argument("-v", "--verbose", action="store_true")
    o = ap.parse_args(argv)
    total, failures = 0, []
    with tempfile.TemporaryDirectory() as tmp:
        for src in programs(o.filter):
            rel = os.path.relpath(src, ROOT)
            calls = parse_expect(os.path.splitext(src)[0] + ".expect")
            sigs = clvsig.signatures(clvsig.load_source(src))
            for tag, flags in (("", []), ("_noopt", ["--no-opt"])):
                exe, err = build(o, src, tag, flags, tmp)
                bad = [f"{rel}{tag}: {err}"] if err else []
                for fn, args, want in calls if exe else []:
                    total += 1
                    got = sigs[fn].native_got(run_call(120, exe, fn, sigs[fn].native_args(args))[0])
                    if got != native_expect(want):
                        bad.append(f"{rel}{tag} {fn} {short(' '.join(args), 200)}: want "
                                   f"{short(native_expect(want), 160)!r}, got {short(got, 160)!r}")
                print(f"{'FAIL' if bad else 'ok  '} {rel}{tag} ({len(calls)} calls)")
                failures += bad
    for f in failures if o.verbose else failures[:20]:
        print("  " + f)
    print(f"{total} emulated calls, {len(failures)} failures")
    return 1 if failures or not total else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
