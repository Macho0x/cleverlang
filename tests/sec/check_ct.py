#!/usr/bin/env python3
"""Constant-time checks on generated code (SPEC-v1 §9.6). Run by tests/sec/run.sh.

For each entry of CHECKS: compile the Clever source to C and to arm64 assembly at several
optimization levels, and to wasm through the LLVM route, then count in the named function

  * conditional branches in the arm64 assembly (b.cc, cbz, cbnz, tbz, tbnz),
  * value barriers (clang prints `InlineAsm Start` for the empty asm statement),
  * `if`, `br_if` and `br_table` in the wasm code.

A function whose only inputs are secret must have none. A function with a public length
keeps the branches of its loop and of the one count check; the bound is the number that
was read and justified by hand (see the comment on the entry), so a compiler that adds a
branch fails the test and prints the listing for a human to read.

An export that handles secret data is printed as a wrapper (`NAME`) around its body
(`clv_s_NAME`, never inlined) that erases the stack the call used (SPEC-v1 §9.7): the counts
are of the body, and the wrapper must have no conditional branch and must still call
`clv_stack_scrub` at every level (the erasure survived the optimizer).

This is a check of the code clang produced for these functions on this machine, not a
proof about clang.
"""
import os
import platform
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, "out", "sec")
CLEVER = os.path.join(ROOT, ".lake", "build", "bin", "clever")
CC = os.environ.get("CC", "clang")
COND = ("b.", "cbz", "cbnz", "tbz", "tbnz")
LEVELS = ["-O1", "-O2", "-O3", "-Os"]

BASIC = "tests/cases/sec_basic.clvr"
AGG = "tests/cases/sec_agg.clvr"
HW = "tests/cases/sec_hw.clvr"
# (source, function, max conditional branches natively, barriers or None, max wasm branches)
CHECKS = [
    # every input is secret: straight-line code
    (BASIC, "cswap", 0, 1, 0),
    # `verify` is declassify(ctEq): no barrier is needed. At -O1 the 32-byte loop stays a
    # loop: one back edge on the public counter (at -O2 and above it is vector code).
    (BASIC, "verify", 1, 0, 1),
    (BASIC, "maskSel", 0, 1, 0),
    (BASIC, "minMax", 0, 1, 0),
    (BASIC, "condSub", 0, 1, 0),
    (BASIC, "varCond", 0, 1, 0),
    (BASIC, "selBool", 0, 1, 0),
    (BASIC, "sel8", 0, 1, 0),
    (BASIC, "sel64", 0, 1, 0),
    (BASIC, "sel128", 0, 1, 0),
    (BASIC, "bit8", 0, 1, 0),
    (BASIC, "bit128", 0, 1, 0),
    (BASIC, "arith", 0, 0, 0),
    # public lengths: the count check `x.len != y.len`, the empty test and the loop
    # branches of the vector and the scalar loop (clang 21 at -O3: 5). The barrier is
    # outside the loop. wasm (loop unrolled twice): the count check, the empty test, the
    # one-element test, the back edge and the odd-remainder test: 5, all on the lengths.
    (AGG, "cswapN", 6, 1, 5),
    # hardware intrinsics on secrets: no barrier and no branch; at -O1 and -Os the nine rounds
    # of `aesSecret` may stay a loop, one back edge on the public round number. The wasm is
    # the reference bodies (no instruction there), straight-line.
    (HW, "aesSecret", 1, 0, 1),
    (HW, "aesSecret4", 0, 0, 0),
    (HW, "subWords", 0, 0, 0),
    (HW, "sha256Secret", 0, 0, 0),
    (HW, "sha512Secret", 0, 0, 0),
]

# Public `Bool` parameters by wasm local: the entry traps on a value that is not 0 or 1. That
# one branch tests a public value, so it does not count.
PUBLIC_BOOL = {"selBool": (2,)}


def without_bool_checks(body, fn):
    """`body` without the branch of `if (b > 1) trap` for the public Bool parameters of `fn`."""
    ops = [" ".join(l.split()) for l in body]
    out = list(body)
    for local in PUBLIC_BOOL.get(fn, ()):
        check = [f"local.get {local}", "i32.const 2", "i32.lt_u", "br_if 0", "unreachable"]
        for i in range(len(ops) - len(check) + 1):
            if ops[i:i + len(check)] == check:
                out[i + 3] = ""
                break
    return out


def sh(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        sys.exit(f"FAILED: {' '.join(cmd)}\n{p.stderr}")
    return p.stdout


def barrier_count(body):
    """The value barriers: empty asm statements (`InlineAsm Start` then `InlineAsm End` with no
    instruction between). A block with an instruction, such as the stack pointer read of the
    run-time erasure, is not one."""
    n, start = 0, None
    for i, l in enumerate(body):
        if "InlineAsm Start" in l:
            start = i
        elif "InlineAsm End" in l and start is not None:
            inner = [x for x in body[start + 1:i] if x.strip() and not x.strip().startswith((";", "//"))]
            n += not inner
            start = None
    return n


def native_function(asm, name):
    """The body of `name`: `clv_s_NAME` when `name` is the wrapper of a secret entry."""
    body = native_function1(asm, "clv_s_" + name)
    return body if body else native_function1(asm, name)


def native_function1(asm, name):
    lines, on = [], False
    for line in asm.splitlines():
        if line.startswith(f"_{name}:") or line.startswith(f"{name}:"):
            on = True
            continue
        if on:
            s = line.strip()
            if s.startswith(".cfi_endproc"):
                break
            lines.append(s)
    return lines


def wasm_function(dis, name):
    """Instructions of the exported function `name` in `wasm-objdump -d` output."""
    lines, on = [], False
    for line in dis.splitlines():
        m = re.match(r"^[0-9a-f]+ func\[\d+\] <(.*)>:", line)
        if m:
            on = re.fullmatch(r"(clv_s_)?(clv_f\d+_)?" + re.escape(name), m.group(1)) is not None
            continue
        if on and "|" in line:
            lines.append(line.split("|", 1)[1].strip())
    return lines


def control(built):
    """What the barrier is for: the same C with the empty asm statement removed. Printed,
    never a failure (it describes clang, not Clever)."""
    stem = os.path.join(OUT, "sec_agg")
    if AGG not in built:
        return
    src = open(stem + ".c").read()
    marker = '__asm__ volatile("" : "+r"(c)); '
    if marker not in src:
        print("control: barrier text not found in the generated C")
        return
    open(stem + ".nobarrier.c", "w").write(src.replace(marker, ""))
    asm = sh([CC, "-std=c11", "-O3", "-S", stem + ".nobarrier.c", "-o", "-"])
    body = native_function(asm, "cswapN")
    onswap = [l for l in body if re.match(r"(cbz|cbnz|tbz|tbnz)\s+w0\b", l)]
    if onswap:
        print("control: without the barrier clang -O3 branches on the secret bit in cswapN: "
              + "; ".join(" ".join(l.split()) for l in onswap))
    else:
        print("control: without the barrier this clang does not branch on the secret bit "
              "in cswapN (it did with Apple clang 21: `cbz w0`)")


def main():
    os.makedirs(OUT, exist_ok=True)
    arm = platform.machine() in ("arm64", "aarch64")
    bad = 0
    built = {}
    for src, fn, max_br, barriers, max_wasm in CHECKS:
        stem = os.path.join(OUT, os.path.splitext(os.path.basename(src))[0])
        if src not in built:
            sh([CLEVER, "c", os.path.join(ROOT, src), "-o", stem + ".c"])
            asms = {}
            for lv in LEVELS:
                asms[lv] = sh([CC, "-std=c11", lv, "-S", stem + ".c", "-o", "-"])
            sh([CLEVER, "wasm", os.path.join(ROOT, src), "-o", stem + ".wasm"])
            built[src] = (asms, sh(["wasm-objdump", "-d", stem + ".wasm"]))
        asms, dis = built[src]
        notes = []
        if arm:
            for lv in LEVELS:
                body = native_function(asms[lv], fn)
                if not body:
                    notes.append(f"{lv}: function not found")
                    continue
                br = [l for l in body if l.split()[0].startswith(COND)]
                nb = barrier_count(body)
                if len(br) > max_br:
                    notes.append(f"{lv}: {len(br)} conditional branches (at most {max_br}): "
                                 + "; ".join(br))
                if barriers is not None and nb != barriers:
                    notes.append(f"{lv}: {nb} barriers (want {barriers})")
                # the wrapper of a secret entry: straight-line, and the erasure is still called
                if native_function1(asms[lv], "clv_s_" + fn):
                    wrap = native_function1(asms[lv], fn)
                    wbr = [l for l in wrap if l.split() and l.split()[0].startswith(COND)]
                    if wbr:
                        notes.append(f"{lv}: the wrapper branches: " + "; ".join(wbr))
                    if not any(re.match(r"b(l)?\s+_?clv_stack_scrub\b", l) for l in wrap):
                        notes.append(f"{lv}: the wrapper does not call clv_stack_scrub")
        wbody = wasm_function(dis, fn)
        if not wbody:
            notes.append("wasm: function not found")
        wbr = [l for l in without_bool_checks(wbody, fn) if re.match(r"(if|br_if|br_table)\b", l)]
        if len(wbr) > max_wasm:
            notes.append(f"wasm: {len(wbr)} branches (at most {max_wasm}): " + "; ".join(wbr))
        print(f"{'FAIL' if notes else 'ok  '} {fn:10} native <= {max_br} branches"
              f"{'' if barriers is None else f', {barriers} barrier(s)'}; wasm <= {max_wasm}")
        for n in notes:
            print("     " + n)
        bad += bool(notes)
    if arm:
        control(built)
    if not arm:
        print(f"note: native assembly checks skipped on {platform.machine()} (arm64 only)")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
