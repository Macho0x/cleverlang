#!/usr/bin/env python3
"""The stack costs of `clever c --check-stack` against the code the compiler emits (SPEC-v3 §2.5).

tests/stack/frames.clvr has exports that use large arrays through `inline fun`s, through small
functions that call one, through calls made while such an array is in the frame, and as temporaries.
Each runs natively on a thread whose stack is its reported chain and a fixed margin, and must give
the interpreter's result; so must wasm and JS, whose stacks are 1 MiB. The frame of each export in
the C and in the LLVM module must not be larger than its chain.

    python3 tests/stack/frames.py
"""
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.environ.get("CLEVER", os.path.join(ROOT, ".lake", "build", "bin", "clever"))
CC = os.environ.get("CC", "clang")
OUT = os.path.join(ROOT, "out", "stack")
SRC = os.path.join(ROOT, "tests", "stack", "frames.clvr")
RT = os.path.join(ROOT, "runtime", "clever_rt.c")
FUNCS = ["copies", "direct", "held", "lent", "tasks"]
INPUT = [97, 1, 200, 98, 97, 3, 255]
MARGIN = 48 << 10  # scalars, spills, the thread's own data and the runtime's `par for`
bad = []


def run(cmd, **kw):
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=600, **kw)
    return p


def need(p, what):
    if p.returncode:
        sys.exit(f"stack frames: {what} failed ({p.returncode}): {p.stderr or p.stdout}")
    return p.stdout


os.makedirs(OUT, exist_ok=True)
report = need(run([CLEVER, "c", "--check-stack", SRC]), "--check-stack")
chain = {m[1]: int(m[2]) for m in re.finditer(r"^export (\w+): frame \d+ B, chain (\d+) B", report, re.M)}
if sorted(chain) != sorted(FUNCS):
    sys.exit(f"stack frames: the report has {sorted(chain)}")
arg = "[" + ",".join(map(str, INPUT)) + "]"
want = {f: need(run([CLEVER, "run", SRC, f, arg]), f"clever run {f}").strip() for f in FUNCS}

for t in ("wasm", "js"):
    for f in FUNCS:
        p = run([CLEVER, "run", SRC, f, arg, "--target", t])
        if p.returncode or p.stdout.strip() != want[f]:
            bad.append(f"{t}: {f} gave exit {p.returncode} {(p.stdout or p.stderr).strip()[:200]!r}, want {want[f]}")

c = os.path.join(OUT, "frames.c")
need(run([CLEVER, "c", SRC, "-o", c]), "clever c")
text = open(c).read()
for f in FUNCS:
    body = text[text.index(f"\nuint64_t {f}(", text.index(f"/* Flow function {f} */")):]
    body = body[:body.index("\n}\n")]
    size = sum(map(int, re.findall(r" uint8_t clv_stack\d+\[(\d+)\];", body)))
    if size > chain[f]:
        bad.append(f"C: {f} has {size} bytes of buffers, its chain is {chain[f]}")
ll = os.path.join(OUT, "frames.ll")
need(run([CLEVER, "c", SRC, "--llvm", "-o", ll]), "clever c --llvm")
text = open(ll).read()
for f in FUNCS:
    m = re.search(rf"^define [^\n]*@clv_f_{f}\(.*?^}}", text, re.M | re.S)
    if not m:
        sys.exit(f"stack frames: no {f} in the LLVM module")
    size = sum(map(int, re.findall(r"alloca \[(\d+) x i8\]", m[0])))
    if size > chain[f]:
        bad.append(f"LLVM: {f} has {size} bytes of buffers, its chain is {chain[f]}")

driver = os.path.join(OUT, "frames_driver.c")
with open(driver, "w") as o:
    o.write("#include <pthread.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n")
    for f in FUNCS:
        o.write(f"uint64_t {f}(const uint8_t *h, uint64_t n);\n")
    o.write(f"static const uint8_t in[] = {{{', '.join(map(str, INPUT))}}};\nstatic const char *which;\nstatic uint64_t out;\n")
    o.write("static void *go(void *x) {\n  (void)x;\n")
    for f in FUNCS:
        o.write(f'  if (!strcmp(which, "{f}")) out = {f}(in, sizeof in);\n')
    o.write("""  return 0;
}
int main(int argc, char **argv) {
  if (argc != 3) return 2;
  which = argv[1];
  pthread_attr_t a;
  pthread_t t;
  size_t page = 16384, n = ((size_t)strtoull(argv[2], 0, 10) + page - 1) / page * page;
  if (pthread_attr_init(&a) || pthread_attr_setstacksize(&a, n) || pthread_create(&t, &a, go, 0) ||
      pthread_join(t, 0)) return 3;
  printf("%llu\\n", (unsigned long long)out);
  return 0;
}
""")
for opt in ("-O0", "-O2"):
    exe = os.path.join(OUT, "frames" + opt)
    need(run([CC, "-w", opt, c, driver, RT, "-lpthread", "-o", exe]), f"{CC} {opt}")
    for f in FUNCS:
        p = run([exe, f, str(chain[f] + MARGIN)])
        if p.returncode or p.stdout.strip() != want[f]:
            bad.append(f"C {opt}: {f} on {chain[f]} + {MARGIN} bytes of stack gave exit {p.returncode} {p.stdout.strip()!r}, want {want[f]}")

if bad:
    print("\n".join("stack frames: " + b for b in bad))
    sys.exit(1)
print(f"stack frames: {len(FUNCS)} exports within their reported chains (C, LLVM, wasm, JS)")
