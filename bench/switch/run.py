#!/usr/bin/env python3
"""The 256-arm dispatcher (gen_dispatch.py) through `clever c`, timed.

For each compiler given (default: this repository's build; `--base PATH` adds another, e.g.
a 0.3.1 binary), reports the compile time and peak RSS of `clever c`, the number of C
`switch` statements and the deepest nesting of the C, and the run time of `runSum` and
`runInt` (median of `--reps` runs of `--iters` dispatches each, clang -O2, one thread).
Both compilers must print the same results.

Usage: bench/switch/run.py [--base PATH] [--n 256] [--iters 200000000] [--reps 5]
"""
import argparse, os, re, resource, statistics, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

DRIVER = r"""
#include <stdint.h>
#include <stdio.h>
#include <time.h>
uint64_t runSum(uint32_t, uint64_t);
uint64_t runInt(uint32_t, uint64_t);
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
int main(int argc, char **argv) {
  uint32_t iters = (uint32_t)strtoul(argv[1], 0, 10);
  int which = argv[2][0] == 's';
  double t0 = now();
  uint64_t r = which ? runSum(iters, 7) : runInt(iters, 7);
  double t1 = now();
  printf("%llu %.6f\n", (unsigned long long)r, t1 - t0);
  return 0;
}
"""

def depth(c):
    d = best = 0
    for ch in c:
        if ch == "{": d += 1; best = max(best, d)
        elif ch == "}": d -= 1
    return best

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake/build/bin/clever"))
    ap.add_argument("--base")
    ap.add_argument("--n", type=int, default=256)
    ap.add_argument("--iters", type=int, default=200_000_000)
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--cc", default=os.environ.get("CC", "clang"))
    a = ap.parse_args()
    bins = [("this", a.clever)] + ([("base", a.base)] if a.base else [])
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        src = os.path.join(tmp, "dispatch.clvr")
        with open(src, "w") as f:
            subprocess.run([sys.executable, os.path.join(HERE, "gen_dispatch.py"), str(a.n)], stdout=f, check=True)
        drv = os.path.join(tmp, "driver.c")
        with open(drv, "w") as f:
            f.write("#include <stdlib.h>\n" + DRIVER)
        for name, b in bins:
            out_c = os.path.join(tmp, f"{name}.c")
            before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            t0 = time.time()
            subprocess.run([b, "c", src, "-o", out_c], check=True, capture_output=True)
            ct = time.time() - t0
            peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            mb = peak / (1 << 20) if sys.platform == "darwin" else peak / 1024
            c = open(out_c).read()
            exe = os.path.join(tmp, f"{name}.exe")
            subprocess.run([a.cc, "-O2", "-o", exe, out_c, drv], check=True)
            row = {"compile_s": ct, "peak_mb": mb if peak > before else None,
                   "switches": len(re.findall(r"\bswitch \(", c)), "depth": depth(c)}
            for which in ("sum", "int"):
                ts, val = [], None
                for _ in range(a.reps):
                    r = subprocess.run([exe, str(a.iters), which], check=True, capture_output=True, text=True)
                    v, t = r.stdout.split()
                    ts.append(float(t)); val = v
                row[which] = (statistics.median(ts), val)
            results[name] = row
    for name, r in results.items():
        mb = f"{r['peak_mb']:.0f} MB" if r["peak_mb"] else "(peak not above an earlier run)"
        print(f"{name}: clever c {r['compile_s']:.2f}s, peak RSS {mb}; C: {r['switches']} switch, "
              f"nesting depth {r['depth']}; runSum {r['sum'][0]*1e9/a.iters:.2f} ns/dispatch, "
              f"runInt {r['int'][0]*1e9/a.iters:.2f} ns/dispatch")
    if "base" in results:
        t, b = results["this"], results["base"]
        for which in ("sum", "int"):
            if t[which][1] != b[which][1]:
                print(f"MISMATCH {which}: {t[which][1]} vs {b[which][1]}"); sys.exit(1)
            print(f"{which}: base/this = {b[which][0] / t[which][0]:.2f}x")

main()
