#!/usr/bin/env python3
"""Compile cost bounds: programs whose analyses once grew exponentially must compile within
a time and memory budget.

- gen_cow_chain.py 10 6 8: a `&mut` record lent through a helper chain 10 deep and 6 wide.
  0.3.0 copied each callee's copy-on-write kill list into its callers without merging
  (`cowSummaries`, Clever/Flow/Lower.lean): over 4.5 GB by depth 8. Now: well under a second.
- gen_deep_if.py 100: 100 nested `if`s. Up to 0.3.2 the search for a `return` (`cowRetE`,
  Clever/Flow/Lower.lean) walked every level twice: 2 s at depth 24, twice that per level.
  Now: a tenth of a second.

Each case runs `clever c F --require-noabort` with a timeout; the peak RSS of the child is
read from getrusage (bytes on macOS, KiB on Linux).
"""
import os, resource, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.environ.get("CLEVER", os.path.join(ROOT, ".lake/build/bin/clever"))
HERE = os.path.dirname(os.path.abspath(__file__))
CASES = [("cow_chain 10x6", ["gen_cow_chain.py", "10", "6", "8"], 30, 1024),
         ("deep_if 100", ["gen_deep_if.py", "100"], 30, 1024)]

fails = 0
with tempfile.TemporaryDirectory() as tmp:
    for name, gen, max_s, max_mb in CASES:
        src = os.path.join(tmp, "case.clvr")
        with open(src, "w") as f:
            subprocess.run([sys.executable, os.path.join(HERE, gen[0])] + gen[1:], stdout=f, check=True)
        before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        try:
            r = subprocess.run([CLEVER, "c", "case.clvr", "--require-noabort"], cwd=tmp,
                               capture_output=True, text=True, timeout=max_s)
        except subprocess.TimeoutExpired:
            print(f"FAIL {name}: over {max_s}s"); fails += 1; continue
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        mb = peak / (1 << 20) if sys.platform == "darwin" else peak / 1024
        if r.returncode != 0:
            print(f"FAIL {name}: exit {r.returncode}\n{r.stderr[:2000]}"); fails += 1
        elif peak > before and mb > max_mb:
            print(f"FAIL {name}: peak RSS {mb:.0f} MB over {max_mb} MB"); fails += 1
        else:
            print(f"ok   {name}: peak RSS {mb:.0f} MB")
print(f"compile cost: {len(CASES) - fails}/{len(CASES)} within budget")
sys.exit(1 if fails else 0)
