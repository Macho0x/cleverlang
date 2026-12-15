#!/usr/bin/env python3
"""A `&mut` record threaded through a deep, wide helper chain (tests/compile_cost/run.sh).

Level k calls level k-1 WIDTH times, each time lending the whole record `st`. Every level
writes a few fields of `st`, so each function's copy-on-write summary (`cowSummaries` in
Clever/Flow/Lower.lean) names those fields. In 0.3.0 a call copied its callee's kill list
into the caller without merging duplicates, so the lists grew as WIDTH^DEPTH: this program
took gigabytes in Lower. Usage: gen_cow_chain.py DEPTH WIDTH FIELDS > out.clvr
"""
import sys

depth, width, fields = (int(a) for a in sys.argv[1:4])
out = ["data St(" + ", ".join(f"val f{i}: U64" for i in range(fields)) + ")", ""]
out += ["fun lvl0(st: &mut St, x: U64) {"]
out += [f"  st.f{i} = st.f{i} +% x" for i in range(fields)]
out += ["}", ""]
for k in range(1, depth + 1):
    out += [f"fun lvl{k}(st: &mut St, x: U64) {{"]
    for j in range(width):
        out += [f"  if (x == {j}u64) {{ lvl{k-1}(st, x +% {j}u64) }} else {{ st.f{(k + j) % fields} = x }}"]
    out += ["}", ""]
out += ["export fun entry(x: U64): U64 {"]
out += ["  var st = St(" + ", ".join(f"f{i} = 0u64" for i in range(fields)) + ")"]
out += [f"  lvl{depth}(st, x)", "  st.f0", "}"]
print("\n".join(out))
