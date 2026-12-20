"""Compute speedups from Hyperfine CSV blocks. Ratios above one favor PR 5."""
import csv
import math
from pathlib import Path


def samples(arch, mode="bench"):
    impls = ["pr4", "pr5", "c", "musl"] if mode == "bench" else ["current", "pr5"]
    rows = {}
    lines = iter(Path(f"out/perf/{arch}-{mode}.log").read_text().splitlines())
    for line in lines:
        if line.startswith("workload "):
            name = line.split()[1]
        if line.startswith("command,mean,"):
            block = list(csv.DictReader([line] + [next(lines) for _ in impls]))
            assert [row["command"].split("/")[0] for row in block] == impls
            rows[name] = block
    assert len(rows) == 11
    return rows


def score(arch):
    print("| Workload | PR 4 | PR 5 ± SD | C | musl | PR 4 / PR 5 | C / PR 5 | musl / PR 5 |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|")
    ratios = []
    for name, rows in samples(arch).items():
        old, new, c, musl = [1000 * float(row["mean"]) for row in rows]
        sd = 1000 * float(rows[1]["stddev"])
        ratios.append((old/new, c/new, musl/new))
        times = f"{old:.3f} | {new:.3f} ± {sd:.3f} | {c:.3f} | {musl:.3f}"
        print(f"| {name} | {times} | " + " | ".join(f"{r:.3f}×" for r in ratios[-1]) + " |")
    for col, ref in zip(zip(*ratios), ["PR 4", "C", "musl"]):
        gm = math.prod(col)**(1/len(col))
        print(f"\nAgainst {ref}, PR 5 wins {sum(x > 1 for x in col)}/{len(col)} means with {gm:.3f}× geometric mean speedup.")


def same_revision():
    print("| Workload | ARM C | ARM LLVM | C / LLVM | AMD C | AMD LLVM | C / LLVM |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    tables = [samples(arch, "current") for arch in ("arm64", "x86_64")]
    ratios = [[], []]
    for name in tables[0]:
        line = f"| {name} |"
        for i, table in enumerate(tables):
            c, llvm = [1000 * float(row["mean"]) for row in table[name]]
            ratios[i].append(c/llvm)
            line += f" {c:.3f} | {llvm:.3f} | {c/llvm:.3f}× |"
        print(line)
    for arch, rs in zip(["ARM64", "AMD64"], ratios):
        print(f"\n{arch} wins {sum(x > 1 for x in rs)}/11 means with {math.prod(rs)**(1/len(rs)):.3f}× geometric mean speedup.")


if __name__ == "__main__":
    for arch in ("arm64", "x86_64"):
        print(f"\n### {arch} in milliseconds\n")
        score(arch)
    print("\n### Same-revision C and LLVM in milliseconds\n")
    same_revision()
