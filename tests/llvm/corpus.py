"""Check library IR through instruction selection for every positive fixture."""
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

compiler = os.getenv("CLEVER", ".lake/build/bin/clever")
root = Path("out/llvm/libraries")
sources = sorted(p for p in Path("tests/cases").glob("*.clvr") if p.with_suffix(".expect").exists())


def check(job):
    arch, src = job
    dest = root / arch
    dest.mkdir(parents=True, exist_ok=True)
    ir = dest / (src.stem + ".ll")
    bc = ir.with_suffix(".bc")
    subprocess.run([compiler, "c", src, "--platform", "linux-" + arch, "--llvm", "-o", ir], check=True)
    subprocess.run(["llvm-as", ir, "-o", bc], check=True)
    subprocess.run(["llc", "-filetype=obj", bc, "-o", ir.with_suffix(".o")], check=True)
    return arch, src


if __name__ == "__main__":
    jobs = [(arch, src) for src in sources for arch in ("arm64", "x86_64")]
    with ThreadPoolExecutor(max_workers=4) as pool:
        for target, source in pool.map(check, jobs):
            print("PASS", target, source, flush=True)
    print(len(sources), "fixtures,", len(jobs), "objects")
