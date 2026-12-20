"""From repo root on Apple Silicon: python3 tests/bench/merklewal/shootout.py ORACLE.py"""
import contextlib
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import statistics
import subprocess as sp
import sys
import tempfile


def grade(oracle, directory):
    # The supplied oracle times the CLI with Darwin time -l. Keep the oracle,
    # workload and checks intact on Alpine, translating GNU time's KiB to bytes.
    suite = runpy.run_path(str(oracle))["run_suite"]
    if sys.platform == "linux":
        run = sp.run

        def linux_time(cmd, **kwargs):
            if cmd[:2] != ["/usr/bin/time", "-l"]:
                return run(cmd, **kwargs)
            result = run([cmd[0], "-f", "%M", *cmd[2:]], **kwargs)
            kib = int(result.stderr.splitlines()[-1])
            result.stderr += f"{kib * 1024} maximum resident set size\n"
            return result

        sp.run = linux_time
    for i in range(6):
        with contextlib.redirect_stdout(io.StringIO()) as log:
            rc = suite(str(directory / "merklewal"))
        (directory / f"round{i}.json").write_text(log.getvalue())
        data = json.loads(log.getvalue())
        if rc or data["passed"] != 7:
            raise RuntimeError(data)


def build(compiler, target, directory):
    directory.mkdir(exist_ok=True)
    exe = directory / "merklewal-bin"
    # Split absolute WAL arguments at the capability boundary, as in the eval.
    launcher = directory / "merklewal"
    launcher.write_text('#!/bin/sh\nexport CLEVER_ROOT="${1%/*}"\nexec "${0%/*}/merklewal-bin" "${1##*/}"\n')
    launcher.chmod(0o755)
    cmd = [compiler, "c", "tests/bench/merklewal/merklewal.clvr", "--exe", "--release", "-o", exe]
    if target == "host":
        sp.run(cmd, check=True)
        return
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        tools = Path(tmp)
        for cc in ("clang", "clang++", "gcc", "cc", "c++"):
            (tools / cc).write_text("#!/bin/sh\nexit 99\n")
            (tools / cc).chmod(0o755)
        env = dict(os.environ, TMPDIR=tmp, PATH=tmp + ":" + os.environ["PATH"],
                   CLEVER_TRACE_EXEC="1", CC=str(tools / "cc"), CLEVER_CC=str(tools / "cc"))
        proc = sp.run(cmd + ["--llvm", "--cleverlibc", "--keep-ll", "--platform", target],
                      env=env, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
        (directory / "build.log").write_text(proc.stdout)
        if proc.returncode:
            raise RuntimeError(proc.stdout)
        linker = "ld" if target == "darwin-arm64" else "ld.lld"
        assert [Path(s.split()[1]).name for s in proc.stdout.splitlines()
                if s.startswith("exec ")] == ["opt", "llc", linker], proc.stdout
        assert not list(directory.rglob("*.c"))
    if target == "darwin-arm64":
        deps = sp.check_output(["otool", "-L", exe], text=True)
        print(deps)
        assert [s.split()[0] for s in deps.splitlines()[1:]] == ["/usr/lib/libSystem.B.dylib"]
    else:
        assert not sp.check_output(["llvm-nm", "-u", exe]).strip()


def shootout(oracle):
    root = Path("out/merklewal").resolve()
    root.mkdir(exist_ok=True, parents=True)
    os.environ["TMPDIR"] = str(root)
    tempfile.tempdir = str(root)
    targets = ["host", "darwin-arm64", "linux-arm64"]
    for target in targets:
        build(os.environ.get("CLEVER", ".lake/build/bin/clever"), target, root / target)
    states = set()
    for target in targets:
        d = root / target
        if target.startswith("linux"):
            shutil.copyfile(oracle, d / "oracle.py")
            shutil.copyfile(__file__, d / "shootout.py")
            sp.run(["docker", "run", "--rm", "--platform", "linux/arm64", "-v", f"{d}:/work",
                    "alpine:3.22", "sh", "-ec", "apk add --no-cache python3 time >/dev/null && "
                    "python3 /work/shootout.py --grade"], check=True)
        else:
            grade(oracle, d)
        perf = [json.loads((d / f"round{i}.json").read_text())["perf"] for i in range(1, 6)]
        states.update((p["final_count"], p["final_state"]) for p in perf)
        times = [p["wall_ms"] for p in perf]
        median = statistics.median
        print(target, "7/7", times, median(times), "ms", median(p["ops_per_sec"] for p in perf),
              "ops/s", median(p["peak_rss_mb"] for p in perf), "MiB",
              (d / "merklewal-bin").stat().st_size, "bytes", flush=True)
    assert len(states) == 1, states
    print(states)


if __name__ == "__main__":
    if sys.argv[1] == "--grade":
        grade("/work/oracle.py", Path("/work"))
    else:
        shootout(Path(sys.argv[1]).resolve())
