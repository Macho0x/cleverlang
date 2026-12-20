"""Compile the same programs for each pipeline. Measure host compile and strip time."""
import shutil
import os, subprocess, sys, time, tempfile
from pathlib import Path

root = Path("out/llvm")
apps = Path(os.getenv("CLEVER_APPS", "/Users/betterclever/projects/clever/native-lab/blood/release-git"))
common = ["hello_args", "mem_arena_stress", "fs_scan_walk", "net_tcp_epoll",
          "clever-sum", "clever-find", "clever-rg"]
for impl in sys.argv[1:] or ["musl", "c", "llvm"]:
    assert impl in ("llvm", "c", "musl")
    compiler = os.getenv("BASELINE", "out/race/baseline") if impl == "musl" else os.getenv("CLEVER", ".lake/build/bin/clever")
    for arch in ("arm64", "x86_64"):
        directory = root / arch / impl
        directory.mkdir(parents=True, exist_ok=True)
        programs = common[:4] + (["threads_par_race", "math_dns_check"] if impl == "llvm" else []) + common[4:]
        if impl == "llvm" and (apps/"clever-json/clever.toml").is_file():
            project = root/"json"
            project.mkdir(exist_ok=True)
            shutil.copyfile("tests/llvm/json.clvr", project/"main.clvr")
            (project/"clever.toml").write_text('[deps]\njson = { path = "' + str(apps.resolve()/"clever-json") + '" }\n')
            programs.append("clever-json")
        for name in programs:
            src = (apps/name/"src/main.clvr" if name.startswith("clever-")
                   else Path("tests/cleverlibc")/(name + ".clvr"))
            if name == "clever-json":
                src = project/"main.clvr"
            dest = directory/name
            cmd = [compiler, "c", str(src), "--exe", "--platform", "linux-"+arch, "--release", "-o", str(dest)]
            env = os.environ.copy()
            if impl != "musl":
                cmd += ["--cleverlibc"]
            if impl == "llvm":
                cmd += ["--llvm", "--keep-ll"]
                env["CLEVER_TRACE_EXEC"] = "1"
                env["CLEVER_TARGETS"] = str(root/"no-pack")
            # A new incremental cache per invocation also excludes Flow and
            # object hits in the v0.3.0 release pipeline.
            cache = tempfile.TemporaryDirectory(dir=root)
            env["CLEVER_BUILD_CACHE"] = str(Path(cache.name).resolve())
            env.pop("CLEVER_CACHE", None)
            print("+", *cmd, flush=True)
            with open(str(dest)+".log", "w") as log:
                start = time.monotonic_ns()
                status = subprocess.run(cmd, env=env, stdout=log, stderr=log).returncode
                if status == 0 and impl == "musl":
                    subprocess.run(["llvm-strip", "-s", dest], check=True)
                elapsed = time.monotonic_ns() - start
            cache.cleanup()
            if status:
                sys.exit(Path(str(dest)+".log").read_text()[-3000:])
            print("compile", arch, impl, name, elapsed, dest.stat().st_size, flush=True)
