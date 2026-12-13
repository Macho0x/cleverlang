"""Run python3 tests/runtime/scan_names.py after lake build on Darwin or Linux.
Uses Python 3, Clang and the runtime exported by CLEVER (default .lake/build/bin/clever).

Build with ASan and UBSan (default), --mode optimized or --mode thread.
Compare all names and types
against Python's filesystem enumeration. The temporary fixture and build are
isolated per invocation. Set CC to override the compiler.
"""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def list_entry(path):
    kind = 3 if path.is_symlink() else 2 if path.is_dir() else 1 if path.is_file() else 4
    return f"{kind} {path.name}"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("optimized", "sanitized", "thread"), default="sanitized")
    mode = parser.parse_args().mode
    flags = {
        "optimized": ["-O3"],
        "sanitized": ["-O1", "-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"],
        "thread": ["-O1", "-g", "-fsanitize=thread"],
    }[mode]
    repo = Path(__file__).resolve().parents[2]
    with tempfile.TemporaryDirectory(prefix="clever-scan-names-") as tmp:
        root = Path(tmp).resolve()
        binary = root / "test_scan_names"
        runtime = root / "runtime"
        subprocess.run([os.environ.get("CLEVER", ".lake/build/bin/clever"),
                        "runtime", runtime], check=True, cwd=repo)
        subprocess.run([
            os.environ.get("CC", "clang"), "-std=c11", "-Wall", "-Wextra",
            "-Werror", "-I", runtime, *flags, "tests/runtime/test_scan_names.c",
            "runtime/clever_rt.c", "-o", binary, "-lpthread",
        ], check=True, cwd=repo)
        (root / "empty").mkdir()
        (root / "link").symlink_to("missing")
        (root / "denied").mkdir(mode=0)
        wide = root / "wide"
        wide.mkdir()
        for i in range(2500):
            (wide / (str(i) + "x" * (i % 232))).touch()
        (wide / "sub").mkdir()
        (wide / "payload").write_bytes(b"data" * 32768)
        os.link(wide / "payload", wide / "hard")
        os.mkfifo(wide / "pipe")
        (wide / "live").symlink_to("payload")
        (wide / "stray").symlink_to("missing")
        for name in ("a b", ".hidden", "دبي.rs"):
            (wide / name).touch()
        expected = sorted(list_entry(p) for p in wide.iterdir())
        env = dict(os.environ, CLEVER_ROOT=str(root),
                   ASAN_OPTIONS="detect_leaks=0:halt_on_error=1")
        for cap in (4096, 4097, 8192, 16384, 32768, 65536, 131072):
            result = subprocess.run([binary, str(cap)], env=env, check=True,
                                    stdout=subprocess.PIPE, encoding="utf-8")
            actual = sorted(result.stdout.splitlines())
            if actual != expected:
                raise ValueError(f"buffer {cap} yielded {len(actual)} records "
                                 f"that differ from {len(expected)} expected records")
            print(f"ok: {mode}, {cap} bytes, {len(actual)} entries")


if __name__ == "__main__":
    main()
