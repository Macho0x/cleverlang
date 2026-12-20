"""A reply must arrive before the next request, with the pipe still open."""
import os
from pathlib import Path
import select
import subprocess as sp
import time

ROOT = Path(__file__).resolve().parents[2]
os.chdir(ROOT)
CC = os.environ.get("CLEVER", ".lake/build/bin/clever")
SRC = "tests/io/read_some.clvr"
OUT = ROOT / "out/read-some"
OUT.mkdir(parents=True, exist_ok=True)


def exchange(name, cmd):
    print(name, flush=True)
    with sp.Popen(cmd, stdin=sp.PIPE, stdout=sp.PIPE, bufsize=0) as p:
        def expect(data):
            end = time.monotonic() + 10
            got = b""
            while len(got) < len(data):
                if not select.select([p.stdout], [], [], max(0, end - time.monotonic()))[0]:
                    raise TimeoutError(f"{name} blocked after {len(got)} bytes")
                block = p.stdout.read(len(data) - len(got))
                if not block:
                    break
                got += block
            assert got == data, (name, len(got), got[:50], data[:50])

        try:
            p.stdin.write(b"ping\n")
            expect(b"ping\n")
            p.stdin.write(b"a")
            assert not select.select([p.stdout], [], [], 0.2)[0], "exact read returned early"
            p.stdin.write(b"b!")
            expect(b"ab33\n")
            p.stdin.write(b"one\n\ntw")
            expect(b"one\n\n")
            p.stdin.write(b"o\n")
            expect(b"two\n")
            # One record spans refills and exceeds the writer's capacity.
            if name not in ("simulator", "spec"):
                record = b"x" * 65537 + b"\n"
                assert p.stdin.write(record) == len(record)
                expect(record)
            p.stdin.write(b"last")
            p.stdin.close()
            expect(b"last")
            assert p.wait(timeout=10) == 0 and p.stdout.read() == b""
        finally:
            if p.poll() is None:
                p.kill()


if __name__ == "__main__":
    exchange("simulator", [CC, "run", SRC, "main"])
    exchange("spec", [CC, "run", SRC, "main", "--interp=spec"])
    wasm = OUT / "pipe.wasm"
    sp.run([CC, "wasm", SRC, "-o", wasm], check=True)
    exchange("wasm", ["node", "tests/io/main.mjs", wasm])
    if os.environ.get("TEST_JIT"):
        exchange("jit", [CC, "run", "--jit", SRC])
    for target in ("host", "darwin-arm64", "linux-arm64", "linux-x86_64"):
        exe = OUT / target
        flags = [] if target == "host" else ["--llvm", "--cleverlibc", "--platform", target]
        sp.run([CC, "c", SRC, "--exe", "--release", *flags, "-o", exe], check=True)
        cmd = [exe]
        if target.startswith("linux"):
            arch = "arm64" if target.endswith("arm64") else "amd64"
            cmd = ["docker", "run", "--rm", "-i", "--platform", "linux/" + arch,
                   "-v", f"{OUT}:/work:ro", "alpine:3.22", "/work/" + target]
        exchange(target, cmd)
    print("open-pipe exchanges passed")
