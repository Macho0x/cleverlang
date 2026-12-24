#!/usr/bin/env python3
"""Known-answer tests for lib/crypto/sha256.clvr and sha512.clvr on the compiled targets.

Runs the complete NIST CAVP byte-oriented files in tests/vectors/nist-sha for each algorithm
(ShortMsg, LongMsg and the 100,000-hash Monte Carlo test), plus messages of every length
from 0 to three blocks checked against Python's hashlib, through

  * C:      `clever c` + clang -O2, and the same C with ASan + UBSan at -O1
  * C hw:   on arm64, the same C built for a CPU with the SHA2 and SHA512 extensions
            (-march=armv8.2-a+sha2+sha3), so the intrinsics are the instructions, and once
            more with -DCLEVER_NO_HW, so they are their reference bodies (SPEC-v1 §8.4);
            the build log must say which arm each build took
  * wasm:   `clever wasm` (the LLVM route) + Node

Each message goes through the one-shot export, the specification-style export, the
portable export (the scalar compression function the hardware path is checked against) and
the streaming exports cut five different ways (tests/crypto/sha2_kat.c, sha2_kat.mjs). The
interpreter, the Lean model and the reference wasm emitter are covered by tests/run.sh's
differential table on a subset (tests/crypto/sha256.expect, sha512.expect): they are too slow for the Monte
Carlo test.

The builds and runs of both algorithms go in parallel, each child process holding one token
of the suite's core pool (tools/jobserver.py); by hand, at most CLEVER_JOBS (default: the
number of cores) run at once. The report keeps its order.

  python3 tests/crypto/sha2_kat.py [sha256] [sha512] [--no-opt]

Exit 1 on any mismatch.
"""
import concurrent.futures as cf
import os
import platform
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "tests", "models", "crypto"))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import jobserver  # noqa: E402
import sha2_model  # noqa: E402

OUT = os.path.join(ROOT, "out", "crypto-kat")
# An arm64 CPU with the SHA2 and SHA512 extensions (Apple M1 and later have both).
HW_ARCH = ["-march=armv8.2-a+sha2+sha3"]


def sh(cmd, **kw):
    with jobserver.slot():
        p = subprocess.run(cmd, capture_output=True, text=True, **kw)
    return p.returncode, p.stdout.strip(), p.stderr.strip()


def vectors(alg):
    bits = alg.w * 8
    msgs = sha2_model.msg_vectors(f"SHA{bits}ShortMsg.rsp") + sha2_model.msg_vectors(f"SHA{bits}LongMsg.rsp")
    for n in range(3 * alg.block + 1):
        m = bytes((i * 167 + n * 13 + 5) & 0xFF for i in range(n))
        msgs.append((m, alg.hashlib(m).digest()))
    lines = [f"M {m.hex() or '-'} {md.hex()}" for m, md in msgs]
    seed, mds = sha2_model.monte_vectors(f"SHA{bits}Monte.rsp")
    assert len(mds) == 100
    lines.append("C " + seed.hex() + " " + " ".join(md.hex() for md in mds))
    return "\n".join(lines) + "\n", len(msgs)


def run_c(alg, tag, cfile, text, label, opt, arm):
    """Build the C file one way and run it on the vectors: (label, what it printed)."""
    name = alg.name
    cc = os.environ.get("CC", "clang")
    defs = [f"-DDLEN={alg.dlen}", f"-DCTXLEN={alg.ctx_len}", f"-DONESHOT={name}", f"-DSPEC={name}_spec",
            f"-DPORTABLE={name}_portable",
            f"-DINIT={name}_init", f"-DUPDATE={name}_update", f"-DFINAL={name}_final"]
    exe = os.path.join(OUT, f"{name}{tag}_{label.split()[-1].replace('+', '_').replace('-', '_')}")
    # with -DCLEVER_HW_REPORT the C file prints one `#pragma message` per intrinsic
    warn = ["-Wno-everything", "-W#pragma-messages", "-DCLEVER_HW_REPORT"] if arm else ["-w"]
    code, so, se = sh([cc, "-std=c11", *warn, *opt, *defs, os.path.join(HERE, "sha2_kat.c"), cfile, "-o", exe])
    if code == 0 and arm:
        took = sorted(set(l.split("clever hw: ", 1)[1].split(" [-W", 1)[0]
                          for l in se.splitlines() if "clever hw: " in l))
        if not took or any(f": {arm}" not in t for t in took):
            code, so, se = 1, "", f"the build took the wrong arm: {took}"
    if code == 0:
        code, so, se = sh([exe], input=text)
    return label, so if code == 0 else f"exit {code}: {so} {se[:300]}"


def run_wasm(alg, tag, clever, src, flags, vfile):
    wfile = os.path.join(OUT, f"{alg.name}{tag}.wasm")
    code, so, se = sh([clever, "wasm", src, *flags, "-o", wfile])
    if code == 0:
        code, so, se = sh([os.environ.get("NODE", "node"), os.path.join(HERE, "sha2_kat.mjs"), wfile, alg.name, vfile])
    return "wasm", so if code == 0 else f"exit {code}: {so} {se[:300]}"


def main(argv):
    flags = ["--no-opt"] if "--no-opt" in argv else []
    tag = "-noopt" if flags else ""
    names = [a for a in argv if not a.startswith("--")]
    clever = os.path.join(ROOT, ".lake", "build", "bin", "clever")
    os.makedirs(OUT, exist_ok=True)
    builds = [("c", ["-O2"], None),
              ("c ASan+UBSan", ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"], None)]
    if platform.machine() in ("arm64", "aarch64"):
        # (label, flags, the arm the CLEVER_HW_REPORT messages must name)
        builds += [("c hw", ["-O2", *HW_ARCH], "instructions"),
                   ("c no-hw", ["-O2", *HW_ARCH, "-DCLEVER_NO_HW"], "reference body")]

    # with a pool the tokens are the bound; the threads only wait for one
    pooled = bool(os.environ.get(jobserver.ENV))
    jobs = 16 if pooled else int(os.environ.get("CLEVER_JOBS") or os.cpu_count() or 8)
    runs = []
    with cf.ThreadPoolExecutor(max(1, jobs)) as ex:
        for alg in (sha2_model.Sha2(32), sha2_model.Sha2(64)):
            src = os.path.join(ROOT, "lib", "crypto", "src", "hash", alg.name + ".clvr")
            if (names and alg.name not in names) or not os.path.exists(src):
                continue
            text, nmsg = vectors(alg)
            vfile = os.path.join(OUT, alg.name + ".vectors")
            with open(vfile, "w") as f:
                f.write(text)
            cfile = os.path.join(OUT, f"{alg.name}{tag}.c")
            wasm = ex.submit(run_wasm, alg, tag, clever, src, flags, vfile)
            emit = ex.submit(sh, [clever, "c", src, *flags, "-o", cfile])
            runs.append((alg, nmsg, text, cfile, emit, wasm))
        reports = []
        for alg, nmsg, text, cfile, emit, wasm in runs:
            code, _, se = emit.result()
            cs = [ex.submit(run_c, alg, tag, cfile, text, *b) for b in builds] if code == 0 else []
            reports.append((alg, nmsg, [] if code == 0 else [("c", f"clever c: {se}")], [*cs, wasm]))
        bad = 0
        for alg, nmsg, results, futures in reports:
            want = f"ok {nmsg} 100"
            for label, got in results + [f.result() for f in futures]:
                good = got == want
                bad |= not good
                print(f"{alg.name:<7} {label:<13} {'ok' if good else 'FAIL'}  "
                      f"{nmsg} messages x 8 ways, 100 Monte Carlo checkpoints" + ("" if good else f"  [{got}]"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
