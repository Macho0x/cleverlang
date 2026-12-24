#!/usr/bin/env python3
"""The committed crypto expectations are the ones the reference models print, in parallel.

For every tests/models/crypto/NAME_ref.py:

  * `expect` must print tests/crypto/NAME.expect, byte for byte;
  * `native` must print tests/crypto/NAME.native.expect, byte for byte;

and the constant tables of the sources must be the models' (`consts`): ed25519 prints the
CONSTANTS block of lib/crypto/src/ec/ed25519.clvr; sha256, sha512 and blake2b check theirs
and report by exit status.

Every check is one child process holding one token of the suite's core pool
(tools/jobserver.py). Run by hand (no pool) at most --jobs run at once (default:
CLEVER_JOBS, else the number of cores).

  python3 tests/crypto/check_refs.py [--jobs N] [--slowest N] [NAME ...]

Exits 1 if any check fails, after reporting every failure.
"""
import argparse
import concurrent.futures as cf
import glob
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import jobserver  # noqa: E402

MODELS = "tests/models/crypto"
ED25519 = "lib/crypto/src/ec/ed25519.clvr"
CONSTS = ("ed25519", "sha256", "sha512", "blake2b")
# the slowest models, started first so that none of them is left running alone at the end
SLOW = ("x448", "groth16", "vesta", "ecdsa", "bn254", "x25519")


def constants_block():
    """The lines of ed25519.clvr from `// BEGIN CONSTANTS` to `// END CONSTANTS`."""
    out, on = [], False
    with open(os.path.join(ROOT, ED25519), "rb") as f:
        for line in f:
            on = on or line.startswith(b"// BEGIN CONSTANTS")
            if on:
                out.append(line)
            if on and line.rstrip(b"\n") == b"// END CONSTANTS":
                on = False
    return b"".join(out)


def check(job):
    """(name, mode, seconds, None or what is wrong)"""
    name, mode = job
    ref = f"{MODELS}/{name}_ref.py"
    with jobserver.slot():
        t = time.monotonic()
        p = subprocess.run([sys.executable, ref, mode], cwd=ROOT, capture_output=True)
        dt = time.monotonic() - t
    err = p.stderr.decode(errors="replace").strip()
    if p.returncode != 0:
        return name, mode, dt, f"{ref} {mode} failed (exit {p.returncode})" + (f":\n{err}" if err else "")
    if mode == "consts":
        if name == "ed25519" and p.stdout != constants_block():
            return name, mode, dt, f"the CONSTANTS block of {ED25519} is out of date ({ref} consts)"
        return name, mode, dt, None
    want = f"tests/crypto/{name}.{'native.' if mode == 'native' else ''}expect"
    try:
        with open(os.path.join(ROOT, want), "rb") as f:
            same = f.read() == p.stdout
    except FileNotFoundError:
        return name, mode, dt, f"{want} is missing ({ref} {mode})"
    return name, mode, dt, None if same else f"{want} is out of date ({ref} {mode})"


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--jobs", type=int, default=int(os.environ.get("CLEVER_JOBS") or os.cpu_count() or 8))
    ap.add_argument("--slowest", type=int, default=0, help="print the N slowest checks")
    ap.add_argument("names", nargs="*", metavar="NAME")
    o = ap.parse_args(argv)
    names = sorted(os.path.basename(f)[:-len("_ref.py")] for f in glob.glob(os.path.join(ROOT, MODELS, "*_ref.py")))
    missing = sorted((set(o.names) | set(CONSTS)) - set(names))
    if missing or not names:
        print(f"no reference model in {MODELS} for: {' '.join(missing) or 'anything'}", file=sys.stderr)
        return 1
    names = [n for n in names if not o.names or n in o.names]
    jobs = [(n, m) for n in names for m in ("expect", "native")] + [(n, "consts") for n in CONSTS if n in names]
    jobs.sort(key=lambda j: (SLOW.index(j[0]) if j[0] in SLOW else len(SLOW), j[1] == "consts"))
    # with a pool the tokens are the bound; the threads only wait for one
    pooled = bool(os.environ.get(jobserver.ENV))
    t = time.monotonic()
    with cf.ThreadPoolExecutor(len(jobs) if pooled else max(1, o.jobs)) as ex:
        results = list(ex.map(check, jobs))
    bad = [r[3] for r in results if r[3]]
    for msg in bad:
        print(msg)
    for name, mode, dt, _ in sorted(results, key=lambda r: -r[2])[:o.slowest]:
        print(f"{dt:7.2f}s  {name} {mode}")
    print(f"{len(jobs) - len(bad)}/{len(jobs)} crypto reference checks ok ({time.monotonic() - t:.1f}s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
