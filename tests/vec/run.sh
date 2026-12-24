#!/usr/bin/env bash
# tests/vec/check.py with its independent parts run at once, each in its own directory under
# out/vec: native C, direct LLVM, wasm, and the reference evaluator and Lean model over shards
# of the cases (their time grows faster than the number of cases in one model). Every case
# still runs, against the whole program. Each part holds one token of the suite's core pool
# (tools/jobserver.py); run by hand, at most CLEVER_JOBS parts (default: the cores, up to 8).
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
export CLEVER_TV=strict
exec python3 - <<'PY'
import contextlib
import io
import multiprocessing
import os
import sys

sys.path[:0] = ["tests/vec", "tools"]
import check
import jobserver

SHARDS = 16
base = check.OUT
ctx = multiprocessing.get_context("fork")  # the parts share the generated cases
parts = []


def later(name, fn):
    return lambda *args: parts.append((name, fn, args))


def models(src, cases, fn=check.check_models):
    parts.extend((f"model{k}", fn, (src, cases[k::SHARDS])) for k in range(SHARDS) if cases[k::SHARDS])


def part(name, fn, args, done):
    try:
        with jobserver.slot():
            check.OUT = base / name
            check.OUT.mkdir(parents=True, exist_ok=True)
            fn(*args)
    finally:
        done.release()


# check.main writes the program, checks the diagnostics and hands its parts over; what it
# prints at its end is held back until they have passed
check.check_wasm = later("wasm", check.check_wasm)
check.check_native = later("native", check.check_native)
check.check_llvm = later("llvm", check.check_llvm)
check.check_models = models
summary = io.StringIO()
with jobserver.slot(), contextlib.redirect_stdout(summary):
    check.main()

pooled = bool(os.environ.get(jobserver.ENV))  # then the tokens are the bound
jobs = len(parts) if pooled else int(os.environ.get("CLEVER_JOBS") or min(8, os.cpu_count() or 2))
free = ctx.Semaphore(max(1, jobs))
running = []
for name, fn, args in sorted(parts, key=lambda p: p[0] != "wasm"):  # the longest part first
    free.acquire()
    p = ctx.Process(target=part, args=(name, fn, args, free), name=name)
    p.start()
    running.append(p)
for p in running:
    p.join()
failed = [p.name for p in running if p.exitcode]
if failed:
    sys.exit(f"tests/vec: FAILED: {', '.join(failed)}")
sys.stdout.write(summary.getvalue())
PY
