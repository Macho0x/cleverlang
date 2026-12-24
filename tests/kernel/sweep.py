#!/usr/bin/env python3
"""Run `clever kernel diff` or `clever kernel rec-diff` on many programs in parallel
(tests/kernel/run.sh, sections 6 and 7) and add up their summary lines.

  python3 tests/kernel/sweep.py diff|rec-diff CLEVER [--timeout S] [--n N] [--jobs J] FILE...

A program the translation does not cover exits nonzero without a mismatch: it is left out,
as before. A MISMATCH (or, for rec-diff, a signature that does not type-check) fails the
sweep, and its output is printed. Exit 1 on any failure."""
import argparse
import concurrent.futures as cf
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "tools"))
import jobserver  # noqa: E402

# The programs that take longest, longest first. They start first, so that none is left
# running alone at the end. Only the order depends on this list: every file given runs.
SLOW = """plain_sort std_collections std_json montfield bn254_fixed_pairing heap_map_edges
  std_hashmap ecdsa heap_map derive_json_opt_record derive_json_generic_heap std_strings
  heap_map_tree heap_elem_records bn254_sparse_cyclotomic heap_elem_strings
  heap_generic_borrow_share heap_sort_memory std_hash groth16 bn254 bls12381 map_set_fields
  vesta-sqrt vesta pasta std_path collections gpu_msm fix1_module_names poseidon2 strings
  heap_map_keys std_hashmap_share w2_rt_stdlib""".split()
RANK = {name: i for i, name in enumerate(SLOW)}


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["diff", "rec-diff"])
    ap.add_argument("clever")
    ap.add_argument("files", nargs="+")
    ap.add_argument("--timeout", type=float, default=None)
    ap.add_argument("--n", type=int, default=None)
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    o = ap.parse_args(argv)
    bad_re = re.compile(r"MISMATCH" if o.mode == "diff" else r"MISMATCH|does not type-check")

    def one(f):
        cmd = [o.clever, "kernel", o.mode, f] + (["--n", str(o.n)] if o.n else [])
        try:
            with jobserver.slot():  # a core shared with the other sections (tests/run.sh)
                p = subprocess.run(cmd, capture_output=True, text=True, timeout=o.timeout)
            out, code = p.stdout + p.stderr, p.returncode
        except subprocess.TimeoutExpired as e:
            out = (e.stdout or b"").decode(errors="replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
            code = -1
        return f, code, out

    files = [f for f in o.files if not os.path.basename(f).startswith("err_")]
    files.sort(key=lambda f: RANK.get(os.path.basename(f).removesuffix(".clvr"), len(RANK)))
    funs = calls = large = undescribed = 0
    timeouts = []
    bad = []
    with cf.ThreadPoolExecutor(max(1, o.jobs)) as ex:
        for f, code, out in ex.map(one, files):
            if code == -1:
                timeouts.append(f)
            if code != 0:
                if bad_re.search(out):
                    bad.append((f, out))
                continue
            m = re.search(r": (\d+) functions, (\d+) calls", out.strip().splitlines()[-1] if out.strip() else "")
            if m:
                funs += int(m.group(1))
                calls += int(m.group(2))
                ml = re.search(r"(\d+) too large", out)
                large += int(ml.group(1)) if ml else 0
            m = re.search(r"CoreSem: \d+ mismatches, (\d+) not described", out)
            if m:
                undescribed += int(m.group(1))
    for f, out in bad:
        print("\n".join(l[:400] for l in out.splitlines()[:20]))
    tl = f", {large} refused as too large" if o.mode == "rec-diff" else ""
    extra = f"; CoreSem as well, {undescribed} calls it does not describe" if o.mode == "diff" else ""
    cut = f", {len(timeouts)} cut by the timeout ({' '.join(timeouts)})" if timeouts else ""
    print(f"{len(files)} programs, {funs} function translations, {calls} calls, {len(bad)} with mismatches{tl}{extra}{cut}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
