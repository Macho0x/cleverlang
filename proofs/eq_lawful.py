#!/usr/bin/env python3
"""Proof check for `Eq.lawful` and the `Eq` laws proven in the Lean model (SPEC-v3 §3.4).

  1. `clever prove tests/cases/derive_eq_lawful.clvr` must report: every `Eq.lawful<T>` and every `Eq`
     law of the derived impls, the hand-written `Pair` impl and the signed integers `proven`
     (Lean, axiom audit: no axiom beyond propext, Classical.choice, Quot.sound); the
     unsigned integers' and `Bool`'s `Eq` laws `proven (clever kernel)`; the laws of the
     `Loose` impl (not equality) and every `Ord` law of a derived or hand-written impl
     `unproven`; the `Ord` laws of the prelude impls (`Bool` and the integers) `proven
     (clever kernel)` (the data kernel, SPEC-v3 §9.7), those of `Bytes` and `String` `proven`.
  2. Mutants: a one-token bug in the `Pair` impl, which claims the derived proofs
     (`clever_eq_laws`), must make a law fail (skip with --no-mutants).

  python3 proofs/eq_lawful.py [--no-mutants]
"""
import concurrent.futures as cf
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "tests", "cases", "derive_eq_lawful.clvr")
OUT = os.path.join(ROOT, "out", "eq-proofs")
CLEVER = os.path.join(ROOT, ".lake", "build", "bin", "clever")
KERNEL = "proven (clever kernel)"
UNSIGNED = ["Bool", "U8", "U16", "U32", "U64", "U128"]
SIGNED = ["I8", "I16", "I32", "I64", "I128"]
TEXT = ["Bytes", "String"]

MUTANTS = [
    ("this.lo == other.lo && this.hi == other.hi", "this.lo == other.lo"),          # not equality
    ("this.lo == other.lo && this.hi == other.hi", "this.lo == other.lo && this.hi != other.hi"),
    ("this.lo == other.lo && this.hi == other.hi", "this.lo == other.lo || this.hi == other.hi"),
]


def expected(name):
    head = name[name.index("<") + 1:-1]
    if name.startswith("Ord.") and head in UNSIGNED + SIGNED:
        return KERNEL
    if head in TEXT:
        return "proven"
    if name.startswith("Ord.") or head == "Loose":
        return "unproven"
    if head in UNSIGNED and not name.startswith("Eq.lawful"):
        return KERNEL
    return "proven"


def prove(src, tag):
    man = os.path.join(OUT, tag + ".proofs.json")
    p = subprocess.run([CLEVER, "prove", src, "--all-deps", "-o", man, "--cache", os.path.join(OUT, "cache-" + tag)],
                       capture_output=True, text=True, cwd=ROOT)
    if p.returncode not in (0, 4) or not os.path.exists(man):
        return f"clever prove exit {p.returncode}: {(p.stderr or p.stdout).strip()[:400]}"
    return {l["name"]: l["status"] for l in json.load(open(man))["laws"]}


def mutant(k, old, new):
    text = open(SRC).read()
    if text.count(old) != 1:
        return f"mutant {k}: `{old}` occurs {text.count(old)} times, expected once"
    d = os.path.join(OUT, f"mutant{k}")
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, "derive_eq_lawful.clvr")
    open(path, "w").write(text.replace(old, new))
    got = prove(path, f"mutant{k}")
    if isinstance(got, str):
        return f"mutant {k}: {got}"
    if "failed" not in got.values():
        return f"mutant {k} (`{new}`) survives: every law still checks"
    return None


def main(argv):
    os.makedirs(OUT, exist_ok=True)
    got = prove(SRC, "eq_lawful")
    if isinstance(got, str):
        print(f"eq_lawful: FAIL: {got}")
        return 1
    bad = 0
    lawful = [n for n in got if n.startswith("Eq.lawful<")]
    want_lawful = ["Point", "Shape", "Scene", "Empty", "Pair", "I8", "I16", "I32", "I64", "I128"]
    if sorted(lawful) != sorted(f"Eq.lawful<{t}>" for t in want_lawful):
        bad = 1
        print(f"eq_lawful: FAIL: Eq.lawful stated for {sorted(lawful)}")
    for n, s in sorted(got.items()):
        if s != expected(n):
            bad = 1
            print(f"eq_lawful: FAIL: {n} is `{s}`, expected `{expected(n)}`")
    if not bad:
        n = sum(1 for s in got.values() if s == "proven")
        print(f"eq_lawful: ok  {n} laws proven by Lean ({len(lawful)} Eq.lawful), "
              f"{sum(1 for s in got.values() if s == KERNEL)} by the Clever kernel, "
              f"{sum(1 for s in got.values() if s == 'unproven')} unproven as expected")
    if "--no-mutants" not in argv:
        with cf.ThreadPoolExecutor(3) as pool:
            res = list(pool.map(lambda a: mutant(*a), [(k, o, n) for k, (o, n) in enumerate(MUTANTS)]))
        for r in res:
            if r:
                bad = 1
                print(f"eq_lawful: FAIL: {r}")
        print(f"eq_lawful: {'ok ' if not any(res) else 'FAIL'} {sum(1 for r in res if not r)}/{len(res)} mutants break a proof")
    return bad


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
