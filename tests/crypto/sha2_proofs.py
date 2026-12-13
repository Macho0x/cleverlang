#!/usr/bin/env python3
"""Proof check for the laws in lib/crypto/sha256.clvr, sha512.clvr, mlkem768.clvr and
chacha20poly1305.clvr.

For each file:
  1. `clever prove` must report exactly the statuses in EXPECTED below: `proven (clever
     kernel)` for `proof by bv` (Clever's kernel checks an LRAT certificate, SPEC-v3 §9);
     `proven` for `proof by lean:` (Lean's kernel on the model `clever lean` emits, then the
     axiom audit of tools/proof_audit.lean: no axiom beyond propext, Classical.choice and
     Quot.sound);
     `unproven` laws have no proof text and are listed in docs/guides/PROOF_STATUS.md as tested only.
  2. Mutants: one-token bugs planted in the optimized code must each make a law fail, so
     the laws do constrain the code (skip with --no-mutants).

  python3 tests/crypto/sha2_proofs.py [sha256] [sha512] [mlkem768] [chacha20poly1305] [--no-mutants]

Exit 1 on any difference.
"""
import concurrent.futures as cf
import json
import os
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, "out", "crypto-proofs")
CLEVER = os.path.join(ROOT, ".lake", "build", "bin", "clever")

KERNEL = "proven (clever kernel)"  # `proof by bv`, checked by Clever's kernel (SPEC-v3 §9)
PIECES = ["ch_spec", "maj_spec", "bigSigma0_spec", "bigSigma1_spec", "smallSigma0_spec",
          "smallSigma1_spec", "schedule_spec"]
EXPECTED = {
    "sha256": {**{n: KERNEL for n in PIECES}, "round.ensures.0": "proven",
               "compress_spec": "proven", "compressHw_spec": "proven"},
    "sha512": {**{n: KERNEL for n in PIECES}, "round.ensures.0": "proven",
               "compress_spec": "proven", "compressHw_spec": "proven"},
    "mlkem768": {**{n: KERNEL for n in ["fqCsub_spec", "fqBarrett_spec", "compress10_spec",
                                        "compress4_spec", "compress1_spec"]},
                 "fqShoup_spec": "proven", "fqMontRed_spec": "proven"},
    # rot8_is_rotl: Lean against the model (vectors are outside the kernel fragment)
    "chacha20poly1305": {"poly_fold": KERNEL, "clamp_s1": KERNEL, "rot8_is_rotl": "proven"},
}
# (text in the source, replacement): each must occur exactly once and break a proof
MUTANTS = {
    "chacha20poly1305": [
        # rot8's byte shuffle with two bytes of lane 2 swapped (rot8_is_rotl reads lane 2)
        ("    11,\n    8,\n    9,\n    10,\n", "    11,\n    9,\n    8,\n    10,\n"),
    ],
    "sha256": [
        ("z ^ (x & (y ^ z))", "z ^ (x | (y ^ z))"),
        ("(x & y) | (z & (x | y))", "(x & y) | (z & (x & y))"),
        ("rotr(x, 2) ^ rotr(x, 13)", "rotr(x, 2) ^ rotr(x, 14)"),
        ("rotr(x, 6) ^ rotr(x, 11)", "rotr(x, 7) ^ rotr(x, 11)"),
        ("rotr(x, 18) ^ (x >> 3)", "rotr(x, 18) ^ (x >> 4)"),
        ("rotr(x, 19) ^ (x >> 10)", "rotr(x, 19) ^ rotr(x, 10)"),
        ("w16 +% smallSigma0(w15)", "w16 +% smallSigma0(w16)"),
        ("(d +% t1, t1 +% t2)", "(d +% t2, t1 +% t2)"),
        # the loop structure of `compress` (compress_spec): a wrong window word, the
        # schedule starting a pass late, a round fed the wrong constant
        ("schedule(w[(s + 14) & 15], w[(s + 9) & 15]", "schedule(w[(s + 13) & 15], w[(s + 9) & 15]"),
        ("    if (i >= 2) {", "    if (i >= 3) {"),
        ("K[t + 5] +% w[(t + 5) & 15]", "K[t + 4] +% w[(t + 5) & 15]"),
        # the hardware path (compressHw_spec): a constant block a round late, the schedule fed
        # the wrong vector, the second state half added to the wrong vector
        ("w1 +% Vec<U32, 4>.load(K, t + 4)", "w1 +% Vec<U32, 4>.load(K, t + 8)"),
        ("w1 = sha256Sched4(w1, w2, w3, w0)", "w1 = sha256Sched4(w1, w2, w0, w3)"),
        ("(efgh0 +% efgh).store(st, 4)", "(efgh0 +% abcd).store(st, 4)"),
    ],
    "sha512": [
        ("z ^ (x & (y ^ z))", "z ^ (x | (y ^ z))"),
        ("(x & y) | (z & (x | y))", "(x & y) | (z & (x & y))"),
        ("rotr(x, 28) ^ rotr(x, 34)", "rotr(x, 28) ^ rotr(x, 35)"),
        ("rotr(x, 14) ^ rotr(x, 18)", "rotr(x, 15) ^ rotr(x, 18)"),
        ("rotr(x, 8) ^ (x >> 7)", "rotr(x, 8) ^ (x >> 6)"),
        ("rotr(x, 61) ^ (x >> 6)", "rotr(x, 61) ^ rotr(x, 6)"),
        ("w16 +% smallSigma0(w15)", "w16 +% smallSigma0(w16)"),
        ("(d +% t1, t1 +% t2)", "(d +% t2, t1 +% t2)"),
        # the loop structure of `compress` (compress_spec): a wrong window word, the
        # schedule starting a pass late, a round fed the wrong constant
        ("schedule(w[(s + 14) & 15], w[(s + 9) & 15]", "schedule(w[(s + 13) & 15], w[(s + 9) & 15]"),
        ("    if (i >= 2) {", "    if (i >= 3) {"),
        ("K[t + 5] +% w[(t + 5) & 15]", "K[t + 4] +% w[(t + 5) & 15]"),
        # the hardware path (compressHw_spec), likewise
        ("w1 +% Vec<U64, 2>.load(K, t + 2)", "w1 +% Vec<U64, 2>.load(K, t + 4)"),
        ("w3 = sha512Sched2(w3, w4, w7, w0, w2)", "w3 = sha512Sched2(w3, w4, w7, w0, w1)"),
        ("(gh0 +% gh).store(st, 6)", "(gh0 +% ef).store(st, 6)"),
    ],
    "mlkem768": [
        ("t +% (MLKEM_Q & (0u16 -% (t >> 15)))", "t +% (MLKEM_2Q & (0u16 -% (t >> 15)))"),
        ("a *% w -% t *% MLKEM_Q", "a *% w -% t *% MLKEM_2Q"),
        ("val t = ((x.toU32() * 19) >> 16)", "val t = ((x.toU32() * 20) >> 16)"),
        ("x.truncU16() *% MLKEM_QINV_NEG", "x.truncU16() *% MLKEM_Q"),
        ("+ 1665) * 1290167)", "+ 1665) * 1290168)"),
        ("((x.toU64() << 4) + 1665)", "((x.toU64() << 4) + 1664)"),
        ("((x.toU64() << 1) + 1665)", "((x.toU64() << 1) + 1664)"),
    ],
}


def prove(src, tag):
    """{law: status} from `clever prove`, or an error string."""
    man = os.path.join(OUT, tag + ".proofs.json")
    p = subprocess.run([CLEVER, "prove", src, "-o", man, "--cache", os.path.join(OUT, "cache-" + tag)],
                       capture_output=True, text=True, cwd=ROOT)
    if p.returncode not in (0, 4) or not os.path.exists(man):
        return f"clever prove exit {p.returncode}: {(p.stderr or p.stdout).strip()[:400]}"
    return {l["name"]: l["status"] for l in json.load(open(man))["laws"]}


def crypto_src_path(name):
    for root, _, files in os.walk(os.path.join(ROOT, "lib", "crypto", "src")):
        if name + ".clvr" in files:
            return os.path.join(root, name + ".clvr")
    return os.path.join(ROOT, "lib", "crypto", "src", name + ".clvr")


def mutant(name, k, old, new):
    orig = crypto_src_path(name)
    text = open(orig).read()
    if text.count(old) != 1:
        return f"mutant {k}: `{old}` occurs {text.count(old)} times in the source, expected once"
    d = os.path.join(OUT, f"{name}-mutant{k}")
    if os.path.exists(d):
        shutil.rmtree(d)
    shutil.copytree(os.path.join(ROOT, "lib", "crypto"), d)
    rel = os.path.relpath(orig, os.path.join(ROOT, "lib", "crypto"))
    path = os.path.join(d, rel)
    open(path, "w").write(text.replace(old, new))
    got = prove(path, f"{name}-mutant{k}")
    if isinstance(got, str):
        return f"mutant {k}: {got}"
    if "failed" not in got.values():
        return f"mutant {k} (`{old}` -> `{new}`) survives: every law still checks"
    return None


def main(argv):
    names = [a for a in argv if not a.startswith("--")] or list(EXPECTED)
    os.makedirs(OUT, exist_ok=True)
    bad = 0
    for name in names:
        src = crypto_src_path(name)
        if not os.path.exists(src):
            continue
        got = prove(src, name)
        if got != EXPECTED[name]:
            bad = 1
            print(f"{name}: FAIL: law statuses differ from tests/crypto/sha2_proofs.py")
            print(f"  want {EXPECTED[name]}\n  got  {got}")
        else:
            n = sum(1 for s in got.values() if s == "proven")
            k = sum(1 for s in got.values() if s == KERNEL)
            print(f"{name}: ok  {n} laws proven by Lean (kernel axioms only), {k} by the Clever kernel, "
                  f"{len(got) - n - k} unproven as listed")
        if "--no-mutants" in argv:
            continue
        with cf.ThreadPoolExecutor(4) as pool:
            res = list(pool.map(lambda a: mutant(name, *a), [(k, o, n) for k, (o, n) in enumerate(MUTANTS[name])]))
        for r in res:
            if r:
                bad = 1
                print(f"{name}: FAIL: {r}")
        print(f"{name}: {'ok ' if not any(res) else 'FAIL'} {sum(1 for r in res if not r)}/{len(res)} mutants break a proof")
    return bad


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
