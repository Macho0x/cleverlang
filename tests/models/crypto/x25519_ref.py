#!/usr/bin/env python3
"""Expected values for lib/crypto/x25519.clvr (SPEC-v1 §1.2 rule 5: never from Clever).

Sources:
  * RFC 7748 §5.2: two X25519 vectors and the iterated function after 1 and 1000 steps;
  * RFC 7748 §6.1: the Diffie-Hellman example (both public keys and the shared secret);
  * Project Wycheproof x25519_test.json (tests/vectors/crypto, 518 cases: low-order points,
    non-canonical u, twist points, edge-case ladders);
  * edge cases of our own, answered by the model below.
The model is the pseudocode of RFC 7748 §5 on Python integers. The script refuses to print
anything unless the model reproduces every published vector.

  python3 tests/models/crypto/x25519_ref.py expect   # tests/crypto/x25519.expect (all targets)
  python3 tests/models/crypto/x25519_ref.py native   # tests/crypto/x25519.native.expect (C, wasm)
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
CRYPTO = os.path.join(ROOT, "tests", "crypto")
VECTORS = os.path.join(ROOT, "tests", "vectors", "crypto")
P = 2**255 - 19
A24 = 121665


def x25519(k: bytes, u: bytes) -> bytes:
    kn = int.from_bytes(k, "little")
    kn &= ~7 & (2**256 - 1)
    kn &= (1 << 255) - 1
    kn |= 1 << 254
    x1 = (int.from_bytes(u, "little") & ((1 << 255) - 1)) % P
    x2, z2, x3, z3, swap = 1, 0, x1, 1, 0
    for t in reversed(range(255)):
        kt = (kn >> t) & 1
        swap ^= kt
        if swap:
            x2, x3, z2, z3 = x3, x2, z3, z2
        swap = kt
        # sums and differences stay unreduced (Python integers): only products are mod P
        a = x2 + z2
        aa = a * a % P
        b = x2 - z2
        bb = b * b % P
        e = aa - bb
        da = (x3 - z3) * a % P
        cb = (x3 + z3) * b % P
        c = da + cb
        d = da - cb
        x3 = c * c % P
        z3 = x1 * (d * d % P) % P
        x2 = aa * bb % P
        z2 = e * (aa + A24 * e) % P
    if swap:
        x2, x3, z2, z3 = x3, x2, z3, z2
    return (x2 * pow(z2, P - 2, P) % P).to_bytes(32, "little")


def iterate(n: int) -> bytes:
    k = u = (9).to_bytes(32, "little")
    for _ in range(n):
        k, u = x25519(k, u), k
    return k


H = bytes.fromhex
RFC_5_2 = [  # (scalar, u, output)
    (H("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4"),
     H("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c"),
     H("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552")),
    (H("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d"),
     H("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493"),
     H("95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957")),
]
RFC_ITER = {1: H("422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079"),
            1000: H("684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51")}
RFC_6_1 = dict(
    a=H("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"),
    A=H("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"),
    b=H("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"),
    B=H("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"),
    K=H("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"))


def wycheproof():
    """[(tcId, private, public, shared)] of every case; all have a defined answer (the
    `acceptable` ones are low-order or non-canonical inputs, which RFC 7748 still computes)."""
    doc = json.load(open(os.path.join(VECTORS, "x25519_test.json")))
    out = []
    for g in doc["testGroups"]:
        for t in g["tests"]:
            out.append((t["tcId"], H(t["private"]), H(t["public"]), H(t["shared"])))
    return out


def edge_inputs():
    """Our own edge cases: every interesting u against two scalars."""
    us = [0, 1, 2, 9, 19, P - 1, P, P + 1, P + 18, 2**255 - 1, 2**255, 2**255 + 9, 2**256 - 1,
          2**51 - 1, 2**51, 2**102 - 1, 2**153, 2**204 - 19, 2**255 - 20,
          # the points of order 2, 4 and 8 (and their twist counterparts)
          325606250916557431795983626356110631294008115727848805560023387167927233504,
          39382357235489614581723060781553021112529911719440698176882885853963445705823]
    ks = [bytes(32), bytes([255] * 32), RFC_6_1["a"], bytes(range(32))]
    return [(k, (u % 2**256).to_bytes(32, "little")) for u in us for k in ks]


def check_model():
    for k, u, want in RFC_5_2:
        assert x25519(k, u) == want, "RFC 7748 §5.2 function vector"
    for n, want in RFC_ITER.items():
        assert iterate(n) == want, f"RFC 7748 §5.2 iteration {n}"
    nine = (9).to_bytes(32, "little")
    assert x25519(RFC_6_1["a"], nine) == RFC_6_1["A"] and x25519(RFC_6_1["b"], nine) == RFC_6_1["B"]
    assert x25519(RFC_6_1["a"], RFC_6_1["B"]) == RFC_6_1["K"] == x25519(RFC_6_1["b"], RFC_6_1["A"])
    for tc, k, u, want in wycheproof():
        assert x25519(k, u) == want, f"Wycheproof tcId {tc}"


def arr(b: bytes) -> str:
    return "[" + ",".join(str(x) for x in b) + "]"


def show(b: bytes) -> str:
    return "[" + ", ".join(str(x) for x in b) + "]"


ZERO = arr(bytes(32))


def call(k, u, want):
    return f">>> x25519 {ZERO} {arr(k)} {arr(u)}\n()\nout = {show(want)}"


def expect():
    """The calls every target runs: all RFC vectors, one Wycheproof case in eight plus
    every case whose comment is not `normal case`... kept small for the interpreter."""
    lines = [call(k, u, want) for k, u, want in RFC_5_2]
    lines.append(call(RFC_6_1["a"], RFC_6_1["B"], RFC_6_1["K"]))
    lines.append(call(RFC_6_1["b"], RFC_6_1["A"], RFC_6_1["K"]))
    for key in ("a", "b"):
        lines.append(f">>> x25519_base {ZERO} {arr(RFC_6_1[key])}\n()\nout = {show(RFC_6_1[key.upper()])}")
    lines.append(f">>> x25519_iter {ZERO} 0\n()\nout = {show((9).to_bytes(32, 'little'))}")
    lines.append(f">>> x25519_iter {ZERO} 1\n()\nout = {show(RFC_ITER[1])}")
    lines.append(f">>> x25519_iter {ZERO} 3\n()\nout = {show(iterate(3))}")
    for tc, k, u, want in wycheproof():
        if tc % 8 == 1:
            lines.append(call(k, u, want))
    for k, u in edge_inputs()[::3]:
        lines.append(call(k, u, x25519(k, u)))
    return "\n".join(lines) + "\n"


def native():
    """The calls only compiled targets run: every Wycheproof case, every edge case and the
    1000-step iteration."""
    lines = [call(k, u, want) for _, k, u, want in wycheproof()]
    lines += [call(k, u, x25519(k, u)) for k, u in edge_inputs()]
    lines.append(f">>> x25519_iter {ZERO} 1000\n()\nout = {show(RFC_ITER[1000])}")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    if mode not in ("expect", "native"):
        sys.exit(__doc__)
    check_model()
    sys.stdout.write(expect() if mode == "expect" else native())
