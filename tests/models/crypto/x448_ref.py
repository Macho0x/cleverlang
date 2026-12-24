#!/usr/bin/env python3
"""Expected values for lib/crypto/x448.clvr (SPEC-v1 §1.2 rule 5: never from Clever).

lib/crypto/x448.clvr instantiates the curve kit's generic Montgomery ladder
(lib/crypto/montcurve.clvr) for X448 and, as a second instance, X25519.

Sources:
  * RFC 7748 §5.2: the two X448 function vectors and the X448 iteration after 1 and 1000
    steps; §6.2: the X448 Diffie-Hellman example (both public keys and the shared secret);
  * RFC 7748 §5.2 and §6.1, the X25519 vectors (in tests/models/crypto/x25519_ref.py), for the
    generic X25519 instance;
  * Project Wycheproof x448_test.json (tests/vectors/crypto, 510 cases) and
    x25519_test.json: every case with a 56-byte (32-byte) public key. The 12 X448 cases
    whose public key is 57 bytes long (all `invalid`, PublicKeyTooLong) cannot be passed
    to an export that takes `&Array<U8, 56>` and are not called. The `acceptable` cases
    (twist points, low-order points, non-canonical u) have the answer RFC 7748 computes;
  * edge cases of our own (u = 0, 1, p - 1, p, p + 1, 2^448 - 1, ...), answered by the model.
The model is the pseudocode of RFC 7748 §5 on Python integers. The script refuses to print
anything unless the model reproduces every published vector.

  python3 tests/models/crypto/x448_ref.py expect   # tests/crypto/x448.expect (all targets)
  python3 tests/models/crypto/x448_ref.py native   # tests/crypto/x448.native.expect (C, wasm)
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
CRYPTO = os.path.join(ROOT, "tests", "crypto")
VECTORS = os.path.join(ROOT, "tests", "vectors", "crypto")
sys.path.insert(0, HERE)
import x25519_ref  # noqa: E402  (the X25519 model and vectors)

P = 2**448 - 2**224 - 1
A24 = 39081


def x448(k: bytes, u: bytes) -> bytes:
    kn = int.from_bytes(k, "little")
    kn &= ~3 & (2**448 - 1)
    kn |= 1 << 447
    x1 = int.from_bytes(u, "little") % P
    x2, z2, x3, z3, swap = 1, 0, x1, 1, 0
    for t in reversed(range(448)):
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
    return (x2 * pow(z2, P - 2, P) % P).to_bytes(56, "little")


def iterate(n: int) -> bytes:
    k = u = (5).to_bytes(56, "little")
    for _ in range(n):
        k, u = x448(k, u), k
    return k


H = bytes.fromhex
RFC_5_2 = [  # (scalar, u, output)
    (H("3d262fddf9ec8e88495266fea19a34d28882acef045104d0d1aae121"
       "700a779c984c24f8cdd78fbff44943eba368f54b29259a4f1c600ad3"),
     H("06fce640fa3487bfda5f6cf2d5263f8aad88334cbd07437f020f08f9"
       "814dc031ddbdc38c19c6da2583fa5429db94ada18aa7a7fb4ef8a086"),
     H("ce3e4ff95a60dc6697da1db1d85e6afbdf79b50a2412d7546d5f239f"
       "e14fbaadeb445fc66a01b0779d98223961111e21766282f73dd96b6f")),
    (H("203d494428b8399352665ddca42f9de8fef600908e0d461cb021f8c5"
       "38345dd77c3e4806e25f46d3315c44e0a5b4371282dd2c8d5be3095f"),
     H("0fbcc2f993cd56d3305b0b7d9e55d4c1a8fb5dbb52f8e9a1e9b6201b"
       "165d015894e56c4d3570bee52fe205e28a78b91cdfbde71ce8d157db"),
     H("884a02576239ff7a2f2f63b2db6a9ff37047ac13568e1e30fe63c4a7"
       "ad1b3ee3a5700df34321d62077e63633c575c1c954514e99da7c179d")),
]
RFC_ITER = {1: H("3f482c8a9f19b01e6c46ee9711d9dc14fd4bf67af30765c2ae2b846a"
                 "4d23a8cd0db897086239492caf350b51f833868b9bc2b3bca9cf4113"),
            1000: H("aa3b4749d55b9daf1e5b00288826c467274ce3ebbdd5c17b975e09d4"
                    "af6c67cf10d087202db88286e2b79fceea3ec353ef54faa26e219f38")}
RFC_6_2 = dict(
    a=H("9a8f4925d1519f5775cf46b04b5800d4ee9ee8bae8bc5565d498c28d"
        "d9c9baf574a9419744897391006382a6f127ab1d9ac2d8c0a598726b"),
    A=H("9b08f7cc31b7e3e67d22d5aea121074a273bd2b83de09c63faa73d2c"
        "22c5d9bbc836647241d953d40c5b12da88120d53177f80e532c41fa0"),
    b=H("1c306a7ac2a0e2e0990b294470cba339e6453772b075811d8fad0d1d"
        "6927c120bb5ee8972b0d3e21374c9c921b09d1b0366f10b65173992d"),
    B=H("3eb7a829b0cd20f5bcfc0b599b6feccf6da4627107bdb0d4f345b430"
        "27d8b972fc3e34fb4232a13ca706dcb57aec3dae07bdc1c67bf33609"),
    K=H("07fff4181ac6cc95ec1c16a94a0f74d12da232ce40a77552281d282b"
        "b60c0b56fd2464c335543936521c24403085d59a449a5037514a879d"))
FIVE = (5).to_bytes(56, "little")


def wycheproof():
    """[(tcId, private, public, shared)] of every case with a 56-byte public key."""
    doc = json.load(open(os.path.join(VECTORS, "x448_test.json")))
    out = []
    for g in doc["testGroups"]:
        for t in g["tests"]:
            if len(t["public"]) == 112:
                assert t["result"] in ("valid", "acceptable")
                out.append((t["tcId"], H(t["private"]), H(t["public"]), H(t["shared"])))
            else:
                assert t["result"] == "invalid" and "PublicKeyTooLong" in t["flags"]
    return out


def edge_inputs():
    us = [0, 1, 2, 5, P - 1, P, P + 1, P + 5, 2**448 - 1, 2**224, 2**224 - 1, 2**447,
          2**447 + 5, 2**384 - 1]
    ks = [bytes(56), bytes([255] * 56), RFC_6_2["a"], bytes(range(56))]
    return [(k, u.to_bytes(56, "little")) for u in us for k in ks]


def check_model():
    for k, u, want in RFC_5_2:
        assert x448(k, u) == want, "RFC 7748 §5.2 function vector"
    for n, want in RFC_ITER.items():
        assert iterate(n) == want, f"RFC 7748 §5.2 iteration {n}"
    assert x448(RFC_6_2["a"], FIVE) == RFC_6_2["A"] and x448(RFC_6_2["b"], FIVE) == RFC_6_2["B"]
    assert x448(RFC_6_2["a"], RFC_6_2["B"]) == RFC_6_2["K"] == x448(RFC_6_2["b"], RFC_6_2["A"])
    for tc, k, u, want in wycheproof():
        assert x448(k, u) == want, f"Wycheproof tcId {tc}"
    x25519_ref.check_model()


def arr(b: bytes) -> str:
    return "[" + ",".join(str(x) for x in b) + "]"


def show(b: bytes) -> str:
    return "[" + ", ".join(str(x) for x in b) + "]"


Z56 = arr(bytes(56))
Z32 = arr(bytes(32))


def call(k, u, want):
    return f">>> x448 {Z56} {arr(k)} {arr(u)}\n()\nout = {show(want)}"


def call25519(k, u, want):
    return f">>> x25519_generic {Z32} {arr(k)} {arr(u)}\n()\nout = {show(want)}"


def expect():
    """The calls every target runs (the interpreter takes about half a second per X448)."""
    lines = [call(k, u, want) for k, u, want in RFC_5_2]
    lines.append(call(RFC_6_2["a"], FIVE, RFC_6_2["A"]))
    lines.append(call(RFC_6_2["a"], RFC_6_2["B"], RFC_6_2["K"]))
    lines.append(call(RFC_6_2["b"], RFC_6_2["A"], RFC_6_2["K"]))
    lines.append(f">>> x448_iter {Z56} 0\n()\nout = {show(FIVE)}")
    lines.append(f">>> x448_iter {Z56} 1\n()\nout = {show(RFC_ITER[1])}")
    for k, u in edge_inputs()[::9]:
        lines.append(call(k, u, x448(k, u)))
    for k, u, want in x25519_ref.RFC_5_2:
        lines.append(call25519(k, u, want))
    r = x25519_ref.RFC_6_1
    lines.append(call25519(r["a"], r["B"], r["K"]))
    return "\n".join(lines) + "\n"


def native():
    """The calls only compiled targets run: every Wycheproof case of both curves, every
    edge case and the 1000-step X448 iteration."""
    lines = [call(k, u, want) for _, k, u, want in wycheproof()]
    lines += [call(k, u, x448(k, u)) for k, u in edge_inputs()]
    lines.append(f">>> x448_iter {Z56} 1000\n()\nout = {show(RFC_ITER[1000])}")
    lines += [call25519(k, u, want) for _, k, u, want in x25519_ref.wycheproof()]
    lines += [call25519(k, u, x25519_ref.x25519(k, u)) for k, u in x25519_ref.edge_inputs()]
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else ""
    if mode not in ("expect", "native"):
        sys.exit(__doc__)
    check_model()
    sys.stdout.write(expect() if mode == "expect" else native())
