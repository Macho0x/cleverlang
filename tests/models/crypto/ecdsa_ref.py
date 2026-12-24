#!/usr/bin/env python3
"""Expected values for lib/crypto/ecdsa.clvr (SPEC-v1 §1.2 rule 5: never from Clever).

Sources (tests/vectors/crypto, Project Wycheproof `testvectors_v1/` at commit
d5f724a21e449bbf8f142e032a6bf86884f2851c, Apache-2.0, unmodified):
  * ecdsa_secp256k1_sha256_p1363_test.json, ecdsa_secp256r1_sha256_p1363_test.json,
    ecdsa_secp384r1_sha384_p1363_test.json: ECDSA verification, signatures as r || s;
  * ecdh_secp256r1_ecpoint_test.json, ecdh_secp384r1_ecpoint_test.json: ECDH with SEC 1
    point encodings of the peer's key.
The curve parameters are those of SEC 2 (secp256k1) and FIPS 186-4 §D.1.2 (P-256, P-384).
The model is textbook affine arithmetic on Python integers (chord and tangent, double and
add, Python's `pow` for inverses and square roots), SEC 1 §2.3.4 point decoding and SEC 1
§4.1.4 verification. The script refuses to print anything unless the model agrees with
every Wycheproof verdict (`acceptable` cases are answered by the model: this library
accepts compressed points). Message hashes are computed here with hashlib (they are inputs
of the exports, not results).

Inputs the exports cannot take are not called: signatures that are not 2 x the scalar size
(Wycheproof's `SignatureSize` cases, all invalid) and private keys wider than the scalar
size. Public keys longer than the uncompressed size are passed truncated with their real
length, which no encoding accepts.

  python3 tests/models/crypto/ecdsa_ref.py expect   # tests/crypto/ecdsa.expect (all targets)
  python3 tests/models/crypto/ecdsa_ref.py native   # tests/crypto/ecdsa.native.expect (C, wasm)
"""
import hashlib
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
CRYPTO = os.path.join(ROOT, "tests", "crypto")
VECTORS = os.path.join(ROOT, "tests", "vectors", "crypto")

CURVES = {
    "k256": dict(
        p=2**256 - 2**32 - 977,
        n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141, a=0, b=7,
        gx=0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        gy=0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
        size=32, ecdsa="ecdsa_secp256k1_sha256_p1363_test", ecdh=None, hash=hashlib.sha256),
    "p256": dict(
        p=2**256 - 2**224 + 2**192 + 2**96 - 1,
        n=0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551, a=-3,
        b=0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B,
        gx=0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
        gy=0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
        size=32, ecdsa="ecdsa_secp256r1_sha256_p1363_test",
        ecdh="ecdh_secp256r1_ecpoint_test", hash=hashlib.sha256),
    "p384": dict(
        p=2**384 - 2**128 - 2**96 + 2**32 - 1,
        n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973,
        a=-3,
        b=0xB3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF,
        gx=0xAA87CA22BE8B05378EB1C71EF320AD746E1D3B628BA79B9859F741E082542A385502F25DBF55296C3A545E3872760AB7,
        gy=0x3617DE4A96262C6F5D9E98BF9292DC29F8F41DBD289A147CE9DA3113B5F0B8C00A60B1CE1D7E819D7A431D7C90EA0E5F,
        size=48, ecdsa="ecdsa_secp384r1_sha384_p1363_test",
        ecdh="ecdh_secp384r1_ecpoint_test", hash=hashlib.sha384),
}


class Curve:
    def __init__(self, c):
        self.__dict__.update(c)
        self.a %= self.p
        self.G = (self.gx, self.gy)

    def on_curve(self, P):
        x, y = P
        return (y * y - x * x * x - self.a * x - self.b) % self.p == 0

    def add(self, P, Q):                 # None is the identity
        p = self.p
        if P is None:
            return Q
        if Q is None:
            return P
        if P[0] == Q[0]:
            if (P[1] + Q[1]) % p == 0:
                return None
            lam = (3 * P[0] * P[0] + self.a) * pow(2 * P[1], -1, p) % p
        else:
            lam = (Q[1] - P[1]) * pow(Q[0] - P[0], -1, p) % p
        x = (lam * lam - P[0] - Q[0]) % p
        return (x, (lam * (P[0] - x) - P[1]) % p)

    def mul(self, k, P):
        """[k] P by double-and-add in Jacobian coordinates (x = X / Z^2, y = Y / Z^3; Z = 0 is
        the identity): the point `add` gives, with one inversion instead of one a step."""
        if P is None or k == 0:
            return None
        p, a = self.p, self.a
        x, y = P
        X, Y, Z = x, y, 1
        for bit in bin(k)[3:]:
            if Z:                            # double
                YY, ZZ = Y * Y % p, Z * Z % p
                S = 4 * X * YY % p
                M = (3 * X * X + a * (ZZ * ZZ % p)) % p
                Z = 2 * Y * Z % p
                X = (M * M - 2 * S) % p
                Y = (M * (S - X) - 8 * YY * YY) % p
            if bit == "1":                   # add the affine P
                if not Z:
                    X, Y, Z = x, y, 1
                    continue
                ZZ = Z * Z % p
                H, R = (x * ZZ - X) % p, (y * (ZZ * Z % p) - Y) % p
                if not H:                    # the same x: leave it to `add`
                    T = self.add(self.affine(X, Y, Z), P)
                    X, Y, Z = (*T, 1) if T else (1, 1, 0)
                    continue
                HH = H * H % p
                V, HHH = X * HH % p, H * HH % p
                X = (R * R - HHH - 2 * V) % p
                Y = (R * (V - X) - Y * HHH) % p
                Z = Z * H % p
        return self.affine(X, Y, Z) if Z else None

    def affine(self, X, Y, Z):
        p = self.p
        zi = pow(Z, -1, p)
        zz = zi * zi % p
        return (X * zz % p, Y * (zz * zi % p) % p)

    def sqrt(self, v):
        p = self.p
        assert p % 4 == 3
        r = pow(v, (p + 1) // 4, p)
        return r if r * r % p == v % p else None

    def decode(self, b):
        """SEC 1 §2.3.4: the point, or None."""
        s, p = self.size, self.p
        if len(b) == 1 + 2 * s and b[0] == 4:
            x, y = int.from_bytes(b[1:1 + s], "big"), int.from_bytes(b[1 + s:], "big")
            if x >= p or y >= p or not self.on_curve((x, y)):
                return None
            return (x, y)
        if len(b) == 1 + s and b[0] in (2, 3):
            x = int.from_bytes(b[1:], "big")
            if x >= p:
                return None
            y = self.sqrt(x * x * x + self.a * x + self.b)
            if y is None:
                return None
            if y % 2 != b[0] - 2:
                y = p - y
            return (x, y)
        return None

    def encode(self, P):
        s = self.size
        return b"\x04" + P[0].to_bytes(s, "big") + P[1].to_bytes(s, "big")

    def verify(self, pub, e, sig):
        """SEC 1 §4.1.4 with e the hash's leftmost bits (here the whole hash)."""
        n, s = self.n, self.size
        Q = self.decode(pub)
        if Q is None or len(sig) != 2 * s:
            return False
        r, ss = int.from_bytes(sig[:s], "big"), int.from_bytes(sig[s:], "big")
        if not (0 < r < n and 0 < ss < n):
            return False
        e = int.from_bytes(e, "big") % n
        w = pow(ss, -1, n)
        R = self.add(self.mul(e * w % n, self.G), self.mul(r * w % n, Q))
        return R is not None and R[0] % n == r

    def shared(self, d, pub):
        Q = self.decode(pub)
        if Q is None:
            return None
        R = self.mul(d, Q)
        return None if R is None else R[0].to_bytes(self.size, "big")


def lst(b):
    return "[" + ",".join(str(v) for v in b) + "]"


def show(b):
    return "[" + ", ".join(str(v) for v in b) + "]"


def load(name):
    with open(os.path.join(VECTORS, name + ".json")) as f:
        return json.load(f)


def verify_call(name, C, pub, e, sig, want):
    s = C.size
    buf = (pub + bytes(1 + 2 * s))[:1 + 2 * s]
    r, ss = sig[:s], sig[s:]
    return (f">>> {name}_verify {lst(buf)} {len(pub)} {lst(e)} {lst(r)} {lst(ss)}\n"
            + ("true" if want else "false"))


def mulg_call(name, C, k):
    s = C.size
    R = C.mul(k % C.n, C.G) if k % C.n else None
    if R is None:
        return None
    return (f">>> {name}_mulg {lst(bytes(1 + 2 * s))} {lst(k.to_bytes(s, 'big'))}\n"
            f"true\nout = {show(C.encode(R))}")


def cases(native):
    out = []
    for name, spec in CURVES.items():
        C = Curve(spec)
        assert C.on_curve(C.G) and C.mul(C.n, C.G) is None, name
        rng = random.Random(f"ecdsa-{name}")
        # [k] G against the model
        ks = [1, 2, 3, C.n - 1, C.n - 2, 2**64 + 5] + [rng.randrange(1, C.n) for _ in range(20 if native else 1)]
        for k in ks if native else ks[:2] + ks[-1:]:
            out.append(mulg_call(name, C, k))
        # edges of the signed windows and of the GLV split: scalars at and above n, all-ones,
        # the halves' extremes, digits of +-16 everywhere
        if native:
            top = 2**(8 * C.size)
            for k in edge_scalars(C, top):
                out.append(mulg_call(name, C, k))
        # ECDSA, Wycheproof
        data = load(spec["ecdsa"])
        sel = []
        for g in data["testGroups"]:
            pub = bytes.fromhex(g["publicKey"]["uncompressed"])
            for t in g["tests"]:
                msg, sig = bytes.fromhex(t["msg"]), bytes.fromhex(t["sig"])
                e = spec["hash"](msg).digest()
                got = C.verify(pub, e, sig)
                assert got == (t["result"] == "valid"), (name, t["tcId"], got, t["result"])
                if len(sig) != 2 * C.size:
                    continue
                sel.append(verify_call(name, C, pub, e, sig, got))
        out += sel if native else [s for s in sel if s.endswith("true")][:1] + [s for s in sel if s.endswith("false")][:1]
        # ECDH, Wycheproof
        if spec["ecdh"]:
            data = load(spec["ecdh"])
            sel = []
            for g in data["testGroups"]:
                for t in g["tests"]:
                    pub, d = bytes.fromhex(t["public"]), int(t["private"], 16)
                    got = C.shared(d, pub)
                    if t["result"] == "valid":
                        assert got == bytes.fromhex(t["shared"]), (name, t["tcId"])
                    elif t["result"] == "invalid":
                        assert got is None, (name, t["tcId"])
                    elif got is not None:
                        assert got == bytes.fromhex(t["shared"]), (name, t["tcId"])
                    if d >= 2**(8 * C.size):
                        continue
                    s = C.size
                    buf = (pub + bytes(1 + 2 * s))[:1 + 2 * s]
                    head = f">>> {name}_ecdh {lst(bytes(s))} {lst(d.to_bytes(s, 'big'))} {lst(buf)} {len(pub)}\n"
                    if got is None:            # a failing call leaves `out` all zero
                        sel.append(head + f"false\nout = {show(bytes(s))}")
                    else:
                        sel.append(head + f"true\nout = {show(got)}")
            out += sel if native else [s for s in sel if "\ntrue" in s][:1] + [s for s in sel if "\nfalse" in s][:1]
        # ECDH on a curve without Wycheproof ECDH vectors: against the model
        if not spec["ecdh"]:
            rng = random.Random(f"ecdh-{name}")
            s = C.size
            ds = [1, 2, C.n - 1, C.n + 1, 2**(8 * s) - 1, C.n // 2] + [rng.randrange(1, C.n) for _ in range(12)]
            for i, d in enumerate(ds if native else ds[-1:]):
                Q = C.mul(rng.randrange(1, C.n), C.G)
                pub = C.encode(Q)
                if i % 3 == 2:                 # compressed
                    pub = bytes([2 + (Q[1] & 1)]) + Q[0].to_bytes(s, "big")
                got = C.shared(d, pub)
                buf = (pub + bytes(1 + 2 * s))[:1 + 2 * s]
                out.append(f">>> {name}_ecdh {lst(bytes(s))} {lst(d.to_bytes(s, 'big'))} {lst(buf)} {len(pub)}\n"
                           + f"true\nout = {show(got)}")
    return out


# secp256k1's endomorphism split (lib/crypto/weierstrass.clvr `mulGlv`, libsecp256k1's
# secp256k1_scalar_split_lambda): k = k1 + k2 lambda mod n with |k1|, |k2| < 2^128, which
# the 26 signed windows of a half need.
K256_GLV = dict(
    lam=0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72,
    beta=0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE,
    mb1=0xE4437ED6010E88286F547FA90ABFE4C3,
    mb2=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE8A280AC50774346DD765CDA83DB1562C,
    g1=0x3086D221A7D46BCDE86C90E49284EB153DAA8A1471E8CA7FE893209A45DBB031,
    g2=0xE4437ED6010E88286F547FA90ABFE4C4221208AC9DF506C61571B4AE8AC47F71)


def glv_split(C, k):
    g = K256_GLV
    k %= C.n
    c1 = (k * g["g1"] + 2**383) >> 384
    c2 = (k * g["g2"] + 2**383) >> 384
    r2 = (c1 * g["mb1"] + c2 * g["mb2"]) % C.n
    r1 = (k - r2 * g["lam"]) % C.n
    return r1, r2


def edge_scalars(C, top):
    ks = [C.n, C.n + 1, C.n + 2, top - 1, top - 2, C.n // 2, C.n // 2 + 1, top // 2,
          sum(16 << (5 * i) for i in range(52)) % top, sum(15 << (5 * i) for i in range(52)) % top,
          sum(31 << (5 * i) for i in range(52)) % top, 2**128 - 1, 2**128, 2**129 + 1]
    # the Jacobian windows of a cofactor-1 curve (SPEC-v3 §16.3, `mulJac`): scalars whose last
    # window meets, or just misses, the accumulator (k = n - 2 j), an identity accumulator
    # up to the last window (k below 32), zero digits at the bottom, the top window's digit 2
    ks += [C.n - 2 * j for j in range(3, 18)] + [16, 17, 31, 32, 33, 64, C.n - 32, C.n - 33,
                                                 C.n - 64, 3 << (8 * C.size - 2)]
    if C.p == CURVES["k256"]["p"]:
        g = K256_GLV
        assert pow(g["lam"], 3, C.n) == 1 and pow(g["beta"], 3, C.p) == 1
        assert C.mul(g["lam"], C.G) == (g["beta"] * C.G[0] % C.p, C.G[1])
        rng = random.Random("glv")
        worst = []
        for k in ks + [rng.randrange(top) for _ in range(20000)]:
            r1, r2 = glv_split(C, k)
            assert (r1 + r2 * g["lam"] - k) % C.n == 0
            m = max(min(r1, C.n - r1), min(r2, C.n - r2))
            assert m < 2**128, hex(k)
            worst.append((m, k))
        worst.sort(reverse=True)
        ks += [k for _, k in worst[:4]]
        # halves at the sign boundary (r near n / 2) and the extremes of each half
        ks += [(C.n // 2) * g["lam"] % C.n, (C.n // 2 + 1) * g["lam"] % C.n, (2**128 - 1) * g["lam"] % C.n,
               (C.n - 2**127) % C.n]
    return [k for k in ks if 0 < k < top and k % C.n]


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "expect"
    print("\n".join(cases(mode == "native")))


if __name__ == "__main__":
    main()
