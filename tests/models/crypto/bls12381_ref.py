#!/usr/bin/env python3
"""Expected values for lib/crypto/bls12381.clvr (SPEC-v1 §1.2 rule 5: never from Clever).

Published values: the BLS12-381 parameters and the G1 and G2 generators of
draft-irtf-cfrg-pairing-friendly-curves-11 §4.2.1 (also zkcrypto/bls12_381 and
RFC 9380 §8.8); the script checks that both generators are on their curves and have
order r before it prints anything.

The model is independent of the tower arithmetic under test: Fp12 is Fp[X] / (X^12 -
2 X^6 + 2) (X = w, since w^6 = 1 + u and u^2 = -1), with products of polynomials and
inverses by the extended Euclidean algorithm over Fp. The pairing is the textbook reduced
optimal ate pairing: Q is untwisted to E(Fp12), psi(x', y') = (x' w^-2, y' w^-3), the
Miller function f_{|x|,Q}(P) is computed with chord-and-tangent lines in affine
coordinates over Fp12 (no twist formulas, no sparse lines), inverted for x < 0, and raised
to (p^12 - 1) / r. Results are converted to the tower's coordinates only for printing:
the coefficient of w^k in Fp2 is (c_k + c_{k+6}) + c_{k+6} u. Bilinearity
(e([a] P, [b] Q) = e(P, Q)^(a b)), e^r = 1 and non-degeneracy are asserted on the model,
and e(G1, G2) is checked against a published value (zkcrypto/bls12_381's `Gt::generator`;
see ZK_GT_GENERATOR). `bls_pair` takes the points as encodings (both decoders run, and
off-curve and malformed encodings are rejected); `bls_g2_decode` decompresses G2 points
(the square root in Fp2). Like zkcrypto and blst, the pairing is the cube of the reduced
pairing (final exponent 3 (p^12 - 1) / r), a bijective change of GT.

  python3 tests/models/crypto/bls12381_ref.py expect   # tests/crypto/bls12381.expect (all targets)
  python3 tests/models/crypto/bls12381_ref.py native   # tests/crypto/bls12381.native.expect (C, wasm)
"""
import random
import sys

p = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
X = 0xd201000000010000                     # |x|, x = -0xd201000000010000
G1 = (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
      0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)
G2 = ((0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8,
       0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e),
      (0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801,
       0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be))

# ---- Fp2 = Fp[u] / (u^2 + 1), pairs (a, b) = a + b u ----------------------------------------


def f2add(a, b): return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)
def f2sub(a, b): return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)
def f2mul(a, b): return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)
def f2inv(a):
    n = pow(a[0] * a[0] + a[1] * a[1], -1, p)
    return (a[0] * n % p, -a[1] * n % p)


def g_add(P, Q, add, sub, mul, inv, zero, three):
    """Affine chord and tangent on y^2 = x^3 + b over any field; None is the identity."""
    if P is None:
        return Q
    if Q is None:
        return P
    if P[0] == Q[0]:
        if add(P[1], Q[1]) == zero:
            return None
        lam = mul(mul(three, mul(P[0], P[0])), inv(add(P[1], P[1])))
    else:
        lam = mul(sub(Q[1], P[1]), inv(sub(Q[0], P[0])))
    x = sub(sub(mul(lam, lam), P[0]), Q[0])
    return (x, sub(mul(lam, sub(P[0], x)), P[1]))


F1 = (lambda a, b: (a + b) % p, lambda a, b: (a - b) % p, lambda a, b: a * b % p,
      lambda a: pow(a, -1, p), 0, 3)
F2 = (f2add, f2sub, f2mul, f2inv, (0, 0), (3, 0))


def g_mul(k, P, F):
    """[k] P by double-and-add in Jacobian coordinates (x = X / Z^2, y = Y / Z^3; Z = 0 is
    the identity): the point `g_add` gives, with one field inversion instead of one a step."""
    if P is None or k == 0:
        return None
    _, sub, mul, inv, zero, _ = F
    x, y = P
    one = mul(x, inv(x)) if x != zero else mul(y, inv(y))      # (0, 0) is on neither curve
    X, Y, Z = x, y, one
    for bit in bin(k)[3:]:
        if Z != zero:                                  # double (the curves have a = 0)
            A, B = mul(X, X), mul(Y, Y)
            S = mul(X, B)
            S = sub(S, sub(zero, S))                   # 2 X Y^2
            S = sub(S, sub(zero, S))                   # 4 X Y^2
            M = sub(A, sub(zero, sub(A, sub(zero, A))))  # 3 X^2
            C = mul(B, B)
            C = sub(C, sub(zero, C))
            C = sub(C, sub(zero, C))
            C = sub(C, sub(zero, C))                   # 8 Y^4
            Z = mul(Y, Z)
            Z = sub(Z, sub(zero, Z))
            X = sub(sub(mul(M, M), S), S)
            Y = sub(mul(M, sub(S, X)), C)
        if bit == "1":                                 # add the affine P
            if Z == zero:
                X, Y, Z = x, y, one
                continue
            ZZ = mul(Z, Z)
            H, R = sub(mul(x, ZZ), X), sub(mul(y, mul(Z, ZZ)), Y)
            if H == zero:                              # the same x: leave it to g_add
                zi = inv(Z)
                zz = mul(zi, zi)
                T = g_add((mul(X, zz), mul(Y, mul(zz, zi))), P, *F)
                X, Y, Z = (*T, one) if T else (one, one, zero)
                continue
            HH = mul(H, H)
            V, HHH = mul(X, HH), mul(H, HH)
            X = sub(sub(sub(mul(R, R), HHH), V), V)
            Y = sub(mul(R, sub(V, X)), mul(Y, HHH))
            Z = mul(Z, H)
    if Z == zero:
        return None
    zi = inv(Z)
    zz = mul(zi, zi)
    return (mul(X, zz), mul(Y, mul(zz, zi)))


# ---- Fp12 = Fp[X] / (X^12 - 2 X^6 + 2), lists of 12 coefficients --------------------------

MOD = [2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 1]      # X^12 - 2 X^6 + 2, low degree first


def pmul(a, b):
    t = [0] * 23
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                t[i + j] += x * y
    for k in range(22, 11, -1):                        # X^12 = 2 X^6 - 2
        c = t[k]
        if c:
            t[k] = 0
            t[k - 6] += 2 * c
            t[k - 12] -= 2 * c
    return [v % p for v in t[:12]]


def padd(a, b): return [(x + y) % p for x, y in zip(a, b)]
def psub(a, b): return [(x - y) % p for x, y in zip(a, b)]


def trim(a):
    a = [v % p for v in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def pdivmod(a, b):
    a, q = trim(a), [0] * max(len(a) - len(b) + 1, 1)
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b) and a:
        c, d = a[-1] * inv % p, len(a) - len(b)
        q[d] = c
        for i, y in enumerate(b):
            a[i + d] = (a[i + d] - c * y) % p
        a = trim(a)
    return q, a


def pinv(a):
    """Inverse modulo MOD by the extended Euclidean algorithm over Fp."""
    r0, r1, s0, s1 = trim(MOD), trim(a), [0], [1]
    while r1:
        q, rem = pdivmod(r0, r1)
        prod = [0] * (len(q) + len(s1))
        for i, x in enumerate(q):
            for j, y in enumerate(s1):
                prod[i + j] += x * y
        s2 = trim([(x - y) for x, y in zip(s0 + [0] * len(prod), prod + [0] * len(s0))])
        r0, r1, s0, s1 = r1, rem, s1, s2
    assert len(r0) == 1
    c = pow(r0[0], -1, p)
    s0 = [v * c % p for v in s0] + [0] * 12
    _, rem = pdivmod(s0, trim(MOD))
    return (rem + [0] * 12)[:12]


def ppow_plain(a, e):
    rr = [1] + [0] * 11
    while e:
        if e & 1:
            rr = pmul(rr, a)
        a = pmul(a, a)
        e >>= 1
    return rr


XP = []                                                # X^(i p) for i < 12, on first use


def frob(a):
    """a^p = sum a_i X^(i p): p-th powers are additive in characteristic p, and a_i^p = a_i."""
    if not XP:
        xp = ppow_plain([0, 1] + [0] * 10, p)
        XP.append([1] + [0] * 11)
        for _ in range(11):
            XP.append(pmul(XP[-1], xp))
    return [sum(c * row[j] for c, row in zip(a, XP)) % p for j in range(12)]


def ppow(a, e):
    """a^e. With e = sum d_i p^i in base p, that is the product of (a^(p^i))^(d_i), and the
    powers share their squarings (four digits a table)."""
    if e < p:
        return ppow_plain(a, e)
    digits, tables = [], []
    while e:
        digits.append(e % p)
        e //= p
    for i in range(0, len(digits), 4):
        t = [[1] + [0] * 11]
        for _ in digits[i:i + 4]:
            t += [pmul(v, a) for v in t]
            a = frob(a)
        tables.append((digits[i:i + 4], t))
    rr = [1] + [0] * 11
    for b in range(p.bit_length() - 1, -1, -1):
        rr = pmul(rr, rr)
        for ds, t in tables:
            j = sum((d >> b & 1) << i for i, d in enumerate(ds))
            if j:
                rr = pmul(rr, t[j])
    return rr


ONE12 = [1] + [0] * 11
ZERO12 = [0] * 12
F12 = (padd, psub, pmul, pinv, ZERO12, [3] + [0] * 11)


def emb2(a):
    """a0 + a1 u with u = X^6 - 1."""
    return [(a[0] - a[1]) % p, 0, 0, 0, 0, 0, a[1] % p, 0, 0, 0, 0, 0]


def emb1(a):
    return [a % p] + [0] * 11


WINV2 = pinv([0, 0, 1] + [0] * 9)
WINV3 = pinv([0, 0, 0, 1] + [0] * 8)


def untwist(Q):
    return (pmul(emb2(Q[0]), WINV2), pmul(emb2(Q[1]), WINV3))


def miller(P, Q):
    """f_{|x|,Q}(P) (lines only; vertical lines are removed by the final exponentiation)."""
    Pp, Qq = (emb1(P[0]), emb1(P[1])), untwist(Q)
    T, f = Qq, ONE12

    def step(T, R):
        """The line through T and R at P, and T + R: both from the one slope."""
        if T == R:
            lam = pmul(pmul([3] + [0] * 11, pmul(T[0], T[0])), pinv(padd(T[1], T[1])))
        else:
            lam = pmul(psub(R[1], T[1]), pinv(psub(R[0], T[0])))
        x = psub(psub(pmul(lam, lam), T[0]), R[0])
        return (psub(psub(Pp[1], T[1]), pmul(lam, psub(Pp[0], T[0]))),
                (x, psub(pmul(lam, psub(T[0], x)), T[1])))

    for i in range(X.bit_length() - 2, -1, -1):
        ln, T = step(T, T)
        f = pmul(pmul(f, f), ln)
        if X >> i & 1:
            ln, T = step(T, Qq)
            f = pmul(f, ln)
    return pinv(f)                                     # x < 0


def pairing(P, Q):
    """The cube of the reduced pairing, e(P, Q)^3 (lib/crypto/bls12381.clvr's convention,
    and zkcrypto's and blst's): the final exponent is 3 (p^12 - 1) / r."""
    return ppow(miller(P, Q), 3 * ((p**12 - 1) // r))


def tower_words(a):
    """The 72 words the export prints: for c in (c0, c1), for k in (0, 1, 2), the Fp2
    coefficient of w^(2k + c): (a_j + a_(j+6)) + a_(j+6) u, j = 2k + c."""
    out = []
    for c in (0, 1):
        for k in range(3):
            j = 2 * k + c
            for v in ((a[j] + a[j + 6]) % p, a[j + 6]):
                out += [(v >> (64 * i)) & (2**64 - 1) for i in range(6)]
    return out

# A published value of the pairing: zkcrypto/bls12_381 (src/pairings.rs, `Gt::generator`,
# "pairing(&G1Affine::generator(), &G2Affine::generator())", github.com/zkcrypto/bls12_381
# at commit 24f6b89ce9060303f0986ab0f22db423104927cf), the 12 Fp coefficients in the same
# tower and order as `tower_words`, each as 6 little-endian limbs in Montgomery form
# (R = 2^384), copied unmodified. zkcrypto's final exponentiation raises to
# 3 (p^4 - p^2 + 1) / r (the addition chain of Hayashida, Hayasaka and Teruya), so its
# e(G1, G2) is the cube of the reduced pairing, as is lib/crypto/bls12381.clvr's and
# `pairing` below; cubing is a bijection on GT (3 does not divide r). `main` asserts that
# the model's e(G1, G2) is this value.
ZK_GT_GENERATOR = [
    0x1972_e433_a01f_85c5, 0x97d3_2b76_fd77_2538, 0xc8ce_546f_c96b_cdf9, 0xcef6_3e73_66d4_0614, 0xa611_3427_8184_3780, 0x13f3_448a_3fc6_d825,
    0xd263_31b0_2e9d_6995, 0x9d68_a482_f779_7e7d, 0x9c9b_2924_8d39_ea92, 0xf480_1ca2_e131_07aa, 0xa16c_0732_bdbc_b066, 0x083c_a4af_ba36_0478,
    0x59e2_61db_0916_b641, 0x2716_b6f4_b23e_960d, 0xc8e5_5b10_a0bd_9c45, 0x0bdb_0bd9_9c4d_eda8, 0x8cf8_9ebf_57fd_aac5, 0x12d6_b792_9e77_7a5e,
    0x5fc8_5188_b0e1_5f35, 0x34a0_6e3a_8f09_6365, 0xdb31_26a6_e02a_d62c, 0xfc6f_5aa9_7d9a_990b, 0xa12f_55f5_eb89_c210, 0x1723_703a_926f_8889,
    0x9358_8f29_7182_8778, 0x43f6_5b86_11ab_7585, 0x3183_aaf5_ec27_9fdf, 0xfa73_d7e1_8ac9_9df6, 0x64e1_76a6_a64c_99b0, 0x179f_a78c_5838_8f1f,
    0x672a_0a11_ca2a_ef12, 0x0d11_b9b5_2aa3_f16b, 0xa444_12d0_699d_056e, 0xc01d_0177_221a_5ba5, 0x66e0_cede_6c73_5529, 0x05f5_a71e_9fdd_c339,
    0xd30a_88a1_b062_c679, 0x5ac5_6a5d_35fc_8304, 0xd0c8_34a6_a81f_290d, 0xcd54_30c2_da37_07c7, 0xf0c2_7ff7_8050_0af0, 0x0924_5da6_e2d7_2eae,
    0x9f2e_0676_791b_5156, 0xe2d1_c823_4918_fe13, 0x4c9e_459f_3c56_1bf4, 0xa3e8_5e53_b9d3_e3c1, 0x820a_121e_21a7_0020, 0x15af_6183_41c5_9acc,
    0x7c95_658c_2499_3ab1, 0x73eb_3872_1ca8_86b9, 0x5256_d749_4774_34bc, 0x8ba4_1902_ea50_4a8b, 0x04a3_d3f8_0c86_ce6d, 0x18a6_4a87_fb68_6eaa,
    0xbb83_e71b_b920_cf26, 0x2a52_77ac_92a7_3945, 0xfc0e_e59f_94f0_46a0, 0x7158_cdf3_7860_58f7, 0x7cc1_061b_82f9_45f6, 0x03f8_47aa_9fdb_e567,
    0x8078_dba5_6134_e657, 0x1cd7_ec9a_4399_8a6e, 0xb1aa_599a_1a99_3766, 0xc9a0_f62f_0842_ee44, 0x8e15_9be3_b605_dffa, 0x0c86_ba0d_4af1_3fc2,
    0xe80f_f2a0_6a52_ffb1, 0x7694_ca48_721a_906c, 0x7583_183e_03b0_8514, 0xf567_afdd_40ce_e4e2, 0x9a6d_96d2_e526_a5fc, 0x197e_9f49_861f_2242,
]


# ---- calls -------------------------------------------------------------------------------


def lst(b): return "[" + ",".join(str(v) for v in b) + "]"
def show(b): return "[" + ", ".join(str(v) for v in b) + "]"


def enc1(P):
    return b"\x04" + P[0].to_bytes(48, "big") + P[1].to_bytes(48, "big")


def enc2(P):
    # x = c1 || c0, y = c1 || c0 (lib/crypto/towers.clvr's QuadExt.toBytes)
    f = lambda a: a[1].to_bytes(48, "big") + a[0].to_bytes(48, "big")
    return b"\x04" + f(P[0]) + f(P[1])


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "expect"
    native = mode == "native"
    on1 = lambda P: (P[1] ** 2 - P[0] ** 3 - 4) % p == 0
    assert on1(G1) and g_mul(r, G1, F1) is None
    y2 = f2mul(G2[1], G2[1])
    rhs = f2add(f2mul(f2mul(G2[0], G2[0]), G2[0]), (4, 4))
    assert y2 == rhs and g_mul(r, G2, F2) is None
    x = -X
    assert 3 * ((p**4 - p**2 + 1) // r) == (x - 1)**2 * (x + p) * (x**2 + p**2 - 1) + 3
    rng = random.Random(f"bls12381-{mode}")
    out = []
    ks = [1, 2, r - 1, rng.randrange(1, r)] + ([rng.randrange(1, r) for _ in range(6)] if native else [])
    for k in ks:
        out.append(f">>> bls_g1_mul {lst(bytes(97))} {lst(k.to_bytes(32, 'big'))}\n"
                   f"true\nout = {show(enc1(g_mul(k, G1, F1)))}")
        out.append(f">>> bls_g2_mul {lst(bytes(193))} {lst(k.to_bytes(32, 'big'))}\n"
                   f"true\nout = {show(enc2(g_mul(k, G2, F2)))}")
    # G2 decompression (the square root in Fp2): 03 iff sgn0(y) = 1 (RFC 9380 §4.1: the
    # parity of y.c0, or of y.c1 when y.c0 = 0); x values whose x^3 + 4 (1 + u) is not a
    # square in Fp2 (its norm is not a square in Fp) are rejected
    def sgn0(a): return a[0] & 1 if a[0] else a[1] & 1
    def rhs2(x): return f2add(f2mul(f2mul(x, x), x), (4, 4))
    def is_sq2(a): return pow((a[0] * a[0] + a[1] * a[1]) % p, (p - 1) // 2, p) in (0, 1)
    dks = [1, 2, 5] + ([rng.randrange(1, r) for _ in range(5)] if native else [])
    for k in dks:
        P = g_mul(k, G2, F2)
        comp = bytes([3 if sgn0(P[1]) else 2]) + enc2(P)[1:97]
        out.append(f">>> bls_g2_decode {lst(bytes(193))} {lst(comp + bytes(96))} 97\n"
                   f"true\nout = {show(enc2(P))}")
        out.append(f">>> bls_g2_decode {lst(bytes(193))} {lst(enc2(P))} 193\n"
                   f"true\nout = {show(enc2(P))}")
    x = (1, 0)
    while is_sq2(rhs2(x)):
        x = (x[0] + 1, 0)
    bad = b"\x02" + x[1].to_bytes(48, "big") + x[0].to_bytes(48, "big")
    out.append(f">>> bls_g2_decode {lst(bytes(193))} {lst(bad + bytes(96))} 97\n"
               f"false\nout = {show(bytes(193))}")
    base = pairing(G1, G2)
    assert base != ONE12 and ppow(base, r) == ONE12
    zk = [sum(ZK_GT_GENERATOR[6 * k + i] << (64 * i) for i in range(6)) * pow(2**384, -1, p) % p
          for k in range(12)]
    w = tower_words(base)
    assert [sum(w[6 * k + i] << (64 * i) for i in range(6)) for k in range(12)] == zk
    pairs = [(1, 1), (2, 3)] + ([(rng.randrange(1, r), rng.randrange(1, r)) for _ in range(2)] if native else [])
    for a, b in pairs:
        e = pairing(g_mul(a, G1, F1), g_mul(b, G2, F2))
        assert e == ppow(base, a * b % r)               # bilinearity
        out.append(f">>> bls_pairing {lst([0] * 72)} {lst(a.to_bytes(32, 'big'))} {lst(b.to_bytes(32, 'big'))}\n"
                   f"()\nout = {show(tower_words(e))}")
        if native or (a, b) == (2, 3):
            # the same pairing from the points' encodings (bls_pair)
            g1, g2 = enc1(g_mul(a, G1, F1)), enc2(g_mul(b, G2, F2))
            out.append(f">>> bls_pair {lst([0] * 72)} {lst(g1)} {lst(g2)}\n"
                       f"true\nout = {show(tower_words(e))}")
    # encodings bls_pair rejects (out unchanged): a G1 point off the curve (y + 1), a G2
    # point off the curve, a compressed prefix, the identity's all-zero encoding
    g1, g2 = enc1(G1), enc2(G2)
    bad1 = enc1((G1[0], (G1[1] + 1) % p))
    bad2 = enc2((G2[0], ((G2[1][0] + 1) % p, G2[1][1])))
    cases = [(bad1, g2), (g1, bad2), (b"\x02" + g1[1:], g2), (bytes(97), g2)]
    for c1, c2 in (cases if native else cases[:1]):
        out.append(f">>> bls_pair {lst([0] * 72)} {lst(c1)} {lst(c2)}\n"
                   f"false\nout = {show([0] * 72)}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
