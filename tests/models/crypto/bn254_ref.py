#!/usr/bin/env python3
"""Expected values for lib/crypto/bn254.clvr (SPEC-v1 §1.2 rule 5: never from Clever).

Published values:
  * the BN-254 (alt_bn128) parameters of EIP-196 / EIP-197: p and r, derived here from the
    BN parameter u = 4965661367192848881 (p = 36u^4 + 36u^3 + 24u^2 + 6u + 1, r = 36u^4 +
    36u^3 + 18u^2 + 6u + 1) and asserted equal to the EIPs' decimal values; G1 = (1, 2) on
    y^2 = x^3 + 3 and EIP-197's G2 generator on the twist y^2 = x^3 + 3 / (9 + u); both
    checked on their curves and of order r;
  * every pairing check of go-ethereum's precompile tests,
    tests/vectors/crypto/geth_bn256Pairing.json (core/vm/testdata/precompiles/bn256Pairing.json,
    github.com/ethereum/go-ethereum at commit a3cd8a040a4ffe04a7b455f11a6c049a9b29b1c5,
    LGPL-3.0 like go-ethereum's core/vm, unmodified): 14 inputs of 0 to 10 pairs (EIP-197 encoding: G1 as x || y, G2
    as x.c1 || x.c0 || y.c1 || y.c0, 32-byte big-endian words, (0, 0) the identity) whose
    verdicts the model must reproduce;
  * two authentic Sprout JoinSplit proofs (the compressed A and A' points; Zcash mainnet
    heights 396 and 347499) and the alpha-A point of the Sprout verifying key, as
    tests/cases/bn254_fixed_pairing.clvr quotes them (the key's coordinates in Montgomery
    form, R = 2^256): the model checks that alpha-A is in G2 and that both proofs satisfy
    their first verification equation e(A, alpha_A) = e(A', G2).

The encoding the decoders accept is Zcash's historical Sprout proof (`PHGRProof`) point
compression, src/zcash/Proof.hpp and src/zcash/Proof.cpp of github.com/zcash/zcash at tag
v2.0.0 (commit d960b75de02097c806afb1a2d4982a5f85caf4e1): G1 is 33 bytes, the leading byte
0x02 | (y mod 2) (`G1_PREFIX_MASK`, `y_lsb`), then x as 32 big-endian bytes; G2 is 65 bytes,
0x0a | [FE2IP(y) > FE2IP(-y)] (`G2_PREFIX_MASK`, `y_gt`), then FE2IP(x) = x.c1 * p + x.c0
(`fq2_to_bigint`) as 64 big-endian bytes, which must be below p^2 ("element is not in Fq2");
x below p for G1 ("element is not in Fq"). Decoding takes the square root of x^3 + b and
rejects G2 points outside the order-r subgroup (`to_libsnark_g2`). lib/crypto/bn254.clvr
implements exactly these rules (bn254DecodeG1, bnUnpackX, bnFp2Greater, bn254DecodeG2) and
returns None where Zcash throws or asserts (also for an x with no square root).

The model is independent of the tower under test: Fp12 = Fp[X] / (X^12 - 18 X^6 + 82)
(X = w with w^6 = 9 + u and u^2 = -1, so (X^6 - 9)^2 = -1), with products of polynomials
and inverses by the extended Euclidean algorithm over Fp. Its pairing is the textbook
reduced ate pairing, not the module's Tate pairing: Q is untwisted to E(Fp12),
psi(x', y') = (x' w^2, y' w^3) (the header's map), the Miller function f_{t-1,Q}(P) with
t - 1 = 6u^2 runs on the untwisted point in affine coordinates over Fp12 (no twist formulas,
no sparse lines, no projective coordinates), and the product of Miller values is raised to
(p^12 - 1) / r as one power. Bilinearity in both arguments, e^r = 1, non-degeneracy and
pi(psi(Q)) = [p] psi(Q) are asserted. Whether a product of pairings of subgroup points is
one does not depend on which non-degenerate pairing is used (any two differ by a fixed
power prime to r), so the model's verdicts are the module's. Field elements print in
Montgomery form (R = 2^256), Fp2 as c0's limbs then c1's, points as (X : Y : Z) with Z = 1
after decoding, the identity (0 : 1 : 0).

bn254.clvr has no exports, so the compiled targets have nothing to call: every call is in
bn254.expect (the interpreter; the Lean model runs the first eight) and bn254.native.expect
is a comment.

  python3 tests/models/crypto/bn254_ref.py expect   # tests/crypto/bn254.expect
  python3 tests/models/crypto/bn254_ref.py native   # tests/crypto/bn254.native.expect
"""
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
VECTORS = os.path.join(ROOT, "tests", "vectors", "crypto")

U = 4965661367192848881
p = 36 * U**4 + 36 * U**3 + 24 * U**2 + 6 * U + 1
r = 36 * U**4 + 36 * U**3 + 18 * U**2 + 6 * U + 1
ATE = 6 * U**2                                    # t - 1, t = 6u^2 + 1 the trace
# EIP-196 / EIP-197
assert p == 21888242871839275222246405745257275088696311157297823662689037894645226208583
assert r == 21888242871839275222246405745257275088548364400416034343698204186575808495617
G1 = (1, 2)
G2 = ((10857046999023057135944570762232829481370756359578518086990519993285655852781,
       11559732032986387107991004021392285783925812861821192530917403151452391805634),
      (8495653923123431417604973247489272438418190587263600148770280649306958101930,
       4082367875863433681332203403145435568316851327593401208105741076214120093531))

# ---- Fp2 = Fp[u] / (u^2 + 1), pairs (a, b) = a + b u ----------------------------------------


def f2add(a, b): return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)
def f2sub(a, b): return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)
def f2mul(a, b): return ((a[0] * b[0] - a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)
def f2neg(a): return (-a[0] % p, -a[1] % p)
def f2inv(a):
    n = pow(a[0] * a[0] + a[1] * a[1], -1, p)
    return (a[0] * n % p, -a[1] * n % p)


XI = (9, 1)
B1 = 3
B2 = f2mul((3, 0), f2inv(XI))                     # 3 / (9 + u), the D-type twist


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


def on1(P): return (P[1] * P[1] - P[0] ** 3 - B1) % p == 0
def on2(P): return f2mul(P[1], P[1]) == f2add(f2mul(f2mul(P[0], P[0]), P[0]), B2)
def neg1(P): return None if P is None else (P[0], -P[1] % p)

# ---- Fp12 = Fp[X] / (X^12 - 18 X^6 + 82), lists of 12 coefficients ------------------------

MOD = [82, 0, 0, 0, 0, 0, -18, 0, 0, 0, 0, 0, 1]   # X^12 - 18 X^6 + 82, low degree first


def pmul(a, b):
    t = [0] * 23
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                t[i + j] += x * y
    for k in range(22, 11, -1):                        # X^12 = 18 X^6 - 82
        c = t[k]
        if c:
            t[k] = 0
            t[k - 6] += 18 * c
            t[k - 12] -= 82 * c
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
    """a0 + a1 u with u = X^6 - 9."""
    return [(a[0] - 9 * a[1]) % p, 0, 0, 0, 0, 0, a[1] % p, 0, 0, 0, 0, 0]


def emb1(a):
    return [a % p] + [0] * 11


X2 = [0, 0, 1] + [0] * 9
X3 = [0, 0, 0, 1] + [0] * 8


def untwist(Q):
    return (pmul(emb2(Q[0]), X2), pmul(emb2(Q[1]), X3))


def miller(P, Q):
    """f_{t-1,psi(Q)}(P), the ate Miller function on the untwisted Q (vertical lines are
    removed by the final exponentiation); 1 when either point is the identity."""
    if P is None or Q is None:
        return ONE12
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

    for i in range(ATE.bit_length() - 2, -1, -1):
        ln, T = step(T, T)
        f = pmul(pmul(f, f), ln)
        if ATE >> i & 1:
            ln, T = step(T, Qq)
            f = pmul(f, ln)
    return f


FINAL = (p**12 - 1) // r


def product_is_one(pairs):
    f = ONE12
    for P, Q in pairs:
        f = pmul(f, miller(P, Q))
    return ppow(f, FINAL) == ONE12


def pairing(P, Q):
    return ppow(miller(P, Q), FINAL)

# ---- the decoders (Zcash v2.0.0 Proof.cpp) --------------------------------------------------


def sqrt1(a):
    a %= p
    s = pow(a, (p + 1) // 4, p)                        # p = 3 (mod 4)
    return s if s * s % p == a else None


def sqrt2(a):
    """A square root in Fp2 from the norm (u^2 = -1), or None."""
    a0, a1 = a
    if a1 == 0:
        s = sqrt1(a0)
        if s is not None:
            return (s, 0)
        s = sqrt1(-a0)
        return None if s is None else (0, s)
    n = sqrt1(a0 * a0 + a1 * a1)
    if n is None:
        return None
    half = pow(2, -1, p)
    for t in ((a0 + n) * half, (a0 - n) * half):
        x0 = sqrt1(t)
        if x0:
            x = (x0, a1 * pow(2 * x0, -1, p) % p)
            if f2mul(x, x) == (a0 % p, a1 % p):
                return x
    return None


def fe2ip(a): return a[1] * p + a[0]


def dec1(raw):
    if len(raw) != 33 or raw[0] & 0xfe != 0x02:
        return None
    x = int.from_bytes(raw[1:], "big")
    if x >= p:
        return None
    y = sqrt1(x ** 3 + B1)
    if y is None:
        return None
    if y & 1 != raw[0] & 1:
        y = p - y
    return (x, y)


def dec2(raw):
    if len(raw) != 65 or raw[0] & 0xfe != 0x0a:
        return None
    c1, c0 = divmod(int.from_bytes(raw[1:], "big"), p)
    if c1 >= p:
        return None
    x = (c0, c1)
    y = sqrt2(f2add(f2mul(f2mul(x, x), x), B2))
    if y is None:
        return None
    if (fe2ip(y) > fe2ip(f2neg(y))) != bool(raw[0] & 1):
        y = f2neg(y)
    if g_mul(r, (x, y), F2) is not None:
        return None
    return (x, y)


def enc1_(P): return bytes([2 | P[1] & 1]) + P[0].to_bytes(32, "big")
def enc2_(P): return bytes([0x0a | (fe2ip(P[1]) > fe2ip(f2neg(P[1])))]) + fe2ip(P[0]).to_bytes(64, "big")

# ---- printing -----------------------------------------------------------------------------


def limbs(v): return [(v >> (64 * i)) & (2**64 - 1) for i in range(4)]
def mont(v): return limbs(v * 2**256 % p)
def mont2(a): return mont(a[0]) + mont(a[1])
def arg(b): return "[" + ",".join(str(v) for v in b) + "]"
def show(b): return "[" + ", ".join(str(v) for v in b) + "]"


def from_mont(ws): return sum(w << (64 * i) for i, w in enumerate(ws)) * pow(2**256, -1, p) % p


def rec1(P, z=1):
    """BnG1.Point (X : Y : Z) with x = X / Z, as an argument; None is (0 : 1 : 0)."""
    if P is None:
        return f"BnG1.Point({arg(mont(0))},{arg(mont(1))},{arg(mont(0))})"
    return f"BnG1.Point({arg(mont(P[0] * z))},{arg(mont(P[1] * z))},{arg(mont(z))})"


def rec2(Q, z=(1, 0)):
    if Q is None:
        return f"BnG2.Point({arg(mont2((0, 0)))},{arg(mont2((1, 0)))},{arg(mont2((0, 0)))})"
    return (f"BnG2.Point({arg(mont2(f2mul(Q[0], z)))},{arg(mont2(f2mul(Q[1], z)))},"
            f"{arg(mont2(z))})")


def pair(P, Q, z1=1, z2=(1, 0)): return f"BnPair({rec1(P, z1)},{rec2(Q, z2)})"


def shown1(P):
    if P is None:
        return "None"
    return f"Some(BnG1.Point({show(mont(P[0]))}, {show(mont(P[1]))}, {show(mont(1))}))"


def shown2(Q):
    if Q is None:
        return "None"
    return (f"Some(BnG2.Point({show(mont2(Q[0]))}, {show(mont2(Q[1]))}, "
            f"{show(mont2((1, 0)))}))")


def b(v): return "true" if v else "false"

# ---- published inputs ---------------------------------------------------------------------


def geth_vectors():
    """[(name, [(P, Q)], verdict)] from go-ethereum's bn256Pairing.json."""
    with open(os.path.join(VECTORS, "geth_bn256Pairing.json")) as f:
        data = json.load(f)
    out = []
    for e in data:
        raw = bytes.fromhex(e["Input"])
        assert len(raw) % 192 == 0
        pairs = []
        for k in range(0, len(raw), 192):
            w = [int.from_bytes(raw[k + 32 * i:k + 32 * i + 32], "big") for i in range(6)]
            assert all(v < p for v in w)
            P = None if w[0] == w[1] == 0 else (w[0], w[1])
            Q = None if w[2:] == [0, 0, 0, 0] else ((w[3], w[2]), (w[5], w[4]))
            assert P is None or on1(P)
            assert Q is None or (on2(Q) and g_mul(r, Q, F2) is None)
            pairs.append((P, Q))
        verdict = int(e["Expected"], 16)
        assert verdict in (0, 1)
        out.append((e["Name"], pairs, verdict == 1))
    return out


# Sprout (tests/cases/bn254_fixed_pairing.clvr): mainnet height 396, txid ec31a1b3e18533702c74a67d91c49d622717bd53d6192c5cb23b9bdf080416a5,
# and height 347499, txid f0d641d82bbccf78bac001af0511ef56c29077cc278c4fb0a275803d0494f50a: (A, A')
SPROUT = [("022cbbb59465c880f50d42d0d49d6422197b5f823c2b3ffdb341869b98ed2eb2fd",
           "031b271702bda61ff885788363a7cf980a134c09a24c9911dc94cbe970bd613b70"),
          ("022f5bc5d1c79648e188e549dabb86af74fcf6215917ee6313af4a45ae086bb941",
           "022a2fe135164f5be9002d58bd136a1e52d89df83202cf7da857540c285f315f4a")]
# alpha_A of https://download.z.cash/downloads/sprout-verifying.key, Montgomery limbs
ALPHA_A_MONT = ([0x80fb170b60395307, 0x2f3b6cefc8ce0ccf, 0x3dc50249aa118aed, 0x1b52ddfa0f175688,
                 0xd6f006a5f645c385, 0xa949aa5f127fb2e3, 0xd38926ffb33d9def, 0x17ffeae92e447a34],
                [0x3b169eeee378a531, 0xfbe2b27c9951cacb, 0xced11805ce04f149, 0x020613e261eded2b,
                 0x3c118dc1faa124dc, 0x6a6feeb588570534, 0x9c45b90cae97ba11, 0x23cc1832cc2efc16])


def alpha_a():
    x, y = ALPHA_A_MONT
    return ((from_mont(x[:4]), from_mont(x[4:])), (from_mont(y[:4]), from_mont(y[4:])))


def check_published():
    assert on1(G1) and g_mul(r, G1, F1) is None
    assert on2(G2) and g_mul(r, G2, F2) is None
    assert f2mul(B2, XI) == (3, 0)
    # the field: (X^6 - 9)^2 = -1, i.e. u embeds with u^2 = -1
    u = emb2((0, 1))
    assert pmul(u, u) == emb1(p - 1)
    # the untwist lands on y^2 = x^3 + 3 and in the p-eigenspace of the Frobenius
    Qq = untwist(G2)
    assert psub(pmul(Qq[1], Qq[1]), pmul(pmul(Qq[0], Qq[0]), Qq[0])) == emb1(3)
    assert (ppow(Qq[0], p), ppow(Qq[1], p)) == untwist(g_mul(p % r, G2, F2))
    e = pairing(G1, G2)
    assert e != ONE12 and ppow(e, r) == ONE12                   # non-degenerate, order r
    assert pairing(g_mul(2, G1, F1), G2) == pmul(e, e) == pairing(G1, g_mul(2, G2, F2))
    assert pairing(g_mul(3, G1, F1), g_mul(5, G2, F2)) == ppow(e, 15)
    vectors = geth_vectors()
    assert len(vectors) == 14
    assert [pairs for name, pairs, _ in vectors if name == "one_point"] == [[(G1, G2)]]
    for name, pairs, verdict in vectors:
        assert product_is_one(pairs) == verdict, name
    A = alpha_a()
    assert on2(A) and g_mul(r, A, F2) is None
    for a, a2 in SPROUT:
        Pa, Pa2 = dec1(bytes.fromhex(a)), dec1(bytes.fromhex(a2))
        assert Pa is not None and Pa2 is not None
        assert product_is_one([(Pa, A), (neg1(Pa2), G2)])
    return vectors, A

# ---- calls --------------------------------------------------------------------------------


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "expect"
    assert mode in ("expect", "native")
    vectors, alpha = check_published()
    if mode == "native":
        print("# lib/crypto/bn254.clvr has no exports, so the compiled targets have no call to run:\n"
              "# every known-answer call is in tests/crypto/bn254.expect (tests/models/crypto/bn254_ref.py).")
        return
    rng = random.Random("bn254-expect")
    out = []

    def call(fn, args, want):
        out.append(f">>> {fn} {' '.join(args)}\n{want}")

    def d1(raw):
        call("bn254DecodeG1", [arg(raw)], shown1(dec1(raw)))

    def d2(raw):
        call("bn254DecodeG2", [arg(raw)], shown2(dec2(raw)))

    # every point the calls encode decodes to itself in the model, so the decode calls and
    # the pairing calls (which take the points as records) are about the same points
    def enc1(P):
        e = enc1_(P)
        assert on1(P) and dec1(e) == P
        return e

    def enc2(Q):
        e = enc2_(Q)
        assert on2(Q) and dec2(e) == Q
        return e

    def buf(pairs, verdict, zs=None):
        zs = zs or [(1, (1, 0))] * len(pairs)
        assert product_is_one(pairs) == verdict
        items = [pair(P, Q, z1, z2) for (P, Q), (z1, z2) in zip(pairs, zs)]
        call("bn254PairingProductIsOne", ["[" + ",".join(items) + "]"], b(verdict))

    def fixed(pairs, count, verdict, fns=("bn254FixedPairingProductIsOne",
                                          "bn254FixedPairingProductIsOneFast")):
        """Both fixed-size variants; the entries past `count` are part of the argument."""
        assert len(pairs) == 3 and product_is_one(pairs[:count]) == verdict
        items = "[" + ",".join(pair(P, Q) for P, Q in pairs) + "]"
        for fn in fns:
            call(fn, [items, str(count)], b(verdict))

    def mul1(k): return g_mul(k % r, G1, F1)
    def mul2(k): return g_mul(k % r, G2, F2)

    # -- the first eight calls also run on the Lean model, where a pairing takes about 18 s:
    # decodings and rejections, the empty product, one product through the buffer and one
    # through the sparse, cyclotomic fixed-size variant (the plain one follows below)
    d1(enc1(G1))
    d1(b"")
    d1(b"\x02" + p.to_bytes(32, "big"))                 # x = p
    d2(enc2(G2))
    d2(b"\x0a" + bytes(64))                              # x = 0: 3 / (9 + u) is not a square in Fp2
    buf([], True)
    a, bb = rng.randrange(2, r), rng.randrange(2, r)
    buf([(mul1(a), mul2(bb)), (mul1(-a * bb), G2)], True)
    first = [(mul1(bb), mul2(a)), (mul1(-a * bb), G2), (G1, G2)]
    fixed(first, 2, True, ("bn254FixedPairingProductIsOneFast",))
    fixed(first, 2, True, ("bn254FixedPairingProductIsOne",))
    buf([(G1, G2)], False)
    # -- G1 decoding: valid encodings (both y parities, published Sprout points, x = 0)
    d1(enc1(neg1(G1)))
    for pa, pa2 in SPROUT:
        d1(bytes.fromhex(pa))
        d1(bytes.fromhex(pa2))
    for k in [2, r - 1] + [rng.randrange(2, r) for _ in range(4)]:
        d1(enc1(mul1(k)))
    d1(b"\x02" + bytes(32))                              # x = 0: 3 is not a square mod p
    # rejected: non-canonical x (p + 1 would be G1's x = 1 if reduced), off the curve,
    # wrong prefixes and lengths
    d1(b"\x02" + (p + 1).to_bytes(32, "big"))
    d1(b"\x03" + (2**256 - 1).to_bytes(32, "big"))
    x = 1
    while sqrt1(x ** 3 + 3) is not None:
        x += 1
    d1(b"\x02" + x.to_bytes(32, "big"))
    for lead in (0x00, 0x01, 0x04, 0x06, 0x0a, 0x12, 0x82, 0xff):
        d1(bytes([lead]) + enc1(G1)[1:])
    d1(enc1(G1)[:32])
    d1(enc1(G1) + b"\x00")
    d1(enc2(G2))
    # -- G2 decoding: both flags, the Sprout key's alpha-A, multiples of G2
    d2(enc2((G2[0], f2neg(G2[1]))))
    d2(enc2(alpha))
    for k in [2, r - 1] + [rng.randrange(2, r) for _ in range(3)]:
        d2(enc2(mul2(k)))
    # rejected: on the twist but not in G2, off the twist, x.c1 = p (FE2IP(x) >= p^2),
    # FE2IP(x) >= 2^256 p (the quotient does not fit), wrong prefixes and lengths
    x = (1, 0)
    while True:
        y = sqrt2(f2add(f2mul(f2mul(x, x), x), B2))
        if y is not None and g_mul(r, (x, y), F2) is not None:
            break
        x = (x[0] + 1, 0)
    d2(b"\x0a" + fe2ip(x).to_bytes(64, "big"))
    d2(b"\x0b" + fe2ip(x).to_bytes(64, "big"))
    x = (1, 0)
    while sqrt2(f2add(f2mul(f2mul(x, x), x), B2)) is not None:
        x = (x[0] + 1, 0)
    d2(b"\x0a" + fe2ip(x).to_bytes(64, "big"))
    gx = fe2ip(G2[0])
    d2(b"\x0a" + (gx + p * p).to_bytes(64, "big"))      # x.c1 + p: the same x if reduced
    d2(b"\x0a" + (2**512 - 1).to_bytes(64, "big"))
    d2(b"\x0a" + (p * 2**256).to_bytes(64, "big"))
    for lead in (0x02, 0x03, 0x08, 0x0c, 0x1a, 0x8a):
        d2(bytes([lead]) + enc2(G2)[1:])
    d2(enc2(G2)[:64])
    d2(enc2(G2) + b"\x00")
    d2(enc1(G1))
    # -- go-ethereum's pairing checks, the points through the decoders first
    seen = set()
    for _, pairs, _ in vectors:
        for P, Q in pairs:
            if P is not None and ("g1", P) not in seen:
                seen.add(("g1", P))
                d1(enc1(P))
            if Q is not None and ("g2", Q) not in seen:
                seen.add(("g2", Q))
                d2(enc2(Q))
    for name, pairs, verdict in vectors:
        buf(pairs, verdict)
    for name, pairs, verdict in vectors:
        if name in ("jeff1", "jeff4", "jeff6", "one_point"):
            fixed(pairs + [(G1, G2)] * (3 - len(pairs)), len(pairs), verdict)
    # -- the Sprout equation e(A, alpha_A) e(-A', G2) = 1 of the first proof
    A, A2 = dec1(bytes.fromhex(SPROUT[0][0])), dec1(bytes.fromhex(SPROUT[0][1]))
    buf([(A, alpha), (neg1(A2), G2)], True)
    buf([(A, alpha), (A2, G2)], False)
    # -- products of multiples: e(aP, bQ) e(-abP, Q) = 1, and ones that are not 1
    a, bb, c, d = (rng.randrange(2, r) for _ in range(4))
    buf([(mul1(a), mul2(bb)), (mul1(-a * bb), G2)], True)
    buf([(mul1(a), mul2(bb)), (mul1(a * bb), G2)], False)
    buf([(mul1(a), mul2(bb)), (G1, mul2(-a * bb))], True)
    buf([(mul1(a), mul2(bb)), (mul1(c), mul2(d)), (mul1(-(a * bb + c * d)), G2)], True)
    buf([(mul1(a), mul2(bb)), (mul1(c), mul2(d)), (mul1(-(a * bb + c * d) + 1), G2)], False)
    buf([(mul1(a), mul2(bb)), (mul1(-a), mul2(bb))], True)
    buf([(mul1(a), mul2(bb))] * 2 + [(mul1(-2 * a), mul2(bb))], True)
    # the same products from points not in affine form (Z != 1)
    zs = [(rng.randrange(2, p), (rng.randrange(1, p), rng.randrange(1, p))) for _ in range(2)]
    buf([(mul1(a), mul2(bb)), (mul1(-a * bb), G2)], True, zs)
    buf([(mul1(a), mul2(bb)), (mul1(a * bb), G2)], False, zs)
    # identities are skipped: e(O, Q) = e(P, O) = 1
    buf([(None, G2), (G1, None)], True)
    buf([(None, G2), (mul1(a), mul2(bb)), (G1, None)], False)
    buf([(None, None), (mul1(a), mul2(bb)), (mul1(-a * bb), G2)], True)
    # -- the fixed variants, counts 0 to 3; the unused entries would change the answer
    P1, Q1 = mul1(a), mul2(bb)
    fixed([(G1, G2)] * 3, 0, True)
    fixed([(G1, G2), (neg1(G1), G2), (G1, G2)], 1, False)
    fixed([(None, Q1), (G1, G2), (G1, G2)], 1, True)
    fixed([(P1, Q1), (mul1(-a * bb), G2), (G1, G2)], 2, True)
    fixed([(P1, Q1), (mul1(a * bb), G2), (neg1(G1), G2)], 2, False)
    fixed([(P1, Q1), (mul1(c), mul2(d)), (mul1(-(a * bb + c * d)), G2)], 3, True)
    fixed([(P1, Q1), (mul1(c), mul2(d)), (mul1(a * bb + c * d), G2)], 3, False)
    fixed([(P1, Q1), (P1, None), (mul1(-a * bb), G2)], 3, True)
    fixed([(None, None), (None, Q1), (P1, None)], 3, True)
    print("\n".join(out))


if __name__ == "__main__":
    main()
