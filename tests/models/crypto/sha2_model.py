"""Shared model of SHA-256 and SHA-512 for tests/models/crypto/sha256_ref.py, sha512_ref.py and
sha2_kat.py.

Sources of truth, none of them Clever (SPEC-v1 §1.2 rule 5):
  * the NIST CAVP byte-oriented SHA vectors in tests/vectors/nist-sha (ShortMsg, LongMsg, Monte);
  * Python's hashlib, which must agree with every NIST vector used here;
  * for the streaming context, a model in this file written from FIPS 180-4 (constants
    computed from the primes), which must agree with hashlib on every message it sees.

The every-target calls cover every ShortMsg vector and four LongMsg ones; the native calls
cover every length from 0 to two blocks and one byte. The rest of the LongMsg file and the
Monte Carlo test run on C and wasm only, in tests/crypto/sha2_kat.py: the reference
interpreter is too slow to be given 100,000 hashes.
"""
import gzip
import hashlib
import os
import re
import sys
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
REF = os.path.join(ROOT, "tests", "vectors", "nist-sha")


# ---- NIST response files ----

def read_rsp(name):
    path = os.path.join(REF, name)
    if os.path.exists(path):
        return open(path, newline="").read()
    return gzip.open(path + ".gz", "rt", newline="").read()


def msg_vectors(name):
    """[(message bytes, digest bytes)] from a ShortMsg / LongMsg file."""
    out, ln, msg = [], None, None
    for line in read_rsp(name).splitlines():
        m = re.match(r"(Len|Msg|MD) = (\S+)", line.strip())
        if not m:
            continue
        k, v = m.groups()
        if k == "Len":
            ln = int(v)
        elif k == "Msg":
            msg = bytes.fromhex(v)[: ln // 8]  # Len = 0 is written as Msg = 00
        else:
            out.append((msg, bytes.fromhex(v)))
    return out


def monte_vectors(name):
    """(seed, [digest of checkpoint 0..99]) from a Monte file."""
    seed, mds = None, []
    for line in read_rsp(name).splitlines():
        m = re.match(r"(Seed|MD) = (\S+)", line.strip())
        if m and m.group(1) == "Seed":
            seed = bytes.fromhex(m.group(2))
        elif m:
            mds.append(bytes.fromhex(m.group(2)))
    return seed, mds


# ---- FIPS 180-4 model (only what hashlib does not expose: the chaining state) ----

def _primes(n):
    ps, c = [], 2
    while len(ps) < n:
        if all(c % p for p in ps):
            ps.append(c)
        c += 1
    return ps


def _icbrt(n):
    """The integer cube root, by Newton's method from above (a float is off by too much)."""
    x = 1 << -(-n.bit_length() // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    assert x ** 3 <= n < (x + 1) ** 3
    return x


class Sha2:
    """SHA-256 (w = 32) or SHA-512 (w = 64) with the context layout of the .clvr files:
    eight little-endian state words, the partial block, the byte count (8 bytes, LE)."""

    def __init__(self, w):
        self.w = w
        self.mask = (1 << w) - 1
        self.block = w * 2  # bytes per block
        self.rounds = 64 if w == 32 else 80
        self.name = "sha256" if w == 32 else "sha512"
        self.dlen = w  # digest bytes
        self.ctx_len = w + self.block + 8
        self.k = [_icbrt(p << (3 * w)) & self.mask for p in _primes(self.rounds)]
        self.iv = [isqrt(p << (2 * w)) & self.mask for p in _primes(8)]
        self.rot = ((2, 13, 22), (6, 11, 25), (7, 18, 3), (17, 19, 10)) if w == 32 else \
                   ((28, 34, 39), (14, 18, 41), (1, 8, 7), (19, 61, 6))
        self.hashlib = hashlib.sha256 if w == 32 else hashlib.sha512

    def rotr(self, x, n):
        return ((x >> n) | (x << (self.w - n))) & self.mask

    def compress(self, st, blk):
        r, m, wb = self.rotr, self.mask, self.w // 8
        (a0, a1, a2), (b0, b1, b2), (c0, c1, c2), (d0, d1, d2) = self.rot
        w = [int.from_bytes(blk[wb * i: wb * i + wb], "big") for i in range(16)]
        for t in range(16, self.rounds):
            s0 = r(w[t - 15], c0) ^ r(w[t - 15], c1) ^ (w[t - 15] >> c2)
            s1 = r(w[t - 2], d0) ^ r(w[t - 2], d1) ^ (w[t - 2] >> d2)
            w.append((s1 + w[t - 7] + s0 + w[t - 16]) & m)
        a, b, c, d, e, f, g, h = st
        for t in range(self.rounds):
            t1 = (h + (r(e, b0) ^ r(e, b1) ^ r(e, b2)) + ((e & f) ^ (~e & m & g)) + self.k[t] + w[t]) & m
            t2 = ((r(a, a0) ^ r(a, a1) ^ r(a, a2)) + ((a & b) ^ (a & c) ^ (b & c))) & m
            a, b, c, d, e, f, g, h = (t1 + t2) & m, a, b, c, (d + t1) & m, e, f, g
        return [(x + y) & m for x, y in zip(st, (a, b, c, d, e, f, g, h))]

    # context <-> (state, buffer, total)
    def pack(self, st, buf, total):
        return b"".join(x.to_bytes(self.w // 8, "little") for x in st) + bytes(buf) + total.to_bytes(8, "little")

    def unpack(self, ctx):
        wb = self.w // 8
        st = [int.from_bytes(ctx[wb * i: wb * i + wb], "little") for i in range(8)]
        return st, bytearray(ctx[self.w: self.w + self.block]), int.from_bytes(ctx[-8:], "little")

    def init(self):
        return self.pack(self.iv, bytes(self.block), 0)

    def update(self, ctx, msg):
        """Mirrors `shaN_update`, stale buffer bytes included."""
        st, buf, total = self.unpack(ctx)
        B = self.block
        have = total % B
        if total + len(msg) >= 1 << 64:
            raise OverflowError
        total += len(msg)
        if len(msg) < B - have:
            buf[have: have + len(msg)] = msg
            return self.pack(st, buf, total)
        off = 0
        if have:
            off = B - have
            buf[have:] = msg[:off]
            st = self.compress(st, buf)
        while len(msg) - off >= B:
            st = self.compress(st, msg[off: off + B])
            off += B
        buf[: len(msg) - off] = msg[off:]
        return self.pack(st, buf, total)

    def final(self, ctx):
        st, buf, total = self.unpack(ctx)
        n = total % self.block
        if total * 8 >= 1 << 64 and self.w == 32:
            raise OverflowError
        lenb = self.w // 4  # bytes of the length field
        pad = bytes(buf[:n]) + b"\x80"
        pad += bytes((-len(pad) - lenb) % self.block) + (total * 8).to_bytes(lenb, "big")
        for i in range(0, len(pad), self.block):
            st = self.compress(st, pad[i: i + self.block])
        return b"".join(x.to_bytes(self.w // 8, "big") for x in st)


# ---- .expect rendering ----

def arr(b):
    return "[" + ",".join(str(x) for x in b) + "]"


def shown(b):
    return "[" + ", ".join(str(x) for x in b) + "]"


def expect_lines(alg):
    name, dl = alg.name, alg.dlen
    short = msg_vectors(f"SHA{alg.w * 8}ShortMsg.rsp")
    long_ = msg_vectors(f"SHA{alg.w * 8}LongMsg.rsp")
    for m, md in short + long_:
        assert alg.hashlib(m).digest() == md, "hashlib disagrees with a NIST vector"
    zero = arr(bytes(dl))
    out = []

    def call(fn, args, *result):
        out.append(f">>> {fn} {' '.join(args)}")
        out.extend(result)

    # one-shot: every short vector; the first two, a middle one and the longest long one
    picked = short + [long_[0], long_[1], long_[len(long_) // 2], long_[-1]]
    for m, md in picked:
        call(name, [zero, arr(m)], "()", f"out = {shown(md)}")
    # the specification-style function and the portable one (the reference of the
    # hardware path) on the block-boundary lengths and one long message
    B = alg.block
    edge = [0, 1, B - 2 * alg.w // 8 - 1, B - 2 * alg.w // 8, B - 1, B, B + 1, 2 * B - 1, 2 * B]
    for n in edge:
        m = bytes((7 * i + n) & 0xFF for i in range(n))
        md = alg.hashlib(m).digest()
        call(name + "_spec", [zero, arr(m)], "()", f"out = {shown(md)}")
        call(name + "_portable", [zero, arr(m)], "()", f"out = {shown(md)}")
        if n > len(short[-1][0]):
            call(name, [zero, arr(m)], "()", f"out = {shown(md)}")
    m, md = long_[1]
    call(name + "_spec", [zero, arr(m)], "()", f"out = {shown(md)}")
    call(name + "_portable", [zero, arr(m)], "()", f"out = {shown(md)}")
    # a digest buffer that is not zero on entry is overwritten completely
    call(name, [arr(bytes([0xAA]) * dl), arr(b"abc")], "()", f"out = {shown(alg.hashlib(b'abc').digest())}")

    # streaming: each step starts from the model's context after the previous step, and
    # `final` (which leaves the context alone) is taken after every step
    ctx0 = alg.init()
    call(name + "_init", [arr(bytes([0x55]) * alg.ctx_len)], "()", f"ctx = {shown(ctx0)}")
    msg = bytes((i * 131 + 17) & 0xFF for i in range(5 * B + 3))
    plans = [
        [0, 1, B - 2, 1, 1, B, 2 * B + 5],        # fill the block exactly, then whole blocks
        [B - 1, 1, 0, B + 1, B - 1],              # boundary on both sides
        [3 * B, 7, B - 7, 2],                     # whole blocks first
        [5, 2 * B + 7, 0, 1],                     # partial, then enough to cross twice
        [B // 2] * 5,                             # equal halves
    ]
    for plan in plans:
        ctx, off = ctx0, 0
        call(name + "_final", [arr(ctx), zero], "()", f"out = {shown(alg.hashlib(b'').digest())}")
        for n in plan:
            part = msg[off: off + n]
            nxt = alg.update(ctx, part)
            call(name + "_update", [arr(ctx), arr(part)], "()", f"ctx = {shown(nxt)}")
            ctx, off = nxt, off + n
            md = alg.final(ctx)
            assert md == alg.hashlib(msg[:off]).digest(), "the streaming model disagrees with hashlib"
            call(name + "_final", [arr(ctx), zero], "()", f"out = {shown(md)}")

    # traps: the byte counter passing 2^64, and (SHA-256 only) a bit length of 2^64 or more
    st, buf, _ = alg.unpack(ctx0)
    near = alg.pack(st, buf, (1 << 64) - 2)
    call(name + "_update", [arr(near), arr(b"a")], "()",
         f"ctx = {shown(alg.update(near, b'a'))}")
    call(name + "_update", [arr(near), arr(b"ab")], "trap: overflow")
    call(name + "_update", [arr(near), arr(bytes(3 * B))], "trap: overflow")
    edge_ctx = alg.pack(st, buf, (1 << 61) - 1)
    call(name + "_final", [arr(edge_ctx), zero], "()", f"out = {shown(alg.final(edge_ctx))}")
    big = alg.pack(st, buf, 1 << 61)
    if alg.w == 32:
        call(name + "_final", [arr(big), zero], "trap: overflow")
    else:
        call(name + "_final", [arr(big), zero], "()", f"out = {shown(alg.final(big))}")
        top = alg.pack(st, buf, (1 << 64) - 1)
        call(name + "_final", [arr(top), zero], "()", f"out = {shown(alg.final(top))}")
    return out


def check_consts(alg):
    """The K and IV tables in the .clvr source are the ones FIPS 180-4 defines."""
    src = open(os.path.join(ROOT, "lib", "crypto", "src", "hash", alg.name + ".clvr")).read()
    ok = True
    for cname, want in (("K", alg.k), ("IV", alg.iv)):
        m = re.search(r"const %s: Array<U%d, %d> = \[(.*?)\]" % (cname, alg.w, len(want)), src, re.S)
        got = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F_]+", m.group(1))] if m else None
        if got != want:
            print(f"lib/crypto/{alg.name}.clvr: const {cname} is not the FIPS 180-4 table", file=sys.stderr)
            ok = False
    return ok


def native_lines(alg):
    """Calls for C and wasm only: every length from 0 to two blocks and one byte through
    the one-shot export and the portable one, each against hashlib."""
    zero = arr(bytes(alg.dlen))
    out = []
    for n in range(2 * alg.block + 2):
        m = bytes((i * 167 + n * 13 + 5) & 0xFF for i in range(n))
        for fn in (alg.name, alg.name + "_portable"):
            out.append(f">>> {fn} {zero} {arr(m)}")
            out.extend(["()", f"out = {shown(alg.hashlib(m).digest())}"])
    return out


def main(w, argv):
    """`expect` / `native` print a file, `write` writes both, `consts` checks the tables."""
    alg = Sha2(w)
    mode = argv[0] if argv else ""
    if mode == "expect":
        print("\n".join(expect_lines(alg)))
    elif mode == "native":
        print("\n".join(native_lines(alg)))
    elif mode == "write":
        for suffix, lines in ((".expect", expect_lines(alg)), (".native.expect", native_lines(alg))):
            path = os.path.join(HERE, alg.name + suffix)
            open(path, "w").write("\n".join(lines) + "\n")
            print(f"wrote {os.path.relpath(path, ROOT)} ({len([l for l in lines if l.startswith('>>>')])} calls)")
    elif mode == "consts":
        return 0 if check_consts(alg) else 1
    else:
        print(f"usage: {sys.argv[0]} expect|native|write|consts", file=sys.stderr)
        return 2
    return 0
