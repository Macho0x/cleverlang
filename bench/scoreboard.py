#!/usr/bin/env python3
"""The scoreboard: every crypto workload Clever has, timed in one alternating session.

Rows (`--list` prints them): SHA-256, SHA-512, BLAKE2b-512 and SHA3-256 at 64 B, 1 KiB and
1 MiB; the ChaCha20-Poly1305 seal at the same sizes (no competitor yet); X25519; Ed25519
verification; ML-KEM-768 keygen, encaps and decaps; Poseidon2
(canonical and lazy); the Pasta Fp / Fq multiply and square latencies and multiply
throughput; the Vesta MSM at 256, 2,048 and 16,384 terms, one thread; secp256k1 and P-256
ECDH and the BLS12-381 pairing (the curve kit, SPEC-v3 §16); the collections of
lib/std/collections.clvr on 10^5 elements (sorts, binary search, Deque, MinHeap; SPEC-v3 §17.4;
their Rust side is bench/vec/run.sh). Each row runs the
same C driver as bench/crypto/{sha2,x25519,pasta} (or bench/scoreboard/{aead,mlkem,perm,curve,vecops}.c), with
the implementation chosen at link time, and every implementation of a row must print the
same checksum.

Implementations of a row:

  now          this checkout: its `clever c` output, clang -O3 -mcpu=native
  LABEL        --checkout LABEL=DIR: the same from another checkout (DIR's compiler
               DIR/.lake/build/bin/clever and DIR's sources and runtime), so that Clever at
               two commits runs in one session; rows whose source DIR lacks are skipped.
               --clever-args LABEL=ARGS adds `clever c` arguments for one tree (a pass
               turned off: --checkout nosched=. --clever-args "nosched=--opt-off sched")
  competitors  --competitors: the fastest honest configuration of the state of the art,
               built here from pinned crates (cargo --locked):
                 SHA-2     Rust sha2 0.11.1 (hardware SHA, -C target-cpu=native) and
                           OpenSSL 3 (EVP with the digest fetched once: openssl_shim.c)
                 BLAKE2b   blake2b_simd 1.0.3; SHA-3  RustCrypto sha3 0.10.8 (`asm`)
                 X25519 /  dalek (-C target-cpu=native) and AWS-LC s2n-bignum assembly,
                 Ed25519   its `_alt` code (the Apple-core path, rust-awslc/src/lib.rs)
                 ML-KEM    libcrux-ml-kem 0.0.11, NEON instantiation
                 Poseidon2 Plonky3 p3-goldilocks 0.8.0 (bench/poseidon2/rust)
                 Pasta     zakura-pasta-curves 4.0.0 as Zakura deploys it on aarch64
                           (assembly field multiply; the generic GLV multiexp)
                 secp256k1 RustCrypto k256 0.13.4 and p256 0.13.2 (-C target-cpu=native;
                 / P-256   no assembly exists for them) and AWS-LC 0.47 (EC_POINT_mul: its
                           P-256 assembly; generic Montgomery code for secp256k1)
                 BLS12-381 blst 0.3.16 with its assembly (miller_loop + final_exp)

Protocol: a fresh process per measurement; one discarded warm-up round, then --rounds
rounds, the order alternating and reversed every other round; the iteration count of a row
is calibrated once (on `now`) so that a process times about --target-ms. Per implementation:
median and fastest; against `now`: the median of the paired ratios now / it (below 1: now
is faster) and the rounds now won. A ratio within 5% of 1 is a tie. Against a checkout,
above 1.05 with now losing at least two thirds of the rounds is a REGRESSION (exit status 3
with --guard). The load average is recorded at the start and end and per row.

Where to run it: on the macOS host, never in a VM (there clang's -mcpu=native is generic and
the machine is shared). Every tree's compiler must be built (`lake build clever` in DIR).
The script generates the C (`clever c`), builds, then takes the host benchmark lock (a
directory, see --lock: held only while timing, stale when its key file is 45 minutes old)
and times. --gen-only and --no-gen split generation from timing. It runs once per batch of
merges (SPEC-v3 §0.3 rule 8), for the rows the batch affected with --rows (fnmatch patterns
over row keys and groups, comma-separated):

  python3 bench/scoreboard.py --rows PATTERNS --competitors --checkout before=DIR

While optimizing, a worker may time just its rows with --rounds 5 and no quiet-host wait.

  python3 bench/scoreboard.py [--rows PATTERNS] [--rounds 15] [--competitors]
      [--checkout LABEL=DIR ...] [--json F] [--md F] [--guard] [--list]
"""
import argparse
import fnmatch
import importlib.util
import json
import os
import platform
import re
import shlex
import statistics
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BENCH = os.path.join(ROOT, "bench")
OUT = os.path.join(ROOT, "out", "scoreboard")
SHA2 = os.path.join(BENCH, "crypto", "sha2")
X255 = os.path.join(BENCH, "crypto", "x25519")
PASTA = os.path.join(BENCH, "crypto", "pasta")
SB = os.path.join(BENCH, "scoreboard")
DARWIN = sys.platform == "darwin"
LINUX_LIBS = [] if DARWIN else ["-lpthread", "-ldl", "-lm"]
if DARWIN:
    CFLAGS = ["-O3", "-mcpu=native"]
elif platform.machine() == "aarch64":
    # Linux aarch64 (not for timing): -mcpu=native may be generic there, without the SHA2/SHA3
    # extensions the hash libraries select at C compile time (bench/crypto/sha2/bench.py)
    CFLAGS = ["-O3", "-march=armv8.2-a+sha2+sha3"]
else:
    CFLAGS = ["-O3", "-march=native"]

# Vesta MSM: n -> c (the window of bench/crypto/pasta/bench.py's MSM table)
MSM_C = {256: 8, 2048: 10, 16384: 13}
# fixed-base MSM: n -> c (bench/crypto/pasta/bench.py FIXED_C, one thread); Zakura's prepared
# path is timed below 16,384 terms only, as in bench.py
FIXED_C = {256: 10, 2048: 13, 16384: 16}


class Row:
    def __init__(self, key, group, title, src, kind, sym, argv, iters, comps=(), per_iter=1,
                 size=None, unit="ns", carg="clever", needs=None):
        self.key, self.group, self.title, self.src, self.kind, self.sym = key, group, title, src, kind, sym
        self.argv = argv          # iters -> driver arguments
        self.iters = iters        # probe iteration count
        self.comps = list(comps)  # (label, competitor build key, symbol or impl argument)
        self.per_iter = per_iter  # operations the reported ns cover per iteration
        self.size = size          # message bytes (hash rows: MiB/s in the report)
        self.unit = unit
        self.carg = carg          # the Clever implementation's @impl argument
        self.needs = needs        # C function a tree's object must define (else the tree is skipped)


def hash_rows():
    rows = []
    algos = [
        ("sha256", "SHA-256", "lib/crypto/src/hash/sha256.clvr", "sha256", 32,
         [("Rust sha2 hw", "rust-sha2", "rust_sha256"), ("OpenSSL", "openssl", "ossl_sha256")]),
        ("sha512", "SHA-512", "lib/crypto/src/hash/sha512.clvr", "sha512", 64,
         [("Rust sha2 hw", "rust-sha2", "rust_sha512"), ("OpenSSL", "openssl", "ossl_sha512")]),
        ("blake2b", "BLAKE2b-512", "lib/crypto/src/hash/blake2b.clvr", "blake2b512", 64,
         [("blake2b_simd", "rust-hash", "rs_blake2b512")]),
        ("sha3-256", "SHA3-256", "lib/crypto/src/hash/keccak.clvr", "sha3_256", 32,
         [("Rust sha3", "rust-hash", "rs_sha3_256")]),
    ]
    for key, name, src, sym, dlen, comps in algos:
        for size, sname in ((64, "64 B"), (1024, "1 KiB"), (1048576, "1 MiB")):
            rows.append(Row(f"{key}-{sname.replace(' ', '').lower()}", key, f"{name}, {sname}", src,
                            ("hash", dlen), sym, (lambda s: lambda it: [str(s), str(it)])(size),
                            max(4, 2_000_000 // (size + 64)), comps, size=size))
    return rows


ROWS = hash_rows() + [
    Row("x25519", "x25519", "X25519 (RFC 7748 iteration)", "lib/crypto/src/ec/x25519.clvr", "x25519",
        "x25519", lambda it: [str(it)], 200,
        [("dalek", "dalek", "base_x25519"), ("AWS-LC _alt", "awslc", "awslcalt_x25519")]),
    Row("ed25519", "ed25519", "Ed25519 verify (32 keys, 32-156 B messages)", "lib/crypto/src/ec/ed25519.clvr",
        "ed25519", "ed25519_verify", lambda it: [str(it)], 200,
        [("dalek", "dalek", "base_ed25519_verify"), ("AWS-LC _alt", "awslc", "awslcalt_ed25519_verify")]),
] + [
    # written blind from RFC 8439 (lib/crypto/src/aead/chacha20poly1305.clvr); no competitor yet
    Row(f"chacha20poly1305-{sname.replace(' ', '').lower()}", "chacha20poly1305",
        f"ChaCha20-Poly1305 seal, {sname}", "lib/crypto/src/aead/chacha20poly1305.clvr", "aead",
        "chacha20poly1305_seal", (lambda s: lambda it: [str(s), str(it)])(size),
        max(4, 2_000_000 // (size + 64)), size=size)
    for size, sname in ((64, "64 B"), (1024, "1 KiB"), (1048576, "1 MiB"))
] + [
    Row(f"mlkem768-{op}", "mlkem768", f"ML-KEM-768 {op}", "lib/crypto/src/pq/mlkem768.clvr", "mlkem", None,
        (lambda o: lambda it: [o, str(it)])(op), 200, [("libcrux neon", "libcrux", "rs_")])
    for op in ("keygen", "encaps", "decaps")
] + [
    Row("poseidon2", "poseidon2", "Poseidon2 permutation (Goldilocks, width 12), canonical",
        "examples/poseidon2.clvr", "perm", "perm_chain_xor", lambda it: ["1000", str(it)], 4,
        [("Plonky3", "poseidon", "perm_chain_xor")], per_iter=1000),
    Row("poseidon2-lazy", "poseidon2", "Poseidon2 permutation, lazy reduction",
        "examples/poseidon2_lazy.clvr", "perm", "perm_chain_xor_fast", lambda it: ["1000", str(it)], 4,
        [("Plonky3", "poseidon", "perm_chain_xor")], per_iter=1000),
] + [
    Row(f"{f}-{op}", "pasta", f"Pasta {f.upper()} {title}", "lib/crypto/src/zk/pasta.clvr", "pasta", None,
        (lambda f, op: lambda it: ["field", "@impl", f, op, str(it)])(f, op), 200_000,
        [("Zakura", "zakura", "zakura")])
    for f in ("fp", "fq")
    for op, title in (("mul", "multiply latency"), ("sq", "square latency"),
                      ("tput", "multiply throughput (4 chains)"))
] + [
    Row(f"msm-{n}", "msm", f"Vesta MSM, {n:,} terms, one thread (c = {c})", "lib/crypto/src/zk/vesta.clvr",
        "pasta", None, (lambda n, c: lambda it: ["msm", "@impl", f"@data{n}", str(n), str(c), str(it)])(n, c),
        2, [("Zakura", "zakura", "zakura")], unit="us")
    for n, c in MSM_C.items()
] + [
    # the curve kit (SPEC-v3 §16, bench/scoreboard/curve.c): ECDH = SEC 1 decoding of a fixed
    # point and the constant-time variable-base multiplication, chained d <- x([d] Q)
    Row("k256-ecdh", "curves", "secp256k1 ECDH (decode Q, constant-time [d] Q)", "lib/crypto/src/ec/ecdsa.clvr",
        "curve", "k256_ecdh", lambda it: ["k256", str(it)], 20,
        [("RustCrypto k256", "rust-curves", "rs_k256_ecdh"), ("AWS-LC", "rust-curves", "awslc_k256_ecdh")],
        unit="us"),
    Row("p256-ecdh", "curves", "P-256 ECDH (decode Q, constant-time [d] Q)", "lib/crypto/src/ec/ecdsa.clvr",
        "curve", "p256_ecdh", lambda it: ["p256", str(it)], 20,
        [("RustCrypto p256", "rust-curves", "rs_p256_ecdh"), ("AWS-LC", "rust-curves", "awslc_p256_ecdh")],
        unit="us"),
    Row("bls12381-pairing", "curves", "BLS12-381 pairing e(G1, G2) from encodings", "lib/crypto/src/zk/bls12381.clvr",
        "curve-pair", "bls_pair", lambda it: ["pair", str(it)], 2, [("blst asm", "rust-curves", "blst_pair")],
        unit="us"),
] + [
    Row(f"msm-fixed-{n}", "msm-fixed", f"Vesta fixed-base MSM, {n:,} terms, one thread (c = {c})",
        "lib/crypto/src/zk/vesta.clvr", "pasta", None,
        (lambda n, c: lambda it: ["msm", "@impl", f"@data{n}", str(n), str(c), str(it)])(n, c),
        2, [("Zakura prepared", "zakura", "prepared")] if n < 16384 else [], unit="us",
        carg="fixed", needs="vesta_msm_fixed")
    for n, c in FIXED_C.items()
]


# the collections (SPEC-v3 §17.4): exports of bench/vec/vec.clvr over 10^5 elements, ns per
# element (input building included, as in bench/vec/run.sh, whose Rust twin is the competitor)
VEC_OPS = [
    ("sort-u64", "u64Sort", "Buf<U64>.sort() (stable), random"),
    ("sort-unstable-u64", "u64SortU", "Buf<U64>.sortUnstable(), random"),
    ("sort-records", "recSort", "sortBy key of a 24-byte record (stable)"),
    ("sort-unstable-records", "recSortU", "sortUnstableBy key of a 24-byte record"),
    ("sort-dups-u64", "dupSort", "Buf<U64>.sort(), n/16 distinct keys"),
    ("sort-strings", "strSort", "Buf<String>.sort()"),
    ("binary-search", "binSearch", "binarySearch + upperBound, n queries"),
    ("deque", "deque", "Deque: 2 pushBack + popFront per step, a pushFront + popBack every 8th"),
    ("min-heap", "heap", "MinHeap: n push, n pop"),
]
ROWS += [
    Row(f"vec-{key}", "vec", f"{title}, 10^5", "bench/vec/vec.clvr", "vec", sym,
        lambda it: ["100000", str(it)], 3, (), per_iter=1)
    for key, sym, title in VEC_OPS
]


def sh(cmd, **kw):
    p = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if p.returncode != 0:
        raise RuntimeError(f"command failed: {' '.join(cmd)}\n{p.stdout[-2000:]}\n{p.stderr[-4000:]}")
    return p.stdout


def slug(s):
    return "".join(ch if ch.isalnum() or ch in "-_." else "_" for ch in s.lower())


def select(patterns):
    if not patterns:
        return list(ROWS)
    pats = [p.strip() for p in patterns.split(",") if p.strip()]
    rows = [r for r in ROWS if any(fnmatch.fnmatch(r.key, p) or fnmatch.fnmatch(r.group, p) for p in pats)]
    if not rows:
        sys.exit(f"--rows {patterns}: no row matches (see --list)")
    return rows


def trees_of(o):
    trees = [("now", ROOT)]
    for spec in o.checkout:
        label, _, tree = spec.partition("=")
        if not tree or label == "now" or any(label == t for t, _ in trees):
            sys.exit(f"--checkout {spec}: want a new LABEL=DIR")
        trees.append((label, os.path.abspath(tree)))
    return trees


# ---------------------------------------------------------------- C generation (clever c)

def generate(o, rows, trees):
    """`clever c` every row source of every tree into OUT/gen/<label>/. Writes OUT/gen/manifest.json: label -> src -> C file or null."""
    man = {"trees": {}}
    cargs = {}
    for spec in o.clever_args:
        label, _, args = spec.partition("=")
        if label not in dict(trees):
            sys.exit(f"--clever-args {spec}: no tree {label}")
        cargs[label] = shlex.split(args)
    for label, tree in trees:
        clever = os.path.join(tree, ".lake", "build", "bin", "clever")
        if not os.path.exists(clever):
            sys.exit(f"{label}: no compiler at {clever} (lake build clever there first)")
        commit = subprocess.run(["git", "-C", tree, "rev-parse", "--short", "HEAD"], capture_output=True,
                                text=True).stdout.strip()
        dirty = subprocess.run(["git", "-C", tree, "status", "--porcelain", "--untracked-files=no"],
                               capture_output=True, text=True).stdout.strip() != ""
        gdir = os.path.join(OUT, "gen", slug(label))
        os.makedirs(gdir, exist_ok=True)
        srcs = {}
        for src in sorted({r.src for r in rows}):
            path = os.path.join(tree, src)
            if not os.path.exists(path):  # a checkout from before lib/crypto/src/ (0.2.0 and older)
                path = os.path.join(tree, "lib/crypto", os.path.basename(src))
            if not os.path.exists(path):
                srcs[src] = None
                continue
            cfile = os.path.join(gdir, slug(src.replace("/", "_")) + ".c")
            p = subprocess.run([clever, "c", path, "-o", cfile, *cargs.get(label, [])], capture_output=True,
                               text=True)
            if p.returncode != 0:
                print(f"  {label}: clever c {src} failed, its rows are skipped:\n{p.stderr.strip()[:600]}")
                srcs[src] = None
                continue
            srcs[src] = cfile
        man["trees"][label] = {"dir": tree, "commit": commit + ("+dirty" if dirty else "") +
                               "".join(f" {a}" for a in cargs.get(label, [])), "srcs": srcs}
        print(f"generated C for {label} ({tree} at {man['trees'][label]['commit']})")
    json.dump(man, open(os.path.join(OUT, "gen", "manifest.json"), "w"), indent=1)
    return man


# ---------------------------------------------------------------- builds

def cargo(crate, tag, rustflags=""):
    tdir = os.path.join(OUT, "rust-" + tag)
    env = dict(os.environ, RUSTFLAGS=rustflags, CARGO_TARGET_DIR=tdir)
    sh(["cargo", "build", "--release", "--quiet", "--locked", "-j", "4"], cwd=crate, env=env)
    libs = [f for f in os.listdir(os.path.join(tdir, "release")) if f.endswith(".a")]
    return os.path.join(tdir, "release", libs[0])


def competitor_libs(o, keys):
    """competitor build key -> [link inputs]; a build that fails is reported and left out."""
    libs = {}
    native = "-C target-cpu=native"
    plan = {
        "rust-sha2": lambda: [cargo(os.path.join(SHA2, "rust"), "sha2-hw-native", native)],
        "openssl": lambda: openssl(o),
        "rust-hash": lambda: [cargo(os.path.join(SB, "rust-hash"), "hash", native)],
        "dalek": lambda: [cargo(os.path.join(X255, "rust"), "dalek-native", native)],
        "awslc": lambda: [cargo(os.path.join(X255, "rust-awslc"), "awslc")],
        "libcrux": lambda: [cargo(os.path.join(SB, "rust-mlkem"), "mlkem", native)],
        "poseidon": lambda: [cargo(os.path.join(ROOT, "bench", "poseidon2", "rust"), "poseidon", native)],
        "zakura": lambda: [cargo(os.path.join(PASTA, "rust"), "zakura")],
        "rust-curves": lambda: [cargo(os.path.join(SB, "rust-curves"), "curves", native)],
    }
    for k in sorted(keys):
        try:
            libs[k] = plan[k]()
        except Exception as e:  # noqa: BLE001 -- a missing competitor is reported, not fatal
            print(f"competitor {k}: build failed, left out: {str(e).splitlines()[0]}")
    return libs


def openssl(o):
    lib = os.path.join(o.openssl, "lib", "libcrypto.a")
    if not os.path.exists(lib) and not DARWIN:
        lib = next((p for p in ("/usr/lib/libcrypto.so.3", "/usr/lib/aarch64-linux-gnu/libcrypto.so.3",
                                "/usr/lib64/libcrypto.so.3") if os.path.exists(p)), lib)
    if not os.path.exists(lib):
        raise RuntimeError(f"no libcrypto ({lib})")
    shim = os.path.join(OUT, "openssl_shim.o")
    sh([o.cc, "-O2", "-I", os.path.join(o.openssl, "include"), "-c", os.path.join(SHA2, "openssl_shim.c"),
        "-o", shim])
    return [shim, lib]


def defines(cfile, fn):
    """Does the generated C file define the exported function `fn`?"""
    pat = re.compile(r"^[A-Za-z_][\w \*]*\b" + re.escape(fn) + r"\([^;]*$", re.M)
    return pat.search(open(cfile).read()) is not None


def build(o, rows, man, comp_libs):
    """-> {row key: [(impl label, kind 'clever'|'comp', argv prefix, impl argument)]}"""
    bdir = os.path.join(OUT, "build")
    os.makedirs(bdir, exist_ok=True)
    objs = {}

    def clever_obj(label, src):
        k = (label, src)
        if k not in objs:
            cfile = man["trees"][label]["srcs"].get(src)
            if cfile is None:
                objs[k] = None
            else:
                obj = os.path.join(bdir, f"{slug(label)}-{os.path.basename(cfile)[:-2]}.o")
                inc = os.path.join(man["trees"][label]["dir"], "runtime")
                sh([o.cc, "-std=c11", *CFLAGS, "-w", "-I", inc, "-c", cfile, "-o", obj])
                objs[k] = obj
        return objs[k]

    exes = {}

    def link(name, cmd):
        exe = os.path.join(bdir, name)
        if exe not in exes:
            sh(cmd + ["-o", exe])
            exes[exe] = True
        return exe

    vec = os.path.join(bdir, "ed25519_vectors.h")
    if any(r.kind == "ed25519" for r in rows) and not os.path.exists(vec):
        spec = importlib.util.spec_from_file_location("x25519_bench", os.path.join(X255, "bench.py"))
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        m.write_ed25519_vectors(vec)
    weak = None
    if any(r.kind == "pasta" for r in rows):
        weak = os.path.join(bdir, "one_weak.o")
        sh([o.cc, "-O2", "-c", os.path.join(SB, "one_weak.c"), "-o", weak])
        if "zakura" not in comp_libs:
            comp_libs["zakura"] = competitor_libs(o, {"zakura"}).get("zakura")
            if comp_libs["zakura"] is None:
                sys.exit("the Pasta rows need the Zakura library (input points, one.c): build failed")

    def driver(kind, sym, inputs, tag, rt_tree=None):
        cc = [o.cc, "-O2", "-w"]
        if isinstance(kind, tuple):  # ("hash", digest bytes)
            return link(f"hash-{tag}", cc + [f"-DHASH={sym}", f"-DDLEN={kind[1]}", os.path.join(SHA2, "driver.c"),
                                             *inputs, *LINUX_LIBS])
        if kind == "x25519":
            return link(f"x25519-{tag}", cc + [f"-DFN={sym}", os.path.join(X255, "driver.c"), *inputs, *LINUX_LIBS])
        if kind == "ed25519":
            return link(f"ed25519-{tag}", cc + [f"-I{bdir}", f"-DFN={sym}", os.path.join(X255, "driver_ed25519.c"),
                                                *inputs, *LINUX_LIBS])
        if kind == "mlkem":
            return link(f"mlkem-{tag}", cc + [f"-DPFX={sym}", os.path.join(SB, "mlkem.c"), *inputs, *LINUX_LIBS])
        if kind == "aead":
            return link(f"aead-{tag}", cc + [f"-DFN={sym}", os.path.join(SB, "aead.c"), *inputs, *LINUX_LIBS])
        if kind in ("curve", "curve-pair"):
            pair = ["-DPAIR"] if kind == "curve-pair" else []
            return link(f"{kind}-{tag}", cc + pair + [f"-DFN={sym}", os.path.join(SB, "curve.c"), *inputs, *LINUX_LIBS])
        if kind == "perm":
            return link(f"perm-{tag}", cc + [f"-DFN={sym}", os.path.join(SB, "perm.c"), *inputs, *LINUX_LIBS])
        if kind == "vec":
            return link(f"vec-{tag}", cc + [f"-DFN={sym}", os.path.join(SB, "vecops.c"), *inputs, *LINUX_LIBS])
        if kind == "pasta":
            rt = os.path.join(rt_tree or ROOT, "runtime", "clever_rt.c")
            return link(f"one-{tag}", cc + ["-DCLEVER_RT_FORCE_PTHREAD", os.path.join(PASTA, "one.c"), *inputs,
                                            weak, rt, *comp_libs["zakura"], "-lpthread", *LINUX_LIBS])
        raise ValueError(kind)

    plan = {}
    zakura_one = None
    for r in rows:
        impls = []
        for label in man["trees"]:
            obj = clever_obj(label, r.src)
            if obj is None or (r.needs and not defines(man["trees"][label]["srcs"][r.src], r.needs)):
                continue
            tag = f"{slug(label)}-{r.key}" if r.kind != "pasta" else f"{slug(label)}-{r.group}"
            sym = r.sym if r.kind != "mlkem" else ""
            exe = driver(r.kind, sym, [obj], tag, man["trees"][label]["dir"])
            impls.append((label, "clever", exe, r.carg))
            if r.kind == "pasta" and zakura_one is None:
                zakura_one = exe
        if o.competitors:
            for clabel, ckey, csym in r.comps:
                if ckey not in comp_libs or comp_libs[ckey] is None:
                    continue
                if r.kind == "pasta":
                    impls.append((clabel, "comp", zakura_one, csym))
                    continue
                exe = driver(r.kind, csym, comp_libs[ckey], f"{slug(clabel)}-{r.key}")
                impls.append((clabel, "comp", exe, csym))
        if not impls or impls[0][0] != "now":
            print(f"row {r.key}: `now` has no build, skipped")
            continue
        plan[r.key] = impls
    return plan, zakura_one


# ---------------------------------------------------------------- timing

def lock_dir(o):
    if o.lock:
        return None if o.lock == "none" else o.lock
    if os.environ.get("CLEVER_BENCH_LOCK"):
        return os.environ["CLEVER_BENCH_LOCK"]
    parent = os.path.dirname(ROOT)
    if os.path.basename(parent).endswith("-wt"):
        return os.path.join(parent, ".hostbench.lock")
    if os.path.isdir(ROOT + "-wt"):
        return os.path.join(ROOT + "-wt", ".hostbench.lock")
    return None


def acquire(path, key):
    while True:
        try:
            os.mkdir(path)
            open(os.path.join(path, "key"), "w").write(f"{key} {time.ctime()} pid {os.getpid()}\n")
            return
        except FileExistsError:
            try:
                kf = os.path.join(path, "key")
                age = time.time() - os.stat(kf if os.path.exists(kf) else path).st_mtime
            except FileNotFoundError:
                continue
            if age > 45 * 60:
                print(f"removing stale lock {path} ({age / 60:.0f} min old)")
                subprocess.run(["rm", "-rf", path])
                continue
            try:
                who = open(os.path.join(path, "key")).read().strip()
            except OSError:
                who = "?"
            print(f"waiting for the bench lock {path} (held by {who})", flush=True)
            time.sleep(30)


# one thread everywhere: Zakura's multiexp would otherwise spread over a rayon pool, and
# runtime/clever_rt.c sizes its pool from CLEVER_THREADS
ENV1 = dict(os.environ, RAYON_NUM_THREADS="1", CLEVER_THREADS="1")


def run_impl(cmd):
    out = sh(cmd, env=ENV1).split()
    return out[0], float(out[1])


def measure(o, rows, plan, man, zakura_one):
    datas = {}
    report = {"machine": machine(), "cc": sh([o.cc, "--version"]).splitlines()[0], "cflags": CFLAGS,
              "rounds": o.rounds, "target_ms": o.target_ms, "trees": {l: {"commit": t["commit"], "dir": t["dir"]}
                                                                      for l, t in man["trees"].items()},
              "competitors": o.competitors, "load_start": os.getloadavg(), "rows": []}
    t_start = time.time()
    for r in rows:
        if r.key not in plan:
            continue
        impls = plan[r.key]

        def cmd(impl, iters):
            _, _, exe, arg = impl
            out = []
            for a in r.argv(iters):
                if a == "@impl":
                    a = arg
                elif a.startswith("@data"):
                    n = int(a[5:])
                    if n not in datas:
                        datas[n] = os.path.join(OUT, f"msm-{n}.bin")
                        if not os.path.exists(datas[n]):
                            sh([zakura_one, "gen", datas[n], str(n)])
                    a = datas[n]
                out.append(a)
            return [exe] + out

        # calibrate on `now`
        _, ns = run_impl(cmd(impls[0], r.iters))
        iters = max(1, int(o.target_ms * 1e6 / (ns * r.per_iter)))
        if r.group.startswith("msm"):
            iters = max(2, iters)
        elif r.group == "pasta":
            iters = max(32, iters // 32 * 32)  # one.c runs n / 4 iterations of 4 chains
        load = os.getloadavg()
        times = {i[0]: [] for i in impls}
        sums = {}
        for rnd in range(o.rounds + 1):
            order = impls if rnd % 2 == 0 else list(reversed(impls))
            for impl in order:
                s, t = run_impl(cmd(impl, iters))
                sums.setdefault(impl[0], s)
                if s != sums[impl[0]]:
                    sys.exit(f"{r.key}: {impl[0]} is not deterministic ({s} vs {sums[impl[0]]})")
                if rnd > 0:
                    times[impl[0]].append(t)
        if len(set(sums.values())) != 1:
            sys.exit(f"{r.key}: implementations disagree: {sums}")
        scale = 1e-3 if r.unit == "us" else 1.0
        base = times["now"]
        entry = {"key": r.key, "group": r.group, "title": r.title, "unit": r.unit, "iters": iters,
                 "checksum": sums["now"], "load": load, "size": r.size, "impls": []}
        print(f"\n{r.title}: {iters} iterations per process, load {load[0]:.1f}, checksum {sums['now'][:16]}")
        print(f"  {'implementation':<18} {'median ' + r.unit:>12} {'fastest':>10} {'now / it':>9} {'now won':>8}  verdict")
        for label, kind, _, _ in impls:
            ts = times[label]
            med, fast = statistics.median(ts) * scale, min(ts) * scale
            e = {"impl": label, "kind": kind, "median": med, "fastest": fast, "samples": [t * scale for t in ts]}
            line = f"  {label:<18} {med:>12.2f} {fast:>10.2f}"
            if label != "now":
                ratios = [a / b for a, b in zip(base, ts)]
                pm = statistics.median(ratios)
                won = sum(1 for x in ratios if x < 1)
                n = len(ratios)
                if kind == "clever":
                    verdict = ("REGRESSION" if pm > 1.05 and (n - won) * 3 >= n * 2 else
                               "faster" if pm < 0.95 and won * 3 >= n * 2 else "same")
                else:
                    verdict = ("win" if pm < 0.95 and won * 3 >= n * 2 else "loss" if pm > 1.05 else "tie")
                e.update(ratio=pm, won=won, rounds=n, verdict=verdict)
                line += f" {pm:>8.3f}x {won:>4}/{n:<3}  {verdict}"
            print(line, flush=True)
            entry["impls"].append(e)
        report["rows"].append(entry)
    report["load_end"] = os.getloadavg()
    report["minutes"] = (time.time() - t_start) / 60
    return report


def machine():
    s = f"{platform.system()} {platform.machine()}"
    if DARWIN:
        try:
            s = sh(["sysctl", "-n", "machdep.cpu.brand_string"]).strip() + f" (macOS {platform.mac_ver()[0]})"
        except RuntimeError:
            pass
    elif "orbstack" in platform.release():
        s = f"OrbStack Linux VM ({platform.machine()})"
    return s


# ---------------------------------------------------------------- report

def fmt(v, unit):
    return f"{v:,.0f}" if v >= 100 else f"{v:.2f}"


def markdown(rep):
    trees = list(rep["trees"])
    lines = [f"Machine: {rep['machine']}; {rep['cc']}, Clever C flags `{' '.join(rep['cflags'])}`; "
             f"{rep['rounds']} alternating rounds after a warm-up, about {rep['target_ms']:.0f} ms per process; "
             f"load average {rep['load_start'][0]:.1f} at the start, {rep['load_end'][0]:.1f} at the end "
             f"({rep['minutes']:.0f} minutes).", "",
             "Trees: " + "; ".join(f"`{l}` = {t['commit']}" for l, t in rep["trees"].items()) + ".", "",
             "Ratios are the median over rounds of now's time divided by the implementation's "
             "(below 1: now is faster), with the rounds now won.", ""]
    comps = []
    for row in rep["rows"]:
        for e in row["impls"]:
            if e["kind"] == "comp" and e["impl"] not in comps:
                comps.append(e["impl"])
    head = ["Row", "now"] + [t for t in trees[1:]]
    lines.append("| " + " | ".join(head) + " |")
    lines.append("|---|" + "---:|" * (len(head) - 1))
    for row in rep["rows"]:
        by = {e["impl"]: e for e in row["impls"]}
        u = row["unit"]
        cells = [row["title"] + f" ({u})", fmt(by["now"]["median"], u)]
        for t in trees[1:]:
            e = by.get(t)
            cells.append("n/a" if e is None else
                         f"{fmt(e['median'], u)} ({e['ratio']:.3f}x, {e['won']}/{e['rounds']}"
                         f"{', **' + e['verdict'] + '**' if e['verdict'] != 'same' else ''})")
        lines.append("| " + " | ".join(cells) + " |")
    if comps:
        lines += ["", "Against the state of the art (same session):", ""]
        lines.append("| Row | now | best competitor | now / it | rounds | verdict | others |")
        lines.append("|---|---:|---|---:|---:|---|---|")
        for row in rep["rows"]:
            cs = [e for e in row["impls"] if e["kind"] == "comp"]
            if not cs:
                continue
            u = row["unit"]
            now = next(e for e in row["impls"] if e["impl"] == "now")
            best = min(cs, key=lambda e: e["median"])
            others = ", ".join(f"{e['impl']} {fmt(e['median'], u)} ({e['ratio']:.3f}x)" for e in cs if e is not best)
            lines.append(f"| {row['title']} ({u}) | {fmt(now['median'], u)} | {best['impl']} "
                         f"{fmt(best['median'], u)} | {best['ratio']:.3f}x | {best['won']}/{best['rounds']} | "
                         f"{best['verdict']} | {others} |")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------- main

def check_rows(rows):
    """Every row's source is in this checkout and exports the functions its driver calls."""
    bad = []
    for r in rows:
        path = os.path.join(ROOT, r.src)
        if not os.path.exists(path):
            bad.append(f"{r.key}: no {r.src}")
            continue
        text = open(path).read()
        fns = ([r.sym] if r.sym else
               ["mlkem768Keygen", "mlkem768Encaps", "mlkem768Decaps"] if r.kind == "mlkem" else
               [r.needs or "vesta_msm"] if r.group.startswith("msm") else
               [f"{r.key.split('-')[0]}_{op}" for op in ("mul_chain", "sq_chain", "mul_tput")])
        for fn in fns:
            if not re.search(r"^(private )?export fun " + re.escape(fn) + r"\b", text, re.M):
                bad.append(f"{r.key}: {r.src} does not export {fn}")
    for b in bad:
        print(b)
    print(f"scoreboard rows: {len(rows) - len({b.split(':')[0] for b in bad})}/{len(rows)} ok")
    return 1 if bad else 0


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--rows", default="", help="fnmatch patterns over row keys and groups, comma-separated")
    ap.add_argument("--rounds", type=int, default=15)
    ap.add_argument("--target-ms", type=float, default=40.0, help="approximate timed time per process")
    ap.add_argument("--competitors", action="store_true", help="also time the state of the art")
    ap.add_argument("--checkout", action="append", default=[], metavar="LABEL=DIR")
    ap.add_argument("--clever-args", action="append", default=[], metavar="LABEL=ARGS",
                    help="extra `clever c` arguments for one tree, e.g. nosched='--opt-off sched' "
                         "(with --checkout nosched=. to time a pass against the same checkout)")
    ap.add_argument("--json", default=None)
    ap.add_argument("--md", default=None, help="write the result tables as Markdown")
    ap.add_argument("--guard", action="store_true", help="exit 3 on a REGRESSION (a checkout faster than now)")
    ap.add_argument("--gen-only", action="store_true")
    ap.add_argument("--no-gen", action="store_true", help="use the C of an earlier --gen-only")
    ap.add_argument("--lock", default=None, help="host benchmark lock directory ('none': no lock)")
    ap.add_argument("--cc", default=os.environ.get("CC", "clang"))
    ap.add_argument("--openssl", default="/opt/homebrew/opt/openssl@3")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--check", action="store_true",
                    help="check that every row's source exists and exports its function (tests/run.sh)")
    o = ap.parse_args(argv)
    rows = select(o.rows)
    if o.list:
        for r in rows:
            comps = ", ".join(c[0] for c in r.comps)
            print(f"{r.key:<18} {r.group:<10} {r.title}  [{comps}]")
        return 0
    if o.check:
        return check_rows(rows)
    if o.rounds < 5:
        ap.error("at least 5 rounds")
    os.makedirs(OUT, exist_ok=True)
    trees = trees_of(o)
    if not o.no_gen:
        man = generate(o, rows, trees)
    else:
        man = json.load(open(os.path.join(OUT, "gen", "manifest.json")))
        missing = [l for l, _ in trees if l not in man["trees"]]
        if missing:
            sys.exit(f"--no-gen: no generated C for {missing}: run --gen-only with the same --checkout first")
        man["trees"] = {l: man["trees"][l] for l, _ in trees}
    if o.gen_only:
        return 0
    needed = {c[1] for r in rows for c in r.comps} if o.competitors else set()
    comp_libs = competitor_libs(o, needed)
    plan, zakura_one = build(o, rows, man, comp_libs)
    lock = lock_dir(o) if DARWIN else (o.lock if o.lock and o.lock != "none" else None)
    if lock:
        acquire(lock, f"scoreboard:{os.path.basename(ROOT)}")
    try:
        rep = measure(o, rows, plan, man, zakura_one)
    finally:
        if lock:
            subprocess.run(["rm", "-rf", lock])
    print(f"\nload average at end: {rep['load_end'][0]:.1f} {rep['load_end'][1]:.1f} {rep['load_end'][2]:.1f}; "
          f"{rep['minutes']:.1f} minutes")
    if o.json:
        json.dump(rep, open(o.json, "w"), indent=1)
    if o.md:
        open(o.md, "w").write(markdown(rep))
    regs = [(row["key"], e["impl"], e["ratio"]) for row in rep["rows"] for e in row["impls"]
            if e.get("verdict") == "REGRESSION"]
    for k, l, x in regs:
        print(f"REGRESSION {k}: now is {x:.3f}x the time of {l}")
    return 3 if regs and o.guard else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
