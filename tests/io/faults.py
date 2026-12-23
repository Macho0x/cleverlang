#!/usr/bin/env python3
"""I/O errors are never silent (SPEC-v3 §4.4, "I/O errors").

faults.clvr never looks at an error, faults_seen.clvr does. Each runs in the interpreter, as a
native executable (direct LLVM with cleverlibc, C with cleverlibc, C with libc) and as wasm in
Node (through clang and --direct), with standard streams that fail: a descriptor of the wrong
direction, a closed one, /dev/full (Linux), a file at its size limit, a directory as standard
input, a pipe nobody reads, a pipe that is not ready yet. faults_large.clvr asks for 2 GiB at once. The expected text and status are
written here from the specification.

  faults.py [ROUTE..]     routes: interp llvm cleverlibc c wasm direct

FAULTS_BUILD=1 only builds the programs into out/io/faults (CLEVER_PLATFORM=linux-x86_64: for
that system); FAULTS_BUILT=DIR runs those of DIR, on a machine without
the compiler.
"""
import errno, fcntl, os, resource, signal, subprocess, sys, tempfile, threading, time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.path.abspath(os.environ.get("CLEVER", os.path.join(ROOT, ".lake/build/bin/clever")))
NODE = os.environ.get("NODE", "node")
HOST = os.path.join(ROOT, "tests/io/main.mjs")
OUT = os.path.join(ROOT, "out/io/faults")
NATIVE = ["llvm", "cleverlibc", "c"]
ROUTES = ["interp", *NATIVE, "wasm", "direct"]

BADF = "bad file descriptor"
bad, ran, wrong = [], 0, 0


def build(route, name):
    """the command that runs program `name` on `route`"""
    src, exe = f"{ROOT}/tests/io/{name}.clvr", f"{OUT}/{name}-{route}"
    if route == "interp":
        return lambda root, args: [CLEVER, "run", src, "main", "--root", root, "--", *args]
    if built := os.environ.get("FAULTS_BUILT"):
        return lambda root, args: [f"{os.path.abspath(built)}/{name}-{route}", *args]
    cmd = {"llvm": ["c", src, "--exe", "--llvm"], "cleverlibc": ["c", src, "--exe", "--cleverlibc"],
           "c": ["c", src, "--exe", "--via-c"], "wasm": ["wasm", src],
           "direct": ["wasm", src, "--direct"]}[route]
    if route in ("wasm", "direct"):
        exe += ".wasm"
    elif platform := os.environ.get("CLEVER_PLATFORM"):
        cmd += ["--platform", platform]
    r = subprocess.run([CLEVER, *cmd, "-o", exe], cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"faults: {name} does not build on {route}:\n{r.stdout}{r.stderr}")
    head = [NODE, HOST, exe] if exe.endswith(".wasm") else [exe]
    return lambda root, args: head + list(args)


def closing(fds, limit=None, ignore_pipe=False):
    def prepare():
        signal.signal(signal.SIGPIPE, signal.SIG_IGN if ignore_pipe else signal.SIG_DFL)
        if limit is not None:
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))
        for fd in fds:
            os.close(fd)
    return prepare


def run(cmd, args, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        close=(), limit=None, ignore_pipe=False, root=None):
    env = dict(os.environ, CLEVER_ROOT=root or ".")
    r = subprocess.Popen(cmd(root or OUT, args), cwd=root or OUT, env=env, stdin=stdin, stdout=stdout,
                         stderr=stderr, restore_signals=False,
                         preexec_fn=closing(close, limit, ignore_pipe))
    o, e = r.communicate(timeout=120)
    return r.returncode, o, e


def check(what, got, want):
    global ran, wrong
    ran += 1
    before = len(bad)
    for part, g, w in zip(("status", "stdout", "stderr"), got, want):
        if w is not None and (g not in w if isinstance(w, tuple) else g != w):
            bad.append(f"{what}: {part} {g!r:.300}, not {w!r:.300}")
    wrong += len(bad) > before


def cannot(verb, text):
    where = "standard input" if verb == "read" else "standard output"
    return f"error: cannot {verb} {where}: {text}\n".encode()


def unlooked(route, cmd):
    say = lambda what, got, want: check(f"{route}: {what}", got, want)
    numbers = "".join(f"{i}\n" for i in range(20000)).encode()
    readonly = os.open("/dev/null", os.O_RDONLY)
    # nothing fails
    say("print", run(cmd, ["print"]), (0, numbers, b""))
    say("status", run(cmd, ["status"]), (7, b"one line\n", b""))
    # output that takes nothing: a message, and a status that is not 0
    for mode in ("print", "short", "lines"):
        inp = subprocess.PIPE if mode == "lines" else subprocess.DEVNULL
        if mode == "lines":
            r, w = os.pipe(); os.write(w, b"a\nb"); os.close(w); inp = r
        say(f"{mode} to a read-only descriptor", run(cmd, [mode], stdin=inp, stdout=readonly),
            (1, None, cannot("write", BADF)))
        if mode == "lines": os.close(r)
    say("the program's own status stays", run(cmd, ["status"], stdout=readonly),
        (7, None, cannot("write", BADF)))
    if route in NATIVE:  # Lean and Node open something on a closed descriptor
        say("closed output", run(cmd, ["short"], close=[1]), (1, b"", cannot("write", BADF)))
        say("closed input", run(cmd, ["some"], close=[0]), (1, b"end\n", cannot("read", BADF)))
    if os.path.exists("/dev/full"):
        full = os.open("/dev/full", os.O_WRONLY)
        for mode in ("print", "short"):
            say(f"{mode} to /dev/full", run(cmd, [mode], stdout=full),
                (1, None, cannot("write", "no space left on device")))
        os.close(full)
    # a file at its limit: the part that fits is there, the rest is reported
    with tempfile.TemporaryDirectory(dir=OUT) as d:
        with open(f"{d}/cut", "wb") as f:
            got = run(cmd, ["print"], stdout=f, limit=65536)
        say("print to a file at its limit", got, (1, None, cannot("write", "file too large")))
        say("the part that fits", (0, open(f"{d}/cut", "rb").read()), (0, numbers[:65536]))
    # a failed standard error is not failed output
    say("standard error", run(cmd, ["err"], stderr=readonly), (0, b"", None))
    say("standard error is there", run(cmd, ["err"]), (0, b"", b"one line\n"))
    # input that fails is not input that ends
    for mode, text in (("some", b"end\n"), ("full", b"end\n"), ("byte", b"0\n"), ("lines", b"")):
        folder = os.open("/", os.O_RDONLY)
        say(f"{mode} of a directory", run(cmd, [mode], stdin=folder),
            (1, text, cannot("read", "is a directory")))
        os.close(folder)
        say(f"{mode} of nothing", run(cmd, [mode]), (0, text, b""))
    # both
    folder = os.open("/", os.O_RDONLY)
    say("both", run(cmd, ["some"], stdin=folder, stdout=readonly),
        (1, None, cannot("read", "is a directory") + cannot("write", BADF)))
    os.close(folder)
    # a pipe nobody reads ends the program quietly, whether or not SIGPIPE is ignored
    for ignored in (False, True):
        for mode in ("print", "short"):
            r, w = os.pipe(); os.close(r)
            say(f"{mode} to a closed pipe, SIGPIPE {'ignored' if ignored else 'default'}",
                run(cmd, [mode], stdout=w, ignore_pipe=ignored),
                ((-signal.SIGPIPE, 128 + signal.SIGPIPE), None, b""))
            os.close(w)
    # descriptors that are not ready are neither the end nor an error
    for mode in ("some", "full", "lines"):
        r, w = os.pipe()
        fcntl.fcntl(r, fcntl.F_SETFL, fcntl.fcntl(r, fcntl.F_GETFL) | os.O_NONBLOCK)
        fcntl.fcntl(w, fcntl.F_SETFD, fcntl.FD_CLOEXEC)
        def feed(w=w):
            for _ in range(3):
                time.sleep(0.3); os.write(w, b"text\n")
            os.close(w)
        t = threading.Thread(target=feed); t.start()
        say(f"{mode} of a slow non-blocking pipe", run(cmd, [mode], stdin=r),
            (0, b"text\n" * 3 + (b"" if mode == "lines" else b"end\n"), b""))
        t.join(); os.close(r)
    r, w = os.pipe()
    fcntl.fcntl(w, fcntl.F_SETFL, fcntl.fcntl(w, fcntl.F_GETFL) | os.O_NONBLOCK)
    taken = []
    def drain():
        time.sleep(1)
        while (b := os.read(r, 65536)): taken.append(b); time.sleep(0.01)
    t = threading.Thread(target=drain); t.start()
    got = run(cmd, ["print"], stdout=w)
    os.close(w); t.join(); os.close(r)
    say("print to a slow non-blocking pipe", (got[0], b"".join(taken), got[2]), (0, numbers, b""))
    # a file write nobody looked at
    if route != "interp":  # its files are in memory until the run ends
        with tempfile.TemporaryDirectory(dir=OUT) as d:
            say("file", run(cmd, ["file"], root=d), (0, b"done\n", b""))
            say("file at its limit", run(cmd, ["file"], root=d, limit=8192),
                (1, b"done\n", b"error: a file operation failed: file too large\n"))
            # a pipe has no offsets and cannot be synced: the program has its answers
            os.mkfifo(f"{d}/pipe")
            say("what a pipe cannot do", run(cmd, ["pipe"], root=d), (0, b"done\n", b""))
        # a regular file of Linux that can be neither mapped nor read, for a reason without a text
        speed = "/sys/class/net/lo/speed"
        if route in NATIVE and os.path.exists(speed):
            try:
                with open(speed) as f: f.read()
            except OSError as e:
                say("mapped file that cannot be read", run(cmd, ["map"], root=os.path.dirname(speed)),
                    (1, b"failed\n", f"error: a file operation failed: error number {e.errno}\n".encode()))
    os.close(readonly)


def looked(route, cmd):
    say = lambda what, got, want: check(f"{route}: seen: {what}", got, want)
    readonly = os.open("/dev/null", os.O_RDONLY)
    n = str(errno.EBADF).encode()
    say("out", run(cmd, ["out"]), (0, b"one line\nanother\n", b"0\n0\n0\n0\n"))
    say("out fails", run(cmd, ["out"], stdout=readonly),
        (1, None, b"0\n%s\n%s\n0\n" % (n, n) + cannot("write", BADF)))
    say("write", run(cmd, ["write"]), (0, bytes(192), b"0\nwritten\n"))
    # the first write is buffered; the second hands it on, which fails, and so do the rest
    say("write fails", run(cmd, ["write"], stdout=readonly),
        (1, None, b"3\nfailed\n" + cannot("write", BADF)))
    r, w = os.pipe(); os.close(r)
    say("out to a closed pipe", run(cmd, ["out"], stdout=w, ignore_pipe=True),
        (141, None, b"0\n%d\n%d\n0\n" % (errno.EPIPE, errno.EPIPE)))
    os.close(w)
    folder = os.open("/", os.O_RDONLY)
    say("in fails", run(cmd, ["in"], stdin=folder),
        (1, b"0\n%d\n0\n256\n%d\n" % (errno.EISDIR, errno.EISDIR), cannot("read", "is a directory")))
    say("read fails", run(cmd, ["read"], stdin=folder), (1, b"failed\n", cannot("read", "is a directory")))
    os.close(folder)
    with tempfile.TemporaryDirectory(dir=OUT) as d:
        open(f"{d}/in", "wb").write(b"1234567")
        with open(f"{d}/in", "rb") as f:
            say("in", run(cmd, ["in"], stdin=f), (0, b"0\n5\n2\n0\n0\n256\n0\n", b""))
        with open(f"{d}/in", "rb") as f:
            say("read", run(cmd, ["read"], stdin=f), (0, b"ended\n1234567", b""))
        say("file", run(cmd, ["file"], root=d), (0, b"30000\n0\n0\n", b""))
        if route != "interp":
            say("file at its limit", run(cmd, ["file"], root=d, limit=8192),
                (0, b"8192\n%d\n0\n" % errno.EFBIG, b""))
    os.close(readonly)


def tool():
    """the compiler's own output, and the value of `main` (SPEC-v3 §4.4): every case is run"""
    message = b"error: cannot write standard output"
    with tempfile.TemporaryDirectory(dir=OUT) as d:
        def put(name, text):
            with open(f"{d}/{name}", "w") as f: f.write(text)
        put("u.clvr", "export fun f(x: U64): U64 = x +% 1u64\nfun main(): U64 = 42u64\n")
        put("v.clvr", 'fun main(io: Io): U64 {\n  io.out.println(b"text")\n  42u64\n}\n')
        put("s.clvs", "val x = 41u64\nx + 1u64\n")
        put("t.clvs", 'io.out.println(b"text")\n')
        os.environ["CLEVER_CACHE"] = f"{d}/cache"
        cmd = lambda root, args: [CLEVER, *args]
        # None: any text, but some
        for args, text in ((["c", "u.clvr"], None), (["fmt", "--stdout", "u.clvr"], None),
                           (["run", "u.clvr", "main"], b"42\n"),
                           (["run", "v.clvr", "main"], b"text\n42\n"),
                           (["script", "s.clvs"], b"42\n"),
                           (["script", "--native", "s.clvs"], b"42\n"),
                           (["script", "--native", "t.clvs"], b"text\n")):
            name = "compiler: " + " ".join(args)
            got = run(cmd, args, root=d)
            check(name, got, (0, text, b""))
            check(f"{name} prints something", (0, bool(got[1])), (0, True))
            # a status that is not 0, and the message
            failed = lambda got: (got[0], None, got[2].startswith(message))
            readonly = os.open("/dev/null", os.O_RDONLY)
            check(f"{name} to a read-only descriptor", failed(run(cmd, args, root=d, stdout=readonly)),
                  (1, None, True))
            os.close(readonly)
            # all but the last byte fits (a --native executable is in the cache by now)
            with open(f"{d}/cut", "wb") as f:
                got = run(cmd, args, root=d, stdout=f, limit=len(got[1]) - 1)
            check(f"{name} to a file at its limit", failed(got), (1, None, True))
            r, w = os.pipe(); os.close(r)
            check(f"{name} to a closed pipe", run(cmd, args, root=d, stdout=w),
                  ((-signal.SIGPIPE, 128 + signal.SIGPIPE), None, b""))
            os.close(w)
        del os.environ["CLEVER_CACHE"]


def main():
    os.makedirs(OUT, exist_ok=True)
    routes = sys.argv[1:] or ROUTES
    if "interp" in routes and not os.environ.get("FAULTS_BUILD"):
        tool()
    if os.environ.get("FAULTS_BUILD"):
        for route in routes:
            for name in ("faults", "faults_seen") + (("faults_large",) if route in NATIVE else ()):
                build(route, name)
        return
    for route in routes:
        unlooked(route, build(route, "faults"))
        if not os.environ.get("FAULTS_UNLOOKED_ONLY"):
            looked(route, build(route, "faults_seen"))
        if route in NATIVE:
            r, w = os.pipe(); os.write(w, b"abc"); os.close(w)
            check(f"{route}: 2 GiB asked for", run(build(route, "faults_large"), [], stdin=r), (0, b"abc", b""))
            os.close(r)
    for line in bad:
        print("faults:", line, file=sys.stderr)
    print(f"faults: {ran - wrong} of {ran} checks OK ({', '.join(routes)})")
    sys.exit(1 if bad else 0)


main()
