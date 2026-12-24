#!/usr/bin/env python3
"""Permission bits (SPEC-v3 §4.4): `Fs.create`, `Fs.setMode`, `Fs.copyOwner`.

modes.clvr runs in the interpreter, as a native executable (direct LLVM with cleverlibc, C with
cleverlibc, C with libc) and as wasm in Node (through clang and --direct), under several umasks,
on files, folders, links, missing names, folders that may not be written to, files of another
user and files at their size limit. The bits are read from outside with lstat; the expected
answers are written here from the specification. On Linux the native programs run a second time
without fchmodat2, openat2 (kernels before 6.6 and 5.6). `clever js` refuses such a program.

  modes.py [ROUTE..]     routes: interp llvm cleverlibc c wasm direct js

MODES_BUILD=1 only builds the programs into out/io/modes (CLEVER_PLATFORM=linux-x86_64: for that
system); MODES_BUILT=DIR runs those of DIR, on a machine without the compiler.
"""
import ctypes, errno, os, resource, signal, stat, struct, subprocess, sys, tempfile, threading

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.path.abspath(os.environ.get("CLEVER", os.path.join(ROOT, ".lake/build/bin/clever")))
NODE = os.environ.get("NODE", "node")
HOST = os.path.join(ROOT, "tests/io/main.mjs")
SRC = os.path.join(ROOT, "tests/io/modes.clvr")
OUT = os.path.join(ROOT, "out/io/modes")
NATIVE = ["llvm", "cleverlibc", "c"]
ROUTES = ["interp", *NATIVE, "wasm", "direct", "js"]
LINUX = sys.platform.startswith("linux")
ME = os.getuid()
bad, ran = [], 0


def build(route):
    if route == "interp":
        return lambda root, args: [CLEVER, "run", SRC, "main", "--root", root, "--", *args]
    exe = f"{OUT}/modes-{route}" + (".wasm" if route in ("wasm", "direct") else "")
    built = os.environ.get("MODES_BUILT")
    if built:
        exe = f"{os.path.abspath(built)}/{os.path.basename(exe)}"
    else:
        cmd = {"llvm": ["c", SRC, "--exe", "--llvm"], "cleverlibc": ["c", SRC, "--exe", "--cleverlibc"],
               "c": ["c", SRC, "--exe", "--via-c"], "wasm": ["wasm", SRC],
               "direct": ["wasm", SRC, "--direct"]}[route]
        platform = os.environ.get("CLEVER_PLATFORM")
        if platform and route in NATIVE:
            cmd += ["--platform", platform]
        r = subprocess.run([CLEVER, *cmd, "-o", exe], cwd=ROOT, capture_output=True, text=True)
        if r.returncode != 0:
            sys.exit(f"modes: does not build on {route}:\n{r.stdout}{r.stderr}")
    head = [NODE, HOST, exe] if exe.endswith(".wasm") else [exe]
    return lambda root, args: head + list(args)


def old_kernel():
    """fchmodat2 and openat2 answer ENOSYS from here on (seccomp), as in an older kernel"""
    libc = ctypes.CDLL(None, use_errno=True)
    op = lambda code, jt, jf, k: struct.pack("HBBI", code, jt, jf, k)
    no = 0x00050000 | errno.ENOSYS
    code = ctypes.create_string_buffer(op(0x20, 0, 0, 0) + op(0x15, 1, 0, 452) + op(0x15, 0, 1, 437) +
                                       op(0x06, 0, 0, no) + op(0x06, 0, 0, 0x7fff0000))
    prog = ctypes.create_string_buffer(struct.pack("HxxxxxxP", 5, ctypes.addressof(code)))
    if libc.prctl(38, 1, 0, 0, 0) != 0 or libc.prctl(22, 2, prog, 0, 0) != 0:
        os._exit(99)


class Host:
    def __init__(self, route, cmd, old=False):
        self.route, self.cmd, self.old = route, cmd, old
        self.name = route + (", old kernel" if old else "")

    def run(self, root, *args, umask=0o022, limit=None):
        def prepare():
            os.umask(umask)
            if limit is not None:
                signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
                resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))
            if self.old:
                old_kernel()
        r = subprocess.run(self.cmd(root, args), cwd=root, env=dict(os.environ, CLEVER_ROOT=root),
                           stdin=subprocess.DEVNULL, capture_output=True, preexec_fn=prepare,
                           timeout=120)
        return r.returncode, r.stdout.decode().split("\n")[:-1], r.stderr.decode()

    def check(self, what, got, want):
        global ran
        ran += 1
        if got != want:
            bad.append(f"{self.name}: {what}: {got!r:.400}, not {want!r:.400}")


def bits(path):
    s = os.lstat(path)
    return stat.S_IMODE(s.st_mode)


def put(path, text, mode):
    if os.path.lexists(path):
        os.remove(path)
    with open(path, "w") as f:
        f.write(text)
    os.chmod(path, mode)


def read(path):
    """the text, also of a file whose bits forbid it"""
    was = bits(path)
    os.chmod(path, 0o600)
    with open(path) as f:
        text = f.read()
    os.chmod(path, was)
    return text


MADE = ["made 1", "wrote 7", "read 7", "closed 0"]


def tests(h, d):
    run, check = h.run, h.check
    n = 0
    # a new file: the bits less the umask, from the first moment; the handle works in any case
    for umask in (0o000, 0o022, 0o027, 0o077, 0o777):
        for perm in (0o600, 0o644, 0o666, 0o755, 0o777, 0o400, 0o000):
            name, n = f"new{n}", n + 1
            want = perm & ~umask
            check(f"create {perm:o} under umask {umask:o}", run(d, "create", name, f"{perm:o}", umask=umask),
                  (0, [*MADE, f"mode 1{want:04o}"], ""))
            check(f"its bits, {perm:o} under {umask:o}", bits(f"{d}/{name}"), want)
            check("its text", read(f"{d}/{name}"), "secret\n")
    # never over anything
    put(f"{d}/old", "old\n", 0o644)
    os.mkdir(f"{d}/dir")
    os.symlink("old", f"{d}/link")
    os.symlink("nothing", f"{d}/dangling")
    os.symlink("dir", f"{d}/dirlink")
    os.mkfifo(f"{d}/pipe")
    there = lambda: sorted(os.listdir(d))
    before = there()
    for name, mode in (("old", 0o644), ("dir", 0o755)):
        os.chmod(f"{d}/{name}", mode)
        check(f"create over {name}", run(d, "create", name, "600"), (0, ["made 0", f"mode 1{mode:04o}"], ""))
    for name in ("link", "dangling", "pipe"):
        r = run(d, "create", name, "600")
        check(f"create over {name}", (r[0], r[1][0], r[2]), (0, "made 0", ""))
    r = run(d, "create", "dirlink/out", "600")
    check("create through a link", (r[0], r[1][0], os.listdir(f"{d}/dir")), (0, "made 0", []))
    for name in ("../out", "/out", "no/such", "dir/../out", ".", "", "old/below"):
        check(f"create {name!r}", run(d, "create", name, "600"), (0, ["made 0", "mode 0"], "")
              if name != "." else (0, ["made 0", f"mode 1{bits(d):04o}"], ""))
    check("nothing was made", there(), before)
    check("the old text stays", read(f"{d}/old"), "old\n")
    # setMode: the umask does not matter, all twelve bits
    for umask in (0o022, 0o777):
        for perm in (0o600, 0o000, 0o777, 0o444, 0o4755, 0o2700, 0o644):
            check(f"set {perm:o} under {umask:o}", run(d, "mode", "old", f"{perm:o}", umask=umask),
                  (0, ["set 0", f"mode 1{perm:04o}"], ""))
            check(f"the bits {perm:o}", bits(f"{d}/old"), perm)
    check("set a folder", run(d, "mode", "dir", "1700"), (0, ["set 0", "mode 11700"], ""))
    check("the folder's bits", bits(f"{d}/dir"), 0o1700)
    # never through a link, nor a link itself, nor what is neither file nor folder
    for name in ("link", "dangling", "dirlink", "pipe"):
        was = bits(f"{d}/{name}")
        check(f"set {name}", run(d, "mode", name, "777"), (0, ["set failed", f"mode 1{was:04o}"], ""))
        check(f"{name}'s own bits", bits(f"{d}/{name}"), was)
    check("what the links name", (bits(f"{d}/old"), bits(f"{d}/dir")), (0o644, 0o1700))
    for name in ("nothing", "../x", "/", "", "old/below"):
        check(f"set {name!r}", run(d, "mode", name, "777"), (0, ["set failed", "mode 0"], ""))
    check("out of range", run(d, "range", "old"), (0, ["made 0", "made 0", "set failed", "set failed", "mode 10644"], ""))
    # below a view, and nothing in a read-only one
    put(f"{d}/top", "", 0o600)
    check("views", run(d, "view", "dir"),
          (0, ["made 1", "wrote 3", "read 3", "closed 0", "set 0", "above failed", "above 0",
               "made 0", "set failed", "owner failed"], ""))
    check("beneath a view", (bits(f"{d}/dir/inner"), sorted(os.listdir(f"{d}/dir")), bits(f"{d}/top")),
          (0o640, ["inner"], 0o600))
    check("bits gone from an open file", run(d, "keep", "kept"),
          (0, ["set 0", "wrote 6", "sync 0", "set 0", "closed 0", "mode 10600"], ""))
    check("its text", read(f"{d}/kept"), "still\n")
    # the safe replacement of a file, whatever its bits: 0444 is no hindrance, the folder counts
    for perm in (0o600, 0o644, 0o755, 0o444, 0o400, 0o640):
        put(f"{d}/doc", "old text\n", perm)
        check(f"replace {perm:o}", run(d, "replace", "doc"),
              (0, ["wrote 9", "owner 0", "set 0", "closed 0", "renamed 0", f"mode 1{perm:04o}"], ""))
        check(f"replaced {perm:o}", (bits(f"{d}/doc"), read(f"{d}/doc"), os.path.exists(f"{d}/beside")),
              (perm, "new text\n", False))
    for umask in (0o022, 0o002):
        want = 0o666 & ~umask
        check(f"a removed file's bits, {umask:o}", run(d, "again", f"again{umask}", umask=umask),
              (0, ["removed 0", f"mode 1{want:04o}"], ""))
        check("the next one's", bits(f"{d}/again{umask}"), want)
    r = run(d, "mode", "dirlink/inner", "777")
    check("set through a link", (r[0], r[1][0], bits(f"{d}/dir/inner")), (0, "set failed", 0o640))
    # how many names
    os.link(f"{d}/top", f"{d}/top2")
    os.link(f"{d}/top", f"{d}/dir/top3")
    for name, want in (("old", 1), ("top", 3), ("top2", 3), ("dir/top3", 3), ("link", 1), ("dangling", 1), ("pipe", 1),
                       ("dir", os.lstat(f"{d}/dir").st_nlink)):
        check(f"links of {name}", run(d, "links", name), (0, [f"links {want}"], ""))
    for name in ("nothing", "../x", "", "dirlink/top3", "old/below"):
        check(f"links of {name!r}", run(d, "links", name), (0, ["links failed"], ""))
    # copyOwner
    check("the same owner", run(d, "owner", "old", "top"), (0, ["owner 0"], ""))
    check("a folder's owner", run(d, "owner", "dir", "top"), (0, ["owner 0"], ""))
    for a, b in (("link", "top"), ("top", "link"), ("nothing", "top"), ("top", "nothing"), ("pipe", "top"), ("dirlink/inner", "top"),
                 ("top", "dirlink/inner"), ("../x", "top"), ("top", "../x")):
        check(f"owner {a} to {b}", run(d, "owner", a, b), (0, ["owner failed"], ""))


def outside(h, d):
    """what the interpreter's tree in memory does not have: the system's refusals, other groups
    and users, files at their limit, a look from outside while the program runs"""
    run, check = h.run, h.check
    if ME != 0:
        os.mkdir(f"{d}/shut")
        put(f"{d}/shut/file", "x\n", 0o644)
        os.chmod(f"{d}/shut", 0o555)
        check("create in a read-only folder", run(d, "create", "shut/new", "600"), (0, ["made 0", "mode 0"], ""))
        # (the bits are the file's, not the folder's)
        check("set in a read-only folder", run(d, "mode", "shut/file", "600"), (0, ["set 0", "mode 10600"], ""))
        check("only that", (sorted(os.listdir(f"{d}/shut")), bits(f"{d}/shut/file")), (["file"], 0o600))
        os.chmod(f"{d}/shut", 0o755)
        # a file of root
        r = run("/etc", "mode", "hosts", "666")
        check("a file of another user", (r[0], r[1], r[2]), (0, ["set failed", f"mode 1{bits('/etc/hosts'):04o}"], ""))
        # root's owner cannot be given; the group only when we are in it
        group = os.stat("/etc/hosts").st_gid
        ours = group in os.getgroups() or group == os.lstat(f"{d}/top").st_gid
        r = run("/", "owner", "etc/hosts", d[1:] + "/top")
        check("another user's owner", r, (0, ["owner partly" if ours else "owner failed"], ""))
        # a file of root that has our group already
        for path in ("/dev/null", "/usr", "/private/tmp", "/tmp", "/var/mail", "/var/log/journal", "/var/log"):
            s = os.lstat(path) if os.path.lexists(path) else None
            if s and s.st_uid != ME and s.st_gid in os.getgroups() and stat.S_ISDIR(s.st_mode):
                r = run("/", "owner", path[1:], d[1:] + "/top")
                check(f"the group of {path}", (r, os.lstat(f"{d}/top").st_gid), ((0, ["owner partly"], ""), s.st_gid))
                break
    # another group of ours
    mine = os.lstat(f"{d}/top").st_gid
    for g in [g for g in os.getgroups() if g != mine][:2]:
        put(f"{d}/theirs", "", 0o640)
        try:
            os.chown(f"{d}/theirs", -1, g)
        except OSError:
            continue
        put(f"{d}/ours", "", 0o600)
        check(f"group {g}", run(d, "owner", "theirs", "ours"), (0, ["owner 0"], ""))
        check(f"group {g} is there", os.lstat(f"{d}/ours").st_gid, g)
    # a full file is an error of the program's, and the file stays private
    fault = "error: a file operation failed: file too large\n"
    check("a file at its limit", run(d, "full", "full1", limit=8192), (1, ["wrote 8192", "wrote failed", "mode 10600"], fault))
    check("the same, asked for", run(d, "full", "full2", "ask", limit=8192),
          (0, ["wrote 8192", "wrote failed", f"error {errno.EFBIG}", "mode 10600"], ""))
    check("what is there", (bits(f"{d}/full1"), os.path.getsize(f"{d}/full1")), (0o600, 8192))
    # a link that takes the file's place between the look and the change is not followed (Node has
    # no such call)
    if h.route in NATIVE:
        put(f"{d}/victim", "", 0o644)
        put(f"{d}/swap", "", 0o644)
        done = threading.Event()
        def swap():
            while not done.is_set():
                os.symlink("victim", f"{d}/next")
                os.rename(f"{d}/next", f"{d}/swap")
                open(f"{d}/next", "w").close()
                os.rename(f"{d}/next", f"{d}/swap")
        t = threading.Thread(target=swap)
        t.start()
        try:
            r = run(d, "race", "swap")
        finally:
            done.set()
            t.join()
        check("files and links in turn", r, (0, ["both 1"], ""))
        check("what the link names", bits(f"{d}/victim"), 0o644)
    # with a umask of 0, somebody who looks all the time never sees a file that is not private
    os.mkdir(f"{d}/many")
    seen, stop = set(), threading.Event()
    def look():
        while not stop.is_set():
            with os.scandir(f"{d}/many") as it:
                for e in it:
                    try:
                        seen.add(stat.S_IMODE(e.stat(follow_symlinks=False).st_mode))
                    except FileNotFoundError:
                        pass
    t = threading.Thread(target=look)
    t.start()
    try:
        r = run(f"{d}/many", "many", umask=0)
    finally:
        stop.set()
        t.join()
    check("many files", (r, len(os.listdir(f"{d}/many"))), ((0, [], ""), 1000))
    check("no moment in which another one may read", seen, {0o600})


def main():
    os.makedirs(OUT, exist_ok=True)
    routes = sys.argv[1:] or ROUTES
    if os.environ.get("MODES_BUILD"):
        for route in routes:
            build(route)
        return
    for route in routes:
        if route == "js":
            r = subprocess.run([CLEVER, "js", SRC, "-o", f"{OUT}/modes.js"], capture_output=True, text=True)
            Host("js", None).check("refused", (r.returncode, "`clever js` cannot build `main(io: Io)`" in r.stderr), (1, True))
            continue
        cmd = build(route)
        for old in (False, True) if LINUX and route in NATIVE else (False,):
            with tempfile.TemporaryDirectory(dir=os.path.realpath(OUT)) as d:
                h = Host(route, cmd, old)
                tests(h, d)
                if route != "interp":
                    outside(h, d)
                subprocess.run(["chmod", "-R", "u+rwX", d])
    for line in bad:
        print("modes:", line, file=sys.stderr)
    print(f"modes: {ran - len(bad)} of {ran} checks OK ({', '.join(routes)})")
    sys.exit(1 if bad else 0)


main()
