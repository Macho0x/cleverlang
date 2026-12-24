#!/usr/bin/env bash
# Regressions of the pollers and of the resolver (tests/io/net_ring.clvr), on Linux: the end of
# a stream, output left at the close of a poller, a poller closed under its waiter, a writer
# turned away during a wait, and a dual-stack name in either order of the answers. `-llvm` is
# the cleverlibc build, `-asan` the C host. BIN=DIR: use the builds there (net_ring, -llvm, -asan).
set -uo pipefail
cd "$(dirname "$0")/../.."
[ "$(uname)" = Linux ] || { echo "skip net_ring (Linux only)"; exit 0; }
OUT=${BIN:-$PWD/out/net-ring}
if [ -z "${BIN:-}" ]; then
  CLEVER=${CLEVER:-.lake/build/bin/clever}; CC=${CC:-clang}
  rm -rf "$OUT"; mkdir -p "$OUT"
  "$CLEVER" c tests/io/net_ring.clvr --exe --via-c --keep-c -o "$OUT/net_ring" || exit 1
  "$CLEVER" c tests/io/net_ring.clvr --exe -o "$OUT/net_ring-llvm" || exit 1
  "$CC" -std=c11 -O1 -g -w -fsanitize=address,undefined "$OUT/net_ring.c" runtime/clever_rt.c -o "$OUT/net_ring-asan" -lpthread -lm || exit 1
fi
exec python3 - "$OUT" <<'P'
import os, socket, struct, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
OUT = sys.argv[1]
def start(b, name, port, **env):
    env = {**os.environ, "CLEVER_THREADS": "4", "ASAN_OPTIONS": "detect_leaks=0", **env}
    return subprocess.Popen([f"{OUT}/{b}", name, str(port)], env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
def finish(p):
    out, err = p.communicate(timeout=30)
    assert p.returncode == 0, (p.returncode, out, err[-3000:])
    return out.decode()
def peer(b, mode, name, delay, small=False):
    l = socket.socket()
    if small: l.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
    l.bind(("127.0.0.1", 0)); l.listen(); l.settimeout(10)
    p = start(b, name, l.getsockname()[1], CLEVER_NET_POLLER=mode)
    c, _ = l.accept(); time.sleep(delay); c.settimeout(3); n, end = 0, "end"
    try:
        while k := c.recv(1 << 20): n += len(k)
    except OSError as e: end = type(e).__name__
    return p, n, end
def fin(b, mode):
    p, n, end = peer(b, mode, "fin", .3)
    sent = int(finish(p).split()[1])
    assert (n, end) == (sent, "end"), (sent, n, end)
def drop(b, mode):
    p, n, end = peer(b, mode, "drop", .3)
    sent = int(finish(p).split()[1])
    assert (n, end) == (sent, "end"), (sent, n, end)
def reset(b, mode):
    if mode == "epoll": return  # the kernel has every byte
    p, n, end = peer(b, mode, "drop", 1.5, small=True)
    sent = int(finish(p).split()[1])
    assert n == sent or end == "ConnectionResetError", (sent, n, end)
def pclose(b, mode):
    for _ in range(3): assert finish(start(b, "pclose", 0, CLEVER_NET_POLLER=mode)) == "wait answered fsFail\n"
def edge(b, mode):
    p, n, end = peer(b, mode, "edge", 0)
    out = finish(p)
    assert out.startswith("send: taken") or int(out.split()[-1]) > 0, out
def dns(b, first):
    if b != "net_ring-llvm": return  # the C host asks getaddrinfo
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); s.bind(("127.0.0.1", 0))
    l = socket.create_server(("127.0.0.1", 0))
    def reply(q, to, kind):
        ip = socket.inet_aton("127.0.0.1") if kind == 1 else socket.inet_pton(socket.AF_INET6, "2001:db8::1")
        s.sendto(q[:2] + b"\x81\x80\0\1\0\1\0\0\0\0" + q[12:] + b"\xc0\x0c" + struct.pack(">HHIH", kind, 1, 60, len(ip)) + ip, to)
    def serve():
        while True:
            q, to = s.recvfrom(512); kind = struct.unpack(">H", q[-4:-2])[0]
            threading.Timer(0 if kind == first else .02, reply, (q, to, kind)).start()
    threading.Thread(target=serve, daemon=True).start()
    out = finish(start(b, "dns", l.getsockname()[1], CLEVER_DNS="127.0.0.1", CLEVER_DNS_PORT=str(s.getsockname()[1])))
    assert out == "connect ok\n" * 3 + "udp ok\n", out
uring = open("/proc/sys/kernel/io_uring_disabled").read().strip() == "0" if os.path.exists("/proc/sys/kernel/io_uring_disabled") else False
builds = [b for b in ("net_ring", "net_ring-llvm", "net_ring-asan") if os.path.exists(f"{OUT}/{b}")]
jobs = [(f, b, m) for f in (fin, drop, reset, pclose, edge) for b in builds for m in (("epoll", "uring") if uring else ("epoll",))]
jobs += [(dns, b, first) for b in builds for first in (1, 28)]
bad = 0
with ThreadPoolExecutor(6) as ex:
    for (f, b, m), r in [(j, ex.submit(*j)) for j in jobs]:
        e = r.exception()
        if e: bad = 1; print(f"FAIL net_ring {f.__name__} {b} {m}: {e!r}")
if not bad: print(f"ok   net_ring {len(jobs)} runs{'' if uring else ' (no io_uring here)'}")
sys.stdout.flush(); os._exit(bad)
P
