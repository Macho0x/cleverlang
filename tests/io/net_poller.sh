#!/usr/bin/env bash
# tests/io/net_poller.clvr under every poller of this machine: the checks must hold and the
# output be the same. On Linux also the io_uring poller (CLEVER_NET_POLLER=uring), with its
# usual buffers and with so few that they run out, out of descriptors, at exit, and under ASan,
# UBSan and TSan. `-llvm` is the default build, with cleverlibc's pollers; the others have the C
# host's. BIN=DIR: use the builds there (net_poller, -llvm, -asan, -tsan, gaps, gaps-llvm).
set -uo pipefail
cd "$(dirname "$0")/../.."
OUT=${BIN:-$PWD/out/net-poller}
if [ -z "${BIN:-}" ]; then
  CLEVER=${CLEVER:-.lake/build/bin/clever}; CC=${CC:-clang}
  rm -rf "$OUT"; mkdir -p "$OUT"
  "$CLEVER" c tests/io/net_poller.clvr --exe --via-c --keep-c -o "$OUT/net_poller" || exit 1
  "$CLEVER" c tests/io/runtime_gaps.clvr --exe --via-c -o "$OUT/gaps" || exit 1
  "$CLEVER" c tests/io/runtime_gaps.clvr --exe -o "$OUT/gaps-llvm" || exit 1
  "$CLEVER" c tests/io/net_poller.clvr --exe -o "$OUT/net_poller-llvm" 2>&1 | tee "$OUT/llvm.log"
  if grep -q "built through C" "$OUT/llvm.log"; then echo "FAIL net_poller-llvm: not a cleverlibc build"; exit 1; fi
  [ -x "$OUT/net_poller-llvm" ] || echo "skip net_poller-llvm (no LLVM)"
  for s in address,undefined:asan thread:tsan; do
    "$CC" -std=c11 -O1 -g -w -fsanitize=${s%:*} "$OUT/net_poller.c" runtime/clever_rt.c -o "$OUT/net_poller-${s#*:}" -lpthread -lm &
  done
  wait
fi
export ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 TSAN_OPTIONS=halt_on_error=1
want="level edge pause writable recvTimeout stream.small stream.mixed stream.large send2 half.close close.after.output unread.connections peer.gone datagrams two.pollers poller.closed threads"
uring=
[ "$(uname)" = Linux ] && [ "$(cat /proc/sys/kernel/io_uring_disabled 2>/dev/null)" = 0 ] && uring=1
one() {  # one LABEL BINARY [NAME=VALUE ..]
  local label=$1 bin=$OUT/$2; shift 2
  [ -x "$bin" ] || return 0
  if ! env "$@" timeout 60 "$bin" > "$OUT/$label.out" 2> "$OUT/$label.err" ||
     [ "$(sed 's/^ok   //; s/ /./g' "$OUT/$label.out" | tr '\n' ' ')" != "$want " ]; then
    echo "FAIL net_poller $label"; grep -v '^ok' "$OUT/$label.out"; tail -40 "$OUT/$label.err"; return 1
  fi
  echo "ok   net_poller $label"
}
pids=()
for b in net_poller net_poller-llvm net_poller-asan net_poller-tsan; do
  one "$b" $b CLEVER_NET_POLLER=epoll & pids+=($!)
  [ -n "$uring" ] || continue
  one "$b.uring" $b CLEVER_NET_POLLER=uring & pids+=($!)
  one "$b.uring-few" $b CLEVER_NET_POLLER=uring CLEVER_NET_BUFS=256 CLEVER_NET_BUF_SIZE=1024 & pids+=($!)
done
bad=0
for p in "${pids[@]}"; do wait "$p" || bad=1; done
if [ -n "$uring" ]; then
  # a program whose tasks park on the poller's descriptor keeps epoll, and does not hang
  for g in gaps gaps-llvm; do for t in 1 4; do
    [ -x "$OUT/$g" ] || continue
    rm -rf "$OUT/root$t"; mkdir -p "$OUT/root$t"
    if CLEVER_ROOT="$OUT/root$t" CLEVER_THREADS=$t CLEVER_NET_POLLER=uring timeout -k 1 20 "$OUT/$g" > "$OUT/gaps.out" 2>&1; then
      echo "ok   net_poller parked tasks, $g, $t threads"
    else echo "FAIL net_poller parked tasks, $g, $t threads"; cat "$OUT/gaps.out"; bad=1; fi
  done; done
  # the poller really is an io_uring, and what a program queued before it ended still arrives
  python3 - "$OUT" <<'P' || bad=1
import os, socket, subprocess, sys, hashlib
d = sys.argv[1]
for mode in ("epoll", "uring"):
    for b in ("net_poller", "net_poller-llvm", "net_poller-asan"):
        if not os.path.exists(f"{d}/{b}"): continue
        l = socket.create_server(("127.0.0.1", 0)); l.settimeout(20)
        p = subprocess.Popen([f"{d}/{b}", "exit", str(l.getsockname()[1])], env={**os.environ, "CLEVER_NET_POLLER": mode})
        c, _ = l.accept(); c.settimeout(20); n = 0
        while True:
            k = c.recv(65536)
            if not k: break
            assert k == b"x" * len(k); n += len(k)
        assert p.wait(20) == 0 and n == 12000, (mode, b, n)
print("ok   net_poller output queued at exit")
P
fi
exit $bad
