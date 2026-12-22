#!/usr/bin/env bash
# SPEC-v3 §4.13 (2026-11-15), §17.12: the system half of the standard library on the three
# hosts of `main(io: Io)`: the interpreter (`clever run --root --clock --env --net`), native
# (`clever c --exe`, CLEVER_ROOT / CLEVER_CLOCK / CLEVER_NET and the process environment) and
# wasm (tests/io/main.mjs).
#   * tests/io/sysfs.clvr: random access, truncate, sync, rename, syncDir, mtime, append,
#     BufReader/BufWriter over files and standard input, the record log over Fs, the wall
#     clock, the environment, the exit status (5). Standard output must equal sys/fs.out
#     (worked out by hand from the rules), the exit status 5 and the files left the tree this
#     script computes in Python (the log's frames with zlib's CRC-32).
#   * tests/io/sysnet.clvr under the network oracle sys/net.net: sys/net.out, sys/net.err on
#     every host (deterministic: the same run twice gives the same bytes).
#   * the same program natively over TCP on loopback (127.0.0.1, and ::1 when the host has
#     IPv6), on ephemeral ports: listenOn, connectTimeout, peerAddr, setNoDelay, shutdown,
#     recvTimeout.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
OUT=$PWD/out/io/sys
rm -rf "$OUT"
mkdir -p "$OUT"
S=tests/io/sys
T0=1763018465000000000
n=0
fail() { echo "io sys: $*"; exit 1; }
"$CLEVER" c tests/io/sysfs.clvr --exe -o "$OUT/sysfs"
"$CLEVER" wasm tests/io/sysfs.clvr -o "$OUT/sysfs.wasm"
"$CLEVER" c tests/io/sysfs.clvr --exe --via-c -o "$OUT/sysfs.c"
"$CLEVER" c tests/io/sysnet.clvr --exe -o "$OUT/sysnet"
"$CLEVER" c tests/io/sysnet.clvr --exe --via-c -o "$OUT/sysnet.c"  # its host has the network oracle
"$CLEVER" wasm tests/io/sysnet.clvr -o "$OUT/sysnet.wasm"
python3 - > "$OUT/fs.tree" <<'PY'
import zlib
def frame(p):
    h = len(p).to_bytes(4, "little")
    return h + zlib.crc32(h + p).to_bytes(4, "little") + p
log = frame(b"first") + frame(b"second") + frame(b"third")
ptr = len(log).to_bytes(8, "little")
ptr += zlib.crc32(ptr).to_bytes(4, "little")
lines = b"".join(b"line number %d\n" % i for i in range(5))
for name, data in [("journal.log", log), ("journal.ptr", ptr), ("lines.txt", lines), ("moved.bin", b"abcdWX!")]:
    print(name, data.hex())
PY
for h in interp interp2 native native-c wasm; do
  d=$OUT/fs.$h
  mkdir -p "$d/root"
  set +e
  case $h in
    interp|interp2)
      "$CLEVER" run tests/io/sysfs.clvr main --root "$d/root" --clock $T0 --env SYSIO_NAME=clever \
        < $S/fs.in > "$d/stdout" 2> "$d/stderr" ;;
    native|native-c)
      exe=$OUT/sysfs; [ $h = native-c ] && exe=$OUT/sysfs.c
      CLEVER_ROOT="$d/root" CLEVER_CLOCK=$T0 SYSIO_NAME=clever "$exe" < $S/fs.in > "$d/stdout" 2> "$d/stderr" ;;
    wasm)
      CLEVER_ROOT="$d/root" CLEVER_CLOCK=$T0 SYSIO_NAME=clever "$NODE" tests/io/main.mjs "$OUT/sysfs.wasm" \
        < $S/fs.in > "$d/stdout" 2> "$d/stderr" ;;
  esac
  status=$?
  set -e
  [ $status = 5 ] || fail "sysfs ($h): exit status $status, not 5"
  cmp -s $S/fs.out "$d/stdout" || { diff $S/fs.out "$d/stdout"; fail "sysfs ($h): output differs"; }
  [ ! -s "$d/stderr" ] || { cat "$d/stderr"; fail "sysfs ($h): standard error"; }
  python3 $S/tree.py "$d/root" > "$d/tree"
  cmp -s "$OUT/fs.tree" "$d/tree" || { diff "$OUT/fs.tree" "$d/tree"; fail "sysfs ($h): files differ"; }
  n=$((n + 1))
done
# POSIX and Node probe real symbolic links. The interpreter tree has no link entries.
d=$OUT/fs.links
mkdir -p "$d/root"
printf 1234567 > "$d/root/file"
if ln -s file "$d/root/linked" && ln -s missing "$d/root/dangling" && ln -s cyclic "$d/root/cyclic"; then
  CLEVER_ROOT="$d/root" "$OUT/sysfs" links < /dev/null || fail "sysfs links (native)"
  CLEVER_ROOT="$d/root" "$NODE" tests/io/main.mjs "$OUT/sysfs.wasm" links < /dev/null || fail "sysfs links (wasm)"
  n=$((n + 2))
fi
# `isTty` on a real terminal: `script` runs the program on a pseudo-terminal
if command -v script > /dev/null; then
  case $(uname -s) in
    Darwin) script -q /dev/null "$OUT/sysfs" tty < /dev/null > /dev/null || fail "sysfs tty (native)" ;;
    *) script -qec "$OUT/sysfs tty" /dev/null < /dev/null > /dev/null || fail "sysfs tty (native)" ;;
  esac
  n=$((n + 1))
fi
# the network oracle, twice in the interpreter
for h in interp interp2 native wasm; do
  d=$OUT/net.$h
  mkdir -p "$d"
  case $h in
    interp|interp2)
      "$CLEVER" run tests/io/sysnet.clvr main --net $S/net.net -- server 7000 0.0.0.0 \
        < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
    native) CLEVER_NET=$PWD/$S/net.net "$OUT/sysnet.c" server 7000 0.0.0.0 < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
    wasm) CLEVER_NET=$PWD/$S/net.net "$NODE" tests/io/main.mjs "$OUT/sysnet.wasm" server 7000 0.0.0.0 \
      < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
  esac
  cmp -s $S/net.out "$d/stdout" && cmp -s $S/net.err "$d/stderr" \
    || { diff $S/net.out "$d/stdout"; diff $S/net.err "$d/stderr"; fail "sysnet oracle ($h) differs"; }
  n=$((n + 1))
done
# real TCP on loopback, IPv4 and (when available) IPv6
tcp=0
for addr in 127.0.0.1 ::1; do
  ok=0
  for attempt in 1 2 3 4 5; do
    port=$((20000 + RANDOM % 20000))
    # Clear the previous listener's readiness before the background redirect races our grep.
    : > "$OUT/s.err"
    "$OUT/sysnet" server $port $addr > "$OUT/s.out" 2> "$OUT/s.err" &
    server=$!
    for _ in $(seq 100); do
      grep -q listening "$OUT/s.err" 2>/dev/null && break
      kill -0 $server 2>/dev/null || break
      sleep 0.05
    done
    if grep -q listening "$OUT/s.err"; then ok=1; break; fi
    # A late listener would otherwise wait forever for a client we never start.
    kill "$server" 2>/dev/null || true
    wait $server || true
  done
  if [ $ok = 0 ]; then
    [ $addr = ::1 ] && { echo "io sys: no IPv6 loopback here, skipped"; continue; }
    fail "cannot listen on $addr"
  fi
  "$OUT/sysnet" client $addr $port > "$OUT/c.out"
  wait $server
  host=$addr; [ $addr = ::1 ] && host='[::1]'
  printf 'peer %s\nnodelay 0\ngot hello there\nsent 12\nshutdown 0\nsend after shutdown 18446744073709551615\nsecond: timed out\n' "$host" > "$OUT/s.want"
  printf 'server %s\nreply HELLO THERE\nsecond closed 0\n' "$host" > "$OUT/c.want"
  cmp -s "$OUT/s.want" "$OUT/s.out" && cmp -s "$OUT/c.want" "$OUT/c.out" && [ "$(cat "$OUT/s.err")" = listening ] \
    || { cat "$OUT"/s.* "$OUT"/c.*; fail "TCP on $addr differs"; }
  tcp=$((tcp + 1))
done
echo "io sys: $n runs agree (interp twice, native by LLVM and through C, wasm: files, log, clock, env, stdin, exit status, network oracle); TCP on loopback: $tcp address families"
