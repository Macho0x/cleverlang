#!/usr/bin/env bash
# UDP sockets in Net: deterministic oracle across interp/native/wasm + real localhost loopback
# (blocking and non-blocking with poller) on IPv4 and IPv6.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
OUT=$PWD/out/io/udp
rm -rf "$OUT"
mkdir -p "$OUT"
S=tests/io/sys
fail() { echo "io udp: $*"; exit 1; }

"$CLEVER" c tests/io/sysudp.clvr --exe -o "$OUT/sysudp"
"$CLEVER" c tests/io/sysudp.clvr --exe --via-c -o "$OUT/sysudp.c"  # its host has the network oracle
"$CLEVER" wasm tests/io/sysudp.clvr -o "$OUT/sysudp.wasm"

n=0
for h in interp interp2 native wasm; do
  d=$OUT/oracle.$h
  mkdir -p "$d"
  case $h in
    interp|interp2)
      "$CLEVER" run tests/io/sysudp.clvr main --net $S/udp.net -- oracle 127.0.0.1 \
        < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
    native)
      CLEVER_NET=$PWD/$S/udp.net "$OUT/sysudp.c" oracle 127.0.0.1 \
        < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
    wasm)
      CLEVER_NET=$PWD/$S/udp.net "$NODE" tests/io/main.mjs "$OUT/sysudp.wasm" oracle 127.0.0.1 \
        < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
  esac
  cmp -s $S/udp.out "$d/stdout" && cmp -s $S/udp.err "$d/stderr" \
    || { diff $S/udp.out "$d/stdout"; diff $S/udp.err "$d/stderr"; fail "udp oracle ($h) differs"; }
  n=$((n + 1))
done

udp=0
for addr in 127.0.0.1 ::1; do
  set +e
  "$OUT/sysudp" loopback "$addr" < /dev/null > "$OUT/lb.out" 2> "$OUT/lb.err"
  st=$?
  set -e
  if [ $st != 0 ]; then
    if [ "$addr" = "::1" ] && grep -q "udpBind failed" "$OUT/lb.err"; then
      echo "io udp: no IPv6 loopback here, skipped"
      continue
    fi
    cat "$OUT/lb.out" "$OUT/lb.err"
    fail "UDP loopback on $addr failed (exit $st)"
  fi
  [ "$(cat "$OUT/lb.out")" = "udp loopback ok" ] && [ ! -s "$OUT/lb.err" ] \
    || { cat "$OUT/lb.out" "$OUT/lb.err"; fail "UDP loopback on $addr output differs"; }
  udp=$((udp + 1))
done
echo "io udp: $n oracle runs agree (interp twice, native, wasm); UDP loopback: $udp address families"
