#!/bin/bash
# Shared execution assertions for the C and direct LLVM builds.
set -euo pipefail
cd "$(dirname "$0")/../.."
base=$1
for arch in arm64 x86_64; do
  dir=$base/$arch
  platform=${arch/x86_64/amd64}
  run=(docker run --rm --platform linux/$platform --ulimit nofile=131072:131072
    -v "$PWD/$dir:/t:ro" -v "$PWD/tests/cleverlibc:/src:ro" --add-host alias.pr3:127.0.0.1)
  "${run[@]}" alpine:3.22 sh -ec '
    cd /tmp
    uname -m
    printf test >input
    CLEVER_THREADS=8 /t/high_fd >result &
    pid=$!
    peak=0
    while kill -0 "$pid" 2>/dev/null; do
      set -- /proc/$pid/task/*
      if [ "$#" -gt "$peak" ]; then peak=$#; fi
      sleep 0.01
    done
    wait "$pid"
    echo "kernel threads=$peak held=$(cat result)"
    test "$peak" = 8 && test "$(cat result)" = 65540 || exit 1
    CLEVER_THREADS=1 timeout 5 /t/timeout_progress
    CLEVER_THREADS=1 timeout 45 /t/regression/async_tcp_1000
    apk add --no-cache python3 >/dev/null
    python3 /src/dns-peer.py /t/ipv6 ALIAS.pr3
    python3 /src/dns-first-peer.py /t/dns_first
  '
  if [ "$arch" = x86_64 ] && [ "${GUEST_AMD64:-0}" = 1 ]; then
    bash tests/cleverlibc/guest-sandbox.sh "$base"
  else
    "${run[@]}" alpine:3.22 sh -ec '
      cd /tmp
      sh /src/tree.sh
      test "$(/t/sandbox)" = 6144
      rc=0
      CLEVER_ROOT=/ /t/sandbox || rc=$?
      test "$rc" = 70
      echo LANDLOCK_OK
    '
  fi
done
