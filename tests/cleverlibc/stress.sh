#!/bin/bash
# Run after build.sh and regression.sh. The new binaries live outside
# cleverlibc/ so that link.sh can replay its uniform release flags.
set -euo pipefail
cd "$(dirname "$0")/../.."
c=${CLEVER:-.lake/build/bin/clever}
for arch in arm64 x86_64; do
  dir=out/race/$arch
  for name in high_fd ipv6 timeout_progress sandbox; do
    src=$name
    opts=()
    if [ "$name" = sandbox ]; then src=fs_scan_walk; opts=(--sandbox); fi
    "$c" c "tests/cleverlibc/$src.clvr" --exe --platform linux-$arch --cleverlibc \
      --keep-c --release ${opts[@]+"${opts[@]}"} -o "$dir/$name"
  done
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
  '
  if [ "$arch" = x86_64 ] && [ "${GUEST_AMD64:-0}" = 1 ]; then
    bash tests/cleverlibc/guest-sandbox.sh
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
