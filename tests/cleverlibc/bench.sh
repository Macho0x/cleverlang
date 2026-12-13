#!/bin/bash
# Both variants see the same container-local fixture. Programs are copied
# off the host bind mount before measurements to avoid sharing overhead.
set -euo pipefail
cd "$(dirname "$0")/../.."
for arch in arm64 x86_64; do
  plat=arm64
  if [ "$arch" = x86_64 ]; then plat=amd64; fi
  docker run --rm --platform linux/$plat -v "$PWD/out/race/$arch:/t:ro" \
    -v "$PWD/tests/cleverlibc:/src:ro" alpine:3.20 sh -ec '
    uname -m
    apk add --no-cache hyperfine >/dev/null
    hyperfine --version
    cd /tmp
    sh /src/tree.sh
    for impl in cleverlibc musl; do
      mkdir "$impl"
      for f in hello_args fs_scan_walk net_tcp_epoll mem_arena_stress; do
        cp "/t/$impl/$f" "$impl/$f"
        echo "bytes $impl $f $(wc -c <"$impl/$f")"
      done
    done
    for f in fs_scan_walk mem_arena_stress; do
      hyperfine -N --warmup 3 --runs 15 --export-csv samples.csv "cleverlibc/$f" "musl/$f"
      cat samples.csv
      for r in 1 2 3 4 5; do
        for impl in cleverlibc musl; do
          busybox time -f "rssKiB $impl $f %M" "$impl/$f" >answer
          case "$f" in
            fs_scan_walk) test "$(cat answer)" = 6144 ;;
            mem_arena_stress) test "$(cat answer)" = 77476032 ;;
          esac
        done
      done
    done
    '
done
