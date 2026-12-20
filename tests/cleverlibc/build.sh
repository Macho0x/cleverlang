#!/bin/bash
set -eu
cd "$(dirname "$0")/../.."
c=${CLEVER:-.lake/build/bin/clever}
for arch in arm64 x86_64; do
  dir=out/race/$arch/cleverlibc
  mkdir -p "$dir"
  for f in math_dns_check net_tcp_epoll hello_args mem_arena_stress fs_scan_walk threads_par_race; do
    echo "building linux-$arch $f"
    "$c" c tests/cleverlibc/$f.clvr --exe --platform linux-$arch --cleverlibc --keep-c --release -o "$dir/$f"
  done
done
