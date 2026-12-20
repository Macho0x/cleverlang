#!/bin/bash
# Pass the unmodified v0.3.0 compiler as $1 and a Linux pack directory in CLEVER_TARGETS.
set -eu
for arch in arm64 x86_64; do
  dir=out/race/$arch/musl
  mkdir -p "$dir"
  for f in hello_args mem_arena_stress fs_scan_walk net_tcp_epoll; do
    "$1" c tests/cleverlibc/$f.clvr --exe --platform linux-$arch --release -o "$dir/$f"
    llvm-strip -s "$dir/$f"
    file "$dir/$f"
  done
done
