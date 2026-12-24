#!/bin/bash
# Run after build.sh and regression.sh. The new binaries live outside
# cleverlibc/ so that link.sh can replay its uniform release flags.
set -euo pipefail
cd "$(dirname "$0")/../.."
c=${CLEVER:-.lake/build/bin/clever}
for arch in arm64 x86_64; do
  dir=out/race/$arch
  for name in high_fd ipv6 dns_first timeout_progress sandbox; do
    src=$name
    opts=()
    if [ "$name" = sandbox ]; then src=fs_scan_walk; opts=(--sandbox); fi
    "$c" c "tests/cleverlibc/$src.clvr" --exe --platform linux-$arch --cleverlibc \
      --keep-c --release ${opts[@]+"${opts[@]}"} -o "$dir/$name"
  done
done
bash tests/cleverlibc/stress-run.sh out/race
