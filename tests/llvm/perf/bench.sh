#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
mode=${1:-bench}
case "$mode" in bench|current) ;; *) exit 2 ;; esac
for arch in arm64 x86_64; do
  plat=arm64
  if [ "$arch" = x86_64 ]; then plat=amd64; fi
  docker run --rm -e MODE="$mode" --platform linux/$plat -v "$PWD/out/perf/$arch:/binset:ro" \
    -v "$PWD/out/perf/data:/data:ro" -v "$PWD/tests:/src:ro" \
    alpine:3.20 sh /src/llvm/perf/measure.sh 2>&1 | tee "out/perf/$arch-$mode.log"
done
