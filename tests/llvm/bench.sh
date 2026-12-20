#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
for arch in arm64 x86_64; do
  plat=arm64
  if [ "$arch" = x86_64 ]; then plat=amd64; fi
  docker run --rm --platform linux/$plat -e RACE_VALUE=astra \
    -v "$PWD/out/llvm/$arch:/binset:ro" -v "$PWD/tests:/src:ro" \
    alpine:3.20 sh /src/llvm/measure.sh
done
