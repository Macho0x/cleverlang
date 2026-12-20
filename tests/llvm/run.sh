#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
for arch in ${*:-arm64 x86_64}; do
  platform=arm64
  if [ "$arch" = x86_64 ]; then platform=amd64; fi
  bins="$PWD/out/llvm/$arch"
  docker run --rm --platform linux/$platform --dns 127.0.0.1 -e RACE_VALUE=astra \
    -v "$bins/llvm:/t/cleverlibc:ro" -v "$PWD/tests/cleverlibc:/src:ro" \
    alpine:3.20 sh /src/docker.sh
  docker run --rm --platform linux/$platform -v "$bins:/binset:ro" \
    -v "$PWD/tests:/src:ro" alpine:3.20 sh /src/llvm/apps.sh
done
