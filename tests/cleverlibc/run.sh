#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
for arch in arm64 x86_64; do
  plat=arm64
  if [ "$arch" = x86_64 ]; then plat=amd64; fi
  docker run --rm --platform linux/$plat --dns 127.0.0.1 -e RACE_VALUE=astra \
    -v "$PWD/out/race/$arch:/t:ro" -v "$PWD/tests/cleverlibc:/src:ro" alpine:3.20 sh /src/docker.sh
done
