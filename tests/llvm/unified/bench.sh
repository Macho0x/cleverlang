#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
base=out/grand
python3 tests/llvm/unified/native.py | tee "$base/native.log"
for arch in arm64 x86_64; do
  docker run --rm --platform linux/${arch/x86_64/amd64} -e ARCH="$arch" -e MODE=unified \
    -v "$PWD/$base/llvm/$arch:/binset/llvm/$arch:ro" \
    -v "$PWD/$base/baseline/$arch:/binset/baseline/$arch:ro" \
    -v "$PWD/out/perf/data:/data:ro" -v "$PWD/tests:/src:ro" \
    alpine:3.20 sh /src/llvm/perf/measure.sh 2>&1 | tee "$base/bench-$arch.log"
done
