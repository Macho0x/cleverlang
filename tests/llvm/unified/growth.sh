#!/bin/bash
# Exercise both ways of launching workers with a changing number of ranges.
set -euo pipefail
cd "$(dirname "$0")/../../.."
c=${CLEVER:-.lake/build/bin/clever}
dir=$PWD/out/grand/growth-test
mkdir -p "$dir"
for platform in darwin-arm64 linux-arm64 linux-x86_64; do
  for backend in llvm c; do
    flags=()
    if [ "$backend" = llvm ]; then flags+=(--llvm); fi
    bin=$dir/$platform-$backend
    CLEVER_TRACE_EXEC=1 "$c" c tests/llvm/unified/growth.clvr --exe --platform "$platform" \
      --release --cleverlibc ${flags[@]+"${flags[@]}"} -o "$bin" 2>"$bin.log"
    if [ "$platform" = darwin-arm64 ]; then
      python3 - "$bin" <<'PY'
import subprocess, sys
assert subprocess.check_output([sys.argv[1]], timeout=30) == b'100 batches ok\n'
PY
    else
      arch=${platform#linux-}
      docker run --rm --platform linux/${arch/x86_64/amd64} -v "$dir:/t:ro" alpine:3.22 \
        sh -ec 'actual=$(timeout 30 "$1"); test "$actual" = "100 batches ok"' sh "/t/$platform-$backend"
    fi
    echo "PASS $platform $backend"
  done
done

