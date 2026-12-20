#!/bin/bash
# Check the same textual IR with six independent assembler versions.
set -euo pipefail
cd "$(dirname "$0")/../.."
for version in 18 19 20 21; do
  docker run --rm --platform linux/arm64 -e LLVM="$version" \
    -v "$PWD/out/llvm:/in:ro" "alpine:3.$((version+2))" sh -ec '
    apk add --no-cache "llvm$LLVM" >/dev/null
    export PATH=/usr/lib/llvm$LLVM/bin:$PATH
    llvm-as --version
    for f in /in/*/llvm/*.ll /in/features/*/*.ll; do
      llvm-as "$f" -o /dev/null
      echo "PASS $LLVM $f"
    done'
done
for version in 22 23; do
  tool="llvm-as-$version"
  if ! command -v "$tool" >/dev/null; then
    tool="/opt/homebrew/opt/llvm@$version/bin/llvm-as"
  fi
  "$tool" --version
  for f in out/llvm/*/llvm/*.ll out/llvm/features/*/*.ll; do
    "$tool" "$f" -o /dev/null
    echo "PASS $version $f"
  done
done
