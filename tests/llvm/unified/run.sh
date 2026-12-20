#!/bin/bash
# Use the binaries inspected by build.py. Run tests/io/run.sh first.
set -euo pipefail
cd "$(dirname "$0")/../../.."
base=out/grand/llvm
src=tests/cleverlibc
lab=${CLEVER_APPS:-${CLEVER_PROJECTS:-$HOME/projects/clever}/native-lab/blood/release-git}
c=${CLEVER:-.lake/build/bin/clever}
reject() {
  local msg=$1 file=$2 out
  shift 2
  if out=$("$c" c "$file" --llvm --exe --cleverlibc "$@" -o "$base/rejected" 2>&1); then
    echo "unexpected admission of $file $*"
    exit 1
  fi
  grep -E "$msg" <<<"$out"
}
for f in "$src"/negative/*.clvr; do
  reject 'private platform symbol|private to the compiler-embedded sys unit' "$f" --platform linux-arm64
done
reject 'requires Linux Landlock' "$src/hello_args.clvr" --platform darwin-arm64 --sandbox
reject 'choose one backend' "$src/hello_args.clvr" --platform linux-arm64 --natir
reject 'use clever c' "$src/hello_args.clvr" --platform linux-arm64 --link runtime/clever_rt.c
bash "$src/darwin-run.sh" "$PWD/$base/darwin-arm64"
bash "$src/run.sh" "$base"
bash "$src/stress-run.sh" "$base"
bash "$src/hardening-trace.sh" "$base"
for arch in arm64 x86_64; do
  docker run --rm --platform linux/${arch/x86_64/amd64} -v "$PWD/tests:/w/tests:ro" \
    -v "$PWD/out/io:/w/out/io:ro" -v "$PWD/$base/$arch/regression:/t:ro" alpine:3.20 \
    timeout 90 sh /w/tests/cleverlibc/regression-linux.sh
done
for platform in darwin-arm64 linux-arm64 linux-x86_64; do
  bash "$src/run-apps.sh" "$platform" "$PWD/$base/${platform#linux-}" "$lab"
done
UNIFIED=$base bash tests/llvm/perf/check.sh
