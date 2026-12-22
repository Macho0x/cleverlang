#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
test "$(uname -sm)" = 'Darwin arm64'
c=${CLEVER:-.lake/build/bin/clever}
dir=$PWD/out/race/darwin-arm64
mkdir -p "$dir"
src=$PWD/tests/cleverlibc
jobs=${CLEVER_JOBS:-$(sysctl -n hw.ncpu 2>/dev/null || nproc)}
files=("$src"/*.clvr tests/io/{async_sim,async_tcp_1000,sysudp}.clvr)
printf '%s\0' "${files[@]}" | C="$c" DIR="$dir" SRC="$src" xargs -0 -n 1 -P"$jobs" bash -c '
  set -euo pipefail
  f=$1
  bin=$DIR/$(basename "$f" .clvr)
  "$C" c "$f" --exe --platform darwin-arm64 --cleverlibc --release --keep-c -o "$bin"
  bash "$SRC/purity.sh" "$bin"
' _
bash tests/cleverlibc/darwin-run.sh "$dir"
