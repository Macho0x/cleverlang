#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
test "$(uname -sm)" = 'Darwin arm64'
c=${CLEVER:-.lake/build/bin/clever}
dir=$PWD/out/race/darwin-arm64
mkdir -p "$dir"
src=$PWD/tests/cleverlibc
for f in "$src"/*.clvr tests/io/{async_sim,async_tcp_1000,sysudp}.clvr; do
  bin=$dir/$(basename "$f" .clvr)
  "$c" c "$f" --exe --platform darwin-arm64 --cleverlibc --release --keep-c -o "$bin"
  bash "$src/purity.sh" "$bin"
done
bash tests/cleverlibc/darwin-run.sh "$dir"
