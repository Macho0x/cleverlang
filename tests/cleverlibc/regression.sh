#!/bin/bash
# Run after tests/io/run.sh, which generates the oracle and mapping fixtures.
set -euo pipefail
cd "$(dirname "$0")/../.."
c=${CLEVER:-.lake/build/bin/clever}
test -f out/io/oracles.want && test -f out/io/map/out.want || {
  echo 'Run tests/io/run.sh first' >&2
  exit 1
}
for arch in arm64 x86_64; do
  dir=out/race/$arch/regression
  mkdir -p "$dir"
  for f in tools/cross/progs/par tests/io/{async_sim,async_tcp_1000,sysudp,oracles,scan-direct,scan-fused,sysfs,mapfile,scan}; do
    echo "build $arch $f"
    "$c" c "$f.clvr" --exe --platform linux-$arch --cleverlibc -o "$dir/${f##*/}"
  done
  plat=arm64
  if [ "$arch" = x86_64 ]; then plat=amd64; fi
  docker run --rm --platform linux/$plat -v "$PWD/tests:/w/tests:ro" \
    -v "$PWD/out/io:/w/out/io:ro" -v "$PWD/$dir:/t:ro" alpine:3.20 \
    timeout 90 sh /w/tests/cleverlibc/regression-linux.sh
done
