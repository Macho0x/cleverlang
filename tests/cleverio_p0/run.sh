#!/usr/bin/env bash
# CleverIO P0 gate (cleverlibc, LLVM release builds):
#   P0-1  1,500,000 scope { spawn } iterations in five shapes, inside the default 64 MiB
#         heap, at 1 and 4 threads: exit 0 and a flat, small RSS
#   P0-2  100,000 concurrent sleeps on one reactor; on Linux the process keeps a constant
#         handful of descriptors while they are pending (no timerfd per sleep)
#   P0-3  FD-ABA: a closed socket's handle, its descriptor reused, fails cleanly everywhere
#   P0-4  10,000 idle timed readers + 1,000 that get data: exactly one wake each (0 spurious),
#         and std.async.recvWithTimeoutAsync with the same load
#
#   tests/cleverio_p0/run.sh             native darwin-arm64 (on an Apple Silicon Mac)
#   tests/cleverio_p0/run.sh --linux     linux-arm64 and linux-x86_64 in Docker (alpine)
set -euo pipefail
cd "$(dirname "$0")/../.."
c=$PWD/${CLEVER:-.lake/build/bin/clever}
src=$PWD/tests/cleverio_p0
out=$PWD/out/cleverio_p0
mkdir -p "$out"

build() { # platform suffix
  local p=$1 s=$2
  for f in scope_stress timer_storm fd_aba timed_wakes; do
    "$c" c "$src/$f.clvr" --exe --llvm --cleverlibc --platform "$p" --release -o "$out/$f$s"
  done
  (cd "$src/timed_readers" && "$c" c src/main.clvr --exe --llvm --cleverlibc --platform "$p" --release -o "$out/timed_readers$s")
}

if [[ ${1:-} == --linux ]]; then
  for p in linux-arm64 linux-x86_64; do build "$p" ".$p"; done
  for arch in arm64:linux-arm64 amd64:linux-x86_64; do
    docker run --rm --platform "linux/${arch%%:*}" --ulimit nofile=50000:50000 -v "$out:/t:ro" -v "$src:/s:ro" \
      alpine:3.20 sh /s/check.sh "/t" ".${arch#*:}" linux
  done
  echo "== CLEVERIO P0 LINUX PASSED =="
  exit 0
fi

test "$(uname -sm)" = 'Darwin arm64'
build darwin-arm64 ""
ulimit -n 50000
sh "$src/check.sh" "$out" "" darwin
echo "== CLEVERIO P0 DARWIN PASSED =="
