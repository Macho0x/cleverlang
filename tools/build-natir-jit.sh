#!/bin/sh
# Bootstrap once using Clever's C library ABI. Both compiler and runtime
# are then linked into the CLI, with no library lookup at execution time.
set -eu
cd "$(dirname "$0")/.."
case "$(uname -sm)" in
  'Darwin arm64'|'Linux aarch64') ;;
  *) echo "NatIR JIT requires Darwin or Linux ARM64" >&2; exit 1 ;;
esac
nat=${1:-../clever-nat-04}
lake build clever
export CLEVER=$PWD/.lake/build/bin/clever
sh "$nat/scripts/jit-source.sh"
mkdir -p .lake/natir
ln -sfn "$(lean --print-prefix)/include" .lake/natir/include
xxd -i -n runtime "$nat/rt/natrt.clvr" >"$nat/out/jit/runtime.inc"
for unit in compiler run; do
  clang -std=gnu11 -O3 -ffp-contract=off -I"$nat/out/jit" -S "$nat/host/$unit.c" -o ".lake/natir/$unit.tmp"
done
mv .lake/natir/compiler.tmp .lake/natir/backend.s
mv .lake/natir/run.tmp .lake/natir/run.s
# Lake tracks the link arguments, but not changes inside .include.
mv "$CLEVER" .lake/natir/bootstrap
lake build clever
