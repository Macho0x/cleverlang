#!/bin/bash
# The C, JS and wasm hosts of the fixtures in this directory, against the direct LLVM backend
# (macOS arm64), `clever js`, `clever wasm --direct`, `clever gate` and `--verify-bin`.
# The parts are independent and run side by side. CLEVER and LLVM_BIN override the tools.
#   run.sh [PART..]         all of them but `linux`
#   run.sh linux            the same C hosts in containers; LINUX_IMAGES="IMAGE:arm64 .." names
#                           local images with a C compiler (arm64 or x86_64)
set -uo pipefail
cd "$(dirname "$0")/../../.."
c=${CLEVER:-$PWD/.lake/build/bin/clever}
llvm=${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}
d=tests/cases/fix5_llvm
o=${OUT:-out/fix5_llvm}
mkdir -p "$o"
export PATH="$PATH:$llvm:/opt/homebrew/opt/lld/bin"
cc() { "$llvm/clang" -O2 -w -Wno-override-module -target arm64-apple-macos15 -isysroot "$(xcrun --show-sdk-path)" "$@"; }
ir() { "$c" c "$1" --llvm --platform darwin-arm64 "${@:3}" -o "$o/$2.ll"; }

t_abi() {
  "$c" header $d/abi.clvr -o "$o/abi.h" && ir $d/abi.clvr abi &&
    cc -I"$o" $d/abi_host.c "$o/abi.ll" -o "$o/abi" && "$o/abi"
}
t_names() { ir $d/names.clvr names && cc -fno-builtin $d/names_host.c "$o/names.ll" -o "$o/names" && "$o/names"; }
t_abs_trap() {
  "$c" c $d/abs_trap.clvr --exe --llvm --cleverlibc --platform darwin-arm64 -o "$o/abs_trap" || return 1
  "$o/abs_trap" > "$o/abs_trap.txt"; local rc=$?
  [ $rc -eq 133 ] && grep -q "abs = 5" "$o/abs_trap.txt" || { echo "abs(INT_MIN) did not trap: exit $rc"; return 1; }
}
t_div128() {
  ir $d/div128.clvr div128 && cc -c "$o/div128.ll" -o "$o/div128.o" || return 1
  if "$llvm/llvm-nm" -u "$o/div128.o" | grep -E "div|mod"; then echo "links a division libcall"; return 1; fi
  cc $d/div128_host.c "$o/div128.o" -o "$o/div128" && "$o/div128"
}
t_sha() {
  ir lib/crypto/src/hash/sha256.clvr sha256 && ir lib/crypto/src/hash/sha512.clvr sha512 &&
    cc $d/sha_host.c "$o/sha256.ll" "$o/sha512.ll" -o "$o/sha" && "$o/sha"
}
t_zeroize() {
  local s
  for s in "zeroize seal 65536" "zeroize_deep sealDeep 262144"; do
    set -- $s
    ir tests/sec/$1.clvr $1 && ir tests/sec/$1.clvr $1.keep --no-zeroize-secrets || return 1
    cc -O1 -DSEAL=$2 -DSCAN_BYTES=$3 tests/sec/zeroize_driver.c "$o/$1.ll" -o "$o/$1" && "$o/$1" clean || return 1
  done
  cc -O1 -DSEAL=seal tests/sec/zeroize_driver.c "$o/zeroize.keep.ll" -o "$o/zeroize.keep" && "$o/zeroize.keep" residue
}
t_stack() {
  ir tests/cases/stack_overflow.clvr stack && cc $d/stack_host.c "$o/stack.ll" -o "$o/stack" || return 1
  local f t rc
  for f in 0 1 2 3; do for t in main thread; do
    "$o/stack" $f 1000 $t > /dev/null || { echo "stack $f $t: shallow call failed"; return 1; }
    "$o/stack" $f 100000000 $t > /dev/null 2>&1; rc=$?
    [ $rc -eq 133 ] || { echo "stack $f $t: exit $rc, want the trap (133)"; return 1; }
  done; done
}
t_narrow() { "$c" js $d/narrow.clvr -o "$o/narrow.mjs" && node $d/narrow.mjs "$PWD/$o/narrow.mjs"; }
t_heap_grow() { "$c" wasm $d/heap_grow.clvr --direct -o "$o/heap_grow.wasm" && node $d/heap_grow.mjs "$o/heap_grow.wasm"; }
t_sorry_scan() {
  "$c" gate $d/sorry_scan.clvr > "$o/gate.txt" 2>&1 && { echo "the gate let a sorry through"; return 1; }
  grep -Eq "^sorry +fail" "$o/gate.txt"
}
t_clash() {
  # not the verdict: Apple clang outlines the entries' call of clv_stack_scrub (it is still
  # reached), which --verify-bin reports as missing
  "$c" secrets $d/clash.clvr --verify-bin --opt O2 > "$o/clash.txt"
  local a b
  a=$(awk '$1 == "T$f" {print $4}' "$o/clash.txt"); b=$(awk '$1 == "T_f" {print $4}' "$o/clash.txt")
  [ "$a" = 0 ] && [ "$b" = 2 ] || { echo "T.f: $a branches (want 0), T_f: $b (want 2)"; return 1; }
}

t_linux() {
  [ -n "${LINUX_IMAGES:-}" ] || { echo "set LINUX_IMAGES"; return 1; }
  local it a img bad=0 src
  for it in $LINUX_IMAGES; do
    a=${it##*:}; img=${it%:*}; mkdir -p "$o/$a"
    "$c" header $d/abi.clvr -o "$o/$a/abi.h" || return 1
    for src in abi:$d/abi.clvr names:$d/names.clvr div128:$d/div128.clvr stack:tests/cases/stack_overflow.clvr \
        zeroize:tests/sec/zeroize.clvr zeroize_deep:tests/sec/zeroize_deep.clvr "keep:tests/sec/zeroize.clvr --no-zeroize-secrets"; do
      # shellcheck disable=SC2086
      "$c" c ${src#*:} --llvm --platform linux-$a -o "$o/$a/${src%%:*}.ll" &&
        "$llvm/clang" -O2 -fPIC -w -target ${a/arm64/aarch64}-linux-gnu -c "$o/$a/${src%%:*}.ll" -o "$o/$a/${src%%:*}.o" || return 1
    done
    docker run --rm --network none --platform linux/${a/x86_64/amd64} -v "$PWD/$d:/s:ro" -v "$PWD/tests/sec:/sec:ro" \
      -v "$(cd "$o/$a" && pwd):/o:ro" "$img" sh /s/linux.sh || { echo "$img ($a) failed"; bad=1; }
  done
  return $bad
}

all="abi names abs_trap div128 sha zeroize stack narrow heap_grow sorry_scan clash"
for t in ${*:-$all}; do (if t_$t > "$o/$t.log" 2>&1; then echo ok; else echo FAIL; fi > "$o/$t.rc") & done
wait
bad=0
for t in ${*:-$all}; do
  echo "$(cat "$o/$t.rc") $t"
  [ "$(cat "$o/$t.rc")" = ok ] || { bad=1; sed 's/^/    /' "$o/$t.log"; }
done
exit $bad
