#!/usr/bin/env bash
# The parts of the fix3_* regression tests that are not `>>> call` expectations: verdicts of
# `@noabort`, `clever checks --input`, what an extern may return, `clever secrets
# --verify-bin`, deep drops on a small native stack, and the size of boundary checks.
#   tests/cases/fix3_gates.sh            (CLEVER=path/to/clever, CC=clang)
# Prints one line per check and exits 1 if any failed.
set -uo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-$PWD/.lake/build/bin/clever}
CC=${CC:-clang}
RT=$PWD/runtime
CASES=$PWD/tests/cases
T=$(mktemp -d "${TMPDIR:-/tmp}/fix3.XXXXXX")
trap 'rm -rf "$T"' EXIT
cd "$T"
bad=0
ok() { echo "ok    $1"; }
no() { echo "FAIL  $1"; bad=1; }
# rejects NAME TEXT: --require-noabort refuses NAME.clvr, and says TEXT
rejects() {
  if "$C" c "$1.clvr" --require-noabort -o "$1.c" > "$1.out" 2>&1; then no "$1: accepted"
  elif grep -qF -- "$2" "$1.out"; then ok "$1: rejected ($2)"
  else no "$1: rejected without '$2'"; cat "$1.out"; fi
}
accepts() {
  if "$C" c "$1.clvr" --require-noabort -o "$1.c" > "$1.out" 2>&1; then ok "$1: accepted"
  else no "$1: rejected"; cat "$1.out"; fi
}

# ---- @noabort: tuple-result recursion, the abstract stack limit, tasks, large frames
cat > measure.clvr <<'CLVR'
@musttail
@noabort(strict)
fun spin(n: U64, acc: U64): (U64, U64) decreases (n) {
  if (n == 0u64) { return (acc, 0u64) }
  return spin(n, acc +% 1u64)
}
@noabort(strict)
export fun f(n: U64): U64 { val (a, b) = spin(n, 0u64); a +% b }
CLVR
rejects measure "FAILED"
cat > limit.clvr <<'CLVR'
@limits(stack = 1 KiB)
@musttail
@noabort(strict)
fun spin(n: U64, acc: U64): U64 decreases (n) {
  if (n == 0u64) { return acc }
  return spin(n - 1u64, acc +% n)
}
@noabort(strict)
export fun f(n: U64): U64 = spin(n, 0u64)
CLVR
rejects limit "FAILED (strict"
sed 1d limit.clvr > nolimit.clvr
accepts nolimit
cat > task.clvr <<'CLVR'
suspend fun inner(a: U64, b: U64): U64 { a / b }
@noabort
suspend fun viaTask(a: U64, b: U64): U64 = scope {
  val x = spawn { inner(a, b) }
  x.await()
}
export suspend fun f(a: U64, b: U64): U64 = viaTask(a, b)
CLVR
rejects task "division by zero"
frame() { cat > "$1.clvr" <<CLVR
@noabort(strict)
export fun f(n: U64): U64 {
  var a = [0u8; $2]
  a[n % $2u64] = 7u8
  var s = 0u64
  for (i in 0u64 until $2u64) { s = s +% a[i].toU64() }
  s
}
CLVR
}
frame bigframe 1000000; rejects bigframe "bytes of frames"
frame okframe 1000; accepts okframe

# ---- checks --input: input that reaches a guard through a callee's &mut, or by an index
cat > input.clvr <<'CLVR'
@cold fun fill(dst: &mut Array<U64, 4>, src: &Bytes) {
  dst[1] = src[0].toU64()
}
export fun f(src: &Bytes, k: U64): U64
  requires src.len == 4u64
{
  var a = [1u64; 4]
  fill(a, src)
  1000u64 / a[1]
}
export fun g(src: &Bytes, k: U64): U64
  requires src.len == 4u64
{
  var a = [1u64; 4]
  a[(k & 3u64)] = src[0].toU64()
  1000u64 / a[1]
}
CLVR
n=$("$C" checks input.clvr --input 2>/dev/null | grep -c division)
[ "$n" = 2 ] && ok "checks --input: 2 divisions" || no "checks --input: $n divisions, want 2"

# ---- extern results: a byte that is no Bool traps, a good one passes, UBSan sees nothing
cat > ext.clvr <<'CLVR'
data M(val n: U64)
fun M.pt(&mut this): (Bool, U8) { this = M(this.n + 1u64); return (true, 1u8) }
fun M.sb(&mut this): Bool { this = M(this.n + 1u64); true }
cap class Dev models M {
  extern fun pt(&mut this): (Bool, U8)
  extern fun sb(&mut this): Bool
}
export fun viaTuple(d: &mut Dev): U64 { val (b, c) = d.pt(); (if (b) 20u64 else 10u64) + c.toU64() }
export fun viaScalar(d: &mut Dev): U64 = if (d.sb()) 1u64 else 0u64
CLVR
if "$C" c ext.clvr --caps=host -o ext.c > ext.out 2>&1; then
  for t in "viaTuple 1 21" "viaTuple 0 11" "viaTuple 2 trap" "viaScalar 1 1" "viaScalar 0 0" "viaScalar 2 trap"; do
    read -r f byte want <<< "$t"
    cat > drv.c <<CC
#include <stdint.h>
#include <stdio.h>
struct r { uint8_t r0; uint8_t r1; };
struct r Dev_pt(void) { return (struct r){ $byte, 1 }; }
uint8_t Dev_sb(void) { return $byte; }
uint64_t $f(void);
int main(void) { printf("%llu\n", (unsigned long long)$f()); }
CC
    if ! "$CC" -O1 -fsanitize=undefined ext.c drv.c -o ext > cc.out 2>&1; then
      no "extern $f: does not compile"; cat cc.out; continue
    fi
    got=$( (./ext) 2> ub.out ) || got=trap
    if [ "$got" = "$want" ] && ! grep -q 'runtime error' ub.out; then ok "extern $f returning $byte: $want"
    else no "extern $f returning $byte: $got, want $want"; cat ub.out; fi
  done
else no "ext.clvr"; cat ext.out; fi

# ---- a Secret<Bool> the host passes is never branched on
cat > sec.clvr <<'CLVR'
export fun f(a: &Array<Secret<Bool>, 2>): U64 = 1u64
CLVR
if "$C" secrets sec.clvr --verify-bin > sec.out 2>&1; then ok "secrets --verify-bin: &Array<Secret<Bool>, 2>"
else no "secrets --verify-bin"; cat sec.out; fi

# ---- the check of a fixed array is a loop: its code does not grow with the length
for n in 100 16000; do
  echo "export fun f(a: &Array<Bool, $n>): U64 = 1u64" > "arr$n.clvr"
  "$C" c "arr$n.clvr" -o "arr$n.c" || no "Array<Bool, $n>: does not compile"
done
if [ -s arr100.c ] && [ -s arr16000.c ]; then
  a=$(($(wc -c < arr100.c))) b=$(($(wc -c < arr16000.c)))
  if [ $((b - a)) -lt 200 ]; then ok "Array<Bool, N>: $a bytes of C for N = 100, $b for N = 16000"
  else no "Array<Bool, N>: $a bytes of C for N = 100, $b for N = 16000"; fi
fi

# ---- 10^6 nested Bufs drop on a 256 KiB stack
"$C" c "$CASES/fix3_deep_buf_drop.clvr" -o deep.c || no "fix3_deep_buf_drop: does not compile"
cat > deepdrv.c <<'CC'
#include <stdint.h>
#include <stdio.h>
uint64_t nested(uint64_t), optional(uint64_t), mixed(uint64_t), shared(uint64_t);
int main(void) {
  uint64_t n = 1000000;
  printf("%llu %llu %llu %llu\n", (unsigned long long)nested(n), (unsigned long long)optional(n),
         (unsigned long long)mixed(n), (unsigned long long)shared(n));
}
CC
if "$CC" -O1 -I"$RT" deep.c deepdrv.c -o deep > cc.out 2>&1; then
  got=$(ulimit -s 256; ./deep 2>&1)
  want="1000001 999999 1 6"
  [ "$got" = "$want" ] && ok "deep Buf drops: $got" || no "deep Buf drops: '$got', want '$want'"
else no "deep drop driver"; cat cc.out; fi

exit $bad
