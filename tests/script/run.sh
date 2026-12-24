#!/usr/bin/env bash
# CleverScript (SPEC-v3 §7.1):
#  * `clever script NAME.clvs` prints what tests/script/model.py (an independent Python
#    model) computes, for every script that has a model;
#  * `clever promote NAME.clvs` writes the typed program (inserted shares and literal
#    suffixes explicit, top-level statements in `main`), equal to NAME.promoted.clvr (a
#    regression golden, read by hand when recorded); the promoted program checks as a
#    `.clvr` and its `main` computes the same value;
#  * `clever script --test laws.clvs` runs the script's laws as property tests;
#  * `clever script --native` builds through C: the same output for basic and shares, a
#    second run reuses the cached binary, edge values of every printable scalar type print
#    as written below (by hand: two's complement bounds, 2^128 - 1), a trap exits 3.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for name in basic shares; do
  want=$(python3 tests/script/model.py "$name")
  got=$("$C" script "tests/script/$name.clvs")
  [[ "$got" == "$want" ]] || { echo "script: $name.clvs printed $got, the model says $want"; exit 1; }
  "$C" promote "tests/script/$name.clvs" -o "$tmp/$name.clvr"
  if [[ "${1:-}" == --record ]]; then cp "$tmp/$name.clvr" "tests/script/$name.promoted.clvr"; fi
  diff -u "tests/script/$name.promoted.clvr" "$tmp/$name.clvr" \
    || { echo "script: promote $name.clvs differs"; exit 1; }
  "$C" check "$tmp/$name.clvr" >/dev/null
  got2=$("$C" run "$tmp/$name.clvr" main)
  [[ "$got2" == "$want" ]] || { echo "script: promoted $name main gives $got2, want $want"; exit 1; }
done
# --native (the binary cache in $tmp, so the test leaves nothing behind)
export CLEVER_CACHE="$tmp/cache" CLEVER_SCRIPT_VERBOSE=1
for name in basic shares; do
  want=$(python3 tests/script/model.py "$name")
  got=$("$C" script --native "tests/script/$name.clvs" 2>"$tmp/err")
  [[ "$got" == "$want" ]] || { echo "script: --native $name.clvs printed $got, want $want"; exit 1; }
  grep -q "built" "$tmp/err" || { echo "script: --native $name: expected a build"; exit 1; }
  got=$("$C" script --native "tests/script/$name.clvs" 2>"$tmp/err")
  [[ "$got" == "$want" ]] || { echo "script: --native $name.clvs (cached) printed $got"; exit 1; }
  grep -q "cached" "$tmp/err" || { echo "script: --native $name: second run not cached"; exit 1; }
done
native_case() { # NAME SOURCE WANT
  printf '%b\n' "$2" > "$tmp/$1.clvs"
  local got; got=$("$C" script --native "$tmp/$1.clvs" 2>/dev/null)
  [[ "$got" == "$3" ]] || { echo "script: --native $1 printed '$got', want '$3'"; exit 1; }
  got=$("$C" script "$tmp/$1.clvs")
  [[ "$got" == "$3" ]] || { echo "script: $1 printed '$got', want '$3'"; exit 1; }
}
native_case i8 'val x: I8 = -128i8\nx + 3i8' -125
native_case i64 'val x: I64 = -9223372036854775807i64\nx - 1i64' -9223372036854775808
native_case u128max 'val x: U128 = 340282366920938463463374607431768211455u128\nx' 340282366920938463463374607431768211455
native_case i128min 'val x: I128 = -170141183460469231731687303715884105727i128\nx - 1i128' -170141183460469231731687303715884105728
native_case u8 'val x: U8 = 250u8\nx + 5u8' 255
native_case boolean 'val x = 3\nx > 2' true
printf 'val x: U8 = 255u8\nx + 1u8\n' > "$tmp/trap.clvs"
set +e
got=$("$C" script --native "$tmp/trap.clvs" 2>/dev/null); code=$?
set -e
[[ $code == 3 && "$got" == trap ]] || { echo "script: --native trap: exit $code, printed '$got'"; exit 1; }
printf 'val x: Array<U64, 2> = [1u64, 2u64]\nx\n' > "$tmp/arr.clvs"
if "$C" script --native "$tmp/arr.clvs" 2>"$tmp/err"; then echo "script: --native accepted an array result"; exit 1; fi
grep -q "run it without --native" "$tmp/err" || { echo "script: --native array: $(cat "$tmp/err")"; exit 1; }
unset CLEVER_CACHE CLEVER_SCRIPT_VERBOSE

"$C" script --test tests/script/laws.clvs -n 300 > "$tmp/laws.out"
grep -q "^ok law addMod_comm" "$tmp/laws.out" && grep -q "^ok law addMod_below" "$tmp/laws.out" \
  || { echo "script: --test"; cat "$tmp/laws.out"; exit 1; }
# a failing law prints a rerun command that works on the script as printed: it runs only that
# law, with the same seed and count; options may come before the file
code=0; "$C" script --test tests/script/laws_fail.clvs > "$tmp/fail.out" || code=$?
rerun=$(sed -n 's/^  rerun: clever //p' "$tmp/fail.out")
[[ $code == 4 && $rerun == "script --test tests/script/laws_fail.clvs --law short --seed 1 --n 1000" ]] \
  || { echo "script: --test rerun line (exit $code)"; cat "$tmp/fail.out"; exit 1; }
code=0; "$C" $rerun > "$tmp/rerun.out" || code=$?
[[ $code == 4 ]] && grep -q "^FAIL law short" "$tmp/rerun.out" && ! grep -q "first_empty" "$tmp/rerun.out" \
  && grep -q "^1 laws" "$tmp/rerun.out" || { echo "script: the rerun command (exit $code)"; cat "$tmp/rerun.out"; exit 1; }
"$C" script --test --seed 5 -n 50 tests/script/laws.clvs | grep -q "^ok law addMod_comm (" \
  || { echo "script: --test with options before the file"; exit 1; }
echo "script: basic, shares run, run --native (cached) and promote as modelled; native scalars and traps; laws.clvs passes --test; a failing law's rerun command works"
# a script over `io` (SPEC-v3 §7.1): its statements form `main(io: Io)`; interpreted, native
# and promoted, with a root and arguments (the expected lines by hand: three.txt has 3 lines,
# one.txt 1)
printf 'three.txt: 3\none.txt: 1\ntotal: 4\n' > "$tmp/io.want"
"$C" script tests/script/io.clvs --root tests/script/root -- three.txt one.txt < /dev/null > "$tmp/io.i"
"$C" script --native tests/script/io.clvs --root tests/script/root -- three.txt one.txt < /dev/null > "$tmp/io.n"
"$C" promote tests/script/io.clvs -o "$tmp/io.clvr"
grep -q '^fun main(io: Io) {' "$tmp/io.clvr" || { echo "script: promote io.clvs: no main(io: Io)"; exit 1; }
"$C" run "$tmp/io.clvr" main --root tests/script/root -- three.txt one.txt < /dev/null > "$tmp/io.p"
for t in i n p; do
  cmp -s "$tmp/io.want" "$tmp/io.$t" || { echo "script: io.clvs ($t) differs:"; diff "$tmp/io.want" "$tmp/io.$t"; exit 1; }
done
echo "script: io.clvs runs as main(io: Io): interpreted, native, promoted"
# a script imports `std` modules with no clever.toml (the counts and text by hand)
export CLEVER_STD="$PWD/lib/std" CLEVER_CACHE="$tmp/cache"
printf '2\n<> cd <> 77\n' > "$tmp/std.want"
"$C" script tests/script/import_std.clvs < /dev/null > "$tmp/std.i"
"$C" script --native tests/script/import_std.clvs < /dev/null > "$tmp/std.n"
"$C" promote tests/script/import_std.clvs -o "$tmp/std.clvr"
"$C" run "$tmp/std.clvr" main < /dev/null > "$tmp/std.p"
for t in i n p; do
  cmp -s "$tmp/std.want" "$tmp/std.$t" || { echo "script: import_std.clvs ($t) differs:"; diff "$tmp/std.want" "$tmp/std.$t"; exit 1; }
done
echo "script: import_std.clvs imports std.regex: interpreted, native, promoted"
