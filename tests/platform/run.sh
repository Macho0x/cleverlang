#!/usr/bin/env bash
# SPEC-v3 §7.3 (2026-12-10): `targetOs()` / `targetArch()` per target (Clever/Core/Platform.lean).
#   * tests/platform/target.clvr prints the pair and the branch it keeps on the interpreter (this
#     machine's answer, as the native build's), natively, on wasm (`wasm wasm32`) and on JS
#     (`js`, through its exports);
#   * the C of `pick` is one `return` of this machine's value, optimized and with --no-opt:
#     the other branches and their strings are not compiled;
#   * a dead branch that calls an extern this machine lacks builds and runs (it is not
#     compiled);
#   * a program's own `targetOs` hides the builtin; `targetOs(1)` is an error;
#   * with a Linux target pack (CLEVER_TARGETS or out/targets), `clever c --exe --platform
#     linux-x86_64` answers for that machine: its C's `pick` is Linux's return (skipped
#     without one; `clever build --platform` passes the same `Core.Platform` to `Pkg.Build`).
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
OUT=$PWD/out/platform
rm -rf "$OUT"
mkdir -p "$OUT"
fail() { echo "target: $*"; exit 1; }
F=tests/platform/target.clvr
case $(uname -s) in Darwin) os=darwin ;; Linux) os=linux ;; *) fail "unknown system $(uname -s)" ;; esac
case $(uname -m) in arm64|aarch64) arch=aarch64 ;; x86_64|amd64) arch=x86_64 ;; *) fail "unknown CPU $(uname -m)" ;; esac
case $os in darwin) want=22 ;; linux) want=11 ;; esac
printf '%s %s\npick %s\n' $os $arch $want > "$OUT/native.want"
printf 'wasm wasm32\npick 33\n' > "$OUT/wasm.want"
"$CLEVER" run $F main < /dev/null > "$OUT/interp.out"
cmp -s "$OUT/native.want" "$OUT/interp.out" || { diff "$OUT/native.want" "$OUT/interp.out"; fail "interpreter"; }
"$CLEVER" c $F --exe -o "$OUT/target"
"$OUT/target" > "$OUT/native.out"
cmp -s "$OUT/native.want" "$OUT/native.out" || { diff "$OUT/native.want" "$OUT/native.out"; fail "native"; }
"$CLEVER" wasm $F -o "$OUT/target.wasm"
"$NODE" tests/io/main.mjs "$OUT/target.wasm" < /dev/null > "$OUT/wasm.out"
cmp -s "$OUT/wasm.want" "$OUT/wasm.out" || { diff "$OUT/wasm.want" "$OUT/wasm.out"; fail "wasm"; }
# JS builds no `main(io: Io)`: the exports of a copy without it
sed '/^fun main(io: Io)/,$d' $F > "$OUT/exports.clvr"
"$CLEVER" js "$OUT/exports.clvr" -o "$OUT/target.mjs"
[ "$("$NODE" "$OUT/target.mjs" pick)" = 44 ] || fail "js: pick is not 44"
[ "$("$NODE" "$OUT/target.mjs" osLen)" = 2 ] || fail "js: targetOs() is not 2 bytes"
# the C keeps one branch: `pick` is a single return, and no other target's name is in the file
for opt in "" --no-opt; do
  "$CLEVER" c $F $opt -o "$OUT/target.c"
  body=$(sed -n '/^uint64_t pick(void) {/,/^}/p' "$OUT/target.c")
  [ "$(printf '%s\n' "$body" | sed -n 2p | tr -d ' ')" = "returnUINT64_C($want);" ] \
    && [ "$(printf '%s\n' "$body" | wc -l | tr -d ' ')" = 3 ] \
    || { printf '%s\n' "$body"; fail "pick ($opt) is not one return of $want"; }
  for other in linux darwin wasm; do
    [ $other = $os ] && continue
    # the name's bytes, as the C prints a data segment: 0x6c, 0x69, ..
    hex=$(printf %s $other | od -An -tx1 | xargs | sed 's/\([0-9a-f][0-9a-f]\)/0x\1/g; s/ /, /g')
    ! grep -q -- "$hex" "$OUT/target.c" || fail "the C ($opt) still holds \"$other\""
  done
done
# a branch never taken here may call what this machine lacks: it is not compiled
for opt in "" --no-opt; do
  "$CLEVER" c tests/platform/dead_extern.clvr $opt --exe --keep-c -o "$OUT/dead_extern" > "$OUT/dead_extern.log" 2>&1 \
    || { cat "$OUT/dead_extern.log"; fail "dead_extern ($opt) does not build"; }
  [ "$("$OUT/dead_extern")" = 42 ] || fail "dead_extern ($opt)"
  ! grep -q viaMissing "$OUT/dead_extern.c" 2> /dev/null || fail "dead_extern ($opt): the dead helper is in the C"
done
[ "$("$CLEVER" run tests/platform/dead_extern.clvr main < /dev/null)" = 42 ] || fail "dead_extern (interpreter)"
[ "$("$CLEVER" run tests/platform/shadow.clvr f)" = 1 ] || fail "a program's own targetOs"
printf 'export fun f(): U64 = targetOs(1).len\n' > "$OUT/bad.clvr"
if "$CLEVER" check "$OUT/bad.clvr" 2> "$OUT/bad.err"; then fail "targetOs(1) was accepted"; fi
grep -q 'targetOs()` takes no arguments' "$OUT/bad.err" || { cat "$OUT/bad.err"; fail "targetOs(1): wrong error"; }
cross=skipped
if "$CLEVER" c $F --exe --keep-c --sandbox --platform linux-x86_64 -o "$OUT/cross" > "$OUT/cross.log" 2>&1; then
  body=$(sed -n '/^uint64_t pick(void) {/,/^}/p' "$OUT/cross.c")
  [ "$(printf '%s\n' "$body" | sed -n 2p | tr -d ' ')" = "returnUINT64_C(11);" ] \
    || { printf '%s\n' "$body"; fail "--platform linux-x86_64: pick is not Linux's"; }
  cross="linux-x86_64 (--platform)"
elif ! grep -q "target pack\|clang and lld" "$OUT/cross.log"; then
  cat "$OUT/cross.log"; fail "--platform linux-x86_64"
fi
echo "target: cross build: $cross"
echo "target: $os $arch on the interpreter and natively, wasm wasm32, js js; one branch compiled"
