#!/usr/bin/env bash
# Branch hints, `@cold`, `@inline(always)`, `@musttail` and `@preserve_none` in the generated C
# (SPEC-v3 §6.13),
# and the pointer parameters that are not `restrict` (SPEC-v1 §3.4).
#
#   1. the C of layout.clvr has the attributes and `__builtin_expect`s the source asks for, and
#      compiles without warnings (also with -pedantic);
#   2. mutual cycles and a dispatcher run 10^8 calls deep at -O0, where clang makes no tail
#      call it is not told to make, and give the model's results; the same program built with
#      -DCLEVER_NO_MUSTTAIL at that depth dies (so the depth tests the stack);
#   3. a compiler without the attribute is an #error;
#   4. --trap=return: the status of a trap at the bottom of the cycle, and unlikely trap arms;
#   5. the laws of tests/cases/layout_hints.clvr that mention hints are proven.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
OUT=out/layout
mkdir -p "$OUT"
src=tests/layout/layout.clvr
W="-std=c11 -Wall -Wextra -Werror -pedantic"
bad=0
fail() { echo "layout: $*"; bad=1; }
want() {  # want <file> <regex> <what>
  grep -qE -- "$2" "$1" || fail "$3: no match for /$2/ in $1"
}

"$CLEVER" c "$src" -o "$OUT/layout.c"
C="$OUT/layout.c"
want "$C" '^static uint64_t clv_f[0-9]+_rare\(.*\) __attribute__\(\(unused, cold, noinline\)\);' '@cold'
want "$C" '^static inline uint64_t clv_f[0-9]+_mix\(.*\) __attribute__\(\(unused, always_inline\)\);' '@inline(always)'
want "$C" '^uint64_t coldExport\(uint64_t .*\) __attribute__\(\(cold, noinline\)\);' '@cold export'
hinted=$(sed -n '/^uint64_t hinted(uint64_t v[^;]*{/,/^}/p' "$C")
ones=$(grep -c '__builtin_expect(!!([^)]*), 1)' <<<"$hinted" || true)
zeros=$(grep -c '__builtin_expect(!!([^)]*), 0)' <<<"$hinted" || true)
[[ $ones == 1 && $zeros == 2 ]] || fail "hinted(): $ones likely and $zeros unlikely branches, want 1 and 2 (a likely, an unlikely, and a likely under \`!\`)"
[[ $(grep -cE 'CLV_MUSTTAIL return (clv_g_)?clv_f' "$C") -ge 6 ]] || fail "fewer than 6 tail calls"
[[ $(grep -cE 'CLV_MUSTTAIL_VOID\(return (clv_g_)?clv_f' "$C") == 2 ]] || fail "not 2 Unit tail calls"
# a self call is a loop, not a call
if sed -n '/^static uint64_t clv_f[0-9]*_self(uint64_t v[^;]*{/,/^}/p' "$C" | grep -q '_self('; then
  fail "the self call of \`self\` is still a call"
fi
# handles passed by value are not `restrict` (two may be shares of one block)
want "$C" '^static uint64_t clv_f[0-9]+_sumLens\(uint8_t \*v[0-9]+_a, uint8_t \*v[0-9]+_b, uint64_t' 'handle parameters'
# a locked object behind `&` is neither `const` nor `restrict`; its members' fields are
"$CLEVER" c tests/cases/shared_locked_alias.clvr -o "$OUT/locked.c"
want "$OUT/locked.c" '^static uint64_t clv_f[0-9]+_twice\(uint8_t \*v[0-9]+_a, uint8_t \*v[0-9]+_b, uint64_t' 'locked borrows'
# a `&mut` aggregate is still `restrict`
want "$C" '^static void clv_f[0-9]+_push\(uint64_t v[0-9]+_n, uint8_t \*restrict v' '&mut'

# `@preserve_none`: the macro on every prototype and definition, no stack check in the cycle, no
# warning (also with -pedantic, and with the attribute turned off); nothing on wasm
"$CLEVER" c tests/cases/preserve_none_vm.clvr -o "$OUT/pn.c"
want "$OUT/pn.c" '^#define CLV_PRESERVE_NONE __attribute__\(\(preserve_none\)\)' '@preserve_none prelude'
want "$OUT/pn.c" '^static CLV_PRESERVE_NONE uint64_t clv_f[0-9]+_op1\(.*\) __attribute__\(\(unused\)\);' '@preserve_none prototype'
want "$OUT/pn.c" '^CLV_PRESERVE_NONE uint64_t clv_f[0-9]+_op1\(.*\) \{' '@preserve_none definition'
if grep -q 'clv_g_\|CLV_STACK_LOW' "$OUT/pn.c"; then fail "a cycle of @musttail functions has a stack check"; fi
for o in -O0 -O3; do
  $CC $W $o -c "$OUT/pn.c" -o "$OUT/pn$o.o" || fail "@preserve_none C $o"
done
$CC $W -O2 -DCLV_PRESERVE_NONE= -c "$OUT/pn.c" -o "$OUT/pn-off.o" || fail "@preserve_none turned off"
"$CLEVER" wasm-c tests/cases/preserve_none_vm.clvr -o "$OUT/pn-wasm.c"
if grep -q 'PRESERVE_NONE' "$OUT/pn-wasm.c"; then fail "@preserve_none in the wasm32 C"; fi

# the wasm optimizer's scalar inliner leaves the call of a cold function
"$CLEVER" flow "$src" --target wasm > "$OUT/wasm.flow"
want "$OUT/wasm.flow" 'Inst.call .* "rare"' '@cold on wasm'

for o in -O0 -O2; do
  $CC $W $o "$C" tests/layout/driver.c -o "$OUT/layout$o"
  diff <(python3 tests/layout/model.py 1001) <("$OUT/layout$o" 1001) || fail "$o, depth 1001"
done
deep=100000000
# the model of the deep run: its recurrences in C, since 10^8 steps of Python take minutes
$CC $W -O2 tests/layout/model.c -o "$OUT/model"
diff <(python3 tests/layout/model.py 1001) <("$OUT/model" 1001) || fail "model.c and model.py differ"
"$OUT/model" $deep > "$OUT/deep.want"
"$OUT/layout-O0" $deep > "$OUT/deep.got" || fail "depth $deep at -O0 died"
diff "$OUT/deep.want" "$OUT/deep.got" || fail "depth $deep at -O0"
$CC $W -O0 -DCLEVER_MUSTTAIL_PRESERVE_NONE "$C" tests/layout/driver.c -o "$OUT/layout-preserve-none"
"$OUT/layout-preserve-none" "$deep" > "$OUT/deep.preserve-none" || fail "preserve_none depth $deep at -O0 died"
diff "$OUT/deep.want" "$OUT/deep.preserve-none" || fail "preserve_none depth $deep at -O0"
$CC -std=c11 -O0 -DCLEVER_NO_MUSTTAIL "$C" tests/layout/driver.c -o "$OUT/layout-nomt"
diff <(python3 tests/layout/model.py 1001) <("$OUT/layout-nomt" 1001) || fail "-DCLEVER_NO_MUSTTAIL, depth 1001"
if bash -c '"$0" "$1" > /dev/null; exit $?' "$OUT/layout-nomt" $deep 2> /dev/null; then
  fail "ordinary calls survived depth $deep at -O0: the depth does not test the stack"
fi
# no attribute: an error, never an ordinary call
if $CC -std=c11 -fsyntax-only -D__has_attribute\(x\)=0 "$C" > "$OUT/nattr.log" 2>&1; then
  fail "a compiler without the musttail attribute accepted the C"
fi
want "$OUT/nattr.log" '@musttail: this C compiler has no' 'missing attribute'

"$CLEVER" c "$src" --trap=return -o "$OUT/trap.c"
for o in -O0 -O2; do
  $CC $W $o -DTRAP_RETURN "$OUT/trap.c" tests/layout/driver.c -o "$OUT/trap$o"
  diff <(python3 tests/layout/model.py 1001 trap) <("$OUT/trap$o" 1001) || fail "--trap=return $o"
done
$CC $W -O2 -DTRAP_RETURN -DCLEVER_MUSTTAIL_PRESERVE_NONE "$OUT/trap.c" tests/layout/driver.c -o "$OUT/trap-preserve-none"
diff <(python3 tests/layout/model.py 1001 trap) <("$OUT/trap-preserve-none" 1001) || fail "preserve_none with --trap=return"
want "$OUT/trap.c" '^ *if \(__builtin_expect\(!!\(v[0-9]+_dz\), 0\)\) \{' 'trap arms under --trap=return'
if grep -q '__builtin_expect(!!(v[0-9]*_dz)' "$C"; then
  fail "a trap arm is hinted without --trap=return (it ends in __builtin_trap)"
fi

set +e
"$CLEVER" prove tests/cases/layout_hints.clvr -o "$OUT/hints.json" --cache "$OUT/cache" > "$OUT/prove.log" 2>&1
code=$?
set -e
[[ $code == 0 ]] || { cat "$OUT/prove.log"; fail "clever prove tests/cases/layout_hints.clvr: exit $code"; }
for l in branchHint pickHint maxBound; do want "$OUT/prove.log" "^proven \\(clever kernel\\) +$l " "law $l"; done
want "$OUT/prove.log" '^proven +hintIsId ' 'law hintIsId'

[[ $bad == 0 ]] && echo "layout: hints, cold and inlined functions, tail calls $deep deep"
exit $bad
