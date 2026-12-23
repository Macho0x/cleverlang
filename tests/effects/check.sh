#!/usr/bin/env bash
# SPEC-v3 §4.3, §4.6: the `effects` checks that are not differential runs.
#
# * `clever check --effects F` prints the inferred effect set of every function. Each
#   tests/effects/NAME.effects is written by hand from the rules of §4.3 (never from
#   Clever's output) and must equal the output for tests/cases/NAME.clvr.
# * `clever prove F` checks the `@noabort` obligations and proves the laws. Each
#   tests/effects/NAME.prove holds the expected exit code and the expected `noabort` lines
#   and law verdicts (status and name) for tests/effects/NAME.clvr or, if there is none,
#   tests/cases/NAME.clvr: the conservation law of the STF example (eff_stf) is proven.
set -euo pipefail
cd "$(dirname "$0")/../.."
# `proof by bv` needs the SAT solver of the pinned toolchain (as tests/run.sh sets it)
export PATH="$HOME/.elan/bin:$PATH"
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/effects
mkdir -p "$OUT"
bad=0
for want in tests/effects/*.effects; do
  name=$(basename "$want" .effects)
  if ! diff -u "$want" <("$CLEVER" check --effects "tests/cases/$name.clvr"); then
    echo "tests/effects/$name.effects: effect sets differ"; bad=1
  fi
done
for want in tests/effects/*.prove; do
  name=$(basename "$want" .prove)
  src=tests/effects/$name.clvr
  [[ -f $src ]] || src=tests/cases/$name.clvr
  set +e
  "$CLEVER" prove "$src" -o "$OUT/$name.proofs.json" --cache "$OUT/cache" > "$OUT/$name.log" 2>&1
  code=$?
  set -e
  got=$( { echo "exit $code"; grep -E '^(noabort |proven |failed |FAILED |unproven )' "$OUT/$name.log" \
    | sed -E -e 's/^(proven \(assuming [^)]*\)) +([^ ]+).*/\1  \2/' -e 't' \
             -e 's/^proven \(clever kernel\) +([^ ]+).*/proven         \1/' -e 't' \
             -e 's/^(proven|failed|FAILED|unproven) +([^ ]+).*/\1         \2/' ; } )
  if ! diff -u "$want" <(echo "$got"); then
    echo "tests/effects/$name.prove: \`clever prove $src\` differs (log: $OUT/$name.log)"; bad=1
  fi
done
# `clever c --require-noabort` fails the build exactly when an obligation fails
for name in noabort_ok noabort_fail; do
  set +e
  "$CLEVER" c "tests/effects/$name.clvr" --require-noabort -o "$OUT/$name.c" > "$OUT/$name.c.log" 2>&1
  code=$?
  set -e
  want=0; [[ $name == noabort_fail ]] && want=1
  if [[ $code != "$want" ]]; then
    echo "clever c --require-noabort tests/effects/$name.clvr: exit $code, want $want"; bad=1
  fi
done
# `--require-noabort` checks the build the command makes (SPEC-v3 §4.3): with the manifest's
# proven `ensures`, noabort_ensures's table index has no site (exit 0), without it the site
# stays (exit 1), on `clever c` and on `clever wasm`; another program's manifest fails; a
# recursive strict export fails; any other command rejects the flag (exit 2)
M="$OUT/noabort_ensures.proofs.json"
expect_exit() {
  local want=$1; shift
  set +e; "$CLEVER" "$@" < /dev/null > "$OUT/require.log" 2>&1; local code=$?; set -e
  if [[ $code != "$want" ]]; then echo "clever $*: exit $code, want $want"; bad=1; fi
}
expect_exit 0 c tests/effects/noabort_ensures.clvr --use-proofs "$M" --require-noabort -o "$OUT/ne.c"
expect_exit 1 c tests/effects/noabort_ensures.clvr --require-noabort -o "$OUT/ne.c"
expect_exit 0 c -o "$OUT/ne.c" --require-noabort tests/effects/noabort_ensures.clvr --use-proofs "$M"
expect_exit 0 wasm tests/effects/noabort_ensures.clvr --use-proofs "$M" --require-noabort -o "$OUT/ne.wasm"
expect_exit 1 wasm tests/effects/noabort_ensures.clvr --require-noabort -o "$OUT/ne.wasm"
expect_exit 1 c tests/effects/noabort_ensures.clvr --use-proofs "$OUT/noabort_ok.proofs.json" --require-noabort -o "$OUT/ne.c"
expect_exit 1 c tests/effects/noabort_recursion.clvr --require-noabort -o "$OUT/nr.c"
expect_exit 1 wasm tests/effects/noabort_recursion.clvr --require-noabort -o "$OUT/nr.wasm"
expect_exit 1 wasm tests/effects/noabort_recursion.clvr --direct --require-noabort -o "$OUT/nr.wasm"
expect_exit 2 js tests/effects/noabort_ensures.clvr --require-noabort -o "$OUT/ne.js"
# a recursive `partial fun` needs no measure, but `@noabort(strict)` still fails on it
expect_exit 0 check tests/effects/noabort_partial_recursion.clvr
expect_exit 1 c tests/effects/noabort_partial_recursion.clvr --require-noabort -o "$OUT/npr.c"
expect_exit 1 wasm tests/effects/noabort_partial_recursion.clvr --require-noabort -o "$OUT/npr.wasm"
# the caller's facts reach a small function that calls a large `inline fun` with constants
expect_exit 0 c tests/effects/noabort_kernel_caller.clvr --require-noabort -o "$OUT/nk.c"
expect_exit 0 wasm tests/effects/noabort_kernel_caller.clvr --require-noabort -o "$OUT/nk.wasm"
expect_exit 0 wasm --direct tests/effects/noabort_kernel_caller.clvr --require-noabort -o "$OUT/nk.wasm"
# the copies of kernel callers leave the inliner's budget to the helper called beside them
expect_exit 0 c tests/effects/noabort_kernel_budget.clvr --require-noabort -o "$OUT/nb.c"
# the arithmetic `ensures` of noabort_ensures_expr is assumed at the call site
expect_exit 0 c tests/effects/noabort_ensures_expr.clvr --use-proofs "$OUT/noabort_ensures_expr.proofs.json" --require-noabort -o "$OUT/nx.c"
expect_exit 1 c tests/effects/noabort_ensures_expr.clvr --require-noabort -o "$OUT/nx.c"
# a package: `clever prove` of the entry proves the other file's `ensures` (`p::ix`), and the
# entry's build assumes it; without the manifest the obligation fails
expect_exit 0 prove tests/effects/pkg_ensures/main.clvr -o "$OUT/pkg_ensures.proofs.json" --cache "$OUT/cache"
grep -q '"name": "p::ix.ensures.0".*"status": "proven (clever kernel)"' "$OUT/pkg_ensures.proofs.json" \
  || { echo "clever prove tests/effects/pkg_ensures/main.clvr: p::ix.ensures.0 not proven"; bad=1; }
expect_exit 0 c tests/effects/pkg_ensures/main.clvr --use-proofs "$OUT/pkg_ensures.proofs.json" --require-noabort -o "$OUT/pk.c"
expect_exit 1 c tests/effects/pkg_ensures/main.clvr --require-noabort -o "$OUT/pk.c"
# the check is made on the module the command emits: `--direct`, options in any order, the
# validator's modes, host options; the last of several `--use-proofs` counts, as for the
# compile; a flag's text after `--` or as a value is not the flag
F=tests/effects/noabort_ensures.clvr
X=tests/effects/noabort_ensures_expr.clvr
MX="$OUT/noabort_ensures_expr.proofs.json"
for how in "c -o $OUT/ne.c" "wasm -o $OUT/ne.wasm" "wasm --direct -o $OUT/ned.wasm" \
           "c --freestanding -o $OUT/nef.c" "c --tv=strict -o $OUT/ne.c" "c --tv=off -o $OUT/ne.c" \
           "c --caps=host --trap=return -o $OUT/ne.c" "c --check-elisions -o $OUT/ne.c" \
           "c --opt-off sched --opt-off expand -o $OUT/ne.c"; do
  set -- $how
  expect_exit 0 "$@" --use-proofs "$MX" --require-noabort "$X"
  expect_exit 0 "$@" "$X" --require-noabort --use-proofs "$MX"
  expect_exit 1 "$@" "$X" --require-noabort
  expect_exit 1 "$@" "$X" --use-proofs "$MX" --require-noabort --use-proofs "$OUT/noabort_ok.proofs.json"
  expect_exit 0 "$@" "$X" --use-proofs "$OUT/noabort_ok.proofs.json" --require-noabort --use-proofs "$MX"
done
for o in --no-opt -g "--opt-off facts --opt-off linear,fold"; do
  expect_exit 1 c "$F" $o --use-proofs "$M" --require-noabort -o "$OUT/ne.c"
done
expect_exit 1 c "$F" --require-noabort -o "$OUT/ne.c" -- --freestanding
expect_exit 1 c "$F" --require-noabort -o "$OUT/--freestanding"
expect_exit 1 wasm "$F" --require-noabort -o "$OUT/ne.wasm" -- --use-proofs "$M"
# the trust report of both routes agrees
for t in c wasm; do
  for m in "" "--use-proofs $M"; do
    "$CLEVER" trust "$F" --target $t $m --no-env > "$OUT/ne.trust" 2>&1
    want='^failed +noabort +1$'; [[ -n $m ]] && want='^ +noabort +1 \(.*strict 1\)$'
    grep -qE "$want" "$OUT/ne.trust" || { echo "clever trust $F --target $t $m: no row '$want'"; bad=1; }
  done
done
# an executable is checked too (`main` and what it calls), and its arguments are its own
E=tests/effects/noabort_exe.clvr
expect_exit 1 c "$E" --exe -o "$OUT/nx" --require-noabort
expect_exit 0 c "$E" --exe -o "$OUT/nx"
expect_exit 0 run "$E" main -- --require-noabort
# what a caller of an export must check stays checked at the boundary
expect_exit 1 c tests/effects/noabort_requires.clvr --require-noabort -o "$OUT/nq.c"
# manifests: a clause that failed, one without a proof (whatever the manifest says of it), one
# of another source; `--verify` refuses an edited one and accepts its own
N=tests/effects/noabort_unproven.clvr
expect_exit 4 prove "$N" -o "$OUT/nu.proofs.json" --cache "$OUT/cache"
expect_exit 1 c "$N" --use-proofs "$OUT/nu.proofs.json" --require-noabort -o "$OUT/nu.c"
sed -e '/"name": "noproof.ensures.0"/s/"unproven"/"proven"/' "$OUT/nu.proofs.json" > "$OUT/nu1.proofs.json"
cmp -s "$OUT/nu.proofs.json" "$OUT/nu1.proofs.json" && { echo "nu1.proofs.json: not edited"; bad=1; }
grep -q 'noabort     lookNoproof: FAILED' <("$CLEVER" c "$N" --use-proofs "$OUT/nu1.proofs.json" --require-noabort -o "$OUT/nu.c" 2>&1) \
  || { echo "$N: an ensures without a proof was assumed from an edited manifest"; bad=1; }
sed -e 's/"failed"/"proven (clever kernel)"/' -e 's/"unproven"/"proven"/' "$OUT/nu.proofs.json" > "$OUT/nu2.proofs.json"
for how in "c -o $OUT/nu.c" "wasm -o $OUT/nu.wasm" "wasm --direct -o $OUT/nu.wasm" "trust"; do
  expect_exit 1 $how "$N" --use-proofs "$OUT/nu2.proofs.json" --verify
done
expect_exit 0 c "$F" --use-proofs "$M" --verify --require-noabort -o "$OUT/ne.c"
I=tests/effects/verify_invariant.clvr
expect_exit 0 prove "$I" -o "$OUT/vi.proofs.json" --cache "$OUT/cache"
expect_exit 0 prove "$I" --verify "$OUT/vi.proofs.json" --cache "$OUT/cache"
sed -e 's/"message": "invariant (data)/&, start where used/' "$OUT/vi.proofs.json" > "$OUT/vi1.proofs.json"
cmp -s "$OUT/vi.proofs.json" "$OUT/vi1.proofs.json" && { echo "vi1.proofs.json: not edited"; bad=1; }
expect_exit 4 prove "$I" --verify "$OUT/vi1.proofs.json" --cache "$OUT/cache"
{ cat "$F"; echo "// another source"; } > "$OUT/ne_stale.clvr"
expect_exit 1 c "$OUT/ne_stale.clvr" --use-proofs "$M" --require-noabort -o "$OUT/ne.c"
expect_exit 2 c "$F" --verify -o "$OUT/ne.c"
# an assumption is about the values passed: `f(v, v)` writes its by-value argument's variable
A=tests/effects/ensures_alias.clvr
expect_exit 0 prove "$A" -o "$OUT/ea.proofs.json" --cache "$OUT/cache"
for t in "" "--target c --use-proofs $OUT/ea.proofs.json" "--target wasm --use-proofs $OUT/ea.proofs.json"; do
  got=$("$CLEVER" run "$A" g 5 $t 2>&1)
  [[ $got == 111 ]] || { echo "clever run $A g 5 $t: $got, want 111"; bad=1; }
done
# a scalar `Bool` parameter is made valid without a trap on every target, one in memory is
# checked: the strict obligation holds for the first and fails for the second
B=tests/effects/noabort_bool.clvr
for how in "c -o $OUT/nb.c" "wasm -o $OUT/nb.wasm" "wasm --direct -o $OUT/nbd.wasm"; do
  expect_exit 0 $how "$B" --require-noabort
  expect_exit 1 $how tests/effects/noabort_bool_mem.clvr --require-noabort
done
expect_exit 0 wasm "$B" --require-noabort -o "$OUT/nb.wasm"
expect_exit 0 wasm --direct "$B" --require-noabort -o "$OUT/nbd.wasm"
expect_exit 0 js "$B" -o "$OUT/nb.mjs"
${NODE:-node} tests/effects/noabort_bool.mjs "$OUT/nb.wasm" "$OUT/nbd.wasm" "$OUT/nb.mjs" \
  || { echo "$B: a Bool parameter outside 0 and 1"; bad=1; }
# every other command rejects the flag
for cmd in prove trust check run js wasm-c lean flow hash test build; do
  expect_exit 2 $cmd "$F" --require-noabort
done
# `--consensus` (SPEC-v3 §5.7): the build is consensus code, so a program with floats fails
# exactly as if it declared `@consensus`, and one without them is unaffected
set +e
msg=$("$CLEVER" check --consensus tests/cases/flt_misc.clvr 2>&1); code=$?
"$CLEVER" check --consensus tests/cases/arith_checked.clvr > /dev/null 2>&1; code2=$?
set -e
if [[ $code != 1 ]] || ! grep -q "tests/cases/flt_misc.clvr:5:.*floats are not allowed in consensus code" <<<"$msg"; then
  echo "clever check --consensus tests/cases/flt_misc.clvr: exit $code: $msg"; bad=1
fi
if [[ $code2 != 0 ]]; then echo "clever check --consensus tests/cases/arith_checked.clvr: exit $code2"; bad=1; fi
[[ $bad == 0 ]] && echo "effects: $(ls tests/effects/*.effects tests/effects/*.prove | wc -l | tr -d ' ') checks agree"
exit $bad
