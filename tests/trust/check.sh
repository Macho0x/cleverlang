#!/usr/bin/env bash
# SPEC-v3 §6 (stream `trust`): the trust report, content hashes, legalization lemmas.
#
# * Golden trust reports (tests/trust/golden/): for every lib/crypto program the report
#   `clever c` and `clever wasm` write with `--trust-report R --no-env`, and the text and
#   JSON reports of examples/goldilocks_contracts.clvr, tests/cases/eff_stf.clvr and
#   examples/u128.clvr (laws proven by the Clever kernel, their translation proven) built
#   with the manifest `clever prove` writes for them. The goldens are produced by Clever,
#   so they are regression tests, reviewed by hand when they change (§6.9), not oracles:
#   after a deliberate change run `tests/trust/check.sh --update` and read the diff.
# * Environment rows (no --no-env): the compiler hash is the SHA-256 of the binary
#   (`sha256sum`/`shasum`), and the wasm `size` row equals the code section that
#   tests/trust/wasm_code_size.py reads from the linked module.
# * Every lemma Clever/Trust/Legalize.lean names exists in Clever/Flow/LegalizeProofs.lean.
# * What the build uses (§6.1): tests/trust/reach/ imports std; the report lists only the std
#   code the program reaches, each function block under the file that declares it.
# * Hash invariance: tests/trust/hash/check.sh.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
case $CLEVER in /*) ;; *) CLEVER=$PWD/$CLEVER ;; esac  # (hash/check.sh runs in its own folder)
OUT=out/trust
mkdir -p "$OUT"
update=0; [[ "${1:-}" == --update ]] && update=1
bad=0
golden() {  # golden <name> <file produced>
  local want=tests/trust/golden/$1
  if [[ $update == 1 ]]; then cp "$2" "$want"; return; fi
  if [[ ! -f $want ]]; then echo "missing golden $want (tests/trust/check.sh --update)"; bad=1; return; fi
  if ! diff -u "$want" "$2" > "$OUT/$1.diff"; then
    echo "trust report differs from $want:"; head -n 40 "$OUT/$1.diff"; bad=1
  fi
}

JOBS=${CLEVER_JOBS:-$(sysctl -n hw.ncpu 2>/dev/null || nproc)}
R=tests/trust/reach
PROVE_SRCS=(examples/goldilocks_contracts.clvr tests/cases/eff_stf.clvr examples/u128.clvr)
CASE_SRCS=(tests/cases/poly_generic_fun.clvr tests/cases/eff_extern_models.clvr tests/cases/adt_result.clvr
  tests/cases/shared_locked.clvr tests/cases/shared_atomic.clvr)

# Prepare lemmas.lean up front so `lake env lean` runs alongside the compiler jobs.
if [[ $update == 0 ]]; then
  { echo "import Clever.Flow.LegalizeProofs"
    grep -o 'some "Legalize.Proofs\.[A-Za-z0-9_]*"' Clever/Trust/Legalize.lean | sort -u \
      | sed -E 's/some "(.*)"/#check @Clever.Flow.\1/'; } > "$OUT/lemmas.lean"
fi

# Dispatch every independent build/prove/trust/check job into one parallel pool.
run_job() {
  local kind=$1 a=${2:-} b=${3:-}
  case "$kind" in
    crypto)
      local name; name=$(basename "$b" .clvr)
      "$CLEVER" "$a" "$b" -o "$OUT/$name.$a" --trust-report "$OUT/$name.$a.txt" --no-env \
        > "$OUT/$name.$a.log" 2>&1 || { echo "clever $a $b failed (log: $OUT/$name.$a.log)"; return 1; }
      ;;
    prove_trust)
      local name; name=$(basename "$a" .clvr)
      "$CLEVER" prove "$a" -o "$OUT/$name.proofs.json" --cache "$OUT/cache-$name" > "$OUT/$name.prove.log" 2>&1 \
        || { echo "clever prove $a failed (log: $OUT/$name.prove.log)"; return 1; }
      "$CLEVER" trust "$a" --use-proofs "$OUT/$name.proofs.json" --no-env > "$OUT/$name.trust.txt"
      sed -i.bak "s#$OUT/#OUT/#g" "$OUT/$name.trust.txt"
      "$CLEVER" trust "$a" --use-proofs "$OUT/$name.proofs.json" --no-env --json --target wasm > "$OUT/$name.trust.json"
      sed -i.bak "s#$OUT/#OUT/#g" "$OUT/$name.trust.json"
      ;;
    case_trust)
      local name; name=$(basename "$a" .clvr)
      "$CLEVER" trust "$a" --no-env > "$OUT/$name.trust.txt"
      ;;
    reach)
      local name; name=$(basename "$b" .clvr)
      if [[ "$a" == json ]]; then
        "$CLEVER" trust "$b" --no-env --json > "$OUT/$name.trust.json"
      else
        "$CLEVER" trust "$b" --no-env > "$OUT/$name.trust.txt"
      fi
      ;;
    env)
      "$CLEVER" wasm lib/crypto/src/hash/sha256.clvr -o "$OUT/env.wasm" --trust-report "$OUT/env.txt" 2> "$OUT/env.log"
      ;;
    lemmas)
      lake env lean "$OUT/lemmas.lean" > "$OUT/lemmas.log" 2>&1 \
        || { echo "a lemma named by Clever/Trust/Legalize.lean does not exist:"; cat "$OUT/lemmas.log"; return 1; }
      ;;
    budget)
      local t=$a
      set +e
      "$CLEVER" "$t" tests/trust/budget/small.clvr -o "$OUT/budget_small.$t" > /dev/null 2> "$OUT/budget_small.$t.log"
      echo $? > "$OUT/budget_small.$t.rc"
      "$CLEVER" "$t" tests/trust/budget/ample.clvr -o "$OUT/budget_ample.$t" > /dev/null 2> "$OUT/budget_ample.$t.log"
      echo $? > "$OUT/budget_ample.$t.rc"
      set -e
      ;;
    hash)
      CLEVER="$CLEVER" tests/trust/hash/check.sh > "$OUT/hash.log" 2>&1
      ;;
  esac
}
export -f run_job

{
  # Dispatch largest crypto builds first (LPT) so slow wasm/c builds start at t=0.
  for src in $(wc -c lib/crypto/src/*/*.clvr | grep -v ' total$' | sort -rn | awk '{print $2}'); do
    printf '%s\0%s\0%s\0' crypto wasm "$src"
    printf '%s\0%s\0%s\0' crypto c "$src"
  done
  for src in "${PROVE_SRCS[@]}"; do
    printf '%s\0%s\0%s\0' prove_trust "$src" -
  done
  for src in "${CASE_SRCS[@]}"; do
    printf '%s\0%s\0%s\0' case_trust "$src" -
  done
  if [[ $update == 0 ]]; then
    printf '%s\0%s\0%s\0' reach txt "$R/std_monoid.clvr"
    printf '%s\0%s\0%s\0' reach txt "$R/std_base64.clvr"
    printf '%s\0%s\0%s\0' reach json "$R/own_decls.clvr"
    printf '%s\0%s\0%s\0' env - -
    printf '%s\0%s\0%s\0' lemmas - -
    printf '%s\0%s\0%s\0' budget c -
    printf '%s\0%s\0%s\0' budget wasm -
    printf '%s\0%s\0%s\0' hash - -
  fi
} | CLEVER="$CLEVER" OUT="$OUT" xargs -0 -n 3 -P"$JOBS" bash -c 'run_job "$0" "$1" "$2"' || bad=1

n=0
for src in lib/crypto/src/*/*.clvr; do
  name=$(basename "$src" .clvr)
  for t in c wasm; do
    [[ -f $OUT/$name.$t.txt ]] && golden "$name.$t.txt" "$OUT/$name.$t.txt"
    n=$((n + 1))
  done
done
for src in "${PROVE_SRCS[@]}"; do
  name=$(basename "$src" .clvr)
  [[ -f $OUT/$name.trust.txt ]] && golden "$name.trust.txt" "$OUT/$name.trust.txt"
  [[ -f $OUT/$name.trust.json ]] && golden "$name.trust.json" "$OUT/$name.trust.json"
  n=$((n + 2))
done
for src in "${CASE_SRCS[@]}"; do
  name=$(basename "$src" .clvr)
  [[ -f $OUT/$name.trust.txt ]] && golden "$name.trust.txt" "$OUT/$name.trust.txt"
  n=$((n + 1))
done
[[ $update == 1 ]] && { echo "updated $n golden reports"; exit 0; }
for name in shared_locked shared_atomic; do
  grep -q "shared state  *[0-9]* locked members, [0-9]* atomic operations" "$OUT/$name.trust.txt" \
    || { echo "$name: no 'assumed shared state' row in its trust report"; bad=1; }
done
echo "golden trust reports: $n compared"

# what the build uses (SPEC-v3 §6.1)
if grep -Eq "^assumed|^ +(laws|extern contracts|capability refinements) |^function " "$OUT/std_monoid.trust.txt"; then
  echo "std_monoid: the report lists std code the program does not use:"; cat "$OUT/std_monoid.trust.txt"; bad=1
fi
for want in "function base64Encode  (lib/std/src/base64/base64.clvr:" "function strIsUtf8  (Clever/Prelude/text.clvr:"; do
  grep -Fq "$want" "$OUT/std_base64.trust.txt" || { echo "std_base64: no '$want' in its trust report"; bad=1; }
done
if grep -Eq "^function .*\($R/std_base64.clvr:" "$OUT/std_base64.trust.txt" \
   || grep -Eq "^ +(extern contracts|capability refinements) " "$OUT/std_base64.trust.txt"; then
  echo "std_base64: std functions labelled with the program's file, or unused externs listed:"
  grep -E "^function|extern|capab" "$OUT/std_base64.trust.txt"; bad=1
fi
for law in 'Eq.reflexive<P>' 'Eq.lawful<P>' 'Size.nonneg<P>' 'helper_half' 'helper.ensures.0'; do
  grep -Fq "\"name\": \"$law\"" "$OUT/own_decls.trust.json" \
    || { echo "own_decls: law $law missing from its trust report"; bad=1; }
done
for fn in 'Show.show<P>' 'helper'; do
  grep -F -A1 "\"name\": \"$fn\"," "$OUT/own_decls.trust.json" | grep -Fq "\"file\": \"$R/own_decls.clvr\"" \
    || { echo "own_decls: no block for $fn under $R/own_decls.clvr"; bad=1; }
done
echo "reachability: std_monoid lists no std code, std_base64 names std's and the prelude's files, own_decls keeps the program's own laws and blocks"

# environment rows
want_size=$(python3 tests/trust/wasm_code_size.py "$OUT/env.wasm")
grep -q "^size  *wasm code section  *$want_size B$" "$OUT/env.txt" \
  || { echo "size row: expected $want_size B (tests/trust/wasm_code_size.py)"; grep '^size' "$OUT/env.txt" || true; bad=1; }
if command -v sha256sum >/dev/null; then h=$(sha256sum "$CLEVER" | cut -d' ' -f1)
else h=$(shasum -a 256 "$CLEVER" | cut -d' ' -f1); fi
grep -q "compiler  *sha256:$h\$" "$OUT/env.txt" \
  || { echo "compiler row: expected sha256:$h"; bad=1; }
grep -q "clang/LLVM .*sha256:[0-9a-f]\{64\}" "$OUT/env.txt" \
  || { echo "clang/LLVM row without an identity"; bad=1; }
echo "environment rows: size, compiler and clang identities checked"

echo "legalization lemmas: $(grep -c '^#check' "$OUT/lemmas.lean") names resolved"

# @budget (SPEC-v3 §6.7)
for t in c wasm; do
  c1=$(cat "$OUT/budget_small.$t.rc")
  c2=$(cat "$OUT/budget_ample.$t.rc")
  [[ $c1 == 1 ]] && grep -q "exceeds the budget of 16 B" "$OUT/budget_small.$t.log" \
    || { echo "@budget on $t: an over-budget build must fail (exit $c1)"; cat "$OUT/budget_small.$t.log"; bad=1; }
  [[ $c2 == 0 ]] || { echo "@budget on $t: a build within budget must pass (exit $c2)"; cat "$OUT/budget_ample.$t.log"; bad=1; }
done
want_size=$(python3 tests/trust/wasm_code_size.py "$OUT/budget_ample.wasm")
grep -q "^code size $want_size B (wasm code section)" "$OUT/budget_ample.wasm.log" \
  || { echo "@budget: measured wasm size differs from $want_size B"; bad=1; }
echo "budget: enforced on c and wasm"

cat "$OUT/hash.log"
exit $bad
