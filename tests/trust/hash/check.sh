#!/usr/bin/env bash
# Hash invariance (SPEC-v3 §6.4): reformatting, renaming locals and type parameters,
# reordering declarations and adding comments change no hash; changing one literal (or a
# `requires`) changes exactly the code hashes of that definition and of everything that
# references it; editing an `ensures` changes only that function's spec hash.
# The expected sets below are written by hand from the call graph of base.clvr.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")"
CLEVER=${CLEVER:-../../../.lake/build/bin/clever}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
# the reformatted variant is kept as fmt.clv.txt: every .clvr in the repository must be
# formatted (tests/fmt/run.sh), and this one deliberately is not
cp fmt.clv.txt "$tmp/fmt.clvr"

# Compute every variant's hash table once, in parallel.
JOBS=${CLEVER_JOBS:-$(sysctl -n hw.ncpu 2>/dev/null || nproc)}
variants=(base fmt rename reorder lit_const lit_area requires lit_rec generic spec_ensures)
printf '%s\0' "${variants[@]}" | CLEVER="$CLEVER" TMP_DIR="$tmp" xargs -0 -n 1 -P"$JOBS" bash -c '
  v=$1
  src="$v.clvr"; [[ -f $src ]] || src="$TMP_DIR/$v.clvr"
  "$CLEVER" hash "$src" > "$TMP_DIR/$v"
' _

fail=0
# changed <variant> <code|spec>: the names whose code (field 2) or spec (field 4) hash differs
changed() {
  local f=$2
  # (options before the files: BSD join, on macOS, takes no options after them)
  join -a1 -a2 <(awk -v f="$f" '{print $1, $f}' "$tmp/base" | sort) \
       <(awk -v f="$f" '{print $1, $f}' "$tmp/$1" | sort) \
    | awk 'NF != 3 || $2 != $3 {print $1}' | sort | tr '\n' ' ' | sed 's/ $//'
}
expect() {  # expect <variant> <code|spec> <names...>
  local v=$1 kind=$2; shift 2
  local field=2; [[ $kind == spec ]] && field=4
  local got; got=$(changed "$v" "$field")
  local want; want=$(printf '%s\n' "$@" | sed '/^$/d' | sort | tr '\n' ' ' | sed 's/ $//')
  if [[ "$got" == "$want" ]]; then echo "ok    $v ($kind): ${want:-nothing} changed"
  else echo "FAIL  $v ($kind): changed [$got], expected [$want]"; fail=1; fi
}
for v in fmt rename reorder; do
  expect "$v" code
  expect "$v" spec
done
expect lit_const code LIMIT clamp norm1 boxArea manhattan clamp_le
expect lit_const spec
expect lit_area code area boxArea
expect lit_area spec
expect requires code safeDiv halve
expect requires spec
# a recursive group is one unit: an edit of one member changes every member
expect lit_rec code isEven isOdd
expect lit_rec spec
# an instance is its generic plus the type arguments
expect generic code pick 'pick<U64>' pickU64
expect generic spec
expect spec_ensures code
expect spec_ensures spec safeDiv
exit $fail
