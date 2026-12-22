#!/usr/bin/env bash
# The content-hash cache of `clever c` and `clever check` (Clever/Build/Cache.lean, SPEC-v3 §6.5).
# Every cached run is compared with an uncached run of the same file and options: the same C
# (byte for byte), the same messages on standard error and the same exit code.
#
#   1. off by default: without $CLEVER_CACHE or --cache nothing is written anywhere, and
#      --no-cache reads and writes nothing with it; --cache alone uses ~/.cache/clever/units;
#   2. hit: a second run of the same source is a source hit, for `clever c` and `clever check`;
#   3. a program with a comment and its formatting changed misses the source level and hits
#      the program level (after the front end), with the C of an uncached build of the edited
#      file; so does one whose lines moved, with the front end's warnings at their new
#      positions; lines added to a program over std miss (std's lambdas are named by line);
#   4. invalidation: each edit below (a literal, a local, a field and a function renamed,
#      declarations reordered, a loop hint, `@inline(always)`, `@limits`, a precondition, a
#      file of the imported package std) and each option (--no-opt, --count-checks,
#      --caps=host, --trap=return, --opt-off, --freestanding, --require-noabort, --consensus,
#      --dit, --no-zeroize-secrets) is a miss, all in one cache, so a key that ignored what
#      changed would serve the wrong C and fail the comparison; under each option the
#      cosmetic edit of 3 hits the program level;
#   5. a build with warnings of its own (an always-failing check) is not stored; errors are not
#      stored;
#   6. examples/ and a sample of tests/cases: a cold and a warm cached build = the uncached C.
#
#   tests/buildcache/run.sh        (needs lake build)
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-$PWD/.lake/build/bin/clever}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
unset CLEVER_CACHE CLEVER_CACHE_VERBOSE
export HOME="$T/home" XDG_CACHE_HOME="" CLEVER_BUILD_CACHE="$T/build"
mkdir -p "$HOME"
CACHE="$T/cache"
fail=0
ok() { echo "ok   $*"; }
bad() { echo "FAIL $*"; fail=1; }

# run OUT CACHED? CMD FILE [OPTS..]: `clever CMD FILE` (c: -o OUT.c), its standard error in
# OUT.err (without the cache's own lines, which go to OUT.log), its exit code in OUT.code
run() {
  local out=$1 cached=$2 cmd=$3 f=$4
  shift 4
  local o=()
  [[ $cmd == c ]] && o=(-o "$out.c")
  rm -f "$out.c"
  set +e
  if [[ $cached == 1 ]]; then
    CLEVER_CACHE="$CACHE" CLEVER_CACHE_VERBOSE=1 "$C" "$cmd" "$f" ${o[@]+"${o[@]}"} "$@" > "$out.out" 2> "$out.all"
  else
    "$C" "$cmd" "$f" ${o[@]+"${o[@]}"} "$@" > "$out.out" 2> "$out.all"
  fi
  echo $? > "$out.code"
  set -e
  [[ -f "$out.c" ]] || : > "$out.c"
  grep '^clever cache: ' "$out.all" > "$out.log" || true
  grep -v '^clever cache: ' "$out.all" > "$out.err" || true
}
# same A B: the same C, standard output, standard error and exit code
same() {
  cmp -s "$1.c" "$2.c" && cmp -s "$1.out" "$2.out" && cmp -s "$1.err" "$2.err" && cmp -s "$1.code" "$2.code"
}
# expect NAME OUT WANT: the cache's line of a run is WANT
expect() {
  local got
  got=$(sed 's/^clever cache: //' "$2.log" | head -1)
  [[ "$got" == "$3" ]] || bad "$1: the cache said '$got', expected '$3'"
}
# case NAME FILE WANT [OPTS..]: an uncached and a cached `clever c` agree, the cached one says
# WANT; then a second cached run is a source hit and agrees too
case_c() {
  local name=$1 f=$2 want=$3
  shift 3
  run "$T/r" 0 c "$f" "$@"
  run "$T/a" 1 c "$f" "$@"
  same "$T/r" "$T/a" || { bad "$name: the cached build differs from the uncached one"; diff "$T/r.err" "$T/a.err" | head -5; }
  expect "$name" "$T/a" "$want"
  run "$T/b" 1 c "$f" "$@"
  same "$T/r" "$T/b" || bad "$name: the second cached build differs from the uncached one"
  if [[ "$want" == miss,\ stored || "$want" == hit* ]]; then expect "$name (again)" "$T/b" "hit (source)"; fi
}

P="$T/p"
mkdir -p "$P"
cp tests/buildcache/prog.clvr "$P/prog.clvr"

# ---- 1. off by default
run "$T/off" 0 c "$P/prog.clvr"
run "$T/offk" 0 check "$P/prog.clvr"
[[ -z "$(ls -A "$HOME")" && ! -e "$CACHE" ]] || bad "off: an uncached run wrote $(ls -A "$HOME") ${CACHE}"
[[ ! -s "$T/off.log" ]] || bad "off: an uncached run printed cache lines"
run "$T/nc" 1 c "$P/prog.clvr" --no-cache
run "$T/nck" 1 check "$P/prog.clvr" --no-cache
[[ ! -e "$CACHE" && ! -s "$T/nc.log" && ! -s "$T/nck.log" ]] || bad "off: --no-cache read or wrote the cache"
same "$T/off" "$T/nc" || bad "off: --no-cache output differs"
set +e
"$C" c "$P/prog.clvr" -o "$T/flag.c" --cache 2> /dev/null
set -e
[[ -n "$(ls -A "$HOME/.cache/clever/units" 2> /dev/null)" ]] || bad "off: --cache did not use ~/.cache/clever/units"
cmp -s "$T/flag.c" "$T/off.c" || bad "off: --cache output differs"
rm -rf "$HOME/.cache"
ok "off by default: nothing written without \$CLEVER_CACHE or --cache, nothing read or written with --no-cache"

# ---- 2. hit
case_c "first build" "$P/prog.clvr" "miss, stored"
run "$T/k0" 0 check "$P/prog.clvr"
run "$T/k1" 1 check "$P/prog.clvr"
run "$T/k2" 1 check "$P/prog.clvr"
same "$T/k0" "$T/k1" && same "$T/k0" "$T/k2" || bad "check: cached output differs"
expect "check" "$T/k1" "miss, stored"
expect "check (again)" "$T/k2" "hit (source)"
# front-end warnings are replayed (tests/checks/shadow.clvr warns, with positions)
cp tests/checks/shadow.clvr "$P/shadow.clvr"
case_c "warnings" "$P/shadow.clvr" "miss, stored"
[[ -s "$T/a.err" ]] || bad "warnings: shadow.clvr printed no warning"
run "$T/k0" 0 check "$P/shadow.clvr"
run "$T/k1" 1 check "$P/shadow.clvr"
run "$T/k2" 1 check "$P/shadow.clvr"
same "$T/k0" "$T/k2" && [[ -s "$T/k2.err" ]] || bad "check: cached warnings differ"
expect "check warnings (again)" "$T/k2" "hit (source)"
ok "hit: clever c and clever check, a second run is a source hit, byte-identical, warnings replayed"

# ---- 3. formatting, comments and moved lines: a program hit, with the new positions
# (lambdas use per-function ordinals, so shifting lines in a program over std also hits)
perl -pe 's/^\/\/ The program/\/\/ This program/; s/x \*% 2u64/x  *%  2u64  \/\/ doubled/; s/\{ a \/ b \}/{a\/b}/' "$P/prog.clvr" > "$P/cosmetic.clvr"
cmp -s "$P/prog.clvr" "$P/cosmetic.clvr" && bad "cosmetic edit: changed nothing"
case_c "cosmetic edit" "$P/cosmetic.clvr" "hit (program)"
{ printf '\n\n'; cat "$P/prog.clvr"; } > "$P/shifted.clvr"
case_c "lines added to a program over std" "$P/shifted.clvr" "hit (program)"
{ printf '\n\n// moved down\n'; cat "$P/shadow.clvr"; } > "$P/shadow2.clvr"
case_c "moved lines (warnings)" "$P/shadow2.clvr" "hit (program)"
cmp -s "$T/r.err" "$T/off.err" && bad "moved lines: the warnings did not move" || true
ok "formatting, comments, moved lines: the C from the program level, warnings at their new positions"

# ---- 4. invalidation
edit() {  # edit NAME PERL: a copy of prog.clvr edited by `perl -pe PERL` must miss
  perl -pe "$2" "$P/prog.clvr" > "$P/e_$1.clvr"
  cmp -s "$P/prog.clvr" "$P/e_$1.clvr" && { bad "$1: the edit changed nothing"; return; }
  case_c "$1" "$P/e_$1.clvr" "miss, stored"
}
edit literal 's/i \*% 3u64/i *% 5u64/'
edit local 's/acc/sum/g'
edit field 's/left/lft/g'
edit function 's/weight/heft/g'
edit unroll 's/\@unroll for/for/'
edit inline '$_ = "" if /\@inline\(always\)/'
edit limits 's/^import std\.\*$/import std.*\n\n\@limits(heap = 64 MiB)/'
edit precondition 's/requires b > 0u64/requires b > 1u64/'
{ sed -n '1,/^data Pair/p' "$P/prog.clvr" | sed '$d'; grep '^export fun ratio' "$P/prog.clvr"; echo; sed -n '/^data Pair/,$p' "$P/prog.clvr" | grep -v '^export fun ratio'; } > "$P/e_reorder.clvr"
case_c "reordered declarations" "$P/e_reorder.clvr" "miss, stored"
# each option misses, and then the cosmetic edit hits the program level under it (positions
# stay out of the key whatever the options)
nopt=0
for o in --no-opt --count-checks --caps=host --trap=return "--opt-off inline" --freestanding \
  --require-noabort --consensus; do
  # shellcheck disable=SC2086
  run "$T/r" 0 c "$P/prog.clvr" $o
  want="miss, stored"
  [[ $(cat "$T/r.code") == 0 ]] || want=""
  # shellcheck disable=SC2086
  case_c "option $o" "$P/prog.clvr" "$want" $o
  # shellcheck disable=SC2086
  [[ -n "$want" ]] && case_c "option $o, cosmetic edit" "$P/cosmetic.clvr" "hit (program)" $o
  nopt=$((nopt + 1))
done
# the secret-handling options, on a program with Secret<..> data
cp tests/cases/sec_basic.clvr "$P/sec.clvr"
case_c "secrets" "$P/sec.clvr" "miss, stored"
for o in --dit --no-zeroize-secrets; do
  case_c "option $o" "$P/sec.clvr" "miss, stored" $o
  nopt=$((nopt + 1))
done
# an imported package: a comment in std is a program hit, code in std a miss
cp -r lib/std "$T/std"
export CLEVER_STD="$T/std"
# (the same std at another path: a hit at one level or the other)
run "$T/r" 0 c "$P/prog.clvr"
run "$T/a" 1 c "$P/prog.clvr"
same "$T/r" "$T/a" || bad "std copy: the cached build differs from the uncached one"
grep -q '^clever cache: hit' "$T/a.log" || bad "std copy: $(cat "$T/a.log")"
perl -pi.bak -e 's|^// the number of groups for at least `n` items|// The number of groups for at least `n` items|' "$T/std/src/collections/hashmap.clvr"
cmp -s "$T/std/src/collections/hashmap.clvr" "$T/std/src/collections/hashmap.clvr.bak" && bad "std comment: changed nothing"
case_c "std comment" "$P/prog.clvr" "hit (program)"
sed -i.bak 's/while (14u64 \* g < n)/while (14u64 * g < n + 1u64)/' "$T/std/src/collections/hashmap.clvr"
cmp -s "$T/std/src/collections/hashmap.clvr" "$T/std/src/collections/hashmap.clvr.bak" && bad "std edit: changed nothing"
case_c "std code" "$P/prog.clvr" "miss, stored"
unset CLEVER_STD
ok "invalidation: 9 source edits, $nopt options and an edit of std each miss; every cached build = the uncached one"

# ---- 5. what is not stored
case_c "build warnings" tests/checks/always.clvr "miss, not stored (the build has warnings)"
printf 'export fun f(): U64 = nope\n' > "$P/err.clvr"
case_c "error" "$P/err.clvr" ""
run "$T/k1" 1 check "$P/err.clvr"
run "$T/k2" 1 check "$P/err.clvr"
[[ ! -s "$T/k2.log" && $(cat "$T/k2.code") != 0 ]] || bad "error: a failed check was stored"
ok "not stored: builds with warnings of their own, errors"

# ---- 6. examples and std test cases: cold and warm cached builds = the uncached build
n=0
for f in examples/*.clvr tests/cases/std_hashmap.clvr tests/cases/std_hash.clvr tests/cases/std_collections.clvr \
  tests/cases/std_json.clvr tests/cases/utf8_long.clvr; do
  [[ -f $f ]] || continue
  run "$T/r" 0 c "$f"
  run "$T/a" 1 c "$f"
  run "$T/b" 1 c "$f"
  same "$T/r" "$T/a" && same "$T/r" "$T/b" || bad "sweep: $f: cached and uncached builds differ"
  grep -q 'hit (source)' "$T/b.log" || grep -q 'not stored' "$T/a.log" || bad "sweep: $f: the warm build missed"
  n=$((n + 1))
done
ok "sweep: $n programs, cold and warm cached builds byte-identical to uncached ones"

[[ $fail == 0 ]] && echo "ALL OK" || { echo "FAILED"; exit 1; }
