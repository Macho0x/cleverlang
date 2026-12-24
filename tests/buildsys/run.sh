#!/usr/bin/env bash
# The incremental build system (Clever/Pkg/Build.lean, Clever/Flow/Cache.lean,
# Backend.C.emitCSplitWith, Clever/Cli/Pkg.lean):
#
#   1. workspace: three packages (tests/buildsys/ws), `[[bin]]` and two `[[test]]`s; `clever
#      lock --accept`, `clever build` and `clever test-pkg` over the workspace;
#   2. capability budgets: a dependency declared `caps = []` that takes `Fs` fails `clever
#      build` (also with --no-lock) and `clever lock`; `caps = ["Fs"]` builds;
#   3. dependency conflicts: the same content at two paths is one package; two versions of a
#      package whose types stay private coexist (distinct symbols, each caller sees its own);
#      two versions whose type is in a public API fail with both hashes, the requesters and an
#      `[override]` snippet, and adding that snippet makes the build pass;
#   4. split units: --dev, --release and --asan builds of tests/buildsys/equiv (heap, recursion
#      with stack checks, `par for`, data) and of tests/io programs print exactly what the
#      single-unit build prints, with the same exit code, and so do the direct LLVM builds
#      (the default, --dev, --release);
#   5. cache soundness, for direct LLVM (the default; the units are LLVM modules) and for
#      --via-c: a --no-cache build and a cached build write byte-identical C units,
#      and so do the parallel and the sequential (CLEVER_FLOW_SEQUENTIAL=1) optimizer;
#      editing one private function recompiles one unit and re-optimizes only the functions
#      whose inputs changed; a no-op rebuild takes < 150 ms; the Flow cache survives a
#      line-shifting edit elsewhere with identical C.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-$PWD/.lake/build/bin/clever}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
export CLEVER_BUILD_CACHE="$T/cache"
fail=0
ok() { echo "ok   $*"; }
bad() { echo "FAIL $*"; fail=1; }

# ---- 1. workspace
cp -r tests/buildsys/ws "$T/ws"
"$C" lock --accept "$T/ws" > "$T/lock.log" 2>&1 || { bad "workspace lock"; cat "$T/lock.log"; }
"$C" build "$T/ws" > "$T/build.log" 2>&1 || { bad "workspace build"; cat "$T/build.log"; }
grep -q '^built node (dev, ' "$T/build.log" && [[ -x $T/ws/packages/node/build/node ]] \
  && [[ -f $T/ws/packages/wire/build/wire.c && -f $T/ws/packages/crypto/build/crypto.c ]] \
  || { bad "workspace: members not built"; cat "$T/build.log"; }
out=$("$T/ws/packages/node/build/node")
want=$'15833508360044788621\n7763959600974169666\n12345'
[[ "$out" == "$want" ]] || bad "workspace: node printed $out"
"$C" test-pkg "$T/ws" > "$T/test.log" 2>&1 || { bad "workspace tests"; cat "$T/test.log"; }
grep -q '^PASS unit' "$T/test.log" && grep -q '^PASS roundtrip' "$T/test.log" && grep -q '^tests: 2 passed, 0 failed' "$T/test.log" \
  || { bad "workspace: test report"; cat "$T/test.log"; }
"$C" build "$T/ws" --package node --release > "$T/rel.log" 2>&1 && grep -q '^built node (release, ' "$T/rel.log" \
  || { bad "workspace: --package node --release"; cat "$T/rel.log"; }
[[ "$("$T/ws/packages/node/build/node")" == "$want" ]] || bad "workspace: release output"
set +e; "$C" build "$T/ws" --package nope > "$T/nope.log" 2>&1; code=$?; set -e
[[ $code != 0 ]] && grep -q 'no member of the workspace' "$T/nope.log" || bad "workspace: --package of no member"
ok "workspace: 3 packages, [[bin]], 2 [[test]]s, --package, profiles"

# ---- 2. capability budgets
cp -r tests/buildsys/caps "$T/caps"
for args in "--dev" "--dev --no-lock"; do
  set +e; "$C" build "$T/caps/app" $args > "$T/caps.log" 2>&1; code=$?; set -e
  [[ $code != 0 ]] && grep -q 'capability budget: dependency `jsonish`.*caps = \[\].*uses capability `Fs` (`jsonish::sneaky` takes it)' "$T/caps.log" \
    || { bad "caps: \`caps = []\` with Fs not rejected ($args)"; cat "$T/caps.log"; }
done
set +e; "$C" lock "$T/caps/app" > "$T/caps.log" 2>&1; code=$?; set -e
[[ $code != 0 ]] && grep -q 'capability budget' "$T/caps.log" || { bad "caps: clever lock does not check budgets"; cat "$T/caps.log"; }
grep -q 'pure' "$T/caps.log" && bad "caps: the pure dependency was blamed"
sed -i.bak 's/jsonish = { path = "..\/jsonish", caps = \[\] }/jsonish = { path = "..\/jsonish", caps = ["Fs"] }/' "$T/caps/app/clever.toml"
"$C" build "$T/caps/app" --dev --no-lock > "$T/caps.log" 2>&1 || { bad "caps: caps = [\"Fs\"] does not build"; cat "$T/caps.log"; }
ok "caps: a budget violation fails build and lock; a declared capability builds"

# ---- 3. dependency conflicts
cp -r tests/buildsys/conflict "$T/conflict"
"$C" build "$T/conflict/dedupe/app" --dev --no-lock > "$T/c.log" 2>&1 || { bad "conflict/dedupe"; cat "$T/c.log"; }
[[ "$("$T/conflict/dedupe/app/build/app")" == $'21\n22' ]] || bad "conflict/dedupe output"
ok "conflict: identical content at two paths is one package"
"$C" build "$T/conflict/private/app" --dev --no-lock > "$T/c.log" 2>&1 || { bad "conflict/private"; cat "$T/c.log"; }
[[ "$("$T/conflict/private/app/build/app")" == $'11\n12' ]] || bad "conflict/private output"
"$C" lock --accept "$T/conflict/private/app" > /dev/null 2>&1 || bad "conflict/private: lock"
grep -q '^\[codec__' "$T/conflict/private/app/clever.lock" || grep -q 'codec__' "$T/conflict/private/app/clever.lock" \
  || bad "conflict/private: the isolated version is not in the lock"
ok "conflict: two private versions coexist (codec v1 -> 11, codec v2 -> 12)"
cp -r tests/buildsys/conflict/private "$T/reexp"
printf '\ndata Box(val v: U64)\n' >> "$T/reexp/codec2/codec.clvr"
printf 'package right\n\nimport codec.code\npublic import codec.{Box}\n\nfun rightVal(x: U64): U64 = code(x)\n' > "$T/reexp/right/right.clvr"
set +e; "$C" build "$T/reexp/app" --dev --no-lock > "$T/c.log" 2>&1; code=$?; set -e
[[ $code != 0 ]] && grep -q "exposes \`codec\`'s type \`Box\` in its public API (\`public import codec\`)" "$T/c.log" \
  && grep -q 'path = "../codec' "$T/c.log" || { bad "conflict: a re-exported type of an isolated version"; cat "$T/c.log"; }
ok "conflict: re-exporting an isolated version's type is a public-API clash"
set +e; "$C" build "$T/conflict/public/app" --dev --no-lock > "$T/c.log" 2>&1; code=$?; set -e
h1=$(grep -o 'sha256:[0-9a-f]\{64\} at .*shape1' "$T/c.log" | head -1)
h2=$(grep -o 'sha256:[0-9a-f]\{64\} at .*shape2' "$T/c.log" | head -1)
[[ $code != 0 && -n $h1 && -n $h2 ]] && grep -q 'required by `pa`' "$T/c.log" && grep -q 'required by `pb`' "$T/c.log" \
  && grep -q "exposes \`shape\`'s type \`Point\`" "$T/c.log" && grep -q '^\[override\]$' "$T/c.log" \
  || { bad "conflict/public: diagnostic"; cat "$T/c.log"; }
sed -n '/^\[override\]$/,$p' "$T/c.log" > "$T/override.toml"
printf '\n' >> "$T/conflict/public/app/clever.toml"
cat "$T/override.toml" >> "$T/conflict/public/app/clever.toml"
"$C" lock --accept "$T/conflict/public/app" > /dev/null 2>&1 || bad "conflict/public: lock after override"
"$C" build "$T/conflict/public/app" --dev > "$T/c.log" 2>&1 || { bad "conflict/public: build after override"; cat "$T/c.log"; }
[[ "$("$T/conflict/public/app/build/app")" == $'3\n7' ]] || bad "conflict/public: output after override"
ok "conflict: a public-API clash names both hashes and the [override] that resolves it"

# ---- 4. split units vs one unit
progs="tests/buildsys/equiv/equiv.clvr tests/io/hello.clvr tests/io/async_sim.clvr tests/stack/exe.clvr"
n=0
for f in $progs; do
  stem=$(basename "$f" .clvr)
  "$C" c "$f" --exe --via-c -o "$T/$stem.one" > /dev/null 2>&1 || { bad "split: $f single unit"; continue; }
  set +e; want=$("$T/$stem.one" < /dev/null 2>&1); wcode=$?; set -e
  for prof in --dev --release --asan; do
    "$C" c "$f" --exe --split-units $prof -o "$T/$stem$prof" > "$T/s.log" 2>&1 || { bad "split: $f $prof"; cat "$T/s.log"; continue; }
    set +e; got=$("$T/$stem$prof" < /dev/null 2>&1); gcode=$?; set -e
    [[ "$got" == "$want" && $gcode == $wcode ]] || bad "split: $f $prof printed/exit differ (exit $gcode vs $wcode)"
    n=$((n + 1))
  done
  for prof in "" --dev --release; do
    "$C" c "$f" --exe --llvm $prof -o "$T/$stem.ll$prof" > "$T/s.log" 2>&1 || { bad "split: $f --llvm $prof"; cat "$T/s.log"; continue; }
    set +e; got=$("$T/$stem.ll$prof" < /dev/null 2>&1); gcode=$?; set -e
    [[ "$got" == "$want" && $gcode == $wcode ]] || bad "split: $f --llvm $prof printed/exit differ (exit $gcode vs $wcode)"
  done
  "$C" c "$f" --exe --via-c --cache -o "$T/$stem.cache" > "$T/s.log" 2>&1 || { bad "split: $f --cache (single unit)"; cat "$T/s.log"; }
  set +e; got=$("$T/$stem.cache" < /dev/null 2>&1); gcode=$?; set -e
  [[ "$got" == "$want" && $gcode == $wcode ]] || bad "split: $f --cache differs"
done
ok "split units: $n builds (--dev, --release, --asan) agree with the single unit, ASan+UBSan clean; so does direct LLVM"

# ---- 5. cache soundness and incrementality
for B in --llvm --via-c; do
export CLEVER_BUILD_CACHE="$T/cache$B"  # (the Flow cache is shared by the backends)
rm -rf "$T"/{cold,warm,seq,eqseq,eqpar,edit,editcold,shift,shiftcold,inc,s6,c6,n6,n6b}
cp -r tests/buildsys/ws "$T/inc"
node="$T/inc/packages/node"
# by LLVM the built-in dev level runs no Flow optimizer, so it has no Flow cache: check that it
# says so and behaves, then raise the level, which brings both back for the checks below
if [[ $B == --llvm ]]; then
  "$C" build "$node" $B --no-lock > "$T/i.log" 2>&1 || bad "inc: unoptimized dev build"
  grep -q 'Flow cache' "$T/i.log" && bad "inc: the dev level ran the Flow optimizer"
  plain_out=$("$node/build/node")
  printf '\n[profile.dev]\nopt-level = "2"\n' >> "$node/clever.toml"
fi
CLEVER_BUILD_DUMP="$T/cold" "$C" build "$node" $B --no-lock --no-cache > /dev/null 2>&1 || bad "inc: cold --no-cache build"
cold_out=$("$node/build/node")
[[ $B != --llvm || "$plain_out" == "$cold_out" ]] || bad "inc: the unoptimized dev build behaves differently"
CLEVER_BUILD_DUMP="$T/warm" "$C" build "$node" $B --no-lock > "$T/i.log" 2>&1 || bad "inc: cached build"
diff -r "$T/cold" "$T/warm" > /dev/null || bad "inc: --no-cache and cached C units differ"
CLEVER_FLOW_SEQUENTIAL=1 CLEVER_BUILD_DUMP="$T/seq" "$C" build "$node" $B --no-lock --no-cache > /dev/null 2>&1 || bad "inc: sequential optimizer build"
diff -r "$T/cold" "$T/seq" > /dev/null || bad "inc: the parallel and the sequential optimizer write different C"
CLEVER_FLOW_SEQUENTIAL=1 CLEVER_BUILD_DUMP="$T/eqseq" "$C" c tests/buildsys/equiv/equiv.clvr --exe --via-c --dev --no-cache -o "$T/eqs" > /dev/null 2>&1
CLEVER_BUILD_DUMP="$T/eqpar" "$C" c tests/buildsys/equiv/equiv.clvr --exe --via-c --dev --no-cache -o "$T/eqp" > /dev/null 2>&1
diff -r "$T/eqseq" "$T/eqpar" > /dev/null || bad "inc: equiv: the parallel and the sequential optimizer write different C"
[[ "$("$node/build/node")" == "$cold_out" ]] || bad "inc: cached build behaves differently"
rm -rf "$CLEVER_BUILD_CACHE/out"
"$C" build "$node" $B --no-lock > "$T/i.log" 2>&1
grep -Eq 'units: ([0-9]+) cached, 0 compiled, Flow cache ([0-9]+)/\2 hits' "$T/i.log" || { bad "inc: a warm rebuild missed a cache"; cat "$T/i.log"; }
# one private function edited: one unit compiled, the other functions from the Flow cache
sed -i.bak 's/private fun salt(): U64 = 7u64/private fun salt(): U64 = 8u64/' "$node/node.clvr"
CLEVER_BUILD_DUMP="$T/edit" "$C" build "$node" $B --no-lock > "$T/i.log" 2>&1 || bad "inc: build after edit"
line=$(grep '^built node' "$T/i.log")
units=$(echo "$line" | sed -E 's/.*\(dev, ([0-9]+) units: ([0-9]+) cached, ([0-9]+) compiled, Flow cache ([0-9]+)\/([0-9]+) hits.*/\1 \2 \3 \4 \5/')
read -r N cached compiled hits M <<< "$units"
[[ $compiled == 1 && $cached == $((N - 1)) ]] || bad "inc: an edit of one function compiled $compiled units ($line)"
[[ $hits -ge $((M - 3)) && $hits -lt $M ]] || bad "inc: Flow cache $hits/$M after editing one function ($line)"
[[ "$("$node/build/node" | sed -n 2p)" == "7763959600974169677" ]] || bad "inc: the edit is not in the binary"
CLEVER_BUILD_DUMP="$T/editcold" "$C" build "$node" $B --no-lock --no-cache > /dev/null 2>&1
diff -r "$T/edit" "$T/editcold" > /dev/null || bad "inc: after the edit, cached and --no-cache C differ"
# an edit that shifts every line below it (positions are not in the keys; sites are rebuilt)
{ head -1 "$T/inc/packages/wire/wire.clvr"; printf '\n\n// two lines more\n'; tail -n +2 "$T/inc/packages/wire/wire.clvr"; } > "$T/w.tmp"
mv "$T/w.tmp" "$T/inc/packages/wire/wire.clvr"
CLEVER_BUILD_DUMP="$T/shift" "$C" build "$node" $B --no-lock > "$T/i.log" 2>&1 || bad "inc: build after a line shift"
CLEVER_BUILD_DUMP="$T/shiftcold" "$C" build "$node" $B --no-lock --no-cache > /dev/null 2>&1
diff -r "$T/shift" "$T/shiftcold" > /dev/null || bad "inc: after a line shift, cached and --no-cache C differ"
# no-op
"$C" build "$node" $B --no-lock > /dev/null 2>&1
t0=$(python3 -c 'import time; print(time.time())')
"$C" build "$node" $B --no-lock > "$T/i.log" 2>&1
t1=$(python3 -c 'import time; print(time.time())')
ms=$(python3 -c "print(int(($t1 - $t0) * 1000))")
grep -q 'up to date' "$T/i.log" || bad "inc: a no-op rebuild was not up to date"
[[ $ms -lt 150 ]] || bad "inc: a no-op rebuild took $ms ms"
ok "cache ($B): cached = --no-cache, one edit -> 1 unit ($cached/$N cached, Flow $hits/$M), no-op ${ms} ms"

# ---- 6. invalidation across packages: after each edit the cached build writes exactly the
#      C of a --no-cache build, and the binary prints the new results
mkdir -p "$T/s6/lib6" "$T/s6/app6"
printf '[package]\nname = "lib6"\n' > "$T/s6/lib6/clever.toml"
printf '[package]\nname = "app6"\n\n[deps]\nlib6 = { path = "../lib6" }\n\n[[bin]]\nname = "app6"\nentry = "main.clvr"\n' \
  > "$T/s6/app6/clever.toml"
cat > "$T/s6/lib6/lib.clvr" <<'EOF'
package lib6

fun scale(x: U64): U64 = x *% 3u64

fun <T> pick(a: T, b: T, first: Bool): T = if (first) { a } else { b }

fun safeDiv(x: U64, y: U64): U64 = if (y == 0u64) { 0u64 } else { x / y }
EOF
cat > "$T/s6/app6/main.clvr" <<'EOF'
package app6

import lib6.*

fun main(io: Io) {
  io.out.printU64(scale(7u64))
  io.out.printU64(pick(11u64, 22u64, false))
  io.out.printU64(safeDiv(100u64, 7u64))
}
EOF
app6="$T/s6/app6"
# check6 NAME WANT: cached build = --no-cache build (C units), and the binary prints WANT
check6() {
  local name=$1 want=$2
  rm -rf "$T/c6" "$T/n6"
  CLEVER_BUILD_DUMP="$T/c6" "$C" build "$app6" $B --no-lock > "$T/s6.log" 2>&1 || { bad "$name: cached build"; cat "$T/s6.log"; return; }
  local got
  got=$("$app6/build/app6" | tr '\n' ' ')
  CLEVER_BUILD_DUMP="$T/n6" "$C" build "$app6" $B --no-lock --no-cache > "$T/s6n.log" 2>&1 || { bad "$name: --no-cache build"; cat "$T/s6n.log"; return; }
  diff -r "$T/c6" "$T/n6" > /dev/null || bad "$name: cached and --no-cache C differ"
  [[ "$got" == "$want" ]] || bad "$name: printed '$got', want '$want'"
}
check6 "invalidation: cold" "21 22 14 "
# a second --no-cache build writes the same C (no output depends on task scheduling)
CLEVER_BUILD_DUMP="$T/n6b" "$C" build "$app6" $B --no-lock --no-cache > /dev/null 2>&1
diff -r "$T/n6" "$T/n6b" > /dev/null || bad "invalidation: two --no-cache builds wrote different C"
# a signature change in a dependency (and its call site)
sed -i.bak 's/fun scale(x: U64): U64 = x \*% 3u64/fun scale(x: U64, k: U64): U64 = x *% k/' "$T/s6/lib6/lib.clvr"
sed -i.bak 's/scale(7u64)/scale(7u64, 5u64)/' "$app6/main.clvr"
check6 "invalidation: dependency signature" "35 22 14 "
# an inferred effect change: safeDiv can now trap (division by zero), its callers with it
sed -i.bak 's/fun safeDiv(x: U64, y: U64): U64 = if (y == 0u64) { 0u64 } else { x \/ y }/fun safeDiv(x: U64, y: U64): U64 = x \/ y/' "$T/s6/lib6/lib.clvr"
check6 "invalidation: inferred effect" "35 22 14 "
# a generic of a dependency, instantiated in the root package, edited
sed -i.bak 's/= if (first) { a } else { b }/= if (first) { b } else { a }/' "$T/s6/lib6/lib.clvr"
check6 "invalidation: generic across packages" "35 11 14 "
# lines shifted above every function of the root package
{ head -1 "$app6/main.clvr"; printf '\n// three\n// more\n// lines\n'; tail -n +2 "$app6/main.clvr"; } > "$T/m6.tmp"
mv "$T/m6.tmp" "$app6/main.clvr"
check6 "invalidation: line shift" "35 11 14 "
grep -q 'scale(x: U64, k: U64)' "$T/s6/lib6/lib.clvr" && grep -q '= x / y' "$T/s6/lib6/lib.clvr" \
  || bad "invalidation: the edits were not applied"
ok "invalidation ($B): signature, effect, generic, line shift: cached = --no-cache; repeated --no-cache builds identical"
done

# ---- 7. the Flow cache keys a function on the callees it may copy, and only on a summary of
#      the others: editing a body no caller copies misses that function alone, and every cached
#      build writes exactly the modules of a --no-cache one
mkdir -p "$T/cone"
printf '[package]\nname = "cone"\n\n[[bin]]\nname = "cone"\nentry = "cone.clvr"\n' > "$T/cone/clever.toml"
cat > "$T/cone/cone.clvr" <<'EOF'
package cone

fun sum(xs: &Buf<U64>, k: U64): U64 {
  var acc = 0u64
  var i = 0u64
  while (i < xs.len) decreases (xs.len - i) { acc = acc +% (xs[i] *% k); i = i +% 1u64 }
  acc
}

private inline fun twice(x: U64): U64 = x *% 2u64

fun middle(xs: &Buf<U64>): U64 = sum(xs, 3u64) +% twice(xs.len)

fun main(io: Io) {
  var xs = Buf<U64>()
  var i = 0u64
  while (i < 10u64) decreases (10u64 - i) { xs.push(i); i = i +% 1u64 }
  io.out.printU64(middle(xs))
}
EOF
export CLEVER_BUILD_CACHE="$T/cache-cone"
# conebuild NAME WANT: the cached build's modules are the --no-cache build's; it prints WANT
conebuild() {
  rm -rf "$T/c7" "$T/n7"
  CLEVER_BUILD_DUMP="$T/c7" "$C" build "$T/cone" --release --no-lock > "$T/i.log" 2>&1 || { bad "$1: cached build"; cat "$T/i.log"; return; }
  local got
  got=$("$T/cone/build/cone")
  CLEVER_BUILD_DUMP="$T/n7" "$C" build "$T/cone" --release --no-lock --no-cache > /dev/null 2>&1 || bad "$1: --no-cache build"
  diff -r "$T/c7" "$T/n7" > /dev/null || bad "$1: cached and --no-cache modules differ"
  [[ "$got" == "$2" ]] || bad "$1: printed '$got', want '$2'"
}
# misses of the last cached build
misses() { sed -nE 's/.*Flow cache ([0-9]+)\/([0-9]+) hits.*/\1 \2/p' "$T/i.log" | awk '{print $2 - $1}'; }
conebuild "cone: cold" 155
sed -i.bak 's/(xs\[i\] \*% k)/(xs[i] *% k +% 1u64)/' "$T/cone/cone.clvr"
conebuild "cone: a body no caller copies" 165
[[ "$(misses)" == 1 ]] || bad "cone: editing an uncopied callee missed $(misses) functions"
sed -i.bak 's/x \*% 2u64/x *% 5u64/' "$T/cone/cone.clvr"
conebuild "cone: an inline callee" 195
[[ "$(misses)" -ge 2 ]] || bad "cone: editing an inline callee missed only $(misses)"
ok "cone: an edit no caller copies misses 1 function; cached = --no-cache after each edit"

# ---- freestanding: a relocatable object with no undefined symbol
mkdir -p "$T/fs"
cat > "$T/fs/clever.toml" <<'EOF'
[package]
name = "fsdemo"
[[bin]]
name = "fsdemo"
entry = "fs.clvr"
EOF
cat > "$T/fs/fs.clvr" <<'EOF'
package fsdemo

export fun mix3(a: U64, b: U64, c: U64): U64 = (a ^ b) +% (c *% 3u64)
EOF
"$C" build "$T/fs" --freestanding --no-lock > "$T/f.log" 2>&1 && [[ -f $T/fs/build/fsdemo.o ]] \
  && [[ -z "$(nm -u "$T/fs/build/fsdemo.o")" ]] || { bad "freestanding object"; cat "$T/f.log"; }
ok "freestanding: one object, 0 undefined symbols"

if [[ $fail == 0 ]]; then echo "buildsys: all passed"; else echo "buildsys: FAILED"; fi
exit $fail
