#!/usr/bin/env bash
# Packages (SPEC-v3 §8): the checks that are not differential runs. The workspace program
# tests/packages/ws/app/main.clvr runs in tools/difftest.py on every target.
#
#   1. ws_ref.py: main.expect is the model's;
#   2. errors/*/main.clvr: `clever check` fails with the text of expect.err;
#   3. the lock (§8.4): lockws/app is locked and built; then each lockws/variants/KIND
#      replaces its dependency's source, and `clever build` must fail printing every line
#      of KIND/expect (an empty expect: the change touches nothing app uses, and the build
#      must pass), until `clever lock --accept`; a changed toolchain and a missing lock
#      also block the build;
#      3b. a dependency whose proofs use its own laws as lemmas (`proof by exact L`, in a law
#      and in an impl's law, and in a file of the program that is not the entry) is locked
#      and built; a lemma that no file declares is still refused;
#   4. update review (§8.6): `clever update dep --to dep2 --review` against
#      lockws/review/dep.clvr prints lockws/review/expect.out (the laws re-proven by
#      `clever prove`); `--accept` points the manifest at it and the build passes;
#   5. store and fetch (§8.3): `clever fetch` copies the dependency into the store under
#      its content hash, from a path and from a git commit, and a manifest that names it by
#      hash alone builds from the store;
#   6. hermetic builds (§8.5): the workspace in two directories, built with no network
#      (when `unshare -rn` works), an empty environment and with unrelated variables set,
#      gives byte-identical locks, C and objects;
#   7. lib/crypto as a dependency: the surface of ws/app lists the crypto definitions it
#      uses (sha256 and what it calls, with its hardware intrinsics) and nothing else;
#   8. opacity/check.sh: the Lean module system hides a body from every tactic (PK2's
#      feasibility test);
#   9. modules (SPEC-v3 §8.10): modules/mlib keeps its sources in src/ (modules as
#      directories, re-exports); modules/app uses it on every target; content hashes (a
#      flat package's as before modules), the store, and the errors of module imports;
#  10. receiver lambdas across packages: built-in extension reachability via unqualified
#      `this` calls (trailing & parenthesized `.block`), cross-file `this` field shadowing
#      vs `const`, aliased `const` imports (`as`), and hidden `private` functions vs
#      visibility errors;
#  11. coherence across packages (SPEC-v3 §3.4 rule 2): coherence/app uses impls written in
#      the trait's package, in the type's package and its own trait's impls for a foreign and
#      a built-in type, and the program's own `impl Monoid for U32` (a `std` trait for a
#      built-in type); the orphan errors, and the file a duplicate impl's first impl is in,
#      are errors/orphan_impl, orphan_dep, orphan_lang and dup_impl_pos;
#  12. consensus code in packages (SPEC-v3 §5.7, §8.2): `[build] consensus = true` and
#      `--consensus` reject floats in a package file, through `clever check`, `clever c` and
#      `clever build` (where the float is in a file that is not the entry); without either,
#      the same package checks and builds.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
fail=0

python3 tests/packages/ws_ref.py --check

n=0
for d in tests/packages/errors/*; do
  set +e
  out=$("$C" check "$d/main.clvr" 2>&1)
  code=$?
  set -e
  want=$(cat "$d/expect.err")
  if [[ $code != 1 && $code != 2 ]] || [[ "$out" != *"$want"* ]]; then
    echo "FAIL $d (exit $code)"; echo "  got:  $out"; echo "  want: $want"; fail=1
  fi
  n=$((n + 1))
done
echo "package errors: $n fixtures"

T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
L=tests/packages/lockws
fresh() { rm -rf "$T/app" "$T/dep"; cp -r "$L/app" "$L/dep" "$T/"; }
build() { "$C" build "$T/app" -o "$T/out" > "$T/build.log" 2>&1; }
fresh
"$C" lock --accept "$T/app" > /dev/null
build || { echo "FAIL lock: the locked workspace does not build"; cat "$T/build.log"; fail=1; }
n=0
for v in "$L"/variants/*; do
  kind=$(basename "$v")
  cp "$T/app/clever.lock" "$T/lock.saved"
  rm -rf "$T/dep"; cp -r "$L/dep" "$T/"; cp "$v/dep.clvr" "$T/dep/dep.clvr"
  set +e; build; code=$?; set -e
  if [[ ! -s $v/expect ]]; then
    [[ $code == 0 ]] || { echo "FAIL lock/$kind: an unused change blocks the build"; cat "$T/build.log"; fail=1; }
  else
    [[ $code == 1 ]] || { echo "FAIL lock/$kind: the build passed (exit $code)"; fail=1; }
    while IFS= read -r line; do
      grep -qxF -- "$line" "$T/build.log" || { echo "FAIL lock/$kind: missing \"$line\""; cat "$T/build.log"; fail=1; }
    done < "$v/expect"
    "$C" lock --accept "$T/app" > /dev/null
    build || { echo "FAIL lock/$kind: still blocked after --accept"; cat "$T/build.log"; fail=1; }
  fi
  # back to the base version for the next kind
  rm -rf "$T/dep"; cp -r "$L/dep" "$T/"; cp "$T/lock.saved" "$T/app/clever.lock"
  n=$((n + 1))
done
# a different compiler is a lock change
sed -i.bak -E 's/^toolchain clever sha256:[0-9a-f]+$/toolchain clever sha256:0000000000000000000000000000000000000000000000000000000000000000/' "$T/app/clever.lock"
set +e; build; code=$?; set -e
grep -q '^toolchain: clever changed from sha256:0000' "$T/build.log" && [[ $code == 1 ]] \
  || { echo "FAIL lock/toolchain: a changed compiler does not block the build"; cat "$T/build.log"; fail=1; }
rm "$T/app/clever.lock"
set +e; build; code=$?; set -e
grep -q 'no .*clever.lock: review the surface' "$T/build.log" && [[ $code == 1 ]] \
  || { echo "FAIL lock/missing: a build without a lock passes"; fail=1; }
echo "lock: $n surface changes, a toolchain change and a missing lock"

# 3b. laws as lemmas in the lock's surface: the names in the proofs are those of the
# dependency's files, not of the program (`dep::two_steps` here)
W="$T/lemma"
mkdir -p "$W/app" "$W/dep"
printf '[package]\nname = "app"\n[deps]\ndep = { path = "../dep" }\n' > "$W/app/clever.toml"
printf '[package]\nname = "dep"\n' > "$W/dep/clever.toml"
cat > "$W/dep/dep.clvr" <<'EOF'
package dep

fun mix(h: U64): U64 = h ^ (h >> 33)
fun unmix(h: U64): U64 = h ^ (h >> 33)
law mix_inv(h: U64): unmix(mix(h)) == h
  proof by bv
law mix_inv_again(h: U64): unmix(mix(h)) == h
  proof by exact mix_inv
trait Undo {
  fun there(this): This
  fun back(this): This
  law undo(a: This): back(there(a)) == a
}
impl Undo for U64 {
  fun there(this): U64 = mix(this)
  fun back(this): U64 = unmix(this)
  law undo proof by exact mix_inv
}
EOF
cat > "$W/app/more.clvr" <<'EOF'
package app

fun twice(h: U64): U64 = h +% h
law twice_even(h: U64): (twice(h) & 1u64) == 0u64
  proof by bv
law twice_even_again(h: U64): (twice(h) & 1u64) == 0u64
  proof by exact twice_even
EOF
cat > "$W/app/main.clvr" <<'EOF'
package app

import dep.{mix}

fun main(io: Io): U8 {
  val r = twice(mix(5u64))
  io.out.println("${r}")
  0u8
}
EOF
"$C" prove "$W/dep/dep.clvr" > "$W/prove.log" 2>&1 || { echo "FAIL lemma: the dependency's laws are not proven"; cat "$W/prove.log"; fail=1; }
"$C" lock --accept "$W/app" > "$W/lock.log" 2>&1 || { echo "FAIL lemma: no lock"; cat "$W/lock.log"; fail=1; }
grep -qxF '  law dep::mix_inv_again claimed law mix_inv_again(h: U64): unmix(mix(h)) == h' "$W/app/clever.lock" \
  || { echo "FAIL lemma: the law is not recorded claimed"; cat "$W/app/clever.lock"; fail=1; }
for prof in --dev --release; do
  "$C" build "$W/app" --target exe $prof -o "$W/out$prof" > "$W/build.log" 2>&1 && [[ $("$W/out$prof/app") == 10 ]] \
    || { echo "FAIL lemma: build $prof"; cat "$W/build.log"; fail=1; }
done
sed -i.bak 's/exact mix_inv$/exact mix_gone/' "$W/dep/dep.clvr"
if "$C" build "$W/app" --target exe -o "$W/out" > "$W/build.log" 2>&1 \
   || ! grep -qF 'uses `mix_gone`, which is not a law of this program' "$W/build.log"; then
  echo "FAIL lemma: a lemma that does not exist is not refused"; cat "$W/build.log"; fail=1
fi
echo "laws as lemmas: a dependency's, an impl's and another file's; an unknown one refused"

# 4. update review
Cabs=$(cd "$(dirname "$C")" && pwd)/$(basename "$C")
fresh
"$C" lock --accept "$T/app" > /dev/null
rm -rf "$T/dep2"; cp -r "$L/dep" "$T/dep2"; cp "$L/review/dep.clvr" "$T/dep2/dep.clvr"
(cd "$T" && "$Cabs" update dep --to dep2 --dir app --review) > "$T/review.out" 2>&1 || true
diff -u "$L/review/expect.out" "$T/review.out" || { echo "FAIL review: output differs"; fail=1; }
(cd "$T" && "$Cabs" update dep --to dep2 --dir app --accept) > /dev/null
grep -q '^dep = { path = "../dep2", hash = "sha256:[0-9a-f]\{64\}" }$' "$T/app/clever.toml" \
  || { echo "FAIL review: --accept did not point the manifest at dep2"; fail=1; }
build || { echo "FAIL review: the accepted update does not build"; cat "$T/build.log"; fail=1; }
echo "update review: golden output, --accept"
# a false law with a proof clause (`scale(0) == 1`, `proof by lean: decide`): the lock records
# it `claimed`, never `proven` (it does not run the prover), and `update --review --accept`
# re-proves it and refuses the update
fresh
"$C" lock --accept "$T/app" > /dev/null
rm -rf "$T/dep3"; cp -r "$L/dep" "$T/dep3"
sed -i.bak 's/law scale_zero: scale(0u64) == 0u64/law scale_zero: scale(0u64) == 1u64/' "$T/dep3/dep.clvr"
grep -q 'law scale_zero: scale(0u64) == 1u64' "$T/dep3/dep.clvr" || { echo "FAIL false law: fixture edit"; fail=1; }
cp "$T/dep3/dep.clvr" "$T/dep/dep.clvr"
"$C" lock --accept "$T/app" > /dev/null
if grep -q ' proven ' "$T/app/clever.lock"; then echo "FAIL false law: the lock records a law proven"; grep ' proven ' "$T/app/clever.lock"; fail=1; fi
grep -qxF '  law dep::scale_zero claimed law scale_zero: scale(0u64) == 1u64' "$T/app/clever.lock" \
  || { echo "FAIL false law: not recorded claimed"; grep scale_zero "$T/app/clever.lock"; fail=1; }
build || { echo "FAIL false law: the locked build fails"; cat "$T/build.log"; fail=1; }
fresh
"$C" lock --accept "$T/app" > /dev/null
set +e; (cd "$T" && "$Cabs" update dep --to dep3 --dir app --review --accept) > "$T/false.out" 2>&1; code=$?; set -e
[[ $code != 0 ]] && grep -q 'FAILED\|failed' "$T/false.out" && grep -q 'not accepted' "$T/false.out" \
  || { echo "FAIL false law: update --review --accept took a false law (exit $code)"; cat "$T/false.out"; fail=1; }
grep -q '^dep = { path = "../dep" }' "$T/app/clever.toml" || { echo "FAIL false law: the manifest moved"; fail=1; }
echo "false law: recorded claimed, refused by update --review"

# 5. store and fetch
export CLEVER_CACHE="$T/cache"
fresh
"$C" fetch "$T/app" > "$T/fetch.log"
h=$(sed -n 's/^fetched dep \(sha256:[0-9a-f]*\)$/\1/p' "$T/fetch.log")
[[ -f "$T/cache/store/sha256-${h#sha256:}/dep.clvr" ]] || { echo "FAIL fetch: dep is not in the store"; fail=1; }
mkdir -p "$T/byhash"; cp "$L/app/main.clvr" "$T/byhash/"
printf '[package]\nname = "app"\n[deps]\ndep = { hash = "%s" }\n' "$h" > "$T/byhash/clever.toml"
"$C" lock --accept "$T/byhash" > /dev/null && "$C" build "$T/byhash" -o "$T/byhash/out" > /dev/null \
  || { echo "FAIL fetch: a dependency named by hash does not build from the store"; fail=1; }
cmp -s "$T/app/clever.lock" "$T/byhash/clever.lock" 2>/dev/null || "$C" lock --accept "$T/app" > /dev/null
cmp -s "$T/app/clever.lock" "$T/byhash/clever.lock" || { echo "FAIL fetch: the store copy has another surface"; fail=1; }
if command -v git > /dev/null; then
  rm -rf "$T/cache" "$T/gitdep"; cp -r "$L/dep" "$T/gitdep"
  git -C "$T/gitdep" init -q && git -C "$T/gitdep" add -A \
    && git -C "$T/gitdep" -c user.name=t -c user.email=t@t commit -qm dep
  rev=$(git -C "$T/gitdep" rev-parse HEAD)
  mkdir -p "$T/bygit"; cp "$L/app/main.clvr" "$T/bygit/"
  printf '[package]\nname = "app"\n[deps]\ndep = { git = "%s", rev = "%s", hash = "%s" }\n' "file://$T/gitdep" "$rev" "$h" > "$T/bygit/clever.toml"
  "$C" fetch "$T/bygit" > /dev/null && "$C" lock --accept "$T/bygit" > /dev/null \
    && "$C" build "$T/bygit" -o "$T/bygit/out" > /dev/null \
    || { echo "FAIL fetch: a git dependency pinned by hash does not fetch and build"; fail=1; }
  echo "fetch: path and git sources, a dependency named by its hash"
else
  echo "fetch: path source, a dependency named by its hash (git not installed: git source skipped)"
fi
unset CLEVER_CACHE

# 6. hermetic builds
H="$T/herm"
mkdir -p "$H/a" "$H/b/x/y" "$H/home"
cp -r "$L/app" "$L/dep" "$H/a/"; cp -r "$L/app" "$L/dep" "$H/b/x/y/"
NET=()
if unshare -rn true 2> /dev/null; then NET=(unshare -rn); fi
env -i PATH="$PATH" HOME="$H/home" ${NET[@]+"${NET[@]}"} "$Cabs" lock --accept "$H/a/app" > /dev/null
env -i PATH="$PATH" HOME="$H/home" ${NET[@]+"${NET[@]}"} "$Cabs" build "$H/a/app" -o "$H/a/out" > /dev/null
env -i PATH="$PATH" HOME="$H/home" LANG=C TZ=Pacific/Kiritimati SOURCE_DATE_EPOCH=1 CLEVER_UNRELATED=1 \
  ${NET[@]+"${NET[@]}"} "$Cabs" lock --accept "$H/b/x/y/app" > /dev/null
env -i PATH="$PATH" HOME="$H/home" LANG=C TZ=Pacific/Kiritimati SOURCE_DATE_EPOCH=1 CLEVER_UNRELATED=1 \
  ${NET[@]+"${NET[@]}"} "$Cabs" build "$H/b/x/y/app" -o "$H/b/x/y/out" > /dev/null
cmp "$H/a/app/clever.lock" "$H/b/x/y/app/clever.lock" || { echo "FAIL hermetic: locks differ"; fail=1; }
for f in "$H"/a/out/*; do
  cmp "$f" "$H/b/x/y/out/$(basename "$f")" || { echo "FAIL hermetic: $(basename "$f") differs"; fail=1; }
done
echo "hermetic: $(ls "$H/a/out" | wc -l | tr -d ' ') outputs byte-identical across directories and environments${NET[@]+ (no network)}"

# 7. lib/crypto's surface as seen by ws/app
set +e; "$C" lock tests/packages/ws/app > "$T/ws.lock" 2> /dev/null; set -e
for want in '^dep crypto$' '^  def crypto::sha256 fun ' '^  def crypto::sha256CompressHw fun ' \
            '^  intrinsic sha256Rounds4$' '^dep geom$' '^dep util.num$' '^  def util/num::Times3.apply fun '; do
  grep -q "$want" "$T/ws.lock" || { echo "FAIL crypto surface: no line $want"; fail=1; }
done
for absent in 'crypto::sha512' 'crypto::x25519' 'crypto::blake2b' 'util/num::area '; do
  if grep -q "$absent" "$T/ws.lock"; then echo "FAIL crypto surface: unused $absent is listed"; fail=1; fi
done
echo "crypto surface: $(grep -c '^  def crypto::' "$T/ws.lock") crypto definitions used by ws/app"

# 8. opacity
tests/packages/opacity/check.sh || fail=1

# 9. modules (SPEC-v3 §8.10): a package with its sources in src/, modules as directories
M=tests/packages/modules
mods=0
expect_run() { # file fn arg want
  for tgt in "" "--target c" "--target wasm"; do
    got=$({ "$C" run "$1" "$2" "$3" $tgt 2>&1 || true; } | tail -1)
    [[ "$got" == "$4" ]] || { echo "FAIL modules: $2($3) ${tgt:-interp} gave $got, want $4"; fail=1; }
  done
  mods=$((mods + 1))
}
expect_run "$M/app/main.clvr" run 3 1078
expect_run "$M/app/arch.clvr" archive 5 19
# content hashes: a flat package's is what it was before modules; one with src/ covers its tree
hash_of() { # dir name
  rm -rf "$T/hc"; mkdir -p "$T/hc/store" "$T/ha"
  cp -R "$1" "$T/hc/store/sha256-$(printf '1%.0s' $(seq 64))"
  printf 'package ha\nfun f(): U64 = 1u64\n' > "$T/ha/main.clvr"
  printf '[package]\nname = "ha"\n[deps]\n%s = { hash = "sha256:%s" }\n' "$2" "$(printf '1%.0s' $(seq 64))" > "$T/ha/clever.toml"
  (cd "$T/ha" && { CLEVER_CACHE="$T/hc" "$OLDPWD/$C" lock . 2>&1 || true; } | sed -n 's/.*has content hash \(sha256:[0-9a-f]*\).*/\1/p')
}
for pair in "tests/packages/ws/geom geom sha256:8b34c466221477bf6040578a6c2460a14f969a1acf6e7da9eed8ab54a75c30bb" \
            "$M/mlib mlib sha256:d4071ea865f6dafb5abe97e2d1f63374722045cad08064bc10ccbbcdb677fa51"; do
  set -- $pair
  got=$(hash_of "$1" "$2")
  [[ "$got" == "$3" ]] || { echo "FAIL modules: content hash of $1 is $got, want $3"; fail=1; }
done
# the store keeps the tree, and a package named by hash builds from it
export CLEVER_CACHE="$T/mcache"
rm -rf "$T/mods"; mkdir -p "$T/mods"; cp -r "$M/mlib" "$M/app" "$T/mods/"
"$C" fetch "$T/mods/app" > "$T/mfetch.log"
mh=$(sed -n 's/^fetched mlib \(sha256:[0-9a-f]*\)$/\1/p' "$T/mfetch.log")
[[ -f "$T/mcache/store/sha256-${mh#sha256:}/src/archive/deep/d.clvr" ]] || { echo "FAIL modules: the store copy lacks src/archive/deep/d.clvr"; fail=1; }
printf '[package]\nname = "app"\n[deps]\nmlib = { hash = "%s" }\n' "$mh" > "$T/mods/app/clever.toml"
"$C" lock --accept "$T/mods/app" > /dev/null && "$C" build "$T/mods/app" -o "$T/mods/out" > /dev/null \
  || { echo "FAIL modules: a package with modules named by hash does not build from the store"; fail=1; }
grep -q '  def mlib::fetch ' "$T/mods/app/clever.lock" || { echo "FAIL modules: the lock does not name mlib::fetch (fetch's public path)"; fail=1; }
grep -q '  def mlib::/net::connect ' "$T/mods/app/clever.lock" || { echo "FAIL modules: the lock does not name mlib::/net::connect"; fail=1; }
unset CLEVER_CACHE
rm -rf "$T/mlibb"; cp -r "$M/mlib" "$T/mlibb"
"$C" lock --accept "$T/mlibb" > /dev/null && "$C" build "$T/mlibb" -o "$T/mlib-out" > /dev/null \
  || { echo "FAIL modules: mlib does not build as a package"; fail=1; }
# errors: each edit to a copy of the fixture, and the message it must give
merr() { # file (in the copy) old new message
  rm -rf "$T/me"; mkdir -p "$T/me"; cp -r "$M/mlib" "$M/app" "$T/me/"
  python3 -c 'import sys; p,o,n=sys.argv[1:4]; s=open(p).read(); assert o in s, o; open(p,"w").write(s.replace(o,n,1))' "$T/me/$1" "$2" "$3"
  set +e; out=$("$C" check "$T/me/app/main.clvr" 2>&1); code=$?; set -e
  if [[ $code == 0 || "$out" != *"$4"* ]]; then echo "FAIL modules: $4"; echo "  got: $out"; fail=1; fi
  mods=$((mods + 1))
}
merr app/main.clvr 'import mlib.net.{connect}' 'import mlib.net.{netSecret}' '`netSecret` is internal to package `mlib`'
merr app/main.clvr 'import mlib.net.{connect}' 'import mlib.nope.{connect}' 'package `mlib` has no module `nope`'
merr mlib/src/lib.clvr 'import mlib.net.{connect}' '' '`connect` is declared in module `mlib.net`: import it'
merr mlib/src/net/conn.clvr 'data Conn' $'import mlib.net.{scale}\ndata Conn' 'is this file'"'"'s own module'
merr mlib/src/lib.clvr 'public import mlib.net.{fetch, Conn}' 'public import mlib.net.{fetch, Conn, netSecret}' 'only public declarations are re-exported'
merr mlib/src/net/util.clvr 'fun scale' $'fun connect(p: U64): U64 = p\nfun scale' 'a public or internal name is declared once per module'
mkdir -p "$T/me/mlib/src/Bad"; cp "$M/mlib/src/net/util.clvr" "$T/me/mlib/src/Bad/x.clvr"
set +e; out=$("$C" check "$T/me/app/main.clvr" 2>&1); set -e
[[ "$out" == *"is not a module name"* ]] || { echo "FAIL modules: src/Bad/x.clvr is accepted ($out)"; fail=1; }
# `@unroll` in two files of one package: each file's hints apply to its own loops
U="$T/unroll"; mkdir -p "$U/src"
printf '[package]\nname = "unroll"\n' > "$U/clever.toml"
body='(x: U64): U64 {\n  var s = x\n  @unroll for (r in 0u64 until 40u64) { s = (s *%% 3u64) ^ (s >> 7) ^ r }\n  s\n}\n'
printf "package unroll\nexport fun one$body" > "$U/src/a.clvr"
printf "package unroll\n\n\ninline fun two$body\nexport fun both(x: U64): U64 = one(two(x))\n" > "$U/src/b.clvr"
printf "package unroll\nexport fun three${body/@unroll/@rolled}" > "$U/src/c.clvr"
want=$(python3 -c '
def f(s):
    for r in range(40): s = (s * 3 % 2**64) ^ (s >> 7) ^ r
    return s
print(f(f(5)))')
for tgt in "" "--target c" "--target wasm"; do
  got=$({ "$C" run "$U/src/b.clvr" both 5 $tgt 2>&1 || true; } | tail -1)
  [[ "$got" == "$want" ]] || { echo "FAIL @unroll in two files (${tgt:-interp}): $got, want $want"; fail=1; }
done
"$C" c "$U/src/b.clvr" -o "$U/b.c" > "$U/log" 2>&1 || { echo "FAIL @unroll in another file: no C"; cat "$U/log"; fail=1; }
nloops() { cat "$@" | grep -c '; /\* loop ' || true; }
[[ "$(nloops "$U/b.c")" == 0 ]] || { echo "FAIL @unroll in another file: the loop of a.clvr is not unrolled"; fail=1; }
"$C" lock --accept "$U" > /dev/null 2>&1 || true
"$C" build "$U" --target c -o "$U/out" > "$U/log" 2>&1 || { echo "FAIL @unroll in two files: no build"; cat "$U/log"; fail=1; }
loops=$(nloops "$U"/out/*.c)
[[ "$loops" == 1 ]] || { echo "FAIL @unroll in two files: $loops loops in the C, want the @rolled one"; fail=1; }
mods=$((mods + 1))
# re-exports, budgets and layouts (each on a fresh copy of the fixture)
mfresh() { rm -rf "$T/mw"; mkdir -p "$T/mw"; cp -r "$M/mlib" "$M/app" "$T/mw/"; }
msub() { python3 -c 'import sys; p,o,n=sys.argv[1:4]; s=open(p).read(); assert o in s, o; open(p,"w").write(s.replace(o,n,1))' "$@"; }
mwant() { # what output want
  if [[ "$2" != *"$3"* ]]; then echo "FAIL modules ($1): want $3"; echo "  got: $2"; fail=1; fi
  mods=$((mods + 1))
}
mfresh; mkdir -p "$T/mw/mlib/src/zed"; printf 'package mlib\n\nfun depth(): U64 = 99u64\n' > "$T/mw/mlib/src/zed/z.clvr"
msub "$T/mw/mlib/src/lib.clvr" 'public import mlib.archive.*' $'public import mlib.archive.*\npublic import mlib.zed.*\npublic import mlib.archive.deep.*'
printf 'package app\nimport mlib.{depth}\nexport fun g(): U64 = depth()\n' > "$T/mw/app/g.clvr"
mwant "two wildcard re-exports" "$("$C" check "$T/mw/app/g.clvr" 2>&1 || true)" 'is re-exported by `mlib` from `mlib.zed` and `mlib.archive.deep`'
msub "$T/mw/mlib/src/lib.clvr" 'public import mlib.zed.*' $'public import mlib.zed.*\npublic import mlib.zed.{depth}'
got=$({ "$C" run "$T/mw/app/g.clvr" g 2>&1 || true; } | tail -1)
[[ "$got" == 99 ]] || { echo "FAIL modules: a re-export by name does not win over wildcards ($got)"; fail=1; }
mfresh; mkdir -p "$T/mw/capdep"; printf '[package]\nname = "capdep"\n' > "$T/mw/capdep/clever.toml"
printf 'package capdep\n\nfun say(out: &mut Out, x: U64): U64 = x\n' > "$T/mw/capdep/main.clvr"
printf '[deps]\ncapdep = { path = "../capdep" }\n' >> "$T/mw/mlib/clever.toml"
msub "$T/mw/mlib/src/lib.clvr" 'public import mlib.archive.*' $'public import mlib.archive.*\npublic import capdep.{say}'
printf '[package]\nname = "app"\n[deps]\nmlib = { path = "../mlib", caps = [] }\n' > "$T/mw/app/clever.toml"
printf 'package app\nimport mlib.{say}\nfun main(io: Io) { val n = say(io.out, 1u64) }\n' > "$T/mw/app/main.clvr"; rm -f "$T/mw/app/arch.clvr"
mwant "a budget covers what a dependency re-exports" "$(cd "$T/mw/app" && "$OLDPWD/$C" lock . 2>&1 || true)" '(it re-exports `capdep::say` of `capdep`)'
mfresh; printf 'package mlib\nfun stray(): U64 = 1u64\n' > "$T/mw/mlib/notes.clvr"
mwant "sources beside clever.toml and in src/" "$("$C" check "$T/mw/app/main.clvr" 2>&1 || true)" 'the package has source files both beside clever.toml (notes.clvr) and below src/'
mfresh; printf '\nexport fun api(): U64 = 1u64\n' >> "$T/mw/mlib/src/net/conn.clvr"; printf '\nexport fun api(): U64 = 2u64\n' >> "$T/mw/mlib/src/archive/util.clvr"
mwant "one export name per package" "$(cd "$T/mw/mlib" && { "$OLDPWD/$C" lock --accept . > /dev/null 2>&1 || true; "$OLDPWD/$C" build . -o "$T/mw/o" 2>&1 || true; })" 'an exported name is a symbol of the program, one per package'
mfresh; msub "$T/mw/app/main.clvr" 'import mlib.net.{connect}' 'import mlib.{net}'
mwant "a module named as a declaration" "$("$C" check "$T/mw/app/main.clvr" 2>&1 || true)" '`net` is a module of package `mlib`, not a declaration'
mfresh; mkdir -p "$T/mw/mlib/tests"; printf 'package mlib\nimport mlib.net.{fetch}\nexport fun t(): U64 = fetch(1u64) + version()\n' > "$T/mw/mlib/tests/t.clvr"
got=$({ "$C" run "$T/mw/mlib/tests/t.clvr" t 2>&1 || true; } | tail -1)
[[ "$got" == 13 ]] || { echo "FAIL modules: an entry outside src/ does not see the package ($got)"; fail=1; }
mfresh; mkdir -p "$T/mw/mlib/src/zed"; printf 'package mlib\n\nfun depth(): U64 = 99u64\n' > "$T/mw/mlib/src/zed/z.clvr"
printf 'package mlib\n\npublic import mlib.zed.{depth}\n' > "$T/mw/mlib/src/more.clvr"
msub "$T/mw/mlib/src/lib.clvr" 'public import mlib.archive.*' $'public import mlib.archive.*\npublic import mlib.archive.deep.{depth}'
printf 'package app\nimport mlib.{depth}\nexport fun g(): U64 = depth()\n' > "$T/mw/app/g.clvr"
mwant "a name re-exported by name in two files" "$("$C" check "$T/mw/app/g.clvr" 2>&1 || true)" 'by name from both'
mfresh; printf '\nexport fun parse(x: U64): U64 = x\n' >> "$T/mw/mlib/src/net/conn.clvr"
mwant "a module's export with a root-module name" "$(cd "$T/mw/mlib" && { "$OLDPWD/$C" lock --accept . > /dev/null 2>&1 || true; "$OLDPWD/$C" build . -o "$T/mw/o" 2>&1 || true; })" 'has the name of `parse` in the root module'
mfresh; ln -s "$PWD/$M/mlib/src/net/util.clvr" "$T/mw/mlib/src/archive/link.clvr"
mwant "a source file that is a link" "$("$C" check "$T/mw/app/main.clvr" 2>&1 || true)" 'is a symbolic link'
mfresh; mkdir -p "$T/mw/mlib/src/Up"; printf 'package mlib\n' > "$T/mw/mlib/src/Up/x.clvr"
mwant "an upper-case directory" "$("$C" check "$T/mw/app/main.clvr" 2>&1 || true)" 'Up is not a module name'
# declassify inventory: two modules' util.clvr are two files
mfresh; printf '\nfun peek(s: Secret<U64>): U64 = declassify(s)\n' >> "$T/mw/mlib/src/net/util.clvr"; printf '\nfun peek2(s: Secret<U64>): U64 = declassify(s) + 1u64\n' >> "$T/mw/mlib/src/archive/util.clvr"
(cd "$T/mw/mlib" && "$OLDPWD/$C" gate src/lib.clvr --write-declassify > "$T/mw/gate.log" 2>&1 || true)
inv=$(cat "$T/mw/mlib/tests/declassify.expect" 2>/dev/null || true)
mwant "declassify rows of net/util.clvr" "$inv" 'net/util.clvr peek'
mwant "declassify rows of archive/util.clvr" "$inv" 'archive/util.clvr peek2'
# `self.` and `as`: a module of the package's own by `self`, two `parse`s renamed, a re-export renamed
mfresh; msub "$T/mw/mlib/src/lib.clvr" 'import mlib.net.{connect}' 'import self.net.{connect}'
msub "$T/mw/mlib/src/lib.clvr" 'public import mlib.archive.*' $'public import mlib.archive.*\npublic import mlib.archive.deep.{depth as deepDepth}'
printf 'package app\nimport mlib.archive.{parse as aparse}\nimport mlib.{parse as rparse, deepDepth}\nexport fun g(): U64 = aparse(1u64) + rparse(1u64) + deepDepth()\n' > "$T/mw/app/g.clvr"
for tgt in "" "--target c" "--target wasm"; do
  got=$({ "$C" run "$T/mw/app/g.clvr" g $tgt 2>&1 || true; } | tail -1)
  mwant "self and as (${tgt:-interp})" "$got" 1014
done
got=$({ "$C" run "$T/mw/app/main.clvr" run 3 2>&1 || true; } | tail -1); mwant "self import" "$got" 1078
cp "$T/mw/app/g.clvr" "$T/mw/g.orig"; cp "$T/mw/mlib/src/lib.clvr" "$T/mw/lib.orig"
"$C" fmt "$T/mw/app/g.clvr" "$T/mw/mlib/src/lib.clvr" > /dev/null 2>&1 || true
cmp -s "$T/mw/app/g.clvr" "$T/mw/g.orig" && cmp -s "$T/mw/mlib/src/lib.clvr" "$T/mw/lib.orig" || { echo "FAIL modules: clever fmt changes public import / as / self"; fail=1; }
printf 'package app\nimport mlib.archive.{parse}\nimport mlib.{parse}\nexport fun g(): U64 = parse(1u64)\n' > "$T/mw/app/g.clvr"
mwant "two imports of one name" "$("$C" check "$T/mw/app/g.clvr" 2>&1 || true)" 'rename one (`import mlib.{parse as ..}`)'
mfresh; printf '[package]\nname = "self"\n' > "$T/mw/mlib/clever.toml"
mwant "package self" "$("$C" check "$T/mw/app/main.clvr" 2>&1 || true)" '`self` is reserved'
# a budget covers the methods of a type and the instances of a generic it re-exports
mfresh; mkdir -p "$T/mw/capdep"; printf '[package]\nname = "capdep"\n' > "$T/mw/capdep/clever.toml"
printf 'package capdep\n\ndata Link(val p: U64)\nfun Link.send(&this, out: &mut Out, x: U64): U64 = x + this.p\nfun <T> pick(x: T, out: &mut Out): T = x\nfun mk(p: U64): Link = Link(p)\n' > "$T/mw/capdep/main.clvr"
printf '[deps]\ncapdep = { path = "../capdep" }\n' >> "$T/mw/mlib/clever.toml"
msub "$T/mw/mlib/src/lib.clvr" 'public import mlib.archive.*' $'public import mlib.archive.*\npublic import capdep.{mk, Link, pick}'
printf '[package]\nname = "app"\n[deps]\nmlib = { path = "../mlib", caps = [] }\n' > "$T/mw/app/clever.toml"
printf 'package app\nimport mlib.{mk, pick}\nfun main(io: Io) {\n  val c = mk(1u64)\n  val a = c.send(io.out, 2u64)\n  val b = pick(3u64, io.out)\n}\n' > "$T/mw/app/main.clvr"; rm -f "$T/mw/app/arch.clvr"
out=$(cd "$T/mw/app" && "$OLDPWD/$C" lock . 2>&1 || true)
mwant "a budget covers a re-exported type's methods" "$out" '(`capdep::Link$send` comes with `capdep::Link`, which it re-exports from `capdep`)'
mwant "a budget covers a re-exported generic's instances" "$out" '(`capdep::pick<U64>` comes with `capdep::pick`, which it re-exports from `capdep`)'
msub "$T/mw/mlib/src/lib.clvr" 'public import capdep.{mk, Link, pick}' 'public import capdep.{mk}'
printf 'package app\nimport mlib.{mk}\nfun main(io: Io) {\n  val c = mk(1u64)\n  val a = c.send(io.out, 2u64)\n}\n' > "$T/mw/app/main.clvr"
mwant "a budget covers methods of a type a re-exported function returns" "$(cd "$T/mw/app" && "$OLDPWD/$C" lock . 2>&1 || true)" '(a method of a type of `capdep`, which it re-exports from)'
# in-source tests across modules: `clever test DIR` runs each file's tests (a private name of
# its file and an internal one of the package in reach); `clever prove DIR` proves each
# module's laws, and `clever test` then skips them; tests are in no lock and no build
mfresh
printf '\ntest "scale uses the private parse" {\n  checkEq(parse(3u64), 3u64)\n  checkEq(scale(2u64), 20u64)\n}\n\nlaw selfEq(p: U64): p == p\n  proof by simp\n' >> "$T/mw/mlib/src/net/util.clvr"
printf '\ntest "internal names of the package" {\n  checkEq(netSecret(), 7u64)\n  checkEq(parse(1u64), 12u64)\n}\n' >> "$T/mw/mlib/src/archive/util.clvr"
out=$(cd "$T/mw/mlib" && "$OLDPWD/$C" test . 2>&1 || true)
mwant "clever test DIR: a module's test" "$out" 'ok test "scale uses the private parse"'
mwant "clever test DIR: a failing test in another module" "$out" './src/archive/util.clvr:11:3: checkEq failed'
mwant "clever test DIR: got/want" "$out" '  got  11'
mwant "clever test DIR: a module's law" "$out" 'ok law selfEq'
if command -v lean > /dev/null; then
  pout=$(cd "$T/mw/mlib" && "$OLDPWD/$C" prove . 2>&1 || true)
  mwant "clever prove DIR proves a module's law" "$pout" 'selfEq'
  out=$(cd "$T/mw/mlib" && "$OLDPWD/$C" test . 2>&1 || true)
  mwant "clever test skips a proven law" "$out" 'proven law selfEq (skipped; --all runs it)'
fi
(cd "$T/mw/mlib" && "$OLDPWD/$C" lock --accept . > /dev/null 2>&1 && "$OLDPWD/$C" build . -o "$T/mw/o" > /dev/null 2>&1) || { echo "FAIL modules: a package with tests does not build"; fail=1; }
grep -q 'test' "$T/mw/mlib/clever.lock" && { echo "FAIL modules: a test is in the lock"; fail=1; }
# the lock names a module's public declaration by its public path: moving `fetch` to module
# net.v2 behind the same re-export changes no lock; moving a declaration that is not re-exported
# is reported as moved (the same code, spec and signature)
mfresh; (cd "$T/mw/app" && "$OLDPWD/$C" lock --accept . > /dev/null)
msub "$T/mw/mlib/src/net/conn.clvr" $'fun fetch(p: U64): U64 = connect(p).port + 1u64\n' ''
mkdir -p "$T/mw/mlib/src/net/v2"
printf 'package mlib\n\nimport mlib.net.{connect}\n\nfun fetch(p: U64): U64 = connect(p).port + 1u64\n' > "$T/mw/mlib/src/net/v2/f.clvr"
msub "$T/mw/mlib/src/lib.clvr" 'public import mlib.net.{fetch, Conn}' $'public import mlib.net.{Conn}\npublic import mlib.net.v2.{fetch}'
out=$(cd "$T/mw/app" && "$OLDPWD/$C" build . -o "$T/mw/o" 2>&1 || true)
mwant "a public declaration moved behind its re-export: the same lock" "$out" 'built app'
msub "$T/mw/mlib/src/net/conn.clvr" 'package mlib' $'package mlib\n\nimport mlib.net.v2.{scale}'
msub "$T/mw/mlib/src/net/util.clvr" $'fun scale(p: U64): U64 = parse(p) * 10u64\n' ''
printf 'package mlib\n\nimport mlib.net.util2.{parse}\n\nfun scale(p: U64): U64 = parse(p) * 10u64\n' > "$T/mw/mlib/src/net/v2/s.clvr"
mkdir -p "$T/mw/mlib/src/net/util2"; printf 'package mlib\n\nfun parse(x: U64): U64 = x\n' > "$T/mw/mlib/src/net/util2/p.clvr"
out=$(cd "$T/mw/app" && "$OLDPWD/$C" build . -o "$T/mw/o" 2>&1 || true)
mwant "a declaration moved between modules" "$out" 'definition mlib::/net::scale moved to mlib::/net/v2::scale (the same code, spec and signature)'
echo "modules: $mods runs and errors, content hashes, the store, re-exports, budgets, layouts, a package build"

# 10. receiver lambdas across packages and multi-file modules
R="$T/recv"
mkdir -p "$R/ext" "$R/app"
cat > "$R/ext/clever.toml" <<'EOF'
[package]
name = "ext"
EOF
cat > "$R/ext/types.clvr" <<'EOF'
package ext

const scale: U32 = 100u32
const otherConst: U32 = 77u32
const it: U32 = 42u32

fun U32.triple(this): U32 = this * 3u32
fun U32.quad(this): U32 = this * 4u32
fun String.tag(&this): String = "[${this}]"
fun <T> Buf<T>.countPlus(&this, n: U64): U64 = this.len + n

fun withU32(x: U32, body: U32.() -> U32): U32 = body(x)
fun withU32Arg(x: U32, y: U32, body: U32.(U32) -> U32): U32 = body(x, y)
fun runThunk(body: () -> U32): U32 = body()
fun withStr(s: &String, body: (&String).() -> String): String = body(s)
fun <T> withBuf(b: &mut Buf<T>, body: (&mut Buf<T>).() -> U64): U64 = body(b)
fun applyU32(x: U32, body: (U32) -> U32): U32 = body(x)

data Panel(val score: U32, val scale: U32)

fun buildPanel(p: &mut Panel, body: (&mut Panel).() -> Unit) {
  body(p)
}
EOF
cat > "$R/ext/panel_impl.clvr" <<'EOF'
package ext

impl Panel {
  fun add(&mut this, n: U32) {
    this = Panel(score + n, scale)
  }

  fun addTriple(&mut this, n: U32) {
    add(withU32(n) { triple() })
  }

  fun total(&this): U32 = score * scale
}
EOF
cat > "$R/ext/hidden.clvr" <<'EOF'
package ext

private fun triple(x: U32): U32 = 999u32
private fun add(x: U32): U32 = 999u32
private fun get(x: U32): U32 = 999u32
private fun secretOnly(x: U32): U32 = 999u32
EOF

cat > "$R/app/clever.toml" <<'EOF'
[package]
name = "app"
[deps]
ext = { path = "../ext" }
EOF
cat > "$R/app/hidden.clvr" <<'EOF'
package app

private fun triple(x: U32): U32 = 888u32
private fun add(x: U32): U32 = 888u32
private fun get(x: U32): U32 = 888u32
private fun appSecret(x: U32): U32 = 888u32
EOF
cat > "$R/app/wild.clvr" <<'EOF'
package app

import ext.*

fun wildCheck(x: U32): U32 {
  val t = withU32(x) { triple() }
  val s = "ok"
  val tagged = withStr(s, { tag() })
  var p = Panel(t, 2u32)
  buildPanel(p) {
    add(5u32)
    addTriple(1u32)
  }
  var b = Buf<U32>()
  val bufSum = withBuf(b) {
    push(10u32)
    countPlus(len()) + (get(0u64) ?: 0u32).toU64()
  }
  return p.total() + tagged.len.truncU32() + bufSum.truncU32()
}
EOF
cat > "$R/app/main.clvr" <<'EOF'
package app

import ext.{Panel, buildPanel, withU32, withU32Arg, runThunk, withStr, withBuf, scale, it, otherConst as cap}

data HasOther(val otherConst: U32)
data HasCap(val cap: U32)
data HasSecretCap(val cap: Secret<U32>)
data HofBox(val hof: ((U32) -> U32) -> U32)
data Counter(val v: U32)

impl Counter {
  fun update(this, delta: U32): U32 = this.v + delta
}

fun withOther(h: &HasOther, body: (&HasOther).() -> U32): U32 = body(h)
fun withCap(h: &HasCap, body: (&HasCap).() -> U32): U32 = body(h)
fun withSecretCap(h: &HasSecretCap, body: (&HasSecretCap).() -> Secret<U32>): Secret<U32> = body(h)
fun runParamHof(hof: ((U32) -> U32) -> U32): U32 = hof { it + 1u32 }
fun takeStored(f: Fn<(U32) -> U32>): U32 = f(10u32)

export fun runTrailing(): U32 = withU32(7u32) { triple() }

export fun runParenBlock(): String {
  val s = "ok"
  return withStr(s, { tag() })
}

export fun runPanel(): U32 {
  var p = Panel(2u32, 3u32)
  buildPanel(p) {
    add(5u32)
    add(scale)
  }
  return p.total() * 1000u32 + scale
}

export fun runAlias(): U32 {
  val a = HasOther(999u32)
  val b = HasCap(12u32)
  val fromConst = withOther(a) { cap }
  val fromField = withCap(b) { cap }
  return fromConst * 100u32 + fromField
}

export fun runWild(): U32 = wildCheck(7u32)

export fun runBuf(): U64 {
  var b = Buf<U32>()
  return withBuf(b) {
    push(10u32)
    push(20u32)
    countPlus(len()) + (get(0u64) ?: 0u32).toU64()
  }
}

export fun runZeroArgIt(): U64 {
  val a = withU32(5u32) { this + it }.toU64()
  val b = runThunk { it }.toU64()
  val c = withU32(3u32, { this + it }).toU64()
  val d = runThunk({ it }).toU64()
  val e = withU32Arg(5u32, 10u32) { this + it }.toU64()
  return (((a * 100u64 + b) * 100u64 + c) * 100u64 + d) * 100u64 + e
}

export fun runSafeExt(): U32 {
  val someX: U32? = 6u32
  val noneX: U32? = null
  return (someX?.quad() ?: 0u32) * 100u32 + (noneX?.quad() ?: 7u32)
}

export fun runSecretAlias(s: Secret<U32>): Secret<U32> = withSecretCap(HasSecretCap(s)) { cap }

export fun runLocalFieldHof(): U32 {
  val hof: ((U32) -> U32) -> U32 = { g -> g(10u32) }
  val b = HofBox(hof)
  val a = hof { it + 1u32 }
  val p = runParamHof(hof)
  val f = b.hof { it + 1u32 }
  return a * 10000u32 + p * 100u32 + f
}

export fun runStoredBlock(): U32 = takeStored({ val k = it; { x -> x + k } })

export fun runOverloadUpdate(): U32 {
  val c = Counter(10u32)
  val a = c.update({ val tmp = 1u32; tmp + it })
  var m = Map<U64, U32>()
  m.set(42u64, 5u32)
  val ok1 = m.update({ val k = it.toU64(); k }, { it = it + 1u32 })
  val ok2 = m.update({ val k = it.toU64(); k }) { it = it * 2u32 }
  val b = if (ok1 && ok2) (m.get(42u64) ?: 0u32) else 0u32
  return a * 100u32 + b
}
EOF

recv_checks=0
if "$C" lock --accept "$R/app" > "$R/lock.log" 2>&1; then
  for want in '^dep ext$' '^  def U32\$triple fun ' '^  def U32\$quad fun ' '^  def String\$tag fun ' '^  def Buf\$countPlus generic ' '^  def ext::Panel\$total fun '; do
    grep -q "$want" "$R/app/clever.lock" \
      || { echo "FAIL recv: lock missing $want"; cat "$R/app/clever.lock"; fail=1; }
  done
  for absent in 'ext::hidden::' 'secretOnly' 'ext::applyU32'; do
    if grep -q "$absent" "$R/app/clever.lock"; then
      echo "FAIL recv: lock unexpectedly lists $absent"; cat "$R/app/clever.lock"; fail=1
    fi
  done
  "$C" build "$R/app" -o "$R/out" > "$R/build.log" 2>&1 \
    || { echo "FAIL recv: clever build failed"; cat "$R/build.log"; fail=1; }
else
  echo "FAIL recv: clever lock --accept failed"; cat "$R/lock.log"; fail=1
fi

expect_recv_run() { # fn want
  for tgt in "" "--target c" "--target wasm"; do
    set +e
    out=$("$C" run "$R/app/main.clvr" "$1" $tgt 2>&1)
    code=$?
    set -e
    got=${out##*$'\n'}
    if [[ $code != 0 || "$got" != "$2" ]]; then
      echo "FAIL recv: $1 ${tgt:-interp} (exit $code) gave '$got', want '$2'"
      echo "  output: $out"
      fail=1
    fi
  done
  recv_checks=$((recv_checks + 1))
}
expect_recv_run runTrailing "21"
expect_recv_run runParenBlock '"[ok]"'
expect_recv_run runPanel "30100"
expect_recv_run runAlias "7712"
expect_recv_run runWild "74"
expect_recv_run runBuf "14"
expect_recv_run runZeroArgIt "4742454215"
expect_recv_run runSafeExt "2407"
expect_recv_run runLocalFieldHof "111111"
expect_recv_run runStoredBlock "52"
expect_recv_run runOverloadUpdate "5312"

# Sanity: `clever secrets` preserves package aliasSrc (non-vacuous: `cap` must resolve to
# `HasSecretCap.cap : Secret<U32>`, not aliased `ext::otherConst : U32`, and report runSecretAlias)
"$C" secrets "$R/app/main.clvr" > "$R/secrets.log" 2>&1 \
  || { echo "FAIL recv: clever secrets failed on app/main.clvr"; cat "$R/secrets.log"; fail=1; }
grep -q 'runSecretAlias' "$R/secrets.log" \
  || { echo "FAIL recv: clever secrets output missing runSecretAlias"; cat "$R/secrets.log"; fail=1; }
recv_checks=$((recv_checks + 1))

expect_recv_err() { # name body want
  local d="$R/neg_$1"
  mkdir -p "$d"
  cat > "$d/clever.toml" <<'EOF'
[package]
name = "neg"
[deps]
ext = { path = "../ext" }
EOF
  printf '%s\n' "$2" > "$d/main.clvr"
  set +e
  out=$("$C" check "$d/main.clvr" 2>&1)
  code=$?
  set -e
  if [[ $code == 0 || "$out" != *"$3"* ]]; then
    echo "FAIL recv ($1): expected error containing '$3' (exit $code)"
    echo "  got: $out"
    fail=1
  fi
  recv_checks=$((recv_checks + 1))
}

# Negative 1: calling a genuinely private non-method from ext inside a receiver lambda
expect_recv_err priv_nonmethod 'package neg
import ext.*
export fun f(): U32 = withU32(1u32) { secretOnly(this) }' '`secretOnly` is private to '

# Negative 2: calling a hidden private `get` inside a plain (non-receiver) lambda via wildcard import
expect_recv_err priv_plain_lambda 'package neg
import ext.*
export fun f(): U32 = applyU32(5u32) { x -> get(x) }' '`get` is private to '

# Negative 3: calling a hidden private `get` inside a parenthesized plain `.block` lambda
expect_recv_err priv_plain_block 'package neg
import ext.*
export fun f(): U32 = applyU32(5u32, { get(it) })' '`get` is private to '

# Negative 4: calling a same-package sibling file's private `get` inside a plain lambda
mkdir -p "$R/neg_local_plain"
cat > "$R/neg_local_plain/clever.toml" <<'EOF'
[package]
name = "neg"
[deps]
ext = { path = "../ext" }
EOF
cat > "$R/neg_local_plain/priv.clvr" <<'EOF'
package neg
private fun get(x: U32): U32 = 999u32
EOF
cat > "$R/neg_local_plain/main.clvr" <<'EOF'
package neg
import ext.{applyU32}
export fun f(): U32 = applyU32(5u32) { x -> get(x) }
EOF
set +e; out=$("$C" check "$R/neg_local_plain/main.clvr" 2>&1); code=$?; set -e
if [[ $code == 0 || "$out" != *'`get` is private to '* ]]; then
  echo "FAIL recv (local_plain): expected visibility error (exit $code)"; echo "  got: $out"; fail=1
fi
recv_checks=$((recv_checks + 1))

# Negative 5: calling a same-package sibling file's private non-method inside a receiver lambda
mkdir -p "$R/neg_local_recv"
cp "$R/app/clever.toml" "$R/app/hidden.clvr" "$R/neg_local_recv/"
cat > "$R/neg_local_recv/main.clvr" <<'EOF'
package app
import ext.{withU32}
export fun f(): U32 = withU32(1u32) { appSecret(this) }
EOF
set +e; out=$("$C" check "$R/neg_local_recv/main.clvr" 2>&1); code=$?; set -e
if [[ $code == 0 || "$out" != *'`appSecret` is private to '* ]]; then
  echo "FAIL recv (local_recv): expected visibility error (exit $code)"; echo "  got: $out"; fail=1
fi
recv_checks=$((recv_checks + 1))

# Negative 6: calling a hidden private `get` inside a `this` scope whose receiver has NO `get` method
expect_recv_err priv_nonrecv_builtin 'package neg
import ext.*
data Ui(val x: U32)
impl Ui {
  fun bad(&this): U32 = get(1u32)
}
export fun f(): U32 = Ui(0u32).bad()' '`get` is private to '

# Sanity (Finding 1): `clever secrets` preserves package hiddenErrs
set +e; out=$("$C" secrets "$R/neg_priv_nonmethod/main.clvr" 2>&1); code=$?; set -e
if [[ $code == 0 || "$out" != *'`secretOnly` is private to '* ]]; then
  echo "FAIL recv (secrets_hidden): expected visibility error (exit $code)"; echo "  got: $out"; fail=1
fi
recv_checks=$((recv_checks + 1))

# Negative 7: private `it` from wildcard import inside 0-arg receiver, plain, and assign lambdas
mkdir -p "$R/priv_it_ext" "$R/neg_priv_it_recv" "$R/neg_priv_it_plain" "$R/neg_priv_it_assign" "$R/pos_priv_it_hof"
cat > "$R/priv_it_ext/clever.toml" <<'EOF'
[package]
name = "priv_it_ext"
EOF
cat > "$R/priv_it_ext/lib.clvr" <<'EOF'
package priv_it_ext

fun withU32(x: U32, body: U32.() -> U32): U32 = body(x)
fun runThunk(body: () -> U32): U32 = body()
private fun it(): U32 = 99u32
EOF
for kind in recv plain assign; do
  d="$R/neg_priv_it_$kind"
  cat > "$d/clever.toml" <<'EOF'
[package]
name = "neg"
[deps]
priv_it_ext = { path = "../priv_it_ext" }
EOF
done
cat > "$R/neg_priv_it_recv/main.clvr" <<'EOF'
package neg
import priv_it_ext.*
export fun f(): U32 = withU32(1u32) { it() }
EOF
cat > "$R/neg_priv_it_plain/main.clvr" <<'EOF'
package neg
import priv_it_ext.*
export fun f(): U32 = runThunk { it() }
EOF
cat > "$R/neg_priv_it_assign/main.clvr" <<'EOF'
package neg
import priv_it_ext.*
export fun f(): U32 = runThunk {
  it = 1u32
  0u32
}
EOF
for kind in recv plain assign; do
  set +e; out=$("$C" check "$R/neg_priv_it_$kind/main.clvr" 2>&1); code=$?; set -e
  if [[ $code == 0 || "$out" != *'`it` is private to '* ]]; then
    echo "FAIL recv (priv_it_$kind): expected visibility error (exit $code)"; echo "  got: $out"; fail=1
  fi
  recv_checks=$((recv_checks + 1))
done
# Positive: wildcard import with private `it` must NOT block implicit `it` in local/field HOF 1-arg lambdas
cat > "$R/pos_priv_it_hof/clever.toml" <<'EOF'
[package]
name = "pos"
[deps]
priv_it_ext = { path = "../priv_it_ext" }
EOF
cat > "$R/pos_priv_it_hof/main.clvr" <<'EOF'
package pos
import priv_it_ext.*
data HofBox(val hof: ((U32) -> U32) -> U32)
export fun f(): U32 {
  val hof: ((U32) -> U32) -> U32 = { g -> g(10u32) }
  val b = HofBox(hof)
  return hof { it + 1u32 } * 100u32 + b.hof { it + 2u32 }
}
EOF
for tgt in "" "--target c" "--target wasm"; do
  set +e
  out=$("$C" run "$R/pos_priv_it_hof/main.clvr" f $tgt 2>&1)
  code=$?
  set -e
  got=${out##*$'\n'}
  if [[ $code != 0 || "$got" != "1112" ]]; then
    echo "FAIL recv (pos_priv_it_hof ${tgt:-interp}): exit $code, got '$got', want '1112'"
    echo "  output: $out"
    fail=1
  fi
done
recv_checks=$((recv_checks + 1))

# Positive: aliased `import ext.{otherConst as it}` must NOT shadow implicit `it` in read,
# write (`m.update`), and place/method (`withBuf`) positions!
mkdir -p "$R/pos_alias_it"
cat > "$R/pos_alias_it/clever.toml" <<'EOF'
[package]
name = "pos_alias_it"
[deps]
ext = { path = "../ext" }
EOF
cat > "$R/pos_alias_it/main.clvr" <<'EOF'
package pos_alias_it
import ext.{otherConst as it}

fun apply1(x: U32, f: (U32) -> U32): U32 = f(x)
fun withBufArg(b: &mut Buf<U32>, f: (&mut Buf<U32>) -> U64): U64 = f(b)

export fun f(): U64 {
  val r1 = apply1(10u32) { it + 5u32 }.toU64()
  var m = Map<U64, U32>()
  m.set(1u64, 20u32)
  m.update(1u64, { it = it + 7u32 })
  val r2 = (m.get(1u64) ?: 0u32).toU64()
  var b = Buf<U32>()
  val r3 = withBufArg(b) {
    it.push(3u32)
    it.push(4u32)
    it.len
  }
  r1 * 1000u64 + r2 * 10u64 + r3 + it.toU64()
}
EOF
for tgt in "" "--target c" "--target wasm"; do
  set +e
  out=$("$C" run "$R/pos_alias_it/main.clvr" f $tgt 2>&1)
  code=$?
  set -e
  got=${out##*$'\n'}
  # r1=15, r2=27, r3=2, ext::otherConst=77 => 15000 + 270 + 2 + 77 = 15349
  if [[ $code != 0 || "$got" != "15349" ]]; then
    echo "FAIL recv (pos_alias_it ${tgt:-interp}): exit $code, got '$got', want '15349'"
    echo "  output: $out"
    fail=1
  fi
done
recv_checks=$((recv_checks + 1))

# Positive: aliased unqualified `std` symbol (`gname` without `::`) must NOT be shadowed by
# an enclosing local of the target name, and must still yield to implicit `it` in 1-arg lambdas.
mkdir -p "$R/pos_alias_unqual_it"
cat > "$R/pos_alias_unqual_it/clever.toml" <<EOF
[package]
name = "pos_alias_unqual_it"
[deps]
std = { path = "$PWD/lib/std" }
EOF
cat > "$R/pos_alias_unqual_it/main.clvr" <<'EOF'
package pos_alias_unqual_it
import std.strings.{isScalar as it}

fun mapU64(x: U64, f: (U64) -> U64): U64 = f(x)
fun runThunkBool(f: () -> Bool): Bool = f()

export fun shadow(isScalar: U64): U64 = mapU64(10u64) { it + 1u64 }
export fun zero(isScalar: U64): Bool = runThunkBool { it(65u32) }
EOF
for tgt in "" "--target c" "--target wasm"; do
  set +e
  out1=$("$C" run "$R/pos_alias_unqual_it/main.clvr" shadow 999 $tgt 2>&1)
  code1=$?
  out2=$("$C" run "$R/pos_alias_unqual_it/main.clvr" zero 999 $tgt 2>&1)
  code2=$?
  set -e
  got1=${out1##*$'\n'}
  got2=${out2##*$'\n'}
  if [[ $code1 != 0 || "$got1" != "11" ]]; then
    echo "FAIL recv (pos_alias_unqual_it shadow ${tgt:-interp}): exit $code1, got '$got1', want '11'"
    echo "  output: $out1"
    fail=1
  fi
  if [[ $code2 != 0 || "$got2" != "true" ]]; then
    echo "FAIL recv (pos_alias_unqual_it zero ${tgt:-interp}): exit $code2, got '$got2', want 'true'"
    echo "  output: $out2"
    fail=1
  fi
done
recv_checks=$((recv_checks + 1))

# Positive: aliased record imported as `it` must NOT hijack `it.SIZE` to `Record.SIZE`.
mkdir -p "$R/pos_alias_size"
cat > "$R/pos_alias_size/clever.toml" <<'EOF'
[package]
name = "pos_alias_size"
[deps]
ext = { path = "../ext" }
EOF
cat > "$R/pos_alias_size/main.clvr" <<'EOF'
package pos_alias_size
import ext.{Panel as it}

data SizeBox(val SIZE: U64)
fun mapBox(b: SizeBox, f: (SizeBox) -> U64): U64 = f(b)

export fun f(): U64 = mapBox(SizeBox(999u64)) { it.SIZE }
EOF
for tgt in "" "--target c" "--target wasm"; do
  set +e
  out=$("$C" run "$R/pos_alias_size/main.clvr" f $tgt 2>&1)
  code=$?
  set -e
  got=${out##*$'\n'}
  if [[ $code != 0 || "$got" != "999" ]]; then
    echo "FAIL recv (pos_alias_size ${tgt:-interp}): exit $code, got '$got', want '999'"
    echo "  output: $out"
    fail=1
  fi
done
recv_checks=$((recv_checks + 1))

# Negative: unknown and private functions inside borrowed `&mut Buf<U8>` receiver lambda
# must report `unknown function` / `is private to`, NOT `cannot move 'this'`.
mkdir -p "$R/neg_buf_unknown" "$R/neg_buf_priv"
for pair in "neg_buf_unknown:nonExistentFunction():unknown function \`nonExistentFunction\`" \
            "neg_buf_priv:secretOnly(1u32):\`secretOnly\` is private to"; do
  d=${pair%%:*}
  rest=${pair#*:}
  call=${rest%%:*}
  want=${rest#*:}
  cat > "$R/$d/clever.toml" <<'EOF'
[package]
name = "neg_buf"
[deps]
ext = { path = "../ext" }
EOF
  cat > "$R/$d/main.clvr" <<EOF
package neg_buf
import ext.*

fun withBuf(b: &mut Buf<U8>, body: (&mut Buf<U8>).() -> Unit): Unit = body(b)
export fun f(): U64 {
  var b = Bytes()
  withBuf(b) { $call }
  b.len
}
EOF
  set +e
  out=$("$C" check "$R/$d/main.clvr" 2>&1)
  code=$?
  set -e
  if [[ $code == 0 ]] || ! grep -Fq "$want" <<< "$out"; then
    echo "FAIL recv ($d): expected failure containing '$want' (exit $code)"
    echo "  output: $out"
    fail=1
  fi
  recv_checks=$((recv_checks + 1))
done

echo "receiver lambdas: $recv_checks cross-package runs and visibility checks, lock and build"

# 11. coherence across packages: impls where the orphan rule allows them
CA=tests/packages/coherence/app/main.clvr
for want in "t 7=93" "g 3=12" "same 4=true" "red 4294967295=4294967294"; do
  args=${want%%=*}; exp=${want#*=}
  # shellcheck disable=SC2086
  got=$("$C" run "$CA" $args 2>&1) || true
  [[ "$got" == "$exp" ]] || { echo "FAIL coherence: run $args gave '$got', want '$exp'"; fail=1; }
done
echo "coherence: 4 runs of impls in the trait's and the type's packages and the program's own"

# 12. consensus code in packages: `@consensus` is added to the entry file's own text (before
# the first file marker), where the package reader sees it
K="$T/consensus"
mkdir -p "$K/plain" "$K/cons"
printf '[package]\nname = "plain"\n' > "$K/plain/clever.toml"
printf '[package]\nname = "cons"\n\n[build]\nconsensus = true\n' > "$K/cons/clever.toml"
for p in plain cons; do
  printf 'package %s\n\nexport fun f(x: F64): F64 = x + 1.0f64\n' "$p" > "$K/$p/m.clvr"
  # a.clvr is the first file, so `clever build` roots the package there and the float is in
  # a file that is not the entry
  printf 'package %s\n\nexport fun g(x: U64): U64 = x\n' "$p" > "$K/$p/a.clvr"
done
cons_checks=0
cons_reject() {  # args: label, command...
  local label=$1; shift
  set +e
  out=$("$@" 2>&1)
  code=$?
  set -e
  if [[ $code == 0 ]] || ! grep -Fq "floats are not allowed in consensus code" <<< "$out"; then
    echo "FAIL consensus ($label): expected the float to be rejected (exit $code)"
    echo "  output: $out"
    fail=1
  fi
  cons_checks=$((cons_checks + 1))
}
cons_reject "manifest, check" "$C" check "$K/cons/m.clvr"
cons_reject "manifest, c" "$C" c "$K/cons/m.clvr" -o "$K/cons.c"
cons_reject "manifest, build" "$C" build "$K/cons" -o "$K/out_cons"
cons_reject "--consensus, check" "$C" check --consensus "$K/plain/m.clvr"
cons_reject "--consensus, c" "$C" c --consensus "$K/plain/m.clvr" -o "$K/plain.c"
cons_reject "--consensus, build" "$C" build --consensus "$K/plain" -o "$K/out_plain"
if ! out=$("$C" check "$K/plain/m.clvr" 2>&1) || ! out=$("$C" lock --accept "$K/plain" 2>&1) \
   || ! out=$("$C" build "$K/plain" -o "$K/out_plain" 2>&1); then
  echo "FAIL consensus: the package without consensus does not check and build"; echo "  output: $out"; fail=1
fi
echo "consensus in packages: $cons_checks rejections"

exit $fail
