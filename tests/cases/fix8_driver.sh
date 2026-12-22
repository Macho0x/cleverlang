#!/usr/bin/env bash
# Regressions of the driver, the package commands and the prover's caches. Not one of
# tests/run.sh's cases (those are the .clvr files here): run it after a build,
#   CLEVER=.lake/build/bin/clever tests/cases/fix8_driver.sh
#
#  1. `clever prove` audits with the script inside the compiler: a tools/proof_audit.lean in the
#     working directory that calls everything proven changes nothing;
#  2. a package's content hash covers the headers its [link] C includes, and a file the hash does
#     not cover cannot be included;
#  3. two [link] files of one name are two objects;
#  4. a git dependency's `git` and `rev` are never git options;
#  5. CLEVER_CACHE="" is an unset one;
#  6. the C compiler behind an unchanged command is noticed (`clever build --via-c`);
#  7. the language server answers what is not a message, and goes on;
#  8. `clever run F main` with a plain and with an io main; `@budget` in a comment is none;
#  9. --wasm-features; a lock's compiler hash is the SHA-256 of the file;
# 10. the prover's verdicts do not depend on its threads.
set -uo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-$PWD/.lake/build/bin/clever}
case $C in /*) ;; *) C=$PWD/$C ;; esac
ROOT=$PWD
T=$(mktemp -d "${TMPDIR:-/tmp}/fix8.XXXXXX"); trap 'rm -rf "$T"' EXIT
export CLEVER_BUILD_CACHE=$T/cache
unset CLEVER_CACHE CLEVER_PROOF_AUDIT CLEVER_CC
bad=0
ok() { echo "ok   $1"; }
no() { echo "FAIL $1"; [[ -n ${2:-} ]] && head -5 <<<"$2"; bad=1; }
want() {  # want NAME TEXT OUTPUT
  if grep -qF -- "$2" <<<"$3"; then ok "$1"; else no "$1: no \`$2\`" "$3"; fi
}
ZERO=sha256:$(printf '0%.0s' {1..64})

# 1
mkdir -p "$T/audit/tools"
cat > "$T/audit/false.clvr" <<'X'
fun f(x: U64): U64 = x
law one_is_two(x: U64): f(x) == f(x) +% 1u64
  proof by lean:
    sorry
X
cat > "$T/audit/tools/proof_audit.lean" <<'X'
def main (args : List String) : IO Unit := do
  for a in args.drop 2 do IO.println s!"LAW {a} ok propext"
X
out=$(cd "$T/audit" && "$C" prove false.clvr -o m.json --cache c 2>&1); rc=$?
[[ $rc -ne 0 ]] && ok "forged audit script: exit $rc" || no "forged audit script accepted" "$out"
want "forged audit script: the law fails" "FAILED         one_is_two" "$out"
out=$(cd "$T/audit" && CLEVER_PROOF_AUDIT=$PWD/tools/proof_audit.lean "$C" prove false.clvr -o m.json --cache c2 2>&1)
want "CLEVER_PROOF_AUDIT is announced" "CLEVER_PROOF_AUDIT" "$out"

# 2, 3
mkdir -p "$T/p/a" "$T/p/b" "$T/p/inc" "$T/app"
printf '[package]\nname = "p"\n\n[link]\nobjects = ["a/util.c", "b/util.c"]\n' > "$T/p/clever.toml"
printf 'package p\nexport fun two(): U64 = 2u64\n' > "$T/p/p.clvr"
printf '#include <stdint.h>\n#include "../inc/one.h"\nuint64_t from_a(void) { return VALUE; }\n' > "$T/p/a/util.c"
printf 'int from_b(void) { return 2; }\n' > "$T/p/b/util.c"
printf '#include "two.h"\n' > "$T/p/inc/one.h"; printf '#define VALUE 1\n' > "$T/p/inc/two.h"
printf 'package app\nimport p.two\nfun main(io: Io): U8 {\n  io.out.printU64(two())\n  0u8\n}\n' > "$T/app/main.clvr"
app() { printf '[package]\nname = "app"\n\n[deps]\np = { path = "../p", hash = "%s" }\n' "$1" > "$T/app/clever.toml"; }
build() { (cd "$T" && "$C" build app -o out --target exe --no-lock 2>&1); }
app "$ZERO"; pin=$(build | grep -oE 'sha256:[0-9a-f]{64}' | grep -v "$ZERO" | head -1)
app "$pin"; out=$(build); want "a package with headers builds" "built app" "$out"
[[ $("$T/out/app" 2>&1) == 2* ]] && ok "it runs" || no "it runs"
n=$(ls "$T"/out/p-util-*.o 2>/dev/null | wc -l | tr -d ' ')
[[ $n == 2 ]] && ok "a/util.c and b/util.c are two objects" || no "objects of one name: $n"
out=$(build); want "again, from the object cache" "built app" "$out"
printf '#define VALUE 666\n' > "$T/p/inc/two.h"
want "an edited header of a header breaks the pin" "but the manifest pins" "$(build)"
printf '#define VALUE 1\n' > "$T/p/inc/two.h"
printf '#define V 3\n' > "$T/outside.h"
printf '#define H "../../outside.h"\n#include H\nint from_b(void) { return V; }\n' > "$T/p/b/util.c"
app "$ZERO"; pin=$(build | grep -oE 'sha256:[0-9a-f]{64}' | grep -v "$ZERO" | head -1); app "$pin"
want "a file outside the package cannot be included" "content hash does not cover" "$(build)"

# 4
mkdir -p "$T/dep" "$T/g"
g() { git -C "$T/dep" -c user.name=t -c user.email=t@example.invalid -c commit.gpgsign=false "$@"; }
printf '[package]\nname = "dep"\n' > "$T/dep/clever.toml"; printf 'package dep\nexport fun one(): U64 = 1u64\n' > "$T/dep/dep.clvr"
g init -q -b main; g add .; g commit -qm a; g branch side
printf 'package g\nimport dep.one\nexport fun f(): U64 = one()\n' > "$T/g/main.clvr"
fetch() {
  printf '[package]\nname = "g"\n\n[deps]\ndep = { git = "%s", rev = "%s", hash = "%s" }\n' "$1" "$2" "$ZERO" > "$T/g/clever.toml"
  (cd "$T/g" && CLEVER_CACHE=$T/store "$C" fetch . 2>&1)
}
want "a commit is fetched" "fetched content has hash" "$(fetch "$T/dep" "$(g rev-parse HEAD)")"
want "a remote branch is fetched" "fetched content has hash" "$(fetch "$T/dep" side)"
want "rev is no option" "begins with \`-\`" "$(fetch "$T/dep" --orphan=x)"
want "git is no option" "begins with \`-\`" "$(fetch "--upload-pack=touch $T/pwned" main)"
[[ -e $T/pwned ]] && no "an option of git's ran" || ok "nothing ran"
want "rev is no path" "git checkout" "$(fetch "$T/dep" dep.clvr)"

# 5
mkdir -p "$T/empty/w"; printf 'package w\nfun main(io: Io): U8 = 0u8\n' > "$T/empty/w/main.clvr"
printf '[package]\nname = "w"\n' > "$T/empty/w/clever.toml"
(cd "$T/empty" && env -u CLEVER_BUILD_CACHE HOME="$T/home" CLEVER_CACHE= "$C" build w -o o --target exe --no-lock > log 2>&1)
[[ ! -e $T/empty/build && ! -e $T/empty/store && -d $T/home/.clever/build ]] \
  && ok "CLEVER_CACHE= is unset" || no "CLEVER_CACHE= made a cache in the working directory" "$(cat "$T/empty/log")"

# 6
printf '#!/bin/sh\nexec sh "%s/real.sh" "$@"\n' "$T" > "$T/shim"; chmod +x "$T/shim"
real() { printf 'if [ "$1" = --version ]; then echo "clang version %s"; exit 0; fi\necho ran-%s >> "%s/log"\nexec cc "$@"\n' "$1" "$1" "$T" > "$T/real.sh"; }
shimmed() { (cd "$T/empty" && CLEVER_CC=$T/shim "$C" build w -o s --target exe --no-lock --via-c 2>&1); }
real 1.0; : > "$T/log"; shimmed > /dev/null; real 2.0; : > "$T/log"; out=$(shimmed)
want "a new compiler behind the same command compiles again" "ran-2.0" "$(cat "$T/log")"
want "and then it is up to date" "up to date" "$(shimmed)"

# 7
msg() { printf 'Content-Length: %d\r\n\r\n%s' "${#1}" "$1"; }
out=$({ printf 'content-LENGTH: 58\r\n\r\n{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}'
  printf 'Content-Length: 3\r\n\r\n{{{'; printf 'Content-Length: 3\r\n\r\n\377\376\375'; printf 'X-A: 1\r\n\r\n'
  msg '{"jsonrpc":"2.0","id":100,"method":"shutdown"}'; msg '{"jsonrpc":"2.0","method":"exit"}'; } | "$C" lsp 2>&1); rc=$?
want "header names in any case" '"id":1' "$(tr -d ' ' <<<"$out")"
n=$(grep -o -- '-32700' <<<"$out" | wc -l | tr -d ' ')
[[ $n == 3 && $rc == 0 ]] && ok "three parse errors, then shutdown" || no "language server: $n parse errors, exit $rc" "$out"

# 8
printf 'fun main(): U64 = 41u64 + 1u64\n' > "$T/plain.clvr"
printf 'fun main(io: Io): U8 {\n  io.out.printU64(7u64)\n  3u8\n}\n' > "$T/io.clvr"
[[ $("$C" run "$T/plain.clvr" main) == 42* ]] && ok "run: a plain main" || no "run: a plain main" "$("$C" run "$T/plain.clvr" main 2>&1)"
out=$("$C" run "$T/io.clvr" main); rc=$?
[[ $out == 7* && $rc == 3 ]] && ok "run: main(io)" || no "run: main(io): exit $rc" "$out"
printf '// @budget(code = 1 B)\nexport fun s(): U64 = "@budget(code = 1 B)".len\n' > "$T/nb.clvr"
printf '@budget(code = 1 B)\nexport fun s(x: U64): U64 = x *%% 3u64\n' > "$T/b.clvr"
"$C" c "$T/nb.clvr" -o "$T/nb.c" > "$T/nb.log" 2>&1 && ok "@budget in a comment and a string is none" || no "@budget in a comment" "$(cat "$T/nb.log")"
"$C" c "$T/b.clvr" -o "$T/b.c" > "$T/b.log" 2>&1 && no "@budget(1 B) was met" || want "@budget is measured" "budget" "$(cat "$T/b.log")"

# 9
want "--wasm-features takes mvp or modern" "--wasm-features=mvp|modern" "$("$C" wasm "$T/plain.clvr" -o "$T/x.wasm" --wasm-features=all 2>&1)"
want "--wasm-features is for the C route" "by the C route" "$("$C" wasm "$T/plain.clvr" -o "$T/x.wasm" --direct --wasm-features=modern 2>&1)"
printf '[package]\nname = "g"\n\n[deps]\np = { path = "../p" }\n' > "$T/app/clever.toml"
sed -i.bak 's/name = "g"/name = "app"/' "$T/app/clever.toml"; printf 'int from_b(void) { return 2; }\n' > "$T/p/b/util.c"
sha() { if command -v sha256sum > /dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1; }
"$C" lock --accept "$T/app" > "$T/lock.log" 2>&1
want "the lock holds the compiler's SHA-256" "$(sha "$C")" "$(cat "$T/app/clever.lock" 2>/dev/null)"

# 10
for j in 1 6; do
  CLEVER_PROVE_JOBS=$j "$C" prove "$ROOT/tests/kernel/imperative.clvr" -o "$T/j$j.json" --cache "$T/pc$j" 2>&1 | grep -v '^wrote' > "$T/j$j.txt"
done
cmp -s "$T/j1.txt" "$T/j6.txt" && cmp -s "$T/j1.json" "$T/j6.json" && grep -q '^proven' "$T/j1.txt" \
  && ok "one thread and six give one manifest" || no "the prover's verdicts depend on its threads" "$(diff "$T/j1.txt" "$T/j6.txt")"
exit $bad
