#!/usr/bin/env bash
# A copy of the actual embedded source, a symbol requested from another
# package, and a same-named ordinary helper exercise distinct load paths.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
reject() {
  if "$CLEVER" check "$1" >"$tmp/log" 2>&1 || ! grep -Fq "$2" "$tmp/log"; then
    cat "$tmp/log"
    echo "io: expected rejection of $1 for $2"
    exit 1
  fi
}
cp lib/std/src/sys/memory.clvr "$tmp/memory.clvr"
reject "$tmp/memory.clvr" 'a RawPtr cannot cross an export or extern boundary'
mkdir -p "$tmp/dep" "$tmp/app"
cat >"$tmp/dep/clever.toml" <<'TOML'
[package]
name = "dep"
TOML
cat >"$tmp/dep/dep.clvr" <<'SRC'
package dep
fun model(x: U64): U64 = x
pure extern fun sysabi_socket(h: U64): U64 models model
fun stateOf(x: U64): U64 = sysabi_socket(x)
SRC
cat >"$tmp/app/clever.toml" <<'TOML'
[package]
name = "app"
[deps]
dep = { path = "../dep" }
TOML
cat >"$tmp/app/main.clvr" <<'SRC'
package app
import dep.*
export fun probe(x: U64): U64 = stateOf(x)
SRC
reject "$tmp/app/main.clvr" 'private platform symbol `sysabi_socket`'
cat >"$tmp/ordinary.clvr" <<'SRC'
fun sysabi_socket(h: U64): U64 = h +% 7
export fun probe(x: U64): U64 = sysabi_socket(x)
SRC
"$CLEVER" check "$tmp/ordinary.clvr"
echo 'io: copied source, dependency and ordinary name resolution OK'
