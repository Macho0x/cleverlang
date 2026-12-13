#!/bin/bash
# Source projects remain read-only. Use dulce's tools/build.sh DULCE_IO=full
# file list: compat.clvr defines methods already provided by this compiler.
set -euo pipefail
cd "$(dirname "$0")/../.."
c=${CLEVER:-.lake/build/bin/clever}
lab=${1:-"$HOME/projects/clever/native-lab/blood/release-git"}
base=$PWD/out/race/apps
mkdir -p "$base/dulce/src"
cp "$lab/dulce/clever.toml" "$base/dulce/"
cp "$lab/dulce/src/"{browse,main,plan,render,scan,tree}.clvr "$base/dulce/src/"
export CLEVER_STD=$PWD/lib/std
for platform in linux-arm64 linux-x86_64 darwin-arm64; do
  dir=$base/$platform
  mkdir -p "$dir"
  for app in clever-sum clever-find clever-rg dulce; do
    src=$lab/$app/src/main.clvr
    if [ "$app" = dulce ]; then src=$base/dulce/src/main.clvr; fi
    "$c" c "$src" --exe --platform "$platform" --cleverlibc --release --keep-c -o "$dir/$app"
    if [ "$platform" = darwin-arm64 ]; then
      bash tests/cleverlibc/purity.sh "$dir/$app"
    else
      file "$dir/$app" | grep 'static-pie linked'
      shasum -a 256 "$dir/$app"
    fi
  done
  bash tests/cleverlibc/run-apps.sh "$platform" "$dir" "$lab"
done
