#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
platform=$1
dir=$2
lab=$3
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/out" "$tmp/tests"
cp "$lab/dulce/tests/scan.py" "$tmp/tests/"
cp "$lab/clever-sum/test.py" "$tmp/sum.py"
cp "$lab/clever-find/tests/check.py" "$tmp/find.py"
cp "$lab/clever-rg/test.py" "$tmp/rg.py"
cp tests/cleverlibc/app-fixture.sh "$tmp/"
cp "$dir/dulce" "$tmp/out/"
cp "$dir/clever-sum" "$tmp/out/cleversum"
if [ "$platform" = darwin-arm64 ]; then
  (cd "$tmp" && B="$dir" sh app-fixture.sh)
else
  arch=${platform#linux-}
  docker run --rm --platform "linux/${arch/x86_64/amd64}" -e B=/t \
    -v "$dir:/t:ro" -v "$tmp:/cases:ro" alpine:3.22 sh -ec '
    cd /tmp
    uname -m
    apk add --no-cache python3 >/dev/null
    cp -R /cases/. .
    sh app-fixture.sh'
fi
