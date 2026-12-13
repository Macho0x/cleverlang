#!/bin/bash
set -eu
cd "$(dirname "$0")/../.."
mkdir -p out/race
c=${CLEVER:-.lake/build/bin/clever}
for f in tests/cleverlibc/negative/*.clvr; do
  if result=$("$c" check "$f" 2>&1); then echo "unexpected admission: $f"; exit 1; fi
  echo "$result" | grep -E 'private platform symbol|private to the compiler-embedded sys unit'
  if "$c" c "$f" --exe --platform linux-arm64 --cleverlibc -o out/race/negative 2>/dev/null; then exit 1; fi
done
"$c" prove lib/std/src/sys/cleverlibc/laws.clvr -o out/race/laws.json --cache out/race/proof-cache
if result=$("$c" c tests/cleverlibc/hello_args.clvr --exe --platform linux-x86_64 --cleverlibc \
    --link runtime/clever_rt.c -o out/race/negative 2>&1); then
  echo "unexpected admission: --link"; exit 1
fi
echo "--link: $result" | grep 'without host runtime options or links'
