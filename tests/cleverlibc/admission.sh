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
for opt in --sandbox --link; do
  args=("$opt")
  if [ "$opt" = --link ]; then args+=(runtime/clever_rt.c); fi
  if result=$("$c" c tests/cleverlibc/hello_args.clvr --exe --platform linux-x86_64 --cleverlibc "${args[@]}" -o out/race/negative 2>&1); then
    echo "unexpected admission: $opt"; exit 1
  fi
  echo "$opt: $result" | grep 'without host runtime options or links'
done
