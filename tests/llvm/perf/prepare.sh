#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
p=out/perf
projects=${CLEVER_PROJECTS:-/Users/betterclever/projects/clever}
mkdir -p "$p/data"
cp "$projects/bench-corpora/sherlock/sherlock.txt" "$p/data/book"
cp "$projects/clever-json/deps/simdjson-data/jsonexamples/gsoc-2018.json" "$p/data/gsoc"
cp docs/spec/SPEC-v3.md "$p/data/spec"
zstd -3 -q -f "$p/data/book" -o "$p/data/book.zst"
