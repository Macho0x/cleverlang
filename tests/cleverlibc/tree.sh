#!/bin/sh
set -eu
mkdir -p tree/a/b tree/c outside
echo secret >outside/secret
ln -s ../outside tree/escape
ln -s ../../outside/secret tree/c/link
ln -s missing tree/broken
for dir in tree tree/a tree/a/b tree/c; do
  i=0
  while [ "$i" -lt 128 ]; do
    printf data >"$dir/file$i"
    i=$((i+1))
  done
done
