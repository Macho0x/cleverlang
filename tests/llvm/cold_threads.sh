#!/usr/bin/env bash
# A build with an empty object cache on 1, 2 and 4 worker threads finishes. The LLVM modules
# are printed in parallel and share one lowering of cleverlibc, which waits for tasks of its
# own; when it was a thunk, the printers filled the pool waiting for it and the build hung.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/cold_threads
rm -rf "$OUT"; mkdir -p "$OUT"
pids=()
for t in 1 2 4; do
  CLEVER_BUILD_CACHE="$OUT/cache$t" LEAN_NUM_THREADS=$t \
    "$CLEVER" c tests/io/sysfs.clvr --exe -o "$OUT/x$t" > "$OUT/log$t" 2>&1 &
  pids+=($!)
done
# a build takes a few seconds; a minute leaves room for a loaded machine
for _ in $(seq 60); do
  alive=0
  for p in "${pids[@]}"; do if kill -0 "$p" 2>/dev/null; then alive=1; fi; done
  [[ $alive == 1 ]] || break
  sleep 1
done
fail=0; k=0
for t in 1 2 4; do
  p=${pids[$k]}; k=$((k + 1))
  if kill -0 "$p" 2>/dev/null; then kill -9 "$p"; echo "FAIL $t threads: no end after 60 s"; fail=1; continue; fi
  wait "$p" || { echo "FAIL $t threads:"; tail -3 "$OUT/log$t"; fail=1; continue; }
  [[ -x "$OUT/x$t" ]] || { echo "FAIL $t threads: no executable"; fail=1; }
done
[[ $fail == 0 ]] || exit 1
echo "cold direct LLVM builds on 1, 2 and 4 threads: ok"
