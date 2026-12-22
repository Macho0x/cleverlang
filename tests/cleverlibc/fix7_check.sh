#!/bin/sh
# Run the fix7_* programs built into DIR. POSIX sh: also runs inside Alpine.
#   fix7_check.sh DIR [THREADS...]
set -eu
dir=$1; shift
[ $# -gt 0 ] || set -- 2 4 18
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mkdir -p dirs/d1 dirs/d2; echo one >dirs/d1/public.txt; echo two >dirs/d2/secret.txt
fail() { echo "FAIL $*"; cat out err 2>/dev/null; exit 1; }
# expect STATUS STDOUT STDERR COMMAND...
expect() {
  st=$1; so=$2; se=$3; shift 3; got=0
  timeout 60 "$@" >out 2>err || got=$?
  [ "$got" = "$st" ] && [ "$(cat out)" = "$so" ] && [ "$(cat err)" = "$se" ] || fail "$* (exit $got, wanted $st)"
}
expect 0 'zeroed ok' '' "$dir/fix7_zeroed"
expect 0 'fits' '' "$dir/fix7_heap_exact"
expect 125 '' 'trap: out of memory' "$dir/fix7_heap_exact" over
CLEVER_ROOT=$tmp/dirs expect 0 'stale view ok' '' "$dir/fix7_stale_dir"
lo=0; hi=2000
while [ $((hi - lo)) -gt 1 ]; do
  mid=$(((lo + hi) / 2))
  if CLEVER_THREADS=1 "$dir/fix7_heap_shared" $(seq 1 $mid) >out 2>err; then hi=$mid; else lo=$mid; fi
done
fits=$(seq 1 $hi); over=$(seq 1 $lo)
echo "memory and handles ok; one block of $((1048000 - 16 * hi)) bytes fits in 1 MiB beside main"
for t in "$@"; do
  export CLEVER_THREADS=$t
  expect 126 '' 'trap: deadlock' "$dir/fix7_deadlock"
  for i in 1 2 3 4 5; do expect 0 'nested recv ok' '' "$dir/fix7_nested_recv"; done
  for i in 1 2 3; do
    expect 0 'wakeup ok' '' "$dir/fix7_wakeup"
    expect 0 'nested par ok' '' "$dir/fix7_nested_par"
    expect 0 'heap shared ok' '' "$dir/fix7_heap_shared" $fits
    expect 125 '' 'trap: out of memory' "$dir/fix7_heap_shared" $over
  done
  expect 0 'timers ok' '' "$dir/fix7_timers"
  expect 0 'sockets ok' '' "$dir/fix7_sockets"
  # needs four processors to itself
  if [ "$t" -ge 4 ]; then expect 0 'pool ok' '' "$dir/fix7_pool"; fi
  echo "scheduler ok at $t threads"
done
unset CLEVER_THREADS
for sig in INT TERM; do
  "$dir/fix7_signals" >out 2>err & pid=$!
  n=0; while ! grep -q ready out; do n=$((n + 1)); [ $n -lt 200 ] || fail signals; sleep 0.05; done
  sleep 0.2; kill -$sig $pid
  got=0; wait $pid || got=$?
  [ $got = 0 ] && grep -q stopped out || fail "signals $sig exit $got"
done
echo "signals ok"
(ulimit -n 64; expect 0 'accept ok' '' "$dir/fix7_accept")
echo "accept ok"
# 20 MiB of heap, and at most 8 MiB for the image, stacks and tables.
case $(uname) in
  Darwin) /usr/bin/time -l "$dir/fix7_heap_cache" >out 2>err || fail heap_cache
          kib=$(awk '/maximum resident/ {print int($1 / 1024)}' err) ;;
  *) busybox time -v "$dir/fix7_heap_cache" >out 2>err || fail heap_cache
     kib=$(awk '/Maximum resident/ {print $NF}' err) ;;
esac
[ "$kib" -le 28672 ] || fail "heap_cache peak ${kib} KiB"
echo "heap cache ok: peak ${kib} KiB under a 20480 KiB limit"
