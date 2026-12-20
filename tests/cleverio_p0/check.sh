#!/bin/sh
# check.sh DIR SUFFIX darwin|linux: run the P0 programs built by run.sh (POSIX sh: it also
# runs inside alpine). Prints one line per check; any failure exits 1.
set -eu
dir=$1 sfx=$2 os=$3
fail() { echo "FAIL: $*"; exit 1; }
# peak RSS in KiB of "$@" (stdout to $dir/.out when writable, else /tmp)
o=/tmp/cleverio_p0.$$.out
rss() {
  if [ "$os" = darwin ]; then
    /usr/bin/time -l "$@" >"$o" 2>"$o.t" || return $?
    awk '/maximum resident set size/ { print int($1 / 1024) }' "$o.t"
  else
    /usr/bin/time -f "%M" "$@" >"$o" 2>"$o.t" || return $?
    tail -1 "$o.t"
  fi
}
for t in 1 4; do
  export CLEVER_THREADS=$t
  # P0-1: 1.5M scopes per shape; RSS stays far below the 64 MiB heap
  for m in 0 1 2 3 4; do
    kb=$(rss "$dir/scope_stress$sfx" $m 1500000) || fail "scope_stress mode $m exit $? at ${t}T"
    grep -q SCOPE_STRESS_OK "$o" || fail "scope_stress mode $m at ${t}T: $(cat "$o")"
    [ "$kb" -lt 16384 ] || fail "scope_stress mode $m at ${t}T: ${kb} KiB RSS"
    echo "ok: ${t}T scope_stress mode $m: 1,500,000 iterations, exit 0, ${kb} KiB peak RSS"
  done
  # P0-2
  "$dir/timer_storm$sfx" 100000 >"$o" || fail "timer_storm exit $? at ${t}T"
  grep -q TIMER_STORM_OK "$o" || fail "timer_storm at ${t}T"
  if [ "$os" = linux ]; then
    "$dir/timer_storm$sfx" 100000 1000 >"$o" &
    pid=$!
    sleep 0.5
    fds=$(ls /proc/$pid/fd | wc -l)
    wait $pid || fail "timer_storm (1 s) exit at ${t}T"
    [ "$fds" -le 8 ] || fail "timer_storm: $fds descriptors open with 100,000 sleeps pending"
    echo "ok: ${t}T timer_storm: 100,000 concurrent sleeps, $fds descriptors open while pending"
  else
    echo "ok: ${t}T timer_storm: 100,000 concurrent sleeps"
  fi
  # P0-3
  "$dir/fd_aba$sfx" >"$o" || fail "fd_aba at ${t}T: $(cat "$o")"
  grep -q FD_ABA_OK "$o" || fail "fd_aba at ${t}T"
  echo "ok: ${t}T fd_aba: stale handle after close + descriptor reuse fails cleanly, new socket untouched"
  # P0-4
  "$dir/timed_wakes$sfx" 10000 2000 1000 >"$o" || fail "timed_wakes at ${t}T: $(cat "$o")"
  grep -q 'spurious=0' "$o" && grep -q WAKES_OK "$o" || fail "timed_wakes at ${t}T: $(cat "$o")"
  echo "ok: ${t}T timed_wakes: $(tr '\n' ' ' <"$o" | sed 's/ WAKES_OK.*//')"
  "$dir/timed_readers$sfx" 10000 2000 1000 >"$o" || fail "timed_readers at ${t}T: $(cat "$o")"
  grep -q TIMED_READERS_OK "$o" || fail "timed_readers at ${t}T"
  echo "ok: ${t}T recvWithTimeoutAsync: 10,000 idle + 1,000 hot readers"
done
rm -f "$o" "$o.t"
