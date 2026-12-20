#!/bin/sh
# Run inside Alpine, with the architecture directory mounted read-only at /t.
set -eu
cd /tmp
uname -m
grep nameserver /etc/resolv.conf
sh /src/tree.sh
test "$(find tree -type f | wc -l)" -eq 512
test "$(find tree -type l | wc -l)" -eq 3
echo 'fixture: 512 regular files, 3 links, 4 directories'
run() {
  expected=$1
  status=$2
  shift 2
  got=0
  timeout 15 "$@" >actual || got=$?
  echo "$* exit=$got"
  cat actual
  test "$status" = "$got"
  printf '%s\n' "$expected" >want
  cmp want actual
}
for impl in cleverlibc musl; do
  if [ ! -d "/t/$impl" ]; then continue; fi
  run 'race
astra' 17 /t/$impl/hello_args race
  run 77476032 0 /t/$impl/mem_arena_stress
  run 6144 0 /t/$impl/fs_scan_walk
  run pong 0 /t/$impl/net_tcp_epoll
done
run 'math ok, DNS race.test -> 127.0.0.1' 0 /t/cleverlibc/math_dns_check
for i in $(seq 1 10); do
  printf 'run %s ' "$i"
  run '5000050000
5000050000' 0 /t/cleverlibc/threads_par_race
done
# A separate run checks real kernel tasks before the process returns.
timeout 15 sh -ec '
  CLEVER_THREADS=8 /t/cleverlibc/threads_par_race >observed &
  pid=$!
  while kill -0 "$pid" 2>/dev/null; do
    set -- /proc/$pid/task/*
    if [ "$#" -eq 8 ]; then echo "kernel threads=$#"; wait "$pid"; exit 0; fi
  done
  exit 1'
cmp want observed
