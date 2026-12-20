#!/bin/sh
set -eu
uname -m
apk add --no-cache hyperfine >/dev/null
hyperfine --version
cd /tmp
sh /src/llvm/fixture.sh
for impl in llvm c musl; do mkdir "$impl"; done
for f in hello_args mem_arena_stress fs_scan_walk net_tcp_epoll clever-sum clever-find clever-rg; do
  opts=
  args=
  case "$f" in
    hello_args) args=" race"; opts=-i ;;
    clever-sum) args=" numbers.csv 3 , 4" ;;
    clever-find) args=" -j 1 -g '*.txt' corpus" ;;
    clever-rg) args=" -j 1 -n -g '*.txt' '^(ALPHA|BETA) [0-9]{3} end$' corpus" ;;
  esac
  for impl in llvm c musl; do
    cp "/binset/$impl/$f" "$impl/$f"
    echo "bytes $impl $f $(wc -c <"$impl/$f")"
    if [ "$f" = hello_args ]; then
      rc=0
      "$impl/$f" race >answer || rc=$?
      test "$rc" = 17
      printf 'race\nastra\n' >want
      cmp want answer
    fi
  done
  hyperfine -N $opts --warmup 3 --runs 15 --export-csv samples.csv \
    "llvm/$f$args" "c/$f$args" "musl/$f$args"
  cat samples.csv
done
