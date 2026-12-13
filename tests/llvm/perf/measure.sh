#!/bin/sh
set -eu
uname -m
apk add --no-cache hyperfine zstd >/dev/null
hyperfine --version
cd /tmp
sh /src/llvm/fixture.sh
cp /data/* .
sha256sum book book.zst gsoc spec
impls="pr4 pr5 c musl"
if [ "${MODE:-bench}" = current ]; then impls="current pr5"; fi
for impl in $impls; do mkdir "$impl"; done
for f in fs_scan_walk mem_arena_stress clever-sum clever-find clever-rg json markdown zstd compress evm pq; do
  echo "workload $f"
  args=
  exe=$f
  case "$f" in
    clever-sum) args=" numbers.csv 3 , 4" ;;
    clever-find) args=" -j 1 -g '*.txt' corpus" ;;
    clever-rg) args=" -j 1 -n -g '*.txt' '^(ALPHA|BETA) [0-9]{3} end$' corpus" ;;
    compress) args=" l3"; exe=zstd ;;
  esac
  set --
  for impl in $impls; do
    cp "/binset/$impl/$exe" "$impl/$exe"
    echo "bytes $impl $f $(wc -c <"$impl/$exe")"
    timeout 60 sh -c "exec $impl/$exe$args" >"$impl.out"
    case "$f" in
      clever-find|clever-rg)
        sort "$impl.out" >sorted
        sort "${f#clever-}.want" >want
        cmp sorted want
        mv sorted "$impl.out" ;;
      clever-sum) cmp sum.want "$impl.out" ;;
      fs_scan_walk) test "$(cat "$impl.out")" = 6144 ;;
      mem_arena_stress) test "$(cat "$impl.out")" = 77476032 ;;
      zstd) cmp book "$impl.out" ;;
      compress) zstd -dc <"$impl.out" >unpacked; cmp book unpacked ;;
    esac
    sha256sum "$impl.out"
    if [ "$#" -eq 0 ]; then cp "$impl.out" expected; fi
    cmp expected "$impl.out"
    set -- "$@" "$impl/$exe$args"
  done
  hyperfine -N --warmup 3 --runs 15 --export-csv samples.csv "$@"
  cat samples.csv
done
