#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
p=out/perf
projects=${CLEVER_PROJECTS:-/Users/betterclever/projects/clever}
apps=${CLEVER_APPS:-$projects/native-lab/blood/release-git}
export CLEVER_TARGETS=${CLEVER_TARGETS:-"$PWD/out/targets"}
for a in json zstd markdown evm pq; do
  dir=$projects/clever-$a
  case "$a" in zstd) dir=$dir/zstd;; markdown|evm) dir=$dir/src;; esac
  mkdir -p "$p/src/$a"
  printf '[deps]\n%s = { path = "%s" }\n' "$a" "$dir" >"$p/src/$a/clever.toml"
  printf 'std = { path = "%s/lib/std" }\n' "$PWD" >>"$p/src/$a/clever.toml"
  cp "tests/llvm/perf/$a.clvr" "$p/src/$a/main.clvr"
done
failed=0
for impl in "$@"; do
  for arch in arm64 x86_64; do
    mkdir -p "$p/$arch/$impl"
    for a in json zstd markdown pq evm fs_scan_walk mem_arena_stress clever-sum clever-find clever-rg; do
      case "$a" in
        clever-*) src=$apps/$a/src/main.clvr ;;
        fs_scan_walk|mem_arena_stress) src=tests/cleverlibc/$a.clvr ;;
        *) src=$p/src/$a/main.clvr ;;
      esac
      dst="$p/$arch/$impl/$a"
      c=${CLEVER:-.lake/build/bin/clever}
      flags=(--cleverlibc)
      case "$impl" in
        pr4|pr5)
          if [ "$impl" = pr4 ]; then c=$p/before; fi
          flags+=(--llvm --keep-ll) ;;
        current) ;;
        # The unpatched AMD64 C scrubber faults on ML-KEM. Use the TLS
        # fix for this control on both architectures.
        c) if [ "$a" != pq ]; then c=$p/before; fi ;;
        musl) c=out/race/baseline; flags=(--no-cache) ;;
        *) exit 2 ;;
      esac
      echo "building $dst"
      if CLEVER_TRACE_EXEC=1 "$c" c "$src" --exe --platform "linux-$arch" --release "${flags[@]}" -o "$dst" >"$dst.log" 2>&1; then
        if [ "$impl" = musl ]; then llvm-strip -s "$dst"; fi
        if [ -e "$dst.ll" ]; then llvm-as "$dst.ll" -o /dev/null; fi
        echo "PASS $dst $(wc -c <"$dst")"
      else
        failed=1
        echo "FAIL $dst"
        tail -c 380 "$dst.log"
      fi
    done
  done
done
exit "$failed"
