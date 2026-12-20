#!/bin/bash
set -euo pipefail
export PATH="$PATH:/opt/homebrew/opt/llvm/bin:/opt/homebrew/opt/lld/bin"
cd "$(dirname "$0")/../.."
c=${CLEVER:-.lake/build/bin/clever}
for arch in arm64 x86_64; do
  dir=out/llvm/features/$arch
  mkdir -p "$dir"
  for src in tests/cases/{musttail_cycle,sec_*,vec_*,sgn_arith_128}.clvr; do
    f=$dir/$(basename "$src" .clvr)
    "$c" c "$src" --backend llvm --platform linux-$arch -o "$f.ll"
    llvm-as "$f.ll" -o "$f.bc"
    opt -O3 "$f.bc" -o "$f.opt.bc"
    llc -filetype=obj "$f.opt.bc" -o "$f.o"
    echo "$arch $src OK"
  done
  "$c" c tests/cases/eff_extern_variadic.clvr --backend llvm --platform linux-$arch --caps=host -o "$dir/host.ll"
  llvm-as "$dir/host.ll" -o /dev/null
  grep -Fq "call i64 (i32, ...) @tally_add" "$dir/host.ll"
  grep -Fq 'musttail call' "$dir/musttail_cycle.ll"
  grep -Fq 'asm sideeffect ""' "$dir/sec_basic.ll"
  grep -Fq 'select i1' "$dir/sec_basic.ll"
  grep -Fq 'llvm.vector.reduce.' "$dir/vec_reduce.ll"
  for pair in sec_basic:sel64 sec_tbl16:tblBoth; do
    sym=${pair#*:}
    llvm-objdump -d --no-show-raw-insn --disassemble-symbols="$sym" "$dir/${pair%:*}.o" >"$dir/$sym.asm"
    grep -q "<$sym>:" "$dir/$sym.asm"
    if grep -E '[[:space:]](j[a-z]+|b\.[a-z]+|cbn?z|tbn?z)[[:space:]]' "$dir/$sym.asm"; then exit 1; fi
    echo "$arch $sym branch check passed"
  done
  exe=$dir/kernel
  "$c" c tests/llvm/features.clvr --exe --platform linux-$arch --backend llvm \
    --cleverlibc --release --keep-ll -o "$exe"
  llvm-as "$exe.ll" -o /dev/null
  for op in 'musttail call' 'llvm.sadd.with.overflow.i64' 'mul i128' '@clv.divrem' 'fmul float' 'llvm.trap'; do
    grep -Fq "$op" "$exe.ll"
  done
  plat=arm64
  if [ "$arch" = x86_64 ]; then plat=amd64; fi
  docker run --rm --platform linux/$plat -v "$PWD/$dir:/t:ro" alpine:3.20 /t/kernel abc
  for bad in tests/cleverlibc/negative/*.clvr; do
    if "$c" c "$bad" --exe --platform linux-$arch --cleverlibc --llvm -o "$dir/bad" >"$dir/rejected" 2>&1; then
      echo "unexpected admission: $bad"; exit 1
    fi
    grep -Eq 'private platform symbol|private to the compiler-embedded sys unit' "$dir/rejected"
  done
  echo "$arch private platform access rejected"
done
