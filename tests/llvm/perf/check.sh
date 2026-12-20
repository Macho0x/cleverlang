#!/bin/bash
# Run after perf/build.sh pr5 and the main LLVM suite.
set -euo pipefail
cd "$(dirname "$0")/../../.."
p=out/perf
c=${CLEVER:-.lake/build/bin/clever}
for a in arm64 x86_64; do
  dst=$p/$a/check
  mkdir -p "$dst"
  for src in tests/llvm/features.clvr tests/cases/{adt_enum,view_alias,musttail_cycle,vec_lookup,vec_maskbits}.clvr; do
    path=$dst/$(basename "$src" .clvr)
    "$c" c "$src" --platform "linux-$a" --llvm -o "$path.ll"
    llvm-as "$path.ll" -o "$path.bc"
    opt -O3 "$path.bc" -o "$path.opt.bc"
    llc -O3 -filetype=obj "$path.opt.bc" -o "$path.o"
  done
  grep -Fq 'select i1' "$dst/features.ll"
  grep -Fq "call { i64, i1 } @llvm.uadd.with.overflow.i64" "$dst/features.ll"
  grep -Fq "mul i128" "$dst/features.ll"
  grep -Fq 'asm sideeffect ""' "$dst/features.ll"
  llvm-objdump -d --no-show-raw-insn --disassemble-symbols=pick "$dst/features.o" >"$dst/pick.asm"
  cat "$dst/pick.asm"
  grep -q '<pick>:' "$dst/pick.asm"
  if grep -E '[[:space:]](j[a-z]+|b|bl|br|b\.[a-z]+|cbn?z|tbn?z|callq?)[[:space:]]' "$dst/pick.asm"; then exit 1; fi
  grep -Fq 'musttail call cc 21 ' "$dst/musttail_cycle.ll"
  llvm-dis "$dst/musttail_cycle.bc" -o "$dst/tail.ll"
  grep -m1 'musttail call preserve_none' "$dst/tail.ll"
  grep -m1 '!range !{i8 ' "$dst/adt_enum.ll"
  for op in 'internal fastcc' 'ptr noalias align 1 readonly' '!alias.scope' '!noalias' \
            'llvm.experimental.noalias.scope.decl' 'getelementptr inbounds'; do
    grep -Fq "$op" "$dst/view_alias.ll"
  done
  b=$p/$a/pr5
  basic=out/llvm/$a/llvm
  if [ -n "${UNIFIED:-}" ]; then
    b=$UNIFIED/$a
    basic=$b/cleverlibc
  fi
  for op in 'writeonly' 'nonnull dereferenceable(' 'add nuw' ' nsw ' ' exact ' 'call void @llvm.assume' \
            'cold noinline noreturn nounwind' '!prof !' '!"branch_weights", i32 1, i32 2000' \
            '!range !{i64 '; do
    grep -Fq "$op" "$b/zstd.ll" || { echo "missing $op"; exit 1; }
  done
  grep -Fq 'private unnamed_addr constant' "$b/markdown.ll"
  grep -Fq 'getelementptr inbounds i8, ptr @app.d' "$b/markdown.ll"
  llvm-readelf -S "$b/markdown" |grep ' \.rodata '
  if [ "$a" = arm64 ]; then
    grep -Fq 'llvm.aarch64.neon.tbl4' "$dst/vec_lookup.ll"
    grep -Fq 'llvm.aarch64.neon.addp' "$dst/vec_maskbits.ll"
  else
    grep -Fq 'coldcc void @clv.trap' "$b/zstd.ll"
  fi
  grep -Fq '@clv.local' "$basic/mem_arena_stress.ll"
  if grep -Fq '@clv.local' "$basic/threads_par_race.ll"; then exit 1; fi
  plat=arm64
  if [ "$a" = x86_64 ]; then plat=amd64; fi
  "$c" c tests/llvm/perf/crypto.clvr --llvm --cleverlibc --exe --release --keep-ll --platform linux-$a -o "$dst/crypto"
  llvm-as "$dst/crypto.ll" -o /dev/null
  llvm-objdump -d --no-show-raw-insn "$dst/crypto" >"$dst/crypto.asm"
  grep -E '[[:space:]](aese|aesenc|pmull|pclmulqdq)[[:space:]]' "$dst/crypto.asm"
  docker run --rm --platform linux/$plat -v "$PWD/$dst:/t:ro" alpine:3.20 /t/crypto
  for f in json markdown zstd evm pq; do
    test "$(awk '$1=="exec"{n=split($2,p,"/");print p[n]}' "$b/$f.log" | xargs)" = 'opt llc ld.lld'
    test "$(wc -l <"$b/$f.log")" -eq 3
    llvm-as "$b/$f.ll" -o /dev/null >"$dst/$f.diagnostics" 2>&1
    test ! -s "$dst/$f.diagnostics"
    llvm-readelf -ld "$b/$f" >"$dst/$f.headers"
    if grep -E 'NEEDED|INTERP|TEXTREL' "$dst/$f.headers"; then exit 1; fi
    grep -q GNU_RELRO "$dst/$f.headers"
    grep -q PIE "$dst/$f.headers"
    shasum -a 256 "$b/$f"
  done
  echo "PASS $a metadata, conventions, constants, selection and heavy ELF checks"
done
