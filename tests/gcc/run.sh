#!/usr/bin/env bash
# The generated C includes x86's <immintrin.h>, which both GCC and clang make include
# <stdlib.h> (through <mm_malloc.h>): next to it, a prototype of the program's own for a
# host function named `free` or `malloc` is an error ("conflicting types for 'free'").
# tests/gcc/simd_heap.clvr has 256- and 512-bit vectors, a Buf, a Map and such imports; a
# second program is the same without the heap (whose clever_heap.h includes <stdlib.h>).
#
# * each host import is declared under a private name bound to its symbol by an assembler
#   label, and the x86 headers are included with <mm_malloc.h> switched off;
# * both programs compile for x86-64, with and without AVX2 and with CLEVER_NO_HW, with
#   every x86-64 compiler there is: clang -arch x86_64 on a Mac, gcc and clang on x86-64
#   Linux ($GCC, $CC), and those of $CLEVER_X86_SSH, an ssh host (nothing is written there).
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
GCC=${GCC:-gcc}
OUT=out/gcc
rm -rf "$OUT"; mkdir -p "$OUT"
cp tests/gcc/simd_heap.clvr "$OUT/heap.clvr"
sed '/^\/\/HEAP/,/^\/\/END/d' tests/gcc/simd_heap.clvr > "$OUT/noheap.clvr"
fail=0
compilers=()
case "$(uname -s)-$(uname -m)" in
  Darwin-*) compilers+=("$CC -arch x86_64") ;;
  Linux-x86_64)
    compilers+=("$CC")
    if command -v "$GCC" >/dev/null; then compilers+=("$GCC"); fi ;;
esac
if [[ -n "${CLEVER_X86_SSH:-}" ]]; then
  compilers+=("ssh $CLEVER_X86_SSH gcc" "ssh $CLEVER_X86_SSH clang")
fi
n=0
for p in heap noheap; do
  "$CLEVER" c "$OUT/$p.clvr" --caps=host -o "$OUT/$p.c"
  for want in '#include <immintrin.h>' '#define _MM_MALLOC_H_INCLUDED' '#define __MM_MALLOC_H' \
      '__asm__(CLV_ASM_SYM("free"));' '__asm__(CLV_ASM_SYM("malloc"));'; do
    grep -qF -- "$want" "$OUT/$p.c" || { echo "FAIL $p.c lacks: $want"; fail=1; }
  done
  for cc in ${compilers[@]+"${compilers[@]}"}; do
    for flags in "" "-mavx2" "-DCLEVER_NO_HW"; do
      n=$((n + 1))
      # shellcheck disable=SC2086
      $cc -std=c11 -O2 -Wall -Wextra -Werror -Wno-psabi $flags -x c -c -o /dev/null - \
        < "$OUT/$p.c" > "$OUT/log" 2>&1 ||
        { echo "FAIL $p.c: $cc $flags"; grep -m3 'error' "$OUT/log" || tail -3 "$OUT/log"; fail=1; }
    done
  done
done
[[ $fail == 0 ]] || exit 1
echo "x86 SIMD, heap and host imports named free and malloc: $n compiles by ${#compilers[@]} x86-64 compilers: ok"
