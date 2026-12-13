#!/usr/bin/env bash
# C runtime security, alignment, overflow, sequential-build, and sanitizer stress suite.
# Runs cleanly under BOTH ASan+UBSan and TSan.
set -euo pipefail
cd "$(dirname "$0")/../.."
CC=${CC:-clang}
OUT=out/runtime-tests
mkdir -p "$OUT"

export ASAN_OPTIONS="detect_leaks=0:halt_on_error=1"
# LeakSanitizer under ASan is Linux-only (Apple clang's ASan aborts on detect_leaks=1);
# on macOS, leak checking runs below via `/usr/bin/leaks --atExit` on the non-ASan builds.
if [[ $(uname -s) == Linux ]]; then LEAKS=1; else LEAKS=0; fi
run_leaks() {
  if [[ $(uname -s) == Darwin ]]; then
    leaks -quiet --atExit -- "$@"
  else
    "$@"
  fi
}
export UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1"
export TSAN_OPTIONS="halt_on_error=1 exitcode=66"

"${CLEVER:-.lake/build/bin/clever}" runtime "$OUT/runtime" >/dev/null
WFLAGS=(-std=c11 -Wall -Wextra -Werror -I"$OUT/runtime")
ASAN_FLAGS=(-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all)
TSAN_FLAGS=(-O1 -g -fsanitize=thread)

"$CC" "${WFLAGS[@]}" "${ASAN_FLAGS[@]}" tests/io/sys_records.c -o "$OUT/records" -lpthread
"$OUT/records"

echo "== 1. test_runtime (ASan + UBSan)"
"$CC" "${WFLAGS[@]}" "${ASAN_FLAGS[@]}" \
  tests/runtime/test_runtime.c runtime/clever_io.c runtime/clever_rt.c \
  -o "$OUT/test_runtime_asan" -lpthread
CLEVER_THREADS=4 "$OUT/test_runtime_asan"
# paths of several components through the component walk alone (no O_NOFOLLOW_ANY / openat2)
CLEVER_FS_WALK=1 CLEVER_THREADS=4 "$OUT/test_runtime_asan"

echo "== 2. test_runtime (TSan)"
"$CC" "${WFLAGS[@]}" "${TSAN_FLAGS[@]}" \
  tests/runtime/test_runtime.c runtime/clever_io.c runtime/clever_rt.c \
  -o "$OUT/test_runtime_tsan" -lpthread
CLEVER_THREADS=4 "$OUT/test_runtime_tsan"

echo "== 3. test_heap STD + POISON + MAX + HOST (ASan + LSan + UBSan)"
"$CC" "${WFLAGS[@]}" "${ASAN_FLAGS[@]}" -DTEST_MODE_STD -DCLEVER_HEAP_POISON \
  tests/runtime/test_heap.c -o "$OUT/test_heap_std_asan"
ASAN_OPTIONS="detect_leaks=$LEAKS:halt_on_error=1" "$OUT/test_heap_std_asan"

"$CC" "${WFLAGS[@]}" -O2 -DTEST_MODE_STD -DCLEVER_HEAP_POISON \
  tests/runtime/test_heap.c -o "$OUT/test_heap_std_slab"
run_leaks "$OUT/test_heap_std_slab"

"$CC" "${WFLAGS[@]}" "${ASAN_FLAGS[@]}" -DTEST_MODE_MAX \
  tests/runtime/test_heap.c -o "$OUT/test_heap_max_asan"
ASAN_OPTIONS="detect_leaks=$LEAKS:halt_on_error=1" "$OUT/test_heap_max_asan"

"$CC" "${WFLAGS[@]}" -O1 -g -fsanitize=undefined -fno-sanitize-recover=all -DTEST_MODE_MAX \
  tests/runtime/test_heap.c -o "$OUT/test_heap_max_ubsan_slab"
run_leaks "$OUT/test_heap_max_ubsan_slab"

"$CC" "${WFLAGS[@]}" "${ASAN_FLAGS[@]}" -DTEST_MODE_HOST \
  tests/runtime/test_heap.c -o "$OUT/test_heap_host_asan" -lpthread
ASAN_OPTIONS="detect_leaks=$LEAKS:halt_on_error=1" "$OUT/test_heap_host_asan"

if [[ $(uname -s) == Darwin ]]; then
  "$CC" "${WFLAGS[@]}" -O2 -DTEST_MODE_HOST \
    tests/runtime/test_heap.c -o "$OUT/test_heap_host_opt" -lpthread
  run_leaks "$OUT/test_heap_host_opt"
fi

echo "== 4. test_heap HOST (TSan)"
"$CC" "${WFLAGS[@]}" "${TSAN_FLAGS[@]}" -DTEST_MODE_HOST \
  tests/runtime/test_heap.c -o "$OUT/test_heap_host_tsan" -lpthread
"$OUT/test_heap_host_tsan"

echo "== 5. test_seq (-DCLEVER_RT_SEQUENTIAL, no -lpthread, ASan+LSan+UBSan & -O2)"
"$CC" "${WFLAGS[@]}" "${ASAN_FLAGS[@]}" -DCLEVER_RT_SEQUENTIAL \
  tests/runtime/test_seq.c runtime/clever_rt.c -o "$OUT/test_seq_asan"
ASAN_OPTIONS="detect_leaks=$LEAKS:halt_on_error=1" "$OUT/test_seq_asan"
"$CC" "${WFLAGS[@]}" -O2 -DCLEVER_RT_SEQUENTIAL \
  tests/runtime/test_seq.c runtime/clever_rt.c -o "$OUT/test_seq_opt"
run_leaks "$OUT/test_seq_opt"

echo "== 6. clever_prof.c (CLEVER_PROF_HZ=1 + ASan+UBSan)"
cat > "$OUT/prof_driver.c" <<'C'
#include "runtime/clever_prof.h"
#include <stdint.h>
int main(void) {
  clv_prof_begin();
  volatile uint64_t s = 0;
  for (uint64_t i = 0; i < 2000000; i++) s += i;
  clv_prof_end();
  return s == 0 ? 1 : 0;
}
C
"$CC" "${WFLAGS[@]}" "${ASAN_FLAGS[@]}" -I. \
  "$OUT/prof_driver.c" runtime/clever_prof.c -o "$OUT/test_prof_asan" -ldl
CLEVER_PROF_OUT="$OUT/prof_hz1.json" CLEVER_PROF_HZ=1 "$OUT/test_prof_asan"
grep -q '"hz": 1' "$OUT/prof_hz1.json"
echo "test_prof (HZ=1): ALL OK"

echo "ALL RUNTIME HARDENING TESTS PASSED"
