#!/bin/bash
# Instrument the emitted borrower functions themselves. Darwin test host only.
set -euo pipefail
cd "$(dirname "$0")/../../.."
p=out/perf/asan
mkdir -p "$p"
c=${CLEVER:-.lake/build/bin/clever}
"$c" c tests/cases/view_alias.clvr --llvm --platform linux-arm64 -o "$p/views.ll"
cd "$p"
sed -E 's/aarch64-unknown-linux-gnu/arm64-apple-macos14.0/; /^define .* \{$/s/ \{$/ sanitize_address {/' views.ll >host.ll
# Separate translation units prevent constant-folding the input into mutRef.
cat >driver.ll <<'IR'
target triple = "arm64-apple-macos14.0"
declare i64 @mutRef(ptr, i64, i64, i64, i64, i64)
declare void @mutMut(ptr, i64, i64, i64, i64, i64)
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() sanitize_address {
entry:
  %base = call ptr @malloc(i64 65)
  %p = getelementptr i8, ptr %base, i64 1
  store <8 x i64> <i64 1,i64 2,i64 3,i64 4,i64 5,i64 6,i64 7,i64 8>, ptr %p, align 1
  %sum = call i64 @mutRef(ptr %p, i64 8, i64 0, i64 4, i64 4, i64 4)
  call void @mutMut(ptr %p, i64 8, i64 4, i64 4, i64 0, i64 4)
  %last = getelementptr i8, ptr %p, i64 56
  %v = load i64, ptr %last, align 1
  call void @free(ptr %base)
  %a = icmp ne i64 %sum, 26
  %b = icmp ne i64 %v, 12
  %bad = or i1 %a, %b
  %code = zext i1 %bad to i32
  ret i32 %code
}
IR
for f in driver host; do
  opt -passes='default<O3>,asan' "$f.ll" -o "$f.bc"
  llc -O3 -filetype=obj "$f.bc" -o "$f.o"
done
llvm-nm -u host.o | grep '__asan_report_'
rt=$(llvm-config --libdir)/clang/$(llvm-config --version | cut -d. -f1)/lib/darwin
xcrun ld -arch arm64 -platform_version macos 14.0 "$(xcrun --show-sdk-version)" \
  -syslibroot "$(xcrun --show-sdk-path)" -L"$rt" -rpath "$rt" \
  -lclang_rt.asan_osx_dynamic -lSystem driver.o host.o -o check
./check
echo 'PASS ASan unaligned disjoint subviews and exact boundary'
