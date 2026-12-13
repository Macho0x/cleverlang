#!/bin/bash
set -euo pipefail
export PATH="$PATH:/opt/homebrew/opt/llvm/bin:/opt/homebrew/opt/lld/bin"
cd "$(dirname "$0")/../.."
root=out/llvm
audit=$root/audit
printf 'opt\nllc\nld.lld\n' >"$audit/order"
: >"$audit/expected"
for arch in arm64 x86_64; do
  folder=$root/$arch/llvm
  case $arch in
    arm64) machine=aarch64; instruction='svc #0'; tls=tpidr_el0 ;;
    x86_64) machine=x86-64; instruction=syscall; tls='%fs:0' ;;
  esac
  test -z "$(find "$folder" "$audit/tmp" -name '*.c')"
  names=$(awk -v a="$arch" '$1=="compile" && $2==a {print $4}' "$root/llvm-final.log")
  for required in hello_args mem_arena_stress fs_scan_walk net_tcp_epoll threads_par_race math_dns_check clever-sum clever-find clever-rg; do
    grep -Fx "$required" <<<"$names" >/dev/null
  done
  for name in $names; do
    bin=$folder/$name
    cat "$audit/order" >>"$audit/expected"
    awk '$1=="exec" {n=split($2,a,"/");print a[n]}' "$bin.log" >"$audit/trace"
    cmp "$audit/order" "$audit/trace"
    test "$(wc -l <"$bin.log")" -eq 3
    grep -F 'opt -O3 ' "$bin.log" >/dev/null
    grep -F 'llc -O3 -mtriple=' "$bin.log" >/dev/null
    grep -F 'ld.lld --gc-sections -static -pie --no-dynamic-linker -z noexecstack -z relro -z now -e _start -s ' "$bin.log" >/dev/null
    if grep -Ei 'clang|\.c([[:space:]]|$)|\.a([[:space:]]|$)' "$bin.log"; then exit 1; fi
    if grep -E '#include|source_filename.*\.c"' "$bin.ll"; then exit 1; fi
    for pattern in 'define void @_start() naked' "$instruction" "$tls" 'load atomic' 'store atomic' cmpxchg 'atomicrmw add' 'atomicrmw xchg' 'getelementptr i8, ptr'; do
      grep -Fq "$pattern" "$bin.ll" || { echo "missing $pattern in $bin.ll"; exit 1; }
    done
    llvm-as "$bin.ll" -o /dev/null >"$bin.diagnostics" 2>&1
    test ! -s "$bin.diagnostics"
    file "$bin" | tee "$bin.file"
    grep -q "ELF .* $machine,.*static-pie linked, stripped" "$bin.file"
    llvm-readobj --dynamic-table "$bin" >"$bin.dynamic"
    llvm-readelf -hld "$bin" >"$bin.headers"
    grep -Eq 'Type:.*DYN' "$bin.headers"
    grep -q GNU_RELRO "$bin.headers"
    grep -q BIND_NOW "$bin.headers"
    grep -Eq 'FLAGS_1.*PIE' "$bin.headers"
    grep -Eq 'GNU_STACK .* RW ' "$bin.headers"
    if grep -E 'NEEDED|INTERP|TEXTREL' "$bin.headers" "$bin.dynamic"; then exit 1; fi
    # Verify the captured object reproduces the stripped artifact exactly.
    # Keep symbols on a second link for a meaningful nm check.
    flags=(--gc-sections -static -pie --no-dynamic-linker -z noexecstack -z relro -z now -e _start)
    ld.lld "${flags[@]}" -s "$bin.audit.o" -o "$audit/relink"
    cmp "$bin" "$audit/relink"
    ld.lld "${flags[@]}" "$bin.audit.o" -o "$bin.raw"
    llvm-nm -u "$bin.raw" >"$bin.undefined"
    test ! -s "$bin.undefined"
    llvm-nm "$bin.raw" >"$bin.symbols"
    grep -q ' T _start$' "$bin.symbols"
    llvm-strings "$bin" "$bin.raw" >"$bin.strings"
    if grep -Ei 'musl|glibc|libc\.so|crt[^ /]*\.o$|pthread_|clever_(io|sys|rt)\.c|clever_(heap|arena)\.h' "$bin.strings" "$bin.symbols" "$bin.ll"; then exit 1; fi
    echo "PASS llvm-as, static, NX, no NEEDED, no undefined or forbidden symbols, byte-identical relink"
    shasum -a 256 "$bin"
  done
done
cmp "$audit/expected" "$audit/events"
sort "$audit/events" | uniq -c
echo 'PASS zero C files and frontends'
