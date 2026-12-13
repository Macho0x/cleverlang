#!/bin/bash
# Usage after build.sh. Also run with unstripped siblings so nm can
# examine definitions even when the final ELF has no symbol table.
set -euo pipefail
cd "$(dirname "$0")/../.."
c=${CLEVER:-.lake/build/bin/clever}
bad='musl|glibc|libc\.so|clever_(io|sys|rt)\.c|clever_(heap|arena)\.h|pthread_|__libc_start|crt[1in]\.o'
for arch in arm64 x86_64; do
  dir=out/race/$arch/cleverlibc
  raw=out/race/$arch/symbols
  mkdir -p "$raw"
  for src in "$dir"/*.c; do
    bin=${src%.c}
    f=${bin##*/}
    "$c" c "tests/cleverlibc/$f.clvr" --exe --platform linux-$arch --cleverlibc -o "$raw/$f"
    file "$bin" | grep 'static-pie linked, stripped'
    llvm-readelf -h "$bin" | grep 'Type:.*DYN'
    llvm-readelf -lW "$bin" | grep GNU_RELRO
    llvm-readelf -lW "$bin" | grep 'GNU_STACK.* RW '
    llvm-readelf -d "$bin" | grep BIND_NOW
    llvm-readelf -d "$bin" | grep 'FLAGS_1.*PIE'
    ! grep -Ei "^[[:space:]]*#[[:space:]]*include|$bad" "$src" || exit 1
    llvm-readelf -d "$bin" >"$raw/$f.dynamic"
    llvm-readelf -l "$bin" >"$raw/$f.segments"
    ! grep -E 'NEEDED|INTERP|TEXTREL' "$raw/$f.dynamic" "$raw/$f.segments" || exit 1
    llvm-nm "$raw/$f" >"$raw/$f.nm"
    grep -E ' T _start$' "$raw/$f.nm"
    llvm-nm -u "$raw/$f" >"$raw/$f.undefined"
    test ! -s "$raw/$f.undefined"
    llvm-strings "$bin" "$raw/$f" >"$raw/$f.strings"
    ! grep -Ei "$bad" "$raw/$f.strings" "$raw/$f.nm" || exit 1
    llvm-objcopy -O binary "$raw/$f" "$raw/$f.load"
    llvm-objcopy -O binary "$bin" "$raw/$f.release"
    cmp "$raw/$f.load" "$raw/$f.release"
    echo "NEEDED=0 INTERP=0 undefined=0 forbidden=0 includes=0"
    shasum -a 256 "$bin"
  done
done
