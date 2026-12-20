#!/bin/bash
set -euo pipefail
bin=$1
file "$bin" | grep 'Mach-O 64-bit executable arm64'
otool -L "$bin"
test "$(otool -L "$bin" | awk 'NR>1 {print $1}')" = /usr/lib/libSystem.B.dylib
if grep -E '^[[:space:]]*#[[:space:]]*include|clever_(io|sys|rt)\.c|clever_(heap|arena)\.h' "$bin.c"; then exit 1; fi
if nm -u "$bin" | grep -E ' _(malloc|calloc|realloc|free|memcpy|memmove|memset|bzero|strlen|memcmp)$'; then exit 1; fi
shasum -a 256 "$bin"
