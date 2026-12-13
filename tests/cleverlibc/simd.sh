#!/bin/bash
# Check the object before section GC removes any unused exports.
set -euo pipefail
cd "$(dirname "$0")/../.."
llvm=${CLEVER_CROSS_LLVM:-$(lean --print-prefix)}
for arch in arm64 x86_64; do
  name=$arch
  if [ "$arch" = arm64 ]; then name=aarch64; fi
  dir=out/race/$arch
  echo "$name"
  "$llvm/bin/clang" --target=$name-linux-gnu -std=c11 -w -O3 -ffreestanding -nostdinc \
    -fno-builtin -fno-stack-protector -fno-pie -ffunction-sections -DCLEVER_NO_HW \
    -c "$dir/cleverlibc/hello_args.c" -o "$dir/byte.o"
  llvm-nm "$dir/byte.o" >"$dir/byte.nm"
  for op in memcpy memmove memset memcmp strlen; do
    grep -E " T $op$" "$dir/byte.nm"
  done
  llvm-objdump -d --disassemble-symbols=memcpy "$dir/byte.o" | grep -E 'xmm|q[0-9]' | sed -n '1,8p'
done
