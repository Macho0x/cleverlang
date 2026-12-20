#!/bin/bash
# Replay the release link with lld input tracing. Require byte-identical ELFs.
set -euo pipefail
cd "$(dirname "$0")/../.."
llvm=${CLEVER_CROSS_LLVM:-$(lean --print-prefix)}
ld=$llvm/bin/ld.lld
if [ ! -x "$ld" ]; then
  ld=$PWD/out/race/ld.lld
  ln -sf "$llvm/bin/ld64.lld" "$ld"
fi
for arch in arm64 x86_64; do
  name=$arch
  flags=()
  if [ "$arch" = arm64 ]; then name=aarch64; flags=(-mno-outline-atomics); fi
  dir=out/race/$arch
  for src in "$dir"/cleverlibc/*.c; do
    echo "$src"
    "$llvm/bin/clang" --target=$name-linux-gnu -ffreestanding -nostdinc -fno-builtin \
      -fno-stack-protector -fPIE -ffunction-sections -fdata-sections -fno-unwind-tables \
      -fno-asynchronous-unwind-tables -fno-math-errno -ffp-contract=off -DCLEVER_NO_HW \
      ${flags[@]+"${flags[@]}"} -nostdlib -nostartfiles -nodefaultlibs -static-pie -fuse-ld=lld \
      --ld-path="$ld" -Wl,--gc-sections,-z,noexecstack,-z,relro,-z,now,--no-dynamic-linker,-e,_start,--trace \
      -std=c11 -O3 -w "$src" -o "$dir/relinked" -Wl,-s > "$dir/inputs"
    cat "$dir/inputs"
    test "$(wc -l < "$dir/inputs")" -eq 1
    grep -q '\.o$' "$dir/inputs"
    cmp "$dir/relinked" "${src%.c}"
    echo "identical"
  done
done
