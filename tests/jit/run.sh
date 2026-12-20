#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
c=${CLEVER:-.lake/build/bin/clever}
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
printf 'fun main(io: Io, jit: Jit) {}\n' > "$t/unused.clvr"
printf 'fun main(io: Io) { io.out.printU64(1) }\n' > "$t/plain.clvr"
for f in "$t/unused.clvr" tests/jit/guard.clvr; do
  for backend in c llvm; do
    flags=()
    if [ "$backend" = llvm ]; then flags+=(--llvm --cleverlibc --platform linux-arm64); fi
    if "$c" c "$f" --exe --sandbox ${flags[@]+"${flags[@]}"} -o "$t/denied" > "$t/log" 2>&1; then
      echo "unexpected sandbox admission: $f ($backend)"; exit 1
    fi
    grep -F -- '--sandbox: main cannot receive Jit' "$t/log"
  done
done
case $(uname -s)-$(uname -m) in
  Darwin-arm64) platform=darwin-arm64 ;;
  Linux-aarch64) platform=linux-arm64 ;;
  Linux-x86_64) platform=linux-x86_64 ;;
  *) echo 'unsupported JIT target'; exit 1 ;;
esac
flags=(--exe --llvm --cleverlibc --platform "$platform")
"$c" c "$t/plain.clvr" "${flags[@]}" -o "$t/plain"
nm "$t/plain" > "$t/symbols"
if grep -E 'MAP_JIT|pthread_jit|sys_icache_invalidate|sigaction|sigaltstack|sysabi_jit|clever_jit' "$t/symbols"; then
  echo 'non-JIT executable contains JIT symbols'; exit 1
fi
"$c" c tests/jit/guard.clvr "${flags[@]}" --release -o "$t/guard"
"$t/guard"
echo "PASS $platform guarded JIT"
