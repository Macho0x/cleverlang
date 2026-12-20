#!/bin/bash
# Independently interpose on tool discovery and cross-check the driver's trace.
set -euo pipefail
export PATH="$PATH:/opt/homebrew/opt/llvm/bin:/opt/homebrew/opt/lld/bin"
cd "$(dirname "$0")/../.."
export AUDIT="$PWD/out/llvm/audit"
mkdir -p "$AUDIT/bin" "$AUDIT/tmp"
: >"$AUDIT/events"
for tool in opt llc ld.lld; do
  real=$(command -v "$tool")
  printf '#!/bin/sh\nset -eu\nreal="%s"\n' "$real" >"$AUDIT/bin/$tool"
  cat >>"$AUDIT/bin/$tool" <<'SH'
name=$(basename "$0")
echo "$name" >>"$AUDIT/events"
find "$TMPDIR" -name '*.c' >>"$AUDIT/events"
if [ "$name" = ld.lld ]; then
  for last do
    case "$last" in *.o) obj=$last ;; esac
  done
  cp "$obj" "$last.audit.o"
fi
exec "$real" "$@"
SH
done
for tool in clang clang++ cc gcc c++; do
  printf '#!/bin/sh\necho "FORBIDDEN $0 $*" >>"$AUDIT/events"\nexit 99\n' >"$AUDIT/bin/$tool"
done
chmod +x "$AUDIT"/bin/*
(
  export PATH="$AUDIT/bin:$PATH" TMPDIR="$AUDIT/tmp" CC="$AUDIT/bin/clang" CLEVER_CC="$AUDIT/bin/clang"
  python3 tests/llvm/build.py llvm
) | tee out/llvm/llvm-final.log
bash tests/llvm/audit.sh
