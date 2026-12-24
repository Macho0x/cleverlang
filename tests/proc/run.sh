#!/usr/bin/env bash
# `Proc` (Clever/Prelude/io.clvr): basic.clvs prints basic.want, built as a script through C,
# and as an executable through C and by direct LLVM with cleverlibc, with few descriptors to
# leak; no process outlives its time limit; under --sandbox the kernel starts none.
# PROC_LINUX="linux-arm64 linux-x86_64" also runs those cleverlibc builds in docker.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export CLEVER_CACHE="$tmp/cache"
ulimit -n 64
"$C" promote tests/proc/basic.clvs -o "$tmp/basic.clvr"
cat > "$tmp/denied.clvr" <<'EOF'
fun main(io: Io, proc: Proc) {
  val r = proc.run(b"/bin/echo", Buf<Bytes>())
  io.out.println(if (r == null) b"denied" else b"started")
}
EOF
same() { cmp -s "$2" "$tmp/$1.out" || { echo "proc: $1 differs:"; diff "$2" "$tmp/$1.out"; return 1; }; }
script() { "$C" script --native tests/proc/basic.clvs > "$tmp/script.out"; same script tests/proc/basic.want; }
exe() { # NAME FLAGS..
  local n=$1; shift
  "$C" c "$tmp/basic.clvr" --exe "$@" -o "$tmp/$n"
  "$tmp/$n" > "$tmp/$n.out"
  same "$n" tests/proc/basic.want
}
denied() { # NAME FLAGS..
  local n=$1; shift
  "$C" c "$tmp/denied.clvr" --exe --sandbox "$@" -o "$tmp/$n"
  "$tmp/$n" > "$tmp/$n.out"
  same "$n" <(echo denied)
}
linux() { # PLATFORM
  "$C" c "$tmp/basic.clvr" --exe --llvm --platform "$1" -o "$tmp/$1"
  docker run --rm --init --ulimit nofile=64 --platform "linux/$([[ $1 == *arm64 ]] && echo arm64 || echo amd64)" \
    -v "$tmp/$1:/basic:ro" "${PROC_IMAGE:-debian:stable-slim}" \
    sh -c 'command -v ps > /dev/null || { echo "proc: no ps in the image" >&2; exit 1; }; /basic' > "$tmp/$1.out"
  same "$1" tests/proc/basic.want
}
jobs=()
script & jobs+=($!)
exe c --via-c & jobs+=($!)
exe llvm --llvm & jobs+=($!)
denied sandbox_c --via-c & jobs+=($!)
denied sandbox_llvm --llvm & jobs+=($!)
for p in ${PROC_LINUX:-}; do linux "$p" & jobs+=($!); done
code=0
for j in "${jobs[@]}"; do wait "$j" || code=1; done
if ps -A -o args= | grep -E '^(/bin/)?sleep 8639[123]'; then echo "proc: a child outlived its time limit"; code=1; fi
[[ $code == 0 ]] || exit 1
echo "proc: script, C and cleverlibc print basic.want; nothing leaks or outlives its limit; --sandbox starts no process"
