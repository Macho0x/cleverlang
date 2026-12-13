#!/bin/sh
# Pack the CleverLang toolchain for this platform: one directory, one archive.
#   tools/release/pack.sh [CLEVERC_DIR] [OUT_DIR]
#   INSTALLER_DIR=../clever-install tools/release/pack.sh ...   also builds clever-install
#
#   clever-VERSION-PLATFORM/
#     bin/clever          the Lean compiler and trust root (check, prove, run, build, ...)
#     bin/cleverc         the self-hosted compiler's driver
#     bin/cleverc-core    the self-hosted compiler (CleverLang compiled to native code)
#     bin/cadical         the SAT solver of `proof by bv` (CaDiCaL, MIT, as Lean ships it)
#     lib/std/            the standard library: one version per toolchain (SPEC-v3 §8.1)
#     lib/runtime/        the C runtime
#     lib/prelude/        the intrinsic prelude, as source (cleverc --prelude)
#     lib/tools/          proof_audit.lean (`clever prove --verify`)
#     lib/cleverc.wasm    cleverc for the package registry and the browser
#     lib/targets/P/      the target packs of `--platform P` (musl, compiler-rt builtins), and
#     lib/targets/clang/  clang's headers for them, from TARGETS_DIR (default out/targets;
#                         tools/cross/build-linux-targets.sh)
#     toolchain.toml      what is in it, with hashes
#
# Writes OUT_DIR/clever-PLATFORM.tar.gz (+ .sha256: `HASH SIZE TOP`), the archive install.sh
# installs, and a copy named with the version. With INSTALLER_DIR (the clever-install
# package) it also writes OUT_DIR/clever-install-PLATFORM (+ .sha256), built by this
# toolchain's clever with its kernel sandbox (`@sandbox`). `bin/clever` must be built (`lake build clever`); cleverc's
# core and wasm come from CLEVERC_DIR (out/stage2 or out/dev, out/wasm).
set -eu
here=$(cd "$(dirname "$0")/../.." && pwd)
CC_DIR=$(cd "${1:-$(dirname "$here")/cleverc}" && pwd)
OUT=${2:-$here/out/release}

case "$(uname -s):$(uname -m)" in
  Darwin:arm64) platform=darwin-arm64 ;;
  Linux:x86_64) platform=linux-x86_64 ;;
  Linux:aarch64|Linux:arm64) platform=linux-arm64 ;;
  *) echo "pack: unsupported platform $(uname -s) $(uname -m)" >&2; exit 2 ;;
esac
version=$(sed -n 's/^def version : String := "\(.*\)"$/\1/p' "$here/Clever/Toolchain.lean")
[ -n "$version" ] || { echo "pack: no version in Clever/Toolchain.lean" >&2; exit 2; }

clever=$here/.lake/build/bin/clever
[ -x "$clever" ] || { echo "pack: build it first: lake build clever" >&2; exit 2; }
core=$CC_DIR/out/stage2/cleverc-core
[ -x "$core" ] || core=$CC_DIR/out/dev/cleverc-core
[ -x "$core" ] || { echo "pack: no cleverc core in $CC_DIR/out/{stage2,dev}" >&2; exit 2; }
wasm=$CC_DIR/out/wasm/cleverc.wasm
[ -f "$wasm" ] || { echo "pack: no $wasm (wasm/build.sh in cleverc)" >&2; exit 2; }

name=clever-$version-$platform
mkdir -p "$OUT"
stage=$(mktemp -d "$OUT/.stage.XXXXXX")
trap 'rm -rf "$stage"' 0
T=$stage/$name
mkdir -p "$T/bin" "$T/lib/std" "$T/lib/runtime" "$T/lib/prelude" "$T/lib/tools"

cp "$clever" "$T/bin/clever"
cp "$core" "$T/bin/cleverc-core"
cp "$CC_DIR/bin/cleverc" "$T/bin/cleverc"
strip -x "$T/bin/clever" "$T/bin/cleverc-core" 2>/dev/null || true
chmod 755 "$T/bin/"*
cp "$here/lib/std/clever.toml" "$T/lib/std/"
cp -R "$here/lib/std/src" "$T/lib/std/src"
cp "$here"/runtime/* "$T/lib/runtime/"
cp "$here"/Clever/Prelude/*.clvr "$T/lib/prelude/"
cp "$here/tools/proof_audit.lean" "$T/lib/tools/"
cp "$wasm" "$T/lib/cleverc.wasm"
# the target packs of `--platform` (Clever/Cross.lean): both Linux targets and clang's
# headers, from tools/cross/build-linux-targets.sh (pinned: the same bytes from any machine,
# so packs built on one machine serve every platform's toolchain)
targets=${TARGETS_DIR:-$here/out/targets}
for d in clang linux-x86_64 linux-arm64; do
  [ -f "$targets/$d/target.toml" ] || [ -f "$targets/$d/include/stddef.h" ] ||
    { echo "pack: no $targets/$d: tools/cross/build-linux-targets.sh $targets (or TARGETS_DIR)" >&2; exit 2; }
  mkdir -p "$T/lib/targets"
  cp -R "$targets/$d" "$T/lib/targets/$d"
done
# the SAT solver of `proof by bv` (CaDiCaL, MIT): the one Lean ships, or CADICAL
cad=${CADICAL:-$(lean --print-prefix 2>/dev/null)/bin/cadical}
[ -x "$cad" ] || { echo "pack: no cadical (set CADICAL, or put lean on PATH)" >&2; exit 2; }
cp "$cad" "$T/bin/cadical"
mkdir -p "$T/lib/licenses"
printf '%s\n' "bin/cadical is CaDiCaL $("$cad" --version) by Armin Biere and contributors," \
  "MIT License, https://github.com/arminbiere/cadical, as distributed with Lean 4." > "$T/lib/licenses/cadical.txt"
# On Linux, Lean's cadical links libc++, libc++abi and libunwind from ../lib (its RUNPATH):
# ship the copies Lean ships beside it, as plain files, in the toolchain's lib/.
if [ "$(uname -s)" = Linux ]; then
  for l in libc++.so.1 libc++abi.so.1 libunwind.so.1; do
    [ -e "$(dirname "$cad")/../lib/$l" ] || { echo "pack: no $l beside $cad" >&2; exit 2; }
    cp -L "$(dirname "$cad")/../lib/$l" "$T/lib/$l"
  done
  printf '%s
' "lib/libc++.so.1, lib/libc++abi.so.1 and lib/libunwind.so.1 (for bin/cadical) are LLVM's," \
    "Apache License 2.0 with LLVM Exceptions, https://llvm.org/LICENSE.txt, as distributed with Lean 4." \
    > "$T/lib/licenses/llvm-runtimes.txt"
  # on ARM64 it also needs libatomic (GCC's outlined atomics), which a minimal system lacks
  if [ -e "$(dirname "$cad")/../lib/libatomic.so.1" ]; then
    cp -L "$(dirname "$cad")/../lib/libatomic.so.1" "$T/lib/libatomic.so.1"
    printf '%s\n' "lib/libatomic.so.1 (for bin/cadical) is GCC's, GPL 3 with the GCC Runtime Library Exception," \
      "https://www.gnu.org/licenses/gcc-exception-3.1.html, as distributed with Lean 4." \
      > "$T/lib/licenses/libatomic.txt"
  fi
  # every library cadical and those libraries need is glibc's or in lib/ (libc++ is the one
  # that needs libatomic), so a machine with nothing else installed runs it
  for f in "$T/bin/cadical" "$T"/lib/*.so.*; do
    objdump -p "$f" | awk '/NEEDED/ { print $2 }' | while read -r l; do
      case "$l" in libc.so.*|libm.so.*|libpthread.so.*|libdl.so.*|librt.so.*|ld-linux*) continue ;; esac
      [ -e "$T/lib/$l" ] || { echo "pack: ${f#"$T"/} needs $l, which is not in lib/" >&2; exit 2; }
    done || exit 2
  done
fi
cp "$here/LICENSE" "$here/NOTICE" "$T/"

# The compiler embeds std and the runtime (include_str, which Lake does not track): what it
# embeds must be what this toolchain ships.
emb=$stage/embedded
"$T/bin/clever" runtime "$emb" > /dev/null
(cd "$emb/std" && find . -type f | sort) | while read -r rel; do
  rel=${rel#./}
  cmp -s "$emb/std/$rel" "$T/lib/std/$rel" || { echo "pack: bin/clever embeds a different std/$rel: rebuild it (touch the module that include_str's it)" >&2; exit 1; }
done
(cd "$T/lib/std" && find . -type f | sort) | while read -r rel; do
  rel=${rel#./}
  [ -f "$emb/std/$rel" ] || { echo "pack: bin/clever does not embed std/$rel: update Clever/Cli/Runtime.lean" >&2; exit 1; }
done
# The private I/O implementation is generated for this platform by the compiler.
cp "$emb/clever_sys.inc" "$T/lib/runtime/"
for f in "$emb"/*; do
  [ -f "$f" ] || continue
  cmp -s "$f" "$T/lib/runtime/$(basename "$f")" || { echo "pack: bin/clever embeds a different runtime/$(basename "$f"): rebuild it" >&2; exit 1; }
done

# the content hash of a package directory, as `clever` pins dependencies (Pkg.Load.contentHash)
pkghash() {
  python3 - "$1" <<'PY'
import hashlib, os, sys
d = sys.argv[1]
names = []
src = os.path.join(d, 'src')
if os.path.isdir(src) and not any(n.endswith(('.clvr', '.clv')) for n in os.listdir(d)):
    if os.path.isfile(os.path.join(d, 'clever.toml')):
        names.append('clever.toml')
    for root, dirs, files in os.walk(src):
        dirs[:] = sorted(x for x in dirs if not os.path.isfile(os.path.join(root, x, 'clever.toml')))
        for f in sorted(files):
            if f.endswith(('.clvr', '.clv')):
                names.append(os.path.relpath(os.path.join(root, f), d).replace(os.sep, '/'))
else:
    names = [n for n in os.listdir(d) if n.endswith(('.clvr', '.clv')) or n == 'clever.toml']
names = sorted(names)
buf = b''
for n in names:
    b = open(os.path.join(d, n), 'rb').read()
    buf += n.encode() + b'\0' + str(len(b)).encode() + b'\0' + b
print('sha256:' + hashlib.sha256(buf).hexdigest())
PY
}
sha() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1; }
rev() { r=$(git -C "$1" rev-parse --short HEAD 2>/dev/null || echo unknown); git -C "$1" status --porcelain 2>/dev/null | grep -q . && r="$r+dirty"; printf '%s' "$r"; }

std_hash=$(pkghash "$T/lib/std")
cat > "$T/toolchain.toml" <<EOF
# The CleverLang toolchain (tools/release/pack.sh). \`clever --version\` reads it.
version = "$version"
platform = "$platform"
build = "cleverlang $(rev "$here"), cleverc $(rev "$CC_DIR"), $(date -u +%Y-%m-%d)"
std = "$std_hash"
# the Lean that clever prove runs (lean-toolchain); install.sh finds it in elan's toolchains or installs it with elan
lean = "$(sed -n 's|^leanprover/lean4:||p' "$here/lean-toolchain")"

[sha256]
clever = "$(sha "$T/bin/clever")"
cleverc-core = "$(sha "$T/bin/cleverc-core")"
cleverc-wasm = "$(sha "$T/lib/cleverc.wasm")"
EOF

v=$("$T/bin/clever" --version)
case "$v" in "clever $version"*) ;; *) echo "pack: bin/clever --version says: $v" >&2; exit 1 ;; esac

# deterministic member order, no owner names
archive=clever-$platform.tar.gz
(cd "$stage" && find "$name" -print | LC_ALL=C sort > "$stage/members" && \
  COPYFILE_DISABLE=1 tar -czf "$OUT/$archive" --no-recursion -T "$stage/members" 2>/dev/null || \
  COPYFILE_DISABLE=1 tar -czf "$OUT/$archive" "$name")
printf '%s %s %s\n' "$(sha "$OUT/$archive")" "$(wc -c < "$OUT/$archive" | tr -d ' ')" "$name" > "$OUT/$archive.sha256"
cp "$OUT/$archive" "$OUT/$name.tar.gz"
cp "$OUT/$archive.sha256" "$OUT/$name.tar.gz.sha256"
echo "$v"
echo "$OUT/$archive  $(wc -c < "$OUT/$archive" | tr -d ' ') bytes  sha256 $(cat "$OUT/$archive.sha256")"
echo "std $std_hash  cleverc.wasm $(sha "$T/lib/cleverc.wasm")"

if [ -n "${INSTALLER_DIR:-}" ]; then
  ib=$(cd "$INSTALLER_DIR" && "$T/bin/clever" build . --release --no-lock > /dev/null && pwd)/build/clever-install
  [ -x "$ib" ] || { echo "pack: no clever-install built in $INSTALLER_DIR" >&2; exit 1; }
  grep -q "not running without the kernel sandbox" "$ib" || { echo "pack: clever-install has no kernel sandbox" >&2; exit 1; }
  cp "$ib" "$OUT/clever-install-$platform"
  strip -x "$OUT/clever-install-$platform" 2>/dev/null || true
  sha "$OUT/clever-install-$platform" > "$OUT/clever-install-$platform.sha256"
  echo "$OUT/clever-install-$platform  $(wc -c < "$OUT/clever-install-$platform" | tr -d ' ') bytes  sha256 $(cat "$OUT/clever-install-$platform.sha256")"
fi
