#!/usr/bin/env bash
# SPEC-v3 §4.13: Fs.withMappedFile. mapfile.clvr over one generated tree on every host (native,
# native under ASan + UBSan and -DCLEVER_SIM, interpreter twice, wasm): the digests are computed
# here in Python, the rest follows from the program. Natively 70000 mappings one after the
# other (Linux allows 65530 at a time). mapfile_rt.c calls the runtime directly: descriptors
# and mappings on every error path, stale ids, threads (ASan + UBSan, TSan, -DCLEVER_SIM).
# mapscan.clvr: the mapped bytes equal what readAt gives. The trust report names the host
# assumption only for a program that maps on the C target. `--quick` (tests/io/run.sh, the
# fast tier) leaves out the second runs and sanitizer builds marked `full` below.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
CC=${CC:-clang}
OUT=$PWD/out/io/map
chmod -R u+rw "$OUT" 2>/dev/null || true
rm -rf "$OUT"
mkdir -p "$OUT"
export ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1
export TSAN_OPTIONS="halt_on_error=1 exitcode=66"
fail() { echo "io map: $*"; exit 1; }
full=1; [ "${1:-}" = --quick ] && full=0
hosts="native native-asan sim interp wasm"
[ $full = 1 ] && hosts="$hosts interp2 sim-asan"
tree() {  # tree <dir> [posix]: the files; with posix also entries only a real file system has
  python3 - "$@" <<'PY'
import os, sys
d = sys.argv[1]
os.makedirs(d + "/dir", exist_ok=True)
def gen(n, seed):
    out = bytearray()
    x = seed
    while len(out) < n:
        x = (x * 6364136223846793005 + 1442695040888963407) % 2**64
        out += (x >> 32).to_bytes(4, "little")
    return bytes(out[:n])
files = {"big.bin": gen(5 * 2**20 + 123, 1), "exact.bin": gen(131072, 2), "mid.bin": gen(100001, 3),
         "small.txt": b"hello mapped\n", "empty.bin": b"", "dir/inner.txt": b"inner"}
for name, data in files.items():
    with open(d + "/" + name, "wb") as f: f.write(data)
if len(sys.argv) > 2:
    os.mkfifo(d + "/fifo")
    os.symlink("small.txt", d + "/link.txt")
    os.symlink("nowhere", d + "/dangling")
    with open(d + "/noperm.bin", "wb") as f: f.write(b"secret")
    os.chmod(d + "/noperm.bin", 0)
PY
}
tree "$OUT/want"
python3 - "$OUT/want" > "$OUT/out.want" <<'PY'
import sys
d = sys.argv[1]
M = 2**64
rd = lambda n: open(d + "/" + n, "rb").read()
def digest(b):
    t, i = len(b), 0
    while i < len(b):
        if len(b) - i >= 8:
            t = (t * 31 + int.from_bytes(b[i:i + 8], "little")) % M
            i = len(b) if len(b) - i <= 64 else i + 64
        else:
            t = (t * 31 + b[i]) % M
            i += 1
    return t
for n in ["big.bin", "exact.bin", "mid.bin", "small.txt", "empty.bin", "dir/inner.txt"]: print(n, digest(rd(n)))
for n, a in [("dir", "failed"), ("absent.bin", "missing"), ("absent/inner", "missing"), ("small.txt/inner", "failed"),
             ("../small.txt", "failed"), ("", "failed")]: print(n, a)
mid, exact = rd("mid.bin"), rd("exact.bin")
print("empty 0")
print("nested", len(mid)); print("first", sum(mid[:100])); print("last", mid[-1])
print("par", sum(exact))
print("write while mapped 1111111")
print("mid.bin", digest(mid))
print("new.bin failed"); print("new.bin", digest(b"z"))
print("replaced", 100 + ord("z")); print("new.bin", digest(b"replaced"))
print("small.txt", digest(rd("small.txt")))
# the mid file's length, 1 for the missing file, 2 for the directory
print("reopened", len(mid) + 3)
PY
"$CLEVER" c tests/io/mapfile.clvr --exe --keep-c -o "$OUT/mapfile"
"$CLEVER" wasm tests/io/mapfile.clvr -o "$OUT/mapfile.wasm"
grep -q 'extern uint8_t \* clever_fs_map_view' "$OUT/mapfile.c" || fail "the native program does not map"
RT=(); [ -f runtime/clever_rt.c ] && RT=(runtime/clever_rt.c)
SAN="-fsanitize=address,undefined -fno-sanitize-recover=all"
"$CC" -std=c11 -O1 -g -w $SAN "$OUT/mapfile.c" "${RT[@]}" -o "$OUT/mapfile_asan" -lpthread
"$CC" -std=c11 -O2 -w -DCLEVER_SIM "$OUT/mapfile.c" "${RT[@]}" -o "$OUT/mapfile_sim" -lpthread
[ $full = 0 ] || "$CC" -std=c11 -O1 -g -w -DCLEVER_SIM $SAN "$OUT/mapfile.c" "${RT[@]}" -o "$OUT/mapfile_sim_asan" -lpthread
n=0
for h in $hosts; do
  d=$OUT/$h
  tree "$d"
  reps=3
  case $h in
    native) reps=70000; CLEVER_ROOT=$d "$OUT/mapfile" $reps > "$OUT/$h.out" ;;
    native-asan) CLEVER_ROOT=$d "$OUT/mapfile_asan" 500 > "$OUT/$h.out" ;;
    sim) CLEVER_ROOT=$d "$OUT/mapfile_sim" 500 > "$OUT/$h.out" ;;
    sim-asan) CLEVER_ROOT=$d "$OUT/mapfile_sim_asan" $reps > "$OUT/$h.out" ;;
    interp|interp2) "$CLEVER" run tests/io/mapfile.clvr main --root "$d" -- $reps < /dev/null > "$OUT/$h.out" ;;
    wasm) CLEVER_ROOT=$d "$NODE" tests/io/main.mjs "$OUT/mapfile.wasm" $reps < /dev/null > "$OUT/$h.out" ;;
  esac
  cmp -s "$OUT/out.want" "$OUT/$h.out" || { diff "$OUT/out.want" "$OUT/$h.out" | head -20; fail "mapfile ($h): output differs"; }
  diff -r "$OUT/want" "$d" > "$OUT/$h.diff" || { cat "$OUT/$h.diff"; fail "mapfile ($h): files differ"; }
  n=$((n + 1))
done
"$CLEVER" runtime "$OUT/runtime" >/dev/null
rt() {  # rt <name> <flags>: the runtime alone
  local name=$1; shift
  "$CC" -std=c11 -Wall -Wextra -Werror "$@" tests/io/mapfile_rt.c "$OUT/runtime/clever_io.c" -o "$OUT/rt_$name" -lpthread
  tree "$OUT/rt.$name" posix
  [ "$("$OUT/rt_$name" "$OUT/rt.$name")" = "mapfile_rt ok" ] || fail "mapfile_rt ($name)"
  chmod u+rw "$OUT/rt.$name/noperm.bin"
  n=$((n + 1))
}
rt asan -O1 -g $SAN
if [ $full = 1 ]; then
  rt asan-map -O1 -g $SAN -DCLV_MAP_MIN=0
  rt tsan -O1 -g -fsanitize=thread
  rt sim -O1 -g $SAN -DCLEVER_SIM
fi
"$CLEVER" c tests/io/mapscan.clvr --exe -o "$OUT/mapscan"
for f in big.bin exact.bin mid.bin empty.bin; do
  a=$(CLEVER_ROOT=$OUT/want "$OUT/mapscan" map $f 2 2> /dev/null)
  b=$(CLEVER_ROOT=$OUT/want "$OUT/mapscan" read $f 2 2> /dev/null)
  [ "$a" = "$b" ] || fail "mapscan $f: $a mapped, $b read"
done
"$CLEVER" trust tests/io/mapscan.clvr --no-env > "$OUT/trust.c"
"$CLEVER" trust tests/io/mapscan.clvr --no-env --target wasm > "$OUT/trust.wasm"
"$CLEVER" trust tests/io/wc.clvr --no-env > "$OUT/trust.none"
grep -q 'mapped files .*no other process writes it' "$OUT/trust.c" || fail "the trust report does not name the mapping"
! grep -q 'mapped files' "$OUT/trust.wasm" "$OUT/trust.none" || fail "a trust report names a mapping where there is none"
echo "io map: $n runs agree ($hosts; the runtime under sanitizers); 70000 mappings released"
