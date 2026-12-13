#!/bin/bash
# Run the packaged std library and the raw ABI over the same tree on both hosts.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d "${TMPDIR:-/tmp}/clever-scan.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'chmod 700 "$work/tree/denied" 2>/dev/null || true; rm -rf "$work"' EXIT
mkdir -p "$work/tree/data/adir" "$work/tree/empty" "$work/home" "$work/tree/single" "$work/tree/denied" "$work/ro"
printf hello > "$work/tree/single/file"
printf secret > "$work/ro/secret"
ln -s "$work/ro" "$work/tree/escape"
chmod 000 "$work/tree/denied"
python3 - "$work/tree/data" <<'PY'
import sys
from pathlib import Path
root = Path(sys.argv[1])
for i in range(513):
    (root / ('a' + str(i) + '-λ' * 42)).write_bytes(b'abc')
(root / 'other').write_bytes(b'excluded')
(root / 'alink').symlink_to('other')
(root / 'broken').symlink_to('gone')
(root.parent / 'big').write_bytes(b'1234' * 32768)
PY
compiler=${CLEVER:-.lake/build/bin/clever}
export HOME="$work/home"
"$compiler" runtime "$work/runtime" >/dev/null
cmp lib/std/src/io/scan.clvr "$work/runtime/std/src/io/scan.clvr"
cmp runtime/clever_io.c "$work/runtime/clever_io.c"
cmp runtime/clever_sys.c "$work/runtime/clever_sys.c"
cmp lib/std/src/sys/scan.clvr "$work/runtime/std/src/sys/scan.clvr"
test -s "$work/runtime/clever_sys.inc"
export CLEVER_STD="$work/runtime/std"
if [[ $(id -u) != 0 ]]; then set -- denied; else set --; fi
for test in scan-fused scan-direct; do
  cp "tests/io/$test.clvr" "$work/$test.clvr"
  "$compiler" c "$work/$test.clvr" --require-noabort --exe -o "$work/$test"
  CLEVER_ROOT="$work/tree" "$work/$test" "$@" > "$work/native"
  "$compiler" run "$work/$test.clvr" main --interp=check --root "$work/tree" -- "$@" </dev/null > "$work/interp"
  diff -u "$work/native" "$work/interp"
  echo "ok $test: native and interpreter agree"
done
"$compiler" trust "$work/scan-direct.clvr" --target c --no-env > "$work/scan.trust"
for name in clever_fs_scan_read_names clever_fs_scan_read_slim clever_fs_scan_read_full clever_fs_scan_read_file ioCpuCount; do
  grep -q "privileged I/O.*$name" "$work/scan.trust"
done
for name in sysabi_cpus sysabi_transfer sysabi_dropFile sysabi_dirent; do
  grep -q "private platform calls.*$name" "$work/scan.trust"
done
if grep -q 'sysabi_socket' "$work/scan.trust"; then
  echo "unexpected socket call in scan trust report" >&2
  exit 1
fi
echo "ok scan trust: CPU, directory and file operations"
# Allow the host to read an extra directory. This must not expand an Fs
# view via an absolute symlink, even to a sandbox-approved path.
{ printf '@sandbox(read = ["%s"])\n' "$work/ro"; cat tests/io/scan-direct.clvr; } > "$work/sandbox.clvr"
"$compiler" c "$work/sandbox.clvr" --exe -o "$work/sandbox"
CLEVER_ROOT="$work/tree" "$work/sandbox" "$@" > "$work/confined"
diff -u "$work/native" "$work/confined"
echo "ok @sandbox(read): confined scan and file reads"
echo "streaming directory projections passed"
