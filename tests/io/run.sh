#!/usr/bin/env bash
# SPEC-v3 §4.4, §4.5: programs with `main(io: Io)`. Each tests/io/NAME.clvr with NAME.in runs
# in the interpreter (`clever run F main`), as a native executable (`clever c F --exe`) and
# as wasm (`clever wasm F`, tests/io/main.mjs as the host); standard output and standard
# error must equal NAME.out and NAME.err, written by hand from the program's rules (the
# commands of ledger.in are worked through in ledger.clvr's comment; the last total is
# 150 + (2^64 - 1) truncated to 64 bits, 149). oracles.clvr runs with a fixed clock and seed,
# its expected lines computed here by a Python SplitMix64. ledger.clvr is also built with
# `--caps=host` against ledger_host.c, and its transfer law is proven (`clever prove`).
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
OUT=out/io
mkdir -p "$OUT"
n=0
same() {  # same <what> <name> <stdout file> <stderr file>
  if ! cmp -s "tests/io/$2.out" "$3" || ! cmp -s "tests/io/$2.err" "$4"; then
    echo "io: $2 ($1) differs:"; diff "tests/io/$2.out" "$3" | head; diff "tests/io/$2.err" "$4" | head; exit 1
  fi
  n=$((n + 1))
}
for in in tests/io/*.in; do
  name=$(basename "$in" .in)
  src=tests/io/$name.clvr
  "$CLEVER" run "$src" main < "$in" > "$OUT/$name.i.out" 2> "$OUT/$name.i.err"
  same interp "$name" "$OUT/$name.i.out" "$OUT/$name.i.err"
  "$CLEVER" c "$src" --exe -o "$OUT/$name"
  "$OUT/$name" < "$in" > "$OUT/$name.c.out" 2> "$OUT/$name.c.err"
  same "native" "$name" "$OUT/$name.c.out" "$OUT/$name.c.err"
  "$CLEVER" wasm "$src" -o "$OUT/$name.wasm"
  "$NODE" tests/io/main.mjs "$OUT/$name.wasm" < "$in" > "$OUT/$name.w.out" 2> "$OUT/$name.w.err"
  same "wasm" "$name" "$OUT/$name.w.out" "$OUT/$name.w.err"
done
# the storage of ledger.clvr as the host's
"$CLEVER" c tests/io/ledger.clvr --exe --caps=host --link tests/io/ledger_host.c -o "$OUT/ledger-host"
"$OUT/ledger-host" < tests/io/ledger.in > "$OUT/ledger.h.out" 2> "$OUT/ledger.h.err"
same "native, --caps=host" ledger "$OUT/ledger.h.out" "$OUT/ledger.h.err"
# the oracles with a fixed clock and seed
python3 - > "$OUT/oracles.want" <<'PY'
M = 2**64
def splitmix(seed, n):
    z = (seed + (n + 1) * 0x9E3779B97F4A7C15) % M
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) % M
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) % M
    return z ^ (z >> 31)
print(1000); print(1)
for n in range(3): print(splitmix(7, n))
PY
"$CLEVER" run tests/io/oracles.clvr main --clock 1000 --seed 7 < /dev/null > "$OUT/oracles.i"
"$CLEVER" c tests/io/oracles.clvr --exe -o "$OUT/oracles"
CLEVER_CLOCK=1000 CLEVER_SEED=7 "$OUT/oracles" > "$OUT/oracles.c"
"$CLEVER" wasm tests/io/oracles.clvr -o "$OUT/oracles.wasm"
CLEVER_CLOCK=1000 CLEVER_SEED=7 "$NODE" tests/io/main.mjs "$OUT/oracles.wasm" < /dev/null > "$OUT/oracles.w"
for t in i c w; do
  cmp -s "$OUT/oracles.want" "$OUT/oracles.$t" \
    || { echo "io: oracles ($t) differ:"; diff "$OUT/oracles.want" "$OUT/oracles.$t"; exit 1; }
  n=$((n + 1))
done
# the law of the end-to-end example, proven in model mode
"$CLEVER" prove tests/io/ledger.clvr -o "$OUT/ledger.proofs.json" --cache "$OUT/proof-cache" > "$OUT/ledger.prove" 2>&1 \
  || { echo "io: clever prove tests/io/ledger.clvr failed:"; cat "$OUT/ledger.prove"; exit 1; }
grep -q '^proven *transfer.ensures.0 ' "$OUT/ledger.prove" \
  || { echo "io: the transfer law of ledger.clvr is not proven:"; cat "$OUT/ledger.prove"; exit 1; }
echo "io: $n runs agree (interp, native, wasm, native --caps=host); ledger.clvr's transfer law proven"
python3 tests/io/faults.py
python3 tests/io/modes.py
tests/io/world.sh
tests/io/sys.sh
bash tests/io/udp.sh
bash tests/io/mapfile.sh --quick
lake env lean --run tests/io/boundary.lean
"$CLEVER" trust tests/io/hello.clvr --target c --no-env > "$OUT/hello.trust"
grep -q 'privileged I/O.*clever_io_println' "$OUT/hello.trust"
grep -q 'private platform calls.*sysabi_output' "$OUT/hello.trust"
grep -q 'platform I/O.*POSIX' "$OUT/hello.trust"
if grep -q 'sysabi_socket' "$OUT/hello.trust"; then
  echo "io: unreachable socket operation in hello trust report"
  exit 1
fi
echo "io: reachable platform calls and assumptions OK"
bash tests/io/admission.sh
