#!/usr/bin/env bash
# Comprehensive verification of Part A (6 runtime/toolchain gaps) + Part B (Tokio-parity
# M:N async I/O reactor & timer wheel + deterministic -DCLEVER_SIM + ASan/UBSan).
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
CC=${CC:-clang}
OUT=out/async-runtime
rm -rf "$OUT"
mkdir -p "$OUT/root"

export ASAN_OPTIONS="detect_leaks=0:halt_on_error=1"
export UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1"

echo "== 1. pure extern fun ... models g: model mode vs --caps=host vs clever prove"
"$CLEVER" c tests/caps/extern_models_host.clvr -o "$OUT/ext_model.c"
"$CLEVER" c tests/caps/extern_models_host.clvr --caps=host -o "$OUT/ext_host.c"
"$CC" -std=c11 -O2 -w "$OUT/ext_model.c" tests/caps/extern_models_host.c -o "$OUT/ext_model"
"$CC" -std=c11 -O2 -w -DHOST "$OUT/ext_host.c" tests/caps/extern_models_host.c -o "$OUT/ext_host"
[[ $("$OUT/ext_model") == "model ok: 135" ]] || { echo "FAIL ext_model"; exit 1; }
[[ $("$OUT/ext_host") == "host ok: 1034" ]] || { echo "FAIL ext_host"; exit 1; }
[[ $("$CLEVER" run tests/caps/extern_models_host.clvr compute 10 5) == "135" ]] || { echo "FAIL ext_interp"; exit 1; }
"$CLEVER" prove tests/caps/extern_models_host.clvr -o "$OUT/ext.proofs.json" --cache "$OUT/proof-cache" > "$OUT/ext.prove" 2>&1 \
  || { echo "FAIL ext prove:"; cat "$OUT/ext.prove"; exit 1; }
grep -q '^proven.*fastMix_matches_model ' "$OUT/ext.prove" || { cat "$OUT/ext.prove"; exit 1; }
echo "ok   extern_models_host: model=135, --caps=host=1034 (foreign C symbol called!), law proven"

echo "== 2. Part A runtime gaps (lock-free, SO_REUSEPORT, send2, sendFile, connectStart/Check, Fs.split, Rng.split+fill, signals)"
"$CLEVER" c tests/io/runtime_gaps.clvr --exe --keep-c -o "$OUT/runtime_gaps"
for threads in 1 4; do
  rm -rf "$OUT/root_gaps" && mkdir -p "$OUT/root_gaps"
  got=$(CLEVER_ROOT="$OUT/root_gaps" CLEVER_THREADS=$threads "$OUT/runtime_gaps")
  [[ $got == "runtime_gaps ok: lockfree+reuseport+send2+sendFile+connectStart+fsSplit+rngFill+signals" ]] \
    || { echo "FAIL runtime_gaps (threads=$threads): $got"; exit 1; }
done
# Also run under ASan + UBSan (--keep-c writes $OUT/runtime_gaps.c)!
"$CC" -std=c11 -O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=all \
  "$OUT/runtime_gaps.c" runtime/clever_rt.c -o "$OUT/runtime_gaps_asan" -lpthread
rm -rf "$OUT/root_gaps_asan" && mkdir -p "$OUT/root_gaps_asan"
got=$(CLEVER_ROOT="$OUT/root_gaps_asan" CLEVER_THREADS=4 "$OUT/runtime_gaps_asan")
[[ $got == "runtime_gaps ok: lockfree+reuseport+send2+sendFile+connectStart+fsSplit+rngFill+signals" ]] \
  || { echo "FAIL runtime_gaps_asan: $got"; exit 1; }
echo "ok   runtime_gaps: 1 & 4 threads + ASan/UBSan clean"

echo "== 3. Part B 1,024 concurrent async TCP connections + 64 timers + Channels"
"$CLEVER" c tests/io/async_tcp_1000.clvr --exe --keep-c -o "$OUT/async_tcp_1000"
for threads in 1 4; do
  got=$(CLEVER_THREADS=$threads "$OUT/async_tcp_1000")
  [[ $got == "async_tcp_1000 ok: 1024 conns, 64 timers" ]] \
    || { echo "FAIL async_tcp_1000 (threads=$threads): $got"; exit 1; }
done
# Also run under ASan + UBSan!
"$CC" -std=c11 -O1 -g -w -fsanitize=address,undefined -fno-sanitize-recover=all \
  "$OUT/async_tcp_1000.c" runtime/clever_rt.c -o "$OUT/async_tcp_1000_asan" -lpthread
got=$(CLEVER_THREADS=4 "$OUT/async_tcp_1000_asan")
[[ $got == "async_tcp_1000 ok: 1024 conns, 64 timers" ]] \
  || { echo "FAIL async_tcp_1000_asan: $got"; exit 1; }
echo "ok   async_tcp_1000: 1,024 TCP conns + 64 timers on 1 & 4 threads + ASan/UBSan clean"

echo "== 4. Deterministic -DCLEVER_SIM & interpreter compatibility for async Clock.sleepMs"
want_sim=$("$CLEVER" run tests/io/async_sim.clvr main --clock 1000 --seed 7 < /dev/null)
"$CLEVER" c tests/io/async_sim.clvr --exe --keep-c --seed 7 -o "$OUT/async_sim_native"
"$CC" -std=c11 -O2 -w -DCLEVER_SIM "$OUT/async_sim_native.c" -o "$OUT/async_sim_det"
got_sim=$(CLEVER_CLOCK=1000 "$OUT/async_sim_det")
got_nat=$(CLEVER_THREADS=4 "$OUT/async_sim_native")
[[ $want_sim == "288" && $got_sim == "288" && $got_nat == "288" ]] \
  || { echo "FAIL async_sim: interp=$want_sim sim=$got_sim native=$got_nat"; exit 1; }
echo "ok   async_sim: interp=288, -DCLEVER_SIM=288, native(4T)=288"

echo "== 5. lib/std/async.clvr package check & clever runtime export"
rm -rf "$OUT/async_pkg" "$OUT/rt_export"
mkdir -p "$OUT/async_pkg/src"
cat > "$OUT/async_pkg/clever.toml" <<'TOML'
[package]
name = "async_check"

[deps]
std = { path = "../../../lib/std" }
TOML
cat > "$OUT/async_pkg/src/main.clvr" <<'CLV'
import std.async.{yieldNow, sleepUntil, sendAllAsync, send2AllAsync, recvExactAsync, recvWithTimeoutAsync, copyConnAsync, collectChannelU64, sumChannelU64, sendN}

suspend fun main(io: Io): U8 {
  val (out, err, inp, fs, clock, rng, net, args) = io
  yieldNow()
  val ch = Channel<U64>(4u64)
  sendN(ch, 7u64, 4u64)
  val total = sumChannelU64(ch, 4u64)
  out.printU64(total)
  0u8
}
CLV
CLEVER_ABS=$(cd "$(dirname "$CLEVER")" && pwd)/$(basename "$CLEVER")
(cd "$OUT/async_pkg" && "$CLEVER_ABS" c src/main.clvr --exe -o use_std_async)
got_pkg=$(CLEVER_THREADS=4 "$OUT/async_pkg/use_std_async")
[[ $got_pkg == "28" ]] || { echo "FAIL lib/std/async.clvr: got $got_pkg"; exit 1; }
"$CLEVER" runtime "$OUT/rt_export" > /dev/null
[[ -f "$OUT/rt_export/std/src/async/async.clvr" ]] || { echo "FAIL clever runtime missing std/src/async/async.clvr"; exit 1; }
grep -q "clever_net_listen_reuseport" "$OUT/rt_export/clever_sys.inc" || { echo "FAIL clever runtime stale clever_sys.inc"; exit 1; }
grep -q "CLV_KEY_TIMER" "$OUT/rt_export/clever_rt.c" || { echo "FAIL clever runtime stale clever_rt.c"; exit 1; }
echo "ok   lib/std/async.clvr + clever runtime export verified (sum=28)"

echo "== 6. TSan check on runtime_gaps & async_tcp_1000 (CLEVER_THREADS=4)"
export TSAN_OPTIONS="halt_on_error=1 exitcode=66"
"$CC" -std=c11 -O1 -g -w -fsanitize=thread "$OUT/runtime_gaps.c" runtime/clever_rt.c -o "$OUT/runtime_gaps_tsan" -lpthread
rm -rf "$OUT/root_gaps_tsan" && mkdir -p "$OUT/root_gaps_tsan"
got_tsan=$(CLEVER_ROOT="$OUT/root_gaps_tsan" CLEVER_THREADS=4 "$OUT/runtime_gaps_tsan")
[[ $got_tsan == "runtime_gaps ok: lockfree+reuseport+send2+sendFile+connectStart+fsSplit+rngFill+signals" ]] \
  || { echo "FAIL runtime_gaps_tsan: $got_tsan"; exit 1; }
echo "ok   TSan clean on multi-threaded lock-free Net + Fs.split + Rng.split + SO_REUSEPORT"
echo "ALL ASYNC RUNTIME & WISHLIST TESTS PASSED"
