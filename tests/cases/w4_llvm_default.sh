#!/usr/bin/env bash
# Which route builds a native executable (`clever c F --exe`, `clever build`, `clever test-pkg`):
# direct LLVM with cleverlibc by default, C where it is asked for or needed.
#   CLEVER=.lake/build/bin/clever tests/cases/w4_llvm_default.sh
#
#  1. `clever c F --exe` is direct LLVM: nothing of the C runtime or of libc's allocator, stdio and
#     locks in the file; --dev, --release, --keep-ll, --cgu N and --sandbox without --llvm;
#  2. `clever build`: dev and release, cold and up to date, one shard after an edit, test-pkg;
#  3. --via-c and --backend c, for both;
#  4. an option, a foreign function, a [link] object or an @sandbox policy that only C has takes C;
#     with --llvm it is an error, and nothing is written;
#  5. without LLVM's tools: C with a note, an error with --llvm (macOS: sandbox-exec hides them);
#  6. without --exe `clever c` still writes C, and --llvm LLVM IR;
#  7. CLEVER_NET (the C host's network oracle) and a TCP peer's IPv6 address.
set -uo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-$PWD/.lake/build/bin/clever}
case $C in /*) ;; *) C=$PWD/$C ;; esac
T=$(mktemp -d "${TMPDIR:-/tmp}/w4.XXXXXX"); trap 'rm -rf "$T"' EXIT
T=$(cd "$T" && pwd -P)  # (a sandbox's root by its real path)
export CLEVER_BUILD_CACHE=$T/cache
unset CLEVER_CACHE CLEVER_CC CLEVER_TV
bad=0
ok() { echo "ok   $1"; }
no() { echo "FAIL $1"; [[ -n ${2:-} ]] && head -5 <<<"$2"; bad=1; }
want() {  # want NAME TEXT OUTPUT
  if grep -qF -- "$2" <<<"$3"; then ok "$1"; else no "$1: no \`$2\`" "$3"; fi
}
case "$(uname -sm)" in
  "Darwin arm64" | "Linux aarch64" | "Linux arm64" | "Linux x86_64") ;;
  *) echo "w4_llvm_default: no direct LLVM executables on this machine (skipped)"; exit 0 ;;
esac
have() { command -v "$1" > /dev/null || [[ -x /opt/homebrew/opt/llvm/bin/$1 || -x /usr/local/opt/llvm/bin/$1 ]]; }
have opt && have llc || { echo "w4_llvm_default: LLVM's opt and llc are not installed (skipped)"; exit 0; }

# the symbols an executable imports; only the C runtime uses libc's stdio
imports() { { nm -u "$1"; nm -D -u "$1"; } 2> /dev/null | sed 's/@.*//' | awk '{ print $NF }' | sort -u; }
has() { grep -qE "$2" <<< "$(imports "$1")"; }
route() { if has "$1" '^_*(stdoutp?|fflush|printf)$|^___asan'; then echo c; else echo llvm; fi; }
# built NAME ROUTE BIN OUTPUT STATUS: BIN was built by ROUTE, prints OUTPUT and ends with STATUS
built() {
  local got rc r
  [[ -x $3 ]] || { no "$1: no executable" "${log:-}"; return; }
  got=$("$3" < /dev/null 2> /dev/null); rc=$?; r=$(route "$3")
  if [[ $r == "$2" && $got == "$4" && $rc == "$5" ]]; then ok "$1"
  else no "$1: by $r, exit $rc (want $2, $5)" "$got"; fi
}
S=tests/buildsys/equiv/equiv.clvr
WANT=$("$C" run $S main < /dev/null 2> /dev/null); ST=$?
exe() { local o=$T/$1; shift; rm -f "$o"; log=$("$C" c $S --exe "$@" -o "$o" 2>&1); }

# 1
exe plain; built "clever c --exe is direct LLVM" llvm "$T/plain" "$WANT" $ST
libc=$(imports "$T/plain" | grep -E '^_?(malloc|calloc|realloc|free|getenv|exit|atexit|memcpy|fopen|fwrite|fflush|printf|puts|pthread_mutex_lock|pthread_cond_wait)$|stdout')
[[ -z $libc ]] && ok "it imports no allocator, stdio, locks or exit of libc" || no "it imports" "$libc"
if [[ $(uname -s) == Darwin ]]; then
  libs=$(otool -L "$T/plain" | sed 1d | awk '{ print $1 }')
  [[ $libs == /usr/lib/libSystem.B.dylib ]] && ok "it links only libSystem" || no "it links" "$libs"
else
  readelf -l "$T/plain" | grep -q INTERP && no "it is not static" || ok "it is static"
fi
exe viac --via-c
a=$(wc -c < "$T/plain"); b=$(wc -c < "$T/viac")
[[ $a -lt 200000 ]] && ok "it is small ($((a / 1024)) KiB; through C $((b / 1024)) KiB)" || no "it has $a bytes"
for f in --dev --release; do exe p$f $f; built "clever c --exe $f" llvm "$T/p$f" "$WANT" $ST; done
exe kl --keep-ll; built "--keep-ll without --llvm" llvm "$T/kl" "$WANT" $ST
ls "$T"/kl*.ll > /dev/null 2>&1 && grep -q "^define" "$T"/kl*.ll && ok "it keeps the modules" || no "no kl*.ll" "$(ls "$T")"
# --cpu: the x86-64 level, in the IR of the program's functions; refused for another machine or by C
ir() { log=$("$C" c tests/cases/vec_reduce.clvr --llvm "$@" -o "$T/cpu.ll" 2>&1); }
ir --platform linux-x86_64; grep -q target-cpu "$T/cpu.ll" && no "x86-64 without --cpu names a CPU" || ok "x86-64 without --cpu is the baseline"
ir --platform linux-x86_64 --cpu x86-64-v3
defs=$(grep '^define' "$T/cpu.ll" | grep -v '@clv\.')  # (not the runtime's own stubs, such as the trap)
[[ -n $defs && -z $(grep -v '"target-cpu"="x86-64-v3"' <<<"$defs") ]] && ok "--cpu x86-64-v3 marks every function of the program" || no "--cpu x86-64-v3" "$log"
ir --platform linux-arm64 --cpu x86-64-v3; want "--cpu x86-64-v3 for arm64" "the program is built for linux-arm64" "$log"
ir --platform linux-x86_64 --cpu haswell; want "--cpu haswell" "expected x86-64, x86-64-v2" "$log"
log=$("$C" c $S --exe --via-c --cpu x86-64-v3 -o "$T/cpuc" 2>&1); want "--cpu with --via-c" "choose one backend" "$log"
for f in "" --dev --release; do
  exe cgu$f --cgu 4 --keep-ll $f; built "--cgu 4 $f" llvm "$T/cgu$f" "$WANT" $ST
  n=$(ls "$T/cgu$f".*ll | wc -l | tr -d ' ')
  [[ $n == 4 ]] && ok "--cgu 4 $f: four modules" || no "--cgu 4 $f: $n modules"
done
# secret computations in several modules: each has the function that erases their stack (SPEC-v1 §9.7)
{
  for i in 1 2 3 4 5 6 7 8; do
    cat << EOF
fun tag$i(b: &Bytes): U8 {
  var k: Array<Secret<U8>, 32> = [0u8; 32]
  for (i in 0u64 until 32u64) { k[i] = b[i % b.len] }
  var acc: Secret<U8> = ${i}u8
  for (i in 0u64 until 32u64) { acc = (acc ^ k[i]) +% k[(i +% ${i}u64) & 31u64] }
  declassify(acc)
}
EOF
  done
  echo 'fun main(io: Io): U8 {'
  echo '  val (out, err, inp, fs, clock, rng, net, args) = io'
  for i in 1 2 3 4 5 6 7 8; do echo "  out.printU64(tag$i(b\"secret key\").toU64())"; done
  echo '  0u8'
  echo '}'
} > "$T/sec.clvr"
SW=$("$C" run "$T/sec.clvr" main < /dev/null 2> /dev/null); SS=$?
for f in "" --dev --release; do
  rm -f "$T/sec$f"; log=$("$C" c "$T/sec.clvr" --exe --cgu 4 --keep-ll $f -o "$T/sec$f" 2>&1)
  built "secrets, --cgu 4 $f" llvm "$T/sec$f" "$SW" $SS
  n=$(grep -lE 'call void @clv\.stack\.scrub' "$T/sec$f".*ll 2> /dev/null | wc -l | tr -d ' ')
  [[ $n -ge 2 ]] && ok "secrets, --cgu 4 $f: $n modules erase" || no "secrets, --cgu 4 $f: $n modules erase"
done
# libLLVM in the compiler's process (macOS) writes the executable that opt and llc write
if [[ $(uname -s) == Darwin ]]; then
  for f in --dev "--release --cgu 1"; do
    # shellcheck disable=SC2086
    mkdir -p "$T/in" "$T/out"; CLEVER_BUILD_CACHE=$T/c-in "$C" c $S --exe $f --no-cache -o "$T/in/x" > "$T/log" 2>&1
    # shellcheck disable=SC2086
    CLEVER_LLVM_INPROC=0 CLEVER_BUILD_CACHE=$T/c-out "$C" c $S --exe $f --no-cache -o "$T/out/x" >> "$T/log" 2>&1
    cmp -s "$T/in/x" "$T/out/x" && ok "in-process LLVM $f: the tools' executable" || no "in-process LLVM $f differs" "$(cat "$T/log")"
  done
fi
# the function that erases a secret computation's stack is in one unit, its callers in all
for f in 1 2 4; do
  rm -f "$T/ss"; log=$("$C" c tests/cases/w4_secret_shards.clvr --exe --cgu $f -o "$T/ss" 2>&1)
  built "secrets with --cgu $f" llvm "$T/ss" 3430075841960750253 0
done
# a name looked up before anything is opened (no server on port 9: the name is not found)
rm -f "$T/dns"; log=$("$C" c tests/cases/w4_dns_first.clvr --exe -o "$T/dns" 2>&1)
export CLEVER_DNS=127.0.0.1 CLEVER_DNS_PORT=9
built "connect to a name before any other descriptor" llvm "$T/dns" no 0
unset CLEVER_DNS CLEVER_DNS_PORT
exe bl --backend llvm; built "--backend llvm" llvm "$T/bl" "$WANT" $ST
if [[ $(uname -s) == Darwin ]]; then
  mkdir "$T/root"
  "$C" c tests/sandbox/fs.clvr --exe --sandbox -o "$T/sbx" > "$T/log" 2>&1 || no "--sandbox" "$(cat "$T/log")"
  out=$(CLEVER_ROOT=$T/root "$T/sbx" 2>&1)
  want "--sandbox: its own work" "read back: sandboxed hello" "$out"
  [[ $(route "$T/sbx") == llvm ]] && has "$T/sbx" '^_sandbox_init$' && ok "--sandbox: Seatbelt, by direct LLVM" \
    || no "--sandbox: not installed"
  # the kernel denies what main has no capability for: probe.c runs in place of _exit, inside it
  cat > "$T/inject.c" <<'X'
#include <stdlib.h>
#include <sys/syscall.h>
#include <unistd.h>
static void probe(void);
static void end(int c) { probe(); syscall(SYS_exit, c); __builtin_unreachable(); }
__attribute__((used, section("__DATA,__interpose"))) static struct { void *to, *from; } ip = {(void *)end, (void *)_exit};
#define atexit(f) ((void)(f))
#include "probe.c"
X
  if cc -w -dynamiclib -I tests/sandbox "$T/inject.c" -o "$T/inject.dylib"; then
    out=$(CLEVER_ROOT=$T/root DYLD_INSERT_LIBRARIES=$T/inject.dylib "$T/sbx" 2>&1)
    want "--sandbox: the kernel denies the rest" \
      "open_outside=EPERM create_root=ok socket=ok bind=EPERM connect=EPERM fork=EPERM exec=EPERM" "$out"
    "$C" c tests/sandbox/fs.clvr --exe -o "$T/open" > /dev/null 2>&1
    out=$(CLEVER_ROOT=$T/root DYLD_INSERT_LIBRARIES=$T/inject.dylib "$T/open" 2>&1)
    want "the control, without --sandbox" "open_outside=ok create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=ok" "$out"
  else no "the probe does not compile"; fi
  out=$(CLEVER_ROOT=$T/none "$T/sbx" 2>&1); rc=$?
  [[ $rc == 70 && $out == *"cannot open Fs root"* ]] && ok "--sandbox fails closed" || no "--sandbox without a root: exit $rc" "$out"
fi

# 2
cp -r tests/buildsys/ws "$T/ws"; node=$T/ws/packages/node; N=$node/build/node
b() { log=$("$C" build "$node" --no-lock "$@" 2>&1); }
b; built "clever build is direct LLVM" llvm "$N" "$("$C" run "$node/main.clvr" main 2> /dev/null)" 0
NW=$("$N"); want "a cold build compiles" "0 cached" "$log"
b; want "the same again is up to date" "up to date" "$log"
b --release; built "clever build --release" llvm "$N" "$NW" 0; want "it is a release build" "(release, " "$log"
b --release; want "and up to date" "up to date" "$log"
b --cgu 4 --keep-ll; built "clever build --cgu 4 --keep-ll" llvm "$N" "$NW" 0
n=$(ls "$node"/build/*.ll | wc -l | tr -d ' '); [[ $n == 4 ]] && ok "four modules kept" || no "$n modules kept"
printf '\n// a comment\n' >> "$node/main.clvr"
b --cgu 4; want "an edit that changes no code builds nothing" "up to date" "$log"
printf 'fun main(io: Io): U8 {\n  io.out.printU64(twice(4u64))\n  0u8\n}\nfun twice(x: U64): U64 = x * 2u64\n' > "$T/one.clvr"
"$C" c "$T/one.clvr" --exe -o "$T/one" > "$T/log" 2>&1; sed -i.bak 's/4u64/5u64/' "$T/one.clvr"
"$C" c "$T/one.clvr" --exe -o "$T/one" > "$T/log" 2>&1; built "an edit is built, not taken from the cache" llvm "$T/one" 10 0
b --sandbox; built "clever build --sandbox" llvm "$N" "$NW" 0
mkdir -p "$T/tp"; printf '[package]\nname = "tp"\n' > "$T/tp/clever.toml"
printf 'package tp\nfun inc(x: U64): U64 = x +%% 1u64\nlaw inc_moves(x: U64): inc(x) != x\n' > "$T/tp/lib.clvr"
for f in "" --release --via-c; do
  log=$("$C" test-pkg "$T/tp" --no-lock $f 2>&1); rc=$?
  [[ $rc == 0 ]] && ok "clever test-pkg $f" || no "clever test-pkg $f: exit $rc" "$log"
done

# 3
built "clever c --exe --via-c" c "$T/viac" "$WANT" $ST
exe bc --backend c; built "--backend c" c "$T/bc" "$WANT" $ST
exe bc --backend=c --release; built "--backend=c --release" c "$T/bc" "$WANT" $ST
exe cc --cleverlibc --via-c --keep-c; built "--cleverlibc --via-c --keep-c" llvm "$T/cc" "$WANT" $ST  # (no libc in it either)
[[ -s $T/cc.c ]] && ok "it keeps the C" || no "no cc.c"
for f in --via-c "--backend c" "--via-c --release"; do
  # shellcheck disable=SC2086
  b $f; built "clever build $f" c "$N" "$NW" 0
done
b --via-c; want "clever build --via-c, again" "up to date" "$log"
b; built "clever build, back to LLVM" llvm "$N" "$NW" 0

# 4
printf '#include <stdint.h>\nuint64_t host_two(void) { return 2; }\n' > "$T/host.c"
for f in "--link $T/host.c" --asan -g --keep-c --split-units --caps=host --count-checks; do
  # shellcheck disable=SC2086
  exe fb $f; built "clever c --exe ${f%% *} takes C" c "$T/fb" "$WANT" $ST
  rm -f "$T/no"
  # shellcheck disable=SC2086
  out=$("$C" c $S --exe --llvm $f -o "$T/no" 2>&1); rc=$?
  if [[ $rc != 0 && ! -e $T/no && $out == *"${f%% *}"* && $out == *"--via-c"* ]]; then ok "with --llvm it is an error"
  else no "--llvm ${f%% *}: exit $rc" "$out"; fi
done
out=$("$C" c $S --exe --backend llvm --asan -o "$T/no" 2>&1) && no "--backend llvm --asan was accepted" || want "--backend llvm --asan" "--backend c" "$out"
out=$("$C" c $S --exe --backend gcc -o "$T/no" 2>&1) && no "--backend gcc was accepted" || want "--backend gcc" "expected llvm, c or natir" "$out"
out=$("$C" c $S --exe --llvm --via-c -o "$T/no" 2>&1) && no "--llvm --via-c was accepted" || want "--llvm --via-c" "choose one backend" "$out"
out=$("$C" c tests/sandbox/ports.clvr --exe -o "$T/ports" 2>&1)
want "an @sandbox(..) policy takes C, and says so" "is built through C" "$out"
out=$("$C" c tests/sandbox/ports.clvr --exe --llvm -o "$T/no" 2>&1) && no "@sandbox(..) with --llvm was accepted" || ok "with --llvm it is an error"
b --asan; built "clever build --asan takes C" c "$N" "$NW" 0
out=$("$C" build "$node" --no-lock --llvm --asan 2>&1) && no "clever build --llvm --asan was accepted" || want "clever build --llvm --asan" "--via-c" "$out"
mkdir "$T/ffi"; printf '#include <stdint.h>\nuint64_t host_two(uint64_t x) { return x + 3; }\n' > "$T/ffi/host.c"
printf '[package]\nname = "ffi"\n\n[link]\nobjects = ["host.c"]\n' > "$T/ffi/clever.toml"
cat > "$T/ffi/main.clvr" <<'X'
package ffi
fun two(x: U64): U64 = x +% 2u64
pure extern fun host_two(x: U64): U64 models two
fun main(io: Io): U8 {
  io.out.printU64(host_two(io.args.len()))
  0u8
}
X
"$C" lock "$T/ffi" --accept > /dev/null 2>&1
log=$("$C" build "$T/ffi" --target exe 2>&1); built "a [link] package takes C" c "$T/ffi/build/ffi" 2 0
out=$("$C" build "$T/ffi" --target exe --llvm 2>&1) && no "a [link] package with --llvm was accepted" || want "a [link] package with --llvm" "--via-c" "$out"
# (an extern with a model is its model, on both routes; the host's function is --caps=host)
log=$("$C" c "$T/ffi/main.clvr" --exe -o "$T/model" 2>&1); built "a modelled extern, by direct LLVM" llvm "$T/model" 2 0
log=$("$C" c "$T/ffi/main.clvr" --exe --caps=host --link "$T/ffi/host.c" -o "$T/foreign" 2>&1); built "the host's function, through C" c "$T/foreign" 3 0

# 5
if [[ -x /usr/bin/sandbox-exec && $C != /opt/homebrew/* ]]; then
  deny='(version 1)(allow default)(deny file-read* (subpath "/opt/homebrew") (subpath "/usr/local"))'
  hidden() { sandbox-exec -p "$deny" env PATH=/usr/bin:/bin "$@" 2>&1; }
  log=$(hidden "$C" c $S --exe -o "$T/nl"); built "without LLVM: C" c "$T/nl" "$WANT" $ST; want "with a note" "is built through C" "$log"
  out=$(hidden "$C" c $S --exe --llvm -o "$T/no") && no "--llvm without LLVM was accepted" || want "--llvm without LLVM" "opt" "$out"
  rm -rf "$node/build"; log=$(hidden "$C" build "$node" --no-lock); built "clever build without LLVM: C" c "$N" "$NW" 0
  out=$(hidden "$C" build "$node" --no-lock --llvm) && no "clever build --llvm without LLVM was accepted" || want "clever build --llvm without LLVM" "opt" "$out"
fi
[[ -e $T/no ]] && no "a refused build wrote its output" || ok "the refused builds wrote nothing"

# 6
L=tests/cases/vec_compress.clvr
"$C" c $L -o "$T/lib.c" > "$T/log" 2>&1; grep -q "#include" "$T/lib.c" && ok "without --exe: C" || no "without --exe" "$(cat "$T/log")"
"$C" c $L --backend llvm -o "$T/lib.ll" > "$T/log" 2>&1; grep -q "^target triple" "$T/lib.ll" && ok "--backend llvm: IR" || no "IR" "$(cat "$T/log")"
# x86-64's coldcc restores RDX and XMM0, so only one integer may come back by it
"$C" c tests/cases/cold_results.clvr --llvm --platform linux-x86_64 -o "$T/cold.ll" > "$T/log" 2>&1
cold=$(grep -oE '^define internal coldcc .*@' "$T/cold.ll" | sed 's/^define internal coldcc //; s/ @$//')
if grep -qw i64 <<< "$cold" && ! grep -vqE '^(void|i1|i8|i16|i32|i64)$' <<< "$cold"; then ok "x86-64: coldcc only for results in RAX"
else no "x86-64: coldcc with the results" "$cold$(cat "$T/log")"; fi

# 7
"$C" c tests/io/echo_server.clvr --exe -o "$T/echo" > /dev/null 2>&1
echo 'GET' > "$T/net"; out=$(CLEVER_NET=$T/net "$T/echo" 7000 1 2>&1 < /dev/null); rc=$?
[[ $rc == 126 ]] && want "CLEVER_NET ends the program before a socket" "CLEVER_NET needs --via-c" "$out" || no "CLEVER_NET: exit $rc" "$out"
cat > "$T/peer.clvr" <<'X'
partial fun peer(net: &mut Net, out: &mut Out, on: &Bytes, host: &Bytes) {
  val l = net.listenOn(on, 0)
  val port = net.port(l)
  val c = net.connectTimeout(host, port, 1000)
  val s = net.accept(l)
  var text = Bytes.zeros(64)
  val n = net.peerAddr(s, text)
  if (n <= 64) { out.println(text.sub(0, n)) }
  net.close(c)
  net.close(s)
  net.close(l)
}
partial fun main(io: Io) {
  val (out, err, inp, fs, clock, rng, net, args) = io
  peer(net, out, b"127.0.0.1", b"127.0.0.1")
  peer(net, out, b"::1", b"::1")
  if (args.len() > 0) { peer(net, out, b"::", b"127.0.0.1") }
}
X
for f in --llvm --via-c; do
  log=$("$C" c "$T/peer.clvr" --exe $f -o "$T/peer$f" 2>&1); mapped=; arg=
  [[ $f == --llvm ]] && { mapped="[::ffff:127.0.0.1] "; arg=dual; }  # (only cleverlibc's `::` takes IPv4 too)
  # shellcheck disable=SC2086
  "$T/peer$f" $arg > "$T/peer.out" 2>&1 & pid=$!; { sleep 10; kill $pid; } 2> /dev/null & watch=$!
  wait $pid; { kill $watch; wait $watch; } 2> /dev/null; out=$(sed 's/:[0-9]*$//' "$T/peer.out" | tr '\n' ' ')
  [[ $out == "127.0.0.1 [::1] $mapped" ]] && ok "peer addresses $f" || no "peer addresses $f" "$out$log"
done

[[ $bad == 0 ]] && echo "w4_llvm_default: all passed"
exit $bad
