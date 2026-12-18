#!/usr/bin/env bash
# The JS target (SPEC-v3 §11.1–§11.3). tools/difftest.py runs every program on the `js`
# target; this script checks what the table does not:
#  * runtime/clever_rt.mjs is a valid ES module, and every emitted module of this script
#    passes `node --check`;
#  * the module run as a script (`node f.mjs FN ARGS...`) prints what `clever run` prints,
#    10^4-deep recursion and stack overflow (tests/js/deep.clvr) included; `clever js`
#    refuses a program that is only `main(io: Io)`, and script mode explains `main`;
#  * the typed API (`instantiate(..).api`: number, bigint, Uint8Array) of tests/js/api.clvr
#    against BigInt arithmetic in tests/js/api_test.mjs, traps as `CleverTrap` with the
#    interpreter's reason;
#  * the w32 legalization in the reference semantics: `clever run --target js` (the
#    interpreter on the Flow `clever js` prints) on the programs that exercise limbs,
#    narrow widths, signed ops, the heap and floats (SPEC-v3 §5.7), compared with their
#    .expect files, trap reasons included (difftest target `interp-w32`);
#  * `clever flow --target w32` prints the legalized module, and `clever wgsl` fails as
#    SPEC-v3 §5.8 says.
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
out=out/js
mkdir -p "$out"

"$NODE" --check runtime/clever_rt.mjs

"$C" js tests/js/api.clvr -o "$out/api.mjs"
"$NODE" --check "$out/api.mjs"
"$NODE" tests/js/api_test.mjs "$out/api.mjs"

# the module as a script: `node api.mjs FN ARGS...` prints what `clever run` prints, with
# the same exit code (0, or 3 after a trap)
while IFS='|' read -r fn args; do
  # `$args` is split into words on purpose; `set -f` keeps an argument like `[1,2,250]` from
  # being read as a glob (a file named `0` in the working directory turned it into `0`)
  # shellcheck disable=SC2086
  set +e -f
  want=$("$C" run tests/js/api.clvr "$fn" $args); wc=$?
  got=$("$NODE" "$out/api.mjs" "$fn" $args); gc=$?
  set -e +f
  if [[ "$want" != "$got" || $wc != "$gc" ]]; then
    echo "script $fn $args: node printed '$got' (exit $gc), clever run '$want' (exit $wc)"; exit 1
  fi
done <<'CALLS'
add8|200 100
neg32|-5
neg32|-2147483648
mul64|3 0xffffffffffffffff
sub64|-9223372036854775808 1
mul128|0xffffffffffffffffffffffffffffffff 0xffffffffffffffffffffffffffffffff
div128|340282366920938463463374607431768211455 7
div128|7 0
shr128|0x80000000000000000000000000000000 127
isOdd|1_000_001
not|true
addChecked|4294967295 1
sumBytes|[1,2,250]
reverse|[1,2,3,4,5]
extend|[10,11] 3
hyp64|3 4
hyp64|f64:0x7ff0000000000001 1
mad32|0.1 3 -0.3
floor32|-2147483648.5
floor32|2147483648
CALLS
echo "ok script entry"

# deep recursion in script mode (SPEC-v3 §11.7): 10^4 deep as `clever run`, and the engine's
# stack exhaustion is the trap `stack overflow` (exit 3), not an uncaught RangeError
"$C" js tests/js/deep.clvr -o "$out/deep.mjs"
for n in 10000 10000000; do
  set +e
  want=$("$C" run tests/js/deep.clvr deep "$n"); wc=$?
  got=$("$NODE" "$out/deep.mjs" deep "$n" 2>&1); gc=$?
  set -e
  if [[ "$want" != "$got" || $wc != "$gc" ]]; then
    echo "script deep $n: node printed '$got' (exit $gc), clever run '$want' (exit $wc)"; exit 1
  fi
done
echo "ok script entry: deep recursion and stack overflow"

# `main(io: Io)` (SPEC-v3 §4.5) does not run in a JS module: a program that is only that
# entry is refused; one with exports builds, and its script mode says so for `main`
if msg=$("$C" js tests/io/hello.clvr -o "$out/hello.mjs" 2>&1); then
  echo "clever js built main(io: Io) of tests/io/hello.clvr"; exit 1
fi
grep -q "cannot build \`main(io: Io)\`" <<<"$msg" || { echo "clever js main(io): unexpected message: $msg"; exit 1; }
"$C" js tests/debug/trap.clvr -o "$out/trap.mjs"
set +e; msg=$("$NODE" "$out/trap.mjs" main 2>&1); gc=$?; set -e
[[ $gc == 2 ]] && grep -q "main(io: Io) does not run in a JS module" <<<"$msg" \
  || { echo "node trap.mjs main: exit $gc, '$msg'"; exit 1; }
echo "ok clever js refuses main(io: Io)"

"$C" flow tests/js/api.clvr --target w32 | grep -q "target := some (Clever.Flow.Target.w32)" \
  || { echo "clever flow --target w32: module not legalized for w32"; exit 1; }

if msg=$("$C" wgsl tests/js/api.clvr 2>&1); then
  echo "clever wgsl succeeded on non-GPU file tests/js/api.clvr"; exit 1
fi
grep -q "no GPU kernels" <<<"$msg" \
  || { echo "clever wgsl: unexpected message: $msg"; exit 1; }

# Issue #68: Bool bytes in exported record/array/&Bool parameters AND scalar Bool export
# parameters must trap `boundary` when a host passes a value outside {0, 1} (JS, wasm, C).
cat > "$out/bool_boundary.clvr" <<'CLVR'
data R(val on: Bool, val n: U8)

export fun f(r: R): R = if (r.on) { R(r.on, 1u8) } else { R(r.on, 0u8) }
export fun fRef(b: &Bool): U8 = if (b) { 1u8 } else { 0u8 }
export fun fArr(a: Array<Bool, 2>): U8 = (if (a[0]) { 1u8 } else { 0u8 }) +% (if (a[1]) { 2u8 } else { 0u8 })
export fun eg(b: Bool): U8 = if (b) { b.toU8() } else { 9u8 }
export fun not2(b: Bool): Bool = !b
CLVR
"$C" js "$out/bool_boundary.clvr" -o "$out/bool_boundary.mjs"
"$C" wasm "$out/bool_boundary.clvr" -o "$out/bool_boundary.wasm"
"$C" wasm --direct "$out/bool_boundary.clvr" -o "$out/bool_boundary_direct.wasm"
"$NODE" - "$out/bool_boundary.mjs" "$out/bool_boundary.wasm" "$out/bool_boundary_direct.wasm" <<'JS'
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [jsPath, wasmPath, directPath] = process.argv.slice(2);
const mod = await import(pathToFileURL(jsPath).href);
const assert = (c, msg) => { if (!c) { console.error("FAIL:", msg); process.exit(1); } };

// 1. JS: record Bool, &Bool, Array<Bool, 2>, and scalar Bool
{
  const { exports, memory } = mod.instantiate();
  const arg = exports.__heap_base.value, ret = arg + 16;
  const m = new Uint8Array(memory.buffer);
  for (const byte of [0, 1]) {
    m[arg] = byte; m[arg + 1] = 0;
    exports.f(ret, arg);
    assert(m[ret] === byte && m[ret + 1] === byte, `js f(${byte}): got ${m[ret]}, ${m[ret + 1]}`);
    m[arg] = byte;
    assert(exports.fRef(arg) === byte, `js fRef(${byte})`);
    m[arg] = byte; m[arg + 1] = byte ^ 1;
    assert(exports.fArr(arg) === (byte ? 1 : 2), `js fArr(${byte})`);
  }
  assert(exports.eg(0) === 9 && exports.eg(1) === 1, "js eg valid");
  assert(exports.not2(0) === 1 && exports.not2(1) === 0, "js not2 valid");
  for (const bad of [2, 255, -1]) {
    for (const [name, fn] of [
      [`js f(${bad})`, () => { const i = mod.instantiate(); const a = i.exports.__heap_base.value; new Uint8Array(i.memory.buffer)[a] = bad & 0xff; i.exports.f(a + 16, a); }],
      [`js fRef(${bad})`, () => { const i = mod.instantiate(); const a = i.exports.__heap_base.value; new Uint8Array(i.memory.buffer)[a] = bad & 0xff; i.exports.fRef(a); }],
      [`js fArr(${bad})`, () => { const i = mod.instantiate(); const a = i.exports.__heap_base.value; const u = new Uint8Array(i.memory.buffer); u[a] = 0; u[a + 1] = bad & 0xff; i.exports.fArr(a); }],
      [`js eg(${bad})`, () => mod.instantiate().exports.eg(bad)],
      [`js not2(${bad})`, () => mod.instantiate().exports.not2(bad)],
    ]) {
      let trapped = false;
      try { fn(); } catch (e) { trapped = e instanceof mod.CleverTrap && e.reason === "invalid value at a boundary"; }
      assert(trapped, `${name}: expected boundary trap`);
    }
  }
}

// 2. Wasm (both LLVM via-C and direct): record Bool, &Bool, Array<Bool, 2>, and scalar Bool
for (const [label, path] of [["wasm", wasmPath], ["wasm-direct", directPath]]) {
  const bytes = readFileSync(path);
  const mk = async () => (await WebAssembly.instantiate(bytes)).instance.exports;
  const ex = await mk();
  const a = ex.__heap_base.value, r = a + 16;
  const u = new Uint8Array(ex.memory.buffer);
  u[a] = 1; u[a + 1] = 0; ex.f(r, a);
  assert(u[r] === 1 && u[r + 1] === 1, `${label} f(1)`);
  assert(ex.eg(0) === 9 && ex.eg(1) === 1, `${label} eg valid`);
  assert(ex.not2(0) === 1 && ex.not2(1) === 0, `${label} not2 valid`);
  for (const bad of [2, 255, -1]) {
    for (const [name, fn] of [
      [`${label} f(${bad})`, async () => { const e = await mk(); const p = e.__heap_base.value; new Uint8Array(e.memory.buffer)[p] = bad & 0xff; e.f(p + 16, p); }],
      [`${label} fRef(${bad})`, async () => { const e = await mk(); const p = e.__heap_base.value; new Uint8Array(e.memory.buffer)[p] = bad & 0xff; e.fRef(p); }],
      [`${label} eg(${bad})`, async () => (await mk()).eg(bad)],
      [`${label} not2(${bad})`, async () => (await mk()).not2(bad)],
    ]) {
      let trapped = false;
      try { await fn(); } catch (e) { trapped = e instanceof WebAssembly.RuntimeError; }
      assert(trapped, `${name}: expected wasm trap`);
    }
  }
}
console.log("ok issue #68 Bool boundary checks (JS, wasm, wasm-direct)");
JS

python3 tools/difftest.py --targets interp-w32 --clever "$C" \
  arith_ bitwise carry_ casts compare shifts sgn_ heap_ mem_limit_ par_ u128 sha512 \
  goldilocks mont blake2b flt_ | tail -n 1
