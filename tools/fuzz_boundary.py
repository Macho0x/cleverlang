#!/usr/bin/env python3
"""Adversarial host-boundary test harness for CleverLang (SPEC-v3 §1.2, §1.3, §1.5).

Verifies that invalid host values (out-of-range enum tags, Bool bytes > 1, and
value-class invariant violations used to eliminate bounds checks) trap `boundary`
across C (-O0, -O2, ASan+UBSan), JS, Wasm, and Wasm-direct for every supported
container shape: &Buf<T>, owned Buf<T>, &mut Buf<T>, &Slice<T>, Array<T, N>,
Option<T>, Record(T), and nested combinations, and that empty buffers/slices
succeed without dereferencing data pointers.
"""
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CLEVER = os.environ.get("CLEVER", os.path.join(ROOT, ".lake", "build", "bin", "clever"))
CC = os.environ.get("CC", "clang")
NODE = shutil.which("node")

BOUNDARY_CLVR = r"""
enum E { A, B, C }

fun tag(e: E): U8 = when (e) {
  E.A -> 1u8
  E.B -> 2u8
  E.C -> 3u8
}
fun isC(e: E): Bool = e == E.C

value class Slot(val i: U32) requires i < 4u32

fun pick(s: Slot): U32 {
  val xs = [10u32, 20u32, 30u32, 40u32]
  xs[s.i]
}

data FlagSlot(val flag: Bool, val slot: Slot)
data PairSlot(val a: U32, val slot: Slot)
data ArrWrap(val items: Array<Slot, 2>)
data GenWrap<T>(val slot: Slot, val k: T)
enum GenEnum<T> { K(val s: Slot), V(val a: T) }

export fun mkU8Buf(x: U8): Buf<U8> {
  var b = Buf<U8>()
  b.push(x)
  b
}

export fun mkU32Buf(x: U32): Buf<U32> {
  var b = Buf<U32>()
  b.push(x)
  b
}

export fun emptyU32Buf(): Buf<U32> = Buf<U32>()

export fun checkRefBufE(b: &Buf<E>): U8 =
  if (b.len == 0u64) { 0u8 } else if (isC(b[0]) == (tag(b[0]) == 3u8)) { tag(b[0]) } else { 99u8 }

export fun checkOwnBufE(b: Buf<E>): U8 =
  if (b.len == 0u64) { 0u8 } else { tag(b[0]) }

export fun checkMutBufE(b: &mut Buf<E>): U8 =
  if (b.len == 0u64) { 0u8 } else { tag(b[0]) }

export fun checkSlicePairSlot(s: &Slice<PairSlot>): U32 =
  if (s.len == 0u64) { 0u32 } else { pick(s[0].slot) }

export fun checkRefBufBool(b: &Buf<Bool>): U8 =
  if (b.len == 0u64) { 0u8 } else if (b[0]) { 1u8 } else { 0u8 }

export fun checkSliceSlot(s: &Slice<Slot>): U32 =
  if (s.len == 0u64) { 0u32 } else { pick(s[0]) }

export fun checkRefBufSlot(b: &Buf<Slot>): U32 =
  if (b.len == 0u64) { 0u32 } else { pick(b[0]) }

export fun checkOwnBufSlot(b: Buf<Slot>): U32 =
  if (b.len == 0u64) { 0u32 } else { pick(b[0]) }

export fun checkArraySlot(a: Array<Slot, 2>): U32 = pick(a[0]) + pick(a[1])

export fun checkOptSlot(o: Option<Slot>): U32 = when (o) {
  is Option.None -> 0u32
  is Option.Some -> pick(o.value)
}

export fun checkArrWrap(w: ArrWrap): U32 = pick(w.items[0]) + pick(w.items[1])

export fun checkGenWrap(w: GenWrap<U8>): U32 = pick(w.slot) + w.k.toU32()

export fun checkGenEnum(w: GenEnum<U8>): U32 = when (w) {
  is GenEnum.K -> pick(w.s)
  is GenEnum.V -> w.a.toU32()
}

export fun checkPublicBoolWithSecret(x: Bool, y: Secret<U32>): Secret<U32> = if (x) y else 0u32

export fun checkBufFlagSlot(b: &Buf<FlagSlot>): U32 =
  if (b.len == 0u64) { 0u32 } else if (b[0].flag) { pick(b[0].slot) } else { 1u32 }

export fun checkOwnStr(s: String): U64 = s.utf8.len
export fun checkRefStr(s: &String): U64 = s.utf8.len
export fun checkMutStr(s: &mut String): U64 = s.utf8.len
"""

C_HARNESS = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>
#include "boundary.c"

static int expect_trap(void (*fn)(void), const char *label) {
  pid_t pid = fork();
  if (pid == 0) {
    fn();
    _exit(0);
  }
  int status = 0;
  waitpid(pid, &status, 0);
  if (WIFSIGNALED(status)) {
    int sig = WTERMSIG(status);
    /* __builtin_trap() raises SIGTRAP on arm64/x86_64 or SIGILL on some targets */
    if (sig == SIGTRAP || sig == SIGILL) return 1;
    fprintf(stderr, "FAIL %s: killed by unexpected signal %d (not trap)\n", label, sig);
    return 0;
  }
  fprintf(stderr, "FAIL %s: did NOT trap (exit=%d)\n", label, WEXITSTATUS(status));
  return 0;
}

static uint8_t g_bad_u8 = 7;
static uint8_t g_bad_bool = 2;
static uint32_t g_bad_slot = 4;
static uint32_t g_huge_slot = 100000000u;

static void t_ref_buf_e(void) { void *b = mkU8Buf(g_bad_u8); (void)checkRefBufE(&b); }
static void t_own_buf_e(void) { void *b = mkU8Buf(g_bad_u8); (void)checkOwnBufE(b); }
static void t_mut_buf_e(void) { void *b = mkU8Buf(g_bad_u8); (void)checkMutBufE(&b); }
static void t_slice_pair_slot(void) { uint32_t arr[2] = {1, 4}; (void)checkSlicePairSlot((const uint8_t *)arr, 1); }
static void t_ref_buf_bool(void) { void *b = mkU8Buf(g_bad_bool); (void)checkRefBufBool(&b); }
static void t_slice_slot_4(void) { uint32_t arr[1] = {4}; (void)checkSliceSlot((const uint8_t *)arr, 1); }
static void t_slice_slot_huge(void) { uint32_t arr[1] = {100000000u}; (void)checkSliceSlot((const uint8_t *)arr, 1); }
static void t_ref_buf_slot_4(void) { void *b = mkU32Buf(g_bad_slot); (void)checkRefBufSlot(&b); }
static void t_ref_buf_slot_huge(void) { void *b = mkU32Buf(g_huge_slot); (void)checkRefBufSlot(&b); }
static void t_own_buf_slot_4(void) { void *b = mkU32Buf(g_bad_slot); (void)checkOwnBufSlot(b); }
static void t_array_slot(void) { uint32_t arr[2] = {1, 4}; (void)checkArraySlot((const uint8_t *)arr); }
static void t_arr_wrap(void) { uint32_t arr[2] = {0, 9}; (void)checkArrWrap((const uint8_t *)arr); }
static void t_opt_slot_bad_val(void) {
  struct { uint8_t tag; uint8_t pad[3]; uint32_t v; } o = {1, {0, 0, 0}, 4};
  (void)checkOptSlot((const uint8_t *)&o);
}
static void t_opt_slot_bad_tag(void) {
  struct { uint8_t tag; uint8_t pad[3]; uint32_t v; } o = {5, {0, 0, 0}, 0};
  (void)checkOptSlot((const uint8_t *)&o);
}
static void t_gen_wrap_bad(void) {
  struct { uint32_t slot; uint8_t k; uint8_t pad[3]; } w = {4, 1, {0, 0, 0}};
  (void)checkGenWrap((const uint8_t *)&w);
}
static void t_gen_enum_bad(void) {
  struct { uint8_t tag; uint8_t pad[3]; uint32_t slot; } w = {0, {0, 0, 0}, 4};
  (void)checkGenEnum((const uint8_t *)&w);
}
static uint8_t *mk_raw_bytes(const uint8_t *src, size_t n) {
  uint8_t *h = clv_bytes_new((uint64_t)n);
  if (n > 0) memcpy(clv_bytes_data(h), src, n);
  return h;
}
static void t_own_str_ff(void) {
  uint8_t bad[1] = {0xFF};
  (void)checkOwnStr(mk_raw_bytes(bad, 1));
}
static void t_ref_str_overlong(void) {
  uint8_t bad[2] = {0xC0, 0x80};
  uint8_t *h = mk_raw_bytes(bad, 2);
  (void)checkRefStr(&h);
}
static void t_ref_str_surrogate(void) {
  uint8_t bad[3] = {0xED, 0xA0, 0x80};
  uint8_t *h = mk_raw_bytes(bad, 3);
  (void)checkRefStr(&h);
}
static void t_own_str_truncated(void) {
  uint8_t bad[2] = {0xE2, 0x82};
  (void)checkOwnStr(mk_raw_bytes(bad, 2));
}
int main(void) {
  /* Valid inputs + empty slices/bufs */
  void *be = mkU8Buf(2);
  if (checkRefBufE(&be) != 3) return 4;
  if (checkMutBufE(&be) != 3) return 5;
  if (checkOwnBufE(be) != 3) return 6;

  uint32_t valid_s[2] = {2, 3};
  if (checkSliceSlot(NULL, 0) != 0) return 7;
  if (checkSliceSlot((const uint8_t *)valid_s, 2) != 30) return 8;
  if (checkSlicePairSlot(NULL, 0) != 0) return 80;
  if (checkSlicePairSlot((const uint8_t *)valid_s, 1) != 40) return 81;
  void *bs_empty = emptyU32Buf();
  if (checkRefBufSlot(&bs_empty) != 0) return 9;
  if (checkOwnBufSlot(bs_empty) != 0) return 10;
  void *bs = mkU32Buf(3);
  if (checkRefBufSlot(&bs) != 40) return 11;
  if (checkOwnBufSlot(bs) != 40) return 12;
  if (checkArraySlot((const uint8_t *)valid_s) != 70) return 13;
  if (checkArrWrap((const uint8_t *)valid_s) != 70) return 14;
  struct { uint8_t tag; uint8_t pad[3]; uint32_t v; } none_o = {0, {0, 0, 0}, 999};
  if (checkOptSlot((const uint8_t *)&none_o) != 0) return 15;
  struct { uint8_t tag; uint8_t pad[3]; uint32_t v; } some_o = {1, {0, 0, 0}, 3};
  if (checkOptSlot((const uint8_t *)&some_o) != 40) return 16;
  /* Valid UTF-8 strings (empty, ASCII, 4-byte emoji) */
  if (checkOwnStr(mk_raw_bytes(NULL, 0)) != 0) return 17;
  uint8_t utf8_ok[9] = {'h','i',' ',0xF0,0x9F,0x9A,0x80,'!','!'};
  uint8_t *hs = mk_raw_bytes(utf8_ok, 9);
  if (checkRefStr(&hs) != 9) return 18;
  if (checkOwnStr(hs) != 9) return 19;

  /* Hostile inputs MUST trap */
  int ok = 1;
  ok &= expect_trap(t_ref_buf_e, "ref_buf_e(7)");
  ok &= expect_trap(t_own_buf_e, "own_buf_e(7)");
  ok &= expect_trap(t_mut_buf_e, "mut_buf_e(7)");
  ok &= expect_trap(t_slice_pair_slot, "slice_pair_slot(4)");
  ok &= expect_trap(t_ref_buf_bool, "ref_buf_bool(2)");
  ok &= expect_trap(t_slice_slot_4, "slice_slot(4)");
  ok &= expect_trap(t_slice_slot_huge, "slice_slot(100000000)");
  ok &= expect_trap(t_ref_buf_slot_4, "ref_buf_slot(4)");
  ok &= expect_trap(t_ref_buf_slot_huge, "ref_buf_slot(100000000)");
  ok &= expect_trap(t_own_buf_slot_4, "own_buf_slot(4)");
  ok &= expect_trap(t_array_slot, "array_slot(4)");
  ok &= expect_trap(t_arr_wrap, "arr_wrap(9)");
  ok &= expect_trap(t_opt_slot_bad_val, "opt_slot(Some(4))");
  ok &= expect_trap(t_opt_slot_bad_tag, "opt_slot(tag=5)");
  ok &= expect_trap(t_gen_wrap_bad, "gen_wrap(4)");
  ok &= expect_trap(t_gen_enum_bad, "gen_enum(K(4))");
  ok &= expect_trap(t_own_str_ff, "own_str(0xFF)");
  ok &= expect_trap(t_ref_str_overlong, "ref_str(overlong C0 80)");
  ok &= expect_trap(t_ref_str_surrogate, "ref_str(surrogate ED A0 80)");
  ok &= expect_trap(t_own_str_truncated, "own_str(truncated E2 82)");
  if (!ok) return 100;
  printf("ok: all 20 hostile C boundary checks trapped cleanly\n");
  return 0;
}
"""

JS_HARNESS = r"""
import { readFileSync } from "node:fs";
import * as mod from "./boundary.mjs";

function expectTrap(label, fn) {
  let trapped = false;
  try {
    fn();
  } catch (e) {
    const msg = String(e?.message ?? e);
    if (msg.includes("invalid value at a boundary") || msg.includes("boundary") || msg.includes("unreachable")) {
      trapped = true;
    } else {
      throw new Error(`FAIL ${label}: unexpected error: ${msg}`);
    }
  }
  if (!trapped) throw new Error(`FAIL ${label}: did NOT trap`);
}

function runChecks(m, memBuf, alloc, label, isWasm) {
  const L = (n) => isWasm ? BigInt(n) : n;
  const dv = () => new DataView(memBuf());
  const writeBytes = (bytes) => {
    const p = alloc(bytes.length);
    new Uint8Array(memBuf(), p, bytes.length).set(bytes);
    return p;
  };
  const writeU32s = (vals) => {
    const p = alloc(vals.length * 4);
    const v = dv();
    vals.forEach((x, i) => v.setUint32(p + i * 4, x >>> 0, true));
    return p;
  };

  // Valid
  if (m.checkSliceSlot(0, L(0)) !== 0) throw new Error(`${label}: empty slice Slot`);
  if (m.checkSliceSlot(writeU32s([3]), L(1)) !== 40) throw new Error(`${label}: valid slice Slot`);
  if (m.checkSlicePairSlot(0, L(0)) !== 0) throw new Error(`${label}: empty slice PairSlot`);
  if (m.checkSlicePairSlot(writeU32s([99, 2]), L(1)) !== 30) throw new Error(`${label}: valid slice PairSlot`);

  const pArrValid = writeU32s([1, 2]);
  if (m.checkArraySlot(pArrValid) !== 50) throw new Error(`${label}: valid array Slot`);

  // Hostile slices & arrays & options
  expectTrap(`${label}: slice PairSlot(4)`, () => m.checkSlicePairSlot(writeU32s([1, 4]), L(1)));
  expectTrap(`${label}: slice Slot(4)`, () => m.checkSliceSlot(writeU32s([4]), L(1)));
  expectTrap(`${label}: slice Slot(1e8)`, () => m.checkSliceSlot(writeU32s([100000000]), L(1)));
  expectTrap(`${label}: array Slot(4)`, () => m.checkArraySlot(writeU32s([1, 4])));
  expectTrap(`${label}: opt Slot(Some(4))`, () => m.checkOptSlot(writeBytes([1, 0, 0, 0, 4, 0, 0, 0])));
  expectTrap(`${label}: opt Slot(tag=5)`, () => m.checkOptSlot(writeBytes([5, 0, 0, 0, 0, 0, 0, 0])));
  expectTrap(`${label}: genWrap(4)`, () => m.checkGenWrap(writeU32s([4, 1])));
  expectTrap(`${label}: genEnum(K(4))`, () => m.checkGenEnum(writeBytes([0, 0, 0, 0, 4, 0, 0, 0])));
  expectTrap(`${label}: publicBoolWithSecret(2, 17)`, () => m.checkPublicBoolWithSecret(2, 17));

  // Hostile Bufs (constructed via mkU8Buf / mkU32Buf)
  const badBufE = m.mkU8Buf(7);
  const cellE = writeU32s([Number(badBufE), 0]);
  expectTrap(`${label}: &Buf<E>(7)`, () => m.checkRefBufE(cellE));
  expectTrap(`${label}: Buf<E>(7)`, () => m.checkOwnBufE(badBufE));

  const badBufS = m.mkU32Buf(4);
  const cellS = writeU32s([Number(badBufS), 0]);
  expectTrap(`${label}: &Buf<Slot>(4)`, () => m.checkRefBufSlot(cellS));
  expectTrap(`${label}: Buf<Slot>(4)`, () => m.checkOwnBufSlot(badBufS));

  const hugeBufS = m.mkU32Buf(100000000);
  const cellH = writeU32s([Number(hugeBufS), 0]);
  expectTrap(`${label}: &Buf<Slot>(1e8)`, () => m.checkRefBufSlot(cellH));

  // Hostile UTF-8 String (0xFF) vs valid UTF-8 ("A")
  const u64 = (v) => Array.isArray(v) ? v[0] : Number(v);
  const okStr = m.mkU8Buf(65);
  const cellOkStr = writeU32s([Number(okStr), 0]);
  if (u64(m.checkRefStr(cellOkStr)) !== 1) throw new Error(`${label}: valid &String`);
  if (u64(m.checkOwnStr(okStr)) !== 1) throw new Error(`${label}: valid String`);
  const badStr = m.mkU8Buf(0xFF);
  const cellBadStr = writeU32s([Number(badStr), 0]);
  expectTrap(`${label}: &String(0xFF)`, () => m.checkRefStr(cellBadStr));
  expectTrap(`${label}: String(0xFF)`, () => m.checkOwnStr(badStr));

  console.log(`ok: ${label} hostile boundary checks trapped cleanly`);
}

// 1. JS target
let jsOff = 4096;
const jsInst = mod.instantiate();
runChecks(jsInst.exports, () => jsInst.memory.buffer, (n) => {
  const p = jsOff; jsOff = (jsOff + Math.max(8, n) + 7) & ~7; return p;
}, "JS", false);

// 2. Wasm target
for (const [name, file] of [["wasm", "./boundary.wasm"], ["wasm-direct", "./boundary_direct.wasm"]]) {
  const bytes = readFileSync(file);
  const { instance } = await WebAssembly.instantiate(bytes, {});
  let off = 4096;
  runChecks(instance.exports, () => instance.exports.memory.buffer, (n) => {
    const p = off; off = (off + Math.max(8, n) + 7) & ~7; return p;
  }, name, true);
}
"""

REJECT_CASES = [
    ("extern_buf_enum", """
enum E { A, B }
pure extern fun bad(): Buf<E>
export fun f(): U64 = 0u64
""", "enums, Option and Result at an extern boundary"),
    ("extern_rec_enum", """
enum E { A, B }
data WrapE(val e: E)
pure extern fun bad(): WrapE
export fun f(): U64 = 0u64
""", "enums, Option and Result at an extern boundary"),
    ("extern_mut_vc", """
value class Slot(val i: U32) requires i < 4u32
pure extern fun bad(s: &mut Slot)
export fun f(): U64 = 0u64
""", "value class with `requires` in `&mut` parameter"),
    ("extern_mut_buf_vc", """
value class Slot(val i: U32) requires i < 4u32
pure extern fun bad(b: &mut Buf<Slot>)
export fun f(): U64 = 0u64
""", "value class with `requires` in `&mut` parameter"),
    ("extern_mut_slice_vc", """
value class Slot(val i: U32) requires i < 4u32
pure extern fun bad(s: &mut Slice<Slot>)
export fun f(): U64 = 0u64
""", "value class with `requires` in `&mut` parameter"),
    ("export_buf_map", """
export fun bad(b: &Buf<Map<U64, U64>>): U64 = b.len
""", "at an export or extern boundary"),
    ("while_cond_move", """
fun take(x: Bytes): Bool = false
export fun probe(): U64 {
  var b = x"01"
  while (take(b)) decreases (1u64) { b = Bytes() }
  b.len
}
""", "was moved"),
]


def run(cmd, cwd=None, check=True):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if check and r.returncode != 0:
        raise RuntimeError(f"command failed ({r.returncode}): {' '.join(cmd)}\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}")
    return r


def main():
    with tempfile.TemporaryDirectory(prefix="clever-boundary-") as d:
        src = os.path.join(d, "boundary.clvr")
        with open(src, "w") as f:
            f.write(BOUNDARY_CLVR)

        # 1. C target: -O0, -O2, and ASan+UBSan
        c_file = os.path.join(d, "boundary.c")
        run([CLEVER, "c", src, "-o", c_file])
        harness = os.path.join(d, "harness.c")
        with open(harness, "w") as f:
            f.write(C_HARNESS)
        for label, flags in [
            ("C -O0", ["-O0"]),
            ("C -O2", ["-O2"]),
            ("C -O2 ASan+UBSan", ["-O2", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]),
        ]:
            exe = os.path.join(d, "harness_" + label.replace(" ", "_").replace("+", "_"))
            run([CC, *flags, "-I", d, harness, "-o", exe])
            r = run([exe])
            print(f"[{label}] {r.stdout.strip()}")

        # 2. JS, Wasm, Wasm-direct
        if NODE:
            run([CLEVER, "js", src, "-o", os.path.join(d, "boundary.mjs")])
            run([CLEVER, "wasm", src, "-o", os.path.join(d, "boundary.wasm")])
            run([CLEVER, "wasm", "--direct", src, "-o", os.path.join(d, "boundary_direct.wasm")])
            js_file = os.path.join(d, "run.mjs")
            with open(js_file, "w") as f:
                f.write(JS_HARNESS)
            r = run([NODE, js_file], cwd=d)
            for line in r.stdout.strip().splitlines():
                print(line)

        # 3. Compile-time boundary rejection cases
        for name, code, expect_sub in REJECT_CASES:
            p = os.path.join(d, f"{name}.clvr")
            with open(p, "w") as f:
                f.write(code)
            r = run([CLEVER, "check", p], check=False)
            combined = r.stdout + r.stderr
            if r.returncode == 0 or expect_sub not in combined:
                raise RuntimeError(f"FAIL reject {name}: rc={r.returncode}, expected '{expect_sub}', got:\n{combined}")
        print(f"ok: all {len(REJECT_CASES)} extern/export boundary rejection cases passed")


if __name__ == "__main__":
    main()
