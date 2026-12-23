// The host of fix4_host_values.clvr: passes values outside the narrow types of exported
// parameters and extern results, on every wasm route and on JS. A `Bool` result
// must trap, an integer must be reduced to its width (`Bool` parameters: tests/effects/noabort_bool.mjs).
//
//   node tests/cases/fix4_host_values.mjs [CLEVER]     (default .lake/build/bin/clever)
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const clever = process.argv[2] ?? join(here, "../../.lake/build/bin/clever");
const out = mkdtempSync(join(tmpdir(), "fix4-host-"));
const src = join(out, "host_values.clvr");
writeFileSync(src, readFileSync(join(here, "fix4_host_values.clvr"), "utf8") + `
pure extern fun hostPair(x: U32): (Bool, U32)
pure extern fun hostWide(x: U32): (U64, Bool, U128, U8)
pure extern fun hostSecret(x: U32): Secret<U8>

export fun pairBool(k: U32): U32 {
  val (b, n) = hostPair(k)
  val t = [k, k +% 1u32]
  t[b.toU32()] +% n
}

// the checked results come after ones that are split into limbs
export fun lateBool(k: U32): U32 {
  val (a, b, c, d) = hostWide(k)
  val t = [k, k +% 1u32]
  t[b.toU32()] +% a.truncU32() +% c.truncU32() +% d.toU32()
}

export fun extSecret(k: U32): Secret<U32> = hostSecret(k).toU32()
`);

const TRAP = "trap";
// [export, argument, what the externs return, expected]
const cases = [
  ["index", 3, {}, 1],
  ["index", 259, {}, 1],
  ["index", 100000000, {}, 7],
  ["index", -1, {}, 7],
  ["word", 65536 + 5, {}, 5],
  ["word", -1, {}, 65535],
  ["negative", -1, {}, 1],
  ["negative", 255, {}, 1],
  ["negative", 256, {}, 0],
  ["pairBool", 10, { hostPair: [1, 5] }, 16],
  ["pairBool", 10, { hostPair: [0, 5] }, 15],
  ["pairBool", 10, { hostPair: [2, 5] }, TRAP],
  ["pairBool", 10, { hostPair: [100000000, 5] }, TRAP],
  ["lateBool", 10, { hostWide: [[1n], 1, [2n, 0n], 3] }, 17],
  ["lateBool", 10, { hostWide: [[1n], 1, [2n, 0n], 256 + 3] }, 17],
  ["lateBool", 10, { hostWide: [[1n], 2, [2n, 0n], 3] }, TRAP],
  ["extIndex", 9, { hostU8: 3 }, 1],
  ["extIndex", 9, { hostU8: 259 }, 1],
  ["extIndex", 9, { hostU8: 100000000 }, 9],
  ["extNegative8", 0, { hostI8: -1 }, 1],
  ["extNegative8", 0, { hostI8: 255 }, 1],
  ["extNegative8", 0, { hostI8: 256 }, 0],
  ["extNegative16", 0, { hostI16: -1 }, 1],
  ["extNegative16", 0, { hostI16: 65536 }, 0],
  ["extSecret", 0, { hostSecret: 257 }, 1],
];

// a 64-bit limb is one i64 on wasm and two 32-bit numbers on JS
const limbs = (xs, js) => xs.flatMap((x) =>
  js ? [Number(x & 0xffffffffn), Number(x >> 32n)] : [x]);
const flat = (r, js) => !Array.isArray(r) ? r :
  r.flatMap((x) => (Array.isArray(x) ? limbs(x, js) : [x]));

const routes = [];
for (const opt of [[], ["--no-opt"]]) {
  for (const route of ["--via-c", "--direct", "js"])
    routes.push([route, ...opt]);
}

let failed = 0;
for (const [route, ...opt] of routes) {
  const js = route === "js";
  const file = join(out, js ? `m${opt.length}.mjs` : `m${route}${opt.length}.wasm`);
  execFileSync(clever, js ? ["js", src, "-o", file, ...opt] : ["wasm", src, "-o", file, route, ...opt]);
  const make = js ? (await import(pathToFileURL(file))).instantiate : null;
  const module = js ? null : new WebAssembly.Module(readFileSync(file));
  for (const [fn, arg, host, want] of cases) {
    const env = new Proxy({}, {
      get: (_, name) => () => flat(host[name], js), has: () => true });
    let got;
    try {
      const inst = js ? make({ env }) : new WebAssembly.Instance(module, { env });
      got = inst.exports[fn](arg);
      if (typeof got === "boolean") got = got ? 1 : 0;
    } catch (e) {
      // an engine error (a wild access) is not a trap
      got = js ? (e.name === "CleverTrap" && /boundary/.test(e.message) ? TRAP : String(e))
        : (/unreachable/.test(e.message) ? TRAP : String(e));
    }
    if (got !== want) {
      failed++;
      console.log(`FAIL ${[route, ...opt].join(" ")}: ${fn}(${arg}): got ${got}, want ${want}`);
    }
  }
}
rmSync(out, { recursive: true });
console.log(`fix4_host_values: ${routes.length * cases.length - failed} ok, ${failed} failed`);
process.exit(failed ? 1 : 0);
