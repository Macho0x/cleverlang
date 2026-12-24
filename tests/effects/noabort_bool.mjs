// The host of noabort_bool.clvr: every nonzero value is `true`, on wasm and on JS.
//   node noabort_bool.mjs A.wasm B.wasm M.mjs
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
const [via, direct, js] = process.argv.slice(2);
const wasm = (f) => new WebAssembly.Instance(new WebAssembly.Module(readFileSync(f)), {}).exports;
const { instantiate } = await import(pathToFileURL(js));
const routes = { wasm: wasm(via), "wasm --direct": wasm(direct), js: instantiate().exports };
let bad = 0;
for (const [name, x] of Object.entries(routes)) {
  for (const v of [0, 1, 2, 255, 256, 65536, -1, -2147483648, false, true]) {
    const want = Number(v !== 0 && v !== false);
    const got = [x.number(v), x.secretNumber(v), x.same(v, 1), x.same(1, v), x.same(v, 0)].map(Number);
    if (name !== "js") got.push(Number(x.pick(7n, v)) / 7);
    const all = [want, want, want, want, 1 - want, want].slice(0, got.length);
    if (String(got) !== String(all)) { bad = 1; console.log(`FAIL ${name}: ${v}: got ${got}, want ${all}`); }
  }
}
process.exit(bad);
