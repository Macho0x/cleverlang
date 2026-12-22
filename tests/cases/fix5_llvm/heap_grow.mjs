import fs from "fs";
const { instance } = await WebAssembly.instantiate(fs.readFileSync(process.argv[2]), {});
const x = instance.exports, m = x.memory;
let bad = 0;
const hosts = [];
for (const n of [64n, 100000n, 40n, 700000n, 65536n]) {
  if (x.work(n) !== n * 0xeen) bad++;
  const at = m.grow(1) * 65536;                       // the host's own page
  new Uint8Array(m.buffer, at, 65536).fill(0x11);
  hosts.push(at);
}
if (x.work(100000n) !== 23800000n) bad++;
for (const at of hosts) for (const b of new Uint8Array(m.buffer, at, 65536)) if (b !== 0x11) bad++;
console.log(bad ? `heap_grow: FAIL (${bad})` : "heap_grow: ok");
process.exit(bad ? 1 : 0);
