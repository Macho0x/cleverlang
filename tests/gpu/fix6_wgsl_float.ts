// Exact `F32` arithmetic of `clever wgsl` on a WebGPU device, against correctly rounded results.
//   deno run --unstable-webgpu --allow-read tests/gpu/fix6_wgsl_float.ts OPS.wgsl
// Exit code 1 on a mismatch, 0 with a `skip` line without a device.
const code = await Deno.readTextFile(Deno.args[0]);
const adapter = await navigator.gpu?.requestAdapter();
if (!adapter) {
  console.log("skip: no WebGPU device");
  Deno.exit(0);
}
const dev = await adapter.requestDevice();
let failed = false;
dev.addEventListener("uncapturederror", (e: any) => {
  console.log("ERROR", e.error.message);
  failed = true;
});

// x, y, z: special values against each other, then random bits of three kinds
const n = 1 << 17;
const special = [
  0, 0x80000000, 1, 0x80000001, 0x7fffff, 0x807fffff, 0x800000, 0x80800000, 0x1000000, 0x3f800000,
  0xbf800000, 0x3f7fffff, 0x3f800001, 0x40000000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000,
  0x7fc00000, 0x7f800001, 0x5f3759df, 0x0d000000, 0x33800000, 0x34000000, 0x1f800000, 0x20000001,
];
const x = new Uint32Array(n), y = new Uint32Array(n), z = new Uint32Array(n);
let s = 0x2545f491;
const rnd = () => {
  s ^= s << 13;
  s ^= s >>> 17;
  s ^= s << 5;
  return s >>> 0;
};
const near = (e: number) => ((rnd() & 0x807fffff) | ((e + (rnd() % 5)) << 23)) >>> 0;
const k = special.length;
for (let i = 0; i < n; i++) {
  if (i < k * k * k) {
    [x[i], y[i], z[i]] = [special[i % k], special[Math.floor(i / k) % k], special[Math.floor(i / k / k)]];
  } else if (i % 4 === 0) {
    [x[i], y[i], z[i]] = [rnd(), rnd(), rnd()]; // any bits
  } else if (i % 4 === 1) {
    [x[i], y[i], z[i]] = [near(125), near(125), near(125)]; // cancellation, ties
  } else if (i % 4 === 2) {
    [x[i], y[i], z[i]] = [near(62), near(62), near(0)]; // around the subnormals
  } else {
    [x[i], y[i], z[i]] = [rnd() & 0x807fffff, near(i % 8 === 3 ? 1 : 150), near(1)];
  }
}

const f = new Float32Array(1), u = new Uint32Array(f.buffer);
const val = (b: number) => (u[0] = b, f[0]);
const bits = (v: number) => (f[0] = v, Number.isNaN(v) ? 0x7fc00000 : u[0]);
// `+ - * / sqrt` in binary64 rounded to binary32 is the correctly rounded result; `fma` is not
const fixed = (b: number) => { // a finite value as an integer times 2^-149
  const e = (b >>> 23) & 0xff, m = BigInt(b & 0x7fffff);
  const v = e === 0 ? m : (m | 0x800000n) << BigInt(e - 1);
  return b >>> 31 ? -v : v;
};
const fma = (a: number, b: number, c: number): number => {
  const [va, vb, vc] = [val(a), val(b), val(c)];
  if (![va, vb, vc].every(Number.isFinite)) return bits(va * vb + vc);
  const exact = fixed(a) * fixed(b) + (fixed(c) << 149n); // times 2^-298
  if (exact === 0n) return bits(va * vb + vc);
  const mag = exact < 0n ? -exact : exact;
  const drop = BigInt(Math.max(mag.toString(2).length - 24, 149));
  let q = mag >> drop;
  const rem = mag - (q << drop), half = 1n << (drop - 1n);
  if (rem > half || (rem === half && (q & 1n))) q += 1n;
  const v = Number(q) * 2 ** (Number(drop) - 200) * 2 ** -98; // q has at most 24 bits: exact
  return bits(exact < 0n ? -v : v);
};
const want = (op: number, a: number, b: number, c: number): number => {
  const [va, vb] = [val(a), val(b)];
  switch (op) {
    case 0: return bits(va + vb);
    case 1: return bits(va - vb);
    case 2: return bits(va * vb);
    case 3: return bits(va / vb);
    case 4: return bits(Math.sqrt(va));
    default: return fma(a, b, c);
  }
};

const entry = code.match(/@compute[^\n]*\nfn (\w+)\(/)![1];
const module = dev.createShaderModule({ code });
const pipeline = await dev.createComputePipelineAsync({ layout: "auto", compute: { module, entryPoint: entry } });
const U = GPUBufferUsage, ops = 6;
const buffer = (d: Uint32Array, usage: number) => {
  const b = dev.createBuffer({ size: Math.max(16, d.byteLength), usage: usage | U.COPY_DST | U.COPY_SRC });
  dev.queue.writeBuffer(b, 0, d);
  return b;
};
const out = buffer(new Uint32Array(ops * n), U.STORAGE);
// count, base (two words), then the three captured lengths (two words each)
const params = buffer(new Uint32Array([n, 0, 0, n, 0, n, 0, n, 0, 0, 0, 0]), U.UNIFORM);
const all = [out, buffer(x, U.STORAGE), buffer(y, U.STORAGE), buffer(z, U.STORAGE), params,
  buffer(new Uint32Array(4), U.STORAGE)];
const group = dev.createBindGroup({
  layout: pipeline.getBindGroupLayout(0),
  entries: all.map((b, binding) => ({ binding, resource: { buffer: b } })),
});
const enc = dev.createCommandEncoder(), pass = enc.beginComputePass();
pass.setPipeline(pipeline);
pass.setBindGroup(0, group);
pass.dispatchWorkgroups(n / 64);
pass.end();
const back = dev.createBuffer({ size: 4 * ops * n, usage: U.COPY_DST | U.MAP_READ });
enc.copyBufferToBuffer(out, 0, back, 0, 4 * ops * n);
dev.queue.submit([enc.finish()]);
await back.mapAsync(GPUMapMode.READ);
const got = new Uint32Array(back.getMappedRange());
const hex = (v: number) => (v >>> 0).toString(16).padStart(8, "0");
["+", "-", "*", "/", "sqrt", "fma"].forEach((name, op) => {
  let bad = 0, first = "";
  for (let i = 0; i < n; i++) {
    const w = want(op, x[i], y[i], z[i]) >>> 0, g = got[ops * i + op];
    if (w === g) continue;
    if (!bad++) first = ` x=${hex(x[i])} y=${hex(y[i])} z=${hex(z[i])} want=${hex(w)} got=${hex(g)}`;
  }
  console.log(`${bad ? "FAIL" : "ok  "} ${name}: ${bad} of ${n} differ${first}`);
  failed ||= bad > 0;
});
Deno.exit(failed ? 1 : 0);
