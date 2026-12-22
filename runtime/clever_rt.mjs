// Clever JS runtime (SPEC-v3 §11.2). `clever js` prints this file into every module it
// emits: the part before `BEGIN INSTANCE` at module level, the part between the two markers
// inside `instantiate`, where the generated functions see `u8`, `dv` and `SP` as closure
// variables. The file is also a valid ES module on its own (the instance part is wrapped in
// `clvInstanceTemplate`), so `node --check runtime/clever_rt.mjs` checks its syntax.
//
// Values. A Flow module legalized for `w32` has only `bv 32` values and 32-bit pointers;
// both are JS numbers kept in [0, 2^32) (every operation ends in `>>> 0`).
//
// Memory. One ArrayBuffer, little-endian, accessed through a DataView (out-of-range accesses
// throw RangeError, never a trap). Layout: [0, 16) unused; the data segments; the stack
// (`alloca`, `stackSize` bytes, freed on return; more is the trap `stack overflow`); then `__heap_base`, above which a host
// places its buffers; the heap starts at the end of memory at the first `halloc`, as on
// wasm32 (runtime/clever_heap.h), so host buffers are never reused. Growing memory replaces
// the buffer, and `u8`/`dv` with it.
//
// Heap accounting (SPEC-v3 §2.4, §2.5): a block of `s` bytes costs `alignUp(s, 16) + 16`
// against the heap limit; an allocation above the limit is the trap `out of memory`.
// Size-class free lists (powers of two from 32 bytes, a 16-byte prefix holding the class and
// the size), as on wasm32: `halloc`'s blocks are zero-filled; `hrealloc(p, size)`
// (`Inst.hrealloc`) keeps a block in place while it fits its power of two, else moves it
// (`copyWithin`), and leaves the new bytes unspecified (never cleared). With the environment
// variable CLEVER_HEAP_POISON=1 (Node) those bytes are 0xA5, as a `-DCLEVER_HEAP_POISON` C
// build makes them, for the poison differential tests.
//
// Arenas (SPEC-v3 §2.6): `arenaEnter` opens one; while one is open `halloc` (and `hrealloc`
// of nothing) gives a block of the innermost, marked with the arena's depth in its prefix;
// `hfree` of an arena block does nothing; `hrealloc` of one makes a new block of the same
// arena (the old one stays counted); `arenaExit` takes the arena's whole cost off the
// counter and returns its blocks to the free lists. The same accounting as the interpreter.

/** A Clever trap: `reason` is the interpreter's text (e.g. "overflow"). */
export class CleverTrap extends Error {
  constructor(reason) {
    super(`trap: ${reason}`);
    this.name = "CleverTrap";
    this.reason = reason;
  }
}

/** The bytes of a hex string. */
function clvHex(s) {
  const out = new Uint8Array(s.length >>> 1);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(s.substr(2 * i, 2), 16);
  return out;
}

// Floats (SPEC-v3 §5.7). Pure helpers live at module level; stateful helpers that use the
// scratch DataView `clvFV` and high-limb register `clvFH` live per-instance inside
// `instantiate` so concurrent / reentrant instances cannot clobber each other.
// Every 32-bit value inside generated code is a canonical signed `int32` (`| 0`).
/** IEEE comparison `op` (0 eq, 1 ne, 2 lt, 3 le, 4 gt, 5 ge) as 0/1. */
function clvFCmp(op, x, y) {
  switch (op) {
    case 0: return x === y ? 1 : 0;
    case 1: return x !== y ? 1 : 0;
    case 2: return x < y ? 1 : 0;
    case 3: return x <= y ? 1 : 0;
    case 4: return x > y ? 1 : 0;
    default: return x >= y ? 1 : 0;
  }
}
/** Bits (a bigint) of the format (eb, mb) of sign `neg` and value `m * 2^e` (bigint m >= 0),
 * rounded once to nearest, ties to even (as `Clever/Prim/SoftFloat.lean` `round`). */
function clvFRound(eb, mb, neg, m, e) {
  const B = BigInt, bias = (1 << (eb - 1)) - 1, sg = neg ? 1n << B(eb + mb) : 0n;
  if (m === 0n) return sg;
  const top = e + m.toString(2).length - 1;
  let q = Math.max(top - mb, 1 - bias - mb);
  let k;
  if (q <= e) k = m << B(e - q);
  else {
    const s = B(q - e);
    k = m >> s;
    const r = m & ((1n << s) - 1n), half = 1n << (s - 1n);
    if (r > half || (r === half && (k & 1n) === 1n)) k += 1n;
    if (k === 1n << B(mb + 1)) { k >>= 1n; q += 1; }
  }
  if (k < 1n << B(mb)) return sg | k;
  const be = q + mb + bias;
  if (be >= (1 << eb) - 1) return sg | (B((1 << eb) - 1) << B(mb));
  return sg | (B(be) << B(mb)) | (k - (1n << B(mb)));
}
/** Decode bits `x` (bigint) of (eb, mb): ["nan"] | ["inf", neg] | ["fin", neg, m, e]. */
function clvFDecode(eb, mb, x) {
  const B = BigInt, neg = ((x >> B(eb + mb)) & 1n) === 1n;
  const ef = Number((x >> B(mb)) & ((1n << B(eb)) - 1n)), fr = x & ((1n << B(mb)) - 1n);
  const bias = (1 << (eb - 1)) - 1;
  if (ef === (1 << eb) - 1) return fr === 0n ? ["inf", neg] : ["nan"];
  if (ef === 0) return ["fin", neg, fr, 1 - bias - mb];
  return ["fin", neg, fr | (1n << B(mb)), ef - bias - mb];
}
/** `a * b + c` rounded once, on bigint bits of (eb, mb). */
function clvFFmaBits(eb, mb, a, b, c) {
  const B = BigInt, qnan = (((1n << B(eb)) - 1n) << B(mb)) | (1n << B(mb - 1));
  const inf = (n) => (n ? 1n << B(eb + mb) : 0n) | (((1n << B(eb)) - 1n) << B(mb));
  const x = clvFDecode(eb, mb, a), y = clvFDecode(eb, mb, b), z = clvFDecode(eb, mb, c);
  if (x[0] === "nan" || y[0] === "nan" || z[0] === "nan") return qnan;
  const zero = (v) => v[0] === "fin" && v[2] === 0n;
  if ((x[0] === "inf" && zero(y)) || (y[0] === "inf" && zero(x))) return qnan;
  const np = x[1] !== y[1];
  if (x[0] === "inf" || y[0] === "inf") {
    if (z[0] === "inf" && z[1] !== np) return qnan;
    return inf(np);
  }
  if (z[0] === "inf") return c;
  const pm = x[2] * y[2], pe = x[3] + y[3];
  const e = Math.min(pe, z[3]);
  const P = (np ? -pm : pm) << B(pe - e), C = (z[1] ? -z[2] : z[2]) << B(z[3] - e);
  const s = P + C;
  if (s === 0n) return (pm === 0n && z[2] === 0n && np && z[1]) ? 1n << B(eb + mb) : 0n;
  return clvFRound(eb, mb, s < 0n, s < 0n ? -s : s, e);
}
/** The truncation toward zero of the float `x` (a JS number) to `dbits` bits, as limbs, or
 * `undefined` when it does not fit (NaN, ±∞, out of range). */
function clvFTrunc(signed, dbits, x) {
  if (!Number.isFinite(x)) return undefined;
  const t = BigInt(Math.trunc(x));
  const lo = signed ? -(1n << BigInt(dbits - 1)) : 0n;
  const hi = signed ? (1n << BigInt(dbits - 1)) - 1n : (1n << BigInt(dbits)) - 1n;
  if (t < lo || t > hi) return undefined;
  return BigInt.asUintN(dbits, t);
}
function clvFToIntOk(signed, dbits, x) { return clvFTrunc(signed, dbits, x) === undefined ? 0 : 1; }

// Conversions of the typed API (`instantiate(..).api`, SPEC-v3 §11.2): a JS value to the
// w32 ABI's limbs and back.

/** An integer argument of `bits` bits (a number, or a bigint for 64 and 128) as limbs. */
function clvArg(x, bits) {
  if (bits === 1) return [x ? 1 : 0];
  if (bits <= 32) {
    const v = typeof x === "bigint" ? Number(BigInt.asUintN(bits, x)) : x;
    return [bits === 32 ? v >>> 0 : (v & ((1 << bits) - 1)) >>> 0];
  }
  const v = BigInt.asUintN(bits, BigInt(x));
  const out = [];
  for (let k = 0; k < bits / 32; k++) out.push(Number((v >> BigInt(32 * k)) & 0xffffffffn));
  return out;
}

/** A result of `bits` bits from the limbs `r` (a number or an array): a number up to 32
 * bits, a bigint above; `signed` reads two's complement. */
function clvRes(r, bits, signed) {
  const v = Array.isArray(r) ? r : [r];
  if (bits === 1) return v[0] !== 0;
  if (bits <= 32) {
    const x = v[0] >>> 0;
    return signed ? (bits === 32 ? x | 0 : (x << (32 - bits)) >> (32 - bits)) : x;
  }
  let x = 0n;
  for (let k = 0; k < bits / 32; k++) x |= BigInt(v[k] >>> 0) << BigInt(32 * k);
  return signed ? BigInt.asIntN(bits, x) : x;
}

/** A float as `clever run` prints it (SPEC-v3 §0.8 F7): its bits, NaN canonical. */
function clvFRender(x, bits) {
  if (Number.isNaN(x)) return bits === 32 ? "f32:0x7fc00000" : "f64:0x7ff8000000000000";
  const fv = new DataView(new ArrayBuffer(8));
  if (bits === 32) {
    fv.setFloat32(0, x, true);
    return "f32:0x" + fv.getUint32(0, true).toString(16).padStart(8, "0");
  }
  fv.setFloat64(0, x, true);
  return "f64:0x" + fv.getUint32(4, true).toString(16).padStart(8, "0") +
    fv.getUint32(0, true).toString(16).padStart(8, "0");
}

// Running a module as a script (`node f.mjs FN ARGS...`): the export FN of the typed API is
// called on ARGS written as for `clever run` (`42`, `0xff`, `-5`, `1_000`, `true`, `()`, and
// for bytes `[1, 2, 3]`), and the output is `clever run`'s: the result (`Value.render`:
// decimal, `true`, `()`, an owned `Bytes` as `x"0a0b"`), then `name = value` per `&mut`
// parameter (bytes as `[1, 2]`); a trap prints `trap: REASON` and exits with 3.

/** One argument of kind `k` ("bool", "uN", "iN", "bytes", "mbytes", "unit") from its text. */
function clvParseArg(k, s) {
  s = s.trim();
  if (k === "bool") {
    if (s === "true" || s === "false") return s === "true";
  } else if (/^[ui][0-9]+$/.test(k)) {
    // an integer of the type's range: `uN` in [0, 2^N), `iN` in [-2^(N-1), 2^(N-1))
    const t = s.replaceAll("_", "");
    const bits = BigInt(k.slice(1));
    if (/^-?(0x[0-9a-fA-F]+|[0-9]+)$/.test(t)) {
      const v = t.startsWith("-") ? -BigInt(t.slice(1)) : BigInt(t);
      const lo = k[0] === "u" ? 0n : -(1n << (bits - 1n));
      const hi = k[0] === "u" ? 1n << bits : 1n << (bits - 1n);
      if (v >= lo && v < hi) return v;
    }
  } else if (k === "f32" || k === "f64") {
    // a float: its bits (`f32:0x3fc00000`, as `clever run` prints it) or a decimal
    const bits = Number(k.slice(1));
    const fv = new DataView(new ArrayBuffer(8));
    const fromBits = (b) => {
      if (bits === 32) { fv.setUint32(0, Number(b) >>> 0, true); return fv.getFloat32(0, true); }
      fv.setUint32(0, Number(b & 0xffffffffn) >>> 0, true);
      fv.setUint32(4, Number(b >> 32n) >>> 0, true);
      return fv.getFloat64(0, true);
    };
    const m = s.match(/^f(32|64):(0x[0-9a-fA-F]+)$/);
    if (m !== null && Number(m[1]) === bits) {
      const b = BigInt(m[2]);
      if (b < 1n << BigInt(bits)) return fromBits(b);
    } else {
      const d = s.match(/^(-?)([0-9]+)(?:\.([0-9]+))?(?:[eE]([-+]?[0-9]+))?$/);
      if (d !== null) {
        // the decimal rounded once to the format (not through binary64: no double rounding);
        // cap exponent and significant digits to prevent BigInt memory/CPU DoS
        const neg = d[1] === "-";
        const frac = d[3] ?? "";
        const raw = (d[2] + frac).replace(/^0+/, "");
        if (raw === "") return neg ? -0 : 0;
        let trimmed = raw.replace(/0+$/, "");
        const tz = raw.length - trimmed.length;
        const exp = d[4] === undefined ? 0 : Number(d[4]);
        let e10 = exp - frac.length + tz;
        const maxExp = bits === 32 ? 45 : 315;
        const minExp = bits === 32 ? -55 : -335;
        const mag = e10 + trimmed.length;
        if (!Number.isFinite(exp) || mag > maxExp) return neg ? -Infinity : Infinity;
        if (mag < minExp) return neg ? -0 : 0;
        if (trimmed.length > 800) {
          e10 += trimmed.length - 801;
          trimmed = trimmed.slice(0, 800) + "1";
        }
        const [eb, mb] = bits === 32 ? [8, 23] : [11, 52];
        const mant = BigInt(trimmed);
        const num = e10 >= 0 ? mant * 10n ** BigInt(e10) : mant, den = e10 >= 0 ? 1n : 10n ** BigInt(-e10);
        const k = mb + 4 + den.toString(2).length, n = num << BigInt(k), q = n / den;
        const r = n % den === 0n ? clvFRound(eb, mb, neg, q, -k)
          : clvFRound(eb, mb, neg, 2n * q + 1n, -k - 1);
        return fromBits(r);
      }
    }
  } else if (k === "bytes" || k === "mbytes") {
    if (s.startsWith("[") && s.endsWith("]")) {
      const xs = s.slice(1, -1).split(",").map((x) => x.trim()).filter((x) => x !== "");
      if (xs.every((x) => /^(0x[0-9a-fA-F]+|[0-9]+)$/.test(x.replaceAll("_", "")) &&
          Number(x.replaceAll("_", "")) < 256)) {
        return Uint8Array.from(xs.map((x) => Number(x.replaceAll("_", ""))));
      }
    }
  } else if (k === "unit") {
    if (s === "()") return undefined;
  }
  throw new Error(`clever: cannot read ${JSON.stringify(s)} as ${k}`);
}

/** `Value.render` of a typed-API value of kind `k`. */
function clvRender(k, v) {
  if (k === "unit") return "()";
  if (k === "bool") return v ? "true" : "false";
  if (k === "f32" || k === "f64") return clvFRender(v, Number(k.slice(1)));
  if (k === "mbytes") return "[" + Array.from(v).join(", ") + "]"; // a slice
  if (k === "bytes") {
    return 'x"' + Array.from(v, (b) => b.toString(16).padStart(2, "0")).join("") + '"';
  }
  return String(v);
}

/** The script entry: `sigs[name] = [[[param, kind], ...], resultKind]`; `ioMain`: the program
 * has `main(io: Io)`, which a JS module does not run (SPEC-v3 §11.7). */
function clvRunMain(instantiate, sigs, argv, ioMain = false) {
  const [fn, ...args] = argv;
  const sig = fn === undefined ? undefined : sigs[fn];
  if (sig === undefined) {
    if (ioMain && fn === "main")
      console.error("clever: main(io: Io) does not run in a JS module (it has no world); " +
                    "use `clever run F main` or `clever c F --exe` (SPEC-v3 §11.7)");
    console.error(`usage: node MODULE.mjs FN ARGS...; FN one of: ${Object.keys(sigs).join(", ")}`);
    return 2;
  }
  const [ps, rk] = sig;
  if (args.length !== ps.length) {
    console.error(`clever: ${fn} takes ${ps.length} arguments, got ${args.length}`);
    return 2;
  }
  let vals;
  try {
    vals = ps.map(([, k], i) => clvParseArg(k, args[i]));
  } catch (e) {
    console.error(e.message);
    return 2;
  }
  const { api } = instantiate();
  let r;
  try {
    r = api[fn](...vals);
  } catch (e) {
    if (e instanceof CleverTrap) {
      console.log(`trap: ${e.reason}`);
      return 3;
    }
    // the engine's own stack ran out (deeper recursion than the thread's stack holds):
    // the trap `stack overflow`, as on the other targets (SPEC-v3 §11.7)
    if (clvIsStackExhaustion(e)) {
      console.log("trap: stack overflow");
      return 3;
    }
    throw e;
  }
  const lines = [clvRender(rk, r)];
  ps.forEach(([n, k], i) => { if (k === "mbytes") lines.push(`${n} = ${clvRender(k, vals[i])}`); });
  console.log(lines.join("\n"));
  return 0;
}

/** Is `e` V8's stack exhaustion (not a DataView range error, which is a bug)? */
function clvIsStackExhaustion(e) {
  return e instanceof RangeError && /call stack size/i.test(String(e.message));
}

/** The worker module's specifier, in a variable so that a bundler for the web does not try
 * to resolve it (the script entry runs only under node). */
const clvWorkerThreads = "node:worker_threads";

/** Thread stack of a script run (SPEC-v3 §11.7: 10^4-deep recursion needs more than node's
 * default of about 1 MB). */
const clvScriptStackMb = 60;

/** `node f.mjs FN ARGS...`: `clvRunMain` on a worker thread with a `clvScriptStackMb` stack
 * (`url`: this module's own URL, which the worker loads; it sees `workerData.clvScript` and
 * runs the call). Where no worker can be started, the call runs on this thread. */
async function clvRunScript(instantiate, sigs, url, argv, ioMain = false) {
  let wt;
  try { wt = await import(clvWorkerThreads); } catch { wt = undefined; }
  if (wt !== undefined && !wt.isMainThread && wt.workerData?.clvScript) {
    wt.parentPort.postMessage(clvRunMain(instantiate, sigs, wt.workerData.argv, ioMain));
    return;
  }
  if (wt === undefined) { process.exitCode = clvRunMain(instantiate, sigs, argv, ioMain); return; }
  let w;
  try {
    w = new wt.Worker(new URL(url), { workerData: { clvScript: true, argv },
                             resourceLimits: { stackSizeMb: clvScriptStackMb } });
  } catch {
    process.exitCode = clvRunMain(instantiate, sigs, argv, ioMain);
    return;
  }
  let code;
  w.on("message", (c) => { code = c; });
  w.on("error", (e) => {
    // an uncaught error of the worker (the module's own bug): reported as node reports one
    console.error(e);
    code = 1;
  });
  w.on("exit", (c) => { process.exitCode = code ?? (c || 1); });
}

function clvInstanceTemplate(L) {
  // BEGIN INSTANCE
  // Per-instance float scratch buffer & high-limb register (reentrant-safe across instances).
  // All 32-bit limbs are returned as canonical signed `int32` (`| 0`).
  const clvFV = new DataView(new ArrayBuffer(8));
  let clvFH = 0;
  function clvF32(b) { clvFV.setUint32(0, b >>> 0, true); return clvFV.getFloat32(0, true); }
  function clvB32(f) { clvFV.setFloat32(0, f, true); return clvFV.getInt32(0, true); }
  function clvF64(lo, hi) {
    clvFV.setUint32(0, lo >>> 0, true); clvFV.setUint32(4, hi >>> 0, true);
    return clvFV.getFloat64(0, true);
  }
  function clvB64(f) {
    clvFV.setFloat64(0, f, true);
    clvFH = clvFV.getInt32(4, true);
    return clvFV.getInt32(0, true);
  }
  function clvFAdd32(a, b) { return clvB32(Math.fround(clvF32(a) + clvF32(b))); }
  function clvFSub32(a, b) { return clvB32(Math.fround(clvF32(a) - clvF32(b))); }
  function clvFMul32(a, b) { return clvB32(Math.fround(clvF32(a) * clvF32(b))); }
  function clvFDiv32(a, b) { return clvB32(Math.fround(clvF32(a) / clvF32(b))); }
  function clvFSqrt32(a) { return clvB32(Math.fround(Math.sqrt(clvF32(a)))); }
  function clvFAdd64(al, ah, bl, bh) { return clvB64(clvF64(al, ah) + clvF64(bl, bh)); }
  function clvFSub64(al, ah, bl, bh) { return clvB64(clvF64(al, ah) - clvF64(bl, bh)); }
  function clvFMul64(al, ah, bl, bh) { return clvB64(clvF64(al, ah) * clvF64(bl, bh)); }
  function clvFDiv64(al, ah, bl, bh) { return clvB64(clvF64(al, ah) / clvF64(bl, bh)); }
  function clvFSqrt64(al, ah) { return clvB64(Math.sqrt(clvF64(al, ah))); }
  function clvFFma32(a, b, c) {
    return Number(clvFFmaBits(8, 23, BigInt(a >>> 0), BigInt(b >>> 0), BigInt(c >>> 0))) | 0;
  }
  function clvFFma64(al, ah, bl, bh, cl, ch) {
    const j = (lo, hi) => (BigInt(hi >>> 0) << 32n) | BigInt(lo >>> 0);
    const r = clvFFmaBits(11, 52, j(al, ah), j(bl, bh), j(cl, ch));
    clvFH = Number(r >> 32n) | 0;
    return Number(r & 0xffffffffn) | 0;
  }
  function clvFOfInt(signed, sbits, dbits, lo, hi) {
    let v = (BigInt(hi >>> 0) << 32n) | BigInt(lo >>> 0);
    v = signed ? BigInt.asIntN(sbits, v) : BigInt.asUintN(sbits, v);
    const neg = v < 0n;
    const r = dbits === 32 ? clvFRound(8, 23, neg, neg ? -v : v, 0) : clvFRound(11, 52, neg, neg ? -v : v, 0);
    clvFH = Number(r >> 32n) | 0;
    return Number(r & 0xffffffffn) | 0;
  }
  function clvFToInt(signed, dbits, x) {
    const r = clvFTrunc(signed, dbits, x);
    if (r === undefined) { clvFH = 0; return 0; }
    clvFH = Number(r >> 32n) | 0;
    return Number(r & 0xffffffffn) | 0;
  }
  function clvFToBits32(a) {
    a >>>= 0;
    return ((a & 0x7fffffff) > 0x7f800000 ? 0x7fc00000 : a) | 0;
  }
  function clvFToBits64(lo, hi) {
    lo >>>= 0; hi >>>= 0;
    const m = hi & 0x7fffffff;
    if (m > 0x7ff00000 || (m === 0x7ff00000 && lo !== 0)) { clvFH = 0x7ff80000; return 0; }
    clvFH = hi | 0;
    return lo | 0;
  }
  function clvFArg(x, bits) {
    if (bits === 32) return [clvB32(Math.fround(x)) >>> 0];
    const lo = clvB64(x);
    return [lo >>> 0, clvFH >>> 0];
  }
  function clvFRes(r, bits) {
    const v = Array.isArray(r) ? r : [r];
    return bits === 32 ? clvF32(v[0]) : clvF64(v[0], v[1]);
  }

  let buf = new ArrayBuffer(L.initialBytes);
  let u8 = new Uint8Array(buf);
  let dv = new DataView(buf);
  for (const [at, hex] of L.datas) u8.set(clvHex(hex), at);
  const stackBase = L.stackBase;
  const stackEnd = L.stackBase + L.stackSize;
  let SP = stackBase;

  /** Grow memory to at least `bytes` bytes (whole 64 KiB pages). */
  function grow(bytes) {
    if (bytes <= buf.byteLength) return;
    const size = Math.ceil(bytes / 65536) * 65536;
    // 2 GiB: every address is a non-negative `int32` (the generated code's representation)
    if (size > 0x80000000) throw new Error("clever: memory exhausted (2 GiB)");
    const nb = new ArrayBuffer(size);
    new Uint8Array(nb).set(u8);
    buf = nb;
    u8 = new Uint8Array(buf);
    dv = new DataView(buf);
  }

  /** Fresh zero-filled stack memory, freed when the calling function returns. */
  function alloca(size, align) {
    const p = Math.ceil(SP / align) * align;
    if (p + size > stackEnd) throw new CleverTrap("stack overflow");
    SP = p + size;
    u8.fill(0, p, p + size);
    return p;
  }

  let heapUsed = 0, heapTop = 0, heapEnd = 0;
  const heapFree = new Array(33).fill(0);
  const heapCost = (s) => Math.ceil(s / 16) * 16 + 16;
  const poison = typeof process !== "undefined" && !!process.env &&
    process.env.CLEVER_HEAP_POISON === "1";

  // the open arenas, innermost last: each its blocks and their cost
  const arenas = [];

  function arenaEnter() {
    arenas.push({ blocks: [], charged: 0 });
    return arenas.length;
  }

  function arenaExit(d) {
    if (d !== arenas.length) {
      throw new Error("clever: arenaExit of an arena that is not the innermost (a compiler bug)");
    }
    const a = arenas.pop();
    heapUsed -= a.charged;
    for (const p of a.blocks) blockFree(p);
  }

  /** A block of arena `d` (counted by the caller). */
  function arenaBlock(d, size, zero) {
    const a = arenas[d - 1];
    if (a === undefined) throw new Error("clever: a block of a closed arena (a compiler bug)");
    const p = blockAlloc(size, zero);
    dv.setUint32(p - 12, d, true);
    a.blocks.push(p);
    a.charged += heapCost(size);
    return p;
  }

  function halloc(size, align) {
    if (size > L.heapLimit || heapUsed + heapCost(size) > L.heapLimit) {
      throw new CleverTrap("out of memory");
    }
    heapUsed += heapCost(size);
    if (arenas.length !== 0) return arenaBlock(arenas.length, size, true);
    return blockAlloc(size);
  }

  function hfree(p) {
    if (dv.getUint32(p - 12, true) !== 0) return;
    heapUsed -= heapCost(dv.getFloat64(p - 8, true));
    blockFree(p);
  }

  /** `Inst.hrealloc`: `p = 0` is a fresh block; the limit is checked with `p` counted. */
  function hrealloc(p, size) {
    if (size > L.heapLimit || heapUsed + heapCost(size) > L.heapLimit) {
      throw new CleverTrap("out of memory");
    }
    if (p === 0) {
      heapUsed += heapCost(size);
      if (arenas.length !== 0) return arenaBlock(arenas.length, size, false);
      return blockAlloc(size, false);
    }
    const old = dv.getFloat64(p - 8, true);
    const d = dv.getUint32(p - 12, true);
    if (d !== 0) {
      heapUsed += heapCost(size);
      const n = arenaBlock(d, size, false);
      u8.copyWithin(n, p, p + Math.min(old, size));
      return n;
    }
    heapUsed += heapCost(size) - heapCost(old);
    if (size + 16 <= 2 ** dv.getUint32(p - 16, true)) {
      dv.setFloat64(p - 8, size, true);
      if (poison && size > old) u8.fill(0xa5, p + old, p + size);
      return p;
    }
    const n = blockAlloc(size, false);
    u8.copyWithin(n, p, p + Math.min(old, size));
    blockFree(p);
    return n;
  }

  /** A host buffer holding `bytes` (the typed API's `&Bytes`): a block of the same
   * allocator, not counted against the program's heap limit. */
  function hostBytes(bytes) {
    const p = blockAlloc(bytes.length);
    u8.set(bytes, p);
    return p;
  }

  /** A block of `size` bytes, zero-filled unless `zero` is false: size-class free lists,
   * as on wasm32. */
  function blockAlloc(size, zero = true) {
    const total = size + 16;
    let k = 5;
    while (2 ** k < total) k++;
    if (k >= 32) throw new Error("clever: heap block too large");
    let blk = heapFree[k];
    if (blk !== 0) {
      heapFree[k] = dv.getUint32(blk + 16, true);
      if (zero) u8.fill(0, blk, blk + 2 ** k);
      else if (poison) u8.fill(0xa5, blk + 16, blk + 2 ** k);
    } else {
      if (heapTop === 0) heapTop = heapEnd = buf.byteLength;
      const need = 2 ** k;
      if (heapEnd - heapTop < need) {
        if (buf.byteLength !== heapEnd) {
          heapTop = heapEnd = buf.byteLength;
        }
        // geometric: growing by the block alone copies the whole memory per 64 KiB (quadratic)
        grow(Math.max(heapTop + need, Math.min(buf.byteLength * 2, 0x80000000)));
        heapEnd = buf.byteLength;
      }
      blk = heapTop;
      heapTop += need;
      if (!zero && poison) u8.fill(0xa5, blk + 16, blk + need);
    }
    dv.setUint32(blk, k, true);
    dv.setUint32(blk + 4, 0, true);
    dv.setFloat64(blk + 8, size, true);
    return blk + 16;
  }

  function blockFree(p) {
    const blk = p - 16;
    const k = dv.getUint32(blk, true);
    dv.setUint32(blk + 16, heapFree[k], true);
    heapFree[k] = blk;
  }

  const memory = {
    get buffer() { return buf; },
    grow(pages) { const old = buf.byteLength / 65536; grow(buf.byteLength + pages * 65536); return old; },
  };
  // END INSTANCE
  return { memory, alloca, halloc, hfree, hrealloc, arenaEnter, arenaExit, hostBytes, blockFree, SP };
}

export {
  clvInstanceTemplate as _clvInstanceTemplate, clvArg as _clvArg, clvRes as _clvRes,
  clvRunMain as _clvRunMain,
};
