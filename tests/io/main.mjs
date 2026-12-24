// SPEC-v3 §4.4, §4.9: a wasm host for programs with `main(io: Io)`: the members of the
// standard capabilities as imports of module `env`, as runtime/clever_io.c implements them
// (CLEVER_CLOCK / CLEVER_SEED fix the oracles), standard input from this process.
// `node main.mjs prog.wasm` builds the run's `Io` above `__heap_base` (standard output 1,
// standard error 2, every counter 0), gives every other parameter of `clever_main` a zeroed
// 4 KiB block (the zero model value of a capability), and calls it. The arguments after the
// module are the program's (`Io.args`). Files (`Fs`) are confined to CLEVER_ROOT (else the
// current directory) with the path rules of runtime/clever_io.c; the network (`Net`) is the
// oracle of CLEVER_NET, as in the interpreter: Node has no blocking sockets, so without
// CLEVER_NET every network operation fails. Added 2026-11-15 (SPEC-v3 §4.13): `In.read`,
// `Clock.wallNow`, mode 3, `readAt`/`writeAt`/`seek`/`truncate`/`sync`/`syncDir`/`rename`/
// `mtime` (each handle keeps its own position, as a file descriptor does), the environment
// (`Io.args.env`), the oracle's `listenOn`/`connectTimeout`/`recvTimeout`/`shutdown`/
// `setNoDelay`/`peerAddr`, and the exit status of `main(io: Io): U8`. Added 2026-12-10:
// `stat` (lstat) and `readLink`.
// Then `create`, `setMode`, `copyOwner` and `links`.
import * as fs from "node:fs";
import { readFileSync, writeSync } from "node:fs";
import { join } from "node:path";

const M64 = (1n << 64n) - 1n;
let memory;
const dv = () => new DataView(memory.buffer);
const ld = (p) => dv().getBigUint64(p, true);
const st = (p, v) => dv().setBigUint64(p, BigInt.asUintN(64, v), true);
// I/O errors (SPEC-v3 §4.4): the first error number of standard input 0, output 1, error 2,
// and of a file operation that lost data 3. finish() reports them, as sysio_finish of
// lib/std/src/sys/console.clvr does.
const faults = [0, 0, 0, 0];
const note = (k, e) => { faults[k] ||= Math.abs(e.errno) || (e.code === "ERR_OUT_OF_RANGE" ? 22 : 5); };
// whether to repeat a transfer that threw `e`: interrupted, or the descriptor is not ready
// (Node cannot poll one, so look again a little later)
const again = (e) => {
  if (e.code === "EAGAIN") Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 5);
  return e.code === "EINTR" || e.code === "EAGAIN";
};
function input(o, dst, exact) {
  if (ld(o) !== 0n) return 0n;
  let n = 0;
  while (n < dst.length) {
    let got = 0, why = 0;
    try {
      got = fs.readSync(0, dst, n, dst.length - n, null);
    } catch (e) {
      if (again(e)) continue;
      note(0, e);
      why = Math.abs(e.errno) || 5;
    }
    if (got === 0) st(o + 16, BigInt(why));
    n += got;
    if (!exact || !got) break;
  }
  st(o + 8, ld(o + 8) + BigInt(n));
  return BigInt(n);
}
// how many bytes of `b` descriptor `fd` (1 or 2) took: all, unless it failed
function output(fd, b) {
  let n = 0;
  while (n < b.length) {
    try { n += writeSync(fd, b, n); } catch (e) {
      if (again(e)) continue;
      note(fd, e);
      break;
    }
  }
  return n;
}
function finish(status) {
  const reasons = { 5: "input/output error", 9: "bad file descriptor", 21: "is a directory",
    27: "file too large", 28: "no space left on device" };
  let code = status, quiet = 0;
  for (const [k, what] of [[0, "cannot read standard input"], [1, "cannot write standard output"],
      [3, "a file operation failed"]]) {
    const why = faults[k];
    if (!why) continue;
    if (k === 1 && why === 32) { quiet = 141; continue; }
    output(2, Buffer.from(`error: ${what}: ${reasons[why] ?? "error number " + why}\n`));
    code ||= 1;
  }
  return code || quiet;
}
const env = (n) => (process.env[n] ? BigInt(process.env[n]) : null);
const out = (log, bytes, nl) => {
  const fd = ld(log) === 2n ? 2 : 1;
  const b = nl ? Buffer.concat([Buffer.from(bytes), Buffer.from("\n")]) : Buffer.from(bytes);
  const n = output(fd, b);
  st(log + 8, ld(log + 8) + BigInt(n));
  st(log + 16, ld(log + 16) + (nl && n === b.length ? 1n : 0n));
};
const bytes = (p, n) => new Uint8Array(memory.buffer, p, Number(n));
function splitmix(seed, n) {
  let z = BigInt.asUintN(64, seed + (n + 1n) * 0x9E3779B97F4A7C15n);
  z = BigInt.asUintN(64, (z ^ (z >> 30n)) * 0xBF58476D1CE4E5B9n);
  z = BigInt.asUintN(64, (z ^ (z >> 27n)) * 0x94D049BB133111EBn);
  return z ^ (z >> 31n);
}
const FAIL = (1n << 64n) - 1n;
const AGAIN = FAIL - 1n;
const progArgs = process.argv.slice(3).map((a) => Buffer.from(a));
const root = process.env.CLEVER_ROOT || ".";
const dirs = [""];
const fdOf = new Map();   // handle -> { fd, mode, pos }
const scans = new Map();  // listing handle -> { rel, names, pos }
let nextScan = 1;
let nextH = 1;
// directory handle `d`'s path ("": the root), or null (no such handle, or released)
const dirOf = (d) => (Number(d) < dirs.length ? dirs[Number(d)] : null);
function relPath(dir, p, n) {
  const rel = Buffer.from(bytes(p, n)).toString("utf8");
  const base = dirOf(dir);
  if (base === null || rel.length === 0) return null;
  if (rel.split("/").some((c) => c === "" || c === "." || c === ".." || c.includes("\0"))) return null;
  return base ? base + "/" + rel : rel;
}
const host = (rel) => join(root, rel);
// the view's own directory for `.`, else the path below it
const selfOrPath = (o, p, n) => {
  const raw = Buffer.from(bytes(p, n));
  if (raw.length === 1 && raw[0] === 46) return dirOf(ld(o));
  return relPath(ld(o), p, n);
};
// an error of an operation on an open file: noted, unless the file cannot do this at all or not
// now. `whole`: truncate and sync, where a file of the wrong kind is EINVAL
const fileFault = (e, whole = false) => {
  if (["EINTR", "EAGAIN", "EBADF", "EISDIR", "ESPIPE", "EPIPE"].includes(e.code)) return;
  if (whole && ["EINVAL", "ENOTSUP", "EOPNOTSUPP", "EROFS"].includes(e.code)) return;
  note(3, e);
};
// `step(done)` transfers more after `done` bytes, until `n` are there or it answers 0: how
// many, or -1 when the first one failed
const transfer = (n, step) => {
  let done = 0;
  while (done < n) {
    try {
      const r = step(done);
      if (r === 0) break;
      done += r;
    } catch (e) {
      if (e.code === "EINTR") continue;
      fileFault(e);
      return done || -1;
    }
  }
  return done;
};
// up to buf.length bytes at `pos` (as far as the file goes)
const preadAll = (fd, buf, pos) =>
  transfer(buf.length, (k) => fs.readSync(fd, buf, k, buf.length - k, pos + k));
const pwriteAll = (fd, buf, pos) =>
  transfer(buf.length, (k) => fs.writeSync(fd, buf, k, buf.length - k, pos === null ? null : pos + k));
const answer = (n) => (n < 0 ? FAIL : BigInt(n));
const fsOp = (o) => { st(o + 16, ld(o + 16) + 1n); return ld(o + 8) !== 0n; };
// mappings (`Fs.withMappedFile`): id -> { fd, size, dev, ino }, copied (never `mapDirect`)
const maps = new Map();
let nextMap = 1;
const sameFile = (a, b) => a.dev === b.dev && a.ino === b.ino;
// is this file mapped (then it is not opened for writing, SPEC-v3 §4.13)?
const isMapped = (p) => {
  if (maps.size === 0) return false;
  const s = statOf(p);
  return s !== null && [...maps.values()].some((m) => sameFile(m, s));
};
const statOf = (p) => { try { return fs.statSync(p); } catch { return null; } };
// the path of `create`, `setMode`, `copyOwner` and `links`: null too when a folder on the way is
// a link (the older members of this host follow one)
const strictPath = (o, p, n) => {
  const rel = relPath(ld(o), p, n);
  if (rel === null) return null;
  const parts = rel.split("/");
  try {
    for (let i = 1; i < parts.length; i++)
      if (!fs.lstatSync(host(parts.slice(0, i).join("/"))).isDirectory()) return null;
  } catch { return null; }
  return rel;
};
// a file or directory, a link not followed: its path and owner, or null
const fileOrDir = (rel) => {
  if (rel === null) return null;
  try {
    const s = fs.lstatSync(host(rel));
    return s.isFile() || s.isDirectory() ? { path: host(rel), uid: s.uid, gid: s.gid } : null;
  } catch { return null; }
};
// the network oracle
const peers = (() => {
  const f = process.env.CLEVER_NET;
  if (!f) return null;
  const out = [];
  for (const line of readFileSync(f, "latin1").split("\n")) {
    if (!line) continue;
    const b = [];
    for (let i = 0; i < line.length; i++) {
      const c = line[i];
      if (c === "\\" && i + 1 < line.length) {
        const d = line[i + 1];
        if (d === "n") { b.push(10); i++; }
        else if (d === "x") { b.push(parseInt(line.slice(i + 2, i + 4), 16)); i += 3; }
        else { b.push(d.charCodeAt(0)); i++; }
      } else b.push(c.charCodeAt(0));
    }
    out.push(Buffer.from(b));
  }
  return out;
})();
const netHs = [];   // handle - 1 -> { listener, port } | { data, pos } | null
let nextPeer = 0;
const netOp = (o) => st(o + 8, ld(o + 8) + 1n);
const peer = () => {
  if (!peers || nextPeer >= peers.length) return 0n;
  netHs.push({ data: peers[nextPeer], pos: 0, idx: nextPeer, shut: false });
  nextPeer++;
  return BigInt(netHs.length);
};
const netGet = (h) => (h >= 1n && h <= BigInt(netHs.length) ? netHs[Number(h) - 1] : null);
const escape = (b) => {
  let s = "";
  for (const x of b) {
    if (x === 10) s += "\\n";
    else if (x === 92) s += "\\\\";
    else if (x >= 32 && x < 127) s += String.fromCharCode(x);
    else s += "\\x" + x.toString(16).padStart(2, "0");
  }
  return s;
};
const recv = (o, c, b, n) => {
  netOp(o);
  const h = netGet(c);
  if (!h || h.listener || h.poller || h.udp) return FAIL;
  const k = Math.min(h.data.length - h.pos, Number(n));
  bytes(b, n).set(h.data.subarray(h.pos, h.pos + k));
  h.pos += k;
  return BigInt(k);
};
const envOf = (p, n) => {
  const v = process.env[Buffer.from(bytes(p, n)).toString("utf8")];
  return v === undefined ? null : Buffer.from(v);
};
const imports = { env: {
  ioEnvLen: (p, n) => { const v = envOf(p, n); return v === null ? FAIL : BigInt(v.length); },
  ioEnvByte: (p, n, k) => { const v = envOf(p, n); return v !== null && k < BigInt(v.length) ? BigInt(v[Number(k)]) : 0n; },
  ioArgCount: () => BigInt(progArgs.length),
  ioArgLen: (i) => (i < BigInt(progArgs.length) ? BigInt(progArgs[Number(i)].length) : 0n),
  ioArgByte: (i, k) => {
    const a = i < BigInt(progArgs.length) ? progArgs[Number(i)] : null;
    return a && k < BigInt(a.length) ? BigInt(a[Number(k)]) : 0n;
  },
  clever_fs_open: (o, p, n, mode) => {
    const ro = fsOp(o);
    const rel = relPath(ld(o), p, n);
    if (rel === null) return 0n;
    const s = statOf(host(rel));
    let fd = -1;
    try {
      if (mode === 0n) { if (s && s.isFile()) fd = fs.openSync(host(rel), "r"); }
      else if (!ro && (mode === 1n || mode === 2n || mode === 3n) && !(s && s.isDirectory()) && !isMapped(host(rel)))
        fd = fs.openSync(host(rel), mode === 1n ? "w" : mode === 2n ? "a" : s ? "r+" : "w+");
    } catch { fd = -1; }
    if (fd < 0) return 0n;
    fdOf.set(nextH, { fd, mode: Number(mode), pos: 0 });
    return BigInt(nextH++);
  },
  clever_fs_create: (o, p, n, perm) => {
    const ro = fsOp(o);
    const rel = strictPath(o, p, n);
    if (rel === null || ro || perm > 0o777n) return 0n;
    const { O_RDWR, O_CREAT, O_EXCL } = fs.constants;
    let fd;
    try { fd = fs.openSync(host(rel), O_RDWR | O_CREAT | O_EXCL, Number(perm)); } catch { return 0n; }
    fdOf.set(nextH, { fd, mode: 3, pos: 0 });
    return BigInt(nextH++);
  },
  // Node has no chmod that refuses a link: looked at first
  clever_fs_set_mode: (o, p, n, perm) => {
    const ro = fsOp(o);
    const s = fileOrDir(strictPath(o, p, n));
    if (!s || ro || perm > 0o7777n) return FAIL;
    try { fs.chmodSync(s.path, Number(perm)); return 0n; } catch { return FAIL; }
  },
  clever_fs_copy_owner: (o, p, n, q, m) => {
    const ro = fsOp(o);
    const a = fileOrDir(strictPath(o, p, n)), b = fileOrDir(strictPath(o, q, m));
    if (!a || !b || ro) return FAIL;
    if (a.uid === b.uid && a.gid === b.gid) return 0n;
    try { fs.lchownSync(b.path, a.uid, a.gid); return 0n; } catch { /* the group alone */ }
    try { if (a.gid !== b.gid) fs.lchownSync(b.path, b.uid, a.gid); } catch { return FAIL; }
    return a.uid === b.uid ? 0n : FAIL - 1n;
  },
  clever_fs_read: (o, h, b, n) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined || (f.mode !== 0 && f.mode !== 3)) return FAIL;
    const got = preadAll(f.fd, bytes(b, n), f.pos);
    if (got > 0) f.pos += got;
    return answer(got);
  },
  clever_fs_write: (o, h, b, n) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined || f.mode === 0) return FAIL;
    const put = pwriteAll(f.fd, bytes(b, n), f.mode === 2 ? null : f.pos);
    if (f.mode !== 2 && put > 0) f.pos += put;
    return answer(put);
  },
  clever_fs_close: (o, h) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined) return FAIL;
    fdOf.delete(Number(h));
    try { fs.closeSync(f.fd); return 0n; } catch (e) { fileFault(e); return FAIL; }
  },
  clever_fs_take_error: (o) => {
    fsOp(o);
    const why = BigInt(faults[3]);
    faults[3] = 0;
    return why;
  },
  clever_fs_read_at: (o, h, off, b, n) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined || (f.mode !== 0 && f.mode !== 3)) return FAIL;
    return answer(preadAll(f.fd, bytes(b, n), Number(off)));
  },
  clever_fs_write_at: (o, h, off, b, n) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined || (f.mode !== 1 && f.mode !== 3)) return FAIL;
    return answer(pwriteAll(f.fd, bytes(b, n), Number(off)));
  },
  clever_fs_seek: (o, h, off) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined || f.mode === 2) return FAIL;
    f.pos = Number(off);
    return off;
  },
  clever_fs_truncate: (o, h, len) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined || f.mode === 0) return FAIL;
    try { fs.ftruncateSync(f.fd, Number(len)); return 0n; } catch (e) { fileFault(e, true); return FAIL; }
  },
  clever_fs_sync: (o, h) => {
    fsOp(o);
    const f = fdOf.get(Number(h));
    if (f === undefined) return FAIL;
    try { fs.fsyncSync(f.fd); return 0n; } catch (e) { fileFault(e, true); return FAIL; }
  },
  clever_fs_sync_dir: (o, p, n) => {
    fsOp(o);
    const rel = selfOrPath(o, p, n);
    const s = rel === null ? null : statOf(host(rel));
    if (!s || !s.isDirectory()) return FAIL;
    try { const fd = fs.openSync(host(rel), "r"); fs.fsyncSync(fd); fs.closeSync(fd); return 0n; } catch { return FAIL; }
  },
  clever_fs_rename: (o, p, n, q, m) => {
    const ro = fsOp(o);
    const from = relPath(ld(o), p, n), to = relPath(ld(o), q, m);
    if (from === null || to === null || ro) return FAIL;
    const s = statOf(host(from)), t = statOf(host(to));
    if (!s || !s.isFile() || (t && t.isDirectory())) return FAIL;
    try { fs.renameSync(host(from), host(to)); return 0n; } catch { return FAIL; }
  },
  clever_fs_mtime: (o, p, n) => {
    fsOp(o);
    const rel = selfOrPath(o, p, n);
    if (rel === null) return FAIL;
    try { return BigInt.asUintN(64, fs.statSync(host(rel), { bigint: true }).mtimeNs); } catch { return FAIL; }
  },
  clever_fs_links: (o, p, n) => {
    fsOp(o);
    const rel = strictPath(o, p, n);
    try { return rel === null ? FAIL : fs.lstatSync(host(rel), { bigint: true }).nlink; } catch { return FAIL; }
  },
  clever_fs_map_open: (o, p, n) => {
    fsOp(o);
    const rel = relPath(ld(o), p, n);
    if (rel === null) return FAIL;
    let fd = -1;
    try {
      const l = fs.lstatSync(host(rel));
      if (!l.isFile()) return FAIL;
      fd = fs.openSync(host(rel), "r");
      const s = fs.fstatSync(fd);
      const writing = [...fdOf.values()].some((f) => f.mode !== 0 && sameFile(fs.fstatSync(f.fd), s));
      if (!s.isFile() || writing) { fs.closeSync(fd); return FAIL; }
      maps.set(nextMap, { fd, size: s.size, dev: s.dev, ino: s.ino });
      return BigInt(nextMap++);
    } catch (error) {
      if (fd >= 0) fs.closeSync(fd);
      return error.code === "ENOENT" ? FAIL - 1n : FAIL;
    }
  },
  clever_fs_map_len: (o, id) => { fsOp(o); const m = maps.get(Number(id)); return m ? BigInt(m.size) : FAIL; },
  clever_fs_map_direct: (o, id) => { fsOp(o); return 0n; },
  clever_fs_map_view: () => { throw new Error("clever_fs_map_view: this host copies mapped files"); },
  clever_fs_map_read: (o, id, b, n) => {
    fsOp(o);
    const m = maps.get(Number(id));
    if (!m) return FAIL;
    return answer(preadAll(m.fd, bytes(b, n), 0));
  },
  clever_fs_map_close: (o, id) => {
    fsOp(o);
    const m = maps.get(Number(id));
    if (!m) return FAIL;
    fs.closeSync(m.fd);
    maps.delete(Number(id));
    return 0n;
  },
  clever_fs_size: (o, p, n) => {
    fsOp(o);
    const rel = relPath(ld(o), p, n);
    const s = rel === null ? null : statOf(host(rel));
    return s && s.isFile() ? BigInt(s.size) : FAIL;
  },
  clever_fs_file_size: (o, p, n) => {
    fsOp(o);
    const rel = relPath(ld(o), p, n);
    if (rel === null) return FAIL;
    try {
      const s = fs.statSync(host(rel), { bigint: true });
      return s.isFile() && s.size >= 0n ? s.size : FAIL;
    } catch (error) {
      if (error.code !== "ENOENT") return FAIL;
    }
    // The name can itself be a dangling symbolic link.
    try { fs.lstatSync(host(rel)); }
    catch (error) { if (error.code === "ENOENT") return FAIL - 1n; }
    return FAIL;
  },
  clever_fs_is_dir: (o, p, n) => {
    fsOp(o);
    const rel = relPath(ld(o), p, n);
    const s = rel === null ? null : statOf(host(rel));
    return s && s.isDirectory() ? 1n : 0n;
  },
  clever_fs_mkdir: (o, p, n) => {
    const ro = fsOp(o);
    const rel = relPath(ld(o), p, n);
    if (rel === null || ro) return FAIL;
    try { fs.mkdirSync(host(rel)); return 0n; } catch { return FAIL; }
  },
  clever_fs_remove: (o, p, n) => {
    const ro = fsOp(o);
    const rel = relPath(ld(o), p, n);
    if (rel === null || ro) return FAIL;
    const s = statOf(host(rel));
    try {
      if (s && s.isDirectory()) fs.rmdirSync(host(rel)); else fs.unlinkSync(host(rel));
      return 0n;
    } catch { return FAIL; }
  },
  clever_fs_entry: (o, p, n, k, nm, m) => {
    fsOp(o);
    const raw = Buffer.from(bytes(p, n));
    const rel = raw.length === 1 && raw[0] === 46 ? dirOf(ld(o)) : relPath(ld(o), p, n);
    if (rel === null) return FAIL;
    let names;
    try { names = fs.readdirSync(rel ? host(rel) : root).map((x) => Buffer.from(x)); } catch { return FAIL; }
    names.sort(Buffer.compare);
    if (k >= BigInt(names.length)) return FAIL;
    const name = names[Number(k)];
    bytes(nm, m).set(name.subarray(0, Math.min(Number(m), name.length)));
    return BigInt(name.length);
  },
  // `Fs.stat` (lstat) and `Fs.readLink`, as runtime/clever_io.c
  clever_fs_stat: (o, p, n, r, m) => {
    fsOp(o);
    const rel = selfOrPath(o, p, n);
    if (rel === null) return FAIL;
    let s;
    try { s = fs.lstatSync(rel ? host(rel) : root, { bigint: true }); } catch { return FAIL; }
    const rec = Buffer.alloc(24);
    rec[0] = s.isFile() ? 1 : s.isDirectory() ? 2 : s.isSymbolicLink() ? 3 : 4;
    rec.writeUInt32LE(Number(s.mode & 0o7777n), 4);
    rec.writeBigUInt64LE(s.size, 8);
    rec.writeBigUInt64LE(BigInt.asUintN(64, s.mtimeNs), 16);
    bytes(r, m).set(rec.subarray(0, Math.min(Number(m), 24)));
    return 24n;
  },
  clever_fs_read_link: (o, p, n, b, m) => {
    fsOp(o);
    const rel = relPath(ld(o), p, n);
    if (rel === null) return FAIL;
    let t;
    try { t = fs.readlinkSync(host(rel), { encoding: "buffer" }); } catch { return FAIL; }
    bytes(b, m).set(t.subarray(0, Math.min(Number(m), t.length)));
    return BigInt(t.length);
  },
  clever_fs_open_dir: (o, p, n) => {
    fsOp(o);
    const rel = relPath(ld(o), p, n);
    const s = rel === null ? null : statOf(host(rel));
    if (!s || !s.isDirectory()) return FAIL;
    dirs.push(rel);
    return BigInt(dirs.length - 1);
  },
  // `Fs.release`: the view's handle given back (never the root's, nor one already given back)
  clever_fs_close_dir: (o) => {
    fsOp(o);
    const d = Number(ld(o));
    if (d === 0 || dirOf(d) === null) return FAIL;
    dirs[d] = null;
    return 0n;
  },
  // `Fs.scanOpenFile`: the file `name` (one component) in the folder of scan `h` (0: the view's),
  // opened to read without following a link; fsFail - 1 too many files open, - 2 missing, - 3 a link
  clever_fs_scan_open_file: (o, h, p, n) => {
    fsOp(o);
    const nm = Buffer.from(bytes(p, n)).toString("utf8");
    const base = h === 0n ? dirOf(ld(o)) : scans.get(Number(h))?.rel;
    if (base === null || base === undefined || nm === "" || nm === "." || nm === ".." || nm.includes("/") || nm.includes("\0")) return FAIL;
    const full = host(base ? base + "/" + nm : nm);
    let fd;
    try { fd = fs.openSync(full, fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW | fs.constants.O_NONBLOCK); }
    catch (e) {
      return e.code === "EMFILE" || e.code === "ENFILE" ? FAIL - 1n : e.code === "ENOENT" ? FAIL - 2n
        : e.code === "ELOOP" || e.code === "EMLINK" ? FAIL - 3n : FAIL;
    }
    if (!fs.fstatSync(fd).isFile()) { fs.closeSync(fd); return FAIL; }
    fdOf.set(nextH, { fd, mode: 0, pos: 0 });
    return BigInt(nextH++);
  },
  // listings: records as runtime/clever_io.c's clever_fs_scan_read writes them, in name order
  clever_fs_scan_open: (o, h, p, n) => {
    fsOp(o);
    const raw = Buffer.from(bytes(p, n));
    const base = h === 0n ? dirOf(ld(o)) : scans.get(Number(h))?.rel;
    if (base === null || base === undefined) return FAIL;
    let rel;
    if (raw.length === 1 && raw[0] === 46) rel = base;
    else {
      const nm = raw.toString("utf8");
      if (nm === "" || nm === ".." || nm.includes("/") || nm.includes("\0")) return FAIL;
      rel = base ? base + "/" + nm : nm;
    }
    let names;
    try {
      if (!fs.lstatSync(rel ? host(rel) : root).isDirectory()) return FAIL;
      names = fs.readdirSync(rel ? host(rel) : root).map((x) => Buffer.from(x));
    } catch { return FAIL; }
    names.sort(Buffer.compare);
    scans.set(nextScan, { rel, names, pos: 0 });
    return BigInt(nextScan++);
  },
  clever_fs_scan_read: (o, h, b, m) => {
    fsOp(o);
    const sc = scans.get(Number(h));
    if (!sc) return FAIL;
    const out = [];
    let size = 0;
    while (sc.pos < sc.names.length) {
      const nm = sc.names[sc.pos];
      const full = host(sc.rel ? sc.rel + "/" + nm.toString("utf8") : nm.toString("utf8"));
      let l;
      try { l = fs.lstatSync(full, { bigint: true }); } catch { sc.pos++; continue; }
      const r = Buffer.alloc(43 + nm.length);
      r[0] = l.isFile() ? 1 : l.isDirectory() ? 2 : l.isSymbolicLink() ? 3 : 4;
      r.writeUInt16LE(nm.length, 1);
      r.writeUInt32LE(Number(l.nlink & 0xffffffffn), 3);
      r.writeUInt32LE(Number(l.dev & 0xffffffffn), 7);
      r.writeBigUInt64LE(l.blocks * 512n, 11);
      r.writeBigUInt64LE(l.size, 19);
      r.writeBigUInt64LE(l.ino, 27);
      r.writeBigUInt64LE(l.mtimeNs, 35);
      nm.copy(r, 43);
      if (size + r.length > Number(m)) break;
      out.push(r);
      size += r.length;
      sc.pos++;
    }
    if (size === 0 && sc.pos < sc.names.length) return FAIL;
    bytes(b, size).set(Buffer.concat(out));
    return BigInt(size);
  },
  clever_fs_scan_close: (o, h) => { fsOp(o); return scans.delete(Number(h)) ? 0n : FAIL; },
  clever_fs_scan_unlink: (o, h, p, n, dir) => {
    const ro = fsOp(o);
    if (ro || dir > 1n) return FAIL;
    const base = h === 0n ? dirOf(ld(o)) : scans.get(Number(h))?.rel;
    const nm = Buffer.from(bytes(p, n)).toString("utf8");
    if (base === null || base === undefined || nm === "" || nm === "." || nm === ".." || nm.includes("/")) return FAIL;
    const full = host(base ? base + "/" + nm : nm);
    try {
      const l = fs.lstatSync(full);
      if (l.isDirectory() !== (dir === 1n)) return FAIL;
      if (dir === 1n) fs.rmdirSync(full); else fs.unlinkSync(full);
      return 0n;
    } catch { return FAIL; }
  },
  clever_fs_move_to: (o, p, n, t, q, m) => {
    const ro = fsOp(o), tro = fsOp(t);
    if (ro || tro) return FAIL;
    const from = relPath(ld(o), p, n);
    const nm = Buffer.from(bytes(q, m)).toString("utf8");
    const tb = dirOf(ld(t));
    if (from === null || tb === null || nm === "" || nm === "." || nm === ".." || nm.includes("/")) return FAIL;
    const to = host(tb ? tb + "/" + nm : nm);
    try { fs.lstatSync(to); return FAIL - 1n; } catch (e) { if (e.code !== "ENOENT") return FAIL; }
    try { fs.renameSync(host(from), to); return 0n; }
    catch (e) { return e.code === "EXDEV" ? FAIL - 2n : FAIL; }
  },
  clever_net_connect: (o) => { netOp(o); return peer(); },
  clever_net_listen: (o, port) => {
    netOp(o);
    if (!peers) return 0n;
    netHs.push({ listener: true, port: port === 0n ? 40000n : port });
    return BigInt(netHs.length);
  },
  clever_net_port: (o, l) => { netOp(o); const h = netGet(l); return h && (h.listener || h.udp) ? h.port : 0n; },
  clever_net_accept: (o, l) => { netOp(o); const h = netGet(l); return h && h.listener ? peer() : 0n; },
  clever_net_accept_nb: (o, l) => { netOp(o); const h = netGet(l); return h && h.listener ? peer() : 0n; },
  clever_net_set_nonblock: (o, h) => { netOp(o); const x = netGet(h); return x && !x.poller ? 0n : FAIL; },
  clever_net_recv: (o, c, b, n) => recv(o, c, b, n),
  clever_net_recv_timeout: (o, c, b, n) => recv(o, c, b, n),
  clever_net_listen_on: (o, a, an, port) => imports.env.clever_net_listen(o, port),
  clever_net_listen_reuseport: (o, a, an, port) => imports.env.clever_net_listen(o, port),
  clever_net_connect_timeout: (o) => { netOp(o); return peer(); },
  clever_net_connect_start: (o) => { netOp(o); return peer(); },
  clever_net_connect_check: (o, c) => { netOp(o); const h = netGet(c); return h && !h.listener && !h.poller && !h.udp ? 0n : FAIL; },
  clever_net_trap_signals: (o) => { netOp(o); return 0n; },
  clever_net_stopped: (o) => { netOp(o); return 0n; },
  clever_net_shutdown: (o, c) => {
    netOp(o);
    const h = netGet(c);
    if (!h || h.listener || h.poller || h.udp) return FAIL;
    h.shut = true;
    return 0n;
  },
  clever_net_set_nodelay: (o, c, on) => {
    netOp(o);
    const h = netGet(c);
    return !h || h.listener || h.poller || h.udp || on > 1n ? FAIL : 0n;
  },
  clever_net_peer_addr: (o, c, b, n) => {
    netOp(o);
    const h = netGet(c);
    if (!h || h.listener || h.poller || h.udp) return FAIL;
    const t = Buffer.from(`127.0.0.1:${50000 + h.idx}`);
    bytes(b, n).set(t.subarray(0, Math.min(Number(n), t.length)));
    return BigInt(t.length);
  },
  clever_net_send: (o, c, b, n) => {
    netOp(o);
    const h = netGet(c);
    if (!h || h.listener || h.poller || h.udp || h.shut) return FAIL;
    writeSync(2, `net ${c}: ${escape(bytes(b, n))}\n`);
    return n;
  },
  clever_net_send2: (o, c, a, an, b, bn) => {
    netOp(o);
    const h = netGet(c);
    if (!h || h.listener || h.poller || h.udp || h.shut) return FAIL;
    writeSync(2, `net ${c}: ${escape(bytes(a, an))}${escape(bytes(b, bn))}\n`);
    return an + bn;
  },
  clever_net_send_file: (o, c, fh, off, len) => {
    netOp(o);
    const h = netGet(c);
    const f = fdOf.get(Number(fh));
    if (!h || h.listener || h.poller || h.udp || h.shut || f === undefined || (f.mode !== 0 && f.mode !== 3)) return FAIL;
    const buf = Buffer.alloc(Number(len));
    const got = preadAll(f.fd, buf, Number(off));
    if (got < 0) return FAIL;
    writeSync(2, `net ${c}: ${escape(buf.subarray(0, got))}\n`);
    return BigInt(got);
  },
  clever_net_close: (o, h) => {
    netOp(o);
    const x = netGet(h);
    if (!x) return FAIL;
    netHs[Number(h) - 1] = null;
    return 0n;
  },
  clever_net_poller: (o) => {
    netOp(o);
    if (!peers) return 0n;
    netHs.push({ poller: true });
    return BigInt(netHs.length);
  },
  clever_net_watch: (o, p, h, i) => {
    netOp(o);
    const x = netGet(p), y = netGet(h);
    if (!x || !x.poller || !y || y.poller || i > 7n) return FAIL;
    const rw = i & 3n;
    y.watch = rw === 0n ? 0n : p;
    y.interest = rw;
    return 0n;
  },
  clever_net_watch_batch: (o, p, b, n) => {
    netOp(o);
    const x = netGet(p);
    if (!x || !x.poller) return FAIL;
    const cnt = Number(n / 16n);
    const ch = new DataView(memory.buffer, b, Number(n));
    let applied = 0n;
    for (let k = 0; k < cnt; k++) {
      const h = ch.getBigUint64(16 * k, true);
      const i = ch.getBigUint64(16 * k + 8, true);
      const y = netGet(h);
      if (!y || y.poller || i > 7n) continue;
      const rw = i & 3n;
      y.watch = rw === 0n ? 0n : p;
      y.interest = rw;
      applied++;
    }
    return applied;
  },
  clever_net_wait: (o, p, b, n) => {
    netOp(o);
    const x = netGet(p);
    if (!x || !x.poller) return FAIL;
    const max = Number(n / 16n);
    const ev = new DataView(memory.buffer, b, Number(n));
    let k = 0;
    for (let i = 0; i < netHs.length && k < max; i++) {
      const y = netHs[i];
      if (!y || y.watch !== p || !y.interest) continue;
      let fl = 0n;
      if (y.listener) fl = (y.interest & 1n) && nextPeer < peers.length ? 1n : 0n;
      else if (y.udp) fl = ((y.interest & 1n) && nextPeer < peers.length ? 1n : 0n) | (y.interest & 2n);
      else fl = y.interest;
      if (!fl) continue;
      ev.setBigUint64(16 * k, BigInt(i + 1), true);
      ev.setBigUint64(16 * k + 8, fl, true);
      k++;
    }
    return k ? BigInt(k) : FAIL;
  },
  clever_net_pair: (o) => { netOp(o); return 0n; },
  clever_net_udp_bind: (o, a, an, port) => {
    netOp(o);
    if (!peers || port > 65535n) return 0n;
    netHs.push({ udp: true, port: port === 0n ? 40000n : port });
    return BigInt(netHs.length);
  },
  clever_net_udp_bind_reuseport: (o, a, an, port) => imports.env.clever_net_udp_bind(o, a, an, port),
  clever_net_udp_send_batch: (o, s, m, mn, d, dn) => {
    netOp(o);
    const h = netGet(s);
    if (!h || !h.udp) return FAIL;
    let done = 0n;
    for (let i = 0; i < Number(mn / 32n); i++) {
      const v = new DataView(memory.buffer, m + 32 * i, 32), a = v.getBigUint64(16, true), b = v.getBigUint64(24, true);
      const seg = Number(a >> 32n), off = Number(b & 0xffffffffn), len = Number(b >> 32n);
      if (off + len > Number(dn)) return done || FAIL;
      const r = Buffer.from(bytes(m + 32 * i, 16n));
      const v4 = r.subarray(0, 12).equals(Buffer.from([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255]));
      const host = v4 ? [...r.subarray(12)].join(".") : [0, 1, 2, 3, 4, 5, 6, 7].map((k) => r.readUInt16BE(2 * k).toString(16)).join(":");
      let at = 0;
      do {
        const k = seg && seg < len - at ? seg : len - at;
        writeSync(2, `udp ${s} -> ${host}:${a & 0xffffn}: ${escape(bytes(d + off + at, BigInt(k)))}\n`);
        at += k;
        done++;
      } while (at < len);
    }
    return done;
  },
  clever_net_udp_recv_batch: (o, s, m, mn, b, bn) => {
    netOp(o);
    const h = netGet(s);
    if (!h || !h.udp || mn < 32n || bn < mn / 32n) return FAIL;
    const stride = Math.min(65535, Number(bn / (mn / 32n))), most = Math.min(64, Number(mn / 32n));
    let k = 0;
    for (; k < most && peers && nextPeer < peers.length; k++) {
      const data = peers[nextPeer], n = Math.min(stride, data.length);
      bytes(b + k * stride, BigInt(n)).set(data.subarray(0, n));
      bytes(m + 32 * k, 16n).set([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 127, 0, 0, 1]);
      const v = new DataView(memory.buffer, m + 32 * k, 32);
      v.setBigUint64(16, BigInt(50000 + nextPeer++), true);
      v.setBigUint64(24, BigInt(k * stride) | (BigInt(n) << 32n), true);
    }
    return k ? BigInt(k) : AGAIN;
  },
  clever_net_udp_port: (o, s) => {
    netOp(o);
    const h = netGet(s);
    return h && h.udp ? h.port : 0n;
  },
  clever_net_udp_send_to: (o, s, host, hn, port, src, sn) => {
    netOp(o);
    const h = netGet(s);
    if (!h || !h.udp || hn === 0n || hn >= 256n || port > 65535n) return FAIL;
    const hb = bytes(host, hn);
    if (hb.includes(0)) return FAIL;
    writeSync(2, `udp ${s} -> ${Buffer.from(hb).toString("latin1")}:${port}: ${escape(bytes(src, sn))}\n`);
    return sn;
  },
  clever_net_udp_recv_from: (o, s, b, bn, p, pn) => {
    netOp(o);
    const h = netGet(s);
    if (!h || !h.udp) return FAIL;
    if (!peers || nextPeer >= peers.length) return AGAIN;
    const idx = nextPeer++;
    const data = peers[idx];
    const cp = Math.min(data.length, Number(bn));
    if (cp > 0) bytes(b, bn).set(data.subarray(0, cp));
    if (pn > 0n) {
      const pb = bytes(p, pn);
      pb.fill(0);
      const t = Buffer.from(`127.0.0.1:${50000 + idx}`);
      pb.set(t.subarray(0, Math.min(Number(pn), t.length)));
    }
    return BigInt(cp);
  },
  clever_net_udp_close: (o, s) => {
    netOp(o);
    const h = netGet(s);
    if (!h || !h.udp) return FAIL;
    netHs[Number(s) - 1] = null;
    return 0n;
  },
  clever_io_out_error: (o) => BigInt(faults[ld(o) === 2n ? 2 : 1]),
  clever_io_term: (o) => 0n,
  clever_io_raw: (o, on) => FAIL,
  clever_io_write: (o, d, n) => out(o, bytes(d, n), false),
  clever_io_println: (o, d, n) => out(o, bytes(d, n), true),
  clever_io_print_u64: (o, x) => out(o, Buffer.from(BigInt.asUintN(64, x).toString()), true),
  clever_io_read_byte: (o) => {
    const b = Buffer.alloc(1);
    return input(o, b, false) ? BigInt(b[0]) : 256n;
  },
  clever_io_clock_now: (o) => {
    const n = ld(o); st(o, n + 1n);
    const t0 = env("CLEVER_CLOCK");
    return t0 !== null ? BigInt.asUintN(64, t0 + n) : process.hrtime.bigint() & M64;
  },
  clever_io_wall_now: (o) => {
    const n = ld(o); st(o, n + 1n);
    const t0 = env("CLEVER_CLOCK");
    return t0 !== null ? BigInt.asUintN(64, t0 + n) : BigInt(Date.now()) * 1000000n;
  },
  clever_io_clock_deadline: (o, ms) => {
    const n = ld(o); st(o, n + 1n);
    const t0 = env("CLEVER_CLOCK");
    const base = t0 !== null ? BigInt.asUintN(64, t0 + n) : process.hrtime.bigint() & M64;
    return BigInt.asUintN(64, base + ms * 1000000n);
  },
  clever_io_read: (o, d, n) => input(o, bytes(d, n), true),
  clever_io_read_some: (o, d, n) => input(o, bytes(d, n), false),
  clever_io_random: (o) => {
    const n = ld(o); const stream = ld(o + 8); st(o, n + 1n);
    const seed0 = env("CLEVER_SEED");
    if (seed0 === null) throw new Error("set CLEVER_SEED");
    const seed = stream === 0n ? seed0 : BigInt.asUintN(64, seed0 ^ BigInt.asUintN(64, stream * 0xD1B54A32D192ED03n));
    return splitmix(seed, n);
  },
  clever_io_random_fill: (o, bp, len) => {
    const n = ld(o); const stream = ld(o + 8);
    const words = len === 0n ? 0n : (len - 1n) / 8n + 1n;
    st(o, n + words);
    const seed0 = env("CLEVER_SEED");
    if (seed0 === null) throw new Error("set CLEVER_SEED");
    const seed = stream === 0n ? seed0 : BigInt.asUintN(64, seed0 ^ BigInt.asUintN(64, stream * 0xD1B54A32D192ED03n));
    const dst = bytes(bp, len);
    const tmp = Buffer.alloc(8);
    let off = 0;
    for (let w = 0n; w < words; w++) {
      tmp.writeBigUInt64LE(splitmix(seed, n + w), 0);
      const cp = Math.min(8, Number(len) - off);
      dst.set(tmp.subarray(0, cp), off);
      off += cp;
    }
    return len;
  },
} };
// `clever wasm --direct` also imports the oracles of the models, which no host answers: the
// members above took their place
for (const { module, name } of WebAssembly.Module.imports(new WebAssembly.Module(readFileSync(process.argv[2])))) {
  if (module === "env" && !(name in imports.env)) imports.env[name] = () => { throw new Error(`no host for ${name}`); };
}
const { instance } = await WebAssembly.instantiate(readFileSync(process.argv[2]), imports);
const x = instance.exports;
memory = x.memory;
const base = x.__heap_base.value;
const io = base;
st(io, 1n); st(io + 24, 2n);   // OutLog streams of out and err (the rest of Io is zero)
const args = [io];
for (let k = 1; k < x.clever_main.length; k++) args.push(base + 4096 * k);
const status = x.clever_main(...args);
process.exitCode = finish(typeof status === "number" ? status & 255 : 0);
