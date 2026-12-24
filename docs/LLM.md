# CleverLang 0.4 · from source to a working CLI

Start with `clever check app.clvr`. Build with `clever c app.clvr --exe --release -o app`.
Executables are built by direct LLVM with cleverlibc (`opt` and `llc` 18 or newer); add `--via-c` for the C
route and `--platform darwin-arm64` (or `linux-arm64`, `linux-x86_64`) for another machine. Emit NatIR with `clever c app.clvr --natir`.
Simulate with `clever run app.clvr main`, use `clever run --jit app.clvr` with a JIT-enabled compiler,
and check laws with `clever prove app.clvr`.

## Write and borrow

Use `val` for a binding, `var` for reassignment, `&T` for borrowing and `&mut T` for mutation.
Pass the variable directly. Use `Bool`, `U8` through `U128`, signed `I*`, `F32` or `F64`.
Integer `+`, `-`, `*` trap on overflow. Wrap explicitly for hashes. Widen with `toU64`,
discard high bits with `truncU8`. Guard work with `if` inside loops (no `continue`).
Use `partial fun` for unbounded loops. `T?` means `Option<T>`, with `null` for absence.

```clever
fun first(b: &Bytes): U8? = if (b.len == 0) null else b[0]
fun encode(dst: &mut Buf<U8>, b: &Bytes): Result<U64, U8> {
  val seed = first(b) ?: 0u8
  var h = seed.toU64()
  for (i in 0u64 until b.len) { h = h *% 31u64 +% b[i].toU64() }
  when (seed) {
    0u8 -> Err(1u8)
    else -> {
      dst.push((h -% 1u64).truncU8())
      dst.pushLe16(1u16)
      dst.pushLe32(2u32)
      dst.pushLe64(h)
      Ok(dst.len)
    }
  }
}
```

Use `&mut Buf<U8>` for a growable byte destination and `&mut Bytes` for a writable slice.
Use `share()` to retain an owned copy with shared storage. Map iteration visits ascending keys.
Include both pairs of parentheses around the entry. Ranges exclude the upper bound.

```clever
fun example(): U64 {
  var m = Map<U64, Bytes>()
  val b = b"abc"
  m.set(2u64, b.share())
  var n = m.last() ?: 0u64
  for ((k, v) in m) { n = n + v.len }
  for ((k, v) in m.range(1u64, 3u64)) { n = n + k }
  n
}
```

## Stream and flush

`Io` supplies capabilities. `Args` starts at the first user argument. Give `Fs` relative paths
under `CLEVER_ROOT` (default `.` for native programs). Absolute paths and `..` are rejected.
Use `--root DIR` in the simulator. An open handle of zero means failure.
For `import std.io.*`, declare `std` in your project's `clever.toml` (see `tests/clever.toml`).

```clever
import std.io.*

fun copyChunk(inp: &mut In, out: &mut Out, buf: &mut Bytes): U64 {
  val n = inp.readSome(buf)
  out.write(buf.sub(0, n))
  n
}

partial fun main(io: Io): U8 {
  val (out, _, inp, fs, _, _, _, args) = io
  if (args.len() > 0) {
    val fd = fs.open(args.bytes(0), 0u64)
    if (fd == 0) { return 1u8 }
    fs.close(fd)
  }
  var r = lineReader()
  var w = stdoutWriter()
  var line = Bytes()
  while (r.next(inp, line)) {
    w.write(out, line)
    w.flush(out)
  }
  0u8
}
```

`next` replaces the line, keeping its LF when present. Flush before waiting for a reply.
For bulk work, flush once after the loop, batch file writes and reuse buffers with `clear()`.
For binary input, allocate `Bytes.zeros(65536)` and process only the prefix returned by
`readSome`. A short read is normal. Zero on a nonempty buffer signals end of input.
Use `read` when you need the buffer filled up to EOF.

I/O errors need no checks for safety: a program that ends normally after a failed write to
standard output, a failed read of standard input or a file operation that lost data prints
`error: ..` and exits with 1 (quietly with 141 for a closed pipe). To act earlier, ask
`out.error()`, `inp.error()` (after a read answered 0) or `fs.takeError()`: 0 or the system's
error number (`ioNoSpace`, `ioIsDir`, ..). `BufWriter` and `BufReader` answer `fsFail`.

To replace a file safely, write a new one beside it and rename it. `fs.create(tmp, 384u64)`
(0o600; there are no octal literals) makes a file nobody else can read, 0 when the name is
taken; then `fs.copyOwner(path, tmp)`, `fs.setMode(tmp, old.mode.toU64())` with `old` from
`fs.stat(path)`, `fs.close`, `fs.rename(tmp, path)`. `fs.open(path, 1u64)` gives a new file
0o666 less the umask.
