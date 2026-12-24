# Privileged I/O boundary

An application obtains authority by borrowing a capability from `main(io: Io)`.
The world members and models in `Clever/Prelude/io.clvr` define that interface on
every target. Native builds link the world symbols to a private Clever program
and its POSIX adapters. The interpreter and Wasm hosts retain their own
implementations. A proof of a model law makes no claim about the kernel.

## Admission and linking

* Syntax and Core declarations start with user origin. The driver marks the
  embedded world prelude when appending it. Only the literal allowlist in
  `Clever/Prelude/System.lean` supplies private system declarations. Package
  resolution has no way to select either origin. The nested manifest keeps the
  private sources out of ordinary `std` imports.
* The compiler parses the private modules together with the unsafe prelude in
  an isolated program. No package functions, callbacks or symbol definitions are
  visible there. A platform extern is unsafe and has a reserved `sysabi_` name.
  An `unsafe` block in an application retains user origin.
* The defining declaration supplies the origin of each specialization. After
  elaboration and monomorphization, the driver rejects edges from unprivileged
  code to private functions and checks host types, including nested records.
  Capability lowering checks the effective host symbol before erasing models.
  A user cannot choose one of the world symbols through a capability alias.
* There are no source exports from the private unit. This also excludes
  scalar descriptors and borrowed scratch storage. Only after checking the
  program does the driver select the existing world symbols and the internal
  `sysio_` callbacks as code generation roots. The backend gives both the
  callbacks and platform imports internal C linkage.
* Single-unit, split and cross builds compile the same sources for the
  selected OS and architecture. `clever runtime DIR` writes a host build of
  `clever_sys.inc` with its scalar helpers. Compile `DIR/clever_io.c` with
  its sibling files present. It includes the descriptor adapter
  `clever_sys.c` in the same translation unit. The native executable builder
  embeds these texts directly.

## Host contract

Each ABI pointer borrows live storage only for the current call. The Clever
code uses a `Perm` for byte and word access. The adapters supply syscall
arguments, platform structure access, thread-local storage, process-wide
descriptor tables, mapping locks and terminal restoration. The low-level
interface is private even when the arguments happen to be integers.

The outermost operation advances the model once. File paths are validated
before a component is opened. A confined kernel lookup may fall back to a
component walk rooted at the pinned parent. Every directory step rejects
symlinks. Only size queries may resolve a final link, with at most 16 relative,
downward-only hops. A missing target behind a link is an error. A mapped file
must remain unchanged by other processes until the borrow ends.

The standard streams are descriptors 0, 1 and 2, used directly. Every refused
transfer records its error number once per kind (`sysabi_fault`), and
`sysio_finish` of `console.clvr` turns what is recorded into messages and the
exit status when `main` returns. Both native hosts share it. The interpreter
(`finishRun` in `Clever/Driver.lean`) and the Node host (`finish` in
`tests/io/main.mjs`) repeat its texts, and `tests/io/faults.py` compares them.
A new adapter for an open file passes failures through `clv_file_result` (C) or
`fileFault` (cleverlibc), which decide whether data was lost.

Scan handles carry a view, slot and generation. Retirement clears the alive
bit before the last outstanding use releases the descriptor. Darwin bulk
records are checked against the available bytes, optional field offsets and
terminating zero. The name is copied into the caller's packed record before
the next refill. The fallback copies each borrowed dirent name before the next
read. No pointer into the host's listing buffer escapes.

Network timeouts use a monotonic deadline shared across DNS and connection
attempts. Readiness records contain two little-endian words. The kernel event
array is borrowed for one batch. The oracle uses the same public error codes
and operation counts as the socket host.

## Review and verification

`clever trust FILE --target c --no-env` reports reachable world operations,
the private externs reached through the corresponding Clever entry points,
and platform assumptions. Raw calls inside C adapters remain part of the
trusted native implementation. Add any new C stack adapter to the entry-point
mapping in `Clever/Trust/Report.lean`.

When changing embedded sources, update the include revisions in the Lean
modules that embed them. Lake does not track changes to `include_str` inputs.
Rebuild, compare the runtime export with the tree and run the I/O, async,
sandbox, runtime, package, trust, std and differential suites. The admission
fixtures include a copied module, fake std package, dependency, symbol alias,
nested pointer, specialized callback and forbidden source exports.
`tests/io/sys_records.c` tests malformed records and borrowed name lifetime
under the runtime sanitizers.
