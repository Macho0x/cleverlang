# 1. Quickstart

This chapter takes you from installing `clever` to compiling, running, proving, and auditing your first Clever program across C, WebAssembly, and JavaScript.

---

## Install

On macOS (Apple silicon) and Linux (x86-64 and ARM64):

```sh
curl -fsSL https://cleverlang.org/install.sh | sh
```

The script downloads the release archive and hands it to `clever-install`, an installer written in CleverLang that runs in the kernel sandbox: it can read and write files under `~/.clever` only, with no network and no processes. It checks the archive's size and SHA-256 before it unpacks anything, then checks every file in it, and shows each step as it goes. The toolchain goes into `~/.clever/toolchains/`, and `clever` and `cleverc` into `~/.clever/bin`. The script asks once whether to put `~/.clever/bin` on your `PATH` (with no terminal it only prints the line to add) and, with a yes, adds a line that sources `~/.clever/env` to your shell profiles (`CLEVER_MODIFY_PATH=yes` or `no` answers without the question); open a new shell afterwards.

`clever prove` runs Lean 4.34.0 for laws that Clever's own kernel does not prove and that it has no cached result for. The script looks for that Lean in [elan](https://github.com/leanprover/elan)'s toolchains; if it is missing, it offers to install it with elan (about 560 MB to download). Set `CLEVER_INSTALL_LEAN=yes` or `no` to answer without the question. `sh install.sh --help` lists the other settings.

The sandbox is Seatbelt on macOS and Landlock with seccomp on Linux. A Linux kernel without Landlock (before 5.13, or with it turned off) cannot sandbox the installer, so the script unpacks with `tar` instead, after the same SHA-256 check. The Linux builds need glibc 2.31 or newer (Debian 11, Ubuntu 20.04, RHEL 9 and later). Building native executables needs a C compiler (`clang`), and on Linux `cleverc exe` also needs the blocks runtime (`libblocksruntime-dev` on Debian and Ubuntu).

Other platforms have no prebuilt release yet: build from source, as below.

### Updating, and more than one toolchain

`clever` in `~/.clever/bin` picks a toolchain, then runs it. To update to the latest release:

```sh
clever toolchain update
```

It installs the new version next to the ones you have and makes it the default; the old version stays until you remove it. The rest:

```sh
clever toolchain list               # installed versions; * marks the default
clever toolchain install 0.1.0      # another version (the default stays)
clever toolchain default 0.1.0      # switch the default
clever toolchain uninstall 0.1.0    # remove one (not the default)
clever toolchain show               # the version used here, and why
```

A project pins its version with a file named `clever-toolchain` holding just the version (`0.1.1`); `clever` and `cleverc` run that version anywhere under its directory, and say how to install it if it is missing. `clever +0.1.0 build` runs one command with another version, and `CLEVER_TOOLCHAIN_VERSION` sets one for a shell. `clever self uninstall` removes the toolchains, `~/.clever/bin` and the `PATH` lines again.

### Building for another machine

`--platform` builds an executable for another machine, the way Go's `GOOS`/`GOARCH` do:

```sh
clever c app.clvr --exe --platform linux-x86_64 -o app       # one file
clever build --release --platform linux-arm64                # a package, into build/linux-arm64/
```

A Linux executable is static (position-independent, RELRO): one file that runs on any Linux kernel of that CPU, with nothing installed there, including programs with `--sandbox` or `@sandbox`. It is built by LLVM's `opt`, `llc` and `ld.lld` with cleverlibc, Clever's own runtime, and holds no C library.

With `--via-c`, or when the program or an option needs the C route (see [below](#building-from-source)), the executable is linked with musl instead. The toolchain carries what it is built from (`lib/targets/`: musl 1.2.6, LLVM's compiler-rt and clang's headers, built from pinned sources by `tools/cross/build-linux-targets.sh`), and it is compiled by the clang and lld of the Lean that `clever prove` uses, so install that Lean (`elan toolchain install leanprover/lean4:v4.34.0`, or yes at the installer's question). Nothing of the machine's own C compiler or libraries takes part, so the same program, built to the same output name, gives the same bytes on every machine.

Not with `--platform`: `--asan`, `--debug`, tests (they run on this machine), and `--link` of objects already compiled for this machine (C sources are compiled for the target). macOS as a target of `--via-c` comes later. A static executable built through C contains musl, whose MIT license asks that its notice travel with copies: `lib/targets/linux-*/licenses/` has it.

An install made before the toolchain commands existed linked `clever` straight into `~/.local/bin`, so `clever toolchain` is not there yet: run the install command once more. It puts `~/.clever/bin` in place and points those links at it.

## Building from source

Clever's compiler is written in **Lean 4.34.0** (core Lean only — no Mathlib). You will need:

- [elan](https://github.com/leanprover/elan) (reads [`lean-toolchain`](../../lean-toolchain) automatically)
- LLVM 18 or newer (`opt` and `llc`, and `ld.lld` for Linux; Homebrew's `llvm` and `lld` are found by themselves), for native executables. Without it they are built through C, with a note
- `clang` (for C compilation; for `clever wasm`, an LLVM `clang` with `wasm32` target + `wasm-ld`, discovered automatically or set via `CLEVER_CC`)
- Node.js 24+ (to run Wasm / JS output)
- Python 3.9+ (for test and doc-test tools)

Build the compiler:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
```

This produces `.lake/build/bin/clever`. If you built from source rather than installing, the rest of this book assumes:

```sh
alias clever="$PWD/.lake/build/bin/clever"
```

---

## Your First Verified Program

Save the following as `clamp.clvr`. Notice three things immediately:

1. Arithmetic (`+`, `-`, `*`) is **checked by default** — overflow traps rather than silently wrapping.
2. `export fun` exposes a function to C, Wasm, and JS hosts.
3. `law` states a machine-checked property right next to the code, verified by Clever's own kernel (`proof by bv`).

```clever prove
export fun clamp(x: U64, lo: U64, hi: U64): U64 {
  if (lo > hi) { lo }
  else if (x < lo) { lo }
  else if (x > hi) { hi }
  else { x }
}

export fun midpoint(a: U64, b: U64): U64 {
  // Overflow-free midpoint: never traps even when a + b >= 2^64
  val lo = if (a < b) { a } else { b }
  val hi = if (a < b) { b } else { a }
  lo + ((hi - lo) >> 1)
}

law clamp_in_bounds(x: U64, lo: U64, hi: U64):
  lo > hi || (clamp(x, lo, hi) >= lo && clamp(x, lo, hi) <= hi)
  proof by bv

law clamp_idempotent(x: U64, lo: U64, hi: U64):
  clamp(clamp(x, lo, hi), lo, hi) == clamp(x, lo, hi)
  proof by bv

law midpoint_in_range(a: U64, b: U64):
  (a <= b && midpoint(a, b) >= a && midpoint(a, b) <= b) ||
  (b < a && midpoint(a, b) >= b && midpoint(a, b) <= a)
  proof by bv
```

---

## The Core Workflow

### 1. Type-check, ownership-check, and secrecy-check

```sh
clever check clamp.clvr
# ok: 2 functions, 3 laws
```

### 2. Run in the reference interpreter

```sh
clever run clamp.clvr clamp 42 10 20
# 20

clever run clamp.clvr midpoint 18446744073709551614 18446744073709551615
# 18446744073709551614
```

If an expression traps (overflow, division by zero, out-of-bounds index, failed `requires`), `clever run` prints `trap: <reason>` and exits with code **3**.

### 3. Prove laws and emit a proof manifest

```sh
clever prove clamp.clvr -o clamp.proofs.json
```

Each `proof by bv` law is translated from Core, bit-blasted, refuted by SAT, and its LRAT certificate is verified by Clever's kernel (`proven (clever kernel)`). The manifest `clamp.proofs.json` records each law's proof status keyed by the cryptographic hash of the code.

### 4. Inspect the trust report

```sh
clever trust clamp.clvr --use-proofs clamp.proofs.json
```

`clever trust` lists five sections:
- `proven` — verified laws, kernel translation theorems, and checks removed by proof
- `checked` — remaining runtime trap sites and translation-validated optimization results
- `tested` — compiler passes validated differentially rather than formally proven
- `assumed` — unproven laws, `extern` contracts, host FFI obligations, intrinsics
- `trusted` — Lean/Clever kernels, C compiler, runtime, CPU

Use `--json` for machine-readable output, or pass `--trust-report report.json` directly to `clever c` or `clever wasm`.

---

## Compiling to Every Target

From the same `clamp.clvr` source:

### Native C (library or standalone executable)

```sh
# Emit C11 source (build with clang -std=c11 -O3)
clever c clamp.clvr -o clamp.c --use-proofs clamp.proofs.json

# Generate a matching C header or Rust FFI module with layout assertions
clever header clamp.clvr -o clamp.h
clever rust clamp.clvr -o clamp.rs
```

For programs with `fun main(io: Io)` (see [Chapter 5](05-capabilities-concurrency-gpu.md)), `--exe` compiles and links a native executable directly:

```sh
clever c hello.clvr --exe -o hello
./hello
```

On macOS (Apple silicon) and Linux (ARM64 and x86-64), `--exe` and `clever build` go from Clever to LLVM, with no C compiler and no C runtime. `--via-c` (or `--backend c`) takes the C route instead. Some options and programs only have that route and take it by themselves: `--link` and `[link]` objects, `--asan`, `-g`, `--keep-c`, `--caps=host` and `@sandbox(..)` policies. Say `--llvm` to make that an error.

Here is a minimal standalone `main(io: Io)` program:

```clever
fun main(io: Io) {
  io.out.println(b"Hello from Clever!")
}
```

Run it in the interpreter without even invoking a C compiler:

```sh
clever run hello.clvr main
# Hello from Clever!
```

### WebAssembly (`clever wasm`)

Compiles through freestanding wasm32 C and `clang`/`wasm-ld` (the consensus route):

```sh
clever wasm clamp.clvr -o clamp.wasm
```

### JavaScript (`clever js`)

Emits a zero-dependency ES module (64-bit and 128-bit arithmetic automatically legalized to 32-bit limbs):

```sh
clever js clamp.clvr -o clamp.mjs
```

### Lean 4 Model (`clever lean`)

Emits a core Lean 4.34 module with every function and `law` as a Lean theorem:

```sh
clever lean clamp.clvr -o ClampModel.lean
```

---

## Next Steps

Continue to [Chapter 2: Language Tour](02-language-tour.md) to learn Clever's data types, pattern matching, error handling, generics, traits, and collections.
