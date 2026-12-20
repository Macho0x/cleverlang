<p align="center">
  <a href="https://cleverlang.org">
    <picture>
      <source media="(prefers-color-scheme: light)" srcset="docs/assets/hero-light.jpg">
      <img alt="CleverLang: the fast systems language with formal verification built in." src="docs/assets/hero-dark.jpg" width="100%">
    </picture>
  </a>
</p>

<p align="center">
  <a href="https://cleverlang.org">Website</a> ·
  <a href="docs/book/README.md">Book</a> ·
  <a href="https://cleverlang.org/lab.html#playground">Playground</a> ·
  <a href="BENCHMARKS.md">Benchmarks</a> ·
  <a href="https://cleverlang.org/blog/why-cleverlang.html">Why CleverLang</a>
</p>

<p align="center">
  <img alt="version 0.1 beta" src="https://img.shields.io/badge/version-0.1_beta-ff7a1f?style=flat-square">
  <img alt="license Apache-2.0 WITH LLVM-exception" src="https://img.shields.io/badge/license-Apache--2.0_WITH_LLVM--exception-ff4fa0?style=flat-square">
  <img alt="proofs checked by Lean 4.34" src="https://img.shields.io/badge/proofs-Lean_4.34-2bd47d?style=flat-square">
</p>

**Agents write code faster than anyone can review. CleverLang is a fast systems language with formal verification built in.**

Next to a function you, or your agent, write a `law`: what the function must do. The compiler either proves it for every input or hands back the exact input that breaks it, so the agent can fix the code before anyone reads it. CleverLang reads like Kotlin, is memory-safe without lifetime annotations, and one source compiles to native code, WebAssembly, JavaScript, GPU kernels, bare metal and Lean 4.

> **Beta.** CleverLang 0.1 is beta software. The language, standard library and tools are tested and used to build real programs, but names and interfaces may still change before 1.0.

## A law, proved

```clever prove
fun average(a: U32, b: U32): U32 = a + (b - a) / 2

law average_between(a: U32, b: U32):
  a > b || (a <= average(a, b) && average(a, b) <= b)
  proof by bv
```

```console
$ clever prove average.clvr
proven (clever kernel)  average_between  [sha256:9d9b5024fa54…; bv]
```

That is every one of the 2⁶⁴ input pairs. Write the body the usual way, `(a + b) / 2`, and the build answers with the input that breaks it:

```console
$ clever laws average.clvr --cex
bv FAIL law average_between: the claim traps at a = 4294967295, b = 4294967295
```

## What's different

- **No lifetimes.** A borrow (`&T`, `&mut T`) is passed down into a call, never stored or returned, so there is nothing to annotate.
- **Checked by default.** Overflow and bounds are checked, and a check is removed only where it is proved unnecessary.
- **`Secret<T>`.** Code whose timing depends on a secret doesn't compile, so side-channel leaks are compile errors.
- **No ambient authority.** Files, network, clock and randomness enter at `main(io: Io)` and are passed down. A signature tells you what a function can touch.
- **Packages built against supply-chain attacks.** Each dependency declares what it may touch (`caps = []` for a JSON library). If an update reaches further, the build stops and names the function. No build scripts, and updates are re-proved on your machine.
- **One source, every target.** C, WebAssembly, JavaScript, Metal, CUDA, WGSL, freestanding C for bare metal, and a Lean 4 model of your code.

```clever compile-fail
export fun checkPin(pin: &Array<Secret<U8>, 8>, guess: &Array<U8, 8>): Bool {
  for (i in 0u32 until 8u32) {
    if (pin[i] != guess[i]) { return false }
  }
  true
}
```

```console
$ clever check pin-secret.clvr
pin-secret.clvr:3:9: no secret control flow: secret condition of `if` / `when`; use `select(c, a, b)` (in `checkPin`)
```

## Fast

| | CleverLang | Against |
|---|---:|---|
| ML-KEM-768 encapsulation | **6.70 µs** | liboqs 10.81 µs, OpenSSL 14.68 µs |
| ML-DSA-65 signing | **85.25 µs** | liboqs 92.41 µs, OpenSSL 346.35 µs |
| TLS 1.3 handshake | **101.5 µs** | OpenSSL 220.2 µs, rustls 93.9 µs |
| `F64` formatting, 10⁵ values | **1,233 µs** | `ryu` 2,359 µs |
| UTF-8 validation, 1 MiB | **67–72 µs** | Rust `std` 584–816 µs, `simdutf8` 66–70 µs |

Measured on an Apple M5 Max. Where it loses: the TLS handshake is 6–7% behind rustls. Every row, with its method and receipt, is in [BENCHMARKS.md](BENCHMARKS.md).

## Wave one: post-quantum

CleverLang launches in waves of real software, raced against what it replaces.

| | |
|---|---|
| [clever-pq](https://github.com/cleverlang/clever-pq) | ML-KEM and ML-DSA (FIPS 203, 204): 51 wins and 0 losses across 15 operations against OpenSSL, liboqs, RustCrypto and libcrux |
| [clever-tls13](https://github.com/cleverlang/clever-tls13) | TLS 1.3 with the X25519MLKEM768 hybrid key exchange, at 2.17× OpenSSL's handshake speed |

More waves follow: the network, the foundations, data and media. The compiler itself is also written in CleverLang: [cleverc](https://github.com/cleverlang/cleverc) runs in your browser (experimental).

## Get started

On macOS (Apple silicon) and Linux (x86-64 and ARM64):

```sh
curl -fsSL https://cleverlang.org/install.sh | sh
```

The installer is itself a CleverLang program, and it runs in the kernel sandbox: files under `~/.clever` only, no network, no processes. It checks the release before it unpacks anything, and offers to install the Lean that `clever prove` uses with elan if you do not have it. Other platforms: build from source, below.

Or hand it to your agent. Paste this into any coding agent:

```text
Set up CleverLang and try it out. On macOS (Apple silicon) or Linux (x86-64 or ARM64), install it with `curl -fsSL https://cleverlang.org/install.sh | sh` and use ~/.clever/bin/clever; elsewhere, clone https://github.com/cleverlang/cleverlang and follow "Building from source" in docs/book/01-quickstart.md. Then write a small function of your own with a law (like the clamp example in the quickstart), run `clever check` and `clever prove` on it, and show me what was proved, or the input that breaks it.
```

Or build it yourself from source with [Lean 4.34](lean-toolchain) (via [elan](https://github.com/leanprover/elan)), `clang` and Node 24:

```sh
lake build                                   # .lake/build/bin/clever
clever check examples/goldilocks_laws.clvr   # types, ownership, secrets
clever prove examples/goldilocks_laws.clvr   # prove every law
clever c tests/io/hello.clvr --exe -o hello && ./hello
```

With [the NatIR backend](docs/NATIR.md), `clever c tests/io/hello.clvr --exe --natir -o hello` writes a native executable for macOS ARM64 or Linux ARM64 and x86-64.

Then read [the book](docs/book/README.md): a [quickstart](docs/book/01-quickstart.md), a [language tour](docs/book/02-language-tour.md), and a guide [for Rust, Kotlin and Lean programmers](docs/book/07-coming-from-rust-kotlin-lean.md).

## Learn more

[What is proved, and what is trusted](docs/verification.md) · [Security](SECURITY.md) · [Vision](docs/VISION.md) · [Changelog](CHANGELOG.md) · [Contributing](CONTRIBUTING.md)

## License

CleverLang is licensed under the [Apache License 2.0 with LLVM Exceptions](LICENSE), the license LLVM uses. It covers every version of this repository, including commits made before the license file was added. Programs you compile with CleverLang carry no obligations from the parts of the standard library and runtime the compiler embeds in them. Third-party material is listed in [NOTICE](NOTICE).
