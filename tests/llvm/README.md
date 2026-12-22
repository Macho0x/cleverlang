# Direct LLVM backend

Build the compiler with `lake build clever`. Put LLVM and LLD on PATH. On
Apple Silicon, for example, use `export PATH=/opt/homebrew/opt/llvm/bin:/opt/homebrew/opt/lld/bin:$PATH`.

```sh
c=.lake/build/bin/clever
"$c" c tests/cases/vec_compress.clvr --backend llvm -o pack.ll
"$c" c tests/cleverlibc/hello_args.clvr --exe --platform linux-arm64 \
  --release --keep-ll -o hello
```

This backend is the default for `--exe` and `clever build`; `--llvm` makes
it an error, rather than a build through C, when something needs C.

The first command writes library IR. Imports, including any live heap or
parallel runtime hooks, are the embedder's responsibility. The second writes
a stripped static PIE Linux ELF and `hello.ll`. Use `linux-x86_64` for AMD64.
Omit `--release` to retain symbols. Fused floating-point operations on
AMD64 require FMA-capable hardware. Both Linux targets seal GNU_RELRO and support
`--sandbox` with Landlock and seccomp. Use `darwin-arm64` on Apple Silicon
for a native Mach-O executable. The driver requires opt and llc and links
directly with ld.lld on Linux targets or /usr/bin/ld against libSystem on
macOS. Set SDKROOT if the macOS SDK is in a custom location. Set
`CLEVER_TRACE_EXEC=1` to see the tool arguments.

## Reproduction

Run from the repository root. Generated files go under `out/llvm`. Set
`CLEVER_APPS` to a directory containing the release projects clever-sum,
clever-find and clever-rg (each with src/main.clvr), optionally clever-json.
The default is the local release-git directory used for the measurements.
Set `CLEVER` to override the current compiler. The purity and feature tests
need no Linux target packs. Docker must support linux/arm64 and linux/amd64.

```sh
bash tests/llvm/verify.sh
bash tests/llvm/features.sh
```

The oracle blocks C frontends, logs tool invocations independently and
checks the driver's trace. It inspects the temporary directory at each tool
boundary and the output directories after compilation. It assembles each IR
file without diagnostics, inspects ELF headers and checks the exact linker
input twice. A stripped relink must reproduce the file byte for byte. A
symbol-preserving link makes the undefined and forbidden symbol checks
meaningful. Use `bash tests/llvm/audit.sh` to rerun inspection on these files.

The feature suite builds the vector, secret, signed 128-bit and tail-call
fixtures, checks sample disassemblies, runs the arithmetic and SIMD self-test
in both containers and rejects applications using private platform syntax.

For the controls, point `BASELINE` at a saved v0.3.0 compiler (default
`out/race/baseline`) and `CLEVER_TARGETS` at its Linux musl target packs.
Only the controls need a C toolchain. Use a fresh cache for each compilation
as done by build.py. Keep each set of measurement logs separate.

```sh
set -eo pipefail
python3 tests/llvm/build.py c | tee out/llvm/c-final.log
python3 tests/llvm/build.py musl | tee out/llvm/musl-final.log
bash tests/llvm/run.sh
bash tests/llvm/bench.sh 2>&1 | tee out/llvm/bench.log
```

The runners use Alpine 3.20 and container-local data. The DNS test binds
UDP port 53 inside its own container. The app checks use independent
expected outputs plus byte comparisons across all three builds. The bonus
JSON driver imports the release library via a generated local dependency.
The benchmark runner installs Hyperfine from Alpine and copies executables
off the bind mount. Each CSV block has three rows, with times in seconds.
Compile records give host wall time in nanoseconds and stripped ELF bytes.

Two optional checks extend coverage. Run `python3 tests/llvm/corpus.py`
to compile every positive .expect fixture through assembly and object
generation. Run `bash tests/llvm/compat.sh` after verify.sh and features.sh
to check parsing on LLVM 18 through 23. It uses Alpine containers for
versions 18–21 and versioned local LLVM 22 and 23 tools.
