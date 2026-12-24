# Direct native compilation with NatIR

`clever c --natir` runs the Clever frontend, monomorphization and Flow pipeline,
then writes the text accepted by `clever-nat compile-ir`. With `--exe` it runs
that image writer. The executable path needs no C toolchain, assembler, linker,
system C library or external signing tool.

Build the two compilers once. From the Clever root on an ARM64 Mac, set
`NAT` to the clever-nat checkout.

```sh
lake build clever
export CLEVER="$PWD/.lake/build/bin/clever"
export CLEVER_NAT="$NAT/bin/clever-nat"
CLEVER="$CLEVER" sh "$NAT/scripts/build.sh"
"$CLEVER" c tests/cleverlibc/hello_args.clvr --natir --exe --keep-natir -o hello
RACE_VALUE=bridge ./hello world    # prints world and bridge, exits 17
"$CLEVER" c tests/cleverlibc/hello_args.clvr --backend natir --exe --platform linux-arm64 -o hello-linux
"$CLEVER" c tests/cases/adt_boundary.clvr --natir -o library.natir
```

`CLEVER_NAT` takes priority. Without it, the CLI checks for the paired
`clever-nat-04/bin/clever-nat` checkout beside the source tree and then uses
`clever-nat` on PATH. The targets are `darwin-arm64`, `linux-arm64` and
`linux-x86_64`. The default is the host. Use `--target` to select a machine
for text output. Without `--exe`, a source without an Io entry emits its
exported functions and their dependencies. With `--keep-natir` the intermediate
file is OUT.natir. Otherwise the CLI removes it on both success and failure.

I/O errors (SPEC-v3 §4.4) are not reported on this route yet: its runtime belongs to
clever-nat. A program that asks for them (`Out.error`, also through the std writers over `Out`)
is refused with `unsupported host import clever_io_out_error`. `In.error` always answers 0 here,
and an error nobody looked at stays silent.

## Lowering

The emitter uses immutable SSA names and reserves NatIR variables for Flow
slots. Block labels denote continuations and loop labels denote headers.
Counted loops use the less-than comparison on the body edge. Fixed address
offsets stay on loads and stores. Bounds checks use trap code 4. Branches for
Flow assumptions preserve their dominating facts. Functions with Flow
`aliased` parameters use `mayalias` and other functions keep the backend's
borrow guarantees.

Flow's 128-bit limb legalization, vector scalarizer and primitive expansions
cover operations outside the target instruction set. Supported SIMD operations
and carry chains remain native. Large return tuples use caller storage when
they exceed the common result register budget. Floats cross between integer
bit patterns and FP registers at the operation boundary. The runtime implements
Flow heap charges, nested arenas and IO separately from the standalone
frontend's buffer layout. See clever-nat's docs/NATIR_FORMAT.md for the ABI.

The current host adapter covers standard stream reads and writes, arguments,
environment lookup and clocks. Reachable unimplemented imports fail compilation.
Parallel ranges use the sequential thunk convention. This route does not
provide C FFI linking, sandbox installation, debug info, incremental C builds,
DIT or the C backend's secret stack erasure. Functional tests of secret
operations do not establish constant-time behavior.

## Differential harness

Pass `--exe --calls FILE` to build an indexed executable. Each nonblank line
contains a function and its arguments in the syntax of `clever run --calls`.
Execute the result with a zero-based row number. The harness packs the arguments,
calls the generated function, and prints the result and mutated arguments.
Traps exit 3. A fresh process per row isolates mutations and traps. The harness
can also pass a `raw:[...]` byte image of a plain exported record or enum to
exercise Flow's boundary validation. It rejects raw heap handles.

```sh
python3 tests/natir/smoke.py
python3 tests/natir/diff.py darwin-arm64
python3 tests/natir/diff.py linux-arm64
python3 tests/natir/diff.py linux-x86_64
python3 tests/natir/score.py > score.jsonl
```

Linux execution uses Docker and Alpine 3.20. The differential runner includes
.native.expect calls. For directives specifying a ULP tolerance it obtains the
interpreter's actual result and still compares bytes. The benchmark runs on
macOS and checks all three targets against the same source compiled with
clang. It also checks the seven handwritten C twins. The JSON includes each
sample and the medians in milliseconds.

## ARM64 JIT

Build from the compiler root on Apple Silicon or Linux ARM64. The bootstrap
requires the paired backend sources, clang, xxd and Lean. Run it again after
changes to the backend, runtime or host. The ordinary Lake build also works
without a paired checkout and reports how to enable the JIT on first use.

```sh
sh tools/build-natir-jit.sh "$NAT"
RACE_VALUE=bridge "$CLEVER" run --jit tests/cleverlibc/hello_args.clvr -- world
"$CLEVER" run --jit tests/heap/arena/exe.clvr --jit-bench 11
python3 tests/natir/jit_smoke.py
python3 tests/natir/diff.py darwin-arm64 --jit
```

The bootstrap statically links the Clever compiler library and embeds its
runtime source. At run time the CLI passes the emitted IR directly through
the Lean FFI. The host relocates into staging bytes using final addresses,
installs the code and pool, flushes the instruction cache and calls
`__nat_start`. The JIT runs trusted programs with process privileges. It has
no subprocess isolation. Each code/pool and data reservation is 64 MiB.
The host rejects a pair outside AArch64 ADRP reach.

`--jit-bench N` lowers the source once, then compiles, relocates, installs
and executes N fresh images, stopping on a nonzero return. Standard streams
are shared across iterations. Timing records go to stderr. The total starts
before mapping and ends after the program returns and its heap is reclaimed.
It excludes source lowering and final image disposal. For whole-command
comparisons use `run --jit`, `run --natir` and `run --clang`. Plain `run`
continues to select the interpreter.

`--jit --calls FILE --jit-all` compiles one indexed harness per source.
The runner resets writable globals and frees heap mappings between rows,
including after traps. Each row emits its output followed by a NUL byte,
decimal exit status and another NUL. The differential driver compares the
complete framed stream directly with AOT before checking the fixture.

For eligible counted buffer loops the emitter checks uniqueness once on
the nonempty path. A single scalar payload store cannot change the handle
or length. The preheader checks a full range by subtraction to avoid wrap.
Unsupported control flow, alias exceptions and other mutations keep the
original checks. Keeping reserve out of line preserves caller alias facts.

To reproduce the paired benchmark, save the previous CLI, backend core and
runtime as `before`, `nat-before` and `rt-before.clvr` in a baseline directory.
Set `CLEVER_NAT` as above and run
`python3 tests/natir/jit_score.py /path/to/native-lab /path/to/baseline`.
