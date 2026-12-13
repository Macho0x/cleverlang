# Three-target LLVM checks

Run from the repository root on Apple Silicon with an Apple SDK, Lean, Python
3.9+, LLVM and LLD on PATH, zstd and Docker with both Linux architectures.
The projects and corpora have the layout used by [the performance
tests](../perf/README.md). Set CLEVER_PROJECTS for a different project root.
The output tree is `out/grand`.

```sh
lake build clever
export CLEVER_STD="$PWD/lib/std"
bash tests/io/run.sh
bash tests/llvm/perf/prepare.sh
python3 tests/llvm/unified/build.py
GUEST_AMD64=1 bash tests/llvm/unified/run.sh
bash tests/llvm/unified/growth.sh
```

The builder records hashes, IR, tool calls, temporary-file checks and
linkage for 30 executables per Linux architecture and 22 on Darwin. Its
interposers reject C drivers. On Linux it captures the object, checks a
second link with symbols and compares the stripped link byte for byte.
On Darwin it verifies the sole dependency and checks undefined symbols
against the IR declarations plus the system thread-local bootstrap.

The runner uses the cleverlibc integration fixtures, including Landlock,
seccomp, worker counts, the descriptor stress test and the app projects'
own checks. Use GUEST_AMD64=1 on Rosetta to boot a full x86-64 kernel
for Landlock. The growth test exercises both backends on all platforms.

For a matched timing control, supply a PR 5 compiler built from `9fc0fcac`.
The benchmark stage also verifies the heavy workloads against the reference
outputs. Keep the machine idle during timings.

```sh
CLEVER=/path/to/pr5/clever python3 tests/llvm/unified/build.py --baseline
bash tests/llvm/unified/bench.sh
```

Native timings include process creation and output capture. Each of the
three warmups and 15 timed invocations must match exit status and bytes.
Find and grep results are sorted by line for comparison. The Linux trials
use Hyperfine with the same counts after a separate output check. Keep
the unmodified PR 5 thread default and leave CLEVER_THREADS unset.
