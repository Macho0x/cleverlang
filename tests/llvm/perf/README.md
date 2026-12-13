# Direct LLVM performance and correctness

Run from the repository root with LLVM 23, LLD, Lean, Python 3 and Docker on PATH.
The Linux target toolchain for the musl control belongs under `out/targets`.
Use copies of the PR 4 compiler (509f1e4a) at `out/perf/before` and the
v0.3.0 compiler (4d595c58) at `out/race/baseline`. Set `CLEVER_PROJECTS`
to the directory containing the local projects and bench-corpora. The
release app directory defaults to `$CLEVER_PROJECTS/native-lab/blood/release-git`
and can be overridden with `CLEVER_APPS`. No dependency sources are edited.

```sh
lake build clever
bash tests/llvm/verify.sh
bash tests/llvm/run.sh
bash tests/llvm/features.sh
bash tests/llvm/compat.sh
python3 tests/llvm/corpus.py
python3 tests/llvm/perf/differential.py
bash tests/llvm/perf/prepare.sh
bash tests/llvm/perf/build.sh pr4 pr5 c musl current
bash tests/llvm/perf/check.sh
# Darwin arm64 test host with Homebrew LLVM and Xcode
bash tests/llvm/perf/asan.sh
bash tests/llvm/perf/bench.sh
bash tests/llvm/perf/bench.sh current
python3 tests/llvm/perf/score.py
```

The differential runner adds an Io entry point to a copy of each eligible
fixture. It checks stdout and mutable results against the fixture and
the interpreter before running both release binaries. The ASan script
instruments the emitted IR of `view_alias` and uses a separate LLVM driver
to pass two adjacent, unaligned views of the same allocation.

The four-way run holds the C control at PR 4 except for ML-KEM, which
requires the bare TLS scrub fix on AMD64. The second run rebuilds C on
the current branch for every workload, including the new block clearing
code, and puts C first. The C controls use the release profile. Linux
programs run from the container filesystem. Each timing includes process
launch, file I/O and writing output to Hyperfine's sink.

The library drivers exercise JSON validation plus minification, Markdown
rendering, zstd decompression and level-3 compression, the EVM package's
Keccak-256 API and 32 deterministic ML-KEM-768 key generations with public
key checks. The fixtures use a GSOC JSON file, SPEC-v3.md and Sherlock
Holmes. The runners compare outputs before timing. Find results are
unordered. The ordinary LLVM suite also checks exact rg output order.
Logs in `out/perf` contain SHA-256 receipts, ELF sizes and Hyperfine CSV
blocks with means, standard deviations, medians, CPU times and extrema.
AMD64 timings under translation are specific to the host.
