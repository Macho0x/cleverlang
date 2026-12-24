# Documentation

Start with the [book](book/README.md). Every Clever snippet in it is compiled, and every law
proved, by `tools/check_docs.py`.

| Where | What |
|---|---|
| [book/](book/README.md) | The language, chapter by chapter, ending with a one-page reference |
| [VISION.md](VISION.md) | Why Clever exists and the rules its design is judged by |
| [verification.md](verification.md) | What is proven, about what, and how to check it again |
| [guides/GATE.md](guides/GATE.md) | `clever gate` (every check, one receipt) and `clever mutate` |
| [guides/DEBUGGING.md](guides/DEBUGGING.md) | Error messages, `-g`, source maps, lldb and gdb |
| [guides/OPTIMIZER.md](guides/OPTIMIZER.md) | The Flow optimizer, `--no-opt`, `--opt-off`, translation validation |
| [guides/freestanding-drivers.md](guides/freestanding-drivers.md) | `--freestanding`, `Mmio` and the three example drivers |
| [guides/PROOF_STATUS.md](guides/PROOF_STATUS.md) | Every law in the repository and how it is discharged |
| [internals/](internals/lower.md) | Notes on [Lower and Legalize](internals/lower.md), [the Lean model](internals/leanmodel.md) and [the two wasm routes](internals/wasm.md) |
| [perf/](perf/SCOREBOARD.md) | The measurement notes behind [BENCHMARKS.md](../BENCHMARKS.md): [SCOREBOARD](perf/SCOREBOARD.md), [TEXT](perf/TEXT.md), [MAP](perf/MAP.md), [HASHMAP](perf/HASHMAP.md), [WASM-DIRECT](perf/WASM-DIRECT.md), [JS](perf/JS.md), [CUDA-BLACKWELL](perf/CUDA-BLACKWELL.md); and the records [X25519](perf/X25519.md) and [VESTA-GAP](perf/VESTA-GAP.md) that code comments cite |
| [spec/](spec/README.md) | The implementer specifications the source cites by section |
| [proposals/](proposals/token-savings.md) | Design proposals under discussion: [token-frugal syntax](proposals/token-savings.md) |

At the repository root: [README.md](../README.md), [BENCHMARKS.md](../BENCHMARKS.md),
[CONTRIBUTING.md](../CONTRIBUTING.md) (build, layout, tests, proofs, caches),
[SECURITY.md](../SECURITY.md) (the trusted base and how to report a vulnerability) and
[CHANGELOG.md](../CHANGELOG.md).
