# `switch` (0.3.2): dispatch benchmarks

`gen_dispatch.py N` writes a dispatcher over N cases twice: `runSum`, a `when` on an enum
of N unit variants, and `runInt`, an integer `when` with N literal arms. Opcodes come from a
linear congruential generator, so the dispatch is not predictable. `run.py` compiles it with
`clever c`, links a timing driver (clang -O2) and reports the cost of one dispatch. With
`--base PATH` it also builds the program with another compiler and checks that both print
the same results.

    bench/switch/run.py --base /path/to/clever-0.3.1 --iters 100000000 --reps 5

Measured on 16 Dec 2026, Apple M5 Max, Apple clang 21. The machine was shared (load average
14 to 28), and figures are medians of 5 runs.

| N = 256 | 0.3.1 (`ite` chain) | 0.3.2 (`switch`) |
|---|---|---|
| `clever c` | 3.45 s, 86 MB | 0.29 s, 65 MB |
| C | 0 `switch`, nesting depth 257 | 3 `switch`, nesting depth 3 |
| `runSum` | 14.53 ns/dispatch | 11.63 ns/dispatch (1.25×) |
| `runInt` | 15.84 ns/dispatch | 10.81 ns/dispatch (1.47×) |

Random dispatch mostly costs an indirect-branch mispredict, and clang already turns some
`==` chains into a switch itself, so the run-time gain is smaller than the change in shape.

## clever-wasm (`fbf49ce`)

The two units that go through `clever c --require-noabort`, built with each compiler:

| | 0.3.1 | 0.3.2 |
|---|---|---|
| `jit_api.clvr`: compile, peak RSS | 18.9–24.3 s, 171–195 MB | 17.7–24.7 s, 186–226 MB |
| `jit_x86_64_api.clvr`: compile, peak RSS | 15.6–25.7 s, 175–202 MB | 15.8–17.2 s, 171–228 MB |
| trap sites (`clever checks`), both units | 0 | 0 |
| `jit_api` C: `switch` / `case` labels / `} else {` / deepest nesting | 0 / 0 / 15,656 / 79 | 44 / 1,352 / 15,073 / 25 |
| `jit_x86_64_api` C: the same | 0 / 0 / 14,028 / 79 | 43 / 1,266 / 13,427 / 17 |

Compile times are the ranges of two runs, alternating between the compilers. They are equal
within the machine's noise. The harness built with `tools/build_jit_bin.sh` (`CLEVER_TV=strict`:
every function passes the translation validator) was run on clever-wasm's
`bench/bench_all.py` workloads. Figures are the minimum over 7 launches that alternate
between the builds:

| Workload | verified interpreter, 0.3.1 → 0.3.2 | JIT compile |
|---|---|---|
| fib | 35.07 → 35.10 ms (1.00×) | 98 → 116 µs |
| sieve | 5.92 → 5.06 ms (1.17×) | 129 → 132 µs |
| sha256 | 2.28 → 1.53 ms (1.49×) | 418 → 380 µs |
| crc32 | 10.46 → 7.82 ms (1.34×) | 220 → 240 µs |
| quicksort | 4.71 → 3.71 ms (1.27×) | 734 → 720 µs |
| memscan | 0.85 → 0.70 ms (1.22×) | 231 → 236 µs |
| bsearch | 6.03 → 5.04 ms (1.19×) | 237 → 238 µs |

The interpreter's opcode dispatch (`vmRunFrames`, an `if`/`else if` ladder on the opcode)
is now a set of C `switch`es. The JIT's machine code is byte-identical between the two
builds (compared with `jit_bench --dump`), so its run time does not change.
