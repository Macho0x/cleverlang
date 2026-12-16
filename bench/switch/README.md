# `switch` (0.3.2): dispatch benchmarks

`gen_dispatch.py N` writes a dispatcher over N cases twice: `runSum`, a `when` on an enum
of N unit variants, and `runInt`, an integer `when` with N literal arms. Opcodes come from a
linear congruential generator, so the dispatch is not predictable. `run.py` compiles it with
`clever c`, links a timing driver (clang -O2) and reports the cost of one dispatch. With
`--base PATH` it also builds the program with another compiler and checks that both print
the same results.

    bench/switch/run.py --base /path/to/clever-0.3.1 --iters 100000000 --reps 5

Measured on 16 Dec 2026, Apple M5 Max, Apple clang 21. The machine was shared (load average
9 to 27 during these runs), and figures are medians of 5 runs.

| N = 256 | 0.3.1 (`ite` chain) | 0.3.2 (`switch`) |
|---|---|---|
| `clever c` | 2.10 s, 80 MB | 0.11 s, 68 MB |
| C | 0 `switch`, nesting depth 257 | 3 `switch`, nesting depth 3 |
| `runSum` | 9.41 ns/dispatch | 7.20 ns/dispatch (1.31×) |
| `runInt` | 9.74 ns/dispatch | 7.45 ns/dispatch (1.31×) |

Random dispatch mostly costs an indirect-branch mispredict, and clang already turns some
`==` chains into a switch itself, so the run-time gain is smaller than the change in shape.

## clever-wasm

Its four units through `clever c --require-noabort`, median of 3 runs that alternate between
the compilers, and the range of the peak RSS. "Switch only" is the first commit of 0.3.2,
before functions were optimized in parallel and ladders folded ahead of inlining:

| | 0.3.1 | 0.3.2, switch only | 0.3.2 |
|---|---|---|---|
| `jit_x86_64_api.clvr` | 25.78 s, 368–374 MB | 24.72 s, 358–369 MB | 3.02 s, 383–384 MB |
| `jit_api.clvr` | 19.12 s, 317–331 MB | 21.28 s, 314–330 MB | 2.49 s, 338–342 MB |
| `api.clvr` | 6.51 s, 266–267 MB | 5.94 s, 259–260 MB | 1.26 s, 269–286 MB |
| `webgpu_wgsl_msl.clvr` | 2.64 s, 261–270 MB | 2.19 s, 262–267 MB | 1.00 s, 258–262 MB |

These are wall-clock times on 18 cores, so they depend on how many are free. CPU time fell
too: 38.4 → 17.5 s for `jit_x86_64_api`, 29.2 → 15.0 s for `jit_api`, 8.5 → 4.7 s for `api`
and 3.7 → 3.2 s for `webgpu_wgsl_msl` (user time, one run each). Every unit has 0 trap sites (`clever checks`).

`switch` statements / `case` labels / `} else {` in the C:

| | 0.3.1 | 0.3.2, switch only | 0.3.2 |
|---|---|---|---|
| `jit_x86_64_api` | 0 / 0 / 27,399 | 59 / 1,498 / 26,632 | 211 / 2,449 / 25,663 |
| `jit_api` | 0 / 0 / 23,839 | 56 / 1,494 / 23,124 | 185 / 2,794 / 21,881 |
| `api` | 0 / 0 / 4,414 | 42 / 1,292 / 3,748 | 43 / 1,297 / 3,743 |
| `webgpu_wgsl_msl` | 0 / 0 / 2,647 | 16 / 245 / 2,490 | 37 / 494 / 2,318 |

The verified interpreter (`api.clvr`, clang -O3) on the workloads of clever-wasm's
`bench/bench_all.py`, minimum over 9 launches that alternate between the builds. Results and
fuel are the same in all of them:

| Workload | 0.3.1 | 0.3.2 | |
|---|---|---|---|
| fib | 28.85 ms | 26.06 ms | 1.11× |
| sieve | 4.79 ms | 3.98 ms | 1.20× |
| sha256 | 1.55 ms | 1.15 ms | 1.35× |
| crc32 | 7.14 ms | 5.84 ms | 1.22× |
| quicksort | 3.00 ms | 2.37 ms | 1.27× |
| memscan | 0.58 ms | 0.46 ms | 1.26× |
| bsearch | 3.98 ms | 3.28 ms | 1.21× |

The gain is the `switch` itself: the interpreter's opcode dispatch (`vmRunFrames`, an
`if`/`else if` ladder on the opcode) is a C `switch`. The later commits change its speed by
no more than the noise (0.97× to 1.03×).
