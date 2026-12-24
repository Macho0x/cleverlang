# bench/net: one event loop, many connections

What a loop costs per request, for the pollers behind `Net.poller` and for others that do the
same work. Every server is one thread on one CPU and gives the same small HTTP answer.

| server | what it is |
|---|---|
| `clever-uring` | `server.clvr`, C runtime, `CLEVER_NET_POLLER=uring` |
| `clever-epoll` | the same binary with the epoll poller |
| `clever-llvm-epoll` | `server.clvr` as `clever c --exe` builds it by default (cleverlibc) |
| `clever-llvm-uring` | the same binary with cleverlibc's io_uring poller: CleverLang down to the system call |
| `c-epoll` | `epoll.c`, the same loop in C |
| `rust-tokio` | `rust/`, tokio's current-thread runtime |
| `blood-poll` | the server of Blood's concurrency arena (readiness polling; no pipelining) |
| `blood-uring` | `blood/`, Blood's `http.serve` over its io_uring reactor. A whole HTTP framework: it does more for each request than the others |

Suites (`run.py --suite`):

- `active`: `client.c` opens N connections, then sends R requests on each.
- `barrier`: the server answers nobody until all N connections are open, then all at once, and closes.
- `wrk1`, `wrk16`: `wrk`, keep-alive, 1 and 16 requests in each write. Read no latency from
  `wrk16`: wrk's correction reports 0 for most of them.
- `strace`: system calls per request, in a run that is not timed.

`client.c` compares every answer byte for byte, and its 64-bit checksum over (connection,
round) with the value it must have; the server prints the peak of open connections. A run where
any of it is wrong counts as failed.

## Running it (Linux x86-64, 8 hardware threads)

    python3 bench/net/mk.py clever bench/net/server.clvr server.c   # this checkout's C runtime
    clang -std=c11 -O3 -march=x86-64-v3 -o server server.c -lpthread -lm
    clever c bench/net/server.clvr --exe --release -o server-llvm
    clang -std=c11 -O3 -march=x86-64-v3 -o epoll epoll.c
    clang -std=c11 -O3 -o client client.c -lpthread
    (cd rust && cargo build --release)                              # as ./tokio
    sh ns.sh python3 run.py --reps 5 --suite active,barrier
    sh ns.sh python3 run.py --reps 5 --suite barrier --conns 100000 # needs `ulimit -Hn` > 100100

All binaries, `run.py`, `ns.sh`, `pipeline.lua` and `wrk-src/wrk` go in one directory. `ns.sh`
takes `/tmp/bvc.lock` and a private network namespace, so that the host's firewall is not in the
measurement. The server has CPU 0 to itself and the load never runs on that core's sibling. CPU
time is that of CPU 0, softirq included: Linux charges loopback TCP to no process. `busy` near 1
means the server was the limit; where it is well below 1 (`barrier`), compare wall time.
`--only clever-uring@1024x4096` runs with other buffers (count x size).

`udp.clvr` prints ns per 1200-byte datagram, 32 at a time: `sendTo`, a batch of records, a batch of
segments, `recvFrom`, a received batch; then the percentage received and the wrong ones (must be 0).
`clever c bench/net/udp.clvr --exe --release [--via-c] -o udp && taskset -c 2 ./udp`
