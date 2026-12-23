# Lane 3: io_uring, C10K and C100K

Branch `perf/io-uring-net`, from v0.4.2. Host: EPYC 9B45 (Zen 5), 4 cores / 8 threads, Linux 7.2.9.
Every server is one event loop on one CPU, in a network namespace of its own (Docker's firewall
rules are not measured). How to run it and what each server is: `bench/net/README.md`.

## Result

`CLEVER_NET_POLLER=uring` puts an io_uring reactor behind `Net.poller`. No source change; epoll
stays the default, and what the program gets where the kernel or a seccomp filter refuses io_uring.

Medians of the undisturbed runs, [lowest..highest], of 5 repetitions. Every answer was compared
byte for byte and by a 64-bit checksum; no run failed.

| requests/s | clever uring | clever epoll | C epoll | tokio | Blood poll | Blood io_uring |
|---|---:|---:|---:|---:|---:|---:|
| C100K barrier | **130.5k** [128..132] | 96.3k [94..97] | 96.6k [95..98] | 87.8k [88..90] | 32.3k [19..33] | n/a |
| C10K barrier | **73.2k** [70..90] | 63.5k [51..65] | 63.9k [60..65] | 62.2k [60..64] | 58.5k [55..60] | n/a |
| C10K, 10 requests each | 219.2k [218..222] | 213.5k [211..224] | 213.4k [209..224] | 200.0k [194..206] | 198.0k [65..201] | n/a |
| wrk keep-alive, 1024 connections | **589k** [585..593] | 544k [540..551] | 559k [556..574] | 475k [471..481] | 457k [454..465] | 473k [470..474] |
| wrk, 16 pipelined (1) | 8.29M [8.25..8.39] | 8.03M [7.91..8.09] | 6.81M [6.59..6.86] | 6.75M [5.54..6.82] | no pipelining | 3.74M [3.70..3.80] |

| C100K barrier | clever uring | clever epoll | C epoll | tokio | Blood poll |
|---|---:|---:|---:|---:|---:|
| wall, ms | 766 | 1038 | 1035 | 1139 | 3098 |
| after all are open, ms | 420 | 690 | 677 | 773 | 722 |
| p99, ms | 428 | 688 | 677 | 773 | 2366 |
| peak RSS, MiB | 13.3 | 4.0 | 3.7 | 88.7 | 10.5 |

| wrk keep-alive | clever uring | clever epoll | C epoll | tokio | Blood poll | Blood io_uring |
|---|---:|---:|---:|---:|---:|---:|
| system calls per request | 0.026 | 2.06 | 2.05 | 2.09 | 3.12 | 1.02 |
| p99, µs | 1860 | 1980 | 1890 | 2230 | 4180 | 48420 |

(1) From the build before the closed-poller fix, which adds one branch to `recv`.

What this does and does not show:

- The gain is large where many sockets become ready or close at once (+35 % over C epoll at C100K),
  small on keep-alive (+5 %), and C10K active is a tie (the ranges overlap).
- 80 times fewer system calls buys only 5 % because most of a request is the kernel's TCP on
  loopback, which both paths run.
- Blood's io_uring server is `http.serve`, a whole framework; ours answers a fixed response. Its
  row compares two programs, not two reactors. Its arena server spends most of the C100K barrier
  getting connections open: compare "after all are open".
- io_uring costs memory: 13 MiB against 4 at C100K.

## Findings

- **`clv_net_mu` was already off the hot path in 0.4.2** (atomic chunk table; the mutex guards only
  growth). Nothing to do.
- **Cancelling 100k multishot receives was 43 % of CPU**: the kernel searches at most 256 lists.
  Past 4096 armed, a closing socket is shut down instead. After open: 964 ms to 414 ms.
- **An epoll set never sees a `DEFER_TASKRUN` ring whose work is still deferred.** A task parked on
  the poller slept forever (`tests/io/runtime_gaps.clvr` hung). The compiler now marks programs
  whose tasks park on descriptors, and they keep epoll.
- Tried, no measurable gain, not adopted: 1024 to 16384 buffers of 1 to 16 KiB (wrk only);
  `COOP_TASKRUN` alone (same speed, 11.8 against 4.8 MiB). Not measured: `SQPOLL` (needs a second
  CPU and breaks the rule that a send is never pending) and `SEND_ZC` (the API lends the caller's
  buffer for the call only, so it would need a copy anyway).

## Limits

- The reactor is in the C runtime only (`clever c --exe --via-c`). The default build uses
  cleverlibc, which still has epoll only.
- One thread waits on a ring poller; a second one gets `fsFail` and a message. The other differences
  from epoll are listed at the top of `runtime/clever_uring.c`.

## Checks

`tests/io/net_poller.sh` runs one program over the whole poller contract under epoll, kqueue and
io_uring (also with too few buffers), plain and under ASan, UBSan and TSan. By hand: 400 connections
with 60 descriptors, io_uring refused by injected EPERM, 300 slow readers of pipelined answers.
`tests/run.sh` (fast tier): 54 of 54 sections, before the closed-poller fix.
