# Lane 3: io_uring at C10K and C100K, batched UDP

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
| C100K, 10 requests each (2) | 227.2k [225..229] | 223.8k [220..226] | 226.1k [223..229] | 201.2k [200..202] | 90.3k [76..92] | n/a |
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
(2) 3 repetitions; 2 undisturbed ones for clever uring and C epoll.

What this does and does not show:

- The gain is large where many sockets become ready or close at once (+35 % over C epoll at C100K),
  small on keep-alive (+5 %), and with 10 requests each it is a tie at C10K and C100K (the ranges overlap).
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
- Tried, no measurable gain, not adopted: 1024 to 16384 buffers of 1 to 16 KiB (C100K barrier
  128k to 132k, C10K 218k to 224k, all overlapping). `COOP_TASKRUN` alone is slower: 108k against
  131k at the C100K barrier, 211k against 224k at C10K. Not measured: `SQPOLL` (needs a second
  CPU and breaks the rule that a send is never pending) and `SEND_ZC` (the API lends the caller's
  buffer for the call only, so it would need a copy anyway).

## Round 2: batched UDP, shared UDP ports, fewer system calls per connection

New in `Net`, in both native runtimes, wasm's test host and the interpreter's oracle. The record
format is described at `Net.udpSendBatch` in `Clever/Prelude/io.clvr`.

- `udpSendBatch(s, msgs, src)`: many datagrams to any peers; a record with a segment size is cut
  into datagrams by the kernel (`sendmmsg` + `UDP_SEGMENT`; macOS `sendmsg_x`).
- `udpRecvBatch(s, msgs, buf)`: up to 64 at a time (`recvmmsg`; macOS `recvmsg_x`).
- `udpBindReusePort(addr, port)`: several workers on one port; Linux spreads peers over them.

ns per 1200-byte datagram, Linux loopback, one CPU, 32 at a time (`bench/net/udp.clvr`, medians of 5):

| | one call each | batch, a record each | batch, one record in segments |
|---|---:|---:|---:|
| send, C runtime | 804 | 706 | **153** |
| send, cleverlibc | 781 | 701 | **154** |
| receive, C runtime | 519 | **119** | n/a |
| receive, cleverlibc | 166 | **129** | n/a |

For Lane 4: put all datagrams for one peer in one record with a segment size (5 times cheaper);
separate records save only 10 to 12 %. The C runtime's `udpRecvFrom` spends some 350 ns more than
cleverlibc's with the same system call; the likely cause, not profiled, is writing the peer's
address as text. The batch calls give it in binary.

System calls for a connection with one request (Linux, `strace -c`, 2000 connections):

| | before | after |
|---|---:|---:|
| C runtime | 7 (one a failed `EPOLL_CTL_MOD`, one `TCP_NODELAY`) | 5 |
| cleverlibc | 5 | 5 |

In requests/s this is small: C100K barrier 95.1k [95..97] to 97.2k [96..99], C10K barrier no
measurable change (67.8k [61..71], 65.9k [60..68]). For Lane 1: `setNoDelay(c, 1)` costs nothing on accepted
sockets and those of `connectStart`. A socket of plain `connect` does not have the option in the C
runtime, so the call still does its work there.

Found on the way:

- **A UDP port could be bound twice** in the C runtime on Linux, by any two sockets, and the newer
  one took the datagrams: `udpBind` set `SO_REUSEADDR`. Older than this branch; it is for TCP only
  now. It showed as one lost datagram in 40, once in some 500 runs.
- **musl's `sendmmsg` is a loop of `sendmsg`**, so `--platform linux` builds saved nothing. The
  runtime makes the system call itself.
- Linux may answer `udpBindReusePort(addr, 0)` with a port that another process of the same user
  shares already (69 of 2000 in a probe). Give shared sockets a fixed port, or one from `udpBind`.
- A default build falls back to the C runtime with only a note when `sys/` code does not pass its
  checks; the tests now fail on that note.

## The reactor in CleverLang

`lib/std/src/sys/cleverlibc/uring.clvr`: the default build answers `CLEVER_NET_POLLER=uring` too,
with no C from the program down to the system call. Medians of 5 undisturbed runs, [lowest..highest].

| requests/s | cleverlibc uring | C uring | cleverlibc epoll | C epoll | tokio |
|---|---:|---:|---:|---:|---:|
| C100K barrier | **130.7k** [126..134] | 128.3k [123..130] | 96.1k [93..98] | 97.1k [97..99] | 89.1k [89..90] |
| C10K barrier | 81.5k [76..83] | 79.4k [77..86] | 66.5k [63..69] | 69.1k [62..70] | 62.6k [61..64] |
| C10K, 10 requests each | 223k [219..227] | 224k [224..226] | 222k [214..224] | 221k [216..221] | 200k [199..203] |
| wrk keep-alive, 1024 connections | 600k [598..602] | 599k [592..600] | 569k [564..577] | 567k [566..569] | 484k [480..486] |
| wrk, 16 pipelined | 8.56M [8.51..8.59] | 8.59M [8.57..8.64] | 8.44M [8.37..8.61] | 6.93M [6.79..6.96] | 6.99M [6.93..7.09] |

System calls per request (keep-alive): 0.027 against 0.026. Memory at C100K: 20.5 MiB against 13.4
(cleverlibc's epoll build has 9.3, the C one 3.7). A program with a poller grows by 29 KiB on Linux.
No compiler primitive was missing; the compiler only passes `ringPoller`, so that programs whose
tasks park on descriptors keep epoll. 87 lines with `unsafe` in the file, by cleverlibc's convention.

### Against monoio

monoio 0.2.4 (Rust, io_uring), every server built for the host's CPU (Zen 5, `-mcpu=native`; a normal
build of ours is baseline x86-64). Medians of 5 rounds (6 at 100,000), [lowest..highest]; in a round
each server runs once, back to back in one hold of the lock, and a round that anything disturbed is
thrown away. The last column is monoio with 64 accepting tasks, DEFER_TASKRUN and TCP_NODELAY taken
from the listener.

| requests/s | cleverlibc uring | before | C uring | monoio | monoio, tuned |
|---|---:|---:|---:|---:|---:|
| C100K barrier | 138.0k [135..140] | 131.4k [126..134] | 130.9k [128..134] | 138.9k [134..141] | 134.8k [131..139] |
| C10K barrier | 81.3k [78..83] | 78.8k [76..85] | 82.2k [76..83] | 84.4k [81..86] | 79.4k [72..85] |
| C10K, 10 requests each | **225.7k** [216..227] | 224.6k [216..226] | 222.3k [216..227] | 207.5k [197..210] | 202.3k [194..205] |
| keep-alive, 1024 connections | **629k** [624..631] | 607k [603..610] | 604k [598..606] | 584k [576..588] | 584k [580..588] |
| keep-alive, 64 connections | 595k [594..599] | 580k [577..582] | 574k [571..576] | **607k** [598..609] | 607k [605..614] |
| 16 pipelined, 1024 connections | **9.18M** [9.10..9.24] | 8.96M [8.86..9.03] | 8.66M [8.57..8.73] | 8.63M [8.45..8.85] | 8.88M [8.72..8.96] |

C100K is a tie: of the 6 rounds each was ahead in 3. We spend 5.6 us of CPU for each connection there,
monoio 6.5, and 20.6 MiB against 448 (its program keeps 4 KiB for each connection). monoio leads by 2 %
with 64 connections. Two changes made the difference to "before":

- The last output of a closing socket goes with MSG_MORE, so the end of the stream is in its last
  segment rather than one more: the answering half of C100K went from 411 to 374 ms.
- The kernel runs deferred completions 20 at a time, 40 in one call; a busy ring asks for 20 more.

Tried and left out: looking for events before sleeping (no faster, and a whole core at 100,000 evenly
spaced requests a second), submitting 32, 128 or 2048 sends at once instead of 512 (slower), taking
all deferred completions (slower, 7 MiB more).

## Limits

- No `UDP_GRO`: a received record is always one datagram. macOS lets workers share a UDP port but
  does not spread the datagrams. `sendmsg_x`/`recvmsg_x` are not in Apple's public headers; without
  them the runtime sends and receives one at a time.

- The reactor exists twice: `runtime/clever_uring.c` for `--via-c` builds, and
  `lib/std/src/sys/cleverlibc/uring.clvr`, the same design in CleverLang, for the default build.
  A change of behaviour belongs in both.
- One thread waits on a ring poller; a second one gets `fsFail` and a message. The other differences
  from epoll are listed at the top of `runtime/clever_uring.c`.

## Checks

`tests/io/net_poller.sh` runs one program over the whole poller contract under epoll, kqueue and
io_uring (also with too few buffers), plain and under ASan, UBSan and TSan. By hand: 400 connections
with 60 descriptors, io_uring refused by injected EPERM, 300 slow readers of pipelined answers.
`tests/io/udp.sh` runs `tests/io/udpbatch.clvr`: the oracle on every host, then sockets over IPv4 and
IPv6. Round 2's final code, 8 at a time: 16,000 of 16,000 runs pass on Linux (both runtimes, epoll and
io_uring, ASan+UBSan, TSan) and the poller contract passes on Linux and macOS.
`tests/run.sh` (fast tier) on the final code of `69f41ce6`: 54 of 54 sections pass (targets interp, c,
wasm and js; the 25 sections of the full tier were not run). It took 2323 s against a budget of 300 s,
on a Mac that other lanes kept at a load of about 120.
