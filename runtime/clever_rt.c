/* Clever runtime: the CPU launch of `par for` and parallel `let` (SPEC-v1 §10.4, SPEC-v3
 * §10.4, §10.9). See clever_rt.h.
 *
 * A work-stealing pool. Threads: the host thread that makes the outermost call (the
 * *root*) and up to CLEVER_THREADS - 1 helpers shared with suspend tasks, started on
 * demand and parked on a condition variable while no root is running. Each of them owns a
 * Chase-Lev deque of tasks (Lê, Pop, Cohen and Zappa Nardelli, PPoPP 2013, with
 * sequentially consistent top/bottom so ThreadSanitizer sees every edge). A task is a range
 * [lo, hi) of one clv_par_for call; it lives in the stack frame of the call that forked it,
 * which does not return before the task is done, so forking allocates nothing.
 *
 * clv_par_for(count, ctx, fn) on a pool thread runs [0, count) by lazy binary splitting:
 * while more than one grain is left and its own deque holds fewer than CLEVER_SLACK tasks,
 * it pushes the upper half as a task and goes on with the lower half; otherwise it runs one
 * grain (fn(ctx, lo, lo + grain)) and checks again. So a fork costs a push and a pop when
 * nobody steals, and a call made while the deque already has slack (the common case deep
 * in a recursion: every other thread is busy) costs a deque-size check and plain calls:
 * the sequential fallback below the grain, decided at run time from the observed load
 * instead of a fixed depth. A thread whose task was stolen does not block: it steals and
 * runs other tasks until its own is done. Idle workers steal from random victims while a
 * root runs, and park a little after it ends.
 *
 * Grain: max(1, count / (threads * 8)) indices. A parallel `let` has count = n components,
 * so its grain is one component. Nested calls (a par for inside a range, a parallel `let`
 * inside a component, recursion) fork on the calling thread's deque like any other.
 *
 * Another host thread calling while a root is running runs its call sequentially. A trap
 * inside fn is __builtin_trap() and ends the process, on a worker as anywhere else.
 * Build flags: -DCLEVER_RT_SEQUENTIAL (no threads at all). -DCLEVER_RT_FORCE_PTHREAD is
 * accepted and changes nothing (the pool is the only implementation on every OS).
 * Environment: CLEVER_THREADS=N; CLEVER_SLACK=K, the tasks a deque keeps before its owner
 * stops forking (default 8). */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include "clever_rt.h"

#include <errno.h>
#include <fcntl.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/epoll.h>
#include <sys/eventfd.h>
#else
#include <sys/event.h>
#endif

/* ---- shared OS reactor (kqueue/epoll) & min-heap timer wheel for clv_tasks_run ---- */

#define CLV_KEY_TAG_SHIFT 60u
#define CLV_KEY_VAL_MASK  (((uint64_t)1 << 60) - 1u)
#define CLV_KEY_TASK      1u
#define CLV_KEY_SCOPE     2u
#define CLV_KEY_CHAN      3u
#define CLV_KEY_CHANSPACE 4u
#define CLV_KEY_IOREAD    5u
#define CLV_KEY_IOWRITE   6u
#define CLV_KEY_TIMER     7u
#define CLV_WAKE_IDENT    0xC1E7E0u

static uint64_t clv_mono_ns(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
  uint64_t ns = (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
  return ns & CLV_KEY_VAL_MASK;
}

typedef struct {
  uint64_t deadline;
  uint64_t id;
} clv_timer_t;

typedef struct {
  clv_timer_t *v;
  uint64_t len, cap;
} clv_timer_heap;

static void clv_timer_push(clv_timer_heap *h, uint64_t deadline, uint64_t id) {
  if (h->len == h->cap) {
    if (h->cap > (uint64_t)(SIZE_MAX / (2 * sizeof *h->v))) abort();
    uint64_t nc = h->cap ? 2 * h->cap : 64;
    clv_timer_t *nv = realloc(h->v, (size_t)nc * sizeof *nv);
    if (!nv) abort();
    h->v = nv;
    h->cap = nc;
  }
  uint64_t i = h->len++;
  while (i > 0) {
    uint64_t p = (i - 1) >> 1;
    if (h->v[p].deadline <= deadline) break;
    h->v[i] = h->v[p];
    i = p;
  }
  h->v[i].deadline = deadline;
  h->v[i].id = id;
}

static clv_timer_t clv_timer_pop(clv_timer_heap *h) {
  clv_timer_t top = h->v[0];
  clv_timer_t last = h->v[--h->len];
  uint64_t i = 0;
  for (;;) {
    uint64_t l = (i << 1) + 1;
    if (l >= h->len) break;
    uint64_t r = l + 1;
    uint64_t c = (r < h->len && h->v[r].deadline < h->v[l].deadline) ? r : l;
    if (last.deadline <= h->v[c].deadline) break;
    h->v[i] = h->v[c];
    i = c;
  }
  if (h->len > 0) h->v[i] = last;
  return top;
}

typedef struct {
  int fd;
  uint8_t mask; /* bit 0: readable/eof/err, bit 1: writable/eof/err */
} clv_io_ev;

static void clv_io_waiter_push(uint64_t **arr, uint64_t *len, uint64_t *cap, uint64_t id) {
  if (*len == *cap) {
    uint64_t nc = *cap ? 2 * (*cap) : 4;
    uint64_t *nv = realloc(*arr, (size_t)nc * sizeof(uint64_t));
    if (!nv) abort();
    *arr = nv;
    *cap = nc;
  }
  (*arr)[(*len)++] = id;
}

#ifdef CLEVER_RT_SEQUENTIAL
typedef struct {
  uint64_t *rv;
  uint64_t rlen, rcap;
  uint64_t *wv;
  uint64_t wlen, wcap;
  uint8_t armed; /* bit 0: read armed, bit 1: write armed */
} clv_io_slot;

static clv_io_slot *clv_io_slot_at(clv_io_slot **slots, uint64_t *cap, int fd) {
  if (fd < 0) return 0;
  uint64_t idx = (uint64_t)fd;
  if (idx >= *cap) {
    if (idx >= (uint64_t)(SIZE_MAX / sizeof(clv_io_slot))) abort();
    uint64_t nc = *cap ? *cap : 64;
    while (nc <= idx) {
      if (nc > (uint64_t)(SIZE_MAX / (2 * sizeof(clv_io_slot)))) { nc = idx + 1; break; }
      nc *= 2;
    }
    clv_io_slot *ns = realloc(*slots, (size_t)nc * sizeof(clv_io_slot));
    if (!ns) abort();
    __builtin_memset(ns + *cap, 0, (size_t)(nc - *cap) * sizeof(clv_io_slot));
    *slots = ns;
    *cap = nc;
  }
  return &(*slots)[idx];
}

static void clv_io_slots_free(clv_io_slot *slots, uint64_t cap) {
  for (uint64_t i = 0; i < cap; i++) {
    free(slots[i].rv);
    free(slots[i].wv);
  }
  free(slots);
}
#endif

static int clv_reactor_open(int *rfd, int *wfd) {
  if (*rfd >= 0) return 1;
#ifdef __linux__
  int ep = epoll_create1(EPOLL_CLOEXEC);
  if (ep < 0) return 0;
  int efd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
  if (efd < 0) {
    close(ep);
    return 0;
  }
  struct epoll_event ev = {0};
  ev.events = EPOLLIN;
  ev.data.fd = efd;
  if (epoll_ctl(ep, EPOLL_CTL_ADD, efd, &ev) != 0) {
    close(efd);
    close(ep);
    return 0;
  }
  *rfd = ep;
  *wfd = efd;
  return 1;
#else
  int kq = kqueue();
  if (kq < 0) return 0;
  if (fcntl(kq, F_SETFD, FD_CLOEXEC) != 0) {
    close(kq);
    return 0;
  }
  struct kevent ch;
  EV_SET(&ch, CLV_WAKE_IDENT, EVFILT_USER, EV_ADD | EV_CLEAR, 0, 0, 0);
  if (kevent(kq, &ch, 1, 0, 0, 0) != 0) {
    close(kq);
    return 0;
  }
  *rfd = kq;
  *wfd = -1;
  return 1;
#endif
}

#ifndef CLEVER_RT_SEQUENTIAL
static void clv_reactor_wake(int rfd, int wfd) {
  if (rfd < 0) return;
#ifdef __linux__
  if (wfd >= 0) {
    uint64_t one = 1;
    ssize_t r = write(wfd, &one, sizeof one);
    (void)r;
  }
#else
  (void)wfd;
  struct kevent ch;
  EV_SET(&ch, CLV_WAKE_IDENT, EVFILT_USER, 0, NOTE_TRIGGER, 0, 0);
  (void)kevent(rfd, &ch, 1, 0, 0, 0);
#endif
}
#endif

#ifdef CLEVER_RT_SEQUENTIAL
static int clv_reactor_arm(int rfd, int fd, clv_io_slot *slot, int want_write) {
  if (rfd < 0 || fd < 0) return 0;
#ifdef __linux__
  uint8_t want = (uint8_t)(slot->armed | (want_write ? 2u : 1u));
  if (want == slot->armed) return 1;
  struct epoll_event ev = {0};
  ev.events = ((want & 1u) ? (EPOLLIN | EPOLLRDHUP) : 0u) |
              ((want & 2u) ? EPOLLOUT : 0u) | EPOLLONESHOT;
  ev.data.fd = fd;
  if (epoll_ctl(rfd, EPOLL_CTL_MOD, fd, &ev) != 0) {
    if (errno != ENOENT || epoll_ctl(rfd, EPOLL_CTL_ADD, fd, &ev) != 0) return 0;
  }
  slot->armed = want;
  return 1;
#else
  uint8_t bit = want_write ? 2u : 1u;
  if (slot->armed & bit) return 1;
  struct kevent ch;
  EV_SET(&ch, fd, want_write ? EVFILT_WRITE : EVFILT_READ, EV_ADD | EV_ENABLE | EV_ONESHOT, 0, 0, 0);
  if (kevent(rfd, &ch, 1, 0, 0, 0) != 0) return 0;
  slot->armed |= bit;
  return 1;
#endif
}
#endif

static int clv_reactor_wait(int rfd, int wfd, uint64_t deadline, clv_io_ev *out, int max_out, int nonblock) {
  if (rfd < 0 || max_out <= 0) return 0;
  if (max_out > 256) max_out = 256;
#ifdef __linux__
  struct epoll_event ev[256];
  int timeout = -1;
  if (nonblock) {
    timeout = 0;
  } else if (deadline != UINT64_MAX) {
    uint64_t now = clv_mono_ns();
    if (deadline <= now) {
      timeout = 0;
    } else {
      uint64_t rem_ns = deadline - now;
      uint64_t ms = (rem_ns + 999999u) / 1000000u;
      timeout = ms > (uint64_t)INT32_MAX ? INT32_MAX : (int)ms;
    }
  }
  int r;
  do r = epoll_wait(rfd, ev, max_out, timeout);
  while (r < 0 && errno == EINTR && !nonblock && deadline == UINT64_MAX);
  if (r <= 0) return 0;
  int n = 0;
  for (int i = 0; i < r; i++) {
    int fd = ev[i].data.fd;
    if (fd == wfd) {
      uint64_t tmp;
      ssize_t dr = read(wfd, &tmp, sizeof tmp);
      (void)dr;
      continue;
    }
    uint8_t m = 0;
    if (ev[i].events & (EPOLLIN | EPOLLRDHUP | EPOLLHUP | EPOLLERR)) m |= 1u;
    if (ev[i].events & (EPOLLOUT | EPOLLHUP | EPOLLERR)) m |= 2u;
    if (m) {
      out[n].fd = fd;
      out[n].mask = m;
      n++;
    }
  }
  return n;
#else
  (void)wfd;
  struct kevent ev[256];
  struct timespec ts, *tp = 0;
  if (nonblock) {
    ts.tv_sec = 0;
    ts.tv_nsec = 0;
    tp = &ts;
  } else if (deadline != UINT64_MAX) {
    uint64_t now = clv_mono_ns();
    if (deadline <= now) {
      ts.tv_sec = 0;
      ts.tv_nsec = 0;
    } else {
      uint64_t rem = deadline - now;
      ts.tv_sec = (time_t)(rem / 1000000000u);
      ts.tv_nsec = (long)(rem % 1000000000u);
    }
    tp = &ts;
  }
  int r;
  do r = kevent(rfd, 0, 0, ev, max_out, tp);
  while (r < 0 && errno == EINTR && !nonblock && deadline == UINT64_MAX);
  if (r <= 0) return 0;
  int n = 0;
  for (int i = 0; i < r; i++) {
    if (ev[i].filter == EVFILT_USER) continue;
    uint8_t m = 0;
    if (ev[i].filter == EVFILT_READ) m |= 1u;
    if (ev[i].filter == EVFILT_WRITE) m |= 2u;
    if (m) {
      out[n].fd = (int)ev[i].ident;
      out[n].mask = m;
      n++;
    }
  }
  return n;
#endif
}

#ifndef CLEVER_RT_SEQUENTIAL

#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <time.h>
#include <unistd.h>

typedef void (*clv_thunk)(void *ctx, uint64_t lo, uint64_t hi);

typedef struct clv_task {
  clv_thunk fn;
  void *ctx;
  uint64_t lo, hi, grain;
  _Atomic int done; /* set (release) by the thread that stole and ran it */
} clv_task;

#define CLV_DEQ 1024u /* a power of two; the slack keeps a deque far below it */

typedef struct {
  _Atomic int64_t top;
  char pad0[56];
  _Atomic int64_t bottom;
  char pad1[56];
  _Atomic(clv_task *) buf[CLV_DEQ];
  uint64_t rng; /* victim choice; touched by the owner only */
  char pad2[120];
} clv_worker;

static unsigned clv_threads = 1;
static int64_t clv_slack = 8;
static pthread_once_t clv_threads_once = PTHREAD_ONCE_INIT;

static void clv_read_threads(void) {
  long n = 0;
  const char *s = getenv("CLEVER_THREADS");
  if (s && *s) {
    char *end;
    long v = strtol(s, &end, 10);
    if (*end == 0 && v > 0) n = v;
  }
  if (n <= 0) n = sysconf(_SC_NPROCESSORS_ONLN);
  if (n <= 0) n = 1;
  if (n > 1024) n = 1024;
  clv_threads = (unsigned)n;
  const char *k = getenv("CLEVER_SLACK");
  if (k && *k) {
    char *end;
    long v = strtol(k, &end, 10);
    if (*end == 0 && v > 0 && v < (long)CLV_DEQ / 2) clv_slack = v;
  }
}

unsigned clv_rt_threads(void) {
  pthread_once(&clv_threads_once, clv_read_threads);
  return clv_threads;
}

static clv_worker *clv_pool = 0;  /* clv_threads deques; [0] is the root's */
static uint64_t clv_g8 = 8;       /* threads * 8: count / clv_g8 is the grain */
static pthread_once_t clv_pool_once = PTHREAD_ONCE_INIT;
static pthread_mutex_t clv_root = PTHREAD_MUTEX_INITIALIZER; /* one root at a time */
/* One past the last eligible worker, or zero between roots. */
static _Atomic unsigned clv_par_limit;
static unsigned clv_shared_start_par(unsigned want);

/* the pool thread this is, or 0 (a host thread outside a root call) */
static _Thread_local clv_worker *clv_self = 0;

static inline void clv_relax(void) {
#if defined(__aarch64__)
  __asm__ __volatile__("yield");
#elif defined(__x86_64__) || defined(__i386__)
  __asm__ __volatile__("pause");
#endif
}

/* ---- the deque: push and pop by the owner, steal by anyone ---- */

static inline int64_t clv_size(clv_worker *w) {
  int64_t b = atomic_load_explicit(&w->bottom, memory_order_relaxed);
  int64_t t = atomic_load_explicit(&w->top, memory_order_relaxed);
  return b - t;
}

static inline int clv_push(clv_worker *w, clv_task *x) {
  int64_t b = atomic_load_explicit(&w->bottom, memory_order_relaxed);
  int64_t t = atomic_load_explicit(&w->top, memory_order_acquire);
  if (b - t >= (int64_t)CLV_DEQ) return 0;
  atomic_store_explicit(&w->buf[b & (CLV_DEQ - 1)], x, memory_order_relaxed);
  atomic_store_explicit(&w->bottom, b + 1, memory_order_seq_cst);
  return 1;
}

static inline clv_task *clv_pop(clv_worker *w) {
  int64_t b = atomic_load_explicit(&w->bottom, memory_order_relaxed) - 1;
  atomic_store_explicit(&w->bottom, b, memory_order_seq_cst);
  int64_t t = atomic_load_explicit(&w->top, memory_order_seq_cst);
  if (t > b) {
    atomic_store_explicit(&w->bottom, b + 1, memory_order_relaxed);
    return 0;
  }
  clv_task *x = atomic_load_explicit(&w->buf[b & (CLV_DEQ - 1)], memory_order_relaxed);
  if (t == b) {
    /* the last task: race the thieves for it */
    if (!atomic_compare_exchange_strong_explicit(&w->top, &t, t + 1, memory_order_seq_cst,
                                                 memory_order_relaxed))
      x = 0;
    atomic_store_explicit(&w->bottom, b + 1, memory_order_relaxed);
  }
  return x;
}

static inline clv_task *clv_steal(clv_worker *v) {
  int64_t t = atomic_load_explicit(&v->top, memory_order_seq_cst);
  int64_t b = atomic_load_explicit(&v->bottom, memory_order_seq_cst);
  if (t >= b) return 0;
  clv_task *x = atomic_load_explicit(&v->buf[t & (CLV_DEQ - 1)], memory_order_relaxed);
  if (!atomic_compare_exchange_strong_explicit(&v->top, &t, t + 1, memory_order_seq_cst,
                                               memory_order_relaxed))
    return 0;
  return x;
}

static inline uint64_t clv_next(clv_worker *w) {
  uint64_t x = w->rng; /* xorshift64 */
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  w->rng = x;
  return x;
}

/* one round over the other deques, from a random one */
static clv_task *clv_steal_any(clv_worker *w) {
  unsigned n = atomic_load_explicit(&clv_par_limit, memory_order_acquire);
  if (n <= 1) return 0;
  unsigned start = (unsigned)(clv_next(w) % n);
  for (unsigned k = 0; k < n; k++) {
    clv_worker *v = &clv_pool[(start + k) % n];
    if (v == w) continue;
    clv_task *x = clv_steal(v);
    if (x) return x;
  }
  return 0;
}

/* ---- running ranges ---- */

static void clv_join(clv_worker *w, clv_task *x);

/* run [lo, hi) of fn on worker w, forking upper halves while the deque has room */
static void clv_range(clv_worker *w, clv_thunk fn, void *ctx, uint64_t lo, uint64_t hi,
                      uint64_t grain) {
  while (hi - lo > grain) {
    if (clv_size(w) < clv_slack) {
      clv_task x;
      x.fn = fn;
      x.ctx = ctx;
      x.lo = lo + (hi - lo) / 2;
      x.hi = hi;
      x.grain = grain;
      atomic_init(&x.done, 0);
      if (clv_push(w, &x)) {
        clv_range(w, fn, ctx, lo, x.lo, grain);
        clv_join(w, &x);
        return;
      }
    }
    fn(ctx, lo, lo + grain);
    lo += grain;
  }
  if (lo < hi) fn(ctx, lo, hi);
}

static void clv_run_stolen(clv_worker *w, clv_task *x) {
  clv_range(w, x->fn, x->ctx, x->lo, x->hi, x->grain);
  atomic_store_explicit(&x->done, 1, memory_order_release);
}

/* x is the task w pushed last: take it back and run it here, or, if a thief has it, run
 * other tasks until it is done (the frame holding x must not return before). Every task
 * pushed after x was joined already, so the pop finds x unless x was stolen; a steal takes
 * the oldest task, so then the deque is empty. */
static void clv_join(clv_worker *w, clv_task *x) {
  clv_task *y = clv_pop(w);
  if (y == x) {
    clv_range(w, x->fn, x->ctx, x->lo, x->hi, x->grain);
    return;
  }
  unsigned spins = 0;
  while (!atomic_load_explicit(&x->done, memory_order_acquire)) {
    clv_task *z = clv_steal_any(w);
    if (z) {
      clv_run_stolen(w, z);
      spins = 0;
    } else if (++spins < 64) {
      clv_relax();
    } else {
      sched_yield();
    }
  }
}

static void clv_par_steal_run(unsigned wid) {
  clv_worker *w = &clv_pool[wid];
  clv_self = w;
  unsigned idle = 0;
  for (;;) {
    if (idle >= 64 && wid >= atomic_load_explicit(&clv_par_limit, memory_order_acquire)) break;
    clv_task *x = clv_steal_any(w);
    if (x) {
      clv_run_stolen(w, x);
      idle = 0;
    } else if (++idle % 64 != 0) {
      clv_relax();
    } else {
      sched_yield();
    }
  }
  clv_self = 0;
}

static void clv_init_par_deques(void) {
  unsigned t = clv_rt_threads();
  clv_g8 = (uint64_t)t * 8u;
  void *mem = 0;
  if (posix_memalign(&mem, 128, sizeof(clv_worker) * t) != 0) return;
  clv_pool = (clv_worker *)mem;
  for (unsigned k = 0; k < t; k++) {
    atomic_init(&clv_pool[k].top, 0);
    atomic_init(&clv_pool[k].bottom, 0);
    for (unsigned j = 0; j < CLV_DEQ; j++) atomic_init(&clv_pool[k].buf[j], 0);
    clv_pool[k].rng = 0x9E3779B97F4A7C15ull * (k + 1);
  }
}

void clv_par_for(uint64_t count, void *ctx, void (*fn)(void *ctx, uint64_t lo, uint64_t hi)) {
  if (count <= 1) {
    fn(ctx, 0, count);
    return;
  }
  clv_worker *w = clv_self;
  if (w) {
    /* a nested call on a pool thread (the pool is up, so clv_g8 is set) */
    clv_range(w, fn, ctx, 0, count, count < clv_g8 ? 1 : count / clv_g8);
    return;
  }
  unsigned t = clv_rt_threads();
  uint64_t grain = count / ((uint64_t)t * 8u);
  if (grain == 0) grain = 1;
  if (t <= 1) {
    fn(ctx, 0, count);
    return;
  }
  pthread_once(&clv_pool_once, clv_init_par_deques);
  if (!clv_pool || pthread_mutex_trylock(&clv_root) != 0) {
    fn(ctx, 0, count);
    return;
  }
  unsigned want = count < (uint64_t)t ? (unsigned)count : t;
  if (clv_shared_start_par(want) <= 1) {
    pthread_mutex_unlock(&clv_root);
    fn(ctx, 0, count);
    return;
  }
  w = &clv_pool[0];
  clv_self = w;
  clv_range(w, fn, ctx, 0, count, grain);
  atomic_store_explicit(&clv_par_limit, 0, memory_order_release);
  clv_self = 0;
  pthread_mutex_unlock(&clv_root);
}

/* ------------------------------------------------------------------------------------
 * Suspend tasks on several threads (SPEC-v3 §10.9 C5): work-stealing runtime.
 *
 * Each worker owns a lock-free Chase-Lev deque (CLV_TDEQ slots) + a 1-slot atomic LIFO
 * fast path with delayed stealing, backed by a global injection queue, O(1) per-key FIFO
 * waitlists, a lock-free doubling-bucket task metadata table, a dedicated timer-heap lock,
 * and per-fd edge-triggered (kqueue EV_CLEAR / epoll EPOLLET) I/O slots with batched
 * delivery and adaptive parking.
 *
 * The scheduler state `s` is the block of Flow/Executor.lean: the task table at s+24 (n
 * entries at s+8), an entry {frame, fn, scope, status} of 32 bytes, status 0 runnable,
 * 1 blocked, 2 done, 3 done and freed, 4 a channel. Generated code brackets shared-state
 * accesses with clv_tasks_lock / clv_tasks_unlock. Under CLEVER_THREADS=1 (`!t->multi`),
 * lock/unlock and queue operations skip atomics entirely. */

#ifndef CLV_IDLE_SPIN
#define CLV_IDLE_SPIN 4
#endif

#define CLV_NO_TASK UINT64_MAX
#define CLV_TDEQ 1024u
#define CLV_META_BUCKETS 32u
#define CLV_IO_BUCKETS 20u

#if defined(__APPLE__)
#include <os/lock.h>
typedef os_unfair_lock clv_lock_t;
#define CLV_LOCK_INIT OS_UNFAIR_LOCK_INIT
static inline void clv_lock_init(clv_lock_t *m) { *m = OS_UNFAIR_LOCK_INIT; }
static inline void clv_lock_destroy(clv_lock_t *m) { (void)m; }
static inline void clv_lock(clv_lock_t *m) { os_unfair_lock_lock(m); }
static inline void clv_unlock(clv_lock_t *m) { os_unfair_lock_unlock(m); }
#else
typedef pthread_mutex_t clv_lock_t;
#define CLV_LOCK_INIT PTHREAD_MUTEX_INITIALIZER
static inline void clv_lock_init(clv_lock_t *m) { if (pthread_mutex_init(m, 0)) abort(); }
static inline void clv_lock_destroy(clv_lock_t *m) { if (pthread_mutex_destroy(m)) abort(); }
static inline void clv_lock(clv_lock_t *m) { pthread_mutex_lock(m); }
static inline void clv_unlock(clv_lock_t *m) { pthread_mutex_unlock(m); }
#endif

static _Alignas(128) clv_lock_t clv_tasks_mu = CLV_LOCK_INIT;

typedef uint64_t (*clv_dispatch_fn)(uint64_t fn, uint8_t *frame, uint8_t *s);

typedef struct {
  uint64_t *v;
  uint64_t head, len, cap;
} clv_ids;

static void clv_ids_push(clv_ids *q, uint64_t id) {
  if (q->len == q->cap) {
    if (q->cap > (uint64_t)(SIZE_MAX / (2 * sizeof *q->v))) abort();
    uint64_t c = q->cap ? 2 * q->cap : 256;
    uint64_t *v = malloc((size_t)c * sizeof *v);
    if (!v) abort();
    for (uint64_t k = 0; k < q->len; k++) v[k] = q->v[(q->head + k) % (q->cap ? q->cap : 1)];
    free(q->v);
    q->v = v;
    q->head = 0;
    q->cap = c;
  }
  q->v[(q->head + q->len) % q->cap] = id;
  q->len++;
}

static uint64_t clv_ids_pop(clv_ids *q) {
  uint64_t id = q->v[q->head];
  q->head = (q->head + 1) % q->cap;
  q->len--;
  return id;
}

typedef struct {
  uint64_t sigseq;
  uint64_t head; /* CLV_NO_TASK when empty */
  uint64_t tail;
} clv_sig_slot;

/* Open-addressing map from non-zero wait keys to {sigseq, FIFO waitlist head/tail}. */
typedef struct {
  uint64_t *k;
  clv_sig_slot *v;
  uint64_t cap, len;
} clv_sigmap;

static uint64_t *clv_sigmap_probe(clv_sigmap *m, uint64_t key) {
  uint64_t h = key * 0x9E3779B97F4A7C15u;
  for (uint64_t i = h >> 40;; i++) {
    uint64_t *k = &m->k[i & (m->cap - 1)];
    if (*k == key || *k == 0) return k;
  }
}

static uint64_t clv_sigmap_get_seq(clv_sigmap *m, uint64_t key) {
  if (!m->cap) return 0;
  uint64_t *k = clv_sigmap_probe(m, key);
  return *k == key ? m->v[k - m->k].sigseq : 0;
}

static clv_sig_slot *clv_sigmap_at(clv_sigmap *m, uint64_t key) {
  if (m->len >= UINT64_MAX / 2) abort();
  if (2 * (m->len + 1) > m->cap) {
    if (m->cap > (uint64_t)(SIZE_MAX / (2 * sizeof(clv_sig_slot)))) abort();
    clv_sigmap o = *m;
    m->cap = o.cap ? 2 * o.cap : 256;
    m->k = calloc((size_t)m->cap, sizeof(uint64_t));
    m->v = malloc((size_t)m->cap * sizeof(clv_sig_slot));
    if (!m->k || !m->v) abort();
    m->len = 0;
    for (uint64_t i = 0; i < o.cap; i++) {
      if (o.k[i]) {
        uint64_t *k = clv_sigmap_probe(m, o.k[i]);
        *k = o.k[i];
        m->v[k - m->k] = o.v[i];
        m->len++;
      }
    }
    free(o.k);
    free(o.v);
  }
  uint64_t *k = clv_sigmap_probe(m, key);
  uint64_t idx = (uint64_t)(k - m->k);
  if (*k == 0) {
    *k = key;
    m->v[idx].sigseq = 0;
    m->v[idx].head = CLV_NO_TASK;
    m->v[idx].tail = CLV_NO_TASK;
    m->len++;
  }
  return &m->v[idx];
}

#define CLV_HAS_WAITER_BIT ((uint64_t)1u << 63)
#define CLV_SIG_SEQ_MASK   (~CLV_HAS_WAITER_BIT)

typedef struct {
  uint64_t *v;
  uint64_t cap;
} clv_dense;

static uint64_t *clv_dense_at(clv_dense *d, uint64_t i) {
  if (i >= d->cap) {
    if (i >= (uint64_t)(SIZE_MAX / sizeof(uint64_t))) abort();
    uint64_t c = d->cap ? d->cap : 256;
    while (c <= i) {
      if (c > (uint64_t)(SIZE_MAX / (2 * sizeof(uint64_t)))) { c = i + 1; break; }
      c *= 2;
    }
    uint64_t *v = realloc(d->v, (size_t)c * sizeof(uint64_t));
    if (!v) abort();
    __builtin_memset(v + d->cap, 0, (size_t)(c - d->cap) * sizeof(uint64_t));
    d->v = v;
    d->cap = c;
  }
  return &d->v[i];
}

/* Immutable per-task metadata populated once in absorb, read lock-free by workers. */
typedef struct {
  uint8_t *frame;
  uint64_t fn;
  uint64_t scope;
} clv_tmeta_t;

/* Per-fd edge-triggered I/O slot with inline 1-waiter fast path and per-slot OS lock. */
typedef struct {
  clv_lock_t mu;
  uint8_t armed; /* bit 0: read registered, bit 1: write registered */
  uint8_t ready; /* bit 0: latched read edge, bit 1: latched write edge */
  uint64_t rwaiter;
  uint64_t wwaiter;
  uint64_t *rv;
  uint64_t rlen, rcap;
  uint64_t *wv;
  uint64_t wlen, wcap;
} clv_io_slot_mt;

/* Per-worker work-stealing deque + 1-slot LIFO fast path (128-byte cache-line padded). */
typedef struct {
  _Atomic int64_t top;
  char pad0[120];
  _Atomic int64_t bottom;
  char pad1[120];
  _Atomic uint64_t lifo;
  _Atomic uint64_t lifo_seq;
  uint64_t rng;
  uint64_t tick;
  unsigned id;
  unsigned lifo_streak;
  int pending_wake;
  char pad2[84];
  _Atomic uint64_t buf[CLV_TDEQ];
  char pad3[128];
} clv_tworker;

typedef struct clv_tasks_s {
  uint8_t *s;
  clv_dispatch_fn dispatch;
  clv_tworker *workers;
  _Atomic unsigned nworkers;
  int multi;
  unsigned requested; /* under the task lock, excludes channel entries */

  /* Lock-free doubling-bucket task metadata table (written under clv_tasks_mu). */
  _Atomic(clv_tmeta_t *) meta[CLV_META_BUCKETS];

  /* Protected by clv_tasks_mu: */
  clv_sigmap sigs;
  clv_dense tsig, ssig; /* bit 63: waiter present in sigs; bits 0..62: sigseq */
  clv_dense live;
  clv_dense wnext;
  uint64_t any_head, any_tail, nany;
  uint64_t known, sigseq;
  int stop;

  char pad_gq[64];
  /* Global injection queue (protected by gq_mu): */
  clv_lock_t gq_mu;
  _Atomic uint64_t gq_len;
  clv_ids gq;

  char pad_tm[64];
  /* Timer wheel (protected by timer_mu): */
  clv_lock_t timer_mu;
  _Atomic uint64_t next_deadline;
  clv_timer_heap timers;

  char pad_io[64];
  /* Lock-free doubling-bucket I/O slots + lazy reactor fd init (io_alloc_mu): */
  clv_lock_t io_alloc_mu;
  _Atomic int reactor_fd;
  int wake_fd;
  _Atomic int reactor_polling;
  _Atomic uint64_t reactor_deadline;
  _Atomic(clv_io_slot_mt *) io_buckets[CLV_IO_BUCKETS];

  char pad_act[128];
  /* Hot coordination counters on separate 128-byte cache lines (Apple Silicon). */
  _Atomic uint64_t active;   /* queued + polling tasks */
  char pad_nio[120];
  _Atomic uint64_t nio;      /* tasks blocked on I/O */
  _Atomic uint64_t ntimers;  /* tasks blocked on timers */
  _Atomic int astop;
  char pad_ep[108];
  _Atomic uint64_t epoch;    /* incremented on progress (for key == 0 fallback) */
  _Atomic uint64_t anany;    /* atomic mirror of nany */

  char pad_park[112];
  /* Adaptive parking (separate cache line: read-only when sleepers == 0): */
  _Atomic unsigned sleepers;
  pthread_mutex_t pm;
  pthread_cond_t pc;
} clv_tasks_t;

static void clv_tq_scale_helpers(clv_tasks_t *t, unsigned want);

static __thread clv_tasks_t *clv_tcur;
static __thread clv_tworker *clv_wcur;
static __thread uint64_t clv_twait, clv_twait_seq;

static inline uint64_t clv_ld(const uint8_t *p) { uint64_t v; __builtin_memcpy(&v, p, 8); return v; }
static inline void clv_st(uint8_t *p, uint64_t v) { __builtin_memcpy(p, &v, 8); }
static inline uint8_t *clv_tbl(const uint8_t *s) { return (uint8_t *)(uintptr_t)clv_ld(s + 24); }

static inline uint64_t clv_tw_next(clv_tworker *w) {
  uint64_t x = w->rng;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  w->rng = x;
  return x;
}

/* ---- doubling-bucket helpers for task metadata & I/O slots ---- */

static inline unsigned clv_meta_loc(uint64_t id, uint64_t *off) {
  if (id < 1024u) { *off = id; return 0; }
  unsigned msb = 63u - (unsigned)__builtin_clzll(id);
  *off = id - ((uint64_t)1u << msb);
  return msb - 9u;
}

static clv_tmeta_t *clv_tmeta_alloc(clv_tasks_t *t, uint64_t id) {
  uint64_t off;
  unsigned b = clv_meta_loc(id, &off);
  if (b >= CLV_META_BUCKETS) abort();
  clv_tmeta_t *arr = atomic_load_explicit(&t->meta[b], memory_order_relaxed);
  if (!arr) {
    size_t sz = b == 0 ? 1024u : ((size_t)1024u << (b - 1u));
    arr = malloc(sz * sizeof *arr);
    if (!arr) abort();
    atomic_store_explicit(&t->meta[b], arr, memory_order_release);
  }
  return &arr[off];
}

static inline clv_tmeta_t *clv_tmeta_get(clv_tasks_t *t, uint64_t id) {
  uint64_t off;
  unsigned b = clv_meta_loc(id, &off);
  clv_tmeta_t *arr = atomic_load_explicit(&t->meta[b], memory_order_acquire);
  return &arr[off];
}

static inline unsigned clv_io_loc(uint64_t idx, uint64_t *off) {
  if (idx < 64u) { *off = idx; return 0; }
  unsigned msb = 63u - (unsigned)__builtin_clzll(idx);
  *off = idx - ((uint64_t)1u << msb);
  return msb - 5u;
}

static inline clv_io_slot_mt *clv_io_slot_mt_find(clv_tasks_t *t, int fd) {
  if (fd < 0) return 0;
  uint64_t off;
  unsigned b = clv_io_loc((uint64_t)fd, &off);
  if (b >= CLV_IO_BUCKETS) return 0;
  clv_io_slot_mt *arr = atomic_load_explicit(&t->io_buckets[b], memory_order_acquire);
  return arr ? &arr[off] : 0;
}

static clv_io_slot_mt *clv_io_slot_mt_at(clv_tasks_t *t, int fd) {
  if (fd < 0) return 0;
  uint64_t off;
  unsigned b = clv_io_loc((uint64_t)fd, &off);
  if (b >= CLV_IO_BUCKETS) abort();
  clv_io_slot_mt *arr = atomic_load_explicit(&t->io_buckets[b], memory_order_acquire);
  if (!arr) {
    clv_lock(&t->io_alloc_mu);
    arr = atomic_load_explicit(&t->io_buckets[b], memory_order_relaxed);
    if (!arr) {
      size_t sz = b == 0 ? 64u : ((size_t)64u << (b - 1u));
      arr = calloc(sz, sizeof *arr);
      if (!arr) abort();
      for (size_t k = 0; k < sz; k++) {
        clv_lock_init(&arr[k].mu);
        arr[k].rwaiter = CLV_NO_TASK;
        arr[k].wwaiter = CLV_NO_TASK;
      }
      atomic_store_explicit(&t->io_buckets[b], arr, memory_order_release);
    }
    clv_unlock(&t->io_alloc_mu);
  }
  return &arr[off];
}

static int clv_tasks_ensure_reactor(clv_tasks_t *t) {
  int rfd = atomic_load_explicit(&t->reactor_fd, memory_order_acquire);
  if (rfd >= 0) return rfd;
  clv_lock(&t->io_alloc_mu);
  rfd = atomic_load_explicit(&t->reactor_fd, memory_order_relaxed);
  if (rfd < 0) {
    int nr = -1, nw = -1;
    if (clv_reactor_open(&nr, &nw)) {
      t->wake_fd = nw;
      atomic_store_explicit(&t->reactor_fd, nr, memory_order_release);
      rfd = nr;
    }
  }
  clv_unlock(&t->io_alloc_mu);
  return rfd;
}

static int clv_reactor_arm_et(int rfd, int fd, clv_io_slot_mt *slot, int want_write) {
  if (rfd < 0 || fd < 0) return 0;
#ifdef __linux__
  uint8_t want = (uint8_t)(slot->armed | (want_write ? 2u : 1u));
  if (want == slot->armed) return 1;
  struct epoll_event ev = {0};
  ev.events = ((want & 1u) ? (EPOLLIN | EPOLLRDHUP) : 0u) |
              ((want & 2u) ? EPOLLOUT : 0u) | EPOLLET;
  ev.data.fd = fd;
  if (epoll_ctl(rfd, EPOLL_CTL_MOD, fd, &ev) != 0) {
    if (errno != ENOENT || epoll_ctl(rfd, EPOLL_CTL_ADD, fd, &ev) != 0) return 0;
  }
  slot->armed = want;
  return 1;
#else
  uint8_t bit = want_write ? 2u : 1u;
  if (slot->armed & bit) return 1;
  struct kevent ch;
  EV_SET(&ch, fd, want_write ? EVFILT_WRITE : EVFILT_READ,
         EV_ADD | EV_ENABLE | EV_CLEAR, 0, 0, 0);
  if (kevent(rfd, &ch, 1, 0, 0, 0) != 0) return 0;
  slot->armed |= bit;
  return 1;
#endif
}

/* ---- per-worker Chase-Lev deque + global injection queue ---- */

static inline int clv_tdeq_push_raw(clv_tworker *w, uint64_t id) {
  int64_t b = atomic_load_explicit(&w->bottom, memory_order_relaxed);
  int64_t top = atomic_load_explicit(&w->top, memory_order_acquire);
  if (b - top >= (int64_t)CLV_TDEQ) return 0;
  atomic_store_explicit(&w->buf[b & (CLV_TDEQ - 1)], id, memory_order_relaxed);
  atomic_store_explicit(&w->bottom, b + 1, memory_order_seq_cst);
  return 1;
}

static inline uint64_t clv_tdeq_pop(clv_tworker *w) {
  int64_t b = atomic_load_explicit(&w->bottom, memory_order_relaxed) - 1;
  atomic_store_explicit(&w->bottom, b, memory_order_seq_cst);
  int64_t top = atomic_load_explicit(&w->top, memory_order_seq_cst);
  if (top > b) {
    atomic_store_explicit(&w->bottom, b + 1, memory_order_relaxed);
    return CLV_NO_TASK;
  }
  uint64_t x = atomic_load_explicit(&w->buf[b & (CLV_TDEQ - 1)], memory_order_relaxed);
  if (top == b) {
    if (!atomic_compare_exchange_strong_explicit(&w->top, &top, top + 1,
                                                 memory_order_seq_cst, memory_order_relaxed))
      x = CLV_NO_TASK;
    atomic_store_explicit(&w->bottom, b + 1, memory_order_relaxed);
  }
  return x;
}

static inline uint64_t clv_tdeq_steal(clv_tworker *v) {
  int64_t top = atomic_load_explicit(&v->top, memory_order_seq_cst);
  int64_t b = atomic_load_explicit(&v->bottom, memory_order_seq_cst);
  if (top >= b) return CLV_NO_TASK;
  uint64_t x = atomic_load_explicit(&v->buf[top & (CLV_TDEQ - 1)], memory_order_relaxed);
  if (!atomic_compare_exchange_strong_explicit(&v->top, &top, top + 1,
                                               memory_order_seq_cst, memory_order_relaxed))
    return CLV_NO_TASK;
  return x;
}

static inline int clv_tdeq_nonempty(clv_tworker *v) {
  int64_t top = atomic_load_explicit(&v->top, memory_order_seq_cst);
  int64_t b = atomic_load_explicit(&v->bottom, memory_order_seq_cst);
  return b > top;
}

static void clv_gq_push_batch(clv_tasks_t *t, const uint64_t *ids, unsigned n) {
  if (t->multi) clv_lock(&t->gq_mu);
  for (unsigned i = 0; i < n; i++) clv_ids_push(&t->gq, ids[i]);
  if (t->multi) {
    atomic_store_explicit(&t->gq_len, t->gq.len, memory_order_seq_cst);
    clv_unlock(&t->gq_mu);
  }
}

static uint64_t clv_gq_pop_batch(clv_tasks_t *t, clv_tworker *w) {
  if (t->multi) {
    if (atomic_load_explicit(&t->gq_len, memory_order_acquire) == 0) return CLV_NO_TASK;
    clv_lock(&t->gq_mu);
  }
  if (t->gq.len == 0) {
    if (t->multi) clv_unlock(&t->gq_mu);
    return CLV_NO_TASK;
  }
  uint64_t first = clv_ids_pop(&t->gq);
  uint64_t take = t->gq.len / 2;
  if (take > 32u) take = 32u;
  uint64_t batch[32];
  unsigned nb = 0;
  while (nb < take && t->gq.len > 0) batch[nb++] = clv_ids_pop(&t->gq);
  if (t->multi) {
    atomic_store_explicit(&t->gq_len, t->gq.len, memory_order_seq_cst);
    clv_unlock(&t->gq_mu);
  }
  for (unsigned i = 0; i < nb; i++) {
    if (!clv_tdeq_push_raw(w, batch[i])) {
      clv_gq_push_batch(t, &batch[i], nb - i);
      break;
    }
  }
  return first;
}

static void clv_tworker_push_deq(clv_tasks_t *t, clv_tworker *w, uint64_t id) {
  if (clv_tdeq_push_raw(w, id)) return;
  uint64_t spill[CLV_TDEQ / 2 + 1];
  unsigned n = 0;
  spill[n++] = id;
  for (unsigned i = 0; i < CLV_TDEQ / 2; i++) {
    uint64_t x = clv_tdeq_pop(w);
    if (x == CLV_NO_TASK) break;
    spill[n++] = x;
  }
  clv_gq_push_batch(t, spill, n);
}

static inline void clv_tworker_push_lifo(clv_tasks_t *t, clv_tworker *w, uint64_t id) {
  if (!t->multi) {
    uint64_t prev = atomic_load_explicit(&w->lifo, memory_order_relaxed);
    atomic_store_explicit(&w->lifo, id, memory_order_relaxed);
    if (prev != CLV_NO_TASK) clv_tworker_push_deq(t, w, prev);
    return;
  }
  uint64_t prev = atomic_exchange_explicit(&w->lifo, id, memory_order_seq_cst);
  atomic_fetch_add_explicit(&w->lifo_seq, 1, memory_order_release);
  if (prev != CLV_NO_TASK) {
    clv_tworker_push_deq(t, w, prev);
    w->pending_wake++;
  }
}

static inline void clv_tworker_push_stealable(clv_tasks_t *t, clv_tworker *w, uint64_t id) {
  clv_tworker_push_deq(t, w, id);
  if (t->multi) w->pending_wake++;
}

static void clv_tasks_wake_n(clv_tasks_t *t, int n) {
  if (!t->multi || n <= 0) return;
  unsigned sl = atomic_load_explicit(&t->sleepers, memory_order_seq_cst);
  if (sl == 0) return;
  pthread_mutex_lock(&t->pm);
  if ((unsigned)n >= sl) pthread_cond_broadcast(&t->pc);
  else {
    for (int i = 0; i < n; i++) pthread_cond_signal(&t->pc);
  }
  pthread_mutex_unlock(&t->pm);
}

static void clv_tasks_wake_all_parked(clv_tasks_t *t) {
  if (!t->multi) return;
  if (!atomic_load_explicit(&t->sleepers, memory_order_seq_cst)) return;
  pthread_mutex_lock(&t->pm);
  pthread_cond_broadcast(&t->pc);
  pthread_mutex_unlock(&t->pm);
}

/* ---- absorb newly spawned tasks (under clv_tasks_mu) ---- */

/* Return the new worker target, if any. Start helpers after dropping the task lock. */
static unsigned clv_tasks_absorb(clv_tasks_t *t, clv_tworker *w) {
  uint64_t n = clv_ld(t->s + 8);
  if (t->known == n) return 0;
  uint8_t *tbl = clv_tbl(t->s);
  uint64_t added = 0;
  uint64_t first_id = t->known;
  for (uint64_t i = first_id; i < n; i++) {
    if (clv_ld(tbl + 32 * i + 24) == 0) {
      clv_tmeta_t *m = clv_tmeta_alloc(t, i);
      m->frame = (uint8_t *)(uintptr_t)clv_ld(tbl + 32 * i);
      m->fn = clv_ld(tbl + 32 * i + 8);
      m->scope = clv_ld(tbl + 32 * i + 16);
      (*clv_dense_at(&t->live, m->scope))++;
      added++;
    }
  }
  t->known = n;
  if (!added) return 0;
  if (t->multi) atomic_fetch_add_explicit(&t->active, added, memory_order_seq_cst);
  for (uint64_t i = first_id; i < n; i++) {
    if (clv_ld(tbl + 32 * i + 24) == 0) clv_tworker_push_stealable(t, w, i);
  }
  if (!t->multi || t->requested >= clv_threads) return 0;
  unsigned room = clv_threads - t->requested;
  t->requested += added < room ? (unsigned)added : room;
  return t->requested > 1 ? t->requested : 0;
}

void clv_tasks_lock(void *s) {
  (void)s;
  clv_tasks_t *t = clv_tcur;
  if (t && !t->multi) return;
  clv_lock(&clv_tasks_mu);
}

void clv_tasks_unlock(void *s) {
  (void)s;
  clv_tasks_t *t = clv_tcur;
  if (t) {
    clv_tworker *w = clv_wcur;
    unsigned scale_to = 0;
    if (__builtin_expect(clv_ld(t->s + 8) != t->known, 0))
      scale_to = clv_tasks_absorb(t, w);
    if (!t->multi) return;
    int pw = w ? w->pending_wake : 0;
    if (pw) w->pending_wake = 0;
    clv_unlock(&clv_tasks_mu);
    if (__builtin_expect(scale_to != 0, 0)) clv_tq_scale_helpers(t, scale_to);
    if (__builtin_expect(pw > 0, 0)) clv_tasks_wake_n(t, pw);
    return;
  }
  clv_unlock(&clv_tasks_mu);
}

/* ---- O(1) per-key waitlists & signals (under clv_tasks_mu) ---- */

static uint64_t clv_sig_get(clv_tasks_t *t, uint64_t key) {
  uint64_t tag = key >> 60, i = key & CLV_KEY_VAL_MASK;
  if (tag == 1) return i < t->tsig.cap ? (t->tsig.v[i] & CLV_SIG_SEQ_MASK) : 0;
  if (tag == 2) return i < t->ssig.cap ? (t->ssig.v[i] & CLV_SIG_SEQ_MASK) : 0;
  return clv_sigmap_get_seq(&t->sigs, key);
}

static void clv_tasks_wake_any(clv_tasks_t *t, clv_tworker *w) {
  uint64_t cur = t->any_head;
  t->any_head = CLV_NO_TASK;
  t->any_tail = CLV_NO_TASK;
  t->nany = 0;
  atomic_store_explicit(&t->anany, 0, memory_order_release);
  int first = 1;
  while (cur != CLV_NO_TASK) {
    uint64_t nxt = t->wnext.v[cur];
    t->wnext.v[cur] = CLV_NO_TASK;
    if (t->multi) atomic_fetch_add_explicit(&t->active, 1, memory_order_seq_cst);
    if (first) { clv_tworker_push_lifo(t, w, cur); first = 0; }
    else clv_tworker_push_stealable(t, w, cur);
    cur = nxt;
  }
}

static void clv_tasks_block_on_key(clv_tasks_t *t, uint64_t id, uint64_t key) {
  *clv_dense_at(&t->wnext, id) = CLV_NO_TASK;
  if (key == 0) {
    if (t->any_head == CLV_NO_TASK) {
      t->any_head = t->any_tail = id;
    } else {
      t->wnext.v[t->any_tail] = id;
      t->any_tail = id;
    }
    t->nany++;
    atomic_store_explicit(&t->anany, t->nany, memory_order_release);
    return;
  }
  uint64_t tag = key >> 60, i = key & CLV_KEY_VAL_MASK;
  if (tag == 1) *clv_dense_at(&t->tsig, i) |= CLV_HAS_WAITER_BIT;
  else if (tag == 2) *clv_dense_at(&t->ssig, i) |= CLV_HAS_WAITER_BIT;
  clv_sig_slot *sl = clv_sigmap_at(&t->sigs, key);
  if (sl->head == CLV_NO_TASK) {
    sl->head = sl->tail = id;
  } else {
    t->wnext.v[sl->tail] = id;
    sl->tail = id;
  }
}

void clv_tasks_wait_key(uint64_t key) {
  clv_tasks_t *t = clv_tcur;
  if (!t) return;
  clv_twait = key;
  uint64_t tag = key >> CLV_KEY_TAG_SHIFT;
  if (tag < CLV_KEY_IOREAD) clv_twait_seq = clv_sig_get(t, key);
}

void clv_tasks_signal(uint64_t key) {
  clv_tasks_t *t = clv_tcur;
  if (!t) return;
  uint64_t tag = key >> CLV_KEY_TAG_SHIFT;
  uint64_t seq = (++t->sigseq) & CLV_SIG_SEQ_MASK;
  if (tag == 1 || tag == 2) {
    uint64_t i = key & CLV_KEY_VAL_MASK;
    uint64_t *slot = clv_dense_at(tag == 1 ? &t->tsig : &t->ssig, i);
    uint64_t prev = *slot;
    *slot = seq;
    if (__builtin_expect(!(prev & CLV_HAS_WAITER_BIT) && !t->nany, 1)) return;
    clv_tworker *w = clv_wcur;
    if (prev & CLV_HAS_WAITER_BIT) {
      clv_sig_slot *sl = clv_sigmap_at(&t->sigs, key);
      uint64_t cur = sl->head;
      sl->head = CLV_NO_TASK;
      sl->tail = CLV_NO_TASK;
      int first = 1;
      while (cur != CLV_NO_TASK) {
        uint64_t nxt = t->wnext.v[cur];
        t->wnext.v[cur] = CLV_NO_TASK;
        if (t->multi) atomic_fetch_add_explicit(&t->active, 1, memory_order_seq_cst);
        if (first) { clv_tworker_push_lifo(t, w, cur); first = 0; }
        else clv_tworker_push_stealable(t, w, cur);
        cur = nxt;
      }
    }
    if (t->nany) clv_tasks_wake_any(t, w);
    return;
  }
  clv_sig_slot *sl = clv_sigmap_at(&t->sigs, key);
  sl->sigseq = seq;
  if (__builtin_expect(sl->head == CLV_NO_TASK && !t->nany, 1)) return;
  clv_tworker *w = clv_wcur;
  if (tag == CLV_KEY_CHAN || tag == CLV_KEY_CHANSPACE) {
    if (sl->head != CLV_NO_TASK) {
      uint64_t wid = sl->head;
      uint64_t nxt = t->wnext.v[wid];
      t->wnext.v[wid] = CLV_NO_TASK;
      sl->head = nxt;
      if (nxt == CLV_NO_TASK) sl->tail = CLV_NO_TASK;
      if (t->multi) atomic_fetch_add_explicit(&t->active, 1, memory_order_seq_cst);
      clv_tworker_push_lifo(t, w, wid);
    }
  } else {
    uint64_t cur = sl->head;
    sl->head = CLV_NO_TASK;
    sl->tail = CLV_NO_TASK;
    int first = 1;
    while (cur != CLV_NO_TASK) {
      uint64_t nxt = t->wnext.v[cur];
      t->wnext.v[cur] = CLV_NO_TASK;
      if (t->multi) atomic_fetch_add_explicit(&t->active, 1, memory_order_seq_cst);
      if (first) { clv_tworker_push_lifo(t, w, cur); first = 0; }
      else clv_tworker_push_stealable(t, w, cur);
      cur = nxt;
    }
  }
  if (t->nany) clv_tasks_wake_any(t, w);
}

/* ---- timer wheel & edge-triggered per-fd I/O reactor (no clv_tasks_mu) ---- */

static uint64_t clv_tasks_fire_timers(clv_tasks_t *t, clv_tworker *w, uint64_t now) {
  if (atomic_load_explicit(&t->next_deadline, memory_order_acquire) > now) return 0;
  uint64_t total = 0;
  for (;;) {
    uint64_t fired[64];
    unsigned n = 0;
    if (t->multi) clv_lock(&t->timer_mu);
    while (n < 64u && t->timers.len > 0 && t->timers.v[0].deadline <= now) {
      fired[n++] = clv_timer_pop(&t->timers).id;
    }
    uint64_t next_dl = t->timers.len > 0 ? t->timers.v[0].deadline : UINT64_MAX;
    atomic_store_explicit(&t->next_deadline, next_dl, memory_order_release);
    if (t->multi) clv_unlock(&t->timer_mu);
    if (n == 0) break;
    if (t->multi) {
      atomic_fetch_add_explicit(&t->active, n, memory_order_seq_cst);
      atomic_fetch_sub_explicit(&t->ntimers, n, memory_order_seq_cst);
    }
    for (unsigned i = 0; i < n; i++) {
      if (total == 0 && i == 0) clv_tworker_push_lifo(t, w, fired[i]);
      else clv_tworker_push_stealable(t, w, fired[i]);
    }
    total += n;
    if (n < 64u) break;
  }
  if (t->multi && w->pending_wake > 0) {
    int pw = w->pending_wake;
    w->pending_wake = 0;
    clv_tasks_wake_n(t, pw);
  }
  return total;
}

static int clv_tasks_park_timer(clv_tasks_t *t, uint64_t id, uint64_t dl) {
  if (dl == 0 || dl <= clv_mono_ns()) return 0;
  if (t->multi) {
    atomic_fetch_add_explicit(&t->ntimers, 1, memory_order_seq_cst);
    clv_lock(&t->timer_mu);
  }
  clv_timer_push(&t->timers, dl, id);
  uint64_t head_dl = t->timers.v[0].deadline;
  atomic_store_explicit(&t->next_deadline, head_dl, memory_order_seq_cst);
  if (t->multi) {
    clv_unlock(&t->timer_mu);
    atomic_fetch_sub_explicit(&t->active, 1, memory_order_seq_cst);
    if (atomic_load_explicit(&t->reactor_polling, memory_order_seq_cst) &&
        dl < atomic_load_explicit(&t->reactor_deadline, memory_order_seq_cst)) {
      int rfd = atomic_load_explicit(&t->reactor_fd, memory_order_acquire);
      clv_reactor_wake(rfd, t->wake_fd);
    }
  }
  return 1;
}

static int clv_tasks_park_io(clv_tasks_t *t, int fd, uint64_t id, int want_write) {
  int rfd = clv_tasks_ensure_reactor(t);
  if (rfd < 0 || fd < 0) return 0;
  clv_io_slot_mt *slot = clv_io_slot_mt_at(t, fd);
  if (!slot) return 0;
  if (t->multi) atomic_fetch_add_explicit(&t->nio, 1, memory_order_seq_cst);
  else atomic_store_explicit(&t->nio, atomic_load_explicit(&t->nio, memory_order_relaxed) + 1, memory_order_relaxed);
  uint8_t bit = want_write ? 2u : 1u;
  if (t->multi) clv_lock(&slot->mu);
  if (slot->ready & bit) {
    slot->ready &= (uint8_t)~bit;
    if (t->multi) clv_unlock(&slot->mu);
    if (t->multi) atomic_fetch_sub_explicit(&t->nio, 1, memory_order_seq_cst);
    else atomic_store_explicit(&t->nio, atomic_load_explicit(&t->nio, memory_order_relaxed) - 1, memory_order_relaxed);
    return 0;
  }
  if (!(slot->armed & bit) && !clv_reactor_arm_et(rfd, fd, slot, want_write)) {
    if (t->multi) clv_unlock(&slot->mu);
    if (t->multi) atomic_fetch_sub_explicit(&t->nio, 1, memory_order_seq_cst);
    else atomic_store_explicit(&t->nio, atomic_load_explicit(&t->nio, memory_order_relaxed) - 1, memory_order_relaxed);
    return 0;
  }
  if (want_write) {
    if (slot->wwaiter == CLV_NO_TASK) slot->wwaiter = id;
    else clv_io_waiter_push(&slot->wv, &slot->wlen, &slot->wcap, id);
  } else {
    if (slot->rwaiter == CLV_NO_TASK) slot->rwaiter = id;
    else clv_io_waiter_push(&slot->rv, &slot->rlen, &slot->rcap, id);
  }
  if (t->multi) {
    clv_unlock(&slot->mu);
    atomic_fetch_sub_explicit(&t->active, 1, memory_order_seq_cst);
  }
  return 1;
}

static uint64_t clv_tasks_deliver_io(clv_tasks_t *t, clv_tworker *w, const clv_io_ev *evs, int nev, uint64_t *first_out) {
  if (nev <= 0) return 0;
  uint64_t woken[512];
  unsigned nw = 0;
  uint64_t total = 0;
  for (int i = 0; i < nev; i++) {
    clv_io_slot_mt *slot = clv_io_slot_mt_find(t, evs[i].fd);
    if (!slot) continue;
    uint8_t m = evs[i].mask;
    if (t->multi) clv_lock(&slot->mu);
    if (m & 1u) {
      if (slot->rwaiter == CLV_NO_TASK && slot->rlen == 0) {
        slot->ready |= 1u;
      } else {
        slot->ready &= (uint8_t)~1u;
        if (slot->rwaiter != CLV_NO_TASK) {
          if (nw < 512u) woken[nw++] = slot->rwaiter;
          else {
            if (t->multi) atomic_fetch_add_explicit(&t->active, 1, memory_order_seq_cst);
            if (t->multi) atomic_fetch_sub_explicit(&t->nio, 1, memory_order_seq_cst);
            else atomic_store_explicit(&t->nio, atomic_load_explicit(&t->nio, memory_order_relaxed) - 1, memory_order_relaxed);
            clv_tworker_push_stealable(t, w, slot->rwaiter);
            total++;
          }
          slot->rwaiter = CLV_NO_TASK;
        }
        for (uint64_t j = 0; j < slot->rlen; j++) {
          uint64_t id = slot->rv[j];
          if (nw < 512u) woken[nw++] = id;
          else {
            if (t->multi) atomic_fetch_add_explicit(&t->active, 1, memory_order_seq_cst);
            if (t->multi) atomic_fetch_sub_explicit(&t->nio, 1, memory_order_seq_cst);
            else atomic_store_explicit(&t->nio, atomic_load_explicit(&t->nio, memory_order_relaxed) - 1, memory_order_relaxed);
            clv_tworker_push_stealable(t, w, id);
            total++;
          }
        }
        slot->rlen = 0;
      }
    }
    if (m & 2u) {
      if (slot->wwaiter == CLV_NO_TASK && slot->wlen == 0) {
        slot->ready |= 2u;
      } else {
        slot->ready &= (uint8_t)~2u;
        if (slot->wwaiter != CLV_NO_TASK) {
          if (nw < 512u) woken[nw++] = slot->wwaiter;
          else {
            if (t->multi) atomic_fetch_add_explicit(&t->active, 1, memory_order_seq_cst);
            if (t->multi) atomic_fetch_sub_explicit(&t->nio, 1, memory_order_seq_cst);
            else atomic_store_explicit(&t->nio, atomic_load_explicit(&t->nio, memory_order_relaxed) - 1, memory_order_relaxed);
            clv_tworker_push_stealable(t, w, slot->wwaiter);
            total++;
          }
          slot->wwaiter = CLV_NO_TASK;
        }
        for (uint64_t j = 0; j < slot->wlen; j++) {
          uint64_t id = slot->wv[j];
          if (nw < 512u) woken[nw++] = id;
          else {
            if (t->multi) atomic_fetch_add_explicit(&t->active, 1, memory_order_seq_cst);
            if (t->multi) atomic_fetch_sub_explicit(&t->nio, 1, memory_order_seq_cst);
            else atomic_store_explicit(&t->nio, atomic_load_explicit(&t->nio, memory_order_relaxed) - 1, memory_order_relaxed);
            clv_tworker_push_stealable(t, w, id);
            total++;
          }
        }
        slot->wlen = 0;
      }
    }
    if (t->multi) clv_unlock(&slot->mu);
  }
  if (nw > 0) {
    if (t->multi) {
      atomic_fetch_add_explicit(&t->active, nw, memory_order_seq_cst);
      atomic_fetch_sub_explicit(&t->nio, nw, memory_order_seq_cst);
    } else {
      atomic_store_explicit(&t->nio, atomic_load_explicit(&t->nio, memory_order_relaxed) - nw, memory_order_relaxed);
    }
    for (unsigned i = 0; i < nw; i++) {
      if (first_out && *first_out == CLV_NO_TASK) {
        *first_out = woken[i];
      } else if (total == 0 && i == 0) {
        clv_tworker_push_lifo(t, w, woken[i]);
      } else {
        clv_tworker_push_stealable(t, w, woken[i]);
      }
    }
    total += nw;
  }
  if (t->multi && w->pending_wake > 0) {
    int pw = w->pending_wake;
    w->pending_wake = 0;
    clv_tasks_wake_n(t, pw);
  }
  return total;
}

void clv_tasks_fd_closed(int fd) {
  clv_tasks_t *t = clv_tcur;
  if (!t || fd < 0) return;
  clv_io_slot_mt *slot = clv_io_slot_mt_find(t, fd);
  if (!slot) return;
  uint64_t orphans[32];
  unsigned no = 0;
  if (t->multi) clv_lock(&slot->mu);
  slot->armed = 0;
  slot->ready = 0;
  if (slot->rwaiter != CLV_NO_TASK) {
    if (no < 32u) orphans[no++] = slot->rwaiter;
    slot->rwaiter = CLV_NO_TASK;
  }
  for (uint64_t j = 0; j < slot->rlen; j++) {
    if (no < 32u) orphans[no++] = slot->rv[j];
  }
  slot->rlen = 0;
  if (slot->wwaiter != CLV_NO_TASK) {
    if (no < 32u) orphans[no++] = slot->wwaiter;
    slot->wwaiter = CLV_NO_TASK;
  }
  for (uint64_t j = 0; j < slot->wlen; j++) {
    if (no < 32u) orphans[no++] = slot->wv[j];
  }
  slot->wlen = 0;
  if (t->multi) clv_unlock(&slot->mu);
  if (no > 0) {
    clv_tworker *w = clv_wcur;
    if (t->multi) {
      atomic_fetch_add_explicit(&t->active, no, memory_order_seq_cst);
      atomic_fetch_sub_explicit(&t->nio, no, memory_order_seq_cst);
    } else {
      atomic_store_explicit(&t->nio, atomic_load_explicit(&t->nio, memory_order_relaxed) - no, memory_order_relaxed);
    }
    for (unsigned i = 0; i < no; i++) clv_tworker_push_stealable(t, w, orphans[i]);
    if (t->multi && w->pending_wake > 0) {
      int pw = w->pending_wake;
      w->pending_wake = 0;
      clv_tasks_wake_n(t, pw);
    }
  }
}

/* ---- work stealing & adaptive parking ---- */

static uint64_t clv_steal_deq_any(clv_tasks_t *t, clv_tworker *w) {
  unsigned n = atomic_load_explicit(&t->nworkers, memory_order_acquire);
  if (n <= 1) return CLV_NO_TASK;
  unsigned start = (unsigned)(clv_tw_next(w) % n);
  for (unsigned k = 0; k < n; k++) {
    clv_tworker *v = &t->workers[(start + k) % n];
    if (v == w) continue;
    int64_t top = atomic_load_explicit(&v->top, memory_order_seq_cst);
    int64_t b = atomic_load_explicit(&v->bottom, memory_order_seq_cst);
    if (b <= top) continue;
    uint64_t first = clv_tdeq_steal(v);
    if (first == CLV_NO_TASK) continue;
    int64_t rem = b - top - 1;
    int64_t want = rem / 2;
    if (want > 15) want = 15;
    for (int64_t s = 0; s < want; s++) {
      uint64_t x = clv_tdeq_steal(v);
      if (x == CLV_NO_TASK) break;
      if (!clv_tdeq_push_raw(w, x)) {
        clv_gq_push_batch(t, &x, 1);
        break;
      }
    }
    return first;
  }
  return CLV_NO_TASK;
}

static uint64_t clv_pop_local(clv_tasks_t *t, clv_tworker *w) {
  /* Periodic global queue + reactor fairness tick (every 64 polls). */
  if ((++w->tick & 63u) == 0) {
    if (t->multi) {
      if (atomic_load_explicit(&t->ntimers, memory_order_relaxed) > 0)
        clv_tasks_fire_timers(t, w, clv_mono_ns());
      if (atomic_load_explicit(&t->nio, memory_order_relaxed) > 0 &&
          !atomic_load_explicit(&t->reactor_polling, memory_order_relaxed) &&
          !atomic_exchange_explicit(&t->reactor_polling, 1, memory_order_seq_cst)) {
        int rfd = atomic_load_explicit(&t->reactor_fd, memory_order_acquire);
        if (rfd >= 0) {
          clv_io_ev evs[256];
          int nev = clv_reactor_wait(rfd, t->wake_fd, UINT64_MAX, evs, 256, 1);
          clv_tasks_deliver_io(t, w, evs, nev, 0);
          atomic_store_explicit(&t->reactor_polling, 0, memory_order_seq_cst);
        } else {
          atomic_store_explicit(&t->reactor_polling, 0, memory_order_seq_cst);
        }
      }
    }
    uint64_t g = clv_gq_pop_batch(t, w);
    if (g != CLV_NO_TASK) {
      w->lifo_streak = 0;
      return g;
    }
  }

  /* 1-slot LIFO fast path (bounded streak for fairness). */
  if (w->lifo_streak < 31u) {
    if (!t->multi) {
      uint64_t x = atomic_load_explicit(&w->lifo, memory_order_relaxed);
      if (x != CLV_NO_TASK) {
        atomic_store_explicit(&w->lifo, CLV_NO_TASK, memory_order_relaxed);
        w->lifo_streak++;
        return x;
      }
    } else if (atomic_load_explicit(&w->lifo, memory_order_relaxed) != CLV_NO_TASK) {
      uint64_t x = atomic_exchange_explicit(&w->lifo, CLV_NO_TASK, memory_order_seq_cst);
      if (x != CLV_NO_TASK) {
        w->lifo_streak++;
        return x;
      }
    }
  } else {
    w->lifo_streak = 0;
  }

  uint64_t d = clv_tdeq_pop(w);
  if (d != CLV_NO_TASK) {
    w->lifo_streak = 0;
    return d;
  }

  /* If lifo_streak capped out and local deque was empty, still run LIFO. */
  if (!t->multi) {
    uint64_t x = atomic_load_explicit(&w->lifo, memory_order_relaxed);
    if (x != CLV_NO_TASK) {
      atomic_store_explicit(&w->lifo, CLV_NO_TASK, memory_order_relaxed);
      return x;
    }
  } else if (atomic_load_explicit(&w->lifo, memory_order_relaxed) != CLV_NO_TASK) {
    uint64_t x = atomic_exchange_explicit(&w->lifo, CLV_NO_TASK, memory_order_seq_cst);
    if (x != CLV_NO_TASK) return x;
  }

  uint64_t g = clv_gq_pop_batch(t, w);
  if (g != CLV_NO_TASK) return g;

  if (t->multi) return clv_steal_deq_any(t, w);
  return CLV_NO_TASK;
}

static struct timespec clv_realtime_plus_us(uint64_t us) {
  struct timespec ts;
  clock_gettime(CLOCK_REALTIME, &ts);
  uint64_t ns = (uint64_t)ts.tv_nsec + us * 1000u;
  ts.tv_sec += (time_t)(ns / 1000000000u);
  ts.tv_nsec = (long)(ns % 1000000000u);
  return ts;
}

static int clv_any_deq_nonempty(clv_tasks_t *t) {
  unsigned nw = atomic_load_explicit(&t->nworkers, memory_order_acquire);
  for (unsigned k = 0; k < nw; k++) {
    if (clv_tdeq_nonempty(&t->workers[k])) return 1;
  }
  return 0;
}

static uint64_t clv_tasks_try_reactor(clv_tasks_t *t, clv_tworker *w, int nonblock) {
  if (t->multi) {
    if (atomic_load_explicit(&t->reactor_polling, memory_order_relaxed)) return CLV_NO_TASK;
    if (atomic_exchange_explicit(&t->reactor_polling, 1, memory_order_seq_cst) != 0) return CLV_NO_TASK;
  }
  /* Re-check work/stop before blocking in kernel. */
  if (!nonblock && (atomic_load_explicit(&t->astop, memory_order_seq_cst) ||
      (t->multi && (atomic_load_explicit(&t->gq_len, memory_order_seq_cst) > 0 || clv_any_deq_nonempty(t))))) {
    if (t->multi) atomic_store_explicit(&t->reactor_polling, 0, memory_order_seq_cst);
    return CLV_NO_TASK;
  }
  uint64_t nio = atomic_load_explicit(&t->nio, memory_order_seq_cst);
  uint64_t ntm = atomic_load_explicit(&t->ntimers, memory_order_seq_cst);
  if (nio == 0 && ntm == 0) {
    if (t->multi) atomic_store_explicit(&t->reactor_polling, 0, memory_order_seq_cst);
    return CLV_NO_TASK;
  }
  if (nonblock && nio == 0) {
    if (t->multi) atomic_store_explicit(&t->reactor_polling, 0, memory_order_seq_cst);
    if (ntm > 0 && clv_tasks_fire_timers(t, w, clv_mono_ns()) > 0) return clv_pop_local(t, w);
    return CLV_NO_TASK;
  }
  int rfd = clv_tasks_ensure_reactor(t);
  if (rfd < 0) abort();
  uint64_t dl = UINT64_MAX;
  if (!nonblock) {
    dl = atomic_load_explicit(&t->next_deadline, memory_order_seq_cst);
    atomic_store_explicit(&t->reactor_deadline, dl, memory_order_seq_cst);
    uint64_t dl2 = atomic_load_explicit(&t->next_deadline, memory_order_seq_cst);
    if (dl2 < dl) {
      dl = dl2;
      atomic_store_explicit(&t->reactor_deadline, dl, memory_order_seq_cst);
    }
    if (atomic_load_explicit(&t->astop, memory_order_seq_cst)) {
      if (t->multi) atomic_store_explicit(&t->reactor_polling, 0, memory_order_seq_cst);
      return CLV_NO_TASK;
    }
  }
  clv_io_ev evs[256];
  int nev = clv_reactor_wait(rfd, t->wake_fd, dl, evs, 256, nonblock);
  uint64_t first = CLV_NO_TASK;
  clv_tasks_deliver_io(t, w, evs, nev, &first);
  if (atomic_load_explicit(&t->next_deadline, memory_order_acquire) != UINT64_MAX)
    clv_tasks_fire_timers(t, w, clv_mono_ns());
  if (t->multi) atomic_store_explicit(&t->reactor_polling, 0, memory_order_seq_cst);
  if (first != CLV_NO_TASK) return first;
  return clv_pop_local(t, w);
}

static uint64_t clv_tasks_find_or_wait(clv_tasks_t *t, clv_tworker *w) {
  if (!t->multi) {
    for (;;) {
      if (t->stop) return CLV_NO_TASK;
      if (t->timers.len > 0 && clv_tasks_fire_timers(t, w, clv_mono_ns()) > 0) {
        uint64_t id = clv_pop_local(t, w);
        if (id != CLV_NO_TASK) return id;
      }
      uint64_t nio = atomic_load_explicit(&t->nio, memory_order_relaxed);
      if (nio == 0 && t->timers.len == 0) {
        clv_tasks_absorb(t, w);
        if (clv_ld(clv_tbl(t->s) + 24) >= 2) { t->stop = 1; return CLV_NO_TASK; }
        uint64_t id = clv_pop_local(t, w);
        if (id != CLV_NO_TASK) return id;
        __builtin_trap(); /* true deadlock */
      }
      uint64_t id = clv_tasks_try_reactor(t, w, 0);
      if (id != CLV_NO_TASK) return id;
    }
  }

  /* Multi-core search -> immediate non-blocking reactor poll -> delayed LIFO steal ->
   * blocking reactor -> adaptive park. */
  for (;;) {
    if (atomic_load_explicit(&t->astop, memory_order_acquire)) return CLV_NO_TASK;

    /* 0. Immediate non-blocking reactor/timer poll when I/O or timers are pending so
     * ready sockets are reaped with zero spin/yield latency (Tokio driver style). */
    uint64_t nio_now = atomic_load_explicit(&t->nio, memory_order_relaxed);
    uint64_t ntm_now = atomic_load_explicit(&t->ntimers, memory_order_relaxed);
    if ((nio_now > 0 || ntm_now > 0) &&
        !atomic_load_explicit(&t->reactor_polling, memory_order_relaxed)) {
      uint64_t id = clv_tasks_try_reactor(t, w, 1);
      if (id != CLV_NO_TASK) return id;
      /* If nothing is active anywhere, go straight to blocking reactor wait (no spin). */
      if (atomic_load_explicit(&t->active, memory_order_acquire) == 0) {
        id = clv_tasks_try_reactor(t, w, 0);
        if (id != CLV_NO_TASK) return id;
        continue;
      }
    }

    /* 1. Brief spin before stealing a channel handoff or parking. Give pending
     * I/O a separate budget for checking queues and expired timers. */
    unsigned max_spin = nio_now > 0 ? 8u : (unsigned)CLV_IDLE_SPIN;
    for (unsigned spin = 0; spin < max_spin; spin++) {
      uint64_t id = clv_pop_local(t, w);
      if (id != CLV_NO_TASK) return id;
      if (atomic_load_explicit(&t->astop, memory_order_acquire)) return CLV_NO_TASK;
      if (atomic_load_explicit(&t->ntimers, memory_order_relaxed) > 0 &&
          clv_tasks_fire_timers(t, w, clv_mono_ns()) > 0) {
        id = clv_pop_local(t, w);
        if (id != CLV_NO_TASK) return id;
      }
      clv_relax();
    }

    /* 2. Delayed LIFO steal (only when not I/O-waiting, so TCP echo never pays sched_yield). */
    if (atomic_load_explicit(&t->nio, memory_order_relaxed) == 0) {
      unsigned n = atomic_load_explicit(&t->nworkers, memory_order_acquire);
      unsigned start = (unsigned)(clv_tw_next(w) % n);
      int victim_idx = -1;
      uint64_t victim_seq = 0;
      for (unsigned k = 0; k < n; k++) {
        unsigned idx = (start + k) % n;
        if (&t->workers[idx] == w) continue;
        if (atomic_load_explicit(&t->workers[idx].lifo, memory_order_acquire) != CLV_NO_TASK) {
          victim_idx = (int)idx;
          victim_seq = atomic_load_explicit(&t->workers[idx].lifo_seq, memory_order_acquire);
          break;
        }
      }
      if (victim_idx >= 0) {
        for (unsigned g = 0; g < 32; g++) {
          uint64_t id = clv_pop_local(t, w);
          if (id != CLV_NO_TASK) return id;
          if (atomic_load_explicit(&t->astop, memory_order_acquire)) return CLV_NO_TASK;
          clv_relax();
        }
        sched_yield();
        clv_tworker *v = &t->workers[victim_idx];
        if (atomic_load_explicit(&v->lifo_seq, memory_order_acquire) == victim_seq &&
            atomic_load_explicit(&v->lifo, memory_order_acquire) != CLV_NO_TASK) {
          uint64_t stolen = atomic_exchange_explicit(&v->lifo, CLV_NO_TASK, memory_order_seq_cst);
          if (stolen != CLV_NO_TASK) return stolen;
        }
      }
    }

    /* 3. Claim blocking reactor if I/O or timers are pending and nobody is polling. */
    if ((atomic_load_explicit(&t->nio, memory_order_seq_cst) > 0 ||
         atomic_load_explicit(&t->ntimers, memory_order_seq_cst) > 0) &&
        !atomic_load_explicit(&t->reactor_polling, memory_order_seq_cst)) {
      uint64_t id = clv_tasks_try_reactor(t, w, 0);
      if (id != CLV_NO_TASK) return id;
      continue;
    }

    /* 4. Deadlock check when no active tasks, no I/O, no timers. */
    if (atomic_load_explicit(&t->active, memory_order_seq_cst) == 0 &&
        atomic_load_explicit(&t->nio, memory_order_seq_cst) == 0 &&
        atomic_load_explicit(&t->ntimers, memory_order_seq_cst) == 0 &&
        !atomic_load_explicit(&t->astop, memory_order_seq_cst)) {
      clv_lock(&clv_tasks_mu);
      unsigned scale_to = clv_tasks_absorb(t, w);
      int done0 = clv_ld(clv_tbl(t->s) + 24) >= 2;
      if (done0) {
        t->stop = 1;
        atomic_store_explicit(&t->astop, 1, memory_order_seq_cst);
        clv_unlock(&clv_tasks_mu);
        clv_tasks_wake_all_parked(t);
        return CLV_NO_TASK;
      }
      int dead = atomic_load_explicit(&t->active, memory_order_seq_cst) == 0 &&
                 atomic_load_explicit(&t->nio, memory_order_seq_cst) == 0 &&
                 atomic_load_explicit(&t->ntimers, memory_order_seq_cst) == 0 &&
                 !atomic_load_explicit(&t->astop, memory_order_seq_cst);
      clv_unlock(&clv_tasks_mu);
      if (scale_to) clv_tq_scale_helpers(t, scale_to);
      if (dead) __builtin_trap();
      continue;
    }

    /* 5. Adaptive park on condvar (1 watchdog sleeper uses 500 us timedwait while active > 0
     * so a busy-spinning Atomic task cannot starve a task in its private LIFO slot). */
    pthread_mutex_lock(&t->pm);
    unsigned sl = atomic_fetch_add_explicit(&t->sleepers, 1, memory_order_seq_cst) + 1;
    int should_sleep =
      !atomic_load_explicit(&t->astop, memory_order_seq_cst) &&
      atomic_load_explicit(&t->gq_len, memory_order_seq_cst) == 0 &&
      !clv_any_deq_nonempty(t) &&
      !((atomic_load_explicit(&t->nio, memory_order_seq_cst) > 0 ||
         atomic_load_explicit(&t->ntimers, memory_order_seq_cst) > 0) &&
        !atomic_load_explicit(&t->reactor_polling, memory_order_seq_cst)) &&
      !(atomic_load_explicit(&t->active, memory_order_seq_cst) == 0 &&
        atomic_load_explicit(&t->nio, memory_order_seq_cst) == 0 &&
        atomic_load_explicit(&t->ntimers, memory_order_seq_cst) == 0);
    if (should_sleep) {
      if (sl == 1 && atomic_load_explicit(&t->active, memory_order_seq_cst) > 0) {
        struct timespec ts = clv_realtime_plus_us(500);
        pthread_cond_timedwait(&t->pc, &t->pm, &ts);
      } else {
        pthread_cond_wait(&t->pc, &t->pm);
      }
    }
    atomic_fetch_sub_explicit(&t->sleepers, 1, memory_order_seq_cst);
    pthread_mutex_unlock(&t->pm);
  }
}

static void clv_tasks_loop(clv_tasks_t *t, clv_tworker *w) {
  clv_tcur = t;
  clv_wcur = w;
  for (;;) {
    if (t->multi ? atomic_load_explicit(&t->astop, memory_order_acquire) : t->stop) break;
    uint64_t id = clv_pop_local(t, w);
    if (id == CLV_NO_TASK) {
      id = clv_tasks_find_or_wait(t, w);
      if (id == CLV_NO_TASK) break;
    }

    int repolled = 0;
  repoll_same:
    ;
    clv_tmeta_t *meta = clv_tmeta_get(t, id);
    uint8_t *frame = meta->frame;
    uint64_t fn = meta->fn;
    uint64_t epoch = atomic_load_explicit(&t->epoch, memory_order_acquire);
    clv_twait = 0;
    uint64_t res = t->dispatch(fn, frame, t->s);

    if (res == 3) {
      /* Fast path: OS reactor I/O or timer wait — ZERO clv_tasks_mu! */
      if (atomic_load_explicit(&t->anany, memory_order_acquire) != 0) {
        clv_tasks_lock(t->s);
        atomic_fetch_add_explicit(&t->epoch, 1, memory_order_release);
        if (t->nany) clv_tasks_wake_any(t, w);
        clv_tasks_unlock(t->s);
      }
      uint64_t tag = clv_twait >> CLV_KEY_TAG_SHIFT;
      if (tag == CLV_KEY_IOREAD || tag == CLV_KEY_IOWRITE) {
        int fd = (int)(clv_twait & CLV_KEY_VAL_MASK);
        if (!clv_tasks_park_io(t, fd, id, tag == CLV_KEY_IOWRITE)) {
          clv_tworker_push_lifo(t, w, id);
          if (t->multi && w->pending_wake > 0) {
            int pw = w->pending_wake;
            w->pending_wake = 0;
            clv_tasks_wake_n(t, pw);
          }
        }
      } else if (tag == CLV_KEY_TIMER) {
        uint64_t dl = clv_twait & CLV_KEY_VAL_MASK;
        if (!clv_tasks_park_timer(t, id, dl)) {
          clv_tworker_push_lifo(t, w, id);
          if (t->multi && w->pending_wake > 0) {
            int pw = w->pending_wake;
            w->pending_wake = 0;
            clv_tasks_wake_n(t, pw);
          }
        }
      } else {
        /* Fallback if res == 3 with non-IO/timer key */
        clv_tworker_push_lifo(t, w, id);
      }
    } else if (res == 2) {
      uint64_t tag = clv_twait >> CLV_KEY_TAG_SHIFT;
      if (tag == CLV_KEY_TIMER) {
        uint64_t dl = clv_twait & CLV_KEY_VAL_MASK;
        if (!clv_tasks_park_timer(t, id, dl)) clv_tworker_push_lifo(t, w, id);
      } else if (tag == CLV_KEY_IOREAD || tag == CLV_KEY_IOWRITE) {
        int fd = (int)(clv_twait & CLV_KEY_VAL_MASK);
        if (!clv_tasks_park_io(t, fd, id, tag == CLV_KEY_IOWRITE)) clv_tworker_push_lifo(t, w, id);
      } else {
        clv_tasks_lock(t->s);
        int changed = clv_twait
          ? clv_sig_get(t, clv_twait) != clv_twait_seq
          : atomic_load_explicit(&t->epoch, memory_order_acquire) != epoch;
        if (changed) {
          clv_tworker_push_lifo(t, w, id);
        } else {
          clv_tasks_block_on_key(t, id, clv_twait);
          if (t->multi) atomic_fetch_sub_explicit(&t->active, 1, memory_order_seq_cst);
        }
        clv_tasks_unlock(t->s);
      }
    } else if (res == 0) {
      /* Task finished. */
      clv_tasks_lock(t->s);
      uint8_t *tbl = clv_tbl(t->s);
      clv_st(tbl + 32 * id + 24, 2);
      atomic_fetch_add_explicit(&t->epoch, 1, memory_order_release);
      clv_tasks_signal(((uint64_t)1 << CLV_KEY_TAG_SHIFT) + id);
      uint64_t sc = meta->scope;
      uint64_t *live = clv_dense_at(&t->live, sc);
      if (--*live == 0) clv_tasks_signal(((uint64_t)2 << CLV_KEY_TAG_SHIFT) + sc);
      if (t->nany) clv_tasks_wake_any(t, w);
      int stopped = (id == 0 || clv_ld(tbl + 24) >= 2);
      if (stopped) {
        t->stop = 1;
        atomic_store_explicit(&t->astop, 1, memory_order_seq_cst);
      }
      if (t->multi) atomic_fetch_sub_explicit(&t->active, 1, memory_order_seq_cst);
      clv_tasks_unlock(t->s);
      if (stopped) {
        if (t->multi && atomic_load_explicit(&t->reactor_polling, memory_order_seq_cst)) {
          int rfd = atomic_load_explicit(&t->reactor_fd, memory_order_acquire);
          clv_reactor_wake(rfd, t->wake_fd);
        }
        clv_tasks_wake_all_parked(t);
        break;
      }
    } else {
      /* res == 1: task progressed and remains runnable. */
      if (t->multi) atomic_fetch_add_explicit(&t->epoch, 1, memory_order_release);
      if (atomic_load_explicit(&t->anany, memory_order_acquire) != 0) {
        clv_tasks_lock(t->s);
        if (t->nany) clv_tasks_wake_any(t, w);
        clv_tasks_unlock(t->s);
      }
      /* Keep 1-message actor RPC handoffs L1-hot on one core: if LIFO already holds
       * the woken caller, allow 1 inline re-poll so an actor with an empty mailbox
       * blocks cleanly instead of spilling to the stealable deque. */
      if (!repolled && atomic_load_explicit(&w->lifo, memory_order_relaxed) != CLV_NO_TASK) {
        repolled = 1;
        goto repoll_same;
      }
      clv_tworker_push_deq(t, w, id);
      if (t->multi && atomic_load_explicit(&w->lifo, memory_order_relaxed) != CLV_NO_TASK)
        clv_tasks_wake_n(t, 1);
    }
  }
  clv_tcur = 0;
  clv_wcur = 0;
  if (t->multi) clv_tasks_wake_all_parked(t);
}

/* Persistent helpers switch between suspend runs and par roots. Pool membership,
 * admission and draining are serialized by clv_pool_mu. Neither kind of root
 * requires a helper to make progress, including par calls from a task. */
static pthread_mutex_t clv_pool_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t clv_pool_go = PTHREAD_COND_INITIALIZER;
static pthread_cond_t clv_pool_out = PTHREAD_COND_INITIALIZER;
static pthread_mutex_t clv_tq_root = PTHREAD_MUTEX_INITIALIZER;
static pthread_once_t clv_tq_alloc_once = PTHREAD_ONCE_INIT;
static clv_tasks_t *clv_tq_run;
static clv_tworker *clv_tq_workers;
static unsigned clv_parked;
static unsigned clv_shared_started = 1; /* 1 + detached worker threads created so far */
static uint64_t clv_tq_gen;
static unsigned clv_tq_inside;

static void *clv_shared_main(void *arg) {
  unsigned wid = (unsigned)(uintptr_t)arg;
  uint64_t seen_tq = 0;
  pthread_mutex_lock(&clv_pool_mu);
  for (;;) {
    if (clv_tq_run && clv_tq_gen != seen_tq && wid < clv_tq_run->nworkers) {
      seen_tq = clv_tq_gen;
      clv_tasks_t *t = clv_tq_run;
      clv_tq_inside++;
      pthread_mutex_unlock(&clv_pool_mu);
      clv_tasks_loop(t, &t->workers[wid]);
      pthread_mutex_lock(&clv_pool_mu);
      if (--clv_tq_inside == 0) pthread_cond_signal(&clv_pool_out);
      continue;
    }
    if (wid < atomic_load_explicit(&clv_par_limit, memory_order_acquire)) {
      pthread_mutex_unlock(&clv_pool_mu);
      clv_par_steal_run(wid);
      pthread_mutex_lock(&clv_pool_mu);
      continue;
    }
    clv_parked++;
    pthread_cond_wait(&clv_pool_go, &clv_pool_mu);
    clv_parked--;
  }
  return 0;
}

static unsigned clv_shared_ensure_locked(unsigned want) {
  if (want > clv_shared_started) {
    pthread_attr_t a;
    pthread_attr_init(&a);
    pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED);
    /* Preserve the stack budget for recursive fork-join on any helper. */
    pthread_attr_setstacksize(&a, (size_t)64 << 20);
    for (unsigned k = clv_shared_started; k < want; k++) {
      pthread_t th;
      if (pthread_create(&th, &a, clv_shared_main, (void *)(uintptr_t)k) != 0) break;
      clv_shared_started++;
    }
    pthread_attr_destroy(&a);
  }
  return clv_shared_started < want ? clv_shared_started : want;
}

static unsigned clv_shared_start_par(unsigned want) {
  pthread_mutex_lock(&clv_pool_mu);
  unsigned got = clv_shared_ensure_locked(want);
  if (got > 1) {
    atomic_store_explicit(&clv_par_limit, got, memory_order_release);
    if (clv_parked) pthread_cond_broadcast(&clv_pool_go);
  }
  pthread_mutex_unlock(&clv_pool_mu);
  return got;
}

static void clv_tq_alloc_workers(void) {
  unsigned n = clv_rt_threads();
  void *mem = 0;
  if (posix_memalign(&mem, 128, sizeof(clv_tworker) * n) != 0) return;
  clv_tq_workers = (clv_tworker *)mem;
  __builtin_memset(clv_tq_workers, 0, sizeof(clv_tworker) * n);
}

static void clv_tworker_reset(clv_tworker *w, unsigned id) {
  atomic_init(&w->top, 0);
  atomic_init(&w->bottom, 0);
  atomic_init(&w->lifo, CLV_NO_TASK);
  atomic_init(&w->lifo_seq, 0);
  w->rng = 0x9E3779B97F4A7C15ull * (uint64_t)(id + 1u);
  w->tick = 0;
  w->id = id;
  w->lifo_streak = 0;
  w->pending_wake = 0;
}

static void clv_tq_scale_helpers(clv_tasks_t *t, unsigned want) {
  pthread_mutex_lock(&clv_pool_mu);
  /* A late spawn must not republish a stack frame while the root drains.
   * Scale requests from different workers may also arrive out of order. */
  unsigned old = atomic_load_explicit(&t->nworkers, memory_order_relaxed);
  if (!atomic_load_explicit(&t->astop, memory_order_acquire) && want > old) {
    unsigned got = clv_shared_ensure_locked(want);
    if (got > old) {
      /* Initialize only newly admitted deques before publishing their indices. */
      for (unsigned k = old; k < got; k++) clv_tworker_reset(&t->workers[k], k);
      if (!clv_tq_run) {
        clv_tq_run = t;
        clv_tq_gen++;
      }
      atomic_store_explicit(&t->nworkers, got, memory_order_release);
      if (clv_parked) pthread_cond_broadcast(&clv_pool_go);
    }
  }
  pthread_mutex_unlock(&clv_pool_mu);
}

void clv_tasks_run(uint8_t *s, clv_dispatch_fn dispatch) {
  clv_tasks_t t;
  __builtin_memset(&t, 0, sizeof t);
  t.s = s;
  t.dispatch = dispatch;
  t.any_head = CLV_NO_TASK;
  t.any_tail = CLV_NO_TASK;
  t.wake_fd = -1;
  clv_lock_init(&t.gq_mu);
  atomic_init(&t.gq_len, 0);
  clv_lock_init(&t.timer_mu);
  atomic_init(&t.next_deadline, UINT64_MAX);
  clv_lock_init(&t.io_alloc_mu);
  atomic_init(&t.reactor_fd, -1);
  atomic_init(&t.reactor_polling, 0);
  atomic_init(&t.reactor_deadline, UINT64_MAX);
  atomic_init(&t.active, 0);
  atomic_init(&t.nio, 0);
  atomic_init(&t.ntimers, 0);
  atomic_init(&t.epoch, 0);
  atomic_init(&t.anany, 0);
  atomic_init(&t.astop, 0);
  atomic_init(&t.sleepers, 0);
  for (unsigned b = 0; b < CLV_META_BUCKETS; b++) atomic_init(&t.meta[b], 0);
  for (unsigned b = 0; b < CLV_IO_BUCKETS; b++) atomic_init(&t.io_buckets[b], 0);
  pthread_mutex_init(&t.pm, 0);
  pthread_cond_init(&t.pc, 0);

  clv_tworker local_w0;
  int pooled = clv_rt_threads() > 1 && pthread_mutex_trylock(&clv_tq_root) == 0;
  if (pooled) {
    pthread_once(&clv_tq_alloc_once, clv_tq_alloc_workers);
    if (!clv_tq_workers) {
      pthread_mutex_unlock(&clv_tq_root);
      pooled = 0;
    }
  }
  t.multi = pooled;
  atomic_init(&t.nworkers, 1);
  t.workers = pooled ? clv_tq_workers : &local_w0;
  clv_tworker_reset(&t.workers[0], 0);

  unsigned want = clv_tasks_absorb(&t, &t.workers[0]);
  t.workers[0].pending_wake = 0;
  if (want) clv_tq_scale_helpers(&t, want);

  clv_tasks_loop(&t, &t.workers[0]);

  if (pooled) {
    pthread_mutex_lock(&clv_pool_mu);
    clv_tq_run = 0;
    while (clv_tq_inside) pthread_cond_wait(&clv_pool_out, &clv_pool_mu);
    pthread_mutex_unlock(&clv_pool_mu);
    pthread_mutex_unlock(&clv_tq_root);
  }

  if (t.wake_fd >= 0) close(t.wake_fd);
  int rfd = atomic_load_explicit(&t.reactor_fd, memory_order_relaxed);
  if (rfd >= 0) close(rfd);
  for (unsigned b = 0; b < CLV_META_BUCKETS; b++) {
    free(atomic_load_explicit(&t.meta[b], memory_order_relaxed));
  }
  for (unsigned b = 0; b < CLV_IO_BUCKETS; b++) {
    clv_io_slot_mt *arr = atomic_load_explicit(&t.io_buckets[b], memory_order_relaxed);
    if (arr) {
      size_t sz = b == 0 ? 64u : ((size_t)64u << (b - 1u));
      for (size_t k = 0; k < sz; k++) {
        clv_lock_destroy(&arr[k].mu);
        free(arr[k].rv);
        free(arr[k].wv);
      }
      free(arr);
    }
  }
  free(t.gq.v);
  free(t.timers.v);
  free(t.sigs.k);
  free(t.sigs.v);
  free(t.tsig.v);
  free(t.ssig.v);
  free(t.live.v);
  free(t.wnext.v);
  clv_lock_destroy(&t.io_alloc_mu);
  clv_lock_destroy(&t.timer_mu);
  clv_lock_destroy(&t.gq_mu);
  pthread_cond_destroy(&t.pc);
  pthread_mutex_destroy(&t.pm);
}

#else /* CLEVER_RT_SEQUENTIAL */

void clv_par_for(uint64_t count, void *ctx, void (*fn)(void *ctx, uint64_t lo, uint64_t hi)) {
  fn(ctx, 0, count);
}

unsigned clv_rt_threads(void) { return 1; }

typedef uint64_t (*clv_dispatch_fn)(uint64_t fn, uint8_t *frame, uint8_t *s);

typedef struct {
  uint64_t *v;
  uint64_t head, len, cap;
} clv_seq_ids;

static void clv_seq_ids_push(clv_seq_ids *q, uint64_t id) {
  if (q->len == q->cap) {
    if (q->cap > (uint64_t)(SIZE_MAX / (2 * sizeof *q->v))) abort();
    uint64_t c = q->cap ? 2 * q->cap : 256;
    uint64_t *v = malloc((size_t)c * sizeof *v);
    if (!v) abort();
    for (uint64_t k = 0; k < q->len; k++) v[k] = q->v[(q->head + k) % (q->cap ? q->cap : 1)];
    free(q->v);
    q->v = v;
    q->head = 0;
    q->cap = c;
  }
  q->v[(q->head + q->len) % q->cap] = id;
  q->len++;
}

static uint64_t clv_seq_ids_pop(clv_seq_ids *q) {
  uint64_t id = q->v[q->head];
  q->head = (q->head + 1) % q->cap;
  q->len--;
  return id;
}

typedef struct {
  uint64_t *k, *v;
  uint64_t cap, len;
} clv_seq_keymap;

static uint64_t *clv_seq_keymap_slot(clv_seq_keymap *m, uint64_t key) {
  uint64_t h = key * 0x9E3779B97F4A7C15u;
  for (uint64_t i = h >> 40;; i++) {
    uint64_t *k = &m->k[i & (m->cap - 1)];
    if (*k == key || *k == 0) return k;
  }
}

static uint64_t clv_seq_keymap_get(clv_seq_keymap *m, uint64_t key) {
  if (!m->cap) return 0;
  uint64_t *k = clv_seq_keymap_slot(m, key);
  return *k == key ? m->v[k - m->k] : 0;
}

static uint64_t *clv_seq_keymap_at(clv_seq_keymap *m, uint64_t key) {
  if (m->len >= UINT64_MAX / 2) abort();
  if (2 * (m->len + 1) > m->cap) {
    if (m->cap > (uint64_t)(SIZE_MAX / (2 * sizeof(uint64_t)))) abort();
    clv_seq_keymap o = *m;
    m->cap = o.cap ? 2 * o.cap : 256;
    m->k = calloc((size_t)m->cap, sizeof(uint64_t));
    m->v = calloc((size_t)m->cap, sizeof(uint64_t));
    if (!m->k || !m->v) abort();
    m->len = 0;
    for (uint64_t i = 0; i < o.cap; i++)
      if (o.k[i]) {
        uint64_t *k = clv_seq_keymap_slot(m, o.k[i]);
        *k = o.k[i];
        m->v[k - m->k] = o.v[i];
        m->len++;
      }
    free(o.k);
    free(o.v);
  }
  uint64_t *k = clv_seq_keymap_slot(m, key);
  if (*k == 0) { *k = key; m->v[k - m->k] = 0; m->len++; }
  return &m->v[k - m->k];
}

typedef struct {
  uint64_t *v;
  uint64_t cap;
} clv_seq_dense;

static uint64_t *clv_seq_dense_at(clv_seq_dense *d, uint64_t i) {
  if (i >= d->cap) {
    if (i >= (uint64_t)(SIZE_MAX / sizeof(uint64_t))) abort();
    uint64_t c = d->cap ? d->cap : 256;
    while (c <= i) {
      if (c > (uint64_t)(SIZE_MAX / (2 * sizeof(uint64_t)))) {
        c = i + 1;
        break;
      }
      c *= 2;
    }
    uint64_t *v = realloc(d->v, (size_t)c * sizeof(uint64_t));
    if (!v) abort();
    __builtin_memset(v + d->cap, 0, (size_t)(c - d->cap) * sizeof(uint64_t));
    d->v = v;
    d->cap = c;
  }
  return &d->v[i];
}

typedef struct {
  uint8_t *s;
  clv_dispatch_fn dispatch;
  clv_seq_ids ready, blocked;
  uint64_t *bkey;
  uint64_t bkeycap, nany;
  clv_seq_keymap sigs;
  clv_seq_dense tsig, ssig, live;
  clv_timer_heap timers;
  clv_io_slot *io_slots;
  uint64_t io_cap, nio;
  int reactor_fd, wake_fd;
  uint64_t known, epoch, sigseq;
} clv_seq_tasks_t;

static clv_seq_tasks_t *clv_seq_tcur;
static uint64_t clv_seq_twait, clv_seq_twait_seq;

static inline uint64_t clv_seq_ld(const uint8_t *p) { uint64_t v; __builtin_memcpy(&v, p, 8); return v; }
static inline void clv_seq_st(uint8_t *p, uint64_t v) { __builtin_memcpy(p, &v, 8); }
static inline uint8_t *clv_seq_tbl(const uint8_t *s) { return (uint8_t *)(uintptr_t)clv_seq_ld(s + 24); }

static uint64_t clv_seq_sig_get(clv_seq_tasks_t *t, uint64_t key) {
  uint64_t tag = key >> 60, i = key & (((uint64_t)1 << 60) - 1);
  if (tag == 1) return i < t->tsig.cap ? t->tsig.v[i] : 0;
  if (tag == 2) return i < t->ssig.cap ? t->ssig.v[i] : 0;
  return clv_seq_keymap_get(&t->sigs, key);
}

static uint64_t *clv_seq_sig_at(clv_seq_tasks_t *t, uint64_t key) {
  uint64_t tag = key >> 60, i = key & (((uint64_t)1 << 60) - 1);
  if (tag == 1) return clv_seq_dense_at(&t->tsig, i);
  if (tag == 2) return clv_seq_dense_at(&t->ssig, i);
  return clv_seq_keymap_at(&t->sigs, key);
}

static void clv_seq_absorb(clv_seq_tasks_t *t) {
  uint64_t n = clv_seq_ld(t->s + 8);
  if (t->known == n) return;
  uint8_t *tbl = clv_seq_tbl(t->s);
  for (; t->known < n; t->known++)
    if (clv_seq_ld(tbl + 32 * t->known + 24) == 0) {
      clv_seq_ids_push(&t->ready, t->known);
      (*clv_seq_dense_at(&t->live, clv_seq_ld(tbl + 32 * t->known + 16)))++;
    }
}

static void clv_seq_wake(clv_seq_tasks_t *t, uint64_t key) {
  uint8_t *tbl = clv_seq_tbl(t->s);
  uint64_t k = 0;
  for (uint64_t i = 0; i < t->blocked.len; i++) {
    uint64_t id = t->blocked.v[i], bk = t->bkey[i];
    if (key == 0 || bk == 0 || bk == key) {
      clv_seq_st(tbl + 32 * id + 24, 0);
      clv_seq_ids_push(&t->ready, id);
    } else {
      t->blocked.v[k] = id;
      t->bkey[k++] = bk;
    }
  }
  t->blocked.len = k;
  t->nany = 0;
}

static void clv_seq_wake_one(clv_seq_tasks_t *t, uint64_t key) {
  uint8_t *tbl = clv_seq_tbl(t->s);
  uint64_t k = 0;
  int woke = 0;
  for (uint64_t i = 0; i < t->blocked.len; i++) {
    uint64_t id = t->blocked.v[i], bk = t->bkey[i];
    if (bk == 0 || (bk == key && !woke)) {
      woke |= bk == key;
      clv_seq_st(tbl + 32 * id + 24, 0);
      clv_seq_ids_push(&t->ready, id);
    } else {
      t->blocked.v[k] = id;
      t->bkey[k++] = bk;
    }
  }
  t->blocked.len = k;
  t->nany = 0;
}

void clv_tasks_lock(void *s) { (void)s; }
void clv_tasks_unlock(void *s) { (void)s; }
void clv_tasks_fd_closed(int fd) { (void)fd; }

void clv_tasks_wait_key(uint64_t key) {
  clv_seq_tasks_t *t = clv_seq_tcur;
  if (!t) return;
  clv_seq_twait = key;
  clv_seq_twait_seq = clv_seq_sig_get(t, key);
}

void clv_tasks_signal(uint64_t key) {
  clv_seq_tasks_t *t = clv_seq_tcur;
  if (!t) return;
  *clv_seq_sig_at(t, key) = ++t->sigseq;
  if (!t->blocked.len) return;
  uint64_t tag = key >> 60;
  if (tag == 3 || tag == 4) clv_seq_wake_one(t, key);
  else clv_seq_wake(t, key);
}

static void clv_seq_wake_any(clv_seq_tasks_t *t) {
  uint8_t *tbl = clv_seq_tbl(t->s);
  uint64_t k = 0;
  for (uint64_t i = 0; i < t->blocked.len; i++) {
    uint64_t id = t->blocked.v[i], bk = t->bkey[i];
    if (bk == 0) {
      clv_seq_st(tbl + 32 * id + 24, 0);
      clv_seq_ids_push(&t->ready, id);
    } else {
      t->blocked.v[k] = id;
      t->bkey[k++] = bk;
    }
  }
  t->blocked.len = k;
  t->nany = 0;
}

static uint64_t clv_seq_fire_timers(clv_seq_tasks_t *t, uint64_t now) {
  uint8_t *tbl = clv_seq_tbl(t->s);
  uint64_t woke = 0;
  while (t->timers.len > 0 && t->timers.v[0].deadline <= now) {
    clv_timer_t tm = clv_timer_pop(&t->timers);
    clv_seq_st(tbl + 32 * tm.id + 24, 0);
    clv_seq_ids_push(&t->ready, tm.id);
    woke++;
  }
  return woke;
}

static void clv_seq_deliver_io(clv_seq_tasks_t *t, const clv_io_ev *evs, int nev) {
  if (nev <= 0) return;
  uint8_t *tbl = clv_seq_tbl(t->s);
  for (int i = 0; i < nev; i++) {
    int fd = evs[i].fd;
    if (fd < 0 || (uint64_t)fd >= t->io_cap) continue;
    clv_io_slot *slot = &t->io_slots[fd];
    uint8_t m = evs[i].mask;
#ifdef __linux__
    slot->armed = 0;
#else
    if (m & 1u) slot->armed &= (uint8_t)~1u;
    if (m & 2u) slot->armed &= (uint8_t)~2u;
#endif
    if (m & 1u) {
      for (uint64_t j = 0; j < slot->rlen; j++) {
        uint64_t id = slot->rv[j];
        clv_seq_st(tbl + 32 * id + 24, 0);
        clv_seq_ids_push(&t->ready, id);
      }
      t->nio -= slot->rlen;
      slot->rlen = 0;
    }
    if (m & 2u) {
      for (uint64_t j = 0; j < slot->wlen; j++) {
        uint64_t id = slot->wv[j];
        clv_seq_st(tbl + 32 * id + 24, 0);
        clv_seq_ids_push(&t->ready, id);
      }
      t->nio -= slot->wlen;
      slot->wlen = 0;
    }
#ifdef __linux__
    if (slot->rlen > 0 && !clv_reactor_arm(t->reactor_fd, fd, slot, 0)) {
      for (uint64_t j = 0; j < slot->rlen; j++) {
        uint64_t id = slot->rv[j];
        clv_seq_st(tbl + 32 * id + 24, 0);
        clv_seq_ids_push(&t->ready, id);
      }
      t->nio -= slot->rlen;
      slot->rlen = 0;
    }
    if (slot->wlen > 0 && !clv_reactor_arm(t->reactor_fd, fd, slot, 1)) {
      for (uint64_t j = 0; j < slot->wlen; j++) {
        uint64_t id = slot->wv[j];
        clv_seq_st(tbl + 32 * id + 24, 0);
        clv_seq_ids_push(&t->ready, id);
      }
      t->nio -= slot->wlen;
      slot->wlen = 0;
    }
#endif
  }
}

void clv_tasks_run(uint8_t *s, clv_dispatch_fn dispatch) {
  clv_seq_tasks_t t;
  __builtin_memset(&t, 0, sizeof t);
  t.s = s;
  t.dispatch = dispatch;
  t.reactor_fd = -1;
  t.wake_fd = -1;
  clv_seq_tasks_t *prev = clv_seq_tcur;
  clv_seq_tcur = &t;
  for (;;) {
    clv_seq_absorb(&t);
    if (clv_seq_ld(clv_seq_tbl(t.s) + 24) >= 2) break;
    if (t.ready.len == 0) {
      if (t.timers.len > 0 && clv_seq_fire_timers(&t, clv_mono_ns()) > 0) continue;
      if (t.nio == 0 && t.timers.len == 0) __builtin_trap(); /* deadlock */
      if (!clv_reactor_open(&t.reactor_fd, &t.wake_fd)) abort();
      uint64_t dl = t.timers.len > 0 ? t.timers.v[0].deadline : UINT64_MAX;
      clv_io_ev evs[256];
      int nev = clv_reactor_wait(t.reactor_fd, t.wake_fd, dl, evs, 256, 0);
      clv_seq_deliver_io(&t, evs, nev);
      if (t.timers.len > 0) clv_seq_fire_timers(&t, clv_mono_ns());
      continue;
    }
    uint64_t id = clv_seq_ids_pop(&t.ready);
    uint8_t *tbl = clv_seq_tbl(t.s);
    uint64_t epoch = t.epoch;
    uint8_t *frame = (uint8_t *)(uintptr_t)clv_seq_ld(tbl + 32 * id);
    uint64_t fn = clv_seq_ld(tbl + 32 * id + 8);
    clv_seq_twait = 0;
    uint64_t res = t.dispatch(fn, frame, t.s);
    tbl = clv_seq_tbl(t.s);
    if (res == 2 || res == 3) {
      if (res == 3) {
        t.epoch++;
        if (t.nany) clv_seq_wake_any(&t);
      }
      uint64_t tag = clv_seq_twait >> CLV_KEY_TAG_SHIFT;
      if (tag == CLV_KEY_TIMER) {
        uint64_t dl = clv_seq_twait & CLV_KEY_VAL_MASK;
        if (dl == 0 || dl <= clv_mono_ns()) {
          clv_seq_ids_push(&t.ready, id);
        } else {
          clv_seq_st(tbl + 32 * id + 24, 1);
          clv_timer_push(&t.timers, dl, id);
        }
      } else if (tag == CLV_KEY_IOREAD || tag == CLV_KEY_IOWRITE) {
        int fd = (int)(clv_seq_twait & CLV_KEY_VAL_MASK);
        int want_write = (tag == CLV_KEY_IOWRITE);
        clv_io_slot *slot = clv_reactor_open(&t.reactor_fd, &t.wake_fd)
          ? clv_io_slot_at(&t.io_slots, &t.io_cap, fd) : 0;
        if (!slot || !clv_reactor_arm(t.reactor_fd, fd, slot, want_write)) {
          clv_seq_ids_push(&t.ready, id);
        } else {
          clv_seq_st(tbl + 32 * id + 24, 1);
          if (want_write) clv_io_waiter_push(&slot->wv, &slot->wlen, &slot->wcap, id);
          else clv_io_waiter_push(&slot->rv, &slot->rlen, &slot->rcap, id);
          t.nio++;
        }
      } else {
        int changed = clv_seq_twait ? clv_seq_sig_get(&t, clv_seq_twait) != clv_seq_twait_seq
                                    : t.epoch != epoch;
        if (changed) {
          clv_seq_ids_push(&t.ready, id);
        } else {
          clv_seq_st(tbl + 32 * id + 24, 1);
          if (t.blocked.len == t.bkeycap) {
            if (t.bkeycap > (uint64_t)(SIZE_MAX / (2 * sizeof(uint64_t)))) abort();
            uint64_t nc = t.bkeycap ? 2 * t.bkeycap : 256;
            uint64_t *nb = realloc(t.bkey, (size_t)nc * sizeof(uint64_t));
            if (!nb) abort();
            t.bkey = nb;
            t.bkeycap = nc;
          }
          t.bkey[t.blocked.len] = clv_seq_twait;
          if (!clv_seq_twait) t.nany++;
          clv_seq_ids_push(&t.blocked, id);
        }
      }
    } else {
      t.epoch++;
      if (res == 0) {
        clv_seq_st(tbl + 32 * id + 24, 2);
        clv_tasks_signal(((uint64_t)1 << 60) + id);
        uint64_t sc = clv_seq_ld(tbl + 32 * id + 16);
        uint64_t *live = clv_seq_dense_at(&t.live, sc);
        if (--*live == 0) clv_tasks_signal(((uint64_t)2 << 60) + sc);
      } else {
        clv_seq_ids_push(&t.ready, id);
      }
      if (t.nany) clv_seq_wake_any(&t);
    }
  }
  clv_seq_tcur = prev;
  if (t.wake_fd >= 0) close(t.wake_fd);
  if (t.reactor_fd >= 0) close(t.reactor_fd);
  clv_io_slots_free(t.io_slots, t.io_cap);
  free(t.timers.v);
  free(t.ready.v);
  free(t.blocked.v);
  free(t.bkey);
  free(t.sigs.k);
  free(t.sigs.v);
  free(t.live.v);
  free(t.tsig.v);
  free(t.ssig.v);
}

#endif
