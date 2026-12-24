/* The io_uring poller of Linux: `Net.poller`, `watch`, `accept`, `recv`, `send`, `close` and
 * `wait` over completions, behind the same readiness contract as the epoll poller. Included
 * once by clever_io.c. CLEVER_NET_POLLER=uring asks for it; when the kernel (6.1 or later is
 * needed), a seccomp filter or a limit refuses it, the poller is an epoll set as before.
 *
 *   accept  one multishot ACCEPT per watched listener fills a queue that `accept` pops
 *   recv    one multishot RECV per watched connection fills buffers of a provided ring
 *           (4096 of 4 KiB by default); `recv` copies out of them and gives them back
 *   send    copied and queued; every queued SEND, CLOSE and re-arm of a loop iteration is
 *           submitted by the io_uring_enter that also waits for the next events
 *
 * Four rules keep it correct.
 *  1. Only the thread that waits (the ring's owner) submits. Everything else happens under
 *     the ring's lock; another thread leaves work in `todo` and wakes the owner.
 *  2. A SEND is never pending in the kernel: with MSG_DONTWAIT it is done, or has failed with
 *     a completion, when io_uring_enter returns. A success posts none, so it wakes nobody.
 *     What the socket did not take is kept, and the socket is polled for POLLOUT.
 *  3. A socket's slot is reused with its next generation, which each completion carries: one
 *     that arrives late finds another generation, gives its buffer back and is dropped.
 *  4. When buffers run out, a socket is polled and read directly until some are free again: a
 *     connection that nobody reads can delay the others, never stop them.
 *
 * Differences from epoll that a program can see: a send's error is reported by a later event
 * or call, what `send` and `close` queued leaves at the next `wait` (or at exit), a socket
 * belongs to one such poller until it is closed, and one thread waits on a poller.
 *
 * A program whose tasks park on descriptors (`Net.recvAsync` and the like: CLV_FD_TASKS, which
 * the compiler defines) keeps the epoll poller; see clv_ring_new. */
#define CLV_FD_RING 0x40u /* fd state: a socket watched by a ring, or the ring itself */
#if defined(__linux__) && defined(__has_include)
#if __has_include(<linux/io_uring.h>)
#include <linux/io_uring.h>
#endif
#endif
#if defined(IORING_SETUP_DEFER_TASKRUN) && defined(IORING_RECV_MULTISHOT) && \
    defined(IORING_ACCEPT_MULTISHOT) && defined(__NR_io_uring_setup)
#define CLV_URING 1

enum {
  US_RD = 1, US_WR = 2, US_ET = 4, /* the interest, as `watch` was given it */
  US_LISTEN = 1 << 3, US_UDP = 1 << 4,
  US_ARMED = 1 << 5,   /* a multishot ACCEPT or RECV (or a datagram socket's poll) is in the kernel */
  US_CANCEL = 1 << 6,  /* and its cancellation */
  US_PIN = 1 << 7,     /* polled for POLLIN */
  US_POUT = 1 << 8,    /* polled for POLLOUT */
  US_DIRECT = 1 << 9,  /* out of buffers, or of descriptors: poll and call instead */
  US_IN = 1 << 10,     /* the poll said readable */
  US_OUT = 1 << 11,    /* datagram socket: the poll said writable */
  US_BLOCK = 1 << 12,  /* the socket takes nothing more until POLLOUT */
  US_CONN = 1 << 13,   /* connecting */
  US_EOF = 1 << 14, US_ERR = 1 << 15,
  US_TODO = 1 << 16, US_READY = 1 << 17, /* on those lists */
  US_SENT = 1 << 18,   /* its SEND is part of the submission under way */
  US_SHUT = 1 << 19,   /* shut the write half down once the output is out */
  US_CLOSE = 1 << 20,  /* closed by another thread during a submission: the owner finishes it */
  US_STALL = 1 << 21   /* a writer was turned away during US_SENT: report when it ends */
};
enum { UT_IGNORE, UT_RECV, UT_ACCEPT, UT_PIN, UT_POUT, UT_SEND, UT_LINGER, UT_WAKE };

#define CLV_TX_SMALL 2048u
#define CLV_TX_BIG 16384u
#define CLV_TX_BATCH 512u   /* queued outputs before they are submitted early */
#define CLV_RX_HOLD 64u     /* unread buffers of one connection before its RECV is cancelled */
#define CLV_AQ_HOLD 4096u   /* the same for a listener's queue */
#define CLV_SQ 1024u
#define CLV_CQ 8192u
/* The kernel finds a request to cancel in a table of at most 256 lists: with 100000 sockets
 * armed that walk was 43 % of a server's time. Past this many, a socket that closes is shut
 * down instead (one system call), which completes what is armed on it without a search. */
#ifndef CLV_CANCEL_MOST
#define CLV_CANCEL_MOST 4096u
#endif

typedef struct clv_tx {
  struct clv_tx *next; /* in a free list */
  uint32_t off, len, cap;
  uint8_t data[];
} clv_tx;

typedef struct clv_ring clv_ring;
typedef struct {
  _Atomic(clv_ring *) r;
  uint32_t fl, gen;
  uint16_t rx_head, rx_tail, rx_n;
  uint32_t rx_off;
  clv_tx *tx;
  int *aq; /* a listener's accepted descriptors: a circular queue */
  uint32_t aq_head, aq_n, aq_cap;
} clv_usock;
typedef struct { clv_usock s[CLV_FD_CHUNK_SIZE]; } clv_usock_chunk;
static _Atomic(clv_usock_chunk *) clv_usocks[CLV_FD_MAX_CHUNKS];

typedef struct { uint32_t *v; uint32_t head, n, cap; } clv_fdq; /* circular; cap a power of 2 */
typedef struct { int fd; uint32_t gen; clv_tx *tx; int32_t res; uint8_t linger, failed, hang; } clv_out;
typedef struct { int fd; clv_tx *tx; uint64_t armed[3]; uint32_t narmed; bool stream, hang; } clv_dying;

struct clv_ring {
  pthread_mutex_t mu;
  pthread_t owner;
  int fd, wake_fd, enabled, dead, wake_armed;
  int inside, closing; /* the owner is inside io_uring_enter, without the lock; it is to drop the ring */
  uint32_t maxfd;
  struct clv_ring *next; /* every ring, for the exit handler */
  /* submission and completion rings */
  void *sq_map;
  size_t sq_len;
  _Atomic uint32_t *sq_head, *sq_tail, *sq_flags, *cq_head, *cq_tail;
  uint32_t sq_mask, cq_mask, tail;
  struct io_uring_sqe *sqes;
  struct io_uring_cqe *cqes;
  /* provided buffers */
  struct io_uring_buf_ring *br;
  uint8_t *bufs;
  uint32_t nbufs, bufsz, provided, held;
  uint16_t br_tail;
  uint16_t *rx_next;
  uint32_t *rx_len;
  clv_fdq todo, ready;
  clv_out *outs;
  uint32_t nouts, capouts, narmed; /* narmed: multishot RECVs in the kernel */
  clv_dying *dying;
  uint32_t ndying, capdying;
  clv_dying *linger; /* closed with output the socket did not take; fd -1: a free entry */
  uint32_t nlinger;
  clv_tx *tx_free[2];
  uint32_t tx_nfree[2], ntx;
};
static _Atomic(clv_ring *) clv_rings;

static void *clv_grow(void *p, uint32_t n, uint32_t *cap, size_t size) {
  if (n < *cap) return p;
  uint32_t c = *cap ? *cap * 2 : 64;
  void *q = realloc(p, c * size);
  if (!q) abort(); /* losing track of a descriptor or a buffer is not an option */
  *cap = c;
  return q;
}
static void clv_fdq_push(clv_fdq *q, uint32_t fd) {
  if (q->n == q->cap) {
    uint32_t c = q->cap ? q->cap * 2 : 256, *v = malloc(c * sizeof *v);
    if (!v) abort();
    for (uint32_t i = 0; i < q->n; i++) v[i] = q->v[(q->head + i) & (q->cap - 1)];
    free(q->v);
    q->v = v; q->cap = c; q->head = 0;
  }
  q->v[(q->head + q->n++) & (q->cap - 1)] = fd;
}
static uint32_t clv_fdq_pop(clv_fdq *q) {
  uint32_t fd = q->v[q->head];
  q->head = (q->head + 1) & (q->cap - 1);
  q->n--;
  return fd;
}

static clv_usock *clv_usock_at(uint32_t fd, bool create) {
  uint32_t c = fd >> CLV_FD_CHUNK_SHIFT;
  if (c >= CLV_FD_MAX_CHUNKS) return NULL;
  clv_usock_chunk *ch = atomic_load_explicit(&clv_usocks[c], memory_order_acquire);
  if (!ch && create) {
    clv_usock_chunk *fresh = calloc(1, sizeof *fresh);
    if (!fresh) return NULL;
    if (atomic_compare_exchange_strong_explicit(&clv_usocks[c], &ch, fresh, memory_order_acq_rel, memory_order_acquire))
      ch = fresh;
    else
      free(fresh);
  }
  return ch ? &ch->s[fd & CLV_FD_CHUNK_MASK] : NULL;
}
static uint64_t clv_ud(uint32_t tag, uint32_t x, uint32_t gen) { return (uint64_t)gen << 32 | x << 3 | tag; }

/* the socket of handle `h`, its ring locked; NULL when no ring watches it */
static clv_usock *clv_usock_lock(uint64_t h, clv_ring **out) {
  if (!(clv_net_fd_state(h) & CLV_FD_RING)) return NULL;
  clv_usock *s = clv_usock_at((uint32_t)(h - 1), false);
  if (!s) return NULL;
  clv_ring *r = atomic_load_explicit(&s->r, memory_order_acquire);
  if (!r) return NULL;
  pthread_mutex_lock(&r->mu);
  if (atomic_load_explicit(&s->r, memory_order_relaxed) != r) { pthread_mutex_unlock(&r->mu); return NULL; }
  *out = r;
  return s;
}
static bool clv_ring_mine(clv_ring *r) { return r->enabled && pthread_equal(r->owner, pthread_self()); }
static void clv_ring_unlock(clv_ring *r, bool wake) {
  wake = wake && r->enabled && !r->dead && !clv_ring_mine(r);
  int fd = r->wake_fd;
  pthread_mutex_unlock(&r->mu);
  if (wake) { uint64_t one = 1; ssize_t k = write(fd, &one, 8); (void)k; }
}
static void clv_todo(clv_ring *r, clv_usock *s, uint32_t fd) {
  if (!(s->fl & US_TODO) && !r->dead) { s->fl |= US_TODO; clv_fdq_push(&r->todo, fd); }
}
static void clv_ready(clv_ring *r, clv_usock *s, uint32_t fd) {
  if (!(s->fl & US_READY)) { s->fl |= US_READY; clv_fdq_push(&r->ready, fd); }
}

/* ---- buffers ---- */

static void clv_buf_put(clv_ring *r, uint32_t bid) {
  struct io_uring_buf *b = &((struct io_uring_buf *)r->br)[r->br_tail & (r->nbufs - 1)];
  b->addr = (uint64_t)(uintptr_t)(r->bufs + (size_t)bid * r->bufsz);
  b->len = r->bufsz;
  b->bid = (uint16_t)bid;
  r->br_tail++;
  atomic_store_explicit((_Atomic uint16_t *)&r->br->tail, r->br_tail, memory_order_release);
}
/* Buffers are handed out in ring order, so all that are provided are touched in turn. Start
 * with few, which stay in cache, and provide more only when a burst wants them. */
static bool clv_buf_more(clv_ring *r) {
  uint32_t want = r->provided ? r->provided * 2 : 256;
  if (want > r->nbufs) want = r->nbufs;
  if (want == r->provided) return false;
  while (r->provided < want) clv_buf_put(r, r->provided++);
  return true;
}
static void clv_buf_back(clv_ring *r, uint32_t bid) { r->held--; clv_buf_put(r, bid); }

static clv_tx *clv_tx_new(clv_ring *r, size_t n) {
  int big = n > CLV_TX_SMALL;
  clv_tx *t = r->tx_free[big];
  if (t) { r->tx_free[big] = t->next; r->tx_nfree[big]--; }
  else {
    uint32_t cap = big ? CLV_TX_BIG : CLV_TX_SMALL;
    t = malloc(sizeof *t + cap);
    if (!t) return NULL;
    t->cap = cap;
  }
  t->next = NULL; t->off = t->len = 0;
  r->ntx++;
  return t;
}
static void clv_tx_free(clv_ring *r, clv_tx *t) {
  int big = t->cap == CLV_TX_BIG;
  r->ntx--;
  if (t->cap > CLV_TX_BIG) { free(t); return; }
  if (r->tx_nfree[big] >= (big ? 64u : 2u * CLV_TX_BATCH)) { free(t); return; }
  t->next = r->tx_free[big];
  r->tx_free[big] = t;
  r->tx_nfree[big]++;
}

/* the bytes of `a`, then those of `b` (NULL: none), in one buffer */
static clv_tx *clv_tx_join(clv_ring *r, clv_tx *a, clv_tx *b) {
  if (!b) return a;
  uint32_t n = a->len - a->off, m = b->len - b->off;
  clv_tx *t = malloc(sizeof *t + n + m);
  if (!t) abort();
  *t = (clv_tx){.len = n + m, .cap = CLV_TX_BIG + 1 > n + m ? CLV_TX_BIG + 1 : n + m};
  memcpy(t->data, a->data + a->off, n);
  memcpy(t->data + n, b->data + b->off, m);
  r->ntx++;
  clv_tx_free(r, a);
  clv_tx_free(r, b);
  return t;
}

/* ---- submission: the owner, the lock held ---- */

static void clv_ring_reap(clv_ring *r);
static void clv_usock_detach(clv_ring *r, clv_usock *s, uint32_t fd);

static int clv_ring_enter(clv_ring *r, uint32_t submit, uint32_t want, uint32_t flags, struct __kernel_timespec *ts) {
  struct io_uring_getevents_arg arg = {0};
  arg.ts = (uint64_t)(uintptr_t)ts;
  return (int)syscall(__NR_io_uring_enter, r->fd, submit, want, flags | IORING_ENTER_EXT_ARG, &arg, sizeof arg);
}
static uint32_t clv_sq_pending(clv_ring *r) { return r->tail - atomic_load_explicit(r->sq_head, memory_order_acquire); }
static struct io_uring_sqe *clv_sqe(clv_ring *r) {
  /* room for a linked pair: a link must not span two submissions */
  while (clv_sq_pending(r) + 2 > r->sq_mask + 1) {
    atomic_store_explicit(r->sq_tail, r->tail, memory_order_release);
    if (clv_ring_enter(r, clv_sq_pending(r), 0, 0, NULL) < 0 && errno != EINTR && errno != EAGAIN && errno != EBUSY) abort();
    clv_ring_reap(r);
  }
  struct io_uring_sqe *e = &r->sqes[r->tail++ & r->sq_mask];
  memset(e, 0, sizeof *e);
  return e;
}
static void clv_sq_poll(clv_ring *r, int fd, uint32_t events, bool multi, uint64_t ud) {
  struct io_uring_sqe *e = clv_sqe(r);
  e->opcode = IORING_OP_POLL_ADD;
  e->fd = fd;
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
  events = events << 16 | events >> 16;
#endif
  e->poll32_events = events;
  e->len = multi ? IORING_POLL_ADD_MULTI : 0;
  e->user_data = ud;
}
static void clv_sq_cancel(clv_ring *r, uint64_t ud) {
  struct io_uring_sqe *e = clv_sqe(r);
  e->opcode = IORING_OP_ASYNC_CANCEL;
  e->fd = -1;
  e->addr = ud;
  e->flags = IOSQE_CQE_SKIP_SUCCESS;
}
static void clv_sq_close(clv_ring *r, int fd) {
  struct io_uring_sqe *e = clv_sqe(r);
  e->opcode = IORING_OP_CLOSE;
  e->fd = fd;
  e->flags = IOSQE_CQE_SKIP_SUCCESS;
}
/* `linger`: the socket is closed after it, unless it fails; `hang`: by clv_out_done */
static void clv_sq_send(clv_ring *r, int fd, uint32_t gen, clv_tx *tx, bool linger, bool hang) {
  r->outs = clv_grow(r->outs, r->nouts, &r->capouts, sizeof *r->outs);
  r->outs[r->nouts] = (clv_out){.fd = fd, .gen = gen, .tx = tx, .linger = linger, .hang = hang};
  struct io_uring_sqe *e = clv_sqe(r);
  e->opcode = IORING_OP_SEND;
  e->fd = fd;
  e->addr = (uint64_t)(uintptr_t)(tx->data + tx->off);
  e->len = tx->len - tx->off;
  e->msg_flags = MSG_NOSIGNAL | MSG_DONTWAIT | MSG_WAITALL;
  e->flags = IOSQE_CQE_SKIP_SUCCESS | (linger && !hang ? IOSQE_IO_LINK : 0);
  e->user_data = clv_ud(UT_SEND, r->nouts++, 0);
  if (linger && !hang) clv_sq_close(r, fd);
}

static void clv_sq_socket(clv_ring *r, clv_usock *s, uint32_t fd) {
  uint32_t f = s->fl;
  bool block = f & (US_BLOCK | US_CONN);
  if (s->tx && !block && !(f & US_ERR)) {
    clv_tx *t = s->tx;
    s->tx = NULL;
    s->fl |= US_SENT;
    clv_sq_send(r, (int)fd, s->gen, t, false, false);
  } else if ((f & US_SHUT) && !s->tx && !block && !(f & (US_SENT | US_ERR))) {
    s->fl &= ~(uint32_t)US_SHUT;
    shutdown((int)fd, SHUT_WR);
  }
  if (block && !(f & (US_POUT | US_ERR))) {
    s->fl |= US_POUT;
    clv_sq_poll(r, (int)fd, POLLOUT, false, clv_ud(UT_POUT, fd, s->gen));
  }
  if (f & US_UDP) {
    if (f & US_CANCEL) clv_sq_cancel(r, clv_ud(UT_PIN, fd, s->gen)); /* its completion comes back here */
    s->fl &= ~(uint32_t)US_CANCEL;
    if ((f & 3) && !(f & US_ARMED)) {
      uint32_t ev = (f & US_RD ? POLLIN : 0) | (f & US_WR ? POLLOUT : 0);
      s->fl |= US_ARMED;
      clv_sq_poll(r, (int)fd, ev, f & US_ET, clv_ud(UT_PIN, fd, s->gen));
    }
    return;
  }
  if (f & US_ARMED) {
    if (!(f & US_CANCEL) && (s->rx_n >= CLV_RX_HOLD || s->aq_n >= CLV_AQ_HOLD)) {
      s->fl |= US_CANCEL;
      clv_sq_cancel(r, clv_ud(f & US_LISTEN ? UT_ACCEPT : UT_RECV, fd, s->gen));
    }
    return;
  }
  if (!(f & US_RD) || (f & (US_EOF | US_ERR | US_CONN))) return;
  if (f & US_DIRECT) {
    if (!(f & (US_IN | US_PIN))) {
      s->fl |= US_PIN;
      clv_sq_poll(r, (int)fd, POLLIN, false, clv_ud(UT_PIN, fd, s->gen));
    }
    return;
  }
  if (s->rx_n >= CLV_RX_HOLD / 2 || s->aq_n >= CLV_AQ_HOLD / 2) return;
  struct io_uring_sqe *e = clv_sqe(r);
  e->fd = (int)fd;
  if (f & US_LISTEN) {
    e->opcode = IORING_OP_ACCEPT;
    e->ioprio = IORING_ACCEPT_MULTISHOT;
    e->accept_flags = SOCK_NONBLOCK | SOCK_CLOEXEC;
    e->user_data = clv_ud(UT_ACCEPT, fd, s->gen);
  } else {
    e->opcode = IORING_OP_RECV;
    e->ioprio = IORING_RECV_MULTISHOT;
    e->flags = IOSQE_BUFFER_SELECT;
    e->user_data = clv_ud(UT_RECV, fd, s->gen);
  }
  if (!(f & US_LISTEN)) r->narmed++;
  s->fl = (s->fl | US_ARMED) & ~US_IN;
}

static void clv_out_done(clv_ring *r, clv_out *o);
/* Closes the sockets in `dying` that are shut down rather than cancelled. Their output goes
 * first, in a submission of its own: the end of the stream must not wait for the next event. */
static void clv_ring_hangup(clv_ring *r) {
  uint32_t keep = 0, n = r->ndying;
  for (uint32_t i = 0; i < n; i++) {
    clv_dying d = r->dying[i];
    d.hang = d.hang || (d.stream && d.narmed && r->narmed > CLV_CANCEL_MOST);
    if (!d.hang) r->dying[keep++] = d;
    else if (d.tx) clv_sq_send(r, d.fd, 0, d.tx, true, true);
    else { shutdown(d.fd, SHUT_RDWR); clv_sq_close(r, d.fd); }
  }
  /* a completion reaped meanwhile may have added some */
  for (uint32_t i = n; i < r->ndying; i++) r->dying[keep++] = r->dying[i];
  r->ndying = keep;
  if (!r->nouts) return;
  atomic_store_explicit(r->sq_tail, r->tail, memory_order_release);
  while (clv_sq_pending(r)) {
    if (clv_ring_enter(r, clv_sq_pending(r), 0, 0, NULL) < 0 && errno != EINTR && errno != EAGAIN && errno != EBUSY) abort();
    clv_ring_reap(r);
  }
  clv_ring_reap(r);
  n = r->nouts;
  for (uint32_t i = 0; i < n; i++) clv_out_done(r, &r->outs[i]);
  r->nouts = 0;
}

/* turns `todo` and `dying` into submission entries */
static void clv_ring_build(clv_ring *r) {
  if (!r->wake_armed) {
    r->wake_armed = 1;
    clv_sq_poll(r, r->wake_fd, POLLIN | EPOLLET, true, clv_ud(UT_WAKE, 0, 0));
  }
  if (r->ndying) clv_ring_hangup(r);
  for (uint32_t i = 0; i < r->ndying; i++) {
    clv_dying d = r->dying[i]; /* a copy: a completion may grow the list */
    for (uint32_t k = 0; k < d.narmed; k++) clv_sq_cancel(r, d.armed[k]);
    if (d.tx) clv_sq_send(r, d.fd, 0, d.tx, true, false);
    else clv_sq_close(r, d.fd);
  }
  r->ndying = 0;
  for (uint32_t n = r->todo.n; n > 0; n--) {
    uint32_t fd = clv_fdq_pop(&r->todo);
    clv_usock *s = clv_usock_at(fd, false);
    if (atomic_load_explicit(&s->r, memory_order_relaxed) != r || !(s->fl & US_TODO)) continue;
    s->fl &= ~(uint32_t)US_TODO;
    clv_sq_socket(r, s, fd);
  }
  atomic_store_explicit(r->sq_tail, r->tail, memory_order_release);
}

/* ---- completion: the owner, the lock held ---- */

static void clv_aq_push(clv_usock *s, int fd) {
  if (s->aq_n == s->aq_cap) {
    uint32_t c = s->aq_cap ? s->aq_cap * 2 : 64;
    int *v = malloc(c * sizeof *v);
    if (!v) { close(fd); return; }
    for (uint32_t i = 0; i < s->aq_n; i++) v[i] = s->aq[(s->aq_head + i) & (s->aq_cap - 1)];
    free(s->aq);
    s->aq = v; s->aq_cap = c; s->aq_head = 0;
  }
  s->aq[(s->aq_head + s->aq_n++) & (s->aq_cap - 1)] = fd;
}

static void clv_cqe(clv_ring *r, uint64_t ud, int32_t res, uint32_t flags) {
  uint32_t tag = ud & 7, fd = (uint32_t)ud >> 3, gen = (uint32_t)(ud >> 32);
  if (tag == UT_IGNORE) return;
  if (tag == UT_WAKE) { if (!(flags & IORING_CQE_F_MORE)) r->wake_armed = 0; return; }
  if (tag == UT_SEND) {
    if (fd < r->nouts) { r->outs[fd].failed = 1; r->outs[fd].res = res; }
    return;
  }
  if (tag == UT_LINGER) {
    clv_dying *d = &r->linger[fd];
    if (d->fd >= 0) {
      r->dying = clv_grow(r->dying, r->ndying, &r->capdying, sizeof *r->dying);
      r->dying[r->ndying++] = (clv_dying){.fd = d->fd, .tx = d->tx, .hang = d->hang};
      d->fd = -1;
    }
    return;
  }
  clv_usock *s = clv_usock_at(fd, false);
  bool live = s && atomic_load_explicit(&s->r, memory_order_relaxed) == r && s->gen == gen;
  if (tag == UT_RECV) {
    if (!(flags & IORING_CQE_F_MORE)) r->narmed--;
    uint32_t bid = flags >> IORING_CQE_BUFFER_SHIFT;
    if (flags & IORING_CQE_F_BUFFER) {
      r->held++;
      if (!live || res <= 0) clv_buf_back(r, bid);
    }
    if (!live) return;
    if (res > 0) {
      r->rx_len[bid] = (uint32_t)res;
      if (s->rx_n++) r->rx_next[s->rx_tail] = (uint16_t)bid;
      else { s->rx_head = (uint16_t)bid; s->rx_off = 0; }
      s->rx_tail = (uint16_t)bid;
      if (s->rx_n >= CLV_RX_HOLD) clv_todo(r, s, fd);
    } else if (res == 0) s->fl |= US_EOF;
    else if (res == -ENOBUFS) { if (r->held == r->provided && !clv_buf_more(r)) s->fl |= US_DIRECT; }
    else if (res != -ECANCELED && res != -EINTR && res != -EAGAIN) s->fl |= US_ERR;
    if (!(flags & IORING_CQE_F_MORE)) { s->fl &= ~(uint32_t)(US_ARMED | US_CANCEL); clv_todo(r, s, fd); }
    if (res >= 0 || (s->fl & US_ERR)) clv_ready(r, s, fd);
    return;
  }
  if (tag == UT_ACCEPT) {
    if (!live) { if (res >= 0) close(res); return; }
    if (res >= 0) {
      clv_aq_push(s, res);
      if (s->aq_n >= CLV_AQ_HOLD) clv_todo(r, s, fd);
    } else if (res != -ECANCELED && res != -EINTR && res != -EAGAIN && res != -ECONNABORTED && res != -EPROTO)
      s->fl |= US_DIRECT | US_IN; /* out of descriptors, say: `accept` calls the kernel and answers */
    if (!(flags & IORING_CQE_F_MORE)) { s->fl &= ~(uint32_t)(US_ARMED | US_CANCEL); clv_todo(r, s, fd); }
    clv_ready(r, s, fd);
    return;
  }
  if (!live) return;
  if (tag == UT_PIN) {
    if (s->fl & US_UDP) {
      if (res > 0) s->fl |= (res & (POLLIN | POLLERR) ? US_IN : 0) | (res & POLLOUT ? US_OUT : 0);
      if (!(flags & IORING_CQE_F_MORE)) s->fl &= ~(uint32_t)US_ARMED;
      if (res == -ECANCELED) clv_todo(r, s, fd);
    } else s->fl = (s->fl & ~(uint32_t)US_PIN) | US_IN;
    clv_ready(r, s, fd);
    return;
  }
  /* UT_POUT */
  if ((s->fl & US_CONN) && res > 0 && (res & POLLERR)) s->fl |= US_ERR;
  s->fl &= ~(uint32_t)(US_POUT | US_BLOCK | US_CONN);
  clv_todo(r, s, fd);
  clv_ready(r, s, fd);
}

static void clv_out_done(clv_ring *r, clv_out *o) {
  clv_tx *t = o->tx;
  bool again = false;
  if (o->failed) {
    if (o->res > 0) t->off += (uint32_t)o->res;
    again = o->res >= 0 || o->res == -EAGAIN || o->res == -EINTR || o->res == -ENOBUFS || o->res == -ENOMEM;
    again = again && t->off < t->len;
  }
  if (o->linger) {
    if (!again) {
      clv_tx_free(r, t);
      if (o->hang) { shutdown(o->fd, SHUT_RDWR); clv_sq_close(r, o->fd); }
      else if (o->failed) close(o->fd); /* the linked CLOSE did not run */
      return;
    }
    uint32_t i = 0;
    while (i < r->nlinger && r->linger[i].fd >= 0) i++;
    if (i == r->nlinger) {
      clv_dying *v = realloc(r->linger, (i + 1) * 2 * sizeof *v);
      if (!v) abort();
      for (uint32_t k = i; k < (i + 1) * 2; k++) v[k].fd = -1;
      r->linger = v;
      r->nlinger = (i + 1) * 2;
    }
    r->linger[i] = (clv_dying){.fd = o->fd, .tx = t, .hang = o->hang};
    clv_sq_poll(r, o->fd, POLLOUT, false, clv_ud(UT_LINGER, i, 0));
    return;
  }
  /* US_SENT kept the socket attached, whatever other threads did meanwhile */
  clv_usock *s = clv_usock_at((uint32_t)o->fd, false);
  s->fl &= ~(uint32_t)US_SENT;
  if (again) {
    s->tx = clv_tx_join(r, t, s->tx);
    s->fl |= US_BLOCK;
  } else {
    clv_tx_free(r, t);
    if (o->failed && o->res < 0) {
      s->fl |= US_ERR;
      if (s->tx) { clv_tx_free(r, s->tx); s->tx = NULL; }
      clv_ready(r, s, (uint32_t)o->fd);
    }
  }
  if (s->fl & US_STALL) {
    s->fl &= ~(uint32_t)US_STALL;
    if (!again) clv_ready(r, s, (uint32_t)o->fd); /* else it is blocked now, and POLLOUT reports it */
  }
  if (s->fl & US_CLOSE) { clv_usock_detach(r, s, (uint32_t)o->fd); return; }
  if (s->tx) clv_todo(r, s, (uint32_t)o->fd);
  else if (s->fl & US_SHUT) { s->fl &= ~(uint32_t)US_SHUT; shutdown(o->fd, SHUT_WR); }
}

static void clv_ring_reap(clv_ring *r) {
  for (;;) {
    uint32_t head = atomic_load_explicit(r->cq_head, memory_order_relaxed);
    uint32_t tail = atomic_load_explicit(r->cq_tail, memory_order_acquire);
    for (; head != tail; head++) {
      struct io_uring_cqe *c = &r->cqes[head & r->cq_mask];
      clv_cqe(r, c->user_data, c->res, c->flags);
    }
    atomic_store_explicit(r->cq_head, head, memory_order_release);
    if (!(atomic_load_explicit(r->sq_flags, memory_order_acquire) & IORING_SQ_CQ_OVERFLOW)) break;
    clv_ring_enter(r, 0, 0, IORING_ENTER_GETEVENTS, NULL);
  }
  /* the next burst may be larger than this one */
  if (r->held > r->provided / 2) clv_buf_more(r);
}

static int clv_ring_turn_once(clv_ring *r, uint64_t ns) {
  if (r->dead) return EBADF;
  if (!r->enabled) {
    if (syscall(__NR_io_uring_register, r->fd, IORING_REGISTER_ENABLE_RINGS, NULL, 0) != 0) return errno;
    r->owner = pthread_self();
    r->enabled = 1;
  }
  if (!clv_ring_mine(r)) {
    static _Atomic int said;
    if (!atomic_exchange(&said, 1))
      fputs("clever: CLEVER_NET_POLLER=uring: a poller belongs to the thread that first waited on it; "
            "this program waits from another one and needs the epoll poller\n", stderr);
    return EEXIST;
  }
  clv_ring_build(r);
  int err = 0;
  for (bool first = true; first || clv_sq_pending(r); first = false) {
    uint32_t submit = clv_sq_pending(r);
    if (atomic_load_explicit(r->cq_head, memory_order_relaxed) != atomic_load_explicit(r->cq_tail, memory_order_acquire)) ns = 0;
    if (submit || ns || (atomic_load_explicit(r->sq_flags, memory_order_acquire) & (IORING_SQ_TASKRUN | IORING_SQ_CQ_OVERFLOW))) {
      struct __kernel_timespec ts = {(long long)(ns / 1000000000u), (long long)(ns % 1000000000u)};
      r->inside = 1;
      pthread_mutex_unlock(&r->mu);
      int k = clv_ring_enter(r, submit, ns ? 1 : 0, IORING_ENTER_GETEVENTS, ns && ns != UINT64_MAX ? &ts : NULL);
      err = k < 0 && errno != ETIME && errno != EAGAIN && errno != EBUSY ? errno : 0;
      pthread_mutex_lock(&r->mu);
      r->inside = 0;
    }
    clv_ring_reap(r);
    if (err && err != EINTR) break;
    ns = 0;
  }
  if (err && clv_sq_pending(r)) return err; /* the ring itself is broken: nothing was sent */
  /* everything was consumed, so an output without a completion is with the kernel */
  uint32_t n = r->nouts;
  for (uint32_t i = 0; i < n; i++) clv_out_done(r, &r->outs[i]);
  r->nouts = 0;
  return err;
}
static int clv_ring_finish(clv_ring *r);
/* One system call: submits what is queued and waits up to `ns` for a completion (0: does not
 * wait; UINT64_MAX: no limit). 0, or an errno. The lock is not held while it waits: a thread
 * that closes the poller meanwhile leaves that to this one, which uses the ring's memory. */
static int clv_ring_turn(clv_ring *r, uint64_t ns) {
  int err = clv_ring_turn_once(r, ns);
  if (!r->closing) return err;
  r->closing = 0;
  (void)clv_ring_finish(r);
  return EBADF;
}

static uint64_t clv_ring_now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}
/* how long a peer that reads nothing holds the end of a poller or of the program */
#define CLV_DRAIN_NS 1000000000u
/* sends `t` until `end`; true: all of it went */
static bool clv_tx_drain(int fd, clv_tx *t, uint64_t end) {
  while (t && t->off < t->len) {
    ssize_t k = send(fd, t->data + t->off, t->len - t->off, MSG_NOSIGNAL | MSG_DONTWAIT);
    uint64_t now = clv_ring_now();
    if (k > 0) t->off += (uint32_t)k;
    else if (k < 0 && errno == EINTR) continue;
    else if (errno != EAGAIN || now >= end) return false;
    else { struct pollfd pf = {fd, POLLOUT, 0}; poll(&pf, 1, (int)((end - now) / 1000000) + 1); }
  }
  return true;
}
/* Closes a socket after its output (NULL: none), which no ring will send any more. What the peer
 * does not take in time is lost: the connection is reset, so that it does not look complete. */
static void clv_close_after(clv_ring *r, int fd, clv_tx *t, uint64_t end) {
  if (t) {
    if (!clv_tx_drain(fd, t, end)) {
      struct linger now = {1, 0};
      setsockopt(fd, SOL_SOCKET, SO_LINGER, &now, sizeof now);
    }
    clv_tx_free(r, t);
  }
  close(fd);
}

/* ---- sockets ---- */

/* `s` leaves its ring for good and its descriptor is closed, after its output */
static void clv_usock_detach(clv_ring *r, clv_usock *s, uint32_t fd) {
  uint32_t f = s->fl;
  clv_dying d = {.fd = (int)fd, .tx = s->tx, .stream = !(f & (US_UDP | US_LISTEN))};
  if (f & US_ARMED) d.armed[d.narmed++] = clv_ud(f & US_UDP ? UT_PIN : f & US_LISTEN ? UT_ACCEPT : UT_RECV, fd, s->gen);
  if (f & US_PIN) d.armed[d.narmed++] = clv_ud(UT_PIN, fd, s->gen);
  if (f & US_POUT) d.armed[d.narmed++] = clv_ud(UT_POUT, fd, s->gen);
  if (d.tx && (f & US_ERR)) { clv_tx_free(r, d.tx); d.tx = NULL; }
  for (; s->rx_n; s->rx_n--) {
    uint32_t bid = s->rx_head;
    s->rx_head = r->rx_next[bid];
    clv_buf_back(r, bid);
  }
  for (; s->aq_n; s->aq_n--) close(s->aq[s->aq_head++ & (s->aq_cap - 1)]);
  free(s->aq);
  s->aq = NULL; s->aq_cap = s->aq_head = 0;
  s->tx = NULL;
  s->fl = 0;
  s->gen++;
  atomic_store_explicit(&s->r, NULL, memory_order_release);
  if (r->dead || (!d.tx && !d.narmed)) {
    clv_close_after(r, d.fd, d.tx, clv_ring_now() + CLV_DRAIN_NS);
    return;
  }
  r->dying = clv_grow(r->dying, r->ndying, &r->capdying, sizeof *r->dying);
  r->dying[r->ndying++] = d;
}

static bool clv_ring_watch(uint64_t p, uint64_t h, uint64_t interest, uint16_t state) {
  clv_ring *r = NULL;
  uint32_t fd = (uint32_t)(h - 1);
  if (!clv_usock_lock(p, &r)) return false;
  clv_usock *s = clv_usock_at(fd, true);
  if (!s || r->dead) { clv_ring_unlock(r, false); return false; }
  clv_ring *at = NULL;
  uint32_t kind = state & CLV_FD_KIND_MASK;
  if (!(state & CLV_FD_RING)) {
    if (!(interest & 3)) { clv_ring_unlock(r, false); return true; }
    if (!atomic_compare_exchange_strong_explicit(&s->r, &at, r, memory_order_acq_rel, memory_order_acquire)) {
      clv_ring_unlock(r, false);
      return false;
    }
    s->fl = (kind == 2 ? US_LISTEN : 0) | (kind == 4 ? US_UDP : 0) | (state & CLV_FD_CONNECTING ? US_CONN : 0);
    if (fd > r->maxfd) r->maxfd = fd;
    sysio_changeFlags(h, CLV_FD_RING, true);
  } else if (atomic_load_explicit(&s->r, memory_order_acquire) != r) { clv_ring_unlock(r, false); return false; }
  /* a datagram socket's poll names the old interest */
  if ((s->fl & US_UDP) && (s->fl & US_ARMED) && (s->fl & 7) != interest) s->fl |= US_CANCEL;
  s->fl = (s->fl & ~7u) | (uint32_t)interest;
  clv_todo(r, s, fd);
  clv_ready(r, s, fd);
  clv_ring_unlock(r, true);
  return true;
}

/* false: the kernel is to be asked (nothing of this socket is in its hands) */
/* A socket whose poller was closed stays with that ring while the ring holds bytes of it; then
 * it is an unwatched socket again, which another poller may take. */
static bool clv_usock_release(clv_ring *r, clv_usock *s, uint32_t fd) {
  if (!r->dead || s->rx_n || s->aq_n || s->tx || (s->fl & US_SENT)) return false;
  free(s->aq);
  s->aq = NULL; s->aq_cap = 0; s->fl = 0; s->gen++;
  sysio_changeFlags((uint64_t)fd + 1, CLV_FD_RING, false);
  atomic_store_explicit(&s->r, NULL, memory_order_release);
  return true;
}
static bool clv_ring_accept(uint64_t l, uint64_t *out) {
  clv_ring *r;
  clv_usock *s = clv_usock_lock(l, &r);
  if (!s) return false;
  int fd = -1;
  bool ask = false;
  if (s->aq_n) {
    fd = s->aq[s->aq_head];
    s->aq_head = (s->aq_head + 1) & (s->aq_cap - 1);
    s->aq_n--;
  } else if (!(s->fl & US_ARMED)) {
    s->fl &= ~(uint32_t)(US_DIRECT | US_IN);
    ask = true;
  }
  if (!(s->fl & US_ARMED) && s->aq_n < CLV_AQ_HOLD / 2) clv_todo(r, s, (uint32_t)(l - 1));
  if (r->dead) (void)clv_usock_release(r, s, (uint32_t)(l - 1));
  clv_ring_unlock(r, true);
  if (ask) return false;
  /* the listener gave it TCP_NODELAY, accept_flags the rest */
  if (fd < 0) *out = CLV_AGAIN;
  else if (clv_net_track_fd(fd, 1u | CLV_FD_NONBLOCK | CLV_FD_NODELAY)) *out = (uint64_t)fd + 1;
  else { close(fd); *out = 0; }
  return true;
}

static uint64_t clv_ring_recv(clv_ring *r, clv_usock *s, uint64_t h, uint8_t *p, uint64_t n) {
  uint64_t done = 0, res;
  uint32_t fd = (uint32_t)(h - 1);
  while (s->rx_n && done < n) {
    uint32_t bid = s->rx_head, k = r->rx_len[bid] - s->rx_off;
    if (k > n - done) k = (uint32_t)(n - done);
    memcpy(p + done, r->bufs + (size_t)bid * r->bufsz + s->rx_off, k);
    done += k;
    s->rx_off += k;
    if (s->rx_off == r->rx_len[bid]) {
      s->rx_head = r->rx_next[bid];
      s->rx_off = 0;
      s->rx_n--;
      clv_buf_back(r, bid);
    }
  }
  if (done || !n) res = done;
  else if (s->fl & US_ERR) res = CLV_FAIL;
  else if (s->fl & US_EOF) res = 0;
  else if (s->fl & US_ARMED) res = CLV_AGAIN;
  else {
    ssize_t k = recv((int)fd, p, n, MSG_DONTWAIT);
    res = k >= 0 ? (uint64_t)k : errno == EINTR ? CLV_FAIL - 2 : errno == EAGAIN ? CLV_AGAIN : CLV_FAIL;
    if (k == 0) s->fl |= US_EOF;
    if (k < 0 || (uint64_t)k < n) s->fl &= ~(uint32_t)US_IN;
    if (r->held < r->provided - r->provided / 4) s->fl &= ~(uint32_t)US_DIRECT;
  }
  if (!(s->fl & (US_ARMED | US_EOF)) && s->rx_n < CLV_RX_HOLD / 2) clv_todo(r, s, fd);
  if (r->dead) (void)clv_usock_release(r, s, fd);
  return res;
}

static uint64_t clv_ring_blocked(clv_ring *r, clv_usock *s, uint32_t fd) {
  s->fl |= US_BLOCK;
  clv_todo(r, s, fd);
  return CLV_AGAIN;
}
/* the queued output and `a`, `b` in one system call: how many of the latter's bytes went */
static uint64_t clv_ring_direct(clv_ring *r, clv_usock *s, uint32_t fd, uint8_t *a, uint64_t an, uint8_t *b, uint64_t bn) {
  clv_tx *t = s->tx;
  uint64_t q = t ? t->len - t->off : 0;
  struct iovec v[3] = {{t ? t->data + t->off : NULL, q}, {a, an}, {b, bn}};
  struct msghdr m = {.msg_iov = v, .msg_iovlen = 3};
  ssize_t k = sendmsg((int)fd, &m, MSG_NOSIGNAL | MSG_DONTWAIT);
  if (k < 0) {
    if (errno == EAGAIN) return clv_ring_blocked(r, s, fd);
    if (errno == EINTR) return CLV_FAIL - 2;
    s->fl |= US_ERR;
    clv_ready(r, s, fd);
    return CLV_FAIL;
  }
  if ((uint64_t)k < q) { t->off += (uint32_t)k; return clv_ring_blocked(r, s, fd); }
  if (t) { clv_tx_free(r, t); s->tx = NULL; }
  k -= (ssize_t)q;
  if ((uint64_t)k < an + bn) clv_ring_blocked(r, s, fd);
  if (r->dead) (void)clv_usock_release(r, s, fd);
  return k == 0 && an + bn ? CLV_AGAIN : (uint64_t)k;
}
static uint64_t clv_ring_send(clv_ring *r, clv_usock *s, uint64_t h, uint8_t *a, uint64_t an, uint8_t *b, uint64_t bn) {
  uint32_t fd = (uint32_t)(h - 1);
  uint64_t n = an + bn;
  if (s->fl & (US_ERR | US_SHUT)) return CLV_FAIL;
  if (!n) return 0;
  if (s->fl & (US_BLOCK | US_CONN)) return CLV_AGAIN;
  if (n <= CLV_TX_BIG && !r->dead && r->ntx >= CLV_TX_BATCH && clv_ring_mine(r)) {
    (void)clv_ring_turn(r, 0); /* which lets go of the lock */
    if (atomic_load_explicit(&s->r, memory_order_relaxed) != r) return CLV_FAIL;
    if (s->fl & US_ERR) return CLV_FAIL;
    if (s->fl & US_BLOCK) return CLV_AGAIN;
  }
  clv_tx *t = s->tx;
  uint64_t have = t ? t->len : 0;
  if (n + have > CLV_TX_BIG || r->dead || (r->ntx >= CLV_TX_BATCH && !t)) {
    if (s->fl & US_SENT) { s->fl |= US_STALL; return CLV_AGAIN; }
    return clv_ring_direct(r, s, fd, a, an, b, bn);
  }
  if (!t || t->cap < have + n) {
    clv_tx *w = clv_tx_new(r, have + n);
    if (!w) return CLV_FAIL;
    if (t) {
      memcpy(w->data, t->data, have);
      w->off = t->off; w->len = t->len;
      clv_tx_free(r, t);
    }
    s->tx = t = w;
  }
  memcpy(t->data + t->len, a, an);
  if (bn) memcpy(t->data + t->len + an, b, bn);
  t->len += (uint32_t)n;
  clv_todo(r, s, fd);
  return n;
}
/* before a call that writes to the socket itself: 0 once nothing of it is queued */
static uint64_t clv_ring_flush(clv_ring *r, clv_usock *s, uint32_t fd) {
  if (s->fl & US_ERR) return CLV_FAIL;
  if (s->fl & (US_BLOCK | US_SENT | US_CONN)) return CLV_AGAIN;
  return s->tx ? clv_ring_direct(r, s, fd, NULL, 0, NULL, 0) : 0;
}

static uint32_t clv_usock_events(clv_usock *s) {
  uint32_t f = s->fl, ev = 0;
  if (!(f & 3)) return 0;
  if ((f & US_RD) && (s->rx_n || s->aq_n || (f & (US_IN | US_EOF | US_ERR)))) ev |= EPOLLIN;
  if ((f & US_WR) && (f & US_UDP ? f & US_OUT : !(f & (US_BLOCK | US_CONN)))) ev |= EPOLLOUT;
  if ((f & US_EOF) && (f & US_RD)) ev |= EPOLLRDHUP;
  if (f & US_ERR) ev |= EPOLLERR;
  return ev;
}
static uint64_t clv_ring_collect(clv_ring *r, struct epoll_event *out, uint64_t cap) {
  uint64_t k = 0;
  for (uint32_t n = r->ready.n; n > 0 && k < cap; n--) {
    uint32_t fd = clv_fdq_pop(&r->ready);
    clv_usock *s = clv_usock_at(fd, false);
    if (atomic_load_explicit(&s->r, memory_order_relaxed) != r || !(s->fl & US_READY)) continue;
    s->fl &= ~(uint32_t)US_READY;
    uint32_t ev = clv_usock_events(s);
    if (!ev) continue;
    out[k].events = ev;
    out[k++].data.u64 = (uint64_t)fd + 1;
    if (s->fl & US_UDP) {
      s->fl &= ~(uint32_t)(US_IN | US_OUT);
      clv_todo(r, s, fd);
    } else if (!(s->fl & US_ET)) clv_ready(r, s, fd); /* reported again while it holds */
  }
  return k;
}
/* drops what is no longer ready, so that `wait` does not ask twice */
static bool clv_ring_any(clv_ring *r) {
  while (r->ready.n) {
    uint32_t fd = r->ready.v[r->ready.head];
    clv_usock *s = clv_usock_at(fd, false);
    if (atomic_load_explicit(&s->r, memory_order_relaxed) == r && (s->fl & US_READY)) {
      if (clv_usock_events(s)) return true;
      s->fl &= ~(uint32_t)US_READY;
    }
    clv_fdq_pop(&r->ready);
  }
  return false;
}

static uint64_t clv_ring_wait(uint64_t p, uint8_t *buf, uint64_t cap, uint64_t ms) {
  clv_ring *r;
  if (!clv_usock_lock(p, &r)) return CLV_FAIL;
  uint64_t ns = ms == CLV_FAIL ? UINT64_MAX : ms * 1000000u, end = ns && ns != UINT64_MAX ? clv_ring_now() + ns : 0, k;
  for (;;) {
    int err = clv_ring_turn(r, clv_ring_any(r) ? 0 : ns);
    if (r->dead) { k = CLV_FAIL; break; }
    k = clv_ring_collect(r, (struct epoll_event *)buf, cap);
    if (k || !ns) break;
    if (err) { k = err == EINTR ? CLV_FAIL - 2 : CLV_FAIL; break; }
    if (end) {
      uint64_t now = clv_ring_now();
      ns = now < end ? end - now : 0;
      if (!ns) break;
    }
  }
  clv_ring_unlock(r, false);
  return k;
}
/* poll(2) for one watched socket: its bytes may be here rather than in the kernel */
static bool clv_ring_poll(uint64_t fd, bool writing, uint64_t ms, uint64_t *out) {
  clv_ring *r;
  uint64_t end = ms == CLV_FAIL ? UINT64_MAX : clv_ring_now() + ms * 1000000u;
  for (;;) {
    clv_usock *s = clv_usock_lock(fd + 1, &r);
    if (!s || r->dead) { if (s) clv_ring_unlock(r, false); return false; }
    bool ok = writing ? !(s->fl & (US_BLOCK | US_CONN)) : s->rx_n || s->aq_n || (s->fl & (US_IN | US_EOF | US_ERR));
    uint64_t now = clv_ring_now();
    if (ok || now >= end) { clv_ring_unlock(r, false); *out = ok; return true; }
    s->fl |= US_RD;
    clv_todo(r, s, (uint32_t)fd);
    int err = 0;
    bool mine = !r->enabled || clv_ring_mine(r);
    if (mine) err = clv_ring_turn(r, end == UINT64_MAX ? end : end - now);
    bool dropped = r->dead; /* the poller was closed, not the socket: poll(2) is asked instead */
    clv_ring_unlock(r, !mine);
    if (err && !dropped) { *out = err == EINTR ? CLV_FAIL - 2 : CLV_FAIL; return true; }
    if (!mine) { struct timespec nap = {0, 200000}; nanosleep(&nap, NULL); }
  }
}

/* ---- the ring ---- */

/* what `send` and `close` queued and no `wait` followed */
static void clv_rings_exit(void) {
  for (clv_ring *r = atomic_load_explicit(&clv_rings, memory_order_acquire); r; r = r->next) {
    if (pthread_mutex_trylock(&r->mu) != 0) continue;
    uint64_t end = clv_ring_now() + CLV_DRAIN_NS;
    for (uint32_t i = 0, n = r->ndying + r->nlinger; r->ntx && i < n + r->maxfd + 1; i++) {
      clv_tx *t = NULL;
      int fd = -1;
      if (i < n) {
        clv_dying *d = i < r->ndying ? &r->dying[i] : &r->linger[i - r->ndying];
        if (d->fd >= 0) { fd = d->fd; t = d->tx; }
      } else {
        clv_usock *s = clv_usock_at(i - n, false);
        if (s && atomic_load_explicit(&s->r, memory_order_relaxed) == r && !(s->fl & US_SENT)) { fd = (int)(i - n); t = s->tx; }
      }
      (void)clv_tx_drain(fd, t, end);
    }
    r->ndying = r->nlinger = 0;
    pthread_mutex_unlock(&r->mu);
  }
}
static pthread_once_t clv_rings_once = PTHREAD_ONCE_INIT;
static void clv_rings_init(void) { atexit(clv_rings_exit); }

static uint32_t clv_ring_setting(const char *name, uint32_t dflt, uint32_t lo, uint32_t hi) {
  uint64_t v = dflt;
  clv_io_env(name, &v);
  uint32_t x = lo;
  while (x < v && x < hi) x *= 2;
  return x;
}
static void clv_ring_unmap(clv_ring *r) {
  if (r->sqes) munmap(r->sqes, (r->sq_mask + 1) * sizeof *r->sqes);
  if (r->sq_map) munmap(r->sq_map, r->sq_len);
  if (r->bufs) munmap(r->bufs, (size_t)r->nbufs * r->bufsz);
  if (r->br) munmap(r->br, r->nbufs * sizeof(struct io_uring_buf));
  r->sqes = NULL; r->sq_map = NULL; r->bufs = NULL; r->br = NULL;
}
static void *clv_ring_map(size_t n, int fd, off_t at) {
  void *p = fd < 0 ? mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0)
                   : mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_POPULATE, fd, at);
  return p == MAP_FAILED ? NULL : p;
}
/* a ring poller's handle, or 0: use epoll */
static uint64_t clv_ring_new(void) {
#ifdef CLV_FD_TASKS
  /* Tasks of this program park on descriptors, in an epoll set of the task runtime. That set
   * never hears of a DEFER_TASKRUN ring whose work is still deferred, nor of bytes a RECV took
   * from a watched socket; and a parked task may resume on a thread the ring refuses. */
  return 0;
#endif
  const char *want = getenv("CLEVER_NET_POLLER");
  if (!want || strcmp(want, "uring") != 0) return 0;
  struct io_uring_params p = {0};
  p.flags = IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN | IORING_SETUP_COOP_TASKRUN | IORING_SETUP_TASKRUN_FLAG |
            IORING_SETUP_R_DISABLED | IORING_SETUP_SUBMIT_ALL | IORING_SETUP_CQSIZE | IORING_SETUP_CLAMP;
  p.cq_entries = CLV_CQ;
  int fd = (int)syscall(__NR_io_uring_setup, CLV_SQ, &p);
  if (fd < 0) return 0;
  uint32_t need = IORING_FEAT_SINGLE_MMAP | IORING_FEAT_NODROP | IORING_FEAT_EXT_ARG | IORING_FEAT_CQE_SKIP;
  clv_ring *r = (p.features & need) == need ? calloc(1, sizeof *r) : NULL;
  if (!r) { close(fd); return 0; }
  pthread_mutex_init(&r->mu, NULL);
  r->fd = fd;
  r->nbufs = clv_ring_setting("CLEVER_NET_BUFS", 4096, 256, 32768);
  r->bufsz = clv_ring_setting("CLEVER_NET_BUF_SIZE", 4096, 1024, 65536);
  size_t sq = p.sq_off.array + p.sq_entries * sizeof(uint32_t), cq = p.cq_off.cqes + p.cq_entries * sizeof(struct io_uring_cqe);
  r->sq_len = sq > cq ? sq : cq;
  r->sq_mask = p.sq_entries - 1;
  r->cq_mask = p.cq_entries - 1;
  uint8_t *m = r->sq_map = clv_ring_map(r->sq_len, fd, IORING_OFF_SQ_RING);
  r->sqes = clv_ring_map(p.sq_entries * sizeof *r->sqes, fd, IORING_OFF_SQES);
  r->br = clv_ring_map(r->nbufs * sizeof(struct io_uring_buf), -1, 0);
  r->bufs = clv_ring_map((size_t)r->nbufs * r->bufsz, -1, 0);
  r->rx_next = malloc(r->nbufs * sizeof *r->rx_next);
  r->rx_len = malloc(r->nbufs * sizeof *r->rx_len);
  r->wake_fd = (int)syscall(__NR_eventfd2, 0, O_NONBLOCK | O_CLOEXEC);
  struct io_uring_buf_reg reg = {.ring_addr = (uint64_t)(uintptr_t)r->br, .ring_entries = r->nbufs};
  clv_usock *s = clv_usock_at((uint32_t)fd, true);
  if (!m || !r->sqes || !r->br || !r->bufs || !r->rx_next || !r->rx_len || r->wake_fd < 0 || !s ||
      syscall(__NR_io_uring_register, fd, IORING_REGISTER_PBUF_RING, &reg, 1) != 0 ||
      !clv_net_track_fd(fd, 3u | CLV_FD_RING)) {
    if (r->wake_fd >= 0) close(r->wake_fd);
    close(fd);
    clv_ring_unmap(r);
    free(r->rx_next);
    free(r->rx_len);
    free(r);
    return 0;
  }
  r->sq_head = (_Atomic uint32_t *)(m + p.sq_off.head);
  r->sq_tail = (_Atomic uint32_t *)(m + p.sq_off.tail);
  r->sq_flags = (_Atomic uint32_t *)(m + p.sq_off.flags);
  r->cq_head = (_Atomic uint32_t *)(m + p.cq_off.head);
  r->cq_tail = (_Atomic uint32_t *)(m + p.cq_off.tail);
  r->cqes = (struct io_uring_cqe *)(m + p.cq_off.cqes);
  uint32_t *array = (uint32_t *)(m + p.sq_off.array);
  for (uint32_t i = 0; i < p.sq_entries; i++) array[i] = i;
  clv_buf_more(r);
  s->fl = 0;
  atomic_store_explicit(&s->r, r, memory_order_release);
  pthread_once(&clv_rings_once, clv_rings_init);
  r->next = atomic_load_explicit(&clv_rings, memory_order_relaxed);
  while (!atomic_compare_exchange_weak_explicit(&clv_rings, &r->next, r, memory_order_release, memory_order_relaxed)) {}
  return (uint64_t)fd + 1;
}
/* Closing the poller. Its sockets stay open; one with unread bytes still gives them. The ring's
 * record stays (another thread may be about to lock it), its memory goes unless it is needed. */
static uint64_t clv_ring_drop(uint64_t p) {
  clv_ring *r;
  if (!clv_usock_lock(p, &r)) return CLV_FAIL;
  if (r->closing || r->dead) { pthread_mutex_unlock(&r->mu); return CLV_FAIL; } /* by another thread */
  int k = 0;
  if (!r->inside) k = clv_ring_finish(r);
  else {
    /* the owner is waiting in the kernel, on memory that must stay until it is back */
    uint64_t one = 1;
    ssize_t w = write(r->wake_fd, &one, 8);
    (void)w;
    r->closing = 1;
    while (!r->dead) {
      struct timespec nap = {0, 200000};
      pthread_mutex_unlock(&r->mu);
      nanosleep(&nap, NULL);
      pthread_mutex_lock(&r->mu);
    }
  }
  pthread_mutex_unlock(&r->mu);
  return k == 0 ? 0 : CLV_FAIL;
}
/* with the lock held and no thread inside io_uring_enter */
static int clv_ring_finish(clv_ring *r) {
  clv_usock *me = clv_usock_at((uint32_t)r->fd, false);
  if (clv_ring_mine(r)) (void)clv_ring_turn_once(r, 0);
  r->dead = 1;
  uint64_t end = clv_ring_now() + CLV_DRAIN_NS;
  bool keep = false;
  for (uint32_t fd = 0; fd <= r->maxfd; fd++) {
    clv_usock *s = clv_usock_at(fd, false);
    if (!s || s == me || atomic_load_explicit(&s->r, memory_order_relaxed) != r) continue;
    if ((s->fl & US_SHUT) && !(s->fl & (US_SENT | US_ERR)) && clv_tx_drain((int)fd, s->tx, end)) {
      /* nobody will be there to end the stream later */
      if (s->tx) { clv_tx_free(r, s->tx); s->tx = NULL; }
      s->fl &= ~(uint32_t)US_SHUT;
      shutdown((int)fd, SHUT_WR);
    }
    if (s->tx && !(s->fl & US_SENT)) (void)clv_ring_direct(r, s, fd, NULL, 0, NULL, 0);
    if (atomic_load_explicit(&s->r, memory_order_relaxed) != r) continue;
    s->fl &= ~(uint32_t)(US_ARMED | US_CANCEL | US_PIN | US_POUT | US_TODO | US_BLOCK);
    if (!clv_usock_release(r, s, fd)) keep = true;
  }
  for (uint32_t i = 0; i < r->ndying; i++) clv_close_after(r, r->dying[i].fd, r->dying[i].tx, end);
  r->ndying = 0;
  for (uint32_t i = 0; i < r->nlinger; i++)
    if (r->linger[i].fd >= 0) { clv_close_after(r, r->linger[i].fd, r->linger[i].tx, end); r->linger[i].fd = -1; }
  (void)clv_fdtbl_clear(clv_net_chunks, (uint64_t)r->fd + 1);
  atomic_store_explicit(&me->r, NULL, memory_order_release);
  int k = close(r->fd);
  close(r->wake_fd);
  if (!keep) clv_ring_unmap(r);
  return k;
}
/* the handle's state is cleared already, so only one caller gets here */
static bool clv_ring_close(uint64_t h) {
  uint32_t fd = (uint32_t)(h - 1);
  clv_usock *s = clv_usock_at(fd, false);
  clv_ring *r = s ? atomic_load_explicit(&s->r, memory_order_acquire) : NULL;
  if (!r) return false;
  pthread_mutex_lock(&r->mu);
  if (atomic_load_explicit(&s->r, memory_order_relaxed) != r) { pthread_mutex_unlock(&r->mu); return false; }
  if (s->fl & US_SENT) s->fl |= US_CLOSE;
  else clv_usock_detach(r, s, fd);
  clv_ring_unlock(r, true);
  return true;
}
#endif
