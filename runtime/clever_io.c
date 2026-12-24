/* Native ABI for the compiler-embedded lib/std/src/sys unit. For standalone C
 * builds, use the matching clever_sys.inc emitted by "clever runtime DIR".
 * Capability model layouts are defined in Clever/Prelude/io.clvr. */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
/* When clever_io.c is appended after generated C (which includes <stdint.h> under
 * -std=c11), glibc's <features.h> was already evaluated without _GNU_SOURCE. Re-evaluating
 * <features.h> here enables POSIX.1-2008/GNU declarations for the headers included below. */
#if defined(__GLIBC__) && defined(_FEATURES_H)
#undef _FEATURES_H
#include <features.h>
#endif
#endif
#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netdb.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
/* a <sys/mman.h> that the program's heap runtime included under -std=c11 left these out */
#if defined(__linux__) && !defined(MAP_ANON) && !defined(MAP_ANONYMOUS)
#include <linux/mman.h>
#endif
#if !defined(MAP_ANON)
#define MAP_ANON MAP_ANONYMOUS
#endif
#include <sys/random.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <sys/ioctl.h>
#include <sys/resource.h>
#include <sys/wait.h>
/* Under -std=c11 on Linux glibc, <stdlib.h> included earlier may hide waitpid macros. */
#ifndef WNOHANG
#define WNOHANG 1
#endif
#ifndef WIFSIGNALED
#define WIFSIGNALED(s) (((signed char)(((s) & 0x7f) + 1) >> 1) > 0)
#define WTERMSIG(s) ((s) & 0x7f)
#define WEXITSTATUS(s) (((s) & 0xff00) >> 8)
#endif
#include <termios.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/epoll.h>
#include <sys/sendfile.h>
#include <sys/syscall.h>
#else
#include <sys/event.h>
#endif
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#endif

/* clang lowers a checked 128-bit signed multiply (__builtin_mul_overflow on __int128) to a
   call of __muloti4, which compiler-rt has and libgcc, the default runtime library of clang
   on Linux, does not: a weak definition here links where the platform lacks one, and gives
   way to compiler-rt's where it is there. The result wraps; *overflow is set when the exact
   product does not fit. */
#if defined(__linux__) && defined(__clang__) && defined(__SIZEOF_INT128__)
__attribute__((weak)) __int128 __muloti4(__int128 a, __int128 b, int *overflow) {
  const __int128 min = (__int128)((unsigned __int128)1 << 127);
  const __int128 max = ~min;
  __int128 result = (__int128)((unsigned __int128)a * (unsigned __int128)b);
  *overflow = 0;
  if (a == min) { if (b != 0 && b != 1) *overflow = 1; return result; }
  if (b == min) { if (a != 0 && a != 1) *overflow = 1; return result; }
  __int128 sa = a >> 127, aa = (a ^ sa) - sa;
  __int128 sb = b >> 127, ab = (b ^ sb) - sb;
  if (aa < 2 || ab < 2) return result;
  if (sa == sb) { if (aa > max / ab) *overflow = 1; }
  else if (aa > min / -ab) *overflow = 1;
  return result;
}
#endif

static uint64_t clv_io_ld(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static char *clv_io_strdup(const char *s) {
  size_t len = strlen(s);
  char *copy = malloc(len + 1);
  if (copy) memcpy(copy, s, len + 1);
  return copy;
}

/* Errors of the standard streams and files (SPEC-v3 §4.4, "I/O errors"): the first error
 * number of standard input 0, output 1, error 2, and of a file operation that lost data 3;
 * and why the last read of standard input found nothing (0: its end). */
static _Atomic int clv_io_fault[4];
static int clv_io_ended;
static void clv_io_note(int k, int why) {
  int none = 0;
  atomic_compare_exchange_strong_explicit(&clv_io_fault[k], &none, why, memory_order_relaxed, memory_order_relaxed);
}
/* one transfer: macOS refuses 2 GiB and more, and a short one is always allowed */
#define CLV_IO_CHUNK ((uint64_t)1 << 30)
static size_t clv_io_chunk(uint64_t n) { return (size_t)(n < CLV_IO_CHUNK ? n : CLV_IO_CHUNK); }

#include "clever_sys.inc"

static bool sysabi_present(uint8_t *p) { return p != NULL; }
static void sysabi_copy(uint8_t *dst, uint8_t *src, uint64_t n) {
  if (n) memcpy(dst, src, n);
}

/* Use the descriptor for all console transfers. Mixing fread with read
 * strands read-ahead bytes, and a buffered fwrite can hide a pipe reply.
 * console.clvr retries interrupted calls and loops for exact reads. A descriptor that is
 * O_NONBLOCK, set by whoever shares it with this process, is waited for, then retried. */
static uint64_t sysabi_stdio(int fd, ssize_t count) {
  if (count >= 0) return (uint64_t)count;
  if (errno == EINTR) return UINT64_MAX - 2;
  if (errno == EAGAIN || errno == EWOULDBLOCK) {
    struct pollfd pf = {fd, fd == STDIN_FILENO ? POLLIN : POLLOUT, 0};
    int r = poll(&pf, 1, -1);
    if ((r > 0 && !(pf.revents & POLLNVAL)) || (r < 0 && errno == EINTR)) return UINT64_MAX - 2;
    errno = EAGAIN;
  }
  return UINT64_MAX;
}
static uint64_t sysabi_output(uint64_t stream, uint8_t *p, uint64_t n) {
  int fd = stream == 2 ? STDERR_FILENO : STDOUT_FILENO;
  uint64_t r = sysabi_stdio(fd, n ? write(fd, p, clv_io_chunk(n)) : write(fd, "\n", 1));
  if (r != 0 && r != UINT64_MAX) return r;
  clv_io_note(fd, r ? errno : EIO);
  return 0;
}
static uint64_t sysabi_input(uint8_t *p, uint64_t n) {
  uint64_t r = sysabi_stdio(STDIN_FILENO, read(STDIN_FILENO, p, clv_io_chunk(n)));
  clv_io_ended = r == UINT64_MAX ? errno : 0;
  if (!clv_io_ended) return r;
  clv_io_note(0, clv_io_ended);
  return 0;
}
static uint64_t sysabi_ended(void) { return (uint64_t)clv_io_ended; }
static uint64_t sysabi_fault(uint64_t k) {
  return (uint64_t)atomic_load_explicit(&clv_io_fault[k], memory_order_relaxed);
}
uint64_t clever_io_out_error(uint8_t *log) { return sysabi_fault(clv_io_ld(log) == 2 ? 2 : 1); }
void clever_io_print_u64(uint8_t *log, uint64_t x) {
  uint8_t buf[20];
  sysio_decimal(log, x, buf);
}
uint64_t clever_io_read_byte(uint8_t *log) {
  uint8_t b;
  return sysio_readByte(log, &b);
}

/* the terminal behind an output stream: rows << 32 | columns, or 0 when it is not a terminal */
uint64_t clever_io_term(uint8_t *log) {
  int fd = clv_io_ld(log) == 2 ? 2 : 1;
  if (!isatty(fd)) return 0;
  struct winsize ws;
  if (ioctl(fd, TIOCGWINSZ, &ws) != 0 || ws.ws_col == 0) return (24ull << 32) | 80u;
  return ((uint64_t)ws.ws_row << 32) | ws.ws_col;
}

/* standard input in raw mode (on != 0: no echo, no line editing, no signals from keys) or back
 * to how it was; the original mode is restored at exit. 0, or fsFail when it is not a terminal */
static struct termios clv_tty_orig;
static int clv_tty_saved;
static volatile sig_atomic_t clv_tty_raw;
static void clv_tty_restore(void) {
  if (clv_tty_saved) tcsetattr(0, TCSAFLUSH, &clv_tty_orig);
}

/* A trap (`__builtin_trap()`: SIGTRAP on arm64, SIGILL on x86-64) or a terminating signal
 * while standard input is raw. The handler restores the terminal: its original mode, and,
 * since raw mode is for full-screen programs, the main screen and a visible cursor. On a trap
 * it says so on standard error (the heap runtime marks a trap at its limit as out of memory).
 * Then the signal's default action: the exit status is unchanged. Only async-signal-safe
 * calls. Installed by an executable's `main` (clever c --exe), never in an embedder's
 * process. */
/* set by the heap runtime (clever_heap.h); weak there and here: one variable */
__attribute__((weak)) volatile int clv_trap_reason;
static void clv_io_say(const char *s) {
  size_t n = strlen(s);
  while (n > 0) {
    ssize_t r = write(2, s, n);
    if (r <= 0) return;
    s += r;
    n -= (size_t)r;
  }
}
static void sysabi_report(uint8_t *p, uint64_t n) {
  while (n > 0) {
    uint64_t r = sysabi_output(2, p, n);
    if (r == 0) return;
    if (r == UINT64_MAX - 2) continue;
    p += r;
    n -= r;
  }
}
/* the normal end of an executable's `main`: its exit status, after a report of the I/O errors
 * nobody looked at (console.clvr). C code linked into the program may have used stdio. */
int clv_io_finish(int status) {
  uint8_t line[128];
  if (fflush(stdout) != 0) clv_io_note(1, errno);
  return (int)sysio_finish((uint64_t)status, line);
}
static void clv_on_fatal(int sig) {
  if (clv_tty_raw && clv_tty_saved) {
    tcsetattr(0, TCSAFLUSH, &clv_tty_orig);
    static const char leave[] = "\x1b[0m\x1b[?25h\x1b[?1049l";
    if (isatty(1)) { ssize_t r = write(1, leave, sizeof leave - 1); (void)r; }
    clv_tty_raw = 0;
  }
  if (sig == SIGTRAP || sig == SIGILL) {
    if (clv_trap_reason == 1)
      clv_io_say("trap: out of memory (the program's heap limit, @limits(heap = ..), was reached)\n");
    else
      clv_io_say("trap: a run-time check failed (index out of bounds, overflow, division by zero, a "
                 "shift, a precondition or a measure); build with -g and run it in a debugger to "
                 "see where\n");
  }
  signal(sig, SIG_DFL);
  raise(sig);
}
static void clv_on_signal(int sig, int only_default) {
  struct sigaction old;
  if (only_default && (sigaction(sig, 0, &old) != 0 || old.sa_handler != SIG_DFL)) return;
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = clv_on_fatal;
  sigemptyset(&sa.sa_mask);
  sa.sa_flags = SA_RESETHAND;
  sigaction(sig, &sa, 0);
}
void clv_install_trap_report(void) {
  clv_on_signal(SIGTRAP, 0);
  clv_on_signal(SIGILL, 0);
}
uint64_t clever_io_raw(uint8_t *in, uint64_t on) {
  (void)in;
  if (!isatty(0)) return UINT64_MAX;
  if (!clv_tty_saved) {
    if (tcgetattr(0, &clv_tty_orig) != 0) return UINT64_MAX;
    clv_tty_saved = 1;
    atexit(clv_tty_restore);
  }
  if (!on) {
    clv_tty_raw = 0;
    return tcsetattr(0, TCSAFLUSH, &clv_tty_orig) == 0 ? 0 : UINT64_MAX;
  }
  /* a terminating signal now leaves the terminal as it was (a handler the program set, as
   * Net.trapSignals does, is kept) */
  clv_on_signal(SIGTERM, 1);
  clv_on_signal(SIGHUP, 1);
  clv_on_signal(SIGQUIT, 1);
  clv_on_signal(SIGINT, 1);
  clv_tty_raw = 1;
  struct termios r = clv_tty_orig;
  r.c_iflag &= ~(tcflag_t)(BRKINT | ICRNL | INPCK | ISTRIP | IXON);
  r.c_oflag &= ~(tcflag_t)OPOST;
  r.c_cflag |= CS8;
  r.c_lflag &= ~(tcflag_t)(ECHO | ICANON | IEXTEN | ISIG);
  r.c_cc[VMIN] = 1; r.c_cc[VTIME] = 0;
  return tcsetattr(0, TCSAFLUSH, &r) == 0 ? 0 : UINT64_MAX;
}

static int clv_io_env(const char *name, uint64_t *v) {
  const char *s = getenv(name);
  if (!s || !*s) return 0;
  *v = strtoull(s, 0, 0);
  return 1;
}

/* CLEVER_CLOCK and CLEVER_SEED, read once under pthread_once for thread safety. */
static pthread_once_t clv_io_clock_once = PTHREAD_ONCE_INIT;
static pthread_once_t clv_io_seed_once = PTHREAD_ONCE_INIT;
static int clv_io_clock_set, clv_io_seed_set;
static uint64_t clv_io_clock0, clv_io_seed0;

static void clv_io_init_clock(void) {
  clv_io_clock_set = clv_io_env("CLEVER_CLOCK", &clv_io_clock0);
}
static void clv_io_init_seed(void) {
  clv_io_seed_set = clv_io_env("CLEVER_SEED", &clv_io_seed0);
}

static bool sysabi_fixed(bool seed) {
  if (seed) pthread_once(&clv_io_seed_once, clv_io_init_seed);
  else pthread_once(&clv_io_clock_once, clv_io_init_clock);
  return seed ? clv_io_seed_set : clv_io_clock_set;
}
static uint64_t sysabi_value(bool seed) { return seed ? clv_io_seed0 : clv_io_clock0; }
static uint64_t sysabi_clock(bool wall) {
  struct timespec ts;
  if (clock_gettime(wall ? CLOCK_REALTIME : CLOCK_MONOTONIC, &ts)) return 0;
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}
static void sysabi_entropy(uint8_t *p, uint64_t n) {
#ifdef __APPLE__
  arc4random_buf(p, n);
#else
  if (getentropy(p, n)) abort();
#endif
}
uint64_t clever_io_random(uint8_t *log) {
  uint8_t word[8];
  return sysio_random(log, word);
}


static int clv_io_argc;
static char **clv_io_argv;

static uint64_t sysabi_argc(void) { return (uint64_t)clv_io_argc; }
static uint8_t *sysabi_arg(uint64_t i) { return (uint8_t *)clv_io_argv[i]; }
static uint64_t sysabi_length(uint8_t *p) { return strlen((char *)p); }
static uint8_t *sysabi_getenv(uint8_t *p, uint64_t n) {
  char name[256];
  memcpy(name, p, n);
  name[n] = 0;
  return (uint8_t *)getenv(name);
}

#define CLV_IO_UNIT
#include "clever_sys.c"
#undef CLV_IO_UNIT

/* ---- network ------------------------------------------------------------------------ */

/* the oracle (CLEVER_NET): each peer's bytes; handles from 1 in creation order */
/* kind: 0 connection, 1 listener, 2 poller, 3 udp; watch/interest: the poller that reports it */
/* idx: the oracle's peer number of a connection; shut: its write half closed */
typedef struct {
  int listener;
  uint64_t port;
  uint8_t *data;
  size_t len, pos;
  int open;
  uint64_t subscription[3]; /* Locked<Subscription>: lock, poller, mask */
  size_t idx;
  int shut;
} clv_net_h;

static pthread_mutex_t clv_net_mu = PTHREAD_MUTEX_INITIALIZER;
static _Atomic int clv_net_mode = -1; /* -1 unknown, 0 sockets, 1 oracle */
typedef struct { uint8_t *data; size_t len; } clv_peer;
static clv_peer *clv_net_peers;
static size_t clv_net_npeers, clv_net_next;
static clv_net_h *clv_net_hs;
static size_t clv_net_nhs;

/* Tracked non-oracle descriptors (lock-free atomic chunk table):
 * bits 0..3: kind (0 untracked, 1 connection, 2 listener, 3 poller, 4 udp)
 * bit  4 (0x10): O_NONBLOCK already set on this fd
 * bit  5 (0x20): non-blocking connect() still in progress
 * bit  6 (0x40): CLV_FD_RING, see clever_uring.c
 * bit  7 (0x80): an epoll set was given it: `watch` tries MOD first, else ADD (a hint: the
 *                other one follows when it is wrong)
 * bit  8 (0x100): TCP_NODELAY is on and nothing has turned it off */
#define CLV_FD_KIND_MASK  0x0Fu
#define CLV_FD_NONBLOCK   0x10u
#define CLV_FD_CONNECTING 0x20u
#define CLV_FD_WATCHED    0x80u
#define CLV_FD_NODELAY    0x100u

static _Atomic(clv_fd_chunk_t *) clv_net_chunks[CLV_FD_MAX_CHUNKS];

/* Optional SIGINT/SIGTERM graceful shutdown flag (installed by Net.trapSignals). */
static _Atomic int clv_net_sig_stopped = 0;
static void clv_net_sig_handler(int sig) {
  (void)sig;
  atomic_store_explicit(&clv_net_sig_stopped, 1, memory_order_relaxed);
}

static int clv_net_track_fd(int fd, uint16_t state) {
  return clv_fdtbl_set(clv_net_chunks, &clv_net_mu, fd, state);
}

static inline uint16_t clv_net_fd_state(uint64_t h) {
  return clv_fdtbl_get(clv_net_chunks, h);
}

static inline int clv_net_fd_kind(uint64_t h) {
  return (int)(clv_net_fd_state(h) & CLV_FD_KIND_MASK);
}

static uint8_t *sysabi_slot(uint64_t h) {
  if (h == 0 || h > CLV_FD_CHUNK_SIZE * CLV_FD_MAX_CHUNKS) return NULL;
  size_t idx = h - 1;
  clv_fd_chunk_t *ch = atomic_load_explicit(&clv_net_chunks[idx >> CLV_FD_CHUNK_SHIFT], memory_order_acquire);
  return ch ? (uint8_t *)&ch->entries[idx & CLV_FD_CHUNK_MASK] : NULL;
}
static uint64_t sysabi_flags(uint8_t *p) {
  return atomic_load_explicit((_Atomic uint16_t *)p, memory_order_acquire);
}
static bool sysabi_setFlags(uint8_t *p, uint64_t old, uint64_t next) {
  uint16_t expected = (uint16_t)old;
  return atomic_compare_exchange_weak_explicit((_Atomic uint16_t *)p, &expected, (uint16_t)next,
                                               memory_order_acq_rel, memory_order_acquire);
}

/* Ensure fd of tracked handle `h` has O_NONBLOCK set, skipping fcntl when already tracked. */
static int clv_net_ensure_nonblock(uint64_t h, uint16_t st) {
  if (st & CLV_FD_NONBLOCK) return 1;
  int fd = (int)(h - 1);
  int fl = fcntl(fd, F_GETFL, 0);
  if (fl < 0) return 0;
  if (!(fl & O_NONBLOCK) && fcntl(fd, F_SETFL, fl | O_NONBLOCK) != 0) return 0;
  sysio_changeFlags(h, CLV_FD_NONBLOCK, true);
  return 1;
}

static bool sysabi_line(uint8_t *file, uint8_t *buf) {
  return fgets((char *)buf, 65536, (FILE *)file) != NULL;
}
static bool sysabi_appendPeer(uint8_t *buf, uint64_t n) {
  if (clv_net_npeers >= SIZE_MAX / sizeof(clv_peer) - 1) return false;
  clv_peer *a = realloc(clv_net_peers, (clv_net_npeers + 1) * sizeof *a);
  if (!a) return false;
  clv_net_peers = a;
  uint8_t *data = malloc(n + 1);
  if (!data) return false;
  memcpy(data, buf, n);
  a[clv_net_npeers++] = (clv_peer){data, n};
  return true;
}

static int clv_net_init(void) {
  int mode = atomic_load_explicit(&clv_net_mode, memory_order_acquire);
  if (mode >= 0) return mode;
  pthread_mutex_lock(&clv_net_mu);
  mode = atomic_load_explicit(&clv_net_mode, memory_order_relaxed);
  if (mode >= 0) {
    pthread_mutex_unlock(&clv_net_mu);
    return mode;
  }
  signal(SIGPIPE, SIG_IGN);
  const char *f = getenv("CLEVER_NET");
  if (!f || !*f) {
    atomic_store_explicit(&clv_net_mode, 0, memory_order_release);
    pthread_mutex_unlock(&clv_net_mu);
    return 0;
  }
  FILE *in = fopen(f, "rb");
  if (in) {
    uint8_t line[65536];
    sysio_peers((uint8_t *)in, line);
    fclose(in);
  }
  atomic_store_explicit(&clv_net_mode, 1, memory_order_release);
  pthread_mutex_unlock(&clv_net_mu);
  return 1;
}

static uint64_t clv_net_new_locked(clv_net_h h) {
  if (clv_net_nhs >= SIZE_MAX / sizeof(clv_net_h) - 1) return 0;
  clv_net_h *nh = realloc(clv_net_hs, (clv_net_nhs + 1) * sizeof(clv_net_h));
  if (!nh) return 0;
  clv_net_hs = nh;
  clv_net_hs[clv_net_nhs++] = h;
  return (uint64_t)clv_net_nhs;
}

static clv_net_h *clv_net_get_locked(uint64_t h) {
  return h >= 1 && h <= clv_net_nhs && clv_net_hs[h - 1].open ? &clv_net_hs[h - 1] : 0;
}

static uint64_t clv_net_peer_locked(void) {
  if (clv_net_next >= clv_net_npeers) return 0;
  clv_net_h h = {0, 0, clv_net_peers[clv_net_next].data, clv_net_peers[clv_net_next].len, 0, 1, {0}, clv_net_next, 0};
  uint64_t id = clv_net_new_locked(h);
  if (id) clv_net_next++;
  return id;
}

static bool sysabi_oracle(void) { return clv_net_init() == 1; }

static void sysabi_lockNet(void) { pthread_mutex_lock(&clv_net_mu); }
static void sysabi_unlockNet(void) { pthread_mutex_unlock(&clv_net_mu); }
static uint64_t sysabi_peer(void) { return clv_net_peer_locked(); }
static uint64_t sysabi_newHandle(uint64_t kind, uint64_t port) {
  return clv_net_new_locked((clv_net_h){.listener = (int)kind, .port = port, .open = 1});
}
static uint64_t sysabi_kind(uint64_t id) {
  clv_net_h *h = clv_net_get_locked(id);
  return h ? (uint64_t)h->listener : CLV_FAIL;
}
static uint64_t sysabi_localPort(uint64_t id) { return clv_net_get_locked(id)->port; }
static void sysabi_markClosed(uint64_t id, bool shut) {
  clv_net_h *h = clv_net_get_locked(id);
  if (shut) h->shut = 1;
  else h->open = 0;
}
static bool sysabi_nonblock(uint64_t h, uint64_t state) {
  return clv_net_ensure_nonblock(h, (uint16_t)state);
}
static uint64_t sysabi_socket(uint64_t h) { return clv_net_fd_state(h); }
static uint64_t sysabi_nowMs(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return UINT64_MAX;
  return (uint64_t)ts.tv_sec * 1000 + (uint64_t)ts.tv_nsec / 1000000;
}

static int clv_socket_cloexec(int domain, int type, int proto) {
#ifdef SOCK_CLOEXEC
  return socket(domain, type | SOCK_CLOEXEC, proto);
#else
  int fd = socket(domain, type, proto);
  if (fd >= 0 && fcntl(fd, F_SETFD, FD_CLOEXEC) != 0) {
    close(fd);
    return -1;
  }
  return fd;
#endif
}

#include "clever_uring.c"

static uint64_t sysabi_poll(uint64_t fd, bool writing, uint64_t ms) {
#ifdef CLV_URING
  uint64_t ready;
  if ((clv_net_fd_state(fd + 1) & CLV_FD_RING) && clv_ring_poll(fd, writing, ms, &ready)) return ready;
#endif
  struct pollfd pf = {(int)fd, writing ? POLLOUT : POLLIN, 0};
  return clv_sys_result(poll(&pf, 1, ms == CLV_FAIL ? -1 : (int)ms));
}
static bool sysabi_connected(uint64_t fd) {
  int err;
  socklen_t len = sizeof err;
  return !getsockopt((int)fd, SOL_SOCKET, SO_ERROR, &err, &len) && !err;
}

static int clv_net_dial_sa(int family, const struct sockaddr *sa, socklen_t sl, uint64_t deadline) {
  int fd = clv_socket_cloexec(family, SOCK_STREAM, 0);
  if (fd < 0) return -1;
  int r = -1;
  if (deadline == UINT64_MAX) {
    r = connect(fd, sa, sl);
    if (r != 0 && errno == EINTR) r = sysio_connected(fd, CLV_FAIL) ? 0 : -1;
  } else {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags >= 0 && fcntl(fd, F_SETFL, flags | O_NONBLOCK) == 0) {
      r = connect(fd, sa, sl);
      if (r != 0 && (errno == EINPROGRESS || errno == EINTR)) r = sysio_connected(fd, deadline) ? 0 : -1;
      if (r == 0) r = fcntl(fd, F_SETFL, flags);
    }
  }
  if (r == 0) return fd;
  close(fd);
  return -1;
}

static int clv_net_parse_ip(const char *name, uint64_t port, struct sockaddr_storage *ss, socklen_t *sl) {
  memset(ss, 0, sizeof *ss);
  struct sockaddr_in *a4 = (struct sockaddr_in *)ss;
  struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)ss;
  if (inet_pton(AF_INET, name, &a4->sin_addr) == 1) {
    a4->sin_family = AF_INET;
    a4->sin_port = htons((uint16_t)port);
    *sl = sizeof *a4;
    return 1;
  }
  if (inet_pton(AF_INET6, name, &a6->sin6_addr) == 1) {
    a6->sin6_family = AF_INET6;
    a6->sin6_port = htons((uint16_t)port);
    *sl = sizeof *a6;
    return 1;
  }
  return 0;
}

static uint8_t *sysabi_next(uint8_t *a) { return (uint8_t *)((struct addrinfo *)a)->ai_next; }
static uint64_t sysabi_dial(uint8_t *a, uint64_t deadline) {
  struct addrinfo *addr = (struct addrinfo *)a;
  return (uint64_t)clv_net_dial_sa(addr->ai_family, addr->ai_addr, addr->ai_addrlen, deadline);
}
static uint64_t sysabi_connect(uint8_t *host, uint64_t n, uint64_t port, uint64_t ms) {
  char name[256];
  memcpy(name, host, (size_t)n);
  name[n] = 0;
  uint64_t deadline = sysio_deadline(ms);
  if (deadline == CLV_AGAIN) return 0;
  struct sockaddr_storage ss;
  socklen_t sl = 0;
  int fd = -1;
  if (clv_net_parse_ip(name, port, &ss, &sl)) {
    fd = clv_net_dial_sa(ss.ss_family, (const struct sockaddr *)&ss, sl, deadline);
  } else {
    char ps[16];
    sysio_service((uint8_t *)ps, port);
    struct addrinfo hints = {0}, *res = 0;
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    if (getaddrinfo(name, ps, &hints, &res) != 0) return 0;
    fd = (int)sysio_addresses((uint8_t *)res, ms, deadline);
    freeaddrinfo(res);
  }
  if (fd < 0) return 0;
  if (!clv_net_track_fd(fd, 1)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

static uint64_t sysabi_start(uint8_t *host, uint64_t n, uint64_t port) {
  char name[256];
  memcpy(name, host, (size_t)n);
  name[n] = 0;
  struct sockaddr_storage ss;
  socklen_t sl = 0;
  if (!clv_net_parse_ip(name, port, &ss, &sl)) {
    char ps[16];
    sysio_service((uint8_t *)ps, port);
    struct addrinfo hints = {0}, *res = 0;
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    if (getaddrinfo(name, ps, &hints, &res) != 0 || !res) return 0;
    if (res->ai_addrlen > sizeof ss) {
      freeaddrinfo(res);
      return 0;
    }
    memcpy(&ss, res->ai_addr, res->ai_addrlen);
    sl = res->ai_addrlen;
    freeaddrinfo(res);
  }
#if defined(SOCK_NONBLOCK) && defined(SOCK_CLOEXEC)
  int fd = socket(ss.ss_family, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
#else
  int fd = clv_socket_cloexec(ss.ss_family, SOCK_STREAM, 0);
  if (fd >= 0) {
    int fl = fcntl(fd, F_GETFL, 0);
    if (fl < 0 || fcntl(fd, F_SETFL, fl | O_NONBLOCK) != 0) {
      close(fd);
      return 0;
    }
  }
#endif
  if (fd < 0) return 0;
  int one = 1;
  bool nodelay = setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one) == 0;
  int r = connect(fd, (const struct sockaddr *)&ss, sl);
  uint16_t state = 1u | CLV_FD_NONBLOCK | (nodelay ? CLV_FD_NODELAY : 0u);
  if (r != 0) {
    if (errno == EINPROGRESS || errno == EINTR) {
      state |= CLV_FD_CONNECTING;
    } else {
      close(fd);
      return 0;
    }
  }
  if (!clv_net_track_fd(fd, state)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

static uint64_t sysabi_check(uint64_t c) {
  int fd = (int)(c - 1);
  struct pollfd pf = {fd, POLLOUT, 0};
  int pr = poll(&pf, 1, 0);
  if (pr == 0) return CLV_AGAIN;
  if (pr < 0) return errno == EINTR ? CLV_AGAIN : CLV_FAIL;
  int err = 0;
  socklen_t el = sizeof err;
  if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &el) != 0) return CLV_FAIL;
  if (err == EINPROGRESS || err == EALREADY) return CLV_AGAIN;
  if (err != 0 || (pf.revents & (POLLERR | POLLNVAL))) return CLV_FAIL;
  return 0;
}

static uint64_t sysabi_bind(uint8_t *addr, uint64_t n, uint64_t port, bool reuseport, bool udp) {
  char text[64] = "127.0.0.1";
  if (n) {
    memcpy(text, addr, (size_t)n);
    text[n] = 0;
  }
  struct sockaddr_storage ss;
  socklen_t sl = 0;
  if (!clv_net_parse_ip(text, port, &ss, &sl)) return 0;
  int fd = clv_socket_cloexec(ss.ss_family, udp ? SOCK_DGRAM : SOCK_STREAM, 0);
  if (fd < 0) return 0;
  int one = 1;
  // TCP only: on a UDP socket it lets another one bind the same port and take its datagrams
  if (!udp) setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  if (reuseport) {
#ifdef SO_REUSEPORT
    if (setsockopt(fd, SOL_SOCKET, SO_REUSEPORT, &one, sizeof one) != 0) {
      close(fd);
      return 0;
    }
#else
    close(fd);
    return 0;
#endif
  }
  if (ss.ss_family == AF_INET6) setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof one);
  if (!udp) setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  if (bind(fd, (struct sockaddr *)&ss, sl) != 0 || (!udp && listen(fd, 4096) != 0)) {
    close(fd);
    return 0;
  }
  if (!clv_net_track_fd(fd, udp ? 4 : 2)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

static uint64_t sysabi_port(uint64_t l) {
  struct sockaddr_storage a;
  socklen_t len = sizeof a;
  if (getsockname((int)(l - 1), (struct sockaddr *)&a, &len) != 0) return 0;
  if (a.ss_family == AF_INET) return ntohs(((struct sockaddr_in *)&a)->sin_port);
  if (a.ss_family == AF_INET6) return ntohs(((struct sockaddr_in6 *)&a)->sin6_port);
  return 0;
}

static uint64_t sysabi_accept(uint64_t l, bool want_nb) {
  int fd;
#ifdef CLV_URING
  uint64_t taken;
  if ((clv_net_fd_state(l) & CLV_FD_RING) && clv_ring_accept(l, &taken)) return taken;
#endif
#if defined(__linux__) && defined(SOCK_CLOEXEC)
    fd = accept4((int)(l - 1), 0, 0, SOCK_CLOEXEC | (want_nb ? SOCK_NONBLOCK : 0));
#else
    fd = accept((int)(l - 1), 0, 0);
#endif
  if (fd < 0) {
    if (errno == EINTR) return CLV_FAIL - 2;
    if (errno == EAGAIN || errno == EWOULDBLOCK) return CLV_AGAIN;
    return 0;
  }
#if !(defined(__linux__) && defined(SOCK_CLOEXEC))
  if (fcntl(fd, F_SETFD, FD_CLOEXEC) != 0) {
    close(fd);
    return 0;
  }
#endif
  /* On macOS/BSD, accepted sockets inherit O_NONBLOCK and TCP_NODELAY from a listener
   * that already has them set; Linux gives them TCP_NODELAY, and accept4 set O_NONBLOCK. */
#ifdef __linux__
#elif !defined(__APPLE__)
  int one = 1;
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  if (want_nb) {
#if !(defined(__linux__) && defined(SOCK_NONBLOCK))
    int fl = fcntl(fd, F_GETFL, 0);
    if (fl >= 0 && !(fl & O_NONBLOCK)) (void)fcntl(fd, F_SETFL, fl | O_NONBLOCK);
#endif
  }
#else
  if (!want_nb) {
    int one = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  }
#endif
  uint16_t state = 1u | CLV_FD_NODELAY | (want_nb ? CLV_FD_NONBLOCK : 0u);
  if (!clv_net_track_fd(fd, state)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

static uint64_t clv_net_result(ssize_t r) {
  return r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK) ? CLV_AGAIN : clv_sys_result(r);
}
static uint64_t sysabi_recv(uint64_t c, uint8_t *buf, uint64_t n, bool oracle) {
  if (oracle) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    if (!h || h->listener) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    size_t k = h->len - h->pos < n ? h->len - h->pos : (size_t)n;
    if (k) memcpy(buf, h->data + h->pos, k);
    h->pos += k;
    pthread_mutex_unlock(&clv_net_mu);
    return k;
  }
#ifdef CLV_URING
  clv_ring *r;
  clv_usock *s = clv_usock_lock(c, &r);
  if (s) {
    uint64_t k = clv_ring_recv(r, s, c, buf, n);
    clv_ring_unlock(r, (s->fl & US_TODO) != 0);
    return k;
  }
#endif
  return clv_net_result(recv((int)(c - 1), buf, n, 0));
}

static bool sysabi_logBegin(uint64_t c) {
  pthread_mutex_lock(&clv_net_mu);
  clv_net_h *h = clv_net_get_locked(c);
  if (!h || h->listener || h->shut) { pthread_mutex_unlock(&clv_net_mu); return false; }
  fflush(stdout);
  fprintf(stderr, "net %llu: ", (unsigned long long)c);
  return true;
}
static void sysabi_put(uint64_t c) { fputc((int)c, stderr); }
static void sysabi_logEnd(void) {
  fputc('\n', stderr);
  pthread_mutex_unlock(&clv_net_mu);
}

#ifdef CLV_URING
/* false: `h` is not watched by a ring. `flush`: only what is queued goes, before a call that
 * writes to the socket itself */
static bool clv_ring_output(uint64_t h, uint8_t *a, uint64_t an, uint8_t *b, uint64_t bn, bool flush, uint64_t *out) {
  clv_ring *r;
  clv_usock *s = clv_usock_lock(h, &r);
  if (!s) return false;
  *out = flush ? clv_ring_flush(r, s, (uint32_t)(h - 1)) : clv_ring_send(r, s, h, a, an, b, bn);
  if (flush && *out == CLV_AGAIN && (s->fl & US_SENT)) s->fl |= US_STALL;
  clv_ring_unlock(r, true);
  return true;
}
#endif
static uint64_t sysabi_send(uint64_t h, uint8_t *p, uint64_t n) {
#ifdef CLV_URING
  uint64_t k;
  if (clv_ring_output(h, p, n, NULL, 0, false, &k)) return k;
#endif
  return clv_net_result(send((int)(h - 1), p, n, 0));
}
static uint64_t sysabi_writev(uint64_t h, uint8_t *a, uint64_t an, uint8_t *b, uint64_t bn) {
#ifdef CLV_URING
  uint64_t k;
  if (clv_ring_output(h, a, an, b, bn, false, &k)) return k;
#endif
  struct iovec vec[2] = {{a, an}, {b, bn}};
  return clv_net_result(writev((int)(h - 1), vec, bn ? 2 : 1));
}
static uint64_t sysabi_sendfile(uint64_t h, uint64_t file, uint64_t off, uint64_t n) {
#ifdef __APPLE__
  off_t written = (off_t)n;
  int r = sendfile((int)(file - 1), (int)(h - 1), (off_t)off, &written, NULL, 0);
  if (!r || written > 0) return (uint64_t)written;
#elif defined(__linux__)
#ifdef CLV_URING
  uint64_t k;
  if (clv_ring_output(h, NULL, 0, NULL, 0, true, &k) && k) return k;
#endif
  off_t pos = (off_t)off;
  ssize_t r = sendfile((int)(h - 1), (int)(file - 1), &pos, n);
  if (r >= 0) return (uint64_t)r;
#ifdef CLV_URING
  if (errno == EAGAIN) {
    clv_ring *ring;
    clv_usock *s = clv_usock_lock(h, &ring);
    if (s) { clv_ring_blocked(ring, s, (uint32_t)(h - 1)); clv_ring_unlock(ring, true); }
    return CLV_AGAIN;
  }
#endif
#else
  errno = ENOSYS;
#endif
  return errno == ENOSYS || errno == ENOTSUP || errno == EINVAL ? CLV_FAIL - 3 : clv_net_result(-1);
}
uint64_t clever_net_send_file(uint8_t *net, uint64_t h, uint64_t file, uint64_t off, uint64_t n) {
  uint8_t buf[16384];
  return sysio_sendFile(net, h, file, off, n, buf);
}

static uint64_t sysabi_shutdown(uint64_t c) {
#ifdef CLV_URING
  clv_ring *r;
  clv_usock *s = clv_usock_lock(c, &r);
  if (s) {
    uint64_t k = clv_ring_flush(r, s, (uint32_t)(c - 1));
    if (k == CLV_AGAIN && (s->tx || (s->fl & (US_SENT | US_CONN)))) s->fl |= US_SHUT; /* once the output is out */
    else k = (k && k != CLV_AGAIN) || shutdown((int)(c - 1), SHUT_WR) ? CLV_FAIL : 0;
    clv_ring_unlock(r, true);
    return k == CLV_AGAIN ? 0 : k;
  }
#endif
  return shutdown((int)(c - 1), SHUT_WR) == 0 ? 0 : CLV_FAIL;
}

static uint64_t sysabi_nodelay(uint64_t c, uint64_t on) {
  int v = (int)on;
  /* Only a socket's creation sets the bit, so that it cannot come back after a call that
   * turned the option off. */
  if (on) { if (clv_net_fd_state(c) & CLV_FD_NODELAY) return 0; }
  else sysio_changeFlags(c, CLV_FD_NODELAY, false);
  return setsockopt((int)(c - 1), IPPROTO_TCP, TCP_NODELAY, &v, sizeof v) == 0 ? 0 : CLV_FAIL;
}

static uint64_t clv_address(struct sockaddr_storage *addr, uint8_t *dst, uint64_t room) {
  char host[INET6_ADDRSTRLEN];
  if (addr->ss_family == AF_UNIX) return sysio_endpoint(dst, room, (uint8_t *)"unix", CLV_FAIL, false);
  bool v6 = addr->ss_family == AF_INET6;
  if (!v6 && addr->ss_family != AF_INET) return CLV_FAIL;
  struct sockaddr_in *a4 = (struct sockaddr_in *)addr;
  struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)addr;
  const void *ip = v6 ? (const void *)&a6->sin6_addr : (const void *)&a4->sin_addr;
  if (!inet_ntop(addr->ss_family, ip, host, sizeof host)) return CLV_FAIL;
  return sysio_endpoint(dst, room, (uint8_t *)host, ntohs(v6 ? a6->sin6_port : a4->sin_port), v6);
}

uint64_t clever_net_peer_addr(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n) {
  if (sysio_netOp(net)) {
    sysabi_lockNet();
    clv_net_h *h = clv_net_get_locked(c);
    uint64_t r = h && !h->listener ? sysio_endpoint(buf, n, (uint8_t *)"127.0.0.1", 50000 + h->idx, false) : CLV_FAIL;
    sysabi_unlockNet();
    return r;
  }
  struct sockaddr_storage a;
  socklen_t len = sizeof a;
  if (clv_net_fd_kind(c) != 1 || getpeername((int)(c - 1), (struct sockaddr *)&a, &len)) return CLV_FAIL;
  return clv_address(&a, buf, n);
}

static uint64_t sysabi_closeSocket(uint64_t h, bool udp) {
#ifdef CLV_URING
  uint16_t state = clv_net_fd_state(h);
  if (!udp && state == (3u | CLV_FD_RING)) {
    uint64_t k = clv_ring_drop(h); /* while the handle still names it: its number is not free */
    return k;
  }
#endif
  if (udp ? !sysio_changeFlags(h, 0, false) : !clv_fdtbl_clear(clv_net_chunks, h)) return CLV_FAIL;
#if defined(CLV_TASKS_RUNTIME) && !defined(CLEVER_SIM) && !defined(CLEVER_RT_SEQUENTIAL)
  clv_tasks_fd_closed((int)(h - 1));
#endif
#ifdef CLV_URING
  if ((state & CLV_FD_RING) && clv_ring_close(h)) return 0;
#endif
  return close((int)(h - 1)) == 0 ? 0 : CLV_FAIL;
}

/* ---- readiness ---------------------------------------------------------------------- */

static uint64_t sysabi_newPoller(void) {
#ifdef CLV_URING
  uint64_t ring = clv_ring_new();
  if (ring) return ring;
#endif
#ifdef __linux__
  int fd = epoll_create1(EPOLL_CLOEXEC);
#else
  int fd = kqueue();
  if (fd >= 0 && fcntl(fd, F_SETFD, FD_CLOEXEC) != 0) {
    close(fd);
    return 0;
  }
#endif
  if (fd < 0) return 0;
  if (!clv_net_track_fd(fd, 3)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

#ifdef __linux__
typedef struct epoll_event clv_event;
#else
typedef struct kevent clv_event;
#endif

static bool sysabi_setWatch(uint8_t *scratch, uint64_t i, uint64_t p, uint64_t h, uint64_t interest, bool oracle) {
  uint64_t rw = interest & 3;
  if (oracle) {
    clv_net_h *y = clv_net_get_locked(h);
    if (!y || y->listener == 2) return false;
    sysio_subscribe((uint8_t *)y->subscription, p, interest);
    return true;
  }
  uint16_t st = clv_net_fd_state(h);
  int k = st & CLV_FD_KIND_MASK;
  if ((k != 1 && k != 2 && k != 4) || !clv_net_ensure_nonblock(h, st)) return false;
  int fd = (int)(h - 1);
#ifdef CLV_URING
  if (clv_net_fd_state(p) & CLV_FD_RING) return clv_ring_watch(p, h, interest, clv_net_fd_state(h));
#endif
#ifdef __linux__
  (void)scratch; (void)i;
  if (!rw) {
    sysio_changeFlags(h, CLV_FD_WATCHED, false);
    return !epoll_ctl((int)(p - 1), EPOLL_CTL_DEL, fd, NULL) || errno == ENOENT;
  }
  clv_event ev = {0};
  ev.data.u64 = h;
  ev.events = (rw & 1 ? EPOLLIN | EPOLLRDHUP : 0) | (rw & 2 ? EPOLLOUT : 0) | (interest & 4 ? EPOLLET : 0);
  if (st & CLV_FD_WATCHED)
    return !epoll_ctl((int)(p - 1), EPOLL_CTL_MOD, fd, &ev) ||
      (errno == ENOENT && !epoll_ctl((int)(p - 1), EPOLL_CTL_ADD, fd, &ev));
  if (epoll_ctl((int)(p - 1), EPOLL_CTL_ADD, fd, &ev) &&
      (errno != EEXIST || epoll_ctl((int)(p - 1), EPOLL_CTL_MOD, fd, &ev))) return false;
  sysio_changeFlags(h, CLV_FD_WATCHED, true);
  return true;
#else
  clv_event *ch = (clv_event *)scratch + 2 * i;
  unsigned short flags = EV_ADD | (interest & 4 ? EV_CLEAR : 0);
  EV_SET(&ch[0], fd, EVFILT_READ, flags | (rw & 1 ? EV_ENABLE : EV_DISABLE), 0, 0, (void *)(uintptr_t)h);
  EV_SET(&ch[1], fd, EVFILT_WRITE, flags | (rw & 2 ? EV_ENABLE : EV_DISABLE), 0, 0, (void *)(uintptr_t)h);
  return true;
#endif
}
static __attribute__((unused)) bool sysabi_flushWatch(uint8_t *scratch, uint64_t p, uint64_t count) {
#ifdef __linux__
  (void)scratch; (void)p; (void)count; return true;
#else
  return !kevent((int)(p - 1), (clv_event *)scratch, (int)(2 * count), NULL, 0, NULL);
#endif
}

uint64_t clever_net_watch(uint8_t *net, uint64_t p, uint64_t h, uint64_t interest) {
  clv_event ch[2];
  return sysio_watch(net, p, h, interest, (uint8_t *)ch);
}

uint64_t clever_net_watch_batch(uint8_t *net, uint64_t p, uint8_t *changes, uint64_t n) {
  clv_event ch[256];
  return sysio_batch(net, p, changes, n, (uint8_t *)ch);
}

uint64_t clever_net_trap_signals(uint8_t *net) {
  if (sysio_netOp(net)) return 0;
  atomic_store_explicit(&clv_net_sig_stopped, 0, memory_order_relaxed);
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = clv_net_sig_handler;
  sigemptyset(&sa.sa_mask);
  sa.sa_flags = 0; /* no SA_RESTART so kevent/epoll_wait wakes on EINTR */
  if (sigaction(SIGINT, &sa, NULL) != 0) return CLV_FAIL;
  if (sigaction(SIGTERM, &sa, NULL) != 0) return CLV_FAIL;
  return 0;
}

uint64_t clever_net_stopped(uint8_t *net) {
  if (sysio_netOp(net)) return 0;
  return atomic_load_explicit(&clv_net_sig_stopped, memory_order_relaxed) ? 1 : 0;
}

static uint64_t sysabi_ready(uint64_t p, uint64_t i) {
  clv_net_h *y = &clv_net_hs[i];
  return y->open ? sysio_interest((uint8_t *)y->subscription, p, y->listener, clv_net_next < clv_net_npeers) : 0;
}
static bool sysabi_stopped(void) {
  return atomic_load_explicit(&clv_net_sig_stopped, memory_order_relaxed) != 0;
}
static uint64_t sysabi_events(uint8_t *buf, uint64_t p, uint64_t cap, uint64_t ms) {
#ifdef CLV_URING
  if (clv_net_fd_state(p) & CLV_FD_RING) return clv_ring_wait(p, buf, cap, ms);
#endif
#ifdef __linux__
  return clv_sys_result(epoll_wait((int)(p - 1), (clv_event *)buf, (int)cap, ms == CLV_FAIL ? -1 : (int)ms));
#else
  struct timespec ts = {(time_t)(ms / 1000), (long)(ms % 1000) * 1000000};
  return clv_sys_result(kevent((int)(p - 1), NULL, 0, (clv_event *)buf, (int)cap, ms == CLV_FAIL ? NULL : &ts));
#endif
}
static uint64_t sysabi_eventHandle(uint8_t *buf, uint64_t i) {
#ifdef __linux__
  return ((clv_event *)buf)[i].data.u64;
#else
  return (uintptr_t)((clv_event *)buf)[i].udata;
#endif
}
static uint64_t sysabi_eventBits(uint8_t *buf, uint64_t i) {
  clv_event *ev = (clv_event *)buf + i;
#ifdef __linux__
  _Static_assert(EPOLLIN == 1 && EPOLLOUT == 4 && EPOLLERR == 8 && (EPOLLHUP | EPOLLRDHUP) == 0x2010, "epoll ABI");
  return ev->events;
#else
  return (ev->filter == EVFILT_READ ? 1 : 0) | (ev->filter == EVFILT_WRITE ? 2 : 0) |
    (ev->flags & EV_EOF ? 4 : 0) | (ev->flags & EV_ERROR ? 8 : 0);
#endif
}
uint64_t clever_net_wait(uint8_t *net, uint64_t p, uint8_t *evs, uint64_t n, uint64_t ms) {
  clv_event ev[1024];
  return sysio_poll(net, p, evs, n, ms, (uint8_t *)ev);
}
static uint64_t sysabi_handleCount(void) { return clv_net_nhs; }

uint64_t clever_net_pair(uint8_t *net) {
  if (sysio_netOp(net)) return 0;
  int sv[2];
#ifdef SOCK_CLOEXEC
  if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, sv) != 0) return 0;
#else
  if (socketpair(AF_UNIX, SOCK_STREAM, 0, sv) != 0) return 0;
  if (fcntl(sv[0], F_SETFD, FD_CLOEXEC) != 0 || fcntl(sv[1], F_SETFD, FD_CLOEXEC) != 0) {
    close(sv[0]);
    close(sv[1]);
    return 0;
  }
#endif
  /* room for a loop iteration's traffic between two threads: the default buffers (8 KiB
     on macOS) split a batch of pipelined commands into many writes and wake-ups */
  for (int i = 0; i < 2; i++) {
    int sz = 4 << 20;
    setsockopt(sv[i], SOL_SOCKET, SO_SNDBUF, &sz, sizeof sz);
    setsockopt(sv[i], SOL_SOCKET, SO_RCVBUF, &sz, sizeof sz);
  }
  if (!clv_net_track_fd(sv[0], 1) || !clv_net_track_fd(sv[1], 1)) {
    (void)clv_fdtbl_clear(clv_net_chunks, (uint64_t)sv[0] + 1);
    (void)clv_fdtbl_clear(clv_net_chunks, (uint64_t)sv[1] + 1);
    close(sv[0]);
    close(sv[1]);
    return 0;
  }
  return ((uint64_t)sv[0] + 1) << 32 | ((uint64_t)sv[1] + 1);
}

/* ---- UDP sockets -------------------------------------------------------------------- */

static void sysabi_logUdp(uint64_t s, uint8_t *host, uint64_t hn, uint64_t port) {
  fflush(stdout);
  fprintf(stderr, "udp %llu -> %.*s:%llu: ", (unsigned long long)s, (int)hn, (const char *)host,
      (unsigned long long)port);
}

static uint64_t sysabi_sendTo(uint64_t s, uint8_t *host, uint64_t hn, uint64_t port,
    uint8_t *src, uint64_t sn) {
  char name[256];
  memcpy(name, host, (size_t)hn);
  name[hn] = 0;
  struct sockaddr_storage ss = {0};
  socklen_t sl = 0;
  if (!clv_net_parse_ip(name, port, &ss, &sl)) {
    struct sockaddr_storage local = {0};
    socklen_t ll = sizeof local;
    int fam = AF_UNSPEC;
    if (getsockname((int)(s - 1), (struct sockaddr *)&local, &ll) == 0) fam = local.ss_family;
    char ps[16];
    sysio_service((uint8_t *)ps, port);
    struct addrinfo hints = {0}, *res = 0;
    hints.ai_family = fam;
    hints.ai_socktype = SOCK_DGRAM;
    if (getaddrinfo(name, ps, &hints, &res) != 0 || !res) return CLV_FAIL;
    if (res->ai_addrlen > sizeof ss) {
      freeaddrinfo(res);
      return CLV_FAIL;
    }
    memcpy(&ss, res->ai_addr, res->ai_addrlen);
    sl = res->ai_addrlen;
    freeaddrinfo(res);
  }
  const void *payload = sn ? (const void *)src : (const void *)"";
  return clv_net_result(sendto((int)(s - 1), payload, (size_t)sn, 0, (struct sockaddr *)&ss, sl));
}

static uint64_t sysabi_datagram(uint64_t s, uint8_t *buf, uint64_t bn, uint8_t *peer, uint64_t pn) {
  (void)s;
  if (clv_net_next >= clv_net_npeers) return CLV_AGAIN;
  size_t idx = clv_net_next++;
  size_t cp = clv_net_peers[idx].len < bn ? clv_net_peers[idx].len : (size_t)bn;
  if (cp && buf) memcpy(buf, clv_net_peers[idx].data, cp);
  if (pn) {
    memset(peer, 0, (size_t)pn);
    sysio_endpoint(peer, pn, (uint8_t *)"127.0.0.1", 50000 + idx, false);
  }
  return (uint64_t)cp;
}

static uint64_t sysabi_recvFrom(uint64_t s, uint8_t *buf, uint64_t bn, uint8_t *peer, uint64_t pn) {
  uint8_t dummy = 0;
  struct sockaddr_storage from = {0};
  socklen_t flen = sizeof from;
  ssize_t r;
  r = recvfrom((int)(s - 1), bn ? (void *)buf : (void *)&dummy, (size_t)bn, 0,
      (struct sockaddr *)&from, &flen);
  if (r < 0) return clv_net_result(r);
  if (pn) {
    memset(peer, 0, (size_t)pn);
    clv_address(&from, peer, pn);
  }
  return (uint64_t)r;
}

/* Batches of datagrams: the records are described at `Net.udpSendBatch` (Clever/Prelude/io.clvr). */
#define CLV_UDP_BATCH 64u
#ifdef __linux__
#ifndef SOL_UDP
#define SOL_UDP 17
#endif
#ifndef UDP_SEGMENT
#define UDP_SEGMENT 103
#endif
typedef struct mmsghdr clv_mmsg;
#elif defined(__APPLE__)
/* xnu's bsd/sys/socket_private.h: no public header has them, libSystem exports them */
typedef struct { struct msghdr msg_hdr; size_t msg_len; } clv_mmsg;
extern ssize_t sendmsg_x(int, const clv_mmsg *, unsigned, int) __attribute__((weak_import));
extern ssize_t recvmsg_x(int, clv_mmsg *, unsigned, int) __attribute__((weak_import));
#else
typedef struct { struct msghdr msg_hdr; size_t msg_len; } clv_mmsg;
#endif

typedef struct { const uint8_t *name; uint64_t port, scope, seg, off, len; } clv_udp_rec;
static const uint8_t clv_udp_v4[12] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff};
static bool clv_udp_get(uint8_t *msgs, uint64_t i, uint64_t n, clv_udp_rec *q) {
  uint64_t a, b;
  memcpy(&a, msgs + 32 * i + 16, 8);
  memcpy(&b, msgs + 32 * i + 24, 8);
  *q = (clv_udp_rec){msgs + 32 * i, a & 0xffff, a >> 16 & 0xffff, a >> 32, b & 0xffffffffu, b >> 32};
  return q->off <= n && q->len <= n - q->off;
}
/* the datagram of the record that begins `at` bytes into its payload */
static uint64_t clv_udp_part(const clv_udp_rec *q, uint64_t at) {
  return q->seg && q->seg < q->len - at ? q->seg : q->len - at;
}
static void clv_udp_put(uint8_t *rec, const uint8_t *v6, const uint8_t *v4, uint64_t port, uint64_t scope, uint64_t off, uint64_t len) {
  if (v4) { memcpy(rec, clv_udp_v4, 12); memcpy(rec + 12, v4, 4); }
  else memcpy(rec, v6, 16);
  uint64_t a = port | (scope & 0xffff) << 16, b = off | len << 32;
  memcpy(rec + 16, &a, 8);
  memcpy(rec + 24, &b, 8);
}

static uint64_t clv_udp_log(uint64_t s, uint8_t *msgs, uint64_t mn, uint8_t *data, uint64_t n) {
  uint64_t done = 0;
  for (uint64_t i = 0; i < mn / 32; i++) {
    clv_udp_rec q;
    if (!clv_udp_get(msgs, i, n, &q)) return done ? done : CLV_FAIL;
    char name[48];
    const uint8_t *a = q.name;
    if (!memcmp(a, clv_udp_v4, 12)) snprintf(name, sizeof name, "%u.%u.%u.%u", a[12], a[13], a[14], a[15]);
    else
      for (int k = 0, at = 0; k < 8; k++)
        at += snprintf(name + at, sizeof name - (size_t)at, k ? ":%x" : "%x", (unsigned)(a[2 * k] << 8 | a[2 * k + 1]));
    uint64_t at = 0;
    do {
      uint64_t k = clv_udp_part(&q, at);
      sysabi_logUdp(s, (uint8_t *)name, strlen(name), q.port);
      sysio_log(data + q.off + at, k);
      sysabi_put(10);
      at += k;
      done++;
    } while (at < q.len);
  }
  return done;
}

static uint64_t sysabi_sendBatch(uint64_t s, uint8_t *msgs, uint64_t mn, uint8_t *data, uint64_t n, bool oracle) {
  if (oracle) return clv_udp_log(s, msgs, mn, data, n);
  struct sockaddr_storage to[CLV_UDP_BATCH];
  struct iovec v[CLV_UDP_BATCH];
  clv_mmsg m[CLV_UDP_BATCH];
  uint32_t parts[CLV_UDP_BATCH]; /* datagrams in each message */
#ifdef __linux__
  _Alignas(struct cmsghdr) uint8_t ctl[CLV_UDP_BATCH][CMSG_SPACE(sizeof(uint16_t))];
#endif
  bool offload = true;
  uint64_t done = 0, i = 0, at = 0; /* the next datagram: record, bytes into its payload */
  while (i < mn / 32) {
    uint32_t k = 0;
    clv_udp_rec q;
    for (uint64_t bi = i, bat = at; k < CLV_UDP_BATCH && bi < mn / 32 && clv_udp_get(msgs, bi, n, &q); k++) {
      uint64_t len = clv_udp_part(&q, bat);
      parts[k] = 1;
      memset(&m[k], 0, sizeof m[k]);
      struct msghdr *h = &m[k].msg_hdr;
#ifdef __linux__
      if (offload && len < q.len - bat && q.seg <= 32000) {
        /* the kernel takes 64 segments and an IP packet's length at most */
        uint64_t most = 65000 / q.seg < 64 ? 65000 / q.seg : 64, left = q.len - bat;
        len = left < most * q.seg ? left : most * q.seg;
        parts[k] = (uint32_t)((len + q.seg - 1) / q.seg);
        h->msg_control = ctl[k];
        h->msg_controllen = sizeof ctl[k];
        memset(ctl[k], 0, sizeof ctl[k]);
        struct cmsghdr *c = CMSG_FIRSTHDR(h);
        c->cmsg_level = SOL_UDP;
        c->cmsg_type = UDP_SEGMENT;
        c->cmsg_len = CMSG_LEN(sizeof(uint16_t));
        uint16_t seg = (uint16_t)q.seg;
        memcpy(CMSG_DATA(c), &seg, sizeof seg);
      }
#endif
      memset(&to[k], 0, sizeof to[k]);
      if (!memcmp(q.name, clv_udp_v4, 12)) {
        struct sockaddr_in *a = (struct sockaddr_in *)&to[k];
        a->sin_family = AF_INET;
        a->sin_port = htons((uint16_t)q.port);
        memcpy(&a->sin_addr, q.name + 12, 4);
        h->msg_namelen = sizeof *a;
      } else {
        struct sockaddr_in6 *a = (struct sockaddr_in6 *)&to[k];
        a->sin6_family = AF_INET6;
        a->sin6_port = htons((uint16_t)q.port);
        memcpy(&a->sin6_addr, q.name, 16);
        a->sin6_scope_id = (uint32_t)q.scope;
        h->msg_namelen = sizeof *a;
      }
      h->msg_name = &to[k];
      v[k] = (struct iovec){data ? data + q.off + bat : (uint8_t *)to, (size_t)len};
      h->msg_iov = &v[k];
      h->msg_iovlen = 1;
      bat += len;
      if (bat >= q.len) { bi++; bat = 0; }
    }
    if (!k) return done ? done : CLV_FAIL; /* a wrong record */
    ssize_t r = -1;
#ifdef __linux__
    /* not sendmmsg(): musl's is a loop of sendmsg. Its padding in these structs is zero here. */
    r = syscall(SYS_sendmmsg, (int)(s - 1), m, k, 0);
#else
    errno = ENOSYS;
#ifdef __APPLE__
    if (offload && sendmsg_x) r = sendmsg_x((int)(s - 1), m, k, 0);
#endif
    if (r < 0 && errno != EAGAIN && errno != EINTR && errno != ENOBUFS) {
      offload = false; /* not in this system: one at a time */
      r = sendmsg((int)(s - 1), &m[0].msg_hdr, 0) < 0 ? -1 : 1;
    }
#endif
    if (r <= 0) {
      if (r < 0 && errno == EINTR) continue;
#ifdef __linux__
      /* a device without checksum offload, or a segment over the MTU: as plain datagrams */
      if (r < 0 && errno != EAGAIN && offload && parts[0] > 1) { offload = false; continue; }
#endif
      return done ? done : r < 0 ? clv_net_result(r) : CLV_FAIL;
    }
    for (ssize_t j = 0; j < r; j++) {
      done += parts[j];
      at += v[j].iov_len;
      if (!clv_udp_get(msgs, i, n, &q) || at >= q.len) { i++; at = 0; }
    }
  }
  return done;
}

static uint64_t sysabi_datagram(uint64_t s, uint8_t *buf, uint64_t bn, uint8_t *peer, uint64_t pn);
static uint64_t sysabi_recvBatch(uint64_t s, uint8_t *msgs, uint64_t mn, uint8_t *buf, uint64_t n, bool oracle) {
  uint64_t stride = n / (mn / 32), most = mn / 32 < CLV_UDP_BATCH ? mn / 32 : CLV_UDP_BATCH;
  if (stride > 65535) stride = 65535;
  if (oracle) {
    uint64_t k = 0;
    for (; k < most; k++) {
      uint64_t port = 50000 + clv_net_next, len = sysabi_datagram(s, buf + k * stride, stride, NULL, 0);
      if (len == CLV_AGAIN) return k ? k : CLV_AGAIN;
      clv_udp_put(msgs + 32 * k, NULL, (const uint8_t[]){127, 0, 0, 1}, port, 0, k * stride, len);
    }
    return k;
  }
  struct sockaddr_storage from[CLV_UDP_BATCH];
  struct iovec v[CLV_UDP_BATCH];
  clv_mmsg m[CLV_UDP_BATCH];
  for (uint64_t k = 0; k < most; k++) {
    v[k] = (struct iovec){buf + k * stride, (size_t)stride};
    memset(&m[k], 0, sizeof m[k]);
    m[k].msg_hdr.msg_name = &from[k];
    m[k].msg_hdr.msg_namelen = sizeof from[k];
    m[k].msg_hdr.msg_iov = &v[k];
    m[k].msg_hdr.msg_iovlen = 1;
  }
  ssize_t r;
  do {
#ifdef __linux__
    r = recvmmsg((int)(s - 1), m, (unsigned)most, MSG_WAITFORONE, NULL);
#else
    r = -1;
    errno = ENOSYS;
#ifdef __APPLE__
    if (recvmsg_x) r = recvmsg_x((int)(s - 1), m, (unsigned)most, 0);
#endif
    if (r < 0 && errno != EAGAIN && errno != EINTR) {
      ssize_t len = recvmsg((int)(s - 1), &m[0].msg_hdr, 0);
      r = len < 0 ? -1 : 1;
      if (len >= 0) m[0].msg_len = (size_t)len;
    }
#endif
  } while (r < 0 && errno == EINTR);
  if (r < 0) return clv_net_result(r);
  for (ssize_t k = 0; k < r; k++) {
    bool v6 = from[k].ss_family == AF_INET6;
    struct sockaddr_in *a4 = (struct sockaddr_in *)&from[k];
    struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)&from[k];
    clv_udp_put(msgs + 32 * k, v6 ? (uint8_t *)&a6->sin6_addr : NULL, v6 ? NULL : (uint8_t *)&a4->sin_addr,
                ntohs(v6 ? a6->sin6_port : a4->sin_port), v6 ? a6->sin6_scope_id : 0, (uint64_t)k * stride, m[k].msg_len);
  }
  return (uint64_t)r;
}

/* ---- JIT executable memory ---------------------------------------------------------- */

#define CLV_JIT_SLOTS 2048u
#define CLV_JIT_ALIVE (1ull << 31)
#define CLV_JIT_USES  0x7fffffffull
#define CLV_JIT_MAX_CODE (256ull * 1024ull * 1024ull)

typedef struct {
  _Atomic uint64_t st;
  void *ptr;
  size_t size;
} clv_jit_slot_t;

static pthread_mutex_t clv_jit_mu = PTHREAD_MUTEX_INITIALIZER;
static clv_jit_slot_t clv_jit_slots[CLV_JIT_SLOTS];
static uint64_t clv_jit_gen = 0;

static void clv_jit_advance(uint8_t *jit) {
  if (!jit) return;
  uint64_t ops;
  memcpy(&ops, jit + 8, 8);
  ops += 1;
  memcpy(jit + 8, &ops, 8);
}

static size_t clv_jit_page_align(size_t n) {
  long pg = sysconf(_SC_PAGESIZE);
  size_t p = (pg > 0) ? (size_t)pg : 16384u;
  if (p < 4096u) p = 4096u;
  return (n + p - 1u) & ~(p - 1u);
}

static void *clv_jit_acquire(uint64_t h, size_t *out_slot) {
  size_t slot = (size_t)(h & 0xffffffffu);
  uint64_t gen = h >> 32;
  if (slot == 0 || slot >= CLV_JIT_SLOTS || gen == 0 || gen > 0x7fffffffu) return NULL;
  clv_jit_slot_t *s = &clv_jit_slots[slot];
  uint64_t st = atomic_load_explicit(&s->st, memory_order_acquire);
  for (;;) {
    if ((st >> 32) != gen || (st & CLV_JIT_ALIVE) == 0) return NULL;
    if ((st & CLV_JIT_USES) >= CLV_JIT_USES) return NULL;
    if (atomic_compare_exchange_weak_explicit(&s->st, &st, st + 1u,
                                              memory_order_acq_rel, memory_order_acquire)) {
      *out_slot = slot;
      return s->ptr;
    }
  }
}

static void clv_jit_release(size_t slot) {
  clv_jit_slot_t *s = &clv_jit_slots[slot];
  uint64_t prev = atomic_fetch_sub_explicit(&s->st, 1u, memory_order_acq_rel);
  if ((prev & CLV_JIT_ALIVE) == 0 && (prev & CLV_JIT_USES) == 1u) {
    void *p = s->ptr;
    size_t sz = s->size;
    s->ptr = NULL;
    s->size = 0;
    atomic_store_explicit(&s->st, 0u, memory_order_release);
    if (p && sz) munmap(p, sz);
  }
}

uint64_t clever_jit_alloc(uint8_t *jit, uint8_t *code, uint64_t len) {
  clv_jit_advance(jit);
  if (!code || len == 0 || len > CLV_JIT_MAX_CODE) return 0;
  size_t mapped = clv_jit_page_align((size_t)len);
#if defined(__APPLE__) && defined(__aarch64__)
  void *p = mmap(NULL, mapped, PROT_READ | PROT_WRITE | PROT_EXEC,
                 MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
  if (p == MAP_FAILED) return 0;
  pthread_jit_write_protect_np(0);
  memcpy(p, code, (size_t)len);
  pthread_jit_write_protect_np(1);
  sys_icache_invalidate(p, (size_t)len);
#else
  void *p = mmap(NULL, mapped, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (p == MAP_FAILED) return 0;
  memcpy(p, code, (size_t)len);
  if (mprotect(p, mapped, PROT_READ | PROT_EXEC) != 0) {
    munmap(p, mapped);
    return 0;
  }
#if defined(__APPLE__)
  sys_icache_invalidate(p, (size_t)len);
#else
  __builtin___clear_cache((char *)p, (char *)p + len);
#endif
#endif
  pthread_mutex_lock(&clv_jit_mu);
  size_t slot = 0;
  for (size_t i = 1; i < CLV_JIT_SLOTS; i++) {
    if (atomic_load_explicit(&clv_jit_slots[i].st, memory_order_acquire) == 0) {
      slot = i;
      break;
    }
  }
  if (slot == 0) {
    pthread_mutex_unlock(&clv_jit_mu);
    munmap(p, mapped);
    return 0;
  }
  clv_jit_gen = (clv_jit_gen + 1u) & 0x7fffffffu;
  if (clv_jit_gen == 0) clv_jit_gen = 1u;
  uint64_t gen = clv_jit_gen;
  clv_jit_slots[slot].ptr = p;
  clv_jit_slots[slot].size = mapped;
  atomic_store_explicit(&clv_jit_slots[slot].st, (gen << 32) | CLV_JIT_ALIVE, memory_order_release);
  pthread_mutex_unlock(&clv_jit_mu);
  return (gen << 32) | (uint64_t)slot;
}

uint64_t clever_jit_call4(uint8_t *jit, uint64_t h, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3) {
  clv_jit_advance(jit);
  size_t slot = 0;
  void *p = clv_jit_acquire(h, &slot);
  if (!p) return 0;
  typedef uint64_t (*clv_jit_fn4_t)(uint64_t, uint64_t, uint64_t, uint64_t);
  clv_jit_fn4_t fn;
  memcpy(&fn, &p, sizeof fn);
  uint64_t res = fn(a0, a1, a2, a3);
  clv_jit_release(slot);
  return res;
}

uint64_t clever_jit_call_mem(uint8_t *jit, uint64_t h, uint8_t *mem, uint64_t len, uint64_t a0, uint64_t a1) {
  clv_jit_advance(jit);
  size_t slot = 0;
  void *p = clv_jit_acquire(h, &slot);
  if (!p) return 0;
  typedef uint64_t (*clv_jit_fnmem_t)(uint8_t *, uint64_t, uint64_t, uint64_t);
  clv_jit_fnmem_t fn;
  memcpy(&fn, &p, sizeof fn);
  uint64_t res = fn(mem, len, a0, a1);
  clv_jit_release(slot);
  return res;
}

uint64_t clever_jit_free(uint8_t *jit, uint64_t h) {
  clv_jit_advance(jit);
  size_t slot = (size_t)(h & 0xffffffffu);
  uint64_t gen = h >> 32;
  if (slot == 0 || slot >= CLV_JIT_SLOTS || gen == 0 || gen > 0x7fffffffu) return UINT64_MAX;
  clv_jit_slot_t *s = &clv_jit_slots[slot];
  pthread_mutex_lock(&clv_jit_mu);
  uint64_t st = atomic_load_explicit(&s->st, memory_order_acquire);
  for (;;) {
    if ((st >> 32) != gen || (st & CLV_JIT_ALIVE) == 0) {
      pthread_mutex_unlock(&clv_jit_mu);
      return UINT64_MAX;
    }
    uint64_t next = st & ~CLV_JIT_ALIVE;
    if (atomic_compare_exchange_weak_explicit(&s->st, &st, next,
                                              memory_order_acq_rel, memory_order_acquire)) {
      if ((next & CLV_JIT_USES) == 0) {
        void *p = s->ptr;
        size_t sz = s->size;
        s->ptr = NULL;
        s->size = 0;
        atomic_store_explicit(&s->st, 0u, memory_order_release);
        pthread_mutex_unlock(&clv_jit_mu);
        if (p && sz) munmap(p, sz);
      } else {
        pthread_mutex_unlock(&clv_jit_mu);
      }
      return 0;
    }
  }
}

/* ---- processes ---------------------------------------------------------------------- */

/* The record of a child (`Proc.runIn` owns its 128 bytes): words pid, standard output's and
 * standard error's read end (UINT64_MAX once closed), and the deadline in monotonic
 * nanoseconds (UINT64_MAX: none). As lib/std/src/sys/cleverlibc/proc.clvr. */
typedef struct { uint64_t pid, fd[2], deadline; } clv_proc;

/* Without pipe2 a pipe is inheritable for a moment: no other child may start then, or it
 * would hold the pipe open. */
static pthread_mutex_t clv_proc_mu = PTHREAD_MUTEX_INITIALIZER;

static void clv_proc_close(int *p) {
  for (int k = 0; k < 2; k++) if (p[k] >= 0) close(p[k]);
}
/* A close-on-exec pipe, never on descriptors 0 to 2, which the child replaces. */
static int clv_proc_pipe(int p[2]) {
#ifdef __linux__
  if (pipe2(p, O_CLOEXEC) != 0) { p[0] = p[1] = -1; return errno; }
#else
  if (pipe(p) != 0) { p[0] = p[1] = -1; return errno; }
#endif
  for (int k = 0; k < 2; k++) {
    if (p[k] < 3) {
      int fd = fcntl(p[k], F_DUPFD_CLOEXEC, 3), why = errno;
      if (fd < 0) return why;
      close(p[k]);
      p[k] = fd;
    } else if (fcntl(p[k], F_SETFD, FD_CLOEXEC) != 0) return errno;
  }
  return 0;
}
/* The child of a process that may have threads: async-signal-safe calls only. */
static _Noreturn void clv_proc_child(const char *path, char **argv, const char *cwd, int out, int err, int report) {
  setpgid(0, 0);
  sigset_t none;
  sigemptyset(&none);
  signal(SIGPIPE, SIG_DFL);
  sigprocmask(SIG_SETMASK, &none, NULL);
  if (!*cwd || chdir(cwd) == 0) {
    int in = open("/dev/null", O_RDONLY);
    if (in >= 0 && (in == 0 || dup2(in, 0) == 0) && dup2(out, 1) == 1 && dup2(err, 2) == 2) {
      if (in > 2) close(in);
      execv(path, argv);
    }
  }
  int why = errno;
  ssize_t r = write(report, &why, sizeof why);
  (void)r;
  _exit(127);
}
static int clv_proc_reap(pid_t pid, int *st) {
  pid_t r;
  do { r = waitpid(pid, st, 0); } while (r < 0 && errno == EINTR);
  return r == pid;
}

uint64_t clever_io_proc_start(uint8_t *proc, uint8_t *args, uint64_t n, uint64_t count, uint8_t *path, uint64_t pn,
                              uint8_t *cwd, uint64_t cn, uint64_t ms, uint8_t *rec, uint64_t rn) {
  (void)pn; (void)cn; (void)rn;
  clv_jit_advance(proc);
  if (count >= SIZE_MAX / sizeof(char *) - 1) return E2BIG;
  char **argv = malloc((size_t)(count + 1) * sizeof *argv);
  if (!argv) return ENOMEM;
  uint64_t at = 0;
  for (uint64_t i = 0; i < count && at < n; i++) {
    argv[i] = (char *)args + at;
    at += strlen(argv[i]) + 1;
  }
  argv[count] = NULL;
  int out[2] = {-1, -1}, err[2] = {-1, -1}, report[2] = {-1, -1};
  pid_t pid = -1;
  pthread_mutex_lock(&clv_proc_mu);
  int why = clv_proc_pipe(out);
  if (!why) why = clv_proc_pipe(err);
  if (!why) why = clv_proc_pipe(report);
  if (!why) {
    pid = fork();
    if (pid == 0) clv_proc_child((char *)path, argv, (char *)cwd, out[1], err[1], report[1]);
    if (pid < 0) why = errno;
  }
  pthread_mutex_unlock(&clv_proc_mu);
  free(argv);
  if (pid > 0) {
    /* exec closes the child's end; before that, only a failure writes to it */
    close(report[1]);
    report[1] = -1;
    ssize_t r;
    do { r = read(report[0], &why, sizeof why); } while (r < 0 && errno == EINTR);
    if (r != sizeof why) why = 0;
    else { int st; clv_proc_reap(pid, &st); if (!why) why = EIO; }
  }
  clv_proc_close(report);
  if (why) {
    clv_proc_close(out);
    clv_proc_close(err);
    return (uint64_t)why;
  }
  close(out[1]);
  close(err[1]);
  uint64_t now = sysabi_clock(false);
  clv_proc p = {(uint64_t)pid, {(uint64_t)out[0], (uint64_t)err[0]},
                ms > (UINT64_MAX - 1 - now) / 1000000 ? UINT64_MAX : now + ms * 1000000};
  memcpy(rec, &p, sizeof p);
  return 0;
}

/* Milliseconds until the deadline, rounded up and at most `most`; 0 once it has passed. */
static int clv_proc_left(const clv_proc *p, int most) {
  if (p->deadline == UINT64_MAX) return most;
  uint64_t now = sysabi_clock(false);
  if (now >= p->deadline) return 0;
  uint64_t ms = (p->deadline - now - 1) / 1000000 + 1;
  return ms < (uint64_t)most ? (int)ms : most;
}

uint64_t clever_io_proc_next(uint8_t *proc, uint8_t *rec, uint64_t rn, uint8_t *buf, uint64_t n) {
  (void)rn;
  clv_jit_advance(proc);
  clv_proc p;
  memcpy(&p, rec, sizeof p);
  while (p.fd[0] != UINT64_MAX || p.fd[1] != UINT64_MAX) {
    int left = clv_proc_left(&p, 1000000);
    if (left == 0) return UINT64_MAX;
    struct pollfd pf[2] = {{(int)p.fd[0], POLLIN, 0}, {(int)p.fd[1], POLLIN, 0}};
    if (poll(pf, 2, left) <= 0) continue;
    for (int k = 0; k < 2; k++) {
      if (p.fd[k] == UINT64_MAX || !pf[k].revents) continue;
      ssize_t r = read(pf[k].fd, buf, clv_io_chunk(n));
      if (r > 0) return ((uint64_t)(k + 1) << 32) | (uint64_t)r;
      if (r < 0 && errno == EINTR) continue;
      close(pf[k].fd);
      p.fd[k] = UINT64_MAX;
      memcpy(rec, &p, sizeof p);
    }
  }
  return 0;
}

uint64_t clever_io_proc_finish(uint8_t *proc, uint8_t *rec, uint64_t rn, uint64_t late) {
  (void)rn;
  clv_jit_advance(proc);
  clv_proc p;
  memcpy(&p, rec, sizeof p);
  for (int k = 0; k < 2; k++) if (p.fd[k] != UINT64_MAX) close((int)p.fd[k]);
  pid_t pid = (pid_t)p.pid;
  int st = 0;
  /* a child that closed its output may still run: look again, ever less often */
  if (!late && p.deadline != UINT64_MAX) {
    for (int step = 1;; step = step < 16 ? step * 2 : 16) {
      pid_t r = waitpid(pid, &st, WNOHANG);
      if (r == pid) goto done;
      if (r < 0 && errno != EINTR) return UINT64_MAX;
      int left = clv_proc_left(&p, step);
      if (left == 0) break;
      poll(NULL, 0, left);
    }
    late = 1;
  }
  /* not reaped yet, so its process group's number is still its own */
  if (late) kill(-pid, SIGKILL);
  if (!clv_proc_reap(pid, &st)) return UINT64_MAX;
done:
  return (WIFSIGNALED(st) ? 128u + (uint64_t)WTERMSIG(st) : (uint64_t)WEXITSTATUS(st)) | (late ? 256u : 0u);
}
