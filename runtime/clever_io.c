/* Clever standard capabilities, C host (SPEC-v3 §4.4, §4.9): the members of
 * Clever/Prelude/io.clvr for a native executable (`clever c F.clvr --exe -o F`, which appends
 * this file and an entry point to the program's C). Each function receives the address of
 * its capability's model value and keeps it up to date, as the interpreter's host functions
 * do (Clever/Flow/Interp.lean, `ioCall`): OutLog {stream, bytes, lines}, InPos {stream, pos},
 * ClockAt {next, stream}, RngAt {next}, each field a little-endian 64-bit word.
 *
 * Clock and randomness: with CLEVER_CLOCK=T set, the n-th reading is T + n; with
 * CLEVER_SEED=S set, the n-th random word is SplitMix64 of S + (n + 1) * 0x9E3779B97F4A7C15
 * (both as in the interpreter, `clever run --clock T --seed S`). Otherwise the clock is
 * CLOCK_MONOTONIC in nanoseconds and the words come from the operating system.
 *
 * A `&Bytes` argument of an extern is `(ptr, len)`, as for every v1 slice (SPEC-v3 §2.4).
 *
 * Files (`Fs`, model FsAt {dir, ro, ops}): confined to the run's root, CLEVER_ROOT or else the
 * current directory; a path is relative, its components neither empty, `.` nor `..` (as in the
 * interpreter). Directory handle 0 is the root, `under` adds one per directory (one per
 * distinct directory: the same directory again gives the same handle). All path traversal
 * starts at pinned directory fds and follows no symbolic link: one openat with O_NOFOLLOW_ANY
 * (macOS 11+) or openat2 RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS (Linux 5.6+), else step-by-step
 * openat(..., O_NOFOLLOW | O_DIRECTORY | O_CLOEXEC), so symlinks inside CLEVER_ROOT can never
 * escape the sandbox.
 * Network (`Net`, model NetAt {stream, ops}): TCP over IPv4/IPv6, listeners on loopback or an
 * explicit address; handles are tracked file descriptors + 1. With CLEVER_NET=FILE set, the
 * network is the oracle the interpreter runs (`clever run --net FILE`): one peer per line of
 * FILE, in the order connections are made, its sends written to standard error as
 * `net H: <bytes>`.
 * Readiness (SPEC-v3 §4.13, amended 2026-11-13): `poller` is a kqueue (epoll on Linux), `watch`
 * makes a handle non-blocking and sets what the poller reports for it, `wait` fills 16-byte
 * events (handle, flags: 1 readable, 2 writable, 4 the peer closed, 8 an error). On a
 * non-blocking handle `recv`, `send` and `accept` answer CLV_AGAIN / 0 instead of blocking.
 * Under the oracle a listener is readable while peers are left, a watched connection is
 * readable (and writable, when asked) until it is closed, and `wait` answers CLV_FAIL when no
 * watched handle will ever be ready (the network has ended). SIGPIPE is ignored.
 * Arguments (`Io.args`): the process's, after the program name; `Io.args.env` reads the
 * process's environment.
 *
 * Added 2026-11-15 (SPEC-v3 §4.13, stream `std-sys`): `In.read` (standard input as a stream),
 * `Clock.wallNow` (CLOCK_REALTIME; with CLEVER_CLOCK=T the n-th reading of either clock is
 * T + n), files opened to read and write (mode 3), `readAt`/`writeAt` (pread/pwrite), `seek`,
 * `truncate`, `sync` (F_FULLFSYNC on macOS, fsync elsewhere), `syncDir`, `rename`, `mtime`;
 * `listenOn` (an explicit IPv4 or IPv6 address), IPv6 `connect`, `connectTimeout` and
 * `recvTimeout` (poll(2)), `shutdown` (of the write half), `setNoDelay`, `peerAddr`. Under
 * the network oracle peer k is at 127.0.0.1:(50000 + k), as in the interpreter. */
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
#include <termios.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/epoll.h>
#include <sys/sendfile.h>
#include <sys/syscall.h>
#else
#include <sys/event.h>
#if defined(__APPLE__)
#include <sys/mount.h>
#endif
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
static void clv_io_st(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static char *clv_io_strdup(const char *s) {
  size_t len = strlen(s);
  char *copy = malloc(len + 1);
  if (copy) memcpy(copy, s, len + 1);
  return copy;
}

static void clv_io_out(uint8_t *log, const uint8_t *data, uint64_t n, int nl) {
  FILE *f = clv_io_ld(log) == 2 ? stderr : stdout;
  uint64_t written = 0;
  if (n) {
    if (n > (uint64_t)SIZE_MAX) return;
    written = (uint64_t)fwrite(data, 1, (size_t)n, f);
  }
  uint64_t nl_written = 0;
  if (nl && written == n) {
    if (fputc('\n', f) != EOF) nl_written = 1;
  }
  clv_io_st(log + 8, clv_io_ld(log + 8) + written + nl_written);
  clv_io_st(log + 16, clv_io_ld(log + 16) + nl_written);
}

void clever_io_write(uint8_t *a0, uint8_t *a1, uint64_t a2) { clv_io_out(a0, a1, a2, 0); }

void clever_io_println(uint8_t *a0, uint8_t *a1, uint64_t a2) { clv_io_out(a0, a1, a2, 1); }

void clever_io_print_u64(uint8_t *a0, uint64_t a1) {
  char buf[24];
  int n = snprintf(buf, sizeof buf, "%llu", (unsigned long long)a1);
  if (n < 0) return;
  clv_io_out(a0, (const uint8_t *)buf, (uint64_t)n, 1);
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

uint64_t clever_io_read(uint8_t *a0, uint8_t *buf, uint64_t n) {
  if (clv_io_ld(a0) != 0 || n == 0 || n > (uint64_t)SIZE_MAX) return 0;
  uint64_t k = (uint64_t)fread(buf, 1, (size_t)n, stdin);
  clv_io_st(a0 + 8, clv_io_ld(a0 + 8) + k);
  return k;
}

uint64_t clever_io_read_byte(uint8_t *a0) {
  if (clv_io_ld(a0) != 0) return 256;
  int c = getchar();
  if (c == EOF) return 256;
  clv_io_st(a0 + 8, clv_io_ld(a0 + 8) + 1);
  return (uint64_t)(unsigned char)c;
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

uint64_t clever_io_clock_now(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0);
  clv_io_st(a0, n + 1);
  pthread_once(&clv_io_clock_once, clv_io_init_clock);
  if (clv_io_clock_set) return clv_io_clock0 + n;
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

uint64_t clever_io_wall_now(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0);
  clv_io_st(a0, n + 1);
  pthread_once(&clv_io_clock_once, clv_io_init_clock);
  if (clv_io_clock_set) return clv_io_clock0 + n;
  struct timespec ts;
  if (clock_gettime(CLOCK_REALTIME, &ts) != 0) return 0;
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

uint64_t clever_io_clock_deadline(uint8_t *a0, uint64_t ms) {
  uint64_t n = clv_io_ld(a0);
  clv_io_st(a0, n + 1);
  pthread_once(&clv_io_clock_once, clv_io_init_clock);
  /* Under CLEVER_CLOCK=T (deterministic test), return 0 so timers never stall waiting on wall/monotonic time. */
  if (clv_io_clock_set) return 0;
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
  uint64_t now = (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
  uint64_t max60 = (((uint64_t)1 << 60) - 1);
  if (ms == 0) return now < max60 ? now : max60;
  uint64_t add = ms > max60 / 1000000u ? max60 : ms * 1000000u;
  uint64_t dl = (now > max60 - add) ? max60 : now + add;
  return dl;
}

static inline uint64_t clv_splitmix64(uint64_t seed, uint64_t n) {
  uint64_t z = seed + (n + 1) * UINT64_C(0x9E3779B97F4A7C15);
  z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
  z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
  return z ^ (z >> 31);
}

static inline uint64_t clv_rng_seed(uint8_t *a0) {
  uint64_t stream = clv_io_ld(a0 + 8);
  return stream == 0 ? clv_io_seed0 : (clv_io_seed0 ^ (stream * UINT64_C(0xD1B54A32D192ED03)));
}

uint64_t clever_io_random(uint8_t *a0) {
  uint64_t n = clv_io_ld(a0);
  clv_io_st(a0, n + 1);
  pthread_once(&clv_io_seed_once, clv_io_init_seed);
  if (clv_io_seed_set) return clv_splitmix64(clv_rng_seed(a0), n);
  uint64_t r;
#ifdef __APPLE__
  arc4random_buf(&r, sizeof r);
#else
  if (getentropy(&r, sizeof r) != 0) abort();
#endif
  return r;
}

uint64_t clever_io_random_fill(uint8_t *a0, uint8_t *buf, uint64_t len) {
  uint64_t n = clv_io_ld(a0);
  uint64_t words = len ? ((len - 1) / 8 + 1) : 0;
  clv_io_st(a0, n + words);
  if (len == 0 || !buf || len > (uint64_t)SIZE_MAX) return 0;
  pthread_once(&clv_io_seed_once, clv_io_init_seed);
  if (clv_io_seed_set) {
    uint64_t seed = clv_rng_seed(a0);
    uint64_t off = 0;
    for (uint64_t w = 0; w < words; w++) {
      uint64_t v = clv_splitmix64(seed, n + w);
      uint64_t rem = len - off;
      size_t cp = rem < 8 ? (size_t)rem : 8;
      memcpy(buf + off, &v, cp);
      off += cp;
    }
    return len;
  }
#ifdef __APPLE__
  arc4random_buf(buf, (size_t)len);
#else
  uint64_t off = 0;
  while (off < len) {
    size_t chunk = (len - off > 256) ? 256 : (size_t)(len - off);
    if (getentropy(buf + off, chunk) != 0) abort();
    off += chunk;
  }
#endif
  return len;
}

/* ---- arguments ---------------------------------------------------------------------- */

static int clv_io_argc;
static char **clv_io_argv;

uint64_t ioArgCount(void) { return (uint64_t)clv_io_argc; }
/* A run's processor count is fixed, like its arguments. Sandboxed executables
 * initialize it before the kernel restricts sysctl and /proc access. */
static pthread_once_t clv_cpu_once = PTHREAD_ONCE_INIT;
static uint64_t clv_cpu_count;
static void clv_cpu_init(void) {
  long n = sysconf(_SC_NPROCESSORS_ONLN);
  clv_cpu_count = n > 0 ? (uint64_t)n : 1u;
}
uint64_t ioCpuCount(void) {
  pthread_once(&clv_cpu_once, clv_cpu_init);
  return clv_cpu_count;
}
uint64_t ioArgLen(uint64_t i) { return i < (uint64_t)clv_io_argc ? strlen(clv_io_argv[i]) : 0; }
uint64_t ioArgByte(uint64_t i, uint64_t k) {
  return i < (uint64_t)clv_io_argc && k < strlen(clv_io_argv[i]) ? (unsigned char)clv_io_argv[i][k] : 0;
}

/* the value of environment variable `name` (n bytes), or 0 when it is not set */
static const char *clv_io_getenv(const uint8_t *p, uint64_t n) {
  char name[256];
  if (n >= sizeof name || (n && !p) || (n && memchr(p, 0, (size_t)n))) return 0;
  if (n) memcpy(name, p, (size_t)n);
  name[n] = 0;
  return getenv(name);
}
uint64_t ioEnvLen(uint8_t *p, uint64_t n) {
  const char *v = clv_io_getenv(p, n);
  return v ? strlen(v) : UINT64_MAX;
}
uint64_t ioEnvByte(uint8_t *p, uint64_t n, uint64_t k) {
  const char *v = clv_io_getenv(p, n);
  return v && k < strlen(v) ? (unsigned char)v[k] : 0;
}

/* ---- files -------------------------------------------------------------------------- */

#define CLV_FAIL UINT64_MAX
#define CLV_AGAIN (UINT64_MAX - 1)

/* Lock-free two-level atomic descriptor table (grow-only chunks, never freed):
 * 1024 chunks * 1024 slots = 1,048,576 tracked file descriptors with zero mutex contention
 * on the hot read/write/recv/send/watch paths and zero data races under TSan/ASan. */
#define CLV_FD_CHUNK_SHIFT 10u
#define CLV_FD_CHUNK_SIZE  (1u << CLV_FD_CHUNK_SHIFT)
#define CLV_FD_CHUNK_MASK  (CLV_FD_CHUNK_SIZE - 1u)
#define CLV_FD_MAX_CHUNKS  1024u

typedef struct {
  _Atomic uint8_t entries[CLV_FD_CHUNK_SIZE];
} clv_fd_chunk_t;

static inline uint8_t clv_fdtbl_get(_Atomic(clv_fd_chunk_t *) *chunks, uint64_t h) {
  if (h == 0 || h - 1 > (uint64_t)INT_MAX) return 0;
  size_t idx = (size_t)(h - 1);
  size_t c = idx >> CLV_FD_CHUNK_SHIFT;
  if (c >= CLV_FD_MAX_CHUNKS) return 0;
  clv_fd_chunk_t *ch = atomic_load_explicit(&chunks[c], memory_order_acquire);
  if (!ch) return 0;
  return atomic_load_explicit(&ch->entries[idx & CLV_FD_CHUNK_MASK], memory_order_acquire);
}

static int clv_fdtbl_set(_Atomic(clv_fd_chunk_t *) *chunks, pthread_mutex_t *mu, int fd, uint8_t val) {
  if (fd < 0) return 0;
  size_t idx = (size_t)fd;
  size_t c = idx >> CLV_FD_CHUNK_SHIFT;
  if (c >= CLV_FD_MAX_CHUNKS) return 0;
  clv_fd_chunk_t *ch = atomic_load_explicit(&chunks[c], memory_order_acquire);
  if (!ch) {
    pthread_mutex_lock(mu);
    ch = atomic_load_explicit(&chunks[c], memory_order_relaxed);
    if (!ch) {
      ch = calloc(1, sizeof(clv_fd_chunk_t));
      if (!ch) {
        pthread_mutex_unlock(mu);
        return 0;
      }
      atomic_store_explicit(&chunks[c], ch, memory_order_release);
    }
    pthread_mutex_unlock(mu);
  }
  atomic_store_explicit(&ch->entries[idx & CLV_FD_CHUNK_MASK], val, memory_order_release);
  return 1;
}

static uint8_t clv_fdtbl_clear(_Atomic(clv_fd_chunk_t *) *chunks, uint64_t h) {
  if (h == 0 || h - 1 > (uint64_t)INT_MAX) return 0;
  size_t idx = (size_t)(h - 1);
  size_t c = idx >> CLV_FD_CHUNK_SHIFT;
  if (c >= CLV_FD_MAX_CHUNKS) return 0;
  clv_fd_chunk_t *ch = atomic_load_explicit(&chunks[c], memory_order_acquire);
  if (!ch) return 0;
  return atomic_exchange_explicit(&ch->entries[idx & CLV_FD_CHUNK_MASK], 0, memory_order_acq_rel);
}

/* Directory handles (`openDir`, what `under` and `withUnder` are built on). A handle is
 * (generation << 32 | slot); slot 0 is the run's root, never released. A slot's `st` holds
 * its generation (bits 32..62), CLV_DIR_ALIVE while a view holds it (`views` > 0, counted
 * under clv_fs_mu: one per `openDir` that answered it, one less per `Fs.release`) and how
 * many operations use its descriptor now (bits 0..30). An operation takes a use when it
 * looks the handle up and gives it back when this thread starts its next file operation
 * (clv_fs_op), so a descriptor is never closed while an operation works below it; the slot
 * is freed (descriptor closed, slot reused with the next generation) by whoever sees it
 * neither alive nor used. A released handle, or one of an older generation, fails. */
#define CLV_DIR_ALIVE (1ull << 31)
#define CLV_DIR_USES 0x7fffffffull
typedef struct {
  _Atomic int fds[CLV_FD_CHUNK_SIZE]; /* stored as dirfd + 1; 0 = unassigned */
  _Atomic uint64_t st[CLV_FD_CHUNK_SIZE];
  size_t views[CLV_FD_CHUNK_SIZE];    /* under clv_fs_mu */
  dev_t dev[CLV_FD_CHUNK_SIZE];       /* under clv_fs_mu: the directory, for the pin table */
  ino_t ino[CLV_FD_CHUNK_SIZE];
  uint8_t pinned[CLV_FD_CHUNK_SIZE];  /* under clv_fs_mu: in the pin table */
#if defined(__APPLE__)
  _Atomic uint8_t fs_flags[CLV_FD_CHUNK_SIZE]; /* 0 = unknown; bit 0 = init, bit 1 = pure APFS, bit 2 = single dev */
  _Atomic dev_t root_dev[CLV_FD_CHUNK_SIZE];
#endif
} clv_dir_chunk_t;

static pthread_mutex_t clv_fs_mu = PTHREAD_MUTEX_INITIALIZER;
static _Atomic(clv_dir_chunk_t *) clv_fs_dir_chunks[CLV_FD_MAX_CHUNKS]; /* dir handle -> pinned dirfd + 1 */
static _Atomic size_t clv_fs_ndirs = 0;   /* slots ever used */
static size_t *clv_fs_dir_frees, clv_fs_ndir_free, clv_fs_capdir_free; /* under clv_fs_mu */
static _Atomic(clv_fd_chunk_t *) clv_fs_mode_chunks[CLV_FD_MAX_CHUNKS]; /* fd -> mode + 1 */

/* Per-thread directory listing cache (pthread TLS) to avoid O(N^2 log N) re-scans when
 * iterating entries k = 0..N-1 with zero lock contention or cross-thread eviction under
 * concurrent Fs.split() walks. Invalidated lock-free by bumping clv_fs_dcache_gen. */
typedef struct {
  int valid;
  uint64_t gen;
  uint64_t dir;
  char *path;
  size_t path_len;
  dev_t dev;
  ino_t ino;
  int64_t mtime_sec, mtime_nsec;
  int64_t ctime_sec, ctime_nsec;
  char **names;
  size_t count;
  uint64_t last_k;  /* the entry answered last */
} clv_fs_dir_cache_t;

static _Atomic uint64_t clv_fs_dcache_gen = 1;
static pthread_key_t clv_fs_dcache_key;
static pthread_once_t clv_fs_dcache_once = PTHREAD_ONCE_INIT;
static int clv_fs_dcache_key_ok = 0;

static void clv_fs_dcache_clear(clv_fs_dir_cache_t *c) {
  if (!c || !c->valid) return;
  free(c->path);
  for (size_t i = 0; i < c->count; i++) free(c->names[i]);
  free(c->names);
  memset(c, 0, sizeof *c);
}

static void clv_fs_dcache_destroy(void *p) {
  clv_fs_dir_cache_t *c = (clv_fs_dir_cache_t *)p;
  if (!c) return;
  clv_fs_dcache_clear(c);
  free(c);
}

static void clv_fs_dcache_init_key(void) {
  if (pthread_key_create(&clv_fs_dcache_key, clv_fs_dcache_destroy) == 0)
    clv_fs_dcache_key_ok = 1;
}

static clv_fs_dir_cache_t *clv_fs_dcache_tls(void) {
  pthread_once(&clv_fs_dcache_once, clv_fs_dcache_init_key);
  if (!clv_fs_dcache_key_ok) return NULL;
  clv_fs_dir_cache_t *c = (clv_fs_dir_cache_t *)pthread_getspecific(clv_fs_dcache_key);
  if (!c) {
    c = calloc(1, sizeof *c);
    if (!c) return NULL;
    if (pthread_setspecific(clv_fs_dcache_key, c) != 0) {
      free(c);
      return NULL;
    }
  }
  return c;
}

static inline void clv_fs_dcache_invalidate(void) {
  atomic_fetch_add_explicit(&clv_fs_dcache_gen, 1, memory_order_release);
}

static clv_dir_chunk_t *clv_fs_dir_chunk(size_t idx) {
  size_t c = idx >> CLV_FD_CHUNK_SHIFT;
  if (c >= CLV_FD_MAX_CHUNKS) return 0;
  return atomic_load_explicit(&clv_fs_dir_chunks[c], memory_order_acquire);
}

/* slot `idx` holds `fd` with generation `gen`, one view, no use (clv_fs_mu held) */
static int clv_fs_dir_set_locked(size_t idx, int fd, uint64_t gen) {
  if (fd < 0) return 0;
  size_t c = idx >> CLV_FD_CHUNK_SHIFT;
  if (c >= CLV_FD_MAX_CHUNKS) return 0;
  clv_dir_chunk_t *ch = atomic_load_explicit(&clv_fs_dir_chunks[c], memory_order_relaxed);
  if (!ch) {
    ch = calloc(1, sizeof(clv_dir_chunk_t));
    if (!ch) return 0;
    atomic_store_explicit(&clv_fs_dir_chunks[c], ch, memory_order_release);
  }
  size_t i = idx & CLV_FD_CHUNK_MASK;
  ch->views[i] = 1;
  ch->pinned[i] = 0;
#if defined(__APPLE__)
  atomic_store_explicit(&ch->fs_flags[i], 0, memory_order_relaxed);
#endif
  atomic_store_explicit(&ch->fds[i], fd + 1, memory_order_release);
  atomic_store_explicit(&ch->st[i], (gen << 32) | CLV_DIR_ALIVE, memory_order_release);
  return 1;
}

static int clv_fs_set_mode(int fd, uint64_t mode) {
  return clv_fdtbl_set(clv_fs_mode_chunks, &clv_fs_mu, fd, (uint8_t)mode);
}

/* the mode of open file handle h (0..3), or -1 if invalid/untracked/out-of-range (lock-free) */
static inline int clv_fs_mode(uint64_t h) {
  uint8_t v = clv_fdtbl_get(clv_fs_mode_chunks, h);
  return v ? (int)v - 1 : -1;
}

static const char *clv_fs_root(void) {
  const char *r = getenv("CLEVER_ROOT");
  return r && *r ? r : ".";
}

static int clv_fs_init_root(void) {
  pthread_mutex_lock(&clv_fs_mu);
  if (atomic_load_explicit(&clv_fs_ndirs, memory_order_relaxed) == 0) {
    const char *r = clv_fs_root();
    int rfd = open(r, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (rfd < 0) {
      pthread_mutex_unlock(&clv_fs_mu);
      return -1;
    }
    if (!clv_fs_dir_set_locked(0, rfd, 0)) {
      close(rfd);
      pthread_mutex_unlock(&clv_fs_mu);
      return -1;
    }
    atomic_store_explicit(&clv_fs_ndirs, 1, memory_order_release);
  }
  pthread_mutex_unlock(&clv_fs_mu);
  return 0;
}

/* What this thread's current file operation uses (directory handles and scans), given back
 * when it starts its next one (clv_fs_op) or ends. At most a few per operation; past
 * CLV_HELD_MAX a use is kept for good (its descriptor stays open: never closed in use). */
#define CLV_HELD_MAX 8
typedef struct { uint64_t id; int scan; } clv_held_t;
static _Thread_local clv_held_t clv_held[CLV_HELD_MAX];
static _Thread_local int clv_nheld;
static _Thread_local int clv_held_reg;
static pthread_key_t clv_held_key;
static pthread_once_t clv_held_once = PTHREAD_ONCE_INIT;
static void clv_fs_drop_held(void);
static void clv_scan_flush_tfree(void);
static void clv_held_exit(void *p) { (void)p; clv_fs_drop_held(); clv_scan_flush_tfree(); }
static void clv_held_init(void) { (void)pthread_key_create(&clv_held_key, clv_held_exit); }
static inline void clv_held_ensure_key(void) {
  if (!clv_held_reg) {
    clv_held_reg = 1;
    pthread_once(&clv_held_once, clv_held_init);
    (void)pthread_setspecific(clv_held_key, (void *)1);
  }
}
static void clv_fs_hold(uint64_t id, int scan) {
  clv_held_ensure_key();
  if (clv_nheld < CLV_HELD_MAX) clv_held[clv_nheld++] = (clv_held_t){id, scan};
}

static void clv_fs_dir_free(uint64_t id);

/* the descriptor of directory handle `dir`, used by this thread's operation until its next
 * one, or -1 (no such handle, or released). Lock-free: no mutex, no system call. */
static int clv_fs_pin_dirfd(uint64_t dir) {
  size_t n = atomic_load_explicit(&clv_fs_ndirs, memory_order_acquire);
  if (n == 0) {
    if (clv_fs_init_root() != 0) return -1;
    n = atomic_load_explicit(&clv_fs_ndirs, memory_order_acquire);
  }
  size_t idx = (size_t)(dir & 0xffffffffu);
  uint64_t gen = dir >> 32;
  if (idx >= n || gen > 0x7fffffffu) return -1;
  clv_dir_chunk_t *ch = clv_fs_dir_chunk(idx);
  if (!ch) return -1;
  size_t i = idx & CLV_FD_CHUNK_MASK;
  if (idx == 0) { /* the root: never released */
    if (dir != 0) return -1;
    int v = atomic_load_explicit(&ch->fds[0], memory_order_acquire);
    return v > 0 ? v - 1 : -1;
  }
  uint64_t s = atomic_load_explicit(&ch->st[i], memory_order_acquire);
  for (;;) {
    if ((s >> 32) != gen || !(s & CLV_DIR_ALIVE) || (s & CLV_DIR_USES) == CLV_DIR_USES) return -1;
    if (atomic_compare_exchange_weak_explicit(&ch->st[i], &s, s + 1, memory_order_acq_rel,
                                              memory_order_acquire))
      break;
  }
  clv_fs_hold(dir, 0);
  int v = atomic_load_explicit(&ch->fds[i], memory_order_acquire);
  return v > 0 ? v - 1 : -1;
}

/* is directory handle `dir` a view's (not released)? */
static int clv_fs_dir_live(uint64_t dir) {
  if (dir == 0) return 1;
  size_t idx = (size_t)(dir & 0xffffffffu);
  if (idx == 0 || idx >= atomic_load_explicit(&clv_fs_ndirs, memory_order_acquire)) return 0;
  clv_dir_chunk_t *ch = clv_fs_dir_chunk(idx);
  if (!ch) return 0;
  uint64_t s = atomic_load_explicit(&ch->st[idx & CLV_FD_CHUNK_MASK], memory_order_acquire);
  return (s >> 32) == (dir >> 32) && (s & CLV_DIR_ALIVE);
}

/* a use of directory handle `dir` given back: the last one of a released handle frees it */
static void clv_fs_dir_unuse(uint64_t dir) {
  size_t idx = (size_t)(dir & 0xffffffffu);
  clv_dir_chunk_t *ch = clv_fs_dir_chunk(idx);
  if (!ch || idx == 0) return;
  uint64_t old = atomic_fetch_sub_explicit(&ch->st[idx & CLV_FD_CHUNK_MASK], 1, memory_order_acq_rel);
  if ((old & CLV_DIR_USES) == 1 && !(old & CLV_DIR_ALIVE)) clv_fs_dir_free(dir);
}

/* Validate relative path `rel` (n bytes): non-empty, no NUL, no leading/trailing/double '/',
 * no '.' or '..' components. */
static int clv_fs_valid_rel(const uint8_t *rel, uint64_t n) {
  if (n == 0 || !rel || n > (uint64_t)SIZE_MAX) return 0;
  uint64_t start = 0;
  for (uint64_t i = 0; i <= n; i++) {
    if (i == n || rel[i] == '/') {
      uint64_t len = i - start;
      if (len == 0) return 0;
      if (len == 1 && rel[start] == '.') return 0;
      if (len == 2 && rel[start] == '.' && rel[start + 1] == '.') return 0;
      start = i + 1;
    } else if (rel[i] == 0) return 0;
  }
  return 1;
}

/* Copy slice [p, p+len) into stack buffer if it fits, else heap-allocate. Returns 0 on OOM. */
static char *clv_fs_copy_comp(const uint8_t *p, uint64_t len, char *stack_buf, size_t stack_sz) {
  if (len < stack_sz) {
    memcpy(stack_buf, p, (size_t)len);
    stack_buf[len] = 0;
    return stack_buf;
  }
  if (len >= (uint64_t)SIZE_MAX) return 0;
  char *buf = malloc((size_t)len + 1);
  if (!buf) return 0;
  memcpy(buf, p, (size_t)len);
  buf[len] = 0;
  return buf;
}

/* One directory component below `dir`: O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC, and
 * for a folder that may be entered but not listed (mode 0311, or macOS's ~/.Trash without Full
 * Disk Access) a search-only handle, enough for names below it, not for listing it. */
static int clv_fs_openat_dir(int dir, const char *comp) {
  int fd = openat(dir, comp, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
#if defined(O_SEARCH)
  if (fd < 0 && (errno == EACCES || errno == EPERM))
    fd = openat(dir, comp, O_SEARCH | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
#elif defined(O_PATH)
  if (fd < 0 && (errno == EACCES || errno == EPERM))
    fd = openat(dir, comp, O_PATH | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
#endif
  return fd;
}

/* A directory several components below `base` opened in one system call that refuses every
 * symbolic link on the way, the last component included, and never leaves `base` (the path is
 * relative and holds no `.` or `..`, clv_fs_valid_rel): O_NOFOLLOW_ANY on macOS 11 and later,
 * openat2 with RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS on Linux 5.6 and later. It reaches what
 * the component walk below reaches, with one open in place of one per component (and one
 * close each). Answers the handle, or -1 with errno for an answer the walk would give too
 * (missing, not a folder, a link, no permission, out of descriptors or memory), or -2 when the
 * call is not there or answered otherwise (the caller walks: same answers as before). */
#if defined(__APPLE__) && !defined(O_NOFOLLOW_ANY)
#define O_NOFOLLOW_ANY 0x20000000
#endif
#if defined(__linux__) && !defined(SYS_openat2) && defined(__NR_openat2)
#define SYS_openat2 __NR_openat2
#endif
#if defined(__APPLE__) || (defined(__linux__) && defined(SYS_openat2))
#define CLV_FS_BENEATH 1
#include <sys/utsname.h>
static _Atomic int clv_fs_beneath_ok = -1; /* -1 untried, 0 unavailable, 1 available */
static int clv_fs_beneath_avail(void) {
  int ok = atomic_load_explicit(&clv_fs_beneath_ok, memory_order_relaxed);
  if (ok >= 0) return ok;
#if defined(__APPLE__)
  /* an older kernel may ignore an unknown open flag: only Darwin 20 (macOS 11) and later */
  struct utsname u;
  ok = uname(&u) == 0 && atoi(u.release) >= 20;
#else
  ok = 1; /* the first ENOSYS turns it off */
#endif
  const char *w = getenv("CLEVER_FS_WALK"); /* tests: the component walk alone */
  if (w && *w && *w != '0') ok = 0;
  atomic_store_explicit(&clv_fs_beneath_ok, ok, memory_order_relaxed);
  return ok;
}
static int clv_fs_beneath_once(int base, const char *path, int search) {
#if defined(__APPLE__)
  /* O_NOFOLLOW_ANY covers the last component too (with O_NOFOLLOW the call is refused) */
  return openat(base, path, (search ? O_SEARCH : O_RDONLY) | O_DIRECTORY | O_NOFOLLOW_ANY |
                O_CLOEXEC);
#else
  struct { uint64_t flags, mode, resolve; } how = {
    (uint64_t)((search ? O_PATH : O_RDONLY) | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC), 0,
    0x08 /* RESOLVE_BENEATH */ | 0x04 /* RESOLVE_NO_SYMLINKS */ | 0x02 /* RESOLVE_NO_MAGICLINKS */};
  long r;
  do r = syscall(SYS_openat2, base, path, &how, sizeof how);
  while (r < 0 && errno == EINTR);
  /* not this kernel's, or a filter refuses it (seccomp): the walk from now on */
  if (r < 0 && (errno == ENOSYS || errno == E2BIG || errno == EPERM))
    atomic_store_explicit(&clv_fs_beneath_ok, 0, memory_order_relaxed);
  return (int)r;
#endif
}
static int clv_fs_open_beneath(int base, const char *path) {
  if (!clv_fs_beneath_avail()) return -2;
  int fd = clv_fs_beneath_once(base, path, 0);
  if (fd < 0 && errno == EACCES) fd = clv_fs_beneath_once(base, path, 1);
  if (fd >= 0) return fd;
  switch (errno) {
  case ENOENT: case ENOTDIR: case ELOOP: case EACCES: case EMFILE: case ENFILE: case ENOMEM:
    return -1;
  default: /* EPERM (a sandbox or filter), EAGAIN (a rename raced it), ENAMETOOLONG, ... */
    return -2;
  }
}
#endif

/* Traversal from `base_fd` to the parent dirfd of `rel` (n bytes), storing the final
 * component in *leaf_out (using leaf_stack if it fits): the parent opened in one call
 * (clv_fs_open_beneath) where it can be, else step by step, every intermediate component
 * opened with O_NOFOLLOW | O_DIRECTORY | O_CLOEXEC (search-only when it cannot be listed).
 * If `own_base` is non-zero, `base_fd` is owned and consumed; if 0, `base_fd` is borrowed
 * and never closed. Sets *own_out = 1 iff the caller must close the returned dirfd.
 * Returns parent dirfd >= 0 on success, or -1 (errno preserved) on error. */
static int clv_fs_resolve_parent_from(int base_fd, int own_base, const uint8_t *rel, uint64_t n,
                                      char *leaf_stack, size_t leaf_stack_sz,
                                      char **leaf_out, int *own_out) {
  *leaf_out = 0;
  *own_out = 0;
  if (base_fd < 0 || !clv_fs_valid_rel(rel, n)) {
    if (own_base && base_fd >= 0) close(base_fd);
    errno = EINVAL;
    return -1;
  }
  int cur = base_fd;
  int own = own_base;
  uint64_t start = 0;
#ifdef CLV_FS_BENEATH
  {
    uint64_t slash = n;
    while (slash > 0 && rel[slash - 1] != '/') slash--;
    if (slash > 0) { /* two components or more: the parent `rel[0, slash - 1)` in one call */
      char pstack[512];
      char *par = clv_fs_copy_comp(rel, slash - 1, pstack, sizeof pstack);
      if (!par) {
        if (own) close(cur);
        errno = ENOMEM;
        return -1;
      }
      int pfd = clv_fs_open_beneath(cur, par);
      int saved = errno;
      if (par != pstack) free(par);
      if (pfd != -2) {
        if (own) close(cur);
        if (pfd < 0) {
          errno = saved;
          return -1;
        }
        char *leaf = clv_fs_copy_comp(rel + slash, n - slash, leaf_stack, leaf_stack_sz);
        if (!leaf) {
          close(pfd);
          errno = ENOMEM;
          return -1;
        }
        *leaf_out = leaf;
        *own_out = 1;
        return pfd;
      }
    }
  }
#endif
  for (uint64_t i = 0; i <= n; i++) {
    if (i == n) {
      uint64_t len = i - start;
      char *leaf = clv_fs_copy_comp(rel + start, len, leaf_stack, leaf_stack_sz);
      if (!leaf) {
        if (own) close(cur);
        errno = ENOMEM;
        return -1;
      }
      *leaf_out = leaf;
      *own_out = own;
      return cur;
    }
    if (rel[i] == '/') {
      uint64_t len = i - start;
      char cstack[256];
      char *comp = clv_fs_copy_comp(rel + start, len, cstack, sizeof cstack);
      if (!comp) {
        if (own) close(cur);
        errno = ENOMEM;
        return -1;
      }
      int next = clv_fs_openat_dir(cur, comp);
      int saved = errno;
      if (comp != cstack) free(comp);
      if (own) close(cur);
      if (next < 0) {
        errno = saved;
        return -1;
      }
      cur = next;
      own = 1;
      start = i + 1;
    }
  }
  if (own) close(cur);
  errno = EINVAL;
  return -1;
}

static int clv_fs_resolve_parent(uint64_t dir, const uint8_t *rel, uint64_t n,
                                 char *leaf_stack, size_t leaf_stack_sz,
                                 char **leaf_out, int *own_out) {
  *leaf_out = 0;
  *own_out = 0;
  if (!clv_fs_valid_rel(rel, n)) {
    errno = EINVAL;
    return -1;
  }
  int base = clv_fs_pin_dirfd(dir);
  if (base < 0) return -1;
  return clv_fs_resolve_parent_from(base, 0, rel, n, leaf_stack, leaf_stack_sz, leaf_out, own_out);
}

/* Open the directory at `p` (n bytes) strictly below `dir` with O_NOFOLLOW | O_DIRECTORY | O_CLOEXEC.
 * Returns owned dirfd >= 0 or -1. */
static int clv_fs_open_subdir_owned(uint64_t dir, const uint8_t *p, uint64_t n) {
#ifdef CLV_FS_BENEATH
  /* the whole path in one call (the walk below opens and closes one folder per component) */
  if (n > 1 && clv_fs_valid_rel(p, n) && memchr(p, '/', (size_t)n)) {
    int base = clv_fs_pin_dirfd(dir);
    if (base < 0) return -1;
    char pstack[512];
    char *path = clv_fs_copy_comp(p, n, pstack, sizeof pstack);
    if (!path) {
      errno = ENOMEM;
      return -1;
    }
    int fd = clv_fs_open_beneath(base, path);
    int saved = errno;
    if (path != pstack) free(path);
    if (fd != -2) {
      errno = saved;
      return fd;
    }
  }
#endif
  char lstack[256], *leaf = 0;
  int own_pfd = 0;
  int pfd = clv_fs_resolve_parent(dir, p, n, lstack, sizeof lstack, &leaf, &own_pfd);
  if (pfd < 0) return -1;
  int dfd = clv_fs_openat_dir(pfd, leaf);
  int saved = errno;
  if (leaf != lstack) free(leaf);
  if (own_pfd) close(pfd);
  if (dfd < 0) errno = saved;
  return dfd;
}

static void clv_scan_unuse(uint64_t slot);
/* the uses of this thread's previous file operation given back */
static void clv_fs_drop_held(void) {
  while (clv_nheld > 0) {
    clv_held_t h = clv_held[--clv_nheld];
    if (h.scan) clv_scan_unuse(h.id); else clv_fs_dir_unuse(h.id);
  }
}
static uint64_t clv_fs_op(uint8_t *fs) { /* counts the operation; is the view read only? */
  if (clv_nheld) clv_fs_drop_held();
  clv_io_st(fs + 16, clv_io_ld(fs + 16) + 1);
  return clv_io_ld(fs + 8);
}

/* Mapped files (`Fs.withMappedFile`, SPEC-v3 §4.13). Live mappings are kept by (dev, ino) so
 * that this program never writes a file it has mapped: `clv_map_lock` is held shared while a
 * file is opened for writing and exclusively while a mapping is added or removed. */
static pthread_rwlock_t clv_map_lock = PTHREAD_RWLOCK_INITIALIZER;
typedef struct {
  int used;
  int fd;             /* open while the file is not mapped itself: it keeps (dev, ino) taken,
                       * as a mapping does, so that a new file does not get them */
  dev_t dev;
  ino_t ino;
  uint64_t len;
  uint8_t *base;      /* the mapping (with the page of its header), or a malloc'd block */
  size_t span;        /* the mapping's size, 0 for a malloc'd block */
  uint8_t *block;     /* the `Bytes` block: its 32-byte header, then the file's bytes */
} clv_map_t;
static clv_map_t *clv_maps;
static size_t clv_maps_cap, clv_maps_live;
static _Atomic size_t clv_fs_writers;  /* file handles open for writing */

/* how many files are mapped now (for leak checks) */
uint64_t clever_fs_live_maps(void) {
  pthread_rwlock_rdlock(&clv_map_lock);
  size_t n = clv_maps_live;
  pthread_rwlock_unlock(&clv_map_lock);
  return (uint64_t)n;
}

/* Is the file of `st` mapped? The caller holds clv_map_lock. */
static int clv_map_has(const struct stat *st) {
  if (clv_maps_live == 0) return 0;
  for (size_t i = 0; i < clv_maps_cap; i++)
    if (clv_maps[i].used && clv_maps[i].dev == st->st_dev && clv_maps[i].ino == st->st_ino) return 1;
  return 0;
}

static uint64_t clv_fs_open_file(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t mode);

uint64_t clever_fs_open(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t mode) {
  uint64_t ro = clv_fs_op(fs);
  if (mode > 3 || (mode != 0 && ro)) return 0;
  if (mode == 0) return clv_fs_open_file(fs, p, n, 0);
  pthread_rwlock_rdlock(&clv_map_lock);
  uint64_t h = clv_fs_open_file(fs, p, n, mode);
  if (h) atomic_fetch_add_explicit(&clv_fs_writers, 1, memory_order_relaxed);
  pthread_rwlock_unlock(&clv_map_lock);
  return h;
}

static uint64_t clv_fs_open_file(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t mode) {
  /* while files are mapped, truncate only after checking that this one is not */
  int late = mode == 1 && clv_maps_live != 0;
  char lstack[256], *leaf = 0;
  int own_pfd = 0;
  int pfd = clv_fs_resolve_parent(clv_io_ld(fs), p, n, lstack, sizeof lstack, &leaf, &own_pfd);
  if (pfd < 0) return 0;
  int flags;
  if (mode == 0) flags = O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK;
  else flags = (mode == 3 ? O_RDWR : O_WRONLY) | O_CREAT |
               (mode == 1 ? (late ? 0 : O_TRUNC) : mode == 2 ? O_APPEND : 0) |
               O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK;
  int fd;
  do fd = openat(pfd, leaf, flags, 0666);
  while (fd < 0 && errno == EINTR);
  if (leaf != lstack) free(leaf);
  if (own_pfd) close(pfd);
  if (fd < 0) return 0;
  struct stat st;
  if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || (mode != 0 && clv_map_has(&st)) ||
      (late && st.st_size != 0 && ftruncate(fd, 0) != 0)) {
    close(fd);
    return 0;
  }
  /* O_NONBLOCK has no effect on regular-file read/pread; skip 2 fcntl syscalls for mode == 0. */
  if (mode != 0) {
    int fl = fcntl(fd, F_GETFL, 0);
    if (fl >= 0 && (fl & O_NONBLOCK)) (void)fcntl(fd, F_SETFL, fl & ~O_NONBLOCK);
  }
  int ok = clv_fs_set_mode(fd, mode + 1);
  if (ok && mode != 0) clv_fs_dcache_invalidate();
  if (!ok) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_fs_read(uint8_t *fs, uint64_t h, uint8_t *buf, uint64_t n) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m != 0 && m != 3) return CLV_FAIL;
  if (n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  uint64_t got = 0;
  while (got < n) {
    ssize_t r = read((int)(h - 1), buf + got, (size_t)(n - got));
    if (r < 0 && errno == EINTR) continue;
    if (r < 0) return got ? got : CLV_FAIL;
    if (r == 0) break;
    got += (uint64_t)r;
  }
  return got;
}

uint64_t clever_fs_write(uint8_t *fs, uint64_t h, uint8_t *src, uint64_t n) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m != 1 && m != 2 && m != 3) return CLV_FAIL;
  if (n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  uint64_t put = 0;
  while (put < n) {
    ssize_t r = write((int)(h - 1), src + put, (size_t)(n - put));
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) return put ? put : CLV_FAIL;
    put += (uint64_t)r;
  }
  return put;
}

uint64_t clever_fs_read_at(uint8_t *fs, uint64_t h, uint64_t off, uint8_t *buf, uint64_t n) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m != 0 && m != 3) return CLV_FAIL;
  if (off > (uint64_t)INT64_MAX || n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  uint64_t got = 0;
  while (got < n) {
    if (got > (uint64_t)INT64_MAX - off) return got ? got : CLV_FAIL;
    ssize_t r = pread((int)(h - 1), buf + got, (size_t)(n - got), (off_t)(off + got));
    if (r < 0 && errno == EINTR) continue;
    if (r < 0) return got ? got : CLV_FAIL;
    if (r == 0) break;
    got += (uint64_t)r;
  }
  return got;
}

uint64_t clever_fs_write_at(uint8_t *fs, uint64_t h, uint64_t off, uint8_t *src, uint64_t n) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m != 1 && m != 3) return CLV_FAIL;
  if (off > (uint64_t)INT64_MAX || n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  uint64_t put = 0;
  while (put < n) {
    if (put > (uint64_t)INT64_MAX - off) return put ? put : CLV_FAIL;
    ssize_t r = pwrite((int)(h - 1), src + put, (size_t)(n - put), (off_t)(off + put));
    if (r < 0 && errno == EINTR) continue;
    if (r <= 0) return put ? put : CLV_FAIL;
    put += (uint64_t)r;
  }
  return put;
}

uint64_t clever_fs_seek(uint8_t *fs, uint64_t h, uint64_t off) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m < 0 || m == 2 || off > (uint64_t)INT64_MAX) return CLV_FAIL;
  return lseek((int)(h - 1), (off_t)off, SEEK_SET) < 0 ? CLV_FAIL : off;
}

uint64_t clever_fs_truncate(uint8_t *fs, uint64_t h, uint64_t len) {
  clv_fs_op(fs);
  int m = clv_fs_mode(h);
  if (m <= 0 || len > (uint64_t)INT64_MAX) return CLV_FAIL;
  int r;
  do r = ftruncate((int)(h - 1), (off_t)len);
  while (r < 0 && errno == EINTR);
  return r == 0 ? 0 : CLV_FAIL;
}

static int clv_fs_fsync(int fd) {
#ifdef F_FULLFSYNC
  if (fcntl(fd, F_FULLFSYNC) == 0) return 0; /* macOS: through the drive's cache */
#endif
  int r;
  do r = fsync(fd);
  while (r < 0 && errno == EINTR);
  return r;
}

uint64_t clever_fs_sync(uint8_t *fs, uint64_t h) {
  clv_fs_op(fs);
  if (clv_fs_mode(h) < 0) return CLV_FAIL;
  return clv_fs_fsync((int)(h - 1)) == 0 ? 0 : CLV_FAIL;
}

uint64_t clever_fs_sync_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  uint64_t dir = clv_io_ld(fs);
  if (n == 1 && p && p[0] == '.') {
    int fd = clv_fs_pin_dirfd(dir);
    if (fd < 0) return CLV_FAIL;
    return clv_fs_fsync(fd) == 0 ? 0 : CLV_FAIL;
  }
  int fd = clv_fs_open_subdir_owned(dir, p, n);
  if (fd < 0) return CLV_FAIL;
  uint64_t r = clv_fs_fsync(fd) == 0 ? 0 : CLV_FAIL;
  close(fd);
  return r;
}

uint64_t clever_fs_rename(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *q, uint64_t m) {
  uint64_t ro = clv_fs_op(fs);
  if (ro) return CLV_FAIL;
  uint64_t dir = clv_io_ld(fs);
  char fstack[256], *fleaf = 0;
  int own_fdir = 0;
  int fdir = clv_fs_resolve_parent(dir, p, n, fstack, sizeof fstack, &fleaf, &own_fdir);
  if (fdir < 0) return CLV_FAIL;
  char tstack[256], *tleaf = 0;
  int own_tdir = 0;
  int tdir = clv_fs_resolve_parent(dir, q, m, tstack, sizeof tstack, &tleaf, &own_tdir);
  uint64_t r = CLV_FAIL;
  if (tdir >= 0) {
    struct stat st, st2;
    if (fstatat(fdir, fleaf, &st, AT_SYMLINK_NOFOLLOW) == 0 && S_ISREG(st.st_mode)) {
      int dst_ok = 1;
      if (fstatat(tdir, tleaf, &st2, AT_SYMLINK_NOFOLLOW) == 0) {
        if (S_ISDIR(st2.st_mode) || S_ISLNK(st2.st_mode)) dst_ok = 0;
      } else if (errno != ENOENT) {
        dst_ok = 0;
      }
      if (dst_ok && renameat(fdir, fleaf, tdir, tleaf) == 0) {
        r = 0;
        clv_fs_dcache_invalidate();
      }
    }
    if (tleaf != tstack) free(tleaf);
    if (own_tdir) close(tdir);
  }
  if (fleaf != fstack) free(fleaf);
  if (own_fdir) close(fdir);
  return r;
}

static uint64_t clv_fs_stat_mtime(const struct stat *st) {
#ifdef __APPLE__
  return (uint64_t)st->st_mtimespec.tv_sec * 1000000000u + (uint64_t)st->st_mtimespec.tv_nsec;
#else
  return (uint64_t)st->st_mtim.tv_sec * 1000000000u + (uint64_t)st->st_mtim.tv_nsec;
#endif
}

uint64_t clever_fs_mtime(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  uint64_t dir = clv_io_ld(fs);
  struct stat st;
  if (n == 1 && p && p[0] == '.') {
    int fd = clv_fs_pin_dirfd(dir);
    if (fd < 0) return CLV_FAIL;
    return fstat(fd, &st) == 0 ? clv_fs_stat_mtime(&st) : CLV_FAIL;
  }
  char lstack[256], *leaf = 0;
  int own_pfd = 0;
  int pfd = clv_fs_resolve_parent(dir, p, n, lstack, sizeof lstack, &leaf, &own_pfd);
  if (pfd < 0) return CLV_FAIL;
  uint64_t r = CLV_FAIL;
  if (fstatat(pfd, leaf, &st, AT_SYMLINK_NOFOLLOW) == 0 && !S_ISLNK(st.st_mode))
    r = clv_fs_stat_mtime(&st);
  if (leaf != lstack) free(leaf);
  if (own_pfd) close(pfd);
  return r;
}

static void clv_fs_put_le(uint8_t *b, uint64_t v, int n) {
  for (int i = 0; i < n; i++) b[i] = (uint8_t)(v >> (8 * i));
}

/* `Fs.stat`: the entry `p` (`.`: the view's own directory) below the view, the last component
 * not followed (lstat; every other component is opened O_NOFOLLOW beneath the view, as for
 * every operation), as a 24-byte record into `rec` (as far as `m` bytes): kind u8 (1 file,
 * 2 directory, 3 symbolic link, 4 other, as `scanRead`), three zero bytes, mode u32 (the
 * permission bits), size u64, mtime u64 (ns), little-endian. 24, or CLV_FAIL. */
uint64_t clever_fs_stat(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *rec, uint64_t m) {
  clv_fs_op(fs);
  uint64_t dir = clv_io_ld(fs);
  struct stat st;
  int ok;
  if (n == 1 && p && p[0] == '.') {
    int fd = clv_fs_pin_dirfd(dir);
    if (fd < 0) return CLV_FAIL;
    ok = fstat(fd, &st) == 0;
  } else {
    char lstack[256], *leaf = 0;
    int own_pfd = 0;
    int pfd = clv_fs_resolve_parent(dir, p, n, lstack, sizeof lstack, &leaf, &own_pfd);
    if (pfd < 0) return CLV_FAIL;
    ok = fstatat(pfd, leaf, &st, AT_SYMLINK_NOFOLLOW) == 0;
    if (leaf != lstack) free(leaf);
    if (own_pfd) close(pfd);
  }
  if (!ok) return CLV_FAIL;
  uint8_t r[24] = {0};
  r[0] = S_ISREG(st.st_mode) ? 1 : S_ISDIR(st.st_mode) ? 2 : S_ISLNK(st.st_mode) ? 3 : 4;
  clv_fs_put_le(r + 4, (uint64_t)(st.st_mode & 07777), 4);
  clv_fs_put_le(r + 8, st.st_size < 0 ? 0 : (uint64_t)st.st_size, 8);
  clv_fs_put_le(r + 16, clv_fs_stat_mtime(&st), 8);
  if (rec && m) memcpy(rec, r, (size_t)(m < 24 ? m : 24));
  return 24;
}

/* `Fs.readLink`: the target of the symbolic link `p` below the view (its parent reached as for
 * every operation, the link itself read with readlinkat, never followed) into `buf`, as far as
 * `m` bytes: the target's length, or CLV_FAIL (not a link, no such entry, an invalid path). */
uint64_t clever_fs_read_link(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *buf, uint64_t m) {
  clv_fs_op(fs);
  char lstack[256], *leaf = 0;
  int own_pfd = 0;
  int pfd = clv_fs_resolve_parent(clv_io_ld(fs), p, n, lstack, sizeof lstack, &leaf, &own_pfd);
  if (pfd < 0) return CLV_FAIL;
  char target[4096];
  ssize_t t = readlinkat(pfd, leaf, target, sizeof target);
  if (leaf != lstack) free(leaf);
  if (own_pfd) close(pfd);
  if (t < 0 || (size_t)t >= sizeof target) return CLV_FAIL;
  if (buf && m) memcpy(buf, target, (size_t)((uint64_t)t < m ? (uint64_t)t : m));
  return (uint64_t)t;
}

uint64_t clever_fs_close(uint8_t *fs, uint64_t h) {
  clv_fs_op(fs);
  uint8_t m = clv_fdtbl_clear(clv_fs_mode_chunks, h);
  if (!m) return CLV_FAIL;
  if (m > 1) atomic_fetch_sub_explicit(&clv_fs_writers, 1, memory_order_relaxed);
  return close((int)(h - 1)) == 0 ? 0 : CLV_FAIL;
}

/* Has this program the file of `st` open for writing? The caller holds clv_map_lock
 * exclusively, so no handle becomes one meanwhile. */
static int clv_fs_writing(const struct stat *st) {
  if (atomic_load_explicit(&clv_fs_writers, memory_order_relaxed) == 0) return 0;
  for (size_t c = 0; c < CLV_FD_MAX_CHUNKS; c++) {
    clv_fd_chunk_t *ch = atomic_load_explicit(&clv_fs_mode_chunks[c], memory_order_acquire);
    if (!ch) continue;
    for (size_t k = 0; k < CLV_FD_CHUNK_SIZE; k++) {
      struct stat o;
      if (atomic_load_explicit(&ch->entries[k], memory_order_acquire) > 1 &&
          fstat((int)((c << CLV_FD_CHUNK_SHIFT) + k), &o) == 0 &&
          o.st_dev == st->st_dev && o.st_ino == st->st_ino)
        return 1;
    }
  }
  return 0;
}

#ifndef CLEVER_SIM
/* The header of an immortal `Bytes` block (SPEC-v3 §2.4): counts of at least 2^62 are never
 * changed, so drops leave it alone and every mutable view would copy first. */
static void clv_map_header(uint8_t *block, uint64_t len) {
  clv_io_st(block, UINT64_C(1) << 62);
  clv_io_st(block + 8, len);
  clv_io_st(block + 16, len);
  clv_io_st(block + 24, 0);
}
#endif

static void clv_map_release(clv_map_t *m) {
  if (m->span) munmap(m->base, m->span);
  else free(m->base);
  if (m->fd >= 0) close(m->fd);
}

/* a file of up to this many bytes is read into memory: cheaper than mapping it */
#ifndef CLV_MAP_MIN
#define CLV_MAP_MIN 65536u
#endif

/* Fill in `m` for the open regular file `fd` (kept open on return only when m->fd == fd).
 * Returns 0 on success; on failure nothing is left mapped or allocated. */
static int clv_map_make(clv_map_t *m, int fd) {
  struct stat st;
  if (fstat(fd, &st) != 0 || st.st_size < 0) return -1;
  uint64_t len = (uint64_t)st.st_size;
  m->len = len;
#ifdef CLEVER_SIM
  m->fd = fd; /* `mapDirect` answers 0: the program reads the file into its own heap */
  return 0;
#else
  if (len <= CLV_MAP_MIN) {
    uint8_t *b = malloc((size_t)len + 32);
    if (!b) return -1;
    uint64_t got = 0;
    while (got < len) {
      ssize_t r = pread(fd, b + 32 + got, (size_t)(len - got), (off_t)got);
      if (r < 0 && errno == EINTR) continue;
      if (r <= 0) break;
      got += (uint64_t)r;
    }
    if (got != len) {
      free(b);
      return -1;
    }
    clv_map_header(b, len);
    m->fd = fd;
    m->base = b;
    m->block = b;
    return 0;
  }
  long ps = sysconf(_SC_PAGESIZE);
  if (ps < 64 || len > (uint64_t)PTRDIFF_MAX - 2 * (uint64_t)ps) return -1;
  size_t page = (size_t)ps;
  size_t span = page + (((size_t)len + page - 1) & ~(page - 1));
  uint8_t *base = mmap(0, span, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (base == MAP_FAILED) return -1;
  struct stat st2;
  /* the header ends the first page, so the file's bytes follow it */
  if (mmap(base + page, (size_t)len, PROT_READ, MAP_PRIVATE | MAP_FIXED, fd, 0) == MAP_FAILED ||
      fstat(fd, &st2) != 0 || st2.st_size != st.st_size) {
    munmap(base, span);
    return -1;
  }
#if defined(MADV_WILLNEED)
  if (len >= 262144u) (void)madvise(base + page, (size_t)len, MADV_WILLNEED);
#endif
  m->base = base;
  m->span = span;
  m->block = base + page - 32;
  clv_map_header(m->block, len);
  return 0;
#endif
}

uint64_t clever_fs_map_open(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  char lstack[256], *leaf = 0;
  int own_pfd = 0;
  int pfd = clv_fs_resolve_parent(clv_io_ld(fs), p, n, lstack, sizeof lstack, &leaf, &own_pfd);
  if (pfd < 0) return errno == ENOENT ? CLV_FAIL - 1 : CLV_FAIL;
  int fd;
  do fd = openat(pfd, leaf, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
  while (fd < 0 && errno == EINTR);
  int err = errno;
  if (leaf != lstack) free(leaf);
  if (own_pfd) close(pfd);
  if (fd < 0) return err == ENOENT ? CLV_FAIL - 1 : CLV_FAIL;
  struct stat st;
  if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
    close(fd);
    return CLV_FAIL;
  }
  /* reserve the entry first: from then on this program does not open the file for writing */
  pthread_rwlock_wrlock(&clv_map_lock);
  size_t i = 0;
  if (clv_maps_live == clv_maps_cap) {
    size_t cap = clv_maps_cap ? 2 * clv_maps_cap : 8;
    clv_map_t *a = cap > SIZE_MAX / sizeof *a ? 0 : realloc(clv_maps, cap * sizeof *a);
    if (!a) {
      pthread_rwlock_unlock(&clv_map_lock);
      close(fd);
      return CLV_FAIL;
    }
    memset(a + clv_maps_cap, 0, (cap - clv_maps_cap) * sizeof *a);
    clv_maps = a;
    i = clv_maps_cap;
    clv_maps_cap = cap;
  }
  if (clv_fs_writing(&st)) {
    pthread_rwlock_unlock(&clv_map_lock);
    close(fd);
    return CLV_FAIL;
  }
  while (clv_maps[i].used) i++;
  clv_map_t m = {.used = 1, .fd = -1, .dev = st.st_dev, .ino = st.st_ino};
  clv_maps[i] = m;
  clv_maps_live++;
  pthread_rwlock_unlock(&clv_map_lock);
  int r = clv_map_make(&m, fd);
  if (m.fd < 0) close(fd);
  pthread_rwlock_wrlock(&clv_map_lock);
  if (r == 0) clv_maps[i] = m;
  else {
    clv_maps[i].used = 0;
    clv_maps_live--;
  }
  pthread_rwlock_unlock(&clv_map_lock);
  return r == 0 ? (uint64_t)i + 1 : CLV_FAIL;
}

/* a copy of mapping `id` into `m`; 0 when there is none */
static int clv_map_get(uint64_t id, clv_map_t *m) {
  int ok = 0;
  pthread_rwlock_rdlock(&clv_map_lock);
  if (id >= 1 && id <= clv_maps_cap && clv_maps[id - 1].used) {
    *m = clv_maps[id - 1];
    ok = 1;
  }
  pthread_rwlock_unlock(&clv_map_lock);
  return ok;
}

uint64_t clever_fs_map_len(uint8_t *fs, uint64_t id) {
  clv_fs_op(fs);
  clv_map_t m;
  return clv_map_get(id, &m) ? m.len : CLV_FAIL;
}

uint64_t clever_fs_map_direct(uint8_t *fs, uint64_t id) {
  clv_fs_op(fs);
  clv_map_t m;
  return clv_map_get(id, &m) && m.block ? 1 : 0;
}

/* called only after `clever_fs_map_direct` answered 1 for a live mapping */
uint8_t *clever_fs_map_view(uint8_t *fs, uint64_t id, uint64_t len) {
  clv_fs_op(fs);
  clv_map_t m;
  if (!clv_map_get(id, &m) || !m.block || m.len != len) abort();
  return m.block;
}

uint64_t clever_fs_map_read(uint8_t *fs, uint64_t id, uint8_t *buf, uint64_t n) {
  clv_fs_op(fs);
  clv_map_t m;
  if (!clv_map_get(id, &m) || n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  if (m.block) {
    uint64_t k = n < m.len ? n : m.len;
    if (k) memcpy(buf, m.block + 32, (size_t)k);
    return k;
  }
  uint64_t got = 0;
  while (got < n) {
    ssize_t r = pread(m.fd, buf + got, (size_t)(n - got), (off_t)got);
    if (r < 0 && errno == EINTR) continue;
    if (r < 0) return CLV_FAIL;
    if (r == 0) break;
    got += (uint64_t)r;
  }
  return got;
}

uint64_t clever_fs_map_close(uint8_t *fs, uint64_t id) {
  clv_fs_op(fs);
  pthread_rwlock_wrlock(&clv_map_lock);
  if (id == 0 || id > clv_maps_cap || !clv_maps[id - 1].used) {
    pthread_rwlock_unlock(&clv_map_lock);
    return CLV_FAIL;
  }
  clv_map_t m = clv_maps[id - 1];
  clv_map_release(&m);
  clv_maps[id - 1].used = 0;
  clv_maps_live--;
  pthread_rwlock_unlock(&clv_map_lock);
  return 0;
}

/* Stat a relative path strictly confined inside `base_fd` (consumed iff `own_base`).
 * Intermediate directories never follow symlinks. If the final component is a symlink
 * whose target is a valid downward-only relative path (no leading '/', no '.'/'..'),
 * resolve it recursively inside `parent_fd` (capped at depth 16). Sets *was_missing = 1
 * only if a real ENOENT occurred before encountering any symlink. Returns 0 or -1. */
static int clv_fs_stat_confined_from(int base_fd, int own_base, const uint8_t *p, uint64_t n,
                                     struct stat *st, int *was_missing, int depth) {
  if (depth == 0) *was_missing = 0;
  char lstack[256], *leaf = 0;
  int own_pfd = 0;
  int pfd = clv_fs_resolve_parent_from(base_fd, own_base, p, n, lstack, sizeof lstack, &leaf, &own_pfd);
  if (pfd < 0) {
    if (depth == 0 && errno == ENOENT) *was_missing = 1;
    return -1;
  }
  if (fstatat(pfd, leaf, st, AT_SYMLINK_NOFOLLOW) != 0) {
    int saved = errno;
    if (leaf != lstack) free(leaf);
    if (own_pfd) close(pfd);
    if (depth == 0 && saved == ENOENT) *was_missing = 1;
    errno = saved;
    return -1;
  }
  if (S_ISLNK(st->st_mode)) {
    if (depth >= 16) {
      if (leaf != lstack) free(leaf);
      if (own_pfd) close(pfd);
      errno = ELOOP;
      return -1;
    }
    char target[4096];
    ssize_t tlen = readlinkat(pfd, leaf, target, sizeof target);
    if (leaf != lstack) free(leaf);
    if (tlen <= 0 || (size_t)tlen >= sizeof target ||
        !clv_fs_valid_rel((const uint8_t *)target, (uint64_t)tlen)) {
      if (own_pfd) close(pfd);
      errno = ELOOP;
      return -1;
    }
    /* Pass pfd (and its ownership flag) to the recursive confined lookup inside sandbox. */
    return clv_fs_stat_confined_from(pfd, own_pfd, (const uint8_t *)target, (uint64_t)tlen,
                                     st, was_missing, depth + 1);
  }
  if (leaf != lstack) free(leaf);
  if (own_pfd) close(pfd);
  return 0;
}

uint64_t clever_fs_size(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  if (!clv_fs_valid_rel(p, n)) return CLV_FAIL;
  int base = clv_fs_pin_dirfd(clv_io_ld(fs));
  if (base < 0) return CLV_FAIL;
  struct stat st;
  int missing = 0;
  if (clv_fs_stat_confined_from(base, 0, p, n, &st, &missing, 0) == 0 &&
      S_ISREG(st.st_mode) && st.st_size >= 0)
    return (uint64_t)st.st_size;
  return CLV_FAIL;
}

uint64_t clever_fs_file_size(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  if (!clv_fs_valid_rel(p, n)) return CLV_FAIL;
  int base = clv_fs_pin_dirfd(clv_io_ld(fs));
  if (base < 0) return CLV_FAIL;
  struct stat st;
  int missing = 0;
  if (clv_fs_stat_confined_from(base, 0, p, n, &st, &missing, 0) == 0) {
    if (S_ISREG(st.st_mode) && st.st_size >= 0) return (uint64_t)st.st_size;
    return CLV_FAIL;
  }
  return missing ? CLV_FAIL - 1 : CLV_FAIL;
}

uint64_t clever_fs_is_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  char lstack[256], *leaf = 0;
  int own_pfd = 0;
  int pfd = clv_fs_resolve_parent(clv_io_ld(fs), p, n, lstack, sizeof lstack, &leaf, &own_pfd);
  if (pfd < 0) return 0;
  struct stat st;
  uint64_t r = fstatat(pfd, leaf, &st, AT_SYMLINK_NOFOLLOW) == 0 && S_ISDIR(st.st_mode) ? 1 : 0;
  if (leaf != lstack) free(leaf);
  if (own_pfd) close(pfd);
  return r;
}

uint64_t clever_fs_mkdir(uint8_t *fs, uint8_t *p, uint64_t n) {
  uint64_t ro = clv_fs_op(fs);
  if (ro) return CLV_FAIL;
  char lstack[256], *leaf = 0;
  int own_pfd = 0;
  int pfd = clv_fs_resolve_parent(clv_io_ld(fs), p, n, lstack, sizeof lstack, &leaf, &own_pfd);
  if (pfd < 0) return CLV_FAIL;
  uint64_t r = mkdirat(pfd, leaf, 0777) == 0 ? 0 : CLV_FAIL;
  if (leaf != lstack) free(leaf);
  if (own_pfd) close(pfd);
  if (r == 0) clv_fs_dcache_invalidate();
  return r;
}

uint64_t clever_fs_remove(uint8_t *fs, uint8_t *p, uint64_t n) {
  uint64_t ro = clv_fs_op(fs);
  if (ro) return CLV_FAIL;
  char lstack[256], *leaf = 0;
  int own_pfd = 0;
  int pfd = clv_fs_resolve_parent(clv_io_ld(fs), p, n, lstack, sizeof lstack, &leaf, &own_pfd);
  if (pfd < 0) return CLV_FAIL;
  struct stat st;
  uint64_t r = CLV_FAIL;
  if (fstatat(pfd, leaf, &st, AT_SYMLINK_NOFOLLOW) == 0 && !S_ISLNK(st.st_mode))
    r = unlinkat(pfd, leaf, S_ISDIR(st.st_mode) ? AT_REMOVEDIR : 0) == 0 ? 0 : CLV_FAIL;
  if (leaf != lstack) free(leaf);
  if (own_pfd) close(pfd);
  if (r == 0) clv_fs_dcache_invalidate();
  return r;
}

static int clv_fs_cmp(const void *a, const void *b) {
  return strcmp(*(char *const *)a, *(char *const *)b);
}

static void clv_fs_stat_times(const struct stat *st, int64_t *ms, int64_t *mn,
                              int64_t *cs, int64_t *cn) {
#ifdef __APPLE__
  *ms = (int64_t)st->st_mtimespec.tv_sec; *mn = (int64_t)st->st_mtimespec.tv_nsec;
  *cs = (int64_t)st->st_ctimespec.tv_sec; *cn = (int64_t)st->st_ctimespec.tv_nsec;
#else
  *ms = (int64_t)st->st_mtim.tv_sec; *mn = (int64_t)st->st_mtim.tv_nsec;
  *cs = (int64_t)st->st_ctim.tv_sec; *cn = (int64_t)st->st_ctim.tv_nsec;
#endif
}

static uint64_t clv_fs_dcache_answer(clv_fs_dir_cache_t *c, uint64_t k, uint8_t *name, uint64_t m) {
  c->last_k = k;
  if (k >= c->count) return CLV_FAIL;
  uint64_t r = strlen(c->names[k]);
  size_t cp = (size_t)(r < m ? r : m);
  if (cp) memcpy(name, c->names[k], cp);
  return r;
}

static int clv_fs_dcache_lookup(clv_fs_dir_cache_t *c, uint64_t gen, uint64_t dir,
                                const uint8_t *p, size_t n, const struct stat *st,
                                int64_t ms, int64_t mn, int64_t cs, int64_t cn,
                                uint64_t k, uint8_t *name, uint64_t m, uint64_t *out) {
  if (!c || !c->valid || c->gen != gen || c->dir != dir || c->path_len != n) return 0;
  if (n && memcmp(c->path, p, n) != 0) return 0;
  if (c->dev != st->st_dev || c->ino != st->st_ino ||
      c->mtime_sec != ms || c->mtime_nsec != mn ||
      c->ctime_sec != cs || c->ctime_nsec != cn)
    return 0;
  *out = clv_fs_dcache_answer(c, k, name, m);
  return 1;
}

uint64_t clever_fs_entry(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t k, uint8_t *name, uint64_t m) {
  clv_fs_op(fs);
  uint64_t dir = clv_io_ld(fs);
  if (n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  /* Sample invalidation generation BEFORE scanning so concurrent writes invalidate this cache. */
  uint64_t gen = atomic_load_explicit(&clv_fs_dcache_gen, memory_order_acquire);
  clv_fs_dir_cache_t *c = clv_fs_dcache_tls();
  int fd = -1;

  if (n == 1 && p && p[0] == '.') {
    int base = clv_fs_pin_dirfd(dir);
    if (base < 0) return CLV_FAIL;
    /* the next entry of the listing just read through this view's own handle (a listing
     * loop, k = 0, 1, 2, ...) comes from it without checking the folder again: k = 0, any
     * other k, and any write by this program (the generation) read the folder afresh */
    if (k > 0 && c && c->valid && c->gen == gen && c->dir == dir && c->path_len == 1 &&
        c->path[0] == '.' && k == c->last_k + 1)
      return clv_fs_dcache_answer(c, k, name, m);
    if (k > 0 && c && c->valid) {
      struct stat st;
      if (fstat(base, &st) == 0) {
        int64_t ms = 0, mn = 0, cs = 0, cn = 0;
        clv_fs_stat_times(&st, &ms, &mn, &cs, &cn);
        uint64_t r;
        if (clv_fs_dcache_lookup(c, gen, dir, p, (size_t)n, &st, ms, mn, cs, cn, k, name, m, &r))
          return r;
      }
    }
    /* Open a fresh file description outside any mutex so concurrent Fs.split() readers
     * never share a directory seek offset during fdopendir/readdir. */
    fd = openat(base, ".", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (fd < 0) fd = fcntl(base, F_DUPFD_CLOEXEC, 0);
    if (fd < 0) return CLV_FAIL;
  } else {
    char lstack[256], *leaf = 0;
    int own_pfd = 0;
    int pfd = clv_fs_resolve_parent(dir, p, n, lstack, sizeof lstack, &leaf, &own_pfd);
    if (pfd < 0) return CLV_FAIL;
    if (k > 0 && c && c->valid) {
      struct stat st;
      if (fstatat(pfd, leaf, &st, AT_SYMLINK_NOFOLLOW) == 0 && S_ISDIR(st.st_mode)) {
        int64_t ms = 0, mn = 0, cs = 0, cn = 0;
        clv_fs_stat_times(&st, &ms, &mn, &cs, &cn);
        uint64_t r;
        if (clv_fs_dcache_lookup(c, gen, dir, p, (size_t)n, &st, ms, mn, cs, cn, k, name, m, &r)) {
          if (leaf != lstack) free(leaf);
          if (own_pfd) close(pfd);
          return r;
        }
      }
    }
    fd = openat(pfd, leaf, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    if (leaf != lstack) free(leaf);
    if (own_pfd) close(pfd);
    if (fd < 0) return CLV_FAIL;
  }

  struct stat st;
  int has_st = fstat(fd, &st) == 0;
  int64_t ms = 0, mn = 0, cs = 0, cn = 0;
  if (has_st) clv_fs_stat_times(&st, &ms, &mn, &cs, &cn);

  DIR *d = fdopendir(fd);
  if (!d) {
    close(fd);
    return CLV_FAIL;
  }
  char **names = 0;
  size_t count = 0, cap = 0;
  int oom = 0;
  struct dirent *e;
  while ((e = readdir(d))) {
    if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
    if (count == cap) {
      if (cap > SIZE_MAX / (2 * sizeof(char *))) { oom = 1; break; }
      size_t ncap = cap ? cap * 2 : 32;
      char **nn = realloc(names, ncap * sizeof(char *));
      if (!nn) { oom = 1; break; }
      names = nn;
      cap = ncap;
    }
    char *copy = clv_io_strdup(e->d_name);
    if (!copy) { oom = 1; break; }
    names[count++] = copy;
  }
  closedir(d);
  if (oom) {
    for (size_t i = 0; i < count; i++) free(names[i]);
    free(names);
    return CLV_FAIL;
  }
  if (count > 1) qsort(names, count, sizeof(char *), clv_fs_cmp);
  uint64_t r = CLV_FAIL;
  if (k < count) {
    r = strlen(names[k]);
    size_t cp = (size_t)(r < m ? r : m);
    if (cp) memcpy(name, names[k], cp);
  }

  if (has_st && c) {
    char *pcopy = malloc((size_t)n + 1);
    if (pcopy) {
      if (n) memcpy(pcopy, p, (size_t)n);
      pcopy[n] = 0;
      clv_fs_dcache_clear(c);
      c->valid = 1;
      c->gen = gen;
      c->dir = dir;
      c->path = pcopy;
      c->path_len = (size_t)n;
      c->dev = st.st_dev;
      c->ino = st.st_ino;
      c->mtime_sec = ms;
      c->mtime_nsec = mn;
      c->ctime_sec = cs;
      c->ctime_nsec = cn;
      c->names = names;
      c->count = count;
      c->last_k = k;
      return r;
    }
  }
  for (size_t i = 0; i < count; i++) free(names[i]);
  free(names);
  return r;
}

/* The directories `openDir` (`under`, `withUnder`) holds, by (device, inode), under
 * clv_fs_mu: a directory opened again gives the handle it already has (one more view of it),
 * so a program that enters the same folders again and again (`withUnder` in a loop) holds one
 * descriptor per folder, not one per call. Only live handles are in the table: a handle's
 * entry goes when its last view is released, before its descriptor is closed, so (dev, ino)
 * names no other directory while it is in the table. */
typedef struct { dev_t dev; ino_t ino; uint64_t id; } clv_fs_pin_t;
static clv_fs_pin_t *clv_fs_pins;
static size_t clv_fs_npins, clv_fs_cappins; /* cap: 0 or a power of two */
static size_t clv_fs_pin_slot(dev_t dev, ino_t ino) {
  uint64_t h = ((uint64_t)ino * 0x9E3779B97F4A7C15u) ^ ((uint64_t)dev * 0xC2B2AE3D27D4EB4Fu);
  return (size_t)(h ^ (h >> 29)) & (clv_fs_cappins - 1);
}
/* the live handle of (dev, ino), with one more view of it */
static int clv_fs_pin_take_locked(dev_t dev, ino_t ino, uint64_t *id) {
  if (!clv_fs_cappins) return 0;
  for (size_t i = clv_fs_pin_slot(dev, ino);; i = (i + 1) & (clv_fs_cappins - 1)) {
    clv_fs_pin_t *e = &clv_fs_pins[i];
    if (e->id == 0) return 0; /* id 0 is the root, never in the table: an empty slot */
    if (e->dev == dev && e->ino == ino) {
      size_t idx = (size_t)(e->id & 0xffffffffu);
      clv_dir_chunk_t *ch = clv_fs_dir_chunk(idx);
      if (!ch) return 0;
      ch->views[idx & CLV_FD_CHUNK_MASK]++;
      *id = e->id;
      return 1;
    }
  }
}
static void clv_fs_pin_add_locked(dev_t dev, ino_t ino, uint64_t id) {
  if (2 * (clv_fs_npins + 1) > clv_fs_cappins) {
    size_t nc = clv_fs_cappins ? 2 * clv_fs_cappins : 64;
    clv_fs_pin_t *nt = calloc(nc, sizeof *nt);
    if (!nt) return; /* only the sharing is lost */
    clv_fs_pin_t *old = clv_fs_pins;
    size_t oc = clv_fs_cappins;
    clv_fs_pins = nt;
    clv_fs_cappins = nc;
    for (size_t i = 0; i < oc; i++)
      if (old[i].id) {
        size_t j = clv_fs_pin_slot(old[i].dev, old[i].ino);
        while (nt[j].id) j = (j + 1) & (nc - 1);
        nt[j] = old[i];
      }
    free(old);
  }
  size_t j = clv_fs_pin_slot(dev, ino);
  while (clv_fs_pins[j].id) j = (j + 1) & (clv_fs_cappins - 1);
  clv_fs_pins[j] = (clv_fs_pin_t){dev, ino, id};
  clv_fs_npins++;
  size_t idx = (size_t)(id & 0xffffffffu);
  clv_dir_chunk_t *ch = clv_fs_dir_chunk(idx);
  if (ch) {
    size_t i = idx & CLV_FD_CHUNK_MASK;
    ch->pinned[i] = 1;
    ch->dev[i] = dev;
    ch->ino[i] = ino;
  }
}
/* the entry of handle `id` out of the table (backward shift: no tombstones) */
static void clv_fs_pin_del_locked(dev_t dev, ino_t ino, uint64_t id) {
  if (!clv_fs_cappins) return;
  size_t mask = clv_fs_cappins - 1, i = clv_fs_pin_slot(dev, ino);
  for (;; i = (i + 1) & mask) {
    if (clv_fs_pins[i].id == 0) return;
    if (clv_fs_pins[i].id == id) break;
  }
  for (;;) {
    size_t j = i;
    for (;;) {
      j = (j + 1) & mask;
      if (clv_fs_pins[j].id == 0) {
        clv_fs_pins[i] = (clv_fs_pin_t){0, 0, 0};
        clv_fs_npins--;
        return;
      }
      size_t k = clv_fs_pin_slot(clv_fs_pins[j].dev, clv_fs_pins[j].ino);
      /* entry j may stay when its home k lies cyclically in (i, j] */
      if (i <= j ? (i < k && k <= j) : (i < k || k <= j)) continue;
      clv_fs_pins[i] = clv_fs_pins[j];
      i = j;
      break;
    }
  }
}

/* a handle neither alive nor used: its descriptor closed, its slot free for the next
 * generation */
static void clv_fs_dir_free(uint64_t id) {
  size_t idx = (size_t)(id & 0xffffffffu);
  clv_dir_chunk_t *ch = clv_fs_dir_chunk(idx);
  if (!ch || idx == 0) return;
  size_t i = idx & CLV_FD_CHUNK_MASK;
  pthread_mutex_lock(&clv_fs_mu);
  int v = atomic_exchange_explicit(&ch->fds[i], 0, memory_order_acq_rel);
  if (clv_fs_ndir_free == clv_fs_capdir_free) {
    size_t nc = clv_fs_capdir_free ? 2 * clv_fs_capdir_free : 64;
    size_t *nf = realloc(clv_fs_dir_frees, nc * sizeof *nf);
    if (nf) { clv_fs_dir_frees = nf; clv_fs_capdir_free = nc; }
  }
  /* without room the slot is not reused (its generation stays dead) */
  if (clv_fs_ndir_free < clv_fs_capdir_free) clv_fs_dir_frees[clv_fs_ndir_free++] = idx;
  pthread_mutex_unlock(&clv_fs_mu);
  if (v > 0) close(v - 1);
}

static void clv_fs_raise_nofile_once(void);

uint64_t clever_fs_open_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  clv_fs_op(fs);
  clv_fs_raise_nofile_once(); /* a pinned directory holds a descriptor */
  uint64_t dir = clv_io_ld(fs);
  struct stat st;
  uint64_t id;
#if defined(__APPLE__) && defined(CLV_FS_BENEATH)
  /* already pinned? one stat that follows no link (AT_SYMLINK_NOFOLLOW_ANY) and no descriptor */
  if (n < 1024 && clv_fs_valid_rel(p, n) && clv_fs_beneath_avail()) {
    int base = clv_fs_pin_dirfd(dir);
    if (base < 0) return CLV_FAIL;
    char path[1024];
    memcpy(path, p, (size_t)n);
    path[n] = 0;
    if (fstatat(base, path, &st, AT_SYMLINK_NOFOLLOW | AT_SYMLINK_NOFOLLOW_ANY) == 0 &&
        S_ISDIR(st.st_mode)) {
      pthread_mutex_lock(&clv_fs_mu);
      int hit = clv_fs_pin_take_locked(st.st_dev, st.st_ino, &id);
      pthread_mutex_unlock(&clv_fs_mu);
      if (hit) return id;
    }
  }
#endif
  int fd = clv_fs_open_subdir_owned(dir, p, n);
  if (fd < 0) return CLV_FAIL;
  int has_st = fstat(fd, &st) == 0;
  pthread_mutex_lock(&clv_fs_mu);
  if (has_st && clv_fs_pin_take_locked(st.st_dev, st.st_ino, &id)) {
    pthread_mutex_unlock(&clv_fs_mu);
    close(fd);
    return id;
  }
  size_t idx;
  uint64_t gen = 0;
  int reuse = clv_fs_ndir_free > 0;
  if (reuse) {
    idx = clv_fs_dir_frees[clv_fs_ndir_free - 1];
    clv_dir_chunk_t *ch = clv_fs_dir_chunk(idx);
    gen = ((atomic_load_explicit(&ch->st[idx & CLV_FD_CHUNK_MASK], memory_order_acquire) >> 32) + 1) &
          0x7fffffffu;
  } else {
    idx = atomic_load_explicit(&clv_fs_ndirs, memory_order_relaxed);
    if (idx > 0xffffffffu) {
      pthread_mutex_unlock(&clv_fs_mu);
      close(fd);
      return CLV_FAIL;
    }
  }
  if (!clv_fs_dir_set_locked(idx, fd, gen)) {
    pthread_mutex_unlock(&clv_fs_mu);
    close(fd);
    return CLV_FAIL;
  }
  if (reuse) clv_fs_ndir_free--;
  else atomic_store_explicit(&clv_fs_ndirs, idx + 1, memory_order_release);
  id = (gen << 32) | (uint64_t)idx;
  if (has_st) clv_fs_pin_add_locked(st.st_dev, st.st_ino, id);
  pthread_mutex_unlock(&clv_fs_mu);
  return id;
}

/* The view's directory handle released (`Fs.release`): one view less. When none is left the
 * handle fails from now on and its descriptor is closed as soon as no operation uses it. The
 * root (handle 0) is never released. 0, or fsFail (the root, or a handle already released). */
uint64_t clever_fs_close_dir(uint8_t *fs) {
  clv_fs_op(fs);
  uint64_t dir = clv_io_ld(fs);
  size_t idx = (size_t)(dir & 0xffffffffu);
  uint64_t gen = dir >> 32;
  if (idx == 0 || idx >= atomic_load_explicit(&clv_fs_ndirs, memory_order_acquire)) return CLV_FAIL;
  clv_dir_chunk_t *ch = clv_fs_dir_chunk(idx);
  if (!ch) return CLV_FAIL;
  size_t i = idx & CLV_FD_CHUNK_MASK;
  pthread_mutex_lock(&clv_fs_mu);
  uint64_t s = atomic_load_explicit(&ch->st[i], memory_order_acquire);
  if ((s >> 32) != gen || !(s & CLV_DIR_ALIVE) || ch->views[i] == 0) {
    pthread_mutex_unlock(&clv_fs_mu);
    return CLV_FAIL;
  }
  if (--ch->views[i] > 0) {
    pthread_mutex_unlock(&clv_fs_mu);
    return 0;
  }
  if (ch->pinned[i]) {
    clv_fs_pin_del_locked(ch->dev[i], ch->ino[i], dir);
    ch->pinned[i] = 0;
  }
  uint64_t old = atomic_fetch_and_explicit(&ch->st[i], ~CLV_DIR_ALIVE, memory_order_acq_rel);
  pthread_mutex_unlock(&clv_fs_mu);
  clv_fs_dcache_invalidate(); /* no listing kept for a handle that is gone */
  if ((old & CLV_DIR_USES) == 0) clv_fs_dir_free(dir);
  return 0;
}

/* ---- directory scans (Fs.scanOpen / scanRead / scanClose) ---------------------------------
 * A scan handle is a directory opened one component at a time below a view, never following a
 * symbolic link, and tied to that view's directory: a handle is only usable through a view with
 * the same directory, so a handle cannot carry one view's reach into another. `scanRead` lists
 * many entries per call, each with its kind, sizes, inode, link count, device and mtime, which
 * is what a disk-usage walk needs without one `stat` per entry. Handles are (generation << 32 |
 * slot + 1), so a closed handle never names a reopened slot. */
#if defined(__APPLE__)
#include <os/lock.h>
#include <sys/attr.h>
#include <sys/vnode.h>
#endif
#define CLV_SCAN_ALIVE (1ull << 31)
#define CLV_SCAN_USES  0x7fffffffull
#if defined(__APPLE__)
extern int __getdirentries64(int fd, void *buf, size_t bufsize, off_t *basep);
#endif
typedef struct {
  _Atomic uint64_t st; /* (gen << 32) | CLV_SCAN_ALIVE | busy — co-located to avoid false sharing */
  int fd;              /* -1: free (immutable while CLV_SCAN_ALIVE) */
  uint32_t gen;        /* bits 32..62 of st (1..0x7fffffff) */
  _Atomic uint64_t view; /* the view directory id it was opened through (immutable while ALIVE) */
  DIR *dir;            /* fallback listing (readdir + fstatat), opened on first use */
  int bulk;            /* macOS: 1 getattrlistbulk works, 0 untried, -1 unsupported here */
  int done;
#if defined(__APPLE__)
  os_unfair_lock rd_mu; /* per-slot listing lock: avoids global clv_scan_mu on scanRead */
  off_t basep;       /* __getdirentries64 seek position */
#else
  pthread_mutex_t rd_mu;
#endif
} clv_scan_t;
typedef struct {
  clv_scan_t s[CLV_FD_CHUNK_SIZE];
} clv_scan_chunk_t;
#if defined(__APPLE__)
static os_unfair_lock clv_scan_mu = OS_UNFAIR_LOCK_INIT;
#define CLV_SCAN_LOCK()   os_unfair_lock_lock(&clv_scan_mu)
#define CLV_SCAN_UNLOCK() os_unfair_lock_unlock(&clv_scan_mu)
#else
static pthread_mutex_t clv_scan_mu = PTHREAD_MUTEX_INITIALIZER;
#define CLV_SCAN_LOCK()   pthread_mutex_lock(&clv_scan_mu)
#define CLV_SCAN_UNLOCK() pthread_mutex_unlock(&clv_scan_mu)
#endif
static _Atomic(clv_scan_chunk_t *) clv_scan_chunks[CLV_FD_MAX_CHUNKS];
static _Atomic size_t clv_nscans = 0;
static size_t *clv_scan_free, clv_nfree, clv_capfree; /* under clv_scan_mu */
#define CLV_SCAN_TFREE_CAP 256
static _Thread_local size_t clv_scan_tfree[CLV_SCAN_TFREE_CAP];
static _Thread_local int clv_scan_ntfree = 0;

static clv_scan_chunk_t *clv_scan_chunk(size_t idx) {
  size_t c = idx >> CLV_FD_CHUNK_SHIFT;
  if (c >= CLV_FD_MAX_CHUNKS) return 0;
  return atomic_load_explicit(&clv_scan_chunks[c], memory_order_acquire);
}

static void clv_scan_push_global_locked(size_t slot) {
  if (clv_nfree == clv_capfree) {
    size_t nc = clv_capfree ? clv_capfree * 2 : 256;
    size_t *nf = realloc(clv_scan_free, nc * sizeof *nf);
    if (nf) { clv_scan_free = nf; clv_capfree = nc; }
  }
  if (clv_nfree < clv_capfree) clv_scan_free[clv_nfree++] = slot;
}

static void clv_scan_flush_tfree(void) {
  if (clv_scan_ntfree <= 0) return;
  CLV_SCAN_LOCK();
  while (clv_scan_ntfree > 0) clv_scan_push_global_locked(clv_scan_tfree[--clv_scan_ntfree]);
  CLV_SCAN_UNLOCK();
}

/* Recycle a slot that has exclusive ownership (CLV_SCAN_ALIVE == 0 and USES == 0). */
static void clv_scan_recycle_exclusive(size_t slot) {
  clv_scan_chunk_t *ch = clv_scan_chunk(slot);
  if (!ch) return;
  clv_scan_t *e = &ch->s[slot & CLV_FD_CHUNK_MASK];
  int fd = e->fd;
  DIR *d = e->dir;
  e->fd = -1;
  e->dir = 0;
  if (clv_scan_ntfree < CLV_SCAN_TFREE_CAP) {
    clv_held_ensure_key();
    clv_scan_tfree[clv_scan_ntfree++] = slot;
  } else {
    CLV_SCAN_LOCK();
    for (int k = 0; k < CLV_SCAN_TFREE_CAP / 2; k++)
      clv_scan_push_global_locked(clv_scan_tfree[--clv_scan_ntfree]);
    clv_scan_push_global_locked(slot);
    CLV_SCAN_UNLOCK();
  }
  if (d) closedir(d); else if (fd >= 0) close(fd);
}

static void clv_scan_unuse(uint64_t slot) {
  clv_scan_chunk_t *ch = clv_scan_chunk((size_t)slot);
  if (!ch) return;
  size_t i = (size_t)slot & CLV_FD_CHUNK_MASK;
  uint64_t old = atomic_fetch_sub_explicit(&ch->s[i].st, 1, memory_order_acq_rel);
  if ((old & CLV_SCAN_USES) != 1 || (old & CLV_SCAN_ALIVE)) return;
  clv_scan_recycle_exclusive((size_t)slot);
}

/* Lock-free lookup of scan `h` through `view`: pins its descriptor until this thread's next
 * file operation (so it stays open whatever other threads close). Returns fd >= 0, or -1. */
static int clv_scan_get_fd(uint64_t h, uint64_t view, size_t *slot) {
  uint32_t sl = (uint32_t)h;
  uint64_t g = h >> 32;
  if (sl == 0 || g == 0 || g > 0x7fffffffu || !clv_fs_dir_live(view)) return -1;
  size_t idx = (size_t)(sl - 1);
  if (idx >= atomic_load_explicit(&clv_nscans, memory_order_acquire)) return -1;
  clv_scan_chunk_t *ch = clv_scan_chunk(idx);
  if (!ch) return -1;
  size_t i = idx & CLV_FD_CHUNK_MASK;
  uint64_t st = atomic_load_explicit(&ch->s[i].st, memory_order_acquire);
  for (;;) {
    if ((st >> 32) != g || !(st & CLV_SCAN_ALIVE) || (st & CLV_SCAN_USES) == CLV_SCAN_USES)
      return -1;
    if (atomic_compare_exchange_weak_explicit(&ch->s[i].st, &st, st + 1, memory_order_acq_rel,
                                              memory_order_acquire))
      break;
  }
  clv_scan_t *e = &ch->s[i];
  if (atomic_load_explicit(&e->view, memory_order_relaxed) != view || e->fd < 0) {
    clv_scan_unuse((uint64_t)idx);
    return -1;
  }
  int fd = e->fd;
  clv_fs_hold((uint64_t)idx, 1);
  if (slot) *slot = idx;
  return fd;
}

/* the directory `name` (one component) in the scan `h` (0: the view's own directory): a handle,
 * or fsFail */
static pthread_once_t clv_scan_once = PTHREAD_ONCE_INIT;
static void clv_scan_raise_nofile(void) { /* scans hold many directories open: as many as allowed */
  struct rlimit rl;
  if (getrlimit(RLIMIT_NOFILE, &rl) == 0 && rl.rlim_cur < rl.rlim_max) {
    rlim_t want = rl.rlim_max;
#if defined(__APPLE__) && defined(OPEN_MAX)
    if (want > 10240) want = 10240; /* setrlimit refuses more than OPEN_MAX-ish on macOS */
#endif
    if (want > rl.rlim_cur) { rl.rlim_cur = want; setrlimit(RLIMIT_NOFILE, &rl); }
  }
}
static void clv_fs_raise_nofile_once(void) { pthread_once(&clv_scan_once, clv_scan_raise_nofile); }

static int clv_fs_one_name(const uint8_t *p, uint64_t n, char *out) {
  if (!p || n == 0 || n > 1023 || memchr(p, '/', (size_t)n) || memchr(p, 0, (size_t)n) ||
      (n == 1 && p[0] == '.') || (n == 2 && p[0] == '.' && p[1] == '.')) return 0;
  memcpy(out, p, (size_t)n);
  out[n] = 0;
  return 1;
}

/* Reuse the last operation's pin only for the very same live generation and
 * view. Otherwise give it back before looking up the new directory. */
static int clv_scan_base(uint8_t *fs, uint64_t h) {
  uint64_t view = clv_io_ld(fs);
  uint32_t sl = (uint32_t)h;
  if (sl && clv_nheld == 1 && clv_held[0].scan && clv_held[0].id == sl - 1) {
    clv_scan_t *s = &clv_scan_chunk(sl - 1)->s[(sl - 1) & CLV_FD_CHUNK_MASK];
    uint64_t st = atomic_load_explicit(&s->st, memory_order_acquire);
    if ((st >> 32) == (h >> 32) && (st & CLV_SCAN_ALIVE) &&
        atomic_load_explicit(&s->view, memory_order_relaxed) == view && clv_fs_dir_live(view)) {
      clv_io_st(fs + 16, clv_io_ld(fs + 16) + 1);
      return s->fd;
    }
  }
  clv_fs_op(fs);
  return h ? clv_scan_get_fd(h, view, NULL) : clv_fs_pin_dirfd(view);
}

uint64_t clever_fs_scan_open(uint8_t *fs, uint64_t h, uint8_t *p, uint64_t n) {
  clv_fs_raise_nofile_once();
  int base = clv_scan_base(fs, h);
  if (base < 0 || !p) return CLV_FAIL;
  uint64_t view = clv_io_ld(fs);
  char nm[1024];
  if (n == 1 && p[0] == '.') strcpy(nm, ".");
  else if (!clv_fs_one_name(p, n, nm)) return CLV_FAIL;
  int fd;
  do fd = openat(base, nm, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
  while (fd < 0 && errno == EINTR);
  if (fd < 0) return (errno == EMFILE || errno == ENFILE) ? CLV_FAIL - 1 : CLV_FAIL;
  size_t slot;
  int fresh = 0;
  if (clv_scan_ntfree > 0) {
    slot = clv_scan_tfree[--clv_scan_ntfree];
  } else {
    CLV_SCAN_LOCK();
    if (clv_nfree) {
      slot = clv_scan_free[--clv_nfree];
      while (clv_nfree && clv_scan_ntfree < CLV_SCAN_TFREE_CAP / 2) {
        clv_held_ensure_key();
        clv_scan_tfree[clv_scan_ntfree++] = clv_scan_free[--clv_nfree];
      }
    } else {
      slot = atomic_load_explicit(&clv_nscans, memory_order_relaxed);
      size_t c = slot >> CLV_FD_CHUNK_SHIFT;
      if (c >= CLV_FD_MAX_CHUNKS) {
        CLV_SCAN_UNLOCK(); close(fd); return CLV_FAIL;
      }
      clv_scan_chunk_t *ch0 = atomic_load_explicit(&clv_scan_chunks[c], memory_order_relaxed);
      if (!ch0) {
        ch0 = calloc(1, sizeof(clv_scan_chunk_t));
        if (!ch0) { CLV_SCAN_UNLOCK(); close(fd); return CLV_FAIL; }
        for (size_t k = 0; k < CLV_FD_CHUNK_SIZE; k++) ch0->s[k].fd = -1;
        atomic_store_explicit(&clv_scan_chunks[c], ch0, memory_order_release);
      }
      fresh = 1;
      atomic_store_explicit(&clv_nscans, slot + 1, memory_order_release);
    }
    CLV_SCAN_UNLOCK();
  }
  clv_scan_chunk_t *ch = atomic_load_explicit(&clv_scan_chunks[slot >> CLV_FD_CHUNK_SHIFT], memory_order_acquire);
  size_t i = slot & CLV_FD_CHUNK_MASK;
  clv_scan_t *s = &ch->s[i];
  uint32_t gen = (s->gen + 1u) & 0x7fffffffu;
  if (gen == 0) gen = 1;
  s->fd = fd; s->gen = gen;
  atomic_store_explicit(&s->view, view, memory_order_relaxed);
  s->dir = 0; s->bulk = 0; s->done = 0;
#if defined(__APPLE__)
  s->rd_mu = OS_UNFAIR_LOCK_INIT;
  s->basep = 0;
  (void)fresh;
#else
  if (fresh && pthread_mutex_init(&s->rd_mu, NULL) != 0) {
    close(fd);
    s->fd = -1;
    return CLV_FAIL;
  }
#endif
  atomic_store_explicit(&s->st, ((uint64_t)gen << 32) | CLV_SCAN_ALIVE, memory_order_release);
  return ((uint64_t)gen << 32) | (uint64_t)(slot + 1);
}

/* closed now, or by the last operation that uses it (another thread's, still working) */
uint64_t clever_fs_scan_close(uint8_t *fs, uint64_t h) {
  uint64_t view = clv_io_ld(fs);
  uint32_t sl = (uint32_t)h;
  uint64_t g = h >> 32;
  if (sl == 0 || g == 0 || g > 0x7fffffffu) { clv_fs_op(fs); return CLV_FAIL; }
  size_t slot = (size_t)(sl - 1);
  if (clv_nheld == 1 && clv_held[0].scan && (size_t)clv_held[0].id == slot) {
    clv_scan_chunk_t *ch = clv_scan_chunk(slot);
    if (ch) {
      size_t i = slot & CLV_FD_CHUNK_MASK;
      uint64_t st = atomic_load_explicit(&ch->s[i].st, memory_order_acquire);
      if ((st >> 32) == g && (st & CLV_SCAN_ALIVE) && (st & CLV_SCAN_USES) >= 1 &&
          atomic_load_explicit(&ch->s[i].view, memory_order_relaxed) == view) {
        clv_nheld = 0;
        clv_io_st(fs + 16, clv_io_ld(fs + 16) + 1);
        for (;;) {
          if ((st >> 32) != g || !(st & CLV_SCAN_ALIVE)) {
            clv_scan_unuse((uint64_t)slot);
            return CLV_FAIL;
          }
          uint64_t next = (st - 1) & ~CLV_SCAN_ALIVE;
          if (atomic_compare_exchange_weak_explicit(&ch->s[i].st, &st, next,
                                                    memory_order_acq_rel, memory_order_acquire)) {
            if ((next & CLV_SCAN_USES) == 0) clv_scan_recycle_exclusive(slot);
            return 0;
          }
        }
      }
    }
  }
  clv_fs_op(fs);
  if (slot >= atomic_load_explicit(&clv_nscans, memory_order_acquire)) return CLV_FAIL;
  clv_scan_chunk_t *ch = clv_scan_chunk(slot);
  if (!ch) return CLV_FAIL;
  size_t i = slot & CLV_FD_CHUNK_MASK;
  uint64_t st = atomic_load_explicit(&ch->s[i].st, memory_order_acquire);
  for (;;) {
    if ((st >> 32) != g || !(st & CLV_SCAN_ALIVE) ||
        atomic_load_explicit(&ch->s[i].view, memory_order_relaxed) != view)
      return CLV_FAIL;
    if (atomic_compare_exchange_weak_explicit(&ch->s[i].st, &st, st & ~CLV_SCAN_ALIVE,
                                              memory_order_acq_rel, memory_order_acquire))
      break;
  }
  if ((st & CLV_SCAN_USES) == 0) clv_scan_recycle_exclusive(slot);
  return 0;
}

/* one record: kind u8 (1 file, 2 directory, 3 symbolic link, 4 other), name length u16, link
 * count u32, device u32, allocated bytes u64, length u64, inode u64, mtime ns u64, the name */
#define CLV_SCAN_HDR 43u
static void clv_io_st16(uint8_t *p, uint16_t v) { memcpy(p, &v, 2); }
static void clv_io_st32(uint8_t *p, uint32_t v) { memcpy(p, &v, 4); }
static uint64_t clv_scan_rec(uint8_t *o, unsigned kind, const char *nm, size_t nl, uint32_t nlink,
                             uint32_t dev, uint64_t alloc, uint64_t len, uint64_t ino, uint64_t mt) {
  o[0] = (uint8_t)kind;
  clv_io_st16(o + 1, (uint16_t)nl);
  clv_io_st32(o + 3, nlink); clv_io_st32(o + 7, dev);
  clv_io_st(o + 11, alloc); clv_io_st(o + 19, len); clv_io_st(o + 27, ino); clv_io_st(o + 35, mt);
  memcpy(o + CLV_SCAN_HDR, nm, nl);
  return CLV_SCAN_HDR + nl;
}
static unsigned clv_scan_kind(mode_t m) {
  return S_ISREG(m) ? 1 : S_ISDIR(m) ? 2 : S_ISLNK(m) ? 3 : 4;
}

uint64_t clever_fs_scan_unlink(uint8_t *fs, uint64_t h, uint8_t *p, uint64_t n, uint64_t dir) {
  uint64_t ro = clv_fs_op(fs);
  if (ro || dir > 1) return CLV_FAIL;
  char nm[1024];
  if (!clv_fs_one_name(p, n, nm)) return CLV_FAIL;
  uint64_t view = clv_io_ld(fs);
  int base;
  if (h == 0) {
    base = clv_fs_pin_dirfd(view);
    if (base < 0) return CLV_FAIL;
  } else {
    base = clv_scan_get_fd(h, view, 0);
    if (base < 0) return CLV_FAIL;
  }
  struct stat st;
  if (fstatat(base, nm, &st, AT_SYMLINK_NOFOLLOW) != 0) return CLV_FAIL;
  if ((S_ISDIR(st.st_mode) ? 1u : 0u) != dir) return CLV_FAIL;
  if (unlinkat(base, nm, dir ? AT_REMOVEDIR : 0) != 0) return CLV_FAIL;
  clv_fs_dcache_invalidate();
  return 0;
}

/* The file `name` (one component: no `/`, not `.` or `..`) in the directory of scan `h` (0: the
 * view's own) opened to read, never following a symbolic link (O_NOFOLLOW): one `openat` on
 * the scan's descriptor. A handle as `open` gives with mode 0 (read, readAt, seek, close),
 * in a read-only view too; only a regular file is opened. fsFail - 1: too many files open;
 * fsFail - 2: no such entry; fsFail - 3: a symbolic link; fsFail otherwise. */
static uint64_t clv_scan_file(uint8_t *fs, uint64_t h, uint8_t *p, uint64_t n, int fused) {
  int base = clv_scan_base(fs, h);
  char nm[1024];
  if (base < 0 || !clv_fs_one_name(p, n, nm)) return CLV_FAIL;
  int fd;
  do fd = openat(base, nm, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK);
  while (fd < 0 && errno == EINTR);
  if (fd < 0) {
    switch (errno) {
    case EMFILE: case ENFILE: return CLV_FAIL - 1;
    case ENOENT: return CLV_FAIL - 2;
    case ELOOP:
#if defined(__FreeBSD__) || defined(__NetBSD__)
    case EMLINK: /* their answer for O_NOFOLLOW on a link */
#endif
      return CLV_FAIL - 3;
    default: return CLV_FAIL;
    }
  }
  struct stat st;
  int ok = fstat(fd, &st) == 0;
  if (!ok || !S_ISREG(st.st_mode) || (!fused && !clv_fs_set_mode(fd, 1))) {
    close(fd);
    return fused && ok && S_ISDIR(st.st_mode) ? CLV_FAIL - 3 : CLV_FAIL;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_fs_scan_open_file(uint8_t *fs, uint64_t h, uint8_t *p, uint64_t n) {
  return clv_scan_file(fs, h, p, n, 0);
}

uint64_t clever_fs_move_to(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *to, uint8_t *q, uint64_t m) {
  uint64_t ro = clv_fs_op(fs);
  uint64_t ro2 = clv_fs_op(to);
  if (ro || ro2) return CLV_FAIL;
  char nm[1024];
  if (!clv_fs_one_name(q, m, nm)) return CLV_FAIL;
  int tdir = clv_fs_pin_dirfd(clv_io_ld(to));
  if (tdir < 0) return CLV_FAIL;
  char fstack[256], *fleaf = 0;
  int own_fdir = 0;
  int fdir = clv_fs_resolve_parent(clv_io_ld(fs), p, n, fstack, sizeof fstack, &fleaf, &own_fdir);
  if (fdir < 0) return CLV_FAIL;
  int r;
#if defined(__APPLE__)
  r = renameatx_np(fdir, fleaf, tdir, nm, RENAME_EXCL);
#elif defined(__linux__) && defined(SYS_renameat2)
  r = (int)syscall(SYS_renameat2, fdir, fleaf, tdir, nm, 1u /* RENAME_NOREPLACE */);
#else
  r = -1; errno = ENOSYS;
#endif
  int err = errno;
  if (fleaf != fstack) free(fleaf);
  if (own_fdir) close(fdir);
  if (r == 0) { clv_fs_dcache_invalidate(); return 0; }
  return err == EEXIST ? CLV_FAIL - 1 : err == EXDEV ? CLV_FAIL - 2 : CLV_FAIL;
}

#define CLV_SLIM_HDR 11u
#define CLV_SLIM_EOF (1ull << 62)

/* Unified directory scan read:
 * - slim == 0: 43-byte full stat record (Fs.scanRead)
 * - slim == 1: 11-byte slim record [kind u8][nl u16][size u64][name] with bit 62 EOF flag
 *   (Fs.scanReadSlim); when with_size == 0 uses readdir + d_type (zero size/inode lookup). */
#if defined(__APPLE__)
/* Cached per-view filesystem topology (computed once per view: 1 fstat + 1 fstatfs + 1 getfsstat,
 * zero syscalls per directory):
 * - bit 1 (CLV_VFS_PURE_APFS): view root is APFS and no non-APFS mount is beneath it ->
 *   apfs_vnop_readdir packs dirents until EOF or next entry (<= sizeof(struct dirent)) doesn't fit.
 * - bit 2 (CLV_VFS_SINGLE_DEV): no other mountpoint of any filesystem is strictly beneath view ->
 *   every entry shares root_dev, so getattrlistbulk can omit FSOPT_RETURN_REALDEV & ATTR_CMN_DEVID. */
#define CLV_VFS_INIT       1u
#define CLV_VFS_PURE_APFS  2u
#define CLV_VFS_SINGLE_DEV 4u

static uint8_t clv_view_fs_flags(uint64_t view, dev_t *dev_out) {
  /* Pin the view through initialization so a concurrent release cannot
   * publish cached topology for the wrong generation. */
  int vfd = clv_fs_pin_dirfd(view);
  if (vfd < 0) return 0;
  size_t idx = (size_t)(uint32_t)view;
  clv_dir_chunk_t *ch = clv_fs_dir_chunk(idx);
  if (!ch) return 0;
  size_t i = idx & CLV_FD_CHUNK_MASK;
  uint8_t cached = atomic_load_explicit(&ch->fs_flags[i], memory_order_acquire);
  if (cached != 0) {
    if (dev_out) *dev_out = ch->root_dev[i];
    return cached;
  }
  uint8_t res = CLV_VFS_INIT;
  dev_t rdev = 0;
  struct stat st;
  struct statfs sfs;
  if (fstat(vfd, &st) == 0 && fstatfs(vfd, &sfs) == 0) {
    rdev = st.st_dev;
    int root_apfs = strcmp(sfs.f_fstypename, "apfs") == 0;
    char vpath[PATH_MAX];
    if (fcntl(vfd, F_GETPATH, vpath) == 0) {
      size_t vlen = strlen(vpath);
      while (vlen > 1 && vpath[vlen - 1] == '/') vpath[--vlen] = 0;
      int nm = getfsstat(NULL, 0, MNT_NOWAIT);
      if (nm > 0) {
        size_t alloc_n = (size_t)nm + 8u;
        struct statfs *mnts = malloc(alloc_n * sizeof(*mnts));
        if (mnts) {
          int got_m = getfsstat(mnts, (int)(alloc_n * sizeof(*mnts)), MNT_NOWAIT);
          if (got_m > 0 && (size_t)got_m < alloc_n) {
            int ok_apfs = root_apfs;
            int ok_single = 1;
            for (int k = 0; k < got_m; k++) {
              const char *mp = mnts[k].f_mntonname;
              int under = (vlen == 1 && vpath[0] == '/')
                ? (mp[0] == '/' && mp[1] != '\0')
                : (strncmp(mp, vpath, vlen) == 0 && mp[vlen] == '/');
              if (under) {
                ok_single = 0;
                if (strcmp(mnts[k].f_fstypename, "apfs") != 0) ok_apfs = 0;
              }
            }
            if (ok_apfs) res |= CLV_VFS_PURE_APFS;
            if (ok_single) res |= CLV_VFS_SINGLE_DEV;
          }
          free(mnts);
        }
      }
    }
  }
  ch->root_dev[i] = rdev;
  atomic_store_explicit(&ch->fs_flags[i], res, memory_order_release);
  if (dev_out) *dev_out = rdev;
  return res;
}
#endif

/* Names-only batches have one layout per target. Bit 61 selects the Darwin
 * stride format. Other targets reuse scanReadSlim(0) unchanged. No object
 * pointer or live OS resource is ever passed through the record stream. */
#define CLV_NAMES_DARWIN (1ull << 61)
#if defined(__APPLE__)
_Static_assert(offsetof(struct dirent, d_ino) == 0 &&
               offsetof(struct dirent, d_reclen) == 16 &&
               offsetof(struct dirent, d_namlen) == 18 &&
               offsetof(struct dirent, d_type) == 20 &&
               offsetof(struct dirent, d_name) == 21, "Darwin dirent64 layout");

/* Validate before passing names to fstatat. Preserve the stride and name
 * position, scrubbing metadata and padding. A mutable Bytes sub-slice need
 * not have the alignment of struct dirent, so use byte loads / memcpy. */
static int clv_names_normalize(int fd, uint8_t *p, size_t n) {
  while (n != 0) {
    if (n < 22) return 0;
    uint16_t stride, len;
    memcpy(&stride, p + 16, 2);
    memcpy(&len, p + 18, 2);
    if (stride > n || (stride & 3) || (size_t)len + 22 > stride || p[21 + len] != 0 ||
        memchr(p + 21, 0, len) || memchr(p + 21, '/', len)) return 0;
    uint8_t *name = p + 21;
    uint8_t kind = 0;
    if (clv_io_ld(p) == 0 || (name[0] == '.' && (len == 1 || (len == 2 && name[1] == '.')))) {
      clv_io_st16(p + 18, 0);
      len = 0;
    } else {
      if (!len) return 0;
      switch (p[20]) {
        case DT_REG: kind = 1; break;
        case DT_DIR: kind = 2; break;
        case DT_LNK: kind = 3; break;
        case DT_UNKNOWN: {
          struct stat st;
          kind = fstatat(fd, (char *)name, &st, AT_SYMLINK_NOFOLLOW) == 0
            ? clv_scan_kind(st.st_mode) : 4;
          break;
        }
        default: kind = 4; break;
      }
    }
    memset(p, 0, 16);
    p[20] = kind;
    memset(name + len, 0, stride - 21 - len);
    n -= stride;
    p += stride;
  }
  return 1;
}

/* The caller holds rd_mu and a live scan pin. As in the packed scanner,
 * short-read EOF is restricted to pure APFS views. */
static uint64_t clv_scan_names_darwin(clv_scan_t *scan, uint64_t view, int fd,
                                      uint8_t *buf, uint64_t m) {
  if (scan->done) return CLV_NAMES_DARWIN | CLV_SLIM_EOF;
  size_t cap = m > 65536u ? 65536u : ((size_t)m & ~(size_t)4095u);
  int got;
  do got = __getdirentries64(fd, buf, cap, &scan->basep);
  while (got < 0 && errno == EINTR);
  if (got < 0) return CLV_FAIL;
  if ((size_t)got > cap || !clv_names_normalize(fd, buf, (size_t)got)) {
    memset(buf, 0, cap);
    return CLV_FAIL;
  }
  if (got == 0 || ((size_t)got <= cap - sizeof(struct dirent) &&
                   (clv_view_fs_flags(view, NULL) & CLV_VFS_PURE_APFS)))
    scan->done = 1;
  return CLV_NAMES_DARWIN | (uint64_t)got | (scan->done ? CLV_SLIM_EOF : 0);
}
#endif

/* The slot is pinned and locked for the entire batch, including fdopendir
 * and readdir. A directory stream may buffer entries beyond the kernel offset,
 * so once it is active all projections must keep using it. */
static uint64_t clv_scan_batch(clv_scan_t *s, uint8_t *buf, uint64_t m,
                               int slim, int with_size, int with_mtime, int eof_flag) {
  uint64_t w = 0;
  const uint64_t hdr = slim ? CLV_SLIM_HDR : CLV_SCAN_HDR;
  int fd = s->fd;
#if defined(__APPLE__)
  uint64_t view = atomic_load_explicit(&s->view, memory_order_relaxed);
  if (!s->dir && slim == 2) return clv_scan_names_darwin(s, view, fd, buf, m);
#endif
  if (s->done) return eof_flag ? CLV_SLIM_EOF : 0;
#if defined(__APPLE__)
  if (s->bulk >= 0 && slim && !with_size) {
    /* Compact the same checked dirents in place. Each record shrinks by at
     * least eleven bytes, so an unread name is never overwritten. */
    for (;;) {
      uint64_t r = clv_scan_names_darwin(s, view, fd, buf, m);
      if (r >> 63) return r;
      size_t n = r & (CLV_NAMES_DARWIN - 1);
      for (size_t off = 0; off < n;) {
        uint16_t stride, len;
        memcpy(&stride, buf + off + 16, 2);
        memcpy(&len, buf + off + 18, 2);
        if (len) {
          buf[w] = buf[off + 20];
          clv_io_st16(buf + w + 1, len);
          clv_io_st(buf + w + 3, 0);
          memmove(buf + w + CLV_SLIM_HDR, buf + off + 21, len);
          w += CLV_SLIM_HDR + len;
        }
        off += stride;
      }
      if (w || s->done) return w | (r & CLV_SLIM_EOF);
    }
  }
  if (s->bulk >= 0) {
    static _Thread_local char raw[65536];
    dev_t view_dev = 0;
    int single_dev = 0;
    if (!slim) {
      uint8_t vfs_flags = clv_view_fs_flags(view, &view_dev);
      single_dev = (vfs_flags & CLV_VFS_SINGLE_DEV) != 0;
    }
    struct attrlist al = {.bitmapcount = ATTR_BIT_MAP_COUNT,
                          .commonattr = slim
                            ? (ATTR_CMN_RETURNED_ATTRS | ATTR_CMN_NAME | ATTR_CMN_OBJTYPE)
                            : (ATTR_CMN_RETURNED_ATTRS | ATTR_CMN_NAME |
                               (single_dev ? 0u : ATTR_CMN_DEVID) |
                               ATTR_CMN_OBJTYPE | (with_mtime ? ATTR_CMN_MODTIME : 0u) | ATTR_CMN_FILEID),
                          .fileattr = slim
                            ? (with_size ? ATTR_FILE_DATALENGTH : 0u)
                            : (ATTR_FILE_LINKCOUNT | ATTR_FILE_DATALENGTH | ATTR_FILE_ALLOCSIZE)};
    uint64_t opts = (slim || single_dev)
      ? (FSOPT_NOFOLLOW | FSOPT_NOINMEMUPDATE)
      : (FSOPT_NOFOLLOW | FSOPT_RETURN_REALDEV | FSOPT_NOINMEMUPDATE);
    while (w + 4096 <= m) {
      size_t avail = (size_t)(m - w);
      size_t cap = avail > sizeof raw ? sizeof raw : avail;
      int got;
      do got = getattrlistbulk(fd, &al, raw, cap, opts);
      while (got < 0 && errno == EINTR);
      if (got < 0 && s->bulk == 0 && (errno == ENOTSUP || errno == EINVAL)) { s->bulk = -1; break; }
      if (got < 0) return CLV_FAIL;
      s->bulk = 1;
      if (got == 0) { s->done = 1; break; }
      char *e = raw;
      for (int i = 0; i < got; i++) {
        uint32_t len;
        if ((size_t)(raw + cap - e) < sizeof len) return CLV_FAIL;
        memcpy(&len, e, sizeof len);
        if (len > (size_t)(raw + cap - e) ||
            len < sizeof len + sizeof(attribute_set_t) + sizeof(attrreference_t)) return CLV_FAIL;
        const char *q = e + sizeof len;
        attribute_set_t rs; memcpy(&rs, q, sizeof rs); q += sizeof rs;
        if (!(rs.commonattr & ATTR_CMN_NAME)) return CLV_FAIL;
        attrreference_t nr; memcpy(&nr, q, sizeof nr);
        if (nr.attr_dataoffset < (int)sizeof nr || nr.attr_dataoffset > e + len - q) return CLV_FAIL;
        const char *nm = q + nr.attr_dataoffset;
        q += sizeof nr;
        if (nr.attr_length < 2 || nr.attr_length > (size_t)(e + len - nm) ||
            nm[nr.attr_length - 1] != 0) return CLV_FAIL;
        size_t nl = nr.attr_length - 1;
        dev_t dev = single_dev ? view_dev : 0;
        fsobj_type_t t = VNON;
        struct timespec mt = {0, 0};
        uint64_t ino = 0;
        uint32_t nlink = 1;
        off_t tot = 0, alloc = 0;
        /* Returned attributes are packed in bitmap order, with no guarantee
         * of alignment, and optional fields may be absent. */
#define CLV_ATTR(mask, value) do { if (mask) { \
  if ((size_t)(nm - q) < sizeof(value)) return CLV_FAIL; \
  memcpy(&(value), q, sizeof(value)); q += sizeof(value); \
} } while (0)
        CLV_ATTR(rs.commonattr & ATTR_CMN_DEVID, dev);
        CLV_ATTR(rs.commonattr & ATTR_CMN_OBJTYPE, t);
        CLV_ATTR(rs.commonattr & ATTR_CMN_MODTIME, mt);
        CLV_ATTR(rs.commonattr & ATTR_CMN_FILEID, ino);
        CLV_ATTR(rs.fileattr & ATTR_FILE_LINKCOUNT, nlink);
        CLV_ATTR(rs.fileattr & ATTR_FILE_ALLOCSIZE, alloc);
        CLV_ATTR(rs.fileattr & ATTR_FILE_DATALENGTH, tot);
#undef CLV_ATTR
        unsigned kind = t == VREG ? 1 : t == VDIR ? 2 : t == VLNK ? 3 : 4;
        if (nl > 0xffff || hdr + nl > m - w) return CLV_FAIL;
        if (slim) {
          buf[w] = (uint8_t)kind;
          clv_io_st16(buf + w + 1, (uint16_t)nl);
          clv_io_st(buf + w + 3, kind == 1 ? (uint64_t)tot : 0);
          memcpy(buf + w + CLV_SLIM_HDR, nm, nl);
          w += CLV_SLIM_HDR + nl;
        } else {
          uint64_t mt_ns = with_mtime ? ((uint64_t)mt.tv_sec * 1000000000ull + (uint64_t)mt.tv_nsec) : 0;
          w += clv_scan_rec(buf + w, kind, nm, nl, nlink, (uint32_t)dev, (uint64_t)alloc,
                            (uint64_t)tot, ino, mt_ns);
        }
        e += len;
      }
      if (!eof_flag) break;
    }
    if (s->bulk >= 0) return w | ((eof_flag && s->done) ? CLV_SLIM_EOF : 0);
  }
#endif
  if (!s->dir) {
    s->dir = fdopendir(fd);
    if (!s->dir) return errno == EMFILE || errno == ENFILE ? CLV_FAIL - 1 : CLV_FAIL;
  }
  for (;;) {
    if (w + hdr + 1024 > m) break;
    errno = 0;
    struct dirent *d = readdir(s->dir);
    if (!d) {
      if (errno) return CLV_FAIL;
      s->done = 1;
      break;
    }
    if (d->d_name[0] == '.' && (d->d_name[1] == 0 || (d->d_name[1] == '.' && d->d_name[2] == 0)))
      continue;
#if defined(__APPLE__)
    size_t nl = d->d_namlen;
#else
    size_t nl = strlen(d->d_name);
#endif
    if (nl > 0xffff || hdr + nl > m - w) return CLV_FAIL;
    if (slim) {
      unsigned kind = 4; uint64_t tot = 0;
      if (!with_size && d->d_type != DT_UNKNOWN) {
        kind = d->d_type == DT_REG ? 1 : d->d_type == DT_DIR ? 2 : d->d_type == DT_LNK ? 3 : 4;
      } else {
        struct stat st;
        if (fstatat(fd, d->d_name, &st, AT_SYMLINK_NOFOLLOW) == 0) {
          kind = clv_scan_kind(st.st_mode);
          if (with_size && kind == 1) tot = (uint64_t)st.st_size;
        }
      }
      buf[w] = (uint8_t)kind;
      clv_io_st16(buf + w + 1, (uint16_t)nl);
      clv_io_st(buf + w + 3, tot);
      memcpy(buf + w + CLV_SLIM_HDR, d->d_name, nl);
      w += CLV_SLIM_HDR + nl;
    } else {
      struct stat st;
      if (fstatat(fd, d->d_name, &st, AT_SYMLINK_NOFOLLOW) != 0) {
        w += clv_scan_rec(buf + w, 4, d->d_name, nl, 0, 0, 0, 0, (uint64_t)d->d_ino, 0);
        continue;
      }
      w += clv_scan_rec(buf + w, clv_scan_kind(st.st_mode), d->d_name, nl, (uint32_t)st.st_nlink,
                        (uint32_t)st.st_dev, (uint64_t)st.st_blocks * 512u, (uint64_t)st.st_size,
                        (uint64_t)st.st_ino, with_mtime ? clv_fs_stat_mtime(&st) : 0);
    }
  }
  return (eof_flag && s->done) ? (w | CLV_SLIM_EOF) : w;
}

static uint64_t clv_scan_read_impl(uint8_t *fs, uint64_t h, uint8_t *buf, uint64_t m,
                                   int slim, int with_size, int with_mtime, int eof_flag) {
  clv_fs_op(fs);
  size_t slot;
  if (!buf || m < 4096 || clv_scan_get_fd(h, clv_io_ld(fs), &slot) < 0) return CLV_FAIL;
  clv_scan_t *s = &clv_scan_chunk(slot)->s[slot & CLV_FD_CHUNK_MASK];
#if defined(__APPLE__)
  os_unfair_lock_lock(&s->rd_mu);
#else
  pthread_mutex_lock(&s->rd_mu);
#endif
  uint64_t r = clv_scan_batch(s, buf, m, slim, with_size, with_mtime, eof_flag);
#if defined(__APPLE__)
  os_unfair_lock_unlock(&s->rd_mu);
#else
  pthread_mutex_unlock(&s->rd_mu);
#endif
  return r;
}

uint64_t clever_fs_scan_read(uint8_t *fs, uint64_t h, uint8_t *buf, uint64_t m) {
  return clv_scan_read_impl(fs, h, buf, m, 0, 1, 1, 0);
}

uint64_t clever_fs_scan_read_full(uint8_t *fs, uint64_t h, uint8_t *buf, uint64_t m, uint64_t with_mtime) {
  return clv_scan_read_impl(fs, h, buf, m, 0, 1, with_mtime != 0, 1);
}

uint64_t clever_fs_scan_read_slim(uint8_t *fs, uint64_t h, uint8_t *buf, uint64_t m, uint64_t with_size) {
  return clv_scan_read_impl(fs, h, buf, m, 1, with_size != 0, 0, 1);
}

uint64_t clever_fs_scan_read_names(uint8_t *fs, uint64_t h, uint8_t *buf, uint64_t m) {
  return clv_scan_read_impl(fs, h, buf, m, 2, 0, 0, 1);
}

/* Fused read: no file-table entry. Check the opened descriptor even when
 * m == 0, so directories and FIFOs never look like empty regular files. */
uint64_t clever_fs_scan_read_file(uint8_t *fs, uint64_t h, uint8_t *p, uint64_t n, uint8_t *buf, uint64_t m) {
  if ((!buf && m) || m > (uint64_t)SSIZE_MAX) { clv_fs_op(fs); return CLV_FAIL; }
  uint64_t file = clv_scan_file(fs, h, p, n, 1);
  if (file >> 63) return file;
  int fd = (int)(file - 1);
  uint64_t got = 0;
  while (got < m) {
    ssize_t r = read(fd, buf + got, (size_t)(m - got));
    if (r > 0) {
      got += (uint64_t)r;
    } else if (r == 0) {
      break;
    } else if (errno == EINTR) {
      continue;
    } else {
      int err = errno;
      close(fd);
      return err == EISDIR ? CLV_FAIL - 3 : CLV_FAIL;
    }
  }
  close(fd);
  return got;
}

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
  uint64_t watch, interest;
  size_t idx;
  int shut;
} clv_net_h;

static pthread_mutex_t clv_net_mu = PTHREAD_MUTEX_INITIALIZER;
static _Atomic int clv_net_mode = -1; /* -1 unknown, 0 sockets, 1 oracle */
static uint8_t **clv_net_peers;
static size_t *clv_net_peer_len, clv_net_npeers, clv_net_next;
static clv_net_h *clv_net_hs;
static size_t clv_net_nhs;

/* Tracked non-oracle descriptors (lock-free atomic chunk table):
 * bits 0..3: kind (0 untracked, 1 connection, 2 listener, 3 poller, 4 udp)
 * bit  4 (0x10): O_NONBLOCK already set on this fd
 * bit  5 (0x20): non-blocking connect() still in progress */
#define CLV_FD_KIND_MASK  0x0Fu
#define CLV_FD_NONBLOCK   0x10u
#define CLV_FD_CONNECTING 0x20u

static _Atomic(clv_fd_chunk_t *) clv_net_chunks[CLV_FD_MAX_CHUNKS];

/* Optional SIGINT/SIGTERM graceful shutdown flag (installed by Net.trapSignals). */
static _Atomic int clv_net_sig_stopped = 0;
static void clv_net_sig_handler(int sig) {
  (void)sig;
  atomic_store_explicit(&clv_net_sig_stopped, 1, memory_order_relaxed);
}

static int clv_net_track_fd(int fd, uint8_t state) {
  return clv_fdtbl_set(clv_net_chunks, &clv_net_mu, fd, state);
}

static inline uint8_t clv_net_fd_state(uint64_t h) {
  return clv_fdtbl_get(clv_net_chunks, h);
}

static inline int clv_net_fd_kind(uint64_t h) {
  return (int)(clv_net_fd_state(h) & CLV_FD_KIND_MASK);
}

static void clv_net_fd_set_flag(uint64_t h, uint8_t flag) {
  if (h == 0 || h - 1 > (uint64_t)INT_MAX) return;
  size_t idx = (size_t)(h - 1);
  size_t c = idx >> CLV_FD_CHUNK_SHIFT;
  if (c >= CLV_FD_MAX_CHUNKS) return;
  clv_fd_chunk_t *ch = atomic_load_explicit(&clv_net_chunks[c], memory_order_acquire);
  if (!ch) return;
  _Atomic uint8_t *slot = &ch->entries[idx & CLV_FD_CHUNK_MASK];
  uint8_t cur = atomic_load_explicit(slot, memory_order_acquire);
  while ((cur & CLV_FD_KIND_MASK) != 0 && !(cur & flag)) {
    if (atomic_compare_exchange_weak_explicit(slot, &cur, (uint8_t)(cur | flag),
                                              memory_order_acq_rel, memory_order_acquire))
      break;
  }
}

static void clv_net_fd_clear_flag(uint64_t h, uint8_t flag) {
  if (h == 0 || h - 1 > (uint64_t)INT_MAX) return;
  size_t idx = (size_t)(h - 1);
  size_t c = idx >> CLV_FD_CHUNK_SHIFT;
  if (c >= CLV_FD_MAX_CHUNKS) return;
  clv_fd_chunk_t *ch = atomic_load_explicit(&clv_net_chunks[c], memory_order_acquire);
  if (!ch) return;
  _Atomic uint8_t *slot = &ch->entries[idx & CLV_FD_CHUNK_MASK];
  uint8_t cur = atomic_load_explicit(slot, memory_order_acquire);
  while ((cur & CLV_FD_KIND_MASK) != 0 && (cur & flag)) {
    if (atomic_compare_exchange_weak_explicit(slot, &cur, (uint8_t)(cur & ~flag),
                                              memory_order_acq_rel, memory_order_acquire))
      break;
  }
}

/* Ensure fd of tracked handle `h` has O_NONBLOCK set, skipping fcntl when already tracked. */
static int clv_net_ensure_nonblock(uint64_t h, uint8_t st) {
  if (st & CLV_FD_NONBLOCK) return 1;
  int fd = (int)(h - 1);
  int fl = fcntl(fd, F_GETFL, 0);
  if (fl < 0) return 0;
  if (!(fl & O_NONBLOCK) && fcntl(fd, F_SETFL, fl | O_NONBLOCK) != 0) return 0;
  clv_net_fd_set_flag(h, CLV_FD_NONBLOCK);
  return 1;
}

static int clv_hexv(int c) {
  return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : c >= 'A' && c <= 'F' ? c - 'A' + 10 : 0;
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
    char line[65536];
    while (fgets(line, sizeof line, in)) {
      size_t L = strlen(line);
      if (L && line[L - 1] == '\n') line[--L] = 0;
      if (!L) continue;
      uint8_t *b = malloc(L + 1);
      if (!b) break;
      size_t m = 0;
      for (size_t i = 0; i < L; i++) {
        if (line[i] == '\\' && i + 1 < L) {
          char c = line[i + 1];
          if (c == 'n') { b[m++] = 10; i++; }
          else if (c == 'x' && i + 3 < L) { b[m++] = (uint8_t)(clv_hexv(line[i + 2]) * 16 + clv_hexv(line[i + 3])); i += 3; }
          else { b[m++] = (uint8_t)c; i++; }
        } else b[m++] = (uint8_t)line[i];
      }
      if (clv_net_npeers >= SIZE_MAX / sizeof(uint8_t *) - 1 ||
          clv_net_npeers >= SIZE_MAX / sizeof(size_t) - 1) {
        free(b);
        break;
      }
      uint8_t **np = realloc(clv_net_peers, (clv_net_npeers + 1) * sizeof(uint8_t *));
      if (!np) { free(b); break; }
      clv_net_peers = np;
      size_t *nl = realloc(clv_net_peer_len, (clv_net_npeers + 1) * sizeof(size_t));
      if (!nl) { free(b); break; }
      clv_net_peer_len = nl;
      clv_net_peers[clv_net_npeers] = b;
      clv_net_peer_len[clv_net_npeers++] = m;
    }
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
  clv_net_h h = {0, 0, clv_net_peers[clv_net_next], clv_net_peer_len[clv_net_next], 0, 1, 0, 0, clv_net_next, 0};
  uint64_t id = clv_net_new_locked(h);
  if (id) clv_net_next++;
  return id;
}

static int clv_net_op(uint8_t *net) {
  clv_io_st(net + 8, clv_io_ld(net + 8) + 1);
  return clv_net_init();
}

static uint64_t clv_net_now_ms(void) {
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

static int clv_net_wait_dial(int fd, uint64_t deadline) {
  struct pollfd pf = {fd, POLLOUT, 0};
  for (;;) {
    int remaining = -1;
    if (deadline != UINT64_MAX) {
      uint64_t now = clv_net_now_ms();
      if (now == UINT64_MAX) return -1;
      remaining = now < deadline ? (int)(deadline - now) : 0;
    }
    int r = poll(&pf, 1, remaining);
    if (r == 1) {
      int err = 0;
      socklen_t el = sizeof err;
      return getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &el) == 0 && err == 0 ? 0 : -1;
    }
    if (r == 0 || errno != EINTR || remaining == 0) return -1;
  }
}

static int clv_net_dial_sa(int family, const struct sockaddr *sa, socklen_t sl, uint64_t deadline) {
  int fd = clv_socket_cloexec(family, SOCK_STREAM, 0);
  if (fd < 0) return -1;
  int r = -1;
  if (deadline == UINT64_MAX) {
    r = connect(fd, sa, sl);
    if (r != 0 && errno == EINTR) r = clv_net_wait_dial(fd, UINT64_MAX);
  } else {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags >= 0 && fcntl(fd, F_SETFL, flags | O_NONBLOCK) == 0) {
      r = connect(fd, sa, sl);
      if (r != 0 && (errno == EINPROGRESS || errno == EINTR)) r = clv_net_wait_dial(fd, deadline);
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

/* getaddrinfo(3) is synchronous (skipped for numeric IPv4/IPv6 via inet_pton). */
static uint64_t clv_net_dial(const uint8_t *host, uint64_t n, uint64_t port, uint64_t ms) {
  char name[256];
  if (n == 0 || !host || n >= sizeof name || port > 65535 || memchr(host, 0, (size_t)n)) return 0;
  memcpy(name, host, (size_t)n);
  name[n] = 0;
  uint64_t deadline = UINT64_MAX;
  if (ms != UINT64_MAX) {
    uint64_t now = clv_net_now_ms();
    if (now == UINT64_MAX) return 0;
    deadline = now + (ms > 1000000000 ? 1000000000 : ms);
  }
  struct sockaddr_storage ss;
  socklen_t sl = 0;
  int fd = -1;
  if (clv_net_parse_ip(name, port, &ss, &sl)) {
    fd = clv_net_dial_sa(ss.ss_family, (const struct sockaddr *)&ss, sl, deadline);
  } else {
    char ps[16];
    snprintf(ps, sizeof ps, "%llu", (unsigned long long)port);
    struct addrinfo hints = {0}, *res = 0;
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    if (getaddrinfo(name, ps, &hints, &res) != 0) return 0;
    uint64_t left = 0;
    if (ms != UINT64_MAX) {
      for (const struct addrinfo *addr = res; addr; addr = addr->ai_next) left++;
    }
    for (const struct addrinfo *addr = res; addr; addr = addr->ai_next) {
      uint64_t attempt_deadline = UINT64_MAX;
      if (ms != UINT64_MAX) {
        uint64_t now = clv_net_now_ms();
        if (now == UINT64_MAX || (ms != 0 && now >= deadline)) break;
        uint64_t remaining = now < deadline ? deadline - now : 0;
        /* Reserve a share of the remaining budget for each subsequent address. */
        attempt_deadline = now + remaining / left + (remaining % left != 0);
        left--;
      }
      fd = clv_net_dial_sa(addr->ai_family, addr->ai_addr, addr->ai_addrlen, attempt_deadline);
      if (fd >= 0) break;
    }
    freeaddrinfo(res);
  }
  if (fd < 0) return 0;
  if (!clv_net_track_fd(fd, 1)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_net_connect_start(uint8_t *net, uint8_t *host, uint64_t n, uint64_t port) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_peer_locked();
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  char name[256];
  if (n == 0 || !host || n >= sizeof name || port > 65535 || memchr(host, 0, (size_t)n)) return 0;
  memcpy(name, host, (size_t)n);
  name[n] = 0;
  struct sockaddr_storage ss;
  socklen_t sl = 0;
  if (!clv_net_parse_ip(name, port, &ss, &sl)) {
    char ps[16];
    snprintf(ps, sizeof ps, "%llu", (unsigned long long)port);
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
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  int r = connect(fd, (const struct sockaddr *)&ss, sl);
  uint8_t state = 1u | CLV_FD_NONBLOCK;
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

uint64_t clever_net_connect_check(uint8_t *net, uint64_t c) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    uint64_t r = h && !h->listener ? 0 : CLV_FAIL;
    pthread_mutex_unlock(&clv_net_mu);
    return r;
  }
  uint8_t st = clv_net_fd_state(c);
  if ((st & CLV_FD_KIND_MASK) != 1) return CLV_FAIL;
  if (!(st & CLV_FD_CONNECTING)) return 0;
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
  clv_net_fd_clear_flag(c, CLV_FD_CONNECTING);
  return 0;
}

uint64_t clever_net_connect(uint8_t *net, uint8_t *host, uint64_t n, uint64_t port) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_peer_locked();
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  return clv_net_dial(host, n, port, UINT64_MAX);
}

uint64_t clever_net_connect_timeout(uint8_t *net, uint8_t *host, uint64_t n, uint64_t port, uint64_t ms) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_peer_locked();
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  return clv_net_dial(host, n, port, ms);
}

uint64_t clever_net_listen(uint8_t *net, uint64_t port) {
  if (clv_net_op(net) == 1) {
    clv_net_h h = {1, port ? port : 40000, 0, 0, 0, 1, 0, 0, 0, 0};
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_new_locked(h);
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  if (port > 65535) return 0;
  int fd = clv_socket_cloexec(AF_INET, SOCK_STREAM, 0);
  if (fd < 0) return 0;
  int one = 1;
  setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  struct sockaddr_in a = {0};
  a.sin_family = AF_INET;
  a.sin_port = htons((uint16_t)port);
  a.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (bind(fd, (struct sockaddr *)&a, sizeof a) != 0 || listen(fd, 4096) != 0) {
    close(fd);
    return 0;
  }
  if (!clv_net_track_fd(fd, 2)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

static uint64_t clv_net_listen_impl(uint8_t *net, uint8_t *addr, uint64_t n, uint64_t port, int reuseport) {
  if (clv_net_op(net) == 1) {
    clv_net_h h = {1, port ? port : 40000, 0, 0, 0, 1, 0, 0, 0, 0};
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_new_locked(h);
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  char text[64];
  if (n == 0 || !addr || n >= sizeof text || port > 65535 || memchr(addr, 0, (size_t)n)) return 0;
  memcpy(text, addr, (size_t)n);
  text[n] = 0;
  struct sockaddr_storage ss;
  socklen_t sl = 0;
  if (!clv_net_parse_ip(text, port, &ss, &sl)) return 0;
  int fd = clv_socket_cloexec(ss.ss_family, SOCK_STREAM, 0);
  if (fd < 0) return 0;
  int one = 1;
  setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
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
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
  if (bind(fd, (struct sockaddr *)&ss, sl) != 0 || listen(fd, 4096) != 0) {
    close(fd);
    return 0;
  }
  if (!clv_net_track_fd(fd, 2)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_net_listen_on(uint8_t *net, uint8_t *addr, uint64_t n, uint64_t port) {
  return clv_net_listen_impl(net, addr, n, port, 0);
}

uint64_t clever_net_listen_reuseport(uint8_t *net, uint8_t *addr, uint64_t n, uint64_t port) {
  return clv_net_listen_impl(net, addr, n, port, 1);
}

uint64_t clever_net_port(uint8_t *net, uint64_t l) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(l);
    uint64_t p = h && (h->listener == 1 || h->listener == 3) ? h->port : 0;
    pthread_mutex_unlock(&clv_net_mu);
    return p;
  }
  int kind = clv_net_fd_kind(l);
  if (kind != 1 && kind != 2 && kind != 4) return 0;
  struct sockaddr_storage a;
  socklen_t len = sizeof a;
  if (getsockname((int)(l - 1), (struct sockaddr *)&a, &len) != 0) return 0;
  if (a.ss_family == AF_INET) return ntohs(((struct sockaddr_in *)&a)->sin_port);
  if (a.ss_family == AF_INET6) return ntohs(((struct sockaddr_in6 *)&a)->sin6_port);
  return 0;
}

static uint64_t clv_net_accept_impl(uint8_t *net, uint64_t l, int report_again) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(l);
    uint64_t id = h && h->listener == 1 ? clv_net_peer_locked() : 0;
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  uint8_t lst = clv_net_fd_state(l);
  if ((lst & CLV_FD_KIND_MASK) != 2) return 0;
  int want_nb = (lst & CLV_FD_NONBLOCK) != 0;
  int fd;
  do {
#if defined(__linux__) && defined(SOCK_CLOEXEC)
    fd = accept4((int)(l - 1), 0, 0, SOCK_CLOEXEC | (want_nb ? SOCK_NONBLOCK : 0));
#else
    fd = accept((int)(l - 1), 0, 0);
#endif
  } while (fd < 0 && errno == EINTR);
  if (fd < 0) {
    if (report_again && (errno == EAGAIN || errno == EWOULDBLOCK)) return CLV_AGAIN;
    return 0;
  }
#if !(defined(__linux__) && defined(SOCK_CLOEXEC))
  if (fcntl(fd, F_SETFD, FD_CLOEXEC) != 0) {
    close(fd);
    return 0;
  }
#endif
  /* On macOS/BSD, accepted sockets inherit O_NONBLOCK and TCP_NODELAY from a listener
   * that already has them set; on Linux accept4(..., SOCK_NONBLOCK) set O_NONBLOCK. */
#ifndef __APPLE__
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
  uint8_t state = 1u | (want_nb ? CLV_FD_NONBLOCK : 0u);
  if (!clv_net_track_fd(fd, state)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_net_accept(uint8_t *net, uint64_t l) {
  return clv_net_accept_impl(net, l, 0);
}

uint64_t clever_net_accept_nb(uint8_t *net, uint64_t l) {
  return clv_net_accept_impl(net, l, 1);
}

uint64_t clever_net_set_nonblock(uint8_t *net, uint64_t h) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *x = clv_net_get_locked(h);
    uint64_t r = (x && x->listener != 2) ? 0 : CLV_FAIL;
    pthread_mutex_unlock(&clv_net_mu);
    return r;
  }
  uint8_t st = clv_net_fd_state(h);
  int k = st & CLV_FD_KIND_MASK;
  if (k != 1 && k != 2 && k != 4) return CLV_FAIL;
  return clv_net_ensure_nonblock(h, st) ? 0 : CLV_FAIL;
}

uint64_t clever_net_recv(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n) {
  if (clv_net_op(net) == 1) {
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
  if (clv_net_fd_kind(c) != 1 || n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  ssize_t r;
  do r = recv((int)(c - 1), buf, (size_t)n, 0);
  while (r < 0 && errno == EINTR);
  if (r < 0) return errno == EAGAIN || errno == EWOULDBLOCK ? CLV_AGAIN : CLV_FAIL;
  return (uint64_t)r;
}

uint64_t clever_net_send(uint8_t *net, uint64_t c, uint8_t *src, uint64_t n) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    if (!h || h->listener || h->shut) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    fflush(stdout);
    fprintf(stderr, "net %llu: ", (unsigned long long)c);
    for (uint64_t i = 0; i < n; i++) {
      uint8_t b = src[i];
      if (b == 10) fputs("\\n", stderr);
      else if (b == 92) fputs("\\\\", stderr);
      else if (b >= 32 && b < 127) fputc(b, stderr);
      else fprintf(stderr, "\\x%02x", b);
    }
    fputc('\n', stderr);
    pthread_mutex_unlock(&clv_net_mu);
    return n;
  }
  if (clv_net_fd_kind(c) != 1 || n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  uint64_t put = 0;
  while (put < n) {
    ssize_t r = send((int)(c - 1), src + put, (size_t)(n - put), 0);
    if (r < 0 && errno == EINTR) continue;
    if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) return put ? put : CLV_AGAIN;
    if (r <= 0) return put ? put : CLV_FAIL;
    put += (uint64_t)r;
  }
  return put;
}

static void clv_net_oracle_log_bytes(const uint8_t *src, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) {
    uint8_t b = src[i];
    if (b == 10) fputs("\\n", stderr);
    else if (b == 92) fputs("\\\\", stderr);
    else if (b >= 32 && b < 127) fputc(b, stderr);
    else fprintf(stderr, "\\x%02x", b);
  }
}

uint64_t clever_net_send2(uint8_t *net, uint64_t c, uint8_t *a, uint64_t an, uint8_t *b, uint64_t bn) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    if (!h || h->listener || h->shut) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    fflush(stdout);
    fprintf(stderr, "net %llu: ", (unsigned long long)c);
    clv_net_oracle_log_bytes(a, an);
    clv_net_oracle_log_bytes(b, bn);
    fputc('\n', stderr);
    pthread_mutex_unlock(&clv_net_mu);
    return an + bn;
  }
  uint8_t st = clv_net_fd_state(c);
  if ((st & CLV_FD_KIND_MASK) != 1 || an > (uint64_t)SIZE_MAX || bn > (uint64_t)SIZE_MAX) return CLV_FAIL;
  if (an == 0 && bn == 0) return 0;
  uint64_t total = an + bn;
  if (total < an) return CLV_FAIL;
  int fd = (int)(c - 1);
  int nb = (st & CLV_FD_NONBLOCK) != 0;
  uint64_t put = 0;
  while (put < total) {
    struct iovec iov[2];
    int niov = 0;
    if (put < an) {
      iov[niov].iov_base = a + put;
      iov[niov].iov_len = (size_t)(an - put);
      niov++;
      if (bn > 0) {
        iov[niov].iov_base = b;
        iov[niov].iov_len = (size_t)bn;
        niov++;
      }
    } else {
      uint64_t boff = put - an;
      iov[niov].iov_base = b + boff;
      iov[niov].iov_len = (size_t)(bn - boff);
      niov++;
    }
    ssize_t r;
    do r = writev(fd, iov, niov);
    while (r < 0 && errno == EINTR);
    if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) return put ? put : CLV_AGAIN;
    if (r <= 0) return put ? put : CLV_FAIL;
    put += (uint64_t)r;
    if (nb) break; /* 1 syscall on non-blocking sockets */
  }
  return put;
}

uint64_t clever_net_send_file(uint8_t *net, uint64_t c, uint64_t fh, uint64_t off, uint64_t len) {
  int fm = clv_fs_mode(fh);
  if (clv_net_op(net) == 1) {
    if (fm != 0 && fm != 3) return CLV_FAIL;
    if (off > (uint64_t)INT64_MAX) return CLV_FAIL;
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    if (!h || h->listener || h->shut) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    uint8_t tmp[4096];
    uint64_t sent = 0;
    fflush(stdout);
    fprintf(stderr, "net %llu: ", (unsigned long long)c);
    while (sent < len) {
      size_t want = (len - sent > sizeof tmp) ? sizeof tmp : (size_t)(len - sent);
      ssize_t r;
      do r = pread((int)(fh - 1), tmp, want, (off_t)(off + sent));
      while (r < 0 && errno == EINTR);
      if (r <= 0) break;
      clv_net_oracle_log_bytes(tmp, (uint64_t)r);
      sent += (uint64_t)r;
    }
    fputc('\n', stderr);
    pthread_mutex_unlock(&clv_net_mu);
    return sent;
  }
  if ((clv_net_fd_state(c) & CLV_FD_KIND_MASK) != 1) return CLV_FAIL;
  if (fm != 0 && fm != 3) return CLV_FAIL;
  if (off > (uint64_t)INT64_MAX) return CLV_FAIL;
  if (len == 0) return 0;
  int ffd = (int)(fh - 1);
  int sfd = (int)(c - 1);
#ifdef __APPLE__
  off_t slen = (len > (uint64_t)INT64_MAX) ? (off_t)INT64_MAX : (off_t)len;
  int r;
  do r = sendfile(ffd, sfd, (off_t)off, &slen, NULL, 0);
  while (r < 0 && errno == EINTR);
  if (slen > 0) return (uint64_t)slen;
  if (r == 0) return 0;
  return (errno == EAGAIN || errno == EWOULDBLOCK) ? CLV_AGAIN : CLV_FAIL;
#elif defined(__linux__)
  off_t o = (off_t)off;
  size_t count = (len > (uint64_t)0x7ffff000u) ? 0x7ffff000u : (size_t)len;
  ssize_t r;
  do r = sendfile(sfd, ffd, &o, count);
  while (r < 0 && errno == EINTR);
  if (r < 0) return (errno == EAGAIN || errno == EWOULDBLOCK) ? CLV_AGAIN : CLV_FAIL;
  return (uint64_t)r;
#else
  uint8_t tmp[16384];
  size_t want = len > sizeof tmp ? sizeof tmp : (size_t)len;
  ssize_t rr;
  do rr = pread(ffd, tmp, want, (off_t)off);
  while (rr < 0 && errno == EINTR);
  if (rr <= 0) return rr == 0 ? 0 : CLV_FAIL;
  ssize_t sr;
  do sr = send(sfd, tmp, (size_t)rr, 0);
  while (sr < 0 && errno == EINTR);
  if (sr < 0) return (errno == EAGAIN || errno == EWOULDBLOCK) ? CLV_AGAIN : CLV_FAIL;
  return (uint64_t)sr;
#endif
}

uint64_t clever_net_recv_timeout(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n, uint64_t ms) {
  int mode = clv_net_init();
  if (mode != 1 && ms != UINT64_MAX) {
    if (clv_net_fd_kind(c) != 1) {
      clv_net_op(net);
      return CLV_FAIL;
    }
    uint64_t start = clv_net_now_ms();
    if (start == UINT64_MAX) {
      clv_net_op(net);
      return CLV_FAIL;
    }
    uint64_t cap_ms = ms > 1000000000 ? 1000000000 : ms;
    uint64_t deadline = start + cap_ms;
    struct pollfd pf = {(int)(c - 1), POLLIN, 0};
    for (;;) {
      uint64_t now = clv_net_now_ms();
      if (now == UINT64_MAX) {
        clv_net_op(net);
        return CLV_FAIL;
      }
      int rem = now < deadline ? (int)(deadline - now) : 0;
      int r = poll(&pf, 1, rem);
      if (r > 0) break;
      if (r == 0) {
        clv_net_op(net);
        return CLV_AGAIN;
      }
      if (errno != EINTR) {
        clv_net_op(net);
        return CLV_FAIL;
      }
      if (rem == 0) {
        clv_net_op(net);
        return CLV_AGAIN;
      }
    }
  }
  return clever_net_recv(net, c, buf, n);
}

uint64_t clever_net_shutdown(uint8_t *net, uint64_t c) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    if (!h || h->listener) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    h->shut = 1;
    pthread_mutex_unlock(&clv_net_mu);
    return 0;
  }
  if (clv_net_fd_kind(c) != 1) return CLV_FAIL;
  return shutdown((int)(c - 1), SHUT_WR) == 0 ? 0 : CLV_FAIL;
}

uint64_t clever_net_set_nodelay(uint8_t *net, uint64_t c, uint64_t on) {
  if (clv_net_op(net) == 1) {
    if (on > 1) return CLV_FAIL;
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    uint64_t r = h && !h->listener ? 0 : CLV_FAIL;
    pthread_mutex_unlock(&clv_net_mu);
    return r;
  }
  if (on > 1 || clv_net_fd_kind(c) != 1) return CLV_FAIL;
  int v = (int)on;
  return setsockopt((int)(c - 1), IPPROTO_TCP, TCP_NODELAY, &v, sizeof v) == 0 ? 0 : CLV_FAIL;
}

uint64_t clever_net_peer_addr(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n) {
  char text[80];
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(c);
    if (!h || h->listener) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    snprintf(text, sizeof text, "127.0.0.1:%llu", (unsigned long long)(50000 + h->idx));
    pthread_mutex_unlock(&clv_net_mu);
  } else {
    if (clv_net_fd_kind(c) != 1) return CLV_FAIL;
    struct sockaddr_storage a;
    socklen_t len = sizeof a;
    char host[INET6_ADDRSTRLEN];
    if (getpeername((int)(c - 1), (struct sockaddr *)&a, &len) != 0) return CLV_FAIL;
    if (a.ss_family == AF_INET6) {
      struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)&a;
      if (!inet_ntop(AF_INET6, &a6->sin6_addr, host, sizeof host)) return CLV_FAIL;
      snprintf(text, sizeof text, "[%s]:%u", host, ntohs(a6->sin6_port));
    } else if (a.ss_family == AF_INET) {
      struct sockaddr_in *a4 = (struct sockaddr_in *)&a;
      if (!inet_ntop(AF_INET, &a4->sin_addr, host, sizeof host)) return CLV_FAIL;
      snprintf(text, sizeof text, "%s:%u", host, ntohs(a4->sin_port));
    } else if (a.ss_family == AF_UNIX) {
      snprintf(text, sizeof text, "unix");
    } else {
      return CLV_FAIL;
    }
  }
  uint64_t L = strlen(text);
  size_t cp = (size_t)(L < n ? L : n);
  if (cp) memcpy(buf, text, cp);
  return L;
}

uint64_t clever_net_close(uint8_t *net, uint64_t h) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *x = clv_net_get_locked(h);
    if (!x) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    x->open = 0;
    pthread_mutex_unlock(&clv_net_mu);
    return 0;
  }
  if (!clv_fdtbl_clear(clv_net_chunks, h)) return CLV_FAIL;
#if defined(CLV_TASKS_RUNTIME) && !defined(CLEVER_SIM) && !defined(CLEVER_RT_SEQUENTIAL)
  clv_tasks_fd_closed((int)(h - 1));
#endif
  return close((int)(h - 1)) == 0 ? 0 : CLV_FAIL;
}

/* ---- readiness ---------------------------------------------------------------------- */

uint64_t clever_net_poller(uint8_t *net) {
  if (clv_net_op(net) == 1) {
    clv_net_h h = {2, 0, 0, 0, 0, 1, 0, 0, 0, 0};
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_new_locked(h);
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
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

uint64_t clever_net_watch(uint8_t *net, uint64_t p, uint64_t h, uint64_t interest) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *x = clv_net_get_locked(p), *y = clv_net_get_locked(h);
    if (!x || x->listener != 2 || !y || y->listener == 2 || interest > 7) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    uint64_t rw = interest & 3u;
    y->watch = rw ? p : 0;
    y->interest = rw;
    pthread_mutex_unlock(&clv_net_mu);
    return 0;
  }
  uint8_t hst = clv_net_fd_state(h);
  int hk = hst & CLV_FD_KIND_MASK;
  if (clv_net_fd_kind(p) != 3 || (hk != 1 && hk != 2 && hk != 4) || interest > 7) return CLV_FAIL;
  if (!clv_net_ensure_nonblock(h, hst)) return CLV_FAIL;
  int fd = (int)(h - 1);
  uint64_t rw = interest & 3u;
  int edge = (interest & 4u) != 0;
#ifdef __linux__
  if (rw == 0) {
    if (epoll_ctl((int)(p - 1), EPOLL_CTL_DEL, fd, 0) != 0 && errno != ENOENT) return CLV_FAIL;
    return 0;
  }
  struct epoll_event ev = {0};
  ev.events = (rw & 1 ? EPOLLIN | EPOLLRDHUP : 0) | (rw & 2 ? EPOLLOUT : 0) | (edge ? EPOLLET : 0);
  ev.data.u64 = h;
  if (epoll_ctl((int)(p - 1), EPOLL_CTL_MOD, fd, &ev) != 0) {
    if (errno != ENOENT || epoll_ctl((int)(p - 1), EPOLL_CTL_ADD, fd, &ev) != 0) return CLV_FAIL;
  }
#else
  unsigned short efl = edge ? EV_CLEAR : 0;
  struct kevent ch[2];
  EV_SET(&ch[0], fd, EVFILT_READ, EV_ADD | efl | (rw & 1 ? EV_ENABLE : EV_DISABLE), 0, 0, (void *)(uintptr_t)h);
  EV_SET(&ch[1], fd, EVFILT_WRITE, EV_ADD | efl | (rw & 2 ? EV_ENABLE : EV_DISABLE), 0, 0, (void *)(uintptr_t)h);
  if (kevent((int)(p - 1), ch, 2, 0, 0, 0) != 0) return CLV_FAIL;
#endif
  return 0;
}

/* Batched watch: `changes` holds 16-byte (handle, interest) pairs; returns count applied or CLV_FAIL. */
uint64_t clever_net_watch_batch(uint8_t *net, uint64_t p, uint8_t *changes, uint64_t n) {
  uint64_t cnt = n / 16;
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *x = clv_net_get_locked(p);
    if (!x || x->listener != 2) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    uint64_t applied = 0;
    for (uint64_t i = 0; i < cnt; i++) {
      uint64_t h = clv_io_ld(changes + 16 * i);
      uint64_t interest = clv_io_ld(changes + 16 * i + 8);
      clv_net_h *y = clv_net_get_locked(h);
      if (!y || y->listener == 2 || interest > 7) continue;
      uint64_t rw = interest & 3u;
      y->watch = rw ? p : 0;
      y->interest = rw;
      applied++;
    }
    pthread_mutex_unlock(&clv_net_mu);
    return applied;
  }
  if (clv_net_fd_kind(p) != 3) return CLV_FAIL;
  if (cnt == 0) return 0;
#ifdef __linux__
  uint64_t applied = 0;
  for (uint64_t i = 0; i < cnt; i++) {
    uint64_t h = clv_io_ld(changes + 16 * i);
    uint64_t interest = clv_io_ld(changes + 16 * i + 8);
    uint8_t hst = clv_net_fd_state(h);
    int hk = hst & CLV_FD_KIND_MASK;
    if ((hk != 1 && hk != 2 && hk != 4) || interest > 7) continue;
    if (!clv_net_ensure_nonblock(h, hst)) continue;
    int fd = (int)(h - 1);
    uint64_t rw = interest & 3u;
    int edge = (interest & 4u) != 0;
    if (rw == 0) {
      if (epoll_ctl((int)(p - 1), EPOLL_CTL_DEL, fd, 0) == 0 || errno == ENOENT) applied++;
      continue;
    }
    struct epoll_event ev = {0};
    ev.events = (rw & 1 ? EPOLLIN | EPOLLRDHUP : 0) | (rw & 2 ? EPOLLOUT : 0) | (edge ? EPOLLET : 0);
    ev.data.u64 = h;
    if (epoll_ctl((int)(p - 1), EPOLL_CTL_MOD, fd, &ev) == 0 ||
        (errno == ENOENT && epoll_ctl((int)(p - 1), EPOLL_CTL_ADD, fd, &ev) == 0))
      applied++;
  }
  return applied;
#else
  struct kevent ch[256];
  int nch = 0;
  uint64_t applied = 0;
  for (uint64_t i = 0; i < cnt; i++) {
    uint64_t h = clv_io_ld(changes + 16 * i);
    uint64_t interest = clv_io_ld(changes + 16 * i + 8);
    uint8_t hst = clv_net_fd_state(h);
    int hk = hst & CLV_FD_KIND_MASK;
    if ((hk != 1 && hk != 2 && hk != 4) || interest > 7) continue;
    if (!clv_net_ensure_nonblock(h, hst)) continue;
    int fd = (int)(h - 1);
    uint64_t rw = interest & 3u;
    unsigned short efl = (interest & 4u) ? EV_CLEAR : 0;
    EV_SET(&ch[nch++], fd, EVFILT_READ, EV_ADD | efl | (rw & 1 ? EV_ENABLE : EV_DISABLE), 0, 0, (void *)(uintptr_t)h);
    EV_SET(&ch[nch++], fd, EVFILT_WRITE, EV_ADD | efl | (rw & 2 ? EV_ENABLE : EV_DISABLE), 0, 0, (void *)(uintptr_t)h);
    applied++;
    if (nch >= 256) {
      if (kevent((int)(p - 1), ch, nch, 0, 0, 0) != 0) return CLV_FAIL;
      nch = 0;
    }
  }
  if (nch > 0 && kevent((int)(p - 1), ch, nch, 0, 0, 0) != 0) return CLV_FAIL;
  return applied;
#endif
}

uint64_t clever_net_trap_signals(uint8_t *net) {
  if (clv_net_op(net) == 1) return 0;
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
  if (clv_net_op(net) == 1) return 0;
  return atomic_load_explicit(&clv_net_sig_stopped, memory_order_relaxed) ? 1 : 0;
}

uint64_t clever_net_wait(uint8_t *net, uint64_t p, uint8_t *evs, uint64_t n, uint64_t ms) {
  uint64_t max = n / 16;
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *x = clv_net_get_locked(p);
    if (!x || x->listener != 2) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    if (max == 0) {
      pthread_mutex_unlock(&clv_net_mu);
      return 0;
    }
    uint64_t k = 0;
    for (size_t i = 0; i < clv_net_nhs && k < max; i++) {
      clv_net_h *y = &clv_net_hs[i];
      if (!y->open || y->watch != p || !y->interest) continue;
      uint64_t fl = 0;
      if (y->listener == 1) fl = (y->interest & 1) && clv_net_next < clv_net_npeers ? 1 : 0;
      else if (y->listener == 3) fl = ((y->interest & 1) && clv_net_next < clv_net_npeers ? 1 : 0) | (y->interest & 2);
      else fl = (y->interest & 1) | (y->interest & 2);
      if (!fl) continue;
      clv_io_st(evs + 16 * k, (uint64_t)i + 1);
      clv_io_st(evs + 16 * k + 8, fl);
      k++;
    }
    pthread_mutex_unlock(&clv_net_mu);
    return k ? k : CLV_FAIL;
  }
  if (clv_net_fd_kind(p) != 3) return CLV_FAIL;
  if (max == 0) return 0;
  if (max > 1024) max = 1024;
  uint64_t deadline = UINT64_MAX;
  if (ms != UINT64_MAX) {
    uint64_t start = clv_net_now_ms();
    if (start == UINT64_MAX) return CLV_FAIL;
    deadline = start + (ms > 1000000000 ? 1000000000 : ms);
  }
#ifdef __linux__
  struct epoll_event ev[1024];
  int r;
  for (;;) {
    int timeout = -1;
    if (deadline != UINT64_MAX) {
      uint64_t now = clv_net_now_ms();
      if (now == UINT64_MAX) return CLV_FAIL;
      timeout = now < deadline ? (int)(deadline - now) : 0;
    }
    r = epoll_wait((int)(p - 1), ev, (int)max, timeout);
    if (r >= 0) break;
    if (errno != EINTR) return CLV_FAIL;
    if (timeout == 0 || atomic_load_explicit(&clv_net_sig_stopped, memory_order_relaxed)) { r = 0; break; }
  }
  for (int i = 0; i < r; i++) {
    uint64_t fl = (ev[i].events & EPOLLIN ? 1 : 0) | (ev[i].events & EPOLLOUT ? 2 : 0) |
      (ev[i].events & (EPOLLHUP | EPOLLRDHUP) ? 4 : 0) | (ev[i].events & EPOLLERR ? 8 : 0);
    clv_io_st(evs + 16 * i, ev[i].data.u64);
    clv_io_st(evs + 16 * i + 8, fl);
  }
#else
  struct kevent ev[1024];
  int r;
  for (;;) {
    struct timespec ts, *tp = 0;
    uint64_t rem = 1;
    if (deadline != UINT64_MAX) {
      uint64_t now = clv_net_now_ms();
      if (now == UINT64_MAX) return CLV_FAIL;
      rem = now < deadline ? deadline - now : 0;
      ts.tv_sec = (time_t)(rem / 1000);
      ts.tv_nsec = (long)(rem % 1000) * 1000000;
      tp = &ts;
    }
    r = kevent((int)(p - 1), 0, 0, ev, (int)max, tp);
    if (r >= 0) break;
    if (errno != EINTR) return CLV_FAIL;
    if (rem == 0 || atomic_load_explicit(&clv_net_sig_stopped, memory_order_relaxed)) { r = 0; break; }
  }
  for (int i = 0; i < r; i++) {
    uint64_t fl = (ev[i].filter == EVFILT_READ ? 1 : 0) | (ev[i].filter == EVFILT_WRITE ? 2 : 0) |
      (ev[i].flags & EV_EOF ? 4 : 0) | (ev[i].flags & EV_ERROR ? 8 : 0);
    clv_io_st(evs + 16 * i, (uint64_t)(uintptr_t)ev[i].udata);
    clv_io_st(evs + 16 * i + 8, fl);
  }
#endif
  return (uint64_t)r;
}

uint64_t clever_net_pair(uint8_t *net) {
  if (clv_net_op(net) == 1) return 0;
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

uint64_t clever_net_udp_bind(uint8_t *net, uint8_t *addr, uint64_t n, uint64_t port) {
  if (clv_net_op(net) == 1) {
    if (port > 65535) return 0;
    clv_net_h h = {3, port ? port : 40000, 0, 0, 0, 1, 0, 0, 0, 0};
    pthread_mutex_lock(&clv_net_mu);
    uint64_t id = clv_net_new_locked(h);
    pthread_mutex_unlock(&clv_net_mu);
    return id;
  }
  char text[64];
  if (n == 0 || !addr || n >= sizeof text || port > 65535 || memchr(addr, 0, (size_t)n)) return 0;
  memcpy(text, addr, (size_t)n);
  text[n] = 0;
  struct sockaddr_storage ss = {0};
  socklen_t sl;
  struct sockaddr_in *a4 = (struct sockaddr_in *)&ss;
  struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)&ss;
  if (inet_pton(AF_INET, text, &a4->sin_addr) == 1) {
    a4->sin_family = AF_INET;
    a4->sin_port = htons((uint16_t)port);
    sl = sizeof *a4;
  } else if (inet_pton(AF_INET6, text, &a6->sin6_addr) == 1) {
    a6->sin6_family = AF_INET6;
    a6->sin6_port = htons((uint16_t)port);
    sl = sizeof *a6;
  } else return 0;
  int fd = clv_socket_cloexec(ss.ss_family, SOCK_DGRAM, 0);
  if (fd < 0) return 0;
  int one = 1;
  setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  if (ss.ss_family == AF_INET6) setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof one);
  if (bind(fd, (struct sockaddr *)&ss, sl) != 0) {
    close(fd);
    return 0;
  }
  if (!clv_net_track_fd(fd, 4)) {
    close(fd);
    return 0;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_net_udp_port(uint8_t *net, uint64_t s) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(s);
    uint64_t p = h && h->listener == 3 ? h->port : 0;
    pthread_mutex_unlock(&clv_net_mu);
    return p;
  }
  if (clv_net_fd_kind(s) != 4) return 0;
  struct sockaddr_storage a;
  socklen_t len = sizeof a;
  if (getsockname((int)(s - 1), (struct sockaddr *)&a, &len) != 0) return 0;
  if (a.ss_family == AF_INET) return ntohs(((struct sockaddr_in *)&a)->sin_port);
  if (a.ss_family == AF_INET6) return ntohs(((struct sockaddr_in6 *)&a)->sin6_port);
  return 0;
}

uint64_t clever_net_udp_send_to(uint8_t *net, uint64_t s, uint8_t *host, uint64_t hn,
    uint64_t port, uint8_t *src, uint64_t sn) {
  if (clv_net_op(net) == 1) {
    if (hn == 0 || !host || hn >= 256 || port > 65535 || memchr(host, 0, (size_t)hn)) return CLV_FAIL;
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(s);
    if (!h || h->listener != 3) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    fflush(stdout);
    fprintf(stderr, "udp %llu -> %.*s:%llu: ", (unsigned long long)s, (int)hn, (const char *)host,
        (unsigned long long)port);
    for (uint64_t i = 0; i < sn; i++) {
      uint8_t b = src[i];
      if (b == 10) fputs("\\n", stderr);
      else if (b == 92) fputs("\\\\", stderr);
      else if (b >= 32 && b < 127) fputc(b, stderr);
      else fprintf(stderr, "\\x%02x", b);
    }
    fputc('\n', stderr);
    pthread_mutex_unlock(&clv_net_mu);
    return sn;
  }
  char name[256];
  if (clv_net_fd_kind(s) != 4 || hn == 0 || !host || hn >= sizeof name || port > 65535 ||
      memchr(host, 0, (size_t)hn) || sn > (uint64_t)SIZE_MAX || (sn > 0 && !src)) return CLV_FAIL;
  memcpy(name, host, (size_t)hn);
  name[hn] = 0;
  struct sockaddr_storage ss = {0};
  socklen_t sl = 0;
  struct sockaddr_in *a4 = (struct sockaddr_in *)&ss;
  struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)&ss;
  const void *payload = sn ? (const void *)src : (const void *)"";
  if (inet_pton(AF_INET, name, &a4->sin_addr) == 1) {
    a4->sin_family = AF_INET;
    a4->sin_port = htons((uint16_t)port);
    sl = sizeof *a4;
  } else if (inet_pton(AF_INET6, name, &a6->sin6_addr) == 1) {
    a6->sin6_family = AF_INET6;
    a6->sin6_port = htons((uint16_t)port);
    sl = sizeof *a6;
  } else {
    struct sockaddr_storage local = {0};
    socklen_t ll = sizeof local;
    int fam = AF_UNSPEC;
    if (getsockname((int)(s - 1), (struct sockaddr *)&local, &ll) == 0) fam = local.ss_family;
    char ps[16];
    snprintf(ps, sizeof ps, "%llu", (unsigned long long)port);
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
  ssize_t r;
  do r = sendto((int)(s - 1), payload, (size_t)sn, 0, (struct sockaddr *)&ss, sl);
  while (r < 0 && errno == EINTR);
  if (r < 0) return errno == EAGAIN || errno == EWOULDBLOCK ? CLV_AGAIN : CLV_FAIL;
  return (uint64_t)r;
}

uint64_t clever_net_udp_recv_from(uint8_t *net, uint64_t s, uint8_t *buf, uint64_t bn,
    uint8_t *peer, uint64_t pn) {
  if (clv_net_op(net) == 1) {
    if (bn > (uint64_t)SIZE_MAX || pn > (uint64_t)SIZE_MAX) return CLV_FAIL;
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *h = clv_net_get_locked(s);
    if (!h || h->listener != 3) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    if (clv_net_next >= clv_net_npeers) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_AGAIN;
    }
    size_t idx = clv_net_next++;
    size_t cp = clv_net_peer_len[idx] < bn ? clv_net_peer_len[idx] : (size_t)bn;
    if (cp && buf) memcpy(buf, clv_net_peers[idx], cp);
    char text[80];
    snprintf(text, sizeof text, "127.0.0.1:%llu", (unsigned long long)(50000 + idx));
    if (pn && peer) {
      memset(peer, 0, (size_t)pn);
      size_t L = strlen(text);
      size_t pc = L < pn ? L : (size_t)pn;
      if (pc) memcpy(peer, text, pc);
    }
    pthread_mutex_unlock(&clv_net_mu);
    return (uint64_t)cp;
  }
  if (clv_net_fd_kind(s) != 4 || bn > (uint64_t)SIZE_MAX || pn > (uint64_t)SIZE_MAX ||
      (bn > 0 && !buf) || (pn > 0 && !peer)) return CLV_FAIL;
  uint8_t dummy = 0;
  struct sockaddr_storage from = {0};
  socklen_t flen = sizeof from;
  ssize_t r;
  do r = recvfrom((int)(s - 1), bn ? (void *)buf : (void *)&dummy, (size_t)bn, 0,
      (struct sockaddr *)&from, &flen);
  while (r < 0 && errno == EINTR);
  if (r < 0) return errno == EAGAIN || errno == EWOULDBLOCK ? CLV_AGAIN : CLV_FAIL;
  if (pn) {
    memset(peer, 0, (size_t)pn);
    char text[80] = {0};
    char host[INET6_ADDRSTRLEN];
    if (from.ss_family == AF_INET6) {
      struct sockaddr_in6 *a6 = (struct sockaddr_in6 *)&from;
      if (inet_ntop(AF_INET6, &a6->sin6_addr, host, sizeof host))
        snprintf(text, sizeof text, "[%s]:%u", host, ntohs(a6->sin6_port));
    } else if (from.ss_family == AF_INET) {
      struct sockaddr_in *a4 = (struct sockaddr_in *)&from;
      if (inet_ntop(AF_INET, &a4->sin_addr, host, sizeof host))
        snprintf(text, sizeof text, "%s:%u", host, ntohs(a4->sin_port));
    }
    size_t L = strlen(text);
    size_t pc = L < pn ? L : (size_t)pn;
    if (pc) memcpy(peer, text, pc);
  }
  return (uint64_t)r;
}

uint64_t clever_net_udp_close(uint8_t *net, uint64_t s) {
  if (clv_net_op(net) == 1) {
    pthread_mutex_lock(&clv_net_mu);
    clv_net_h *x = clv_net_get_locked(s);
    if (!x || x->listener != 3) {
      pthread_mutex_unlock(&clv_net_mu);
      return CLV_FAIL;
    }
    x->open = 0;
    pthread_mutex_unlock(&clv_net_mu);
    return 0;
  }
  if (s == 0 || s - 1 > (uint64_t)INT_MAX) return CLV_FAIL;
  size_t idx = (size_t)(s - 1);
  size_t c = idx >> CLV_FD_CHUNK_SHIFT;
  if (c >= CLV_FD_MAX_CHUNKS) return CLV_FAIL;
  clv_fd_chunk_t *ch = atomic_load_explicit(&clv_net_chunks[c], memory_order_acquire);
  if (!ch) return CLV_FAIL;
  _Atomic uint8_t *slot = &ch->entries[idx & CLV_FD_CHUNK_MASK];
  uint8_t cur = atomic_load_explicit(slot, memory_order_acquire);
  for (;;) {
    if ((cur & CLV_FD_KIND_MASK) != 4) return CLV_FAIL;
    if (atomic_compare_exchange_weak_explicit(slot, &cur, 0, memory_order_acq_rel, memory_order_acquire))
      break;
  }
#if defined(CLV_TASKS_RUNTIME) && !defined(CLEVER_SIM) && !defined(CLEVER_RT_SEQUENTIAL)
  clv_tasks_fd_closed((int)idx);
#endif
  return close((int)idx) == 0 ? 0 : CLV_FAIL;
}
