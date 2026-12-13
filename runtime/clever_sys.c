/* POSIX descriptor storage, filesystem and mapping ABI. Included once by
 * clever_io.c after the compiler-generated sys unit. The descriptor tables,
 * thread-local pins and mapping lock share a lifetime with the process. */
#ifdef CLV_IO_UNIT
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

/* Borrowed Atomic<U64>: one immortal cell, with the standard Buf header. */
static uint64_t clv_cache_cell[5] = {UINT64_MAX, 1, 1, 0, 1};
static uint64_t *const clv_fs_dcache_gen = clv_cache_cell;
static pthread_key_t clv_fs_dcache_key;
static pthread_once_t clv_fs_dcache_once = PTHREAD_ONCE_INIT;
static int clv_fs_dcache_key_ok = 0;

static void clv_fs_dcache_clear(clv_fs_dir_cache_t *c) {
  if (!c || !c->valid) return;
  free(c->path);
  sysio_dropNames((uint8_t *)c->names, c->count);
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
  (void)sysio_version((const uint8_t *)&clv_fs_dcache_gen, true);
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
static pthread_key_t clv_held_key;
static pthread_once_t clv_held_once = PTHREAD_ONCE_INIT;
static void clv_held_exit(void *p) { (void)p; sysio_releasePins(); }
static void clv_held_init(void) { (void)pthread_key_create(&clv_held_key, clv_held_exit); }
static void clv_fs_hold(uint64_t id, int scan) {
  if (clv_nheld == 0) {
    /* the key's destructor gives the uses back when the thread ends */
    pthread_once(&clv_held_once, clv_held_init);
    (void)pthread_setspecific(clv_held_key, (void *)1);
  }
  if (clv_nheld < CLV_HELD_MAX) clv_held[clv_nheld++] = (clv_held_t){id, scan};
}

static void clv_fs_dir_free(uint64_t id);

static uint64_t sysabi_state(uint8_t *p) {
  return atomic_load_explicit((_Atomic uint64_t *)p, memory_order_acquire);
}
static bool sysabi_cas(uint8_t *p, uint64_t old, uint64_t next) {
  return atomic_compare_exchange_weak_explicit((_Atomic uint64_t *)p, &old, next,
                                               memory_order_acq_rel, memory_order_acquire);
}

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
  if (!sysio_acquire((uint8_t *)&ch->st[i], gen)) return -1;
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
static bool clv_fs_valid_rel(const uint8_t *rel, uint64_t n) {
  return sysio_relative((uint8_t *)rel, n);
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
  long r = syscall(SYS_openat2, base, path, &how, sizeof how);
  /* not this kernel's, or a filter refuses it (seccomp): the walk from now on */
  if (r < 0 && (errno == ENOSYS || errno == E2BIG || errno == EPERM))
    atomic_store_explicit(&clv_fs_beneath_ok, 0, memory_order_relaxed);
  return (int)r;
#endif
}
static int clv_fs_open_beneath(int base, const char *path) {
  if (!clv_fs_beneath_avail()) return -2;
  int fd = (int)sysio_openAt(base, (uint8_t *)path, 0, true);
  if (fd < 0 && errno == EACCES) fd = (int)sysio_openAt(base, (uint8_t *)path, 1, true);
  if (fd >= 0) return fd;
  switch (errno) {
  case ENOENT: case ENOTDIR: case ELOOP: case EACCES: case EMFILE: case ENFILE: case ENOMEM:
    return -1;
  default: /* EPERM (a sandbox or filter), EAGAIN (a rename raced it), ENAMETOOLONG, ... */
    return -2;
  }
}
#endif

static uint64_t sysabi_openAt(uint64_t dir, uint8_t *path, uint64_t flags, bool beneath) {
  int fd;
#ifdef CLV_FS_BENEATH
  if (beneath) fd = clv_fs_beneath_once((int)dir, (char *)path, (int)flags);
  else
#else
  (void)beneath;
#endif
    fd = openat((int)dir, (char *)path, (int)flags, 0666);
  return fd < 0 && errno == EINTR ? CLV_FAIL - 2 : (uint64_t)fd;
}

typedef struct { int fd, own; } clv_walk;
static uint64_t sysabi_step(uint8_t *cursor, uint8_t *p, uint64_t n, bool beneath) {
  clv_walk *w = (clv_walk *)cursor;
  char stack[512], *name = clv_fs_copy_comp(p, n, stack, sizeof stack);
  if (!name) { errno = ENOMEM; return CLV_FAIL; }
  int next = -2;
  if (!beneath) next = clv_fs_openat_dir(w->fd, name);
#ifdef CLV_FS_BENEATH
  else next = clv_fs_open_beneath(w->fd, name);
#endif
  int saved = errno;
  if (name != stack) free(name);
  if (next < 0) { errno = saved; return next == -2 ? CLV_AGAIN : CLV_FAIL; }
  if (w->own) close(w->fd);
  *w = (clv_walk){next, 1};
  return 0;
}

static int clv_fs_resolve_parent_from(int base, int own, const uint8_t *rel, uint64_t n,
                                      char *stack, size_t cap, char **leaf, int *owned) {
  clv_walk w = {base, own};
  *leaf = NULL;
  *owned = 0;
  errno = EINVAL;
  uint64_t k = base < 0 ? CLV_FAIL : sysio_walk((uint8_t *)&w, (uint8_t *)rel, n);
  if (k != CLV_FAIL) *leaf = clv_fs_copy_comp(rel + k, n - k, stack, cap);
  if (!*leaf) {
    int saved = k == CLV_FAIL ? errno : ENOMEM;
    if (w.own && w.fd >= 0) close(w.fd);
    errno = saved;
    return -1;
  }
  *owned = w.own;
  return w.fd;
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
static uint64_t sysabi_held(void) { return clv_nheld; }
static void sysabi_dropPin(void) {
  clv_held_t h = clv_held[--clv_nheld];
  if (h.scan) clv_scan_unuse(h.id); else clv_fs_dir_unuse(h.id);
}
static uint64_t sysabi_mode(uint64_t h) { return (uint64_t)clv_fs_mode(h); }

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

/* All table lookups are borrowed under clv_map_lock. */
static bool sysabi_mapped(uint64_t i, uint64_t dev, uint64_t ino) {
  return clv_maps[i].used && (uint64_t)clv_maps[i].dev == dev && clv_maps[i].ino == ino;
}
static bool sysabi_occupied(uint64_t i) { return clv_maps[i].used; }
static uint8_t *sysabi_chunk(uint64_t i) {
  return (uint8_t *)atomic_load_explicit(&clv_fs_mode_chunks[i], memory_order_acquire);
}
static bool sysabi_writing(uint8_t *p, uint64_t k) {
  return atomic_load_explicit(&((clv_fd_chunk_t *)p)->entries[k], memory_order_acquire) > 1;
}
static bool sysabi_same(uint64_t fd, uint64_t dev, uint64_t ino) {
  struct stat st;
  return !fstat((int)fd, &st) && (uint64_t)st.st_dev == dev && st.st_ino == ino;
}

static void sysabi_writerLock(void) { pthread_rwlock_rdlock(&clv_map_lock); }
static void sysabi_writerUnlock(bool opened) {
  if (opened) atomic_fetch_add_explicit(&clv_fs_writers, 1, memory_order_relaxed);
  pthread_rwlock_unlock(&clv_map_lock);
}

static uint64_t sysabi_open(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t mode) {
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
  int fd = (int)sysio_openAt(pfd, (uint8_t *)leaf, flags, false);
  if (leaf != lstack) free(leaf);
  if (own_pfd) close(pfd);
  if (fd < 0) return 0;
  struct stat st;
  if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) ||
      (mode != 0 && clv_maps_live && sysio_hasMap(clv_maps_cap, st.st_dev, st.st_ino)) ||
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

static uint64_t clv_sys_result(ssize_t r) {
  return r >= 0 ? (uint64_t)r : errno == EINTR ? CLV_FAIL - 2 : CLV_FAIL;
}
static uint64_t sysabi_transfer(uint64_t h, uint8_t *p, uint64_t n, uint64_t off, bool writing, bool positioned) {
  int fd = (int)(h - 1);
  if (writing) return clv_sys_result(positioned ? pwrite(fd, p, n, (off_t)off) : write(fd, p, n));
  return clv_sys_result(positioned ? pread(fd, p, n, (off_t)off) : read(fd, p, n));
}
static uint64_t sysabi_seek(uint64_t h, uint64_t off) {
  return clv_sys_result(lseek((int)(h - 1), (off_t)off, SEEK_SET));
}
static uint64_t sysabi_truncate(uint64_t h, uint64_t n) {
  return clv_sys_result(ftruncate((int)(h - 1), (off_t)n));
}
static uint64_t sysabi_sync(uint64_t fd) {
#ifdef F_FULLFSYNC
  if (fcntl((int)fd, F_FULLFSYNC) == 0) return 0;
#endif
  return clv_sys_result(fsync((int)fd));
}

uint64_t clever_fs_sync_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  sysio_fsOp(fs);
  uint64_t dir = clv_io_ld(fs);
  if (n == 1 && p && p[0] == '.') {
    int fd = clv_fs_pin_dirfd(dir);
    if (fd < 0) return CLV_FAIL;
    return sysio_sync(fd) == 0 ? 0 : CLV_FAIL;
  }
  int fd = clv_fs_open_subdir_owned(dir, p, n);
  if (fd < 0) return CLV_FAIL;
  uint64_t r = sysio_sync(fd) == 0 ? 0 : CLV_FAIL;
  close(fd);
  return r;
}

static uint64_t clv_fs_stat_mtime(const struct stat *st) {
#ifdef __APPLE__
  return (uint64_t)st->st_mtimespec.tv_sec * 1000000000u + (uint64_t)st->st_mtimespec.tv_nsec;
#else
  return (uint64_t)st->st_mtim.tv_sec * 1000000000u + (uint64_t)st->st_mtim.tv_nsec;
#endif
}

static unsigned clv_scan_kind(mode_t m) {
  return S_ISREG(m) ? 1 : S_ISDIR(m) ? 2 : S_ISLNK(m) ? 3 : 4;
}


/* A stack-borrowed *at cursor. resolve_parent_from consumes its input fd
 * when owned, including on error. Never re-resolve a symlink by path. */
typedef struct {
  uint64_t dir;
  int fd, own;
  char stack[256], *leaf;
  struct stat st;
} clv_at;

static void clv_at_clear(clv_at *a) {
  if (a->leaf != a->stack) free(a->leaf);
  if (a->own) close(a->fd);
}
static uint64_t sysabi_lookup(uint8_t *cursor, uint8_t *p, uint64_t n, bool root) {
  clv_at *a = (clv_at *)cursor;
  if (a->fd < 0) a->fd = clv_fs_pin_dirfd(a->dir);
  if (a->fd < 0) return CLV_FAIL;
  if (root) return fstat(a->fd, &a->st) ? CLV_FAIL : clv_scan_kind(a->st.st_mode);
  if (a->leaf != a->stack) free(a->leaf);
  a->fd = clv_fs_resolve_parent_from(a->fd, a->own, p, n, a->stack, sizeof a->stack, &a->leaf, &a->own);
  if (a->fd < 0 || fstatat(a->fd, a->leaf, &a->st, AT_SYMLINK_NOFOLLOW))
    return errno == ENOENT ? CLV_AGAIN : CLV_FAIL;
  return clv_scan_kind(a->st.st_mode);
}
static uint64_t sysabi_link(uint8_t *cursor, uint8_t *buf) {
  clv_at *a = (clv_at *)cursor;
  return (uint64_t)readlinkat(a->fd, a->leaf, (char *)buf, 4096);
}
static uint64_t sysabi_size(uint8_t *cursor) { return ((clv_at *)cursor)->st.st_size; }
static uint64_t sysabi_mtime(uint8_t *cursor) { return clv_fs_stat_mtime(&((clv_at *)cursor)->st); }
static uint64_t sysabi_permissions(uint8_t *cursor) { return ((clv_at *)cursor)->st.st_mode & 07777; }
static uint64_t sysabi_rename(uint8_t *src, uint8_t *dst) {
  clv_at *a = (clv_at *)src, *b = (clv_at *)dst;
  return b->fd < 0 || renameat(a->fd, a->leaf, b->fd, b->leaf) ? CLV_FAIL : 0;
}
static uint64_t sysabi_mkdir(uint8_t *cursor) {
  clv_at *a = (clv_at *)cursor;
  return a->fd < 0 || mkdirat(a->fd, a->leaf, 0777) ? CLV_FAIL : 0;
}
static uint64_t sysabi_remove(uint8_t *cursor, bool dir) {
  clv_at *a = (clv_at *)cursor;
  return unlinkat(a->fd, a->leaf, dir ? AT_REMOVEDIR : 0) ? CLV_FAIL : 0;
}
static void sysabi_changed(void) { clv_fs_dcache_invalidate(); }

uint64_t clever_fs_rename(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *q, uint64_t m) {
  clv_at a = {.dir = clv_io_ld(fs), .fd = -1}, b = a;
  uint64_t r = sysio_rename((uint8_t *)&a, (uint8_t *)&b, sysio_fsOp(fs), p, n, q, m);
  clv_at_clear(&a);
  clv_at_clear(&b);
  return r;
}

uint64_t clever_fs_size(uint8_t *fs, uint8_t *p, uint64_t n) {
  sysio_fsOp(fs);
  clv_at a = {.dir = clv_io_ld(fs), .fd = -1};
  uint8_t scratch[4096];
  uint64_t r = sysio_size((uint8_t *)&a, p, n, scratch, false);
  clv_at_clear(&a);
  return r;
}

uint64_t clever_fs_file_size(uint8_t *fs, uint8_t *p, uint64_t n) {
  sysio_fsOp(fs);
  clv_at a = {.dir = clv_io_ld(fs), .fd = -1};
  uint8_t scratch[4096];
  uint64_t r = sysio_size((uint8_t *)&a, p, n, scratch, true);
  clv_at_clear(&a);
  return r;
}

uint64_t clever_fs_is_dir(uint8_t *fs, uint8_t *p, uint64_t n) {
  sysio_fsOp(fs);
  clv_at a = {.dir = clv_io_ld(fs), .fd = -1};
  uint64_t r = sysio_isDir((uint8_t *)&a, p, n);
  clv_at_clear(&a);
  return r;
}

uint64_t clever_fs_mtime(uint8_t *fs, uint8_t *p, uint64_t n) {
  sysio_fsOp(fs);
  clv_at a = {.dir = clv_io_ld(fs), .fd = -1};
  uint64_t r = sysio_mtime((uint8_t *)&a, p, n);
  clv_at_clear(&a);
  return r;
}

uint64_t clever_fs_stat(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *dst, uint64_t m) {
  sysio_fsOp(fs);
  clv_at a = {.dir = clv_io_ld(fs), .fd = -1};
  uint8_t scratch[24];
  uint64_t r = sysio_stat((uint8_t *)&a, p, n, dst, m, scratch);
  clv_at_clear(&a);
  return r;
}

uint64_t clever_fs_read_link(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *dst, uint64_t m) {
  sysio_fsOp(fs);
  clv_at a = {.dir = clv_io_ld(fs), .fd = -1};
  uint8_t scratch[4096];
  uint64_t r = sysio_readLink((uint8_t *)&a, p, n, dst, m, scratch);
  clv_at_clear(&a);
  return r;
}

uint64_t clever_fs_mkdir(uint8_t *fs, uint8_t *p, uint64_t n) {
  uint64_t ro = sysio_fsOp(fs);
  clv_at a = {.dir = clv_io_ld(fs), .fd = -1};
  uint64_t r = sysio_mutate((uint8_t *)&a, ro, p, n, true);
  clv_at_clear(&a);
  return r;
}

uint64_t clever_fs_remove(uint8_t *fs, uint8_t *p, uint64_t n) {
  uint64_t ro = sysio_fsOp(fs);
  clv_at a = {.dir = clv_io_ld(fs), .fd = -1};
  uint64_t r = sysio_mutate((uint8_t *)&a, ro, p, n, false);
  clv_at_clear(&a);
  return r;
}

uint64_t clever_fs_close(uint8_t *fs, uint64_t h) {
  sysio_fsOp(fs);
  uint8_t m = clv_fdtbl_clear(clv_fs_mode_chunks, h);
  if (!m) return CLV_FAIL;
  if (m > 1) atomic_fetch_sub_explicit(&clv_fs_writers, 1, memory_order_relaxed);
  return close((int)(h - 1)) == 0 ? 0 : CLV_FAIL;
}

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
    if (sysio_mapRead(NULL, 0, fd, b + 32, len) != len) {
      free(b);
      return -1;
    }
    sysio_header(b, len);
    m->fd = fd;
    m->base = b;
    m->block = b;
    return 0;
  }
  long ps = sysconf(_SC_PAGESIZE);
  size_t page = (size_t)ps, span = sysio_span(len, page);
  if (!span) return -1;
  uint8_t *base = mmap(0, span, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (base == MAP_FAILED) return -1;
  struct stat st2;
  /* the header ends the first page, so the file's bytes follow it */
  if (mmap(base + page, (size_t)len, PROT_READ, MAP_PRIVATE | MAP_FIXED, fd, 0) == MAP_FAILED ||
      fstat(fd, &st2) != 0 || st2.st_size != st.st_size) {
    munmap(base, span);
    return -1;
  }
  m->base = base;
  m->span = span;
  m->block = base + page - 32;
  sysio_header(m->block, len);
  return 0;
#endif
}

uint64_t clever_fs_map_open(uint8_t *fs, uint8_t *p, uint64_t n) {
  sysio_fsOp(fs);
  char lstack[256], *leaf = 0;
  int own_pfd = 0;
  int pfd = clv_fs_resolve_parent(clv_io_ld(fs), p, n, lstack, sizeof lstack, &leaf, &own_pfd);
  if (pfd < 0) return errno == ENOENT ? CLV_FAIL - 1 : CLV_FAIL;
  int fd = (int)sysio_openAt(pfd, (uint8_t *)leaf, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, false);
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
  if (atomic_load_explicit(&clv_fs_writers, memory_order_relaxed) &&
      sysio_hasWriter(CLV_FD_MAX_CHUNKS, CLV_FD_CHUNK_SIZE, st.st_dev, st.st_ino)) {
    pthread_rwlock_unlock(&clv_map_lock);
    close(fd);
    return CLV_FAIL;
  }
  if (!i) i = sysio_empty(clv_maps_cap); /* live < cap under the write lock */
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
  sysio_fsOp(fs);
  clv_map_t m;
  return clv_map_get(id, &m) ? m.len : CLV_FAIL;
}

uint64_t clever_fs_map_direct(uint8_t *fs, uint64_t id) {
  sysio_fsOp(fs);
  clv_map_t m;
  return clv_map_get(id, &m) && m.block ? 1 : 0;
}

/* called only after `clever_fs_map_direct` answered 1 for a live mapping */
uint8_t *clever_fs_map_view(uint8_t *fs, uint64_t id, uint64_t len) {
  sysio_fsOp(fs);
  clv_map_t m;
  if (!clv_map_get(id, &m) || !m.block || m.len != len) abort();
  return m.block;
}

uint64_t clever_fs_map_read(uint8_t *fs, uint64_t id, uint8_t *buf, uint64_t n) {
  sysio_fsOp(fs);
  clv_map_t m;
  if (!clv_map_get(id, &m) || n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  return sysio_mapRead(m.block, m.len, m.fd, buf, n);
}

uint64_t clever_fs_map_close(uint8_t *fs, uint64_t id) {
  sysio_fsOp(fs);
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
  return sysio_answer((uint8_t *)c->names, c->count, k, name, m);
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

static uint8_t *sysabi_listEntry(uint8_t *dir) {
  errno = 0;
  return (uint8_t *)readdir((DIR *)dir);
}
static uint8_t *sysabi_nameAt(uint8_t *names, uint64_t k) { return (uint8_t *)((char **)names)[k]; }
static void sysabi_free(uint8_t *p) { free(p); }
static bool sysabi_reserve(uint8_t *p, uint64_t cap) {
  clv_fs_dir_cache_t *list = (clv_fs_dir_cache_t *)p;
  char **names = realloc(list->names, cap * sizeof *names);
  if (!names) return false;
  list->names = names;
  return true;
}
static bool sysabi_saveName(uint8_t *p, uint64_t k, uint8_t *name) {
  clv_fs_dir_cache_t *list = (clv_fs_dir_cache_t *)p;
  if (!(list->names[k] = clv_io_strdup((char *)name))) return false;
  list->count++;
  return true;
}

uint64_t clever_fs_entry(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t k, uint8_t *name, uint64_t m) {
  sysio_fsOp(fs);
  uint64_t dir = clv_io_ld(fs);
  if (n > (uint64_t)SIZE_MAX) return CLV_FAIL;
  /* Sample invalidation generation BEFORE scanning so concurrent writes invalidate this cache. */
  uint64_t gen = sysio_version((const uint8_t *)&clv_fs_dcache_gen, false);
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
  clv_fs_dir_cache_t list = {0};
  bool ok = sysio_collect((uint8_t *)d, (uint8_t *)&list);
  closedir(d);
  if (!ok) {
    sysio_dropNames((uint8_t *)list.names, list.count);
    return CLV_FAIL;
  }
  if (list.count > 1) qsort(list.names, list.count, sizeof(char *), clv_fs_cmp);
  uint64_t r = clv_fs_dcache_answer(&list, k, name, m);
  if (has_st && c) {
    char *pcopy = malloc((size_t)n + 1);
    if (pcopy) {
      if (n) memcpy(pcopy, p, (size_t)n);
      pcopy[n] = 0;
      clv_fs_dcache_clear(c);
      *c = list;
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
      return r;
    }
  }
  sysio_dropNames((uint8_t *)list.names, list.count);
  return r;
}

/* The directories `openDir` (`under`, `withUnder`) holds, by (device, inode), under
 * clv_fs_mu: a directory opened again gives the handle it already has (one more view of it),
 * so a program that enters the same folders again and again (`withUnder` in a loop) holds one
 * descriptor per folder, not one per call. Only live handles are in the table: a handle's
 * entry goes when its last view is released, before its descriptor is closed, so (dev, ino)
 * names no other directory while it is in the table. */
static uint8_t *clv_fs_pins;
static size_t clv_fs_npins, clv_fs_cappins;
static int clv_fs_pin_take_locked(dev_t dev, ino_t ino, uint64_t *id) {
  *id = sysio_lookup(clv_fs_pins, clv_fs_cappins, dev, ino);
  if (!*id) return 0;
  size_t idx = (uint32_t)*id;
  clv_dir_chunk_t *ch = clv_fs_dir_chunk(idx);
  if (!ch) return 0;
  ch->views[idx & CLV_FD_CHUNK_MASK]++;
  return 1;
}
static void clv_fs_pin_add_locked(dev_t dev, ino_t ino, uint64_t id) {
  if (2 * (clv_fs_npins + 1) > clv_fs_cappins) {
    size_t nc = clv_fs_cappins ? 2 * clv_fs_cappins : 64;
    uint8_t *table = calloc(nc, 24);
    if (!table) return; /* sharing is optional */
    sysio_rehash(table, nc, clv_fs_pins, clv_fs_cappins);
    free(clv_fs_pins);
    clv_fs_pins = table;
    clv_fs_cappins = nc;
  }
  sysio_insert(clv_fs_pins, clv_fs_cappins, dev, ino, id);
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
  sysio_fsOp(fs);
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
    gen = sysio_generation(atomic_load_explicit(&ch->st[idx & CLV_FD_CHUNK_MASK], memory_order_acquire) >> 32);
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
  sysio_fsOp(fs);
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
    if (sysio_unpin(clv_fs_pins, clv_fs_cappins, ch->dev[i], ch->ino[i], dir)) clv_fs_npins--;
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
#include <sys/attr.h>
#include <sys/vnode.h>
#endif
#define CLV_SCAN_ALIVE (1ull << 31)
#define CLV_SCAN_USES  0x7fffffffull
typedef struct {
  int fd;            /* -1: free (immutable while CLV_SCAN_ALIVE) */
  uint32_t gen;      /* bits 32..62 of st (1..0x7fffffff) */
  uint64_t view;     /* the view directory id it was opened through (immutable while ALIVE) */
  DIR *dir;          /* fallback listing (readdir + fstatat), opened on first use (under clv_scan_mu) */
  int bulk;          /* macOS: 1 getattrlistbulk works, 0 untried, -1 unsupported here */
  int done;
} clv_scan_t;
typedef struct {
  _Atomic uint64_t st[CLV_FD_CHUNK_SIZE]; /* (gen << 32) | CLV_SCAN_ALIVE | busy */
  clv_scan_t s[CLV_FD_CHUNK_SIZE];
} clv_scan_chunk_t;
static pthread_mutex_t clv_scan_mu = PTHREAD_MUTEX_INITIALIZER;
static _Atomic(clv_scan_chunk_t *) clv_scan_chunks[CLV_FD_MAX_CHUNKS];
static _Atomic size_t clv_nscans = 0;
static size_t *clv_scan_free, clv_nfree, clv_capfree; /* under clv_scan_mu */

static clv_scan_chunk_t *clv_scan_chunk(size_t idx) {
  size_t c = idx >> CLV_FD_CHUNK_SHIFT;
  if (c >= CLV_FD_MAX_CHUNKS) return 0;
  return atomic_load_explicit(&clv_scan_chunks[c], memory_order_acquire);
}

/* slot freed (clv_scan_mu held, CLV_SCAN_ALIVE == 0 and busy == 0): descriptor to close */
static int clv_scan_free_locked(size_t slot, DIR **d) {
  clv_scan_chunk_t *ch = clv_scan_chunk(slot);
  if (!ch) return -1;
  clv_scan_t *e = &ch->s[slot & CLV_FD_CHUNK_MASK];
  int fd = e->fd;
  *d = e->dir;
  e->fd = -1;
  e->dir = 0;
  if (clv_nfree == clv_capfree) {
    size_t nc = clv_capfree ? clv_capfree * 2 : 256;
    size_t *nf = realloc(clv_scan_free, nc * sizeof *nf);
    if (nf) { clv_scan_free = nf; clv_capfree = nc; }
  }
  if (clv_nfree < clv_capfree) clv_scan_free[clv_nfree++] = slot;
  return fd;
}

static void clv_scan_unuse(uint64_t slot) {
  clv_scan_chunk_t *ch = clv_scan_chunk((size_t)slot);
  if (!ch) return;
  size_t i = (size_t)slot & CLV_FD_CHUNK_MASK;
  uint64_t old = atomic_fetch_sub_explicit(&ch->st[i], 1, memory_order_acq_rel);
  if ((old & CLV_SCAN_USES) != 1 || (old & CLV_SCAN_ALIVE)) return;
  DIR *d = 0;
  pthread_mutex_lock(&clv_scan_mu);
  int fd = clv_scan_free_locked((size_t)slot, &d);
  pthread_mutex_unlock(&clv_scan_mu);
  if (d) closedir(d); else if (fd >= 0) close(fd);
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
  if (!sysio_acquire((uint8_t *)&ch->st[i], g)) return -1;
  clv_scan_t *e = &ch->s[i];
  if (e->view != view || e->fd < 0) {
    clv_scan_unuse((uint64_t)idx);
    return -1;
  }
  int fd = e->fd;
  clv_fs_hold((uint64_t)idx, 1);
  if (slot) *slot = idx;
  return fd;
}

/* scan `h` through `view` with its mutable listing state (used by scanRead) */
static int clv_scan_get(uint64_t h, uint64_t view, clv_scan_t *out, size_t *slot) {
  size_t idx = 0;
  int fd = clv_scan_get_fd(h, view, &idx);
  if (fd < 0) return 0;
  clv_scan_chunk_t *ch = clv_scan_chunk(idx);
  pthread_mutex_lock(&clv_scan_mu);
  *out = ch->s[idx & CLV_FD_CHUNK_MASK];
  pthread_mutex_unlock(&clv_scan_mu);
  *slot = idx;
  return 1;
}

/* the listing state of a scan in use written back */
static void clv_scan_put(size_t slot, const clv_scan_t *v) {
  clv_scan_chunk_t *ch = clv_scan_chunk(slot);
  if (!ch) return;
  size_t i = slot & CLV_FD_CHUNK_MASK;
  pthread_mutex_lock(&clv_scan_mu);
  ch->s[i].dir = v->dir;
  ch->s[i].bulk = v->bulk;
  ch->s[i].done = v->done;
  pthread_mutex_unlock(&clv_scan_mu);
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
static uint64_t sysabi_base(uint64_t view, uint64_t h) {
  return (uint64_t)(h ? clv_scan_get_fd(h, view, 0) : clv_fs_pin_dirfd(view));
}

uint64_t clever_fs_scan_open(uint8_t *fs, uint64_t h, uint8_t *p, uint64_t n) {
  clv_fs_raise_nofile_once();
  uint8_t name[1024];
  return sysio_scanOpen(fs, h, p, n, name, false);
}

static uint64_t sysabi_openScan(uint64_t base, uint64_t view, uint8_t *name) {
  int fd = (int)sysio_openAt(base, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC, false);
  if (fd < 0) return (errno == EMFILE || errno == ENFILE) ? CLV_FAIL - 1 : CLV_FAIL;
  pthread_mutex_lock(&clv_scan_mu);
  size_t slot;
  int fresh = 0;
  if (clv_nfree) {
    slot = clv_scan_free[--clv_nfree];
  } else {
    slot = atomic_load_explicit(&clv_nscans, memory_order_relaxed);
    size_t c = slot >> CLV_FD_CHUNK_SHIFT;
    if (c >= CLV_FD_MAX_CHUNKS) {
      pthread_mutex_unlock(&clv_scan_mu); close(fd); return CLV_FAIL;
    }
    clv_scan_chunk_t *ch = atomic_load_explicit(&clv_scan_chunks[c], memory_order_relaxed);
    if (!ch) {
      ch = calloc(1, sizeof(clv_scan_chunk_t));
      if (!ch) { pthread_mutex_unlock(&clv_scan_mu); close(fd); return CLV_FAIL; }
      /* The alive bit remains clear until a slot has been initialized. */
      atomic_store_explicit(&clv_scan_chunks[c], ch, memory_order_release);
    }
    fresh = 1;
  }
  clv_scan_chunk_t *ch = atomic_load_explicit(&clv_scan_chunks[slot >> CLV_FD_CHUNK_SHIFT], memory_order_relaxed);
  size_t i = slot & CLV_FD_CHUNK_MASK;
  clv_scan_t *s = &ch->s[i];
  uint32_t gen = (uint32_t)sysio_generation(s->gen);
  s->fd = fd; s->gen = gen; s->view = view; s->dir = 0; s->bulk = 0; s->done = 0;
  atomic_store_explicit(&ch->st[i], ((uint64_t)gen << 32) | CLV_SCAN_ALIVE, memory_order_release);
  if (fresh) atomic_store_explicit(&clv_nscans, slot + 1, memory_order_release);
  uint64_t r = ((uint64_t)gen << 32) | (uint64_t)(slot + 1);
  pthread_mutex_unlock(&clv_scan_mu);
  return r;
}

/* closed now, or by the last operation that uses it (another thread's, still working) */
uint64_t clever_fs_scan_close(uint8_t *fs, uint64_t h) {
  sysio_fsOp(fs);
  uint64_t view = clv_io_ld(fs);
  uint32_t sl = (uint32_t)h;
  uint64_t g = h >> 32;
  if (sl == 0 || g == 0 || g > 0x7fffffffu) return CLV_FAIL;
  size_t slot = (size_t)(sl - 1);
  if (slot >= atomic_load_explicit(&clv_nscans, memory_order_acquire)) return CLV_FAIL;
  clv_scan_chunk_t *ch = clv_scan_chunk(slot);
  if (!ch) return CLV_FAIL;
  size_t i = slot & CLV_FD_CHUNK_MASK;
  DIR *d = 0;
  int fd = -1;
  pthread_mutex_lock(&clv_scan_mu);
  uint64_t uses = ch->s[i].view == view ? sysio_retire((uint8_t *)&ch->st[i], g) : CLV_FAIL;
  if (uses == 0) fd = clv_scan_free_locked(slot, &d);
  pthread_mutex_unlock(&clv_scan_mu);
  if (d) closedir(d); else if (fd >= 0) close(fd);
  return uses == CLV_FAIL ? CLV_FAIL : 0;
}

#if defined(__APPLE__)
/* Keep the packed record decoder in scan.clvr in sync with the SDK. */
_Static_assert(sizeof(attribute_set_t) == 20 && sizeof(attrreference_t) == 8 &&
  sizeof(dev_t) == 4 && sizeof(fsobj_type_t) == 4 && sizeof(struct timespec) == 16 &&
  ATTR_CMN_NAME == 1 && ATTR_CMN_DEVID == 2 && ATTR_CMN_OBJTYPE == 8 &&
  ATTR_CMN_MODTIME == 1024 && ATTR_CMN_FILEID == 0x02000000 &&
  ATTR_FILE_LINKCOUNT == 1 && ATTR_FILE_TOTALSIZE == 2 && ATTR_FILE_ALLOCSIZE == 4 &&
  VREG == 1 && VDIR == 2 && VLNK == 5, "unexpected getattrlistbulk layout");
#endif
uint64_t clever_fs_scan_unlink(uint8_t *fs, uint64_t h, uint8_t *p, uint64_t n, uint64_t dir) {
  uint8_t name[1024];
  return sysio_scanUnlink(fs, h, p, n, dir, name);
}

static uint64_t sysabi_scanUnlink(uint64_t base, uint8_t *name, bool dir) {
  struct stat st;
  if (fstatat((int)base, (char *)name, &st, AT_SYMLINK_NOFOLLOW) || !!S_ISDIR(st.st_mode) != dir)
    return CLV_FAIL;
  return unlinkat((int)base, (char *)name, dir ? AT_REMOVEDIR : 0) ? CLV_FAIL : 0;
}

uint64_t clever_fs_scan_open_file(uint8_t *fs, uint64_t h, uint8_t *p, uint64_t n) {
  uint8_t name[1024];
  return sysio_scanOpen(fs, h, p, n, name, true);
}

static uint64_t sysabi_scanFile(uint64_t base, uint8_t *nm) {
  int fd = (int)sysio_openAt(base, (uint8_t *)nm, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK, false);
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
  if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || !clv_fs_set_mode(fd, 1)) {
    close(fd);
    return CLV_FAIL;
  }
  return (uint64_t)fd + 1;
}

uint64_t clever_fs_move_to(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *to, uint8_t *q, uint64_t m) {
  uint8_t name[1024];
  return sysio_move(fs, p, n, to, q, m, name);
}

static uint64_t sysabi_move(uint64_t view, uint8_t *p, uint64_t n, uint64_t dest, uint8_t *name) {
  int tdir = (int)dest;
  char *nm = (char *)name;
  char fstack[256], *fleaf = 0;
  int own_fdir = 0;
  int fdir = clv_fs_resolve_parent(view, p, n, fstack, sizeof fstack, &fleaf, &own_fdir);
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
  if (r == 0) return 0;
  return err == EEXIST ? CLV_FAIL - 1 : err == EXDEV ? CLV_FAIL - 2 : CLV_FAIL;
}

uint64_t clever_fs_scan_read(uint8_t *fs, uint64_t h, uint8_t *buf, uint64_t m) {
  sysio_fsOp(fs);
  uint64_t view = clv_io_ld(fs);
  clv_scan_t s; size_t slot;
  if (!clv_scan_get(h, view, &s, &slot) || m < 4096) return CLV_FAIL;
  if (s.done) return 0;
  uint64_t result = sysio_scanRead((uint8_t *)&s, buf, m, s.bulk >= 0);
  clv_scan_put(slot, &s);
  return result;
}

#if defined(__APPLE__)
static _Thread_local uint8_t *clv_scan_raw;
static uint8_t *sysabi_records(void) { return clv_scan_raw; }
static uint64_t sysabi_refill(uint8_t *scan, uint64_t cap) {
  clv_scan_t *s = (clv_scan_t *)scan;
  struct attrlist al = {.bitmapcount = ATTR_BIT_MAP_COUNT,
                        .commonattr = ATTR_CMN_RETURNED_ATTRS | ATTR_CMN_NAME | ATTR_CMN_DEVID |
                                      ATTR_CMN_OBJTYPE | ATTR_CMN_MODTIME | ATTR_CMN_FILEID,
                        .fileattr = ATTR_FILE_LINKCOUNT | ATTR_FILE_TOTALSIZE | ATTR_FILE_ALLOCSIZE};
  if (!clv_scan_raw && !(clv_scan_raw = malloc(1u << 18))) return CLV_FAIL;
  int got = getattrlistbulk(s->fd, &al, clv_scan_raw, cap, 0);
  if (got < 0) return !s->bulk && (errno == ENOTSUP || errno == EINVAL) ? CLV_AGAIN : CLV_FAIL;
  s->bulk = 1;
  s->done = !got;
  return got;
}
#endif

static uint64_t sysabi_stream(uint8_t *scan) {
  clv_scan_t *s = (clv_scan_t *)scan;
  s->bulk = -1;
  /* closedir takes ownership of this very descriptor, including its offset. */
  if (!s->dir) s->dir = fdopendir(s->fd);
  if (s->dir) return 0;
  return errno == EMFILE || errno == ENFILE ? CLV_AGAIN : CLV_FAIL;
}

static uint8_t *sysabi_dirent(uint8_t *scan) {
  clv_scan_t *s = (clv_scan_t *)scan;
  errno = 0;
  struct dirent *d = readdir(s->dir);
  if (!d && !errno) s->done = 1;
  return (uint8_t *)d;
}
static bool sysabi_dirError(void) { return errno != 0; }
static uint8_t *sysabi_dirName(uint8_t *entry) { return (uint8_t *)((struct dirent *)entry)->d_name; }
static uint64_t sysabi_dirStat(uint8_t *scan, uint8_t *entry, uint8_t *dst, uint64_t room, uint64_t n) {
  struct dirent *d = (struct dirent *)entry;
  struct stat st;
  if (fstatat(((clv_scan_t *)scan)->fd, d->d_name, &st, AT_SYMLINK_NOFOLLOW))
    return sysio_record(dst, room, (uint8_t *)d->d_name, n, 4, 0, 0, 0, 0, d->d_ino, 0);
  return sysio_record(dst, room, (uint8_t *)d->d_name, n, clv_scan_kind(st.st_mode),
    st.st_nlink, st.st_dev, (uint64_t)st.st_blocks * 512, st.st_size, st.st_ino, clv_fs_stat_mtime(&st));
}

#endif /* CLV_IO_UNIT */
