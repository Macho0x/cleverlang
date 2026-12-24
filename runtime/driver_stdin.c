// The CLI simulator needs one descriptor read. Lean's standard stream can
// wait for a complete fread, even for a pipe with bytes already available.
// It also needs to know how much of a write went, and the error number.
#include <lean/lean.h>
#if __has_include(<unistd.h>) && __has_include(<errno.h>) && __has_include(<poll.h>)
#include <unistd.h>
#include <errno.h>
#include <poll.h>
#else
// The standalone Lean toolchain ships without Darwin SDK headers.
extern long read(int, void *, size_t);
extern long write(int, const void *, size_t);
struct pollfd { int fd; short events, revents; };
#define POLLIN 1
#define POLLOUT 4
#define POLLNVAL 32
#define EINTR 4
#define EIO 5
#if defined(__APPLE__)
extern int *__error(void);
extern int poll(struct pollfd *, unsigned int, int);
#define errno (*__error())
#define EAGAIN 35
#elif defined(__linux__)
extern int *__errno_location(void);
extern int poll(struct pollfd *, unsigned long, int);
#define errno (*__errno_location())
#define EAGAIN 11
#endif
#endif

static uint32_t clever_driver_last;

// whether to repeat the call that just failed: it was interrupted, or the
// descriptor is O_NONBLOCK and now ready
static int clever_driver_again(int fd, short events) {
    if (errno == EINTR) return 1;
    if (errno != EAGAIN) return 0;
    struct pollfd p = {fd, events, 0};
    int r = poll(&p, 1, -1);
    int again = r > 0 ? !(p.revents & POLLNVAL) : r < 0 && errno == EINTR;
    errno = EAGAIN;
    return again;
}

lean_obj_res clever_driver_read(uint32_t capacity) {
    lean_object *bytes = lean_alloc_sarray(1, 0, capacity);
    long n;
    do {
        n = read(0, lean_sarray_cptr(bytes), capacity);
    } while (n < 0 && clever_driver_again(0, POLLIN));
    clever_driver_last = n < 0 ? (uint32_t)errno : 0;
    lean_sarray_set_size(bytes, n > 0 ? (size_t)n : 0);
    return bytes;
}

uint64_t clever_driver_write(uint32_t fd, b_lean_obj_arg bytes, uint64_t start) {
    const uint8_t *p = lean_sarray_cptr(bytes);
    size_t size = lean_sarray_size(bytes), at = (size_t)start;
    clever_driver_last = 0;
    while (at < size) {
        size_t left = size - at;
        long n = write((int)fd, p + at, left < 0x40000000 ? left : 0x40000000);
        if (n > 0) at += (size_t)n;
        else if (n == 0 || !clever_driver_again((int)fd, POLLOUT)) {
            clever_driver_last = n == 0 ? EIO : (uint32_t)errno;
            break;
        }
    }
    return at - start;
}

uint32_t clever_driver_error(void) { return clever_driver_last; }

// Permission bits, which Lean's IO.FS neither reads nor gives a new file.
#if __has_include(<sys/stat.h>) && __has_include(<fcntl.h>)
#include <fcntl.h>
#include <sys/stat.h>
static int clever_driver_bits(const char *path) {
    struct stat st;
    return lstat(path, &st) == 0 ? (int)(st.st_mode & 07777) : -1;
}
#else
extern int open(const char *, int, ...);
extern int close(int);
#if defined(__APPLE__)
#define O_CREAT 0x200
#define O_EXCL 0x800
#define O_CLOEXEC 0x1000000
extern int chmod(const char *, unsigned short);
extern int fchmod(int, unsigned short);
extern unsigned short umask(unsigned short);
extern int getattrlist(const char *, void *, void *, size_t, unsigned int);
static int clever_driver_bits(const char *path) {
    // struct attrlist: ATTR_BIT_MAP_COUNT, then ATTR_CMN_ACCESSMASK; FSOPT_NOFOLLOW
    struct { unsigned short count, reserved; uint32_t common, rest[4]; } want = {5, 0, 0x20000, {0}};
    struct { uint32_t size, mode; } got = {0, 0};
    return getattrlist(path, &want, &got, sizeof got, 1) == 0 ? (int)(got.mode & 07777) : -1;
}
#else
#define O_CREAT 0100
#define O_EXCL 0200
#define O_CLOEXEC 02000000
extern int chmod(const char *, unsigned int);
extern int fchmod(int, unsigned int);
extern unsigned int umask(unsigned int);
extern long syscall(long, ...);
static int clever_driver_bits(const char *path) {
    // statx(AT_FDCWD, path, AT_SYMLINK_NOFOLLOW, STATX_MODE, ..): stx_mode is at byte 28
    uint64_t st[32];
#if defined(__x86_64__)
    long r = syscall(332, -100, path, 0x100, 2, st);
#else
    long r = syscall(291, -100, path, 0x100, 2, st);
#endif
    return r == 0 ? (int)(((uint16_t *)st)[14] & 07777) : -1;
}
#endif
#endif

uint32_t clever_driver_umask(void) {
    uint32_t m = (uint32_t)umask(077);
    umask(m);
    return m & 0777;
}

uint32_t clever_driver_mode(b_lean_obj_arg path) {
    return (uint32_t)clever_driver_bits(lean_string_cstr(path));
}

uint32_t clever_driver_chmod(b_lean_obj_arg path, uint32_t mode) {
    return chmod(lean_string_cstr(path), mode) == 0 ? 0 : (uint32_t)errno;
}

uint32_t clever_driver_put(b_lean_obj_arg path, b_lean_obj_arg bytes, uint32_t mode) {
    int fd = open(lean_string_cstr(path), 1 /* O_WRONLY */ | O_CREAT | O_EXCL | O_CLOEXEC, mode & 0777);
    if (fd < 0) return (uint32_t)errno;
    clever_driver_write((uint32_t)fd, bytes, 0);
    uint32_t why = clever_driver_last;
    if (why == 0 && fchmod(fd, mode) != 0) why = (uint32_t)errno;
    if (close(fd) != 0 && why == 0) why = (uint32_t)errno;
    return why;
}
