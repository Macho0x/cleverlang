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
