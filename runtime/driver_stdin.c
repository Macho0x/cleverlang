// The CLI simulator needs one descriptor read. Lean's standard stream can
// wait for a complete fread, even for a pipe with bytes already available.
#include <lean/lean.h>
#if __has_include(<unistd.h>) && __has_include(<errno.h>)
#include <unistd.h>
#include <errno.h>
#elif defined(__APPLE__)
// The standalone Lean toolchain ships without Darwin SDK headers.
extern long read(int, void *, size_t);
extern int *__error(void);
#define errno (*__error())
#define EINTR 4
#define STDIN_FILENO 0
#elif defined(__linux__)
extern long read(int, void *, size_t);
extern int *__errno_location(void);
#define errno (*__errno_location())
#define EINTR 4
#define STDIN_FILENO 0
#endif

lean_obj_res clever_driver_read(uint32_t capacity) {
    lean_object *bytes = lean_alloc_sarray(1, 0, capacity);
    long n;
    do {
        n = read(STDIN_FILENO, lean_sarray_cptr(bytes), capacity);
    } while (n < 0 && errno == EINTR);
    lean_sarray_set_size(bytes, n > 0 ? (size_t)n : 0);
    return bytes;
}
