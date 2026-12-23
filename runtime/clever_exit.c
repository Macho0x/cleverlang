// Leave a one-shot command without releasing its heap: the operating system takes it back.
#include <lean/lean.h>
extern int fflush(void *);
extern _Noreturn void _exit(int);

// `keep` is what the caller still holds, passed so that it is not released first.
lean_object *clever_fast_exit(uint32_t code, b_lean_obj_arg keep) {
    fflush(0);
    _exit((int)code);
}

// A checksum of a cache entry's bytes, 8 at a time: it finds a damaged file, not a forged one.
uint64_t clever_sum64(b_lean_obj_arg bytes) {
    const uint8_t *p = lean_sarray_cptr(bytes);
    size_t n = lean_sarray_size(bytes), i = 0;
    uint64_t h = 0x9E3779B97F4A7C15ull ^ n, w;
    for (; i + 8 <= n; i += 8) {
        __builtin_memcpy(&w, p + i, 8);
        h = (h ^ w) * 0xff51afd7ed558ccdull;
        h ^= h >> 29;
    }
    for (; i < n; i++) h = (h ^ p[i]) * 0xc4ceb9fe1a85ec53ull;
    return h ^ (h >> 32);
}
