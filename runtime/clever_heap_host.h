/* Clever heap runtime for long-running hosts (SPEC-v3 §2.4): printed instead of
 * runtime/clever_heap.h into a unit built with `--trap=return` or `--heap=host`, after
 * `#define CLV_HEAP_LIMIT <bytes>` and the trap flag of the unit (`clv_trap_set`,
 * `CLV_STATUS_OUT_OF_MEMORY`, defined by the C backend when CLV_TRAP_RETURN is set).
 *
 * The accounting is the one of clever_heap.h: a block of `s` bytes costs
 * `alignUp(s, 16) + 16`, and an allocation that would take `clv_heap_used` above the limit
 * is the trap `out of memory`, at the same allocation as everywhere else. With
 * CLV_TRAP_RETURN that trap sets the trap flag and returns NULL (the generated code returns
 * from every function after the call); otherwise it is `__builtin_trap()`.
 *
 * `clv_heap_reset()` frees every live block and sets `clv_heap_used` back to 0, its value
 * right after initialisation (no block is allocated before the first call); `clv_reset()`
 * calls it. So the `out of memory` point of a request never depends on earlier requests that
 * trapped.
 *
 * Allocators:
 * - wasm32 with the builtin heap (`--trap=return` alone): the size-class free lists of
 *   clever_heap.h over memory grown with `memory.grow`, from the end of linear memory at the
 *   first allocation; a reset empties the free lists and starts again at that point.
 * - `--heap=host` (wasm32 only, Substrate): every block comes from the host's
 *   `ext_allocator_malloc_version_1` and goes back with `ext_allocator_free_version_1`
 *   (imports of module `env`); live blocks are kept on a doubly linked list in a 32-byte
 *   prefix (size, previous, next, alignment/offset metadata), which a reset walks.
 * - native C: calloc/free, with the same list, synchronized with an atomic lock so
 *   multithreaded hosts cannot race on `clv_heap_used` or `clv_heap_live`.
 * A real allocation failure below the limit is a runtime abort (an undersized host), never a
 * trap.
 *
 * Arenas (SPEC-v3 §2.6, CLV_HEAP_ARENAS, runtime/clever_arena.h printed before this file) work
 * as in clever_heap.h: arena blocks are counted here, live in the arena's chunks (from the free
 * lists, the host, or malloc; never on the live list) and are left alone by `hfree`;
 * `clv_reset` calls `clv_arena_reset` before `clv_heap_reset`.
 *
 * `clv_hrealloc(p, size)` (`Inst.hrealloc`) is the one of clever_heap.h: the block resized,
 * its new bytes unspecified (0xA5 under `-DCLEVER_HEAP_POISON`), counted and trapping
 * exactly as `halloc(size)` then `hfree(p)`; `p = 0` is a fresh block, nothing cleared. The
 * builtin wasm32 heap keeps a block where it is while it fits its power of two; the native
 * list reallocates and relinks (preserving alignment > 16); `--heap=host` (no realloc
 * import) allocates, copies and frees.
 */
#ifndef CLV_HEAP_LIMIT
#define CLV_HEAP_LIMIT (UINT64_C(64) << 20)
#endif

#ifdef CLV_TRAP_RETURN
#define CLV_HEAP_OOM() do { clv_trap_set(CLV_STATUS_OUT_OF_MEMORY); return 0; } while (0)
#else
#define CLV_HEAP_OOM() __builtin_trap()
#endif

#ifdef CLEVER_HEAP_POISON
#define CLV_POISON(p, n) do { size_t clv_pn_ = (size_t)(n); if (clv_pn_ != 0) __builtin_memset((p), 0xA5, clv_pn_); } while (0)
#else
#define CLV_POISON(p, n) ((void)0)
#endif

static uint64_t clv_heap_used;

static inline __attribute__((unused)) uint8_t *clv_ptr_ld(const uint8_t *p) {
  uint8_t *v;
  __builtin_memcpy(&v, p, sizeof v);
  return v;
}
static inline __attribute__((unused)) void clv_ptr_st(uint8_t *p, uint8_t *v) {
  __builtin_memcpy(p, &v, sizeof v);
}
static inline __attribute__((unused)) uint32_t clv_u32_ld(const uint8_t *p) {
  uint32_t v;
  __builtin_memcpy(&v, p, sizeof v);
  return v;
}
static inline __attribute__((unused)) void clv_u32_st(uint8_t *p, uint32_t v) {
  __builtin_memcpy(p, &v, sizeof v);
}

static inline __attribute__((unused)) uint64_t clv_heap_cost(uint64_t s) {
  return ((s + 15u) & ~(uint64_t)15u) + 16u;
}

static inline __attribute__((unused)) int clv_heap_cost_checked(uint64_t s, uint64_t *out) {
  if (s > UINT64_MAX - 31u) return 0;
  uint64_t c = ((s + 15u) & ~(uint64_t)15u) + 16u;
  if (c > (uint64_t)CLV_HEAP_LIMIT) return 0;
  *out = c;
  return 1;
}

static inline __attribute__((unused)) uint32_t clv_norm_align(uint32_t align) {
  if (align <= 16u) return 16u;
  if (align > (1u << 30)) return 0;
  uint32_t a = 16u;
  while (a < align) a <<= 1;
  return a;
}

#if defined(__wasm32__) && !defined(CLV_HEAP_HOST)

static uintptr_t clv_heap_start, clv_heap_top, clv_heap_end;
static uint8_t *clv_heap_free[32];

static __attribute__((noinline)) void clv_heap_abort(void) { __builtin_trap(); }

/* A block of `size` bytes aligned to `align` (not counted here): zero-filled when `zero`. */
static uint8_t *clv_wblock(uint64_t size, uint32_t align, int zero) {
  uint32_t a = clv_norm_align(align);
  if (!a) clv_heap_abort();
  uint64_t extra = a > 16u ? (uint64_t)(a - 1u) : 0u;
  if (size > UINT64_MAX - 16u - extra) clv_heap_abort();
  uint64_t total = size + 16u + extra;
  unsigned k = 5;
  while (k < 32 && ((uint64_t)1 << k) < total) k++;
  if (k >= 32) clv_heap_abort();
  uint8_t *blk = clv_heap_free[k];
  if (blk) {
    clv_heap_free[k] = clv_ptr_ld(blk + 16);
    if (zero) __builtin_memset(blk, 0, (size_t)1 << k);
    else CLV_POISON(blk + 16, ((size_t)1 << k) - 16u);
  } else {
    if (clv_heap_top == 0) {
      clv_heap_start = clv_heap_top = clv_heap_end =
        (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
    }
    uintptr_t need = (uintptr_t)1 << k;
    if (clv_heap_end - clv_heap_top < need) {
      uintptr_t cur = (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
      if (cur != clv_heap_end) {
        clv_heap_top = clv_heap_end = cur;
      }
      uintptr_t pages = (need - (clv_heap_end - clv_heap_top) + 65535u) / 65536u;
      uintptr_t old = __builtin_wasm_memory_grow(0, pages);
      if (old == (uintptr_t)-1) clv_heap_abort();
      uintptr_t old_bytes = old * 65536u;
      if (old_bytes != clv_heap_end) {
        clv_heap_top = old_bytes;
        clv_heap_end = old_bytes + pages * 65536u;
      } else {
        clv_heap_end += pages * 65536u;
      }
    }
    blk = (uint8_t *)clv_heap_top;
    clv_heap_top += need;
    /* memory reused after a reset is not fresh: clear it */
    if (zero) __builtin_memset(blk, 0, (size_t)need);
    else CLV_POISON(blk + 16, need - 16u);
  }
  uintptr_t base = (uintptr_t)blk + 16u;
  uintptr_t aligned = a > 16u ? ((base + (uintptr_t)(a - 1u)) & ~(uintptr_t)(a - 1u)) : base;
  uint8_t *p = (uint8_t *)aligned;
  uint32_t off = (uint32_t)(aligned - (uintptr_t)blk);
  clv_u32_st(p - 16, k);
  clv_u32_st(p - 12, off);
  __builtin_memcpy(p - 8, &size, 8);
  return p;
}

static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost) || cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used)
    CLV_HEAP_OOM();
  clv_heap_used += cost;
#ifdef CLV_HEAP_ARENAS
  if (CLV_ARENA_OPEN) return clv_arena_alloc(size, cost, 1);
#endif
  return clv_wblock(size, align, 1);
}

static __attribute__((unused)) void clv_hfree(uint8_t *p) {
  if (!p) return;
#ifdef CLV_HEAP_ARENAS
  if (clv_arena_owns(p)) return;
#endif
  unsigned k = clv_u32_ld(p - 16);
  uint32_t off = clv_u32_ld(p - 12);
  uint64_t size;
  __builtin_memcpy(&size, p - 8, 8);
  uint8_t *blk = p - off;
  clv_heap_used -= clv_heap_cost(size);
  clv_ptr_st(blk + 16, clv_heap_free[k]);
  clv_heap_free[k] = blk;
}

static __attribute__((unused)) uint8_t *clv_hrealloc(uint8_t *p, uint64_t size) {
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost) || cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used)
    CLV_HEAP_OOM();
  if (!p) {
    clv_heap_used += cost;
#ifdef CLV_HEAP_ARENAS
    if (CLV_ARENA_OPEN) return clv_arena_alloc(size, cost, 0);
#endif
    return clv_wblock(size, 16u, 0);
  }
#ifdef CLV_HEAP_ARENAS
  if (clv_arena_owns(p)) {
    clv_heap_used += cost;
    return clv_arena_realloc(p, size, cost);
  }
#endif
  unsigned k = clv_u32_ld(p - 16);
  uint32_t off = clv_u32_ld(p - 12);
  uint64_t old;
  __builtin_memcpy(&old, p - 8, 8);
  uint8_t *blk = p - off;
  clv_heap_used = clv_heap_used + cost - clv_heap_cost(old);
  uint64_t cap = ((uint64_t)1 << k) - (uint64_t)off;
  if (size <= cap) {
    __builtin_memcpy(p - 8, &size, 8);
    if (size > old) CLV_POISON(p + old, size - old);
    return p;
  }
  uint32_t preserve_align = off > 16u ? off : 16u;
  uint8_t *n = clv_wblock(size, preserve_align, 0);
  if (old && size) __builtin_memcpy(n, p, (size_t)(old < size ? old : size));
  clv_ptr_st(blk + 16, clv_heap_free[k]);
  clv_heap_free[k] = blk;
  return n;
}

#ifdef CLV_HEAP_ARENAS
static uint8_t *clv_arena_chunk_new(uint64_t n) { return clv_wblock(n, 16u, 0); }
static void clv_arena_chunk_del(uint8_t *c) {
  unsigned k = clv_u32_ld(c - 16);
  uint8_t *blk = c - clv_u32_ld(c - 12);
  clv_ptr_st(blk + 16, clv_heap_free[k]);
  clv_heap_free[k] = blk;
}
static void clv_heap_uncharge(uint64_t c) { clv_heap_used -= c; }
#endif

static __attribute__((unused)) void clv_heap_reset(void) {
  for (unsigned k = 0; k < 32; k++) clv_heap_free[k] = 0;
  clv_heap_top = clv_heap_start;
  clv_heap_used = 0;
}

#else

#if defined(CLV_HEAP_HOST)
#if !defined(__wasm32__)
#error "Clever: --heap=host is for wasm32 (the Substrate allocator imports)"
#endif
__attribute__((import_module("env"), import_name("ext_allocator_malloc_version_1")))
extern uint32_t clv_host_malloc(uint32_t size);
__attribute__((import_module("env"), import_name("ext_allocator_free_version_1")))
extern void clv_host_free(uint32_t ptr);
/* `n` bytes from the host: zero-filled when `zero` */
static inline uint8_t *clv_raw_alloc(uint64_t n, int zero) {
  if (n > UINT32_MAX) return 0;
  uint8_t *p = (uint8_t *)(uintptr_t)clv_host_malloc((uint32_t)n);
  if (p && zero) __builtin_memset(p, 0, (size_t)n);
  return p;
}
static inline void clv_raw_free(uint8_t *p) { clv_host_free((uint32_t)(uintptr_t)p); }
/* `n` bytes holding the first `keep` of `p` (freed): no realloc import, so a copy */
static inline uint8_t *clv_raw_realloc(uint8_t *p, uint64_t keep, uint64_t n) {
  uint8_t *q = clv_raw_alloc(n, 0);
  if (!q) return 0;
  if (keep) __builtin_memcpy(q, p, (size_t)keep);
  clv_raw_free(p);
  return q;
}
static inline __attribute__((unused)) void clv_heap_lock(void) {}
static inline __attribute__((unused)) void clv_heap_unlock(void) {}
#else
#include <stdlib.h>
static inline uint8_t *clv_raw_alloc(uint64_t n, int zero) {
  if (n > (uint64_t)SIZE_MAX) return 0;
  return (uint8_t *)(zero ? calloc(1, (size_t)n) : malloc((size_t)n));
}
static inline void clv_raw_free(uint8_t *p) { free(p); }
static inline uint8_t *clv_raw_realloc(uint8_t *p, uint64_t keep, uint64_t n) {
  (void)keep;
  if (n > (uint64_t)SIZE_MAX) return 0;
  return (uint8_t *)realloc(p, (size_t)n);
}
static int clv_heap_lock_word;
static inline __attribute__((unused)) void clv_heap_lock(void) {
  while (__atomic_exchange_n(&clv_heap_lock_word, 1, __ATOMIC_ACQUIRE) != 0) {
    while (__atomic_load_n(&clv_heap_lock_word, __ATOMIC_RELAXED) != 0) {
#if defined(__aarch64__)
      __asm__ __volatile__("yield");
#elif defined(__x86_64__) || defined(__i386__)
      __asm__ __volatile__("pause");
#endif
    }
  }
}
static inline __attribute__((unused)) void clv_heap_unlock(void) {
  __atomic_store_n(&clv_heap_lock_word, 0, __ATOMIC_RELEASE);
}
#endif

/* The live blocks: a doubly linked list through the 32-byte prefix right before p:
 * {size, prev, next, meta = (align << 32) | offset_from_raw}. */
static uint8_t *clv_heap_live;

static inline uint8_t *clv_blk_get(uint8_t *b, unsigned k) {
  uint64_t v;
  __builtin_memcpy(&v, b + 8 * k, 8);
  return (uint8_t *)(uintptr_t)v;
}
static inline void clv_blk_set(uint8_t *b, unsigned k, uint8_t *p) {
  uint64_t v = (uint64_t)(uintptr_t)p;
  __builtin_memcpy(b + 8 * k, &v, 8);
}
static inline uint64_t clv_host_pack_meta(uint32_t align, uint32_t off) {
  return ((uint64_t)align << 32) | (uint64_t)off;
}

static inline uint8_t *clv_host_alloc_raw(uint64_t size, uint32_t align, int zero, uint8_t **hdr_out) {
  uint32_t a = clv_norm_align(align);
  if (!a) __builtin_trap();
  uint64_t pad = a > 16u ? (uint64_t)(a - 1u) : 0u;
  if (size > UINT64_MAX - 32u - pad) __builtin_trap();
  uint8_t *raw = clv_raw_alloc(size + 32u + pad, zero);
  if (!raw) __builtin_trap();  /* a real allocation failure below the limit: undersized host */
  uintptr_t base = (uintptr_t)raw + 32u;
  uintptr_t aligned = a > 16u ? ((base + (uintptr_t)pad) & ~(uintptr_t)pad) : base;
  uint8_t *p = (uint8_t *)aligned;
  uint8_t *hdr = p - 32;
  uint32_t off = (uint32_t)(aligned - (uintptr_t)raw);
  uint64_t meta = clv_host_pack_meta(a, off);
  __builtin_memcpy(hdr, &size, 8);
  __builtin_memcpy(hdr + 24, &meta, 8);
  *hdr_out = hdr;
  return p;
}

static inline void clv_host_link_locked(uint8_t *hdr) {
  clv_blk_set(hdr, 1, 0);
  clv_blk_set(hdr, 2, clv_heap_live);
  if (clv_heap_live) clv_blk_set(clv_heap_live, 1, hdr);
  clv_heap_live = hdr;
}

static inline void clv_host_unlink_locked(uint8_t *hdr) {
  uint8_t *prev = clv_blk_get(hdr, 1), *next = clv_blk_get(hdr, 2);
  if (prev) clv_blk_set(prev, 2, next); else clv_heap_live = next;
  if (next) clv_blk_set(next, 1, prev);
}

static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost)) CLV_HEAP_OOM();
  clv_heap_lock();
  if (cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used) {
    clv_heap_unlock();
    CLV_HEAP_OOM();
  }
  clv_heap_used += cost;
  clv_heap_unlock();
#ifdef CLV_HEAP_ARENAS
  if (CLV_ARENA_OPEN) return clv_arena_alloc(size, cost, 1);
#endif
  uint8_t *hdr;
  uint8_t *p = clv_host_alloc_raw(size, align, 1, &hdr);
  clv_heap_lock();
  clv_host_link_locked(hdr);
  clv_heap_unlock();
  return p;
}

static __attribute__((unused)) void clv_hfree(uint8_t *p) {
  if (!p) return;
#ifdef CLV_HEAP_ARENAS
  if (clv_arena_owns(p)) return;
#endif
  uint8_t *hdr = p - 32;
  uint64_t size, meta;
  __builtin_memcpy(&size, hdr, 8);
  __builtin_memcpy(&meta, hdr + 24, 8);
  uint32_t off = (uint32_t)meta;
  clv_heap_lock();
  clv_heap_used -= clv_heap_cost(size);
  clv_host_unlink_locked(hdr);
  clv_heap_unlock();
  clv_raw_free(p - off);
}

static __attribute__((unused)) uint8_t *clv_hrealloc(uint8_t *p, uint64_t size) {
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost)) CLV_HEAP_OOM();
  if (!p) {
    clv_heap_lock();
    if (cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used) {
      clv_heap_unlock();
      CLV_HEAP_OOM();
    }
    clv_heap_used += cost;
    clv_heap_unlock();
#ifdef CLV_HEAP_ARENAS
    if (CLV_ARENA_OPEN) return clv_arena_alloc(size, cost, 0);
#endif
    uint8_t *hdr;
    uint8_t *np = clv_host_alloc_raw(size, 16u, 0, &hdr);
    clv_heap_lock();
    clv_host_link_locked(hdr);
    clv_heap_unlock();
    CLV_POISON(np, size);
    return np;
  }
#ifdef CLV_HEAP_ARENAS
  if (clv_arena_owns(p)) {
    clv_heap_lock();
    if (cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used) {
      clv_heap_unlock();
      CLV_HEAP_OOM();
    }
    clv_heap_used += cost;
    clv_heap_unlock();
    return clv_arena_realloc(p, size, cost);
  }
#endif
  uint8_t *hdr = p - 32;
  uint64_t old, meta;
  __builtin_memcpy(&old, hdr, 8);
  __builtin_memcpy(&meta, hdr + 24, 8);
  uint32_t off = (uint32_t)meta;
  uint32_t align = (uint32_t)(meta >> 32);
  clv_heap_lock();
  if (cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used) {
    clv_heap_unlock();
    CLV_HEAP_OOM();
  }
  clv_heap_used = clv_heap_used + cost - clv_heap_cost(old);
  clv_host_unlink_locked(hdr);
  clv_heap_unlock();

  if (align > 16u || off != 32u) {
    uint8_t *nhdr;
    uint8_t *np = clv_host_alloc_raw(size, align > 16u ? align : 16u, 0, &nhdr);
    if (old && size) __builtin_memcpy(np, p, (size_t)(old < size ? old : size));
    clv_raw_free(p - off);
    clv_heap_lock();
    clv_host_link_locked(nhdr);
    clv_heap_unlock();
    if (size > old) CLV_POISON(np + old, size - old);
    return np;
  }
  if (size > UINT64_MAX - 32u) __builtin_trap();
  uint8_t *nr = clv_raw_realloc(hdr, (old < size ? old : size) + 32u, size + 32u);
  if (!nr) __builtin_trap();
  uint64_t new_meta = clv_host_pack_meta(16u, 32u);
  __builtin_memcpy(nr, &size, 8);
  __builtin_memcpy(nr + 24, &new_meta, 8);
  clv_heap_lock();
  clv_host_link_locked(nr);
  clv_heap_unlock();
  if (size > old) CLV_POISON(nr + 32 + old, size - old);
  return nr + 32;
}

#ifdef CLV_HEAP_ARENAS
static uint8_t *clv_arena_chunk_new(uint64_t n) {
  uint8_t *c = clv_raw_alloc(n, 0);
  if (!c) __builtin_trap();  /* a real allocation failure below the limit: undersized host */
  return c;
}
static void clv_arena_chunk_del(uint8_t *c) { clv_raw_free(c); }
static void clv_heap_uncharge(uint64_t c) {
  clv_heap_lock();
  clv_heap_used -= c;
  clv_heap_unlock();
}
#endif

static __attribute__((unused)) void clv_heap_reset(void) {
  clv_heap_lock();
  uint8_t *b = clv_heap_live;
  clv_heap_live = 0;
  clv_heap_used = 0;
  clv_heap_unlock();
  while (b) {
    uint8_t *next = clv_blk_get(b, 2);
    uint64_t meta;
    __builtin_memcpy(&meta, b + 24, 8);
    uint32_t off = (uint32_t)meta;
    clv_raw_free((b + 32) - off);
    b = next;
  }
}

#endif
