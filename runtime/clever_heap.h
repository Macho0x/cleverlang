/* Clever heap runtime (SPEC-v3 §2.4, §2.5): the primitives `Inst.halloc`, `Inst.hfree`
 * and `Inst.hrealloc`. Everything else about heap values (reference counts, copy-on-write,
 * growth, drops) is ordinary code that Lower generates, so this file is all a backend needs.
 *
 * The C backend prints this file into every translation unit that allocates, after
 * `#define CLV_HEAP_LIMIT <bytes>` (the program's `@limits(heap = ..)`, default 64 MiB).
 *
 * Accounting. `clv_heap_used` is the abstract `heapUsed` of SPEC-v3 §2.4: a block of `s`
 * bytes costs `alignUp(s, 16) + 16`, whatever the real allocator spends. An allocation that
 * would take it above CLV_HEAP_LIMIT is the trap `out of memory` (`__builtin_trap()`), at
 * exactly the allocation where the interpreter traps. A real allocation failure below the
 * limit is a runtime abort (an undersized host), never a trap.
 *
 * Native: blocks of up to 512 bytes (with align <= 16) come from size-class slabs (below);
 * larger blocks, over-aligned blocks (align > 16), and every block of a unit whose tasks
 * run on several threads, from calloc/malloc/realloc/free with a 16-byte prefix right
 * before the returned pointer (size + offset/alignment metadata for accounting, alignment
 * preservation on realloc, and freeing). wasm32 (freestanding): size-class free lists
 * (powers of two from 32 bytes) over a region that starts at the end of linear memory at
 * the first allocation and grows with `memory.grow`, so buffers a host placed above
 * `__heap_base` before calling in are never reused. Blocks are at least 16-byte aligned
 * (and aligned to `align` when `align > 16`); `clv_halloc`'s are zero-filled.
 *
 * `clv_hrealloc(p, size)` is `Inst.hrealloc` (SPEC-v3 §2.4, "Uninitialized capacity"): a
 * block of `size` bytes holding the first min(size, old size) bytes of `p`, the other bytes
 * unspecified (never cleared), and `p` released; `p = 0` gives a fresh block whose bytes are
 * all unspecified (malloc). The limit check is `halloc`'s with the old block still counted,
 * so it traps exactly where `halloc(size)` then `hfree(p)` would; then the counter moves by
 * cost(size) - cost(old). Native: `realloc` for a standard malloc'd block (or, for growth
 * to 1 MiB or more once a block that large was freed, malloc + copy + free: see
 * clv_hrealloc); over-aligned blocks preserve their alignment; a slab block stays where it
 * is while the size keeps its class, else moves (copy) to the right one. wasm32: a block
 * stays where it is while it fits its power of two.
 *
 * Arenas (SPEC-v3 §2.6). With CLV_HEAP_ARENAS, runtime/clever_arena.h is printed before this
 * file: while an arena is open `halloc` (and `hrealloc` of nothing) takes its block from the
 * innermost arena after counting it as usual, `hfree` of an arena block does nothing, and
 * `hrealloc` of one asks the arena (counted with nothing refunded). This file supplies the
 * arena's hooks: chunks from malloc (native) or the free lists (wasm32), and the uncount.
 *
 * Poison. With `-DCLEVER_HEAP_POISON` every unspecified byte is 0xA5 instead (fresh,
 * reused and grown regions of `hrealloc`, and the slack of a zero-filled slab block past
 * its requested size, which a growth within the class hands out): tests/run.sh runs the
 * heap and std programs so against the interpreter (whose unspecified bytes are zero), so
 * any reader of memory that nothing wrote shows up as a difference.
 */
#ifndef CLV_HEAP_LIMIT
#define CLV_HEAP_LIMIT (UINT64_C(64) << 20)
#endif

#ifdef CLEVER_HEAP_POISON
#define CLV_POISON(p, n) do { size_t clv_pn_ = (size_t)(n); if (clv_pn_ != 0) __builtin_memset((p), 0xA5, clv_pn_); } while (0)
#else
#define CLV_POISON(p, n) ((void)0)
#endif
/* the bytes of a zero-filled slab block past its requested size: unspecified (a later
 * `hrealloc` within the class hands them out), so poisoned too */
#define CLV_POISON_SLACK(b, size, cls) CLV_POISON((b) + (size), (cls) - (size))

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

/* Compute cost(s) without uint64_t wraparound; returns 0 if cost overflows or exceeds CLV_HEAP_LIMIT. */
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

#if defined(__wasm32__)

static uintptr_t clv_heap_top, clv_heap_end;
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
      clv_heap_top = clv_heap_end = (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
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
    /* fresh memory: zero */
    blk = (uint8_t *)clv_heap_top;
    clv_heap_top += need;
    if (!zero) CLV_POISON(blk + 16, need - 16u);
  }
  uintptr_t base = (uintptr_t)blk + 16u;
  uintptr_t aligned = a > 16u ? ((base + (uintptr_t)(a - 1u)) & ~(uintptr_t)(a - 1u)) : base;
  uint8_t *p = (uint8_t *)aligned;
  uint32_t off = (uint32_t)(aligned - (uintptr_t)blk);
  /* 16-byte prefix right before p: {size class k (4B), offset from blk (4B), requested size (8B)} */
  clv_u32_st(p - 16, k);
  clv_u32_st(p - 12, off);
  __builtin_memcpy(p - 8, &size, 8);
  return p;
}

static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost) || cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used)
    __builtin_trap();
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
    __builtin_trap();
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

#else

#include <stdlib.h>

/* 1 once a trap was the heap limit's (`out of memory`): an executable's trap report says so
 * (runtime/clever_io.c). Weak: one variable however many units include this header. */
__attribute__((weak)) volatile int clv_trap_reason;
static __attribute__((noinline, cold, noreturn, unused)) void clv_heap_abort(void) {
  clv_trap_reason = 1;
  __builtin_trap();
}

/* A module whose suspend tasks run on several threads (SPEC-v3 §10.9 C5; the C backend
 * defines CLV_HEAP_TASKS for it, CLEVER_SIM turns it off) counts with atomic operations:
 * the check and the addition are one compare-and-swap, so the limit holds; which
 * allocation of which task crosses it then depends on the schedule (§10.2). */
#if defined(CLV_HEAP_TASKS) && !defined(CLEVER_SIM) && !defined(CLEVER_RT_SEQUENTIAL)
#define CLV_HEAP_ATOMIC 1
#endif

/* Slabs (SPEC-v3 §2.4, "Allocators"). A block of 1 to 512 bytes (with align <= 16) is in
 * class c = (size - 1) / 16 and takes exactly 16 (c + 1) bytes: no prefix, since the class
 * gives the accounting at free (cost(size) = 16 (c + 1) + 16 for every size of the class).
 * A class activates its slab lazily after CLV_SLAB_WARM allocations (earlier small blocks
 * use calloc/malloc and grow in place with realloc), so short-lived programs and growing
 * buffers that pass through small sizes once never pay mmap/mprotect/page-fault startup
 * overhead. Once any class warms up, the unit reserves (PROT_NONE, no backing store) one
 * span of 2^k >= CLV_HEAP_LIMIT bytes per class, so a block's class is its offset in the
 * reservation shifted right by k; a class never needs more than its span, since its live
 * blocks cost more than they take and the class reuses its freed blocks first. Each warm
 * class bumps through its span, made readable and writable 1 MiB at a time, and keeps its
 * freed blocks on a list threaded through their first word; a reused block is zeroed again
 * (by `halloc`). Early calloc/malloc blocks lie outside [clv_slab_base, clv_slab_base +
 * clv_slab_size) and coexist safely with slab blocks of the same class. Not with tasks on
 * several threads (CLV_HEAP_ATOMIC: the lists are not shared), nor under AddressSanitizer
 * or MemorySanitizer (calloc's blocks keep their redzones and checks), nor when the
 * reservation fails or would exceed 2^44 bytes (a heap limit above 512 GiB) or the host
 * has no anonymous mmap: then every block comes from calloc. The slabs never return memory
 * to the system; the accounting is unchanged. */
#if defined(__SANITIZE_ADDRESS__)
#define CLV_HEAP_NO_SLABS 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(memory_sanitizer)
#define CLV_HEAP_NO_SLABS 1
#endif
#endif
#if !defined(CLV_HEAP_ATOMIC) && !defined(CLV_HEAP_NO_SLABS) && defined(__has_include)
#if __has_include(<sys/mman.h>)
#include <sys/mman.h>
#if defined(MAP_ANON) || defined(MAP_ANONYMOUS)
#define CLV_HEAP_SLABS 1
#endif
#endif
#endif

/* Per-thread small-block freelist cache for multi-core suspend tasks (CLV_HEAP_ATOMIC):
 * caches up to CLV_TCACHE_MAX freed blocks per 16-byte class (16..256 B) in TLS so hot
 * coroutine frames and actor messages avoid calloc/free and global clv_heap_used CAS.
 * Cached blocks remain charged against clv_heap_used (conservative) and are flushed on OOM. */
#if defined(CLV_HEAP_ATOMIC) && !defined(CLV_HEAP_NO_SLABS) && !defined(CLEVER_HEAP_POISON)
#define CLV_HEAP_TCACHE 1
#define CLV_TCACHE_CLASSES 16u
#define CLV_TCACHE_MAX 32u
#define CLV_HEAP_CREDIT_BATCH UINT64_C(16384)
#define CLV_HEAP_CREDIT_MAX   UINT64_C(32768)
static _Thread_local uint8_t *clv_tcache_head[CLV_TCACHE_CLASSES];
static _Thread_local uint8_t clv_tcache_cnt[CLV_TCACHE_CLASSES];
static _Thread_local uint64_t clv_heap_credit;

static __attribute__((noinline, unused)) void clv_tcache_flush(void) {
  uint64_t refund = clv_heap_credit;
  clv_heap_credit = 0;
  for (unsigned c = 0; c < CLV_TCACHE_CLASSES; c++) {
    uint8_t *p = clv_tcache_head[c];
    clv_tcache_head[c] = 0;
    clv_tcache_cnt[c] = 0;
    uint64_t sz = (uint64_t)(c + 1u) * 16u;
    uint64_t bc = clv_heap_cost(sz);
    while (p) {
      uint8_t *next = clv_ptr_ld(p);
      refund += bc;
      free(p - 16);
      p = next;
    }
  }
  if (refund) __atomic_fetch_sub(&clv_heap_used, refund, __ATOMIC_RELAXED);
}
#endif

#ifdef CLV_HEAP_SLABS
#ifndef MAP_ANON
#define MAP_ANON MAP_ANONYMOUS
#endif
#ifndef MAP_NORESERVE
#define MAP_NORESERVE 0
#endif
#define CLV_SLAB_CLASSES 32u
#define CLV_SLAB_STEP ((uint64_t)1 << 20)
#define CLV_SLAB_WARM 32u
static uint8_t *clv_slab_base;   /* the reservation: CLV_SLAB_CLASSES spans of 2^shift */
static uint64_t clv_slab_size;   /* its size; 0 until reserved (or when unavailable) */
static unsigned clv_slab_shift;
static int clv_slab_tried;
static uint8_t *clv_slab_top[CLV_SLAB_CLASSES], *clv_slab_lim[CLV_SLAB_CLASSES];
static uint8_t *clv_slab_free[CLV_SLAB_CLASSES];
static uint8_t clv_slab_warm[CLV_SLAB_CLASSES];

/* The bump pointer of class c reached its mapped limit: stay on calloc/malloc until class c
 * has seen CLV_SLAB_WARM allocations, then reserve on first use, map the next step, and
 * take a block; 0 means calloc/malloc instead. */
static __attribute__((noinline)) uint8_t *clv_slab_refill(unsigned c) {
  if (clv_slab_warm[c] < CLV_SLAB_WARM) {
    clv_slab_warm[c]++;
    return 0;
  }
  if (!clv_slab_tried) {
    clv_slab_tried = 1;
    unsigned sh = 20;
    while (sh <= 39 && ((uint64_t)1 << sh) < (uint64_t)CLV_HEAP_LIMIT) sh++;
    if (sh <= 39 && sizeof(size_t) >= 8) {
      void *m = mmap(0, (size_t)CLV_SLAB_CLASSES << sh, PROT_NONE,
                     MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
      if (m != MAP_FAILED) {
        clv_slab_base = (uint8_t *)m;
        clv_slab_shift = sh;
        clv_slab_size = (uint64_t)CLV_SLAB_CLASSES << sh;
        for (unsigned k = 0; k < CLV_SLAB_CLASSES; k++)
          clv_slab_top[k] = clv_slab_lim[k] = clv_slab_base + ((uint64_t)k << sh);
      }
    }
  }
  if (clv_slab_size == 0) return 0;
  uint64_t need = (uint64_t)(c + 1) * 16u;
  uint8_t *end = clv_slab_base + ((uint64_t)(c + 1) << clv_slab_shift);
  uint64_t step = (uint64_t)((uintptr_t)end - (uintptr_t)clv_slab_lim[c]);
  if (step > CLV_SLAB_STEP) step = CLV_SLAB_STEP;
  if ((uint64_t)((uintptr_t)(clv_slab_lim[c] + step) - (uintptr_t)clv_slab_top[c]) < need)
    return 0;
  if (mprotect(clv_slab_lim[c], (size_t)step, PROT_READ | PROT_WRITE) != 0) return 0;
  clv_slab_lim[c] += step;
  uint8_t *b = clv_slab_top[c];
  clv_slab_top[c] = b + need;
  return b;
}
#endif

/* Count a block costing `cost` bytes in place of one that cost `refund` (0: none): the trap
 * `out of memory` when the counter plus cost exceeds the limit (the old block still
 * counted), else counter += cost - refund. The caller checked cost <= CLV_HEAP_LIMIT. */
static inline __attribute__((unused)) void clv_heap_charge_cost(uint64_t cost, uint64_t refund) {
#ifdef CLV_HEAP_ATOMIC
#ifdef CLV_HEAP_TCACHE
  /* Fast thread-local byte-credit reserve when heap limit is >= 1 MiB: avoids hammering
   * global clv_heap_used CAS on every allocation while keeping total live memory strictly
   * bounded by CLV_HEAP_LIMIT (credit is already charged against clv_heap_used). */
  if ((uint64_t)CLV_HEAP_LIMIT >= (UINT64_C(1) << 20)) {
    if (cost <= clv_heap_credit) {
      clv_heap_credit -= cost;
      clv_heap_credit += refund;
      if (clv_heap_credit > CLV_HEAP_CREDIT_MAX) {
        uint64_t ret = clv_heap_credit - CLV_HEAP_CREDIT_BATCH;
        clv_heap_credit = CLV_HEAP_CREDIT_BATCH;
        __atomic_fetch_sub(&clv_heap_used, ret, __ATOMIC_RELAXED);
      }
      return;
    }
    if (cost <= CLV_HEAP_CREDIT_BATCH) {
      uint64_t topup = CLV_HEAP_CREDIT_BATCH;
      uint64_t old = __atomic_load_n(&clv_heap_used, __ATOMIC_RELAXED);
      while (topup <= (uint64_t)CLV_HEAP_LIMIT - old) {
        if (__atomic_compare_exchange_n(&clv_heap_used, &old, old + topup, 1,
                                        __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {
          clv_heap_credit += topup - cost + refund;
          return;
        }
      }
    }
  }
#endif
  int flushed = 0;
  uint64_t old = __atomic_load_n(&clv_heap_used, __ATOMIC_RELAXED);
  do {
    if (cost > (uint64_t)CLV_HEAP_LIMIT - old) {
#ifdef CLV_HEAP_TCACHE
      if (!flushed) {
        flushed = 1;
        clv_tcache_flush();
        old = __atomic_load_n(&clv_heap_used, __ATOMIC_RELAXED);
        continue;
      }
#endif
      clv_heap_abort();
    }
  } while (!__atomic_compare_exchange_n(&clv_heap_used, &old,
                                        old + cost - refund, 1,
                                        __ATOMIC_RELAXED, __ATOMIC_RELAXED));
  (void)flushed;
#else
  if (cost > (uint64_t)CLV_HEAP_LIMIT - clv_heap_used) clv_heap_abort();
  clv_heap_used = clv_heap_used + cost - refund;
#endif
}

static inline __attribute__((unused)) uint64_t clv_heap_pack_meta(uint32_t align, uint32_t off) {
  return ((uint64_t)align << 32) | (uint64_t)off;
}

/* A block of `size` bytes aligned to `align` (counted by the caller): zero-filled when
 * `zero`, else unspecified. */
static inline __attribute__((unused)) uint8_t *clv_hblock(uint64_t size, uint32_t align, int zero) {
  uint32_t a = clv_norm_align(align);
  if (!a) abort();
#ifdef CLV_HEAP_SLABS
  if (a <= 16u && size - 1u < 16u * CLV_SLAB_CLASSES) {
    unsigned c = (unsigned)((size - 1u) >> 4);
    uint8_t *b = clv_slab_free[c];
    if (b) {
      clv_slab_free[c] = clv_ptr_ld(b);
      if (zero) {
        __builtin_memset(b, 0, (size_t)(c + 1) * 16u);
        CLV_POISON_SLACK(b, size, (c + 1) * 16u);
      } else CLV_POISON(b, (size_t)(c + 1) * 16u);
      return b;
    }
    /* a block the bump pointer has not passed yet is fresh mapped memory: zero */
    b = clv_slab_top[c];
    if ((uint64_t)((uintptr_t)clv_slab_lim[c] - (uintptr_t)b) >= (uint64_t)(c + 1) * 16u) {
      clv_slab_top[c] = b + (c + 1) * 16u;
      if (!zero) CLV_POISON(b, (size_t)(c + 1) * 16u);
      else CLV_POISON_SLACK(b, size, (c + 1) * 16u);
      return b;
    }
    b = clv_slab_refill(c);
    if (b) {
      if (!zero) CLV_POISON(b, (size_t)(c + 1) * 16u);
      else CLV_POISON_SLACK(b, size, (c + 1) * 16u);
      return b;
    }
  }
#endif
  if (a <= 16u) {
    if (size > (uint64_t)SIZE_MAX - 16u) abort();
    uint8_t *raw = (uint8_t *)(zero ? calloc(1, (size_t)size + 16u) : malloc((size_t)size + 16u));
    if (!raw) abort();
    uint64_t meta = clv_heap_pack_meta(16u, 16u);
    __builtin_memcpy(raw, &size, 8);
    __builtin_memcpy(raw + 8, &meta, 8);
    if (!zero) CLV_POISON(raw + 16, size);
    return raw + 16;
  }
  uint64_t pad = (uint64_t)(a - 1u);
  if (size > (uint64_t)SIZE_MAX - 16u - pad) abort();
  size_t total = (size_t)(size + 16u + pad);
  uint8_t *raw = (uint8_t *)(zero ? calloc(1, total) : malloc(total));
  if (!raw) abort();
  uintptr_t base = (uintptr_t)raw + 16u;
  uintptr_t aligned = (base + (uintptr_t)pad) & ~(uintptr_t)pad;
  uint8_t *p = (uint8_t *)aligned;
  uint32_t off = (uint32_t)(aligned - (uintptr_t)raw);
  uint64_t meta = clv_heap_pack_meta(a, off);
  __builtin_memcpy(p - 16, &size, 8);
  __builtin_memcpy(p - 8, &meta, 8);
  if (!zero) CLV_POISON(p, size);
  return p;
}

static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
#ifdef CLV_HEAP_TCACHE
  uint32_t a = clv_norm_align(align);
#ifdef CLV_HEAP_ARENAS
  if (!CLV_ARENA_OPEN && a <= 16u && size >= 1u && size <= 16u * CLV_TCACHE_CLASSES) {
#else
  if (a <= 16u && size >= 1u && size <= 16u * CLV_TCACHE_CLASSES) {
#endif
    unsigned c = (unsigned)((size - 1u) >> 4);
    uint8_t *p = clv_tcache_head[c];
    if (p) {
      clv_tcache_head[c] = clv_ptr_ld(p);
      clv_tcache_cnt[c]--;
      __builtin_memset(p, 0, (size_t)(c + 1u) * 16u);
      return p;
    }
    uint64_t rsize = (uint64_t)(c + 1u) * 16u;
    uint64_t cost;
    if (!clv_heap_cost_checked(rsize, &cost)) clv_heap_abort();
    clv_heap_charge_cost(cost, 0);
    return clv_hblock(rsize, 16u, 1);
  }
#endif
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost)) clv_heap_abort();
  clv_heap_charge_cost(cost, 0);
#ifdef CLV_HEAP_ARENAS
  if (CLV_ARENA_OPEN) return clv_arena_alloc(size, cost, 1);
#endif
  return clv_hblock(size, align, 1);
}

/* The largest malloc'd block freed so far, once it is CLV_BIG_COPY bytes or more: growth up
 * to that size copies instead of calling realloc (clv_hrealloc). */
#define CLV_BIG_COPY (UINT64_C(1) << 20)
static uint64_t clv_big_freed;

static __attribute__((unused)) void clv_hfree(uint8_t *p) {
  if (!p) return;
#ifdef CLV_HEAP_SLABS
  uint64_t off_slab = (uint64_t)((uintptr_t)p - (uintptr_t)clv_slab_base);
  if (off_slab < clv_slab_size) {
    unsigned c = (unsigned)(off_slab >> clv_slab_shift);
    clv_heap_used -= (uint64_t)(c + 1) * 16u + 16u;
    clv_ptr_st(p, clv_slab_free[c]);
    clv_slab_free[c] = p;
    return;
  }
#endif
#ifdef CLV_HEAP_ARENAS
  if (clv_arena_owns(p)) return;
#endif
  uint64_t size, meta;
  __builtin_memcpy(&size, p - 16, 8);
  __builtin_memcpy(&meta, p - 8, 8);
  uint32_t off = (uint32_t)meta;
#ifdef CLV_HEAP_TCACHE
  uint32_t align = (uint32_t)(meta >> 32);
  if (align == 16u && off == 16u && size >= 16u && size <= 16u * CLV_TCACHE_CLASSES && (size & 15u) == 0) {
    unsigned c = (unsigned)((size >> 4) - 1u);
    if (clv_tcache_cnt[c] < CLV_TCACHE_MAX) {
      clv_ptr_st(p, clv_tcache_head[c]);
      clv_tcache_head[c] = p;
      clv_tcache_cnt[c]++;
      return;
    }
  }
#endif
#ifdef CLV_HEAP_ATOMIC
  uint64_t fcost = clv_heap_cost(size);
#ifdef CLV_HEAP_TCACHE
  if ((uint64_t)CLV_HEAP_LIMIT >= (UINT64_C(1) << 20) && fcost <= CLV_HEAP_CREDIT_BATCH) {
    clv_heap_credit += fcost;
    if (clv_heap_credit > CLV_HEAP_CREDIT_MAX) {
      uint64_t ret = clv_heap_credit - CLV_HEAP_CREDIT_BATCH;
      clv_heap_credit = CLV_HEAP_CREDIT_BATCH;
      __atomic_fetch_sub(&clv_heap_used, ret, __ATOMIC_RELAXED);
    }
  } else {
    __atomic_fetch_sub(&clv_heap_used, fcost, __ATOMIC_RELAXED);
  }
#else
  __atomic_fetch_sub(&clv_heap_used, fcost, __ATOMIC_RELAXED);
#endif
#else
  clv_heap_used -= clv_heap_cost(size);
#endif
  free(p - off);
  if (size >= CLV_BIG_COPY && size > __atomic_load_n(&clv_big_freed, __ATOMIC_RELAXED))
    __atomic_store_n(&clv_big_freed, size, __ATOMIC_RELAXED);
}

/* `Inst.hrealloc` (the comment at the top). */
static __attribute__((unused)) uint8_t *clv_hrealloc(uint8_t *p, uint64_t size) {
  uint64_t cost;
  if (!clv_heap_cost_checked(size, &cost)) clv_heap_abort();
  if (!p) {
    clv_heap_charge_cost(cost, 0);
#ifdef CLV_HEAP_ARENAS
    if (CLV_ARENA_OPEN) return clv_arena_alloc(size, cost, 0);
#endif
    return clv_hblock(size, 16u, 0);
  }
#ifdef CLV_HEAP_SLABS
  uint64_t off_slab = (uint64_t)((uintptr_t)p - (uintptr_t)clv_slab_base);
  if (off_slab < clv_slab_size) {
    unsigned c = (unsigned)(off_slab >> clv_slab_shift);
    uint64_t have = (uint64_t)(c + 1) * 16u;
    clv_heap_charge_cost(cost, have + 16u);
    /* the same class: the block has the room already (all sizes of a class cost the same) */
    if (size - 1u < 16u * CLV_SLAB_CLASSES && (unsigned)((size - 1u) >> 4) == c) return p;
    uint8_t *n = clv_hblock(size, 16u, 0);
    if (have && size) __builtin_memcpy(n, p, (size_t)(have < size ? have : size));
    clv_ptr_st(p, clv_slab_free[c]);
    clv_slab_free[c] = p;
    return n;
  }
#endif
#ifdef CLV_HEAP_ARENAS
  if (clv_arena_owns(p)) {
    clv_heap_charge_cost(cost, 0);
    return clv_arena_realloc(p, size, cost);
  }
#endif
  uint64_t old, meta;
  __builtin_memcpy(&old, p - 16, 8);
  __builtin_memcpy(&meta, p - 8, 8);
  uint32_t off = (uint32_t)meta;
  uint32_t align = (uint32_t)(meta >> 32);
  clv_heap_charge_cost(cost, clv_heap_cost(old));
  if (align > 16u || off != 16u) {
    uint8_t *n = clv_hblock(size, align > 16u ? align : 16u, 0);
    if (old && size) __builtin_memcpy(n, p, (size_t)(old < size ? old : size));
    free(p - off);
    if (size > old) CLV_POISON(n + old, size - old);
    return n;
  }
  if (size > (uint64_t)SIZE_MAX - 16u) abort();
  /* Large growth. realloc extends a block in place where it can (no copy), but on macOS
   * the extension is fresh pages, each a zero-fill fault; malloc hands out a freed block of
   * the size whose pages are still mapped. So: realloc until this process has freed a block
   * at least this large, then malloc and copy (docs/perf/HASHMAP.md, "Buf growth"). */
  uint8_t *raw;
  if (size > old && size >= CLV_BIG_COPY &&
      size <= __atomic_load_n(&clv_big_freed, __ATOMIC_RELAXED)) {
    raw = (uint8_t *)malloc((size_t)size + 16u);
    if (raw) {
      __builtin_memcpy(raw, p - 16, (size_t)old + 16u);
      free(p - 16);
    }
  } else raw = (uint8_t *)realloc(p - 16, (size_t)size + 16u);
  if (!raw) abort();
  uint64_t new_meta = clv_heap_pack_meta(16u, 16u);
  __builtin_memcpy(raw, &size, 8);
  __builtin_memcpy(raw + 8, &new_meta, 8);
  if (size > old) CLV_POISON(raw + 16 + old, size - old);
  return raw + 16;
}
#ifdef CLV_HEAP_ARENAS
static uint8_t *clv_arena_chunk_new(uint64_t n) {
  if (n > (uint64_t)SIZE_MAX) abort();
  uint8_t *c = (uint8_t *)malloc((size_t)n);
  if (!c) abort();
  return c;
}
static void clv_arena_chunk_del(uint8_t *c) { free(c); }
static void clv_heap_uncharge(uint64_t c) {
#ifdef CLV_HEAP_ATOMIC
  __atomic_fetch_sub(&clv_heap_used, c, __ATOMIC_RELAXED);
#else
  clv_heap_used -= c;
#endif
}
#endif
#endif
