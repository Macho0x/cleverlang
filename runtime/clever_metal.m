/* Clever Metal runtime: see clever_metal.h and docs/spec/SPEC-v1.md §10.5.
 *
 * One command queue for the process; one compiled pipeline per kernel, created on the
 * first launch under a lock. A launch wraps or copies the chunk buffers, encodes one
 * `dispatchThreads` per batch of at most CLV_BATCH indices (the grid is 32-bit), commits
 * and waits. Environment: CLEVER_METAL_VERBOSE=1 prints one line per launch on stderr;
 * CLEVER_METAL_TPG=N sets the threads per threadgroup (default: the SIMD width).
 */
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <mach/mach_time.h>
#include <os/lock.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "clever_metal.h"

#define CLV_BATCH (UINT64_C(1) << 30)

static id<MTLDevice> g_dev;
static id<MTLCommandQueue> g_queue;
static id<MTLBuffer> g_empty;   /* bound for a capture of no bytes */
static os_unfair_lock g_lock = OS_UNFAIR_LOCK_INIT;
static clv_metal_stats g_stats;
static int g_verbose;
static size_t g_page;
/* threads per threadgroup (CLEVER_METAL_TPG; 0, the default, is the SIMD width; capped
 * per pipeline) */
static NSUInteger g_tpg = 0;

static double now_s(void) {
  static mach_timebase_info_data_t tb;
  static dispatch_once_t once;
  dispatch_once(&once, ^{
    mach_timebase_info(&tb);
  });
  return (double)mach_absolute_time() * (double)tb.numer / (double)tb.denom * 1e-9;
}

static int round_up_page(size_t bytes, size_t page, size_t *out) {
  if (page == 0) return 0;
  if (bytes == 0) {
    *out = page;
    return 1;
  }
  if (bytes > SIZE_MAX - (page - 1)) return 0;
  *out = ((bytes + page - 1) / page) * page;
  return 1;
}

__attribute__((noreturn, format(printf, 1, 2)))
static void die(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  fputs("clever: par(gpu): ", stderr);
  vfprintf(stderr, fmt, ap);
  fputc('\n', stderr);
  va_end(ap);
  abort();
}

/* The device, or nil. Called with g_lock held. */
static id<MTLDevice> device_locked(void) {
  static int tried;
  if (!tried) {
    tried = 1;
    g_page = (size_t)getpagesize();
    const char *v = getenv("CLEVER_METAL_VERBOSE");
    g_verbose = v && *v && strcmp(v, "0") != 0;
    const char *tp = getenv("CLEVER_METAL_TPG");
    if (tp && atoi(tp) > 0) g_tpg = (NSUInteger)atoi(tp);
    const char *off = getenv("CLEVER_METAL_DISABLE");   /* for testing the no-device path */
    if (!(off && *off && strcmp(off, "0") != 0)) {
      g_dev = MTLCreateSystemDefaultDevice();
      if (g_dev) g_queue = [g_dev newCommandQueue];
    }
  }
  return g_dev;
}

int clv_metal_available(void) {
  os_unfair_lock_lock(&g_lock);
  int ok = device_locked() != nil;
  os_unfair_lock_unlock(&g_lock);
  return ok;
}

/* Memory from clv_metal_alloc keeps its GPU mapping for its whole life: the buffer is
 * wrapped once, here, and a launch whose chunk or capture lies inside it binds that buffer
 * at an offset. Wrapping memory at every launch costs the GPU a fresh mapping of every page
 * (measured: about 1 ms per launch for 128 MiB); the registry is safe because the memory
 * cannot be unmapped while it is registered (clv_metal_free removes it first). */
#define CLV_REG_MAX 64
static struct { uintptr_t base; size_t len; void *buf; } g_reg[CLV_REG_MAX];

void *clv_metal_alloc(size_t bytes) {
  size_t page = (size_t)getpagesize();
  size_t n;
  if (!round_up_page(bytes, page, &n)) return NULL;
  void *p = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
  if (p == MAP_FAILED) return NULL;
  os_unfair_lock_lock(&g_lock);
  if (device_locked()) {
    for (int i = 0; i < CLV_REG_MAX; i++) {
      if (g_reg[i].buf) continue;
      id<MTLBuffer> b = [g_dev newBufferWithBytesNoCopy:p length:n
                                                options:MTLResourceStorageModeShared
                                            deallocator:nil];
      if (b) { g_reg[i].base = (uintptr_t)p; g_reg[i].len = n; g_reg[i].buf = (void *)CFBridgingRetain(b); }
      break;
    }
  }
  os_unfair_lock_unlock(&g_lock);
  return p;
}

void clv_metal_free(void *p, size_t bytes) {
  if (!p) return;
  size_t page = (size_t)getpagesize();
  size_t n;
  if (!round_up_page(bytes, page, &n)) return;
  os_unfair_lock_lock(&g_lock);
  for (int i = 0; i < CLV_REG_MAX; i++)
    if (g_reg[i].buf && g_reg[i].base == (uintptr_t)p) {
      CFBridgingRelease(g_reg[i].buf);
      g_reg[i].buf = NULL;
    }
  os_unfair_lock_unlock(&g_lock);
  munmap(p, n);
}

/* The registered buffer holding [p, p + len) and the offset of p in it, or nil. Called with
 * g_lock held. */
static id<MTLBuffer> registered_locked(const void *p, uint64_t len, NSUInteger *off) {
  uintptr_t a = (uintptr_t)p;
  for (int i = 0; i < CLV_REG_MAX; i++)
    if (g_reg[i].buf && a >= g_reg[i].base && a - g_reg[i].base <= g_reg[i].len &&
        len <= g_reg[i].len - (a - g_reg[i].base) && (a - g_reg[i].base) % 8 == 0) {
      *off = (NSUInteger)(a - g_reg[i].base);
      return (__bridge id<MTLBuffer>)g_reg[i].buf;
    }
  return nil;
}

void clv_metal_get_stats(clv_metal_stats *out) {
  os_unfair_lock_lock(&g_lock);
  *out = g_stats;
  os_unfair_lock_unlock(&g_lock);
}

void clv_metal_reset_stats(void) {
  os_unfair_lock_lock(&g_lock);
  memset(&g_stats, 0, sizeof g_stats);
  os_unfair_lock_unlock(&g_lock);
}

/* The compiled pipeline of `k` (cached in k->state). Called with g_lock held. */
static id<MTLComputePipelineState> pipeline_locked(clv_metal_kernel *k) {
  if (k->state) return (__bridge id<MTLComputePipelineState>)k->state;
  double t0 = now_s();
  NSError *err = nil;
  id<MTLLibrary> lib;
  if (k->lib_len > 0) {
    /* compiled ahead of time by `clever metal` (SPEC-v3 §5.3) */
    dispatch_data_t d = dispatch_data_create(k->lib, (size_t)k->lib_len, NULL,
                                             DISPATCH_DATA_DESTRUCTOR_DEFAULT);
    lib = [g_dev newLibraryWithData:d error:&err];
  } else {
    /* `clever metal --msl-source`: compiled here, with fast math off (SPEC-v3 §5.7) */
    MTLCompileOptions *opts = [MTLCompileOptions new];
    if (@available(macOS 15.0, *)) {
      opts.mathMode = MTLMathModeSafe;
    } else {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
      opts.fastMathEnabled = NO;
#pragma clang diagnostic pop
    }
    lib = [g_dev newLibraryWithSource:[NSString stringWithUTF8String:k->source]
                              options:opts
                                error:&err];
  }
  if (!lib) die("kernel %s does not compile (a compiler bug): %s", k->name,
                err ? err.localizedDescription.UTF8String : "unknown error");
  id<MTLFunction> fn = [lib newFunctionWithName:[NSString stringWithUTF8String:k->name]];
  if (!fn) die("kernel %s is missing from its library (a compiler bug)", k->name);
  id<MTLComputePipelineState> ps = [g_dev newComputePipelineStateWithFunction:fn error:&err];
  if (!ps) die("no pipeline for kernel %s: %s", k->name,
               err ? err.localizedDescription.UTF8String : "unknown error");
  k->state = (void *)CFBridgingRetain(ps);
  double dt = now_s() - t0;
  g_stats.compile_s += dt;
  if (g_verbose) fprintf(stderr, "clever metal: compiled %s in %.1f ms\n", k->name, dt * 1e3);
  return ps;
}

void clv_metal_launch(clv_metal_kernel *k, uint64_t count,
                      const clv_metal_buf *bufs, uint32_t nbufs,
                      uint64_t *caps, uint32_t ncaps) {
  if (count == 0) return;
  @autoreleasepool {
    os_unfair_lock_lock(&g_lock);
    if (!device_locked()) {
      os_unfair_lock_unlock(&g_lock);
      die("no Metal device on this machine (kernel %s); there is no CPU fallback for "
          "`par(gpu) for` in a `clever metal` build", k->name);
    }
    id<MTLComputePipelineState> ps = pipeline_locked(k);
    os_unfair_lock_unlock(&g_lock);

    double t0 = now_s();
    uint64_t copied = 0, shared = 0;
    if (ncaps == 0 || !caps)
      die("kernel %s: missing capture buffer", k->name);
    if ((uint64_t)ncaps > 4096u / 8u)
      die("kernel %s: captures (%u words, %llu bytes) exceed Metal 4096-byte setBytes limit",
          k->name, ncaps, (unsigned long long)ncaps * 8ull);
    NSMutableArray<id<MTLBuffer>> *mb = [NSMutableArray arrayWithCapacity:nbufs];
    NSUInteger *moff = nbufs ? calloc(nbufs, sizeof *moff) : NULL;
    int *is_copy = nbufs ? calloc(nbufs, sizeof *is_copy) : NULL;
    if (nbufs && (!moff || !is_copy)) {
      free(moff);
      free(is_copy);
      die("kernel %s: out of host memory for %u buffers", k->name, nbufs);
    }
    for (uint32_t j = 0; j < nbufs; j++) {
      uint64_t len;
      if (bufs[j].stride == 0)
        len = bufs[j].bytes;      /* captured read-only memory (SPEC-v3 §5.3) */
      else if (__builtin_mul_overflow(count, bufs[j].stride, &len)) {
        free(moff);
        free(is_copy);
        die("kernel %s: buffer %u is larger than the address space", k->name, j);
      }
      moff[j] = 0;
      os_unfair_lock_lock(&g_lock);
      if (len == 0) {
        /* an empty capture: its pointer may be NULL or one past a mapping, so it is not read */
        if (!g_empty) g_empty = [g_dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
        id<MTLBuffer> none = g_empty;
        os_unfair_lock_unlock(&g_lock);
        if (!none) {
          free(moff);
          free(is_copy);
          die("kernel %s: cannot create the empty buffer", k->name);
        }
        [mb addObject:none];
        continue;
      }
      id<MTLBuffer> buf = registered_locked(bufs[j].ptr, len, &moff[j]);
      os_unfair_lock_unlock(&g_lock);
      if (buf) {
        is_copy[j] = 0;
        shared += len;
      } else if (((uintptr_t)bufs[j].ptr & (g_page - 1)) == 0) {
        size_t whole;
        if (len <= (uint64_t)SIZE_MAX && round_up_page((size_t)len, g_page, &whole)) {
          buf = [g_dev newBufferWithBytesNoCopy:bufs[j].ptr
                                         length:whole
                                        options:MTLResourceStorageModeShared
                                    deallocator:nil];
          if (buf) {
            is_copy[j] = 0;
            shared += len;
          }
        }
      }
      if (!buf) {
        if (len <= (uint64_t)SIZE_MAX)
          buf = [g_dev newBufferWithBytes:bufs[j].ptr
                                   length:(NSUInteger)len
                                  options:MTLResourceStorageModeShared];
        is_copy[j] = 1;
        copied += len;
      }
      if (!buf) {
        free(moff);
        free(is_copy);
        die("kernel %s: cannot create a %llu-byte buffer", k->name,
            (unsigned long long)len);
      }
      [mb addObject:buf];
    }
    id<MTLBuffer> trap = [g_dev newBufferWithLength:16 options:MTLResourceStorageModeShared];
    if (!trap) {
      free(moff);
      free(is_copy);
      die("kernel %s: cannot create the trap buffer", k->name);
    }
    memset(trap.contents, 0, 16);

    id<MTLCommandBuffer> cb = [g_queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
    [enc setComputePipelineState:ps];
    for (uint32_t j = 0; j < nbufs; j++) [enc setBuffer:mb[j] offset:moff[j] atIndex:j];
    [enc setBuffer:trap offset:0 atIndex:nbufs + 1];
    /* threadgroups of CLEVER_METAL_TPG threads (a multiple of the SIMD width, at most what
     * the pipeline allows), by default one SIMD group: threads are independent, and
     * measured on Poseidon2 one SIMD group per threadgroup is the fastest */
    NSUInteger width = ps.threadExecutionWidth, tpg = g_tpg ? g_tpg : width;
    if (tpg > ps.maxTotalThreadsPerThreadgroup) tpg = ps.maxTotalThreadsPerThreadgroup;
    tpg = tpg / width * width;
    if (tpg == 0) tpg = width;
    for (uint64_t lo = 0; lo < count; lo += CLV_BATCH) {
      uint64_t n = count - lo < CLV_BATCH ? count - lo : CLV_BATCH;
      caps[0] = lo;
      [enc setBytes:caps length:(NSUInteger)ncaps * 8 atIndex:nbufs];
      [enc dispatchThreads:MTLSizeMake((NSUInteger)n, 1, 1)
          threadsPerThreadgroup:MTLSizeMake(n < tpg ? (NSUInteger)n : tpg, 1, 1)];
    }
    [enc endEncoding];
    double t1 = now_s();
    [cb commit];
    [cb waitUntilCompleted];
    double t2 = now_s();
    if (cb.status != MTLCommandBufferStatusCompleted) {
      free(moff);
      free(is_copy);
      die("kernel %s failed on the GPU: %s", k->name,
          cb.error ? cb.error.localizedDescription.UTF8String : "unknown error");
    }
    int trapped = *(uint32_t *)trap.contents != 0;
    if (!trapped)
      for (uint32_t j = 0; j < nbufs; j++)
        if (is_copy[j] && bufs[j].writable)
          memcpy(bufs[j].ptr, mb[j].contents, (size_t)(count * bufs[j].stride));
    free(moff);
    free(is_copy);
    double t3 = now_s();

    os_unfair_lock_lock(&g_lock);
    g_stats.launches += 1;
    g_stats.copied_bytes += copied;
    g_stats.shared_bytes += shared;
    g_stats.wrap_s += t1 - t0;
    g_stats.gpu_s += t2 - t1;
    g_stats.copyback_s += t3 - t2;
    os_unfair_lock_unlock(&g_lock);
    if (g_verbose)
      fprintf(stderr, "clever metal: %s count=%llu shared=%lluB copied=%lluB "
              "setup=%.3fms gpu=%.3fms copyback=%.3fms%s\n", k->name,
              (unsigned long long)count, (unsigned long long)shared,
              (unsigned long long)copied, (t1 - t0) * 1e3, (t2 - t1) * 1e3, (t3 - t2) * 1e3,
              trapped ? " TRAP" : "");
    /* a Clever trap: the same signal as __builtin_trap() anywhere else */
    if (trapped) __builtin_trap();
  }
}
