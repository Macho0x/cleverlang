/* Clever CUDA runtime: see clever_cuda.h.
 *
 * Uses the CUDA Driver API (<cuda.h>) and NVRTC (<nvrtc.h>) to compile embedded CUDA C++
 * kernels on demand (cached per kernel) and launch them on the active NVIDIA GPU.
 *
 * Environment variables:
 *   CLEVER_CUDA_VERBOSE=1   print one line per compile and launch on stderr
 *   CLEVER_CUDA_PROFILE=1   wait for every launch and print each kernel's launches and GPU
 *                           time at exit (CUDA events around the launch: the kernel's run,
 *                           not the host's launch cost; queued launches lose their overlap)
 *   CLEVER_CUDA_TPB=N       threads per block (default 256, clamped to kernel/device max); a
 *                           launch too small to give every SM a block gets smaller blocks
 *   CLEVER_CUDA_DEVICE=N    CUDA device ordinal (default 0)
 *   CLEVER_CUDA_DISABLE=1   disable CUDA (for testing the no-device abort path)
 *   CLEVER_CUDA_PDL=0       launch without programmatic dependent launch (see launch_kernel)
 */
#define _POSIX_C_SOURCE 200809L
#include <cuda.h>
#include <nvrtc.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "clever_cuda.h"

#define CLV_BATCH (UINT64_C(1) << 30)
#define CLV_BUF_POOL_MAX 64
#define CLV_STAGE_BYTES ((size_t)8 << 20)
#define CLV_CAPS_MAX 256

typedef struct {
  CUmodule mod;
  CUfunction fn;
  int pdl;         /* compiled with CLV_PDL: launched with programmatic dependent launch */
  int max_tpb;
  const char *name;
  uint64_t launches;   /* CLEVER_CUDA_PROFILE */
  double seconds;
} clv_cuda_compiled;

typedef struct {
  CUdeviceptr ptr;
  size_t cap;
} clv_dev_slot;

/* A device buffer: [lo, hi) of managed memory. */
typedef struct {
  uintptr_t lo, hi;
} clv_resident;

static pthread_mutex_t g_lock = PTHREAD_MUTEX_INITIALIZER;
static int g_init_tried = 0;
static int g_available = 0;
static CUdevice g_dev = 0;
static CUcontext g_ctx = NULL;
static CUstream g_stream = NULL;
static int g_cc_major = 0;
static int g_cc_minor = 0;
static char g_dev_name[256] = "";
static int g_verbose = 0;
static int g_profile = 0;
static CUevent g_ev_start = NULL, g_ev_end = NULL;   /* CLEVER_CUDA_PROFILE */
static int g_tpb = 256;
static int g_sms = 0;   /* streaming multiprocessors */
static int g_pdl = 0;   /* launches carry the programmatic stream serialization attribute */
static clv_cuda_stats g_stats;

/* Device buffers, sorted by address, and whether launches are queued since the last wait. */
static clv_resident *g_res = NULL;
static size_t g_nres = 0, g_capres = 0;
static int g_pending = 0;

/* A launch recorded between clv_cuda_graph_begin and clv_cuda_graph_end. Every parameter of
 * a Clever kernel is 8 bytes: buffer pointers, captured scalars, the trap flag, base, count. */
typedef struct {
  CUfunction fn;
  int pdl;
  unsigned int grid, block;
  uint32_t nparams;
  uint64_t *params;
} clv_launch_rec;

struct clv_cuda_graph {
  CUgraph graph;
  CUgraphExec exec;
  clv_launch_rec *recs;
  size_t n;
};

static int g_recording = 0;
static clv_launch_rec *g_recs = NULL;
static size_t g_nrecs = 0, g_caprecs = 0;

/* Launch fn on stream st; with `pdl` (a kernel compiled with CLV_PDL, on sm_90 and later,
 * unless CLEVER_CUDA_PDL=0) with programmatic dependent launch: the launch may begin while the
 * previous kernel in the stream finishes. Memory effects keep stream order because such a
 * kernel starts with `griddepcontrol.launch_dependents` (the next launch may begin once all of
 * its blocks have started) and `griddepcontrol.wait` (no memory access before the kernels ahead
 * of it have finished and their writes are visible), and has no `__restrict__` pointers, whose
 * non-coherent loads could be moved above the wait (Clever/Backend/Cuda.lean, `pdlEntry`). It
 * only overlaps a launch's start with the tail of the one before. Recorded in a graph, the
 * dependency becomes a programmatic edge. */
static CUresult launch_kernel(CUfunction fn, int pdl, unsigned int grid, unsigned int block,
                              CUstream st, void **kparams) {
  if (!pdl) return cuLaunchKernel(fn, grid, 1, 1, block, 1, 1, 0, st, kparams, NULL);
  CUlaunchAttribute attr;
  memset(&attr, 0, sizeof attr);
  attr.id = CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION;
  attr.value.programmaticStreamSerializationAllowed = 1;
  CUlaunchConfig cfg;
  memset(&cfg, 0, sizeof cfg);
  cfg.gridDimX = grid;
  cfg.gridDimY = 1;
  cfg.gridDimZ = 1;
  cfg.blockDimX = block;
  cfg.blockDimY = 1;
  cfg.blockDimZ = 1;
  cfg.hStream = st;
  cfg.attrs = &attr;
  cfg.numAttrs = 1;
  return cuLaunchKernelEx(&cfg, fn, kparams, NULL);
}

/* Reusable device buffer pool (avoids cuMemAlloc/cuMemFree churn on repeated launches). */
static clv_dev_slot g_pool[CLV_BUF_POOL_MAX];
static CUdeviceptr g_trap_dev = 0;

/* Pinned host allocations created by clv_cuda_alloc, in no order. */
static void **g_pinned = NULL;
static size_t g_npinned = 0, g_cappinned = 0;

/* Pinned memory that clv_cuda_device_write copies through: queued copies read it until the
 * next wait on the stream, which empties it. */
static unsigned char *g_stage = NULL;
static size_t g_stage_used = 0;

/* Compiled kernels, for the CLEVER_CUDA_PROFILE report. */
#define CLV_KERNELS_MAX 256
static clv_cuda_compiled *g_kernels[CLV_KERNELS_MAX];
static int g_nkernels = 0;

static int by_seconds(const void *a, const void *b) {
  double x = (*(clv_cuda_compiled *const *)a)->seconds, y = (*(clv_cuda_compiled *const *)b)->seconds;
  return x < y ? 1 : x > y ? -1 : 0;
}

static void profile_report(void) {
  double total = 0;
  for (int i = 0; i < g_nkernels; i++) total += g_kernels[i]->seconds;
  qsort(g_kernels, (size_t)g_nkernels, sizeof g_kernels[0], by_seconds);
  fprintf(stderr, "clever cuda profile: %d kernels, %.3f ms on the GPU\n", g_nkernels, total * 1e3);
  for (int i = 0; i < g_nkernels; i++) {
    const clv_cuda_compiled *c = g_kernels[i];
    if (c->launches == 0) continue;
    fprintf(stderr, "  %6.2f%%  %10.3f ms  %8llu launches  %8.2f us/launch  %s\n",
            total > 0 ? 100.0 * c->seconds / total : 0.0, c->seconds * 1e3,
            (unsigned long long)c->launches, c->seconds * 1e6 / (double)c->launches, c->name);
  }
}

static double now_s(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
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

static const char *cu_err_str(CUresult r) {
  const char *s = NULL;
  if (cuGetErrorString(r, &s) == CUDA_SUCCESS && s) return s;
  return "unknown CUDA error";
}

#define CU_CHECK(expr, what)                                                     \
  do {                                                                           \
    CUresult _r = (expr);                                                        \
    if (_r != CUDA_SUCCESS) die("%s failed: %s (%d)", (what), cu_err_str(_r), (int)_r); \
  } while (0)

/* Wait for everything queued on the runtime's stream. Called with g_lock held. */
static void wait_locked(const char *what) {
  CU_CHECK(cuStreamSynchronize(g_stream), what);
  g_stage_used = 0;
}

/* Make the runtime's context current: it is a property of the calling thread, and any thread
 * may call the runtime. Called with g_lock held. */
static void bind_locked(void) {
  if (g_ctx) CU_CHECK(cuCtxSetCurrent(g_ctx), "cuCtxSetCurrent");
}

/* Initialize CUDA device & primary context once. Called with g_lock held. */
static int init_locked(void) {
  if (g_init_tried) {
    if (g_available) bind_locked();
    return g_available;
  }
  g_init_tried = 1;

  const char *v = getenv("CLEVER_CUDA_VERBOSE");
  g_verbose = v && *v && strcmp(v, "0") != 0;

  const char *pr = getenv("CLEVER_CUDA_PROFILE");
  g_profile = pr && *pr && strcmp(pr, "0") != 0;
  if (g_profile) atexit(profile_report);

  const char *tp = getenv("CLEVER_CUDA_TPB");
  if (tp && atoi(tp) > 0) g_tpb = atoi(tp);

  const char *off = getenv("CLEVER_CUDA_DISABLE");
  if (off && *off && strcmp(off, "0") != 0) return 0;

  if (cuInit(0) != CUDA_SUCCESS) return 0;
  int count = 0;
  if (cuDeviceGetCount(&count) != CUDA_SUCCESS || count <= 0) return 0;

  int ord = 0;
  const char *dev_env = getenv("CLEVER_CUDA_DEVICE");
  if (dev_env && *dev_env) {
    int d = atoi(dev_env);
    if (d >= 0 && d < count) ord = d;
  }

  if (cuDeviceGet(&g_dev, ord) != CUDA_SUCCESS) return 0;
  if (cuDevicePrimaryCtxRetain(&g_ctx, g_dev) != CUDA_SUCCESS) return 0;
  if (cuCtxSetCurrent(g_ctx) != CUDA_SUCCESS) return 0;
  if (cuStreamCreate(&g_stream, CU_STREAM_NON_BLOCKING) != CUDA_SUCCESS) g_stream = NULL;

  cuDeviceGetAttribute(&g_cc_major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, g_dev);
  cuDeviceGetAttribute(&g_cc_minor, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, g_dev);
  cuDeviceGetAttribute(&g_sms, CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, g_dev);
  cuDeviceGetName(g_dev_name, (int)sizeof g_dev_name, g_dev);
  const char *pdl = getenv("CLEVER_CUDA_PDL");
  g_pdl = g_cc_major >= 9 && !(pdl && strcmp(pdl, "0") == 0);

  if (cuMemAlloc(&g_trap_dev, 16) != CUDA_SUCCESS) return 0;
  /* A wait may come before the first launch (clv_cuda_device_write queues work too). */
  if (cuMemsetD32Async(g_trap_dev, 0u, 4, g_stream) != CUDA_SUCCESS ||
      cuStreamSynchronize(g_stream) != CUDA_SUCCESS)
    return 0;
  if (g_profile && (cuEventCreate(&g_ev_start, CU_EVENT_DEFAULT) != CUDA_SUCCESS ||
                    cuEventCreate(&g_ev_end, CU_EVENT_DEFAULT) != CUDA_SUCCESS))
    die("CLEVER_CUDA_PROFILE: cuEventCreate failed");

  g_available = 1;
  if (g_verbose) {
    int drv_ver = 0, nvrtc_maj = 0, nvrtc_min = 0;
    cuDriverGetVersion(&drv_ver);
    nvrtcVersion(&nvrtc_maj, &nvrtc_min);
    fprintf(stderr, "clever cuda: device %d = %s (sm_%d%d), driver=%d.%d, nvrtc=%d.%d\n",
            ord, g_dev_name, g_cc_major, g_cc_minor,
            drv_ver / 1000, (drv_ver % 1000) / 10, nvrtc_maj, nvrtc_min);
  }
  return 1;
}

int clv_cuda_available(void) {
  pthread_mutex_lock(&g_lock);
  int ok = init_locked();
  pthread_mutex_unlock(&g_lock);
  return ok;
}

void *clv_cuda_alloc(size_t bytes) {
  size_t n = bytes ? bytes : 1;
  pthread_mutex_lock(&g_lock);
  if (init_locked()) {
    /* room in the table first: an allocation it does not list would reach free() */
    if (g_npinned == g_cappinned) {
      size_t cap = g_cappinned ? 2 * g_cappinned : 64;
      void **t = realloc(g_pinned, cap * sizeof *t);
      if (t) {
        g_pinned = t;
        g_cappinned = cap;
      }
    }
    void *p = NULL;
    if (g_npinned < g_cappinned && cuMemAllocHost(&p, n) == CUDA_SUCCESS && p) {
      memset(p, 0, n);
      g_pinned[g_npinned++] = p;
      pthread_mutex_unlock(&g_lock);
      return p;
    }
  }
  pthread_mutex_unlock(&g_lock);
  return calloc(1, n);
}

void clv_cuda_free(void *p, size_t bytes) {
  (void)bytes;
  if (!p) return;
  pthread_mutex_lock(&g_lock);
  for (size_t i = g_npinned; i-- > 0;) {
    if (g_pinned[i] == p) {
      g_pinned[i] = g_pinned[--g_npinned];
      bind_locked();
      cuMemFreeHost(p);
      pthread_mutex_unlock(&g_lock);
      return;
    }
  }
  pthread_mutex_unlock(&g_lock);
  free(p);
}

/* Is [p, p + len) inside one device buffer? Called with g_lock held. */
static int resident_locked(const void *p, uint64_t len) {
  uintptr_t a = (uintptr_t)p;
  size_t lo = 0, hi = g_nres;
  while (lo < hi) {
    size_t mid = lo + (hi - lo) / 2;
    if (g_res[mid].lo <= a) lo = mid + 1;
    else hi = mid;
  }
  return lo > 0 && a < g_res[lo - 1].hi && len <= g_res[lo - 1].hi - a;
}

/* Wait for the queued launches; their trap flag (0 if none is queued). Called with g_lock
 * held. */
static uint32_t sync_locked(void) {
  if (!g_pending) return 0;
  double t0 = now_s();
  bind_locked();
  wait_locked("cuStreamSynchronize");
  uint32_t trap = 0;
  CU_CHECK(cuMemcpyDtoH(&trap, g_trap_dev, sizeof trap), "cuMemcpyDtoH(trap)");
  g_pending = 0;
  g_stats.gpu_s += now_s() - t0;
  return trap;
}

void clv_cuda_sync(void) {
  pthread_mutex_lock(&g_lock);
  uint32_t trap = sync_locked();
  pthread_mutex_unlock(&g_lock);
  /* A Clever trap: the same signal as __builtin_trap() anywhere else. */
  if (trap != 0) __builtin_trap();
}

/* Prefetch [d, d + n) to the device on the runtime's stream. Called with g_lock held. */
static void prefetch_locked(CUdeviceptr d, size_t n) {
#if CUDA_VERSION >= 12020
  CUmemLocation loc = { CU_MEM_LOCATION_TYPE_DEVICE, (int)g_dev };
  CU_CHECK(cuMemPrefetchAsync_v2(d, n, loc, 0, g_stream), "cuMemPrefetchAsync");
#else
  CU_CHECK(cuMemPrefetchAsync(d, n, g_dev, g_stream), "cuMemPrefetchAsync");
#endif
}

void *clv_cuda_device_alloc(size_t bytes) {
  size_t n = bytes ? bytes : 16;
  pthread_mutex_lock(&g_lock);
  if (!init_locked()) {
    pthread_mutex_unlock(&g_lock);
    die("no CUDA device on this machine (clv_cuda_device_alloc)");
  }
  CUdeviceptr d = 0;
  CU_CHECK(cuMemAllocManaged(&d, n, CU_MEM_ATTACH_GLOBAL), "cuMemAllocManaged");
#if CUDA_VERSION >= 12020
  CUmemLocation loc = { CU_MEM_LOCATION_TYPE_DEVICE, (int)g_dev };
  CU_CHECK(cuMemAdvise_v2(d, n, CU_MEM_ADVISE_SET_PREFERRED_LOCATION, loc), "cuMemAdvise");
#else
  CU_CHECK(cuMemAdvise(d, n, CU_MEM_ADVISE_SET_PREFERRED_LOCATION, g_dev), "cuMemAdvise");
#endif
  /* zeroed on the device, so the pages start there */
  CU_CHECK(cuMemsetD8Async(d, 0, n, g_stream), "cuMemsetD8Async");
  wait_locked("cuStreamSynchronize(alloc)");
  if (g_nres == g_capres) {
    size_t cap = g_capres ? 2 * g_capres : 64;
    clv_resident *r = realloc(g_res, cap * sizeof *r);
    if (!r) die("out of host memory for the device buffer table");
    g_res = r;
    g_capres = cap;
  }
  size_t i = g_nres;
  while (i > 0 && g_res[i - 1].lo > (uintptr_t)d) {
    g_res[i] = g_res[i - 1];
    i--;
  }
  g_res[i].lo = (uintptr_t)d;
  g_res[i].hi = (uintptr_t)d + n;
  g_nres++;
  pthread_mutex_unlock(&g_lock);
  return (void *)(uintptr_t)d;
}

void clv_cuda_device_prefetch(const void *p, size_t bytes) {
  if (!p || bytes == 0) return;
  pthread_mutex_lock(&g_lock);
  if (!resident_locked(p, bytes)) {
    pthread_mutex_unlock(&g_lock);
    die("clv_cuda_device_prefetch: %zu bytes at %p are not inside one device buffer", bytes, p);
  }
  bind_locked();
  prefetch_locked((CUdeviceptr)(uintptr_t)p, bytes);
  pthread_mutex_unlock(&g_lock);
}

void clv_cuda_device_free(void *p) {
  if (!p) return;
  pthread_mutex_lock(&g_lock);
  uint32_t trap = sync_locked();
  size_t i = 0;
  while (i < g_nres && g_res[i].lo != (uintptr_t)p) i++;
  if (i == g_nres) {
    pthread_mutex_unlock(&g_lock);
    die("clv_cuda_device_free: %p is not a device buffer", p);
  }
  for (; i + 1 < g_nres; i++) g_res[i] = g_res[i + 1];
  g_nres--;
  bind_locked();
  CU_CHECK(cuMemFree((CUdeviceptr)(uintptr_t)p), "cuMemFree");
  pthread_mutex_unlock(&g_lock);
  if (trap != 0) __builtin_trap();
}

void clv_cuda_device_write(void *dst, const void *src, size_t bytes) {
  if (bytes == 0) return;
  pthread_mutex_lock(&g_lock);
  if (g_recording) {
    pthread_mutex_unlock(&g_lock);
    die("clv_cuda_device_write while recording a graph (the graph would not repeat it)");
  }
  if (!resident_locked(dst, bytes)) {
    pthread_mutex_unlock(&g_lock);
    die("clv_cuda_device_write: %zu bytes at %p are not inside one device buffer", bytes, dst);
  }
  bind_locked();
  /* A queued copy may read page-locked memory (clv_cuda_alloc, or the host's own) long after
   * this returns, so it reads the runtime's copy of `src`; one too large for that is waited
   * for instead. */
  if (!g_stage && bytes <= CLV_STAGE_BYTES) {
    void *stage = NULL;
    if (cuMemAllocHost(&stage, CLV_STAGE_BYTES) == CUDA_SUCCESS) g_stage = stage;
  }
  int staged = g_stage && bytes <= CLV_STAGE_BYTES;
  if (staged) {
    if (bytes > CLV_STAGE_BYTES - g_stage_used) wait_locked("cuStreamSynchronize(write)");
    memcpy(g_stage + g_stage_used, src, bytes);
    src = g_stage + g_stage_used;
    g_stage_used += bytes;
  }
  CU_CHECK(cuMemcpyHtoDAsync((CUdeviceptr)(uintptr_t)dst, src, bytes, g_stream), "cuMemcpyHtoDAsync");
  if (!staged) wait_locked("cuStreamSynchronize(write)");
  g_pending = 1;
  pthread_mutex_unlock(&g_lock);
}

/* ---- launch graphs ------------------------------------------------------------------------ */

/* Record a launch: its function, grid and the values of its np 8-byte parameters. Called with
 * g_lock held. */
static void record_locked(CUfunction fn, int pdl, unsigned int grid, unsigned int block,
                          void **kparams, uint32_t np) {
  if (g_nrecs == g_caprecs) {
    size_t cap = g_caprecs ? 2 * g_caprecs : 512;
    clv_launch_rec *r = realloc(g_recs, cap * sizeof *r);
    if (!r) die("clv_cuda_graph: out of memory");
    g_recs = r;
    g_caprecs = cap;
  }
  uint64_t *ps = malloc((size_t)np * sizeof *ps + 1);
  if (!ps) die("clv_cuda_graph: out of memory");
  for (uint32_t j = 0; j < np; j++) memcpy(&ps[j], kparams[j], sizeof *ps);
  g_recs[g_nrecs++] = (clv_launch_rec){ fn, pdl, grid, block, np, ps };
}

void clv_cuda_graph_begin(void) {
  pthread_mutex_lock(&g_lock);
  if (!init_locked()) {
    pthread_mutex_unlock(&g_lock);
    die("clv_cuda_graph_begin: no CUDA device");
  }
  if (g_recording) {
    pthread_mutex_unlock(&g_lock);
    die("clv_cuda_graph_begin: already recording");
  }
  g_recording = 1;
  g_recs = NULL;
  g_nrecs = g_caprecs = 0;
  pthread_mutex_unlock(&g_lock);
}

clv_cuda_graph *clv_cuda_graph_end(void) {
  pthread_mutex_lock(&g_lock);
  if (!g_recording) {
    pthread_mutex_unlock(&g_lock);
    die("clv_cuda_graph_end without clv_cuda_graph_begin");
  }
  g_recording = 0;
  bind_locked();
  clv_cuda_graph *g = calloc(1, sizeof *g);
  if (!g) die("clv_cuda_graph: out of memory");
  g->recs = g_recs;
  g->n = g_nrecs;
  g_recs = NULL;
  g_nrecs = g_caprecs = 0;
  /* the recorded launches again, into a capturing stream: nothing runs, the graph records */
  CUstream cs;
  CU_CHECK(cuStreamCreate(&cs, CU_STREAM_NON_BLOCKING), "cuStreamCreate");
  CU_CHECK(cuStreamBeginCapture(cs, CU_STREAM_CAPTURE_MODE_RELAXED), "cuStreamBeginCapture");
  void *kp[CLV_BUF_POOL_MAX + CLV_CAPS_MAX + 3];
  for (size_t i = 0; i < g->n; i++) {
    const clv_launch_rec *r = &g->recs[i];
    for (uint32_t j = 0; j < r->nparams; j++) kp[j] = (void *)&r->params[j];
    CU_CHECK(launch_kernel(r->fn, r->pdl, r->grid, r->block, cs, kp), "cuLaunchKernel (capture)");
  }
  CU_CHECK(cuStreamEndCapture(cs, &g->graph), "cuStreamEndCapture");
  CU_CHECK(cuGraphInstantiate(&g->exec, g->graph, 0), "cuGraphInstantiate");
  CU_CHECK(cuStreamDestroy(cs), "cuStreamDestroy");
  pthread_mutex_unlock(&g_lock);
  return g;
}

void clv_cuda_graph_launch(const clv_cuda_graph *g) {
  pthread_mutex_lock(&g_lock);
  if (g_recording) {
    pthread_mutex_unlock(&g_lock);
    die("clv_cuda_graph_launch while recording a graph");
  }
  bind_locked();
  CU_CHECK(cuGraphLaunch(g->exec, g_stream), "cuGraphLaunch");
  g_pending = 1;
  g_stats.launches += g->n;
  pthread_mutex_unlock(&g_lock);
}

int clv_cuda_graph_same(const clv_cuda_graph *a, const clv_cuda_graph *b) {
  if (a->n != b->n) return 0;
  for (size_t i = 0; i < a->n; i++) {
    const clv_launch_rec *x = &a->recs[i], *y = &b->recs[i];
    if (x->fn != y->fn || x->grid != y->grid || x->block != y->block || x->nparams != y->nparams ||
        memcmp(x->params, y->params, (size_t)x->nparams * sizeof *x->params) != 0)
      return 0;
  }
  return 1;
}

uint64_t clv_cuda_graph_launches(const clv_cuda_graph *g) { return g->n; }

void clv_cuda_graph_free(clv_cuda_graph *g) {
  if (!g) return;
  clv_cuda_sync();
  pthread_mutex_lock(&g_lock);
  bind_locked();
  cuGraphExecDestroy(g->exec);
  cuGraphDestroy(g->graph);
  pthread_mutex_unlock(&g_lock);
  for (size_t i = 0; i < g->n; i++) free(g->recs[i].params);
  free(g->recs);
  free(g);
}

void clv_cuda_get_stats(clv_cuda_stats *out) {
  pthread_mutex_lock(&g_lock);
  *out = g_stats;
  pthread_mutex_unlock(&g_lock);
}

void clv_cuda_reset_stats(void) {
  pthread_mutex_lock(&g_lock);
  memset(&g_stats, 0, sizeof g_stats);
  pthread_mutex_unlock(&g_lock);
}

/* Pick the best NVRTC architecture <= device compute capability.
 * Prefers virtual `compute_XX` (PTX) when the exact `sm_XX` is unsupported by NVRTC,
 * and supports `sm_XX` (native CUBIN) when NVRTC matches the device exactly. */
static void choose_nvrtc_arch(char *arch_opt, size_t cap, int *want_cubin) {
  int dev_arch = g_cc_major * 10 + g_cc_minor;
  *want_cubin = 0;
  int n = 0;
  if (nvrtcGetNumSupportedArchs(&n) == NVRTC_SUCCESS && n > 0) {
    int *archs = malloc((size_t)n * sizeof(int));
    if (archs) {
      if (nvrtcGetSupportedArchs(archs) == NVRTC_SUCCESS) {
        int best = archs[0];
        int exact = 0;
        for (int i = 0; i < n; i++) {
          if (archs[i] == dev_arch) {
            best = archs[i];
            exact = 1;
            break;
          }
          if (archs[i] <= dev_arch && archs[i] > best) best = archs[i];
        }
        free(archs);
        if (exact) {
          *want_cubin = 1;
          snprintf(arch_opt, cap, "--gpu-architecture=sm_%d", best);
        } else {
          snprintf(arch_opt, cap, "--gpu-architecture=compute_%d", best);
        }
        return;
      }
      free(archs);
    }
  }
  snprintf(arch_opt, cap, "--gpu-architecture=compute_%d", dev_arch);
}

/* Compile (or load cached) CUmodule + CUfunction for kernel `k`. Called with g_lock held. */
static clv_cuda_compiled *compile_locked(clv_cuda_kernel *k) {
  if (k->state) return (clv_cuda_compiled *)k->state;
  double t0 = now_s();

  CUmodule mod = NULL;
  if (k->ptx && k->ptx_len > 0) {
    CUresult r = cuModuleLoadDataEx(&mod, k->ptx, 0, NULL, NULL);
    if (r != CUDA_SUCCESS)
      die("kernel %s: failed to load embedded PTX/cubin: %s", k->name, cu_err_str(r));
  } else {
    char arch_opt[64];
    int want_cubin = 0;
    choose_nvrtc_arch(arch_opt, sizeof arch_opt, &want_cubin);

    int loaded = 0;
    for (int attempt = 0; attempt < 2 && !loaded; attempt++) {
      if (attempt == 1) {
        /* Fallback from sm_XX to compute_XX (PTX JIT) if needed. */
        if (!want_cubin) break;
        want_cubin = 0;
        char *p = strstr(arch_opt, "sm_");
        if (p) {
          int a = atoi(p + 3);
          snprintf(arch_opt, sizeof arch_opt, "--gpu-architecture=compute_%d", a);
        }
      }

      nvrtcProgram prog;
      nvrtcResult nr = nvrtcCreateProgram(&prog, k->source, k->name, 0, NULL, NULL);
      if (nr != NVRTC_SUCCESS)
        die("kernel %s: nvrtcCreateProgram failed: %s", k->name, nvrtcGetErrorString(nr));

      const char *opts[] = {
        arch_opt,
        "--ftz=false",
        "--prec-div=true",
        "--prec-sqrt=true",
        "-DCLV_PDL",   /* the last option: left out without programmatic dependent launch */
      };
      int nopts = (int)(sizeof opts / sizeof opts[0]) - (g_pdl ? 0 : 1);
      nr = nvrtcCompileProgram(prog, nopts, opts);
      if (nr != NVRTC_SUCCESS) {
        size_t log_sz = 0;
        nvrtcGetProgramLogSize(prog, &log_sz);
        char *log = log_sz > 1 ? malloc(log_sz) : NULL;
        if (log) nvrtcGetProgramLog(prog, log);
        nvrtcDestroyProgram(&prog);
        if (attempt == 0 && want_cubin) {
          free(log);
          continue;
        }
        die("kernel %s does not compile with NVRTC (%s, a compiler bug):\n%s",
            k->name, arch_opt, log ? log : nvrtcGetErrorString(nr));
      }

      if (want_cubin) {
        size_t cubin_sz = 0;
        if (nvrtcGetCUBINSize(prog, &cubin_sz) == NVRTC_SUCCESS && cubin_sz > 0) {
          char *cubin = malloc(cubin_sz);
          if (!cubin) die("kernel %s: out of host memory for cubin", k->name);
          nvrtcGetCUBIN(prog, cubin);
          CUresult cr = cuModuleLoadData(&mod, cubin);
          free(cubin);
          if (cr == CUDA_SUCCESS) loaded = 1;
        }
      } else {
        size_t ptx_sz = 0;
        nr = nvrtcGetPTXSize(prog, &ptx_sz);
        if (nr != NVRTC_SUCCESS || ptx_sz == 0) {
          nvrtcDestroyProgram(&prog);
          die("kernel %s: nvrtcGetPTXSize failed: %s", k->name, nvrtcGetErrorString(nr));
        }
        char *ptx = malloc(ptx_sz);
        if (!ptx) die("kernel %s: out of host memory for PTX", k->name);
        nvrtcGetPTX(prog, ptx);

        char err_buf[4096] = {0};
        CUjit_option jopts[2] = { CU_JIT_ERROR_LOG_BUFFER, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES };
        void *jvals[2] = { err_buf, (void *)(uintptr_t)sizeof err_buf };
        CUresult cr = cuModuleLoadDataEx(&mod, ptx, 2, jopts, jvals);
        free(ptx);
        if (cr != CUDA_SUCCESS) {
          nvrtcDestroyProgram(&prog);
          die("kernel %s: cuModuleLoadDataEx failed (%s): %s\n%s",
              k->name, arch_opt, cu_err_str(cr), err_buf);
        }
        loaded = 1;
      }
      nvrtcDestroyProgram(&prog);
    }
    if (!loaded) die("kernel %s: failed to compile or load CUDA module", k->name);
  }

  CUfunction fn = NULL;
  CUresult fr = cuModuleGetFunction(&fn, mod, k->name);
  if (fr != CUDA_SUCCESS)
    die("kernel %s is missing from its CUDA module (a compiler bug): %s",
        k->name, cu_err_str(fr));

  int max_tpb = 256;
  if (cuFuncGetAttribute(&max_tpb, CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK, fn) != CUDA_SUCCESS ||
      max_tpb <= 0)
    max_tpb = 256;

  clv_cuda_compiled *c = malloc(sizeof *c);
  if (!c) die("kernel %s: out of host memory", k->name);
  c->mod = mod;
  c->fn = fn;
  c->pdl = g_pdl && !(k->ptx && k->ptx_len > 0);
  c->max_tpb = max_tpb;
  c->name = k->name;
  c->launches = 0;
  c->seconds = 0;
  if (g_nkernels < CLV_KERNELS_MAX) g_kernels[g_nkernels++] = c;
  k->state = c;

  double dt = now_s() - t0;
  g_stats.compile_s += dt;
  if (g_verbose)
    fprintf(stderr, "clever cuda: compiled %s in %.1f ms (max_tpb=%d)\n",
            k->name, dt * 1e3, max_tpb);
  return c;
}

static CUdeviceptr ensure_slot_locked(clv_dev_slot *slot, size_t need, const char *kname) {
  if (need == 0) need = 16;
  if (slot->cap >= need && slot->ptr != 0) return slot->ptr;
  if (slot->ptr != 0) {
    cuMemFree(slot->ptr);
    slot->ptr = 0;
    slot->cap = 0;
  }
  size_t alloc_sz = need;
  if (alloc_sz < 4096) alloc_sz = 4096;
  CUresult r = cuMemAlloc(&slot->ptr, alloc_sz);
  if (r != CUDA_SUCCESS)
    die("kernel %s: cuMemAlloc(%zu bytes) failed: %s", kname, alloc_sz, cu_err_str(r));
  slot->cap = alloc_sz;
  return slot->ptr;
}

void clv_cuda_launch(clv_cuda_kernel *k, uint64_t count,
                     const clv_cuda_buf *bufs, uint32_t nbufs,
                     const uint64_t *caps, uint32_t ncaps) {
  if (count == 0) return;

  pthread_mutex_lock(&g_lock);
  if (!init_locked()) {
    pthread_mutex_unlock(&g_lock);
    die("no CUDA device on this machine (kernel %s); there is no CPU fallback for "
        "`par(gpu) for` in a `clever cuda` build", k->name);
  }
  clv_cuda_compiled *c = compile_locked(k);

  if (nbufs > CLV_BUF_POOL_MAX || ncaps > CLV_CAPS_MAX) {
    pthread_mutex_unlock(&g_lock);
    die("kernel %s: too many buffers or captures (%u, %u)", k->name, nbufs, ncaps);
  }

  double t0 = now_s();
  uint64_t h2d_bytes = 0, d2h_bytes = 0;
  uint64_t lens[CLV_BUF_POOL_MAX];
  CUdeviceptr dptrs[CLV_BUF_POOL_MAX];
  int copied[CLV_BUF_POOL_MAX];
  int copies = 0;

  /* A launch reads the trap flag only after a wait: reset it when nothing is queued. */
  if (!g_pending) CU_CHECK(cuMemsetD32Async(g_trap_dev, 0u, 1, g_stream), "cuMemsetD32Async(trap)");

  for (uint32_t j = 0; j < nbufs; j++) {
    uint64_t len = 0;
    if (bufs[j].stride == 0) {
      len = bufs[j].bytes;
    } else if (__builtin_mul_overflow(count, bufs[j].stride, &len)) {
      pthread_mutex_unlock(&g_lock);
      die("kernel %s: buffer %u is larger than the address space", k->name, j);
    }
    lens[j] = len;
    copied[j] = len > 0 && !resident_locked(bufs[j].ptr, len);
    if (!copied[j] && len > 0) {
      dptrs[j] = (CUdeviceptr)(uintptr_t)bufs[j].ptr;
      continue;
    }
    /* a pool slot: queued launches never use one (they copy nothing), so it is free */
    dptrs[j] = ensure_slot_locked(&g_pool[j], (size_t)(len ? len : 16), k->name);
    if (len > 0) {
      CU_CHECK(cuMemcpyHtoDAsync(dptrs[j], bufs[j].ptr, (size_t)len, g_stream),
               "cuMemcpyHtoDAsync");
      h2d_bytes += len;
      copies = 1;
    }
  }
  double t1 = now_s();

  uint32_t lanes = k->lanes ? k->lanes : 1;
  int tpb = g_tpb;
  if (tpb > c->max_tpb) tpb = c->max_tpb;
  tpb -= tpb % (int)lanes;
  if (tpb < 32 || tpb < (int)lanes) tpb = lanes > 32 ? (int)lanes : 32;
  uint64_t per_block = (uint64_t)tpb / lanes;
  /* A launch too small to give every SM a block gets smaller blocks (whole warps), so it
   * spreads over more SMs. */
  if (g_sms > 0 && count < per_block * (uint64_t)g_sms) {
    uint64_t warp_iters = lanes >= 32 ? 1 : 32 / lanes;
    uint64_t want = (count + (uint64_t)g_sms - 1) / (uint64_t)g_sms;
    want = (want + warp_iters - 1) / warp_iters * warp_iters;
    if (want < per_block) {
      per_block = want;
      tpb = (int)(per_block * lanes);
    }
  }

  /* Kernel parameters: the buffers, the captures by value, the trap flag, base, n. */
  void *kparams[CLV_BUF_POOL_MAX + CLV_CAPS_MAX + 3];
  uint32_t np = 0;
  for (uint32_t j = 0; j < nbufs; j++) kparams[np++] = &dptrs[j];
  for (uint32_t j = 0; j < ncaps; j++) kparams[np++] = (void *)&caps[j];
  kparams[np++] = &g_trap_dev;
  uint64_t base = 0, batch_n = 0;
  kparams[np++] = &base;
  kparams[np++] = &batch_n;

  if (g_recording && copies) {
    pthread_mutex_unlock(&g_lock);
    die("kernel %s: a launch over host buffers cannot be recorded in a graph", k->name);
  }

  /* Full blocks, then one block of exactly the remaining indices, so every thread of a
   * block is live (warps and __syncthreads need them all). */
  if (g_profile) CU_CHECK(cuEventRecord(g_ev_start, g_stream), "cuEventRecord");
  for (uint64_t lo = 0; lo < count; lo += CLV_BATCH) {
    uint64_t chunk = (count - lo < CLV_BATCH) ? (count - lo) : CLV_BATCH;
    uint64_t full_blocks = chunk / per_block;
    uint64_t tail = chunk % per_block;
    if (full_blocks > 0) {
      batch_n = full_blocks * per_block;
      base = lo;
      CU_CHECK(launch_kernel(c->fn, c->pdl, (unsigned int)full_blocks, (unsigned int)tpb, g_stream,
                             kparams), "cuLaunchKernel");
      if (g_recording)
        record_locked(c->fn, c->pdl, (unsigned int)full_blocks, (unsigned int)tpb, kparams, np);
    }
    if (tail > 0) {
      batch_n = tail;
      base = lo + full_blocks * per_block;
      CU_CHECK(launch_kernel(c->fn, c->pdl, 1u, (unsigned int)(tail * lanes), g_stream, kparams),
               "cuLaunchKernel");
      if (g_recording) record_locked(c->fn, c->pdl, 1u, (unsigned int)(tail * lanes), kparams, np);
    }
  }
  g_pending = 1;
  g_stats.launches += 1;
  if (g_profile) {
    CU_CHECK(cuEventRecord(g_ev_end, g_stream), "cuEventRecord");
    uint32_t trap0 = sync_locked();
    float ms = 0;
    CU_CHECK(cuEventElapsedTime(&ms, g_ev_start, g_ev_end), "cuEventElapsedTime");
    c->launches += 1;
    c->seconds += (double)ms * 1e-3;
    if (trap0) {
      pthread_mutex_unlock(&g_lock);
      __builtin_trap();
    }
  }
  g_stats.h2d_bytes += h2d_bytes;
  g_stats.h2d_s += t1 - t0;

  /* Copied buffers: wait, then copy the writable ones back (unless a thread trapped). */
  uint32_t trap = 0;
  if (copies) {
    trap = sync_locked();
    double t2 = now_s();
    if (trap == 0) {
      for (uint32_t j = 0; j < nbufs; j++) {
        if (copied[j] && bufs[j].writable) {
          CU_CHECK(cuMemcpyDtoH(bufs[j].ptr, dptrs[j], (size_t)lens[j]), "cuMemcpyDtoH");
          d2h_bytes += lens[j];
        }
      }
    }
    g_stats.d2h_bytes += d2h_bytes;
    g_stats.d2h_s += now_s() - t2;
  }

  if (g_verbose)
    fprintf(stderr, "clever cuda: %s count=%llu lanes=%u h2d=%lluB d2h=%lluB%s%s\n",
            k->name, (unsigned long long)count, lanes, (unsigned long long)h2d_bytes,
            (unsigned long long)d2h_bytes, copies ? "" : " queued", trap ? " TRAP" : "");

  pthread_mutex_unlock(&g_lock);

  /* A Clever trap: the same signal as __builtin_trap() anywhere else. */
  if (trap != 0) __builtin_trap();
}
