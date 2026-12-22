/* The CUDA driver calls of runtime/clever_cuda.c on the host, for tests/gpu/fix6_cuda_rt.c. It keeps
 * the rules that runtime must obey: a call that needs a context fails on a thread that has none;
 * fresh device memory holds garbage; and a queued copy out of page-locked memory reads its source
 * only when the stream is next waited for. Included by the runtime alone. */
#ifndef FIX6_CUDA_H
#define FIX6_CUDA_H
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define CUDA_VERSION 12080
typedef enum { CUDA_SUCCESS = 0, CUDA_ERROR_INVALID_CONTEXT = 201 } CUresult;
typedef uintptr_t CUdeviceptr;
typedef int CUdevice, CUjit_option;
typedef void *CUcontext, *CUstream, *CUmodule, *CUfunction, *CUevent, *CUgraph, *CUgraphExec;
typedef struct { int type, id; } CUmemLocation;
typedef struct { int id; struct { int programmaticStreamSerializationAllowed; } value; } CUlaunchAttribute;
typedef struct {
  unsigned gridDimX, gridDimY, gridDimZ, blockDimX, blockDimY, blockDimZ;
  CUstream hStream;
  CUlaunchAttribute *attrs;
  unsigned numAttrs;
} CUlaunchConfig;
enum {
  CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION, CU_STREAM_NON_BLOCKING, CU_EVENT_DEFAULT,
  CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR,
  CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, CU_MEM_LOCATION_TYPE_DEVICE, CU_MEM_ATTACH_GLOBAL,
  CU_MEM_ADVISE_SET_PREFERRED_LOCATION, CU_STREAM_CAPTURE_MODE_RELAXED, CU_JIT_ERROR_LOG_BUFFER,
  CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES, CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK
};

static _Thread_local CUcontext mock_ctx;
static struct { void *d; const void *s; size_t n; } mock_queue[64];
static int mock_queued;
static struct { char *p; size_t n; } mock_pinned[4096];
static int mock_npinned;

static inline int mock_is_pinned(const void *p) {
  for (int i = 0; i < mock_npinned; i++)
    if ((const char *)p >= mock_pinned[i].p && (const char *)p < mock_pinned[i].p + mock_pinned[i].n) return 1;
  return 0;
}
static inline void mock_drain(void) {
  for (int i = 0; i < mock_queued; i++) memcpy(mock_queue[i].d, mock_queue[i].s, mock_queue[i].n);
  mock_queued = 0;
}

/* CU: a call that works anywhere; CTX: one that needs a current context */
#define CU(name, params, ...) static inline CUresult name params { __VA_ARGS__; return CUDA_SUCCESS; }
#define CTX(name, params, ...) \
  static inline CUresult name params { if (!mock_ctx) return CUDA_ERROR_INVALID_CONTEXT; __VA_ARGS__; return CUDA_SUCCESS; }

CU(cuGetErrorString, (CUresult r, const char **s), *s = r == CUDA_ERROR_INVALID_CONTEXT ? "invalid device context" : "error")
CU(cuInit, (int f), (void)f)
CU(cuDeviceGetCount, (int *n), *n = 1)
CU(cuDeviceGet, (CUdevice *d, int o), *d = o)
CU(cuDevicePrimaryCtxRetain, (CUcontext *c, CUdevice d), (void)d; *c = (void *)1)
CU(cuCtxSetCurrent, (CUcontext c), mock_ctx = c)
CU(cuDeviceGetAttribute, (int *v, int a, CUdevice d), (void)d;
   *v = a == CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR ? 9 : a == CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT ? 4 : 0)
CU(cuDeviceGetName, (char *b, int n, CUdevice d), (void)n; (void)d; strcpy(b, "mock"))
CU(cuDriverGetVersion, (int *v), *v = 12080)
CTX(cuStreamCreate, (CUstream *s, int f), (void)f; *s = (void *)2)
CTX(cuStreamDestroy, (CUstream s), (void)s)
CTX(cuStreamSynchronize, (CUstream s), (void)s; mock_drain())
CTX(cuMemAlloc, (CUdeviceptr *p, size_t n), *p = (uintptr_t)malloc(n); memset((void *)*p, 0xA5, n))
CTX(cuMemFree, (CUdeviceptr p), free((void *)p))
CTX(cuMemAllocManaged, (CUdeviceptr *p, size_t n, int f), (void)f; *p = (uintptr_t)malloc(n); memset((void *)*p, 0xA5, n))
CTX(cuMemAdvise_v2, (CUdeviceptr p, size_t n, int a, CUmemLocation l), (void)p; (void)n; (void)a; (void)l)
CTX(cuMemPrefetchAsync_v2, (CUdeviceptr p, size_t n, CUmemLocation l, int f, CUstream s), (void)p; (void)n; (void)l; (void)f; (void)s)
/* an interior pointer: free() of it is an error, as for a driver mapping */
CTX(cuMemAllocHost, (void **p, size_t n), char *q = (char *)malloc(n + 64) + 64; *p = q; mock_pinned[mock_npinned].p = q; mock_pinned[mock_npinned++].n = n)
CTX(cuMemFreeHost, (void *p), for (int i = 0; i < mock_npinned; i++) if (mock_pinned[i].p == (char *)p) mock_pinned[i] = mock_pinned[--mock_npinned]; free((char *)p - 64))
CTX(cuMemsetD8Async, (CUdeviceptr p, int v, size_t n, CUstream s), (void)s; memset((void *)p, v, n))
CTX(cuMemsetD32Async, (CUdeviceptr p, unsigned v, size_t n, CUstream s), (void)s; for (size_t i = 0; i < n; i++) ((unsigned *)p)[i] = v)
static inline CUresult cuMemcpyHtoDAsync(CUdeviceptr d, const void *s, size_t n, CUstream st) {
  (void)st;
  if (!mock_ctx) return CUDA_ERROR_INVALID_CONTEXT;
  if (mock_queued == 64) mock_drain();
  if (mock_is_pinned(s)) {
    mock_queue[mock_queued].d = (void *)d;
    mock_queue[mock_queued].s = s;
    mock_queue[mock_queued++].n = n;
  } else {
    memcpy((void *)d, s, n);
  }
  return CUDA_SUCCESS;
}
CTX(cuMemcpyDtoH, (void *d, CUdeviceptr s, size_t n), memcpy(d, (void *)s, n))
CTX(cuStreamBeginCapture, (CUstream s, int m), (void)s; (void)m)
CTX(cuStreamEndCapture, (CUstream s, CUgraph *g), (void)s; *g = (void *)3)
CTX(cuGraphInstantiate, (CUgraphExec *e, CUgraph g, int f), (void)g; (void)f; *e = (void *)4)
CTX(cuGraphLaunch, (CUgraphExec e, CUstream s), (void)e; (void)s)
CTX(cuGraphExecDestroy, (CUgraphExec e), (void)e)
CTX(cuGraphDestroy, (CUgraph g), (void)g)
CTX(cuEventCreate, (CUevent *e, int f), (void)f; *e = (void *)5)
CTX(cuEventRecord, (CUevent e, CUstream s), (void)e; (void)s)
CTX(cuEventElapsedTime, (float *m, CUevent a, CUevent b), (void)a; (void)b; *m = 1)
CTX(cuModuleLoadData, (CUmodule *m, const void *p), (void)p; *m = (void *)6)
CTX(cuModuleLoadDataEx, (CUmodule *m, const void *p, unsigned n, CUjit_option *o, void **v), (void)p; (void)n; (void)o; (void)v; *m = (void *)6)
CTX(cuModuleGetFunction, (CUfunction *f, CUmodule m, const char *n), (void)m; (void)n; *f = (void *)7)
CTX(cuFuncGetAttribute, (int *v, int a, CUfunction f), (void)a; (void)f; *v = 1024)
CTX(cuLaunchKernel, (CUfunction f, unsigned gx, unsigned gy, unsigned gz, unsigned bx, unsigned by, unsigned bz, unsigned sh, CUstream s, void **p, void **e),
    (void)f; (void)gx; (void)gy; (void)gz; (void)bx; (void)by; (void)bz; (void)sh; (void)s; (void)p; (void)e)
CTX(cuLaunchKernelEx, (CUlaunchConfig *c, CUfunction f, void **p, void **e), (void)c; (void)f; (void)p; (void)e)
#endif
