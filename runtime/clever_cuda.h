/* Clever CUDA runtime: launches the CUDA C++ kernels that `clever cuda` embeds in its C
 * output. The generated launch stubs declare these types and `clv_cuda_launch` themselves,
 * so generated C never includes this header; it is for hosts that want statistics, pinned
 * host allocations, or device probing.
 *
 * Build (Linux with CUDA Toolkit):
 *   cc -O3 out.c runtime/clever_cuda.c -lcuda -lnvrtc -lm -lpthread
 *
 * Trusted, not verified: this file, NVRTC, the CUDA driver and the GPU.
 */
#ifndef CLEVER_CUDA_H
#define CLEVER_CUDA_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* One kernel: the name of its `extern "C" __global__` function, its CUDA C++ source, the
 * runtime's internal cache (compiled CUmodule + CUfunction; 0 until first launch), optional
 * ahead-of-time PTX/cubin bytes, and the GPU threads per index (1, or 32 for a kernel whose
 * body runs warp reductions: one warp per index). */
typedef struct {
  const char *name;
  const char *source;
  void *state;
  const unsigned char *ptx;
  uint64_t ptx_len;
  uint32_t lanes;
} clv_cuda_kernel;

/* One chunk source: `count * stride` bytes at `ptr`; `writable` if the kernel may write.
 * With `stride == 0`, captured read-only memory: `bytes` bytes at `ptr`, shared by every
 * thread. */
typedef struct {
  void *ptr;
  uint64_t stride;
  int writable;
  uint64_t bytes;
} clv_cuda_buf;

/* Run `k` with `k->lanes` GPU threads per index 0 .. count-1. `caps` are the captured
 * scalars, passed by value.
 *
 * A buffer inside a device buffer (clv_cuda_device_alloc) is used in place. When every
 * buffer is one, the launch is queued on the runtime's stream and this returns at once;
 * clv_cuda_sync waits for it. Otherwise the other buffers are copied to the device and
 * the writable ones back, and this waits for the launch (and everything queued before).
 *
 * On sm_90 and later (unless CLEVER_CUDA_PDL=0) launches use programmatic dependent launch:
 * one may begin while the kernel before it finishes, and each kernel waits on the device for
 * the kernels ahead of it before touching memory, so stream order is kept (SPEC-v3 §5.12).
 *
 * Does not return if: there is no CUDA device, the kernel does not compile, or CUDA
 * reports an error (a message on stderr, then abort()); or, when it waits, a thread of
 * this or a queued launch trapped (__builtin_trap(), like any Clever trap; buffer contents
 * are then unspecified). */
void clv_cuda_launch(clv_cuda_kernel *k, uint64_t count,
                     const clv_cuda_buf *bufs, uint32_t nbufs,
                     const uint64_t *caps, uint32_t ncaps);

/* Wait for every queued launch; __builtin_trap() if a thread of one trapped. Returns at
 * once when none is queued. `clever cuda` calls it wherever host code could observe a
 * queued launch (Clever/Flow/GpuFence.lean): before any memory access, call or return. */
void clv_cuda_sync(void);

/* Device buffers: zeroed CUDA managed memory that prefers the device. The host reads and
 * writes it through the returned pointer (the driver moves pages on demand); launches use
 * it in place, so data uploaded once stays in device memory across launches and calls.
 * clv_cuda_device_prefetch moves a range to the device ahead of its first launch (after
 * the host wrote it). Never returns NULL: no device or no memory aborts. Free only with
 * clv_cuda_device_free. */
void *clv_cuda_device_alloc(size_t bytes);
void clv_cuda_device_prefetch(const void *p, size_t bytes);
void clv_cuda_device_free(void *p);

/* Copy `bytes` from host memory `src` into the device buffer at `dst`, queued on the
 * runtime's stream: launches queued after it see the data, launches before it do not, and the
 * host never touches the device buffer's pages (no migration). `src` may be reused at once,
 * page-locked or not: the runtime copies it first, and waits for a write above 8 MiB. */
void clv_cuda_device_write(void *dst, const void *src, size_t bytes);

/* Launch graphs. Between clv_cuda_graph_begin and clv_cuda_graph_end the runtime records
 * every launch while running it as usual (waits included); clv_cuda_graph_end returns the
 * recorded launches as one CUDA graph (captured with cuStreamBeginCapture and
 * instantiated). clv_cuda_graph_launch replays them with the recorded arguments, queued like
 * one launch: equivalent to running the recorded calls again when they would launch the
 * same kernels with the same arguments (the same pointers and scalars; buffer contents may
 * differ). clv_cuda_graph_same says whether two recordings launched the same kernels with
 * the same arguments, e.g. two calls whose inputs differ only in device memory.
 * Only launches over device buffers alone can be recorded (a launch that copies host
 * buffers aborts). */
typedef struct clv_cuda_graph clv_cuda_graph;
void clv_cuda_graph_begin(void);
clv_cuda_graph *clv_cuda_graph_end(void);
void clv_cuda_graph_launch(const clv_cuda_graph *g);
int clv_cuda_graph_same(const clv_cuda_graph *a, const clv_cuda_graph *b);
uint64_t clv_cuda_graph_launches(const clv_cuda_graph *g);
void clv_cuda_graph_free(clv_cuda_graph *g);

/* 1 if a CUDA device is available. Never aborts. */
int clv_cuda_available(void);

/* Pinned zeroed host memory (when a CUDA context is available, else standard zeroed
 * memory) for faster host<->device transfers. Free only with clv_cuda_free. */
void *clv_cuda_alloc(size_t bytes);
void clv_cuda_free(void *p, size_t bytes);

/* Totals since the last reset, in seconds, for benchmarks.
 * `compile_s`: NVRTC compile + cuModuleLoad (once per kernel).
 * `h2d_s`: buffer preparation + host-to-device copies.
 * `gpu_s`: kernel launches + waiting for them.
 * `d2h_s`: device-to-host copies of writable buffers. */
typedef struct {
  uint64_t launches, h2d_bytes, d2h_bytes;
  double compile_s, h2d_s, gpu_s, d2h_s;
} clv_cuda_stats;

void clv_cuda_get_stats(clv_cuda_stats *out);
void clv_cuda_reset_stats(void);

#ifdef __cplusplus
}
#endif
#endif
