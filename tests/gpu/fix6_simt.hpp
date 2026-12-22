// CUDA on the host, for tests/gpu/fix6_cuda.py: the subset of CUDA C++ that `clever cuda` prints,
// and the runtime entry points its host C calls (runtime/clever_cuda.h). A block runs as one host
// thread per CUDA thread with real barriers, so a thread that misses a `__syncthreads`, a lane that
// skips a write and an element nobody loaded behave as on a GPU. Blocks run one after another.
#include <algorithm>
#include <atomic>
#include <barrier>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <thread>
#include <vector>

#define __device__
#define __global__
#define __forceinline__ inline
#define __restrict__
#define __shared__ static

struct Dim { unsigned x, y, z; };
static thread_local Dim threadIdx, blockIdx;
static Dim blockDim;

using Barrier = std::barrier<>;
static Barrier *block_barrier;
static std::vector<Barrier *> warp_barrier;
static std::atomic<int> block_or;
static uint64_t lane_value[4096];

static inline void __syncthreads() { block_barrier->arrive_and_wait(); }
static inline int __syncthreads_or(int v) {
  if (v) block_or = 1;
  __syncthreads();
  int r = block_or;
  __syncthreads();
  block_or = 0;
  __syncthreads();
  return r;
}
static inline void __syncwarp() { warp_barrier[threadIdx.x / 32]->arrive_and_wait(); }
template <class T> static inline T exchange(T v, unsigned source) {
  unsigned warp = threadIdx.x / 32 * 32;
  memcpy(&lane_value[threadIdx.x], &v, sizeof v);
  __syncwarp();
  T r = v;
  if (source < 32) memcpy(&r, &lane_value[warp + source], sizeof r);
  __syncwarp();
  return r;
}
template <class T> static inline T __shfl_down_sync(unsigned, T v, unsigned d) { return exchange(v, threadIdx.x % 32 + d); }
template <class T> static inline T __shfl_sync(unsigned, T v, unsigned lane) { return exchange(v, lane % 32); }
static inline int __any_sync(unsigned, int v) {
  unsigned warp = threadIdx.x / 32 * 32;
  lane_value[threadIdx.x] = v != 0;
  __syncwarp();
  int r = 0;
  for (int i = 0; i < 32; i++) r |= (int)lane_value[warp + i];
  __syncwarp();
  return r;
}
static inline unsigned atomicExch(unsigned *p, unsigned v) { return __atomic_exchange_n(p, v, __ATOMIC_SEQ_CST); }

typedef unsigned long long ull;
static inline ull __umul64hi(ull a, ull b) { return (ull)(((unsigned __int128)a * b) >> 64); }
static inline long long __mul64hi(long long a, long long b) { return (long long)(((__int128)a * b) >> 64); }
static inline unsigned __umulhi(unsigned a, unsigned b) { return (unsigned)(((ull)a * b) >> 32); }
static inline int __mulhi(int a, int b) { return (int)(((long long)a * b) >> 32); }
static inline unsigned __funnelshift_l(unsigned lo, unsigned hi, unsigned s) { s &= 31; return s ? (hi << s) | (lo >> (32 - s)) : hi; }
static inline unsigned __funnelshift_r(unsigned lo, unsigned hi, unsigned s) { s &= 31; return s ? (lo >> s) | (hi << (32 - s)) : lo; }
static inline int __clz(int x) { return x ? __builtin_clz((unsigned)x) : 32; }
static inline int __clzll(long long x) { return x ? __builtin_clzll((ull)x) : 64; }
static inline int __ffs(int x) { return __builtin_ffs(x); }
static inline int __ffsll(long long x) { return __builtin_ffsll(x); }
static inline int __popc(unsigned x) { return __builtin_popcount(x); }
static inline int __popcll(ull x) { return __builtin_popcountll(x); }
static inline unsigned __byte_perm(unsigned x, unsigned y, unsigned s) {
  ull v = ((ull)y << 32) | x;
  unsigned r = 0;
  for (int i = 0; i < 4; i++) r |= (unsigned)((v >> (((s >> (4 * i)) & 7) * 8)) & 0xff) << (8 * i);
  return r;
}

template <class To, class From> static inline To pun(From v) { To r; memcpy(&r, &v, sizeof r); return r; }
static inline float __uint_as_float(unsigned x) { return pun<float>(x); }
static inline unsigned __float_as_uint(float x) { return pun<unsigned>(x); }
static inline double __longlong_as_double(long long x) { return pun<double>(x); }
static inline long long __double_as_longlong(double x) { return pun<long long>(x); }
static inline float __fadd_rn(float a, float b) { return a + b; }
static inline float __fsub_rn(float a, float b) { return a - b; }
static inline float __fmul_rn(float a, float b) { return a * b; }
static inline float __fdiv_rn(float a, float b) { return a / b; }
static inline float __fsqrt_rn(float a) { return sqrtf(a); }
static inline float __fdividef(float a, float b) { return a / b; }
static inline float rsqrtf(float a) { return 1.0f / sqrtf(a); }
static inline double __dadd_rn(double a, double b) { return a + b; }
static inline double __dsub_rn(double a, double b) { return a - b; }
static inline double __dmul_rn(double a, double b) { return a * b; }
static inline double __ddiv_rn(double a, double b) { return a / b; }
static inline double __dsqrt_rn(double a) { return sqrt(a); }
static inline unsigned __dp4a(unsigned a, unsigned b, unsigned c) {
  for (int i = 0; i < 32; i += 8) c += ((a >> i) & 0xff) * ((b >> i) & 0xff);
  return c;
}
static inline int __dp4a(int a, int b, int c) {
  for (int i = 0; i < 32; i += 8) c += (int8_t)(a >> i) * (int8_t)(b >> i);
  return c;
}

// One kernel: its parameters are all 8 bytes, as the runtime passes them.
struct Kernel { const char *name; void (*run)(const uint64_t *); unsigned nparams; bool barriers; };
extern const Kernel kernels[];
extern const unsigned nkernels;

static void run_block(const Kernel &k, unsigned block, unsigned threads, const uint64_t *params) {
  blockDim = {threads, 1, 1};
  if (!k.barriers) {
    for (unsigned t = 0; t < threads; t++) {
      threadIdx = {t, 0, 0};
      blockIdx = {block, 0, 0};
      k.run(params);
    }
    return;
  }
  Barrier whole(threads);
  block_barrier = &whole;
  std::vector<std::unique_ptr<Barrier>> warps;
  warp_barrier.clear();
  for (unsigned t = 0; t < threads; t += 32) {
    warps.emplace_back(new Barrier(std::min(32u, threads - t)));
    warp_barrier.push_back(warps.back().get());
  }
  std::vector<std::thread> ts;
  for (unsigned t = 0; t < threads; t++)
    ts.emplace_back([&, t] {
      threadIdx = {t, 0, 0};
      blockIdx = {block, 0, 0};
      k.run(params);
      warp_barrier[t / 32]->arrive_and_drop();
      block_barrier->arrive_and_drop();
    });
  for (auto &t : ts) t.join();
}

extern "C" {
typedef struct { const char *name, *source; void *state; const unsigned char *ptx; uint64_t ptx_len; uint32_t lanes; } clv_cuda_kernel;
typedef struct { void *ptr; uint64_t stride; int writable; uint64_t bytes; } clv_cuda_buf;

void clv_cuda_launch(clv_cuda_kernel *k, uint64_t count, const clv_cuda_buf *bufs, uint32_t nbufs,
                     const uint64_t *caps, uint32_t ncaps) {
  const Kernel *kn = std::find_if(kernels, kernels + nkernels, [&](const Kernel &e) { return !strcmp(e.name, k->name); });
  if (kn == kernels + nkernels || kn->nparams != nbufs + ncaps + 3) {
    fprintf(stderr, "no kernel %s with %u parameters\n", k->name, nbufs + ncaps + 3);
    exit(9);
  }
  std::vector<uint64_t> ps;
  for (uint32_t i = 0; i < nbufs; i++) ps.push_back((uint64_t)bufs[i].ptr);
  ps.insert(ps.end(), caps, caps + ncaps);
  unsigned trap[4] = {};
  ps.push_back((uint64_t)trap);
  ps.push_back(0);
  ps.push_back(count);
  const char *tpb = getenv("SIMT_TPB");
  unsigned lanes = std::max(1u, k->lanes), threads = tpb ? (unsigned)atoi(tpb) : 64;
  uint64_t per = std::max(1u, threads / lanes), full = count / per * per;
  uint64_t &base = ps[ps.size() - 2], &n = ps.back();
  n = full;
  for (uint64_t b = 0; b < full / per; b++) run_block(*kn, (unsigned)b, (unsigned)per * lanes, ps.data());
  base = full;
  n = count - full;
  if (n) run_block(*kn, 0, (unsigned)n * lanes, ps.data());
  if (trap[0]) __builtin_trap();
}
void clv_cuda_sync(void) {}
}
