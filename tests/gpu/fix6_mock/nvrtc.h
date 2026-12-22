/* NVRTC for tests/gpu/fix6_cuda_rt.c: every program compiles, to nothing. */
#ifndef FIX6_NVRTC_H
#define FIX6_NVRTC_H
#include <stddef.h>
typedef void *nvrtcProgram;
typedef enum { NVRTC_SUCCESS = 0 } nvrtcResult;
#define NV(name, params, ...) static inline nvrtcResult name params { __VA_ARGS__; return NVRTC_SUCCESS; }
NV(nvrtcVersion, (int *a, int *b), *a = 12, *b = 8)
NV(nvrtcGetNumSupportedArchs, (int *n), *n = 1)
NV(nvrtcGetSupportedArchs, (int *a), *a = 90)
NV(nvrtcCreateProgram, (nvrtcProgram *p, const char *s, const char *n, int h, const char *const *a, const char *const *b), *p = 0; (void)s; (void)n; (void)h; (void)a; (void)b)
NV(nvrtcCompileProgram, (nvrtcProgram p, int n, const char *const *o), (void)p; (void)n; (void)o)
NV(nvrtcDestroyProgram, (nvrtcProgram *p), (void)p)
NV(nvrtcGetCUBINSize, (nvrtcProgram p, size_t *n), (void)p; *n = 4)
NV(nvrtcGetCUBIN, (nvrtcProgram p, char *c), (void)p; *c = 0)
NV(nvrtcGetPTXSize, (nvrtcProgram p, size_t *n), (void)p; *n = 4)
NV(nvrtcGetPTX, (nvrtcProgram p, char *c), (void)p; *c = 0)
NV(nvrtcGetProgramLogSize, (nvrtcProgram p, size_t *n), (void)p; *n = 1)
NV(nvrtcGetProgramLog, (nvrtcProgram p, char *c), (void)p; *c = 0)
static inline const char *nvrtcGetErrorString(nvrtcResult r) { (void)r; return "mock"; }
#endif
