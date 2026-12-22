/* runtime/clever_cuda.c against a mock driver (fix6_mock/): no GPU and no CUDA toolkit needed.
 *
 *   cc -g -fsanitize=address,undefined -Itests/gpu/fix6_mock -Iruntime tests/gpu/fix6_cuda_rt.c \
 *      runtime/clever_cuda.c -lpthread -o out/fix6_cuda_rt && out/fix6_cuda_rt
 */
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "clever_cuda.h"

#define CHECK(c) do { if (!(c)) { printf("FAIL %s:%d: %s\n", __FILE__, __LINE__, #c); exit(1); } } while (0)

static clv_cuda_kernel kernel = { "k", "", 0, 0, 0, 1 };
static uint32_t *dev;
static clv_cuda_graph *graph;

/* every entry point that reaches the driver, on a thread that never had a context */
static void *second_thread(void *p) {
  uint32_t d[4] = { 1, 2, 3, 4 };
  int which = *(int *)p;
  if (which == 0) clv_cuda_sync();
  if (which == 1) clv_cuda_device_prefetch(dev, 16);
  if (which == 2) clv_cuda_device_write(dev, d, 16);
  if (which == 3) graph = clv_cuda_graph_end();
  if (which == 4) clv_cuda_graph_launch(graph);
  if (which == 5) clv_cuda_graph_free(graph);
  if (which == 6) clv_cuda_device_free(dev);
  return 0;
}
static void on_second_thread(int which) {
  pthread_t t;
  CHECK(pthread_create(&t, 0, second_thread, &which) == 0);
  pthread_join(t, 0);
}

int main(void) {
  /* a write queued before any launch: the wait reads the trap flag, which must be clear */
  uint32_t d[4] = { 1, 2, 3, 4 };
  dev = clv_cuda_device_alloc(16);
  clv_cuda_device_write(dev, d, 16);
  clv_cuda_sync();
  CHECK(dev[0] == 1 && dev[3] == 4);

  /* a page-locked source may be reused at once: small, larger than the staging buffer's rest,
   * and larger than the staging buffer */
  size_t sizes[] = { 16, (size_t)5 << 20, (size_t)5 << 20, (size_t)9 << 20 };
  for (int i = 0; i < 4; i++) {
    unsigned char *src = clv_cuda_alloc(sizes[i]), *dst = clv_cuda_device_alloc(sizes[i]);
    memset(src, 7 + i, sizes[i]);
    clv_cuda_device_write(dst, src, sizes[i]);
    memset(src, 0xee, sizes[i]);
    clv_cuda_sync();
    CHECK(dst[0] == 7 + i && dst[sizes[i] - 1] == 7 + i);
    clv_cuda_free(src, sizes[i]);
    clv_cuda_device_free(dst);
  }

  /* any number of page-locked allocations, freed in any order */
  enum { N = 1000 };
  static void *p[N];
  for (int i = 0; i < N; i++) CHECK((p[i] = clv_cuda_alloc(64)));
  for (int i = 0; i < N; i++) clv_cuda_free(p[(i * 7) % N], 64);

  clv_cuda_buf buf = { dev, 4, 1, 16 };
  clv_cuda_launch(&kernel, 4, &buf, 1, 0, 0);
  for (int i = 0; i < 3; i++) on_second_thread(i);
  clv_cuda_graph_begin();
  clv_cuda_launch(&kernel, 4, &buf, 1, 0, 0);
  for (int i = 3; i < 7; i++) on_second_thread(i);
  puts("ok   runtime/clever_cuda.c");
  return 0;
}
