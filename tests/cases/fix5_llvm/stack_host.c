/* tests/cases/stack_overflow.clvr as a library: stack_host FUNCTION DEPTH main|thread */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
uint64_t self(uint64_t), mutual(uint64_t), entry(uint64_t), inPar(uint64_t);
void sysio_parallel(int64_t n, int64_t ctx, int64_t fn) {
  ((void (*)(void *, uint64_t, uint64_t))fn)((void *)ctx, 0, (uint64_t)n);
}
static uint64_t (*const fns[])(uint64_t) = {self, mutual, entry, inPar};
static int which;
static uint64_t depth;
static void *go(void *p) { printf("%llu\n", (unsigned long long)fns[which](depth)); return p; }
int main(int argc, char **argv) {
  if (argc < 4) return 2;
  which = atoi(argv[1]) & 3;
  depth = strtoull(argv[2], 0, 10);
  if (argv[3][0] != 't') return go(0) != 0;
  pthread_t t;
  return pthread_create(&t, 0, go, 0) || pthread_join(t, 0);
}
