/* A C host for names.clvr. It is built with -fno-builtin: `abs` here is the program's. */
#include <stdint.h>
int printf(const char *, ...);
int32_t useAbs(int32_t), useAscii(int32_t), useFfs(int32_t), abs(int32_t);
int64_t useLabs(int64_t);
uint64_t useStrlen(uint64_t);
int main(void) {
  volatile int32_t m = -5, c = 300, e = 8;
  int ok = useAbs(m) == -14 && useAscii(c) == 1301 && useFfs(e) == 16 && useLabs(m) == -13 &&
           useStrlen(4) == 6 && abs(m) == -15;
  if (!ok) printf("useAbs %d useAscii %d useFfs %d useLabs %lld useStrlen %llu abs %d\n", useAbs(m), useAscii(c),
                  useFfs(e), (long long)useLabs(m), (unsigned long long)useStrlen(4), abs(m));
  printf(ok ? "names: ok\n" : "names: FAIL\n");
  return !ok;
}
