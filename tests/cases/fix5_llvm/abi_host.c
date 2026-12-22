/* A C host for abi.clvr, built from `clever header`: every call goes through a volatile
 * argument, and the foreign functions look at the full register behind a narrow value. */
#include <stdio.h>
#include "abi.h"

/* the results of the foreign functions: the header only describes exports */
struct clv_ret_u8_b { uint8_t r0; bool r1; };
struct clv_ret_u64_u8_u64 { uint64_t r0; uint8_t r1; uint64_t r2; };

uint32_t hostU8(uint8_t x) { return x; }
uint32_t hostU16(uint16_t x) { return x; }
int32_t hostI8(int8_t x) { return x; }
int32_t hostI16(int16_t x) { return x; }
uint32_t hostBool(bool x) { return x; }
bool retBool(uint32_t x) { return x & 1; }
int8_t retI8(int32_t x) { return (int8_t)x; }
double hostScale(double x) { return x * 2.0; }
float hostHalf(float x, uint32_t k) { return x / (float)k; }
struct clv_ret_u8_b hostPair(uint8_t a, bool b) { return (struct clv_ret_u8_b){(uint8_t)(a + 1), b}; }
struct clv_ret_u64_u8_u64 hostTriple(uint64_t a) { return (struct clv_ret_u64_u8_u64){a, 200, a + 1}; }

static int bad;
static void eq(const char *what, long long got, long long want) {
  if (got != want) { printf("FAIL %s: got %lld, want %lld\n", what, got, want); bad = 1; }
}
#define EQ(e, w) eq(#e, (long long)(e), (long long)(w))
static const int table[256] = {[193] = 42};

int main(void) {
  volatile uint32_t v = 0x12345679u, u = 0x12345678u, k = 20, z = 0;
  volatile uint64_t w = 0xdeadbeefcafebabeull, a = 10, b = 20;
  volatile int32_t s = -5;
  EQ(lsb(v), 1); EQ((int)lsb(v) + (int)lsb(v), 2); EQ(lsb(u), 0);
  EQ(bucket(w), 193); EQ(table[bucket(w)], 42);
  EQ(low16(u), 0x5678); EQ(truncS(s), -5); EQ(truncS16(s), -5); EQ(truncS(251), -5);
  EQ(isMinus5((int8_t)s), 1); EQ(isMinus5((int8_t)(s + 1)), 0);
  EQ(pickAt((uint8_t)(u + 0xffffff8bu)), 1); EQ(pickAt((uint8_t)w), 7);
  EQ(andBool(k > 3, u != 0), 1); EQ(andBool(k > 3, z), 0);
  EQ(passU8(u), 0x78); EQ(passU16(u), 0x5678); EQ(passI8(s), -5); EQ(passI16(s), -5);
  EQ(passBool(k), 0); EQ(passBool(u), 1); EQ(useRetBool(v), 7); EQ(useRetBool(u), 9);
  EQ(negative(s), 1); EQ(negative(5), 0);
  EQ(scaled(21), 42); EQ(halved(k), 10);
  EQ(two(a, b).r0, 11); EQ(two(a, b).r1, 22);
  EQ(small((uint8_t)a, (uint8_t)b).r0, 11); EQ(small((uint8_t)a, (uint8_t)b).r1, 22);
  EQ(mixed(k, w).r0, 20); EQ(mixed(k, w).r1, w);
  EQ(flagged(u).r0, 1); EQ(flagged(u).r1, 0x5678); EQ(flagged(u).r2, 0); EQ(flagged(z).r2, 1);
  EQ(three(a, b).r0, 10); EQ(three(a, b).r1, 20); EQ(three(a, b).r2, 30);
  unsigned __int128 big = ((unsigned __int128)w << 64) | 7;
  EQ(wide(big).r0, 1); EQ(wide(big).r1 >> 64, w); EQ((uint64_t)wide(big).r1, 8); EQ(wide(3).r0, 0);
  EQ(viaPair(9), 0); EQ(viaPair(255), 0); EQ(viaPair(30), 31); EQ(viaTriple(3), 4200003);
  puts(bad ? "abi: FAIL" : "abi: ok");
  return bad;
}
