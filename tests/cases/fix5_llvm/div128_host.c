/* Every lowering of 128-bit division in div128.clvr against the C compiler's. */
#include <stdint.h>
#include <stdio.h>
typedef unsigned __int128 U;
typedef __int128 I;
U quo(U, U), rem(U, U);
I squo(I, I), srem(I, I);
U q0(U), r0(U);
U q1(U), r1(U);
U q2(U), r2(U);
U q3(U), r3(U);
U q4(U), r4(U);
U q5(U), r5(U);
U q6(U), r6(U);
U q7(U), r7(U);
U q8(U), r8(U);
U q9(U), r9(U);
U q10(U), r10(U);
U q11(U), r11(U);
U q12(U), r12(U);
U q13(U), r13(U);
U q14(U), r14(U);
I sq0(I), sr0(I);
I sq1(I), sr1(I);
I sq2(I), sr2(I);
I sq3(I), sr3(I);
I sq4(I), sr4(I);
I sq5(I), sr5(I);
I sq6(I), sr6(I);
static uint64_t s = 88172645463325252ull;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s * 2685821657736338717ull; }
/* Random widths, and values next to powers of two, where a quotient digit is corrected. */
static U pick(void) {
  uint64_t k = rnd();
  U x = ((U)rnd() << 64 | rnd()) >> (k & 127);
  if (k & 128) x = ((U)1 << (k >> 8 & 127)) + (k >> 16 & 7) - 3;
  if (k & 256 && k & 512) x = ~x;
  return x;
}
static int bad;
static void eq(int what, U a, U b, U got, U want) {
  if (got != want && bad++ < 9) printf("FAIL %d: %016llx%016llx / %016llx%016llx\n", what, (unsigned long long)(a >> 64),
      (unsigned long long)a, (unsigned long long)(b >> 64), (unsigned long long)b);
}
static void one(U a, U b) {
  if (b) { eq(1, a, b, quo(a, b), a / b); eq(2, a, b, rem(a, b), a % b); }
  if (b && !((I)b == -1 && a == (U)1 << 127)) {
    eq(3, a, b, (U)squo((I)a, (I)b), (U)((I)a / (I)b)); eq(4, a, b, (U)srem((I)a, (I)b), (U)((I)a % (I)b));
  }
  eq(100, a, 0, q0(a), a / (U)((I)(((U)0ull << 64) | 3ull))); eq(200, a, 0, r0(a), a % (U)((I)(((U)0ull << 64) | 3ull)));
  eq(101, a, 0, q1(a), a / (U)((I)(((U)0ull << 64) | 7ull))); eq(201, a, 0, r1(a), a % (U)((I)(((U)0ull << 64) | 7ull)));
  eq(102, a, 0, q2(a), a / (U)((I)(((U)0ull << 64) | 10ull))); eq(202, a, 0, r2(a), a % (U)((I)(((U)0ull << 64) | 10ull)));
  eq(103, a, 0, q3(a), a / (U)((I)(((U)0ull << 64) | 1000000000ull))); eq(203, a, 0, r3(a), a % (U)((I)(((U)0ull << 64) | 1000000000ull)));
  eq(104, a, 0, q4(a), a / (U)((I)(((U)0ull << 64) | 1000000000000000000ull))); eq(204, a, 0, r4(a), a % (U)((I)(((U)0ull << 64) | 1000000000000000000ull)));
  eq(105, a, 0, q5(a), a / (U)((I)(((U)0ull << 64) | 10000000000000000000ull))); eq(205, a, 0, r5(a), a % (U)((I)(((U)0ull << 64) | 10000000000000000000ull)));
  eq(106, a, 0, q6(a), a / (U)((I)(((U)0ull << 64) | 18446744073709551615ull))); eq(206, a, 0, r6(a), a % (U)((I)(((U)0ull << 64) | 18446744073709551615ull)));
  eq(107, a, 0, q7(a), a / (U)((I)(((U)1ull << 64) | 1ull))); eq(207, a, 0, r7(a), a % (U)((I)(((U)1ull << 64) | 1ull)));
  eq(108, a, 0, q8(a), a / (U)((I)(((U)1ull << 64) | 0ull))); eq(208, a, 0, r8(a), a % (U)((I)(((U)1ull << 64) | 0ull)));
  eq(109, a, 0, q9(a), a / (U)((I)(((U)54210108624ull << 64) | 5076944270305263616ull))); eq(209, a, 0, r9(a), a % (U)((I)(((U)54210108624ull << 64) | 5076944270305263616ull)));
  eq(110, a, 0, q10(a), a / (U)((I)(((U)9223372036854775807ull << 64) | 18446744073709551615ull))); eq(210, a, 0, r10(a), a % (U)((I)(((U)9223372036854775807ull << 64) | 18446744073709551615ull)));
  eq(111, a, 0, q11(a), a / (U)((I)(((U)9223372036854775808ull << 64) | 1ull))); eq(211, a, 0, r11(a), a % (U)((I)(((U)9223372036854775808ull << 64) | 1ull)));
  eq(112, a, 0, q12(a), a / (U)((I)(((U)18446744073709551615ull << 64) | 18446744073709551615ull))); eq(212, a, 0, r12(a), a % (U)((I)(((U)18446744073709551615ull << 64) | 18446744073709551615ull)));
  eq(113, a, 0, q13(a), a / (U)((I)(((U)0ull << 64) | 641ull))); eq(213, a, 0, r13(a), a % (U)((I)(((U)0ull << 64) | 641ull)));
  eq(114, a, 0, q14(a), a / (U)((I)(((U)0ull << 64) | 1ull))); eq(214, a, 0, r14(a), a % (U)((I)(((U)0ull << 64) | 1ull)));
  if (a == (U)1 << 127) return;
  eq(300, a, 0, (U)sq0((I)a), (U)((I)a / ((I)(((U)0ull << 64) | 3ull)))); eq(400, a, 0, (U)sr0((I)a), (U)((I)a % ((I)(((U)0ull << 64) | 3ull))));
  eq(301, a, 0, (U)sq1((I)a), (U)((I)a / (-(I)(((U)0ull << 64) | 3ull)))); eq(401, a, 0, (U)sr1((I)a), (U)((I)a % (-(I)(((U)0ull << 64) | 3ull))));
  eq(302, a, 0, (U)sq2((I)a), (U)((I)a / ((I)(((U)0ull << 64) | 10ull)))); eq(402, a, 0, (U)sr2((I)a), (U)((I)a % ((I)(((U)0ull << 64) | 10ull))));
  eq(303, a, 0, (U)sq3((I)a), (U)((I)a / (-(I)(((U)0ull << 64) | 10ull)))); eq(403, a, 0, (U)sr3((I)a), (U)((I)a % (-(I)(((U)0ull << 64) | 10ull))));
  eq(304, a, 0, (U)sq4((I)a), (U)((I)a / (-(I)(((U)0ull << 64) | 1ull)))); eq(404, a, 0, (U)sr4((I)a), (U)((I)a % (-(I)(((U)0ull << 64) | 1ull))));
  eq(305, a, 0, (U)sq5((I)a), (U)((I)a / (-(I)(((U)5ull << 64) | 7766279631452241920ull)))); eq(405, a, 0, (U)sr5((I)a), (U)((I)a % (-(I)(((U)5ull << 64) | 7766279631452241920ull))));
  eq(306, a, 0, (U)sq6((I)a), (U)((I)a / ((I)(((U)68719476736ull << 64) | 7ull)))); eq(406, a, 0, (U)sr6((I)a), (U)((I)a % ((I)(((U)68719476736ull << 64) | 7ull))));
}
int main(void) {
  for (int i = 0; i < 300000; i++) {
    U a = pick(), b = pick();
    one(a, b);
    if (b) one(a / b * b, b), one(a / b * b - 1, b);
  }
  puts(bad ? "div128: FAIL" : "div128: ok");
  return bad != 0;
}
