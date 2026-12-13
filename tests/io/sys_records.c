/* Test the private decoder in its own translation unit, including on Linux. */
#include "clever_io.c"
#include <assert.h>
int main(void) {
  uint8_t raw[48] = {0}, out[64] = {0};
  clv_st32(raw, 40);
  clv_st32(raw + 4, 1);
  clv_st32(raw + 24, 8);
  clv_st32(raw + 28, 2);
  raw[32] = 'x';
  assert(sysio_bulk(raw, 40, 1, out, 44, false, CLV_FAIL) == 44);
  raw[32] = 'y';
  assert(out[43] == 'x' && out[0] == 4 && clv_ld16(out + 1) == 1);
  assert(sysio_bulk(raw, 40, 1, out, 43, false, CLV_FAIL) == CLV_FAIL);
  assert(sysio_bulk(raw, 40, 2, out, 64, false, CLV_FAIL) == CLV_FAIL);
  for (size_t i = 0; i < 40; i++) assert(sysio_bulk(raw, i, 1, out, 64, false, CLV_FAIL) == CLV_FAIL);
  clv_st32(raw + 4, 1 | 1024);
  assert(sysio_bulk(raw, 40, 1, out, 64, false, CLV_FAIL) == CLV_FAIL);
  clv_st32(raw + 4, 1);
  for (unsigned k = 0; k <= 28; k += 4) {
    if (k && k != 24 && k != 28) continue;
    uint32_t save = clv_ld32(raw + k);
    clv_st32(raw + k, UINT32_MAX);
    assert(sysio_bulk(raw, 40, 1, out, 64, false, CLV_FAIL) == CLV_FAIL);
    clv_st32(raw + k, save);
  }
  raw[33] = 'z';
  assert(sysio_bulk(raw, 40, 1, out, 64, false, CLV_FAIL) == CLV_FAIL);
  puts("scan record bounds and name lifetime OK");
}
