/* Link once against the baseline host and once against the current host.
 * Run both with CLEVER_ROOT pointing at the same unchanged directory. */
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

extern uint64_t clever_fs_scan_open(uint8_t *, uint64_t, uint8_t *, uint64_t);
extern uint64_t clever_fs_scan_read(uint8_t *, uint64_t, uint8_t *, uint64_t);
extern uint64_t clever_fs_scan_close(uint8_t *, uint64_t);

int main(void) {
  uint8_t fs[32] = {0}, buf[262144];
  uint64_t entries = 0, checksum = 0;
  for (unsigned pass = 0; pass < 200; pass++) {
    uint64_t h = clever_fs_scan_open(fs, 0, (uint8_t *)".", 1);
    assert(h != UINT64_MAX && h != UINT64_MAX - 1);
    assert(clever_fs_scan_read(fs, h, buf, 4095) == UINT64_MAX);
    for (;;) {
      uint64_t used = clever_fs_scan_read(fs, h, buf, sizeof buf);
      assert(used <= sizeof buf);
      if (!used) break;
      for (uint64_t pos = 0; pos < used;) {
        assert(used - pos >= 43);
        uint64_t len = buf[pos + 1] + 256 * buf[pos + 2];
        assert(len && len + 43 <= used - pos);
        for (uint64_t i = 0; i < 43 + len; i++) checksum = checksum * 31 + buf[pos + i];
        pos += 43 + len;
        entries++;
      }
    }
    assert(clever_fs_scan_close(fs, h) == 0);
    assert(clever_fs_scan_read(fs, h, buf, sizeof buf) == UINT64_MAX);
  }
  printf("%" PRIu64 " entries, checksum %" PRIu64 "\n", entries, checksum);
}
