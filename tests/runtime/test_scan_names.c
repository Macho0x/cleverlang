/* Run via python3 tests/runtime/scan_names.py. Include the implementation so
 * malformed records can exercise the private decoder without filesystem I/O. */
#include "clever_io.c"
#include <assert.h>

static uint8_t fs[24];

#if defined(__APPLE__)
static void test_normalize(void) {
  uint8_t fake[100] = {0};
  assert(!clv_names_normalize(-1, fake, 1));             /* truncated header */
  assert(!clv_names_normalize(-1, fake, sizeof fake));   /* zero stride */
  fake[16] = 44;
  fake[18] = 23;
  assert(!clv_names_normalize(-1, fake, sizeof fake));   /* crosses stride */
  fake[18] = 22;
  fake[43] = 1;
  assert(!clv_names_normalize(-1, fake, sizeof fake));   /* missing NUL */

  int fd = open(getenv("CLEVER_ROOT"), O_RDONLY | O_DIRECTORY);
  assert(fd >= 0);
  memset(fake, 0, sizeof fake);
  fake[0] = 1;
  fake[16] = 32;
  fake[18] = 4;
  fake[20] = DT_UNKNOWN;
  memcpy(fake + 21, "wide", 4);
  assert(clv_names_normalize(fd, fake, 32));
  assert(fake[20] == 2);
  memset(fake, 0, sizeof fake);
  fake[0] = 1;
  fake[16] = 32;
  fake[18] = 4;
  memcpy(fake + 21, "link", 4);
  assert(clv_names_normalize(fd, fake, 32) && fake[20] == 3);
  fake[0] = 1;
  fake[20] = DT_UNKNOWN;
  memcpy(fake + 21, "a/bc", 4);
  assert(!clv_names_normalize(fd, fake, 32));
  fake[22] = 0;
  assert(!clv_names_normalize(fd, fake, 32));
  close(fd);
}
#endif

static size_t load_entries(const char *directory, size_t cap) {
  uint64_t h = clever_fs_scan_open(fs, 0, (uint8_t *)directory, strlen(directory));
  assert(h && !(h >> 63));
  uint8_t mem[131074], *buf = mem + 1;  /* deliberately unaligned */
  assert(cap <= sizeof mem - 2);
  mem[0] = mem[cap + 1] = 0xad;
  assert(clever_fs_scan_read_names(fs, h, buf, 4095) == CLV_FAIL);
  size_t records = 0;
#if defined(__APPLE__)
  const uint64_t format = CLV_NAMES_DARWIN;
#else
  const uint64_t format = 0;
#endif
  for (;;) {
    uint64_t r = clever_fs_scan_read_names(fs, h, buf, cap);
    assert(!(r >> 63) && (r & CLV_NAMES_DARWIN) == format);
    assert(mem[0] == 0xad && mem[cap + 1] == 0xad);
    size_t n = r & (CLV_NAMES_DARWIN - 1);
    assert(n <= cap);
    for (size_t k = 0; k < n;) {
      size_t rec, off;
      uint16_t len;
      uint8_t kind;
      if (format) {
        assert(n - k >= 22);
        uint16_t stride;
        memcpy(&stride, buf + k + 16, 2);
        memcpy(&len, buf + k + 18, 2);
        kind = buf[k + 20];
        rec = stride;
        off = 21;
        assert(rec >= off + len + 1 && k + rec <= n);
        for (size_t j = 0; j < 16; j++) assert(!buf[k + j]);
        for (size_t j = off + len; j < rec; j++) assert(!buf[k + j]);
        assert(kind || !len);
      } else {
        assert(n - k >= CLV_SLIM_HDR);
        kind = buf[k];
        memcpy(&len, buf + k + 1, 2);
        off = CLV_SLIM_HDR;
        rec = off + len;
        assert(kind && k + rec <= n);
      }
      if (kind) {
        printf("%d %.*s\n", kind, len, (char *)buf + k + off);
        records++;
      }
      k += rec;
    }
    if (r & CLV_SLIM_EOF) break;
    assert(n);
  }
  assert(clever_fs_scan_read_names(fs, h, buf, cap) == (CLV_SLIM_EOF | format));
  assert(!clever_fs_scan_close(fs, h));
  assert(clever_fs_scan_read_names(fs, h, buf, cap) == CLV_FAIL);
  return records;
}

/* Check every field that depends on the projection, even across refills.
 * Use an unaligned destination and guard both ends of the slice. */
static size_t packed_entries(size_t cap, int slim, int flag) {
  uint64_t h = clever_fs_scan_open(fs, 0, (uint8_t *)"wide", 4);
  assert(!(h >> 63));
  int dir = openat(clv_fs_pin_dirfd(0), "wide", O_RDONLY | O_DIRECTORY);
  assert(dir >= 0);
  uint8_t mem[131074], *buf = mem + 1;
  mem[0] = mem[cap + 1] = 0xad;
  size_t count = 0, hdr = slim ? CLV_SLIM_HDR : CLV_SCAN_HDR;
  assert(clever_fs_scan_read_full(fs, h, buf, 4095, flag) == CLV_FAIL);
  assert(clever_fs_scan_read_slim(fs, h, buf, 4095, flag) == CLV_FAIL);
  for (;;) {
    uint64_t r = slim ? clever_fs_scan_read_slim(fs, h, buf, cap, flag)
                      : clever_fs_scan_read_full(fs, h, buf, cap, flag);
    assert(mem[0] == 0xad && mem[cap + 1] == 0xad);
    size_t n = r & ~CLV_SLIM_EOF;
    assert(n <= cap);
    for (size_t k = 0; k < n;) {
      assert(n - k >= hdr);
      uint16_t len;
      memcpy(&len, buf + k + 1, 2);
      assert(len && len < 1024 && hdr + len <= n - k);
      char nm[1024];
      memcpy(nm, buf + k + hdr, len);
      nm[len] = 0;
      struct stat st;
      assert(fstatat(dir, nm, &st, AT_SYMLINK_NOFOLLOW) == 0);
      assert(buf[k] == clv_scan_kind(st.st_mode));
      if (slim) {
        uint64_t size = flag && S_ISREG(st.st_mode) ? (uint64_t)st.st_size : 0;
        assert(clv_io_ld(buf + k + 3) == size);
      } else {
        assert(clv_io_ld(buf + k + 35) == (flag ? clv_fs_stat_mtime(&st) : 0));
        if (S_ISREG(st.st_mode)) {
          assert(clv_io_ld(buf + k + 19) == (uint64_t)st.st_size);
          assert(clv_io_ld(buf + k + 27) == (uint64_t)st.st_ino);
          uint32_t links, dev;
          memcpy(&links, buf + k + 3, 4);
          memcpy(&dev, buf + k + 7, 4);
          assert(links == st.st_nlink && dev == (uint32_t)st.st_dev);
        }
      }
      count++;
      k += hdr + len;
    }
    if (r & CLV_SLIM_EOF) break;
    assert(n);
  }
  close(dir);
  assert(clever_fs_scan_read_slim(fs, h, buf, cap, flag) == CLV_SLIM_EOF);
  assert(!clever_fs_scan_close(fs, h));
  return count;
}

static void test_file(void) {
  uint8_t mem[6] = {0};
  uint64_t h = clever_fs_scan_open(fs, 0, (uint8_t *)"wide", 4);
  assert(!(h >> 63));
#define READ(name, cap) clever_fs_scan_read_file(fs, h, (uint8_t *)name, sizeof(name) - 1, mem + 1, cap)
  assert(READ("payload", 4) == 4 && !memcmp(mem, "\0data\0", 6));
  assert(READ("payload", 0) == 0);
  assert(READ("payload", UINT64_MAX) == CLV_FAIL);
  uint8_t long_name[1024];
  memset(long_name, 'x', sizeof long_name);
  assert(clever_fs_scan_read_file(fs, h, long_name, sizeof long_name, mem, 4) == CLV_FAIL);
  assert(READ("sub", 0) == CLV_FAIL - 3 && READ("sub", 4) == CLV_FAIL - 3);
  assert(READ("missing", 4) == CLV_FAIL - 2);
  assert(READ("stray", 4) == CLV_FAIL - 3 && READ("live", 4) == CLV_FAIL - 3);
  assert(READ("pipe", 4) == CLV_FAIL);
  assert(READ("..", 4) == CLV_FAIL && READ(".", 4) == CLV_FAIL);
  assert(READ("a/b", 4) == CLV_FAIL && READ("a\0b", 4) == CLV_FAIL);
  assert(!clever_fs_scan_close(fs, h));
  uint64_t h2 = clever_fs_scan_open(fs, 0, (uint8_t *)"empty", 5);
  assert(!(h2 >> 63) && h != h2 && READ("payload", 4) == CLV_FAIL);
  assert(!clever_fs_scan_close(fs, h2));
#undef READ
  if (geteuid() != 0)
    assert(clever_fs_scan_open(fs, 0, (uint8_t *)"denied", 6) == CLV_FAIL);
}

/* A parent's entry count is stale as soon as the directory changes. */
static void test_late_child(void) {
  uint8_t buf[4096];
  uint64_t h = clever_fs_scan_open(fs, 0, (uint8_t *)".", 1);
  assert(!(h >> 63));
  uint64_t r;
  do {
    r = clever_fs_scan_read_full(fs, h, buf, sizeof buf, 1);
    assert(!(r >> 63));
  } while (!(r & CLV_SLIM_EOF));
  int dir = clv_fs_pin_dirfd(0);
  assert(!mkdirat(dir, "empty/new", 0700));
  uint64_t child = clever_fs_scan_open(fs, h, (uint8_t *)"empty", 5);
  assert(!(child >> 63));
  r = clever_fs_scan_read_slim(fs, child, buf, sizeof buf, 1);
  assert((r & ~CLV_SLIM_EOF) == 14 && !memcmp(buf + 11, "new", 3));
  assert(!clever_fs_scan_close(fs, child));
  assert(!clever_fs_scan_close(fs, h));
  assert(!unlinkat(dir, "empty/new", AT_REMOVEDIR));
}

/* Two readers of a shared scan must advance a single cursor, including
 * initialization and teardown of a buffered readdir stream. Each split
 * has its own operation counter. */
typedef struct { uint64_t h; size_t count; } reader_t;
static void *read_shared(void *arg) {
  reader_t *reader = arg;
  uint8_t view[24] = {0}, buf[4096];
  for (;;) {
    uint64_t r = clever_fs_scan_read_slim(view, reader->h, buf, sizeof buf, 1);
    size_t n = r & ~CLV_SLIM_EOF;
    assert(n <= sizeof buf);
    for (size_t k = 0; k < n;) {
      assert(n - k >= CLV_SLIM_HDR);
      uint16_t len;
      memcpy(&len, buf + k + 1, 2);
      assert(len && CLV_SLIM_HDR + len <= n - k);
      reader->count++;
      k += CLV_SLIM_HDR + len;
    }
    if (r & CLV_SLIM_EOF) return NULL;
    assert(n);
  }
}

static void test_shared(size_t expected) {
  uint64_t h = clever_fs_scan_open(fs, 0, (uint8_t *)"wide", 4);
  assert(!(h >> 63));
  reader_t readers[] = {{h, 0}, {h, 0}};
  pthread_t threads[2];
  for (int i = 0; i < 2; i++) assert(!pthread_create(&threads[i], NULL, read_shared, &readers[i]));
  for (int i = 0; i < 2; i++) assert(!pthread_join(threads[i], NULL));
  assert(readers[0].count + readers[1].count == expected);
  assert(!clever_fs_scan_close(fs, h));
}

int main(int argc, char **argv) {
  assert(argc == 2);
#if defined(__APPLE__)
  test_normalize();
#endif
  assert(load_entries("empty", 4096) == 0);
  size_t cap = atoi(argv[1]);
  size_t count = load_entries("wide", cap);
  assert(count && ioCpuCount() >= 1);
  for (int slim = 0; slim <= 1; slim++)
    for (int flag = 0; flag <= 1; flag++)
      assert(packed_entries(cap, slim, flag) == count);
  test_shared(count);
  test_file();
  test_late_child();
  return 0;
}
