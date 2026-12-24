/* Security, FD-safety, epoll/EINTR, and concurrency stress tests for
 * runtime/clever_io.c and runtime/clever_rt.c. */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include "../../runtime/clever_rt.h"

#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define CLV_FAIL UINT64_MAX
#define CLV_AGAIN (UINT64_MAX - 1)

/* Declarations of clever_io.c entry points */
extern uint64_t clever_io_clock_now(uint8_t *a0);
extern uint64_t clever_io_wall_now(uint8_t *a0);
extern uint64_t clever_io_random(uint8_t *a0);
extern uint64_t clever_fs_open(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t mode);
extern uint64_t clever_fs_read(uint8_t *fs, uint64_t h, uint8_t *buf, uint64_t n);
extern uint64_t clever_fs_write(uint8_t *fs, uint64_t h, uint8_t *src, uint64_t n);
extern uint64_t clever_fs_read_at(uint8_t *fs, uint64_t h, uint64_t off, uint8_t *buf, uint64_t n);
extern uint64_t clever_fs_write_at(uint8_t *fs, uint64_t h, uint64_t off, uint8_t *src, uint64_t n);
extern uint64_t clever_fs_seek(uint8_t *fs, uint64_t h, uint64_t off);
extern uint64_t clever_fs_truncate(uint8_t *fs, uint64_t h, uint64_t len);
extern uint64_t clever_fs_sync(uint8_t *fs, uint64_t h);
extern uint64_t clever_fs_sync_dir(uint8_t *fs, uint8_t *p, uint64_t n);
extern uint64_t clever_fs_rename(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *q, uint64_t m);
extern uint64_t clever_fs_mtime(uint8_t *fs, uint8_t *p, uint64_t n);
extern uint64_t clever_fs_close(uint8_t *fs, uint64_t h);
extern uint64_t clever_fs_size(uint8_t *fs, uint8_t *p, uint64_t n);
extern uint64_t clever_fs_file_size(uint8_t *fs, uint8_t *p, uint64_t n);
extern uint64_t clever_fs_stat(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *rec, uint64_t m);
extern uint64_t clever_fs_read_link(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *buf, uint64_t m);
extern uint64_t clever_fs_is_dir(uint8_t *fs, uint8_t *p, uint64_t n);
extern uint64_t clever_fs_create(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t perm);
extern uint64_t clever_fs_set_mode(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t perm);
extern uint64_t clever_fs_copy_owner(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *q, uint64_t m);
extern uint64_t clever_fs_mkdir(uint8_t *fs, uint8_t *p, uint64_t n);
extern uint64_t clever_fs_remove(uint8_t *fs, uint8_t *p, uint64_t n);
extern uint64_t clever_fs_entry(uint8_t *fs, uint8_t *p, uint64_t n, uint64_t k, uint8_t *name, uint64_t m);
extern uint64_t clever_fs_open_dir(uint8_t *fs, uint8_t *p, uint64_t n);
extern uint64_t clever_fs_scan_unlink(uint8_t *fs, uint64_t h, uint8_t *p, uint64_t n, uint64_t dir);
extern uint64_t clever_fs_scan_open(uint8_t *fs, uint64_t h, uint8_t *p, uint64_t n);
extern uint64_t clever_fs_scan_close(uint8_t *fs, uint64_t h);
extern uint64_t clever_fs_scan_open_file(uint8_t *fs, uint64_t h, uint8_t *p, uint64_t n);
extern uint64_t clever_fs_close_dir(uint8_t *fs);
extern uint64_t clever_fs_move_to(uint8_t *fs, uint8_t *p, uint64_t n, uint8_t *to, uint8_t *q, uint64_t m);

extern uint64_t clever_net_connect(uint8_t *net, uint8_t *host, uint64_t n, uint64_t port);
extern uint64_t clever_net_connect_timeout(uint8_t *net, uint8_t *host, uint64_t n, uint64_t port, uint64_t ms);
extern uint64_t clever_net_listen(uint8_t *net, uint64_t port);
extern uint64_t clever_net_listen_on(uint8_t *net, uint8_t *addr, uint64_t n, uint64_t port);
extern uint64_t clever_net_port(uint8_t *net, uint64_t l);
extern uint64_t clever_net_accept(uint8_t *net, uint64_t l);
extern uint64_t clever_net_recv(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n);
extern uint64_t clever_net_send(uint8_t *net, uint64_t c, uint8_t *src, uint64_t n);
extern uint64_t clever_net_recv_timeout(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n, uint64_t ms);
extern uint64_t clever_net_shutdown(uint8_t *net, uint64_t c);
extern uint64_t clever_net_set_nodelay(uint8_t *net, uint64_t c, uint64_t on);
extern uint64_t clever_net_peer_addr(uint8_t *net, uint64_t c, uint8_t *buf, uint64_t n);
extern uint64_t clever_net_close(uint8_t *net, uint64_t h);
extern uint64_t clever_net_poller(uint8_t *net);
extern uint64_t clever_net_watch(uint8_t *net, uint64_t p, uint64_t h, uint64_t interest);
extern uint64_t clever_net_wait(uint8_t *net, uint64_t p, uint8_t *evs, uint64_t n, uint64_t ms);
extern uint64_t clever_net_pair(uint8_t *net);

static void st64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static uint64_t ld64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

static void write_file_raw(const char *path, const char *data) {
  int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0600);
  assert(fd >= 0);
  size_t len = strlen(data);
  assert(write(fd, data, len) == (ssize_t)len);
  close(fd);
}

static int file_exists_raw(const char *path) {
  struct stat st;
  return lstat(path, &st) == 0;
}

static void assert_file_content(const char *path, const char *want) {
  int fd = open(path, O_RDONLY);
  assert(fd >= 0);
  char buf[128] = {0};
  ssize_t r = read(fd, buf, sizeof buf - 1);
  close(fd);
  assert(r == (ssize_t)strlen(want));
  assert(memcmp(buf, want, (size_t)r) == 0);
}

static uint64_t fs_open_s(uint8_t *fs, const char *s, uint64_t mode) {
  return clever_fs_open(fs, (uint8_t *)s, strlen(s), mode);
}

/* ---- (a) Symlink sandbox escape & directory cache tests ---- */
static void test_symlink_sandbox(void) {
  char base[] = "/tmp/clv_rt_sb_XXXXXX";
  assert(mkdtemp(base) != NULL);
  char outside[256], root[256], path[512], target[512];
  snprintf(outside, sizeof outside, "%s/outside", base);
  snprintf(root, sizeof root, "%s/root", base);
  assert(mkdir(outside, 0700) == 0);
  assert(mkdir(root, 0700) == 0);

  snprintf(path, sizeof path, "%s/secret.txt", outside);
  write_file_raw(path, "TOPSECRET");
  snprintf(path, sizeof path, "%s/victim.txt", outside);
  write_file_raw(path, "KEEPME");

  snprintf(path, sizeof path, "%s/inside.txt", root);
  write_file_raw(path, "1234567");
  snprintf(path, sizeof path, "%s/empty_dir", root);
  assert(mkdir(path, 0700) == 0);

  /* Symlinks attempting escape */
  snprintf(target, sizeof target, "%s/secret.txt", outside);
  snprintf(path, sizeof path, "%s/sym_abs_file", root);
  assert(symlink(target, path) == 0);

  snprintf(path, sizeof path, "%s/sym_rel_file", root);
  assert(symlink("../outside/secret.txt", path) == 0);

  snprintf(path, sizeof path, "%s/sym_abs_dir", root);
  assert(symlink(outside, path) == 0);

  snprintf(path, sizeof path, "%s/sym_rel_dir", root);
  assert(symlink("../outside", path) == 0);

  snprintf(target, sizeof target, "%s/evil_new.txt", outside);
  snprintf(path, sizeof path, "%s/sym_dangling_out", root);
  assert(symlink(target, path) == 0);

  /* Confined internal symlinks (matching tests/io/sysfs.clvr `links`) */
  snprintf(path, sizeof path, "%s/sym_internal", root);
  assert(symlink("inside.txt", path) == 0);
  snprintf(path, sizeof path, "%s/sym_dangling_in", root);
  assert(symlink("missing_in", path) == 0);
  snprintf(path, sizeof path, "%s/sym_cyclic", root);
  assert(symlink("sym_cyclic", path) == 0);

  assert(setenv("CLEVER_ROOT", root, 1) == 0);
  uint8_t fs[24] = {0};

  /* Open blocked on all escape symlinks and direct symlinks (all modes 0..3) */
  const char *bad_opens[] = {
    "sym_abs_file", "sym_rel_file", "sym_abs_dir/secret.txt", "sym_rel_dir/secret.txt",
    "sym_abs_dir/created.txt", "sym_rel_dir/created.txt", "sym_dangling_out",
    "sym_internal", "sym_dangling_in", "sym_cyclic", "../outside/secret.txt", "/etc/passwd"
  };
  for (size_t i = 0; i < sizeof bad_opens / sizeof bad_opens[0]; i++) {
    for (uint64_t mode = 0; mode <= 3; mode++) {
      assert(fs_open_s(fs, bad_opens[i], mode) == 0);
    }
  }

  /* Mkdir blocked through symlink dirs or over symlink */
  assert(clever_fs_mkdir(fs, (uint8_t *)"sym_abs_dir/sub", 15) == CLV_FAIL);
  assert(clever_fs_mkdir(fs, (uint8_t *)"sym_rel_dir/sub", 15) == CLV_FAIL);
  assert(clever_fs_mkdir(fs, (uint8_t *)"sym_dangling_out", 16) == CLV_FAIL);

  /* Remove blocked through symlink dirs and on symlinks themselves */
  assert(clever_fs_remove(fs, (uint8_t *)"sym_abs_dir/victim.txt", 22) == CLV_FAIL);
  assert(clever_fs_remove(fs, (uint8_t *)"sym_rel_dir/victim.txt", 22) == CLV_FAIL);
  assert(clever_fs_remove(fs, (uint8_t *)"sym_abs_file", 12) == CLV_FAIL);
  assert(clever_fs_remove(fs, (uint8_t *)"sym_abs_dir", 11) == CLV_FAIL);

  /* Rename blocked to/from symlinks or through symlink dirs */
  assert(clever_fs_rename(fs, (uint8_t *)"inside.txt", 10, (uint8_t *)"sym_abs_dir/pwn", 15) == CLV_FAIL);
  assert(clever_fs_rename(fs, (uint8_t *)"inside.txt", 10, (uint8_t *)"sym_rel_dir/pwn", 15) == CLV_FAIL);
  assert(clever_fs_rename(fs, (uint8_t *)"inside.txt", 10, (uint8_t *)"sym_abs_file", 12) == CLV_FAIL);
  assert(clever_fs_rename(fs, (uint8_t *)"inside.txt", 10, (uint8_t *)"sym_dangling_out", 16) == CLV_FAIL);
  assert(clever_fs_rename(fs, (uint8_t *)"sym_abs_file", 12, (uint8_t *)"stolen.txt", 10) == CLV_FAIL);
  assert(clever_fs_rename(fs, (uint8_t *)"sym_abs_dir/secret.txt", 22, (uint8_t *)"stolen.txt", 10) == CLV_FAIL);

  /* create, set_mode and copy_owner: never over, through or on a link */
  for (size_t i = 0; i < sizeof bad_opens / sizeof bad_opens[0]; i++) {
    uint8_t *s = (uint8_t *)bad_opens[i];
    uint64_t n = strlen(bad_opens[i]);
    assert(clever_fs_create(fs, s, n, 0600) == 0);
    assert(clever_fs_set_mode(fs, s, n, 0777) == CLV_FAIL);
    assert(clever_fs_copy_owner(fs, s, n, (uint8_t *)"inside.txt", 10) == CLV_FAIL);
    assert(clever_fs_copy_owner(fs, (uint8_t *)"inside.txt", 10, s, n) == CLV_FAIL);
  }
  {
    struct stat st;
    snprintf(path, sizeof path, "%s/secret.txt", outside);
    assert(stat(path, &st) == 0 && (st.st_mode & 07777) != 0777);
    snprintf(path, sizeof path, "%s/evil_new.txt", outside);
    assert(access(path, F_OK) != 0);
    uint64_t made = clever_fs_create(fs, (uint8_t *)"own", 3, 0600);
    assert(made != 0 && clever_fs_create(fs, (uint8_t *)"own", 3, 0600) == 0);
    assert(clever_fs_set_mode(fs, (uint8_t *)"own", 3, 0751) == 0);
    assert(clever_fs_copy_owner(fs, (uint8_t *)"inside.txt", 10, (uint8_t *)"own", 3) == 0);
    snprintf(path, sizeof path, "%s/own", root);
    assert(stat(path, &st) == 0 && (st.st_mode & 07777) == 0751);
    assert(clever_fs_close(fs, made) == 0);
    assert(clever_fs_remove(fs, (uint8_t *)"own", 3) == 0);
  }

  /* open_dir, sync_dir, entry, is_dir, mtime blocked on symlinks */
  assert(clever_fs_open_dir(fs, (uint8_t *)"sym_abs_dir", 11) == CLV_FAIL);
  assert(clever_fs_open_dir(fs, (uint8_t *)"sym_rel_dir", 11) == CLV_FAIL);
  assert(clever_fs_sync_dir(fs, (uint8_t *)"sym_abs_dir", 11) == CLV_FAIL);
  assert(clever_fs_is_dir(fs, (uint8_t *)"sym_abs_dir", 11) == 0);
  assert(clever_fs_mtime(fs, (uint8_t *)"sym_abs_file", 12) == CLV_FAIL);
  assert(clever_fs_mtime(fs, (uint8_t *)"sym_abs_dir/secret.txt", 22) == CLV_FAIL);

  /* scanUnlink: one name, never through a link, a link itself never what it points to */
  assert(clever_fs_scan_unlink(fs, 0, (uint8_t *)"sym_abs_dir/secret.txt", 22, 0) == CLV_FAIL);
  assert(clever_fs_scan_unlink(fs, 0, (uint8_t *)"sym_abs_dir", 11, 1) == CLV_FAIL);
  assert(clever_fs_scan_unlink(fs, 0, (uint8_t *)"..", 2, 1) == CLV_FAIL);
  assert(clever_fs_scan_unlink(fs, 0, (uint8_t *)"empty_dir", 9, 0) == CLV_FAIL);
  assert(clever_fs_scan_unlink(fs, 0, (uint8_t *)"sym_abs_dir", 11, 0) == 0);
  snprintf(path, sizeof path, "%s/secret.txt", outside);
  assert(access(path, F_OK) == 0);
  snprintf(path, sizeof path, "%s/sym_abs_dir", root);
  assert(symlink(outside, path) == 0);
  {
    uint8_t ro[24] = {0};
    ro[8] = 1;
    assert(clever_fs_scan_unlink(ro, 0, (uint8_t *)"inside.txt", 10, 0) == CLV_FAIL);
  }

  /* moveTo: from a path below the view (never through a link) to one name in another view's
   * folder, never replacing, both views writable */
  {
    uint8_t box[24] = {0};
    assert(clever_fs_mkdir(fs, (uint8_t *)"box", 3) == 0);
    uint64_t bd = clever_fs_open_dir(fs, (uint8_t *)"box", 3);
    assert(bd != CLV_FAIL);
    memcpy(box, &bd, 8);
    assert(clever_fs_move_to(fs, (uint8_t *)"sym_abs_dir/secret.txt", 22, box, (uint8_t *)"s", 1) == CLV_FAIL);
    assert(clever_fs_move_to(fs, (uint8_t *)"inside.txt", 10, box, (uint8_t *)"../x", 4) == CLV_FAIL);
    assert(clever_fs_move_to(fs, (uint8_t *)"inside.txt", 10, box, (uint8_t *)"..", 2) == CLV_FAIL);
    box[8] = 1;
    assert(clever_fs_move_to(fs, (uint8_t *)"inside.txt", 10, box, (uint8_t *)"in", 2) == CLV_FAIL);
    box[8] = 0;
    assert(clever_fs_move_to(fs, (uint8_t *)"sym_abs_file", 12, box, (uint8_t *)"link", 4) == 0);
    snprintf(path, sizeof path, "%s/box/link", root);
    struct stat lst;
    assert(lstat(path, &lst) == 0 && S_ISLNK(lst.st_mode));
    snprintf(path, sizeof path, "%s/secret.txt", outside);
    assert(access(path, F_OK) == 0);
    assert(clever_fs_move_to(fs, (uint8_t *)"sym_rel_file", 12, box, (uint8_t *)"link", 4) == CLV_FAIL - 1);
    assert(clever_fs_move_to(box, (uint8_t *)"link", 4, fs, (uint8_t *)"sym_abs_file", 12) == 0);
  }
  uint8_t namebuf[64];
  assert(clever_fs_entry(fs, (uint8_t *)"sym_abs_dir", 11, 0, namebuf, sizeof namebuf) == CLV_FAIL);
  assert(clever_fs_entry(fs, (uint8_t *)"sym_rel_dir", 11, 0, namebuf, sizeof namebuf) == CLV_FAIL);

  /* size / file_size: escape symlinks blocked, confined relative symlink works */
  assert(clever_fs_size(fs, (uint8_t *)"sym_abs_file", 12) == CLV_FAIL);
  assert(clever_fs_size(fs, (uint8_t *)"sym_rel_file", 12) == CLV_FAIL);
  assert(clever_fs_size(fs, (uint8_t *)"sym_abs_dir/secret.txt", 22) == CLV_FAIL);
  assert(clever_fs_file_size(fs, (uint8_t *)"sym_abs_file", 12) == CLV_FAIL);
  assert(clever_fs_file_size(fs, (uint8_t *)"sym_rel_file", 12) == CLV_FAIL);
  assert(clever_fs_file_size(fs, (uint8_t *)"sym_dangling_out", 16) == CLV_FAIL);
  assert(clever_fs_size(fs, (uint8_t *)"sym_internal", 12) == 7);
  assert(clever_fs_file_size(fs, (uint8_t *)"sym_internal", 12) == 7);
  assert(clever_fs_file_size(fs, (uint8_t *)"sym_dangling_in", 15) == CLV_FAIL);
  assert(clever_fs_file_size(fs, (uint8_t *)"sym_cyclic", 10) == CLV_FAIL);
  assert(clever_fs_file_size(fs, (uint8_t *)"no_such_file", 12) == CLV_FAIL - 1);

  /* stat / read_link: the last component is a link itself (lstat, readlinkat), and no other
   * component is ever a link, so nothing outside the root is reached or described */
  {
    uint8_t rec[24];
    const char *as_links[] = { "sym_abs_file", "sym_rel_file", "sym_abs_dir", "sym_rel_dir",
                               "sym_dangling_out", "sym_internal", "sym_cyclic" };
    for (size_t i = 0; i < sizeof as_links / sizeof as_links[0]; i++) {
      memset(rec, 0xA5, sizeof rec);
      assert(clever_fs_stat(fs, (uint8_t *)as_links[i], strlen(as_links[i]), rec, 24) == 24);
      assert(rec[0] == 3 && rec[1] == 0 && rec[2] == 0 && rec[3] == 0);
    }
    const char *beyond[] = { "sym_abs_dir/secret.txt", "sym_rel_dir/secret.txt",
                             "sym_abs_dir/victim.txt", "../outside/secret.txt", "/etc/passwd",
                             "inside.txt/x", "no_such_file", "", "a//b", "./inside.txt" };
    for (size_t i = 0; i < sizeof beyond / sizeof beyond[0]; i++) {
      assert(clever_fs_stat(fs, (uint8_t *)beyond[i], strlen(beyond[i]), rec, 24) == CLV_FAIL);
      assert(clever_fs_read_link(fs, (uint8_t *)beyond[i], strlen(beyond[i]), rec, 24) == CLV_FAIL);
    }
    assert(clever_fs_stat(fs, (uint8_t *)"inside.txt", 10, rec, 24) == 24);
    assert(rec[0] == 1 && ld64(rec + 8) == 7);
    uint32_t mode;
    memcpy(&mode, rec + 4, 4);
    assert(mode == 0600);
    assert(ld64(rec + 16) == clever_fs_mtime(fs, (uint8_t *)"inside.txt", 10));
    assert(clever_fs_stat(fs, (uint8_t *)"empty_dir", 9, rec, 24) == 24 && rec[0] == 2);
    assert(clever_fs_stat(fs, (uint8_t *)".", 1, rec, 24) == 24 && rec[0] == 2);
    uint8_t one = 0;
    assert(clever_fs_stat(fs, (uint8_t *)"inside.txt", 10, &one, 1) == 24 && one == 1);

    char lb[600];
    snprintf(target, sizeof target, "%s/secret.txt", outside);
    uint64_t r = clever_fs_read_link(fs, (uint8_t *)"sym_abs_file", 12, (uint8_t *)lb, sizeof lb);
    assert(r == strlen(target) && memcmp(lb, target, r) == 0);
    r = clever_fs_read_link(fs, (uint8_t *)"sym_rel_dir", 11, (uint8_t *)lb, sizeof lb);
    assert(r == 10 && memcmp(lb, "../outside", 10) == 0);
    /* a short buffer: what fits, and the whole length */
    memset(lb, 0, sizeof lb);
    assert(clever_fs_read_link(fs, (uint8_t *)"sym_rel_dir", 11, (uint8_t *)lb, 3) == 10);
    assert(memcmp(lb, "../", 3) == 0 && lb[3] == 0);
    assert(clever_fs_read_link(fs, (uint8_t *)"sym_cyclic", 10, (uint8_t *)lb, sizeof lb) == 10);
    assert(clever_fs_read_link(fs, (uint8_t *)"inside.txt", 10, (uint8_t *)lb, sizeof lb) == CLV_FAIL);
    assert(clever_fs_read_link(fs, (uint8_t *)"empty_dir", 9, (uint8_t *)lb, sizeof lb) == CLV_FAIL);
    assert(clever_fs_read_link(fs, (uint8_t *)".", 1, (uint8_t *)lb, sizeof lb) == CLV_FAIL);
  }

  /* Verify outside files completely untouched and nothing created outside */
  snprintf(path, sizeof path, "%s/secret.txt", outside);
  assert_file_content(path, "TOPSECRET");
  snprintf(path, sizeof path, "%s/victim.txt", outside);
  assert_file_content(path, "KEEPME");
  snprintf(path, sizeof path, "%s/evil_new.txt", outside);
  assert(!file_exists_raw(path));
  snprintf(path, sizeof path, "%s/created.txt", outside);
  assert(!file_exists_raw(path));
  snprintf(path, sizeof path, "%s/sub", outside);
  assert(!file_exists_raw(path));
  snprintf(path, sizeof path, "%s/pwn", outside);
  assert(!file_exists_raw(path));

  /* Empty directory listing: must NOT trigger qsort(NULL, 0, ...) UB! */
  assert(clever_fs_entry(fs, (uint8_t *)"empty_dir", 9, 0, namebuf, sizeof namebuf) == CLV_FAIL);

  /* Populate directory and verify cached sorted enumeration + cache invalidation */
  assert(clever_fs_mkdir(fs, (uint8_t *)"many", 4) == 0);
  for (int i = 0; i < 40; i++) {
    char fn[32];
    snprintf(fn, sizeof fn, "many/f%02d", 39 - i);
    uint64_t h = fs_open_s(fs, fn, 1);
    assert(h != 0);
    /* Verify FD_CLOEXEC is set */
    assert((fcntl((int)(h - 1), F_GETFD) & FD_CLOEXEC) != 0);
    assert(clever_fs_close(fs, h) == 0);
  }
  for (uint64_t k = 0; k < 40; k++) {
    char want[16];
    snprintf(want, sizeof want, "f%02llu", (unsigned long long)k);
    uint64_t r = clever_fs_entry(fs, (uint8_t *)"many", 4, k, namebuf, sizeof namebuf);
    assert(r == strlen(want));
    assert(memcmp(namebuf, want, r) == 0);
  }
  assert(clever_fs_entry(fs, (uint8_t *)"many", 4, 40, namebuf, sizeof namebuf) == CLV_FAIL);
  /* Remove f00 -> cache invalidated */
  assert(clever_fs_remove(fs, (uint8_t *)"many/f00", 8) == 0);
  uint64_t r0 = clever_fs_entry(fs, (uint8_t *)"many", 4, 0, namebuf, sizeof namebuf);
  assert(r0 == 3 && memcmp(namebuf, "f01", 3) == 0);

  /* Verify normal read/write/rename inside sandbox works */
  uint64_t h = fs_open_s(fs, "ok.txt", 3);
  assert(h != 0);
  assert(clever_fs_write(fs, h, (uint8_t *)"hello", 5) == 5);
  assert(clever_fs_seek(fs, h, 0) == 0);
  uint8_t rbuf[16] = {0};
  assert(clever_fs_read(fs, h, rbuf, 5) == 5);
  assert(memcmp(rbuf, "hello", 5) == 0);
  assert(clever_fs_close(fs, h) == 0);
  assert(clever_fs_rename(fs, (uint8_t *)"ok.txt", 6, (uint8_t *)"ok2.txt", 7) == 0);
  assert(clever_fs_size(fs, (uint8_t *)"ok2.txt", 7) == 5);
  assert(clever_fs_remove(fs, (uint8_t *)"ok2.txt", 7) == 0);
}

/* ---- (a2) Paths of several components (one open where the system has it, else the walk:
 * run again with CLEVER_FS_WALK=1), shared folder handles, listings read in order ---- */
static void test_fs_paths(void) {
  const char *root = getenv("CLEVER_ROOT"); /* the root of test_symlink_sandbox */
  assert(root);
  char path[600], outside[600];
  snprintf(outside, sizeof outside, "%s/../outside", root);
  uint8_t fs[24] = {0};
  assert(clever_fs_mkdir(fs, (uint8_t *)"p", 1) == 0);
  assert(clever_fs_mkdir(fs, (uint8_t *)"p/a", 3) == 0);
  assert(clever_fs_mkdir(fs, (uint8_t *)"p/a/b", 5) == 0);
  assert(clever_fs_mkdir(fs, (uint8_t *)"p/a/b/c", 7) == 0);
  uint64_t h = fs_open_s(fs, "p/a/b/c/f.txt", 1);
  assert(h != 0);
  assert(clever_fs_write(fs, h, (uint8_t *)"abc", 3) == 3);
  assert(clever_fs_close(fs, h) == 0);
  snprintf(path, sizeof path, "%s/p/a/out", root);   /* a link out of the root */
  assert(symlink(outside, path) == 0);
  snprintf(path, sizeof path, "%s/p/a/in", root);    /* a link that stays inside */
  assert(symlink("b", path) == 0);
  snprintf(path, sizeof path, "%s/p/a/b/c/lf", root);
  assert(symlink("f.txt", path) == 0);

  /* found through several components */
  assert(clever_fs_file_size(fs, (uint8_t *)"p/a/b/c/f.txt", 13) == 3);
  assert(clever_fs_file_size(fs, (uint8_t *)"p/a/b/c/lf", 10) == 3); /* a confined last link */
  assert(clever_fs_is_dir(fs, (uint8_t *)"p/a/b/c", 7) == 1);
  assert(clever_fs_mtime(fs, (uint8_t *)"p/a/b/c/f.txt", 13) != CLV_FAIL);
  /* missing (fileSize says so), and not a folder on the way (it does not) */
  assert(clever_fs_file_size(fs, (uint8_t *)"p/a/nope/f.txt", 14) == CLV_FAIL - 1);
  assert(clever_fs_file_size(fs, (uint8_t *)"p/a/b/c/f.txt/x", 15) == CLV_FAIL);
  /* never through a link, wherever it is on the path, in or out of the root */
  const char *through[] = {"p/a/out/secret.txt", "p/a/in/c/f.txt", "p/a/in/c"};
  for (size_t i = 0; i < 3; i++) {
    uint64_t n = strlen(through[i]);
    for (uint64_t mode = 0; mode <= 3; mode++) assert(fs_open_s(fs, through[i], mode) == 0);
    assert(clever_fs_file_size(fs, (uint8_t *)through[i], n) == CLV_FAIL);
    assert(clever_fs_is_dir(fs, (uint8_t *)through[i], n) == 0);
    assert(clever_fs_mtime(fs, (uint8_t *)through[i], n) == CLV_FAIL);
    assert(clever_fs_open_dir(fs, (uint8_t *)through[i], n) == CLV_FAIL);
    assert(clever_fs_mkdir(fs, (uint8_t *)through[i], n) == CLV_FAIL);
    assert(clever_fs_remove(fs, (uint8_t *)through[i], n) == CLV_FAIL);
    uint8_t nb[64];
    assert(clever_fs_entry(fs, (uint8_t *)through[i], n, 0, nb, sizeof nb) == CLV_FAIL);
  }
  assert(clever_fs_open_dir(fs, (uint8_t *)"p/a/in", 6) == CLV_FAIL);
  assert(clever_fs_open_dir(fs, (uint8_t *)"p/a/b/c/lf", 10) == CLV_FAIL);
  assert(clever_fs_open_dir(fs, (uint8_t *)"p/a/b/c/f.txt", 13) == CLV_FAIL);
  snprintf(path, sizeof path, "%s/secret.txt", outside);
  assert_file_content(path, "TOPSECRET");

  /* the same folder by any route is one handle; a view below it reaches only below it */
  uint64_t d1 = clever_fs_open_dir(fs, (uint8_t *)"p/a/b", 5);
  uint64_t d2 = clever_fs_open_dir(fs, (uint8_t *)"p/a/b", 5);
  assert(d1 != CLV_FAIL && d1 == d2);
  uint8_t va[24] = {0};
  uint64_t da = clever_fs_open_dir(fs, (uint8_t *)"p/a", 3);
  assert(da != CLV_FAIL && da != d1);
  st64(va, da);
  assert(clever_fs_open_dir(va, (uint8_t *)"b", 1) == d1);
  uint8_t vb[24] = {0};
  st64(vb, d1);
  assert(clever_fs_file_size(vb, (uint8_t *)"c/f.txt", 7) == 3);
  assert(clever_fs_open_dir(vb, (uint8_t *)"c", 1) != d1);
  assert(fs_open_s(vb, "c/f.txt", 0) != 0 && fs_open_s(vb, "../a/b/c/f.txt", 0) == 0);
  /* a read-only view stays read-only when it shares a handle */
  uint8_t ro[24] = {0};
  st64(ro, d1);
  ro[8] = 1;
  assert(clever_fs_mkdir(ro, (uint8_t *)"c/no", 4) == CLV_FAIL);
  assert(fs_open_s(ro, "c/f.txt", 1) == 0);

  /* a listing read in order, then changed by this program or by another: read afresh */
  uint8_t nb[64];
  for (int round = 0; round < 3; round++) {
    uint64_t want = (uint64_t)(round == 0 ? 1 : round == 1 ? 2 : 3); /* c, then d, then e */
    uint64_t k = 0;
    while (clever_fs_entry(vb, (uint8_t *)".", 1, k, nb, sizeof nb) != CLV_FAIL) k++;
    assert(k == want);
    if (round == 0) assert(clever_fs_mkdir(vb, (uint8_t *)"d", 1) == 0);
    if (round == 1) {
      snprintf(path, sizeof path, "%s/p/a/b/e", root);
      assert(mkdir(path, 0700) == 0);
    }
  }
  assert(clever_fs_entry(vb, (uint8_t *)".", 1, 2, nb, sizeof nb) == 1 && nb[0] == 'e');
  assert(clever_fs_entry(vb, (uint8_t *)".", 1, 0, nb, sizeof nb) == 1 && nb[0] == 'c');

  /* a folder that may be entered but not listed, on the way: names below it are reached
   * (both with one open and with the walk) */
  if (geteuid() != 0) {
    snprintf(path, sizeof path, "%s/p/a", root);
    assert(chmod(path, 0311) == 0);
    assert(clever_fs_file_size(fs, (uint8_t *)"p/a/b/c/f.txt", 13) == 3);
    assert(fs_open_s(fs, "p/a/b/c/f.txt", 0) != 0);
    assert(clever_fs_entry(fs, (uint8_t *)"p/a", 3, 0, nb, sizeof nb) == CLV_FAIL);
    assert(chmod(path, 0700) == 0);
  }
}

/* ---- (a3) Files opened in a listing's folder (scanOpenFile), views released (closeDir) ---- */
static uint64_t sof(uint8_t *fs, uint64_t h, const char *nm) {
  return clever_fs_scan_open_file(fs, h, (uint8_t *)nm, strlen(nm));
}
static uint64_t scan_s(uint8_t *fs, uint64_t h, const char *nm) {
  return clever_fs_scan_open(fs, h, (uint8_t *)nm, strlen(nm));
}
/* the file of handle f read whole (and closed) equals `want` */
static int read_is(uint8_t *fs, uint64_t f, const char *want) {
  uint8_t b[64] = {0};
  uint64_t r = clever_fs_read(fs, f, b, sizeof b);
  assert(clever_fs_close(fs, f) == 0);
  return r == strlen(want) && memcmp(b, want, r) == 0;
}
static int open_fds(void) {
  int n = 0;
  for (int fd = 0; fd < 4096; fd++) if (fcntl(fd, F_GETFD) != -1) n++;
  return n;
}

static void test_scan_files(void) {
  const char *root = getenv("CLEVER_ROOT"); /* the root of test_symlink_sandbox */
  assert(root);
  char path[600];
  uint8_t fs[24] = {0};
  /* one name in the view's own folder: a regular file only, never a link */
  uint64_t f = sof(fs, 0, "inside.txt");
  assert(f < CLV_FAIL - 3);
  assert((fcntl((int)(f - 1), F_GETFD) & FD_CLOEXEC) != 0);
  assert(clever_fs_write(fs, f, (uint8_t *)"x", 1) == CLV_FAIL); /* read only */
  assert(read_is(fs, f, "1234567"));
  const char *links[] = {"sym_internal", "sym_abs_file", "sym_rel_file", "sym_dangling_in",
                         "sym_dangling_out", "sym_cyclic", "sym_abs_dir", "sym_rel_dir"};
  for (size_t i = 0; i < sizeof links / sizeof links[0]; i++) assert(sof(fs, 0, links[i]) == CLV_FAIL - 3);
  assert(sof(fs, 0, "no_such_file") == CLV_FAIL - 2);
  const char *bad[] = {"empty_dir", ".", "..", "sym_abs_dir/secret.txt", "p/a/b/c/f.txt",
                       "../outside/secret.txt", "/etc/passwd", "inside.txt/"};
  for (size_t i = 0; i < sizeof bad / sizeof bad[0]; i++) assert(sof(fs, 0, bad[i]) == CLV_FAIL);
  assert(clever_fs_scan_open_file(fs, 0, (uint8_t *)"inside.txt\0x", 12) == CLV_FAIL);
  assert(clever_fs_scan_open_file(fs, 0, (uint8_t *)"", 0) == CLV_FAIL);
  /* a FIFO is not opened (and the open does not wait for a writer) */
  snprintf(path, sizeof path, "%s/fifo", root);
  assert(mkfifo(path, 0600) == 0);
  assert(sof(fs, 0, "fifo") == CLV_FAIL);
  /* a read-only view opens to read */
  uint8_t ro[24] = {0};
  ro[8] = 1;
  f = sof(ro, 0, "inside.txt");
  assert(f < CLV_FAIL - 3 && read_is(ro, f, "1234567"));

  /* in a scan's folder (test_fs_paths made p/a/b/c/f.txt, p/a/in -> b, p/a/out -> outside) */
  uint64_t hp = scan_s(fs, 0, "p");
  assert(hp < CLV_FAIL - 1);
  uint64_t ha = scan_s(fs, hp, "a");
  assert(ha < CLV_FAIL - 1);
  assert(sof(fs, ha, "in") == CLV_FAIL - 3 && sof(fs, ha, "out") == CLV_FAIL - 3);
  assert(sof(fs, ha, "b") == CLV_FAIL && sof(fs, ha, "..") == CLV_FAIL);
  uint64_t hb = scan_s(fs, ha, "b");
  uint64_t hc = scan_s(fs, hb, "c");
  assert(hb < CLV_FAIL - 1 && hc < CLV_FAIL - 1);
  f = sof(fs, hc, "f.txt");
  assert(f < CLV_FAIL - 3 && read_is(fs, f, "abc"));
  assert(sof(fs, hc, "lf") == CLV_FAIL - 3);
  f = sof(ro, hc, "f.txt"); /* the handle is the root's: any view of the root uses it */
  assert(f < CLV_FAIL - 3 && read_is(ro, f, "abc"));
  /* never through a view of another folder */
  uint8_t vp[24] = {0};
  uint64_t dp = clever_fs_open_dir(fs, (uint8_t *)"p", 1);
  assert(dp != CLV_FAIL);
  st64(vp, dp);
  assert(sof(vp, hc, "f.txt") == CLV_FAIL);
  /* nor after the scan is closed */
  assert(clever_fs_scan_close(fs, hc) == 0);
  assert(sof(fs, hc, "f.txt") == CLV_FAIL);
  assert(clever_fs_scan_close(fs, hb) == 0 && clever_fs_scan_close(fs, ha) == 0 &&
         clever_fs_scan_close(fs, hp) == 0);

  /* release: one view less per call; the last closes the descriptor; then the handle fails */
  assert(clever_fs_mkdir(fs, (uint8_t *)"rel", 3) == 0);
  assert(clever_fs_mkdir(fs, (uint8_t *)"rel/x", 5) == 0);
  uint64_t w = fs_open_s(fs, "rel/x/id", 1);
  assert(w != 0 && clever_fs_write(fs, w, (uint8_t *)"rx", 2) == 2 && clever_fs_close(fs, w) == 0);
  int fds0 = open_fds();
  uint64_t r1 = clever_fs_open_dir(fs, (uint8_t *)"rel/x", 5);
  uint64_t r2 = clever_fs_open_dir(fs, (uint8_t *)"rel/x", 5);
  assert(r1 != CLV_FAIL && r1 == r2);
  assert(open_fds() == fds0 + 1);
  uint8_t vx[24] = {0};
  st64(vx, r1);
  assert(clever_fs_close_dir(vx) == 0);
  assert(clever_fs_file_size(vx, (uint8_t *)"id", 2) == 2); /* one view left */
  f = sof(vx, 0, "id");
  assert(f < CLV_FAIL - 3 && read_is(vx, f, "rx"));
  assert(clever_fs_close_dir(vx) == 0);
  assert(open_fds() == fds0);
  assert(clever_fs_file_size(vx, (uint8_t *)"id", 2) == CLV_FAIL);
  assert(sof(vx, 0, "id") == CLV_FAIL);
  assert(scan_s(vx, 0, ".") == CLV_FAIL);
  assert(clever_fs_close_dir(vx) == CLV_FAIL);
  assert(clever_fs_close_dir(fs) == CLV_FAIL); /* the root's view: never */
  assert(clever_fs_close_dir(ro) == CLV_FAIL);
  /* opened again: another handle (the old one stays dead) */
  uint64_t r3 = clever_fs_open_dir(fs, (uint8_t *)"rel/x", 5);
  assert(r3 != CLV_FAIL && r3 != r1);
  assert(clever_fs_file_size(vx, (uint8_t *)"id", 2) == CLV_FAIL);
  uint8_t vy[24] = {0};
  st64(vy, r3);
  assert(clever_fs_file_size(vy, (uint8_t *)"id", 2) == 2);
  /* a scan opened through a view fails once the view is released, but can be closed */
  uint64_t hy = scan_s(vy, 0, ".");
  assert(hy < CLV_FAIL - 1);
  assert(clever_fs_close_dir(vy) == 0);
  assert(sof(vy, hy, "id") == CLV_FAIL);
  assert(open_fds() == fds0 + 1);
  assert(clever_fs_scan_close(vy, hy) == 0); /* closed still (it only gives back) */
  assert(open_fds() == fds0);
  /* many opens and releases: descriptors and slots come back */
  for (int i = 0; i < 3000; i++) {
    uint64_t d = clever_fs_open_dir(fs, (uint8_t *)"rel/x", 5);
    assert(d != CLV_FAIL);
    uint8_t v[24] = {0};
    st64(v, d);
    assert(clever_fs_file_size(v, (uint8_t *)"id", 2) == 2);
    assert(clever_fs_close_dir(v) == 0);
  }
  assert(open_fds() == fds0);
  (void)clever_fs_close_dir(vp);
}

/* threads open files through scans and views that another thread closes and opens again
 * (other folders): a file is either not opened or the right folder's, never another's */
#define REL_DIRS 8
#define REL_SLOTS 4
static pthread_mutex_t rel_mu = PTHREAD_MUTEX_INITIALIZER;
static uint64_t rel_scan[REL_SLOTS], rel_view[REL_SLOTS];
static int rel_scan_dir[REL_SLOTS], rel_view_dir[REL_SLOTS];
static _Atomic int rel_stop;
static _Atomic long rel_hits;
static void *rel_reader(void *arg) {
  (void)arg;
  uint8_t fs[24] = {0};
  unsigned seed = (unsigned)(uintptr_t)&fs;
  while (!atomic_load(&rel_stop)) {
    int i = (int)(rand_r(&seed) % REL_SLOTS);
    pthread_mutex_lock(&rel_mu);
    uint64_t h = rel_scan[i], v = rel_view[i];
    int dh = rel_scan_dir[i], dv = rel_view_dir[i];
    pthread_mutex_unlock(&rel_mu);
    char want[16];
    snprintf(want, sizeof want, "s%d", dh);
    uint64_t f = sof(fs, h, "id");
    if (f < CLV_FAIL - 3) { assert(read_is(fs, f, want)); atomic_fetch_add(&rel_hits, 1); }
    uint8_t vw[24] = {0};
    st64(vw, v);
    snprintf(want, sizeof want, "s%d", dv);
    f = sof(vw, 0, "id");
    if (f < CLV_FAIL - 3) { assert(read_is(vw, f, want)); atomic_fetch_add(&rel_hits, 1); }
    f = fs_open_s(vw, "id", 0);
    if (f != 0) { assert(read_is(vw, f, want)); atomic_fetch_add(&rel_hits, 1); }
  }
  return 0;
}
static void test_release_stress(void) {
  uint8_t fs[24] = {0};
  assert(clever_fs_mkdir(fs, (uint8_t *)"st", 2) == 0);
  char nm[32], want[16];
  for (int k = 0; k < REL_DIRS; k++) {
    snprintf(nm, sizeof nm, "st/s%d", k);
    assert(clever_fs_mkdir(fs, (uint8_t *)nm, strlen(nm)) == 0);
    snprintf(nm, sizeof nm, "st/s%d/id", k);
    snprintf(want, sizeof want, "s%d", k);
    uint64_t w = fs_open_s(fs, nm, 1);
    assert(w != 0 && clever_fs_write(fs, w, (uint8_t *)want, strlen(want)) == strlen(want));
    assert(clever_fs_close(fs, w) == 0);
  }
  uint64_t hst = scan_s(fs, 0, "st");
  assert(hst < CLV_FAIL - 1);
  int fds0 = open_fds();
  for (int i = 0; i < REL_SLOTS; i++) {
    snprintf(nm, sizeof nm, "s%d", i);
    rel_scan[i] = scan_s(fs, hst, nm);
    rel_scan_dir[i] = i;
    snprintf(nm, sizeof nm, "st/s%d", i);
    rel_view[i] = clever_fs_open_dir(fs, (uint8_t *)nm, strlen(nm));
    rel_view_dir[i] = i;
  }
  pthread_t th[4];
  for (int t = 0; t < 4; t++) assert(pthread_create(&th[t], NULL, rel_reader, NULL) == 0);
  unsigned seed = 12345;
  for (int round = 0; round < 4000; round++) {
    int i = (int)(rand_r(&seed) % REL_SLOTS), k = (int)(rand_r(&seed) % REL_DIRS);
    snprintf(nm, sizeof nm, "s%d", k);
    uint64_t h = scan_s(fs, hst, nm);
    snprintf(nm, sizeof nm, "st/s%d", k);
    uint64_t v = clever_fs_open_dir(fs, (uint8_t *)nm, strlen(nm));
    pthread_mutex_lock(&rel_mu);
    uint64_t oh = rel_scan[i], ov = rel_view[i];
    rel_scan[i] = h; rel_scan_dir[i] = k;
    rel_view[i] = v; rel_view_dir[i] = k;
    pthread_mutex_unlock(&rel_mu);
    assert(clever_fs_scan_close(fs, oh) == 0);
    uint8_t vw[24] = {0};
    st64(vw, ov);
    assert(clever_fs_close_dir(vw) == 0);
  }
  atomic_store(&rel_stop, 1);
  for (int t = 0; t < 4; t++) assert(pthread_join(th[t], NULL) == 0);
  assert(atomic_load(&rel_hits) > 0);
  for (int i = 0; i < REL_SLOTS; i++) {
    assert(clever_fs_scan_close(fs, rel_scan[i]) == 0);
    uint8_t vw[24] = {0};
    st64(vw, rel_view[i]);
    assert(clever_fs_close_dir(vw) == 0);
  }
  (void)clever_fs_file_size(fs, (uint8_t *)"st", 2); /* this thread's last uses given back */
  assert(open_fds() == fds0); /* the readers' uses came back when they ended */
  assert(clever_fs_scan_close(fs, hst) == 0);
}

/* too many files open: fsFail - 1, and an open works again once one is closed */
static void test_scan_emfile(void) {
  pid_t pid = fork();
  assert(pid >= 0);
  if (pid == 0) {
    int hi = 0;
    for (int fd = 0; fd < 4096; fd++) if (fcntl(fd, F_GETFD) != -1) hi = fd;
    struct rlimit rl = {(rlim_t)hi + 24, (rlim_t)hi + 24};
    if (setrlimit(RLIMIT_NOFILE, &rl) != 0) _exit(3);
    uint8_t fs[24] = {0};
    uint64_t hs[64];
    int n = 0;
    uint64_t r = 0;
    while (n < 64) {
      r = sof(fs, 0, "inside.txt");
      if (r >= CLV_FAIL - 3) break;
      hs[n++] = r;
    }
    if (r != CLV_FAIL - 1 || n < 4) _exit(4);
    if (scan_s(fs, 0, "p") != CLV_FAIL - 1) _exit(5);
    if (clever_fs_close(fs, hs[--n]) != 0) _exit(6);
    r = sof(fs, 0, "inside.txt");
    if (r >= CLV_FAIL - 3) _exit(7);
    _exit(0);
  }
  int st = 0;
  assert(waitpid(pid, &st, 0) == pid);
  if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) {
    fprintf(stderr, "test_scan_emfile: child status %d\n", st);
    assert(0);
  }
}

/* ---- (b) Invalid, arbitrary & 64->32 truncated FD rejection ---- */
static void test_fd_validation(void) {
  uint8_t fs[24] = {0};
  uint8_t net[16] = {0};
  uint8_t buf[32] = "test";

  /* Open an untracked OS pipe outside clever_io */
  int pfd[2];
  assert(pipe(pfd) == 0);
  assert(write(pfd[1], "XY", 2) == 2);

  /* Open one valid tracked fs file (read-only) and one write-only */
  uint64_t ro_h = fs_open_s(fs, "inside.txt", 0);
  assert(ro_h != 0);
  uint64_t wo_h = fs_open_s(fs, "wo.txt", 1);
  assert(wo_h != 0);

  uint64_t bad_fs[] = {
    0, 1, 2, 3,
    (uint64_t)pfd[0] + 1, (uint64_t)pfd[1] + 1,
    (UINT64_C(1) << 32) | ro_h,
    (UINT64_C(1) << 32) | wo_h,
    (uint64_t)INT_MAX + 2,
    UINT64_MAX
  };
  for (size_t i = 0; i < sizeof bad_fs / sizeof bad_fs[0]; i++) {
    uint64_t h = bad_fs[i];
    assert(clever_fs_read(fs, h, buf, 4) == CLV_FAIL);
    assert(clever_fs_write(fs, h, buf, 4) == CLV_FAIL);
    assert(clever_fs_read_at(fs, h, 0, buf, 4) == CLV_FAIL);
    assert(clever_fs_write_at(fs, h, 0, buf, 4) == CLV_FAIL);
    assert(clever_fs_seek(fs, h, 0) == CLV_FAIL);
    assert(clever_fs_truncate(fs, h, 0) == CLV_FAIL);
    assert(clever_fs_sync(fs, h) == CLV_FAIL);
    assert(clever_fs_close(fs, h) == CLV_FAIL);
  }
  /* Mode enforcement */
  assert(clever_fs_write(fs, ro_h, buf, 4) == CLV_FAIL);
  assert(clever_fs_read(fs, wo_h, buf, 4) == CLV_FAIL);

  /* Close and verify double-close rejected */
  assert(clever_fs_close(fs, ro_h) == 0);
  assert(clever_fs_close(fs, ro_h) == CLV_FAIL);
  assert(clever_fs_read(fs, ro_h, buf, 4) == CLV_FAIL);
  assert(clever_fs_close(fs, wo_h) == 0);
  assert(clever_fs_remove(fs, (uint8_t *)"wo.txt", 6) == 0);

  /* Verify stdin/stdout/stderr and our pipe were NOT closed! */
  assert(fcntl(0, F_GETFD) >= 0);
  assert(fcntl(1, F_GETFD) >= 0);
  assert(fcntl(2, F_GETFD) >= 0);
  char pb[2] = {0};
  assert(read(pfd[0], pb, 2) == 2 && pb[0] == 'X' && pb[1] == 'Y');

  /* Network FD validation */
  uint64_t pair = clever_net_pair(net);
  assert(pair != 0);
  uint64_t c0 = pair >> 32, c1 = pair & 0xFFFFFFFFu;
  /* Verify CLOEXEC on socketpair */
  assert((fcntl((int)(c0 - 1), F_GETFD) & FD_CLOEXEC) != 0);
  assert((fcntl((int)(c1 - 1), F_GETFD) & FD_CLOEXEC) != 0);
  /* AF_UNIX port and peerAddr */
  assert(clever_net_port(net, c0) == 0);
  uint8_t paddr[32] = {0};
  assert(clever_net_peer_addr(net, c0, paddr, sizeof paddr) == 4);
  assert(memcmp(paddr, "unix", 4) == 0);

  uint64_t poller = clever_net_poller(net);
  assert(poller != 0);
  assert((fcntl((int)(poller - 1), F_GETFD) & FD_CLOEXEC) != 0);

  uint64_t bad_net[] = {
    0, 1, 2, 3,
    (uint64_t)pfd[0] + 1,
    (UINT64_C(1) << 32) | c0,
    (UINT64_C(1) << 32) | poller,
    (uint64_t)INT_MAX + 2,
    UINT64_MAX
  };
  for (size_t i = 0; i < sizeof bad_net / sizeof bad_net[0]; i++) {
    uint64_t h = bad_net[i];
    assert(clever_net_recv(net, h, buf, 4) == CLV_FAIL);
    assert(clever_net_send(net, h, buf, 4) == CLV_FAIL);
    assert(clever_net_recv_timeout(net, h, buf, 4, 1) == CLV_FAIL);
    assert(clever_net_accept(net, h) == 0);
    assert(clever_net_port(net, h) == 0);
    assert(clever_net_shutdown(net, h) == CLV_FAIL);
    assert(clever_net_set_nodelay(net, h, 1) == CLV_FAIL);
    assert(clever_net_peer_addr(net, h, paddr, sizeof paddr) == CLV_FAIL);
    assert(clever_net_watch(net, poller, h, 1) == CLV_FAIL);
    assert(clever_net_watch(net, h, c0, 1) == CLV_FAIL);
    assert(clever_net_wait(net, h, buf, sizeof buf, 1) == CLV_FAIL);
    assert(clever_net_close(net, h) == CLV_FAIL);
  }
  /* Kind mismatch: cannot recv on poller, cannot wait on connection */
  assert(clever_net_recv(net, poller, buf, 4) == CLV_FAIL);
  assert(clever_net_wait(net, c0, buf, sizeof buf, 1) == CLV_FAIL);

  /* Embedded NUL rejection in host/addr */
  uint8_t nul_host[] = {'1','2','7','.','0','.','0','.','1', 0, 'x'};
  assert(clever_net_connect(net, nul_host, sizeof nul_host, 80) == 0);
  assert(clever_net_connect_timeout(net, nul_host, sizeof nul_host, 80, 10) == 0);
  assert(clever_net_listen_on(net, nul_host, sizeof nul_host, 0) == 0);
  assert(clever_net_connect(net, (uint8_t *)"", 0, 80) == 0);
  assert(clever_net_listen_on(net, (uint8_t *)"", 0, 0) == 0);

  assert(clever_net_close(net, poller) == 0);
  assert(clever_net_close(net, poller) == CLV_FAIL);
  assert(clever_net_close(net, c0) == 0);
  assert(clever_net_close(net, c1) == 0);
  close(pfd[0]);
  close(pfd[1]);
}

/* ---- (f) Linux epoll watch/unwatch, max == 0, and EINTR handling ---- */
static void on_sigusr1(int sig) { (void)sig; }

typedef struct {
  pthread_t target;
  _Atomic int stop;
} kicker_t;

static void *sig_kicker(void *arg) {
  kicker_t *k = (kicker_t *)arg;
  struct timespec ts = {0, 5000000}; /* 5ms */
  while (!atomic_load_explicit(&k->stop, memory_order_acquire)) {
    pthread_kill(k->target, SIGUSR1);
    nanosleep(&ts, NULL);
  }
  return NULL;
}

static void test_epoll_and_eintr(void) {
  uint8_t net[16] = {0};
  uint64_t pair = clever_net_pair(net);
  assert(pair != 0);
  uint64_t a = pair >> 32, b = pair & 0xFFFFFFFFu;
  uint64_t p = clever_net_poller(net);
  assert(p != 0);

  uint8_t evs[64] = {0};
  /* max == 0 (n < 16) must return 0 without EINVAL */
  assert(clever_net_wait(net, p, evs, 0, 10) == 0);
  assert(clever_net_wait(net, p, evs, 15, 10) == 0);

  /* Watch a for readability */
  assert(clever_net_watch(net, p, a, 1) == 0);
  assert(clever_net_wait(net, p, evs, sizeof evs, 5) == 0);
  assert(clever_net_send(net, b, (uint8_t *)"ping", 4) == 4);
  uint64_t n = clever_net_wait(net, p, evs, sizeof evs, 500);
  assert(n == 1 && ld64(evs) == a && (ld64(evs + 8) & 1) != 0);
  uint8_t rb[8] = {0};
  assert(clever_net_recv(net, a, rb, 4) == 4 && memcmp(rb, "ping", 4) == 0);

  /* Unwatch (interest == 0 -> EPOLL_CTL_DEL on Linux), then close peer b:
   * must NOT report spurious EPOLLHUP! */
  assert(clever_net_watch(net, p, a, 0) == 0);
  assert(clever_net_watch(net, p, a, 0) == 0); /* idempotent ENOENT */
  assert(clever_net_close(net, b) == 0);
  assert(clever_net_wait(net, p, evs, sizeof evs, 20) == 0);
  assert(clever_net_close(net, a) == 0);

  /* EINTR test for clever_net_wait and clever_net_recv_timeout */
  struct sigaction sa, old_sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = on_sigusr1;
  sigemptyset(&sa.sa_mask);
  sa.sa_flags = 0; /* NO SA_RESTART so syscalls return EINTR! */
  assert(sigaction(SIGUSR1, &sa, &old_sa) == 0);

  uint64_t pair2 = clever_net_pair(net);
  assert(pair2 != 0);
  uint64_t x = pair2 >> 32, y = pair2 & 0xFFFFFFFFu;
  assert(clever_net_watch(net, p, x, 1) == 0);

  kicker_t kicker;
  kicker.target = pthread_self();
  atomic_init(&kicker.stop, 0);
  pthread_t kt;
  assert(pthread_create(&kt, NULL, sig_kicker, &kicker) == 0);

  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  /* Must survive multiple SIGUSR1 interrupts and return 0 after ~40ms */
  assert(clever_net_wait(net, p, evs, sizeof evs, 40) == 0);
  clock_gettime(CLOCK_MONOTONIC, &t1);
  int64_t elapsed_ms = (t1.tv_sec - t0.tv_sec) * 1000 + (t1.tv_nsec - t0.tv_nsec) / 1000000;
  assert(elapsed_ms >= 30 && elapsed_ms < 2000);

  /* recv_timeout must survive SIGUSR1 and return CLV_AGAIN after ~40ms */
  clock_gettime(CLOCK_MONOTONIC, &t0);
  assert(clever_net_recv_timeout(net, x, rb, 4, 40) == CLV_AGAIN);
  clock_gettime(CLOCK_MONOTONIC, &t1);
  elapsed_ms = (t1.tv_sec - t0.tv_sec) * 1000 + (t1.tv_nsec - t0.tv_nsec) / 1000000;
  assert(elapsed_ms >= 30 && elapsed_ms < 2000);

  atomic_store_explicit(&kicker.stop, 1, memory_order_release);
  pthread_join(kt, NULL);
  sigaction(SIGUSR1, &old_sa, NULL);

  assert(clever_net_close(net, x) == 0);
  assert(clever_net_close(net, y) == 0);
  assert(clever_net_close(net, p) == 0);
}

/* ---- (c) par_for + suspend tasks + concurrent clever_io stress ---- */
static void par_accum(void *ctx, uint64_t lo, uint64_t hi) {
  _Atomic uint64_t *sum = (_Atomic uint64_t *)ctx;
  uint64_t local = 0;
  for (uint64_t i = lo; i < hi; i++) local += i + 1;
  atomic_fetch_add_explicit(sum, local, memory_order_relaxed);
}

/* Task executor stress using Flow/Executor.lean's exact table layout */
typedef struct {
  uint8_t sched[32]; /* [8]: n, [24]: tbl_ptr */
  uint8_t *tbl;
  uint64_t cap;
  uint64_t queue_val;
  int has_val;
  uint64_t consumed;
  uint8_t *seen;
  uint64_t n_producers;
  uint64_t items_per_prod;
} task_env_t;

typedef struct {
  uint64_t kind; /* 0: root, 1: producer, 2: consumer */
  uint64_t id;
  uint64_t step;
  task_env_t *env;
} task_frame_t;

static void add_task_locked(task_env_t *env, task_frame_t *fr, uint64_t fn, uint64_t scope) {
  uint64_t n = ld64(env->sched + 8);
  assert(n < env->cap);
  uint8_t *e = env->tbl + 32 * n;
  st64(e + 0, (uint64_t)(uintptr_t)fr);
  st64(e + 8, fn);
  st64(e + 16, scope);
  st64(e + 24, 0);
  st64(env->sched + 8, n + 1);
}

static uint64_t task_dispatch(uint64_t fn, uint8_t *frame_raw, uint8_t *s) {
  task_frame_t *f = (task_frame_t *)frame_raw;
  task_env_t *env = f->env;
  const uint64_t KEY_ITEM = ((uint64_t)3 << 60) + 1;
  const uint64_t KEY_SPACE = ((uint64_t)4 << 60) + 1;
  if (fn == 0) {
    /* Root waits for scope 1 (all producers + consumers) */
    clv_tasks_lock(s);
    uint64_t total = env->n_producers * env->items_per_prod;
    if (env->consumed < total) {
      clv_tasks_wait_key(((uint64_t)2 << 60) + 1);
      clv_tasks_unlock(s);
      return 2; /* blocked */
    }
    clv_tasks_unlock(s);
    return 0; /* done */
  } else if (fn == 1) {
    /* Producer */
    clv_tasks_lock(s);
    if (env->has_val) {
      clv_tasks_wait_key(KEY_SPACE);
      clv_tasks_unlock(s);
      return 2;
    }
    env->queue_val = f->id * env->items_per_prod + f->step;
    env->has_val = 1;
    f->step++;
    clv_tasks_signal(KEY_ITEM);
    int done = f->step >= env->items_per_prod;
    clv_tasks_unlock(s);
    return done ? 0 : 1;
  } else {
    /* Consumer */
    clv_tasks_lock(s);
    uint64_t total = env->n_producers * env->items_per_prod;
    if (env->consumed >= total) {
      clv_tasks_signal(KEY_ITEM); /* chain wake-one to next waiting consumer */
      clv_tasks_unlock(s);
      return 0;
    }
    if (!env->has_val) {
      clv_tasks_wait_key(KEY_ITEM);
      clv_tasks_unlock(s);
      return 2;
    }
    assert(env->queue_val < total && !env->seen[env->queue_val]);
    env->seen[env->queue_val] = 1;
    env->has_val = 0;
    env->consumed++;
    clv_tasks_signal(KEY_SPACE);
    int done = env->consumed >= total;
    if (done) clv_tasks_signal(KEY_ITEM); /* wake any remaining consumers */
    clv_tasks_unlock(s);
    return done ? 0 : 1;
  }
}

static void test_par_and_tasks_stress(void) {
  /* Repeated par_for calls with brief sleeps to stress worker park/unpark StoreLoad ordering */
  for (int round = 0; round < 200; round++) {
    uint64_t n = (uint64_t)(100 + (round % 37) * 53);
    _Atomic uint64_t sum;
    atomic_init(&sum, 0);
    clv_par_for(n, (void *)&sum, par_accum);
    assert(atomic_load(&sum) == n * (n + 1) / 2);
    if (round % 25 == 0) {
      struct timespec ts = {0, 1000000}; /* 1ms so workers park */
      nanosleep(&ts, NULL);
    }
  }

  /* Suspend tasks executor stress across multiple rounds */
  for (int round = 0; round < 10; round++) {
    task_env_t env;
    memset(&env, 0, sizeof env);
    /* A single slot forces both wait queues to turn over under contention. */
    env.n_producers = round % 2 ? 32 : 8;
    env.items_per_prod = 40;
    uint64_t n_consumers = env.n_producers;
    env.seen = calloc(env.n_producers * env.items_per_prod, 1);
    assert(env.seen);
    env.cap = 1 + env.n_producers + n_consumers;
    env.tbl = calloc((size_t)env.cap, 32);
    assert(env.tbl != NULL);
    st64(env.sched + 24, (uint64_t)(uintptr_t)env.tbl);

    task_frame_t *frames = calloc((size_t)env.cap, sizeof *frames);
    assert(frames != NULL);
    frames[0] = (task_frame_t){0, 0, 0, &env};
    add_task_locked(&env, &frames[0], 0, 0);
    for (uint64_t i = 0; i < env.n_producers; i++) {
      frames[1 + i] = (task_frame_t){1, i, 0, &env};
      add_task_locked(&env, &frames[1 + i], 1, 1);
    }
    for (uint64_t i = 0; i < n_consumers; i++) {
      frames[1 + env.n_producers + i] = (task_frame_t){2, i, 0, &env};
      add_task_locked(&env, &frames[1 + env.n_producers + i], 2, 1);
    }

    clv_tasks_run(env.sched, task_dispatch);
    assert(env.consumed == env.n_producers * env.items_per_prod);
    assert(!env.has_val);
    for (uint64_t i = 0; i < env.consumed; i++) assert(env.seen[i]);
    free(env.seen);
    free(frames);
    free(env.tbl);
  }
}

/* Grow a run from just the root. Each parent owns a distinct child scope.
 * A large fan-out also spills the local deque to the global queue. */
static uint64_t scope_dispatch(uint64_t fanout, uint8_t *raw, uint8_t *s) {
  task_frame_t *f = (task_frame_t *)raw;
  task_env_t *env = f->env;
  if (!fanout) {
    _Atomic uint64_t sum = 0;
    clv_par_for(17, &sum, par_accum);
    assert(atomic_load(&sum) == 153);
    f->step++;
    return 0;
  }
  clv_tasks_lock(s);
  uint64_t scope = f->id + 1;
  if (!f->step) {
    f->step = ld64(s + 8); /* first child */
    for (uint64_t i = 0; i < fanout; i++) {
      uint64_t id = f->step + i;
      task_frame_t *child = f + (id - f->id);
      *child = (task_frame_t){0, id, 0, env};
      add_task_locked(env, child, f->id == 0 ? 3 : 0, scope);
    }
  }
  for (uint64_t i = 0; i < fanout; i++) {
    if (ld64(env->tbl + 32 * (f->step + i) + 24) != 2) {
      clv_tasks_wait_key(((uint64_t)2 << 60) + scope);
      clv_tasks_unlock(s);
      return 2;
    }
  }
  clv_tasks_unlock(s);
  return 0;
}

/* Finish the root immediately after publication, while helpers may still be
 * growing the pool. No child is required to run once the root exits. */
static uint64_t stop_dispatch(uint64_t fanout, uint8_t *raw, uint8_t *s) {
  uint64_t result = scope_dispatch(fanout, raw, s);
  return ((task_frame_t *)raw)->id == 0 ? 0 : result;
}

static void run_scopes(uint64_t parents, int stop_early) {
  task_env_t env = {0};
  env.cap = 1 + parents * 4;
  env.tbl = calloc(env.cap, 32);
  task_frame_t *frames = calloc(env.cap, sizeof *frames);
  assert(frames && env.tbl);
  st64(env.sched + 24, (uint64_t)(uintptr_t)env.tbl);
  frames[0].env = &env;
  add_task_locked(&env, frames, parents, 0);
  clv_tasks_run(env.sched, stop_early ? stop_dispatch : scope_dispatch);
  if (!stop_early) assert(ld64(env.sched + 8) == env.cap);
  for (uint64_t i = 0; i < (stop_early ? 1 : env.cap); i++) {
    assert(ld64(env.tbl + 32 * i + 24) == 2);
    if (ld64(env.tbl + 32 * i + 8) == 0) assert(frames[i].step == 1);
  }
  free(frames);
  free(env.tbl);
}

/* Competing hosts exercise the caller-only fallback while the shared pool
 * alternates between parallel loops, single tasks and nested task trees.
 * Freeing each run immediately checks that shutdown drained every helper. */
static void *scope_host(void *arg) {
  for (unsigned i = 0; i < 8; i++) run_scopes((i + (uintptr_t)arg) % 5, 0);
  return NULL;
}

static void test_pool_reuse(void) {
  run_scopes(0, 0);
  for (unsigned i = 0; i < 32; i++) run_scopes(2, 1);
  run_scopes(33, 0);
  run_scopes(1025, 0);
  pthread_t hosts[16];
  for (uintptr_t i = 0; i < 16; i++)
    assert(pthread_create(&hosts[i], NULL, scope_host, (void *)i) == 0);
  for (unsigned i = 0; i < 16; i++) assert(pthread_join(hosts[i], NULL) == 0);
  run_scopes(33, 0);
}

static void *io_stress_worker(void *arg) {
  int tid = (int)(intptr_t)arg;
  uint8_t fs[24] = {0};
  uint8_t net[16] = {0};
  uint8_t clk[16] = {0};
  uint8_t rng[16] = {0};
  char dir[32];
  snprintf(dir, sizeof dir, "tdir_%d", tid);
  assert(clever_fs_mkdir(fs, (uint8_t *)dir, strlen(dir)) == 0);
  uint64_t dh = clever_fs_open_dir(fs, (uint8_t *)dir, strlen(dir));
  assert(dh != CLV_FAIL);
  st64(fs, dh);

  for (int i = 0; i < 30; i++) {
    (void)clever_io_clock_now(clk);
    (void)clever_io_wall_now(clk);
    (void)clever_io_random(rng);

    char fn[32];
    snprintf(fn, sizeof fn, "f_%d.bin", i % 5);
    uint64_t h = clever_fs_open(fs, (uint8_t *)fn, strlen(fn), 3);
    assert(h != 0);
    uint8_t payload[8];
    st64(payload, (uint64_t)(tid * 1000 + i));
    assert(clever_fs_write_at(fs, h, 0, payload, 8) == 8);
    uint8_t check[8] = {0};
    assert(clever_fs_read_at(fs, h, 0, check, 8) == 8);
    assert(ld64(check) == (uint64_t)(tid * 1000 + i));
    assert(clever_fs_close(fs, h) == 0);

    uint8_t namebuf[64];
    uint64_t e0 = clever_fs_entry(fs, (uint8_t *)".", 1, 0, namebuf, sizeof namebuf);
    assert(e0 != CLV_FAIL && e0 > 0);
    if (i >= 4) {
      /* Verify TLS dcache serves k = 1..4 cleanly under concurrent Fs writes/scans */
      for (uint64_t k = 1; k < 5; k++) {
        uint64_t ek = clever_fs_entry(fs, (uint8_t *)".", 1, k, namebuf, sizeof namebuf);
        assert(ek != CLV_FAIL && ek > 0);
      }
      assert(clever_fs_entry(fs, (uint8_t *)".", 1, 5, namebuf, sizeof namebuf) == CLV_FAIL);
      /* Exercise lock-free read-only open + file_size fast path */
      assert(clever_fs_file_size(fs, (uint8_t *)fn, strlen(fn)) == 8);
      uint64_t rh = clever_fs_open(fs, (uint8_t *)fn, strlen(fn), 0);
      assert(rh != 0);
      uint8_t rchk[8] = {0};
      assert(clever_fs_read(fs, rh, rchk, 8) == 8);
      assert(ld64(rchk) == (uint64_t)(tid * 1000 + i));
      assert(clever_fs_close(fs, rh) == 0);
    }

    uint64_t pair = clever_net_pair(net);
    assert(pair != 0);
    uint64_t a = pair >> 32, b = pair & 0xFFFFFFFFu;
    assert(clever_net_send(net, a, payload, 8) == 8);
    assert(clever_net_recv(net, b, check, 8) == 8);
    assert(ld64(check) == (uint64_t)(tid * 1000 + i));
    assert(clever_net_close(net, a) == 0);
    assert(clever_net_close(net, b) == 0);
  }
  return NULL;
}

static void test_concurrent_io(void) {
  pthread_t th[6];
  for (int i = 0; i < 6; i++)
    assert(pthread_create(&th[i], NULL, io_stress_worker, (void *)(intptr_t)i) == 0);
  for (int i = 0; i < 6; i++) pthread_join(th[i], NULL);
}

int main(void) {
  test_symlink_sandbox();
  test_fs_paths();
  test_scan_files();
  test_release_stress();
  test_scan_emfile();
  test_fd_validation();
  test_epoll_and_eintr();
  test_pool_reuse();
  test_par_and_tasks_stress();
  test_concurrent_io();
  puts("test_runtime: ALL OK");
  return 0;
}
