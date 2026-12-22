/* lib/crypto's SHA-256 and SHA-512 as library IR: one digest over the digests of messages of
 * every length up to 300 bytes and two long ones. The constants are Python's hashlib on the
 * same bytes. With an argument, prints the throughput. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
void sha256(uint8_t *out, const uint8_t *msg, uint64_t len), sha512(uint8_t *out, const uint8_t *msg, uint64_t len);
static const char *want[2] = {
    "9d14e6e8f28264eab216d9c4bb26633c41f91e5be5ea78b5a08313bede51a0b5",
    "cba7be06896c94fbda148e2892e4bb90957e0cc4394537e696ea850c548fa2cc"
    "af1eef75a34793ab42acdf7cd3e63acef6fdee9a23f4bd84df90b720e0a49d88"};
static uint8_t msg[1 << 20];
static int check(int k, void (*hash)(uint8_t *, const uint8_t *, uint64_t), int size) {
  uint8_t acc[64] = {0}, h[64];
  char hex[129];
  for (int n = 0; n < 303; n++) {
    hash(h, msg, n < 301 ? n : n == 301 ? 4096 : 100001);
    for (int i = 0; i < size; i++) acc[i] = (uint8_t)(acc[i] * 3 + h[i]);
  }
  for (int i = 0; i < size; i++) sprintf(hex + 2 * i, "%02x", acc[i]);
  int ok = strcmp(hex, want[k]) == 0;
  printf("sha%d: %s\n", k ? 512 : 256, ok ? "ok" : "FAIL");
  return !ok;
}
static void speed(const char *name, void (*hash)(uint8_t *, const uint8_t *, uint64_t)) {
  uint8_t h[64];
  double best = 1e9;
  for (int i = 0; i < 60; i++) {
    clock_t t = clock();
    hash(h, msg, sizeof msg);
    double s = (double)(clock() - t) / CLOCKS_PER_SEC;
    if (s < best) best = s;
  }
  printf("%s %.0f MB/s\n", name, 1.048576 / best);
}
int main(int argc, char **argv) {
  for (size_t i = 0; i < sizeof msg; i++) msg[i] = (uint8_t)(7 * i + 1);
  int bad = check(0, sha256, 32) + check(1, sha512, 64);
  if (argc > 1) speed("sha256", sha256), speed("sha512", sha512);
  return bad;
}
