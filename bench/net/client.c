/* The load of bench/net: client PORT CONNS ROUNDS THREADS
 * Opens CONNS connections and sends one request on each; a barrier server answers none before
 * all are open, so CONNS are open at once or the run fails. Then ROUNDS - 1 further requests
 * on each, one at a time. Every answer is compared byte for byte (status, headers up to the
 * empty line, body "ok"), and each connection that got all of them adds
 * mix64(id ^ mix64(ROUNDS)) to a 64-bit sum, whose expected value the client knows. One JSON
 * line; exit 1 unless every answer came. Latencies are those of rounds 2 and later (of the
 * only round when there is one). Source addresses 127.1.T.K give each 20000 connections their
 * own ports; a reset on close leaves no TIME_WAIT behind. */
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>
typedef struct { int fd; uint32_t left, got, id; int64_t t; char b[192]; } conn;
typedef struct { pthread_t th; int k; uint32_t from, n, done, fail; uint64_t sum; uint32_t *lat; size_t nlat; } job;
static int port, threads; static uint32_t total, rounds;
static _Atomic uint32_t opened; static _Atomic int64_t all_open;
static int64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1000000000ll + t.tv_nsec; }
static uint64_t mix(uint64_t x) { x += 0x9e3779b97f4a7c15u; x = (x ^ x >> 30) * 0xbf58476d1ce4e5b9u; x = (x ^ x >> 27) * 0x94d049bb133111ebu; return x ^ x >> 31; }
static int ask(conn *c) {
  char q[96]; int n = snprintf(q, sizeof q, "GET /%u HTTP/1.1\r\nHost: localhost\r\n\r\n", c->id);
  c->got = 0; c->t = now();
  return send(c->fd, q, n, MSG_NOSIGNAL) == n;
}
static void end(int fd) { struct linger g = {1, 0}; setsockopt(fd, SOL_SOCKET, SO_LINGER, &g, sizeof g); close(fd); }
static void *run(void *p) {
  job *j = p; conn *cs = calloc(j->n, sizeof *cs);
  int ep = epoll_create1(0); struct epoll_event ev[512];
  uint32_t next = 0, pending = 0, over = 0; int64_t last = now();
  while (over < j->n) {
    while (next < j->n && pending < 256) {
      conn *c = &cs[next]; c->id = j->from + next; c->left = rounds;
      c->fd = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK, 0);
      int one = 1; setsockopt(c->fd, IPPROTO_TCP, TCP_NODELAY, &one, 4);
      setsockopt(c->fd, IPPROTO_IP, 24 /* IP_BIND_ADDRESS_NO_PORT */, &one, 4);
      struct sockaddr_in s = {.sin_family = AF_INET, .sin_addr.s_addr = htonl(0x7f010000u | j->k << 8 | (1 + next / 20000))};
      struct sockaddr_in d = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(0x7f000001)};
      if (c->fd < 0 || bind(c->fd, (void *)&s, sizeof s) || (connect(c->fd, (void *)&d, sizeof d) && errno != EINPROGRESS)) {
        perror("connect"); exit(1);
      }
      struct epoll_event e = {.events = EPOLLOUT, .data.u32 = next++}; epoll_ctl(ep, EPOLL_CTL_ADD, c->fd, &e); pending++;
    }
    int n = epoll_wait(ep, ev, 512, 1000);
    int64_t t = now();
    if (n > 0) last = t; else if (t - last > 15000000000ll) { fprintf(stderr, "stalled\n"); break; }
    for (int i = 0; i < n; i++) {
      conn *c = &cs[ev[i].data.u32]; int bad = 0;
      if (c->got == 0 && c->t == 0) {
        int err = 0; socklen_t el = 4; getsockopt(c->fd, SOL_SOCKET, SO_ERROR, &err, &el); pending--;
        struct epoll_event e = {.events = EPOLLIN, .data.u32 = ev[i].data.u32}; epoll_ctl(ep, EPOLL_CTL_MOD, c->fd, &e);
        if (++opened == total) all_open = now();
        bad = err || !ask(c);
      } else {
        ssize_t r = recv(c->fd, c->b + c->got, sizeof c->b - 1 - c->got, 0);
        if (r < 0 && errno == EAGAIN) continue;
        if (r <= 0) bad = 1; else {
          c->got += r; c->b[c->got] = 0;
          char *h = strstr(c->b, "\r\n\r\n");
          if (h && c->b + c->got - h >= 6) {
            if (strncmp(c->b, "HTTP/1.1 200", 12) || strcmp(h + 4, "ok")) bad = 1;
            else {
              if (c->left < rounds || rounds == 1) j->lat[j->nlat++] = (uint32_t)((now() - c->t) / 1000);
              if (--c->left == 0) { j->sum += mix(c->id ^ mix(rounds)); j->done++; over++; end(c->fd); continue; }
              bad = !ask(c);
            }
          }
        }
      }
      if (bad) { j->fail++; over++; end(c->fd); }
    }
  }
  return 0;
}
static int cmp(const void *a, const void *b) { uint32_t x = *(uint32_t *)a, y = *(uint32_t *)b; return x < y ? -1 : x > y; }
int main(int argc, char **argv) {
  if (argc != 5) return 2;
  port = atoi(argv[1]); total = atoi(argv[2]); rounds = atoi(argv[3]); threads = atoi(argv[4]);
  job js[16] = {0}; int64_t t0 = now();
  for (int k = 0; k < threads; k++) {
    job *j = &js[k]; j->k = k; j->from = (uint64_t)total * k / threads; j->n = (uint64_t)total * (k + 1) / threads - j->from;
    j->lat = malloc(sizeof(uint32_t) * j->n * rounds); pthread_create(&j->th, 0, run, j);
  }
  uint64_t sum = 0, want = 0; uint32_t done = 0, fail = 0; size_t n = 0;
  for (int k = 0; k < threads; k++) { pthread_join(js[k].th, 0); sum += js[k].sum; done += js[k].done; fail += js[k].fail; n += js[k].nlat; }
  int64_t t1 = now();
  for (uint32_t i = 0; i < total; i++) want += mix(i ^ mix(rounds));
  uint32_t *l = malloc(n * 4 + 4); size_t at = 0;
  for (int k = 0; k < threads; k++) { memcpy(l + at, js[k].lat, js[k].nlat * 4); at += js[k].nlat; }
  qsort(l, n, 4, cmp);
  double wall = (t1 - t0) / 1e6, after = (t1 - all_open) / 1e6; int ok = sum == want && done == total && !fail && all_open;
  printf("{\"ok\":%s,\"conns\":%u,\"rounds\":%u,\"completed\":%u,\"failed\":%u,\"checksum\":\"%016llx\",\"wall_ms\":%.1f,\"after_open_ms\":%.1f,\"rps\":%.0f,\"p50_us\":%u,\"p99_us\":%u}\n",
         ok ? "true" : "false", total, rounds, done, fail, (unsigned long long)sum, wall, after, (double)total * rounds / wall * 1e3,
         n ? l[n / 2] : 0, n ? l[n * 99 / 100] : 0);
  return !ok;
}
