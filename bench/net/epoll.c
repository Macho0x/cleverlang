/* The control of bench/net: server.clvr's loop in C, on epoll(7). epoll PORT TARGET CLOSE */
#define _GNU_SOURCE
#include <errno.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <unistd.h>
static volatile sig_atomic_t stop;
static void on(int s) { (void)s; stop = 1; }
static unsigned char st[1 << 20];
static int held[1 << 20];
static char many[64 * 64], buf[65536];
static const char one[] = "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok";
enum { ONE = sizeof one - 1 };
static int answer(int c, long k, int cl) {
  while (k > 0) {
    long now = k > 64 ? 64 : k;
    if (send(c, many, now * ONE, MSG_NOSIGNAL) != now * ONE) { close(c); return 0; }
    k -= now;
  }
  if (cl) { close(c); return 0; }
  return 1;
}
int main(int argc, char **argv) {
  if (argc != 4) return 2;
  long target = atol(argv[2]), nheld = 0, open = 0, peak = 0, done = 0;
  int cl = atoi(argv[3]), released = !target, yes = 1;
  for (int i = 0; i < 64; i++) memcpy(many + i * ONE, one, ONE);
  struct sigaction sa = {.sa_handler = on};
  sigaction(SIGTERM, &sa, 0);
  int l = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK, 0), p = epoll_create1(0);
  struct sockaddr_in a = {.sin_family = AF_INET, .sin_port = htons(atoi(argv[1]))};
  setsockopt(l, SOL_SOCKET, SO_REUSEADDR, &yes, 4);
  setsockopt(l, IPPROTO_TCP, TCP_NODELAY, &yes, 4);
  if (bind(l, (void *)&a, sizeof a) || listen(l, 4096)) return 1;
  struct epoll_event e = {.events = EPOLLIN, .data.fd = l}, ev[1024];
  epoll_ctl(p, EPOLL_CTL_ADD, l, &e);
  while (!stop) {
    int n = epoll_wait(p, ev, 1024, 1000);
    for (int i = 0; i < n; i++) {
      int h = ev[i].data.fd;
      if (h == l) {
        int c;
        while ((c = accept4(l, 0, 0, SOCK_NONBLOCK)) >= 0) {
          e.events = EPOLLIN | EPOLLRDHUP; e.data.fd = c;
          epoll_ctl(p, EPOLL_CTL_ADD, c, &e);
          st[c] = 0;
          if (++open > peak) peak = open;
        }
        continue;
      }
      ssize_t r = recv(h, buf, sizeof buf, 0);
      if (r < 0 && errno == EAGAIN) continue;
      if (r <= 0) { close(h); open--; continue; }
      int s = st[h]; long k = 0;
      for (ssize_t j = 0; j < r; j++) {
        char c = buf[j];
        if (c == '\r') s = s == 2 ? 3 : 1;
        else if (c == '\n' && s == 3) { s = 0; k++; }
        else if (c == '\n' && s == 1) s = 2;
        else s = 0;
      }
      st[h] = s;
      if (!k) continue;
      if (released) { done += k; open -= !answer(h, k, cl); continue; }
      held[nheld++] = h;
      if (nheld >= target) {
        released = 1;
        for (long j = 0; j < nheld; j++) { done++; open -= !answer(held[j], 1, cl); }
        nheld = 0;
      }
    }
  }
  printf("peak %ld\nanswered %ld\n", peak, done);
}
