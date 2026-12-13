#include <arpa/inet.h>
#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

uint64_t clever_net_connect(uint8_t *, uint8_t *, uint64_t, uint64_t);
uint64_t clever_net_connect_timeout(uint8_t *, uint8_t *, uint64_t, uint64_t, uint64_t);
uint64_t clever_net_close(uint8_t *, uint64_t);
int __real_getaddrinfo(const char *, const char *, const struct addrinfo *, struct addrinfo **);
void __real_freeaddrinfo(struct addrinfo *);
int __real_connect(int, const struct sockaddr *, socklen_t);
int __real_poll(struct pollfd *, nfds_t, int);
int __real_close(int);
int __real_clock_gettime(clockid_t, struct timespec *);

enum mode { Refused, RefusedTimed, TimeoutThenSuccess, BothTimeout, NoWait, DnsExhausts, Literal4, Literal6, Oracle };
static enum mode run;
static int returned, freed, tried, failed_closed, simulated_fd = -1, candidate_fd = -1;
static uint64_t now = 10000;
static int requested_waits[8], wait_count;
static struct sockaddr_in answers[2];
static struct addrinfo resolved[2];
static const char *test_host = "fallback.invalid";

static int simulated_time(void) {
  return run == TimeoutThenSuccess || run == BothTimeout || run == NoWait || run == DnsExhausts;
}

int __wrap_clock_gettime(clockid_t clock, struct timespec *out) {
  if (clock != CLOCK_MONOTONIC || !simulated_time()) return __real_clock_gettime(clock, out);
  out->tv_sec = now / 1000;
  out->tv_nsec = (now % 1000) * 1000000;
  return 0;
}

int __wrap_getaddrinfo(const char *name, const char *service, const struct addrinfo *hints, struct addrinfo **result) {
  if (strcmp(name, test_host)) return __real_getaddrinfo(name, service, hints, result);
  assert(run != Oracle);
  assert(hints->ai_family == AF_UNSPEC && hints->ai_socktype == SOCK_STREAM);
  if (simulated_time()) now += run == DnsExhausts ? 130 : 20;
  for (int i = 0; i < 2; i++) {
    answers[i].sin_family = AF_INET;
    answers[i].sin_port = htons((uint16_t)strtoul(service, NULL, 10));
    assert(inet_pton(AF_INET, i ? "127.0.0.1" : "127.0.0.2", &answers[i].sin_addr) == 1);
    resolved[i].ai_family = AF_INET;
    resolved[i].ai_socktype = SOCK_STREAM;
    resolved[i].ai_protocol = IPPROTO_TCP;
    resolved[i].ai_addr = (struct sockaddr *)&answers[i];
    resolved[i].ai_addrlen = sizeof answers[i];
    resolved[i].ai_next = i ? NULL : &resolved[1];
  }
  returned++;
  *result = resolved;
  return 0;
}

void __wrap_freeaddrinfo(struct addrinfo *addr) {
  if (addr != resolved) __real_freeaddrinfo(addr);
  else freed++;
}

int __wrap_connect(int fd, const struct sockaddr *addr, socklen_t len) {
  if (addr == resolved[0].ai_addr || addr == resolved[1].ai_addr) {
    candidate_fd = fd;
    tried++;
#ifdef __APPLE__
    // Only 127.0.0.1 is assigned to lo0 by default. Inject the refusal
    // for the unassigned alias and connect to the real second listener.
    if ((run == Refused || run == RefusedTimed) && tried == 1) {
      errno = ECONNREFUSED;
      return -1;
    }
#endif
    if (run == BothTimeout || run == NoWait || (run == TimeoutThenSuccess && tried == 1)) {
      simulated_fd = fd;
      errno = EINPROGRESS;
      return -1;
    }
  }
  return __real_connect(fd, addr, len);
}

int __wrap_poll(struct pollfd *fds, nfds_t count, int timeout) {
  if (!simulated_time() || count != 1 || fds[0].fd != candidate_fd) return __real_poll(fds, count, timeout);
  assert(timeout >= 0 && wait_count < 8);
  requested_waits[wait_count++] = timeout;
  if (fds[0].fd != simulated_fd) return __real_poll(fds, count, timeout);
  if (wait_count == 1 && run != NoWait) {
    assert(timeout >= 15);
    now += 15;
    errno = EINTR;
    return -1;
  }
  now += (uint64_t)timeout;
  return 0;
}

int __wrap_close(int fd) {
  if (fd == candidate_fd) {
    candidate_fd = -1;
    failed_closed++;
  }
  if (fd == simulated_fd) simulated_fd = -1;
  return __real_close(fd);
}

int main(int argc, char **argv) {
  assert(argc == 2);
  alarm(5);
  const char *names[] = {"refused", "refused-timed", "timeout-then-success", "both-timeout", "no-wait", "dns-exhausts", "literal4", "literal6", "oracle"};
  size_t selected = 0;
  while (selected < sizeof names / sizeof names[0] && strcmp(names[selected], argv[1])) selected++;
  assert(selected < sizeof names / sizeof names[0]);
  run = (enum mode)selected;
  uint8_t net[16] = {0};
  if (run == Oracle) {
    assert(clever_net_connect(net, (uint8_t *)test_host, strlen(test_host), 1) == 1);
    assert(clever_net_connect_timeout(net, (uint8_t *)test_host, strlen(test_host), 1, 0) == 2);
    assert(returned == 0 && tried == 0);
    puts(names[run]);
    return 0;
  }
  uint64_t port = 0;
  int listener = -1, refused = -1;
  if (run == Literal6) {
    listener = socket(AF_INET6, SOCK_STREAM, 0);
    if (listener < 0 && (errno == EAFNOSUPPORT || errno == EPROTONOSUPPORT)) return 77;
    assert(listener >= 0);
    struct sockaddr_in6 addr = {0};
    addr.sin6_family = AF_INET6;
    addr.sin6_addr = in6addr_loopback;
    if (bind(listener, (struct sockaddr *)&addr, sizeof addr) < 0 && errno == EADDRNOTAVAIL) return 77;
    socklen_t size = sizeof addr;
    assert(getsockname(listener, (struct sockaddr *)&addr, &size) == 0);
    port = ntohs(addr.sin6_port);
  } else if (run != BothTimeout && run != NoWait && run != DnsExhausts) {
    listener = socket(AF_INET, SOCK_STREAM, 0);
    assert(listener >= 0);
    struct sockaddr_in addr = {0};
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    assert(bind(listener, (struct sockaddr *)&addr, sizeof addr) == 0);
    socklen_t size = sizeof addr;
    assert(getsockname(listener, (struct sockaddr *)&addr, &size) == 0);
    port = ntohs(addr.sin_port);
#ifndef __APPLE__
    if (run == Refused || run == RefusedTimed) {
      refused = socket(AF_INET, SOCK_STREAM, 0);
      assert(refused >= 0);
      assert(inet_pton(AF_INET, "127.0.0.2", &addr.sin_addr) == 1);
      assert(bind(refused, (struct sockaddr *)&addr, sizeof addr) == 0);
    }
#endif
  }
  if (listener >= 0) assert(listen(listener, 1) == 0);
  const char *host = run == Literal4 ? "127.0.0.1" : run == Literal6 ? "::1" : test_host;
  uint64_t fd = run == Refused ? clever_net_connect(net, (uint8_t *)host, strlen(host), port) :
    clever_net_connect_timeout(net, (uint8_t *)host, strlen(host), port, run == NoWait ? 0 : 120);
  if (run == Literal4 || run == Literal6) assert(returned == 0 && tried == 0);
  else assert(returned == 1 && freed == 1);
  if (run == DnsExhausts) assert(fd == 0 && tried == 0);
  else if (listener >= 0) {
    assert(fd != 0);
    assert((fcntl((int)fd - 1, F_GETFL) & O_NONBLOCK) == 0);
    if (run == Refused || run == RefusedTimed || run == TimeoutThenSuccess) assert(tried == 2 && failed_closed == 1);
    int server = accept(listener, NULL, NULL);
    assert(server >= 0);
    assert(clever_net_close(net, fd) == 0);
    close(server);
    close(listener);
  } else assert(fd == 0 && tried == 2 && failed_closed == 2);
  if (refused >= 0) close(refused);
  if (run == TimeoutThenSuccess || run == BothTimeout) {
    assert(wait_count >= 2 && requested_waits[0] == 50 && requested_waits[1] == 35);
    if (run == BothTimeout) {
      assert(wait_count == 3 && requested_waits[2] == 50);
      assert(now == 10120);
    }
  }
  if (run == NoWait) assert(wait_count == 2 && requested_waits[0] == 0 && requested_waits[1] == 0 && now == 10020);
  puts(names[run]);
}
