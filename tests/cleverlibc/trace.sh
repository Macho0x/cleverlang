#!/bin/bash
# Extra syscall receipts on a native arm64 Docker host.
set -eu
cd "$(dirname "$0")/../.."
tools=$(mktemp -d "$PWD/out/race/tools.XXXXXXXX")
trap 'rm -rf "$tools"' EXIT
docker run --rm --platform linux/arm64 -v "$tools:/tools" alpine:3.20 sh -ec '
  apk fetch --no-cache -R -o /tools strace >/dev/null
'
docker run --rm --platform linux/arm64 --dns 127.0.0.1 -v "$tools:/tools:ro" \
  -v "$PWD/out/race/arm64/cleverlibc:/t:ro" -v "$PWD/tests/cleverlibc:/src:ro" alpine:3.20 sh -ec '
  apk add --no-network /tools/*.apk >/dev/null
  cd /tmp
  strace -o mem -e mmap,munmap /t/mem_arena_stress
  cat mem
  strace -o pool -f -e clone,futex /t/threads_par_race
  grep "clone(" pool
  echo "futex calls $(grep -c "futex(" pool)"
  grep -m 4 "futex(" pool
  sh /src/tree.sh
  strace -c -e openat,openat2,read,statx,close,getdents64 /t/fs_scan_walk
  strace -o tcp -e socket,bind,listen,accept4,connect,setsockopt,sendto,recvfrom,epoll_create1,epoll_ctl,epoll_pwait /t/net_tcp_epoll
  cat tcp
  strace -o dns -f -e openat,read,sendto,recvfrom,connect /t/math_dns_check
  cat dns
'
