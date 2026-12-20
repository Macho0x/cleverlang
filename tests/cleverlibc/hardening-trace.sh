#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
base=${1:-out/race}
docker run --rm --platform linux/arm64 -v "$PWD/$base/arm64:/t:ro" \
  -v "$PWD/tests/cleverlibc:/src:ro" alpine:3.22 sh -ec '
  apk add --no-cache strace >/dev/null
  cd /tmp
  sh /src/tree.sh
  strace -o land -e landlock_create_ruleset,landlock_add_rule,prctl,landlock_restrict_self,openat,mprotect /t/sandbox
  grep -E "landlock_|prctl|mprotect|EACCES" land
  grep -q "openat(AT_FDCWD, \"/\", .*EACCES" land
  grep -q "landlock_restrict_self.*= 0" land
  grep -q "PR_SET_NO_NEW_PRIVS.*= 0" land
  grep -q "PR_SET_SECCOMP, SECCOMP_MODE_FILTER.*= 0" land
  grep -q "mprotect.*PROT_READ) *= 0" land
  CLEVER_THREADS=1 strace -o timers -e timerfd_create,timerfd_settime,epoll_pwait /t/regression/async_tcp_1000
  for op in timerfd_create timerfd_settime epoll_pwait; do
    grep -m1 "$op(" timers
    echo "$op count=$(grep -c "$op(" timers)"
  done
  test "$(grep -c "timerfd_settime(" timers)" -ge 64
  strace -f -e clone,sched_getaffinity -o team /t/cleverlibc/threads_par_race
  grep -m1 sched_getaffinity team
  echo "default worker clones=$(grep -c "clone(" team)"
'
