#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "$0")/../.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
"${CLEVER:-$repo/.lake/build/bin/clever}" runtime "$scratch/runtime" >/dev/null
runtime=${1:-"$scratch/runtime/clever_io.c"}

flags=(-std=c11 -I"$scratch/runtime" -D_GNU_SOURCE -O2 -Wall -Wextra -Werror -Wno-missing-field-initializers)
test_src="$repo/tests/io/net_dial_fallback.c"
if [[ $(uname -s) == Darwin ]]; then
  # ld64 lacks GNU --wrap. Redirect just the runtime calls, after the system
  # prototypes have been declared (Darwin headers use assembler aliases).
  cat > "$scratch/wrapped.c" <<'EOF'
#define __real_getaddrinfo getaddrinfo
#define __real_freeaddrinfo freeaddrinfo
#define __real_connect connect
#define __real_poll poll
#define __real_close close
#define __real_clock_gettime clock_gettime
#include "net_dial_fallback.c"
#define getaddrinfo __wrap_getaddrinfo
#define freeaddrinfo __wrap_freeaddrinfo
#define connect __wrap_connect
#define poll __wrap_poll
#define close __wrap_close
#define clock_gettime __wrap_clock_gettime
EOF
  printf '#include "%s"\n' "$runtime" >> "$scratch/wrapped.c"
  "${CC:-cc}" "${flags[@]}" -I"$repo" -I"$repo/tests/io" "$scratch/wrapped.c" -o "$scratch/net-dial-fallback"
else
  "${CC:-cc}" "${flags[@]}" "$test_src" "$runtime" \
    -Wl,--wrap=getaddrinfo,--wrap=freeaddrinfo,--wrap=connect,--wrap=poll,--wrap=close,--wrap=clock_gettime \
    -o "$scratch/net-dial-fallback"
fi

printf 'first\nsecond\n' > "$scratch/oracle.txt"
for scenario in refused refused-timed timeout-then-success both-timeout no-wait dns-exhausts literal4 literal6; do
  env -u CLEVER_NET "$scratch/net-dial-fallback" "$scenario"
done
CLEVER_NET="$scratch/oracle.txt" "$scratch/net-dial-fallback" oracle
