#!/bin/sh
# Run the w3_* programs built into DIR. POSIX sh: also runs inside Alpine.
#   w3_check.sh DIR [PART..]     parts: bytes order ask flush serve trap stuck edge sha
# The parts do not depend on each other and run side by side.
set -u
dir=$(cd "$1" && pwd); shift
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
b=$dir/w3_stdout_buf
lim() { timeout 60 "$@"; }
die() { echo "$*"; exit 1; }
# wait up to 10 s until file $1 holds $2
holds() { n=0; until grep -q "$2" "$1" 2>/dev/null; do n=$((n + 1)); [ $n -lt 200 ] || return 1; sleep 0.05; done; }

t_bytes() {
  [ "$(lim "$b")" = "w3_stdout_buf ok" ] || die "no arguments"
  seq 1 300000 >want
  lim "$b" lines 300000 >file || die "lines: exit $?"
  cmp want file || die "to a file"
  lim "$b" lines 300000 | cat >piped; cmp want piped || die "to a pipe"
  # a reader slower than the writer
  lim "$b" lines 100000 | { sleep 1; cat; } >slow; seq 1 100000 | cmp - slow || die "to a slow pipe"
  awk 'BEGIN { l = ""; for (k = 0; k < 9000; k++) {
    if (k < 40 || (k > 2040 && k < 2056) || (k > 4080 && k < 4110) || k > 8180) { print l; print l "|" }
    l = l sprintf("%c", 97 + k % 26) } }' >want
  lim "$b" sizes >file || die "sizes: exit $?"
  cmp want file || die "sizes to a file"
  lim "$b" sizes | cat >piped; cmp want piped || die "sizes to a pipe"
  got=0; lim "$b" exit >file || got=$?
  [ $got = 7 ] && [ "$(cat file)" = "no line break" ] || die "exit: $got"
  # a closed descriptor is a write error (SPEC-v3 §4.4); a reader that leaves ends the program
  got=0; lim "$b" lines 1000 >&- 2>closed || got=$?
  [ $got = 1 ] || die "closed: exit $got"
  echo "error: cannot write standard output: bad file descriptor" | cmp - closed || die "closed: message"
  [ "$(lim "$b" lines 10000000 2>/dev/null | head -n 1)" = 1 ] || die "head"
}
t_order() { lim "$b" err >both 2>&1 || die "exit $?"; seq 0 399 | cmp - both || die "standard error overtook"; }
t_ask() {
  mkfifo to from
  lim "$b" ask <to >from & pid=$!
  exec 3>to 4<from
  i=0
  while [ $i -lt 100 ]; do
    read -r q <&4 || die "question $i"
    [ "$q" = "q$i" ] || die "question $i: $q"
    echo a >&3; i=$((i + 1))
  done
  exec 3>&- 4<&-
  wait $pid || die "exit $?"
}
t_flush() {
  lim "$b" flush >out & pid=$!
  holds out early || die "the empty write did not flush"
  : >go
  wait $pid || die "exit $?"
  [ "$(cat out)" = "early late" ] || die "end: $(cat out)"
}
t_serve() {
  lim "$b" serve >out & pid=$!
  holds out '[0-9]' || die "the port was not printed before accept"
  if command -v python3 >/dev/null; then python3 -c "import socket; socket.create_connection(('127.0.0.1', $(head -n 1 out)))"
  else nc -z 127.0.0.1 "$(head -n 1 out)" || true; fi
  wait $pid || die "exit $?"
  grep -q served out || die "end"
}
t_trap() {
  # emulated x86-64 (Rosetta) hangs on ud2 instead of delivering the signal
  if [ -n "${EMULATED:-}" ]; then echo "skipped: emulated"; return 0; fi
  got=0; ( lim "$b" trap >out 2>err ) 2>/dev/null || got=$?
  [ "$got" = 133 ] || [ "$got" = 132 ] || die "status $got"
  printf 'before the trap\ntail' | cmp - out || die "bytes lost"
}
t_stuck() {
  for t in 2 4; do
    rm -f ticked
    CLEVER_THREADS=$t lim "$dir/w3_reactor_edge" stuck |
      { n=0; until [ -e ticked ]; do n=$((n + 1)); [ $n -lt 100 ] || break; sleep 0.05; done; echo $n >n; cat; } >out
    [ "$(cat n)" -lt 100 ] || die "$t threads: a full pipe stopped the other tasks"
    seq 1 200000 | cmp - out || die "$t threads: bytes"
  done
}
t_edge() {
  for t in 1 2 4 18; do
    CLEVER_THREADS=$t lim "$dir/w3_reactor_edge" >out.$t & eval "p$t=\$!"
  done
  holds out.1 start || die "printed, then asleep: not visible"
  for t in 1 2 4 18; do
    eval "wait \$p$t" || die "$t threads: exit $?, $(cat out.$t)"
    [ "$(tail -n 1 out.$t)" = "w3_reactor_edge ok" ] || die "$t threads: $(cat out.$t)"
  done
}
t_sha() { [ "$(lim "$dir/w3_sha_dispatch")" = "w3_sha_dispatch ok" ] || die "digest"; }

all=${*:-bytes order ask flush serve trap stuck edge sha}
for t in $all; do
  mkdir "$tmp/$t"
  (cd "$tmp/$t" && if (t_"$t") >log 2>&1; then echo ok >rc; else echo FAIL >rc; fi) &
done
wait
bad=0
for t in $all; do
  echo "$(cat "$tmp/$t/rc") $t $(sed 's/^/  /' "$tmp/$t/log")"
  [ "$(cat "$tmp/$t/rc")" = ok ] || bad=1
done
exit $bad
