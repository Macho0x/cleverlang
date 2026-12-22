#!/usr/bin/env bash
# SPEC-v3 §4.4: programs over the files, the network and the arguments of `Io`. Each line of
# tests/io/world/cases runs a program of tests/io (copy.clvr, a file-copy tool; wc.clvr, a
# line-count tool; du.clvr, through `withUnder`; scan.clvr, listings, moves and removal by
# name; echo_server.clvr and echo_client.clvr, a TCP echo server and its client) with
# its arguments, on a fresh copy of tests/io/root, in the interpreter (`clever run --root
# --net -- ARGS`), natively (`clever c --exe`, CLEVER_ROOT / CLEVER_NET: through C, whose host has the network
# oracle, and by direct LLVM where no oracle is asked for) and on wasm
# (tests/io/main.mjs). Standard output and standard error must equal NAME.out and NAME.err,
# and the files left in the root NAME.tree (path and escaped contents) when it exists; they
# were written by hand from the programs' rules. The network is the oracle of NAME's net file
# (one peer per line); then the echo server and client run natively over TCP on localhost.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-.lake/build/bin/clever}
NODE=${NODE:-node}
OUT=$PWD/out/io/world
rm -rf "$OUT"
mkdir -p "$OUT"
W=tests/io/world
n=0
tree() {  # the files below $1: path and contents, `\n` and `\\` escaped
  (cd "$1" && find . -type f | LC_ALL=C sort | while read -r f; do
    printf '%s %s\n' "$f" "$(python3 -c 'import sys; print(open(sys.argv[1],"rb").read().decode("latin1").replace("\\","\\\\").replace("\n","\\n"), end="")' "$f")"
  done)
}
check() {  # check <case> <host> <dir>
  local c=$1 h=$2 d=$3
  if ! cmp -s "$W/$c.out" "$d/stdout" || ! cmp -s "$W/$c.err" "$d/stderr"; then
    echo "io world: $c ($h) differs:"; diff "$W/$c.out" "$d/stdout" | head; diff "$W/$c.err" "$d/stderr" | head; exit 1
  fi
  if [ -f "$W/$c.tree" ]; then
    tree "$d/root" > "$d/tree"
    cmp -s "$W/$c.tree" "$d/tree" || { echo "io world: $c ($h): files differ:"; diff "$W/$c.tree" "$d/tree"; exit 1; }
  fi
  n=$((n + 1))
}
for p in copy wc du scan echo_server echo_client poll_echo; do
  "$CLEVER" c tests/io/$p.clvr --exe -o "$OUT/$p"
  "$CLEVER" c tests/io/$p.clvr --exe --via-c -o "$OUT/$p.c"
  "$CLEVER" wasm tests/io/$p.clvr -o "$OUT/$p.wasm"
done
while IFS='|' read -r name prog net args; do
  name=$(echo $name); prog=$(echo $prog); net=$(echo $net)
  case "$name" in ''|'#'*) continue ;; esac
  read -r -a argv <<< "$args" || true
  netf=; [ "$net" != - ] && netf=$PWD/$W/$net
  for h in interp native llvm wasm; do
    [ $h = llvm ] && [ -n "$netf" ] && continue
    d=$OUT/run.$name.$h
    mkdir -p "$d"
    cp -R tests/io/root "$d/root"
    case $h in
      interp)
        "$CLEVER" run tests/io/$prog.clvr main --root "$d/root" ${netf:+--net "$netf"} -- ${argv[@]+"${argv[@]}"} \
          < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
      native)
        CLEVER_ROOT="$d/root" CLEVER_NET="$netf" "$OUT/$prog.c" ${argv[@]+"${argv[@]}"} \
          < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
      llvm)
        CLEVER_ROOT="$d/root" "$OUT/$prog" ${argv[@]+"${argv[@]}"} \
          < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
      wasm)
        CLEVER_ROOT="$d/root" CLEVER_NET="$netf" "$NODE" tests/io/main.mjs "$OUT/$prog.wasm" ${argv[@]+"${argv[@]}"} \
          < /dev/null > "$d/stdout" 2> "$d/stderr" ;;
    esac
    check "$name" "$h" "$d"
  done
done < $W/cases
# direct LLVM has no network oracle: asked for one it ends before it opens a socket
st=0; CLEVER_NET=$PWD/$W/server.net "$OUT/echo_server" 7000 1 < /dev/null > "$OUT/no.out" 2> "$OUT/no.err" || st=$?
[ $st = 126 ] && grep -q 'CLEVER_NET needs --via-c' "$OUT/no.err" \
  || { echo "io world: CLEVER_NET with direct LLVM: exit $st"; cat "$OUT/no.err"; exit 1; }
# the echo server and client natively over TCP on localhost: two connections
port=$((20000 + RANDOM % 20000))
for attempt in 1 2 3 4 5; do
  "$OUT/echo_server" $port 2 > "$OUT/tcp.server.out" 2> "$OUT/tcp.server.err" &
  server=$!
  for _ in $(seq 100); do
    grep -q listening "$OUT/tcp.server.err" 2>/dev/null && break
    kill -0 $server 2>/dev/null || break
    sleep 0.05
  done
  grep -q listening "$OUT/tcp.server.err" && break
  wait $server || true
  port=$((20000 + RANDOM % 20000))
done
"$OUT/echo_client" 127.0.0.1 $port "hello over tcp" "and again" > "$OUT/tcp.client.out" 2> "$OUT/tcp.client.err"
wait $server
printf 'reply: hello over tcp\nreply: and again\n' > "$OUT/tcp.client.want"
printf 'echoed 15\nechoed 10\nserved 2\n' > "$OUT/tcp.server.want"
cmp -s "$OUT/tcp.client.want" "$OUT/tcp.client.out" && cmp -s "$OUT/tcp.server.want" "$OUT/tcp.server.out" \
  && [ ! -s "$OUT/tcp.client.err" ] && [ "$(cat "$OUT/tcp.server.err")" = listening ] \
  || { echo "io world: TCP on localhost differs:"; cat "$OUT"/tcp.*; exit 1; }
# the poller's echo server (non-blocking sockets, kqueue or epoll) with the same client
port=$((20000 + RANDOM % 20000))
for attempt in 1 2 3 4 5; do
  "$OUT/poll_echo" $port 2 3 > "$OUT/poll.server.out" 2> "$OUT/poll.server.err" &
  server=$!
  for _ in $(seq 100); do
    grep -q listening "$OUT/poll.server.err" 2>/dev/null && break
    kill -0 $server 2>/dev/null || break
    sleep 0.05
  done
  grep -q listening "$OUT/poll.server.err" && break
  wait $server || true
  port=$((20000 + RANDOM % 20000))
done
"$OUT/echo_client" 127.0.0.1 $port "hello over tcp" "and again" > "$OUT/poll.client.out" 2> "$OUT/poll.client.err"
wait $server
cmp -s "$OUT/tcp.client.want" "$OUT/poll.client.out" && cmp -s "$OUT/tcp.server.want" "$OUT/poll.server.out" \
  && [ ! -s "$OUT/poll.client.err" ] && [ "$(cat "$OUT/poll.server.err")" = listening ] \
  || { echo "io world: the poller's echo over TCP differs:"; cat "$OUT"/poll.*; exit 1; }
echo "io world: $n runs agree (interp, native through C and LLVM, wasm: files, network oracle, arguments); echo over TCP on localhost, blocking and polled"
