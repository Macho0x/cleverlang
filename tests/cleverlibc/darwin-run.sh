#!/bin/bash
# Shared execution assertions for the C and direct LLVM builds.
set -euo pipefail
cd "$(dirname "$0")/../.."
dir=$1
src=$PWD/tests/cleverlibc
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
sh "$src/tree.sh"
printf test >input
export RACE_VALUE=astra CLEVER_THREADS=8
python3 - "$dir" <<'PY'
import pathlib
import subprocess
import sys
import os

for name, args, status, expected in [
    ("hello_args", ["race"], 17, "race\nastra"),
    ("fs_scan_walk", [], 0, "6144"),
    ("mem_arena_stress", [], 0, "77476032"),
    ("threads_par_race", [], 0, "5000050000\n5000050000"),
    ("net_tcp_epoll", [], 0, "pong"),
    ("math_dns_check", [], 0, "math ok, DNS race.test -> 127.0.0.1"),
    ("high_fd", [], 0, "4096"),
    ("async_sim", [], 0, "288"),
    ("async_tcp_1000", [], 0, "async_tcp_1000 ok: 1024 conns, 64 timers"),
    ("timeout_progress", [], 0, "timeout progress ok"),
    ("sysudp", ["loopback", "127.0.0.1"], 0, "udp loopback ok"),
]:
    env = dict(os.environ, CLEVER_DNS="127.0.0.1", CLEVER_DNS_PORT="15353")
    if name == "timeout_progress":
        env["CLEVER_THREADS"] = "1"
    p = subprocess.run([pathlib.Path(sys.argv[1])/name, *args], env=env,
                       text=True, capture_output=True, timeout=30)
    print(name, p.returncode, p.stdout.strip())
    assert (p.returncode, p.stdout, p.stderr) == (status, expected+"\n", ""), p
PY
python3 "$src/dns-peer.py" "$dir/ipv6" localhost
python3 "$src/dns-first-peer.py" "$dir/dns_first"
