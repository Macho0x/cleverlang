#!/usr/bin/env python3
"""run.py [--reps N] [--conns N] [--rounds N] [--only a,b] [--suite active,barrier,wrk1,wrk16,strace]
Runs on the Linux host, in the directory of the built servers (see README.md). Each server is
one event loop pinned to CPU 0; the load runs on the other cores, never on CPU 0's sibling.
Servers alternate within a repetition; the median of each is printed, every run is in
results.jsonl. A fixed piece of work is timed on CPU 0 before and after each run; a run where
either was over 1.15 times the best so far had company on the host, and is done again (at most
twice; `disturbed` stays on what is left). `strace` counts system calls in a run of its own, which is not timed."""
import argparse, json, os, re, signal, statistics, subprocess, sys, time
ap = argparse.ArgumentParser()
ap.add_argument("--reps", type=int, default=3); ap.add_argument("--conns", type=int, default=10000)
ap.add_argument("--rounds", type=int, default=10); ap.add_argument("--only", default=""); ap.add_argument("--secs", type=int, default=3)
ap.add_argument("--suite", default="active"); ap.add_argument("--out", default="results.jsonl"); ap.add_argument("--wconns", type=int, default=256); ap.add_argument("--threads", type=int, default=6)
A = ap.parse_args()
HZ = os.sysconf("SC_CLK_TCK"); SRV, LOAD = "0", "1-3,5-7"
ours = lambda b, p: (lambda port, t, c: ([f"./{b}", port, t, c], {"CLEVER_NET_POLLER": p}))
S = {
  "clever-uring": ours("server", "uring"), "clever-epoll": ours("server", "epoll"),
  "clever-llvm-epoll": ours("server-llvm", "epoll"), "clever-llvm-uring": ours("server-llvm", "uring"),
  "c-epoll": lambda port, t, c: ([f"./epoll", port, t, c], {}),
  "rust-tokio": lambda port, t, c: (["./tokio", port, t, c], {}),
  # Blood's arena server polls (std.sys.Poll) and reads one request per event: no pipelining
  "blood-poll": lambda port, t, c: (["./blood-arena", "http-server", "--port", port, "--shards", "1", "--mode", "barrier" if c == "1" else "active", "--target", t], {}),
  # Blood's http.serve, whose reactor is io_uring on Linux: a framework, with no barrier
  "blood-uring": lambda port, t, c: (["./blood-serve", port], {}),
}
# clever-uring@COUNTxSIZE[@BINARY]: other buffers, or another build; clever-epoll@BINARY
def variant(k):
    if k.startswith("clever-epoll@"): return ours(k.split("@")[1], "epoll")
    bufs, binary = (k.split("@") + ["server"])[1:3]; n, size = bufs.split("x")
    return lambda port, t, c: ([f"./{binary}", port, t, c], {"CLEVER_NET_POLLER": "uring", "CLEVER_NET_BUFS": n, "CLEVER_NET_BUF_SIZE": size})
if A.only: S = {k: variant(k) if "@" in k else S[k] for k in A.only.split(",")}
port = 7300
def speed():
    code = "import time;t=time.perf_counter()\nfor i in range(1500000): pass\nprint(time.perf_counter()-t)"
    return float(subprocess.run(["taskset", "-c", SRV, sys.executable, "-c", code], capture_output=True, text=True).stdout)
best = min(speed() for _ in range(8))
def steady(name, suite):
    global best
    for tries in range(3):
        a = speed(); d = run(name, suite); b = speed()
        best = min(best, a, b); d["slow"] = round(max(a, b) / best, 2); d["tries"] = tries + 1
        if d["slow"] <= 1.15 or "died" in d: return d
    d["disturbed"] = True
    return d
def fits(name, suite):
    if name == "blood-uring" and suite in ("active", "barrier"): return False
    return not (name == "blood-poll" and suite == "wrk16")
def run(name, suite):
    global port
    port += 1
    target = str(A.conns) if suite in ("active", "barrier") else "0"
    cmd, env = S[name](str(port), target, "1" if suite == "barrier" else "0")
    trace = ["strace", "-f", "-c", "-o", "strace.out"] if suite == "strace" else []
    p = subprocess.Popen(["taskset", "-c", SRV] + trace + cmd, env={**os.environ, **env}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    try:
        for _ in range(200):
            if subprocess.run(["ss", "-Hltn", f"sport = :{port}"], capture_output=True, text=True).stdout.strip(): break
            time.sleep(0.02)
        if p.poll() is not None: return {"ok": False, "died": f"at start: {p.returncode} {p.stdout.read()[:200]}"}
        pid = p.pid
        if trace: pid = int(subprocess.run(["pgrep", "-P", str(p.pid)], capture_output=True, text=True).stdout.split()[0])
        # Not the process's own time: half of a server's cost is softirq (TCP on loopback),
        # which Linux charges to nobody. The server has CPU 0 to itself, so count that CPU.
        cpu = lambda: sum((lambda f: f[0] + f[1] + f[2] + f[5] + f[6])(list(map(int, open("/proc/stat").read().split("cpu" + SRV + " ")[1].split("\n")[0].split())))for _ in (0,)) / HZ
        idle = int(re.search(r"VmHWM:\s+(\d+)", open(f"/proc/{pid}/status").read())[1])
        c0, t0 = cpu(), time.monotonic()
        if suite in ("active", "barrier"):
            r = subprocess.run(["taskset", "-c", LOAD, "./client", str(port), str(A.conns), str(A.rounds if suite == "active" else 1), "4"], capture_output=True, text=True)
            d = json.loads(r.stdout or '{"ok":false}')
            n = A.conns * (A.rounds if suite == "active" else 1)
        else:
            pipe = suite == "wrk16"
            secs = 1 if trace else A.secs
            r = subprocess.run(["taskset", "-c", LOAD, "wrk-src/wrk", f"-t{A.threads}", f"-c{A.wconns}", f"-d{secs}s", "--latency"] + (["-s", "pipeline.lua"] if pipe else []) + [f"http://127.0.0.1:{port}/"], capture_output=True, text=True).stdout
            us = lambda k: (lambda m: float(m[1]) * {"us": 1, "ms": 1e3, "s": 1e6}[m[2]] if m else None)(re.search(k + r"%\s+([\d.]+)(us|ms|s)", r))
            n = int(re.search(r"(\d+) requests in", r)[1])
            d = {"ok": "Socket errors" not in r and "Non-2xx" not in r and n > 0, "rps": float(re.search(r"Requests/sec:\s+([\d.]+)", r)[1]), "p50_us": us("50"), "p99_us": us("99")}
        d["busy"] = round((cpu() - c0) / (time.monotonic() - t0), 2)  # near 1: the server is what limits
        d["cpu_us_per_req"] = round((cpu() - c0) / max(n, 1) * 1e6, 3)
        if p.poll() is not None: return {"ok": False, "died": p.returncode}
        d["rss_mib"] = round(int(re.search(r"VmHWM:\s+(\d+)", open(f"/proc/{pid}/status").read())[1]) / 1024, 1); d["idle_mib"] = round(idle / 1024, 1)
        if trace:
            os.kill(pid, signal.SIGTERM); time.sleep(0.4)
            if p.poll() is None: os.kill(pid, signal.SIGKILL)
            p.wait(5)
            rows = [l.split() for l in open("strace.out") if re.match(r"\s*[\d.]+\s+[\d.]+", l)]
            calls = {w[-1]: int(w[3]) for w in rows if w[-1] != "total"}
            d["calls_per_req"] = round(sum(calls.values()) / n, 3); d["top"] = {k: round(v / n, 3) for k, v in sorted(calls.items(), key=lambda x: -x[1])[:4]}
        return d
    finally:
        if p.poll() is None:
            p.terminate()
            try: p.wait(2)
            except subprocess.TimeoutExpired: p.kill()
for suite in A.suite.split(","):
    got = {k: [] for k in S if fits(k, suite)}
    for rep in range(1 if suite == "strace" else A.reps):
        for k in (list(got) if rep % 2 == 0 else list(got)[::-1]):
            d = steady(k, suite); got[k].append(d)
            open(A.out, "a").write(json.dumps({"suite": suite, "server": k, "conns": A.conns if suite in ("active", "barrier") else A.wconns, "rep": rep, **d}) + "\n")
    print(f"== {suite} conns={A.conns if suite in ('active', 'barrier') else A.wconns}")
    keys = ["wall_ms", "after_open_ms", "rps", "p50_us", "p99_us", "cpu_us_per_req", "busy", "rss_mib", "calls_per_req"]
    for k, ds in got.items():
        ok = [d for d in ds if d["ok"]]
        cell = lambda q: (lambda v: f"{q}={statistics.median(v):.6g}")([d[q] for d in ok])
        spread = f"rps[{min(d['rps'] for d in ok):.0f}..{max(d['rps'] for d in ok):.0f}]" if ok else ""
        print(f"{k:28} ok={len(ok)}/{len(ds)} " + " ".join(cell(q) for q in keys if ok and all(d.get(q) is not None for d in ok)), spread, ds[0].get("top", ""), [d["died"] for d in ds if "died" in d] or "", f'again={sum(d.get("tries", 1) - 1 for d in ds)} disturbed={sum(d.get("disturbed", False) for d in ds)}', flush=True)
