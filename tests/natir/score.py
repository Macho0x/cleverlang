#!/usr/bin/env python3
"""From the compiler root, set CLEVER_NAT to the absolute path of bin/clever-nat.
Compare whole compiler commands, then check parity before interleaved timing."""
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile
import time

clever = os.environ.get('CLEVER', '.lake/build/bin/clever')
backend = Path(os.environ['CLEVER_NAT']).resolve()
kernels = backend.parents[1] / 'bench/kernels'
sources = list(sorted(kernels.glob('*.clvr'))) + [
    Path('tests/cleverlibc/hello_args.clvr'), Path('tests/cleverlibc/mem_arena_stress.clvr'),
    Path('tests/heap/arena/exe.clvr'), Path('tests/io/ledger.clvr')]
work = Path(tempfile.mkdtemp(prefix='natir-score-')).resolve()
os.environ['RACE_VALUE'] = 'bridge'
os.environ['CC'] = 'clang'
os.environ.pop('CLEVER_CACHE', None)
# clever c sets -O3. Append the requested override for the O2 comparison.
o2 = work / 'clang-o2'
o2.write_text('#!/bin/sh\nexec clang "$@" -O2\n')
o2.chmod(0o755)
print(json.dumps(dict(machine=platform.platform(), work=str(work),
                      clang=subprocess.check_output(['clang', '--version'], text=True))))
for source in sources:
    name = source.stem
    base = [clever, 'c', source, '--exe', '-o']
    cmds = {'nat': base + [work/'nat', '--natir'], 'O3': base + [work/'O3'],
            'O2': base + [work/'O2']}
    comp = {k: [] for k in cmds}
    for i in range(3):
        order = list(cmds)
        for k in order[i:] + order[:i]:
            env = dict(os.environ, CC=str(o2) if k == 'O2' else 'clang')
            t = time.perf_counter_ns()
            subprocess.run(cmds[k], check=True, env=env)
            comp[k].append((time.perf_counter_ns()-t)/1e6)
    runs = {'nat': [], 'O3': []}
    if source.parent == kernels:
        subprocess.run(['clang', '-O3', '-ffp-contract=off', source.with_suffix('.c'),
                        '-o', work/'twin'], check=True)
        runs['twin'] = []
    argv = ['world'] if name == 'hello_args' else []
    stdin = b'0 0 150 1 0 1 30 2 3 0 3 1\n' if name == 'ledger' else b''
    def run(cmd):
        start = time.perf_counter_ns()
        p = subprocess.run(cmd + argv, input=stdin, capture_output=True, timeout=120)
        dt = (time.perf_counter_ns()-start)/1e6
        return (p.returncode, p.stdout, p.stderr), dt
    ref = run([work/'O3'])[0]
    assert ref[0] == (17 if argv else 0), (name, ref)
    sizes = {k: (work/k).stat().st_size for k in cmds}
    for k in list(runs) + ['O2']:
        actual = run([work/k])[0]
        assert actual == ref, (name, k, actual, ref)
    for i in range(5):
        order = list(runs)
        j = i % len(order)
        for k in order[j:] + order[:j]:
            actual, dt = run([work/k])
            assert actual == ref, (name, k, actual, ref)
            runs[k].append(dt)
    for arch, target in [('arm64','linux-arm64'), ('amd64','linux-x86_64')]:
        subprocess.run(base + [work/target, '--backend', 'natir', '--platform', target], check=True)
        sizes[target] = (work/target).stat().st_size
        actual = run(['docker', 'run', '-i', '--rm', '--network', 'none', '--platform',
                      'linux/'+arch, '-e', 'RACE_VALUE=bridge', '-v', str(work)+':/w:ro',
                      'alpine:3.20', '/w/'+target])[0]
        assert actual == ref, (name, target, actual, ref)
    median = lambda d: {k: statistics.median(v) for k,v in d.items()}
    print(json.dumps(dict(name=name, compile_ms=median(comp), runtime_ms=median(runs),
                          sizes=sizes, status=ref[0], output=ref[1].decode(),
                          compile_samples=comp, runtime_samples=runs)), flush=True)
