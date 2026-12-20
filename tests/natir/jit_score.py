#!/usr/bin/env python3
"""Paired before/after measurements. Run from the Clever root on ARM64."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import statistics
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser()
parser.add_argument('lab', type=Path)
parser.add_argument('baseline', type=Path, help='directory with before, nat-before and rt-before.clvr')
parser.add_argument('--rounds', type=int, default=5)
opt = parser.parse_args()
clever = Path('.lake/build/bin/clever').resolve()
nat = Path(os.environ['CLEVER_NAT']).resolve()
kernels = nat.parents[1] / 'bench/kernels'
base = opt.baseline.resolve()
env = dict(os.environ, CC='clang', RACE_VALUE='bridge')
env.pop('CLEVER_CACHE', None)
old = dict(env, NAT_CORE=str(base/'nat-before'), NAT_RT=str(base/'rt-before.clvr'))
work = Path(tempfile.mkdtemp(prefix='jit-score-')).resolve()
md = opt.lab / 'speed-markdown'
shutil.copytree(md/'src', work/'markdown')
shutil.copyfile(md/'main.clvr', work/'markdown/main.clvr')
rec = work/'recurrence'
shutil.copytree(opt.lab/'recurrence/reference', rec)
src = rec/'main.clvr'
# Keep the workload and checksum intact. Elapsed time cannot be compared byte for byte.
src.write_text(src.read_text().replace('out.printU64(elapsed)', 'out.printU64(0u64)'))
cases = [(p.stem, p, b'', []) for p in sorted(kernels.glob('*.clvr'))]
cases += [('markdown', work/'markdown/main.clvr', (md/'document.txt').read_bytes(), []),
          ('recurrence', src, (opt.lab/'levenshtein/levenshtein_input.txt').read_bytes(), ['both']),
          ('arena', Path('tests/heap/arena/exe.clvr'), b'', []),
          ('hello_args', Path('tests/cleverlibc/hello_args.clvr'), b'', ['world'])]
print(json.dumps({'work':str(work),'rounds':opt.rounds}), flush=True)

def measure(command, payload=b'', environ=env):
    start = resource.getrusage(resource.RUSAGE_CHILDREN)
    t = time.perf_counter_ns()
    p = subprocess.run(command, input=payload, capture_output=True, env=environ, timeout=300)
    wall = (time.perf_counter_ns()-t)/1e6
    end = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = (end.ru_utime + end.ru_stime - start.ru_utime - start.ru_stime)*1000
    return wall, (p.stdout, p.stderr, p.returncode), cpu

def median(values):
    return {k:round(statistics.median(v), 4) for k,v in values.items()}

for name, source, stdin, args in cases:
    folder = work / (name+'-exe')
    folder.mkdir()
    compile_ms = {k:[] for k in ('before','after','clang')}
    compile_cpu = {k:[] for k in compile_ms}
    for i in range(3):
        keys = list(compile_ms)
        for k in keys[i:]+keys[:i]:
            command = [base/'before' if k == 'before' else clever,'c',source,'--exe','-o',folder/k]
            if k != 'clang':
                command += ['--natir']
            dt, out, cpu = measure(command, environ=old if k == 'before' else env)
            assert out[2] == 0, (name,k,out[1][:500])
            compile_ms[k].append(dt)
            compile_cpu[k].append(cpu)
    ref = measure([folder/'clang']+args,stdin)[1]
    assert ref[2] == (17 if name == 'hello_args' else 0), (name, ref[1])
    if name == 'recurrence':
        assert list(map(int,ref[0].split())) == [0,7656,2908328,7]
    if name == 'markdown':
        assert len(ref[0]) > 10000
    runs = {k:[] for k in compile_ms}
    run_cpu = {k:[] for k in runs}
    jit = {k:[] for k in ('compile_reloc','install','execute','total')}
    for i in range(opt.rounds+1):
        keys = list(runs)+['jit']
        j = i % len(keys)
        for k in keys[j:]+keys[:j]:
            if k == 'jit':
                _, (stdout,stderr,rc), _ = measure([clever,'run','--jit',source,'--jit-bench','1','--']+args,stdin)
                timings = re.search(rb'jit_ns .*?\n',stderr)
                assert timings, (name,stderr[:500])
                if i:
                    for label, ns in re.findall(rb'(\w+)=(\d+)',timings[0]):
                        jit[label.decode()].append(int(ns)/1e6)
                actual = stdout,stderr.replace(timings[0],b''),rc
            else:
                dt, actual, cpu = measure([folder/k]+args,stdin)
                if i:
                    runs[k].append(dt)
                    run_cpu[k].append(cpu)
            assert actual == ref, (name,k,actual[0][:90],actual[1][:200],actual[2],ref[0][:90])
    row = dict(name=name,sha256=hashlib.sha256(ref[0]).hexdigest(),compile_ms=median(compile_ms),
               run_ms=median(runs),jit_ms=median(jit),compile_cpu=median(compile_cpu),run_cpu=median(run_cpu),
               load=os.getloadavg(),raw=[compile_ms,runs,jit,compile_cpu,run_cpu])
    print(json.dumps(row), flush=True)

# Match the three explicit CLI routes on identical programs, including startup.
for name, source, stdin, args in [cases[-1], cases[-2], cases[3], cases[4]]:
    ref = measure([work/(name+'-exe')/'clang'] + args,stdin)[1]
    cold = {k:[] for k in ('jit','natir','clang')}
    for i in range(opt.rounds):
        keys = list(cold)
        j = i % len(keys)
        for k in keys[j:]+keys[:j]:
            dt, actual, cpu = measure([clever,'run','--'+k,source,'--']+args,stdin)
            assert actual == ref, (name,k,actual[1][:300])
            cold[k].append(dt)
    print(json.dumps(dict(name=name,cold_ms=median(cold),raw=cold)), flush=True)
    if ref[2] == 0:
        _, (stdout,stderr,rc), _ = measure([clever,'run','--jit',source,'--jit-bench','11','--']+args,stdin)
        assert rc == 0 and stdout == ref[0]*11
        samples = [dict((k.decode(),int(v)/1e6) for k,v in re.findall(rb'(\w+)=(\d+)',line))
                   for line in stderr.splitlines()]
        assert len(samples) == 11
        warm = {k:[s[k] for s in samples[1:]] for k in samples[0]}
        print(json.dumps(dict(name=name,warm_ms=median(warm),raw=samples)), flush=True)
