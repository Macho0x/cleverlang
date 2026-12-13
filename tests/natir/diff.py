#!/usr/bin/env python3
"""Check every call, including exit code and final newline. Run from repository root."""
import argparse
import concurrent.futures
import os
from pathlib import Path
import re
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument('target', choices=['darwin-arm64', 'linux-arm64', 'linux-x86_64'])
parser.add_argument('only', nargs='*')
parser.add_argument('--jobs', type=int, default=8)
parser.add_argument('--work', type=Path)
parser.add_argument('--jit', action='store_true', help='also compare every call with the ARM64 host JIT')
args = parser.parse_args()
work = (args.work or Path(tempfile.mkdtemp())).resolve()
work.mkdir(exist_ok=True, parents=True)
clever = os.environ.get('CLEVER', '.lake/build/bin/clever')
cases = {}
for source in sorted(Path('tests/cases').glob('*.clvr')):
    path = source.with_suffix('.expect')
    if not path.exists() or args.only and source.stem not in args.only:
        continue
    calls = re.split(rb'^>>> ([^\n]*)\n', path.read_bytes(), flags=re.M)
    rows = list(zip(calls[1::2], calls[2::2]))
    native = source.with_suffix('.native.expect')
    if native.exists():
        extra = re.split(rb'^>>> ([^\n]*)\n', native.read_bytes(), flags=re.M)
        rows += [(c.replace(b' [', b' raw:['), w) for c, w in zip(extra[1::2], extra[2::2])]
    if rows:
        cases[source.stem] = rows

def compile_case(name):
    inputs = work / (name + '.calls')
    inputs.write_bytes(b''.join(c + b'\n' for c, _ in cases[name]))
    cmd = [clever, 'c', 'tests/cases/' + name + '.clvr', '--natir', '--exe',
           '--keep-natir', '--platform', args.target, '--calls', inputs, '-o', work / name]
    try:
        p = subprocess.run(cmd, capture_output=True, timeout=600)
    except subprocess.TimeoutExpired:
        return 'compile timeout'
    if p.returncode:
        return (p.stderr + p.stdout).decode(errors='replace').strip()[:300] or str(p.returncode)
    # Approximate fixtures use rounded reference values. For these compare
    # directly with the interpreter's IEEE bytes, without a tolerance.
    if any(w.startswith(b'~ulp ') for _, w in cases[name]):
        ref = subprocess.run([clever, 'run', 'tests/cases/'+name+'.clvr', '--calls', inputs,
                              '--target', 'c'], capture_output=True, timeout=600, check=True)
        lines = iter(ref.stdout.splitlines(keepends=True))
        for i, (call, want) in enumerate(cases[name]):
            tag, status, n, err, _ = next(lines).split()
            assert tag == b'>>>' and status in (b'0', b'3') and int(err) == 0
            expected = b''.join(next(lines) for _ in range(int(n)))
            if want.startswith(b'~ulp '):
                cases[name][i] = call, expected
    return ''

def check(name):
    # One shell per case, each input in a fresh process. Match the complete byte stream.
    script = (f'i=0; while [ "$i" -lt {len(cases[name])} ]; do '
              f'./{name} "$i"; printf "\\000%d\\000" "$?"; i=$((i+1)); done')
    cmd = ['sh', '-c', script]
    if args.target != 'darwin-arm64':
        arch = 'arm64' if args.target == 'linux-arm64' else 'amd64'
        cmd = ['docker', 'run', '--rm', '--network', 'none', '--platform', 'linux/'+arch,
               '-v', str(work)+':/w:ro', '-w', '/w', 'alpine:3.20'] + cmd
    try:
        p = subprocess.run(cmd, cwd=work, capture_output=True, timeout=600)
    except subprocess.TimeoutExpired:
        return 'execution timeout'
    if p.returncode:
        return repr(p.stderr[:200])
    if args.jit:
        jit = subprocess.run([clever, 'run', '--jit', f'tests/cases/{name}.clvr',
                              '--calls', work / (name + '.calls'), '--jit-all'],
                             capture_output=True, timeout=600)
        if jit.returncode or jit.stdout != p.stdout or jit.stderr != p.stderr:
            offset = next((i for i, (a, b) in enumerate(zip(jit.stdout, p.stdout)) if a != b),
                          min(len(jit.stdout), len(p.stdout)))
            return f'JIT mismatch at byte {offset}, status {jit.returncode}, {jit.stderr[:150]!r}'
    actual = p.stdout.split(b'\0')
    if len(actual) != 2*len(cases[name])+1:
        return 'unexpected framing ' + repr(p.stderr[:200])
    for i, (call, want) in enumerate(cases[name]):
        got, status = actual[2*i:2*i+2]
        code = b'3' if want.startswith(b'trap: ') else b'0'
        if got != want or status != code:
            return f'{i} {call[:60]!r} got {got[:110]!r}/{status!r} want {want[:110]!r}/{code!r}'
    return ''

def run(name):
    err = compile_case(name)
    if err:
        result = 'CFAIL'
    else:
        err = check(name)
        result = 'FAIL' if err else 'PASS'
    print(result, name, len(cases[name]), ' '.join(err.splitlines()), flush=True)
    return result == 'PASS'

with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
    passed = sum(pool.map(run, cases))
print(args.target, passed, '/', len(cases), 'cases;', sum(map(len, cases.values())), 'calls')
raise SystemExit(int(passed != len(cases)))
