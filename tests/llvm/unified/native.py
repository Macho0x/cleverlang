"""Run native fixtures with stdout, stderr and exit status checked on every run."""
import hashlib
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

bins = Path('out/grand/llvm/darwin-arm64').resolve()
data = Path('out/perf/data').resolve()
src = Path('tests').resolve()
env = dict(os.environ, RACE_VALUE='astra', SRC=str(src))


def measure(name, args, expected, status=0, unordered=False):
    samples = []
    for trial in range(18):
        start = time.perf_counter_ns()
        proc = subprocess.run([bins/name, *args], env=env, capture_output=True, timeout=60)
        elapsed = (time.perf_counter_ns() - start) / 1e6
        assert proc.returncode == status and not proc.stderr, (name, proc.returncode, proc.stderr[:100])
        out = proc.stdout
        if unordered:
            out = b''.join(sorted(out.splitlines(keepends=True)))
        digest = hashlib.sha256(out).hexdigest()
        assert (digest if isinstance(expected, str) else out) == expected, (name,digest,out[:80])
        if trial >= 3:
            samples.append(elapsed)
    print(name, status, len(out), digest, f'{statistics.mean(samples):.3f}',
          f'{statistics.median(samples):.3f}', samples, flush=True)


with tempfile.TemporaryDirectory() as tmp:
    os.chdir(tmp)
    subprocess.run(['sh', src/'llvm/fixture.sh'], env=env, check=True)
    for f in data.iterdir():
        Path(f.name).write_bytes(f.read_bytes())
    measure('hello_args', ['race'], b'race\nastra\n', 17)
    measure('mem_arena_stress', [], b'77476032\n')
    measure('fs_scan_walk', [], b'6144\n')
    measure('clever-sum', ['numbers.csv', '3', ',', '4'], Path('sum.want').read_bytes())
    measure('clever-find', ['-j','1','-g','*.txt','corpus'], Path('find.want').read_bytes(), unordered=True)
    measure('clever-rg', ['-j','1','-n','-g','*.txt','^(ALPHA|BETA) [0-9]{3} end$','corpus'],
            Path('rg.want').read_bytes(), unordered=True)
    measure('json', [], '452c361dd47276e0d0c1fa1af53ed135b5082338b79fd4561200beb8912a452b')
    measure('markdown', [], 'f26222803845c4023efa233793f72c2d1d786da3ee166dcc8e09444b3c0b8f48')
    measure('zstd', [], Path('book').read_bytes())
    measure('evm', [], 'cd7058d10c765cb1267d1b69d2b7cb5852cc6816e3bd6ee491e03288fa31fc92')
    measure('pq', [], '5b6e564020be72c1f8f3d4c8c55d5529af2d47acc707b79ab1a057a8644d550f')
    subprocess.run([bins/'crypto'], check=True)
