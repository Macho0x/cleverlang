#!/usr/bin/env python3
"""Check detach, empty loops, bounds traps and the in-process CLI path."""
import os
from pathlib import Path
import subprocess
import tempfile

clever = Path(os.environ.get('CLEVER', '.lake/build/bin/clever')).resolve()
no_tools = dict(os.environ, PATH='/nonexistent', CC='/missing', CLEVER_NAT='/missing',
                TMPDIR='/nonexistent', RACE_VALUE='native')

def check(file, args, want, status=0):
    for mode in ['--jit', '--natir', '--clang']:
        env = no_tools if mode == '--jit' else dict(os.environ, RACE_VALUE='native')
        p = subprocess.run([clever, 'run', mode, file, '--', *args], env=env,
                           capture_output=True, timeout=120)
        assert (p.stdout, p.stderr, p.returncode) == (want, b'', status), (mode, p)
    print(file, args, status, 'OK')

check('tests/cleverlibc/hello_args.clvr', ['--consensus'], b'--consensus\nnative\n', 17)
with tempfile.TemporaryDirectory() as tmp:
    file = Path(tmp)/'main.clvr'
    file.write_text('''
fun update(y: &mut Buf<U32>, x: &Buf<U32>, off: U64, n: U64) {
  for (i in 0u64 until n) { y[off +% i] = x[i] +% 5u32 }
}
fun main(io: Io) {
  var y = Buf<U32>.zeros(129u64)
  val x = y.share()
  val count = io.args.len()
  val start = if (count == 0u64) 0u64 else 0xffffffffffffffffu64
  update(y, x, start, if (count == 1u64) 0u64 else 129u64)
  io.out.printU64(y[128u64].toU64())
  io.out.printU64(x[128u64].toU64())
}
''')
    check(file, [], b'5\n0\n')
    check(file, ['empty'], b'0\n0\n')
    # Compare the language-level trap and exit status with direct native execution.
    for mode in ('--natir', '--jit'):
        p = subprocess.run([clever, 'run', mode, file, '--', 'out', 'of-range'],
                           capture_output=True, timeout=120)
        assert (p.stdout,p.stderr,p.returncode) == (b'trap: index out of bounds\n',b'',3), p
    print('out-of-range OK')
    p = subprocess.run([clever,'run','--jit',file,'--jit-bench','12'], env=no_tools,
                       capture_output=True, timeout=120, check=True)
    assert p.stdout == b'5\n0\n'*12 and p.stderr.count(b'jit_ns ') == 12
    print('12 in-process compile/execute cycles OK')
