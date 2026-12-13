#!/usr/bin/env python3
"""Check CLI aliases, binary formats, startup and host ABI with build tools off PATH."""
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

clever = Path(os.environ.get('CLEVER', '.lake/build/bin/clever')).resolve()
source = 'tests/cleverlibc/hello_args.clvr'
with tempfile.TemporaryDirectory(prefix='natir smoke ') as tmp:
    work = Path(tmp).resolve()
    tools = work / 'tools'
    tools.mkdir()
    (tools/'chmod').symlink_to('/bin/chmod')
    env = dict(os.environ, PATH=str(tools), CC='/missing/cc', RACE_VALUE='from env')
    for target, machine, arch in [('darwin-arm64', None, None), ('linux-arm64',183,'arm64'),
                                  ('linux-x86_64',62,'amd64')]:
        out = work / (target + ' spaced')
        subprocess.run([clever, 'c', source, '--exe', '--backend', 'natir', '--platform',
                        target, '--keep-natir', '-o', out], env=env, check=True)
        ir = subprocess.check_output([clever, 'c', source, '--natir', '--target', target], env=env)
        assert ir == Path(str(out)+'.natir').read_bytes()
        image = out.read_bytes()
        if machine is None:
            assert struct.unpack_from('<II', image) == (0xfeedfacf, 0x0100000c)
            cmd = [out]
        else:
            assert image[:6] == b'\x7fELF\x02\x01'
            assert struct.unpack_from('<HH', image, 16) == (2, machine)
            phoff, = struct.unpack_from('<Q', image, 32)
            size, count = struct.unpack_from('<HH', image, 54)
            headers = [struct.unpack_from('<II', image, phoff + i*size) for i in range(count)]
            assert headers == [(1, 5), (1, 6)]  # only PT_LOAD RX and RW
            if machine == 183:
                assert image.count(bytes.fromhex('010000d4')) >= 2  # svc #0 in entry and runtime
                assert bytes.fromhex('011000d4') not in image
            cmd = ['docker', 'run', '--rm', '--network', 'none', '--platform', 'linux/'+arch,
                   '-v', str(work)+':/w:ro', '-e', 'RACE_VALUE=from env', 'alpine:3.20',
                   '/w/'+out.name]
        result = subprocess.run(cmd + ['hello world'], capture_output=True,
                                env=dict(os.environ, RACE_VALUE='from env'))
        assert (result.stdout, result.stderr, result.returncode) == (b'hello world\nfrom env\n',b'',17), result
        print(json.dumps(dict(target=target, size=len(image), code=result.returncode,
                              stdout=result.stdout.decode(), machine=machine)))
    calls = work / 'live.calls'
    calls.write_text('noHostFlag 1\n')
    bad = subprocess.run([clever, 'c', 'tests/cases/extern.clvr', '--exe', '--natir',
                          '--calls', calls, '-o', work/'live'], env=env, capture_output=True)
    assert bad.returncode and b'host_flag' in bad.stderr, bad
    print('PASS reachable unresolved import rejected')
    noopt = work / 'noopt'
    subprocess.run([clever,'c',source,'--natir','--no-opt','--exe','-o',noopt], check=True, env=env)
    assert not Path(str(noopt)+'.natir').exists()
    p = subprocess.run([noopt,'ok'], capture_output=True, env=env)
    assert (p.returncode, p.stdout) == (17,b'ok\nfrom env\n'), p
    print('PASS --no-opt and temporary IR cleanup')
