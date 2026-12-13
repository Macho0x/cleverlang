"""Build the unified target matrix, with per-process tool and object receipts."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import hashlib
import os
import re
import shlex
import shutil
import subprocess
import tempfile

root = Path('out/grand')
projects = Path(os.getenv('CLEVER_PROJECTS', Path.home()/'projects/clever'))
lab = Path(os.getenv('CLEVER_APPS', projects/'native-lab/blood/release-git'))
compiler = os.getenv('CLEVER', '.lake/build/bin/clever')
tools = root/'audit'
basic = 'hello_args mem_arena_stress fs_scan_walk net_tcp_epoll threads_par_race math_dns_check'.split()
stress = ['high_fd', 'ipv6', 'timeout_progress']
regression = 'async_sim async_tcp_1000 sysudp oracles scan-direct scan-fused sysfs mapfile scan par'.split()
apps = 'clever-rg clever-find clever-sum dulce json markdown zstd evm pq'.split()
platforms = ['darwin-arm64', 'linux-arm64', 'linux-x86_64']
linux_flags = '--gc-sections -static -pie --no-dynamic-linker -z noexecstack -z relro -z now -e _start -s'.split()


def prepare():
    tools.mkdir(parents=True, exist_ok=True)
    for name in ['opt', 'llc', 'ld.lld', 'clang', 'clang++', 'cc', 'gcc', 'c++']:
        tool = tools/name
        permitted = name in ['opt', 'llc', 'ld.lld']
        script = ['#!/bin/sh', 'set -eu', f'echo {name} >>"$EVENTS"',
                  'find "$TMPDIR" -name "*.c" >>"$EVENTS"']
        if name == 'ld.lld':
            script += ['for i do case "$i" in *.o) cp "$i" "$OBJ";; esac; done']
        script.append('exec ' + shlex.quote(shutil.which(name)) + ' "$@"' if permitted else 'exit 99')
        tool.write_text('\n'.join(script)+'\n')
        tool.chmod(0o755)
    dst = root/'dulce'
    (dst/'src').mkdir(parents=True, exist_ok=True)
    shutil.copyfile(lab/'dulce/clever.toml', dst/'clever.toml')
    for f in 'browse main plan render scan tree'.split():
        shutil.copyfile(lab/f'dulce/src/{f}.clvr', dst/f'src/{f}.clvr')
    subprocess.run(['bash', 'tests/llvm/perf/build.sh'], check=True)


def src(name):
    if name == 'dulce':
        return root/'dulce/src/main.clvr'
    if name.startswith('clever-'):
        return lab/name/'src/main.clvr'
    if name in apps:
        return Path('out/perf/src')/name/'main.clvr'
    if name in regression:
        return Path('tools/cross/progs/par.clvr' if name == 'par' else f'tests/io/{name}.clvr')
    if name == 'sandbox':
        name = 'fs_scan_walk'
    if name == 'crypto':
        return Path('tests/llvm/perf/crypto.clvr')
    return Path('tests/cleverlibc')/(name+'.clvr')


def run(*args):
    return subprocess.check_output(args, text=True)


def build(job):
    target, name = job
    mac = target.startswith('darwin')
    dest = root/('baseline' if args.baseline else 'llvm')/target.removeprefix('linux-')
    if not mac and name in basic:
        dest /= 'cleverlibc'
    if not mac and name in regression:
        dest /= 'regression'
    dest.mkdir(parents=True, exist_ok=True)
    exe = dest/name
    obj = exe.with_suffix('.o')
    events = exe.with_suffix('.events')
    events.write_text('')
    flags = ['--sandbox'] if name == 'sandbox' else []
    command = [compiler, 'c', src(name), '--exe', '--platform', target, '--llvm',
               '--cleverlibc', '--release', '--keep-ll', *flags, '-o', exe]
    with tempfile.TemporaryDirectory(dir=tools) as tmp:
        env = dict(os.environ, CLEVER_TRACE_EXEC='1', EVENTS=str(events.resolve()),
                   OBJ=str(obj.resolve()), TMPDIR=str(Path(tmp).resolve()),
                   CC=str((tools/'clang').resolve()), CLEVER_CC=str((tools/'clang').resolve()),
                   PATH=str(tools.resolve())+os.pathsep+os.environ['PATH'])
        proc = subprocess.run(command, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        exe.with_suffix('.log').write_text(proc.stdout)
        assert proc.returncode == 0, (exe, proc.stdout[-900:])
        assert not list(Path(tmp).rglob('*.c'))
    wanted = ['opt','llc'] + ([] if mac else ['ld.lld'])
    assert events.read_text().splitlines() == wanted, events
    trace = proc.stdout.splitlines()
    assert len(trace) == 3 and all(line.startswith('exec ') for line in trace), trace
    assert [Path(line.split()[1]).name for line in trace] == ['opt','llc','ld' if mac else 'ld.lld']
    assert not re.search(r'clang|\.c(\s|$)|musl', proc.stdout)
    assert not exe.with_suffix('.c').exists()
    ir = exe.with_suffix('.ll')
    asm = subprocess.run(['llvm-as',ir,'-o',os.devnull], capture_output=True)
    assert not asm.returncode and not asm.stderr, (ir,asm.stderr[:500])
    if mac:
        deps = run('otool','-L',exe)
        assert [l.split()[0] for l in deps.splitlines()[1:]] == ['/usr/lib/libSystem.B.dylib'], deps
        assert 'Mach-O 64-bit executable arm64' in run('file',exe)
        undefined = run('nm','-u',exe)
        # The platform module declares each libSystem operation. LLVM also
        # references the Mach-O thread-local bootstrap for worker builds.
        imports = {'_'+name for name in re.findall(r'^declare .*?@(\w+)\(',ir.read_text(),re.M)}
        actual = {line.split()[-1] for line in undefined.splitlines()}
        unexpected = actual - imports - {'__tlv_bootstrap'}
        assert not unexpected, (exe,unexpected)
        exe.with_suffix('.headers').write_text(deps+undefined)
    elif not args.baseline:
        hdr = run('llvm-readelf','-hldWr',exe)
        exe.with_suffix('.headers').write_text(hdr)
        for pattern in [r'Type:\s+DYN', 'GNU_RELRO', 'GNU_STACK.* RW ', 'BIND_NOW', 'FLAGS_1.*PIE']:
            assert re.search(pattern,hdr), (exe,pattern)
        assert not re.search('INTERP|NEEDED|TEXTREL|RWE',hdr), exe
        assert all(r.endswith('_RELATIVE') for r in re.findall(r'R_(?:X86_64|AARCH64)_\w+',hdr))
        raw = exe.with_suffix('.raw')
        subprocess.run(['ld.lld',*linux_flags[:-1],obj,'-o',raw],check=True)
        assert not run('llvm-nm','-u',raw).strip()
        assert not re.search('musl|glibc|libc\\.so|pthread_|clever_(io|sys|rt)\\.c',run('llvm-nm',raw))
        with tempfile.TemporaryDirectory(dir=tools) as tmp:
            relink = Path(tmp)/'copy'
            subprocess.run(['ld.lld',*linux_flags,obj,'-o',relink],check=True)
            assert exe.read_bytes() == relink.read_bytes()
    print('PASS',exe,exe.stat().st_size,hashlib.sha256(exe.read_bytes()).hexdigest(),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument('--target', choices=platforms)
    parser.add_argument('--baseline', action='store_true')
    parser.add_argument('only', nargs='*')
    args = parser.parse_args()
    prepare()
    jobs = []
    for target in ([args.target] if args.target else platforms):
        mac = target.startswith('darwin')
        if args.baseline and mac:
            continue
        extra = regression[:3] if mac else regression+['sandbox']
        names = basic+stress+extra+['crypto']+apps
        if args.baseline:
            names = 'mem_arena_stress fs_scan_walk clever-sum clever-rg json markdown zstd'.split()
        jobs.extend((target,n) for n in (args.only or names))
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(build,jobs))
    print('PASS',len(jobs),'executables')
