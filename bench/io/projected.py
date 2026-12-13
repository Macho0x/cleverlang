"""Compare equal byte predicates on an isolated, warm, nonrecursive directory."""
from pathlib import Path
import tempfile, os, statistics, subprocess, time, random
compiler = Path(__file__).resolve().parents[2]/'.lake/build/bin/clever'
prefix = '''import std.io.*
fun main(io: Io): U8 {
  val (out, err, inp, fs0, clock, rng, net, args) = io
  var fs = fs0
  var scratch = Bytes.zeros(65536)
  var seen = 0u64
  for (i in 0u64 until 100u64) {
'''
suffix = '''
  }
  if (seen == 102400u64) { 0u8 } else { 3u8 }
}
'''
paths = {'projected': '''
    val ok = fs.forEachEntry(b"data", scratch) { name, kind ->
      if (kind == 1u8 && name.len > 0u64 && name[0u64] == 97u8) { seen = seen +% 1u64 }
    }
    if (!ok) { return 2u8 }
'''}
for key, header, read in [('full',43,'scanReadFull(h, scratch, 1u64)'),('slim',11,'scanReadSlim(h, scratch, 0u64)')]:
    paths[key] = '''
    val h = fs.scanOpen(0u64, b"data")
    if (h >> 63 != 0u64) { return 2u8 }
    for (batch in 0u64 until fsFail) {
      val r = fs.READ
      if (r >> 63 != 0u64) { return 2u8 }
      val n = r & 0x3fffffffffffffffu64
      if (n > scratch.len) { return 2u8 }
      var k = 0u64
      while (k < n) decreases (n - k) {
        if (n - k < HDRu64) { return 2u8 }
        val len = scratch[k + 1u64].toU64() | (scratch[k + 2u64].toU64() << 8)
        if (len == 0u64 || len > n - k - HDRu64) { return 2u8 }
        if (scratch[k] == 1u8 && scratch[k + HDRu64] == 97u8) { seen = seen +% 1u64 }
        k = k + HDRu64 + len
      }
      if (n == 0u64 || r >> 62 != 0u64) { break }
    }
    if (fs.scanClose(h) != 0u64) { return 2u8 }
'''.replace('HDR',str(header)).replace('READ',read)
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    (root/'data').mkdir()
    for i in range(2048):
        (root/'data'/('ab'[i%2] + str(i) + '-λ' * 31)).touch()
    env = dict(os.environ, HOME=tmp, CLEVER_ROOT=tmp)
    results = {key:[] for key in paths}
    for key,body in paths.items():
        source = root/(key+'.clvr')
        source.write_text(prefix+body+suffix)
        subprocess.run([compiler,'c',source,'--require-noabort','--exe','-o',root/key],check=True,env=env)
        subprocess.run([root/key],check=True,env=env)
    rng = random.Random(2454)
    for _ in range(7):
        for key in rng.sample(list(paths),3):
            start = time.perf_counter()
            subprocess.run([root/key],check=True,env=env)
            results[key].append(1000*(time.perf_counter()-start))
    for key,samples in results.items():
        print(key,round(statistics.median(samples),3),'ms', [round(x,2) for x in samples])
