"""Bind real .expect invocations to Io entry points. Compare the interpreter,
expected decimal stdout, and the same release executables on both targets."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os
import re
import subprocess
import sys

root = Path("out/perf/differential")
compiler = os.getenv("CLEVER", ".lake/build/bin/clever")
types = r"(?:U(?:8|16|32|64)|Bool)"
signature = re.compile(r"export\s+(?:partial\s+)?fun\s+(\w+)\(([^()]*)\)\s*(?::\s*("+types+r")\b|\{)")
views = re.compile(r"&(mut )?(?:Bytes|Slice<(U8|U16|U32|U64)>)$")


def wrapper(src):
    text = src.read_text()
    funcs = {f: (ps, t) for f, ps, t in signature.findall(text)}
    seen, body, output = set(), [], []
    # These tests require host imports, a sandbox, code generation next
    # to the source, or an exact recursion budget broken by the extra main.
    if src.stem in {"extern", "req_basic", "sandbox_read", "macro_fields",
                    "stack_limit_64k", "stack_limit_1m"}:
        return
    if "fun main(" in text:
        return
    for chunk in src.with_suffix(".expect").read_text().split(">>> ")[1:]:
        rows = chunk.strip().splitlines()
        if len(rows) < 2 or len(rows[0]) > 1800 or rows[1].startswith("trap"):
            continue
        name, *values = rows[0].split()
        if name in seen or name not in funcs:
            continue
        params, result = funcs[name]
        params = [x.strip() for x in params.split(",") if x.strip()]
        if len(params) != len(values):
            continue
        before, after, args, want = [], [], [], []
        for j, (arg, val) in enumerate(zip(params, values)):
            if ":" not in arg:
                break
            key, ty = (s.strip() for s in arg.split(":"))
            view = views.fullmatch(ty)
            if view and re.fullmatch(r"\[(?:[0-9]+,?)+\]", val):
                typ = view[2] or "U8"
                items = val[1:-1].split(",")
                if len(items) > 128:
                    break
                local = f"buf{len(seen)}x{j}"
                before.append(f"var {local}: Array<{typ}, {len(items)}> = {val}")
                args.append(local)
                if view[1]:
                    line = next((r for r in rows[2:] if r.startswith(key + " = [")), "")
                    if not line:
                        break
                    data = re.findall("[0-9]+", line.split("[", 1)[1])
                    if len(data) != len(items):
                        break
                    want.extend(data)
                    cast = "" if typ == "U64" else ".toU64()"
                    after.append(f"for (k in 0u64 until {len(items)}) {{ io.out.printU64({local}[k]{cast}) }}")
            elif re.fullmatch(types, ty) and val.isdecimal() and ty != "Bool":
                cast = "" if ty == "U64" else f".trunc{ty}()"
                args.append(f"({val}{ty.lower()} +% noise{cast})")
            elif ty == "Bool" and val in ("true", "false"):
                args.append(val)
            else:
                break
        else:
            call = f"{name}({', '.join(args)})"
            if result:
                if rows[1] in ("true", "false"):
                    want.insert(0, "1" if rows[1] == "true" else "0")
                elif rows[1].isdecimal():
                    want.insert(0, rows[1])
                else:
                    continue
                cast = "" if result == "U64" else ".toU64()"
                call = f"io.out.printU64({call}{cast})"
            if want:
                seen.add(name)
                body.extend(before + [call] + after)
                output.extend(want)
                if len(seen) == (12 if src.stem == "hw_aes" else 5):
                    break
    if seen:
        source = text + "\npartial fun main(io: Io): U8 {\n  val noise = io.args.len()\n  "
        return source + "\n  ".join(body) + "\n  0u8\n}\n", "\n".join(output)+"\n", sorted(seen)


def build(item):
    src, (program, want, calls) = item
    file = root / (src.stem + ".clvr")
    file.write_text(program)
    file.with_suffix(".want").write_text(want)
    with file.with_suffix(".log").open("w") as log:
        run = subprocess.run([compiler, "run", file, "main"], stdout=subprocess.PIPE, stderr=log)
        if run.returncode or run.stdout != want.encode():
            print("reference mismatch", file, run.returncode, run.stdout[:90], flush=True)
            return 0
        for arch in ("arm64", "x86_64"):
            exe = root / arch / src.stem
            cmd = [compiler, "c", file, "--exe", "--llvm", "--cleverlibc", "--platform",
                   "linux-"+arch, "--release", "-o", exe]
            if subprocess.run(cmd, stdout=log, stderr=log).returncode:
                print("build failed", exe, flush=True)
                return 0
    print("built", src.name, *calls, flush=True)
    return len(calls)


if __name__ == "__main__":
    root.mkdir(exist_ok=True, parents=True)
    for arch in ("arm64", "x86_64"):
        (root/arch).mkdir(exist_ok=True)
    (root/"clever.toml").write_text((Path("tests/clever.toml").read_text()).replace("../", str(Path.cwd())+"/"))
    jobs = [(f, w) for f in sorted(Path("tests/cases").glob("*.clvr"))
            if f.with_suffix(".expect").exists() and (w := wrapper(f))]
    print(len(jobs), "sources", sum(len(w[2]) for _, w in jobs), "invocations", flush=True)
    if "--list" in sys.argv:
        sys.exit()
    jobs.sort(key=lambda j: (j[0].stem in {"plain_sort", "std_collections"}, j[0].stat().st_size), reverse=True)
    with ThreadPoolExecutor(max_workers=5) as pool:
        counts = list(pool.map(build, jobs))
    if not all(counts) or len(jobs) < 100:
        sys.exit("differential build or reference error")
    (root/"manifest").write_text("".join(src.stem+"\n" for src, _ in jobs))
    for arch, plat in [("arm64","arm64"), ("x86_64","amd64")]:
        subprocess.run(["docker","run","--rm","--platform","linux/"+plat,"-v",str(root.resolve())+":/t:ro",
                        "alpine:3.20","sh","-ec", """
          cd /t
          while read -r name; do
            timeout 30 "./$1/$name" >/tmp/actual
            cmp "$name.want" /tmp/actual
            echo "PASS $1 $name"
          done <manifest
        ""","sh",arch],check=True)
    print("PASS",len(jobs),"sources",sum(counts),"calls per architecture")
