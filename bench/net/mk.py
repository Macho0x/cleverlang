#!/usr/bin/env python3
"""mk.py CLEVER SRC.clvr OUT.c: SRC as C for Linux x86-64 with this checkout's C runtime in it
(runtime/clever_io.c, clever_sys.c, clever_uring.c), so that a runtime change is measured
without rebuilding the compiler."""
import pathlib, subprocess, sys, tempfile
clever, src, out = sys.argv[1:4]
root = pathlib.Path(__file__).resolve().parents[2]
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d)
    subprocess.run([clever, "c", src, "--exe", "--via-c", "--keep-c", "--platform", "linux-x86_64", "-o", str(d / "p")], check=True)
    c = (d / "p.c").read_text()
a, b = c.index("/* runtime/clever_io.c */"), c.index("/* clever c --exe (SPEC")
# the compiled sys unit, between the lines of clever_io.c around its #include
sys_unit = c[c.index("  return copy;\n}\n", a) + len("  return copy;\n}\n"):c.index("static bool sysabi_present(uint8_t *p)", a)]
io = (root / "runtime/clever_io.c").read_text()
for name, text in [("clever_sys.c", (root / "runtime/clever_sys.c").read_text()), ("clever_sys.inc", sys_unit),
                   ("clever_uring.c", (root / "runtime/clever_uring.c").read_text())]:
    assert io.count(f'#include "{name}"') == 1, name
    io = io.replace(f'#include "{name}"', text)
tasks = "#define CLV_FD_TASKS 1\n" if any(f"UINT64_C(0x{k}000000000000000)" in c[:a] for k in "56") else ""  # Driver.fdTasksDefine
pathlib.Path(out).write_text(c[:a] + tasks + "/* runtime/clever_io.c */\n" + io + "\n" + c[b:])
