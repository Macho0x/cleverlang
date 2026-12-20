"""Typecheck every standalone Clever example in the agent guide."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
os.chdir(root)
guide = Path("docs/LLM.md").read_text()
blocks = re.findall(r"^```clever\n(.*?)^```$", guide, re.M | re.S)
if not blocks or len(blocks) != guide.count("```clever"):
    raise SystemExit("Missing or malformed Clever examples")
with tempfile.TemporaryDirectory(dir="tests/docs") as tmp:
    for i, block in enumerate(blocks, 1):
        src = Path(tmp) / f"example{i}.clvr"
        src.write_text(block)
        subprocess.run([os.environ.get("CLEVER", ".lake/build/bin/clever"), "check", src.relative_to(root)],
                       check=True)
print(f"docs/LLM.md passed {len(blocks)} examples")
