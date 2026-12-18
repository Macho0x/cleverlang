#!/usr/bin/env bash
# `clever lsp` (SPEC-v3 §7.6): scripted JSON-RPC sessions (tests/lsp/NAME.json, driven by
# tests/lsp/client.py) compared with the recorded transcripts tests/lsp/NAME.out.jsonl:
#   session   hover, definition, symbols, diagnostics (tests/lsp/sample.clvr, broken.clvr, pkg/)
#   features  semantic tokens, completion, signature help, references, rename, formatting,
#             warnings, completion while the text does not compile (tests/lsp/features.clvr),
#             the conversions after `x.` on an integer, and a script (tests/lsp/script.clvs:
#             hover, every error, completion)
# The transcripts are Clever's own output, so they are regression goldens; their positions,
# types, token classes and edits were checked by hand against the .clvr files when they were
# recorded (`tests/lsp/run.sh --record` rewrites them).
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
for s in session features; do
  out=$(python3 tests/lsp/client.py "$C" "tests/lsp/$s.json")
  if [[ "${1:-}" == --record ]]; then
    printf '%s\n' "$out" > "tests/lsp/$s.out.jsonl"
    echo "recorded tests/lsp/$s.out.jsonl"
    continue
  fi
  diff -u "tests/lsp/$s.out.jsonl" <(printf '%s\n' "$out") \
    || { echo "lsp: the $s transcript differs"; exit 1; }
  echo "lsp: $(wc -l < "tests/lsp/$s.out.jsonl" | tr -d ' ') messages match the recorded $s"
done

# Issue #66 regressions: src/ directory packages, percent-encoded file:// URIs, unsaved
# package headers, lex errors after the header, and surfacing package load errors rather
# than falling back to uncombined parsing (which reported `package`/`import` as bad decls).
python3 - "$C" <<'PY'
import json, os, subprocess, sys, tempfile

clever = os.path.abspath(sys.argv[1])

def rpc(obj):
    b = json.dumps(obj).encode()
    return f"Content-Length: {len(b)}\r\n\r\n".encode() + b

def parse_msgs(raw):
    out, i = [], 0
    while i < len(raw):
        h_end = raw.index(b"\r\n\r\n", i)
        hdr = raw[i:h_end].decode()
        length = int([l.split(":", 1)[1].strip() for l in hdr.splitlines() if l.lower().startswith("content-length:")][0])
        body = raw[h_end + 4 : h_end + 4 + length]
        out.append(json.loads(body))
        i = h_end + 4 + length
    return out

def diags_for(uri, text, env=None):
    inp = (
        rpc({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}})
        + rpc({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": {"uri": uri, "languageId": "clever", "version": 1, "text": text}
        }})
        + rpc({"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None})
        + rpc({"jsonrpc": "2.0", "method": "exit", "params": None})
    )
    r = subprocess.run([clever, "lsp"], input=inp, capture_output=True, env=env)
    assert r.returncode == 0, f"clever lsp exited {r.returncode}: {r.stderr.decode()}"
    for m in parse_msgs(r.stdout):
        if m.get("method") == "textDocument/publishDiagnostics":
            return m["params"]["diagnostics"]
    raise AssertionError("no publishDiagnostics notification")

with tempfile.TemporaryDirectory() as d:
    # 1. src/ package in a directory with percent-encoded URI characters (`+`), plus unsaved new file
    pkg = os.path.join(d, "a+b")
    os.makedirs(os.path.join(pkg, "src"))
    with open(os.path.join(pkg, "clever.toml"), "w") as f:
        f.write('[package]\nname = "demo"\n')
    src = "package demo\n\nimport std.strings.hexDecode\n\nfun f(): U8 = 0u8\n"
    p_saved = os.path.join(pkg, "src", "hash.clvr")
    with open(p_saved, "w") as f:
        f.write(src)
    uri_enc = "file://" + p_saved.replace("+", "%2B")
    ds = diags_for(uri_enc, src)
    assert ds == [], f"expected no diagnostics for percent-encoded src/ package, got {ds}"

    # 2. Unsaved buffer with package/import header calling sibling `f` (not yet on disk)
    p_new = os.path.join(pkg, "src", "unsaved.clvr")
    src_new = "package demo\n\nimport std.strings.hexDecode\n\nfun g(): U8 = f()\n"
    ds_new = diags_for("file://" + p_new.replace("+", "%2B"), src_new)
    assert ds_new == [], f"expected no diagnostics for unsaved src/ package file, got {ds_new}"

    # 3. Lex error later in the buffer must not hide package/import header
    src_bad_lex = src + '\nfun broken(): U8 { val s = "unterminated\n 0u8 }\n'
    ds_lex = diags_for(uri_enc, src_bad_lex)
    assert ds_lex, "expected diagnostic for unterminated string"
    for diag in ds_lex:
        assert "got identifier `package`" not in diag["message"], f"header lost on lex error: {ds_lex}"
        assert "got identifier `import`" not in diag["message"], f"header lost on lex error: {ds_lex}"

    # 4. Missing dependency in store must report the load error, not bogus `package`/`import` parse errors
    pkg2 = os.path.join(d, "missing_dep")
    os.makedirs(os.path.join(pkg2, "src"))
    with open(os.path.join(pkg2, "clever.toml"), "w") as f:
        f.write('[package]\nname = "eip712"\n\n[deps]\ncrypto = { hash = "sha256:' + '0'*64 + '" }\n')
    p2 = os.path.join(pkg2, "src", "hash.clvr")
    src2 = "package eip712\n\nimport crypto.hash.keccakF1600\n\nfun f(): U8 = 0u8\n"
    with open(p2, "w") as f:
        f.write(src2)
    env = dict(os.environ)
    env["CLEVER_CACHE"] = os.path.join(d, "empty-cache")
    ds_missing = diags_for("file://" + p2, src2, env=env)
    assert len(ds_missing) == 1 and "not in the store" in ds_missing[0]["message"], \
        f"expected store error diagnostic, got {ds_missing}"

print("lsp: issue #66 src/ package, percent-encoded URI, unsaved buffer, load error: ok")
PY
