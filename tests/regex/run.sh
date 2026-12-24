#!/usr/bin/env bash
# std.regex: the module's laws on generated inputs (`clever test`), and tests/regex/regex_test.clvr
# compiled natively: its table of syntax and error cases, the ReDoS check (a?^25 a^25 on
# "a" * 25 in under 10 ms), and findAll on random patterns against Python's `re`.
#
#   tests/regex/run.sh [N]      (N generated inputs per law, default 300)
set -euo pipefail
cd "$(dirname "$0")/../.."
export CLEVER=${CLEVER:-.lake/build/bin/clever} N=${1:-300}
# this checkout's std, also when .lake is a link to another checkout's
export CLEVER_STD="$PWD/lib/std"
M=lib/std/src/regex/regex.clvr
export M
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0

law() {  # law NAME
  local out
  if out=$("$CLEVER" test "$M" --law "$1" --n "$N" 2>&1) && grep -qF "ok law $1 " <<<"$out"; then
    echo "ok   law $1"
  else
    echo "FAIL law $1"
    echo "$out" | tail -5
    return 1
  fi
}
export -f law
# the laws in parallel, under the suite's core pool, beside the native part
sed -n 's/^law \([A-Za-z0-9_]*\).*/law \1/p' "$M" > "$tmp/laws"
[[ -s "$tmp/laws" ]] || { echo "FAIL no laws in $M"; exit 1; }
python3 tools/par.py < "$tmp/laws" > "$tmp/laws.out" 2>&1 &
laws=$!

if "$CLEVER" c tests/regex/regex_test.clvr --exe -o "$tmp/regex_test"; then
  if "$tmp/regex_test"; then echo "ok   table and ReDoS"; else echo "FAIL table and ReDoS"; fail=1; fi
  python3 - "$tmp/regex_test" <<'PY' || fail=1
import random, re, subprocess, sys
rnd = random.Random(20261224)

# (our pattern, Python's, can it match nothing); a loop's body never can: there the empty
# iterations of Python's backtracking differ from RE2's and ours
def gen(d):
    k = rnd.randrange(10 if d else 6)
    if k < 6:
        p = rnd.choice(["a", "b", "c", ".", "[ab]", "[^a]", "[b-c]", r"\w", r"\s", r"\D", r"\.", r"[\w.]"])
        return p, p, False
    if k == 6:
        p, q = rnd.choice([("^", "(?:^)"), ("$", r"(?:\Z)")])
        return p, q, True
    if k == 7:
        a, b = seq(d - 1), seq(d - 1)
        return f"({a[0]}|{b[0]})", f"(?:{a[1]}|{b[1]})", a[2] or b[2]
    a = seq(d - 1)
    return f"({a[0]})", f"(?:{a[1]})", a[2]

def seq(d):
    p, q, empty = "", "", True
    for _ in range(rnd.randrange(1, 4)):
        a, b, e = gen(d)
        op = rnd.choice(["", "", "*", "+", "?"])
        if e and op in ("*", "+"):
            op = ""
        p, q, empty = p + a + op, q + b + op, empty and (e or op in ("*", "?"))
    return p, q, empty

def spans(q, t):
    r, out, at, last = re.compile(q.encode()), "", 0, None
    while at <= len(t):
        m = r.search(t, at)
        if not m:
            break
        s, e = m.span()
        if s == e == last:
            at += 1
            continue
        out, last, at = out + f"{s}-{e};", e, e + (s == e)
    return out

cases = []
for _ in range(20000):
    p, q, _e = seq(3)
    cases.append((p, q, "".join(rnd.choice("aabbc. \n") for _ in range(rnd.randrange(13))).encode()))
bad = hits = 0
for i in range(0, len(cases), 500):
    part = cases[i:i + 500]
    argv = [sys.argv[1]] + [x for p, _q, t in part for x in (p.encode(), t)]
    got = subprocess.run(argv, stdout=subprocess.PIPE, check=True).stdout.decode().splitlines()
    assert len(got) == len(part), (len(got), len(part))
    for (p, q, t), g in zip(part, got):
        w = spans(q, t)
        hits += w != ""
        if g != w:
            bad += 1
            if bad <= 5:
                print(f"FAIL {p!r} on {t!r}: {g!r}, Python {w!r}")
print(f"{'FAIL' if bad else 'ok  '} against Python's re: {len(cases)} cases, {hits} with matches, {bad} differ")
sys.exit(bad != 0)
PY
else
  echo "FAIL tests/regex/regex_test.clvr does not build"; fail=1
fi
wait "$laws" || fail=1
cat "$tmp/laws.out"
[[ $fail == 0 ]] && echo "ALL OK" || { echo "FAILED"; exit 1; }
