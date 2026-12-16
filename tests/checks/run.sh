#!/usr/bin/env bash
# `clever checks --input` (SPEC-v3 §1.2): on tests/checks/input.clvr it lists exactly the two
# bounds checks of `decodeTrapping` (its index reads the bytes the host passed), on C and on
# wasm; `decodeChecked` rejects short input and keeps no input-dependent site; the overflow
# sites of `mix` see only a loop counter and are left out (they are listed without --input).
set -euo pipefail
cd "$(dirname "$0")/../.."
C=${CLEVER:-.lake/build/bin/clever}
for t in c wasm; do
  "$C" checks tests/checks/input.clvr --target $t --input --json > out/checks_input.$t.json
  "$C" checks tests/checks/input.clvr --target $t --json > out/checks_all.$t.json
  python3 - "$t" <<'PY'
import json, sys
t = sys.argv[1]
inp = json.load(open(f"out/checks_input.{t}.json"))
every = json.load(open(f"out/checks_all.{t}.json"))
got = sorted((r["func"], r["kind"], r["line"], r["col"]) for r in inp)
want = [("decodeTrapping", "bounds", 12, 49), ("decodeTrapping", "bounds", 12, 73)]
if got != want:
    sys.exit(f"checks --input ({t}): got {got}, want {want}")
if not any(r["func"] == "mix" and r["kind"] == "overflow" for r in every):
    sys.exit(f"checks ({t}): the overflow sites of mix are missing without --input")
print(f"checks --input ({t}): the 2 input-dependent sites of decodeTrapping, mix left out")
PY
done

# A check that fails whenever it is reached is a warning of `clever c` with its position
# (SPEC-v1 §12.1), not an error; the C has one zeroing per `[0; N]` and compiles without
# -Wall warnings (no `x != x` guards).
"$C" c tests/checks/always.clvr -o out/checks_always.c 2> out/checks_always.err
got=$(grep -o '^tests/checks/always.clvr:[0-9]*:[0-9]*: warning: .* always fails its bounds check' out/checks_always.err | cut -d: -f2,3 | tr '\n' ' ')
if [ "$got" != "5:46 10:38 " ]; then
  echo "clever c warnings: got '$got', want '5:46 10:38 '"; cat out/checks_always.err; exit 1
fi
${CC:-clang} -std=c11 -O3 -Wall -Wextra -Werror -c out/checks_always.c -o out/checks_always.o
zeroed=$(awk '/Flow function zeroed_impl /{p=1; next} /Flow function/{p=0} p' out/checks_always.c)
fills=$(grep -c '__builtin_memset' <<< "$zeroed")
if [ "$fills" != 2 ] || grep -q 'rep_end' <<< "$zeroed"; then
  echo "zeroing: want one memset per buffer of zeroed and no element loop"; exit 1
fi
echo "clever c: 2 always-failing checks warned, guarded one not; clean C, one zeroing per buffer"

# A `val` that shadows an outer `var` of the same name is a warning (SPEC-v1 §12.1).
"$C" check tests/checks/shadow.clvr 2> out/checks_shadow.err > /dev/null
want='tests/checks/shadow.clvr:6:5: warning: `val acc` shadows the `var acc` declared at 4:3; to update that variable write `acc = …`'
if [ "$(cat out/checks_shadow.err)" != "$want" ]; then
  echo "clever check shadow.clvr: got"; cat out/checks_shadow.err; echo "want"; echo "$want"; exit 1
fi
echo "clever check: a val shadowing a var is warned, a val shadowing a val is not"

# Facts inside `switch` arms (0.3.2): `pick` and the default-arm functions are `@noabort` and
# accepted, since each arm knows its scrutinee; the one check of `pickAt`, inside an arm, is
# listed, and the same file with `@noabort` on `pickAt` is rejected.
"$C" c tests/checks/switch.clvr -o out/checks_switch.c --require-noabort
grep -q 'switch (' out/checks_switch.c || { echo "checks_switch.c: no C switch"; exit 1; }
"$C" checks tests/checks/switch.clvr --json > out/checks_switch.json
python3 - <<'PY'
import json, sys
got = sorted((r["func"], r["kind"], r["line"]) for r in json.load(open("out/checks_switch.json")))
want = [("pickAt", "bounds", 51)]
if got != want:
    sys.exit(f"checks switch.clvr: got {got}, want {want}")
PY
python3 -c 'import sys; s = open(sys.argv[1]).read(); open(sys.argv[2], "w").write(s.replace("\nexport fun pickAt", "\n@noabort\nexport fun pickAt"))' \
  tests/checks/switch.clvr out/checks_switch_bad.clvr
if "$C" c out/checks_switch_bad.clvr -o out/checks_switch_bad.c --require-noabort 2> out/checks_switch_bad.err; then
  echo "--require-noabort accepted a trap inside a switch arm"; exit 1
fi
grep -q 'pickAt: FAILED (sites pickAt: index out of bounds' out/checks_switch_bad.err ||
  { echo "checks_switch_bad: want pickAt's noabort obligation to fail"; cat out/checks_switch_bad.err; exit 1; }
echo "switch arms: facts per arm discharge pick's checks; pickAt's check in an arm is kept and rejected under @noabort"
# every ladder of switch_inline.clvr folds, the ones in inlined helpers once per copy: the
# number of C switches of each function (a ladder left as nested `if`s compiles and runs the
# same, so only this notices)
"$C" c tests/cases/switch_inline.clvr -o out/checks_switch_inline.c
python3 - <<'PY'
import re, sys
fn, got = None, {}
for l in open("out/checks_switch_inline.c"):
    if not l.startswith(" ") and l.rstrip().endswith("{") and "(" in l:
        fn = re.sub(r"^clv_f\d+_", "", re.search(r"(\w+)\(", l).group(1))
    elif "switch (" in l:
        got[fn] = got.get(fn, 0) + 1
want = {"twice": 2, "stepA": 1, "stepB": 2, "binop": 1, "ends": 1, "convU8": 1, "convU64": 1, "twoLadders": 2}
if got != want:
    sys.exit(f"checks switch_inline.clvr: switches per function: got {got}, want {want}")
PY
echo "switch folding: inlined helpers, tuple values, converted constants, a ladder after other work"
# the GPU printers take a `switch` back as its `ite` chain (before legalization)
"$C" cuda --cu tests/cases/switch_gpu.clvr -o out/switch_gpu.cu
"$C" wgsl tests/cases/switch_gpu.clvr -o out/switch_gpu.wgsl
echo "switch in GPU kernels: clever cuda --cu and clever wgsl accept it"
