#!/usr/bin/env bash
# `clever c F --exe -o prog` leaves only the executable, by direct LLVM (the default) and through
# C. `--via-c` writes the C to a temporary directory and removes it once `$CC` has
# run, failed or not; `--keep-c` (and `-g`, whose debug information names the C file) keep it as
# prog.c, with the parallel runtime in prog.rt/ (issue #55). `clever c F -o out.c` is unchanged.
set -euo pipefail
cd "$(dirname "$0")/../.."
CLEVER=${CLEVER:-$PWD/.lake/build/bin/clever}
OUT=$PWD/out/keep_c
rm -rf "$OUT"
mkdir -p "$OUT"
# tests/stack/exe.clvr: a main(io: Io); tests/io/mapfile.clvr: one with `par for` (the runtime)
SEQ=$PWD/tests/stack/exe.clvr
PAR=$PWD/tests/io/mapfile.clvr
fail=0
bad() { echo "FAIL: $*"; fail=1; }
# the files of a directory, one per line, sorted (directories with a trailing /)
files() { (cd "$1" && find . -mindepth 1 -maxdepth 1 | sed 's|^\./||' | while read -r f; do
  if [[ -d $f ]]; then echo "$f/"; else echo "$f"; fi; done | sort | tr '\n' ' '); }
expect() { # expect DIR "FILES" WHAT
  local got; got=$(files "$1")
  [[ $got == "$2" ]] || bad "$3: $1 holds '$got', want '$2'"
}

# 1. by default only the executable
for prog in seq par; do
  src=$SEQ; [[ $prog == par ]] && src=$PAR
  for how in default via-c; do
    flag=; [[ $how == via-c ]] && flag=--via-c
    d=$OUT/$how-$prog; mkdir -p "$d"
    (cd "$d" && "$CLEVER" c "$src" --exe $flag -o app) || bad "clever c $src --exe $flag -o app: exit $?"
    expect "$d" "app " "clever c --exe $flag ($prog)"
  done
done
for how in default via-c; do
  "$OUT/$how-seq/app" > /dev/null || [[ $? == 7 ]] || bad "the executable of $SEQ does not run ($how)"
done

# 2. --keep-c: the C beside it, and the runtime for `par for`
d=$OUT/keep-seq; mkdir -p "$d"
(cd "$d" && "$CLEVER" c "$SEQ" --exe -o app --keep-c) || bad "clever c --exe --keep-c: exit $?"
expect "$d" "app app.c " "clever c --exe --keep-c"
grep -q 'clever_main' "$d/app.c" || bad "app.c of --keep-c is not the program's C"
d=$OUT/keep-par; mkdir -p "$d"
(cd "$d" && "$CLEVER" c "$PAR" --keep-c --exe -o app) || bad "clever c --exe --keep-c (par): exit $?"
expect "$d" "app app.c app.rt/ " "clever c --exe --keep-c (par)"
[[ -f $d/app.rt/clever_rt.c ]] || bad "--keep-c: no app.rt/clever_rt.c"

# 3. a failing $CC: exit 2, and still no C left behind
d=$OUT/cc-fails; mkdir -p "$d"
code=0; (cd "$d" && CC=false "$CLEVER" c "$SEQ" --exe --via-c -o app 2> err.txt) || code=$?
[[ $code == 2 ]] || bad "clever c --exe --via-c with CC=false: exit $code, want 2"
rm -f "$d/err.txt"
expect "$d" "" "clever c --exe --via-c with CC=false"

# 4. without --exe the C is the output, as before; --keep-c is refused there and with the
# incremental build
d=$OUT/plain; mkdir -p "$d"
(cd "$d" && "$CLEVER" c "$SEQ" -o app.c) || bad "clever c -o app.c: exit $?"
expect "$d" "app.c " "clever c -o app.c"
code=0; (cd "$d" && "$CLEVER" c "$SEQ" --keep-c -o x.c 2> /dev/null) || code=$?
[[ $code == 2 ]] || bad "clever c --keep-c without --exe: exit $code, want 2"
code=0; (cd "$d" && "$CLEVER" c "$SEQ" --exe --split-units --keep-c -o y 2> /dev/null) || code=$?
[[ $code == 2 ]] || bad "clever c --exe --split-units --keep-c: exit $code, want 2"
expect "$d" "app.c " "the refused --keep-c runs"

if [[ $fail == 0 ]]; then echo "ok clever c --exe: no C left behind by default, prog.c with --keep-c"
else exit 1; fi
