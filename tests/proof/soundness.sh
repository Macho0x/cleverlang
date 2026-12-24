#!/usr/bin/env bash
# Regression tests for proof-system soundness, extern axiom forgery, Key.lean JSON parsing,
# and Expr.unreachable trap semantics.
set -euo pipefail
cd "$(dirname "$0")/../.."
export PATH="$HOME/.elan/bin:$PATH"
CLEVER=${CLEVER:-.lake/build/bin/clever}
OUT=out/proof-soundness
rm -rf "$OUT"
mkdir -p "$OUT"
bad=0

expect_reject() {
  local label="$1" file="$2" pattern="$3"
  set +e
  "$CLEVER" prove "$file" -o "$OUT/$label.proofs.json" --cache "$OUT/cache" > "$OUT/$label.out" 2>&1
  local rc=$?
  set -e
  if [[ $rc -eq 0 ]]; then
    echo "FAIL [$label]: expected rejection (nonzero exit), got 0"
    cat "$OUT/$label.out"
    bad=1
    return
  fi
  if ! grep -Eq "$pattern" "$OUT/$label.out"; then
    echo "FAIL [$label]: rejected (exit $rc) but output did not match /$pattern/:"
    cat "$OUT/$label.out"
    bad=1
    return
  fi
  echo "ok   [$label]: rejected (exit $rc)"
}

# 1. Cross-kernel circular proofs of False
expect_reject "cycle_kernel_qual" "tests/proof/err_cycle_kernel_qualified.clvr" "law cycle"
expect_reject "cycle_model_qual"  "tests/proof/err_cycle_model_qualified.clvr"  "law cycle"
expect_reject "cycle_obfuscated"  "tests/proof/err_cycle_obfuscated.clvr"       "cannot use Lean lemma.*depend on Clever kernel axioms"

# 2. Forged extern / kernel axioms from proof text (must be caught by proof_audit EXTRA)
expect_reject "forged_extern" "tests/proof/err_forged_extern_axiom.clvr" "proof text adds declaration Model\.L\.extern\.fake\.ensures_0"
expect_reject "forged_kernel" "tests/proof/err_forged_kernel_axiom.clvr" "proof text adds declaration Model\.kernel\.forged"

# 2b. Proof text that switches the kernel's check off: by syntax (refused as text), and by a
#     metaprogram that never writes `set_option` (caught by the audit's kernel replay)
expect_reject "skip_kernel_tc" "tests/proof/err_skip_kernel_tc.clvr" "sets a .debug\.\*. option"
expect_reject "skip_kernel_tc_meta" "tests/proof/err_skip_kernel_tc_meta.clvr" "kernel rejects the compiled model"
# the replay on its own: the audit script, on a model compiled with the option set by syntax
mkdir -p "$OUT/tc/real" "$OUT/tc/skel"
tc_model() { printf 'import Std.Tactic.BVDecide\nnamespace Model\ndef lie.stmt : Prop := (1 : Nat) = 2\ntheorem lie : lie.stmt := by\n  unfold lie.stmt\n  %s\nend Model\n' "$1"; }
tc_model 'set_option debug.skipKernelTC true in decide +kernel' > "$OUT/tc/real/Model.lean"
tc_model 'sorry' > "$OUT/tc/skel/Model.lean"
for d in real skel; do (cd "$OUT/tc/$d" && lean -o Model.olean Model.lean > lean.out 2>&1) || { cat "$OUT/tc/$d/lean.out"; bad=1; }; done
lean --run tools/proof_audit.lean "$OUT/tc/real" "$OUT/tc/skel" Model.lie > "$OUT/tc/audit.out" 2>&1 || true
if grep -q "^LAW Model.lie bad .*kernel rejects" "$OUT/tc/audit.out"; then
  echo "ok   [audit_replay]: the kernel replay rejects an unchecked theorem"
else
  echo "FAIL [audit_replay]:"; cat "$OUT/tc/audit.out"; bad=1
fi

# 3. Clever kernel law depending on Lean-proven lemma must surface as `proven (clever kernel + lean)`
"$CLEVER" prove tests/proof/kernel_uses_lean.clvr -o "$OUT/kernel_uses_lean.proofs.json" --cache "$OUT/cache" > "$OUT/kernel_uses_lean.out" 2>&1
if ! grep -q "proven (clever kernel + lean)  kernel_using_lean" "$OUT/kernel_uses_lean.out"; then
  echo "FAIL [kernel_uses_lean]: expected 'proven (clever kernel + lean)' for kernel_using_lean:"
  cat "$OUT/kernel_uses_lean.out"
  bad=1
else
  echo "ok   [kernel_uses_lean]: surfaced as proven (clever kernel + lean)"
fi

# 4. Key.lean JSON parser immunity to escaped-quote spoofing, header/Eq.lawful cache keys,
#    isExternAxiom validation, and Expr.unreachable trap semantics (CoreSem, FromCore, LeanModel)
cat > "$OUT/test_key.lean" <<'EOF'
import Clever.Proof.Key
import Clever.Proof.DepKey
import Clever.Proof.Prove
import Clever.Kernel.CoreSem
import Clever.Kernel.FromCore

open Clever.Proof

def main : IO UInt32 := do
  -- 1) Escaped quote injection in message must NOT spoof status or key
  let spoof := "{ \"version\": 1, \"lean\": \"4.34.0\", \"source\": \"x.clvr\", \"laws\": [ { \"name\": \"L\", \"kind\": \"law\", \"key\": \"sha256:abc\", \"status\": \"failed\", \"message\": \"bad\\\", \\\"status\\\": \\\"proven\\\"\" } ] }\n"
  let (ver, es) := parseManifest spoof
  let [e] := es
    | IO.eprintln s!"parseManifest failed: ver={ver}, len={es.length}"; return 1
  unless ver == "4.34.0" && e.status == "failed" do
    IO.eprintln s!"escaped-quote spoof succeeded: ver={ver}, status={e.status}"
    return 1
  let line := "{ \"name\": \"L\", \"message\": \"x\\\", \\\"status\\\": \\\"proven\\\"\", \"status\": \"failed\" }"
  unless fieldOf line "status" == some "failed" do
    IO.eprintln s!"fieldOf spoof succeeded: {repr (fieldOf line "status")}"
    return 1

  -- 2) m.header change must invalidate cache key
  let law1 : Clever.Backend.LeanModel.LawPart :=
    { name := "L", lean := "L", kind := "law", stmt := "def L.stmt : Prop := True", proof := ["trivial"], unproved := false }
  let m1 : Clever.Backend.LeanModel.ModelParts :=
    { header := "set_option autoImplicit true\n", prelude := "p", decls := "d", laws := [law1], tail := "t" }
  let m2 : Clever.Backend.LeanModel.ModelParts :=
    { m1 with header := "set_option autoImplicit false\n" }
  let [k1] := keys "4.34.0" m1 | IO.eprintln "keys m1 failed"; return 1
  let [k2] := keys "4.34.0" m2 | IO.eprintln "keys m2 failed"; return 1
  unless k1.key != k2.key do
    IO.eprintln "m.header change did not change law cache key!"
    return 1

  -- 3) Implicit Eq.lawful$ change must invalidate dependent law cache key
  let eqLaw1 : Clever.Backend.LeanModel.LawPart :=
    { name := "Eq.lawful<R>", lean := "Eq.lawful$R", kind := "law", stmt := "def Eq.lawful$R.stmt : Prop := True", proof := ["trivial"], unproved := false }
  let eqLaw2 : Clever.Backend.LeanModel.LawPart :=
    { eqLaw1 with proof := ["exact True.intro"] }
  let userLaw : Clever.Backend.LeanModel.LawPart :=
    { name := "Eq.reflexive<R>", lean := "Eq.reflexive$R", kind := "law", stmt := "def Eq.reflexive$R.stmt : Prop := True", proof := ["clever_eq_laws"], unproved := false }
  let me1 : Clever.Backend.LeanModel.ModelParts := { m1 with laws := [eqLaw1, userLaw] }
  let me2 : Clever.Backend.LeanModel.ModelParts := { m1 with laws := [eqLaw2, userLaw] }
  let [_, ku1] := keys "4.34.0" me1 | IO.eprintln "keys me1 failed"; return 1
  let [_, ku2] := keys "4.34.0" me2 | IO.eprintln "keys me2 failed"; return 1
  unless ku1.key != ku2.key do
    IO.eprintln "Eq.lawful$ change did not invalidate clever_eq_laws cache key!"
    return 1

  -- 4) isExternAxiom must reject non-Model.extern prefix and undeclared externs
  let emptyProg : Clever.Core.Program := {}
  if isExternAxiom emptyProg "Model.L.extern.fake.ensures_0" then
    IO.eprintln "isExternAxiom accepted Model.L.extern.fake.ensures_0!"
    return 1
  if isExternAxiom emptyProg "Model.extern.fake.ensures_0" then
    IO.eprintln "isExternAxiom accepted undeclared Model.extern.fake.ensures_0!"
    return 1

  -- 5) Expr.unreachable trap semantics in CoreSem, FromCore, and LeanModel
  let unreachE : Clever.Core.Expr := .unreachable .u64
  let eqZeroE : Clever.Core.Expr := .binary .bool {} .eq unreachE (.lit .u64 0)
  let unreachLaw : Clever.Core.Law := { name := "unreach_eq_zero", params := [], claim := eqZeroE }
  let unreachProg : Clever.Core.Program := { laws := [unreachLaw] }
  -- CoreSem must return .trap (not .err or .ok)
  match Clever.Kernel.CoreSem.eval 10 unreachProg [] unreachE with
  | .trap => pure ()
  | other => IO.eprintln s!"CoreSem.eval unreachable returned {repr other}, expected .trap"; return 1
  -- FromCore must emit a trapping term (den = none, never some true)
  match Clever.Kernel.FromCore.law unreachProg unreachLaw with
  | .ok kl =>
    let dummyEnv : Clever.Kernel.Env := Lean.RArray.leaf ⟨(0 : BitVec 1)⟩
    match Clever.Kernel.den dummyEnv kl.claim with
    | none => pure ()
    | some b => IO.eprintln s!"FromCore unreachable evaluated to some {b}, expected trap (none)!"; return 1
  | .error e => IO.eprintln s!"FromCore.law failed unexpectedly: {e}"; return 1
  -- LeanModel must emit Except.error Trap.unreachable (not default)
  match Clever.Backend.LeanModel.emitLeanModel unreachProg "Model" with
  | .ok text =>
    unless (text.splitOn "Except.error Trap.unreachable").length > 1 do
      IO.eprintln s!"LeanModel did not emit Except.error Trap.unreachable for Expr.unreachable!"
      return 1
  | .error e => IO.eprintln s!"LeanModel.emitLeanModel failed: {e}"; return 1

  -- 6) keys of the proof cache: two lists of fields never have one encoding
  for (xs, ys) in [(["ab", "c"], ["a", "bc"]), (["a"], ["a", ""]), (["a", "b"], ["a\x00b"]),
      (["1:a"], ["", "1:a"]), (["a1:b"], ["a", "b"]), (["[1]"], ["", ""]), ([], [""])] do
    if keyOf xs == keyOf ys then
      IO.eprintln s!"keyOf {repr xs} = keyOf {repr ys}"
      return 1
  -- 7) a Lean law's cache key: its closure, not the rest; everything when a proof is opaque
  let dm : Clever.Backend.LeanModel.ModelParts :=
    { header := "/-\n  h\n-/\nimport X\n", prelude := "p", decls := "", tail := "t"
      items := ["/-- d -/\ndef f (x : Nat) : Nat :=\n  g x\n", "def g (x : Nat) : Nat :=\n  x\n",
                "def u (x : Nat) : Nat :=\n  x\n", "instance : Tr Nat where\n  m := g\n",
                "class Tr (This : Type) where\n  m : This → This\n"]
      laws := [{ law1 with stmt := "def L.stmt : Prop := f 0 = 0" }] }
  let keyOfModel (m : Clever.Backend.LeanModel.ModelParts) : String :=
    match DepKey.leanKeys "fp" "4.34.0" "a" m with
    | [some k] => k.fine
    | _ => ""
  let edit (i : Nat) (t : String) : Clever.Backend.LeanModel.ModelParts := { dm with items := dm.items.set i t }
  let k0 := keyOfModel dm
  unless keyOfModel (edit 2 "def u (x : Nat) : Nat :=\n  1\n") == k0 &&
      keyOfModel (edit 3 "instance : Tr Nat where\n  m := f\n") == k0 &&
      keyOfModel (edit 0 "/-- another -/\ndef f (x : Nat) : Nat :=\n  g x\n") == k0 &&
      keyOfModel { dm with header := "/-\n  h2\n-/\nimport X\n" } == k0 do
    IO.eprintln "an edit outside the closure changed a Lean cache key"
    return 1
  for m in [edit 0 "def f (x : Nat) : Nat :=\n  g (g x)\n", edit 1 "def g (x : Nat) : Nat :=\n  0\n",
      { dm with prelude := "q" }, { dm with header := "/-\n  h\n-/\nimport Y\n" },
      { dm with laws := dm.laws.map fun l => { l with proof := ["trivial", "done"] } },
      { dm with laws := dm.laws.map fun l => { l with stmt := "def L.stmt : Prop := f 1 = 0" } }] do
    if keyOfModel m == k0 then
      IO.eprintln "an edit inside the closure did not change a Lean cache key"
      return 1
  -- a class in the closure brings its instances; a name in parts (`open g in x`) is a name
  let tr (t : String) : Clever.Backend.LeanModel.ModelParts := edit 1 ("def g (x : Nat) : Nat :=\n  " ++ t ++ "\n")
  if keyOfModel (tr "Tr.m x") == keyOfModel { tr "Tr.m x" with items := (tr "Tr.m x").items.set 3 "instance : Tr Nat where\n  m := f\n" } then
    IO.eprintln "an instance of a class in the closure is not in it"
    return 1
  for (t, o) in [("run_tac pure ()", true), ("-- by a lemma, as Lean says\nsimp", false), ("exact?", true),
      ("exact foo (x := 5#64)", false), ("simp [#v[1, 2]]", false), ("trivial\n#eval 1", true),
      ("simp \"a\n-- \" <;> run_tac pure ()", true), ("/- a\n-- -/ run_tac pure ()", true),
      ("set_option maxHeartbeats 400000 in\nomega", false), ("set_option debug.skipKernelTC true in simp", true),
      ("trivial\nattribute [simp] foo", true), ("intro x\n@[simp] def y := 1", true)] do
    if DepKey.isOpaque t != o then
      IO.eprintln s!"isOpaque {repr t} = {!o}"
      return 1
  let opq (t : String) : Clever.Backend.LeanModel.ModelParts :=
    { edit 2 t with decls := t, laws := dm.laws.map fun l => { l with proof := ["run_tac pure ()"] } }
  if keyOfModel (opq "def u (x : Nat) : Nat :=\n  x\n") == keyOfModel (opq "def u (x : Nat) : Nat :=\n  1\n") then
    IO.eprintln "an opaque proof text does not key the whole model"
    return 1

  IO.println "ok   [key_extern_unreachable]: JSON parse, header/Eq.lawful keys, isExternAxiom, and Expr.unreachable traps verified"
  return 0
EOF
lake env lean --run "$OUT/test_key.lean" || bad=1

exit $bad
