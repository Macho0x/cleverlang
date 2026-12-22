import Std.Sync.Mutex
import Clever.Toolchain
import Clever.Kernel.Kernel
import Clever.Kernel.FromCore

/-!
# Clever.Proof.Tactic.BV — the untrusted half of `bv` (SPEC-v3 §9.3 K2, K3)

The fast, unproven side of a `bv` proof: bit-blast `goal claim` (the same function the
kernel runs), write the CNF in DIMACS, run CaDiCaL (the solver Lean ships for `bv_decide`)
asking for a textual LRAT refutation, and hand the certificate to the kernel
(`Kernel.checkLaw`), which bit-blasts again and checks every step with Lean's verified LRAT
checker. Nothing here is trusted: a wrong CNF, a solver bug or a corrupt certificate makes the
kernel refuse, never accept.
-/

namespace Clever.Proof.Tactic

open Clever.Kernel Std.Tactic.BVDecide Std.Sat

/-- The solver `cadical` found, once per process (finding it runs `lean`). -/
initialize cadicalMemo : IO.Ref (Option String) ← IO.mkRef none

/-- The solver: `CLEVER_CADICAL`, else the toolchain's `bin/cadical`, else the `cadical` beside the Lean toolchain, else `cadical`
on the `PATH`. -/
def cadical : IO String := do
  if let some p ← IO.getEnv "CLEVER_CADICAL" then return p
  if let some p ← cadicalMemo.get then return p
  let find : IO String := do
    -- an installed toolchain ships it in bin/
    if let some r ← Toolchain.root then
      let p := r / "bin" / "cadical"
      if (← Toolchain.installed r) && (← p.pathExists) then return p.toString
    try
      let lean ← Toolchain.leanExe
      let pre := (← IO.Process.output { cmd := lean, args := #["--print-prefix"] }).stdout.trimAscii.toString
      let p : System.FilePath := pre ++ "/bin/cadical"
      if !pre.isEmpty && (← p.pathExists) then return p.toString
    catch _ => pure ()
    return "cadical"
  let p ← find
  cadicalMemo.set (some p)
  return p

/-! ## A size bound before bit-blasting

The kernel's translation (`Kernel/BV.lean`) is linear in the term and shares equal subterms,
but a circuit can still be too large for the host: a 128-bit division alone is hundreds of
thousands of gates. So the tactic first translates the claim, adds up the gates of the
distinct expressions, and refuses the law past a bound. Refusing is always sound: the law is
reported not proven, nothing is assumed. -/

/-- The most gates a `bv` proof may bit-blast (`gates`). Measured 2026-11-26: the bit-blaster and
the CNF take about 370 bytes per gate of this estimate (a 128-bit division: 327,680 gates,
120 MB), so this bound allows about 3.5 GB. The largest `bv` goals of the repository are below
2 million. -/
def bvMaxGates : Nat := 10000000

/-- The largest term (as a tree) the translation walks; `fromCore` refuses far smaller ones
(`FromCore.maxSize`), the claims of the data kernel come here unbounded. -/
def bvMaxNodes : Nat := 4000000

/-- An upper estimate of the and-gates the bit-blaster makes for one expression. -/
def gates {w : Nat} : BVExpr w → Nat
  | .bin _ .mul _ => 14 * w * w
  | .bin _ .udiv _ | .bin _ .umod _ => 20 * w * w
  | .bin _ .add _ => 14 * w
  | .bin .. => 3 * w
  | .shiftLeft .. | .shiftRight .. | .arithShiftRight .. => 3 * w * (w.log2 + 1)
  | .un .clz _ | .un .cpop _ => 14 * w * w
  | _ => 1

/-- A claim translated once, for the size bound and the solver's formula alike. -/
structure Translated where
  gates : Nat
  formula : BVLogicalExpr

/-- The translation of `claim` (`formula` is `goal claim`, `translate_formula`), or `none` when the
term itself has more than `bvMaxNodes` nodes. -/
def translate? (claim : Tm .bool) : Option Translated :=
  if Tm.sizeUpTo bvMaxNodes claim > bvMaxNodes then none
  else
    let r := Blast.claimBit claim {}
    some { gates := r.2.fold (fun n k => n + gates k.expr) 0
           formula := .literal (.bin r.1.1 .eq (.const 0#1)) }

theorem translate_formula {claim : Tm .bool} {t : Translated} (h : translate? claim = some t) :
    t.formula = goal claim := by
  unfold translate? at h
  split at h
  · cases h
  · cases h; rfl

/-- The gates of `goal claim`, or `none` when the term itself has more than `bvMaxNodes` nodes. -/
def goalGates? (claim : Tm .bool) : Option Nat := (translate? claim).map (·.gates)

/-- The translation of a claim, or the refusal of one too large for `bv`. -/
def translate (claim : Tm .bool) : Except String Translated :=
  match translate? claim with
  | none => .error s!"too large for `bv`: a term of more than {bvMaxNodes} nodes; split the law into lemmas over smaller functions"
  | some t =>
    if t.gates ≤ bvMaxGates then .ok t
    else .error s!"too large for `bv`: a circuit of about {t.gates} gates (at most {bvMaxGates}); split the law into lemmas over smaller functions"

/-- The refusal of a claim too large for `bv`, or `none`. -/
def tooLarge? (claim : Tm .bool) : Option String :=
  match translate claim with
  | .ok _ => none
  | .error m => some m

/-! Laws are decided on several threads (`Proof.kernelEntries`). Their circuits are not all in
memory together: the gates in flight stay below what one large law takes alone. -/

/-- The gates that may be in flight at once; a larger circuit waits to be the only one. -/
def bvGatesAtOnce : Nat := 2000000

initialize gatesInFlight : Std.Mutex Nat ← Std.Mutex.new 0
initialize gatesFreed : Std.Condvar ← Std.Condvar.new

/-- Run `act`, which bit-blasts about `n` gates, when they fit beside those in flight. It must not
be nested. -/
def withGates {α : Type} (n : Nat) (act : IO α) : IO α := do
  gatesInFlight.atomicallyOnce gatesFreed
    (do let used ← get; return used == 0 || used + n ≤ bvGatesAtOnce)
    (modify (· + n))
  try act finally
    gatesInFlight.atomically (modify (· - n))
    gatesFreed.notifyAll

/-- The walk of `claimHash`: nodes visited so far, at most `bvMaxNodes` (a larger term is
refused by `tooLarge?` anyway). -/
abbrev HashM := StateT Nat (Except Unit)

private def hashVisit : HashM Unit := do
  let n ← get
  if n ≥ bvMaxNodes then throw ()
  set (n + 1)

/-- A name for a claim, for its certificate in the proof cache: two 64-bit structural hashes, or
`none` past `bvMaxNodes` nodes of the term (unshared). Not a key anything rests on: the kernel checks a certificate
against the claim itself, so one found under a colliding name is refused. -/
def claimHash (claim : Tm .bool) : Option String :=
  match (go claim).run 0 with
  | .ok ((a, b), _) => some ("bv" ++ hex a ++ hex b)
  | .error _ => none
where
  mix (tag : UInt64) (xs : List (UInt64 × UInt64)) : UInt64 × UInt64 :=
    xs.foldl (fun (a, b) (x, y) => (mixHash a x, mixHash (b * 0x9e3779b97f4a7c15 + 1) (y ^^^ (b >>> 29))))
      (mixHash 11 tag, mixHash 0x5851f42d4c957f2d (tag * 0x2545f4914f6cdd1d + 7))
  num (n : Nat) : UInt64 × UInt64 := (hash n, hash (n * 2862933555777941757 + 5))
  go : {t : Kernel.Ty} → Tm t → HashM (UInt64 × UInt64)
    | _, .var i w => do hashVisit; pure (mix 1 [num i, num w])
    | _, .lit w n => do hashVisit; pure (mix 2 [num w, num n])
    | _, .blit b => do hashVisit; pure (mix 3 [num (if b then 1 else 0)])
    | _, .bin (w := w) op a b => do
      hashVisit; pure (mix 4 [num w, (hash op, hash op * 0x9e3779b97f4a7c15 + 3), ← go a, ← go b])
    | _, .not (w := w) a => do hashVisit; pure (mix 5 [num w, ← go a])
    | _, .cast (w := w) v a => do hashVisit; pure (mix 6 [num w, num v, ← go a])
    | _, .extract (w := w) lo len a => do hashVisit; pure (mix 7 [num w, num lo, num len, ← go a])
    | _, .cmp (w := w) op a b => do
      hashVisit; pure (mix 8 [num w, (hash op, hash op * 0x9e3779b97f4a7c15 + 3), ← go a, ← go b])
    | _, .bnot a => do hashVisit; pure (mix 9 [← go a])
    | _, .band a b => do hashVisit; pure (mix 10 [← go a, ← go b])
    | _, .bor a b => do hashVisit; pure (mix 11 [← go a, ← go b])
    | _, .beq a b => do hashVisit; pure (mix 12 [← go a, ← go b])
    | _, .ite c a b => do hashVisit; pure (mix 13 [← go c, ← go a, ← go b])
    | _, .assert c a => do hashVisit; pure (mix 14 [← go c, ← go a])
    | _, .seq a b => do hashVisit; pure (mix 15 [← go a, ← go b])
  hex (x : UInt64) : String :=
    let ds := Nat.toDigits 16 x.toNat
    String.ofList (List.replicate (16 - ds.length) '0' ++ ds)

/-- The CNF of a translated claim, in DIMACS. -/
def dimacsOfFormula (f : BVLogicalExpr) : String :=
  CNF.dimacs (AIG.toCNF f.bitblast.relabelNat)

/-- The CNF the kernel will rebuild, in DIMACS. -/
def dimacsOf (claim : Tm .bool) : String := dimacsOfFormula (goal claim)

/-- Outcome of the solver. -/
inductive SolverResult where
  | cert (lrat : String)
  /-- The negated claim is satisfiable: the law is false (for some inputs). -/
  | sat
  | timeout
  | error (msg : String)

/-- Wait for `child` at most `timeout` seconds (then it is killed): its exit code. Most answers come
in a few milliseconds, so it is asked often at first. -/
def waitFor {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (timeout : Nat) :
    IO (Option UInt32) := do
  let start ← IO.monoMsNow
  let mut nap : UInt32 := 1
  repeat
    if let some c ← child.tryWait then return some c
    if (← IO.monoMsNow) - start > timeout * 1000 then
      child.kill
      let _ ← child.wait
      return none
    IO.sleep nap
    nap := min 5 (nap + 1)
  return none

/-- Run the solver on a translated claim with a time limit (seconds). Passes `-t <timeout>` directly to cadical
so even if the parent process is killed (`SIGKILL`), the solver self-terminates cleanly and
cannot run indefinitely writing LRAT files to disk. -/
def solveFormula (f : BVLogicalExpr) (timeout : Nat) : IO SolverResult := do
  let dir ← IO.FS.createTempDir
  let cnf := dir / "goal.cnf"
  let lrat := dir / "goal.lrat"
  IO.FS.writeFile cnf (dimacsOfFormula f)
  let child ← IO.Process.spawn {
    cmd := ← cadical,
    args := #[cnf.toString, lrat.toString, "--lrat", "--binary=false", "--quiet", "--shrink=0",
      "--unsat", "-t", toString (max 1 timeout)],
    stdin := .null, stdout := .piped, stderr := .piped }
  try
    let some code ← waitFor child timeout | return .timeout
    let out ← child.stdout.readToEnd
    if out.startsWith "s UNSATISFIABLE" then return SolverResult.cert (← IO.FS.readFile lrat)
    else if out.startsWith "s SATISFIABLE" then return .sat
    else return .error s!"the SAT solver failed (exit {code}): {(← child.stderr.readToEnd).take 300}"
  finally
    try child.kill catch _ => pure ()
    try let _ ← child.wait catch _ => pure ()
    try IO.FS.removeDirAll dir catch _ => pure ()

/-- `solveFormula` of a claim. -/
def solve (claim : Tm .bool) (timeout : Nat) : IO SolverResult := solveFormula (goal claim) timeout

/-- Turn Lean's panic messages off or on (`lean_set_panic_messages`, lean.h). -/
@[extern c inline "(lean_set_panic_messages(#1), lean_io_result_mk_ok(lean_box(0)))"]
opaque setPanicMessages (on : Bool) : IO Unit

/-- How many checks want panic messages off now. The switch is the process's, not a thread's: they
come on again when the last of them is done. -/
initialize quietChecks : Std.Mutex Nat ← Std.Mutex.new 0

/-- Run `act` with Lean's panic messages off. -/
def quietly {α : Type} (act : IO α) : IO α := do
  quietChecks.atomically do
    if (← get) == 0 then setPanicMessages false
    modify (· + 1)
  try act finally
    quietChecks.atomically do
      modify (· - 1)
      if (← get) == 0 then setPanicMessages true

/-- `checkLaw` with Lean's panic messages off (`recheck`), and the verdict forced. -/
def checkQuietly (lemmas : List (Tm .bool)) (claim : Tm .bool) (p : Clever.Kernel.Proof) :
    IO (Except String Unit) := quietly do
  match checkLaw lemmas claim p with
  | .ok () => return .ok ()
  | .error m => return .error m

/-- Have the kernel check a certificate; returns the verdict and the kernel time (ms).

A certificate written for another formula (a cache entry of another law, a corrupt file)
names clauses the formula does not have. Lean's LRAT checker reads them with `get!`, whose
out-of-range default its soundness proof covers, so the verdict is still a rejection, but
every such read prints a panic message with a symbolized backtrace: 60,000 of them took 190 s
on a 13-node law. Panic messages are off for the duration of the check. -/
def recheck (claim : Tm .bool) (cert : String) : IO (Except String Unit × Nat) := do
  let t0 ← IO.monoMsNow
  let res ← checkQuietly [] claim (.bv claim cert)
  return (res.mapError ("the kernel rejected the certificate: " ++ ·), (← IO.monoMsNow) - t0)

/-- The part of a textual LRAT refutation that its empty clause needs: the steps reached
backwards through hints, renumbered without gaps (the kernel's checker numbers clauses by
position), and no deletions. Checking a refutation costs about its length, every time it is taken
from the cache, and a solver learns far more clauses than it uses. `none` when the text is not a
plain RUP refutation (a RAT step, anything unexpected): the caller keeps the original, as it does
when the kernel does not accept the shorter one. -/
def trimLrat (text : String) : Option String := Id.run do
  let mut ids : Array Nat := #[]
  let mut lits : Array String := #[]
  let mut hints : Array (Array Nat) := #[]
  let mut done := false
  for line in text.splitOn "\n" do
    if done then break
    match line.splitOn " " with
    | id :: rest@(x :: _) =>
      if x == "d" then continue
      let some id := id.toNat? | return none
      -- `id lit .. 0 hint .. 0`
      let ls := rest.takeWhile (· != "0")
      let hs := ((rest.drop (ls.length + 1)).takeWhile (· != "0"))
      if rest.length != ls.length + hs.length + 2 then return none
      let mut h : Array Nat := #[]
      for x in hs do
        let some n := x.toNat? | return none
        h := h.push n
      ids := ids.push id
      lits := lits.push (" ".intercalate ls)
      hints := hints.push h
      if ls.isEmpty then done := true
    | _ => continue
  if !done then return none
  let first := ids[0]!
  let last := ids.back!
  if last + 1 < first || last > 100000000 then return none
  -- the index of each learned clause
  let mut pos : Array Nat := Array.replicate (last + 1 - first) ids.size
  for h : i in [0:ids.size] do
    let id := ids[i]
    if id < first || id > last then return none
    pos := pos.set! (id - first) i
  let mut need : Array Bool := (Array.replicate ids.size false).set! (ids.size - 1) true
  for k in [0:ids.size] do
    let i := ids.size - 1 - k
    if need[i]! then
      for h in hints[i]! do
        if h ≥ first then
          let j := (pos[h - first]?).getD ids.size
          if j ≥ i then return none
          need := need.set! j true
  let mut new : Array Nat := Array.replicate ids.size 0
  let mut next := first
  let mut out : Array String := #[]
  for i in [0:ids.size] do
    if need[i]! then
      new := new.set! i next
      let hs := hints[i]!.toList.map fun h => toString (if h ≥ first then new[pos[h - first]!]! else h)
      let l := lits[i]!
      out := out.push s!"{next} {if l.isEmpty then "" else l ++ " "}0 {String.join (hs.map (· ++ " "))}0"
      next := next + 1
  return some ("\n".intercalate out.toList ++ "\n")

/-- Prove `claim` by `bv` and have the kernel check it. Returns the status message, the
time spent in the solver and in the kernel (ms), and the certificate the kernel accepted.

With `cached := some c` (a certificate an earlier run wrote) the kernel checks `c` first
and the solver runs only if the kernel rejects it: the cache holds untrusted certificates,
never verdicts, so a stale or corrupt entry costs a solver run and nothing else.

With `check := false` the solver's certificate is returned (trimmed) without asking the kernel:
only for a caller that has the kernel check the proof it goes into, and asks again with
`check := true` when that is refused. `note` is told the size of the circuit. -/
def proveBV (claim : Tm .bool) (timeout : Nat) (cached : Option String := none)
    (check : Bool := true) (note : Nat → IO Unit := fun _ => pure ()) : IO (Except String Unit × Nat × Nat × Option String) := do
  let t ← match translate claim with
    | .ok t => pure t
    | .error m => return (.error m, 0, 0, none)
  note t.gates
  withGates t.gates do
  if let some c := cached then
    let (r, tk) ← recheck claim c
    if r.isOk then return (r, 0, tk, some c)
  let t0 ← IO.monoMsNow
  let r ← solveFormula t.formula timeout
  let t1 ← IO.monoMsNow
  match r with
  | .timeout => return (.error s!"the SAT solver timed out after {timeout} s (the kernel was not asked)", t1 - t0, 0, none)
  | .sat => return (.error "false: the SAT solver found inputs for which the claim is false or traps", t1 - t0, 0, none)
  | .error m => return (.error m, t1 - t0, 0, none)
  | .cert c =>
    let short := trimLrat c
    if !check then return (.ok (), t1 - t0, 0, some (short.getD c))
    if let some s := short then
      let (res, tk) ← recheck claim s
      if res.isOk then return (res, t1 - t0, tk, some s)
    let (res, tk) ← recheck claim c
    return (res, t1 - t0, tk, if res.isOk then some c else none)

end Clever.Proof.Tactic

namespace Clever.Proof.Tactic

open Clever.Kernel Std.Tactic.BVDecide Std.Sat

/-- An assignment of the variables `0 .. n-1` (widths `ws`) to the given values. -/
def envOf (vals : List ((w : Nat) × BitVec w)) : Env :=
  match vals with
  | [] => .leaf ⟨0#0⟩
  | v :: vs =>
    let arr := (v :: vs).toArray.map fun ⟨w, x⟩ => (⟨x⟩ : BVExpr.PackedBitVec)
    Lean.RArray.ofArray arr (by simp [arr])

/-- Search inputs that make `goal claim` true, i.e. the claim false or trapping (SPEC-v3
§7.7, the `bv_decide` half of `clever laws`): CaDiCaL on the same CNF, its witness read back
through the bit-blaster's labelling of input bits, and **checked by evaluating the claim with
`den`** at those inputs. `widths` are the widths of variables `0 ..`. Returns
`.cert` (no such input: the certificate refutes it), `.sat` with the inputs, `.timeout`, or
`.error`. -/
inductive Search where
  | none (cert : String)
  | found (vals : List ((w : Nat) × BitVec w))
  | timeout
  | error (msg : String)

def searchCex (claim : Tm .bool) (widths : List Nat) (timeout : Nat) : IO Search := do
  let t ← match translate claim with
    | .ok t => pure t
    | .error m => return .error m
  let (entry, labels) := t.formula.bitblast.relabelNat'
  let dir ← IO.FS.createTempDir
  let cnf := dir / "goal.cnf"
  IO.FS.writeFile cnf (CNF.dimacs (AIG.toCNF entry))
  -- a failed exec would otherwise write our unflushed output into the child's pipe
  (← IO.getStdout).flush
  let solver ← cadical
  let child ← IO.Process.spawn {
    cmd := solver, args := #[cnf.toString, "--quiet", "-t", toString (max 1 timeout)],
    stdin := .null, stdout := .piped, stderr := .piped }
  let out ← try
    let some code ← waitFor child timeout | return .timeout
    pure (some (code, ← child.stdout.readToEnd))
  finally
    try child.kill catch _ => pure ()
    try let _ ← child.wait catch _ => pure ()
    try IO.FS.removeDirAll dir catch _ => pure ()
  let some (exitCode, out) := out | return .timeout
  if out.startsWith "s UNSATISFIABLE" then
    -- the kernel-checked route gives the certificate
    match ← solveFormula t.formula timeout with
    | .cert c => return .none c
    | .sat => return .error "the solver disagrees with itself"
    | .timeout => return .timeout
    | .error m => return .error m
  unless out.startsWith "s SATISFIABLE" do
    return .error s!"the SAT solver `{solver}` failed (exit {exitCode}; set CLEVER_CADICAL or put Lean's bin on PATH)"
  -- the witness: literals of the `v` lines
  let lits := (out.splitOn "\n").filter (·.startsWith "v ") |>.flatMap fun l =>
    ((l.drop 2).toString.splitOn " ").filterMap String.toInt?
  let pos : Std.HashSet Nat := lits.foldl (fun s l => if l > 0 then s.insert l.toNat else s) {}
  -- CNF variable of each atom: the index of its node, plus one (DIMACS)
  let mut node : Std.HashMap Nat Nat := {}
  for h : j in [0:entry.aig.decls.size] do
    match entry.aig.decls[j] with
    | .atom a => node := node.insert a (j + 1)
    | _ => pure ()
  let vals : List ((w : Nat) × BitVec w) := (widths.zip (List.range widths.length)).map fun (w, i) =>
    let bits := (List.range w).map fun b =>
      if hb : b < w then
        match labels.get? ({ var := i, w := w, idx := ⟨b, hb⟩ } : BVBit) with
        | some lab => match node.get? lab with
          | some v => if pos.contains v then 2 ^ b else 0
          | none => 0
        | none => 0
      else 0
    ⟨w, BitVec.ofNat w (bits.foldl (· + ·) 0)⟩
  if den (envOf vals) claim != some true then return .found vals
  return .error "the solver's witness does not falsify the claim (labelling not understood)"

end Clever.Proof.Tactic
