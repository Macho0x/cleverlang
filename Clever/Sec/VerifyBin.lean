import Clever.Driver
import Clever.Pkg.Load

/-!
# Clever.Sec.VerifyBin — `clever secrets F --verify-bin`: the machine code of secret code

`clever secrets` says what the secrecy checker did on the reference semantics (SPEC-v1 §9.4).
`--verify-bin` looks at what the C compiler made of it, on this machine (SPEC-v1 §9.7):

1. the checker's report names every function with a secret parameter or result, and Lower's
   `Module.secretFns` every function that handles secret data (inferred bindings included);
2. the program is compiled as `clever c` compiles it (erasure on, `--dit` if asked) and the C
   is compiled by `$CC` (default `clang`) at each level of `--opt` (default `O3`) to AArch64
   assembly (`-S`: the instructions of the object file, with clang's `InlineAsm` markers);
3. every secret function still present (others were inlined into their callers, whose code is
   checked instead) is read instruction by instruction:
   * **division**: `udiv` / `sdiv` take operand-dependent time on most cores: any is a FAIL;
   * **conditional branches** (`b.<cond>`, `cbz`, `cbnz`, `tbz`, `tbnz`): a branch back to an
     earlier label is a loop back edge; the checker only accepts loops whose bounds are
     public, so it is listed as one. A forward conditional branch in a function whose every
     parameter is secret has nothing public to test (the checker allows `if` only on public
     values): a FAIL. In a function with public parameters it is listed, not judged — this
     tool cannot tell which register a branch tests. Two kinds of forward branch test public
     values by construction and are counted apart: the stack protector's (to a block that
     calls `__stack_chk_fail`) and a dispatcher's of the run-time group (SPEC-v1 §8.6: to a
     block whose first call is `clv_hw_aes_probe` or one of the dispatcher's two copies,
     which are themselves checked as functions of their own);
   * **barriers**: the `ctBool` value barriers clang still has (`InlineAsm Start`); a function
     for which the checker inserted barriers but whose code has none is a FAIL;
   * **erasure**: the wrapper of every entry of a secret computation must call
     `clv_stack_scrub`, and `clv_stack_scrub` must call `memset_s` / `explicit_bzero`;
   * **DIT** (with `--dit`): the wrapper must contain `msr dit, #1`.
4. the verdict is printed per function and level (`--json`: one object), and the exit code is
   1 on any FAIL.

It is a check of the code this compiler produced for this program, not a proof about the
compiler; on other architectures it says so and checks nothing.

`--control strip-barriers` deletes the `ctBool` value barriers from the C before compiling it:
the build the barriers exist to prevent. It is for testing this tool (tests/sec/run.sh expects
a FAIL from it on `tests/cases/sec_agg.clvr`, where clang then branches on the secret bit),
never for a real build.
-/

namespace Clever.Sec.VerifyBin

open Clever

/-- One function of the assembly: its instruction lines (mnemonic and operands) and the
local labels in order, each with the index of the instruction after it. -/
structure AsmFn where
  insts : Array String := #[]
  labels : List (String × Nat) := []
  deriving Inhabited

/-- The functions an ELF listing declares (`.type NAME, @function`); none for Mach-O. -/
def elfFunctions (asm : String) : Std.HashSet String := Id.run do
  let mut out : Std.HashSet String := {}
  for raw in asm.splitOn "\n" do
    let l := (raw.replace "\t" " ").trimAscii.toString
    if l.startsWith ".type " then
      if let [n, t] := (l.drop 6).toString.splitOn "," then
        if ["@function", "%function"].contains t.trimAscii.toString then
          out := out.insert (n.trimAscii.toString.replace "\"" "")
  return out

/-- Split `clang -S` output (Mach-O or ELF, AArch64) into functions. ELF says which labels
are functions, whatever letter they start with; on Mach-O every C symbol has a `_`, and the
labels without one are local. -/
def parseAsm (asm : String) : Std.HashMap String AsmFn := Id.run do
  let elf := elfFunctions asm
  let isFunction (n : String) : Bool := if elf.isEmpty then n.startsWith "_" else elf.contains n
  let mut out : Std.HashMap String AsmFn := {}
  let mut cur : Option (String × AsmFn) := none
  for raw in asm.splitOn "\n" do
    -- a comment (`;` on Mach-O, `//` on ELF) ends the line, except clang's InlineAsm marker
    let marker := (raw.splitOn "InlineAsm Start").length > 1
    let endMarker := (raw.splitOn "InlineAsm End").length > 1
    let code := ((raw.splitOn ";").headD raw).splitOn "//" |>.headD raw
    let line := if marker then "; InlineAsm Start" else if endMarker then "; InlineAsm End"
      else code.trimAscii.toString
    if line.isEmpty then continue
    let label := (line.dropEnd 1).toString.replace "\"" ""
    if !raw.startsWith " " && !raw.startsWith "\t" && line.endsWith ":" && isFunction label then
      if let some (n, f) := cur then out := out.insert n f
      cur := some ((if elf.isEmpty then (label.drop 1).toString else label), {})
      continue
    let some (n, f) := cur | continue
    if line.startsWith ".cfi_endproc" then
      out := out.insert n f
      cur := none
      continue
    if line.endsWith ":" then
      cur := some (n, { f with labels := f.labels ++ [((line.dropEnd 1).toString, f.insts.size)] })
      continue
    if line.startsWith ";" || line.startsWith "//" then
      if (line.splitOn "InlineAsm Start").length > 1 then
        cur := some (n, { f with insts := f.insts.push "#barrier" })
      -- a value barrier is an empty asm statement: a block with instructions (the stack
      -- pointer read of the run-time erasure, `CLV_SCRUB_SP`) is not one
      else if (line.splitOn "InlineAsm End").length > 1 then
        match (f.insts.toList.reverse.findIdx? (· == "#barrier")) with
        | some k => if k > 0 then
            cur := some (n, { f with insts := f.insts.set! (f.insts.size - 1 - k) "#asm" })
        | none => pure ()
      continue
    if line.startsWith "." then continue
    cur := some (n, { f with insts := f.insts.push line })
  if let some (n, f) := cur then out := out.insert n f
  return out

-- a global that starts with `l` is a function on ELF; `.LBB` and `l_` labels never are
#guard
  let elf := parseAsm "\t.type\tladder,@function\nladder:\n\tudiv x0, x0, x1\n.LBB0_1:\n\tret\n\t.type\t_x,@function\n_x:\n\tret\n"
  (elf.get? "ladder").any (fun f => f.insts.size == 2 && f.labels.length == 1) && elf.contains "_x"
#guard
  let macho := parseAsm "_lead:\n\tnop\nLBB0_1:\n\tret\nl_tab:\n\t.byte 1\n"
  (macho.get? "lead").any (·.insts.size == 2) && macho.size == 1

def mnemonic (i : String) : String := ((i.splitOn " ").headD "" |>.splitOn "\t").headD ""

/-- The last operand of an instruction (a branch's target label). -/
def lastOperand (i : String) : String :=
  let ws := (i.replace "\t" " ").splitOn " " |>.filter (· != "")
  (ws.getLastD "").replace "," ""

def isCondBranch (m : String) : Bool :=
  m.startsWith "b." || m == "cbz" || m == "cbnz" || m == "tbz" || m == "tbnz"

/-- What the code of one function has. -/
structure Counts where
  insts : Nat := 0
  backEdges : Nat := 0
  forward : List String := []
  /-- Forward branches to a block that calls `__stack_chk_fail`: the stack protector's
  comparison of the canary (public), not the program's. -/
  stackChk : Nat := 0
  /-- Forward branches of a dispatcher (SPEC-v1 §8.6) to a block whose first call is the CPU
  probe or one of the dispatcher's two copies: the choice tests the CPU, not the data. -/
  cpu : Nat := 0
  divs : List String := []
  barriers : Nat := 0
  selects : Nat := 0
  calls : List String := []
  ditSet : Bool := false
  deriving Inhabited

def strip_ (s : String) : String := if s.startsWith "_" then (s.drop 1).toString else s

/-- The target of the first call or jump at or after instruction `k` (none if a conditional
branch or a return comes first). -/
def firstCall (f : AsmFn) (k : Nat) : Option String := Id.run do
  for j in [k:f.insts.size] do
    let i := f.insts[j]!
    let m := mnemonic i
    if m == "bl" || m == "b" then return some (strip_ (lastOperand i))
    if isCondBranch m || m == "ret" || m == "br" || m == "blr" then return none
  return none

/-- `cpuTargets`: for a dispatcher, the probe and its copies (`Backend.C.HwPlan`). -/
def count (f : AsmFn) (cpuTargets : List String := []) : Counts := Id.run do
  let mut c : Counts := {}
  for (i, k) in f.insts.toList.zipIdx do
    if i == "#barrier" then c := { c with barriers := c.barriers + 1 }; continue
    let m := mnemonic i
    c := { c with insts := c.insts + 1 }
    if m == "udiv" || m == "sdiv" then c := { c with divs := c.divs ++ [i] }
    if m == "csel" || m == "csinc" || m == "csinv" || m == "csneg" || m == "cset" || m == "csetm" then
      c := { c with selects := c.selects + 1 }
    if m == "bl" || m == "b" then c := { c with calls := c.calls ++ [lastOperand i] }
    let low := i.toLower
    if m == "msr" && (low.splitOn "dit").length > 1 && (low.endsWith "#1" || low.endsWith "#0x1") then
      c := { c with ditSet := true }
    if isCondBranch m then
      let t := lastOperand i
      match f.labels.find? (·.1 == t) with
      | some (_, at_) =>
        if at_ ≤ k then c := { c with backEdges := c.backEdges + 1 }
        else if (f.insts[at_]?.any fun j => mnemonic j == "bl" &&
            (lastOperand j).endsWith "stack_chk_fail") then c := { c with stackChk := c.stackChk + 1 }
        else if (firstCall f at_).any cpuTargets.contains then c := { c with cpu := c.cpu + 1 }
        else c := { c with forward := c.forward ++ [i] }
      | none => c := { c with forward := c.forward ++ [i] }
  return c

/-- The C symbols of the Flow functions the generated C defines: each definition follows
`/* Flow function NAME */`. The comment only finds them. `NAME` there has lost every character
C does not allow, so `T.f` and `T_f` share one: which symbol is whose, `symbolOf` says. -/
def cSymbols (c : String) : Std.HashSet String := Id.run do
  let ls := (c.splitOn "\n").toArray
  let mut out : Std.HashSet String := {}
  for k in [0:ls.size] do
    let l := ls[k]!
    if l.startsWith "/* Flow function " then
      if let some d := ls[k+1]? then
        -- after any `__attribute__((..))` block: `static __attribute__((noinline)) void f(..`
        let d := ((d.splitOn ")) ").getLastD d)
        let pre := (d.splitOn "(").headD ""
        let sym := ((pre.splitOn " ").filter (· != "")).getLastD ""
        let sym := (sym.dropWhile (· == '*')).toString
        out := out.insert sym
  return out

/-- The symbol that holds the code of function `k` of the printed module, as `emitCWith` names
it: an export by its own name, any other by its position; the body of an entry of a secret
computation or of a function with a stack check behind a prefix. -/
def symbolOf (defined : Std.HashSet String) (f : Flow.Func) (k : Nat) : Option String :=
  let cname := f.export_.getD s!"clv_f{k}_{Backend.C.sanitize f.name}"
  [Backend.C.secretBodyName cname, Backend.C.guardName cname, cname].find? defined.contains

/-- One row of the verdict. -/
structure Row where
  fn : String
  level : String
  sym : String
  entry : Bool
  allSecret : Bool
  c : Counts
  wrapper : Option Counts
  wantBarriers : Nat
  fails : List String
  deriving Inhabited

def esc (s : String) : String :=
  "\"" ++ ((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\t" " " ++ "\""

def Row.json (r : Row) : String :=
  let w := match r.wrapper with
    | some w => s!", \"wrapper\": \{\"instructions\": {w.insts}, \"conditional_branches\": {w.backEdges + w.forward.length}, \"calls_stack_scrub\": {w.calls.any (strip_ · == "clv_stack_scrub")}, \"sets_dit\": {w.ditSet}}"
    | none => ""
  s!"\{\"function\": {esc r.fn}, \"opt\": {esc r.level}, \"symbol\": {esc r.sym}, \"entry\": {r.entry}, " ++
  s!"\"all_parameters_secret\": {r.allSecret}, \"instructions\": {r.c.insts}, " ++
  s!"\"conditional_branches\": {r.c.backEdges + r.c.forward.length + r.c.stackChk + r.c.cpu}, \"loop_back_edges\": {r.c.backEdges}, \"stack_protector_checks\": {r.c.stackChk}, \"cpu_dispatch\": {r.c.cpu}, " ++
  s!"\"forward_branches\": [{", ".intercalate (r.c.forward.map esc)}], \"divisions\": [{", ".intercalate (r.c.divs.map esc)}], " ++
  s!"\"barriers\": {r.c.barriers}, \"checker_barriers\": {r.wantBarriers}, \"selects\": {r.c.selects}{w}, " ++
  s!"\"verdict\": {esc (if r.fails.isEmpty then "PASS" else "FAIL")}, \"failures\": [{", ".intercalate (r.fails.map esc)}]}"

/-- The entry files of `path`: the file itself, or for a package directory or its
`clever.toml`, each `[[bin]]` entry (else `main.clvr`). -/
def entries (path : String) : IO (List String) := do
  let p : System.FilePath := path
  let dir? : Option System.FilePath :=
    if path.endsWith "clever.toml" then p.parent else none
  let dir? ← if dir?.isSome then pure dir? else do
    if ← p.isDir then pure (some p) else pure none
  match dir? with
  | none => pure [path]
  | some d =>
    let m ← Pkg.readManifest d
    if m.bins.isEmpty then
      pure [(if ← Pkg.srcMode d then d / "src" / "main.clvr" else d / "main.clvr").toString]
    else pure (m.bins.map fun t => (d / t.entry).toString)

def run (cmd : String) (args : Array String) : IO (UInt32 × String × String) := do
  let o ← IO.Process.output { cmd, args }
  pure (o.exitCode, o.stdout, o.stderr)

/-- `clever secrets FILE --verify-bin [--opt O1,O2,O3,Os] [--dit] [--json]` for one file;
`(json rows, failures)`. -/
def verifyFile (file : String) (levels : List String) (dit json : Bool) (outDir : String)
    (strip : Bool := false) :
    IO (List Row × List String × Nat) := do
  let src ← Driver.loadSource file
  let res : Except String (Core.Program × List Core.Secrecy.FuncReport × Flow.Module × String) := do
    let ast ← Driver.parse src
    let core0 ← Core.Elab.elabProgram ast
    let reps := (← Core.Secrecy.checkWithReport core0).2
    let core ← Driver.frontend src
    let m ← Driver.toFlow core .c true [] {}
    let c ← Backend.C.emitCWith .native m false { dit }
    pure (core0, reps, m, c)
  let (core0, reps, m, c) ← match res with
    | .ok r => pure r
    | .error e => throw (IO.userError (Driver.formatError file e))
  let c := if strip then c.replace "__asm__ volatile(\"\" : \"+r\"(c)); " "" else c
  let stem := outDir ++ "/" ++ ((System.FilePath.mk file).fileStem.getD "prog")
  IO.FS.createDirAll outDir
  IO.FS.writeFile (stem ++ ".c") c
  let defined := cSymbols c
  -- the module as the C printer has it: with the copies of the run-time group (§8.6)
  let (m, plan) := Backend.C.hwDispatch (Backend.C.dropUnreachable m)
  let syms : Std.HashMap String String := m.funcs.zipIdx.foldl (fun h (f, k) =>
    match symbolOf defined f k with | some s => h.insert f.name s | none => h) {}
  -- a copy is judged as the function it copies
  let source (n : String) : String :=
    match plan.dispatchers.find? (fun (_, r, h) => r == n || h == n) with
    | some (d, _, _) => d
    | none => if plan.copies.contains n then (n.dropEnd "$hw".length).toString else n
  let cpuTargets (n : String) : List String :=
    match plan.dispatchers.find? (·.1 == n) with
    | some (_, r, h) => "clv_hw_aes_probe" :: ([r, h].filterMap syms.get?)
    | none => []
  let secret := (m.secretFns ++ (reps.filter fun r => !r.secretParams.isEmpty || r.secretResult).map (·.name)).eraseDups
  let present := secret.filter syms.contains
  let mut notes : List String := []
  let inlined := secret.filter (!syms.contains ·)
  unless json do
    IO.println s!"verify-bin {file}: {secret.length} functions handle secret data; {present.length} in the C, {inlined.length} inlined into their callers or unreachable from the exports"
  let cc := (← IO.getEnv "CC").getD "clang"
  let mut rows : List Row := []
  let mut fails := 0
  for lv in levels do
    let flag := "-" ++ (if lv.startsWith "-" then (lv.drop 1).toString else lv)
    let (code, asm, err) ← run cc #["-std=c11", flag, "-S", stem ++ ".c", "-o", "-"]
    if code != 0 then throw (IO.userError s!"{cc} {flag} -S {stem}.c failed:\n{err}")
    let fns := parseAsm asm
    -- the erasure itself
    if (syms.toList.any fun (_, s) => s.startsWith "clv_s_") then
      let sc := (fns.get? "clv_stack_scrub").map count
      let ok := sc.any fun k => k.calls.any fun t => ["memset_s", "explicit_bzero"].contains (strip_ t)
      unless ok do
        notes := notes ++ [s!"{flag}: clv_stack_scrub does not call memset_s / explicit_bzero (the erasure did not survive)"]
        fails := fails + 1
    for fn in present do
      let some sym := syms.get? fn | continue
      let entry := sym.startsWith "clv_s_"
      let wsym := if entry then (sym.drop "clv_s_".length).toString else sym
      let some af := fns.get? sym
        | -- a static function inlined everywhere has no code; the body of an entry always has
          if entry then
            notes := notes ++ [s!"{flag}: no code found for {fn} ({sym})"]
            fails := fails + 1
          continue
      let k := count af (cpuTargets fn)
      -- the wrapper of an entry that is not exported may be inlined into its public caller:
      -- then the caller is the function that calls both the body and the erasure
      let w := if !entry then none else match fns.get? wsym with
        | some f => some (count f)
        | none => (fns.toList.find? fun (_, f) =>
            let k := count f
            k.calls.any (strip_ · == sym) && k.calls.any (strip_ · == "clv_stack_scrub")).map (count ·.2)
      let cf := core0.funcs.find? (·.name == source fn)
      let rep := reps.find? (·.name == source fn)
      let nParams := (cf.map (·.params.length)).getD 0
      -- every input secret: every parameter labelled, and none with a public length (a slice)
      let allSecret := nParams > 0 && (rep.map (·.secretParams.length)).getD 0 == nParams &&
        !((cf.map (·.params)).getD []).any (fun q => q.ty.isSlice || q.ty.isHeap)
      let want := (rep.map (·.barriers)).getD 0
      let mut fl : List String := []
      unless k.divs.isEmpty do fl := fl ++ [s!"{k.divs.length} division instruction(s): {"; ".intercalate k.divs}"]
      if allSecret && !k.forward.isEmpty then
        fl := fl ++ [s!"forward conditional branch(es) in a function whose every parameter is secret: {"; ".intercalate k.forward}"]
      if want > 0 && k.barriers == 0 then
        fl := fl ++ [s!"the checker inserted {want} barrier(s); the code has none"]
      if let some wc := w then
        unless wc.calls.any (strip_ · == "clv_stack_scrub") do fl := fl ++ ["the entry wrapper does not call clv_stack_scrub"]
        unless wc.divs.isEmpty do fl := fl ++ ["the entry wrapper divides"]
        if dit && !wc.ditSet then fl := fl ++ ["--dit: the entry wrapper has no `msr dit, #1`"]
      if entry && w.isNone then fl := fl ++ ["no wrapper (or caller with the wrapper inlined) calls clv_stack_scrub after the body"]
      if !fl.isEmpty then fails := fails + 1
      rows := rows ++ [{ fn, level := flag, sym, entry, allSecret, c := k, wrapper := w, wantBarriers := want, fails := fl }]
  return (rows, notes, fails)

def table (rows : List Row) : List String :=
  let pad (s : String) (n : Nat) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')
  let w := (rows.map (·.fn.length)).foldl max 8
  [s!"  {pad "function" w}  opt  insts  branches(back/fwd/ssp/cpu)  div  barriers(code/checker)  csel  erasure  verdict"] ++
  rows.map fun r =>
    let er := match r.wrapper with
      | some wc => if wc.calls.any (strip_ · == "clv_stack_scrub") then (if wc.ditSet then "scrub+dit" else "scrub") else "MISSING"
      | none => if r.entry then "MISSING" else "-"
    s!"  {pad r.fn w}  {pad r.level 3}  {pad (toString r.c.insts) 5}  {pad s!"{r.c.backEdges + r.c.forward.length + r.c.stackChk + r.c.cpu} ({r.c.backEdges}/{r.c.forward.length}/{r.c.stackChk}/{r.c.cpu})" 26}  {pad (toString r.c.divs.length) 3}  {pad s!"{r.c.barriers}/{r.wantBarriers}" 22}  {pad (toString r.c.selects) 4}  {pad er 7}  {if r.fails.isEmpty then "PASS" else "FAIL"}" ++
    String.join (r.fails.map fun f => s!"\n      FAIL: {f}")

/-- `clever secrets PATH --verify-bin ...`. -/
def cmd (path : String) (levels : List String) (dit json : Bool) (strip : Bool := false) : IO UInt32 := do
  let arch ← (do let (_, o, _) ← run "uname" #["-m"]; pure o.trimAscii.toString)
  unless arch == "arm64" || arch == "aarch64" do
    IO.println s!"verify-bin: the instruction checks read AArch64 code; this machine is {arch}: nothing checked"
    return 2
  let files ← entries path
  let mut all : List (String × List Row × List String) := []
  let mut fails := 0
  for f in files do
    let (rows, notes, n) ← try verifyFile f levels dit json "out/verify-bin" strip
      catch e => IO.eprintln s!"{e}"; return 1
    all := all ++ [(f, rows, notes)]
    fails := fails + n
  if json then
    let fs := all.map fun (f, rows, notes) =>
      s!"\{\"file\": {esc f}, \"notes\": [{", ".intercalate (notes.map esc)}], \"functions\": [{", ".intercalate (rows.map Row.json)}]}"
    IO.println s!"\{\"verify_bin\": \{\"opt\": [{", ".intercalate (levels.map esc)}], \"dit\": {dit}, \"files\": [{", ".intercalate fs}], \"verdict\": {esc (if fails == 0 then "PASS" else "FAIL")}}}"
  else
    for (_, rows, notes) in all do
      if rows.isEmpty then
        IO.println "  nothing to check: no function that handles secret data is in this build's code (inlined everywhere, or unreachable from the exports)"
      else
        for l in table rows do IO.println l
      for n in notes do IO.println s!"  FAIL: {n}"
    IO.println s!"verdict: {if fails == 0 then "PASS" else s!"FAIL ({fails})"} — AArch64 code from {(← IO.getEnv "CC").getD "clang"} at {", ".intercalate levels}; back = loop back edges (the checker's public loop bounds), fwd = other forward branches (a FAIL where every parameter is secret, listed otherwise), ssp = the stack protector's canary check, cpu = a dispatcher's choice of copy by the CPU probe (SPEC-v1 §8.6)"
  return (if fails == 0 then 0 else 1)

end Clever.Sec.VerifyBin
