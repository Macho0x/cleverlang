import Lean
import Lean.Replay
/-!
# tools/proof_audit.lean — the verdict of `clever prove` (SPEC-v1 §11.4)

    lean --run tools/proof_audit.lean REAL_DIR SKELETON_DIR LAW...

`REAL_DIR/Model.olean` is the compiled model with the user's proof text;
`SKELETON_DIR/Model.olean` is the same model with every proof replaced by `sorry`, i.e.
exactly the declarations the compiler emits. `LAW` are the Lean names of the theorems.

This script imports only `Lean`, never the model, so no syntax or attribute from proof
text can reach it. It loads both environments and replays every constant of the real model
through Lean's kernel, on top of the model's imports alone: an `.olean` is only data, and
proof text can put a declaration in it that the kernel never checked (`debug.skipKernelTC`,
set by syntax or by a metaprogram). The laws are then read from the replayed environment. It
prints, per law,

    LAW <name> ok <axiom> <axiom> ...     the theorem exists, its type is the constant
                                          `<name>.stmt`, and these are its axioms
    LAW <name> bad <reason>               anything else; every law, when the replay fails

and `EXTRA <constant>` for every constant of the real model that is neither in the
skeleton nor an auxiliary of a law (a name that extends a law's name, e.g. `L.proof_1`,
or a private `_private.Model...` helper of one). Proof text must not add declarations:
the caller fails the run on any `EXTRA` line.
-/
open Lean

def loadModel (dir : String) : IO Environment := do
  initSearchPath (← findSysroot) [dir]
  importModules #[{ module := `Model }] {} (trustLevel := 0)

/-- Constants declared by module `Model` itself. -/
def modelConsts (env : Environment) : Array Name :=
  match env.getModuleIdx? `Model with
  | none => #[]
  | some idx => env.header.moduleData[idx.toNat]!.constNames

/-- The environment of `Model`'s imports with every constant of `Model` added again by the
kernel, which type-checks each one; throws when it refuses one. `Kernel.Environment.replay`
leaves out unsafe and partial constants, so a theorem that uses one is refused as well. The
imports must be the skeleton's and are looked up in the toolchain, not beside the model. -/
def replayModel (env skelEnv : Environment) : IO Kernel.Environment := do
  let some idx := env.getModuleIdx? `Model | throw <| IO.userError "no module Model"
  let some skelIdx := skelEnv.getModuleIdx? `Model | throw <| IO.userError "no skeleton Model"
  let data := env.header.moduleData[idx.toNat]!
  let imports := skelEnv.header.moduleData[skelIdx.toNat]!.imports
  unless data.imports.map (·.module) == imports.map (·.module) do
    throw <| IO.userError "the model's imports are not the skeleton's"
  unless data.constNames == data.constants.map (·.name) do
    throw <| IO.userError "the model's constant names do not match its constants"
  let mut consts : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if consts.contains c.name then
      throw <| IO.userError s!"the model declares {c.name} twice"
    consts := consts.insert c.name c
  initSearchPath (← findSysroot)
  let base ← importModules imports {} (trustLevel := 0)
  base.toKernelEnv.replay consts

/-- Does `c` contain a string component equal to `s`? -/
def hasComponent (c : Name) (s : String) : Bool :=
  match c with
  | .anonymous => false
  | .str p seg => seg == s || hasComponent p s
  | .num p _ => hasComponent p s

/-- Is `c` an auxiliary of law `l`: `l.something`, or the private form of such a name?
Never exempts `Model.kernel.*` (even if a law is named `kernel`), `Model.extern.*`, or any
name containing an `extern` component. -/
def auxOf (laws : List Name) (c : Name) : Bool :=
  let c := (privateToUserName? c).getD c
  if (`Model.kernel).isPrefixOf c || (`Model.extern).isPrefixOf c || hasComponent c "extern" then
    false
  else
    laws.any fun l => l != c && l.isPrefixOf c && !(l ++ `stmt).isPrefixOf c

unsafe def main (args : List String) : IO UInt32 := do
  let real :: skel :: lawArgs := args
    | IO.eprintln "usage: proof_audit REAL_DIR SKELETON_DIR LAW..."; return 2
  let laws := lawArgs.map String.toName
  let env ← loadModel real
  let skelEnv ← loadModel skel
  let known : Std.HashSet Name := (modelConsts skelEnv).foldl (·.insert ·) {}
  for c in modelConsts env do
    unless known.contains c do
      let forbiddenKind := match env.find? c with
        | some (.axiomInfo _) | some (.opaqueInfo _) => true
        | _ => false
      if forbiddenKind || !auxOf laws c then
        IO.println s!"EXTRA {c}"
  -- nothing below reads `env`: only what the kernel has just checked counts
  let kenv ← match ← (replayModel env skelEnv).toBaseIO with
    | .ok env => pure env
    | .error e =>
      let why := " ".intercalate (((toString e).splitOn "\n").map (·.trimAscii.toString))
      for arg in lawArgs do
        IO.println s!"LAW {arg} bad Lean's kernel rejects the compiled model: {why}"
      return 0
  -- the name is printed as it was given: `toString` would not quote a keyword (`Model.«end»`)
  for (l, arg) in laws.zip lawArgs do
    match kenv.find? l with
    | some (.thmInfo info) =>
      if info.type != mkConst (l ++ `stmt) then
        IO.println s!"LAW {arg} bad its type is not the constant {arg}.stmt"
      else
        let (axs, _) ← (collectAxioms l : CoreM (Array Name)).toIO
          { fileName := "<audit>", fileMap := default } { env := .ofKernelEnv kenv }
        let axs := axs.toList.map toString
        IO.println s!"LAW {arg} ok {" ".intercalate axs}"
    | some _ => IO.println s!"LAW {arg} bad it is not a theorem"
    | none => IO.println s!"LAW {arg} bad it is not declared"
  return 0
