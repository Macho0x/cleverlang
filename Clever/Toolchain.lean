/-! # The toolchain this compiler belongs to

An installed toolchain is a directory:

    bin/clever  bin/cleverc-core  bin/cleverc
    lib/std/  lib/runtime/  lib/tools/  lib/cleverc.wasm  lib/prelude/
    toolchain.toml

`root` finds it from the running executable (symlinks resolved). `~/.clever/bin/clever` is a
shim (written by `install.sh`) that execs `~/.clever/toolchains/<version>/bin/clever`. In a source checkout the
executable is `.lake/build/bin/clever` and the checkout itself is the root (it has
`lib/std` and `runtime/`). `CLEVER_TOOLCHAIN` names a root explicitly.

The standard library has one version per toolchain (SPEC-v3 §8.1): every package that imports
`std` gets the toolchain's `lib/std`, as every Rust crate gets the `std` of its compiler. -/

namespace Clever.Toolchain

open System

def version : String := "0.4.2"

/-- The running executable, symlinks resolved. -/
def selfPath : IO FilePath := do
  let app ← IO.appPath
  try IO.FS.realPath app catch _ => pure app

/-- The toolchain root: `CLEVER_TOOLCHAIN`, else the directory above `bin/` that has a
`toolchain.toml`, else the source checkout three levels above `.lake/build/bin`. -/
def root : IO (Option FilePath) := do
  if let some r ← IO.getEnv "CLEVER_TOOLCHAIN" then
    if !r.isEmpty then return some r
  let app ← selfPath
  if let some r := app.parent.bind (·.parent) then
    if ← (r / "toolchain.toml").pathExists then return some r
  if let some r := app.parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent) then
    if ← (r / "lib" / "std" / "clever.toml").pathExists then return some r
  return none

/-- Is `root` an installed toolchain (not a source checkout)? -/
def installed (r : FilePath) : IO Bool := (r / "toolchain.toml").pathExists

/-- The standard library of this toolchain: `CLEVER_STD`, else `ROOT/lib/std`. -/
def stdDir : IO (Option FilePath) := do
  if let some s ← IO.getEnv "CLEVER_STD" then
    if !s.isEmpty then return some s
  let some r ← root | return none
  let d := r / "lib" / "std"
  if ← (d / "clever.toml").pathExists then
    return some (← (try IO.FS.realPath d catch _ => pure d))
  return none

/-- A file the toolchain ships under `lib/` (installed) or at `rel` in a checkout. -/
def libFile (installedRel checkoutRel : FilePath) : IO (Option FilePath) := do
  let some r ← root | return none
  let p := if ← installed r then r / "lib" / installedRel else r / checkoutRel
  if ← p.pathExists then return some p else return none

/-- `toolchain.toml`'s `key = "value"`, if installed. -/
def manifestValue (key : String) : IO (Option String) := do
  let some r ← root | return none
  let f := r / "toolchain.toml"
  unless ← f.pathExists do return none
  for l in (← IO.FS.readFile f).splitOn "\n" do
    let l := l.trimAscii.toString
    if l.startsWith (key ++ " ") || l.startsWith (key ++ "=") then
      match l.splitOn "\"" with
      | _ :: v :: _ => return some v
      | _ => pure ()
  return none

/-- `clever --version`. -/
def versionLine : IO String := do
  let build ← manifestValue "build"
  let std ← manifestValue "std"
  let parts := (build.map (s!"build {·}")).toList ++ (std.map (s!"std {·}")).toList
  return s!"clever {version}" ++ (if parts.isEmpty then "" else s!" ({", ".intercalate parts})")

/-- The elan toolchain directory of the Lean this compiler was built with:
`leanprover--lean4---v4.34.0` under `$ELAN_HOME/toolchains` (default `~/.elan`). -/
def elanLeanDir : IO (Option FilePath) := do
  let home ← match ← IO.getEnv "ELAN_HOME" with
    | some h => pure (some (h : FilePath))
    | none => pure ((← IO.getEnv "HOME").map (fun h => (h : FilePath) / ".elan"))
  return home.map (· / "toolchains" / s!"leanprover--lean4---v{Lean.versionString}")

/-- The `lean` that `clever prove` runs: `CLEVER_LEAN`; else that version's `bin/lean` in
elan's toolchains (elan's `lean` on PATH runs its default toolchain, or the one the working
directory pins, which need not be this version); else `lean` on PATH. -/
def leanExe : IO String := do
  if let some p ← IO.getEnv "CLEVER_LEAN" then return p
  if let some d ← elanLeanDir then
    let p := d / "bin" / "lean"
    if ← p.pathExists then return p.toString
  return "lean"

/-- The environment for a process that runs `leanExe`: when it is a path, its toolchain as
`LEAN_SYSROOT` and its `bin` first on `PATH`, so what that Lean starts in turn (a script's
`findSysroot`, which runs `lean --print-prefix`) finds the same Lean, not one on `PATH`. -/
def leanEnv : IO (Array (String × Option String)) := do
  let exe : FilePath := ← leanExe
  if !exe.isAbsolute then return #[]
  let some bin := exe.parent | return #[]
  let some root := bin.parent | return #[]
  let path := (← IO.getEnv "PATH").getD ""
  return #[("LEAN_SYSROOT", some root.toString),
    ("PATH", some (if path.isEmpty then bin.toString else s!"{bin}:{path}"))]

end Clever.Toolchain
