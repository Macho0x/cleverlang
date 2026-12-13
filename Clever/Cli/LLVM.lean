import Clever.Backend.LLVM
import Clever.Cli.Opts

namespace Clever.Cli.LLVM
open System (FilePath)
open Backend.LLVM

/-- The native Flow target historically named .c preserves all scalar and
vector widths. No source printer or native C toolchain is involved here. -/
def compile (src : String) (o : Opts) (opts : Flow.Optimize.Options)
    (platform : Core.Platform) (proven : List (String × Nat × String)) : Except String String := do
  let core ← Driver.frontend src o.host.caps (platform := platform)
  if o.exe then Driver.exeMainCheck core
  let m ← Driver.toFlow core .c o.optimizes proven opts
  if o.requireNoabort then Driver.checkNoAbortBuild core m
  let app := Backend.C.dropUnreachable m
  let arm := platform.arch == "aarch64"
  if !o.exe then return ← emitLLVM app arm
  let (u,sm) ← Driver.linuxModules core m o.host platform (specializeHeap := true)
  let args ← Driver.initialCapabilities core
  emitLLVM app arm (some { single := !u.sharedHeap, flow := Backend.C.dropUnreachable sm, globals := u.globals, args })

private def locate (tool : String) : IO (Option String) := do
  let dirs := ((← IO.getEnv "PATH").getD "").splitOn ":" ++
    ["/opt/homebrew/opt/llvm/bin", "/opt/homebrew/opt/lld/bin", "/usr/local/opt/llvm/bin"]
  for d in dirs do
    if d.isEmpty then continue
    let path := (d : FilePath) / tool
    if ← path.pathExists then return some path.toString
  return none

private def run (cmd : String) (args : Array String) : IO Unit := do
  if (← IO.getEnv "CLEVER_TRACE_EXEC") == some "1" then
    IO.eprintln s!"exec {cmd} {" ".intercalate args.toList}"
  let result ← IO.Process.output { cmd, args }
  unless result.stderr.isEmpty do IO.eprint result.stderr
  if result.exitCode != 0 then throw <| IO.userError s!"{cmd} exited with {result.exitCode}"

/-- Always link with the ELF linker, never a compiler driver. The fallback
accepts only IR and produces only an object, even on a machine without opt. -/
def build (ir out : String) (arm keep release : Bool) : IO UInt32 := do
  try
    let some linker ← locate "ld.lld" | throw (IO.userError "ld.lld required for Linux LLVM builds")
    let triple := Backend.LLVM.triple arm
    IO.FS.withTempDir fun dir => do
      let ll := if keep then out ++ ".ll" else (dir / "module.ll").toString
      let bc := (dir / "module.bc").toString
      let obj := (dir / "module.o").toString
      IO.FS.writeFile ll ir
      let level := if release then "-O3" else "-O2"
      match ← locate "opt", ← locate "llc" with
      | some opt, some llc =>
        run opt #[level, ll, "-o", bc]
        let archFlags := if arm then #["-mattr=-outline-atomics"] else #[]
        run llc (#[level, "-mtriple=" ++ triple, "-filetype=obj", "-function-sections",
          "-data-sections", "-relocation-model=static"] ++ archFlags ++ #[bc, "-o", obj])
      | _, _ =>
        let some clang ← locate "clang" | throw (IO.userError "install opt and llc or clang with IR support")
        IO.eprintln "opt or llc unavailable, using clang -x ir"
        run clang (#["-x","ir","-c","--target=" ++ triple,level,"-ffunction-sections","-fdata-sections",
          "-fno-pie"] ++ (if arm then #["-mno-outline-atomics"] else #[]) ++ #[ll,"-o",obj])
      run linker (#["--gc-sections","-static","-z","noexecstack","-e","_start"] ++
        (if release then #["-s"] else #[]) ++ #[obj,"-o",out])
      return 0
  catch e =>
    IO.eprintln s!"clever LLVM: {e}"
    return 2

end Clever.Cli.LLVM
