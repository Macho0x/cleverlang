import Clever.Util.Json
import Clever.Backend.LLVM
import Clever.Cli.Opts

namespace Clever.Cli.LLVM
open System (FilePath)
open Backend.LLVM

/-- The words of `f` at the C boundary, in the order `Lower.paramVTys` gives them. Floats
cross in FP registers only for imports: an export passes their bits, as `clever c` does and
`clever header` (which publishes no float export) allows. -/
private def signature (f : Core.Func) (floats : Bool) : Signature :=
  let word : Core.Ty → Word
    | .sint _ => .signed
    | .float .. => if floats then .float else .unsigned
    | _ => .unsigned
  let params := f.params.flatMap fun q =>
    (Flow.Lower.paramVTys q).map fun _ => if q.mode == .own then word q.ty else .unsigned
  { params := (if f.ret.isAggregate then [.unsigned] else []) ++ params
    results := f.ret.components.filterMap fun t => (Flow.Lower.valTy? t).map fun _ => word t }

/-- What the printer needs to know from Core and from the whole module. The erasure of
nested allocations deeper than the C route's 64 KiB stops at 256 KiB, half of the smallest
default thread stack. -/
private def options (core : Core.Program) (m : Flow.Module) (o : Opts) : Options := Id.run do
  let mut exports := {}
  let mut imports := {}
  for f in core.funcs do
    if f.isExtern then
      unless Flow.Lower.isMmioExtern f do imports := Std.HashMap.insert imports f.name (signature f true)
    else if f.isExport then exports := Std.HashMap.insert exports f.name (signature f false)
  let entries := (Backend.C.secretEntries m { o.host with dit := false } false).1
  let scrub := entries.fold (init := {}) fun (h : Std.HashMap String Nat) n bytes =>
    match m.findFunc? n with
    | some f => if bytes == 0 then h else
        h.insert n (min 262144 (max bytes ((Backend.C.chainEstimate m f + 4095) / 4096 * 4096)))
    | none => h
  { exports, imports, scrub, zeroize := o.host.zeroize
    stackReserve := Backend.C.stackReserve m (Backend.C.stackGuarded m) }

/-- The native Flow target historically named .c preserves all scalar and
vector widths. No source printer or native C toolchain is involved here. -/
def compile (src : String) (o : Opts) (opts : Flow.Optimize.Options)
    (platform : Core.Platform) (proven : List (String × Nat × String)) : Except String String := do
  let core ← Driver.frontend src o.host.caps (platform := platform)
  if o.exe then Driver.exeMainCheck core o.host.sandbox
  let m ← Driver.toFlow core .c o.optimizes proven opts
  if o.requireNoabort then Driver.checkNoAbortBuild core m
  let app := Backend.C.dropUnreachable m
  let arm := platform.arch == "aarch64"
  let darwin := platform.os == "darwin"
  let facts := options core app o
  if !o.exe then return ← emitLLVM app arm (darwin := darwin) (opts := facts)
  let (u,sm) ← Driver.linuxModules core m o.host platform (directLLVM := true)
  let args ← Driver.initialCapabilities core
  let sandbox := if o.host.sandbox then
      let caps := Backend.Sandbox.capsOf m
      some (caps.fs, caps.net)
    else none

  let rt : Runtime := {
    sandbox, single := !u.sharedHeap
    flow := Backend.C.dropUnreachable sm, globals := u.globals, args }
  emitLLVM app arm (some rt) darwin facts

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

/-- Locate the SDK without invoking a compiler driver. The SDK supplies
the text stub for libSystem and its version to Apple's linker. -/
private def appleSDK : IO (String × String) := do
  let dev := (← IO.getEnv "DEVELOPER_DIR").getD "/Applications/Xcode.app/Contents/Developer"
  let sdks := [(← IO.getEnv "SDKROOT").getD "",
    dev ++ "/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk",
    dev ++ "/SDKs/MacOSX.sdk", "/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk"]
  for path in sdks do
    let root := FilePath.mk path
    if !path.isEmpty && (← (root / "usr/lib/libSystem.tbd").pathExists) then
      let info ← IO.FS.readFile (root / "SDKSettings.json")
      if let .ok json := Clever.Util.Json.parse info then
        if let .ok v := json.getObjValAs? String "Version" then return (path,v)
  throw (IO.userError "set SDKROOT to a macOS SDK with libSystem.tbd")

/-- Position-independent object code for both platform ABIs. Never fall
back to a compiler driver when an LLVM tool is missing. -/
def build (ir out : String) (platform : Core.Platform) (keep release : Bool) : IO UInt32 := do
  try
    let arm := platform.arch == "aarch64"
    let darwin := platform.os == "darwin"
    let some opt ← locate "opt" | throw (IO.userError "opt required for LLVM builds")
    let some llc ← locate "llc" | throw (IO.userError "llc required for LLVM builds")
    let triple := Backend.LLVM.triple arm darwin
    IO.FS.withTempDir fun dir => do
      let ll := if keep then out ++ ".ll" else (dir / "module.ll").toString
      let bc := (dir / "module.bc").toString
      let obj := (dir / "module.o").toString
      IO.FS.writeFile ll ir
      let level := if release then "-O3" else "-O2"
      -- The oldest arm64 Mac has an M1. Without a CPU, LLVM schedules for a generic core
      -- and turns predictable searches and sorts into chains of selects.
      let cpu := if darwin then #["-mcpu=apple-m1"] else #[]
      run opt (#[level] ++ cpu ++ #[ll, "-o", bc])
      let archFlags := cpu ++ (if arm then #["-mattr=-outline-atomics"] else #[])
      run llc (#[level, "-mtriple=" ++ triple, "-filetype=obj", "-function-sections",
        "-data-sections", "-relocation-model=pic"] ++ archFlags ++ #[bc, "-o", obj])
      if darwin then
        let (sdk,version) ← appleSDK
        run "/usr/bin/ld" #["-arch","arm64","-platform_version","macos","15.0",version,
          "-syslibroot",sdk,"-pie","-dead_strip",obj,"-lSystem","-o",out]
      else
        let some linker ← locate "ld.lld" | throw (IO.userError "ld.lld required for Linux LLVM builds")
        run linker (#["--gc-sections","-static","-pie","--no-dynamic-linker","-z","noexecstack",
          "-z","relro","-z","now","-e","_start"] ++ (if release then #["-s"] else #[]) ++ #[obj,"-o",out])
      return 0
  catch e =>
    IO.eprintln s!"clever LLVM: {e}"
    return 2

end Clever.Cli.LLVM
