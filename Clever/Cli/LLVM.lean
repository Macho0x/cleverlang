import Clever.Util.Json
import Clever.Backend.LLVM
import Clever.Backend.LLVM.CGU
import Clever.Cli.Opts
import Clever.Pkg.Build
import Clever.Hash.Fast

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

/-- Emit one or more LLVM IR modules (CGU shards when `o.exe` and shard count > 1). -/
def compileShards (src : String) (o : Opts) (opts : Flow.Optimize.Options)
    (platform : Core.Platform) (proven : List (String × Nat × String)) (cores : Nat) :
    Except String (Array String) := do
  let core ← Driver.frontend src o.host.caps (platform := platform)
  if o.exe then Driver.exeMainCheck core o.host.sandbox
  let m ← Driver.toFlow core .c o.optimizes proven opts
  if o.requireNoabort then Driver.checkNoAbortBuild core m
  let app := Backend.C.dropUnreachable m
  let arm := platform.arch == "aarch64"
  let darwin := platform.os == "darwin"
  let facts := options core app o
  if !o.exe then return #[← emitLLVM app arm (darwin := darwin) (opts := facts)]
  let (u,sm) ← Driver.linuxModules core m o.host platform (directLLVM := true)
  let args ← Driver.initialCapabilities core
  let sandbox := if o.host.sandbox then
      let caps := Backend.Sandbox.capsOf m
      some (caps.fs, caps.net)
    else none
  let rt : Runtime := {
    sandbox, single := !u.sharedHeap
    flow := Backend.C.dropUnreachable sm, globals := u.globals, args }
  let numShards := match o.cgu with
    | some n => max 1 n
    | none => CGU.autoShards app cores
  if numShards ≤ 1 then return #[← emitLLVM app arm (some rt) darwin facts]
  CGU.emitLLVMShards app arm (some rt) darwin facts numShards

/-- The native Flow target historically named .c preserves all scalar and
vector widths. No source printer or native C toolchain is involved here. -/
def compile (src : String) (o : Opts) (opts : Flow.Optimize.Options)
    (platform : Core.Platform) (proven : List (String × Nat × String)) : Except String String := do
  let shards ← compileShards src { o with cgu := some 1 } opts platform proven 1
  return shards[0]!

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

/-- Extract the LLVM/LLD major version number from `--version` output (e.g. `23` from `23.1.5`). -/
private def llvmMajor? (tool : String) : IO (Option Nat) := do
  try
    let r ← IO.Process.output { cmd := tool, args := #["--version"] }
    if r.exitCode != 0 then return none
    for tok in r.stdout.split (fun c => c.isWhitespace || c == '(' || c == ')') do
      let s := tok.toString
      let parts := s.splitOn "."
      if parts.length >= 2 then
        if let some maj := parts[0]!.toNat? then
          if parts[1]!.toNat?.isSome && maj >= 10 then
            return some maj
    return none
  catch _ => return none

/-- Position-independent object code for both platform ABIs, with parallel per-shard
`opt`/`llc`, content-addressed shard object caching, `--dev` (`-O0`), and ThinLTO
caching for `--release` multi-CGU builds. Never fall back to a compiler driver when
an LLVM tool is missing. -/
def buildShards (shards : Array String) (out : String) (platform : Core.Platform)
    (keep : Bool) (profile : Option String) (jobs : Nat := 0) (useCache : Bool := true) :
    IO UInt32 := do
  try
    let arm := platform.arch == "aarch64"
    let darwin := platform.os == "darwin"
    let dev := profile == some "dev"
    let release := profile == some "release"
    let level := if dev then "-O0" else if release then "-O3" else "-O2"
    let some opt ← locate "opt" | throw (IO.userError "opt required for LLVM builds")
    let some llc ← locate "llc" | throw (IO.userError "llc required for LLVM builds")
    let triple := Backend.LLVM.triple arm darwin
    -- The oldest arm64 Mac has an M1. Without a CPU, LLVM schedules for a generic core
    -- and turns predictable searches and sorts into chains of selects.
    let cpu := if darwin then #["-mcpu=apple-m1"] else #[]
    let archFlags := cpu ++ (if arm then #["-mattr=-outline-atomics"] else #[])
    -- Multi-shard `--release` uses ThinLTO with a persistent LTO cache when a matching-version
    -- `lld` (`ld64.lld` on Darwin, `ld.lld` on Linux) is available so cross-shard inlining survives.
    let lldName := if darwin then "ld64.lld" else "ld.lld"
    let thinLtoLinker? : Option String ←
      if release && shards.size > 1 then
        match ← locate lldName with
        | some lld =>
          let mOpt ← llvmMajor? opt
          let mLld ← llvmMajor? lld
          pure (if mOpt.isSome && mOpt == mLld then some lld else none)
        | none => pure none
      else pure none
    let useThinLto := thinLtoLinker?.isSome
    let root ← Pkg.Build.cacheRoot
    let objDir := root / (if useThinLto then "llvm-lto" else "llvm-obj")
    let toolStamp := Hash.Fast.hexStr
      ((← try Pkg.Build.fileStamp opt catch _ => pure opt) ++ "\n" ++
       (← try Pkg.Build.fileStamp llc catch _ => pure llc))
    let flagsKey := s!"{level}|{triple}|{" ".intercalate archFlags.toList}|thinlto={useThinLto}"
    let nJobs ← if jobs == 0 then Pkg.Build.cpuCount else pure jobs
    IO.FS.withTempDir fun dir => do
      let mut inputs : Array String := #[]
      let mut todo : Array (Nat × String × FilePath × FilePath) := #[]
      for i in [:shards.size] do
        let ir := shards[i]!
        let llPath : FilePath :=
          if keep then
            if shards.size == 1 then FilePath.mk (out ++ ".ll")
            else FilePath.mk (out ++ s!".cgu{i}.ll")
          else dir / s!"cgu{i}.ll"
        let key := Hash.Fast.hexStr ("clever-llvm-obj v1\n" ++ toolStamp ++ "\n" ++ flagsKey ++ "\n" ++ Hash.Fast.hexStr ir)
        let ext := if useThinLto then ".bc" else ".o"
        let targetPath : FilePath :=
          if useCache then Pkg.Build.entryPath objDir key ext
          else dir / s!"cgu{i}{ext}"
        inputs := inputs.push targetPath.toString
        if keep then IO.FS.writeFile llPath ir
        if useCache && (← targetPath.pathExists) then
          pure ()
        else
          todo := todo.push (i, ir, llPath, targetPath)
      unless todo.isEmpty do
        let rs ← Pkg.Build.pool nJobs todo fun (i, ir, llPath, targetPath) => do
          try
            unless keep do IO.FS.writeFile llPath ir
            if let some d := targetPath.parent then IO.FS.createDirAll d
            let tmpOut : FilePath := targetPath.toString ++ (← Pkg.Build.tmpSuffix)
            if useThinLto then
              run opt (#["-O3", "--thinlto-bc"] ++ cpu ++ #[llPath.toString, "-o", tmpOut.toString])
            else if dev then
              -- At -O0, invoke llc directly on the textual IR to avoid an extra opt pass.
              run llc (#["-O0", "-mtriple=" ++ triple, "-filetype=obj", "-function-sections",
                "-data-sections", "-relocation-model=pic"] ++ archFlags ++ #[llPath.toString, "-o", tmpOut.toString])
            else
              let bc := (dir / s!"cgu{i}.bc").toString
              run opt (#[level] ++ cpu ++ #[llPath.toString, "-o", bc])
              run llc (#[level, "-mtriple=" ++ triple, "-filetype=obj", "-function-sections",
                "-data-sections", "-relocation-model=pic"] ++ archFlags ++ #[bc, "-o", tmpOut.toString])
            IO.FS.rename tmpOut targetPath
            return Except.ok ()
          catch e =>
            return Except.error (toString e)
        for r in rs do
          if let .error e := r then throw (IO.userError e)
      let ltoDir := root / "lto"
      if useThinLto && useCache then IO.FS.createDirAll ltoDir
      if darwin then
        let (sdk, version) ← appleSDK
        let linker := thinLtoLinker?.getD "/usr/bin/ld"
        let ltoArgs := if useThinLto && useCache then #["-cache_path_lto", ltoDir.toString] else #[]
        run linker (#["-arch", "arm64", "-platform_version", "macos", "15.0", version,
          "-syslibroot", sdk, "-pie", "-dead_strip"] ++ ltoArgs ++ inputs ++ #["-lSystem", "-o", out])
      else
        let some linker ← locate "ld.lld" | throw (IO.userError "ld.lld required for Linux LLVM builds")
        let ltoArgs :=
          (if useThinLto && useCache then #[s!"--thinlto-cache-dir={ltoDir}"] else #[]) ++
          (if useThinLto && arm then #["-mllvm", "-mattr=-outline-atomics"] else #[])
        run linker (#["--gc-sections", "-static", "-pie", "--no-dynamic-linker", "-z", "noexecstack",
          "-z", "relro", "-z", "now", "-e", "_start"] ++ ltoArgs ++
          (if release then #["-s"] else #[]) ++ inputs ++ #["-o", out])
      return 0
  catch e =>
    IO.eprintln s!"clever LLVM: {e}"
    return 2

/-- Single-module convenience wrapper around `buildShards`. -/
def build (ir out : String) (platform : Core.Platform) (keep release : Bool) : IO UInt32 :=
  buildShards #[ir] out platform keep (if release then some "release" else none)

end Clever.Cli.LLVM
