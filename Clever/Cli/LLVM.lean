import Clever.Util.Json
import Clever.Backend.LLVM
import Clever.Backend.LLVM.CGU
import Clever.Backend.LLVM.InProcess
import Clever.Cli.Opts
import Clever.Pkg.Build
import Clever.Cross
import Clever.Hash.Fast
import Clever.Flow.Serial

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
private def options (core : Core.Program) (m : Flow.Module) (host : Backend.C.HostOpts)
    (library : Bool) : Options := Id.run do
  let mut exports := {}
  let mut imports := {}
  for f in core.funcs do
    if f.isExtern then
      unless Flow.Lower.isMmioExtern f do imports := Std.HashMap.insert imports f.name (signature f true)
    else if f.isExport then exports := Std.HashMap.insert exports f.name (signature f false)
  let entries := (Backend.C.secretEntries m { host with dit := false } false).1
  let scrub := entries.fold (init := {}) fun (h : Std.HashMap String Nat) n bytes =>
    match m.findFunc? n with
    | some f => if bytes == 0 then h else
        h.insert n (min 262144 (max bytes ((Backend.C.chainEstimate m f + 4095) / 4096 * 4096)))
    | none => h
  { exports, imports, scrub, zeroize := host.zeroize, x86Level := host.x86Level
    -- only the stack check of library IR reads it; an executable has its own, and computing
    -- it walks every call path
    stackReserve := if library then Backend.C.stackReserve m (Backend.C.stackGuarded m) else 0 }

/-- Why a program was not lowered. `unsupported` is this backend's own limit (a foreign
function `cleverlibc` does not have, an `@sandbox(..)` policy): the C backend may still build
the program. `source` is an error of the program, the same on every backend. -/
inductive Failure where
  | source (e : String)
  | unsupported (e : String)

def Failure.text : Failure → String
  | .source e | .unsupported e => e

/-- What the executable takes from the `cleverlibc` runtime built for a `RuntimeSpec`. -/
structure RuntimeImage where
  sharedHeap : Bool
  globals : List (String × Nat × Nat)
  flow : Flow.Module
  deriving BEq, Inhabited

def buildImage (spec : Driver.RuntimeSpec) : Except String RuntimeImage := do
  let (u, sm) ← Driver.buildRuntime spec
  return { sharedHeap := u.sharedHeap, globals := u.globals, flow := sm }

def encodeImage (r : RuntimeImage) : ByteArray :=
  open Flow.Serial in
  let b := pushBool (pushStr .empty "CRT1") r.sharedHeap
  let b := pushList b r.globals fun b (n, size, align) => pushNat (pushNat (pushStr b n) size) align
  pushModule b r.flow

def decodeImage (bytes : ByteArray) : Option RuntimeImage :=
  open Flow.Serial in
  let d : D RuntimeImage := do
    unless (← str bytes) == "CRT1" do throw "bad magic"
    let sharedHeap ← bool bytes
    let globals ← list bytes do
      let n ← str bytes
      let size ← nat bytes
      return (n, size, ← nat bytes)
    return { sharedHeap, globals, flow := ← module_ bytes }
  match run d with
  | .ok (r, stop) => if stop == bytes.size then some r else none
  | .error _ => none

/-- `buildImage` through the cache: `dir/rt`, keyed by the compiler and the spec (the
runtime's sources are part of the compiler). Every program with that spec shares the entry,
which is written only when it decodes to the image it holds. -/
def cachedImage (cache? : Option (FilePath × String)) (spec : Driver.RuntimeSpec) :
    IO (Except String RuntimeImage) := do
  let some (dir, compiler) := cache? | IO.lazyPure fun _ => buildImage spec
  let key := Hash.Fast.hexStr ("clever-runtime v1\n" ++ compiler ++ "\n" ++ reprStr spec)
  let entry := Pkg.Build.entryPath (dir / "rt") key ""
  let found ← try
      if ← entry.pathExists then pure (decodeImage (← IO.FS.readBinFile entry)) else pure none
    catch _ => pure none
  if let some r := found then return .ok r
  let made ← IO.lazyPure fun _ => buildImage spec
  if let .ok r := made then
    let bytes := encodeImage r
    if decodeImage bytes == some r then
      try Pkg.Build.writeAtomic entry bytes catch _ => pure ()
  return made

/-- The IR modules of an executable: `core`'s `main(io: Io)`, its module `m` after the whole C
pipeline (the native Flow target) and the `cleverlibc` runtime `image`, in `cgu` codegen units,
else as many as the program's size asks for. `mirror`: copy small functions across units for
inlining. Every error is a limit of this backend. -/
def emitExeWith (core : Core.Program) (m : Flow.Module) (host : Backend.C.HostOpts)
    (platform : Core.Platform) (cgu : Option Nat) (mirror : Bool)
    (imports : Std.HashSet String) (image : RuntimeImage) : Except String (Array String) := do
  Driver.checkRuntimeImports imports image.flow
  let app := Backend.C.dropUnreachable m
  let arm := platform.arch == "aarch64"
  let darwin := platform.os == "darwin"
  let facts := options core app host (library := false)
  let args ← Driver.initialCapabilities core
  let sandbox := if host.sandbox then
      let caps := Backend.Sandbox.capsOf m
      some { fs := caps.fs, net := caps.net, profile := Backend.Sandbox.seatbeltParts caps }
    else none
  let rt : Runtime := {
    sandbox, single := !image.sharedHeap
    flow := Backend.C.dropUnreachable image.flow, globals := image.globals, args }
  let numShards := match cgu with
    | some n => max 1 n
    | none => CGU.autoShards app
  CGU.emitLLVMShards app arm rt darwin facts numShards mirror

/-- `emitExeWith`, the runtime built here. -/
def emitExe (core : Core.Program) (m : Flow.Module) (host : Backend.C.HostOpts)
    (platform : Core.Platform) (cgu : Option Nat) (mirror : Bool) : Except String (Array String) := do
  let (spec, imports) ← Driver.runtimeSpec core m platform (directLLVM := true)
  emitExeWith core m host platform cgu mirror imports (← buildImage spec)

/-- `emitExe`, the runtime from the cache. -/
def emitExeCached (cache? : Option (FilePath × String)) (core : Core.Program) (m : Flow.Module)
    (host : Backend.C.HostOpts) (platform : Core.Platform) (cgu : Option Nat) (mirror : Bool) :
    IO (Except String (Array String)) := do
  match Driver.runtimeSpec core m platform (directLLVM := true) with
  | .error e => return .error e
  | .ok (spec, imports) =>
    match ← cachedImage cache? spec with
    | .error e => return .error e
    | .ok image => IO.lazyPure fun _ => emitExeWith core m host platform cgu mirror imports image

/-- Emit one or more LLVM IR modules (CGU shards when `o.exe` and shard count > 1). The native
Flow target historically named `.c` preserves all scalar and vector widths: no source printer
or native C toolchain is involved here. -/
def compileShards (src : String) (o : Opts) (opts : Flow.Optimize.Options)
    (platform : Core.Platform) (proven : List (String × Nat × String)) :
    Except Failure (Array String) := do
  let (core, m) ← Except.mapError .source do
    let core ← Driver.frontend src o.host.caps (platform := platform)
    if o.exe then Driver.exeMainCheck core o.host.sandbox
    let m ← Driver.toFlow core .c o.optimizes proven opts
    if o.requireNoabort then Driver.checkNoAbortBuild core m
    pure (core, m)
  Except.mapError .unsupported do
    if o.exe then return ← emitExe core m o.host platform o.cgu (o.profile != some "dev")
    let app := Backend.C.dropUnreachable m
    return #[← emitLLVM app (platform.arch == "aarch64") (darwin := platform.os == "darwin")
      (opts := options core app o.host (library := true))]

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

/-! ## The tools -/

/-- The platforms this backend links executables for. The macOS linker and SDK are only on a Mac. -/
def platforms : List String :=
  Cross.platforms ++ (if Cross.hostPlatform == "darwin-arm64" then ["darwin-arm64"] else [])

/-- The oldest LLVM that reads the IR (tests/llvm/compat.sh). -/
def oldestLLVM : Nat := 18

/-- `llvmMajor?` of the tool at `path`, remembered while the file is the same one. -/
private def toolMajor (path : String) : IO Nat := do
  let s ← Pkg.Build.digestOnce (← Pkg.Build.cacheRoot) "llvm-major" path (fun s => s.isNat) do
    return toString ((← llvmMajor? path).getD 0)
  return s.toNat?.getD 0

/-- What keeps this backend from building an executable for `platform` here, if anything: asked
before LLVM is chosen by default. An explicit `--llvm` builds, and fails on what is missing. -/
def missing? (platform : String) : IO (Option String) := do
  unless platforms.contains platform do return some s!"no LLVM backend for {platform}"
  for tool in ["opt", "llc"] do
    let some path ← locate tool | return some s!"LLVM's `{tool}` was not found"
    let major ← toolMajor path
    if major < oldestLLVM then
      return some s!"{path} is {if major == 0 then "not a working LLVM" else s!"LLVM {major}"} (LLVM {oldestLLVM} or newer is needed)"
  if platform == "darwin-arm64" then
    unless ← (FilePath.mk "/usr/bin/ld").pathExists do return some "/usr/bin/ld was not found"
    try discard appleSDK catch _ => return some "no macOS SDK was found"
  else if (← locate "ld.lld").isNone then return some "LLVM's `ld.lld` was not found"
  return none

/-- The libLLVM that compiles in this process in place of the tool `opt` (`CLEVER_LIBLLVM`,
else the library installed beside it), if it loads and is of the same major version.
`CLEVER_LLVM_INPROC=0` runs the tools. -/
private def inProcess? (opt : String) : IO (Option FilePath) := do
  if (← IO.getEnv "CLEVER_LLVM_INPROC") == some "0" then return none
  let lib ← match ← IO.getEnv "CLEVER_LIBLLVM" with
    | some path => pure (FilePath.mk path)
    | none =>
      let real ← try IO.FS.realPath opt catch _ => pure opt
      let some prefix_ := real.parent.bind (·.parent) | return none
      pure (prefix_ / "lib" / "libLLVM.dylib")
  unless ← lib.pathExists do return none
  let major := (← InProcess.load lib.toString).toNat
  return if major != 0 && major == (← toolMajor opt) then some lib else none

/-- How to optimize and link the modules. -/
structure Level where
  /-- `-O0` (one `llc` run, no `opt`) to `-O3`, `-Os`, `-Oz`. -/
  opt : String := "-O2"
  /-- Leave the symbol table out (Linux). -/
  strip : Bool := false
  deriving Repr

/-- The level of `--dev`, `--release` and neither. -/
def Level.ofProfile : Option String → Level
  | some "dev" => { opt := "-O0" }
  | some "release" => { opt := "-O3", strip := true }
  | _ => {}

/-- The objects a build took from the cache and the ones it compiled. -/
structure Units where
  cached : Nat := 0
  compiled : Nat := 0

/-- The files of `--keep-ll` for the executable `out`, one per codegen unit. -/
def llFile (out : String) (count i : Nat) : FilePath :=
  if count == 1 then out ++ ".ll" else out ++ s!".cgu{i}.ll"

/-- Position-independent object code for both platform ABIs, with parallel per-unit
`opt`/`llc`, content-addressed object caching and `-O0` for `--dev`. There is no link-time
optimization: it recompiles every unit after any edit, so the units copy the small functions
they inline (`CGU.emitLLVMShards`). Never fall back to a compiler driver when an LLVM tool is
missing. `keep`: write each module to `llFile` of that name. -/
def link (shards : Array String) (out : String) (platform : Core.Platform)
    (keep : Option String) (cfg : Level) (jobs : Nat := 0) (useCache : Bool := true) :
    IO Units := do
    let arm := platform.arch == "aarch64"
    let darwin := platform.os == "darwin"
    let level := cfg.opt
    let dev := level == "-O0"
    -- (`llc` has no size levels)
    let llcLevel := if level == "-Os" || level == "-Oz" then "-O2" else level
    let some opt ← locate "opt" | throw (IO.userError "opt required for LLVM builds")
    let some llc ← locate "llc" | throw (IO.userError "llc required for LLVM builds")
    let triple := Backend.LLVM.triple arm darwin
    -- The oldest arm64 Mac has an M1. Without a CPU, LLVM schedules for a generic core
    -- and turns predictable searches and sorts into chains of selects.
    let cpu := if darwin then #["-mcpu=apple-m1"] else #[]
    let archFlags := cpu ++ (if arm then #["-mattr=-outline-atomics"] else #[])
    let root ← Pkg.Build.cacheRoot
    let objDir := root / "llvm-obj"
    -- Only for Mach-O is libLLVM's object the one `llc -function-sections -data-sections`
    -- writes (which the C API cannot ask for).
    let lib? ← if darwin then inProcess? opt else pure none
    let toolStamp := Hash.Fast.hexStr
      ((← try Pkg.Build.fileStamp opt catch _ => pure opt) ++ "\n" ++
       (← try Pkg.Build.fileStamp llc catch _ => pure llc) ++
       (← match lib? with
          | some lib => do pure ("\n" ++ (← Pkg.Build.fileStamp lib))
          | none => pure ""))
    let flagsKey := s!"{level}|{triple}|{" ".intercalate archFlags.toList}"
    let nJobs ← if jobs == 0 then Pkg.Build.cpuCount else pure jobs
    IO.FS.withTempDir fun dir => do
      let mut inputs : Array String := #[]
      let mut todo : Array (Nat × String × FilePath × FilePath) := #[]
      -- hashed in parallel: a large program is tens of megabytes of text
      let hashes := shards.map fun ir => Task.spawn fun _ => Hash.Fast.hexStr ir
      for i in [:shards.size] do
        let ir := shards[i]!
        let llPath : FilePath :=
          match keep with
          | some name => llFile name shards.size i
          | none => dir / s!"cgu{i}.ll"
        let key := Hash.Fast.hexStr ("clever-llvm-obj v1\n" ++ toolStamp ++ "\n" ++ flagsKey ++ "\n" ++ hashes[i]!.get)
        let targetPath : FilePath :=
          if useCache then Pkg.Build.entryPath objDir key ".o"
          else dir / s!"cgu{i}.o"
        inputs := inputs.push targetPath.toString
        if keep.isSome then IO.FS.writeFile llPath ir
        if useCache && (← targetPath.pathExists) then
          pure ()
        else
          todo := todo.push (i, ir, llPath, targetPath)
      unless todo.isEmpty do
        let rs ← Pkg.Build.pool nJobs todo fun (i, ir, llPath, targetPath) => do
          try
            unless keep.isSome || lib?.isSome do IO.FS.writeFile llPath ir
            if let some d := targetPath.parent then IO.FS.createDirAll d
            let tmpOut : FilePath := targetPath.toString ++ (← Pkg.Build.tmpSuffix)
            if lib?.isSome then
              let codegen : UInt32 := match llcLevel with
                | "-O0" => 0 | "-O1" => 1 | "-O3" => 3 | _ => 2
              let passes := if dev then "" else s!"default<{level.drop 1}>"
              let err ← InProcess.compile ir tmpOut.toString triple (if darwin then "apple-m1" else "")
                (if arm then "-outline-atomics" else "") passes codegen
              unless err.isEmpty do throw (IO.userError s!"libLLVM: {err}")
            else if dev then
              -- At -O0, invoke llc directly on the textual IR to avoid an extra opt pass.
              run llc (#["-O0", "-mtriple=" ++ triple, "-filetype=obj", "-function-sections",
                "-data-sections", "-relocation-model=pic"] ++ archFlags ++ #[llPath.toString, "-o", tmpOut.toString])
            else
              let bc := (dir / s!"cgu{i}.bc").toString
              run opt (#[level] ++ cpu ++ #[llPath.toString, "-o", bc])
              run llc (#[llcLevel, "-mtriple=" ++ triple, "-filetype=obj", "-function-sections",
                "-data-sections", "-relocation-model=pic"] ++ archFlags ++ #[bc, "-o", tmpOut.toString])
            IO.FS.rename tmpOut targetPath
            return Except.ok ()
          catch e =>
            return Except.error (toString e)
        for r in rs do
          if let .error e := r then throw (IO.userError e)
      if darwin then
        let (sdk, version) ← appleSDK
        run "/usr/bin/ld" (#["-arch", "arm64", "-platform_version", "macos", "15.0", version,
          "-syslibroot", sdk, "-pie", "-dead_strip"] ++ inputs ++ #["-lSystem", "-o", out])
      else
        let some linker ← locate "ld.lld" | throw (IO.userError "ld.lld required for Linux LLVM builds")
        run linker (#["--gc-sections", "-static", "-pie", "--no-dynamic-linker", "-z", "noexecstack",
          "-z", "relro", "-z", "now", "-e", "_start"] ++
          (if cfg.strip then #["-s"] else #[]) ++ inputs ++ #["-o", out])
      return { cached := shards.size - todo.size, compiled := todo.size }

/-- `link` for `clever c F --exe`: the exit code, with any error printed. -/
def buildShards (shards : Array String) (out : String) (platform : Core.Platform)
    (keep : Bool) (profile : Option String) (jobs : Nat := 0) (useCache : Bool := true) :
    IO UInt32 := do
  try
    discard <| link shards out platform (if keep then some out else none) (.ofProfile profile) jobs useCache
    return 0
  catch e =>
    IO.eprintln s!"clever LLVM: {e}"
    return 2

/-- This backend for `Pkg.Build` (`clever build`): its identity in the whole-build key is what
`link` reads of the machine, the tools and the SDK. `forced`: an explicit `--llvm`. -/
def native (cfg : Level) (cgu : Option Nat) (forced keep : Bool) (platform : String) :
    IO Pkg.Build.Native := do
  let stamp (tool : String) : IO String := do
    let some path ← locate tool | return s!"no {tool}"
    try Pkg.Build.fileStamp path catch _ => return path
  let darwin := platform == "darwin-arm64"
  let system ← if darwin then do
      let (sdk, version) ← try appleSDK catch _ => pure ("", "")
      pure s!"{← try Pkg.Build.fileStamp "/usr/bin/ld" catch _ => pure ""} {sdk} {version}"
    else stamp "ld.lld"
  return {
    id := s!"llvm v2 {platform} {reprStr cfg} cgu={cgu}\n{← stamp "opt"}\n{← stamp "llc"}\n{system}"
    forced, keep
    emit := fun cache? core m host pf => emitExeCached cache? core m host pf cgu (cfg.opt != "-O0")
    link := fun shards out pf ll jobs useCache => do
      let u ← link shards out.toString pf ll cfg jobs useCache
      return (u.cached, u.compiled) }

end Clever.Cli.LLVM
