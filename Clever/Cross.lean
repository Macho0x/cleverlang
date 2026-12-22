import Clever.Toolchain
import Clever.Hash.Fast

/-! # `--platform`: building an executable for another machine

Direct LLVM (`Clever/Cli/LLVM.lean`), the default for executables, needs none of this. With
`--via-c`, or for what only C has, `clever c F --exe --platform P` and `clever build --platform P`
compile the C a program becomes for the platform `P` (`linux-x86_64`, `linux-arm64`) on
whatever machine runs `clever`, as Go's `GOOS`/`GOARCH` do. A Linux executable is static (musl, position-independent,
RELRO, stack protector): one file that runs on any Linux kernel of that CPU, with nothing
installed there.

Two inputs, neither from the machine:

* **the target pack** `lib/targets/P/` of the toolchain (`CLEVER_TARGETS/P` overrides; in a
  checkout `out/targets/P`, from `tools/cross/build-linux-targets.sh`): musl's headers,
  `libc.a` and start files, compiler-rt's builtins, and `target.toml` (its triple, the LLVM
  commit it was built with, extra C flags); beside the packs, `clang/include`: all of that
  clang's own headers (the intrinsics headers too, such as `arm_neon.h`, which Lean leaves out);
* **LLVM**: clang and lld of exactly that commit, from `CLEVER_CROSS_LLVM` (a directory with
  `bin/clang` and `bin/ld.lld` or `bin/ld64.lld`), else the toolchain's
  `lib/llvm`, else the Lean the compiler was built with (elan's toolchain directory: Lean
  ships that clang and lld).

Nothing of the machine's C compiler, headers or libraries takes part, so the executable is
the same, byte for byte, whichever machine builds it (`tools/cross/test-linux.sh`).
Native builds through C (no `--platform`) use the machine's compiler. -/

namespace Clever.Cross

open System (FilePath)

def platforms : List String := ["linux-x86_64", "linux-arm64"]

/-- A resolved target: the compiler to run and its flags. -/
structure Target where
  platform : String
  /-- clang, an absolute path. -/
  cc : String
  /-- Identity for build cache keys: the platform, the pack and clang. -/
  id : String
  /-- Flags for compiling C to an object for the target. -/
  compileFlags : List String
  /-- Flags (and start files) before the objects of a link, and the libraries after them. -/
  linkPre : List String
  linkPost : List String
  deriving Inhabited

/-- `key = "value"` and `key = ["a", "b"]` of `target.toml`. -/
def parseToml (text : String) : List (String × List String) := Id.run do
  let mut out := []
  for l in text.splitOn "\n" do
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then continue
    match l.splitOn "=" with
    | k :: rest =>
      let v := "=".intercalate rest
      let strs := (v.splitOn "\"").toArray
      -- the quoted parts: every odd piece
      let vals := (List.range strs.size).filterMap fun i => if i % 2 == 1 then strs[i]? else none
      out := out ++ [(k.trimAscii.toString, vals)]
    | [] => pure ()
  return out

def packDir (platform : String) : IO (Option FilePath) := do
  if let some d ← IO.getEnv "CLEVER_TARGETS" then
    if !d.isEmpty then return some ((d : FilePath) / platform)
  let some r ← Toolchain.root | return none
  let d := if ← Toolchain.installed r then r / "lib" / "targets" / platform
           else r / "out" / "targets" / platform
  return some d

/-- The LLVM prefix (`bin/clang`, `include/clang`, an lld). -/
def llvmDir : IO (Option FilePath) := do
  if let some d ← IO.getEnv "CLEVER_CROSS_LLVM" then
    if !d.isEmpty then return some d
  if let some r ← Toolchain.root then
    let d := r / "lib" / "llvm"
    if ← (d / "bin" / "clang").pathExists then return some d
  if let some d ← Toolchain.elanLeanDir then
    if ← (d / "bin" / "clang").pathExists then return some d
  return none

/-- An `ld.lld` (lld's ELF linker): the prefix's, else a link named `ld.lld` to its
`ld64.lld` (one lld program; the name picks the format) in `scratch`. -/
def elfLinker (llvm scratch : FilePath) : IO FilePath := do
  let ld := llvm / "bin" / "ld.lld"
  if ← ld.pathExists then return ld
  let ld64 := llvm / "bin" / "ld64.lld"
  unless ← ld64.pathExists do throw (IO.userError s!"no ld.lld or ld64.lld in {llvm / "bin"}")
  let dir := scratch / ("lld-" ++ Hash.Fast.hexStr ld64.toString)
  let link := dir / "ld.lld"
  unless ← link.pathExists do
    IO.FS.createDirAll dir
    let r ← IO.Process.output { cmd := "ln", args := #["-sf", ld64.toString, link.toString] }
    if r.exitCode != 0 then throw (IO.userError s!"could not link {link}: {r.stderr}")
  return link

def hostPlatform : String :=
  let t := System.Platform.target
  let arch := if t.startsWith "aarch64" || t.startsWith "arm64" then "arm64" else "x86_64"
  (if System.Platform.isOSX then "darwin-" else "linux-") ++ arch

/-- Resolve `platform`; `scratch` is a directory clever may write to (the build cache). -/
def load (platform : String) (scratch : FilePath) : IO Target := do
  unless platforms.contains platform do
    throw (IO.userError s!"--platform {platform}: not a platform clever builds for ({", ".intercalate platforms})")
  let some dir ← packDir platform
    | throw (IO.userError s!"--platform {platform}: no toolchain directory to find its target pack in")
  let tomlF := dir / "target.toml"
  unless ← tomlF.pathExists do
    throw (IO.userError s!"--platform {platform}: no target pack in {dir} (tools/cross/build-linux-targets.sh builds it)")
  let tomlText ← IO.FS.readFile tomlF
  let toml := parseToml tomlText
  let get (k : String) : List String := (toml.find? (·.1 == k)).map (·.2) |>.getD []
  let some triple := (get "triple").head? | throw (IO.userError s!"{tomlF}: no triple")
  let some commit := (get "llvm").head? | throw (IO.userError s!"{tomlF}: no llvm")
  let some llvm ← llvmDir
    | throw (IO.userError s!"--platform {platform} needs clang and lld of LLVM {commit.take 12}: install the Lean this clever uses (elan toolchain install leanprover/lean4:v{Lean.versionString}), or set CLEVER_CROSS_LLVM")
  let cc := llvm / "bin" / "clang"
  let v ← IO.Process.output { cmd := cc.toString, args := #["--version"] }
  unless v.exitCode == 0 && (v.stdout.splitOn commit).length > 1 do
    throw (IO.userError s!"--platform {platform}: {cc} is not LLVM {commit.take 12}, which the target pack was built with:\n{(v.stdout.splitOn "\n").headD ""}")
  let ld ← elfLinker llvm scratch
  let lib := dir / "lib"
  let clangInc := (dir.parent.getD ".") / "clang" / "include"
  unless ← (clangInc / "stddef.h").pathExists do
    throw (IO.userError s!"--platform {platform}: no clang headers in {clangInc} (tools/cross/build-linux-targets.sh builds them)")
  let mut packHash := tomlText
  for f in ["libc.a", "libclang_rt.builtins.a", "rcrt1.o", "crti.o", "crtn.o"] do
    let p := lib / f
    unless ← p.pathExists do throw (IO.userError s!"--platform {platform}: the target pack has no lib/{f}")
    packHash := packHash ++ f ++ " " ++ Hash.Fast.hexBytes (← IO.FS.readBinFile p) ++ "\n"
  let compileFlags := [s!"--target={triple}"] ++ get "cflags" ++
    ["-fPIE", "-fstack-protector-strong", "-nostdinc",
     "-isystem", clangInc.toString, "-isystem", (dir / "include").toString]
  return {
    platform, cc := cc.toString
    id := Hash.Fast.hexStr (s!"cross v1 {platform}\n" ++ v.stdout ++ packHash)
    compileFlags
    linkPre := compileFlags ++ ["-static-pie", "-fuse-ld=lld", s!"--ld-path={ld}", "-nostdlib",
      s!"-L{lib}", "-Wl,-z,relro,-z,now", (lib / "rcrt1.o").toString, (lib / "crti.o").toString]
    linkPost := [(lib / "libc.a").toString, (lib / "libclang_rt.builtins.a").toString,
      (lib / "crtn.o").toString] }

/-- What `--platform` cannot build: a reason, or none. `links` are the files to link. -/
def unsupported (links : List String) (asan : Bool := false) : Option String :=
  if asan then some "--asan needs the sanitizer runtimes of the machine; build natively"
  else match links.find? (fun l => !(l.endsWith ".c")) with
    | some l => some s!"{l} is compiled for this machine; --platform links only C sources (.c), which it compiles for the target"
    | none => none

/-- Header-free Linux. No pack lookup, startup objects or compiler support archive. -/
def linuxBare (platform : String) (scratch : FilePath) : IO Target := do
  if platform == "darwin-arm64" && platform == hostPlatform then
    let flags := ["-arch", "arm64", "-ffreestanding", "-nostdinc", "-fno-builtin",
      "-ffp-contract=off", "-DCLEVER_NO_HW"]
    return {
      platform, cc := "/usr/bin/clang", id := "cleverlibc-darwin-arm64",
      compileFlags := flags, linkPre := flags ++ ["-Wl,-dead_strip"], linkPost := [] }
  unless platforms.contains platform do throw (IO.userError s!"unsupported cleverlibc platform {platform}")
  let some llvm ← llvmDir | throw (IO.userError "set CLEVER_CROSS_LLVM to a clang/lld installation")
  let ld ← elfLinker llvm scratch
  let arch := if platform == "linux-arm64" then "aarch64" else "x86_64"
  let flags := [s!"--target={arch}-linux-gnu", "-ffreestanding", "-nostdinc", "-fno-builtin",
    "-fno-stack-protector", "-fPIE", "-ffunction-sections", "-fdata-sections",
    "-fno-unwind-tables", "-fno-asynchronous-unwind-tables", "-fno-math-errno",
    "-ffp-contract=off", "-DCLEVER_NO_HW"] ++
    (if arch == "aarch64" then ["-mno-outline-atomics"] else [])
  return {
    platform, cc := (llvm / "bin" / "clang").toString, id := "cleverlibc-" ++ arch,
    compileFlags := flags, linkPost := [],
    linkPre := flags ++ ["-nostdlib", "-nostartfiles", "-nodefaultlibs", "-static-pie",
      "-fuse-ld=lld", s!"--ld-path={ld}", "-Wl,--gc-sections,-z,noexecstack,-z,relro,-z,now,--no-dynamic-linker,-e,_start"] }

end Clever.Cross
