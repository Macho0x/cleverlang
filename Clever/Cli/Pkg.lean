import Clever.Driver
import Clever.Pkg.Load
import Clever.Pkg.Lock
import Clever.Proof.Prove
import Clever.Cli.Core
import Clever.Cli.LLVM
import Clever.Pkg.Build

/-!
# Clever.Cli.Pkg — `clever build`, `lock`, `fetch`, `update` (SPEC-v3 §8.3–§8.6)

Owner: `packages`.

    clever build [DIR] [-o OUT] [--target c|exe|wasm|wasm-c] [--dev|--release|--asan|--freestanding]
                 [--jobs N] [--package NAME] [--all] [--no-lock] [--no-cache] [--single-tu] [--tests]
                 [--platform linux-x86_64|linux-arm64|darwin-arm64]
                 [--llvm | --backend llvm] [--cgu N] [--keep-ll] | [--via-c | --backend c]
        a workspace (`[workspace] members`): every member, or the one `--package` names.
        A package with `[[bin]]` targets, a profile flag or `--target exe`: each executable,
        built by `Pkg.Build` (by direct LLVM and `cleverlibc`, in parallel codegen units,
        `--cgu N` of them, `--jobs N` at a time; the whole-build, Flow and object caches,
        `--no-cache` to bypass them; `--keep-ll` keeps the IR beside the executable), into
        OUT/<bin>. `--via-c` builds through C and the C compiler (split units; `--single-tu`
        for one), and so, unless `--llvm` is given, does what only C has: `[link]` objects,
        --asan, --freestanding, --dit, --single-tu, a profile with `debug`, a program with
        foreign functions or an `@sandbox(..)` policy, a machine without LLVM; the lock is checked first (`--no-lock` skips the lock
        but never the `caps` budgets). `--tests` (or `clever test-pkg`) builds every
        `[[test]]` and runs them in parallel, printing PASS/FAIL. `--target wasm` links the
        package's wasm32 C with clang. `--platform P` builds the executables for another
        machine into OUT/P/ (through C: static, from the toolchain's target pack, `Cross`).
        Otherwise, as before:
        build the package in DIR (default `.`): every file is a root and every file's
        `export`s are exports. Fails when the trust surface of the dependencies differs from
        DIR/clever.lock (§8.4), printing each difference. Writes OUT/<name>.c (or .wasm.c)
        and compiles each `[link] objects` C file of the build's packages to
        OUT/<package>-<stem>-<hash of its path>.o with $CLEVER_CC (else clang) and fixed flags,
        in the package's directory (`compileObjects`); OUT defaults to DIR/build.
    clever lock [DIR] [--accept]
        compare the surface with clever.lock (exit 1 when they differ); with --accept write
        it. The only command that writes the lock.
    clever fetch [DIR]
        copy every dependency into the store (`$CLEVER_CACHE/store`, else ~/.clever/store)
        under its content hash, checking a pinned `hash`; `git = .., rev = ..` sources are
        cloned with `git`. The only command that may use the network.
    clever update DEP --to PATH [--dir DIR] [--review] [--accept]
        the dependency DEP replaced by the package at PATH: print every change of the
        surface (signatures, contracts, laws and their status, externs, capabilities,
        intrinsics) and, with --review, re-prove the new version's laws with `clever prove`
        (the lock records a law with a proof clause as `claimed`, never `proven`: only the
        prover checks it; --accept is refused when a re-proof fails).
        --accept writes the lock and points DEP in DIR/clever.toml at PATH (with its hash).

Hermetic (§8.5): a build reads the package, its dependencies' directories or the store, and
the toolchain; of the environment only `CLEVER_CC`, `CLEVER_CACHE`, `HOME` (for the
default store) and `PATH`. The toolchain's identity (the compiler binary's hash, and the C
compiler's version and hash when `[link]` objects exist) is part of the lock.
-/

namespace Clever.Cli.Pkg

open System (FilePath)
open Clever.Pkg

def usage : List String :=
  ["clever build [DIR] [-o OUT] [--target c|exe|wasm|wasm-c] [--wasm-features=mvp|modern] [--dev|--release|--asan|--freestanding] [--dit] [--no-zeroize-secrets] [--sandbox] [--jobs N] [--package NAME] [--all] [--no-lock] [--no-cache] [--single-tu] [--tests] [--platform linux-x86_64|linux-arm64|darwin-arm64] [--llvm|--backend llvm] [--cgu N] [--cpu x86-64-v2|x86-64-v3|x86-64-v4] [--keep-ll] [--via-c|--backend c] [--tv=off|on|strict|log] [--no-tv]",
   "    executables are built by direct LLVM and cleverlibc; --via-c (--backend c) builds through C, as do [link] objects, --asan, --freestanding, --dit, --single-tu, foreign functions and @sandbox(..)",
   "clever test-pkg [DIR] [--dev|--release|--asan] [--jobs N] [--package NAME] [--via-c|--backend c]   (= clever build --tests)",
   "clever lock [DIR] [--accept]",
   "clever fetch [DIR]",
   "clever update DEP --to PATH [--dir DIR] [--review] [--accept]"]

/-- `sha256:<hex>` of a file, remembered while the file is the same one (`Build.sha256Once`). -/
def hashFile (p : FilePath) : IO String := do
  return "sha256:" ++ (← Build.sha256Once (← Build.cacheRoot) p)

/-- `CLEVER_CC` (when not empty), else `clang` on `PATH`. -/
def ccCmd : IO String := do return ((← IO.getEnv "CLEVER_CC").filter (· != "")).getD "clang"

/-- The binary a command name resolves to on `PATH`. -/
def which (cmd : String) : IO (Option FilePath) := do
  if cmd.contains '/' then return some cmd
  for d in ((← IO.getEnv "PATH").getD "").splitOn ":" do
    if d.isEmpty then continue
    let p : FilePath := (d : FilePath) / cmd
    if ← p.pathExists then return some p
  return none

/-- The toolchain lines of the lock. -/
def toolchain (pkgs : List PkgInfo) : IO (List (String × String)) := do
  let mut out : List (String × String) := [("clever", ← hashFile (← IO.appPath))]
  if pkgs.any (!·.manifest.objects.isEmpty) then
    let cc ← ccCmd
    let some bin ← which cc | throw (IO.userError s!"C compiler `{cc}` not found on PATH")
    let v ← IO.Process.output { cmd := cc, args := #["--version"] }
    let line := ((v.stdout.splitOn "\n").headD "").trimAscii.toString
    out := out ++ [("cc", s!"{← hashFile bin} {line}")]
  return out

/-- Checked Core of a package build with the laws of its dependencies (the surface). -/
def surfaceOf (src : String) : Except String (Resolved × Core.Program) := do
  let r ← (Pkg.resolve src { depLaws := true }).mapError (Pkg.relocate src)
  let ast ← (Driver.finishParse r.prog src).mapError (Pkg.relocate src)
  let core ← (Driver.checkAst ast).mapError (Pkg.relocate src)
  return (r, core)

/-- The capability budgets (`caps = [..]` in `[deps]`) of every manifest of the build, checked
against what each dependency uses (`Lock.capUses`). A capability can only be used by a
function that is passed it, so a package uses class `C` exactly when one of its own functions
takes `C` (or `Io`); `extern` and `unsafe` are checked over the dependency's whole closure (an
extern can do anything), except the standard library. -/
def checkBudgets (pkgs : List PkgInfo) (r : Resolved) (core : Core.Program) : IO Unit := do
  let uses := capUses r core
  let byName (n : String) : Option PkgInfo := pkgs.find? (·.name == n)
  let target (p : PkgInfo) (d : String) : String :=
    match p.depEntries.findSome? (fun e =>
        if e == d then some d else match e.splitOn "=" with
          | [a, b] => if a == d then some b else none
          | _ => none) with
    | some t => t
    | none => d
  let closure (start : String) : List String := Id.run do
    let mut seen : List String := []
    let mut todo := [start]
    for _ in [0:pkgs.length + 1] do
      match todo with
      | [] => break
      | n :: rest =>
        todo := rest
        if seen.contains n then continue
        seen := seen ++ [n]
        if let some p := byName n then
          todo := todo ++ p.manifest.deps.map (target p ·.name)
    return seen
  let mut errs : List String := []
  for p in pkgs do
    for d in p.manifest.deps do
      let some budget := d.caps | continue
      let k := target p d.name
      let shown := if pkgBase k == k then k else s!"{d.name} ({k})"
      for (pk, c, fn) in uses do
        -- a function of another package that `k` re-exports (`public import`) is part of
        -- what `k` offers: its classes count against `k`'s budget too
        -- (and so does what an importer reaches through a name it got that way: the
        -- methods and trait impls of a re-exported type, `T$m`, and each instance of a
        -- re-exported generic, `f<Net>`)
        let via? := if pk == k then none else r.reexported.find? fun (k', g) =>
          k' == k && (fn == g || fn.startsWith (g ++ "<") || fn.startsWith (g ++ "$"))
        -- a method of any type of a package `k` re-exports from: a value of the type can
        -- come from a re-exported function without the type being named (`mk(): Link`)
        let viaPkg := pk != k && fn.contains '$' && r.reexported.any fun (k', g) =>
          k' == k && (g.splitOn "::").head? == (fn.splitOn "::").head?
        let reexp := via?.isSome || viaPkg
        let governed := if c == "extern" || c == "unsafe" then
            (closure k).contains pk && pk != "std"
          else pk == k || reexp
        if governed && !budget.contains c then
          let what := if c == "extern" then s!"declares `extern fun {fn}`"
            else if c == "unsafe" then s!"uses unsafe code (`{fn}`)"
            else s!"uses capability `{c}` (`{fn}` takes it)"
          let via := if pk == k then "" else match via? with
            | some (_, g) => if g == fn then s!" (it re-exports `{fn}` of `{pk}`)" else s!" (`{fn}` comes with `{g}`, which it re-exports from `{pk}`)"
            | none => if viaPkg then s!" (a method of a type of `{pk}`, which it re-exports from)" else s!" through its dependency `{pk}`"
          errs := errs ++ [s!"capability budget: dependency `{shown}` of {if p.manifest.name.isSome then "package `" ++ p.name ++ "`" else "the workspace"} is declared with caps = [{", ".intercalate (budget.map (s!"\"{·}\""))}] in {← display (p.dir / manifestFile)}, but it {what}{via}; add \"{c}\" to its caps if that is intended"]
  let errs' := errs.eraseDups
  unless errs'.isEmpty do
    throw (IO.userError ("\n".intercalate errs'))

/-- The lock a package in `dir` would have now. -/
def computeLock (dir : FilePath) (override : List (String × FilePath) := []) :
    IO (LockFile × Manifest × List PkgInfo × String) := do
  let (src, m, pkgs) ← loadPackage dir override
  match surfaceOf src with
  | .error e => throw (IO.userError (Driver.formatError (← display dir) e))
  | .ok (r, core) =>
    checkBudgets pkgs r core
    return ({ toolchain := ← toolchain pkgs, deps := surface r core }, m, pkgs, src)

def lockPath (dir : FilePath) : FilePath := dir / "clever.lock"

def readLock (dir : FilePath) : IO (Option LockFile) := do
  let p := lockPath dir
  unless ← p.pathExists do return none
  match parseLock (← IO.FS.readFile p) with
  | .ok l => return some l
  | .error e => throw (IO.userError s!"{← display dir}/{e}")

def withErrors (act : IO UInt32) : IO UInt32 := do
  try act catch e => IO.eprintln s!"clever: {e}"; return 1

def cmdLock (dir : FilePath) (accept : Bool) : IO UInt32 := withErrors do
  let (new, _, _, _) ← computeLock dir
  if accept then
    IO.FS.writeFile (lockPath dir) new.render
    let n := new.deps.foldl (fun a (_, is) => a + is.length) 0
    IO.println s!"wrote {← display (lockPath dir)}: {new.deps.length} dependencies, {n} items"
    return 0
  match ← readLock dir with
  | none =>
    IO.print new.render
    IO.eprintln s!"clever lock: no {← display (lockPath dir)}; the surface above is what `clever lock --accept` records"
    return 1
  | some old =>
    let d := diff old new
    if d.isEmpty then IO.println s!"{← display (lockPath dir)} is up to date"; return 0
    for l in d do IO.println l
    return 1

/-- The object file of `o`, a `[link]` C file of package `pkg`: its stem, for people, and a hash
of the package's name and the file's whole path in it, so that no two files share one. -/
def objectName (pkg o : String) : String :=
  let stem := (o : FilePath).fileStem.getD "object"
  let h := (Hash.Fast.hexStr (pkg ++ "\x00" ++ o)).take 8
  s!"{pkg.replace "." "_"}-{stem}-{h}.o"

/-- The prerequisites in a make rule a C compiler wrote (`-MM`, `-MD`): `x.o: a.c b.h \\`. A
backslash before a space or `#` keeps it in the name; `$$` is a dollar. -/
def makeDeps (rule : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  let mut cs := rule.toList
  while !cs.isEmpty do
    match cs with
    | '\\' :: '\n' :: rest | '\\' :: '\r' :: '\n' :: rest => cs := ' ' :: rest
    | '\\' :: ' ' :: rest => cur := cur.push ' '; cs := rest
    | '\\' :: '#' :: rest => cur := cur.push '#'; cs := rest
    | '$' :: '$' :: rest => cur := cur.push '$'; cs := rest
    | c :: rest =>
      if c.isWhitespace then
        unless cur.isEmpty do out := out.push cur
        cur := ""
      else cur := cur.push c
      cs := rest
    | [] => break
  unless cur.isEmpty do out := out.push cur
  -- the target ends with the first `:`
  return match out.toList.span (!·.endsWith ":") with
    | (_, _ :: deps) => deps
    | (all, []) => all

/-- What a C compiler reads on its own, with these flags: the directories it finds `<x.h>` in and
the files it lists for an empty source (Apple's clang: the SDK's settings). -/
def systemIncludes (cc : String) (flags : Array String) : IO (List String × List String) := do
  let r ← IO.Process.output { cmd := cc, args := flags ++ #["-v", "-M", "-MT", "o", "-x", "c", "/dev/null"]
                              env := #[("LC_ALL", some "C")] }
  let real (f : String) : IO String := do
    try pure (← IO.FS.realPath f).toString catch _ => pure f
  let after := ((r.stderr.splitOn "#include <...> search starts here:").drop 1).headD ""
  let list := (after.splitOn "End of search list.").headD ""
  -- (`DIR (framework directory)` on macOS)
  let dirs := ((list.splitOn "\n").map fun l => ((l.splitOn " (framework").headD "").trimAscii.toString).filter (· != "")
  return (← dirs.mapM real, ← (makeDeps r.stdout).mapM real)

/-- Every file read for the C file `o` of package `p` (`deps`, from the compiler itself, so that
no way of writing an include escapes) must be one the package's content hash covers
(`linkFiles`) or the system's: otherwise a dependency pinned by its hash could change the code it
contributes. Files are compared by their real paths. -/
def checkIncludes (p : PkgInfo) (o : String) (hashed deps : List String)
    (system : List String × List String) : IO Unit := do
  let real (f : String) : IO String := do
    let q := if (f : FilePath).isAbsolute then (f : FilePath) else p.dir / f
    try pure (← IO.FS.realPath q).toString catch _ => pure q.toString
  let known ← hashed.mapM real
  for d in deps do
    let r ← real d
    unless known.contains r || system.2.contains r || system.1.any (fun s => r.startsWith (s ++ "/")) do
      throw (IO.userError s!"compiling {o} of package `{p.name}`: it includes `{d}`, which the package's content hash does not cover; include files of the package by name in quotes (`#include \"x.h\"`, not through a macro) and the system's headers as `<x.h>`")

/-- Compile the `[link]` objects of `pkgs` into `out` with fixed flags, in the package directory
(relative paths, so the object does not depend on where the package is). An object is taken from
the build cache (`linkobj/`) when the C compiler, the flags and the package's C files are the
same, and so are the system headers it read (by path, size and time). -/
def compileObjects (out : FilePath) (pkgs : List PkgInfo) (target : Option Cross.Target := none)
    (useCache : Bool := true) : IO (List FilePath) := do
  if pkgs.all (·.manifest.objects.isEmpty) then return []
  let root ← Build.cacheRoot
  let cc ← match target with | some t => pure t.cc | none => ccCmd
  let ccid := (← Build.ccId cc) ++ " " ++ ((target.map (·.id)).getD "")
  let outAbs ← IO.FS.realPath out
  let flags := (target.map (·.compileFlags.toArray)).getD #[] ++
    #["-O2", "-std=c11", "-ffreestanding", "-fno-ident"]
  let mut made : List FilePath := []
  let mut system : Option (List String × List String) := none
  for p in pkgs do
    if p.manifest.objects.isEmpty then continue
    let hashed ← linkFiles p.dir p.manifest
    let mut texts := ""
    for f in hashed do
      texts := texts ++ f ++ " " ++ Hash.Fast.hexBytes (← IO.FS.readBinFile (p.dir / f)) ++ "\n"
    for o in p.manifest.objects do
      let obj := outAbs / objectName p.name o
      let key := Hash.Fast.hexStr ("clever-linkobj v1\n" ++ ccid ++ "\n" ++
        " ".intercalate flags.toList ++ "\n" ++ o ++ "\n" ++ texts)
      let entry := Build.entryPath (root / "linkobj") key ".o"
      let stamps := Build.entryPath (root / "linkobj") key ".d"
      let fresh ← if !useCache then pure false else
        try
          if ← entry.pathExists then
            (((← IO.FS.readFile stamps).splitOn "\n").filter (· != "")).allM fun l => do
              return (← Build.fileStamp ((l.splitOn "|").headD "")) == l
          else pure false
        catch _ => pure false
      if fresh then Build.copyFile entry obj false
      else
        if system.isNone then system := some (← systemIncludes cc flags)
        IO.FS.withTempDir fun tmp => do
          let (dep, new) := (tmp / "o.d", tmp / "o.o")
          let r ← IO.Process.output { cmd := cc, cwd := some p.dir, args := flags ++
            #["-MD", "-MT", "o", "-MF", dep.toString, "-c", o, "-o", new.toString] }
          if r.exitCode != 0 then
            throw (IO.userError s!"compiling {o} of package `{p.name}`: {r.stderr}")
          let deps := makeDeps (← IO.FS.readFile dep)
          checkIncludes p o hashed deps (system.getD ([], []))
          Build.copyFile new obj false
          if useCache then
            try
              -- the headers outside the package (its own files are in the key)
              let lines ← (deps.filter fun (d : String) => (d : FilePath).isAbsolute).mapM
                fun (d : String) => Build.fileStamp d
              Build.writeAtomic stamps ("\n".intercalate lines).toUTF8
              Build.copyFile new entry false
            catch _ => pure ()
      made := made ++ [obj]
  return made

def cmdBuild (dir : FilePath) (out : Option String) (target : String) (noCache : Bool := false) :
    IO UInt32 := withErrors do
  let (new, m, pkgs, src) ← computeLock dir
  let some old ← readLock dir
    | throw (IO.userError s!"no {← display (lockPath dir)}: review the surface with `clever lock` and record it with `clever lock --accept`")
  let d := diff old new
  unless d.isEmpty do
    for l in d do IO.eprintln l
    IO.eprintln s!"clever build: the trust surface differs from {← display (lockPath dir)}; review it and run `clever lock --accept`"
    return 1
  let outDir : FilePath := (out.map (· : String → FilePath)).getD (dir / "build")
  IO.FS.createDirAll outDir
  let name := (m.name.getD "pkg").replace "." "_"
  let text ← match target with
    | "c" => pure (Driver.compileC src)
    | "wasm-c" => pure (Driver.compileWasmC src)
    | t => throw (IO.userError s!"clever build: unknown target {t} (c, wasm-c)")
  match text with
  | .error e => IO.eprintln (Driver.formatError (← display dir) (Pkg.relocate src e)); return 1
  | .ok c =>
    let f := outDir / (name ++ (if target == "c" then ".c" else ".wasm.c"))
    IO.FS.writeFile f c
    let objs ← compileObjects outDir pkgs (useCache := !noCache)
    let more := if objs.isEmpty then "" else s!" and {objs.length} object(s)"
    IO.println s!"built {m.name.getD ""}: {← display f}{more}"
    return 0


/-! ## `clever build` of executables, tests and workspaces -/

/-- The options of `clever build` beyond the legacy `-o` and `--target`. -/
structure BuildOpts where
  out : Option String := none
  target : Option String := none
  profile : Option String := none
  jobs : Nat := 0
  package : Option String := none
  all : Bool := false
  noLock : Bool := false
  noCache : Bool := false
  singleTU : Bool := false
  tests : Bool := false
  /-- `--no-zeroize-secrets` clears it (SPEC-v1 §9.7, `Backend.C.HostOpts.zeroize`). -/
  zeroize : Bool := true
  /-- `--dit` (`Backend.C.HostOpts.dit`). -/
  dit : Bool := false
  /-- `--sandbox`: every `[[bin]]` installs the kernel sandbox (`Backend.Sandbox`). -/
  sandbox : Bool := false
  /-- `--platform P`: the executables are for that machine (`Cross`), into OUT/P/. -/
  platform : Option String := none
  /-- `--llvm`, `--backend llvm`: direct LLVM, the default, and no other. -/
  llvm : Bool := false
  /-- `--via-c`, `--backend c`: through C and the C compiler. -/
  viaC : Bool := false
  /-- `--keep-ll`: keep the LLVM IR beside each executable. -/
  keepLL : Bool := false
  /-- `--cgu N`: the number of LLVM codegen units. -/
  cgu : Option Nat := none
  /-- `--cpu C`: the x86-64 level the programs need (`Backend.C.x86Cpus`). -/
  cpu : Option String := none
  /-- `--tv=MODE`, `--no-tv`: the translation validator's mode, over `$CLEVER_TV` and the
  profile's (`release` is `strict`). -/
  tv : Option String := none

/-- The option that asks for LLVM, if one does (`Opts.forcesLLVM`). -/
def BuildOpts.llvmFlag? (o : BuildOpts) : Option String :=
  if o.llvm then some "--llvm" else if o.keepLL then some "--keep-ll"
  else if o.cgu.isSome then some "--cgu" else if o.cpu.isSome then some "--cpu" else none

/-- Is this the legacy `clever build` (one C file of the package, SPEC-v3 §8.3)? -/
def BuildOpts.legacy (o : BuildOpts) (m : Manifest) : Bool :=
  o.target == some "c" || o.target == some "wasm-c" ||
    (o.target.isNone && o.profile.isNone && m.bins.isEmpty && !o.tests && o.platform.isNone &&
      o.llvmFlag?.isNone)

/-- The lock check of an executable build, remembered: the lock and budgets are a function
of the package sources, the manifests, the lock file, the compiler and (with `[link]`
objects) the C compiler, so the check is skipped when all of those are as they were when it
last passed. Returns the packages of the build. -/
def checkLockCached (dir : FilePath) (noCache requireLock : Bool) : IO (List PkgInfo) := do
  let root ← Build.cacheRoot
  let (src, _, pkgs) ← loadPackage dir
  -- without the lock, only the capability budgets are checked, and only when some are declared
  if !requireLock && !pkgs.any (·.manifest.deps.any (·.caps.isSome)) then return pkgs
  let mut man := ""
  for p in pkgs do
    man := man ++ p.name ++ " " ++ (← IO.FS.readFile (p.dir / manifestFile)) ++ "\n"
    for o in ← linkFiles p.dir p.manifest do
      man := man ++ o ++ " " ++ Hash.Fast.hexBytes (← IO.FS.readBinFile (p.dir / o)) ++ "\n"
  let lockText ← if ← (lockPath dir).pathExists then IO.FS.readFile (lockPath dir) else pure ""
  let cc ← if pkgs.any (!·.manifest.objects.isEmpty) then Build.ccId (← ccCmd) else pure ""
  let key := Hash.Fast.hexStr (s!"clever-lock-ok v1 lock={requireLock}\n" ++ (← Build.compilerId root) ++ "\n" ++ cc ++ "\n" ++
    Hash.Fast.hexStr src ++ "\n" ++ Hash.Fast.hexStr man ++ "\n" ++ Hash.Fast.hexStr lockText)
  let marker := Build.entryPath (root / "lockok") key ""
  if !noCache && (← marker.pathExists) then return pkgs
  -- `computeLock` checks the capability budgets
  let (new, _, _, _) ← computeLock dir
  if requireLock then
    let some old ← readLock dir
      | throw (IO.userError s!"no {← display (lockPath dir)}: review the surface with `clever lock` and record it with `clever lock --accept` (or build with --no-lock)")
    let d := diff old new
    unless d.isEmpty do
      throw (IO.userError ("\n".intercalate d ++ s!"\nclever build: the trust surface differs from {← display (lockPath dir)}; review it and run `clever lock --accept`"))
  unless noCache do
    try Build.writeAtomic marker "ok".toUTF8 catch _ => pure ()
  return pkgs

/-- The profile of a build: built in, with the manifest's `[profile.NAME]` overrides. -/
def profileFor (m : Manifest) (name : String) : IO Build.Profile := do
  let some p := Build.builtinProfile name
    | throw (IO.userError s!"unknown profile `{name}` (dev, release, asan, freestanding)")
  match Build.withOverrides p ((m.profiles.lookup name).getD []) with
  | .ok p => return p
  | .error e => throw (IO.userError e)

/-- The LLVM backend for the executables of a package (`Cli.LLVM.native`), or none when they are
built through C: by `--via-c`, for what only C has, or (said once) without LLVM installed. -/
def nativeFor (m : Manifest) (o : BuildOpts) (prof : Build.Profile) (hasObjects : Bool) :
    IO (Option Build.Native) := do
  if o.viaC then return none
  let on (b : Bool) (n : String) := if b then [n] else []
  let needsC := on hasObjects "[link] objects" ++ on (prof.name == "asan") "--asan" ++
    on prof.freestanding "--freestanding" ++ on o.dit "--dit" ++ on o.singleTU "--single-tu" ++
    on (prof.debug && prof.name != "asan") s!"[profile.{prof.name}] debug"
  if let some flag := o.llvmFlag? then
    unless needsC.isEmpty do throw (IO.userError ((Cli.llvmConflict flag needsC).drop "clever: ".length).toString)
  unless needsC.isEmpty do return none
  let platform := o.platform.getD Cross.hostPlatform
  if let some e := Backend.C.cpuError? o.cpu platform then throw (IO.userError e)
  if o.llvmFlag?.isNone then
    if let some why ← Cli.LLVM.missing? platform then
      Build.noteC s!"package `{m.name.getD "pkg"}`" why
      return none
  else unless Cli.LLVM.platforms.contains platform do
    throw (IO.userError s!"--platform {platform}: LLVM builds executables for {", ".intercalate Cli.LLVM.platforms} here")
  -- a level the manifest sets holds; `dev` is `-O0` here, where the C backend takes `-O1`
  let given := ((m.profiles.lookup prof.name).getD []).any (·.1 == "opt-level")
  let level : Cli.LLVM.Level := if prof.name == "dev" && !given then .ofProfile (some "dev")
    else { opt := prof.opt, lto := prof.lto, strip := prof.name == "release" }
  some <$> Cli.LLVM.native level o.cgu o.llvmFlag?.isSome o.keepLL platform

/-- Build the executables (or, with `tests`, the tests) of the package in `dir`; with
`tests`, run them in parallel and report each. -/
def buildTargets (dir : FilePath) (m : Manifest) (o : BuildOpts) : IO UInt32 := do
  let name := m.name.getD "pkg"
  let pkgs ← checkLockCached dir o.noCache (!o.noLock)
  let profName := o.profile.getD "dev"
  let prof ← profileFor m profName
  let hasClvr ← (dir / "main.clvr").pathExists
  let hasClv ← (dir / "main.clv").pathExists
  let src ← srcMode dir
  let hasSrc ← (do if src then (dir / "src" / "main.clvr").pathExists else pure false)
  let hasSrcClv ← (do if src then (dir / "src" / "main.clv").pathExists else pure false)
  let defaultBin : List Target :=
    if hasSrc then [{ name := name.replace "." "_", entry := "src/main.clvr" }]
    else if hasSrcClv then [{ name := name.replace "." "_", entry := "src/main.clv" }]
    else if hasClvr then [{ name := name.replace "." "_", entry := "main.clvr" }]
    else if hasClv then [{ name := name.replace "." "_", entry := "main.clv" }]
    else []
  let targets := if o.tests then m.tests else if m.bins.isEmpty then defaultBin else m.bins
  if targets.isEmpty then
    if o.tests then
      IO.println s!"package `{name}`: no [[test]] targets"
      return 0
    throw (IO.userError s!"package `{name}` has no [[bin]] targets and no main.clvr")
  -- `--platform P`: built for that machine, into OUT/P (never over this machine's executables)
  let target ← match o.platform with
    | none => pure none
    | some pl =>
      if o.tests then throw (IO.userError s!"--platform {pl}: tests run on this machine; build them natively, or copy OUT/{pl}/<test> there")
      if prof.name == "asan" || prof.freestanding then
        throw (IO.userError s!"--platform {pl}: not with the {prof.name} profile")
      pure (some pl)
  let native ← nativeFor m o prof (pkgs.any (!·.manifest.objects.isEmpty))
  let target ← match target with
    | some pl => if native.isSome then pure none else some <$> Cross.load pl (← Build.cacheRoot)
    | none => pure none
  let outDir : FilePath := (o.out.map (· : String → FilePath)).getD (dir / "build")
  let outDir := match o.platform with | some pl => outDir / pl | none => outDir
  IO.FS.createDirAll outDir
  let outReal ← IO.FS.realPath outDir
  let objects ← compileObjects outDir pkgs target (!o.noCache)
  let mut built : List (String × FilePath) := []
  for t in targets do
    let entry := dir / t.entry
    unless ← entry.pathExists do
      throw (IO.userError s!"{← display (dir / manifestFile)}: the entry `{t.entry}` of `{t.name}` does not exist")
    let src ← Pkg.loadSource entry.toString
    let tv ← match o.tv with
      | some t => pure (some t)
      | none => IO.getEnv "CLEVER_TV"
    let prof := if tv.isSome then { prof with tv := none } else prof
    let tvMode := tv.getD "on"
    let opts : Flow.Optimize.Options := { validate := tvMode != "off", tvStrict := tvMode == "strict", tvLog := tvMode == "log" }
    let isObj := prof.freestanding
    let out := outReal / (if isObj then t.name ++ ".o" else t.name)
    let rq : Build.Request := {
      name := t.name, src := src, out := out, kind := if isObj then .object else .exe,
      profile := prof, jobs := o.jobs, useCache := !o.noCache, split := !o.singleTU,
      opts := opts, host := { freestanding := isObj, zeroize := o.zeroize, dit := o.dit, x86Level := Backend.C.x86LevelOf o.cpu,
                              sandbox := !isObj && (o.sandbox || t.sandbox) },
      links := if isObj then [] else objects,
      -- the built-in `dev` level by LLVM (`llc -O0`): no Flow optimizer and no scheduler either,
      -- only lowering and `Legalize`, which keep every check. A manifest that raises its level
      -- or requires `@noabort` (discharged by the optimizer) gets the full pipeline
      optimize := !(native.isSome && prof.name == "dev" && prof.opt == "-O1" && !prof.noabort &&
        !prof.freestanding),
      extraKey := s!"clever build {name} {t.name} {t.entry}", platform := o.platform, native }
    let r ← try Build.build rq catch e =>
      throw (IO.userError (Driver.formatError (← display entry) (Pkg.relocate src (toString e))))
    IO.println (r.summary t.name prof.name (← display out))
    built := built ++ [(t.name, out)]
  unless o.tests do return 0
  -- run every test, in parallel
  let jobs ← if o.jobs == 0 then Build.cpuCount else pure o.jobs
  let rs ← Build.pool jobs built.toArray fun (n, exe) => do
    let t0 ← IO.monoNanosNow
    let r ← IO.Process.output { cmd := exe.toString, cwd := some dir }
    pure (n, r.exitCode, r.stdout ++ r.stderr, ((← IO.monoNanosNow) - t0) / 1000000)
  let mut failed := 0
  for (n, code, outp, ms) in rs do
    if code == 0 then IO.println s!"PASS {n} ({ms} ms)"
    else
      failed := failed + 1
      IO.println s!"FAIL {n} (exit {code}, {ms} ms)"
      for l in (outp.splitOn "\n").reverse.take 20 |>.reverse do
        unless l.isEmpty do IO.println s!"  | {l}"
  IO.println s!"tests: {rs.size - failed} passed, {failed} failed"
  return (if failed == 0 then 0 else 1)

/-- `--target wasm`: the package's wasm32 C (`clever build --target wasm-c`) linked by clang. -/
def buildWasm (dir : FilePath) (out : Option String) : IO UInt32 := do
  let (src, m, _) ← loadPackage dir
  let name := (m.name.getD "pkg").replace "." "_"
  let outDir : FilePath := (out.map (· : String → FilePath)).getD (dir / "build")
  IO.FS.createDirAll outDir
  match Driver.compileWasmC src with
  | .error e => IO.eprintln (Driver.formatError (← display dir) (Pkg.relocate src e)); return 1
  | .ok csrc =>
    let cc := ((← IO.getEnv "CLEVER_CC").filter (· != "")).getD "clang"
    let cfile := outDir / (name ++ ".wasm.c")
    IO.FS.writeFile cfile csrc
    let wasm := outDir / (name ++ ".wasm")
    let args := Driver.wasmCFlags ++ (← Driver.wasmFeatureFlags) ++ Driver.wasmCExtraFlags csrc ++ Driver.wasmCOptFlags ++
      ["-x", "c", cfile.toString, "-o", wasm.toString]
    let r ← IO.Process.output { cmd := cc, args := args.toArray }
    if r.exitCode != 0 then
      IO.eprintln s!"clever build --target wasm: {cc} failed (exit {r.exitCode}):\n{r.stderr}"
      return 2
    IO.println s!"built {m.name.getD ""}: {← display wasm}"
    return 0

/-- The member directories of a workspace manifest selected by `--package` (all of them by
default, and with `--all`). -/
def selectMembers (dir : FilePath) (m : Manifest) (pkg : Option String) : IO (List (String × FilePath)) := do
  let mut out : List (String × FilePath) := []
  for mem in m.members do
    let d := dir / mem
    let mm ← readManifest d
    let n := mm.name.getD ((d.fileName).getD mem)
    out := out ++ [(n, d)]
  match pkg with
  | none => return out
  | some p =>
    let sel := out.filter fun (n, d) => n == p || d.fileName == some p
    if sel.isEmpty then
      throw (IO.userError s!"--package {p}: no member of the workspace in {← display dir} is named `{p}` (members: {", ".intercalate (out.map (·.1))})")
    return sel

/-- `clever build` (see `usage`). -/
partial def cmdBuildWith (dir : FilePath) (o : BuildOpts) : IO UInt32 := withErrors do
  let m ← readManifest dir
  if m.workspace && !m.members.isEmpty then
    let mut code : UInt32 := 0
    let mems ← selectMembers dir m o.package
    for (n, d) in mems do
      let out := o.out.map fun x => ((x : FilePath) / (n.replace "." "_")).toString
      let c ← cmdBuildWith d { o with out, package := none }
      if c != 0 then code := c
    if m.name.isSome && o.package.isNone then
      -- the workspace root is also a package
      let c ← if o.legacy m then cmdBuild dir o.out (o.target.getD "c") o.noCache else buildTargets dir m o
      if c != 0 then code := c
    return code
  if o.target == some "wasm" then return ← buildWasm dir o.out
  if o.target.isSome && !["c", "wasm-c", "exe"].contains (o.target.getD "") then
    throw (IO.userError s!"clever build: unknown target {o.target.getD ""} (c, exe, wasm, wasm-c)")
  if o.legacy m then return ← cmdBuild dir o.out (o.target.getD "c") o.noCache
  buildTargets dir m o

/-- Copy a package's manifest and sources into the store. -/
def storePackage (src : FilePath) (h : String) : IO FilePath := do
  let dst ← storeDir h
  IO.FS.createDirAll dst
  for n in ← packageFiles src do
    if let some d := (dst / n).parent then IO.FS.createDirAll d
    IO.FS.writeBinFile (dst / n) (← IO.FS.readBinFile (src / n))
  let got ← contentHash dst
  unless got == h do throw (IO.userError s!"store entry {dst} has hash {got}, expected {h}")
  return dst

/-- Clone `url` with git into a new directory, at `rev` when there is one. Both come from a
manifest, perhaps a dependency's: neither may be read as an option of git's, and `rev` names a
commit (a hash, a tag, or a branch of the remote), never a path. -/
def gitFetch (dep url : String) (rev : Option String) : IO FilePath := do
  let refuse (key v : String) : IO Unit := do
    if v.startsWith "-" then
      throw (IO.userError s!"dependency `{dep}`: {key} = \"{v}\" begins with `-`, which git would read as an option")
    if v.trimAscii.isEmpty then throw (IO.userError s!"dependency `{dep}`: {key} is empty")
  refuse "git" url
  if let some r := rev then refuse "rev" r
  let git (args : Array String) : IO IO.Process.Output := IO.Process.output { cmd := "git", args }
  let tmp ← IO.FS.createTempDir
  let c ← git #["clone", "--quiet", "--", url, tmp.toString]
  if c.exitCode != 0 then throw (IO.userError s!"git clone {url}: {c.stderr}")
  if let some rev := rev then
    -- a branch of the remote other than its default one is only `origin/<rev>` in the clone
    let mut r ← git #["-C", tmp.toString, "checkout", "--quiet", "--detach", rev ++ "^{commit}"]
    if r.exitCode != 0 then
      let r2 ← git #["-C", tmp.toString, "checkout", "--quiet", "--detach",
        "refs/remotes/origin/" ++ rev ++ "^{commit}"]
      if r2.exitCode == 0 then r := r2
    if r.exitCode != 0 then throw (IO.userError s!"git checkout {rev}: {r.stderr}")
  return tmp

def cmdFetch (dir : FilePath) : IO UInt32 := withErrors do
  let m ← readManifest dir
  let mut queue : List (FilePath × Dep) := m.deps.map (dir, ·)
  let mut seen : List String := []
  while !queue.isEmpty do
    let (from_, d) := queue.head!
    queue := queue.tail
    if seen.contains d.name then continue
    seen := seen ++ [d.name]
    let pdir ← match d.path, d.git with
      | some p, _ => pure (from_ / p)
      | none, some url => gitFetch d.name url d.rev
      | none, none =>
        if d.url.isSome then throw (IO.userError s!"dependency `{d.name}`: a tarball `url` is fetched by clever-pkg: run `clever pkg fetch` (or `clever-pkg fetch`), then this command again")
        -- only a hash: it must already be in the store
        let s ← storeDir (d.hash.getD "")
        unless ← (s / manifestFile).pathExists do
          throw (IO.userError s!"dependency `{d.name}` ({d.hash.getD ""}) has no source to fetch from and is not in the store")
        pure s
    let h ← contentHash pdir
    if let some want := d.hash then
      unless want == h do throw (IO.userError s!"dependency `{d.name}`: fetched content has hash {h}, the manifest pins {want}")
    let dst ← storePackage pdir h
    IO.println s!"fetched {d.name} {h}"
    let dm ← readManifest dst
    queue := queue ++ dm.deps.map (pdir, ·)
    let _ := dst
  return 0

/-- Point dependency `dep` of the manifest text at `path` with `hash`. -/
def rewriteDep (text dep path hash : String) : Except String String := do
  let lines := text.splitOn "\n"
  let mut inDeps := false
  let mut out : Array String := #[]
  let mut done := false
  for l in lines do
    let t := l.trimAscii.toString
    if t.startsWith "[" then inDeps := t == "[deps]"
    if inDeps && !done && (t.startsWith (dep ++ " ") || t.startsWith (dep ++ "=") ||
        t.startsWith ("\"" ++ dep ++ "\"")) then
      let key := if dep.contains '.' then "\"" ++ dep ++ "\"" else dep
      out := out.push s!"{key} = {"{"} path = \"{path}\", hash = \"{hash}\" }"
      done := true
    else out := out.push l
  unless done do throw s!"clever.toml has no dependency `{dep}` in [deps]"
  return "\n".intercalate out.toList

/-- The relative path from directory `base` to `target` (both absolute). -/
def relPath (base target : FilePath) : String := Id.run do
  let bs := base.components.filter (· != "")
  let ts := target.components.filter (· != "")
  let mut i := 0
  while i < bs.length && i < ts.length && bs[i]! == ts[i]! do i := i + 1
  let ups := List.replicate (bs.length - i) ".."
  let rest := ts.drop i
  let parts := ups ++ rest
  return if parts.isEmpty then "." else "/".intercalate parts

def cmdUpdate (dir : FilePath) (dep : String) (to : FilePath) (review accept : Bool) :
    IO UInt32 := withErrors do
  let some old ← readLock dir
    | throw (IO.userError s!"no {← display (lockPath dir)}: run `clever lock --accept` first")
  let toReal ← IO.FS.realPath to
  let (new, m, pkgs, _) ← computeLock dir [(dep, toReal)]
  unless m.deps.any (·.name == dep) || pkgs.any (·.name == dep) do
    throw (IO.userError s!"`{dep}` is not a dependency of package `{m.name.getD ""}`")
  IO.println s!"update {dep} -> {← display to}"
  let d := (diff old new).filter fun l => l.startsWith (dep ++ ":") || l.startsWith "toolchain:"
  if d.isEmpty then IO.println "  no change to what this package uses"
  for l in d do IO.println s!"  {l}"
  let mut ok := true
  if review then
    -- the laws of the new version are re-proven here, not trusted from its publisher
    IO.println s!"re-proving the laws of {dep} (clever prove):"
    let some p := pkgs.find? (·.name == dep) | throw (IO.userError s!"`{dep}` was not loaded")
    let cacheDir ← IO.FS.createTempDir
    for f in p.files do
      let src ← Pkg.loadSource f.toString
      match Driver.frontend src with
      | .error e => IO.println s!"  {← display f}: does not check: {Driver.formatError (← display f) e}"; ok := false
      | .ok core =>
        if core.laws.isEmpty && !(core.funcs.any (·.ensures.any (·.proof.isSome))) then continue
        let (_, entries, _) ← Proof.checkLaws core cacheDir true
        for e in entries do
          IO.println s!"  {e.status}  {e.name}  ({← display f})"
          if e.status == "failed" then ok := false
  if accept then
    if !ok then throw (IO.userError "not accepted: a law of the new version failed")
    let h ← contentHash toReal
    let mpath := dir / manifestFile
    match rewriteDep (← IO.FS.readFile mpath) dep (relPath (← IO.FS.realPath dir) toReal) h with
    | .error e => throw (IO.userError e)
    | .ok t => IO.FS.writeFile mpath t
    IO.FS.writeFile (lockPath dir) new.render
    IO.println s!"accepted: {← display mpath} points `{dep}` at {← display to} ({h}); {← display (lockPath dir)} written"
  else
    IO.println "lock unchanged (--accept records it)"
  return (if ok then 0 else 4)

/-- Parse the arguments of `clever build` / `clever test-pkg`. -/
def buildArgs (rest : List String) (tests : Bool) : Option (IO UInt32) :=
  let flag (f : String) (xs : List String) := (xs.contains f, xs.filter (· != f))
  let (out, rest) := Cli.Core.takeOpt "-o" rest
  let (t, rest) := Cli.Core.takeOpt "--target" rest
  let (jobs, rest) := Cli.Core.takeOpt "--jobs" rest
  let (pkg, rest) := Cli.Core.takeOpt "--package" rest
  let (dev, rest) := flag "--dev" rest
  let (rel, rest) := flag "--release" rest
  let (asan, rest) := flag "--asan" rest
  let (fs, rest) := flag "--freestanding" rest
  let (all, rest) := flag "--all" rest
  let (noLock, rest) := flag "--no-lock" rest
  let (noCache, rest) := flag "--no-cache" rest
  let (single, rest) := flag "--single-tu" rest
  let (tst, rest) := flag "--tests" rest
  let (noZ, rest) := flag "--no-zeroize-secrets" rest
  let (dit, rest) := flag "--dit" rest
  let (sbx, rest) := flag "--sandbox" rest
  let (platform, rest) := Cli.Core.takeOpt "--platform" rest
  let (llvm, rest) := flag "--llvm" rest
  let (viaC, rest) := flag "--via-c" rest
  let (keepLL, rest) := flag "--keep-ll" rest
  let (noTv, rest) := flag "--no-tv" rest
  let tvArg := rest.findSome? fun a => if a.startsWith "--tv=" then some (a.drop 5).toString else none
  let rest := rest.filter (!·.startsWith "--tv=")
  let tv := if noTv then some "off" else tvArg
  let rest := rest.flatMap fun a =>
    if a.startsWith "--backend=" then ["--backend", (a.drop 10).toString]
    else if a.startsWith "--cgu=" then ["--cgu", (a.drop 6).toString] else [a]
  let (backend, rest) := Cli.Core.takeOpt "--backend" rest
  let (cgu, rest) := Cli.Core.takeOpt "--cgu" rest
  let (cpu, rest) := Cli.Core.takeOpt "--cpu" rest
  let (llvm, viaC) := (llvm || backend == some "llvm", viaC || backend == some "c")
  let profs := (if dev then ["dev"] else []) ++ (if rel then ["release"] else []) ++
    (if asan then ["asan"] else []) ++ (if fs then ["freestanding"] else [])
  if tv.any (!["off", "on", "strict", "log"].contains ·) then
    some (do IO.eprintln s!"clever build: --tv={tv.getD ""}: expected off, on, strict or log"; return 2) else
  if profs.length > 1 then some (do IO.eprintln "clever build: give one of --dev, --release, --asan, --freestanding"; return 2) else
  if platform.isSome && (t.isSome && t != some "exe") then
    some (do IO.eprintln s!"clever build: --platform builds executables (--target exe), not --target {t.getD ""}"; return 2) else
  if backend.any (!["llvm", "c"].contains ·) then
    some (do IO.eprintln s!"clever build: --backend {backend.getD ""}: expected llvm or c"; return 2) else
  if cgu.any fun n => (n.toNat?.getD 0) == 0 then
    some (do IO.eprintln "clever build: --cgu takes a positive number"; return 2) else
  if viaC && cpu.isSome then
    some (do IO.eprintln "clever build: --cpu is of the LLVM backend; with --via-c set the C compiler's flags"; return 2) else
  if cpu.isSome && (t.isSome && t != some "exe") then
    some (do IO.eprintln "clever build: --cpu is an option of executables (--target exe)"; return 2) else
  if viaC && (llvm || keepLL || cgu.isSome) then
    some (do IO.eprintln s!"clever build: choose one backend (--via-c or {if llvm then "--llvm" else if keepLL then "--keep-ll" else "--cgu"})"; return 2) else
  if (llvm || keepLL || cgu.isSome) && (t.isSome && t != some "exe") then
    some (do IO.eprintln s!"clever build: the LLVM backend builds executables (--target exe), not --target {t.getD ""}"; return 2) else
  let o : BuildOpts := { out, target := t, profile := profs.head?, jobs := (jobs.bind (·.toNat?)).getD 0,
                         package := pkg, all, noLock, noCache, singleTU := single, tests := tests || tst,
                         zeroize := !noZ, dit, sandbox := sbx, platform, llvm, viaC, keepLL,
                         cgu := cgu.bind (·.toNat?), cpu, tv }
  match rest with
  | [] => some (cmdBuildWith "." o)
  | [d] => some (cmdBuildWith d o)
  | _ => none

/-- Run `act` on the package in `dir`, or on each selected member of the workspace there. -/
partial def forMembers (dir : FilePath) (pkg : Option String) (act : FilePath → IO UInt32) : IO UInt32 := withErrors do
  let m ← readManifest dir
  if m.workspace && !m.members.isEmpty then
    let mut code : UInt32 := 0
    for (n, d) in ← selectMembers dir m pkg do
      IO.println s!"== {n}"
      let c ← act d
      if c != 0 then code := c
    return code
  act dir

def dispatch (argv : List String) : Option (IO UInt32) :=
  let flag (f : String) (xs : List String) := (xs.contains f, xs.filter (· != f))
  match argv with
  | "build" :: rest => buildArgs rest false
  | "test-pkg" :: rest => buildArgs rest true
  | "lock" :: rest =>
    let (acc, rest) := flag "--accept" rest
    let (pkg, rest) := Cli.Core.takeOpt "--package" rest
    match rest with
    | [] => some (forMembers "." pkg (cmdLock · acc))
    | [d] => some (forMembers d pkg (cmdLock · acc))
    | _ => none
  | "fetch" :: rest =>
    let (pkg, rest) := Cli.Core.takeOpt "--package" rest
    match rest with
    | [] => some (forMembers "." pkg cmdFetch)
    | [d] => some (forMembers d pkg cmdFetch)
    | _ => none
  | "update" :: rest =>
    let (to, rest) := Cli.Core.takeOpt "--to" rest
    let (dir, rest) := Cli.Core.takeOpt "--dir" rest
    let (review, rest) := flag "--review" rest
    let (accept, rest) := flag "--accept" rest
    match rest, to with
    | [dep], some p => some (cmdUpdate (dir.getD ".") dep p review accept)
    | _, _ => none
  | _ => none

end Clever.Cli.Pkg
