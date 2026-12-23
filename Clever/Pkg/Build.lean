import Clever.Driver
import Clever.Build.FrontCache
import Clever.Flow.Cache
import Clever.Build.AstCache
import Clever.Hash.Fast
import Clever.Proof.Cache
import Clever.Cli.Runtime
import Clever.Cross

/-!
# Clever.Pkg.Build — the incremental, content-addressed native build

Owner: `packages`. `clever build` (executables, tests, `--target exe`) and `clever c F --exe
--split-units` build through here. Three caches, all content-addressed, under
`$CLEVER_BUILD_CACHE`, else `$CLEVER_CACHE/build`, else `~/.clever/build` (`~/.clever/store`
stays the store of fetched packages):

1. **Whole build** (`out/<key>/`): the key covers the compiler binary, the C compiler (or the
   LLVM tools, `Native.id`), the
   profile and its flags, the target, every source file of the build (the combined source),
   the lock, the options, the proofs used and the extra C files linked. A hit copies the
   artifact to the output and stops: no front end, no optimizer, no C compiler. The artifact is
   kept under a key that covers the source by its tokens (`tokenHash?`), so an edit of comments
   or spacing hits too; the key of the exact source names that entry (`same`), so a build with
   no edit at all does not even lex.
2. **Flow functions** (`flow/`): per function, the optimized Flow of
   `Optimize.optimizeFunc`, keyed by the function, everything it may inline or ask about,
   the options and the compiler (`Clever/Flow/Cache.lean`).
3. **Objects** (`obj/`): per split C unit (`Backend.C.emitCSplitWith`), the object file,
   keyed by the unit's text, the shared header, the C compiler's identity and the flags.
   Missing objects are compiled in parallel, `--jobs N` at a time (default: the CPU count).

An executable is made by direct LLVM and `cleverlibc` when the request says so (`Request.native`,
the default of `clever build`): caches 1 and 2 are the same, and the objects of the codegen units
are in `llvm-obj/` (`Cli.LLVM.link`).

Every entry is written to a temporary name and renamed into place, so an interrupted build
leaves no partial entry. `--no-cache` reads and writes none of them.

Profiles are built in and declarative (no build scripts): `dev` (`-O1`; by direct LLVM `llc -O0`
with no Flow optimizer or scheduler), `release` (`-O3`,
ThinLTO with clang, the translation validator strict, `@noabort` obligations required when
`require-noabort` is set), `asan` (`-O1 -g` with AddressSanitizer and
UndefinedBehaviorSanitizer, any finding fatal), `freestanding` (`-ffreestanding -nostdlib
-fno-builtin`, a relocatable object checked for zero undefined symbols). `[profile.NAME]` in
`clever.toml` may set `opt-level`, `lto`, `debug`, `tv` and `require-noabort`, nothing else.
-/

namespace Clever.Pkg.Build

open System (FilePath)

/-! ## Profiles -/

structure Profile where
  name : String := "dev"
  opt : String := "-O1"
  /-- More C compiler flags, from the fixed set of the built-in profiles. -/
  cflags : List String := []
  ldflags : List String := []
  lto : Bool := false
  debug : Bool := false
  /-- The translation validator's mode, when the profile sets one (`strict` in release). -/
  tv : Option String := none
  noabort : Bool := false
  freestanding : Bool := false
  deriving Repr, Inhabited

def asanProfile : Profile :=
  { name := "asan", opt := "-O1", debug := true,
    cflags := ["-fno-omit-frame-pointer", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"],
    ldflags := ["-fsanitize=address,undefined"] }

def freestandingProfile : Profile :=
  { name := "freestanding", opt := "-O2", freestanding := true,
    cflags := ["-ffreestanding", "-fno-builtin"] }

def builtinProfile : String → Option Profile
  | "dev" => some { name := "dev", opt := "-O1" }
  | "release" => some { name := "release", opt := "-O3", lto := true, tv := some "strict" }
  | "asan" => some asanProfile
  | "freestanding" => some freestandingProfile
  | _ => none

/-- A profile with the overrides of `[profile.NAME]` (`Manifest.profiles`). -/
def withOverrides (p : Profile) (kvs : List (String × String)) : Except String Profile := do
  let mut p := p
  for (k, v) in kvs do
    match k with
    | "opt-level" =>
      unless ["0", "1", "2", "3", "s", "z"].contains v do
        throw s!"[profile.{p.name}] opt-level must be 0, 1, 2, 3, s or z"
      p := { p with opt := "-O" ++ v }
    | "lto" => p := { p with lto := v == "true" }
    | "debug" => p := { p with debug := v == "true" }
    | "tv" =>
      unless ["off", "on", "strict", "log"].contains v do
        throw s!"[profile.{p.name}] tv must be off, on, strict or log"
      p := { p with tv := some v }
    | "require-noabort" => p := { p with noabort := v == "true" }
    | _ => throw s!"[profile.{p.name}] unknown key `{k}` (opt-level, lto, debug, tv, require-noabort)"
  return p

def Profile.compileFlags (p : Profile) (lto : Bool) : List String :=
  ["-std=c11", "-w", p.opt] ++ (if p.debug then ["-g"] else []) ++ p.cflags ++
    (if lto then ["-flto=thin"] else [])

/-! ## Cache locations and toolchain identity -/

def cacheRoot : IO FilePath := do
  if let some c ← IO.getEnv "CLEVER_BUILD_CACHE" then
    if !c.isEmpty then return (c : FilePath)
  -- (an empty value is an unset one: as a path it is the working directory, whose files may be
  -- somebody else's)
  if let some c ← IO.getEnv "CLEVER_CACHE" then
    if !c.isEmpty then return (c : FilePath) / "build"
  let home := (← IO.getEnv "HOME").getD "."
  return (home : FilePath) / ".clever" / "build"

/-- `dir/<first two digits>/<key><ext>`. -/
def entryPath (dir : FilePath) (key ext : String) : FilePath :=
  dir / (key.take 2).toString / (key ++ ext)

def tmpSuffix : IO String := do
  return s!".tmp{← IO.Process.getPID}-{← IO.monoNanosNow}"

/-- Write `bytes` to `p` through a temporary file and a rename. -/
def writeAtomic (p : FilePath) (bytes : ByteArray) : IO Unit := do
  if let some d := p.parent then IO.FS.createDirAll d
  let tmp : FilePath := p.toString ++ (← tmpSuffix)
  IO.FS.writeBinFile tmp bytes
  IO.FS.rename tmp p

def fileStamp (p : FilePath) : IO String := do
  let md ← p.metadata
  return s!"{p}|{md.byteSize}|{md.modified.sec}|{md.modified.nsec}"

/-- The file at `p` as the file system knows it: device, inode, size, and the times of its last
content and last *status* change. Writing a file, or renaming another over it, always changes
the last, and no program can set it back (`touch` sets only the first): a digest remembered
under this is not found again for other bytes, as one under path, size and modification time
could be. `none` where the system's `stat` cannot be asked: then nothing is remembered. -/
def fileIdentity (p : FilePath) : IO (Option String) := do
  let args := if System.Platform.isOSX then #["-L", "-f", "%d %i %z %Fm %Fc", p.toString]
    else #["-L", "-c", "%d %i %s %y %z", p.toString]
  try
    let r ← IO.Process.output { cmd := "/usr/bin/stat", args }
    let t := r.stdout.trimAscii.toString
    return if r.exitCode == 0 && !t.isEmpty then some s!"{p}|{t}" else none
  catch _ => return none

/-- `digest`, a function of the bytes of the file `p`, remembered in `root/tc` under `kind` and
the file's identity (`fileIdentity`). `ok` recognizes a well-formed answer. -/
def digestOnce (root : FilePath) (kind : String) (p : FilePath) (ok : String → Bool)
    (digest : IO String) : IO String := do
  let some ident ← fileIdentity p | digest
  let f := root / "tc" / (kind ++ "-" ++ Hash.Fast.hexStr ident)
  let kept ← try pure (← IO.FS.readFile f).trimAscii.toString catch _ => pure ""
  if ok kept then return kept
  let h ← digest
  -- (only if the file is still the one that was asked about)
  if (← fileIdentity p) == some ident then
    try writeAtomic f h.toUTF8 catch _ => pure ()
  return h

def isHex (n : Nat) (s : String) : Bool :=
  s.length == n && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The content hash of the running compiler (`digestOnce`). -/
def compilerId (root : FilePath) : IO String := do
  let app ← IO.appPath
  digestOnce root "clever2" app (isHex 32) do return ((← Proof.fileDigest app).take 32).toString

/-- SHA-256 of a file's bytes, 64 hex digits: by the system's own tool, which uses the CPU's SHA
instructions, else in Lean (`Proof.Sha256`, 30 times slower). -/
def sha256File (p : FilePath) : IO String := do
  let path := if p.isAbsolute then p.toString else "./" ++ p.toString
  for (cmd, args) in [("/usr/bin/sha256sum", #[path]), ("/sbin/sha256sum", #[path]),
      ("/usr/bin/openssl", #["dgst", "-sha256", "-r", path]),
      ("/usr/bin/shasum", #["-a", "256", path])] do
    unless ← (cmd : FilePath).pathExists do continue
    try
      let r ← IO.Process.output { cmd, args }
      -- `HEX  NAME` (GNU puts a backslash first when it escapes the name)
      let h := ((r.stdout.splitOn " ").headD "").trimAscii.toString
      let h := if h.startsWith "\\" then (h.drop 1).toString else h
      if r.exitCode == 0 && isHex 64 h then return h
    catch _ => pure ()
  return Proof.Sha256.hex (← IO.FS.readBinFile p)

/-- `sha256File`, remembered (`digestOnce`): for the compiler and the C compiler in a lock. -/
def sha256Once (root p : FilePath) : IO String :=
  digestOnce root "sha256" p (isHex 64) (sha256File p)

/-- `CLEVER_CC`, else `CC`, else `cc`. -/
def ccCmd : IO String := do
  if let some c ← IO.getEnv "CLEVER_CC" then if !c.isEmpty then return c
  if let some c ← IO.getEnv "CC" then if !c.isEmpty then return c
  return "cc"

def which (cmd : String) : IO (Option FilePath) := do
  if cmd.contains '/' then return some cmd
  for d in ((← IO.getEnv "PATH").getD "").splitOn ":" do
    if d.isEmpty then continue
    let p : FilePath := (d : FilePath) / cmd
    if ← p.pathExists then return some p
  return none

/-- The answers of `ccInfo` in this process. -/
initialize ccInfoMemo : IO.Ref (List (String × String × Bool)) ← IO.mkRef []

/-- The C compiler's identity and whether it is clang (ThinLTO, `-fsanitize`). The command on
`PATH` may be a shim that stays the same when the compiler behind it changes (`/usr/bin/cc` on
macOS, a wrapper script, ccache), so the compiler itself is asked, once per process: the
identity is a hash of the command's path, size and time, what `--version` prints, and the size
and time of the `clang` in the `InstalledDir` it names. Nothing is remembered on disk. -/
def ccInfo (cc : String) : IO (String × Bool) := do
  if let some r := (← ccInfoMemo.get).lookup cc then return r
  let some bin ← which cc | throw (IO.userError s!"C compiler `{cc}` not found on PATH")
  let v ← IO.Process.output { cmd := cc, args := #["--version"] }
  let clang : Bool := (v.stdout.splitOn "clang").length > 1
  let mut real := ""
  for l in v.stdout.splitOn "\n" do
    if l.startsWith "InstalledDir: " then
      let p : FilePath := ((l.drop 14).toString.trimAscii.toString : FilePath) / "clang"
      real ← try fileStamp p catch _ => pure ""
  let r : String × Bool := (Hash.Fast.hexStr ((← fileStamp bin) ++ "\n" ++ v.stdout ++ "\n" ++ real), clang)
  ccInfoMemo.modify ((cc, r) :: ·)
  return r

def ccId (cc : String) : IO String := do return (← ccInfo cc).1

def cpuCount : IO Nat := do
  for (cmd, args) in [("sysctl", #["-n", "hw.ncpu"]), ("nproc", #[])] do
    try
      let r ← IO.Process.output { cmd, args }
      if r.exitCode == 0 then
        if let some n := r.stdout.trimAscii.toString.toNat? then
          if n > 0 then return n
    catch _ => pure ()
  return 4

/-! ## The parallel pool -/

/-- Run `work` on every item, at most `jobs` at a time; results in item order. -/
def pool {α β : Type} [Inhabited β] (jobs : Nat) (items : Array α) (work : α → IO β) : IO (Array β) := do
  if items.isEmpty then return #[]
  let next ← IO.mkRef 0
  let results ← IO.mkRef (Array.replicate items.size (default : β))
  let worker : IO Unit := do
    for _ in [0:items.size] do
      let i ← next.modifyGet fun n => (n, n + 1)
      if i ≥ items.size then break
      if let some it := items[i]? then
        let r ← work it
        results.modify (·.set! i r)
  let n := max 1 (min jobs items.size)
  let ts ← (List.range n).mapM fun _ => IO.asTask worker .dedicated
  let mut err : Option IO.Error := none
  for t in ts do
    match ← IO.wait t with
    | .ok _ => pure ()
    | .error e => if err.isNone then err := some e
  if let some e := err then throw e
  results.get

/-! ## Requests and results -/

inductive Kind where
  /-- An executable of `main(io: Io)`. -/
  | exe
  /-- A relocatable object of the program's exports (`--freestanding`). -/
  | object
  deriving BEq, Repr, Inhabited

/-- A module of a native executable: its text, unless its object is already at `obj`, the path
in the cache for it (none without the caches). -/
structure CodeUnit where
  ir : Option String
  obj : Option FilePath
  deriving Inhabited

/-- A backend that makes the executable without a C compiler (`Cli.LLVM.native`; it is above
this module, so a request carries its functions). -/
structure Native where
  /-- The tools and settings, for the whole-build key. -/
  id : String
  /-- Asked for by name (`--llvm`): what it cannot build is an error, not a build through C. -/
  forced : Bool := false
  /-- `--keep-ll`: keep the modules beside the executable. -/
  keep : Bool := false
  /-- The modules of the program, with the text of those not cached, or of all of them; with
  the caches or not. An error is a limit of the backend, not of the program. -/
  emit : Core.Program → Flow.Module → Backend.C.HostOpts → Core.Platform → (useCache : Bool) →
    (all : Bool) → IO (Except String (Array CodeUnit))
  /-- Compile and link modules into a file, keeping them under a name if one is given, with so
  many jobs: the objects cached and compiled. -/
  link : Array CodeUnit → FilePath → Core.Platform → Option String → Nat → IO (Nat × Nat)

structure Request where
  /-- The artifact's name (for messages). -/
  name : String
  src : String
  out : FilePath
  kind : Kind := .exe
  profile : Profile := {}
  jobs : Nat := 0
  useCache : Bool := true
  split : Bool := true
  maxFnsPerUnit : Nat := 32
  optimize : Bool := true
  proven : List (String × Nat × String) := []
  opts : Flow.Optimize.Options := {}
  host : Backend.C.HostOpts := {}
  /-- More C sources or objects to link (`--link`, `[link] objects`). -/
  links : List FilePath := []
  /-- Extra text that must be part of the whole-build key (the lock, the manifest...). -/
  extraKey : String := ""
  quiet : Bool := false
  /-- `--platform`: build for that machine (`Cross`); none is this machine. -/
  platform : Option String := none
  /-- Direct LLVM instead of C and the C compiler. -/
  native : Option Native := none

structure Result where
  out : FilePath
  wholeHit : Bool := false
  units : Nat := 0
  unitsCached : Nat := 0
  unitsCompiled : Nat := 0
  flow : Flow.Cache.Stats := {}
  ms : Nat := 0
  /-- `true` when split units were not possible and one unit was built. -/
  singleTU : Bool := false
  deriving Inhabited

/-! ## The source as the parser reads it -/

/-- Append the bytes of a token without its position. The constructors that carry nothing are
listed, so that a new one that does cannot be forgotten here. -/
def pushTok (b : ByteArray) (t : Syntax.Tok) : ByteArray :=
  let nat (b : ByteArray) (n : Nat) : ByteArray := (b ++ (toString n).toUTF8).push 0
  let str (b : ByteArray) (s : String) : ByteArray :=
    let u := s.toUTF8
    nat b u.size ++ u
  let b := nat b t.ctorIdx
  match t with
  | .ident n => str b n
  | .intLit _ _ text | .floatLit _ _ _ text => str b text
  | .kw k => str b k.toString
  | .proofText text => str b text
  | .attr n none => (str b n).push 0
  | .attr n (some a) => str ((str b n).push 1) a
  | .bytesLit bs => bs.foldl nat (nat b bs.length)
  | .strLit texts codes =>
    let b := texts.foldl (fun b bs => bs.foldl nat (nat b bs.length)) (nat b texts.length)
    -- (the line and column of each piece of code are positions too)
    codes.foldl (fun b (c, _, _) => str b c) (nat b codes.length)
  | .lparen | .rparen | .lbrace | .rbrace | .lbracket | .rbracket
  | .comma | .colon | .semi | .dot | .arrow | .assign
  | .plus | .minus | .star | .slash | .percent | .plusWrap | .minusWrap | .starWrap
  | .amp | .pipe | .caret | .tilde | .shl | .shr
  | .eqEq | .bangEq | .lt | .le | .gt | .ge | .andAnd | .orOr | .bang
  | .question | .questionDot | .elvis
  | .plusEq | .minusEq | .starEq | .slashEq | .percentEq
  | .plusWrapEq | .minusWrapEq | .starWrapEq
  | .ampEq | .pipeEq | .caretEq | .shlEq | .shrEq
  | .newline | .eof => b

/-- The files `tokenHash?` hashes one by one, and the build mode. -/
private def tokenSegs (src : String) : List Pkg.Seg × String :=
  if Pkg.isCombined src then Pkg.segments src
  else ([{ path := "", pkg := "", deps := [], start := 0, text := src, isEntry := true }], "")

/-- The hash of the tokens of one file and of its marker line. -/
private def segTokenHash? (s : Pkg.Seg) : Option String :=
  match Syntax.Lexer.tokenize s.text with
  | .error _ => none
  | .ok toks =>
    let first := if (toks[0]?).any (·.tok == .newline) then 1 else 0
    -- (the last token is `eof`, after at most one line break)
    let last := toks.size - 1
    let last := if last > first && (toks[last - 1]?).any (·.tok == .newline) then last - 1 else last
    some (Hash.Fast.hexBytes (toks.foldl (fun b t => pushTok b t.tok)
      (reprStr { s with text := "", start := 0 }).toUTF8 first last))

private def tokenHashOf (mode : String) (hs : Array (Option String)) : Option String :=
  if hs.any (·.isNone) then none else
    some (Hash.Fast.hexStr ("\n".intercalate (mode :: hs.toList.filterMap id)))

/-- A hash of what `src` says, the same for two sources that differ only in comments, spacing
and blank lines (PERF-BLD-09): the tokens of each file, without positions, and what the marker
lines of a combined source say of it (`Pkg.segments`; they are comments to the lexer, and name
the package, the module and the dependencies). Line breaks at either end of a file, which a
comment there adds, separate nothing and are left out. `none` when a file does not lex: the
front end reports that. -/
def tokenHash? (src : String) : Option String :=
  let (segs, mode) := tokenSegs src
  tokenHashOf mode (Par.parMap segTokenHash? segs.toArray)

/-- `tokenHash?`, with the hashes of the files the last call with the same index saw read from
`idx` (lines of `key hash`, the key over all of a file that `segTokenHash?` reads): only the
files that changed are lexed. The index must be the compiler's own (the lexer). -/
def tokenHashCached (idx : FilePath) (src : String) : IO (Option String) := do
  let (segs, mode) := tokenSegs src
  let old : Std.HashMap String String ← try
      pure <| ((← IO.FS.readFile idx).splitOn "\n").foldl (fun m l =>
        match l.splitOn " " with
        | [k, h] => m.insert k h
        | _ => m) {}
    catch _ => pure {}
  let hs := Par.parMap (fun (s : Pkg.Seg) =>
    let key := Hash.Fast.hexStr (reprStr { s with text := "", start := 0 } ++ "\x00" ++ s.text)
    match old[key]? with
    | some h => (key, some h, false)
    | none => (key, segTokenHash? s, true)) segs.toArray
  if hs.any (fun (_, h, new) => new && h.isSome) then
    let lines := hs.filterMap fun (k, h, _) => h.map fun h => s!"{k} {h}\n"
    try writeAtomic idx (String.join lines.toList).toUTF8 catch _ => pure ()
  return tokenHashOf mode (hs.map (·.2.1))

-- comments, spacing and blank lines are not in the hash
#guard tokenHash? "package p\n\nfun f(x: U64): U64 = x +% 1u64\n" ==
  tokenHash? "// a\n/* b\n */ package p // c\n\n\n// d\nfun  f( x:U64 ) : U64 = x /* e */ +% 1u64\n// g"
#guard (tokenHash? "fun f(): U64 = 1u64").isSome
-- everything a token says is: names, literals and their suffixes, text, the code in a template
#guard tokenHash? "fun f(): U64 = 1u64" != tokenHash? "fun g(): U64 = 1u64"
#guard tokenHash? "fun f(): U64 = 1u64" != tokenHash? "fun f(): U64 = 2u64"
#guard tokenHash? "val a = 1u8" != tokenHash? "val a = 1u16"
#guard tokenHash? "val a = \"x // y\"" != tokenHash? "val a = \"x // z\""
#guard tokenHash? "val a = \"${b}\"" != tokenHash? "val a = \"${c}\""
#guard tokenHash? "val a = \"${b}\"" == tokenHash? "\n  val a =   \"${b}\""
#guard tokenHash? "@align(64) f" != tokenHash? "@align(32) f"
#guard tokenHash? "law a(): p\n  proof by simp" != tokenHash? "law a(): p\n  proof by omega"
-- so is a line break that is not at an end (it may end a statement), and the package of a file
#guard tokenHash? "f\n-1" != tokenHash? "f -1"
#guard
  let src (pkg text : String) := "a\n" ++ Pkg.fileMarker pkg [] "l.clvr" ++ "\n" ++ text ++ "\n" ++
    Pkg.entryMarker "e" [pkg] "file" "m.clvr" ++ "\n"
  tokenHash? (src "p" "b") == tokenHash? (src "p" "// c\nb") &&
    tokenHash? (src "p" "b") != tokenHash? (src "q" "b") &&
    tokenHash? (src "p" "b") != tokenHash? (src "p" "c") &&
    (tokenHash? (src "p" "b")).isSome
#guard tokenHash? "val a = \"open" == none

def Result.summary (r : Result) (name profile : String) (shown : String) : String :=
  let secs := s!"{r.ms / 1000}.{(r.ms % 1000) / 100}{(r.ms % 100) / 10}s"
  if r.wholeHit then s!"built {name} ({profile}, up to date) in {secs} -> {shown}"
  else
    let u := if r.singleTU then s!"1 unit (single TU)" else
      s!"{r.units} units: {r.unitsCached} cached, {r.unitsCompiled} compiled"
    let fl := if r.flow.funcs == 0 then "" else s!", Flow cache {r.flow.hits}/{r.flow.funcs} hits"
    s!"built {name} ({profile}, {u}{fl}) in {secs} -> {shown}"

def ioUnitText (runtime : String) (shared : Bool) (entry : List String) (mainProto : Option String) (tasks : Bool) : String :=
  let pre := if shared then ["#include \"shared.h\""] else
    (if tasks then ["#define CLV_TASKS_RUNTIME 1"] else [])
  "\n".intercalate (["/* Clever split-unit build: the standard capabilities' C host and main */"] ++ pre ++
    (mainProto.map ([·])).getD [] ++ ["", "/* runtime/clever_io.c */", runtime] ++ entry) ++ "\n"

def rtFile (n : String) : String := ((Cli.Runtime.files.lookup n).getD "")

/-- Compile `unit` (text) to an object in the cache (or `objDir` when not caching). -/
def compileUnit (cc : String) (flags : List String) (work : FilePath) (stem text : String)
    (obj : FilePath) : IO (Except String Unit) := do
  let cfile := work / (stem ++ ".c")
  IO.FS.writeFile cfile text
  if let some d := obj.parent then IO.FS.createDirAll d
  let tmp : FilePath := obj.toString ++ (← tmpSuffix)
  let tmp ← if tmp.isAbsolute then pure tmp else (· / tmp) <$> IO.currentDir
  -- run in `work` on the file's bare name: the module records the source path, and ThinLTO
  -- names promoted locals by a hash of the module, so a path of the cache would make the
  -- executable depend on where the cache is
  let args := (flags ++ ["-c", stem ++ ".c", "-o", tmp.toString]).toArray
  let r ← IO.Process.output { cmd := cc, args, cwd := some work }
  if r.exitCode != 0 then
    try IO.FS.removeFile tmp catch _ => pure ()
    return .error s!"{cc} failed on {cfile} (exit {r.exitCode}):\n{r.stderr}"
  IO.FS.rename tmp obj
  return .ok ()

def copyFile (src dst : FilePath) (exec : Bool) : IO Unit := do
  if let some d := dst.parent then IO.FS.createDirAll d
  let tmp : FilePath := dst.toString ++ (← tmpSuffix)
  IO.FS.writeBinFile tmp (← IO.FS.readBinFile src)
  if exec then
    IO.setAccessRights tmp { user := { read := true, write := true, execution := true },
                             group := { read := true, execution := true },
                             other := { read := true, execution := true } }
  IO.FS.rename tmp dst

/-- The flow cache: entries for `keys` that exist, read by `jobs` threads at once (each
read is an open, a read and a close: thousands of them one after the other took longer than
the rest of a warm build's back end). -/
def readFlowHits (dir : FilePath) (keys : Array String) (jobs : Nat := 8) :
    IO (Std.HashMap String ByteArray) := do
  let chunks := Par.chunks (max 64 ((keys.size + jobs - 1) / max jobs 1)) keys
  let rs ← pool jobs chunks fun ks => do
    let mut out : Array (String × ByteArray) := #[]
    for k in ks do
      try out := out.push (k, ← IO.FS.readBinFile (entryPath dir k ""))
      catch _ => pure ()
    return out
  return rs.foldl (fun h r => r.foldl (fun h (k, b) => h.insert k b) h) {}

/-! The flow cache's snapshot (`Flow.Cache.Snap`): the previous build's entries as objects,
in shards by function name, each a `Lean.CompactedRegion` mapped back in. A shard is good only
for the compiler that wrote it, which the directory's name covers; as in `Build.AstCache`, its
bytes' hash is beside it and is checked before it is mapped. -/

private structure SnapShard where
  snaps : Array Flow.Cache.Snap

private unsafe def readShardImpl (path : FilePath) : IO SnapShard :=
  return (← Lean.CompactedRegion.read (α := SnapShard) path #[]).1

@[implemented_by readShardImpl] private opaque readShard (path : FilePath) : IO SnapShard :=
  throw (IO.userError "unreachable")

private unsafe def writeShardImpl (path : FilePath) (name : String) (s : SnapShard) : IO Unit := do
  discard <| Lean.CompactedRegion.save path (.str .anonymous name) s #[] none

@[implemented_by writeShardImpl] private opaque writeShard (path : FilePath) (name : String)
    (s : SnapShard) : IO Unit

def snapShards (funcs : Nat) : Nat := max 1 (min 64 ((funcs + 31) / 32))

def shardOf (n : Nat) (name : String) : Nat := (hash name).toNat % n

/-- The shards of `dir` that are there and whole (`#[]` for the others). -/
def readSnap (dir : FilePath) (n jobs : Nat) : IO (Array (Array Flow.Cache.Snap)) :=
  pool jobs (Array.range n) fun i => do
    let path := dir / s!"{i}.reg"
    try
      let sum ← IO.FS.readFile (dir / s!"{i}.sum")
      unless sum == toString (Build.AstCache.sum64 (← IO.FS.readBinFile path)) do return #[]
      return (← readShard path).snaps
    catch _ => return #[]

/-- Write the shards whose keys changed. `snap` holds the build's entries in module order. -/
def writeSnap (dir : FilePath) (old : Array (Array Flow.Cache.Snap))
    (snap : Array Flow.Cache.Snap) (jobs : Nat) : IO Unit := do
  let n := old.size
  let mut new : Array (Array Flow.Cache.Snap) := Array.replicate n #[]
  for s in snap do
    new := new.modify (shardOf n s.func.name) (·.push s)
  let dirty := (Array.range n).filter fun i => (old[i]!).map (·.key) != (new[i]!).map (·.key)
  if dirty.isEmpty then return
  -- `dir` is one compiler's: the snapshots other compilers left of this program are tens of
  -- megabytes each and no build of theirs is likely to come again
  unless ← dir.pathExists do
    if let some parent := dir.parent then
      try
        for e in ← parent.readDir do IO.FS.removeDirAll e.path
      catch _ => pure ()
  IO.FS.createDirAll dir
  let pid ← IO.Process.getPID
  discard <| pool jobs dirty fun i => do
    try
      let tmp := dir / s!"{i}.tmp{pid}"
      writeShard tmp (Hash.Fast.hexStr s!"{dir} {i}") { snaps := new[i]! }
      let sum := toString (Build.AstCache.sum64 (← IO.FS.readBinFile tmp))
      IO.FS.rename tmp (dir / s!"{i}.reg")
      IO.FS.writeFile tmp sum
      IO.FS.rename tmp (dir / s!"{i}.sum")
    catch _ => pure ()

def elapsedMs (t0 : Nat) : IO Nat := do return ((← IO.monoNanosNow) - t0) / 1000000

/-- `CLEVER_BUILD_TIMING=1`: print each phase's time on standard error. -/
def phase {α} (on : Bool) (name : String) (act : IO α) : IO α := do
  if !on then return ← act
  let t ← IO.monoNanosNow
  let r ← act
  IO.eprintln s!"  [time] {name}: {((← IO.monoNanosNow) - t) / 1000000} ms"
  return r

/-- The extra link flags thin LTO needs here, or `none` when it cannot link. When `ltoCache?`
is provided, attaches `-Wl,-cache_path_lto,...` (Darwin) or `-Wl,--thinlto-cache-dir=...` (lld)
so ThinLTO reuses compiled bitcode partitions across builds. -/
def ltoLinkFlags (ltoCache? : Option FilePath := none) : IO (Option (List String)) := do
  if System.Platform.isOSX then
    return some (match ltoCache? with
      | some d => [s!"-Wl,-cache_path_lto,{d}"]
      | none => [])
  try
    let o ← IO.Process.output { cmd := "ld.lld", args := #["--version"] }
    return if o.exitCode == 0 then
      some ("-fuse-ld=lld" :: match ltoCache? with
        | some d => [s!"-Wl,--thinlto-cache-dir={d}"]
        | none => [])
    else none
  catch _ => return none

/-- The compiler and linker flags that leave unreachable code and data out of an executable for
`os`. Mach-O objects are divided by symbol as they are; ELF ones need a section for each. -/
def deadStrip (os : String) : List String × List String :=
  if os == "darwin" then ([], ["-Wl,-dead_strip"])
  else if os == "linux" then (["-ffunction-sections", "-fdata-sections"], ["-Wl,--gc-sections"])
  else ([], [])

/-- One program by one backend: the result, or why `rq.native`, not asked for by name, cannot
build it. -/
def buildBy (rq : Request) : IO (Except String Result) := do
  let t0 ← IO.monoNanosNow
  let timing := (← IO.getEnv "CLEVER_BUILD_TIMING") == some "1"
  let root ← cacheRoot
  -- `--platform`: clang and the target pack of `Cross`, whose identity joins the C compiler's
  let target ← match rq.platform with
    | some pl => if rq.native.isSome then pure none else some <$> Cross.load pl root
    | none => pure none
  let cc ← match target with | some t => pure t.cc | none => ccCmd
  -- (the C compiler answers while the compiler's own hash is looked up)
  let ccT ← IO.asTask (match rq.native with
    | some n => pure (n.id, false)
    | none => ccInfo cc) .dedicated
  let cid ← compilerId root
  let (ccid, clang) ← IO.ofExcept (← IO.wait ccT)
  let ccid := match target with | some t => ccid ++ " " ++ t.id | none => ccid
  -- a target links with lld, which does LTO itself
  let ltoCache? : Option FilePath := if rq.useCache then some (root / "lto") else none
  let ltoLink ← if rq.profile.lto && clang && rq.kind == .exe then
      if target.isSome then
        pure (some (match ltoCache? with | some d => [s!"-Wl,--thinlto-cache-dir={d}"] | none => []))
      else ltoLinkFlags ltoCache?
    else pure none
  let lto := ltoLink.isSome
  if lto then
    if let some d := ltoCache? then IO.FS.createDirAll d
  let os := ((rq.platform.bind Core.Platform.ofCross?).getD Core.Platform.host).os
  let (stripCc, stripLd) := if rq.kind == .exe && !rq.profile.debug then deadStrip os else ([], [])
  let flags := rq.profile.compileFlags lto ++ stripCc ++ (target.map (·.compileFlags)).getD []
  let host := { rq.host with freestanding := rq.host.freestanding || rq.profile.freestanding }
  let opts := match rq.profile.tv with
    | some tv => { rq.opts with validate := tv != "off", tvStrict := tv == "strict", tvLog := tv == "log" }
    | none => rq.opts
  let noabort := rq.profile.noabort
  -- 1. the whole build
  let mut linkKey := ""
  for l in rq.links do
    linkKey := linkKey ++ l.toString ++ " " ++ Hash.Fast.hexBytes (← IO.FS.readBinFile l) ++ "\n"
  -- the key for a source hashed as `h`, `how` saying what `h` covers
  let keyFor (how h : String) : String := Hash.Fast.hexStr ("clever-build v1\n" ++ cid ++ "\n" ++ ccid ++ "\n" ++
    reprStr rq.profile ++ s!"\nlto={lto} kind={reprStr rq.kind} split={rq.split}/{rq.maxFnsPerUnit} opt={rq.optimize}\n" ++
    Flow.Cache.optionsText opts ++ s!"\ncaps={host.caps} fs={host.freestanding} z={host.zeroize} dit={host.dit} sb={host.sandbox} x86={host.x86Level}\n" ++ reprStr rq.proven ++ "\n" ++
    linkKey ++ rq.extraKey ++ "\n" ++ how ++ h)
  let artifactName := (rq.out.fileName.getD "out")
  let entryDir (key : String) : FilePath := root / "out" / (key.take 2).toString / key
  let hit (entry : FilePath) : IO Result := do
    phase timing "copy artifact" <| copyFile entry rq.out (rq.kind == .exe)
    return { out := rq.out, wholeHit := true, ms := ← elapsedMs t0 }
  -- a program `rq.native` left to C: why, remembered in the entry its artifact would have
  let toC (key : String) : FilePath := entryDir key / "c"
  let leftToC? (key : String) : IO (Option String) := do
    if rq.native.all (·.forced) then return none
    try return some (← IO.FS.readFile (toC key)) catch _ => return none
  -- this very source: its artifact, or the name of the entry (`same`) that has it
  let wholeKey ← phase timing "whole-build key" <| IO.lazyPure fun _ => keyFor "" (Hash.Fast.hexStr rq.src)
  let mut wholeEntry := entryDir wholeKey / artifactName
  let sameFile := entryDir wholeKey / "same"
  let keepLL := rq.native.any (·.keep)
  if rq.useCache && !keepLL then
    if let some why ← leftToC? wholeKey then return .error why
    if ← wholeEntry.pathExists then return .ok (← hit wholeEntry)
    let key ← try pure (← IO.FS.readFile sameFile).trimAscii.toString catch _ => pure ""
    if isHex wholeKey.length key then
      let entry := entryDir key / artifactName
      if ← entry.pathExists then return .ok (← hit entry)
  -- a source that says the same (`tokenHash?`). Not where positions reach the artifact or its
  -- debug information, nor where the C of the units is asked for (a hit makes none)
  let dump := !((← IO.getEnv "CLEVER_BUILD_DUMP").getD "").isEmpty
  let mut sameKey : Option String := none
  if rq.useCache && !rq.profile.debug && !opts.debugLines then
    sameKey ← phase timing "token key" do
      let idx := root / "tok" / Hash.Fast.hexStr s!"tok1 {cid} {rq.out}"
      pure ((← tokenHashCached idx rq.src).map (keyFor "tokens "))
    if let some key := sameKey then
      wholeEntry := entryDir key / artifactName
      if !keepLL then
        if let some why ← leftToC? key then return .error why
      if !dump && !keepLL && (← wholeEntry.pathExists) then
        try writeAtomic sameFile key.toUTF8 catch _ => pure ()
        return .ok (← hit wholeEntry)
  -- 2. front end, Lower, the optimizer through the Flow cache, the rest of the pipeline
  let fail {α} (e : String) : IO α := throw (IO.userError e)
  -- the front end: the steps of `Driver.frontend`. The checks after `ParOutline` change
  -- nothing (`Driver.checkAstStaged`): they run in tasks beside Lower and the optimizer and
  -- are joined after the scheduler, in their order, with the seal and the `main` check. An
  -- error found meanwhile waits for them, so the error reported is the one the steps one
  -- after the other would report first. (Only the Lean model reads `sealed`.)
  let deferred ← IO.mkRef (#[] : Array (String × Task (Except String Unit)))
  let stage {α : Type} (name : String) (act : Unit → Except String α) : ExceptT String IO α := do
    let io : IO (Except String α) := phase timing ("  " ++ name) (IO.lazyPure act)
    ExceptT.mk io
  let check (name : String) (act : Unit → Except String Unit) : ExceptT String IO Unit := do
    let t := Task.spawn fun _ => act ()
    deferred.modify (·.push (name, t))
  -- `--platform`: `targetOs()` / `targetArch()` answer for that machine (`Core.Platform`)
  let platform := (rq.platform.bind Core.Platform.ofCross?).getD Core.Platform.host
  -- the parsed files and elaboration snapshot of the last build of these files
  let cached ← if rq.useCache then phase timing "  front cache" (Build.FrontCache.load root cid platform rq.src)
    else pure {}
  let front ← phase timing "front end" (do
      let (ast, r?) ← stage "parse+resolve" fun _ =>
        Driver.parseResolved rq.src (parsed := cached.parsed)
      let (core, _, snap) ← Driver.checkAstStaged stage ast false none host.caps (check := some check)
        (platform := platform) (snap := cached.snap) (keepSnap := cached.snapPath.isSome)
      pure (core, r?, snap)).run
  let (core0, r?, snap) ← match front with
    | .ok c => pure c
    | .error e => fail (Pkg.relocate rq.src e)
  phase timing "  snapshot write" (cached.keep snap)
  let sealT := Task.spawn fun _ => Driver.sealPackages rq.src core0 r?
  let joinFront : IO Core.Program := do
    for (name, t) in ← deferred.get do
      match ← phase timing ("  " ++ name) (IO.wait t) with
      | .ok _ => pure ()
      | .error e => fail (Pkg.relocate rq.src e)
    match ← phase timing "  seal" (IO.wait sealT) with
    | .ok c =>
      if rq.kind == .exe then
        match Driver.exeMainCheck c host.sandbox with
        | .ok _ => pure ()
        | .error e => fail e
      pure c
    | .error e => fail (Pkg.relocate rq.src e)
  -- an error of a later step: the front end's own come first
  let failLate {α} (e : String) : IO α := do discard joinFront; fail e
  let lw ← phase timing "lower" do
    match ← IO.lazyPure (fun _ => Driver.lowerStage core0 .c rq.optimize rq.proven opts) with
    | .ok l => pure l
    | .error e => failLate e
  let flowDir := root / "flow"
  let entryPath_ := ((Pkg.segments rq.src).1.find? (·.isEntry)).map (·.path) |>.getD ""
  -- one directory per program and profile, one below it per compiler (`writeSnap`)
  let snapDir := flowDir / "snap" /
    Hash.Fast.hexStr s!"snap1\n{rq.name}\n{entryPath_}\n{reprStr rq.profile}" / Hash.Fast.hexStr cid
  let (m, fst, entries, snapOld, snapNew) ← if lw.enabled then do
      let prep ← phase timing "flow keys" (IO.lazyPure fun _ =>
        -- the optimizer leaves the functions that handle secrets alone (`Module.secretFns`),
        -- and their Flow alone does not say which they are
        let secret := "\n".intercalate lw.module.secretFns
        Flow.Cache.prepare lw.module lw.wasmLike lw.opts (cid ++ " secret " ++ Hash.Fast.hexStr secret)
          (sched := lw.opts.sched))
      let (snapOld, snaps, hits) ← phase timing "flow cache read" do
        if !rq.useCache then pure (#[], {}, {}) else
        let jobs ← cpuCount
        let old ← readSnap snapDir (snapShards prep.m.funcs.length) jobs
        let snaps : Std.HashMap String Flow.Cache.Snap :=
          old.foldl (fun h a => a.foldl (fun h s => h.insert s.key s) h) {}
        pure (old, snaps, ← readFlowHits flowDir (prep.keys.filter (!snaps.contains ·)) jobs)
      -- `CLEVER_FLOW_SEQUENTIAL=1`: optimize the misses one after the other (to compare)
      let par := (← IO.getEnv "CLEVER_FLOW_SEQUENTIAL") != some "1"
      let r ← phase timing "optimize" (IO.lazyPure fun _ =>
        Flow.Cache.optimizeCached prep hits par snaps)
      match r with
      | .error e => failLate e
      | .ok (m, _, _, st, store, snap) =>
        Runtime.forget prep
        pure (m, st, store, snapOld, snap)
    else pure (lw.module, {}, #[], #[], #[])
  let m ← phase timing "sched+legalize" do
    -- the Flow cache's functions are scheduled already (`Flow.Cache`, `sched`)
    let lw' := if lw.enabled then { lw with opts := { lw.opts with sched := false } } else lw
    -- `Legalize` checks the functions that were not in the cache (`Flow.Cache.legalizeC`)
    let legal := if lw.enabled then some (Flow.Cache.legalizeC fst.missed) else none
    match ← IO.lazyPure (fun _ => Driver.finishStage lw' m rq.optimize legal) with
    | .ok (m, _) => pure m
    | .error e => failLate e
  -- the Flow cache's new entries and snapshot, written beside the back end. Only now: an entry
  -- says its function passed those checks. A build that found nothing writes no snapshot: it
  -- costs as much as the entries, and only a tree built a second time reads it.
  let writes ← IO.asTask (prio := Task.Priority.dedicated) do
    if rq.useCache then
      for (k, b) in entries do
        try writeAtomic (entryPath flowDir k "") b catch _ => pure ()
      if !snapNew.isEmpty && fst.hits > 0 then
        writeSnap snapDir snapOld snapNew (← cpuCount)
  let joinWrites : IO Unit := phase timing "flow cache write (joined)" do
    discard <| IO.wait writes
  -- this process ends with the build: freeing the lowered module would only delay it
  Runtime.forget lw
  let core ← phase timing "front-end checks (joined)" joinFront
  if noabort then
    match Driver.checkNoAbortBuild core m with
    | .ok _ => pure ()
    | .error e => fail e
  if host.freestanding then
    match Driver.checkFreestandingBuild core m with
    | .ok _ => pure ()
    | .error e => fail e
  let platform := (rq.platform.bind Core.Platform.ofCross?).getD Core.Platform.host
  let jobs ← if rq.jobs == 0 then cpuCount else pure rq.jobs
  -- keep the finished executable, and remember its entry under this very source
  let store : IO Unit := do
    if rq.useCache then
      try
        copyFile rq.out wholeEntry (rq.kind == .exe)
        if let some key := sameKey then writeAtomic sameFile key.toUTF8
      catch _ => pure ()
  if let some nb := rq.native then
    let dump := (← IO.getEnv "CLEVER_BUILD_DUMP").filter (!·.isEmpty)
    match ← phase timing "emit LLVM" (nb.emit core m host platform rq.useCache (nb.keep || dump.isSome)) with
    | .error e =>
      if nb.forced then fail e
      if rq.useCache then
        for key in wholeKey :: sameKey.toList do
          try writeAtomic (toC key) e.toUTF8 catch _ => pure ()
      return .error e
    | .ok shards =>
      if let some d := dump then
        IO.FS.createDirAll d
        for (u, i) in shards.zipIdx do
          IO.FS.writeFile ((d : FilePath) / s!"cgu{i}.ll") (u.ir.getD "")
      -- linked under its own name (the macOS linker signs the name into the file), then moved
      let (cached, compiled) ← IO.FS.withTempDir fun dir => do
        let made := dir / artifactName
        let ll := if nb.keep then some rq.out.toString else none
        let r ← phase timing "opt, llc, link" <| nb.link shards made platform ll jobs
        copyFile made rq.out true
        pure r
      store
      joinWrites
      return .ok { out := rq.out, units := shards.size, unitsCached := cached, unitsCompiled := compiled,
                   flow := fst, ms := ← elapsedMs t0 }
  let entry ← if rq.kind == .exe then
      match Driver.exeEntryLines core (if host.sandbox || core.netPolicy.isSome then some (Backend.Sandbox.capsOf m) else none) with
      | .ok l => pure l
      | .error e => fail e
    else pure []
  let runtime ← if rq.kind == .exe then
      match Driver.ioRuntimeC platform with
      | .ok c => pure c
      | .error e => fail e
    else pure ""
  -- 3. the C units
  let split ← phase timing "emit C" (IO.lazyPure fun _ =>
    if rq.split then Backend.C.emitCSplitWith .native m host rq.maxFnsPerUnit else .error "single")
  let (units, shared, needsRt, singleTU) ← match split with
    | .ok s =>
      let mainProto := (s.exportProtos.lookup "clever_main")
      let io := if rq.kind == .exe then
          [("io_main", Driver.ioPreamble platform ++ ioUnitText runtime true entry mainProto s.tasksPar)]
        else []
      pure (s.units ++ [("data", s.dataC)] ++ io, s.sharedH, s.needsRt, false)
    | .error _ =>
      match Backend.C.emitCWith .native m false host with
      | .error e => fail e
      | .ok c =>
        let text := if rq.kind == .exe then
            Driver.ioPreamble platform ++ c ++ "\n/* runtime/clever_io.c */\n" ++ runtime ++ "\n".intercalate entry
          else c
        let rt := (text.splitOn "clv_par_for(").length > 1 || (text.splitOn "clv_tasks_run(").length > 1
        pure ([("program", text)], "", rt, true)
  let units := units ++ (if needsRt then [("clever_rt", rtFile "clever_rt.c")] else [])
  let objDir := root / "obj"
  let sharedKey := Hash.Fast.hexStr shared
  let rtHeader := rtFile "clever_rt.h"
  let keyOf (stem text : String) : String :=
    Hash.Fast.hexStr ("clever-obj v1\n" ++ ccid ++ "\n" ++ " ".intercalate flags ++ "\n" ++ sharedKey ++ "\n" ++
      (if stem == "clever_rt" then Hash.Fast.hexStr rtHeader else "") ++ "\n" ++ Hash.Fast.hexStr text)
  let work := root / "work" / (Hash.Fast.hexStr (← IO.FS.realPath (rq.out.parent.getD ".")).toString ++ "/" ++ artifactName)
  IO.FS.createDirAll work
  IO.FS.writeFile (work / "shared.h") shared
  if needsRt then IO.FS.writeFile (work / "clever_rt.h") rtHeader
  let tmpObjDir := work / "obj"
  let objs : Array FilePath := units.toArray.map fun (stem, text) =>
    if rq.useCache then entryPath objDir (keyOf stem text) ".o" else tmpObjDir / (stem ++ ".o")
  let mut todo : Array (String × String × FilePath) := #[]
  let mut cached := 0
  for ((stem, text), o) in units.toArray.zip objs do
    if rq.useCache && (← o.pathExists) then cached := cached + 1
    else todo := todo.push (stem, text, o)
  -- `CLEVER_BUILD_DUMP=DIR`: every unit's C, for comparing builds (tests/buildsys/run.sh)
  if let some d ← IO.getEnv "CLEVER_BUILD_DUMP" then
    if !d.isEmpty then
      IO.FS.createDirAll d
      IO.FS.writeFile ((d : FilePath) / "shared.h") shared
      for (stem, text) in units do IO.FS.writeFile ((d : FilePath) / (stem ++ ".c")) text
  let rs ← phase timing s!"cc ({todo.size} units)" <| pool jobs todo fun (stem, text, o) => compileUnit cc flags work stem text o
  for r in rs do
    if let .error e := r then fail e
  -- 4. link
  if let some d := rq.out.parent then IO.FS.createDirAll d
  let tmpOut : FilePath := rq.out.toString ++ (← tmpSuffix)
  let objPaths : List String := objs.toList.map fun (p : FilePath) => p.toString
  let linkPaths : List String := rq.links.map fun (p : FilePath) => p.toString
  let linkArgs : List String := match rq.kind with
    | .exe => (target.map (·.linkPre)).getD [] ++ flags ++ objPaths ++ linkPaths ++ rq.profile.ldflags ++ stripLd ++
        ltoLink.getD [] ++ ["-o", tmpOut.toString, "-lpthread"] ++ (target.map (·.linkPost)).getD []
    | .object => ["-r", "-nostdlib"] ++ objPaths ++ ["-o", tmpOut.toString]
  let lr ← phase timing "link" <| IO.Process.output { cmd := cc, args := linkArgs.toArray }
  if lr.exitCode != 0 then
    try IO.FS.removeFile tmpOut catch _ => pure ()
    fail s!"linking {rq.name}: {cc} failed (exit {lr.exitCode}):\n{lr.stderr}"
  if rq.kind == .object then
    -- freestanding: every symbol is defined in the object itself
    let nm ← IO.Process.output { cmd := "nm", args := #["-u", tmpOut.toString] }
    let undef := (nm.stdout.splitOn "\n").filter (!·.trimAscii.isEmpty)
    unless undef.isEmpty do
      try IO.FS.removeFile tmpOut catch _ => pure ()
      fail s!"--freestanding: the object of {rq.name} has undefined symbols: {", ".intercalate (undef.map (·.trimAscii.toString))}"
  IO.FS.rename tmpOut rq.out
  store
  joinWrites
  return .ok { out := rq.out, units := units.length, unitsCached := cached, unitsCompiled := todo.size,
               flow := fst, ms := ← elapsedMs t0, singleTU }

/-- Say that a build went through C although LLVM is the default, and why. -/
def noteC (what why : String) : IO Unit :=
  IO.eprintln s!"clever: note: {what} is built through C: {why}"

/-- Build one program. Errors are `IO.userError` with the message to print. What `rq.native`
cannot build is built through C, unless it was asked for by name. -/
def build (rq : Request) : IO Result := do
  match ← buildBy rq with
  | .ok r => return r
  | .error why =>
    noteC rq.name why
    IO.ofExcept (← buildBy { rq with native := none })

end Clever.Pkg.Build
