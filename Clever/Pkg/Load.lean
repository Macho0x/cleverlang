import Clever.Syntax.Lexer
import Clever.Syntax.Parse.Packages
import Clever.Proof.Sha256
import Clever.Pkg.Manifest
import Clever.Pkg.Resolve
import Clever.Toolchain

/-!
# Clever.Pkg.Load — finding the packages of a build (SPEC-v3 §8.1–§8.3, §8.5)

Owner: `packages`. The IO half of package loading: it reads manifests, finds every package
of the build and builds the combined source that `Pkg.Resolve` reads (see there).

* A file whose first line is `package a.b` belongs to the package whose `clever.toml` is in
  the **same directory** and says `name = "a.b"`; every `.clv` file of that directory is in
  the package (each must start with the same header).
* A file without a header that has `import` lines is a single-file program; its imports
  name the dependencies of the nearest `clever.toml` in its directory or above (a
  workspace manifest, which has `[deps]` and no `[package]`, or a package manifest, whose
  own package is then importable too).
* A file with neither is an ordinary single-file program, read as it is.

Dependencies are found through `[deps]`: `path` (relative to the manifest) or, when only
`hash` is given, the store entry `<store>/sha256-<hex>` written by `clever fetch`. When a
`hash` is given it is checked against the package's **content hash**: SHA-256 over its
`clever.toml`, its `.clv` files, the C files its `[link] objects` lists and the package's files
those include, directly or through one another (`linkFiles`; paths inside the package), sorted
by relative path, each as `path NUL size NUL bytes`. A build refuses a C file that includes
anything else but the system's headers (`Cli.Pkg.compileObjects` asks the C compiler). The store
is `$CLEVER_CACHE/store` (when set and not empty), else `~/.clever/store`.

A build reads nothing else: no environment variable other than `CLEVER_CACHE` (here) and
`HOME` (to find `~/.clever`), no clock, no network (§8.5).

The old textual `import "file.clv"` is an error that names the package import to write.
-/

namespace Clever.Pkg

open System (FilePath)

/-- A package of the build. -/
structure PkgInfo where
  name : String
  dir : FilePath
  manifest : Manifest
  /-- Its source files (`sourcesOf`), sorted. -/
  files : List FilePath
  /-- Each source file's module (`""`: the root module). -/
  mods : List (FilePath × String) := []
  /-- The package's `deps=` list in the combined source: each dependency's name, or
  `name=isolated` when that dependency resolved to an isolated version (`collect`). -/
  depEntries : List String := []
  /-- The content hash, when it was computed (a package involved in a conflict). -/
  hash : Option String := none
  deriving Inhabited

def manifestFile : String := "clever.toml"

/-- `p` relative to the working directory when it is below it (paths in messages). -/
def display (p : FilePath) : IO String := do
  let cwd ← IO.currentDir
  let real ← try IO.FS.realPath p catch _ => pure p
  let c := cwd.toString ++ "/"
  if real.toString.startsWith c then return (real.toString.drop c.length).toString
  return p.toString

/-- Is `name` a Clever source file (`.clvr` canonical, `.clv` legacy alias)? -/
def isSourceFile (name : String) : Bool :=
  name.endsWith ".clvr" || name.endsWith ".clv"

/-- The `.clvr`/`.clv` files of a directory, sorted by name. -/
def clvFiles (dir : FilePath) : IO (List FilePath) := do
  let es ← dir.readDir
  let fs := es.toList.filter (fun e => isSourceFile e.fileName) |>.map (·.path)
  return fs.mergeSort (fun a b => a.toString ≤ b.toString)

/-- Is `s` a module name (a directory below `src/`): a lower-case letter or `_`, then
letters, digits and `_`? -/
def isModuleName (s : String) : Bool :=
  match s.toList with
  | c :: rest => c.isLower && rest.all (fun c => c.isLower || c.isDigit || c == '_')
  | [] => false

/-- `dir / rel` is a directory reached without a symbolic link (a module is a real directory
of the package, never a link out of it). -/
def realDirBelow (dir : FilePath) (rel : String) : IO Bool := do
  let p := dir / rel
  unless ← p.isDir do return false
  let base ← try IO.FS.realPath dir catch _ => pure dir
  let real ← try IO.FS.realPath p catch _ => pure p
  return real == base / rel

/-- The source files below `src/` of a package (paths relative to the package directory, as
`src/a/b.clvr`) with their modules (`a/b`), sorted by path. A directory whose name is not a
module name may hold other files, but no source file. -/
partial def srcTree (dir : FilePath) : IO (List (String × String)) := do
  let rec go (rel : String) (mod : List String) (bad : Option String) : IO (List (String × String)) := do
    let es ← (dir / rel).readDir
    let es := es.toList.mergeSort (fun a b => a.fileName ≤ b.fileName)
    let mut out : List (String × String) := []
    for e in es do
      let r := rel ++ "/" ++ e.fileName
      if ← e.path.isDir then
        if e.fileName.startsWith "." then continue
        -- a link, or a package of its own (its clever.toml), is not a module of this one
        unless ← realDirBelow dir r do continue
        if ← (e.path / manifestFile).pathExists then continue
        let bad' := bad <|> (if isModuleName e.fileName then none else some r)
        out := out ++ (← go r (mod ++ [e.fileName]) bad')
      else if isSourceFile e.fileName then
        -- a source file is the package's own bytes, never a link (to a file out of the tree,
        -- or one the content hash would read through)
        if (← e.path.symlinkMetadata).type == .symlink then
          throw (IO.userError s!"{← display (dir / r)}: a source file below src/ is a symbolic link; copy the file into the package")
        if let some b := bad then
          throw (IO.userError s!"{← display (dir / r)}: {b} is not a module name (lower-case letters, digits and `_`, starting with a letter), so it cannot hold source files")
        out := out ++ [(r, "/".intercalate mod)]
    return out
  let all ← go "src" [] none
  return all.mergeSort (fun a b => a.1 ≤ b.1)

/-- Does the package in `dir` keep its sources in `src/` (SPEC-v3 §8.1)? It does when it has a
`src` directory (not a package of its own, with its own `clever.toml`) and no source file
beside `clever.toml`; otherwise it is a flat package, as before modules: the source files
directly in `dir`, all in the root module. Source files in both places are an error, so a
stray file beside `clever.toml` cannot silently take the package out of `src/`. -/
def srcMode (dir : FilePath) : IO Bool := do
  unless ← realDirBelow dir "src" do return false
  if ← (dir / "src" / manifestFile).pathExists then return false
  let root ← clvFiles dir
  if root.isEmpty then return true
  let below ← srcTree dir
  if below.isEmpty then return false
  let name (p : FilePath) : String := p.fileName.getD p.toString
  throw (IO.userError s!"{← display (dir / manifestFile)}: the package has source files both beside clever.toml ({name root.head!}) and below src/ ({below.head!.1}); a package keeps them in one place: move them into src/ (the root module is src/ itself)")

/-- The source files of the package in `dir` with their modules, sorted by path. -/
def sourcesOf (dir : FilePath) : IO (List (FilePath × String)) := do
  if ← srcMode dir then return (← srcTree dir).map fun (r, m) => (dir / r, m)
  return (← clvFiles dir).map (·, "")

/-- `p`, a relative path, without its `.` parts and with each `x/..` removed; `none` when it
leaves the directory it is relative to (or is absolute). -/
def normalRel (p : String) : Option String := Id.run do
  if p.startsWith "/" then return none
  let mut out : List String := []
  for c in p.splitOn "/" do
    if c.isEmpty || c == "." then continue
    if c == ".." then
      match out with
      | [] => return none
      | _ :: rest => out := rest
    else out := c :: out
  return some ("/".intercalate out.reverse)

/-- The files a C source names in quotes: `#include "x"`, on every branch of its `#if`s and in
its comments too (a superset of what a compiler reads). `#import`, `#include_next` and `#embed`
are read the same way; a name made by a macro is not seen (`linkFiles`). -/
def quotedIncludes (text : String) : List String :=
  (text.splitOn "\n").filterMap fun l =>
    let t := l.trimAscii.toString
    if !t.startsWith "#" then none else
    let t := (t.drop 1).toString.trimAscii.toString
    if !["include", "import", "embed"].any (t.startsWith ·) then none else
    match t.splitOn "\"" with
    | _ :: n :: _ => if n.isEmpty then none else some n
    | _ => none

/-- The C a package contributes to a program: the files its `[link] objects` lists and the
package's own files they include in quotes, transitively, as sorted paths relative to `dir`.
This reads the text and runs no compiler, so the content hash is the same on every machine;
what the text does not show (a name made by a macro, a file outside the package) is an error
when the object is compiled (`Cli.Pkg.compileObjects`). -/
def linkFiles (dir : FilePath) (m : Manifest) : IO (List String) := do
  let mut seen : List String := []
  let mut todo : List String := []
  for o in m.objects do
    if o.startsWith "/" || (o.splitOn "/").contains ".." then
      throw (IO.userError s!"{← display (dir / manifestFile)}: a [link] object is a path inside the package, not `{o}`")
    todo := todo ++ [o]
  while !todo.isEmpty do
    let f := todo.head!
    todo := todo.tail
    if seen.contains f then continue
    seen := f :: seen
    let some text := String.fromUTF8? (← IO.FS.readBinFile (dir / f)) | continue
    let base := match (f.splitOn "/").dropLast with
      | [] => ""
      | ds => "/".intercalate ds ++ "/"
    for n in quotedIncludes text do
      let some r := (if n.startsWith "/" then none else normalRel (base ++ n)) | continue
      let p := dir / r
      if (← p.pathExists) && !(← p.isDir) then todo := todo ++ [r]
  return seen.eraseDups.mergeSort (· ≤ ·)

/-- The files that make up a package: `clever.toml`, its source files (those directly in its
directory, or every one below `src/`, `srcMode`), the `[link] objects` its manifest lists and
the files of the package those include (`linkFiles`), as paths relative to the directory,
sorted. -/
def packageFiles (dir : FilePath) : IO (List String) := do
  let es ← dir.readDir
  let mut names := (es.toList.map (·.fileName)).filter (fun n => isSourceFile n || n == manifestFile)
  if ← srcMode dir then names := names ++ (← srcTree dir).map (·.1)
  if names.contains manifestFile then
    if let .ok m := parseManifest manifestFile (← IO.FS.readFile (dir / manifestFile)) then
      names := names ++ (← linkFiles dir m)
  return names.eraseDups.mergeSort (· ≤ ·)

/-- Content hashes computed in this process, by directory (a build reads each package once). -/
initialize contentHashMemo : IO.Ref (List (FilePath × String)) ← IO.mkRef []

/-- The content hash of a package directory (see the module doc), `sha256:<hex>`. -/
def contentHash (dir : FilePath) : IO String := do
  let real ← try IO.FS.realPath dir catch _ => pure dir
  if let some h := (← contentHashMemo.get).lookup real then return h
  let h ← contentHashUncached dir
  contentHashMemo.modify ((real, h) :: ·)
  return h

where contentHashUncached (dir : FilePath) : IO String := do
  let mut buf : ByteArray := .empty
  for n in ← packageFiles dir do
    let bytes ← IO.FS.readBinFile (dir / n)
    buf := buf ++ n.toUTF8 ++ ByteArray.mk #[0] ++ (toString bytes.size).toUTF8 ++ ByteArray.mk #[0] ++ bytes
  return "sha256:" ++ Proof.Sha256.hex buf

/-- `$CLEVER_CACHE/store`, else `~/.clever/store`. An empty `CLEVER_CACHE` is an unset one: as a
path it would be the working directory, whose files may be somebody else's. -/
def storeRoot : IO FilePath := do
  if let some c ← IO.getEnv "CLEVER_CACHE" then
    if !c.isEmpty then return (c : FilePath) / "store"
  let home := (← IO.getEnv "HOME").getD "."
  return (home : FilePath) / ".clever" / "store"

def storeDir (hash : String) : IO FilePath := do
  return (← storeRoot) / ("sha256-" ++ (hash.drop 7).toString)

/-- Prefix of `text` covering leading comments, blank lines, `package` and `import` lines
(including multiline `import ... { ... }`), so a lex error later in an unsaved buffer
does not hide the file's header. -/
private def headerPrefix (text : String) : String := Id.run do
  let mut out : Array String := #[]
  let mut inBrace := false
  let mut inBlockComment := false
  for l in text.splitOn "\n" do
    let t := l.trimAscii.toString
    if inBlockComment then
      out := out.push l
      if (t.splitOn "*/").length > 1 then inBlockComment := false
    else if t.isEmpty || t.startsWith "//" then
      out := out.push l
    else if t.startsWith "/*" then
      out := out.push l
      if (t.splitOn "*/").length ≤ 1 then inBlockComment := true
    else if inBrace then
      out := out.push l
      if t.contains '}' then inBrace := false
    else if t.startsWith "package " || t.startsWith "package\t" ||
        t.startsWith "import " || t.startsWith "import\t" ||
        t.startsWith "public import " || t.startsWith "public import\t" then
      out := out.push l
      if t.contains '{' && !t.contains '}' then inBrace := true
    else
      break
  return "\n".intercalate out.toList

/-- Parse the header (`package`, imports) of `text`, returning a header syntax error when the
file has a malformed `package`/`import` header rather than silently discarding it. When the
body below the header has a lex error (e.g. while editing), falls back to `headerPrefix text`. -/
def headerResult (text : String) : Except String Syntax.Parse.Packages.Header :=
  match Syntax.Lexer.tokenize text with
  | .ok toks => (Syntax.Parse.Packages.splitHeader toks).map (·.1)
  | .error _ =>
    match Syntax.Lexer.tokenize (headerPrefix text) with
    | .ok toks => (Syntax.Parse.Packages.splitHeader toks).map (·.1)
    | .error _ => .ok {}

/-- The header of a source text (`package`, imports), if it lexes and parses cleanly. -/
def headerOf (text : String) : Syntax.Parse.Packages.Header :=
  (headerResult text).toOption.getD {}

/-- `headerOf text`, lexing only the header and the line after it where that shows the header
ended: a line of its own that starts a declaration. Else the whole text. -/
private def headerOfQuick (text : String) : Syntax.Parse.Packages.Header := Id.run do
  let pre := headerPrefix text
  let next := (((text.drop pre.length).toString.dropWhile (· == '\n')).takeWhile (· != '\n')).toString
  if let .ok toks := Syntax.Lexer.tokenize (pre ++ "\n" ++ next) then
    if let .ok (h, rest) := Syntax.Parse.Packages.splitHeader toks then
      if let some t := rest.find? (·.tok != .newline) then
        match t.tok with
        | .eof | .ident "import" | .ident "public" | .ident "package" => pure ()
        | _ => return h
  return headerOf text

/-- Does a source of `dir` import `std` (`import std..` or `public import std..`)? -/
def importsStd (dir : FilePath) : IO Bool := do
  for (f, _) in ← sourcesOf dir do
    if (headerOfQuick (← IO.FS.readFile f)).imports.any (·.path.head? == some "std") then return true
  return false

/-- The toolchain's `std` (SPEC-v3 §8.1): one version per toolchain. When the toolchain has
one, a `std` in `[deps]` is replaced by it, and a package that imports `std` without listing
it gets it, as every Rust crate gets the `std` of its compiler. Package `std` itself and
builds with no toolchain `std` keep their manifests. -/
def withToolchainStd (dir : FilePath) (m : Manifest) (extraStd : Bool := false) : IO Manifest := do
  if m.name == some "std" then return m
  let some s ← Toolchain.stdDir | return m
  let others := m.deps.filter (·.name != "std")
  let wants := extraStd || m.deps.any (·.name == "std") || (← importsStd dir)
  return { m with deps := others ++ (if wants then [{ name := "std", path := some s.toString }] else []) }

def readManifest (dir : FilePath) (extraStd : Bool := false) : IO Manifest := do
  let f := dir / manifestFile
  let shown ← display f
  unless ← f.pathExists do throw (IO.userError s!"{shown}: no such file")
  match parseManifest shown (← IO.FS.readFile f) with
  | .ok m => withToolchainStd dir m extraStd
  | .error e => throw (IO.userError e)

/-- The nearest directory at or above `dir` that has a `clever.toml`. -/
partial def findManifestUp (dir : FilePath) : IO (Option FilePath) := do
  let real ← try IO.FS.realPath dir catch _ => pure dir
  if ← (real / manifestFile).pathExists then return some real
  match real.parent with
  | some p => if p == real then return none else findManifestUp p
  | none => return none

/-- Where a dependency of the package in `fromDir` lives, its hash checked. -/
def depDir (fromDir : FilePath) (d : Dep) : IO FilePath := do
  let dir ← match d.path with
    | some p => pure (if (p : FilePath).isAbsolute then (p : FilePath) else fromDir / p)
    | none =>
      let s ← storeDir (d.hash.getD "")
      unless ← (s / manifestFile).pathExists do
        throw (IO.userError s!"dependency `{d.name}` ({d.hash.getD ""}) is not in the store; run `clever fetch`")
      pure s
  unless ← (dir / manifestFile).pathExists do
    throw (IO.userError s!"dependency `{d.name}`: no {manifestFile} in {← display dir}")
  if let some h := d.hash then
    let got ← contentHash dir
    if got != h then
      throw (IO.userError s!"dependency `{d.name}` in {← display dir} has content hash {got}, but the manifest pins {h}")
  try IO.FS.realPath dir catch _ => pure dir

/-- Does a package declare an `extern` (a link symbol, which keeps its name in every
version, so two versions of the package cannot coexist)? -/
def declaresExtern (files : List FilePath) : IO Bool := do
  for f in files do
    let t ← IO.FS.readFile f
    if (t.splitOn "extern fun").length > 1 || (t.splitOn "extern \"").length > 1 then return true
  return false

/-- The name of an isolated second version of package `n` with content hash `h`. -/
def isolatedName (n h : String) : String := s!"{n}__{((h.drop 7).take 8).toString}"

/-- The `[override]` snippet that unifies package `n` on the version in `dir` (hash `h`). -/
def overrideHint (root : FilePath) (n : String) (dir : FilePath) (h : String) : IO String := do
  let rootReal ← try IO.FS.realPath root catch _ => pure root
  let rel := (← display dir)
  let key := if n.contains '.' then "\"" ++ n ++ "\"" else n
  let _ := rootReal
  return s!"[override]\n{key} = {"{"} path = \"{rel}\", hash = \"{h}\" }"

/-- Every package reachable through `[deps]` from a manifest (in `dir`), the manifest's own
package (if it has one) first.

Conflicts (two references to one package name that find different directories) are
resolved deterministically, in three layers:

1. **content-hash identity**: when both directories have the same content hash, they are
   one package (the first found is used);
2. **`[override]`** in the root manifest: every reference to the package, transitively, uses
   the overriding one (its `hash`, if given, is checked) — and `clever lock` then records the
   surface of what every caller uses of it;
3. **isolation**: a later, different version gets the name `name__<hash8>`, its own symbols,
   and the requesting packages see it under the name they import (`deps=name=name__<hash8>`
   in the combined source). `Pkg.resolve` refuses the build when a requesting package exposes
   the version's types in its public API (the two versions would meet), naming both hashes,
   the requesters and the `[override]` that unifies them. Package `std` and packages that
   declare an `extern` are never isolated: their conflict is an error at once. -/
partial def collect (dir : FilePath) (m : Manifest)
    (override : List (String × FilePath) := []) : IO (List PkgInfo) := do
  let mut out : Array PkgInfo := #[]
  if let some n := m.name then
    let srcs ← sourcesOf dir
    out := out.push { name := n, dir, manifest := m, files := srcs.map (·.1), mods := srcs }
  -- the root's `[override]`s, resolved against the root
  let mut ovs : List (String × FilePath) := override
  for o in m.overrides do
    unless ovs.any (·.1 == o.name) do
      ovs := ovs ++ [(o.name, ← depDir dir o)]
  -- (requester index in `out`, or none for a root without a package; from directory; dep)
  let mut queue : List (Option Nat × FilePath × Dep) := m.deps.map ((if m.name.isSome then some 0 else none), dir, ·)
  -- requester index ↦ its resolved dependency entries
  let mut entries : Std.HashMap Nat (List String) := {}
  let mut rootEntries : List String := []
  -- requester names per package index (for messages)
  while !queue.isEmpty do
    let (req, from_, d) := queue.head!
    queue := queue.tail
    let ddir ← match ovs.find? (·.1 == d.name) with
      | some (_, p) => pure p
      | none => depDir from_ d
    let ddir ← try IO.FS.realPath ddir catch _ => pure ddir
    -- the versions of `d.name` found so far
    let versions := (out.toList.zipIdx).filter fun (p, _) =>
      p.name == d.name || p.name.startsWith (d.name ++ "__")
    let mut chosen : Option Nat := (versions.find? (·.1.dir == ddir)).map (·.2)
    if chosen.isNone && !versions.isEmpty then
      -- layer 1: the same content at another path is the same package
      let h ← contentHash ddir
      for (p, i) in versions do
        let ph ← match p.hash with
          | some x => pure x
          | none => contentHash p.dir
        out := out.set! i { p with hash := some ph }
        if ph == h && chosen.isNone then chosen := some i
      if chosen.isNone then
        -- layer 3: an isolated version (layer 2, `[override]`, was applied above)
        let (p0, _) := versions.head!
        let srcs ← sourcesOf ddir
        let files := srcs.map (·.1)
        if d.name == "std" || (← declaresExtern files) || (← declaresExtern p0.files) then
          let why := if d.name == "std" then "the standard library has one version per build"
            else "it declares an `extern` (a link symbol shared by every version)"
          throw (IO.userError (s!"dependency conflict: package `{d.name}` is required at two different content hashes and cannot be isolated ({why}):\n" ++
            s!"  {p0.hash.getD ""} at {← display p0.dir}\n  {h} at {← display ddir}\n" ++
            s!"unify them in the root clever.toml:\n{← overrideHint dir d.name p0.dir (p0.hash.getD "")}"))
        let dm ← readManifest ddir
        unless dm.name == some d.name do
          throw (IO.userError s!"dependency `{d.name}`: {← display (ddir / manifestFile)} declares package `{dm.name.getD "(none)"}`")
        let iso := isolatedName d.name h
        out := out.push { name := iso, dir := ddir, manifest := dm, files, mods := srcs, hash := some h }
        let k := out.size - 1
        chosen := some k
        queue := queue ++ dm.deps.map (some k, ddir, ·)
    let idx ← match chosen with
      | some i => pure i
      | none =>
        let dm ← readManifest ddir
        unless dm.name == some d.name do
          throw (IO.userError s!"dependency `{d.name}`: {← display (ddir / manifestFile)} declares package `{dm.name.getD "(none)"}`")
        let srcs ← sourcesOf ddir
        out := out.push { name := d.name, dir := ddir, manifest := dm, files := srcs.map (·.1), mods := srcs }
        let k := out.size - 1
        queue := queue ++ dm.deps.map (some k, ddir, ·)
        pure k
    let target := out[idx]!.name
    let entry := if target == d.name then d.name else s!"{d.name}={target}"
    match req with
    | some r => entries := entries.insert r ((entries.getD r []) ++ [entry])
    | none => rootEntries := rootEntries ++ [entry]
  let _ := rootEntries
  return (out.toList.zipIdx).map fun (p, i) => { p with depEntries := entries.getD i [] }

/-- A textual `import "path"` line (SPEC-v1), if `line` is one. -/
def textualImport (line : String) : Option String :=
  let t := line.trimAscii.toString
  if !t.startsWith "import \"" then none else
  match (t.drop 8).toString.splitOn "\"" with
  | path :: _ :: [] => if path != "" then some path else none
  | _ => none

/-- Does `pat` (non-empty) occur in `b`? -/
def hasBytes (b pat : ByteArray) : Bool := Id.run do
  if pat.size == 0 || b.size < pat.size then return pat.size == 0
  let p0 := pat[0]!
  for i in [0:b.size - pat.size + 1] do
    if b[i]! == p0 then
      let mut ok := true
      for j in [1:pat.size] do
        if b[i + j]! != pat[j]! then
          ok := false
          break
      if ok then return true
  return false

/-- Refuse textual imports, naming the package import to write. -/
def refuseTextual (file : FilePath) (text : String) : IO Unit := do
  -- no `import "` anywhere: no line can be a textual import (one pass over the bytes)
  unless hasBytes text.toUTF8 "import \"".toUTF8 do return
  let mut ln := 0
  for line in text.splitOn "\n" do
    ln := ln + 1
    let some rel := textualImport line | continue
    let target := (file.parent.getD ".") / rel
    let hint ← try
        let h := headerOf (← IO.FS.readFile target)
        match h.pkg with
        | some (_, p) => pure s!"write `import {p}.*` or `import {p}.{"{"}names}` and list `{p}` in [deps] of clever.toml"
        | none => pure s!"put {rel} in a package (a directory with clever.toml whose files start with `package <name>`) and import it"
      catch _ => pure "put the file in a package and import it"
    throw (IO.userError s!"{← display file}:{ln}:1: textual `import \"{rel}\"` was replaced by package imports (SPEC-v3 §8.1): {hint}")

/-- The files of a build as a combined source (`Pkg.Resolve`). `entry` is the program's
first file; `rootPkg` its package (`""` for a single file); `pkgs` every package. When
`entryText?` is given (e.g. an editor buffer in `clever lsp`), it replaces the entry file's
bytes on disk. -/
def combine (entry : FilePath) (rootPkg : String) (rootDeps : List String) (mode : String)
    (pkgs : List PkgInfo) (entryMod : String := "") (entryText? : Option String := none) :
    IO String := do
  let entryReal ← try IO.FS.realPath entry catch _ => pure entry
  let mut out ← match entryText? with
    | some t => pure t
    | none => IO.FS.readFile entry
  refuseTextual entry out
  for p in pkgs do
    for f in p.files do
      let real ← try IO.FS.realPath f catch _ => pure f
      if real == entryReal then continue
      let text ← IO.FS.readFile f
      refuseTextual f text
      -- real paths (when not below the working directory), so paths in one build compare
      let mod := ((p.mods.find? (·.1 == f)).map (·.2)).getD ""
      out := out ++ "\n" ++ fileMarker p.name p.depEntries (← display real) p.hash mod ++ "\n" ++ text
  out := out ++ "\n" ++ entryMarker rootPkg rootDeps mode (← display entryReal) entryMod ++ "\n"
  return out

/-- When `dir` is `src/` of a package (`srcMode`) or below it: the package's directory and
the module `dir` is. -/
partial def srcRootOf (dir : FilePath) : IO (Option (FilePath × String)) := do
  let real ← try IO.FS.realPath dir catch _ => pure dir
  let rec up (d : FilePath) (mod : List String) (fuel : Nat) : IO (Option (FilePath × String)) := do
    if fuel == 0 then return none
    if d.fileName == some "src" then
      if let some p := d.parent then
        if (← (p / manifestFile).pathExists) && (← srcMode p) then return some (p, "/".intercalate mod)
    match d.parent, d.fileName with
    | some p, some n => if p == d then return none else up p (n :: mod) (fuel - 1)
    | _, _ => return none
  if ← (real / manifestFile).pathExists then return none
  up real [] 64

/-- `--consensus` (SPEC-v3 §5.7): the build is consensus code, as if the program (the root
package's entry file) declared `@consensus`. Set by `main` before any command runs; read by
every load below, so `clever build` and the test runner see it as `clever c` does. -/
initialize consensusBuild : IO.Ref Bool ← IO.mkRef false

/-- `src` marked as consensus code (`markConsensus`) when the build is: `--consensus`, or
`[build] consensus = true` in the root package's manifest (`manifest`, SPEC-v3 §8.2). -/
def withConsensus (manifest : Bool) (src : String) : IO String := do
  return if manifest || (← consensusBuild.get) then markConsensus src else src

/-- Load the program rooted at `file` using `text` as its contents (instead of reading `file`
from disk): the text itself when it uses no package, else the combined source of its build.
`override` replaces dependency directories (update review). -/
def loadSourceText (file : String) (text : String)
    (override : List (String × FilePath) := []) : IO String := do
  let path : FilePath := file
  let h ← match headerResult text with
    | .ok h => pure h
    | .error e =>
      refuseTextual path text
      throw (IO.userError e)
  let textImportsStd := h.imports.any (·.path.head? == some "std")
  if h.pkg.isNone && h.imports.isEmpty then
    refuseTextual path text
    return ← withConsensus false text
  let dir0 := path.parent.getD "."
  match h.pkg with
  | some (_, name) =>
    -- the package: `clever.toml` beside the file, or above the `src/` the file is below
    let (dir, entryMod) ← match ← srcRootOf dir0 with
      | some r => pure r
      | none =>
        -- a `[[bin]]` or `[[test]]` entry outside `src/` (tests/t.clvr) of a package that
        -- keeps its sources in `src/`: a program of the root module, not a file of the package
        if ← (dir0 / manifestFile).pathExists then pure (dir0, "") else
        match ← findManifestUp dir0 with
        | some up => if ← srcMode up then pure (up, "") else pure (dir0, "")
        | none => pure (dir0, "")
    unless ← (dir / manifestFile).pathExists do
      throw (IO.userError s!"{← display path}: `package {name}` needs a {manifestFile} with `name = \"{name}\"` in {← display dir}")
    let m ← readManifest dir textImportsStd
    unless m.name == some name do
      throw (IO.userError s!"{← display path}: the file says `package {name}` but {← display (dir / manifestFile)} is package `{m.name.getD "(none)"}`")
    let t0 ← IO.monoNanosNow
    let pkgs ← collect dir m override
    let t1 ← IO.monoNanosNow
    let r ← combine path name (m.deps.map (·.name)) "file" pkgs entryMod (some text)
    let r ← withConsensus m.consensus r
    if (← IO.getEnv "CLEVER_LOAD_TIMING") == some "1" then
      IO.eprintln s!"  [load] collect {(t1 - t0) / 1000000} ms, combine {((← IO.monoNanosNow) - t1) / 1000000} ms"
    return r
  | none =>
    let dir := dir0
    let found ← findManifestUp dir
    -- a single file that imports only `std` needs no manifest: the toolchain's `std` is its dependency
    let (mdir, m) ← match found with
      | some mdir => pure (mdir, ← readManifest mdir textImportsStd)
      | none =>
        let std ← Toolchain.stdDir
        if std.isSome && textImportsStd then
          pure (dir, ← withToolchainStd dir {} true)
        else
          throw (IO.userError s!"{← display path}: `import` needs a {manifestFile} with [deps] in this directory or above")
    let t0 ← IO.monoNanosNow
    let pkgs ← collect mdir m override
    let t1 ← IO.monoNanosNow
    let deps := m.deps.map (·.name) ++ (m.name.map ([·])).getD []
    let r ← combine path "" deps "file" pkgs "" (some text)
    let r ← withConsensus m.consensus r
    if (← IO.getEnv "CLEVER_LOAD_TIMING") == some "1" then
      IO.eprintln s!"  [load] collect {(t1 - t0) / 1000000} ms, combine {((← IO.monoNanosNow) - t1) / 1000000} ms"
    return r

/-- Read the program rooted at `file`: the file itself when it uses no package, else the
combined source of its build. `override` replaces dependency directories (update review). -/
def loadSource (file : String) (override : List (String × FilePath) := []) : IO String := do
  loadSourceText file (← IO.FS.readFile file) override

/-- The combined source of a whole package (`clever build`, `clever lock`): every file of
the package in `dir` is a root. -/
def loadPackage (dir : FilePath) (override : List (String × FilePath) := []) :
    IO (String × Manifest × List PkgInfo) := do
  let m ← readManifest dir
  let some name := m.name
    | throw (IO.userError s!"{← display (dir / manifestFile)} has no [package]: a workspace manifest is not built as a package")
  let real ← try IO.FS.realPath dir catch _ => pure dir
  let pkgs ← collect real m override
  let some first := (pkgs.headD default).files.head?
    | throw (IO.userError s!"package `{name}` in {← display dir} has no .clvr file")
  let firstMod := (((pkgs.headD default).mods.find? (·.1 == first)).map (·.2)).getD ""
  let src ← combine first name (m.deps.map (·.name)) "package" pkgs firstMod
  let src ← withConsensus m.consensus src
  return (src, m, pkgs)

end Clever.Pkg
