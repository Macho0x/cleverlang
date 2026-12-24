import Std.Internal.UV.System
import Clever.Prelude.System
import Clever.Gpu.Check
import Clever.Backend.GpuReflection
import Clever.Toolchain
import Clever.Syntax.Parser
import Clever.Syntax.Tests
import Clever.Syntax.Print
import Clever.Pkg.Load
import Clever.Macro
import Clever.Pkg.Lock
import Clever.Core.Elab
import Clever.Core.Effects
import Clever.Core.Caps
import Clever.Core.Native
import Clever.Core.Ownership
import Clever.Core.Moves
import Clever.Core.Secrecy
import Clever.Core.ParOutline
import Clever.Core.StackCost
import Clever.Flow.StackSlots
import Clever.Flow.Lower
import Clever.Flow.Legalize
import Clever.Flow.Optimize
import Clever.Flow.TailRec
import Clever.Flow.TailCall
import Clever.Core.Hints
import Clever.Flow.CopySplit
import Clever.Flow.DataFold
import Clever.Flow.Sched
import Clever.Flow.NoAbort
import Clever.Flow.Interp
import Clever.Flow.InterpFast
import Clever.Backend.C
import Clever.Backend.Sandbox
import Clever.Backend.WasmDirect
import Clever.Backend.WasmSound
import Clever.Backend.LeanModel
import Clever.Backend.WGSL
import Clever.Backend.SPIRV
import Clever.Backend.Js
import Clever.Backend.Metal
import Clever.Backend.Cuda
import Clever.Core.Kernel
import Clever.Kernel.Script

/-!
# Clever.Driver — pipeline wiring

```
src ─parse─▶ AST ─elab─▶ Core ─ownership─▶ Core ─lower─▶ Flow ─optimize─▶ Flow ─legalize t─▶ Flow_t ─▶ backend
                           └──────────────────────────────▶ LeanModel
```
Every stage returns `Except String`; stage errors are `"line:col: message"` or a plain
message. `Driver.formatError` prefixes the file name. Also parses `clever run` arguments
(`parseValue`).

Owner: integrator.
-/

namespace Clever.Driver

open Clever.Core (Value Ty Width RecordEnv)
open Clever.Flow (Target)

/-- Strip a `.clvr` (canonical) or `.clv` (legacy) suffix from a path. -/
def stripSourceExt (file : String) : String :=
  if file.endsWith ".clvr" then (file.dropEnd 5).toString
  else if file.endsWith ".clv" then (file.dropEnd 4).toString
  else file

/-- One message: `file:line:col: msg` when positioned, `file: msg` otherwise. -/
def formatOne (file : String) (e : String) : String :=
  -- an error inside another file of a package build already names it (`Pkg.relocate`)
  let head := (e.splitOn " ").headD ""
  if (head.splitOn ".clvr:").length > 1 || (head.splitOn ".clv:").length > 1 then e else
  match e.toList.head? with
  | some c => if c.isDigit then s!"{file}:{e}" else s!"{file}: {e}"
  | none => s!"{file}: error"

/-- Every message of an error string (`Diag`, SPEC-v3 §7.10) by `formatOne`, one per line,
sorted by position, at most `Diag.cap` of them. -/
def formatError (file : String) (e : String) : String :=
  let ms := Diag.forDisplay e
  let ms := if ms.isEmpty then [e.replace Diag.sep "" |>.replace Diag.poison ""] else ms
  let shown := (ms.take Diag.cap).map (formatOne file)
  let more := ms.length - Diag.cap
  "\n".intercalate (shown ++
    (if more > 0 then [s!"{file}: {more} more error{if more == 1 then "" else "s"} not shown"]
     else []))

/-! ## "Missing import" help (SPEC-v3 §7.10)

An unknown function, name or type that a package of the library (`lib/*`, next to the
compiler's checkout or in the working directory) declares gets a help line naming the import
to write. -/

/-- The name in a message `unknown function|name|type `X``, if it is one without help. -/
def unknownNameIn? (m : String) : Option String :=
  if (m.splitOn "\n  help:").length > 1 then none else
  ["unknown function `", "unknown name `", "unknown type `"].findSome? fun pre =>
    match m.splitOn pre with
    | [_, rest] => match rest.splitOn "`" with
      | n :: _ => if n.isEmpty || n.contains '.' then none else some n
      | [] => none
    | _ => none

/-- The public name a source line declares (`fun n(`, `data n(`, `const n:`, ..), if any. -/
def declaredPublic? (line : String) : Option String := Id.run do
  let mut ws := (line.splitOn " ").filter (· != "")
  if ws.head? == some "private" || ws.head? == some "internal" then return none
  let mods := ["export", "public", "transparent", "inline", "pure", "partial", "const", "value",
    "cap", "suspend", "comptime"]
  while (ws.head?.map mods.contains).getD false do
    -- `const n: T` is a declaration, `const fun n(..)` a modifier
    if ws.head? == some "const" && ws.length > 1 && ws[1]! != "fun" then break
    ws := ws.tail
  match ws with
  | kw :: rest :: _ =>
    if !["fun", "data", "enum", "const", "class", "trait"].contains kw then return none
    let name := (rest.splitOn "(").headD "" |>.splitOn ":" |>.headD "" |>.splitOn "<" |>.headD ""
    return if name.isEmpty then none else some name
  | _ => return none

/-- May `declaredPublic?` answer for this line? A look at the bytes: the first word of a
declaration is one of a few keywords, and most lines of a library do not start with one. -/
def mayDeclare (line : String) : Bool :=
  let t := line.trimAsciiStart
  ["fun ", "data ", "enum ", "const ", "class ", "trait ", "export ", "public ", "transparent ",
    "inline ", "pure ", "partial ", "value ", "cap ", "suspend ", "comptime "].any (t.startsWith ·)

/-- The library packages: `(package name, directory)` of each `lib/*/clever.toml`. -/
def libPackages : IO (List (String × System.FilePath)) := do
  let tc ← Toolchain.root
  let roots : List System.FilePath := [("lib" : System.FilePath)] ++ (tc.map (fun r => r / "lib")).toList
  let mut out := []
  for r in roots do
    unless ← r.isDir do continue
    for e in ← r.readDir do
      let toml := e.path / "clever.toml"
      unless ← toml.pathExists do continue
      let txt ← IO.FS.readFile toml
      let name := (txt.splitOn "\n").findSome? fun l =>
        if l.startsWith "name" then
          match l.splitOn "\"" with
          | _ :: n :: _ => some n
          | _ => none
        else none
      if let some n := name then
        unless out.any (·.1 == n) do out := out ++ [(n, e.path)]
  return out

/-- The source files of a library package directory, recursively (modules are directories
under `src/`, SPEC-v3 §8.10), sorted, so the first file that declares a name is the same on
every machine: `(path relative to the package, module path, file)`. -/
partial def libFiles (dir : System.FilePath) (rel : List String := []) :
    IO (List (List String × System.FilePath)) := do
  let es ← try dir.readDir catch _ => pure #[]
  let es := es.qsort (fun a b => a.fileName < b.fileName)
  let mut files := []
  let mut dirs := []
  for e in es do
    if ← e.path.isDir then
      -- at the top only `src/` holds modules; a nested package (its own clever.toml) is
      -- not part of this one
      if (!rel.isEmpty || e.fileName == "src") && !(← (e.path / "clever.toml").pathExists) then
        dirs := dirs ++ [e]
    else if e.path.extension == some "clvr" || e.path.extension == some "clv" then
      files := files ++ [(rel ++ [e.fileName], e.path)]
  for d in dirs do files := files ++ (← libFiles d.path (rel ++ [d.fileName]))
  return files

/-- The import that brings the public name `n` of package `pn` declared in the file at `rel`
(relative to the package): `import pn.n` for the package's root module (a file at its top
or directly in `src/`), `import pn.m.{n}` for module `m` (the directories under `src/`). -/
def importSuggestion (pn n : String) (rel : List String) : String :=
  let dirs := rel.dropLast
  let mods := if dirs.head? == some "src" then dirs.drop 1 else dirs
  if mods.isEmpty then s!"import {pn}.{n}" else s!"import {pn}.{".".intercalate mods}.\{{n}}"

/-- Every public name the library packages declare, with the package and the file (relative to
it) that declares it first: each line of the library is read once, however many names are
unknown. -/
def libIndex : IO (Std.HashMap String (String × List String)) := do
  let mut ix : Std.HashMap String (String × List String) := {}
  for (pn, dir) in ← (try libPackages catch _ => pure []) do
    for (rel, path) in ← libFiles dir do
      for l in (← IO.FS.readFile path).splitOn "\n" do
        if mayDeclare l then
          if let some n := declaredPublic? l then ix := ix.insertIfNew n (pn, rel)
  return ix

/-- `e` with a help line on each unknown name some library package declares. -/
def withImportHelp (e : String) : IO String := do
  let ms := Diag.split e
  unless ms.any (unknownNameIn? · |>.isSome) do return e
  let ix ← libIndex
  let ms := ms.map fun m =>
    match (unknownNameIn? m).bind fun n => (ix.get? n).map (n, ·) with
    | none => m
    | some (n, pn, rel) =>
      Diag.withHelp m s!"package `{pn}` declares `{n}` ({"/".intercalate rel}): `{importSuggestion pn n rel}`, with `{pn}` in the `[deps]` of clever.toml"
  return Diag.join ms

/-! ## Packages (SPEC-v3 §8.1)

`loadSource` reads a program: the file itself, or, when it starts with `package` or
`import` lines, the combined source of its build (`Pkg.Load`), which `parse` resolves into
one program (`Pkg.Resolve`). The textual `import "file.clv"` of SPEC-v1 is an error that
names the package import to write. -/

/-- `F.gen.clvr` for `F.clvr` (or `F.gen.clv` for legacy `F.clv`): the materialised `generate` expansions (SPEC-v3 §7.4). -/
def genFileOf (file : String) : String :=
  if file.endsWith ".clvr" then (file.dropEnd 5).toString ++ ".gen.clvr"
  else if file.endsWith ".clv" then (file.dropEnd 4).toString ++ ".gen.clv"
  else file ++ ".gen.clvr"

/-- `--consensus` (SPEC-v3 §5.7): `Pkg.consensusBuild`, which every load reads. -/
abbrev consensusBuild : IO.Ref Bool := Pkg.consensusBuild

/-- The programs `loadSource` read in this process, when `loadMemoOn` is set (by `main`, for
the one-shot compile commands `clever c` and `clever wasm`; never for `clever lsp`, which
reads files again after the editor changed them). -/
initialize loadMemo : IO.Ref (List (String × String)) ← IO.mkRef []
initialize loadMemoOn : IO.Ref Bool ← IO.mkRef false

/-- Read `file` as a program (see above). Throws on an unreadable file or a bad package.
A single-file program with `generate` lines (SPEC-v3 §7.4) gets its expansions appended,
after checking that they equal the checked-in `F.gen.clv`. -/
private def finishLoadSource (file src : String) : IO String := do
  if Pkg.isCombined src then
    -- package builds do not run macros yet (SPEC-v3 §7.9)
    return src
  match Macro.expand src "" with
  | .error e => throw (IO.userError e)
  | .ok (_, "") => return src
  | .ok (blanked, gen) =>
    let genPath := genFileOf file
    let onDisk ← try IO.FS.readFile genPath catch _ => pure ""
    if onDisk != gen then
      throw (IO.userError s!"{genPath} is out of date with the `generate` lines of {file}; run `clever gen --update {file}`")
    return blanked ++ s!"\n// ---- generated: {genPath} ----\n" ++ gen

def loadSource (file : String) : IO String := do
  -- a command reads its program once: `@budget` (`Cli.Trust.checkBudget`) and the trust
  -- report read it again after the build, and get the text the build compiled
  unless ← loadMemoOn.get do return ← finishLoadSource file (← Pkg.loadSource file)
  let key := s!"{file}\x00{← consensusBuild.get}"
  if let some src := (← loadMemo.get).lookup key then return src
  let src ← finishLoadSource file (← Pkg.loadSource file)
  loadMemo.modify ((key, src) :: ·)
  return src

/-- Like `loadSource`, but uses `text` as the contents of `file` (for `clever lsp`, where
the editor's buffer may differ from disk or not be saved yet). -/
def loadSourceText (file text : String) : IO String := do
  finishLoadSource file (← Pkg.loadSourceText file text)

/-! ## The intrinsic prelude (SPEC-v1 §8.1)

`Clever/Prelude/hw.clvr` is embedded in the compiler. A program gets the prelude
declarations it names, and the ones those name in turn, appended after its own; a program
that names none is unchanged. "Names" is decided on tokens: an identifier anywhere in the
program equal to a prelude declaration's name. A program that declares a name itself keeps
its own declaration, unless a prelude function it uses needs that name (an error).
`@hw` is accepted only in the prelude. -/

/-- The text of `Clever/Prelude/hw.clvr`. (`include_str` is not a tracked input: edit this
comment with the file, rev 8.) -/
def hwPrelude : String := include_str "Prelude/hw.clvr"

/-- The text of `Clever/Prelude/gpu.clvr`: the GPU intrinsics (warp reductions, half
precision; `Prim/GpuHw.lean`), part of the same prelude. (`include_str` is not a tracked
input: edit this comment with the file, rev 8.) -/
def gpuPrelude : String := include_str "Prelude/gpu.clvr"

/-- Identifiers of a token stream. -/
def identsOf (toks : Array Syntax.Token) : List String :=
  toks.toList.filterMap fun t => match t.tok with | .ident n => some n | _ => none

/-- The identifiers of a token stream, as a set (`finishParse` builds it once). -/
def identSet (toks : Array Syntax.Token) : Std.HashSet String :=
  toks.foldl (fun s t => match t.tok with | .ident n => s.insert n | _ => s) {}

/-- Does the token stream name one of `names`? (`(identsOf toks).any names.contains`, through
`ids?`, the stream's `identSet`, when given.) -/
def mentions (ids? : Option (Std.HashSet String)) (toks : Array Syntax.Token)
    (names : List String) : Bool :=
  match ids? with
  | some ids => names.any ids.contains
  | none => (identsOf toks).any names.contains

/-- The text of `Clever/Prelude/text.clvr`: the string formatters and UTF-8 checks (SPEC-v3
§2.2, §2.7). It is part of the same prelude; a program that has a string template or names
`String` uses the functions its desugaring calls. (`include_str` is not a tracked input: edit
this comment with the file, rev 13.) -/
def textPrelude : String := include_str "Prelude/text.clvr"

/-- The prelude functions a program uses without naming them: the template formatters
when it has a template, the UTF-8 checks when it names `String` or `Codec`. -/
def implicitPreludeNames (toks : Array Syntax.Token) : List String :=
  let tpl := toks.any fun t => match t.tok with | .strLit _ (_ :: _) => true | _ => false
  -- the codec prelude's `String` impl checks UTF-8 too
  let str := toks.any fun t => match t.tok with
    | .ident "String" | .ident "isUtf8" | .ident "Codec" | .ident "Scale" | .ident "Decoded"
    | .ident "DecodeError" | .ident "scaleEncode" | .ident "scaleDecode" => true
    | .attr "derive" (some a) => (a.splitOn "Codec").length > 1
    | _ => false
  let wantShow := toks.any fun t => match t.tok with
    | .ident "Show" => true
    | .attr "derive" (some a) => (a.splitOn ",").any (·.trim == "Show")
    | _ => false
  (if tpl || wantShow then ["strFmtU64", "strFmtU128", "strFmtI64", "strFmtI128", "strFmtBool", "strFmtHex"]
   else []) ++ (if str then ["strIsUtf8", "strCheckUtf8"] else []) ++
  (if wantShow then ["strFmtJson"] else [])

/-- `prog` with the prelude declarations it uses appended. `src` is its source text. -/
def withPrelude (prog : Syntax.Program) (src : String)
    (toks? : Option (Array Syntax.Token) := none) : Except String Syntax.Program := do
  let userToks ← match toks? with
    | some t => pure t
    | none => Syntax.Lexer.tokenize src
  let hwToks ← Syntax.Lexer.tokenize hwPrelude
  let gpuToks ← Syntax.Lexer.tokenize gpuPrelude
  let textToks ← Syntax.Lexer.tokenize textPrelude
  let hwPre ← (Syntax.Parser.parseTokens hwToks).mapError (s!"Clever/Prelude/hw.clvr:" ++ ·)
  let gpuPre ← (Syntax.Parser.parseTokens gpuToks).mapError (s!"Clever/Prelude/gpu.clvr:" ++ ·)
  let textPre ← (Syntax.Parser.parseTokens textToks).mapError (s!"Clever/Prelude/text.clvr:" ++ ·)
  -- the identifiers of each prelude declaration: its tokens up to the next declaration
  let declIdents (toks : Array Syntax.Token) (pre : Syntax.Program) : List (Syntax.Decl × List String) :=
    let starts := pre.decls.map (·.pos)
    let ends := (starts.drop 1).map some ++ [none]
    (pre.decls.zip ends).map fun ((d : Syntax.Decl), (stop : Option Pos)) =>
      let inside := toks.filter fun (t : Syntax.Token) =>
        !t.pos.lt d.pos && (stop.map fun p => t.pos.lt p).getD true
      -- `@native(g)` names `g` (SPEC-v1 §8.5): the alternative comes with its reference
      let natives := inside.toList.filterMap fun (t : Syntax.Token) => match t.tok with
        | .attr "native" (some g) => some g
        | _ => none
      (d, identsOf inside ++ natives)
  let decls := declIdents hwToks hwPre ++ declIdents gpuToks gpuPre ++ declIdents textToks textPre
  let own := prog.decls.map (·.name)
  -- (duplicates are erased last: the list of a program's identifiers is long, its distinct
  -- prelude names are few)
  let declNames : Std.HashSet String := decls.foldl (fun s d => s.insert d.1.name) {}
  let mut want := (((identsOf userToks) ++ implicitPreludeNames userToks).filter fun n =>
    declNames.contains n && !own.contains n).eraseDups
  let mut taken : List String := []
  while !want.isEmpty do
    let n := want.head!
    want := want.tail
    if taken.contains n then continue
    taken := taken ++ [n]
    let some (_, ids) := decls.find? (·.1.name == n) | continue
    for m in ids.eraseDups do
      if m != n && decls.any (·.1.name == m) && !taken.contains m then
        if own.contains m then
          throw s!"`{m}` is declared by the intrinsic prelude (Clever/Prelude/hw.clvr) and used by `{n}`; rename the program's `{m}`"
        want := want ++ [m]
  -- the helpers of each `Map<K, V>` / `Set<K>` the program names (SPEC-v3 §2.2)
  let mut maps : List Syntax.Decl := []
  -- the types of the program with an `Ord` impl (derived or written): keys of ordered maps
  let ordered := prog.decls.filterMap fun d => match d with
    | .data dd => if dd.derives.any (·.2 == "Ord") then some dd.name else none
    | .enum ed => if ed.derives.any (·.2 == "Ord") then some ed.name else none
    | .impl i => match i.trait, i.head with
      | "Ord", .named _ n => some n
      | _, _ => none
    | _ => none
  for (k, v) in Core.MapGen.instancesOf userToks own ordered do
    -- a wide map (SPEC-v3 §2.13): its record and helpers over the tree of `Map<K, U64>`
    let src := match v with
      | some w =>
        if w.startsWith "wide:" then Core.MapGen.wideSource k (w.drop 5).toString
        else if w.startsWith "ord:" then Core.MapGen.ordSource k (some (w.drop 4).toString)
        else if w == "ordset:" then Core.MapGen.ordSource k none
        else Core.MapGen.source k v
      | none => Core.MapGen.source k v
    let p ← (Syntax.Parser.parseProgram src).mapError
      (s!"internal error in the helpers of {if v.isSome then "Map" else "Set"}<{k}, ..>: " ++ ·)
    maps := maps ++ p.decls
  if taken.isEmpty && maps.isEmpty then return prog
  return { prog with decls := prog.decls ++ (decls.filter fun (d, _) => taken.contains d.name).map (·.1) ++ maps }

/-- The text of `Clever/Prelude/ord.clvr`: `Ordering`, `Eq`, `Ord` (with their laws) and their impls for
integers and `Bool` (SPEC-v3 §3.4, §3.6); the `Eq` laws of `Bool` and the unsigned impls carry
Clever proofs (§9.3). (`include_str` is not a tracked input: edit this comment with the file, rev 2.) -/
def ordPrelude : String := include_str "Prelude/ord.clvr"

/-- The text of `Clever/Prelude/ord_text.clvr`: `Eq` and `Ord` of `String` and `Bytes` (SPEC-v3
§2.13), their laws proven by `clever_text_laws`. (`include_str` is not a tracked input: edit
this comment with the file, rev 3.) -/
def ordTextPrelude : String := include_str "Prelude/ord_text.clvr"

/-- `prog` with `Clever/Prelude/ord.clvr` and `Clever/Prelude/ord_text.clvr` appended when it
names `Eq`, `Ord` or `Ordering` or derives a trait, and declares none of the three itself; a
program that does neither is unchanged. -/
def withOrdPrelude (prog : Syntax.Program) (src : String)
    (toks? : Option (Array Syntax.Token) := none) (ids? : Option (Std.HashSet String) := none) :
    Except String Syntax.Program := do
  let names := ["Eq", "Ord", "Ordering"]
  if prog.decls.any fun d => names.contains d.name then return prog
  let derives := prog.decls.any fun d => match d with
    | .data dd => !dd.derives.isEmpty
    | .enum ed => !ed.derives.isEmpty
    | _ => false
  let userToks ← match toks? with
    | some t => pure t
    | none => Syntax.Lexer.tokenize src
  unless derives || mentions ids? userToks names do return prog
  let pre ← (Syntax.Parser.parseProgram ordPrelude).mapError (s!"Clever/Prelude/ord.clvr:" ++ ·)
  -- `Eq`/`Ord` of `String` and `Bytes` (SPEC-v3 §3.4 builtin impls, §2.13: `Buf<String>`
  -- sorts) with the rest: whether a program has them must not depend on how its text names
  -- the types (an inferred `same(a, b)` with `a: String` names none)
  let text ← (Syntax.Parser.parseProgram ordTextPrelude).mapError (s!"Clever/Prelude/ord_text.clvr:" ++ ·)
  return { prog with decls := prog.decls ++ pre.decls ++ text.decls }

/-- The text of `Clever/Prelude/show.clvr`: `Show` and its impls for integers, `Bool`,
`String` and `Bytes` (SPEC-v3 §3.4, §3.6; arrays: `Core.Elab.ensureArrayImpl`). (rev 3) -/
def showPrelude : String := include_str "Prelude/show.clvr"

/-- `prog` with `Clever/Prelude/show.clvr` appended when it names `Show` (a derive does) and
does not declare it; other programs are unchanged. -/
def withShowPrelude (prog : Syntax.Program) (src : String)
    (toks? : Option (Array Syntax.Token) := none) (ids? : Option (Std.HashSet String) := none) :
    Except String Syntax.Program := do
  if prog.decls.any (·.name == "Show") then return prog
  let derives := prog.decls.any fun d => match d with
    | .data dd => dd.derives.any (·.2 == "Show")
    | .enum ed => ed.derives.any (·.2 == "Show")
    | _ => false
  let userToks ← match toks? with
    | some t => pure t
    | none => Syntax.Lexer.tokenize src
  unless derives || mentions ids? userToks ["Show"] do return prog
  let pre ← (Syntax.Parser.parseProgram showPrelude).mapError (s!"Clever/Prelude/show.clvr:" ++ ·)
  return { prog with decls := prog.decls ++ pre.decls }

/-- The text of `Clever/Prelude/codec.clvr`: `Codec<F>`, the format `Scale` and its impls,
`Compact`, `Decoded` and `DecodeError` (SPEC-v3 §3.6), and the impls for heap values.
Lake does not track `include_str`: change this comment when the prelude changes (rev 8). -/
def codecPrelude : String := include_str "Prelude/codec.clvr"

/-- `prog` with `Clever/Prelude/codec.clvr` appended when it names one of its declarations (a
`@derive(Codec<..>)` names `Codec`) and declares none of them; other programs are unchanged. -/
def withCodecPrelude (prog : Syntax.Program) (src : String)
    (toks? : Option (Array Syntax.Token) := none) (ids? : Option (Std.HashSet String) := none) :
    Except String Syntax.Program := do
  let names := ["Codec", "Scale", "Compact", "Decoded", "DecodeError", "CompactInt",
    "scaleEncode", "scaleDecode", "scaleCompactPut", "scaleCompactGet", "codecIsPrefix"]
  if prog.decls.any fun d => names.contains d.name then return prog
  let derives := prog.decls.any fun d => match d with
    | .data dd => dd.derives.any (·.2.startsWith "Codec")
    | .enum ed => ed.derives.any (·.2.startsWith "Codec")
    | _ => false
  let userToks ← match toks? with
    | some t => pure t
    | none => Syntax.Lexer.tokenize src
  unless derives || mentions ids? userToks names do return prog
  let pre ← (Syntax.Parser.parseProgram codecPrelude).mapError (s!"Clever/Prelude/codec.clvr:" ++ ·)
  return { prog with decls := prog.decls ++ pre.decls }

/-- The text of `Clever/Prelude/json.clvr`: `Json` and the helpers of `@derive(Codec<Json>)`
(SPEC-v3 §17.5). (`include_str` is not a tracked input: edit this comment with the file, rev 8.) -/
def jsonPrelude : String := include_str "Prelude/json.clvr"

/-- `prog` with the json prelude appended when it names `Json` or derives `Codec<Json>` (and
declares none of its names), and the tokens with the prelude's, so that the text, codec and
other preludes it uses are found by name afterwards. -/
def withJsonPrelude (prog : Syntax.Program) (toks : Array Syntax.Token) :
    Except String (Syntax.Program × Array Syntax.Token) := do
  let derives := prog.decls.any fun d => match d with
    | .data dd => dd.derives.any (·.2 == "Codec<Json>")
    | .enum ed => ed.derives.any (·.2 == "Codec<Json>")
    | _ => false
  unless derives || toks.any (fun t => match t.tok with | .ident "Json" => true | _ => false) do
    return (prog, toks)
  if prog.decls.any (·.name == "Json") then return (prog, toks)
  let pt ← Syntax.Lexer.tokenize jsonPrelude
  let pre ← (Syntax.Parser.parseTokens pt).mapError (s!"Clever/Prelude/json.clvr:" ++ ·)
  return ({ prog with decls := prog.decls ++ pre.decls }, toks ++ pt)

/-- The text of `Clever/Prelude/io.clvr`: the standard capabilities and `Io` (SPEC-v3 §4.4).
Lake does not track `include_str`: change this file when the prelude changes (rev 32). -/
def ioPrelude : String := include_str "Prelude/io.clvr"

/-- `prog` with every declaration of the io prelude appended when it names any of them
(they refer to each other through extension functions, so they come together). A program
that declares one of those names itself keeps its own declarations and gets none. -/
def withIoPrelude (prog : Syntax.Program) (src : String)
    (toks? : Option (Array Syntax.Token) := none) (ids? : Option (Std.HashSet String) := none) :
    Except String Syntax.Program := do
  let toks ← Syntax.Lexer.tokenize ioPrelude
  let pre ← (Syntax.Parser.parseTokens toks).mapError (s!"Clever/Prelude/io.clvr:" ++ ·)
  let names := pre.decls.map (·.name)
  let own := prog.decls.map (·.name)
  if own.any names.contains then return prog
  let userToks ← match toks? with
    | some t => pure t
    | none => Syntax.Lexer.tokenize src
  let used := mentions ids? userToks names
  if !used then return prog
  return { prog with decls := prog.decls ++ pre.decls.map (SystemIO.mark .ioPrelude) }

/-- The text of `Clever/Prelude/unsafe.clvr`: permission tokens (SPEC-v3 §11.4). (rev 2) -/
def unsafePrelude : String := include_str "Prelude/unsafe.clvr"

/-- `prog` with the declarations of the unsafe prelude when it names `Perm`, `RawPtr` or
`unsafe` (and declares none of the prelude's names itself). -/
def withUnsafePrelude (prog : Syntax.Program) (toks : Array Syntax.Token)
    (ids? : Option (Std.HashSet String) := none) : Except String Syntax.Program := do
  let pre ← (Syntax.Parser.parseProgram unsafePrelude).mapError (s!"Clever/Prelude/unsafe.clvr:" ++ ·)
  let names := pre.decls.map (·.name)
  if prog.decls.any (names.contains ·.name) then return prog
  unless mentions ids? toks ["Perm", "RawPtr", "unsafe"] do return prog
  return { prog with decls := prog.decls ++ pre.decls }

/-- The text of `Clever/Prelude/mmio.clvr`: hardware MMIO capability and barriers.
Lake does not track `include_str`: change this file when the prelude changes (rev 5). -/
def mmioPrelude : String := include_str "Prelude/mmio.clvr"

/-- `prog` with the declarations of the MMIO prelude when it names `Mmio` or `MmioRegion`
(and declares none of the prelude's names itself). -/
def withMmioPrelude (prog : Syntax.Program) (toks : Array Syntax.Token)
    (ids? : Option (Std.HashSet String) := none) : Except String Syntax.Program := do
  let pre ← (Syntax.Parser.parseProgram mmioPrelude).mapError (s!"Clever/Prelude/mmio.clvr:" ++ ·)
  let names := pre.decls.map (·.name)
  if prog.decls.any (names.contains ·.name) then return prog
  unless mentions ids? toks ["Mmio", "MmioRegion"] do return prog
  return { prog with decls := prog.decls ++ pre.decls }

/-- A resolved package build (`Pkg.resolve`) as a surface AST with the prelude
declarations it uses, checked for `@hw` outside the prelude and for `@native` outside the
prelude and package `std` (`Pkg.resolve` checked the packages of a combined source). -/
def finishParse (prog : Syntax.Program) (src : String)
    (toks? : Option (Array Syntax.Token) := none) (keepTests := false) : Except String Syntax.Program := do
  -- in-source tests (SPEC-v3 §8.11) are in no build; `clever test` lowers them
  let prog := if keepTests then prog else Syntax.Tests.strip prog
  for d in prog.decls do
    if let .func f := d then
      if f.hw.isSome then
        throw (f.pos.errorAt "`@hw` is reserved for the compiler's intrinsic prelude (Clever/Prelude/hw.clvr)")
      if let some (np, _) := f.native then
        unless Pkg.isCombined src do
          throw (np.errorAt Pkg.nativeReserved)
    if let .data dd := d then
      if dd.capWorld then
        throw (dd.pos.errorAt "`@world` is reserved for the standard capabilities (Clever/Prelude/io.clvr)")
  -- the source is lexed once for the preludes (a combined source was, file by file, by
  -- `Pkg.resolve`: `toks?`)
  let toks ← match toks? with
    | some t => pure t
    | none => Syntax.Lexer.tokenize src
  let (prog, toks) ← withJsonPrelude prog toks
  -- the identifiers once, as a set, for the preludes' membership tests
  let ids := some (identSet toks)
  withOrdPrelude (← withShowPrelude (← withCodecPrelude
    (← withMmioPrelude (← withIoPrelude (← withUnsafePrelude (← withPrelude prog src toks) toks ids)
      src toks ids) toks ids) src toks ids) src toks ids) src toks ids

/-- `parse`, also returning the package resolution of a combined source (`sealPackages`
needs it; resolving lexes and parses every file again). -/
def parseResolved (src : String) (keepTests := false)
    (parsed : Array (Option (Pkg.PFile × Array Syntax.Token)) := #[]) :
    Except String (Syntax.Program × Option Pkg.Resolved) := do
  if Pkg.isCombined src then
    let r ← Pkg.resolve src { parsed }
    pure (← finishParse r.prog src r.toks keepTests, some r)
  else
    let toks ← Syntax.Lexer.tokenize src
    pure (← finishParse (← Syntax.Parser.parseTokens toks) src toks keepTests, none)

/-- Source → surface AST, with the prelude declarations the program uses. A combined
package source (SPEC-v3 §8.1) is resolved by `Pkg.resolve` first. -/
def parse (src : String) : Except String Syntax.Program := do
  pure (← parseResolved src).1

/-- The Metal build of a checked program (SPEC-v1 §10.5): the host module, in which every
`par(gpu) for` is a call of its launch stub, and each kernel with its MSL text. The host
module is lowered, optimized, scheduled and legalized like the C path; each kernel module is optimized
the same way and legalized by `Legalize.legalizeWasmC` (64-bit values, `U128` split).
`kernelsOnly`: the host module is returned as extracted, for a caller that only checks the
kernels, which do not depend on what becomes of it. -/
def buildMetal (core : Core.Program) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (allowF64 : Bool := false)
    (kernelsOnly : Bool := false) :
    Except String (Flow.Module × List (Flow.GpuKernel.Kernel × String)) := do
  let core := if optimize then Core.Native.apply core else core
  let (m, notes) ← Flow.Lower.lowerProgramWith core optimize false optimize
    (if optimize then proven else [])
  let r ← Flow.GpuKernel.extract m notes.gpuLoops
  let host ← if kernelsOnly then pure r.host else do
    let host ← if optimize then Flow.Optimize.optimize r.host else pure r.host
    -- scheduled like the C path (SPEC-v2 §6), so that a program without a kernel is `clever c`
    let host ← if optimize then pure (← Flow.Sched.run host).1 else pure host
    let host ← Flow.Legalize.legalize .c host optimize
    pure (if optimize then Flow.StackSlots.run host else host)
  let ks ← r.kernels.mapM fun k => do
    let km ← if optimize then Flow.Optimize.optimize k.module else pure k.module
    let km := if optimize then Flow.CopySplit.run km true else km
    -- MSL is printed with structured `if`s only: every `switch` becomes its `ite` chain
    -- before legalization widens the chain's `bv 1` tests
    let km ← Flow.Legalize.legalizeWasmC (Flow.Unswitch.unswitchModule km)
    let km ← if optimize then Flow.Optimize.cleanup km else pure km
    let constants := core.constantParams.filterMap fun (f, p) => if f == k.host then some p else none
    pure (k, ← Backend.Metal.emitMSL k km allowF64 constants)
  for (f, p) in core.constantParams do
    unless ks.any fun (k, _) => k.host == f && k.capNames.contains p do
      throw s!"`@constant` parameter `{p}` of `{f}` is not a buffer captured by a `par(gpu) for` in `{f}`"
  pure (host, ks)

/-- Strip leading `_root_.`, `Model.`, `kernel.` qualifiers from a dot-separated Lean name. -/
private def stripLeanQualifiers (w : String) : String :=
  let rec go (fuel : Nat) (s : String) : String :=
    match fuel with
    | 0 => s
    | k + 1 =>
      if s.startsWith "_root_." then go k (s.drop 7).toString
      else if s.startsWith "Model." then go k (s.drop 6).toString
      else if s.startsWith "kernel." then go k (s.drop 7).toString
      else s
  go 8 w

/-- The spellings under which a Lean proof may name law `n`. -/
private def leanSpellings (n : String) : List String :=
  let leanEns := n.replace ".ensures." ".ensures_"
  [n, leanEns, Backend.LeanModel.instLeanBase n, Backend.LeanModel.instLeanBase leanEns,
    "u_" ++ n, n ++ "_"]

/-- Every law name the words of a Lean proof text can stand for: each word, plain and without
its `Model.` / `kernel.` qualifiers, each of its dotted suffixes, and what precedes a dot in the
unqualified word (`L.trans` uses `L`; `L.stmt` and `L.check` do not). -/
private def namedInLean (txt : String) : Std.HashSet String := Id.run do
  let clean := (txt.replace "«" "").replace "»" ""
  let words := ((clean.split (fun c => !(c.isAlphanum || c == '_' || c == '.' || c == '$'))).toList.map (·.toString)).filter (· != "")
  let mut out : Std.HashSet String := {}
  let mut seen : Std.HashSet String := {}
  for w in words do
    if seen.contains w then continue
    seen := seen.insert w
    let parts := w.splitOn "."
    for i in [0:parts.length] do out := out.insert (".".intercalate (parts.drop i))
    let r := stripLeanQualifiers w
    out := out.insert r
    if !r.endsWith ".stmt" && !r.endsWith ".check" then
      let ps := r.splitOn "."
      for i in [1:ps.length] do out := out.insert (".".intercalate (ps.take i))
  return out

/-- `lemmaDeps` with the laws' spellings (`leanSpellings`) worked out before. -/
private def lemmaDepsWith (laws : List (String × List String)) (proof : Option String) : List String :=
  match Kernel.route proof with
  | .ok (.clever ts) => Kernel.scriptLaws ts
  | .ok (.lean txt) =>
    let named := namedInLean txt
    laws.filterMap fun (n, spelled) => if spelled.any named.contains then some n else none
  | _ => []

/-- The laws (and `ensures` clauses) a proof uses as lemmas (SPEC-v3 §9.3): the laws a Clever
script names, and the laws whose names (plain or qualified, e.g. `kernel.L`, `Model.L`,
`Model.kernel.L`) occur as words in a Lean proof text. -/
def lemmaDeps (lawNames : List String) (proof : Option String) : List String :=
  lemmaDepsWith (lawNames.map fun n => (n, leanSpellings n)) proof

/-- Does the graph `next` have a cycle that `nodes` reach? One depth-first search: a node is
open while its successors are visited, and an edge to an open node closes a cycle. -/
private def hasCycle (nodes : List String) (next : Std.HashMap String (List String)) : Bool := Id.run do
  -- `false`: open, `true`: done
  let mut state : Std.HashMap String Bool := {}
  for start in nodes do
    if state.contains start then continue
    state := state.insert start false
    let mut stack : List (String × List String) := [(start, next.getD start [])]
    while !stack.isEmpty do
      match stack with
      | [] => break
      | (n, []) :: rest =>
        state := state.insert n true
        stack := rest
      | (n, d :: ds) :: rest =>
        match state.get? d with
        | some false => return true
        | some true => stack := (n, ds) :: rest
        | none =>
          state := state.insert d false
          stack := (d, next.getD d []) :: (n, ds) :: rest
  return false

/-- Every law a Clever script names exists, and no law depends on itself through the laws
its proof uses (Clever scripts and Lean proofs alike). -/
def checkLemmaGraph (core : Core.Program) : Except String Unit := do
  let ensures := core.funcs.flatMap fun f =>
    f.ensures.zipIdx.map fun (e, k) => (Core.ensuresName f.name k, e)
  let names := core.laws.map (·.name) ++ ensures.map (·.1)
  let nodes : List (String × Pos × Option String) :=
    core.laws.map (fun l => (l.name, l.proofPos, l.proof)) ++
    ensures.map fun (n, e) => (n, e.proofPos, e.proof)
  if nodes.all (·.2.2.isNone) then return
  let known : Std.HashSet String := names.foldl (·.insert ·) {}
  for (n, pos, pr) in nodes do
    if let .ok (.clever ts) := Kernel.route pr then
      for d in Kernel.scriptLaws ts do
        unless known.contains d do
          throw (pos.errorAt s!"the proof of `{n}` uses `{d}`, which is not a law of this program (a Lean proof starts with `lean:`)")
  -- each law's lemmas, once
  let spelled := names.map fun n => (n, leanSpellings n)
  let deps : Std.HashMap String (List String) := nodes.foldl (fun m (n, _, pr) =>
    if m.contains n then m else
    m.insert n (match Kernel.route pr with
      | .ok (.clever _) => lemmaDepsWith spelled pr
      | _ => (lemmaDepsWith spelled pr).filter (· != n))) {}
  unless hasCycle (nodes.map (·.1)) deps do return
  -- there is a cycle: the first law, in the program's order, that is on one, and its path
  for (start, pos, _) in nodes do
    let mut stack : List (String × List String) := [(start, [start])]
    let mut seen : List String := []
    while !stack.isEmpty do
      let (cur, path) := stack.head!
      stack := stack.tail
      for d in deps.getD cur [] do
        if d == start then
          throw (pos.errorAt s!"law cycle: {" -> ".intercalate (path ++ [d])} (a law cannot be used in its own proof)")
        unless seen.contains d do
          seen := d :: seen
          stack := (d, path ++ [d]) :: stack
  throw "internal error: a law cycle was found and lost"

/-- `@inline(always)` and `@musttail` (SPEC-v3 §6.13) against the call graph. An always-inlined
function is not recursive. A `musttail` function is recursive, every function of its group is
`musttail` too (one that is not would grow the stack each time round) and agrees with it on
`@preserve_none` (clang's `musttail` needs one calling convention), and every call it makes
into the group is a tail call, decided on its unoptimized Flow code (`Flow.TailCall.check`),
so that the verdict depends neither on the target nor on the build's options. -/
def checkLayoutAttrs (core : Core.Program) : Except String Unit := do
  for f in core.funcs do
    if f.inlineAlways && !f.recGroup.isEmpty then
      throw (f.pos.errorAt s!"`@inline(always) fun {f.name}` is recursive; a recursive function cannot be inlined at every call")
  let ms := core.funcs.filter (·.musttail)
  if ms.isEmpty then return
  for f in ms do
    if f.recGroup.isEmpty then
      throw (f.pos.errorAt s!"`@musttail fun {f.name}` is not recursive: its stack is bounded as it is; remove `@musttail`")
    for n in f.recGroup do
      let some g := core.funcs.find? (·.name == n) | continue
      unless g.musttail do
        let p := ((f.body.map Core.Recursion.callsOf).getD []).find? (·.1 == n) |>.map (·.2)
        throw ((p.getD f.pos).errorAt s!"`@musttail fun {f.name}`: `{n}` is in the same recursive group and is not `@musttail`, so the stack would still grow; mark it too")
      -- a tail call needs the caller's and the callee's calling conventions to be the same
      unless g.preserveNone == f.preserveNone do
        let p := ((f.body.map Core.Recursion.callsOf).getD []).find? (·.1 == n) |>.map (·.2)
        let (pn, other) := if f.preserveNone then (f.name, n) else (n, f.name)
        throw ((p.getD f.pos).errorAt s!"`@musttail fun {f.name}`: `{pn}` is `@preserve_none` and `{other}`, in the same recursive group, is not; a tail call needs the same calling convention on both sides, so mark every function of the group or none")
  let (m, _) ← Flow.Lower.lowerProgramWith core false false false []
  for (fn, b) in Flow.TailCall.check m do
    let base (n : String) : String := if n.endsWith "$impl" then (n.dropEnd 5).toString else n
    let some f := core.funcs.find? (·.name == base fn) | continue
    let callee := base b.callee
    let p := ((f.body.map Core.Recursion.callsOf).getD []).find? (·.1 == callee) |>.map (·.2)
    throw ((p.getD f.pos).errorAt s!"`@musttail fun {f.name}`: the call of `{callee}` is not a tail call: {b.why}")

/-- The GPU backend a command builds for. The frontend checks every `par(gpu) for` and
`kernel fun` against the kernel profile on every target; the F64 rule is per backend (SPEC-v3
§5.7): Metal has no `double`, so on `metal` (every command but `clever cuda` and `clever wgsl`)
F64 is a compile error; CUDA has `double`; WGSL rejects F64 with its own message. -/
inductive GpuBackend where
  | metal | cuda | wgsl
  deriving BEq, Repr, Inhabited

/-- The checks of `frontend` after parsing, as named stages in any monad: `stage name act`
runs one step (`CLEVER_BUILD_TIMING=1` times each, `Pkg.Build`); `checkAstWith` is this in
`Except`. `index` turns on the position index (SPEC-v3 §7.6) and `script` script mode (§7.1).
Comptime functions (§7.3) are removed at the end. `kernelsLater`: the caller builds the Metal
kernels itself and checks those (`metalFront`). -/
def checkAstStaged {m : Type → Type} [Monad m]
    (stage : {α : Type} → String → (Unit → Except String α) → m α)
    (ast : Syntax.Program) (index : Bool) (script : Option Script.Info := none)
    (hostCaps : Bool := false) (seqPar : Bool := false)
    (check : Option (String → (Unit → Except String Unit) → m Unit) := none)
    (gpu : GpuBackend := .metal) (platform : Core.Platform := Core.Platform.host)
    (kernelsLater : Bool := false)
    (snap : Option Core.Elab.Snapshot := none) (keepSnap : Bool := false) :
    m (Core.Program × Array Core.Index.Entry × Option Core.Elab.Snapshot) := do
  -- the checks after `ParOutline` change nothing: `check` may run them later (`Pkg.Build`
  -- runs them beside Lower and the optimizer, and joins them in this order)
  let check : String → (Unit → Except String Unit) → m Unit := check.getD fun n act => stage n act
  let (ast, shaders) ← stage "shader" fun _ => Gpu.elaborate ast
  let (core, ix, newSnap) ← stage "elab" fun _ =>
    Core.Elab.elabProgramFrom ast index script platform snap keepSnap
  stage "kernel" fun _ => do
    SystemIO.checkBoundary core
    Core.Kernel.check core
  -- SPEC-v3 §6.13: a branch hint outside compiled code says nothing
  let core := Core.Hints.eraseClaims core
  let core ← stage "caps" fun _ => Core.Caps.run core hostCaps
  let core ← stage "effects" fun _ => Core.Effects.run core
  stage "native+reduce" fun _ => do
    -- SPEC-v1 §8.5: each `@native(g) fun f` is a well-formed pair
    Core.Native.check core
    -- SPEC-v3 §5.4: a reduction's `combine` is total, so a parallel run traps exactly when
    -- the reference does
    for (p, c) in core.reduces do
      if let some f := core.funcs.find? (·.name == c) then
        if f.eff.abort then
          throw (p.errorAt s!"par reduce: `{c}` can trap; the `combine` of a reduction must have no trap site (SPEC-v3 §5.4)")
  let core ← stage "secrecy" fun _ => Core.Secrecy.check core
  let beforeOutline := core
  let core ← stage "par-outline" fun _ => Core.ParOutline.run core
  -- SPEC-v3 §2.5: the stack check points of `@limits(stack = ..)`, on the outlined program
  let core ← stage "stack" fun _ => Core.StackCost.run core
  check "ownership" fun _ => Core.Ownership.checkProgram core
  check "moves" fun _ => Core.Moves.checkProgram core
  check "layout-attrs" fun _ => checkLayoutAttrs core
  check "gpu+kernel" fun _ => do
    if !kernelsLater && Flow.GpuKernel.programHasGpu core then
      let (_, ks) ← buildMetal core (allowF64 := gpu != .metal) (kernelsOnly := true)
      for (k, _) in ks do Flow.GpuWarp.check k
    -- SPEC-v3 §5.2: a `kernel fun` satisfies the profile at its declaration
    if core.funcs.any (·.isKernel) then
      let (m, _) ← Flow.Lower.lowerProgramWith core false false false []
      for f in core.funcs do
        if f.isKernel then Backend.Metal.checkKernelFun m f (metal := gpu == .metal)
  check "proofs+lemma-graph" fun _ => do
    -- SPEC-v3 §9.3: a `proof by` text is a Clever proof unless it starts with `lean:`
    for l in core.laws do
      if let .error e := Kernel.route l.proof then throw (l.proofPos.errorAt e)
    for f in core.funcs do
      for e in f.ensures do
        if let .error m := Kernel.route e.proof then throw (e.proofPos.errorAt m)
    -- SPEC-v3 §9.3: laws used as lemmas name laws of the program, with no cycle
    checkLemmaGraph core
  -- `seqPar` (the Lean model): every check above ran on the outlined program; the model is
  -- built from the sequential reading of the parallel `let`s instead (§10.4)
  let core ← if seqPar then
      stage "seq-par" fun _ =>
        Core.ParOutline.run (Core.ParOutline.sequential beforeOutline) >>= Core.ParOutline.runGenerics
    else pure core
  -- comptime functions (SPEC-v3 §7.3) have been checked and run; nothing after this sees them
  let constantParams := ast.decls.flatMap fun
    | .func f => (f.params.filter (·.gpuConstant)).map (f.name, ·.name)
    | _ => []
  pure ({ core with funcs := core.funcs.filter (!·.comptime), shaders, constantParams }, ix,
    newSnap)

/-- The checks of `frontend` after parsing: surface AST → checked Core (`checkAstStaged`). -/
def checkAstWith (ast : Syntax.Program) (index : Bool) (script : Option Script.Info := none)
    (hostCaps : Bool := false) (seqPar : Bool := false) (gpu : GpuBackend := .metal)
    (platform : Core.Platform := Core.Platform.host) :
    Except String (Core.Program × Array Core.Index.Entry) :=
  (fun (core, ix, _) => (core, ix)) <$>
    checkAstStaged (m := Except String) (fun _ act => act ()) ast index script hostCaps seqPar
      (gpu := gpu) (platform := platform)

/-- The checks of `frontend` after parsing: surface AST → checked Core. -/
def checkAst (ast : Syntax.Program) (hostCaps : Bool := false) (gpu : GpuBackend := .metal)
    (platform : Core.Platform := Core.Platform.host) :
    Except String Core.Program :=
  (·.1) <$> checkAstWith ast false none hostCaps (gpu := gpu) (platform := platform)

/-- `frontend`, also returning the position index of the elaboration when `index` is set
(SPEC-v3 §7.6; `clever lsp`). -/
def frontendWith (src : String) (index : Bool) :
    Except String (Core.Program × Array Core.Index.Entry) :=
  (do checkAstWith (← parse src) index).mapError (Pkg.relocate src)

/-- SPEC-v3 §8.1 opacity: in a package build, the functions of other packages that are not
`transparent fun` are `sealed`, so the Lean model hides their bodies from this program's
proofs (`LeanModel.sealFunc`). Generic functions, their instances and recursive functions
are not sealed yet (§8.9), nor is the outlined `par for` body of an instance, which is an
instance of the generic's outlined body (`ParOutline.runGenerics`; on a program of `frontend`
it gets its `instOf` only when the model is built). -/
def sealPackages (src : String) (core : Core.Program) (r? : Option Pkg.Resolved := none) :
    Except String Core.Program := do
  if !Pkg.isCombined src then return core
  let r ← match r? with
    | some r => pure r
    | none => Pkg.resolve src
  let instBody (f : Core.Func) : Bool :=
    Core.ParOutline.isParName f.name &&
      (core.funcs.find? (·.name == (f.name.splitOn Core.ParOutline.parMark).headD "")).any
        (·.instOf.isSome)
  let owner := Pkg.ownerIndex r
  let transparent : Std.HashSet String := r.transparent.foldl (·.insert ·) {}
  let sealed := core.funcs.filterMap fun f =>
    if f.isExtern || f.body.isNone || !f.tparams.isEmpty || f.instOf.isSome || instBody f ||
        !f.recGroup.isEmpty || transparent.contains f.name then none
    else match Pkg.pkgOfWith owner.get? r core f.name with
      | some k => if k != r.rootPkg then some f.name else none
      | none => none
  return { core with sealed }

/-- What `targetOs()` / `targetArch()` answer in a module lowered for `t` (`Core.Platform`):
wasm's for `.wasm`, JS's for `.w32`, this machine's otherwise (C, the interpreter). -/
def platformOf : Target → Core.Platform
  | .wasm => Core.Platform.wasm
  | .w32 => Core.Platform.js
  | _ => Core.Platform.host

/-- Source → checked Core: parse, elaborate, `Secrecy.check` (SPEC-v1 §9), `ParOutline.run`
(§10), ownership check, in that order (§2 F5). A program with a `par(gpu) for` must also
compile for Metal, on every target: a body outside the kernel profile is a compile error
(§10.5), not something only `clever metal` finds. `gpu` is the GPU backend the command
builds for (`GpuBackend`): only the F64 rule depends on it. `platform` is the target the
build is for: what `targetOs()` and `targetArch()` fold to (`Core.Platform`; this machine
unless the command builds wasm, JS or for another `--platform`). -/
def frontend (src : String) (hostCaps : Bool := false) (gpu : GpuBackend := .metal)
    (platform : Core.Platform := Core.Platform.host) :
    Except String Core.Program :=
  (do
    let (ast, r?) ← parseResolved src
    sealPackages src (← checkAst ast hostCaps gpu platform) r?).mapError (Pkg.relocate src)

/-- `frontend` without `sealPackages`: what `clever check` needs. Sealing only marks which
bodies the Lean model hides; it reports no error on a program `parse` resolved, and on a large
package build it costs as much as a twentieth of the whole check. -/
def checkSource (src : String) (parsed : Array (Option (Pkg.PFile × Array Syntax.Token)) := #[])
    (snap : Option Core.Elab.Snapshot := none) (keepSnap : Bool := false) :
    Except String (Core.Program × Option Core.Elab.Snapshot) :=
  (do
    let ast := (← parseResolved src (parsed := parsed)).1
    let (core, _, newSnap) ← checkAstStaged (m := Except String) (fun _ act => act ()) ast false
      (snap := snap) (keepSnap := keepSnap)
    pure (core, newSnap)).mapError (Pkg.relocate src)

/-- The front end and the Metal build of `src`. The front end builds every kernel to check it
(`checkAstStaged`); the build a command makes with no proven facts holds the same kernels, so
they are built once and checked there. A program with an error goes the long way, for the
errors to be the ones every command reports, in their order. -/
def metalFront (src : String) (optimize : Bool) (proven : List (String × Nat × String)) :
    Except String (Core.Program × Flow.Module × List (Flow.GpuKernel.Kernel × String)) := do
  if optimize && proven.isEmpty then
    let once : Except String _ := do
      let (ast, r?) ← parseResolved src
      let (core, _, _) ← checkAstStaged (m := Except String) (fun _ act => act ()) ast false
        (kernelsLater := true)
      let core ← sealPackages src core r?
      let (host, ks) ← buildMetal core
      for (k, _) in ks do Flow.GpuWarp.check k
      pure (core, host, ks)
    if let .ok r := once then return r
  let core ← frontend src
  pure (core, ← buildMetal core optimize proven)

/-- The code-size budget of a program (`@budget(code = ..)`, SPEC-v3 §6.7), for a source that
compiled: read from the entry file's own text, where alone it counts (`Pkg.resolve`), and only
when that text holds an `@budget` attribute, which the lexer tells from the same letters in a
string or a comment. The front end has checked the program; it does not run again. -/
def codeBudgetOf (src : String) : Option Nat := do
  let attr := "@budget".toUTF8
  let texts : List String :=
    if !Pkg.isCombined src then [src] else
    let (segs, mode) := Pkg.segments src
    let root := ((segs.find? (·.isEntry)).map (·.pkg)).getD ""
    (segs.filter fun s => s.isEntry || (mode == "package" && s.pkg == root)).map (·.text)
  let decl (text : String) : Except String (Option Nat) := do
    unless Pkg.hasBytes text.toUTF8 attr do return none
    let toks ← Syntax.Lexer.tokenize text
    unless toks.any (fun t => match t.tok with | .attr "budget" _ => true | _ => false) do return none
    let (_, rest) ← Syntax.Parse.Packages.splitHeader toks
    let (rest, _) ← Syntax.Parse.Packages.stripModifiers rest
    let prog ← Syntax.Parser.parseTokens rest
    match prog.decls.findSome? fun | .budget _ c => some c | _ => none with
    | some c => return some c
    | none => throw "`@budget` is not at the top level"
  match texts.mapM decl with
  | .ok cs => cs.findSome? id
  -- (an attribute this reading does not find: the front end's answer)
  | .error _ => (frontend src).toOption.bind (·.codeBudget)

/-- `clever c --check-stack` (SPEC-v3 §2.5): the stack check points of the program with their
frame and chain costs, and whether every export's chain is within `@limits(stack = ..)`. The
program is checked without its stack limit, so an export above it is reported, not an error. -/
def stackReport (src : String) : Except String (List String × Bool) :=
  (do
    let (ast, r?) ← parseResolved src
    let mut limit : Option Nat := none
    for d in ast.decls do
      if let Syntax.Decl.limits p _ (some n) := d then
        unless 0 < n && n ≤ Core.StackPoint.maxLimit do
          throw (p.errorAt s!"the stack limit must be at least 1 B and at most 1 MiB, got {n} B")
        limit := some n
    let ast := { ast with decls := ast.decls.map fun d => match d with
      | Syntax.Decl.limits p h _ => Syntax.Decl.limits p h none
      | d => d }
    let core ← sealPackages src (← checkAst ast) r?
    Core.StackCost.report core limit).mapError (Pkg.relocate src)

/-- A compiled module with what the trust report needs (SPEC-v1 §12): the assumptions
Lower emitted, the proven `ensures` conjuncts it could not use, and every trap site the
optimizer removed. -/
structure Built where
  module   : Flow.Module
  notes    : Flow.Lower.Notes := {}
  elisions : List Flow.Elision := []
  /-- Why the linear engine kept each guard it saw (SPEC-v2 §1.9). -/
  linear   : Flow.Optimize.LinearLog := {}
  /-- What the scheduler reordered, per function (SPEC-v2 §6.1, §0.3 rule 2). -/
  sched    : List Flow.Sched.FuncLog := []
  /-- `--tv=log`: print the translation validator's rejections with the warnings. -/
  tvLog    : Bool := false

/-- What `buildFlow` has before the optimizer: the lowered module and the settings the later
stages need (`Pkg.Build` runs the optimizer between them through the Flow cache). -/
structure Lowered where
  module   : Flow.Module
  notes    : Flow.Lower.Notes := {}
  target   : Target
  enabled  : Bool
  wasmLike : Bool
  opts     : Flow.Optimize.Options

/-- `buildFlow` up to the optimizer: native alternatives, then `Lower`. -/
def lowerStage (core : Core.Program) (t : Target) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {}) :
    Except String Lowered := do
  let core := { core with concSeed := opts.seed }
  let enabled := optimize && t != .interp
  let core := if enabled && t == .c then Core.Native.apply core else core
  -- `w32` (the JS printer's target, SPEC-v3 §11.1) is optimized without the steps that
  -- grow code (loop expansion, the wasm inlining): its 32-bit limb code is already large,
  -- and V8 compiles huge functions slowly and with gigabytes of memory
  let wasmLike := t == .wasm || t == .w32
  let opts := if t == .w32 then { opts with inlineCap := some 60, off := "inline" :: opts.off } else opts
  let (m, notes) ← Flow.Lower.lowerProgramWith core
    (enabled && (t == .c || t == .wasm) && opts.on "expand") (t == .wasm) enabled (if enabled then proven else [])
    opts.debugLines
  pure { module := m, notes, target := t, enabled, wasmLike, opts }

/-- `buildFlow` after the optimizer: the scheduler, `Legalize`, cleanup and tail calls. -/
def finishStage (lw : Lowered) (m : Flow.Module) (optimize : Bool := true)
    (legal : Option (Flow.Module → Except String Flow.Module) := none) :
    Except String (Flow.Module × List Flow.Sched.FuncLog) := do
  let t := lw.target
  let enabled := lw.enabled
  -- SPEC-v2 §6: the C path only, after `Optimize` and before `Legalize`
  let (m, sched) ← if enabled && t == .c && lw.opts.sched then Flow.Sched.run m
    else pure (m, [])
  let m ← match legal with
    | some l => l m
    | none => Flow.Legalize.legalize t m optimize
  let m ← if enabled && lw.wasmLike then Flow.Optimize.cleanup m else pure m
  let m := if enabled then Flow.StackSlots.run m else m
  -- `@musttail` self calls are loops on every compiled target (SPEC-v3 §6.13)
  let m := if t == .interp then m else Flow.TailCall.loops m
  pure (m, sched)

/-- Core → Flow, optimized unless `optimize = false`, then legalized for target `t`.
The interpreter target is never optimized: it stays the reference the optimized C and wasm
paths are compared against. Both expand small literal loops during lowering; wasm only
expands innermost ones, so nested round loops stay rolled and the module stays compact.
Wasm also flattens small scalar helpers (`Optimize.inlineScalars`) and folds once more
after legalization.

`proven`: the `ensures` clauses accepted from a proof manifest (`Proof.accepted`,
`--use-proofs`). Only the optimized pipeline uses them, and only as `Inst.assume` (§6.4);
the interpreter target and `--no-opt` are the reference path and get none.

Native alternatives (`@native(g) fun f`, SPEC-v1 §8.5): the optimized C build calls `g`
where the program calls `f` (`Core.Native.apply`). The interpreter, `w32` (JS) and the
direct wasm backend (neither has vector values: `Flow/Scalarize.lean`), the LLVM wasm
route (`toFlowWasmC`: a module whose source holds no `Vec` stays wasm MVP, SPEC-v1 §7.4,
and an alternative written with vectors would make it a SIMD module) and `--no-opt` run
the reference. -/
def buildFlow (core : Core.Program) (t : Target) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {})
    (legal : Option (Flow.Module → Except String Flow.Module) := none) :
    Except String Built := do
  let lw ← lowerStage core t optimize proven opts
  let (m, elisions, linear) ← if lw.enabled then Flow.Optimize.optimizeFull lw.module lw.wasmLike lw.opts
    else pure (lw.module, [], {})
  let (m, sched) ← finishStage lw m optimize legal
  pure { module := m, notes := lw.notes, elisions, linear, sched, tvLog := lw.opts.tvLog }

def toFlow (core : Core.Program) (t : Target) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {}) :
    Except String Flow.Module := do
  pure (← buildFlow core t optimize proven opts).module

/-- `--require-noabort` (SPEC-v3 §4.3): every `@noabort` obligation of `core` holds on `m`, the
module the command emits (after its route's passes, with its manifest and options). -/
def checkNoAbortBuild (core : Core.Program) (m : Flow.Module) : Except String Unit := do
  let (lines, ok) := Flow.NoAbort.report core m
  unless ok do
    throw ("--require-noabort: an `@noabort` obligation failed:\n" ++ "\n".intercalate lines)

/-- Check `--freestanding` obligations: every `@noabort` obligation holds, AND every exported
and reachable function has zero traps, zero heap allocations, and zero hosted extern calls. -/
def checkFreestandingBuild (core : Core.Program) (m : Flow.Module) : Except String Unit := do
  checkNoAbortBuild core m
  let (fsErrs, fsOk) := Flow.NoAbort.checkFreestanding m
  unless fsOk do
    throw ("--freestanding: freestanding check failed:\n" ++ "\n".intercalate fsErrs)

def compileC (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {})
    (count : Bool := false) (host : Backend.C.HostOpts := {}) : Except String String := do
  let core ← frontend src host.caps
  let m ← toFlow core .c optimize proven opts
  if host.freestanding then checkFreestandingBuild core m
  Backend.C.emitCWith .native m count host

/-- The warnings of a build (SPEC-v1 §12.1): every check the optimizer proved fails whenever
execution reaches it (an index or offset that is always out of bounds, a `requires` a call
always violates, …), as `FILE:LINE:COL: warning: …`, once per source position. The program
still compiles: reaching the check traps, as the reference semantics says. -/
def Built.warnings (b : Built) (file : String) : List String := Id.run do
  let kind : Flow.TrapReason → String
    | .outOfBounds => "bounds" | .overflow => "overflow" | .divByZero => "division"
    | .badShift => "shift" | .contract => "precondition" | r => toString r
  let mut seen : List (Pos × String) := []
  let mut out := #[]
  for (fn, k) in b.linear.always do
    let some site := b.module.sites[k]? | continue
    if site.pos.line == 0 || seen.contains (site.pos, site.text) then continue
    seen := (site.pos, site.text) :: seen
    let what := if site.text.isEmpty then "this code" else s!"`{site.text}`"
    let via := if site.inlinedAt.isEmpty then "" else
      s!" via {", ".intercalate site.inlinedAt.reverse}"
    let fn := (fn.splitOn "$impl").headD fn
    out := out.push (s!"{file}:{site.pos.line}:{site.pos.col}: warning: {what} always fails its " ++
      s!"{kind site.reason} check: it traps whenever it runs (in {fn}{via})")
  if b.tvLog then
    for v in b.linear.tv do
      unless v.inlining do
        out := out.push s!"{file}: note: translation validation of the inlining in {v.func}: {v.inlWhy}"
      unless v.ok do
        out := out.push s!"{file}: note: translation validation of {v.func}: {v.why}"
      if let some (f, g) := v.pair then
        out := out.push ("\n".intercalate ("-- input" :: Flow.Validate.showInsts "  " f.body ++
          "-- output" :: Flow.Validate.showInsts "  " g.body))
  return out.toList

/-- The front end's warnings (`Core.Program.warnings`) as `FILE:LINE:COL: warning: …`. -/
def frontWarnings (file src : String) (core : Core.Program) : List String :=
  core.warnings.map fun w => formatError file (Pkg.relocate src w)

/-- `compileC` and the build's warnings (`frontWarnings`, `Built.warnings`). `noabort`:
`--require-noabort`. -/
def compileCWarn (file src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {})
    (count : Bool := false) (host : Backend.C.HostOpts := {}) (noabort : Bool := false) :
    Except String (String × List String) := do
  let core ← frontend src host.caps
  let b ← buildFlow core .c optimize proven opts
  if noabort then checkNoAbortBuild core b.module
  if host.freestanding then checkFreestandingBuild core b.module
  pure (← Backend.C.emitCWith .native b.module count host,
    frontWarnings file src core ++ b.warnings file)

/-- `opts` for the lowered module `m` on a wasm route: no vectors in a program without `Vec`,
whose module stays wasm MVP (SPEC-v1 §7.4). -/
def wasmOpts (m : Flow.Module) (opts : Flow.Optimize.Options) : Flow.Optimize.Options :=
  { opts with simd := opts.simd && Backend.WasmDirect.hasVec m }

/-- Core → Flow for the LLVM wasm route (`clever wasm`, the default): lowered like the C path
(small literal loops expanded, since clang schedules straight-line code well), optimized,
legalized for `.wasm` keeping `mulhiU 64` (`Legalize.legalizeWasmC`: no 128-bit values,
128-bit division by the Flow helper) and folded again, as on the direct wasm path. -/
def toFlowWasmC (core : Core.Program) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {}) :
    Except String Flow.Module := do
  let core := { core with concSeed := opts.seed }
  let (m, _) ← Flow.Lower.lowerProgramWith core (optimize && opts.on "expand") false optimize
    (if optimize then proven else [])
  let m ← if optimize then Flow.Optimize.optimize m false (wasmOpts m opts) else pure m
  let m ← Flow.Legalize.legalizeWasmC m
  let m ← if optimize then Flow.Optimize.cleanup m else pure m
  let m := if optimize then Flow.StackSlots.run m else m
  pure (Flow.TailCall.loops m)

/-- Freestanding wasm32 C for the LLVM wasm route (`Backend.C.emitCWith .wasm32`). -/
def compileWasmC (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {})
    (host : Backend.C.HostOpts := {}) (noabort : Bool := false) : Except String String := do
  let core ← frontend src host.caps (platform := Core.Platform.wasm)
  let m ← toFlowWasmC core optimize proven opts
  if noabort then checkNoAbortBuild core m
  Backend.C.emitCWith .wasm32 m false host

/-- Core → Flow for the direct wasm emitter (`clever wasm --direct`): lowered and optimized as
for `Target.wasm` (innermost literal loops expanded, small scalar helpers flattened, if-
conversion: the wasm-only steps of docs/guides/OPTIMIZER.md, tuned for V8), then legalized by
`Legalize.legalizeWasmDirect`, which keeps `mulhiU 64` and, when the emitter can map them to
`simd128` (`Backend.WasmDirect.keepVecFns`), the 128-bit vectors. Last, self tail calls become
loops (`Flow.TailRec`, as LLVM's tail-recursion elimination on the other route). -/
def toFlowWasmDirect (core : Core.Program) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {})
    (flow : String := "hybrid") (simd : Bool := true) : Except String Flow.Module := do
  -- keep vectors as `v128` per-function when eligible (`Backend.WasmDirect.keepVecFns`):
  -- an unsupported vector op in one function never scalarizes eligible functions in the module
  let legal (m : Flow.Module) : Except String Flow.Module :=
    if !Backend.WasmDirect.hasVec m then
      Flow.Legalize.legalizeWasmDirect m true optimize
    else do
      let m ← Backend.WasmDirect.splitWide (Flow.Unswitch.unswitchModule m) simd
      Flow.Legalize.legalizeWasmDirectSelective m (Backend.WasmDirect.keepVecFns m simd) optimize
  -- what Legalize rejects for the reference route, the direct emitter does not compile
  let direct (e : String) : String :=
    e.replace "is not supported by the reference wasm emitter" "is not supported by the direct wasm emitter"
  if flow == "c" || flow == "hybrid" then
    -- small literal loops expanded at every depth, as on the LLVM route (`toFlowWasmC`), so
    -- fixed arrays become scalars (`promote`); `hybrid` adds the wasm-only optimizer steps
    -- of the `.wasm` pipeline (scalar helper flattening, selects, if-conversion), tuned for
    -- V8. A hardware intrinsic has no instruction here: its reference body is the code, and
    -- it is inlined like an `inline fun` (LLVM inlines it on the other route).
    let core := { core with concSeed := opts.seed }
    let (m, _) ← Flow.Lower.lowerProgramWith core (optimize && opts.on "expand") false optimize
      (if optimize then proven else [])
    let intrinsics := m.funcs.filterMap fun f => if f.hw.isSome then some f.name else none
    let m := if optimize then
        { m with funcs := m.funcs.map fun f =>
            if f.hw.isSome then { f with hw := none, inline_ := true } else f }
      else m
    -- loads from data segments at fixed offsets as constants (`Flow.DataFold`), before the
    -- optimizer, so the indices they feed fold and the arrays they index can be promoted
    let m := if optimize then Flow.DataFold.run m else m
    -- the intrinsics are `inline fun`s now: the heuristic inliner must not copy a caller of
    -- one (its copy would keep the calls, `Options.inlineKeep`)
    let opts := { opts with inlineKeep := intrinsics }
    let m ← if optimize then
        if flow == "hybrid" then do pure (← Flow.Optimize.optimizeFull m true opts).1
        else Flow.Optimize.optimize m false (wasmOpts m opts)
      else pure m
    -- small copies of stack buffers as field moves, then `promote` again (`Flow.CopySplit`,
    -- what LLVM's SROA does on the other route)
    let m := if optimize then Flow.CopySplit.run m else m
    let m ← (legal m).mapError direct
    let m ← if optimize then Flow.Optimize.cleanup m else pure m
    let m := if optimize then Flow.StackSlots.run m else m
    pure (Flow.TailRec.tailRec m)
  else
    let b ← (buildFlow core .wasm optimize proven opts (some legal)).mapError direct
    pure (Flow.TailRec.tailRec b.module)

/-- `clever wasm --direct`: Clever's own Wasm 2.0 emitter (`Backend.WasmDirect`), no clang.
`passes = false` (`CLEVER_WASM_DIRECT_PASSES=0`) skips stackification, coalescing and the
peephole rewrites. -/
def compileWasmDirect (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {})
    (passes : Bool := true) (flow : String := "hybrid") (simd : Bool := true)
    (noabort : Bool := false) : Except String ByteArray := do
  let core ← frontend src (platform := Core.Platform.wasm)
  let m ← toFlowWasmDirect core optimize proven opts flow simd
  if noabort then checkNoAbortBuild core m
  Backend.WasmDirect.emit m passes

/-- `compileWasmDirect` and the functions in the fragment `emitWasm_sound` covers
(`Backend.WasmDirect.Proof.inFragment`), by name. -/
def compileWasmDirectReport (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {})
    (passes : Bool := true) (flow : String := "hybrid") (simd : Bool := true)
    (noabort : Bool := false) : Except String (ByteArray × List String × Nat) := do
  let core ← frontend src (platform := Core.Platform.wasm)
  let m ← toFlowWasmDirect core optimize proven opts flow simd
  if noabort then checkNoAbortBuild core m
  let out ← Backend.WasmDirect.emitWith
    { Backend.WasmDirect.defaultOptions m with passes } m
  let inFrag := m.funcs.filter (Backend.WasmDirect.Proof.inFragment out.ctx ·)
  pure (out.bytes, inFrag.map (·.name), m.funcs.length)

/-- clang flags of the LLVM wasm route, except the optimization flags (`wasmCOptFlags`) and
the input / output. The target is wasm MVP plus multi-value results, the feature set of the
direct backend; the experimental-mv ABI returns a `U128` (`struct clv_ret_u64_u64`) as two
`i64` results, as the direct backend does. Memory: a 64 KiB shadow stack first (an overflow
wraps below address 0 and traps), then the data, then `__heap_base` with at least 64 KiB of
host area in the initial memory. `--no-wasm-opt`: clang would otherwise run Binaryen's
`wasm-opt -O3` when it is on `PATH`, which makes the output depend on the machine, may use
features beyond the set above (it enables sign-ext), and did not help on Poseidon2. -/
def wasmCFlags : List String :=
  ["--target=wasm32", "-mcpu=mvp", "-mmultivalue",
   "-Xclang", "-target-abi", "-Xclang", "experimental-mv",
   "-std=c11", "-ffreestanding", "-nostdlib", "--no-wasm-opt",
   "-Wl,--no-entry", "-Wl,--stack-first", "-Wl,-z,stack-size=65536",
   "-Wl,--initial-heap=65536",
   "-Wl,--export=__heap_base", "-Wl,--export=__data_end"]

/-- Extra clang flags a generated wasm32 C file asks for: `-msimd128` for a module that
holds a `Vec` (SPEC-v1 §7.4; scalar modules stay wasm MVP), and `-Wl,-z,stack-size=N` when a
module's static call-DAG shadow-stack depth exceeds the default 64 KiB. -/
def wasmCExtraFlags (csrc : String) : List String :=
  let simd := if (csrc.splitOn Backend.C.simd128Marker).length > 1 then ["-msimd128"] else []
  let stack := match csrc.splitOn Backend.C.wasmStackSizePrefix with
    | _ :: rest :: _ =>
      match rest.splitOn " */" with
      | n :: _ => if !n.isEmpty && n.all Char.isDigit then [s!"-Wl,-z,stack-size={n}"] else []
      | _ => []
    | _ => []
  simd ++ stack

/-- The feature sets of `--wasm-features=`: `mvp`, what every engine runs (the default), and
`modern`, what browsers, Node and the standalone runtimes have run since 2023: 128-bit SIMD, so
that clang vectorizes byte and word loops, `memory.copy` / `memory.fill`, sign extension and
saturating float conversions. The results are the same (no relaxed SIMD); a `modern` module does
not load in an engine without them. -/
def wasmFeatureSets : List (String × List String) :=
  [("mvp", []),
   ("modern", ["-msimd128", "-mbulk-memory", "-msign-ext", "-mnontrapping-fptoint"])]

/-- The feature set of this run (`--wasm-features=`, set by `main` before any command). -/
initialize wasmFeatures : IO.Ref String ← IO.mkRef "mvp"

/-- The clang flags of this run's feature set; they come after `wasmCFlags`' `-mcpu=mvp`. -/
def wasmFeatureFlags : IO (List String) := do
  return (wasmFeatureSets.lookup (← wasmFeatures.get)).getD []

/-- Default optimization flags of the LLVM wasm route (`CLEVER_WASM_CFLAGS` replaces them).
The `__int128` C route was fastest with `-O3 -mllvm -inline-threshold=100`. On this route,
plain `-O3` ties on noncanonical Poseidon2 and is 9-13% faster on canonical Poseidon2, at the
same size (docs/internals/wasm.md). -/
def wasmCOptFlags : List String := ["-O3"]

/-- `clever metal`: the host C with the launch stubs appended. Link it with
`runtime/clever_metal.m` (`-fobjc-arc -framework Metal -framework Foundation`). -/
def compileMetal (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) : Except String String := do
  let (_, host, ks) ← metalFront src optimize proven
  let c ← Backend.C.emitC host
  pure (if ks.isEmpty then c else c ++ Backend.Metal.emitStubs ks ++ "\n")

/-- `clever metal` in parts (SPEC-v3 §5.3): the host C without the launch stubs, and each
kernel with its MSL text, for the CLI to compile the kernels ahead of time
(`Backend.Metal.emitStubs` with the `.metallib` bytes). -/
def compileMetalParts (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) :
    Except String (String × List (Flow.GpuKernel.Kernel × String)) := do
  let (_, host, ks) ← metalFront src optimize proven
  pure (← Backend.C.emitC host, ks)

/-- `clever metal --msl`: the MSL text of every kernel, in source order. -/
def compileMSLParts (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (reflect := false) : Except String (String × String) := do
  let (core, _, ks) ← metalFront src optimize proven
  let source := Gpu.emit .metal core.shaders
  let shaders := (if source.isEmpty then [] else [source]) ++ ks.map (·.2)
  let manifest := if reflect then Backend.GpuReflection.manifest .metal core.shaders
    (ks.map (Backend.GpuReflection.metalKernel ·.1)) else ""
  return ("\n".intercalate shaders, manifest)

def compileMSL (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) : Except String String :=
  (·.1) <$> compileMSLParts src optimize proven

/-- The CUDA build of a checked program: the host module (with every `par(gpu) for` replaced
by a call to its `clever_cuda_*` launch stub) and each kernel paired with its NVRTC-ready
CUDA C++ source. -/
def buildCuda (core : Core.Program) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {}) :
    Except String (Flow.Module × List (Flow.GpuKernel.Kernel × String)) := do
  let core := if optimize then Core.Native.apply core else core
  let (m, notes) ← Flow.Lower.lowerProgramWith core optimize false optimize
    (if optimize then proven else [])
  let r ← Flow.GpuKernel.extract m notes.gpuLoops "clever_cuda"
  let host ← if optimize then Flow.Optimize.optimize r.host false opts else pure r.host
  let host ← if optimize then pure (← Flow.Sched.run host).1 else pure host
  let host ← Flow.Legalize.legalize .c host optimize
  let host := if optimize then Flow.StackSlots.run host else host
  let host := Flow.GpuFence.insert host (r.kernels.map (·.name))
  let ks ← r.kernels.mapM fun k => do
    let k ← Flow.GpuWarp.rewrite k
    let km ← if optimize then Flow.Optimize.optimize k.module false opts else pure k.module
    let km := if optimize then Flow.CopySplit.run km true else km
    let km ← Flow.Legalize.legalizeCuda km
    let km ← if optimize then Flow.Optimize.cleanup km (allowIdx64 := true) else pure km
    pure (k, ← Backend.Cuda.emitCU k km)
  pure (host, ks)

/-- `clever cuda`: host C with embedded CUDA launch stubs. Link with
`runtime/clever_cuda.c runtime/clever_rt.c -lcuda -lnvrtc -lm -lpthread`. `opts`: the
optimizer's options (its translation validator's mode: `clever cuda --tv`, `$CLEVER_TV`). -/
def compileCuda (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {}) :
    Except String String := do
  let core ← frontend src (gpu := .cuda)
  let (host, ks) ← buildCuda core optimize proven opts
  let c ← Backend.C.emitC host
  pure (if ks.isEmpty then c else c ++ Backend.Cuda.emitStubs ks ++ "\n")

/-- `clever cuda --cu`: pure CUDA C++ source for every `par(gpu) for` loop and every
standalone `kernel fun` in `src`. -/
def compileCU (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {}) :
    Except String String := do
  let core ← frontend src (gpu := .cuda)
  let core := if optimize then Core.Native.apply core else core
  let (m, notes) ← Flow.Lower.lowerProgramWith core optimize false optimize
    (if optimize then proven else [])
  let legalizeKernel (km : Flow.Module) : Except String Flow.Module := do
    let km ← if optimize then Flow.Optimize.optimize km false opts else pure km
    let km := if optimize then Flow.CopySplit.run km true else km
    let km ← Flow.Legalize.legalizeCuda km
    if optimize then Flow.Optimize.cleanup km (allowIdx64 := true) else pure km
  let r ← Flow.GpuKernel.extract m notes.gpuLoops "clever_cuda"
  let mut ks : List (Flow.GpuKernel.Kernel × Flow.Module) := []
  for k in r.kernels do
    let k ← Flow.GpuWarp.rewrite k
    ks := ks ++ [(k, ← legalizeKernel k.module)]
  let mut kfs : List (Core.Program × Core.Func × Flow.Module) := []
  for cf in core.funcs do
    if cf.isKernel then
      let fs := Flow.GpuKernel.reachable m [cf.name]
      let km0 : Flow.Module := { funcs := fs, imports := [], datas := m.datas, sites := m.sites }
      Flow.GpuKernel.checkProfile cf.pos km0 s!"kernel fun {cf.name}"
      let km ← legalizeKernel km0
      kfs := kfs ++ [(core, cf, km)]
  Backend.Cuda.emitCUModule ks kfs

/-- `clever expand --derive F` (SPEC-v3 §3.6): the impls (and helper functions) that the
`@derive(...)` attributes of the program's own types generate, as Clever text
(`Syntax.Print`). The program is checked first, so a program that does not compile prints its
errors instead. -/
def expandDerive (src : String) : Except String String := do
  let _ ← frontend src
  let (ast, _) ← parseResolved src
  -- as `Core.Elab` sees the declarations when it derives (module instances expanded, member
  -- and capability classes desugared)
  let ast ← Core.Instantiate.run ast
  let ast ← Core.Caps.desugar ast
  let ast ← Core.Actors.desugar ast
  let own (d : Syntax.Decl) : Bool := match d with
    | .data dd => dd.derivedProofs.role == .own
    | .enum ed => ed.derivedProofs.role == .own
    | _ => false
  let groups := (← Core.Derive.derivedDecls ast).filter (own ·.1)
  let header :=
    "// The impls `@derive(...)` generates (SPEC-v3 §3.6), as the compiler adds them after each\n" ++
    "// type. Names with `$` are the compiler's own (kept apart from the program's names); they\n" ++
    "// cannot be written in source.\n"
  if groups.isEmpty then return header ++ "// (no type of this file derives a trait)\n"
  let parts := groups.map fun (d, gen) =>
    let (what, derives) := match d with
      | .data dd => (if dd.isValue then s!"value class {dd.name}" else s!"data {dd.name}", dd.derives)
      | .enum ed => (s!"enum {ed.name}", ed.derives)
      | d => (d.name, [])
    s!"// @derive({", ".intercalate (derives.map (·.2))}) on {what}\n" ++
      "\n\n".intercalate (gen.map Syntax.Print.decl) ++ "\n"
  return header ++ "\n" ++ "\n".intercalate parts

/-- `clever js` (SPEC-v3 §11.2): Core → Flow optimized as on the wasm path, legalized for
`w32` (32-bit limbs), printed as an ES module (`Backend.Js.emitJs`). -/
def compileJs (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {}) :
    Except String String := do
  let core ← frontend src (platform := Core.Platform.js)
  -- the JS target has no world (SPEC-v3 §11.7: the typed API and `node f.mjs FN ARGS`), so
  -- the entry `main(io: Io)` (§4.5) is not built for it: a program that is only that entry
  -- is refused, and the script mode of one with exports says so for `main`
  let ioMain := core.findFunc? "clever_main"
  if let some f := ioMain then
    unless core.funcs.any (fun g => g.isExport && g.name != "clever_main") do
      throw (f.pos.errorAt "`clever js` cannot build `main(io: Io)`: a JS module has no world to run it with, only its exports (SPEC-v3 §4.5, §11.7); use `clever run F main` or `clever c F --exe`")
  Backend.Js.emitJs (← toFlow core .w32 optimize proven opts) (Backend.Js.apiSigs core)
    ioMain.isSome

/-! ### Source maps for `clever js -g` (SPEC-v3 §6.6) -/

/-- Base64 of a string's UTF-8 bytes. -/
def base64 (s : String) : String := Id.run do
  let tbl := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let bs := s.toUTF8
  let mut out := ""
  let mut i := 0
  while i < bs.size do
    let b0 := bs[i]!.toNat
    let b1 := if i + 1 < bs.size then bs[i + 1]!.toNat else 0
    let b2 := if i + 2 < bs.size then bs[i + 2]!.toNat else 0
    let n := b0 * 65536 + b1 * 256 + b2
    out := out.push tbl[n / 262144 % 64]! |>.push tbl[n / 4096 % 64]!
    out := out.push (if i + 1 < bs.size then tbl[n / 64 % 64]! else '=')
    out := out.push (if i + 2 < bs.size then tbl[n % 64]! else '=')
    i := i + 3
  return out

/-- The base64 VLQ of an integer (the source map v3 encoding). -/
def vlq (v : Int) : String := Id.run do
  let tbl := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray
  let mut n : Nat := if v < 0 then (-v).toNat * 2 + 1 else v.toNat * 2
  let mut out := ""
  repeat
    let digit := n % 32
    n := n / 32
    out := out.push tbl[if n > 0 then digit + 32 else digit]!
    if n == 0 then break
  return out

/-- The JS text of `clever js -g` with an inline source map (v3): every generated line from
a `// clv:line N` marker (`Backend.Js`, one per statement) to the next maps to line `N` of
`file` (a line indented less than a function body ends it), so a trap's stack trace (`node --enable-source-maps`) and a debugger show the
Clever line. -/
def withSourceMap (js file : String) : String := Id.run do
  let lines := js.splitOn "\n"
  let mut cur : Option Nat := none
  let mut prevLine : Int := 0
  let mut segs : Array String := #[]
  for l in lines do
    match l.splitOn "// clv:line " with
    | [_, n] => cur := n.trimAscii.toString.toNat?
    -- a line indented less than a function body (4) is the module's own code: a function
    -- header, its closing brace, the API wrappers
    | _ => if !(l.startsWith "    ") then cur := none
    match cur with
    | some n =>
      let srcLine : Int := n - 1
      segs := segs.push (vlq 0 ++ vlq 0 ++ vlq (srcLine - prevLine) ++ vlq 0)
      prevLine := srcLine
    -- a one-field segment: this line maps to no source line (rather than to the last one)
    | none => segs := segs.push (vlq 0)
  let name := (System.FilePath.mk file).fileName.getD file
  let esc (x : String) := x.replace "\\" "\\\\" |>.replace "\"" "\\\""
  let map := s!"\{\"version\":3,\"file\":\"{esc name}.mjs\",\"sources\":[\"{esc file}\"],\"names\":[],\"mappings\":\"{";".intercalate segs.toList}\"}"
  return js ++ (if js.endsWith "\n" then "" else "\n") ++
    s!"//# sourceMappingURL=data:application/json;base64,{base64 map}\n"

/-- Compile the explicit GPU stages of a checked module into a Vulkan shader module. -/
def compileSPIRV (src : String) (reflect := false) : Except String (ByteArray × String × List String) := do
  let shaders := (← frontend src).shaders
  let bytes ← Backend.SPIRV.emit shaders
  return (bytes, (if reflect then Backend.GpuReflection.manifest .spirv shaders [] else ""),
    Backend.GpuReflection.spirvWarnings shaders)

/-- Build all WGSL kernels of a checked program (`par(gpu) for` loops AND `kernel fun`
declarations), each optimized and legalized via `Flow.Legalize.legalize .w32` (32-bit limbs). -/
def buildWGSL (core : Core.Program) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) :
    Except String (List Backend.WGSL.WgslKernel) := do
  let (m, notes) ← Flow.Lower.lowerProgramWith core false false optimize
    (if optimize then proven else [])
  let optOpts : Flow.Optimize.Options := { inlineCap := some 60, off := ["inline"] }
  let legalizeKernel (km : Flow.Module) : Except String Flow.Module := do
    let km ← if optimize then Flow.Optimize.optimize km true optOpts else pure km
    let km := if optimize then Flow.CopySplit.run km true else km
    let km ← Flow.Legalize.legalize .w32 km optimize
    if optimize then Flow.Optimize.cleanup km else pure km
  let r ← Flow.GpuKernel.extract m notes.gpuLoops
  let mut wks : List Backend.WGSL.WgslKernel := []
  for k in r.kernels do
    let km ← legalizeKernel k.module
    wks := wks ++ [← Backend.WGSL.ofGpuKernel k km]
  for cf in core.funcs do
    if cf.isKernel then
      let fs := Flow.GpuKernel.reachable m [cf.name]
      let km0 : Flow.Module := { funcs := fs, imports := [], datas := m.datas, sites := m.sites }
      Flow.GpuKernel.checkProfile cf.pos km0 s!"kernel fun {cf.name}"
      let km ← legalizeKernel km0
      wks := wks ++ [← Backend.WGSL.ofKernelFun core cf km]
  pure wks

/-- `clever wgsl` (SPEC-v3 §5.8): compile every `par(gpu) for` and `kernel fun` of `src` to
WebGPU WGSL 1.0 (32-bit limbs). -/
def compileWGSLParts (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (reflect := false) : Except String (String × String) := do
  let core ← frontend src (gpu := .wgsl)
  if core.shaders.usesIntrinsic "atomicAdd" then throw "WebGPU WGSL needs atomic<u32> storage, which atomicAdd does not declare; use spirv or metal --msl"
  if core.shaders.usesRayQuery then throw "WebGPU WGSL does not support hardware ray queries; use spirv or metal --msl"
  if core.shaders.funcs.any (·.params.any (·.ty matches .runtimeArray _)) then
    throw "WebGPU WGSL does not support `Array<T>` bindings or bindless texture tables; use spirv or metal --msl"
  let source := Gpu.emit .wgsl core.shaders
  let ks := Backend.WGSL.nameKernels (← buildWGSL core optimize proven) (!source.isEmpty)
  let legacy ← if ks.isEmpty && core.shaders.funcs.any (·.stage != .helper) then pure ""
    else Backend.WGSL.emitNamedKernels ks
  let manifest := if reflect then Backend.GpuReflection.manifest .wgsl core.shaders
    (ks.map Backend.GpuReflection.wgslKernel) else ""
  return (source ++ legacy, manifest)

def compileWGSL (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) : Except String String :=
  (·.1) <$> compileWGSLParts src optimize proven

/-- `frontend` for the Lean model: the same checks, and every parallel `let` in its
sequential reading (`ParOutline.sequential`, SPEC-v3 §10.4) instead of outlined. -/
def frontendModel (src : String) : Except String Core.Program :=
  (do
    let (ast, r?) ← parseResolved src
    let (core, _) ← checkAstWith ast false none false true
    sealPackages src core r?).mapError (Pkg.relocate src)

def compileLean (src : String) (moduleName : String) : Except String String := do
  let core ← frontendModel src
  Backend.LeanModel.emitLeanModel core moduleName

/-! ## `clever run` argument syntax

Arguments are written like Clever literals: `42`, `0xFF`, `1_000`, `-5` for a signed
parameter (typed by the parameter),
`true`/`false`, `()`, arrays `[1, 2, 3]` (nested allowed), records `R(1, [2, 3])` (positional,
or just `(1, [2, 3])`). Borrowed parameters take the pointee value. No spaces are required;
the whole argument must be one shell word (quote it). -/

/-- Untyped argument tree. -/
inductive ArgTree where
  | atom (s : String)
  | list (xs : List ArgTree)
  | ctor (name : String) (xs : List ArgTree)
  /-- A JSON string (a `String` argument, SPEC-v3 §2.2): its UTF-8 bytes. -/
  | str (bytes : List Nat)
  deriving Repr, Inhabited

/-- The rest of a JSON string after its opening `"`: the UTF-8 bytes and what follows the
closing `"`. Escapes `\" \\ \/ \b \f \n \r \t \uXXXX` (surrogate pairs combined). -/
private partial def parseJsonStr (cs : List Char) (acc : Array Char := #[]) :
    Except String (List Nat × List Char) :=
  let hex4 (h : List Char) : Option Nat :=
    if h.length < 4 then none else
    (h.take 4).foldlM (fun n c =>
      if c.isDigit then some (n * 16 + (c.toNat - '0'.toNat))
      else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 'a'.toNat + 10))
      else if 'A' ≤ c && c ≤ 'F' then some (n * 16 + (c.toNat - 'A'.toNat + 10))
      else none) 0
  match cs with
  | [] => .error "unterminated string argument"
  | '"' :: rest => pure ((String.ofList acc.toList).toUTF8.toList.map (·.toNat), rest)
  | '\\' :: c :: rest =>
    match c with
    | '"' => parseJsonStr rest (acc.push '"')
    | '\\' => parseJsonStr rest (acc.push '\\')
    | '/' => parseJsonStr rest (acc.push '/')
    | 'b' => parseJsonStr rest (acc.push (Char.ofNat 8))
    | 'f' => parseJsonStr rest (acc.push (Char.ofNat 12))
    | 'n' => parseJsonStr rest (acc.push '\n')
    | 'r' => parseJsonStr rest (acc.push '\r')
    | 't' => parseJsonStr rest (acc.push '\t')
    | 'u' =>
      match hex4 rest with
      | none => .error "bad `\\u` escape in a string argument"
      | some hi =>
        if 0xD800 ≤ hi && hi < 0xDC00 then
          match rest.drop 4 with
          | '\\' :: 'u' :: r2 =>
            match hex4 r2 with
            | some lo =>
              if 0xDC00 ≤ lo && lo < 0xE000 then
                parseJsonStr (r2.drop 4) (acc.push (Char.ofNat (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00))))
              else .error "unpaired surrogate in a string argument"
            | none => .error "bad `\\u` escape in a string argument"
          | _ => .error "unpaired surrogate in a string argument"
        else if 0xDC00 ≤ hi && hi < 0xE000 then .error "unpaired surrogate in a string argument"
        else parseJsonStr (rest.drop 4) (acc.push (Char.ofNat hi))
    | c => .error s!"unknown escape `\\{c}` in a string argument"
  | c :: rest => parseJsonStr rest (acc.push c)

private def isAtomChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == ':'

/-- The atom at the front of `cs`: a run of atom characters, where a `-`/`+` right after the
`e` of a float exponent (`2.5e-3`, SPEC-v3 §5.7) continues the run. -/
private partial def atomTok (cs : List Char) (acc : List Char := []) : List Char :=
  match cs with
  | c :: rest =>
    if isAtomChar c then atomTok rest (acc ++ [c])
    else if (c == '-' || c == '+') && acc.getLast? == some 'e' && (acc.headD ' ').isDigit &&
        ((rest.headD ' ').isDigit) then atomTok rest (acc ++ [c])
    else acc
  | [] => acc

mutual
private partial def parseTree (cs : List Char) : Except String (ArgTree × List Char) :=
  match cs.dropWhile (·.isWhitespace) with
  | '[' :: rest => do
    let (xs, rest) ← parseSeq rest ']'
    pure (.list xs, rest)
  | '(' :: rest => do
    let (xs, rest) ← parseSeq rest ')'
    pure (.ctor "" xs, rest)
  | '"' :: rest => do
    let (bs, rest) ← parseJsonStr rest
    pure (.str bs, rest)
  | cs =>
    -- a leading `-` belongs to a negative integer atom
    let (sign, cs') := match cs with
      | '-' :: r => ("-", r)
      | r => ("", r)
    let tok := atomTok cs'
    if !sign.isEmpty then
      if tok.isEmpty then .error s!"bad argument near `{String.ofList (cs.take 10)}`"
      else pure (.atom (sign ++ String.ofList tok), cs'.drop tok.length)
    else
    if tok.isEmpty then .error s!"bad argument near `{String.ofList (cs.take 10)}`"
    else
      let rest := cs.drop tok.length
      match rest with
      | '(' :: rest' => do
        let (xs, rest'') ← parseSeq rest' ')'
        pure (.ctor (String.ofList tok) xs, rest'')
      | _ => pure (.atom (String.ofList tok), rest)

private partial def parseSeq (cs : List Char) (close : Char) :
    Except String (List ArgTree × List Char) :=
  match cs.dropWhile (·.isWhitespace) with
  | c :: rest => if c == close then pure ([], rest) else go (c :: rest) []
  | [] => .error s!"missing `{close}` in argument"
where
  go (cs : List Char) (acc : List ArgTree) : Except String (List ArgTree × List Char) := do
    let (t, rest) ← parseTree cs
    match rest.dropWhile (·.isWhitespace) with
    | ',' :: rest' => go rest' (acc ++ [t])
    | c :: rest' => if c == close then pure (acc ++ [t], rest')
                    else .error s!"expected `,` or `{close}` in argument, got `{c}`"
    | [] => .error s!"missing `{close}` in argument"
end

/-- Parse a natural-number literal: decimal, `0x` hex or `0b` binary, `_` separators,
optional `u8`…`u128` suffix (ignored; the parameter type decides). -/
def parseNat? (s : String) : Option Nat :=
  let s := s.replace "_" ""
  let s := ["u128", "u64", "u32", "u16", "u8", "i128", "i64", "i32", "i16", "i8"].foldl
    (fun s suf => if s.endsWith suf then (s.dropEnd suf.length).toString
                  else s) s
  let digits (base : Nat) (cs : List Char) : Option Nat :=
    if cs.isEmpty then none else
    cs.foldl (fun acc c => acc.bind fun a =>
      let d? := if c.isDigit then some (c.toNat - '0'.toNat)
        else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
        else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
        else none
      d?.bind fun d => if d < base then some (a * base + d) else none) (some 0)
  match s.toList with
  | '0' :: 'x' :: cs | '0' :: 'X' :: cs => digits 16 cs
  | '0' :: 'b' :: cs | '0' :: 'B' :: cs => digits 2 cs
  | cs => digits 10 cs

/-- A float argument (SPEC-v3 §5.7): its bits as `f32:0x3fc00000` / `f64:0x..` (how values
render), or a decimal such as `-1.5` or `2.5e-3`, rounded to nearest even. -/
def parseFloatArg? (w : Width) (s : String) : Option Nat :=
  let f := if w == .w32 then Clever.SoftFloat.f32 else Clever.SoftFloat.f64
  let pre := s!"f{w.bits}:"
  if s.startsWith pre then
    match parseNat? (s.drop pre.length).toString with
    | some n => if n < 2 ^ w.bits then some n else none
    | none => none
  else
    let (neg, body) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
    let (mantS, expS) := match body.splitOn "e" with
      | [m, e] => (m, some e)
      | _ => (body, none)
    let (ip, fp) := match mantS.splitOn "." with
      | [i, fr] => (i, fr)
      | _ => (mantS, "")
    let digitsOk (t : String) : Bool := t.all Char.isDigit
    if ip.isEmpty || !digitsOk ip || !digitsOk fp then none else
    let e : Option Int := match expS with
      | none => some 0
      | some t =>
        let (en, tb) := if t.startsWith "-" then (true, (t.drop 1).toString)
          else if t.startsWith "+" then (false, (t.drop 1).toString) else (false, t)
        if tb.isEmpty || !digitsOk tb then none
        else some (if en then -(tb.toNat! : Int) else tb.toNat!)
    e.map fun e => Clever.SoftFloat.ofDecimal f neg (ip ++ fp).toNat! (e - fp.length)

/-- Check an argument tree against a Core type. -/
partial def treeToValue (env : RecordEnv) : Ty → ArgTree → Except String Value
  | .bool, .atom "true" => pure (.bool true)
  | .bool, .atom "false" => pure (.bool false)
  | .unit, .ctor "" [] => pure .unit
  | .uint w, .atom s =>
    match parseNat? s with
    | some n => if w.fits n then pure (.uint w n)
                else .error s!"argument {s} does not fit in {w.typeName}"
    | none => .error s!"bad integer argument `{s}`"
  | .sint w, .atom s =>
    let (neg, body) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
    match parseNat? body with
    | some n =>
      let i : Int := if neg then -(n : Int) else n
      if w.sfits i then pure (.sint w (w.ofInt i))
      else .error s!"argument {s} does not fit in {w.sTypeName}"
    | none => .error s!"bad integer argument `{s}`"
  | .float w _, .atom s =>
    match parseFloatArg? w s with
    | some n => pure (.float w n)
    | none => .error s!"bad F{w.bits} argument `{s}` (write `f{w.bits}:0x..` bits or a decimal)"
  | .array e n, .list xs => do
    if xs.length != n then .error s!"expected {n} array elements, got {xs.length}"
    pure (.array e (← xs.mapM (treeToValue env e)))
  -- a slice argument is written like an array, of any length (SPEC-v1 §3.4)
  | .slice e, .list xs => do pure (.slice e (← xs.mapM (treeToValue env e)))
  -- a `Buf<T>` / `Bytes` argument is written like a slice (SPEC-v3 §2.2)
  | .buf e, .list xs => do pure (.buf e (← xs.mapM (treeToValue env e)))
  -- a `String` (SPEC-v3 §2.2) is passed as its bytes, the representation after erasure
  | .str, .str bs => pure (.buf .u8 (bs.map (.uint .w8 ·)))
  | .adt "Option" [t], .ctor "Some" [x] => do pure (.variant (.adt "Option" [t]) "Some" [← treeToValue env t x])
  | .adt "Option" [t], .atom "None" => pure (.variant (.adt "Option" [t]) "None" [])
  | .record r, .ctor name xs => do
    if name != "" && name != r then .error s!"expected a {r}, got {name}(..)"
    let some d := env.find? r | .error s!"unknown record {r}"
    if xs.length != d.fields.length then
      .error s!"{r} has {d.fields.length} fields, got {xs.length}"
    pure (.record r (← (d.fields.zip xs).mapM fun (f, x) => treeToValue env f.ty x))
  -- an enum value (SPEC-v3 §0.8 F7): `E.V`, `E.V(a, b)`; `Some(x)`, `None`, `Ok(x)`, `Err(e)`
  | t@(.adt n _), x => do
    let some d := env.enumDef? t | .error s!"unknown enum {t}"
    let (name, xs) := match x with
      | .atom a => (a, [])
      | .ctor c xs => (c, xs)
      | .list _ | .str _ => ("", [])
    let vn := if n == "Option" || n == "Result" then name
      else if name.startsWith (n ++ ".") then (name.drop (n.length + 1)).toString else ""
    let some (_, vd) := d.variant? vn | .error s!"expected a variant of {t}, got `{name}`"
    if xs.length != vd.fields.length then
      .error s!"{name} has {vd.fields.length} fields, got {xs.length}"
    pure (.variant t vd.name (← (vd.fields.zip xs).mapM fun (f, x) => treeToValue env f.ty x))
  | t, x => .error s!"argument {repr x} does not match type {t}"

/-- Parse one `clever run` argument for a parameter of type `ty`. -/
def parseValue (env : RecordEnv) (ty : Ty) (s : String) : Except String Value := do
  let (t, rest) ← parseTree s.toList
  unless rest.all (·.isWhitespace) do
    .error s!"trailing characters in argument `{s}`"
  treeToValue env ty t

/-- Check a `clever run` call of `fn` and parse its arguments against the parameter types. -/
def parseCall (core : Core.Program) (fn : String) (args : List String) :
    Except String (List Value) := do
  let some f := core.findFunc? fn | .error s!"no function named `{fn}`"
  if f.isExtern then .error s!"`{fn}` is extern; cannot run it"
  if args.length != f.params.length then
    .error s!"`{fn}` takes {f.params.length} arguments, got {args.length}"
  -- a function with `String`s in its signature reads them as declared (SPEC-v3 §2.2)
  let tys := match f.hostSig with
    | some (ts, _) => ts
    | none => f.params.map (·.ty)
  ((f.params.zip tys).zip args).mapM fun ((p, ty), a) =>
    match parseValue core.recordEnv ty a with
    | .ok v => .ok v
    | .error e => .error s!"parameter `{p.name}`: {e}"

/-- `prepareRun` of a program already checked for `platformOf t`. -/
def prepareRunCore (core : Core.Program) (fn : String) (args : List String) (t : Target := .interp)
    (optimize : Bool := true) (proven : List (String × Nat × String) := [])
    (opts : Flow.Optimize.Options := {}) :
    Except String (Core.Program × Flow.Module × List Value) := do
  let vals ← parseCall core fn args
  let m ← toFlow core t optimize proven opts
  pure (core, m, vals)

/-- The compiled program, Flow module and arguments of a `clever run` call. -/
def prepareRun (src : String) (fn : String) (args : List String) (t : Target := .interp)
    (optimize : Bool := true) (proven : List (String × Nat × String) := [])
    (opts : Flow.Optimize.Options := {}) :
    Except String (Core.Program × Flow.Module × List Value) := do
  -- the module of target `t` answers `targetOs()` as that target's build does
  prepareRunCore (← frontend src (platform := platformOf t)) fn args t optimize proven opts

/-- Run a prepared call on `engine` (SPEC-v3 §6.11: the fast interpreter by default, the
reference with `--interp=spec`). -/
def runPrepared (engine : Flow.InterpFast.Engine) (core : Core.Program) (m : Flow.Module)
    (fn : String) (vals : List Value) : Except String Flow.Interp.RunResult := do
  -- SPEC-v3 §2.5: a function below a stack check point takes the caller's stack count
  if core.stackLimit.isSome then
    if let some f := m.findFunc? fn then
      if f.export_.isNone && f.params.getLast?.any (fun p =>
          (f.findLocal? p).any (·.name == Flow.StackLimit.paramName)) then
        throw s!"`{fn}` takes the caller's stack count of `@limits(stack = ..)` (SPEC-v3 §2.5); run an `export` that calls it"
  let r ← Flow.InterpFast.runFunction engine core m fn vals
  -- a `String` result is rendered as a string (SPEC-v3 §0.8 F7)
  match (core.findFunc? fn).bind (·.hostSig) with
  | some (_, rt) => pure { r with outcome := r.outcome.map (Core.Value.asHost rt) }
  | none => pure r

/-- `clever run`: compile `src` for the interpreter and call `fn` with the given arguments.

With `t = .c` or `.wasm` the interpreter instead runs the Flow module that target's backend
prints (optimized unless `optimize = false`, then legalized). The differential fuzzer uses
this to compare the optimizer's output with the reference text exactly, trap reasons
included, rather than only `value` / `TRAP` as seen through a backend. -/
def run (src : String) (fn : String) (args : List String) (t : Target := .interp)
    (optimize : Bool := true) (proven : List (String × Nat × String) := [])
    (opts : Flow.Optimize.Options := {}) (engine : Flow.InterpFast.Engine := .fast) :
    Except String Flow.Interp.RunResult := do
  let (core, m, vals) ← prepareRun src fn args t optimize proven opts
  runPrepared engine core m fn vals

/-- One call of `clever run F --calls CALLS` against a program elaborated once (`core`) and
lowered once (`m`, kept as the lowering's result): the result `run src fn args t ...` gives, in
`run`'s error order (a call that does not parse reports that before a lowering error). -/
def runCall (core : Core.Program) (m : Except String Flow.Module) (fn : String)
    (args : List String) (engine : Flow.InterpFast.Engine := .fast) :
    Except String Flow.Interp.RunResult := do
  let vals ← parseCall core fn args
  let m ← m
  runPrepared engine core m fn vals

/-! ## Programs with `main(io: Io)` (SPEC-v3 §4.5) -/

/-- The zero value of a model type (a capability parameter of `main` other than `Io` starts
as its model's zero value in model mode). -/
partial def zeroValue (env : RecordEnv) : Ty → Except String Value
  | .bool => pure (.bool false)
  | .uint w => pure (.uint w 0)
  | .sint w => pure (.sint w 0)
  | .float w _ => pure (.float w 0)
  | .unit => pure .unit
  | .array e n => do pure (.array e (← (List.range n).mapM fun _ => zeroValue env e))
  | .record r => do
    let some d := env.find? r | throw s!"unknown record {r}"
    pure (.record r (← d.fields.mapM (zeroValue env ·.ty)))
  | t => throw s!"`main` cannot start with a zero value of type {t}"

/-- The arguments of `clever_main`: the run's `Io` (standard output is stream 1, standard
error stream 2, standard input stream 0, every counter 0), then the zero model value of
every other capability parameter. -/
def mainArgs (core : Core.Program) : Except String (List Value) := do
  let some f := core.findFunc? "clever_main"
    | throw "no `main(io: Io)` in this program"
  let env := core.recordEnv
  f.params.mapM fun q => do
    let v ← zeroValue env q.ty
    match q.ty, v with
    | .record "Io", .record "Io" fs =>
      let some d := env.find? "Io" | throw "no record Io"
      pure (.record "Io" ((d.fields.zip fs).map fun (fd, x) => match fd.name, x with
        | "out", .record r (_ :: rest) => .record r (.uint .w64 1 :: rest)
        | "err", .record r (_ :: rest) => .record r (.uint .w64 2 :: rest)
        | _, x => x))
    | _, v => pure v

/-- Run `main(io: Io)` of a checked program in the reference interpreter with the world `w`
(standard input, clock, seed, arguments, files, network oracle). The result carries what it
wrote and the world it left. -/
def runMainCore (core : Core.Program) (w : Flow.Interp.World)
    (engine : Flow.InterpFast.Engine := .fast) : Except String Flow.Interp.RunResult := do
  let args ← mainArgs core
  let m ← toFlow core .interp
  Flow.InterpFast.runFunctionWith engine { fuel := Flow.Interp.runFuel, world := some w } core m
    "clever_main" args

/-- `clever run F main`: run the program in the reference interpreter with the world `w`. -/
def runMain (src : String) (w : Flow.Interp.World) (engine : Flow.InterpFast.Engine := .fast) :
    Except String Flow.Interp.RunResult := do
  runMainCore (← frontend src) w engine

/-- This process's umask. -/
@[extern "clever_driver_umask"]
private opaque umask : BaseIO UInt32

/-- The permission bits of an entry, a link not followed; above 0o7777: unknown. -/
@[extern "clever_driver_mode"]
private opaque modeOf (path : @& String) : BaseIO UInt32

/-- `chmod`: 0, or the error number. -/
@[extern "clever_driver_chmod"]
private opaque chmod (path : @& String) (mode : UInt32) : BaseIO UInt32

/-- A new file with these permission bits from its first moment (whatever the umask), holding
`b`: 0, or the error number. -/
@[extern "clever_driver_put"]
private opaque putNew (path : @& String) (b : @& ByteArray) (mode : UInt32) : BaseIO UInt32

private def withBits (path : System.FilePath) (rel : String) (tree : Flow.Interp.World) :
    IO Flow.Interp.World := do
  let mode ← modeOf path.toString
  return if mode ≤ 0o7777 then { tree with modes := tree.modes.push (rel, mode.toNat) } else tree

/-- Snapshot the interpreter root without traversing links or reading devices.
Entries with denied contents still appear in their parent's directory scan. -/
private partial def loadTree (root : System.FilePath) (rel : String := "")
    (tree : Flow.Interp.World := {}) : IO Flow.Interp.World := do
  let mut tree := tree
  let here : System.FilePath := if rel.isEmpty then root else root / rel
  for e in ← here.readDir do
    let r := if rel.isEmpty then e.fileName else rel ++ "/" ++ e.fileName
    let m ← e.path.symlinkMetadata
    let mt := m.modified.sec.toNat * 1000000000 + m.modified.nsec.toNat
    tree := { tree with mtimes := tree.mtimes.push (r, mt), links := tree.links.push (r, m.numLinks.toNat) }
    tree ← withBits e.path r tree
    let kind := match m.type with
      | .file => 1 | .dir => 2 | .symlink => 3 | .other => 4
    try
      if kind == 2 then
        tree ← loadTree root r { tree with dirs := tree.dirs.push r }
        continue
      if kind == 1 then
        tree := { tree with files := tree.files.push (r, ← IO.FS.readBinFile e.path) }
        continue
    catch err =>
      unless err matches .permissionDenied .. do throw err
    tree := { tree with opaqueEntries := tree.opaqueEntries.push ⟨r, kind, m.byteSize.toNat⟩ }
  pure tree

/-- A network oracle file (SPEC-v3 §4.4): one line per peer, the bytes it sends, with the
escapes `\n`, `\\` and `\xHH`. -/
def parseNetOracle (txt : String) : Array ByteArray := Id.run do
  let hexv (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else if c ≥ 'a' && c ≤ 'f' then c.toNat - 'a'.toNat + 10
    else if c ≥ 'A' && c ≤ 'F' then c.toNat - 'A'.toNat + 10 else 0
  let mut out := #[]
  for line in (txt.splitOn "\n").filter (!·.isEmpty) do
    let cs := line.toList.toArray
    let mut b := ByteArray.empty
    let mut i := 0
    while i < cs.size do
      let c := cs[i]!
      if c == '\\' && i + 1 < cs.size then
        match cs[i + 1]! with
        | 'n' => b := b.push 10; i := i + 2
        | 'x' => b := b.push (UInt8.ofNat (hexv cs[i + 2]! * 16 + hexv cs[i + 3]!)); i := i + 4
        | d => b := b.push (UInt8.ofNat d.toNat); i := i + 2
      else
        for x in (String.singleton c).toUTF8.toList do b := b.push x
        i := i + 1
    out := out.push b
  out

/-- Write the run's file system back below `root`: new directories, changed and new files,
removed files and directories, permission bits. A file that the run made with permissions of
its own never has others here either. -/
def syncTree (root : System.FilePath) (files0 : Array (String × ByteArray)) (dirs0 : Array String)
    (modes0 : Array (String × Nat)) (ws : Flow.Interp.WState) : IO Unit := do
  if !ws.fsInit then return
  let bits (modes : Array (String × Nat)) (p : String) := (modes.find? (·.1 == p)).map (·.2)
  let must (p : String) (why : UInt32) : IO Unit := do
    if why != 0 then throw (IO.userError s!"{root / p}: error number {why}")
  for d in ws.dirs.qsort (·.length < ·.length) do
    if !dirs0.contains d then IO.FS.createDirAll (root / d)
  for (p, c) in ws.files do
    let old := files0.find? (·.1 == p)
    if old.map (·.2.toList) == some c.toList then continue
    match bits ws.modes p with
    | none => IO.FS.writeBinFile (root / p) c
    | some m =>
      if old.isSome && bits modes0 p == some m && m &&& 0o200 != 0 then IO.FS.writeBinFile (root / p) c
      else
        -- another file than before: replaced by a rename, made anew, or with other permissions
        if old.isSome then IO.FS.removeFile (root / p)
        must p (← putNew (root / p).toString c m.toUInt32)
  for (p, _) in files0 do
    if !ws.files.any (·.1 == p) then IO.FS.removeFile (root / p)
  for d in dirs0.qsort (·.length > ·.length) do
    if !ws.dirs.contains d then IO.FS.removeDir (root / d)
  -- last, and the deepest first: a folder may lose the bits that let us into it
  for (p, m) in ws.modes.qsort (·.1.length > ·.1.length) do
    if bits modes0 p != some m then must p (← chmod (root / p).toString m.toUInt32)

/-- One read of standard input; empty at the end and on an error (`lastError`). -/
@[extern "clever_driver_read"]
private opaque readChunk (capacity : UInt32) : BaseIO ByteArray

/-- How many bytes of `b` from `start` on descriptor `fd` took: all, or `lastError` says why. -/
@[extern "clever_driver_write"]
private opaque writeBytes (fd : UInt32) (b : @& ByteArray) (start : UInt64) : BaseIO UInt64

/-- The error number of the last `readChunk` or `writeBytes`, 0 when it did not fail. -/
@[extern "clever_driver_error"]
private opaque lastError : BaseIO UInt32

/-- Everything on standard input, and why it ended there. -/
partial def readStdinAll : BaseIO (ByteArray × Nat) := do
  let rec go (acc : ByteArray) : BaseIO (ByteArray × Nat) := do
    let b ← readChunk 65536
    if b.isEmpty then return (acc, (← lastError).toNat) else go (acc ++ b)
  go .empty

/-- Write `b[sent ..]` to `fd`. The first byte that did not go and the error number, unless
`known` already says so. -/
private def publish (fd : UInt32) (b : ByteArray) (sent : Nat) (known : Option (Nat × Nat)) :
    BaseIO (Option (Nat × Nat)) := do
  if sent ≥ b.size then return known
  let n ← writeBytes fd b sent.toUInt64
  if known.isSome || sent + n.toNat ≥ b.size then return known
  return some (sent + n.toNat, (← lastError).toNat)

/-- The normal end of a run (SPEC-v3 §4.4, "I/O errors"), as `sysio_finish` of
lib/std/src/sys/console.clvr: report the errors and choose the exit status. -/
private def finishRun (status : UInt32) (input output : Nat) : BaseIO UInt32 := do
  let say (what : String) (why : Nat) : BaseIO Unit := do
    let reason := match why with
      | 5 => "input/output error" | 9 => "bad file descriptor" | 21 => "is a directory"
      | 27 => "file too large" | 28 => "no space left on device" | n => s!"error number {n}"
    discard <| writeBytes 2 s!"error: cannot {what}: {reason}\n".toUTF8 0
  if input != 0 then say "read standard input" input
  if output != 0 && output != 32 then say "write standard output" output
  return if status != 0 then status else if input != 0 then 1
    else if output == 32 then 141 else if output != 0 then 1 else 0

/-- Run `main(io: Io)` of `core` in the interpreter with this process's standard input, the
tree below `root` (written back after the run; without it the file system starts empty and
stays in memory), the network oracle of `net` and the arguments `progArgs`; print what it
wrote, then its result when that is not `Unit`. The exit code: 0, or 3 after a trap (the
trap line on standard error). -/
partial def runWorld (core : Core.Program) (clock seed : Nat) (engine : Flow.InterpFast.Engine)
    (root net : Option String) (progArgs : List String) (env : List (String × String) := []) :
    IO (Except String UInt32) := do
  let params ← match mainArgs core with
    | .error e => return .error e
    | .ok a => pure a
  let m ← match toFlow core .interp with
    | .error e => return .error e
    | .ok m => pure m
  let live := m.imports.any (·.name == "clever_io_read_some")
  let (input, inputError) ← if live then pure (ByteArray.empty, 0) else readStdinAll
  let tree ← match root with
    | some r => loadTree r (tree := ← withBits r "" { umask := (← umask).toNat })
    | none => pure {}
  let cpus ← try pure (← Std.Internal.UV.System.cpuInfo).size catch _ => pure 1
  let env := env.toArray.map fun (k, v) => (k, v.toUTF8)
  let peers ← match net with
    | some f => pure (parseNetOracle (← IO.FS.readFile f))
    | none => pure #[]
  let args := progArgs.toArray.map (·.toUTF8)
  -- The interpreter remains pure. Replay the same world up to each new
  -- input boundary, publishing only new output and committing files once.
  let mut w : Flow.Interp.World := { tree with input, inputOpen := live, inputError, clock, seed, args, cpus, peers, env }
  let mut sent := 0
  let mut sentErr := 0
  repeat
    let r ← match Flow.InterpFast.runFunctionWith engine
        { fuel := Flow.Interp.runFuel, world := some w } core m "clever_main" params with
      | .error e => return .error e
      | .ok r => pure r
    -- `Out.error` answered that nothing had failed. When a write before such a question did
    -- fail, what the run did after it is void: replay, now with the answer.
    let outFault ← publish 1 r.out sent w.outFault
    if w.outFault.isNone then
      if let some (at_, _) := outFault then
        w := { w with outFault }
        if let some size := r.world.outAsked.find? (· > at_) then
          sent := size
          continue
    sent := r.out.size
    let errFault ← publish 2 r.err sentErr w.errFault
    if w.errFault.isNone then
      if let some (at_, _) := errFault then
        w := { w with errFault }
        if let some size := r.world.errAsked.find? (· > at_) then
          sentErr := size
          continue
    sentErr := r.err.size
    if r.world.inputRequest > 0 then
      let b ← readChunk (min 65536 r.world.inputRequest).toUInt32
      let inputError := (← lastError).toNat
      let input := w.input ++ b
      w := { w with input, inputError, inputOpen := !b.isEmpty, inputEnds := w.inputEnds.push input.size }
      continue
    let finish (status : UInt32) (output := w.outFault) :=
      finishRun status r.world.inFault ((output.map (·.2)).getD 0)
    if let some d := root then syncTree d tree.files tree.dirs tree.modes r.world
    match r.outcome with
    -- `main(io: Io): U8` (SPEC-v3 §4.13, 2026-11-15): the process's exit status
    | .ok (.uint .w8 c) => return .ok (← finish c.toUInt32)
    | .ok v =>
      -- the result is output like the program's own
      let output ← if v == Core.Value.unit then pure w.outFault
        else publish 1 (Core.Value.render v ++ "\n").toUTF8 0 w.outFault
      return .ok (← finish 0 output)
    | .error reason => IO.eprintln s!"trap: {reason}"; return .ok 3

/-- The private implementation is typechecked apart from all user declarations.
Callbacks cannot be supplied by a user or resolved against a package. Only the
existing world ABI and file-local C entry points root the native call graph. -/
def systemCore (platform : Core.Platform) : Except String Core.Program := do
  let ast ← SystemIO.program ()
  let pre ← Syntax.Parser.parseProgram unsafePrelude
  let p ← checkAst { ast with decls := ast.decls ++ pre.decls } (platform := platform)
  let roots := (← Syntax.Parser.parseProgram ioPrelude).decls.flatMap fun
    | .func f => if f.isExtern then [f.name] else []
    | .data d => d.capMembers.filterMap (·.hostSymbol)
    | _ => []
  let funcs := p.funcs.map fun f =>
    if f.origin.isSystem && !f.isExtern && (roots.contains f.name || f.name.startsWith "sysio_")
    then { f with isExport := true } else f
  return { p with funcs }

/-- The standalone runtime also needs the native backend's scalar load/store helpers. -/
def systemC (platform : Core.Platform) (standalone := false) : Except String String := do
  let m ← toFlow (← systemCore platform) .c
  let c ← Backend.C.emitCWith .native m (systemUnit := true)
  return (if standalone then "\n".intercalate Backend.C.runtimePrelude else "") ++ c

/-- Native syscall adapters. Keep in sync with clever_io.c, clever_sys.c and clever_uring.c (include_str revision 42). -/
def ioRuntimeC (platform : Core.Platform) : Except String String := do
  let host := include_str "../runtime/clever_io.c"
  let sys := include_str "../runtime/clever_sys.c"
  let host := host.replace "#include \"clever_sys.c\"" sys
  let host := host.replace "#include \"clever_uring.c\"" (include_str "../runtime/clever_uring.c")
  return host.replace "#include \"clever_sys.inc\"" (← systemC platform)

/-- Tells clever_uring.c that tasks of the program `c` park on descriptors: a wait key of
`Flow.Executor` is in it. (A program's own literal of that value only costs it the ring.) -/
def fdTasksDefine (c : String) : String :=
  let has (k : Nat) := c.contains s!"UINT64_C(0x{String.ofList (Nat.toDigits 16 k)})"
  if has Flow.Executor.keyIoRead || has Flow.Executor.keyIoWrite then "#define CLV_FD_TASKS 1\n" else ""

/-- The checks of `main` that `clever c --exe` makes before it builds. -/
def exeMainCheck (core : Core.Program) (sandbox := false) : Except String Unit := do
  let some f := core.findFunc? "clever_main"
    | throw "--exe: the program has no `main(io: Io)` (SPEC-v3 §4.5)"
  if sandbox || core.netPolicy.isSome then Backend.Sandbox.checkEntry core f
  let status := f.ret == .uint .w8
  if !f.ret.isUnit && !status then throw "--exe: `main` returns Unit, or its exit status as U8"

/-- The C `main` of an executable (`clever c --exe`): builds the run's `Io` and the zero model
value of every other capability parameter, calls `clever_main`, and exits. With `sandbox`
(`--sandbox`, the capabilities the build can exercise) it first installs the kernel sandbox
(`Backend.Sandbox`), before any Clever code runs. -/
def exeEntryLines (core : Core.Program) (sandbox : Option Backend.Sandbox.Caps := none) :
    Except String (List String) := do
  exeMainCheck core sandbox.isSome
  let some f := core.findFunc? "clever_main" | throw "--exe: no main"
  let status := f.ret == .uint .w8
  let env := core.recordEnv
  let args ← mainArgs core
  let mut decls : List String := []
  let mut names : List String := []
  for (q, k) in f.params.zipIdx do
    let n := s!"clv_arg{k}"
    let size := Ty.sizeOf env q.ty
    let bytes := Flow.Lower.writeValue env (Array.replicate size 0) 0 ((args[k]?).getD .unit)
    decls := decls ++ [s!"  static _Alignas(16) uint8_t {n}[{max size 1}] = \{" ++
      ", ".intercalate (bytes.toList.map (toString ·.toNat)) ++ "};"]
    names := names ++ [n]
  let sb := match sandbox with
    | some c => Backend.Sandbox.installLines c core.netPolicy
    | none => []
  pure (sb ++ ["", "/* clever c --exe (SPEC-v3 §4.5): the process entry point */",
    "int main(int argc, char **argv) {"] ++ (if sandbox.isSome then ["  (void)ioCpuCount();", "  clv_install_sandbox();"] else []) ++
    ["  clv_install_trap_report();"] ++
    ["  clv_io_argc = argc - 1;", "  clv_io_argv = argv + 1;"] ++ decls ++
    (if status then [s!"  int clv_status = (int)clever_main({", ".intercalate names});", "  return clv_io_finish(clv_status);", "}", ""]
     else [s!"  clever_main({", ".intercalate names});", "  return clv_io_finish(0);", "}", ""]))

/-- Linux libc must see the feature macro before the program or shared header
includes stdlib.h, otherwise strict C11 hides realpath from the sandbox. -/
def ioPreamble (platform : Core.Platform) : String :=
  if platform.os == "linux" then "#ifndef _GNU_SOURCE\n#define _GNU_SOURCE\n#endif\n" else ""

/-- Adds the foreign calls of `xs` to `acc`, and whether it has a `par`. -/
private partial def externsAndPar (acc : Array String × Bool) (xs : List Flow.Inst) :
    Array String × Bool :=
  xs.foldl (init := acc) fun acc i => match i with
    | .call .extern _ name _ => (acc.1.push name, acc.2)
    | .par .. => (acc.1, true)
    | .block _ b | .loop _ b => externsAndPar acc b
    | .ite _ t e => externsAndPar (externsAndPar acc t) e
    | .switch _ _ arms d => externsAndPar (arms.foldl (fun acc a => externsAndPar acc a.2) acc) d
    | _ => acc

/-- Whether tasks of the module park on descriptors: it makes a wait key of that kind (Flow.Coro). -/
def fdTasks (m : Flow.Module) : Bool :=
  let ioKey : Flow.Operand → Bool
    | .imm _ k => k == Flow.Executor.keyIoRead || k == Flow.Executor.keyIoWrite
    | _ => false
  m.funcs.any fun f => (Backend.C.flatInsts f.body).any fun
    | .bin _ .or _ a b => ioKey a || ioKey b
    | _ => false

/-- What `linuxModules` reads of the program, which with the platform determines the runtime
and its Flow module. -/
structure LinuxInputs where
  darwin : Bool
  /-- Only specialize the allocator and TLS when both Core and the complete
  lowered module exclude workers. -/
  sharedHeap : Bool
  guarded : Bool
  /-- Foreign calls of the lowered program. -/
  imports : Std.HashSet String
  /-- Whether `Net.poller` may be an io_uring: a Linux program that has a poller and no task
  that parks on a descriptor. -/
  ringPoller : Bool

def linuxInputs (core : Core.Program) (m : Flow.Module) (platform : Core.Platform)
    (directLLVM := false) (reached : Option Flow.Module := none) : Except String LinuxInputs := do
  if core.netPolicy.isSome then throw "cleverlibc does not support annotated sandbox policies"
  let darwin := platform.os == "darwin" && platform.arch == "aarch64"
  if !darwin && (platform.os != "linux" || !["aarch64", "x86_64"].contains platform.arch) then
    throw "cleverlibc requires Linux arm64/x86_64 or Darwin arm64"
  -- one walk of every body, the unreached ones for their `par`
  let scans := Par.parMap (fun f => (f.name, externsAndPar (#[], false) f.body)) m.funcs.toArray
    (minChunk := 64)
  -- Indirect callbacks need not be reachable
  -- through the ordinary direct-call graph used for dead-code elimination.
  let sharedHeap := !directLLVM || core.funcs.any (fun f => f.isSuspend && f.isExport) ||
    scans.any fun (name, _, par) => name == Flow.Executor.runFn || par
  let app := reached.getD (Backend.C.dropUnreachable m)
  let live : Std.HashSet String := app.funcs.foldl (fun h f => h.insert f.name) {}
  -- Use actual foreign calls after lowering, not declarations from the prelude.
  let imports : Std.HashSet String := scans.foldl (init := {}) fun h (name, externs, _) =>
    if live.contains name then externs.foldl (·.insert ·) h else h
  let guarded := directLLVM && imports.any (·.startsWith "clever_jit_call_guarded")
  let ringPoller := !darwin && imports.contains "clever_net_poller" && !fdTasks app
  return { darwin, sharedHeap, guarded, imports, ringPoller }

/-- Both native backends share the checked platform module and foreign-call boundary. -/
def linuxModules (core : Core.Program) (m : Flow.Module) (host : Backend.C.HostOpts)
    (platform : Core.Platform) (directLLVM := false) : Except String (SystemIO.LinuxUnit × Flow.Module) := do
  let { darwin, sharedHeap, guarded, imports, ringPoller } ← linuxInputs core m platform directLLVM
  let arm := platform.arch == "aarch64"
  let u ← SystemIO.linuxProgram arm m.limits.heap sharedHeap darwin guarded
    (ringPoller := ringPoller)
  let pre ← Syntax.Parser.parseProgram unsafePrelude
  let sys ← checkAst { u.ast with decls := u.ast.decls ++ pre.decls } (platform := platform)
  let funcs := sys.funcs.map fun f =>
    if f.origin.isSystem && !f.isExtern &&
       (["sysio_", "clever_", "ioArg", "ioEnv", "ioCpu"].any (f.name.startsWith ·)) &&
       (!f.name.startsWith "clever_jit_" || imports.contains f.name)
    then { f with isExport := true } else f
  let sm ← toFlow { sys with funcs } .c
  -- Check actual foreign call sites after coroutine lowering. Compiler
  -- generated spawn/await declarations have been resolved by this point.
  let roots := sm.funcs.filterMap (·.export_)
  for name in imports do
    unless roots.contains name && !name.startsWith "sysio_" do
      throw s!"cleverlibc: unavailable foreign import {name}"
  return (u, sm)

/-- Serialize initial capability records using the same byte layout as Flow. -/
def initialCapabilities (core : Core.Program) : Except String (List (Array UInt8)) := do
  let some main := core.findFunc? "clever_main" | throw "missing main"
  let args ← mainArgs core
  return main.params.zipIdx.map fun (q, k) =>
    let size := Ty.sizeOf core.recordEnv q.ty
    Flow.Lower.writeValue core.recordEnv (Array.replicate size 0) 0 ((args[k]?).getD .unit)

def linuxExe (core : Core.Program) (m : Flow.Module) (host : Backend.C.HostOpts)
    (platform : Core.Platform) : Except String String := do
  let (u, sm) ← linuxModules core m host platform
  let arm := platform.arch == "aarch64"
  let darwin := platform.os == "darwin"
  let rt ← Backend.C.emitCWith .native sm (systemUnit := true) (linuxBare := true) (darwinBare := darwin)
  let code ← Backend.C.emitCWith .native m false host (linuxBare := true)
  let some main := core.findFunc? "clever_main" | throw "missing main"
  let mut init := ["static uint64_t sysabi_main(void) {"]
  if host.sandbox then
    let caps := Backend.Sandbox.capsOf m
    let fs := if caps.fs then 1 else 0
    let (a, b) := Backend.Sandbox.seatbeltParts caps
    init := init ++ [if darwin then
        s!"  sysio_sandbox((uint8_t *){Backend.Sandbox.cStr a}, {a.utf8ByteSize}, (uint8_t *){Backend.Sandbox.cStr b}, {b.utf8ByteSize}, {fs});"
      else s!"  sysio_sandbox({fs}, {if caps.net then 1 else 0});"]
  let mut names := []
  for (bytes, k) in (← initialCapabilities core).zipIdx do
    let name := s!"clv_arg{k}"
    let size := bytes.size
    init := init ++ [s!"  static _Alignas(16) uint8_t {name}[{max size 1}] = \{" ++
      ", ".intercalate (bytes.toList.map (toString ·.toNat)) ++ "};"]
    names := names ++ [name]
  let call := "clever_main(" ++ ", ".intercalate names ++ ");"
  init := init ++ [if main.ret.isUnit then call ++ " return 0;" else "return " ++ call, "}"]
  let defs := r#"
typedef __UINT8_TYPE__ uint8_t;
typedef __UINT16_TYPE__ uint16_t;
typedef __UINT32_TYPE__ uint32_t;
typedef __UINT64_TYPE__ uint64_t;
typedef __INT8_TYPE__ int8_t;
typedef __INT16_TYPE__ int16_t;
typedef __INT32_TYPE__ int32_t;
typedef __INT64_TYPE__ int64_t;
typedef __UINTPTR_TYPE__ uintptr_t;
typedef __SIZE_TYPE__ size_t;
typedef __PTRDIFF_TYPE__ ptrdiff_t;
#define bool _Bool
#define true 1
#define false 0
#define NULL ((void *)0)
#define UINT8_C(x) x##U
#define UINT16_C(x) x##U
#define UINT32_C(x) x##U
#define UINT64_C(x) x##ULL
#define UINT32_MAX __UINT32_MAX__
#define UINT64_MAX __UINT64_MAX__
#define SIZE_MAX __SIZE_MAX__
"#
  if darwin then
    init := init ++ ["int main(int argc, char **argv, char **env) { return (int)sysio_boot(argc, (uintptr_t)argv, (uintptr_t)env); }"]
  let lines := [defs] ++ Backend.C.runtimePrelude.drop 3 ++
    [SystemIO.linuxInstructions u arm darwin, rt, code] ++ init
  let c := "\n".intercalate lines
  if (c.splitOn "\n").any (fun line => line.trimAsciiStart.startsWith "#include") then throw "cleverlibc: unsupported instruction requiring headers"
  return c

/-- A native executable's C (`clever c F --exe`): the program's C, the standard
capabilities' C host, and `main`, which builds the run's `Io` and the zero model value of
every other capability parameter, calls `clever_main`, and exits 0. -/
def compileExeCore (core : Core.Program) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {})
    (host : Backend.C.HostOpts := {}) (noabort : Bool := false)
    (platform := Core.Platform.host) (cleverlibc := false) : Except String String := do
  -- the checks of `main` come before the build, as they always did
  exeMainCheck core host.sandbox
  let m ← toFlow core .c optimize proven opts
  if noabort then checkNoAbortBuild core m
  if cleverlibc then return ← linuxExe core m host platform
  let c ← Backend.C.emitCWith .native m false host
  let entry ← exeEntryLines core (if host.sandbox || core.netPolicy.isSome then some (Backend.Sandbox.capsOf m) else none)
  pure (ioPreamble platform ++ c ++ "
" ++ fdTasksDefine c ++ "/* runtime/clever_io.c */
" ++ (← ioRuntimeC platform) ++ "
".intercalate entry)

/-- `compileExeCore` of a source file. -/
def compileExe (src : String) (optimize : Bool := true)
    (proven : List (String × Nat × String) := []) (opts : Flow.Optimize.Options := {})
    (host : Backend.C.HostOpts := {}) (noabort : Bool := false)
    (platform : Core.Platform := Core.Platform.host) (cleverlibc := false) : Except String String := do
  compileExeCore (← frontend src host.caps (platform := platform)) optimize proven opts host noabort platform cleverlibc

/-- `clever lean F --calls CALLS`: the Lean model followed by one `#eval` pair per call line
`fn arg...` of `calls` (blank lines skipped): the first prints `>>> fn arg...`, the second
the call's `clever run` output computed by the model. So `lean` prints the calls in the
`.expect` format (after any diagnostics, e.g. `sorry` warnings for unproved laws). -/
def compileLeanWithCalls (src : String) (moduleName : String) (calls : List String) :
    Except String String := do
  let core ← frontendModel src
  let model ← Backend.LeanModel.emitLeanModel core moduleName
  let evals ← calls.filterMapM fun line => do
    let words := (line.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
    match words with
    | [] => pure none
    | fn :: args =>
      let vals ← parseCall core fn args
      let call ← Backend.LeanModel.emitEvalCall core moduleName fn vals
      let header := ">>> " ++ " ".intercalate words
      pure (some s!"#eval IO.println {repr header}\n{call}\n")
  pure (model ++ "\n/-! ## Calls (`clever lean --calls`) -/\n\n" ++ "\n".intercalate evals)

/-- `clever cuda F --exe`: `compileCuda`'s C followed by the I/O runtime and process entry of
`clever c --exe`, as one translation unit for `platform`. Link as `compileCuda` says. -/
def compileCudaExe (src : String) (optimize : Bool := true) (opts : Flow.Optimize.Options := {})
    (platform : Core.Platform := Core.Platform.host) : Except String String := do
  let core ← frontend src (gpu := .cuda) (platform := platform)
  exeMainCheck core
  if core.netPolicy.isSome then throw "clever cuda --exe does not support a sandbox policy"
  let (host, ks) ← buildCuda core optimize [] opts
  let c ← Backend.C.emitC host
  let stubs := if ks.isEmpty then "" else Backend.Cuda.emitStubs ks ++ "\n"
  let entry ← exeEntryLines core
  pure (ioPreamble platform ++ c ++ stubs ++ "\n" ++ fdTasksDefine c ++ "/* runtime/clever_io.c */\n" ++
    (← ioRuntimeC platform) ++ "\n".intercalate entry)

end Clever.Driver
