import Clever.Util.Json
import Std.Data.HashMap
import Clever.Driver
import Clever.Core.Effects
import Clever.Proof.Key
import Clever.Fmt.Format
import Clever.Script.Run

/-!
# Clever.Lsp.Server — `clever lsp` (SPEC-v3 §7.6)

A Language Server Protocol server over stdin/stdout (JSON-RPC 2.0 with `Content-Length`
framing), written with `Lean.Json`. Documents are synchronised in full
(`textDocumentSync = 1`). Supported:

* `initialize`, `initialized`, `shutdown`, `exit`;
* `textDocument/didOpen|didChange|didClose` → `textDocument/publishDiagnostics`: every
  error the lexer, the parser or Elab found (each recovers, SPEC-v3 §7.10), or else the first
  error of the ownership and move checks and effect checking, each with the range of the
  token it points at;
* `textDocument/hover`: on a name, its Core type (locals, constants); on a function (a call
  or its declaration) its signature, contract clauses, inferred effect set and the status
  of each of its laws in the last `clever prove` manifest (`F.proofs.json`); on any other
  expression start, the Core type of the expression;
* `textDocument/definition`: the declaration of a local, constant or function, also in
  another file of the document's package build (SPEC-v3 §8.1);
* `textDocument/documentSymbol`: the top-level declarations;
* `textDocument/formatting`: `clever fmt` (`Fmt.format`) of the whole document, one edit;
* `textDocument/semanticTokens/full`: each identifier classified from the position index
  (parameters, `val` / `var` / loop variables with `readonly` / `mutable`, constants,
  functions) and the declarations (types, enums, traits, modules, laws, fields, variants);
* `textDocument/completion`: keywords, built-in types, the top-level names and the locals
  bound earlier in the enclosing declaration; after `x.` the fields and methods of `x`'s
  type, after `X.` the members of instance `X` or the variants of enum `X`;
* `textDocument/signatureHelp`: the function or record constructor whose `(` encloses the
  cursor, with the active parameter;
* `textDocument/references`, `textDocument/prepareRename`, `textDocument/rename`: the uses
  of a local, parameter, constant or function the index resolves, and of a type, enum,
  trait, module, instance or law declared in this file by spelling; within this file.

Hover, definition, semantic tokens, references and rename come from the position index Elab
records when asked (`Core.Index`, `Driver.frontendWith`); when the program does not
elaborate, the diagnostic, the symbols and the declarations' tokens are available, and
completion and signature help use the last version of the document that elaborated
(`Analysis.good`).

Positions: LSP lines are 0-based and characters are UTF-16 code units; Clever positions are
1-based lines and code-point columns. The conversion uses the line's text.

Owner: `script`.
-/

namespace Clever.Lsp

open Clever.Util

/-! ## Framing -/

/-- Read exactly `n` bytes (fewer at end of input), at most 1 MiB at a time: `n` is what a header
says, and nothing is allocated for bytes that have not come. -/
partial def readExact (h : IO.FS.Stream) (n : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  if acc.size ≥ n then return acc
  let chunk ← h.read (USize.ofNat (min (n - acc.size) 1048576))
  if chunk.isEmpty then return acc
  readExact h n (acc ++ chunk)

def trimCrLf (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (fun c => c == '\n' || c == '\r')).reverse

/-- What reading one message gives. -/
inductive Incoming where
  | message (j : Json)
  /-- Something that is not a message; the input after it can still be read. -/
  | malformed (why : String)
  /-- End of input. -/
  | eof

/-- A header line as its name, in lower case (names are compared without case, as HTTP's), and
its value; `none` when it is not one. -/
def headerField? (l : String) : Option (String × String) :=
  match l.splitOn ":" with
  | n :: v :: vs => some (n.trimAscii.toString.toLower, (":".intercalate (v :: vs)).trimAscii.toString)
  | _ => none

/-- The next message. A header without a usable `Content-Length`, a body that is not UTF-8 or
not JSON, and a header line that is not UTF-8 are `malformed`: only the end of the input ends
the session. -/
partial def readMessage (h : IO.FS.Stream) : IO Incoming := do
  let mut len : Option Nat := none
  let mut lines := 0
  let mut bad : Option String := none
  repeat
    let line? ← try some <$> h.getLine catch _ => pure none
    let some line := line? | bad := some "a header line is not UTF-8"; lines := lines + 1; continue
    if line.isEmpty then return .eof
    let l := trimCrLf line
    if l.isEmpty then
      -- (blank lines before a header are skipped)
      if lines == 0 then continue else break
    lines := lines + 1
    if let some ("content-length", v) := headerField? l then
      match v.toNat? with
      | some n => len := some n
      | none => bad := some s!"Content-Length is not a number: {v.take 40}"
  let some n := len | return .malformed (bad.getD "a header without Content-Length")
  let bytes ← readExact h n
  if bytes.size < n then return .eof
  match String.fromUTF8? bytes with
  | none => return .malformed "the body is not UTF-8"
  | some s =>
    match Json.parse s with
    | .ok j => return .message j
    | .error e => return .malformed s!"the body is not JSON: {e}"

def writeMessage (h : IO.FS.Stream) (j : Json) : IO Unit := do
  let b := j.compress.toUTF8
  h.putStr s!"Content-Length: {b.size}\r\n\r\n"
  h.write b
  h.flush

/-! ## Positions -/

def linesOf (text : String) : Array String := (text.splitOn "\n").toArray

/-- UTF-16 offset of 1-based code-point column `col` on `line`. -/
def utf16Of (line : String) (col : Nat) : Nat :=
  (line.toList.take (col - 1)).foldl (fun n c => n + (if c.toNat > 0xFFFF then 2 else 1)) 0

/-- 1-based code-point column of UTF-16 offset `ch` on `line`. -/
def colOf (line : String) (ch : Nat) : Nat := Id.run do
  let mut u := 0
  let mut col := 1
  for c in line.toList do
    if u ≥ ch then break
    u := u + (if c.toNat > 0xFFFF then 2 else 1)
    col := col + 1
  return col

def lspPos (ls : Array String) (p : Pos) : Json :=
  let line := ls[p.line - 1]?.getD ""
  Json.mkObj [("line", toJson (p.line - 1)), ("character", toJson (utf16Of line p.col))]

def lspRange (ls : Array String) (a b : Pos) : Json :=
  Json.mkObj [("start", lspPos ls a), ("end", lspPos ls b)]

/-- The token of `toks` that covers `p` (an identifier is preferred at its end). -/
def tokenAt (toks : Array Syntax.Token) (p : Pos) : Option Syntax.Token :=
  let inside (t : Syntax.Token) : Bool :=
    !Pos.lt p t.pos && (Pos.lt p t.stop || (p == t.stop && t.tok matches .ident _))
  toks.toList.reverse.find? fun t =>
    inside t && !(t.tok matches .newline) && !(t.tok matches .eof)

/-! ## Tokens and names -/

def identOf? (t : Syntax.Token) : Option String :=
  match t.tok with
  | .ident n => some n
  | _ => none

/-- Index of the first token at or after `p` (tokens are in source order). -/
def firstAtOrAfter (toks : Array Syntax.Token) (p : Pos) : Nat := Id.run do
  let mut lo := 0
  let mut hi := toks.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if Pos.lt toks[mid]!.pos p then lo := mid + 1 else hi := mid
  return lo

/-- The token naming `name` in the declaration or binding at `p` (the position of `fun`,
`val`, `for`, a parameter, ...): the first identifier `name` on the line of `p`, from `p`
on. -/
def nameTokAfter (toks : Array Syntax.Token) (p : Pos) (name : String) : Option Nat := Id.run do
  let start := firstAtOrAfter toks p
  for i in [start:min toks.size (start + 64)] do
    if toks[i]!.pos.line != p.line then return none
    if identOf? toks[i]! == some name then return some i
  return none

/-- Token indices by start position. -/
def tokIndex (toks : Array Syntax.Token) : Std.HashMap Pos Nat := Id.run do
  let mut m : Std.HashMap Pos Nat := {}
  for i in [0:toks.size] do m := m.insert toks[i]!.pos i
  return m

/-- `X.get` → `get`, `Point$sum` → `sum`. -/
def shortName (n : String) : String :=
  -- a global name (`mlib::/net::fetch`): its last part
  let n := ((n.splitOn "::").getLast?).getD n
  let a := ((n.splitOn "$").getLast?).getD n
  ((a.splitOn ".").getLast?).getD a

/-! ## Documents and analysis -/

/-- A version of a document that elaborated: completion and signature help use it while the
text does not (typing `f(` or `x.` usually breaks it). -/
structure Good where
  text : String
  core : Core.Program
  index : Array Core.Index.Entry
  ast : Syntax.Program
  mainLines : Nat

/-- The result of analysing one document. -/
structure Analysis where
  /-- The main text (as the editor has it). -/
  text : String
  /-- The text the compiler saw: imports expanded and appended after the main text. -/
  full : String
  /-- Imported regions of `full`: first line (1-based) and file path. -/
  regions : List (Nat × String) := []
  mainLines : Nat
  core : Option Core.Program := none
  index : Array Core.Index.Entry := #[]
  error : Option String := none
  toks : Array Syntax.Token := #[]
  ast : Option Syntax.Program := none
  path : String
  /-- The last version of this document that elaborated (this one, when it does). -/
  good : Option Good := none

private def hexDigit? (c : Char) : Option UInt8 :=
  if '0' ≤ c && c ≤ '9' then some (UInt8.ofNat (c.toNat - '0'.toNat))
  else if 'a' ≤ c && c ≤ 'f' then some (UInt8.ofNat (10 + c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (UInt8.ofNat (10 + c.toNat - 'A'.toNat))
  else none

/-- RFC 3986 percent-decoding into UTF-8. -/
private def percentDecode (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut bytes : ByteArray := .empty
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '%' && i + 2 < cs.size then
      match hexDigit? cs[i + 1]!, hexDigit? cs[i + 2]! with
      | some hi, some lo =>
        bytes := bytes.push ((hi <<< 4) ||| lo)
        i := i + 3
        continue
      | _, _ => pure ()
    bytes := bytes ++ (String.singleton cs[i]!).toUTF8
    i := i + 1
  return (String.fromUTF8? bytes).getD s

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('A'.toNat + (n - 10))

/-- RFC 3986 percent-encoding of a POSIX file path so round-trips with `percentDecode` preserve
special characters such as `#`, `?`, `%`, spaces, and UTF-8 bytes. -/
private def percentEncodePath (p : String) : String := Id.run do
  let bytes := p.toUTF8
  let mut out : Array Char := #[]
  for i in [:bytes.size] do
    let b := bytes.get! i
    let c := b.toNat
    let unreserved :=
      (c ≥ 'A'.toNat && c ≤ 'Z'.toNat) || (c ≥ 'a'.toNat && c ≤ 'z'.toNat) ||
      (c ≥ '0'.toNat && c ≤ '9'.toNat) || c == '-'.toNat || c == '.'.toNat ||
      c == '_'.toNat || c == '~'.toNat || c == '/'.toNat
    if unreserved then
      out := out.push (Char.ofNat c)
    else
      out := out.push '%'
      out := out.push (hexChar (c / 16))
      out := out.push (hexChar (c % 16))
  return String.ofList out.toList

def pathOfUri (uri : String) : String :=
  let s :=
    if uri.startsWith "file://localhost/" then String.ofList (uri.toList.drop 16)
    else if uri.startsWith "file://" then String.ofList (uri.toList.drop 7)
    else uri
  percentDecode s

def uriOfPath (p : String) : String := "file://" ++ percentEncodePath p

/-- The text the compiler sees for a document: the editor's text, or, for a file of a
package build (SPEC-v3 §8.1), the combined source of its build with the editor's live buffer
in place of the file's bytes on disk (`Pkg.loadSourceText`), and the line ranges of the
build's other files. If package loading fails (e.g. a missing dependency in the store or a
bad `clever.toml`), returns that error instead of falling back to uncombined parsing. -/
def expand (path text : String) : IO (Except String (String × List (Nat × String))) := do
  try
    let full ← Driver.loadSourceText path text
    if !Pkg.isCombined full then return .ok (full, [])
    let (segs, _) := Pkg.segments full
    return .ok (full, segs.filterMap fun s => if s.isEntry then none else some (s.start, s.path))
  catch e =>
    return .error (toString e)

def analyze (path text : String) (prev : Option Good := none) : IO Analysis := do
  -- a script (SPEC-v3 §7.1): elaborated as `clever script` does, top-level statements in
  -- an implicit `main`
  if path.endsWith ".clvs" then
    let mainLines := (text.splitOn "\n").length
    let toks := (Syntax.Lexer.tokenize text).toOption.getD #[]
    let ast : Option Syntax.Program := (Syntax.Parser.parseScript text).toOption.map (·.1)
    match Script.elaborate text with
    | .ok el =>
      let a : Syntax.Program := { decls := el.decls }
      let good := some { text, core := el.core, index := el.index, ast := a, mainLines : Good }
      return { text, full := text, mainLines, core := some el.core, index := el.index, toks,
               ast := some a, path, good }
    | .error e =>
      return { text, full := text, mainLines, error := some e, toks, ast, path, good := prev }
  let mainLines := (text.splitOn "\n").length
  let toks := (Syntax.Lexer.tokenize (Fmt.hideImports text)).toOption.getD #[]
  match ← expand path text with
  | .error e =>
    return { text, full := text, mainLines, error := some e, toks, ast := none, path, good := prev }
  | .ok (full, regions) =>
    let ast := (Driver.parse full).toOption
    match Driver.frontendWith full true with
    | .ok (core, ix) =>
      let good := match ast with
        | some a => some { text, core, index := ix, ast := a, mainLines : Good }
        | none => prev
      return { text, full, regions, mainLines, core := some core, index := ix, toks, ast, path, good }
    | .error e =>
      return { text, full, regions, mainLines, error := some e, toks, ast, path, good := prev }

/-- Split `"L:C: msg"` into a position and the message. -/
def splitError (e : String) : Option Pos × String :=
  match e.splitOn ":" with
  | l :: c :: rest =>
    match l.toNat?, c.toNat? with
    | some l, some c => (some ⟨l, c⟩, (":".intercalate rest).trimAscii.toString)
    | _, _ => (none, e)
  | _ => (none, e)

/-- One diagnostic from a compiler message `"L:C: msg"`, on the range of the token at `L:C`. -/
def diagnostic (a : Analysis) (ls : Array String) (e : String) (severity : Nat) : Json :=
  let (p?, msg) := splitError e
  let (rng, msg) := match p? with
    | some p =>
      if p.line ≤ a.mainLines then
        let stop := match a.toks.find? (fun (t : Syntax.Token) => t.pos == p) with
          | some t => if t.stop.line == p.line && Pos.lt p t.stop then t.stop else ⟨p.line, p.col + 1⟩
          | none => ⟨p.line, p.col + 1⟩
        (lspRange ls p stop, msg)
      else
        (lspRange ls ⟨1, 1⟩ ⟨1, 1⟩, s!"in an imported file, line {p.line}: {msg}")
    | none => (lspRange ls ⟨1, 1⟩ ⟨1, 1⟩, msg)
  Json.mkObj [("range", rng), ("severity", toJson severity), ("source", "clever"),
              ("message", toJson msg)]

/-- The compiler's errors (every error the lexer, the parser or Elab found, SPEC-v3 §7.10;
the later passes stop at their first), sorted by position, or the front end's warnings
(SPEC-v1 §12.1, `Core.Program.warnings`) of this file. -/
def diagnostics (a : Analysis) : Json :=
  let ls := linesOf a.text
  match a.error with
  | some e =>
    let ms := Diag.forDisplay e
    let ms := if ms.isEmpty then [e] else ms
    Json.arr (ms.toArray.map (diagnostic a ls · 1))
  | none =>
    let ws := ((a.core.map (·.warnings)).getD []).eraseDups.filter fun w =>
      match (splitError w).1 with
      | some p => p.line ≤ a.mainLines
      | none => false
    Json.arr (ws.toArray.map fun w =>
      let (p?, msg) := splitError w
      let msg := if msg.startsWith "warning: " then String.ofList (msg.toList.drop 9) else msg
      diagnostic a ls s!"{(p?.getD ⟨1, 1⟩)}: {msg}" 2)

/-! ## Hover -/

/-- The source lines of the contract clauses of the function declared at `p`. -/
def contractLines (text : String) (p : Pos) : List String := Id.run do
  let ls := linesOf text
  let mut out := #[]
  let mut i := p.line  -- the line after the header (0-based index = p.line)
  while i < ls.size do
    let t := ls[i]!.trimAscii.toString
    if t.startsWith "requires" || t.startsWith "ensures" || t.startsWith "decreases" then
      out := out.push t
      i := i + 1
    else if t.startsWith "proof by" || (out.size > 0 && !t.isEmpty && ls[i]!.startsWith "    ") then
      i := i + 1
    else break
  return out.toList

def renderParams (ps : List Core.Param) : String :=
  ", ".intercalate (ps.map fun q =>
    let m := match q.mode with
      | .own => "" | .ref => "&" | .refMut => "&mut "
    s!"{q.name}: {m}{q.ty}")

/-- Laws of the manifest `F.proofs.json` next to the file, if there is one. -/
def manifestEntries (path : String) : IO (Option (List Proof.Entry)) := do
  let m := Driver.stripSourceExt path ++ ".proofs.json"
  try
    let text ← IO.FS.readFile m
    return some (Proof.parseManifest text).2
  catch _ => return none

def funHover (a : Analysis) (core : Core.Program) (name : String) : IO (Option String) := do
  let some f := core.funcs.find? (·.name == name) | return none
  let kw := if f.isPartial then "partial fun" else if f.isExtern then "extern fun"
    else if f.isExport then "export fun" else "fun"
  let sig := s!"{kw} {name}({renderParams f.params}): {f.ret}"
  let contracts := if f.pos.line ≤ a.mainLines then contractLines a.text f.pos else []
  let effLine := ((Core.Effects.render { core with funcs := [f] }).splitOn "\n").headD ""
  let effs := match effLine.splitOn ": " with
    | [_, e] => e
    | _ => effLine
  let mentions (l : Core.Law) : Bool :=
    let line := (linesOf a.full)[l.pos.line - 1]?.getD ""
    (line.splitOn (name ++ "(")).length > 1
  let laws := core.laws.filter mentions
  let entries ← manifestEntries a.path
  let status (law : String) : String :=
    match entries with
    | none => "no manifest (run `clever prove`)"
    | some es => match es.find? (·.name == law) with
      | some e => e.status
      | none => "not in the manifest"
  let ensLaws := match entries with
    | some es => (es.filter (fun (e : Proof.Entry) => e.function == some name)).map
        fun (e : Proof.Entry) => (e.name, e.status)
    | none => []
  let lawLines := laws.map (fun l => s!"- law `{l.name}`: {status l.name}") ++
    ensLaws.map (fun (n, s) => s!"- `{n}`: {s}")
  let body := ["```clever", sig] ++ contracts ++ ["```", s!"effects: `{effs}`"] ++
    (if lawLines.isEmpty then [] else ["laws:"] ++ lawLines)
  return some ("\n".intercalate body)

/-- The declaration that `t` names, when `t` is the name in a declaration header. -/
def declNameAt (toks : Array Syntax.Token) (t : Syntax.Token) : Option String :=
  match toks.toList.findIdx? (· == t) with
  | some k =>
    if k == 0 then none else
    match toks[k - 1]!.tok, t.tok with
    | .kw .fun, .ident n | .kw .const, .ident n | .kw .data, .ident n | .kw .enum, .ident n
    | .kw .law, .ident n => some n
    | _, _ => none
  | none => none

def hover (a : Analysis) (p : Pos) : IO Json := do
  let some t := tokenAt a.toks p | return Json.null
  let ls := linesOf a.text
  let some core := a.core | return Json.null
  let es := (Core.Index.at? a.index t.pos).filter (·.what != "decl")
  let name? := es.find? (·.what != "")
  let ty? := (es.find? (·.ty.isSome)).bind (·.ty)
  -- the name of a parameter or local binding: its type
  let bound? := if name?.isSome then none else
    match t.tok with
    | .ident n => a.index.find? fun e => e.what == "decl" && e.name == n && e.pos.line ≤ a.mainLines &&
        (nameTokAfter a.toks e.pos n).any (fun k => a.toks[k]!.pos == t.pos)
    | _ => none
  let text? : Option String ← match name? with
    | some e =>
      if e.what == "fun" then funHover a core e.name
      else pure (some s!"```clever\n{if e.what == "const" then "const" else "val"} {e.name}: {ty?.getD "?"}\n```")
    | none =>
      match bound?, declNameAt a.toks t with
      | some e, _ =>
        let decl := if e.kind == "var" then s!"var {e.name}: " else if e.kind == "param.mut" then s!"{e.name}: &mut "
          else if e.kind == "param" then s!"{e.name}: " else s!"val {e.name}: "
        pure (some s!"```clever\n{decl}{e.ty.getD "?"}\n```")
      | none, some n =>
        if (core.funcs.find? (·.name == n)).isSome then funHover a core n
        else match core.consts.find? (·.name == n) with
          | some c => pure (some s!"```clever\nconst {n}: {c.ty}\n```")
          | none => pure none
      | none, none => pure (ty?.map fun ty => s!"```clever\n{ty}\n```")
  match text? with
  | none => return Json.null
  | some s =>
    return Json.mkObj [("contents", Json.mkObj [("kind", "markdown"), ("value", toJson s)]),
                       ("range", lspRange ls t.pos t.stop)]

/-! ## Definition and symbols -/

/-- A position of the compiler's text as (file, position in that file). -/
def locate (a : Analysis) (p : Pos) : String × Pos :=
  if p.line ≤ a.mainLines then (a.path, p) else
  match (a.regions.filter (·.1 ≤ p.line)).getLast? with
  | some (start, file) => (file, ⟨p.line - start + 1, p.col⟩)
  | none => (a.path, p)

def definition (a : Analysis) (p : Pos) : IO Json := do
  let some t := tokenAt a.toks p | return Json.null
  let es := (Core.Index.at? a.index t.pos).filter (·.what != "decl")
  let some d := (es.find? (·.defPos.isSome)).bind (·.defPos) | return Json.null
  let (file, q) := locate a d
  let fileText ← if file == a.path then pure a.text
    else try IO.FS.readFile file catch _ => pure ""
  let ls := linesOf fileText
  -- package builds name their other files relative to the working directory
  let cwd ← IO.currentDir
  let abs := if (System.FilePath.mk file).isAbsolute then file else (cwd / file).toString
  return Json.mkObj [("uri", toJson (uriOfPath abs)), ("range", lspRange ls q q)]

def symbolKind : Syntax.Decl → Nat
  | .func _ => 12 | .const _ => 14 | .data _ => 23 | .enum _ => 10 | .law _ => 11
  | .module .. => 2 | .trait _ => 11 | .impl _ => 5 | _ => 13

def documentSymbols (a : Analysis) : Json := Id.run do
  let ls := linesOf a.text
  let some ast := a.ast | return Json.arr #[]
  let decls := ast.decls.filter fun d => !d.pos.isNone && d.pos.line ≤ a.mainLines
  let mut out := #[]
  for d in decls do
    let nameTok := a.toks.find? fun t =>
      t.tok == .ident d.name && !Pos.lt t.pos d.pos
    let sel := match nameTok with
      | some t => lspRange ls t.pos t.stop
      | none => lspRange ls d.pos d.pos
    let endLine := (ls[d.pos.line - 1]?.getD "").length + 1
    out := out.push (Json.mkObj [
      ("name", toJson d.name), ("kind", toJson (symbolKind d)),
      ("range", lspRange ls d.pos ⟨d.pos.line, endLine⟩), ("selectionRange", sel)])
  return Json.arr out

/-! ## Declarations of the program -/

/-- Every declaration, module members included. -/
def allDecls (ast : Syntax.Program) : List Syntax.Decl :=
  ast.decls.flatMap fun d => match d with
    | .module _ _ _ ds => d :: ds
    | _ => [d]

/-- The built-in type names (they lex as identifiers). -/
def builtinTypes : List String :=
  ["U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128", "Bool", "Unit", "F32",
   "F64", "FastF32", "Array", "Vec", "Slice", "Buf", "Bytes", "String", "Map", "Set", "Option",
   "Result", "Secret", "Io"]

/-- Semantic token types and modifiers (`semanticTokensProvider.legend`). -/
def tokenTypes : List String :=
  ["namespace", "type", "struct", "enum", "interface", "typeParameter", "parameter", "variable",
   "property", "enumMember", "function", "method", "law"]
def tokenModifiers : List String := ["declaration", "readonly", "mutable", "defaultLibrary"]

namespace Sem
def namespace_ : Nat := 0
def type_ : Nat := 1
def struct_ : Nat := 2
def enum_ : Nat := 3
def interface_ : Nat := 4
def typeParameter : Nat := 5
def parameter : Nat := 6
def var_ : Nat := 7
def property : Nat := 8
def enumMember : Nat := 9
def function : Nat := 10
def method : Nat := 11
def law : Nat := 12
def declaration : Nat := 1
def readonly : Nat := 2
def mutable : Nat := 4
def defaultLibrary : Nat := 8

/-- The token type and modifiers of a local of kind `k` (`Index.Entry.kind`). -/
def ofKind (k : String) : Nat × Nat :=
  if k == "param" then (parameter, 0)
  else if k == "param.mut" then (parameter, mutable)
  else if k == "var" then (var_, mutable)
  else (var_, readonly)
end Sem

/-- Type-like names by spelling: built-in types, and the types, enums, traits, aliases,
modules and instances the program declares, each with its token type. -/
def typeNames (ast : Option Syntax.Program) : Std.HashMap String (Nat × Nat) := Id.run do
  let mut m : Std.HashMap String (Nat × Nat) := {}
  for n in builtinTypes do m := m.insert n (Sem.type_, Sem.defaultLibrary)
  for d in (ast.map allDecls).getD [] do
    match d with
    | .data dd => m := m.insert dd.name (Sem.struct_, 0)
    | .enum ed => m := m.insert ed.name (Sem.enum_, 0)
    | .trait td => m := m.insert td.name (Sem.interface_, 0)
    | .typeAlias _ n _ => m := m.insert n (Sem.type_, 0)
    | .module _ n .. => m := m.insert n (Sem.namespace_, 0)
    | .inst i => m := m.insert i.name (Sem.namespace_, 0)
    | _ => pure ()
  return m

/-- The token of a name use the index recorded: the entry's own token when it spells the
name; for a call recorded at its receiver (`p.sum()`, `X.get(..)`) the `.name` after it on
the same line. -/
def useTok (toks : Array Syntax.Token) (ix : Std.HashMap Pos Nat) (e : Core.Index.Entry) :
    Option Nat := do
  let i ← ix.get? e.pos
  let short := shortName e.name
  let here := identOf? toks[i]!
  if here == some e.name || (here == some short && !(e.what == "fun" && e.name.contains '.')) then
    return i
  if e.what != "fun" then none
  let mut j := i + 1
  while j + 1 < toks.size && toks[j]!.pos.line == e.pos.line do
    if toks[j]!.tok == .dot && identOf? toks[j + 1]! == some short then return j + 1
    j := j + 1
  none

/-- One resolved identifier: its token, the declaration it names (position and short name)
and its semantic class. -/
structure Resolved where
  tok : Nat
  key : Pos × String
  cls : Nat × Nat

/-- The identifiers of the main file the position index resolves: name uses (locals,
constants, functions) and bindings (`decl` entries), deduplicated by token. -/
def resolved (a : Analysis) (ix : Std.HashMap Pos Nat) : Array Resolved := Id.run do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut out : Array Resolved := #[]
  -- bindings first: a binding's token is its declaration
  for e in a.index do
    if e.what != "decl" || e.pos.line > a.mainLines || !ix.contains e.pos then continue
    let some i := nameTokAfter a.toks e.pos e.name | continue
    if seen.contains i then continue
    seen := seen.insert i ()
    let (t, m) := Sem.ofKind e.kind
    out := out.push { tok := i, key := (e.pos, e.name), cls := (t, m ||| Sem.declaration) }
  for e in a.index do
    if e.pos.line > a.mainLines then continue
    let some d := e.defPos | continue
    let cls : Option (Nat × Nat) :=
      if e.what == "local" then some (Sem.ofKind e.kind)
      else if e.what == "const" then some (Sem.var_, Sem.readonly)
      else if e.what == "fun" then
        some (if e.name.contains '$' then Sem.method else Sem.function, 0)
      else none
    let some c := cls | continue
    let some i := useTok a.toks ix e | continue
    if seen.contains i then continue
    seen := seen.insert i ()
    out := out.push { tok := i, key := (d, shortName e.name), cls := c }
  return out

/-- The declarations of the main file that have a name token: (token, key, class). The key
of a function or constant is the one the index gives its uses (its declaration's position
and short name). -/
def declTokens (a : Analysis) (ast : Syntax.Program) : Array Resolved := Id.run do
  let mut out : Array Resolved := #[]
  let toks := a.toks
  let add (out : Array Resolved) (p : Pos) (n : String) (cls : Nat × Nat) : Array Resolved :=
    if p.line == 0 || p.line > a.mainLines then out else
    match nameTokAfter toks p n with
    | some i => out.push { tok := i, key := (p, n), cls := (cls.1, cls.2 ||| Sem.declaration) }
    | none => out
  let funDecl (out : Array Resolved) (f : Syntax.FunDecl) : Array Resolved :=
    let short := shortName f.name
    let out := add out f.pos short (if f.name.contains '$' then Sem.method else Sem.function, 0)
    let out := f.params.foldl (fun o q => add o q.pos q.name
      (Sem.parameter, if q.mode == .refMut then Sem.mutable else 0)) out
    f.tparams.foldl (fun o (p, n) => add o p n (Sem.typeParameter, 0)) out
  let fields (out : Array Resolved) (fs : List Syntax.FieldDecl) : Array Resolved :=
    fs.foldl (fun o fd => add o fd.pos fd.name (Sem.property, if fd.mutable then Sem.mutable else Sem.readonly)) out
  for d in allDecls ast do
    match d with
    | .func f => out := funDecl out f
    | .law l =>
      out := add out l.pos l.name (Sem.law, 0)
      out := l.params.foldl (fun o q => add o q.pos q.name (Sem.parameter, 0)) out
    | .const c => out := add out c.pos c.name (Sem.var_, Sem.readonly)
    | .data dd =>
      out := add out dd.pos dd.name (Sem.struct_, 0)
      out := fields out dd.fields
      out := dd.tparams.foldl (fun o (p, n) => add o p n (Sem.typeParameter, 0)) out
      out := (dd.capMembers ++ dd.actorMembers).foldl funDecl out
    | .enum ed =>
      out := add out ed.pos ed.name (Sem.enum_, 0)
      for v in ed.variants do
        out := add out v.pos v.name (Sem.enumMember, 0)
        out := fields out v.fields
      out := ed.tparams.foldl (fun o (p, n) => add o p n (Sem.typeParameter, 0)) out
    | .trait td =>
      out := add out td.pos td.name (Sem.interface_, 0)
      out := td.methods.foldl funDecl out
      for l in td.laws do out := add out l.pos l.name (Sem.law, 0)
    | .impl im => out := im.methods.foldl funDecl out
    | .module p n ps _ =>
      out := add out p n (Sem.namespace_, 0)
      out := ps.foldl (fun o q => add o q.pos q.name (Sem.var_, Sem.readonly)) out
    | .inst i => out := add out i.pos i.name (Sem.namespace_, 0)
    | .typeAlias p n _ => out := add out p n (Sem.type_, 0)
    | _ => pure ()
  return out

/-! ## Semantic tokens -/

/-- The semantic class of each identifier token of the main file: the index's resolution,
then the declarations, then by spelling (type names; `E.V` variants; `.f` properties and
`.m(` methods). -/
def classify (a : Analysis) : Array (Nat × Nat × Nat) := Id.run do
  let ix := tokIndex a.toks
  let ast := a.ast.orElse fun _ => a.good.map (·.ast)
  let mut cls : Std.HashMap Nat (Nat × Nat) := {}
  for r in (match ast with | some p => declTokens a p | none => #[]) do
    cls := cls.insertIfNew r.tok r.cls
  for r in resolved a ix do cls := cls.insertIfNew r.tok r.cls
  let types := typeNames ast
  let variants : Std.HashMap String (List String) := Id.run do
    let mut m : Std.HashMap String (List String) := {}
    for d in (ast.map allDecls).getD [] do
      if let .enum ed := d then m := m.insert ed.name (ed.variants.map (·.name))
    return m
  let toks := a.toks
  for i in [0:toks.size] do
    if cls.contains i then continue
    let some n := identOf? toks[i]! | continue
    let prevDot := i > 0 && (toks[i - 1]!.tok == .dot || toks[i - 1]!.tok == .questionDot)
    if !prevDot then
      if let some c := types.get? n then cls := cls.insert i c
      continue
    -- `E.V`
    let owner := if i ≥ 2 then identOf? toks[i - 2]! else none
    if let some o := owner then
      if ((variants.get? o).getD []).contains n then
        cls := cls.insert i (Sem.enumMember, 0)
        continue
    let call := i + 1 < toks.size && (toks[i + 1]!.tok == .lparen || toks[i + 1]!.tok == .lbrace)
    cls := cls.insert i (if call then Sem.method else Sem.property, 0)
  let out := cls.toArray.map fun (i, (t, m)) => (i, t, m)
  return out.qsort (fun x y => x.1 < y.1)

/-- `textDocument/semanticTokens/full`: the relative encoding of LSP 3.16. -/
def semanticTokens (a : Analysis) : Json := Id.run do
  let ls := linesOf a.text
  let mut data : Array Json := #[]
  let mut prevLine := 0
  let mut prevChar := 0
  for (i, t, m) in classify a do
    let tk := a.toks[i]!
    if tk.pos.line == 0 || tk.pos.line > a.mainLines || tk.stop.line != tk.pos.line then continue
    let lineText := ls[tk.pos.line - 1]?.getD ""
    let line := tk.pos.line - 1
    let ch := utf16Of lineText tk.pos.col
    let len := utf16Of lineText tk.stop.col - ch
    let dl := line - prevLine
    let dc := if dl == 0 then ch - prevChar else ch
    data := data ++ #[toJson dl, toJson dc, toJson len, toJson t, toJson m]
    prevLine := line
    prevChar := ch
  return Json.mkObj [("data", Json.arr data)]

/-! ## Formatting -/

/-- `textDocument/formatting`: the document through `clever fmt`, as one edit (none when it
is already in the canonical layout). -/
def formatting (a : Analysis) : Except String Json := do
  let out ← Fmt.format a.text
  if out == a.text then return Json.arr #[]
  let ls := linesOf a.text
  let last := ls.size - 1
  let endPos := Json.mkObj [("line", toJson last),
    ("character", toJson (utf16Of (ls[last]?.getD "") ((ls[last]?.getD "").length + 1)))]
  let start := Json.mkObj [("line", toJson (0 : Nat)), ("character", toJson (0 : Nat))]
  return Json.arr #[Json.mkObj [("range", Json.mkObj [("start", start), ("end", endPos)]),
                                ("newText", toJson out)]]

/-! ## Completion and signature help -/

/-- Contextual keywords (identifiers the parser reads as keywords in one position). -/
def contextualKeywords : List String :=
  ["partial", "inline", "pure", "kernel", "comptime", "macro", "operator", "suspend", "module",
   "instance", "trait", "impl", "type", "actor", "value", "cap", "class", "models", "requires",
   "ensures", "decreases", "par", "reduce", "lanes", "scope", "spawn", "proof", "by", "this",
   "it", "result", "package", "import", "private", "internal", "transparent"]

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The text before the cursor on its line (code points). -/
def linePrefix (a : Analysis) (p : Pos) : List Char :=
  ((linesOf a.text)[p.line - 1]?.getD "").toList.take (p.col - 1)

/-- The name of the declaration around line `line` of the current text (`fun f`, `fun T.f`
→ `T$f`, `law l`), with the line it starts on: the closest header at or above `line`. -/
def enclosingDecl (text : String) (line : Nat) : Option (String × Nat) := Id.run do
  let ls := linesOf text
  let mut k := min line ls.size
  while k > 0 do
    let ws := ((ls[k - 1]!.splitOn " ").filter (· != "")).map (fun w => w.trimAscii.toString)
    let ws := if ws.head? |>.any (·.startsWith "//") then [] else ws
    match ws.findIdx? (fun w => w == "fun" || w == "law") with
    | some j =>
      if let some w := ws[j + 1]? then
        let name := String.ofList (w.toList.takeWhile (fun c => isIdentChar c || c == '.'))
        if !name.isEmpty then
          return some (name.replace "." "$", k)
    | none => pure ()
    k := k - 1
  return none

/-- The line range `[start, stop)` of the declaration named `name` in the good version. -/
def declRange (g : Good) (name : String) : Option (Nat × Nat) := Id.run do
  let ds := allDecls g.ast
  let starts := (ds.map (·.pos.line)).filter (· > 0)
  let matches_ (d : Syntax.Decl) : Bool := match d with
    | .func f => f.name == name || shortName f.name == name
    | .law l => l.name == name
    | _ => false
  let some d := ds.find? matches_ | return none
  let start := d.pos.line
  let stop := (starts.filter (· > start)).foldl min (g.mainLines + 1)
  return some (start, stop)

/-- The locals bound in the declaration around `p` before `p`, in the good version: name,
kind and type. -/
def localsAt (a : Analysis) (g : Good) (p : Pos) : List (String × String × String) := Id.run do
  let some (name, here) := enclosingDecl a.text p.line | return []
  let some (start, stop) := declRange g name | return []
  let cursor := start + (p.line - here)
  let mut out : List (String × String × String) := []
  for e in g.index do
    if e.what == "decl" && start ≤ e.pos.line && e.pos.line < stop && e.pos.line ≤ cursor &&
        !(out.any (·.1 == e.name)) then
      out := out ++ [(e.name, e.kind, e.ty.getD "")]
  return out

/-- `&mut Map<U16, U64>` → (`Map`, `Map<U16, U64>`). -/
def typeHead (ty : String) : String × String :=
  let t := if ty.startsWith "&mut " then String.ofList (ty.toList.drop 5)
    else if ty.startsWith "&" then String.ofList (ty.toList.drop 1) else ty
  (String.ofList (t.toList.takeWhile fun c => isIdentChar c || c == '$'), t)

/-- The type of the name `r` at `p` in the good version: a local of the enclosing
declaration, a constant, or for `this` the receiver type of `fun T.f(this ..)`. -/
def typeOfName (a : Analysis) (g : Good) (p : Pos) (r : String) : Option String :=
  if r == "this" then
    (enclosingDecl a.text p.line).bind fun (n, _) =>
      match n.splitOn "$" with
      | [t, _] => some t
      | _ => none
  else
    match (localsAt a g p).reverse.find? (·.1 == r) with
    | some (_, _, ty) => some ty
    | none => (g.core.consts.find? (·.name == r)).map (toString ·.ty)

/-- Prefix of the generated functions of a built-in generic type (`Map<U16, U64>` →
`clvMap_U16_U64_`, Core.MapGen). -/
def generatedPrefix (full : String) : String :=
  "clv" ++ ((((full.replace "<" "_").replace ">" "").replace ", " "_").replace " " "") ++ "_"

def completionItem (label : String) (kind : Nat) (detail : String := "") : Json :=
  Json.mkObj ([("label", toJson label), ("kind", toJson kind)] ++
    (if detail.isEmpty then [] else [("detail", toJson detail)]))

def funSignature (f : Core.Func) (dropThis : Bool) : String × List String × String :=
  let ps := if dropThis then f.params.filter (·.name != "this") else f.params
  let rendered := ps.map fun q =>
    let m := match q.mode with
      | .own => "" | .ref => "&" | .refMut => "&mut "
    s!"{q.name}: {m}{q.ty}"
  (shortName f.name, rendered, toString f.ret)

/-- The built-in methods of a scalar type: the conversions of an integer (SPEC-v2 §2.3) or a
`Bool`. -/
def scalarMembers (t : String) : Array Json := Id.run do
  let ints := ["U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128"]
  let mut out := #[]
  if ints.contains t then
    -- `.toT()` exists where every value fits (`Elab.intFits`)
    let sw (x : String) : Bool × Nat := (x.startsWith "I", (x.drop 1).toString.toNat!)
    let fits (a b : String) : Bool :=
      match sw a, sw b with
      | (false, wa), (false, wb) | (true, wa), (true, wb) => wa ≤ wb
      | (false, wa), (true, wb) => wa < wb
      | (true, _), (false, _) => false
    for u in ints do
      if fits t u then
        out := out.push (completionItem s!"to{u}" 2 s!"(): {u}, exact (every {t} fits in {u})")
      out := out.push (completionItem s!"checked{u}" 2 s!"(): {u}, traps when the value does not fit")
      out := out.push (completionItem s!"trunc{u}" 2 s!"(): {u}, keeps the low bits")
  else if t == "Bool" then
    for u in ints.take 5 do
      out := out.push (completionItem s!"to{u}" 2 s!"(): {u}, 1 for true, 0 for false")
  return out

/-- The members after `r.`: an instance's functions and constants, an enum's variants, or
the fields and methods of the type of `r`. -/
def members (a : Analysis) (g : Good) (p : Pos) (r : String) : Array Json := Id.run do
  let core := g.core
  let isInstance := (allDecls g.ast).any fun d => match d with
    | .inst i => i.name == r
    | _ => false
  if isInstance then
    let fs := core.funcs.filter (·.name.startsWith (r ++ "."))
    let cs := core.consts.filter (·.name.startsWith (r ++ "."))
    return (fs.map fun f =>
        let (n, ps, ret) := funSignature f false
        completionItem n 3 s!"({", ".intercalate ps}): {ret}").toArray ++
      (cs.map fun c => completionItem (shortName c.name) 21 (toString c.ty)).toArray
  if let some dd := core.datas.find? (fun d => d.name == r && d.isEnum) then
    return (dd.variants.map fun v => completionItem v.name 20 r).toArray
  let some ty := typeOfName a g p r | return #[]
  let (head, full) := typeHead ty
  let mut out : Array Json := scalarMembers head
  if let some dd := core.datas.find? (·.name == head) then
    for fd in dd.fields do out := out.push (completionItem fd.name 5 (toString fd.ty))
  let pre := generatedPrefix full
  for f in core.funcs do
    if f.name.startsWith (head ++ "$") || f.name.startsWith pre then
      let (n, ps, ret) := funSignature f true
      let n := if f.name.startsWith pre then String.ofList (f.name.toList.drop pre.length) else n
      out := out.push (completionItem n 2 s!"({", ".intercalate ps}): {ret}")
  return out

/-- `textDocument/completion`. -/
def completion (a : Analysis) (p : Pos) : Json := Id.run do
  let pre := linePrefix a p
  let word := (pre.reverse.takeWhile isIdentChar).reverse
  let before := (pre.take (pre.length - word.length)).reverse
  let basics : Array Json :=
    (builtinTypes.map (completionItem · 7 "built-in type")).toArray ++
    (Syntax.Keyword.all.map (completionItem ·.toString 14)).toArray ++
    (contextualKeywords.map (completionItem · 14)).toArray
  -- a document that never compiled: keywords and built-in types only
  let some g := a.good | return Json.arr (if before.head? == some '.' then #[] else basics)
  -- `r.` / `r?.`
  if before.head? == some '.' then
    let rest := match before.tail with
      | '?' :: r => r
      | r => r
    let r := String.ofList (rest.takeWhile isIdentChar).reverse
    if r.isEmpty then return Json.arr #[]
    return Json.arr (members a g p r)
  let mut out : Array Json := #[]
  let mut seen : List String := []
  for (n, k, ty) in localsAt a g p do
    out := out.push (completionItem n 6 s!"{if k == "var" then "var" else if k.startsWith "param" then "param" else "val"} {n}: {ty}")
    seen := n :: seen
  for d in allDecls g.ast do
    if d.pos.line == 0 then continue
    let n := d.name
    if seen.contains n || n.contains '$' || n.contains '@' || n.startsWith "impl " then continue
    let item := match d with
      | .func f =>
        match g.core.funcs.find? (·.name == f.name) with
        | some cf =>
          let (_, ps, ret) := funSignature cf false
          some (completionItem n 3 s!"({", ".intercalate ps}): {ret}")
        | none => some (completionItem n 3)
      | .const c => some (completionItem n 21 ((g.core.consts.find? (·.name == c.name)).map (toString ·.ty) |>.getD ""))
      | .data _ => some (completionItem n 22)
      | .enum _ => some (completionItem n 13)
      | .trait _ => some (completionItem n 8)
      | .module .. | .inst _ => some (completionItem n 9)
      | .typeAlias .. => some (completionItem n 7)
      | _ => none
    if let some it := item then
      out := out.push it
      seen := n :: seen
  return Json.arr (out ++ basics)

/-- The call around the cursor: the callee (and receiver), and the number of `,` before the
cursor at the call's depth. Scans back over the text, skipping nested brackets. -/
def enclosingCall (a : Analysis) (p : Pos) : Option (Option String × String × Nat) := Id.run do
  let ls := linesOf a.text
  let mut cs : Array Char := #[]
  for k in [0:p.line - 1] do
    cs := cs ++ (ls[k]?.getD "").toList.toArray
    cs := cs.push '\n'
  cs := cs ++ (linePrefix a p).toArray
  let mut i := cs.size
  let mut depth := 0
  let mut commas := 0
  let mut steps := 0
  while i > 0 && steps < 4000 do
    i := i - 1
    steps := steps + 1
    let c := cs[i]!
    if c == ')' || c == ']' || c == '}' then depth := depth + 1
    else if c == '[' || c == '{' then
      if depth == 0 then return none
      depth := depth - 1
    else if c == '(' then
      if depth > 0 then depth := depth - 1
      else
        -- the callee before `(`, then an optional receiver before `.`
        let mut j := i
        while j > 0 && cs[j - 1]! == ' ' do j := j - 1
        let e := j
        while j > 0 && isIdentChar cs[j - 1]! do j := j - 1
        let name := String.ofList (cs.extract j e).toList
        if name.isEmpty then return none
        if j > 0 && cs[j - 1]! == '.' then
          let e2 := j - 1
          let mut k := e2
          while k > 0 && isIdentChar cs[k - 1]! do k := k - 1
          let r := String.ofList (cs.extract k e2).toList
          return some (if r.isEmpty then none else some r, name, commas)
        return some (none, name, commas)
    else if c == ',' && depth == 0 then commas := commas + 1
  return none

/-- `textDocument/signatureHelp`: the parameters of the function (or record constructor)
being called, the active one by its comma count. -/
def signatureHelp (a : Analysis) (p : Pos) : Json := Id.run do
  let some g := a.good | return Json.null
  let some (recv, name, commas) := enclosingCall a p | return Json.null
  let core := g.core
  let sig : Option (String × List String × String) :=
    match recv with
    | some r =>
      match core.funcs.find? (·.name == s!"{r}.{name}") with
      | some f => some (funSignature f false)
      | none =>
        let head := ((typeOfName a g p r).map fun ty => (typeHead ty).1).getD ""
        match core.funcs.find? (·.name == s!"{head}${name}") with
        | some f => some (funSignature f true)
        | none =>
          match core.funcs.filter (·.name.endsWith s!"${name}") with
          | [f] => some (funSignature f true)
          | _ => none
    | none =>
      match core.funcs.find? (·.name == name) with
      | some f => some (funSignature f false)
      | none =>
        (core.datas.find? (fun d => d.name == name && !d.isEnum)).map fun d =>
          (name, d.fields.map (fun fd => s!"{fd.name}: {fd.ty}"), name)
  let some (n, ps, ret) := sig | return Json.null
  -- the label and each parameter's [start, end) in it (UTF-16 offsets; names and types are
  -- ASCII, so code points)
  let mut label := n ++ "("
  let mut offs : Array Json := #[]
  for (q, k) in ps.zipIdx do
    if k > 0 then label := label ++ ", "
    let s := label.length
    label := label ++ q
    offs := offs.push (Json.mkObj [("label", Json.arr #[toJson s, toJson label.length])])
  label := label ++ s!"): {ret}"
  let active := if ps.isEmpty then 0 else min commas (ps.length - 1)
  return Json.mkObj [
    ("signatures", Json.arr #[Json.mkObj [("label", toJson label), ("parameters", Json.arr offs),
                                           ("activeParameter", toJson active)]]),
    ("activeSignature", toJson (0 : Nat)), ("activeParameter", toJson active)]

/-! ## References and rename -/

/-- The occurrences in this file of what the identifier at `p` names: the token of its
declaration (when it is in this file) and the tokens of its uses. Resolved through the index
for locals, parameters, constants and functions; by spelling for the types, enums, traits,
modules, instances and laws declared in this file. `none` for anything else (fields,
built-in names, keywords). -/
def occurrences (a : Analysis) (p : Pos) : Option (Option Nat × Array Nat) := Id.run do
  let toks := a.toks
  let some t := tokenAt toks p | return none
  let some name := identOf? t | return none
  let ix := tokIndex toks
  let decls := match a.ast with
    | some ast => declTokens a ast
    | none => #[]
  let res := resolved a ix
  let all := decls ++ res
  let afterDot (k : Nat) : Bool :=
    k > 0 && (toks[k - 1]!.tok == .dot || toks[k - 1]!.tok == .questionDot)
  let typeLike := [Sem.namespace_, Sem.type_, Sem.struct_, Sem.enum_, Sem.interface_, Sem.law]
  let i0 := firstAtOrAfter toks t.pos
  -- a use of a type-like name declared in this file stands for its declaration
  let i := if (all.find? (·.tok == i0)).isSome || afterDot i0 then i0 else
    match decls.find? (fun x => identOf? toks[x.tok]! == some name && typeLike.contains x.cls.1) with
    | some r => r.tok
    | none => i0
  let some r := all.find? (·.tok == i) | return none
  if [Sem.enumMember, Sem.property, Sem.typeParameter].contains r.cls.1 then return none
  if !typeLike.contains r.cls.1 then
    let same := all.filter (·.key == r.key)
    let declTok := ((decls.find? (·.key == r.key)).map (·.tok)).orElse fun _ =>
      (res.find? (fun x => x.key == r.key && x.cls.2 &&& Sem.declaration != 0)).map (·.tok)
    let uses := (same.map (·.tok)).toList.eraseDups.toArray.qsort (· < ·)
    return some (declTok, uses)
  -- by spelling: every identifier `name` the index does not resolve to something else
  let taken : Std.HashMap Nat Unit := Id.run do
    let mut m : Std.HashMap Nat Unit := {}
    for x in res do m := m.insert x.tok ()
    return m
  let uses := (List.range toks.size).filter fun k =>
    identOf? toks[k]! == some name && !taken.contains k && !afterDot k
  return some (some r.tok, uses.toArray)

def tokRange (a : Analysis) (ls : Array String) (k : Nat) : Json :=
  let t := a.toks[k]!
  lspRange ls t.pos t.stop

/-- `textDocument/references` (within this file). -/
def references (a : Analysis) (p : Pos) (includeDecl : Bool) : Json := Id.run do
  let some (d?, uses) := occurrences a p | return Json.null
  let ls := linesOf a.text
  let uri := uriOfPath a.path
  let ks := (if includeDecl then uses else uses.filter (some · != d?))
  return Json.arr (ks.map fun k => Json.mkObj [("uri", toJson uri), ("range", tokRange a ls k)])

def validIdent (n : String) : Bool :=
  match n.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all isIdentChar && (Syntax.Keyword.ofString? n).isNone
  | [] => false

/-- What a rename at `p` would change, or why it cannot. -/
def renameTargets (a : Analysis) (p : Pos) : Except String (Nat × Array Nat) := do
  if a.core.isNone then
    throw "the file does not compile; rename needs the position index of a compiling file"
  let some (d?, uses) := occurrences a p
    | throw "rename works on locals, parameters, constants, functions, types, enums, traits, modules, instances and laws of this file"
  let some d := d? | throw "the declaration is not in this file"
  let tk := a.toks[d]!
  -- a top-level name of a package build may be used by the build's other files
  if !a.regions.isEmpty then
    if let some ast := a.ast then
      let tn := (identOf? tk).getD ""
      if (allDecls ast).any (fun x => x.pos.line ≤ a.mainLines && shortName x.name == tn) then
        throw "this name is declared at top level of a package file; renaming it here would miss the build's other files"
  return (d, uses)

def prepareRename (a : Analysis) (p : Pos) : Except String Json := do
  let some t := tokenAt a.toks p | throw "not an identifier"
  let some n := identOf? t | throw "not an identifier"
  let _ ← renameTargets a p
  return Json.mkObj [("range", lspRange (linesOf a.text) t.pos t.stop), ("placeholder", toJson n)]

/-- `textDocument/rename` (within this file). -/
def rename (a : Analysis) (p : Pos) (newName : String) : Except String Json := do
  if !validIdent newName then throw s!"`{newName}` is not an identifier"
  let (_, uses) ← renameTargets a p
  let old := (identOf? a.toks[uses[0]!]!).getD ""
  if let some ast := a.ast then
    if newName != old && (allDecls ast).any (·.name == newName) then
      throw s!"`{newName}` is already declared at top level"
  -- no capture: `newName` is not bound in a declaration where the name occurs
  if newName != old then
    if let some ast := a.ast then
      let starts := ((allDecls ast).map (·.pos.line)).filter (fun l => l > 0 && l ≤ a.mainLines)
      let declOf (line : Nat) : Nat := (starts.filter (· ≤ line)).foldl max 0
      let here := (uses.toList.map fun k => declOf a.toks[k]!.pos.line).eraseDups
      if a.index.any (fun e => e.what == "decl" && e.name == newName && e.pos.line ≤ a.mainLines &&
          here.contains (declOf e.pos.line)) then
        throw s!"`{newName}` is already bound in a declaration where `{old}` occurs"
  let ls := linesOf a.text
  let edits := uses.map fun k => Json.mkObj [("range", tokRange a ls k), ("newText", toJson newName)]
  return Json.mkObj [("changes", Json.mkObj [(uriOfPath a.path, Json.arr edits)])]

/-! ## The loop -/

structure State where
  docs : List (String × Analysis) := []
  shutdown : Bool := false

def getStr (j : Json) (path : List String) : Option String :=
  let rec go (j : Json) : List String → Option Json
    | [] => some j
    | k :: ks => (j.getObjVal? k).toOption.bind (go · ks)
  (go j path).bind (·.getStr?.toOption)

def getNat (j : Json) (path : List String) : Option Nat :=
  let rec go (j : Json) : List String → Option Json
    | [] => some j
    | k :: ks => (j.getObjVal? k).toOption.bind (go · ks)
  (go j path).bind (·.getNat?.toOption)

def respond (out : IO.FS.Stream) (id : Json) (result : Json) : IO Unit :=
  writeMessage out (Json.mkObj [("jsonrpc", "2.0"), ("id", id), ("result", result)])

def publish (out : IO.FS.Stream) (uri : String) (diags : Json) : IO Unit :=
  writeMessage out (Json.mkObj [("jsonrpc", "2.0"), ("method", "textDocument/publishDiagnostics"),
    ("params", Json.mkObj [("uri", toJson uri), ("diagnostics", diags)])])

/-- The position of a `textDocument/position` request, in Clever terms. -/
def reqPos (a : Analysis) (params : Json) : Pos :=
  let line := (getNat params ["position", "line"]).getD 0
  let ch := (getNat params ["position", "character"]).getD 0
  let text := (linesOf a.text)[line]?.getD ""
  ⟨line + 1, colOf text ch⟩

def respondError (out : IO.FS.Stream) (id : Json) (code : Int) (msg : String) : IO Unit :=
  writeMessage out (Json.mkObj [("jsonrpc", "2.0"), ("id", id),
    ("error", Json.mkObj [("code", toJson code), ("message", toJson msg)])])

def capabilities : Json :=
  Json.mkObj [
    ("capabilities", Json.mkObj [
      ("textDocumentSync", toJson (1 : Nat)), ("hoverProvider", true),
      ("definitionProvider", true), ("documentSymbolProvider", true),
      ("documentFormattingProvider", true),
      ("semanticTokensProvider", Json.mkObj [
        ("legend", Json.mkObj [("tokenTypes", toJson tokenTypes),
                               ("tokenModifiers", toJson tokenModifiers)]),
        ("full", true)]),
      ("completionProvider", Json.mkObj [("triggerCharacters", toJson ["."])]),
      ("signatureHelpProvider", Json.mkObj [("triggerCharacters", toJson ["(", ","])]),
      ("referencesProvider", true),
      ("renameProvider", Json.mkObj [("prepareProvider", true)])]),
    ("serverInfo", Json.mkObj [("name", "clever"), ("version", "0.3")])]

partial def loop (inp out : IO.FS.Stream) (st : State) : IO UInt32 := do
  let msg ← match ← readMessage inp with
    | .eof => return (if st.shutdown then 0 else 1)
    | .malformed why =>
      -- ParseError (JSON-RPC 2.0): the id of what could not be read is null
      respondError out Json.null (-32700) s!"parse error: {why}"
      return ← loop inp out st
    | .message j => pure j
  let meth := (getStr msg ["method"]).getD ""
  let id := (msg.getObjVal? "id").toOption
  let params := (msg.getObjVal? "params").toOption.getD Json.null
  let uri := (getStr params ["textDocument", "uri"]).getD ""
  let open_ (text : String) : IO State := do
    let a ← analyze (pathOfUri uri) text ((st.docs.lookup uri).bind (·.good))
    publish out uri (diagnostics a)
    pure { st with docs := (uri, a) :: st.docs.filter (·.1 != uri) }
  match meth with
  | "initialize" =>
    if let some i := id then respond out i capabilities
    loop inp out st
  | "shutdown" =>
    if let some i := id then respond out i Json.null
    loop inp out { st with shutdown := true }
  | "exit" => return (if st.shutdown then 0 else 1)
  | "textDocument/didOpen" =>
    loop inp out (← open_ ((getStr params ["textDocument", "text"]).getD ""))
  | "textDocument/didChange" =>
    let changes := ((params.getObjVal? "contentChanges").toOption.bind
      (·.getArr?.toOption)).getD #[]
    match changes.back? with
    | some c => loop inp out (← open_ ((getStr c ["text"]).getD ""))
    | none => loop inp out st
  | "textDocument/didClose" =>
    publish out uri (Json.arr #[])
    loop inp out { st with docs := st.docs.filter (·.1 != uri) }
  | "textDocument/formatting" | "textDocument/rename" | "textDocument/prepareRename" =>
    let some i := id | loop inp out st
    match st.docs.lookup uri with
    | none => respond out i Json.null
    | some a =>
      let r := if meth == "textDocument/formatting" then (formatting a).mapError (s!"clever fmt: " ++ ·)
        else if meth == "textDocument/rename" then
          rename a (reqPos a params) ((getStr params ["newName"]).getD "")
        else prepareRename a (reqPos a params)
      match r with
      | .ok j => respond out i j
      -- RequestFailed (LSP 3.17)
      | .error e => respondError out i (-32803) e
    loop inp out st
  | "textDocument/semanticTokens/full" | "textDocument/completion"
  | "textDocument/signatureHelp" | "textDocument/references" =>
    let some i := id | loop inp out st
    let r := match st.docs.lookup uri with
      | none => Json.null
      | some a =>
        if meth == "textDocument/semanticTokens/full" then semanticTokens a
        else if meth == "textDocument/completion" then completion a (reqPos a params)
        else if meth == "textDocument/signatureHelp" then signatureHelp a (reqPos a params)
        else
          let incl := ((params.getObjVal? "context").toOption.bind
            (·.getObjValAs? Bool "includeDeclaration" |>.toOption)).getD true
          references a (reqPos a params) incl
    respond out i r
    loop inp out st
  | "textDocument/hover" | "textDocument/definition" | "textDocument/documentSymbol" =>
    let some i := id | loop inp out st
    let r ← match st.docs.lookup uri with
      | none => pure Json.null
      | some a =>
        if meth == "textDocument/hover" then hover a (reqPos a params)
        else if meth == "textDocument/definition" then definition a (reqPos a params)
        else pure (documentSymbols a)
    respond out i r
    loop inp out st
  | _ =>
    -- notifications are ignored; an unknown request gets MethodNotFound
    if let some i := id then respondError out i (-32601) s!"method not supported: {meth}"
    loop inp out st

def main : IO UInt32 := do
  loop (← IO.getStdin) (← IO.getStdout) {}

end Clever.Lsp
