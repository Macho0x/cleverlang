import Clever.Tools.SourceMap

/-!
# Clever.Trust.SourceScan — words of the source: `unsafe`, `sorry`, `axiom`, `declassify`

`clever gate` looks for them in the **tokens** of every source file of a program, so a
comment or a string does not count. A `proof by` text is one token of Clever; inside it the
words are read as Lean identifiers, without Lean's comments and strings (`Foo.sorry` and
`«sorry»` count). `sorryAx` and `admit` count as `sorry`.

A file of the entry's package counts as a whole. A file of another package counts only
where a declaration belongs to the resolved program (`Pkg.Resolve` drops the others, and
nothing of them is compiled).

Owner: `gate`.
-/

namespace Clever.Trust.SourceScan

open Clever.Syntax (Token Tok)
open Clever.Tools (SrcFile)

/-- A word found: its file, its position there, and the declaration it is in. -/
structure Hit where
  word : String
  file : String
  pos  : Clever.Pos
  decl : String
  deriving Repr, Inhabited

/-- Identifiers whose string argument is interpolated without a `!` in their name. -/
def interpolating : List String :=
  ["throwError", "throwErrorAt", "logInfo", "logInfoAt", "logWarning", "logWarningAt", "logError",
   "logErrorAt", "throwUnsupportedSyntax", "println"]

mutual
/-- The identifiers from `i` on, added to `out`; with `inner` (the code of an interpolation),
up to its closing brace. Returns the position after what it read. -/
partial def leanCode (cs : Array Char) (start : Nat) (inner : Bool) (out0 : Array String) :
    Nat × Array String := Id.run do
  let mut out := out0
  let mut i := start
  let mut depth := 0
  -- the identifier just before a string says whether `{..}` in it is code
  let mut last := ""
  while i < cs.size do
    let c := cs[i]!
    if c == '-' && cs[i + 1]? == some '-' then
      while i < cs.size && cs[i]! != '\n' do i := i + 1
    else if c == '/' && cs[i + 1]? == some '-' then
      let mut nest := 1
      i := i + 2
      while i < cs.size && nest > 0 do
        if cs[i]! == '-' && cs[i + 1]? == some '/' then
          nest := nest - 1
          i := i + 2
        else if cs[i]! == '/' && cs[i + 1]? == some '-' then
          nest := nest + 1
          i := i + 2
        else
          i := i + 1
    else if c == '«' then
      -- anything up to `»` is one name part, quotes and dashes included
      let mut j := i + 1
      while j < cs.size && cs[j]! != '»' do j := j + 1
      last := String.ofList (cs.extract (i + 1) j).toList
      out := out.push last
      i := j + 1
    else if c == '\'' && cs[i + 1]? == some '\\' then
      -- `'\n'`, `'\''`, `'\x41'`, `'\u03b1'`: to the closing quote
      let mut j := i + 3
      while j < cs.size && j < i + 12 && cs[j]! != '\'' do j := j + 1
      i := if cs[j]? == some '\'' then j + 1 else i + 3
      last := ""
    else if c == '\'' && cs[i + 2]? == some '\'' then
      i := i + 3
      last := ""
    else if c == '"' then
      let (j, more) := leanString cs (i + 1) (last.endsWith "!" || interpolating.contains last) out
      i := j
      out := more
      last := ""
    else if c.isAlpha || c == '_' then
      -- `r"..."` and `r#"..."#`: no escapes, closed by a quote and as many `#`
      let mut h := i + 1
      while cs[h]? == some '#' do h := h + 1
      if c == 'r' && cs[h]? == some '"' then
        let hashes := h - (i + 1)
        i := h + 1
        while i < cs.size && !(cs[i]! == '"' &&
            (List.range hashes).all fun k => cs[i + 1 + k]? == some '#') do i := i + 1
        i := i + 1 + hashes
        last := ""
      else
        let mut j := i
        while j < cs.size && (cs[j]!.isAlphanum || cs[j]! == '_' || cs[j]! == '\'' || cs[j]! == '!' || cs[j]! == '?') do
          j := j + 1
        last := String.ofList (cs.extract i j).toList
        out := out.push last
        i := j
    else
      if inner && c == '{' then depth := depth + 1
      if inner && c == '}' then
        if depth == 0 then return (i + 1, out)
        depth := depth - 1
      unless c.isWhitespace do last := ""
      i := i + 1
  return (i, out)

/-- Past the string whose text starts at `start`. The code between the braces of an
interpolated one is Lean like any other. -/
partial def leanString (cs : Array Char) (start : Nat) (interpolated : Bool) (out0 : Array String) :
    Nat × Array String := Id.run do
  let mut out := out0
  let mut i := start
  while i < cs.size && cs[i]! != '"' do
    if cs[i]! == '\\' then i := i + 2
    else if interpolated && cs[i]! == '{' then
      let (j, more) := leanCode cs (i + 1) true out
      i := j
      out := more
    else i := i + 1
  return (i + 1, out)
end

/-- The identifiers of a Lean text (each part of a dotted name, and what `«..»` quotes);
comments, strings and character literals are skipped, the code in interpolated ones is not. -/
def leanIdents (text : String) : List String := (leanCode text.toList.toArray 0 false #[]).2.toList

#guard (leanIdents "have «\"» : True := trivial; sorry -- \"").contains "sorry"
#guard (leanIdents "exact r\"\\\"; sorry").contains "sorry"
#guard (leanIdents "exact r#\"a\"b\\\"#; sorry").contains "sorry"
#guard (leanIdents "exact s!\"x{f {sorry}} y\"").contains "sorry"
#guard (leanIdents "f '\\\\' '\"' '\\x41' '\\\"'; sorry").contains "sorry"
#guard (leanIdents "Foo.«sorry»").contains "sorry"
#guard !(leanIdents "exact \"sorry {sorry}\" /- sorry /- -/ sorry -/ -- sorry").contains "sorry"
#guard !(leanIdents "exact s!\"\\{sorry}\" r#\"\"sorry\"#").contains "sorry"

/-- The words of one token: a Clever identifier or attribute, those of a string's `${..}`
code, or of a proof's text (at the position of `proof`). -/
partial def words (t : Token) : List (String × Clever.Pos) :=
  match t.tok with
  | .ident n => [(n, t.pos)]
  | .attr n _ => [(n, t.pos)]
  | .proofText s => (leanIdents s).map (·, t.pos)
  | .strLit _ codes => codes.flatMap fun (code, l, c) =>
    match Syntax.Lexer.tokenizeAt code l c with
    | .ok ts => ts.toList.flatMap words
    | .error _ => []
  | _ => []

/-- The word a source word counts as. -/
def counted : String → Option String
  | "unsafe" => some "unsafe"
  | "sorry" | "sorryAx" | "admit" => some "sorry"
  | "axiom" => some "axiom"
  | _ => none

/-- What a file's tokens say. -/
structure FileWords where
  hits       : List Hit := []
  declassify : List Hit := []
  deriving Inhabited

/-- Scan one file. `used l` says whether the top-level declaration that starts at line `l` of
the program's text is part of the program (asked for files of other packages only);
`starts` are the lines of the program's text where declarations start. -/
def scanFile (f : SrcFile) (starts : List Nat) (used : Nat → Bool) : Except String FileWords := do
  let toks ← Syntax.Lexer.tokenize f.text
  let mut out : FileWords := {}
  let mut decl := "(top level)"
  let mine := starts.filter f.holds
  for h : i in [0:toks.size] do
    let t := toks[i]
    let next (k : Nat) : Option Tok := (toks[i + k]?).map (·.tok)
    -- the declaration a token is in: the nearest `fun`, `law` or `const` before it
    match t.tok with
    | .kw .fun | .kw .law | .kw .const =>
      let pre := if t.tok == .kw .law then "law " else if t.tok == .kw .const then "const " else ""
      match next 1, next 2, next 3 with
      | some (.ident a), some .dot, some (.ident b) => decl := s!"{pre}{a}.{b}"
      | some (.ident a), _, _ => decl := pre ++ a
      | _, _, _ => pure ()
    | .ident "unsafe" =>
      -- `unsafe fun f`: the word belongs to `f`
      match next 1, next 2 with
      | some (.kw .fun), some (.ident a) => decl := a
      | _, _ => pure ()
    | _ => pure ()
    let counts := f.isRoot || (
      match (mine.filter (· ≤ t.pos.line + f.start - 1)).getLast? with
      | some l => used l
      | none => false)
    if counts then
      for (w, p) in words t do
        if let some k := counted w then
          out := { out with hits := { word := k, file := f.label, pos := p, decl } :: out.hits }
        if w == "declassify" then
          out := { out with declassify := { word := w, file := f.label, pos := p, decl } :: out.declassify }
  return { hits := out.hits.reverse, declassify := out.declassify.reverse }

/-- The scan of a program: its text, as `Driver.loadSource` gave it. -/
def scan (files : List SrcFile) (src : String) : Except String FileWords := do
  let (starts, usedLines) ← if Pkg.isCombined src then do
      let r ← Pkg.resolve src
      let all ← Pkg.parseFiles r.segs
      pure (((all.toList.flatMap (·.decls)).map (·.pos.line)).mergeSort (· ≤ ·),
        (r.prog.decls.map (·.pos.line)))
    else pure ([], [])
  let mut out : FileWords := {}
  for f in files do
    match scanFile f starts (usedLines.contains ·) with
    | .ok w => out := { hits := out.hits ++ w.hits, declassify := out.declassify ++ w.declassify }
    | .error e => throw s!"{f.path}: {e}"
  return out

/-- The `declassify` inventory: `FILE FUNCTION COUNT`, one line per function, files and
functions in source order. -/
def inventory (hs : List Hit) : List String := Id.run do
  let mut rows : Array (String × String × Nat) := #[]
  for h in hs do
    match rows.findIdx? fun (f, d, _) => f == h.file && d == h.decl with
    | some i => rows := rows.modify i fun (f, d, n) => (f, d, n + 1)
    | none => rows := rows.push (h.file, h.decl, 1)
  return rows.toList.map fun (f, d, n) => s!"{f} {d} {n}"

end Clever.Trust.SourceScan
