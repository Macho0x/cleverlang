import Clever.Syntax.Lexer
import Std.Data.HashMap

/-!
# Clever.Fmt.Format — the canonical formatter (`clever fmt`, SPEC-v3 §7.5)

Owner: `script`.

The formatter works on the token stream, not on the AST: it re-lexes the source with the
ordinary lexer, recovers the trivia (comments, blank lines) from the gaps between the tokens,
and prints every line again with

* indentation computed from the brackets alone: 2 spaces per open `(`/`[`/`{` (several
  opened on one line count once; a line that starts with a closing bracket goes back to the
  indentation of the line that opened it), plus 2 for a line that continues the statement
  of the previous line (§7.5 "continuation lines" below);
* canonical spacing between tokens: spaces around binary operators, none inside brackets,
  none before `,`/`:`/`)`, one after `,`/`:`, no space after a prefix operator, none around
  `.`/`?.`, generic brackets written tight (`Array<U8, 4>`);
* blank lines kept, at most one in a row, none at the start or end of the file;
* comments kept: a comment on its own line is indented like the code around it, a trailing
  comment keeps its column (or moves right of the code if the code grew), and the text of a
  comment is never changed;
* `proof by` text kept verbatim (its lines move only with the indentation of the line that
  holds `proof`, so Lean sees the same text);
* a line wider than 100 columns is broken at the top-level commas of its first bracket group
  that has some (one argument per line, the closing bracket on its own line).

Line breaks are otherwise the author's: the formatter never joins lines. Every change it
makes is a change of whitespace inside a line, or a line break inside `(...)`/`[...]`,
where the parser ignores newlines. `format` checks that on its own output: the result must
lex to the same tokens, with new line breaks only inside parentheses or brackets, or
`format` fails (so a formatter bug can never change a program). So the elaborated program,
and with it the Lean model and every key derived from it, is the same before and after.
-/

namespace Clever.Fmt

open Clever.Syntax

/-- Line width (§7.5). -/
def width : Nat := 100

inductive Kind where
  | tok | lineComment | blockComment
  deriving BEq, Inhabited, Repr

/-- A token or a comment, with its source text and position. -/
structure Item where
  kind : Kind
  tok : Tok := .eof
  /-- The exact source text (several lines for a block comment or `proof by` text). -/
  text : String
  sline : Nat
  /-- 0-based column of the first character. -/
  scol : Nat
  eline : Nat
  /-- Was there whitespace (or a line start) just before it in the source? -/
  spBefore : Bool
  deriving Inhabited

/-- Roles of tokens whose spacing depends on context. -/
inductive Role where
  | plain | genOpen | genClose | prefixOp | postfixBang
  /-- `{`/`}` of a package import list (`import a.b.{x, y}`, SPEC-v3 §8.1), and the `*`
  of `import a.b.*`: written tight, and not an operator. -/
  | importOpen | importClose | importStar
  deriving BEq, Inhabited, Repr

/-! ## Collecting items -/

/-- Character index → 1-based line, and line → index of its first character. -/
structure Lines where
  starts : Array Nat

def Lines.make (src : Array Char) : Lines := Id.run do
  let mut starts := #[0]
  for i in [0:src.size] do
    if src[i]! == '\n' then starts := starts.push (i + 1)
  return { starts }

def Lines.index (ls : Lines) (p : Pos) : Nat :=
  ls.starts[p.line - 1]?.getD 0 + (p.col - 1)

/-- 1-based line of character index `i` (binary search). -/
def Lines.lineOf (ls : Lines) (i : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := ls.starts.size
  -- invariant: starts[lo] ≤ i < starts[hi] (starts[size] = ∞)
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    if ls.starts[mid]! ≤ i then lo := mid else hi := mid
  return lo + 1

def Lines.colOf (ls : Lines) (i : Nat) : Nat := i - ls.starts[ls.lineOf i - 1]!

def slice (src : Array Char) (a b : Nat) : String := String.ofList (src.extract a b).toList

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- The comments in `src[a, b)` (which holds only whitespace and comments). -/
partial def gapComments (src : Array Char) (ls : Lines) (a b : Nat) : Array Item := Id.run do
  let mut out := #[]
  let mut k := a
  while k < b do
    let c := src[k]!
    if isWs c then k := k + 1
    else if c == '/' && src[k + 1]? == some '/' then
      let mut e := k
      while e < b && src[e]! != '\n' do e := e + 1
      -- trailing whitespace of a line comment is not part of it
      let mut e' := e
      while e' > k && (src[e' - 1]! == ' ' || src[e' - 1]! == '\t' || src[e' - 1]! == '\r') do
        e' := e' - 1
      out := out.push { kind := .lineComment, text := slice src k e', sline := ls.lineOf k,
                        scol := ls.colOf k, eline := ls.lineOf k,
                        spBefore := k == 0 || isWs src[k - 1]! }
      k := e
    else if c == '/' && src[k + 1]? == some '*' then
      let mut depth := 1
      let mut e := k + 2
      while e < b && depth > 0 do
        if src[e]! == '*' && src[e + 1]? == some '/' then depth := depth - 1; e := e + 2
        else if src[e]! == '/' && src[e + 1]? == some '*' then depth := depth + 1; e := e + 2
        else e := e + 1
      out := out.push { kind := .blockComment, text := slice src k e, sline := ls.lineOf k,
                        scol := ls.colOf k, eline := ls.lineOf (e - 1),
                        spBefore := k == 0 || isWs src[k - 1]! }
      k := e
    else k := k + 1  -- unreachable: the lexer only skips whitespace and comments
  return out

/-- Tokens (without newlines) and comments of `src`, in source order. -/
def items (src : String) : Except String (Array Item) := do
  let toks ← Lexer.tokenize src (privateForms := true)
  let cs := src.toList.toArray
  let ls := Lines.make cs
  let mut out : Array Item := #[]
  let mut prevEnd := 0
  for t in toks do
    if t.tok == .newline then continue
    let a := ls.index t.pos
    if t.tok == .eof then
      out := out ++ gapComments cs ls prevEnd cs.size
      break
    let b := ls.index t.stop
    out := out ++ gapComments cs ls prevEnd a
    -- `proof by` text ends at the line break after its block; the item is the block itself
    let mut b' := b
    while b' > a && isWs cs[b' - 1]! do b' := b' - 1
    out := out.push { kind := .tok, tok := t.tok, text := slice cs a b', sline := t.pos.line,
                      scol := t.pos.col - 1, eline := ls.lineOf (max a (b' - 1)),
                      spBefore := a == 0 || isWs cs[a - 1]! }
    prevEnd := b
  return out

/-! ## Token roles -/

def Item.isTok (it : Item) (t : Tok) : Bool := it.kind == .tok && it.tok == t

def isOpener : Tok → Bool
  | .lparen | .lbracket | .lbrace => true
  | _ => false

def isCloser : Tok → Bool
  | .rparen | .rbracket | .rbrace => true
  | _ => false

def isIdent : Tok → Bool
  | .ident _ => true
  | _ => false

def startsUpper : Tok → Bool
  | .ident n => n.front.isUpper
  | _ => false

/-- Contextual words written with a space before their `(` (`decreases (m)`). -/
def spacedIdents : List String := ["decreases", "requires", "ensures", "models", "invariant"]

def isBinaryOpTok : Tok → Bool
  | .plus | .minus | .star | .slash | .percent | .plusWrap | .minusWrap | .starWrap
  | .amp | .pipe | .caret | .shl | .shr | .eqEq | .bangEq | .lt | .le | .gt | .ge
  | .andAnd | .orOr | .elvis | .assign | .arrow
  | .plusEq | .minusEq | .starEq | .slashEq | .percentEq | .plusWrapEq | .minusWrapEq
  | .starWrapEq | .ampEq | .pipeEq | .caretEq | .shlEq | .shrEq => true
  | _ => false

/-- Computes `Role`s for the token items. `toks` are the indices of the token items. -/
def roles (its : Array Item) : Array Role := Id.run do
  let toks := (List.range its.size).filter (fun i => its[i]!.kind == .tok) |>.toArray
  let mut r : Array Role := Array.replicate its.size .plain
  let tokAt (k : Nat) : Tok := its[toks[k]!]!.tok
  -- generics: `<` after a name (or `fun`), closed by `>`/`>>` over type-like tokens only
  let mut k := 0
  while k < toks.size do
    let i := toks[k]!
    if tokAt k == .lt && k > 0 then
      let p := tokAt (k - 1)
      let it := its[i]!
      let prevOk := isIdent p || p == .kw .fun
      let hint := !it.spBefore || p == .kw .fun || startsUpper p
      if prevOk && hint then
        -- scan for the matching close
        let mut depth : Int := 1
        let mut j := k + 1
        let mut found : Option Nat := none
        let mut ok := true
        while ok && found.isNone && j < toks.size do
          match tokAt j with
          | .lt => depth := depth + 1; j := j + 1
          | .gt => depth := depth - 1; if depth == 0 then found := some j else j := j + 1
          | .shr =>
            depth := depth - 2
            if depth == 0 then found := some j
            else if depth < 0 then ok := false
            else j := j + 1
          | .ident _ | .intLit .. | .comma | .question | .amp | .kw .mut | .dot | .colon
          | .plus | .lparen | .rparen | .arrow => j := j + 1
          | _ => ok := false
        if let some e := found then
          for m in [k:e + 1] do
            match tokAt m with
            | .lt => r := r.set! toks[m]! .genOpen
            | .gt | .shr => r := r.set! toks[m]! .genClose
            | _ => pure ()
          k := e + 1
          continue
    k := k + 1
  -- package imports: `.{ .. }` and `.*` (SPEC-v3 §8.1)
  for q in [1:toks.size] do
    if tokAt (q - 1) == .dot then
      if tokAt q == .star then r := r.set! toks[q]! .importStar
      else if tokAt q == .lbrace then
        r := r.set! toks[q]! .importOpen
        let mut j := q + 1
        while j < toks.size && tokAt j != .rbrace do j := j + 1
        if j < toks.size then r := r.set! toks[j]! .importClose
  -- the `(` of each `)`: the `)` that closes `if (..)`, `while (..)`, `for (..)` or `when (..)`
  -- ends no value, so a `!` after it is the prefix `!` (`if (c) !x`)
  let mut openOf : Std.HashMap Nat Nat := {}
  let mut stack : List Nat := []
  for q in [0:toks.size] do
    match tokAt q with
    | .lparen => stack := q :: stack
    | .rparen =>
      match stack with
      | o :: rest => openOf := openOf.insert q o; stack := rest
      | [] => pure ()
    | _ => pure ()
  let closesCond (q : Nat) : Bool := match openOf[q]? with
    | some o => o > 0 && (match tokAt (o - 1) with
      | .kw .if | .kw .while | .kw .for | .kw .when => true
      | _ => false)
    | none => false
  -- prefix operators and postfix `!!`
  for q in [0:toks.size] do
    let i := toks[q]!
    let t := tokAt q
    let firstOnLine := q == 0 || its[toks[q - 1]!]!.eline != its[i]!.sline
    let prevEnd : Bool :=
      if q == 0 || firstOnLine then false else
      match tokAt (q - 1), r[toks[q - 1]!]! with
      | _, .genClose => true
      | _, .postfixBang => true
      | .rparen, _ => !closesCond (q - 1)
      | .ident _, _ | .intLit .., _ | .floatLit .., _ | .bytesLit _, _ | .rbracket, _ | .rbrace, _
      | .kw .true, _ | .kw .false, _ | .kw .null, _ | .question, _ => true
      | _, _ => false
    match t with
    | .minus | .amp | .tilde => if !prevEnd then r := r.set! i .prefixOp
    -- `x !is T` is the negated `is`, not a postfix `!` on `x`: it keeps its space
    | .bang =>
      let notIs := q + 1 < toks.size && tokAt (q + 1) == .kw .is
      r := r.set! i (if prevEnd && !notIs then .postfixBang else .prefixOp)
    | _ => pure ()
  return r

/-! ## Spacing -/

/-- Is there a space between token items `a` and `b` (adjacent on one output line)? -/
def space (a b : Item) (ra rb : Role) : Bool :=
  if a.kind != .tok || b.kind != .tok then b.spBefore || a.kind == .lineComment else
  let ta := a.tok
  let tb := b.tok
  if tb == .comma || tb == .semi || tb == .rparen || tb == .rbracket then false
  else if ta == .comma || ta == .semi then true
  else if ta == .lparen || ta == .lbracket then false
  else if ta == .dot || tb == .dot || ta == .questionDot || tb == .questionDot then false
  else if tb == .question then false
  else if tb == .colon then false
  else if ta == .colon then true
  else if ra == .importOpen || rb == .importClose then false
  else if ra == .prefixOp then false
  else if rb == .postfixBang then false
  else if ra == .genOpen then false
  else if rb == .genClose then false
  else if rb == .genOpen then ta matches .kw _
  else if ra == .genClose then
    !(tb == .lparen || tb == .gt || tb == .shr || tb == .lbracket)
  else if tb == .lparen then
    match ta with
    | .ident n => spacedIdents.contains n
    | .rparen | .rbracket | .question => false
    | .attr _ _ => false
    | _ => !(ra == .postfixBang)
  else if tb == .lbracket then
    match ta with
    | .ident _ | .rparen | .rbracket | .question => false
    | _ => !(ra == .postfixBang)
  else if ta == .lbrace then tb != .rbrace
  else true

/-! ## Lines and indentation -/

/-- One source line: the items that start on it (an item that spans lines ends it). -/
structure SrcLine where
  items : Array Nat
  /-- Blank line(s) before it in the source. -/
  blankBefore : Bool
  deriving Inhabited

def groupLines (its : Array Item) : Array SrcLine := Id.run do
  let mut out : Array SrcLine := #[]
  let mut cur : Array Nat := #[]
  let mut curEnd := 0
  let mut blank := false
  for i in [0:its.size] do
    let it := its[i]!
    if cur.isEmpty then
      cur := #[i]
    else if it.sline == curEnd then
      cur := cur.push i
    else
      out := out.push { items := cur, blankBefore := blank }
      blank := it.sline > curEnd + 1
      cur := #[i]
    curEnd := it.eline
  if !cur.isEmpty then out := out.push { items := cur, blankBefore := blank }
  return out

/-- Does a line whose last token is `t` continue on the next line? -/
def endsOpen (t : Tok) : Bool :=
  isBinaryOpTok t || t == .kw .else || t == .colon || t == .kw .in || t == .kw .is

/-- Does a line starting with `t` continue the previous line? -/
def startsCont (t : Tok) : Bool :=
  match t with
  | .dot | .questionDot | .elvis | .andAnd | .orOr | .plusWrap | .starWrap | .minusWrap
  | .pipe | .caret | .plus | .star | .slash | .percent | .shl | .eqEq | .bangEq | .le
  | .ge | .assign | .arrow | .colon => true
  | .ident "requires" | .ident "ensures" | .ident "decreases" | .ident "models" => true
  | _ => false

/-- The rendered output: lines of text. -/
structure Out where
  lines : Array String := #[]

/-- Shift the continuation lines of a multi-line item by `delta` columns. -/
def shiftLines (text : String) (delta : Int) : String :=
  let ls := text.splitOn "\n"
  match ls with
  | [] => text
  | first :: rest =>
    let rest := rest.map fun l =>
      let cs := l.toList
      if cs.all (fun c => c == ' ' || c == '\t' || c == '\r') then "" else
      if delta ≥ 0 then String.ofList (List.replicate delta.toNat ' ' ++ cs)
      else
        let n := (cs.takeWhile (fun c => c == ' ' || c == '\t')).length
        String.ofList (cs.drop (min n (-delta).toNat))
    "\n".intercalate (first :: rest.map fun l =>
      String.ofList (l.toList.reverse.dropWhile (fun c => c == ' ' || c == '\t' || c == '\r')).reverse)

/-- Width of the first line of a text. -/
def firstWidth (s : String) : Nat := ((s.splitOn "\n").headD "").length

/-- Render `items` (indices) at `indent` as one line (several when an item spans lines).
`tail` is a trailing line comment. -/
def renderLine (its : Array Item) (rs : Array Role) (indent : Nat) (idx : Array Nat) :
    String := Id.run do
  let mut s := String.ofList (List.replicate indent ' ')
  let mut col := indent
  let mut prev : Option Nat := none
  for i in idx do
    let it := its[i]!
    if let some p := prev then
      if it.kind == .lineComment then
        -- trailing comment: keep its column, or one space right of the code
        let target := max it.scol (col + 1)
        s := s ++ String.ofList (List.replicate (target - col) ' ')
        col := target
      else if space its[p]! it rs[p]! rs[i]! then
        s := s.push ' '
        col := col + 1
    let text :=
      if it.sline != it.eline then shiftLines it.text ((col : Int) - it.scol) else it.text
    s := s ++ text
    col := col + firstWidth text
    if it.sline != it.eline then
      col := ((text.splitOn "\n").getLast?.getD "").length
    prev := some i
  return s

/-- Precedence class of a token after which a long line may break (lower breaks first), or
none. `-`, `&`, `<`, `>`, `>>` are never used: they may be prefix or generic brackets. -/
def breakPrec : Tok → Option Nat
  | .assign | .plusEq | .minusEq | .starEq | .slashEq | .percentEq | .plusWrapEq
  | .minusWrapEq | .starWrapEq | .ampEq | .pipeEq | .caretEq | .shlEq | .shrEq => some 0
  | .elvis => some 1
  | .orOr => some 2
  | .andAnd => some 3
  | .eqEq | .bangEq => some 4
  | .le | .ge => some 5
  | .pipe => some 6
  | .caret => some 7
  | .shl => some 9
  | .plus | .plusWrap | .minusWrap => some 10
  | .star | .starWrap | .slash | .percent => some 11
  | _ => none

/-- May the formatter add a line break after this token outside parentheses? (The parser
ignores a newline after a binary operator or `=`.) -/
def breakableAfter (t : Tok) : Bool := (breakPrec t).isSome

/-- Split an over-wide line in parts (each is then indented and, if still too wide, split
again like any line), or `none`. `indent` is the line's indentation, `cont` the indentation
of a continuation line of the same statement (used to judge whether the parts fit).
In order: after the first top-level `=` (or the operator of lowest precedence) when both
parts then fit; at the top-level commas of the widest bracket group that has some (one
argument per line, the closing bracket on its own line); at `=` / an operator anyway. -/
def splitLine (its : Array Item) (rs : Array Role) (indent cont : Nat)
    (idx : Array Nat) : Option (Array (Array Nat)) :=
  let codeW (ind : Nat) (ix : Array Nat) : Nat :=
    firstWidth (renderLine its rs ind (ix.filter (fun i => its[i]!.kind != .lineComment)))
  let text := renderLine its rs indent idx
  if codeW indent idx ≤ width || text.contains '\n' then none else
  let n := idx.size
  let isTokAt (j : Nat) : Bool := its[idx[j]!]!.kind == .tok
  let tokAt (j : Nat) : Tok := its[idx[j]!]!.tok
  -- depth before each item: brackets opened earlier on this line and still open
  -- (a closing bracket of an earlier line does not count)
  let depths : Array Int := Id.run do
    let mut d : Int := 0
    let mut out := #[]
    for j in [0:n] do
      out := out.push d
      if isTokAt j then
        let r := rs[idx[j]!]!
        if isOpener (tokAt j) || r == .genOpen then d := d + 1
        else if isCloser (tokAt j) then d := max 0 (d - 1)
        else if r == .genClose then d := max 0 (d - (if tokAt j == .shr then 2 else 1))
    return out
  let hasComment := idx.any (fun i => its[i]!.kind == .blockComment)
  -- operator break points: top level, role plain, not the last item
  let ops : Array (Nat × Nat) := Id.run do
    let mut out := #[]
    for j in [0:n] do
      if j + 1 < n && isTokAt j && depths[j]! ≤ 0 && rs[idx[j]!]! == .plain then
        if let some p := breakPrec (tokAt j) then out := out.push (j, p)
    return out
  let splitAt (j : Nat) : Option (Array (Array Nat)) :=
    some #[idx.extract 0 (j + 1), idx.extract (j + 1) n]
  let fitsAt (j : Nat) : Bool :=
    codeW indent (idx.extract 0 (j + 1)) ≤ width && codeW cont (idx.extract (j + 1) n) ≤ width
  -- an operator break where both parts fit: the lowest class that has one (`=` first),
  -- its last fitting place; without `needFit`, the first `=` or lowest-class operator
  let opChoice (needFit : Bool) : Option Nat := Id.run do
    if hasComment then return none
    let classes := (ops.map (·.2)).toList.eraseDups.mergeSort (· ≤ ·)
    if needFit then
      for p in classes do
        let cands := (ops.filter (·.2 == p)).map (·.1)
        let cands := if p == 0 then cands.extract 0 1 else cands
        if let some j := (cands.filter fitsAt).back? then return some j
      return none
    else
      match classes.head? with
      | some p => return ((ops.filter (·.2 == p)).map (·.1))[0]?
      | none => return none
  -- the widest bracket group (opened and closed on this line) with a top-level comma
  let group : Option (Nat × Nat × Array Nat) := Id.run do
    if hasComment then return none
    let mut best : Option (Nat × Nat × Array Nat) := none
    for o in [0:n] do
      if isTokAt o && (tokAt o == .lparen || tokAt o == .lbracket) then
        let mut d := 0
        let mut commas := #[]
        let mut close : Option Nat := none
        let mut j := o + 1
        while close.isNone && j < n do
          if isTokAt j then
            let t := tokAt j
            let r := rs[idx[j]!]!
            if isOpener t || r == .genOpen then d := d + 1
            else if isCloser t then
              if d == 0 then close := some j else d := d - 1
            else if r == .genClose then d := d - (if t == .shr then 2 else 1)
            else if t == .comma && d == 0 then commas := commas.push j
          j := j + 1
        if let some c := close then
          if !commas.isEmpty then
            match best with
            | some (o', c', _) => if c - o > c' - o' then best := some (o, c, commas)
            | none => best := some (o, c, commas)
    return best
  match opChoice true with
  | some j => splitAt j
  | none =>
  match group with
  | some (o, c, commas) =>
    let head := idx.extract 0 (o + 1)
    let starts := #[o + 1] ++ commas.map (· + 1)
    let ends := commas.map (· + 1) ++ #[c]
    let args := ((starts.zip ends).map fun (a, b) => idx.extract a b).filter (!·.isEmpty)
    let tail := idx.extract c n
    some (#[head] ++ args ++ #[tail])
  | none =>
    match opChoice false with
    | some j => splitAt j
    | none => none

/-- One entry of the bracket stack. -/
structure Open where
  tok : Tok
  /-- Indentation of the lines inside is `lineIndent + 2`; a line that starts with the
  closing bracket gets `lineIndent`. -/
  lineIndent : Nat
  /-- The `(` of an `if`/`for`/`while`/`when` header. -/
  header : Bool := false

def headerKw : Tok → Bool
  | .kw .if | .kw .for | .kw .while | .kw .when | .ident "decreases" => true
  | _ => false

/-- Is `line` a textual import line `import "path"` (optionally followed by a `//` comment),
which the driver removes before lexing (`Driver.importOf`)? -/
def isImportLine (line : String) : Bool :=
  let cs := line.toList.dropWhile (fun c => c == ' ' || c == '\t')
  cs.take 8 == "import \"".toList &&
    (match (String.ofList (cs.drop 8)).splitOn "\"" with
     | path :: rest :: [] =>
       let tail := (rest.toList.dropWhile (fun c => c == ' ' || c == '\t' || c == '\r'))
       path != "" && (tail.isEmpty || tail.take 2 == ['/', '/'])
     | _ => false)

/-- Marker that hides an import line from the lexer as a comment. -/
def importMark : String := "//\u0001"

/-- Import lines become marked comments (kept at column 0 and restored afterwards). -/
def hideImports (src : String) : String :=
  "\n".intercalate ((src.splitOn "\n").map fun l =>
    if isImportLine l then
      importMark ++ String.ofList (l.toList.dropWhile (fun c => c == ' ' || c == '\t'))
    else l)

def restoreImports (out : String) : String :=
  "\n".intercalate ((out.splitOn "\n").map fun l =>
    let cs := l.toList.dropWhile (· == ' ')
    if cs.take 3 == importMark.toList then String.ofList (cs.drop 3) else l)

/-- Format a source text. Fails if the source does not lex. -/
def formatRaw (src : String) : Except String String := do
  let its ← items (hideImports src)
  let rs := roles its
  let lines := groupLines its
  let mut out : Array String := #[]
  let mut stack : Array Open := #[]
  -- about the previous code line: its last token, whether it closed a statement header,
  -- its indentation, first token, and the indentation of the statement it belongs to
  let mut prevLast : Option Tok := none
  let mut prevHeaderClose := false
  let mut lastEnsures : Option Nat := none
  let mut stmtIndent := 0
  let mut queue : List SrcLine := lines.toList
  while !queue.isEmpty do
    let ln := queue.head!
    queue := queue.tail
    let idx := ln.items
    let toks := idx.filter (fun i => its[i]!.kind == .tok)
    let base := match stack.back? with
      | some o => o.lineIndent + 2
      | none => 0
    let first? := toks[0]?.map (fun i => its[i]!.tok)
    let mut wrapped := false
    let indent : Nat :=
      match first? with
      | none => base  -- a comment-only line
      | some ft =>
        if isCloser ft then
          match stack.back? with
          | some o => o.lineIndent
          | none => 0
        else
          let cont :=
            (match prevLast with
             | some pl => endsOpen pl || prevHeaderClose
             | none => false) || startsCont ft
          if ft == .lbrace && prevHeaderClose then base
          else match ft with
            | .proofText _ =>
              match lastEnsures with
              | some e => e + 2
              | none => base + 2
            | _ => if cont then base + 2 else base
    if let some ft := first? then
      -- a new statement starts on a line that is neither inside `(`/`[` nor a continuation
      let inParens := match stack.back? with
        | some o => o.tok != .lbrace
        | none => false
      wrapped := isCloser ft || inParens
      -- a line that starts with a closing bracket is back on the line of its opener
      if (!wrapped && indent == base) || isCloser ft then stmtIndent := indent
      -- the `proof by` of an `ensures` clause is indented under it
      if ft == .ident "ensures" then lastEnsures := some indent
      else if !wrapped && indent == base && !(ft matches .proofText _) then lastEnsures := none
    -- render, breaking an over-wide line
    -- an over-wide line is split; its parts are formatted like lines of their own
    if let some parts := splitLine its rs indent (base + 2) idx then
      let parts := parts.filter (!·.isEmpty)
      if parts.size > 1 then
        queue := (parts.toList.zipIdx.map fun (p, k) =>
          ({ items := p, blankBefore := ln.blankBefore && k == 0 } : SrcLine)) ++ queue
        continue
    if ln.blankBefore && !out.isEmpty then out := out.push ""
    out := out.push (renderLine its rs indent idx)
    -- update the bracket stack: `(`/`[` indent from their line, `{` from its statement
    if !toks.isEmpty then
      let mut prevTok : Option Tok := none
      let mut closedHeader := false
      for i in toks do
        let t := its[i]!.tok
        closedHeader := false
        if isOpener t then
          let hdr := t == .lparen && (prevTok.map headerKw).getD false
          -- a `{` on a line that wraps a parameter list belongs to the statement's line
          let li := if t == .lbrace && wrapped then stmtIndent else indent
          stack := stack.push { tok := t, lineIndent := li, header := hdr }
        else if isCloser t then
          if let some o := stack.back? then
            closedHeader := o.header && t == .rparen
          stack := stack.pop
        prevTok := some t
      -- the `*` of `import a.b.*` ends a line like a name, not like an operator
      -- a line ending in `*` of an import or the `>` of a type (`: Result<U8, E>`) is not
      -- open: neither is a binary operator there
      prevLast := toks.back?.map (fun i =>
        if rs[i]! == .importStar then .ident "*"
        else if rs[i]! == .genClose then .ident ">" else its[i]!.tok)
      prevHeaderClose := closedHeader
  let body := restoreImports ("\n".intercalate out.toList)
  return if body.isEmpty then "" else body ++ "\n"

/-! ## Safety check -/

/-- Tokens without newlines, and the set of token indices followed by a newline. -/
def tokShape (src : String) : Except String (Array Tok × Array Bool) := do
  let toks ← Lexer.tokenize src (privateForms := true)
  let mut ts : Array Tok := #[]
  let mut nlAfter : Array Bool := #[]
  for t in toks do
    if t.tok == .eof then break
    if t.tok == .newline then
      if nlAfter.size > 0 then nlAfter := nlAfter.set! (nlAfter.size - 1) true
    else
      -- the code pieces of `"..${e}.."` carry where they start, which a line break before the
      -- string moves (as it moves every token): compare their text only
      let tok := match t.tok with
        | .strLit texts codes => .strLit texts (codes.map fun (c, _, _) => (c, 0, 0))
        | tok => tok
      ts := ts.push tok
      nlAfter := nlAfter.push false
  return (ts, nlAfter)

/-- For each token: is the innermost open bracket after it `(` or `[`? -/
def insideParens (ts : Array Tok) : Array Bool := Id.run do
  let mut st : Array Tok := #[]
  let mut out := #[]
  for t in ts do
    if isOpener t then st := st.push t
    else if isCloser t then st := st.pop
    out := out.push (match st.back? with
      | some .lparen | some .lbracket => true
      | _ => false)
  return out

/-- `formatRaw`, checked: same tokens, and every line break the output adds is inside
`(...)`/`[...]`, where the parser ignores it; no line break is removed. -/
def format (src : String) : Except String String := do
  let out ← formatRaw src
  let (t1, n1) ← tokShape (hideImports src)
  let (t2, n2) ← (tokShape (hideImports out)).mapError (s!"internal error: fmt output does not lex: " ++ ·)
  if t1 != t2 then throw "internal error: fmt changed the tokens"
  let inside := insideParens t1
  for k in [0:n1.size] do
    if n1[k]! && !n2[k]! then throw s!"internal error: fmt removed a line break (token {k})"
    if n2[k]! && !n1[k]! && !inside[k]! && !breakableAfter t1[k]! && k + 1 < n1.size then
      throw s!"internal error: fmt added a line break outside parentheses (token {k})"
  return out

end Clever.Fmt
