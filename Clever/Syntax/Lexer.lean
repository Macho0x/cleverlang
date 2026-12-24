import Std.Data.HashMap
import Clever.Syntax.Token

/-!
# Clever.Syntax.Lexer — source text → tokens

Owner: lexer/parser component. Contract: the lexing rules documented on `Clever.Syntax.Tok`.

Implementation notes (refinements of the contract):
* Columns count Unicode code points; a tab counts as one column. `\r` is ordinary whitespace,
  so CRLF files lex like LF files.
* No two `newline` tokens are ever adjacent: line breaks separated only by whitespace and
  comments collapse into one token (positioned at the first line break).
* Integer literal: the maximal run of `[0-9A-Za-z_]` starting at a digit is one literal. It is
  split into an optional base prefix (`0x`/`0X`, `0b`/`0B`), digits (with `_` only *between*
  digits) and a suffix that must be exactly `u8 .. u128` or `i8 .. i128`. Anything else is an error
  ("invalid digit", "invalid suffix", ...). So `0xFFu8` is fine but `12abc` is rejected.
* Law proofs: `proof` followed (on the same line) by the word `by` is lexed as `Tok.proofText`
  (and `exists` followed by `by`, SPEC-v3 §4.7: the payload then starts with `existsMark`)
  only while inside a `law` declaration, i.e. after the keyword `law` and before the next
  `const`/`data`/`fun`/`export`/`extern`/`law` keyword, or after the word `ensures` (a
  contract clause of a function, v1 §6) until the proof text it enables has been read. The payload is the rest of the line
  after `by`, plus the following lines indented strictly more than the line containing
  `proof`. The continuation lines are dedented by their common minimum indentation, trailing
  whitespace on every line is dropped, interior blank lines are kept (as empty lines) and the
  whole payload is trimmed. The text is otherwise verbatim (comments are not stripped: it is
  Lean text). The token's `pos` is the position of `proof`.
-/

namespace Clever.Syntax.Lexer

/-- Lexer state: the source as an array of code points and the current location. -/
structure LState where
  src   : Array Char
  i     : Nat := 0
  line  : Nat := 1
  col   : Nat := 1
  toks  : Array Token := #[]
  /-- Inside a `law` declaration (so `proof by` starts a proof text). -/
  inLaw : Bool := false
  /-- After the word `invariant` (a loop invariant, SPEC-v3 §9.7): `proof` alone at the end of
  a line starts a block of `start by` / `step by` proofs (`invariantBlockMark`). -/
  inInv : Bool := false
  /-- The errors so far: the lexer skips past a bad character or the rest of the line of a
  malformed literal and goes on, so one run reports them all (SPEC-v3 §7.10). -/
  errs  : Array String := #[]
  /-- Take the private forms of the compiler's sys unit (`@sys_global`, `@syscall`, ..) as
  attributes: for the formatter, which prints them and compiles nothing. -/
  privateForms : Bool := false

namespace LState

@[inline] def peek (s : LState) (k : Nat := 0) : Option Char := s.src[s.i + k]?

@[inline] def pos (s : LState) : Pos := ⟨s.line, s.col⟩

/-- Consume one character, tracking line and column. -/
@[inline] def adv (s : LState) : LState :=
  match s.src[s.i]? with
  | some '\n' => { s with i := s.i + 1, line := s.line + 1, col := 1 }
  | some _ => { s with i := s.i + 1, col := s.col + 1 }
  | none => s

/-- Consume `n` characters. -/
def advN (s : LState) : Nat → LState
  | 0 => s
  | n + 1 => (s.adv).advN n

/-- Consume characters until index `j` (exclusive). -/
partial def advTo (s : LState) (j : Nat) : LState :=
  if s.i < j && s.i < s.src.size then (s.adv).advTo j else s

/-- Append a token that started at `p` and ends at the current position.

The token array is taken out of `s` before the push so that it has one reference and
`Array.push` appends in place. Written as `{ s with toks := s.toks.push { .., stop := s.pos } }`,
`s` is still alive at the push, the array is shared, and every push copies it: lexing was
quadratic in the token count (about 3 s for a 4 KB prelude file). -/
def push (s : LState) (t : Tok) (p : Pos) : LState :=
  let stop := s.pos
  let toks := s.toks
  let s := { s with toks := #[] }
  { s with toks := toks.push { tok := t, pos := p, stop } }

def lastIsNewline (s : LState) : Bool :=
  match s.toks.back? with
  | some t => t.tok == .newline
  | none => false

/-- Emit a newline token at `p` (stop = `stopP`) unless the previous token is a newline. -/
def pushNewline (s : LState) (p stopP : Pos) : LState :=
  if s.lastIsNewline then s
  else
    -- the array is taken out of `s` first, as in `push`
    let toks := s.toks
    let s := { s with toks := #[] }
    { s with toks := toks.push { tok := .newline, pos := p, stop := stopP } }

end LState

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'
def isHSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

def hexVal? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Index one past the end of the identifier-character run starting at `j`. -/
partial def wordEnd (src : Array Char) (j : Nat) : Nat :=
  match src[j]? with
  | some c => if isIdentChar c then wordEnd src (j + 1) else j
  | none => j

def suffixOf? : String → Option IntSuffix
  | "u8" => some .u8 | "u16" => some .u16 | "u32" => some .u32 | "u64" => some .u64
  | "u128" => some .u128
  | "i8" => some .i8 | "i16" => some .i16 | "i32" => some .i32 | "i64" => some .i64
  | "i128" => some .i128 | _ => none

/-- Decode an integer literal's text (the whole `[0-9A-Za-z_]` run). -/
def decodeInt (p : Pos) (text : String) : Except String (Nat × Option IntSuffix) := do
  let cs := text.toList
  let (base, body, prefixStr) : Nat × List Char × String :=
    match cs with
    | '0' :: 'x' :: r => (16, r, "0x") | '0' :: 'X' :: r => (16, r, "0X")
    | '0' :: 'b' :: r => (2, r, "0b") | '0' :: 'B' :: r => (2, r, "0B")
    | r => (10, r, "")
  -- digit run: hex digits for base 16, decimal digits otherwise (binary is validated below
  -- so `0b102` reports a bad digit instead of a bad suffix)
  let isRunChar (c : Char) : Bool :=
    c == '_' || (if base == 16 then (hexVal? c).isSome else c.isDigit)
  let digits := body.takeWhile isRunChar
  let rest := String.ofList (body.drop digits.length)
  if digits.all (· == '_') then
    Pos.throwAt p s!"expected digits after `{prefixStr}` in integer literal `{text}`"
  if digits.head? == some '_' || digits.getLast? == some '_' then
    Pos.throwAt p s!"`_` in integer literal `{text}` must be between digits"
  let mut v := 0
  for c in digits do
    if c != '_' then
      let d := (hexVal? c).getD 0
      if d ≥ base then
        Pos.throwAt p s!"invalid digit `{c}` in binary literal `{text}`"
      v := v * base + d
  if rest.isEmpty then return (v, none)
  match suffixOf? rest with
  | some suf => return (v, some suf)
  | none =>
    Pos.throwAt p
      s!"invalid suffix `{rest}` on integer literal `{text}` (expected u8 .. u128 or i8 .. i128)"

def sliceStr (src : Array Char) (a b : Nat) : String :=
  String.ofList (src.extract a b).toList

/-- A float literal at `i` (a decimal digit), SPEC-v3 §5.7: digits, optionally `.` and
digits, optionally `e`/`E`, a sign and digits, optionally the suffix `f32`/`f64`; at least
one of the three. Returns the end index, `mant`, `exp10` and the suffix width; `none` if the
text there is not a float literal (an integer, `1..n`, `t.0`). -/
def floatAt? (src : Array Char) (i : Nat) : Option (Except String (Nat × Nat × Int × Option Nat)) :=
  let digitsFrom (k : Nat) : Nat × List Char := Id.run do
    let mut k := k
    let mut ds : List Char := []
    while k < src.size && ((src[k]!).isDigit || src[k]! == '_') do
      ds := ds ++ [src[k]!]
      k := k + 1
    (k, ds)
  -- `0x..`, `0b..` are integers
  if src[i]? == some '0' && (src[i + 1]? == some 'x' || src[i + 1]? == some 'X' ||
      src[i + 1]? == some 'b' || src[i + 1]? == some 'B') then none else
  let (k, intDs) := digitsFrom i
  let (k, fracDs, dot) :=
    if src[k]? == some '.' && ((src[k + 1]?).map Char.isDigit).getD false then
      let (k', ds) := digitsFrom (k + 1); (k', ds, true)
    else (k, [], false)
  let expStart := k
  let (k, expDs, expNeg, hasExp) :=
    if src[k]? == some 'e' || src[k]? == some 'E' then
      let (k1, neg) := if src[k + 1]? == some '-' then (k + 2, true)
        else if src[k + 1]? == some '+' then (k + 2, false) else (k + 1, false)
      if ((src[k1]?).map Char.isDigit).getD false then
        let (k2, ds) := digitsFrom k1; (k2, ds, neg, true)
      else (expStart, [], false, false)
    else (k, [], false, false)
  let sufEnd := wordEnd src k
  let suf := String.ofList (src.extract k sufEnd).toList
  let bits : Option Nat := if suf == "f32" then some 32 else if suf == "f64" then some 64 else none
  if !dot && !hasExp && bits.isNone then none else
  some <| do
    if !suf.isEmpty && bits.isNone then
      throw s!"invalid suffix `{suf}` on float literal (expected f32 or f64)"
    let bad (ds : List Char) := ds.head? == some '_' || ds.getLast? == some '_'
    if bad intDs || bad fracDs || bad expDs then throw "`_` in a float literal must be between digits"
    let num (ds : List Char) : Nat := ds.foldl (fun v c => if c == '_' then v else v * 10 + (c.toNat - '0'.toNat)) 0
    let fracN := (fracDs.filter (· != '_')).length
    let mant := num (intDs ++ fracDs)
    let e : Int := (if expNeg then -(num expDs : Int) else num expDs) - fracN
    return (sufEnd, mant, e, bits)

/-- Lex an integer literal starting at the current position (a digit). -/
def lexNumber (s : LState) : Except String LState := do
  let p := s.pos
  -- a float literal, unless the digit follows a `.` (`t.0.1` is two tuple fields)
  let afterDot := match s.toks.back? with
    | some t => t.tok == .dot
    | none => false
  if !afterDot then
    if let some r := floatAt? s.src s.i then
      match r with
      | .error e => Pos.throwAt p e
      | .ok (j, mant, e, bits) =>
        let text := sliceStr s.src s.i j
        return (s.advTo j).push (.floatLit mant e bits text) p
  let j := wordEnd s.src s.i
  let text := sliceStr s.src s.i j
  let (v, suf) ← decodeInt p text
  let s := s.advTo j
  return s.push (.intLit v suf text) p

/-- Index of the first character of the line containing index `k`. -/
partial def lineStart (src : Array Char) (k : Nat) : Nat :=
  if k == 0 then 0 else
  match src[k - 1]? with
  | some '\n' => k
  | _ => lineStart src (k - 1)

/-- Number of spaces/tabs starting at index `k`. -/
partial def countIndent (src : Array Char) (k n : Nat) : Nat :=
  match src[k]? with
  | some c => if c == ' ' || c == '\t' then countIndent src (k + 1) (n + 1) else n
  | none => n

/-- Index of the next `\n` at or after `j` (or the end of the source). -/
partial def lineEnd (src : Array Char) (j : Nat) : Nat :=
  match src[j]? with
  | some '\n' => j
  | some _ => lineEnd src (j + 1)
  | none => j

/-- Leading spaces/tabs of a line. -/
def indentOf (l : String) : Nat :=
  (l.toList.takeWhile (fun c => c == ' ' || c == '\t')).length

def isBlank (l : String) : Bool := l.toList.all (fun c => c == ' ' || c == '\t' || c == '\r')

def rtrim (l : String) : String :=
  String.ofList (l.toList.reverse.dropWhile Char.isWhitespace).reverse

def trimStr (l : String) : String :=
  rtrim (String.ofList (l.toList.dropWhile Char.isWhitespace))

/-- Collect the continuation lines of a proof block. `k` is the index of the `\n` ending
the current line. `acc`: included lines (reversed). `pend`: blank lines seen since the last
included line (reversed). `endIdx`: index where lexing resumes (the `\n` ending the last
included line). -/
partial def proofBlock (src : Array Char) (base : Nat) (k : Nat) (acc pend : List String)
    (endIdx : Nat) : List String × Nat :=
  if k ≥ src.size then (acc.reverse, endIdx) else
  let a := k + 1
  let e := lineEnd src a
  let l := sliceStr src a e
  if isBlank l then proofBlock src base e acc ("" :: pend) endIdx
  else if indentOf l > base then proofBlock src base e (l :: (pend ++ acc)) [] e
  else (acc.reverse, endIdx)

/-- Skip spaces and tabs starting at `k`. -/
partial def skipH (src : Array Char) (k : Nat) : Nat :=
  match src[k]? with
  | some c => if c == ' ' || c == '\t' then skipH src (k + 1) else k
  | none => k

/-- If the identifier `proof` at index `i` is followed on the same line by the word `by`,
return the index just past `by`. -/
def proofByEnd? (src : Array Char) (i : Nat) (len : Nat := 5) : Option Nat :=
  let k := skipH src (i + len)
  if k == i + len then none  -- need whitespace between `proof` and `by`
  else if src[k]? == some 'b' && src[k + 1]? == some 'y' &&
      !((src[k + 2]?).map isIdentChar).getD false then
    some (k + 2)
  else none

/-- Lex a `proof by ...` block starting at the identifier `proof` (index `s.i`). -/
def lexProof (s : LState) (afterBy : Nat) : LState :=
  let p := s.pos
  let src := s.src
  let base := countIndent src (lineStart src s.i) 0
  let e := lineEnd src afterBy
  let first := trimStr (sliceStr src afterBy e)
  let (cont, endIdx) := proofBlock src base e [] [] e
  let minInd := (cont.filter (!isBlank ·)).foldl (fun m l => min m (indentOf l)) 1000000000
  let cont := cont.map fun l => rtrim (String.ofList (l.toList.drop minInd))
  let lines := (if first.isEmpty then [] else [first]) ++ cont
  let text := trimStr ("\n".intercalate lines)
  let s := s.advTo endIdx
  { s.push (.proofText text) p with inLaw := false }

/-- The start of the payload of a loop invariant's `proof` block (`start by ..` / `step by ..`
lines, SPEC-v3 §9.7). -/
def invariantBlockMark : String := "\x00invariant "

/-- Lex a `proof` block of a loop invariant: `proof` alone at the end of its line, then the
lines indented more (as `lexProof`, the payload marked with `invariantBlockMark`). -/
def lexInvBlock (s : LState) (afterProof : Nat) : LState :=
  let s' := lexProof s afterProof
  match s'.toks.back? with
  | some t@{ tok := .proofText txt, .. } =>
    { s' with toks := s'.toks.pop.push { t with tok := .proofText (invariantBlockMark ++ txt) },
              inInv := false }
  | _ => { s' with inInv := false }

/-- The start of the payload of an `exists by` proof text (SPEC-v3 §4.7). -/
def existsMark : String := "\x00exists "

/-- Lex an identifier or keyword. -/
def lexWord (s : LState) : LState :=
  let p := s.pos
  let j := wordEnd s.src s.i
  let w := sliceStr s.src s.i j
  if w == "proof" && s.inLaw then
    match proofByEnd? s.src s.i with
    | some k => { lexProof s k with inInv := false }
    | none =>
      -- `proof` alone at the end of the line, after `invariant`: a block of proofs
      if s.inInv && isBlank (sliceStr s.src j (lineEnd s.src j)) then lexInvBlock s j
      else (s.advTo j).push (.ident w) p
  -- SPEC-v3 §4.7: `ensures P exists by <tactics>` on a `pure extern`: the word `exists`,
  -- then the tactic text as a proof token
  else if w == "exists" && s.inLaw then
    match proofByEnd? s.src s.i 6 with
    | some k =>
      let s' := lexProof s k
      -- one token, so that the formatter keeps the block verbatim like `proof by`; the
      -- payload starts with `existsMark`, which no tactic text can
      match s'.toks.back? with
      | some t@{ tok := .proofText txt, .. } =>
        { s' with toks := s'.toks.pop.push { t with tok := .proofText (existsMark ++ txt) } }
      | _ => s'
    | none => (s.advTo j).push (.ident w) p
  else
    let s' := s.advTo j
    match Keyword.ofString? w with
    | some k =>
      let s' := s'.push (.kw k) p
      match k with
      | .law => { s' with inLaw := true }
      | .const | .data | .fun | .export | .extern => { s' with inLaw := false }
      | _ => s'
    -- `ensures` is a contextual keyword (v1 §6): its clause may carry a `proof by` block
    | none =>
      -- read `inLaw` before the push: `s'` must be dead when `push` runs, or the token
      -- array is shared and every identifier copies it (see `LState.push`)
      let inLaw := s'.inLaw || w == "ensures" || w == "invariant"
      let inInv := s'.inInv || w == "invariant"
      { s'.push (.ident w) p with inLaw, inInv }

/-- Lex a byte-string literal (SPEC-v3 §2.1) starting at its prefix letter (index `s.i`):
`b"text"` is the UTF-8 bytes of `text` with the escapes `\n \t \r \0 \\ \" \xHH`;
`x"0a0b"` is pairs of hex digits (`_` may separate them). On one line. -/
def lexBytes (s : LState) : Except String LState := do
  let p := s.pos
  let src := s.src
  let hex := src[s.i]? == some 'x'
  let mut k := s.i + 2
  let mut out : Array Nat := #[]
  let mut digits : List Nat := []
  repeat
    match src[k]? with
    | none | some '\n' => throw (p.errorAt "unterminated byte-string literal")
    | some '"' => break
    | some c =>
      if hex then
        if c == '_' then
          unless digits.isEmpty do throw (p.errorAt "`_` inside a byte of a hex literal")
        else
          match hexVal? c with
          | some d =>
            match digits with
            | [h] => out := out.push (h * 16 + d); digits := []
            | _ => digits := [d]
          | none => throw (p.errorAt s!"invalid hex digit `{c}` in `x\"..\"`")
        k := k + 1
      else if c == '\\' then
        match src[k + 1]? with
        | some 'n' => out := out.push 10; k := k + 2
        | some 't' => out := out.push 9; k := k + 2
        | some 'r' => out := out.push 13; k := k + 2
        | some '0' => out := out.push 0; k := k + 2
        | some '\\' => out := out.push 92; k := k + 2
        | some '"' => out := out.push 34; k := k + 2
        | some 'x' =>
          match (src[k + 2]?).bind hexVal?, (src[k + 3]?).bind hexVal? with
          | some a, some b => out := out.push (a * 16 + b); k := k + 4
          | _, _ => throw (p.errorAt "`\\x` needs two hex digits")
        | _ => throw (p.errorAt "unknown escape in a byte-string literal (\\n \\t \\r \\0 \\\\ \\\" \\xHH)")
      else
        out := out ++ (String.singleton c).toUTF8.toList.toArray.map (·.toNat)
        k := k + 1
  unless digits.isEmpty do throw (p.errorAt "a hex literal needs an even number of digits")
  pure ((s.advTo (k + 1)).push (.bytesLit out.toList) p)

/-- Lex a string literal (SPEC-v3 §2.1, §2.7) starting at its `"` (index `s.i`): text with
the escapes `\n \t \r \0 \\ \" \$ \xHH` (`\xHH` below 0x80, so the text stays UTF-8),
`$name` and `${expr}` templates (`expr` up to the matching `}`, without string literals of
its own). On one line. -/
def lexString (s : LState) : Except String LState := do
  let p := s.pos
  let src := s.src
  let mut k := s.i + 1
  let mut col := p.col + 1
  let mut cur : Array Nat := #[]
  let mut texts : Array (List Nat) := #[]
  let mut codes : Array (String × Nat × Nat) := #[]
  repeat
    match src[k]? with
    | none | some '\n' => throw (p.errorAt "unterminated string literal")
    | some '"' => break
    | some '\\' =>
      match src[k + 1]? with
      | some 'n' => cur := cur.push 10; k := k + 2; col := col + 2
      | some 't' => cur := cur.push 9; k := k + 2; col := col + 2
      | some 'r' => cur := cur.push 13; k := k + 2; col := col + 2
      | some '0' => cur := cur.push 0; k := k + 2; col := col + 2
      | some '\\' => cur := cur.push 92; k := k + 2; col := col + 2
      | some '"' => cur := cur.push 34; k := k + 2; col := col + 2
      | some '$' => cur := cur.push 36; k := k + 2; col := col + 2
      | some 'x' =>
        match (src[k + 2]?).bind hexVal?, (src[k + 3]?).bind hexVal? with
        | some a, some b =>
          if a * 16 + b ≥ 128 then
            throw (Pos.errorAt ⟨p.line, col⟩ "`\\x` in a string literal must be below 0x80 (a string is UTF-8; write the character itself)")
          cur := cur.push (a * 16 + b); k := k + 4; col := col + 4
        | _, _ => throw (Pos.errorAt ⟨p.line, col⟩ "`\\x` needs two hex digits")
      | _ => throw (Pos.errorAt ⟨p.line, col⟩ "unknown escape in a string literal (\\n \\t \\r \\0 \\\\ \\\" \\$ \\xHH)")
    | some '$' =>
      if src[k + 1]? == some '{' then
        -- `${expr}`: up to the matching `}`
        let start := k + 2
        let mut j := start
        let mut depth := 1
        repeat
          match src[j]? with
          | none | some '\n' => throw (Pos.errorAt ⟨p.line, col⟩ "unterminated `${` in a string literal")
          | some '"' => throw (Pos.errorAt ⟨p.line, col⟩ "a string literal inside `${..}` is not supported; bind it to a name first")
          | some '{' => depth := depth + 1; j := j + 1
          | some '}' =>
            depth := depth - 1
            if depth == 0 then break
            j := j + 1
          | some _ => j := j + 1
        let code := sliceStr src start j
        if code.trimAscii.isEmpty then throw (Pos.errorAt ⟨p.line, col⟩ "empty `${}` in a string literal")
        texts := texts.push cur.toList; cur := #[]
        codes := codes.push (code, p.line, col + 2)
        col := col + (j + 1 - k); k := j + 1
      else if ((src[k + 1]?).map isIdentStart).getD false then
        let j := wordEnd src (k + 1)
        texts := texts.push cur.toList; cur := #[]
        codes := codes.push (sliceStr src (k + 1) j, p.line, col + 1)
        col := col + (j - k); k := j
      else throw (Pos.errorAt ⟨p.line, col⟩ "`$` in a string literal starts a template (`$name`, `${expr}`); write `\\$` for a dollar sign")
    | some c =>
      cur := cur ++ (String.singleton c).toUTF8.toList.toArray.map (·.toNat)
      k := k + 1; col := col + 1
  texts := texts.push cur.toList
  pure ((s.advTo (k + 1)).push (.strLit texts.toList codes.toList) p)

/-- Lex an attribute `@name` or `@name("text")` starting at the `@` (index `s.i`). -/
def lexAttr (s : LState) : Except String LState :=
  let p := s.pos
  let src := s.src
  let a := s.i + 1
  if !((src[a]?).map isIdentStart).getD false then
    .error (p.errorAt "expected an attribute name after `@`")
  else
    let j := wordEnd src a
    let name := sliceStr src a j
    -- The compiler elaborates its private Linux forms before lexing. Reject
    -- them on all ordinary paths, including package sources and macro input.
    if !s.privateForms && ["sys_global", "sys_tls", "syscall", "entry", "repr"].contains name then
      .error (p.errorAt s!"`@{name}` is private to the compiler-embedded sys unit") else
    if name == "syscall" then .ok ((s.advTo j).push (.attr name none) p) else  -- `@syscall(id, a, ..)`
    -- `@limits(heap = 64 MiB)` (SPEC-v3 §2.1), `@budget(code = 200 KiB)` (§6.7): ordinary tokens
    if name == "limits" || name == "budget" || name == "sandbox" then .ok ((s.advTo j).push (.attr name none) p) else
    -- `@derive(Eq, Ord)` (SPEC-v3 §3.6): the argument is the text up to `)` on the line
    if (name == "derive" || name == "workgroup_size") && src[j]? == some '(' then
      let rec closeParen (k : Nat) (fuel : Nat) : Option Nat :=
        match fuel, src[k]? with
        | 0, _ | _, none | _, some '\n' => none
        | _ + 1, some ')' => some k
        | n + 1, some _ => closeParen (k + 1) n
      match closeParen (j + 1) src.size with
      | none => .error (p.errorAt s!"`@{name}(`: expected `)` on the same line")
      | some k => .ok ((s.advTo (k + 1)).push (.attr name (some (sliceStr src (j + 1) k))) p)
    else
    if src[j]? == some '(' then
      -- `@name(word)` (`@noabort(strict)`, SPEC-v3 §4.3) or `@name(digits)` (`@align(64)`)
      if ((src[j + 1]?).map fun c => isIdentStart c || c.isDigit).getD false then
        let k := wordEnd src (j + 1)
        if src[k]? == some ')' then .ok ((s.advTo (k + 1)).push (.attr name (some (sliceStr src (j + 1) k))) p)
        else .error (p.errorAt s!"`@{name}(`: expected `)` after the argument")
      else if src[j + 1]? != some '"' then .error (p.errorAt s!"`@{name}(`: expected a string literal")
      else
        let rec close (k : Nat) (fuel : Nat) : Option Nat :=
          match fuel, src[k]? with
          | 0, _ | _, none | _, some '\n' => none
          | _ + 1, some '"' => if src[k + 1]? == some ')' then some k else none
          | n + 1, some _ => close (k + 1) n
        match close (j + 2) src.size with
        | none => .error (p.errorAt s!"`@{name}(\"`: expected `\")` on the same line")
        | some k => .ok ((s.advTo (k + 2)).push (.attr name (some (sliceStr src (j + 2) k))) p)
    else .ok ((s.advTo j).push (.attr name none) p)

/-- Operators and punctuation, longest first. -/
def operators : List (String × Tok) :=
  [ ("+%=", .plusWrapEq), ("-%=", .minusWrapEq), ("*%=", .starWrapEq),
    ("<<=", .shlEq), (">>=", .shrEq),
    ("+%", .plusWrap), ("-%", .minusWrap), ("*%", .starWrap),
    ("+=", .plusEq), ("-=", .minusEq), ("*=", .starEq), ("/=", .slashEq), ("%=", .percentEq),
    ("&=", .ampEq), ("|=", .pipeEq), ("^=", .caretEq),
    ("<<", .shl), (">>", .shr), ("<=", .le), (">=", .ge), ("==", .eqEq), ("!=", .bangEq),
    ("&&", .andAnd), ("||", .orOr), ("->", .arrow),
    ("?.", .questionDot), ("?:", .elvis), ("?", .question),
    ("+", .plus), ("-", .minus), ("*", .star), ("/", .slash), ("%", .percent),
    ("&", .amp), ("|", .pipe), ("^", .caret), ("~", .tilde),
    ("<", .lt), (">", .gt), ("=", .assign), ("!", .bang),
    ("(", .lparen), (")", .rparen), ("{", .lbrace), ("}", .rbrace),
    ("[", .lbracket), ("]", .rbracket),
    (",", .comma), (":", .colon), (";", .semi), (".", .dot) ]

def matchesAt (src : Array Char) (i : Nat) (op : String) : Bool :=
  (op.toList.zipIdx).all fun (c, k) => src[i + k]? == some c

/-- `operators` with their characters unpacked once (the lexer tried every operator as a
fresh list at every operator character). -/
def opTable : Array (Array Char × Tok) := operators.toArray.map fun (op, t) => (op.toList.toArray, t)

/-- `opTable` by first character, each bucket in table order (`opAt?`). -/
def opByFirst : Std.HashMap Char (Array (Array Char × Tok)) :=
  opTable.foldl (fun m (cs, t) => match cs[0]? with
    | some c => m.insert c ((m.getD c #[]).push (cs, t))
    | none => m) {}

/-- Does `opTable` have an empty operator (it would match anywhere; `opAt?`)? -/
def opTableHasEmpty : Bool := opTable.any (·.1.isEmpty)

/-- `src[i:]` starts with `cs` (from `cs[k]` on; `k ≤ cs.size`). -/
def matchFrom (src cs : Array Char) (i k : Nat) : Bool :=
  if h : k < cs.size then src[i + k]? == some cs[k] && matchFrom src cs i (k + 1) else true
termination_by cs.size - k

/-- The longest operator at `i`: its length and token. The first entry of `opTable` that
matches; only the entries starting with `src[i]` are tried (a nonempty operator that starts
with another character does not match). -/
def opAt? (src : Array Char) (i : Nat) : Option (Nat × Tok) :=
  let slow : Unit → Option (Nat × Tok) := fun _ => opTable.findSome? fun (cs, t) =>
    if (List.range cs.size).all (fun k => src[i + k]? == cs[k]?) then some (cs.size, t) else none
  if opTableHasEmpty then slow () else
  match src[i]? with
  | none => none
  | some c => (opByFirst.getD c #[]).findSome? fun (cs, t) =>
      if matchFrom src cs i 1 then some (cs.size, t) else none

/-- Skip the body of a (nestable) block comment; `s` is just past an opening `/*`. -/
partial def skipBlockBody (p : Pos) (s : LState) (depth : Nat) (nl : Bool) :
    Except String (LState × Bool) :=
  match s.peek with
  | none => Pos.throwAt p "unterminated block comment"
  | some c =>
    if c == '*' && s.peek 1 == some '/' then
      if depth ≤ 1 then .ok (s.advN 2, nl) else skipBlockBody p (s.advN 2) (depth - 1) nl
    else if c == '/' && s.peek 1 == some '*' then skipBlockBody p (s.advN 2) (depth + 1) nl
    else skipBlockBody p s.adv depth (nl || c == '\n')

/-- Skip to the end of the current line (not consuming the `\n`). -/
partial def skipLineComment (s : LState) : LState :=
  match s.peek with
  | some '\n' | none => s
  | some _ => skipLineComment s.adv

/-- Skip the rest of the line (after a malformed literal), keeping the `\n`. -/
partial def skipRestOfLine (s : LState) : LState :=
  match s.peek with
  | some '\n' | none => s
  | some _ => skipRestOfLine s.adv

/-- Record the error `e` and resume after it: one character on (an unexpected character),
or at the end of the line of a malformed literal `start` began. -/
def recover (start : LState) (e : String) (oneChar : Bool := false) : LState :=
  let s := { start with errs := start.errs.push e }
  if oneChar then s.adv else skipRestOfLine s

/-- Run the lexer `f` of one token at `s`, recovering from its error (`recover`). `f` gets
a state whose token array holds only the last token (which some lexers look at), so the
caller can keep `s` for the error path without making the pushes of `f` copy the whole
array; its new tokens are appended to the real array after. -/
@[inline] def guarded (f : LState → Except String LState) (s : LState) : LState :=
  let toks := s.toks
  let lastTok := match toks.back? with
    | some t => #[t]
    | none => #[]
  let s0 := { s with toks := lastTok }
  match f s0 with
  | .ok s1 => { s1 with toks := toks ++ s1.toks.extract lastTok.size s1.toks.size }
  | .error e => recover { s0 with toks := toks } e

/-- Main loop. Tail-recursive so long files do not grow the stack. -/
partial def go (s : LState) : Except String (Array Token) :=
  match s.peek with
  | none =>
    if s.errs.isEmpty then .ok (s.push .eof s.pos).toks
    else .error (Diag.join s.errs.toList)
  | some c =>
    if c == '\n' then
      let p := s.pos
      let s' := s.adv
      go (s'.pushNewline p s'.pos)
    else if isHSpace c then go s.adv
    else if c == '/' && s.peek 1 == some '/' then go (skipLineComment s)
    else if c == '/' && s.peek 1 == some '*' then
      let p := s.pos
      match skipBlockBody p (s.advN 2) 1 false with
      | .ok (s', nl) => go (if nl then s'.pushNewline p s'.pos else s')
      | .error e => .error (Diag.join (s.errs.toList ++ [e]))
    else if c.isDigit then
      -- a malformed number: skip just its word (`guarded`, without the line skip)
      let toks := s.toks
      let lastTok := match toks.back? with
        | some t => #[t]
        | none => #[]
      let s0 := { s with toks := lastTok }
      match lexNumber s0 with
      | .ok s1 => go { s1 with toks := toks ++ s1.toks.extract lastTok.size s1.toks.size }
      | .error e =>
        go ({ s0 with toks, errs := s0.errs.push e }.advTo (max (wordEnd s0.src s0.i) (s0.i + 1)))
    else if (c == 'b' || c == 'x') && s.peek 1 == some '"' then
      go (guarded lexBytes s)
    else if c == '"' then
      go (guarded lexString s)
    else if isIdentStart c then go (lexWord s)
    else if c == '@' then
      go (guarded lexAttr s)
    else
      match opAt? s.src s.i with
      | some (n, t) =>
        let p := s.pos
        go ((s.advN n).push t p)
      | none =>
        let shown := if c.toNat < 32 || c.toNat == 127 then s!"U+{c.toNat}" else c.toString
        go (recover s (s.pos.errorAt s!"unexpected character `{shown}`") (oneChar := true))

/-- The characters of `src`, without a list cell for each. -/
def chars (src : String) : Array Char :=
  src.foldl (fun a c => a.push c) (Array.mkEmpty src.utf8ByteSize)

/-- Tokenize a whole `.clv` source file.

* Returns the tokens in source order; the last token is always `Tok.eof`.
* Every token carries its 1-based start `pos` (and `stop`, one past its last character).
* Errors (unterminated block comment, bad character, malformed literal or suffix) are reported
  as `"line:col: message"` (see `Pos.errorAt`); after one, lexing goes on (`recover`) and all
  of them are reported, joined (`Diag.join`). -/
def tokenize (src : String) (privateForms : Bool := false) : Except String (Array Token) :=
  go { src := chars src, privateForms }

/-- Tokenize a piece of source that starts at `line:col` of its file (the code of a string
template, SPEC-v3 §2.7). -/
def tokenizeAt (src : String) (line col : Nat) : Except String (Array Token) :=
  go { src := chars src, line, col }

end Clever.Syntax.Lexer
