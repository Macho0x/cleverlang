/-!
# Clever.Syntax.Token — source positions and lexical tokens

Shared contract between the lexer (`Clever/Syntax/Lexer.lean`) and the parser
(`Clever/Syntax/Parser.lean`). Also defines `Pos`, which every later stage uses for
error messages (AST nodes, Core statements and calls).

## Error message convention (all stages)
Errors are plain `String`s of the form `"<line>:<col>: <message>"` (1-based line and column,
column counted in Unicode code points). The driver prefixes the file name, giving the usual
`file.clv:12:5: message`. Use `Pos.errorAt` to build them.
-/

namespace Clever

/-- Compiler provenance, independent of package visibility. Only the driver's closed
list of embedded sources supplies the latter two constructors. -/
inductive ModuleOrigin where
  | user | ioPrelude | system (file : String)
  deriving Repr, BEq, Inhabited

def ModuleOrigin.isSystem : ModuleOrigin → Bool
  | .system _ => true
  | _ => false

/-- A source position. `line` and `col` are 1-based; `Pos.none` (0:0) marks synthesized nodes. -/
structure Pos where
  line : Nat := 0
  col  : Nat := 0
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

/-- How a chunk loop is written (SPEC-v1 §3.3, §10): `for` (`seq`), `par for` (`cpu`) or
`par(gpu) for` (`gpu`, §10.5). All three mean the same sequential loop; the mode only says
where a backend may run the iterations. There is deliberately no coercion to `Bool`: a pass
that treats `par for` specially has to say what it does with `par(gpu) for`. -/
inductive ParMode where
  | seq | cpu | gpu
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

/-- Written `par for` or `par(gpu) for`. -/
def ParMode.isPar (m : ParMode) : Bool := m != .seq

namespace Pos
/-- Position used for compiler-synthesized nodes that have no source location. -/
def none : Pos := {}

def isNone (p : Pos) : Bool := p.line == 0

instance : ToString Pos := ⟨fun p => s!"{p.line}:{p.col}"⟩

/-- Format an error message at this position: `"line:col: msg"`. -/
def errorAt (p : Pos) (msg : String) : String := s!"{p}: {msg}"

/-- Throw an `Except String` error at this position. -/
def throwAt {α : Type} (p : Pos) (msg : String) : Except String α := .error (p.errorAt msg)

/-- Lexicographic order on positions. -/
def lt (a b : Pos) : Bool := a.line < b.line || (a.line == b.line && a.col < b.col)
end Pos

/-! ## Several errors in one message

A stage that recovers from an error (the lexer, the parser, Elab: SPEC-v3 §7.10) reports all
the errors it found as one `String`: the messages joined by `Diag.sep` (U+001E, which no
message contains). Every consumer that shows errors goes through `Diag.split`
(`Driver.formatError`, the language server), so a stage that stops at its first error needs
no change. -/
namespace Diag

/-- The separator between the messages of one error string. -/
def sep : String := "\x1e"

/-- The messages of an error string, in order, without duplicates. -/
def split (e : String) : List String :=
  ((e.splitOn sep).filter (!·.isEmpty)).eraseDups

/-- One error string holding the messages `es` (the ones already joined are split). -/
def join (es : List String) : String :=
  sep.intercalate (es.flatMap split).eraseDups

/-- Apply `f` to every message of an error string. -/
def map (f : String → String) (e : String) : String :=
  join ((split e).map f)

/-- The error Elab raises for a use of a name whose binding had an error: the statement
that uses it is skipped without a message of its own (no cascade, SPEC-v3 §7.10). -/
def poison : String := "\x1fpoisoned"

/-- The messages of `e` that are not `poison`. -/
def real (e : String) : List String := (split e).filter (· != poison)

/-- The position of a message `"L:C: msg"`, if it has one. -/
def pos? (m : String) : Option Pos :=
  match m.splitOn ":" with
  | l :: c :: _ :: _ =>
    match l.toNat?, c.toNat? with
    | some l, some c => some ⟨l, c⟩
    | _, _ => none
  | _ => none

/-- Sort messages by position (stable; messages without a position stay last, in order). -/
def sorted (ms : List String) : List String :=
  let key (m : String) : Nat × Nat × Nat := match pos? m with
    | some p => (0, p.line, p.col)
    | none => (1, 0, 0)
  let lt (a b : String) : Bool :=
    let (x, y) := (key a, key b)
    x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.2.2 < y.2.2)))
  -- insertion sort keeps equal keys in order
  ms.foldl (fun acc m =>
    let (before, after) := acc.span (fun a => !lt m a)
    before ++ m :: after) []

/-- The messages to show: `real`, `sorted`, and only the first message at each position
(two passes may find the same fault, e.g. a declaration and the derived instance using it). -/
def forDisplay (e : String) : List String :=
  let ms := sorted (real e)
  (ms.foldl (fun (acc : Array String × Option Pos) m =>
    match pos? m with
    | some p => if acc.2 == some p then acc else (acc.1.push m, some p)
    | none => (acc.1.push m, acc.2)) (#[], none)).1.toList

/-- At most this many errors are shown; the rest are counted. -/
def cap : Nat := 25

/-! ### Help lines

A message may end in a suggestion, on its own line `  help: ...` (SPEC-v3 §7.10). The
position and the first line stay the message's, so a test or a tool matching the message
is unaffected. -/

/-- `msg` with the help line `h`. -/
def withHelp (msg h : String) : String := s!"{msg}\n  help: {h}"

/-- `msg` with the help line `h`, if there is one. -/
def withHelp? (msg : String) : Option String → String
  | some h => withHelp msg h
  | none => msg

/-- Edit distance with adjacent transpositions (optimal string alignment), for "did you
mean": `coutn` is one edit from `count`. -/
def editDistance (a b : String) : Nat := Id.run do
  let a := a.toList.toArray
  let b := b.toList.toArray
  let mut prev2 : Array Nat := #[]
  let mut prev : Array Nat := Array.range (b.size + 1)
  for i in [0:a.size] do
    let mut cur : Array Nat := #[i + 1]
    for j in [0:b.size] do
      let sub := prev[j]! + (if a[i]! == b[j]! then 0 else 1)
      let mut d := min sub (min (prev[j + 1]! + 1) (cur[j]! + 1))
      if i > 0 && j > 0 && a[i]! == b[j - 1]! && a[i - 1]! == b[j]! then
        d := min d (prev2[j - 1]! + 1)
      cur := cur.push d
    prev2 := prev
    prev := cur
  return prev[b.size]!

/-- The candidate closest to `n`, if one is close enough to be a likely misspelling: equal
ignoring case, or within an edit distance of a third of the name's length (at least 1). -/
def closest? (n : String) (cands : List String) : Option String :=
  -- (duplicates are harmless: the first match and the first minimum win)
  let cands := cands.filter (· != n)
  match cands.find? (·.toLower == n.toLower) with
  | some c => some c
  | none =>
    -- a name of one or two characters is too short to guess from
    let limit := if n.length ≤ 2 then 0 else max 1 (n.length / 3)
    let scored := cands.filterMap fun c =>
      let d := editDistance n c
      if 0 < limit && d ≤ limit then some (d, c) else none
    match scored with
    | [] => none
    | x :: xs => some (xs.foldl (fun b y => if y.1 < b.1 then y else b) x).2

/-- "did you mean `c`?" for the closest candidate, if any. -/
def didYouMean? (n : String) (cands : List String) : Option String :=
  (closest? n cands).map fun c => s!"did you mean `{c}`?"

end Diag

/-- A source range `[start, stop)`. -/
structure Span where
  start : Pos := {}
  stop  : Pos := {}
  deriving Repr, BEq, Inhabited

namespace Syntax

/-- Integer literal suffix: `123u8`, `0xFFu64`, `-1i64` (SPEC-v2 §2.1), ... -/
inductive IntSuffix where
  | u8 | u16 | u32 | u64 | u128
  | i8 | i16 | i32 | i64 | i128
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

def IntSuffix.bits : IntSuffix → Nat
  | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 => 64 | .u128 => 128
  | .i8 => 8 | .i16 => 16 | .i32 => 32 | .i64 => 64 | .i128 => 128

def IntSuffix.signed : IntSuffix → Bool
  | .i8 | .i16 | .i32 | .i64 | .i128 => true
  | _ => false

def IntSuffix.toString : IntSuffix → String
  | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64" | .u128 => "u128"
  | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64" | .i128 => "i128"

instance : ToString IntSuffix := ⟨IntSuffix.toString⟩

/-- Reserved words. Contextual words (`by`, `copy`, intrinsic names, type names such as `U64`
or `Array`) are NOT keywords; they lex as `Tok.ident`. -/
inductive Keyword where
  | «const» | «data» | «fun» | «export» | «extern» | «law»
  | «val» | «var» | «if» | «else» | «when» | «for» | «in» | «until» | «return»
  | «true» | «false» | «mut»
  /-- `while (c) decreases (m) { .. }` and `break` (SPEC-v2 §5). -/
  | «while» | «break»
  /-- Sum types (SPEC-v3 §1): `enum E { .. }`, `null`, `x is E.V`. -/
  | «enum» | «null» | «is»
  deriving Repr, BEq, Inhabited, DecidableEq

def Keyword.toString : Keyword → String
  | .const => "const" | .data => "data" | .fun => "fun" | .export => "export"
  | .extern => "extern" | .law => "law" | .val => "val" | .var => "var" | .if => "if"
  | .else => "else" | .when => "when" | .for => "for" | .in => "in" | .until => "until"
  | .return => "return" | .true => "true" | .false => "false" | .mut => "mut"
  | .while => "while" | .break => "break"
  | .enum => "enum" | .null => "null" | .is => "is"

/-- All keywords, for the lexer's identifier/keyword table. -/
def Keyword.all : List Keyword :=
  [.const, .data, .fun, .export, .extern, .law, .val, .var, .if, .else, .when, .for, .in,
   .until, .return, .true, .false, .mut, .while, .break, .enum, .null, .is]

/-- The keyword `s` spells: `Keyword.all.find? (·.toString == s)`, as the lexer's one
comparison of each identifier rather than one per keyword. -/
def Keyword.ofString? : String → Option Keyword
  | "const" => some .const
  | "data" => some .data
  | "fun" => some .fun
  | "export" => some .export
  | "extern" => some .extern
  | "law" => some .law
  | "val" => some .val
  | "var" => some .var
  | "if" => some .if
  | "else" => some .else
  | "when" => some .when
  | "for" => some .for
  | "in" => some .in
  | "until" => some .until
  | "return" => some .return
  | "true" => some .true
  | "false" => some .false
  | "mut" => some .mut
  | "while" => some .while
  | "break" => some .break
  | "enum" => some .enum
  | "null" => some .null
  | "is" => some .is
  | _ => none

/-- Token kinds.

Lexing rules (contract for `Lexer.tokenize`):
* Whitespace other than newlines is skipped. `//` line comments and `/* */` block comments
  (nesting allowed) are skipped; a block comment containing a newline counts as one newline.
* `newline` is emitted for each run of one or more line breaks (consecutive newlines collapse
  to one token). The parser decides where newlines terminate statements (Kotlin style):
  it ignores them inside `(...)` and `[...]`, after a binary operator, after `=`/`->`/`,`, and
  before `else` / `.`-method chains when that is unambiguous.
* Integer literals: decimal `123`, hex `0xFF`/`0XFF`, binary `0b1010`; `_` separators allowed
  between digits; optional suffix `u8 u16 u32 u64 u128` directly attached (`0xFFu8`, `1_000u64`).
  `value` is the exact (unbounded) natural number; range checking happens in Elab.
* `>>` is lexed as `shr`. Inside a type-argument list (`Array<Array<U8, 4>, 4>>` style nesting)
  the parser must treat `shr` as two `gt`s.
* `&` is lexed as `amp` both for bit-and and for borrows (`&T`, `&mut T`); the parser
  disambiguates by context.
* Law proofs: after the keyword `law ...` header, the text `proof by <rest>` is lexed as a single
  `proofText` token whose payload is everything after `by` (trimmed): the rest of that line plus
  every following line indented strictly more than the line containing `proof` (blank lines
  inside such a block are kept). The newlines that end the block are then emitted as usual.
  `proof` is otherwise an ordinary identifier.
* Attributes: `@name` or `@name("text")` (no space inside; the text has no `"` and no line
  break) is one `attr` token: `@hw` of the intrinsic prelude (v1 §8), `@native(name)` of the
  prelude and the standard library (SPEC-v1 §8.5), and the attributes the parser lists.
* `eof` is always the last token.
-/
inductive Tok where
  -- atoms
  | ident (name : String)
  | intLit (value : Nat) (suffix : Option IntSuffix) (text : String)
  /-- `1.5f32`, `2.0e-3`, `7f64` (SPEC-v3 §5.7): the exact value `mant * 10^exp10` and the
  suffix's width (`32`, `64`; `none` without a suffix). -/
  | floatLit (mant : Nat) (exp10 : Int) (bits : Option Nat) (text : String)
  | kw (k : Keyword)
  | proofText (text : String)
  | attr (name : String) (arg : Option String)
  /-- `b"text"` / `x"0a0b"` (SPEC-v3 §2.1): the bytes, each `< 256`. -/
  | bytesLit (bytes : List Nat)
  /-- `"text $name ${expr} text"` (SPEC-v3 §2.1, §2.7): the UTF-8 bytes of the text pieces
  (one more than the code pieces) and each code piece's source text with the line and
  column where it starts (`$name` is the code `name`). -/
  | strLit (texts : List (List Nat)) (codes : List (String × Nat × Nat))
  -- brackets
  | lparen | rparen | lbrace | rbrace | lbracket | rbracket
  -- punctuation
  | comma | colon | semi | dot | arrow          -- `,` `:` `;` `.` `->`
  | assign                                        -- `=`
  -- arithmetic
  | plus | minus | star | slash | percent         -- `+ - * / %`
  | plusWrap | minusWrap | starWrap               -- `+% -% *%`
  -- bitwise
  | amp | pipe | caret | tilde | shl | shr        -- `& | ^ ~ << >>`
  -- comparison
  | eqEq | bangEq | lt | le | gt | ge             -- `== != < <= > >=`
  -- logical
  | andAnd | orOr | bang                          -- `&& || !`
  -- optionals (SPEC-v3 §1): `?` `?.` `?:` (`!!` is two `bang`s, parsed in postfix position)
  | question | questionDot | elvis
  -- compound assignment (optional sugar; `x op= e` means `x = x op e`)
  | plusEq | minusEq | starEq | slashEq | percentEq
  | plusWrapEq | minusWrapEq | starWrapEq
  | ampEq | pipeEq | caretEq | shlEq | shrEq
  -- layout
  | newline
  | eof
  deriving Repr, BEq, Inhabited

/-- Human-readable token text for error messages ("expected `)`, got `,`"). -/
def Tok.describe : Tok → String
  | .ident n => s!"identifier `{n}`"
  | .intLit _ _ t => s!"integer `{t}`"
  | .floatLit _ _ _ t => s!"float `{t}`"
  | .kw k => s!"`{k.toString}`"
  | .proofText _ => "proof text"
  | .attr n _ => s!"attribute `@{n}`"
  | .bytesLit _ => "byte-string literal"
  | .strLit .. => "string literal"
  | .lparen => "`(`" | .rparen => "`)`" | .lbrace => "`{`" | .rbrace => "`}`"
  | .lbracket => "`[`" | .rbracket => "`]`"
  | .comma => "`,`" | .colon => "`:`" | .semi => "`;`" | .dot => "`.`" | .arrow => "`->`"
  | .assign => "`=`"
  | .plus => "`+`" | .minus => "`-`" | .star => "`*`" | .slash => "`/`" | .percent => "`%`"
  | .plusWrap => "`+%`" | .minusWrap => "`-%`" | .starWrap => "`*%`"
  | .amp => "`&`" | .pipe => "`|`" | .caret => "`^`" | .tilde => "`~`"
  | .shl => "`<<`" | .shr => "`>>`"
  | .eqEq => "`==`" | .bangEq => "`!=`" | .lt => "`<`" | .le => "`<=`" | .gt => "`>`"
  | .ge => "`>=`"
  | .andAnd => "`&&`" | .orOr => "`||`" | .bang => "`!`"
  | .question => "`?`" | .questionDot => "`?.`" | .elvis => "`?:`"
  | .plusEq => "`+=`" | .minusEq => "`-=`" | .starEq => "`*=`" | .slashEq => "`/=`"
  | .percentEq => "`%=`" | .plusWrapEq => "`+%=`" | .minusWrapEq => "`-%=`"
  | .starWrapEq => "`*%=`" | .ampEq => "`&=`" | .pipeEq => "`|=`" | .caretEq => "`^=`"
  | .shlEq => "`<<=`" | .shrEq => "`>>=`"
  | .newline => "newline"
  | .eof => "end of file"

/-- A token with its source range. -/
structure Token where
  tok  : Tok
  pos  : Pos
  stop : Pos := pos
  deriving Repr, BEq, Inhabited

end Syntax
end Clever
