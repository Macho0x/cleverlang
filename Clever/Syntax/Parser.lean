import Clever.Syntax.Token
import Clever.Syntax.AST
import Clever.Syntax.Lexer
import Clever.Syntax.Tests
import Clever.Syntax.Parse.Script

/-!
# Clever.Syntax.Parser — tokens → surface AST

Owner: lexer/parser component. Recursive descent with precedence climbing (`BinOp.prec`);
newline handling as documented on `Clever.Syntax.Tok`.

## Newlines (Kotlin style)
The parser keeps a flag "newlines are insignificant". It is set inside `(...)`, `[...]` and
`Array<...>`, and cleared again inside `{...}` (blocks and `when` bodies), so a block nested in
a call argument is newline-sensitive again. Where newlines are significant they terminate a
statement / declaration, except:
* after a binary operator, `=`, compound assignment, `->`, `,` and an opening bracket;
* before a binary operator that cannot start an expression (every binary operator except
  `-`, so `a\n- b` is two statements, as in Kotlin, while `a\n+% b` and `a\n&& b` continue;
  a statement that starts with `-` and is not the value of its block is an error, since it is
  nearly always a subtraction split before its operator);
* before `.` (method / field chains), before `else` (unless it is a `when` arm `else ->`) and
  before `proof by` of a law;
* between `)` and the body of `if`/`for`/`while`/`fun`, around `decreases`, and between `when`
  and `{`.
`;` may also separate statements and declarations.

## Positions
Every node gets the `Pos` of its first token: binary/postfix nodes take the position of their
left operand, `ifE` the position of `if`, a declaration the position of its first keyword
(`export`/`extern` included), `Stmt.assign` the position of its target. A parenthesised
expression is returned as the inner node (no extra node), so `(a)` itself has the position
of `a`, but `(a) + b` has the position of `(`.

## Accepted sugar beyond the base grammar (docs/book/08-v01-reference.md)
* `if`/`for`/`while`/`when`-arm bodies may be a single statement instead of a block (`if (c) return x`);
  non-expression statements are wrapped in a one-statement `Expr.block`.
* Trailing commas in parameter, field, argument and array lists; `[]` (empty array literal).
* `law name: claim` (no parameter list) means `law name(): claim`.
* `when` arms may be separated by newlines, `;` or just juxtaposed (`when { a -> 1  else -> 2 }`).
* `data` fields may be declared `var` (sets `FieldDecl.mutable`; Elab rejects it in v0).
-/

namespace Clever.Syntax.Parser

structure PState where
  toks     : Array Token
  i        : Nat := 0
  /-- Inside `(...)` / `[...]`: newline tokens are skipped. -/
  ignoreNl : Bool := false
  /-- In a contract clause before a body (`requires e {`): a `{` after a call is the body,
  not a trailing lambda (SPEC-v3 §3.5). Cleared inside `(...)` / `[...]`. -/
  noTrailing : Bool := false
  /-- `@unroll` (`true`) / `@rolled` (`false`) by the position of the `for` they precede
  (SPEC-v2 §7.2); `parseProgramP` returns them as one `Decl.loopHints`. -/
  loopHints : Array (Pos × Bool) := #[]
  /-- The `invariant` clauses of the loops of the function being parsed, by the position of
  the loop's keyword (SPEC-v3 §9.7); `parseFun` moves them into `FunDecl.loopInvs`. -/
  loopInvs : Array (Pos × LoopInv) := #[]
  /-- The syntax errors recovered from so far (SPEC-v3 §7.10): a statement or a declaration
  with an error is skipped up to the next one (`recoverStmt`, `recoverDecl`). -/
  errs : Array String := #[]

abbrev P := StateT PState (Except String)

def eofTok (s : PState) : Token :=
  match s.toks.back? with
  | some t => if t.tok == .eof then t else { tok := .eof, pos := t.stop }
  | none => { tok := .eof, pos := ⟨1, 1⟩ }

def tokAt (s : PState) (j : Nat) : Token :=
  match s.toks[j]? with
  | some t => t
  | none => eofTok s

/-- Index of the first non-newline token at or after `j`. -/
partial def skipNlFrom (s : PState) (j : Nat) : Nat :=
  if (tokAt s j).tok == .newline then skipNlFrom s (j + 1) else j

/-- The current token (skipping newlines when they are insignificant). -/
def peek : P Token := do
  let s ← get
  if s.ignoreNl then
    let j := skipNlFrom s s.i
    if j != s.i then set { s with i := j }
    return tokAt s j
  return tokAt s s.i

def peekTok : P Tok := return (← peek).tok

/-- Consume and return the current token (never moves past `eof`). -/
def bump : P Token := do
  let t ← peek
  modify fun s => if t.tok == .eof then s else { s with i := s.i + 1 }
  return t

def bump_ : P Unit := discard bump

/-- A help line for a syntax error at token `t` after token `prev` (SPEC-v3 §7.10): what
Clever writes for a construct of another language. -/
def syntaxHelp? (prev t : Tok) : Option String :=
  -- (words of other languages are compared as strings: they are not Clever's contextual
  -- keywords, which the editor grammar's tests collect from `.ident` patterns here)
  let word (k : Tok) : String := match k with
    | .ident n => n
    | _ => ""
  let w := word t
  if w == "as" then
    some "Clever has no `as` cast: convert with `.toU64()` (widening), `.checkedU32()` (traps when the value does not fit) or `.truncU32()` (keeps the low bits)"
  else if t == .question || prev == .question then
    some "Clever has no `c ? a : b`: write `if (c) a else b`"
  else if (prev == .plus && t == .plus) || (prev == .minus && t == .minus) then
    some "Clever has no `++` or `--`: write `x += 1` or `x -= 1`"
  else if ["fn", "func", "function", "def"].contains w then
    some "a function is declared with `fun`: `fun f(x: U64): U64 { .. }`"
  else if ["struct", "class", "record", "union", "interface"].contains w then
    some "a record is `data Name(val x: T, ..)`, a sum type `enum Name { A, B(val x: T) }`, an interface a `trait`"
  else if word prev == "let" && !w.isEmpty then
    some "a binding is `val x = ..` (immutable) or `var x = ..` (mutable)"
  else if prev == .rparen && t == .arrow then
    some "the result type follows a colon: `fun f(x: U64): U64 { .. }`"
  else if t == .star && [Tok.assign, .lparen, .comma, .kw .return, .newline].contains prev then
    some "Clever has no `*` dereference: a borrowed value is used by its name"
  else if t == .rbrace then some "this `}` closes nothing: check the braces before it"
  else none

/-- Fail at `p`. The error also carries the errors recovered from so far, which a recovery
point further out (whose state is the one before them) adds back (`recordErrs`). A token
at `p` near the cursor may add a help line (`syntaxHelp?`). -/
def failAt {α : Type} (p : Pos) (msg : String) : P α := do
  let s ← get
  let lo := s.i - min s.i 3
  let k? := (List.range 7).map (lo + ·) |>.find? fun k => k < s.toks.size && (tokAt s k).pos == p
  let help := k?.bind fun k =>
    if k == 0 then syntaxHelp? .newline (tokAt s k).tok
    else if (tokAt s k).tok == .rbrace && !(msg.splitOn "after the declaration").length > 1 then none
    else syntaxHelp? (tokAt s (k - 1)).tok (tokAt s k).tok
  throw (Diag.join (s.errs.toList ++ [Diag.withHelp? (p.errorAt msg) help]))

/-- Add the messages of a caught error to the recovered errors. -/
def recordErrs (e : String) : P Unit :=
  modify fun s => { s with errs := (Diag.split (Diag.join (s.errs.toList ++ [e]))).toArray }

/-- The index of the first token at or after `from` that is not before the position of the
last message of `e` (where the parser stopped). -/
def errIndex (e : String) (from_ : Nat) : P Nat := do
  let s ← get
  let some p := (Diag.split e).getLast?.bind Diag.pos? | return from_
  let mut j := from_
  while j < s.toks.size && Pos.lt (tokAt s j).pos p do j := j + 1
  return j

/-- Fail at the current token: ``expected <what>, got <token>``. -/
def expected {α : Type} (what : String) : P α := do
  let t ← peek
  failAt t.pos s!"expected {what}, got {t.tok.describe}"

def expect (t : Tok) (what : String) : P Token := do
  let tk ← peek
  if tk.tok == t then bump else expected what

def expect_ (t : Tok) (what : String) : P Unit := discard (expect t what)

def expectIdent (what : String) : P (Pos × String) := do
  let t ← peek
  match t.tok with
  | .ident n => bump_; return (t.pos, n)
  | _ => expected what

/-- Why `p` cannot be a path of `@sandbox(read = [..])`, if it cannot: the kernel sandbox
gets it as written, so it is absolute and normalized (no empty, `.` or `..` component, at
most a trailing `/`), and it goes into a Seatbelt profile string (printable ASCII, no `"` or
`\`). -/
def sandboxReadPathError (p : String) : Option String :=
  let comps := (p.drop 1).toString.splitOn "/"
  let comps := if p.length > 1 && p.endsWith "/" then comps.dropLast else comps
  if p.isEmpty then some "a path of `read` cannot be empty"
  else if !p.startsWith "/" then
    some s!"a path of `read` is absolute (starts with `/`), not \"{p}\": the kernel sandbox does not know the run's directory"
  else if p.any fun c => c.toNat < 32 || c.toNat >= 127 || c == '"' || c == '\\' then
    some s!"a path of `read` is printable ASCII without `\"` or `\\`, not {p.quote}"
  else if p != "/" && comps.any (fun c => c.isEmpty || c == "." || c == "..") then
    some s!"a path of `read` is normalized (no empty, `.` or `..` component), not \"{p}\""
  else none

/-- The `N` of `@variadic(N)` (the attribute token at `p`, its argument `arg`). -/
def variadicCount (p : Pos) (arg : Option String) : P Nat := do
  let some a := arg
    | failAt p "`@variadic` needs the number of fixed parameters: `@variadic(N)`, as `@variadic(2)` for C's `int open(const char *, int, ...)`"
  let some k := a.toNat?
    | failAt p s!"`@variadic(N)`: N is the number of fixed parameters (digits), not `{a}`"
  unless 0 < k do failAt p "`@variadic(0)`: a C variadic function has at least one fixed parameter before `...`"
  return k

/-- After a syntax error in a statement that starts at token `start` (the error at token
`j`): skip to the end of the statement, the first newline or `;` outside brackets after the
error, or to the `}` that closes the enclosing block (left for the block to read). Always
moves past `start`. -/
def recoverStmt (j start : Nat) : P Unit := do
  let s ← get
  let mut k := max j start
  let mut depth : Nat := 0
  let mut done := false
  while !done && k < s.toks.size do
    match (tokAt s k).tok with
    | .eof => done := true
    | .lbrace | .lparen | .lbracket =>
      depth := depth + 1
      k := k + 1
    | .rbrace =>
      if depth == 0 then done := true
      else
        depth := depth - 1
        k := k + 1
    | .rparen | .rbracket =>
      if depth > 0 then depth := depth - 1
      k := k + 1
    | .newline | .semi =>
      if depth == 0 then done := true
      k := k + 1
    | _ => k := k + 1
  if k ≤ start && (tokAt s start).tok != .eof && (tokAt s start).tok != .rbrace then k := start + 1
  modify fun s => { s with i := k, ignoreNl := false }

/-- Consume newline tokens. -/
def skipNls : P Unit := modify fun s => { s with i := skipNlFrom s s.i }

/-- Consume newlines and `;`. -/
partial def skipSeps : P Unit := do
  let s ← get
  match (tokAt s s.i).tok with
  | .newline | .semi => set { s with i := s.i + 1 }; skipSeps
  | _ => pure ()

/-- The first non-newline token and its index, without consuming anything. -/
def peekPastNl : P (Token × Nat) := do
  let s ← get
  let j := skipNlFrom s s.i
  return (tokAt s j, j)

def jumpTo (j : Nat) : P Unit := modify fun s => { s with i := j }

/-- Run `x` with newlines significant (`ignore = false`) or not (`ignore = true`). -/
def withNl {α : Type} (ignore : Bool) (x : P α) : P α := do
  let old := (← get).ignoreNl
  let oldNt := (← get).noTrailing
  modify fun s => { s with ignoreNl := ignore, noTrailing := if ignore then false else oldNt }
  let r ← x
  modify fun s => { s with ignoreNl := old, noTrailing := oldNt }
  return r

/-- Parse a contract clause's expression, which a body `{` may follow on the same line: no
trailing lambda outside parentheses (SPEC-v3 §3.5). -/
def withoutTrailing {α : Type} (x : P α) : P α := do
  let old := (← get).noTrailing
  modify fun s => { s with noTrailing := true }
  let r ← x
  modify fun s => { s with noTrailing := old }
  return r

/-- Expect the `>` closing a type-argument list, splitting `>>`, `>=` and `>>=`. -/
def expectCloseAngle (what : String) : P Unit := do
  let t ← peek
  let replace (nt : Tok) : P Unit := modify fun s =>
    let nt' : Token := { tok := nt, pos := ⟨t.pos.line, t.pos.col + 1⟩, stop := t.stop }
    { s with toks := s.toks.set! s.i nt' }
  match t.tok with
  | .gt => bump_
  | .shr => replace .gt
  | .ge => replace .assign
  | .shrEq => replace .ge
  | _ => expected what

/-- Parse `item, item, ... close` (the opener already consumed; trailing comma allowed).
Run it with newlines insignificant. -/
def commaList {α : Type} (close : Tok) (item : P α) : P (List α) := do
  let mut acc : Array α := #[]
  repeat
    if (← peekTok) == close then break
    acc := acc.push (← item)
    let t ← peek
    if t.tok == .comma then bump_
    else if t.tok == close then break
    else failAt t.pos s!"expected `,` or {close.describe}, got {t.tok.describe}"
  bump_
  return acc.toList

def binOpOf : Tok → Option BinOp
  | .plus => some .add | .minus => some .sub | .star => some .mul
  | .plusWrap => some .addWrap | .minusWrap => some .subWrap | .starWrap => some .mulWrap
  | .slash => some .div | .percent => some .rem
  | .amp => some .band | .pipe => some .bor | .caret => some .bxor
  | .shl => some .shl | .shr => some .shr
  | .eqEq => some .eq | .bangEq => some .ne
  | .lt => some .lt | .le => some .le | .gt => some .gt | .ge => some .ge
  | .andAnd => some .and | .orOr => some .or
  | _ => none

/-- Assignment operators: `=` gives `some none`, `op=` gives `some (some op)`. -/
def assignOpOf : Tok → Option (Option BinOp)
  | .assign => some none
  | .plusEq => some (some .add) | .minusEq => some (some .sub) | .starEq => some (some .mul)
  | .slashEq => some (some .div) | .percentEq => some (some .rem)
  | .plusWrapEq => some (some .addWrap) | .minusWrapEq => some (some .subWrap)
  | .starWrapEq => some (some .mulWrap)
  | .ampEq => some (some .band) | .pipeEq => some (some .bor) | .caretEq => some (some .bxor)
  | .shlEq => some (some .shl) | .shrEq => some (some .shr)
  | _ => none

def canStartExpr : Tok → Bool
  | .ident _ | .intLit .. | .floatLit .. | .strLit .. | .bytesLit _ | .kw .true | .kw .false
  | .kw .if | .kw .when | .lparen | .lbracket | .lbrace | .minus | .bang | .tilde | .kw .null => true
  | _ => false

/-- The next binary operator and its token index, looking past newlines when the operator
cannot start an expression (all but `-`). -/
def peekBinOp : P (Option (BinOp × Nat)) := do
  let t ← peek
  let s ← get
  match binOpOf t.tok with
  | some op => return some (op, s.i)
  | none =>
    if t.tok == .newline then
      let j := skipNlFrom s s.i
      match binOpOf (tokAt s j).tok with
      | some op => return (if op == .sub then none else some (op, j))
      | none => return none
    else return none

/-- The error for a statement that starts with `-` and whose value is not used. -/
def unusedMinus (p : Pos) : String :=
  p.errorAt "this line starts with `-`, so it is a statement of its own and its value is not used; to subtract from the line above, end that line with `-`"

/-- Convert a parsed expression to an assignment target. -/
def toLValue : Expr → Option LValue
  | .ident p n => some (.var p n)
  | .index p a i => (toLValue a).map (.index p · i)
  | .field p r n => (toLValue r).map (.field p · n)
  | _ => none

/-! ## Types and parameters -/

def parseArrayLen : P ArrayLen := do
  let t ← peek
  match t.tok with
  | .intLit v _ _ => bump_; return .lit v
  | .ident n =>
    bump_
    -- `X.N`: a constant of instance `X` (v2 §3.1)
    if (← peekTok) == .dot then
      let s ← get
      if let .ident m := (tokAt s (s.i + 1)).tok then
        bump_; bump_
        return .name t.pos s!"{n}.{m}"
    return .name t.pos n
  | _ => expected "an array length (an integer literal or a constant name)"

/-- Format a surface type for parser diagnostic hints. -/
partial def tyStr : TypeExpr → String
  | .named _ n => n
  | .array _ e (.lit n) => s!"Array<{tyStr e}, {n}>"
  | .array _ e (.name _ n) => s!"Array<{tyStr e}, {n}>"
  | .app _ n args => s!"{n}<{", ".intercalate (args.map tyStr)}>"
  | .intArg _ v => toString v
  | .tuple _ ts => s!"({", ".intercalate (ts.map tyStr)})"
  | .optional _ i => s!"{tyStr i}?"
  | .fn _ ps r once hr =>
    let fmt (m : BorrowKind) (t : TypeExpr) :=
      (match m with | .own => "" | .ref => "&" | .refMut => "&mut ") ++ tyStr t
    let pre := if once then "once " else ""
    match hr, ps with
    | true, (rm, rt) :: rest =>
      s!"{pre}({fmt rm rt}).({", ".intercalate (rest.map fun (m, t) => fmt m t)}) -> {tyStr r}"
    | _, _ =>
      s!"{pre}({", ".intercalate (ps.map fun (m, t) => fmt m t)}) -> {tyStr r}"

/-- Hint when a borrowed receiver in a function type omits parentheses (`&mut Ui.() -> Unit`). -/
def recvParensHint (mode : BorrowKind) (rt : TypeExpr) (rest : List (BorrowKind × TypeExpr))
    (ret : TypeExpr) (once : Bool) : String :=
  let fixed := TypeExpr.fn {} ((mode, rt) :: rest) ret once true
  s!"a borrowed receiver in a function type needs parentheses: write `{tyStr fixed}`"

/-- Consume trailing `?` optional suffixes (`T?`, `T??`, ...) on a base type. When `splitRecvDot`
is true, also splits `?.` before `(` into `?` + `.` for receiver function types `T?.(..) -> R`. -/
def parseOptChain (startPos : Pos) (base : TypeExpr) (splitRecvDot : Bool := false) : P TypeExpr := do
  let mut ty := base
  while (← peekTok) == .question do
    bump_
    ty := .optional startPos ty
  if splitRecvDot then
    let t ← peek
    if t.tok == .questionDot then
      let s ← get
      let nextIdx := if s.ignoreNl then skipNlFrom s (s.i + 1) else s.i + 1
      if (tokAt s nextIdx).tok == .lparen then
        let dotTok : Token := { tok := .dot, pos := ⟨t.pos.line, t.pos.col + 1⟩, stop := t.stop }
        set { s with toks := s.toks.set! s.i dotTok }
        ty := .optional startPos ty
  return ty

/-- Contextual clause keywords that may follow a type or expression without continuing it. -/
def clauseKeywords : List String :=
  ["decreases", "requires", "ensures", "models", "by"]

mutual
/-- One argument of `Name<...>`: an integer literal or a type (a bare name may also be a
constant; Elab decides by position). -/
partial def parseTypeArg : P TypeExpr := do
  let t ← peek
  match t.tok with
  | .intLit v _ _ => bump_; return .intArg t.pos v
  | _ => parseType

partial def parseType : P TypeExpr := do
  let t ← peek
  let base ← parseTypeBase
  -- `T?` is `Option<T>` (SPEC-v3 §1.2); `T??` is parsed and rejected by Elab.
  -- Function types already consume any trailing `?` on their return type via `ret ← parseType`.
  if base matches .fn .. then
    return base
  parseOptChain t.pos base

/-- One parameter type inside a function type `(A1, &A2, &mut A3) -> R`. -/
partial def parseFnParam : P (BorrowKind × TypeExpr) := do
  let t ← peek
  let mode : BorrowKind ← match t.tok with
    | .amp =>
      bump_
      if (← peekTok) == .kw .mut then bump_; pure .refMut else pure .ref
    | .andAnd => failAt t.pos "`&&`: a parameter cannot borrow a borrow"
    | _ => pure .own
  let ty ← parseType
  if mode != .own then
    if let .fn _ ((.own, rt) :: rest) ret fOnce true := ty then
      failAt t.pos (recvParensHint mode rt rest ret fOnce)
  return (mode, ty)

/-- Parse `.(params) -> ret` immediately following a receiver type. -/
partial def parseRecvFnTail? (startPos : Pos) (recv : BorrowKind × TypeExpr) : P (Option TypeExpr) := do
  if (← peekTok) != .dot then return none
  let s ← get
  let nextIdx := if s.ignoreNl then skipNlFrom s (s.i + 1) else s.i + 1
  if (tokAt s nextIdx).tok != .lparen then return none
  bump_
  bump_
  let rest ← withNl true (commaList .rparen parseFnParam)
  expect_ .arrow "`->` and the result type of a receiver function type `(&mut T).(..) -> R`"
  let ret ← parseType
  return some (.fn startPos (recv :: rest) ret false true)

partial def parseTypeBase : P TypeExpr := do
  let t ← peek
  match t.tok with
  | .ident "once" =>
    -- `once (..) -> R` / `once (&mut T).(..) -> R` / `once T.(..) -> R` (SPEC-v3 §3.5);
    -- `once` is contextual
    let s ← get
    let nextIdx := if s.ignoreNl then skipNlFrom s (s.i + 1) else s.i + 1
    let nt := tokAt s nextIdx
    match nt.tok with
    | .lparen =>
      bump_
      match ← parseTypeBase with
      | .fn p ps r false hr => return .fn p ps r true hr
      | _ => failAt t.pos "`once` must be followed by a function type `(..) -> R`"
    | .amp =>
      let saved ← get
      bump_
      let ampPos := (← peek).pos
      bump_
      let mode : BorrowKind ← if (← peekTok) == .kw .mut then bump_; pure .refMut else pure .ref
      let fn? : Option TypeExpr ← try
          some <$> parseTypeBase
        catch _ => pure none
      set saved
      if let some (.fn _ ((.own, rt) :: rest) ret false true) := fn? then
        failAt ampPos (recvParensHint mode rt rest ret true)
      failAt t.pos "`once` must be followed by a function type `(..) -> R`"
    | .ident m =>
      let afterNext := tokAt s (skipNlFrom s (nextIdx + 1))
      if clauseKeywords.contains m || m == "invariant" || afterNext.tok == .colon then
        bump_
        return .named t.pos "once"
      bump_
      match ← parseTypeBase with
      | .fn p ps r false hr => return .fn p ps r true hr
      | _ => failAt t.pos "`once` must be followed by a function type `(..) -> R`"
    | _ =>
      bump_
      let baseTy ← parseOptChain t.pos (.named t.pos "once") true
      if let some fnTy ← parseRecvFnTail? t.pos (.own, baseTy) then
        return fnTy
      return baseTy
  | .lparen =>
    -- `(T1, ..., Tn)`: a tuple type (v1 §4), `(A1, &A2) -> R`: a function type (§3.5),
    -- or `(&mut T).(A1, ..) -> R`: a receiver function type
    bump_
    let elems ← withNl true (commaList .rparen parseFnParam)
    if (← peekTok) == .dot then
      let s ← get
      let nextIdx := if s.ignoreNl then skipNlFrom s (s.i + 1) else s.i + 1
      if (tokAt s nextIdx).tok == .lparen then
        match elems with
        | [recv] =>
          if let some fnTy ← parseRecvFnTail? t.pos recv then
            return fnTy
        | _ =>
          failAt t.pos "a receiver function type takes exactly one receiver before `.(..)`: `(&mut T).(A) -> R`"
    if (← peekTok) == .arrow then
      bump_
      let ret ← parseType
      return .fn t.pos elems ret false false
    if elems.any (·.1 != .own) then
      failAt t.pos "borrows (`&T`) are only allowed in the parameters of a function type `(&T) -> R`"
    if elems.length < 2 then
      failAt t.pos "a tuple type needs at least two components: `(T1, T2)`"
    return .tuple t.pos (elems.map (·.2))
  | .ident "Array" =>
    bump_
    let lt ← peek
    if lt.tok != .lt then
      failAt lt.pos s!"expected `<` after `Array` (write `Array<T, N>`), got {lt.tok.describe}"
    bump_
    let arrTy ← withNl true do
      let elem ← parseType
      -- `Array<T>`: a shader buffer or texture table of host-chosen length.
      if [Tok.gt, .shr].contains (← peekTok) then
        expectCloseAngle "`>` to close `Array<T>`"
        return TypeExpr.app t.pos "Array" [elem]
      expect_ .comma "`,` and the length in `Array<T, N>`"
      let len ← parseArrayLen
      expectCloseAngle "`>` to close `Array<T, N>`"
      pure (.array t.pos elem len)
    let baseTy ← parseOptChain t.pos arrTy true
    if let some fnTy ← parseRecvFnTail? t.pos (.own, baseTy) then
      return fnTy
    return baseTy
  | .ident n =>
    bump_
    -- `X.R`: a record of instance `X` (v2 §3.1), or `X.Box<T>`
    let mut name := n
    if (← peekTok) == .dot then
      let s ← get
      let nextIdx := if s.ignoreNl then skipNlFrom s (s.i + 1) else s.i + 1
      if let .ident m := (tokAt s nextIdx).tok then
        bump_; bump_
        name := s!"{n}.{m}"
    let baseTy ←
      if (← peekTok) == .lt then
        -- `Slice<T>`, `Vec<T, N>`, `Secret<T>` (v1)
        bump_
        withNl true do
          let mut args : Array TypeExpr := #[← parseTypeArg]
          while (← peekTok) == .comma do
            bump_
            args := args.push (← parseTypeArg)
          expectCloseAngle s!"`>` to close `{name}<...>`"
          pure (.app t.pos name args.toList)
      else
        pure (.named t.pos name)
    let baseTy ← parseOptChain t.pos baseTy true
    if let some fnTy ← parseRecvFnTail? t.pos (.own, baseTy) then
      return fnTy
    return baseTy
  | .amp =>
    let saved ← get
    bump_
    let mode : BorrowKind ← if (← peekTok) == .kw .mut then bump_; pure .refMut else pure .ref
    let fn? : Option TypeExpr ← try
        some <$> parseTypeBase
      catch _ => pure none
    set saved
    if let some (.fn _ ((.own, rt) :: rest) ret fOnce true) := fn? then
      failAt t.pos (recvParensHint mode rt rest ret fOnce)
    failAt t.pos "borrow types (`&T`, `&mut T`) are only allowed on function parameters"
  | .andAnd =>
    failAt t.pos "borrow types (`&T`, `&mut T`) are only allowed on function parameters"
  | _ => expected "a type"
end

/-! ## Expressions and statements -/

/-- Contextual words after which a `{` never starts a trailing lambda. -/
def keywordLike : Tok → Bool
  | .ident "it" => true
  | .ident n => clauseKeywords.contains n
  | _ => false

mutual

partial def parseExpr : P Expr := parseBin 1

/-- Precedence climbing: parse operators with `prec ≥ minPrec` (all left-associative). -/
partial def parseBin (minPrec : Nat) : P Expr := do
  let start := (← peek).pos
  let mut lhs ← parseUnary
  repeat
    -- `?:`, `is` and `!is` (SPEC-v3 §1.1) bind like comparisons (precedence 4)
    let s ← get
    let t := tokAt s s.i
    let j := if t.tok == .newline then skipNlFrom s s.i else s.i
    let tj := (tokAt s j).tok
    if tj == .elvis && minPrec ≤ 4 then
      jumpTo (j + 1)
      skipNls
      -- right-associative: `a ?: b ?: c` is `a ?: (b ?: c)`
      let rhs ← parseBin 4
      lhs := .elvis start lhs rhs
      continue
    if t.tok == .kw .is && minPrec ≤ 4 then
      bump_
      lhs := .isE start lhs false (← parseQual)
      continue
    if t.tok == .bang && (tokAt s (s.i + 1)).tok == .kw .is && minPrec ≤ 4 then
      bump_; bump_
      lhs := .isE start lhs true (← parseQual)
      continue
    match ← peekBinOp with
    | some (op, j) =>
      if op.prec < minPrec then break
      jumpTo (j + 1)
      skipNls
      let rhs ← parseBin (op.prec + 1)
      lhs := .binary start op lhs rhs
    | none => break
  return lhs

/-- A qualified variant name: `Name` or `Name.Variant`. -/
partial def parseQual : P String := do
  let (_, n) ← expectIdent "a variant name"
  if (← peekTok) == .dot then
    let s ← get
    if let .ident m := (tokAt s (s.i + 1)).tok then
      bump_; bump_
      return s!"{n}.{m}"
  return n

partial def parseUnary : P Expr := do
  let t ← peek
  let op? : Option UnOp := match t.tok with
    | .minus => some .neg | .bang => some .not | .tilde => some .bnot | _ => none
  match op? with
  | some op =>
    bump_
    let a ← parseUnary
    return .unary t.pos op a
  | none => parsePostfix

partial def parsePostfix : P Expr := do
  let start := (← peek).pos
  let mut e ← parsePrimary
  repeat
    let t ← peek
    match t.tok with
    | .dot => bump_; e ← parseMember start e
    | .lbracket =>
      bump_
      let idx ← withNl true do
        let x ← parseExpr
        expect_ .rbracket "`]` to close the index"
        pure x
      e := .index start e idx
    | .newline =>
      let (t2, j) ← peekPastNl
      if t2.tok == .dot then
        jumpTo (j + 1)
        e ← parseMember start e
      else if t2.tok == .questionDot then
        jumpTo (j + 1)
        e ← parseSafeMember start e
      else break
    | .questionDot => bump_; e ← parseSafeMember start e
    | .question => bump_; e := .tryE start e
    | .bang =>
      -- postfix `!!` (two `!` tokens; `!!x` in prefix position stays a double negation)
      let s ← get
      if (tokAt s (s.i + 1)).tok == .bang then
        bump_; bump_
        e := .unwrap start e
      else break
    | _ => break
  return e

/-- After `recv?.`: `name` or `name(args)`. -/
partial def parseSafeMember (start : Pos) (recv : Expr) : P Expr := do
  let (_, name) ← expectIdent "a field or method name after `?.`"
  if (← peekTok) == .lparen then
    let args ← parseArgs
    return .safeMember start recv name (some args)
  return .safeMember start recv name none

/-- After `recv.`: a field read or a method call (`start` = first token of `recv`). -/
partial def parseMember (start : Pos) (recv : Expr) : P Expr := do
  let t ← peek
  if t.tok == .dot then
    failAt t.pos "`..` ranges are not supported; write `lo until hi`"
  if let .intLit k none _ := t.tok then
    -- `result.0`: a tuple component (only inside `ensures`, v1 §6)
    bump_
    return .tupleField start recv k
  let (_, name) ← expectIdent "a field or method name after `.`"
  if name == "records" && (← peekTok) == .lt then
    -- `X.records<R>(off, n)` (v2 §4.4): the method is named `records<R>`
    bump_
    let (_, r) ← expectIdent "a record name in `records<R>`"
    expectCloseAngle "`>` to close `records<R>`"
    unless (← peekTok) == .lparen do
      failAt (← peek).pos "expected `(off, n)` after `records<R>`"
    let args ← parseArgs
    return .methodCall start recv s!"records<{r}>" args
  if (← peekTok) == .lparen then
    let args ← parseArgs
    return .methodCall start recv name (← trailingLambda args)
  -- `xs.forEach { .. }` (SPEC-v3 §3.5): a method call whose one argument is a trailing lambda
  if (← peekTok) == .lbrace && !(← get).noTrailing then
    return .methodCall start recv name (← trailingLambda [])
  return .field start recv name

/-- A `{ .. }` right after a call's arguments, on the same line, is one more argument: a
trailing lambda (SPEC-v3 §3.5). -/
partial def trailingLambda (args : List Arg) : P (List Arg) := do
  let t ← peek
  if t.tok != .lbrace || (← get).noTrailing then return args
  let l ← parseLambda
  return args ++ [.mk t.pos none l true]

/-- At a `{`: the parameters of a lambda `{ x, y -> ..`, and the index after its `->`. -/
partial def lambdaHeader? : P (Option (Nat × List (Pos × String))) := do
  let s ← get
  let rec header (k : Nat) (acc : List (Pos × String)) (fuel : Nat) : Option (Nat × List (Pos × String)) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let tk := tokAt s k
      match tk.tok with
      -- `{ -> body }`: a lambda without parameters (SPEC-v3 §3.5 P6: a stored `() -> R`)
      | .arrow => if acc.isEmpty then some (k + 1, []) else none
      | .ident n =>
        let nx := (tokAt s (k + 1)).tok
        if nx == .arrow then some (k + 2, acc ++ [(tk.pos, n)])
        else if nx == .comma then header (k + 2) (acc ++ [(tk.pos, n)]) fuel
        else none
      | _ => none
  return header (skipNlFrom s (s.i + 1)) [] 64

/-- `{ x, y -> body }` or `{ body }` (at the `{`). -/
partial def parseLambda : P Expr := do
  let t ← peek
  match ← lambdaHeader? with
  | some (k, ps) =>
    jumpTo k
    let body ← parseStmtsUntilClose t.pos
    return .lambda t.pos (some ps) body
  | none =>
    let (p, ss) ← parseBlock
    return .lambda p none ss

partial def parseArgs : P (List Arg) := do
  expect_ .lparen "`(`"
  withNl true (commaList .rparen parseArg)

partial def parseArg : P Arg := do
  let t ← peek
  let s ← get
  match t.tok with
  | .ident n =>
    let j := skipNlFrom s (s.i + 1)
    if (tokAt s j).tok == .assign then
      jumpTo (j + 1)
      let v ← parseExpr
      return .mk t.pos (some n) v
    let v ← parseExpr
    return .mk t.pos none v
  | _ =>
    let v ← parseExpr
    return .mk t.pos none v

partial def parsePrimary : P Expr := do
  let t ← peek
  -- `par [(gpu)] reduce [(grain = G)] for (...) { body }` (SPEC-v3 §5.4); `par` is
  -- otherwise an ordinary identifier
  if t.tok == .ident "par" then
    let s ← get
    let red := (tokAt s (s.i + 1)).tok == .ident "reduce"
    let gpuRed := (tokAt s (s.i + 1)).tok == .lparen && (tokAt s (s.i + 2)).tok == .ident "gpu"
      && (tokAt s (s.i + 3)).tok == .rparen && (tokAt s (s.i + 4)).tok == .ident "reduce"
    if red || gpuRed then
      bump_
      if gpuRed then bump_; bump_; bump_
      bump_
      let grain ← if (← peekTok) == .lparen then
          bump_
          let (gp, g) ← expectIdent "`grain`"
          unless g == "grain" do failAt gp "`par reduce(...)` takes only `grain = G`"
          expect_ .assign "`=` after `grain`"
          let e ← parseExpr
          expect_ .rparen "`)` after the grain size"
          pure (some e)
        else pure none
      unless (← peekTok) == .kw .for do expected "`for` after `par reduce`"
      bump_
      expect_ .lparen "`(` after `for`"
      let (idx, srcs) ← withNl true do
        let (_, idx) ← expectIdent "the index variable"
        expect_ .comma "`,`"
        pure (idx, ← parseChunkSrcs)
      skipNls
      unless (← peekTok) == .lbrace do expected "the `{ ... }` body of `par reduce for`"
      let (bp, ss) ← parseBlock
      return .parReduce t.pos gpuRed grain idx srcs (.block bp ss)
  -- `scope { .. }` and `spawn { .. }` (SPEC-v3 §10.1): a call of `scope` / `spawn` with the
  -- block as its one argument; `scope` and `spawn` are otherwise ordinary identifiers
  -- `unsafe { .. }` (SPEC-v3 §11.4) likewise: a call of `unsafe` with the block
  if t.tok == .ident "scope" || t.tok == .ident "spawn" || t.tok == .ident "unsafe" then
    let s ← get
    if (tokAt s (s.i + 1)).tok == .lbrace then
      bump_
      let (bp, ss) ← parseBlock
      let .ident n := t.tok | failAt t.pos "internal"
      return .call t.pos n [.mk bp none (.block bp ss)]
  match t.tok with
  | .intLit v suf _ => bump_; return .intLit t.pos v suf
  | .floatLit m e b _ => bump_; return .floatLit t.pos m e b
  | .bytesLit bs => bump_; return .bytesLit t.pos bs
  | .strLit texts codes =>
    bump_
    -- each template's code is lexed and parsed on its own, at its place in the file
    let es ← codes.mapM fun (src, line, col) => do
      let toks ← match Lexer.tokenizeAt src line col with
        | .ok ts => pure ts
        | .error e => throw e
      let sub : P _ := do
        let e ← parseExpr
        skipNls
        let st ← get
        unless st.errs.isEmpty do throw (Diag.join st.errs.toList)
        pure (e, ← peek)
      match sub.run' { toks, ignoreNl := true } with
      | .ok (e, n) =>
        if n.tok != .eof then failAt n.pos s!"unexpected {n.tok.describe} in a string template"
        pure e
      | .error e => throw e
    return .strLit t.pos texts es
  | .kw .true => bump_; return .boolLit t.pos true
  | .kw .false => bump_; return .boolLit t.pos false
  | .kw .null => bump_; return .null t.pos
  | .kw .return =>
    -- `return` in expression position (`x ?: return e`, SPEC-v3 §1.1): a block that diverges
    bump_
    if canStartExpr (← peekTok) then
      let e ← parseExpr
      return .block t.pos [.ret t.pos (some e)]
    return .block t.pos [.ret t.pos none]
  | .kw .break => bump_; return .block t.pos [.brk t.pos]
  | .ident n =>
    bump_
    -- `arena { .. }` (SPEC-v3 §2.6): `arena` is contextual, a keyword only before `{` (so
    -- `arena` stays usable as a name; a function called `arena` cannot take a trailing lambda)
    if n == "arena" && (← peekTok) == .lbrace then
      let (bp, ss) ← parseBlock
      return .arena t.pos (.block bp ss)
    if n == "Vec" && (← peekTok) == .lt then
      -- `Vec<T, N>(lanes)` / `Vec<T, N>.method(args)` (v1 §7); `Vec` is a reserved type name
      bump_
      let (lane, lanes) ← withNl true do
        let lane ← parseType
        expect_ .comma "`,` and the lane count in `Vec<T, N>`"
        let lanes ← parseTypeArg
        expectCloseAngle "`>` to close `Vec<T, N>`"
        pure (lane, lanes)
      if (← peekTok) == .dot then
        bump_
        let (_, m) ← expectIdent "a method name after `Vec<T, N>.`"
        return .vecCons t.pos lane lanes (some m) (← parseArgs)
      return .vecCons t.pos lane lanes none (← parseArgs)
    if n == "Buf" && (← peekTok) == .lt then
      -- `Buf<T>(..)` / `Buf<T>.method(..)` (SPEC-v3 §2.2); `Buf` is a reserved type name
      bump_
      let elem ← withNl true do
        let e ← parseType
        expectCloseAngle "`>` to close `Buf<T>`"
        pure e
      if (← peekTok) == .dot then
        bump_
        let (_, m) ← expectIdent "a method name after `Buf<T>.`"
        return .bufCons t.pos elem (some m) (← parseArgs)
      return .bufCons t.pos elem none (← parseArgs)
    if (← peekTok) == .lparen then
      let args ← parseArgs
      return .call t.pos n (← trailingLambda args)
    -- `f { .. }` (SPEC-v3 §3.5): a call whose one argument is a trailing lambda
    if (← peekTok) == .lbrace && !keywordLike t.tok && !(← get).noTrailing then
      return .call t.pos n (← trailingLambda [])
    -- `f<T1, ..>(args)` (SPEC-v3 §3.3): explicit type arguments when what follows `<`
    -- parses as types closed by `>` immediately followed by `(`; otherwise `n` is a name
    -- and `<` a comparison
    if (← peekTok) == .lt then
      let saved ← get
      let tyArgs? : Option (List TypeExpr) ← try
          bump_
          let mut tas : Array TypeExpr := #[← parseType]
          while (← peekTok) == .comma do
            bump_
            tas := tas.push (← parseType)
          let close ← peek
          if close.tok != .gt then failAt close.pos "not type arguments"
          bump_
          let nx ← peekTok
          unless nx == .lparen || (nx == .lbrace && !(← get).noTrailing) do
            failAt close.pos "not type arguments"
          pure (some tas.toList)
        catch _ => pure none
      match tyArgs? with
      | some tas =>
        let args ← if (← peekTok) == .lparen then parseArgs else pure []
        return .tyCall t.pos n tas (← trailingLambda args)
      | none => set saved
    return .ident t.pos n
  | .lparen =>
    bump_
    withNl true do
      if (← peekTok) == .rparen then
        bump_
        return .unitLit t.pos
      let e ← parseExpr
      if (← peekTok) == .comma then
        -- `(e1, e2, ...)`: a tuple (v1 §4)
        let mut elems := #[e]
        while (← peekTok) == .comma do
          bump_
          if (← peekTok) == .rparen then break
          elems := elems.push (← parseExpr)
        expect_ .rparen s!"`)` to close the tuple opened at {t.pos}"
        if elems.size < 2 then failAt t.pos "a tuple needs at least two components"
        return .tuple t.pos elems.toList
      expect_ .rparen s!"`)` to close the `(` at {t.pos}"
      return e
  | .lbracket =>
    bump_
    withNl true (parseArrayRest t.pos)
  | .kw .if => parseIf
  | .kw .when => parseWhen
  | .lbrace =>
    -- `{ x -> .. }` is a lambda (SPEC-v3 §3.5; Elab allows it only as an argument)
    if (← lambdaHeader?).isSome then return ← parseLambda
    let (p, ss) ← parseBlock
    return .block p ss
  | _ => expected "an expression"

/-- After `[`: `]`, `e; N]` or `e1, e2, ...]`. -/
partial def parseArrayRest (p : Pos) : P Expr := do
  if (← peekTok) == .rbracket then
    bump_
    return .arrayLit p []
  let first ← parseExpr
  if (← peekTok) == .semi then
    bump_
    let n ← parseArrayLen
    expect_ .rbracket "`]` to close `[e; N]`"
    return .arrayRepeat p first n
  let mut elems := #[first]
  repeat
    let t ← peek
    match t.tok with
    | .comma =>
      bump_
      if (← peekTok) == .rbracket then
        bump_
        break
      elems := elems.push (← parseExpr)
    | .rbracket => bump_; break
    | _ => failAt t.pos s!"expected `,` or `]` in array literal, got {t.tok.describe}"
  return .arrayLit p elems.toList

/-- `( expr )` after `if`. -/
partial def parseCond (what : String) : P Expr := do
  expect_ .lparen s!"`(` after `{what}`"
  withNl true do
    let c ← parseExpr
    expect_ .rparen s!"`)` to close the `{what}` condition"
    pure c

/-- Is the next token an `else` that belongs to an `if` (not a `when` arm `else ->`)?
Consumes it if so. -/
partial def atElse : P Bool := do
  let t ← peek
  let s ← get
  let j := if t.tok == .newline then skipNlFrom s s.i else s.i
  if (tokAt s j).tok == .kw .else && (tokAt s (skipNlFrom s (j + 1))).tok != .arrow then
    jumpTo (j + 1)
    return true
  return false

partial def parseIf : P Expr := do
  let t ← bump
  let c ← parseCond "if"
  skipNls
  let thenB ← parseBranch
  if ← atElse then
    skipNls
    let elseB ← parseBranch
    return .ifE t.pos c thenB (some elseB)
  return .ifE t.pos c thenB none

/-- A branch body: a block, or a single statement (an expression statement yields the
expression itself; any other statement is wrapped in a one-statement block). -/
partial def parseBranch : P Expr := do
  if (← peekTok) == .lbrace then
    let (p, ss) ← parseBlock
    return .block p ss
  let st ← parseStmt
  match st with
  | .expr _ e => return e
  | st => return .block st.pos [st]

partial def parseWhen : P Expr := do
  let t ← bump
  let n ← peek
  if n.tok == .lparen then return ← parseWhenSubject t.pos
  skipNls
  let ob ← expect .lbrace "`{` after `when`"
  withNl false do
    let mut arms : Array WhenArm := #[]
    let mut elseB : Option Expr := none
    repeat
      skipSeps
      let a ← peek
      if a.tok == .rbrace then
        bump_
        break
      if a.tok == .eof then
        failAt a.pos s!"expected `}` to close the `when` opened at {ob.pos}, got end of file"
      if a.tok == .kw .else then
        if elseB.isSome then failAt a.pos "duplicate `else` arm in `when`"
        bump_
        expect_ .arrow "`->` after `else`"
        skipNls
        elseB := some (← parseBranch)
      else
        if elseB.isSome then failAt a.pos "the `else` arm must be the last arm of `when`"
        let c ← parseExpr
        expect_ .arrow "`->` after the `when` condition"
        skipNls
        let b ← parseBranch
        arms := arms.push (.mk a.pos c b)
    return .whenE t.pos arms.toList elseB

/-- One pattern of a `when` with a subject: `is Q`, `null`, a literal, or a name `Q`. -/
partial def parseWhenPat : P WhenPat := do
  let t ← peek
  match t.tok with
  | .kw .is => bump_; return .isV t.pos (← parseQual)
  | .kw .null => bump_; return .name t.pos "null"
  | .ident _ => return .name t.pos (← parseQual)
  | _ => return .lit (← parseUnary)

/-- `when (subj) { p1, p2 -> body ... else -> e }` (SPEC-v3 §1.1), after `when`. -/
partial def parseWhenSubject (p : Pos) : P Expr := do
  let subj ← parseCond "when"
  skipNls
  let ob ← expect .lbrace "`{` after `when (...)`"
  withNl false do
    let mut arms : Array WhenSArm := #[]
    let mut elseB : Option Expr := none
    repeat
      skipSeps
      let a ← peek
      if a.tok == .rbrace then
        bump_
        break
      if a.tok == .eof then
        failAt a.pos s!"expected `}` to close the `when` opened at {ob.pos}, got end of file"
      if a.tok == .kw .else then
        if elseB.isSome then failAt a.pos "duplicate `else` arm in `when`"
        bump_
        expect_ .arrow "`->` after `else`"
        skipNls
        elseB := some (← parseBranch)
      else
        if elseB.isSome then failAt a.pos "the `else` arm must be the last arm of `when`"
        let mut pats : Array WhenPat := #[← parseWhenPat]
        while (← peekTok) == .comma do
          bump_
          skipNls
          pats := pats.push (← parseWhenPat)
        expect_ .arrow "`->` after the `when` pattern"
        skipNls
        let b ← parseBranch
        arms := arms.push (.mk a.pos pats.toList b)
    return .whenS p subj arms.toList elseB

/-- `{ stmts }`. Returns the position of `{` and the statements. -/
partial def parseBlock : P (Pos × List Stmt) := do
  let ob ← expect .lbrace "`{`"
  return (ob.pos, ← parseStmtsUntilClose ob.pos)

/-- The statements of a block up to its closing `}` (the `{` at `obPos` already read). -/
partial def parseStmtsUntilClose (obPos : Pos) : P (List Stmt) := do
  withNl false do
    let mut ss : Array Stmt := #[]
    -- an expression statement that starts with `-`, until it is known to be the block's value
    let mut minus : Option Pos := none
    repeat
      skipSeps
      let t ← peek
      if t.tok == .rbrace then
        bump_
        break
      if let some p := minus then
        recordErrs (unusedMinus p)
        minus := none
      if t.tok == .minus && (ss.back?).any (· matches .ret ..) then
        recordErrs (unusedMinus t.pos)
      if t.tok == .eof then
        failAt t.pos s!"expected `}` to close the block opened at {obPos}, got end of file"
      let start := (← get).i
      try
        let st ← parseStmt
        ss := ss.push st
        if t.tok == .minus && st matches .expr .. then minus := some t.pos
        let n ← peek
        match n.tok with
        | .newline | .semi | .rbrace | .eof => pure ()
        | _ => failAt n.pos s!"expected a newline, `;` or `}` after the statement, got \
            {n.tok.describe}"
      catch e =>
        recordErrs e
        recoverStmt (← errIndex e start) start
    return ss.toList

partial def parseStmt : P Stmt := do
  let t ← peek
  match t.tok with
  | .kw .val => parseBinding false
  | .kw .var => parseBinding true
  | .kw .for => parseFor .seq
  | .kw .while => parseWhile
  | .kw .break => bump_; return .brk t.pos
  | .ident "par" =>
    -- `par for (...)` (v1 §10) and `par(gpu) for (...)` (§10.5); `par` is otherwise an
    -- ordinary identifier (`par(gpu)` followed by anything but `for` is a call)
    let s ← get
    if (tokAt s (s.i + 1)).tok == .kw .for then
      bump_
      parseFor .cpu
    else if (tokAt s (s.i + 1)).tok == .lparen && (tokAt s (s.i + 2)).tok == .ident "gpu"
        && (tokAt s (s.i + 3)).tok == .rparen && (tokAt s (s.i + 4)).tok == .kw .for then
      bump_; bump_; bump_; bump_
      parseFor .gpu
    else parseExprStmt
  | .ident "lanes" =>
    -- `lanes for (l in a until b) { ... }` (SPEC-v2 §6.3); `lanes` is otherwise an ordinary
    -- identifier
    let s ← get
    if (tokAt s (s.i + 1)).tok == .kw .for then
      bump_
      match ← parseFor .seq with
      | .forRange p v ty lo hi body => return .lanesFor t.pos p v ty lo hi body
      | _ => failAt t.pos "`lanes for` needs a range loop: `lanes for (l in 0u32 until 4) { ... }`"
    else parseExprStmt
  | .attr a arg =>
    -- `@unroll for (..)` / `@rolled for (..)` (SPEC-v2 §7.2): expansion hints for the
    -- optimizer; the loop means the same either way
    unless a == "unroll" || a == "rolled" do
      failAt t.pos s!"unknown attribute `@{a}` on a statement (`@unroll` or `@rolled` before a `for`)"
    if arg.isSome then failAt t.pos s!"`@{a}` takes no argument"
    bump_
    skipNls
    unless (← peekTok) == .kw .for do
      failAt (← peek).pos s!"`@{a}` must be followed by a range loop `for (i in a until b)`"
    match ← parseFor .seq with
    | .forRange p v ty lo hi body =>
      modify fun s => { s with loopHints := s.loopHints.push (p, a == "unroll") }
      return .forRange p v ty lo hi body
    | _ => failAt t.pos s!"`@{a}` applies to a range loop `for (i in a until b)`"
  | .kw .return =>
    bump_
    if canStartExpr (← peekTok) then
      let e ← parseExpr
      return .ret t.pos (some e)
    return .ret t.pos none
  | _ => parseExprStmt

/-- An expression statement or an assignment. -/
partial def parseExprStmt : P Stmt := do
  let t ← peek
  let e ← parseExpr
  let n ← peek
  match assignOpOf n.tok with
  | some op =>
    let some lv := toLValue e
      | failAt e.pos "invalid assignment target (expected a variable, `a[i]` or `r.f`)"
    bump_
    skipNls
    let v ← parseExpr
    return .assign t.pos lv op v
  | none => return .expr t.pos e

/-- `val x[: T] = e` / `var x[: T] = e` / `val (a, _, c) = e`. -/
partial def parseBinding (mutable : Bool) : P Stmt := do
  let t ← bump
  let kw := if mutable then "var" else "val"
  if (← peekTok) == .lparen then
    if mutable then
      failAt t.pos "tuple patterns bind immutable names: write `val (a, b) = ...`"
    bump_
    let pat : P (Option String) := do
      let (_, n) ← expectIdent "a name or `_` in the tuple pattern"
      pure (if n == "_" then none else some n)
    let pats ← withNl true (commaList .rparen pat)
    if pats.length < 2 then failAt t.pos "a tuple pattern needs at least two names"
    expect_ .assign "`=` and a tuple-valued expression"
    skipNls
    let init ← parseExpr
    return .valTuple t.pos pats init
  let (_, name) ← expectIdent s!"a variable name after `{kw}`"
  let ty ← if (← peekTok) == .colon then bump_; some <$> parseType else pure none
  expect_ .assign s!"`=` and an initial value for `{name}`"
  skipNls
  let init ← parseExpr
  return if mutable then .varDecl t.pos name ty init else .valDecl t.pos name ty init

/-- The sources of a chunk loop after `for (idx,`: `c in X.chunksExact(N), ...` up to `)`. -/
partial def parseChunkSrcs : P (List ChunkSrc) := do
  let one : P ChunkSrc := do
    let (p, c) ← expectIdent "a chunk variable name"
    expect_ (.kw .in) s!"`in` after chunk variable `{c}`"
    let e ← parseExpr
    match e with
    | .methodCall _ recv "chunksExact" [a] => pure (.mk p c recv a.value true false)
    | .methodCall _ recv "chunks" [a] => pure (.mk p c recv a.value false false)
    | .methodCall q recv "elements" [] => pure (.mk p c recv (.intLit q 1 none) true true)
    | _ => failAt e.pos "a chunk loop source is written `X.chunksExact(N)` or `X.elements()` \
        (or `X.chunks(n)` after `par for`)"
  commaList .rparen one

/-- `for (i[: T] in lo until hi) body`, or the chunk loop
`[par | par(gpu)] for (i, c in X.chunksExact(N), ...) body` (v1 §3.3, §10). -/
partial def parseFor (par : ParMode) : P Stmt := do
  let t ← bump
  expect_ .lparen "`(` after `for`"
  let s ← get
  let s := { s with i := skipNlFrom s s.i }
  if (tokAt s (skipNlFrom s (s.i + 1))).tok == .comma then
    let (idx, srcs) ← withNl true do
      let (_, idx) ← expectIdent "the chunk index variable"
      expect_ .comma "`,`"
      pure (idx, ← parseChunkSrcs)
    skipNls
    let body ← if (← peekTok) == .lbrace then (·.2) <$> parseBlock
      else do let st ← parseStmt; pure [st]
    return .forChunks t.pos par idx srcs body
  if par != .seq then
    failAt t.pos "`par for` needs a chunk loop: `par for (i, c in X.chunksExact(N)) { ... }`"
  -- `for ((k, v) in m)` (SPEC-v3 §2.1)
  if (← peekTok) == .lparen then
    let (vs, src) ← withNl true do
      bump_
      let (_, k) ← expectIdent "a key variable name"
      expect_ .comma "`,` between the key and the value names"
      let (_, v) ← expectIdent "a value variable name"
      expect_ .rparen "`)` to close the `(key, value)` pattern"
      expect_ (.kw .in) "`in`"
      let src ← parseExpr
      expect_ .rparen "`)` to close the `for` header"
      pure ([k, v], src)
    skipNls
    let body ← if (← peekTok) == .lbrace then (·.2) <$> parseBlock
      else do let st ← parseStmt; pure [st]
    return .forIn t.pos vs src body
  let (v, ty, lo, hi?) ← withNl true do
    let (_, v) ← expectIdent "a loop variable name"
    let ty ← if (← peekTok) == .colon then bump_; some <$> parseType else pure none
    expect_ (.kw .in) "`in`"
    let lo ← parseExpr
    -- `for (x in e)` iterates a buffer or map (SPEC-v3 §2.1)
    if ty.isNone && (← peekTok) == .rparen then
      bump_
      return (v, ty, lo, none)
    expect_ (.kw .until) "`until` (loops are written `for (i in lo until hi)` or `for (x in buffer)`)"
    let hi ← parseExpr
    expect_ .rparen "`)` to close the `for` header"
    pure (v, ty, lo, some hi)
  skipNls
  if hi?.isSome then parseLoopInv? t.pos
  let body ← if (← peekTok) == .lbrace then (·.2) <$> parseBlock
    else do let st ← parseStmt; pure [st]
  match hi? with
  | some hi => return .forRange t.pos v ty lo hi body
  | none => return .forIn t.pos [v] lo body

/-- The proofs of a loop invariant from its proof token: `proof by T` (both goals), or a
`proof` block of `start by T` / `step by T` lines (`Lexer.invariantBlockMark`). -/
partial def invProofs (p : Pos) (txt : String) : P (Option String × Option String) := do
  if !txt.startsWith Lexer.invariantBlockMark then
    if txt.isEmpty then failAt p "expected tactics after `proof by`"
    return (some txt, some txt)
  let body := (txt.drop Lexer.invariantBlockMark.length).toString
  let mut start : Option String := none
  let mut step : Option String := none
  let mut cur : Option (String × List String) := none
  let flush (cur : Option (String × List String)) (start step : Option String) :
      P (Option String × Option String) := do
    match cur with
    | none => pure (start, step)
    | some (k, ls) =>
      let t := Lexer.trimStr ("\n".intercalate ls.reverse)
      if t.isEmpty then failAt p s!"expected tactics after `{k} by`"
      -- the continuation lines keep their own indentation; the first line's text is trimmed
      if k == "start" then
        if start.isSome then failAt p "two `start by` proofs"
        pure (some t, step)
      else
        if step.isSome then failAt p "two `step by` proofs"
        pure (start, some t)
  for l in body.splitOn "\n" do
    let indented := l.startsWith " " || l.startsWith "\t"
    let t := Lexer.trimStr l
    if !indented && (t.startsWith "start by" || t.startsWith "step by" || t == "start by" || t == "step by") then
      (start, step) ← flush cur start step
      let k := if t.startsWith "start" then "start" else "step"
      let rest := Lexer.trimStr ((t.drop (k.length + 3)).toString)
      cur := some (k, if rest.isEmpty then [] else [rest])
    else if t.isEmpty then
      cur := cur.map fun (k, ls) => (k, "" :: ls)
    else
      match cur with
      | some (k, ls) => cur := some (k, t :: ls)
      | none => failAt p "a loop invariant's `proof` block holds `start by ..` and `step by ..` (or write `proof by T` for both)"
  (start, step) ← flush cur start step
  return (start, step)

/-- `invariant (e) [proof ..]` after a loop header (SPEC-v3 §9.7), recorded for the loop at
`loopPos`; nothing when the next word is not `invariant`. -/
partial def parseLoopInv? (loopPos : Pos) : P Unit := do
  skipNls
  let n ← peek
  unless n.tok == .ident "invariant" do return
  bump_
  if (← get).loopInvs.any (·.1 == loopPos) then failAt n.pos "a loop has one `invariant` clause (join the claims with `&&`)"
  expect_ .lparen "`(` after `invariant`"
  let e ← withNl true do
    let e ← parseExpr
    expect_ .rparen "`)` to close the invariant"
    pure e
  let (pt, j) ← peekPastNl
  let (start, step, pp) ← match pt.tok with
    | .proofText txt =>
      jumpTo (j + 1)
      let (a, b) ← invProofs pt.pos txt
      pure (a, b, pt.pos)
    | _ => pure (none, none, n.pos)
  modify fun s => { s with loopInvs := s.loopInvs.push (loopPos, { pos := n.pos, claim := e, start, step, proofPos := pp }) }
  skipNls

/-- `while (c) decreases (m) body` (SPEC-v2 §5.1); `decreases` is a contextual keyword. Without
the clause the loop is unmeasured (`measure = none`), which Elab accepts only in a
`partial fun` (SPEC-v3 §4.2). -/
partial def parseWhile : P Stmt := do
  let t ← bump
  expect_ .lparen "`(` after `while`"
  let c ← withNl true do
    let c ← parseExpr
    expect_ .rparen "`)` to close the `while` condition"
    pure c
  skipNls
  let n ← peek
  let m ← if n.tok == .ident "decreases" then do
      bump_
      expect_ .lparen "`(` after `decreases`"
      let m ← withNl true do
        let m ← parseExpr
        expect_ .rparen "`)` to close the `decreases` measure"
        pure m
      skipNls
      pure (some m)
    else pure none
  -- `while (c) invariant (e) decreases (m)` (SPEC-v3 §9.7); also after the measure
  parseLoopInv? t.pos
  let m ← if m.isNone && (← peek).tok == .ident "decreases" then do
      bump_
      expect_ .lparen "`(` after `decreases`"
      let m ← withNl true do
        let m ← parseExpr
        expect_ .rparen "`)` to close the `decreases` measure"
        pure m
      skipNls
      pure (some m)
    else pure m
  let body ← if (← peekTok) == .lbrace then (·.2) <$> parseBlock
    else do let st ← parseStmt; pure [st]
  return .whileLoop t.pos c m body

end

def parseGpuAttr : P Gpu.Attr := do
  let t ← peek
  match t.tok with
  | .attr "builtin" (some n) => bump_; return .builtin n
  | .attr kind arg =>
    unless kind == "location" || kind == "binding" || kind == "specialize" do failAt t.pos s!"unexpected GPU attribute `@{kind}`"
    let some n := arg.bind String.toNat? | failAt t.pos s!"`@{kind}` needs an unsigned index"
    bump_
    return match kind with | "location" => .location n | "specialize" => .specialize n | _ => .binding n
  | _ => return .plain

def parseParam (shader := false) : P Param := do
  -- `@constant` may come before or after the interface attribute.
  let isConstant : P Bool := do
    if (← peekTok) == .attr "constant" none then bump_; return true else return false
  let c1 ← isConstant
  let gpuAttr ← if shader then parseGpuAttr else pure .plain
  let gpuConstant := c1 || (← isConstant)
  -- a receiver (SPEC-v3 §3.4): `this` (by value), `&this`, `&mut this`, of type `This`
  let t0 ← peek
  if t0.tok == .amp || t0.tok == .ident "this" then
    let s ← get
    let (mode, k) : BorrowKind × Nat := if t0.tok == .ident "this" then (.own, 0)
      else if (tokAt s (s.i + 1)).tok == .kw .mut then (.refMut, 2) else (.ref, 1)
    if (tokAt s (s.i + k)).tok == .ident "this" && (tokAt s (s.i + k + 1)).tok != .colon then
      jumpTo (s.i + k + 1)
      return { pos := t0.pos, name := "this", mode, ty := .named t0.pos "This" }
  let (p, name) ← expectIdent "a parameter name"
  expect_ .colon s!"`:` and a type after parameter `{name}`"
  let t ← peek
  let mode : BorrowKind ← match t.tok with
    | .amp =>
      bump_
      if (← peekTok) == .kw .mut then bump_; pure .refMut else pure .ref
    | .andAnd => failAt t.pos "`&&`: a parameter cannot borrow a borrow"
    | _ => pure .own
  let ty ← parseType
  if mode != .own then
    if let .fn _ ((.own, rt) :: rest) ret fOnce true := ty then
      failAt t.pos (recvParensHint mode rt rest ret fOnce)
  -- On a host function, `@constant` marks a buffer that `par(gpu) for` kernels read through
  -- the Metal `constant` address space. The shader checker reports its own misuse.
  if gpuConstant && !shader && mode != .ref then
    failAt t.pos "`@constant` marks a read-only `&` buffer parameter"
  -- `name: T = e` (SPEC-v3 §1.2)
  let default ← if (← peekTok) == .assign then do bump_; some <$> parseExpr else pure none
  return { pos := p, name, mode, ty, default, gpuAttr, gpuConstant }

def parseParams (shader := false) : P (List Param) := do
  expect_ .lparen "`(` and the parameter list"
  withNl true (commaList .rparen (parseParam shader))

/-- `(this | &this | &mut this [, params])`: the parameters of an extension function or a
capability member over type `recv` (SPEC-v3 §4.4). -/
def parseRecvParams (p : Pos) (recv : String) (recvTy : Option TypeExpr := none) :
    P (List Param) := do
  expect_ .lparen "`(` and the parameter list"
  withNl true do
    let t ← peek
    let mode : BorrowKind ← match t.tok with
      | .amp =>
        bump_
        if (← peekTok) == .kw .mut then bump_; pure .refMut else pure .ref
      | _ => pure .own
    let (tp, n) ← expectIdent "the receiver `this`, `&this` or `&mut this`"
    unless n == "this" do failAt tp "the first parameter of a member is the receiver `this`, `&this` or `&mut this`"
    let this : Param := { pos := tp, name := "this", mode, ty := recvTy.getD (.named p recv) }
    let t ← peek
    if t.tok == .comma then
      bump_
      pure (this :: (← commaList .rparen parseParam))
    else
      expect_ .rparen "`)` or `,` after the receiver"
      pure [this]


/-! ## Declarations -/

def parseConst : P ConstDecl := do
  let t ← bump
  let (_, name) ← expectIdent "a constant name"
  expect_ .colon s!"`:` and a type after `const {name}` (constants need a type)"
  let ty ← parseType
  expect_ .assign s!"`=` and a value for `const {name}`"
  skipNls
  let value ← parseExpr
  return { pos := t.pos, name, ty, value }

def parseField (allowStageIO := false) : P FieldDecl := do
  let gpuAttr ← if allowStageIO then parseGpuAttr else pure .plain
  -- `private val f: T` (SPEC-v3 §8.1, "Private fields")
  let priv ← match (← peek).tok with
    | .ident "private" => do bump_; pure true
    | _ => pure false
  let t ← peek
  let mutable ← match t.tok with
    | .kw .val => pure false
    | .kw .var => pure true
    | .ident n => failAt t.pos s!"expected `val` before record field `{n}` (write `val {n}: T`)"
    | _ => expected "a record field (`val name: T`)"
  bump_
  let (_, name) ← expectIdent "a field name"
  expect_ .colon s!"`:` and a type after field `{name}`"
  let ty ← parseType
  -- `val f: T = e` (SPEC-v3 §1.2)
  let default ← if (← peekTok) == .assign then do bump_; some <$> parseExpr else pure none
  return { pos := t.pos, name, ty, mutable, default, priv, gpuAttr }

/-- `<A, B>` after the name of a `data` or `enum` (SPEC-v3 §3.2), if present. -/
def parseTypeParams : P (List (Pos × String)) := do
  if (← peekTok) != .lt then return []
  bump_
  let mut out : List (Pos × String) := []
  repeat
    let (tp, tn) ← expectIdent "a type parameter name"
    if (← peekTok) == .colon then
      failAt (← peek).pos "bounds on the type parameters of a type are not allowed; put them on the functions and impls that need them"
    out := out ++ [(tp, tn)]
    if (← peekTok) == .comma then bump_ else break
  expectCloseAngle "`>` to close the type parameters"
  return out

/-- The trait names of `@derive(Eq, Codec<A, B>)`: split at the commas outside `<..>`, each
written as a trait reference is named (`Codec<A, B>`). -/
def deriveNames (arg : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur : List Char := []
  let mut depth : Nat := 0
  for c in arg.toList do
    if c == ',' && depth == 0 then
      out := out.push (String.ofList cur.reverse); cur := []
    else if c.isWhitespace then pure ()
    else
      if c == '<' then depth := depth + 1
      if c == '>' then depth := depth - 1
      cur := (if c == ',' then [' ', ','] else [c]) ++ cur
  out := out.push (String.ofList cur.reverse)
  return out.toList

/-- A trait name in a bound, an `impl` or a supertrait list: `Ord`, or a trait with marker
arguments `Codec<Scale>` (SPEC-v3 §3.4), named by the text `Codec<Scale>`. -/
def parseTraitRef (what : String) : P (Pos × String) := do
  let (p, n) ← expectIdent what
  if (← peekTok) != .lt then return (p, n)
  bump_
  let mut args : List String := []
  repeat
    let (_, a) ← expectIdent s!"a marker type in `{n}<..>`"
    args := args ++ [a]
    if (← peekTok) == .comma then bump_ else break
  expectCloseAngle s!"`>` to close `{n}<..>`"
  return (p, s!"{n}<{", ".intercalate args}>")

/-- Merge trait bound lists by type parameter name, preserving trait order without duplicates. -/
def mergeBounds (base extra : List (String × List String)) : List (String × List String) :=
  extra.foldl (fun acc (v, bs) =>
    if acc.any (·.1 == v) then
      acc.map fun (k, cur) => if k == v then (k, (cur ++ bs).eraseDups) else (k, cur)
    else acc ++ [(v, bs.eraseDups)]) base

/-- Optional `where T: Tr1 + Tr2, U: Codec<Scale>` clause after a `fun` or `impl` header
(SPEC-v3 §3.2). -/
def parseWhereBounds (tparams : List (Pos × String)) (what : String) :
    P (List (String × List String)) := do
  let (wt, wk) ← peekPastNl
  unless wt.tok == .ident "where" do return []
  jumpTo (wk + 1)
  skipNls
  let mut out : List (String × List String) := []
  repeat
    let (tp, tn) ← expectIdent "a type parameter name after `where`"
    unless tparams.any (·.2 == tn) do
      failAt tp s!"unknown type parameter `{tn}` in `where` clause of {what}"
    expect_ .colon s!"`:` and a trait bound after `{tn}` in `where` clause"
    let mut bs : List String := [(← parseTraitRef "a trait name after `:`").2]
    while (← peekTok) == .plus do
      bump_
      bs := bs ++ [(← parseTraitRef "a trait name after `+`").2]
    out := mergeBounds out [(tn, bs)]
    let (nt, nk) ← peekPastNl
    if nt.tok == .comma then
      jumpTo (nk + 1)
      skipNls
      let s ← get
      let nextIsBound := match (tokAt s s.i).tok, (tokAt s (s.i + 1)).tok with
        | .ident _, .colon => true
        | _, _ => false
      unless nextIsBound do break
    else break
  return out

/-- `fun name(params)[: T] contract* body` (`fun` not yet consumed; `start` = first keyword).
Contract clauses (`requires e`, `ensures e [proof by ...]`, v1 §6) sit between the signature
and the body, one per line. -/
def parseFun (start : Pos) (isExport isExtern : Bool) (isInline : Bool := false)
    (recv : Option String := none) (inTrait : Bool := false)
    (implRecvTy : Option TypeExpr := none) (implTps : List (Pos × String) := []) (gpuStage : Option Gpu.Stage := none) : P FunDecl := do
  let after := if isExport then "after `export`" else if isExtern then "after `extern`"
    else if isInline then "after `inline`" else ""
  expect_ (.kw .fun) s!"`fun` {after}"
  -- `fun <T, U> f(..)` (SPEC-v3 §3.2)
  let mut tparams : List (Pos × String) := []
  let mut bounds : List (String × List String) := []
  if (← peekTok) == .lt then
    bump_
    repeat
      let (tp, tn) ← expectIdent "a type parameter name"
      if (← peekTok) == .colon then
        -- `T: A + B` (SPEC-v3 §3.4)
        bump_
        let mut bs : List String := [(← parseTraitRef "a trait name after `:`").2]
        while (← peekTok) == .plus do
          bump_
          bs := bs ++ [(← parseTraitRef "a trait name after `+`").2]
        bounds := bounds ++ [(tn, bs)]
      tparams := tparams ++ [(tp, tn)]
      if (← peekTok) == .comma then bump_ else break
    expectCloseAngle "`>` to close the type parameters"
  let (np, name) ← expectIdent "a function name"
  -- an extension function `fun R.m(&this, ...)` (SPEC-v3 §4.4: the meaning of a capability
  -- member) is the function `R$m` whose first parameter is `this: R`
  -- a receiver type with arguments, `fun Array<U8, 32>.f(this)` (SPEC-v3 §1.2): the
  -- function `Array$f` whose receiver has exactly that type; `fun <T> Box<T>.m(this, ..)`
  -- (SPEC-v3 §3.11 P2): an extension of a generic type, a generic function
  let recvTy ← if recv.isNone && (← peekTok) == .lt then do
      let s ← get
      jumpTo (s.i - 1)
      let rt ← parseType
      unless (← peekTok) == .dot do
        failAt np s!"expected `.` and a member name after the receiver type of `fun {name}<..>.f(..)` (type parameters go before the name: `fun <T> f(..)`)"
      pure (some rt)
    else pure none
  let (name, params) ← if (← peekTok) == .dot then do
      if let some r := recv then
        failAt np s!"inside `{r}`'s body or `impl {r}`, write `fun m(..)` without repeating `{name}.`"
      bump_
      let (_, m) ← expectIdent s!"a member name after `{name}.`"
      pure (name ++ "$" ++ m, ← parseRecvParams np name recvTy)
    else match recv with
      | some r => pure (name, ← parseRecvParams np r implRecvTy)
      | none => pure (name, ← parseParams gpuStage.isSome)
  -- the result type may start the next line (`fun f(...)\n    : (U64, Bool) {`)
  let (rt, rk) ← peekPastNl
  let ret ← if rt.tok == .colon then do jumpTo (rk + 1); some <$> parseType else pure none
  -- `models g` (SPEC-v3 §4.7), only on a `pure extern` (checked by Elab)
  let (mt, mk) ← peekPastNl
  let models ← if mt.tok == .ident "models" then do
      jumpTo (mk + 1)
      let (gp, g) ← expectIdent "the name of the model function after `models`"
      pure (some (gp, g))
    else pure none
  -- `where T: Codec<Scale>` after the signature (SPEC-v3 §3.2)
  let whereBs ← parseWhereBounds (implTps ++ tparams) s!"`{name}`"
  bounds := mergeBounds bounds whereBs
  let mut reqs : Array (Pos × Expr) := #[]
  let mut enss : Array EnsuresDecl := #[]
  let mut existsProof : Option (Pos × String) := none
  let mut dec : List Expr := []
  let mut decPos : Pos := {}
  repeat
    let (c, k) ← peekPastNl
    match c.tok with
    | .ident "decreases" =>
      -- SPEC-v3 §3.7: `decreases (m)` or `decreases (m1, m2)` (lexicographic)
      if !dec.isEmpty then failAt c.pos s!"`{name}` has two `decreases` clauses"
      jumpTo (k + 1)
      let lp ← peek
      unless lp.tok == .lparen do
        failAt lp.pos "expected `(` after `decreases`: `decreases (m)` or `decreases (m1, m2)`"
      let m ← parseExpr
      dec := match m with
        | .tuple _ es => es
        | e => [e]
      decPos := c.pos
    | .ident "requires" =>
      jumpTo (k + 1)
      skipNls
      reqs := reqs.push (c.pos, ← withoutTrailing parseExpr)
    | .ident "ensures" =>
      if let some (ep, _) := existsProof then
        failAt ep "`exists by` must follow the last `ensures` clause: it proves that a result meeting all of them exists"
      jumpTo (k + 1)
      skipNls
      let claim ← withoutTrailing parseExpr
      let (pt, kp) ← peekPastNl
      -- `ensures P exists by <tactics>` (SPEC-v3 §4.7), on a `pure extern` only
      if let .proofText txt := pt.tok then
        if txt.startsWith Lexer.existsMark then
          let txt := (txt.drop Lexer.existsMark.length).toString
          unless isExtern do
            failAt pt.pos "`exists by` proves an extern's `ensures` satisfiable; it is only allowed on a `pure extern fun`"
          if txt.isEmpty then failAt pt.pos "expected Lean tactics after `exists by`"
          jumpTo (kp + 1)
          enss := enss.push { pos := c.pos, claim }
          existsProof := some (pt.pos, txt)
          continue
      match pt.tok with
      | .proofText txt =>
        jumpTo (kp + 1)
        if txt.isEmpty then failAt pt.pos "expected Lean tactics after `proof by`"
        enss := enss.push { pos := c.pos, claim, proof := some txt, proofPos := pt.pos }
      | _ => enss := enss.push { pos := c.pos, claim }
    | _ => break
  let requires := reqs.toList
  let ensures := enss.toList
  let (n, j) ← peekPastNl
  if isExtern then
    let st ← get
    let symForm := n.tok == .assign && recv.isSome &&
      (match (tokAt st (skipNlFrom st (j + 1))).tok with | .strLit .. => true | _ => false)
    if n.tok == .lbrace || (n.tok == .assign && !symForm) then
      failAt n.pos s!"`extern fun {name}` cannot have a body"
    return { pos := start, name, params, ret, body := .none, isExport, isExtern, requires, ensures,
             decreases := dec, decreasesPos := decPos, models, tparams, bounds, existsProof }
  if let some (gp, _) := models then failAt gp "`models` is only allowed on a `pure extern fun`"
  -- a trait method without a default body (SPEC-v3 §3.4)
  if inTrait && n.tok != .assign && n.tok != .lbrace then
    return { pos := start, name, params, ret, body := .none, requires, ensures,
             decreases := dec, decreasesPos := decPos, tparams, bounds, traitReq := true }
  let outerInvs := (← get).loopInvs
  modify fun s => { s with loopInvs := #[] }
  let mut sharedVars : List Param := []
  let body ← match n.tok with
    | .assign =>
      jumpTo (j + 1)
      skipNls
      let e ← parseExpr
      pure (FunBody.expr e)
    | .lbrace =>
      jumpTo j
      let ob ← expect .lbrace "`{`"
      skipSeps
      while (← peekTok) == .attr "shared" none do
        let attr ← bump
        unless gpuStage == some .compute do failAt attr.pos "`@shared` requires a compute entry point"
        expect_ (.kw .var) "`var` after `@shared`"
        let (pos, name) ← expectIdent "a workgroup array name"
        expect_ .colon "a type for the workgroup array"
        let ty ← parseType
        sharedVars := sharedVars ++ [{ pos, name, ty }]
        unless (← peekTok) matches .semi | .newline | .rbrace do expected "a newline after the shared array"
        skipSeps
      pure (FunBody.block ob.pos (← parseStmtsUntilClose ob.pos))
    | _ => failAt n.pos s!"expected `=` or `{"{"}` to start the body of `{name}`, got \
        {n.tok.describe}"
  let loopInvs := (← get).loopInvs.toList
  modify fun s => { s with loopInvs := outerInvs }
  return { pos := start, name, params, ret, body, isExport, isExtern, isInline, requires, ensures,
           decreases := dec, decreasesPos := decPos, tparams, bounds, loopInvs, gpuStage, sharedVars }

/-- One method of an inherent `impl Head { .. }` block: `fun`, `inline fun`, `partial fun`,
`unsafe [partial] fun`, `suspend fun`, `const fun`, `comptime [partial] fun`, or
`operator fun`. Expands to `headName$method` with the impl's type parameters and bounds. -/
def parseInherentImplMethod (headName : String) (headTy : TypeExpr)
    (implTps : List (Pos × String)) (implBounds : List (String × List String)) : P FunDecl := do
  let n ← peek
  let mut isInline := false
  let mut isPartial := false
  let mut isUnsafe := false
  let mut isSuspend := false
  let mut isConst := false
  let mut isComptime := false
  let mut isOperator := false
  match n.tok with
  | .ident "private" | .ident "internal" | .ident "transparent" =>
    failAt n.pos s!"visibility modifier `{n.tok.describe}` applies to top-level named declarations, not to methods inside `impl`"
  | .ident "inline" => bump_; isInline := true
  | .ident "partial" => bump_; isPartial := true
  | .ident "unsafe" =>
    bump_; isUnsafe := true
    if (← peekTok) == .ident "partial" then bump_; isPartial := true
  | .ident "suspend" => bump_; isSuspend := true
  | .kw .const => bump_; isConst := true
  | .ident "comptime" =>
    bump_; isComptime := true
    if (← peekTok) == .ident "partial" then bump_; isPartial := true
  | .ident "operator" => bump_; isOperator := true
  | .kw .fun => pure ()
  | _ =>
    failAt n.pos s!"expected `fun` or `{"}"}` in `impl {headName}`, got {n.tok.describe}"
  unless (← peekTok) == .kw .fun do
    failAt (← peek).pos s!"expected `fun` in `impl {headName}`, got {(← peekTok).describe}"
  let f ← withNl false (parseFun n.pos false false isInline (some headName) false (some headTy) implTps)
  if isOperator then
    if ["Bool", "U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128", "Vec"].contains headName then
      failAt f.pos s!"no operator may be declared for the built-in type `{headName}` (SPEC-v3 §3.4)"
    let ops := ["plus", "minus", "times", "div", "rem", "unaryMinus", "get", "set"]
    unless ops.contains f.name do
      failAt f.pos s!"`{f.name}` is not an overloadable operator; they are {ops} (`==` comes from `Eq`, `<` from `Ord`)"
  for (mp, mn) in f.tparams do
    if implTps.any (·.2 == mn) then
      failAt mp s!"method `{f.name}` redeclares type parameter `{mn}` from `impl`"
  return { f with
    name := headName ++ "$" ++ f.name,
    tparams := implTps ++ f.tparams,
    bounds := mergeBounds implBounds f.bounds,
    isPartial := f.isPartial || isPartial,
    isUnsafe := f.isUnsafe || isUnsafe,
    isSuspend := f.isSuspend || isSuspend,
    isConst := f.isConst || isConst,
    isComptime := f.isComptime || isComptime,
    isOperator := f.isOperator || isOperator }

/-- One member function of a `data`, `enum` or `value class` body (SPEC-v3 §1.2): `fun f(this,
..)` (also `inline fun`), the function `Name$f` whose first parameter is the receiver. -/
def parseMemberFun (name : String) : P FunDecl := do
  let n ← peek
  let isInline := n.tok == .ident "inline"
  if isInline then bump_
  unless (← peekTok) == .kw .fun do
    failAt n.pos s!"a member of `{name}` is `fun f(this, ..)`"
  let f ← withNl false (parseFun n.pos false false isInline (some name))
  return { f with name := name ++ "$" ++ f.name }

/-- `{ member* }` after a `data`, `enum` or `value class` header (the `{` not yet consumed);
the closing `}` is consumed. -/
def parseMembers (name : String) : P (List FunDecl) := do
  let ob ← expect .lbrace s!"`{"{"}` and the members of `{name}`"
  withNl false do
    let mut ms : Array FunDecl := #[]
    repeat
      skipSeps
      let n ← peek
      if n.tok == .rbrace then bump_; break
      if n.tok == .eof then failAt n.pos s!"expected `{"}"}` to close the body of `{name}` opened at {ob.pos}"
      ms := ms.push (← parseMemberFun name)
    return ms.toList

def parseData : P DataDecl := do
  let t ← bump
  let (_, name) ← expectIdent "a record name after `data`"
  let tparams ← parseTypeParams
  expect_ .lparen s!"`(` and the field list (`data {name}(val f: T, ...)`)"
  let fields ← withNl true (commaList .rparen (parseField true))
  -- `: Tr by f, Tr2 by f` (SPEC-v3 §3.4): delegation to the single field
  let mut delegates : List (Pos × String × String) := []
  if (← peekTok) == .colon then
    bump_
    repeat
      let (tp, tr) ← expectIdent "a trait name after `:`"
      let bt ← peek
      unless bt.tok == .ident "by" do
        failAt bt.pos s!"expected `by` and a field after `{tr}` (`data {name}(..) : {tr} by field`)"
      bump_
      let (_, f) ← expectIdent "the field to delegate to"
      delegates := delegates ++ [(tp, tr, f)]
      if (← peekTok) == .comma then bump_ else break
  let members ← if (← peekTok) == .lbrace then parseMembers name else pure []
  return { pos := t.pos, name, fields, tparams, delegates, members }

/-- `value class Name[<T, ..>](val v: T) [requires e]* [{ member* }]` (SPEC-v3 §1.1, §3.2),
at `value`. -/
def parseValueClass : P DataDecl := do
  let t ← bump
  bump_ -- `class`
  let (_, name) ← expectIdent "a class name after `value class`"
  let tparams ← parseTypeParams
  expect_ .lparen s!"`(` and the field of `value class {name}` (`value class {name}(val v: T)`)"
  let fields ← withNl true (commaList .rparen parseField)
  unless fields.length == 1 do
    failAt t.pos s!"`value class {name}` has exactly one field: `value class {name}(val v: T)`"
  if fields.any (·.mutable) then failAt t.pos s!"the field of `value class {name}` is a `val`"
  let mut reqs : Array (Pos × Expr) := #[]
  repeat
    let (c, k) ← peekPastNl
    unless c.tok == .ident "requires" do break
    jumpTo (k + 1)
    skipNls
    reqs := reqs.push (c.pos, ← withoutTrailing parseExpr)
  let (b, k) ← peekPastNl
  let members ← if b.tok == .lbrace then do jumpTo k; parseMembers name else pure []
  return { pos := t.pos, name, fields, tparams, isValue := true, requires := reqs.toList, members }

/-- `enum Name[: Repr] { V1, V2(val f: T), V3 = 4, ... }` (SPEC-v3 §1.1). -/
def parseEnum : P EnumDecl := do
  let t ← bump
  let (_, name) ← expectIdent "an enum name after `enum`"
  let tparams ← parseTypeParams
  let repr ← if (← peekTok) == .colon then bump_; some <$> parseType else pure none
  skipNls
  let ob ← expect .lbrace s!"`{"{"}` and the variants of `enum {name}`"
  withNl true do
    let mut vs : Array VariantDecl := #[]
    repeat
      let n ← peek
      if n.tok == .rbrace then bump_; break
      if n.tok == .eof then
        failAt n.pos s!"expected `{"}"}` to close the enum opened at {ob.pos}, got end of file"
      let (vp, vn) ← expectIdent "a variant name"
      let fields ← if (← peekTok) == .lparen then
          bump_; commaList .rparen parseField
        else pure []
      let discr ← if (← peekTok) == .assign then do
          bump_
          let d ← peek
          match d.tok with
          | .intLit v _ _ => bump_; pure (some v)
          | _ => expected "an integer discriminant"
        else pure none
      vs := vs.push { pos := vp, name := vn, fields, discr }
      let c ← peek
      if c.tok == .comma then bump_
      else if c.tok == .rbrace then bump_; break
      else if c.tok == .kw .fun || c.tok == .ident "inline" then pure ()
      else failAt c.pos s!"expected `,` or `{"}"}` after variant `{vn}`, got {c.tok.describe}"
      -- member functions after the variants (SPEC-v3 §1.1)
      let c ← peek
      if c.tok == .kw .fun || c.tok == .ident "inline" then
        let mut ms : Array FunDecl := #[]
        repeat
          let n ← peek
          if n.tok == .rbrace then bump_; break
          if n.tok == .eof then
            failAt n.pos s!"expected `{"}"}` to close the enum opened at {ob.pos}, got end of file"
          ms := ms.push (← parseMemberFun name)
          withNl false skipSeps
        if vs.isEmpty then failAt t.pos s!"`enum {name}` needs at least one variant"
        return { pos := t.pos, name, repr, variants := vs.toList, members := ms.toList,
                 tparams }
    if vs.isEmpty then failAt t.pos s!"`enum {name}` needs at least one variant"
    return { pos := t.pos, name, repr, variants := vs.toList, tparams }

def parseLaw : P LawDecl := do
  let t ← bump
  let (_, name) ← expectIdent "a law name"
  let params ← if (← peekTok) == .lparen then parseParams else pure []
  expect_ .colon s!"`:` and the claim (`law {name}(params): <Bool expression>`)"
  skipNls
  let claim ← parseExpr
  let (n, j) ← peekPastNl
  match n.tok with
  | .proofText txt =>
    if txt.startsWith Lexer.existsMark then
      failAt n.pos "`exists by` follows the `ensures` of a `pure extern fun`; a law is proven with `proof by`"
    jumpTo (j + 1)
    if txt.isEmpty then failAt n.pos "expected Lean tactics after `proof by`"
    return { pos := t.pos, name, params, claim, proof := some txt, proofPos := n.pos }
  | _ => return { pos := t.pos, name, params, claim }

/-- `test "name" [(params)] { body }` (SPEC-v3 §8.11; `test` is contextual: a top-level
`test` followed by a string literal). The name is a plain string, without `${..}`. -/
def parseTest : P LawDecl := do
  let t ← bump
  let n ← bump
  let name ← match n.tok with
    | .strLit [bytes] [] =>
      match String.fromUTF8? (ByteArray.mk (bytes.map (·.toUInt8)).toArray) with
      | some s => if s.trimAscii.isEmpty then failAt n.pos "a test needs a name: `test \"what it checks\" { .. }`" else pure s
      | none => failAt n.pos "a test's name must be UTF-8 text"
    | _ => failAt n.pos "a test's name is plain text, without `${..}`"
  let params ← if (← peekTok) == .lparen then parseParams else pure []
  skipNls
  let (bp, ss) ← parseBlock
  return { pos := t.pos, name, params, claim := .block bp ss, test := true }

/-- `instance X = Name(e1, ..., ek)` (v2 §3.1; `instance` already seen, not consumed). -/
def parseInstance : P InstanceDecl := do
  let t ← bump
  let (_, name) ← expectIdent "an instance name after `instance`"
  expect_ .assign s!"`=` and a module application (`instance {name} = Module(args)`)"
  skipNls
  let (mp, module) ← expectIdent "a module name"
  expect_ .lparen s!"`(` and the arguments of module `{module}`"
  let args ← withNl true (commaList .rparen parseExpr)
  return { pos := t.pos, name, modulePos := mp, module, args }

private def workgroupDims (p : Pos) (arg : Option String) : P (List Nat) := do
  let some a := arg | failAt p "`@workgroup_size` needs one to three dimensions"
  let some dims := (a.splitOn ",").mapM (fun n => n.trimAscii.toString.toNat?)
    | failAt p "invalid workgroup dimension"
  if dims.isEmpty || dims.length > 3 || dims.contains 0 then failAt p "expected one to three positive workgroup dimensions"
  return dims

partial def parseDecl : P Decl := do
  let t ← peek
  match t.tok with
  | .kw .const =>
    -- `const fun` (v2 §3.1)
    let s ← get
    if (tokAt s (s.i + 1)).tok == .kw .fun then
      bump_
      return .func { (← parseFun t.pos false false) with isConst := true }
    return .const (← parseConst)
  | .ident "module" =>
    -- `module Name(params) { decls }` (v2 §3.1); `module` is contextual
    bump_
    let (_, name) ← expectIdent "a module name after `module`"
    let params ← parseParams
    skipNls
    expect_ .lbrace s!"`{"{"}` and the declarations of module `{name}`"
    let mut ds : Array Decl := #[]
    repeat
      skipSeps
      let n ← peek
      if n.tok == .rbrace then bump_; break
      if n.tok == .eof then failAt n.pos s!"expected `{"}"}` to close module `{name}`"
      let d ← parseDecl
      match d with
      | .module p .. => failAt p "a module cannot contain another `module`"
      | .inst d => failAt d.pos "`instance` is only allowed at top level, not inside a module"
      | .func f =>
        if f.isExport then
          failAt f.pos s!"`export` is not allowed inside a module: write the export at top level and call `X.{f.name}`"
        if f.isExtern then failAt f.pos "`extern` is not allowed inside a module"
      | _ => pure ()
      ds := ds ++ d.expandMembers
      let n ← peek
      match n.tok with
      | .newline | .semi | .rbrace => pure ()
      | _ => failAt n.pos s!"expected a newline after the declaration, got {n.tok.describe}"
    return .module t.pos name params ds.toList
  | .ident "instance" => return .inst (← parseInstance)
  | .ident "type" =>
    -- `type E = T` (SPEC-v3 §16.9.2); `type` is contextual, a module member only
    bump_
    let (_, name) ← expectIdent "a type name after `type`"
    expect_ .assign s!"`=` and the type `{name}` names (`type {name} = Array<U64, N>`)"
    skipNls
    return .typeAlias t.pos name (← parseType)
  | .ident "operator" =>
    -- `operator fun H.plus(this, other: H): H` (SPEC-v3 §3.4); `operator` is contextual
    bump_
    let n ← peek
    unless n.tok == .kw .fun do failAt n.pos "`operator` must be followed by `fun H.op(..)`"
    let f ← parseFun t.pos false false
    let some k := f.name.toList.findIdx? (· == '$')
      | failAt f.pos s!"an operator is declared on a type: `operator fun H.{f.name}(this, ..)`"
    let opName := (f.name.drop (k + 1)).toString
    let headName := (f.name.take k).toString
    if ["Bool", "U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128", "Vec"].contains headName then
      failAt f.pos s!"no operator may be declared for the built-in type `{headName}` (SPEC-v3 §3.4)"
    let ops := ["plus", "minus", "times", "div", "rem", "unaryMinus", "get", "set"]
    unless ops.contains opName do
      failAt f.pos s!"`{opName}` is not an overloadable operator; they are {ops} (`==` comes from `Eq`, `<` from `Ord`)"
    return .func { f with isOperator := true }
  | .ident "trait" =>
    -- `trait Name { fun .. }` (SPEC-v3 §3.4); `trait` is contextual
    bump_
    let (_, name) ← expectIdent "a trait name after `trait`"
    -- `trait Codec<F>` (SPEC-v3 §3.4): marker type parameters
    let tps ← parseTypeParams
    -- `trait Ord : Eq + Show` (SPEC-v3 §3.4)
    let mut supers : List String := []
    if (← peekTok) == .colon then
      bump_
      supers := [(← parseTraitRef "a supertrait name after `:`").2]
      while (← peekTok) == .plus do
        bump_
        supers := supers ++ [(← parseTraitRef "a supertrait name after `+`").2]
    skipNls
    expect_ .lbrace s!"`{"{"}` and the methods of trait `{name}`"
    let mut ms : Array FunDecl := #[]
    let mut laws : Array LawDecl := #[]
    repeat
      skipSeps
      let n ← peek
      if n.tok == .rbrace then bump_; break
      match n.tok with
      | .kw .fun => ms := ms.push (← parseFun n.pos false false false none true)
      | .kw .law => laws := laws.push (← parseLaw)
      | .kw .const =>
        -- `const SIZE: U64` (SPEC-v3 §3.4): the method `SIZE()` every impl gives
        bump_
        let (cp, cn) ← expectIdent "a constant name"
        expect_ .colon s!"`:` and the type of `const {cn}`"
        let ty ← parseType
        ms := ms.push { pos := cp, name := cn, params := [], ret := some ty, body := .none,
                        traitReq := true, assocConst := true }
      | _ => failAt n.pos s!"expected `fun`, `const`, `law` or `{"}"}` in trait `{name}`, got {n.tok.describe}"
    return .trait { pos := t.pos, name, methods := ms.toList, supers, laws := laws.toList, tparams := tps }
  | .ident "impl" =>
    -- `impl Trait for Head { fun .. }` (SPEC-v3 §3.4) or inherent `impl Head { fun .. }`
    bump_
    -- `impl<T: B> Tr for H<T>` / `impl<T: B> H<T>`: a generic impl; blanket impls are never allowed
    let mut tps : List (Pos × String) := []
    let mut bounds : List (String × List String) := []
    let lt ← peek
    if lt.tok == .lt then
      bump_
      repeat
        let (tp, tn) ← expectIdent "a type parameter name"
        tps := tps ++ [(tp, tn)]
        if (← peekTok) == .colon then
          bump_
          let mut bs : List String := [(← parseTraitRef "a trait name").2]
          while (← peekTok) == .plus do
            bump_
            bs := bs ++ [(← parseTraitRef "a trait name").2]
          bounds := bounds ++ [(tn, bs)]
        if (← peekTok) == .comma then bump_ else break
      expectCloseAngle "`>` to close the impl's type parameters"
    -- Distinguish inherent `impl Head { .. }` from trait `impl Trait for Head { .. }`.
    let headStart ← get
    let inherent? : Option TypeExpr ← try
        let ty ← parseType
        let (nx, _) ← peekPastNl
        if nx.tok == .lbrace || nx.tok == .ident "where" then pure (some ty) else pure none
      catch _ => pure none
    if let some head := inherent? then
      let headName ← match head with
        | .named hp h =>
          if tps.any (·.2 == h) then
            failAt hp s!"`impl<..> {h}` with `{h}` a type parameter is not allowed; implement methods on a concrete or generic type"
          pure h
        | .app _ h _ => pure h
        | .array _ _ _ => pure "Array"
        | _ => failAt head.pos "expected a type name (such as `Ui`, `Box<T>`, or `Array<U8, 32>`) in `impl`"
      let whereBs ← parseWhereBounds tps s!"`impl {headName}`"
      bounds := mergeBounds bounds whereBs
      skipNls
      let ob ← expect .lbrace s!"`{"{"}` and the methods of `impl {headName}`"
      let ms ← withNl false do
        let mut ms : Array FunDecl := #[]
        repeat
          skipSeps
          let n ← peek
          if n.tok == .rbrace then bump_; break
          if n.tok == .eof then
            failAt n.pos s!"expected `{"}"}` to close `impl {headName}` opened at {ob.pos}"
          ms := ms.push (← parseInherentImplMethod headName head tps bounds)
        return ms.toList
      return .impl { pos := t.pos, trait := "", head, methods := ms, tparams := tps, bounds }
    set headStart
    let (_, tr) ← parseTraitRef "a trait name after `impl`"
    expect_ (.kw .for) s!"`for` (trait impl) or `{"{"}` (inherent impl) after `{tr}`"
    let head ← parseType
    if let .named _ h := head then
      if tps.any (·.2 == h) then
        failAt lt.pos s!"`impl {tr} for {h}` with `{h}` a type parameter is a blanket impl; blanket impls are never allowed (SPEC-v3 §3.4 rule 3)"
    let whereBs ← parseWhereBounds tps s!"`impl {tr}`"
    bounds := mergeBounds bounds whereBs
    skipNls
    expect_ .lbrace s!"`{"{"}` and the methods of `impl {tr}`"
    let mut ms : Array FunDecl := #[]
    let mut laws : Array (Pos × String × String × Pos) := #[]
    repeat
      skipSeps
      let n ← peek
      if n.tok == .rbrace then bump_; break
      match n.tok with
      | .kw .fun => ms := ms.push (← parseFun n.pos false false (implTps := tps))
      | .kw .const =>
        -- `const SIZE: U64 = e` (SPEC-v3 §3.4): the method `SIZE()` of this impl
        bump_
        let (cp, cn) ← expectIdent "a constant name"
        expect_ .colon s!"`:` and the type of `const {cn}`"
        let ty ← parseType
        expect_ .assign s!"`=` and the value of `const {cn}`"
        skipNls
        let v ← parseExpr
        ms := ms.push { pos := cp, name := cn, params := [], ret := some ty, body := .expr v,
                        assocConst := true }
      | .kw .law =>
        -- `law name proof by ..`: the proof of a trait law for this impl
        bump_
        let (lp, ln) ← expectIdent "the name of a law of the trait"
        let pt ← peek
        match pt.tok with
        | .proofText txt =>
          bump_
          laws := laws.push (lp, ln, txt, pt.pos)
        | _ => failAt pt.pos s!"expected `proof by <tactics>` after `law {ln}` in `impl {tr}` (the claim is the trait's)"
      | _ => failAt n.pos s!"expected `fun`, `const`, `law` or `{"}"}` in `impl {tr}`, got {n.tok.describe}"
    return .impl { pos := t.pos, trait := tr, head, methods := ms.toList, tparams := tps,
                   bounds, laws := laws.toList }
  | .kw .data => return .data (← parseData)
  | .kw .enum => return .enum (← parseEnum)
  | .kw .fun => return .func (← parseFun t.pos false false)
  | .kw .export =>
    bump_
    -- `export partial fun` (SPEC-v3 §4.2)
    let s ← get
    if (tokAt s s.i).tok == .ident "partial" && (tokAt s (s.i + 1)).tok == .kw .fun then
      bump_
      return .func { (← parseFun t.pos true false) with isPartial := true }
    -- `export unsafe fun` (SPEC-v3 §11.4)
    if (tokAt s s.i).tok == .ident "unsafe" && (tokAt s (s.i + 1)).tok == .kw .fun then
      bump_
      return .func { (← parseFun t.pos true false) with isUnsafe := true }
    -- `export suspend fun` (SPEC-v3 §10.2)
    if (tokAt s s.i).tok == .ident "suspend" && (tokAt s (s.i + 1)).tok == .kw .fun then
      bump_
      return .func { (← parseFun t.pos true false) with isSuspend := true }
    return .func (← parseFun t.pos true false)
  | .kw .extern => bump_; return .func (← parseFun t.pos false true)
  | .kw .law => return .law (← parseLaw)
  | .ident "test" =>
    let s ← get
    match (tokAt s (s.i + 1)).tok with
    | .strLit .. => return .law (← parseTest)
    | _ => expected "a declaration (`test` starts a test only before its name, `test \"name\" { .. }`)"
  | .attr "ray" arg =>
    if arg.isSome then failAt t.pos "`@ray` takes no arguments"
    bump_
    skipNls
    if (← peekTok) == .kw .fun then return .func (← parseFun t.pos false false (gpuStage := some .compute))
    match ← parseDecl with
    | .func f =>
      unless [some Gpu.Stage.compute, some .fragment, some .vertex].contains f.gpuStage do
        failAt t.pos "`@ray` requires a GPU entry point"
      return .func f
    | _ => failAt t.pos "expected a ray-query entry point"
  | .attr "workgroup_size" arg =>
    let dims ← workgroupDims t.pos arg
    bump_
    skipNls
    match ← parseDecl with
    | .func f =>
      unless f.gpuStage == some .compute && f.workgroup.isEmpty do failAt t.pos "`@workgroup_size` applies once, before `@compute`"
      return .func { f with workgroup := dims }
    | _ => failAt t.pos "expected `@compute fun`"
  | .attr "vertex" arg | .attr "fragment" arg | .attr "compute" arg | .attr "gpu" arg =>
    if arg.isSome then failAt t.pos "shader stage attributes take no arguments"
    let st := match t.tok with
      | .attr "vertex" _ => Gpu.Stage.vertex | .attr "fragment" _ => .fragment
      | .attr "compute" _ => .compute | _ => .helper
    bump_
    skipNls
    if st == .helper && (← peekTok) == .kw .data then
      let d ← parseData
      unless d.members.isEmpty do failAt d.pos "shader records cannot declare methods"
      return .data { d with gpu := true }
    let dims ← match ← peekTok with
      | .attr "workgroup_size" a => do
        unless st == .compute do failAt t.pos "`@workgroup_size` requires a compute entry point"
        let ns ← workgroupDims (← peek).pos a
        bump_
        skipNls
        pure ns
      | _ => pure []
    return .func { (← parseFun t.pos false false (gpuStage := some st)) with workgroup := dims }
  | .attr "hw" arg =>
    -- `@hw("name")` on the next `fun` (v1 §8; accepted only in the prelude, see `Driver.parse`)
    bump_
    let some name := arg | failAt t.pos "`@hw` needs the intrinsic's name: `@hw(\"name\")`"
    skipNls
    let n ← peek
    unless n.tok == .kw .fun do failAt n.pos "`@hw(..)` must be followed by `fun`"
    return .func { (← parseFun t.pos false false) with hw := some name }
  | .attr "native" arg =>
    -- `@native(g)` on the next `fun` (SPEC-v1 §8.5; accepted only in the prelude and in
    -- package `std`, see `Driver.finishParse` and `Pkg.resolve`)
    bump_
    let some name := arg | failAt t.pos "`@native` needs the name of the alternative: `@native(name)`"
    skipNls
    let n ← peek
    unless n.tok == .kw .fun do failAt n.pos "`@native(..)` must be followed by `fun`"
    return .func { (← parseFun t.pos false false) with native := some (t.pos, name) }
  | .attr "limits" _ =>
    -- `@limits(heap = N unit, stack = N unit)` (SPEC-v3 §2.1)
    bump_
    expect_ .lparen "`(` after `@limits`"
    let mut heap : Option Nat := none
    let mut stack : Option Nat := none
    repeat
      let (q, key) ← expectIdent "`heap` or `stack` in `@limits(..)`"
      unless key == "heap" || key == "stack" do failAt q s!"`@limits` sets `heap` and `stack`, not `{key}`"
      if (key == "heap" && heap.isSome) || (key == "stack" && stack.isSome) then
        failAt q s!"`{key}` is set twice in `@limits`"
      expect_ .assign s!"`=` after `{key}`"
      let n ← peek
      let .intLit v none _ := n.tok | failAt n.pos "expected a size such as `64 MiB`"
      bump_
      let (u, unit) ← expectIdent "a unit (`B`, `KiB` or `MiB`)"
      let mult ← match unit with
        | "B" => pure 1 | "KiB" => pure 1024 | "MiB" => pure (1024 * 1024)
        | _ => failAt u s!"unknown unit `{unit}` (`B`, `KiB` or `MiB`)"
      if key == "heap" then heap := some (v * mult) else stack := some (v * mult)
      if (← peekTok) == .comma then bump_ else break
    expect_ .rparen "`)` to close `@limits(..)`"
    return .limits t.pos heap stack
  | .attr "sandbox" _ =>
    -- `@sandbox(connect = [443, 80], listen = [8080], read = ["/etc"])`: the TCP ports the
    -- kernel sandbox allows, and the absolute paths it allows reading (never writing) beneath
    bump_
    expect_ .lparen "`(` after `@sandbox`"
    let mut connect : Option (List Nat) := none
    let mut listen : Option (List Nat) := none
    let mut read : Option (List String) := none
    if (← peekTok) != .rparen then
      repeat
        let (q, key) ← expectIdent "`connect`, `listen` or `read` in `@sandbox(..)`"
        unless key == "connect" || key == "listen" || key == "read" do
          failAt q s!"`@sandbox` sets `connect` and `listen` (TCP ports) and `read` (paths), not `{key}`"
        if (key == "connect" && connect.isSome) || (key == "listen" && listen.isSome) ||
            (key == "read" && read.isSome) then
          failAt q s!"`{key}` is set twice in `@sandbox`"
        expect_ .assign s!"`=` after `{key}`"
        if key == "read" then
          expect_ .lbracket "`[` to start the paths of `read`"
          let mut paths : List String := []
          if (← peekTok) != .rbracket then
            repeat
              let n ← peek
              let .strLit [txt] [] := n.tok
                | failAt n.pos "expected an absolute path such as `\"/etc\"` (a plain string literal)"
              let path := String.ofList (txt.map Char.ofNat)
              if let some why := sandboxReadPathError path then failAt n.pos why
              -- one spelling per directory: a trailing `/` is dropped (`"/etc/"` is `"/etc"`)
              let path := if path.length > 1 && path.endsWith "/" then path.dropRight 1 else path
              if paths.contains path then failAt n.pos s!"path \"{path}\" is listed twice in `read`"
              bump_
              paths := paths ++ [path]
              if (← peekTok) == .comma then bump_ else break
          expect_ .rbracket "`]` to close the paths of `read`"
          read := some paths
        else
          expect_ .lbracket s!"`[` to start the ports of `{key}`"
          let mut ports : List Nat := []
          if (← peekTok) != .rbracket then
            repeat
              let n ← peek
              let .intLit v none _ := n.tok | failAt n.pos "expected a TCP port such as `443`"
              unless 0 < v && v < 65536 do failAt n.pos s!"a TCP port is 1 to 65535, not {v}"
              if ports.contains v then failAt n.pos s!"port {v} is listed twice"
              bump_
              ports := ports ++ [v]
              if (← peekTok) == .comma then bump_ else break
          expect_ .rbracket s!"`]` to close the ports of `{key}`"
          if key == "connect" then connect := some ports else listen := some ports
        if (← peekTok) == .comma then bump_ else break
    expect_ .rparen "`)` to close `@sandbox(..)`"
    return .sandbox t.pos (connect.getD []) (listen.getD []) (read.getD [])
  | .attr "budget" _ =>
    -- `@budget(code = N unit)` (SPEC-v3 §6.7)
    bump_
    expect_ .lparen "`(` after `@budget`"
    let (q, key) ← expectIdent "`code` in `@budget(..)`"
    unless key == "code" do failAt q s!"`@budget` sets `code`, not `{key}`"
    expect_ .assign "`=` after `code`"
    let n ← peek
    let .intLit v none _ := n.tok | failAt n.pos "expected a size such as `200 KiB`"
    bump_
    let (u, unit) ← expectIdent "a unit (`B`, `KiB` or `MiB`)"
    let mult ← match unit with
      | "B" => pure 1 | "KiB" => pure 1024 | "MiB" => pure (1024 * 1024)
      | _ => failAt u s!"unknown unit `{unit}` (`B`, `KiB` or `MiB`)"
    expect_ .rparen "`)` to close `@budget(..)`"
    return .budget t.pos (v * mult)
  | .attr "derive" arg =>
    -- `@derive(Eq, Ord)` on the next `data` or `enum` (SPEC-v3 §3.6)
    bump_
    -- `Codec<Scale>` is one name, written without spaces or `, ` between marker arguments
    let names := (deriveNames (arg.getD "")).filter (· != "")
    if names.isEmpty then failAt t.pos "`@derive(..)` names at least one trait"
    let ds := names.map (t.pos, ·)
    skipNls
    match ← parseDecl with
    | .data d => return .data { d with derives := d.derives ++ ds }
    | .enum d => return .enum { d with derives := d.derives ++ ds }
    | d => failAt d.pos "`@derive` must be followed by a `data` or `enum` declaration"
  | .attr "align" arg =>
    -- `@align(N)` on a `data` declaration: minimum alignment in bytes (power of two, <= 4096)
    bump_
    let some s := arg | failAt t.pos "`@align` needs a power-of-two byte alignment, e.g. `@align(64)`"
    let some n := s.toNat? | failAt t.pos s!"`@align({s})`: alignment must be a power of two (1..4096)"
    let pow2 (k : Nat) : Bool := k ≥ 1 && k ≤ 4096 && (k &&& (k - 1)) == 0
    unless pow2 n do failAt t.pos s!"`@align({n})`: alignment must be a power of two between 1 and 4096"
    skipNls
    match ← parseDecl with
    | .data d => return .data { d with align := max d.align n }
    | d => failAt d.pos "`@align` must be followed by a `data` declaration"
  | .attr "noabort" arg =>
    -- `@noabort` / `@noabort(strict)` on the next function declaration (SPEC-v3 §4.3)
    bump_
    let strict ← match arg with
      | none => pure false
      | some "strict" => pure true
      | some a => failAt t.pos s!"`@noabort({a})`: the only argument is `strict`"
    skipNls
    match ← parseDecl with
    | .func f => return .func { f with noabort := true, noabortStrict := strict }
    | d => failAt d.pos "`@noabort` must be followed by a function declaration"
  | .attr "cold" arg =>
    -- `@cold` (SPEC-v3 §6.13)
    bump_
    if arg.isSome then failAt t.pos "`@cold` takes no argument"
    skipNls
    match ← parseDecl with
    | .func f => return .func { f with cold := true }
    | d => failAt d.pos "`@cold` must be followed by a function declaration"
  | .attr "inline" arg =>
    -- `@inline(always)` (SPEC-v3 §6.13)
    bump_
    unless arg == some "always" do
      failAt t.pos "`@inline` is written `@inline(always)` (to expand every call in the compiler itself, declare an `inline fun`)"
    skipNls
    match ← parseDecl with
    | .func f => return .func { f with inlineAlways := true }
    | d => failAt d.pos "`@inline(always)` must be followed by a function declaration"
  | .attr "musttail" arg =>
    -- `@musttail` (SPEC-v3 §6.13)
    bump_
    if arg.isSome then failAt t.pos "`@musttail` takes no argument"
    skipNls
    match ← parseDecl with
    | .func f => return .func { f with musttail := true }
    | d => failAt d.pos "`@musttail` must be followed by a function declaration"
  | .attr "preserve_none" arg =>
    -- `@preserve_none` (SPEC-v3 §6.13)
    bump_
    if arg.isSome then failAt t.pos "`@preserve_none` takes no argument"
    skipNls
    match ← parseDecl with
    | .func f => return .func { f with preserveNone := true }
    | d => failAt d.pos "`@preserve_none` must be followed by a function declaration"
  | .ident "cap" =>
    -- `cap class C models M { extern fun m(&this, ...): T ... }` (SPEC-v3 §4.4)
    let s ← get
    unless (tokAt s (s.i + 1)).tok == .ident "class" do
      expected "a declaration (`cap` must be followed by `class`)"
    bump_; bump_
    let (_, name) ← expectIdent "a capability class name after `cap class`"
    let mt ← peek
    unless mt.tok == .ident "models" do
      failAt mt.pos s!"`cap class {name}` needs its model: `cap class {name} models M {"{"} ... }`"
    bump_
    let (mp, model) ← expectIdent "the model type after `models`"
    skipNls
    expect_ .lbrace s!"`{"{"}` and the members of `cap class {name}`"
    let mut ms : Array FunDecl := #[]
    repeat
      skipSeps
      let n ← peek
      if n.tok == .rbrace then bump_; break
      if n.tok == .eof then failAt n.pos s!"expected `{"}"}` to close `cap class {name}`"
      -- `@symbol("sym")`: the member's host symbol (SPEC-v3 §4.6)
      let mut sym : Option String := none
      let mut n := n
      let mut priv := false
      if n.tok == .ident "private" then
        -- a member only the class's own members call (SPEC-v3 §4.4)
        priv := true
        bump_
        n ← peek
      -- `@symbol("sym")` and `@variadic(N)`, in either order
      let mut var : Option (Pos × Nat) := none
      repeat
        if let .attr "symbol" arg := n.tok then
          if sym.isSome then failAt n.pos "`@symbol` is given twice"
          let some a := arg | failAt n.pos "`@symbol` needs the host symbol: `@symbol(\"name\")`"
          sym := some a
        else if let .attr "variadic" arg := n.tok then
          if var.isSome then failAt n.pos "`@variadic` is given twice"
          var := some (n.pos, ← variadicCount n.pos arg)
        else break
        bump_
        skipNls
        n ← peek
      -- an `extern fun` member (its host symbol by `@symbol("sym")` or `= "sym"`), or an
      -- ordinary (optionally `inline`) function: an attenuation or helper over the capability
      let ext := n.tok == .kw .extern
      let inl := !ext && n.tok == .ident "inline"
      unless ext || inl || n.tok == .kw .fun do
        failAt n.pos s!"a member of `cap class {name}` is `extern fun m(&this, ...)` or `[inline] fun m(this, ...)`"
      if ext || inl then bump_
      if !ext && sym.isSome then failAt n.pos "`@symbol` names the host symbol of an `extern fun` member"
      if !ext && var.isSome then failAt n.pos "`@variadic(N)` declares the C prototype of an `extern fun` member"
      let f ← parseFun n.pos false ext inl (some name)
      let ok := match f.params.head? with
        | some q => q.name == "this"
        | none => false
      unless ok do failAt f.pos s!"member `{f.name}` of `cap class {name}` needs the receiver `this`, `&this` or `&mut this` first"
      -- `extern fun m(..) = "sym"`
      let (a, k) ← peekPastNl
      if ext && a.tok == .assign then
        -- the symbol may go on the next line (as `clever fmt` breaks a long member)
        jumpTo (k + 1)
        skipNls
        let st ← peek
        let .strLit [txt] [] := st.tok
          | failAt st.pos "expected the host symbol as a string literal after `=`: `extern fun m(..) = \"sym\"`"
        bump_
        if sym.isSome then failAt st.pos s!"member `{f.name}` has two host symbols (`@symbol` and `= \"..\"`)"
        sym := some (String.mk (txt.map Char.ofNat))
      ms := ms.push { f with capOf := some name, hostSymbol := sym, capPrivate := priv, variadic := var }
    return .data { pos := t.pos, name, fields := [], capModel := some (mp, model), capMembers := ms.toList }
  | .ident "value" =>
    -- `value class C(val v: T)` (SPEC-v3 §1.1); `value` is contextual here
    let s ← get
    unless (tokAt s (s.i + 1)).tok == .ident "class" do
      expected "a declaration (`value` must be followed by `class`)"
    return .data (← parseValueClass)
  | .ident "actor" | .ident "locked" =>
    -- `actor class Name(var f: T, ..) { fun m(..) .. }` (SPEC-v3 §10.1), and `locked class`,
    -- whose members run on the caller's thread under the object's lock (§10.12)
    let kind := if t.tok == .ident "locked" then "locked" else "actor"
    let s ← get
    unless (tokAt s (s.i + 1)).tok == .ident "class" do
      expected s!"a declaration (`{kind}` must be followed by `class`)"
    bump_; bump_
    let (_, name) ← expectIdent s!"a class name after `{kind} class`"
    expect_ .lparen s!"`(` and the state of `{kind} class {name}` (`{kind} class {name}(var f: T, ...)`)"
    let fields ← withNl true (commaList .rparen parseField)
    skipNls
    expect_ .lbrace s!"`{"{"}` and the members of `{kind} class {name}`"
    let mut ms : Array FunDecl := #[]
    repeat
      skipSeps
      let n ← peek
      if n.tok == .rbrace then bump_; break
      if n.tok == .eof then failAt n.pos s!"expected `{"}"}` to close `{kind} class {name}`"
      unless n.tok == .kw .fun do
        failAt n.pos s!"a member of `{kind} class {name}` is `fun m(..)`"
      ms := ms.push (← parseFun n.pos false false)
    return .data { pos := t.pos, name, fields, isActor := true, isLocked := kind == "locked",
                   actorMembers := ms.toList }
  | .ident "pure" =>
    -- `pure extern fun` (SPEC-v3 §4.5); `pure` is contextual here
    let s ← get
    if (tokAt s (s.i + 1)).tok == .kw .extern then
      bump_; bump_
      return .func { (← parseFun t.pos false true) with isPure := true }
    expected "a declaration (`pure` must be followed by `extern fun`)"
  | .ident "kernel" =>
    -- `kernel fun` (SPEC-v3 §5.2); `kernel` is contextual here
    let s ← get
    if (tokAt s (s.i + 1)).tok == .kw .fun then
      bump_
      return .func { (← parseFun t.pos false false) with isKernel := true }
    expected "a declaration (`kernel` must be followed by `fun`)"
  | .ident "comptime" =>
    -- `comptime fun` / `comptime partial fun` (SPEC-v3 §7.3; owner `script`)
    bump_
    Parse.Script.markComptime t.pos (← parseDecl)
  | .ident "macro" =>
    -- `macro fun` (SPEC-v3 §7.4; owner `script`)
    let s ← get
    if (tokAt s (s.i + 1)).tok == .kw .fun then
      bump_
      Parse.Script.markMacro t.pos (← parseDecl)
    else expected "a declaration (`macro` must be followed by `fun`)"
  | .ident "partial" =>
    -- `partial fun` (SPEC-v3 §4.2); `partial` is contextual here
    let s ← get
    if (tokAt s (s.i + 1)).tok == .kw .fun then
      bump_
      return .func { (← parseFun t.pos false false) with isPartial := true }
    expected "a declaration (`partial` must be followed by `fun`)"
  | .ident "unsafe" =>
    -- `unsafe fun` (SPEC-v3 §11.4); `unsafe` is contextual here
    let s ← get
    if (tokAt s (s.i + 1)).tok == .kw .fun then
      bump_
      return .func { (← parseFun t.pos false false) with isUnsafe := true }
    if (tokAt s (s.i + 1)).tok == .ident "partial" && (tokAt s (s.i + 2)).tok == .kw .fun then
      bump_; bump_
      return .func { (← parseFun t.pos false false) with isUnsafe := true, isPartial := true }
    expected "a declaration (`unsafe` must be followed by `fun`)"
  | .ident "suspend" =>
    -- `suspend fun` (SPEC-v3 §10.2); `suspend` is contextual here
    let s ← get
    if (tokAt s (s.i + 1)).tok == .kw .fun then
      bump_
      return .func { (← parseFun t.pos false false) with isSuspend := true }
    expected "a declaration (`suspend` must be followed by `fun`)"
  | .attr "world" _ =>
    -- `@world cap class` (SPEC-v3 §4.4): only in the compiler's prelude (`Driver.parse`)
    bump_
    skipNls
    match ← parseDecl with
    | .data dd =>
      if dd.capModel.isNone then failAt t.pos "`@world` must be followed by a `cap class`"
      return .data { dd with capWorld := true }
    | d => failAt d.pos "`@world` must be followed by a `cap class`"
  | .attr "variadic" arg =>
    -- `@variadic(N) extern fun f(..)` (issue #57): `f` is a C variadic function, its first N
    -- parameters fixed and the rest passed through `...`
    let n ← variadicCount t.pos arg
    bump_
    skipNls
    match ← parseDecl with
    | .func f =>
      unless f.isExtern do failAt f.pos "`@variadic(N)` must be followed by an `extern fun` (or `pure extern fun`)"
      if f.variadic.isSome then failAt f.pos "`@variadic` is given twice"
      return .func { f with variadic := some (t.pos, n) }
    | d => failAt d.pos "`@variadic(N)` must be followed by an `extern fun` (or `pure extern fun`)"
  | .attr "consensus" _ =>
    -- `@consensus` (SPEC-v3 §5.7): consensus code, no floats
    bump_
    return .consensus t.pos
  | .attr "symbol" _ =>
    failAt t.pos "`@symbol(\"sym\")` names the host symbol of a capability member; it is only allowed on an `extern fun` inside a `cap class` (SPEC-v3 §4.6)"
  | .attr n _ => failAt t.pos s!"unknown attribute `@{n}`"
  | .ident "inline" =>
    -- `inline fun` (v1 §4.7); `inline` is otherwise an ordinary identifier
    bump_
    let n ← peek
    if n.tok == .kw .export || n.tok == .kw .extern then
      failAt n.pos "`inline` cannot be combined with `export` or `extern`"
    return .func (← parseFun t.pos false false true)
  | .kw .val | .kw .var =>
    failAt t.pos "top-level `val`/`var` is not supported; use `const NAME: T = value`"
  | .proofText _ => failAt t.pos "`proof by` must directly follow the claim of a `law`"
  | _ => expected "a declaration (`const`, `data`, `fun`, `export fun`, `extern fun`, `law`, `module` or `instance`)"

/-- Does the token at index `k` start a declaration (rather than a statement)? -/
def startsDeclAt (s : PState) (k : Nat) : Bool :=
  let t := (tokAt s k).tok
  let n := (tokAt s (k + 1)).tok
  match t with
  | .kw .const | .kw .data | .kw .fun | .kw .export | .kw .extern | .kw .law | .kw .enum => true
  | .attr a _ => a != "unroll" && a != "rolled"
  | .ident "module" | .ident "instance" | .ident "trait" => (n matches .ident _)
  | .ident "impl" => (n matches .ident _) || n == .lt
  | .ident "actor" | .ident "locked" | .ident "value" | .ident "cap" => n == .ident "class"
  | .ident "partial" | .ident "inline" | .ident "pure" | .ident "comptime" | .ident "kernel"
  | .ident "operator" | .ident "macro" | .ident "suspend" => n == .kw .fun || n == .kw .extern || n == .ident "partial"
  | .ident "unsafe" => n == .kw .fun || n == .ident "partial"
  | .ident "type" => (n matches .ident _)
  | .ident "test" => (n matches .strLit ..)
  | _ => false

/-- After a syntax error in the declaration that starts at token `start` (the error at token
`j`): skip to the next declaration, a token after the error that starts a line, at or left
of the column of the failed declaration, and starts a declaration (`startsDeclAt`). -/
def recoverDecl (j start : Nat) : P Unit := do
  let s ← get
  let col := (tokAt s start).pos.col
  let mut k := max j (start + 1)
  while k < s.toks.size do
    let t := tokAt s k
    if t.tok == .eof then break
    let lineStart := k == 0 || (tokAt s (k - 1)).tok == .newline
    -- or two names, which may be a declaration of another language (`struct P`, `fn f`)
    let twoNames := (t.tok matches .ident _) && ((tokAt s (k + 1)).tok matches .ident _)
    if lineStart && t.pos.col ≤ col && (startsDeclAt s k || twoNames) then break
    k := k + 1
  modify fun s => { s with i := k, ignoreNl := false, noTrailing := false }

def parseProgramP : P Program := do
  let mut ds : Array Decl := #[]
  repeat
    skipSeps
    if (← peekTok) == .eof then break
    let start := (← get).i
    try
      ds := ds ++ (← parseDecl).expandMembers
      let n ← peek
      match n.tok with
      | .newline | .semi | .eof => pure ()
      | _ => failAt n.pos s!"expected a newline after the declaration, got {n.tok.describe}"
    catch e =>
      recordErrs e
      recoverDecl (← errIndex e start) start
  let s ← get
  unless s.errs.isEmpty do throw (Diag.join s.errs.toList)
  let hints := s.loopHints
  return { decls := ds.toList ++ (if hints.isEmpty then [] else [.loopHints hints.toList]) }

/-- Does the token at the cursor start a declaration (rather than a statement)? Used by
script mode, where the two may be mixed at top level. -/
def startsDecl : P Bool := do
  let s ← get
  let t := (tokAt s s.i).tok
  let n := (tokAt s (s.i + 1)).tok
  return match t with
  | .kw .const | .kw .data | .kw .fun | .kw .export | .kw .extern | .kw .law | .kw .enum => true
  | .attr a _ => a != "unroll" && a != "rolled"
  | .ident "module" | .ident "instance" | .ident "trait" => (n matches .ident _)
  | .ident "impl" => (n matches .ident _) || n == .lt
  | .ident "actor" | .ident "locked" | .ident "value" => n == .ident "class"
  | .ident "partial" | .ident "inline" | .ident "pure" | .ident "comptime"
  | .ident "operator" | .ident "macro" | .ident "suspend" => n == .kw .fun || n == .kw .extern || n == .ident "partial"
  | .ident "unsafe" => n == .kw .fun || n == .ident "partial"
  | .ident "test" => (n matches .strLit ..)
  | _ => false

/-- Script mode (SPEC-v3 §7.1, owner `script`): declarations and top-level statements may
be mixed; the statements are returned in source order. -/
def parseScriptP : P (Program × List Stmt) := do
  let mut ds : Array Decl := #[]
  let mut ss : Array Stmt := #[]
  repeat
    skipSeps
    if (← peekTok) == .eof then break
    if ← startsDecl then ds := ds ++ (← parseDecl).expandMembers
    else ss := ss.push (← parseStmt)
    let n ← peek
    match n.tok with
    | .newline | .semi | .eof => pure ()
    | _ => failAt n.pos s!"expected a newline, got {n.tok.describe}"
  let st ← get
  unless st.errs.isEmpty do throw (Diag.join st.errs.toList)
  let hints := st.loopHints
  return ({ decls := ds.toList ++ (if hints.isEmpty then [] else [.loopHints hints.toList]) }, ss.toList)

/-- The names of the functions that `test ".."` blocks become (`Syntax.Tests.fnPrefix`) are the
compiler's: the secrecy checker treats such a function like a law's claim (`Core.Secrecy`), so
no name in a source may start like one. -/
def checkReserved (toks : Array Token) : Except String Unit := do
  for t in toks do
    if let .ident n := t.tok then
      if Tests.isTestFn n then
        throw (t.pos.errorAt s!"`{n}`: names that start with `{Tests.fnPrefix}` are reserved for the functions of `test \"..\"` blocks; choose another name")

/-- Lex and parse a script (`.clvs`). -/
def parseScript (src : String) : Except String (Program × List Stmt) := do
  let toks ← Lexer.tokenize src
  checkReserved toks
  parseScriptP.run' { toks }

/-- Parse a token stream (as produced by `Lexer.tokenize`, ending in `eof`) into a program.

* Declarations are returned in source order; no name resolution or type checking happens here.
* Every AST node gets the `Pos` of its first token.
* Errors are `"line:col: message"`, e.g. ``"3:14: expected `)`, got `,`"``. After an error the
  parser skips to the end of the statement (`recoverStmt`) or to the next declaration
  (`recoverDecl`) and goes on; all the errors are reported, joined (`Diag.join`, SPEC-v3
  §7.10). -/
def parseTokens (toks : Array Token) : Except String Program := do
  checkReserved toks
  parseProgramP.run' { toks }

/-- Lex and parse a source file: `Lexer.tokenize src >>= parseTokens`. This is what the
driver calls. -/
def parseProgram (src : String) : Except String Program := do
  let toks ← Lexer.tokenize src
  parseTokens toks

end Clever.Syntax.Parser
