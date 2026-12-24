import Clever.Syntax.AST
import Clever.Syntax.Parser
import Clever.Core.Types
import Clever.Comptime
import Clever.Core.Index
import Clever.Script.Mode
import Clever.Core.Core
import Clever.Core.Ownership
import Clever.Core.Moves
import Clever.Core.Instantiate
import Clever.Core.Recursion
import Clever.Core.Caps
import Clever.Core.Mono
import Clever.Core.Strings
import Clever.Core.MapGen
import Clever.Core.Traits
import Clever.Core.Derive
import Clever.Core.Tasks
import Clever.Core.Walk
import Clever.Core.Actors
import Clever.Core.Platform
import Clever.Flow.Lower
import Clever.Flow.Legalize
import Clever.Flow.InterpFast
import Clever.Flow.Interp

/-!
# Clever.Core.Elab — surface AST → typed Core

Owner: elaborator component. Establishes every invariant listed in `Clever/Core/Core.lean`.

## Overview
* `elabProgram` resolves declarations on demand (declarations may be used before they are
  defined): records (`getData`), constants (`getConst`, folded with `Eval`), function
  signatures (`getSig`; an expression-bodied function without a return annotation is
  elaborated on demand to infer it) and functions (`elabFunc`).
* Expressions are elaborated against an optional expected type (`elabExpr e exp`). Unsuffixed
  integer literals take their type from the expected type, or from the other operand of a
  binary operator / the other branches of an `if`/`when` / the other elements of an array
  literal; otherwise they are an error ("cannot infer the type of integer literal"). Two
  deliberate defaults: array indices (`a[3]`) and `for` bounds that are both unsuffixed
  literals (`for (i in 0 until 12)`) are typed `U64`.
* An expected type of `Unit` means "value discarded" for blocks, `if` and `when`: their
  branches may end in an expression of any type (statement position).
* Unique binder names: the first binder named `x` in a function keeps `x`; later ones become
  `x'N`. Elab temporaries are `tmp'N`. (`'` cannot appear in surface identifiers.)
* Recursion (direct or mutual) is rejected: v0 functions are total.

## Check elision (invariant 7)
Elab keeps an interval (`Range`) for every unsigned expression, built only from literals,
folded scalar constants, `val` bindings (immutable, so their initializer's interval holds) and
`for` variables (`i ∈ [lo.lo, hi.hi - 1]`), propagated through `zext`, `trunc` (when the
interval fits), `~`, and the arithmetic / bitwise / shift operators by exact interval
arithmetic (`& m` gives `[0, m]`, `% m` gives `[0, m - 1]`, `>> k` divides, ...). Every other
expression (parameters, `var`s, calls, loads, intrinsics) has the full range `[0, 2^w - 1]`.
A check is elided exactly when the intervals prove it cannot fail:
`a + b`: `a.hi + b.hi ≤ max`; `a - b`: `b.hi ≤ a.lo`; `a * b`: `a.hi * b.hi ≤ max`;
`/ %`: `0 < b.lo`; `<< >>`: `b.hi < w`; `a[i]`: `i.hi < length`.

## Constant evaluation
`Eval` is a small big-step evaluator for Core (same semantics as the Flow interpreter, with
copy-in/copy-out for `&mut`, which is equivalent because the ownership checker forbids
aliasing). Elab uses it to fold `const` initializers (which may not call functions); tests use
it to run whole programs.
-/

namespace Clever.Core.Elab

open Clever (Pos)

/-! ## Small Core utilities -/

/-- Strip Elab's renaming suffix (`x'2` ↦ `x`) for messages. -/
def displayName (n : String) : String :=
  (n.splitOn "'").headD n

/-- An extension or member function `R$m` as written, `R.m` (SPEC-v3 §1.2). -/
def displayFn (n : String) : String := n.replace "$" "."

mutual
/-- Does every control path through the expression execute `Stmt.ret` (or reach
`unreachable`)? -/
partial def divE : Expr → Bool
  | .unary _ _ a | .cast _ _ a => divE a
  | .binary _ _ op l r => divE l || (!op.isShortCircuit && divE r)
  | .intrinsic _ _ as => as.any divE
  | .call _ _ _ args => args.any divA
  | .field _ r .. => divE r
  | .index _ _ a i _ => divE a || divE i
  | .record _ _ fs | .arrayLit _ fs => fs.any divE
  | .arrayRepeat _ e _ => divE e
  | .ite _ c a b => divE c || (divE a && divE b)
  | .block _ ss r => ss.any divS || divE r
  | .unreachable _ => true
  | .prim _ _ as | .tuple _ as => as.any divE
  | .ofPlace _ p => divP p
  | .sliceOp _ _ _ ps as _ => ps.any divP || as.any divE
  | .construct _ _ as => as.any divE
  | .cases _ s arms d => divE s || (arms.all (divE ·.body) && (d.map divE).getD true)
  | .variantField _ x _ _ => divE x
  | .unwrapFail .. => true
  | _ => false

partial def divS : Stmt → Bool
  | .let _ _ _ _ e | .letTuple _ _ e => divE e
  | .assign _ p v => divP p || divE v
  | .forRange _ _ _ lo hi _ => divE lo || divE hi
  | .forChunks _ _ _ srcs _ => srcs.any fun s => divP s.src
  -- a loop diverges only through its header; `break` leaves only its loop
  | .while _ c _ _ => divE c
  | .ret .. | .brk _ => true
  | .expr _ e => divE e

partial def divP : Place → Bool
  | .index _ _ b i _ => divP b || divE i
  | .field _ b .. => divP b
  | .sub _ _ b o n _ => divP b || divE o || divE n
  | .records _ _ b o n _ => divP b || divE o || divE n
  | _ => false

partial def divA : CallArg → Bool
  | .val e | .refTemp e => divE e
  | .ref p | .refMut p => divP p
end

/-- No calls and no blocks (so no effects other than traps): safe to evaluate twice. -/
partial def isPure : Expr → Bool
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. => true
  | .unary _ _ a | .cast _ _ a => isPure a
  | .binary _ _ _ a b => isPure a && isPure b
  | .intrinsic _ _ as => as.all isPure
  | .field _ r .. => isPure r
  | .index _ _ a i _ => isPure a && isPure i
  | .record _ _ fs | .arrayLit _ fs => fs.all isPure
  | .arrayRepeat _ e _ => isPure e
  | .ite _ c a b => isPure c && isPure a && isPure b
  | .prim _ _ as | .tuple _ as => as.all isPure
  | .construct _ _ as => as.all isPure
  | .variantField _ x _ _ => isPure x
  | _ => false

/-- The expression reading a place. A place whose path goes through a slice has no other
expression form than `ofPlace` (Core invariant 10). -/
partial def placeExpr (pl : Place) : Expr :=
  if pl.viaSlice then .ofPlace pl.ty pl else
  match pl with
  | .var t n m => .var t n m
  | .const t n => .const t n
  | .index t p b i c => .index t p (placeExpr b) i c
  | .field t b r n k => .field t (placeExpr b) r n k
  | .variantField t b v k => .variantField t (placeExpr b) v k
  | .sub t .. | .records t .. => .ofPlace t pl

/-- The built-in method a call of `m` names. Elab and Derive write the built-in calls of their
own desugarings with a `$` after the name (`e.toU64$()` for `"${e}"`), so they mean the
built-in method whatever methods the program declares; no identifier of a source has a `$`. -/
def builtinCall (m : String) : String :=
  if m.endsWith "$" then (m.dropEnd 1).toString else m

/-- Surface text of an expression, for messages and reports (contract clauses). -/
partial def exprText : Syntax.Expr → String
  | .intLit _ v suf => s!"{v}" ++ (suf.map toString).getD ""
  | .floatLit _ m e b =>
    s!"{m}e{e}" ++ (b.map (s!"f{·}")).getD ""
  | .boolLit _ b => if b then "true" else "false"
  | .unitLit _ => "()"
  | .ident _ n => n
  | .unary _ op a =>
    (match op with | .neg => "-" | .not => "!" | .bnot => "~") ++
      (match a with | .binary .. => s!"({exprText a})" | _ => exprText a)
  | .binary _ op l r =>
    let par (e : Syntax.Expr) : String := match e with
      | .binary _ o .. => if o.prec < op.prec || (o.prec == op.prec && o != op) then s!"({exprText e})" else exprText e
      | _ => exprText e
    s!"{par l} {op.toString} {par r}"
  | .call _ f args => s!"{f}({", ".intercalate (args.map fun a => exprText a.value)})"
  | .tyCall _ f _ args => s!"{f}<..>({", ".intercalate (args.map fun a => exprText a.value)})"
  | .methodCall _ r m args =>
    s!"{exprText r}.{builtinCall m}({", ".intercalate (args.map fun a => exprText a.value)})"
  | .field _ r n => s!"{exprText r}.{n}"
  | .tupleField _ r k => s!"{exprText r}.{k}"
  | .index _ a i => s!"{exprText a}[{exprText i}]"
  | .tuple _ es => "(" ++ ", ".intercalate (es.map exprText) ++ ")"
  | .ifE .. => "if (..) .."
  | .whenE .. => "when { .. }"
  | .parReduce .. => "par reduce for (..) { .. }"
  | .lambda .. => "{ .. }"
  | .arena .. => "arena { .. }"
  | .block .. => "{ .. }"
  | .arrayLit _ es => "[" ++ ", ".intercalate (es.map exprText) ++ "]"
  | .arrayRepeat _ e _ => s!"[{exprText e}; ..]"
  | .vecCons .. => "Vec<..>(..)"
  | .null _ => "null"
  | .safeMember _ r n _ => s!"{exprText r}?.{n}"
  | .elvis _ a b => s!"{exprText a} ?: {exprText b}"
  | .tryE _ e => s!"{exprText e}?"
  | .unwrap _ e => s!"{exprText e}!!"
  | .isE _ e neg q => s!"{exprText e} {if neg then "!is" else "is"} {q}"
  | .whenS .. => "when (..) { .. }"
  | .bytesLit _ bs => "x\"" ++ String.join (bs.map fun b =>
      let d (k : Nat) : Char := "0123456789abcdef".toList.getD k '0'
      String.ofList [d (b / 16), d (b % 16)]) ++ "\""
  | .bufCons .. => "Buf<..>(..)"
  | .strLit .. => "\"..\""

/-- The conjuncts of a top-level `&&` chain, left to right (`requires a && b` is two
clauses, SPEC-v1 §6.1). -/
partial def splitAnd : Syntax.Expr → List Syntax.Expr
  | .binary _ .and l r => splitAnd l ++ splitAnd r
  | e => [e]

mutual
/-- Does the expression write anything (an assignment, a `&mut` argument, a store)? A
contract clause must not. -/
partial def writesAnyE : Expr → Bool
  | .unary _ _ a | .cast _ _ a | .field _ a .. | .arrayRepeat _ a _ => writesAnyE a
  | .binary _ _ _ a b | .index _ _ a b _ => writesAnyE a || writesAnyE b
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as =>
    as.any writesAnyE
  | .call _ _ _ args => args.any fun
    | .val e | .refTemp e => writesAnyE e
    | .ref p => writesAnyP p
    | .refMut _ => true
  | .ite _ c a b => writesAnyE c || writesAnyE a || writesAnyE b
  | .block _ ss r => ss.any writesAnyS || writesAnyE r
  | .ofPlace _ p => writesAnyP p
  | .sliceOp _ _ op ps as _ => op.writes || op.isAtomic || ps.any writesAnyP || as.any writesAnyE
  | .construct _ _ as => as.any writesAnyE
  | .cases _ s arms d => writesAnyE s || arms.any (writesAnyE ·.body) || (d.map writesAnyE).getD false
  | .variantField _ x _ _ => writesAnyE x
  | _ => false

partial def writesAnyP : Place → Bool
  | .index _ _ b i _ => writesAnyP b || writesAnyE i
  | .field _ b .. => writesAnyP b
  | .sub _ _ b o n _ => writesAnyP b || writesAnyE o || writesAnyE n
  | .records _ _ b o n _ => writesAnyP b || writesAnyE o || writesAnyE n
  | _ => false

partial def writesAnyS : Stmt → Bool
  | .assign .. => true
  | .let _ _ _ _ e | .letTuple _ _ e | .ret _ e | .expr _ e => writesAnyE e
  | .forRange _ _ _ lo hi b => writesAnyE lo || writesAnyE hi || b.any writesAnyS
  | .forChunks _ _ _ srcs b => srcs.any (fun s => writesAnyP s.src) || b.any writesAnyS
  | .while _ c m b => writesAnyE c || m.any writesAnyE || b.any writesAnyS
  | .brk _ => false
end

mutual
/-- Does the statement write the variable `r` or anything reached through it (an
assignment rooted at `r`, a writing slice or `Buf` operation on it, a `&mut` borrow of it,
a writable chunk of it)? `for (x in r)` forbids this in its body (SPEC-v3 §2.3: the loop
variable borrows an element of `r`). -/
partial def writesRootS (r : String) : Stmt → Bool
  | .assign _ p v => p.root == r || writesRootP r p || writesRootE r v
  | .let _ _ _ _ e | .ret _ e | .expr _ e | .letTuple _ _ e => writesRootE r e
  | .forRange _ _ _ lo hi b => writesRootE r lo || writesRootE r hi || b.any (writesRootS r)
  | .forChunks _ _ _ srcs b =>
    srcs.any (fun c => (c.src.root == r && c.mode == .refMut) || writesRootP r c.src) ||
      b.any (writesRootS r)
  | .while _ c m b => writesRootE r c || m.any (writesRootE r) || b.any (writesRootS r)
  | .brk _ => false

partial def writesRootP (r : String) (p : Place) : Bool :=
  foldPlace (fun acc x => acc || writesRootHit r x) false p

partial def writesRootE (r : String) (e : Expr) : Bool :=
  foldExpr (fun acc x => acc || writesRootHit r x) false e

partial def writesRootHit (r : String) : Expr → Bool
  | .sliceOp _ _ op ps _ _ => (op.written ps).any (·.root == r)
  | .call _ _ _ args => args.any fun
    | .refMut p => p.root == r
    | _ => false
  | .block _ ss _ => ss.any (writesRootS r)
  | _ => false
end

/-- Give a diverging expression the type `t` (invariant 8). Identity if it already has it. -/
partial def retype (e : Expr) (t : Ty) : Expr :=
  if e.ty == t then e else
  match e with
  | .block _ ss r =>
    if ss.any divS then .block t ss (.unreachable t) else .block t ss (retype r t)
  | .ite _ c a b =>
    if divE c then .block t [.expr {} e] (.unreachable t)
    else .ite t c (retype a t) (retype b t)
  | .unreachable _ => .unreachable t
  | _ => .block t [.expr {} e] (.unreachable t)

/-- A diverging expression with no type of its own: every path returns and nothing gave it a
type, so it has the placeholder type `Unit` (e.g. `if (c) { return 1 } else { return 2 }`
elaborated with no expected type). Like a diverging branch (invariant 8), it takes whatever
type its context needs: an operand like this never fixes the type of an operator, the other
operand or the operator does, and if nothing does, the operation is untyped and diverging
too (its result is retyped once something expects a type). `Unit` is never a valid operand
where this is used, so it cannot make an ill-typed program well typed. -/
def untypedDiv (e : Expr) : Bool := e.ty == .unit && divE e

def nestIte (ty : Ty) : List Expr → List Expr → Expr → Expr
  | c :: cs, b :: bs, el => .ite ty c b (nestIte ty cs bs el)
  | _, _, el => el

/-- `nestIte` without the arms whose condition is known (`some b`, a target test,
`staticTarget?`): an arm known false is dropped, an arm known true ends the chain. -/
def nestItePruned (ty : Ty) : List (Option Bool) → List Expr → List Expr → Expr → Expr
  | some false :: ks, _ :: cs, _ :: bs, el => nestItePruned ty ks cs bs el
  | some true :: _, _ :: _, b :: _, _ => b
  | _ :: ks, c :: cs, b :: bs, el => .ite ty c b (nestItePruned ty ks cs bs el)
  | _, _, _, el => el

/-! ## Value ranges (check elision) -/

/-- Inclusive interval of the possible values of an unsigned expression. -/
structure Range where
  lo : Nat
  hi : Nat
  deriving Repr, BEq, Inhabited

namespace Range
def full (w : Width) : Range := ⟨0, w.maxVal⟩
def exact (n : Nat) : Range := ⟨n, n⟩
def union (a b : Range) : Range := ⟨min a.lo b.lo, max a.hi b.hi⟩
end Range

/-- Smallest `2^k - 1 ≥ n`. -/
def bitMask (n : Nat) : Nat := if n == 0 then 0 else 2 ^ (Nat.log2 n + 1) - 1

/-- Interval of `a op b` (sound for every execution in which the op does not trap). -/
def binRange (w : Width) (a b : Range) : BinOp → Range
  | .addChecked | .addWrap =>
    if a.hi + b.hi ≤ w.maxVal then ⟨a.lo + b.lo, a.hi + b.hi⟩ else .full w
  | .subChecked => ⟨if b.hi ≤ a.lo then a.lo - b.hi else 0, a.hi - b.lo⟩
  | .subWrap => if b.hi ≤ a.lo then ⟨a.lo - b.hi, a.hi - b.lo⟩ else .full w
  | .mulChecked | .mulWrap =>
    if a.hi * b.hi ≤ w.maxVal then ⟨a.lo * b.lo, a.hi * b.hi⟩ else .full w
  | .udivChecked | .udivNZ => if 0 < b.lo then ⟨a.lo / b.hi, a.hi / b.lo⟩ else ⟨0, a.hi⟩
  | .uremChecked | .uremNZ => ⟨0, min a.hi (b.hi - 1)⟩
  | .band => ⟨0, min a.hi b.hi⟩
  | .bor | .bxor => ⟨0, bitMask (max a.hi b.hi)⟩
  | .shlChecked | .shlInRange =>
    if b.hi < w.bits && a.hi <<< b.hi ≤ w.maxVal then ⟨a.lo <<< b.lo, a.hi <<< b.hi⟩
    else .full w
  | .lshrChecked | .lshrInRange => ⟨a.lo >>> b.hi, a.hi >>> b.lo⟩
  | _ => .full w

/-- Can the check of `a op b` (at width `w`) be proved never to fail? -/
def canElide (w : Width) (op : BinOp) (a b : Range) : Bool :=
  match op with
  | .addChecked => a.hi + b.hi ≤ w.maxVal
  | .subChecked => b.hi ≤ a.lo
  | .mulChecked => a.hi * b.hi ≤ w.maxVal
  | .udivChecked | .uremChecked => 0 < b.lo
  | .shlChecked | .lshrChecked => b.hi < w.bits
  | _ => false

/-- Interval of an unsigned expression, given the intervals of `val`/`for` binders (`vr`) and
the folded constants (`cv`). Non-integer expressions get `[0, 0]` (unused). Total (structural
recursion on `e`) so that `Clever/Core/RangeProofs.lean` can prove it sound. -/
def rangeOf (vr : List (String × Range)) (cv : List (String × Value)) (e : Expr) :
    Range :=
  match e.ty.width? with
  | none => ⟨0, 0⟩
  | some w =>
    let r : Range := match e with
      | .lit _ n => .exact n
      | .const _ n => match cv.lookup n with
        | some (.uint _ v) => .exact v
        | _ => .full w
      | .var _ n .own => (vr.lookup n).getD (.full w)
      -- only an unsigned source's interval says anything about the converted value
      | .cast _ .zext a => if a.ty.isUInt then rangeOf vr cv a else .full w
      | .cast _ .trunc a =>
        let r := if a.ty.isUInt then rangeOf vr cv a else .full w
        if r.hi ≤ w.maxVal then r else .full w
      | .cast _ .boolToUInt a => match a with
        | .boolLit _ b => .exact (if b then 1 else 0)
        | _ => ⟨0, 1⟩
      | .unary _ .bnot a =>
        let r := rangeOf vr cv a
        ⟨w.maxVal - r.hi, w.maxVal - r.lo⟩
      | .binary _ _ op a b => binRange w (rangeOf vr cv a) (rangeOf vr cv b) op
      | .ite _ _ a b => (rangeOf vr cv a).union (rangeOf vr cv b)
      | .block _ _ res => rangeOf vr cv res
      | _ => .full w
    if r.lo ≤ r.hi && r.hi ≤ w.maxVal then r else .full w
termination_by structural e

/-- `rangeOf` with the constants given as a lookup function instead of a list. The compiled
`rangeE` uses it (`rangeE_eq_fast`), so that a range query does not first build the list of
every constant of the program; `rangeOf_eq_rangeOfL` proves the two agree. -/
def rangeOfL (vr : List (String × Range)) (cv : String → Option Value) (e : Expr) :
    Range :=
  match e.ty.width? with
  | none => ⟨0, 0⟩
  | some w =>
    let r : Range := match e with
      | .lit _ n => .exact n
      | .const _ n => match cv n with
        | some (.uint _ v) => .exact v
        | _ => .full w
      | .var _ n .own => (vr.lookup n).getD (.full w)
      | .cast _ .zext a => if a.ty.isUInt then rangeOfL vr cv a else .full w
      | .cast _ .trunc a =>
        let r := if a.ty.isUInt then rangeOfL vr cv a else .full w
        if r.hi ≤ w.maxVal then r else .full w
      | .cast _ .boolToUInt a => match a with
        | .boolLit _ b => .exact (if b then 1 else 0)
        | _ => ⟨0, 1⟩
      | .unary _ .bnot a =>
        let r := rangeOfL vr cv a
        ⟨w.maxVal - r.hi, w.maxVal - r.lo⟩
      | .binary _ _ op a b => binRange w (rangeOfL vr cv a) (rangeOfL vr cv b) op
      | .ite _ _ a b => (rangeOfL vr cv a).union (rangeOfL vr cv b)
      | .block _ _ res => rangeOfL vr cv res
      | _ => .full w
    if r.lo ≤ r.hi && r.hi ≤ w.maxVal then r else .full w
termination_by structural e

theorem rangeOf_eq_rangeOfL (vr : List (String × Range)) (cv : List (String × Value)) (e : Expr) :
    rangeOf vr cv e = rangeOfL vr (cv.lookup ·) e := by
  rw [rangeOf, rangeOfL]
  cases hw : e.ty.width? with
  | none => rfl
  | some w =>
    cases e with
    | cast t k a =>
      have ih := rangeOf_eq_rangeOfL vr cv a
      cases k <;> simp only [ih] <;> rfl
    | unary t o a =>
      have ih := rangeOf_eq_rangeOfL vr cv a
      cases o <;> simp only [ih] <;> rfl
    | binary t p o a b =>
      have iha := rangeOf_eq_rangeOfL vr cv a
      have ihb := rangeOf_eq_rangeOfL vr cv b
      simp only [iha, ihb]
    | ite t c a b =>
      have iha := rangeOf_eq_rangeOfL vr cv a
      have ihb := rangeOf_eq_rangeOfL vr cv b
      simp only [iha, ihb]
    | block t ss r =>
      have ih := rangeOf_eq_rangeOfL vr cv r
      simp only [ih]
    | var t n m => cases m <;> rfl
    | _ => rfl
termination_by structural e

/-! ## Core evaluator -/

namespace Eval

/-- Abnormal outcomes: a runtime trap, a `return` (with the variables at that point, needed
for `&mut` write-back), or an evaluation error (ill-formed Core, a failed *elided* check,
calls in a const, step limit). -/
inductive Signal where
  | trap (reason : String)
  | ret (v : Value) (vars : List (String × Value))
  | err (msg : String)
  /-- `break` (SPEC-v2 §5), caught by the innermost loop. -/
  | brk
  deriving Inhabited

structure Ctx where
  consts   : List (String × Value) := []
  funcs    : List Func := []
  maxSteps : Nat := 50000000

structure St where
  vars  : List (String × Value) := []
  steps : Nat := 0

abbrev M := ReaderT Ctx (StateT St (Except Signal))

instance {α} : Inhabited (M α) := ⟨throw (.err "internal")⟩

def fail {α} (msg : String) : M α := throw (.err msg)
def trap {α} (reason : String) : M α := throw (.trap reason)

def tick : M Unit := do
  let s ← get
  if s.steps ≥ (← read).maxSteps then fail "evaluation step limit exceeded"
  set { s with steps := s.steps + 1 }

def getVar (n : String) : M Value := do
  match (← get).vars.lookup n with
  | some v => pure v
  | none => fail s!"unbound variable `{n}`"

def setVar (n : String) (v : Value) : M Unit :=
  modify fun s => { s with vars := (n, v) :: s.vars.filter (·.1 != n) }

def getConst (n : String) : M Value := do
  match (← read).consts.lookup n with
  | some v => pure v
  | none => fail s!"unknown constant `{n}`"

def asUInt : Value → M (Width × Nat)
  | .uint w n => pure (w, n)
  | v => fail s!"expected an integer, got {v}"

def asBool : Value → M Bool
  | .bool b => pure b
  | v => fail s!"expected a Bool, got {v}"

def evalBin (op : BinOp) (a b : Value) : M Value := do
  match a, b with
  | .uint w x, .uint w' y =>
    if w != w' then fail "operand widths differ"
    let m := w.modulus
    let u (n : Nat) : M Value := pure (.uint w n)
    let bo (c : Bool) : M Value := pure (.bool c)
    match op with
    | .addChecked => if x + y < m then u (x + y) else trap "overflow"
    | .subChecked => if y ≤ x then u (x - y) else trap "overflow"
    | .mulChecked => if x * y < m then u (x * y) else trap "overflow"
    | .addWrap => u ((x + y) % m)
    | .subWrap => u ((x + m - y) % m)
    | .mulWrap => u ((x * y) % m)
    | .udivChecked => if y == 0 then trap "divByZero" else u (x / y)
    | .uremChecked => if y == 0 then trap "divByZero" else u (x % y)
    | .udivNZ => if y == 0 then fail "elided division by zero" else u (x / y)
    | .uremNZ => if y == 0 then fail "elided division by zero" else u (x % y)
    | .band => u (x &&& y)
    | .bor => u (x ||| y)
    | .bxor => u (x ^^^ y)
    | .shlChecked => if y < w.bits then u ((x <<< y) % m) else trap "badShift"
    | .lshrChecked => if y < w.bits then u (x >>> y) else trap "badShift"
    | .shlInRange => if y < w.bits then u ((x <<< y) % m) else fail "elided shift out of range"
    | .lshrInRange => if y < w.bits then u (x >>> y) else fail "elided shift out of range"
    | .eq => bo (x == y)
    | .ne => bo (x != y)
    | .ult => bo (x < y)
    | .ule => bo (x ≤ y)
    | .ugt => bo (x > y)
    | .uge => bo (x ≥ y)
    | .and | .or => fail "logical operator on integers"
    | _ => fail s!"signed operator {op.toString} on unsigned operands"
  | .sint w x, .sint w' y =>
    if w != w' then fail "operand widths differ"
    let m := w.modulus
    let sx := w.sval x
    let sy := w.sval y
    let u (n : Nat) : M Value := pure (.sint w (n % m))
    let s (i : Int) : M Value := if w.sfits i then pure (.sint w (w.ofInt i)) else trap "overflow"
    let bo (c : Bool) : M Value := pure (.bool c)
    match op with
    | .saddChecked => s (sx + sy)
    | .ssubChecked => s (sx - sy)
    | .smulChecked => s (sx * sy)
    | .addWrap => u (x + y)
    | .subWrap => u (x + m - y)
    | .mulWrap => u (x * y)
    | .sdivChecked => if y == 0 then trap "divByZero" else s (sx.tdiv sy)
    | .sremChecked =>
      if y == 0 then trap "divByZero"
      else if sx == -(w.minBits : Int) && sy == -1 then trap "overflow"
      else s (sx.tmod sy)
    | .band => u (x &&& y)
    | .bor => u (x ||| y)
    | .bxor => u (x ^^^ y)
    | .eq => bo (x == y)
    | .ne => bo (x != y)
    | .slt => bo (sx < sy)
    | .sle => bo (sx ≤ sy)
    | .sgt => bo (sx > sy)
    | .sge => bo (sx ≥ sy)
    | _ => fail s!"operator {op.toString} on signed operands"
  | .sint w x, .uint _ k =>
    -- shifts of a signed value by an unsigned amount (SPEC-v2 §2.1)
    let ok (r : Nat) : M Value := pure (.sint w (r % w.modulus))
    match op with
    | .shlChecked => if k < w.bits then ok (x <<< k) else trap "badShift"
    | .shlInRange => if k < w.bits then ok (x <<< k) else fail "elided shift out of range"
    | .ashrChecked => if k < w.bits then ok (w.ofInt (w.sval x >>> k)) else trap "badShift"
    | .ashrInRange =>
      if k < w.bits then ok (w.ofInt (w.sval x >>> k)) else fail "elided shift out of range"
    | _ => fail s!"bad operands for {op.toString}"
  | .bool x, .bool y =>
    match op with
    | .band | .and => pure (.bool (x && y))
    | .bor | .or => pure (.bool (x || y))
    | .bxor | .ne => pure (.bool (x != y))
    | .eq => pure (.bool (x == y))
    | _ => fail s!"operator {op.toString} on Bool"
  | _, _ => fail s!"bad operands for {op.toString}"

/-- A resolved path inside a root variable. -/
inductive Step where
  | idx (i : Nat)
  | fld (i : Nat)

partial def setAt (v : Value) (path : List Step) (nv : Value) : M Value :=
  match path with
  | [] => pure nv
  | .idx i :: rest => match v with
    | .array t xs => match xs[i]? with
      | some x => do pure (.array t (xs.set i (← setAt x rest nv)))
      | none => fail "path out of range"
    | _ => fail "index into a non-array"
  | .fld i :: rest => match v with
    | .record n fs => match fs[i]? with
      | some x => do pure (.record n (fs.set i (← setAt x rest nv)))
      | none => fail "bad field"
    | _ => fail "field of a non-record"

def rotl (w : Width) (x k : Nat) : Nat :=
  let k := k % w.bits
  if k == 0 then x else ((x <<< k) % w.modulus) ||| (x >>> (w.bits - k))

mutual
partial def evalE (e : Expr) : M Value := do
  tick
  match e with
  | .lit (.uint w) n => pure (.uint w n)
  | .lit (.sint w) n => pure (.sint w n)
  | .lit (.float w _) n => pure (.float w n)
  | .lit t _ => fail s!"integer literal of type {t}"
  | .boolLit _ b => pure (.bool b)
  | .unit _ => pure .unit
  | .var _ n _ => getVar n
  | .const _ n => getConst n
  | .unary _ .bnot a => do
    match ← evalE a with
    | .sint w x => pure (.sint w (w.maxVal - x))
    | v => let (w, x) ← asUInt v; pure (.uint w (w.maxVal - x))
  | .unary _ .not a => do pure (.bool !(← asBool (← evalE a)))
  | .binary _ _ .and a b => do
    if ← asBool (← evalE a) then pure (.bool (← asBool (← evalE b))) else pure (.bool false)
  | .binary _ _ .or a b => do
    if ← asBool (← evalE a) then pure (.bool true) else pure (.bool (← asBool (← evalE b)))
  | .binary _ _ op a b => do
    let x ← evalE a
    let y ← evalE b
    evalBin op x y
  | .cast t k a => do
    let v ← evalE a
    let some (sgn, w) := t.int? | fail "cast to a non-integer"
    let mk (n : Nat) : Value := if sgn then .sint w n else .uint w n
    -- a float truncated toward zero (SPEC-v3 §5.7): traps unless it fits
    if let .float wf x := v then
      let f := if wf == .w32 then Clever.SoftFloat.f32 else Clever.SoftFloat.f64
      if k != .checked then fail "bad cast of a float"
      if Clever.SoftFloat.toIntOk f sgn w.bits x then return mk (Clever.SoftFloat.toInt f sgn w.bits x)
      else trap "overflow"
    -- the source as (bits, number)
    let src : Option (Nat × Int) := match v with
      | .uint _ n => some (n, n)
      | .sint ws n => some (n, ws.sval n)
      | _ => none
    match k, v, src with
    | .boolToUInt, .bool b, _ => pure (mk (if b then 1 else 0))
    | .zext, _, some (n, _) => pure (mk n)
    | .trunc, _, some (n, _) => pure (mk (w.wrap n))
    | .sext, _, some (_, i) => pure (mk (w.ofInt i))
    | .checked, _, some (_, i) =>
      let fits := if sgn then w.sfits i else 0 ≤ i && i < (w.modulus : Int)
      if fits then pure (mk (w.ofInt i)) else trap "overflow"
    | _, _, _ => fail "bad cast"
  | .intrinsic t op args => do
    let vs ← args.mapM evalE
    match op, vs with
    | .mulHi, [.uint w x, .uint _ y] => pure (.uint w ((x * y) >>> w.bits))
    | .mulWide, [.uint _ x, .uint _ y] =>
      let some w := t.width? | fail "mulWide type"
      pure (.uint w (x * y))
    | .rotl, [.uint w x, .uint _ k] => pure (.uint w (rotl w x k))
    | .rotr, [.uint w x, .uint _ k] => pure (.uint w (rotl w x (w.bits - k % w.bits)))
    | .smulHi, [.sint w x, .sint _ y] =>
      pure (.sint w (w.ofInt ((w.sval x * w.sval y) >>> w.bits)))
    | .smulWide, [.sint w x, .sint _ y] =>
      let some w2 := t.intWidth? | fail "mulWide type"
      pure (.sint w2 (w2.ofInt (w.sval x * w.sval y)))
    | .uabs, [.sint w x] => pure (.uint w (w.sval x).natAbs)
    | _, _ => fail s!"bad intrinsic call {op.name}"
  | .call _ _ f args => callFn f args
  | .field _ r _ _ i => do
    match ← evalE r with
    | .record _ fs => match fs[i]? with
      | some v => pure v
      | none => fail "bad field index"
    | _ => fail "field of a non-record"
  | .index _ _ a i checked => do
    let av ← evalE a
    let (_, k) ← asUInt (← evalE i)
    match av with
    | .array _ xs => match xs[k]? with
      | some v => pure v
      | none => if checked then trap "outOfBounds" else fail "elided bounds check failed"
    | _ => fail "index into a non-array"
  | .record _ n fs => do pure (.record n (← fs.mapM evalE))
  | .arrayLit t es => do
    let some (et, _) := t.array? | fail "array literal type"
    pure (.array et (← es.mapM evalE))
  | .arrayRepeat t el n => do
    let some (et, _) := t.array? | fail "array repeat type"
    let v ← evalE el
    pure (.array et (List.replicate n v))
  | .ite _ c a b => do
    if ← asBool (← evalE c) then evalE a else evalE b
  | .block _ ss r => do
    for s in ss do execS s
    evalE r
  | .unreachable _ => fail "reached `unreachable`"
  | .prim t p args => do
    let vs ← args.mapM evalE
    let pvs ← vs.mapM fun
      | .bool b => pure (PVal.bv .w1 (if b then 1 else 0))
      | .uint w n | .sint w n | .float w n => pure (PVal.bv (Prim.wOf w) n)
      | v => fail s!"primitive {p.name}: unsupported argument {v}"
    let rs := p.eval pvs
    let back (t : Ty) (r : PVal) : M Value := match t, r with
      | .bool, .bv _ n => pure (.bool (n != 0))
      | .uint w, .bv _ n => pure (.uint w n)
      | .sint w, .bv _ n => pure (.sint w n)
      | .float w _, .bv _ n => pure (.float w n)
      | _, _ => fail s!"primitive {p.name}: unsupported result"
    match t, rs with
    | .tuple ts, rs =>
      if ts.length != rs.length then fail s!"primitive {p.name}: result count"
      pure (.tuple (← (ts.zip rs).mapM fun (t, r) => back t r))
    | t, [r] => back t r
    | _, _ => fail s!"primitive {p.name}: result count"
  | .tuple _ es => do pure (.tuple (← es.mapM evalE))
  | .ofPlace _ p => do pure (← resolve p).1
  | .sliceOp .. => fail "slice operations are not supported by the Core evaluator"
  | .construct .. | .cases .. | .variantField .. | .unwrapFail .. =>
    fail "not implemented yet: enums, Option and Result in the Core evaluator (constants)"

/-- Resolve a place: its current value, root name, whether the root is a const, and path. -/
partial def resolve : Place → M (Value × String × Bool × List Step)
  | .var _ n _ => do pure (← getVar n, n, false, [])
  | .const _ n => do pure (← getConst n, n, true, [])
  | .index _ _ b i checked => do
    let (v, r, c, path) ← resolve b
    let (_, k) ← asUInt (← evalE i)
    match v with
    | .array _ xs => match xs[k]? with
      | some x => pure (x, r, c, path ++ [.idx k])
      | none => if checked then trap "outOfBounds" else fail "elided bounds check failed"
    | _ => fail "index into a non-array"
  | .field _ b _ _ k => do
    let (v, r, c, path) ← resolve b
    match v with
    | .record _ fs => match fs[k]? with
      | some x => pure (x, r, c, path ++ [.fld k])
      | none => fail "bad field"
    | _ => fail "field of a non-record"
  | .sub .. | .records .. => fail "slice places are not supported by the Core evaluator"
  | .variantField .. => fail "not implemented yet: heap values in the Core evaluator"

partial def store (root : String) (path : List Step) (v : Value) : M Unit := do
  let rv ← getVar root
  setVar root (← setAt rv path v)

/-- Run a loop body; `true` when it ended with `break`. -/
partial def execBody (body : List Stmt) : M Bool :=
  tryCatch (do for s in body do execS s
               pure false)
    (fun sig => match sig with
      | .brk => pure true
      | s => throw s)

partial def loopFor (n : String) (w : Width) (k hi : Nat) (body : List Stmt) : M Unit := do
  if k < hi then
    tick
    setVar n (.uint w k)
    if ← execBody body then return
    loopFor n w (k + 1) hi body

/-- `while` (SPEC-v2 §5.2); `prev` is the measure of the previous iteration. -/
partial def loopWhile (c : Expr) (m : Option Expr) (prev : Option Nat) (body : List Stmt) :
    M Unit := do
  tick
  let .bool go ← evalE c | fail "`while` condition is not a Bool"
  if !go then return
  let cur ← match m with
    | some m => do
      let (_, cur) ← asUInt (← evalE m)
      if let some p := prev then
        unless cur < p do trap "measure"
      pure (some cur)
    | none => pure none
  if ← execBody body then return
  loopWhile c m cur body

partial def execS : Stmt → M Unit
  | .let _ n _ _ init => do setVar n (← evalE init)
  | .assign _ p v => do
    let (_, root, isConst, path) ← resolve p
    if isConst then fail "assignment to a constant"
    let x ← evalE v
    store root path x
  | .forRange _ n w lo hi body => do
    let (_, l) ← asUInt (← evalE lo)
    let (_, h) ← asUInt (← evalE hi)
    loopFor n w l h body
  | .ret _ v => do
    let x ← evalE v
    throw (.ret x (← get).vars)
  | .expr _ e => do let _ ← evalE e
  | .letTuple _ names init => do
    match ← evalE init with
    | .tuple vs =>
      for ((n?, _), v) in names.zip vs do
        if let some n := n? then setVar n v
    | v => fail s!"expected a tuple, got {v}"
  | .forChunks .. => fail "chunk loops are not supported by the Core evaluator"
  | .while _ c m body => loopWhile c m none body
  | .brk _ => throw .brk

partial def callFn (f : String) (args : List CallArg) : M Value := do
  let some fn := (← read).funcs.find? (·.name == f)
    | fail s!"cannot evaluate a call to `{f}` here"
  let some body := fn.body | fail s!"cannot evaluate extern function `{f}`"
  if fn.params.length != args.length then fail s!"arity mismatch calling `{f}`"
  let mut binds : List (String × Value) := []
  let mut wbs : List (String × String × List Step) := []
  for (p, a) in fn.params.zip args do
    match a with
    | .val e | .refTemp e => binds := (p.name, ← evalE e) :: binds
    | .ref pl =>
      -- Copies the value at the argument position, while backends pass a pointer that the
      -- callee reads after all arguments. The two agree on checked programs only because
      -- `Ownership.checkProgram` rejects a later argument that writes this root (and any
      -- `&mut` aliasing it), and the callee cannot write through `&`.
      let (v, _, _, _) ← resolve pl
      binds := (p.name, v) :: binds
    | .refMut pl =>
      let (v, r, c, path) ← resolve pl
      if c then fail "`&mut` borrow of a constant"
      binds := (p.name, v) :: binds
      wbs := wbs ++ [(p.name, r, path)]
  let saved := (← get).vars
  modify fun s => { s with vars := binds }
  let (res, final) ← tryCatch (do let r ← evalE body; pure (r, (← get).vars))
    (fun sig => match sig with
      | .ret v vs => pure (v, vs)
      | s => throw s)
  modify fun s => { s with vars := saved }
  for (pn, r, path) in wbs do
    let some v := final.lookup pn | fail "lost &mut parameter"
    store r path v
  pure res
end

def signalMsg : Signal → String
  | .trap r => s!"trap: {r}"
  | .ret _ _ => "`return` outside a function"
  | .brk => "`break` outside a loop"
  | .err m => m

/-- Evaluate a closed expression (a `const` initializer): no calls, no free variables. -/
def evalClosed (consts : List (String × Value)) (e : Expr) : Except String Value :=
  match ((evalE e).run { consts }).run' {} with
  | .ok v => .ok v
  | .error s => .error (signalMsg s)

/-- Run function `fn` of an elaborated program on argument values (borrowed parameters take
the pointee value). Returns the result and the final values of the `&mut` parameters, or
`"trap: <reason>"` / an evaluation error. -/
def runFunction (p : Program) (fn : String) (args : List Value) (maxSteps := 50000000) :
    Except String (Value × List Value) :=
  let consts := p.consts.map fun c => (c.name, c.value)
  match p.findFunc? fn with
  | none => .error s!"no function `{fn}`"
  | some f =>
    let names := f.params.map (·.name)
    let act : M (Value × List Value) := do
      let some body := f.body | fail "extern"
      modify fun s => { s with vars := names.zip args }
      let (r, vs) ← tryCatch (do let r ← evalE body; pure (r, (← get).vars))
        (fun sig => match sig with
          | .ret v vs => pure (v, vs)
          | s => throw s)
      let outs := (f.params.filter (·.mode == .refMut)).filterMap (vs.lookup ·.name)
      pure (r, outs)
    match (act.run { consts, funcs := p.funcs, maxSteps }).run' {} with
    | .ok v => .ok v
    | .error s => .error (signalMsg s)

end Eval

/-! ## Elaboration state -/

inductive LocalKind where
  | val | var | forVar | param (m : BorrowMode)
  deriving Repr, BEq, Inhabited

structure Local where
  uname : String
  ty    : Ty
  kind  : LocalKind
  /-- Where it is declared (for the position index, SPEC-v3 §7.6). -/
  pos   : Pos := {}
  deriving Repr, Inhabited

/-- The kind of a local for the position index (`Index.Entry.kind`). -/
def LocalKind.tag : LocalKind → String
  | .val => "val" | .var => "var" | .forVar => "for"
  | .param .refMut => "param.mut" | .param _ => "param"

def Local.mode (l : Local) : BorrowMode :=
  match l.kind with
  | .param m => m
  | _ => .own

/-- What is being elaborated (controls `return` and calls). -/
inductive Ctxt where
  | constInit | func | law
  /-- A `requires` or `ensures` clause (v1 §6). -/
  | contract
  deriving Repr, BEq, Inhabited

/-- Where a type is written; decides whether slices, tuples and vectors are allowed there
(v1 §3.2, §4.2, §7.2). `host`: the function is `export` or `extern`. -/
inductive TyUse where
  | paramOwn (host : Bool) | paramRef (host : Bool) | result (host : Bool)
  | localVal | localVar | field | constTy | lawParam
  deriving Repr, BEq, Inhabited

/-- Grains per launch of a `par reduce` (`elabParReduce`). -/
def reduceBatch : Nat := 1024

def sliceMsg : String := "slices are borrows: pass it to a function instead of storing it"
def vecMsg : String := "Vec values live in locals; store them with .storeLe / .store"
def tupleUseMsg : String :=
  "a tuple can only be destructured (`val (a, b) = ...`), returned, or be the result of a function body"

/-- `loadLe32` ↦ `(false, false, w32)`, `storeBe64` ↦ `(true, true, w64)`. -/
def sliceLoadStore? (m : String) : Option (Bool × Bool × Width) :=
  [Width.w16, .w32, .w64].findSome? fun w =>
    [(false, false, "loadLe"), (false, true, "loadBe"), (true, false, "storeLe"),
     (true, true, "storeBe")].findSome? fun (st, be, pre) =>
      if m == s!"{pre}{w.bits}" then some (st, be, w) else none

/-- A float operation on values of type `t`: the `fast` primitive on `FastF32` (SPEC-v3 §5.7). -/
def fprimOf (t : Ty) (fp : FloatPrim) : FloatPrim := if t.isFast then .fast fp else fp

/-- Is `t` a legal slice element type (`U8`..`U64`, `I8`..`I64`)? -/
def sliceElem (t : Ty) : Bool :=
  match t with
  | .uint w | .sint w => w != .w128
  | .float _ _ => true
  | _ => false

/-- The kind of a loop around the code being elaborated, for `break` (SPEC-v2 §5.1). -/
inductive LoopKind where
  /-- `for`, a sequential chunk loop, `while`. -/
  | seq
  /-- `par for`: `break` may not leave it. -/
  | par
  /-- `lanes for` (§6.3): `break` may not leave it. -/
  | lanes
  deriving Repr, BEq, Inhabited

/-- What a smart cast (SPEC-v3 §1.2) knows about a name. -/
inductive Narrow where
  /-- `is E.V`: the fields of variant number `v` can be read. -/
  | variant (v : Nat)
  /-- `x != null`: `x` stands for its payload. -/
  | unwrapped
  /-- A smart cast of a mutable name: reading a variant field is an error. -/
  | blocked
  deriving Repr, BEq, Inhabited

/-- What a function-typed parameter of a template stands for while a copy of the template is
elaborated (SPEC-v3 §3.5): the lambda function a call of it calls, with the captures to pass
first. `target = none` while a template's body is checked at its definition. -/
structure FnBind where
  params : List (BorrowMode × Ty)
  ret    : Ty
  once   : Bool := false
  /-- The declared secrecy labels of the parameters and of the result (`(Secret<U64>) ->
  Secret<U64>`, SPEC-v1 §9 in function types); empty: all public. -/
  labels : List Labels := []
  retLabels : Labels := .pub
  /-- The declared secrecy labels of the captures (aligned with `caps`): a captured parameter's
  or annotated binding's, so that a secret capture stays secret through the copy. -/
  capLabels : List Labels := []
  target : Option String := none
  /-- The captures: name in the current function, type, mode of the lambda function's
  parameter, and the mode the name is bound with in the current function. -/
  caps   : List (String × Ty × BorrowMode × BorrowMode) := []
  /-- Whether `params` starts with an implicit receiver (`(&mut T).(A) -> R`). -/
  hasRecv : Bool := false
  deriving Inhabited

/-- How `elabFunc` elaborates a template (SPEC-v3 §3.5): a copy at one call site, or the
check of its body at its definition. -/
structure TplCtx where
  /-- Parameters after the template's own value parameters: the captures of its lambdas. -/
  extra     : List Param := []
  binds     : List (String × FnBind) := []
  /-- The template's type parameters at this call site. -/
  tsubst    : List (String × Ty) := []
  /-- The type parameters of the copy (those of the function that calls the template). -/
  tvars     : List String := []
  bounds    : List (String × List String) := []
  /-- Check the body only; keep nothing. -/
  checkOnly : Bool := false
  /-- The name of the copy. -/
  name      : String := ""
  deriving Inhabited

/-- Per-declaration state (saved/restored around on-demand elaboration of other decls). -/
structure FState where
  scopes  : List (List (String × Local)) := [[]]
  used    : List String := []
  counter : Nat := 0
  ranges  : List (String × Range) := []
  ret     : Option Ty := none
  ctx     : Ctxt := .func
  calls   : List (String × Pos) := []
  /-- The expression being elaborated may be tuple-typed (v1 §4.2). -/
  tupleOk : Bool := false
  /-- Elaborating an `ensures` clause: `result`, `result.k` and `old(p)` exist. -/
  inEnsures : Bool := false
  /-- Declared labels of annotated bindings (`Func.bindLabels`). -/
  bindLabels : List (String × Labels) := []
  /-- The loops around the current statement, innermost first (`break`, SPEC-v2 §5.1). -/
  loops : List LoopKind := []
  /-- The `invariant` clauses of the function's loops as parsed, by loop position, and those
  elaborated so far (SPEC-v3 §9.7). -/
  invsAst : List (Pos × Syntax.LoopInv) := []
  invsOut : List LoopInv := []
  /-- Elaborating the body of a `const fun` (v2 §3.1, SPEC-v3 §16.9.3). -/
  inConstFun : Bool := false
  /-- Smart casts in force, by unique name (SPEC-v3 §1.2). -/
  narrow : List (String × Narrow) := []
  /-- Elaborating the body of a `partial fun` (SPEC-v3 §4.2): unmeasured `while` allowed. -/
  inPartial : Bool := false
  /-- Elaborating the body of a `comptime fun` (SPEC-v3 §7.3): may call comptime functions. -/
  inComptime : Bool := false
  /-- The function being elaborated (names the task functions lifted from it, §10.2). -/
  fname : String := ""
  /-- Elaborating an ordinary member of `cap class C` (an attenuation, SPEC-v3 §4.4): it
  may read `C`'s fields and build a `C`. -/
  capMember : Option String := none
  /-- Elaborating unsafe code (SPEC-v3 §11.4): an `unsafe fun` or an `unsafe { }` block. -/
  inUnsafe : Bool := false
  /-- The declared secrecy labels of the function's parameters (for lambda captures). -/
  paramLabels : List (String × Labels) := []
  /-- Elaborating a `suspend fun` or a `spawn { }` body (SPEC-v3 §10.2). -/
  inSuspend : Bool := false
  /-- The `scope { }` blocks around the current expression in this function or task body,
  innermost first, by the variable holding the scope's id (SPEC-v3 §10.2). -/
  concScopes : List String := []
  /-- The function-typed parameters of the template copy being elaborated (SPEC-v3 §3.5). -/
  fnParams : List (String × FnBind) := []
  /-- Elaborating a lambda's body: no `return`, `break` out of it, or `?` (§3.5). -/
  inLambda : Bool := false
  /-- Names bound by a statement that had an error (SPEC-v3 §7.10): a use is `Diag.poison`,
  so the statement using it is skipped without a second message. -/
  poisoned : List String := []
  /-- The `.rodata` heap constants bound as immutable locals of this body (`bindRoConsts`),
  by unique name: a place use reads the local, which `wrapRoLets` binds to the literal. -/
  roLocals : List (String × Const) := []
  /-- The number of the next lambda of this function (`elabLambda`): lambdas are named by their
  order in the function, not their position, so that an edit above one renames nothing. -/
  lamNext : Nat := 0
  deriving Inhabited

/-- What the use checks (`checkTyUse`) ask about a type, each a walk of every record and enum
it reaches: kept per type in `St.tyMemo`. -/
structure TyFacts where
  /-- `capInTy?` -/
  cap  : Option String := none
  /-- `tyHasConc` -/
  conc : Bool := false
  /-- `tyHasFn` -/
  fn   : Bool := false
  /-- `tyHasMap` -/
  map  : Bool := false
  deriving Inhabited

/-- A type `peekTy?` found, with what it depends on. The entry holds its keys, so none of them
can be freed while it is kept: the same address is then the same (immutable) value. -/
structure PeekEntry where
  pos     : Pos
  e       : Syntax.Expr
  scopes  : List (List (String × Local))
  narrow  : List (String × Narrow)
  tsubst  : List (String × Ty)
  tupleOk : Bool
  ty      : Ty
  deriving Inhabited

structure FunSig where
  params : List Param
  ret    : Ty
  /-- Type parameters of a generic function (SPEC-v3 §3.2). -/
  tparams : List String := []
  /-- Declared secrecy labels of the return type (v1 §9.5). -/
  retLabels : Labels := .pub
  deriving Inhabited

structure St where
  /-- The next field read is the receiver of another field read (`elabFieldRecv`). -/
  fieldRecv : Bool := false
  /-- The program is consensus code (`@consensus` or `--consensus`, SPEC-v3 §5.7): every
  float type and operation is an error. -/
  consensus : Bool := false
  /-- `peekTy?` is elaborating only for a type. -/
  peeking : Bool := false
  decls     : List Syntax.Decl
  /-- `decls` by name, the first declaration of each name (`findDecl?`); built by `declIndex`
  where the state is made. Empty: `findDecl?` searches `decls`. -/
  declIx    : Std.HashMap String Syntax.Decl := {}
  /-- Every `m` with a declaration named `X$m` (`decls`), and those of operator functions;
  built by `suffixIndex` with `declIx` (`elabExtMethod?`, `elabOperator?`). Read only when
  `sfxIx` is set; otherwise those scan `decls`. -/
  extSfx    : Std.HashSet String := {}
  opSfx     : Std.HashSet String := {}
  sfxIx     : Bool := false
  consts    : List Const := []
  /-- `consts` by name (`getConst`), kept with `consts` (which only `getConst` extends);
  read when the state was made by `initSt` (`sfxIx`). -/
  constIx   : Std.HashMap String Const := {}
  /-- `consts.map fun c => (c.name, c.value)`, kept with `consts` (read for every range). -/
  cvals     : List (String × Value) := []
  constBusy : List String := []
  /-- The names of the constants declared with a `.rodata` heap type (`Bytes`, `String`,
  fixed arrays of those; `roConstSyntax`), computed once (`bindRoConsts`). -/
  roNames   : Option (List String) := none
  datas     : List DataDef := []
  dataBusy  : List String := []
  /-- Function signatures by name, the last one recorded for a name (a map: it was only
  ever read with `lookup` and extended in front). -/
  sigs      : Std.HashMap String FunSig := {}
  funcs     : Array Func := #[]
  /-- The names in `funcs` (kept with it). -/
  funcNames : Std.HashSet String := {}
  funBusy   : List String := []
  callGraph : List (String × List (String × Pos)) := []
  f         : FState := {}
  /-- The functions evaluated at compile time for constants (`Program.ctFuncs`). -/
  ctFuncs   : List (String × Func) := []
  /-- Constants being folded and the functions their compile-time evaluation is elaborating,
  innermost first (to name a cycle). -/
  ctStack   : List String := []
  /-- The type parameters in scope (the generic function being elaborated, §3.2). -/
  tvars     : List String := []
  /-- Instance names used so far, with generic and type arguments (`Program.instances`). -/
  instances : List (String × String × List Ty) := []
  /-- The bounds of the type parameters in scope (`T: A + B`, SPEC-v3 §3.4). -/
  tbounds   : List (String × List String) := []
  /-- Traits and impls of the program (`Core.Traits`). -/
  traits    : List Traits.TraitInfo := []
  impls     : List Traits.ImplInfo := []
  /-- `par reduce` sites and their `combine` functions (`Program.reduces`). -/
  reduces   : List (Pos × String) := []
  /-- The position index (SPEC-v3 §7.6, `Core.Index`): `none` (off) unless `clever lsp`
  asks for it. -/
  index     : Option (Array Index.Entry) := none
  /-- Script mode (`.clvs`, SPEC-v3 §7.1): `some` with the script's tokens. -/
  script    : Option Script.Info := none
  /-- Task functions lifted from `spawn { }` so far (SPEC-v3 §10.2). -/
  taskNext  : Nat := 0
  /-- Spawn functions with their borrowed captures (`Tasks.checkLending`). -/
  spawnTbl  : Tasks.SpawnTable := []
  /-- The `Task$T` records made so far, with their result type `T`. -/
  taskTys   : List (String × Ty) := []
  /-- The `ActorRef$A` records made so far, with their actor class `A` (SPEC-v3 §10.2). -/
  actorRefs : List (String × String) := []
  /-- The `Channel$T` records made so far, with their element type `T`. -/
  chanTys   : List (String × Ty) := []
  /-- A template's type parameters bound to the types of one call site, while its copy is
  elaborated (SPEC-v3 §3.5). -/
  tsubst    : List (String × Ty) := []
  /-- Template copies made so far, by key (template, type arguments, lambdas). -/
  tplMemo   : List (String × String) := []
  /-- Functions Elab generated: lambdas and template copies (§3.5), in order. -/
  genFuncs  : List String := []
  /-- The impls of `Eq` and `Ord` Elab wrote for array types (`ensureArrayImpl`). -/
  arrayImpls : List (String × Ty) := []
  /-- Counter naming template copies. -/
  tplNext   : Nat := 0
  /-- How the next `elabFunc` elaborates a template (set just before the call). -/
  tplCtx    : Option TplCtx := none
  /-- Templates with a `once` parameter whose copy is being elaborated (§3.5: such a
  template cannot be recursive). -/
  tplBusy   : List String := []
  /-- Warnings, `LINE:COL: warning: …` (`Program.warnings`). -/
  warnings  : List String := []
  /-- Stored function types (SPEC-v3 §3.5 P6): the enum `Fn<sig>` of each signature written as
  a value type, with its parameters and result. -/
  fnTypes   : List (String × List (BorrowMode × Ty) × Ty) := []
  /-- The variants of the `Fn<sig>` enums, in order: enum, the function its `apply` arm calls
  (the lambda's function, or a named function), and the types of the captures it holds. -/
  fnArms    : List (String × String × List Ty) := []
  /-- Extra `@rolled`/`@unroll` loop hints emitted by built-in desugarings (e.g. `gpuLoadTile`). -/
  extraLoopHints : List (Pos × Bool) := []
  /-- Deferred hidden-declaration visibility errors (from `Pkg.Resolve`). -/
  hiddenErrs : Std.HashMap (Pos × String) String := {}
  /-- Original source alias names for aliased imports (from `Pkg.Resolve`). -/
  aliasSrc : Std.HashMap (Pos × String) String := {}
  /-- The target of the build: what `targetOs()` and `targetArch()` fold to (`Platform`). -/
  platform : Platform := Platform.host
  /-- `holdsCap?` by name: a function of `decls`, which never change. -/
  capMemo : Std.HashMap String (Option String) := {}
  /-- `tyFacts` by type, once every record and enum the type reaches is resolved. -/
  tyMemo : Std.HashMap Ty TyFacts := {}
  /-- The types `peekTy?` found in the statement being elaborated, newest first. An operator or
  method looks at the type of its operand and then elaborates it: without this, the work
  doubles with every level of nesting. -/
  peekMemo : List PeekEntry := []
  deriving Inhabited

unsafe def samePtrImpl {α : Type} (a b : α) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

/-- Are `a` and `b` one object (then they are equal; `false` says nothing)? -/
@[implemented_by samePtrImpl]
opaque samePtr {α : Type} (a b : α) : Bool

abbrev ElabM := StateT St (Except String)

/-- Record a position-index entry when the index is on. -/
@[inline] def recordIx (e : Index.Entry) : ElabM Unit :=
  modify fun s => match s.index with
    | some a => { s with index := some (a.push e) }
    | none => s

instance {α} : Inhabited (ElabM α) := ⟨throw "internal error"⟩

def throwAt {α} (p : Pos) (msg : String) : ElabM α := throw (p.errorAt msg)

/-- Deferred package visibility error for `(p, n)`, if `Pkg.Resolve` recorded one. -/
def hiddenErr? (p : Pos) (n : String) : ElabM (Option String) := do
  pure ((← get).hiddenErrs.get? (p, n))

/-- `unknown variable n`, or `Diag.poison` when `n`'s binding had an error (SPEC-v3 §7.10). -/
def unknownVar {α} (p : Pos) (n : String) : ElabM α := do
  if (← get).f.poisoned.contains n then throw Diag.poison
  if let some msg ← hiddenErr? p n then throwAt p msg
  throwAt p s!"unknown variable `{n}`"

/-- Does a written type mention `Secret`? -/
partial def mentionsSecret : Syntax.TypeExpr → Bool
  | .app _ n as => n == "Secret" || as.any mentionsSecret
  | .array _ e _ => mentionsSecret e
  | .tuple _ ts => ts.any mentionsSecret
  | _ => false

/-- Errors inside the copy `X.d` of a module declaration (v2 §3.2) name the instance. -/
def inInstance {α} (n : String) (act : ElabM α) : ElabM α :=
  match n.splitOn "." with
  | [x, _] => tryCatch act fun e =>
      throw (Diag.map (fun e => if e == Diag.poison || (e.splitOn "(in instance ").length > 1 then e
        else e ++ s!" (in instance {x})") e)
  | _ => act

/-- Name ↦ the first declaration of that name (what `List.find?` on `decls` returns). -/
def declIndex (ds : List Syntax.Decl) : Std.HashMap String Syntax.Decl :=
  ds.foldl (fun h d => if h.contains d.name then h else h.insert d.name d) {}

/-- The suffixes `m` of the declarations named `X$m` (for every `$` of the name): `n.endsWith
("$" ++ m)` for some declaration `n` exactly when `m` is in the set. Also those of operator
functions. -/
def suffixIndex (ds : List Syntax.Decl) : Std.HashSet String × Std.HashSet String :=
  ds.foldl (fun (ext, ops) d =>
    let parts := (d.name.splitOn "$").tail
    let sfx : List String := (List.range parts.length).map fun k => "$".intercalate (parts.drop k)
    let isOp := match d with | .func f => f.isOperator | _ => false
    (sfx.foldl (·.insert ·) ext, if isOp then sfx.foldl (·.insert ·) ops else ops)) ({}, {})

/-- The initial elaboration state of `ds`, its indexes built. -/
def initSt (ds : List Syntax.Decl) : St :=
  let (extSfx, opSfx) := suffixIndex ds
  { decls := ds, declIx := declIndex ds, extSfx, opSfx, sfxIx := true }

def findDecl? (n : String) : ElabM (Option Syntax.Decl) := do
  let s ← get
  if s.declIx.isEmpty then return s.decls.find? (·.name == n)
  return s.declIx.get? n

/-- The model of capability class `n` (SPEC-v3 §4.4), if `n` is one. -/
def capModelOf? (n : String) : ElabM (Option String) := do
  match ← findDecl? n with
  | some (.data d) => pure (d.capModel.map (·.2))
  | _ => pure none

/-- Post-states in laws (SPEC-v3 §4.6): in a law, a call `f(args)` of a function with `&mut`
parameters stands for the record of its result and the final values of those parameters:
`f(args).result` is the result and `f(args).after.q` the final value of the `&mut`
parameter `q`. Elaborated locally as the block that copies each `&mut` argument into a
fresh `var`, makes the call and yields the projection (the record itself is never built,
so these two projections, applied to the call itself, are the forms there are). -/
def postState? (p : Pos) (r : Syntax.Expr) (n : String) : ElabM (Option Syntax.Expr) := do
  let (call, proj?) : Option (Syntax.Expr) × Option String := match r, n with
    | .field _ c@(.call ..) "after", q => (some c, some q)
    | c@(.call ..), "result" => (some c, none)
    | _, _ => (none, none)
  let some (.call cp f args) := call | return none
  let some (.func d) ← findDecl? f | return none
  let muts := d.params.zipIdx.filter fun (q, _) => q.mode == .refMut
  if muts.isEmpty then return none
  if args.any (fun (.mk _ nm _ _) => nm.isSome) then
    throwAt cp s!"`{f}(..).{proj?.map (fun _ => "after") |>.getD "result"}`: write the arguments of `{f}` positionally"
  if args.length != d.params.length then return none
  let tmp (q : String) := s!"post${p.line}${p.col}${q}"
  let vars := muts.filterMap fun (q, i) => args[i]?.map fun (.mk ap _ v _) =>
    Syntax.Stmt.varDecl ap (tmp q.name) none v
  let args' := args.zipIdx.map fun (a, i) => match a with
    | .mk ap nm v tr => match muts.find? (·.2 == i) with
      | some (q, _) => Syntax.Arg.mk ap nm (.ident ap (tmp q.name)) tr
      | none => .mk ap nm v tr
  let c' := Syntax.Expr.call cp f args'
  match proj? with
  | some q =>
    unless muts.any (·.1.name == q) do
      throwAt p s!"`{f}(..).after.{q}`: `{f}` has no `&mut` parameter `{q}`"
    return some (.block p (vars ++ [.expr cp c', .expr p (.ident p (tmp q))]))
  | none =>
    return some (.block p (vars ++ [.valDecl cp (tmp "result") none c', .expr p (.ident p (tmp "result"))]))

/-- Is `n` a world capability (`@world cap class`, SPEC-v3 §4.4)? -/
def capWorld (n : String) : ElabM Bool := do
  match ← findDecl? n with
  | some (.data d) => pure d.capWorld
  | _ => pure false

/-- A record or enum that transitively holds capabilities (`Io`, SPEC-v3 §4.4): the first such
capability class. It is as affine as a capability: never constructed, copied, stored or returned. -/
partial def holdsCap? (n : String) : ElabM (Option String) := do
  if let some r := (← get).capMemo.get? n then return r
  let r ← go [] n
  modify fun s => { s with capMemo := s.capMemo.insert n r }
  return r
where
  inTy (seen : List String) : Syntax.TypeExpr → ElabM (Option String)
    | .named _ c => do
      if (← capModelOf? c).isSome then return some c
      go seen c
    | .array _ e _ | .optional _ e => inTy seen e
    | .app _ _ as | .tuple _ as => as.findSomeM? (inTy seen)
    | _ => pure none
  go (seen : List String) (n : String) : ElabM (Option String) := do
    if seen.contains n then return none
    let seen := n :: seen
    match ← findDecl? n with
    | some (.data d) =>
      if d.capModel.isSome then return none
      for f in d.fields do
        if let some c ← inTy seen f.ty then return some c
      return none
    | some (.enum ed) =>
      for v in ed.variants do
        for f in v.fields do
          if let some c ← inTy seen f.ty then return some c
      return none
    | _ => pure none

/-- Does a binding of type `t` own a capability (a capability, a record holding some such as
`Io`, a tuple of capabilities)? Such a binding may lend it `&mut` (SPEC-v3 §4.4). -/
def isCapBinding (t : Ty) : ElabM Bool := do
  match t with
  | .record n => pure ((← capModelOf? n).isSome || (← holdsCap? n).isSome)
  | .adt n ts =>
    if n.startsWith "Tuple$" then
      ts.anyM fun x => do match x with
        | .record r => pure ((← capModelOf? r).isSome)
        | _ => pure false
    else pure false
  | _ => pure false

/-- `private val` fields (SPEC-v3 §8.1, "Private fields"): only code in the declaring file
(the lines `privLines`) names field `n` of `dd`, or, with `n = none`, builds, copies or
destructures the record. -/
def checkPrivate (p : Pos) (dd : DataDef) (n : Option String) : ElabM Unit := do
  let outside (f : FieldDef) : Bool := f.priv && match f.privLines with
    | some (a, b) => !(a ≤ p.line && p.line < b)
    | none => false
  match n with
  | some n =>
    if let some f := dd.fields.find? (·.name == n) then
      if outside f then
        throwAt p s!"field `{n}` of `{dd.name}` is private to the file that declares `{dd.name}` (SPEC-v3 §8.1); use its functions"
  | none =>
    if let some f := dd.fields.find? outside then
      throwAt p s!"cannot build, copy or destructure `{dd.name}` here: its field `{f.name}` is private to the file that declares `{dd.name}` (SPEC-v3 §8.1); use its functions"

/-- A capability's fields are its model's, and nobody reads them (SPEC-v3 §4.4). -/
def noCapFields (p : Pos) (rn : String) (f : String) : ElabM Unit := do
  if rn.startsWith "Locked$" then
    throwAt p s!"a locked object is used only through its members (SPEC-v3 §10.12)"
  if rn.startsWith "Atomic$" then
    throwAt p s!"an `Atomic` is used only through its operations (`load`, `store`, `swap`, `fetchAdd`, `fetchSub`, `fetchAnd`, `fetchOr`, `compareAndSwap`; SPEC-v3 §10.12)"
  if (← capModelOf? rn).isSome && (← get).f.capMember != some rn then
    throwAt p s!"cannot read field `{f}` of capability `{rn}`: a capability is used only through its members"

/-- The model view of a type (SPEC-v3 §4.6): a capability type is its model. Contracts are
specifications about the model, so they see capability parameters this way. -/
def modelView (t : Ty) : ElabM Ty := do
  match t with
  | .record n => pure (match ← capModelOf? n with | some m => .record m | none => t)
  | t => pure t

def lookupLocal? (n : String) : ElabM (Option Local) := do
  let scopes := (← get).f.scopes
  if let some l := scopes.findSome? (·.lookup n) then return some l
  if (n.splitOn "::").length > 1 then
    let last := (n.splitOn "::").getLastD n
    if last == "it" || last == "this" then
      return scopes.findSome? (·.lookup last)
  pure none

/-- Resolve local `n` at position `p`, also recognizing implicitly bound `this`/`it` that
`Pkg.Resolve` renamed to a package-qualified global or an aliased import in `aliasSrc`. -/
def lookupLocalAt? (p : Pos) (n : String) : ElabM (Option Local) := do
  if let some src := (← get).aliasSrc.get? (p, n) then
    if src == "it" || src == "this" then
      return (← get).f.scopes.findSome? (·.lookup src)
    return none
  lookupLocal? n

/-! ### Target queries (`Platform`) -/

/-- `targetOs()` / `targetArch()` (no argument, not shadowed by a local or a declaration of
the program): the build's answer as UTF-8 bytes. -/
def targetQuery? : Syntax.Expr → ElabM (Option (List Nat))
  | .call p f [] => do
    unless f == "targetOs" || f == "targetArch" do return none
    if (← lookupLocalAt? p f).isSome || (← findDecl? f).isSome then return none
    let pl := (← get).platform
    let s := if f == "targetOs" then pl.os else pl.arch
    return some (s.toUTF8.toList.map (·.toNat))
  | _ => pure none

/-- A condition known at compile time because it tests the target: `q == "lit"` and
`q != "lit"` with `q` a target query (either side; two queries also), and `!`, `&&`, `||`
of such tests and `Bool` literals. `none` for anything else, also when no target query is
in it (a test such as `"a" == "b"` keeps its run-time meaning). -/
partial def staticTarget? (e : Syntax.Expr) : ElabM (Option Bool) := do
  let rec go : Syntax.Expr → ElabM (Option (Bool × Bool))  -- (value, mentions a query)
    | .boolLit _ b => pure (some (b, false))
    | .unary _ .not a => do
      let some (b, q) ← go a | return none
      pure (some (!b, q))
    | .binary _ op l r => do
      match op with
      | .and | .or =>
        let some (a, qa) ← go l | return none
        let some (b, qb) ← go r | return none
        pure (some (if op == .and then a && b else a || b, qa || qb))
      | .eq | .ne =>
        let side : Syntax.Expr → ElabM (Option (List Nat × Bool)) := fun e => do
          if let some bs ← targetQuery? e then return some (bs, true)
          match e with
          | .strLit _ [t] [] => pure (some (t, false))
          | _ => pure none
        let some (a, qa) ← side l | return none
        let some (b, qb) ← side r | return none
        unless qa || qb do return none
        pure (some (if op == .eq then a == b else a != b, true))
      | _ => pure none
    | _ => pure none
  match ← go e with
  | some (b, true) => pure (some b)
  | _ => pure none

def modifyF (g : FState → FState) : ElabM Unit :=
  modify fun s => { s with f := g s.f }

/-! ### Help lines (SPEC-v3 §7.10) -/

/-- The source names of the locals in scope. -/
def localNames : ElabM (List String) :=
  return (← get).f.scopes.flatMap (·.map (·.1))

/-- The names of the program's declarations that `ok` accepts (not the generated ones). -/
def declNames (ok : Syntax.Decl → Bool) : ElabM (List String) :=
  return ((← get).decls.filter ok).map (·.name) |>.filter fun n => !n.contains '$' && !n.contains '\''

/-- A help line for `unknown name n`: a local, constant or function spelled alike. -/
def nameHelp (n : String) : ElabM (Option String) := do
  -- `peekTy?` discards every message, and this one reads all the program's names
  if (← get).peeking then return none
  let ds ← declNames fun d => d matches .const _ | .func _
  return Diag.didYouMean? n ((← localNames) ++ ds)

/-- Names from other languages, with what Clever writes instead. -/
def foreignFunHelp? : String → Option String
  | "switch" | "match" => some "Clever's `switch` is `when (x) { A -> .. else -> .. }`"
  | "println" | "print" | "printf" | "puts" =>
    some "output goes through the `io` capability: `fun main(io: Io)`, then `io.out.println(b\"..\")`"
  | "sizeof" | "typeof" => some "Clever has no `sizeof`/`typeof`"
  | "assert" => some "state a fact with `requires`/`ensures` on the function, or `if (!c) { unreachable() }`"
  | _ => none

/-- A help line for `unknown function f`. -/
def funHelp (f : String) (extra : List String := []) : ElabM (Option String) := do
  if (← get).peeking then return none
  if let some h := foreignFunHelp? f then return some h
  let ds ← declNames fun d => d matches .func _ | .data _
  return Diag.didYouMean? f ((← localNames) ++ extra ++ ds)

/-- Built-in type names, for "did you mean". -/
def builtinTypeNames : List String :=
  ["Bool", "U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128", "F32", "F64",
   "FastF32", "Unit", "Array", "Slice", "Bytes", "Vec", "Secret", "Option", "Result", "String",
   "Buf", "Map", "Set"]

/-- Type names from other languages, with Clever's. -/
def foreignTypeHelp? : String → Option String
  | "int" | "long" | "usize" | "size_t" | "uint" | "u64" => some "write `U64` (Clever's integer types are U8 .. U128 and I8 .. I128)"
  | "i32" | "int32" => some "write `I32`"
  | "bool" | "boolean" => some "write `Bool`"
  | "str" | "string" => some "write `String` (text) or `Bytes` (bytes)"
  | "void" => some "write `Unit`, or leave the result type out"
  | _ => none

/-- A help line for `unknown type n`. -/
def typeHelp (n : String) : ElabM (Option String) := do
  let ds ← declNames fun d => d matches .data _ | .enum _ | .trait _
  match Diag.didYouMean? n (ds ++ builtinTypeNames) with
  | some h => return some h
  | none => return foreignTypeHelp? n

/-- The methods every integer has: the primitives and the conversions. -/
def scalarMethodNames : List String :=
  Prim.names ++ Width.all.flatMap fun w =>
    ["to", "trunc", "checked"].flatMap fun c => [s!"{c}U{w.bits}", s!"{c}I{w.bits}"]

/-- A help line for `unknown method m`: a built-in method or an extension function
(`R.m`) spelled alike. -/
def methodHelpOf (decls : List Syntax.Decl) (m : String) : Option String :=
  let exts := (decls.map (·.name)).filterMap fun n =>
    match n.splitOn "$" with
    | [_, m'] => some m'
    | _ => none
  Diag.didYouMean? m (scalarMethodNames ++ exts ++ ["len", "copy"])

def methodHelp (m : String) : ElabM (Option String) := do
  return methodHelpOf (← get).decls m

/-- A help line for reading field `n` of a value that has no fields: the method it may mean. -/
def fieldOnValueHelp? (n : String) (t : Ty) : Option String :=
  if ["length", "size", "count"].contains n then
    match t with
    | .str | .buf _ | .slice _ | .array .. => some "the length is the field `.len` (no parentheses)"
    | _ => none
  else none

/-- The type name of an integer type (`U32`, `I64`), if it is one. -/
def intTyName? : Ty → Option String
  | .uint w => some s!"U{w.bits}"
  | .sint w => some s!"I{w.bits}"
  | _ => none

/-- A help line for `type mismatch: expected e, found t`: the conversion between two integer
types, a comparison for a `Bool`. -/
def mismatchHelp? (e t : Ty) : Option String :=
  match intTyName? e, intTyName? t with
  | some en, some _ =>
    let widen := match e, t with
      | .uint we, .uint wt | .sint we, .sint wt => wt.le we && wt != we
      | .sint we, .uint wt => wt.lt we
      | _, _ => false
    if widen then some s!"convert it with `.to{en}()` (every {t} fits in {e})"
    else some s!"convert it with `.checked{en}()` (traps when the value does not fit) or `.trunc{en}()` (keeps the low bits)"
  | none, some _ =>
    if e == .bool then some "compare it, e.g. `x != 0`" else none
  | _, none => none

partial def freshFrom (base : String) : ElabM String := do
  let f := (← get).f
  let c := f.counter + 1
  let n := s!"{base}'{c}"
  modifyF fun f => { f with counter := c }
  if f.used.contains n then freshFrom base
  else
    modifyF fun f => { f with used := n :: f.used }
    pure n

/-- A unique binder name for source name `base`. -/
def freshName (base : String) : ElabM String := do
  if (← get).f.used.contains base then freshFrom base
  else
    modifyF fun f => { f with used := base :: f.used }
    pure base

def freshTemp : ElabM String := freshFrom "tmp"

def pushScope : ElabM Unit := modifyF fun f => { f with scopes := [] :: f.scopes }

/-- Run `k` (a loop body) with `kind` as the innermost loop. -/
def inLoop {α} (kind : LoopKind) (k : ElabM α) : ElabM α := do
  modifyF fun f => { f with loops := kind :: f.loops }
  let r ← k
  modifyF fun f => { f with loops := f.loops.tail }
  pure r
def popScope : ElabM Unit := modifyF fun f => { f with scopes := f.scopes.tail }

def bindLocal (p : Pos) (n : String) (ty : Ty) (kind : LocalKind) : ElabM Local := do
  -- a `val` holding a capability owns it, so it may lend it `&mut` to the capability's
  -- members (`val (out, ..) = io; out.println(..)`, SPEC-v3 §4.1, §4.4): it is bound as a `var`
  let kind ← if kind == .val then (do
      if (← isCapBinding ty) then pure LocalKind.var else pure kind) else pure kind
  let scopes := (← get).f.scopes
  let cur := scopes.headD []
  if (cur.lookup n).isSome then throwAt p s!"`{n}` is already declared in this scope"
  -- `val acc = acc +% i` in a loop body declares a new `acc` instead of updating the outer
  -- `var` (SPEC-v1 §12.1): legal, and almost always meant as `acc = …`
  if kind == .val && !p.isNone then
    if let some outer := scopes.tail.findSome? (·.lookup n) then
      if outer.kind == .var then
        let w := p.errorAt (s!"warning: `val {n}` shadows the `var {n}` declared at " ++
          s!"{outer.pos.line}:{outer.pos.col}; to update that variable write `{n} = …`")
        modify fun s => if s.warnings.contains w then s else { s with warnings := s.warnings ++ [w] }
  let u ← freshName n
  -- the binding of a source name, for the position index (SPEC-v3 §7.6)
  if !p.isNone && !n.contains '$' then
    recordIx { pos := p, defPos := some p, what := "decl", name := n, kind := kind.tag,
               ty := some (toString ty) }
  let l : Local := { uname := u, ty, kind, pos := p }
  modifyF fun f => { f with scopes := ((n, l) :: cur) :: f.scopes.tail }
  pure l

/-- Run `act` (a statement, a function) with a `peekMemo` of its own: the list stays short. -/
def withPeekMemo {α} (act : ElabM α) : ElabM α := do
  let saved := (← get).peekMemo
  modify fun s => { s with peekMemo := [] }
  let r ← act
  modify fun s => { s with peekMemo := saved }
  pure r

def withFState {α} (fs : FState) (act : ElabM α) : ElabM α := withPeekMemo do
  let saved := (← get).f
  modifyF fun _ => fs
  let r ← act
  modifyF fun _ => saved
  pure r

def setRange (n : String) (r : Range) : ElabM Unit :=
  modifyF fun f => { f with ranges := (n, r) :: f.ranges }

def rangeE (e : Expr) : ElabM Range := do
  let s ← get
  pure (rangeOf s.f.ranges (s.consts.map fun c => (c.name, c.value)) e)

/-- `rangeE` as compiled (`@[csimp] rangeE_eq_fast`): the constants are looked up where a
range reads one, instead of mapping all of them on every query (which took a quarter of a
large build's time). `rangeE` stays the definition the proofs (`RangeProofs.needCheck_eq`)
are stated against. -/
def rangeEFast (e : Expr) : ElabM Range := do
  let s ← get
  pure (rangeOfL s.f.ranges (fun n => (s.consts.find? (·.name == n)).map (·.value)) e)

theorem lookup_map_consts (cs : List Const) (n : String) :
    (cs.map fun c => (c.name, c.value)).lookup n = (cs.find? (·.name == n)).map (·.value) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.lookup_cons, List.find?_cons]
    by_cases h : c.name = n
    · simp [h]
    · have h' : (n == c.name) = false := by simp; exact fun e => h e.symm
      have h'' : (c.name == n) = false := by simp [h]
      simp [h', h'', ih]

@[csimp] theorem rangeE_eq_fast : @rangeE = @rangeEFast := by
  funext e
  simp only [rangeE, rangeEFast, rangeOf_eq_rangeOfL, lookup_map_consts]

def setRangeOf (n : String) (e : Expr) : ElabM Unit := do
  if e.ty.isUInt then setRange n (← rangeE e)

/-! ### Range views of one root (v2 §4.2)

A call (or `copyFrom`) that borrows two range views of one root, at least one `&mut`, gets
an overlap check after its arguments are evaluated. Core has no "after the arguments" point
inside a call, so Elab makes one: every argument is evaluated, in its position, into
`val` temporaries (by-value arguments, index and `sub` operands), each bounds check runs as
it would have in place (a *probe*: `.len` of the place with that one check on), and the
call then borrows the same places with every check off (proved: the probes passed, the
operands are immutable temporaries and a root's length never changes). The overlap checks
(`SliceOp.disjoint`) sit between the probes and the call. Trap order and reasons are those
of the original left-to-right evaluation. -/

def isLitOrConst : Expr → Bool
  | .lit .. | .boolLit .. | .unit _ | .const .. => true
  | _ => false

/-- An operand that needs no temporary: it reads nothing a later argument could change. -/
def stableOperand (later : List CallArg) : Expr → Bool
  | .lit .. | .boolLit .. | .unit _ | .const .. => true
  | .var _ n _ => !later.any (Ownership.writesA n)
  | _ => false

/-- Bind `e` to a fresh `val` unless it is `stable`. -/
def hoistExpr (stable : Bool) (e : Expr) : ElabM (Expr × List Stmt) := do
  if stable then return (e, [])
  let t ← freshTemp
  setRangeOf t e
  pure (.var e.ty t .own, [.let {} t e.ty false e])

/-- `probe pl`: evaluate place `pl` (whose operands are already temporaries) for its checks. -/
def probe (pos : Pos) (pl : Place) : Stmt := .expr pos (.sliceOp .u64 pos .len [pl] [] false)

/-- A place with its operands hoisted into temporaries and its checks run by probes, root
first; the result has every check off. -/
partial def hoistArgPlace : Place → ElabM (Place × List Stmt)
  | .field t b r n k => do
    let (b', ss) ← hoistArgPlace b
    pure (.field t b' r n k, ss)
  | .index t pos b i chk => do
    let (b', ss) ← hoistArgPlace b
    let (i', si) ← hoistExpr (isLitOrConst i) i
    -- the check `i < len b` is the check of `b.sub(i, 1)`
    let i64 := if i'.ty == Ty.u64 then i' else Expr.cast .u64 .zext i'
    let pr := if chk then [probe pos (.sub (.slice t) pos b' i64 (.lit .u64 1) true)] else []
    pure (.index t pos b' i' false, ss ++ si ++ pr)
  | .sub t pos b o n chk => do
    let (b', ss) ← hoistArgPlace b
    let (o', so) ← hoistExpr (isLitOrConst o) o
    let (n', sn) ← hoistExpr (isLitOrConst n) n
    let pr := if chk then [probe pos (.sub t pos b' o' n' true)] else []
    pure (.sub t pos b' o' n' false, ss ++ so ++ sn ++ pr)
  | .records t pos b o n chk => do
    let (b', ss) ← hoistArgPlace b
    let (o', so) ← hoistExpr (isLitOrConst o) o
    let (n', sn) ← hoistExpr (isLitOrConst n) n
    let pr := if chk then [probe pos (.records t pos b' o' n' true)] else []
    pure (.records t pos b' o' n' false, ss ++ so ++ sn ++ pr)
  | pl => pure (pl, [])

/-- Start of a range view and the number of root elements per element of the view, in
elements of the root; the operands are pure. A view's offset counts elements of its base,
and a `records` view has `R.SIZE / elemSize` base elements per record (§4.4). The products
and sums cannot overflow: each view's bounds check bounds them by the root's length. -/
partial def rootStart (env : RecordEnv) : Place → Option (Expr × Nat)
  | .var .. => some (.lit .u64 0, 1)
  | .sub _ pos b o _ _ => do
    let (a, sc) ← rootStart env b
    some (addScaled pos a o sc, sc)
  | .records t pos b o _ _ => do
    let (a, sc) ← rootStart env b
    let some et := b.elemTy? | none
    let .slice rt := t | none
    let k := Ty.sizeOf env rt / Ty.sizeOf env et
    some (addScaled pos a o sc, sc * k)
  | _ => none
where
  addScaled (pos : Pos) (a o : Expr) (sc : Nat) : Expr :=
    let o' := if sc == 1 then o else .binary .u64 pos .mulWrap o (.lit .u64 sc)
    match a with
    | .lit _ 0 => o'
    | _ => .binary .u64 pos .addWrap a o'

/-- Start and length, in elements of the root, of a range view whose operands are pure. -/
def rootRange (env : RecordEnv) (pl : Place) : Option (Expr × Expr) := do
  match pl with
  | .sub _ pos b _ n _ | .records _ pos b _ n _ =>
    unless pl.rangeRoot?.isSome do none
    let (a, _) ← rootStart env pl
    let (_, sc) ← rootStart env (match pl with | .records .. => pl | _ => b)
    let len := if sc == 1 then n else .binary .u64 pos .mulWrap n (.lit .u64 sc)
    some (a, len)
  | _ => none

/-- The pairs `(i, j)`, `i < j`, of places in `ps` that are range views of one root with at
least one written (`muts`): these need an overlap check. -/
def viewPairs (ps : List (Place × Bool)) : List (Nat × Nat) := Id.run do
  let mut out := []
  for ((a, ma), i) in ps.zipIdx do
    for ((b, mb), j) in ps.zipIdx do
      if i < j && (ma || mb) && a.rangeRoot?.isSome && a.rangeRoot? == b.rangeRoot? then
        out := out ++ [(i, j)]
  return out

/-- The borrowed place of an argument and whether it is `&mut`. -/
def argPlace? : CallArg → Option (Place × Bool)
  | .ref p => some (p, false)
  | .refMut p => some (p, true)
  | _ => none

/-- The overlap checks of `pairs` over the (hoisted) places `ps`. -/
def disjointChecks (env : RecordEnv) (pos : Pos) (ps : List Place) (pairs : List (Nat × Nat)) :
    List Stmt :=
  pairs.filterMap fun (i, j) => do
    let a ← ps[i]?
    let b ← ps[j]?
    let (a1, n1) ← rootRange env a
    let (a2, n2) ← rootRange env b
    some (.expr pos (.sliceOp .unit pos .disjoint [a, b] [a1, n1, a2, n2] true))

/-- Does an argument of the call `f(args)` write a variable that another one borrows? The rule
of `Ownership.chkCall`, for calls whose arguments Elab moves into statements before the call,
where that check cannot see them: a `&mut` root is written by no other argument, a `&` root by
no later one. With `own`, a place's own operands may not write its root either (its checks run
before the call, one operand at a time). -/
def argWriteConflict? (f : String) (args : List CallArg) (own : Bool) : Option String :=
  let writes (r : String) : CallArg → Bool
    | .val e | .refTemp e => Ownership.writesE r e
    | .ref q | .refMut q => Ownership.writesP r q
  args.zipIdx.findSome? fun (a, i) => do
    let (pl, mut_) ← argPlace? a
    let r := pl.root
    if own && Ownership.writesP r pl then
      some s!"`{displayName r}` is borrowed by `{f}` and modified by the operands of the same view"
    else if (args.zipIdx.any fun (b, j) => (if mut_ then i != j else i < j) && writes r b) then
      some (if mut_ then
          s!"`{displayName r}` is passed as `&mut` to `{f}` and modified by another argument of the same call"
        else s!"`{displayName r}` is borrowed by `{f}` and modified by a later argument of the same call")
    else none

/-- A call whose arguments borrow two range views of one root (at least one `&mut`):
hoist the arguments and check the overlaps before the call (v2 §4.2). Otherwise the call
unchanged. -/
def withOverlapChecks (ret : Ty) (pos : Pos) (callee : String) (args : List CallArg) :
    ElabM Expr := do
  let pairs := viewPairs (args.map fun a => (argPlace? a).getD (default, false))
  if pairs.isEmpty then return .call ret pos callee args
  -- the checks below run before the call: no argument may replace what they checked
  if let some msg := argWriteConflict? (displayFn callee) args (own := true) then throwAt pos msg
  let mut ss : List Stmt := []
  let mut out : List CallArg := []
  for (a, k) in args.zipIdx do
    let later := args.drop (k + 1)
    match a with
    | .val e =>
      let (e', s) ← hoistExpr (stableOperand later e) e
      ss := ss ++ s; out := out ++ [.val e']
    | .refTemp e =>
      let (e', s) ← hoistExpr (stableOperand later e) e
      ss := ss ++ s; out := out ++ [.refTemp e']
    | .ref pl => let (pl', s) ← hoistArgPlace pl; ss := ss ++ s; out := out ++ [.ref pl']
    | .refMut pl => let (pl', s) ← hoistArgPlace pl; ss := ss ++ s; out := out ++ [.refMut pl']
  let places := out.map fun a => ((argPlace? a).map (·.1)).getD default
  pure (.block ret (ss ++ disjointChecks (← get).datas pos places pairs)
    (.call ret pos callee out))

/-- `pl` with the checks of `orig`, the place it was made from (`hoistArgPlace`). -/
partial def withChecksOf : Place → Place → Place
  | .field _ b .., .field t b' r n k => .field t (withChecksOf b b') r n k
  | .index _ _ b _ c, .index t p b' i _ => .index t p (withChecksOf b b') i c
  | .sub _ _ b _ _ c, .sub t p b' o n _ => .sub t p (withChecksOf b b') o n c
  | .records _ _ b _ _ c, .records t p b' o n _ => .records t p (withChecksOf b b') o n c
  | _, pl => pl

/-- The written arguments of a call that leaves out defaults (SPEC-v3 §1.2), as `(parameter,
position, argument)` in the order they are written, evaluated in that order into statements
before the call: a by-value argument into a temporary; the operands of a borrowed place into
temporaries, with its checks, when a later argument does something. (The place keeps its
checks: it is read at the call.) Returns the statements and the arguments. -/
def settleArgs (p : Pos) (f : String) (given : List (Nat × Pos × CallArg)) :
    ElabM (List Stmt × List (Nat × CallArg)) := do
  if let some msg := argWriteConflict? (displayFn f) (given.map (·.2.2)) (own := false) then
    throwAt p msg
  -- reading a variable or a literal has no effect and no trap
  let inert : Expr → Bool
    | .var .. => true
    | e => isLitOrConst e
  let mut lets : List Stmt := []
  let mut out : List (Nat × CallArg) := []
  for ((k, ap, c), i) in given.zipIdx do
    let later := (given.drop (i + 1)).any fun (_, _, b) => match b with
      | .val e | .refTemp e => !inert e
      | .ref q | .refMut q => !(q matches .var .. | .const ..)
    match c with
    | .val e =>
      let n ← freshTemp
      setRangeOf n e
      lets := lets ++ [.let ap n e.ty false e]
      out := out ++ [(k, .val (.var e.ty n .own))]
    | .refTemp e =>
      let (e', ss) ← hoistExpr (!later || isLitOrConst e) e
      lets := lets ++ ss
      out := out ++ [(k, .refTemp e')]
    | .ref pl =>
      let (pl', ss) ← if later then hoistArgPlace pl else pure (pl, [])
      lets := lets ++ ss
      out := out ++ [(k, .ref (withChecksOf pl pl'))]
    | .refMut pl =>
      let (pl', ss) ← if later then hoistArgPlace pl else pure (pl, [])
      lets := lets ++ ss
      out := out ++ [(k, .refMut (withChecksOf pl pl'))]
  pure (lets, out)

def needCheck (idx : Expr) (len : Nat) : ElabM Bool := do
  return !((← rangeE idx).hi < len)

/-- Run `act` with the tuple permission set to `ok`. -/
def withTupleOk {α} (ok : Bool) (act : ElabM α) : ElabM α := do
  let old := (← get).f.tupleOk
  modifyF fun f => { f with tupleOk := ok }
  let r ← act
  modifyF fun f => { f with tupleOk := old }
  pure r

/-- Value of an elaborated integer expression that is a compile-time constant: built from
literals and `const`s only (no variables, no calls). -/
def constNat? (e : Expr) : ElabM (Option Nat) := do
  let cvals := (← get).cvals
  match Eval.evalClosed cvals e with
  | .ok (.uint _ v) => pure (some v)
  | _ => pure none

partial def tyHasVec : Ty → Bool
  | .vec .. => true
  | .array e _ | .slice e => tyHasVec e
  | .tuple ts => ts.any tyHasVec
  | _ => false

/-- Does the type contain a sum type (SPEC-v3 §1)? Records are looked at by name only. -/
partial def tyHasAdt : Ty → Bool
  | .adt .. => true
  | .array e _ | .slice e => tyHasAdt e
  | .tuple ts => ts.any tyHasAdt
  | _ => false

/-- Does `t` hold a stored function (SPEC-v3 §3.5 P6), also inside records (to depth
`d`; records are not recursive)? -/
partial def tyHasFn (env : RecordEnv) (d : Nat) (t : Ty) : Bool :=
  go [] d t
where
  -- `seen`: the types already being visited (a recursive enum, SPEC-v3 §1.7 D4, contains
  -- itself, and its fields are visited once)
  go (seen : List String) : Nat → Ty → Bool
  | 0, _ => false
  | d + 1, .adt n [] =>
    n.startsWith "Fn<(" || (!seen.contains n &&
      ((env.find? n).map fun dd => dd.variants.any (·.fields.any (go (n :: seen) 15 ·.ty))).getD false)
  | d + 1, .adt _ as => as.any (go seen d)
  | d + 1, .array e _ | d + 1, .slice e => go seen d e
  | d + 1, .tuple ts => ts.any (go seen d)
  | d + 1, .record n => !seen.contains n &&
      ((env.find? n).map fun dd => dd.fields.any (go (n :: seen) d ·.ty)).getD false
  | _, _ => false

/-- Does `t` hold a `Task<T>`, `ActorRef<A>` or `Channel<T>` (SPEC-v3 §10.1)? -/
partial def tyHasConc (env : RecordEnv) : Nat → Ty → Bool
  | 0, _ => false
  | d + 1, .record n =>
    n.startsWith "Task$" || n.startsWith "ActorRef$" || n.startsWith "Channel$" ||
      ((env.find? n).map fun dd => dd.fields.any (tyHasConc env d ·.ty)).getD false
  | d + 1, .array e _ | d + 1, .slice e => tyHasConc env d e
  | d + 1, .tuple ts | d + 1, .adt _ ts => ts.any (tyHasConc env d)
  | _, _ => false

/-- Does `t` contain an enum, `Option` or `Result` anywhere (including inside records and
`Buf`/`Slice`)? Exhaustive over `Core.Ty`. A generic record (`Ty.adt` until Mono, SPEC-v3 §3.2)
is treated as a record. -/
partial def tyHasEnum (env : RecordEnv) (t : Ty) (seen : List String := []) : Bool :=
  match t with
  | .adt n as =>
    if seen.contains n then false
    else if let some d := RecordEnv.genericRecord? env t then
      d.fields.any fun f => tyHasEnum env f.ty (n :: seen)
    else true
  | .record r =>
    if seen.contains r then false
    else match env.find? r with
      | some d => d.fields.any fun f => tyHasEnum env f.ty (r :: seen)
      | none => false
  | .array e _ | .slice e | .buf e => tyHasEnum env e seen
  | .tuple ts => ts.any fun x => tyHasEnum env x seen
  | .bool | .uint _ | .sint _ | .float _ _ | .unit | .vec _ _ | .tvar _ | .str | .rawPtr => false

/-- Does `t` contain a `Map` or `Set` anywhere? Exhaustive over `Core.Ty`. -/
partial def tyHasMap (env : RecordEnv) (t : Ty) (seen : List String := []) : Bool :=
  if (MapGen.info? t).isSome then true
  else match t with
    | .record r =>
      if seen.contains r then false
      else match env.find? r with
        | some d => d.fields.any fun f => tyHasMap env f.ty (r :: seen)
        | none => false
    | .adt n as =>
      if seen.contains n then false
      else
        let recHas := match RecordEnv.genericRecord? env t with
          | some d => d.fields.any fun f => tyHasMap env f.ty (n :: seen)
          | none => match RecordEnv.enumDef? env t with
            | some d => d.variants.any fun v => v.fields.any fun f => tyHasMap env f.ty (n :: seen)
            | none => false
        recHas || as.any fun x => tyHasMap env x (n :: seen)
    | .array e _ | .slice e | .buf e => tyHasMap env e seen
    | .tuple ts => ts.any fun x => tyHasMap env x seen
    | .bool | .uint _ | .sint _ | .float _ _ | .unit | .vec _ _ | .tvar _ | .str | .rawPtr => false

/-- The capability class a type is or contains (arrays, slices, tuples), if any. -/
partial def capInTy? : Ty → ElabM (Option String)
  | .record n => do
    if (← capModelOf? n).isSome then return some n
    return (← holdsCap? n).map fun _ => n
  | .array e _ | .slice e | .buf e => capInTy? e
  | .tuple ts | .adt _ ts => ts.findSomeM? capInTy?
  | _ => pure none

/-- Is every record and enum that `t` reaches in `env` (so that what a walk of `t` finds can no
longer change: definitions are only added)? -/
partial def tyResolved (env : RecordEnv) (t : Ty) : Bool := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut work := [t]
  while let x :: xs := work do
    work := xs
    let (n?, as) : Option String × List Ty := match x with
      | .record n => (some n, [])
      | .adt n as => (if n == "Option" || n == "Result" || n.startsWith "std$" then none else some n, as)
      | .array e _ | .slice e | .buf e => (none, [e])
      | .tuple ts => (none, ts)
      | _ => (none, [])
    work := as ++ work
    if let some n := n? then
      unless seen.contains n do
        seen := seen.insert n
        let some d := env.find? n | return false
        work := d.fields.map (·.ty) ++ d.variants.flatMap (·.fields.map (·.ty)) ++ work
  return true

/-- The answers of `capInTy?`, `tyHasConc`, `tyHasFn` and `tyHasMap` for `t` (`St.tyMemo`). -/
def tyFacts (t : Ty) : ElabM TyFacts := do
  if t matches .bool | .uint _ | .sint _ | .float _ _ | .unit | .vec _ _ | .tvar _ | .str | .rawPtr then
    return {}
  if let some r := (← get).tyMemo.get? t then return r
  let cap ← capInTy? t
  let env : RecordEnv := (← get).datas
  let r : TyFacts := { cap, conc := tyHasConc env 16 t, fn := tyHasFn env 16 t, map := tyHasMap env t }
  if tyResolved env t then modify fun s => { s with tyMemo := s.tyMemo.insert t r }
  return r

/-- A component of a tuple of scalars (SPEC-v1 §4.2). -/
def isScalarComponent (t : Ty) : Bool := t.isBool || t.isInt || t.isFloat || t.isVec

/-- The record `Tuple$n<ts..>` (SPEC-v3 §16.8), declared on first use: a generic record with
fields `_0`, .., `_{n-1}`. -/
def tupleRecTy (ts : List Ty) : ElabM Ty := do
  let n := Ty.tupleRecName ts.length
  unless (← get).datas.any (·.name == n) do
    let ps := (List.range ts.length).map fun k => s!"T{k}"
    let fields : List FieldDef := ps.zipIdx.map fun (v, k) => { name := s!"_{k}", ty := .tvar v }
    modify fun s => { s with datas := s.datas ++ [{ name := n, fields, tparams := ps }] }
  pure (.adt n ts)

/-- A component of a tuple that holds an aggregate or heap component: anything generic code
holds (SPEC-v3 §3.2), so not a `Vec`, a slice, `Unit` or another tuple. -/
partial def checkTupleRecComponent (p : Pos) (t : Ty) : ElabM Unit := do
  if t.isTupleLike then throwAt p "a tuple cannot be a component of a tuple"
  let rec ok : Ty → Bool
    | .bool | .uint _ | .sint _ | .float _ _ | .record _ | .tvar _ | .str | .rawPtr => true
    | .array e _ | .buf e => ok e
    | .adt _ as => as.all ok
    | _ => false
  unless ok t do
    throwAt p s!"a tuple component of type {t} is not allowed: a tuple holding an array, record, enum or heap value holds no Vec, slice or Unit components"

/-- A type of a `.rodata` heap constant (issue #54): `Bytes`, `String`, or a non-empty fixed
array of those (nested arrays too). Its value is a literal: every handle is an immortal static
block (rc = IMMORTAL), so it is read, borrowed, shared and dropped without allocating. -/
partial def roConstTy : Ty → Bool
  | .str => true
  | .buf e => e == .u8
  | .array e n => n > 0 && roConstTy e
  | _ => false

/-- An elaborated `.rodata` constant initializer: `b".."`, `x".."`, a string literal without
`${..}`, or an array literal of those. -/
partial def roLitE : Expr → Bool
  | .sliceOp _ _ (.bufLit _) [] [] _ => true
  | .arrayLit _ es => es.all roLitE
  | _ => false

/-- The compile-time value of a `.rodata` literal (`roLitE`). -/
partial def roLitValue : Expr → Value
  | .sliceOp .str _ (.bufLit bs) _ _ _ => .str bs
  | .sliceOp _ _ (.bufLit bs) _ _ _ => .buf .u8 (bs.map (.uint .w8 ·))
  | .arrayLit (.array et _) es => .array et (es.map roLitValue)
  | _ => .unit

/-- Is the declared type syntax a `.rodata` constant type (`Bytes`, `String`, `Array` of
those)? Decides, without elaborating, which constants `bindRoConsts` binds. -/
partial def roConstSyntax : Syntax.TypeExpr → Bool
  | .named _ n => n == "Bytes" || n == "String"
  | .array _ e _ => roConstSyntax e
  | _ => false

/-- Reject a type where the language does not allow it (see `TyUse`). -/
def checkTyUse (p : Pos) (u : TyUse) (t : Ty) : ElabM Unit := do
  -- a capability is only ever a borrowed parameter (SPEC-v3 §4.4: affine, never an element
  -- or a field, never stored or returned; owned parameters are refused by `elabFunc`)
  let facts ← tyFacts t
  if let some c := facts.cap then
    let top := match t with | .record _ => true | _ => false
    -- a tuple of capabilities: the result of a split (`net.split(): (Net, Net)`), bound by
    -- destructuring
    let capTuple ← match t with
      | .adt n ts => do
        if !(n.startsWith "Tuple$") then pure false
        else ts.allM fun x => do match x with
          | .record r => pure ((← capModelOf? r).isSome || (← holdsCap? r).isNone)
          | x => pure ((← capInTy? x).isNone)
      | _ => pure false
    let elemMsg := s!"capability `{c}` cannot be an element of an array, a slice, a tuple or an enum (SPEC-v3 §4.4)"
    match u with
    | .paramRef _ | .paramOwn _ =>
      unless top do throwAt p elemMsg
    | .field =>
      -- the standard capabilities are the fields of `Io` (SPEC-v3 §4.4)
      unless top && (← capWorld c) do
        throwAt p s!"capability `{c}` cannot be a field of a record (SPEC-v3 §4.4)"
    -- a capability moves (SPEC-v3 §4.4): it may be returned and bound to a local
    | .result _ | .localVal | .localVar => unless top || capTuple do throwAt p elemMsg
    | .lawParam => throwAt p s!"a law over a capability is stated over its model: use the model type instead of `{c}` (SPEC-v3 §4.6)"
    | _ => throwAt p s!"capability `{c}` cannot be stored here: a capability is affine (SPEC-v3 §4.4)"
  -- a stored function (SPEC-v3 §3.5 P6) is a variant of an enum of this program only
  -- a task, actor or channel is an id of one scheduler run (SPEC-v3 §10.1)
  if facts.conc then
    match u with
    | .paramOwn true | .paramRef true | .result true =>
      throwAt p s!"{t} cannot cross an export or extern boundary: tasks, actors and channels exist only inside one run of the program's scheduler (SPEC-v3 §10.1)"
    | _ => pure ()
  if facts.fn then
    match u with
    | .paramOwn true | .paramRef true | .result true =>
      throwAt p s!"a stored function ({t}) cannot cross an export or extern boundary: its values are the lambdas and functions of this program (SPEC-v3 §3.5 P6)"
    | _ => pure ()
  if facts.map then
    match u with
    | .paramOwn true | .paramRef true | .result true =>
      throwAt p s!"not implemented yet: {t} at an export or extern boundary (SPEC-v3 §2.4)"
    | _ => pure ()
  -- an address of unsafe code never crosses the host boundary (SPEC-v3 §11.4)
  if t == .rawPtr then
    match u with
    | .paramOwn true | .paramRef true | .result true =>
      throwAt p "a RawPtr cannot cross an export or extern boundary (SPEC-v3 §11.4)"
    | _ => pure ()
  -- a generic record (`Ty.adt` until Mono, SPEC-v3 §3.2) is a record here
  if tyHasAdt t && tyHasEnum (← get).datas t then
    match u with
    | .constTy => throwAt p "not implemented yet: constants of an enum, Option or Result type"
    | _ => pure ()
  if t.isTupleRec then
    match u with
    | .result _ => pure ()
    | .paramOwn _ | .paramRef _ | .lawParam =>
      throwAt p "a tuple type is only allowed as a function result; pass the components as separate parameters"
    | _ => throwAt p "a tuple type is only allowed as a function result; destructure with `val (a, b) = ...`"
  match t with
  | .slice _ =>
    match u with
    | .paramRef _ => pure ()
    | .paramOwn _ => throwAt p "a slice parameter is a borrow: write `&Slice<T>` or `&mut Slice<T>`"
    | _ => throwAt p sliceMsg
  | .tuple ts =>
    match u with
    | .result host => if host && ts.any tyHasVec then throwAt p vecMsg
    | .paramOwn _ | .paramRef _ | .lawParam =>
      throwAt p "a tuple type is only allowed as a function result; pass the components as separate parameters"
    | _ => throwAt p "a tuple type is only allowed as a function result; destructure with `val (a, b) = ...`"
  | .vec .. =>
    match u with
    | .paramOwn false | .result false | .localVal | .localVar => pure ()
    | _ => throwAt p vecMsg
  | .array e _ =>
    if tyHasVec e then
      unless u == .localVar && e.isVec do throwAt p vecMsg
  | .buf e =>
    match u with
    -- a `Bytes` constant is an immortal `.rodata` block (`roConstTy`); a `Buf` of other
    -- elements has no literal
    | .constTy =>
      unless e == .u8 do throwAt p s!"not implemented yet: constants of {t} (only `Bytes`, `String` and fixed arrays of those are heap constants)"
    | _ => pure ()
  | _ => pure ()

/-- `Buf<T>.zeros(n)` of an element type holding a value class with `requires`. -/
def zerosMsg (bt : Ty) : String :=
  s!"`{bt}.zeros(n)`: an element holds a value class with a `requires` invariant, which a zero value does not go through; use `{bt}.withCapacity(n)` and `push`, or `resize(n, fill)`"

/-- `Buf<T>.zeros(n)` of an element type whose zero bytes hold a tag that is no variant of `en`. -/
def zerosEnumMsg (bt en : Ty) : String :=
  s!"`{bt}.zeros(n)`: enum `{en}` has no variant with discriminant 0, so a zero element is not a value of it; use `{bt}.withCapacity(n)` and `push`, or `resize(n, fill)`"

def expectTy (p : Pos) (exp : Option Ty) (t : Ty) : ElabM Unit :=
  match exp with
  | some e => if e == t then pure () else
    throwAt p (Diag.withHelp? s!"type mismatch: expected {e}, found {t}" (mismatchHelp? e t))
  | none => pure ()

/-- SPEC-v3 §5.7: in consensus code (`@consensus`, `--consensus`) every float type and
operation is an error naming its site. -/
def checkNoConsensus (p : Pos) (what : String) : ElabM Unit := do
  if (← get).consensus then
    throwAt p s!"{what}: floats are not allowed in consensus code (`@consensus`, SPEC-v3 §5.7)"

/-- The float format of `F32` / `F64`. -/
def floatFmt (w : Width) : Clever.SoftFloat.Fmt :=
  if w == .w32 then Clever.SoftFloat.f32 else Clever.SoftFloat.f64

/-- Build a binary node, eliding its check when the operand ranges prove it cannot fail. -/
def mkBinary (p : Pos) (op : BinOp) (l r : Expr) : ElabM Expr := do
  let ty := if op.isComparison then Ty.bool else l.ty
  if let some w := l.ty.width? then
    if op.canTrap then
      if canElide w op (← rangeE l) (← rangeE r) then
        return .binary ty p op.elide l r
  if let .sint w := l.ty then
    -- signed operands select the signed op (SPEC-v2 §2.1); the only check proved here is
    -- a shift amount, which is unsigned
    let op := op.toSigned
    if (op == .shlChecked || op == .ashrChecked) && (← rangeE r).hi < w.bits then
      return .binary ty p op.elide l r
    return .binary ty p op l r
  pure (.binary ty p op l r)

/-- Does the expression's type come only from context (unsuffixed literal arithmetic)? -/
partial def needsContext : Syntax.Expr → Bool
  | .intLit _ _ none => true
  | .floatLit _ _ _ none => true
  | .unary _ .neg a | .unary _ .bnot a => needsContext a
  | .binary _ op l r =>
    match op with
    | .shl | .shr => needsContext l
    | .eq | .ne | .lt | .le | .gt | .ge | .and | .or => false
    -- (the right operand first: a chain `a + b + c ..` nests on the left)
    | _ => needsContext r && needsContext l
  | .ifE _ _ t (some e) => needsContext t && needsContext e
  | .block _ ss => match ss.getLast? with
    | some (.expr _ e) => needsContext e
    | _ => false
  | .whenE _ arms (some e) => arms.all (fun a => needsContext a.body) && needsContext e
  -- SPEC-v3 §1.2, §3.3: `null`, `None`, `Ok(..)`, `Err(..)`, `Buf()` take their type from context
  | .null _ | .ident _ "None" | .call _ "Ok" _ | .call _ "Err" _ | .call _ "Buf" [] => true
  | .whenS _ _ arms el => arms.all (fun a => needsContext a.body) && (el.map needsContext).getD true
  | .arena _ b => needsContext b
  | _ => false

/-- The bits of the literal `m * 10^e`, rounded to nearest even (SPEC-v3 §5.7):
`SoftFloat.ofDecimal`, without computing `10^e` when the magnitude alone decides. Every F64 is
below `10^309`, and half its least positive value above `10^-324`. -/
def floatLitBits (w : Width) (neg : Bool) (m : Nat) (e : Int) : Nat :=
  let of := Clever.SoftFloat.ofDecimal (floatFmt w) neg
  if m == 0 then of 0 0 else
  -- `2^k ≤ m < 2^(k + 1)`, and `0.30102 < log10 2 < 0.30103`
  let k := Nat.log2 m
  let lo : Int := e + (k * 30102 / 100000 : Nat)
  let hi : Int := e + ((k + 1) * 30103 / 100000 + 1 : Nat)
  if lo ≥ 309 then of 1 309
  else if hi ≤ -324 then of 1 (-324 - 1)
  else of m e

/-- The integer literal `v` (negated when `neg`) where a float type is expected (SPEC-v3 §5.7):
rounded like a float literal, but one too large for the type is an error, not an infinity. -/
def intLitAsFloat (p : Pos) (w : Width) (fast neg : Bool) (v : Nat) : ElabM Expr := do
  let bits := floatLitBits w neg v 0
  if bits == floatLitBits w neg 1 400 then
    throwAt p s!"integer literal {if neg then "-" else ""}{v} does not fit in {Ty.float w fast}: it is larger than every finite value of the type"
  let l : Expr := .lit (.float w false) bits
  return if fast then .prim (.float w fast) (.float (.relabel (Prim.wOf w))) [l] else l

def suffixWidth : Syntax.IntSuffix → Width
  | .u8 | .i8 => .w8 | .u16 | .i16 => .w16 | .u32 | .i32 => .w32 | .u64 | .i64 => .w64
  | .u128 | .i128 => .w128

/-- The type a literal suffix names. -/
def suffixTy (s : Syntax.IntSuffix) : Ty :=
  if s.signed then .sint (suffixWidth s) else .uint (suffixWidth s)

def widthHalf? : Width → Option Width
  | .w16 => some .w8 | .w32 => some .w16 | .w64 => some .w32 | .w128 => some .w64
  | .w8 => none

/-- The three conversion families (SPEC-v2 §2.1). -/
inductive Conv where
  /-- `x.toT()`: lossless, a compile error unless every value of `x`'s type fits `T`. -/
  | to
  /-- `x.truncT()`: the low bits of the two's-complement representation. -/
  | trunc
  /-- `x.checkedT()`: the same number; traps `overflow` iff it does not fit. -/
  | checked
  deriving BEq

/-- `toU64` ↦ `(to, U64)`, `truncI32` ↦ `(trunc, I32)`, `checkedU8` ↦ `(checked, U8)`. -/
def convTarget? (m : String) : Option (Conv × Ty) :=
  Width.all.findSome? fun w =>
    [(Conv.to, "to"), (.trunc, "trunc"), (.checked, "checked")].findSome? fun (c, pre) =>
      if m == s!"{pre}U{w.bits}" then some (c, Ty.uint w)
      else if m == s!"{pre}I{w.bits}" then some (c, Ty.sint w)
      else none

/-- Does every value of integer type `s` fit integer type `t`? -/
def intFits (s t : Bool × Width) : Bool :=
  match s, t with
  | (false, ws), (false, wt) => ws.le wt
  | (false, ws), (true, wt) => ws.lt wt
  | (true, ws), (true, wt) => ws.le wt
  | (true, _), (false, _) => false

def arithOp : Syntax.BinOp → BinOp
  | .add => .addChecked | .sub => .subChecked | .mul => .mulChecked
  | .addWrap => .addWrap | .subWrap => .subWrap | .mulWrap => .mulWrap
  | .div => .udivChecked | .rem => .uremChecked
  | .band => .band | .bor => .bor | .bxor => .bxor
  | .shl => .shlChecked | .shr => .lshrChecked
  | .eq => .eq | .ne => .ne | .lt => .ult | .le => .ule | .gt => .ugt | .ge => .uge
  | .and => .and | .or => .or

def isStrictlyIncreasing : List Nat → Bool
  | [] | [_] => true
  | a :: b :: rest => a < b && isStrictlyIncreasing (b :: rest)

/-- Map call arguments (positional prefix, then named, plus an optional trailing lambda) to
parameter indices, in source order. When `lastIsFn` is true, a trailing lambda (`a.trailing`)
binds directly to the last parameter, even after omitted or named arguments (SPEC-v3 §3.5). -/
def matchArgs (p : Pos) (what : String) (names : List String) (args : List Syntax.Arg)
    (optional : List Bool := []) (lastIsFn : Bool := false) : ElabM (List Nat) := do
  let mut out : List Nat := []
  let mut seenNamed := false
  let mut i := 0
  for a in args do
    if a.trailing && lastIsFn && !names.isEmpty then
      let last := names.length - 1
      if out.contains last then
        throwAt a.pos s!"argument `{names.getD last ""}` of {what} is given twice"
      out := out ++ [last]
    else
      match a.name with
      | none =>
        if seenNamed then throwAt a.pos "positional arguments must come before named arguments"
        if i ≥ names.length then
          throwAt a.pos (Diag.withHelp s!"too many arguments for {what}: expected {names.length}"
            s!"the parameters are ({", ".intercalate names})")
        out := out ++ [i]
      | some n =>
        seenNamed := true
        match names.findIdx? (· == n) with
        | some k =>
          if out.contains k then throwAt a.pos s!"argument `{n}` of {what} is given twice"
          out := out ++ [k]
        | none => throwAt a.pos (Diag.withHelp? s!"{what} has no parameter or field named `{n}`"
            ((Diag.didYouMean? n names).orElse fun _ => some s!"the parameters are ({", ".intercalate names})"))
    i := i + 1
  -- a parameter with a default may be left out (SPEC-v3 §1.2)
  let missing := (List.range names.length).filter fun k => !out.contains k && !optional.getD k false
  if !missing.isEmpty then
    let missing := missing
      |>.map (fun k => s!"`{names.getD k ""}`")
    throwAt p (Diag.withHelp s!"missing argument(s) for {what}: {", ".intercalate missing}"
      s!"the parameters are ({", ".intercalate names})")
  pure out

/-- The identifiers of an expression's text (for the later-parameter check of defaults). -/
def identsOfText (t : String) : List String :=
  (t.splitToList fun c => !(c.isAlphanum || c == '_')).filter (· ≠ "")

/-- The head of a type, which keys its extension functions `Head$m` (SPEC-v3 §1.2): the
name of a record, value class or enum (`Option`, `Result`), `U64`, `I32`, `Bool`, `Array`,
`Bytes`, `Buf`. -/
def tyHead? : Ty → Option String
  | .record n => some n
  | .adt n _ => some n
  | .uint w => some s!"U{w.bits}"
  | .sint w => some s!"I{w.bits}"
  | t@(.float ..) => some (toString t)
  | .bool => some "Bool"
  | .array .. => some "Array"
  | .buf (.uint .w8) => some "Bytes"
  | .buf _ => some "Buf"
  | .str => some "String"
  | _ => none

/-- Is `m` a built-in method of values whose type has head `h` (an extension of that name
would never be called, SPEC-v3 §1.2)? -/
def builtinMethod (h m : String) : Bool :=
  let ints := ["U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128"]
  let places := ["len", "sub", "records", "copyFrom", "fill", "toBuf", "share", "push",
    "append", "clear", "resize", "resizeUninit", "truncate", "get"]
  (ints.contains h && ((convTarget? m).isSome || Prim.names.contains m || m == "toF32" || m == "toF64")) ||
  ((h == "F32" || h == "F64") && ((convTarget? m).isSome ||
    ["toF32", "toF64", "toBits", "sqrt", "abs", "fma", "fast"].contains m)) ||
  (h == "FastF32" && ["sqrt", "rsqrt", "abs", "fma", "exact"].contains m) ||
  ((h == "Array" || h == "Bytes" || h == "Buf") &&
    (places.contains m || (sliceLoadStore? m).isSome || m.startsWith "push")) ||
  ((h == "Bytes" || h == "Buf") && (m == "swap" || m == "makeUnique")) ||
  ((h == "Option" || h == "Result") &&
    ["isSome", "isNull", "isOk", "isErr", "ok", "unwrapOr"].contains m) ||
  (h == "String" && ["len", "utf8", "share", "compareTo", "codepoints"].contains m)

/-- Name of the root variable of a syntactic place (for messages). -/
partial def syntaxRoot : Syntax.Expr → String
  | .ident _ n => n
  | .index _ b _ | .field _ b _ => syntaxRoot b
  | .methodCall _ b "sub" _ | .methodCall _ b "sub$" _ => syntaxRoot b
  | .methodCall _ b m _ => if m.startsWith "records<" then syntaxRoot b else "?"
  | _ => "?"

def describeKind : Option LocalKind → String
  | some .val => "a `val` (declare it with `var` to make it mutable)"
  | some .var => "a `var`"
  | some .forVar => "a `for` loop variable"
  | some (.param .own) => "a by-value parameter (declare it `&mut` to modify the caller's value)"
  | some (.param .ref) => "a `&` (read-only) parameter"
  | some (.param .refMut) => "a `&mut` parameter"
  | none => "a constant"

/-- An assignment target that can be read and written again without evaluating anything
twice: its indices are variables or literals. -/
def simpleLValue : Syntax.LValue → Bool
  | .var .. => true
  | .index _ b i => simpleLValue b && (i matches .ident .. || i matches .intLit ..)
  | .field _ b _ => simpleLValue b

/-- An assignment target read as an expression (`a[i]`, `r.f`). -/
def lvalueExpr : Syntax.LValue → Syntax.Expr
  | .var p n => .ident p n
  | .index p b i => .index p (lvalueExpr b) i
  | .field p b n => .field p (lvalueExpr b) n

/-! ## Templates (SPEC-v3 §3.5) -/

/-- Is `d` a template: a function with a function-typed parameter? -/
def isTemplate (d : Syntax.FunDecl) : Bool := d.params.any fun q => q.ty matches .fn ..

/-- `(U64, &T) -> Unit` / `(&mut Ui).(U32) -> Unit` for messages. -/
def fnTyStr (ps : List (BorrowMode × Ty)) (r : Ty) (once : Bool) (hasRecv : Bool := false) : String :=
  let fmt (m : BorrowMode) (t : Ty) := m.toString ++ toString t
  let pre := if once then "once " else ""
  match hasRecv, ps with
  | true, (rm, rt) :: rest =>
    s!"{pre}({fmt rm rt}).({", ".intercalate (rest.map fun (m, t) => fmt m t)}) -> {r}"
  | _, _ =>
    s!"{pre}({", ".intercalate (ps.map fun (m, t) => fmt m t)}) -> {r}"

/-- The stored function type of a signature (SPEC-v3 §3.5 P6): the enum `Fn<sig>`, made on
first use with no variants; each lambda or function stored at it adds one. -/
def fnTypeOf (ps : List (BorrowMode × Ty)) (r : Ty) : ElabM Ty := do
  if let some (n, _) := (← get).fnTypes.find? fun (_, ps', r') => ps' == ps && r' == r then
    return .adt n []
  -- named like an instance of a generic type (`Pair<U32, U64>`), so messages show the
  -- signature; every backend already mangles such names
  let n := s!"Fn<{fnTyStr ps r false}>"
  modify fun s => { s with fnTypes := s.fnTypes ++ [(n, ps, r)],
                           datas := s.datas ++ [{ name := n, fields := [], isEnum := true }] }
  pure (.adt n [])

/-- The signature of a stored function type `Fn<sig>` (SPEC-v3 §3.5 P6). -/
def fnSig? (t : Ty) : ElabM (Option (String × List (BorrowMode × Ty) × Ty)) := do
  match t with
  | .adt n [] => pure ((← get).fnTypes.find? (·.1 == n))
  | _ => pure none

/-- The name of the `apply` function of `Fn<sig>`. -/
def fnApplyName (n : String) : String := s!"{n}$apply"

/-- Add a variant to `Fn<sig>` whose `apply` arm calls `target` with the captures `caps` (held
in the variant) and then the arguments; returns the variant number. -/
def fnAddArm (n target : String) (caps : List Ty) : ElabM Nat := do
  let k := ((← get).fnArms.filter (·.1 == n)).length
  let v : VariantDef := { name := s!"F{k}", discr := k,
                          fields := caps.zipIdx.map fun (t, i) => { name := s!"c{i}", ty := t } }
  modify fun s => { s with
    fnArms := s.fnArms ++ [(n, target, caps)]
    datas := s.datas.map fun d => if d.name == n then { d with variants := d.variants ++ [v] } else d }
  pure k

mutual
/-- How often the `once` parameter `g` is used (called, or passed on) on the worst path of an
expression; a use inside a loop or a lambda is an error (SPEC-v3 §3.5). -/
partial def onceE (g : String) : Syntax.Expr → Except (Pos × String) Nat
  | .ident _ n => pure (if n == g then 1 else 0)
  | .call _ f as => do pure ((if f == g then 1 else 0) + (← onceArgs g as))
  | .tyCall _ _ _ as => onceArgs g as
  | .methodCall _ r _ as => do pure ((← onceE g r) + (← onceArgs g as))
  | .field _ r _ | .tupleField _ r _ | .unary _ _ r | .tryE _ r | .unwrap _ r | .isE _ r _ _ =>
    onceE g r
  | .index _ a i | .binary _ _ a i | .elvis _ a i => do pure ((← onceE g a) + (← onceE g i))
  | .ifE _ c t e => do
    pure ((← onceE g c) + max (← onceE g t) (← (e.map (onceE g)).getD (pure 0)))
  | .whenE _ arms e => do
    let mut conds := 0
    let mut best ← (e.map (onceE g)).getD (pure 0)
    for a in arms do
      conds := conds + (← onceE g a.cond)
      best := max best (← onceE g a.body)
    pure (conds + best)
  | .whenS _ subj arms e => do
    let mut best ← (e.map (onceE g)).getD (pure 0)
    for a in arms do best := max best (← onceE g a.body)
    pure ((← onceE g subj) + best)
  | .block _ ss => onceS g ss
  | .arrayLit _ es | .tuple _ es => es.foldlM (fun n e => do pure (n + (← onceE g e))) 0
  | .arrayRepeat _ e _ => onceE g e
  | .safeMember _ r _ as => do pure ((← onceE g r) + (← onceArgs g ((as.getD []))))
  | .vecCons _ _ _ _ as | .bufCons _ _ _ as => onceArgs g as
  | .lambda p _ ss => do
    if (← onceS g ss) > 0 then throw (p, s!"the `once` function parameter `{g}` is used inside a lambda, which may run more than once")
    pure 0
  | .arena _ b => onceE g b
  | .parReduce p _ _ _ _ b => do
    if (← onceE g b) > 0 then throw (p, s!"the `once` function parameter `{g}` is used inside a loop")
    pure 0
  | _ => pure 0

partial def onceArgs (g : String) (as : List Syntax.Arg) : Except (Pos × String) Nat :=
  as.foldlM (fun n a => do pure (n + (← onceE g a.value))) 0

partial def onceS (g : String) (ss : List Syntax.Stmt) : Except (Pos × String) Nat :=
  ss.foldlM (fun n s => do pure (n + (← onceStmt g s))) 0

partial def onceStmt (g : String) : Syntax.Stmt → Except (Pos × String) Nat
  | .valDecl _ _ _ e | .varDecl _ _ _ e | .expr _ e | .valTuple _ _ e => onceE g e
  | .assign _ _ _ v => onceE g v
  | .ret _ v => (v.map (onceE g)).getD (pure 0)
  | .forRange p _ _ lo hi b | .lanesFor p _ _ _ lo hi b => do
    if (← onceS g b) > 0 then throw (p, s!"the `once` function parameter `{g}` is used inside a loop")
    pure ((← onceE g lo) + (← onceE g hi))
  | .whileLoop p c m b => do
    if (← onceS g b) + (← onceE g c) + (← (m.map (onceE g)).getD (pure 0)) > 0 then
      throw (p, s!"the `once` function parameter `{g}` is used inside a loop")
    pure 0
  | .forChunks p _ _ _ b => do
    if (← onceS g b) > 0 then throw (p, s!"the `once` function parameter `{g}` is used inside a loop")
    pure 0
  | _ => pure 0
end

/-! ## Elaboration -/

mutual
/-- The first construct `lanes for` forbids in its body (SPEC-v2 §6.3): `return`, `par for`,
a nested `lanes for`, or a `break` that would leave the `lanes for` itself (`inLoop`: inside
a loop of the body, where `break` leaves that loop). -/
partial def lanesForbidden (inLoop : Bool) (ss : List Syntax.Stmt) : Option (Pos × String) :=
  ss.firstM fun s =>
  match s with
  | .ret q _ => some (q, "`return`")
  | .brk q => if inLoop then none else some (q, "`break`")
  | .forChunks q .cpu .. => some (q, "`par for`")
  | .forChunks q .gpu .. => some (q, "`par(gpu) for`")
  | .lanesFor q .. => some (q, "a nested `lanes for`")
  | .forRange _ _ _ _ _ b | .forChunks _ _ _ _ b | .forIn _ _ _ b => lanesForbidden true b
  | .whileLoop _ c m b => lanesForbiddenE inLoop c <|> m.bind (lanesForbiddenE inLoop) <|>
    lanesForbidden true b
  | .expr _ e | .valDecl _ _ _ e | .varDecl _ _ _ e | .valTuple _ _ e | .assign _ _ _ e =>
    lanesForbiddenE inLoop e

partial def lanesForbiddenE (inLoop : Bool) : Syntax.Expr → Option (Pos × String)
  | .block _ ss => lanesForbidden inLoop ss
  | .ifE _ c t e => lanesForbiddenE inLoop c <|> lanesForbiddenE inLoop t <|>
    e.bind (lanesForbiddenE inLoop)
  | .whenE _ arms e =>
    arms.firstM (fun a => lanesForbiddenE inLoop a.cond <|> lanesForbiddenE inLoop a.body) <|>
      e.bind (lanesForbiddenE inLoop)
  | _ => none
end

/-- Does error `e` from `elabMethod` mean `f` is not a method on `this`'s type (as opposed
to a real error inside an existing method of `this`, like wrong argument types, borrow errors,
or `Diag.poison`)? -/
private def isNotThisMethodErr (p : Pos) (f : String) (e : String) : Bool :=
  let pre := p.errorAt ""
  if !e.startsWith pre then false
  else
    let msg := (e.drop pre.length).toString
    msg.startsWith s!"unknown method `{f}`" ||
    msg.endsWith s!" has no member `{f}`" ||
    (msg.splitOn s!" has no method `{f}`: its bounds are ").length > 1 ||
    (msg.splitOn s!".{f}` has no receiver: call it as ").length > 1

-- the elaborator is one large mutual block: its compilation needs more than the default
-- heartbeats once every stream has added its arms
/-- The record of a wide map type (SPEC-v3 §2.13) or of an ordered map or set type (§2.2),
`none` for any other type. -/
def wideMapRec? (t : Ty) : Option String :=
  match t with
  | .adt "std$Map" [k, v] =>
    if MapGen.ordKey (MapGen.tyText k) then some (MapGen.ordRec (MapGen.tyText k) (some (MapGen.tyText v)))
    else if MapGen.wide (MapGen.tyText v) then some (MapGen.wideRec (toString k) (MapGen.tyText v)) else none
  | .adt "std$Set" [k] =>
    if MapGen.ordKey (MapGen.tyText k) then some (MapGen.ordRec (MapGen.tyText k) none) else none
  | _ => none

/-- What a map or set of type `t` is in memory: its bytes, or for a wide map (SPEC-v3 §2.13)
or an ordered one its record. -/
def mapViewTy (t : Ty) : Ty :=
  match wideMapRec? t with
  | some rn => .record rn
  | none => .buf .u8

/-- The methods a map or set that is a field or an element has: `share` is the one of every
heap field, and `clear` needs a variable. -/
def mapPlaceMethods : List String :=
  ["len", "get", "contains", "first", "last", "set", "update", "remove", "add"]

set_option maxHeartbeats 800000 in
mutual

/-- Resolve a type with its secrecy labels: `Secret<T>` is erased to `T` and recorded in
the `Labels` (v1 §9.5). Rules that hold everywhere are checked here; where a slice, tuple
or vector may be written is `checkTyUse`. -/
partial def resolveTyL : Syntax.TypeExpr → ElabM (Ty × Labels)
  | .named p n => do
    if let some t := (← get).tsubst.lookup n then return (t, .pub)
    if (← get).tvars.contains n then return (.tvar n, .pub)
    match Ty.builtin? n with
    | some t =>
      if t.isFloat then checkNoConsensus p s!"the type {t}"
      pure (t, .pub)
    | none =>
      -- `Bytes` in value position is `Buf<U8>` (SPEC-v3 §2.2); `&Bytes` parameters keep
      -- their v1 meaning (`resolveTyAt`)
      if n == "Bytes" then return (.buf .u8, .pub)
      -- `String` (SPEC-v3 §2.2), unless the program declares its own
      if n == "String" && (← findDecl? n).isNone then return (.str, .pub)
      if n == "RawPtr" && (← findDecl? n).isNone then return (.rawPtr, .pub)
      match ← findDecl? n with
      | some (.data d) =>
        unless d.tparams.isEmpty do
          throwAt p s!"`{n}` takes {d.tparams.length} type argument(s): `{n}<{", ".intercalate (d.tparams.map (·.2))}>`"
        pure (.record n, .pub)
      | some (.enum d) =>
        unless d.tparams.isEmpty do
          throwAt p s!"`{n}` takes {d.tparams.length} type argument(s): `{n}<{", ".intercalate (d.tparams.map (·.2))}>`"
        let _ ← getEnum p n
        pure (.adt n [], .pub)
      | some _ => throwAt p s!"`{n}` is not a type"
      | none =>
        if n == "Array" then throwAt p "`Array` needs an element type and a length: `Array<T, N>`"
        else if n == "Slice" || n == "Secret" then throwAt p s!"`{n}` needs a type argument: `{n}<T>`"
        else if n == "Vec" then throwAt p "`Vec` needs a lane type and a lane count: `Vec<T, N>`"
        else if n == "Buf" then throwAt p "`Buf` needs an element type: `Buf<T>`"
        else throwAt p (Diag.withHelp? s!"unknown type `{n}`" (← typeHelp n))
  | .array _ el len => do
    let (t, l) ← resolveTyL el
    if t.isSlice then throwAt el.pos sliceMsg
    if t.isTupleLike then throwAt el.pos "an array element cannot be a tuple"
    let n ← resolveLen len
    pure (.array t n, if l == .pub then .pub else .elems l)
  | .app p "Slice" [a] => do
    let (t, l) ← resolveTyL a
    if let .record rn := t then
      -- a record slice (v2 §4.4)
      if let some why ← plainWhy p t then
        throwAt p s!"`Slice<{rn}>` needs a plain record (SPEC-v2 §4.3): {why}"
      return (.slice t, .pub)
    unless sliceElem t do
      throwAt p s!"`Slice<T>` needs T in U8, U16, U32 or U64, found {t} (or a plain record; also I8..I64, F32, F64)"
    pure (.slice t, if l == .pub then .pub else .elems l)
  | .app p "Vec" [a, n] => do
    let (t, _) ← resolveTyL a
    let k ← match n with
      | .intArg _ v => pure v
      | .named q c => resolveLen (.name q c)
      | _ => throwAt n.pos "the lane count of `Vec<T, N>` must be an integer"
    match t with
    | .uint w =>
      let total := k * w.bits
      -- `Vec<U8, 48>` is the one other shape: three interleaved streams of 16 bytes, the
      -- operand of `deinterleave3` (SPEC-v1 §7.1)
      unless w != .w128 && k > 0 && (total == 128 || total == 256 || total == 512 ||
          (w == .w8 && k == 48)) do
        throwAt p s!"`Vec<{t}, {k}>`: the lane type must be U8..U64 and the vector 128, 256 or 512 bits wide"
      pure (.vec w k, .pub)
    | _ => throwAt p s!"`Vec<T, N>` needs T in U8, U16, U32 or U64, found {t}"
  | .app p "Buf" [a] => do
    -- SPEC-v3 §2.2; this stage (B1) takes scalar elements
    let (t, l) ← resolveTyL a
    if l != .pub then
      throwAt p "not implemented yet: `Secret` elements in `Buf<T>` (a Buf's elements are public)"
    -- SPEC-v3 §4.4: one host resource is one model value, never an element
    if let some c ← capInTy? t then
      throwAt p s!"capability `{c}` cannot be an element of a `Buf` (SPEC-v3 §4.4)"
    -- a type parameter: generic code over buffers (Mono rejects an instance whose element
    -- is not a scalar, `Mono.badBufElem?`)
    if t.isSlice || t.isTupleLike || t == .unit then
      throwAt p s!"`Buf<{t}>`: a Buf holds values (not a slice, a bare tuple or Unit)"
    pure (.buf t, .pub)
  | .app p "Secret" [a] => do
    let (t, l) ← resolveTyL a
    if l != .pub then throwAt p "`Secret<Secret<T>>`: a type is labelled once"
    unless t.isBool || t.isInt || t.isVec do
      throwAt p s!"`Secret<..>` labels a scalar or a Vec, not {t}; label the elements instead"
    pure (t, .leaf true)
  | .app p "Array" [_] =>
    throwAt p "`Array<T>` without a length is a shader buffer type; host arrays need a length: `Array<T, N>`"
  | .app p "Option" [a] => resolveTyL (.optional p a)
  | .app p "Result" [a, b] => do
    let (t, l) ← resolveTyL a
    let (e, le) ← resolveTyL b
    if l != .pub || le != .pub then throwAt p "the fields of a Result are public (no `Secret`)"
    checkPayload a.pos t
    checkPayload b.pos e
    pure (.adt "Result" [t, e], .pub)
  | .optional p a => do
    if let .optional .. := a then
      throwAt p "`T??` is not allowed; write `Option<Option<T>>` if you mean it"
    let (t, l) ← resolveTyL a
    if l != .pub then throwAt p "the payload of an optional value is public (no `Secret`)"
    checkPayload a.pos t
    pure (.adt "Option" [t], .pub)
  | .app p "Fn" [.fn q ps r once hasRecv] => do
    if (← findDecl? "Fn").isSome then throwAt p "`Fn` is declared by this program; `Fn<(..) -> R>` is the built-in stored function type"
    resolveStoredFn q ps r once hasRecv
  | .app p n [arg] => do
    if (n == "Task" || n == "ActorRef" || n == "Channel") && (← findDecl? n).isNone then
      resolveConcTy p n arg
    else if n == "Atomic" && (← findDecl? n).isNone then
      pure (.record (← atomicData p (← resolveTy arg)), .pub)
    else if n == "Locked" && (← findDecl? n).isNone then
      let .named _ a := arg | throwAt p "`Locked<A>` takes a locked class"
      pure (.record (← lockedData p a), .pub)
    else resolveTyApp p n [arg]
  | .app p n args => resolveTyApp p n args
  | .intArg p _ => throwAt p "expected a type, found an integer"
  | .fn p ps r once hasRecv => resolveStoredFn p ps r once hasRecv
  | .tuple p ts => resolveTyTuple p ts

/-- `Atomic<T>` (SPEC-v3 §10.12): the record `Atomic$T` of one field, `cell`, a `Buf<T>` of
one element that is never shared (the record's field is not readable). -/
partial def atomicData (p : Pos) (t : Ty) : ElabM String := do
  let tag ← match t with
    | .uint .w64 => pure "U64" | .sint .w64 => pure "I64"
    | .uint .w32 => pure "U32" | .sint .w32 => pure "I32"
    | t => throwAt p s!"`Atomic<{t}>`: an atomic holds a U64, I64, U32 or I32 (SPEC-v3 §10.12)"
  let n := s!"Atomic${tag}"
  unless (← get).datas.any (·.name == n) do
    modify fun s => { s with datas := s.datas ++ [{ name := n, fields := [{ name := "cell", ty := .buf t }] }] }
  pure n

/-- The element type of the atomic record `rn`, if it is one. -/
partial def atomicElem? (rn : String) : Option Ty :=
  match rn with
  | "Atomic$U64" => some (.uint .w64) | "Atomic$I64" => some (.sint .w64)
  | "Atomic$U32" => some (.uint .w32) | "Atomic$I32" => some (.sint .w32)
  | _ => none

/-- Can a value of type `t` be part of a locked object's state (SPEC-v3 §10.12)? Scalars,
flat heap values (`Bytes`, `Buf`s of scalars) and records of those. -/
partial def lockedStateOk (t : Ty) : ElabM Bool := do
  if t.isScalar then return true
  match t with
  | .buf e => pure e.isScalar
  | .array e _ => lockedStateOk e
  | .record n =>
    if n.startsWith "Atomic$" || n.startsWith "Locked$" || n.startsWith "ActorRef$" ||
       n.startsWith "Task$" || n.startsWith "Channel$" then return false
    let some d := RecordEnv.find? (← get).datas n | return false
    if d.isEnum then return false
    d.fields.allM (lockedStateOk ·.ty)
  | _ => pure false

/-- `Locked<A>` (SPEC-v3 §10.12): the record `Locked$A`, a lock word and then `A`'s state. -/
partial def lockedData (p : Pos) (a : String) : ElabM String := do
  let some (.data dd) ← findDecl? a | throwAt p s!"`Locked<{a}>`: `{a}` is not a locked class"
  unless dd.isLocked do throwAt p s!"`Locked<{a}>`: `{a}` is not a locked class (write `locked class {a}(..)`)"
  let d ← getData p a
  for f in d.fields do
    unless ← lockedStateOk f.ty do
      throwAt p s!"the state of `locked class {a}` holds scalars, `Bytes`, `Buf`s of scalars and records of those; `{a}.{f.name}` has type {f.ty} (SPEC-v3 §10.12)"
  let rn := s!"Locked${a}"
  unless (← get).datas.any (·.name == rn) do
    modify fun s => { s with datas := s.datas ++ [{ name := rn, fields := { name := "lock", ty := .u64 } :: d.fields }] }
  pure rn

/-- `Task<T>`, `ActorRef<A>`, `Channel<T>` written in a type (SPEC-v3 §10.1): the records
of one `id` that `spawn`, `start()` and `Channel<T>(..)` make. -/
partial def resolveConcTy (p : Pos) (n : String) (arg : Syntax.TypeExpr) : ElabM (Ty × Labels) := do
  if n == "ActorRef" then
    let .named _ a := arg | throwAt p "`ActorRef<A>` takes an actor class"
    let some (.data dd) ← findDecl? a | throwAt p s!"`ActorRef<{a}>`: `{a}` is not an actor class"
    unless dd.isActor do throwAt p s!"`ActorRef<{a}>`: `{a}` is not an actor class"
    let rn := s!"ActorRef${a}"
    handleData rn
    modify fun s => { s with actorRefs := if (s.actorRefs.lookup rn).isSome then s.actorRefs
                                         else s.actorRefs ++ [(rn, a)] }
    return (.record rn, .pub)
  let t ← resolveTy arg
  if n == "Task" then return (.record (← taskData p t), .pub)
  let some tag := taskTag t
    | throwAt p s!"not implemented yet: a channel of {t} (a channel carries {concCarried})"
  if t == .unit then throwAt p "a channel of Unit carries nothing; use a scalar"
  let rn := s!"Channel${tag}"
  handleData rn
  modify fun s => { s with chanTys := if (s.chanTys.lookup rn).isSome then s.chanTys
                                     else s.chanTys ++ [(rn, t)] }
  pure (.record rn, .pub)

partial def resolveTyApp (p : Pos) (n : String) (args : List Syntax.TypeExpr) : ElabM (Ty × Labels) := do
    -- a generic `data` / `enum` at type arguments (SPEC-v3 §3.2): `Ty.adt n args` until Mono;
    -- a program's own generic `Map` / `Set` hides the builtin ones
    let tps? : Option (List (Pos × String)) ← match ← findDecl? n with
      | some (.data d) => pure (some d.tparams)
      | some (.enum d) => pure (some d.tparams)
      | _ => pure none
    if n == "Map" || n == "Set" then
      if (← findDecl? n).isSome && !(tps?.any (!·.isEmpty)) then
        throwAt p s!"`{n}` is declared by the program; it has no type arguments"
      if tps?.isNone then
        for a in args do
          if (← resolveTyL a).2 != .pub then
            throwAt a.pos s!"not implemented yet: `Secret` in the type arguments of `{n}` (a {n}'s keys and values are public)"
        match n, args with
        | "Map", [k, v] => return (← mapTy p (← resolveTy k) (some (← resolveTy v)), .pub)
        | "Set", [k] => return (← mapTy p (← resolveTy k) none, .pub)
        | _, _ => pure ()
    if let some tps := tps? then
      if tps.isEmpty then throwAt p s!"`{n}` does not take type arguments ({args.length} given)"
      if tps.length != args.length then
        throwAt p s!"`{n}` takes {tps.length} type argument(s), found {args.length}"
      let mut ts : List Ty := []
      for (a, (_, v)) in args.zip tps do
        let (t, l) ← resolveTyL a
        if l != .pub then throwAt a.pos s!"the type arguments of `{n}` are public (no `Secret`)"
        checkTyArg a.pos n v t
        ts := ts ++ [t]
      if let some (.enum _) ← findDecl? n then let _ ← getEnum p n
      else let _ ← getData p n
      return (.adt n ts, .pub)
    if n == "Option" || n == "Result" then
      throwAt p s!"`{n}` takes {if n == "Option" then "one type argument" else "two type arguments"}"
    else if n == "Slice" || n == "Secret" || n == "Buf" then throwAt p s!"`{n}` takes one type argument: `{n}<T>`"
    else if n == "Vec" then throwAt p "`Vec` takes a lane type and a lane count: `Vec<T, N>`"
    else throwAt p s!"`{n}` does not take type arguments ({args.length} given)"

partial def resolveTyTuple (p : Pos) (ts : List Syntax.TypeExpr) : ElabM (Ty × Labels) := do
    if ts.length > 8 then throwAt p s!"a tuple has at most 8 components, found {ts.length}"
    let mut tys : List Ty := []
    let mut ls : List Labels := []
    for te in ts do
      let (t, l) ← resolveTyL te
      tys := tys ++ [t]
      ls := ls ++ [l]
    if tys.all isScalarComponent then
      return (.tuple tys, if ls.all (· == .pub) then .pub else .tuple ls)
    -- a component that is an aggregate or a heap value: the tuple is the record `Tuple$n`
    for (te, t) in ts.zip tys do checkTupleRecComponent te.pos t
    unless ls.all (· == .pub) do
      throwAt p "not implemented yet: a tuple with a Secret component and an aggregate or heap component (a tuple of secrets holds scalars)"
    pure (← tupleRecTy tys, .pub)

partial def resolveTy (te : Syntax.TypeExpr) : ElabM Ty := do pure (← resolveTyL te).1

/-- A function type written as a value type (SPEC-v3 §3.5 P6): `Fn<(A1, ..) -> R>`, or
`(A1, ..) -> R` anywhere but a parameter (there it makes a template). It is the enum
`Fn<sig>` of its signature; closed-world, every lambda or function stored at it is a variant. -/
partial def resolveStoredFn (p : Pos) (ps : List (Syntax.BorrowKind × Syntax.TypeExpr))
    (r : Syntax.TypeExpr) (once : Bool) (hasRecv : Bool := false) : ElabM (Ty × Labels) := do
  if hasRecv then
    throwAt p "a stored function cannot have a receiver: `(&mut T).(..) -> R` is only the type of a template parameter"
  if once then
    throwAt p "a stored function cannot be `once`: it may be called any number of times (SPEC-v3 §3.5); `once (..) -> R` is the type of a template parameter"
  let ps' ← ps.mapM fun (m, te) => do
    let mode : BorrowMode := match m with | .own => .own | .ref => .ref | .refMut => .refMut
    let (t, l) ← resolveTyAt (if mode == .own then .paramOwn false else .paramRef false) te
    if l != .pub then throwAt te.pos "not implemented yet: `Secret` in a function type"
    pure (mode, t)
  let (rt, l) ← resolveTyAt (.result false) r
  if l != .pub then throwAt r.pos "not implemented yet: `Secret` in a function type"
  if (ps'.map (·.2) ++ [rt]).any (fun t => !(Ty.tvarsOf t).isEmpty) then
    throwAt p "not implemented yet: a stored function type that mentions a type parameter (SPEC-v3 §3.5 P6: each signature is one enum of the whole program)"
  pure (← fnTypeOf ps' rt, .pub)

/-- Resolve a type written at use `u` (`checkTyUse`). -/
partial def resolveTyAt (u : TyUse) (te : Syntax.TypeExpr) : ElabM (Ty × Labels) := do
  -- `&Bytes` / `&mut Bytes` keep their v1 meaning, a byte view (SPEC-v3 §2.2)
  if let (.paramRef _, .named _ "Bytes") := (u, te) then return (.slice .u8, .pub)
  let (t, l) ← resolveTyL te
  checkTyUse te.pos u t
  checkHeapRecUse te.pos u t
  pure (t, l)

/-- A record holding a heap value, directly or in a nested record (SPEC-v3 §2.3): it moves
like a heap value and dropping it drops each one. -/
partial def heapRecE (t : Ty) : ElabM Bool := do
  match t with
  | .record n =>
    -- a record being resolved (a cycle) is reported by its own check, not here
    if (← get).dataBusy.contains n then return false
    match ← findDecl? n with
    | some (.data _) =>
      let dd ← getData default n
      dd.fields.anyM fun f => heapTyE f.ty
    | _ =>
      -- the built-in records of SPEC-v3 §10.12 (`Atomic<T>`, `Locked<A>`)
      if n.startsWith "Atomic$" || n.startsWith "Locked$" then
        match RecordEnv.find? (← get).datas n with
        | some dd => dd.fields.anyM fun f => heapTyE f.ty
        | none => pure false
      else pure false
  | .adt _ (_ :: _) =>
    match RecordEnv.genericRecord? (← get).datas t with
    | some dd => dd.fields.anyM fun f => heapTyE f.ty
    | none => pure false
  -- a fixed array of heap values (`Array<Bytes, N>`, `Array<HeapRec, N>`) is held in place
  -- like a heap record: it moves, and dropping it drops each element (SPEC-v3 §2.3)
  | .array e n => if n == 0 then pure false else heapTyE e
  | _ => pure false

/-- An owned second reference to the value at the place `e`: a handle shared, a heap record
(SPEC-v3 §2.3) rebuilt from second references to its fields, any other value copied. The
place keeps its own references, dropped with it. -/
partial def shareOwned (p : Pos) (pl : Place) (inHeap : Bool := false) : ElabM Expr := do
  let t := pl.ty
  if !(Ty.tvarsOf t).isEmpty then return .sliceOp t p .bufShare [pl] [] false
  if t.isHeap then return .sliceOp t p .bufShare [pl] [] false
  -- a heap enum is shared as a whole: its bytes, and each handle or cell of its variant
  -- (SPEC-v3 §1.7 D4; Lower calls its generated share function)
  if ← heapEnumE t then return .sliceOp t p .bufShare [pl] [] false
  -- a part of an element of a fixed array of heap values is read through its place (the
  -- array is never moved by reading one element)
  let rec viaIndex : Place → Bool
    | .index _ _ b .. => (match b.ty with | .array .. => true | _ => false)
    | .field _ b .. | .variantField _ b .. => viaIndex b
    | _ => false
  unless ← heapRecE t do
    return if inHeap && viaIndex pl then .ofPlace pl.ty pl else placeExpr pl
  -- a fixed array of heap values is shared as a whole, like a heap enum: its bytes, then a
  -- second reference to each handle of each element (Lower's `shareSlots`)
  if t matches .array .. then return .sliceOp t p .bufShare [pl] [] false
  let (rn, dd) ← match t with
    | .record rn => pure (rn, ← getData p rn)
    | _ => match RecordEnv.genericRecord? (← get).datas t with
      | some dd => pure (dd.name, dd)
      | none => throwAt p s!"internal error: no record definition for {t}"
  let fs ← dd.fields.zipIdx.mapM fun (f, k) => shareOwned p (.field f.ty pl rn f.name k) true
  pure (.record t rn fs)

/-- Pure heap-type predicate usable during elaboration (before monomorphization): like
`RecordEnv.isHeapTy`, and also resolves instantiated generic records (`Ty.adt`) via
`RecordEnv.genericRecord?` without misclassifying scalar fields as heap values. -/
private partial def isHeapTyElab (datas : RecordEnv) (t : Ty) (seen : List String := []) : Bool :=
  if datas.isHeapTy t then true
  else match t with
    | .record n =>
      if seen.contains n then false
      else match datas.find? n with
        | some d => !d.isEnum && d.fields.any fun f => isHeapTyElab datas f.ty (n :: seen)
        | none => false
    | .array e n => n > 0 && isHeapTyElab datas e seen
    | .adt n _ =>
      if seen.contains n then false
      else match datas.genericRecord? t with
        | some d => d.fields.any fun f => isHeapTyElab datas f.ty (n :: seen)
        | none =>
          match datas.enumDef? t with
          | some d => d.variants.any fun v => v.fields.any fun f =>
              f.boxed || isHeapTyElab datas f.ty (n :: seen)
          | none => false
    | _ => false

/-- A heap value of any kind: a handle (`Buf`, `Bytes`, `String`, `Map`, `Set`), a heap
record or a heap enum. -/
partial def heapTyE (t : Ty) : ElabM Bool := do
  if t.isHeap then return true
  if ← heapRecE t then return true
  heapEnumE t

/-- A heap enum (SPEC-v3 §1.7 D4, §2.3): a recursive enum (a boxed field), or a sum type
with a field of a heap type in some variant. An enum being declared counts as one. -/
partial def heapEnumE (t : Ty) : ElabM Bool := do
  match t with
  | .adt "std$Map" _ | .adt "std$Set" _ => pure false
  | .adt n as =>
    if (← get).dataBusy.contains n then
      if let some (.enum _) ← findDecl? n then return true
    if n.startsWith "Tuple$" then return false
    if n != "Option" && n != "Result" then
      match ← findDecl? n with
      | some (.enum _) => let _ ← getEnum default n
      | _ => return false
    match RecordEnv.enumDef? (← get).datas (.adt n as) with
    | some d => d.variants.anyM fun v => v.fields.anyM fun f => do
        if f.boxed then return true
        heapTyE f.ty
    | none => pure false
  | _ => pure false

/-- Where a heap record may not be written yet (SPEC-v3 §2.12): constants, law parameters,
the host boundary, arrays, tuples. -/
partial def checkHeapRecUse (p : Pos) (u : TyUse) (t : Ty) : ElabM Unit := do
  -- a locked object or atomic (SPEC-v3 §10.12), directly or in a record or array: a shared
  -- state, not an element value
  let rec lockedIn : Ty → ElabM Bool
    | .record n => do
      if n.startsWith "Locked$" || n.startsWith "Atomic$" then return true
      match RecordEnv.find? (← get).datas n with
      | some d => if d.isEnum then pure false else d.fields.anyM fun f => lockedIn f.ty
      | none => pure false
    | .array e _ => lockedIn e
    | _ => pure false
  let rec inside : Ty → ElabM Bool
    | .array e _ => lockedIn e
    | .tuple ts => ts.anyM fun e => do pure ((← heapRecE e) || (← heapEnumE e))
    | _ => pure false
  if ← inside t then
    if t matches .array .. then
      throwAt p s!"not implemented yet: an array holding locked objects or atomics ({t})"
    throwAt p s!"not implemented yet: a record holding heap values inside an array or a tuple ({t})"
  if (← heapEnumE t) then
    match u with
    | .constTy => throwAt p s!"not implemented yet: constants of {t}, an enum holding heap values"
    | .paramOwn true | .paramRef true | .result true =>
      throwAt p s!"not implemented yet: {t}, an enum holding heap values (a recursive enum), at an export or extern boundary"
    | _ => pure ()
  -- a `Buf` of heap elements (SPEC-v3 §2.13): the host interface has no nested blocks yet
  if let .buf e := t then
    if (← heapTyE e) then
      match u with
      | .constTy => throwAt p s!"not implemented yet: constants of {t}, a Buf of heap elements"
      | .paramOwn true | .paramRef true | .result true =>
        throwAt p s!"not implemented yet: {t}, a Buf of heap elements, at an export or extern boundary"
      | _ => pure ()
  if (← heapRecE t) then
    let what := if t matches .array .. then "an array of heap values" else "a record holding heap values"
    match u with
    -- a fixed array of `Bytes` / `String` constants: each element an immortal `.rodata` block
    | .constTy => unless roConstTy t do throwAt p s!"not implemented yet: constants of {t}, {what}"
    | .paramOwn true | .paramRef true | .result true =>
      throwAt p s!"not implemented yet: {t}, {what}, at an export or extern boundary"
    | _ => pure ()

partial def resolveLen : Syntax.ArrayLen → ElabM Nat
  | .lit n => pure n
  | .name p n => do
    match ← findDecl? n with
    | some (.const _) =>
      let c ← getConst p n
      match c.value with
      | .uint _ v => pure v
      | _ => throwAt p s!"array length `{n}` must be an integer constant, but it has type {c.ty}"
    | _ => throwAt p s!"array length `{n}` is not a constant"

/-- The trait tables Mono reads (`Program.traits`, `impls`, `genericImpls`). -/
partial def monoTables : ElabM (List (String × List (String × Bool)) × List (String × Ty) ×
    List (String × Ty × List String × List (String × List String))) := do
  let s ← get
  let traits := s.traits.map fun t => (t.name, t.methods)
  let impls := (← (s.impls.filter (·.tparams.isEmpty)).mapM fun i => do
    pure (i.trait, ← resolveTy i.headTy)) ++ s.arrayImpls
  let genericImpls ← (s.impls.filter (!·.tparams.isEmpty)).mapM fun i => do
    pure (i.trait, ← withTvars i.tparams (resolveTy i.headTy), i.tparams, ← closeBounds i.bounds)
  pure (traits, impls, genericImpls)

/-- Compile-time evaluation (v2 §3.2) of constant `c`, whose initializer `init` (of type
`ty`) calls the `const fun`s `roots`: the functions it reaches are elaborated, the
initializer becomes the body of the function `c$ct`, and the reference interpreter runs the
Flow that `Lower` produces for them, unoptimized, with a budget of 10^8 instructions. -/
partial def evalAtCompileTime (c : String) (pos : Pos) (ty : Ty) (init : Expr)
    (roots : List String) : ElabM Value := do
  -- the functions reached from the initializer, elaborated; a call back into a function
  -- being elaborated (or a recursion) is a cycle
  -- (`seen` is a set: it was a list read only with `contains`)
  let mut seen : Std.HashSet String := {}
  let mut usesComptime := false
  let mut todo : List (String × List String) := roots.eraseDups.map (·, [c])
  while !todo.isEmpty do
    let (f, path) := todo.head!
    todo := todo.tail
    -- recursion is allowed (SPEC-v3 §7.3): each function is elaborated once
    if seen.contains f then continue
    seen := seen.insert f
    if (← get).funBusy.contains f then
      throwAt pos s!"cyclic constant: `{c}` calls `{f}`, which uses `{c}` ({" → ".intercalate ((f :: path).reverse ++ [c])})"
    let some (.func d) ← findDecl? f | throwAt pos s!"unknown function `{f}`"
    if let some why := Comptime.notCallable d then
      throwAt pos s!"compile-time evaluation of `{c}` reaches `{f}`: {why}"
    if d.isComptime then usesComptime := true
    modify fun s => { s with ctStack := f :: s.ctStack }
    elabFunc d
    modify fun s => { s with ctStack := s.ctStack.erase f }
    for (g, _) in ((← get).callGraph.lookup f).getD [] do
      todo := todo ++ [(g, f :: path)]
  let fn : Func := { pos, name := c ++ "$ct", params := [], ret := ty, body := some init }
  -- generic functions, trait methods and associated constants (SPEC-v3 §16.9.4) reach Mono
  -- first, as in the whole program; an instance that is an impl's own function is
  -- elaborated and added until none is missing
  let mut prog : Program := {}
  let mut rounds := 0
  repeat
    -- the impl functions the reached trait methods may resolve to: a plain impl's by its
    -- instance name, a generic impl's by its own name
    let st ← get
    let mut todo2 : List String := st.instances.filterMap fun (n, g, _) =>
      if seen.contains g && !seen.contains n then some n else none
    for i in st.impls do
      let some ti := st.traits.find? (·.name == i.trait) | continue
      for (m, _) in ti.methods do
        if seen.contains s!"{i.trait}.{m}" then
          todo2 := todo2 ++ [Traits.implName i.trait m i.headName]
    let mut more := false
    while !todo2.isEmpty do
      let g := todo2.head!
      todo2 := todo2.tail
      if seen.contains g then continue
      let some (.func d) ← findDecl? g | continue
      if let some why := Comptime.notCallable d then
        throwAt pos s!"compile-time evaluation of `{c}` reaches `{g}`: {why}"
      seen := seen.insert g
      elabFunc d
      more := true
      for (h, _) in ((← get).callGraph.lookup g).getD [] do
        todo2 := todo2 ++ [h]
    let s ← get
    let reached := (s.funcs.filter (seen.contains ·.name)).toList
    let (traits, impls, genericImpls) ← monoTables
    let p0 : Program := { datas := s.datas,
                          funcs := reached.filter (·.tparams.isEmpty) ++ [fn],
                          generics := reached.filter (!·.tparams.isEmpty),
                          instances := s.instances, traits, impls, genericImpls }
    rounds := rounds + 1
    match (Mono.run p0 >>= Mono.runData).map (Mono.shareBorrowedReads ∘ Mono.resolvePlain) with
    | .ok p1 =>
      prog := { p1 with consts := s.consts.reverse }
      if !more then break
    | .error e =>
      if !more || rounds > 100 then throwAt pos s!"compile-time evaluation of `{c}` failed: {e}"
  if let .error e := Moves.checkProgram prog then throw e
  let res : Except String Flow.Interp.RunResult := do
    let (m, _) ← Flow.Lower.lowerProgramWith prog
    let m ← Flow.Legalize.legalize .interp m true
    -- the fast interpreter (SPEC-v3 §6.11), exact: it falls back to the reference itself
    Flow.InterpFast.runFunctionWith .fast { fuel := 100000000 } prog m fn.name []
  match res with
  | .ok { outcome := .ok v, .. } =>
    -- the Lean model checks the value against the initializer (`#guard`) unless a comptime
    -- function computed it: those exist only at compile time (SPEC-v3 §7.3)
    unless usesComptime do
      modify fun s => { s with ctFuncs := s.ctFuncs ++ [(c, fn)] }
    pure v
  | .ok { outcome := .error r, .. } => throwAt pos s!"compile-time evaluation trapped: {r}"
  | .error e =>
    if e.startsWith "Interp: out of fuel" then
      throwAt pos s!"compile-time evaluation of `{c}` exceeded its budget of 10^8 instructions"
    else throwAt pos s!"compile-time evaluation of `{c}` failed: {e}"

partial def getConst (p : Pos) (n : String) : ElabM Const := do
  let s ← get
  if let some c := (if s.sfxIx then s.constIx.get? n
      else s.consts.find? (·.name == n)) then return c
  if s.constBusy.contains n then
    let cyc := (s.ctStack.reverse.dropWhile (· != n)) ++ [n]
    throwAt p s!"constant `{n}` is defined in terms of itself ({" → ".intercalate cyc})"
  let some (.const d) ← findDecl? n | throwAt p s!"unknown constant `{n}`"
  inInstance n do
  modify fun s => { s with constBusy := n :: s.constBusy, ctStack := n :: s.ctStack }
  let (ty, labels) ← resolveTyAt .constTy d.ty
  if labels != .pub then
    throwAt d.ty.pos s!"the constant `{n}` cannot be `Secret`: a constant is part of the program, which is public (SPEC-v1 §9); pass a secret as a parameter"
  let (init, calls) ← withFState { ctx := .constInit } do
    let e ← elabExpr d.value (some ty)
    pure (e, (← get).f.calls)
  -- a `.rodata` heap constant (issue #54): a literal, never evaluated; each use is a fresh
  -- copy of it or a place bound to it (`bindRoConsts`), both immortal static blocks
  if roConstTy ty && !roLitE init then
    throwAt d.value.pos s!"the initializer of the constant `{n}` of type {ty} must be a literal (`b\"..\"`, `x\"..\"`, a string without `${"{"}..}`, or an array literal of those): a heap constant is immortal static data"
  let value ← if roConstTy ty then pure (roLitValue init) else if calls.isEmpty then
      let cvals := (← get).cvals
      match Eval.evalClosed cvals init with
      | .ok v => pure v
      | .error e => throwAt d.pos s!"cannot evaluate constant `{n}` at compile time: {e}"
    else evalAtCompileTime n d.value.pos ty init (calls.map (·.1))
  let c : Const := { pos := d.pos, name := n, ty, init, value }
  -- (`consts` and `cvals` are kept newest first: a name is in them at most once and they
  -- are read by name; the program of a compile-time evaluation gets them in order)
  modify fun s => { s with consts := c :: s.consts, cvals := (c.name, c.value) :: s.cvals,
                           constIx := if s.constIx.contains c.name then s.constIx else s.constIx.insert c.name c,
                           constBusy := s.constBusy.erase n,
                           ctStack := s.ctStack.erase n }
  return c

/-- Bind every `.rodata` heap constant (issue #54) as an immutable local of the body being
elaborated, in its outermost scope: a parameter or local of the same name hides it, and so
does a field of the receiver (as for any constant). A place use (`X[i]`, `X.sub(..)`,
`X.utf8`, `&X`) reads the local, which `wrapRoLets` binds to the constant's literal: an
immortal static block, so the binding allocates and copies nothing. -/
partial def bindRoConsts : ElabM Unit := do
  let names ← match (← get).roNames with
    | some ns => pure ns
    | none =>
      let ns := (← get).decls.filterMap fun
        | .const d => if roConstSyntax d.ty then some d.name else none
        | _ => none
      modify fun s => { s with roNames := some ns }
      pure ns
  if names.isEmpty then return
  let mut ro : List (String × Local) := []
  let mut ls : List (String × Const) := []
  for n in names do
    if (← get).constBusy.contains n then continue
    if (← thisFieldName? {} n).isSome then continue
    let saved ← get
    -- an erroneous constant is reported where it is declared
    let c? ← tryCatch (some <$> getConst {} n) (fun _ => do set saved; pure none)
    let some c := c? | continue
    unless roConstTy c.ty do continue
    let u := s!"{n}'ro"
    ro := ro ++ [(n, { uname := u, ty := c.ty, kind := .val, pos := c.pos })]
    ls := ls ++ [(u, c)]
  modifyF fun f => { f with scopes := f.scopes ++ [ro], roLocals := ls ++ f.roLocals }

/-- Bind the `.rodata` heap constants that `e` reads in place (`bindRoConsts`) at its start:
`val X'ro = <literal>`. -/
partial def wrapRoLets (e : Expr) : ElabM Expr := do
  let ro := (← get).f.roLocals
  if ro.isEmpty then return e
  let evs := ParOutline.evE e
  let bound := evs.filterMap fun | .bind n => some n | _ => none
  let used := evs.filterMap fun | .use n _ _ => some n | _ => none
  let lets := ((ro.map (·.1)).eraseDups.filter fun u => used.contains u && !bound.contains u)
    |>.filterMap fun u => (ro.lookup u).map fun c => Stmt.let c.pos u c.ty false c.init
  if lets.isEmpty then return e
  pure (match e with
    | .block t ss r => .block t (lets ++ ss) r
    | e => .block e.ty lets e)

partial def getData (p : Pos) (n : String) : ElabM DataDef := do
  let s ← get
  if let some d := RecordEnv.find? s.datas n then return d
  if s.dataBusy.contains n then throwAt p s!"record `{n}` is defined in terms of itself"
  let some (.data d) ← findDecl? n | throwAt p s!"unknown record `{n}`"
  modify fun s => { s with dataBusy := n :: s.dataBusy }
  withTvars (d.tparams.map (·.2)) do
  checkTparams (d.tparams) s!"`{n}`"
  let mut fields : List FieldDef := []
  for f in d.fields do
    if fields.any (·.name == f.name) then throwAt f.pos s!"duplicate field `{f.name}` in `{n}`"
    if f.mutable then
      throwAt f.pos s!"field `{f.name}`: `var` fields are not supported in v0 (fields are `val`)"
    let (t, labels) ← resolveTyAt .field f.ty
    if ← mentionsBusyEnum t then
      throwAt f.pos s!"not implemented yet: a record field (`{n}.{f.name}`) inside the definition of a recursive enum; hold the value in an enum variant instead"
    fields := fields ++ [{ name := f.name, ty := t, labels, priv := f.priv, privLines := f.privLines }]
  let dd : DataDef := { name := n, fields, tparams := d.tparams.map (·.2), align := d.align }
  modify fun s => { s with datas := s.datas ++ [dd], dataBusy := s.dataBusy.erase n }
  return dd

/-- The type parameters of a generic type are distinct and are not type names. -/
partial def checkTparams (tps : List (Pos × String)) (what : String) : ElabM Unit := do
  for (tp, tn) in tps do
    if (tps.filter (·.2 == tn)).length > 1 then
      throwAt tp s!"type parameter `{tn}` of {what} is declared twice"
    if (Ty.builtin? tn).isSome || (← findDecl? tn).isSome ||
        ["Array", "Slice", "Bytes", "Vec", "Secret", "Option", "Result", "Buf", "This"].contains tn then
      throwAt tp s!"type parameter `{tn}` of {what} has the name of a type"

/-- `host`: the parameters of an `export` / `extern` function; `law`: of a law. -/
partial def resolveParams (ps : List Syntax.Param) (host : Bool := false) (law : Bool := false) :
    ElabM (List Param) := do
  let mut out : List Param := []
  for q in ps do
    if out.any (·.name == q.name) then throwAt q.pos s!"duplicate parameter `{q.name}`"
    let mode : BorrowMode := match q.mode with
      | .own => .own | .ref => .ref | .refMut => .refMut
    let use : TyUse := if law then .lawParam else if mode == .own then .paramOwn host
      else .paramRef host
    let (t, labels) ← resolveTyAt use q.ty
    out := out ++ [{ pos := q.pos, name := q.name, ty := t, mode, labels }]
  pure out

partial def getSig (p : Pos) (d : Syntax.FunDecl) : ElabM FunSig := do
  if let some sg := (← get).sigs.get? d.name then return sg
  withTvars (d.tparams.map (·.2)) (bounds := d.bounds) do
  match d.ret, d.body with
  | none, .expr _ =>
    if (← get).funBusy.contains d.name then
      throwAt p s!"cannot infer the return type of `{d.name}`: it is recursive; declare it (`fun {d.name}(...): T`)"
    elabFunc d
    match (← get).sigs.get? d.name with
    | some sg => return sg
    | none => throwAt p s!"internal error: no signature for `{d.name}`"
  | _, _ =>
    let host := d.isExport || (d.isExtern && !d.origin.isSystem)
    let params ← resolveParams d.params host
    let (ret, retLabels) ← match d.ret with
      | some t => resolveTyAt (.result host) t
      | none => pure (.unit, .pub)
    let sg : FunSig := { params, ret, tparams := d.tparams.map (·.2), retLabels }
    modify fun s => { s with sigs := s.sigs.insert d.name sg }
    return sg

/-- Run `act` with the type parameters `vs` in scope (SPEC-v3 §3.2), restoring the outer
ones after. -/
partial def withTvars {α} (vs : List String) (act : ElabM α)
    (bounds : List (String × List String) := []) (tsubst : List (String × Ty) := []) :
    ElabM α := do
  let saved := (← get).tvars
  let savedB := (← get).tbounds
  let savedS := (← get).tsubst
  modify fun s => { s with tvars := vs, tbounds := bounds, tsubst }
  let r ← act
  modify fun s => { s with tvars := saved, tbounds := savedB, tsubst := savedS }
  pure r

partial def elabFunc (d : Syntax.FunDecl) : ElabM Unit := do
  -- a template (SPEC-v3 §3.5): its body is checked here, with its function-typed parameters
  -- standing for no function; each call site elaborates a copy (`elabTemplateCall`)
  let tpl : Option TplCtx := (← get).tplCtx
  modify fun s => { s with tplCtx := none }
  if tpl.isNone && isTemplate d then return ← checkTemplate d
  if (← get).funcNames.contains d.name then return
  inInstance d.name do
  let (tvs, tbs, tsub) : List String × List (String × List String) × List (String × Ty) :=
    match tpl with
    | some c => (c.tvars, c.bounds, c.tsubst)
    | none => (d.tparams.map (·.2), d.bounds, [])
  let tbs ← closeBounds tbs
  -- an impl's method may name its head `This` (SPEC-v3 §3.4)
  let st0 ← get
  let implOf := st0.impls.find? fun i =>
    (st0.traits.find? (·.name == i.trait)).any fun ti =>
      ti.methods.any fun (m, _) => d.name == Traits.implName i.trait m i.headName
  let tsub ← match tpl, implOf with
    | none, some i => do
      let ht ← withTvars tvs (resolveTy i.headTy)
      pure [("This", ht)]
    | _, _ => pure tsub
  withTvars tvs (bounds := tbs) (tsubst := tsub) do
  -- SPEC-v3 §3.4: every bound names a trait (including the built-in marker `Share`)
  for (v, bs) in d.bounds do
    for b in bs do
      unless b == "Share" || (← get).traits.any (·.name == b) do
        throwAt d.pos s!"unknown trait `{b}` in the bound `{v}: {b}` of `{d.name}`"
  -- SPEC-v3 §3.2: a type parameter names a type of its own
  for (tp, tn) in d.tparams do
    if (Ty.builtin? tn).isSome || tn == "Array" || tn == "Slice" || tn == "Vec" || tn == "Secret" ||
        tn == "Bytes" then
      throwAt tp s!"type parameter `{tn}` of `{d.name}` would hide the built-in type `{tn}`"
    if let some (.data _) ← findDecl? tn then
      throwAt tp s!"type parameter `{tn}` of `{d.name}` would hide the record `{tn}`"
    if (d.tparams.filter (·.2 == tn)).length > 1 then
      throwAt tp s!"duplicate type parameter `{tn}` of `{d.name}`"
  unless d.tparams.isEmpty do
    if d.isExport || d.isExtern || d.hw.isSome || d.isConst || d.native.isSome then
      let kw := if d.isExport then "export" else if d.isExtern then "extern" else if d.isConst then "const"
        else if d.native.isSome then "@native" else "@hw"
      throwAt d.pos s!"a generic function cannot be `{kw}` (`{d.name}`): only its instances exist at run time; call an instance from a monomorphic function"
  modify fun s => { s with funBusy := d.name :: s.funBusy }
  if d.isConst then
    -- v2 §3.1: by-value parameters, nothing secret; the body calls only `const fun`s
    for q in d.params do
      if q.mode != .own then
        throwAt q.pos s!"parameter `{q.name}` of `const fun {d.name}` must be passed by value"
    if d.hw.isSome then throwAt d.pos s!"`const fun {d.name}` cannot be an intrinsic"
    let tys := d.params.map (·.ty) ++ d.ret.toList
    if tys.any mentionsSecret then
      throwAt d.pos s!"`const fun {d.name}` cannot take or return `Secret` values"
  let host := d.isExport || (d.isExtern && !d.origin.isSystem)
  let params ← resolveParams d.params host
  let params := params ++ ((tpl.map (·.extra)).getD [])
  -- capabilities are borrowed, and an export takes at most one per class (SPEC-v3 §4.4, §4.5)
  let mut capsSeen : List String := []
  for q in params do
    if let .record n := q.ty then
      if (← capModelOf? n).isSome || (← holdsCap? n).isSome then
        if d.isExport && capsSeen.contains n then
          throwAt q.pos s!"export `{d.name}` takes two parameters of cap class {n}: at most one per cap class (they would be one host resource behind two model values, SPEC-v3 §4.5)"
        capsSeen := capsSeen ++ [n]
  let retAnnL ← match d.ret with
    | some t => some <$> resolveTyAt (.result host) t
    | none => match d.body with
      | .expr _ => pure none
      | _ => pure (some (Ty.unit, Labels.pub))
  let retAnn := retAnnL.map (·.1)
  if d.isInline && host then
    throwAt d.pos s!"function `{d.name}`: `inline` cannot be combined with `export` or `extern`"
  -- SPEC-v3 §6.13: how the code of a function is laid out, so the function must have code of
  -- its own
  for (on, what) in [(d.cold, "@cold"), (d.inlineAlways, "@inline(always)"), (d.musttail, "@musttail")] do
    if on && (d.isExtern || d.hw.isSome || d.isSuspend || d.isComptime || d.isMacro || d.isKernel) then
      throwAt d.pos s!"`{what} fun {d.name}`: `{what}` is for a plain `fun` (no `extern`, `@hw`, `suspend`, `kernel`, `comptime` or `macro`)"
  if d.cold && d.inlineAlways then
    throwAt d.pos s!"function `{d.name}`: `@cold` (kept out of its callers) cannot be combined with `@inline(always)`"
  if d.cold && d.isInline then
    throwAt d.pos s!"function `{d.name}`: `@cold` (kept out of its callers) cannot be combined with `inline`"
  if d.inlineAlways && d.isInline then
    throwAt d.pos s!"function `{d.name}`: `inline fun` already expands every call; remove `@inline(always)`"
  if d.inlineAlways && d.isExport then
    throwAt d.pos s!"function `{d.name}`: `@inline(always)` cannot be combined with `export` (an export is called through its symbol)"
  if d.musttail && d.isInline then
    throwAt d.pos s!"function `{d.name}`: `@musttail` cannot be combined with `inline`"
  -- a calling convention is for calls the compiler prints itself: nothing outside the program
  -- calls the function, and it is not expanded away
  if d.preserveNone && (host || d.isInline || d.hw.isSome || d.isSuspend || d.isComptime || d.isMacro || d.isKernel) then
    throwAt d.pos s!"`@preserve_none fun {d.name}`: `@preserve_none` is for a plain `fun` (no `export`, `extern`, `inline`, `@hw`, `suspend`, `kernel`, `comptime` or `macro`)"
  if d.hw.isSome && (host || d.isInline || !d.requires.isEmpty || !d.ensures.isEmpty) then
    throwAt d.pos s!"`@hw fun {d.name}`: an intrinsic is a plain `fun` (no `export`, `extern`, `inline`, `requires` or `ensures`)"
  -- SPEC-v1 §8.5: the reference of a native alternative is a plain function; what the pair
  -- must agree on is checked on Core (`Core.Native.check`)
  if let some (np, _) := d.native then
    if host || d.isInline || d.isConst || d.hw.isSome || d.isPartial || d.isSuspend || d.isKernel ||
        d.isComptime || !d.requires.isEmpty || !d.ensures.isEmpty then
      throwAt np s!"`@native fun {d.name}`: the reference of a native alternative is a plain `fun` (no `export`, `extern`, `inline`, `const`, `@hw`, `partial`, `suspend`, `kernel`, `comptime`, `requires` or `ensures`)"
  if d.isPartial && !d.ensures.isEmpty then
    throwAt (d.ensures.headD default).pos
      s!"`ensures` on `partial fun {d.name}`: ensures on a partial fun can be neither proven nor checked (SPEC-v3 §4.2)"
  -- no ambient authority (SPEC-v3 §4.5 rule 3): an extern outside a `cap class` is pure
  if d.isExtern && !d.isPure && d.capOf.isNone && !d.origin.isSystem then
    throwAt d.pos s!"extern fun {d.name} has effects only a capability can grant; declare it in a cap class, or pure extern with a model"
  -- `@variadic(N)` (issue #57): the C prototype ends in `...` after N fixed parameters
  let mut varArgs : Option Nat := none
  if let some (vp, n) := d.variadic then
    unless d.isExtern do throwAt vp "`@variadic(N)` declares the C prototype of an `extern fun`"
    -- a capability member's receiver is not a C parameter (erased in a `--caps=host` build)
    let cParams := if d.capOf.isSome then params.drop 1 else params
    unless n ≤ cParams.length do
      throwAt vp s!"`@variadic({n})` on `extern fun {displayFn d.name}`: it has {cParams.length} parameter{if cParams.length == 1 then "" else "s"}{if d.capOf.isSome then " besides the receiver" else ""}, so at most {cParams.length} can be fixed"
    for q in cParams.drop n do
      -- what C passes through `...` after the default argument promotions: integers of at
      -- most 64 bits (promoted at the call, by their signedness), Bool and pointers
      let ok := match q.mode, q.ty with
        | .own, .bool | .own, .rawPtr => true
        | .own, .uint w | .own, .sint w => w.bits ≤ 64
        | .own, _ => false
        | _, .slice _ => false
        | _, _ => true
      unless ok do
        throwAt q.pos s!"variadic parameter `{q.name}: {if q.mode == .own then "" else "&"}{q.ty}` of `extern fun {displayFn d.name}`: a value passed through C `...` is an integer of at most 64 bits, a Bool, a RawPtr or a borrow of an array or record (not a float, a slice or a heap value)"
    varArgs := some (cParams.length - n)
  if d.isExtern && !d.isPure && !d.ensures.isEmpty then
    throwAt (d.ensures.headD default).pos
      s!"`ensures` on `extern fun {d.name}`: nothing could justify it (only `requires` is allowed on an extern)"
  -- SPEC-v3 §1.3: an enum at an extern boundary would need its tags validated (not built)
  let datasNow := (← get).datas
  if d.isExtern && (params.any (fun q => tyHasEnum datasNow q.ty) || (retAnn.any (tyHasEnum datasNow))) then
    throwAt d.pos "not implemented yet: enums, Option and Result at an extern boundary (their tags are validated there, SPEC-v3 §1.3)"
  -- SPEC-v3 §1.2: a value class returned from an extern (or written through `&mut`) would need
  -- its invariant checked on return
  if d.isExtern then
    if let some r := retAnn then
      if ← tyHasValueReq d.pos r then
        throwAt d.pos "not implemented yet: a value class with `requires` in the result of an extern (its invariant is checked on return, SPEC-v3 §1.2)"
    for q in params do
      if q.mode == .refMut then
        if ← tyHasValueReq q.pos q.ty then
          throwAt q.pos s!"not implemented yet: a value class with `requires` in `&mut` parameter `{q.name}` of an extern (its invariant is checked on return, SPEC-v3 §1.2)"
  let tparams := tvs
  if let some r := retAnn then
    if ((← get).sigs.get? d.name).isNone then
      let rl := (retAnnL.map (·.2)).getD .pub
      modify fun s => { s with sigs := s.sigs.insert d.name { params, ret := r, tparams, retLabels := rl } }
  match d.body with
  | .none => if !d.isExtern && !d.traitReq then throwAt d.pos s!"function `{d.name}` needs a body"
  | _ => if d.isExtern then throwAt d.pos s!"extern function `{d.name}` cannot have a body"
  if d.isExtern && d.isExport then
    throwAt d.pos s!"function `{d.name}` cannot be both `extern` and `export`"
  if d.isSuspend then checkSuspendDecl d
  let (body, ret, calls, bindLabels, loopInvs) ← withFState
      { ctx := .func, ret := retAnn, inConstFun := d.isConst, inPartial := d.isPartial,
        inComptime := d.isComptime, fname := d.name, inSuspend := d.isSuspend,
        capMember := if d.isExtern then none else d.capOf, inUnsafe := d.isUnsafe,
        paramLabels := params.map fun q => (q.name, q.labels),
        fnParams := (tpl.map (·.binds)).getD [], invsAst := d.loopInvs } do
    for q in params do
      let _ ← bindLocal q.pos q.name q.ty (.param q.mode)
    -- a capability parameter taken by value is owned: it is rebound as a `var`, so it may be
    -- lent `&mut` to the capability's members (SPEC-v3 §4.4)
    let mut capLets : List Stmt := []
    for q in params do
      if q.mode == .own && (← isCapBinding q.ty) then
        if capLets.isEmpty then modifyF fun f => { f with scopes := [] :: f.scopes }
        let l ← bindLocal q.pos q.name q.ty .var
        capLets := capLets ++ [.let q.pos l.uname q.ty true (.var q.ty q.name .own)]
    bindRoConsts
    let wrap : Option Expr → Option Expr := fun b =>
      if capLets.isEmpty then b else b.map fun
        | .block t ss r => .block t (capLets ++ ss) r
        | b => .block b.ty capLets b
    let r ← (do match d.body with
    | .none => pure (none, retAnn.getD .unit, [], [], [])
    | .expr e =>
      let b ← withTupleOk true (elabExpr e retAnn)
      let r := retAnn.getD b.ty
      -- a body whose every path returns ends in `unreachable` (invariant 8)
      let b := match b with
        | .unreachable _ => b
        | .block _ _ (.unreachable _) => b
        | _ => if divE b then .block r [.expr e.pos b] (.unreachable r) else b
      pure (some b, r, (← get).f.calls, (← get).f.bindLabels, (← get).f.invsOut)
    | .block p ss =>
      let r := retAnn.getD .unit
      let b ← withTupleOk true (elabBlock p ss (some r))
      pure (some b, r, (← get).f.calls, (← get).f.bindLabels, (← get).f.invsOut))
    let (b, r, cs, bl, invs) := r
    let b ← b.mapM wrapRoLets
    pure (wrap b, r, cs, bl, invs)
  -- an inferred result type is subject to the same rules as a written one
  if retAnn.isNone then checkTyUse d.pos (.result host) ret
  -- contracts (v1 §6): clauses over the parameters, elaborated in a scope of their own
  let (requires, ensures, ccalls) ← withFState { ctx := .contract } do
    -- a capability parameter is seen as its model (SPEC-v3 §4.6)
    for q in params do
      let _ ← bindLocal q.pos q.name (← modelView q.ty) (.param q.mode)
    -- SPEC-v3 §1.2: the value-class invariants of what the host passes to an export,
    -- checked first (trap `boundary`)
    let mut reqs : List Requires := []
    if d.isExport then
      for q in d.params do
        for path in ← hostValuePaths q.pos (.ident q.pos q.name) (← resolveTy q.ty) do
          let (cn, e) := path
          let ce ← elabExpr (.call q.pos (cn ++ "$$ok") [.mk q.pos none e]) (some .bool)
          reqs := reqs ++ [{ pos := q.pos, clause := ce, boundary := true,
                             text := s!"{cn}$ok({exprText e})" }]
    for (rp, clause) in d.requires do
      for c in splitAnd clause do
        let ce ← elabExpr c (some .bool)
        if writesAnyE ce then throwAt c.pos "a contract clause cannot assign or pass `&mut` arguments"
        reqs := reqs ++ [{ pos := if c.pos.isNone then rp else c.pos, clause := ce, text := exprText c }]
    -- `ensures`: `result` (or `result.k`) and `old(p)` are in scope
    let mut enss : List Ensures := []
    unless d.ensures.isEmpty do
      if params.any (·.name == "result") then
        throwAt d.pos s!"function `{d.name}`: a parameter named `result` hides the result in `ensures`; rename it"
      let extra : List (String × Local) :=
        (match ret with
          | .tuple ts => ts.zipIdx.map fun (t, k) =>
              (s!"result.{k}", { uname := s!"result.{k}", ty := t, kind := .val })
          | .unit => []
          | t => [("result", { uname := "result", ty := t, kind := .val })]) ++
        (params.filter (·.mode == .refMut)).map fun q =>
          (s!"old.{q.name}", { uname := s!"old.{q.name}", ty := q.ty, kind := .param .ref })
      let extra ← extra.mapM fun (n, l) => do pure (n, { l with ty := ← modelView l.ty })
      modifyF fun f => { f with inEnsures := true, scopes := extra :: f.scopes }
      for e in d.ensures do
        let ce ← elabExpr e.claim (some .bool)
        if writesAnyE ce then
          throwAt e.claim.pos "a contract clause cannot assign or pass `&mut` arguments"
        enss := enss ++ [{ pos := e.pos, claim := ce, text := exprText e.claim, proof := e.proof,
                           proofPos := e.proofPos }]
    pure (reqs, enss, (← get).f.calls)
  -- `decreases (m1, ..)` (SPEC-v3 §3.7): over the parameters, like a contract clause
  let decreases ← withFState { ctx := .contract } do
    for q in params do
      let _ ← bindLocal q.pos q.name q.ty (.param q.mode)
    d.decreases.mapM fun m => do
      let m' ← elabExpr m (if needsContext m then some .u64 else none)
      unless m'.ty.isUInt do
        throwAt m.pos s!"a `decreases` measure must be an unsigned integer, found {m'.ty}"
      if let some why := Recursion.measureProblem params m' then
        throwAt m.pos s!"invalid `decreases` measure: {why}"
      pure m'
  if d.isExtern && !decreases.isEmpty then
    throwAt d.decreasesPos s!"`extern fun {d.name}` cannot have a `decreases` measure"
  if d.params.any (·.default.isSome) then
    checkDefaults s!"`{displayFn d.name}`" ((d.params.zip params).map fun (q, prm) =>
      (q.pos, q.name, q.default, prm))
  let fn : Func := { pos := d.pos, name := d.name, params, ret, body, origin := d.origin,
                     isExport := d.isExport, isExtern := d.isExtern, isInline := d.isInline,
                     hw := d.hw, native := d.native.map (·.2), requires, ensures, loopInvs, bindLabels, decreases, tparams,
                     isPartial := d.isPartial, isKernel := d.isKernel, isSuspend := d.isSuspend,
                     noabort := d.noabort, noabortStrict := d.noabortStrict,
                     cold := d.cold, inlineAlways := d.inlineAlways, musttail := d.musttail,
                     preserveNone := d.preserveNone,
                     isPure := d.isPure, models := d.models.map (·.2), comptime := d.isComptime,
                     existsProof := d.existsProof.map (·.2), hostSymbol := d.hostSymbol, varArgs,
                     eff := { «partial» := d.isPartial },
                     bounds := tbs,
                     genericBody := tpl.any (!·.tsubst.isEmpty),
                     retLabels := (retAnnL.map (·.2)).getD .pub }
  if d.isSuspend then
    if let some b := body then
      match Tasks.checkLending (← get).spawnTbl b (RecordEnv.isHeapTy (← get).datas) with
      | .ok () => pure ()
      | .error e => throw e
  if tpl.any (·.checkOnly) then
    modify fun s => { s with funBusy := s.funBusy.erase d.name }
    return
  modify fun s => { s with
    sigs := s.sigs.insert d.name { params, ret, tparams, retLabels := fn.retLabels }
    funcs := s.funcs.push fn
    funcNames := s.funcNames.insert fn.name
    callGraph := (d.name, (ccalls ++ calls).reverse) :: s.callGraph
    funBusy := s.funBusy.erase d.name
    genFuncs := if tpl.isSome then s.genFuncs ++ [d.name] else s.genFuncs }

partial def elabLaw (d : Syntax.LawDecl) : ElabM Law := inInstance d.name do
  let params ← resolveParams d.params false true
  for q in params do
    if q.mode != .own then throwAt q.pos s!"law parameter `{q.name}` must be passed by value"
    -- SPEC-v3 §5.7: FastF32 is approximate on some targets; no law states its exact values
    if q.ty.hasFastWith (fun _ => []) then
      throwAt q.pos s!"law parameter `{q.name}`: a law cannot quantify over FastF32 (approximate on Metal; SPEC-v3 §5.7)"
  let claim ← withFState { ctx := .law } do
    for q in params do
      let _ ← bindLocal q.pos q.name q.ty (.param .own)
    elabExpr d.claim (some .bool)
  pure { pos := d.pos, name := d.name, params, claim, proof := d.proof, proofPos := d.proofPos }

-- ### Expressions

/-- The local `x` when it is smart-cast by `x != null` (`Narrow.unwrapped`) and its payload
is a heap value (SPEC-v3 §1.2, §2.12): it is not moved out to be read, so `x` used as a
receiver or a place stands for the payload in place, `x.$some` (`Place.variantField`). -/
partial def heapUnwrapped? (p : Pos) (x : String) : ElabM (Option (Local × Ty)) := do
  let some l ← lookupLocalAt? p x | return none
  let some t := l.ty.option? | return none
  unless (← get).f.narrow.lookup l.uname == some .unwrapped do return none
  if ← heapTyE t then pure (some (l, t)) else pure none

/-- `x.f`, `x.m(..)`, `x[i]` on a heap-unwrapped `x` (`heapUnwrapped?`): the receiver
becomes the payload place `x.$some`. -/
partial def unwrapHeapRecv (e : Syntax.Expr) : ElabM Syntax.Expr := do
  let base? : Option Syntax.Expr := match e with
    | .field _ b f => if f == "$some" then none else some b
    | .methodCall _ b .. | .index _ b _ => some b
    | _ => none
  let some (.ident q x) := base? | return e
  if (← heapUnwrapped? q x).isNone then return e
  let b' := Syntax.Expr.field q (.ident q x) "$some"
  pure (match e with
    | .field p _ f => .field p b' f
    | .methodCall p _ m as => .methodCall p b' m as
    | .index p _ i => .index p b' i
    | e => e)

/-- Elaborate `e` against the expected type `exp`. A tuple-typed result is accepted only in
a tuple position (`FState.tupleOk`, v1 §4.2); `if`, `when` and blocks pass the permission on
to their branches and tails, every other construct clears it for its operands. -/
partial def elabExpr (e0 : Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  let e ← unwrapHeapRecv e0
  let allowed := (← get).f.tupleOk
  let transparent := match e with
    | .ifE .. | .whenE .. | .block .. | .whenS .. | .arena .. => true
    | _ => false
  let core (exp : Option Ty) : ElabM Expr :=
    if transparent then elabExprCore e exp else withTupleOk false (elabExprCore e exp)
  let r ← match exp with
    | some ot@(.adt "Option" [t]) =>
      -- a `T` where a `T?` is expected is `Some(..)` (SPEC-v3 §1.2: `return i` in a function
      -- returning `U32?`)
      -- a call of a function declared to return `T`: elaborated once, not first as a `T?`
      -- (which would double the work at every level of nested calls)
      let direct ← match e with
        | .call q f _ => do
          if (← get).script.isSome || (← lookupLocalAt? q f).isSome ||
              ((← get).f.fnParams.lookup f).isSome then pure false
          else match ← findDecl? f with
            | some (.func d) =>
              if d.ret.isNone || !d.tparams.isEmpty || isTemplate d then pure false
              else tryCatch (do pure ((← getSig q d).ret == t)) fun _ => pure false
            | _ => pure false
        | _ => pure false
      let r? ← if direct then tryCatch (some <$> core (some t)) fun _ => pure none else pure none
      if let some v := r? then
        return ← (do
          let r := if divE v then retype v ot else .construct ot 1 [v]
          recordIx { pos := e.pos, ty := some (toString r.ty) }
          pure r)
      tryCatch (core exp) fun err => do
        let v ← tryCatch (core (some t)) fun _ => throw err
        if divE v then pure (retype v ot) else pure (.construct ot 1 [v])
    | _ => core exp
  if r.ty.isTupleLike && !allowed then throwAt e.pos tupleUseMsg
  recordIx { pos := e.pos, ty := some (toString r.ty) }
  pure r

/-- `act`, an operator or method whose operands include `ops`: when one is a `var x: T?` tested
with `x != null` (no smart cast, SPEC-v3 §1.2) and `act` fails on the type `T?`, the error
names the rule (`smart cast impossible: ..`) instead of the bare mismatch. -/
partial def withBlockedCastHint (ops : List Syntax.Expr) (act : ElabM Expr) : ElabM Expr := do
  let narrow := (← get).f.narrow
  let blocked ← ops.filterMapM fun
    | .ident q n => do
      let some l ← lookupLocalAt? q n | return none
      unless narrow.lookup l.uname == some .blocked && l.ty.option?.isSome do return none
      pure (some (q, displayName l.uname, l.uname))
    | _ => pure none
  if blocked.isEmpty then return ← act
  tryCatch act fun err => do
    -- relabel only when the smart cast is what is missing: `act` elaborates with the
    -- operand narrowed to its payload
    let st ← get
    let castOk ← tryCatch (do let _ ← withNarrow (blocked.map (·.2.2, .unwrapped)) act; pure true)
      (fun _ => pure false)
    set st
    if castOk then
      if let some (q, d, _) := blocked.head? then
        throwAt q s!"smart cast impossible: {d} is mutable; bind it with val first"
    throw err

/-- `act` (the elaboration of `e`, which checks it), replaced by a `Bool` literal when `e` is a
test of the target (`staticTarget?`, `Platform`). -/
partial def foldTarget (e : Syntax.Expr) (act : ElabM Expr) : ElabM Expr := do
  let r ← act
  match ← staticTarget? e with
  | some b => pure (.boolLit .bool b)
  | none => pure r

partial def elabExprCore (e : Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  match e with
  | .intLit p v suf => elabIntLit p v suf exp
  | .floatLit p m e b => elabFloatLit p m e b exp
  | .boolLit p b => do expectTy p exp .bool; pure (.boolLit .bool b)
  | .unitLit p => do expectTy p exp .unit; pure (.unit .unit)
  | .ident p n => elabIdent p n exp
  | .unary p op a => foldTarget e (elabUnary p op a exp)
  | .binary p op l r => foldTarget e (withBlockedCastHint [l, r] (elabBinary p op l r exp))
  | .call p f args => elabCall p f args exp
  | .lambda p ps body => do
    if let some t := exp then
      if let some (n, sps, r) ← fnSig? t then return ← elabStoredLambda p ps body t n sps r
    throwAt p "a lambda is only the argument of a function-typed parameter, or a stored function where a function type is expected (`val f: (U64) -> U64 = { x -> .. }`, SPEC-v3 §3.5)"
  | .tyCall p f tas args => do
    -- `f<T..>(args)` (SPEC-v3 §3.3): only a generic function takes type arguments
    if let some l ← lookupLocalAt? p f then throwAt p s!"`{displayName l.uname}` is a variable, not a function"
    match ← findDecl? f with
    | some (.func d) => elabFunCall p d args exp (some tas)
    | some (.data d) =>
      if d.tparams.isEmpty then throwAt p s!"`{f}` is not a generic record; it takes no type arguments"
      elabRecordCons p d.name args exp (some tas)
    | none =>
      if let some e ← elabUnsafeBuiltin? p f (some tas) args exp then return e
      if f == "isPlain" then
        -- `isPlain<T>()` (SPEC-v3 §3.2): does a `T` hold no heap value? Mono gives the
        -- answer at each instance (`Mono.resolvePlain`)
        let [ta] := tas | throwAt p "`isPlain` takes one type: `isPlain<T>()`"
        unless args.isEmpty do throwAt p "`isPlain<T>()` takes no arguments"
        let t ← resolveTy ta
        expectTy p exp .bool
        return .sliceOp .bool p (.plainTy t) [] [] false
      if f == "isWord" then
        -- `isWord<T>()` (SPEC-v3 §3.2): is a `T` one machine word (a `Bool`, an integer of
        -- at most 64 bits, a float, a `RawPtr`)? Answered by Mono as `isPlain` is
        let [ta] := tas | throwAt p "`isWord` takes one type: `isWord<T>()`"
        unless args.isEmpty do throwAt p "`isWord<T>()` takes no arguments"
        let t ← resolveTy ta
        expectTy p exp .bool
        return .sliceOp .bool p (.wordTy t) [] [] false
      if f == "Channel" then elabChannelNew p tas args exp
      else if f == "Atomic" then elabAtomicNew p tas args exp
      else if f == "Map" || f == "Set" then elabMapNew p f tas args exp
      else if let some msg ← hiddenErr? p f then
        throwAt p msg
      else throwAt p s!"`{f}` is not a generic function; it takes no type arguments"
    | _ => throwAt p s!"`{f}` is not a generic function; it takes no type arguments"
  | .methodCall p r m args => withBlockedCastHint [r] (elabMethod p r m args exp)
  | .tuple p es => do
    let exps : List (Option Ty) ← match exp with
      | some (.tuple ts) =>
        if ts.length != es.length then
          throwAt p s!"type mismatch: expected {Ty.tuple ts}, found a tuple with {es.length} components"
        pure (ts.map some)
      | some t@(.adt _ ts) =>
        unless t.isTupleRec do throwAt p s!"type mismatch: expected {t}, found a tuple"
        if ts.length != es.length then
          throwAt p s!"type mismatch: expected {t}, found a tuple with {es.length} components"
        pure (ts.map some)
      | some t => throwAt p s!"type mismatch: expected {t}, found a tuple"
      | none => pure (es.map fun _ => none)
    if es.length > 8 then throwAt p s!"a tuple has at most 8 components, found {es.length}"
    let es' ← (es.zip exps).mapM fun (x, t) => elabExpr x t
    if es'.all (isScalarComponent ·.ty) && !(exp.map Ty.isTupleRec).getD false then
      return .tuple (.tuple (es'.map (·.ty))) es'
    -- an aggregate or heap component (SPEC-v3 §16.8): the record `Tuple$n`, built in order
    for (x, x') in es.zip es' do
      if untypedDiv x' then
        throwAt x.pos "cannot infer the type of a tuple component from an expression that never returns"
      checkTupleRecComponent x.pos x'.ty
    let t ← tupleRecTy (es'.map (·.ty))
    pure (.record t (Ty.tupleRecName es.length) es')
  | .tupleField p r k => do
    let .ident _ "result" := r
      | throwAt p s!"`.{k}` selects a tuple component, which exists only as `result.{k}` inside `ensures`; destructure with `val (a, b) = ...`"
    match ← lookupLocal? s!"result.{k}" with
    | some l => expectTy p exp l.ty; pure (.var l.ty l.uname .own)
    | none =>
      if (← get).f.inEnsures then
        if let some l ← lookupLocal? "result" then
          if l.ty.isTupleRec then
            if let some dd := RecordEnv.genericRecord? (← get).datas l.ty then
              if let some (idx, ft) := dd.field? s!"_{k}" then
                expectTy p exp ft
                return .field ft (.var l.ty l.uname .own) dd.name s!"_{k}" idx
      if (← get).f.inEnsures then throwAt p s!"`result.{k}`: the function's result has no component {k}"
      else throwAt p s!"`result.{k}` is only available inside `ensures`"
  | .vecCons p lane lanes m args => do
    let (lt, _) ← resolveTyL lane
    let n ← match lanes with
      | .intArg _ v => pure v
      | .named q c => resolveLen (.name q c)
      | _ => throwAt lanes.pos "the lane count of `Vec<T, N>` must be an integer"
    let (_, _) ← resolveTyL (.app p "Vec" [lane, lanes])
    let .uint w := lt | throwAt p s!"`Vec<T, N>` needs T in U8, U16, U32 or U64, found {lt}"
    if m == some "loadLe" || m == some "loadBe" || m == some "load" then
      return ← elabVecLoad p w n (m.getD "") args exp
    if m == some "loadPartial" then return ← elabVecLoadPartial p w n args exp
    elabPrim p (m.getD "") (.vecStatic w n) (args.map (·.value)) exp
      (if m.isSome then s!"`Vec<{lt}, {n}>.{m.getD ""}`" else s!"`Vec<{lt}, {n}>(..)`")
  | .strLit p texts es => elabTemplate p texts es exp
  | .field p r n => do
    -- an associated constant `T.SIZE` / `H.SIZE` (SPEC-v3 §3.4)
    if let .ident q x := r then
      if (← lookupLocalAt? q x).isNone && (← get).traits.any (·.consts.contains n) then
        if let some e ← elabTraitMethod? p r n [] exp then return e
    -- SPEC-v3 §4.6: post-states in laws, `f(args).after.p` and `f(args).result`
    if (← get).f.ctx == .law then
      if let some e ← postState? p r n then return ← elabExpr e exp
    if let some e ← elabEnumMember? p r n none exp then return e
    if n == "utf8" then
      if let some e ← elabStrUtf8? p r exp then return e
    if n == "len" then
      -- `s.utf8.len` of a `String` is its byte length `s.len`: read in place, without the
      -- second reference `s.utf8` makes, so it does not count as a share of `s` next to a
      -- borrow of `s` in the same call (`s.slice(0u64, s.utf8.len)`)
      if let .field _ b "utf8" := r then
        if (← peekTy? b) == some .str then
          return ← elabExpr (.field p b "len") exp
      if let some e ← elabMapMethod? p r "len" [] exp then return e
      if let some e ← elabViaTempRoot? p r (fun x => .field p x "len") exp then return e
      if let some e ← elabLen p r exp then return e
      -- the length of a heap value that is not in a variable: held in a temporary for the
      -- read, then dropped (SPEC-v3 §2.2)
      if !(← isPlaceSyntax r) then
        if let some t ← peekTy? r then
          if t.isBuf || t == .str then
            expectTy p exp .u64
            let r' ← elabExpr r (some t)
            pushScope
            let tmp ← bindLocal p "len$v" (.buf .u8) .val
            popScope
            let tb := if t == .str then Ty.buf .u8 else t
            return .block .u64 [.let p tmp.uname tb false r']
              (.sliceOp .u64 p .len [.var tb tmp.uname .own] [] false)
    if n == "SIZE" then
      if let .ident q rn := r then
        if (← lookupLocalAt? q rn).isNone then
          if let some (.data _) ← findDecl? rn then
            -- `R.SIZE`: the byte size of a plain record (v2 §4.3)
            if let some why ← plainWhy q (.record rn) then
              throwAt q s!"`{rn}.SIZE` needs a plain record (SPEC-v2 §4.3): {why}"
            expectTy p exp .u64
            return .lit .u64 (Ty.sizeOf (← get).datas (.record rn))
    if ← viaSliceSyntax r then
      -- a field of a record slice element: load only its bytes (Core invariant 15)
      let (pl, _) ← elabPlaceExpr e
      expectTy p exp pl.ty
      return .ofPlace pl.ty pl
    -- the receiver is read in place, so a heap record is not moved by reading its field
    let asRecv := (← get).fieldRecv
    modify fun s => { s with fieldRecv := false }
    let r' ← elabFieldRecv r
    if untypedDiv r' then return retype r' (exp.getD .unit)
    -- a heap field is not moved out of its record (SPEC-v3 §2.3)
    let noMoveOut (ft : Ty) : ElabM Unit := do
      if !asRecv && !(← get).peeking && (← heapTyE ft) then
        throwAt p s!"cannot move field {n} out of its record; borrow it (`&r.{n}`), share it (`r.{n}.share()`), or read through it (`r.{n}.len`)"
    if let some dd := RecordEnv.genericRecord? (← get).datas r'.ty then
      -- a field of a generic record (SPEC-v3 §3.2): `Expr.field` names the generic; Mono
      -- renames it to the instance
      let some (i, ft) := dd.field? n | throwAt p (Diag.withHelp? s!"record `{dd.name}` has no field `{n}`" (Diag.didYouMean? n (dd.fields.map (·.name))))
      checkPrivate p dd (some n)
      expectTy p exp ft
      noMoveOut ft
      return .field ft r' dd.name n i
    if r'.ty.isAdt then return ← elabAdtField p r r' n exp asRecv
    let .record rn := r'.ty | throwAt p (Diag.withHelp? s!"cannot read field `{n}` of a value of type {r'.ty}"
      (fieldOnValueHelp? n r'.ty))
    noCapFields p rn n
    let dd ← getData p rn
    let some (i, ft) := dd.field? n | throwAt p (Diag.withHelp? s!"record `{rn}` has no field `{n}`" (Diag.didYouMean? n (dd.fields.map (·.name))))
    checkPrivate p dd (some n)
    expectTy p exp ft
    noMoveOut ft
    pure (.field ft r' rn n i)
  | .index p a i => do
    -- `a[i]` with an `operator fun H.get` for the type of `a` (SPEC-v3 §3.4)
    if let some e ← elabOperator? p "get" [a, i] exp then return e
    if let some e ← elabViaTempRoot? p a (fun x => .index p x i) exp then return e
    -- (an element of a fixed array of heap values is a place too: the array is read in
    -- place, never moved, SPEC-v3 §2.3)
    if (← viaSliceSyntax a) || (← heapArrayPlaceSyntax? a) then
      -- an element of a slice place: evaluate the place, then load (Core invariant 10)
      let (pl, _) ← elabPlaceExpr e
      expectTy p exp pl.ty
      -- an element of a `.rodata` heap constant array read as a value: a second reference
      -- to its immortal block (a no-op share), never a move out of the constant
      if ((← get).f.roLocals.lookup pl.root).isSome && (← heapTyE pl.ty) then
        return ← shareOwned p pl
      return .ofPlace pl.ty pl
    let a' ← elabExpr a none
    if untypedDiv a' then
      let _ ← elabIndex i
      return retype a' (exp.getD .unit)
    let some (et, len) := a'.ty.array? | throwAt p s!"cannot index a value of type {a'.ty}"
    let i' ← elabIndex i
    expectTy p exp et
    pure (.index et p a' i' (← needCheck i' len))
  | .ifE p c t el => elabIf p c t el exp
  | .null p => elabNull p "null" exp
  | .whenS p subj arms el => elabWhenS p subj arms el exp
  | .parReduce p gpu gr idx srcs body => elabParReduce p gpu gr idx srcs body exp
  | .arena p body => elabArena p body exp
  | .isE p x neg q => elabIs p x neg q exp
  | .elvis p a b => elabElvis p a b exp
  | .unwrap p x => elabUnwrap p x exp
  | .tryE p x => elabTry p x exp
  | .safeMember p r n as => elabSafeMember p r n as exp
  | .whenE p arms el => elabWhen p arms el exp
  | .block p ss => elabBlock p ss exp
  | .arrayLit p es => elabArrayLit p es exp
  | .bytesLit p bs => do
    expectTy p exp (.buf .u8)
    pure (.sliceOp (.buf .u8) p (.bufLit bs) [] [] false)
  | .bufCons p elem m args => do
    let (t, _) ← resolveTyL (.app p "Buf" [elem])
    let .buf et := t | throwAt p "internal error: Buf type"
    match m with
    | none =>
      unless args.isEmpty do
        throwAt p "`Buf<T>()` takes no arguments; use `Buf<T>.zeros(n)` or `Buf<T>.withCapacity(n)`"
      expectTy p exp t
      pure (.sliceOp t p .bufNew [] [] false)
    | some m => elabBufStatic p et m args exp
  | .arrayRepeat p el cnt => do
    let n ← resolveLen cnt
    let et ← match exp with
      | some (.array et m) =>
        if m == n then pure (some et)
        else throwAt p s!"type mismatch: expected {Ty.array et m}, found an array of length {n}"
      | some t => throwAt p s!"type mismatch: expected {t}, found an array"
      | none => pure none
    let el' ← elabExpr el et
    pure (.arrayRepeat (.array el'.ty n) el' n)

partial def elabIntLit (p : Pos) (v : Nat) (suf : Option Syntax.IntSuffix) (exp : Option Ty) :
    ElabM Expr := do
  if suf.isNone then
    if let some (.float w fast) := exp then
      checkNoConsensus p "a float literal"
      return ← intLitAsFloat p w fast false v
  let t ← match suf with
    | some s =>
      expectTy p exp (suffixTy s)
      pure (suffixTy s)
    | none => match exp with
      | some (.uint w) => pure (.uint w)
      | some (.sint w) => pure (.sint w)
      | some t => throwAt p s!"type mismatch: expected {t}, found an integer literal"
      | none =>
        -- script mode (SPEC-v3 §7.1): an unsuffixed literal with no expected type is a U64
        if (← get).script.isSome then
          recordIx { pos := p, what := "litU64" }
          pure (.uint .w64)
        else
          throwAt p s!"cannot infer the type of integer literal `{v}`; add a suffix (e.g. `{v}u64`) or a type annotation"
  match t with
  | .sint w =>
    if v ≥ w.minBits then
      throwAt p s!"integer literal {v} does not fit in {t} (max {w.minBits - 1})"
    pure (.lit t v)
  | _ =>
    let w := (t.width?).getD .w64
    if !w.fits v then
      let wider := Width.all.find? (·.fits v)
      throwAt p (Diag.withHelp? s!"integer literal {v} does not fit in {w} (max {w.maxVal})"
        (wider.map fun w' => s!"U{w'.bits} holds it: `{v}u{w'.bits}`, or a value in range"))
    pure (.lit t v)

/-- A float literal `mant * 10^exp10` of the suffix's or the expected type (SPEC-v3 §5.7),
rounded to nearest even. -/
partial def elabFloatLit (p : Pos) (m : Nat) (e : Int) (bits : Option Nat) (exp : Option Ty) :
    ElabM Expr := do
  let t ← match bits with
    | some 32 => do expectTy p exp (.float .w32 false); pure (Ty.float .w32 false)
    | some _ => do expectTy p exp (.float .w64 false); pure (Ty.float .w64 false)
    | none => match exp with
      | some (.float w f) => pure (Ty.float w f)
      | some t => throwAt p s!"type mismatch: expected {t}, found a float literal"
      | none =>
        -- script mode (SPEC-v3 §7.1): an unsuffixed float literal is an F64
        if (← get).script.isSome then pure (Ty.float .w64 false)
        else throwAt p "cannot infer the type of a float literal; add a suffix (`f32` or `f64`) or a type annotation"
  checkNoConsensus p "a float literal"
  let .float w fast := t | throwAt p "internal: float literal type"
  let l : Expr := .lit (.float w false) (floatLitBits w false m e)
  -- an unsuffixed literal where a FastF32 is expected: the F32 of that value, relabelled
  pure (if fast then .prim t (.float (.relabel (Prim.wOf w))) [l] else l)

/-- The receiver of a field read `r.f`: a local heap record is read in place (not moved, and
also when it is a borrowed parameter); a field of one likewise. -/
partial def elabFieldRecv (r : Syntax.Expr) : ElabM Expr := do
  match r with
  | .ident q x =>
    if let some l ← lookupLocalAt? q x then
      if (← heapRecE l.ty) || (← heapEnumE l.ty) then
        recordIx { pos := q, defPos := some l.pos, what := "local", name := displayName l.uname, kind := l.kind.tag }
        return .var l.ty l.uname l.mode
    elabExpr r none
  | .field .. =>
    modify fun s => { s with fieldRecv := true }
    let e ← elabExpr r none
    modify fun s => { s with fieldRecv := false }
    pure e
  | _ => elabExpr r none

partial def elabIdent (p : Pos) (n : String) (exp : Option Ty) : ElabM Expr := do
  let l? ← lookupLocalAt? p n
  if l?.isNone && !(← get).aliasSrc.contains (p, n) && ((← get).f.fnParams.lookup n).isSome then
    throwAt p s!"`{n}` is a function parameter: a function-typed value is second class, it can be called or passed on to a template, not stored, returned or used as a value (SPEC-v3 §3.5)"
  match l? with
  | some l =>
    -- a `.rodata` heap constant read as a value: a fresh copy of its literal (an immortal
    -- static block, so nothing is allocated, copied or moved; issue #54)
    if let some c := (← get).f.roLocals.lookup l.uname then
      recordIx { pos := p, defPos := some c.pos, what := "const", name := n }
      expectTy p exp c.ty
      return c.init
    let disp := displayName l.uname
    recordIx { pos := p, defPos := some l.pos, what := "local", name := disp, kind := l.kind.tag }
    if l.ty.isSlice then throwAt p sliceMsg
    if ← heapTyE l.ty then
      -- reading a heap variable as a value moves it (SPEC-v3 §2.3)
      if l.mode != .own then
        throwAt p s!"cannot move `{disp}` out of a borrowed parameter; write `{disp}.share()` for a second reference"
      if (← get).f.ctx == .contract then
        throwAt p s!"a contract clause cannot move `{disp}`; read it (`{disp}.len`, `{disp}[i]`) instead"
    if let (some .unwrapped, some t) := ((← get).f.narrow.lookup l.uname, l.ty.option?) then
      -- smart cast after `x != null` (SPEC-v3 §1.2): `x` is its payload, unless a `T?` is
      -- expected
      if exp != some l.ty then
        expectTy p exp t
        return .variantField t (.var l.ty l.uname l.mode) 1 0
    -- a `var` tested with `x != null` keeps its type `T?` (SPEC-v3 §1.2): a read where its
    -- payload is expected names the rule instead of a bare type mismatch
    if let (some .blocked, some t, some e) := ((← get).f.narrow.lookup l.uname, l.ty.option?, exp) then
      if e == t then
        throwAt p s!"smart cast impossible: {disp} is mutable; bind it with val first"
    expectTy p exp l.ty
    -- script mode (SPEC-v3 §7.1): a move that leaves the variable used later is a share
    if l.ty.isHeap && l.mode == .own then
      if let some si := (← get).script then
        if si.usedLater n l.pos p then
          recordIx { pos := p, what := "share", name := n }
          return .sliceOp l.ty p .bufShare [.var l.ty l.uname l.mode] [] false
    pure (.var l.ty l.uname l.mode)
  | none =>
    -- a local whose binding had an error (SPEC-v3 §7.10)
    if (← get).f.poisoned.contains n then throw Diag.poison
    -- a field of the receiver, unqualified inside an extension or member function (SPEC-v3
    -- §1.2); it hides a constant of the same name
    if let some e ← elabThisField? p n exp then return e
    match ← findDecl? n with
    | some (.const cd) =>
      let c ← getConst p n
      recordIx { pos := p, defPos := some cd.pos, what := "const", name := n }
      expectTy p exp c.ty
      -- a `.rodata` heap constant outside a function body (another constant's initializer):
      -- its literal
      if roConstTy c.ty then return c.init
      pure (.const c.ty n)
    | some (.func d) =>
      if let some t := exp then
        if let some (fnN, sps, r) ← fnSig? t then return ← elabFnRef p d t fnN sps r
      throwAt p s!"function `{n}` cannot be used as a value; call it: `{n}(...)`, or store it where a function type is expected (`val f: (..) -> R = {n}`)"
    | some (.data _) => throwAt p s!"record type `{n}` cannot be used as a value; construct it: `{n}(...)`"
    | some (.law _) => throwAt p s!"law `{n}` cannot be used as a value"
    | some _ => throwAt p s!"`{n}` cannot be used as a value"
    | none =>
      if n == "None" then return ← elabNull p "None" exp
      if n == "result" then
        if (← get).f.inEnsures then
          throwAt p "`result` has no value here: the function returns Unit or a tuple (use `result.0`, `result.1`, ...)"
        else throwAt p "`result` is only available inside `ensures`"
      if let some msg ← hiddenErr? p n then throwAt p msg
      throwAt p (Diag.withHelp? s!"unknown name `{n}`" (← nameHelp n))

/-- If `this` is a record or value class with a field matching `n` (using the original source
alias when `n` came from an aliased import, otherwise stripping any `::` qualification added by
`Pkg/Resolve`), return the unqualified field name. -/
partial def thisFieldName? (p : Pos) (n : String) : ElabM (Option String) := do
  let some l ← lookupLocal? "this" | return none
  let fn := match (← get).aliasSrc.get? (p, n) with
    | some src => src
    | none => (n.splitOn "::").getLastD n
  let t := match (← get).f.narrow.lookup l.uname, l.ty.option? with
    | some .unwrapped, some inner => inner
    | _, _ => l.ty
  -- the built-in length of a `Buf`, `Bytes`, `String`, slice or array receiver (SPEC-v3 §3.1:
  -- `fun <T> Buf<T>.forEachIndexed(&this, ..) { for (i in 0u64 until len) .. }`)
  if fn == "len" && (t.isBuf || t.isSlice || t == .str || t matches .array ..) then
    return some fn
  if let some dd := RecordEnv.genericRecord? (← get).datas t then
    if t.isTupleRec then return none
    unless dd.fields.any (·.name == fn) do return none
    return some fn
  let .record rn := t | return none
  if (← capModelOf? rn).isSome || rn.startsWith "Locked$" || rn.startsWith "Atomic$" ||
      rn.startsWith "ActorRef$" || rn.startsWith "Task$" || rn.startsWith "Channel$" then
    return none
  let dd ← getData p rn
  unless dd.fields.any (·.name == fn) do return none
  pure (some fn)

/-- `f` inside a function whose receiver `this` is a record or value class with a field
`f` (and no local `f`): `this.f` (SPEC-v3 §1.2; hides a constant of the same name). -/
partial def elabThisField? (p : Pos) (n : String) (exp : Option Ty) : ElabM (Option Expr) := do
  let some fn ← thisFieldName? p n | return none
  some <$> elabExpr (.field p (.ident p "this") fn) exp

partial def elabUnary (p : Pos) (op : Syntax.UnOp) (a : Syntax.Expr) (exp : Option Ty) :
    ElabM Expr := do
  if op == .neg then
    if let some e ← elabOperator? p "unaryMinus" [a] exp then return e
  match op with
  | .neg =>
    -- `-5`, `-1i64`, `-0x80i8`: a negative literal of a signed type (SPEC-v2 §2.1),
    -- or an unsuffixed negative integer literal where a float type is expected
    if let .intLit q v suf := a then
      if suf.isNone then
        if let some (.float w fast) := exp then
          checkNoConsensus p "a float literal"
          return ← intLitAsFloat p w fast true v
      let t? : Option Ty := match suf, exp with
        | some s, _ => if s.signed then some (suffixTy s) else none
        | none, some (.sint w) => some (.sint w)
        | none, _ => none
      if let some t := t? then
        let .sint w := t | throwAt q "internal: signed literal type"
        expectTy p exp t
        if v > w.minBits then
          throwAt p s!"integer literal -{v} does not fit in {t} (min -{w.minBits})"
        return .lit t (w.ofInt (-(v : Int)))
    -- `-1.5f32`: the literal with its sign bit set (SPEC-v3 §5.7)
    if let .floatLit q m e b := a then
      if let .lit (.float w _) n ← elabFloatLit q m e b exp then
        return .lit (.float w false) (Clever.SoftFloat.neg (floatFmt w) n)
    let a' ← elabExpr a exp
    if untypedDiv a' then return a'
    match a'.ty with
    | .float w _ => pure (.prim a'.ty (.float (fprimOf a'.ty (.neg (Prim.wOf w)))) [a'])
    | .uint w => mkBinary p .subChecked (.lit (.uint w) 0) a'
    | .sint w => mkBinary p .subChecked (.lit (.sint w) 0) a'
    | t => throwAt p s!"unary `-` needs an integer, found {t}"
  | .bnot =>
    let a' ← elabExpr a exp
    if untypedDiv a' then return a'
    if a'.ty.isVec then return ← elabPrimOn p "~" [a'] exp
    unless a'.ty.isInt do throwAt p s!"`~` needs an integer, found {a'.ty} (use `!` for Bool)"
    pure (.unary a'.ty .bnot a')
  | .not =>
    expectTy p exp .bool
    let a' ← elabExpr a (some .bool)
    pure (.unary .bool .not a')

/-- Elaborate two operands that must have the same type. Without an expected type, the left
operand fixes it, or the right one if only the left needs context. An operand that diverges
with no type of its own (`untypedDiv`) fixes nothing: the other operand is elaborated
without an expected type and the diverging one is retyped to it (invariant 8). If both are
like that, both stay untyped; the caller then has an operation that is never reached. -/
partial def elabPair (l r : Syntax.Expr) (exp : Option Ty) : ElabM (Expr × Expr) := do
  match exp with
  | some t =>
    let l' ← elabExpr l (some t)
    let r' ← elabExpr r (some t)
    pure (l', r')
  | none =>
    let leftFirst := !(needsContext l && !needsContext r)
    let (a, b) := if leftFirst then (l, r) else (r, l)
    let a' ← elabExpr a none
    let b' ← elabExpr b (if untypedDiv a' then none else some a'.ty)
    let a' := if untypedDiv a' then retype a' b'.ty else a'
    pure (if leftFirst then (a', b') else (b', a'))

/-- A shift / rotate amount for a value of type `t`: same type, narrower ones zero-extended. -/
partial def elabAmount (r : Syntax.Expr) (t : Ty) : ElabM Expr := do
  -- the amount of a signed value is unsigned, of the same width (SPEC-v2 §2.1)
  let t := match t with
    | .sint w => Ty.uint w
    | t => t
  if needsContext r then return ← elabExpr r (some t)
  let a ← elabExpr r none
  if untypedDiv a then return retype a t
  match a.ty, t with
  | .uint wa, .uint w =>
    if wa == w then pure a
    else if wa.lt w then pure (.cast t .zext a)
    else throwAt r.pos s!"shift amount of type {a.ty} is wider than the shifted value's type {t}; narrow it with `.truncU{w.bits}()`"
  | ta, _ => throwAt r.pos s!"shift amount must be an unsigned integer, found {ta}"

/-- `l op r` on two tuples (SPEC-v3 §16.9.4): both are evaluated (left first) and
destructured, then compared component by component: `==` when every component is equal,
`<`, `<=`, `>`, `>=` lexicographically (the first component that differs decides). Each
component comparison is the operator on that component's type. `none` if `l` is not a
tuple. -/
partial def elabTupleCompare? (p : Pos) (op : Syntax.BinOp) (l r : Syntax.Expr) :
    ElabM (Option Expr) := do
  let t? ← withTupleOk true (peekTy? l)
  let some t := t? | return none
  let n := match t with
    | .tuple ts => ts.length
    | .adt _ as => if t.isTupleRec then as.length else 0
    | _ => 0
  if n == 0 then return none
  let ls := (List.range n).map fun k => s!"tup$l{k}"
  let rs := (List.range n).map fun k => s!"tup$r{k}"
  let id (x : String) : Syntax.Expr := .ident p x
  let bin (o : Syntax.BinOp) (a b : Syntax.Expr) : Syntax.Expr := .binary p o a b
  let pairs := ls.zip rs
  let allEq : Syntax.Expr := match pairs.reverse with
    | [] => .boolLit p true
    | (a, b) :: rest => rest.foldl (fun acc (x, y) => bin .and (bin .eq (id x) (id y)) acc)
        (bin .eq (id a) (id b))
  -- `<` (and the others) lexicographically: a0 < b0 || a0 == b0 && (..), the last
  -- component compared with the operator itself
  let lex (o : Syntax.BinOp) : Syntax.Expr := match pairs.reverse with
    | [] => .boolLit p false
    | (a, b) :: rest =>
      let strict : Syntax.BinOp := match o with | .le => .lt | .ge => .gt | o => o
      rest.foldl (fun acc (x, y) =>
        bin .or (bin strict (id x) (id y)) (bin .and (bin .eq (id x) (id y)) acc))
        (bin o (id a) (id b))
  let cmp : Syntax.Expr := match op with
    | .eq => allEq
    | .ne => .unary p .not allEq
    | o => lex o
  let blk : Syntax.Expr := .block p [.valTuple p (ls.map some) l, .valTuple p (rs.map some) r,
    .expr p cmp]
  some <$> elabExpr blk (some .bool)

partial def elabBinary (p : Pos) (op : Syntax.BinOp) (l r : Syntax.Expr) (exp : Option Ty) :
    ElabM Expr := do
  -- an overloaded operator (SPEC-v3 §3.4): resolved by the left operand's type head
  let opName? : Option String := match op with
    | .add => some "plus" | .sub => some "minus" | .mul => some "times" | .div => some "div"
    | .rem => some "rem" | _ => none
  if let some on := opName? then
    if let some e ← elabOperator? p on [l, r] exp then return e
  match op with
  | .and | .or =>
    expectTy p exp .bool
    let l' ← elabExpr l (some .bool)
    -- the right operand runs only when the left one is true (`&&`) or false (`||`), so it
    -- sees that case's smart casts: `x != null && x > 0`, `x == null || x < 0` (§1.2)
    let (nT, nE) ← condNarrow l
    let r' ← withNarrow (if op == .and then nT else nE) (elabExpr r (some .bool))
    mkBinary p (arithOp op) l' r'
  | .eq | .ne | .lt | .le | .gt | .ge =>
    expectTy p exp .bool
    if let some e ← elabBufCompare? p op l r then return e
    -- SPEC-v3 §16.9.4: two tuples, component by component
    if let some e ← elabTupleCompare? p op l r then return e
    -- SPEC-v3 §3.4: `==` through `Eq`, `<` through `Ord`, on a record, an enum with an impl,
    -- or a type parameter with the bound
    if let some e ← elabCmpTrait? p op l r then return e
    -- a record or fixed array holding heap values, without an impl: structurally, reading
    -- both operands in place (SPEC-v3 §2.3)
    if let some e ← elabHeapEq? p op l r then return e
    let (l', r') ← elabPair l r none
    -- both operands diverge untyped: the comparison is never reached
    if untypedDiv l' && untypedDiv r' then return retype l' .bool
    let ordering := !(op == .eq || op == .ne)
    if let some dd := RecordEnv.genericRecord? (← get).datas l'.ty then
      -- structural equality of a generic record at its arguments (SPEC-v3 §1.2)
      if ordering then throwAt p s!"`{op.toString}` needs integers, found {l'.ty}"
      expectTy p (some l'.ty) r'.ty
      let (a, la) ← bindTmpBefore p l' r'
      let (b, lb) ← bindTmp p r'
      let eq ← recordEqDef p dd a b
      let r := if op == .eq then eq else Expr.unary .bool .not eq
      return withLets (la ++ lb) r
    if let .array _ _ := l'.ty then
      -- arrays: element by element, lexicographic for the order (SPEC-v3 §3.4)
      expectTy p (some l'.ty) r'.ty
      return ← elabArrayCompare p op l' r'
    if l'.ty.isAdt then
      if ordering then throwAt p s!"`{op.toString}` needs integers, found {l'.ty}"
      -- structural equality (SPEC-v3 §1.2): same variant, fields equal in order; against a
      -- unit variant (`x == null`, `e == E.A`) a test of the variant
      let unitV : Expr → Option Nat
        | .construct _ v [] => some v
        | _ => none
      if let some v := unitV r' <|> unitV l' then
        let x := if (unitV r').isSome then l' else r'
        -- (the unit variant has no effects to evaluate)
        let test := Expr.cases .bool x [.mk [v] (.boolLit .bool true)] (some (.boolLit .bool false))
        let test := if (← enumDefOf p x.ty).variants.length == 1 then
            Expr.block .bool [.expr p x] (.boolLit .bool true) else test
        return if op == .eq then test else Expr.unary .bool .not test
      let (a, la) ← bindTmpBefore p l' r'
      let (b, lb) ← bindTmp p r'
      let eq ← adtEq p l'.ty a b
      let r := if op == .eq then eq else Expr.unary .bool .not eq
      return withLets (la ++ lb) r
    if let .record rn := l'.ty then
      -- structural equality of records and value classes (SPEC-v3 §1.2)
      if ordering then throwAt p s!"`{op.toString}` needs integers, found {l'.ty}"
      if (← capModelOf? rn).isSome then throwAt p s!"cannot compare capabilities with `{op.toString}`"
      expectTy p (some l'.ty) r'.ty
      let (a, la) ← bindTmpBefore p l' r'
      let (b, lb) ← bindTmp p r'
      let eq ← recordEq p rn a b
      let r := if op == .eq then eq else Expr.unary .bool .not eq
      return withLets (la ++ lb) r
    match l'.ty with
    | .uint _ | .sint _ => pure ()
    | .float w _ =>
      -- IEEE comparisons (SPEC-v3 §5.7): primitives, not `Eq`/`Ord`
      expectTy p (some l'.ty) r'.ty
      let c : FCmp := match op with
        | .eq => .eq | .ne => .ne | .lt => .lt | .le => .le | .gt => .gt | _ => .ge
      return .prim .bool (.float (fprimOf l'.ty (.cmp c (Prim.wOf w)))) [l', r']
    | .bool =>
      if ordering then throwAt p s!"`{op.toString}` needs integers, found Bool"
    | .vec .. =>
      throwAt p s!"cannot compare Vec values with `{op.toString}`; use the lane masks `a.eq(b)` / `a.lt(b)`"
    | t => throwAt p s!"cannot compare values of type {t} with `{op.toString}`"
    mkBinary p (arithOp op) l' r'
  | .shl | .shr =>
    let v ← elabExpr l exp
    if untypedDiv v then
      let _ ← elabExpr r none
      return v
    -- vectors: the operator is a primitive of the registry (constant amount)
    if v.ty.isVec then return ← elabPrimMixed p op.toString .call [.inr v, .inl r] exp
    unless v.ty.isInt do throwAt p s!"`{op.toString}` needs an integer, found {v.ty}"
    let amt ← elabAmount r v.ty
    mkBinary p (arithOp op) v amt
  | _ =>
    let (l', r') ← elabPair l r exp
    if untypedDiv l' && untypedDiv r' then return l'
    if l'.ty.isVec || r'.ty.isVec then return ← elabPrimOn p op.toString [l', r'] exp
    let bitwise := op == .band || op == .bor || op == .bxor
    match l'.ty with
    | .uint _ | .sint _ => pure ()
    | .float w _ =>
      -- SPEC-v3 §5.7: `+ - * /`, each rounded to nearest even
      expectTy p (some l'.ty) r'.ty
      let fw := Prim.wOf w
      let fp ← match op with
        | .add => pure (FloatPrim.add fw) | .sub => pure (.sub fw)
        | .mul => pure (.mul fw) | .div => pure (.div fw)
        | _ => throwAt p s!"`{op.toString}` is not defined on {l'.ty} (floats have `+ - * /`)"
      return .prim l'.ty (.float (fprimOf l'.ty fp)) [l', r']
    | .bool =>
      if !bitwise then throwAt p s!"`{op.toString}` needs integers, found Bool"
    | t => throwAt p s!"`{op.toString}` needs integers, found {t}"
    mkBinary p (arithOp op) l' r'

partial def elabIndex (i : Syntax.Expr) : ElabM Expr := do
  let i' ← if needsContext i then elabExpr i (some .u64) else elabExpr i none
  if untypedDiv i' then return retype i' .u64
  unless i'.ty.isUInt do throwAt i.pos s!"array index must be an unsigned integer, found {i'.ty}"
  pure i'

/-- An expression in statement position: `if`/`when`/blocks discard their branch values. -/
partial def elabStmtExpr (e : Syntax.Expr) : ElabM Expr :=
  match e with
  | .ifE .. | .whenE .. | .block .. | .whenS .. | .arena .. => elabExpr e (some .unit)
  | _ => elabExpr e none

/-- One branch of an `if`/`when`; expected `Unit` means the value is discarded. -/
partial def elabBranch (b : Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  if exp == some .unit then
    let e ← elabStmtExpr b
    if e.ty == .unit then pure e else pure (.block .unit [.expr b.pos e] (.unit .unit))
  else elabExpr b exp

/-- Branches (or elements) that must share one type. Without an expected type, the first
branch whose type does not depend on context fixes it; diverging branches are retyped. -/
partial def elabBranches (bs : List Syntax.Expr) (exp : Option Ty) :
    ElabM (List Expr × Ty) := do
  match exp with
  | some t =>
    let es ← bs.mapM (elabBranch · (some t))
    pure (es.map (retype · t), t)
  | none =>
    let idx := List.range bs.length
    let order := idx.filter (fun i => !needsContext (bs.getD i default)) ++
      idx.filter (fun i => needsContext (bs.getD i default))
    let mut known : Option Ty := none
    let mut done : List (Nat × Expr) := []
    for i in order do
      let e ← elabExpr (bs.getD i default) known
      if known.isNone && !divE e then known := some e.ty
      done := (i, e) :: done
    let ty := known.getD ((done.lookup (order.headD 0)).map (·.ty) |>.getD .unit)
    let mut out : List Expr := []
    for i in idx do
      let e := (done.lookup i).getD default
      if e.ty == ty then out := out ++ [e]
      else if divE e then out := out ++ [retype e ty]
      else throwAt (bs.getD i default).pos s!"branches have different types: expected {ty}, found {e.ty}"
    pure (out, ty)

partial def elabIf (p : Pos) (c t : Syntax.Expr) (el : Option Syntax.Expr) (exp : Option Ty) :
    ElabM Expr := do
  let c' ← elabExpr c (some .bool)
  let (nT, nE) ← condNarrow c
  -- a test of the target (`Platform`): both branches are checked, only this target's is kept
  let known ← staticTarget? c
  match el with
  | none =>
    if exp == some .unit then
      let t' ← withNarrow nT (elabBranch t (some .unit))
      let skip : Expr := .block .unit [] (.unit .unit)
      pure (match known with
        | some true => t'
        | some false => skip
        | none => .ite .unit c' t' skip)
    else throwAt p "`if` without `else` has no value; add an `else` branch"
  | some e =>
    let (bs, ty) ← elabBranchesN [(t, nT), (e, nE)] exp
    match bs with
    | [t', e'] => pure (match known with
        | some true => t'
        | some false => e'
        | none => .ite ty c' t' e')
    | _ => throwAt p "internal error: if branches"

partial def elabWhen (p : Pos) (arms : List Syntax.WhenArm) (el : Option Syntax.Expr)
    (exp : Option Ty) : ElabM Expr := do
  let conds ← arms.mapM fun a => elabExpr a.cond (some .bool)
  -- arms that test the target (`Platform`): checked, kept only when they can be taken
  let known ← arms.mapM fun a => staticTarget? a.cond
  match el with
  | none =>
    if exp != some .unit then
      throwAt p "`when` without `else` has no value; add an `else ->` branch"
    let bodies ← arms.mapM fun a => elabBranch a.body (some .unit)
    pure (nestItePruned .unit known conds bodies (.block .unit [] (.unit .unit)))
  | some e =>
    let (bs, ty) ← elabBranches (arms.map (·.body) ++ [e]) exp
    pure (nestItePruned ty known conds bs.dropLast (bs.getLastD default))

partial def elabBlock (p : Pos) (ss : List Syntax.Stmt) (exp : Option Ty) : ElabM Expr := do
  pushScope
  let discard := exp == some .unit
  let (init, tail) : List Syntax.Stmt × Option Syntax.Expr :=
    if discard then (ss, none) else
    match ss.getLast? with
    -- an `if`/`when` without `else` is a statement, never the block's value
    | some (.expr _ (.ifE _ _ _ none)) | some (.expr _ (.whenE _ _ none)) => (ss, none)
    | some (.expr _ e) => (ss.dropLast, some e)
    | _ => (ss, none)
  let savedNarrow := (← get).f.narrow
  let (stmts, errs) ← elabStmtListE init (keepNarrow := true)
  unless errs.isEmpty do
    -- SPEC-v3 §7.10: the tail's errors too, then all of them (no "missing final expression":
    -- the statement that had it may have been the `return`)
    let tailErrs ← match tail with
      | some e => try (do let _ ← elabExpr e exp; pure []) catch err => pure (Diag.real err)
      | none => pure []
    throw (Diag.join (errs ++ tailErrs))
  let dead := stmts.any divS
  let r ← match tail with
    | some e =>
      let e' ← elabExpr e exp
      if dead then
        let t := exp.getD e'.ty
        pure (Expr.block t stmts (.unreachable t))
      else if divE e' && !(e' matches .unreachable _) then
        -- a diverging tail (e.g. `if (c) { return 1 } else { return 2 }`) becomes a
        -- statement followed by `unreachable` (invariant 8)
        pure (.block e'.ty (stmts ++ [.expr e.pos e']) (.unreachable e'.ty))
      else pure (.block e'.ty stmts e')
    | none =>
      match exp with
      | none => pure (.block .unit stmts (.unit .unit))
      | some t =>
        if t == .unit then pure (.block .unit stmts (.unit .unit))
        else if dead then pure (.block t stmts (.unreachable t))
        else throwAt p s!"this block must produce a value of type {t} (missing final expression or `return`)"
  modifyF fun f => { f with narrow := savedNarrow }
  popScope
  pure r

partial def elabArrayLit (p : Pos) (es : List Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  match exp with
  | some (.array et n) =>
    if es.length != n then
      throwAt p s!"type mismatch: expected {Ty.array et n}, found an array literal with {es.length} elements"
    let es' ← es.mapM (elabExpr · (some et))
    pure (.arrayLit (.array et n) es')
  | some t => throwAt p s!"type mismatch: expected {t}, found an array literal"
  | none =>
    if es.isEmpty then
      throwAt p "cannot infer the element type of an empty array literal; add a type annotation"
    let (es', et) ← elabBranches es none
    pure (.arrayLit (.array et es.length) es')

-- ### Parallel `let` (SPEC-v3 §10.4, owner `concurrency`)

/-- A value of type `t` with every bit zero: the initial value of a `par(..)` result
variable before its component writes it. `none` for a type that has no such value yet. -/
partial def zeroOf (p : Pos) (t : Ty) : ElabM (Option Expr) := do
  match t with
  | .bool => pure (some (.boolLit .bool false))
  | .uint _ | .sint _ => pure (some (.lit t 0))
  | .unit => pure (some (.unit .unit))
  | .array e n =>
    match ← zeroOf p e with
    | some z => pure (some (.arrayRepeat t z n))
    | none => pure none
  | .record n =>
    let d ← getData p n
    let mut fs : List Expr := []
    for f in d.fields do
      match ← zeroOf p f.ty with
      | some z => fs := fs ++ [z]
      | none => return none
    pure (some (.record t n fs))
  | _ => pure none

/-- The components of `par(e1, ..., en)` (SPEC-v3 §10.4), elaborated left to right against
`exps`. -/
partial def elabParComponents (p : Pos) (args : List Syntax.Arg) (exps : List (Option Ty)) :
    ElabM (List Expr) := do
  if args.length < 2 then
    throwAt p s!"`par(..)` needs at least two components, found {args.length}: a parallel `let` evaluates two or more expressions (SPEC-v3 §10.4)"
  if let some a := args.find? (·.name.isSome) then
    throwAt a.pos "the components of `par(..)` are positional"
  if (← get).f.inConstFun then throwAt p "a `const fun` cannot contain `par(..)`"
  if (← get).f.inEnsures then throwAt p "`par(..)` is not allowed in a contract"
  let mut out : List Expr := []
  for (a, t) in args.zip exps do
    let e ← inLoop .par (elabExpr a.value t)
    if e.ty.isTupleLike then throwAt a.pos "a component of `par(..)` cannot be a tuple"
    if ← heapTyE e.ty then
      throwAt a.pos s!"a component of `par(..)` cannot have a heap type ({e.ty}): the components may not allocate (SPEC-v3 §10.4)"
    if let some c ← capInTy? e.ty then
      throwAt a.pos s!"a component of `par(..)` cannot produce the capability `{c}` (SPEC-v3 §10.4)"
    out := out ++ [e]
  pure out

/-- The Core of `par(..)`: a `par for` without sources over the component index, which
`ParOutline` outlines and checks (SPEC-v3 §10.4). Component `k` is written into a cell
`par$rK: Array<T, 1>` (memory, so the parallel run writes it through a pointer); the
returned expressions read the cells back. -/
partial def parLetLoop (p : Pos) (es : List Expr) : ElabM (List Stmt × List Expr) := do
  let idx ← freshFrom "par$k"
  let iv : Expr := .var .u64 idx .own
  let mut lets : List Stmt := []
  let mut cells : List (String × Ty) := []
  for e in es do
    let r ← freshFrom "par$r"
    let some z ← zeroOf p e.ty
      | throwAt p s!"not implemented yet: a `par(..)` component of type {e.ty}"
    let ct := Ty.array e.ty 1
    lets := lets ++ [.let p r ct true (.arrayRepeat ct z 1)]
    cells := cells ++ [(r, ct)]
  let arms := (es.zip cells).map fun (e, (r, ct)) =>
    Expr.block .unit [.assign p (.index e.ty p (.var ct r .own) (.lit .u64 0) false) e] (.unit .unit)
  let rec chain (k : Nat) : List Expr → Expr
    | [] => .block .unit [] (.unit .unit)
    | [a] => a
    | a :: rest => .ite .unit (.binary .bool p .eq iv (.lit .u64 k)) a (chain (k + 1) rest)
  let reads := (es.zip cells).map fun (e, (r, ct)) =>
    Expr.index e.ty p (.var ct r .own) (.lit .u64 0) false
  pure (lets ++ [.forChunks p .cpu idx [] [.expr p (chain 0 arms)]], reads)

/-- `par(e1, ..., en)` as an expression: a tuple of scalar components (SPEC-v3 §10.4). -/
partial def elabParLet (p : Pos) (args : List Syntax.Arg) (exp : Option Ty) : ElabM Expr := do
  let exps : List (Option Ty) := match exp with
    | some (.tuple ts) => if ts.length == args.length then ts.map some else args.map fun _ => none
    | _ => args.map fun _ => none
  let es ← elabParComponents p args exps
  for (e, a) in es.zip args do
    unless e.ty.isScalar do
      throwAt a.pos s!"a component of type {e.ty} can only be bound by destructuring: `val (a, b) = par(..)` (a tuple holds scalars)"
  let (ss, reads) ← parLetLoop p es
  let ty := Ty.tuple (es.map (·.ty))
  expectTy p exp ty
  pure (.block ty ss (.tuple ty reads))

-- ### Structured concurrency (SPEC-v3 §10.2, owner `concurrency`)

/-- The declaration rules of a `suspend fun` (SPEC-v3 §10.2). -/
partial def checkSuspendDecl (d : Syntax.FunDecl) : ElabM Unit := do
  let bad (what : String) : ElabM Unit :=
    throwAt d.pos s!"`suspend fun {d.name}` cannot be {what}"
  if d.isExtern then bad "`extern`"
  if d.isPartial then bad "`partial` as well (a suspend fun is already in the program fragment)"
  if d.isInline then bad "`inline`"
  if d.isKernel then bad "a `kernel fun`"
  if d.isConst then bad "a `const fun`"
  if d.isComptime then bad "`comptime`"
  if !d.tparams.isEmpty then throwAt d.pos "not implemented yet: generic suspend functions"
  if !d.decreases.isEmpty then throwAt d.pos "not implemented yet: recursive suspend functions"
  if let some e := d.ensures.head? then
    throwAt e.pos s!"`ensures` on `suspend fun {d.name}`: a suspend fun is in the program fragment; its result is not a function of its arguments (SPEC-v3 §4.2)"
  if let some (rp, _) := d.requires.head? then
    throwAt rp s!"not implemented yet: `requires` on a suspend fun"

/-- The tag of a task result type in its `Task$T` record name: a scalar, or a flat heap
value (`Bytes`, `Buf<T>` of a scalar `T`, `String`), which a task, a message or a channel
moves to another task (SPEC-v3 §10.11). -/
partial def taskTag : Ty → Option String
  | .bool => some "Bool" | .unit => some "Unit"
  | .uint w => some s!"U{w.bits}" | .sint w => some s!"I{w.bits}"
  | .str => some "Str"
  | .buf e => match e with
    | .bool => some "BufBool"
    | .uint w => some s!"BufU{w.bits}"
    | .sint w => some s!"BufI{w.bits}"
    | _ => none
  | _ => none

/-- An inline buffer element has no handles or references to other storage. -/
partial def taskInlineElement : Ty → Bool
  | .array e _ => taskInlineElement e
  | t => t.isScalar && !t.isUnit

/-- What an exclusive task loan can make unique without following heap elements. -/
partial def taskLoanOk (t : Ty) : ElabM Bool := do
  match t with
  | .buf e => pure (taskInlineElement e)
  | .str => pure true
  | .record n =>
    if n.startsWith "Atomic$" || n.startsWith "Locked$" || n.startsWith "ActorRef$" ||
       n.startsWith "Task$" || n.startsWith "Channel$" then return false
    let some d := RecordEnv.find? (← get).datas n | return false
    if d.isEnum then return false
    d.fields.allM (taskLoanOk ·.ty)
  | t => pure (taskInlineElement t || t.isUnit)

/-- What crosses between tasks (SPEC-v3 §10.11), for messages. -/
partial def concCarried : String := "scalars, `Bytes`, `String` and `Buf`s of scalars"

/-- An extern standing for a scheduler operation (`Flow.Coro` replaces every call). -/
partial def addConcExtern (name : String) (params : List Param) (ret : Ty)
    (retLabels : Labels := .pub) : ElabM Unit := do
  unless (← get).funcNames.contains name do
    let fn : Func := { name := name, params := params, ret := ret, body := none,
                       isExtern := true, isSuspend := true, retLabels }
    modify fun s => { s with funcs := s.funcs.push fn, funcNames := s.funcNames.insert fn.name }

/-- `Task$T` (SPEC-v3 §10.1 `Task<T>`): a record holding the task's id. -/
partial def taskData (p : Pos) (t : Ty) : ElabM String := do
  let some tag := taskTag t
    | throwAt p s!"not implemented yet: a task whose result has type {t} (a task returns {concCarried} or Unit)"
  let n := s!"Task${tag}"
  unless (← get).datas.any (·.name == n) do
    modify fun s => { s with datas := s.datas ++ [{ name := n, fields := [{ name := "id", ty := .u64 }] }]
                             taskTys := s.taskTys ++ [(n, t)] }
  addConcExtern s!"clv$await${tag}" [{ name := "id", ty := .u64 }] t
  pure n

/-- Does a type contain a `Task$T` record (also inside records, enums and generic types,
SPEC-v3 §10.1: a `Task<T>` may now be written in a field type)? -/
partial def hasTaskTyIn (env : RecordEnv) (tys : List (String × Ty)) (t : Ty) : Bool := Id.run do
  -- Visit each instantiated type once. A recursive enum can revisit itself,
  -- but no depth cutoff may hide a Task in another branch.
  let mut seen : Std.HashSet Ty := {}
  let mut work := [t]
  while let x :: xs := work do
    work := xs
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .record n =>
      if (tys.lookup n).isSome then return true
      if let some d := env.find? n then
        for f in d.fields do work := f.ty :: work
    | .array e _ | .buf e | .slice e => work := e :: work
    | .tuple ts => work := ts ++ work
    | .adt _ ts =>
      work := ts ++ work
      if let some d := env.enumDef? x then
        for v in d.variants do
          for f in v.fields do work := f.ty :: work
    | _ => pure ()
  return false

partial def hasTaskTy (tys : List (String × Ty)) : Ty → Bool
  | .record n => (tys.lookup n).isSome
  | .array e _ | .buf e | .slice e => hasTaskTy tys e
  | .tuple ts => ts.any (hasTaskTy tys)
  | _ => false

/-- Every statement of a list, with the statements of the loops in it. -/
partial def allStmtsOf (ss : List Stmt) : List Stmt := ss.flatMap fun st => st :: match st with
  | .forRange _ _ _ _ _ b | .forChunks _ _ _ _ b | .while _ _ _ b => allStmtsOf b
  | _ => []

/-- Any write in `e` that could store a task into a variable declared outside `e`: direct
assignments, `Buf`/slice writes (`push`, `resize`, `append`, `fill`, `copyFrom`, `swapWith`,
etc.), or `&mut` callee arguments holding a task type (SPEC-v3 §10.2). -/
partial def taskEscapes (env : RecordEnv) (tys : List (String × Ty)) (e : Expr) : Option (Pos × String) :=
  let stmts := foldExpr (fun acc x => match x with
    | .block _ ss _ => acc ++ allStmtsOf ss
    | _ => acc) [] e
  let declared := stmts.flatMap fun
    | .let _ n .. => [n]
    | .letTuple _ ns _ => ns.filterMap (·.1)
    | .forRange _ v .. => [v]
    | .forChunks _ _ idx srcs _ => idx :: srcs.map (·.name)
    | _ => []
  let hasT (t : Ty) : Bool := hasTaskTyIn env tys t
  let checkStmt : Stmt → Option (Pos × String)
    | .assign q pl v =>
      if (hasT v.ty || hasT pl.ty) && !declared.contains pl.root then some (q, pl.root) else none
    | _ => none
  stmts.findSome? checkStmt <|> foldExpr (fun acc x => acc <|> match x with
    | .sliceOp _ q op ps as _ =>
      if op.writes && op != .bufTruncate && !(op == .bufSwap && ps.length == 1) then
        (op.written ps).findSome? fun dst =>
          if !declared.contains dst.root &&
              (hasT dst.ty || as.any (hasT ·.ty) || ps.any (hasT ·.ty)) then
            some (q, dst.root)
          else none
      else none
    | .call _ q _ args =>
      args.findSome? fun
        | .refMut pl =>
          if !declared.contains pl.root && hasT pl.ty then some (q, pl.root) else none
        | _ => none
    | _ => none) none e

/-- `scope { body }` (SPEC-v3 §10.2): its value is the body's; it returns only after every
task spawned in it (directly) has finished. Core:
`{ val s = clv$scopeBegin(); val r = body; clv$scopeEnd(s); r }`. -/
partial def elabScope (p : Pos) (b : Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  unless (← get).f.inSuspend do
    throwAt p "`scope { }` is only available in a `suspend fun` (SPEC-v3 §10.2)"
  if (← get).f.ctx != .func || (← get).f.inEnsures then
    throwAt p "`scope { }` is not allowed in a contract, law or constant"
  addConcExtern "clv$scopeBegin" [] .u64
  addConcExtern "clv$scopeEnd" [{ name := "s", ty := .u64 }] .unit
  let sv ← freshFrom "scope$s"
  let saved := (← get).f
  modifyF fun f => { f with concScopes := sv :: f.concScopes, loops := [] }
  -- a scope whose last statement is a `spawn` is a statement: its value is `Unit`
  let tailSpawn := match b with
    | .block _ ss => match ss.getLast? with
      | some (.expr _ (.call _ "spawn" _)) => true
      | _ => false
    | _ => false
  let body ← elabExpr b (if tailSpawn then some .unit else exp)
  modifyF fun f => { f with concScopes := saved.concScopes, loops := saved.loops }
  if (ParOutline.evE body).any (· matches .ret) then
    throwAt p "`return` inside `scope { }`: a scope ends only after its tasks; return after it"
  let t := body.ty
  if hasTaskTyIn (← get).datas (← get).taskTys t then
    throwAt p "a task cannot leave its `scope { }`: await it inside the scope"
  if let some (q, x) := taskEscapes (← get).datas (← get).taskTys body then
    throwAt q s!"a task cannot leave its `scope \{ }`: `{Tasks.display x}` is declared outside the scope, so the task stored in it would outlive the scope (SPEC-v3 §10.2)"
  let begin := Stmt.let p sv .u64 false (.call .u64 p "clv$scopeBegin" [])
  let fin := Stmt.expr p (.call .unit p "clv$scopeEnd" [.val (.var .u64 sv .own)])
  if t == .unit then
    pure (.block .unit [begin, .expr p body, fin] (.unit .unit))
  else
    let rv ← freshFrom "scope$r"
    pure (.block t [begin, .let p rv t false body, fin] (.var t rv .own))

/-- `spawn { body }` (SPEC-v3 §10.2): a `Task<T>` running `body` concurrently with the rest
of the innermost `scope { }`. The body is elaborated here, then lifted into
`f$taskK(captures..)` (`Tasks.captures`); the spawn is the call
`Task$T(f$taskK$spawn(scope, captures..))`, which `Flow.Coro` turns into a new task. -/
partial def elabSpawn (p : Pos) (b : Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  let f0 := (← get).f
  let some sv := f0.concScopes.head?
    | throwAt p "`spawn` is only legal directly inside a `scope { }` (SPEC-v3 §10.2)"
  modifyF fun f => { f with concScopes := [], loops := [] }
  -- the `.rodata` constants it reads in place are bound inside it, not captured
  let body ← wrapRoLets (← elabExpr b none)
  modifyF fun f => { f with concScopes := f0.concScopes, loops := f0.loops }
  let t := body.ty
  let dn ← taskData p t
  let mut isCapTy : List Ty := []
  for e in ParOutline.evE body do
    if let .use _ ty _ := e then
      if !isCapTy.contains ty && (← capInTy? ty).isSome then isCapTy := isCapTy ++ [ty]
  let isCap : Ty → Bool := fun ty => isCapTy.contains ty
  let caps ← match Tasks.captures isCap body with
    | .ok c => pure c
    | .error e => throwAt p e
  -- §10.2: a captured heap value's reference count belongs to the parent
  -- (what the functions it calls do with one is checked on the whole program, `Moves`)
  let uses := foldExpr (Moves.useV (← get).datas fun _ => none) (#[], #[]) body
  for c in caps do
    let what? := (Moves.usesOf uses c.name).findSome? fun
      | .share _ what _ => some what
      | .lend .. => none
    let some what := what? | continue
    let what := if what == "`share()`" then "`share()` of it" else what
    throwAt p s!"`{Tasks.display c.name}` is captured by this task; {what} inside the task would change its parent's reference count from another task (SPEC-v3 §10.2)"
  let mut capHeaps : List (Tasks.Capture × Bool) := []
  for c in caps do
    capHeaps := capHeaps ++ [(c, ← heapTyE c.ty)]
  let isHeap := isHeapTyElab (← get).datas
  for (c, cHeap) in capHeaps do
    if cHeap && c.mode != .own && Moves.movedByVal isHeap c.name body then
      let x := Tasks.display c.name
      let how := if c.mode == .refMut then "a `&mut` capture" else "a borrowed capture"
      throwAt p s!"cannot move `{x}` out of {how} in this task"
    if cHeap && c.mode == .refMut && !(← taskLoanOk c.ty) then
      throwAt p s!"not implemented yet: a task that changes the heap value `{Tasks.display c.name}` of its parent (a task may change a flat buffer or a record of such buffers)"
  let k := (← get).taskNext
  let base := if f0.fname.isEmpty then "task" else f0.fname
  let name := s!"{base}$task{k}"
  modify fun s => { s with taskNext := k + 1 }
  -- the body with each captured variable read through its new parameter
  let mut modes : Std.HashMap String BorrowMode := {}
  for c in caps do
    if c.mode != .own then modes := modes.insert c.name c.mode
  let body' ← match ((ParOutline.rwE body).run { info := {}, fname := name }).run { modes } with
    | .ok (e, _) => pure e
    | .error e => throw e
  let params : List Param := caps.map fun c => { pos := p, name := c.name, ty := c.ty, mode := c.mode }
  match Tasks.checkLending (← get).spawnTbl body' (RecordEnv.isHeapTy (← get).datas) with
  | .ok () => pure ()
  | .error e => throw e
  let tf : Func := { pos := p, name := name, params := params, ret := t, body := some body',
                     isSuspend := true }
  modify fun s => { s with funcs := s.funcs.push tf, funcNames := s.funcNames.insert tf.name }
  addConcExtern (name ++ "$spawn") ({ name := "scope", ty := .u64 } :: params) .u64
  modify fun s => { s with spawnTbl := s.spawnTbl ++
    [(name ++ "$spawn", (caps.filter (·.mode != .own)).map fun c => (c.name, c.excl))] }
  let args : List CallArg := caps.map fun c => match c.mode with
    | .refMut => .refMut (.var c.ty c.name c.binder)
    | .ref => .ref (.var c.ty c.name c.binder)
    | .own => .val (.var c.ty c.name .own)
  let tt := Ty.record dn
  expectTy p exp tt
  pure (.record tt dn [.call .u64 p (name ++ "$spawn") (.val (.var .u64 sv .own) :: args)])

/-- A record of one `id : U64` field standing for a scheduler object (`Task<T>`,
`ActorRef<A>`, `Channel<T>`). -/
partial def handleData (n : String) : ElabM Unit := do
  unless (← get).datas.any (·.name == n) do
    modify fun s => { s with datas := s.datas ++ [{ name := n, fields := [{ name := "id", ty := .u64 }] }] }

/-- `A(..).start()` for an `actor class A` (SPEC-v3 §10.2): an `ActorRef<A>`, the actor
running as a task of its own with that initial state. -/
partial def elabActorStart? (p : Pos) (recv : Syntax.Expr) (args : List Syntax.Arg) (exp : Option Ty) :
    ElabM (Option Expr) := do
  let .call _ a _ := recv | return none
  let some (.data dd) ← findDecl? a | return none
  unless dd.isActor do return none
  if dd.isLocked then
    throwAt p s!"`{a}` is a `locked class`: share it with `{a}(..).share()` (SPEC-v3 §10.12)"
  unless args.isEmpty do throwAt p "`start()` takes no arguments"
  unless (← get).f.inSuspend do
    throwAt p "an actor is started in a `suspend fun` (SPEC-v3 §10.2)"
  let st ← elabExpr recv (some (.record a))
  let d ← getData p a
  for f in d.fields do
    if (← heapTyE f.ty) && (taskTag f.ty).isNone then
      throwAt p s!"not implemented yet: heap values other than `Bytes`, `String` and `Buf`s of scalars in the state of an actor (`{a}.{f.name}`)"
  let rn := s!"ActorRef${a}"
  handleData rn
  modify fun s => { s with actorRefs := if (s.actorRefs.lookup rn).isSome then s.actorRefs
                                       else s.actorRefs ++ [(rn, a)] }
  addConcExtern s!"clv$start${a}" [{ name := "state", ty := .record a }] .u64
  let tt := Ty.record rn
  expectTy p exp tt
  pure (some (.record tt rn [.call .u64 p s!"clv$start${a}" [.val st]]))

/-- Shared state (`Atomic<T>` and `Locked<A>`) is forbidden in contracts, laws, loop
invariants, constants, `par for` and `par(..)` (SPEC-v3 §10.12). -/
partial def forbidSharedState (p : Pos) (what : String) : ElabM Unit := do
  let f := (← get).f
  if f.ctx != .func || f.inEnsures || f.inConstFun || f.inComptime then
    throwAt p s!"{what} is not allowed in a contract, law, loop invariant or constant (SPEC-v3 §10.12)"
  if f.loops.contains .par then
    throwAt p s!"{what} is not allowed inside `par for` or `par(..)` (SPEC-v3 §10.12)"

/-- `A(..).share()` for a `locked class A` (SPEC-v3 §10.12): a `Locked<A>`, the lock word
(0: free) and the state. Lower makes the state's heap values unique. -/
partial def elabLockedNew? (p : Pos) (recv : Syntax.Expr) (args : List Syntax.Arg) (exp : Option Ty) :
    ElabM (Option Expr) := do
  let .call _ a _ := recv | return none
  let some (.data dd) ← findDecl? a | return none
  unless dd.isLocked do return none
  forbidSharedState p s!"`{a}(..).share()`"
  unless args.isEmpty do throwAt p "`share()` takes no arguments"
  let rn ← lockedData p a
  let st ← elabExpr recv (some (.record a))
  let .record _ _ fs := st
    | throwAt p s!"a locked object is made from its state written out: `{a}(..).share()`"
  let tt := Ty.record rn
  expectTy p exp tt
  pure (some (.record tt rn (.lit .u64 0 :: fs)))

/-- `r.m(args)` on a `Locked<A>` (SPEC-v3 §10.12): `clv$locked$A$m(&r, args)`, which takes
`r`'s lock, runs member `m` against the state on this thread, makes the state's heap values
unique and releases the lock. Not a suspension point; arguments may be borrows. -/
partial def elabLockedCall? (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM (Option Expr) := do
  let st ← get
  let pr ← tryCatch (some <$> elabPlaceExpr recv) (fun _ => pure none)
  let some (pl, _) := pr | set st; return none
  let .record rn := pl.ty | set st; return none
  unless rn.startsWith "Locked$" do set st; return none
  let a := String.ofList (rn.toList.drop "Locked$".length)
  forbidSharedState p s!"calling `{a}.{m}` on a `Locked<{a}>`"
  let some (.func md) ← findDecl? s!"{a}${m}"
    | throwAt p s!"`locked class {a}` has no member `{m}`"
  let d ← getData p a
  let sg ← getSig p md
  let ps := sg.params.drop d.fields.length
  for q in ps do
    if let .record n := q.ty then
      if n.startsWith "Locked$" || n.startsWith "Atomic$" then
        throwAt p s!"a member of a locked class takes no locked object or atomic (no lock is taken inside a lock): parameter `{q.name}` of `{a}.{m}` (SPEC-v3 §10.12)"
  unless sg.ret.isScalar || sg.ret == .unit || (sg.ret matches .buf _) do
    throwAt p s!"not implemented yet: a member result of type {sg.ret} (`{a}.{m}`; a locked member returns a scalar, `Bytes` or a `Buf` of scalars)"
  if args.any (·.name.isSome) then throwAt p "a locked member takes positional arguments"
  if args.length != ps.length then
    throwAt p s!"`{a}.{m}` takes {ps.length} arguments, found {args.length}"
  let ext := s!"clv$locked${a}${m}"
  let cargs ← (ps.zip args).mapM fun (q, x) => elabCallArg ext q x
  unless (← get).funcNames.contains ext do
    let fn : Func := { name := ext, params := { name := "lk", ty := .record rn, mode := .ref } :: ps,
                       ret := sg.ret, body := none, isExtern := true,
                       -- the member's secrecy labels are its caller's too (its parameters keep theirs)
                       retLabels := sg.retLabels }
    modify fun s => { s with funcs := s.funcs.push fn, funcNames := s.funcNames.insert fn.name }
  expectTy p exp sg.ret
  modifyF fun f => { f with calls := (md.name, p) :: f.calls }
  pure (some (.call sg.ret p ext (.ref pl :: cargs)))

/-- `r.m(args)` on an `ActorRef<A>`: a message to the actor; the sender suspends until the
actor has run member `m` (SPEC-v3 §10.2). Arguments and results are moved: no borrows. -/
partial def elabActorSend? (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM (Option Expr) := do
  let .ident q n := recv | return none
  let some l ← lookupLocalAt? q n | return none
  let .record rn := l.ty | return none
  let some a := (← get).actorRefs.lookup rn | return none
  let some (.func md) ← findDecl? s!"{a}${m}"
    | throwAt p s!"`actor class {a}` has no member `{m}`"
  unless (← get).f.inSuspend do
    throwAt p s!"a message to an actor suspends the sender: only a `suspend fun` can send `{m}` (SPEC-v3 §10.2)"
  let d ← getData p a
  let sg ← getSig p md
  let ps := sg.params.drop d.fields.length
  for q in ps do
    if q.mode != .own then
      throwAt p s!"a message moves its arguments: parameter `{q.name}` of `{a}.{m}` is a borrow, which cannot be sent to an actor (SPEC-v3 §10.2)"
    unless q.ty.isScalar || (taskTag q.ty).isSome do
      throwAt p s!"not implemented yet: a message argument of type {q.ty} (`{a}.{m}`; a message carries {concCarried})"
  unless sg.ret.isScalar || (taskTag sg.ret).isSome do
    throwAt p s!"not implemented yet: a message result of type {sg.ret} (`{a}.{m}`; a message carries {concCarried})"
  if args.any (·.name.isSome) then throwAt p "a message takes positional arguments"
  if args.length != ps.length then
    throwAt p s!"`{a}.{m}` takes {ps.length} arguments, found {args.length}"
  let as ← (ps.zip args).mapM fun (q, x) => elabExpr x.value (some q.ty)
  let r ← elabExpr recv none
  let ext := s!"clv$send${a}${m}"
  addConcExtern ext ({ name := "actor", ty := .u64 } :: ps) sg.ret sg.retLabels
  expectTy p exp sg.ret
  modifyF fun f => { f with calls := (md.name, p) :: f.calls }
  pure (some (.call sg.ret p ext (.val (.field .u64 r rn "id" 0) :: as.map .val)))

/-- `Channel<T>(capacity)` (SPEC-v3 §10.2): a bounded FIFO channel of scalars. -/
partial def elabChannelNew (p : Pos) (tas : List Syntax.TypeExpr) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM Expr := do
  let [te] := tas | throwAt p "`Channel<T>(capacity)` takes one type argument"
  let t ← resolveTy te
  let some tag := taskTag t
    | throwAt p s!"not implemented yet: a channel of {t} (a channel carries {concCarried})"
  if t == .unit then throwAt p "a channel of Unit carries nothing; use a scalar"
  unless (← get).f.inSuspend do
    throwAt p "a channel is made in a `suspend fun` (SPEC-v3 §10.2)"
  let [.mk _ none ce _] := args | throwAt p "`Channel<T>(capacity)` takes the capacity"
  let c ← elabExpr ce (some .u64)
  if let some 0 ← constNat? c then throwAt ce.pos "a channel's capacity must be at least 1"
  let rn := s!"Channel${tag}"
  handleData rn
  modify fun s => { s with chanTys := if (s.chanTys.lookup rn).isSome then s.chanTys
                                     else s.chanTys ++ [(rn, t)] }
  addConcExtern "clv$channel$new" [{ name := "capacity", ty := .u64 }] .u64
  let tt := Ty.record rn
  expectTy p exp tt
  pure (.record tt rn [.call .u64 p "clv$channel$new" [.val c]])

/-- `Atomic<T>(v)` (SPEC-v3 §10.12): an atomic holding `v`, its cell a new `Buf` of one
element. -/
partial def elabAtomicNew (p : Pos) (tas : List Syntax.TypeExpr) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM Expr := do
  forbidSharedState p "`Atomic<T>(..)`"
  let [te] := tas | throwAt p "`Atomic<T>(v)` takes one type argument"
  let rn ← atomicData p (← resolveTy te)
  let some t := atomicElem? rn | throwAt p "internal: atomic type"
  let [.mk _ none ve _] := args | throwAt p "`Atomic<T>(v)` takes the initial value"
  let v ← elabExpr ve (some t)
  let tt := Ty.record rn
  expectTy p exp tt
  let tmp ← freshTemp
  let ct := Ty.buf t
  let cell := Place.var ct tmp .own
  pure (.block tt [.let p tmp ct true (.sliceOp ct p .bufZeros [] [.lit .u64 1] false),
                   .expr p (.sliceOp t p (.atomic .swap) [cell] [v] false)]
    (.record tt rn [.var ct tmp .own]))

/-- `a.load()`, `a.store(v)`, `a.swap(v)`, `a.fetchAdd(v)` (and `fetchSub`, `fetchAnd`,
`fetchOr`), `a.compareAndSwap(expected, new)` on an `Atomic<T>` (SPEC-v3 §10.12): one atomic
step each, through `&` (the cell changes in place; it is never shared). -/
partial def elabAtomicOp? (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM (Option Expr) := do
  let ops : List (String × AtomicOp × Nat) :=
    [("load", .load, 0), ("store", .swap, 1), ("swap", .swap, 1), ("fetchAdd", .add, 1),
     ("fetchSub", .sub, 1), ("fetchAnd", .and, 1), ("fetchOr", .or, 1),
     ("compareAndSwap", .cas, 2)]
  let some (_, aop, n) := ops.find? (·.1 == m) | return none
  let st ← get
  let pr ← tryCatch (some <$> elabPlaceExpr recv) (fun _ => pure none)
  let some (pl, _) := pr | set st; return none
  let .record rn := pl.ty | set st; return none
  let some t := atomicElem? rn | set st; return none
  forbidSharedState p s!"`{m}` on an `Atomic`"
  if args.length != n || args.any (·.name.isSome) then
    throwAt p s!"`{m}` on an atomic takes {n} positional argument{if n == 1 then "" else "s"}"
  let vs ← args.mapM fun a => elabExpr a.value (some t)
  let cell := Place.field (.buf t) pl rn "cell" 0
  if aop == .cas then
    expectTy p exp .bool
    return some (.sliceOp .bool p (.atomic .cas) [cell] vs false)
  let e := Expr.sliceOp t p (.atomic aop) [cell] vs false
  if m == "store" then
    expectTy p exp .unit
    return some (.block .unit [.expr p e] (.unit .unit))
  expectTy p exp t
  pure (some e)

/-- `ch.send(v)` / `ch.receive()` on a `Channel<T>`: suspend while the channel is full /
empty (SPEC-v3 §10.2). -/
partial def elabChannelOp? (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM (Option Expr) := do
  let .ident q n := recv | return none
  let some l ← lookupLocalAt? q n | return none
  let .record rn := l.ty | return none
  let some t := (← get).chanTys.lookup rn | return none
  unless (← get).f.inSuspend do
    throwAt p s!"`{m}` on a channel suspends: only a `suspend fun` can call it (SPEC-v3 §10.2)"
  let some tag := taskTag t | throwAt p "internal: channel tag"
  let r ← elabExpr recv none
  let id := Expr.field .u64 r rn "id" 0
  if m == "send" then
    let [.mk _ none ve _] := args | throwAt p "`send` takes the value"
    let v ← elabExpr ve (some t)
    addConcExtern s!"clv$chsend${tag}" [{ name := "ch", ty := .u64 }, { name := "v", ty := t }] .unit
    expectTy p exp .unit
    pure (some (.call .unit p s!"clv$chsend${tag}" [.val id, .val v]))
  else
    unless args.isEmpty do throwAt p "`receive()` takes no arguments"
    addConcExtern s!"clv$chrecv${tag}" [{ name := "ch", ty := .u64 }] t
    expectTy p exp t
    pure (some (.call t p s!"clv$chrecv${tag}" [.val id]))

/-- `t.await()` on a task (SPEC-v3 §10.2): suspends until the task has finished, then its
result (again on every later `await`). -/
partial def elabAwait? (p : Pos) (recv : Syntax.Expr) (args : List Syntax.Arg) (exp : Option Ty) :
    ElabM (Option Expr) := do
  let .ident q n := recv | return none
  let some l ← lookupLocalAt? q n | return none
  let .record dn := l.ty | return none
  let some t := (← get).taskTys.lookup dn | return none
  unless args.isEmpty do throwAt p "`await()` takes no arguments"
  unless (← get).f.inSuspend do
    throwAt p "`await()` is only available in a `suspend fun` (SPEC-v3 §10.2)"
  let some tag := taskTag t | throwAt p "internal: task tag"
  expectTy p exp t
  let r ← elabExpr recv none
  pure (some (.call t p s!"clv$await${tag}" [.val (.field .u64 r dn "id" 0)]))

-- ### Calls, records, intrinsics, methods

/-- Unsafe code is forbidden in contracts, laws, loop invariants, constants and `par`
regions (SPEC-v3 §11.4). -/
partial def forbidUnsafeCtx (p : Pos) (what : String) : ElabM Unit := do
  let f := (← get).f
  if f.ctx != .func || f.inEnsures then
    throwAt p s!"{what} is not allowed in a contract, law, loop invariant or constant (SPEC-v3 §11.4)"
  if f.loops.contains .par then
    throwAt p s!"{what} is not allowed inside `par for` or `par(..)` (SPEC-v3 §11.4)"

/-- The unsafe code of SPEC-v3 §11.4 (U1): `unsafe { .. }`, and in unsafe code `alloc(n):
(RawPtr, Perm)`, `free(p, perm)`, `load<T>(p, off, perm)`, `store<T>(p, off, v, perm)` and
`offset(p, k)` (when the program declares no function of that name). `T` is an integer type
of at most 64 bits or `RawPtr`. The token `perm` is borrowed by `load` (`&`) and `store`
(`&mut`, the full permission) and consumed by `free`. -/
partial def elabUnsafeBuiltin? (p : Pos) (f : String) (tas : Option (List Syntax.TypeExpr))
    (args : List Syntax.Arg) (exp : Option Ty) : ElabM (Option Expr) := do
  let names := ["unsafe", "alloc", "alloc$raw", "free", "load", "store", "offset"]
  unless names.contains f && (← findDecl? f).isNone do return none
  if f == "unsafe" then
    forbidUnsafeCtx p "`unsafe { .. }`"
    let [.mk _ none b@(.block ..) _] := args
      | throwAt p "`unsafe` takes a block: `unsafe { .. }`"
    let saved := (← get).f.inUnsafe
    modifyF fun st => { st with inUnsafe := true }
    let e ← elabExpr b exp
    modifyF fun st => { st with inUnsafe := saved }
    return some e
  forbidUnsafeCtx p s!"`{f}`"
  unless (← get).f.inUnsafe do
    throwAt p s!"`{f}` is an operation of unsafe code: use it in `unsafe {"{"} .. {"}"}` or an `unsafe fun` (SPEC-v3 §11.4)"
  if args.any (·.name.isSome) then throwAt p s!"`{f}` takes positional arguments"
  let vals := args.map (·.value)
  let perm (e : Syntax.Expr) (full : Bool) : ElabM Place := do
    let (pl, k) ← elabPlaceExpr e
    unless pl.ty == .record "Perm" do
      throwAt e.pos s!"`{f}` needs a permission token (`Perm`) for the memory it touches, found {pl.ty}"
    if full then
      match k with
      | some .var | some (.param .refMut) => pure ()
      | k => throwAt e.pos s!"`{f}` needs the full permission (`&mut Perm`): `{displayName pl.root}` is {describeKind k}"
    pure pl
  let elabTy : ElabM Ty := do
    let some [ta] := tas | throwAt p s!"`{f}` takes the type it reads or writes: `{f}<U64>(..)`"
    let t ← resolveTy ta
    match t with
    | .uint w | .sint w => if w.bits ≤ 64 then pure t else throwAt p s!"`{f}<{t}>`: at most 64 bits"
    | .rawPtr => pure t
    | t => throwAt p s!"`{f}<{t}>`: unsafe memory holds integers of at most 64 bits and RawPtr"
  match f, vals with
  | "alloc", [n] =>
    -- a fresh block and the full permission for it
    some <$> withTupleOk true (elabExpr (.tuple p [.call p "alloc$raw" [.mk p none n], .call p "Perm" []]) exp)
  | "alloc$raw", [n] =>
    let n' ← elabExpr n (some .u64)
    return some (.sliceOp .rawPtr p .rawAlloc [] [n'] false)
  | "free", [ptr, tok] =>
    expectTy p exp .unit
    let ptr' ← elabExpr ptr (some .rawPtr)
    -- the token is consumed: moved into a temporary that dies here
    let tok' ← elabExpr tok (some (.record "Perm"))
    let tmp ← freshTemp
    return some (.block .unit [.let p tmp tok'.ty false tok']
      (.sliceOp .unit p .rawFree [] [ptr'] false))
  | "load", [ptr, off, tok] =>
    let t ← elabTy
    expectTy p exp t
    let ptr' ← elabExpr ptr (some .rawPtr)
    let off' ← elabExpr off (some .u64)
    let pl ← perm tok false
    return some (.sliceOp t p .rawLoad [pl] [ptr', off'] false)
  | "store", [ptr, off, v, tok] =>
    let t ← elabTy
    expectTy p exp .unit
    let ptr' ← elabExpr ptr (some .rawPtr)
    let off' ← elabExpr off (some .u64)
    let v' ← elabExpr v (some t)
    let pl ← perm tok true
    return some (.sliceOp .unit p .rawStore [pl] [ptr', off', v'] false)
  | "offset", [ptr, k] =>
    expectTy p exp .rawPtr
    let ptr' ← elabExpr ptr (some .rawPtr)
    let k' ← elabExpr k (some .u64)
    return some (.sliceOp .rawPtr p .rawOffset [] [ptr', k'] false)
  | _, _ => throwAt p s!"`{f}`: wrong number of arguments (SPEC-v3 §11.4)"

partial def elabGpuLoadTile (p : Pos) (args : List Syntax.Arg) (exp : Option Ty) : ElabM Expr := do
  if args.any (·.name.isSome) then throwAt p "`gpuLoadTile` takes positional arguments"
  let [dstA, srcA, offA] := args.map (·.value)
    | throwAt p s!"`gpuLoadTile` takes 3 arguments (tile, src, offset), got {args.length}"
  expectTy p exp .unit
  let (dstPl, dstKind) ← elabPlaceExpr dstA
  let isMut := match dstKind with
    | some .var | some (.param .refMut) => true
    | _ => false
  unless isMut do
    throwAt dstA.pos "`gpuLoadTile`: destination tile must be mutable (`var` or `&mut`)"
  let .array elemTy n := dstPl.ty
    | throwAt dstA.pos s!"`gpuLoadTile`: destination must be a fixed-size `Array<T, N>`, found {dstPl.ty}"
  unless n > 0 do
    throwAt dstA.pos "`gpuLoadTile`: destination array must be non-empty"
  let zeroE : Expr ← match elemTy with
    | .uint _ | .sint _ => pure (.lit elemTy 0)
    | .float w false => pure (.prim elemTy (.float (.fromBits (Prim.wOf w))) [.lit (.uint w) 0])
    | .float w true =>
      let f0 : Expr := .prim (.float w false) (.float (.fromBits (Prim.wOf w))) [.lit (.uint w) 0]
      pure (.prim elemTy (.float (.relabel (Prim.wOf w))) [f0])
    | .bool => pure (.boolLit .bool false)
    | _ => throwAt dstA.pos s!"`gpuLoadTile`: tile element type must be a scalar or float, found {elemTy}"
  let (srcPl, _) ← elabPlaceExpr srcA
  let (srcElem, srcLenE) : Ty × Expr ← match srcPl.ty with
    | .slice et => pure (et, .sliceOp .u64 p .len [srcPl] [] false)
    | .array et m => pure (et, .lit .u64 m)
    | t => throwAt srcA.pos s!"`gpuLoadTile`: source must be a `Slice<T>` or `Array<T, M>`, found {t}"
  unless srcElem == elemTy do
    throwAt srcA.pos s!"`gpuLoadTile`: element type mismatch between destination `{elemTy}` and source `{srcElem}`"
  let offE ← elabExpr offA (some .u64)
  -- Keep the tile-load loop rolled so GPU backends can recognize and promote it to `__shared__`.
  modify fun s => { s with extraLoopHints := s.extraLoopHints ++ [(p, false)] }
  let offVar ← freshFrom "tile$off"
  let lenVar ← freshFrom "tile$len"
  let availVar ← freshFrom "tile$avail"
  let kVar ← freshFrom "clv$gpu_tile"
  let offRef : Expr := .var .u64 offVar .own
  let lenRef : Expr := .var .u64 lenVar .own
  let availRef : Expr := .var .u64 availVar .own
  let kRef : Expr := .var .u64 kVar .own
  let availInit : Expr :=
    .ite .u64 (.binary .bool p .ult offRef lenRef)
      (.binary .u64 p .subWrap lenRef offRef)
      (.lit .u64 0)
  let siExpr : Expr := .binary .u64 p .addWrap offRef kRef
  let srcLoad : Expr := .ofPlace elemTy (.index elemTy p srcPl siExpr true)
  let valExpr : Expr := .ite elemTy (.binary .bool p .ult kRef availRef) srcLoad zeroE
  let assignStmt : Stmt := .assign p (.index elemTy p dstPl kRef true) valExpr
  let loopStmt : Stmt := .forRange p kVar .w64 (.lit .u64 0) (.lit .u64 n) [assignStmt]
  pure (.block .unit [
    .let p offVar .u64 false offE,
    .let p lenVar .u64 false srcLenE,
    .let p availVar .u64 false availInit,
    loopStmt
  ] (.unit .unit))

partial def elabCall (p : Pos) (f : String) (args : List Syntax.Arg) (exp : Option Ty) :
    ElabM Expr := do
  let l? ← lookupLocalAt? p f
  if l?.isNone && !(← get).aliasSrc.contains (p, f) then
    if let some b := (← get).f.fnParams.lookup f then return ← elabFnParamCall p f b args exp
  if let some l := l? then
    if (← fnSig? l.ty).isSome then return ← elabStoredCall p (.ident p f) l.ty args exp
    throwAt p s!"`{displayName l.uname}` is a variable, not a function"
  if f == "old" && (← findDecl? f).isNone then
    -- `old(p)`: the value a `&mut` parameter had at entry (only in `ensures`, v1 §6.1)
    unless (← get).f.inEnsures do throwAt p "`old(..)` is only available inside `ensures`"
    let (pl, _) ← elabOld p args
    if pl.ty.isSlice then throwAt p sliceMsg
    expectTy p exp pl.ty
    return placeExpr pl
  if f == "String" && (← findDecl? f).isNone then
    return ← elabStrOfBytes p args exp false
  -- `targetOs()` / `targetArch()`: the build's target, a literal (`Platform`)
  if let some bs ← targetQuery? (.call p f args) then
    expectTy p exp .str
    return .sliceOp .str p (.bufLit bs) [] [] false
  if (f == "targetOs" || f == "targetArch") && !args.isEmpty && (← findDecl? f).isNone then
    throwAt p s!"`{f}()` takes no arguments"
  if f == "Bytes" && (← findDecl? f).isNone then
    -- `Bytes()`: empty, no allocation (SPEC-v3 §2.2)
    unless args.isEmpty do
      throwAt p "`Bytes()` takes no arguments; use `Bytes.zeros(n)` or `Bytes.withCapacity(n)`"
    expectTy p exp (.buf .u8)
    return .sliceOp (.buf .u8) p .bufNew [] [] false
  if f == "Buf" && (← findDecl? f).isNone then
    -- `Buf()` with an expected type `Buf<T>` (SPEC-v3 §3.3)
    unless args.isEmpty do
      throwAt p "`Buf()` takes no arguments; use `Buf<T>.zeros(n)` or `Buf<T>.withCapacity(n)`"
    match exp with
    | some (.buf et) =>
      return .sliceOp (.buf et) p .bufNew [] [] false
    | some t =>
      throwAt p s!"type mismatch: expected {t}, found `Buf()`"
    | none =>
      throwAt p "cannot infer element type of `Buf()`: add a type annotation (e.g. `val b: Buf<U8> = Buf()`) or write `Buf<T>()`"
  if f == "par" && (← findDecl? f).isNone then return ← elabParLet p args exp
  if f == "gpuLoadTile" && (← findDecl? f).isNone then return ← elabGpuLoadTile p args exp
  if let some e ← elabUnsafeBuiltin? p f none args exp then return e
  if (f == "scope" || f == "spawn") && (← findDecl? f).isNone then
    match args with
    | [.mk _ none b@(.block ..) _] =>
      return ← (if f == "scope" then elabScope p b exp else elabSpawn p b exp)
    | _ => throwAt p s!"`{f}` takes a block: `{f} {"{"} .. {"}"}`"
  if (f == "clvWaitRead" || f == "clvWaitWrite" || f == "clvWaitTimer") && (← findDecl? f).isNone then
    unless (← get).f.inSuspend do
      throwAt p s!"`{f}` is only available in a `suspend fun` (SPEC-v3 §10.2)"
    let [a] := args | throwAt p s!"`{f}` takes one `U64` argument"
    if a.name.isSome then throwAt p s!"`{f}` takes a positional argument"
    let e ← elabExpr a.value (some .u64)
    expectTy p exp .unit
    let ext := if f == "clvWaitRead" then "clv$io$waitRead"
      else if f == "clvWaitWrite" then "clv$io$waitWrite"
      else "clv$timer$wait"
    addConcExtern ext [{ name := "arg", ty := .u64 }] .unit
    return .call .unit p ext [.val e]
  -- `clvWaitReadUntil(fd, deadline, poll)`: one suspension until `fd` is readable or the
  -- monotonic `deadline` (ns) passes; a runtime without combined waits sleeps until `poll`
  if f == "clvWaitReadUntil" && (← findDecl? f).isNone then
    unless (← get).f.inSuspend do
      throwAt p s!"`{f}` is only available in a `suspend fun` (SPEC-v3 §10.2)"
    let [a, b, c] := args | throwAt p s!"`{f}` takes three `U64` arguments"
    if args.any (·.name.isSome) then throwAt p s!"`{f}` takes positional arguments"
    let ea ← elabExpr a.value (some .u64)
    let eb ← elabExpr b.value (some .u64)
    let ec ← elabExpr c.value (some .u64)
    expectTy p exp .unit
    let ext := "clv$io$waitReadUntil"
    addConcExtern ext [{ name := "fd", ty := .u64 }, { name := "deadline", ty := .u64 },
      { name := "poll", ty := .u64 }] .unit
    return .call .unit p ext [.val ea, .val eb, .val ec]
  if let some op := Intrinsic.ofName? f then return ← elabIntrinsic p op args exp
  if Prim.names.contains f then
    if args.any (·.name.isSome) then throwAt p s!"`{f}` takes positional arguments"
    return ← elabPrim p f .call (args.map (·.value)) exp s!"`{f}`"
  if (f == "Some" || f == "Ok" || f == "Err") && (← findDecl? f).isNone then
    return ← elabBuiltinCons p f args exp
  match ← findDecl? f with
  | some (.func d) => elabFunCall p d args exp
  | some (.data d) => elabRecordCons p d.name args exp
  | some (.enum d) => throwAt p s!"`{d.name}` is an enum; construct one of its variants: `{d.name}.V(..)`"
  | some (.const _) => throwAt p s!"constant `{f}` is not a function"
  | some (.law _) => throwAt p s!"law `{f}` cannot be called"
  | some _ => throwAt p s!"`{f}` cannot be called"
  | none =>
    if (← get).f.poisoned.contains f then throw Diag.poison
    if let some e ← elabThisMethod? p f args exp then return e
    if let some msg ← hiddenErr? p f then throwAt p msg
    if (convTarget? f).isSome || f == "toF32" || f == "toF64" then
      throwAt p s!"`{f}` is a method: write `x.{f}()`"
    else throwAt p (Diag.withHelp? s!"unknown function `{f}`" (← funHelp f (← thisMethodCandidates)))

/-- Does trait `trName`'s method `m` take a `this` receiver? Excludes static trait methods
and associated constants. -/
partial def traitHasRecv (trName m : String) : ElabM Bool := do
  match ← findDecl? s!"{trName}.{m}" with
  | some (.func fd) => pure (fd.params.head?.any (·.name == "this"))
  | _ => pure false

/-- Collect method names of the current receiver `this` for `did you mean` suggestions. -/
partial def thisMethodCandidates : ElabM (List String) := do
  let some l ← lookupLocal? "this" | return []
  let t := match (← get).f.narrow.lookup l.uname, l.ty.option? with
    | some .unwrapped, some inner => inner
    | _, _ => l.ty
  let mt := if t == .slice .u8 then .buf .u8 else t
  let mut out : List String := []
  if let some rn := tyHead? mt then
    let isAct ← match ← findDecl? rn with
      | some (.data dd) => pure dd.isActor
      | _ => pure false
    unless isAct do
      let pre := rn ++ "$"
      let bpre := if rn == "Bytes" then some "Buf$" else none
      for d in (← get).decls do
        if let .func fd := d then
          if fd.params.head?.any (·.name == "this") then
            if fd.name.startsWith pre then
              out := out ++ [String.ofList (fd.name.toList.drop pre.length)]
            else if let some bp := bpre then
              if fd.name.startsWith bp then
                out := out ++ [String.ofList (fd.name.toList.drop bp.length)]
  for tr in (← get).traits do
    let st ← get
    let ok ← tryCatch (implements mt tr.name) (fun _ => pure false)
    set st
    if ok then
      for (m, _) in tr.methods do
        if ← traitHasRecv tr.name m then
          out := out ++ [m]
  pure out

/-- Fallback for unqualified `m(args)` inside a method or receiver lambda when `m` is not
a local or top-level declaration: resolve as `this.m(args)` if `this` has such a method. -/
partial def elabThisMethod? (p : Pos) (m : String) (args : List Syntax.Arg) (exp : Option Ty) :
    ElabM (Option Expr) := do
  let some l ← lookupLocal? "this" | return none
  if m.endsWith "$" then return none
  let (recv, t) : Syntax.Expr × Ty ←
    if let (some .unwrapped, some inner) := ((← get).f.narrow.lookup l.uname, l.ty.option?) then
      if ← heapTyE inner then pure (.field p (.ident p "this") "$some", inner)
      else pure (.ident p "this", inner)
    else pure (.ident p "this", l.ty)
  if m == "len" && (t.isBuf || t == .str || t.isSlice || (t matches .array ..)) then
    unless args.isEmpty do throwAt p "`len` takes no arguments"
    return some (← elabExpr (.field p recv "len") exp)
  let st ← get
  tryCatch (do
      if let some e ← tryCatch (elabUserMethod? p recv m args exp) fun e => do
          if (e.splitOn s!".{m}` has no receiver: call it as ").length > 1 then
            set st; elabExtMethod? p recv m args exp
          else throw e then
        return some e
      some <$> elabBuiltinMethod p recv m args exp (some t))
    fun e => do
      if isNotThisMethodErr p m e then set st; return none
      throw e

partial def elabFunCall (p : Pos) (d : Syntax.FunDecl) (args : List Syntax.Arg)
    (exp : Option Ty) (tyArgs : Option (List Syntax.TypeExpr) := none) : ElabM Expr := do
  if d.isUnsafe then
    forbidUnsafeCtx p s!"`unsafe fun {d.name}`"
  if d.isUnsafe && !(← get).f.inUnsafe then
    throwAt p s!"`{d.name}` is an `unsafe fun`: call it from unsafe code (`unsafe {"{"} .. {"}"}` or another `unsafe fun`, SPEC-v3 §11.4)"
  if d.capPrivate && (← get).f.capMember != d.capOf then
    let c := d.capOf.getD ""
    throwAt p s!"`{d.name.drop (c.length + 1)}` is a private member of `cap class {c}`: only the members of `{c}` call it (SPEC-v3 §4.4)"
  -- SPEC-v3 §7.3: a constant initializer may call any logic function (its callees are
  -- checked when it is evaluated, `evalAtCompileTime`); comptime functions only there
  if (← get).f.ctx == .constInit then
    if let some why := Comptime.notCallable d then throwAt p why
  if d.isComptime && (← get).f.ctx != .constInit && !(← get).f.inComptime then
    throwAt p s!"`{d.name}` is a `comptime fun`: only constant initializers, array sizes, module arguments and other comptime functions can call it"
  -- SPEC-v3 §16.9.3: a `const fun` may call any function compile-time code may call (the
  -- logic fragment without capabilities), not only other `const fun`s
  if (← get).f.inConstFun then
    if let some why := Comptime.notCallable d then
      throwAt p s!"a `const fun` may be evaluated at compile time, so it cannot call `{d.name}`: {why}"
  if isTemplate d then return ← elabTemplateCall p d args exp tyArgs
  let sg ← getSig p d
  recordIx { pos := p, defPos := some d.pos, what := "fun", name := d.name }
  modifyF fun f => { f with calls := (d.name, p) :: f.calls }
  if !sg.tparams.isEmpty then return ← elabGenericCall p d sg args exp tyArgs
  if tyArgs.isSome then
    throwAt p s!"`{d.name}` is not a generic function; it takes no type arguments"

  let names := sg.params.map (·.name)
  let lastIsFn ← match sg.params.getLast? with
    | some prm => pure (← fnSig? prm.ty).isSome
    | none => pure false
  let order ← matchArgs p s!"`{d.name}`" names args (d.params.map (·.default.isSome)) lastIsFn
  if order.length < names.length then
    -- some arguments are left out: their defaults (SPEC-v3 §1.2)
    let (lets, cargs) ← elabWithDefaults d.name sg.params (d.params.map (·.default)) order args
    let call ← withOverlapChecks sg.ret p d.name cargs
    expectTy p exp sg.ret
    return .block sg.ret lets call
  let r ← if order == List.range order.length then
      let cargs ← (sg.params.zip args).mapM fun (prm, a) => elabCallArg d.name prm a
      withOverlapChecks sg.ret p d.name cargs
    else
      if sg.params.any (·.mode != .own) then
        throwAt p s!"named arguments of `{d.name}` must be given in parameter order because it has borrowed (`&`/`&mut`) parameters"
      -- evaluate in source order into temporaries, then call in parameter order
      let mut lets : List Stmt := []
      let mut tmps : List (Nat × Expr) := []
      for (k, a) in order.zip args do
        let prm := sg.params.getD k default
        let e ← elabExpr a.value (some prm.ty)
        let n ← freshTemp
        setRangeOf n e
        lets := lets ++ [.let a.pos n prm.ty false e]
        tmps := tmps ++ [(k, .var prm.ty n .own)]
      let cargs := (List.range names.length).map fun k => CallArg.val ((tmps.lookup k).getD default)
      pure (Expr.block sg.ret lets (.call sg.ret p d.name cargs))
  expectTy p exp sg.ret
  pure r

/-- The parameters of template `d` (with its type parameters in scope): each a value
parameter, or a function-typed one with its type (SPEC-v3 §3.5). -/
partial def tplParams (d : Syntax.FunDecl) :
    ElabM (List (Syntax.Param × Option Param × Option FnBind)) := do
  d.params.mapM fun q => do
    match q.ty with
    | .fn _ ps r once hasRecv =>
      if q.mode != .own then
        let sig := if hasRecv then "(&mut T).(..) -> R" else "(..) -> R"
        throwAt q.pos s!"function parameter `{q.name}` is written `{q.name}: {sig}` (it is neither copied nor borrowed)"
      if q.default.isSome then
        throwAt q.pos s!"function parameter `{q.name}` cannot have a default value"
      -- `Secret<..>` in a function type: the lambda's parameters and result carry the labels,
      -- so the secrecy checker checks its body and its callers (SPEC-v1 §9.2)
      let ps' ← ps.mapM fun (m, te) => do
        let mode : BorrowMode := match m with | .own => .own | .ref => .ref | .refMut => .refMut
        let (t, l) ← resolveTyAt (if mode == .own then .paramOwn false else .paramRef false) te
        pure ((mode, t), l)
      let (rt, rl) ← resolveTyAt (.result false) r
      pure (q, none, some { params := ps'.map (·.1), ret := rt, once, labels := ps'.map (·.2),
                            retLabels := rl, hasRecv })
    | _ =>
      match ← resolveParams [q] with
      | [prm] => pure (q, some prm, none)
      | _ => throwAt q.pos "internal error: template parameter"

/-- The check of a template's body at its definition (SPEC-v3 §3.5): elaborated once with its
function parameters standing for no function, then forgotten (each call site makes a copy).
`once` parameters are used at most once on every path, never in a loop or a lambda. -/
partial def checkTemplate (d : Syntax.FunDecl) : ElabM Unit := do
  -- `@hw` is accepted: only the intrinsic prelude can write it (`Driver.finishParse`), and
  -- each copy is the intrinsic at one call site (the GPU warp reductions, Prim/GpuHw.lean)
  if d.isExport || d.isExtern || d.isConst || d.native.isSome || d.isInline || d.isSuspend ||
      d.isKernel || d.isComptime || d.isMacro || d.isOperator || d.isPartial then
    throwAt d.pos s!"`{d.name}` takes a function, so it is a template (SPEC-v3 §3.5): only its copies at the call sites exist, and it cannot be `export`, `extern`, `const`, `inline`, `partial`, `suspend`, `kernel`, `comptime`, a macro or an operator"
  if d.ret.isNone then
    if let .expr _ := d.body then
      throwAt d.pos s!"template `{d.name}`: declare its result type (`fun {d.name}(..): T = ..`)"
  let saved ← get
  let ps ← withTvars (d.tparams.map (·.2)) (bounds := d.bounds) (tplParams d)
  let stmts : List Syntax.Stmt := match d.body with
    | .expr e => [.expr e.pos e]
    | .block _ ss => ss
    | .none => []
  for (q, _, b?) in ps do
    if b?.any (·.once) then
      match onceS q.name stmts with
      | .ok n =>
        if n > 1 then
          throwAt q.pos s!"the `once` function parameter `{q.name}` may be used {n} times on one path of `{d.name}`; a `once` function is called or passed on at most once (SPEC-v3 §3.5)"
      | .error (p, m) => throwAt p m
  let binds := ps.filterMap fun (q, _, b?) => b?.map (q.name, ·)
  let once := ps.any fun (_, _, b?) => b?.any (·.once)
  modify fun s => { s with tplCtx := some { binds, tvars := d.tparams.map (·.2), bounds := d.bounds,
                                            checkOnly := true, name := d.name },
                           tplBusy := if once then d.name :: s.tplBusy else s.tplBusy }
  elabFunc { d with params := ps.filterMap fun (q, prm?, _) => prm?.map fun _ => q }
  set saved

/-- A call of template `d` (SPEC-v3 §3.5): the value arguments as for a generic call
(§3.3), then each function argument, a lambda (made into a function of its own, its captures
first) or a function parameter passed on; the call is a call of the copy of `d` for these
type arguments and these functions, made once (`tplMemo`), whose parameters are the value
parameters and then every capture. -/
partial def elabTemplateCall (p : Pos) (d : Syntax.FunDecl) (args : List Syntax.Arg)
    (exp : Option Ty) (tyArgs : Option (List Syntax.TypeExpr)) : ElabM Expr := do
  if (← get).f.ctx == .constInit then
    throwAt p s!"not implemented yet: a template (`{d.name}`) in a constant initializer"
  let vars := d.tparams.map (·.2)
  let ps ← withTvars vars (bounds := d.bounds) (tplParams d)
  let ret ← withTvars vars (bounds := d.bounds) do
    match d.ret with
    | some t => pure (← resolveTyAt (.result false) t).1
    | none => pure Ty.unit
  let mut σ : List (String × Ty) := []
  if let some tas := tyArgs then
    if vars.isEmpty then throwAt p s!"`{d.name}` is not a generic function; it takes no type arguments"
    if tas.length != vars.length then
      throwAt p s!"`{d.name}` takes {vars.length} type argument(s), found {tas.length}"
    for (v, te) in vars.zip tas do
      let t ← resolveTy te
      checkTyArg te.pos d.name v t
      σ := σ ++ [(v, t)]
  let optional := ps.map fun (q, prm?, _) => prm?.isSome && q.default.isSome
  let lastIsFn ← match ps.getLast? with
    | some (_, _, some _) => pure true
    | some (_, some prm, none) => pure (← fnSig? prm.ty).isSome
    | _ => pure false
  let order ← matchArgs p s!"`{d.name}`" (ps.map (·.1.name)) args optional lastIsFn
  let valOrder := order.filter fun k => (ps.getD k default).2.1.isSome
  if !isStrictlyIncreasing valOrder && ps.any fun (_, prm?, _) => prm?.any (·.mode != .own) then
    throwAt p s!"named arguments of `{d.name}` must be given in parameter order because it has borrowed (`&`/`&mut`) parameters"
  let closed (t : Ty) (σ : List (String × Ty)) : Bool :=
    (Ty.tvarsOf t).all fun v => !vars.contains v || (σ.lookup v).isSome
  let mut cargs : Array (Option CallArg) := Array.replicate ps.length none
  let mut fnArgs : Array (Option Syntax.Arg) := Array.replicate ps.length none
  let mut deferred : List (Nat × Syntax.Arg) := []
  for (k, a) in order.zip args do
    let (_, prm?, b?) := ps.getD k default
    if b?.isSome then
      fnArgs := fnArgs.set! k (some a)
      continue
    let some prm := prm? | continue
    if !closed prm.ty σ && prm.mode == .own && needsContext a.value then
      deferred := deferred ++ [(k, a)]
      continue
    let (c, σ') ← elabGenericArg d.name vars σ prm a
    σ := σ'
    cargs := cargs.set! k (some c)
  if let some e := exp then
    if let some σ' := Mono.matchTy vars σ ret e then σ := σ'
  for (k, a) in deferred do
    let (_, prm?, _) := ps.getD k default
    let some prm := prm? | continue
    unless closed prm.ty σ do
      throwAt a.value.pos s!"cannot infer the type of this argument of `{d.name}` (parameter `{prm.name}`): add a suffix (e.g. `5u64`) or write {d.name}<{", ".intercalate vars}>(..)"
    let (c, σ') ← elabGenericArg d.name vars σ prm a
    σ := σ'
    cargs := cargs.set! k (some c)
  -- omitted value defaults and out-of-order value arguments (SPEC-v3 §1.2, §3.5)
  let mut dlets : List Stmt := []
  if order.length < ps.length || !isStrictlyIncreasing valOrder then
    let written := (order.zip args).filterMap fun (k, a) =>
      (cargs.getD k none).map fun c => (k, a.pos, c)
    let (glets, given) ← settleArgs p d.name written
    dlets := glets
    let mut finalVals : Array (Option CallArg) := Array.replicate ps.length none
    for ((q, prm?, _), k) in ps.zipIdx do
      let some prm := prm? | continue
      match given.lookup k with
      | some c => finalVals := finalVals.set! k (some c)
      | none =>
        let some dflt := q.default
          | throwAt p s!"internal error: no default for `{prm.name}` of `{d.name}`"
        let binds : List (String × Local) := (List.range k).filterMap fun j =>
          match ps.getD j default, finalVals.getD j none with
          | (_, some qprm, _), some (.val (.var t u .own)) =>
            some (qprm.name, { uname := u, ty := t, kind := .val })
          | _, _ => none
        let saved := (← get).f
        modifyF fun f => { f with scopes := [binds], narrow := [] }
        let e ← elabExpr dflt (if closed prm.ty σ then some (prm.ty.subst σ) else none)
        modifyF fun f => { f with scopes := saved.scopes, narrow := saved.narrow }
        match Mono.matchTy vars σ prm.ty e.ty with
        | some σ' => σ := σ'
        | none => throwAt dflt.pos s!"type mismatch: the default of `{prm.name}` of `{d.name}` has type {e.ty}, expected {prm.ty.subst σ}"
        let n ← freshTemp
        setRangeOf n e
        dlets := dlets ++ [.let dflt.pos n e.ty false e]
        finalVals := finalVals.set! k (some (.val (.var e.ty n .own)))
    cargs := finalVals
  for v in vars do
    match σ.lookup v with
    | some t =>
      checkTyArg p d.name v t
      for tr in (d.bounds.lookup v).getD [] do
        unless ← implements t tr do
          throwAt p s!"{t} does not implement trait `{tr}` (needed by `{v}: {tr}` of `{d.name}`)"
    | none => throwAt p s!"cannot infer {v} in {d.name}: write {d.name}<{", ".intercalate vars}>(..)"
  -- the function arguments
  let mut binds : List (String × FnBind) := []
  for ((q, _, b?), k) in ps.zipIdx do
    let some b := b? | continue
    let some a := fnArgs.getD k none
      | throwAt p s!"internal error: missing function argument `{q.name}` of `{d.name}`"
    let want : FnBind := { b with params := b.params.map (fun (m, t) => (m, t.subst σ)),
                                  ret := b.ret.subst σ }
    binds := binds ++ [(q.name, ← elabFnArg d.name q.name want a)]
  -- a variable one lambda assigns is captured `&mut` (SPEC-v3 §3.5): another lambda of the call
  -- that reads a scalar holds a copy made at the call, which would miss the assignments (a
  -- borrowed capture of it is refused by `Ownership`)
  for (g, b) in binds do
    for (n, _, m, _) in b.caps do
      if m == .refMut then
        for (g', b') in binds do
          if g' != g && b'.caps.any (fun (n', _, m', _) => n' == n && m' == .own) then
            throwAt p s!"`{Tasks.display n}` is changed by the function argument `{g}` of `{d.name}` and read by `{g'}` in the same call: a variable a lambda assigns is captured `&mut`, so no other argument may use it (SPEC-v3 §3.5)"
  let ret' := ret.subst σ
  let valArgs := cargs.toList.filterMap id
  expectTy p exp ret'
  let once := ps.any fun (_, _, b?) => b?.any (·.once)
  -- checking a template that passes its function parameter on: there is no copy to call
  if binds.any (·.2.target.isNone) then
    if once && (← get).tplBusy.contains d.name then
      throwAt p s!"template `{d.name}` has a `once` function parameter, so it cannot be recursive (SPEC-v3 §3.5)"
    let call := Expr.call ret' p ("$tpl$" ++ d.name) valArgs
    return if dlets.isEmpty then call else .block ret' dlets call
  let tvs := (← get).tvars
  let tbs := (← get).tbounds
  let key := s!"{d.name}|{vars.map fun v => toString ((σ.lookup v).getD .unit)}|{binds.map (·.2.target)}|{tvs}"
  let copy ← match (← get).tplMemo.lookup key with
    | some c =>
      if once then
        throwAt p s!"template `{d.name}` has a `once` function parameter, so it cannot be recursive (SPEC-v3 §3.5)"
      pure c
    | none => do
      if once && (← get).tplBusy.contains d.name then
        throwAt p s!"template `{d.name}` has a `once` function parameter, so it cannot be recursive (SPEC-v3 §3.5)"
      let k := (← get).tplNext
      let c := s!"{d.name}$tpl{k}"
      modify fun s => { s with tplNext := k + 1, tplMemo := (key, c) :: s.tplMemo }
      let mut extra : List Param := []
      let mut cbinds : List (String × FnBind) := []
      for (fnm, b) in binds do
        let mut caps : List (String × Ty × BorrowMode × BorrowMode) := []
        for ((_, ct, cm, _), k) in b.caps.zipIdx do
          let pn := s!"{fnm}${extra.length}"
          extra := extra ++ [{ pos := p, name := pn, ty := ct, mode := cm,
                               labels := (b.capLabels[k]?).getD .pub }]
          caps := caps ++ [(pn, ct, cm, cm)]
        cbinds := cbinds ++ [(fnm, { b with caps })]
      modify fun s => { s with
        tplBusy := if once then d.name :: s.tplBusy else s.tplBusy
        tplCtx := some { extra, binds := cbinds, tsubst := σ, tvars := tvs, bounds := tbs, name := c } }
      let valueParams := ps.filterMap fun (q, prm?, _) => prm?.map fun _ => q
      elabFunc { d with name := c, params := valueParams, tparams := [], bounds := [],
                        isInline := d.isInline || d.name.startsWith "Mmio$withWindow" }
      modify fun s => { s with tplBusy := s.tplBusy.erase d.name }
      pure c
  let callee ← if tvs.isEmpty then pure copy else do
    let inst := Mono.instName copy (tvs.map .tvar)
    modify fun s => { s with instances := if s.instances.any (·.1 == inst) then s.instances
      else s.instances ++ [(inst, copy, tvs.map .tvar)] }
    pure inst
  recordIx { pos := p, defPos := some d.pos, what := "fun", name := d.name }
  let capArgs := binds.flatMap fun (_, b) => b.caps.map capArg
  let call ← withOverlapChecks ret' p callee (valArgs ++ capArgs)
  pure (if dlets.isEmpty then call else .block ret' dlets call)

/-- A capture passed to a lambda's function: `&mut x`, `&x` or `x`. -/
partial def capArg : String × Ty × BorrowMode × BorrowMode → CallArg
  | (n, t, .refMut, binder) => .refMut (.var t n binder)
  | (n, t, .ref, binder) => .ref (.var t n binder)
  | (n, t, .own, binder) => .val (.var t n binder)

/-- The argument of the function parameter `pname` of template `tname`: a lambda, or a
function parameter of the template copy being elaborated, passed on (SPEC-v3 §3.5). -/
partial def elabFnArg (tname pname : String) (want : FnBind) (a : Syntax.Arg) :
    ElabM FnBind := do
  let wantS := fnTyStr want.params want.ret want.once want.hasRecv
  match a.value with
  | .ident q n =>
    let st ← get
    match if st.aliasSrc.contains (q, n) then none else st.f.fnParams.lookup n with
    | some b =>
      if b.params != want.params || b.ret != want.ret then
        throwAt q s!"type mismatch: `{n}` is a function {fnTyStr b.params b.ret b.once b.hasRecv}; parameter `{pname}` of `{tname}` expects {wantS}"
      let pubs (k : Nat) (ls : List Labels) : List Labels := ls ++ List.replicate (k - ls.length) .pub
      if pubs b.params.length b.labels != pubs want.params.length want.labels || b.retLabels != want.retLabels then
        throwAt q s!"type mismatch: `{n}` and parameter `{pname}` of `{tname}` differ in which of their parameters and results are `Secret` (SPEC-v1 §9)"
      if b.once && !want.once then
        throwAt q s!"`{n}` is a `once` function parameter: it may be passed on only to a `once` parameter, and `{pname}` of `{tname}` is not (SPEC-v3 §3.5)"
      pure { b with once := want.once, hasRecv := want.hasRecv }
    | none =>
      -- a stored function (SPEC-v3 §3.5 P6): the copy calls its `apply` with `&f` first
      if let some l ← lookupLocalAt? q n then
        if let some (fnN, sps, r) ← fnSig? l.ty then
          if sps != want.params || r != want.ret then
            throwAt q s!"type mismatch: `{n}` is a function {fnTyStr sps r false}; parameter `{pname}` of `{tname}` expects {wantS}"
          if want.labels.any (· != .pub) || want.retLabels != .pub then
            throwAt q s!"type mismatch: `{n}` and parameter `{pname}` of `{tname}` differ in which of their parameters and results are `Secret` (SPEC-v1 §9)"
          return { want with target := some (fnApplyName fnN), caps := [(l.uname, l.ty, .ref, l.mode)] }
      throwAt q s!"argument `{pname}` of `{tname}` is a function {wantS}: pass a lambda `{"{"} x -> .. {"}"}` or a function parameter"
  | .lambda lp ps body => elabLambda lp ps body want
  | .block lp ss => elabLambda lp none ss want
  | v => throwAt v.pos s!"argument `{pname}` of `{tname}` is a function {wantS}: pass a lambda `{"{"} x -> .. {"}"}` or a function parameter"

/-- A lambda for a function parameter of type `want` (SPEC-v3 §3.5): its body is elaborated
where it is written, with its parameters bound; the variables of the enclosing function it
uses are its captures (a read scalar by value, any other read by `&`, an assigned one by
`&mut`); it becomes the function `outer$lam<k>(captures.., params..)`, the `k`-th lambda of
`outer`. -/
partial def elabLambda (lp : Pos) (ps? : Option (List (Pos × String))) (body : List Syntax.Stmt)
    (want : FnBind) (stored : Option String := none) : ElabM FnBind := do
  let wantS := fnTyStr want.params want.ret want.once want.hasRecv
  let names ← if want.hasRecv then
    let explicit := want.params.length - 1
    match ps? with
    | some ps =>
      if let some (tp, _) := ps.find? (·.2 == "this") then
        throwAt tp "cannot name a lambda parameter `this`: `this` is already bound to the receiver"
      unless ps.length == explicit do
        throwAt lp s!"this lambda takes {ps.length} parameter(s), but a receiver function {wantS} takes {explicit} (besides `this`)"
      pure ((lp, "this") :: ps)
    | none => match explicit with
      | 0 => pure [(lp, "this")]
      | 1 => pure [(lp, "this"), (lp, "it")]
      | n => throwAt lp s!"a lambda for a receiver function {wantS} names its {n} parameters: `{"{"} a, b -> .. {"}"}`"
  else
    match ps? with
    | some ps =>
      unless ps.length == want.params.length do
        throwAt lp s!"this lambda takes {ps.length} parameter(s), but a function {wantS} takes {want.params.length}"
      pure ps
    | none => match want.params.length with
      | 0 => pure []
      | 1 => pure [(lp, "it")]
      | n => throwAt lp s!"a lambda for a function {wantS} names its {n} parameters: `{"{"} a, b -> .. {"}"}`"
  let f0 := (← get).f
  pushScope
  let mut locals : List (String × Ty × BorrowMode) := []
  let mut lamParamLabels : List (String × Labels) := []
  for (((np, n), (m, t)), k) in (names.zip want.params).zipIdx do
    let l ← bindLocal np n t (.param m)
    locals := locals ++ [(l.uname, t, m)]
    lamParamLabels := lamParamLabels ++ [(l.uname, (want.labels[k]?).getD .pub)]
  modifyF fun f => { f with
    inLambda := true, loops := [], concScopes := [],
    paramLabels := lamParamLabels ++ f0.paramLabels }
  let e ← if want.ret == .unit then do
      let b ← elabBlock lp body none
      pure (if b.ty == .unit then b else Expr.block .unit [.expr lp b] (.unit .unit))
    else elabBlock lp body (some want.ret)
  -- the `.rodata` constants it reads in place are bound inside it, not captured
  let e ← wrapRoLets e
  let lamBindLabels := (← get).f.bindLabels.drop f0.bindLabels.length
  modifyF fun f => { f with
    inLambda := f0.inLambda, loops := f0.loops, concScopes := f0.concScopes,
    paramLabels := f0.paramLabels, bindLabels := f0.bindLabels }
  popScope
  let mut isCapName : List String := []
  for x in ParOutline.evE e do
    if let .use _ (.record n) _ := x then
      if !isCapName.contains n && (← capModelOf? n).isSome then isCapName := isCapName ++ [n]
  let isCap : Ty → Bool := fun ty => match ty with
    | .record n => isCapName.contains n
    | _ => false
  let caps ← match Tasks.captures isCap e with
    | .ok c => pure (c.filter fun c => !locals.any (·.1 == c.name))
    | .error m => throwAt lp m
  -- an owned heap value read as a value inside is moved into the lambda: captured by value,
  -- which makes the lambda `once` (§3.5); a capture that stays borrowed (`&mut` or `&`)
  -- cannot be moved out of (doing so would alias the outer slot and cause a double-free)
  let mut capHeaps : List (Tasks.Capture × Bool) := []
  for c in caps do
    capHeaps := capHeaps ++ [(c, ← heapTyE c.ty)]
  let isHeap := isHeapTyElab (← get).datas
  let moved := capHeaps.filterMap fun (c, cHeap) =>
    if cHeap && Moves.movedByVal isHeap c.name e then some c.name else none
  let caps := caps.map fun c =>
    if moved.contains c.name && c.binder == .own && c.mode != .refMut then { c with mode := .own }
    else c
  for c in caps do
    if c.mode != .own && moved.contains c.name then
      let x := Tasks.display c.name
      let how := if c.mode == .refMut then "a `&mut` capture" else "a borrowed capture"
      throwAt lp s!"cannot move `{x}` out of {how} in this lambda; write `{x}.share()` for a second reference"
  -- a stored function (SPEC-v3 §3.5 P6) outlives the scope it is made in: its captures are
  -- copies held in its environment (a variant of `Fn<sig>`), so every capture is by value
  let caps ← match stored with
    | none => pure caps
    | some self => caps.mapM fun c => do
      let x := Tasks.display c.name
      if c.mode == .refMut then
        throwAt lp s!"a stored function cannot assign `{x}`: it outlives this scope, so its captures are copies (SPEC-v3 §3.5 P6)"
      if isCap c.ty then
        throwAt lp s!"a stored function cannot capture the capability `{x}` (SPEC-v3 §3.5 P6, §4.4)"
      if let .slice _ := c.ty then
        throwAt lp s!"a stored function cannot capture `{x}`: a slice is a borrow, and the function outlives this scope (SPEC-v1 §3.2, SPEC-v3 §3.5 P6)"
      if ← heapTyE c.ty then
        throwAt lp s!"not implemented yet: a stored function capturing the heap value `{x}` (its environment holds copies of scalars, arrays, records and other functions; SPEC-v3 §3.5 P6)"
      if let some (fnN, _, _) ← fnSig? c.ty then
        if fnN == self then
          throwAt lp s!"not implemented yet: a stored function capturing `{x}`, a function of its own type (its environment would be recursive; SPEC-v3 §3.5 P6)"
      pure { c with mode := .own }
  if stored.isSome && !(← get).tvars.isEmpty then
    throwAt lp "not implemented yet: a stored function made inside a generic function (SPEC-v3 §3.5 P6)"
  let mut ownHeap : Option _ := none
  for c in caps do
    if ownHeap.isNone && c.mode == .own && (← heapTyE c.ty) then ownHeap := some c
  if let some c := ownHeap then
    unless want.once do
      throwAt lp s!"this lambda moves `{Tasks.display c.name}` into itself, so it can run only once: the function parameter must be `once {wantS}` (SPEC-v3 §3.5)"
  let base := if f0.fname.isEmpty then "lambda" else f0.fname
  let mut k := (← get).f.lamNext
  -- (taken only by a lambda outside a function, or of another clause of this one)
  while (← get).funcNames.contains s!"{base}$lam{k}" do k := k + 1
  modifyF fun f => { f with lamNext := k + 1 }
  let name := s!"{base}$lam{k}"
  let mut modes : Std.HashMap String BorrowMode := {}
  for c in caps do
    if c.mode != .own || stored.isSome then modes := modes.insert c.name c.mode
  let e' ← match ((ParOutline.rwE e).run { info := {}, fname := name }).run { modes } with
    | .ok (x, _) => pure x
    | .error m => throw m
  let tvs := (← get).tvars
  -- a capture keeps the declared labels of what it captures (SPEC-v1 §9 in templates)
  let capLabel (n : String) : Labels :=
    ((f0.paramLabels.lookup n).orElse fun _ => f0.bindLabels.lookup n).getD .pub
  let params : List Param :=
    caps.map (fun c => { pos := lp, name := c.name, ty := c.ty, mode := c.mode, labels := capLabel c.name }) ++
    (locals.zipIdx.map fun ((n, t, m), k) =>
      { pos := lp, name := n, ty := t, mode := m, labels := (want.labels[k]?).getD .pub })
  let isMmioLam := stored.isNone && params.any (fun p => p.ty == .record "Mmio")
  let lf : Func := { pos := lp, name, params, ret := want.ret, body := some e', tparams := tvs,
                     isInline := isMmioLam, bounds := (← get).tbounds, retLabels := want.retLabels,
                     bindLabels := lamBindLabels }
  modify fun s => { s with funcs := s.funcs.push lf, funcNames := s.funcNames.insert lf.name, genFuncs := s.genFuncs ++ [name],
                           sigs := s.sigs.insert name { params, ret := want.ret, tparams := tvs } }
  let target ← if tvs.isEmpty then pure name else do
    let inst := Mono.instName name (tvs.map .tvar)
    modify fun s => { s with instances := if s.instances.any (·.1 == inst) then s.instances
      else s.instances ++ [(inst, name, tvs.map .tvar)] }
    pure inst
  pure { want with target := some target, caps := caps.map fun c => (c.name, c.ty, c.mode, c.binder),
                   capLabels := caps.map fun c => capLabel c.name }

/-- A call `g(args)` of a function parameter `g` (SPEC-v3 §3.5): the call of its lambda's
function, captures first. -/
partial def elabFnParamCall (p : Pos) (g : String) (b : FnBind) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM Expr := do
  if args.length != b.params.length then
    throwAt p s!"`{g}` is a function {fnTyStr b.params b.ret b.once b.hasRecv}: it takes {b.params.length} argument(s), found {args.length}"
  if args.any (·.name.isSome) then throwAt p s!"the arguments of the function parameter `{g}` are positional"
  let mut cargs : List CallArg := []
  for (((m, t), a), i) in (b.params.zip args).zipIdx do
    cargs := cargs ++ [← elabCallArg g { pos := a.pos, name := s!"#{i + 1}", ty := t, mode := m } a]
  expectTy p exp b.ret
  match b.target with
  | none => pure (.call b.ret p ("$tpl$" ++ g) cargs)
  | some tgt => withOverlapChecks b.ret p tgt (b.caps.map capArg ++ cargs)

/-- A lambda stored as a value of the function type `t = Fn<sig>` (SPEC-v3 §3.5 P6): its
function is made as for a template argument, with every capture by value, and the value is
a new variant of `Fn<sig>` holding the captures. -/
partial def elabStoredLambda (lp : Pos) (ps? : Option (List (Pos × String)))
    (body : List Syntax.Stmt) (t : Ty) (n : String) (sps : List (BorrowMode × Ty)) (r : Ty) :
    ElabM Expr := do
  if (← get).f.ctx == .constInit then
    throwAt lp "not implemented yet: a stored function in a constant initializer (SPEC-v3 §3.5 P6)"
  let b ← elabLambda lp ps? body { params := sps, ret := r } (stored := some n)
  let some tgt := b.target | throwAt lp "internal error: stored lambda without a function"
  let k ← fnAddArm n tgt (b.caps.map (·.2.1))
  pure (.construct t k (b.caps.map fun (cn, ct, _, binder) => .var ct cn binder))

/-- A named function stored as a value of the function type `t = Fn<sig>` (SPEC-v3 §3.5 P6):
a variant without captures whose `apply` arm calls it. -/
partial def elabFnRef (p : Pos) (d : Syntax.FunDecl) (t : Ty) (n : String)
    (sps : List (BorrowMode × Ty)) (r : Ty) : ElabM Expr := do
  if isTemplate d || !d.tparams.isEmpty || d.isSuspend || d.isExtern || d.isKernel || d.isComptime then
    throwAt p s!"`{d.name}` cannot be stored as a function value: only a plain function (not a template, generic, `suspend`, `extern`, `kernel` or `comptime` one) can (SPEC-v3 §3.5 P6)"
  if d.isUnsafe then
    forbidUnsafeCtx p s!"`unsafe fun {d.name}`"
    unless (← get).f.inUnsafe do
      throwAt p s!"`{d.name}` is an `unsafe fun`: it cannot be stored as a function value, which safe code could call, outside unsafe code (`unsafe {"{"} .. {"}"}` or another `unsafe fun`, SPEC-v3 §11.4)"
  let sg ← getSig p d
  let have_ := sg.params.map fun q => (q.mode, q.ty)
  if have_ != sps || sg.ret != r then
    throwAt p s!"type mismatch: `{d.name}` is a function {fnTyStr have_ sg.ret false}, expected {fnTyStr sps r false}"
  let mine := (← get).fnArms.filter (·.1 == n)
  let k ← match mine.zipIdx.find? (fun ((_, tg, cs), _) => tg == d.name && cs.isEmpty) with
    | some (_, k) => pure k
    | none => fnAddArm n d.name []
  modifyF fun f => { f with calls := f.calls ++ [(d.name, p)] }
  pure (.construct t k [])

/-- A call `f(args)` of a stored function `f : Fn<sig>` (a local, a field `r.f`, SPEC-v3 §3.5
P6): the call `Fn<sig>$apply(&f, args)`. -/
partial def elabStoredCall (p : Pos) (fe : Syntax.Expr) (t : Ty) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM Expr := do
  let some (n, sps, r) ← fnSig? t | throwAt p "internal error: not a stored function"
  if args.length != sps.length then
    throwAt p s!"`{syntaxRoot fe}` is a function {fnTyStr sps r false}: it takes {sps.length} argument(s), found {args.length}"
  if args.any (·.name.isSome) then throwAt p "the arguments of a stored function are positional"
  let apply := fnApplyName n
  let fa ← elabCallArg apply { pos := p, name := "f", ty := t, mode := .ref } (.mk p none fe)
  let mut cargs : List CallArg := [fa]
  for (((m, aty), a), i) in (sps.zip args).zipIdx do
    cargs := cargs ++ [← elabCallArg apply { pos := a.pos, name := s!"#{i + 1}", ty := aty, mode := m } a]
  expectTy p exp r
  withOverlapChecks r p apply cargs

/-- Does `t` contain any value class with `requires` anywhere? Exhaustive over `Core.Ty`.
Used to check `extern` return values and `&mut` out-parameters (SPEC-v3 §1.2). -/
partial def tyHasValueReq (p : Pos) (t : Ty) (seen : List String := []) : ElabM Bool := do
  match t with
  | .record rn =>
    if seen.contains rn || (← capModelOf? rn).isSome then return false
    let some (.data sd) ← findDecl? rn | return false
    if sd.isValue && !sd.requires.isEmpty then return true
    let dd ← getData p rn
    for f in dd.fields do
      if ← tyHasValueReq p f.ty (rn :: seen) then return true
    pure false
  | .array et _ | .slice et | .buf et => tyHasValueReq p et seen
  | .tuple ts =>
    for et in ts do
      if ← tyHasValueReq p et seen then return true
    pure false
  | .adt n ts =>
    if seen.contains n then return false
    let datas := (← get).datas
    if let some d := RecordEnv.genericRecord? datas t then
      for f in d.fields do
        if ← tyHasValueReq p f.ty (n :: seen) then return true
    else if let some d := RecordEnv.enumDef? datas t then
      for vd in d.variants do
        for f in vd.fields do
          if ← tyHasValueReq p f.ty (n :: seen) then return true
    for et in ts do
      if ← tyHasValueReq p et (n :: seen) then return true
    pure false
  | .bool | .uint _ | .sint _ | .float _ _ | .unit | .vec _ _ | .tvar _ | .str | .rawPtr =>
    pure false

/-- The value classes with `requires` directly reachable through record fields of `e : t`,
outermost first (SPEC-v3 §1.2). Value classes nested inside containers (`Buf`, `Slice`,
`Array`, `Option`/`Result`/enums, tuples) are validated at runtime in `Flow.Lower.checkHostValue`
(trapping `boundary`), so they return `[]` here. Exhaustive over `Core.Ty`. -/
partial def hostValuePaths (p : Pos) (e : Syntax.Expr) (t : Ty) :
    ElabM (List (String × Syntax.Expr)) := do
  match t with
  | .record rn =>
    if (← capModelOf? rn).isSome then return []
    let some (.data sd) ← findDecl? rn | return []
    let dd ← getData p rn
    let here := if sd.isValue && !sd.requires.isEmpty then
        [(rn, Syntax.Expr.field p e ((dd.fields.headD default).name))] else []
    let inner ← dd.fields.flatMapM fun f => hostValuePaths p (.field p e f.name) f.ty
    pure (here ++ inner)
  | .adt _ _ =>
    -- Instantiated generic records (`Wrap<U8>`) are `Ty.adt` until Mono (issue #76).
    -- Generic/concrete enums are validated in `Flow.Lower.checkHostValue` under each tag.
    if let some dd := RecordEnv.genericRecord? (← get).datas t then
      dd.fields.flatMapM fun f => hostValuePaths p (.field p e f.name) f.ty
    else pure []
  | .array _ _ | .slice _ | .buf _ | .tuple _ => pure []
  | .bool | .uint _ | .sint _ | .float _ _ | .unit | .vec _ _ | .tvar _ | .str | .rawPtr =>
    pure []

/-- A call or construction that leaves out arguments with defaults (SPEC-v3 §1.2). The
written arguments are evaluated in the order they are written (`settleArgs`: by-value ones into
temporaries, borrowed ones as places whose operands are temporaries), then the defaults of the missing parameters in
parameter order, each into a temporary. A default is elaborated in a scope that holds only
the earlier by-value parameters, bound to their temporaries (the caller's locals are not
visible), so the call evaluates exactly the declaration's default. Returns the `let`s and
the argument of every parameter, in parameter order. -/
partial def elabWithDefaults (fname : String) (prms : List Param)
    (defaults : List (Option Syntax.Expr)) (order : List Nat) (args : List Syntax.Arg) :
    ElabM (List Stmt × List CallArg) := do
  let written ← (order.zip args).mapM fun (k, a) => do
    let prm := prms.getD k default
    let c ← if prm.mode == .own then CallArg.val <$> elabExpr a.value (some prm.ty)
      else elabCallArg fname prm a
    pure (k, a.pos, c)
  let p := (args.head?.map (·.pos)).getD default
  let (glets, given) ← settleArgs p fname written
  let mut lets : List Stmt := glets
  let mut out : List CallArg := []
  for (prm, k) in prms.zipIdx do
    match given.lookup k with
    | some c => out := out ++ [c]
    | none =>
      let some d := defaults.getD k none
        | throwAt default s!"internal error: no default for `{prm.name}` of `{fname}`"
      let binds : List (String × Local) := (prms.take k).zipIdx.filterMap fun (q, j) =>
        match out.getD j (.val (.unit .unit)) with
        | .val (.var t u .own) => some (q.name, { uname := u, ty := t, kind := .val })
        | _ => none
      let saved := (← get).f
      modifyF fun f => { f with scopes := [binds], narrow := [] }
      let e ← elabExpr d (some prm.ty)
      modifyF fun f => { f with scopes := saved.scopes, narrow := saved.narrow }
      let n ← freshTemp
      setRangeOf n e
      lets := lets ++ [.let d.pos n prm.ty false e]
      out := out ++ [.val (.var prm.ty n .own)]
  pure (lets, out)

/-- The defaults of a function's parameters or a record's fields (SPEC-v3 §1.2), checked
once at the declaration: each is an expression over constants and the earlier by-value
parameters (fields) and has the parameter's type. -/
partial def checkDefaults (what : String) (ps : List (Pos × String × Option Syntax.Expr × Param)) :
    ElabM Unit := do
  for ((qp, qn, dflt, prm), k) in ps.zipIdx do
    let some e := dflt | continue
    if prm.mode != .own then
      throwAt qp s!"parameter `{qn}` of {what} is borrowed and cannot have a default"
    let later := (ps.drop (k + 1)).map (·.2.1)
    if let some n := (identsOfText (exprText e)).find? later.contains then
      throwAt e.pos s!"the default of `{qn}` refers to `{n}`, a later parameter of {what}; a default may use constants and earlier parameters only"
    let _ ← withFState { ctx := .func } do
      for (qp', qn', _, prm') in ps.take k do
        if prm'.mode == .own then let _ ← bindLocal qp' qn' prm'.ty .val
      elabExpr e (some prm.ty)

/-- A call of a generic function (SPEC-v3 §3.3): explicit type arguments first; then the
arguments left to right, each matched against its parameter type by first-order matching
(an argument whose parameter type is already closed is elaborated with it as the expected
type); then the expected type of the call; anything still unfixed is an error. The call
names the instance `f<T1, ..>`, which Mono creates. -/
partial def elabGenericCall (p : Pos) (d : Syntax.FunDecl) (sg : FunSig) (args : List Syntax.Arg)
    (exp : Option Ty) (tyArgs : Option (List Syntax.TypeExpr))
    (preset : List (String × Ty) := []) : ElabM Expr := do
  let vars := sg.tparams
  let mut σ : List (String × Ty) := preset
  if let some tas := tyArgs then
    if tas.length != vars.length then
      throwAt p s!"`{d.name}` takes {vars.length} type argument(s), found {tas.length}"
    for (v, te) in vars.zip tas do
      let t ← resolveTy te
      checkTyArg te.pos d.name v t
      σ := σ ++ [(v, t)]
  let names := sg.params.map (·.name)
  let lastIsFn ← match sg.params.getLast? with
    | some prm => pure (← fnSig? prm.ty).isSome
    | none => pure false
  let order ← matchArgs p s!"`{d.name}`" names args (d.params.map (·.default.isSome)) lastIsFn
  if !isStrictlyIncreasing order && sg.params.any (·.mode != .own) then
    throwAt p s!"named arguments of `{d.name}` must be given in parameter order because it has borrowed (`&`/`&mut`) parameters"
  let closed (t : Ty) (σ : List (String × Ty)) : Bool :=
    (Ty.tvarsOf t).all fun v => !vars.contains v || (σ.lookup v).isSome
  -- an argument that needs an expected type (an unsuffixed literal) whose parameter type
  -- is not fixed yet is elaborated after the others and the call's expected type
  let mut cargs : Array (Option CallArg) := Array.replicate sg.params.length none
  let mut deferred : List (Nat × Syntax.Arg) := []
  for (k, a) in order.zip args do
    let prm := sg.params.getD k default
    if !closed prm.ty σ && prm.mode == .own && needsContext a.value then
      deferred := deferred ++ [(k, a)]
      continue
    let carg ← elabGenericArg d.name vars σ prm a
    σ := carg.2
    cargs := cargs.set! k (some carg.1)
  if let some e := exp then
    if let some σ' := Mono.matchTy vars σ sg.ret e then σ := σ'
  for (k, a) in deferred do
    let prm := sg.params.getD k default
    unless closed prm.ty σ do
      throwAt a.value.pos s!"cannot infer the type of this argument of `{d.name}` (parameter `{prm.name}`): add a suffix (e.g. `5u64`) or write {d.name}<{", ".intercalate vars}>(..)"
    let carg ← elabGenericArg d.name vars σ prm a
    σ := carg.2
    cargs := cargs.set! k (some carg.1)
  -- parameters left out take their defaults (SPEC-v3 §1.2) and out-of-order arguments are
  -- evaluated in source order into temporaries first, then each omitted default in parameter
  -- order, in a scope holding only the earlier parameters
  let mut dlets : List Stmt := []
  let mut cargsL : List CallArg := []
  if order.length < sg.params.length || !isStrictlyIncreasing order then
    let written := (order.zip args).filterMap fun (k, a) =>
      (cargs.getD k none).map fun c => (k, a.pos, c)
    let (glets, given) ← settleArgs p d.name written
    dlets := glets
    let mut finalArgs : Array CallArg := #[]
    for (prm, k) in sg.params.zipIdx do
      match given.lookup k with
      | some c => finalArgs := finalArgs.push c
      | none =>
        let some dflt := (d.params.getD k default).default
          | throwAt p s!"internal error: no default for `{prm.name}` of `{d.name}`"
        let binds : List (String × Local) := (sg.params.take k).zipIdx.filterMap fun (q, j) =>
          match finalArgs.getD j (.val (.unit .unit)) with
          | .val (.var t u .own) => some (q.name, { uname := u, ty := t, kind := .val })
          | _ => none
        let saved := (← get).f
        modifyF fun f => { f with scopes := [binds], narrow := [] }
        let closedNow := (Ty.tvarsOf prm.ty).all fun v => !vars.contains v || (σ.lookup v).isSome
        let e ← elabExpr dflt (if closedNow then some (prm.ty.subst σ) else none)
        modifyF fun f => { f with scopes := saved.scopes, narrow := saved.narrow }
        match Mono.matchTy vars σ prm.ty e.ty with
        | some σ' => σ := σ'
        | none => throwAt dflt.pos s!"type mismatch: the default of `{prm.name}` of `{d.name}` has type {e.ty}, expected {prm.ty.subst σ}"
        let n ← freshTemp
        setRangeOf n e
        dlets := dlets ++ [.let dflt.pos n e.ty false e]
        finalArgs := finalArgs.push (.val (.var e.ty n .own))
    cargsL := finalArgs.toList
  else
    cargsL := cargs.toList.filterMap id
  let mut targs : List Ty := []
  for v in vars do
    match σ.lookup v with
    | some t =>
      checkTyArg p d.name v t
      targs := targs ++ [t]
    | none =>
      throwAt p s!"cannot infer {v} in {d.name}: write {d.name}<{", ".intercalate vars}>(..)"
  -- SPEC-v3 §3.4: each bound holds, by a table lookup (an impl for the head, or the bounds of
  -- a type parameter in scope)
  for (v, t) in vars.zip targs do
    for tr in (d.bounds.lookup v).getD [] do
      unless ← implements t tr do
        throwAt p s!"{t} does not implement trait `{tr}` (needed by `{v}: {tr}` of `{d.name}`)"
  let ret := sg.ret.subst σ
  let inst := Mono.instName d.name targs
  modify fun s => { s with
    instances := if s.instances.any (·.1 == inst) then s.instances
      else s.instances ++ [(inst, d.name, targs)] }
  let r ← withOverlapChecks ret p inst cargsL
  expectTy p exp ret
  pure (if dlets.isEmpty then r else .block ret dlets r)

/-- One argument of a generic call: elaborated (with the parameter type as expected type
when it is closed under `σ`) and matched, extending `σ`. -/
partial def elabGenericArg (fname : String) (vars : List String) (σ : List (String × Ty))
    (prm : Param) (a : Syntax.Arg) : ElabM (CallArg × List (String × Ty)) := do
  let closed := (Ty.tvarsOf prm.ty).all fun v => !vars.contains v || (σ.lookup v).isSome
  let carg ← if closed then elabCallArg fname { prm with ty := prm.ty.subst σ } a
    else elabCallArgOpen fname prm a
  let argTy := match carg with
    | .val e | .refTemp e => e.ty
    | .ref pl | .refMut pl => pl.ty
  -- an array or buffer place passed for a slice parameter (`&Bytes`) matches by its
  -- element type
  let (pat, argTy) := match prm.ty, argTy with
    | .slice pe, .array e _ => (pe, e)
    | .slice pe, .buf e => (pe, e)
    | pt, at_ => (pt, at_)
  match Mono.matchTy vars σ pat argTy with
  | some σ' => pure (carg, σ')
  | none =>
    throwAt a.pos s!"type mismatch: argument `{prm.name}` of `{fname}` expects {prm.ty.subst σ}, found {argTy}"

/-- `l + r` with `l : H`, `H` a record or enum: the call `H$plus(l, r)` of the operator
function (SPEC-v3 §3.4). `none` when the operand is a literal, has a built-in type, or `H`
declares no such operator. -/
partial def elabOperator? (p : Pos) (on : String) (args : List Syntax.Expr) (exp : Option Ty) :
    ElabM (Option Expr) := do
  let some a := args.head? | return none
  if needsContext a then return none
  unless (let s := (← get); if s.sfxIx then s.opSfx.contains on
      else s.decls.any fun d => match d with
        | .func f => f.isOperator && f.name.endsWith ("$" ++ on)
        | _ => false) do return none
  let t? ← peekTy? a
  let some t := t? | return none
  let h ← match t with
    | .record r => pure r
    | .adt n [] => pure n
    | _ => return none
  match ← findDecl? (h ++ "$" ++ on) with
  | some (.func d) =>
    if !d.isOperator then return none
    some <$> elabFunCall p d (args.map fun e => Syntax.Arg.mk e.pos none e) exp
  | _ => return none

/-- `l op r` through the `Eq`/`Ord` impl of the operands' type (SPEC-v3 §3.4): `l == r` is
`Eq.eq(l, r)`, `l < r` is `Ord.compare(l, r) == Ordering.Less`, `<=` is `!= Greater`, `>` is
`== Greater`, `>=` is `!= Less`. `none` for integers, `Bool`, vectors, `Option`, `Result`,
and a record or enum without the impl (whose built-in rules then apply). -/
partial def elabCmpTrait? (p : Pos) (op : Syntax.BinOp) (l r : Syntax.Expr) :
    ElabM (Option Expr) := do
  if needsContext l then return none
  let tr := if op == .eq || op == .ne then "Eq" else "Ord"
  unless (← findDecl? s!"{tr}.{if tr == "Eq" then "eq" else "compare"}").isSome do return none
  -- only the type: a heap field (borrowed by the call below) is not moved here
  let some t0 ← peekTy? l | return none
  -- a smart-cast `x != null` stands for its payload (`if (y != null) { y == x }`)
  let unwrappedName : Syntax.Expr → ElabM Bool
    | .ident q nm => do
      match ← lookupLocalAt? q nm with
      | some lv => pure (((← get).f.narrow.lookup lv.uname).any fun
          | .unwrapped => true
          | _ => false)
      | none => pure false
    | _ => pure false
  let t ← match t0 with
    | .adt "Option" [inner] => do pure (if ← unwrappedName l then inner else t0)
    | _ => pure t0
  let ok := match t with
    | .record _ | .tvar _ => true
    | .adt n _ => n != "Option" && n != "Result"
    | _ => false
  unless ok do return none
  unless ← implements t tr do return none
  let call (m : String) : Syntax.Expr := .call p m [.mk l.pos none l, .mk r.pos none r]
  let ordering (v : String) : Syntax.Expr := .field p (.ident p "Ordering") v
  let e : Syntax.Expr := match op with
    | .eq => call "Eq.eq"
    | .ne => .unary p .not (call "Eq.eq")
    | .lt => .binary p .eq (call "Ord.compare") (ordering "Less")
    | .le => .binary p .ne (call "Ord.compare") (ordering "Greater")
    | .gt => .binary p .eq (call "Ord.compare") (ordering "Greater")
    | _ => .binary p .ne (call "Ord.compare") (ordering "Less")
  some <$> elabExpr e (some .bool)

/-- `l == r` / `l != r` on a record or a fixed array holding heap values (SPEC-v3 §2.3) with
no `Eq` impl: field by field (element by element), as `@derive(Eq)` would, over the operands
read in place, so neither operand nor any heap field is moved. An operand that is not a place
(a call's result, a constructor) is held in a temporary of the comparison, dropped after it.
`none` when `l` is not such a value. -/
partial def elabHeapEq? (p : Pos) (op : Syntax.BinOp) (l r : Syntax.Expr) :
    ElabM (Option Expr) := do
  if needsContext l then return none
  let t? ← peekTy? l
  let some t := t? | return none
  unless ← heapRecE t do return none
  unless op == .eq || op == .ne do
    throwAt p (match t with
      | .array .. => s!"not implemented yet: `{op.toString}` on {t}, an array of heap values (compare the elements)"
      | _ => s!"`{op.toString}` on {t} needs an `Ord` impl (`@derive(Ord)`)")
  -- a place is read once per field: an index in it that is not a name or a literal is
  -- evaluated once, first (`ts[next(c)] == t` calls `next` once)
  let rec hoist (e : Syntax.Expr) (k : Nat) : Syntax.Expr × List Syntax.Stmt × Nat :=
    match e with
    | .index q x i =>
      let (x', bs, k) := hoist x k
      match i with
      | .ident .. | .intLit .. => (.index q x' i, bs, k)
      | _ => (.index q x' (.ident q s!"heq$x{k}"), bs ++ [.valDecl q s!"heq$x{k}" none i], k + 1)
    | .field q x f => let (x', bs, k) := hoist x k; (.field q x' f, bs, k)
    | e => (e, [], k)
  let mut binds : List Syntax.Stmt := []
  let mut a := l
  let mut b := r
  if ← isPlaceSyntax l then
    let (l', bs, _) := hoist l 0
    a := l'
    binds := binds ++ bs
  else
    binds := binds ++ [.valDecl l.pos "heq$l" none l]
    a := .ident l.pos "heq$l"
  if ← isPlaceSyntax r then
    let (r', bs, _) := hoist r 100
    b := r'
    binds := binds ++ bs
  else
    binds := binds ++ [.valDecl r.pos "heq$r" none r]
    b := .ident r.pos "heq$r"
  let eq ← heapEqSyntax p t a b 0
  let e : Syntax.Expr := if op == .ne then .unary p .not eq else eq
  let e := if binds.isEmpty then e else .block p (binds ++ [.expr p e])
  some <$> leftUnchanged p op.toString l r (← elabExpr e (some .bool))

/-- The `==` of the places `a` and `b` of the heap record or array type `t` (`elabHeapEq?`). -/
partial def heapEqSyntax (p : Pos) (t : Ty) (a b : Syntax.Expr) (depth : Nat) :
    ElabM Syntax.Expr := do
  let leaf (what : String) (ft : Ty) (x y : Syntax.Expr) : ElabM Syntax.Expr := do
    if ft matches .adt "std$Map" _ || ft matches .adt "std$Set" _ then
      throwAt p s!"`==` on {t} needs `==` on {what} of type {ft}"
    if let .adt "Option" [inner] := ft then
      if ← heapTyE inner then
        throwAt p s!"not implemented yet: `==` on {t}: {what} is an optional heap value ({ft})"
    if (← heapEnumE ft) && !(← implements ft "Eq") then
      throwAt p s!"`==` on {t} needs `==` on {what} of type {ft} (`@derive(Eq)` on it, or an `Eq` impl)"
    if ft matches .array .. then
      if ← heapRecE ft then return ← heapEqSyntax p ft x y (depth + 1)
    pure (.binary p .eq x y)
  match t with
  | .array et n =>
    if n == 0 then return .boolLit p true
    -- `{ var r = true; for (i ..) { if (!(a[i] == b[i])) { r = false; break } }; r }`
    let rn := s!"heq$r{depth}"
    let iv := s!"heq$i{depth}"
    let I (x : String) : Syntax.Expr := .ident p x
    let c ← leaf "its elements" et (.index p a (I iv)) (.index p b (I iv))
    pure (.block p [
      .varDecl p rn none (.boolLit p true),
      .forRange p iv (some (.named p "U64")) (.intLit p 0 (some .u64)) (.intLit p n (some .u64)) [
        .expr p (.ifE p (.unary p .not c)
          (.block p [.assign p (.var p rn) none (.boolLit p false), .brk p]) none)],
      .expr p (I rn)])
  | _ =>
    let dd ← match t with
      | .record rn => getData p rn
      | _ => match RecordEnv.genericRecord? (← get).datas t with
        | some dd => pure dd
        | none => throwAt p s!"internal error: no record definition for {t}"
    let mut conj : Option Syntax.Expr := none
    for f in dd.fields do
      let ft ← match RecordEnv.genericRecord? (← get).datas t, t with
        | some _, .adt _ as => pure (f.ty.subst (dd.tparams.zip as))
        | _, _ => pure f.ty
      let c ← leaf s!"its field `{f.name}`" ft (.field p a f.name) (.field p b f.name)
      conj := some (match conj with | none => c | some c0 => .binary p .and c0 c)
    pure (conj.getD (.boolLit p true))

/-- `a[i] = v` where `a`'s type has an `operator fun H.set(&mut this, i, v)`: the call
`H$set(&mut a, i, v)`; `none` when there is no such operator. -/
partial def elabSetOperator? (p : Pos) (lv : Syntax.LValue) (v : Syntax.Expr) :
    ElabM (Option Expr) := do
  let .index _ base idx := lv | return none
  unless (let s := (← get); if s.sfxIx then s.opSfx.contains "set"
      else s.decls.any fun d => match d with
        | .func f => f.isOperator && f.name.endsWith "$set"
        | _ => false) do return none
  let be := lvalueExpr base
  let t? ← peekTy? be
  let some t := t? | return none
  let h ← match t with
    | .record r => pure r
    | .adt n [] => pure n
    | _ => return none
  match ← findDecl? (h ++ "$set") with
  | some (.func d) =>
    if !d.isOperator then return none
    some <$> elabFunCall p d ([be, idx, v].map fun e => Syntax.Arg.mk e.pos none e) none
  | _ => return none

/-- The head name of a type an impl can be for (a record, an enum, a scalar, a generic type
at arguments). -/
partial def implHead? : Ty → Option String
  | .record r => some r
  | .adt n [] => some n
  | .adt n _ => if n == "Option" || n == "Result" then none else some n
  | t@(.bool) | t@(.uint _) | t@(.sint _) | t@(.float ..) => some (toString t)
  -- the built-in heap types (`Traits.heapHeads`)
  | .buf (.uint .w8) => some "Bytes"
  | .buf _ => some "Buf"
  | .str => some "String"
  | _ => none

/-- Bounds with every supertrait added (SPEC-v3 §3.4: `T: Ord` gives `T: Eq` when
`trait Ord : Eq`). -/
partial def closeBounds (bs : List (String × List String)) : ElabM (List (String × List String)) := do
  let traits := (← get).traits
  pure (bs.map fun (v, trs) => (v, (trs.flatMap fun tr =>
    ((traits.find? (·.name == tr)).map (·.supers)).getD [] ++ [tr]).eraseDups))

/-- Does `t` implement trait `tr` (SPEC-v3 §3.4)? A type parameter by its bounds (and their
supertraits), any other type by the impl table: the impl for its head, and for a generic
impl each of its bounds on the head's arguments (strictly smaller types, so this ends). -/
partial def implements (t : Ty) (tr : String) : ElabM Bool := do
  -- SPEC-v3 §2.3, §3.4: `Share` is the built-in marker trait for every non-affine type
  if tr == "Share" then
    match t with
    | .tvar u =>
      let bs ← closeBounds [(u, ((← get).tbounds.lookup u).getD [])]
      return (bs.head?.map (·.2)).getD [] |>.contains "Share"
    | _ =>
      if (← capInTy? t).isSome || t == .record "Perm" then return false
      let tvs := Ty.tvarsOf t
      if !tvs.isEmpty then
        for u in tvs do
          unless ← implements (.tvar u) "Share" do return false
      return true
  match t with
  | .tvar u =>
    let bs ← closeBounds [(u, ((← get).tbounds.lookup u).getD [])]
    pure ((bs.head?.map (·.2)).getD [] |>.contains tr)
  | _ =>
    match implHead? t with
    | some h =>
      -- `Bytes` is `Buf<U8>`: an impl for `Buf<T>` covers it (`Traits` rejects both)
      let impls := (← get).impls
      let find (h : String) := impls.find? fun i => i.trait == tr && i.head == h
      match find h <|> (if h == "Bytes" then find "Buf" else none) with
      | none => pure false
      | some i =>
        -- the head of a type without arguments is the whole type; `impl Tr for Box<U8>` is not
        -- one for `Box<U16>`
        if i.tparams.isEmpty && !(t matches .adt _ (_ :: _) | .buf _) then return true
        let pat ← withTvars i.tparams (resolveTy i.headTy)
        let some σ := Mono.matchTy i.tparams [] pat t | return false
        for (v, bs) in i.bounds do
          for b in bs do
            unless ← implements ((σ.lookup v).getD (.tvar v)) b do return false
        return true
    | none =>
      match t with
      | .array e _ =>
        -- SPEC-v3 §16.9.4: an array has `Eq` and `Ord` when its elements do, and `Show`
        -- (§3.4 builtin impls) when they do and the program has `Show`
        if (tr == "Eq" || tr == "Ord" || (tr == "Show" && (← findDecl? "Show.show").isSome)) &&
            (← implements e tr) then
          if tr == "Ord" then ensureArrayImpl t "Eq"
          ensureArrayImpl t tr
          pure true
        else pure false
      | _ => pure false

/-- The impl of `Eq`, `Ord` or `Show` for the array type `t` whose elements have it (SPEC-v3
§16.9.4, §3.4), written by Elab as the functions Mono takes for the impl's own:
`Eq.eq<Array<E, n>>` is `a == b` (element by element), `Ord.compare<Array<E, n>>` the
`compare` of the first elements that differ, `Equal` if none do, and
`Show.show<Array<E, n>>` the elements' `show`s as `[a, b]` (what a derived `Show` writes for
an array field, `Core.Derive.showValue`). -/
partial def ensureArrayImpl (t : Ty) (tr : String) : ElabM Unit := do
  let .array _ n := t | return
  let m := if tr == "Eq" then "eq" else if tr == "Show" then "show" else "compare"
  let name := Mono.instName s!"{tr}.{m}" [t]
  if (← get).funcNames.contains name || (← get).funBusy.contains name then return
  let src := if tr == "Eq" then
      s!"fun f(a: &{t}, b: &{t}): Bool = a == b\n"
    else if tr == "Show" then
      s!"fun f(a: &{t}, out: &mut Buf<U8>) \{\n  out.push(91u8)\n  for (i in 0u64 until {n}u64) \{\n" ++
      "    if (i > 0u64) {\n      out.push(44u8)\n      out.push(32u8)\n    }\n" ++
      "    a[i].show(out)\n  }\n  out.push(93u8)\n}\n"
    else
      s!"fun f(a: &{t}, b: &{t}): Ordering \{\n  for (i in 0u64 until {n}u64) \{\n" ++
      s!"    val c = a[i].compare(b[i])\n    if (!orderingIs(c, 1u8)) \{ return c }\n  }\n" ++
      "  Ordering.Equal\n}\n"
  let .ok prog := Syntax.Parser.parseProgram src
    | throw s!"internal error: the impl of {tr} for {t} does not parse"
  let some (.func d) := prog.decls.head? | return
  elabFunc { d with name }
  modify fun s => { s with genFuncs := s.genFuncs ++ [name], arrayImpls := s.arrayImpls ++ [(tr, t)] }

/-- `recv.m(args)` / `T.m(args)` on a trait method (SPEC-v3 §3.4): the trait is the one
among those declaring `m` that the receiver's type implements (exactly one); the call is the
generic call of `Tr.m` with `This` set to that type. `none`: no trait declares `m`, or the
(concrete) receiver type implements none of them, so the builtin methods apply. -/
partial def elabTraitMethod? (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM (Option Expr) := do
  let cands := (← get).traits.filter fun t => t.methods.any (·.1 == m)
  if cands.isEmpty then return none
  -- a static call `T.m(..)`: `T` a type parameter or a type name, not a value
  let static? : Option Ty ← match recv with
    | .ident q n =>
      if (← lookupLocalAt? q n).isSome then pure none
      else if let some t := (← get).tsubst.lookup n then pure (some t)
      else if (← get).tvars.contains n then pure (some (.tvar n))
      else if (Ty.builtin? n).isSome then pure (Ty.builtin? n)
      else match ← findDecl? n with
        | some (.data _) | some (.enum _) => some <$> resolveTy (.named q n)
        | _ => pure none
    | _ => pure none
  let (t, callArgs) ← match static? with
    | some t => pure (t, args)
    | none =>
      -- the receiver's type, by elaborating it once on the side (its code is elaborated
      -- again as the call's first argument)
      let t? ← peekTy? recv
      let some t := t? | return none
      pure (t, Syntax.Arg.mk recv.pos none recv :: args)
  let mut trs : List String := []
  for c in cands do
    if ← implements t c.name then trs := trs ++ [c.name]
  match trs with
  | [tr] =>
    let some (.func d) ← findDecl? s!"{tr}.{m}" | throwAt p s!"internal error: trait method `{tr}.{m}`"
    -- A trait method with a different arity must not hide a capability
    -- member (e.g. Read.readSome(stream, handle, buf) vs In.readSome(buf)).
    if static?.isNone && (callArgs.length < (d.params.filter (·.default.isNone)).length ||
        callArgs.length > d.params.length) then
      if let .record rn := t then
        if let some (.func member) ← findDecl? (rn ++ "$" ++ m) then
          if member.capOf.isSome && member.params.length == callArgs.length then return none
    let sg ← getSig p d
    modifyF fun f => { f with calls := (d.name, p) :: f.calls }
    if static?.isNone && !(sg.params.head?.any (·.name == "this")) then
      throwAt p s!"`{tr}.{m}` has no receiver: call it as `{t}.{m}(..)`"
    some <$> elabGenericCall p d sg callArgs exp none [("This", t)]
  | [] =>
    if let .tvar u := t then
      throwAt p s!"`{u}` has no method `{m}`: its bounds are {((← get).tbounds.lookup u).getD []}; add a bound (`{u}: {cands.head!.name}`)"
    pure none
  | _ =>
    if trs.any (·.contains '<') then
      -- `Codec<Scale>.encode(..)` is not an expression: name the trait through a bound
      throwAt p s!"`{m}` is a method of several traits {t} implements ({trs}); call it through a generic function bounded by one of them (`fun <T: {trs.head!}> f(x: T, ..) = x.{m}(..)`, as the prelude's `scaleEncode` and `scaleDecode` do)"
    throwAt p s!"`{m}` is a method of several traits {t} implements ({trs}); call one as `Trait.{m}(..)`"

/-- A type argument (SPEC-v3 §3.2): `Bool`, an integer, an array of them, a record, or a
type parameter in scope. `Vec`, slices, tuples and `Unit` are not values generic code holds. -/
partial def checkTyArg (p : Pos) (f v : String) (t : Ty) : ElabM Unit := do
  let rec ok : Ty → Bool
    | .bool | .uint _ | .sint _ | .float _ _ | .record _ | .tvar _ | .str => true
    | .array e _ | .buf e => ok e
    | t@(.adt _ as) => !t.isTupleRec && as.all ok
    | _ => false
  unless ok t do
    throwAt p s!"type argument {v} = {t} of `{f}` is not allowed: generic code takes Bool, integer, float, array, record, enum and buffer types"

/-- A buffer or string field of a temporary record lent to a `&` parameter (`f(mk().body)`):
a share of the field is lent instead (made where the argument is, so the evaluation order is
unchanged; the record is dropped at once, the share after the call), since the field itself
cannot be moved out of its record (SPEC-v3 §2.3). Any other argument is returned as it is. -/
partial def lentTempField (v : Syntax.Expr) : ElabM Syntax.Expr := do
  -- `mk().s.utf8` is already a second reference of the field's bytes
  if let .field _ b "utf8" := v then
    if (← peekTy? b) == some .str then return v
  if (← tempFieldRoot? v).isNone then return v
  let some t ← peekTy? v | return v
  if t.isBuf || t == .str then return .methodCall v.pos v "share" []
  return v

/-- A `String` place as the place of its bytes (same representation): lent to a `&Bytes`
parameter without a second reference. -/
partial def strBytesPlace? : Place → Option Place
  | .var .str n m => some (.var (.buf .u8) n m)
  | .field .str b rn f i => some (.field (.buf .u8) b rn f i)
  | _ => none

/-- The text printed by the standard output streams (`io.out.println("hello")`, SPEC-v3 §4.1):
a `String` argument of `Out.println`, `Out.print` or `Out.write` (the world capability, so
`io.err` too) is passed as its bytes: a variable or field is lent in place, any other string
as `s.utf8` (a temporary dropped after the call). Any other `&Bytes` parameter still takes
only bytes. -/
partial def outStrArg? (fname : String) (prm : Param) (a : Syntax.Arg) : ElabM (Option CallArg) := do
  unless prm.mode == .ref && prm.ty == .slice .u8 do return none
  unless ["Out$println", "Out$print", "Out$write"].contains fname do return none
  unless ← capWorld "Out" do return none
  let v ← match a.value with
    | .ident q n => do
      -- a field of `this` named bare in a method (`out.println(title)`)
      if (← lookupLocalAt? q n).isSome then pure a.value
      else match ← thisFieldName? q n with
        | some f => pure (Syntax.Expr.field q (.ident q "this") f)
        | none => pure a.value
    | e => pure e
  unless (← peekTy? v) == some .str do return none
  if ← isPlaceSyntax v then
    let (pl, _) ← elabPlaceExpr v
    if let some pl' := strBytesPlace? pl then return some (.ref pl')
  return some (← elabCallArg fname prm (.mk a.pos a.name (.field v.pos v "utf8")))

/-- An argument whose parameter type still has unfixed type parameters: elaborated without
an expected type (a borrow as a place). -/
partial def elabCallArgOpen (fname : String) (prm : Param) (a : Syntax.Arg) : ElabM CallArg := do
  let v := a.value
  match prm.mode with
  | .own =>
    let e ← elabExpr v none
    if untypedDiv e then
      throwAt v.pos s!"cannot infer the type of argument `{prm.name}` of `{fname}` from an expression that never returns"
    pure (.val e)
  | .ref =>
    if ← isPlaceSyntax v then pure (.ref (← elabPlaceExpr v).1)
    else pure (.refTemp (← elabExpr (← lentTempField v) none))
  | .refMut =>
    unless ← isPlaceSyntax v do
      throwAt v.pos s!"argument for `&mut` parameter `{prm.name}` of `{fname}` must be a `var` (or an element of one)"
    let (pl, k) ← elabPlaceExpr v
    match k with
    | some .var | some (.param .refMut) => pure (.refMut pl)
    | k => throwAt v.pos s!"cannot pass `{displayName pl.root}` as `&mut` to `{fname}`: it is {describeKind k}"

partial def elabCallArg (fname : String) (prm : Param) (a : Syntax.Arg) : ElabM CallArg := do
  if let some ca ← outStrArg? fname prm a then return ca
  let v := a.value
  -- a law is stated over models: a capability parameter takes its model (SPEC-v3 §4.6)
  let prm ← if (← get).f.ctx == .law then pure { prm with ty := ← modelView prm.ty } else pure prm
  match prm.mode with
  | .own => pure (.val (← elabExpr v (some prm.ty)))
  | .ref =>
    if ← isPlaceSyntax v then
      let (pl, _) ← elabBorrow v prm.ty
      pure (.ref pl)
    else
      let v ← lentTempField v
      if let .slice et := prm.ty then
        -- a heap temporary lent as a view (SPEC-v3 §2.3): made, lent, dropped after the call
        let e ← elabExpr v none
        if e.ty == .buf et then return .refTemp e
        throwAt v.pos s!"argument for slice parameter `{prm.name}` of `{fname}` must be a place (a variable, a parameter, or `X.sub(..)`)"
      pure (.refTemp (← elabExpr v (some prm.ty)))
  | .refMut =>
    unless ← isPlaceSyntax v do
      throwAt v.pos s!"argument for `&mut` parameter `{prm.name}` of `{fname}` must be a `var` (or an element of one)"
    let (pl, k) ← elabBorrow v prm.ty
    match k with
    | some .var | some (.param .refMut) => pure (.refMut pl)
    | k => throwAt v.pos s!"cannot pass `{displayName pl.root}` as `&mut` to `{fname}`: it is {describeKind k}"

partial def isPlaceSyntax (e : Syntax.Expr) : ElabM Bool := do
  match ← unwrapHeapRecv e with
  | .ident p n => do
    if (← lookupLocalAt? p n).isSome then return true
    if (← thisFieldName? p n).isSome then return false
    match ← findDecl? n with
    | some (.const _) => pure true
    | _ => pure false
  | .index _ b _ => isPlaceSyntax b
  | .field _ b f => do
    unless ← isPlaceSyntax b do return false
    -- a variant field of a smart-cast enum is a value, not a place (SPEC-v3 §1.4), unless
    -- it has a heap type: then it is borrowed in place (SPEC-v3 §1.7 D4, §2.3)
    if let .ident q n := b then
      if let some l ← lookupLocalAt? q n then
        if l.ty.isAdt && (RecordEnv.genericRecord? (← get).datas l.ty).isNone then
          return (← heapVariantField? l f).isSome
    if f == "utf8" then
      -- `s.utf8` of a `String` place is a value (a second reference), not a place
      let bt ← tryCatch (do pure (some (← elabPlaceExpr b).1.ty)) (fun _ => pure none)
      return bt != some .str
    if f != "len" then return true
    -- `X.len` of a slice or array place is a value, not a place
    let bt ← tryCatch (do pure (some (← elabPlaceExpr b).1.ty)) (fun _ => pure none)
    pure (match bt with
      | some (.slice _) | some (.array ..) | some (.buf _) => false
      | _ => true)
  | .methodCall _ r "sub" _ => subViewSyntax r
  | .methodCall _ r "sub$" _ => isPlaceSyntax r
  | .methodCall _ r m _ => if m.startsWith "records<" then isPlaceSyntax r else pure false
  | .call p "sub" _ => thisSubSyntax? p
  | .call _ "old" [a] => do
    pure ((← get).f.inEnsures && (← findDecl? "old").isNone && (← isPlaceSyntax a.value))
  | _ => pure false

/-- Is `r.sub(..)` the view `X.sub(offset, count)` of the place `r`? Only when `r` is a
place with elements (a slice, an array, a `Buf` or a `String`): on any other type `sub` is
a method, such as a trait's `sub(&this, o)` on a record or a type parameter, also in
argument position. A type with elements whose impl of a trait has a method `sub` calls that
one, in every position (`elabMethod` tries trait methods first). A receiver whose type is
unknown here stays a view, so `elabSub` reports what is wrong with it. -/
partial def subViewSyntax (r : Syntax.Expr) : ElabM Bool := do
  unless ← isPlaceSyntax r do return false
  let st ← get
  let bt ← tryCatch (do pure (some (← elabPlaceExpr r).1.ty)) (fun _ => pure none)
  set st
  match bt with
  | some t@(.slice _) | some t@(.array ..) | some t@(.buf _) | some t@.str =>
    -- (a borrowed `Bytes` is a byte view, whose impls are `Bytes`'s)
    let t := if t == .slice .u8 then .buf .u8 else t
    let hidden ← (st.traits.filter fun tr => tr.methods.any (·.1 == "sub")).anyM fun tr =>
      implements t tr.name
    pure !hidden
  | none => pure true
  | some _ => pure false

/-- Is unqualified `sub(offset, count)` the view `this.sub(offset, count)` on a `Buf`,
`Slice` or `Array` receiver `this`? -/
partial def thisSubSyntax? (p : Pos) : ElabM Bool := do
  if (← lookupLocal? "sub").isSome then return false
  if ((← get).f.fnParams.lookup "sub").isSome then return false
  if (← get).f.poisoned.contains "sub" then return false
  if (← findDecl? "sub").isSome then return false
  let some _ ← lookupLocal? "this" | return false
  let st ← get
  let bt ← tryCatch (do pure (some (← elabPlaceExpr (.ident p "this")).1.ty)) (fun _ => pure none)
  set st
  match bt with
  | some (.slice _) | some (.array ..) | some (.buf _) => subViewSyntax (.ident p "this")
  | _ => pure false

/-- `a` is a place (rooted at a local) holding a fixed array of heap values. -/
partial def heapArrayPlaceSyntax? (a : Syntax.Expr) : ElabM Bool := do
  let rec rooted : Syntax.Expr → ElabM Bool
    | .ident p n => do pure (← lookupLocalAt? p n).isSome
    | .index _ b _ | .field _ b _ => rooted b
    | _ => pure false
  unless ← rooted a do return false
  unless ← isPlaceSyntax a do return false
  let saved ← get
  let t ← tryCatch (do pure (some (← elabPlaceExpr a).1.ty)) (fun _ => pure none)
  set saved
  match t with
  | some t@(.array ..) => heapRecE t
  | _ => pure false

/-- Does the syntactic place go through a slice (a slice parameter or a `sub`)? -/
partial def viaSliceSyntax : Syntax.Expr → ElabM Bool
  | .ident p n => do pure ((← lookupLocalAt? p n).any fun l => l.ty.isSlice || l.ty.isBuf)
  | .index _ b _ => do
    if ← viaSliceSyntax b then return true
    -- an element of a fixed array of heap values (SPEC-v3 §2.3) is a place too: the array is
    -- read in place, never moved (`a[i].len`, `a[i].share()`, `a[i][j]`)
    heapArrayPlaceSyntax? b
  | e@(.field _ b _) => do
    if ← viaSliceSyntax b then return true
    bufFieldSyntax? e
  | .methodCall _ r "sub" _ => subViewSyntax r
  | .methodCall _ r "sub$" _ => isPlaceSyntax r
  | .methodCall _ r m _ => if m.startsWith "records<" then isPlaceSyntax r else pure false
  | .call p "sub" _ => thisSubSyntax? p
  | .call _ "old" [a] => do
    if (← get).f.inEnsures && (← findDecl? "old").isNone then viaSliceSyntax a.value
    else pure false
  | _ => pure false

/-- `old(p)` in an `ensures` clause: the entry value of the `&mut` parameter `p`. -/
partial def elabOld (p : Pos) (args : List Syntax.Arg) : ElabM (Place × Option LocalKind) := do
  let [a] := args | throwAt p "`old` takes one argument: `old(p)`"
  let .ident q n := a.value
    | throwAt a.pos "`old(..)` takes the name of a `&mut` parameter"
  match ← lookupLocalAt? q n with
  | some l =>
    match l.kind with
    | .param .refMut =>
      let some o ← lookupLocal? s!"old.{n}" | throwAt q s!"internal error: no `old.{n}`"
      pure (.var o.ty o.uname .ref, some (.param .ref))
    | k => throwAt q s!"`old({n})`: `{n}` is {describeKind (some k)}; `old` applies to `&mut` parameters, whose value can change"
  | none => throwAt q s!"`old({n})`: unknown parameter `{n}`"

/-- `X.len` for a slice or array place `X` (`none`: not one, so `len` is a record field). -/
partial def elabLen (p : Pos) (r : Syntax.Expr) (exp : Option Ty) : ElabM (Option Expr) := do
  unless ← isPlaceSyntax r do return none
  let (pl, _) ← elabPlaceExpr r
  match pl.ty with
  | .slice _ | .buf _ =>
    expectTy p exp .u64
    pure (some (.sliceOp .u64 p .len [pl] [] false))
  | .str =>
    -- the byte length (SPEC-v3 §2.2)
    expectTy p exp .u64
    pure (some (.sliceOp .u64 p .len [strView pl] [] false))
  | .array _ n =>
    expectTy p exp .u64
    -- the length is a constant; keep the place only for the traps of its index expressions
    let rd := placeExpr pl
    if isPure rd && !pl.viaSlice then pure (some (.lit .u64 n))
    else pure (some (.block .u64 [.expr p (.sliceOp .u64 p .len [pl] [] false)] (.lit .u64 n)))
  | _ => pure none

/-- `X.sub(off, n)`. With `asArray = some (e, k)` the place is borrowed as `Array<e, k>`, so
`n` must be the constant `k`. -/
partial def elabSub (p : Pos) (r : Syntax.Expr) (args : List Syntax.Arg)
    (asArray : Option (Ty × Nat)) : ElabM (Place × Option LocalKind) := do
  let [o, n] := args.map (·.value) | throwAt p "`sub` takes 2 arguments: `X.sub(offset, count)`"
  let (b, k) ← elabPlaceExpr r
  let some et := b.elemTy? | throwAt p s!"`sub` needs a slice or an array, found {b.ty}"
  -- a run of a `Buf` of any elements (SPEC-v3 §2.13: `copyRange`, `append` of a part)
  unless sliceElem et || (b.ty.isSlice && et matches .record _) || b.ty.isBuf do
    throwAt p s!"`sub` needs elements of type U8, U16, U32 or U64, found {et}"
  let o' ← elabExpr o (some .u64)
  let n' ← elabExpr n (some .u64)
  let checked ← match b.ty with
    | .array _ len => do pure !((← rangeE o').hi + (← rangeE n').hi ≤ len)
    | _ => pure true
  let ty ← match asArray with
    | none => pure (Ty.slice et)
    | some (e, len) =>
      unless e == et do throwAt p s!"type mismatch: expected {Ty.array e len}, found a slice of {et}"
      match ← constNat? n' with
      | some v =>
        if v != len then
          throwAt n.pos s!"type mismatch: expected {Ty.array e len}, found `sub` of {v} elements"
        pure (Ty.array e len)
      | none =>
        throwAt n.pos s!"`sub` passed as {Ty.array e len} needs a constant count (a literal or an integer `const` equal to {len})"
  pure (.sub ty p b o' n' checked, k)

/-- `X.records<R>(off, n)` (v2 §4.4): `n` records of the plain record `R` from element `off` of
the slice or array place `X`, whose element size divides `R.SIZE`. -/
partial def elabRecords (p : Pos) (r : Syntax.Expr) (rn : String) (args : List Syntax.Arg) :
    ElabM (Place × Option LocalKind) := do
  let [o, n] := args.map (·.value)
    | throwAt p s!"`records<{rn}>` takes 2 arguments: `X.records<{rn}>(offset, count)`"
  let (b, k) ← elabPlaceExpr r
  let some et := b.elemTy? | throwAt p s!"`records<{rn}>` needs a slice or an array, found {b.ty}"
  unless sliceElem et do
    throwAt p s!"`records<{rn}>` needs a place with elements of type U8, U16, U32 or U64, found {et}"
  let some (.data _) ← findDecl? rn | throwAt p s!"`records<{rn}>`: `{rn}` is not a record type"
  let rt := Ty.record rn
  if let some why ← plainWhy p rt then
    throwAt p s!"`records<{rn}>` needs a plain record (SPEC-v2 §4.3): {why}"
  -- raw memory never went through `C$new`, yet the optimizer trusts the invariant (SPEC-v3 §1.2)
  if ← tyHasValueReq p rt then
    throwAt p s!"`records<{rn}>`: `{rn}` is or contains a value class with `requires`, and raw memory cannot guarantee it (SPEC-v3 §1.2); view a record of plain integers and build the value class from its fields"
  let env := (← get).datas
  let rs := Ty.sizeOf env rt
  let es := Ty.sizeOf env et
  unless rs % es == 0 do
    throwAt p s!"`records<{rn}>`: the size of `{rn}` ({rs} bytes) is not a multiple of the element size of {b.ty} ({es} bytes)"
  let o' ← elabExpr o (some .u64)
  let n' ← elabExpr n (some .u64)
  let checked ← match b.ty with
    | .array _ len => do pure !((← rangeE o').hi + (← rangeE n').hi * (rs / es) ≤ len)
    | _ => pure true
  pure (.records (.slice rt) p b o' n' checked, k)

/-- `none` if `t` is a plain record (v2 §4.3: fields `U8`..`U64`, arrays of them, plain
records; at least one byte; no padding, so the layout is the packed little-endian one);
otherwise the reason it is not. -/
partial def plainWhy (p : Pos) (t : Ty) : ElabM (Option String) := do
  let .record rn := t | return some s!"{t} is not a record"
  let dd ← getData p rn
  for f in dd.fields do
    if let some why ← fieldWhy f.ty then return some s!"field `{f.name}` {why}"
  let env := (← get).datas
  let size := Ty.sizeOf env t
  if size == 0 then return some "it has no data"
  if size != packed env t then
    return some s!"its fields need padding ({size} bytes laid out, {packed env t} of data); order them from widest to narrowest"
  pure none
where
  fieldWhy (t : Ty) : ElabM (Option String) := do
    match t with
    | .uint w => pure (if w == .w128 then some "is U128" else none)
    | .array e _ => fieldWhy e
    | .record _ => do pure ((← plainWhy p t).map fun w => s!"is a record that is not plain ({w})")
    | .bool => pure (some "is Bool (a view of memory could hold any byte there)")
    | t => pure (some s!"has type {t}")
  packed (env : RecordEnv) : Ty → Nat
    | .uint w => w.bytes
    | .array e n => n * packed env e
    | .record r => match env.find? r with
      | some d => d.fields.foldl (fun acc f => acc + packed env f.ty) 0
      | none => 0
    | _ => 0

/-- A place borrowed for a parameter of type `want`: an array place is accepted for a slice
parameter, and `X.sub(off, N)` for an `Array<T, N>` parameter (v1 §3.2). -/
partial def elabBorrow (v : Syntax.Expr) (want : Ty) : ElabM (Place × Option LocalKind) := do
  let (pl, k) ← match v, want with
    | .methodCall p r "sub" args, .array e n | .methodCall p r "sub$" args, .array e n =>
      elabSub p r args (some (e, n))
    | .call p "sub" args, .array e n =>
      if ← thisSubSyntax? p then elabSub p (.ident p "this") args (some (e, n))
      else elabPlaceExpr v
    | _, _ => elabPlaceExpr v
  let ok := pl.ty == want || match want, pl.ty with
    | .slice e, .array e' _ => e == e'
    -- an owned `Buf` is a place of its elements (SPEC-v3 §2.2)
    | .slice e, .buf e' => e == e'
    | _, _ => false
  unless ok do throwAt v.pos s!"type mismatch: expected {want}, found {pl.ty}"
  pure (pl, k)

/-- `arena { body }` (SPEC-v3 §2.6): the body, run inside a fresh arena (`SliceOp.arena`).
Its static rules (a heap-free value, no outer heap value mutated) are checked on the
monomorphic program by `Core.Arenas`. -/
partial def elabArena (p : Pos) (body : Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  let b ← elabExpr body exp
  pure (.sliceOp b.ty p .arena [] [b] false)

/-- `par [(gpu)] reduce [(grain = G)] for (i, x in X.elements()) { body }` (SPEC-v3 §5.4),
elaborated as ordinary Core that computes the fixed tree:

* the `n` indices are cut into `g = ⌈n / G⌉` grains; grains are computed in batches of
  `reduceBatch` by a `par for` (CPU) or `par(gpu) for` (Metal) whose index `j` folds grain
  `k0 + j` in index order (`acc = M.empty(); acc = M.combine(acc, body(i))`) and stores
  `acc` as words (each field of `M` widened to a `U64`) in a local array;
* the caller pushes each grain value on a stack of subtrees, merging the top two while they
  have the same size, and finally folds the stack from the top. This is the balanced
  pairwise tree of §5.4 (adjacent pairs at every level, an odd last element carried):
  both build complete trees over the aligned power-of-two blocks of grains and combine
  the leftover blocks right to left.

The meaning is therefore that loop on every target, and the parallel lowering is that of
the `par for` / `par(gpu) for` it contains. `M` is the body's type, found by elaborating
the body once in a throw-away state; it needs an `impl Monoid` (`empty()`, `combine(a,
b)`) and, for now, to be an unsigned integer (not `U128`), `Bool` or a record of them. -/
partial def elabParReduce (p : Pos) (gpu : Bool) (grain : Option Syntax.Expr) (idx : String)
    (srcs : List Syntax.ChunkSrc) (body : Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  let s ← match srcs with
    | [s] => pure s
    | _ => throwAt p "`par reduce for` takes one source, `x in X.elements()` (SPEC-v3 §5.4)"
  unless s.elems do
    throwAt s.pos "the source of `par reduce for` is written `x in X.elements()` (SPEC-v3 §5.4)"
  unless ← isPlaceSyntax s.src do throwAt s.src.pos "a `par reduce` source must be a slice or array place"
  let g ← match grain with
    | none => pure 1024
    | some ge => do
      let ge' ← elabExpr ge (some .u64)
      let some g ← constNat? ge'
        | throwAt ge.pos "the grain size must be a literal or an integer `const`"
      unless 1 ≤ g && g &&& (g - 1) == 0 && g ≤ 2 ^ 20 do
        throwAt ge.pos s!"the grain size must be a power of two from 1 to 2^20, found {g}"
      pure g
  let q := s.pos
  let I (n : String) : Syntax.Expr := .ident p n
  let N (v : Nat) : Syntax.Expr := .intLit p v (some .u64)
  let B (op : Syntax.BinOp) (a b : Syntax.Expr) : Syntax.Expr := .binary p op a b
  let arg (e : Syntax.Expr) : Syntax.Arg := .mk p none e
  let mc (r : Syntax.Expr) (m : String) (as : List Syntax.Expr) : Syntax.Expr :=
    .methodCall p r m (as.map arg)
  let blk (e : Syntax.Expr) : Syntax.Expr := .block p [.expr p e]
  let ite (c a b : Syntax.Expr) : Syntax.Expr := .ifE p c (blk a) (some (blk b))
  let X := s.src
  -- the body's type: elaborated once with the index and the element bound, then forgotten
  let saved ← get
  let probe : Syntax.Expr := .block p [.valDecl p idx none (N 0),
    .valDecl q s.name none (.index p X (N 0)), .expr p body]
  let mty := (← elabExpr probe none).ty
  set saved
  let mn ← match mty with
    | .uint w => if w == .w128 then pure none else pure (some s!"U{w.bits}")
    | .bool => pure (some "Bool")
    | .float w false => pure (some s!"F{w.bits}")
    | .record n => pure (some n)
    | _ => pure none
  if mty matches .float _ true then
    -- SPEC-v3 §5.7: `FastF32` has no `par reduce` (its sums are not reproducible)
    throwAt p s!"`par reduce` is not defined over FastF32; convert the body's value with `.exact()` first"
  let some mn := mn
    | throwAt p s!"not implemented yet: `par reduce` over values of type {mty} (an unsigned integer, Bool, an exact float, or a record of them)"
  unless (← get).impls.any (fun i => i.trait == "Monoid" && i.head == mn) do
    throwAt p s!"`par reduce`: the body's type {mn} has no `impl Monoid` (`fun empty(): This`, `fun combine(a: This, b: This): This`; lib/std/algebra.clvr)"
  let fields : List (Option String × Ty) ← match mty with
    | .record n => do pure ((← getData p n).fields.map fun f => (some f.name, f.ty))
    | t => pure [(none, t)]
  for (_, t) in fields do
    let okField : Bool := match t with | .uint w => w != .w128 | .bool | .float _ false => true | _ => false
    unless okField do
      throwAt p s!"not implemented yet: `par reduce` over a record with a field of type {t} (unsigned integers below U128, Bool, F32 and F64 only)"
  let k := fields.length
  let toW (e : Syntax.Expr) (t : Ty) : Syntax.Expr := match t with
    | .bool => ite e (N 1) (N 0)
    -- a float as its bits (SPEC-v3 §5.7: `toBits` canonicalises a NaN, whose payload is
    -- never observable)
    | .float _ _ => mc (mc e "toBits$" []) "toU64$" []
    | _ => mc e "toU64$" []
  let fromW (e : Syntax.Expr) (t : Ty) : Syntax.Expr := match t with
    | .bool => B .ne e (N 0)
    | .float .w32 _ => .methodCall p (I "F32") "fromBits" [arg (mc e "truncU32$" [])]
    | .float _ _ => .methodCall p (I "F64") "fromBits" [arg e]
    | .uint .w64 => e
    | .uint w => mc e s!"truncU{w.bits}$" []
    | _ => e
  let empty := mc (I mn) "empty" []
  let comb (a b : Syntax.Expr) : Syntax.Expr := mc (I mn) "combine" [a, b]
  let ceilDiv (a : Syntax.Expr) (d : Nat) : Syntax.Expr :=
    B .add (B .div a (N d)) (ite (B .ne (B .rem a (N d)) (N 0)) (N 1) (N 0))
  let bat := reduceBatch
  let accW : List Syntax.Expr := match mty with
    | .record _ => fields.map fun (f, t) => toW (.field p (I "r$acc") (f.getD "")) t
    | t => [toW (I "r$acc") t]
  let fromPart : Syntax.Expr := match mty with
    | .record _ => .call p mn (fields.zipIdx.map fun ((_, t), j) =>
        arg (fromW (.index p (I "r$part") (B .add (I "r$o") (N j))) t))
    | t => fromW (.index p (I "r$part") (I "r$o")) t
  let grainLoop : List Syntax.Stmt := [
    .valDecl p "r$lo" none (B .mul (B .add (I "r$k0") (I "r$j")) (N g)),
    .valDecl p "r$hi" none (ite (B .lt (B .sub (I "r$n") (I "r$lo")) (N g)) (I "r$n") (B .add (I "r$lo") (N g))),
    .varDecl p "r$acc" none empty,
    .forRange p idx none (I "r$lo") (I "r$hi") [
      .valDecl q s.name none (.index p X (I idx)),
      .assign p (.var p "r$acc") none (comb (I "r$acc") body)]] ++
    accW.zipIdx.map fun (w, j) => .assign p (.index p (.var p "r$c") (N j)) none w
  let top1 := B .sub (I "r$top") (N 1)
  let top2 := B .sub (I "r$top") (N 2)
  let merge : Syntax.Stmt := .forRange p "r$q" none (N 0) (N 64) [
    .expr p (.ifE p (B .and (B .ge (I "r$top") (N 2))
        (B .eq (.index p (I "r$sz") top1) (.index p (I "r$sz") top2)))
      (.block p [
        .assign p (.index p (.var p "r$st") top2) none
          (comb (.index p (I "r$st") top2) (.index p (I "r$st") top1)),
        .assign p (.index p (.var p "r$sz") top2) none
          (B .add (.index p (I "r$sz") top2) (.index p (I "r$sz") top1)),
        .assign p (.var p "r$top") none top1])
      (some (.block p [.brk p])))]
  let src : Syntax.ChunkSrc := .mk p "r$c" (mc (I "r$part") "sub$" [N 0, B .mul (I "r$cnt") (N k)]) (N k) true false
  let desugared : Syntax.Expr := .block p [
    .valDecl p "r$n" none (.field p X "len"),
    .valDecl p "r$g" none (ceilDiv (I "r$n") g),
    .varDecl p "r$st" (some (.array p (.named p mn) (.lit 65))) (.arrayRepeat p empty (.lit 65)),
    .varDecl p "r$sz" (some (.array p (.named p "U64") (.lit 65))) (.arrayRepeat p (N 0) (.lit 65)),
    .varDecl p "r$top" none (N 0),
    .varDecl p "r$part" (some (.array p (.named p "U64") (.lit (bat * k)))) (.arrayRepeat p (N 0) (.lit (bat * k))),
    .forRange p "r$b" none (N 0) (ceilDiv (I "r$g") bat) [
      .valDecl p "r$k0" none (B .mul (I "r$b") (N bat)),
      .valDecl p "r$cnt" none (ite (B .lt (B .sub (I "r$g") (I "r$k0")) (N bat)) (B .sub (I "r$g") (I "r$k0")) (N bat)),
      .forChunks p (if gpu then .gpu else .cpu) "r$j" [src] grainLoop,
      .forRange p "r$j" none (N 0) (I "r$cnt") [
        .valDecl p "r$o" none (B .mul (I "r$j") (N k)),
        .assign p (.index p (.var p "r$st") (I "r$top")) none fromPart,
        .assign p (.index p (.var p "r$sz") (I "r$top")) none (N 1),
        .assign p (.var p "r$top") none (B .add (I "r$top") (N 1)),
        merge]],
    .varDecl p "r$res" none empty,
    .expr p (.ifE p (B .gt (I "r$top") (N 0)) (.block p [
      .assign p (.var p "r$res") none (.index p (I "r$st") top1),
      .forRange p "r$q" none (N 1) (I "r$top") [
        .assign p (.var p "r$res") none
          (comb (.index p (I "r$st") (B .sub top1 (I "r$q"))) (I "r$res"))]]) none),
    .expr p (I "r$res")]
  -- Metal (SPEC-v3 §5.4): every grain in one launch. Thread `j` computes the subtree of the
  -- aligned block of `T` grains `[j·T, j·T + T)` (T a power of two, `G·T ≈ 1024` indices per
  -- thread): each grain folded in index order and pushed on a local stack of subtrees that
  -- merges equal sizes, exactly as the host does, so its value is the node of the global
  -- tree above the block (for the last, partial block too: the odd carries of its levels
  -- are the global ones). The block values go to a heap buffer, one launch for all of them,
  -- and the host continues the same pairwise levels over them.
  let tb := max 1 (1024 / g)
  let depth := Nat.log2 tb + 2
  let accWOf (v : String) : List Syntax.Expr := match mty with
    | .record _ => fields.map fun (f, t) => toW (.field p (I v) (f.getD "")) t
    | t => [toW (I v) t]
  let blockLoop : List Syntax.Stmt :=
    if tb == 1 then
      grainLoop.map fun st => match st with
        | .valDecl q' "r$lo" t' _ => .valDecl q' "r$lo" t' (B .mul (I "r$j") (N g))
        | st => st
    else [
      .varDecl p "r$bst" (some (.array p (.named p mn) (.lit depth))) (.arrayRepeat p empty (.lit depth)),
      .varDecl p "r$bsz" (some (.array p (.named p "U64") (.lit depth))) (.arrayRepeat p (N 0) (.lit depth)),
      .varDecl p "r$btop" none (N 0),
      .valDecl p "r$t0" none (B .mul (I "r$j") (N tb)),
      .valDecl p "r$t1" none (ite (B .lt (B .sub (I "r$g") (I "r$t0")) (N tb)) (I "r$g") (B .add (I "r$t0") (N tb))),
      .forRange p "r$t" none (I "r$t0") (I "r$t1") [
        .valDecl p "r$lo" none (B .mul (I "r$t") (N g)),
        .valDecl p "r$hi" none (ite (B .lt (B .sub (I "r$n") (I "r$lo")) (N g)) (I "r$n") (B .add (I "r$lo") (N g))),
        .varDecl p "r$acc" none empty,
        .forRange p idx none (I "r$lo") (I "r$hi") [
          .valDecl q s.name none (.index p X (I idx)),
          .assign p (.var p "r$acc") none (comb (I "r$acc") body)],
        .assign p (.index p (.var p "r$bst") (I "r$btop")) none (I "r$acc"),
        .assign p (.index p (.var p "r$bsz") (I "r$btop")) none (N 1),
        .assign p (.var p "r$btop") none (B .add (I "r$btop") (N 1)),
        .forRange p "r$bq" none (N 0) (N depth) [
          .expr p (.ifE p (B .and (B .ge (I "r$btop") (N 2))
              (B .eq (.index p (I "r$bsz") (B .sub (I "r$btop") (N 1))) (.index p (I "r$bsz") (B .sub (I "r$btop") (N 2)))))
            (.block p [
              .assign p (.index p (.var p "r$bst") (B .sub (I "r$btop") (N 2))) none
                (comb (.index p (I "r$bst") (B .sub (I "r$btop") (N 2))) (.index p (I "r$bst") (B .sub (I "r$btop") (N 1)))),
              .assign p (.index p (.var p "r$bsz") (B .sub (I "r$btop") (N 2))) none
                (B .add (.index p (I "r$bsz") (B .sub (I "r$btop") (N 2))) (.index p (I "r$bsz") (B .sub (I "r$btop") (N 1)))),
              .assign p (.var p "r$btop") none (B .sub (I "r$btop") (N 1))])
            (some (.block p [.brk p])))]],
      .varDecl p "r$bv" none (.index p (I "r$bst") (B .sub (I "r$btop") (N 1))),
      .forRange p "r$bq" none (N 1) (I "r$btop") [
        .assign p (.var p "r$bv") none
          (comb (.index p (I "r$bst") (B .sub (B .sub (I "r$btop") (N 1)) (I "r$bq"))) (I "r$bv"))]] ++
      (accWOf "r$bv").zipIdx.map fun (w, j) => .assign p (.index p (.var p "r$c") (N j)) none w
  let gpuSrc : Syntax.ChunkSrc :=
    .mk p "r$c" (mc (I "r$part") "sub$" [N 0, B .mul (I "r$nb") (N k)]) (N k) true false
  let gpuDesugared : Syntax.Expr := .block p [
    .valDecl p "r$n" none (.field p X "len"),
    .valDecl p "r$g" none (ceilDiv (I "r$n") g),
    .valDecl p "r$nb" none (ceilDiv (I "r$g") tb),
    .varDecl p "r$part" none (.bufCons p (.named p "U64") none []),
    .expr p (mc (I "r$part") "resize$" [B .mul (I "r$nb") (N k), N 0]),
    .forChunks p .gpu "r$j" [gpuSrc] blockLoop,
    .varDecl p "r$st" (some (.array p (.named p mn) (.lit 65))) (.arrayRepeat p empty (.lit 65)),
    .varDecl p "r$sz" (some (.array p (.named p "U64") (.lit 65))) (.arrayRepeat p (N 0) (.lit 65)),
    .varDecl p "r$top" none (N 0),
    .forRange p "r$j" none (N 0) (I "r$nb") [
      .valDecl p "r$o" none (B .mul (I "r$j") (N k)),
      .assign p (.index p (.var p "r$st") (I "r$top")) none fromPart,
      .assign p (.index p (.var p "r$sz") (I "r$top")) none (N 1),
      .assign p (.var p "r$top") none (B .add (I "r$top") (N 1)),
      merge],
    .varDecl p "r$res" none empty,
    .expr p (.ifE p (B .gt (I "r$top") (N 0)) (.block p [
      .assign p (.var p "r$res") none (.index p (I "r$st") top1),
      .forRange p "r$q" none (N 1) (I "r$top") [
        .assign p (.var p "r$res") none
          (comb (.index p (I "r$st") (B .sub top1 (I "r$q"))) (I "r$res"))]]) none),
    .expr p (I "r$res")]
  modify fun st => { st with reduces := st.reduces ++ [(p, Traits.implName "Monoid" "combine" mn)] }
  elabExpr (if gpu then gpuDesugared else desugared) exp

/-- `e` as a place when it is one and holds a heap value (read in place, never moved). -/
partial def heapPlace? (e : Syntax.Expr) : ElabM (Option Place) := do
  unless ← isPlaceSyntax e do return none
  match e with
  | .ident p n => if (← lookupLocalAt? p n).isNone then return none
  | .field .. => pure ()
  | _ => return none
  let (pl, _) ← elabPlaceExpr e
  if ← heapTyE pl.ty then pure (some pl) else pure none

/-- The field `f` of the variant the local `l` is smart-cast to, when it has a heap type: its
variant, index and type (SPEC-v3 §1.7 D4: such a field is a place, borrowed in place). -/
partial def heapVariantField? (l : Local) (f : String) : ElabM (Option (Nat × Nat × Ty)) := do
  unless l.ty.isAdt do return none
  if f == "$some" then
    let some t := l.ty.option? | return none
    unless (← get).f.narrow.lookup l.uname == some .unwrapped do return none
    if ← heapTyE t then return some (1, 0, t) else return none
  let some (.variant v) := (← get).f.narrow.lookup l.uname | return none
  let some d := RecordEnv.enumDef? (← get).datas l.ty | return none
  let some vd := d.variants[v]? | return none
  let some (i, ft) := vd.field? f | return none
  -- a field whose type mentions a type parameter may be a heap value in an instance: it is
  -- a place too (borrowing in place is right for every instance)
  if (← heapTyE ft) || ft.hasTvar then pure (some (v, i, ft)) else pure none

/-- A syntactic place used as a borrow; also returns the root's kind (`none` = const). -/
partial def elabPlaceExpr (e : Syntax.Expr) : ElabM (Place × Option LocalKind) := do
  match ← unwrapHeapRecv e with
  | .ident p n => do
    if let some (l, t) ← heapUnwrapped? p n then
      return (.variantField t (.var l.ty l.uname l.mode) 1 0, some l.kind)
    match ← lookupLocalAt? p n with
    | some l =>
      -- a `.rodata` heap constant is read in place through its local (`bindRoConsts`); it
      -- is still a constant: never assigned or lent `&mut`
      if ((← get).f.roLocals.lookup l.uname).isSome then
        return (.var l.ty l.uname l.mode, none)
      pure (.var l.ty l.uname l.mode, some l.kind)
    | none =>
      let c ← getConst p n
      if roConstTy c.ty then
        throwAt p s!"not implemented yet: the heap constant `{n}` read in place outside a function body (in a function, a lambda or a task it can be indexed, sliced and borrowed)"
      pure (.const c.ty n, none)
  | .index p b i => do
    let (b', k) ← elabPlaceExpr b
    match b'.ty with
    | .array et len =>
      let i' ← elabIndex i
      pure (.index et p b' i' (← needCheck i' len), k)
    | .slice et | .buf et =>
      -- the length is a run-time value: always checked here (Flow removes what it can prove)
      let i' ← elabIndex i
      pure (.index et p b' i' true, k)
    | t => throwAt p s!"cannot index a value of type {t}"
  | .methodCall p r "sub" args | .methodCall p r "sub$" args => elabSub p r args none
  | .methodCall p r m args =>
    if m.startsWith "records<" then elabRecords p r ((m.drop 8).dropEnd 1).toString args
    else throwAt p "internal error: not a place"
  | .call p "old" args => elabOld p args
  | .call p "sub" args =>
    if ← thisSubSyntax? p then elabSub p (.ident p "this") args none
    else throwAt p "internal error: not a place"
  | .field p b f => do
    if f == "$some" then
      if let .ident q n := b then
        if let some (l, t) ← heapUnwrapped? q n then
          return (.variantField t (.var l.ty l.uname l.mode) 1 0, some l.kind)
    let (b', k) ← elabPlaceExpr b
    -- a map or set place as what it is in memory (`elabMapMethod?`)
    if f == "$map" then return (b'.withTy (mapViewTy b'.ty), k)
    if let .ident q n := b then
      if let some l ← lookupLocalAt? q n then
        if let some (v, i, ft) ← heapVariantField? l f then
          return (.variantField ft b' v i, k)
    if let some dd := RecordEnv.genericRecord? (← get).datas b'.ty then
      let some (idx, ft) := dd.field? f | throwAt p (Diag.withHelp? s!"record `{dd.name}` has no field `{f}`" (Diag.didYouMean? f (dd.fields.map (·.name))))
      checkPrivate p dd (some f)
      return (.field ft b' dd.name f idx, k)
    let .record rn := b'.ty | throwAt p (Diag.withHelp? s!"cannot read field `{f}` of a value of type {b'.ty}"
      (fieldOnValueHelp? f b'.ty))
    noCapFields p rn f
    let dd ← getData p rn
    let some (idx, ft) := dd.field? f | throwAt p (Diag.withHelp? s!"record `{rn}` has no field `{f}`" (Diag.didYouMean? f (dd.fields.map (·.name))))
    checkPrivate p dd (some f)
    pure (.field ft b' rn f idx, k)
  | e => throwAt e.pos "internal error: not a place"

partial def elabRecordCons (p : Pos) (rn : String) (args : List Syntax.Arg) (exp : Option Ty)
    (tyArgs : Option (List Syntax.TypeExpr) := none) : ElabM Expr := do
  -- unsafe code mints permission tokens (SPEC-v3 §11.4)
  let minted := rn == "Perm" && (← get).f.inUnsafe
  if ((← capModelOf? rn).isSome && (← get).f.capMember != some rn && !minted) || (← holdsCap? rn).isSome then
    throwAt p s!"cannot construct capability `{rn}`: a capability enters a program only as a parameter of `main` or of an `export` (SPEC-v3 §4.4)"
  let dd ← getData p rn
  checkPrivate p dd none
  unless dd.tparams.isEmpty do return ← elabGenericCons p dd none args exp tyArgs
  let t := Ty.record rn
  expectTy p exp t
  let some (.data sd) ← findDecl? rn | throwAt p s!"internal error: no declaration of `{rn}`"
  let lastIsFn ← match dd.fields.getLast? with
    | some f => pure (← fnSig? f.ty).isSome
    | none => pure false
  let order ← matchArgs p s!"record `{rn}`" (dd.fields.map (·.name)) args
    (sd.fields.map (·.default.isSome)) lastIsFn
  -- a value class with `requires` is built by its checked constructor `C$new` (SPEC-v3 §1.2)
  let checked := sd.isValue && !sd.requires.isEmpty && (← get).f.fname != rn ++ "$new"
  let build (es : List Expr) : ElabM Expr :=
    if checked then mkValueNew p rn es else pure (.record t rn es)
  if order.length < dd.fields.length then
    -- fields left out take their defaults (SPEC-v3 §1.2)
    let prms : List Param := dd.fields.map fun f => { name := f.name, ty := f.ty, mode := .own }
    let (lets, cargs) ← elabWithDefaults s!"record `{rn}`" prms (sd.fields.map (·.default)) order args
    let es := cargs.map fun c => match c with | .val e => e | _ => default
    return .block t lets (← build es)
  if order == List.range order.length then
    let es ← (dd.fields.zip args).mapM fun (f, a) => elabExpr a.value (some f.ty)
    build es
  else
    let mut lets : List Stmt := []
    let mut tmps : List (Nat × Expr) := []
    for (k, a) in order.zip args do
      let f := dd.fields.getD k default
      let e ← elabExpr a.value (some f.ty)
      let n ← freshTemp
      setRangeOf n e
      lets := lets ++ [.let a.pos n f.ty false e]
      tmps := tmps ++ [(k, .var f.ty n .own)]
    let fs := (List.range dd.fields.length).map fun k => (tmps.lookup k).getD default
    pure (.block t lets (← build fs))

/-- `C$new(v)`: the checked constructor of the value class `C` (SPEC-v3 §1.2), whose
`requires` are the class's; it traps `precondition failed` when one does not hold. -/
partial def mkValueNew (p : Pos) (rn : String) (es : List Expr) : ElabM Expr := do
  let some (.func d) ← findDecl? (rn ++ "$new")
    | throwAt p s!"internal error: no constructor `{rn}$new`"
  let sg ← getSig p d
  modifyF fun f => { f with calls := (d.name, p) :: f.calls }
  pure (.call sg.ret p d.name (es.map .val))

/-- `R<A..>(args)` / `E<A..>.V(args)` of a generic record or enum variant (SPEC-v3 §3.2,
§3.3): the type arguments are the explicit ones, else those of the expected type, else
inferred from the arguments by first-order matching (like a generic call); anything unfixed
is an error. `variant = none`: the record `d`. -/
partial def elabGenericCons (p : Pos) (d : DataDef) (variant : Option (Nat × VariantDef))
    (args : List Syntax.Arg) (exp : Option Ty) (tyArgs : Option (List Syntax.TypeExpr)) :
    ElabM Expr := do
  let vars := d.tparams
  let what := match variant with
    | some (_, vd) => s!"{d.name}.{vd.name}"
    | none => d.name
  let mut σ : List (String × Ty) := []
  if let some tas := tyArgs then
    if tas.length != vars.length then
      throwAt p s!"`{d.name}` takes {vars.length} type argument(s), found {tas.length}"
    for (v, te) in vars.zip tas do
      let t ← resolveTy te
      checkTyArg te.pos d.name v t
      σ := σ ++ [(v, t)]
  else if let some (.adt n as) := exp then
    if n == d.name && as.length == vars.length then σ := vars.zip as
  let fields := match variant with
    | some (_, vd) => vd.fields
    | none => d.fields
  -- the declared defaults of the fields (SPEC-v3 §1.2)
  let defaults : List (Option Syntax.Expr) ← match ← findDecl? d.name, variant with
    | some (.data sd), none => pure (sd.fields.map (·.default))
    | some (.enum ed), some (_, vd) => pure (match ed.variants.find? (·.name == vd.name) with
      | some sv => sv.fields.map (·.default)
      | none => [])
    | _, _ => pure []
  let lastIsFn ← match fields.getLast? with
    | some f => pure (← fnSig? f.ty).isSome
    | none => pure false
  let order ← matchArgs p s!"`{what}`" (fields.map (·.name)) args (defaults.map (·.isSome)) lastIsFn
  let closed (t : Ty) (σ : List (String × Ty)) : Bool :=
    (Ty.tvarsOf t).all fun v => !vars.contains v || (σ.lookup v).isSome
  -- arguments in the order written; one needing an expected type waits for the others
  let mut es : Array (Option Expr) := Array.replicate fields.length none
  let mut deferred : List (Nat × Syntax.Arg) := []
  for (k, a) in order.zip args do
    let f := fields.getD k default
    if !closed f.ty σ && needsContext a.value then
      deferred := deferred ++ [(k, a)]
      continue
    let e ← elabExpr a.value (if closed f.ty σ then some (f.ty.subst σ) else none)
    if untypedDiv e then
      throwAt a.pos s!"cannot infer the type of field `{f.name}` of `{what}` from an expression that never returns"
    match Mono.matchTy vars σ f.ty e.ty with
    | some σ' => σ := σ'
    | none => throwAt a.pos s!"type mismatch: field `{f.name}` of `{what}` expects {f.ty.subst σ}, found {e.ty}"
    es := es.set! k (some e)
  for (k, a) in deferred do
    let f := fields.getD k default
    unless closed f.ty σ do
      throwAt a.value.pos s!"cannot infer the type of field `{f.name}` of `{what}`: add a suffix (e.g. `5u64`) or write `{d.name}<{", ".intercalate vars}>`"
    es := es.set! k (some (← elabExpr a.value (some (f.ty.subst σ))))
  -- fields left out: the written arguments are bound to temporaries in the order written,
  -- then each default in field order, in a scope holding only the earlier fields
  let mut dlets : List Stmt := []
  if order.length < fields.length then
    for (k, a) in order.zip args do
      let e := (es.getD k none).getD default
      let n ← freshTemp
      setRangeOf n e
      dlets := dlets ++ [.let a.pos n e.ty false e]
      es := es.set! k (some (.var e.ty n .own))
    for k in List.range fields.length do
      if order.contains k then continue
      let f := fields.getD k default
      let some dflt := defaults.getD k none
        | throwAt p s!"internal error: no default for `{f.name}` of `{what}`"
      let binds : List (String × Local) := (List.range k).filterMap fun j =>
        match es.getD j none with
        | some (.var t u .own) => some ((fields.getD j default).name, { uname := u, ty := t, kind := .val })
        | _ => none
      let saved := (← get).f
      modifyF fun fs => { fs with scopes := [binds], narrow := [] }
      let e ← elabExpr dflt (if closed f.ty σ then some (f.ty.subst σ) else none)
      modifyF fun fs => { fs with scopes := saved.scopes, narrow := saved.narrow }
      match Mono.matchTy vars σ f.ty e.ty with
      | some σ' => σ := σ'
      | none => throwAt dflt.pos s!"type mismatch: the default of `{f.name}` of `{what}` has type {e.ty}, expected {f.ty.subst σ}"
      let n ← freshTemp
      setRangeOf n e
      dlets := dlets ++ [.let dflt.pos n e.ty false e]
      es := es.set! k (some (.var e.ty n .own))
  let mut targs : List Ty := []
  for v in vars do
    match σ.lookup v with
    | some t =>
      checkTyArg p d.name v t
      targs := targs ++ [t]
    | none =>
      let how := if variant.isSome then s!"annotate the expected type (`val x: {d.name}<{", ".intercalate vars}> = ..`)"
        else s!"write `{d.name}<{", ".intercalate vars}>(..)` or annotate the expected type"
      throwAt p s!"cannot infer {v} in `{what}`: {how}"
  let t := Ty.adt d.name targs
  expectTy p exp t
  -- evaluation order is the order written: bind out-of-order arguments first
  let vals := es.toList.map (·.getD default)
  let build (xs : List Expr) : Expr := match variant with
    | some (v, _) => .construct t v xs
    | none => .record t d.name xs
  if !dlets.isEmpty then return .block t dlets (build vals)
  if order == List.range order.length then return build vals
  let mut lets : List Stmt := []
  let mut tmps : List (Nat × Expr) := []
  for (k, a) in order.zip args do
    let e := vals.getD k default
    let n ← freshTemp
    lets := lets ++ [.let a.pos n e.ty false e]
    tmps := tmps ++ [(k, .var e.ty n .own)]
  let xs := (List.range fields.length).map fun k => (tmps.lookup k).getD default
  pure (.block t lets (build xs))

partial def elabCopy (p : Pos) (recv : Syntax.Expr) (args : List Syntax.Arg) (exp : Option Ty) :
    ElabM Expr := do
  -- `e.copy(f = v)` on an enum payload variant under a smart cast (SPEC-v3 §1.2)
  if let .ident q x := recv then
    if let some l ← lookupLocalAt? q x then
      if let (some (.variant v), true) := ((← get).f.narrow.lookup l.uname, l.ty.isAdt) then
        return ← elabVariantCopy p l v args exp
  -- a heap record in a local is read in place: `copy` shares its unchanged heap fields
  let r ← elabFieldRecv recv
  -- a generic record (SPEC-v3 §3.2): its definition at the receiver's type arguments
  let (rn, dd) ← match RecordEnv.genericRecord? (← get).datas r.ty with
    | some dd => pure (dd.name, dd)
    | none =>
      let .record rn := r.ty | throwAt p s!"`copy` needs a record, a value class or an enum variant under a smart cast (`is E.V`), found {r.ty}"
      pure (rn, ← getData p rn)
  if (← capModelOf? rn).isSome || (← holdsCap? rn).isSome then
    throwAt p s!"cannot copy capability `{rn}`: a capability is affine (SPEC-v3 §4.4)"
  checkPrivate p dd none
  let heapRec ← heapRecE r.ty
  expectTy p exp r.ty
  let mut idxs : List Nat := []
  for a in args do
    let some n := a.name | throwAt a.pos "`copy` arguments must be named: `copy(field = value)`"
    let some k := dd.fields.findIdx? (·.name == n) | throwAt a.pos (Diag.withHelp? s!"record `{rn}` has no field `{n}`" (Diag.didYouMean? n (dd.fields.map (·.name))))
    if idxs.contains k then throwAt a.pos s!"field `{n}` is given twice"
    idxs := idxs ++ [k]
  -- the record copied: a heap record held in a local is read in place (not moved); any
  -- other receiver is evaluated into a temporary first
  let (tmpE, lets0) ← match heapRec, r with
    | true, .var .. => pure (r, [])
    | _, _ => do
      let tmp ← freshTemp
      pure (Expr.var r.ty tmp .own, [Stmt.let p tmp r.ty false r])
  let mut lets : List Stmt := lets0
  let mut given : List (Nat × Expr) := []
  let sorted := idxs == idxs.mergeSort (· ≤ ·)
  for (k, a) in idxs.zip args do
    let f := dd.fields.getD k default
    let e ← elabExpr a.value (some f.ty)
    if sorted then given := given ++ [(k, e)]
    else
      let n ← freshTemp
      setRangeOf n e
      lets := lets ++ [.let a.pos n f.ty false e]
      given := given ++ [(k, .var f.ty n .own)]
  -- an unchanged heap field is shared (SPEC-v3 §2.3): the copy and the original each hold a
  -- reference
  let basePl? : Option Place := match tmpE with
    | .var t n m => some (.var t n m)
    | _ => none
  let mut fs : List Expr := []
  for (k, f) in (List.range dd.fields.length).zip dd.fields do
    match given.lookup k with
    | some e => fs := fs ++ [e]
    | none =>
      if f.ty.isHeap then
        let some bp := basePl? | throwAt p "internal error: copy without a base place"
        fs := fs ++ [.sliceOp f.ty p .bufShare [.field f.ty bp rn f.name k] [] false]
      else if ← heapRecE f.ty then
        throwAt p s!"not implemented yet: `copy` that keeps the field `{f.name}` of type {f.ty}, a record holding heap values (give it a new value)"
      else fs := fs ++ [.field f.ty tmpE rn f.name k]
  -- a value class's copy goes through its checked constructor (SPEC-v3 §1.2)
  let some (.data sd) ← findDecl? rn | throwAt p s!"internal error: no declaration of `{rn}`"
  if sd.isValue && !sd.requires.isEmpty then
    return .block r.ty lets (← mkValueNew p rn fs)
  pure (.block r.ty lets (.record r.ty rn fs))

/-- `x.copy(f = v)` where `x` is smart-cast to the payload variant `v` (SPEC-v3 §1.2): the
variant `v` with the given fields replaced; its type is the enum's. -/
partial def elabVariantCopy (p : Pos) (l : Local) (v : Nat) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM Expr := do
  let d ← enumDefOf p l.ty
  let vd := d.variants.getD v default
  expectTy p exp l.ty
  let mut idxs : List Nat := []
  for a in args do
    let some n := a.name | throwAt a.pos "`copy` arguments must be named: `copy(field = value)`"
    let some k := vd.fields.findIdx? (·.name == n)
      | throwAt a.pos s!"variant `{vd.name}` has no field `{n}`"
    if idxs.contains k then throwAt a.pos s!"field `{n}` is given twice"
    idxs := idxs ++ [k]
  let xE := Expr.var l.ty l.uname l.mode
  let mut lets : List Stmt := []
  let mut given : List (Nat × Expr) := []
  for (k, a) in idxs.zip args do
    let f := vd.fields.getD k default
    let e ← elabExpr a.value (some f.ty)
    let n ← freshTemp
    setRangeOf n e
    lets := lets ++ [.let a.pos n f.ty false e]
    given := given ++ [(k, .var f.ty n .own)]
  let xP := Place.var l.ty l.uname l.mode
  let mut fs : List Expr := []
  for (f, k) in vd.fields.zipIdx do
    match given.lookup k with
    | some e => fs := fs ++ [e]
    | none =>
      -- a kept heap field is a second reference (SPEC-v3 §2.3)
      if ← heapTyE f.ty then fs := fs ++ [← shareOwned p (.variantField f.ty xP v k)]
      else fs := fs ++ [.variantField f.ty xE v k]
  pure (.block l.ty lets (.construct l.ty v fs))

partial def elabIntrinsic (p : Pos) (op : Intrinsic) (args : List Syntax.Arg) (exp : Option Ty) :
    ElabM Expr := do
  if args.any (·.name.isSome) then throwAt p s!"`{op.name}` takes positional arguments"
  if op == .uabs then
    -- `uabs(x)`: `|x|` of a signed `x` as the unsigned type of its width (SPEC-v2 §2.1)
    let [a] := args.map (·.value) | throwAt p s!"`uabs` takes 1 argument, got {args.length}"
    let a' ← elabExpr a none
    let .sint w := a'.ty | throwAt p s!"`uabs` needs a signed integer, found {a'.ty}"
    expectTy p exp (.uint w)
    return .intrinsic (.uint w) .uabs [a']
  let [a, b] := args.map (·.value) | throwAt p s!"`{op.name}` takes 2 arguments, got {args.length}"
  match op with
  | .mulHi | .mulWide =>
    let opExp ← match op, exp with
      | .mulWide, some (.uint w) => match widthHalf? w with
        | some h => pure (some (Ty.uint h))
        | none => throwAt p "type mismatch: `mulWide` cannot produce U8"
      | .mulWide, some (.sint w) => match widthHalf? w with
        | some h => pure (some (Ty.sint h))
        | none => throwAt p "type mismatch: `mulWide` cannot produce I8"
      | .mulWide, some t => throwAt p s!"type mismatch: expected {t}, found the result of `mulWide`"
      | _, e => pure e
    let (a', b') ← elabPair a b (if opExp.any (·.isVec) then none else opExp)
    if untypedDiv a' && untypedDiv b' then return a'
    if a'.ty.isVec || b'.ty.isVec then return ← elabPrimOn p op.name [a', b'] exp
    if let .sint w := a'.ty then
      let some w2 := w.double? | throwAt p s!"`{op.name}` is not supported on I128"
      let (op', rt) := if op == .mulHi then (Intrinsic.smulHi, a'.ty) else (.smulWide, .sint w2)
      expectTy p exp rt
      return .intrinsic rt op' [a', b']
    let some w := a'.ty.width? | throwAt p s!"`{op.name}` needs integers, found {a'.ty}"
    let some w2 := w.double? | throwAt p s!"`{op.name}` is not supported on U128"
    let rt := if op == .mulHi then a'.ty else .uint w2
    expectTy p exp rt
    pure (.intrinsic rt op [a', b'])
  | .rotl | .rotr =>
    let x ← elabExpr a exp
    if untypedDiv x then
      let _ ← elabExpr b none
      return x
    if x.ty.isVec then return ← elabPrimMixed p op.name .call [.inr x, .inl b] exp
    unless x.ty.isUInt do throwAt p s!"`{op.name}` needs an unsigned integer, found {x.ty}"
    let k ← elabAmount b x.ty
    pure (.intrinsic x.ty op [x, k])
  | .smulHi | .smulWide | .uabs => throwAt p s!"internal: `{op.name}` by name"

/-- Apply the registry primitive `name` (`Clever/Prim.lean`). An argument is either source
(`inl`: an expression that takes its type from context is typed by the primitive) or already
elaborated (`inr`). Arguments the primitive declares constant are folded into it. -/
partial def elabPrimMixed (p : Pos) (name : String) (form : Prim.Form)
    (args : List (Sum Syntax.Expr Expr)) (exp : Option Ty) (what : String := "")
    (unknown : String := "") (unknownLazy : Option (Unit → String) := none) : ElabM Expr := do
  let what := if what.isEmpty then s!"`{name}`" else what
  -- `shuffle2(a, b, [1, 2, 3, 0])`: the indices are separate constant arguments (§7.1)
  if name == "shuffle" || name == "shuffle2" then
    for a in args do
      if let .inl (.arrayLit q es) := a then
        let ix := ", ".intercalate (es.map fun
          | .intLit _ v _ => toString v
          | _ => "…")
        let call := if name == "shuffle" then s!"a.shuffle({ix})" else s!"shuffle2(a, b, {ix})"
        throwAt q s!"the indices of `{name}` are separate constant arguments, not an array: write `{call}` (SPEC-v1 §7.1)"
  let pre : List (Option Expr × Option Nat) ← args.mapM fun
    | .inr e => do pure (some e, ← constNat? e)
    | .inl s => do
      if needsContext s then
        pure (none, match s with | .intLit _ v _ => some v | _ => none)
      else
        let e ← elabExpr s none
        pure (some e, ← constNat? e)
  let infos := pre.map fun (e?, c) => ({ ty := e?.map (·.ty), const := c } : Prim.ArgInfo)
  -- `eor3` of three `U64` (SPEC-v1 §7.1): `(a ^ b) ^ c`, no primitive
  if name == "eor3" && form == .call && args.length == 3 &&
      infos.any (·.ty == some .u64) && infos.all (fun i => i.ty == some .u64 || i.ty.isNone) then
    let es ← (args.zip pre).mapM fun (a, (e?, _)) => match e?, a with
      | some e, _ => pure e
      | none, .inl s => elabExpr s (some .u64)
      | none, .inr e => pure e
    if let [a, b, c] := es then
      expectTy p exp .u64
      return .binary .u64 p .bxor (.binary .u64 p .bxor a b) c
  match Prim.typeOf name form infos with
  | none =>
    -- `unknownLazy`: the message is built only here, when it is the error
    if let some u := unknownLazy then throwAt p (u ())
    unless unknown.isEmpty do throwAt p unknown
    let tys := ", ".intercalate (infos.map fun i => (i.ty.map toString).getD "an integer literal")
    throwAt p s!"{what} is not defined for these operands ({tys})"
  | some (.error m) => throwAt p m
  | some (.ok t) =>
    unless t.argTys.length == args.length && t.constArgs.length == args.length do
      throwAt p s!"internal error: primitive {t.prim.name} typed {t.argTys.length} of {args.length} arguments"
    let mut run : List Expr := []
    for ((a, (e?, _)), (ty, isConst)) in (args.zip pre).zip (t.argTys.zip t.constArgs) do
      if isConst then continue
      let e ← match e?, a with
        | some e, .inl s =>
          unless e.ty == ty do throwAt s.pos s!"type mismatch: expected {ty}, found {e.ty}"
          pure e
        | some e, .inr _ =>
          unless e.ty == ty do throwAt p s!"type mismatch in {what}: expected {ty}, found {e.ty}"
          pure e
        | none, .inl s => elabExpr s (some ty)
        | none, .inr e => pure e
      run := run ++ [e]
    expectTy p exp t.ret
    pure (.prim t.ret t.prim run)

partial def elabPrim (p : Pos) (name : String) (form : Prim.Form) (args : List Syntax.Expr)
    (exp : Option Ty) (what : String := "") : ElabM Expr :=
  elabPrimMixed p name form (args.map .inl) exp what

partial def elabPrimOn (p : Pos) (name : String) (args : List Expr) (exp : Option Ty) :
    ElabM Expr :=
  elabPrimMixed p name .call (args.map .inr) exp

-- #### `Buf<T>` and `Bytes` (SPEC-v3 §2.2, owner `bytes`)

/-- `Buf<T>.withCapacity(n)`, `Buf<T>.zeros(n)` (and `Bytes.…`). -/
partial def elabBufStatic (p : Pos) (et : Ty) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM Expr := do
  let bt := Ty.buf et
  match m, args.map (·.value) with
  | "withCapacity", [n] =>
    let n' ← elabExpr n (some .u64)
    expectTy p exp bt
    pure (.sliceOp bt p .bufWithCap [] [n'] false)
  | "zeros", [n] =>
    if ← heapTyE et then
      throwAt p s!"`{bt}.zeros(n)`: a heap element has no zero value; use `{bt}.withCapacity(n)` and `push`, or `resize(n, fill)`"
    if ← tyHasValueReq p et then throwAt p (zerosMsg bt)
    if let some en := Ty.noZeroEnum? (← get).datas et then throwAt p (zerosEnumMsg bt en)
    let n' ← elabExpr n (some .u64)
    expectTy p exp bt
    pure (.sliceOp bt p .bufZeros [] [n'] false)
  | _, _ =>
    throwAt p s!"unknown constructor `{bt}.{m}`: `{bt}()`, `{bt}.withCapacity(n)` and `{bt}.zeros(n)` exist"

/-- `pushLe32` ↦ `(false, w32)`, `pushBe128` ↦ `(true, w128)`. -/
partial def bufPushInt? (m : String) : Option (Bool × Width) :=
  [Width.w16, .w32, .w64, .w128].findSome? fun w =>
    if m == s!"pushLe{w.bits}" then some (false, w)
    else if m == s!"pushBe{w.bits}" then some (true, w) else none

/-- The methods of a `Buf` place (`push`, `append`, `resize`, `truncate`, `clear`, `share`,
`pushLe…`/`pushBe…`) and `toBuf()` of a slice or array place; `none`: not one of them. -/
partial def elabBufMethod (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) (thisTy? : Option Ty := none) : ElabM (Option Expr) := do
  let names := ["push", "append", "resize", "resizeUninit", "truncate", "clear", "share", "toBuf",
    "swap", "swapWith", "makeUnique"]
  unless names.contains m || (bufPushInt? m).isSome do return none
  if let some t := thisTy? then
    if m == "toBuf" then
      unless t.isBuf || t.isSlice ||
          ((t matches .array ..) && (← lookupLocalAt? recv.pos "this").all (·.ty.option?.isNone)) do
        return none
    else if m == "share" then
      if t.isSlice || (!t.isBuf && ((← capInTy? t).isSome || t == .record "Perm")) then
        return none
    else
      unless t.isBuf || (t == .slice .u8 && (← hiddenErr? p m).isNone) do return none
  -- `swap` is also a method of `Atomic<T>` and may be a member or extension of other types:
  -- only a `Buf` place is taken here
  if m == "swap" || m == "swapWith" || m == "makeUnique" then
    let st ← get
    let isBuf ← if ← isPlaceSyntax recv then
        tryCatch (do pure (← elabPlaceExpr recv).1.ty.isBuf) (fun _ => pure false)
      else pure false
    set st
    unless isBuf do return none
  let vals := args.map (·.value)
  if m == "toBuf" then
    unless ← isPlaceSyntax recv do
      throwAt p "`toBuf()` copies a slice or array place (a variable, a parameter, or `X.sub(..)`)"
    let (pl, _) ← elabPlaceExpr recv
    let some et := pl.elemTy? | throwAt p s!"`toBuf()` needs a slice or an array, found {pl.ty}"
    if et.isSlice || et.isTupleLike || et == .unit then
      throwAt p s!"`toBuf()` of elements of type {et}"
    unless vals.isEmpty do throwAt p "`toBuf` takes no arguments"
    expectTy p exp (.buf et)
    return some (.sliceOp (.buf et) p .bufOfSlice [pl] [] false)
  unless ← isPlaceSyntax recv do
    throwAt p s!"`{m}` needs a Buf variable or parameter"
  let (pl, k) ← elabPlaceExpr recv
  if m == "share" && !pl.ty.isBuf && !pl.ty.isSlice && (← capInTy? pl.ty).isNone &&
      pl.ty != .record "Perm" then
    -- `x.share()` of a heap record or heap enum (SPEC-v3 §2.3); of any other value, a copy
    -- (SPEC-v3 §2.13: code over values of any type, such as a wide map's, shares them).
    -- A generic `T` has `share()` only under the bound `T: Share` (SPEC-v3 §2.3).
    unless vals.isEmpty do throwAt p "`share` takes no arguments"
    let tvs := Ty.tvarsOf pl.ty
    if !tvs.isEmpty then
      unless ← implements pl.ty "Share" do
        match pl.ty with
        | .tvar u => throwAt p s!"cannot call `share()` on `{u}` without the bound `{u}: Share`"
        | _ =>
          let missing := (← tvs.filterM fun u => return !(← implements (.tvar u) "Share")).eraseDups
          let bs := ", ".intercalate (missing.map fun u => s!"`{u}: Share`")
          throwAt p s!"cannot call `share()` on `{pl.ty}` without the bound {bs}"
    expectTy p exp pl.ty
    return some (← shareOwned p pl)
  if m == "share" && pl.ty.isBuf then
    -- a whole buffer, or a `Buf` element of a `Buf` (SPEC-v3 §2.13)
    unless vals.isEmpty do throwAt p "`share` takes no arguments"
    expectTy p exp pl.ty
    return some (.sliceOp pl.ty p .bufShare [pl] [] false)
  let .buf et := pl.ty
    | if pl.ty == .slice .u8 && m != "share" then
        throwAt p s!"cannot grow `{displayName pl.root}` with `{m}`: `&mut Bytes` is a byte view of fixed length; declare the parameter `&mut Buf<U8>` to grow it"
      else throwAt p s!"`{m}` needs a Buf (`Bytes`, `Buf<T>`), found {pl.ty}"
  -- a variable, a parameter, or a field of a record held in one (SPEC-v3 §2.3)
  let rec wholeBuf : Place → Bool
    | .var .. => true
    | .field _ b .. | .variantField _ b _ _ => wholeBuf b
    -- an element of a `Buf` of buffers (SPEC-v3 §2.13) or of a fixed array of them
    | .index _ _ b _ _ => (b.ty.isBuf || b.ty matches .array ..) && wholeBuf b
    | _ => false
  unless wholeBuf pl do
    throwAt p s!"`{m}` needs a whole Buf variable, parameter or record field"
  let needWritable : ElabM Unit :=
    match k with
    | some .var | some (.param .refMut) => pure ()
    | k => throwAt p s!"cannot change `{displayName pl.root}` with `{m}`: it is {describeKind k}"
  let arity (n : Nat) (form : String) : ElabM Unit :=
    unless vals.length == n do throwAt p s!"`{m}` takes {n} argument{if n == 1 then "" else "s"}: `{form}`"
  match m with
  | "share" =>
    arity 0 "b.share()"
    expectTy p exp pl.ty
    pure (some (.sliceOp pl.ty p .bufShare [pl] [] false))
  | "push" =>
    needWritable; arity 1 "b.push(v)"
    let v' ← elabExpr (vals.headD default) (some et)
    expectTy p exp .unit
    pure (some (.sliceOp .unit p .bufPush [pl] [v'] false))
  | "append" =>
    needWritable; arity 1 "b.append(s)"
    let src := vals.headD default
    -- a value that is not a place (a literal `b"..."`, a call's result) is appended from a
    -- temporary that the block around the append owns (and drops)
    if !(← isPlaceSyntax src) then
      let e ← elabExpr src (some pl.ty)
      unless e.ty == pl.ty do
        throwAt src.pos s!"`append` copies from a slice, array or Buf place (a variable, a parameter, or `X.sub(..)`), or a value of type {pl.ty}; found {e.ty}"
      let n ← freshTemp
      expectTy p exp .unit
      return some (.block .unit [.let p n e.ty false e]
        (.sliceOp .unit p .bufAppend [pl, .var e.ty n .own] [] false))
    let (sp, _) ← elabPlaceExpr src
    let some st := sp.elemTy? | throwAt src.pos s!"`append` needs a slice, an array or a Buf, found {sp.ty}"
    unless st == et do
      throwAt src.pos s!"type mismatch: `append` adds elements of type {et}, the source has {st}"
    if sp.root == pl.root then
      throwAt p s!"`append`: the source is `{displayName pl.root}` itself; append a `share()` of it (`val c = {displayName pl.root}.share()`) or a copy"
    expectTy p exp .unit
    pure (some (.sliceOp .unit p .bufAppend [pl, sp] [] false))
  | "resize" =>
    needWritable; arity 2 "b.resize(n, fill)"
    let n' ← elabExpr (vals.headD default) (some .u64)
    let f' ← elabExpr (vals.getD 1 default) (some et)
    expectTy p exp .unit
    pure (some (.sliceOp .unit p .bufResize [pl] [n', f'] false))
  | "resizeUninit" =>
    -- SPEC-v3 §11.4: compiled code may leave the new slots unfilled (`bufResizeUninit`)
    forbidUnsafeCtx p "`resizeUninit`"
    unless (← get).f.inUnsafe do
      throwAt p "`resizeUninit` leaves slots unfilled: use it in `unsafe { .. }` or an `unsafe fun` (SPEC-v3 §11.4)"
    needWritable; arity 2 "b.resizeUninit(n, fill)"
    let n' ← elabExpr (vals.headD default) (some .u64)
    let f' ← elabExpr (vals.getD 1 default) (some et)
    expectTy p exp .unit
    pure (some (.sliceOp .unit p .bufResizeUninit [pl] [n', f'] false))
  | "truncate" =>
    needWritable; arity 1 "b.truncate(n)"
    let n' ← elabExpr (vals.headD default) (some .u64)
    expectTy p exp .unit
    pure (some (.sliceOp .unit p .bufTruncate [pl] [n'] false))
  | "clear" =>
    needWritable; arity 0 "b.clear()"
    expectTy p exp .unit
    pure (some (.sliceOp .unit p .bufTruncate [pl] [.lit .u64 0] false))
  | "makeUnique" =>
    -- detach a shared buffer in place so subsequent writes skip CoW checks
    needWritable; arity 0 "b.makeUnique()"
    expectTy p exp .unit
    pure (some (.sliceOp .unit p .bufSwap [pl] [] false))
  | "swap" =>
    -- the elements move, no reference count changes (SPEC-v3 §2.13)
    needWritable; arity 2 "b.swap(i, j)"
    let i' ← elabExpr (vals.headD default) (some .u64)
    let j' ← elabExpr (vals.getD 1 default) (some .u64)
    expectTy p exp .unit
    pure (some (.sliceOp .unit p .bufSwap [pl] [i', j'] true))
  | "swapWith" =>
    -- `a.swapWith(i, b, j)`: exchanges `a[i]` and `b[j]` of two buffers with different
    -- roots; a move, as `swap` (SPEC-v3 §2.13)
    needWritable; arity 3 "a.swapWith(i, b, j)"
    let i' ← elabExpr (vals.headD default) (some .u64)
    let other := vals.getD 1 default
    unless ← isPlaceSyntax other do
      throwAt p "`swapWith`: the second buffer must be a Buf variable or parameter"
    let (ql, qk) ← elabPlaceExpr other
    unless ql.ty == pl.ty do
      throwAt p s!"`swapWith`: both buffers must have one type, found {pl.ty} and {ql.ty}"
    unless wholeBuf ql do
      throwAt p "`swapWith` needs a whole Buf variable, parameter or record field"
    match qk with
    | some .var | some (.param .refMut) => pure ()
    | k => throwAt p s!"cannot change `{displayName ql.root}` with `swapWith`: it is {describeKind k}"
    if ql.root == pl.root then
      throwAt p s!"`swapWith`: both buffers are `{displayName pl.root}`; use `b.swap(i, j)` within one buffer"
    let j' ← elabExpr (vals.getD 2 default) (some .u64)
    expectTy p exp .unit
    pure (some (.sliceOp .unit p .bufSwap [pl, ql] [i', j'] true))
  | _ =>
    let some (be, w) := bufPushInt? m | throwAt p s!"unknown method `{m}`"
    needWritable; arity 1 s!"b.{m}(v)"
    unless et == .u8 do throwAt p s!"`{m}` needs a byte buffer (`Bytes`), found {pl.ty}"
    let v' ← elabExpr (vals.headD default) (some (.uint w))
    expectTy p exp .unit
    pure (some (.sliceOp .unit p (.bufPushInt w be) [pl] [v'] false))

-- #### Buffer reads with optional results and comparisons (SPEC-v3 §2.2)
-- These are desugared to ordinary surface code over the v1 slice operations and elaborated
-- like it, so every backend and the Lean model get them from what they already have.

/-- The type a local name stands for: its payload `T` after a smart cast `x != null` of a
`T?` (SPEC-v3 §1.2, §1.8: a heap payload is used in place), its declared type otherwise. -/
partial def localViewTy (l : Local) : ElabM Ty := do
  match (← get).f.narrow.lookup l.uname, l.ty.option? with
  | some .unwrapped, some t => pure t
  | _, _ => pure l.ty

/-- Is `e` a local smart-cast from `T?` to its payload? -/
partial def smartCastLocal? (e : Syntax.Expr) : ElabM Bool := do
  let .ident q n := e | return false
  let some l ← lookupLocalAt? q n | return false
  pure ((← get).f.narrow.lookup l.uname == some .unwrapped && l.ty.option?.isSome)

/-- Is `e` a variable or parameter holding a `Buf` or a slice (a place the desugarings
below may name twice)? -/
partial def bufPlaceSyntax? (e : Syntax.Expr) : ElabM Bool := do
  match e with
  | .ident p n =>
    match ← lookupLocalAt? p n with
    | some l => do let t ← localViewTy l; pure (t.isBuf || t.isSlice)
    | none => pure false
  | .field .. => bufFieldSyntax? e
  | _ => pure false

/-- The type of a `Buf` or slice place: a local, or a `Buf` field of a record held in one. -/
partial def bufPlaceTy? (e : Syntax.Expr) : ElabM (Option Ty) := do
  match e with
  | .ident p n => (← lookupLocalAt? p n).mapM localViewTy
  | .field .. =>
    unless ← bufFieldSyntax? e do return none
    let st ← get
    let t ← tryCatch (do pure (some (← elabPlaceExpr e).1.ty)) (fun _ => pure none)
    set st
    pure t
  | _ => pure none

/-- `r.f` (or `r.g.f`) with `r` a local and `f` a `Buf` field: a Buf place inside a record
(SPEC-v3 §2.3). -/
partial def bufFieldSyntax? (e : Syntax.Expr) : ElabM Bool := do
  let rec rooted : Syntax.Expr → ElabM Bool
    | .ident p n => do pure (← lookupLocalAt? p n).isSome
    | .field _ b _ | .index _ b _ => rooted b
    | _ => pure false
  let .field _ b _ := e | return false
  unless ← rooted b do return false
  -- through elements of fixed arrays only (an element of a fixed array of heap values is a
  -- place, SPEC-v3 §2.3; a `Buf` element's field keeps its own rules)
  let rec viaBufElem : Place → Bool
    | .index _ _ b _ _ => !(b.ty matches .array ..) || viaBufElem b
    | .field _ b .. | .variantField _ b .. => viaBufElem b
    | _ => false
  let st ← get
  let t ← tryCatch (do let pl := (← elabPlaceExpr e).1; pure (if viaBufElem pl then none else some pl.ty))
    (fun _ => pure none)
  set st
  pure (t.any (·.isBuf))

/-- An expression that can write no variable: names, literals, fields, elements, operators. -/
partial def quietSyntax : Syntax.Expr → Bool
  | .intLit .. | .floatLit .. | .boolLit .. | .unitLit _ | .strLit _ _ [] | .bytesLit .. | .null _
  | .ident .. => true
  | .unary _ _ a | .field _ a _ | .tupleField _ a _ => quietSyntax a
  | .binary _ _ a b | .index _ a b => quietSyntax a && quietSyntax b
  | _ => false

/-- The desugarings below name the place `e` several times. When an index in it has effects, or
one of `later` (evaluated after `e`) may change a variable an index reads, every index is bound
once, in order, first: the bindings and the place with their names. -/
partial def hoistIndices (e : Syntax.Expr) (later : List Syntax.Expr) :
    List Syntax.Stmt × Syntax.Expr :=
  let rec indices : Syntax.Expr → List Syntax.Expr
    | .index _ b i => indices b ++ [i]
    | .field _ b _ => indices b
    | _ => []
  let fixed : Syntax.Expr → Bool
    | .intLit .. => true
    | .ident _ n => n.startsWith "ix$"
    | _ => false
  let ixs := (indices e).filter (!fixed ·)
  if ixs.isEmpty || (ixs.all quietSyntax && later.all quietSyntax) then ([], e) else
  let rec go (e : Syntax.Expr) (k : Nat) : List Syntax.Stmt × Syntax.Expr × Nat :=
    match e with
    | .index q b i =>
      let (ss, b', k) := go b k
      if fixed i then (ss, .index q b' i, k) else
      -- (named by its place too: the bindings of both operands are in one block)
      let n := s!"ix${q.line}_{q.col}_{k}"
      let ty := if needsContext i then some (Syntax.TypeExpr.named q "U64") else none
      (ss ++ [.valDecl q n ty i], .index q b' (.ident q n), k + 1)
    | .field q b f => let (ss, b', k) := go b k; (ss, .field q b' f, k)
    | e => ([], e, k)
  let (ss, e', _) := go e 0
  (ss, e')

/-- `r`, the elaborated comparison of the operands `a op b`: `a`, when it is a place read in place
after `b` is evaluated, may not be written by `b` (as an argument that a later one modifies). -/
partial def leftUnchanged (p : Pos) (op : String) (a b : Syntax.Expr) (r : Expr) : ElabM Expr := do
  if quietSyntax b then return r
  let rec root? : Syntax.Expr → Option (Pos × String)
    | .ident q n => some (q, n)
    | .index _ b _ | .field _ b _ => root? b
    | _ => none
  let some (q, n) := root? a | return r
  let some l ← lookupLocalAt? q n | return r
  if writesRootE l.uname r && (← isPlaceSyntax a) then
    throwAt p s!"`{n}` is compared by `{op}` and modified by the right operand; bind the right operand to a `val` first"
  pure r

/-- A `String` place read as the place of its bytes (SPEC-v3 §2.2). -/
partial def strView : Place → Place
  | .var .str n m => .var (.buf .u8) n m
  | pl => pl

/-- The element type of a `Buf` or slice type. -/
partial def tyElem? : Ty → Option Ty
  | .buf e | .slice e => some e
  | _ => none

/-- The type of `e` without keeping its elaboration (`none` if it does not elaborate). -/
partial def peekTy? (e : Syntax.Expr) : ElabM (Option Ty) := do
  -- a local: its type (a borrowed heap value would not be readable as a value; a borrowed
  -- `Bytes` is a byte view, whose impls are `Bytes`'s)
  if let .ident p n := e then
    if let some l ← lookupLocalAt? p n then
      if (← heapTyE l.ty) || l.ty == .slice .u8 then
        return some (if l.ty == .slice .u8 then .buf .u8 else l.ty)
  let st ← get
  -- the same expression in the same scopes, looked at before (`St.peekMemo`)
  let pos := e.pos
  if let some h := st.peekMemo.find? fun h => h.pos == pos && samePtr h.e e &&
      samePtr h.scopes st.f.scopes && samePtr h.narrow st.f.narrow && samePtr h.tsubst st.tsubst &&
      h.tupleOk == st.f.tupleOk then
    return some h.ty
  -- only the type is wanted: a heap field read as a value is not an error here
  modify fun s => { s with peeking := true }
  let t ← tryCatch (do let r ← elabExpr e none; pure (some r.ty)) (fun _ => pure none)
  -- nothing of this elaboration is kept but what it found out about types
  let s ← get
  let memo := match t with
    | some ty => { pos, e, scopes := st.f.scopes, narrow := st.f.narrow, tsubst := st.tsubst,
                   tupleOk := st.f.tupleOk, ty } :: s.peekMemo
    | none => s.peekMemo
  set { st with peekMemo := memo, capMemo := s.capMemo, tyMemo := s.tyMemo }
  pure t

/-- An element `e` (an index place of a `Buf` with elements of type `et`) read as a value:
a second reference for a heap element (SPEC-v3 §2.13), the element itself otherwise. -/
partial def elemReadSyntax (p : Pos) (et : Ty) (e : Syntax.Expr) : ElabM Syntax.Expr := do
  if ← heapTyE et then pure (.methodCall p e "share$" []) else pure e

/-- `getLe32` ↦ `(false, w32)`, `getBe16` ↦ `(true, w16)`. -/
partial def bufGetInt? (m : String) : Option (Bool × Width) :=
  [Width.w16, .w32, .w64, .w128].findSome? fun w =>
    if m == s!"getLe{w.bits}" then some (false, w)
    else if m == s!"getBe{w.bits}" then some (true, w) else none

/-- `b.get(i)`, `b.pop()`, `b.getLe32(off)` (…`getBe128`) and `a.compareTo(b)` on a `Buf`
or slice variable (SPEC-v3 §2.2); `none`: not one of them. -/
partial def elabBufRead? (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) (thisTy? : Option Ty := none) : ElabM (Option Expr) := do
  unless m == "get" || m == "pop" || m == "copyRange" || m == "compareTo" || m == "isUtf8" ||
      (bufGetInt? m).isSome do
    return none
  if m == "pop" && thisTy?.any (!·.isBuf) then return none
  unless ← bufPlaceSyntax? recv do
    -- a receiver that is not a place (`mk().getLe32(0u64)`, `b"ab".compareTo(o)`): bound to a
    -- local first, then read like one (SPEC-v3 §1.2: a method resolves by the receiver's
    -- type, the same in every position)
    if thisTy?.isSome || needsContext recv then return none
    let some t ← peekTy? recv | return none
    unless t.isBuf do return none
    let tmp := s!"recv$b{p.line}_{p.col}"
    -- an element of a `Buf` of buffers is bound to a second reference (SPEC-v3 §2.13)
    let v ← if recv matches .index .. then
        if ← isPlaceSyntax recv then pure (.methodCall p recv "share$" []) else pure recv
      else pure recv
    let bind : Syntax.Stmt :=
      if m == "pop" then .varDecl p tmp none v else .valDecl p tmp none v
    return some (← elabExpr (.block p [bind, .expr p (.methodCall p (.ident p tmp) m args)]) exp)
  -- (`compareTo` binds the indices of both operands, `bufCompareSyntax`)
  if m != "compareTo" then
    let (ixs, recv') := hoistIndices recv (args.map (·.value))
    unless ixs.isEmpty do
      return some (← elabExpr (.block p (ixs ++ [.expr p (.methodCall p recv' (m ++ "$") args)])) exp)
  if m == "isUtf8" then
    -- `b.isUtf8()`: whether `String(b)` would succeed (SPEC-v3 §2.2)
    unless args.isEmpty do throwAt p "`isUtf8` takes no arguments"
    return some (← elabExpr (.call p "strIsUtf8" [.mk p none recv]) exp)
  let rp := recv.pos
  let some lty ← bufPlaceTy? recv | return none
  let vals := args.map (·.value)
  let I (x : String) : Syntax.Expr := .ident p x
  let N (k : Nat) : Syntax.Expr := .intLit p k (some .u64)
  let len : Syntax.Expr := .field rp recv "len"
  let some et := tyElem? lty | return none
  match m with
  | "get" =>
    -- `{ val i = arg; if (i < b.len) Some(b[i]) else null }`
    let [i] := vals | throwAt p "`get` takes 1 argument: `b.get(i)`"
    let elt ← elemReadSyntax p et (.index p recv (I "get$i"))
    let body : Syntax.Expr := .block p [
      .valDecl p "get$i" (some (.named p "U64")) i,
      .expr p (.ifE p (.binary p .lt (I "get$i") len)
        (.call p "Some" [.mk p none elt]) (some (.null p)))]
    some <$> elabExpr body (some (exp.getD (.adt "Option" [et])))
  | "pop" =>
    -- `{ val n = b.len; if (n > 0) { val x = b[n - 1]; b.truncate(n - 1); Some(x) } else null }`
    unless vals.isEmpty do throwAt p "`pop` takes no arguments"
    unless lty.isBuf do throwAt p s!"`pop` needs a Buf (`Bytes`, `Buf<T>`), found {lty}"
    let body : Syntax.Expr := .block p [
      .valDecl p "pop$n" none len,
      .expr p (.ifE p (.binary p .gt (I "pop$n") (N 0))
        (.block p [
          .valDecl p "pop$x" none (← elemReadSyntax p et (.index p recv (.binary p .sub (I "pop$n") (N 1)))),
          .expr p (.methodCall p recv "truncate$" [.mk p none (.binary p .sub (I "pop$n") (N 1))]),
          .expr p (.call p "Some" [.mk p none (I "pop$x")])])
        (some (.null p)))]
    some <$> elabExpr body (some (exp.getD (.adt "Option" [et])))
  | "copyRange" =>
    -- `{ val o = off; val n = cnt; if (o <= b.len && n <= b.len - o) Some(b.sub(o, n).toBuf())
    --    else null }`: a new buffer (SPEC-v3 §2.2), `None` out of range
    let [o, n] := vals | throwAt p "`copyRange` takes 2 arguments: `b.copyRange(off, n)`"
    let body : Syntax.Expr := .block p [
      .valDecl p "cr$o" (some (.named p "U64")) o,
      .valDecl p "cr$n" (some (.named p "U64")) n,
      .expr p (.ifE p (.binary p .and (.binary p .le (I "cr$o") len)
          (.binary p .le (I "cr$n") (.binary p .sub len (I "cr$o"))))
        (.call p "Some" [.mk p none
          (.methodCall p (.methodCall p recv "sub$" [.mk p none (I "cr$o"), .mk p none (I "cr$n")]) "toBuf$" [])])
        (some (.null p)))]
    some <$> elabExpr body (some (exp.getD (.adt "Option" [.buf et])))
  | "compareTo" =>
    let [o] := vals | throwAt p "`compareTo` takes 1 argument: `a.compareTo(b)`"
    expectTy p exp (.sint .w32)
    let r ← elabExpr (← bufCompareSyntax p none recv o (bytes := et == .u8)) (some (.sint .w32))
    some <$> leftUnchanged p "compareTo" recv o r
  | _ =>
    let some (be, w) := bufGetInt? m | return none
    let [o] := vals | throwAt p s!"`{m}` takes 1 argument: `b.{m}(off)`"
    unless et == .u8 do throwAt p s!"`{m}` reads bytes, found {lty}"
    let k := w.bits / 8
    -- `{ val o = off; if (o <= b.len && k <= b.len - o) Some(b.loadLe<w>(o)) else null }`
    let load (bits : Nat) (off : Syntax.Expr) : Syntax.Expr :=
      .methodCall p recv ((if be then "loadBe" else "loadLe") ++ toString bits ++ "$") [.mk p none off]
    -- 128 bits: two 64-bit loads (the v1 loads stop at 64)
    let value : Syntax.Expr := if w != .w128 then load w.bits (I "get$o") else
      let lo := load 64 (if be then .binary p .add (I "get$o") (N 8) else I "get$o")
      let hi := load 64 (if be then I "get$o" else .binary p .add (I "get$o") (N 8))
      .binary p .bor (.methodCall p lo "toU128$" [])
        (.binary p .shl (.methodCall p hi "toU128$" []) (.intLit p 64 (some .u128)))
    let body : Syntax.Expr := .block p [
      .valDecl p "get$o" (some (.named p "U64")) o,
      .expr p (.ifE p (.binary p .and (.binary p .le (I "get$o") len)
          (.binary p .le (N k) (.binary p .sub len (I "get$o"))))
        (.call p "Some" [.mk p none value])
        (some (.null p)))]
    some <$> elabExpr body (some (exp.getD (.adt "Option" [.uint w])))

/-- The lexicographic comparison of two buffers or byte views as surface code: with
`op = none` the `I32` `-1`, `0` or `1` of `a.compareTo(b)`, else the `Bool` of `a op b`
(SPEC-v3 §2.2). An operand that is not a variable is bound to a temporary first. -/
partial def bufCompareSyntax (p : Pos) (op : Option Syntax.BinOp) (a b : Syntax.Expr)
    (bytes : Bool := false) : ElabM Syntax.Expr := do
  let I (x : String) : Syntax.Expr := .ident p x
  let N (k : Nat) : Syntax.Expr := .intLit p k (some .u64)
  let S (k : Int) : Syntax.Expr :=
    if k < 0 then .unary p .neg (.intLit p k.natAbs (some .i32)) else .intLit p k.natAbs (some .i32)
  let mut pre : List Syntax.Stmt := []
  let mut a' := a
  let mut b' := b
  -- an operand that is not a variable is bound first; an element of a `Buf` of buffers to a
  -- second reference (SPEC-v3 §2.13)
  let bindOf (x : Syntax.Expr) : ElabM Syntax.Expr := do
    if x matches .index .. then
      if ← isPlaceSyntax x then return .methodCall p x "share$" []
    pure x
  if ← bufPlaceSyntax? a then
    let (ixs, x) := hoistIndices a [b]
    pre := pre ++ ixs; a' := x
  else
    pre := pre ++ [.valDecl p "cmp$a" none (← bindOf a)]; a' := I "cmp$a"
  if ← bufPlaceSyntax? b then
    let (ixs, x) := hoistIndices b []
    pre := pre ++ ixs; b' := x
  else
    pre := pre ++ [.valDecl p "cmp$b" none (← bindOf b)]; b' := I "cmp$b"
  let la : Syntax.Expr := .field p a' "len"
  let lb : Syntax.Expr := .field p b' "len"
  let elt (x : Syntax.Expr) : Syntax.Expr := .index p x (I "cmp$i")
  -- byte sequences (`Buf<U8>`, `Bytes`, `String` bytes, byte views and arrays) compare 8
  -- bytes at a time (2026-11-17, SPEC-v3 §2.2): `{ var r = a.len == b.len; if (r && a.len >= 8)
  -- { for (w in 0 until a.len / 8) { if (a.loadLe64(8w) != b.loadLe64(8w)) { r = false;
  -- break } }; r = r && a.loadLe64(a.len - 8) == b.loadLe64(a.len - 8) } else if (r) { (the
  -- byte loop) }; r }`: the last word overlaps the one before it when the length is not a
  -- multiple of 8, so no byte loop runs for 8 bytes or more. The same Boolean as the byte loop.
  let isBytes (x : Syntax.Expr) : ElabM Bool := do
    match ← peekTy? x with
    | some (.buf .u8) | some (.slice .u8) | some (.array .u8 _) | some .str => pure true
    | _ => pure false
  -- (`bytes`: the caller knows both are byte sequences; `<` and `compareTo` use the
  -- big-endian word loop below)
  if (op == some .eq || op == some .ne) && (bytes || ((← isBytes a) && (← isBytes b))) then
    let ld (x : Syntax.Expr) (o : Syntax.Expr) : Syntax.Expr := .methodCall p x "loadLe64$" [.mk p none o]
    let w8 : Syntax.Expr := .binary p .mul (I "cmp$w") (N 8)
    let tail : Syntax.Expr := .binary p .sub la (N 8)
    let r : Syntax.Expr := .block p (pre ++ [
      .varDecl p "cmp$r" none (.binary p .eq la lb),
      .expr p (.ifE p (.binary p .and (I "cmp$r") (.binary p .ge la (N 8))) (.block p [
        .forRange p "cmp$w" (some (.named p "U64")) (N 0) (.binary p .div la (N 8)) [
          .expr p (.ifE p (.binary p .ne (ld a' w8) (ld b' w8))
            (.block p [.assign p (.var p "cmp$r") none (.boolLit p false), .brk p]) none)],
        .assign p (.var p "cmp$r") none
          (.binary p .and (I "cmp$r") (.binary p .eq (ld a' tail) (ld b' tail)))])
        (some (.ifE p (I "cmp$r") (.block p [
          .forRange p "cmp$i" (some (.named p "U64")) (N 0) la [
            .expr p (.ifE p (.binary p .ne (elt a') (elt b'))
              (.block p [.assign p (.var p "cmp$r") none (.boolLit p false), .brk p]) none)]])
          none))),
      .expr p (I "cmp$r")])
    return if op == some .ne then .unary p .not r else r
  -- ordering of byte buffers (`Bytes`, a `String`'s bytes, byte views): 8 bytes at a time
  -- first, as big-endian words (a word order is the bytewise order of its bytes), then the
  -- rest byte by byte from `cmp$s` (2026-11-17, stream `std-vec-sort`). The loops are bounded by
  -- `n / 8` and `n <= len`, so the linear fact engine removes their checks.
  let word (x : Syntax.Expr) : Syntax.Expr :=
    .methodCall p x "loadBe64$" [.mk p none (.binary p .mul (N 8) (I "cmp$k"))]
  let wordLoop (n : Syntax.Expr) (onDiff : List Syntax.Stmt) : List Syntax.Stmt :=
    if !bytes then [] else [
      .forRange p "cmp$k" (some (.named p "U64")) (N 0) (.binary p .div n (N 8)) [
        .valDecl p "cmp$x" none (word a'),
        .valDecl p "cmp$y" none (word b'),
        .expr p (.ifE p (.binary p .ne (I "cmp$x") (I "cmp$y")) (.block p (onDiff ++ [.brk p])) none),
        .assign p (.var p "cmp$s") none (.binary p .add (I "cmp$s") (N 8))]]
  let startVar : List Syntax.Stmt := [.varDecl p "cmp$s" (some (.named p "U64")) (N 0)]
  if op == some .eq || op == some .ne then
    -- `{ var r = a.len == b.len; if (r) { for (i ..) { if (a[i] != b[i]) { r = false; break } } }; r }`
    let r : Syntax.Expr := .block p (pre ++ [
      .varDecl p "cmp$r" none (.binary p .eq la lb),
      .expr p (.ifE p (I "cmp$r") (.block p [
        .forRange p "cmp$i" (some (.named p "U64")) (N 0) la [
          .expr p (.ifE p (.binary p .ne (elt a') (elt b'))
            (.block p [.assign p (.var p "cmp$r") none (.boolLit p false), .brk p]) none)]])
        none),
      .expr p (I "cmp$r")])
    return if op == some .ne then .unary p .not r else r
  -- `{ val n = min(a.len, b.len); var r = 0; for (i in 0 until n) { if (a[i] != b[i]) {
  --   r = if (a[i] < b[i]) -1 else 1; break } }; if (r == 0) { r = sign(a.len - b.len) }; r }`
  let byteLoop : Syntax.Stmt :=
    .forRange p "cmp$i" (some (.named p "U64")) (if bytes then I "cmp$s" else N 0) (I "cmp$n") [
      .expr p (.ifE p (.binary p .ne (elt a') (elt b'))
        (.block p [
          .assign p (.var p "cmp$r") none (.ifE p (.binary p .lt (elt a') (elt b')) (S (-1)) (some (S 1))),
          .brk p]) none)]
  let c : Syntax.Expr := .block p (pre ++ (if bytes then startVar else []) ++ [
    .valDecl p "cmp$n" none (.ifE p (.binary p .lt la lb) la (some lb)),
    .varDecl p "cmp$r" (some (.named p "I32")) (S 0)] ++
    wordLoop (I "cmp$n") [.assign p (.var p "cmp$r") none
      (.ifE p (.binary p .lt (I "cmp$x") (I "cmp$y")) (S (-1)) (some (S 1)))] ++
    (if bytes then [.expr p (.ifE p (.binary p .eq (I "cmp$r") (S 0)) (.block p [byteLoop]) none)]
     else [byteLoop]) ++ [
    .expr p (.ifE p (.binary p .eq (I "cmp$r") (S 0)) (.block p [
      .assign p (.var p "cmp$r") none (.ifE p (.binary p .lt la lb) (S (-1))
        (some (.ifE p (.binary p .gt la lb) (S 1) (some (S 0)))))]) none),
    .expr p (I "cmp$r")])
  match op with
  | none => pure c
  | some o => pure (.binary p o c (S 0))

/-- `a op b` with a comparison `op` where an operand is a `Buf` or byte view (`none`: no
operand is). -/
partial def elabBufCompare? (p : Pos) (op : Syntax.BinOp) (l r : Syntax.Expr) :
    ElabM (Option Expr) := do
  let isStr (e : Syntax.Expr) : ElabM Bool := do
    match e with
    | .strLit .. => pure true
    | .ident q n => do
      let some l ← lookupLocalAt? q n | pure false
      pure ((← localViewTy l) == .str)
    | .intLit .. | .boolLit .. | .bytesLit .. => pure false
    | _ => pure ((← peekTy? e) == some .str)
  if (← isStr l) || (← isStr r) then
    unless (← isStr l) && (← isStr r) do
      throwAt p s!"`{op.toString}` compares two strings; convert the other operand (`s.utf8` is a string's bytes)"
    return some (← leftUnchanged p op.toString l r (← elabStrCompare p (some op) l r))
  let isBuf (e : Syntax.Expr) : ElabM Bool := do
    if ← bufPlaceSyntax? e then return true
    match e with
    | .bytesLit .. => pure true
    | .ident .. | .intLit .. | .boolLit .. => pure false
    | _ => pure ((← peekTy? e).any (·.isBuf))
  unless (← isBuf l) || (← isBuf r) do return none
  let elemOf (e : Syntax.Expr) : ElabM (Option Ty) := do
    match e with
    | .ident q n => do
      let some l ← lookupLocalAt? q n | pure none
      pure (tyElem? (← localViewTy l))
    | .field .. =>
      if ← bufFieldSyntax? e then
        let st ← get
        let t ← tryCatch (do pure (some (← elabPlaceExpr e).1.ty)) (fun _ => pure none)
        set st
        pure (t.bind tyElem?)
      else pure ((← peekTy? e).bind tyElem?)
    | _ => pure ((← peekTy? e).bind tyElem?)
  let (some el, some er) := (← elemOf l, ← elemOf r)
    | throwAt p s!"`{op.toString}` compares two buffers or byte views (`Bytes`, `Buf<T>`, `&Bytes`, `&Slice<T>`)"
  unless el == er do throwAt p s!"`{op.toString}`: the element types differ ({el} and {er})"
  -- integers and `Bool` with the built-in operators; any other element through its `Eq`
  -- (`==`, `!=`) or `Ord` impl (SPEC-v3 §2.13)
  let isEq := op == .eq || op == .ne
  let byTrait ← if el.isInt || el.isBool || el.isFloat then pure false
    else implements el (if isEq then "Eq" else "Ord")
  unless el.isInt || (el.isBool && isEq) || byTrait do
    throwAt p s!"`{op.toString}` on buffers needs integer elements{if el.isBool then " (Bool elements have `==` and `!=` only)" else ""} or elements with {if isEq then "an `Eq`" else "an `Ord`"} impl, found {el}"
  let c ← elabExpr (← bufCompareSyntax p (some op) l r (bytes := el == .u8)) (some .bool)
  some <$> leftUnchanged p op.toString l r c

-- #### Strings (SPEC-v3 §2.2, §2.7)
-- A `String` is typed `Ty.str` here and erased to `Bytes` after elaboration
-- (`Core/Strings.lean`); its places are read as byte places through `strView`.

/-- Bind the name `n` in the current scope to the storage of the `String` local `l`, typed as
its bytes (read-only), so desugared code can index and measure it. -/
partial def bindStrView (n : String) (l : Local) : ElabM Unit := do
  let kind : LocalKind := match l.kind with
    | .param m => .param (if m == .refMut then .ref else m)
    | _ => .val
  let v : Local := { l with ty := .buf .u8, kind }
  modifyF fun f => { f with scopes := ((n, v) :: f.scopes.headD []) :: f.scopes.tail }

/-- A `String` operand of a comparison or template as a name `n` bound to its bytes: a
`String` variable is viewed in place; any other `String` expression is evaluated into a
temporary (the returned statement, to run first). -/
partial def strOperand (p : Pos) (e : Syntax.Expr) (n : String) : ElabM (List Stmt) := do
  if let .ident q x := e then
    if let some l ← lookupLocalAt? q x then
      if l.ty == .str then
        bindStrView n l
        return []
  -- a `String` field of a record held in a local, a `String` element of a `Buf` (SPEC-v3
  -- §2.13), or the payload of a smart-cast `String?` (§1.8): a second reference to its bytes
  if e matches .field .. || e matches .index .. || (← smartCastLocal? e) then
    if ← isPlaceSyntax e then
      let st ← get
      let pt ← tryCatch (do pure (some (← elabPlaceExpr e).1.ty)) (fun _ => pure none)
      set st
      if pt == some .str then
        let (pl, _) ← elabPlaceExpr e
        let t ← bindLocal p n (.buf .u8) .val
        return [.let p t.uname (.buf .u8) false (.sliceOp (.buf .u8) p .bufShare [pl] [] false)]
  let e' ← elabExpr e (some .str)
  unless e'.ty == .str || untypedDiv e' do throwAt e.pos s!"expected a String, found {e'.ty}"
  let t ← bindLocal p n (.buf .u8) .val
  pure [.let p t.uname (.buf .u8) false e']

/-- `a op b` (`op = some _`) or `a.compareTo(b)` (`op = none`) on strings: bytewise, which
is codepoint order for UTF-8. -/
partial def elabStrCompare (p : Pos) (op : Option Syntax.BinOp) (a b : Syntax.Expr) :
    ElabM Expr := do
  pushScope
  let sa ← strOperand p a "cmp$sa"
  let sb ← strOperand p b "cmp$sb"
  let s ← bufCompareSyntax p op (.ident p "cmp$sa") (.ident p "cmp$sb") (bytes := true)
  let ty : Ty := if op.isSome then .bool else .sint .w32
  let r ← elabExpr s (some ty)
  popScope
  pure (if sa.isEmpty && sb.isEmpty then r else .block ty (sa ++ sb) r)

/-- `s.utf8`: the bytes of a `String` variable, as a second reference (O(1), SPEC-v3 §2.2). -/
partial def elabStrUtf8? (p : Pos) (r : Syntax.Expr) (exp : Option Ty) : ElabM (Option Expr) := do
  -- a `String` field of a record held in a local (SPEC-v3 §2.3), or a `String` element of a
  -- `Buf` (§2.13)
  if r matches .field .. || r matches .index .. then
    if ← isPlaceSyntax r then
      let st ← get
      let pt ← tryCatch (do pure (some (← elabPlaceExpr r).1)) (fun _ => pure none)
      set st
      if let some pl0 := pt then
        if pl0.ty == .str then
          let (pl, _) ← elabPlaceExpr r
          expectTy p exp (.buf .u8)
          return some (.sliceOp (.buf .u8) p .bufShare [pl] [] false)
  -- a `String` that is not in a place (`mk().utf8`, `render(x).utf8`): held in a temporary
  -- for the read, which is dropped at once; the bytes are a second reference that outlives it
  if !(r matches .ident ..) && !(← isPlaceSyntax r) then
    -- a `String` field of a record that is not in a place (`mkDoc().title.utf8`): the record
    -- is the temporary, and the field is read in place
    if let some e ← elabViaTempRoot? p r (fun x => .field p x "utf8") exp then return some e
    if (← peekTy? r) == some .str then
      return some (← elabExpr (.block p [.valDecl p "utf8$tmp" none r,
        .expr p (.field p (.ident p "utf8$tmp") "utf8")]) exp)
    return none
  let .ident q x := r | return none
  let some l ← lookupLocalAt? q x | return none
  unless l.ty == .str do return none
  expectTy p exp (.buf .u8)
  pure (some (.sliceOp (.buf .u8) p .bufShare [.var (.buf .u8) l.uname l.mode] [] false))

/-- `String(b)` (traps `precondition failed` unless `b` is UTF-8) and `String.fromUtf8(b)`
(`null` unless it is), SPEC-v3 §2.2: the bytes become the string without a copy. -/
partial def elabStrOfBytes (p : Pos) (args : List Syntax.Arg) (exp : Option Ty) (opt : Bool) :
    ElabM Expr := do
  let what := if opt then "String.fromUtf8" else "String"
  let [b] := args.map (·.value) | throwAt p s!"`{what}` takes 1 argument: the bytes"
  let resTy : Ty := if opt then .adt "Option" [.str] else .str
  expectTy p exp resTy
  let b' ← elabExpr b (some (.buf .u8))
  unless b'.ty == .buf .u8 || untypedDiv b' do
    throwAt b.pos s!"`{what}` takes Bytes, found {b'.ty}"
  pushScope
  let t ← bindLocal p "str$b" (.buf .u8) .val
  let check ← elabExpr (.call p (if opt then "strIsUtf8" else "strCheckUtf8")
    [.mk p none (.ident p "str$b")]) none
  popScope
  let bind : Stmt := .let p t.uname (.buf .u8) false b'
  let v : Expr := .var (.buf .u8) t.uname .own
  if opt then
    pure (.block resTy [bind] (.ite resTy check (.construct resTy 1 [v]) (.construct resTy 0 [])))
  else
    pure (.block resTy [bind, .expr p check] v)

/-- Methods of a `String` value: `share()`, `compareTo(o)`; `none`: not a `String` receiver. -/
partial def elabStrMethod? (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM (Option Expr) := do
  let isStr ← match recv with
    | .ident q x => do
      let some l ← lookupLocalAt? q x | pure false
      -- a smart-cast `String?` stands for its payload in `compareTo` (SPEC-v3 §1.8)
      pure (l.ty == .str || (m == "compareTo" && (← localViewTy l) == .str))
    | .strLit .. => pure true
    -- `mk().compareTo(o)`: any receiver of type `String` (SPEC-v3 §1.2)
    | _ => do
      if m == "compareTo" && !needsContext recv then pure ((← peekTy? recv) == some .str)
      else pure false
  unless isStr do return none
  match m, args.map (·.value) with
  | "share", [] =>
    let .ident q x := recv | throwAt p "`share` needs a String variable"
    let some l ← lookupLocalAt? q x | return none
    expectTy p exp .str
    pure (some (.sliceOp .str p .bufShare [.var (.buf .u8) l.uname l.mode] [] false))
  | "compareTo", [o] =>
    expectTy p exp (.sint .w32)
    some <$> elabStrCompare p none recv o
  | _, _ =>
    -- an extension function `String.m` (SPEC-v3 §1.2, §17.2)
    if (← findDecl? ("String$" ++ m)).isSome then return none
    throwAt p s!"unknown method `{m}` on String (a String has `len`, `utf8`, `share()`, `compareTo(o)`, `==` and `<`, and the extension functions in scope)"

/-- A string literal or template `"a ${e} b"` (SPEC-v3 §2.7): a literal is a static string;
a template appends each text piece and each value's formatter output to a new `Bytes`,
left to right, which becomes the string (valid UTF-8 by construction: the text is, and so
is every formatter's output). -/
partial def elabTemplate (p : Pos) (texts : List (List Nat)) (es : List Syntax.Expr)
    (exp : Option Ty) : ElabM Expr := do
  expectTy p exp .str
  if es.isEmpty then
    return .sliceOp .str p (.bufLit (texts.headD [])) [] [] false
  pushScope
  let out ← bindLocal p "tpl$out" (.buf .u8) .var
  let outPl : Place := .var (.buf .u8) out.uname .own
  let O : Syntax.Expr := .ident p "tpl$out"
  let mut ss : List Stmt := [.let p out.uname (.buf .u8) true (.sliceOp (.buf .u8) p .bufNew [] [] false)]
  for (t, k) in texts.zipIdx do
    if t.length > 0 && t.length ≤ 4 then
      for b in t do ss := ss ++ [.expr p (.sliceOp .unit p .bufPush [outPl] [.lit .u8 b] false)]
    else if t.length > 4 then
      let l ← bindLocal p s!"tpl$lit{k}" (.buf .u8) .val
      ss := ss ++ [.let p l.uname (.buf .u8) false (.sliceOp (.buf .u8) p (.bufLit t) [] [] false),
        .expr p (.sliceOp .unit p .bufAppend [outPl, .var (.buf .u8) l.uname .own] [] false)]
    let some e := es[k]? | continue
    let call (f : String) (x : Syntax.Expr) : ElabM Stmt := do
      pure (.expr p (← elabExpr (.call e.pos f [.mk p none O, .mk p none x]) (some .unit)))
    let ty ← match e with
      | .ident q x => do
        match ← lookupLocalAt? q x with
        | some l => pure (some l.ty)
        | none => peekTy? e
      | _ => peekTy? e
    match ty with
    | some .str =>
      let v := s!"tpl$v{k}"
      let pre ← strOperand e.pos e v
      let some l ← lookupLocal? v | throwAt p "internal: template view"
      ss := ss ++ pre ++ [.expr p (.sliceOp .unit p .bufAppend [outPl, .var (.buf .u8) l.uname l.mode] [] false)]
    | some (.buf .u8) =>
      match e with
      | .ident .. => ss := ss ++ [← call "strFmtHex" e]
      | _ =>
        let v := s!"tpl$b{k}"
        let e' ← elabExpr e (some (.buf .u8))
        let l ← bindLocal p v (.buf .u8) .val
        ss := ss ++ [.let p l.uname (.buf .u8) false e', ← call "strFmtHex" (.ident p v)]
    | some (.uint w) =>
      ss := ss ++ [← if w == .w128 then call "strFmtU128" e
        else call "strFmtU64" (.methodCall e.pos e "toU64$" [])]
    | some (.sint w) =>
      ss := ss ++ [← if w == .w128 then call "strFmtI128" e
        else call "strFmtI64" (.methodCall e.pos e "toI64$" [])]
    | some .bool => ss := ss ++ [← call "strFmtBool" e]
    | some .unit =>
      ss := ss ++ [.expr p (← elabExpr e (some .unit))] ++
        ([40, 41].map fun b => .expr p (.sliceOp .unit p .bufPush [outPl] [.lit .u8 b] false))
    | some t =>
      -- a type with a `Show` impl (SPEC-v3 §2.7): its `show` appends the text
      if (← findDecl? "Show.show").isSome && (← implements t "Show") then
        ss := ss ++ [.expr p (← elabExpr (.call e.pos "Show.show" [.mk p none e, .mk p none O]) (some .unit))]
      else
        throwAt e.pos s!"a string template formats integers, Bool, String, Bytes (as hex), Unit and types with a `Show` impl, found {t}"
    | none => let _ ← elabExpr e none; throwAt e.pos "cannot format this expression in a string template"
  popScope
  pure (.block .str ss (.var (.buf .u8) out.uname .own))

-- #### Maps and sets (SPEC-v3 §2.2, `Core/MapGen.lean`)

/-- `Map<k, v>` (`v = none`: `Set<k>`): keys and values of the types maps take. -/
partial def mapTy (p : Pos) (k : Ty) (v : Option Ty) : ElabM Ty := do
  let ok (t : Ty) : Bool := (MapGen.sizeOf? (toString t)).isSome
  unless (MapGen.keySizeOf? (toString k)).isSome || k == .buf .u8 || k == .str do
    -- a record or enum of the program with an `Ord` impl: an ordered map (SPEC-v3 §2.2)
    let named := match k with
      | .record n => some n
      | .adt n [] => if n == "Option" || n == "Result" || n.startsWith "std$" then none else some n
      | _ => none
    let some n := named
      | throwAt p s!"not implemented yet: map and set keys of type {k} (integers up to 64 bits, Bool, Bytes, String, and records and enums with an `Ord` impl, for now)"
    unless ← implements k "Ord" do
      throwAt p s!"map and set keys of type {k} need an `Ord` impl: `@derive(Ord)` on `{n}`, or `impl Ord for {n}` (SPEC-v3 §2.2)"
    if let some c ← capInTy? k then
      throwAt p s!"capability `{c}` cannot be a map key (SPEC-v3 §4.4)"
    if let some v := v then
      if v matches .adt "Option" _ || v.isSlice || v.isTupleLike || v == .unit || v matches .tvar _ then
        throwAt p s!"not implemented yet: map values of type {v} (an optional value: wrap it in a record)"
      if let some c ← capInTy? v then
        throwAt p s!"capability `{c}` cannot be a map value (SPEC-v3 §4.4)"
    let rn := MapGen.ordRec (MapGen.tyText k) (v.map MapGen.tyText)
    unless (← findDecl? rn).isSome do
      throwAt p s!"not implemented yet: {if v.isSome then "maps" else "sets"} of keys of type {k} here (write the type `{if let some v := v then s!"Map<{k}, {v}>" else s!"Set<{k}>"}` with names the program declares)"
    return match v with
      | some v => .adt "std$Map" [k, v]
      | none => .adt "std$Set" [k]
  match v with
  | some v =>
    -- any other value is stored out of line, in a wide map (SPEC-v3 §2.13)
    unless ok v do
      if v matches .adt "Option" _ || v.isSlice || v.isTupleLike || v == .unit || v matches .tvar _ then
        throwAt p s!"not implemented yet: map values of type {v} (an optional value: wrap it in a record)"
      if let some c ← capInTy? v then
        throwAt p s!"capability `{c}` cannot be a map value (SPEC-v3 §4.4)"
      let rn := MapGen.wideRec (toString k) (MapGen.tyText v)
      unless (← findDecl? rn).isSome do
        throwAt p s!"not implemented yet: map values of type {v} here (write the type `Map<{k}, {v}>` with names the program declares)"
    pure (.adt "std$Map" [k, v])
  | none => pure (.adt "std$Set" [k])

/-- `Map<K, V>()`, `Set<K>()`: empty, no allocation. -/
partial def elabMapNew (p : Pos) (f : String) (tas : List Syntax.TypeExpr)
    (args : List Syntax.Arg) (exp : Option Ty) : ElabM Expr := do
  unless args.isEmpty do throwAt p s!"`{f}<..>()` takes no arguments"
  for a in tas do
    if (← resolveTyL a).2 != .pub then
      throwAt a.pos s!"not implemented yet: `Secret` in the type arguments of `{f}` (a {f}'s keys and values are public)"
  let t ← match f, tas with
    | "Map", [k, v] => mapTy p (← resolveTy k) (some (← resolveTy v))
    | "Set", [k] => mapTy p (← resolveTy k) none
    | _, _ => throwAt p (if f == "Map" then "`Map` takes two type arguments: `Map<K, V>()`"
        else "`Set` takes one type argument: `Set<K>()`")
  expectTy p exp t
  pure (emptyMapE p t)

/-- The empty map or set of type `t` (no allocation): the empty buffer, or for a wide map
(SPEC-v3 §2.13) or an ordered one (§2.2) its record of empty buffers. -/
partial def emptyMapE (p : Pos) (t : Ty) : Expr :=
  let nb (e : Ty) : Expr := .sliceOp (.buf e) p .bufNew [] [] false
  match t, wideMapRec? t with
  | .adt _ [k, v], some rn =>
    if MapGen.ordKey (MapGen.tyText k) then .record t rn [nb k, nb v] else
    .record t rn [.sliceOp (.buf .u8) p .bufNew [] [] false,
      .sliceOp (.buf (.adt "Option" [v])) p .bufNew [] [] false, .sliceOp (.buf .u64) p .bufNew [] [] false]
  | .adt _ [k], some rn => .record t rn [nb k]
  | _, _ => .sliceOp t p .bufNew [] [] false

/-- Bind `n` to the bytes of the map or set variable `l` (writable when `l` is). -/
partial def bindMapView (n : String) (l : Local) : ElabM Unit := do
  let v : Local := { l with ty := mapViewTy l.ty }
  modifyF fun f => { f with scopes := ((n, v) :: f.scopes.headD []) :: f.scopes.tail }

/-- A field chain `root.f1..fk` whose root is a record value that is not a place (a call
result, an `if` expression), and whose selected field has a heap type: the root, and the
chain rebuilt on another receiver. Reading through such a chain (`.len`, `[i]`, a method)
binds the root to a block-scoped temporary first, so the heap field is read in place instead
of being moved out of its record (SPEC-v3 §2.2, §2.3); the root is evaluated first either way. -/
partial def tempFieldRoot? (e : Syntax.Expr) : ElabM (Option (Syntax.Expr × (Syntax.Expr → Syntax.Expr))) := do
  let rec go (e : Syntax.Expr) : ElabM (Option (Syntax.Expr × (Syntax.Expr → Syntax.Expr))) := do
    match e with
    | .field p r n =>
      if r matches .field .. then
        match ← go r with
        | some (root, rebuild) => return some (root, fun x => .field p (rebuild x) n)
        | none => return none
      if r matches .ident .. then return none
      if ← isPlaceSyntax r then return none
      let some t ← peekTy? r | return none
      unless t matches .record _ do return none
      return some (r, fun x => .field p x n)
    | _ => return none
  let some (root, rebuild) ← go e | return none
  let some t ← peekTy? e | return none
  unless ← heapTyE t do return none
  return some (root, rebuild)

/-- `consumer (root.f1..fk)` with the root of a `tempFieldRoot?` chain held in a temporary. -/
partial def elabViaTempRoot? (p : Pos) (e : Syntax.Expr) (consumer : Syntax.Expr → Syntax.Expr)
    (exp : Option Ty) : ElabM (Option Expr) := do
  let some (root, rebuild) ← tempFieldRoot? e | return none
  return some (← elabExpr (.block p [.valDecl p "rec$tmp" none root,
    .expr p (consumer (rebuild (.ident p "rec$tmp")))]) exp)

/-- The place `e` with each index held in a temporary, and the declarations of those, in
order of evaluation. Literals and temporaries made here stay as they are. -/
partial def holdIndices (e : Syntax.Expr) : List Syntax.Stmt × Syntax.Expr :=
  match e with
  | .field p b f => let (ss, b') := holdIndices b; (ss, .field p b' f)
  | .index p b i =>
    let (ss, b') := holdIndices b
    let held := match i with
      | .intLit .. => true
      | .ident _ x => x.startsWith "idx$"
      | _ => false
    if held then (ss, .index p b' i)
    else
      let n := s!"idx${ss.length}"
      let t := if needsContext i then some (.named i.pos "U64") else none
      (ss ++ [.valDecl i.pos n t i], .index p b' (.ident i.pos n))
  | _ => ([], e)

/-- The methods of a map or set variable; `none`: not one. -/
partial def elabMapMethod? (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM (Option Expr) := do
  -- a map or set that is not in a variable (`mk().len`, `mk().get(k)`): held in a
  -- temporary for the call, then dropped (as the length of a heap temporary, SPEC-v3 §2.2)
  if !(recv matches .ident ..) && !(← isPlaceSyntax recv) then
    if let some t ← peekTy? recv then
      if (MapGen.info? t).isSome then
        if ["set", "remove", "add", "clear", "update"].contains m then
          throwAt p s!"cannot change a temporary {t} with `{m}`: bind it to a `var` first"
        return some (← elabExpr (.block p [.valDecl p "map$tmp" none recv,
          .expr p (.methodCall p (.ident p "map$tmp") m args)]) exp)
    return none
  -- a map or set inside another value (`r.m.get(k)`, `b[i].len`): read or changed in place
  if !(recv matches .ident ..) then
    unless mapPlaceMethods.contains m do return none
    let some t ← peekTy? recv | return none
    if (MapGen.info? t).isNone then return none
    -- a `String` key is evaluated before the call (`strOperand`): the indices of the receiver
    -- come first, held in temporaries when the key may have an effect (`ms[f()].get(g())`)
    if t matches .adt _ (.str :: _) then
      if let key :: _ := args.map (·.value) then
        unless key matches .ident .. | .strLit _ _ [] | .field _ (.ident ..) _ do
          let (binds, recv') := holdIndices recv
          unless binds.isEmpty do
            return some (← elabExpr (.block p (binds ++ [.expr p (.methodCall p recv' m args)])) exp)
    let (_, k) ← elabPlaceExpr recv
    -- the shared code below, on a stand-in variable whose view is the place
    return ← elabMapCall p recv.pos { uname := "", ty := t, kind := k.getD .val } "this field"
      (.field recv.pos recv "$map") m args exp
  let .ident rp x := recv | return none
  let some l ← lookupLocalAt? rp x | return none
  if (MapGen.info? l.ty).isNone then return none
  elabMapCall p rp l s!"`{x}`" (.ident rp "map$view") m args exp

/-- The call of method `m` of the map or set `l` (named `what` in messages), whose view is
`V`: bound here when it is the variable `map$view`, else a place. -/
partial def elabMapCall (p rp : Pos) (l : Local) (what : String) (V : Syntax.Expr) (m : String)
    (args : List Syntax.Arg) (exp : Option Ty) : ElabM (Option Expr) := do
  let some (pre, _) := MapGen.info? l.ty | return none
  let isSet := l.ty matches .adt "std$Set" _
  -- byte-string keys (SPEC-v3 §2.2): a `String` key is passed as its bytes
  let keyTy : Ty := match l.ty with
    | .adt _ (k :: _) => k
    | _ => .unit
  let strKey := keyTy == .str
  let vals0 := args.map (·.value)
  let keyed := ["get", "contains", "set", "remove", "add", "update"]
  -- a `String` key is bound to its bytes first (`strOperand`), in the scope of the call
  let strArg := strKey && keyed.contains m && !vals0.isEmpty
  let vals := if strArg then (Syntax.Expr.ident rp "map$key") :: vals0.tail else vals0
  let call (f : String) (xs : List Syntax.Expr) : Syntax.Expr :=
    .call p (pre ++ f) ((V :: xs).map (.mk p none ·))
  let writes := ["set", "remove", "add", "clear", "update"]
  if writes.contains m then
    match l.kind with
    | .var | .param .refMut => pure ()
    | _ => throwAt p s!"cannot change {what} with `{m}`: it is not a `var` or a `&mut` parameter"
  let arity (n : Nat) (form : String) : ElabM Unit :=
    unless vals.length == n do throwAt p s!"`{m}` takes {n} argument{if n == 1 then "" else "s"}: `{form}`"
  if m == "share" then
    arity 0 "m.share()"
    expectTy p exp l.ty
    if (wideMapRec? l.ty).isSome then return some (← shareOwned p (.var l.ty l.uname l.mode))
    return some (.sliceOp l.ty p .bufShare [.var (.buf .u8) l.uname l.mode] [] false)
  if m == "clear" then
    arity 0 "m.clear()"
    expectTy p exp .unit
    if (wideMapRec? l.ty).isSome then
      return some (.block .unit [.assign p (.var l.ty l.uname l.mode)
        (emptyMapE p l.ty)] (.unit .unit))
    return some (.sliceOp .unit p .bufTruncate [.var (.buf .u8) l.uname l.mode] [.lit .u64 0] false)
  let e : Syntax.Expr ← match m, isSet with
    | "len", _ => pure (call "len" [])
    | "get", false => do arity 1 "m.get(k)"; pure (call "get" vals)
    | "contains", _ => do arity 1 "m.contains(k)"; pure (call "has" vals)
    | "set", false => do arity 2 "m.set(k, v)"; pure (call "set" vals)
    | "update", false => do arity 2 "m.update(k) { v -> .. }"; pure (call "update" vals)
    | "remove", _ => do arity 1 "m.remove(k)"; pure (call "remove" vals)
    | "add", true => do arity 1 "s.add(k)"; pure (call "add" vals)
    | "first", _ => do arity 0 "m.first()"; pure (call "first" [])
    | "last", _ => do arity 0 "m.last()"; pure (call "last" [])
    | _, _ => throwAt p s!"unknown method `{m}` on {l.ty} (a map has `len`, `get`, `contains`, `set`, `update`, `remove`, `first`, `last`, `clear`, `share`; a set `add`, `remove`, `contains`, `first`, `last`)"
  pushScope
  if V matches .ident .. then bindMapView "map$view" l
  let pre ← if strArg then strOperand rp (vals0.headD default) "map$key" else pure []
  let r ← elabExpr e exp
  popScope
  pure (some (if pre.isEmpty then r else .block r.ty pre r))

/-- `for (c in s.codepoints())` (SPEC-v3 §2.2): the Unicode scalar values of the string `s`
as `U32`s, in order, decoded from its UTF-8 (which is valid, so every sequence is complete).
The loop advances one sequence per iteration; the body sees only `c`. -/
partial def elabCodepointsFor (p : Pos) (vs : List String) (s : Syntax.Expr)
    (body : List Syntax.Stmt) : ElabM (List Stmt) := do
  let [c] := vs | throwAt p "`codepoints()` gives one value per iteration: `for (c in s.codepoints())`"
  let I (n : String) : Syntax.Expr := .ident p n
  let N (k : Nat) : Syntax.Expr := .intLit p k (some .u64)
  let B (k : Nat) : Syntax.Expr := .intLit p k (some .u8)
  let V := I "cp$v"
  let cont (k : Nat) : Syntax.Expr :=
    .methodCall p (.binary p .band (.index p V (.binary p .add (I "cp$i") (N k))) (B 0x3f)) "toU32$" []
  let shl (e : Syntax.Expr) (k : Nat) : Syntax.Expr := .binary p .shl e (.intLit p k (some .u32))
  let orr (a b : Syntax.Expr) : Syntax.Expr := .binary p .bor a b
  let b0 : Syntax.Expr := I "cp$b"
  let lead (mask : Nat) : Syntax.Expr := .methodCall p (.binary p .band b0 (B mask)) "toU32$" []
  let ite (c : Syntax.Expr) (a b : Syntax.Expr) : Syntax.Expr := .ifE p c a (some b)
  -- width and value of the sequence at `cp$i`
  let w : Syntax.Expr := ite (.binary p .lt b0 (B 0x80)) (N 1)
    (ite (.binary p .lt b0 (B 0xe0)) (N 2) (ite (.binary p .lt b0 (B 0xf0)) (N 3) (N 4)))
  let value : Syntax.Expr := ite (.binary p .eq (I "cp$w") (N 1)) (.methodCall p b0 "toU32$" [])
    (ite (.binary p .eq (I "cp$w") (N 2)) (orr (shl (lead 0x1f) 6) (cont 1))
      (ite (.binary p .eq (I "cp$w") (N 3)) (orr (orr (shl (lead 0x0f) 12) (shl (cont 1) 6)) (cont 2))
        (orr (orr (orr (shl (lead 0x07) 18) (shl (cont 1) 12)) (shl (cont 2) 6)) (cont 3))))
  let loop : Syntax.Stmt := .whileLoop p (.binary p .lt (I "cp$i") (.field p V "len"))
    (some (.binary p .sub (.field p V "len") (I "cp$i"))) ([
      .valDecl p "cp$b" none (.index p V (I "cp$i")),
      .valDecl p "cp$w" none w,
      .valDecl p c none value,
      .assign p (.var p "cp$i") none (.binary p .add (I "cp$i") (I "cp$w"))] ++ body)
  pushScope
  let pre ← strOperand p s "cp$v"
  let ss ← elabStmtList [.varDecl p "cp$i" (some (.named p "U64")) (N 0), loop]
  popScope
  -- a string variable is read in place (any other string is held in a temporary)
  if let .ident q x := s then
    if let some l ← lookupLocalAt? q x then
      if ss.any (writesRootS l.uname) then
        throwAt s.pos s!"`{x}` cannot be changed inside `for (.. in {x}.codepoints())`: change it after the loop"
  pure [.expr p (.block .unit (pre ++ ss) (.unit .unit))]

/-- `for ((k, v) in m)`, `for (k in s)` and `for ((k, v) in m.range(lo, hi))` (keys
`lo <= k < hi`), in ascending key order (SPEC-v3 §2.2): an index loop over the entries.
The body may not change the map. -/
partial def elabMapFor (p : Pos) (vs : List String) (src : Syntax.Expr) (body : List Syntax.Stmt) :
    ElabM (List Stmt) := do
  if let .methodCall _ s "codepoints" [] := src then return ← elabCodepointsFor p vs s body
  if let .call cp "codepoints" [] := src then
    if (← lookupLocal? "codepoints").isNone && (← findDecl? "codepoints").isNone then
      if let some l ← lookupLocal? "this" then
        let t := match (← get).f.narrow.lookup l.uname, l.ty.option? with
          | some .unwrapped, some inner => inner
          | _, _ => l.ty
        if t == .str then
          let recv := if t == l.ty then Syntax.Expr.ident cp "this" else .field cp (.ident cp "this") "$some"
          return ← elabCodepointsFor p vs recv body
  let (sp, x, range) ← match src with
    | .ident sp x => pure (sp, x, none)
    | .methodCall _ (.ident sp x) "range" [lo, hi] => pure (sp, x, some (lo.value, hi.value))
    | .call cp "range" [lo, hi] =>
      if (← lookupLocal? "range").isNone && (← findDecl? "range").isNone then
        if let some l ← lookupLocal? "this" then
          if (MapGen.info? l.ty).isSome then
            pure (cp, "this", some (lo.value, hi.value))
          else throwAt src.pos "`for (.. in e)` iterates a Map or Set variable, or `m.range(lo, hi)`"
        else throwAt src.pos "`for (.. in e)` iterates a Map or Set variable, or `m.range(lo, hi)`"
      else throwAt src.pos "`for (.. in e)` iterates a Map or Set variable, or `m.range(lo, hi)`"
    | _ => throwAt src.pos "`for (.. in e)` iterates a Map or Set variable, or `m.range(lo, hi)`"
  let some l ← lookupLocalAt? sp x | unknownVar sp x
  let some (pre, _) := MapGen.info? l.ty
    | throwAt src.pos s!"`.. in {x}{if range.isSome then ".range(..)" else ""}` needs a Map or Set, found {l.ty}"
  let isSet := l.ty matches .adt "std$Set" _
  match isSet, vs with
  | true, [_] | false, [_, _] => pure ()
  | true, _ => throwAt p "a Set is iterated by its keys: `for (k in s)`"
  | false, _ => throwAt p "a Map is iterated by key and value: `for ((k, v) in m)`"
  let I (n : String) : Syntax.Expr := .ident p n
  let V := I "map$view"
  let call (f : String) (xs : List Syntax.Expr) : Syntax.Expr :=
    .call p (pre ++ f) ((V :: xs).map (.mk p none ·))
  -- cursors (`Core/MapGen.lean`): from the first entry (or the first key not below `lo`)
  -- up to the end (or the first key not below `hi`); at most `len` steps
  -- (`span` gives both cursors, equal when `hi <= lo`)
  let init : Syntax.Expr := match range with
    | some (a, b) => call "span" [a, b]
    | none => .tuple p [call "cur0" [], .intLit p 0 (some .u64)]
  -- a byte-string key is a copy of its bytes (a `String` key: of a `String`)
  let keyE : Syntax.Expr := call "key" [I "map$c"]
  if range.isSome && (l.ty matches .adt _ (.str :: _)) then
    throwAt src.pos "not implemented yet: `range` of a map with String keys (use Bytes keys)"
  let binds : List Syntax.Stmt :=
    [.valDecl p (vs.headD "_") none keyE] ++
    (if isSet then [] else [.valDecl p (vs.getD 1 "_") none (call "value" [I "map$c"])])
  let u64 : Syntax.TypeExpr := .named p "U64"
  let N (k : Nat) : Syntax.Expr := .intLit p k (some .u64)
  let cond : Syntax.Expr := .binary p .and (.binary p .gt (I "map$r") (N 0))
    (.binary p .ne (I "map$c") (I "map$hi"))
  let step : List Syntax.Stmt :=
    [.assign p (.var p "map$c") none (call "next" [I "map$c"]),
     .assign p (.var p "map$r") none (.binary p .sub (I "map$r") (N 1))]
  let loop : Syntax.Stmt := .whileLoop p cond (some (I "map$r")) (binds ++ step ++ body)
  let ss0 : List Syntax.Stmt := [.valTuple p [some "map$c0", some "map$hi"] init,
    .varDecl p "map$c" (some u64) (I "map$c0"),
    .varDecl p "map$r" (some u64) (call "len" []), loop]
  pushScope
  -- (a parameter keeps its borrow mode; the body's writes are rejected below)
  bindMapView "map$view" { l with kind := match l.kind with | .param m => .param m | _ => .val }
  let ss ← elabStmtList ss0
  popScope
  if ss.any (writesRootS l.uname) then
    throwAt src.pos s!"`{x}` cannot be changed inside `for (.. in {x})`: collect the changes and apply them after the loop"
  pure [.expr p (.block .unit ss (.unit .unit))]

/-- The slice methods of v1 §3.1 (`none`: `m` is not one of them). -/
partial def elabSliceMethod (p : Pos) (recv : Syntax.Expr) (m : String)
    (args : List Syntax.Arg) (exp : Option Ty) (thisTy? : Option Ty := none) : ElabM (Option Expr) := do
  let ls := sliceLoadStore? m
  unless ls.isSome || m == "copyFrom" || m == "fill" || m == "sub" || m.startsWith "records<" do
    return none
  if let some t := thisTy? then
    unless t.isBuf || t.isSlice ||
        ((t matches .array ..) && (← lookupLocalAt? recv.pos "this").all (·.ty.option?.isNone)) do
      return none
  unless ← isPlaceSyntax recv do
    throwAt p s!"`{m}` needs a slice or array place (a variable, a parameter, or `X.sub(..)`)"
  if m == "sub" || m.startsWith "records<" then throwAt p sliceMsg
  let (pl, k) ← elabPlaceExpr recv
  let some et := pl.elemTy? | throwAt p s!"`{m}` needs a slice or an array, found {pl.ty}"
  -- record slices (v2 §4.4) can be copied
  unless sliceElem et || (m == "copyFrom" && pl.ty.isSlice && et matches .record _) do
    throwAt p s!"`{m}` needs elements of type U8, U16, U32 or U64, found {et}"
  let needWritable : ElabM Unit :=
    match k with
    | some .var | some (.param .refMut) => pure ()
    | k => throwAt p s!"cannot write through `{displayName pl.root}` with `{m}`: it is {describeKind k}"
  let vals := args.map (·.value)
  -- a load or store of `w` bits at `off` needs a check unless the place is an array whose
  -- length the offset's interval stays within
  let lsChecked (off : Expr) (w : Width) : ElabM Bool := do
    match pl.ty with
    | .array _ len => pure !((← rangeE off).hi + w.bytes ≤ len)
    | _ => pure true
  match ls with
  | some (isStore, be, w) =>
    unless et == .u8 do
      throwAt p s!"`{m}` needs a byte place (elements of type U8), found elements of type {et}"
    if isStore then
      needWritable
      let [o, v] := vals | throwAt p s!"`{m}` takes 2 arguments: `b.{m}(offset, value)`"
      let o' ← elabExpr o (some .u64)
      let v' ← elabExpr v (some (.uint w))
      expectTy p exp .unit
      pure (some (.sliceOp .unit p (.store w be) [pl] [o', v'] (← lsChecked o' w)))
    else
      let [o] := vals | throwAt p s!"`{m}` takes 1 argument: `b.{m}(offset)`"
      let o' ← elabExpr o (some .u64)
      expectTy p exp (.uint w)
      pure (some (.sliceOp (.uint w) p (.load w be) [pl] [o'] (← lsChecked o' w)))
  | none =>
    needWritable
    expectTy p exp .unit
    if m == "fill" then
      let [v] := vals | throwAt p "`fill` takes 1 argument: `dst.fill(value)`"
      let v' ← elabExpr v (some et)
      pure (some (.sliceOp .unit p .fill [pl] [v'] false))
    else
      let [s] := vals | throwAt p "`copyFrom` takes 1 argument: `dst.copyFrom(src)`"
      unless ← isPlaceSyntax s do
        throwAt s.pos "`copyFrom` needs a slice or array place as its source"
      let (sp, _) ← elabPlaceExpr s
      let some st := sp.elemTy? | throwAt s.pos s!"`copyFrom` needs a slice or an array, found {sp.ty}"
      unless st == et do
        throwAt s.pos s!"type mismatch: `copyFrom` copies elements of type {et}, the source has {st}"
      let views := pl.rangeRoot?.isSome && pl.rangeRoot? == sp.rangeRoot?
      if pl.root == sp.root && !views then
        throwAt p s!"`copyFrom`: source and destination are both `{displayName pl.root}`; use two `sub` views of it (their overlap is checked) or two different variables"
      let checked ← match pl.ty, sp.ty with
        | .array _ a, .array _ b =>
          if a != b then throwAt p s!"`copyFrom`: the lengths differ ({a} and {b})"
          pure false
        | _, _ => pure true
      if !views then return some (.sliceOp .unit p .copyFrom [pl, sp] [] checked)
      -- (the offsets of a view may not replace the root: its checks run before the copy)
      if Ownership.writesP pl.root pl || Ownership.writesP pl.root sp then
        throwAt p s!"`copyFrom`: `{displayName pl.root}` is modified by the offset or length of one of its two views"
      -- two views of one root (v2 §4.2): evaluate both, check the overlap, then copy
      let (pl', s1) ← hoistArgPlace pl
      let (sp', s2) ← hoistArgPlace sp
      pure (some (.block .unit (s1 ++ s2 ++ disjointChecks (← get).datas p [pl', sp'] [(0, 1)])
        (.sliceOp .unit p .copyFrom [pl', sp'] [] checked)))

/-- The place and offset of a vector load or store (v1 §7.1): a byte place with a byte
offset (`elems = false`) or a place of lane-typed elements with an element index. Returns
the place, its kind, the offset and whether the access needs its bounds check. -/
partial def elabVecAccess (w : Width) (n : Nat) (what : String) (elems : Bool)
    (b o : Syntax.Expr) : ElabM (Place × Option LocalKind × Expr × Bool) := do
  unless ← isPlaceSyntax b do
    throwAt b.pos s!"{what} needs a slice or array place (a variable, a parameter, or `X.sub(..)`)"
  let (pl, k) ← elabPlaceExpr b
  let some et := pl.elemTy? | throwAt b.pos s!"{what} needs a slice or an array, found {pl.ty}"
  if elems then
    unless et == .uint w do
      throwAt b.pos s!"{what} needs a place with elements of type {Ty.uint w}, found elements of type {et}"
  else
    unless et == .u8 do
      throwAt b.pos s!"{what} needs a byte place (elements of type U8), found elements of type {et}"
  let o' ← elabExpr o (some .u64)
  let need := if elems then n else n * w.bytes
  let checked ← match pl.ty with
    | .array _ len => pure !((← rangeE o').hi + need ≤ len)
    | _ => pure true
  pure (pl, k, o', checked)

/-- `Vec<T, N>.loadLe(b, off)`, `.loadBe(b, off)`, `.load(s, i)` (v1 §7.1). -/
partial def elabVecLoad (p : Pos) (w : Width) (n : Nat) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM Expr := do
  let t := Ty.vec w n
  let what := s!"`{t}.{m}`"
  if args.any (·.name.isSome) then throwAt p s!"{what} takes positional arguments"
  let [b, o] := args.map (·.value)
    | throwAt p s!"{what} takes 2 arguments: `{t}.{m}(place, offset)`"
  let elems := m == "load"
  let (pl, _, o', checked) ← elabVecAccess w n what elems b o
  expectTy p exp t
  pure (.sliceOp t p (.vload w n (m == "loadBe") elems) [pl] [o'] checked)

/-- `v.storeLe(b, off)`, `v.storeBe(b, off)`, `v.store(s, i)` (v1 §7.1). -/
partial def elabVecStore (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM Expr := do
  let v ← elabExpr recv none
  let .vec w n := v.ty | throwAt p s!"unknown method `{m}` on a value of type {v.ty} (it stores a Vec: `v.{m}(place, offset)`)"
  let what := s!"`{m}`"
  if args.any (·.name.isSome) then throwAt p s!"{what} takes positional arguments"
  let [b, o] := args.map (·.value)
    | throwAt p s!"{what} takes 2 arguments: `v.{m}(place, offset)`"
  let elems := m == "store"
  let (pl, k, o', checked) ← elabVecAccess w n what elems b o
  match k with
  | some .var | some (.param .refMut) => pure ()
  | k => throwAt p s!"cannot write through `{displayName pl.root}` with `{m}`: it is {describeKind k}"
  expectTy p exp .unit
  pure (.sliceOp .unit p (.vstore w n (m == "storeBe") elems) [pl] [v, o'] checked)

/-- `Vec<T, N>.loadPartial(s, i, k)` (v1 §7.1): lanes `0 .. k-1` are the elements
`i .. i+k-1` of `s` and the other lanes are 0. It is this block, so it reads nothing outside
those `k` elements and its checks are the ones of `sub` (`k > N`, or the range outside `s`,
is the trap `index out of bounds`):

    { val o = i; val c = k
      var t: Array<T, N> = [0; N]
      t.sub(0, c).copyFrom(s.sub(o, c))
      Vec<T, N>.load(t, 0) } -/
partial def elabVecLoadPartial (p : Pos) (w : Width) (n : Nat) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM Expr := do
  let t := Ty.vec w n
  let what := s!"`{t}.loadPartial`"
  if args.any (·.name.isSome) then throwAt p s!"{what} takes positional arguments"
  let [b, o, k] := args.map (·.value)
    | throwAt p s!"{what} takes 3 arguments: `{t}.loadPartial(place, index, count)`"
  -- the place as `load` wants it, for its messages; nothing of this elaboration is kept
  let saved ← get
  let _ ← elabVecAccess w n what true b o
  set saved
  let A (e : Syntax.Expr) : Syntax.Arg := .mk p none e
  let I (x : String) : Syntax.Expr := .ident p x
  let zero : Syntax.Expr := .intLit p 0 none
  let lane : Syntax.TypeExpr := .named p s!"U{w.bits}"
  let u64 : Syntax.TypeExpr := .named p "U64"
  elabExpr (.block p [
    .valDecl p "vp$o" (some u64) o,
    .valDecl p "vp$c" (some u64) k,
    .varDecl p "vp$t" (some (.array p lane (.lit n))) (.arrayRepeat p zero (.lit n)),
    .expr p (.methodCall p (.methodCall p (I "vp$t") "sub$" [A zero, A (I "vp$c")]) "copyFrom$"
      [A (.methodCall p b "sub$" [A (I "vp$o"), A (I "vp$c")])]),
    .expr p (.vecCons p lane (.intArg p n) (some "load") [A (I "vp$t"), A zero])]) exp

/-- `v.storePartial(s, i, k)` (v1 §7.1): the elements `i .. i+k-1` of `s` become the lanes
`0 .. k-1` of `v`; nothing else is written. The vector is evaluated first, as for `store`.
It is this block, with the checks of `sub`:

    { val x = v; val o = i; val c = k
      var t: Array<T, N> = [0; N]
      x.store(t, 0)
      s.sub(o, c).copyFrom(t.sub(0, c)) } -/
partial def elabVecStorePartial (p : Pos) (recv : Syntax.Expr) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM Expr := do
  -- the receiver's type and the place as `store` wants it, for the messages; nothing of
  -- these elaborations is kept
  let saved ← get
  let v ← elabExpr recv none
  let .vec w n := v.ty | throwAt p s!"unknown method `storePartial` on a value of type {v.ty} (it stores a Vec: `v.storePartial(place, index, count)`)"
  let what := "`storePartial`"
  if args.any (·.name.isSome) then throwAt p s!"{what} takes positional arguments"
  let [b, o, k] := args.map (·.value)
    | throwAt p s!"{what} takes 3 arguments: `v.storePartial(place, index, count)`"
  let (pl, kind, _, _) ← elabVecAccess w n what true b o
  match kind with
  | some .var | some (.param .refMut) => pure ()
  | kind => throwAt p s!"cannot write through `{displayName pl.root}` with `storePartial`: it is {describeKind kind}"
  set saved
  let A (e : Syntax.Expr) : Syntax.Arg := .mk p none e
  let I (x : String) : Syntax.Expr := .ident p x
  let zero : Syntax.Expr := .intLit p 0 none
  let lane : Syntax.TypeExpr := .named p s!"U{w.bits}"
  let u64 : Syntax.TypeExpr := .named p "U64"
  elabExpr (.block p [
    .valDecl p "vp$v" none recv,
    .valDecl p "vp$o" (some u64) o,
    .valDecl p "vp$c" (some u64) k,
    .varDecl p "vp$t" (some (.array p lane (.lit n))) (.arrayRepeat p zero (.lit n)),
    .expr p (.methodCall p (I "vp$v") "store$" [A (I "vp$t"), A zero]),
    .expr p (.methodCall p (.methodCall p b "sub$" [A (I "vp$o"), A (I "vp$c")]) "copyFrom$"
      [A (.methodCall p (I "vp$t") "sub$" [A zero, A (I "vp$c")])])]) exp

/-- `recv.m(args)` on a value whose type head `H` has an extension function `H.m` (`H$m`), or on a
capability whose member `m` exists (SPEC-v3 §4.4): the call `R$m(recv, args)`. -/
partial def elabExtMethod? (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM (Option Expr) := do
  -- only when some extension function or member is called `m` (so builtin methods cost nothing)
  unless (let s := (← get); if s.sfxIx then s.extSfx.contains m
      else s.decls.any (·.name.endsWith ("$" ++ m))) do return none
  -- the receiver's type, without keeping this elaboration
  let rt ← peekTy? recv
  let some t := rt | return none
  let some rn := tyHead? t | return none
  -- `Bytes` is `Buf<U8>`: it also has the extension functions of `Buf<T>` (SPEC-v3 §17.4)
  let found ← match ← findDecl? (rn ++ "$" ++ m) with
    | some d => pure (some d)
    | none => if rn == "Bytes" then findDecl? ("Buf$" ++ m) else pure none
  match found with
  | some (.func d) => some <$> elabFunCall p d (Syntax.Arg.mk recv.pos none recv :: args) exp
  | _ =>
    if let .record _ := t then
      if (← capModelOf? rn).isSome then
        throwAt p s!"capability `{rn}` has no member `{m}`"
    return none

/-- Float methods and statics (SPEC-v3 §5.7): `F32.fromBits(b)`, `x.toF32()`/`toF64()` on
integers and floats, `x.sqrt()`, `x.abs()`, `x.fma(y, z)` (`x * y + z` rounded once),
`x.toBits()`. `none` when `m` is none of these or the receiver is not a float. -/
partial def elabFloatMethod? (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) (thisTy? : Option Ty := none) : ElabM (Option Expr) := do
  if let .ident _ tn := recv then
    if (tn == "F32" || tn == "F64") && (← lookupLocal? tn).isNone && (← findDecl? tn).isNone then
      let w : Width := if tn == "F32" then .w32 else .w64
      -- any other `F32.m(..)` is a static method of an impl (`F32.empty()` of `Monoid`)
      unless m == "fromBits" do return none
      let [a] := args | throwAt p s!"`{tn}.fromBits` takes one argument, the bits as U{w.bits}"
      checkNoConsensus p s!"`{tn}.fromBits`"
      let t := Ty.float w false
      expectTy p exp t
      let b ← elabExpr a.value (some (.uint w))
      return some (.prim t (.float (.fromBits (Prim.wOf w))) [b])
  let conv := m == "toF32" || m == "toF64"
  unless conv || ["sqrt", "rsqrt", "abs", "fma", "toBits", "fast", "exact"].contains m do return none
  if let some t := thisTy? then
    let ok := if conv then args.isEmpty && (t.isFloat || t.isUInt || t.isSInt) else t.isFloat
    unless ok do return none
  if needsContext recv then
    if conv then throwAt p s!"cannot infer the type of the receiver of `{m}()`; add a suffix (e.g. `1u64`)"
    return none
  let r ← elabExpr recv none
  if conv then
    unless args.isEmpty do throwAt p s!"`{m}` takes no arguments"
    let tw : Width := if m == "toF32" then .w32 else .w64
    let t := Ty.float tw false
    expectTy p exp t
    checkNoConsensus p s!"`{m}()`"
    if untypedDiv r then return some (retype r t)
    match r.ty with
    | .float _ true => throwAt p s!"`{m}()` is not defined on FastF32; convert with `.exact()` first"
    | .float w _ => return some (if w == tw then r else .prim t (.float (.cvt (Prim.wOf w) (Prim.wOf tw))) [r])
    | .uint w | .sint w =>
      if w == .w128 then throwAt p s!"`{m}()`: integers of at most 64 bits convert to floats"
      return some (.prim t (.float (.ofInt r.ty.isSInt (Prim.wOf w) (Prim.wOf tw))) [r])
    | rt => throwAt p s!"cannot convert a value of type {rt} with `{m}()`"
  let .float w fast := r.ty | do
    -- not a float: the method of the primitive registry, on the receiver elaborated once
    if args.any (·.name.isSome) then throwAt p s!"unknown method `{m}`"
    return some (← elabPrimMixed p m .method (.inr r :: args.map (.inl ·.value)) exp
      s!"method `{m}`" s!"unknown method `{m}`")
  let fw := Prim.wOf w
  -- `x.fast()` (F32 → FastF32) and `y.exact()` (FastF32 → F32): the only conversions
  -- (SPEC-v3 §5.7), the identity on bits
  if m == "fast" || m == "exact" then
    unless args.isEmpty do throwAt p s!"`{m}` takes no arguments"
    if m == "fast" && (fast || w != .w32) then
      throwAt p s!"`fast()` converts an F32 to FastF32, found {r.ty}"
    if m == "exact" && !fast then
      throwAt p s!"`exact()` converts a FastF32 to F32, found {r.ty}"
    let t := Ty.float w (m == "fast")
    expectTy p exp t
    return some (.prim t (.float (.relabel fw)) [r])
  if m == "toBits" && fast then
    throwAt p "`toBits()` is not defined on FastF32 (its bits are not specified); convert with `.exact()` first"
  let nArgs := if m == "fma" then 2 else 0
  if args.length != nArgs then throwAt p s!"`{m}` takes {nArgs} argument(s), got {args.length}"
  if m == "toBits" then
    expectTy p exp (.uint w)
    return some (.prim (.uint w) (.float (.toBits fw)) [r])
  if m == "rsqrt" && !fast then
    throwAt p "`rsqrt()` is only defined on FastF32 (approximate on GPUs); convert with `.fast()` first"
  expectTy p exp r.ty
  match m with
  | "sqrt" => return some (.prim r.ty (.float (fprimOf r.ty (.sqrt fw))) [r])
  | "rsqrt" => return some (.prim r.ty (.float (.fast (.rsqrt fw))) [r])
  | "abs" => return some (.prim r.ty (.float (fprimOf r.ty (.abs fw))) [r])
  | _ =>
    let ys ← args.mapM fun a => elabExpr a.value (some r.ty)
    return some (.prim r.ty (.float (fprimOf r.ty (.fma fw))) (r :: ys))

partial def elabMethod (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM Expr := do
  -- a method of a heap field of a temporary record (`mk().body.share()`): read in place
  if let some e ← elabViaTempRoot? p recv (fun x => .methodCall p x m args) exp then return e
  unless m.endsWith "$" do
    if let some e ← elabUserMethod? p recv m args exp then return e
  elabBuiltinMethod p recv (builtinCall m) args exp

/-- `r.m(args)` where `m` is the program's: a stored function, a member of a lock, actor,
channel or atomic, a trait's or extension's method. -/
partial def elabUserMethod? (p : Pos) (recv : Syntax.Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM (Option Expr) := do
  -- `r.f(args)` where `f` is a field holding a stored function (SPEC-v3 §3.5 P6)
  if !(← get).fnTypes.isEmpty then
    let st ← get
    let ft ← tryCatch (do let e ← elabExpr (.field p recv m) none; pure (some e.ty))
      (fun _ => pure none)
    set st
    if let some t := ft then
      if (← fnSig? t).isSome then return some (← elabStoredCall p (.field p recv m) t args exp)
  if m == "await" then
    if let some e ← elabAwait? p recv args exp then return some e
  if m == "start" then
    if let some e ← elabActorStart? p recv args exp then return some e
  if m == "share" then
    if let some e ← elabLockedNew? p recv args exp then return some e
  if let some e ← elabLockedCall? p recv m args exp then return some e
  if let some e ← elabActorSend? p recv m args exp then return some e
  if m == "send" || m == "receive" then
    if let some e ← elabChannelOp? p recv m args exp then return some e
  if let some e ← elabAtomicOp? p recv m args exp then return some e
  if let some e ← elabTraitMethod? p recv m args exp then return some e
  elabExtMethod? p recv m args exp

/-- `r.m(args)` where `m` is a built-in method (SPEC-v3 §1.2). -/
partial def elabBuiltinMethod (p : Pos) (recv : Syntax.Expr) (m : String)
    (args : List Syntax.Arg) (exp : Option Ty) (thisTy? : Option Ty := none) : ElabM Expr := do
  if let some e ← elabFloatMethod? p recv m args exp thisTy? then return e
  if m == "copy" then
    let ok ← match thisTy? with
      | none => pure true
      | some t =>
        if (RecordEnv.genericRecord? (← get).datas t).isSome || (t matches .record _) then
          pure true
        else if t.isAdt then
          match recv with
          | .ident q x =>
            match ← lookupLocalAt? q x with
            | some l => pure (((← get).f.narrow.lookup l.uname) matches some (.variant _))
            | none => pure false
          | _ => pure false
        else pure false
    if ok then return ← elabCopy p recv args exp
  if let .ident _ "Bytes" := recv then
    if (← lookupLocal? "Bytes").isNone && (← findDecl? "Bytes").isNone then
      return ← elabBufStatic p .u8 m args exp
  if let .ident _ "String" := recv then
    if (← lookupLocal? "String").isNone && (← findDecl? "String").isNone then
      if m == "fromUtf8" then return ← elabStrOfBytes p args exp true
      throwAt p s!"unknown function `String.{m}` (strings are made by literals, templates, `String(bytes)` and `String.fromUtf8(bytes)`)"
  if let some e ← elabStrMethod? p recv m args exp then return e
  if let some e ← elabMapMethod? p recv m args exp then return e
  if let some e ← elabBufMethod p recv m args exp thisTy? then return e
  if let some e ← elabBufRead? p recv m args exp thisTy? then return e
  if let some e ← elabEnumMember? p recv m (some args) exp then return e
  if (["isSome", "isNull", "unwrapOr"].contains m && thisTy?.all (·.option?.isSome)) ||
      (["isOk", "isErr", "ok", "unwrapOr"].contains m && thisTy?.all (·.result?.isSome)) then
    let r' ← elabExpr recv none
    if let some e ← elabAdtMethod? p r' m args exp then return e
    if args.any (·.name.isSome) then throwAt p s!"unknown method `{m}`"
    return ← elabPrimMixed p m .method (.inr r' :: args.map (.inl ·.value)) exp s!"method `{m}`"
      s!"unknown method `{m}`"
  if let some e ← elabSliceMethod p recv m args exp thisTy? then return e
  match convTarget? m with
  | some (conv, t) =>
    if let some rt := thisTy? then
      unless args.isEmpty && (rt.isUInt || rt.isSInt || rt == .bool || rt.isFloat) do
        throwAt p s!"unknown method `{m}`"
    unless args.isEmpty do throwAt p s!"`{m}` takes no arguments"
    let some (ts, w) := t.int? | throwAt p "internal: conversion target"
    expectTy p exp t
    if conv == .to && needsContext recv then return ← elabExpr recv (some t)
    let r ← elabExpr recv none
    if untypedDiv r then return retype r t
    -- the lossless conversion from `(rs, wr)` to `t` (`none`: there is none)
    let lossless (rs : Bool) (wr : Width) : Option Expr :=
      if !intFits (rs, wr) (ts, w) then none
      else if r.ty == t then some r
      else if rs then some (.cast t .sext r)
      else some (.cast t .zext r)
    match r.ty with
    | .uint wr | .sint wr =>
      let rs := r.ty.isSInt
      match conv with
      | .trunc =>
        if r.ty == t then pure r
        else if w.le wr then pure (.cast t .trunc r)
        else throwAt p s!"`{m}()` cannot widen {r.ty} to {t}; use `.to{t}()`"
      | .to =>
        match lossless rs wr with
        | some e => pure e
        | none =>
          if rs && !ts then
            let tr := if w.le wr then s!" or `.trunc{t}()`" else ""
            throwAt p s!"`{m}()` would lose the sign of {r.ty}; use `.checked{t}()`{tr}"
          else
            throwAt p s!"`{m}()` would narrow {r.ty} to {t}; use `.trunc{t}()` to truncate explicitly or `.checked{t}()`"
      | .checked =>
        match lossless rs wr with
        | some e => pure e
        | none => pure (.cast t .checked r)
    | .bool =>
      if conv != .to || ts then throwAt p s!"`{m}()` needs an integer; use `.toU{w.bits}()` for Bool"
      else pure (.cast t .boolToUInt r)
    | .float _ fast =>
      -- SPEC-v3 §5.7: truncation toward zero, trapping `overflow` on NaN, ±∞ or out of range
      if fast then throwAt p s!"`{m}()` is not defined on FastF32; convert with `.exact()` first"
      if conv != .trunc then
        throwAt p s!"`{m}()`: a float converts to an integer by truncation, `.trunc{t}()` (it traps when the value is NaN, infinite or out of range)"
      if w == .w128 then throwAt p s!"`{m}()`: a float converts to integers of at most 64 bits"
      pure (.cast t .checked r)
    | rt => throwAt p s!"cannot convert a value of type {rt} with `{m}()`"
  | none => do
    if let some rt := thisTy? then
      unless rt matches .vec .. do throwAt p s!"unknown method `{m}`"
    if m == "storeLe" || m == "storeBe" || m == "store" then
      return ← elabVecStore p recv m args exp
    if m == "storePartial" then return ← elabVecStorePartial p recv args exp
    if thisTy?.isSome && !VecPrim.methodNames.contains m then
      throwAt p s!"unknown method `{m}`"
    -- a method of the primitive registry (`x.lane(i)`, `a.eq(b)`, ...)
    if args.any (·.name.isSome) then throwAt p s!"unknown method `{m}`"
    let hint := if ["rotl", "rotr", "mulWide", "mulHi", "addCarry", "subBorrow", "select",
        "clz", "ctz", "byteSwap"].contains m then
        s!" (`{m}` is a function: write `{m}(x, ...)`)" else ""
    -- the help line (a "did you mean" over every method name) only when it is the error
    let decls := (← get).decls
    elabPrimMixed p m .method (.inl recv :: args.map (.inl ·.value)) exp s!"method `{m}`"
      (unknownLazy := some fun _ =>
        Diag.withHelp? s!"unknown method `{m}`{hint}" (if hint.isEmpty then methodHelpOf decls m else none))

-- ### Sum types (SPEC-v3 §1, owner `data`)

/-- The definition of an enum, `Option<T>` or `Result<T, E>`. -/
partial def enumDefOf (p : Pos) (t : Ty) : ElabM DataDef := do
  if let .adt n [] := t then
    if n != "Option" && n != "Result" then let _ ← getEnum p n
  match (RecordEnv.enumDef? (← get).datas t) with
  | some d => pure d
  | none =>
    if (RecordEnv.genericRecord? (← get).datas t).isSome then
      throwAt p s!"{t} is a record, not an enum, Option or Result"
    throwAt p s!"internal error: {t} is not an enum"

/-- Resolve an `enum` declaration (SPEC-v3 §1.2), once. -/
partial def getEnum (p : Pos) (n : String) : ElabM DataDef := do
  let s ← get
  if let some d := RecordEnv.find? s.datas n then return d
  -- an enum being declared, named by one of its own fields (directly or through the fields
  -- of the types those name): a recursive enum (SPEC-v3 §1.7 D4), whose field is boxed
  if s.dataBusy.contains n then
    return { name := n, fields := [], isEnum := true }
  let some (.enum d) ← findDecl? n | throwAt p s!"unknown enum `{n}`"
  modify fun s => { s with dataBusy := n :: s.dataBusy }
  withTvars (d.tparams.map (·.2)) do
  checkTparams d.tparams s!"`enum {n}`"
  if !d.tparams.isEmpty && d.repr.isSome then
    throwAt d.pos s!"a generic enum cannot have a repr type"
  if d.variants.length > 65536 then
    throwAt d.pos s!"`enum {n}` has {d.variants.length} variants; at most 65536 are allowed"
  let repr ← d.repr.mapM fun te => do
    match ← resolveTy te with
    | .uint .w8 => pure Width.w8
    | .uint .w16 => pure .w16
    | .uint .w32 => pure .w32
    | t => throwAt te.pos s!"the repr type of `enum {n}` must be U8, U16 or U32, found {t}"
  let withDiscr := d.variants.filter (·.discr.isSome)
  if !withDiscr.isEmpty && withDiscr.length != d.variants.length then
    throwAt d.pos s!"`enum {n}`: give a discriminant to every variant or to none"
  if !withDiscr.isEmpty && repr.isNone then
    throwAt d.pos s!"`enum {n}`: explicit discriminants need a repr type (`enum {n}: U8 {"{"} .. {"}"}`)"
  let mut vs : List VariantDef := []
  let mut k := 0
  for v in d.variants do
    if vs.any (·.name == v.name) then throwAt v.pos s!"duplicate variant `{v.name}` in `enum {n}`"
    if repr.isSome && !v.fields.isEmpty then
      throwAt v.pos s!"`enum {n}` has a repr type, so its variants cannot have fields"
    let discr := v.discr.getD k
    if let some w := repr then
      unless w.fits discr do
        throwAt v.pos s!"discriminant {discr} of `{n}.{v.name}` does not fit in {Ty.uint w} (max {w.maxVal})"
    if vs.any (·.discr == discr) then
      throwAt v.pos s!"discriminant {discr} of `{n}.{v.name}` is already used"
    let mut fields : List FieldDef := []
    for f in v.fields do
      if fields.any (·.name == f.name) then
        throwAt f.pos s!"duplicate field `{f.name}` in `{n}.{v.name}`"
      if f.mutable then throwAt f.pos s!"field `{f.name}`: enum fields are `val`"
      let (t, labels) ← resolveTyAt .field f.ty
      if labels != .pub then
        throwAt f.pos s!"field `{f.name}` of `{n}.{v.name}`: enum fields are public (no `Secret`)"
      -- a field whose type mentions an enum being declared is a heap cell (SPEC-v3 §1.7 D4)
      let boxed ← mentionsBusyEnum t
      if boxed then
        if let some why := unboxable t then
          throwAt f.pos s!"not implemented yet: a field of a recursive enum whose type is {why} ({t})"
      fields := fields ++ [{ name := f.name, ty := t, boxed }]
    if v.fields.any (·.default.isSome) then
      checkDefaults s!"`{n}.{v.name}`" ((v.fields.zip fields).map fun (q, f) =>
        (q.pos, q.name, q.default, ({ name := f.name, ty := f.ty, mode := .own } : Param)))
    vs := vs ++ [{ name := v.name, fields, discr }]
    k := k + 1
  if vs.any (·.fields.any (·.boxed)) && vs.all (·.fields.any (·.boxed)) then
    throwAt d.pos s!"recursive enum `{n}` needs a variant without a field of its own type (else it has no finite value)"
  let dd : DataDef := { name := n, fields := [], isEnum := true, variants := vs, repr,
                        tparams := d.tparams.map (·.2) }
  modify fun s => { s with datas := s.datas ++ [dd], dataBusy := s.dataBusy.erase n }
  return dd

/-- Does `t` mention an enum that is being declared (so a field of that type is boxed)? -/
partial def mentionsBusyEnum (t : Ty) : ElabM Bool := do
  match t with
  | .adt n as =>
    if (← get).dataBusy.contains n then
      if let some (.enum _) ← findDecl? n then return true
    as.anyM mentionsBusyEnum
  | .array e _ | .buf e | .slice e => mentionsBusyEnum e
  | .tuple ts => ts.anyM mentionsBusyEnum
  | _ => pure false

/-- Why a value of type `t` cannot be held in a cell (`none`: it can): the type of a boxed
field is an enum, `Option`/`Result`, or a generic record holding one. -/
partial def unboxable : Ty → Option String
  | .adt .. => none
  | .array .. => some "an array"
  | .buf _ => some "a buffer"
  | .tuple _ => some "a tuple"
  | _ => some "not an enum or record"

/-- `E.V` / `Some` / `None` / `null` / `Ok` / `Err` against the sum type `t`: the variant
number and its definition. -/
partial def variantOf (p : Pos) (t : Ty) (q : String) : ElabM (Nat × VariantDef) := do
  let d ← enumDefOf p t
  let parts := q.splitOn "."
  let vn := parts.getLastD q
  let en := ".".intercalate parts.dropLast
  let ok := match t with
    | .adt "Option" _ => (en == "" || en == "Option") && (vn == "Some" || vn == "None" || vn == "null")
    | .adt "Result" _ => (en == "" || en == "Result") && (vn == "Ok" || vn == "Err")
    | .adt e _ => en == e
    | _ => false
  let vn := if vn == "null" then "None" else vn
  match (if ok then d.variant? vn else none) with
  | some r => pure r
  | none => throwAt p s!"`{q}` is not a variant of {t}"

/-- Can `x` be smart-cast (SPEC-v3 §1.2)? A `val`, a `for` variable, a by-value or `&`
parameter. -/
partial def smartCastable (l : Local) : Bool :=
  match l.kind with
  | .var | .param .refMut => false
  | _ => true

/-- The narrowing `n` of the name `x` (if `x` is a local), or the blocked one when `x` is
mutable. -/
partial def narrowName (x : Syntax.Expr) (n : Narrow) : ElabM (List (String × Narrow)) := do
  match x with
  | .ident q nm =>
    match ← lookupLocalAt? q nm with
    | some l => pure [(l.uname, if smartCastable l then n else .blocked)]
    | none => pure []
  | _ => pure []

partial def withNarrow {α} (ns : List (String × Narrow)) (act : ElabM α) : ElabM α := do
  if ns.isEmpty then return ← act
  let saved := (← get).f.narrow
  modifyF fun f => { f with narrow := ns ++ f.narrow }
  let r ← act
  modifyF fun f => { f with narrow := saved }
  pure r

/-- The narrowings a condition gives its then-branch and its else-branch: `x != null`,
`x == null`, `x is Q`, `x !is Q`. -/
partial def condNarrow (c : Syntax.Expr) :
    ElabM (List (String × Narrow) × List (String × Narrow)) := do
  match c with
  | .binary _ .ne x (.null _) => pure (← narrowName x .unwrapped, [])
  | .binary _ .eq x (.null _) => pure ([], ← narrowName x .unwrapped)
  -- `a && b` is true when both are; `a || b` is false when both are (the right operand is
  -- elaborated under the left one's case, so the narrowings compose); `!a` swaps them
  | .binary _ .and a b =>
    let (aT, _) ← condNarrow a
    let (bT, _) ← withNarrow aT (condNarrow b)
    pure (aT ++ bT, [])
  | .binary _ .or a b =>
    let (_, aE) ← condNarrow a
    let (_, bE) ← withNarrow aE (condNarrow b)
    pure ([], aE ++ bE)
  | .unary _ .not a =>
    let (aT, aE) ← condNarrow a
    pure (aE, aT)
  -- a branch hint (SPEC-v3 §6.13) is its argument
  | .call _ "likely" [.mk _ none a _] | .call _ "unlikely" [.mk _ none a _] => condNarrow a
  | .isE p x neg q =>
    let .ident qp nm := x | return ([], [])
    let some l ← lookupLocalAt? qp nm | return ([], [])
    unless l.ty.isAdt do return ([], [])
    let (v, _) ← variantOf p l.ty q
    let ns ← narrowName x (.variant v)
    pure (if neg then ([], ns) else (ns, []))
  | _ => pure ([], [])

/-- `e` itself if it is a variable, else a fresh `val` holding it. -/
partial def bindTmp (p : Pos) (e : Expr) : ElabM (Expr × List Stmt) := do
  match e with
  | .var .. => pure (e, [])
  | _ =>
    let n ← freshTemp
    pure (.var e.ty n .own, [.let p n e.ty false e])

/-- `bindTmp e` for an operand evaluated before `other`: a variable that `other` writes is
copied too, so that it is read before the write. -/
partial def bindTmpBefore (p : Pos) (e other : Expr) : ElabM (Expr × List Stmt) := do
  if let .var _ n _ := e then
    if Ownership.writesE n other then
      let t ← freshTemp
      return (.var e.ty t .own, [.let p t e.ty false e])
  bindTmp p e

/-- A block around `e` with the statements `lets` first. -/
partial def withLets (lets : List Stmt) (e : Expr) : Expr :=
  if lets.isEmpty then e else .block e.ty lets e

/-- Branches with narrowings (an `if` or `when` with smart casts); like `elabBranches`. -/
partial def elabBranchesN (bs : List (Syntax.Expr × List (String × Narrow))) (exp : Option Ty) :
    ElabM (List Expr × Ty) := do
  match exp with
  | some t =>
    let es ← bs.mapM fun (b, ns) => withNarrow ns (elabBranch b (some t))
    pure (es.map (retype · t), t)
  | none =>
    let idx := List.range bs.length
    let ctx (i : Nat) := needsContext ((bs.getD i default).1)
    let order := idx.filter (fun i => !ctx i) ++ idx.filter ctx
    let mut known : Option Ty := none
    let mut done : List (Nat × Expr) := []
    for i in order do
      let (b, ns) := bs.getD i default
      let e ← withNarrow ns (elabExpr b known)
      if known.isNone && !divE e then known := some e.ty
      done := (i, e) :: done
    let ty := known.getD ((done.lookup (order.headD 0)).map (·.ty) |>.getD .unit)
    let mut out : List Expr := []
    for i in idx do
      let e := (done.lookup i).getD default
      if e.ty == ty then out := out ++ [e]
      else if divE e then out := out ++ [retype e ty]
      else throwAt (bs.getD i default).1.pos s!"branches have different types: expected {ty}, found {e.ty}"
    pure (out, ty)

/-- Construct variant `v` of `t` from call arguments (positional, then named). -/
partial def elabVariantCons (p : Pos) (t : Ty) (v : Nat) (vd : VariantDef)
    (args : List Syntax.Arg) : ElabM Expr := do
  -- the declared defaults of the variant's fields (SPEC-v3 §1.2)
  let defaults : List (Option Syntax.Expr) ← match t with
    | .adt en _ => do
      match ← findDecl? en with
      | some (.enum ed) => pure (match ed.variants.find? (·.name == vd.name) with
        | some sv => sv.fields.map (·.default)
        | none => [])
      | _ => pure []
    | _ => pure []
  let lastIsFn ← match vd.fields.getLast? with
    | some f => pure (← fnSig? f.ty).isSome
    | none => pure false
  let order ← matchArgs p s!"variant `{vd.name}`" (vd.fields.map (·.name)) args
    (defaults.map (·.isSome)) lastIsFn
  if order.length < vd.fields.length then
    let prms : List Param := vd.fields.map fun f => { name := f.name, ty := f.ty, mode := .own }
    let (lets, cargs) ← elabWithDefaults s!"variant `{vd.name}`" prms defaults order args
    let es := cargs.map fun c => match c with | .val e => e | _ => default
    return .block t lets (.construct t v es)
  if order == List.range order.length then
    let es ← (vd.fields.zip args).mapM fun (f, a) => elabExpr a.value (some f.ty)
    pure (.construct t v es)
  else
    let mut lets : List Stmt := []
    let mut tmps : List (Nat × Expr) := []
    for (k, a) in order.zip args do
      let f := vd.fields.getD k default
      let e ← elabExpr a.value (some f.ty)
      let n ← freshTemp
      lets := lets ++ [.let a.pos n f.ty false e]
      tmps := tmps ++ [(k, .var f.ty n .own)]
    let fs := (List.range vd.fields.length).map fun k => (tmps.lookup k).getD default
    pure (.block t lets (.construct t v fs))

/-- `Some(x)`, `Ok(x)`, `Err(e)` (SPEC-v3 §1.2). -/
partial def elabBuiltinCons (p : Pos) (f : String) (args : List Syntax.Arg) (exp : Option Ty) :
    ElabM Expr := do
  let [a] := args | throwAt p s!"`{f}` takes one argument"
  if a.name.isSome then throwAt a.pos s!"`{f}` takes a positional argument"
  match f, exp with
  | "Some", some t@(.adt "Option" [u]) =>
    pure (.construct t 1 [← elabExpr a.value (some u)])
  | "Some", none =>
    let x ← elabExpr a.value none
    if x.ty.isUnit && divE x then return x
    checkPayload a.pos x.ty
    pure (.construct (Ty.option x.ty) 1 [x])
  | "Ok", some t@(.adt "Result" [u, _]) => pure (.construct t 0 [← elabExpr a.value (some u)])
  | "Err", some t@(.adt "Result" [_, e]) => pure (.construct t 1 [← elabExpr a.value (some e)])
  | "Ok", none | "Err", none =>
    throwAt p s!"cannot infer the type of `{f}(..)`: it needs an expected Result<T, E> (annotate the binding or the return type)"
  | _, some t => throwAt p s!"type mismatch: expected {t}, found `{f}(..)`"
  | _, _ => throwAt p s!"internal error: {f}"

/-- Types that can be a field of a sum type in v3 (no slices, tuples or vectors). -/
partial def checkPayload (p : Pos) (t : Ty) : ElabM Unit := do
  match t with
  | .slice _ => throwAt p sliceMsg
  | .tuple _ => throwAt p "a tuple cannot be a field of an enum, Option or Result"
  | t@(.adt ..) =>
    if t.isTupleRec then throwAt p "a tuple cannot be a field of an enum, Option or Result"
  | .vec .. => throwAt p vecMsg
  | _ => pure ()

/-- `null`/`None` for the expected `T?`. -/
partial def elabNull (p : Pos) (what : String) (exp : Option Ty) : ElabM Expr := do
  match exp with
  | some t@(.adt "Option" [_]) => pure (.construct t 0 [])
  | some t => throwAt p s!"type mismatch: expected {t}, found `{what}`"
  | none => throwAt p s!"cannot infer the type of `{what}`: it needs an expected optional type T? (annotate the binding, or compare it with a value)"

/-- `x is Q` / `x !is Q`. -/
partial def elabIs (p : Pos) (e : Syntax.Expr) (neg : Bool) (q : String) (exp : Option Ty) :
    ElabM Expr := do
  expectTy p exp .bool
  -- a heap value that is a place is tested in place, not moved (SPEC-v3 §2.3)
  let hp ← heapPlace? e
  let e' ← match hp with
    | some pl => pure (placeExpr pl)
    | none => elabExpr e none
  unless e'.ty.isAdt do throwAt p s!"`is` needs an enum, Option or Result, found {e'.ty}"
  let (v, _) ← variantOf p e'.ty q
  let d ← enumDefOf p e'.ty
  if d.variants.length == 1 then
    if let some pl := hp then
      -- the only variant: nothing to test, but the operands of the place are still evaluated and
      -- its checks run (an index may trap); the value is neither read nor moved
      let (_, ss) ← hoistArgPlace pl
      if ss.isEmpty then return .boolLit .bool !neg
      return .block .bool ss (.boolLit .bool !neg)
    return .block .bool [.expr p e'] (.boolLit .bool !neg)
  pure (.cases .bool e' [.mk [v] (.boolLit .bool !neg)] (some (.boolLit .bool neg)))

/-- `a ?: b` (SPEC-v3 §1.2): `a`'s value when not null, else `b`. -/
partial def elabElvis (p : Pos) (a b : Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  let a' ← elabExpr a (exp.map Ty.option)
  let some t := a'.ty.option?
    | throwAt p s!"`?:` needs an optional value (T?) on its left, found {a'.ty}"
  let (x, lets) ← bindTmp p a'
  let b' ← elabExpr b (some t)
  let b' := retype b' t
  pure (withLets lets (.cases t x [.mk [1] (.variantField t x 1 0), .mk [0] b'] none))

/-- `e!!`: the value, or the trap `unwrap`. -/
partial def elabUnwrap (p : Pos) (e : Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  let e' ← elabExpr e (if needsContext e then exp.map Ty.option else none)
  let (x, lets) ← bindTmp p e'
  match e'.ty with
  | .adt "Option" [t] =>
    expectTy p exp t
    pure (withLets lets (.cases t x [.mk [1] (.variantField t x 1 0), .mk [0] (.unwrapFail t p)] none))
  | .adt "Result" [t, _] =>
    expectTy p exp t
    pure (withLets lets (.cases t x [.mk [0] (.variantField t x 0 0), .mk [1] (.unwrapFail t p)] none))
  | t => throwAt p s!"`!!` needs an optional value or a Result, found {t}"

/-- Postfix `e?`: propagate `Err` / `null` to the caller. -/
partial def elabTry (p : Pos) (e : Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  let f := (← get).f
  if f.inLambda then
    throwAt p "non-local exit from a lambda: `?` would return from the enclosing function (SPEC-v3 §3.5)"
  let e' ← elabExpr e none
  if f.ctx != .func then throwAt p "`?` returns from the function: it is only allowed inside a function body"
  let rt := f.ret.getD .unit
  let (x, lets) ← bindTmp p e'
  match e'.ty, rt with
  | .adt "Result" [t, er], .adt "Result" [_, er'] =>
    if er != er' then
      throwAt p s!"`?` propagates the error type {er}, but the function returns {rt}; the error types must be equal (map the error first)"
    expectTy p exp t
    let errRet := Expr.block t [.ret p (.construct rt 1 [.variantField er x 1 0])] (.unreachable t)
    pure (withLets lets (.cases t x [.mk [0] (.variantField t x 0 0), .mk [1] errRet] none))
  | .adt "Option" [t], .adt "Option" [_] =>
    expectTy p exp t
    let nullRet := Expr.block t [.ret p (.construct rt 0 [])] (.unreachable t)
    pure (withLets lets (.cases t x [.mk [1] (.variantField t x 1 0), .mk [0] nullRet] none))
  | .adt "Result" [_, er], _ =>
    throwAt p s!"`?` on a Result needs a function returning Result<_, {er}>, but this one returns {rt}"
  | .adt "Option" [_], _ =>
    throwAt p s!"`?` on an optional value needs a function returning an optional (U?), but this one returns {rt}"
  | t, _ => throwAt p s!"`?` needs a Result or an optional value, found {t}"

/-- `x?.f` / `x?.m(args)`: `when (x) { null -> null; is Some -> Some(x.value.f) }`; when
`x.value.f` is itself optional, it is the result (so chains stay `T?`). -/
partial def elabSafeMember (p : Pos) (r : Syntax.Expr) (n : String)
    (args : Option (List Syntax.Arg)) (exp : Option Ty) : ElabM Expr := do
  -- a local holding a heap payload is read in place, not moved (SPEC-v3 §2.12): the member
  -- is elaborated under the smart cast `x != null`
  if let .ident q x := r then
    if let some l ← lookupLocalAt? q x then
      if let some t := l.ty.option? then
        if ← heapTyE t then
          let inner : Syntax.Expr := match args with
            | none => .field p (.ident q x) n
            | some as => .methodCall p (.ident q x) n as
          let m ← withNarrow [(l.uname, .unwrapped)] (elabExpr inner none)
          -- the payload of a `var` is read in place, after the arguments have run: none of
          -- them may write the variable (it could hold `null` by then)
          if !smartCastable l && Ownership.writesE l.uname m then
            throwAt p s!"`{x}` is changed while `{x}?.{n}` reads its value in place; compute the argument first (`val v = ...`), or take the value out of `{x}` first"
          checkPayload p m.ty
          let (rt, someE) := match m.ty with
            | .adt "Option" [_] => (m.ty, m)
            | mt => (Ty.option mt, Expr.construct (Ty.option mt) 1 [m])
          expectTy p exp rt
          return .cases rt (.var l.ty l.uname l.mode) [.mk [1] someE, .mk [0] (.construct rt 0 [])] none
  let r' ← elabExpr r none
  let t ← match r'.ty with
    | .adt "Option" [t] => pure t
    | .adt "Result" _ =>
      throwAt p "?. needs an optional value; to propagate the error and then read the field, write (e?).f"
    | t => throwAt p s!"?. needs an optional value (T?), found {t}"
  let (x, lets) ← bindTmp p r'
  pushScope
  let l ← bindLocal p "$value" t .val
  let inner : Syntax.Expr := match args with
    | none => .field p (.ident p "$value") n
    | some as => .methodCall p (.ident p "$value") n as
  let m ← elabExpr inner none
  popScope
  checkPayload p m.ty
  let (rt, someE) := match m.ty with
    | .adt "Option" [_] => (m.ty, m)
    | mt => (Ty.option mt, Expr.construct (Ty.option mt) 1 [m])
  expectTy p exp rt
  let someArm := Expr.block rt [.let p l.uname t false (.variantField t x 1 0)] someE
  pure (withLets lets (.cases rt x [.mk [1] someArm, .mk [0] (.construct rt 0 [])] none))

/-- `==` of two field values of type `t` (both pure reads): integers and `Bool` compare,
enums, records and value classes structurally; `none` for a type without `==`. -/
partial def fieldEq? (p : Pos) (t : Ty) (fa fb : Expr) : ElabM (Option Expr) := do
  -- a type parameter with the bound `Eq` (SPEC-v3 §3.4): `Eq.eq(a, b)`
  if let .tvar _ := t then
    unless ← implements t "Eq" do return none
    pushScope
    let la ← bindLocal p "feq$a" t .val
    let lb ← bindLocal p "feq$b" t .val
    let e ← elabExpr (.call p "Eq.eq" [.mk p none (.ident p "feq$a"), .mk p none (.ident p "feq$b")])
      (some .bool)
    popScope
    return some (.block .bool [.let p la.uname t false fa, .let p lb.uname t false fb] e)
  match t with
  | .bool | .uint _ | .sint _ => some <$> mkBinary p .eq fa fb
  | .unit => pure (some (.boolLit .bool true))
  | .adt .. =>
    if let some dd := RecordEnv.genericRecord? (← get).datas t then
      let (xa, la) ← bindTmp p fa
      let (xb, lb) ← bindTmp p fb
      return some (withLets (la ++ lb) (← recordEqDef p dd xa xb))
    let (xa, la) ← bindTmp p fa
    let (xb, lb) ← bindTmp p fb
    pure (some (withLets (la ++ lb) (← adtEq p t xa xb)))
  | .record rn =>
    let (xa, la) ← bindTmp p fa
    let (xb, lb) ← bindTmp p fb
    pure (some (withLets (la ++ lb) (← recordEq p rn xa xb)))
  | .array et n =>
    -- element by element (arrays are small values here; a loop is not needed for `==`)
    let mut conj : Option Expr := none
    for i in List.range n do
      let ia := Expr.index et p fa (.lit .u64 i) false
      let ib := Expr.index et p fb (.lit .u64 i) false
      let some c ← fieldEq? p et ia ib | return none
      conj := some (match conj with | none => c | some c0 => .binary .bool p .and c0 c)
    pure (some (conj.getD (.boolLit .bool true)))
  | _ => pure none

/-- Structural `==` of two values of the record (or value class) `rn`, both bound to
variables (SPEC-v3 §1.2): fields equal in declaration order. -/
partial def recordEq (p : Pos) (rn : String) (a b : Expr) : ElabM Expr := do
  recordEqDef p (← getData p rn) a b

/-- Structural `==` of two values of the record `dd` (a generic record's definition is
instantiated at its arguments; its fields are named on the generic, as Mono expects). -/
partial def recordEqDef (p : Pos) (dd : DataDef) (a b : Expr) : ElabM Expr := do
  let rn := dd.name
  let mut conj : Option Expr := none
  for (fd, k) in dd.fields.zipIdx do
    let fa := Expr.field fd.ty a rn fd.name k
    let fb := Expr.field fd.ty b rn fd.name k
    -- a large array of public scalars: the loop of `==` on arrays, not one test per element
    let loop := fd.labels == .pub && (match fd.ty with
      | .array .bool n | .array (.uint _) n | .array (.sint _) n => n > 256
      | _ => false)
    let some c ← if loop then some <$> elabArrayCompare p .eq fa fb else fieldEq? p fd.ty fa fb
      | throwAt p s!"`==` on {rn} needs `==` on its field `{fd.name}` of type {fd.ty}"
    conj := some (match conj with | none => c | some c0 => .binary .bool p .and c0 c)
  pure (conj.getD (.boolLit .bool true))

/-- `a op b` on two arrays of one type (SPEC-v3 §3.4): `==`/`!=` element by element,
`<`, `<=`, `>`, `>=` lexicographically (the first differing element decides). Desugared to
surface code over the two operands bound to names, so each element comparison is the
ordinary one for the element type (integers, records, enums, nested arrays). -/
partial def elabArrayCompare (p : Pos) (op : Syntax.BinOp) (l r : Expr) : ElabM Expr := do
  let .array _ n := l.ty | throwAt p "internal error: not an array"
  let I (x : String) : Syntax.Expr := .ident p x
  let N (k : Nat) : Syntax.Expr := .intLit p k (some .u64)
  let S (k : Int) : Syntax.Expr :=
    if k < 0 then .unary p .neg (.intLit p k.natAbs (some .i32)) else .intLit p k.natAbs (some .i32)
  pushScope
  let la ← bindLocal p "acmp$a" l.ty .val
  let lb ← bindLocal p "acmp$b" r.ty .val
  let elt (x : String) : Syntax.Expr := .index p (I x) (I "acmp$i")
  let body : Syntax.Expr ← if op == .eq || op == .ne then
      -- `{ var r = true; for (i ..) { if (a[i] != b[i]) { r = false; break } }; r }`
      let e : Syntax.Expr := .block p [
        .varDecl p "acmp$r" none (.boolLit p true),
        .forRange p "acmp$i" (some (.named p "U64")) (N 0) (N n) [
          .expr p (.ifE p (.binary p .ne (elt "acmp$a") (elt "acmp$b"))
            (.block p [.assign p (.var p "acmp$r") none (.boolLit p false), .brk p]) none)],
        .expr p (I "acmp$r")]
      pure (if op == .ne then .unary p .not e else e)
    else
      -- `{ var r = 0; for (i ..) { if (a[i] != b[i]) { r = if (a[i] < b[i]) -1 else 1; break } }; r } op 0`
      let c : Syntax.Expr := .block p [
        .varDecl p "acmp$r" (some (.named p "I32")) (S 0),
        .forRange p "acmp$i" (some (.named p "U64")) (N 0) (N n) [
          .expr p (.ifE p (.binary p .ne (elt "acmp$a") (elt "acmp$b"))
            (.block p [
              .assign p (.var p "acmp$r") none
                (.ifE p (.binary p .lt (elt "acmp$a") (elt "acmp$b")) (S (-1)) (some (S 1))),
              .brk p]) none)],
        .expr p (I "acmp$r")]
      pure (.binary p op c (S 0))
  let e ← elabExpr body (some .bool)
  popScope
  pure (.block .bool [.let p la.uname l.ty false l, .let p lb.uname r.ty false r] e)

/-- Structural `==` of two values of the sum type `t` (both bound to variables). -/
partial def adtEq (p : Pos) (t : Ty) (a b : Expr) : ElabM Expr := do
  if ← heapEnumE t then
    throwAt p s!"`==` on {t}, an enum holding heap values (a recursive enum), compares through its `Eq` impl: add `@derive(Eq)` to its declaration"
  let d ← enumDefOf p t
  let arms ← d.variants.zipIdx.mapM fun (vd, i) => do
    let mut conj : Option Expr := none
    for (fd, k) in vd.fields.zipIdx do
      let fa := Expr.variantField fd.ty a i k
      let fb := Expr.variantField fd.ty b i k
      let c ← match fd.ty with
        | .bool | .uint _ | .sint _ => mkBinary p .eq fa fb
        | .unit => pure (Expr.boolLit .bool true)
        | .adt .. =>
          let (xa, la) ← bindTmp p fa
          let (xb, lb) ← bindTmp p fb
          pure (withLets (la ++ lb) (← adtEq p fd.ty xa xb))
        | ft@(.record _) => match ← fieldEq? p ft fa fb with
          | some c => pure c
          | none => throwAt p s!"`==` on {t} needs `==` on the field of variant `{vd.name}` of type {ft}"
        | ft => throwAt p s!"not implemented yet: `==` on {t}, whose variant `{vd.name}` has a field of type {ft}"
      conj := some (match conj with
        | none => c
        | some c0 => .binary .bool p .and c0 c)
    let same := conj.getD (.boolLit .bool true)
    let body := if d.variants.length == 1 then same
      else Expr.cases .bool b [.mk [i] same] (some (.boolLit .bool false))
    pure (CaseArm.mk [i] body)
  pure (.cases .bool a arms none)

/-- `when (subject) { patterns -> body ... }` (SPEC-v3 §1.2). -/
partial def elabWhenS (p : Pos) (subj : Syntax.Expr) (arms : List Syntax.WhenSArm)
    (el : Option Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  -- a heap value that is a place is matched in place, not moved (SPEC-v3 §2.3)
  let s' ← match ← heapPlace? subj with
    | some pl => pure (placeExpr pl)
    | none => elabExpr subj none
  if untypedDiv s' then return retype s' (exp.getD .unit)
  let (x, lets) ← bindTmp p s'
  let discard := exp == some .unit
  match s'.ty with
  | t@(.adt ..) =>
    let d ← enumDefOf p t
    let mut covered : List Nat := []
    let mut armsV : List (List Nat × List (String × Narrow)) := []
    for a in arms do
      let mut vs : List Nat := []
      let mut ns : List (String × Narrow) := []
      for pat in a.pats do
        let (v, isPat) ← match pat with
          | .name q n =>
            let (v, vd) ← variantOf q t n
            unless vd.fields.isEmpty do
              throwAt q s!"variant `{n}` has fields: match it with `is {n}`"
            pure (v, false)
          | .isV q n => do
            let (v, _) ← variantOf q t n
            pure (v, true)
          | .lit e => throwAt e.pos s!"a literal pattern cannot match a value of type {t}"
        if covered.contains v || vs.contains v then
          throwAt pat.pos s!"unreachable arm: `{(d.variants.getD v default).name}` is already covered"
        vs := vs ++ [v]
        if isPat && a.pats.length == 1 && (s' matches .var ..) then
          ns ← narrowName subj (.variant v)
      covered := covered ++ vs
      armsV := armsV ++ [(vs, ns)]
    let missing := (List.range d.variants.length).filter (!covered.contains ·)
    match el with
    | some e =>
      if missing.isEmpty then throwAt e.pos "unreachable `else`: every variant is already covered"
    | none =>
      unless missing.isEmpty do
        let names := missing.map fun v => s!"`{(d.variants.getD v default).name}`"
        throwAt p s!"`when` is not exhaustive: missing {", ".intercalate names}; add arms for them or an `else ->` arm"
    let bodies := (arms.zip armsV).map (fun (a, (_, ns)) => (a.body, ns)) ++
      (el.map fun e => [(e, ([] : List (String × Narrow)))]).getD []
    let (bs, ty) ← if discard then do
        let es ← bodies.mapM fun (b, ns) => withNarrow ns (elabBranch b (some .unit))
        pure (es, Ty.unit)
      else elabBranchesN bodies exp
    let caseArms := (armsV.zip bs).map fun ((vs, _), b) => CaseArm.mk vs b
    let dflt := if el.isSome then bs.getLast? else none
    pure (withLets lets (.cases ty x caseArms dflt))
  | t@(.bool) | t@(.uint _) | t@(.sint _) =>
    let mut conds : List Expr := []
    let mut seen : List Expr := []
    for a in arms do
      let mut c : Option Expr := none
      for pat in a.pats do
        let pe : Syntax.Expr ← match pat with
          | .lit e => pure e
          | .name q n => pure (.ident q n)
          | .isV q _ => throwAt q s!"`is` needs an enum subject, found {t}"
        let v ← elabExpr pe (some t)
        if seen.contains v then throwAt pat.pos s!"unreachable arm: this value is already covered"
        seen := seen ++ [v]
        let ci ← mkBinary pat.pos .eq x v
        c := some (match c with
          | none => ci
          | some c0 => .binary .bool pat.pos .or c0 ci)
      conds := conds ++ [c.getD (.boolLit .bool false)]
    let boolFull := t == .bool && seen.contains (.boolLit .bool true) &&
      seen.contains (.boolLit .bool false)
    match el with
    | some e => if boolFull then throwAt e.pos "unreachable `else`: both `true` and `false` are covered"
    | none =>
      unless boolFull do
        throwAt p s!"`when` on {t} is not exhaustive; add an `else ->` arm"
    let bodies := arms.map (·.body) ++ el.toList
    let (bs, ty) ← if discard then do
        let es ← bodies.mapM (elabBranch · (some .unit))
        pure (es, Ty.unit)
      else elabBranches bodies exp
    let r := if el.isSome then nestIte ty conds bs.dropLast (bs.getLastD default)
      else nestIte ty conds.dropLast bs.dropLast (bs.getLastD default)
    pure (withLets lets r)
  | t => throwAt subj.pos s!"`when (..)` needs an enum, Option, Result, Bool or integer subject, found {t}"

/-- `E.V` (a unit variant) when `E` names an enum; `none` otherwise. -/
partial def elabEnumMember? (p : Pos) (r : Syntax.Expr) (n : String)
    (args : Option (List Syntax.Arg)) (exp : Option Ty) : ElabM (Option Expr) := do
  let .ident q en := r | return none
  if (← lookupLocalAt? q en).isSome then return none
  let some (.enum _) ← findDecl? en | return none
  let d ← getEnum q en
  unless d.tparams.isEmpty do
    -- a variant of a generic enum (SPEC-v3 §3.2): type arguments as for a generic record
    if n == "fromDiscriminant" then
      throwAt p s!"`fromDiscriminant` is not available on the generic enum `{en}`"
    let some vr := d.variant? n | throwAt p (Diag.withHelp? s!"`enum {en}` has no variant `{n}`" (Diag.didYouMean? n (d.variants.map (·.name))))
    match args with
    | none =>
      unless vr.2.fields.isEmpty do
        throwAt p s!"variant `{en}.{n}` has fields: construct it with `{en}.{n}(..)`"
      return some (← elabGenericCons p d (some vr) [] exp none)
    | some as => return some (← elabGenericCons p d (some vr) as exp none)
  let t := Ty.adt en []
  if n == "fromDiscriminant" then
    let some as := args | throwAt p s!"`{en}.fromDiscriminant` is a function: `{en}.fromDiscriminant(n)`"
    let [a] := as | throwAt p "`fromDiscriminant` takes one argument"
    unless d.variants.all (·.fields.isEmpty) do
      throwAt p s!"`{en}.fromDiscriminant` needs an enum whose variants have no fields"
    let rt := Ty.uint d.tagWidth
    let ot := Ty.option t
    expectTy p exp ot
    let v ← elabExpr a.value (some rt)
    let (x, lets) ← bindTmp p v
    let mut r : Expr := .construct ot 0 []
    for (vd, i) in d.variants.zipIdx.reverse do
      r := .ite ot (← mkBinary p .eq x (.lit rt vd.discr)) (.construct ot 1 [.construct t i []]) r
    return some (withLets lets r)
  let some (v, vd) := d.variant? n | throwAt p (Diag.withHelp? s!"`enum {en}` has no variant `{n}`" (Diag.didYouMean? n (d.variants.map (·.name))))
  expectTy p exp t
  match args with
  | none =>
    unless vd.fields.isEmpty do
      throwAt p s!"variant `{en}.{n}` has fields: construct it with `{en}.{n}(..)`"
    pure (some (.construct t v []))
  | some as => pure (some (← elabVariantCons p t v vd as))

/-- `x.f` where `x : t` is a sum type: a field of the variant `x` is smart-cast to, or
`x.discriminant`. -/
partial def elabAdtField (p : Pos) (r : Syntax.Expr) (r' : Expr) (n : String) (exp : Option Ty)
    (asRecv : Bool := false) : ElabM Expr := do
  let t := r'.ty
  let d ← enumDefOf p t
  if n == "discriminant" && d.variants.all (·.fields.isEmpty) && !(t.option?.isSome || t.result?.isSome) then
    let rt := Ty.uint d.tagWidth
    expectTy p exp rt
    return .cases rt r' (d.variants.zipIdx.map fun (vd, i) => .mk [i] (.lit rt vd.discr)) none
  let narrow := (← get).f.narrow
  let nw ← match r with
    | .ident q nm => do pure ((← lookupLocalAt? q nm).bind fun l => narrow.lookup l.uname)
    | _ => pure none
  match nw with
  | some .unwrapped =>
    -- `x.$some`: the heap payload of `x` after `x != null` (`unwrapHeapRecv`)
    let some t := t.option? | throwAt p s!"cannot read field `{n}` of {t}"
    unless n == "$some" do
      throwAt p s!"cannot read field `{n}` of {t} without a smart cast: match it first (`when ({exprText r}) {"{"} is .. -> .. {"}"}` or `if ({exprText r} is ..)`)"
    expectTy p exp t
    if !asRecv && !(← get).peeking && (← heapTyE t) then
      throwAt p s!"cannot move the payload out of {exprText r} in place; use {exprText r} itself"
    pure (.variantField t r' 1 0)
  | some (.variant v) =>
    let vd := d.variants.getD v default
    let some (k, ft) := vd.field? n | throwAt p s!"`{d.name}.{vd.name}` has no field `{n}`"
    expectTy p exp ft
    -- a heap field is not moved out of its enum value (SPEC-v3 §2.3)
    if !asRecv && !(← get).peeking && (← heapTyE ft) then
      throwAt p s!"cannot move field {n} out of its enum value; borrow it (`&x.{n}`), share it (`x.{n}.share()`), or read through it (`x.{n}.len`)"
    pure (.variantField ft r' v k)
  | some .blocked =>
    throwAt p s!"smart cast impossible: {exprText r} is mutable; bind it with val first"
  | _ =>
    throwAt p s!"cannot read field `{n}` of {t} without a smart cast: match it first (`when ({exprText r}) {"{"} is .. -> .. {"}"}` or `if ({exprText r} is ..)`)"

/-- The prelude methods of `T?` and `Result<T, E>` (SPEC-v3 §1.2) on an elaborated receiver. -/
partial def elabAdtMethod? (p : Pos) (r' : Expr) (m : String) (args : List Syntax.Arg)
    (exp : Option Ty) : ElabM (Option Expr) := do
  let some (yes, t, payload) := (match r'.ty with
    | .adt "Option" [t] => some (1, t, t)
    | .adt "Result" [t, _] => some (0, t, t)
    | _ => none) | return none
  let isOpt := r'.ty.option?.isSome
  let no := 1 - yes
  let test (v : Nat) : ElabM Expr := do
    unless args.isEmpty do throwAt p s!"`{m}` takes no arguments"
    expectTy p exp .bool
    let (x, lets) ← bindTmp p r'
    pure (withLets lets (.cases .bool x [.mk [v] (.boolLit .bool true)] (some (.boolLit .bool false))))
  match m, isOpt with
  | "isSome", true | "isOk", false => some <$> test yes
  | "isNull", true | "isErr", false => some <$> test no
  | "ok", false =>
    unless args.isEmpty do throwAt p "`ok` takes no arguments"
    let ot := Ty.option t
    expectTy p exp ot
    let (x, lets) ← bindTmp p r'
    pure (some (withLets lets (.cases ot x
      [.mk [0] (.construct ot 1 [.variantField t x 0 0]), .mk [1] (.construct ot 0 [])] none)))
  | "unwrapOr", _ =>
    let [a] := args | throwAt p "`unwrapOr` takes one argument: the default value"
    expectTy p exp payload
    -- the receiver, then the argument (a method call evaluates its arguments), then the choice
    let (x, l1) ← bindTmp p r'
    let dv ← elabExpr a.value (some payload)
    let (x, l1) ← if l1.isEmpty then bindTmpBefore p x dv else pure (x, l1)
    let (dx, l2) ← bindTmp p dv
    pure (some (withLets (l1 ++ l2) (.cases payload x
      [.mk [yes] (.variantField payload x yes 0), .mk [no] dx] none)))
  | _, _ => pure none

-- ### Statements

partial def elabStmtList (ss : List Syntax.Stmt) (keepNarrow : Bool := false) :
    ElabM (List Stmt) := do
  let (out, errs) ← elabStmtListE ss keepNarrow
  unless errs.isEmpty do throw (Diag.join errs)
  pure out

/-- The names a statement binds in the rest of its block. -/
partial def stmtBinds : Syntax.Stmt → List String
  | .valDecl _ n .. | .varDecl _ n .. => [n]
  | .valTuple _ ps _ => ps.filterMap id
  | _ => []

/-- `elabStmtList`, recovering from an error in a statement (SPEC-v3 §7.10): the statement
is dropped, the names it binds are poisoned (`FState.poisoned`: a later statement using one
is dropped silently), and the rest is elaborated; the errors are returned. A statement whose
only error is a poisoned use adds none. -/
partial def elabStmtListE (ss : List Syntax.Stmt) (keepNarrow : Bool := false) :
    ElabM (List Stmt × List String) := do
  let saved := (← get).f.narrow
  let mut out : List Stmt := []
  let mut dead := false
  let mut errs : List String := []
  for s in ss do
    let cs ← try withPeekMemo (elabStmt s) catch e => do
      errs := errs ++ Diag.real e
      let bs := stmtBinds s
      unless bs.isEmpty do modifyF fun f => { f with poisoned := bs ++ f.poisoned }
      pure []
    -- a name bound again by a good statement is no longer poisoned
    if !cs.isEmpty then
      let bs := stmtBinds s
      unless bs.isEmpty do
        modifyF fun f => { f with poisoned := f.poisoned.filter (!bs.contains ·) }
    unless dead do
      out := out ++ cs
      if cs.any divS then dead := true
    -- after `if (x == null) <diverging>` / `if (x !is Q) <diverging>`, the rest of the block
    -- sees the smart cast (SPEC-v3 §1.2)
    if let .expr _ (.ifE _ c _ none) := s then
      if let [.expr _ (.ite _ _ t' _)] := cs then
        if divE t' then
          let (_, nE) ← condNarrow c
          modifyF fun f => { f with narrow := nE ++ f.narrow }
  unless keepNarrow do modifyF fun f => { f with narrow := saved }
  pure (out, errs)

partial def elabLet (p : Pos) (n : String) (tyE : Option Syntax.TypeExpr) (init : Syntax.Expr)
    (mutable : Bool) : ElabM (List Stmt) := do
  let use : TyUse := if mutable then .localVar else .localVal
  if (← get).f.inConstFun && (tyE.map mentionsSecret).getD false then
    throwAt p "a `const fun` cannot use `Secret` values"
  let tl? ← tyE.mapM (resolveTyAt use)
  let init' ← elabExpr init (tl?.map (·.1))
  checkTyUse p use init'.ty
  let l ← bindLocal p n init'.ty (if mutable then .var else .val)
  -- every annotated binding is recorded, a public one too: `val x: U8 = secret` is an error
  -- of the secrecy checker, which must tell it from an unannotated binding (§9.2)
  if let some (_, labels) := tl? then
    modifyF fun f => { f with bindLabels := f.bindLabels ++ [(l.uname, labels)] }
  if !mutable then setRangeOf l.uname init'
  pure [.let p l.uname init'.ty (mutable || l.kind == .var) init']

/-- An assignment target. Only `var` locals and `&mut` parameters (and their elements) are
assignable. -/
partial def elabLValue : Syntax.LValue → ElabM Place
  | .var p n => do
    match ← lookupLocalAt? p n with
    | some l =>
      let disp := displayName l.uname
      recordIx { pos := p, defPos := some l.pos, what := "local", name := disp, kind := l.kind.tag }
      if ((← get).f.roLocals.lookup l.uname).isSome then
        throwAt p s!"cannot assign to constant `{n}`"
      match l.kind with
      | .var | .param .refMut => pure (.var l.ty l.uname l.mode)
      | k => throwAt p s!"cannot assign to `{disp}`: it is {describeKind (some k)}"
    | none =>
      match ← findDecl? n with
      | some (.const _) => throwAt p s!"cannot assign to constant `{n}`"
      | some _ => throwAt p s!"cannot assign to `{n}`: it is not a variable"
      | none => unknownVar p n
  | .index p b i => do
    let b' ← elabLValue b
    match b'.ty with
    | .array et len =>
      let i' ← elabIndex i
      pure (.index et p b' i' (← needCheck i' len))
    | .slice et | .buf et =>
      let i' ← elabIndex i
      pure (.index et p b' i' true)
    | t => throwAt p s!"cannot index a value of type {t}"
  | .field p b f => do
    -- a field of a record in a `var`, a `&mut` parameter, or a record slice element
    let b' ← elabLValue b
    let dd? ← match b'.ty with
      | .record rn => some <$> getData p rn
      | t => pure (RecordEnv.genericRecord? (← get).datas t)
    let some dd := dd?
      | throwAt p s!"cannot assign to field `{f}` of a value of type {b'.ty}"
    if (← capModelOf? dd.name).isSome || dd.name.startsWith "Locked$" || dd.name.startsWith "Atomic$" then
      throwAt p s!"cannot assign to field `{f}` of capability `{dd.name}`"
    if let some (.data sd) ← findDecl? dd.name then
      if sd.isValue && !sd.requires.isEmpty then
        throwAt p s!"cannot assign to field `{f}` of value class `{dd.name}`: it has a `requires` invariant; construct a new `{dd.name}` or use `.copy({f} = ...)`"
    let some (idx, ft) := dd.field? f
      | throwAt p (Diag.withHelp? s!"record `{dd.name}` has no field `{f}`" (Diag.didYouMean? f (dd.fields.map (·.name))))
    checkPrivate p dd (some f)
    if (← capInTy? ft).isSome then
      throwAt p s!"cannot assign to capability field `{f}` of `{dd.name}`"
    pure (.field ft b' dd.name f idx)

/-- Bind index expressions with effects to temporaries (root first), for compound assignment. -/
partial def hoistPlace (pl : Place) : ElabM (List Stmt × Place) := do
  match pl with
  | .index t p b i c =>
    let (pre, b') ← hoistPlace b
    if isPure i then pure (pre, .index t p b' i c)
    else
      let n ← freshTemp
      setRangeOf n i
      pure (pre ++ [.let p n i.ty false i], .index t p b' (.var i.ty n .own) c)
  | .field t b r n k =>
    let (pre, b') ← hoistPlace b
    pure (pre, .field t b' r n k)
  | _ => pure ([], pl)

partial def elabCompound (p : Pos) (op : Syntax.BinOp) (cur : Expr) (v : Syntax.Expr) :
    ElabM Expr := do
  match op with
  | .shl | .shr =>
    unless cur.ty.isInt do throwAt p s!"`{op.toString}=` needs an integer, found {cur.ty}"
    let amt ← elabAmount v cur.ty
    mkBinary p (arithOp op) cur amt
  | .and | .or | .eq | .ne | .lt | .le | .gt | .ge =>
    throwAt p s!"`{op.toString}` cannot be used in a compound assignment"
  | _ =>
    let bitwise := op == .band || op == .bor || op == .bxor
    match cur.ty with
    | .uint _ | .sint _ => pure ()
    | .float w _ =>
      -- `x += y` on floats (SPEC-v3 §5.7): the float operator, rounded once
      let fw := Prim.wOf w
      let fp ← match op with
        | .add => pure (FloatPrim.add fw) | .sub => pure (.sub fw)
        | .mul => pure (.mul fw) | .div => pure (.div fw)
        | _ => throwAt p s!"`{op.toString}=` is not defined on {cur.ty} (floats have `+ - * /`)"
      let v' ← elabExpr v (some cur.ty)
      return .prim cur.ty (.float (fprimOf cur.ty fp)) [cur, v']
    | .bool => if !bitwise then throwAt p s!"`{op.toString}=` needs integers, found Bool"
    | t => throwAt p s!"`{op.toString}=` needs integers, found {t}"
    let v' ← elabExpr v (some cur.ty)
    mkBinary p (arithOp op) cur v'

partial def elabValTuple (p : Pos) (pats : List (Option String)) (init : Syntax.Expr) :
    ElabM (List Stmt) := do
    let init' ← withTupleOk true (elabExpr init none)
    -- a record (SPEC-v3 §2.3): destructuring consumes it; each name is bound to a field, by
    -- position, a heap field to a second reference (the record itself is dropped with the
    -- scope, so every reference is dropped exactly once)
    let recDef? : Option (String × DataDef) ← match init'.ty with
      | .record rn => do
        match ← findDecl? rn with
        | some (.data _) => pure (some (rn, ← getData p rn))
        | _ => pure none
      | t => pure ((RecordEnv.genericRecord? (← get).datas t).map fun dd => (dd.name, dd))
    if let some (rn, dd) := recDef? then
      if (← capModelOf? rn).isSome then
        throwAt p s!"cannot destructure capability `{rn}`"
      checkPrivate p dd none
      if dd.fields.length != pats.length then
        throwAt p s!"the pattern has {pats.length} names but `{rn}` has {dd.fields.length} fields"
      let tmp ← freshTemp
      let tmpE := Expr.var init'.ty tmp .own
      let mut out : List Stmt := [.let p tmp init'.ty false init']
      for ((n?, f), k) in (pats.zip dd.fields).zipIdx do
        let some n := n? | continue
        let e ← shareOwned p (.field f.ty (.var init'.ty tmp .own) rn f.name k)
        let l ← bindLocal p n f.ty .val
        out := out ++ [.let p l.uname f.ty (l.kind == .var) e]
      return out
    let .tuple ts := init'.ty
      | throwAt p s!"`val (..) = e` needs a tuple-valued expression or a record, found {init'.ty}"
    if ts.length != pats.length then
      throwAt p s!"the pattern has {pats.length} names but the value has {ts.length} components"
    let mut names : List (Option String × Ty) := []
    for (n?, t) in pats.zip ts do
      match n? with
      | some n =>
        let l ← bindLocal p n t .val
        names := names ++ [(some l.uname, t)]
      | none => names := names ++ [(none, t)]
    pure [.letTuple p names init']

/-- The `invariant` clause of the loop at `p`, if it has one (SPEC-v3 §9.7): a `Bool` over the
locals in scope here (the loop variable bound), recorded for `Func.loopInvs`. -/
partial def elabLoopInv (p : Pos) : ElabM Unit := do
  let some (_, li) := (← get).f.invsAst.find? (·.1 == p) | return
  let savedCtx := (← get).f.ctx
  modifyF fun f => { f with ctx := .contract }
  let ce ← tryCatch (elabExpr li.claim (some .bool)) fun e => do
    modifyF fun f => { f with ctx := savedCtx }
    throw e
  modifyF fun f => { f with ctx := savedCtx }
  if writesAnyE ce then throwAt li.claim.pos "a loop invariant cannot assign or pass `&mut` arguments"
  let inv : LoopInv := { pos := p, claim := ce, text := exprText li.claim, start := li.start,
                         step := li.step, proofPos := li.proofPos }
  modifyF fun f => { f with invsOut := f.invsOut.filter (·.pos != p) ++ [inv] }

partial def elabStmt (s : Syntax.Stmt) : ElabM (List Stmt) := withTupleOk false do
  match s with
  | .valTuple p pats (.call cp "par" args) => do
    if (← findDecl? "par").isSome then
      return ← elabValTuple p pats (.call cp "par" args)
    -- `val (a, b) = par(e1, e2)` (SPEC-v3 §10.4): the names are the result variables, so
    -- the components may be aggregates
    if pats.length != args.length then
      throwAt p s!"the pattern has {pats.length} names but `par(..)` has {args.length} components"
    let es ← elabParComponents cp args (args.map fun _ => none)
    let (ss, reads) ← parLetLoop cp es
    let mut binds : List Stmt := []
    for (n?, r) in pats.zip reads do
      if let some n := n? then
        let l ← bindLocal p n r.ty .val
        binds := binds ++ [.let p l.uname r.ty false r]
    pure (ss ++ binds)
  | .valTuple p pats init => elabValTuple p pats init
  | .forChunks p par idx srcs body =>
    if par.isPar && (← get).f.inConstFun then throwAt p "a `const fun` cannot contain `par for`"
    if srcs.isEmpty || srcs.length > 3 then
      throwAt p s!"a chunk loop takes one to three sources, found {srcs.length}"
    -- `par for (i, c in X.chunks(n))` (v1 §10.1): a run-time chunk size; `c` is a
    -- `&mut Slice<T>`. Core has no node of its own for it: a `ChunkBind` with `n = 0` whose
    -- source is the place `X.sub(0, n)` carries `X` and `n` to `ParOutline`, which turns the
    -- loop into plain Core.
    -- Several `chunks(n)` sources (SPEC-v3 §10.4) zip their chunks; their counts must agree.
    if par == .cpu && !srcs.isEmpty && srcs.all (!·.exact) then
      let mut els : List (Syntax.ChunkSrc × Place × Ty × BorrowMode × Expr) := []
      for s in srcs do
        unless ← isPlaceSyntax s.src do
          throwAt s.src.pos "a chunk loop source must be a slice or array place"
        let (pl, k) ← elabPlaceExpr s.src
        let some et := pl.elemTy?
          | throwAt s.src.pos s!"`chunks` needs a slice or an array, found {pl.ty}"
        unless sliceElem et do
          throwAt s.src.pos s!"`chunks` needs elements of type U8, U16, U32 or U64, found {et}"
        let mode : BorrowMode := match k with
          | some .var | some (.param .refMut) => .refMut
          | _ => .ref
        if els.isEmpty && mode != .refMut then
          throwAt s.src.pos "the source of a `par for` must be writable (a `var` or a `&mut` parameter)"
        let ne ← elabExpr s.size (some .u64)
        els := els ++ [(s, pl, et, mode, ne)]
      pushScope
      let il ← bindLocal p idx .u64 .forVar
      let mut cbs : List ChunkBind := []
      for (s, pl, et, mode, ne) in els do
        let l ← bindLocal s.pos s.name (.slice et) (.param mode)
        cbs := cbs ++ [.mk l.uname (.sub (.slice et) s.pos pl (.lit .u64 0) ne false) et 0 mode]
      pushScope
      let body' ← inLoop .par (elabStmtList body)
      popScope
      popScope
      return [.forChunks p .cpu il.uname cbs body']
    let mut binds : List (Pos × String × Place × Ty × Nat × BorrowMode) := []
    for s in srcs do
      unless s.exact do
        throwAt s.pos (if par == .cpu then "`chunks(n)` takes the only source of a `par for`; with several sources use `chunksExact(N)`"
          else if par == .gpu then "a `par(gpu) for` takes `chunksExact(N)` sources only"
          else "`chunks(n)` is only available after `par for`; a sequential chunk loop uses `chunksExact(N)`")
      unless ← isPlaceSyntax s.src do
        throwAt s.src.pos "a chunk loop source must be a slice or array place"
      let (pl, k) ← elabPlaceExpr s.src
      let some et := pl.elemTy?
        | throwAt s.src.pos s!"`chunksExact` needs a slice or an array, found {pl.ty}"
      unless sliceElem et do
        throwAt s.src.pos s!"`chunksExact` needs elements of type U8, U16, U32 or U64, found {et}"
      let ne ← elabExpr s.size (some .u64)
      let some n ← constNat? ne
        | throwAt s.size.pos "the chunk size must be a literal or an integer `const`"
      if n == 0 then throwAt s.size.pos "the chunk size must be at least 1"
      let mode : BorrowMode := match k with
        | some .var | some (.param .refMut) => .refMut
        | _ => .ref
      binds := binds ++ [(s.pos, s.name, pl, et, n, mode)]
    -- §10.1: the first source of a parallel loop has a writable root
    if par == .gpu then
      if let some (sp, _, _, _, _, mode) := binds.head? then
        unless mode == .refMut do
          throwAt sp "the first source of a `par(gpu) for` must be writable (a `var` or a `&mut` parameter)"
    -- `c in X.elements()` (SPEC-v3 §5.3) is `c$e in X.chunksExact(1)` with `c` the
    -- element: `var c = c$e[0]` (`val` for a read-only source) before the body and
    -- `c$e[0] = c` after it. A parallel body has no `break` or `return`, so the copy back
    -- always runs and the element behaves as a `&mut T` / `&T` borrow of `X[i]`.
    let elemSrcs := srcs.filter (·.elems)
    if let some s := elemSrcs.head? then
      unless par.isPar do
        throwAt s.src.pos "`elements()` is a source of a `par for` or `par(gpu) for`; a sequential loop uses `chunksExact(1)` or indexes"
    let hidden (n : String) : String := n ++ "$e"
    let mut pre : List Syntax.Stmt := []
    let mut post : List Syntax.Stmt := []
    for (s, (_, _, _, _, _, mode)) in srcs.zip binds do
      if s.elems then
        let q := s.pos
        let at0 : Syntax.Expr := .index q (.ident q (hidden s.name)) (.intLit q 0 none)
        if mode == .refMut then
          pre := pre ++ [.varDecl q s.name none at0]
          post := post ++ [.assign q (.index q (.var q (hidden s.name)) (.intLit q 0 none)) none (.ident q s.name)]
        else
          pre := pre ++ [.valDecl q s.name none at0]
    let body := if elemSrcs.isEmpty then body else pre ++ body ++ post
    pushScope
    let il ← bindLocal p idx .u64 .forVar
    let mut cbs : List ChunkBind := []
    for (s, (cp, name, pl, et, n, mode)) in srcs.zip binds do
      let l ← bindLocal cp (if s.elems then hidden name else name) (.array et n) (.param mode)
      cbs := cbs ++ [.mk l.uname pl et n mode]
    pushScope
    let body' ← inLoop (if par.isPar then .par else .seq) (elabStmtList body)
    popScope
    popScope
    pure [.forChunks p par il.uname cbs body']
  | .valDecl p n ty init => elabLet p n ty init false
  | .varDecl p n ty init => elabLet p n ty init true
  | .assign p lv none v =>
    -- `a[i] = v` with an `operator fun H.set` for the type of `a` (SPEC-v3 §3.4)
    if let some e ← elabSetOperator? p lv v then return [.expr p e]
    let pl ← elabLValue lv
    let v' ← elabExpr v (some pl.ty)
    pure [.assign p pl v']
  | .assign p lv (some op) v =>
    -- `a[i] op= v` through `get` and `set` (each index expression evaluated twice is not
    -- allowed: it must be a variable or a literal)
    if let .index _ base idx := lv then
      if let some e ← elabSetOperator? p lv (.binary p op (.index p (lvalueExpr base) idx) v) then
        unless idx matches .ident .. || idx matches .intLit .. do
          throwAt p "with an `operator fun ..set`, the index of a compound assignment must be a variable or a literal"
        return [.expr p e]
    -- `a op= b` with an `operator fun H.plus` (`minus`, `times`, `div`, `rem`) for the type
    -- of `a` is `a = a op b` (SPEC-v3 §3.4); the place is read twice, so its indices must be
    -- variables or literals
    let opName? : Option String := match op with
      | .add => some "plus" | .sub => some "minus" | .mul => some "times" | .div => some "div"
      | .rem => some "rem" | _ => none
    if let some on := opName? then
      if let some e ← elabOperator? p on [lvalueExpr lv, v] none then
        unless simpleLValue lv do
          throwAt p s!"with an `operator fun ..{on}`, the indices of a compound assignment must be variables or literals"
        let pl ← elabLValue lv
        unless e.ty == pl.ty do
          throwAt p s!"`{op.toString}=` assigns the result of `operator fun {on}` ({e.ty}) to a place of type {pl.ty}"
        return [.assign p pl e]
    let pl ← elabLValue lv
    let (pre, pl) ← hoistPlace pl
    let rhs ← elabCompound p op (placeExpr pl) v
    pure (pre ++ [.assign p pl rhs])
  | .lanesFor p fp n ty lo hi body =>
    -- SPEC-v2 §6.3: exactly the sequential loop, written as `b - a` consecutive copies of
    -- the body, each with `l` bound to its constant, so that Lower sees straight-line code
    if let some (q, what) := lanesForbidden false body then
      throwAt q s!"{what} is not allowed inside `lanes for`"
    let t? ← ty.mapM resolveTy
    let (lo', hi') ← match t? with
      | some t => pure (← elabExpr lo (some t), ← elabExpr hi (some t))
      | none => elabPair lo hi none
    match lo'.ty with
    | .uint .w32 | .uint .w64 => pure ()
    | t => throwAt fp s!"`lanes for` bounds must be U32 or U64, found {t}"
    let isConst : Expr → Bool
      | .lit .. | .const .. => true
      | _ => false
    unless isConst lo' && isConst hi' do
      throwAt fp "`lanes for` bounds must be integer literals or `const`s"
    let rl ← rangeE lo'
    let rh ← rangeE hi'
    unless rl.lo == rl.hi && rh.lo == rh.hi do
      throwAt fp "`lanes for` bounds must be integer literals or `const`s"
    let a := rl.lo
    let b := rh.lo
    unless a < b && b - a ≤ 16 do
      throwAt p s!"`lanes for` needs between 1 and 16 lanes, found {b - a} ({a} until {b})"
    let mut out : List Stmt := []
    for k in [a:b] do
      pushScope
      let l ← bindLocal fp n lo'.ty .forVar
      setRange l.uname ⟨k, k⟩
      pushScope
      let body' ← elabStmtList body
      popScope
      popScope
      out := out ++ [.let fp l.uname lo'.ty false (.lit lo'.ty k)] ++ body'
    pure out
  | .forIn p [x] src body =>
    -- `for (x in b)` (SPEC-v3 §2.1, §2.3): `x` borrows each element of the Buf, Bytes or
    -- slice `b` in order; it is `for (i in 0u64 until b.len) { val x = b[i]; body }`, and
    -- the body may not write `b`
    let .ident sp n := src
      | if let .methodCall .. := src then return ← elabMapFor p [x] src body
        else if let .call _ "codepoints" [] := src then return ← elabMapFor p [x] src body
        else if let .call _ "range" [_, _] := src then return ← elabMapFor p [x] src body
        else throwAt src.pos "`for (x in e)` iterates a Buf, Bytes or slice held in a variable or parameter; bind the value to a name first"
    let some l ← lookupLocalAt? sp n
      | unknownVar sp n
    if (MapGen.info? l.ty).isSome then return ← elabMapFor p [x] src body
    unless l.ty.isBuf || l.ty.isSlice do
      throwAt sp s!"`for (x in {n})` iterates a Buf, Bytes, slice, Map or Set, found {l.ty}; write `for (i in lo until hi)` for a range"
    let idx := s!"for${x}"
    let u64 : Syntax.TypeExpr := .named p "U64"
    -- a heap element is bound to a second reference, dropped after each iteration
    -- (SPEC-v3 §2.13; the loop cannot change `b`, so it reads the element in place)
    let elt ← elemReadSyntax sp ((tyElem? l.ty).getD .unit) (.index sp src (.ident p idx))
    let desugared : Syntax.Stmt := .forRange p idx (some u64) (.intLit p 0 (some .u64))
      (.field sp src "len") (.valDecl p x none elt :: body)
    let ss ← elabStmt desugared
    if ss.any (writesRootS l.uname) then
      throwAt sp s!"`{n}` cannot be changed inside `for (.. in {n})`: the loop variable borrows its elements; collect the changes and apply them after the loop"
    pure ss
  | .forIn p vs src body => elabMapFor p vs src body
  | .forRange p n ty lo hi body =>
    let t? ← ty.mapM resolveTy
    let (lo', hi') ← match t? with
      | some t =>
        let lo' ← elabExpr lo (some t)
        let hi' ← elabExpr hi (some t)
        pure (lo', hi')
      | none =>
        if needsContext lo && needsContext hi then
          let lo' ← elabExpr lo (some .u64)
          let hi' ← elabExpr hi (some .u64)
          pure (lo', hi')
        else do
          let (lo', hi') ← elabPair lo hi none
          -- both bounds diverge untyped: the loop is never reached; any width will do
          if untypedDiv lo' && untypedDiv hi' then pure (retype lo' .u64, retype hi' .u64)
          else pure (lo', hi')
    let w ← match lo'.ty with
      | .uint .w32 => pure Width.w32
      | .uint .w64 => pure Width.w64
      | t => throwAt p s!"`for` range bounds must be U32 or U64, found {t}"
    let rl ← rangeE lo'
    let rh ← rangeE hi'
    pushScope
    let l ← bindLocal p n lo'.ty .forVar
    setRange l.uname ⟨min rl.lo (rh.hi - 1), rh.hi - 1⟩
    elabLoopInv p
    pushScope
    let body' ← inLoop .seq (elabStmtList body)
    popScope
    popScope
    pure [.forRange p l.uname w lo' hi' body']
  | .whileLoop p c none body =>
    -- an unmeasured loop: only in the program fragment (SPEC-v3 §4.2)
    unless (← get).f.inPartial || (← get).f.inSuspend do
      throwAt p "a `while` loop needs a termination measure: `while (c) decreases (m) { ... }`, where `m` is an unsigned integer that every iteration makes smaller (or declare the function `partial fun`, which may diverge)"
    let c' ← elabExpr c (some .bool)
    if (← get).f.invsAst.any (·.1 == p) then
      throwAt p "an `invariant` needs a loop that ends: `while (c) invariant (e) decreases (m) { .. }`"
    pushScope
    let body' ← inLoop .seq (elabStmtList body)
    popScope
    pure [.while p c' none body']
  | .whileLoop p c (some m) body =>
    let c' ← elabExpr c (some .bool)
    let m' ← elabExpr m (if needsContext m then some .u64 else none)
    -- a measure that diverges untyped is never evaluated; any width will do
    let m' := if untypedDiv m' then retype m' .u64 else m'
    match m'.ty with
    | .uint .w128 =>
      throwAt m.pos "the `decreases` measure must be U8, U16, U32 or U64, found U128 (the Lean model bounds a loop by 2^w + 1 iterations)"
    | .uint _ => pure ()
    | t => throwAt m.pos s!"the `decreases` measure must be an unsigned integer (U8, U16, U32 or U64), found {t}"
    elabLoopInv p
    pushScope
    let body' ← inLoop .seq (elabStmtList body)
    popScope
    pure [.while p c' (some m') body']
  | .brk p =>
    match (← get).f.loops with
    | [] =>
      if (← get).f.inLambda then throwAt p "non-local exit from a lambda: `break` cannot leave a lambda's body (SPEC-v3 §3.5)"
      throwAt p "`break` outside a loop"
    | .par :: _ =>
      throwAt p "`break` cannot leave a `par for` body (its iterations may run in any order); put the loop that should stop inside the body, or use a sequential `for`"
    | .lanes :: _ => throwAt p "`break` cannot leave a `lanes for` body (all lanes run every iteration)"
    | .seq :: _ => pure [.brk p]
  | .ret p v =>
    let f := (← get).f
    if f.inLambda then
      throwAt p "non-local exit from a lambda: `return` cannot leave a lambda's body; its value is its last expression (SPEC-v3 §3.5)"
    if f.ctx != .func then throwAt p "`return` is only allowed inside a function body"
    let some rt := f.ret
      | throwAt p "`return` needs a declared return type; annotate the function: `fun f(...): T = ...`"
    let v' ← match v with
      | some e => withTupleOk true (elabExpr e (some rt))
      | none =>
        if rt == .unit then pure (.unit .unit)
        else throwAt p s!"`return` without a value in a function returning {rt}"
    pure [.ret p v']
  | .expr p e => pure [.expr p (← elabStmtExpr e)]

end

/-! ## Whole-program checks -/

/-- The value classes of the program with a `requires` invariant (SPEC-v3 §1.2). Lower assumes
the invariant of every value of such a class, so nothing may make a value without its checked
constructor. -/
def valueReqClasses (decls : List Syntax.Decl) : Std.HashSet String :=
  decls.foldl (fun h d => match d with
    | .data dd => if dd.isValue && !dd.requires.isEmpty then h.insert dd.name else h
    | _ => h) {}

/-- The field of a class of `cls` that the place `pl` is or is inside of: `(class, field)`. -/
partial def valueReqField? (cls : Std.HashSet String) : Place → Option (String × String)
  | .field _ b rn f _ => if cls.contains rn then some (rn, f) else valueReqField? cls b
  | .index _ _ b _ _ | .sub _ _ b _ _ _ | .records _ _ b _ _ _ | .variantField _ b _ _ =>
    valueReqField? cls b
  | .var .. | .const .. => none

/-- The first place in `e` that changes part of a value of a class of `cls` where it is: a `&mut`
argument, the destination of a writing operation (`push`, `fill`, `copyFrom`, a store, ..), a
writable source of a chunk loop. Every such write is one of these nodes of Core, whatever syntax
made it (assignments are refused by `elabLValue`). -/
def valueReqWrite? (cls : Std.HashSet String) (pos : Pos) (e : Expr) : Option String :=
  let msg (p : Pos) (pls : List Place) : Option String :=
    (pls.findSome? (valueReqField? cls)).map fun (c, f) =>
      (if p.isNone then pos else p).errorAt s!"cannot change field `{f}` of value class `{c}` in place: it has a `requires` invariant, which only its constructor checks; construct a new `{c}` or use `.copy({f} = ...)`"
  foldExpr (fun acc x => acc <|> match x with
    | .call _ p _ args => msg p (args.filterMap fun | .refMut pl => some pl | _ => none)
    | .sliceOp _ p op ps _ _ => msg p (if op.isAtomic then ps else op.written ps)
    | .block _ ss _ => ss.findSome? fun
      | .forChunks p _ _ srcs _ => msg p ((srcs.filter (·.mode == .refMut)).map (·.src))
      | _ => none
    | _ => none) none e

/-- Does `t` hold a value of a class of `cls` (a monomorphic type)? -/
partial def tyHasClass (cls : Std.HashSet String) (env : RecordEnv) (t : Ty) : Bool := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut work := [t]
  while let x :: xs := work do
    work := xs
    let (n?, as) : Option String × List Ty := match x with
      | .record n => (some n, [])
      | .adt n as => (some n, as)
      | .array e _ | .slice e | .buf e => (none, [e])
      | .tuple ts => (none, ts)
      | _ => (none, [])
    work := as ++ work
    if let some n := n? then
      if cls.contains n then return true
      unless seen.contains n do
        seen := seen.insert n
        if let some d := env.find? n then
          work := d.fields.map (·.ty) ++ d.variants.flatMap (·.fields.map (·.ty)) ++ work
  return false

partial def tyRecords : Ty → List String
  | .record n => [n]
  | .array e _ => tyRecords e
  | .adt n as =>
    (if n == "Option" || n == "Result" then [] else [n]) ++ as.flatMap tyRecords
  | _ => []

/-- Reject records that contain themselves (directly or through other records / arrays). -/
partial def visitRecord (datas : List DataDef) (posOf : String → Pos) (path : List String)
    (n : String) : ElabM Unit := do
  if path.contains n then
    let cyc := (path.reverse.dropWhile (· != n)) ++ [n]
    throwAt (posOf n) s!"record `{n}` contains itself ({" → ".intercalate cyc}); records must have finite size"
  let some d := RecordEnv.find? datas n | pure ()
  -- a boxed field (SPEC-v3 §1.7 D4) is a pointer to a cell: it does not hold its type inline
  for f in d.fields ++ d.variants.flatMap (·.fields.filter (!·.boxed)) do
    for r in tyRecords f.ty do visitRecord datas posOf (n :: path) r

def checkRecordCycles (datas : List DataDef) (posOf : String → Pos) : ElabM Unit := do
  for d in datas do visitRecord datas posOf [] d.name

def reservedNames : List String :=
  ["Bool", "U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128", "Unit", "Array",
   "Slice", "Bytes", "Vec", "Secret", "Option", "Result"]

/-- The checked constructor `C$new(v: T): C` of every value class with `requires`
(SPEC-v3 §1.2): its `requires` are the class's, its body builds the record. Every way a `C`
is built in the program (`C(e)`, `copy`) calls it. Also `C$$ok(v: T): Bool`, the conjunction
of the clauses, which checks a `C` received from the host. -/
def valueNews (prog : Syntax.Program) : Syntax.Program :=
  { prog with decls := prog.decls.flatMap fun d => match d with
    | .data dd =>
      if dd.isValue && !dd.requires.isEmpty then
        let f := dd.fields.headD default
        let p := dd.pos
        let conj := (dd.requires.map (·.2)).foldl (init := none) fun acc c => match acc with
          | none => some c
          | some a => some (Syntax.Expr.binary p .and a c)
        [d, .func { pos := p, name := dd.name ++ "$new", ret := some (.named p dd.name),
                    params := [{ pos := f.pos, name := f.name, ty := f.ty }],
                    requires := dd.requires,
                    body := .expr (.call p dd.name [.mk p none (.ident p f.name)]) },
            -- `C$$ok(v)`: the invariant as a value, checked on values from the host. Two `$`:
            -- `C$ok` is a method `ok` of `C`
            .func { pos := p, name := dd.name ++ "$$ok", ret := some (.named p "Bool"),
                    params := [{ pos := f.pos, name := f.name, ty := f.ty }],
                    body := .expr (conj.getD (.boolLit p true)) }]
      else [d]
    | d => [d] }

/-- Extension and member functions (SPEC-v3 §1.2): `fun H.m(this, ..)` may not take the
name of a built-in method of `H` (it would never be called). -/
def checkExtension (f : Syntax.FunDecl) : ElabM Unit := do
  if f.capOf.isSome || f.isOperator then return
  let some q := f.params.head? | return
  unless q.name == "this" do return
  match f.name.splitOn "$" with
  | [h, m] =>
    -- `copy` is a built-in of records, value classes and enum variants, `discriminant` of enums
    let ofDecl ← match ← findDecl? h with
      | some (.data _) => pure (m == "copy")
      | some (.enum _) => pure (m == "copy" || m == "discriminant")
      | _ => pure false
    if builtinMethod h m || ofDecl then
      throwAt f.pos s!"extension `{h}.{m}` would hide the built-in method `{m}` of {h}; choose another name"
  | _ => pure ()

/-! ## Elaborating again after an edit

Elaborating a function changes the state the next one starts from: it may make instances,
lambdas, tuple records. Nearly every function of a large program makes none of that: it adds
its own `Func` and call-graph entry, and fills caches that are functions of the declarations
(`sigs`, `tyMemo`, `capMemo`, `roNames`). Such a function (`Snapshot.apart`) can be edited
without any other elaborating differently: when the declarations are those of a `Snapshot`
except for the bodies of functions that are apart, its state is the state after all bodies
once those are elaborated again in it. Anything else, and any error, takes the whole
elaboration. -/

/-- The elaboration state after every function body, and what it was made from. -/
structure Snapshot where
  /-- The declarations elaborated, after every desugaring. -/
  decls : List Syntax.Decl
  /-- The `trait` and `impl` declarations before `Traits.desugar`, and what `Pkg.Resolve`
  said beside the declarations: the elaborator's other inputs. -/
  rest : List Syntax.Decl × List (Pos × String × String) × List (Pos × String × String)
  platform : Platform
  /-- The state, without what `initSt` and the caller set (`Snapshot.strip`). -/
  st : St
  /-- The functions whose bodies no other declaration's elaboration reads or follows from. -/
  apart : Std.HashSet String
  deriving Inhabited

private def Snapshot.strip (st : St) : St :=
  { st with decls := [], declIx := {}, extSfx := {}, opSfx := {}, hiddenErrs := {},
            aliasSrc := {}, traits := [], impls := [] }

/-- Is `a` what `b` was before elaborating one function, apart from what that function adds of
its own and the caches? (By identity: `false` says nothing.) -/
private def onlyOwn (a b : St) : Bool :=
  samePtr a.fieldRecv b.fieldRecv && samePtr a.consensus b.consensus &&
  samePtr a.peeking b.peeking && samePtr a.consts b.consts && samePtr a.constIx b.constIx &&
  samePtr a.cvals b.cvals && samePtr a.constBusy b.constBusy && samePtr a.datas b.datas &&
  samePtr a.dataBusy b.dataBusy && samePtr a.funBusy b.funBusy && samePtr a.ctFuncs b.ctFuncs &&
  samePtr a.ctStack b.ctStack && samePtr a.tvars b.tvars && samePtr a.instances b.instances &&
  samePtr a.tbounds b.tbounds && samePtr a.reduces b.reduces && samePtr a.taskNext b.taskNext &&
  samePtr a.spawnTbl b.spawnTbl && samePtr a.taskTys b.taskTys &&
  samePtr a.actorRefs b.actorRefs && samePtr a.chanTys b.chanTys && samePtr a.tsubst b.tsubst &&
  samePtr a.tplMemo b.tplMemo && samePtr a.genFuncs b.genFuncs &&
  samePtr a.arrayImpls b.arrayImpls && samePtr a.tplNext b.tplNext &&
  samePtr a.tplCtx b.tplCtx && samePtr a.tplBusy b.tplBusy && samePtr a.warnings b.warnings &&
  samePtr a.fnTypes b.fnTypes && samePtr a.fnArms b.fnArms &&
  samePtr a.extraLoopHints b.extraLoopHints

/-- Elaborate `f`; does `f` stand apart? Its body is read by no other elaboration (it is not a
template, generic, `const`, `comptime` or macro, and its result type is written or not
inferred from it), and elaborating it added itself and nothing else. -/
private def elabApart (f : Syntax.FunDecl) : ElabM Bool := do
  let a ← get
  elabFunc f
  let b ← get
  return f.tparams.isEmpty && f.bounds.isEmpty && !f.isConst && !f.isComptime && !f.isMacro &&
    !f.isExtern && f.native.isNone && f.hw.isNone && !isTemplate f &&
    (f.ret.isSome || !(f.body matches .expr _)) && onlyOwn a b &&
    b.funcs.size == a.funcs.size + 1 && (b.funcs.back?.map (·.name)) == some f.name

/-- The functions of `decls` to elaborate again in `snap.st`: `none` where `decls` differs
from the snapshot's in more than the bodies of functions that stand apart. -/
private def Snapshot.changed? (snap : Snapshot) (decls : List Syntax.Decl)
    (rest : List Syntax.Decl × List (Pos × String × String) × List (Pos × String × String))
    (platform : Platform) : Option (List Syntax.FunDecl) :=
  if platform != snap.platform || rest != snap.rest then none else
  let rec go : List Syntax.Decl → List Syntax.Decl → List Syntax.FunDecl →
      Option (List Syntax.FunDecl)
    | [], [], out => some out.reverse
    | a :: as, b :: bs, out =>
      if a == b then go as bs out else
      match a, b with
      | .func f, .func g =>
        if snap.apart.contains f.name && { f with body := g.body } == g &&
            !(snap.st.ctFuncs.any (·.1 == f.name)) then go as bs (f :: out)
        else none
      | _, _ => none
    | _, _, _ => none
  go decls snap.decls []

/-- Elaborate `f`, which stands apart, again in the state that holds its old self, in the old
one's places. Fails where the new one does not stand apart. -/
private def elabAgain (f : Syntax.FunDecl) : ElabM Unit := do
  let old ← get
  let some k := old.funcs.findIdx? (·.name == f.name) | throw "stale"
  unless (old.callGraph.filter (·.1 == f.name)).length == 1 do throw "stale"
  set { old with funcs := old.funcs.eraseIdx! k, funcNames := old.funcNames.erase f.name,
                 callGraph := old.callGraph.filter (·.1 != f.name) }
  unless (← elabApart f) do throw "stale"
  let new ← get
  let some g := new.funcs.back? | throw "stale"
  let some entry := new.callGraph.find? (·.1 == f.name) | throw "stale"
  unless new.callGraph.length == old.callGraph.length do throw "stale"
  set { new with funcs := new.funcs.pop.insertIdx! k g,
                 callGraph := old.callGraph.map (fun (e : String × List (String × Pos)) =>
                   if e.1 == f.name then entry else e) }

/-- `elabProgramWith`, starting from `snap` where it serves (`Snapshot`), and the snapshot to
keep: `none` where `snap` served and is near enough to keep using. `keep`: make one. -/
def elabProgramFrom (prog : Syntax.Program) (index : Bool)
    (script : Option Script.Info := none) (platform : Platform := Platform.host)
    (snap : Option Snapshot := none) (keep : Bool := false) :
    Except String (Program × Array Index.Entry × Option Snapshot) := do
  let (hiddenErrList, aliasList) := (prog.hiddenErrs, prog.aliasSrc)
  let hiddenErrs : Std.HashMap (Pos × String) String :=
    prog.hiddenErrs.foldl (fun m (p, k, msg) => m.insert (p, k) msg) {}
  let aliasSrc : Std.HashMap (Pos × String) String :=
    prog.aliasSrc.foldl (fun m (p, k, src) => m.insert (p, k) src) {}
  let prog ← Instantiate.run prog
  let prog ← Caps.desugar prog
  let prog ← Actors.desugar prog
  -- derived impls (SPEC-v3 §3.6), then traits and impls become functions (§3.4)
  let prog ← Derive.run prog
  let rest := (prog.decls.filter (fun d => d matches .trait _ | .impl _), hiddenErrList, aliasList)
  let (prog, traitInfos, implInfos) ← Traits.desugar prog
  let prog := valueNews prog
  let act (again : Option (List Syntax.FunDecl)) : ElabM (Program × Option Snapshot) := do
    let mut errs : List String := []
    let mut kept : Option Snapshot := none
    if let some fs := again then
      for f in fs do elabAgain f
      -- (a snapshot this far from the source is made anew)
      if keep && fs.length > 16 then
        let apart := (snap.map (·.apart)).getD {}
        kept := some { decls := prog.decls, rest, platform, st := Snapshot.strip (← get), apart }
    else
      -- `@consensus` (SPEC-v3 §5.7)
      if prog.decls.any (· matches .consensus _) then
        modify fun s => { s with consensus := true }
      -- SPEC-v3 §7.10: an error in one declaration does not stop the others; all the errors
      -- of the declarations are reported together, before the whole-program steps below
      -- the first position of each name (a map: `lookup` of a list extended at the end)
      let mut seen : Std.HashMap String Pos := {}
      for d in prog.decls do
        try
          -- `@consensus` may be stated twice: in the source and by `--consensus` or the
          -- manifest's `[build] consensus` (`Pkg.markConsensus`); it is a flag, not a name.
          -- Every file of a build has its own `@unroll` / `@rolled` hints
          if let some q := seen.get? d.name then
            if d matches .consensus _ | .loopHints _ then continue
            if d.name.contains '$' then
              throwAt d.pos s!"duplicate extension function `{displayFn d.name}` (first declared at {q})"
            throwAt d.pos s!"duplicate declaration `{d.name}` (first declared at {q})"
          if let .func f := d then checkExtension f
          if reservedNames.contains d.name then
            throwAt d.pos s!"`{d.name}` is a built-in type name and cannot be redeclared"
          if (Intrinsic.ofName? d.name).isSome || Prim.names.contains d.name then
            throwAt d.pos s!"`{d.name}` is a built-in intrinsic and cannot be redeclared"
          if d.name == "copy" || (convTarget? d.name).isSome then
            throwAt d.pos s!"`{d.name}` is a built-in method name and cannot be redeclared"
        catch e => errs := errs ++ Diag.real e
        unless seen.contains d.name do seen := seen.insert d.name d.pos
      for d in prog.decls do
        try
          if let .data dd := d then let _ ← getData dd.pos dd.name
          if let .enum ed := d then let _ ← getEnum ed.pos ed.name
        catch e => errs := errs ++ Diag.real e
      let posTable := seen
      if errs.isEmpty then
        checkRecordCycles (← get).datas fun n => (posTable.get? n).getD {}
      for d in prog.decls do
        if let .const c := d then
          try let _ ← getConst c.pos c.name
          catch e => errs := errs ++ Diag.real e
      let mut apart : Std.HashSet String := {}
      for d in prog.decls do
        if let .func f := d then
          if keep then
            try
              if ← elabApart f then apart := apart.insert f.name
            catch e => errs := errs ++ Diag.real e
          else
            try elabFunc f
            catch e => errs := errs ++ Diag.real e
      if keep && errs.isEmpty then
        kept := some { decls := prog.decls, rest, platform, st := Snapshot.strip (← get), apart }
    let mut laws : List Law := []
    for d in prog.decls do
      if let .law l := d then
        try laws := laws ++ [← elabLaw l]
        catch e => errs := errs ++ Diag.real e
    -- the invariants of value classes (SPEC-v3 §1.2): no write inside a value
    let reqClasses := valueReqClasses prog.decls
    unless reqClasses.isEmpty do
      let es := (← get).funcs.toList.flatMap (fun f =>
          (f.body.toList ++ f.requires.map (·.clause)).map (f.pos, ·)) ++ laws.map fun l => (l.pos, l.claim)
      for (pos, e) in es do
        if let some m := valueReqWrite? reqClasses pos e then
          unless errs.contains m do errs := errs ++ [m]
    unless errs.isEmpty do throw (Diag.join errs)
    -- stored functions (SPEC-v3 §3.5 P6): every lambda and function stored at `Fn<sig>` is now
    -- known (closed world), so `Fn<sig>$apply(f: &Fn<sig>, args..)` dispatches on its variants
    for (n, sps, r) in (← get).fnTypes do
      let ft : Ty := .adt n []
      let arms := (← get).fnArms.filter (·.1 == n)
      if arms.isEmpty then
        -- no value of this type is ever made: one variant without an arm keeps the enum
        -- inhabited for the layout, and `apply` is unreachable
        modify fun s => { s with datas := s.datas.map fun d =>
          if d.name == n then { d with variants := [{ name := "F0", discr := 0 }] } else d }
      let fv : Expr := .var ft "f" .ref
      let argParams : List Param := sps.zipIdx.map fun ((m, t), i) =>
        { pos := {}, name := s!"a{i}", ty := t, mode := m }
      let argArgs : List CallArg := argParams.map fun q => match q.mode with
        | .own => .val (.var q.ty q.name .own)
        | .ref => .ref (.var q.ty q.name .ref)
        | .refMut => .refMut (.var q.ty q.name .refMut)
      let caseArms : List CaseArm := arms.zipIdx.map fun ((_, tgt, caps), k) =>
        let capArgs := caps.zipIdx.map fun (ct, i) => CallArg.val (.variantField ct fv k i)
        .mk [k] (.call r {} tgt (capArgs ++ argArgs))
      let body : Expr := if arms.isEmpty then .unreachable r else .cases r fv caseArms none
      let name := fnApplyName n
      let params : List Param := { pos := {}, name := "f", ty := ft, mode := .ref } :: argParams
      let fn : Func := { name, params, ret := r, body := some body }
      modify fun s => { s with funcs := s.funcs.push fn, funcNames := s.funcNames.insert fn.name, genFuncs := s.genFuncs ++ [name],
                               sigs := s.sigs.insert name { params, ret := r } }
    -- SPEC-v3 §3.4: an impl method has its trait method's signature with `This` = the head
    for i in implInfos do
      let headTy ← withTvars i.tparams (resolveTy i.headTy)
      let some ti := traitInfos.find? (·.name == i.trait) | continue
      for (m, _) in ti.methods do
        let some im := (← get).funcs.find? (·.name == Traits.implName i.trait m i.headName) | continue
        let some tm := (← get).sigs.get? s!"{i.trait}.{m}" | continue
        -- a borrowed `Bytes` is a byte view (`resolveTyAt`), so `&this` of `impl .. for Bytes`
        let want := tm.params.map fun q =>
          let t := q.ty.subst [("This", headTy)]
          (q.mode, if q.mode != .own && q.ty == .tvar "This" && t == .buf .u8 then .slice .u8 else t)
        let have_ := im.params.map fun q => (q.mode, q.ty)
        if want != have_ || tm.ret.subst [("This", headTy)] != im.ret then
          let show_ (ps : List (BorrowMode × Ty)) (r : Ty) : String :=
            "(" ++ ", ".intercalate (ps.map fun (md, t) => s!"{md.toString}{t}") ++ s!"): {r}"
          throwAt im.pos s!"`{m}` of `impl {i.trait} for {i.headName}` has the signature {show_ have_ im.ret}; trait `{i.trait}` declares {show_ want (tm.ret.subst [("This", headTy)])}"
        let wantLabels := tm.params.map (·.labels)
        let haveLabels := im.params.map (·.labels)
        if wantLabels != haveLabels || tm.retLabels != im.retLabels then
          throwAt im.pos s!"`{m}` of `impl {i.trait} for {i.headName}` has mismatched `Secret` labels compared to trait `{i.trait}`"

    -- recursion (SPEC-v3 §3.7): every recursive group is justified; `recGroup` is set.
    -- Generic functions first, among themselves (an instance call `g<T>` is a call of
    -- `g`); then, after Mono, the monomorphic program with every instance.
    let st ← get
    -- (`find?` and `any` over names through maps and sets: the first function of a name)
    let funcIx : Std.HashMap String Func :=
      st.funcs.foldl (fun h f => if h.contains f.name then h else h.insert f.name f) {}
    let namesOf (fs : List Func) : Std.HashSet String := fs.foldl (·.insert ·.name) {}
    let ordered := prog.decls.filterMap fun d => match d with
      | .func f => funcIx.get? f.name
      | _ => none
    -- task bodies lifted from `spawn { }` and the scheduler operations (SPEC-v3 §10.2)
    let have0 := namesOf ordered
    let ordered := ordered ++ (st.funcs.filter fun f =>
      f.isSuspend && !have0.contains f.name).toList
    -- the member externs of locked classes (SPEC-v3 §10.12)
    let have1 := namesOf ordered
    let ordered := ordered ++ (st.funcs.filter fun f =>
      f.isExtern && f.name.startsWith "clv$locked$" && !have1.contains f.name).toList
    -- lambdas and template copies (SPEC-v3 §3.5), in the order they were made
    let have2 := namesOf ordered
    let gen : Std.HashSet String := st.genFuncs.foldl (·.insert ·) {}
    let ordered := ordered ++ (st.funcs.filter fun f =>
      gen.contains f.name && !have2.contains f.name).toList
    let norm (c : String) : String := ((st.instances.find? (·.1 == c)).map (·.2.1)).getD c
    let generics ← match Recursion.check (ordered.filter (!·.tparams.isEmpty)) norm st.datas with
      | .ok fs => pure fs
      | .error e => throw e
    -- `@limits` (SPEC-v3 §2.5): the heap limit and the abstract stack limit (its check
    -- points and costs are computed after `ParOutline`, `Core.StackCost.run`)
    let mut heapLimit : Option Nat := none
    let mut stackLimit : Option Nat := none
    for d in prog.decls do
      if let .limits p h st := d then
        if let some h := h then
          unless 0 < h && h < 2 ^ 40 do
            throwAt p s!"the heap limit must be at least 1 B and below 1 TiB, got {h} B"
          heapLimit := some h
        if let some n := st then
          unless 0 < n && n ≤ StackPoint.maxLimit do
            throwAt p s!"the stack limit must be at least 1 B and at most 1 MiB, got {n} B"
          stackLimit := some n
    -- `@budget` (SPEC-v3 §6.7): checked after linking (`Cli.Trust.checkBudget`)
    let mut codeBudget : Option Nat := none
    for d in prog.decls do
      if let .budget p c := d then
        if codeBudget.isSome then throwAt p "`@budget` is given twice"
        unless 0 < c do throwAt p "the code budget must be at least 1 B"
        codeBudget := some c
    -- `@sandbox` (Backend.Sandbox): the network the executable's kernel sandbox allows
    let mut netPolicy : Option NetPolicy := none
    for d in prog.decls do
      if let .sandbox p c l r := d then
        if netPolicy.isSome then throwAt p "`@sandbox` is given twice"
        netPolicy := some { connect := c, listen := l, read := r }
    let s ← get
    let loopHints := (prog.decls.flatMap fun d => match d with
      | .loopHints hs => hs
      | _ => []) ++ s.extraLoopHints
    let p0 : Program := {
      heapLimit, stackLimit, codeBudget, netPolicy, loopHints
      -- (a `.rodata` heap constant is not a data segment: every use is its literal or a
      -- local bound to it, issue #54)
      consts := prog.decls.flatMap fun d => match d with
        | .const c => ((if s.sfxIx then s.constIx.get? c.name
            else s.consts.find? (·.name == c.name)).filter (!roConstTy ·.ty)).toList | _ => []
      datas := (let dataIx : Std.HashMap String DataDef :=
          s.datas.foldl (fun h d => if h.contains d.name then h else h.insert d.name d) {}
        prog.decls.flatMap fun d => match d with
        | .data dd => (dataIx.get? dd.name).toList
        | .enum ed => (dataIx.get? ed.name).toList
        | _ => []) ++ s.datas.filter (fun d =>
          d.name.startsWith "Task$" || d.name.startsWith "ActorRef$" || d.name.startsWith "Channel$"
          || d.name.startsWith "Tuple$" || d.name.startsWith "Fn<" || d.name.startsWith "Atomic$" || d.name.startsWith "Locked$")
      funcs := ordered.filter (·.tparams.isEmpty)
      laws
      ctFuncs := s.ctFuncs
      caps := prog.decls.filterMap (fun d => match d with
        | .data dd => dd.capModel.map fun (_, m) => (dd.name, m) | _ => none)
      worldCaps := prog.decls.filterMap (fun d => match d with
        | .data dd => if dd.capWorld then some dd.name else none | _ => none)
      generics
      instances := s.instances
      traits := traitInfos.map fun t => (t.name, t.methods)
      impls := (← (implInfos.filter (·.tparams.isEmpty)).mapM fun i => do
        pure (i.trait, ← resolveTy i.headTy)) ++ s.arrayImpls
      genericImpls := ← (implInfos.filter (!·.tparams.isEmpty)).mapM fun i => do
        pure (i.trait, ← withTvars i.tparams (resolveTy i.headTy), i.tparams, ← closeBounds i.bounds)
      reduces := s.reduces
      warnings := s.warnings }
    -- Mono (SPEC-v3 §3.2): one instance per use; Flow and the backends see no generics
    let p1 ← match (Mono.run p0 >>= Mono.runData).map (Mono.shareBorrowedReads ∘ Mono.resolvePlain) with
      | .ok p => pure p
      | .error e => throw e
    -- `Buf<T>.zeros` in generic code, at an instance whose element holds such a class or an
    -- enum with no discriminant 0
    if !reqClasses.isEmpty || p1.datas.any (fun d => d.isEnum && d.zeroVariant?.isNone) then
      for f in p1.funcs do
        for e in f.body.toList do
          let bad := foldExpr (fun acc x => acc <|> match x with
            | .sliceOp bt@(.buf et) p .bufZeros _ _ _ =>
              if tyHasClass reqClasses p1.datas et then some (p, zerosMsg bt)
              else (Ty.noZeroEnum? p1.datas et).map fun en => (p, zerosEnumMsg bt en)
            | _ => none) none e
          if let some (p, msg) := bad then throwAt p s!"{msg} (in `{f.name}`)"
    let funcs ← match Recursion.check p1.funcs id p1.datas with
      | .ok fs => pure fs
      | .error e => throw e
    -- `String` becomes `Bytes` for everything after elaboration (SPEC-v3 §2.2)
    pure (Strings.erase { p1 with funcs }, kept)
  let fresh : St := { initSt prog.decls with
    traits := traitInfos, impls := implInfos,
    index := if index || script.isSome then some #[] else none, script := script,
    hiddenErrs, aliasSrc, platform }
  -- (the position index and scripts are not snapshotted)
  if !index && script.isNone then
    if let some c := snap then
      if let some fs := c.changed? prog.decls rest platform then
        let st := { c.st with
          decls := fresh.decls, declIx := fresh.declIx, extSfx := fresh.extSfx,
          opSfx := fresh.opSfx, hiddenErrs, aliasSrc, traits := traitInfos, impls := implInfos }
        -- (any failure: the whole elaboration says what is wrong, in its order)
        if let .ok ((p, kept), s) := (act (some fs)).run st then
          return (p, s.index.getD #[], kept)
  let ((p, kept), s) ← (act none).run fresh
  pure (p, s.index.getD #[], if !index && script.isNone then kept else none)

/-- Elaborate and type-check a parsed program.

Responsibilities:
* resolve names (declarations may be used before they are defined), reject duplicates;
* resolve types (`Array` lengths may name integer `const`s), reject recursive records;
* type-check expressions, infer unsuffixed literal types from context (error if ambiguous),
  range-check literals;
* resolve `Name(args)` to call / intrinsic / record construction and `e.m(args)` to casts and
  `copy`;
* reject assignment to `val` bindings, `&` parameters and `for` variables;
* check that non-`Unit` functions return on all paths;
* fold every `const` to a `Value` (error if folding traps);
* perform the desugarings and check elisions described in `Core.lean`.

Errors are `"line:col: message"`. -/
def elabProgramWith (prog : Syntax.Program) (index : Bool)
    (script : Option Script.Info := none) (platform : Platform := Platform.host) :
    Except String (Program × Array Index.Entry) :=
  (fun (p, ix, _) => (p, ix)) <$> elabProgramFrom prog index script platform

def elabProgram (prog : Syntax.Program) : Except String Program :=
  (·.1) <$> elabProgramWith prog false

/-- Run the macro call `e` of a `generate` (SPEC-v3 §7.4) at compile time: elaborate it as
the initializer of a constant of type `Bytes` and evaluate it like one (§7.3). Only the
functions the call reaches are elaborated. -/
def evalMacroCall (prog : Syntax.Program) (e : Syntax.Expr) : Except String Value := do
  let prog ← Instantiate.run prog
  let prog ← Caps.desugar prog
  let prog ← Actors.desugar prog
  let prog ← Derive.run prog
  let (prog, traitInfos, implInfos) ← Traits.desugar prog
  let prog := valueNews prog
  let act : ElabM Value := do
    let ty : Ty := .buf .u8
    let (init, calls) ← withFState { ctx := .constInit } do
      let x ← elabExpr e (some ty)
      pure (x, (← get).f.calls)
    evalAtCompileTime "generate" e.pos ty init (calls.map (·.1))
  act.run' { initSt prog.decls with traits := traitInfos, impls := implInfos }

end Clever.Core.Elab
