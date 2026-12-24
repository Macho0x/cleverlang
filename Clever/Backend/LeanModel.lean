import Clever.Core.Core
import Clever.Core.Walk
import Clever.Core.Caps
import Clever.Core.Effects
import Clever.Core.Recursion
import Clever.Core.ParOutline
import Clever.Core.MapGen
import Clever.Backend.LeanKeywords
import Clever.Kernel.Script

/-!
# Clever.Backend.LeanModel — typed Core → Lean 4 model

Owner: Lean-model component. The emitted file builds with core Lean 4.34 only (no Mathlib;
it imports `Std.Tactic.BVDecide`, which ships with Lean, so laws can use `bv_decide`).

## Shape of the emitted file

```
import Std.Tactic.BVDecide
namespace <moduleName>
  -- prelude: Trap, Render, checked-op helpers per width, index helpers, loop ranges
  -- records    (structure, topologically ordered)
  -- consts     (def, from the folded `Const.value`)
  -- functions  (def / opaque for externs, topologically ordered by calls)
  -- laws       (theorem, then `<law>.check`)
  -- helpers    (`<fn>.run : params → String`, `unprovedLaws`)
end <moduleName>
```

## Modelling decisions (chosen to keep proofs easy)

* **Scalars.** `Bool ↦ Bool`, `Unit ↦ Unit`, `U8…U64 ↦ UInt8…UInt64`, `U128 ↦ BitVec 128`,
  `I8…I128 ↦ BitVec 8…BitVec 128` (SPEC-v2 §2.4: `BitVec.sdiv srem sshiftRight slt sle
  signExtend`; checked ops `I<w>.addC …` via `BitVec.saddOverflow` / `ssubOverflow` /
  `smulOverflow`; a signed value renders as `toInt`, chosen from its Core type).
  Wrapping ops are Lean's `+ - * &&& ||| ^^^ ~~~`, comparisons `decide (a < b)`, `==`, `!=`.
  All of them are `bv_decide`-able; `UIntN` literals are written `(n : UIntN)`, `U128` literals
  `(n#128)`.
* **Traps.** A function is *trapping* if its body contains a trapping op (`BinOp.canTrap`), a
  checked index, or a call to a trapping function (externs are always trapping). Trapping
  functions return `Except Trap α`; the others are total Lean functions returning `α` directly
  (so laws over them are plain `Bool` equations). `Trap` mirrors `Flow.TrapReason`, with the
  same `toString`. Checked ops are the `@[simp]` helpers `U<w>.addC subC mulC divC remC shlC
  shrC` (overflow via `BitVec.uaddOverflow` / `umulOverflow`, which `bv_decide` understands).
  Elided ops (`addWrap`, `udivNZ`, `shlInRange`, …) are the plain Lean operators (Elab proved
  the precondition, so they agree with the checked forms).
* **Evaluation order.** Expressions are compiled to A-normal form inside a `do` block: every
  effect (checked op, trapping call, bounds check) is its own `let _tN ← …` line, emitted in
  Core's evaluation order, so the first trap is the interpreter's. Operand terms whose value a
  later effect could change are frozen into `let _tN := …` first.
* **Arrays** are `Vector α n` (size in the type). Reads `idxU v i` (unchecked, `default` out
  of range — never happens, Elab proved it) / `idxC v i` (checked, `Trap.outOfBounds`), writes
  `vset v i x` (after a `chkIdx` for checked places). `#v[…]` literals, `Vector.replicate`.
* **Records** are `structure`s with the same field order (`deriving Repr, BEq, DecidableEq,
  Inhabited`); construction is `R.mk …`, field read `R.f r`, field update `{ r with f := v }`.
* **Statements** use Lean `do` notation: `var` ↦ `let mut`, assignment ↦ `x := …`
  (`a[i] = e` ↦ `a := vset a i e`), `return` ↦ `return`, `if` ↦ `if … then … else`,
  `for (i in lo until hi)` ↦ `for i in Range64.mk lo hi do` where `Range<w>` has a
  `ForIn` instance implemented by **structural recursion** on the iteration count
  (`loopNat`, fuel = `hi - lo`), so `decide`/`rfl`/`simp` can unfold loops on concrete bounds.
* **`&mut` parameters** are state passing: the function returns `(result, m₁, …, mₖ)` (the
  result is dropped when it is `Unit`; a single component is not wrapped in a tuple). At a
  call site the place passed is read, and the returned value is written back to it.
  `&` parameters take the pointee value.
* **`Expr.unreachable ty`** is `(default : ty)` (dead code).
* **Laws** become `theorem name : ∀ (params), claim = true` when the claim cannot trap, and
  `theorem name : ∀ (params), (show Except Trap Bool from do …) = Except.ok true` otherwise —
  exactly "the claim evaluates to `true`" (`Core.Law`'s `∀ params, claim = true`; the binders
  are after the colon so proofs may start with `intro`). The proof is `by` + the captured proof text
  (re-indented); laws without a proof get `by sorry` and are listed in the header comment and
  in `unprovedLaws`. `name.check params : Bool` evaluates the claim (`false` on a trap) for
  `#guard`.
* **Evaluation helpers.** `f.run params : String` renders exactly like `clever run`
  (`Interp.RunResult.render`): the value, then `name = value` per `&mut` parameter, or
  `trap: <reason>`. `emitEvalCall` / `emitGuardCall` build `#eval` / `#guard` commands for a
  call with Core `Value` arguments.
* **Externs** are `opaque` (uninterpreted in proofs; `#eval` reports `trap: unreachable`).

* **Generics** (SPEC-v3 §3.8): a generic function is a Lean `def` with `{T : Type}
  [Inhabited T]` binders; inside it an instance call `g<T>` is `g (T := T)`. Each instance
  Mono made is its own `def` (`f$U64`), printed from Mono's output, with the theorem
  `f$U64.mono : f$U64 = f (T := UInt64)`: `rfl`, or for recursive instances an induction on
  the measure (`emitMonos`). `isPlain<T>()` (SPEC-v3 §3.2) is `ElemPlain.plain T` in a generic
  body, whose definition then takes `[ElemPlain T]` (`plainUsers`); an instance has Mono's
  literal there, so its `.mono` theorem checks the literal against the class (`preludePlain`).
* **Traits** (SPEC-v3 §3.4, §3.8): a trait is a `class` whose fields are its methods, all
  returning `Except Trap`; an impl is an `instance` filled with the impl's functions
  (`Tr.m$H`) and the instances of the defaults it does not override; a default body is the
  generic `Tr.m_default`; a bounded generic takes `[Tr T]` and calls `Tr.m (This := T)`.
* **Recursion** (SPEC-v3 §3.7): a recursive group is emitted after its measures
  `f.measure params : Nat` (lexicographic components packed into one number); every call
  into the group is `if _hrec : g.measure args < f.measure params then g args else throw
  Trap.recMeasure`, the definitions end with `termination_by f.measure params` and
  `decreasing_by all_goals assumption`, so Lean checks termination from the same guard the
  interpreter runs; a group of several functions is a `mutual` block.
-/

namespace Clever.Backend.LeanModel

open Clever.Core

/-! ## Identifiers -/

/-- Words that cannot be Lean identifiers in an emitted model: the identifier-like tokens
of Lean's token table for the model's imports, generated into `LeanKeywords.lean` by
`tools/gen_lean_keywords.lean` (a hand-kept list misses atoms such as `while`, `using` or
`generalizing`, which come from `syntax` declarations). -/
def leanKeywords : List String := leanTokenWords

/-- Words that are not in the token table but still cannot name a binder: Lean parses
`let rec` and `let mut rec` with the non-reserved symbol `rec` (`nonReservedSymbol "rec"`),
so a Clever local `rec` emitted as `let mut rec : T := ..` does not parse. -/
def leanContextWords : List String := ["rec"]

/-- Names the emitted code refers to unqualified (prelude helpers and Lean globals); user
names equal to one of them are renamed so they cannot shadow it. -/
def reservedNames : List String :=
  ["Trap", "Render", "render", "idxU", "idxC", "chkIdx", "vset", "loopNat", "unprovedLaws",
   "foldNat", "foldNat_zero", "foldNat_succ", "loopNat_yield", "ite_pure_yield", "foldNat_add",
   "foldNat_sim", "foldNat_writeOnce", "idxU_vset", "idxU_replicate",
   "whileNat", "WhileFuel", "chkMeasure",
   "U8", "U16", "U32", "U64", "U128", "Range8", "Range16", "Range32", "Range64", "Range128",
   "pure", "default", "decide", "Id", "Except", "Array", "Vector", "BitVec", "UInt8", "UInt16",
   "UInt32", "UInt64", "Bool", "Unit", "Nat", "String", "true", "false", "toString", "IO",
   "List", "ForInStep", "Std", "Inhabited", "Monad", "ForIn", "ite", "dite", "id", "not",
   "and", "or", "xor", "bne", "max", "min", "throw", "Repr", "BEq", "DecidableEq",
   "Option", "Result", "True", "Classical",
   -- suffixes of generated helpers (`f.run`, `law.check`, `Range64.mk`/`.forIn`): inside
   -- `def f.run` the name `run` resolves to `f.run` itself, so a user `run` must be renamed
   "run", "check", "mk", "forIn", "forIn_eq",
   -- tactics of the model prelude (their names are tokens)
   "clever_unfold_matchers", "clever_eq_laws"]

/-- Field names that clash with auto-generated structure declarations. -/
def reservedFields : List String :=
  ["mk", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "brecOn", "below",
   "ctorIdx", "toCtorIdx", "binductionOn", "ibelow", "inj", "injEq", "sizeOf"]

/-- The names the model's own declarations put in the namespace of a function or a law
(`f.measure`, `L.stmt`, `f.mono`, ..), and the theorems Lean derives from a definition on
demand (`f.eq_1`). Inside `def f.run` the namespace `f` is open, so there a global of the
program with such a name is written with its module (`Env.scoped`). -/
def suffixName (s : String) : Bool :=
  ["run", "check", "stmt", "measure", "measure_mono", "mono", "mono_aux", "impl", "host", "pre",
   "post", "satisfiable", "eq_def", "eq_unfold", "induct", "induct_unfolding", "fun_cases",
   "fun_cases_unfolding", "congr_simp", "unary", "mutual"].contains s ||
  ["ensures_", "post_", "eq_", "match_", "hcongr_", "proof_"].any fun pre =>
    s.startsWith pre && s.length > pre.length &&
      (s.drop pre.length).toString.toList.all fun c => c.isDigit || c == '_'

/-- The names a piece of Lean text (a prelude part, which is written in the layout of this
file) declares at the top level: what follows `def`, `theorem`, `class`, .. at the start of a
line, cut at the first dot; the declarations inside `namespace N .. end N` count as `N`. -/
def declaredNames (text : String) : List String := Id.run do
  let mut out : List String := []
  let mut ns : Option String := none
  for line in text.splitOn "\n" do
    match ns with
    | some n => if line.trimAsciiEnd.toString == s!"end {n}" then ns := none
    | none =>
      let ws := (line.splitOn " ").filter (· != "")
      let ws := ws.dropWhile fun w => w.startsWith "@[" ||
        ["noncomputable", "partial", "private", "protected", "unsafe"].contains w
      match ws with
      | kw :: n :: _ =>
        if line.startsWith " " then continue
        let full := n
        let n := String.ofList (n.toList.takeWhile fun c => c.isAlphanum || c == '_' || c == '\'')
        if n.isEmpty then continue
        if kw == "namespace" then
          ns := some full
          out := n :: out
        if ["def", "theorem", "class", "structure", "inductive", "abbrev", "opaque",
            "axiom"].contains kw then out := n :: out
      | _ => pure ()
  return out.eraseDups

/-- The identifiers a piece of Lean text mentions. -/
def identTokens (text : String) : List String :=
  ((text.split fun c => !(isIdentRestChar c)).toList.map (·.toString)).filter (· != "")
where
  isIdentRestChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\'' || c == '$' || c == ':'

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdentRest (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- Is `s` a plain Lean identifier (no quoting needed)? -/
def isPlainIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdentStart c && cs.all isIdentRest && !leanKeywords.contains s &&
    !leanContextWords.contains s && s != "_"

/-- `s` as a Lean identifier, quoted with `«»` when needed. -/
def quoteIdent (s : String) : String :=
  if isPlainIdent s then s
  else "«" ++ String.ofList (s.toList.filter (fun c => c != '«' && c != '»')) ++ "»"

/-- Pick a fresh name based on `base`, not in `used`. -/
partial def freshName (used : List String) (base : String) : String :=
  if used.contains base then freshName used (base ++ "_") else base

/-! ## Summaries of Core code (calls, traps, assigned roots, binders) -/

structure Summary where
  calls    : List String := []
  /-- Contains a trapping op or a checked index (ignoring callees). -/
  traps    : Bool := false
  /-- Roots of assignments and `&mut` borrows. -/
  assigned : List String := []
  /-- Names bound by `let` / `for`. -/
  binders  : List String := []
  deriving Inhabited

mutual
/-- Does `e` always exit via `return` or `break` (not `unreachable`)? Used so dead trailing
`Expr.unreachable` after `return`/`break` does not force pure functions into `Except Trap`. -/
partial def exprDiverges : Expr → Bool
  | .block _ ss r => ss.any stmtDiverges || exprDiverges r
  | .sliceOp _ _ .arena [] [b] _ => exprDiverges b
  | .ite _ c t e => exprDiverges c || (exprDiverges t && exprDiverges e)
  | .cases _ sc arms d =>
    exprDiverges sc || (!arms.isEmpty && arms.all (exprDiverges ·.body) && d.all exprDiverges)
  | _ => false

partial def stmtDiverges : Stmt → Bool
  | .ret .. | .brk _ => true
  | .expr _ e | .let _ _ _ _ e | .letTuple _ _ e => exprDiverges e
  | .assign _ _ v => exprDiverges v
  | _ => false
end

mutual
partial def sumExpr (s : Summary) : Expr → Summary
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. => s
  | .unreachable _ => { s with traps := true }
  | .construct _ _ as => as.foldl sumExpr s
  | .cases _ sc arms d =>
    let s := arms.foldl (fun s a => sumExpr s a.body) (sumExpr s sc)
    match d with
    | some d => sumExpr s d
    | none => s
  | .variantField _ x _ _ => sumExpr s x
  | .unwrapFail .. => { s with traps := true }
  | .unary _ _ a => sumExpr s a
  | .binary _ _ op l r =>
    let s := sumExpr (sumExpr s l) r
    if op.canTrap then { s with traps := true } else s
  | .cast _ k a =>
    let s := sumExpr s a
    if k == .checked then { s with traps := true } else s
  | .intrinsic _ _ args => args.foldl sumExpr s
  | .call _ _ callee args =>
    let s := args.foldl sumArg s
    { s with calls := if s.calls.contains callee then s.calls else s.calls ++ [callee] }
  | .field _ r _ _ _ => sumExpr s r
  | .index _ _ a i checked =>
    let s := sumExpr (sumExpr s a) i
    if checked then { s with traps := true } else s
  | .record _ _ fs => fs.foldl sumExpr s
  | .arrayLit _ es => es.foldl sumExpr s
  | .arrayRepeat _ e _ => sumExpr s e
  | .ite _ c t e => sumExpr (sumExpr (sumExpr s c) t) e
  | .block _ ss r =>
    let rec go (s : Summary) : List Stmt → Summary × Bool
      | [] => (s, false)
      | st :: rest =>
        let s := sumStmt s st
        if stmtDiverges st then (s, true) else go s rest
    let (s, div) := go s ss
    if div then s else sumExpr s r
  | .prim _ _ args | .tuple _ args => args.foldl sumExpr s
  | .ofPlace _ p => sumPlace s p
  | .sliceOp _ _ op ps args checked =>
    let s := args.foldl sumExpr (ps.foldl sumPlace s)
    let s := if checked then { s with traps := true } else s
    { s with assigned := s.assigned ++ (op.written ps).map (·.root) }

partial def sumArg (s : Summary) : CallArg → Summary
  | .val e | .refTemp e => sumExpr s e
  | .ref p => sumPlace s p
  | .refMut p => let s := sumPlace s p; { s with assigned := s.assigned ++ [p.root] }

partial def sumPlace (s : Summary) : Place → Summary
  | .var .. | .const .. => s
  | .index _ _ b i checked =>
    let s := sumExpr (sumPlace s b) i
    if checked then { s with traps := true } else s
  | .field _ b _ _ _ | .variantField _ b _ _ => sumPlace s b
  | .sub _ _ b o n checked | .records _ _ b o n checked =>
    let s := sumExpr (sumExpr (sumPlace s b) o) n
    if checked then { s with traps := true } else s

partial def sumStmt (s : Summary) : Stmt → Summary
  | .let _ n _ _ init => let s := sumExpr s init; { s with binders := s.binders ++ [n] }
  | .assign _ p v =>
    let s := sumExpr (sumPlace s p) v
    { s with assigned := s.assigned ++ [p.root] }
  | .forRange _ v _ lo hi body =>
    let s := sumExpr (sumExpr s lo) hi
    body.foldl sumStmt { s with binders := s.binders ++ [v] }
  | .ret _ v => sumExpr s v
  | .expr _ e => sumExpr s e
  -- the measure check traps (and the model's fuel branch is `Trap.unreachable`)
  | .while _ c m body =>
    match m with
    | some m => body.foldl sumStmt { sumExpr (sumExpr s c) m with traps := true }
    -- an unmeasured loop (`partial fun`, SPEC-v3 §4.2) runs under `Loop`: no fuel, no trap
    | none => body.foldl sumStmt (sumExpr s c)
  | .brk _ => s
  | .letTuple _ names init =>
    let s := sumExpr s init
    { s with binders := s.binders ++ names.filterMap (·.1) }
  | .forChunks _ _ idx srcs body =>
    let s := srcs.foldl (fun s c => sumPlace s c.src) s
    -- the count comparison can trap; a `&mut` chunk is written back to its source's root
    let s := { s with traps := s.traps || srcs.length > 1
                      binders := s.binders ++ [idx] ++ srcs.map (·.name)
                      assigned := s.assigned ++
                        (srcs.filter (·.mode == .refMut)).map (·.src.root) }
    body.foldl sumStmt s
end

/-- Every primitive applied in an expression (for the model prelude). -/
partial def primsOf : Expr → List Prim
  | .prim _ p args => p :: args.flatMap primsOf
  | .unary _ _ a | .cast _ _ a | .field _ a .. | .arrayRepeat _ a _ => primsOf a
  | .binary _ _ _ a b | .index _ _ a b _ => primsOf a ++ primsOf b
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .tuple _ as => as.flatMap primsOf
  | .call _ _ _ args => args.flatMap fun
    | .val e | .refTemp e => primsOf e
    | .ref p | .refMut p => primsOfPlace p
  | .ite _ c t e => primsOf c ++ primsOf t ++ primsOf e
  | .block _ ss r => ss.flatMap primsOfStmt ++ primsOf r
  | .ofPlace _ p => primsOfPlace p
  | .sliceOp _ _ op ps as _ =>
    (match op with
      | .load w true | .store w true => [Prim.scalar (.byteSwap (Prim.wOf w))]
      -- a vector load or store uses the helpers of the vector prelude: name any vector
      -- primitive so that `VecPrim.leanPrelude` is emitted
      | .vload w n .. | .vstore w n .. => [Prim.vec (.cast (Prim.wOf w) n (Prim.wOf w) n)]
      | _ => []) ++ ps.flatMap primsOfPlace ++ as.flatMap primsOf
  | .construct _ _ as => as.flatMap primsOf
  | .cases _ sc arms d => primsOf sc ++ arms.flatMap (primsOf ·.body) ++ (d.map primsOf).getD []
  | .variantField _ x _ _ => primsOf x
  | _ => []
where
  primsOfPlace : Place → List Prim
    | .index _ _ b i _ => primsOfPlace b ++ primsOf i
    | .field _ b .. => primsOfPlace b
    | .sub _ _ b o n _ => primsOfPlace b ++ primsOf o ++ primsOf n
    | .records _ _ b o n _ => primsOfPlace b ++ primsOf o ++ primsOf n
    | _ => []
  primsOfStmt : Stmt → List Prim
    | .let _ _ _ _ e | .letTuple _ _ e | .ret _ e | .expr _ e => primsOf e
    | .assign _ p v => primsOfPlace p ++ primsOf v
    | .forRange _ _ _ lo hi b => primsOf lo ++ primsOf hi ++ b.flatMap primsOfStmt
    | .forChunks _ _ _ srcs b => srcs.flatMap (fun c => primsOfPlace c.src) ++ b.flatMap primsOfStmt
    | .while _ c m b => primsOf c ++ (m.map primsOf).getD [] ++ b.flatMap primsOfStmt
    | .brk _ => []

/-! ## Do-notation fragments -/

/-- A `do` element of the emitted code. -/
inductive DoS where
  /-- One line. `isLet`: a `let` (cannot end a sequence). `isRet`: a `return`. -/
  | line (text : String) (isLet : Bool := false) (isRet : Bool := false)
  | ite (cond : String) (thenB elseB : List DoS)
  | loop (var : String) (range : String) (body : List DoS)
  /-- `match scrut with | pat => alt ..` (a `when` on a recursive enum, whose arms bind the
  fields, so that recursion on them is structural, SPEC-v3 §3.7). -/
  | mtch (scrut : String) (alts : List (String × List DoS))
  deriving Inhabited

/-- Does control never fall off the end of this sequence? -/
partial def diverges (b : List DoS) : Bool :=
  match b.getLast? with
  | some (.line _ _ true) => true
  | some (.ite _ t e) => diverges t && diverges e
  | some (.mtch _ alts) => !alts.isEmpty && alts.all (diverges ·.2)
  | _ => false

/-- Drop the dead code after an element that never falls through (a `return`, or an `if`
whose branches both diverge), in every nested sequence. Such code arises inside one
expression whose operand diverges, e.g. `x + (if (c) { return 1 } else { return 2 })`: the
`addC` after the operand is never reached. Lean rejects nothing there, but reports
"This `do` element and its control-flow region are dead code", and a model must check
without diagnostics. -/
partial def cutDead : List DoS → List DoS
  | [] => []
  | d :: rest =>
    let d := match d with
      | .ite c t e => .ite c (cutDead t) (cutDead e)
      | .loop v r b => .loop v r (cutDead b)
      | .mtch s alts => .mtch s (alts.map fun (pt, b) => (pt, cutDead b))
      | l => l
    if diverges [d] then [d] else d :: cutDead rest

/-- Make `b` a valid non-final `do` sequence (non-empty, not ending in a `let`). -/
def fixSeq (b : List DoS) : List DoS :=
  match b.getLast? with
  | none => [.line "pure ()"]
  | some (.line _ true _) => b ++ [.line "pure ()"]
  | _ => b

mutual
partial def renderDoS (ind : String) : DoS → List String
  | .line t _ _ => [ind ++ t]
  | .ite c t e =>
    [ind ++ s!"if {c} then"] ++ renderSeq (ind ++ "  ") (fixSeq t) ++
      (if e.isEmpty then [] else [ind ++ "else"] ++ renderSeq (ind ++ "  ") (fixSeq e))
  | .loop v r body => [ind ++ s!"for {v} in {r} do"] ++ renderSeq (ind ++ "  ") (fixSeq body)
  | .mtch s alts => [ind ++ s!"match {s} with"] ++ alts.foldl (fun acc (pt, b) =>
      acc ++ [ind ++ s!"| {pt} =>"] ++ renderSeq (ind ++ "    ") (fixSeq b)) []

partial def renderSeq (ind : String) (b : List DoS) : List String :=
  b.foldl (fun acc d => acc ++ renderDoS ind d) []
end

/-! ## Environment -/

/-- What the emitter knows about a function. -/
structure FnSig where
  name     : String
  lname    : String
  params   : List Param
  ret      : Ty
  mayTrap  : Bool
  isExtern : Bool
  /-- Type parameters of a generic definition (SPEC-v3 §3.8), as Lean binder names. -/
  tparams  : List String := []
  /-- The parameters its `decreases` measure reads (`measureIdxOf`). -/
  measureIdx : List Nat := []
  deriving Inhabited

structure Env where
  prog   : Program
  /-- Clever global name (const, record, function, law) ↦ Lean name. -/
  gnames : List (String × String)
  /-- (record, field) ↦ Lean field name. -/
  fnames : List ((String × String) × String)
  sigs   : List FnSig
  /-- The generic functions that ask `isPlain<T>()` (SPEC-v3 §3.2) themselves or through a
  generic they call: their definitions take `[ElemPlain T]` for each type parameter. -/
  plainFns : List String := []
  /-- The names no name of the program may take in the model: `reservedNames` and what the
  prelude parts of this model declare. -/
  reserved : List String := reservedNames
  /-- Trait ↦ its class; (trait, method) ↦ the class field. -/
  tnames : List (String × String) := []
  mnames : List ((String × String) × String) := []
  /-- Type parameter ↦ its Lean binder. -/
  tvnames : List (String × String) := []
  /-- The Lean names used at the top level or as the first component of a dotted name, which
  a local name must not shadow. -/
  heads : List String := []
  /-- The model's namespace. -/
  module : String := ""
  deriving Inhabited

/-- The Lean binder of a type parameter. -/
def Env.tv (env : Env) (t : String) : String := (env.tvnames.lookup t).getD (quoteIdent t)

/-- The class of a trait. -/
def Env.tname (env : Env) (tr : String) : String := (env.tnames.lookup tr).getD (quoteIdent tr)

/-- The class field of a trait's method. -/
def Env.mname (env : Env) (tr m : String) : String :=
  (env.mnames.lookup (tr, m)).getD (quoteIdent m)

/-- ` (T := t)` for each type parameter and its argument. -/
def Env.namedArgs (env : Env) (tps : List String) (args : List String) : String :=
  String.join ((tps.zip args).map fun (t, a) => s!" ({env.tv t} := {a})")

def Env.gname (env : Env) (n : String) : String :=
  match env.gnames.lookup n with
  | some l => l
  | none => quoteIdent n

/-- The first component of a Lean name, unquoted. -/
def leanHead (l : String) : String :=
  let cs := l.toList
  if l.startsWith "«" then String.ofList ((cs.drop 1).takeWhile (· != '»'))
  else String.ofList (cs.takeWhile (· != '.'))

/-- The environment inside the declaration `lname`, where the namespaces of its components
are open: a name that would be taken for one declared there is written with its module. In
`def X.f` (a member of instance `X`, a default method of trait `X`) these are the other
members of `X`, in a helper `def f.run`, `def L.stmt` (`helper`) the other helpers. -/
def Env.scoped (env : Env) (lname : String) (helper : Bool := false) : Env :=
  let ns := leanHead lname
  let dotted := lname.length > ns.length + (if lname.startsWith "«" then 2 else 0)
  if !dotted && !helper then env else
  let mem (l : String) : Option String :=
    if leanHead l == ns then
      let rest := if l.startsWith "«" then (l.drop (ns.length + 2)).toString else (l.drop ns.length).toString
      if rest.startsWith "." then some (leanHead (rest.drop 1).toString) else none
    else none
  let members := if !dotted then [] else
    (env.gnames.filterMap fun (_, l) => mem l) ++
      ((env.mnames.filter fun ((tr, _), _) => leanHead (env.tname tr) == ns).map fun (_, m) => leanHead m) ++
      (if env.tnames.any fun (_, l) => leanHead l == ns then reservedFields else [])
  let fix (l : String) : String :=
    let h := leanHead l
    if members.contains h || (suffixName h && (helper || h == ns)) then s!"{env.module}.{l}" else l
  { env with
    gnames := env.gnames.map fun (n, l) => (n, fix l)
    tnames := env.tnames.map fun (n, l) => (n, fix l)
    sigs := env.sigs.map fun s => { s with lname := fix s.lname } }

/-- An instance of a generic type made by Mono (`Pair<U32, U64>`, SPEC-v3 §3.2) stands for
its generic: the Lean model has one parametrised `structure`/`inductive` per generic type,
and the instance is that type applied to its arguments. -/
def Env.generic (env : Env) (r : String) : String :=
  match env.prog.findData? r with
  | some d => match d.instOf with
    | some (g, _) => g
    | none => r
  | none => r

def Env.fname (env : Env) (r f : String) : String :=
  let r := env.generic r
  match env.fnames.lookup (r, f) with
  | some l => l
  | none => quoteIdent f

/-- The function a callee name stands for: itself, or for an instance name used inside a
generic body (`g<T>`, not a function of its own), its generic `g` (SPEC-v3 §3.8). -/
def normCallee (p : Program) (c : String) : String :=
  if (p.findFunc? c).isSome then c
  else ((p.instances.find? (·.1 == c)).map (·.2.1)).getD c

def Env.sig? (env : Env) (n : String) : Option FnSig :=
  env.sigs.find? (·.name == normCallee env.prog n)

/-- The generic functions whose meaning depends on `isPlain<T>()` (SPEC-v3 §3.2): those
that ask, and those that call one that does (through any chain of generic calls). -/
partial def plainUsers (p : Program) : List String :=
  let asks (f : Func) : Bool := (f.codeExprs ++ f.decreases).any fun e =>
    foldExpr (fun acc x => acc || match x with
      | .sliceOp _ _ (.plainTy _) .. => true
      | .sliceOp _ _ (.wordTy _) .. => true
      | _ => false) false e
  let callees (f : Func) : List String :=
    ((f.codeExprs ++ f.decreases).flatMap Expr.callees).map (normCallee p) |>.eraseDups
  let gens := p.generics.map fun f => (f.name, callees f)
  let rec go (cur : List String) : List String :=
    let more := gens.filterMap fun (n, cs) =>
      if !cur.contains n && cs.any cur.contains then some n else none
    if more.isEmpty then cur else go (cur ++ more)
  go ((p.generics.filter asks).map (·.name))

/-- `{T : Type} [Inhabited T]` binders of a generic definition (`""` for none). -/
def tparamBinders (env : Env) (tps : List String) (bounds : List (String × List String) := [])
    (plain : Bool := false) : String :=
  " ".intercalate (tps.map fun t =>
    s!"\{{env.tv t} : Type} [Inhabited {env.tv t}]" ++
      (if plain then s!" [ElemPlain {env.tv t}] [ElemWord {env.tv t}]" else "") ++
      String.join ((((bounds.lookup t).getD []).filter (· != "Share")).map fun b => s!" [{env.tname b} {env.tv t}]"))

/-- Is `n` a trait method (the generic `Tr.m`, SPEC-v3 §3.4)? Its (trait, method). -/
def traitMethod? (p : Program) (n : String) : Option (String × String) :=
  p.traits.findSome? fun (tr, ms) => (ms.find? fun (m, _) => n == s!"{tr}.{m}").map fun (m, _) => (tr, m)

/-- Is `n` an impl's method or an instance of a trait method (`Tr.m<H>`)? Those return
`Except Trap` always, like the class field they fill. -/
def traitImplFunc (p : Program) (n : String) : Bool :=
  let isImplFn (n : String) : Bool :=
    (p.impls.any fun (tr, h) => ((p.traits.lookup tr).getD []).any fun (m, _) =>
      n == s!"{tr}.{m}<{h}>") ||
    -- a generic impl's method (SPEC-v3 §3.4), and the instances Mono made of it
    p.genericImpls.any fun (tr, h, _, _) => ((p.traits.lookup tr).getD []).any fun (m, _) =>
      n == s!"{tr}.{m}<{h}>"
  isImplFn n || ((p.findFunc? n).bind (·.instOf)).any fun (g, _) => isImplFn g

/-- The positions of the parameters a function's `decreases` measure reads (SPEC-v3 §3.7;
by-value scalars only, `Recursion.measureProblem`). `f.measure` takes exactly these, so a
`&mut` parameter, which the model rebinds, never appears in a measure term, and an instance's
measure has the same parameters as its generic's. -/
def measureIdxOf (f : Func) : List Nat :=
  let used := f.decreases.flatMap fun m =>
    foldExpr (fun acc e => match e with | .var _ n _ => n :: acc | _ => acc) [] m
  (f.params.zipIdx.filter fun (q, _) => used.contains q.name).map (·.2)

def pick {α : Type} (xs : List α) (idx : List Nat) : List α := idx.filterMap (xs[·]?)

/-- The Lean name of an instance `f<U64, Array<U8, 4>>` (SPEC-v3 §3.8): `f$U64$Array$U8$4`. -/
def instLeanBase (n : String) : String :=
  String.ofList (n.toList.filterMap fun c =>
    if c == '<' || c == ',' then some '$' else if c == '>' || c == ' ' then none else some c)

/-- The record name as a Lean name (for `R.mk`, `R.f`). -/
def Env.rname (env : Env) (r : String) : String := env.gname (env.generic r)

/-- `R.f` accessor. -/
def Env.accessor (env : Env) (r f : String) : String := s!"{env.rname r}.{env.fname r f}"

/-- The Lean constructor name of a variant (SPEC-v3 §1.4): `Option.some`, `Result.err`,
`E.V` (a variant named like a generated declaration gets the prefix `v_`, and so does one that
is such a name after the prefix, so that no two variants meet). -/
def variantLean (vn : String) : String :=
  let rec generated (s : List Char) : Bool := match s with
    | 'v' :: '_' :: rest => generated rest
    | s =>
      let s := String.ofList s
      reservedFields.contains s || s.startsWith "_" ||
        ["ctorElim", "ctorElimType", "ofNat", "ofNat_ctorIdx"].contains s ||
        ["rec_", "below_", "brecOn_"].any fun pre => s.startsWith pre && s.length > pre.length &&
          (s.drop pre.length).toString.isNat
  quoteIdent (if generated vn.toList then "v_" ++ vn else vn)

/-- Constructor of variant number `v` of the sum type `t`, and its number of fields. -/
def Env.ctor (env : Env) (t : Ty) (v : Nat) : String × Nat :=
  match t with
  | .adt "Option" _ => if v == 0 then ("Option.none", 0) else ("Option.some", 1)
  | .adt "Result" _ => if v == 0 then ("Result.ok", 1) else ("Result.err", 1)
  | .adt n _ =>
    match RecordEnv.enumDef? env.prog.datas t with
    | some d =>
      let vd := d.variants.getD v default
      (s!"{env.rname n}.{variantLean vd.name}", vd.fields.length)
    | none => (s!"{env.rname n}.«?»", 0)
  | _ => ("«?»", 0)

/-- Number of variants of a sum type. -/
def Env.variantCount (env : Env) (t : Ty) : Nat :=
  ((RecordEnv.enumDef? env.prog.datas t).map (·.variants.length)).getD 0

/-- The pattern `C _ .. _` of variant `v` (field `k` bound to `x`, if given). -/
def Env.ctorPat (env : Env) (t : Ty) (v : Nat) (bind : Option (Nat × String) := none) :
    String :=
  let (c, n) := env.ctor t v
  let args := (List.range n).map fun i => match bind with
    | some (k, x) => if i == k then x else "_"
    | none => "_"
  if args.isEmpty then c else c ++ " " ++ " ".intercalate args

/-! ## Types and literals -/

def wNs (w : Width) : String := s!"U{w.bits}"

/-- Namespace of the helpers of an integer type: `U64`, `I64`. -/
def tyNs (t : Ty) (w : Width) : String := if t.isSInt then s!"I{w.bits}" else wNs w

/-- Does a value of this type contain a signed integer (so `Render` cannot render it: an
`I128` and a `U128` are both `BitVec 128`)? -/
partial def hasSInt : Ty → Bool
  | .sint _ => true
  | .array e _ | .slice e => hasSInt e
  | .tuple ts => ts.any hasSInt
  -- a user enum renders its own fields (`Render` instance); Option/Result through the
  -- generic instances, which need the payload rendered here
  | .adt "Option" as | .adt "Result" as => as.any hasSInt
  | _ => false

partial def tyStr (env : Env) : Ty → String
  | .bool => "Bool"
  | .uint .w128 => "(BitVec 128)"
  | .uint w => s!"UInt{w.bits}"
  | .sint w => s!"(BitVec {w.bits})"
  -- SPEC-v3 §5.7: a float is its bits, wrapped (`F32`, `F64` in the float prelude)
  | .float w _ => s!"F{w.bits}"
  | .unit => "Unit"
  | .array e n => s!"(Vector {tyStr env e} {n})"
  | .record r => match env.prog.findData? r with
    | some { instOf := some (g, as), .. } => s!"({env.rname g} {" ".intercalate (as.map (tyStr env))})"
    | _ => env.rname r
  | .vec l n => s!"(Vector UInt{l.bits} {n})"
  | .slice e => s!"(Array {tyStr env e})"
  | .tuple ts => "(" ++ " × ".intercalate (ts.map (tyStr env)) ++ ")"
  | .adt "Option" [t] => s!"(Option {tyStr env t})"
  | .adt "Result" [t, e] => s!"(Result {tyStr env e} {tyStr env t})"
  | .adt n [] => match env.prog.findData? n with
    | some { instOf := some (g, as), .. } => s!"({env.rname g} {" ".intercalate (as.map (tyStr env))})"
    | _ => env.rname n
  -- SPEC-v3 §2.9: a map or set is the bytes of its B+tree, a wide map (§2.13) its record:
  -- what the instance of a generic at a map type takes (its `.mono` names the type)
  | .adt "std$Map" [k, v] =>
    if MapGen.wide (MapGen.tyText v) then env.rname (MapGen.wideRec (toString k) (MapGen.tyText v))
    else "(Array UInt8)"
  | .adt "std$Set" _ => "(Array UInt8)"
  -- a generic enum or record at type arguments, inside a generic definition (§3.8)
  | .adt n as => s!"({env.rname n} {" ".intercalate (as.map (tyStr env))})"
  -- SPEC-v3 §2.9: `Buf T ↦ Array T` (`Bytes ↦ Array UInt8`)
  | .buf e => s!"(Array {tyStr env e})"
  | .str => "(Array UInt8)"
  -- an address of unsafe code (SPEC-v3 §11.4): a number in the model
  | .rawPtr => "UInt64"
  -- a type parameter of a generic definition (SPEC-v3 §3.8): its Lean binder
  | .tvar n => env.tv n

def litStr : Width → Nat → String
  | .w128, n => s!"({n}#128)"
  | w, n => s!"({n} : UInt{w.bits})"

/-- A Lean term denoting a Core value. -/
partial def valueTerm (env : Env) : Value → String
  | .bool b => if b then "true" else "false"
  | .uint w n => litStr w n
  | .sint w n => s!"({n}#{w.bits})"
  | .float w n => s!"(⟨{n}⟩ : F{w.bits})"
  | .unit => "()"
  | .array e xs =>
    s!"(#v[{", ".intercalate (xs.map (valueTerm env))}] : Vector {tyStr env e} {xs.length})"
  | .record r fs =>
    if fs.isEmpty then env.rname r ++ ".mk"
    else s!"({env.rname r}.mk {" ".intercalate (fs.map (valueTerm env))})"
  | .slice e xs => s!"(#[{", ".intercalate (xs.map (valueTerm env))}] : Array {tyStr env e})"
  | .tuple xs => "(" ++ ", ".intercalate (xs.map (valueTerm env)) ++ ")"
  | .variant t vn fs =>
    let v := ((RecordEnv.enumDef? env.prog.datas t).bind (·.variant? vn)).map (·.1) |>.getD 0
    let (c, _) := env.ctor t v
    let inner := if fs.isEmpty then c else s!"{c} {" ".intercalate (fs.map (valueTerm env))}"
    s!"(({inner}) : {tyStr env t})"
  | .buf e xs => s!"(#[{", ".intercalate (xs.map (valueTerm env))}] : Array {tyStr env e})"
  | .str bs => s!"(#[{", ".intercalate (bs.map toString)}] : Array UInt8)"

/-- Components of a function result: the return type unless `Unit`, then every `&mut`
parameter. -/
def resultTys (ret : Ty) (params : List Param) : List Ty :=
  (if ret.isUnit then [] else [ret]) ++ (params.filter (·.mode == .refMut)).map (·.ty)

def tupleTy (env : Env) : List Ty → String
  | [] => "Unit"
  | [t] => tyStr env t
  | ts => "(" ++ " × ".intercalate (ts.map (tyStr env)) ++ ")"

def tupleTerm : List String → String
  | [] => "()"
  | [t] => t
  | ts => "(" ++ ", ".intercalate ts ++ ")"

/-- Projection of component `k` of an `n`-tuple term `t` (right-nested pairs). -/
def proj (t : String) (k n : Nat) : String :=
  if n ≤ 1 then t
  else
    let seconds := String.join (List.replicate k ".2")
    if k + 1 == n then t ++ seconds else t ++ seconds ++ ".1"

/-! ## Expression compilation (A-normal form in `do` notation) -/

abbrev CM := StateT Nat (Except String)

def fresh : CM String := do
  let n ← get
  set (n + 1)
  pure s!"_t{n}"

/-- A compiled expression: `lines` to run first, then the pure Lean `term`. `stable`: the
term's value cannot be changed by later lines (it mentions no mutable variable). -/
structure CE where
  lines  : List DoS := []
  term   : String
  stable : Bool := true
  deriving Inhabited

/-- Per-function context. -/
structure FCtx where
  env       : Env
  locals    : List (String × String)
  assigned  : List String
  mutParams : List Param
  retTy     : Ty
  /-- Lines to run before every `return`: the write-back of the `&mut` chunks of the
  enclosing chunk loops (the model copies a chunk out and back in). -/
  pending   : List DoS := []
  /-- Lines to run before a `break`: the write-back of the innermost loop's `&mut` chunks
  when it is a chunk loop (SPEC-v2 §5.3). -/
  brk       : List DoS := []
  /-- The recursive group of the function (`Func.recGroup`, SPEC-v3 §3.7): a call to a
  member is guarded by the measure comparison that Lean's `decreasing_by` uses. -/
  recGroup  : List String := []
  /-- The function's own measure applied to its parameters (`f.measure p1 .. pn`). -/
  selfMeasure : String := ""
  /-- The function's name and the Lean terms of its measure's parameters. -/
  selfName : String := ""
  selfMeasureArgs : List String := []
  /-- The fields bound by the arm of a `match` the code is in (SPEC-v3 §3.7 structural
  recursion): (Lean term of the subject, variant, field) ↦ the bound name. -/
  vbinds : List ((String × Nat × Nat) × String) := []

def FCtx.local (fc : FCtx) (n : String) : String :=
  match fc.locals.lookup n with
  | some l => l
  | none => quoteIdent n

/-- Bind a term to a fresh temp. -/
def freeze (c : CE) : CM (List DoS × CE) := do
  if c.stable then return ([], c)
  let t ← fresh
  return ([.line s!"let {t} := {c.term}" true], { term := t })

/-- Sequence already-compiled operands, left to right: before the lines of operand `k`,
freeze every earlier operand whose term those lines could change. -/
def seqCEs (cs : List CE) : CM (List DoS × List CE) := do
  let mut lines : List DoS := []
  let mut done : Array CE := #[]
  for c in cs do
    if !c.lines.isEmpty then
      let mut done' : Array CE := #[]
      for d in done do
        let (fl, d') ← freeze d
        lines := lines ++ fl
        done' := done'.push d'
      done := done'
      lines := lines ++ c.lines
    done := done.push { c with lines := [] }
  return (lines, done.toList)

/-- An effectful step `let t ← action`. -/
def effect (lines : List DoS) (action : String) : CM CE := do
  let t ← fresh
  return { lines := lines ++ [.line s!"let {t} ← {action}" true], term := t }

def widthOf (t : Ty) : CM Width :=
  match t with
  | .uint w | .sint w => pure w
  | _ => throw s!"LeanModel: expected an integer type, got {t}"

/-- A literal of integer type `t` (bits `n`). -/
def litOf (t : Ty) (n : Nat) : CM String := do
  if let .float w _ := t then return s!"(⟨{n}⟩ : F{w.bits})"
  let w ← widthOf t
  pure (if t.isSInt then s!"({n}#{w.bits})" else litStr w n)

/-- Lean term rendering the value `x` of Core type `t` like `clever run`. -/
partial def renderFor (t : Ty) (x : String) : String :=
  -- a `String` of the host interface (`Func.hostSig`, SPEC-v3 §2.2): its bytes, as a string
  if t == .str then s!"(renderStr {x})" else
  -- SPEC-v3 §0.8 F7: `Bytes` as `x"0a0b"`, any other `Buf` as `Buf[a, b]`
  if let .buf e := t then
    if e == .u8 then s!"(renderBytes {x})"
    else s!"(\"Buf[\" ++ \", \".intercalate ({x}.toList.map (fun _y => {renderFor e "_y"})) ++ \"]\")"
  else
  if !hasSInt t then s!"Render.render {x}" else
  match t with
  | .sint _ => s!"(renderI {x})"
  | .array e _ =>
    s!"(\"[\" ++ \", \".intercalate ({x}.toList.map (fun _y => {renderFor e "_y"})) ++ \"]\")"
  | .slice e =>
    s!"(\"[\" ++ \", \".intercalate ({x}.toList.map (fun _y => {renderFor e "_y"})) ++ \"]\")"
  | .tuple ts =>
    let parts := ts.zipIdx.map fun (c, k) => renderFor c (proj x k ts.length)
    s!"(\"(\" ++ \", \".intercalate [{", ".intercalate parts}] ++ \")\")"
  | .adt "Option" [t] =>
    s!"(match {x} with | .some _y => \"Some(\" ++ {renderFor t "_y"} ++ \")\" | .none => \"None\")"
  | .adt "Result" [t, e] =>
    s!"(match {x} with | .ok _y => \"Ok(\" ++ {renderFor t "_y"} ++ \")\" | .err _y => \"Err(\" ++ {renderFor e "_y"} ++ \")\")"
  | _ => s!"Render.render {x}"

/-- One step of a place path, from the root outwards. -/
inductive Step where
  /-- Index (a `Nat`-valued term) into an array of length `len`. -/
  | idx (nat : String) (len : Nat)
  /-- Field `f` of record `r`. -/
  | fld (r f : String)
  /-- Index (a `Nat`-valued term) into a slice (a Lean `Array`). -/
  | aidx (nat : String)
  /-- `sub(off, n)` (`Nat`-valued terms). `ofVec`: the base is an array (a `Vector`), viewed
  as a slice. `asVec = some k`: the result is borrowed as `Array<T, k>` (a `Vector`). -/
  | sub (off n : String) (ofVec : Bool) (asVec : Option Nat)
  /-- `records<R>(off, n)` (v2 §4.4; `Nat`-valued terms): `n` records of `k` elements from
  element `off`, decoded from the little-endian bytes of the elements (`bytes` bytes each).
  `ofVec`: the base is an array (a `Vector`). -/
  | recs (off n : String) (k : Nat) (r : String) (bytes : Nat) (ofVec : Bool)
  /-- Field `k` of variant `v` of a value of the sum type `ty` (SPEC-v3 §1.7 D4; read-only).
  `bound`: the name a `match` of the arm already bound it to (structural recursion). -/
  | vfld (ty : Ty) (v k : Nat) (bound : Option String)
  deriving Inhabited

/-- Converters between a slice of `b`-byte elements and its little-endian bytes. -/
def bytesOfName (b : Nat) : String := if b == 1 then "id" else s!"bytesOfU{8 * b}"
def ofBytesName (b : Nat) : String := if b == 1 then "id" else s!"u{8 * b}sOfBytes"

/-- The value of step `s` applied to the term `acc`. -/
def stepGet (env : Env) (acc : String) : Step → String
  | .idx i _ => s!"(idxU {acc} {i})"
  | .fld r f => s!"({env.accessor r f} {acc})"
  | .aidx i => s!"(aidxU {acc} {i})"
  | .sub o n ofVec asVec =>
    let arr := if ofVec then s!"{acc}.toArray" else acc
    let s := s!"(asub {arr} {o} {n})"
    match asVec with
    | some k => s!"(toVec {k} {s})"
    | none => s
  | .recs o n k r b ofVec =>
    let arr := if ofVec then s!"{acc}.toArray" else acc
    s!"(recsOf {env.rname r}.clvDecode {k * b} ({bytesOfName b} (asub {arr} {o} ({n} * {k}))) {n})"
  | .vfld ty v k bound =>
    match bound with
    | some x => x
    | none =>
      let alt := if env.variantCount ty > 1 then " | _ => default" else ""
      s!"(match {acc} with | {env.ctorPat ty v (some (k, "_f"))} => _f{alt})"

def getPath (env : Env) (root : String) (path : List Step) : String :=
  path.foldl (stepGet env) root

partial def setPath (env : Env) (cur : String) (path : List Step) (v : String) : String :=
  match path with
  | [] => v
  | .idx i n :: rest => s!"(vset {cur} {i} {setPath env (stepGet env cur (.idx i n)) rest v})"
  | .fld r f :: rest =>
    "{ " ++ cur ++ " with " ++ env.fname r f ++ " := " ++
      setPath env s!"({env.accessor r f} {cur})" rest v ++ " }"
  | .aidx i :: rest => s!"(aset {cur} {i} {setPath env (stepGet env cur (.aidx i)) rest v})"
  | .sub o n ofVec asVec :: rest =>
    let inner := setPath env (stepGet env cur (.sub o n ofVec asVec)) rest v
    let innerArr := if asVec.isSome then s!"{inner}.toArray" else inner
    if ofVec then s!"(vsplice {cur} {o} {innerArr})" else s!"(asplice {cur} {o} {innerArr})"
  | .recs o n k r b ofVec :: rest =>
    let inner := setPath env (stepGet env cur (.recs o n k r b ofVec)) rest v
    let elems := s!"({ofBytesName b} (recsBytes {env.rname r}.clvEncode {inner}))"
    if ofVec then s!"(vsplice {cur} {o} {elems})" else s!"(asplice {cur} {o} {elems})"
  -- a variant field is never written (enum fields are `val`)
  | .vfld .. :: _ => cur

/-- Convert a term between the two models of a run of elements: a slice is an `Array`, an
`Array<T, n>` a `Vector _ n`. -/
def convTerm (src dst : Ty) (t : String) : String :=
  match src, dst with
  | .array .., .slice _ => s!"{t}.toArray"
  | .slice _, .array _ n => s!"(toVec {n} {t})"
  | _, _ => t

/-- Element count of a slice place of type `ty` whose value is the term `t` (a `Nat`). -/
def sizeTerm (ty : Ty) (t : String) : String :=
  match ty with
  | .array _ n => toString n
  | _ => s!"{t}.size"

/-- `Nat` term for an index: a literal index is written as a numeral. -/
def natOf (idx : Expr) (term : String) : String :=
  match idx with
  | .lit _ n => toString n
  | _ => s!"{term}.toNat"

/-- If `ls` are only immutable, effect-free `let`s, wrap them around `t` as a term. -/
def letsTerm? (ls : List DoS) (t : String) : Option String := do
  let texts ← ls.mapM fun
    | .line x true false =>
      if x.startsWith "let " && !x.startsWith "let mut " && !(x.splitOn " ← ").length > 1
      then some x else none
    | _ => none
  if texts.isEmpty then some t else some ("(" ++ "; ".intercalate texts ++ "; " ++ t ++ ")")

/-- Term of a (non-short-circuit) binary op on signed operands (`BitVec`; a shift amount is
the unsigned model type of the same width). -/
def sBinTerm (op : BinOp) (a b : String) : Option String :=
  match op with
  | .addWrap => some s!"({a} + {b})"
  | .subWrap => some s!"({a} - {b})"
  | .mulWrap => some s!"({a} * {b})"
  | .band => some s!"({a} &&& {b})"
  | .bor => some s!"({a} ||| {b})"
  | .bxor => some s!"({a} ^^^ {b})"
  | .shlInRange => some s!"({a} <<< {b}.toNat)"
  | .ashrInRange => some s!"({a}.sshiftRight {b}.toNat)"
  | .eq => some s!"({a} == {b})"
  | .ne => some s!"({a} != {b})"
  | .slt => some s!"(BitVec.slt {a} {b})"
  | .sle => some s!"(BitVec.sle {a} {b})"
  | .sgt => some s!"(BitVec.slt {b} {a})"
  | .sge => some s!"(BitVec.sle {b} {a})"
  | _ => none

/-- Term of a (non-short-circuit) binary op; `none` for checked ops, which are effects. -/
def binTerm (op : BinOp) (isBool : Bool) (a b : String) : Option String :=
  if isBool then
    match op with
    | .band => some s!"({a} && {b})"
    | .bor => some s!"({a} || {b})"
    | .bxor => some s!"({a} ^^ {b})"
    | .eq => some s!"({a} == {b})"
    | .ne => some s!"({a} != {b})"
    | _ => none
  else
    match op with
    | .addWrap => some s!"({a} + {b})"
    | .subWrap => some s!"({a} - {b})"
    | .mulWrap => some s!"({a} * {b})"
    | .udivNZ => some s!"({a} / {b})"
    | .uremNZ => some s!"({a} % {b})"
    | .band => some s!"({a} &&& {b})"
    | .bor => some s!"({a} ||| {b})"
    | .bxor => some s!"({a} ^^^ {b})"
    | .shlInRange => some s!"({a} <<< {b})"
    | .lshrInRange => some s!"({a} >>> {b})"
    | .eq => some s!"({a} == {b})"
    | .ne => some s!"({a} != {b})"
    | .ult => some s!"(decide ({a} < {b}))"
    | .ule => some s!"(decide ({a} ≤ {b}))"
    | .ugt => some s!"(decide ({a} > {b}))"
    | .uge => some s!"(decide ({a} ≥ {b}))"
    | _ => none

/-- Name of the checked helper for a trapping op. -/
def checkedHelper : BinOp → Option String
  | .addChecked => some "addC" | .subChecked => some "subC" | .mulChecked => some "mulC"
  | .udivChecked => some "divC" | .uremChecked => some "remC"
  | .shlChecked => some "shlC" | .lshrChecked => some "shrC"
  | .saddChecked => some "addC" | .ssubChecked => some "subC" | .smulChecked => some "mulC"
  | .sdivChecked => some "divC" | .sremChecked => some "remC" | .ashrChecked => some "shrC"
  | _ => none

def castTerm (k : CastKind) (src dst : Ty) (a : String) : CM String := do
  match k with
  | .boolToUInt =>
    let w ← widthOf dst
    pure s!"(if {a} then {litStr w 1} else {litStr w 0})"
  | .zext | .trunc | .sext | .checked =>
    let ws ← widthOf src
    let wd ← widthOf dst
    if !src.isSInt && !dst.isSInt then
      if ws == wd then pure a
      else if wd == Width.w128 then pure s!"({a}.toBitVec.setWidth 128)"
      else if ws == Width.w128 then pure s!"(UInt{wd.bits}.ofBitVec ({a}.setWidth {wd.bits}))"
      else pure s!"{a}.toUInt{wd.bits}"
    else
      -- through `BitVec` (SPEC-v2 §2.4): the source's bits, extended or cut to `wd`, as `dst`
      let bits := if src.isSInt || ws == Width.w128 then a else s!"{a}.toBitVec"
      let resized := if ws == wd then bits
        else if wd.bits < ws.bits then s!"({bits}.setWidth {wd.bits})"
        else if src.isSInt then s!"({bits}.signExtend {wd.bits})"
        else s!"({bits}.setWidth {wd.bits})"
      if dst.isSInt || wd == Width.w128 then pure resized
      else pure s!"(UInt{wd.bits}.ofBitVec {resized})"

def pair2 (ts : List CE) : String × String × Bool :=
  match ts with
  | [x, y] => (x.term, y.term, x.stable && y.stable)
  | _ => ("", "", true)

/-- The function result for value term `v`: `v` (unless the result is `Unit`) and the current
values of the `&mut` parameters. -/
def retTuple (fc : FCtx) (v : String) : String :=
  tupleTerm ((if fc.retTy.isUnit then [] else [v]) ++ fc.mutParams.map (fc.local ·.name))

mutual
/-- `if c then t else e` of compiled parts (`c` evaluated first, one branch then). -/
partial def iteOf (fc : FCtx) (ty : Ty) (cc ct ce : CE) : CM CE := do
  if let (some tt, some te) := (letsTerm? ct.lines ct.term, letsTerm? ce.lines ce.term) then
    -- inlined branch `let`s may read mutable variables: then the term is not stable
    pure { lines := cc.lines, term := s!"(if {cc.term} then {tt} else {te})",
           stable := cc.stable && ct.stable && ce.stable && ct.lines.isEmpty &&
             ce.lines.isEmpty }
  else if ty.isUnit then
    pure { lines := cc.lines ++ [.ite cc.term ct.lines ce.lines], term := "()" }
  else
    let tmp ← fresh
    let assign (b : CE) : List DoS :=
      if diverges b.lines then b.lines else b.lines ++ [.line s!"{tmp} := {b.term}"]
    pure { lines := cc.lines ++
              [.line s!"let mut {tmp} : {tyStr fc.env ty} := default" true,
               .ite cc.term (assign ct) (assign ce)],
           term := tmp }

partial def compileExpr (fc : FCtx) : Expr → CM CE
  | .lit ty n => do
    pure { term := ← litOf ty n }
  | .boolLit _ b => pure { term := if b then "true" else "false" }
  | .unit _ => pure { term := "()" }
  | .var _ n _ => pure { term := fc.local n, stable := !fc.assigned.contains n }
  | .const _ n => pure { term := fc.env.gname n }
  | .unary _ op a => do
    let c ← compileExpr fc a
    pure { c with term := match op with
      | .bnot => s!"(~~~{c.term})"
      | .not => s!"(!{c.term})" }
  | .binary ty _ op l r => do
    match op with
    | .and => compileExpr fc (.ite ty l r Expr.ff)
    | .or => compileExpr fc (.ite ty l Expr.tt r)
    | _ =>
      let cl ← compileExpr fc l
      let cr ← compileExpr fc r
      let (lines, ts) ← seqCEs [cl, cr]
      let (a, b, st) := pair2 ts
      let isBool := l.ty.isBool
      let term := if l.ty.isSInt then sBinTerm op a b else binTerm op isBool a b
      match term with
      | some t => pure { lines, term := t, stable := st }
      | none =>
        match checkedHelper op with
        | some h =>
          let w ← widthOf l.ty
          effect lines s!"{tyNs l.ty w}.{h} {a} {b}"
        | none => throw s!"LeanModel: operator `{op.toString}` not supported on {l.ty}"
  | .cast ty k a => do
    let c ← compileExpr fc a
    if let .float wf _ := a.ty then
      -- SPEC-v3 §5.7: truncation toward zero, `overflow` unless it fits
      let (lines, x) ← freeze c
      let (sgn, wd) := ty.int?.getD (false, .w64)
      let n := s!"(Flt.toInt{wf.bits} {sgn} {wd.bits} {x.term})"
      let v := if sgn then s!"(BitVec.ofNat {wd.bits} {n})" else s!"(UInt{wd.bits}.ofNat {n})"
      return ← effect (c.lines ++ lines)
        s!"(if Flt.toIntOk{wf.bits} {sgn} {wd.bits} {x.term} then Except.ok {v} else Except.error Trap.overflow : Except Trap {tyStr fc.env ty})"
    if k == .checked then
      -- `x.checkedT()`: the number must lie in `T`'s range, then the bits are converted
      let (lines, x) ← freeze c
      let (sgn, wd) := ty.int?.getD (false, .w64)
      let num := if a.ty.isSInt then s!"{x.term}.toInt" else s!"({x.term}.toNat : Int)"
      let (lo, hi) : Int × Int := if sgn then (-(wd.minBits : Int), wd.minBits - 1)
        else (0, wd.maxVal)
      let t ← castTerm k a.ty ty x.term
      return ← effect (c.lines ++ lines) s!"chkConv {num} ({lo}) ({hi}) {t}"
    let t ← castTerm k a.ty ty c.term
    pure { c with term := t }
  | .intrinsic _ op args => do
    let cs ← args.mapM (compileExpr fc)
    let (lines, ts) ← seqCEs cs
    let (w, at_) ← match args.head? with
      | some a => do pure (← widthOf a.ty, a.ty)
      | none => throw s!"LeanModel: intrinsic {op.name} without arguments"
    let argStr := " ".intercalate (ts.map (·.term))
    pure { lines, term := s!"({tyNs at_ w}.{op.name} {argStr})", stable := ts.all (·.stable) }
  | .call ty _ callee args => compileCall fc ty callee args
  | .field _ recv r f _ => do
    let c ← compileExpr fc recv
    pure { c with term := s!"({fc.env.accessor r f} {c.term})" }
  | .index _ _ arr idx checked => do
    let ca ← compileExpr fc arr
    let ci ← compileExpr fc idx
    let (lines, ts) ← seqCEs [ca, ci]
    let (a, i, st) := pair2 ts
    if checked then effect lines s!"idxC {a} {natOf idx i}"
    else pure { lines, term := s!"(idxU {a} {natOf idx i})", stable := st }
  | .record _ r fs => do
    let cs ← fs.mapM (compileExpr fc)
    let (lines, ts) ← seqCEs cs
    let term := if ts.isEmpty then s!"{fc.env.rname r}.mk"
      else s!"({fc.env.rname r}.mk {" ".intercalate (ts.map (·.term))})"
    pure { lines, term, stable := ts.all (·.stable) }
  | .arrayLit ty es => do
    let cs ← es.mapM (compileExpr fc)
    let (lines, ts) ← seqCEs cs
    pure { lines, term := s!"(#v[{", ".intercalate (ts.map (·.term))}] : {tyStr fc.env ty})",
           stable := ts.all (·.stable) }
  | .arrayRepeat ty e n => do
    let c ← compileExpr fc e
    pure { c with term := s!"(Vector.replicate {n} {c.term} : {tyStr fc.env ty})" }
  | .ite ty c t e => do
    let cc ← compileExpr fc c
    let ct ← compileExpr fc t
    let ce ← compileExpr fc e
    iteOf fc ty cc ct ce
  -- sum types (SPEC-v3 §1.4): constructors, `match` as an `if` chain on the variant, the
  -- field of a smart-cast variant by `match`
  | .construct ty v args => do
    let cs ← args.mapM (compileExpr fc)
    let (lines, ts) ← seqCEs cs
    let (c, _) := fc.env.ctor ty v
    let inner := if ts.isEmpty then c else s!"{c} {" ".intercalate (ts.map (·.term))}"
    pure { lines, term := s!"(({inner}) : {tyStr fc.env ty})", stable := ts.all (·.stable) }
  | .variantField _ x v k => do
    if let .var _ n _ := x then
      if let some b := fc.vbinds.lookup (fc.local n, v, k) then return { term := b }
    let cx ← compileExpr fc x
    let alt := if fc.env.variantCount x.ty > 1 then " | _ => default" else ""
    pure { cx with term :=
      s!"(match {cx.term} with | {fc.env.ctorPat x.ty v (some (k, "_f"))} => _f{alt})" }
  | .unwrapFail ty _ => effect [] s!"(Except.error Trap.unwrap : Except Trap {tyStr fc.env ty})"
  | .cases ty (.var st n _) arms dflt =>
    -- a heap enum, and every generic sum type and instance of one: a generic body and its
    -- Mono instance compile alike (their `.mono` theorem is `rfl`), and an instance at a heap
    -- type is a heap enum
    let generic := match st with
      | .adt "std$Map" _ | .adt "std$Set" _ => false
      | .adt n args => !args.isEmpty ||
          ((fc.env.prog.datas.find? (·.name == n)).any (·.instOf.isSome))
      | _ => false
    if RecordEnv.isHeapEnum fc.env.prog.datas st || generic then
      compileMatch fc ty st (fc.local n) arms dflt
    else compileCases fc ty (.var st n .own) arms dflt
  | .cases ty sc arms dflt => compileCases fc ty sc arms dflt
  | .block _ ss r => do
    let ls ← ss.mapM (compileStmt fc)
    let flat := ls.foldl (· ++ ·) []
    if diverges flat then
      pure { lines := cutDead flat, term := s!"(default : {tyStr fc.env r.ty})" }
    else
      let cr ← compileExpr fc r
      pure { cr with lines := flat ++ cr.lines }
  | .unreachable ty => effect [] s!"(Except.error Trap.unreachable : Except Trap {tyStr fc.env ty})"
  | e => compileExpr2 fc e

/-- `when` on a heap enum held by the variable `x` (SPEC-v3 §1.7 D4): a Lean `match` whose
arm for one variant binds that variant's fields, so the arm reads them by name and a
recursive call on one of them is structural recursion (SPEC-v3 §3.7). -/
partial def compileMatch (fc : FCtx) (ty st : Ty) (x : String) (arms : List CaseArm)
    (dflt : Option Expr) : CM CE := do
  let mut alts : List (String × CE) := []
  for a in arms do
    match a.variants with
    | [v] =>
      let (c, nf) := fc.env.ctor st v
      let mut names : List String := []
      for _ in [0:nf] do names := names ++ [← fresh]
      let fc' := { fc with vbinds := (names.zipIdx.map fun (b, k) => ((x, v, k), b)) ++ fc.vbinds }
      let pat := if names.isEmpty then c else c ++ " " ++ " ".intercalate names
      alts := alts ++ [(pat, ← compileExpr fc' a.body)]
    | vs =>
      let pat := " | ".intercalate (vs.map fun v => fc.env.ctorPat st v)
      alts := alts ++ [(pat, ← compileExpr fc a.body)]
  let covered := (arms.flatMap (·.variants)).eraseDups.length
  if covered < fc.env.variantCount st then
    let d ← match dflt with
      | some e => compileExpr fc e
      | none => pure { term := s!"(default : {tyStr fc.env ty})" }
    alts := alts ++ [("_", d)]
  -- every arm a pure term: one `match` term
  let terms := alts.map fun (_, c) => letsTerm? c.lines c.term
  if terms.all (·.isSome) then
    let parts := (alts.zip terms).map fun ((pt, _), t) => s!"| {pt} => {t.getD ""}"
    return { term := s!"(match {x} with {" ".intercalate parts})",
             stable := alts.all fun (_, c) => c.stable && c.lines.isEmpty }
  if ty.isUnit then
    return { lines := [.mtch x (alts.map fun (pt, c) => (pt, c.lines))], term := "()" }
  let tmp ← fresh
  let assign (b : CE) : List DoS :=
    if diverges b.lines then b.lines else b.lines ++ [.line s!"{tmp} := {b.term}"]
  pure { lines := [.line s!"let mut {tmp} : {tyStr fc.env ty} := default" true,
                   .mtch x (alts.map fun (pt, c) => (pt, assign c))],
         term := tmp }

/-- `when` on a sum type: an `if` chain whose conditions are `match` tests (SPEC-v3 §1.4). -/
partial def compileCases (fc : FCtx) (ty : Ty) (sc : Expr) (arms : List CaseArm)
    (dflt : Option Expr) : CM CE := do
    let cs ← compileExpr fc sc
    -- the subject is evaluated once (a term that later lines could change is frozen)
    let (fl, cs') ← freeze { cs with lines := [] }
    let x := cs'.term
    let n := fc.env.variantCount sc.ty
    let cond (vs : List Nat) : String :=
      let pats := vs.map fun v => fc.env.ctorPat sc.ty v
      let alt := if vs.eraseDups.length < n then " | _ => false" else ""
      s!"(match {x} with | {" | ".intercalate pats} => true{alt})"
    let bodies ← arms.mapM fun a => compileExpr fc a.body
    let d ← dflt.mapM (compileExpr fc)
    let rec chain : List (CaseArm × CE) → CM CE
      | [] => match d with
        | some c => pure c
        | none => pure { term := s!"(default : {tyStr fc.env ty})" }
      | (a, b) :: rest => do
        if rest.isEmpty && d.isNone then pure b
        else iteOf fc ty { term := cond a.variants } b (← chain rest)
    let r ← chain (arms.zip bodies)
    pure { r with lines := cs.lines ++ fl ++ r.lines }

/-- The expressions `compileExpr` hands on (split for size). -/
partial def compileExpr2 (fc : FCtx) : Expr → CM CE
  | .prim t p args => do
    let cs ← args.mapM (compileExpr fc)
    let (lines, ts) ← seqCEs cs
    -- the primitives' model definitions take `UInt<w>`: a signed operand (a `BitVec`) goes
    -- in as the unsigned word of the same bits and the result comes back as a `BitVec`
    let u (ty : Ty) (x : String) : String := match ty with
      | .sint w => if w == .w128 then x else s!"(UInt{w.bits}.ofBitVec {x})"
      | _ => x
    let term := p.emitLean ((args.zip ts).map fun (a, c) => u a.ty c.term)
    let term := match t with
      | .sint w => if w == .w128 then term else s!"({term}).toBitVec"
      | _ => term
    pure { lines, term, stable := ts.all (·.stable) }
  | .tuple _ es => do
    let cs ← es.mapM (compileExpr fc)
    let (lines, ts) ← seqCEs cs
    pure { lines, term := tupleTerm (ts.map (·.term)), stable := ts.all (·.stable) }
  | .ofPlace _ p => do
    let (pl, root, path) ← compilePlace fc p
    pure { lines := pl, term := getPath fc.env root path, stable := !fc.assigned.contains p.root }
  | .sliceOp ty _ op places args checked => do
    match op, places, args with
    -- `arena { body }` (SPEC-v3 §2.6): arenas are erased in the model (§2.9), the body's value
    | .arena, [], [b] => compileExpr fc b
    -- `isPlain<T>()` in a generic body (SPEC-v3 §3.2): the type's `ElemPlain` instance (an
    -- instance of the function has the literal Mono put there)
    | .plainTy t, _, _ => pure { term := s!"(ElemPlain.plain (α := {tyStr fc.env t}))" }
    -- `isWord<T>()`, the same way: the type's `ElemWord` instance
    | .wordTy t, _, _ => pure { term := s!"(ElemWord.word (α := {tyStr fc.env t}))" }
    | .len, [p], [] =>
      let (pl, root, path) ← compilePlace fc p
      pure { lines := pl, term := s!"(UInt64.ofNat {sizeTerm p.ty (getPath fc.env root path)})",
             stable := !fc.assigned.contains p.root }
    | .load w be, [p], [off] =>
      let (pl, root, path) ← compilePlace fc p
      let co ← compileExpr fc off
      let o ← fresh
      let arr := convTerm p.ty (.slice .u8) (getPath fc.env root path)
      let chk := if checked then [DoS.line s!"chkRange {o} {w.bytes} {arr}.size"] else []
      pure { lines := pl ++ co.lines ++ [.line s!"let {o} := {natOf off co.term}" true] ++ chk,
             term := s!"({if be then "loadBe" else "loadLe"}{w.bits} {arr} {o})",
             stable := !fc.assigned.contains p.root }
    | .store w be, [p], [off, v] =>
      let (pl, root, path) ← compilePlace fc p
      let co ← compileExpr fc off
      let o ← fresh
      let cv ← compileExpr fc v
      let cur := getPath fc.env root path
      let arr := convTerm p.ty (.slice .u8) cur
      let chk := if checked then [DoS.line s!"chkRange {o} {w.bytes} {arr}.size"] else []
      let stored := s!"({if be then "storeBe" else "storeLe"}{w.bits} {arr} {o} {cv.term})"
      pure { lines := pl ++ co.lines ++ [.line s!"let {o} := {natOf off co.term}" true] ++
               cv.lines ++ chk ++
               [.line s!"{root} := {setPath fc.env root path (convTerm (.slice .u8) p.ty stored)}"],
             term := "()" }
    | .vload w n be elems, [p], [off] =>
      let (pl, root, path) ← compilePlace fc p
      let co ← compileExpr fc off
      let o ← fresh
      let et := if elems then Ty.uint w else Ty.u8
      let arr := convTerm p.ty (.slice et) (getPath fc.env root path)
      let need := if elems then n else n * w.bytes
      let chk := if checked then [DoS.line s!"chkRange {o} {need} {arr}.size"] else []
      let term := if elems then s!"(Vector.ofFn (n := {n}) fun i => aidxU {arr} ({o} + i.val))"
        else s!"(clvVecOf {n} UInt{w.bits}.ofNat (clvVLoad {w.bytes} {be} {arr} {o} {n}))"
      pure { lines := pl ++ co.lines ++ [.line s!"let {o} := {natOf off co.term}" true] ++ chk,
             term, stable := !fc.assigned.contains p.root }
    | .vstore w n be elems, [p], [v, off] =>
      -- the vector first, then the place and the offset (v1 §7.3)
      let cv ← compileExpr fc v
      let vt ← fresh
      let (pl, root, path) ← compilePlace fc p
      let co ← compileExpr fc off
      let o ← fresh
      let et := if elems then Ty.uint w else Ty.u8
      let arr := convTerm p.ty (.slice et) (getPath fc.env root path)
      let need := if elems then n else n * w.bytes
      let chk := if checked then [DoS.line s!"chkRange {o} {need} {arr}.size"] else []
      let stored := if elems then s!"(clvVStoreEl {arr} {o} {vt}.toList)"
        else s!"(clvVStore {w.bytes} {be} {arr} {o} ({vt}.toList.map (·.toNat)))"
      pure { lines := cv.lines ++ [.line s!"let {vt} := {cv.term}" true] ++ pl ++ co.lines ++
               [.line s!"let {o} := {natOf off co.term}" true] ++ chk ++
               [.line s!"{root} := {setPath fc.env root path (convTerm (.slice et) p.ty stored)}"],
             term := "()" }
    | .copyFrom, [dst, src], [] =>
      let (dl, droot, dpath) ← compilePlace fc dst
      let (sl, sroot, spath) ← compilePlace fc src
      let dcur := getPath fc.env droot dpath
      let scur := getPath fc.env sroot spath
      let chk := if checked then
          [DoS.line s!"chkTrue ({sizeTerm dst.ty dcur} == {sizeTerm src.ty scur})"] else []
      pure { lines := dl ++ sl ++ chk ++
               [.line s!"{droot} := {setPath fc.env droot dpath (convTerm src.ty dst.ty scur)}"],
             term := "()" }
    | .fill, [dst], [v] =>
      let (dl, droot, dpath) ← compilePlace fc dst
      let cv ← compileExpr fc v
      let dcur := getPath fc.env droot dpath
      let filled := match dst.ty with
        | .array _ n => s!"(Vector.replicate {n} {cv.term})"
        | _ => s!"(Array.replicate {dcur}.size {cv.term})"
      pure { lines := dl ++ cv.lines ++ [.line s!"{droot} := {setPath fc.env droot dpath filled}"],
             term := "()" }
    | .disjoint, _, [a1, n1, a2, n2] =>
      -- the places are only for the ownership checker; the four terms are pure (v2 §4.2)
      let cs ← [a1, n1, a2, n2].mapM (compileExpr fc)
      let (lines, ts) ← seqCEs cs
      let nats := ([a1, n1, a2, n2].zip ts).map fun (e, t) => natOf e t.term
      let chk := if checked then [DoS.line s!"chkDisjoint {" ".intercalate nats}"] else []
      pure { lines := lines ++ chk, term := "()" }
    -- `Buf<T>` (SPEC-v3 §2.9): an `Array T`; `share()` is the identity, drops, capacity and
    -- the heap limit are invisible (a run that traps `out of memory` is not modelled)
    | .bufNew, [], [] => pure { term := s!"(#[] : {tyStr fc.env ty})" }
    | .bufLit bs, [], [] =>
      pure { term := s!"(#[{", ".intercalate (bs.map (litStr .w8 ·))}] : Array UInt8)" }
    | .bufWithCap, [], [n] =>
      let cn ← compileExpr fc n
      pure { lines := cn.lines, term := s!"(#[] : {tyStr fc.env ty})" }
    | .bufZeros, [], [n] =>
      let cn ← compileExpr fc n
      let .buf et := ty | throw "LeanModel: Bytes.zeros of a non-Buf"
      pure { lines := cn.lines,
             term := s!"(Array.replicate {cn.term}.toNat (default : {tyStr fc.env et}))" }
    | .bufShare, [p], [] =>
      let (pl, root, path) ← compilePlace fc p
      pure { lines := pl, term := getPath fc.env root path, stable := !fc.assigned.contains p.root }
    | .bufPush, [p], [v] =>
      let cv ← compileExpr fc v
      let (pl, root, path) ← compilePlace fc p
      let cur := getPath fc.env root path
      pure { lines := cv.lines ++ pl ++ [.line s!"{root} := {setPath fc.env root path s!"({cur}.push {cv.term})"}"],
             term := "()" }
    | .bufPushInt w be, [p], [v] =>
      let cv ← compileExpr fc v
      let (pl, root, path) ← compilePlace fc p
      let cur := getPath fc.env root path
      let f := if be then "bufPushBe" else "bufPushLe"
      pure { lines := cv.lines ++ pl ++
               [.line s!"{root} := {setPath fc.env root path s!"({f} {cur} {w.bytes} {cv.term}.toNat)"}"],
             term := "()" }
    | .bufAppend, [p, src], [] =>
      let (sl, sroot, spath) ← compilePlace fc src
      let (pl, root, path) ← compilePlace fc p
      let s := convTerm src.ty (.slice .u8) (getPath fc.env sroot spath)
      let cur := getPath fc.env root path
      pure { lines := sl ++ pl ++ [.line s!"{root} := {setPath fc.env root path s!"({cur} ++ {s})"}"],
             term := "()" }
    | .bufResize, [p], [n, f] | .bufResizeUninit, [p], [n, f] =>
      -- `resizeUninit` fills like `resize` here (its reference semantics)
      let cn ← compileExpr fc n
      let cf ← compileExpr fc f
      let (lines, ts) ← seqCEs [cn, cf]
      let (nt, ft, _) := pair2 ts
      let (pl, root, path) ← compilePlace fc p
      let cur := getPath fc.env root path
      pure { lines := lines ++ pl ++
               [.line s!"{root} := {setPath fc.env root path s!"(bufResize {cur} {nt}.toNat {ft})"}"],
             term := "()" }
    | .bufTruncate, [p], [n] =>
      let cn ← compileExpr fc n
      let (pl, root, path) ← compilePlace fc p
      let cur := getPath fc.env root path
      pure { lines := cn.lines ++ pl ++
               [.line s!"{root} := {setPath fc.env root path s!"({cur}.extract 0 {cn.term}.toNat)"}"],
             term := "()" }
    | .bufSwap, [p], [] =>
      -- `b.makeUnique()`: value-semantic no-op in the pure model
      let (pl, _, _) ← compilePlace fc p
      pure { lines := pl, term := "()" }
    | .bufSwap, [p], [i, j] =>
      -- `b.swap(i, j)`: both indices checked (i first), then the two elements exchanged
      let ci ← compileExpr fc i
      let cj ← compileExpr fc j
      let (lines, ts) ← seqCEs [ci, cj]
      let (it, jt, _) := pair2 ts
      let (pl, root, path) ← compilePlace fc p
      let cur := getPath fc.env root path
      let ni := natOf i it
      let nj := natOf j jt
      pure { lines := lines ++ pl ++
               [.line s!"chkIdx {ni} {cur}.size", .line s!"chkIdx {nj} {cur}.size",
                .line s!"{root} := {setPath fc.env root path s!"(bufSwap {cur} {ni} {nj})"}"],
             term := "()" }
    | .bufSwap, [p, q], [i, j] =>
      -- `p.swapWith(i, q, j)` (two different roots): `i` checked, then `j`, then exchanged
      let ci ← compileExpr fc i
      let cj ← compileExpr fc j
      let (lines, ts) ← seqCEs [ci, cj]
      let (it, jt, _) := pair2 ts
      let (pl, root, path) ← compilePlace fc p
      let (ql, qroot, qpath) ← compilePlace fc q
      let cur := getPath fc.env root path
      let qcur := getPath fc.env qroot qpath
      let ni := natOf i it
      let nj := natOf j jt
      let x ← fresh
      let y ← fresh
      pure { lines := lines ++ pl ++ ql ++
               [.line s!"chkIdx {ni} {cur}.size", .line s!"chkIdx {nj} {qcur}.size",
                .line s!"let {x} := aidxU {cur} {ni}", .line s!"let {y} := aidxU {qcur} {nj}",
                .line s!"{root} := {setPath fc.env root path s!"(aset {cur} {ni} {y})"}",
                .line s!"{qroot} := {setPath fc.env qroot qpath s!"(aset {qcur} {nj} {x})"}"],
             term := "()" }
    | .bufOfSlice, [p], [] =>
      let (pl, root, path) ← compilePlace fc p
      let some et := p.elemTy? | throw "LeanModel: toBuf of a non-slice"
      pure { lines := pl, term := convTerm p.ty (.slice et) (getPath fc.env root path),
             stable := !fc.assigned.contains p.root }
    | op, _, _ =>
      if op.isRaw then throw "LeanModel: unsafe code is not modelled (SPEC-v3 §11.4: its model runs over the memory of Backend/LeanModel/Mem.lean, U2)"
      if op.isAtomic then throw "LeanModel: shared state (Atomic<T>, SPEC-v3 §10.12) is not modelled"
      throw s!"LeanModel: malformed slice operation of type {ty}"
  | e => throw s!"LeanModel: internal error: expression {repr e |>.pretty 60}"

/-- Evaluate a place's index expressions (root first) with their bounds checks. Returns the
lines, the Lean root variable, and the path (index terms frozen into temps). -/
partial def compilePlace (fc : FCtx) : Place → CM (List DoS × String × List Step)
  | .var _ n _ => pure ([], fc.local n, [])
  | .const _ n => pure ([], fc.env.gname n, [])
  | .index _ _ base idx checked => do
    let (bl, root, path) ← compilePlace fc base
    let ci ← compileExpr fc idx
    -- the index is used after later evaluations (the assigned value, other arguments)
    let (il, iterm) ← if ci.stable then pure (ci.lines, ci.term) else do
      let t ← fresh
      pure (ci.lines ++ [.line s!"let {t} := {ci.term}" true], t)
    let nat := natOf idx iterm
    match base.ty with
    | .array _ len =>
      let chk := if checked then [DoS.line s!"chkIdx {nat} {len}"] else []
      pure (bl ++ il ++ chk, root, path ++ [.idx nat len])
    | .slice _ | .buf _ =>
      let chk := if checked then [DoS.line s!"chkIdx {nat} {getPath fc.env root path}.size"] else []
      pure (bl ++ il ++ chk, root, path ++ [.aidx nat])
    | t => throw s!"LeanModel: indexing a non-array place of type {t}"
  | .sub ty _ base off n checked => do
    let (bl, root, path) ← compilePlace fc base
    let co ← compileExpr fc off
    let cn ← compileExpr fc n
    let (lines, ts) ← seqCEs [co, cn]
    let (ot, nt, _) := pair2 ts
    -- both are used after later evaluations: freeze them as `Nat`s
    let o ← fresh
    let k ← fresh
    let lets := [DoS.line s!"let {o} := {natOf off ot}" true, .line s!"let {k} := {natOf n nt}" true]
    let chk := if checked then
        [DoS.line s!"chkRange {o} {k} {sizeTerm base.ty (getPath fc.env root path)}"] else []
    let asVec := match ty with
      | .array _ len => some len
      | _ => none
    pure (bl ++ lines ++ lets ++ chk, root, path ++ [.sub o k (base.ty.array?.isSome) asVec])
  | .records ty _ base off n checked => do
    let (bl, root, path) ← compilePlace fc base
    let co ← compileExpr fc off
    let cn ← compileExpr fc n
    let (lines, ts) ← seqCEs [co, cn]
    let (ot, nt, _) := pair2 ts
    let o ← fresh
    let c ← fresh
    let env := fc.env.prog.datas
    let some et := base.elemTy? | throw s!"LeanModel: `records` of a non-slice {base.ty}"
    let .slice (.record r) := ty | throw s!"LeanModel: `records` view of type {ty}"
    let es := Ty.sizeOf env et
    let k := Ty.sizeOf env (.record r) / es
    let lets := [DoS.line s!"let {o} := {natOf off ot}" true, .line s!"let {c} := {natOf n nt}" true]
    let chk := if checked then
        [DoS.line s!"chkRecs {o} {c} {k} {sizeTerm base.ty (getPath fc.env root path)}"] else []
    pure (bl ++ lines ++ lets ++ chk, root, path ++ [.recs o c k r es (base.ty.array?.isSome)])
  | .field _ base r f _ => do
    let (bl, root, path) ← compilePlace fc base
    pure (bl, root, path ++ [.fld r f])
  | .variantField _ base v k => do
    let (bl, root, path) ← compilePlace fc base
    let bound := if path.isEmpty then fc.vbinds.lookup (root, v, k) else none
    pure (bl, root, path ++ [.vfld base.ty v k bound])

partial def compileCall (fc : FCtx) (ty : Ty) (callee : String) (args : List CallArg) :
    CM CE := do
  let some sig := fc.env.sig? callee | throw s!"LeanModel: unknown function `{callee}`"
  let mut ces : Array CE := #[]
  -- `&mut` arguments: root, path, and the (place type, parameter type) to convert back
  let mut muts : Array (String × List Step × Ty × Ty) := #[]
  for (a, prm) in args.zip sig.params do
    match a with
    | .val e | .refTemp e => ces := ces.push (← compileExpr fc e)
    | .ref p | .refMut p =>
      let (pl, root, path) ← compilePlace fc p
      let rootStable := !fc.assigned.contains p.root
      -- an array place passed for a slice parameter is converted (and back, for `&mut`)
      ces := ces.push { lines := pl, term := convTerm p.ty prm.ty (getPath fc.env root path),
                        stable := rootStable }
      if a matches .refMut _ then muts := muts.push (root, path, p.ty, prm.ty)
  let (lines, ts) ← seqCEs ces.toList
  -- inside a generic body, an instance `g<T>` is the generic `g` at named type arguments
  -- (SPEC-v3 §3.8)
  let tyArgs : String :=
    if sig.tparams.isEmpty || sig.name == callee then "" else
    match fc.env.prog.instances.find? (·.1 == callee) with
    | some (_, _, args) =>
      fc.env.namedArgs sig.tparams (args.map (tyStr fc.env))
    | none => ""
  -- a method with type parameters of its own at a concrete type, inside a generic body
  -- (SPEC-v3 §17.11): the impl's generic method itself, so it needs no instance declared
  -- before this definition
  let implDirect : Option String :=
    match traitMethod? fc.env.prog sig.name, fc.env.prog.instances.find? (·.1 == callee) with
    | some (tr, m), some (_, _, h :: rest) =>
      if h.hasTvar || rest.isEmpty then none else
      let gn := s!"{tr}.{m}<{toString h}>"
      match fc.env.prog.generics.find? (·.name == gn) with
      | some gf =>
        if gf.tparams.length != rest.length then none else
        some (fc.env.gname gn ++ fc.env.namedArgs gf.tparams (rest.map (tyStr fc.env)))
      | none => none
    | _, _ => none
  -- a trait method is called through its class (SPEC-v3 §3.8): `Tr.m (This := T)`
  let head := match implDirect, traitMethod? fc.env.prog sig.name with
    | some d, _ => d
    | none, some (tr, m) => s!"{fc.env.tname tr}.{fc.env.mname tr m}" ++ tyArgs
    | none, none => sig.lname ++ tyArgs
  let callTerm := if ts.isEmpty && tyArgs.isEmpty && implDirect.isNone then head
    else if ts.isEmpty then s!"({head})"
    else s!"({head} {" ".intercalate (ts.map (·.term))})"
  -- SPEC-v3 §3.7: a call into the recursive group runs only when the callee's measure on
  -- the arguments is below the caller's; `_hrec` is what `decreasing_by` uses
  let measured := ((fc.env.prog.findFunc? sig.name).map (!·.decreases.isEmpty)).getD true
  let callTerm := if !fc.recGroup.contains sig.name || !measured then callTerm else
    let mts := pick (ts.map (·.term)) sig.measureIdx
    let m := if mts.isEmpty && tyArgs.isEmpty then s!"{sig.lname}.measure"
      else s!"({sig.lname}.measure{tyArgs} {" ".intercalate mts})"
    -- a self-call with the measure's own parameters unchanged always traps (the measure is
    -- equal); written as the trap, since Lean cannot recurse on fixed arguments
    if sig.name == fc.selfName && mts == fc.selfMeasureArgs then "(throw Trap.recMeasure)" else
    s!"(if _hrec : {m} < {fc.selfMeasure} then {callTerm} else throw Trap.recMeasure)"
  let comps := resultTys ty sig.params
  let n := comps.length
  if n == 0 then
    if sig.mayTrap then return { lines := lines ++ [.line callTerm], term := "()" }
    else return { lines, term := "()" }
  if muts.isEmpty && !sig.mayTrap then
    return { lines, term := callTerm, stable := ts.all (·.stable) }
  let t ← fresh
  let bind := if sig.mayTrap then s!"let {t} ← {callTerm}" else s!"let {t} := {callTerm}"
  let base := if ty.isUnit then 0 else 1
  let wb := muts.toList.zipIdx.map fun ((root, path, pty, prmTy), k) =>
    DoS.line s!"{root} := {setPath fc.env root path (convTerm prmTy pty (proj t (base + k) n))}"
  return { lines := lines ++ [.line bind true] ++ wb,
           term := if ty.isUnit then "()" else proj t 0 n }

partial def compileStmt (fc : FCtx) : Stmt → CM (List DoS)
  | .let _ n ty _ init => do
    let c ← compileExpr fc init
    let kw := if fc.assigned.contains n then "let mut" else "let"
    pure (c.lines ++ [.line s!"{kw} {fc.local n} : {tyStr fc.env ty} := {c.term}" true])
  | .assign _ p v => do
    let (pl, root, path) ← compilePlace fc p
    let cv ← compileExpr fc v
    pure (pl ++ cv.lines ++ [.line s!"{root} := {setPath fc.env root path cv.term}"])
  | .forRange _ v w lo hi body => do
    let clo ← compileExpr fc lo
    let chi ← compileExpr fc hi
    let (lines, ts) ← seqCEs [clo, chi]
    let (l, h, _) := pair2 ts
    let bs ← body.mapM (compileStmt { fc with brk := [] })
    pure (lines ++ [.loop (fc.local v) s!"(Range{w.bits}.mk {l} {h})" (bs.foldl (· ++ ·) [])])
  | .while _ c none body => do
    -- an unmeasured loop of a `partial fun` (SPEC-v3 §4.2): Lean's `Loop` (a `partial`
    -- `ForIn`), opaque to proofs like the function itself
    let cc ← compileExpr fc c
    let bs ← body.mapM (compileStmt { fc with brk := [] })
    let head := cc.lines ++ [.ite s!"!({cc.term})" [.line "break" false true] []]
    pure [.loop "_" "Lean.Loop.mk" (head ++ bs.foldl (· ++ ·) [])]
  | .while _ c (some m) body => do
    -- SPEC-v2 §5.3: condition, measure, measure check, body; at most 2^w + 1 iterations
    let w ← widthOf m.ty
    let first ← fresh
    let prev ← fresh
    let cc ← compileExpr fc c
    let cm ← compileExpr fc m
    let cur ← fresh
    let bs ← body.mapM (compileStmt { fc with brk := [] })
    let head := cc.lines ++ [.ite s!"!({cc.term})" [.line "break" false true] []] ++ cm.lines ++
      [.line s!"let {cur} := ({cm.term}).toNat" true,
       .line s!"chkMeasure {first} {cur} {prev}",
       .line s!"{prev} := {cur}", .line s!"{first} := false"]
    pure [.line s!"let mut {first} := true" true, .line s!"let mut {prev} : Nat := 0" true,
          .loop "_" s!"(WhileFuel.mk {2 ^ w.bits + 1})" (head ++ bs.foldl (· ++ ·) [])]
  | .brk _ => pure (fc.brk ++ [.line "break" false true])
  | .ret _ v => do
    let c ← compileExpr fc v
    -- the returned term may read what the pending write-backs change: bind it first
    let (fl, c') ← if fc.pending.isEmpty then pure ([], c) else do
      let t ← fresh
      pure ([DoS.line s!"let {t} := {c.term}" true], { c with term := t })
    pure (c.lines ++ fl ++ fc.pending ++ [.line s!"return {retTuple fc c'.term}" false true])
  | .expr _ e => do
    let c ← compileExpr fc e
    pure c.lines
  | .letTuple _ names init => do
    let c ← compileExpr fc init
    let pats := names.map fun
      | (some n, _) => fc.local n
      | (none, _) => "_"
    pure (c.lines ++ [.line s!"let {tupleTerm pats} := {c.term}" true])
  | .forChunks _ _ idx srcs body => do
    -- places first, then the count comparison; each iteration copies its chunks out of
    -- the sources and writes the `&mut` ones back (also before a `return` in the body)
    let mut lines : List DoS := []
    let mut infos : List (ChunkBind × String × List Step) := []
    let mut counts : List String := []
    for s in srcs do
      let (pl, root, path) ← compilePlace fc s.src
      let cnt ← fresh
      let size := sizeTerm s.src.ty (getPath fc.env root path)
      lines := lines ++ pl ++ [.line s!"let {cnt} := {size} / {s.n}" true]
      infos := infos ++ [(s, root, path)]
      counts := counts ++ [cnt]
    let c0 := counts.headD "0"
    for c in counts.drop 1 do
      lines := lines ++ [.line s!"chkTrue ({c0} == {c})"]
    let i := fc.local idx
    let chunkStep (s : ChunkBind) : Step :=
      .sub s!"({i}.toNat * {s.n})" (toString s.n) (s.src.ty.array?.isSome) (some s.n)
    let binds := infos.map fun (s, root, path) =>
      let kw := if s.mode == .refMut || fc.assigned.contains s.name then "let mut" else "let"
      DoS.line s!"{kw} {fc.local s.name} := {getPath fc.env root (path ++ [chunkStep s])}" true
    let backs := (infos.filter (·.1.mode == .refMut)).map fun (s, root, path) =>
      DoS.line s!"{root} := {setPath fc.env root (path ++ [chunkStep s]) (fc.local s.name)}"
    let fc' := { fc with pending := backs ++ fc.pending, brk := backs }
    let bs ← body.mapM (compileStmt fc')
    let bodyLines := binds ++ bs.foldl (· ++ ·) []
    let bodyLines := if diverges bodyLines then bodyLines else bodyLines ++ backs
    pure (lines ++ [.loop i s!"(Range64.mk 0 (UInt64.ofNat {c0}))" bodyLines])
end

/-! ## Declarations -/

/-- Topological order of `names` given dependencies (`deps n` may mention unknown names,
which are ignored). Errors on a cycle. -/
partial def topoSort (names : List String) (deps : String → List String) (what : String) :
    Except String (List String) := do
  let rec visit (n : String) (path : List String) (done : List String) :
      Except String (List String) := do
    if done.contains n then return done
    if path.contains n then
      let cyc := (path.reverse.dropWhile (· != n)) ++ [n]
      throw s!"LeanModel: recursive {what} `{n}` is not supported (cycle: {" → ".intercalate cyc})"
    let mut d := done
    for m in deps n do
      if names.contains m then d ← visit m (n :: path) d
    return d ++ [n]
  let mut done : List String := []
  for n in names do
    done ← visit n [] done
  return done

/-- The types a value of type `t` needs to be `Inhabited` (an empty `Buf` or slice needs no
element), by the name the model declares them under: an instance `Pair<A, B>` stands for its
generic at its type arguments (`tyStr`). -/
partial def tyValueDeps (env : Env) (t : Ty) : List String :=
  let named (n : String) : List String := match env.prog.findData? n with
    | some { instOf := some (g, as), .. } => g :: as.flatMap (tyValueDeps env)
    | _ => [n]
  match t with
  | .record r => named r
  | .array e _ => tyValueDeps env e
  | .tuple ts => ts.flatMap (tyValueDeps env)
  | .adt "std$Map" [k, v] =>
    if MapGen.wide (MapGen.tyText v) then named (MapGen.wideRec (toString k) (MapGen.tyText v)) else []
  | .adt "std$Set" _ => []
  | .adt n as => (if n == "Option" || n == "Result" then [] else named n) ++ as.flatMap (tyValueDeps env)
  | _ => []

/-- Every type the Lean form of `t` (`tyStr`) mentions: what must be declared before it. -/
partial def tyDeps (env : Env) (t : Ty) : List String :=
  let named (n : String) : List String := match env.prog.findData? n with
    | some { instOf := some (g, as), .. } => g :: as.flatMap (tyDeps env)
    | _ => [n]
  match t with
  | .record r => named r
  | .array e _ | .slice e | .buf e => tyDeps env e
  | .tuple ts => ts.flatMap (tyDeps env)
  | .adt "std$Map" [k, v] =>
    if MapGen.wide (MapGen.tyText v) then named (MapGen.wideRec (toString k) (MapGen.tyText v)) else []
  | .adt "std$Set" _ => []
  | .adt n as => (if n == "Option" || n == "Result" then [] else named n) ++ as.flatMap (tyDeps env)
  | _ => []

/-- The types of a record's fields or of an enum's variants. -/
def dataTys (d : DataDef) : List Ty :=
  (d.fields ++ d.variants.flatMap (·.fields)).map (·.ty)

/-- The types the declaration of `r` mentions. -/
def dataDeps (env : Env) (r : String) : List String :=
  (((env.prog.findData? r).map fun d => (dataTys d).flatMap (tyDeps env)).getD []).eraseDups

/-- The heads `T` whose `Eq` impl proves its laws with `clever_eq_laws` (derived impls of
`Core.Derive.lawfulEq` and the signed integers' impls): the model states and proves
`Eq.lawful<T>` for each (SPEC-v3 §3.4). -/
def eqLawfulHeads (p : Program) : List String :=
  p.laws.filterMap fun l =>
    let pre := "Eq.reflexive<"
    let marked := match l.proof.bind Kernel.leanProofText? with
      | some t => t.trimAscii.toString == "clever_eq_laws"
      | none => false
    if marked && l.name.startsWith pre && l.name.endsWith ">" then
      some (String.ofList ((l.name.toList.drop pre.length).dropLast))
    else none

/-- Lean names for traits, all globals and type parameters. A name in `reserved` (what the
emitted code refers to unqualified) or starting with `_` (the binders of emitted code) gets
the prefix `u_`. -/
def buildNames (p : Program) (moduleName : String) (reserved : List String) : Env := Id.run do
  let globals := p.consts.map (·.name) ++ p.datas.map (·.name) ++ p.funcs.map (·.name) ++
    p.laws.map (·.name) ++ (eqLawfulHeads p).map (s!"Eq.lawful<{·}>")
  let clash (n : String) : Bool := reserved.contains n || n.startsWith "_"
  let mut used : List String := reserved ++ [moduleName] ++ p.traits.map (·.1)
  let mut tn : List (String × String) := []
  for (tr, _) in p.traits do
    if clash tr then
      let l := freshName used ("u_" ++ tr)
      used := l :: used
      tn := tn ++ [(tr, quoteIdent l)]
    else tn := tn ++ [(tr, quoteIdent tr)]
  let mut gn : List (String × String) := []
  let traitMethod (g : String) : Bool :=
    p.traits.any fun (tr, ms) => ms.any fun (m, _) => g == s!"{tr}.{m}"
  -- `X` of a dotted name: a trait's class, or an instance of the program
  let head (x : String) : String :=
    (tn.lookup x).getD (quoteIdent (if clash x then "u_" ++ x else x))
  for g in globals do
    -- SPEC-v3 §3.8: a trait method is its class's field `Tr.m`; its default body (a generic
    -- definition) is `Tr.m_default`
    if traitMethod g then
      match g.splitOn "." with
      | [x, d] => gn := gn ++ [(g, s!"{head x}.{quoteIdent (d ++ "_default")}")]
      | _ => pure ()
      continue
    match (if g.contains '<' then [g] else g.splitOn ".") with
    | [x, d] =>
      -- `X.d`, a member of instance `X` (v2 §3.3): declared as `X.d`, so that inside it the
      -- namespace `X` is open and proof text can name the instance's members unqualified
      let base := if clash d || d == x then "u_" ++ d else d
      let l := freshName used s!"{x}.{base}"
      used := l :: used
      let comp := (l.drop (x.length + 1)).toString
      gn := gn ++ [(g, s!"{head x}.{quoteIdent comp}")]
    | _ =>
      let g' := if g.contains '<' then instLeanBase g else g
      let base := if used.contains g' || g'.startsWith "_" then "u_" ++ g' else g'
      let l := freshName used base
      used := l :: used
      gn := gn ++ [(g, quoteIdent l)]
  let gnames := gn
  let heads := ((gn.map (leanHead ·.2)) ++ tn.map (leanHead ·.2)).eraseDups
  -- a type parameter named like a global of the program or a name of the model
  let tps := ("This" :: p.funcs.flatMap (·.tparams) ++ p.datas.flatMap (·.tparams)).eraseDups
  let mut tv : List (String × String) := []
  let mut tvUsed := used ++ heads ++ tps
  for x in tps do
    if clash x || heads.contains x || used.contains x then
      let l := freshName tvUsed ("T_" ++ x)
      tvUsed := l :: tvUsed
      tv := tv ++ [(x, quoteIdent l)]
    else tv := tv ++ [(x, quoteIdent x)]
  return { prog := p, gnames, fnames := [], sigs := [], reserved, tnames := tn, tvnames := tv
           heads, module := quoteIdent moduleName }

/-- Lean names of record fields and trait methods (class fields). A field is in scope in the
types of the fields after it, so one named like something those types mention is renamed. -/
def buildFields (env : Env) : Env := Id.run do
  let p := env.prog
  let mut fn : List ((String × String) × String) := []
  for d in p.datas do
    let toks := d.fields.flatMap fun f => identTokens (tyStr env f.ty)
    -- what the byte codecs of a plain record (`R.clvDecode`) mention
    let codec := ["Array", "UInt8", "Nat", "Vector", "default", "loadLe16", "loadLe32", "loadLe64", "leBytes",
      "clvDecode", "clvEncode"]
    let mut fused : List String := reservedFields ++ toks ++ codec
    for f in d.fields do
      let l := freshName fused
        (if fused.contains f.name || f.name.startsWith "_sizeOf" then "f_" ++ f.name else f.name)
      fused := l :: fused
      fn := fn ++ [((d.name, f.name), quoteIdent l)]
  let mut mn : List ((String × String) × String) := []
  for (tr, ms) in p.traits do
    let toks := ["Except", "Trap", "Type", "Inhabited", "Unit"] ++ ms.flatMap fun (m, _) =>
      match p.funcs.find? (·.name == s!"{tr}.{m}") with
      | some g => (g.ret :: g.params.map (·.ty)).flatMap (fun t => identTokens (tyStr env t)) ++
          g.tparams.flatMap fun t => env.tv t :: (((g.bounds.lookup t).getD []).filter (· != "Share")).map env.tname
      | none => []
    -- a default method is declared as `Tr.m_default`, where the namespace `Tr` is open: a field
    -- may not be spelled like a name its body mentions
    let hasDefault := ms.any fun (m, _) =>
      (p.funcs.find? (·.name == s!"{tr}.{m}")).any (·.body.isSome)
    let open_ := if hasDefault then env.reserved.filter (!suffixName ·) else []
    let mut fused : List String := reservedFields ++ toks ++ open_
    for (m, _) in ms do
      let l := freshName fused (if fused.contains m then "f_" ++ m else m)
      fused := l :: fused
      mn := mn ++ [((tr, m), quoteIdent l)]
  return { env with fnames := fn, mnames := mn }

/-- Lean names for a function's locals (parameters, `let`s, `for` variables). -/
def localNames (env : Env) (names : List String) : List (String × String) := Id.run do
  let mut used : List String := env.reserved ++ env.gnames.map (·.2) ++ env.gnames.map (·.1) ++
    env.heads ++ env.tvnames.map (·.2) ++
    -- in `let (some, y) := ..` these are patterns, not names
    ["some", "none", "rfl"]
  let mut out : List (String × String) := []
  for n in names do
    if (out.lookup n).isSome then continue
    let base := if n.startsWith "_" || used.contains n then "l_" ++ n else n
    let l := freshName used base
    used := l :: used
    out := out ++ [(n, quoteIdent l)]
  return out

def binderStr (env : Env) (locals : List (String × String)) (ps : List Param) : String :=
  " ".intercalate (ps.map fun p =>
    s!"({(locals.lookup p.name).getD (quoteIdent p.name)} : {tyStr env p.ty})")

def docSig (f : Func) : String :=
  let ps := ", ".intercalate (f.params.map fun p => s!"{p.name}: {p.mode.toString}{p.ty}")
  let kw := if f.isExtern then "extern fun" else if f.isExport then "export fun" else "fun"
  let tps := if f.tparams.isEmpty then "" else s!" <{", ".intercalate f.tparams}>"
  s!"{kw}{tps} {f.name}({ps}): {f.ret}"

def renderBody (ind : String) (lines : List DoS) : String :=
  "\n".intercalate (renderSeq ind lines)

/-- Render a pure (`Id`) `do` sequence as a plain Lean term when it only uses immutable
`let`s, `if`s and `return`s (no loops, no mutation): `return v` / the final `pure v` become
`v`, and the code after an `if` with a returning branch moves into the other branch. Plain
terms keep `simp [f]` proofs free of `Id.run`. `none` if the sequence needs `do`. -/
partial def toPureTerm (ind : String) : List DoS → Option (List String)
  | [] => none
  | [.line t _ true] => if t.startsWith "return " then some [ind ++ (t.drop 7).toString] else none
  | [.line t false false] =>
    if t.startsWith "pure " then some [ind ++ (t.drop 5).toString] else none
  | .line t true false :: rest =>
    if t.startsWith "let " && !t.startsWith "let mut " then
      (toPureTerm ind rest).map ([ind ++ t] ++ ·)
    else none
  | .ite c th el :: rest => do
    let (th', el') ←
      if diverges th then some (th, el ++ rest)
      else if diverges el then some (th ++ rest, el)
      else none
    let a ← toPureTerm (ind ++ "  ") th'
    let b ← toPureTerm (ind ++ "  ") el'
    some ([ind ++ s!"if {c} then"] ++ a ++ [ind ++ "else"] ++ b)
  | _ => none

/-- Emit one function (without its termination clauses). -/
def emitFuncBody (env : Env) (f : Func) (helper : Bool := false) : Except String String := do
  let some sig := env.sig? f.name | throw s!"LeanModel: internal error ({f.name})"
  let env := env.scoped sig.lname helper
  let comps := resultTys f.ret f.params
  let resTy := tupleTy env comps
  let monTy := if sig.mayTrap then s!"Except Trap {resTy}" else resTy
  let doc := s!"/-- Clever: `{docSig f}` -/\n"
  match f.body with
  | none =>
    let s := f.requires.foldl (fun s r => sumExpr s r.clause) {}
    let locals := localNames env (f.params.map (·.name) ++ s.binders)
    let bs := binderStr env locals f.params
    let bs := if bs.isEmpty then "" else " " ++ bs
    if f.requires.isEmpty then
      return doc ++ s!"opaque {sig.lname}{bs} : {monTy} := .error .unreachable\n"
    -- an extern with `requires`: the clauses are checked, then the (uninterpreted) host runs
    let fc : FCtx := { env, locals, assigned := s.assigned, mutParams := [], retTy := f.ret }
    let act : CM (List DoS) := do
      let mut req : List DoS := []
      for r in f.requires do
        let c ← compileExpr fc r.clause
        req := req ++ c.lines ++ [.line s!"{if r.boundary then "chkBnd" else "chkReq"} {c.term}"]
      pure req
    let (req, _) ← act.run 0
    let args := " ".intercalate (f.params.map fun p => (locals.lookup p.name).getD p.name)
    return doc ++ s!"opaque {sig.lname}.host{bs} : {monTy} := .error .unreachable\n" ++
      s!"def {sig.lname}{bs} : {monTy} := do\n" ++
      renderBody "  " (req ++ [.line s!"{sig.lname}.host {args}"]) ++ "\n"
  | some body =>
    let s := f.requires.foldl (fun s r => sumExpr s r.clause) (sumExpr {} body)
    let locals := localNames env (f.params.map (·.name) ++ s.binders)
    let selfArgs := " ".intercalate (pick (f.params.map fun p => (locals.lookup p.name).getD p.name) (measureIdxOf f))
    let selfTy := env.namedArgs f.tparams (f.tparams.map env.tv)
    let selfMeasure := if selfArgs.isEmpty && selfTy.isEmpty then s!"{sig.lname}.measure"
      else s!"({sig.lname}.measure{selfTy} {selfArgs})"
    let fc : FCtx := { env, locals, assigned := s.assigned,
                       mutParams := f.params.filter (·.mode == .refMut), retTy := f.ret,
                       recGroup := f.recGroup, selfMeasure, selfName := f.name,
                       selfMeasureArgs := pick (f.params.map fun p => (locals.lookup p.name).getD p.name) (measureIdxOf f) }
    -- the `requires` clauses first, in order: a false one traps `contract` (v1 §6.3)
    let act : CM CE := do
      let mut req : List DoS := []
      for r in f.requires do
        let c ← compileExpr fc r.clause
        req := req ++ c.lines ++ [.line s!"{if r.boundary then "chkBnd" else "chkReq"} {c.term}"]
      let ce ← compileExpr fc body
      pure { ce with lines := req ++ ce.lines }
    let (ce, _) ← act.run 0
    let ce := { ce with lines := cutDead ce.lines }
    let bs := binderStr env locals f.params
    -- a generic definition (SPEC-v3 §3.8): its type parameters, each `Inhabited`
    let bs := if f.tparams.isEmpty then bs else (tparamBinders env f.tparams f.bounds (env.plainFns.contains f.name) ++ " " ++ bs).trimRight
    -- the program fragment (SPEC-v3 §4.2) is a `partial def`: executable, opaque to proofs
    let kw := if f.isPartial then "partial def" else "def"
    let header := s!"{kw} {sig.lname}{if bs.isEmpty then "" else " " ++ bs} : {monTy} :="
    let prologue := f.params.filter (s.assigned.contains ·.name) |>.map fun p =>
      DoS.line s!"let mut {fc.local p.name} := {fc.local p.name}" true
    if ce.lines.isEmpty && prologue.isEmpty && !sig.mayTrap then
      return doc ++ header ++ "\n  " ++ retTuple fc ce.term ++ "\n"
    -- peephole: `…; let t ← act; pure t` ⇒ `…; act` (and a lone action needs no `do`)
    let bindPfx := s!"let {ce.term} ← "
    let tailBind? : Option (List DoS × String) :=
      if !sig.mayTrap || !prologue.isEmpty || !fc.mutParams.isEmpty || f.ret.isUnit then none
      else match ce.lines.getLast? with
        | some (.line t true false) =>
          if t.startsWith bindPfx then some (ce.lines.dropLast, (t.drop bindPfx.length).toString)
          else none
        | _ => none
    if let some (pre, act) := tailBind? then
      if pre.isEmpty then return doc ++ header ++ "\n  " ++ act ++ "\n"
      return doc ++ header ++ " do\n" ++ renderBody "  " (pre ++ [.line act]) ++ "\n"
    let final := if diverges ce.lines then [] else [DoS.line s!"pure {retTuple fc ce.term}"]
    if !sig.mayTrap then
      if let some t := toPureTerm "  " (prologue ++ ce.lines ++ final) then
        return doc ++ header ++ "\n" ++ "\n".intercalate t ++ "\n"
    let opener := if sig.mayTrap then "do" else "Id.run do"
    return doc ++ header ++ " " ++ opener ++ "\n" ++
      renderBody "  " (prologue ++ ce.lines ++ final) ++ "\n"

/-- SPEC-v3 §3.7: `f.measure params : Nat`, the lexicographic `decreases (m1, .., mk)`
of a recursive function as one number, `m1 * 2^(w2+..+wk) + .. + mk` (each component is
below `2^wi`, so the numeric order is the lexicographic one). A measure cannot trap
(`Recursion.measureProblem`), so it is a plain term. -/
def emitMeasure (env : Env) (f : Func) : Except String String := do
  let some sig := env.sig? f.name | throw s!"LeanModel: internal error ({f.name})"
  let env := env.scoped sig.lname (helper := true)
  let s := f.decreases.foldl (fun s m => sumExpr s m) {}
  let locals := localNames env (f.params.map (·.name) ++ s.binders)
  let fc : FCtx := { env, locals, assigned := [], mutParams := [], retTy := f.ret }
  let comps ← f.decreases.mapM fun m => do
    let (c, _) ← (compileExpr fc m).run 0
    let some t := letsTerm? c.lines c.term
      | throw s!"LeanModel: the measure of `{f.name}` is not a pure term"
    pure (t, (m.ty.width?.map (·.bits)).getD 64)
  let rec weigh : List (String × Nat) → List String
    | [] => []
    | (t, _) :: rest =>
      let sh := rest.foldl (fun a (_, w) => a + w) 0
      (if sh == 0 then s!"({t}).toNat" else s!"({t}).toNat * 2 ^ {sh}") :: weigh rest
  let body := if comps.isEmpty then "0" else " + ".intercalate (weigh comps)
  let bs := binderStr env locals (pick f.params (measureIdxOf f))
  let bs := if f.tparams.isEmpty then bs else (tparamBinders env f.tparams f.bounds (env.plainFns.contains f.name) ++ " " ++ bs).trimRight
  pure s!"/-- The `decreases` measure of `{f.name}` (SPEC-v3 §3.7). -/\n\
    def {sig.lname}.measure{if bs.isEmpty then "" else " " ++ bs} : Nat :=\n  {body}\n"

/-- Emit one function; a recursive one ends with its termination proof (SPEC-v3 §3.7):
`termination_by` its measure, `decreasing_by` the `_hrec` hypothesis of each guarded call. -/
def emitFunc (env : Env) (f : Func) (helper : Bool := false) : Except String String := do
  -- loop invariants (SPEC-v3 §9.7) are erased: a comment, the Clever kernel proves them
  let invs := String.join (f.loopInvs.map fun li =>
    let t := (li.text.replace "\n" " ").replace "-/" "- /"
    s!"-- Clever loop invariant (loop at {li.pos.line}:{li.pos.col}, erased; proven by the Clever kernel, SPEC-v3 §9.7): {t}\n")
  let body := invs ++ (← emitFuncBody env f helper)
  if f.recGroup.isEmpty || f.body.isNone then return body
  -- every recursive call may have become the trap (fixed arguments): not recursive in Lean
  if (body.splitOn "_hrec :").length ≤ 1 then return body
  let some sig := env.sig? f.name | throw s!"LeanModel: internal error ({f.name})"
  let s := f.requires.foldl (fun s r => sumExpr s r.clause) ((f.body.map (sumExpr {})).getD {})
  let locals := localNames env (f.params.map (·.name) ++ s.binders)
  let args := " ".intercalate (pick (f.params.map fun p => (locals.lookup p.name).getD p.name) (measureIdxOf f))
  let tyArgs := env.namedArgs f.tparams (f.tparams.map env.tv)
  pure (body ++ s!"termination_by {sig.lname}.measure{tyArgs}{if args.isEmpty then "" else " " ++ args}\n" ++
    "decreasing_by all_goals assumption\n")

/-- SPEC-v3 §8.1 opacity (§8.9): a function of another package, sealed. Its definition is
emitted as `f.impl`, and `f` itself is a constant of the same type chosen by
`Classical.choose`, so no tactic can see the body (the kernel has no definition to unfold),
while `#eval` and `#guard` run `f.impl` (`@[implemented_by]`), so the model still computes
what the program computes. -/
def sealFunc (env : Env) (f : Func) : Except String String := do
  let text ← emitFunc env f (helper := true)
  let some sig := env.sig? f.name | throw s!"LeanModel: internal error ({f.name})"
  let impl := sig.lname ++ ".impl"
  match text.splitOn s!"def {sig.lname} " with
  | [pre, post] =>
    pure (pre ++ s!"def {impl} " ++ post ++
      s!"/-- Clever: `{f.name}` of another package, opaque to this program's proofs. -/\n" ++
      s!"@[implemented_by {impl}]\nnoncomputable def {sig.lname} : type_of% {impl} :=\n" ++
      s!"  Classical.choose (⟨{impl}, True.intro⟩ : ∃ _g : type_of% {impl}, True)\n")
  | _ => throw s!"LeanModel: cannot seal `{f.name}` (SPEC-v3 §8.1)"

/-- Re-indent captured proof text: the first line is already trimmed; continuation lines keep
their indentation relative to the least-indented one. -/
def proofLines (text : String) : List String :=
  let ls := text.splitOn "\n"
  let blank (l : String) := l.toList.all (·.isWhitespace)
  let indentOf (l : String) := (l.toList.takeWhile (fun c => c == ' ' || c == '\t')).length
  let trimR (cs : List Char) := String.ofList (cs.reverse.dropWhile (·.isWhitespace)).reverse
  match ls with
  | [] => ["sorry"]
  | first :: rest =>
    let m := rest.foldl (fun m l => if blank l then m else min m (indentOf l)) 1000000
    let out := trimR (first.toList.dropWhile (·.isWhitespace)) ::
      rest.map fun l => if blank l then "" else trimR (l.toList.drop m)
    let out := (out.reverse.dropWhile (· == "")).reverse
    if out.all (· == "") then ["sorry"] else out

/-- A law is unproved when it has no proof text (or only whitespace). -/
def lawUnproved (l : Law) : Bool :=
  match l.proof with
  | none => true
  | some t => t.toList.all (·.isWhitespace) || (Kernel.leanProofText? t).isNone

/-- A proof text that is a Clever script (checked by Clever's kernel, SPEC-v3 §9.3). -/
def proofIsKernel (proof : Option String) : Bool :=
  match Kernel.route proof with
  | .ok (.clever _) => true
  | _ => false

/-- The Lean text of a `proof by lean: …` (SPEC-v3 §9.3): the prefix removed. A Clever proof
(any other text) is checked by Clever's kernel, not by Lean; the model states it unproved. -/
def leanText (t : String) : String := (Kernel.leanProofText? t).getD t

/-- One law of the emitted model (SPEC-v1 §11.4). The file lists every statement
(`def L.stmt : Prop`) before any proof text, and only then the theorems
`theorem L : L.stmt := by unfold L.stmt; <proof text>`, so that free-form proof text cannot
change what is being proven. -/
structure LawPart where
  /-- Clever name: the law's name, or `f.ensures.k`. -/
  name     : String
  /-- Lean name of the theorem. -/
  lean     : String
  /-- `law` or `ensures`. -/
  kind     : String
  /-- The function of an `ensures` law, and the clause's index. -/
  function : Option String := none
  index    : Nat := 0
  /-- `def L.stmt : Prop := ...` (with its doc comment). -/
  stmt     : String
  /-- The proof lines after `unfold L.stmt` (`sorry` if unproved). -/
  proof    : List String
  unproved : Bool
  /-- Declarations that go with the statements (`L.check`). -/
  extra    : String := ""
  /-- For an `ensures` law: its binders, the result's binder and type, and the claim
  (`def L.stmt : Prop := ∀ bs (r : T), f args = .ok r → claim`), which a satisfiable
  extern contract reuses (SPEC-v3 §4.7). -/
  binders  : String := ""
  resName  : String := ""
  resTy    : String := ""
  claim    : String := ""
  /-- Printed at the marker `-- clever:law <lean>` inside the declarations rather than with
  the other laws: the existence proof of an extern contract, which the extern's model
  needs (SPEC-v3 §4.7). -/
  early    : Bool := false
  /-- Proven by a Clever script (SPEC-v3 §9.3): stated as the axiom `kernel.L`, which
  `clever prove` discharges with Clever's kernel; Lean proofs may use it as a lemma. -/
  kernel   : Bool := false
  /-- Lean names of the functions and constants the statement reaches (its calls, followed
  through bodies and `requires`), and of the statement's universally bound parameters, in
  order: what `clever prove --via lean` unfolds and introduces (SPEC-v3 §9.3 K4). -/
  unfold   : List String := []
  params   : List String := []
  deriving Inhabited

/-- Lean names of the functions and constants reachable from `es` (`LawPart.unfold`). -/
def reachNames (env : Env) (es : List Expr) (roots : List String := []) : List String :=
  let fs := env.prog.reach (roots ++ es.flatMap Expr.callees)
  let cs := env.prog.constsOf es fs
  (fs.filterMap fun n => (env.sig? n).map (·.lname)) ++ cs.map env.gname

/-- The theorem of a law: after all statements. -/
def LawPart.theorem (l : LawPart) : String :=
  if l.kernel then
    s!"/-- Proven by Clever's kernel (SPEC-v3 §9.3): `clever prove` checks it there; a Lean proof that uses it\n" ++
    s!"depends on the axiom `kernel.{l.lean}`, which `clever prove` accepts only when the kernel proved the law. -/\n" ++
    s!"axiom kernel.{l.lean} : {l.lean}.stmt\ntheorem {l.lean} : {l.lean}.stmt := kernel.{l.lean}\n"
  else
  -- A Lean proof text may start with `set_option maxHeartbeats N in` (a whole-algorithm proof
  -- needs more than the default budget). Inside a tactic block that option has no effect on
  -- the declaration's budget, so it is moved in front of the theorem.
  let (pre, proof) := match l.proof.dropWhile (·.all (·.isWhitespace)) with
    | first :: rest =>
      match (first.splitOn " ").filter (· != "") with
      | ["set_option", "maxHeartbeats", n, "in"] =>
        if !l.unproved && n.toNat?.isSome then (s!"set_option maxHeartbeats {n} in\n", rest)
        else ("", l.proof)
      | _ => ("", l.proof)
    | [] => ("", l.proof)
  let body := if l.unproved then ["sorry"] else ("unfold " ++ l.lean ++ ".stmt") :: proof
  s!"{pre}theorem {l.lean} : {l.lean}.stmt := by\n{"\n".intercalate (body.map ("  " ++ ·))}\n"

/-- Emit one law: statement, proof and `.check`. -/
def emitLaw (env : Env) (l : Law) : Except String LawPart := do
  let s := sumExpr {} l.claim
  let lname := env.gname l.name
  let outer := env
  let env := env.scoped lname (helper := true)
  let locals := localNames env (l.params.map (·.name) ++ s.binders)
  let fc : FCtx := { env, locals, assigned := s.assigned, mutParams := [], retTy := .bool }
  let (ce, _) ← (compileExpr fc l.claim).run 0
  let traps := s.traps || s.calls.any fun c => (env.sig? c).map (·.mayTrap) |>.getD true
  let bs := binderStr env locals l.params
  let bs := if bs.isEmpty then "" else " " ++ bs
  let body (ind : String) := renderBody ind (ce.lines ++ [.line s!"pure {ce.term}"])
  let stmt :=
    if traps then s!"\n    (show Except Trap Bool from do\n{body "      "}) = Except.ok true"
    else if ce.lines.isEmpty then s!" {ce.term} = true"
    else match toPureTerm "      " (ce.lines ++ [.line s!"pure {ce.term}"]) with
      | some t => s!"\n    (\n{"\n".intercalate t}) = true"
      | none => s!"\n    (Id.run do\n{body "      "}) = true"
  let unproved := lawUnproved l
  let proof := match l.proof with
    | some t => if unproved then ["sorry"] else proofLines (leanText t)
    | none => ["sorry"]
  -- `Core.Law` is `∀ params, claim = true`: the binders are part of the statement, so proof
  -- text written for that shape (`intro x; simp`) works after `unfold L.stmt`.
  let allBs := if l.params.isEmpty then "" else s!" ∀{bs},"
  let stmtDef := s!"/-- Clever law `{l.name}`{if unproved then " (unproved)" else ""}. -/\n" ++
    s!"def {lname}.stmt : Prop :={allBs}{stmt}\n"
  let checkBody :=
    if traps then
      s!"  match (show Except Trap Bool from do\n{body "      "}) with\n  | .ok b => b\n  | .error _ => false"
    else if ce.lines.isEmpty then s!"  {ce.term}"
    else match toPureTerm "    " (ce.lines ++ [.line s!"pure {ce.term}"]) with
      | some t => "\n".intercalate t
      | none => s!"  Id.run do\n{body "    "}"
  let kernel := proofIsKernel l.proof
  let check := s!"/-- Evaluate the claim of law `{l.name}` (`false` if it traps). -/\n" ++
    s!"def {lname}.check{bs} : Bool :=\n{checkBody}\n"
  return { name := l.name, lean := lname, kind := "law", stmt := stmtDef, proof, unproved,
           extra := check, kernel, unfold := reachNames outer [l.claim],
           params := l.params.map fun q => (locals.lookup q.name).getD (quoteIdent q.name) }

/-- Lean name of the theorem for the `k`-th `ensures` clause of `f` (the law
`f.ensures.k`; a numeral is not a Lean name component). -/
def ensuresLean (env : Env) (f : String) (k : Nat) : String :=
  s!"{env.gname f}.ensures_{k}"

/-- Lean name of the guarded axiom of the `k`-th `ensures` of extern `f` (SPEC-v3 §4.7). -/
def externAxiomLean (env : Env) (f : String) (k : Nat) : String :=
  s!"«extern».{env.gname f}.ensures_{k}"

def ensuresUnproved (e : Ensures) : Bool :=
  match e.proof with
  | none => true
  | some t => t.toList.all (·.isWhitespace) || (Kernel.leanProofText? t).isNone

/-- The law of the `k`-th `ensures` clause of `f` (v1 §6.2, §6.3): for all arguments, if the
call returns, the clause is true of the arguments, the result and the final values of the
`&mut` parameters. Returns the text and whether it is unproved. -/
def emitEnsures (env : Env) (f : Func) (k : Nat) (e : Ensures) : Except String LawPart := do
  let some sig := env.sig? f.name | throw s!"LeanModel: internal error ({f.name})"
  let outer := env
  let env := env.scoped sig.lname (helper := true)
  let s := sumExpr {} e.claim
  let comps := resultTys f.ret f.params
  let n := comps.length
  let base := if f.ret.isUnit then 0 else 1
  let names := localNames env (f.params.map (·.name) ++ s.binders ++ ["_r"])
  let binder (p : String) := (names.lookup p).getD (quoteIdent p)
  let fn := ((env.sig? f.name).getD sig).lname
  let call := if f.params.isEmpty then fn
    else s!"({fn} {" ".intercalate (f.params.map (binder ·.name))})"
  -- the value of the call: a bound `r` when the function can trap, the call itself otherwise
  let r := if sig.mayTrap then binder "_r" else call
  let muts := f.params.filter (·.mode == .refMut)
  let resTerm := proj r 0 n
  let locals : List (String × String) :=
    (f.params.map fun p =>
      match muts.findIdx? (·.name == p.name) with
      | some j => (p.name, proj r (base + j) n)
      | none => (p.name, binder p.name)) ++
    muts.map (fun p => (s!"old.{p.name}", binder p.name)) ++
    (match f.ret with
      | .tuple ts => (List.range ts.length).map fun j =>
          (s!"result.{j}", proj (if n ≤ 1 then resTerm else s!"({resTerm})") j ts.length)
      | _ => [("result", resTerm)]) ++
    names.filter (fun (x, _) => s.binders.contains x)
  let fc : FCtx := { env, locals, assigned := s.assigned, mutParams := [], retTy := .bool }
  let (ce, _) ← (compileExpr fc e.claim).run 0
  let traps := s.traps || s.calls.any fun c => (env.sig? c).map (·.mayTrap) |>.getD true
  let body (ind : String) := renderBody ind (ce.lines ++ [.line s!"pure {ce.term}"])
  let claim :=
    if traps then s!"\n    (show Except Trap Bool from do\n{body "      "}) = Except.ok true"
    else if ce.lines.isEmpty then s!" {ce.term} = true"
    else match toPureTerm "      " (ce.lines ++ [.line s!"pure {ce.term}"]) with
      | some t => s!"\n    (\n{"\n".intercalate t}) = true"
      | none => s!"\n    (Id.run do\n{body "      "}) = true"
  let bs := binderStr env names f.params
  let resTy := tupleTy env comps
  let allBs :=
    if sig.mayTrap then
      s!" ∀{if bs.isEmpty then "" else " " ++ bs} ({binder "_r"} : {resTy}), {call} = .ok {binder "_r"} →"
    else if f.params.isEmpty then "" else s!" ∀ {bs},"
  let unproved := ensuresUnproved e
  let proof := match e.proof with
    | some t => if unproved then ["sorry"] else proofLines (leanText t)
    | none => ["sorry"]
  let lean := ensuresLean env f.name k
  let stmtDef := s!"/-- Clever law `{ensuresName f.name k}`: `{f.name}` ensures `{e.text}`" ++
    s!"{if unproved then " (unproved)" else ""}. -/\n" ++
    s!"def {lean}.stmt : Prop :={allBs}{claim}\n"
  return { name := ensuresName f.name k, lean, kind := "ensures", function := some f.name,
           index := k, stmt := stmtDef, proof, unproved, kernel := proofIsKernel e.proof,
           binders := bs, resName := binder "_r", resTy, claim,
           unfold := reachNames outer [e.claim] [f.name],
           params := f.params.map (binder ·.name) ++ (if sig.mayTrap then [binder "_r"] else []) }

/-- Lean names of the satisfiable contract of extern `f` (SPEC-v3 §4.7). -/
def existsLean (env : Env) (f : String) : String := s!"{env.gname f}.satisfiable"

/-- The model of a `pure extern` whose `ensures` clauses carry `exists by` (SPEC-v3 §4.7):
no axiom. `f.pre` runs the `requires` checks and `f.post` is the conjunction of the clauses.
The law `f.satisfiable` (the user's proof) says that a result meeting them exists whenever
the checks pass. The foreign function is the opaque `f.host`: it traps, or returns a result
together with the proof that it meets the clauses when the checks passed (the opaque needs
no instance: its default is a trap). `f` checks, then calls the host. The clauses
`extern.f.ensures_k` are theorems, printed in place of the axioms; their proofs mention
`f.satisfiable`, so a law that rests on them is proven only when the existence proof is,
and a vacuous contract (one no result meets) cannot be proven satisfiable. -/
def emitExternExists (env : Env) (f : Func) : Except String (String × LawPart × List String) := do
  let some sig := env.sig? f.name | throw s!"LeanModel: internal error ({f.name})"
  let some txt := f.existsProof | throw s!"LeanModel: internal error ({f.name})"
  if f.ensures.isEmpty then throw s!"extern fun {f.name}: `exists by` needs `ensures` clauses"
  let parts ← f.ensures.zipIdx.mapM fun (e, k) => emitEnsures env f k e
  let env := env.scoped sig.lname (helper := true)
  let s := f.requires.foldl (fun s r => sumExpr s r.clause) {}
  let locals := localNames env (f.params.map (·.name) ++ s.binders)
  let bs := binderStr env locals f.params
  let bs' := if bs.isEmpty then "" else " " ++ bs
  let args := " ".intercalate (f.params.map fun p => (locals.lookup p.name).getD p.name)
  let app (n : String) := if args.isEmpty then n else s!"({n} {args})"
  let resTy := tupleTy env (resultTys f.ret f.params)
  let ln := sig.lname
  let fc : FCtx := { env, locals, assigned := s.assigned, mutParams := [], retTy := f.ret }
  let act : CM (List DoS) := do
    let mut req : List DoS := []
    for r in f.requires do
      let c ← compileExpr fc r.clause
      req := req ++ c.lines ++ [.line s!"chkReq {c.term}"]
    pure req
  let (req, _) ← act.run 0
  let nl := "\n"
  let pre := s!"/-- The `requires` checks of extern `{f.name}`. -/{nl}" ++
    s!"def {ln}.pre{bs'} : Except Trap Unit := do{nl}" ++
    renderBody "  " (req ++ [.line "pure ()"]) ++ nl
  let posts := parts.zipIdx.map fun (l, k) =>
    let pbs := if l.binders.isEmpty then "" else " " ++ l.binders
    s!"def {ln}.post_{k}{pbs} ({l.resName} : {l.resTy}) : Prop :={l.claim}{nl}"
  let conj := " ∧ ".intercalate ((List.range parts.length).map fun k =>
    if args.isEmpty then s!"{ln}.post_{k} _r" else s!"{ln}.post_{k} {args} _r")
  let post := s!"/-- The `ensures` clauses of extern `{f.name}`. -/{nl}" ++ String.join posts ++
    s!"def {ln}.post{bs'} (_r : {resTy}) : Prop := {conj}{nl}"
  let lean := existsLean env f.name
  let allBs := if bs.isEmpty then "" else s!" ∀ {bs},"
  let law : LawPart :=
    { name := s!"{f.name}.exists", lean, kind := "exists", function := some f.name,
      stmt := s!"/-- Clever: the `ensures` of extern `{f.name}` are satisfiable. -/{nl}" ++
        s!"def {lean}.stmt : Prop :={allBs} {app s!"{ln}.pre"} = .ok () → ∃ (_r : {resTy}), {app s!"{ln}.post"} _r{nl}",
      proof := proofLines txt, unproved := txt.toList.all (·.isWhitespace), early := true }
  let sub := "{_r : " ++ resTy ++ " // " ++ app s!"{ln}.pre" ++ " = .ok () → " ++ app s!"{ln}.post" ++ " _r}"
  let host := s!"/-- The foreign function: it traps, or returns a result that meets the clauses when{nl}" ++
    s!"the checks passed. -/{nl}opaque {ln}.host{bs'} : Except Trap {sub} := .error .unreachable{nl}"
  let def_ := s!"/-- Clever: `{docSig f}` (SPEC-v3 §4.7: a satisfiable contract, no axiom) -/{nl}" ++
    s!"def {ln}{bs'} : Except Trap {resTy} := do{nl}  {app s!"{ln}.pre"}{nl}" ++
    s!"  let _v ← {app s!"{ln}.host"}{nl}  pure _v.1{nl}"
  -- the clauses as theorems
  let names := (List.range f.params.length).map fun k => s!"_a{k}"
  let iargs := " ".intercalate names
  let iapp (n : String) := if names.isEmpty then n else s!"({n} {iargs})"
  let n := parts.length
  let thms := parts.zipIdx.map fun (l, k) =>
    let pr := if n == 1 then "" else if k + 1 == n then String.join (List.replicate k ".2")
      else String.join (List.replicate k ".2") ++ ".1"
    s!"/-- `{f.name}` meets `ensures {(f.ensures.getD k default).text}`: proven from `{lean}` (SPEC-v3 §4.7). -/{nl}" ++
    s!"theorem {externAxiomLean env f.name k} : {l.lean}.stmt := by{nl}" ++
    s!"  have _sat := @{lean}{nl}" ++
    s!"  unfold {l.lean}.stmt{nl}" ++
    s!"  intro {iargs}{if names.isEmpty then "" else " "}_r _h{nl}" ++
    s!"  unfold {ln} at _h{nl}" ++
    s!"  cases _hq : {iapp s!"{ln}.pre"} with{nl}" ++
    s!"  | error e => simp [_hq, bind, Except.bind] at _h{nl}" ++
    s!"  | ok _u =>{nl}" ++
    s!"    cases _u{nl}" ++
    s!"    cases _hh : {iapp s!"{ln}.host"} with{nl}" ++
    s!"    | error e => simp [_hq, _hh, bind, Except.bind] at _h{nl}" ++
    s!"    | ok _v =>{nl}" ++
    s!"      simp [_hq, _hh, bind, Except.bind, pure, Except.pure] at _h{nl}" ++
    s!"      subst _h{nl}" ++
    s!"      exact (_v.2 _hq){pr}{nl}"
  let stmts := parts.map fun l =>
    (l.stmt.replace "Clever law" "Clever extern contract").replace " (unproved)" ""
  pure (pre ++ nl ++ post ++ nl ++ s!"-- clever:law {lean}{nl}{nl}" ++ host ++ nl ++ def_,
    law, stmts.zip thms |>.map fun (a, b) => a ++ b)

/-- `f.run`: render a call like `clever run`. -/
def emitRun (env : Env) (f : Func) : String :=
  match env.sig? f.name with
  | none => ""
  | some sig =>
    let env := env.scoped sig.lname (helper := true)
    let locals := localNames env (f.params.map (·.name))
    let n := (resultTys f.ret f.params).length
    let muts := f.params.filter (·.mode == .refMut)
    let base := if f.ret.isUnit then 0 else 1
    let valPart := if f.ret.isUnit then "\"()\"" else
      renderFor ((f.hostSig.map (·.2)).getD f.ret) (proj "_r" 0 n)
    let mutParts := muts.zipIdx.map fun (p, k) =>
      s!" ++ \"\\n{p.name} = \" ++ {renderFor p.ty (proj "_r" (base + k) n)}"
    let render := valPart ++ String.join mutParts
    let fn := ((env.sig? f.name).getD sig).lname
    let call := if f.params.isEmpty then fn
      else s!"{fn} {" ".intercalate (f.params.map fun p => (locals.lookup p.name).getD p.name)}"
    let bs := binderStr env locals f.params
    let bs := if bs.isEmpty then "" else " " ++ bs
    let body := if sig.mayTrap then
        s!"  match {call} with\n  | .ok _r => {render}\n  | .error e => \"trap: \" ++ toString e"
      else s!"  let _r := {call}\n  {render}"
    s!"/-- `clever run {f.name} …` output. -/\ndef {sig.lname}.run{bs} : String :=\n{body}\n"

/-! ## Prelude -/

/-- The soft-float reference (`Clever/Prim/SoftFloat.lean`), printed into models that use
floats so that the model runs the interpreter's definitions (SPEC-v3 §5.7). -/
def softFloatText : String := include_str "../Prim/SoftFloat.lean"

/-- Float types of the model: the bits, rendered as `clever run` does. -/
def preludeFloat : String :=
  softFloatText ++ "
/-- `F32` (SPEC-v3 §5.7): the IEEE 754 binary32 bit pattern. -/
structure F32 where
  bits : UInt32
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

/-- `F64`: the binary64 bit pattern. -/
structure F64 where
  bits : UInt64
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

instance : Render F32 := ⟨fun x => Clever.SoftFloat.render Clever.SoftFloat.f32 x.bits.toNat⟩
instance : Render F64 := ⟨fun x => Clever.SoftFloat.render Clever.SoftFloat.f64 x.bits.toNat⟩
"

def preludeCommon : String := "/-- Why a computation trapped (mirrors `Clever.Flow.TrapReason`). -/
inductive Trap where
  | overflow | divByZero | outOfBounds | badShift | unreachable | contract | overlap | measure
  deriving Repr, BEq, DecidableEq, Inhabited

def Trap.toString : Trap → String
  | .overflow => \"overflow\" | .divByZero => \"division by zero\"
  | .outOfBounds => \"index out of bounds\" | .badShift => \"shift amount out of range\"
  | .unreachable => \"unreachable\" | .contract => \"precondition failed\"
  | .overlap => \"overlapping borrows\" | .measure => \"loop measure did not decrease\"

instance : ToString Trap := ⟨Trap.toString⟩

-- Lets `decide` settle claims about trapping computations on concrete inputs.
deriving instance DecidableEq for Except

/-- `clever run`-style rendering of values. -/
class Render (α : Type) where
  render : α → String

instance : Render Bool := ⟨fun b => if b then \"true\" else \"false\"⟩
instance : Render Unit := ⟨fun _ => \"()\"⟩
instance : Render UInt8 := ⟨fun x => toString x.toNat⟩
instance : Render UInt16 := ⟨fun x => toString x.toNat⟩
instance : Render UInt32 := ⟨fun x => toString x.toNat⟩
instance : Render UInt64 := ⟨fun x => toString x.toNat⟩
instance : Render (BitVec n) := ⟨fun x => toString x.toNat⟩
instance {α : Type} {n : Nat} [Render α] : Render (Vector α n) :=
  ⟨fun v => \"[\" ++ \", \".intercalate (v.toList.map Render.render) ++ \"]\"⟩

/-- Unchecked array read (Elab proved `i < n`; `default` otherwise). -/
@[simp] def idxU {α : Type} {n : Nat} [Inhabited α] (v : Vector α n) (i : Nat) : α :=
  if h : i < n then v[i] else default

/-- Checked array read. -/
@[simp] def idxC {α : Type} {n : Nat} (v : Vector α n) (i : Nat) : Except Trap α :=
  if h : i < n then .ok v[i] else .error .outOfBounds

/-- Bounds check of a place index. -/
@[simp] def chkIdx (i n : Nat) : Except Trap Unit :=
  if i < n then .ok () else .error .outOfBounds

/-- Array write (no-op out of range; only used after a check or on proved indices). -/
@[simp] def vset {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (x : α) : Vector α n :=
  if h : i < n then v.set i x h else v

/-! Simp lemmas that make `simp [f]` normalise the `do` blocks of the model. -/
@[simp] theorem except_pure_ok {ε α} (a : α) : (pure a : Except ε α) = .ok a := rfl
@[simp] theorem except_ok_bind {ε α β} (a : α) (f : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= f) = f a := rfl
@[simp] theorem except_error_bind {ε α β} (e : ε) (f : α → Except ε β) :
    ((Except.error e : Except ε α) >>= f) = .error e := rfl
@[simp] theorem except_ite_bind {ε α β} (c : Prop) [Decidable c] (x y : Except ε α)
    (f : α → Except ε β) : ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl
@[simp] theorem except_cond_bind {ε α β} (c : Bool) (x y : Except ε α) (f : α → Except ε β) :
    ((bif c then x else y) >>= f) = bif c then x >>= f else y >>= f := by
  cases c <;> rfl
@[simp] theorem id_run_pure' {α} (x : α) : Id.run (pure x : Id α) = x := rfl

/-- `fuel` iterations of a `for` body starting at index `i`; structural on `fuel`. -/
def loopNat {m : Type u → Type v} {β : Type u} [Monad m] (i : Nat) :
    (fuel : Nat) → β → (Nat → β → m (ForInStep β)) → m β
  | 0, b, _ => pure b
  | n + 1, b, f => do
    match ← f i b with
    | .done b => pure b
    | .yield b => loopNat (i + 1) n b f

/-! Loops whose body always continues (no `break`): `loopNat` is a fold (`loopNat_yield`), and
the lemmas whole-algorithm proofs use about such folds. -/

/-- `n` iterations of `F`, from index `i`. -/
def foldNat {β : Type u} (i : Nat) : Nat → β → (Nat → β → β) → β
  | 0, b, _ => b
  | n + 1, b, F => foldNat (i + 1) n (F i b) F

theorem foldNat_zero {β : Type u} (i : Nat) (b : β) (F : Nat → β → β) : foldNat i 0 b F = b := rfl

theorem foldNat_succ {β : Type u} (i n : Nat) (b : β) (F : Nat → β → β) :
    foldNat i (n + 1) b F = foldNat (i + 1) n (F i b) F := rfl

theorem loopNat_yield {β : Type u} (i n : Nat) (b : β) (F : Nat → β → β) :
    loopNat (m := Id) i n b (fun j s => pure (ForInStep.yield (F j s))) = pure (foldNat i n b F) := by
  induction n generalizing i b with
  | zero => rfl
  | succ n ih => exact ih (i + 1) (F i b)

theorem ite_pure_yield {β : Type u} (c : Prop) [Decidable c] (x y : β) :
    (if c then (pure (ForInStep.yield x) : Id (ForInStep β)) else pure (ForInStep.yield y)) =
      pure (ForInStep.yield (if c then x else y)) := by
  split <;> rfl

theorem foldNat_add {β : Type u} (i m n : Nat) (b : β) (F : Nat → β → β) :
    foldNat i (m + n) b F = foldNat (i + m) n (foldNat i m b F) F := by
  induction m generalizing i b with
  | zero => simp only [Nat.zero_add, Nat.add_zero, foldNat_zero]
  | succ m ih =>
    rw [Nat.add_right_comm, foldNat_succ, foldNat_succ, ih]
    congr 1
    omega

/-- Simulation: `n` passes of `P` against `k * n` steps of `S`. `inv` holds before every pass,
and each pass does to the projection what `k` steps do. -/
theorem foldNat_sim {α β : Type u} (P : Nat → β → β) (S : Nat → α → α) (k n : Nat)
    (proj : β → α) (inv : Nat → β → Prop) (b : β) (a : α)
    (h0 : inv 0 b) (ha : proj b = a)
    (h : ∀ i b, i < n → inv i b → inv (i + 1) (P i b) ∧ proj (P i b) = foldNat (k * i) k (proj b) S) :
    proj (foldNat 0 n b P) = foldNat 0 (k * n) a S := by
  subst ha
  have gen : ∀ m i b, i + m ≤ n → inv i b →
      inv (i + m) (foldNat i m b P) ∧ proj (foldNat i m b P) = foldNat (k * i) (k * m) (proj b) S := by
    intro m
    induction m with
    | zero => intro i b _ hb; exact ⟨hb, rfl⟩
    | succ m ih =>
      intro i b hle hb
      have ⟨h1, h2⟩ := h i b (by omega) hb
      have ⟨h3, h4⟩ := ih (i + 1) (P i b) (by omega) h1
      refine ⟨by rw [show i + (m + 1) = i + 1 + m by omega]; exact h3, ?_⟩
      rw [foldNat_succ, h4, h2, Nat.mul_succ k i, Nat.mul_succ k m, Nat.add_comm (k * m) k, foldNat_add]
  have := (gen n 0 b (by omega) h0).2
  simpa using this

/-- A fold that writes index `t` at step `t`, from values that read only indices below `t`
(a schedule): index `t` of the result is the value computed from the result, and indices
below the first step keep their initial value. -/
theorem foldNat_writeOnce {α : Type} [Inhabited α] {N : Nat} (a n : Nat) (w0 : Vector α N)
    (F : Nat → Vector α N → Vector α N) (G : Nat → Vector α N → α)
    (hF : ∀ t w, a ≤ t → t < a + n → F t w = vset w t (G t w))
    (hG : ∀ t w w', a ≤ t → t < a + n → (∀ s, s < t → idxU w s = idxU w' s) → G t w = G t w') :
    (∀ s, s < a → idxU (foldNat a n w0 F) s = idxU w0 s) ∧
    (∀ t, a ≤ t → t < a + n → t < N → idxU (foldNat a n w0 F) t = G t (foldNat a n w0 F)) := by
  induction n generalizing a w0 with
  | zero =>
    exact ⟨fun _ _ => rfl, fun t h1 h2 _ => absurd h2 (by omega)⟩
  | succ n ih =>
    have hF' : ∀ t w, a + 1 ≤ t → t < a + 1 + n → F t w = vset w t (G t w) :=
      fun t w h1 h2 => hF t w (by omega) (by omega)
    have hG' : ∀ t w w', a + 1 ≤ t → t < a + 1 + n → (∀ s, s < t → idxU w s = idxU w' s) →
        G t w = G t w' := fun t w w' h1 h2 => hG t w w' (by omega) (by omega)
    have ⟨lo, hi⟩ := ih (a + 1) (F a w0) hF' hG'
    rw [foldNat_succ]
    have hw1 : ∀ s, s ≤ a → idxU (foldNat (a + 1) n (F a w0) F) s = idxU (F a w0) s :=
      fun s hs => lo s (by omega)
    have step : ∀ s, s < a → idxU (F a w0) s = idxU w0 s := by
      intro s hs
      rw [hF a w0 (by omega) (by omega)]
      simp only [vset, idxU]
      split
      · split
        · rename_i h1 h2; simp only [Vector.getElem_set]; split <;> first | omega | rfl
        · rfl
      · rfl
    refine ⟨fun s hs => by rw [hw1 s (by omega), step s hs], ?_⟩
    intro t h1 h2 h3
    by_cases ht : t = a
    · subst ht
      have e1 : idxU (foldNat (t + 1) n (F t w0) F) t = G t w0 := by
        rw [hw1 t (Nat.le_refl t), hF t w0 (by omega) (by omega)]
        simp only [vset, idxU, h3, dite_true, Vector.getElem_set_self]
      rw [e1]
      apply hG t w0 _ (by omega) (by omega)
      intro s hs
      rw [hw1 s (by omega), step s hs]
    · exact hi t (by omega) (by omega) h3

theorem idxU_vset {α : Type} [Inhabited α] {n : Nat} (v : Vector α n) (i j : Nat) (x : α) :
    idxU (vset v i x) j = if i = j ∧ j < n then x else idxU v j := by
  simp only [idxU, vset]
  by_cases hj : j < n
  · by_cases hi : i < n
    · simp only [hi, hj, dite_true, Vector.getElem_set, and_true]
    · have : i ≠ j := by omega
      simp only [hi, hj, dite_false, dite_true, this, false_and, ite_false]
  · simp only [hj, dite_false, and_false, ite_false]

theorem idxU_replicate {α : Type} [Inhabited α] {n : Nat} (x : α) (j : Nat) (h : j < n) :
    idxU (Vector.replicate n x) j = x := by
  simp only [idxU, h, dite_true, Vector.getElem_replicate]

theorem UInt64.toNat_and_15 (x : UInt64) : (x &&& 15).toNat = x.toNat % 16 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4
"

/-- Prelude helpers for one width. -/
def preludeWidth (w : Width) : String :=
  let n := w.bits
  let ns := wNs w
  let big := w == Width.w128
  let T := if big then "BitVec 128" else s!"UInt{n}"
  let bv (x : String) := if big then x else s!"{x}.toBitVec"
  let ofBv (x : String) := if big then x else s!"UInt{n}.ofBitVec ({x})"
  let ofNat (x : String) := if big then s!"BitVec.ofNat 128 {x}" else s!"UInt{n}.ofNat {x}"
  let wide := match w.double? with
    | some d =>
      let D := if d == Width.w128 then "BitVec 128" else s!"UInt{d.bits}"
      let ofBvD (x : String) := if d == Width.w128 then x else s!"UInt{d.bits}.ofBitVec ({x})"
      let prod := s!"{bv "a"}.setWidth {d.bits} * {bv "b"}.setWidth {d.bits}"
      s!"/-- High {n} bits of the exact product. -/
@[simp] def mulHi (a b : {T}) : {T} := {ofBv s!"({prod}).extractLsb' {n} {n}"}
/-- Exact product. -/
@[simp] def mulWide (a b : {T}) : {D} := {ofBvD prod}
"
    | none => ""
  s!"namespace {ns}
@[simp] def addC (a b : {T}) : Except Trap ({T}) :=
  if BitVec.uaddOverflow {bv "a"} {bv "b"} then .error .overflow else .ok (a + b)
@[simp] def subC (a b : {T}) : Except Trap ({T}) :=
  if a < b then .error .overflow else .ok (a - b)
@[simp] def mulC (a b : {T}) : Except Trap ({T}) :=
  if BitVec.umulOverflow {bv "a"} {bv "b"} then .error .overflow else .ok (a * b)
@[simp] def divC (a b : {T}) : Except Trap ({T}) :=
  if b = 0 then .error .divByZero else .ok (a / b)
@[simp] def remC (a b : {T}) : Except Trap ({T}) :=
  if b = 0 then .error .divByZero else .ok (a % b)
@[simp] def shlC (a b : {T}) : Except Trap ({T}) :=
  if b < {n} then .ok (a <<< b) else .error .badShift
@[simp] def shrC (a b : {T}) : Except Trap ({T}) :=
  if b < {n} then .ok (a >>> b) else .error .badShift
/-- Rotate left by `k mod {n}`. -/
@[simp] def rotl (x k : {T}) : {T} :=
  let s := k % {n}
  (x <<< s) ||| (x >>> (({n} - s) % {n}))
/-- Rotate right by `k mod {n}`. -/
@[simp] def rotr (x k : {T}) : {T} :=
  let s := k % {n}
  (x >>> s) ||| (x <<< (({n} - s) % {n}))
{wide}end {ns}

/-- `for (i in lo until hi)` over `U{n}`. -/
structure Range{n} where
  lo : {T}
  hi : {T}

def Range{n}.forIn \{m : Type u → Type v} \{β : Type u} [Monad m] (r : Range{n}) (b : β)
    (f : {T} → β → m (ForInStep β)) : m β :=
  loopNat r.lo.toNat (r.hi.toNat - r.lo.toNat) b (fun i b => f ({ofNat "i"}) b)

/-- The unfolding of `Range{n}.forIn`, for proofs: `simp only [Range{n}.forIn]` would make Lean
generate an equation lemma inside the proof, which `clever prove` refuses (proof text must not
add declarations). -/
theorem Range{n}.forIn_eq \{m : Type u → Type v} \{β : Type u} [Monad m] (r : Range{n}) (b : β)
    (f : {T} → β → m (ForInStep β)) :
    r.forIn b f = loopNat r.lo.toNat (r.hi.toNat - r.lo.toNat) b (fun i b => f ({ofNat "i"}) b) := rfl

instance [Monad m] : ForIn m Range{n} ({T}) := ⟨Range{n}.forIn⟩
"

/-- Prelude helpers for one signed width (SPEC-v2 §2.4): `I<w>.addC …`, `mulHi`, `mulWide`,
`uabs`. A shift amount has the unsigned model type of the width. -/
def preludeSWidth (w : Width) : String :=
  let n := w.bits
  let T := s!"BitVec {n}"
  let A := if w == Width.w128 then "BitVec 128" else s!"UInt{n}"
  let ofBvU (x : String) := if w == Width.w128 then x else s!"UInt{n}.ofBitVec ({x})"
  let wide := match w.double? with
    | some d =>
      let prod := s!"a.signExtend {d.bits} * b.signExtend {d.bits}"
      s!"/-- High {n} bits of the exact signed product. -/
@[simp] def mulHi (a b : {T}) : {T} := ({prod}).extractLsb' {n} {n}
/-- Exact signed product. -/
@[simp] def mulWide (a b : {T}) : BitVec {d.bits} := {prod}
"
    | none => ""
  s!"namespace I{n}
@[simp] def addC (a b : {T}) : Except Trap ({T}) :=
  if BitVec.saddOverflow a b then .error .overflow else .ok (a + b)
@[simp] def subC (a b : {T}) : Except Trap ({T}) :=
  if BitVec.ssubOverflow a b then .error .overflow else .ok (a - b)
@[simp] def mulC (a b : {T}) : Except Trap ({T}) :=
  if BitVec.smulOverflow a b then .error .overflow else .ok (a * b)
@[simp] def divC (a b : {T}) : Except Trap ({T}) :=
  if b = 0 then .error .divByZero
  else if a = BitVec.intMin {n} ∧ b = -1 then .error .overflow else .ok (a.sdiv b)
@[simp] def remC (a b : {T}) : Except Trap ({T}) :=
  if b = 0 then .error .divByZero
  else if a = BitVec.intMin {n} ∧ b = -1 then .error .overflow else .ok (a.srem b)
@[simp] def shlC (a : {T}) (b : {A}) : Except Trap ({T}) :=
  if b < {n} then .ok (a <<< b.toNat) else .error .badShift
@[simp] def shrC (a : {T}) (b : {A}) : Except Trap ({T}) :=
  if b < {n} then .ok (a.sshiftRight b.toNat) else .error .badShift
/-- `|a|` as the unsigned type (`uabs(MIN) = 2^{n - 1}`). -/
@[simp] def uabs (a : {T}) : {A} := {ofBvU s!"if a.slt 0 then -a else a"}
{wide}end I{n}
"

def prelude : String :=
  preludeCommon ++ "\n" ++ "\n".intercalate (Width.all.map preludeWidth)

/-- `while` loops (SPEC-v2 §5.3). `Clever/Tests/LoopsProofs.lean` proves, about this exact
text, that the fuel branch is unreachable when every iteration passes `chkMeasure`. -/
def preludeWhile : String := "/-- A `while` loop: at most `fuel` iterations of `f`. Running out of fuel is
`Trap.unreachable`; with fuel `2^w + 1` for a `w`-bit measure that never happens, because
every iteration but the last passes `chkMeasure` (`Clever/Tests/LoopsProofs.lean`). -/
def whileNat {β : Type} : (fuel : Nat) → β → (Unit → β → Except Trap (ForInStep β)) →
    Except Trap β
  | 0, _, _ => .error .unreachable
  | n + 1, b, f => do
    match ← f () b with
    | .done b => pure b
    | .yield b => whileNat n b f

/-- The iterations of a `while` loop: `for _ in WhileFuel.mk fuel do ..`. -/
structure WhileFuel where
  fuel : Nat

instance : ForIn (Except Trap) WhileFuel Unit := ⟨fun r b f => whileNat r.fuel b f⟩

/-- The measure check at the head of a `while` iteration (after the condition and the
measure): the first iteration passes, every later one needs a smaller measure. -/
@[simp] def chkMeasure (first : Bool) (cur prev : Nat) : Except Trap Unit :=
  if first || decide (cur < prev) then .ok () else .error .measure
"

/-- Prelude for signed integers and checked conversions (SPEC-v2 §2), emitted only for a
program that uses them. -/
def preludeSigned : String := "/-- A signed value (`I8`..`I128`, a `BitVec`) renders as a signed decimal. -/
def renderI {n : Nat} (x : BitVec n) : String := toString x.toInt

/-- `x.checkedT()`: the number `x` must lie in `[lo, hi]`; `r` is the converted value. -/
@[simp] def chkConv {α : Type} (x lo hi : Int) (r : α) : Except Trap α :=
  if lo ≤ x ∧ x ≤ hi then .ok r else .error .overflow

" ++ "\n".intercalate (Width.all.map preludeSWidth)

/-- Prelude for tuples (v1 §4): a tuple renders as `(a, b, c)`. -/
def preludeTuples : String := "/-- The components of a (right-nested) tuple, rendered. -/
class RenderParts (α : Type) where
  parts : α → List String

instance (priority := low) {α : Type} [Render α] : RenderParts α := ⟨fun a => [Render.render a]⟩
instance {α β : Type} [Render α] [RenderParts β] : RenderParts (α × β) :=
  ⟨fun p => Render.render p.1 :: RenderParts.parts p.2⟩
instance {α β : Type} [Render α] [RenderParts β] : Render (α × β) :=
  ⟨fun p => \"(\" ++ \", \".intercalate (RenderParts.parts p) ++ \")\"⟩
"

/-- Prelude for sum types (SPEC-v3 §1.4): `Result` (Lean's `Except` stays reserved for traps)
and the rendering of `Option` and `Result` (§0.8 F7). -/
def preludeAdts : String := "/-- Clever's `Result<T, E>`. -/
inductive Result (ε α : Type) where
  | ok (value : α)
  | err (error : ε)
  deriving Repr, BEq, DecidableEq

instance {ε α : Type} [Inhabited α] : Inhabited (Result ε α) := ⟨.ok default⟩

instance {α : Type} [Render α] : Render (Option α) :=
  ⟨fun | some x => \"Some(\" ++ Render.render x ++ \")\" | none => \"None\"⟩

instance {ε α : Type} [Render ε] [Render α] : Render (Result ε α) :=
  ⟨fun | .ok x => \"Ok(\" ++ Render.render x ++ \")\" | .err e => \"Err(\" ++ Render.render e ++ \")\"⟩
"

/-- Prelude for contracts (v1 §6): the check of a `requires` clause. -/
def preludeContracts : String := "/-- A `requires` clause: `false` traps `precondition failed`. -/
@[simp] def chkReq (b : Bool) : Except Trap Unit :=
  if b then .ok () else .error .contract
"

/-- Prelude for values from the host (SPEC-v3 §1.2): the check of a value-class invariant
of an export parameter. -/
def preludeBoundary : String := "/-- A value from the host: `false` traps `invalid value at a boundary`. -/
@[simp] def chkBnd (b : Bool) : Except Trap Unit :=
  if b then .ok () else .error .boundary
"

/-- Prelude for slices (v1 §3): a slice is an `Array`; `sub` extracts and splices. -/
def preludeSlices : String := "instance {α : Type} [Render α] : Render (Array α) :=
  ⟨fun v => \"[\" ++ \", \".intercalate (v.toList.map Render.render) ++ \"]\"⟩

/-- A failed slice check traps `index out of bounds`. -/
@[simp] def chkTrue (b : Bool) : Except Trap Unit :=
  if b then .ok () else .error .outOfBounds

/-- `off > len || n > len - off` traps (the check of `sub` and of the load/store helpers). -/
@[simp] def chkRange (off n len : Nat) : Except Trap Unit :=
  if off ≤ len ∧ n ≤ len - off then .ok () else .error .outOfBounds

/-- Two range views `[a1, a1 + n1)` and `[a2, a2 + n2)` of one root overlap (v2 §4.2). -/
@[simp] def chkDisjoint (a1 n1 a2 n2 : Nat) : Except Trap Unit :=
  if n1 = 0 ∨ n2 = 0 ∨ a1 + n1 ≤ a2 ∨ a2 + n2 ≤ a1 then .ok () else .error .overlap

/-- Slice element read (`default` out of range: only used after a check). -/
@[simp] def aidxU {α : Type} [Inhabited α] (a : Array α) (i : Nat) : α := a.getD i default

/-- Slice element write (no-op out of range). -/
@[simp] def aset {α : Type} (a : Array α) (i : Nat) (x : α) : Array α := a.setIfInBounds i x

/-- `a.sub(off, n)`. -/
@[simp] def asub {α : Type} (a : Array α) (off n : Nat) : Array α := a.extract off (off + n)

/-- A slice of exactly `n` elements as an `Array<T, n>`. -/
def toVec {α : Type} [Inhabited α] (n : Nat) (a : Array α) : Vector α n :=
  Vector.ofFn fun i => a.getD i.val default

/-- `cur` with the elements from `off` on replaced by `v` (the write-back of a `sub`). -/
def asplice {α : Type} [Inhabited α] (cur : Array α) (off : Nat) (v : Array α) : Array α :=
  Array.ofFn (n := cur.size) fun i =>
    if off ≤ i.val ∧ i.val < off + v.size then v.getD (i.val - off) default else cur[i]

/-- `asplice` on an array (`Vector`). -/
def vsplice {α : Type} {n : Nat} [Inhabited α] (cur : Vector α n) (off : Nat) (v : Array α) :
    Vector α n :=
  Vector.ofFn fun i =>
    if off ≤ i.val ∧ i.val < off + v.size then v.getD (i.val - off) default else cur[i]
" ++ String.join ([Width.w16, .w32, .w64].map fun w =>
  let n := w.bits
  let k := w.bytes
  let le := " ||| ".intercalate ((List.range k).map fun j =>
    s!"((a.getD (off + {j}) 0).toUInt{n} <<< {8 * j})")
  let be := " ||| ".intercalate ((List.range k).map fun j =>
    s!"((a.getD (off + {j}) 0).toUInt{n} <<< {8 * (k - 1 - j)})")
  let stLe := (List.range k).foldl (fun acc j =>
    s!"({acc}.setIfInBounds (off + {j}) (x >>> {8 * j}).toUInt8)") "a"
  let stBe := (List.range k).foldl (fun acc j =>
    s!"({acc}.setIfInBounds (off + {j}) (x >>> {8 * (k - 1 - j)}).toUInt8)") "a"
  s!"
def loadLe{n} (a : Array UInt8) (off : Nat) : UInt{n} :=
  {le}
def loadBe{n} (a : Array UInt8) (off : Nat) : UInt{n} :=
  {be}
def storeLe{n} (a : Array UInt8) (off : Nat) (x : UInt{n}) : Array UInt8 :=
  {stLe}
def storeBe{n} (a : Array UInt8) (off : Nat) (x : UInt{n}) : Array UInt8 :=
  {stBe}
")

/-- Prelude for record views (v2 §4.4): records are decoded from, and encoded to, the
little-endian bytes of the elements they cover. -/
def preludeRecords : String := "/-- The `k` low bytes of `x`, little-endian. -/
def leBytes (k x : Nat) : Array UInt8 := Array.ofFn (n := k) fun i => (x >>> (8 * i.val)).toUInt8

/-- `X.records<R>(off, n)` traps unless `off ≤ len` and `n` records of `k` elements fit. -/
@[simp] def chkRecs (off n k len : Nat) : Except Trap Unit :=
  if off ≤ len ∧ n * k ≤ len - off then .ok () else .error .outOfBounds

/-- `n` records of `size` bytes each, decoded from `b`. -/
def recsOf {α : Type} (dec : Array UInt8 → Nat → α) (size : Nat) (b : Array UInt8) (n : Nat) :
    Array α :=
  Array.ofFn (n := n) fun i => dec b (i.val * size)

/-- The bytes of a run of records. -/
def recsBytes {α : Type} (enc : α → Array UInt8) (rs : Array α) : Array UInt8 := rs.flatMap enc
" ++ String.join ([Width.w16, .w32, .w64].map fun w =>
  let n := w.bits
  let k := w.bytes
  s!"
def bytesOfU{n} (a : Array UInt{n}) : Array UInt8 := a.flatMap fun x => leBytes {k} x.toNat
def u{n}sOfBytes (b : Array UInt8) : Array UInt{n} :=
  Array.ofFn (n := b.size / {k}) fun i => loadLe{n} b (i.val * {k})
")

/-- Prelude for `Buf<T>` / `Bytes` (SPEC-v3 §2.9): an `Array`, rendered like `clever run`. -/
def preludeBufs : String := "/-- `Bytes` renders as `x\"0a0b\"` (SPEC-v3 §0.8 F7). -/
def renderBytes (a : Array UInt8) : String :=
  let d (k : Nat) : Char := \"0123456789abcdef\".toList.getD k '0'
  \"x\\\"\" ++ String.join (a.toList.map fun b => String.ofList [d (b.toNat / 16), d (b.toNat % 16)]) ++ \"\\\"\"

/-- `b.pushLe<8k>(v)`: the `k` little-endian bytes of `v`. -/
def bufPushLe (a : Array UInt8) (k v : Nat) : Array UInt8 :=
  (List.range k).foldl (fun a i => a.push (UInt8.ofNat (v >>> (8 * i)))) a

/-- `b.pushBe<8k>(v)`: the `k` big-endian bytes of `v`. -/
def bufPushBe (a : Array UInt8) (k v : Nat) : Array UInt8 :=
  (List.range k).foldl (fun a i => a.push (UInt8.ofNat (v >>> (8 * (k - 1 - i))))) a

/-- `b.swap(i, j)` (both in range). -/
def bufSwap {α : Type} [Inhabited α] (a : Array α) (i j : Nat) : Array α :=
  aset (aset a i (aidxU a j)) j (aidxU a i)

/-- `b.resize(n, fill)`. -/
def bufResize {α : Type} (a : Array α) (n : Nat) (x : α) : Array α :=
  if n ≤ a.size then a.extract 0 n else a ++ Array.replicate (n - a.size) x

/-- `String` renders as a JSON string (SPEC-v3 §0.8 F7). -/
def renderStr (a : Array UInt8) : String :=
  let s := (String.fromUTF8? (ByteArray.mk a)).getD \"\"
  let d (k : Nat) : Char := \"0123456789abcdef\".toList.getD k '0'
  let esc (c : Char) : String :=
    if c == '\"' then \"\\\\\\\"\" else if c == '\\\\' then \"\\\\\\\\\" else if c == '\\n' then \"\\\\n\"
    else if c == '\\r' then \"\\\\r\" else if c == '\\t' then \"\\\\t\" else if c.toNat == 8 then \"\\\\b\"
    else if c.toNat == 12 then \"\\\\f\"
    else if c.toNat < 32 then \"\\\\u00\" ++ String.ofList [d (c.toNat / 16), d (c.toNat % 16)]
    else c.toString
  \"\\\"\" ++ String.join (s.toList.map esc) ++ \"\\\"\"
"

/-- Which optional prelude parts a program needs. v0 programs need none, so their model is
the same text as before v1. -/
structure Features where
  slices    : Bool := false
  /-- `Buf<T>` / `Bytes` values (SPEC-v3 §2). -/
  bufs      : Bool := false
  /-- Record slices or `records` views (v2 §4.4): the byte codecs. -/
  records   : Bool := false
  tuples    : Bool := false
  contracts : Bool := false
  /-- Value-class checks of export parameters (SPEC-v3 §1.2): `chkBnd`, `Trap.boundary`. -/
  boundary  : Bool := false
  /-- Signed types or checked conversions (SPEC-v2 §2). -/
  signed    : Bool := false
  /-- `while` loops (SPEC-v2 §5): `whileNat`, `WhileFuel`, `chkMeasure`. -/
  loops     : Bool := false
  /-- Sum types (SPEC-v3 §1): `Result` and the rendering of `Option` / `Result`. -/
  adts      : Bool := false
  /-- `F32`/`F64` (SPEC-v3 §5.7): the soft-float definitions and the float types. -/
  floats    : Bool := false
  prims     : List Prim := []

partial def tyHas (f : Ty → Bool) (t : Ty) : Bool :=
  f t || match t with
    | .array e _ | .slice e => tyHas f e
    | .tuple ts | .adt _ ts => ts.any (tyHas f)
    | _ => false

mutual
/-- Does the code use a slice operation, a `sub`, or a chunk loop? -/
partial def usesSliceE : Expr → Bool
  | .sliceOp .. | .ofPlace .. => true
  | .unary _ _ a | .cast _ _ a | .field _ a .. | .arrayRepeat _ a _ => usesSliceE a
  | .binary _ _ _ a b | .index _ _ a b _ => usesSliceE a || usesSliceE b
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .tuple _ as | .prim _ _ as =>
    as.any usesSliceE
  | .call _ _ _ args => args.any fun
    | .val e | .refTemp e => usesSliceE e
    | .ref p | .refMut p => p.viaSlice
  | .ite _ c t e => usesSliceE c || usesSliceE t || usesSliceE e
  | .block _ ss r => ss.any usesSliceS || usesSliceE r
  | .construct _ _ as => as.any usesSliceE
  | .cases _ sc arms d => usesSliceE sc || arms.any (usesSliceE ·.body) || (d.map usesSliceE).getD false
  | .variantField _ x _ _ => usesSliceE x
  | _ => false

partial def usesSliceS : Stmt → Bool
  | .forChunks .. => true
  | .let _ _ _ _ e | .letTuple _ _ e | .ret _ e | .expr _ e => usesSliceE e
  | .assign _ p v => p.viaSlice || usesSliceE v
  | .forRange _ _ _ lo hi b => usesSliceE lo || usesSliceE hi || b.any usesSliceS
  | .while _ c m b => usesSliceE c || m.any usesSliceE || b.any usesSliceS
  | .brk _ => false
end

/-- Is the statement a `while` loop, or a loop whose body (not counting nested blocks,
which `foldExpr` visits on its own) has one? -/
partial def stmtHasWhile : Stmt → Bool
  | .while .. => true
  | .forRange _ _ _ _ _ b | .forChunks _ _ _ _ b => b.any stmtHasWhile
  | _ => false

/-- The types inside the fields of the program's records and enums whose rendering goes
through a `Render` instance: the parts of each field's type (`renderFor` renders a `Buf`
itself, its elements and the parts of every other type by instance). -/
partial def renderedParts (p : Program) (t : Ty) : List Ty :=
  let args (n : String) : List Ty := match p.findData? n with
    | some { instOf := some (_, as), .. } => as
    | _ => []
  let deep (ts : List Ty) : List Ty := ts ++ ts.flatMap (renderedParts p)
  match t with
  | .array e _ | .slice e | .buf e => deep [e]
  | .tuple ts => deep ts
  | .record n => deep (args n)
  | .adt n as => deep (as ++ args n)
  | _ => []

def features (p : Program) : Features :=
  let fields := p.datas.flatMap dataTys
  let parts := fields.flatMap (renderedParts p)
  let exprs := p.funcs.flatMap (fun f => f.body.toList ++ f.requires.map (·.clause) ++
    f.ensures.map (·.claim)) ++ p.laws.map (·.claim) ++ p.consts.map (·.init)
  let tys := p.funcs.flatMap fun f => f.ret :: f.params.map (·.ty)
  { slices := tys.any (tyHas (·.isSlice)) || exprs.any usesSliceE || tys.any (tyHas (·.isBuf)) || parts.any (·.isBuf)
    bufs := tys.any (tyHas (·.isBuf)) || exprs.any (foldExpr (fun b e => b || e.ty.isBuf) false) ||
      (fields ++ parts).any (fun t => t == .str || t == .buf .u8)
    -- only a tuple *result* is rendered
    tuples := tys.any (tyHas (·.isTuple))
    contracts := p.funcs.any (!·.requires.isEmpty)
    boundary := p.funcs.any (·.requires.any (·.boundary))
    records := tys.any (tyHas fun t => t matches .slice (.record _)) ||
      exprs.any (foldExpr (fun b e => b || exprRecords e) false)
    -- a field's `Buf<I64>` (`Atomic<I64>`'s cell) renders its elements with `renderI` too
    signed := tys.any (tyHas (·.isSInt)) ||
      p.datas.any (fun d => (d.fields ++ d.variants.flatMap (·.fields)).any fun f =>
        tyHas (fun t => t.isSInt || match t with | .buf e => tyHas (·.isSInt) e | _ => false) f.ty) ||
      exprs.any (foldExpr (fun b e => b || tyHas (·.isSInt) e.ty ||
        (match e with | .cast _ .checked _ => true | _ => false)) false)
    prims := (exprs.flatMap primsOf).eraseDups
    floats := tys.any (tyHas (·.isFloat)) ||
      p.datas.any (fun d => (d.fields ++ d.variants.flatMap (·.fields)).any fun f =>
        tyHas (·.isFloat) f.ty) ||
      exprs.any (foldExpr (fun b e => b || tyHas (·.isFloat) e.ty ||
        (match e with | .prim _ (.float _) _ => true | _ => false)) false)
    loops := exprs.any hasWhile
    adts := p.datas.any (·.isEnum) || tys.any (tyHas (·.isAdt)) || (fields ++ parts).any (·.isAdt) ||
      exprs.any (foldExpr (fun b e => b || tyHas (·.isAdt) e.ty) false) }
where
  hasWhile (e : Expr) : Bool :=
    foldExpr (fun b e => b || match e with
      | .block _ ss _ => ss.any stmtHasWhile
      | _ => false) false e
  placeRecords : Place → Bool
    | .records .. => true
    | .index _ _ b _ _ | .field _ b .. | .sub _ _ b _ _ _ => placeRecords b
    | _ => false
  exprRecords : Expr → Bool
    | .ofPlace _ p => placeRecords p
    | .sliceOp _ _ _ ps _ _ => ps.any placeRecords
    | .call _ _ _ args => args.any fun
      | .ref p | .refMut p => placeRecords p
      | _ => false
    | _ => false

/-! ## Entry points -/

/-- Names of the laws emitted with `by sorry` (`f.ensures.k` for an `ensures` clause). -/
def unprovedLaws (p : Program) : List String :=
  (p.laws.filter fun l => lawUnproved l && !proofIsKernel l.proof).map (·.name) ++
  (p.funcs.filter (!·.isExtern)).flatMap fun f => f.ensures.zipIdx.filterMap fun (e, k) =>
    if ensuresUnproved e && !proofIsKernel e.proof then some (ensuresName f.name k) else none

/-- `docs/guides/PROOF_STATUS.md`-style summary of the laws of `p`. -/
def proofStatus (p : Program) (moduleName : String) : String :=
  let row (l : Law) :=
    s!"| `{l.name}` | {if lawUnproved l then "**sorry**" else "proof given"} |"
  s!"# Proof status: `{moduleName}`\n\n| law | status |\n|---|---|\n" ++
    String.join (p.laws.map (row · ++ "\n"))

/-- The binders `(A : Type) (B : Type)` of a generic type, the type applied to them
`(Pair A B)`, and the instance prefix `{A B} [Render A] [Render B]` of its rendering
(SPEC-v3 §3.2, §3.8); a plain type has none of them. -/
def genericParts (env : Env) (d : DataDef) : String × String × String :=
  let rn := env.rname d.name
  if d.tparams.isEmpty then ("", rn, "") else
  let qs := d.tparams.map env.tv
  (String.join (qs.map fun q => s!" ({q} : Type)"),
   s!"({rn} {" ".intercalate qs})",
   s!" \{{" ".intercalate qs}}" ++ String.join (qs.map fun q => s!" [Render {q}]"))

/-- Does the recursion of a group of types go through another type (a nested inductive,
SPEC-v3 §1.7 D4)? A field that mentions a member other than as that member itself. -/
def nestedGroup (env : Env) (g : List String) : Bool :=
  g.any fun n => match env.prog.findData? n with
    | some d => (dataTys d).any fun t =>
        (tyDeps env t).any g.contains && !(match t with
          | .adt m as => g.contains m && as == d.tparams.map Ty.tvar
          | .record m => g.contains m
          | _ => false)
    | none => false

/-- The types whose Lean model cannot derive `DecidableEq`: the nested groups, and every type
holding one. -/
def noDecEq (p : Program) (env : Env) (groups : List (List String)) : List String := Id.run do
  let mut out : List String := (groups.filter (nestedGroup env)).flatten
  let mut changed := true
  while changed do
    changed := false
    for n in p.datas.map (·.name) do
      let n := env.generic n
      if !out.contains n && (dataDeps env n).any out.contains then
        out := n :: out
        changed := true
  return out

/-- The text of `R(x, ..)` as an expression: the rendered fields of the record `x`. -/
def recordRender (env : Env) (d : DataDef) (x : String) : String :=
  let renders := d.fields.map fun f => renderFor f.ty s!"({env.accessor d.name f.name} {x})"
  if d.fields.isEmpty then s!"\"{d.name}()\""
  -- a tuple holding aggregates (`Tuple$n`, SPEC-v3 §16.8) renders as a tuple
  else if d.name.startsWith "Tuple$" then
    s!"\"(\" ++ \", \".intercalate [{", ".intercalate renders}] ++ \")\""
  else s!"\"{d.name}(\" ++ \", \".intercalate [{", ".intercalate renders}] ++ \")\""

/-- The arms `.V x .. => "E.V(..)"` of an enum's rendering. -/
def variantRenders (d : DataDef) : List String :=
  d.variants.map fun v =>
    let xs := (List.range v.fields.length).map fun i => s!"_x{i}"
    let pat := if xs.isEmpty then s!".{variantLean v.name}" else s!".{variantLean v.name} {" ".intercalate xs}"
    let body := if xs.isEmpty then s!"\"{d.name}.{v.name}\""
      else
        let parts := (v.fields.zip xs).map fun (f, x) => renderFor f.ty x
        s!"\"{d.name}.{v.name}(\" ++ \", \".intercalate [{", ".intercalate parts}] ++ \")\""
    s!"| {pat} => {body}\n"

/-- The variants of an enum in the order of the model's constructors. Those with fields come
first: Lean's runtime gives a constructor with fields a small tag (at most 244), the order of
constructors means nothing else here. -/
def ctorOrder (d : DataDef) : List VariantDef :=
  d.variants.filter (!·.fields.isEmpty) ++ d.variants.filter (·.fields.isEmpty)

/-- The `Inhabited` instance of an enum that is not recursive, when the derived one could be
another value than `Buf<E>.zeros` makes: `default` is the variant with discriminant 0. `none`:
derive it (the first constructor is that variant, or there is no such variant and `zeros` is
refused). -/
def zeroInhabited? (env : Env) (d : DataDef) : Option String := do
  let v ← d.zeroVariant?
  if d.tparams.isEmpty && (ctorOrder d).head?.any (·.name == v.name) then none
  let (_, applied, _) := genericParts env d
  let bs := String.join (d.tparams.map fun t => s!" \{{env.tv t} : Type} [Inhabited {env.tv t}]")
  let args := String.join (v.fields.map fun _ => " default")
  some s!"instance{bs} : Inhabited {applied} := ⟨{env.rname d.name}.{variantLean v.name}{args}⟩\n\n"

/-- `data R` ↦ `structure R`, `enum E` ↦ `inductive E` with one constructor per variant,
without the `deriving` clause. -/
def emitTypeDecl (env : Env) (d : DataDef) (note : String := "") : String :=
  let rn := env.rname d.name
  let (binders, applied, _) := genericParts env d
  if d.isEnum then
    let ctors := (ctorOrder d).map fun v =>
      let args := v.fields.map fun f => tyStr env f.ty ++ " → "
      s!"  | {variantLean v.name} : {String.join args}{applied}\n"
    s!"/-- Clever: `enum {d.name}`{note} -/\ninductive {rn}{binders} where\n" ++ String.join ctors
  else
    let fields := d.fields.map fun f => s!"  {env.fname d.name f.name} : {tyStr env f.ty}\n"
    s!"/-- Clever: `data {d.name}(…)`{note} -/\nstructure {rn}{binders} where\n" ++ String.join fields

/-- A record or an enum that is not recursive, and its rendering (SPEC-v3 §1.4, §0.8 F7).
`decEq`: derive `DecidableEq` (Lean cannot for a type holding a nested inductive, SPEC-v3
§1.7 D4). -/
def emitType (env : Env) (d : DataDef) (decEq : Bool := true) : String :=
  let (_, applied, rinst) := genericParts env d
  let inh := if d.isEnum then zeroInhabited? env d else none
  emitTypeDecl env d ++
    s!"  deriving Repr, BEq{if decEq then ", DecidableEq" else ""}{if inh.isNone then ", Inhabited" else ""}\n\n" ++
    inh.getD "" ++
    s!"instance{rinst} : Render {applied} where\n  render" ++
    (if d.isEnum then "\n" ++ String.join ((variantRenders d).map ("    " ++ ·))
      else s!" _r := {recordRender env d "_r"}\n")

/-- A group of mutually recursive types (SPEC-v3 §1.7 D4; one recursive type is a group of
one): enums, and records that hold each other through `Buf` fields. The declarations (in a
`mutual` block when there are several), then their rendering as `partial def`s that see each
other's `Render` instances. -/
def emitTypeGroup (env : Env) (ds : List DataDef) (decEq : Bool) : String := Id.run do
  let mut inds : List String := []
  let mut rends : List String := []
  let mut insts : List String := []
  -- one name component: in `def E.x` the variants of `E` would be in scope
  let render (d : DataDef) : String := quoteIdent s!"{d.name}$render"
  for d in ds do
    let (_, applied, rinst) := genericParts env d
    let der := if ds.length == 1 then
        s!"  deriving Repr, BEq, {if decEq then "DecidableEq, " else ""}Inhabited\n" else ""
    inds := inds ++ [emitTypeDecl env d " (recursive)" ++ der]
    -- every member's instance, locally, for the recursive calls
    let locals := ds.map fun e =>
      let (_, ap, _) := genericParts env e
      s!"  let _ : Render {ap} := ⟨{render e}⟩\n"
    let body := if d.isEnum then "  match _x with\n" ++ String.join ((variantRenders d).map ("  " ++ ·))
      else s!"  {recordRender env d "_x"}\n"
    rends := rends ++ [s!"partial def {render d}{rinst} (_x : {applied}) : String :=\n" ++
      String.join locals ++ body]
    insts := insts ++ [s!"instance{rinst} : Render {applied} := ⟨{render d}⟩\n"]
  let names := ", ".intercalate (ds.map fun d => env.rname d.name)
  -- `Inhabited` of a mutual group, by hand (Lean's handler cannot derive it): first the
  -- types with a variant that needs no other member, then those whose variant needs only
  -- members already inhabited (a record has one constructor, `mk`)
  let mut inh : List String := []
  let mut inhText := ""
  for _ in ds do
    for d in ds do
      if inh.contains d.name then continue
      let (_, applied, _) := genericParts env d
      let ok (fs : List Ty) : Bool := fs.all fun t =>
        (tyValueDeps env t).all fun r => !(ds.any (·.name == r)) || inh.contains r
      let ctors := if d.isEnum then d.variants.map fun v => (variantLean v.name, v.fields.map (·.ty))
        else [("mk", d.fields.map (·.ty))]
      if let some (c, fs) := ctors.find? (ok ·.2) then
        let args := fs.map fun _ => " default"
        let bs := if d.tparams.isEmpty then "" else
          " " ++ " ".intercalate (d.tparams.map fun t => s!"\{{env.tv t} : Type} [Inhabited {env.tv t}]")
        inhText := inhText ++ s!"instance{bs} : Inhabited {applied} := ⟨{env.rname d.name}.{c}{String.join args}⟩\n"
        inh := d.name :: inh
  let indText := if ds.length == 1 then String.join inds
    else "mutual\n" ++ "\n".intercalate inds ++ "end\n" ++
      s!"deriving instance Repr, BEq{if decEq then ", DecidableEq" else ""} for {names}\n" ++ inhText
  let rendText := if ds.length == 1 then String.join rends
    else "mutual\n" ++ "\n".intercalate rends ++ "end\n"
  return indText ++ "\n" ++ rendText ++ "\n" ++ String.join insts

/-- Can a record be decoded from bytes (a plain record, v2 §4.3)? -/
partial def codecTy (env : Env) : Ty → Bool
  | .uint w => w != .w128
  | .array e _ => codecTy env e
  | .record r => match env.prog.findData? r with
    | some d => d.fields.all (codecTy env ·.ty)
    | none => false
  | _ => false

/-- `R.clvDecode b o` and `R.clvEncode r` of a plain record (v2 §4.4): its fields in
declaration order, little-endian, no padding (the layout of `Core.fieldOffsets`). -/
def emitCodec (env : Env) (d : DataDef) : String :=
  let datas := env.prog.datas
  let rn := env.rname d.name
  let rec dec (t : Ty) (at_ : String) (depth : Nat) : String :=
    match t with
    | .uint .w8 => s!"(_b.getD ({at_}) 0)"
    | .uint w => s!"(loadLe{w.bits} _b ({at_}))"
    | .array e n =>
      let i := s!"_i{depth}"
      s!"(Vector.ofFn (n := {n}) fun {i} => {dec e s!"{at_} + {i}.val * {Ty.sizeOf datas e}" (depth + 1)})"
    | .record r => s!"({env.rname r}.clvDecode _b ({at_}))"
    | _ => "default"
  let rec enc (t : Ty) (x : String) (depth : Nat) : String :=
    match t with
    | .uint w => s!"(leBytes {w.bytes} ({x}).toNat)"
    | .array e _ =>
      let v := s!"_x{depth}"
      s!"(({x}).toArray.flatMap fun {v} => {enc e v (depth + 1)})"
    | .record r => s!"({env.rname r}.clvEncode ({x}))"
    | _ => "#[]"
  let offs := fieldOffsets datas d
  let decs := (d.fields.zip offs).map fun (f, o) => dec f.ty s!"_o + {o}" 0
  let encs := d.fields.map fun f => enc f.ty s!"{env.accessor d.name f.name} _r" 0
  s!"/-- `{d.name}` from `{Ty.sizeOf datas (.record d.name)}` little-endian bytes of `b` at `o`. -/
" ++
  s!"def {rn}.clvDecode (_b : Array UInt8) (_o : Nat) : {rn} :=
  {rn}.mk {" ".intercalate decs}

" ++
  s!"/-- The little-endian bytes of a `{d.name}`. -/
" ++
  s!"def {rn}.clvEncode (_r : {rn}) : Array UInt8 :=
  {if encs.isEmpty then "#[]" else " ++ ".intercalate encs}
"

/-! ## Instances equal their generic definitions (SPEC-v3 §3.8, §6.3) -/

/-- `isPlain<T>()` in the model (SPEC-v3 §3.2): a class whose one field says whether a value
of the type holds no heap value. The instances follow the type's structure: scalars are
plain, a `Buf` (so `Bytes`, `String`) is not, an array, a tuple, `Option` and `Result` are
when their parts are; each record and enum of the program gets its instance from its fields
(`plainInstance`). A type with no instance of its own is not plain (the last instance; a
generic definition's own `[ElemPlain T]` comes before it). Mono answers the question with a
literal in each instance of a function, and the instance's `.mono` theorem proves that
literal equal to what these instances say. -/
def preludePlain (floats adts : Bool) : String := "/-- Does a value of the type hold no heap value (Clever's `isPlain<T>()`)? -/
class ElemPlain (α : Type) where
  plain : Bool

instance (priority := low) {α : Type} : ElemPlain α := ⟨false⟩
instance : ElemPlain Bool := ⟨true⟩
instance : ElemPlain Unit := ⟨true⟩
instance : ElemPlain UInt8 := ⟨true⟩
instance : ElemPlain UInt16 := ⟨true⟩
instance : ElemPlain UInt32 := ⟨true⟩
instance : ElemPlain UInt64 := ⟨true⟩
instance {n : Nat} : ElemPlain (BitVec n) := ⟨true⟩
instance {α : Type} : ElemPlain (Array α) := ⟨false⟩
instance {α : Type} {n : Nat} [ElemPlain α] : ElemPlain (Vector α n) := ⟨ElemPlain.plain (α := α)⟩
instance {α β : Type} [ElemPlain α] [ElemPlain β] : ElemPlain (α × β) :=
  ⟨ElemPlain.plain (α := α) && ElemPlain.plain (α := β)⟩
instance {α : Type} [ElemPlain α] : ElemPlain (Option α) := ⟨ElemPlain.plain (α := α)⟩
" ++ (if adts then "instance {ε α : Type} [ElemPlain ε] [ElemPlain α] : ElemPlain (Result ε α) :=
  ⟨ElemPlain.plain (α := α) && ElemPlain.plain (α := ε)⟩
" else "") ++ (if floats then "instance : ElemPlain F32 := ⟨true⟩
instance : ElemPlain F64 := ⟨true⟩
" else "") ++ "
/-- Is a value of the type one machine word (Clever's `isWord<T>()`): a `Bool`, an integer of
at most 64 bits (`UInt8` .. `UInt64`, which `RawPtr` is too, and the signed `BitVec n`), a
float? Every other type is not (the first instance). -/
class ElemWord (α : Type) where
  word : Bool

instance (priority := low) {α : Type} : ElemWord α := ⟨false⟩
instance : ElemWord Bool := ⟨true⟩
instance : ElemWord UInt8 := ⟨true⟩
instance : ElemWord UInt16 := ⟨true⟩
instance : ElemWord UInt32 := ⟨true⟩
instance : ElemWord UInt64 := ⟨true⟩
instance {n : Nat} : ElemWord (BitVec n) := ⟨decide (n ≤ 64)⟩
" ++ (if floats then "instance : ElemWord F32 := ⟨true⟩
instance : ElemWord F64 := ⟨true⟩
" else "")

/-- The `ElemPlain` instance of a record or enum (see `preludePlain`): plain when every field
(of every variant) is and none is boxed (a recursive enum lives on the heap). -/
def plainInstance (env : Env) (d : DataDef) : String :=
  let rn := env.rname d.name
  let qs := d.tparams.map env.tv
  let applied := if qs.isEmpty then rn else s!"({rn} {" ".intercalate qs})"
  let bs := String.join (qs.map fun q => s!" \{{q} : Type} [ElemPlain {q}]")
  let fs := if d.isEnum then d.variants.flatMap (·.fields) else d.fields
  let body := if fs.any (·.boxed) then "false"
    else if fs.isEmpty then "true"
    else " && ".intercalate (fs.map fun f => s!"ElemPlain.plain (α := {tyStr env f.ty})")
  s!"instance{bs} : ElemPlain {applied} := ⟨{body}⟩\n"

/-- The tactic the `.mono` proofs use: delta-expand every match auxiliary in the goal until
none is left (Lean's `rfl` does not unfold them, so two copies of one `match` are not
`rfl`-equal before). -/
def preludeMono : String := "open Lean Meta Elab Tactic in
/-- Unfold every match auxiliary of the goal (SPEC-v3 §3.8: `.mono` proofs). -/
elab \"clever_unfold_matchers\" : tactic => withMainContext do
  for _ in [0:64] do
    let g ← getMainGoal
    let t ← instantiateMVars (← g.getType)
    let env ← getEnv
    let ms := t.getUsedConstants.filter fun c => (Match.Extension.getMatcherInfo? env c).isSome
    if ms.isEmpty then return
    let t' ← deltaExpand t ms.contains
    replaceMainGoal [← g.replaceTargetDefEq t']
"

/-- The name of the instance of `impl tr for h` when another impl of `tr` has a head with
the same carrier in the model (`String` and `Bytes` are both `Array UInt8`, `U128` and `I128`
both `BitVec 128`): Lean cannot tell the two instances apart by type, so they are named and a
`.mono` theorem picks one by name (`monoTarget`). `none`: the type finds the instance. -/
def collidingInst? (env : Env) (tr : String) (h : Ty) : Option String :=
  let c := tyStr env h
  if env.prog.impls.any fun (tr', h') => tr' == tr && h' != h && tyStr env h' == c then
    some s!"«inst${tr}${toString h}»"
  else none

/-- `g (T := UInt64) ..`: the generic of instance `f` at its type arguments (the named
arguments, and the whole term). When a
bound's instance at a type argument is one of two with the same carrier (`collidingInst?`),
the term binds it as a local instance first (`letI := «inst$Show$String»; g ..`), which
instance resolution prefers to the global ones. -/
def monoTarget (env : Env) (f : Func) : Option (FnSig × FnSig × String × String) := do
  let (g, args) ← f.instOf
  let isig ← env.sig? f.name
  let gsig ← env.sig? g
  let named := env.namedArgs gsig.tparams (args.map (tyStr env))
  let bounds := ((env.prog.generics.find? (·.name == g)).map fun gf =>
    (gf.tparams.zip args).flatMap fun (t, a) =>
      ((gf.bounds.lookup t).getD []).filterMap fun b => collidingInst? env b a).getD []
  let rhs := if bounds.isEmpty then s!"{gsig.lname}{named}" else
    s!"({String.join (bounds.eraseDups.map (s!"letI := {·}; "))}{gsig.lname}{named})"
  pure (isig, gsig, named, rhs)

/-- The `.mono` theorems of the instances in `funcs` (dependency order): `f$U64.mono :
f$U64 = f (T := UInt64)`. A non-recursive instance: `rfl`, or, when it calls a recursive
instance (whose well-founded definition does not unfold by `rfl`), unfolding both sides and
rewriting with the callees' `.mono`. A recursive group: strong induction on the measure
(`mono_aux`), each step unfolding both sides, rewriting the instance measures to the generic
ones and every recursive call under its `_hrec` guard with the induction hypothesis. -/
def emitMonos (env : Env) (funcs : List Func) : Except String (List String) := do
  let env := env.scoped "" (helper := true)
  let isInstance (n : String) : Bool := (funcs.find? (·.name == n)).any (·.instOf.isSome)
  let calleeMonos (f : Func) : List String :=
    (((f.body.map (sumExpr {})).getD {}).calls.eraseDups.filter isInstance).filterMap fun c =>
      (env.sig? c).map (s!"{·.lname}.mono")
  let binders (f : Func) : List (String × String) :=
    f.params.zipIdx.map fun (q, k) => (s!"_x{k}", tyStr env q.ty)
  let mut out : List String := []
  let mut done : List String := []
  for f in funcs do
    if f.instOf.isNone || done.contains f.name then continue
    if f.recGroup.isEmpty then
      let some (isig, gsig, _, rhs) := monoTarget env f | continue
      let callees := calleeMonos f
      let xs := (binders f).map (·.1)
      let _ := xs
      -- unfold both, rewrite instance callees to their generics, unfold the matchers
      -- (rewriting the callees is often all: then both sides are the same term, while `simp` or
      -- a definitional unfolding of a long body, a sorting network, runs out of heartbeats)
      let proof := s!"by delta {isig.lname} {gsig.lname} <;> " ++
        if callees.isEmpty then "clever_unfold_matchers <;> rfl" else
          let cs := ", ".intercalate callees
          s!"first | (rw [{cs}]; done) | ((try simp only [{cs}]) <;> clever_unfold_matchers <;> rfl)"
      out := out ++ [s!"/-- `{f.name}` is `{gsig.name}` at its type arguments (SPEC-v3 §3.8). -/\n\
        theorem {isig.lname}.mono : {isig.lname} = {rhs} := {proof}\n"]
      continue
    -- a recursive group of instances
    let members := f.recGroup.filterMap fun n => funcs.find? (·.name == n)
    done := done ++ f.recGroup
    if members.all (·.decreases.isEmpty) then
      -- structural recursion (SPEC-v3 §3.7): by induction on the recursive argument, for a
      -- function recursive on its own (a mutual group or a nested inductive is not proved)
      let [m] := members | continue
      let some (isig, gsig, _, rhs) := monoTarget env m | continue
      let datas := env.prog.datas
      let some i := (List.range m.params.length).find? fun i =>
        (Recursion.structuralAt datas id [m] i).toBool | continue
      let pty := (m.params[i]?.map (·.ty)).getD .unit
      let gname := match pty with
        | .adt n _ => env.generic n
        | _ => ""
      if (noDecEq env.prog env (Recursion.sccs (datas.map (·.name)) fun _ => [])).contains gname then continue
      if nestedGroup env [gname] then continue
      let xs := (binders m).map (·.1)
      let others := (xs.zipIdx.filter (·.2 != i)).map (·.1)
      let gen := if others.isEmpty then "" else " generalizing " ++ " ".intercalate others
      let callees := calleeMonos m |>.filter (· != s!"{isig.lname}.mono")
      let simps := ", ".intercalate ("*" :: callees)
      out := out ++ [s!"/-- `{m.name}` is `{gsig.name}` at its type arguments, by induction on its recursive\n" ++
        s!"argument (SPEC-v3 §3.8). -/\ntheorem {isig.lname}.mono : {isig.lname} = {rhs} := by\n" ++
        s!"  funext {" ".intercalate xs}\n  induction _x{i}{gen} <;> (unfold {isig.lname} {gsig.lname}; " ++
        s!"clever_unfold_matchers; first | rfl | (simp (config := \{ contextual := true }) only [{simps}] <;> rfl) | " ++
        s!"simp (config := \{ contextual := true }) only [{simps}])\n"]
      continue
    let mut targets : List (Func × FnSig × FnSig × String) := []
    for m in members do
      let some (isig, gsig, named, _) := monoTarget env m
        | throw s!"LeanModel: `{m.name}` is in a recursive group of instances but is not an instance"
      targets := targets ++ [(m, isig, gsig, named)]
    let some (_, fsig, _, _) := targets.head? | continue
    let aux := s!"{fsig.lname}.mono_aux"
    -- measures: the instance's is the generic's
    for (_, isig, gsig, named) in targets do
      out := out ++ [s!"theorem {isig.lname}.measure_mono : {isig.lname}.measure = {gsig.lname}.measure{named} := by rfl\n"]
    let app (head : String) (xs : List String) : String :=
      if xs.isEmpty then head else s!"({head} {" ".intercalate xs})"
    let claim (m : Func) (isig gsig : FnSig) (named : String) : String :=
      let bs := binders m
      let xs := bs.map (·.1)
      let forall_ := if bs.isEmpty then "" else
        "∀ " ++ " ".intercalate (bs.map fun (x, t) => s!"({x} : {t})") ++ ", "
      s!"({forall_}{app (gsig.lname ++ ".measure" ++ named) (pick xs (measureIdxOf m))} < _n → {app isig.lname xs} = {app (gsig.lname ++ named) xs})"
    let conj := " ∧ ".intercalate ((targets.map fun (m, isig, gsig, named) => claim m isig gsig named) ++ ["True"])
    -- the j-th conjunct of `ih`
    let proj (j : Nat) : String := String.join (List.replicate j ".2") ++ ".1"
    let measureRws := targets.map fun (_, isig, _, _) => s!"    try rw [{isig.lname}.measure_mono]"
    let outside := (members.flatMap calleeMonos).eraseDups.filter fun c =>
      !(targets.any fun (_, isig, _, _) => c == s!"{isig.lname}.mono")
    -- the trait methods the generics call, at the impls' heads: the class field is the impl's
    -- function (`rfl`), which is what the instances call
    let called := (members.flatMap fun m => match m.instOf.bind fun (g, _) => env.prog.findFunc? g with
      | some g => ((g.body.map (sumExpr {})).getD {}).calls.map (normCallee env.prog)
      | none => []).eraseDups.filterMap (traitMethod? env.prog)
    let projs := called.flatMap fun (tr, m) =>
      if (env.prog.generics.find? (·.name == s!"{tr}.{m}")).any (·.tparams.length > 1) then [] else
      (env.prog.impls.filter (·.1 == tr)).filterMap fun (_, h) =>
        let f := s!"{tr}.{m}<{toString h}>"
        if (env.sig? f).isNone || (env.prog.caps.lookup (toString h)).isSome then none else
        some s!"(show {env.tname tr}.{env.mname tr m} ({env.tv "This"} := {tyStr env h}) = {env.gname f} from rfl)"
    let mut steps : List String := []
    for ((m, isig, gsig, named), j) in targets.zipIdx do
      let xs := (binders m).map (·.1)
      let intro := if xs.isEmpty then "intro _hn" else s!"intro {" ".intercalate xs} _hn"
      let keys := targets.zipIdx.map fun ((m', isig', gsig', named'), j') =>
        let ys := (binders m').map fun (y, t) => (y ++ "'", t)
        let yn := ys.map (·.1)
        let all_ := if ys.isEmpty then "" else "∀ " ++ " ".intercalate (ys.map fun (y, t) => s!"({y} : {t})") ++ ", "
        let lam := if yn.isEmpty then "fun _h" else s!"fun {" ".intercalate yn} _h"
        s!"    have _key{j'} : {all_}{app (gsig'.lname ++ ".measure" ++ named') (pick yn (measureIdxOf m'))} < {app (gsig.lname ++ ".measure" ++ named) (pick xs (measureIdxOf m))} → {app isig'.lname yn} = {app (gsig'.lname ++ named') yn} :=\n      {lam} => _ih{proj j'} {" ".intercalate yn} (by omega)"
      let keyNames := (List.range targets.length).map (s!"_key{·}")
      steps := steps ++ [s!"  · {intro}\n    unfold {isig.lname} {gsig.lname}\n" ++
        "\n".intercalate measureRws ++ "\n    all_goals clever_unfold_matchers\n" ++ "\n".intercalate keys ++ "\n" ++
        -- after the rewrites a call of an impl at a scalar may be left against the instance
        -- argument's method (`Codec<Scale>.decode` at `U16`), equal by `rfl`
        -- (`rfl` last: on goals with two large measures it can exceed the recursion depth,
        -- which `first` does not catch)
        s!"    first | (simp (config := \{ contextual := true }) only [{", ".intercalate (keyNames ++ outside)}]; done) | " ++
        (if projs.isEmpty then "" else
          s!"(simp (config := \{ contextual := true }) only [{", ".intercalate (keyNames ++ outside ++ projs)}]; done) | ") ++ "rfl | " ++
        s!"(simp (config := \{ contextual := true }) only [{", ".intercalate (keyNames ++ outside)}] <;> rfl)"]
      let _ := m
    let zeros := String.join (List.replicate targets.length "?_, ")
    out := out ++ [s!"/-- The instances of the recursive group of `{f.name}` equal their generics, by\n" ++
      "induction on the measure (SPEC-v3 §3.8). -/\n" ++
      s!"theorem {aux} : ∀ _n : Nat, {conj} := by\n  intro _n\n  induction _n with\n" ++
      s!"  | zero => refine ⟨{zeros}True.intro⟩ <;> intros <;> omega\n" ++
      s!"  | succ _n _ih =>\n  refine ⟨{zeros}True.intro⟩\n" ++ "\n".intercalate steps ++ "\n"]
    for ((m, isig, gsig, named), j) in targets.zipIdx do
      let xs := (binders m).map (·.1)
      let body := if xs.isEmpty then s!"exact ({aux} _){proj j} (Nat.lt_succ_self _)"
        else s!"funext {" ".intercalate xs}; exact ({aux} _){proj j} {" ".intercalate xs} (Nat.lt_succ_self _)"
      out := out ++ [s!"theorem {isig.lname}.mono : {isig.lname} = {gsig.lname}{named} := by\n  {body}\n"]
  return out

/-- The emitted model in parts, so that `clever prove` can hash what a proof depends on
(SPEC-v1 §11.4) and emit a skeleton without proof text. `render` joins them. -/
structure ModelParts where
  header  : String
  /-- Prelude text (the same for every program that uses the same features). -/
  prelude : String
  /-- Records, constants and functions. -/
  decls   : String
  laws    : List LawPart
  /-- Evaluation helpers and the closing of the namespace. -/
  tail    : String
  /-- The declarations of `decls` one by one, in the same order (`decls` is these under section
  titles): what `Proof.DepKey` selects from. Empty: not split. -/
  items   : List String := []

/-- The model file. `skeleton`: every proof replaced by `sorry` (the declarations the
compiler itself emits; `tools/proof_audit.lean` compares the real model against it). -/
def ModelParts.render (m : ModelParts) (skeleton : Bool := false) : String :=
  let sec (title : String) (xs : List String) : String :=
    if xs.isEmpty then "" else s!"/-! ## {title} -/\n\n" ++ "\n".intercalate xs ++ "\n"
  let laws := if skeleton then m.laws.map fun l => { l with unproved := true } else m.laws
  -- SPEC-v3 §4.7: an early law sits at its marker in the declarations
  let decls := (laws.filter (·.early)).foldl (fun d l =>
    d.replace s!"-- clever:law {l.lean}\n" (l.stmt ++ "\n" ++ l.theorem)) m.decls
  let laws := laws.filter (!·.early)
  m.header ++ "/-! ## Prelude -/\n\n" ++ m.prelude ++ "\n" ++ decls ++
    sec "Law statements" (laws.map fun l => if l.extra.isEmpty then l.stmt else l.stmt ++ "\n" ++ l.extra) ++
    sec "Laws" (laws.map (·.theorem)) ++ m.tail

/-- SPEC-v3 §4.4, §4.6: the members of the standard (world) capabilities run the host on
every target, but in the model each is its model function (state passing), so laws about
code over `&mut Out`, `&mut In`, .. are laws about their models (`Program.worldModels`). -/
def worldToModel (p : Core.Program) : Core.Program :=
  if p.worldModels.isEmpty then p else
  let callee : String → String := fun n => (p.worldModels.lookup n).getD n
  { p with
    funcs := (p.funcs.filter fun f => (p.worldModels.lookup f.name).isNone).map
      (Caps.substFunc id callee id id)
    laws := p.laws.map fun l => { l with claim := Caps.substE id callee id id l.claim } }

/-- SPEC-v3 §10.5: `suspend` functions, task bodies and scheduler operations are the
program fragment of concurrency; the model leaves them out (difftest reports their calls as
`skip: program fragment`), and models the logic they call as usual. Shared state (SPEC-v3
§10.12) is left out the same way: the members of a `locked class` (`clv$locked$..`) and every
function that uses `Atomic` or `Locked` state, directly or through a callee
(`Core.Effects.inferShared`). No law, contract or invariant may use them (`Core.Effects`), so
the laws of the rest of the file are modelled and proved as usual. -/
def dropSuspend (p : Core.Program) : Core.Program :=
  let p := worldToModel p
  -- generic definitions too: the model states each once beside its instances (`modelProgram`)
  let all := p.funcs ++ p.generics
  let shared : Std.HashSet String :=
    if all.any (·.name.startsWith "clv$locked$") || all.any (Core.Effects.localOf · |>.shared) then
      (Core.Effects.inferShared { p with funcs := all }).foldl (fun h (n, b) => if b then h.insert n else h) {}
    else {}
  if p.funcs.any (·.isSuspend) || !shared.isEmpty then
    { p with funcs := p.funcs.filter fun f => !f.isSuspend && !shared.contains f.name,
             generics := p.generics.filter fun f => !shared.contains f.name }
  else p

/-- `clever_eq_laws` (SPEC-v3 §3.4): the laws of an `Eq` impl whose `eq` is equality. Every
call `Eq.eq$T a b` of the goal is rewritten by `Eq.lawful$T` to `decide (a = b)`; what is left
is a fact about equality. -/
def preludeEqLaws : String := "open Lean Meta Elab Tactic in
/-- The laws of `Eq` for impls with a proven `Eq.lawful<T>` (SPEC-v3 §3.4). -/
elab \"clever_eq_laws\" : tactic => withMainContext do
  evalTactic (← `(tactic| intros))
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let env ← getEnv
  for c in t.getUsedConstants do
    if let .str p s := c then
      if s.startsWith \"Eq.eq$\" then
        let l := Name.str p (\"Eq.lawful$\" ++ String.ofList (s.toList.drop 6))
        if env.contains l then
          -- the theorem's type is the constant `l.stmt`: unfold it into a rewrite rule
          evalTactic (← `(tactic| have h := $(mkIdent l):ident; unfold $(mkIdent (l ++ `stmt)):ident at h; simp only [h]; clear h))
  evalTactic (← `(tactic| simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]))
  evalTactic (← `(tactic| first | decide | exact eq_comm | (simp_all; done) | (simp [eq_comm]; done)))
"

/-- The `Eq` and `Ord` impls of `String` and `Bytes` (`Clever/Prelude/ord_text.clv`), whose laws
`clever_text_laws` proves (SPEC-v3 §2.13, §3.4). -/
def textImplFns : List String := ["Eq.eq<String>", "Eq.eq<Bytes>", "Ord.compare<String>", "Ord.compare<Bytes>"]

/-- `clever_text_laws` (SPEC-v3 §2.13, §3.4): `==` of `String` / `Bytes` in the model is equality
of the bytes and `compareTo` their lexicographic order, proved once here for copies of the word
loops `Core.Elab.bufCompareSyntax` emits; the tactic rewrites the impls' `eq` and `compare` (the
same definitions) with these facts and closes the six laws with facts about lists. Emitted after
the rest of the prelude (it uses `loadLe64`, `loadBe64` and `loopNat`) for a program with
`textImplFns`. -/
def preludeText : String := "/-! ### `==` and `compareTo` of `String` and `Bytes` (SPEC-v3 §2.13)

In a model of a program with the impls of `Clever/Prelude/ord_text.clv`: their `eq` is
equality and their `compare` the lexicographic order of the bytes (`clvTextEq_spec`,
`clvTextCmp_spec`), so `clever_text_laws` proves their `Eq` and `Ord` laws. -/

theorem clv_if_t {α : Sort u} {c : Prop} [Decidable c] {x y : α} (h : c) : (if c then x else y) = x := by
  simp [h]

theorem clv_if_f {α : Sort u} {c : Prop} [Decidable c] {x y : α} (h : ¬ c) : (if c then x else y) = y := by
  simp [h]

/-- The bytes `==` and `compareTo` of `String` / `Bytes` look at: the first `size mod 2^64`
(the model's lengths are `UInt64.ofNat size`; every array a program builds is shorter). -/
def clvText (a : Array UInt8) : List UInt8 := a.toList.take (a.size % 18446744073709551616)

theorem clv_or_shift (acc b k : Nat) (h : acc < 2 ^ k) : acc ||| b * 2 ^ k = acc + b * 2 ^ k := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

theorem clv_u8_shift (x : UInt8) (k : Nat) (hk : k ≤ 56) :
    (x.toUInt64 <<< (UInt64.ofNat k)).toNat = x.toNat * 2 ^ k := by
  have hx := x.toNat_lt
  rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.toNat_ofNat']
  have hk' : k % 2 ^ 64 % 64 = k := by
    rw [Nat.mod_eq_of_lt (by have := Nat.lt_pow_self (n := k) (show 1 < 2 by decide); omega)]
    omega
  rw [hk', Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  have : 2 ^ k ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hk
  calc x.toNat * 2 ^ k < 256 * 2 ^ k := by apply Nat.mul_lt_mul_of_pos_right hx; exact Nat.two_pow_pos k
    _ ≤ 256 * 2 ^ 56 := Nat.mul_le_mul_left _ this
    _ = 2 ^ 64 := by decide

theorem loadLe64_toNat (a : Array UInt8) (off : Nat) : (loadLe64 a off).toNat =
    (a.getD off 0).toNat + (a.getD (off + 1) 0).toNat * 2 ^ 8 + (a.getD (off + 2) 0).toNat * 2 ^ 16 +
    (a.getD (off + 3) 0).toNat * 2 ^ 24 + (a.getD (off + 4) 0).toNat * 2 ^ 32 +
    (a.getD (off + 5) 0).toNat * 2 ^ 40 + (a.getD (off + 6) 0).toNat * 2 ^ 48 +
    (a.getD (off + 7) 0).toNat * 2 ^ 56 := by
  have b0 := (a.getD (off + 0) 0).toNat_lt
  have b1 := (a.getD (off + 1) 0).toNat_lt
  have b2 := (a.getD (off + 2) 0).toNat_lt
  have b3 := (a.getD (off + 3) 0).toNat_lt
  have b4 := (a.getD (off + 4) 0).toNat_lt
  have b5 := (a.getD (off + 5) 0).toNat_lt
  have b6 := (a.getD (off + 6) 0).toNat_lt
  have b7 := (a.getD (off + 7) 0).toNat_lt
  simp only [loadLe64, UInt64.toNat_or]
  rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, show (8 : UInt64) = UInt64.ofNat 8 from rfl,
    show (16 : UInt64) = UInt64.ofNat 16 from rfl, show (24 : UInt64) = UInt64.ofNat 24 from rfl,
    show (32 : UInt64) = UInt64.ofNat 32 from rfl, show (40 : UInt64) = UInt64.ofNat 40 from rfl,
    show (48 : UInt64) = UInt64.ofNat 48 from rfl, show (56 : UInt64) = UInt64.ofNat 56 from rfl]
  simp only [clv_u8_shift _ _ (by decide : (0 : Nat) ≤ 56), clv_u8_shift _ _ (by decide : (8 : Nat) ≤ 56),
    clv_u8_shift _ _ (by decide : (16 : Nat) ≤ 56), clv_u8_shift _ _ (by decide : (24 : Nat) ≤ 56),
    clv_u8_shift _ _ (by decide : (32 : Nat) ≤ 56), clv_u8_shift _ _ (by decide : (40 : Nat) ≤ 56),
    clv_u8_shift _ _ (by decide : (48 : Nat) ≤ 56), clv_u8_shift _ _ (by decide : (56 : Nat) ≤ 56)]
  simp only [Nat.add_zero] at b0 ⊢
  simp only [Nat.pow_zero, Nat.mul_one] at b0 ⊢
  simp (disch := omega) only [clv_or_shift]

/-- A `for` loop over `[i, i + n)` that breaks with `false` at the first `k` without `P k`. -/
theorem clv_loop_all {f : Nat → Bool → Except Trap (ForInStep Bool)} (P : Nat → Prop)
    [DecidablePred P] (i n : Nat)
    (hf : ∀ k r, i ≤ k → k < i + n → f k r = if P k then .ok (.yield r) else .ok (.done false))
    (r : Bool) : loopNat i n r f = .ok (r && decide (∀ k, k < n → P (i + k))) := by
  induction n generalizing i r with
  | zero =>
    have : (∀ k, k < 0 → P (i + k)) := fun k h => absurd h (Nat.not_lt_zero k)
    rw [decide_eq_true this, Bool.and_true]
    rfl
  | succ n ih =>
    rw [loopNat, hf i r (Nat.le_refl i) (by omega)]
    by_cases hp : P i
    · simp only [hp, ite_true, except_ok_bind]
      rw [ih (i + 1) (fun k r h1 h2 => hf k r (by omega) (by omega)) r]
      have e : (∀ k, k < n → P (i + 1 + k)) ↔ (∀ k, k < n + 1 → P (i + k)) := by
        constructor
        · intro h k hk
          by_cases hk0 : k = 0
          · subst hk0; simpa using hp
          · have := h (k - 1) (by omega); rwa [show i + 1 + (k - 1) = i + k by omega] at this
        · intro h k hk; have := h (k + 1) (by omega); rwa [show i + (k + 1) = i + 1 + k by omega] at this
      simp only [e]
    · simp only [hp, ite_false, except_ok_bind, except_pure_ok, Except.ok.injEq]
      have : ¬ (∀ k, k < n + 1 → P (i + k)) := fun h => hp (by simpa using h 0 (by omega))
      simp only [this, decide_false, Bool.and_false]

theorem clv_word_eq (a b : Array UInt8) (off : Nat) :
    loadLe64 a off = loadLe64 b off ↔ ∀ j, j < 8 → a.getD (off + j) 0 = b.getD (off + j) 0 := by
  constructor
  · intro h
    have hn := congrArg UInt64.toNat h
    rw [loadLe64_toNat, loadLe64_toNat] at hn
    have a0 := (a.getD off 0).toNat_lt
    have a1 := (a.getD (off + 1) 0).toNat_lt
    have a2 := (a.getD (off + 2) 0).toNat_lt
    have a3 := (a.getD (off + 3) 0).toNat_lt
    have a4 := (a.getD (off + 4) 0).toNat_lt
    have a5 := (a.getD (off + 5) 0).toNat_lt
    have a6 := (a.getD (off + 6) 0).toNat_lt
    have a7 := (a.getD (off + 7) 0).toNat_lt
    have b0 := (b.getD off 0).toNat_lt
    have b1 := (b.getD (off + 1) 0).toNat_lt
    have b2 := (b.getD (off + 2) 0).toNat_lt
    have b3 := (b.getD (off + 3) 0).toNat_lt
    have b4 := (b.getD (off + 4) 0).toNat_lt
    have b5 := (b.getD (off + 5) 0).toNat_lt
    have b6 := (b.getD (off + 6) 0).toNat_lt
    have b7 := (b.getD (off + 7) 0).toNat_lt
    simp only [Nat.reducePow] at *
    intro j hj
    apply UInt8.toNat_inj.mp
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      h | h | h | h | h | h | h | h <;> subst h <;> (try simp only [Nat.add_zero]) <;> omega
  · intro h
    simp only [loadLe64]
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem clvText_eq_iff (a b : Array UInt8) : clvText a = clvText b ↔
    UInt64.ofNat a.size = UInt64.ofNat b.size ∧
      ∀ k, k < (UInt64.ofNat a.size).toNat → a.getD k 0 = b.getD k 0 := by
  have ha : (UInt64.ofNat a.size).toNat = a.size % 18446744073709551616 := UInt64.toNat_ofNat' ..
  have hb : (UInt64.ofNat b.size).toNat = b.size % 18446744073709551616 := UInt64.toNat_ofNat' ..
  have hla : a.size % 18446744073709551616 ≤ a.size := Nat.mod_le ..
  have hlb : b.size % 18446744073709551616 ≤ b.size := Nat.mod_le ..
  rw [ha, ← UInt64.toNat_inj, ha, hb]
  unfold clvText
  constructor
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_take, Array.length_toList] at hl
    refine ⟨by omega, fun k hk => ?_⟩
    have := congrArg (fun l => l[k]?) h
    simp only [List.getElem?_take, hk, ite_true, Array.getElem?_toList] at this
    have hk2 : k < b.size % 18446744073709551616 := by omega
    simp only [hk2, ite_true] at this
    simp only [Array.getD_eq_getD_getElem?, this]
  · intro ⟨hn, h⟩
    apply List.ext_getElem
    · simp only [List.length_take, Array.length_toList]; omega
    · intro k h1 h2
      simp only [List.length_take, Array.length_toList] at h1 h2
      simp only [List.getElem_take, Array.getElem_toList]
      have := h k (by omega)
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : k < a.size),
        Array.getElem?_eq_getElem (by omega : k < b.size), Option.getD_some] at this
      exact this

/-- `this == other` of `String` and `Bytes` as the model emits it (the word loop of
`Core.Elab.bufCompareSyntax`; the `eq` of the impls in `Clever/Prelude/ord_text.clv`). A copy:
`clever_text_laws` uses `clvTextEq_spec` for an impl only if its `eq` is this definition. -/
def clvTextEq (this : (Array UInt8)) (other : (Array UInt8)) : Except Trap Bool := do
  let mut «cmp$r» : Bool := ((UInt64.ofNat this.size) == (UInt64.ofNat other.size))
  if (if «cmp$r» then (decide ((UInt64.ofNat this.size) ≥ (8 : UInt64))) else false) then
    for «cmp$w» in (Range64.mk (0 : UInt64) ((UInt64.ofNat this.size) / (8 : UInt64))) do
      let _t0 := («cmp$w» * (8 : UInt64)).toNat
      chkRange _t0 8 this.size
      let _t1 := («cmp$w» * (8 : UInt64)).toNat
      chkRange _t1 8 other.size
      if ((loadLe64 this _t0) != (loadLe64 other _t1)) then
        «cmp$r» := false
        break
    let mut _t6 : Bool := default
    if «cmp$r» then
      let _t2 ← U64.subC (UInt64.ofNat this.size) (8 : UInt64)
      let _t3 := _t2.toNat
      chkRange _t3 8 this.size
      let _t4 ← U64.subC (UInt64.ofNat this.size) (8 : UInt64)
      let _t5 := _t4.toNat
      chkRange _t5 8 other.size
      _t6 := ((loadLe64 this _t3) == (loadLe64 other _t5))
    else
      _t6 := false
    «cmp$r» := _t6
  else
    if «cmp$r» then
      for «cmp$i» in (Range64.mk (0 : UInt64) (UInt64.ofNat this.size)) do
        chkIdx «cmp$i».toNat this.size
        chkIdx «cmp$i».toNat other.size
        if ((aidxU this «cmp$i».toNat) != (aidxU other «cmp$i».toNat)) then
          «cmp$r» := false
          break
  pure «cmp$r»
theorem clvTextEq_spec (a b : Array UInt8) : clvTextEq a b = .ok (decide (clvText a = clvText b)) := by
  have forR (r : Range64) (x : Bool) (f : UInt64 → Bool → Except Trap (ForInStep Bool)) :
      forIn r x f = loopNat r.lo.toNat (r.hi.toNat - r.lo.toNat) x (fun i b => f (UInt64.ofNat i) b) := rfl
  have u0 : UInt64.toNat 0 = 0 := rfl
  have ha : (UInt64.ofNat a.size).toNat = a.size % 18446744073709551616 := UInt64.toNat_ofNat' ..
  have hla : a.size % 18446744073709551616 ≤ a.size := Nat.mod_le ..
  have hlb : b.size % 18446744073709551616 ≤ b.size := Nat.mod_le ..
  have hspec := clvText_eq_iff a b
  delta clvTextEq
  simp only [forR, u0, Nat.sub_zero]
  by_cases hNM : UInt64.ofNat a.size = UInt64.ofNat b.size
  · have hb : (UInt64.ofNat b.size).toNat = a.size % 18446744073709551616 := by rw [← hNM, ha]
    have hbs : b.size % 18446744073709551616 = a.size % 18446744073709551616 := by
      rw [← UInt64.toNat_ofNat', hb]
    simp only [hNM, beq_self_eq_true, ite_true]
    generalize hn : a.size % 18446744073709551616 = n at *
    by_cases h8 : UInt64.ofNat b.size ≥ 8
    · have h8' : 8 ≤ n := by
        simp only [ge_iff_le, UInt64.le_iff_toNat_le, hb] at h8; exact h8
      simp only [h8, decide_true, ite_true]
      have hd : (UInt64.ofNat b.size / 8).toNat = n / 8 := by rw [UInt64.toNat_div, hb]; rfl
      rw [hd]
      have hw : ∀ k, k < n / 8 → (UInt64.ofNat k * 8).toNat = k * 8 := by
        intro k hk
        rw [UInt64.toNat_mul, UInt64.toNat_ofNat']
        simp only [UInt64.reduceToNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [clv_loop_all (fun k => loadLe64 a (k * 8) = loadLe64 b (k * 8)) 0 (n / 8) (by
        intro k r _ hk
        rw [hw k (by omega)]
        have c1 : chkRange (k * 8) 8 a.size = .ok () := by simp only [chkRange]; rw [clv_if_t (by omega)]
        have c2 : chkRange (k * 8) 8 b.size = .ok () := by simp only [chkRange]; rw [clv_if_t (by omega)]
        rw [c1, c2]
        by_cases he : loadLe64 a (k * 8) = loadLe64 b (k * 8)
        · simp [he]
        · simp [he])]
      have hs : U64.subC (UInt64.ofNat b.size) 8 = .ok (UInt64.ofNat b.size - 8) := by
        simp only [U64.subC]
        rw [clv_if_f (by simp only [UInt64.lt_iff_toNat_lt, hb, UInt64.reduceToNat]; omega)]
      have hs' : (UInt64.ofNat b.size - 8).toNat = n - 8 := by
        rw [UInt64.toNat_sub_of_le _ _ (by simp only [UInt64.le_iff_toNat_le, hb, UInt64.reduceToNat]; omega), hb]
        rfl
      have c1 : chkRange (n - 8) 8 a.size = .ok () := by simp only [chkRange]; rw [clv_if_t (by omega)]
      have c2 : chkRange (n - 8) 8 b.size = .ok () := by simp only [chkRange]; rw [clv_if_t (by omega)]
      simp only [Nat.zero_add]
      by_cases hall : ∀ k, k < n / 8 → loadLe64 a (k * 8) = loadLe64 b (k * 8)
      · have hd' := decide_eq_true hall
        simp only [hd', Bool.true_and, ite_true, hs, hs', c1, c2, except_ok_bind, except_pure_ok, Except.ok.injEq]
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq, hspec, ha, hNM, true_and]
        constructor
        · intro hl k hk
          by_cases hk2 : k < n / 8 * 8
          · have := (clv_word_eq a b (k / 8 * 8)).mp (hall (k / 8) (by omega)) (k % 8) (by omega)
            rwa [show k / 8 * 8 + k % 8 = k by omega] at this
          · have := (clv_word_eq a b (n - 8)).mp hl (k - (n - 8)) (by omega)
            rwa [show n - 8 + (k - (n - 8)) = k by omega] at this
        · intro h; exact (clv_word_eq a b (n - 8)).mpr (fun j hj => h _ (by omega))
      · have hd' := decide_eq_false hall
        simp only [hd', Bool.true_and, except_ok_bind, Bool.false_eq_true, ite_false, except_pure_ok,
          Except.ok.injEq]
        symm
        simp only [decide_eq_false_iff_not, hspec, ha, hNM, true_and]
        rw [hb]
        intro h
        exact hall (fun k hk => (clv_word_eq a b (k * 8)).mpr (fun j hj => h _ (by omega)))
    · have h8' : n < 8 := by
        simp only [ge_iff_le, UInt64.le_iff_toNat_le, hb, UInt64.reduceToNat, Nat.not_le] at h8; exact h8
      simp only [h8, decide_false, ite_false, Bool.false_eq_true, ite_true]
      rw [← hNM, ha]
      rw [clv_loop_all (fun k => aidxU a k = aidxU b k) 0 n (by
        intro k r _ hk
        have hk' : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        rw [hk']
        have c1 : chkIdx k a.size = .ok () := by simp only [chkIdx]; rw [clv_if_t (by omega)]
        have c2 : chkIdx k b.size = .ok () := by simp only [chkIdx]; rw [clv_if_t (by omega)]
        rw [c1, c2]
        by_cases he : aidxU a k = aidxU b k
        · simp only [he, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true, except_ok_bind, except_pure_ok]
        · simp only [he, ite_false, except_ok_bind, except_pure_ok]
          rw [clv_if_t (by simpa using he)])]
      simp only [except_ok_bind, except_pure_ok, Bool.true_and, hspec, ha, true_and, Nat.zero_add, Except.ok.injEq]
      simp only [hNM, true_and, aidxU]
      rfl
  · have hne : (UInt64.ofNat a.size == UInt64.ofNat b.size) = false := by simpa using hNM
    simp only [hne, Bool.false_eq_true, ite_false, except_pure_ok, Except.ok.injEq]
    simp [hspec, hNM]

/-- Lexicographic order of byte lists (bytewise, so codepoint order for UTF-8). -/
def clvLex : List UInt8 → List UInt8 → _root_.Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => if x < y then .lt else if y < x then .gt else clvLex xs ys

/-- The code `compareTo` gives an ordering: -1, 0 or 1. -/
def clvCode : _root_.Ordering → BitVec 32
  | .lt => 4294967295#32
  | .eq => 0#32
  | .gt => 1#32

/-- An ordering as `lt`, `eq` or `gt` of the result type of `compare`. -/
def clvOrd {O : Type} (lt eq gt : O) : _root_.Ordering → O
  | .lt => lt
  | .eq => eq
  | .gt => gt

/-- The big-endian value of the `k` bytes of `a` from `off`. -/
def clvBe (a : Array UInt8) (off : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (a.getD off 0).toNat * 256 ^ k + clvBe a (off + 1) k

theorem clvBe_lt (a : Array UInt8) (off k : Nat) : clvBe a off k < 256 ^ k := by
  induction k generalizing off with
  | zero => simp [clvBe]
  | succ k ih =>
    have hx := (a.getD off 0).toNat_lt
    have hr := ih (off + 1)
    show (a.getD off 0).toNat * 256 ^ k + clvBe a (off + 1) k < 256 ^ (k + 1)
    have : ((a.getD off 0).toNat + 1) * 256 ^ k ≤ 256 * 256 ^ k :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ k)]
    omega

theorem clv_digit_lt (x y P r s : Nat) (h : x < y) (hr : r < P) : x * P + r < y * P + s := by
  have := Nat.mul_le_mul_right P (show x + 1 ≤ y by omega)
  rw [Nat.succ_mul] at this
  omega

theorem clv_or_low (x y k : Nat) (hx : x % 2 ^ k = 0) (hy : y < 2 ^ k) : x ||| y = x + y := by
  have : x = 2 ^ k * (x / 2 ^ k) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)).symm
  rw [this, ← Nat.two_pow_add_eq_or_of_lt hy]

theorem clv_or_byte (x b j : Nat) (hx : x % 2 ^ (j + 8) = 0) (hb : b < 2 ^ 8) :
    x ||| b * 2 ^ j = x + b * 2 ^ j :=
  clv_or_low x _ (j + 8) hx (by rw [Nat.pow_add, Nat.mul_comm (2 ^ j)]; exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos j))

theorem clv_or_byte0 (x b : Nat) (hx : x % 2 ^ 8 = 0) (hb : b < 2 ^ 8) : x ||| b = x + b :=
  clv_or_low x b 8 hx hb

theorem loadBe64_toNat (a : Array UInt8) (off : Nat) : (loadBe64 a off).toNat = clvBe a off 8 := by
  have b0 := (a.getD (off + 0) 0).toNat_lt
  have b1 := (a.getD (off + 1) 0).toNat_lt
  have b2 := (a.getD (off + 2) 0).toNat_lt
  have b3 := (a.getD (off + 3) 0).toNat_lt
  have b4 := (a.getD (off + 4) 0).toNat_lt
  have b5 := (a.getD (off + 5) 0).toNat_lt
  have b6 := (a.getD (off + 6) 0).toNat_lt
  have b7 := (a.getD (off + 7) 0).toNat_lt
  simp only [loadBe64, UInt64.toNat_or]
  rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, show (8 : UInt64) = UInt64.ofNat 8 from rfl,
    show (16 : UInt64) = UInt64.ofNat 16 from rfl, show (24 : UInt64) = UInt64.ofNat 24 from rfl,
    show (32 : UInt64) = UInt64.ofNat 32 from rfl, show (40 : UInt64) = UInt64.ofNat 40 from rfl,
    show (48 : UInt64) = UInt64.ofNat 48 from rfl, show (56 : UInt64) = UInt64.ofNat 56 from rfl]
  simp only [clv_u8_shift _ _ (by decide : (0 : Nat) ≤ 56), clv_u8_shift _ _ (by decide : (8 : Nat) ≤ 56),
    clv_u8_shift _ _ (by decide : (16 : Nat) ≤ 56), clv_u8_shift _ _ (by decide : (24 : Nat) ≤ 56),
    clv_u8_shift _ _ (by decide : (32 : Nat) ≤ 56), clv_u8_shift _ _ (by decide : (40 : Nat) ≤ 56),
    clv_u8_shift _ _ (by decide : (48 : Nat) ≤ 56), clv_u8_shift _ _ (by decide : (56 : Nat) ≤ 56)]
  simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at b0 ⊢
  simp (disch := omega) only [clv_or_byte, clv_or_byte0]
  simp only [clvBe, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, Nat.reducePow, Nat.mul_one]

theorem clvLex_cons (x y : UInt8) (xs ys : List UInt8) :
    clvLex (x :: xs) (y :: ys) = if x < y then .lt else if y < x then .gt else clvLex xs ys := rfl

/-- One byte of the lexicographic comparison of two suffixes. -/
theorem clvLex_drop (X Y : List UInt8) (j : Nat) (hx : j < X.length) (hy : j < Y.length) :
    clvLex (X.drop j) (Y.drop j) =
      if X[j] < Y[j] then .lt else if Y[j] < X[j] then .gt else clvLex (X.drop (j + 1)) (Y.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hx, List.drop_eq_getElem_cons hy, clvLex_cons]

theorem clvText_length (a : Array UInt8) : (clvText a).length = (UInt64.ofNat a.size).toNat := by
  simp only [clvText, List.length_take, Array.length_toList, UInt64.toNat_ofNat']
  have := Nat.mod_le a.size 18446744073709551616
  omega

theorem clvText_get (a : Array UInt8) (j : Nat) (h : j < (clvText a).length) :
    (clvText a)[j] = a.getD j 0 := by
  have h2 : j < a.size := by
    rw [clvText_length, UInt64.toNat_ofNat'] at h
    have := Nat.mod_le a.size (2 ^ 64); omega
  simp only [clvText, List.getElem_take, Array.getElem_toList, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem h2, Option.getD_some]

/-- `k` bytes of the comparison at once, as their big-endian values. -/
theorem clvLex_be (a b : Array UInt8) (off k : Nat)
    (ha : off + k ≤ (clvText a).length) (hb : off + k ≤ (clvText b).length) :
    clvLex ((clvText a).drop off) ((clvText b).drop off) =
      if clvBe a off k < clvBe b off k then .lt else if clvBe b off k < clvBe a off k then .gt
      else clvLex ((clvText a).drop (off + k)) ((clvText b).drop (off + k)) := by
  induction k generalizing off with
  | zero => simp [clvBe]
  | succ k ih =>
    rw [clvLex_drop _ _ off (by omega) (by omega), clvText_get a off (by omega), clvText_get b off (by omega),
      ih (off + 1) (by omega) (by omega)]
    rw [show off + 1 + k = off + (k + 1) by omega]
    have ra := clvBe_lt a (off + 1) k
    have rb := clvBe_lt b (off + 1) k
    show _ = if (a.getD off 0).toNat * 256 ^ k + clvBe a (off + 1) k <
        (b.getD off 0).toNat * 256 ^ k + clvBe b (off + 1) k then _ else
      if (b.getD off 0).toNat * 256 ^ k + clvBe b (off + 1) k <
        (a.getD off 0).toNat * 256 ^ k + clvBe a (off + 1) k then _ else _
    by_cases h1 : a.getD off 0 < b.getD off 0
    · have := clv_digit_lt _ _ (256 ^ k) _ (clvBe b (off + 1) k) (UInt8.lt_iff_toNat_lt.mp h1) ra
      simp only [h1, ite_true, this]
    by_cases h2 : b.getD off 0 < a.getD off 0
    · have := clv_digit_lt _ _ (256 ^ k) _ (clvBe a (off + 1) k) (UInt8.lt_iff_toNat_lt.mp h2) rb
      have : ¬ ((a.getD off 0).toNat * 256 ^ k + clvBe a (off + 1) k <
          (b.getD off 0).toNat * 256 ^ k + clvBe b (off + 1) k) := by omega
      simp only [h1, h2, ite_true, ite_false, this, ‹_ < _›]
    have he : a.getD off 0 = b.getD off 0 := by
      apply UInt8.toNat_inj.mp
      simp only [UInt8.lt_iff_toNat_lt] at h1 h2; omega
    have h3 : ¬ (b.getD off 0 < b.getD off 0) := he ▸ h1
    simp only [h1, h2, h3, ite_false, he, Nat.add_lt_add_iff_left]

/-- A loop that either keeps an invariant to its end or stops with a result that is `Done`. -/
theorem clv_loop_find {β : Type} {f : Nat → β → Except Trap (ForInStep β)} (Inv : Nat → β → Prop)
    (Done : β → Prop) (i n : Nat) (b : β) (h0 : Inv i b)
    (hf : ∀ k b, i ≤ k → k < i + n → Inv k b →
      (∃ b', f k b = .ok (.yield b') ∧ Inv (k + 1) b') ∨ (∃ b', f k b = .ok (.done b') ∧ Done b')) :
    ∃ b', loopNat i n b f = .ok b' ∧ (Inv (i + n) b' ∨ Done b') := by
  induction n generalizing i b with
  | zero => exact ⟨b, rfl, .inl (by simpa using h0)⟩
  | succ n ih =>
    rcases hf i b (Nat.le_refl i) (by omega) h0 with ⟨b', hb, hi⟩ | ⟨b', hb, hd⟩
    · obtain ⟨c, hc, hr⟩ := ih (i + 1) b' hi (fun k b h1 h2 => hf k b (by omega) (by omega))
      refine ⟨c, ?_, by rwa [show i + (n + 1) = i + 1 + n by omega]⟩
      rw [loopNat, hb, except_ok_bind]; exact hc
    · exact ⟨b', by rw [loopNat, hb, except_ok_bind]; rfl, .inr hd⟩

theorem clv_loop_find' {β : Type} {f : Nat → β → Except Trap (ForInStep β)} (Inv : Nat → β → Prop)
    (Done : β → Prop) (P : β → Prop) (i n : Nat) (b : β) (h0 : Inv i b)
    (hf : ∀ k b, i ≤ k → k < i + n → Inv k b →
      (∃ b', f k b = .ok (.yield b') ∧ Inv (k + 1) b') ∨ (∃ b', f k b = .ok (.done b') ∧ Done b'))
    (hend : ∀ b, Inv (i + n) b → P b) (hdone : ∀ b, Done b → P b) :
    ∃ b', loopNat i n b f = .ok b' ∧ P b' := by
  obtain ⟨b', h, h'⟩ := clv_loop_find Inv Done i n b h0 hf
  exact ⟨b', h, h'.elim (hend b') (hdone b')⟩

/-- Where one list is used up: the comparison is the lengths'. -/
theorem clvLex_end (X Y : List UInt8) :
    clvLex (X.drop (min X.length Y.length)) (Y.drop (min X.length Y.length)) =
      if X.length < Y.length then .lt else if X.length > Y.length then .gt else .eq := by
  by_cases h1 : X.length < Y.length
  · rw [Nat.min_eq_left (by omega), List.drop_length, List.drop_eq_getElem_cons h1]
    simp only [h1, ite_true]; rfl
  by_cases h2 : X.length > Y.length
  · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_eq_getElem_cons h2]
    simp only [h1, h2, ite_true, ite_false]; rfl
  · rw [Nat.min_eq_left (by omega), List.drop_length, List.drop_of_length_le (by omega)]
    simp only [h1, h2, ite_false]; rfl

theorem clv_bind_of {α β : Type} {x : Except Trap α} {k : α → Except Trap β} {r : Except Trap β}
    (P : α → Prop) (hx : ∃ a, x = .ok a ∧ P a) (hk : ∀ a, P a → k a = r) : x >>= k = r := by
  obtain ⟨a, rfl, h⟩ := hx; exact hk a h

theorem clv_code_map {O : Type} (lt eq gt : O) (o : _root_.Ordering) :
    (if (clvCode o).slt 0#32 = true then lt else if (clvCode o == 0#32) = true then eq else gt) =
      clvOrd lt eq gt o := by
  cases o <;> rfl

theorem clv_code_ne (o : _root_.Ordering) (h : o ≠ .eq) : clvCode o ≠ 0#32 := by
  cases o <;> simp_all [clvCode]

/-- `compare` of the `String` and `Bytes` impls (`Clever/Prelude/ord_text.clv`): the word loop of
`this.compareTo(other)` (`Core.Elab.bufCompareSyntax`) and the `Ordering` of its sign, for any
result type (the impls return the program's enum `Ordering`). A copy, as `clvTextEq`. -/
def clvTextCmp {O : Type} (lt eq gt : O) (this : (Array UInt8)) (other : (Array UInt8)) : Except Trap O := do
  let mut «cmp$s» : UInt64 := (0 : UInt64)
  let «cmp$n» : UInt64 := (if (decide ((UInt64.ofNat this.size) < (UInt64.ofNat other.size))) then (UInt64.ofNat this.size) else (UInt64.ofNat other.size))
  let mut «cmp$r» : (BitVec 32) := (0#32)
  for «cmp$k» in (Range64.mk (0 : UInt64) («cmp$n» / (8 : UInt64))) do
    let _t0 := ((8 : UInt64) * «cmp$k»).toNat
    chkRange _t0 8 this.size
    let «cmp$x» : UInt64 := (loadBe64 this _t0)
    let _t1 := ((8 : UInt64) * «cmp$k»).toNat
    chkRange _t1 8 other.size
    let «cmp$y» : UInt64 := (loadBe64 other _t1)
    if («cmp$x» != «cmp$y») then
      «cmp$r» := (if (decide («cmp$x» < «cmp$y»)) then (4294967295#32) else (1#32))
      break
    let _t2 ← U64.addC «cmp$s» (8 : UInt64)
    «cmp$s» := _t2
  if («cmp$r» == (0#32)) then
    for «cmp$i» in (Range64.mk «cmp$s» «cmp$n») do
      chkIdx «cmp$i».toNat this.size
      chkIdx «cmp$i».toNat other.size
      if ((aidxU this «cmp$i».toNat) != (aidxU other «cmp$i».toNat)) then
        chkIdx «cmp$i».toNat this.size
        chkIdx «cmp$i».toNat other.size
        «cmp$r» := (if (decide ((aidxU this «cmp$i».toNat) < (aidxU other «cmp$i».toNat))) then (4294967295#32) else (1#32))
        break
  if («cmp$r» == (0#32)) then
    «cmp$r» := (if (decide ((UInt64.ofNat this.size) < (UInt64.ofNat other.size))) then (4294967295#32) else (if (decide ((UInt64.ofNat this.size) > (UInt64.ofNat other.size))) then (1#32) else (0#32)))
  let c : (BitVec 32) := «cmp$r»
  pure (if (BitVec.slt c (0#32)) then lt else (if (c == (0#32)) then eq else gt))
theorem clvTextCmp_spec {O : Type} (lt eq gt : O) (a b : Array UInt8) :
    clvTextCmp lt eq gt a b = .ok (clvOrd lt eq gt (clvLex (clvText a) (clvText b))) := by
  have forR {β : Type} (r : Range64) (x : β) (f : UInt64 → β → Except Trap (ForInStep β)) :
      forIn r x f = loopNat r.lo.toNat (r.hi.toNat - r.lo.toNat) x (fun i b => f (UInt64.ofNat i) b) := rfl
  have u0 : UInt64.toNat 0 = 0 := rfl
  have la := clvText_length a
  have lb := clvText_length b
  have sa : (UInt64.ofNat a.size).toNat ≤ a.size := by rw [UInt64.toNat_ofNat']; exact Nat.mod_le ..
  have sb : (UInt64.ofNat b.size).toNat ≤ b.size := by rw [UInt64.toNat_ofNat']; exact Nat.mod_le ..
  have na := (UInt64.ofNat a.size).toNat_lt
  have hn : (if decide (UInt64.ofNat a.size < UInt64.ofNat b.size) = true then UInt64.ofNat a.size
      else UInt64.ofNat b.size).toNat = min (clvText a).length (clvText b).length := by
    rw [la, lb]
    by_cases h : UInt64.ofNat a.size < UInt64.ofNat b.size
    · simp only [h, decide_true, ite_true]; rw [UInt64.lt_iff_toNat_lt] at h; omega
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rw [UInt64.lt_iff_toNat_lt] at h; omega
  have hlen : (UInt64.ofNat a.size < UInt64.ofNat b.size) ↔ (clvText a).length < (clvText b).length := by
    rw [la, lb, UInt64.lt_iff_toNat_lt]
  have hlen' : (UInt64.ofNat a.size > UInt64.ofNat b.size) ↔ (clvText a).length > (clvText b).length := by
    rw [la, lb, gt_iff_lt, UInt64.lt_iff_toNat_lt]
  delta clvTextCmp
  simp only [forR, u0, Nat.sub_zero, UInt64.toNat_div, hn, UInt64.reduceToNat]
  generalize hm : min (clvText a).length (clvText b).length = n
  have hna : n ≤ (clvText a).length := by omega
  have hnb : n ≤ (clvText b).length := by omega
  have hn64 : n < 18446744073709551616 := by omega
  -- the comparison of the suffixes from j
  let G := fun j => clvLex ((clvText a).drop j) ((clvText b).drop j)
  have hG0 : clvLex (clvText a) (clvText b) = G 0 := by simp only [G, List.drop_zero]
  rw [hG0]
  have word : ∀ k, 8 * k + 8 ≤ n →
      G (8 * k) = if loadBe64 a (8 * k) < loadBe64 b (8 * k) then .lt
        else if loadBe64 b (8 * k) < loadBe64 a (8 * k) then .gt else G (8 * k + 8) := by
    intro k hk
    simp only [G, UInt64.lt_iff_toNat_lt, loadBe64_toNat]
    exact clvLex_be a b (8 * k) 8 (by omega) (by omega)
  have byte : ∀ k, k < n →
      G k = if aidxU a k < aidxU b k then .lt else if aidxU b k < aidxU a k then .gt else G (k + 1) := by
    intro k hk
    simp only [G, aidxU]
    rw [clvLex_drop _ _ k (by omega) (by omega), clvText_get a k (by omega), clvText_get b k (by omega)]
    rfl
  have code_ne : ∀ o : _root_.Ordering, o ≠ .eq → clvCode o ≠ 0#32 := clv_code_ne
  apply clv_bind_of (fun st => (st.2 = 0#32 ∧ st.1 = UInt64.ofNat (8 * (n / 8)) ∧ G 0 = G (8 * (n / 8))) ∨
    (st.2 = clvCode (G 0) ∧ G 0 ≠ .eq))
  · refine clv_loop_find' (fun k st => st.1 = UInt64.ofNat (8 * k) ∧ st.2 = 0#32 ∧ G 0 = G (8 * k))
      (fun st => st.2 = clvCode (G 0) ∧ G 0 ≠ .eq) _ 0 (n / 8) _ ⟨rfl, rfl, rfl⟩ ?_
      (fun st h => .inl ⟨h.2.1, by simpa using h.1, by simpa using h.2.2⟩) (fun st h => .inr h)
    intro k st _ hk ⟨h1, h2, h3⟩
    simp only [Nat.zero_add] at hk
    have hk8 : (8 * UInt64.ofNat k).toNat = 8 * k := by
      rw [UInt64.toNat_mul, UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
    have c1 : chkRange (8 * k) 8 a.size = .ok () := by simp only [chkRange]; rw [clv_if_t (by omega)]
    have c2 : chkRange (8 * k) 8 b.size = .ok () := by simp only [chkRange]; rw [clv_if_t (by omega)]
    have hw := word k (by omega)
    simp only [hk8, c1, c2, except_ok_bind]
    by_cases he : loadBe64 a (8 * k) = loadBe64 b (8 * k)
    · left
      have hadd : U64.addC st.1 8 = .ok (UInt64.ofNat (8 * (k + 1))) := by
        rw [h1]
        simp only [U64.addC, BitVec.uaddOverflow, UInt64.toNat_toBitVec, UInt64.toNat_ofNat',
          UInt64.reduceToNat]
        rw [clv_if_f (by simp only [decide_eq_true_eq]; omega)]
        congr 1
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; simp only [UInt64.reduceToNat]; omega
      refine ⟨(UInt64.ofNat (8 * (k + 1)), st.2), ?_, rfl, h2, ?_⟩
      · simp only [he, bne_self_eq_false, Bool.false_eq_true, ite_false, hadd, except_ok_bind, except_pure_ok]
      · rw [h3, hw]; simp only [he, UInt64.lt_irrefl, ite_false]; rfl
    · right
      have hne : (loadBe64 a (8 * k) != loadBe64 b (8 * k)) = true := by simpa using he
      refine ⟨(st.1, if decide (loadBe64 a (8 * k) < loadBe64 b (8 * k)) = true then 4294967295#32 else 1#32),
        by simp only [hne, ite_true, except_pure_ok], ?_⟩
      have hG : G 0 = if loadBe64 a (8 * k) < loadBe64 b (8 * k) then .lt else .gt := by
        rw [h3, hw]
        by_cases hl : loadBe64 a (8 * k) < loadBe64 b (8 * k)
        · simp only [hl, ite_true]
        · have : loadBe64 b (8 * k) < loadBe64 a (8 * k) := by
            simp only [UInt64.lt_iff_toNat_lt] at hl ⊢
            have hne' : (loadBe64 a (8 * k)).toNat ≠ (loadBe64 b (8 * k)).toNat :=
              fun h => he (UInt64.toNat_inj.mp h)
            omega
          simp only [hl, this, ite_true, ite_false]
      by_cases hl : loadBe64 a (8 * k) < loadBe64 b (8 * k)
      · simp only [hG, hl, decide_true, ite_true]; exact ⟨rfl, by decide⟩
      · simp only [hG, hl, decide_false, Bool.false_eq_true, ite_false]; exact ⟨rfl, by decide⟩
  intro st hst
  rcases hst with ⟨h2, h1, h3⟩ | ⟨h1, h2⟩
  · have hs : st.1.toNat = 8 * (n / 8) := by rw [h1, UInt64.toNat_ofNat']; omega
    simp only [h2, beq_self_eq_true, ite_true, hs]
    apply clv_bind_of (fun r => (r = 0#32 ∧ G 0 = G n) ∨ (r = clvCode (G 0) ∧ G 0 ≠ .eq))
    · refine clv_loop_find' (fun k r => r = 0#32 ∧ G 0 = G k) (fun r => r = clvCode (G 0) ∧ G 0 ≠ .eq) _
        (8 * (n / 8)) (n - 8 * (n / 8)) _ ⟨rfl, h3⟩ ?_
        (fun r h => .inl ⟨h.1, by rw [show 8 * (n / 8) + (n - 8 * (n / 8)) = n by omega] at h; exact h.2⟩)
        (fun r h => .inr h)
      intro k r hk1 hk ⟨hr1, hr2⟩
      have hkn : k < n := by omega
      have hk' : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat']; omega
      have c1 : chkIdx k a.size = .ok () := by simp only [chkIdx]; rw [clv_if_t (by omega)]
      have c2 : chkIdx k b.size = .ok () := by simp only [chkIdx]; rw [clv_if_t (by omega)]
      have hb := byte k hkn
      simp only [hk', c1, c2, except_ok_bind]
      by_cases he : aidxU a k = aidxU b k
      · left
        refine ⟨r, ?_, hr1, ?_⟩
        · simp only [he, bne_self_eq_false, Bool.false_eq_true, ite_false, except_pure_ok]
        · rw [hr2, hb]; simp only [he, UInt8.lt_irrefl, ite_false]
      · right
        have hne : (aidxU a k != aidxU b k) = true := by simpa using he
        refine ⟨if decide (aidxU a k < aidxU b k) = true then 4294967295#32 else 1#32,
          by simp only [hne, ite_true, except_ok_bind, except_pure_ok], ?_⟩
        have hG : G 0 = if aidxU a k < aidxU b k then .lt else .gt := by
          rw [hr2, hb]
          by_cases hl : aidxU a k < aidxU b k
          · simp only [hl, ite_true]
          · have : aidxU b k < aidxU a k := by
              simp only [UInt8.lt_iff_toNat_lt] at hl ⊢
              have hne' : (aidxU a k).toNat ≠ (aidxU b k).toNat := fun h => he (UInt8.toNat_inj.mp h)
              omega
            simp only [hl, this, ite_true, ite_false]
        by_cases hl : aidxU a k < aidxU b k
        · simp only [hG, hl, decide_true, ite_true]; exact ⟨rfl, by decide⟩
        · simp only [hG, hl, decide_false, Bool.false_eq_true, ite_false]; exact ⟨rfl, by decide⟩
    intro r hr
    rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · have hend : G n = if (clvText a).length < (clvText b).length then .lt
          else if (clvText a).length > (clvText b).length then .gt else .eq := by
        simp only [G, ← hm]; exact clvLex_end _ _
      have hcode : (if decide (UInt64.ofNat a.size < UInt64.ofNat b.size) = true then 4294967295#32
          else if decide (UInt64.ofNat a.size > UInt64.ofNat b.size) = true then 1#32 else 0#32) =
          clvCode (G 0) := by
        rw [hr2, hend]
        by_cases l1 : (clvText a).length < (clvText b).length
        · simp only [hlen, l1, decide_true, ite_true]; rfl
        · by_cases l2 : (clvText a).length > (clvText b).length
          · simp only [hlen, hlen', l1, l2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true]; rfl
          · simp only [hlen, hlen', l1, l2, decide_false, ite_false, Bool.false_eq_true]; rfl
      simp only [hr1, beq_self_eq_true, ite_true, hcode, except_pure_ok, clv_code_map]
    · have hz : (clvCode (G 0) == 0#32) = false := by simpa using code_ne _ hr2
      simp only [hr1]
      rw [clv_code_map]
      simp only [hz, Bool.false_eq_true, ite_false, except_pure_ok]
  · have hz : (clvCode (G 0) == 0#32) = false := by simpa using code_ne _ h2
    simp only [h1]
    rw [clv_code_map]
    simp only [hz, Bool.false_eq_true, ite_false, except_pure_ok]

theorem clvLex_eq_iff (x y : List UInt8) : clvLex x y = .eq ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [clvLex]
  | cons u us ih =>
    cases y with
    | nil => simp [clvLex]
    | cons v vs =>
      rw [clvLex_cons]
      by_cases h1 : u < v
      · simp only [h1, ite_true, reduceCtorEq, false_iff, List.cons.injEq, not_and]
        intro he; subst he; exact absurd h1 (UInt8.lt_irrefl u)
      by_cases h2 : v < u
      · simp only [h1, h2, ite_true, ite_false, reduceCtorEq, false_iff, List.cons.injEq, not_and]
        intro he; subst he; exact absurd h2 (UInt8.lt_irrefl u)
      have he : u = v := by
        apply UInt8.toNat_inj.mp; simp only [UInt8.lt_iff_toNat_lt] at h1 h2; omega
      subst he
      have h3 : ¬ u < u := UInt8.lt_irrefl u
      simp only [h3, ite_false, ih, List.cons.injEq, true_and]

theorem clvLex_swap (x y : List UInt8) : clvLex y x = (clvLex x y).swap := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons u us ih =>
    cases y with
    | nil => rfl
    | cons v vs =>
      rw [clvLex_cons, clvLex_cons]
      by_cases h1 : u < v
      · have h2 : ¬ v < u := by simp only [UInt8.lt_iff_toNat_lt] at h1 ⊢; omega
        simp only [h1, h2, ite_true, ite_false]; rfl
      by_cases h2 : v < u
      · simp only [h1, h2, ite_true, ite_false]; rfl
      simp only [h1, h2, ite_false, ih]

theorem clvLex_trans (x y z : List UInt8) (h1 : clvLex x y ≠ .gt) (h2 : clvLex y z ≠ .gt) :
    clvLex x z ≠ .gt := by
  induction x generalizing y z with
  | nil => cases z <;> simp [clvLex]
  | cons u us ih =>
    cases y with
    | nil => exact absurd rfl h1
    | cons v vs =>
      cases z with
      | nil => exact absurd rfl h2
      | cons w ws =>
        rw [clvLex_cons] at h1 h2 ⊢
        simp only [UInt8.lt_iff_toNat_lt] at h1 h2 ⊢
        have hv := UInt8.toNat_inj (a := u) (b := v)
        have hw := UInt8.toNat_inj (a := v) (b := w)
        by_cases a1 : u.toNat < v.toNat
        · by_cases b1 : v.toNat < w.toNat
          · simp only [show u.toNat < w.toNat by omega, ite_true]; exact fun h => nomatch h
          by_cases b2 : w.toNat < v.toNat
          · simp only [b1, b2, ite_true, ite_false] at h2; exact absurd rfl h2
          simp only [show u.toNat < w.toNat by omega, ite_true]; exact fun h => nomatch h
        by_cases a2 : v.toNat < u.toNat
        · simp only [a1, a2, ite_true, ite_false] at h1; exact absurd rfl h1
        have huv : u = v := UInt8.toNat_inj.mp (by omega)
        subst huv
        simp only [a1, a2, ite_false] at h1
        by_cases b1 : u.toNat < w.toNat
        · simp only [b1, ite_true]; exact fun h => nomatch h
        by_cases b2 : w.toNat < u.toNat
        · simp only [b1, b2, ite_true, ite_false] at h2; exact absurd rfl h2
        simp only [b1, b2, ite_false] at h2 ⊢
        exact ih vs ws h1 h2

theorem clv_ite_ok {α : Type} (c : Prop) [Decidable c] (x y : α) :
    (if c then (Except.ok x : Except Trap α) else Except.ok y) = Except.ok (if c then x else y) := by
  split <;> rfl

/-- `orderingIs(o, k)` of `Clever/Prelude/ord.clv` on an ordering (`clever_text_laws` rewrites
the program's `orderingIs` of `clvOrd` to it). -/
def clvIs (o : _root_.Ordering) (k : UInt8) : Bool :=
  match o with
  | .lt => k == 0
  | .eq => k == 1
  | .gt => k == 2

/-! The six laws once `clever_text_laws` has rewritten `eq`, `compare` and `orderingIs`: facts
about lists, in the form the model's law statements take. -/

theorem clv_law_symmetric (x y : List UInt8) : (decide (x = y) == decide (y = x)) = true := by
  by_cases h : x = y <;> simp [h, eq_comm]

theorem clv_law_transitive (x y z : List UInt8) :
    (if decide (x = y) = true then (if (!decide (y = z)) = true then true else decide (x = z))
      else if (!false) = true then true else decide (x = z)) = true := by
  by_cases h1 : x = y <;> by_cases h2 : y = z <;> simp_all

theorem clv_law_consistent (x y : List UInt8) : (clvIs (clvLex x y) 1 == decide (x = y)) = true := by
  have h := clvLex_eq_iff x y
  cases e : clvLex x y <;> simp only [e, reduceCtorEq, false_iff, true_iff] at h <;> simp [clvIs, h]

theorem clv_law_antisymmetric (x y : List UInt8) :
    (clvIs (clvLex x y) 0 == clvIs (clvLex y x) 2) = true := by
  rw [clvLex_swap x y]; cases clvLex x y <;> rfl

theorem clv_law_leTransitive (x y z : List UInt8) :
    (if clvIs (clvLex x y) 2 = true then (if True then true else !clvIs (clvLex x z) 2)
      else if clvIs (clvLex y z) 2 = true then true else !clvIs (clvLex x z) 2) = true := by
  have t := clvLex_trans x y z
  cases e1 : clvLex x y <;> cases e2 : clvLex y z <;> cases e3 : clvLex x z <;> simp_all [clvIs]

/-- Close what `clever_text_laws` leaves. -/
macro \"clv_text_close\" : tactic => `(tactic| first
  | rfl
  | exact clv_law_symmetric _ _
  | exact clv_law_transitive _ _ _
  | exact clv_law_consistent _ _
  | exact clv_law_antisymmetric _ _
  | exact clv_law_leTransitive _ _ _)

open Lean Meta Elab Tactic in
/-- The `Eq` and `Ord` laws of `String` and `Bytes` (`Clever/Prelude/ord_text.clv`): every call of
their `eq` and `compare` is rewritten by `clvTextEq_spec` / `clvTextCmp_spec` (each impl is that
definition), `orderingIs` by `clvIs`; what is left is a fact about lists, closed with
`clvLex_eq_iff`, `clvLex_swap` and `clvLex_trans`. -/
elab \"clever_text_laws\" : tactic => withMainContext do
  evalTactic (← `(tactic| intros))
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let mut ords : List Name := []
  for c in t.getUsedConstants do
    if let .str p s := c then
      if s == \"Eq.eq$String\" || s == \"Eq.eq$Bytes\" then
        evalTactic (← `(tactic| have h : ∀ a b, $(mkIdent c):ident a b = .ok (decide (clvText a = clvText b)) :=
          fun a b => clvTextEq_spec a b; simp only [h]; clear h))
      if s == \"Ord.compare$String\" || s == \"Ord.compare$Bytes\" then
        let ord := Name.str p \"Ordering\"
        let (l, e, g) := (mkIdent (Name.str ord \"Less\"), mkIdent (Name.str ord \"Equal\"), mkIdent (Name.str ord \"Greater\"))
        evalTactic (← `(tactic| have h : ∀ a b, $(mkIdent c):ident a b =
            .ok (clvOrd $l $e $g (clvLex (clvText a) (clvText b))) :=
          fun a b => clvTextCmp_spec _ _ _ a b; simp only [h]; clear h))
        ords := p :: ords
  evalTactic (← `(tactic| simp only [bind, Except.bind, pure, Except.pure, clv_ite_ok, Except.ok.injEq]))
  for p in ords.eraseDups do
    let ord := Name.str p \"Ordering\"
    let (l, e, g) := (mkIdent (Name.str ord \"Less\"), mkIdent (Name.str ord \"Equal\"), mkIdent (Name.str ord \"Greater\"))
    evalTactic (← `(tactic| have h : ∀ o k, $(mkIdent (Name.str p \"orderingIs\")):ident (clvOrd $l $e $g o) k = clvIs o k :=
      (fun o k => by cases o <;> rfl); simp only [h]; clear h))
  evalTactic (← `(tactic| clv_text_close))
"

/-- `Eq.lawful<T>` for each head of `eqLawfulHeads` (SPEC-v3 §3.4, Lean `LawfulBEq`): for all
`a b`, `Eq.eq<T>(a, b)` does not trap and is `decide (a = b)`. A record or enum is split into
its constructors, the eq function unfolded and the fields' own `Eq.lawful` used; a type comes
after the types of its fields. -/
def eqLawfulParts (env : Env) (p : Program) : List LawPart := Id.run do
  let env := env.scoped "" (helper := true)
  let heads := eqLawfulHeads p
  let items := heads.filterMap fun h => (env.sig? s!"Eq.eq<{h}>").bind fun sig =>
    sig.params.head?.map fun prm => (h, sig, prm.ty)
  let fieldTys (ty : Ty) : List String :=
    let n := match ty with
      | .record r => r
      | .adt n _ => n
      | _ => ""
    match p.findData? n with
    | some d => (d.fields.flatMap (tyDeps env ·.ty) ++
        d.variants.flatMap fun v => v.fields.flatMap (tyDeps env ·.ty)).filter heads.contains
    | none => []
  let mut done : List String := []
  let mut out : List LawPart := []
  for _ in items do
    for (h, sig, ty) in items do
      if done.contains h then continue
      let deps := fieldTys ty
      unless deps.all done.contains do continue
      done := done ++ [h]
      let lname := env.gname s!"Eq.lawful<{h}>"
      let rhs := if sig.mayTrap then "Except.ok (decide (_a = _b))" else "decide (_a = _b)"
      let isAdt := match ty with
        | .record _ | .adt .. => true
        | _ => false
      -- the fields' laws, their statements unfolded into rewrite rules
      let haves := deps.zipIdx.flatMap fun (d, k) =>
        let n := env.gname s!"Eq.lawful<{d}>"
        [s!"have _l{k} := {n}", s!"unfold {n}.stmt at _l{k}"]
      let simps := ", ".intercalate (deps.zipIdx.map (fun (_, k) => s!"_l{k}") ++
        ["Bool.and_assoc", "Bool.beq_eq_decide_eq"])
      let split := if isAdt then "cases _a <;> cases _b <;> " else ""
      out := out ++ [{
        name := s!"Eq.lawful<{h}>", lean := lname, kind := "law", unproved := false,
        stmt := s!"/-- Clever law `Eq.lawful<{h}>` (SPEC-v3 §3.4, stated by the model): `==` of this impl is equality and does not trap. -/\n" ++
          s!"def {lname}.stmt : Prop := ∀ (_a _b : {tyStr env ty}), {sig.lname} _a _b = {rhs}\n",
        proof := ["intro _a _b"] ++ haves ++ [
          s!"{split}delta {sig.lname} <;> simp [{simps}] <;> (repeat' split) <;> (try simp_all) <;> (try rfl)"] }]
  return out

/-- Laws in an order where every law a proof names comes before it (SPEC-v3 §9.3: a law's
proof may use any other law of the program as a lemma; the front end rejects cycles). The
order is otherwise the source order. -/
def lemmaOrder (laws : List LawPart) : List LawPart := Id.run do
  let names := laws.map (·.lean)
  let deps (l : LawPart) : List String :=
    let txt := "\n".intercalate l.proof
    let words := (txt.split (fun c => !(c.isAlphanum || c == '_' || c == '.' || c == '«' || c == '»'))).toList.map (·.toString)
    names.filter fun n => n != l.lean && words.contains n
  let mut out : List LawPart := []
  let mut pending := laws
  let mut guard := laws.length + 1
  while !pending.isEmpty && guard > 0 do
    guard := guard - 1
    let emitted := out.map (·.lean)
    match pending.find? (fun l => (deps l).all emitted.contains) with
    | some l =>
      out := out ++ [l]
      pending := pending.filter (·.lean != l.lean)
      guard := pending.length + 1
    | none => break
  return out ++ pending

/-- The text of the prelude parts a program needs (`features`; `plain`: some generic function
asks `isPlain`). -/
def preludeOf (p : Program) (feat : Features) (plain : Bool) : String :=
  let primPrelude := Prim.leanPrelude feat.prims
  -- SPEC-v3 §3.8: the `.mono` proofs unfold match auxiliaries, which the elaborator's
  -- `rfl` does not
  prelude ++ (if p.generics.isEmpty then "" else "\n" ++ preludeMono) ++
    (if (eqLawfulHeads p).isEmpty then "" else "\n" ++ preludeEqLaws) ++
    (if feat.contracts then "\n" ++ preludeContracts else "") ++
    (if feat.boundary then "\n" ++ preludeBoundary else "") ++
    (if feat.signed then "\n" ++ preludeSigned else "") ++
    (if feat.loops then "\n" ++ preludeWhile else "") ++
    (if feat.adts then "\n" ++ preludeAdts else "") ++
    (if feat.tuples then "\n" ++ preludeTuples else "") ++
    (if feat.slices then "\n" ++ preludeSlices else "") ++
    (if feat.bufs then "\n" ++ preludeBufs else "") ++
    (if feat.records then "\n" ++ preludeRecords else "") ++
    (if feat.floats then "\n" ++ preludeFloat else "") ++
    (if plain then "\n" ++ preludePlain feat.floats feat.adts else "") ++
    (if primPrelude.isEmpty then "" else "\n" ++ "\n".intercalate primPrelude ++ "\n") ++
    -- SPEC-v3 §2.13: the `Eq`/`Ord` impls of `String` and `Bytes` prove their laws with
    -- `clever_text_laws`
    (if p.funcs.any (textImplFns.contains ·.name) then "\n" ++ preludeText else "")

/-- The program the model is built from: beside the functions, the functions of constants
computed at compile time (v2 §3.3) and each generic definition once (SPEC-v3 §3.8). -/
def modelProgram (p : Program) : Program :=
  -- the generics with `par for` outlined like their instances (`ParOutline.runGenerics`): a
  -- program from `Driver.frontend` (`clever prove`, `--use-proofs`) has the instances' bodies
  -- outlined only; a program it already ran on comes back unchanged. Its errors are the ones
  -- `modelParts` reports.
  let p := (Core.ParOutline.runGenerics p).toOption.getD p
  let p := dropSuspend p
  { p with funcs := p.funcs ++ p.ctFuncs.map (·.2) ++ p.generics }

/-- Build the environment (names, function signatures with trap analysis) and the functions
in dependency order. -/
def buildEnv (p : Program) (moduleName : String) : Except String (Env × List Func) := do
  let plainFns := plainUsers p
  let reserved := (reservedNames ++ declaredNames (preludeOf p (features p) !plainFns.isEmpty)).eraseDups
  let names := buildFields (buildNames p moduleName reserved)
  let gnames := names.gnames
  -- the `requires` clauses are part of the function (checked at entry); `ensures` are not
  let sums := p.funcs.map fun f =>
    (f.name, f.requires.foldl (fun s r => sumExpr s r.clause) ((f.body.map (sumExpr {})).getD {}))
  -- a call of a trait method may go through a generic impl's instance (SPEC-v3 §3.4): it
  -- needs that impl's methods (and so its instance) first
  let implFns (tr : String) : List String := p.genericImpls.flatMap fun (t, h, _, _) =>
    if t != tr then [] else ((p.traits.lookup t).getD []).map fun (m, _) => s!"{t}.{m}<{toString h}>"
  -- the methods of the generic impl `n` belongs to: a method of `impl<T: Tr> Tr for H<T>`
  -- calling `Tr.m'` at `T` goes through the instance argument `[Tr T]`, not through its
  -- siblings (which would make `encode` and `decode` of one impl a false cycle)
  -- (a helper one of those methods calls, like a recursive enum's fuelled decoder
  -- `E$codecDec`, SPEC-v3 §3.6, counts as one of them)
  let implGroups : List (List String) := p.genericImpls.map fun (t, h, _, _) =>
    ((p.traits.lookup t).getD []).map fun (m, _) => s!"{t}.{m}<{toString h}>"
  let callsOf (n : String) : List String :=
    ((sums.lookup n).map (·.calls.map (normCallee p))).getD []
  let siblings (n : String) : List String :=
    (implGroups.find? fun g => g.contains n || g.any fun m => (callsOf m).contains n) |>.getD []
  -- a call at a type parameter (`Tr.m<T>`) goes through the instance argument `[Tr T]`,
  -- so it needs no generic impl's methods first (impls for `Box<T>` and `Buf<T>` calling
  -- each other's trait at `T` are no cycle)
  let atTvar (c : String) : Bool :=
    ((p.instances.find? (·.1 == c)).map (·.2.2.any Ty.hasTvar)).getD false
  -- a call of a method with type parameters of its own at a concrete head inside a generic
  -- body (SPEC-v3 §17.11) names the impl's generic method directly (`compileCall`)
  let implDirectDep (c : String) : List String :=
    match p.instances.find? (·.1 == c) with
    | some (_, g, h :: _ :: _) =>
      if h.hasTvar || (traitMethod? p g).isNone then [] else
      let gn := s!"{g}<{toString h}>"
      if p.generics.any (·.name == gn) then [gn] else []
    | _ => []
  let deps (n : String) := ((sums.lookup n).map (·.calls.flatMap fun c =>
    let c' := normCallee p c
    if atTvar c then c' :: implDirectDep c else
    c' :: ((((traitMethod? p c').map fun (tr, _) => implFns tr).getD []).filter
      fun x => !(siblings n).contains x))).getD []
  for (fn, s) in sums do
    for c in s.calls do
      unless (p.findFunc? (normCallee p c)).isSome do throw s!"LeanModel: `{fn}` calls unknown function `{c}`"
  -- a recursive group (SPEC-v3 §3.7) is one node, named by its first member
  let groupOf (n : String) : List String :=
    match p.findFunc? n with
    | some f => if f.recGroup.isEmpty then [n] else f.recGroup
    | none => [n]
  let repOf (n : String) : String := (groupOf n).headD n
  let reps := (p.funcs.map (repOf ·.name)).eraseDups
  let repDeps (r : String) : List String :=
    ((groupOf r).flatMap deps |>.map repOf).filter (· != r)
  let repOrder ← topoSort reps repDeps "function"
  let order := repOrder.flatMap groupOf
  let mut sigs : List FnSig := []
  for n in order do
    let some f := p.findFunc? n | throw s!"LeanModel: internal error ({n})"
    let s := (sums.lookup n).getD {}
    -- a recursive function traps when a measure does not decrease
    -- a trait method and every function filling one return `Except Trap` (SPEC-v3 §3.8)
    let mayTrap := f.isExtern || s.traps || !f.requires.isEmpty || !f.recGroup.isEmpty ||
      (traitMethod? p n).isSome || traitImplFunc p n ||
      s.calls.any fun c => ((sigs.find? (·.name == normCallee p c)).map (·.mayTrap)).getD true
    sigs := sigs ++ [{ name := n, lname := (gnames.lookup n).getD (quoteIdent n),
                       params := f.params, ret := f.ret, mayTrap, isExtern := f.isExtern,
                       tparams := f.tparams, measureIdx := measureIdxOf f }]
  let funcs := order.filterMap p.findFunc?
  return ({ names with sigs, plainFns }, funcs)

/-- Build the parts of the Lean 4 model (namespace `moduleName`) of the program; see the
module documentation for the encoding. -/
def modelParts (p : Core.Program) (moduleName : String) : Except String ModelParts := do
  let modName := quoteIdent moduleName
  let p ← Core.ParOutline.runGenerics p
  let pc := dropSuspend p
  let p := modelProgram p
  let (env, funcs) ← buildEnv p moduleName
  -- an instance of a generic type is that type applied (`Env.generic`): not emitted
  -- recursive types (SPEC-v3 §1.7 D4) form groups: the strongly connected components of
  -- the types' fields, dependencies first, in any order of the source and whatever file or
  -- package a type comes from
  let dataNames := (p.datas.filter (·.instOf.isNone)).map (·.name)
  let groups := Recursion.sccs dataNames (dataDeps env)
  let noDec := noDecEq p env groups
  let feat := features p
  let records := groups.map fun g =>
    let ds := g.filterMap p.findData?
    let recursive := g.length > 1 || ds.any fun d => (dataDeps env d.name).contains d.name
    -- SPEC-v3 §3.2: what `isPlain` says of each type, when a generic function asks
    let plain := if env.plainFns.isEmpty then "" else
      String.join ((ds.filter (·.instOf.isNone)).map fun d => "\n" ++ plainInstance env d)
    (if recursive then emitTypeGroup env ds (!(g.any noDec.contains)) else
    ds.foldl (fun acc d => acc ++ emitType env d (!(noDec.contains d.name)) ++
        (if !d.isEnum && feat.records && codecTy env (.record d.name) then "
" ++ emitCodec env d else "")) "") ++ plain
  let consts := p.consts.map fun c =>
    s!"/-- Clever: `const {c.name}: {c.ty}` -/\ndef {env.gname c.name} : {tyStr env c.ty} :=\n  {valueTerm env c.value}\n"
  -- a recursive group: the measures first, then the members (in a `mutual` block when
  -- there are several)
  let mut fs : List String := []
  let mut done : List String := []
  let mut earlyLaws : List LawPart := []
  -- SPEC-v3 §3.8: a trait is a class of its methods (all `Except Trap`)
  -- (a bound of a method's own type parameter names another trait, declared before)
  let traitDeps (tr : String) : List String := ((p.traits.lookup tr).getD []).flatMap fun (m, _) =>
    match p.generics.find? (·.name == s!"{tr}.{m}") with
    | some g => g.bounds.flatMap fun (t, bs) => if t == "This" then [] else bs.filter (· != "Share")
    | none => []
  let traitOrder := (Recursion.sccs (p.traits.map (·.1)) traitDeps).flatten
  for tr in traitOrder do
    let ms := (p.traits.lookup tr).getD []
    let mut fields : List String := []
    for (m, _) in ms do
      let some g := p.generics.find? (·.name == s!"{tr}.{m}") | continue
      let ps := g.params.map fun q => tyStr env q.ty
      let res := tupleTy env (resultTys g.ret g.params)
      -- a method's own type parameters (SPEC-v3 §17.11): the field is polymorphic in them
      let own := String.join ((g.tparams.drop 1).map fun t =>
        s!"\{{env.tv t} : Type} → [Inhabited {env.tv t}] → " ++
          String.join ((((g.bounds.lookup t).getD []).filter (· != "Share")).map fun b => s!"[{env.tname b} {env.tv t}] → "))
      fields := fields ++ [s!"  {env.mname tr m} : {own}{String.join (ps.map (· ++ " → "))}Except Trap {res}"]
    fs := fs ++ [s!"/-- Clever: `trait {tr}` (SPEC-v3 §3.4). -/\nclass {env.tname tr} ({env.tv "This"} : Type) where\n" ++
      "\n".intercalate fields ++ "\n"]
  -- a generic impl is an instance with the impl's type parameters and bounds (SPEC-v3
  -- §3.4), emitted right after its last method, before any function that uses it
  let genInst (tr : String) (h : Ty) (tps : List String) (bs : List (String × List String)) :
      String :=
    let ms := (p.traits.lookup tr).getD []
    -- the impl's type parameters given by name: a method may not mention them (`WIDTH`)
    let targs := env.namedArgs tps (tps.map env.tv)
    let fields := ms.map fun (m, _) =>
      s!"  {env.mname tr m} := {env.gname s!"{tr}.{m}<{toString h}>"}{targs}"
    s!"instance {tparamBinders env tps bs} : {env.tname tr} {tyStr env h} where\n" ++
      "\n".intercalate fields ++ "\n"
  let plainInst (tr : String) (h : Ty) : String :=
    let ms := (p.traits.lookup tr).getD []
    let fields := ms.map fun (m, _) =>
      s!"  {env.mname tr m} := {env.gname s!"{tr}.{m}<{toString h}>"}"
    -- an impl for a capability is an instance for its model (SPEC-v3 §4.6: the Lean model
    -- has the model type where the program has the capability)
    let hm := match h with
      | .record n => ((p.caps.lookup n).map Ty.record).getD h
      | _ => h
    let name := ((collidingInst? env tr h).map (· ++ " ")).getD ""
    s!"instance {name}: {env.tname tr} {tyStr env hm} where\n" ++ "\n".intercalate fields ++ "\n"
  let mut emitted : List String := []
  let mut instDone : List Nat := []
  let mut plainDone : List Nat := []
  -- does a trait method have type parameters of its own (SPEC-v3 §17.11)? Then a generic
  -- body may call a trait at a concrete type, so plain instances come as early as they can
  let ownTparams := p.generics.any fun g => (traitMethod? p g.name).isSome && g.tparams.length > 1
  for f in funcs do
    if done.contains f.name then continue
    -- a trait method without a default is only its class's field
    if (traitMethod? p f.name).isSome && f.body.isNone then continue
    -- SPEC-v3 §4.7: a satisfiable extern contract
    if f.isExtern && f.existsProof.isSome then
      let (text, law, _) ← emitExternExists env f
      fs := fs ++ [text]
      earlyLaws := earlyLaws ++ [law]
      continue
    if f.recGroup.isEmpty then
      fs := fs ++ [← if p.sealed.contains f.name then sealFunc env f else emitFunc env f]
      emitted := f.name :: emitted
    else
      let members := f.recGroup.filterMap fun n => funcs.find? (·.name == n)
      done := done ++ f.recGroup
      let ms ← (members.filter (!·.decreases.isEmpty)).mapM (emitMeasure env)
      let bodies ← members.mapM (emitFunc env)
      if members.length == 1 then fs := fs ++ ms ++ bodies
      else fs := fs ++ ms ++ ["mutual\n" ++ "\n".intercalate bodies ++ "end\n"]
      emitted := f.recGroup ++ emitted
    for ((tr, h, tps, bs), k) in p.genericImpls.zipIdx do
      if instDone.contains k then continue
      let names := ((p.traits.lookup tr).getD []).map fun (m, _) => s!"{tr}.{m}<{toString h}>"
      if names.all emitted.contains then
        fs := fs ++ [genInst tr h tps bs]
        instDone := k :: instDone
    -- a plain impl whose methods are all defined: its instance right away when some trait
    -- method has type parameters of its own (`ownTparams`)
    for ((tr, h), k) in p.impls.zipIdx do
      if plainDone.contains k then continue
      let ms := (p.traits.lookup tr).getD []
      let names := ms.map fun (m, _) => s!"{tr}.{m}<{toString h}>"
      if ownTparams && names.all emitted.contains then
        fs := fs ++ [plainInst tr h]
        plainDone := k :: plainDone
  -- SPEC-v3 §3.8, §6.3: each instance, printed from Mono's output, equals its generic at
  -- the type arguments
  -- each impl is an instance of its class, filled with the impl's functions and the
  -- instances of the defaults it does not override (SPEC-v3 §3.8)
  for ((tr, h), k) in p.impls.zipIdx do
    if plainDone.contains k then continue
    fs := fs ++ [plainInst tr h]

  let monos ← emitMonos env funcs
  fs := fs ++ monos
  let laws ← p.laws.mapM (emitLaw env)
  let ens ← (p.funcs.filter (!·.isExtern)).flatMapM fun f =>
    f.ensures.zipIdx.mapM fun (e, k) => emitEnsures env f k e
  -- the existence proofs first: `clever prove` attributes an error to the last theorem
  -- that starts before it, in this order
  -- SPEC-v3 §3.4: `Eq.lawful<T>` before every law (the `Eq` laws use it)
  let laws := earlyLaws ++ eqLawfulParts env p ++ lemmaOrder (laws ++ ens)
  -- the `ensures` of a `pure extern` (SPEC-v3 §4.7): an assumption, the guarded axiom
  -- `extern.f.ensures_k : ∀ args r, f args = .ok r → P` (a result only exists when the
  -- extern's `requires` held, which its model checks first). It is consistent whatever P
  -- is (`f := fun _ => .error _` is a model of it); every law whose proof uses it is
  -- reported `proven (assuming extern.f.ensures_k)` by `clever prove`.
  let externAx ← (p.funcs.filter (·.isExtern)).flatMapM fun f =>
    if f.existsProof.isSome then do pure (← emitExternExists env f).2.2 else
    f.ensures.zipIdx.mapM fun (e, k) => do
      let part ← emitEnsures env f k e
      let ax := externAxiomLean env f.name k
      let stmt := (part.stmt.replace "Clever law" "Clever extern contract").replace " (unproved)" ""
      pure (stmt ++ s!"/-- Assumed (SPEC-v3 §4.7): the extern `{f.name}` meets `ensures {e.text}`. -/\n" ++
        s!"axiom {ax} : {part.lean}.stmt\n")
  let runs := (funcs.filter fun f => !f.isExtern && f.tparams.isEmpty).map (emitRun env)
  -- each constant computed by a `const fun` equals the model's evaluation of its
  -- initializer (tested, not proven: SPEC-v2 §3.4)
  let guards := pc.ctFuncs.filterMap fun (c, fn) => do
    let cst ← pc.findConst? c
    let sig ← env.sig? fn.name
    pure s!"#guard {sig.lname}.run == {renderFor cst.ty (env.gname c)}\n"
  let p := pc
  let unproved := unprovedLaws p
  let unprovedStr := "[" ++ ", ".intercalate (unproved.map fun n => s!"\"{n}\"") ++ "]"
  -- the header names the theorems as they are declared (the test runner matches them with
  -- the `sorry` warnings): an `ensures` law by its Lean name
  let unprovedDecls := (laws.filter fun l => l.unproved && !l.kernel).map (·.lean)
  let unprovedList := if unprovedDecls.isEmpty then "none" else ", ".intercalate unprovedDecls
  let hasGenerics := !p.generics.isEmpty
  let hasEqLaws := !(eqLawfulHeads p).isEmpty
  let hasText := p.funcs.any (textImplFns.contains ·.name)
  let prelude := preludeOf p feat !env.plainFns.isEmpty
  -- SPEC-v3 §3.7: `Trap.recMeasure` only in models of recursive programs, so the prelude
  -- of every other program is unchanged
  let prelude := if !p.funcs.any (!·.recGroup.isEmpty) then prelude else
    (prelude.replace "| overlap | measure\n  deriving" "| overlap | measure | recMeasure\n  deriving").replace
      ".measure => \"loop measure did not decrease\"\n"
      ".measure => \"loop measure did not decrease\"\n  | .recMeasure => \"recursion measure did not decrease\"\n"
  -- SPEC-v3 §1.4: `Trap.unwrap` only in models of programs with sum types (likewise)
  let prelude := if !feat.adts then prelude else
    (prelude.replace "\n  deriving Repr, BEq, DecidableEq, Inhabited\n\ndef Trap.toString"
      "\n  | unwrap\n  deriving Repr, BEq, DecidableEq, Inhabited\n\ndef Trap.toString").replace
      ".measure => \"loop measure did not decrease\"\n"
      ".measure => \"loop measure did not decrease\"\n  | .unwrap => \"unwrapped an empty value\"\n"
  -- SPEC-v3 §1.2: `Trap.boundary` only in models that check values from the host
  let prelude := if !feat.boundary then prelude else
    (prelude.replace "\n  deriving Repr, BEq, DecidableEq, Inhabited\n\ndef Trap.toString"
      "\n  | boundary\n  deriving Repr, BEq, DecidableEq, Inhabited\n\ndef Trap.toString").replace
      ".measure => \"loop measure did not decrease\"\n"
      ".measure => \"loop measure did not decrease\"\n  | .boundary => \"invalid value at a boundary\"\n"
  let header := s!"/-
  Lean model of a Clever program, generated by `clever lean` (Clever.Backend.LeanModel).
  Do not edit. Its meaning matches the reference interpreter (Clever/Flow/Interp.lean).
  Functions: {p.funcs.length}, laws: {p.laws.length}, unproved laws (by sorry): {unprovedList}
-/
import Std.Tactic.BVDecide{if hasGenerics || hasEqLaws || hasText then "\nimport Lean.Elab.Tactic.ElabTerm\nimport Lean.Meta.Tactic.Delta" else ""}

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit true
-- the kernel needs headroom for `simp` proofs over 64-bit literals
set_option maxRecDepth 100000

namespace {modName}

"
  let sec (title : String) (xs : List String) : String :=
    if xs.isEmpty then "" else s!"/-! ## {title} -/\n\n" ++ "\n".intercalate xs ++ "\n"
  let unprovedDef :=
    s!"/-- Laws stated with `by sorry`. -/\ndef unprovedLaws : List String := {unprovedStr}\n"
  return { header, prelude, laws
           items := records ++ consts ++ fs ++ externAx
           decls := sec "Records" records ++ sec "Constants" consts ++ sec "Functions" fs ++
             sec "Extern contracts (assumed)" externAx
           tail := sec "Evaluation helpers" (runs ++ [unprovedDef]) ++
             sec "Constants computed at compile time" guards ++ s!"end {modName}\n" }

/-- Emit a Lean 4 source file (namespace `moduleName`) modelling the program. -/
def emitLeanModel (p : Core.Program) (moduleName : String) : Except String String := do
  pure (← modelParts p moduleName).render

/-- Lean term for a Core value of program `p` (e.g. a `clever run` argument). -/
def argTerm (p : Program) (moduleName : String) (v : Value) : Except String String := do
  let (env, _) ← buildEnv (modelProgram p) moduleName
  return valueTerm env v

/-- The call `M.fn.run args` as a Lean term (for `#eval` / `#guard`). -/
def runTerm (p : Program) (moduleName : String) (fn : String) (args : List Value) :
    Except String String := do
  let (env, _) ← buildEnv (modelProgram p) moduleName
  let some sig := env.sig? fn | throw s!"LeanModel: no function `{fn}`"
  if sig.isExtern then throw s!"LeanModel: `{fn}` is extern"
  if args.length != sig.params.length then
    throw s!"LeanModel: `{fn}` takes {sig.params.length} arguments, got {args.length}"
  let as := args.map (valueTerm env)
  let qual := s!"{quoteIdent moduleName}.{sig.lname}.run"
  return if as.isEmpty then qual else s!"({qual} {" ".intercalate as})"

/-- `open M in #eval IO.println (M.fn.run args)` (record names in `args` resolve through the
`open`): prints exactly what `clever run fn args` prints. -/
def emitEvalCall (p : Program) (moduleName : String) (fn : String) (args : List Value) :
    Except String String := do
  return s!"open {quoteIdent moduleName} in\n#eval IO.println {← runTerm p moduleName fn args}"

/-- `#guard M.fn.run args == "expected"` (`expected` is the `clever run` output). -/
def emitGuardCall (p : Program) (moduleName : String) (fn : String) (args : List Value)
    (expected : String) : Except String String := do
  return s!"open {quoteIdent moduleName} in\n#guard {← runTerm p moduleName fn args} == {repr expected}"

end Clever.Backend.LeanModel
