import Clever.Gpu.IR

/-!
# Clever.Syntax.AST — surface syntax tree for Clever v0

Produced by `Parser.parseProgram`, consumed by `Core.Elab`. The AST is *untyped* and close to
the source text: names are unresolved strings, literals keep their optional suffix, and
constructs that need type information to disambiguate are kept generic:

* `Name(args)` is always `Expr.call`; Elab decides whether `Name` is a function, an intrinsic
  (`mulHi`, `mulWide`, `rotl`, `rotr`) or a record constructor (`data Name(...)`).
* `e.m(args)` is always `Expr.methodCall`; Elab resolves casts (`toU8`..`toU128`,
  `truncU8`..`truncU64`, Bool `toU8`..`toU128`), and `copy(field = v, ...)` on records.
  `X.records<R>(off, n)` (v2 §4.4) is the method named `records<R>`.
* A block's value is its last statement when that statement is `Stmt.expr`; otherwise `Unit`.

Every node carries the `Pos` of its first token. Use `Expr.pos` / `Stmt.pos` to get it.
-/

namespace Clever.Syntax

/-- How a parameter is passed. `own` = by value (copied), `ref` = `&T`, `refMut` = `&mut T`. -/
inductive BorrowKind where
  | own | ref | refMut
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Length of an `Array<T, N>`: a literal or the name of a top-level `const` of integer type. -/
inductive ArrayLen where
  | lit (n : Nat)
  | name (pos : Pos) (n : String)
  deriving Repr, BEq, Inhabited

/-- Surface types. Built-in names (`Bool U8 U16 U32 U64 U128 Unit`) and record names are both
`named`; Elab resolves them. Borrows (`&T`, `&mut T`) only appear on parameters and are stored
in `Param.mode`, not here. -/
inductive TypeExpr where
  | named (pos : Pos) (name : String)
  | array (pos : Pos) (elem : TypeExpr) (len : ArrayLen)
  /-- `Name<arg, ...>` other than `Array` (v1): `Slice<T>`, `Vec<T, N>`, `Secret<T>`. An
  integer argument is an `intArg`; a constant name is a `named` argument (Elab decides). -/
  | app (pos : Pos) (name : String) (args : List TypeExpr)
  /-- An integer literal in a type-argument position (`Vec<U32, 4>`). Not a type. -/
  | intArg (pos : Pos) (value : Nat)
  /-- `(T1, ..., Tn)`: a tuple, only as a result type (v1 §4). -/
  | tuple (pos : Pos) (elems : List TypeExpr)
  /-- `T?`: `Option<T>` (SPEC-v3 §1.2). -/
  | optional (pos : Pos) (inner : TypeExpr)
  /-- `(A1, &A2) -> R` / `once (..) -> R` / `(&mut T).(A1) -> R` (SPEC-v3 §3.5): the type of a
  function parameter of a template; each parameter type with its borrow mode. When `hasRecv` is
  true, `params` is non-empty and its head is the receiver type. -/
  | fn (pos : Pos) (params : List (BorrowKind × TypeExpr)) (ret : TypeExpr) (once : Bool)
      (hasRecv : Bool := false)
  deriving Repr, BEq, Inhabited

def TypeExpr.pos : TypeExpr → Pos
  | .named p _ | .array p _ _ | .app p _ _ | .intArg p _ | .tuple p _ | .optional p _
  | .fn p .. => p

/-- Unary operators: `-e` (negation), `!e` (logical not), `~e` (bitwise not). -/
inductive UnOp where
  | neg | not | bnot
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Binary operators, exactly as written. Precedence (high → low), all left-associative:
1. `* / % *%`
2. `+ - +% -%`
3. `<< >>`
4. `&`
5. `^`
6. `|`
7. `< <= > >=`
8. `== !=`
9. `&&`
10. `||`
(Bitwise ops bind tighter than comparisons, unlike C; this is deliberate: `x & m == 0` means
`(x & m) == 0`.) -/
inductive BinOp where
  | add | sub | mul                   -- checked: trap on overflow
  | addWrap | subWrap | mulWrap       -- `+% -% *%`: modular
  | div | rem                         -- trap on zero divisor
  | band | bor | bxor                 -- `& | ^`
  | shl | shr                         -- trap if amount >= width; `>>` is logical (unsigned)
  | eq | ne | lt | le | gt | ge
  | and | or                          -- short-circuit `&& ||`
  deriving Repr, BEq, Inhabited, DecidableEq

def BinOp.toString : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .addWrap => "+%" | .subWrap => "-%"
  | .mulWrap => "*%" | .div => "/" | .rem => "%" | .band => "&" | .bor => "|" | .bxor => "^"
  | .shl => "<<" | .shr => ">>" | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<="
  | .gt => ">" | .ge => ">=" | .and => "&&" | .or => "||"

/-- Binding power for the precedence-climbing parser (higher binds tighter). -/
def BinOp.prec : BinOp → Nat
  | .mul | .div | .rem | .mulWrap => 10
  | .add | .sub | .addWrap | .subWrap => 9
  | .shl | .shr => 8
  | .band => 7
  | .bxor => 6
  | .bor => 5
  | .lt | .le | .gt | .ge => 4
  | .eq | .ne => 3
  | .and => 2
  | .or => 1

mutual
/-- Surface expressions. -/
inductive Expr where
  /-- `123`, `0xFFu8`, `1_000u64`. `value` is exact; Elab range-checks against the type. -/
  | intLit (pos : Pos) (value : Nat) (suffix : Option IntSuffix)
  /-- `1.5f32`, `2.0e-3` (SPEC-v3 §5.7): exactly `mant * 10^exp10`, rounded by Elab to the
  type (`bits` from the suffix, else from context). -/
  | floatLit (pos : Pos) (mant : Nat) (exp10 : Int) (bits : Option Nat)
  | boolLit (pos : Pos) (value : Bool)
  /-- `()` -/
  | unitLit (pos : Pos)
  /-- A variable, parameter or constant reference. -/
  | ident (pos : Pos) (name : String)
  | unary (pos : Pos) (op : UnOp) (arg : Expr)
  | binary (pos : Pos) (op : BinOp) (lhs rhs : Expr)
  /-- `f(a, b)`, `mulHi(a, b)`, `R(a, b)`, `R(f1 = a, f2 = b)`. -/
  | call (pos : Pos) (callee : String) (args : List Arg)
  /-- `f<U64, T>(args)`: a call of a generic function with explicit type arguments
  (SPEC-v3 §3.3). -/
  | tyCall (pos : Pos) (callee : String) (tyArgs : List TypeExpr) (args : List Arg)
  /-- `recv.method(args)`: `x.toU64()`, `x.truncU32()`, `r.copy(f2 = b)`. -/
  | methodCall (pos : Pos) (recv : Expr) (method : String) (args : List Arg)
  /-- `recv.name` (record field read). -/
  | field (pos : Pos) (recv : Expr) (name : String)
  /-- `arr[idx]` -/
  | index (pos : Pos) (arr : Expr) (idx : Expr)
  /-- `if (cond) thenB else elseB`. Branches are usually `Expr.block`. `else if` chains nest an
  `ifE` in `elseB`. `elseB = none` is only valid when the `if` is used as a statement. -/
  | ifE (pos : Pos) (cond : Expr) (thenB : Expr) (elseB : Option Expr)
  /-- `when { c1 -> e1  c2 -> e2  else -> e3 }` (subject-less). -/
  | whenE (pos : Pos) (arms : List WhenArm) (elseB : Option Expr)
  /-- `{ stmts }`; value = last statement if it is `Stmt.expr`, else `Unit`. -/
  | block (pos : Pos) (stmts : List Stmt)
  /-- `[e1, e2, ...]` -/
  | arrayLit (pos : Pos) (elems : List Expr)
  /-- `[e; N]` — N copies of `e`. -/
  | arrayRepeat (pos : Pos) (elem : Expr) (count : ArrayLen)
  /-- `(e1, e2, ...)` with at least two components (v1 §4). -/
  | tuple (pos : Pos) (elems : List Expr)
  /-- `recv.k` with an integer `k`: only `result.k` inside `ensures` (v1 §6). -/
  | tupleField (pos : Pos) (recv : Expr) (index : Nat)
  /-- `Vec<T, N>(args)` (`method = none`) and `Vec<T, N>.method(args)` (v1 §7). -/
  | vecCons (pos : Pos) (lane : TypeExpr) (lanes : TypeExpr) (method : Option String)
      (args : List Arg)
  /-- `b"text"` / `x"0a0b"` (SPEC-v3 §2.1): a static `Bytes`. -/
  | bytesLit (pos : Pos) (bytes : List Nat)
  /-- `"text ${e} text"` (SPEC-v3 §2.7): the UTF-8 bytes of the text pieces, one more than
  the template expressions, which come between them in order. -/
  | strLit (pos : Pos) (texts : List (List Nat)) (exprs : List Expr)
  /-- `Buf<T>(args)` (`method = none`) and `Buf<T>.method(args)` (SPEC-v3 §2.2). -/
  | bufCons (pos : Pos) (elem : TypeExpr) (method : Option String) (args : List Arg)
  /-- `null` (SPEC-v3 §1.2): `None` of the expected `T?`. -/
  | null (pos : Pos)
  /-- `recv?.name` (`args = none`) or `recv?.name(args)`. -/
  | safeMember (pos : Pos) (recv : Expr) (name : String) (args : Option (List Arg))
  /-- `l ?: r`. -/
  | elvis (pos : Pos) (lhs rhs : Expr)
  /-- Postfix `e?`: propagate `Err` / `null` to the caller. -/
  | tryE (pos : Pos) (e : Expr)
  /-- Postfix `e!!`: the value, or the trap `unwrap`. -/
  | unwrap (pos : Pos) (e : Expr)
  /-- `e is Q` / `e !is Q` (`Q` a qualified variant name such as `E.V` or `Some`). -/
  | isE (pos : Pos) (e : Expr) (negated : Bool) (qual : String)
  /-- `when (subj) { pats -> body ... else -> e }` (SPEC-v3 §1.2). -/
  | whenS (pos : Pos) (subj : Expr) (arms : List WhenSArm) (elseB : Option Expr)
  /-- `par [(gpu)] reduce [(grain = G)] for (i, x in X.elements()) { body }` (SPEC-v3 §5.4):
  the fixed-tree reduction of the body's values under their type's `Monoid` impl. -/
  | parReduce (pos : Pos) (gpu : Bool) (grain : Option Expr) (idx : String)
      (srcs : List ChunkSrc) (body : Expr)
  /-- `{ x, y -> body }` (SPEC-v3 §3.5); `params = none` for `{ body }` without an arrow (the
  implicit `it`, or no parameter). Only an argument of a function-typed parameter. -/
  | lambda (pos : Pos) (params : Option (List (Pos × String))) (body : List Stmt)
  /-- `arena { body }` (SPEC-v3 §2.6): the block `body` (an `Expr.block`) run inside a fresh
  arena; `arena` is a keyword only right before `{`, so a variable may still be called
  `arena`. -/
  | arena (pos : Pos) (body : Expr)

/-- One pattern of a `when` with a subject. -/
inductive WhenPat where
  /-- A unit variant, `null`/`None`, or a constant written as a (qualified) name. -/
  | name (pos : Pos) (qual : String)
  /-- `is Q`: a payload variant; smart-casts the subject in the arm. -/
  | isV (pos : Pos) (qual : String)
  /-- An integer or Bool literal (possibly negated). -/
  | lit (e : Expr)

/-- `p1, p2 -> body`. -/
inductive WhenSArm where
  | mk (pos : Pos) (pats : List WhenPat) (body : Expr)

/-- A call argument: positional (`name = none`), named (`f = e`), or trailing lambda (`trailing = true`). -/
inductive Arg where
  | mk (pos : Pos) (name : Option String) (value : Expr) (trailing : Bool := false)

/-- One `cond -> body` arm of a `when`. -/
inductive WhenArm where
  | mk (pos : Pos) (cond : Expr) (body : Expr)

/-- One source of a chunk loop: `name in src.chunksExact(size)` (v1 §3.3), or the single
`name in src.chunks(size)` of a `par for` (`exact = false`, v1 §10), or
`name in src.elements()` (`elems = true`, size 1, SPEC-v3 §5.3: `name` is the element). -/
inductive ChunkSrc where
  | mk (pos : Pos) (name : String) (src : Expr) (size : Expr) (exact : Bool) (elems : Bool)

/-- Assignment targets: `x`, `a[i]`, `a[i][j]`, `r.f` (Elab rejects field assignment in v0
since record fields are `val`). -/
inductive LValue where
  | var (pos : Pos) (name : String)
  | index (pos : Pos) (base : LValue) (idx : Expr)
  | field (pos : Pos) (base : LValue) (name : String)

/-- Statements. -/
inductive Stmt where
  /-- `val x = e` / `val x: T = e` (immutable binding). -/
  | valDecl (pos : Pos) (name : String) (ty : Option TypeExpr) (init : Expr)
  /-- `var x = e` / `var x: T = e` (mutable binding). -/
  | varDecl (pos : Pos) (name : String) (ty : Option TypeExpr) (init : Expr)
  /-- `target = value`, or with `op = some o` the compound form `target o= value`. -/
  | assign (pos : Pos) (target : LValue) (op : Option BinOp) (value : Expr)
  /-- `for (i in lo until hi) { body }` with optional `i: T` annotation (`T` is U32 or U64). -/
  | forRange (pos : Pos) (var : String) (ty : Option TypeExpr) (lo hi : Expr) (body : List Stmt)
  /-- `return` / `return e` -/
  | ret (pos : Pos) (value : Option Expr)
  /-- Expression statement (also `if`/`when` used as statements, and a block's tail value). -/
  | expr (pos : Pos) (e : Expr)
  /-- `val (a, _, c) = e` (v1 §4): `none` is the pattern `_`. -/
  | valTuple (pos : Pos) (pats : List (Option String)) (init : Expr)
  /-- `[par | par(gpu)] for (idx, c1 in X1.chunksExact(N1), ...) body` (v1 §3.3, §10). -/
  | forChunks (pos : Pos) (par : ParMode) (idx : String) (srcs : List ChunkSrc) (body : List Stmt)
  /-- `while (cond) decreases (measure) { body }` (SPEC-v2 §5.1); `measure = none` is the
  unmeasured `while (cond) { body }` of a `partial fun` (SPEC-v3 §4.2). -/
  | whileLoop (pos : Pos) (cond : Expr) (measure : Option Expr) (body : List Stmt)
  /-- `break` (SPEC-v2 §5.1): leaves the innermost enclosing loop. -/
  | brk (pos : Pos)
  /-- `lanes for (l in a until b) { body }` (SPEC-v2 §6.3): `pos` is the `lanes` keyword,
  `forPos` the `for`; the rest as in `forRange`. -/
  | lanesFor (pos forPos : Pos) (var : String) (ty : Option TypeExpr) (lo hi : Expr) (body : List Stmt)
  /-- `for (x in e) body` or `for ((k, v) in e) body` (SPEC-v3 §2.1): iterate a `Buf`,
  `Bytes` or slice (one name) or a `Map` (two names). -/
  | forIn (pos : Pos) (vars : List String) (src : Expr) (body : List Stmt)
end

deriving instance Repr for Expr, WhenPat, WhenSArm, Arg, WhenArm, ChunkSrc, LValue, Stmt
deriving instance BEq for Expr, WhenPat, WhenSArm, Arg, WhenArm, ChunkSrc, LValue, Stmt

instance : Inhabited Expr := ⟨.unitLit {}⟩
instance : Inhabited Arg := ⟨.mk {} none default⟩
instance : Inhabited WhenArm := ⟨.mk {} default default⟩
instance : Inhabited ChunkSrc := ⟨.mk {} "" default default true false⟩
instance : Inhabited LValue := ⟨.var {} ""⟩
instance : Inhabited Stmt := ⟨.expr {} default⟩

/-- The names a body's statements declare (also inside loop bodies): the locals a loop
invariant may read (SPEC-v3 §9.7), kept as they are when its claim is resolved. -/
partial def stmtNames : List Stmt → List String
  | [] => []
  | s :: rest =>
    (match s with
      | .valDecl _ n _ _ | .varDecl _ n _ _ => [n]
      | .valTuple _ pats _ => pats.filterMap id
      | .forRange _ v _ _ _ b | .lanesFor _ _ v _ _ _ b => v :: stmtNames b
      | .whileLoop _ _ _ b => stmtNames b
      | .forIn _ vs _ b => vs ++ stmtNames b
      | .forChunks _ _ idx srcs b => idx :: srcs.map (fun (.mk _ n _ _ _ _) => n) ++ stmtNames b
      | _ => []) ++ stmtNames rest


def Expr.pos : Expr → Pos
  | .intLit p .. | .floatLit p .. | .boolLit p .. | .unitLit p | .ident p .. | .unary p .. | .binary p ..
  | .call p .. | .tyCall p .. | .methodCall p .. | .field p .. | .index p .. | .ifE p .. | .whenE p ..
  | .block p .. | .arrayLit p .. | .arrayRepeat p .. | .tuple p .. | .tupleField p ..
  | .vecCons p .. | .null p | .safeMember p .. | .elvis p .. | .tryE p .. | .unwrap p ..
  | .isE p .. | .whenS p .. | .bytesLit p .. | .strLit p .. | .bufCons p .. | .parReduce p .. | .lambda p .. | .arena p .. => p

def WhenSArm.pos : WhenSArm → Pos | .mk p _ _ => p
def WhenSArm.pats : WhenSArm → List WhenPat | .mk _ ps _ => ps
def WhenSArm.body : WhenSArm → Expr | .mk _ _ b => b

def WhenPat.pos : WhenPat → Pos
  | .name p _ | .isV p _ => p
  | .lit e => e.pos

def Arg.pos : Arg → Pos | .mk p _ _ _ => p
def Arg.name : Arg → Option String | .mk _ n _ _ => n
def Arg.value : Arg → Expr | .mk _ _ v _ => v
def Arg.trailing : Arg → Bool | .mk _ _ _ tr => tr

def WhenArm.pos : WhenArm → Pos | .mk p _ _ => p
def WhenArm.cond : WhenArm → Expr | .mk _ c _ => c
def WhenArm.body : WhenArm → Expr | .mk _ _ b => b

def LValue.pos : LValue → Pos
  | .var p _ | .index p _ _ | .field p _ _ => p

/-- The variable at the root of an lvalue (`a` in `a[i][j]`). -/
def LValue.root : LValue → String
  | .var _ n => n
  | .index _ b _ | .field _ b _ => b.root

def Stmt.pos : Stmt → Pos
  | .valDecl p .. | .varDecl p .. | .assign p .. | .forRange p .. | .ret p .. | .expr p ..
  | .valTuple p .. | .forChunks p .. | .whileLoop p .. | .brk p | .lanesFor p .. | .forIn p .. => p

def ChunkSrc.pos : ChunkSrc → Pos | .mk p .. => p
def ChunkSrc.name : ChunkSrc → String | .mk _ n .. => n
def ChunkSrc.src : ChunkSrc → Expr | .mk _ _ s .. => s
def ChunkSrc.size : ChunkSrc → Expr | .mk _ _ _ z .. => z
def ChunkSrc.exact : ChunkSrc → Bool | .mk _ _ _ _ e _ => e
def ChunkSrc.elems : ChunkSrc → Bool | .mk _ _ _ _ _ x => x

/-- A function parameter: `name: T`, `name: &T`, `name: &mut T`. -/
structure Param where
  pos  : Pos
  name : String
  mode : BorrowKind := .own
  ty   : TypeExpr
  /-- `name: T = e` (SPEC-v3 §1.2): the default value, an expression over constants and
  earlier parameters; a call that does not give the argument evaluates it. -/
  default : Option Expr := none
  gpuAttr : Gpu.Attr := .plain
  /-- `@constant`: a read-only shader buffer in the Metal `constant` address space. -/
  gpuConstant : Bool := false
  deriving Repr, BEq, Inhabited

/-- A record field: `val name: T` (v0 only has `val` fields; `mutable` is reserved for `var`). -/
structure FieldDecl where
  pos     : Pos
  name    : String
  ty      : TypeExpr
  mutable : Bool := false
  /-- `val f: T = e` (SPEC-v3 §1.2): the default value (constants and earlier fields). -/
  default : Option Expr := none
  /-- `private val f: T` (SPEC-v3 §8.1, "Private fields"): only code of the declaring file
  reads, writes or constructs it. -/
  priv : Bool := false
  /-- For a private field: the lines `[start, stop)` of the combined source that hold the
  declaring file, set by `Pkg.Resolve`; `none` in a source of one file (no other file). -/
  privLines : Option (Nat × Nat) := none
  gpuAttr : Gpu.Attr := .plain
  deriving Repr, BEq, Inhabited

/-- Function body forms. -/
inductive FunBody where
  /-- `fun f(...): T = expr` -/
  | expr (e : Expr)
  /-- `fun f(...): T { stmts }` -/
  | block (pos : Pos) (stmts : List Stmt)
  /-- `extern fun f(...): T` (no body). -/
  | none
  deriving Repr, BEq, Inhabited

/-- `ensures claim [proof by <lean text>]` (v1 §6): one law about the function. -/
structure EnsuresDecl where
  pos      : Pos
  claim    : Expr
  proof    : Option String := none
  proofPos : Pos := {}
  deriving Repr, BEq, Inhabited

/-- `invariant (claim) [proof by T | proof <start by T, step by T>]` on a `for (i in lo until
hi)` or `while` loop (SPEC-v3 §9.7, "Loop invariants"): a `Bool` over the locals in scope (and
the loop variable). `start` proves it on entry, `step` that one pass keeps it; `proof by T`
gives both the same script, and with no proof both are `simp`. Erased at run time. -/
structure LoopInv where
  pos      : Pos
  claim    : Expr
  start    : Option String := none
  step     : Option String := none
  proofPos : Pos := {}
  deriving Repr, BEq, Inhabited

/-- `[export|extern|inline] fun name(params): ret contract* body`. `ret = none` means `Unit`
for block bodies; for expression bodies Elab may infer it from the expression. -/
structure FunDecl where
  origin : ModuleOrigin := .user
  pos      : Pos
  name     : String
  params   : List Param
  ret      : Option TypeExpr
  body     : FunBody
  isExport : Bool := false
  isExtern : Bool := false
  /-- `inline fun` (v1 §4.7). -/
  isInline : Bool := false
  /-- `requires` clauses in source order, each with the position of its keyword (v1 §6). -/
  requires : List (Pos × Expr) := []
  ensures  : List EnsuresDecl := []
  /-- `@hw("name")`: a hardware intrinsic's reference implementation (v1 §8). Only the
  compiler's prelude `Clever/Prelude/hw.clv` may carry it (`Driver.parse`). -/
  hw       : Option String := none
  /-- `@native(g)` (SPEC-v1 §8.5): the function keeps its body as the reference and names
  `g`, a function with the same signature that the optimized C build calls instead.
  Accepted only in the compiler's prelude and in package `std` (`Driver.finishParse`,
  `Pkg.resolve`). -/
  native   : Option (Pos × String) := none
  /-- `const fun` (v2 §3.1): may also be evaluated at compile time. -/
  isConst  : Bool := false
  /-- `decreases (m)` / `decreases (m1, m2)` (SPEC-v3 §3.7): the termination measure of a
  recursive function, lexicographic over the components; `[]` when absent. -/
  decreases : List Expr := []
  /-- Position of the `decreases` keyword. -/
  decreasesPos : Pos := {}
  /-- The `invariant` clauses of the body's loops, by the position of the loop's keyword
  (SPEC-v3 §9.7). -/
  loopInvs : List (Pos × LoopInv) := []
  /-- `partial fun` (SPEC-v3 §4.2): the program fragment; may diverge. -/
  isPartial : Bool := false
  /-- `unsafe fun` (SPEC-v3 §11.4): may use `RawPtr` and its operations; callable only from
  unsafe code. -/
  isUnsafe : Bool := false
  /-- `suspend fun` (SPEC-v3 §10.2): the program fragment; may suspend (await, scopes). -/
  isSuspend : Bool := false
  /-- `kernel fun` (SPEC-v3 §5.2): the body and its callees satisfy the GPU kernel profile. -/
  isKernel : Bool := false
  gpuStage : Option Gpu.Stage := none
  workgroup : List Nat := []
  sharedVars : List Param := []
  /-- `comptime fun` (SPEC-v3 §7.3): exists only at compile time (constant initializers,
  array sizes, module arguments and other comptime functions call it); no backend and no
  Lean model sees it. -/
  isComptime : Bool := false
  /-- `macro fun` (SPEC-v3 §7.4): a comptime function returning Clever source, run by
  `generate`. -/
  isMacro : Bool := false
  /-- `@noabort` (SPEC-v3 §4.3): an obligation that no trap site remains. -/
  noabort  : Bool := false
  /-- `@noabort(strict)`: also no allocation, check point or host call (SPEC-v3 §4.3). -/
  noabortStrict : Bool := false
  /-- `@cold` (SPEC-v3 §6.13): a path the caller does not expect to take. -/
  cold     : Bool := false
  /-- `@inline(always)` (SPEC-v3 §6.13): the C compiler inlines every call. -/
  inlineAlways : Bool := false
  /-- `@musttail` (SPEC-v3 §6.13): calls into the recursive group are tail calls. -/
  musttail : Bool := false
  /-- `@preserve_none` (SPEC-v3 §6.13): the C calling convention that saves no register. -/
  preserveNone : Bool := false
  /-- `pure extern fun` (SPEC-v3 §4.5, §4.7): deterministic, no side effects. -/
  isPure   : Bool := false
  /-- `models g` on a `pure extern` (SPEC-v3 §4.7): `g` is its meaning. -/
  models   : Option (Pos × String) := none
  /-- `ensures P exists by <tactics>` on a `pure extern` (SPEC-v3 §4.7): the proof that a
  result satisfying every `ensures` clause exists whenever the `requires` hold. -/
  existsProof : Option (Pos × String) := none
  /-- `@symbol("sym")` on a capability member (SPEC-v3 §4.4, §4.6): the host symbol a
  `--caps=host` build calls (default `C_m` for member `m` of `cap class C`). -/
  hostSymbol : Option String := none
  /-- `@variadic(N)` on an `extern fun` (issue #57): the host function is a C variadic
  function whose first `N` parameters (not counting a capability member's receiver `this`)
  are its fixed parameters, and the rest are passed through `...`. With its position. -/
  variadic : Option (Pos × Nat) := none
  /-- A member of `cap class C` (SPEC-v3 §4.4): `some C`. Its first parameter is the
  receiver `this`. -/
  capOf    : Option String := none
  /-- `private` on a member of a `cap class` (SPEC-v3 §4.4): only the class's own members
  call it. -/
  capPrivate : Bool := false
  /-- `fun <T, U> f(..)` (SPEC-v3 §3.2): the type parameters, with their positions. -/
  tparams : List (Pos × String) := []
  /-- `<T: A + B>` (SPEC-v3 §3.4): the traits each type parameter must implement. -/
  bounds : List (String × List String) := []
  /-- A trait method without a default body (SPEC-v3 §3.4): no body; every impl gives one. -/
  traitReq : Bool := false
  /-- `operator fun H.plus(this, other: ..)` (SPEC-v3 §3.4): the function `H$plus`, which
  `a + b` calls when `a` has type `H`. -/
  isOperator : Bool := false
  /-- An associated constant of a trait or impl, `const SIZE: U64 [= e]` (SPEC-v3 §3.4): a
  method `SIZE()` without receiver, read as `T.SIZE`. -/
  assocConst : Bool := false
  deriving Repr, BEq, Inhabited

/-- `law name(params): claim  proof by <tactics>`. `claim` must elaborate to `Bool`.
`proof` is the raw Lean tactic text (from `Tok.proofText`), `none` if absent. -/
structure LawDecl where
  pos      : Pos
  name     : String
  params   : List Param
  claim    : Expr
  proof    : Option String := none
  proofPos : Pos := {}
  /-- `test "name" [(params)] { body }` (SPEC-v3 §8.11): an in-source test, carried as a law
  through resolution so it sees its file's names; `name` is the test's text and `claim` its
  body (a block, `Unit`). Builds drop it (`Syntax.Tests.strip`); `clever test` and
  `clever spec-mutate` run it (`Syntax.Tests.lower`). Never in a lock, a model or the gate. -/
  test     : Bool := false
  deriving Repr, BEq, Inhabited

/-- `const NAME: T = expr` -/
structure ConstDecl where
  pos   : Pos
  name  : String
  ty    : TypeExpr
  value : Expr
  deriving Repr, BEq, Inhabited

/-- Where the proofs of a type's derived laws are checked (SPEC-v3 §8.9): `own`, the type is
the entry file's; `support`, a type of another file whose definitions are visible here (its
package's, or `std`'s), checked when that file is the entry, and here only when the laws of
an `own` type need them; `foreign`, another package's, whose definitions are sealed here, so
nothing can be proven about them. -/
inductive ProofRole where
  | own | support | foreign
  deriving Repr, BEq, Inhabited

/-- The role of a declared type's derived laws, and the type's package. -/
structure DerivedProofs where
  role : ProofRole := .own
  pkg  : String := ""
  deriving Repr, BEq, Inhabited

/-- `data Name(val f1: T1, val f2: T2)` -/
structure DataDecl where
  gpu : Bool := false
  pos    : Pos
  name   : String
  fields : List FieldDecl
  /-- `cap class Name models M { members }` (SPEC-v3 §4.4): the model type `M`. The parser
  leaves `fields` empty and the members in `capMembers`; `Core.Caps.desugar` copies `M`'s
  fields (so the capability has its model's layout) and lifts the members to top-level
  functions named `Name$member`. -/
  capModel : Option (Pos × String) := none
  /-- `@world cap class` (SPEC-v3 §4.4; only in the compiler's `io.clv` prelude): members
  always run the host, in model mode too; the Lean model uses the model functions. -/
  capWorld : Bool := false
  capMembers : List FunDecl := []
  /-- `actor class Name(var f: T, ..) { fun m(..) .. }` (SPEC-v3 §10.2): the state is
  `fields` (each `var`), the members read and assign them by name. -/
  isActor : Bool := false
  /-- `locked class` (SPEC-v3 §10.12): an actor class (`isActor`) whose members run on the
  caller's thread under the object's lock; `A(..).share()` makes a `Locked<A>`. -/
  isLocked : Bool := false
  actorMembers : List FunDecl := []
  /-- `data Pair<A, B>(..)` (SPEC-v3 §3.2): the type parameters, with their positions. -/
  tparams : List (Pos × String) := []
  /-- `@derive(Eq, Ord)` (SPEC-v3 §3.6): the traits to derive, with the attribute's position. -/
  derives : List (Pos × String) := []
  /-- `: Tr by f` (SPEC-v3 §3.4): (position, trait, field) of each delegation. -/
  delegates : List (Pos × String × String) := []
  /-- `value class Name(val v: T) requires .. { .. }` (SPEC-v3 §1.2): one field; the
  `requires` clauses are checked at every construction (the function `Name$new`). -/
  isValue : Bool := false
  requires : List (Pos × Expr) := []
  /-- `@align(N)`: explicit minimum alignment in bytes (power of two, `0` = natural). -/
  align : Nat := 0
  /-- Member functions written in the body (`data R(..) { fun f(this) .. }`): the parser
  lifts them to the top-level functions `R$f` (`Decl.expandMembers`), so this is `[]` after
  parsing. -/
  members : List FunDecl := []
  /-- Do the laws of the impls derived for this type carry their proofs (SPEC-v3 §3.6)?
  `Pkg.resolve` says no for a type of another file. -/
  derivedProofs : DerivedProofs := {}
  deriving Repr, BEq, Inhabited

/-- One variant of an `enum`: `Name`, `Name(val f: T, ...)`, `Name = 3`. -/
structure VariantDecl where
  pos    : Pos
  name   : String
  fields : List FieldDecl := []
  discr  : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- `enum Name(: Repr)? { V1, V2(val f: T), ... }` (SPEC-v3 §1.1). -/
structure EnumDecl where
  pos      : Pos
  name     : String
  repr     : Option TypeExpr := none
  variants : List VariantDecl
  /-- `enum E<T> { .. }` (SPEC-v3 §3.2): the type parameters, with their positions. -/
  tparams : List (Pos × String) := []
  /-- `@derive(Eq, Ord)` (SPEC-v3 §3.6): the traits to derive, with the attribute's position. -/
  derives : List (Pos × String) := []
  /-- Member functions (lifted by the parser like `DataDecl.members`). -/
  members  : List FunDecl := []
  /-- As `DataDecl.derivedProofs`. -/
  derivedProofs : DerivedProofs := {}
  deriving Repr, BEq, Inhabited

/-- `instance X = Name(e1, ..., ek)` (v2 §3.1). -/
structure InstanceDecl where
  pos       : Pos
  name      : String
  modulePos : Pos
  module    : String
  args      : List Expr
  deriving Repr, BEq, Inhabited

/-- `trait Name { fun m(..) .. }` (SPEC-v3 §3.4): method signatures, with optional default
bodies (`traitReq` marks the ones without). A receiver is the parameter `this: This`. -/
structure TraitDecl where
  pos     : Pos
  name    : String
  methods : List FunDecl
  /-- `trait Ord : Eq` (SPEC-v3 §3.4): the supertraits. -/
  supers  : List String := []
  /-- `law name(params): claim` over `This` (SPEC-v3 §3.4). -/
  laws    : List LawDecl := []
  /-- `trait Codec<F>` (SPEC-v3 §3.4): marker type parameters. A use `Codec<Scale>` names
  the trait `Codec<Scale>`, the copy with `F` replaced by `Scale` (`Traits.instMarkers`). -/
  tparams : List (Pos × String) := []
  deriving Repr, BEq, Inhabited

/-- `impl Trait for Head { fun m(..) = .. }` (SPEC-v3 §3.4). -/
structure ImplDecl where
  pos     : Pos
  trait   : String
  head    : TypeExpr
  methods : List FunDecl
  /-- `impl<T: B> Tr for H<T>` (SPEC-v3 §3.4): a generic impl's type parameters and bounds. -/
  tparams : List (Pos × String) := []
  bounds  : List (String × List String) := []
  /-- `law name proof by ..`: the proofs this impl gives for the trait's laws. -/
  laws    : List (Pos × String × String × Pos) := []
  deriving Repr, BEq, Inhabited

/-- A top-level declaration. `module` and `instance` (v2 §3) exist only between the parser
and `Core.Instantiate`, which replaces them by the instances' copies. -/
inductive Decl where
  | const (d : ConstDecl)
  | data (d : DataDecl)
  | func (d : FunDecl)
  | law (d : LawDecl)
  /-- `module Name(P1: T1, ...) { decls }`: the members are `const`, `data`, `fun` and `law`
  declarations. -/
  | module (pos : Pos) (name : String) (params : List Param) (decls : List Decl)
  | inst (d : InstanceDecl)
  /-- `enum E { .. }` (SPEC-v3 §1). -/
  | enum (d : EnumDecl)
  /-- `@limits(heap = N unit, stack = N unit)` (SPEC-v3 §2.1, §2.5): the program's resource
  limits in bytes (units `B`, `KiB`, `MiB`). -/
  | limits (pos : Pos) (heap : Option Nat) (stack : Option Nat)
  /-- `@budget(code = N unit)` (SPEC-v3 §6.7): the code-size budget in bytes. -/
  | budget (pos : Pos) (code : Nat)
  /-- `@sandbox(connect = [443], listen = [8080], read = ["/etc"])`: what the program's
  executable may use beyond its capabilities' own, which the kernel sandbox enforces
  (`Backend.Sandbox`): outbound TCP to the `connect` ports, binding and accepting TCP on the
  `listen` ports, reading (never writing) beneath the absolute `read` paths, nothing else. A
  program that says it always installs the sandbox (`clever c --exe`, `clever build`). -/
  | sandbox (pos : Pos) (connect : List Nat) (listen : List Nat) (read : List String)
  /-- `@consensus` (SPEC-v3 §5.7): the program is consensus code; floats are rejected. -/
  | consensus (pos : Pos)
  /-- `@unroll` (`true`) / `@rolled` (`false`) of the range loops, by the position of their
  `for` (SPEC-v2 §7.2). The parser collects them into one declaration at the end. -/
  | loopHints (hints : List (Pos × Bool))
  /-- `trait` and `impl` (SPEC-v3 §3.4); `Core.Traits.desugar` turns them into functions. -/
  | trait (d : TraitDecl)
  | impl (d : ImplDecl)
  /-- `type E = T` inside a module (SPEC-v3 §16.9.2): a member naming a type, so a module
  parameter's interface has an element type `F.E`. `Core.Instantiate` replaces every use. -/
  | typeAlias (pos : Pos) (name : String) (ty : TypeExpr)
  deriving Repr, BEq, Inhabited

def Decl.name : Decl → String
  | .const d => d.name | .data d => d.name | .func d => d.name | .law d => d.name
  | .module _ n .. => n | .inst d => d.name | .enum d => d.name | .limits .. => "@limits"
  | .budget .. => "@budget"
  | .sandbox .. => "@sandbox"
  | .consensus .. => "@consensus"
  | .loopHints .. => "@unroll"
  | .trait d => d.name | .impl d => if d.trait.isEmpty then "impl" else s!"impl {d.trait}"
  | .typeAlias _ n _ => n

def Decl.pos : Decl → Pos
  | .const d => d.pos | .data d => d.pos | .func d => d.pos | .law d => d.pos
  | .module p .. => p | .inst d => d.pos | .enum d => d.pos | .limits p .. => p
  | .budget p _ => p
  | .sandbox p .. => p
  | .consensus p => p
  | .loopHints hs => (hs.head?.map (·.1)).getD {}
  | .trait d => d.pos | .impl d => d.pos
  | .typeAlias p .. => p

/-- A declaration followed by its member functions as top-level functions `Name$f`
(SPEC-v3 §1.2: members are extension functions of their type). Inherent `impl T { .. }` blocks
(which carry an empty `trait` name) expand to their `T$f` methods here too. -/
def Decl.expandMembers : Decl → List Decl
  | .data d => .data { d with members := [] } :: d.members.map .func
  | .enum d => .enum { d with members := [] } :: d.members.map .func
  | .impl d => if d.trait.isEmpty then d.methods.map .func else [.impl d]
  | d => [d]

/-- A parsed `.clv` file: declarations in source order (declarations may refer to later ones). -/
structure Program where
  decls : List Decl
  /-- Deferred hidden-declaration visibility errors from `Pkg.Resolve` for value positions,
  reported by `Elab` only if a local or `this` receiver does not resolve the name. -/
  hiddenErrs : List (Pos × String × String) := []
  /-- Original source alias names for aliased imports (`import pkg.{orig as alias}`) from
  `Pkg.Resolve`, keyed by `(pos, gname)`. -/
  aliasSrc : List (Pos × String × String) := []
  deriving Repr, BEq, Inhabited

end Clever.Syntax
