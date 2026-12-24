import Clever.Par
import Clever.Core.Core

/-!
# Clever.Core.Ownership — v0 borrow / aliasing checker on Core

Owner: ownership component. Runs after Elab, before Lower; it does not change the program.

The checker walks every function body, law claim and constant initializer, keeping a flat
table of binders (Core binder names are unique per function, invariant 2) with their kind:
by-value / `&` / `&mut` parameter, `val`, `var`, or `for` variable. It re-checks the rules Elab
already enforces with friendlier messages (assignability, `&mut` roots) so that hand-built or
transformed Core is also checked, and adds the rules Elab does not check: no aliasing of a
`&mut` argument within one call (except range views whose overlap is checked, SPEC-v2
§4.2), and no write by a later argument to the root of a `&` argument of the same call.
-/

namespace Clever.Core.Ownership

open Clever (Pos)

/-- What a name is bound to inside a function. -/
inductive Binder where
  | param (m : BorrowMode)
  | val
  | var
  | forVar
  deriving Repr, BEq, Inhabited

structure Ctx where
  funcs : Std.HashMap String Func := {}
  where_ : String := ""
  /-- Pairs of range views (v2 §4.2) whose overlap check (`SliceOp.disjoint`) immediately
  precedes the call or `copyFrom` being checked: these may share a root. -/
  disjoint : List (Place × Place) := []
  /-- The innermost enclosing loop, if any: `some true` for a `par` chunk loop, which
  `break` may not leave (SPEC-v2 §5.1). -/
  loop : Option Bool := none

abbrev OwnM := ReaderT Ctx (StateT (List (String × Binder)) (Except String))

/-- Strip Elab's renaming suffix (`x'2` ↦ `x`) for messages. -/
def displayName (n : String) : String := (n.splitOn "'").headD n

def err {α} (p : Pos) (msg : String) : OwnM α := do
  let w := (← read).where_
  throw (p.errorAt (if w.isEmpty then msg else s!"{msg} (in {w})"))

def binder? (n : String) : OwnM (Option Binder) := return (← get).lookup n

def bind (n : String) (b : Binder) : OwnM Unit := modify ((n, b) :: ·)

def describe : Binder → String
  | .val => "a `val` (declare it with `var` to make it mutable)"
  | .var => "a `var`"
  | .forVar => "a `for` loop variable"
  | .param .own => "a by-value parameter (declare it `&mut` to modify the caller's value)"
  | .param .ref => "a `&` (read-only) parameter"
  | .param .refMut => "a `&mut` parameter"

def pick (q p : Pos) : Pos := if q.isNone then p else q

/-- A variable read/borrow must use the binder's mode (`own` for locals). -/
def checkVarMode (p : Pos) (n : String) (m : BorrowMode) : OwnM Unit := do
  match ← binder? n with
  | none => err p s!"unknown variable `{displayName n}`"
  | some (.param m') =>
    if m != m' then err p s!"borrow mode mismatch for parameter `{displayName n}`"
  | some _ =>
    if m != .own then err p s!"local `{displayName n}` used as a borrowed parameter"

/-- The root of a place that is written (assignment target or `&mut` argument) must be a
`var` local or a `&mut` parameter. -/
def checkMutRoot (p : Pos) (what : String) (pl : Place) : OwnM Unit := do
  let r := pl.root
  if pl.isConstRoot then err p s!"{what} `{r}`: it is a constant"
  match ← binder? r with
  | none => err p s!"{what} `{displayName r}`: unknown variable"
  | some .var => pure ()
  | some (.param .refMut) => pure ()
  | some b => err p s!"{what} `{displayName r}`: it is {describe b}"

mutual
/-- Does the expression mention variable `r` (read, borrow, or assignment)? -/
partial def mentionsE (r : String) : Expr → Bool
  | .lit .. | .boolLit .. | .unit _ | .const .. | .unreachable _ | .unwrapFail .. => false
  | .var _ n _ => n == r
  | .unary _ _ a | .cast _ _ a => mentionsE r a
  | .binary _ _ _ a b => mentionsE r a || mentionsE r b
  | .intrinsic _ _ as => as.any (mentionsE r)
  | .call _ _ _ args => args.any (mentionsA r)
  | .field _ x .. => mentionsE r x
  | .index _ _ a i _ => mentionsE r a || mentionsE r i
  | .record _ _ fs | .arrayLit _ fs => fs.any (mentionsE r)
  | .arrayRepeat _ e _ => mentionsE r e
  | .ite _ c a b => mentionsE r c || mentionsE r a || mentionsE r b
  | .block _ ss res => ss.any (mentionsS r) || mentionsE r res
  | .prim _ _ as | .tuple _ as => as.any (mentionsE r)
  | .ofPlace _ p => mentionsP r p
  | .sliceOp _ _ _ ps as _ => ps.any (mentionsP r) || as.any (mentionsE r)
  | .construct _ _ as => as.any (mentionsE r)
  | .cases _ s arms d => mentionsE r s || arms.any (mentionsE r ·.body) || d.any (mentionsE r)
  | .variantField _ x _ _ => mentionsE r x

partial def mentionsP (r : String) : Place → Bool
  | .var _ n _ => n == r
  | .const _ n => n == r
  | .index _ _ b i _ => mentionsP r b || mentionsE r i
  | .field _ b .. => mentionsP r b
  | .variantField _ b _ _ => mentionsP r b
  | .sub _ _ b o n _ => mentionsP r b || mentionsE r o || mentionsE r n
  | .records _ _ b o n _ => mentionsP r b || mentionsE r o || mentionsE r n

partial def mentionsA (r : String) : CallArg → Bool
  | .val e | .refTemp e => mentionsE r e
  | .ref p | .refMut p => mentionsP r p

partial def mentionsS (r : String) : Stmt → Bool
  | .let _ _ _ _ e | .letTuple _ _ e => mentionsE r e
  | .assign _ p v => mentionsP r p || mentionsE r v
  | .forRange _ _ _ lo hi body => mentionsE r lo || mentionsE r hi || body.any (mentionsS r)
  | .forChunks _ _ _ srcs body =>
    srcs.any (fun s => mentionsP r s.src) || body.any (mentionsS r)
  | .while _ c m body => mentionsE r c || m.any (mentionsE r) || body.any (mentionsS r)
  | .brk _ => false
  | .ret _ v => mentionsE r v
  | .expr _ e => mentionsE r e
end

mutual
/-- May evaluating the expression write (any part of) variable `r`? True when it contains an
assignment to a place rooted at `r`, or a call that passes a place rooted at `r` as `&mut`.
(Core has no other way to write a variable: constants are immutable and a callee can only
write the caller's variables through its `&mut` parameters.) -/
partial def writesE (r : String) : Expr → Bool
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. | .unreachable _ | .unwrapFail .. => false
  | .unary _ _ a | .cast _ _ a => writesE r a
  | .binary _ _ _ a b => writesE r a || writesE r b
  | .intrinsic _ _ as => as.any (writesE r)
  | .call _ _ _ args => args.any (writesA r)
  | .field _ x .. => writesE r x
  | .index _ _ a i _ => writesE r a || writesE r i
  | .record _ _ fs | .arrayLit _ fs => fs.any (writesE r)
  | .arrayRepeat _ e _ => writesE r e
  | .ite _ c a b => writesE r c || writesE r a || writesE r b
  | .block _ ss res => ss.any (writesS r) || writesE r res
  | .prim _ _ as | .tuple _ as => as.any (writesE r)
  | .ofPlace _ p => writesP r p
  | .sliceOp _ _ op ps as _ =>
    (op.written ps).any (·.root == r) ||
      ps.any (writesP r) || as.any (writesE r)
  | .construct _ _ as => as.any (writesE r)
  | .cases _ s arms d => writesE r s || arms.any (writesE r ·.body) || d.any (writesE r)
  | .variantField _ x _ _ => writesE r x

/-- May evaluating the place (its index expressions) write variable `r`? -/
partial def writesP (r : String) : Place → Bool
  | .var .. | .const .. => false
  | .index _ _ b i _ => writesP r b || writesE r i
  | .field _ b .. => writesP r b
  | .variantField _ b _ _ => writesP r b
  | .sub _ _ b o n _ => writesP r b || writesE r o || writesE r n
  | .records _ _ b o n _ => writesP r b || writesE r o || writesE r n

partial def writesA (r : String) : CallArg → Bool
  | .val e | .refTemp e => writesE r e
  | .ref p => writesP r p
  | .refMut p => p.root == r || writesP r p

partial def writesS (r : String) : Stmt → Bool
  | .let _ _ _ _ e | .letTuple _ _ e => writesE r e
  | .assign _ p v => p.root == r || writesP r p || writesE r v
  | .forRange _ _ _ lo hi body => writesE r lo || writesE r hi || body.any (writesS r)
  -- a write to a `&mut` chunk is a write to its source's root
  | .forChunks _ _ _ srcs body =>
    srcs.any (fun s => writesP r s.src) || body.any (writesS r) ||
      srcs.any fun s => s.mode == .refMut && s.src.root == r && body.any (writesS s.name)
  | .while _ c m body => writesE r c || m.any (writesE r) || body.any (writesS r)
  | .brk _ => false
  | .ret _ v => writesE r v
  | .expr _ e => writesE r e
end

/-- The view pairs checked by the `disjoint` statements at the end of a block's statements
(Elab puts them right before the call or `copyFrom` that is the block's result). -/
def trailingDisjoint (ss : List Stmt) : List (Place × Place) :=
  (ss.reverse.takeWhile fun
    | .expr _ (.sliceOp _ _ .disjoint [_, _] _ _) => true
    | _ => false).filterMap fun
    | .expr _ (.sliceOp _ _ .disjoint [a, b] _ _) => some (a, b)
    | _ => none

/-- May arguments (or `copyFrom` places) `a` and `b`, which have the same root, both be
borrowed in one call? Only two range views whose overlap is checked first (v2 §4.2). -/
def disjointOk (pairs : List (Place × Place)) (a b : Place) : Bool :=
  a.rangeRoot?.isSome && a.rangeRoot? == b.rangeRoot? &&
    pairs.any fun (x, y) => (x == a && y == b) || (x == b && y == a)

/-- The error for two borrows of one root (at least one `&mut`) that may not coexist. -/
def sharedRootMsg (r : String) (f : String) (a b : Place) (bMut : Bool) : String :=
  let wholeAndPart := (a matches .var .. && b.rangeRoot?.isSome) ||
    (b matches .var .. && a.rangeRoot?.isSome)
  if wholeAndPart then
    s!"`{f}` passes all of `{displayName r}` while borrowing part of it in another argument; pass two `sub` views of disjoint ranges instead"
  else if a.rangeRoot?.isSome && b.rangeRoot?.isSome then
    s!"`{displayName r}` is borrowed twice by `{f}` (at least once as `&mut`) without an overlap check"
  else
    s!"`{displayName r}` is passed as `&mut` to `{f}` and also {if bMut then "passed as `&mut`" else "borrowed"} in another argument of the same call"

mutual
partial def chkE (p : Pos) (e : Expr) : OwnM Unit := do
  -- the permitted view pairs apply to this node only, not to its subexpressions
  let pairs := (← read).disjoint
  withReader ({ · with disjoint := [] }) (chkE' pairs p e)

partial def chkE' (pairs : List (Place × Place)) (p : Pos) : Expr → OwnM Unit
  | .var _ n m => checkVarMode p n m
  | .lit .. | .boolLit .. | .unit _ | .const .. | .unreachable _ | .unwrapFail .. => pure ()
  | .construct _ _ as => as.forM (chkE p)
  | .cases _ s arms d => do
    chkE p s
    arms.forM (chkE p ·.body)
    d.forM (chkE p)
  | .variantField _ x _ _ => chkE p x
  | .unary _ _ a | .cast _ _ a => chkE p a
  | .binary _ q _ a b => do chkE (pick q p) a; chkE (pick q p) b
  | .intrinsic _ _ as => as.forM (chkE p)
  | .call _ q f args => chkCall (pick q p) f args pairs
  | .field _ r .. => chkE p r
  | .index _ q a i _ => do chkE (pick q p) a; chkE (pick q p) i
  | .record _ _ fs | .arrayLit _ fs => fs.forM (chkE p)
  | .arrayRepeat _ e _ => chkE p e
  | .ite _ c a b => do chkE p c; chkE p a; chkE p b
  | .block _ ss r => do
    ss.forM (chkS p)
    withReader ({ · with disjoint := trailingDisjoint ss }) (chkE p r)
  | .prim _ _ as | .tuple _ as => as.forM (chkE p)
  | .ofPlace _ pl => chkPlace p pl
  | .sliceOp _ q op ps as _ => do
    let q := pick q p
    ps.forM (chkPlace q)
    as.forM (chkE q)
    for dst in op.written ps do checkMutRoot q "cannot write through" dst
    -- `copyFrom`: the two ranges must not overlap: different roots, or two range views of
    -- one root whose overlap check precedes it (v2 §4.2)
    if let (.copyFrom, [dst, src]) := (op, ps) then
      if dst.root == src.root && !disjointOk pairs dst src then
        err q s!"`copyFrom`: source and destination are both `{displayName dst.root}`; use two `sub` views of it (their overlap is checked) or two different variables"

partial def chkPlace (p : Pos) : Place → OwnM Unit
  | .var _ n m => checkVarMode p n m
  | .const _ _ => pure ()
  | .index _ q b i _ => do chkPlace (pick q p) b; chkE (pick q p) i
  | .field _ b .. => chkPlace p b
  | .variantField _ b _ _ => chkPlace p b
  | .sub _ q b o n _ => do chkPlace (pick q p) b; chkE (pick q p) o; chkE (pick q p) n
  | .records _ q b o n _ => do chkPlace (pick q p) b; chkE (pick q p) o; chkE (pick q p) n

partial def chkS (p : Pos) (s : Stmt) : OwnM Unit := do
  let q := pick s.pos p
  match s with
  | .let _ n _ m init =>
    chkE q init
    if (← binder? n).isSome then err q s!"binder `{n}` is declared twice"
    bind n (if m then .var else .val)
  | .assign _ pl v =>
    chkPlace q pl
    checkMutRoot q "cannot assign to" pl
    chkE q v
  | .forRange _ n _ lo hi body =>
    chkE q lo
    chkE q hi
    if (← binder? n).isSome then err q s!"binder `{n}` is declared twice"
    bind n .forVar
    withReader ({ · with loop := some false }) (body.forM (chkS q))
  | .while _ c m body =>
    chkE q c
    if let some m := m then chkE q m
    withReader ({ · with loop := some false }) (body.forM (chkS q))
  | .brk _ =>
    match (← read).loop with
    | none => err q "`break` outside a loop"
    | some true => err q "`break` cannot leave a `par for` body"
    | some false => pure ()
  | .ret _ v => chkE q v
  | .expr _ e => chkE q e
  | .letTuple _ names init =>
    chkE q init
    for (n?, _) in names do
      if let some n := n? then
        if (← binder? n).isSome then err q s!"binder `{n}` is declared twice"
        bind n .val
  | .forChunks _ par idx srcs body =>
    for s in srcs do
      chkPlace q s.src
      if s.mode == .refMut then checkMutRoot q "cannot take `&mut` chunks of" s.src
    -- a writable source's root differs from every other source's root (v1 §3.3)
    let indexed := (List.range srcs.length).zip srcs
    for (i, a) in indexed do
      if a.mode == .refMut then
        for (j, b) in indexed do
          if i != j && a.src.root == b.src.root then
            err q s!"`{displayName a.src.root}` is a writable source of this chunk loop and also another source; the sources must be different variables"
    -- inside the body the roots of the sources may not be named
    for s in srcs do
      if body.any (mentionsS s.src.root) then
        err q s!"`{displayName s.src.root}` is a source of this chunk loop and cannot be used inside its body (use the chunk variable)"
    if (← binder? idx).isSome then err q s!"binder `{idx}` is declared twice"
    bind idx .forVar
    for s in srcs do
      if (← binder? s.name).isSome then err q s!"binder `{s.name}` is declared twice"
      bind s.name (.param s.mode)
    withReader ({ · with loop := some par.isPar }) (body.forM (chkS q))

partial def chkCall (p : Pos) (f : String) (args : List CallArg)
    (pairs : List (Place × Place)) : OwnM Unit := do
  -- the callee's parameter modes must match the argument kinds
  match (← read).funcs[f]? with
  | none => err p s!"call to unknown function `{f}`"
  | some fn =>
    if fn.params.length != args.length then
      err p s!"`{f}` takes {fn.params.length} arguments, got {args.length}"
    for (prm, a) in fn.params.zip args do
      if prm.mode != a.mode then
        err p s!"argument for parameter `{prm.name}` of `{f}` is passed with the wrong borrow mode"
  for a in args do
    match a with
    | .val e | .refTemp e => chkE p e
    | .ref pl => chkPlace p pl
    | .refMut pl =>
      if pl.isConstRoot then err p s!"cannot pass constant `{pl.root}` as `&mut` to `{f}`"
      chkPlace p pl
      checkMutRoot p s!"cannot pass as `&mut` to `{f}`" pl
  -- exclusivity (v2 §4.2): the root of a `&mut` argument may be read by a by-value argument
  -- (the read completes before the call), never written by one; it may be borrowed by
  -- another argument only when both are range views whose overlap check precedes the call
  let indexed := (List.range args.length).zip args
  for (i, a) in indexed do
    if let .refMut pl := a then
      let r := pl.root
      for (j, b) in indexed do
        if i == j then continue
        match b with
        | .val _ | .refTemp _ =>
          if writesA r b then
            err p s!"`{displayName r}` is passed as `&mut` to `{f}` and modified by another argument of the same call"
        | .ref q | .refMut q =>
          if q.root == r && !disjointOk pairs pl q then
            err p (sharedRootMsg r f pl q (b matches .refMut _))
          -- index expressions of the other place may read `r` (evaluated before the call)
          if writesP r q then
            err p s!"`{displayName r}` is passed as `&mut` to `{f}` and modified by another argument of the same call"
  -- a `&` argument is a pointer taken at its position and read by the callee only after all
  -- arguments are evaluated, so no *later* argument may write its root (otherwise pointer
  -- backends would see the write and a by-value model would not)
  for (i, a) in indexed do
    if let .ref pl := a then
      let r := pl.root
      for (j, b) in indexed do
        -- a later `&mut` view of the same root whose overlap is checked writes other memory
        let b := match b with
          | .refMut q => if disjointOk pairs pl q then CallArg.ref q else b
          | _ => b
        if i < j && writesA r b then
          err p s!"`{displayName r}` is borrowed by `{f}` and modified by a later argument of the same call"
end

/-- Check the v0 ownership rules on an elaborated program:

* in one call, a variable passed as `&mut` (any place rooted at it) may be read but not
  written by the other arguments (v2 §4.2 rule 1: by-value arguments and index expressions
  are evaluated before the call); it may be borrowed by another argument only when both are
  range views (`X.sub(..)` chains, `Place.rangeRoot?`) and their overlap check
  (`SliceOp.disjoint`, inserted by Elab) immediately precedes the call (rule 2). The same
  holds for the two places of `copyFrom`;
* in one call, a variable borrowed as `&` (any place rooted at it) must not be written by a
  later argument of the same call (an assignment in a block, or a nested call passing it as
  `&mut`). Together with the previous rule this makes every borrow observe exactly the value
  at its argument position, so pointer semantics (Interp, C, wasm) and a copy-at-position
  model (`Elab.Eval`, the Lean model) agree;
* `&mut` arguments must be places rooted at a `var` local or a `&mut` parameter
  (not a `val`, a `&` parameter, a `for` variable or a `const`);
* assignments must target places rooted at a `var` local or a `&mut` parameter;
* borrows never escape: `ref`/`refMut` parameters are only read, written, or re-borrowed in
  calls (Core has no way to store or return a pointer, so this is a sanity check).

Returns `.ok ()` or the first violation as `"line:col: message"`. -/
def checkProgram (p : Program) : Except String Unit := do
  let funcs := p.funcIndex
  let ctx (w : String) : Ctx := { funcs, where_ := w }
  -- every function on its own, in parallel tasks (the first error in program order is the
  -- error, as one after the other)
  let checkFunc (f : Func) : Except String Unit := do
    let mut seen : List String := []
    for q in f.params do
      if seen.contains q.name then .error (f.pos.errorAt s!"duplicate parameter `{q.name}` of `{f.name}`")
      seen := q.name :: seen
    let init := f.params.reverse.map fun q => (q.name, Binder.param q.mode)
    if let some b := f.body then
      ((chkE f.pos b).run (ctx s!"function `{f.name}`")).run' init
    -- contract clauses (v1 §6): over the parameters; `ensures` also sees the result and the
    -- entry values of the `&mut` parameters
    for r in f.requires do
      ((chkE r.pos r.clause).run (ctx s!"`requires` of `{f.name}`")).run' init
    let extra : List (String × Binder) :=
      (match f.ret with
        | .tuple ts => (List.range ts.length).map fun k => (s!"result.{k}", Binder.val)
        | _ => [("result", Binder.val)]) ++
      (f.params.filter (·.mode == .refMut)).map fun q => (s!"old.{q.name}", Binder.param .ref)
    for e in f.ensures do
      ((chkE e.pos e.claim).run (ctx s!"`ensures` of `{f.name}`")).run' (extra ++ init)
  discard <| Par.parMapE checkFunc p.funcs.toArray
  for l in p.laws do
    for q in l.params do
      if q.mode != .own then
        .error (l.pos.errorAt s!"law parameter `{q.name}` of `{l.name}` must be passed by value")
    let init := l.params.reverse.map fun q => (q.name, Binder.param .own)
    ((chkE l.pos l.claim).run (ctx s!"law `{l.name}`")).run' init
  for c in p.consts do
    ((chkE c.pos c.init).run (ctx s!"constant `{c.name}`")).run' []

end Clever.Core.Ownership
