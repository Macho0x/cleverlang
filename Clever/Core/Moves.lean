import Clever.Par
import Clever.Core.Core
import Clever.Core.Ownership
import Clever.Core.ParOutline
import Clever.Core.Walk
import Clever.Core.Arenas

/-!
# Clever.Core.Moves — moves of heap values (SPEC-v3 §2.3, owner `bytes`)

Runs with the ownership checker (`Ownership.checkProgram` calls `checkProgram` last). A
heap value (`Ty.isHeap`: `Buf<T>`, `Bytes`) moves when it is read as a value
(`Expr.var t n .own` with `t.isHeap`: assignment, a by-value argument, a result); every
other use goes through a place (`b.len`, `b[i]`, `b.share()`, a `&`/`&mut` borrow). The
checker follows the evaluation order of `Core.lean` with the set of variables that *may*
have been moved on some path, and reports:

* a use of a moved variable: ``x was moved at L:C; write `x.share()` before the move to
  keep a second reference`` (an assignment of the whole variable re-initializes it);
* a move or `share()` of a variable in a call that also borrows it (the borrow would see
  a moved or no longer unique value); a second reference taken by a callee, or by copying
  heap elements, counts too when the borrow is `&mut` (`Shares`);
* a place rooted at a heap variable whose index expressions, assigned value or slice
  operation arguments write, move or share that variable: the place's address is taken
  first, and growth or a move could free the block behind it;
* heap values inside a `par for` body (§2.3: no allocation, `share()` or drop happens in a
  parallel region in this stage).

Loops are analysed to a fixed point, so a move in one iteration and a use in the next
is reported. Unreachable code (after `return`, `break` or `unreachable`) moves nothing.
-/

namespace Clever.Core.Moves

open Clever (Pos)

/-- The variables that may have been moved, with the first move's position; `none` when
control cannot reach the point. -/
abbrev State := Option (List (String × Pos))

def join : State → State → State
  | none, s | s, none => s
  | some a, some b => some (a ++ b.filter fun (n, _) => !(a.any (·.1 == n)))

/-- What a piece of code does with the variable `root` that may raise a reference count of
its blocks: a second reference taken here (`share()`, or the elements of a `Buf` of heap
values copied by `append`, `toBuf()` or a generic element read), or a borrow passed on as
parameter `idx` of `callee`.

A block is at level 1 when `root` holds its handle, at level 2 when an element of a level 1
block does, and so on: `b.share()` raises the count of level 1, `a[j]` read as a value that
of level 2, so `a[i] = a[j]` leaves the block written (level 1) unique. `level` is the
lowest level shared; `depth` the number of blocks the borrowed place goes through. -/
inductive Use where
  | share (root what : String) (level : Nat)
  | lend (root callee : String) (idx depth : Nat)

def Use.root : Use → String
  | .share r .. | .lend r .. => r

structure Ctx where
  where_ : String := ""
  /-- The lowest level of what a call of this function may leave a second reference to, in
  what it borrows as this parameter (`Shares.retains`); `none`: it leaves none. -/
  retains : String → Nat → Option Nat := fun _ _ => none
  /-- The records of the program: a record holding a heap value moves like one. -/
  env : Ty → Bool := fun _ => false
  /-- Checking capabilities (SPEC-v3 §4.4) rather than heap values: the messages differ and
  a field read of a variable is a partial move (destructuring). -/
  caps : Bool := false
  /-- The states at the `break`s of the innermost loop are collected here. -/
  inLoop : Bool := false
  /-- An instance of a generic function (SPEC-v3 §2.13): reading a heap element of a `Buf`
  as a value is a second reference there; user code writes `share()`. -/
  inst : Bool := false
  /-- The program's record definitions, to distinguish generic record instances from concrete records. -/
  datas : RecordEnv := []

structure St where
  cur : State := some []
  brks : State := none

abbrev MM := ReaderT Ctx (StateT St (Except String))

def err {α} (p : Pos) (msg : String) : MM α := do
  let w := (← read).where_
  throw (p.errorAt (if w.isEmpty then msg else s!"{msg} (in {w})"))

def displayName := Ownership.displayName

/-- The root variable of a place and the root's type, when the root is a heap variable. -/
def heapRoot? (env : Ty → Bool) : Place → Option String
  | .var t n _ => if env t then some n else none
  | .const .. => none
  | .index _ _ b _ _ | .field _ b _ _ _ | .sub _ _ b _ _ _ | .records _ _ b _ _ _
  | .variantField _ b _ _ => heapRoot? env b

/-- Every statement of a list, with the statements of the loops in it. -/
partial def allStmts (ss : List Stmt) : List Stmt := ss.flatMap fun st => st :: match st with
  | .forRange _ _ _ _ _ b | .forChunks _ _ _ _ b | .while _ _ _ b => allStmts b
  | _ => []

/-- Does a slice, array or `Buf` of type `t` hold heap values as its elements? Copying such
elements takes a second reference to each (SPEC-v3 §2.13). -/
def heapElems (datas : RecordEnv) : Ty → Bool
  | .buf e | .slice e | .array e _ => datas.holdsHeap e
  | _ => false

/-- May code that borrows a `t` reach a reference count through it? -/
def countedTy (datas : RecordEnv) (t : Ty) : Bool :=
  datas.isHeapTy t || datas.holdsHeap t || heapElems datas t

/-- The parameter a borrowed argument `k` (of `n`) of `callee` reaches: the member behind a
call on a locked object, the body of a spawned task. `none`: the locked object itself (its
state is reached only under its lock). -/
def lentTo (callee : String) (k n : Nat) (arity : String → Option Nat) : Option (String × Nat) :=
  if callee.startsWith "clv$locked$" then
    let member := (callee.drop "clv$locked$".length).toString
    if k == 0 then none else match arity member with
      | some m => some (member, m + k - n)
      | none => some (callee, k)
  else if callee.endsWith "$spawn" && k > 0 then
    some ((callee.dropEnd "$spawn".length).toString, k - 1)
  else some (callee, k)

/-- The blocks a place goes through (`Use`): its element steps. With `up`, the steps through an
enum value count too (its payload may be behind a block of its own), for a bound from above. -/
def depthP (up : Bool) : Place → Nat
  | .var .. | .const .. => 0
  | .index _ _ b _ _ => depthP up b + (if b.ty matches .array .. then 0 else 1)
  | .field _ b .. | .sub _ _ b _ _ _ | .records _ _ b _ _ _ => depthP up b
  | .variantField _ b _ _ => depthP up b + (if up then 1 else 0)

/-- The visitor of the uses of an expression: the uses of one expression node, and the chunk variables bound in
it (views of the elements of their source). -/
def useV (datas : RecordEnv) (arity : String → Option Nat)
    (acc : Array Use × Array (String × String)) (e : Expr) :
    Array Use × Array (String × String) :=
  let (us, al) := acc
  match e with
  | .sliceOp _ _ .bufShare ps _ _ => 
    (us ++ (ps.map fun p => Use.share p.root "`share()`" (depthP false p + 1)), al)
  | .sliceOp _ _ .bufAppend [_, src] _ _ =>
    (if heapElems datas src.ty then us.push (.share src.root "`append` of its elements" (elems src)) else us, al)
  | .sliceOp _ _ .bufOfSlice [src] _ _ =>
    (if heapElems datas src.ty then us.push (.share src.root "`toBuf()` of its elements" (elems src)) else us, al)
  | .ofPlace t p =>
    (if datas.isHeapTy t then us.push (.share p.root "a second reference to an element" (depthP false p + 1))
      else us, al)
  | .call _ _ callee args => Id.run do
    let mut us := us
    for (a, k) in args.zipIdx do
      match a with
      | .ref p | .refMut p =>
        if let some (g, i) := lentTo callee k args.length arity then
          us := us.push (.lend p.root g i (depthP false p))
      | _ => pure ()
    (us, al)
  | .block _ ss _ => (us, (allStmts ss).foldl (fun al s => match s with
      | .forChunks _ _ _ srcs _ => srcs.foldl (fun al c => al.push (c.name, c.src.root)) al
      | _ => al) al)
  | _ => (us, al)
where
  /-- The level of the elements of a slice place. -/
  elems (p : Place) : Nat := depthP false p + (if p.ty matches .array .. then 1 else 2)

/-- The uses of variable `r` among `us`, directly or through a chunk variable over it. -/
partial def usesOf (us : Array Use × Array (String × String)) (r : String) : Array Use := Id.run do
  let mut names := [r]
  let mut grew := true
  while grew do
    grew := false
    for (n, src) in us.2 do
      if names.contains src && !names.contains n then
        names := n :: names
        grew := true
  us.1.filter (names.contains ·.root)

/-- What the functions of a program do with the counts of the values they borrow. -/
structure Shares where
  funcs : Std.HashMap String Func := {}
  /-- The uses of each borrowed parameter (function, index) of a function with a body. -/
  uses : Std.HashMap (String × Nat) (Array Use) := {}
  /-- The borrowed parameters a function may take a second reference to, itself or through its
  callees, with the lowest level of it (a function without a body may do anything with a
  heap value). -/
  shared : Std.HashMap (String × Nat) Nat := {}
  /-- The functions that may call a member of a locked object, which can keep a reference. -/
  lockers : Std.HashSet String := {}

def Shares.arity (funcs : Std.HashMap String Func) (n : String) : Option Nat :=
  funcs[n]?.map (·.params.length)

/-- The summaries of every function: the least fixed point over the call graph. -/
partial def sharesOf (prog : Program) : Shares := Id.run do
  let funcs := prog.funcs.foldl (fun m f => m.insert f.name f) ({} : Std.HashMap String Func)
  let mut uses : Std.HashMap (String × Nat) (Array Use) := {}
  let mut shared : Std.HashMap (String × Nat) Nat := {}
  -- who lends its parameter to this one, and at what depth; who calls this function
  let mut lenders : Std.HashMap (String × Nat) (List ((String × Nat) × Nat)) := {}
  let mut callers : Std.HashMap String (List String) := {}
  let mut work : List ((String × Nat) × Nat) := []
  let mut lockWork : List String := []
  for f in prog.funcs do
    if f.name.startsWith "clv$locked$" then lockWork := f.name :: lockWork
    for g in f.codeExprs.flatMap (·.callees) do
      callers := callers.insert g (f.name :: callers.getD g [])
    let borrowed := f.params.zipIdx.filter fun (q, _) => q.mode != .own && countedTy prog.datas q.ty
    if borrowed.isEmpty then continue
    if f.body.isNone then
      for (_, i) in borrowed do work := ((f.name, i), 1) :: work
      continue
    let us := f.codeExprs.foldl (Core.foldExpr (useV prog.datas (Shares.arity funcs))) (#[], #[])
    for (q, i) in borrowed do
      let mine := usesOf us q.name
      uses := uses.insert (f.name, i) mine
      for u in mine do
        match u with
        | .share _ _ l => work := ((f.name, i), l) :: work
        | .lend _ g k d =>
          if funcs.contains g then
            lenders := lenders.insert (g, k) (((f.name, i), d) :: lenders.getD (g, k) [])
          else work := ((f.name, i), d + 1) :: work
  while !work.isEmpty do
    let (n, l) :: rest := work | break
    work := rest
    -- levels only go down, so this ends
    if shared[n]?.any (· ≤ l) then continue
    shared := shared.insert n l
    work := (lenders.getD n []).map (fun (m, d) => (m, l + d)) ++ work
  let mut lockers : Std.HashSet String := {}
  while !lockWork.isEmpty do
    let n :: rest := lockWork | break
    lockWork := rest
    if lockers.contains n then continue
    lockers := lockers.insert n
    lockWork := callers.getD n [] ++ lockWork
  return { funcs, uses, shared, lockers }

/-- May a call of `g` leave a second reference to what it borrows as parameter `i`? It must
be able to take one, and to put it somewhere that outlives the call: its result, a `&mut`
parameter, a locked object or another task. (A function that takes references only for
itself has dropped them when it returns.) The lowest level of what it shares, if so. -/
partial def Shares.retains (sh : Shares) (datas : RecordEnv) (g : String) (i : Nat) : Option Nat :=
  match sh.funcs[g]? with
  | none => some 1
  | some f =>
    if (f.body.isNone || f.isSuspend || countedTy datas f.ret || holds f.ret ||
      sh.lockers.contains g ||
      f.params.any fun q => q.mode == .refMut && (countedTy datas q.ty || holds q.ty))
    then sh.shared[(g, i)]? else none
where
  holds : Ty → Bool
    | .tuple ts | .adt _ ts => ts.any fun t => countedTy datas t || holds t
    | _ => false

/-- Do these uses leave a second reference to a block of variable `r` at level `lv` or lower? -/
def keepsRef (retains : String → Nat → Option Nat) (us : Array Use × Array (String × String))
    (r : String) (lv : Nat) : Bool :=
  (usesOf us r).any fun
    | .share _ _ l => l ≤ lv
    | .lend _ g k d => (retains g k).any (d + · ≤ lv)

mutual
/-- Does evaluating `e` move or `share()` variable `r`? -/
partial def movesE (env : Ty → Bool) (r : String) : Expr → Bool
  | .var t n .own => env t && n == r
  | .sliceOp _ _ op ps as _ =>
    (op == .bufShare && ps.any (heapRoot? env · == some r)) || ps.any (movesP env r) ||
      as.any (movesE env r)
  -- reading a field reads its receiver in place (a heap record is not moved by it)
  | .field _ a .. => movesRecv env r a
  | .unary _ _ a | .cast _ _ a | .arrayRepeat _ a _ => movesE env r a
  | .binary _ _ _ a b | .index _ _ a b _ => movesE env r a || movesE env r b
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as =>
    as.any (movesE env r)
  | .call _ _ _ args => args.any fun
    | .val e | .refTemp e => movesE env r e
    | .ref p | .refMut p => movesP env r p
  | .ite _ c a b => movesE env r c || movesE env r a || movesE env r b
  | .block _ ss res => ss.any (movesS env r) || movesE env r res
  | .ofPlace _ p => movesP env r p
  | .construct _ _ as => as.any (movesE env r)
  | .cases _ sc arms d => movesRecv env r sc || arms.any (movesE env r ·.body) || d.any (movesE env r)
  -- a heap payload taken out of a variable (`x!!`, `x ?: y`) moves the variable (`expr`)
  | .variantField ft e _ _ =>
    (env ft && match e with | .var _ n .own => n == r | _ => false) || movesRecv env r e
  | .lit .. | .boolLit .. | .unit _ | .var _ _ .ref | .var _ _ .refMut
  | .const .. | .unreachable _ | .unwrapFail .. => false

partial def movesP (env : Ty → Bool) (r : String) : Place → Bool
  | .var .. | .const .. => false
  | .index _ _ b i _ => movesP env r b || movesE env r i
  | .field _ b .. | .variantField _ b _ _ => movesP env r b
  | .sub _ _ b o n _ | .records _ _ b o n _ => movesP env r b || movesE env r o || movesE env r n

partial def movesS (env : Ty → Bool) (r : String) : Stmt → Bool
  | .let _ _ _ _ e | .letTuple _ _ e | .ret _ e | .expr _ e => movesE env r e
  | .assign _ p v => movesP env r p || movesE env r v
  | .forRange _ _ _ lo hi body => movesE env r lo || movesE env r hi || body.any (movesS env r)
  | .forChunks _ _ _ srcs body => srcs.any (fun s => movesP env r s.src) || body.any (movesS env r)
  | .while _ c m body => movesE env r c || m.any (movesE env r) || body.any (movesS env r)
  | .brk _ => false

/-- The receiver of a field read: a variable (or a field of one) is read in place. -/
partial def movesRecv (env : Ty → Bool) (r : String) : Expr → Bool
  | .var .. => false
  | .field _ a .. | .variantField _ a _ _ => movesRecv env r a
  | e => movesE env r e
end

mutual
/-- Does evaluating `e` move variable `r` by value (as `.var t r .own`, excluding `share()`
and excluding in-place scalar field or `when`-scrutinee reads)? Used to validate lambda and
`spawn` captures so a heap variable cannot be moved out of a `&mut` or `&` capture. -/
partial def movedByVal (env : Ty → Bool) (r : String) : Expr → Bool
  | .var t n .own => env t && n == r
  | .sliceOp _ _ _ ps as _ => ps.any (movedByValP env r) || as.any (movedByVal env r)
  | .field ft a .. | .variantField ft a .. =>
    if env ft then movedByVal env r a else movedByValRecv env r a
  | .unary _ _ a | .cast _ _ a | .arrayRepeat _ a _ => movedByVal env r a
  | .binary _ _ _ a b | .index _ _ a b _ => movedByVal env r a || movedByVal env r b
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as =>
    as.any (movedByVal env r)
  | .call _ _ _ args => args.any fun
    | .val e | .refTemp e => movedByVal env r e
    | .ref p | .refMut p => movedByValP env r p
  | .ite _ c a b => movedByVal env r c || movedByVal env r a || movedByVal env r b
  | .block _ ss res => ss.any (movedByValS env r) || movedByVal env r res
  | .ofPlace _ p => movedByValP env r p
  | .construct _ _ as => as.any (movedByVal env r)
  | .cases _ sc arms d =>
    movedByValRecv env r sc || arms.any (movedByVal env r ·.body) || d.any (movedByVal env r)
  | .lit .. | .boolLit .. | .unit _ | .var _ _ .ref | .var _ _ .refMut
  | .const .. | .unreachable _ | .unwrapFail .. => false

partial def movedByValP (env : Ty → Bool) (r : String) : Place → Bool
  | .var .. | .const .. => false
  | .index _ _ b i _ => movedByValP env r b || movedByVal env r i
  | .field _ b .. | .variantField _ b _ _ => movedByValP env r b
  | .sub _ _ b o n _ | .records _ _ b o n _ =>
    movedByValP env r b || movedByVal env r o || movedByVal env r n

partial def movedByValS (env : Ty → Bool) (r : String) : Stmt → Bool
  | .let _ _ _ _ e | .letTuple _ _ e | .ret _ e | .expr _ e => movedByVal env r e
  | .assign _ p v => movedByValP env r p || movedByVal env r v
  | .forRange _ _ _ lo hi body =>
    movedByVal env r lo || movedByVal env r hi || body.any (movedByValS env r)
  | .forChunks _ _ _ srcs body =>
    srcs.any (fun s => movedByValP env r s.src) || body.any (movedByValS env r)
  | .while _ c m body =>
    movedByVal env r c || m.any (movedByVal env r) || body.any (movedByValS env r)
  | .brk _ => false

partial def movedByValRecv (env : Ty → Bool) (r : String) : Expr → Bool
  | .var .. => false
  | .field _ a .. | .variantField _ a _ _ => movedByValRecv env r a
  | e => movedByVal env r e
end

/-- The field of the root variable a place goes through first (`fs` in `io.fs`); `none`: the
place is the variable itself, or an element or a view of it. -/
partial def rootField? : Place → Option String
  | .field _ (.var ..) _ f _ => some f
  | .var .. | .const .. => none
  | .index _ _ b _ _ | .field _ b _ _ _ | .sub _ _ b _ _ _ | .records _ _ b _ _ _
  | .variantField _ b _ _ => rootField? b

/-- Capabilities only: does evaluating `e` move a field of variable `r` that the borrowed place
`pl`, rooted at `r`, overlaps? Reading a capability field of a variable moves that field alone
(`expr`), so `f(io.out, io.fs)` lends one and moves another. -/
def movesFieldOf (env : Ty → Bool) (r : String) (pl : Place) (e : Expr) : Bool :=
  Core.foldExpr (fun b x => b || match x with
    | .field ft (.var _ n .own) _ f _ =>
      env ft && n == r && (match rootField? pl with | some g => g == f | none => true)
    | _ => false) false e

/-- Writes, moves or shares `r` (anything that may change or free its block). -/
def touchesE (env : Ty → Bool) (r : String) (e : Expr) : Bool :=
  Ownership.writesE r e || movesE env r e

/-- Does a place's own evaluation (index expressions, offsets) touch `r`? -/
def touchesP (env : Ty → Bool) (r : String) (p : Place) : Bool :=
  Ownership.writesP r p || movesP env r p

/-- May evaluating `e` leave a second reference to a block of `r` at level `lv` or lower that
`movesE` does not see: one taken by a callee, or by copying elements? The address of a place
that goes through `lv` blocks of `r`, taken before, would then point into a block that is no
longer unique. -/
def keepsE (c : Ctx) (r : String) (lv : Nat) (e : Expr) : Bool :=
  !c.caps && keepsRef c.retains (Core.foldExpr (useV c.datas fun _ => none) (#[], #[]) e) r lv

/-- `keepsE` of the index expressions of a place. -/
def keepsP (c : Ctx) (r : String) (lv : Nat) (p : Place) : Bool :=
  !c.caps && keepsRef c.retains (Core.foldPlace (useV c.datas fun _ => none) (#[], #[]) p) r lv

/-- The blocks behind the address of the value at `p`, its own included (a `Buf` lent as
`&mut`, or written by a slice operation, is made unique itself). -/
def ownLevel (p : Place) : Nat := depthP true p + 1

/-- Operations that evaluate their arguments before they look at their place, so an argument
may take a second reference to it. -/
def argsFirst : SliceOp → Bool
  | .bufPush | .bufPushInt .. | .bufAppend | .bufResize | .bufResizeUninit | .bufTruncate
  | .bufSwap => true
  | _ => false

mutual
/-- Is any expression in here (or a binder) of a heap type? -/
partial def heapE (env : Ty → Bool) (e : Expr) : Bool :=
  Core.foldExpr (fun b x => b || env x.ty) false e

partial def heapS (env : Ty → Bool) (s : Stmt) : Bool :=
  match s with
  | .let _ _ t _ e => env t || heapE env e
  | s => Core.foldStmt (fun b x => b || env x.ty) false s
end

/-- A `Bytes` / `String` literal, or an array of them (what a use of such a constant is): an
immortal block of the data segment. Making a handle of it allocates nothing, and sharing or
dropping it writes nothing (SPEC-v3 §2.4). -/
partial def staticLit : Expr → Bool
  | .sliceOp _ _ (.bufLit _) [] [] _ => true
  | .arrayLit _ es => !es.isEmpty && es.all staticLit
  | _ => false

mutual
/-- Does `e` do heap work: allocate, move, share or drop a heap value (or hold one in a
temporary)? Like `heapE`, except that a heap value *read in place* is not work: the
scrutinee of a `when` and the receiver of a field read, when it is a borrowed variable or a
field of one (Lower loads the tag and the fields through the pointer, and no count
changes; SPEC-v3 §2.3). A heap-typed temporary lent to a call is work (it is dropped after
the call), and so is a heap value passed, assigned, bound or returned; a literal lent to a
call or bound to an immutable `val` is not (`staticLit`). -/
partial def heapWorkE (env : Ty → Bool) (e : Expr) : Bool :=
  match e with
  | .cases t sc arms d =>
    env t || heapWorkRecv env sc || arms.any (fun a => match a with | .mk _ b => heapWorkE env b)
      || d.any (heapWorkE env)
  | .field t a .. | .variantField t a .. => env t || heapWorkRecv env a
  | _ => env e.ty || match e with
    | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. | .unreachable _ | .unwrapFail .. => false
    | .unary _ _ a | .cast _ _ a | .arrayRepeat _ a _ => heapWorkE env a
    | .binary _ _ _ l r | .index _ _ l r _ => heapWorkE env l || heapWorkE env r
    | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as
    | .construct _ _ as => as.any (heapWorkE env)
    | .call _ _ _ args => args.any fun
      | .refTemp a => !staticLit a && heapWorkE env a
      | .val a => heapWorkE env a
      | .ref p | .refMut p => heapWorkP env p
    | .ite _ c t f => heapWorkE env c || heapWorkE env t || heapWorkE env f
    | .block _ ss r => ss.any (heapWorkS env) || heapWorkE env r
    | .ofPlace _ p => heapWorkP env p
    | .sliceOp _ _ op ps as _ =>
      -- an arena opens a region of the heap (SPEC-v3 §2.6), whatever its body does
      op.isAtomic || op.isRaw || op == .bufResizeUninit || op == .arena || op == .bufAppend ||
        ps.any (heapWorkP env) || as.any (heapWorkE env)
    | _ => true

/-- A receiver read in place: a borrowed variable, or a field of one, is no work. -/
partial def heapWorkRecv (env : Ty → Bool) : Expr → Bool
  | .var t _ m => m == .own && env t
  | .field _ a .. | .variantField _ a .. => heapWorkRecv env a
  | e => heapWorkE env e

partial def heapWorkP (env : Ty → Bool) : Place → Bool
  | .var .. | .const .. => false
  | .index _ _ b i _ => heapWorkP env b || heapWorkE env i
  | .field _ b .. | .variantField _ b .. => heapWorkP env b
  | .sub _ _ b o n _ | .records _ _ b o n _ => heapWorkP env b || heapWorkE env o || heapWorkE env n

partial def heapWorkS (env : Ty → Bool) : Stmt → Bool
  | .let _ _ t isVar e => !(!isVar && staticLit e) && (env t || heapWorkE env e)
  | .letTuple _ _ e | .ret _ e | .expr _ e => heapWorkE env e
  | .assign _ p v => heapWorkP env p || heapWorkE env v
  | .forRange _ _ _ lo hi body => heapWorkE env lo || heapWorkE env hi || body.any (heapWorkS env)
  | .forChunks _ _ _ srcs body => srcs.any (fun s => heapWorkP env s.src) || body.any (heapWorkS env)
  | .while _ c m body => heapWorkE env c || m.any (heapWorkE env) || body.any (heapWorkS env)
  | .brk _ => false
end

/-- What heap work an expression does, for the message of a parallel body that does some:
the first `share()`, move or allocation found, else "a heap value". `none` when no
expression in it has a heap type. -/
def heapWhat (env : RecordEnv) (es : List Expr) : Option String :=
  if !es.any (heapWorkE (RecordEnv.isHeapTy env)) then none else
  let found := es.findSome? fun e => Core.foldExpr (fun acc x => acc.orElse fun _ =>
    match x with
    | .sliceOp _ _ .bufShare _ _ _ => some "a `share()`"
    | .sliceOp _ _ (.atomic _) _ _ _ => some "an `Atomic` operation"
    | .sliceOp _ _ op _ _ _ =>
      if op.isRaw || op == .bufResizeUninit then some "an unsafe operation"
      else if op.allocates || op == .bufNew then some "an allocation"
      else none
    | .var t n _ => if env.isHeapTy t then some s!"a move of `{displayName n}`" else none
    | _ => none) none e
  some (found.getD "a heap value")

def heapWhatE (env : RecordEnv) (e : Expr) : Option String := heapWhat env [e]

def heapWhatS (env : RecordEnv) (s : Stmt) : Option String :=
  if !heapWorkS (RecordEnv.isHeapTy env) s then none else
  (heapWhat env (Core.foldStmt (fun acc x => acc ++ [x]) [] s)).orElse fun _ => some "a heap value"

def use (p : Pos) (n : String) : MM Unit := do
  match (← get).cur with
  | none => pure ()
  | some ms =>
    -- `r.f` is a field moved out of `r` by destructuring (capabilities): `r` is gone too
    if let some (m, q) := ms.find? fun (m, _) => m == n || m.startsWith (n ++ ".") then
      if (← read).caps then
        let what := if m == n then "" else s!" (destructured)"
        err p s!"`{displayName n}` was moved at {q.line}:{q.col}{what}: a capability is affine, so it cannot be used after a move (SPEC-v3 §4.4)"
      err p s!"`{displayName n}` was moved at {q.line}:{q.col}; write `{displayName n}.share()` before the move to keep a second reference"

/-- Capabilities only: field `f` of the variable `n` is read or borrowed in place. It is there
unless `n` or this field was moved: destructuring moves the capability fields out one by one,
and the others stay (`val (fs, bytes) = f(fs0)` moves `fs` out, then shares `bytes`). -/
def useField (p : Pos) (n f : String) : MM Unit := do
  if let some ms := (← get).cur then
    if let some (_, q) := ms.find? fun (m, _) => m == n || m == n ++ "." ++ f then
      err p s!"`{displayName n}` was moved at {q.line}:{q.col}: a capability is affine, so it cannot be used after a move (SPEC-v3 §4.4)"

def move (p : Pos) (n : String) : MM Unit := do
  use p n
  modify fun s => { s with cur := s.cur.map fun ms => ms ++ [(n, p)] }

def reinit (n : String) : MM Unit :=
  modify fun s => { s with cur := s.cur.map (·.filter fun (m, _) => m != n && !m.startsWith (n ++ ".")) }

def pick (q p : Pos) : Pos := if q.isNone then p else q

/-- A place rooted at a heap variable whose evaluation must not change it. -/
def guardPlace (p : Pos) (pl : Place) : MM Unit := do
  let env := (← read).env
  if let some r := heapRoot? env pl then
    if touchesP env r pl || keepsP (← read) r (depthP true pl) pl then
      err p s!"an index of `{displayName r}` changes `{displayName r}` while its place is evaluated; compute the index first (`val i = ...`)"

/-- True iff `pl` reads an element of a `Buf` (or a field of a generic record element of a `Buf`,
such as `HashMap<K, V>`'s `this.ents[s].v`), without indexing through any fixed array or slice. -/
partial def genericBufReadOk (datas : RecordEnv) : Place → Bool
  | .index _ _ b _ _ => b.ty.isBuf && noArrOrSlice b
  | .field _ b rn _ _ =>
    ((datas.find? rn).any (·.instOf.isSome)) && genericBufReadOk datas b
  | _ => false
where
  noArrOrSlice : Place → Bool
    | .var .. | .const .. => true
    | .field _ b .. | .variantField _ b _ _ => noArrOrSlice b
    | .index _ _ b _ _ => b.ty.isBuf && noArrOrSlice b
    | .sub .. | .records .. => false

mutual
partial def expr (p : Pos) : Expr → MM Unit
  | .var t n m => do if (← read).env t && m == .own then move p n
  | .lit .. | .boolLit .. | .unit _ | .const .. => pure ()
  | .unreachable _ => modify fun s => { s with cur := none }
  | .field ft a _ f _ => do
    -- a field is read in place; a heap field is never moved out of its record (§2.3)
    if (← read).env ft then
      -- destructuring a record of capabilities (`val (out, err, ..) = io`) moves each field
      -- out of the variable that holds it (SPEC-v3 §4.4)
      if (← read).caps then
        match a with
        | .var _ n .own =>
          useField p n f
          modify fun s => { s with cur := s.cur.map fun ms => ms ++ [(n ++ "." ++ f, p)] }
          return
        | _ => err p s!"cannot move capability field `{f}` out of its record; borrow it (`&mut r.{f}`) or destructure the record (`val (..) = r`)"
      err p s!"cannot move field {f} out of its record; borrow it (`&r.{f}`) or share it (`r.{f}.share()`)"
    -- a plain field of a record whose capabilities were destructured is still there
    if (← read).caps then
      if let .var _ n _ := a then
        useField p n f
        return
    recv p a
  | .unary _ _ a | .cast _ _ a | .arrayRepeat _ a _ => expr p a
  | .binary _ q op a b => do
    expr (pick q p) a
    let decided := (← get).cur
    expr (pick q p) b
    -- `a && b`, `a || b`: when `a` decides, `b` does not run and control goes on from the
    -- state after `a` (also when `b` never comes back: `c || { return x }`)
    if op == .and || op == .or then
      modify fun s => { s with cur := join decided s.cur }
  | .index ft q a i _ => do
    let q := pick q p
    if (← read).env ft then
      if (← read).caps then
        err q s!"cannot move capability element of type {ft} out of an array (SPEC-v3 §4.4)"
      err q s!"cannot move an element of type {ft} out of an array; borrow it (`&a[i]`) or share it (`a[i].share()`)"
    expr q a
    expr q i
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as =>
    as.forM (expr p)
  | .call _ q _ args => call (pick q p) args
  | .ite _ c a b => do
    expr p c
    let s0 := (← get).cur
    expr p a
    let s1 := (← get).cur
    modify fun s => { s with cur := s0 }
    expr p b
    modify fun s => { s with cur := join s1 s.cur }
  | .block _ ss r => do ss.forM (stmt p); expr p r
  | .ofPlace ft pl => do
    -- a heap element of a `Buf`, slice or fixed array (or a concrete record field of one) is
    -- never moved out by a read (SPEC-v3 §2.13); only a `Buf<T>` element read (or generic
    -- entry field such as `this.ents[s].v`) inside a generic instance instantiated with a heap
    -- type is lowered as a `share` copy
    if (← read).env ft && !(← read).caps then
      let okGeneric := (← read).inst && genericBufReadOk (← read).datas pl
      unless okGeneric do
        -- an element of a fixed array of heap values (SPEC-v3 §2.3) cannot be taken out
        if let .index _ q b _ _ := pl then
          if b.ty matches .array .. then
            err (pick q p) s!"cannot move an element of type {ft} out of an array; borrow it (`&a[i]`) or share it (`a[i].share()`)"
        err p s!"cannot move an element of type {ft} out of `{displayName pl.root}`; share it (`{displayName pl.root}[i].share()`), borrow it (`&{displayName pl.root}[i]`), or take it out (`pop()`, `removeAt(i)`, `swapRemove(i)`)"
    place p pl
  | .construct _ _ as => as.forM (expr p)
  | .variantField ft e _ _ => do
    -- a variant field is read in place; a heap payload is moved out of an owned value only
    -- by the code Elab generates for `?:`, `!!`, `?` and `ok()` (the value is a temporary,
    -- or moved as a whole); users borrow or share it (SPEC-v3 §2.3)
    if (← read).env ft then
      match e with
      | .var _ n .own => move p n
      | _ => err p s!"cannot move a field of type {ft} out of its enum value; borrow it (`&x.f`) or share it (`x.f.share()`)"
    else recv p e
  | .unwrapFail .. => modify fun s => { s with cur := none }
  | .cases _ sc arms d => do
    -- the subject is matched in place (a variable is not moved by `when`)
    recv p sc
    let s0 := (← get).cur
    let mut acc : State := none
    for a in arms.map (·.body) ++ d.toList do
      modify fun s => { s with cur := s0 }
      expr p a
      acc := join acc (← get).cur
    modify fun s => { s with cur := acc }
  | .sliceOp _ q op ps as _ => do
    let q := pick q p
    let c ← read
    let env := c.env
    for pl in ps do
      if let some r := heapRoot? env pl then
        if as.any (touchesE env r) || ps.any (touchesP env r) ||
            (op.writes && !argsFirst op && as.any (keepsE c r (ownLevel pl))) ||
            ps.any (keepsP c r (ownLevel pl)) then
          err q s!"an argument changes `{displayName r}` while it is being accessed; compute it first (`val v = ...`)"
    if op.isBuf then
      as.forM (expr q)
      ps.forM (place q)
    else
      ps.forM (place q)
      as.forM (expr q)

/-- The receiver of a field read: a variable or a field of one is used in place, not moved. -/
partial def recv (p : Pos) : Expr → MM Unit
  | .var t n _ => do if (← read).env t then use p n
  | .field _ a _ f _ => do
    if (← read).caps then
      if let .var _ n _ := a then return ← useField p n f
    recv p a
  | .variantField _ a _ _ => recv p a
  | e => expr p e

partial def place (p : Pos) (pl : Place) : MM Unit := do
  guardPlace p pl
  match pl with
  | .var t n _ => if (← read).env t then use p n
  | .const .. => pure ()
  | .index _ q b i _ => do place (pick q p) b; expr (pick q p) i
  | .field _ b _ f _ => do
    if (← read).caps then
      if let .var _ n _ := b then return ← useField p n f
    place p b
  | .variantField _ b _ _ => place p b
  | .sub _ q b o n _ | .records _ q b o n _ => do place (pick q p) b; expr (pick q p) o; expr (pick q p) n

partial def call (p : Pos) (args : List CallArg) : MM Unit := do
  -- a variable borrowed by one argument is not moved or shared by another, nor is a
  -- capability field of it
  let indexed := (List.range args.length).zip args
  let env := (← read).env
  let caps := (← read).caps
  for (i, a) in indexed do
    let root? := match a with
      | .ref pl | .refMut pl => (heapRoot? env pl).map (·, pl)
      | _ => none
    if let some (r, pl) := root? then
      for (j, b) in indexed do
        if i != j then
          let bad := match b with
            | .val e | .refTemp e => movesE env r e || (caps && movesFieldOf env r pl e)
            | .ref q | .refMut q => movesP env r q || (caps && movesFieldOf env r pl (.ofPlace q.ty q))
          if caps && bad then
            let what := match rootField? pl with | some f => s!"{displayName r}.{f}" | none => displayName r
            err p s!"`{what}` is borrowed by this call and moved by another of its arguments: a capability is affine, so move it in a call of its own (SPEC-v3 §4.4)"
          -- a `&mut` argument is the address of a block made unique before the others run: no
          -- callee among them may take a second reference to it
          let c ← read
          let bad := bad || (a matches .refMut _) && match b with
            | .val e | .refTemp e => keepsE c r (ownLevel pl) e
            | .ref q | .refMut q => keepsP c r (ownLevel pl) q
          if bad then
            err p s!"`{displayName r}` is borrowed by this call and moved or shared by another of its arguments; move or share it before the call"
  for a in args do
    match a with
    | .val e | .refTemp e => expr p e
    | .ref pl | .refMut pl => place p pl

partial def loop (p : Pos) (body : MM Unit) : MM Unit := do
  -- to a fixed point: the body may run any number of times (zero included)
  let outer := (← get).brks
  let mut inS := (← get).cur
  let mut exits : State := none
  let mut converged := false
  for _ in [0:64] do
    modify fun s => { s with cur := inS, brks := none }
    withReader ({ · with inLoop := true }) body
    let st ← get
    exits := join exits st.brks
    let next := join inS st.cur
    if next == inS then
      converged := true
      break
    inS := next
  unless converged do
    err p "move analysis did not converge on loop (too many chained moves across iterations)"
  modify fun s => { s with cur := join inS exits, brks := outer }

/-- A `while (cond) { body }` loop always evaluates `cond` at least once; when `cond` is false
control exits with the post-condition state (including any moves performed by `cond`), without
running `body` (issue #75). `cond` (with the measure) belongs to the enclosing loop, as in
Elab: a `break` in it leaves that loop, so its state goes to the enclosing loop's exits. -/
partial def whileLoop (p : Pos) (cond : MM Unit) (body : MM Unit) : MM Unit := do
  let mut outer := (← get).brks
  let mut inS := (← get).cur
  let mut exits : State := none
  let mut converged := false
  for _ in [0:64] do
    modify fun s => { s with cur := inS, brks := outer }
    cond
    let afterC := (← get).cur
    outer := (← get).brks
    modify fun s => { s with brks := none }
    withReader ({ · with inLoop := true }) body
    let st ← get
    exits := join exits (join afterC st.brks)
    let next := join inS st.cur
    if next == inS then
      converged := true
      break
    inS := next
  unless converged do
    err p "move analysis did not converge on loop (too many chained moves across iterations)"
  modify fun s => { s with cur := exits, brks := outer }

partial def stmt (p : Pos) (s : Stmt) : MM Unit := do
  let q := pick s.pos p
  match s with
  | .let _ n _ _ init => do expr q init; reinit n
  | .letTuple _ names init => do
    expr q init
    for (n?, _) in names do
      if let some n := n? then reinit n
  | .assign _ pl v => do
    match pl with
    | .var t n _ =>
      expr q v
      if (← read).env t then reinit n
    | _ =>
      if let some r := heapRoot? (← read).env pl then
        if touchesE (← read).env r v || keepsE (← read) r (depthP true pl) v then
          err q s!"the value assigned to an element of `{displayName r}` changes `{displayName r}`; compute it first (`val v = ...`)"
      place q pl
      expr q v
  | .ret _ v => do expr q v; modify fun st => { st with cur := none }
  | .expr _ e => expr q e
  | .brk _ => modify fun st => { st with brks := join st.brks st.cur, cur := none }
  | .forRange _ _ _ lo hi body => do
    expr q lo
    expr q hi
    loop q (body.forM (stmt q))
  | .while _ c m body => do
    whileLoop q (expr q c) do
      if let some m := m then expr q m
      body.forM (stmt q)
  | .forChunks _ _ _ srcs body => do
    for s in srcs do place q s.src
    loop q (body.forM (stmt q))
end

/-- The functions that may allocate, move, share or drop a heap value, or perform shared-state
or unsafe operations, directly or through a call. -/
partial def heapFuncs (prog : Program) : List String := Id.run do
  let env : Ty → Bool := (RecordEnv.isHeapTy prog.datas)
  let direct := prog.funcs.filter fun f =>
    f.name.startsWith "clv$locked$" ||
    f.params.any (fun q => env q.ty && q.mode == .own) || env f.ret ||
      f.codeExprs.any (heapWorkE env)
  -- the same rounds, membership through a set and each function's callees computed once
  let mut out : Array String := (direct.map (·.name)).toArray
  let mut inOut : Std.HashSet String := out.foldl (·.insert ·) {}
  let calls := prog.funcs.map fun f => (f.name, f.codeExprs.map (·.callees))
  let mut changed := true
  while changed do
    changed := false
    for (n, cs) in calls do
      if !inOut.contains n && cs.any (·.any inOut.contains) then
        out := out.push n
        inOut := inOut.insert n
        changed := true
  out.toList

/-- Follow a captured borrow through the monomorphic call graph (`Shares.uses`). Visiting
each (function, parameter) once handles recursion and argument permutations.
A share of a local or of another parameter is unrelated to this capture. -/
private partial def checkSpawnShares (prog : Program) (sh : Shares) : Except String Unit := do
  unless prog.funcs.any (·.name.endsWith "$spawn") do return
  let mut seen : Std.HashSet (String × Nat) := {}
  for task in prog.funcs do
    unless task.isSuspend && sh.funcs.contains (task.name ++ "$spawn") do continue
    for (cap, i) in task.params.zipIdx do
      if cap.mode == .own || !countedTy prog.datas cap.ty then continue
      let mut work := [(task.name, i)]
      while let (name, idx) :: rest := work do
        work := rest
        -- (a parameter that is never shared needs no walk)
        if seen.contains (name, idx) || !sh.shared.contains (name, idx) then continue
        seen := seen.insert (name, idx)
        let bad (what : String) : Except String Unit :=
          throw (task.pos.errorAt s!"`{displayName cap.name}` is captured by this task; {what} through `{name}` would change its parent's reference count from another task (SPEC-v3 §10.2)")
        if (sh.funcs[name]?.bind (·.body)).isNone then bad "passing it on"
        for u in sh.uses.getD (name, idx) #[] do
          match u with
          | .share _ what _ => bad what
          | .lend _ g k _ =>
            if sh.funcs.contains g then work := (g, k) :: work else bad "passing it on"

/-- Check every function body (SPEC-v3 §2.3). -/
def checkProgram (prog : Program) : Except String Unit := do
  let sh := sharesOf prog
  let retains := sh.retains prog.datas
  checkSpawnShares prog sh
  -- no heap work in a parallel region (SPEC-v3 §2.3): the body of every `par for` is an
  -- outlined function `..$$par..` (`ParOutline`), or a `par` chunk loop
  let heap := heapFuncs prog
  let parBad (callees : List String) (direct : Option String) : Option String :=
    direct.orElse fun _ => (callees.find? heap.contains).map fun c => s!"a call of `{c}`"
  let parErr (p : Pos) (what : String) : Except String Unit :=
    throw (p.errorAt s!"par for bodies may not allocate (they read heap values through `&` but may not allocate, move, share or drop one: {what}; SPEC-v3 §2.3)")
  for f in prog.funcs do
    if ParOutline.isParName f.name then
      if let some b := f.body then
        if let some what := parBad b.callees (heapWhatE prog.datas b) then parErr f.pos what
    if let some b := f.body then
      let loops := Core.foldExpr (fun acc e => match e with
        | .block _ ss _ => acc ++ ss.filterMap fun
          | .forChunks q par _ _ body => if par.isPar then some (q, body) else none
          | _ => none
        | _ => acc) [] b
      for (q, body) in loops do
        let callees := body.flatMap fun s => Core.foldStmt (fun acc e => acc ++ e.callees) [] s
        let direct := if body.any (heapWorkS (RecordEnv.isHeapTy prog.datas)) then
          some ((body.findSome? (heapWhatS prog.datas)).getD "a heap value") else none
        if let some what := parBad callees direct then parErr q what
  let checkNonFunc (where_ : String) (pos : Pos) (e : Expr) : Except String Unit := do
    let ctx : Ctx := { where_, retains, env := (RecordEnv.isHeapTy prog.datas),
                       inst := false, datas := prog.datas }
    ((expr pos e).run ctx).run' {}
    Arenas.checkExpr prog.datas where_ pos e
  -- every function on its own, in parallel tasks (the first error in program order is the
  -- error, as one after the other)
  let checkFunc (f : Func) : Except String Unit := do
    if let some b := f.body then
      let hasHeapArg := match f.instOf with
        | some (_, args) => args.any (RecordEnv.isHeapTy prog.datas)
        | none => false
      let ctx : Ctx := { where_ := s!"function `{f.name}`", retains, env := (RecordEnv.isHeapTy prog.datas),
                         inst := hasHeapArg || f.genericBody, datas := prog.datas }
      ((expr f.pos b).run ctx).run' {}
    -- the static rules of `arena { }` (SPEC-v3 §2.6)
    Arenas.checkFunc prog.datas f
    for r in f.requires do
      checkNonFunc s!"`requires` of `{f.name}`" r.pos r.clause
    for e in f.ensures do
      checkNonFunc s!"`ensures` of `{f.name}`" e.pos e.claim
  discard <| Par.parMapE checkFunc prog.funcs.toArray
  -- a heap value cannot be moved by a contract clause (Elab rejects it; checked again here)
  for f in prog.funcs do
    for r in f.requires do
      if heapE (RecordEnv.isHeapTy prog.datas) r.clause && Core.foldExpr (fun b e => b || match e with
          | .var t _ .own => RecordEnv.isHeapTy prog.datas t
          | _ => false) false r.clause then
        throw (r.pos.errorAt s!"a `requires` clause of `{f.name}` moves a heap value")
  -- laws and constant initializers follow the same move and arena rules as functions
  for l in prog.laws do
    checkNonFunc s!"law `{l.name}`" l.pos l.claim
  for c in prog.consts do
    checkNonFunc s!"constant `{c.name}`" c.pos c.init

end Clever.Core.Moves
