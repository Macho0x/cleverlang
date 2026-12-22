import Clever.Core.ParOutline
import Clever.Core.Moves

/-!
# Clever.Core.Tasks — captures and lending of `spawn { }` (SPEC-v3 §10.2)

Owner: `concurrency`. `Elab` elaborates the body of `spawn { body }` in the enclosing
function, so its variables resolve as usual, and then moves it into a function of its own,
`f$taskK(captures..)`, a `suspend` function. This file says what the body captures and how,
and checks the structured-concurrency rules of §10.2 on a whole function body:

* **Captures.** A variable the body reads or writes that it does not bind is a capture:
  written (assigned, written through, lent `&mut`) → a `&mut` capture; else a scalar of the
  enclosing function's own (`val`, `var`, by-value parameter) → copied at the spawn; else
  (memory: arrays, records, slices, heap values, borrowed parameters) → a `&` capture,
  except that a flat heap value of the enclosing function's own (`Bytes`, `String`, `Buf<T>`
  of a scalar) that the body moves is moved in (§10.11: made unique at the spawn). A
  capability (§4.4) is used by at most one task, even when it is only read (an oracle read
  consumes an answer), so every capture of one is *exclusive*, like `&mut`.
* **Lending.** A task lends its `&`/`&mut` captures from its spawn to the end of the
  innermost enclosing `scope { }`. While lent: an exclusive capture may not be captured by
  another task, read or written by the parent, or declared again (a loop's next iteration);
  a shared (`&`) capture may be captured `&` by other tasks and read by the parent, but not
  written, captured exclusively, or declared again. So tasks of one scope never share
  mutable state and a scope's result does not depend on the schedule.
* **Lifetimes.** A lent variable outlives the task: a local of a block inside the scope, or a
  heap value of the scope's own block, is not lent unless the task is awaited before the block
  ends (`lifeE`).

The check walks the function's statements in order, with every loop body taken **twice**:
the second copy stands for the next iteration, so a task spawned in a loop that captures
`&mut` (two tasks would share it), or a loop that writes what an earlier iteration's task
borrows, is caught by the same in-order rule. Scopes nest: `clv$scopeBegin` /
`clv$scopeEnd` calls (what Elab emits for `scope { }`) open and close a set of loans.
-/

namespace Clever.Core.Tasks

open Clever (Pos)
open ParOutline (Ev evE evP)

/-- How a task gets a capture. -/
structure Capture where
  name  : String
  ty    : Ty
  /-- The mode of the task function's parameter (and of the spawn's argument). -/
  mode  : BorrowMode
  /-- The binder's own mode in the enclosing function (`own` for a local). -/
  binder : BorrowMode
  /-- `&mut`, or a capability: one task only (§10.2). -/
  excl  : Bool
  deriving Repr, Inhabited

/-- The captures of a task body, in order of first use. `isCap ty` says whether a type is
a capability class. Fails with a message (without position) on `return`. -/
def captures (isCap : Ty → Bool) (body : Expr) : Except String (List Capture) := do
  let evs := evE body
  if evs.any (· matches .ret) then
    throw "`return` inside a `spawn { }` body: a task ends at the end of its body"
  let bound := evs.filterMap fun | .bind n => some n | _ => none
  let writes := evs.filterMap fun | .write r => some r | _ => none
  let mut out : List Capture := []
  for e in evs do
    if let .use n t m := e then
      if bound.contains n || out.any (·.name == n) then continue
      let flatHeap := match t with
        | .str => true
        | .buf e => e.isScalar
        | _ => false
      let mode : BorrowMode :=
        if m == .own && isCap t && Moves.movesE isCap n body then .own
        else if writes.contains n then .refMut
        else if m == .own && !t.isAggregate && !t.isSlice && !t.isHeap && !isCap t then .own
        else if m == .own && flatHeap && Moves.movesE Ty.isHeap n body then .own
        else .ref
      out := out ++ [{ name := n, ty := t, mode, binder := m, excl := mode == .refMut || isCap t }]
  pure out

/-- What the lending check sees: an event of `ParOutline`, a heap move, or a spawn. -/
inductive Act where
  | ev (e : Ev)
  | move (name : String)
  | spawn (pos : Pos) (f : String)

/-- Spawn sites by the name of their spawn function, with their borrowed captures
(`(name, exclusive)`); by-value captures lend nothing. -/
abbrev SpawnTable := List (String × List (String × Bool))

mutual
partial def actE (tbl : SpawnTable) (isHeap : Ty → Bool) (e : Expr) : List Act :=
  match e with
  | .lit .. | .boolLit .. | .unit _ | .const .. | .unreachable _ | .unwrapFail .. => []
  | .var t n m =>
    if m == .own && isHeap t then [.ev (.use n t m), .move n] else [.ev (.use n t m)]
  | .unary _ _ a | .cast _ _ a | .arrayRepeat _ a _ => actE tbl isHeap a
  | .binary _ _ _ a b | .index _ _ a b _ => actE tbl isHeap a ++ actE tbl isHeap b
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as
  | .construct _ _ as => as.flatMap (actE tbl isHeap)
  | .call _ p f args =>
    if (tbl.lookup f).isSome then
      -- the spawn's own arguments are the loans themselves, not uses by the parent
      [.spawn p f]
    else .ev (.call f) :: args.flatMap (actA tbl isHeap)
  | .field _ a .. => actRecv tbl isHeap a
  | .ite _ c t e => actE tbl isHeap c ++ actE tbl isHeap t ++ actE tbl isHeap e
  | .block _ ss r => actS tbl isHeap ss ++ actE tbl isHeap r
  | .ofPlace _ p => actP tbl isHeap p
  | .sliceOp _ _ op ps as _ =>
    (op.written ps).map (fun p => Act.ev (.write p.root)) ++
      ps.flatMap (actP tbl isHeap) ++ as.flatMap (actE tbl isHeap)
  | .cases _ sc arms d =>
    actRecv tbl isHeap sc ++ arms.flatMap (actE tbl isHeap ·.body) ++
      ((d.map (actE tbl isHeap)).getD [])
  | .variantField ft a _ _ =>
    if isHeap ft then
      match a with
      | .var t n .own => [.ev (.use n t .own), .move n]
      | _ => actE tbl isHeap a
    else actRecv tbl isHeap a

/-- Receiver read in place (does not move a heap variable). -/
partial def actRecv (tbl : SpawnTable) (isHeap : Ty → Bool) : Expr → List Act
  | .var t n m => [.ev (.use n t m)]
  | .field _ a .. | .variantField _ a _ _ => actRecv tbl isHeap a
  | e => actE tbl isHeap e

partial def actP (tbl : SpawnTable) (isHeap : Ty → Bool) : Place → List Act
  | .var t n m => [.ev (.use n t m)]
  | .const .. => []
  | .index _ _ b i _ => actP tbl isHeap b ++ actE tbl isHeap i
  | .field _ b .. | .variantField _ b _ _ => actP tbl isHeap b
  | .sub _ _ b o n _ | .records _ _ b o n _ =>
    actP tbl isHeap b ++ actE tbl isHeap o ++ actE tbl isHeap n

partial def actA (tbl : SpawnTable) (isHeap : Ty → Bool) : CallArg → List Act
  | .val e | .refTemp e => actE tbl isHeap e
  | .ref p => actP tbl isHeap p
  | .refMut p => .ev (.write p.root) :: actP tbl isHeap p

partial def actS (tbl : SpawnTable) (isHeap : Ty → Bool) (ss : List Stmt) : List Act := ss.flatMap fun s =>
  match s with
  | .let _ n _ _ e => actE tbl isHeap e ++ [.ev (.bind n)]
  | .letTuple _ ns e => actE tbl isHeap e ++ ns.filterMap fun (n?, _) => n?.map fun n => Act.ev (.bind n)
  | .assign _ p v => .ev (.write p.root) :: actP tbl isHeap p ++ actE tbl isHeap v
  | .forRange _ v _ lo hi body =>
    let once := .ev (.bind v) :: actS tbl isHeap body
    actE tbl isHeap lo ++ actE tbl isHeap hi ++ once ++ once
  | .ret _ v => .ev .ret :: actE tbl isHeap v
  | .expr _ e => actE tbl isHeap e
  | .forChunks _ par idx srcs body =>
    let once := (if par.isPar then [Act.ev .par] else []) ++ .ev (.bind idx) ::
      srcs.map (fun c => Act.ev (.bind c.name)) ++ actS tbl isHeap body
    (srcs.flatMap fun c => actP tbl isHeap c.src) ++ once ++ once
  | .while _ c m body =>
    let once := actE tbl isHeap c ++ ((m.map (actE tbl isHeap)).getD []) ++ actS tbl isHeap body
    once ++ once
  | .brk _ => []
end

/-! ### Lifetimes of lent variables

A local is dropped at the end of its block, but a task borrows its `&` / `&mut` captures until
it ends: at the latest when its `scope { }` ends, or sooner when the scope awaits it. The walk
below follows every block and reports a local that ends while an unfinished task still holds
it. The scope's own block ends just before the scope waits for its tasks, so a heap value of
that block is freed too early as well; its other locals (arrays, records, scalars) stay in the
function's frame until the scope has ended. (`return` cannot leave a scope, and what a `break`
leaves is the body of a loop, whose locals no task may borrow: the next iteration declares
them again, an error of `checkLending`.) -/

/-- A variable a task has borrowed, and may still be reading. -/
structure Held where
  name  : String
  pos   : Pos
  /-- The `val` that names the task, when awaiting it ends the loan. -/
  task  : Option String := none

/-- What running a piece of code does to the loans of the innermost open scope. -/
structure Life where
  held    : List Held := []
  /-- The tasks awaited on every path. -/
  awaited : List String := []

/-- `a`, then `b`. -/
def Life.then (a b : Life) : Life :=
  { held    := (a.held.filter fun h => !h.task.any b.awaited.contains) ++ b.held
    awaited := a.awaited ++ b.awaited }

/-- One of `xs`. -/
def Life.oneOf : List Life → Life
  | [] => {}
  | x :: xs => xs.foldl (fun a b =>
    { held := a.held ++ b.held, awaited := a.awaited.filter b.awaited.contains }) x

/-- `x`, any number of times (zero included). -/
def Life.loop (x : Life) : Life := { x with awaited := [] }

/-- The spawn a `val t = spawn { .. }` binds, if `e` is one: `Task$T(f$taskK$spawn(..))`. -/
def isSpawn (tbl : SpawnTable) : Expr → Bool
  | .record _ _ [.call _ _ f _] => (tbl.lookup f).isSome
  | _ => false

mutual
partial def lifeE (tbl : SpawnTable) (isHeap : Ty → Bool) (e : Expr) : Except String Life :=
  let all := lifeAll tbl isHeap
  match e with
  | .lit .. | .boolLit .. | .unit _ | .const .. | .unreachable _ | .unwrapFail .. | .var .. => pure {}
  | .unary _ _ a | .cast _ _ a | .arrayRepeat _ a _ | .field _ a .. | .variantField _ a .. =>
    lifeE tbl isHeap a
  | .binary _ _ op a b => do
    let l ← lifeE tbl isHeap a
    let r ← lifeE tbl isHeap b
    -- the right operand of `&&` / `||` may not run
    pure (l.then (if op == .and || op == .or then .oneOf [{}, r] else r))
  | .index _ _ a b _ => all [a, b]
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as
  | .construct _ _ as => all as
  | .call _ p f args =>
    match tbl.lookup f with
    | some caps => pure { held := caps.map fun (n, _) => { name := n, pos := p } }
    | none => do
      let l ← args.foldlM (fun (l : Life) a => return l.then (← lifeA tbl isHeap a)) {}
      match args with
      | [.val (.field _ (.var _ t _) ..)] =>
        pure (if f.startsWith "clv$await$" then l.then { awaited := [t] } else l)
      | _ => pure l
  | .ite _ c a b => do
    pure ((← lifeE tbl isHeap c).then (.oneOf [← lifeE tbl isHeap a, ← lifeE tbl isHeap b]))
  | .cases _ sc arms d => do
    let bodies ← (arms.map (·.body) ++ d.toList).mapM (lifeE tbl isHeap)
    pure ((← lifeE tbl isHeap sc).then (.oneOf bodies))
  | .block _ ss r =>
    match ss with
    -- `scope { body }` as Elab writes it: nothing is lent after it
    | .let _ _ _ _ (.call _ _ "clv$scopeBegin" _) :: s :: _ => do
      let l ← match s with
        | .let _ _ _ _ (.block _ ss r) | .expr _ (.block _ ss r) => lifeBlock tbl isHeap true ss (some r)
        | s => lifeS tbl isHeap s
      pure { l with held := [] }
    | _ => lifeBlock tbl isHeap false ss (some r)
  | .ofPlace _ p => lifeP tbl isHeap p
  | .sliceOp _ _ _ ps as _ => do
    let l ← ps.foldlM (fun (l : Life) p => return l.then (← lifeP tbl isHeap p)) {}
    pure (l.then (← all as))

partial def lifeAll (tbl : SpawnTable) (isHeap : Ty → Bool) (es : List Expr) : Except String Life :=
  es.foldlM (fun (l : Life) e => return l.then (← lifeE tbl isHeap e)) {}

partial def lifeA (tbl : SpawnTable) (isHeap : Ty → Bool) : CallArg → Except String Life
  | .val e | .refTemp e => lifeE tbl isHeap e
  | .ref p | .refMut p => lifeP tbl isHeap p

partial def lifeP (tbl : SpawnTable) (isHeap : Ty → Bool) : Place → Except String Life
  | .var .. | .const .. => pure {}
  | .index _ _ b i _ => return (← lifeP tbl isHeap b).then (← lifeE tbl isHeap i)
  | .field _ b .. | .variantField _ b _ _ => lifeP tbl isHeap b
  | .sub _ _ b o n _ | .records _ _ b o n _ =>
    return (← lifeP tbl isHeap b).then (← lifeAll tbl isHeap [o, n])

/-- A block: its statements, its value, and the end of the locals it declares. `ofScope`: the
block of a `scope { }` itself. -/
partial def lifeBlock (tbl : SpawnTable) (isHeap : Ty → Bool) (ofScope : Bool) (ss : List Stmt)
    (r : Option Expr) : Except String Life := do
  let mut l : Life := {}
  for s in ss do l := l.then (← lifeS tbl isHeap s)
  if let some r := r then l := l.then (← lifeE tbl isHeap r)
  let mine : List (String × Ty) := ss.flatMap fun
    | .let _ n t _ _ => [(n, t)]
    | .letTuple _ ns _ => ns.filterMap fun (n?, t) => n?.map (·, t)
    | _ => []
  for h in l.held do
    if let some t := mine.lookup h.name then
      if !ofScope || isHeap t then
        throw (h.pos.errorAt s!"`{ParOutline.displayName h.name}` is lent to a task until the end of its scope, but it is dropped at the end of its block, while the task may still use it; declare it before the `scope`, or name the task and `await()` it in this block (SPEC-v3 §10.2)")
  pure { l with held := l.held.filter fun h => (mine.lookup h.name).isNone }

partial def lifeS (tbl : SpawnTable) (isHeap : Ty → Bool) : Stmt → Except String Life
  | .let _ n _ mut_ e => do
    let l ← lifeE tbl isHeap e
    -- a `var` may name another task by the time it is awaited
    pure (if !mut_ && isSpawn tbl e then { l with held := l.held.map ({ · with task := some n }) } else l)
  | .letTuple _ _ e | .ret _ e | .expr _ e => lifeE tbl isHeap e
  | .assign _ p v => return (← lifeP tbl isHeap p).then (← lifeE tbl isHeap v)
  | .forRange _ _ _ lo hi body => do
    let b ← lifeBlock tbl isHeap false body none
    pure ((← lifeAll tbl isHeap [lo, hi]).then b.loop)
  | .forChunks _ _ _ srcs body => do
    let l ← srcs.foldlM (fun (l : Life) c => return l.then (← lifeP tbl isHeap c.src)) {}
    let b ← lifeBlock tbl isHeap false body none
    pure (l.then b.loop)
  | .while _ c m body => do
    -- the condition runs at least once
    let b ← lifeBlock tbl isHeap false body none
    let m ← lifeAll tbl isHeap m.toList
    pure ((← lifeE tbl isHeap c).then (m.then b).loop)
  | .brk _ => pure {}
end

/-- The display form of a unique binder name (`x'2` is `x`). -/
def display (n : String) : String := ParOutline.displayName n

/-- Check the lending rules of §10.2 over a function body. -/
def checkLending (tbl : SpawnTable) (body : Expr) (isHeap : Ty → Bool := Ty.isHeap) : Except String Unit := do
  -- loans of the open scopes, innermost first: (name, exclusive, where it was lent)
  let mut scopes : List (List (String × Bool × Pos)) := [[]]
  for a in actE tbl isHeap body do
    let lent := scopes.flatten
    match a with
    | .spawn p f =>
      for (n, excl) in (tbl.lookup f).getD [] do
        if let some (_, e0, _) := lent.find? (·.1 == n) then
          if excl || e0 then
            throw (p.errorAt s!"`{display n}` is captured by two tasks while one may change it: a `&mut` capture, or a capability, belongs to one task of a scope (SPEC-v3 §10.2); a task spawned in a loop counts once per iteration")
        scopes := match scopes with
          | top :: rest => ((n, excl, p) :: top) :: rest
          | [] => [[(n, excl, p)]]
    | .ev (.call "clv$scopeBegin") => scopes := [] :: scopes
    | .ev (.call "clv$scopeEnd") => scopes := scopes.tail
    | .ev (.use n _ _) =>
      if let some (_, true, p) := lent.find? (·.1 == n) then
        throw (p.errorAt s!"`{display n}` is lent to a task (a `&mut` capture or a capability) until the end of its scope; it cannot be used here before the scope ends (SPEC-v3 §10.2)")
    | .move n =>
      if let some (_, _, p) := lent.find? (·.1 == n) then
        throw (p.errorAt s!"`{display n}` is lent to a task until the end of its scope; it cannot be moved before the scope ends (SPEC-v3 §10.2)")
    | .ev (.write n) =>
      if let some (_, _, p) := lent.find? (·.1 == n) then
        throw (p.errorAt s!"`{display n}` is lent to a task until the end of its scope; it cannot be changed before the scope ends (SPEC-v3 §10.2)")
    | .ev (.bind n) =>
      if let some (_, _, p) := lent.find? (·.1 == n) then
        throw (p.errorAt s!"`{display n}` is lent to a task until the end of its scope, but the next iteration of a loop declares it again; declare it outside the loop (SPEC-v3 §10.2)")
    | _ => pure ()
  discard <| lifeE tbl isHeap body

end Clever.Core.Tasks
