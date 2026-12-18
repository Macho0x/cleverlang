import Clever.Core.Core
import Clever.Flow.Heap

/-!
# Clever.Flow.Locked — locked classes (SPEC-v3 §10.12)

A `Locked<A>` is the record `Locked$A`: a lock word (0 free, 1 held) and then `A`'s state.
A member call `r.m(args)` is, after `Elab`, a call of the extern `clv$locked$A$m(&r, args)`;
this pass gives each such extern its Flow body and makes the calls direct:

    clv$locked$lock(lk)
    rs := A$m(&lk.f1, .., &lk.fn, args..)        -- on the caller's thread
    for every heap value h of the state: h := clv$buf$unique(h)
    clv$locked$unlock(lk)
    return rs

The state's heap values are made unique before the lock is released, so no block is shared
between the state and the caller (a result, an argument stored into the state, a share
written to an out-parameter, also through the functions the member calls): a block's count
is only touched by the thread that holds the lock or by the task that owns the block.

`clv$locked$lock` and `clv$locked$unlock` do nothing in Flow: every Flow host (the
interpreters, wasm, JS, `-DCLEVER_SIM`) runs one thread, and a call never yields, so a member
runs as one step. The C backend gives them a test-and-test-and-set lock with acquire and
release `__atomic` operations (`cBody?`).
-/

namespace Clever.Flow.Locked

open Clever.Flow
open Clever.Core (RecordEnv)

def prefix_ : String := "clv$locked$"
def lockFn : String := "clv$locked$lock"
def unlockFn : String := "clv$locked$unlock"

def lockFunc : Func := Heap.mkFunc lockFn [("lk", .ptr)] [] fun _ => Heap.emit (.ret [])
def unlockFunc : Func := Heap.mkFunc unlockFn [("lk", .ptr)] [] fun _ => Heap.emit (.ret [])

/-- The heap values (offset, element size) of a value of type `t`: `Buf` fields, in records
and arrays of them. -/
partial def heapLeaves (env : RecordEnv) (t : Core.Ty) : List (Nat × Nat) :=
  match t with
  | .buf e => [(0, max 1 (Core.Ty.sizeOf env e))]
  | .str => [(0, 1)]
  | .array e n =>
    let sz := Core.Ty.sizeOf env e
    (List.range n).flatMap fun k => (heapLeaves env e).map fun (o, z) => (k * sz + o, z)
  | .record r => match env.find? r with
    | some d =>
      if d.isEnum then [] else
      (d.fields.zip (Core.fieldOffsets env d)).flatMap fun (f, o) =>
        (heapLeaves env f.ty).map fun (o', z) => (o + o', z)
    | none => []
  | _ => []

/-- Is `n` the extern of a locked member call? -/
def isGlue (n : String) : Bool := n.startsWith prefix_ && n != lockFn && n != unlockFn

/-- The Flow body of `clv$locked$A$m` (its import `imp`), calling member function `A$m`. -/
def glue (env : RecordEnv) (m : Module) (imp : Import) : Except String Func := do
  let rest := String.ofList (imp.name.toList.drop prefix_.length)
  let [a, mn] := rest.splitOn "$" | throw s!"Locked: bad member extern {imp.name}"
  let member := a ++ "$" ++ mn
  let some mf := m.findFunc? member | throw s!"Locked: no member function {member}"
  let some d := env.find? ("Locked$" ++ a) | throw s!"Locked: no record Locked${a}"
  let offs := (Core.fieldOffsets env d).drop 1
  let leaves := heapLeaves env (.record ("Locked$" ++ a))
  let act : Heap.BM (List LocalId) := do
    let ps ← imp.params.mapM fun t => Heap.fresh t "a"
    let lk : Operand := .local (ps.headD 0)
    Heap.emit (.call .direct [] lockFn [lk])
    let mut cargs : List Operand := []
    for o in offs do
      let f ← Heap.fresh .ptr "field"
      Heap.emit (.addr f { base := lk, offset := o })
      cargs := cargs ++ [.local f]
    cargs := cargs ++ (ps.drop 1).map Operand.local
    let rs ← mf.results.mapM fun t => Heap.fresh t "r"
    Heap.emit (.call .direct rs member cargs)
    for (o, esz) in leaves do
      let h ← Heap.fresh .ptr "h"
      Heap.emit (.load h .w64 { base := lk, offset := o })
      let u ← Heap.fresh .ptr "u"
      Heap.emit (.call .direct [u] Heap.uniqueFn [.local h, .imm .w64 esz])
      Heap.emit (.store .w64 { base := lk, offset := o } (.local u))
    Heap.emit (.call .direct [] unlockFn [lk])
    Heap.emit (.ret (rs.map Operand.local))
    pure ps
  let (ps, s) := act.run {}
  pure { name := imp.name, params := ps, results := mf.results, locals := s.locals.toList,
         body := s.code.toList, aliased := ps.take 1 }

partial def direct (xs : List Inst) : List Inst := xs.map fun i => match i with
  | .call .extern ds n args => if isGlue n then .call .direct ds n args else i
  | .block l b => .block l (direct b)
  | .loop l b => .loop l (direct b)
  | .ite c t e => .ite c (direct t) (direct e)
  | .switch c w as d => .switch c w (as.map fun (ks, b) => (ks, direct b)) (direct d)
  | i => i

/-- Give every locked member extern its body (SPEC-v3 §10.12). -/
def run (env : RecordEnv) (m : Module) : Except String Module := do
  let imps := m.imports.filter (isGlue ·.name)
  if imps.isEmpty then return m
  let glues ← imps.mapM (glue env m)
  let have_ (n : String) : Bool := m.funcs.any (·.name == n)
  let extra := [lockFunc, unlockFunc].filter fun g => !have_ g.name
  pure { m with funcs := m.funcs.map (fun f => { f with body := direct f.body }) ++ glues ++ extra
                imports := m.imports.filter (!isGlue ·.name) }

/-- The C body of the lock helpers (SPEC-v3 §10.12), or none: a test-and-test-and-set lock,
acquire on taking it and release on leaving it, yielding the thread after a short spin. -/
def cBody? (name : String) (ps : List String) : Option String :=
  let decl := s!"typedef uint64_t __attribute__((__may_alias__)) clv_lk; clv_lk *w = (clv_lk *)(void *){ps.getD 0 "0"};"
  if name == lockFn then
    some s!"{decl}\n#if defined(__APPLE__) && defined(CLV_TASKS_RUNTIME)\nos_unfair_lock_lock((os_unfair_lock *)(void *)w);\n#else\nunsigned spins = 0; extern int sched_yield(void); \
for (;;) {"{"} if (!__atomic_exchange_n(w, 1, __ATOMIC_ACQUIRE)) return; \
while (__atomic_load_n(w, __ATOMIC_RELAXED)) {"{"} if (++spins > 256) {"{"} sched_yield(); spins = 0; {"}"} {"}"} {"}"}\n#endif"
  else if name == unlockFn then
    some s!"{decl}\n#if defined(__APPLE__) && defined(CLV_TASKS_RUNTIME)\nos_unfair_lock_unlock((os_unfair_lock *)(void *)w);\n#else\n__atomic_store_n(w, 0, __ATOMIC_RELEASE);\n#endif"
  else none

end Clever.Flow.Locked
