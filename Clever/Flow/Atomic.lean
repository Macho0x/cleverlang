import Clever.Core.Core
import Clever.Flow.Heap

/-!
# Clever.Flow.Atomic — the operations of `Atomic<T>` (SPEC-v3 §10.12)

One Flow function per operation and width, `clv$atomic$<op>$<bits>(p, ..)` on the word at
`p`. Their Flow bodies are the plain operations: every Flow host (the interpreters, wasm, JS,
`-DCLEVER_SIM`) runs one thread, where a call is one step that nothing interleaves. The C
backend prints them as `__atomic_*` builtins, sequentially consistent (`Backend/C.lean`).
-/

namespace Clever.Flow.Atomic

open Clever.Flow
open Clever.Flow.Heap (BM mkFunc fresh emit bin)

def prefix_ : String := "clv$atomic$"

def opName : Core.AtomicOp → String
  | .load => "load" | .swap => "swap" | .add => "add" | .sub => "sub" | .and => "and"
  | .or => "or" | .cas => "cas"

def fnName (op : Core.AtomicOp) (w : W) : String := s!"{prefix_}{opName op}${w.bits}"

def allOps : List Core.AtomicOp := [.load, .swap, .add, .sub, .and, .or, .cas]

def func (op : Core.AtomicOp) (w : W) : Func :=
  let ld (p : Operand) : BM Operand := do
    let d ← fresh (.bv w) "old"
    emit (.load d w { base := p })
    pure (.local d)
  match op with
  | .load => mkFunc (fnName op w) [("p", .ptr)] [.bv w] fun ps => do
      emit (.ret [← ld ps[0]!])
  | .cas => mkFunc (fnName op w) [("p", .ptr), ("expected", .bv w), ("new", .bv w)] [.bv .w1] fun ps => do
      let old ← ld ps[0]!
      let hit ← bin .eq w old ps[1]!
      emit (.ite hit [.store w { base := ps[0]! } ps[2]!] [])
      emit (.ret [hit])
  | _ => mkFunc (fnName op w) [("p", .ptr), ("v", .bv w)] [.bv w] fun ps => do
      let old ← ld ps[0]!
      let new ← match op with
        | .add => bin .add w old ps[1]!
        | .sub => bin .sub w old ps[1]!
        | .and => bin .and w old ps[1]!
        | .or => bin .or w old ps[1]!
        | _ => pure ps[1]!
      emit (.store w { base := ps[0]! } new)
      emit (.ret [old])

/-- The names of the functions `xs` calls. -/
partial def calledNames : List Inst → List String
  | [] => []
  | i :: is =>
    (match i with
     | .call _ _ n _ => [n]
     | .block _ b | .loop _ b => calledNames b
     | .ite _ t e => calledNames t ++ calledNames e
     | .switch _ _ as d => calledNames (as.flatMap (·.2) ++ d)
     | _ => []) ++ calledNames is

/-- The helpers a module calls. -/
def funcsFor (called : List String) : List Func :=
  ([W.w32, W.w64].flatMap fun w => allOps.map fun op => (op, w)).filterMap fun (op, w) =>
    if called.contains (fnName op w) then some (func op w) else none

/-- The C body of helper `name` with parameter names `ps` (SPEC-v3 §10.12), or none. -/
def cBody? (name : String) (ps : List String) : Option String := do
  unless name.startsWith prefix_ do none
  let rest := String.ofList (name.toList.drop prefix_.length)
  let [op, bits] := rest.splitOn "$" | none
  let ct ← if bits == "32" then some "uint32_t" else if bits == "64" then some "uint64_t" else none
  let decl := s!"typedef {ct} __attribute__((__may_alias__)) clv_a; clv_a *p = (clv_a *)(void *){ps.getD 0 "0"};"
  let sc := "__ATOMIC_SEQ_CST"
  match op, ps with
  | "load", [_] => some s!"{decl} return __atomic_load_n(p, {sc});"
  | "swap", [_, v] => some s!"{decl} return __atomic_exchange_n(p, ({ct}){v}, {sc});"
  | "add", [_, v] => some s!"{decl} return __atomic_fetch_add(p, ({ct}){v}, {sc});"
  | "sub", [_, v] => some s!"{decl} return __atomic_fetch_sub(p, ({ct}){v}, {sc});"
  | "and", [_, v] => some s!"{decl} return __atomic_fetch_and(p, ({ct}){v}, {sc});"
  | "or", [_, v] => some s!"{decl} return __atomic_fetch_or(p, ({ct}){v}, {sc});"
  | "cas", [_, e, n] =>
    some s!"{decl} clv_a e = ({ct}){e}; return __atomic_compare_exchange_n(p, &e, ({ct}){n}, 0, {sc}, {sc});"
  | _, _ => none

end Clever.Flow.Atomic
