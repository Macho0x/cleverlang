import Clever.Flow.Interp
import Clever.Backend.WasmSem

/-!
# Clever.Backend.WasmProofs.Src — Flow legalized for wasm, the direct emitter's source

A total big-step semantics of the Flow that `Clever/Backend/WasmDirect.lean` compiles (a
module legalized for `Target.wasm`), for the instruction-selection proof
(`Clever/Backend/WasmProofs/Isel.lean`). It is a reading of `Clever/Flow/IR.lean` and of
the interpreter, as `Clever/Flow/ValidateSem.lean` is:

* values are naturals; every operation is the interpreter's own (`Interp.binNat`,
  `Interp.notNat`, `Interp.sextNat`); truncation keeps the low bits;
* the memory is flat little-endian bytes, the same `Wasm.Mem` the Wasm semantics uses; an
  address is `base + index·scale + offset`, computed exactly (`Interp.evalAddr`);
* control is the structured control of `IR.lean`; fuel bounds loop iterations, as in
  `Clever/Flow/SchedSem.lean`.

A run is `err` ("not described") when it reads a local that was never written, violates an
`assume`, runs out of fuel, or meets an instruction outside the part of Flow described here
(calls, `alloca`, the bulk memory operations, primitives, vectors, the heap, `par`), and when
it breaks a **backend precondition** of `IR.lean`: a shift amount `≥ w`, a divisor 0, an
access outside the memory, an address of 2^32 or more (a wasm32 module has no such
address), a `bv 1` byte that is not 0 or 1. Lower emits a check before each of these, so a
run of a well-formed program never breaks one; the backends may assume it, and so does the
proof.
-/

namespace Clever.Backend.Wasm.Src

open Clever.Flow
open Clever.Backend.Wasm (Mem)

/-- The locals written so far, and the memory. -/
structure St where
  env : LocalId → Option Nat
  mem : Mem

def St.set (s : St) (d : LocalId) (v : Nat) : St :=
  { s with env := fun x => if x = d then some v else s.env x }

/-- How running instructions ends. -/
inductive Out where
  | next (s : St)
  | br (l : String) (s : St)
  | ret (vs : List Nat) (m : Mem)
  | trap
  | err

/-- The addresses of the data segments. -/
structure Ctx where
  datas : String → Option Nat

def opnd (s : St) : Operand → Option Nat
  | .imm _ n => some n
  | .local x => s.env x

/-- `base + index·scale + offset`, as `Interp.evalAddr` computes it. -/
def addrOf (s : St) (a : Addr) : Option Nat :=
  match opnd s a.base with
  | none => none
  | some b =>
    match a.index with
    | none => some (b + a.offset)
    | some i =>
      match opnd s i with
      | none => none
      | some v => some (b + v * a.scale + a.offset)

/-- The backend preconditions of a binary operation (`IR.lean`). -/
def precond (op : BinOp) (w : W) (y : Nat) : Prop :=
  match op with
  | .shl | .lshr | .ashr => y < w.bits
  | .udiv | .urem => y ≠ 0
  -- not described here (the emitter compiles them; the proof does not cover them yet)
  | .sdiv | .srem | .mulhiS => False
  | _ => True

instance (op : BinOp) (w : W) (y : Nat) : Decidable (precond op w y) := by
  unfold precond; split <;> infer_instance

/-- Run one instruction that is not structured control. -/
def step (Γ : Ctx) (i : Inst) (s : St) : Out :=
  match i with
  | .bin d op w a b =>
    match opnd s a, opnd s b with
    | some x, some y => if precond op w y then .next (s.set d (Interp.binNat op w x y)) else .err
    | _, _ => .err
  | .not d w a =>
    match opnd s a with
    | some x => .next (s.set d (Interp.notNat w x))
    | none => .err
  | .zext d _ _ a =>
    match opnd s a with
    | some x => .next (s.set d x)
    | none => .err
  | .trunc d _ t a =>
    match opnd s a with
    | some x => .next (s.set d (x % t.modulus))
    | none => .err
  | .sext d f t a =>
    match opnd s a with
    | some x => .next (s.set d (Interp.sextNat f t x))
    | none => .err
  | .select d _ c a b =>
    match opnd s c, opnd s a, opnd s b with
    | some vc, some va, some vb => .next (s.set d (if vc ≠ 0 then va else vb))
    | _, _, _ => .err
  | .mov d a =>
    match opnd s a with
    | some x => .next (s.set d x)
    | none => .err
  | .assume c _ =>
    match opnd s c with
    | some v => if v ≠ 0 then .next s else .err
    | none => .err
  | .addr d a =>
    match addrOf s a with
    | some x => if x < 2 ^ 32 then .next (s.set d x) else .err
    | none => .err
  | .load d w a =>
    match addrOf s a with
    | some x =>
      if x + w.bytes ≤ s.mem.size then
        let v := s.mem.read x w.bytes
        if w = .w1 ∧ v > 1 then .err else .next (s.set d v)
      else .err
    | none => .err
  | .store w a v =>
    match addrOf s a, opnd s v with
    | some x, some val =>
      if x + w.bytes ≤ s.mem.size then
        .next { s with mem := s.mem.write x w.bytes (if w = .w1 then val % 2 else val) }
      else .err
    | _, _ => .err
  | .dataAddr d g =>
    match Γ.datas g with
    | some x => .next (s.set d x)
    | none => .err
  | .trap _ _ => .trap
  | .br l => .br l s
  | .brIf c l =>
    match opnd s c with
    | some v => if v ≠ 0 then .br l s else .next s
    | none => .err
  | .ret vs =>
    match vs.mapM (opnd s) with
    | some xs => .ret xs s.mem
    | none => .err
  | _ => .err

/-- A loop: a branch to its own label starts the next iteration, for one unit of fuel. -/
def loopIter (l : String) (body : St → Out) : Nat → St → Out
  | 0, _ => .err
  | n + 1, s =>
    match body s with
    | .br l' s' => if l' = l then loopIter l body n s' else .br l' s'
    | o => o

/-- Leaving `block l`: a branch to `l` continues after it. -/
def Out.exitBlock (l : String) : Out → Out
  | .br l' s' => if l' = l then .next s' else .br l' s'
  | o => o

mutual
def exec (Γ : Ctx) (fuel : Nat) : Inst → St → Out
  | .block l b, s => (execL Γ fuel b s).exitBlock l
  | .loop l b, s => loopIter l (fun s => execL Γ fuel b s) fuel s
  | .ite c t e, s =>
    match opnd s c with
    | some v => if v ≠ 0 then execL Γ fuel t s else execL Γ fuel e s
    | none => .err
  -- outside the proved fragment: `emitRaw` unswitches first
  | .switch .., _ => .err
  | .bin d op w a b, s => step Γ (.bin d op w a b) s
  | .not d w a, s => step Γ (.not d w a) s
  | .zext d f t a, s => step Γ (.zext d f t a) s
  | .trunc d f t a, s => step Γ (.trunc d f t a) s
  | .sext d f t a, s => step Γ (.sext d f t a) s
  | .select d ty c a b, s => step Γ (.select d ty c a b) s
  | .mov d a, s => step Γ (.mov d a) s
  | .alloca d n al, s => step Γ (.alloca d n al) s
  | .dataAddr d g, s => step Γ (.dataAddr d g) s
  | .addr d a, s => step Γ (.addr d a) s
  | .load d w a, s => step Γ (.load d w a) s
  | .store w a v, s => step Γ (.store w a v) s
  | .memcpy d src n, s => step Γ (.memcpy d src n) s
  | .memset d b n, s => step Γ (.memset d b n) s
  | .prim ds p as, s => step Γ (.prim ds p as) s
  | .vload d l n a, s => step Γ (.vload d l n a) s
  | .vstore l n a v, s => step Γ (.vstore l n a v) s
  | .assume c o, s => step Γ (.assume c o) s
  | .par f c n, s => step Γ (.par f c n) s
  | .copyBytes d src n, s => step Γ (.copyBytes d src n) s
  | .fillBytes d b n, s => step Γ (.fillBytes d b n) s
  | .call k ds f as, s => step Γ (.call k ds f as) s
  | .trap r n, s => step Γ (.trap r n) s
  | .br l, s => step Γ (.br l) s
  | .brIf c l, s => step Γ (.brIf c l) s
  | .ret vs, s => step Γ (.ret vs) s
  | .halloc d n a, s => step Γ (.halloc d n a) s
  | .hfree p, s => step Γ (.hfree p) s
  | .hrealloc d p n, s => step Γ (.hrealloc d p n) s
  | .arenaEnter d, s => step Γ (.arenaEnter d) s
  | .arenaExit a, s => step Γ (.arenaExit a) s

def execL (Γ : Ctx) (fuel : Nat) : List Inst → St → Out
  | [], s => .next s
  | i :: is, s =>
    match exec Γ fuel i s with
    | .next s' => execL Γ fuel is s'
    | o => o
end

/-- What a call of a function does. -/
inductive Res where
  | ret (vs : List Nat) (m : Mem)
  | trap

/-- The locals at entry: parameter `k` holds argument `k`. -/
def initEnv (params : List LocalId) (args : List Nat) : LocalId → Option Nat :=
  fun x => match params.idxOf? x with
    | some k => args[k]?
    | none => none

/-- Call `f` with `args`: `none` for `err` (and for falling off the end of a function with
results). -/
def run (Γ : Ctx) (fuel : Nat) (f : Func) (args : List Nat) (m : Mem) : Option Res :=
  match execL Γ fuel f.body { env := initEnv f.params args, mem := m } with
  | .ret vs m' => some (.ret vs m')
  | .trap => some .trap
  | .next s => if f.results.isEmpty then some (.ret [] s.mem) else none
  | _ => none

end Clever.Backend.Wasm.Src
