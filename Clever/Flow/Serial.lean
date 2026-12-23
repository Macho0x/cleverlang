import Clever.Flow.IR
import Std.Data.HashMap

/-!
# Clever.Flow.Serial — a compact binary encoding of Flow functions

Owner: `packages` (build system). The per-function Flow cache (`Clever/Flow/Cache.lean`)
stores optimized functions on disk and keys them by the encoding of their inputs. The
encoding is:

* every natural number unsigned LEB128, every string its UTF-8 length then bytes, every
  enumeration (`W`, `BinOp`, `TrapReason`, ...) the constructor's index, every `Inst` a tag
  byte followed by its fields in declaration order;
* a trap site (`Inst.trap _ k`) through a caller-supplied mapping (`site`), so a key can
  number the sites a function references locally (adding a function elsewhere renumbers the
  module's sites, but no function's own encoding changes);
* a primitive (`Inst.prim`) as its `repr` text. The decoder maps the text back through a table
  of the primitives the *current* module uses (`primTable`); a text not in the table makes
  the decoding fail, and a failed decoding is a cache miss, never a wrong function.

`decodeFunc ∘ encodeFunc` is checked (`BEq`) before an entry is written, so a field added to
`Func` or `Inst` without a change here makes entries unwritable, not wrong.
-/

namespace Clever.Flow.Serial

open Clever.Flow

/-! ## Encoding -/

partial def pushNat (b : ByteArray) (n : Nat) : ByteArray :=
  if n < 128 then b.push n.toUInt8
  else pushNat (b.push ((n % 128) + 128).toUInt8) (n / 128)

def pushStr (b : ByteArray) (s : String) : ByteArray :=
  let u := s.toUTF8
  (pushNat b u.size).append u

def pushBool (b : ByteArray) (x : Bool) : ByteArray := b.push (if x then 1 else 0)

def pushList {α} (b : ByteArray) (xs : List α) (f : ByteArray → α → ByteArray) : ByteArray :=
  xs.foldl f (pushNat b xs.length)

def pushOpt {α} (b : ByteArray) (x : Option α) (f : ByteArray → α → ByteArray) : ByteArray :=
  match x with
  | none => b.push 0
  | some v => f (b.push 1) v

def wIdx : W → Nat
  | .w1 => 0 | .w8 => 1 | .w16 => 2 | .w32 => 3 | .w64 => 4 | .w128 => 5

def wOf : Nat → Option W
  | 0 => some .w1 | 1 => some .w8 | 2 => some .w16 | 3 => some .w32 | 4 => some .w64
  | 5 => some .w128 | _ => none

def binOps : Array BinOp := #[.add, .sub, .mul, .mulhiU, .udiv, .urem, .and, .or, .xor,
  .shl, .lshr, .rotl, .rotr, .eq, .ne, .ult, .ule, .ugt, .uge, .sdiv, .srem, .ashr,
  .slt, .sle, .sgt, .sge, .mulhiS]

def trapReasons : Array TrapReason := #[.overflow, .divByZero, .outOfBounds, .badShift,
  .unreachable, .contract, .overlap, .measure, .recMeasure, .unwrap, .outOfMemory, .deadlock,
  .boundary, .stackOverflow]

def binIdx (o : BinOp) : Nat := (binOps.findIdx? (· == o)).getD 255
def trapIdx (r : TrapReason) : Nat := (trapReasons.findIdx? (· == r)).getD 255

def pushW (b : ByteArray) (w : W) : ByteArray := b.push (wIdx w).toUInt8

def pushTy (b : ByteArray) : VTy → ByteArray
  | .bv w => pushW (b.push 0) w
  | .ptr => b.push 1
  | .vec l n => pushNat (pushW (b.push 2) l) n

def pushOp (b : ByteArray) : Operand → ByteArray
  | .local id => pushNat (b.push 0) id
  | .imm w v => pushNat (pushW (b.push 1) w) v

def pushAddr (b : ByteArray) (a : Addr) : ByteArray :=
  let b := pushOp b a.base
  let b := pushOpt b a.index pushOp
  pushNat (pushNat b a.scale) a.offset

def pushIds (b : ByteArray) (xs : List LocalId) : ByteArray := pushList b xs pushNat
def pushOps (b : ByteArray) (xs : List Operand) : ByteArray := pushList b xs pushOp

/-- One instruction. `site` maps a trap's site index; `prim` prints a primitive. -/
partial def pushInst (site : Nat → Nat) (prim : Prim → String) (b : ByteArray) : Inst → ByteArray
  | .bin d o w x y => pushOp (pushOp (pushW ((pushNat (b.push 0) d).push (binIdx o).toUInt8) w) x) y
  | .not d w a => pushOp (pushW (pushNat (b.push 1) d) w) a
  | .zext d f t a => pushOp (pushW (pushW (pushNat (b.push 2) d) f) t) a
  | .trunc d f t a => pushOp (pushW (pushW (pushNat (b.push 3) d) f) t) a
  | .sext d f t a => pushOp (pushW (pushW (pushNat (b.push 4) d) f) t) a
  | .select d t c x y => pushOp (pushOp (pushOp (pushTy (pushNat (b.push 5) d) t) c) x) y
  | .mov d s => pushOp (pushNat (b.push 6) d) s
  | .alloca d s a => pushNat (pushNat (pushNat (b.push 7) d) s) a
  | .dataAddr d s => pushStr (pushNat (b.push 8) d) s
  | .addr d a => pushAddr (pushNat (b.push 9) d) a
  | .load d w a => pushAddr (pushW (pushNat (b.push 10) d) w) a
  | .store w a v => pushOp (pushAddr (pushW (b.push 11) w) a) v
  | .memcpy d s n => pushNat (pushAddr (pushAddr (b.push 12) d) s) n
  | .memset d x n => pushNat (pushNat (pushAddr (b.push 13) d) x) n
  | .prim ds p as_ => pushOps (pushStr (pushIds (b.push 14) ds) (prim p)) as_
  | .vload d l n a => pushAddr (pushNat (pushW (pushNat (b.push 15) d) l) n) a
  | .vstore l n a v => pushOp (pushAddr (pushNat (pushW (b.push 16) l) n) a) v
  | .assume c o => pushStr (pushOp (b.push 17) c) o
  | .par c x n => pushOp (pushOp (pushStr (b.push 18) c) x) n
  | .copyBytes d s n => pushOp (pushAddr (pushAddr (b.push 19) d) s) n
  | .fillBytes d x n => pushOp (pushOp (pushAddr (b.push 20) d) x) n
  | .call k ds c as_ =>
    pushOps (pushStr (pushIds (b.push (if k == .direct then 21 else 22)) ds) c) as_
  | .trap r k => pushNat ((b.push 23).push (trapIdx r).toUInt8) (site k)
  | .block l body => pushList (pushStr (b.push 24) l) body (pushInst site prim)
  | .loop l body => pushList (pushStr (b.push 25) l) body (pushInst site prim)
  | .ite c t e => pushList (pushList (pushOp (b.push 26) c) t (pushInst site prim)) e (pushInst site prim)
  | .br l => pushStr (b.push 27) l
  | .brIf c l => pushStr (pushOp (b.push 28) c) l
  | .ret vs => pushOps (b.push 29) vs
  | .halloc d s a => pushNat (pushOp (pushNat (b.push 30) d) s) a
  | .hfree p => pushOp (b.push 31) p
  | .hrealloc d p s => pushOp (pushOpt (pushNat (b.push 32) d) p pushOp) s
  | .arenaEnter d => pushNat (b.push 33) d
  | .arenaExit a => pushOp (b.push 34) a
  | .switch s w as d =>
    let b := pushW (pushOp (b.push 35) s) w
    let b := pushList b as fun b (ks, body) => pushList (pushList b ks pushNat) body (pushInst site prim)
    pushList b d (pushInst site prim)

def pushLocal (b : ByteArray) (l : Local) : ByteArray :=
  let b := pushStr (pushNat b l.id) l.name
  let b := pushBool (pushTy b l.ty) l.mutable
  pushOpt b l.hint pushBool

def encodeFuncInto (site : Nat → Nat) (prim : Prim → String) (b : ByteArray) (f : Func) : ByteArray :=
  let b := pushStr b f.name
  let b := pushIds b f.params
  let b := pushList b f.results pushTy
  let b := pushList b f.locals pushLocal
  let b := pushList b f.body (pushInst site prim)
  let b := pushOpt b f.export_ pushStr
  let b := pushBool b f.sret
  let b := pushOpt b f.hw pushStr
  let b := pushIds b f.readOnly
  let b := pushIds b f.aliased
  let b := pushList b f.extents fun b (id, len, stride) =>
    pushNat (pushOp (pushNat b id) len) stride
  let b := pushList b f.loadBounds fun b (id, hi) => pushNat (pushNat b id) hi
  let b := pushBool b f.inline_
  let b := pushBool b f.noinline
  let b := pushBool b f.cold
  let b := pushBool b f.alwaysInline
  let b := pushBool b f.musttail
  pushBool b f.preserveNone

def primText (p : Prim) : String := reprStr p

def encodeFunc (site : Nat → Nat) (f : Func) : ByteArray :=
  encodeFuncInto site primText .empty f

/-! ## Decoding -/

/-- The decoder's state: the position in the bytes. -/
abbrev D := EStateM String Nat

section
variable (bytes : ByteArray)

def byte : D UInt8 := do
  let p ← get
  if h : p < bytes.size then
    set (p + 1)
    return bytes[p]
  else throw "truncated"

partial def nat : D Nat := do
  let rec go (acc mul : Nat) : D Nat := do
    let c ← byte bytes
    let acc := acc + (c.toNat % 128) * mul
    if c < 128 then return acc else go acc (mul * 128)
  go 0 1

def str : D String := do
  let n ← nat bytes
  let p ← get
  if p + n > bytes.size then throw "truncated string"
  set (p + n)
  match String.fromUTF8? (bytes.extract p (p + n)) with
  | some s => return s
  | none => throw "bad utf-8"

def bool : D Bool := do return (← byte bytes) != 0

def list {α} (f : D α) : D (List α) := do
  let n ← nat bytes
  -- every element takes a byte or more, so a damaged count reserves no more than the input
  let mut acc : Array α := Array.mkEmpty (min n (bytes.size - (← get)))
  for _ in [0:n] do acc := acc.push (← f)
  return acc.toList

def opt {α} (f : D α) : D (Option α) := do
  match ← byte bytes with
  | 0 => return none
  | 1 => return some (← f)
  | _ => throw "bad option tag"

def w : D W := do
  match wOf (← byte bytes).toNat with
  | some x => return x
  | none => throw "bad width"

def ty : D VTy := do
  match ← byte bytes with
  | 0 => return .bv (← w bytes)
  | 1 => return .ptr
  | 2 => let l ← w bytes; return .vec l (← nat bytes)
  | _ => throw "bad type"

def op : D Operand := do
  match ← byte bytes with
  | 0 => return .local (← nat bytes)
  | 1 => let x ← w bytes; return .imm x (← nat bytes)
  | _ => throw "bad operand"

def addr : D Addr := do
  let base ← op bytes
  let index ← opt bytes (op bytes)
  let scale ← nat bytes
  let offset ← nat bytes
  return { base, index, scale, offset }

def ids : D (List LocalId) := list bytes (nat bytes)
def ops : D (List Operand) := list bytes (op bytes)

partial def inst (site : Nat → Option Nat) (prims : Std.HashMap String Prim) : D Inst := do
  let tag ← byte bytes
  match tag with
  | 0 =>
    let d ← nat bytes
    let o := binOps[(← byte bytes).toNat]?
    let some o := o | throw "bad binop"
    let x ← w bytes; let a ← op bytes; let c ← op bytes
    return .bin d o x a c
  | 1 => let d ← nat bytes; let x ← w bytes; return .not d x (← op bytes)
  | 2 => let d ← nat bytes; let f ← w bytes; let t ← w bytes; return .zext d f t (← op bytes)
  | 3 => let d ← nat bytes; let f ← w bytes; let t ← w bytes; return .trunc d f t (← op bytes)
  | 4 => let d ← nat bytes; let f ← w bytes; let t ← w bytes; return .sext d f t (← op bytes)
  | 5 =>
    let d ← nat bytes; let t ← ty bytes; let c ← op bytes; let a ← op bytes
    return .select d t c a (← op bytes)
  | 6 => let d ← nat bytes; return .mov d (← op bytes)
  | 7 => let d ← nat bytes; let s ← nat bytes; return .alloca d s (← nat bytes)
  | 8 => let d ← nat bytes; return .dataAddr d (← str bytes)
  | 9 => let d ← nat bytes; return .addr d (← addr bytes)
  | 10 => let d ← nat bytes; let x ← w bytes; return .load d x (← addr bytes)
  | 11 => let x ← w bytes; let a ← addr bytes; return .store x a (← op bytes)
  | 12 => let d ← addr bytes; let s ← addr bytes; return .memcpy d s (← nat bytes)
  | 13 => let d ← addr bytes; let x ← nat bytes; return .memset d x (← nat bytes)
  | 14 =>
    let ds ← ids bytes
    let t ← str bytes
    let some p := prims.get? t | throw s!"unknown primitive"
    return .prim ds p (← ops bytes)
  | 15 => let d ← nat bytes; let l ← w bytes; let n ← nat bytes; return .vload d l n (← addr bytes)
  | 16 => let l ← w bytes; let n ← nat bytes; let a ← addr bytes; return .vstore l n a (← op bytes)
  | 17 => let c ← op bytes; return .assume c (← str bytes)
  | 18 => let c ← str bytes; let x ← op bytes; return .par c x (← op bytes)
  | 19 => let d ← addr bytes; let s ← addr bytes; return .copyBytes d s (← op bytes)
  | 20 => let d ← addr bytes; let x ← op bytes; return .fillBytes d x (← op bytes)
  | 21 | 22 =>
    let ds ← ids bytes; let c ← str bytes
    return .call (if tag == 21 then .direct else .extern) ds c (← ops bytes)
  | 23 =>
    let some r := trapReasons[(← byte bytes).toNat]? | throw "bad trap reason"
    let k ← nat bytes
    let some k' := site k | throw "unmapped trap site"
    return .trap r k'
  | 24 => let l ← str bytes; return .block l (← list bytes (inst site prims))
  | 25 => let l ← str bytes; return .loop l (← list bytes (inst site prims))
  | 26 =>
    let c ← op bytes
    let t ← list bytes (inst site prims)
    return .ite c t (← list bytes (inst site prims))
  | 27 => return .br (← str bytes)
  | 28 => let c ← op bytes; return .brIf c (← str bytes)
  | 29 => return .ret (← ops bytes)
  | 30 => let d ← nat bytes; let s ← op bytes; return .halloc d s (← nat bytes)
  | 31 => return .hfree (← op bytes)
  | 32 => let d ← nat bytes; let p ← opt bytes (op bytes); return .hrealloc d p (← op bytes)
  | 33 => return .arenaEnter (← nat bytes)
  | 34 => return .arenaExit (← op bytes)
  | 35 =>
    let s ← op bytes; let x ← w bytes
    let as ← list bytes do
      let ks ← list bytes (nat bytes)
      return (ks, ← list bytes (inst site prims))
    return .switch s x as (← list bytes (inst site prims))
  | _ => throw "bad instruction tag"

def local_ : D Local := do
  let id ← nat bytes
  let name ← str bytes
  let ty ← ty bytes
  let mutable ← bool bytes
  let hint ← opt bytes (bool bytes)
  return { id, name, ty, mutable, hint }

def func (site : Nat → Option Nat) (prims : Std.HashMap String Prim) : D Func := do
  let name ← str bytes
  let params ← ids bytes
  let results ← list bytes (ty bytes)
  let locals ← list bytes (local_ bytes)
  let body ← list bytes (inst bytes site prims)
  let export_ ← opt bytes (str bytes)
  let sret ← bool bytes
  let hw ← opt bytes (str bytes)
  let readOnly ← ids bytes
  let aliased ← ids bytes
  let extents ← list bytes do
    let id ← nat bytes
    let len ← op bytes
    return (id, len, ← nat bytes)
  let loadBounds ← list bytes do
    let id ← nat bytes
    return (id, ← nat bytes)
  let inline_ ← bool bytes
  let noinline ← bool bytes
  let cold ← bool bytes
  let alwaysInline ← bool bytes
  let musttail ← bool bytes
  let preserveNone ← bool bytes
  return { name, params, results, locals, body, export_, sret, hw, readOnly, aliased, extents, loadBounds,
           inline_, noinline, cold, alwaysInline, musttail, preserveNone }

end

/-! ## Whole modules

For a module that does not depend on the program being built (the `cleverlibc` runtime,
`Cli/LLVM.lean`). Trap sites keep their absolute indices. With no program to take a
primitive table from, only the scalar primitives of one width decode (`widthPrims`): a
module that uses another does not round-trip, so its writer (which checks that) stores
nothing. -/

def widthPrims : Std.HashMap String Prim :=
  ([W.w1, .w8, .w16, .w32, .w64, .w128].flatMap fun w =>
    [ScalarPrim.addCarry w, .subBorrow w, .byteSwap w, .ctz w, .clz w]).foldl
    (fun h p => h.insert (primText (.scalar p)) (.scalar p)) {}

def pushModule (b : ByteArray) (m : Module) : ByteArray :=
  let b := pushList b m.funcs (encodeFuncInto id primText)
  let b := pushList b m.imports fun b i =>
    let b := pushStr (pushStr b i.name) i.module
    let b := pushList (pushList b i.params pushTy) i.results pushTy
    pushList (pushOpt b i.fixed pushNat) i.varSigned pushBool
  let b := pushList b m.datas fun b d =>
    let b := (pushNat (pushStr b d.name) d.bytes.size).append (ByteArray.mk d.bytes)
    pushNat b d.align
  let b := pushOpt b m.target fun b t => pushStr b t.toString
  let b := pushList b m.sites.toList fun b s =>
    let b := pushStr (pushNat (pushNat b s.pos.line) s.pos.col) s.text
    pushList (b.push (trapIdx s.reason).toUInt8) s.inlinedAt pushStr
  let b := pushNat (pushNat b m.limits.heap) m.limits.stack
  let b := pushOpt b m.limits.abstractStack pushNat
  pushList b m.secretFns pushStr

section
variable (bytes : ByteArray)

def import_ : D Import := do
  let name ← str bytes
  let module ← str bytes
  let params ← list bytes (ty bytes)
  let results ← list bytes (ty bytes)
  let fixed ← opt bytes (nat bytes)
  return { name, module, params, results, fixed, varSigned := ← list bytes (bool bytes) }

def dataSeg : D DataSeg := do
  let name ← str bytes
  let n ← nat bytes
  let p ← get
  if p + n > bytes.size then throw "truncated data"
  set (p + n)
  return { name, bytes := (bytes.extract p (p + n)).data, align := ← nat bytes }

def site : D Site := do
  let line ← nat bytes
  let col ← nat bytes
  let text ← str bytes
  let some reason := trapReasons[(← byte bytes).toNat]? | throw "bad trap reason"
  return { pos := { line, col }, text, reason, inlinedAt := ← list bytes (str bytes) }

def module_ : D Module := do
  let funcs ← list bytes (func bytes some widthPrims)
  let imports ← list bytes (import_ bytes)
  let datas ← list bytes (dataSeg bytes)
  let target ← opt bytes do
    let some t := Target.ofString? (← str bytes) | throw "bad target"
    return t
  let sites ← list bytes (site bytes)
  let heap ← nat bytes
  let stack ← nat bytes
  let abstractStack ← opt bytes (nat bytes)
  return { funcs, imports, datas, target, sites := sites.toArray,
           limits := { heap, stack, abstractStack }, secretFns := ← list bytes (str bytes) }

end

/-- Run a decoder from position `p`; the value and the position after it. -/
def run {α} (d : D α) (p : Nat := 0) : Except String (α × Nat) :=
  match d.run p with
  | .ok a p' => .ok (a, p')
  | .error e _ => .error e

partial def allInstsInto (acc : Array Inst) (is : List Inst) : Array Inst :=
  is.foldl (init := acc) fun acc i =>
    let acc := acc.push i
    match i with
    | .block _ b | .loop _ b => allInstsInto acc b
    | .ite _ t e => allInstsInto (allInstsInto acc t) e
    | .switch _ _ as d => allInstsInto (as.foldl (fun acc a => allInstsInto acc a.2) acc) d
    | _ => acc

/-- Every instruction of a body, nested ones included. -/
def allInsts (is : List Inst) : List Inst := (allInstsInto #[] is).toList

/-- `repr` text ↦ primitive, for every primitive the functions use. -/
def primTable (fs : List Func) : Std.HashMap String Prim :=
  fs.foldl (fun h f => (allInsts f.body).foldl (fun h i => match i with
    | .prim _ p _ => h.insert (primText p) p
    | _ => h) h) {}

/-- The trap sites a body references, in first-occurrence order, each once. -/
partial def siteIds (is : List Inst) : List Nat := Id.run do
  let mut seen : Std.HashMap Nat Unit := {}
  let mut out : Array Nat := #[]
  for i in allInsts is do
    if let .trap _ k := i then
      unless seen.contains k do
        seen := seen.insert k ()
        out := out.push k
  return out.toList

end Clever.Flow.Serial
