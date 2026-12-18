import Clever.Flow.IR

/-!
# Clever.Flow.DataFold — loads from data segments at fixed offsets as constants

Used by `clever wasm --direct` (`Driver.toFlowWasmDirect`), after lowering and before the
optimizer. Data segments are read-only (IR.lean, *Memory*), so a `load` (or `vload`) whose
address is a data segment's address (`dataAddr`, or a temp copied from one) plus a fixed
offset reads bytes known at compile time: it becomes their value (a vector one `cons` of
its lanes). With the loops Lower expands, the round constants of SHA-2 (`K[t]`) and the
message permutation of BLAKE2 (`SIGMA[s + k]`) are such loads; once they are constants the
optimizer folds the bounds checks on the indices they feed, and the arrays indexed by them
get fixed offsets that `promote` turns into locals. LLVM folds loads from constant globals
the same way on the other route; V8 cannot, Wasm memory being writable.

Not validated (the translation validator starts from the folded function); tested by
`tools/difftest.py --targets wasm-direct`.
-/

namespace Clever.Flow.DataFold

open Clever.Flow

/-- The little-endian value of `n` bytes at `off`, if they are all in `bytes`. -/
def readLE (bytes : Array UInt8) (off n : Nat) : Option Nat :=
  if off + n > bytes.size then none
  else some ((List.range n).foldl (fun acc i => acc + (bytes[off + i]!).toNat * 256 ^ i) 0)

/-- What the walk knows of the temps: the segment each one points to the start of
(`dataAddr` and copies of it), and the ones that hold a constant (an immediate moved, cut,
widened or combined with another constant: the indices of expanded loops before the
optimizer folds them). A temp is written once, before every read, so this holds at every
read. -/
structure An where
  segs : Std.HashMap LocalId String := {}
  consts : Std.HashMap LocalId Nat := {}

def An.val (a : An) : Operand → Option Nat
  | .imm _ v => some v
  | .local x => a.consts.get? x

/-- `op` on constants at width `w` (the operations an index is computed with). -/
def binConst (op : BinOp) (w : W) (x y : Nat) : Option Nat :=
  let m := w.modulus
  match op with
  | .add => some ((x + y) % m)
  | .sub => some ((x + (m - y % m)) % m)
  | .mul => some (x * y % m)
  | .and => some (x &&& y)
  | .or => some (x ||| y)
  | .xor => some (x ^^^ y)
  | .shl => if y < w.bits then some ((x <<< y) % m) else none
  | .lshr => if y < w.bits then some (x >>> y) else none
  | _ => none

mutual
def walkI (temps : Std.HashSet LocalId) (segs : Std.HashMap String (Array UInt8)) (a : An) :
    Inst → An
  | .dataAddr d seg =>
    if temps.contains d && segs.contains seg then { a with segs := a.segs.insert d seg } else a
  | .mov d src =>
    if !temps.contains d then a else
    match src with
    | .local s => match a.segs.get? s with
      | some seg => { a with segs := a.segs.insert d seg }
      | none => match a.consts.get? s with
        | some v => { a with consts := a.consts.insert d v }
        | none => a
    | .imm _ v => { a with consts := a.consts.insert d v }
  | .trunc d _ w x | .zext d _ w x =>
    match a.val x with
    | some v => if temps.contains d then { a with consts := a.consts.insert d (v % w.modulus) } else a
    | none => a
  | .bin d op w x y =>
    match a.val x, a.val y with
    | some u, some v => match binConst op w u v with
      | some r => if temps.contains d then { a with consts := a.consts.insert d r } else a
      | none => a
    | _, _ => a
  | .block _ b | .loop _ b => walkL temps segs a b
  | .ite _ t e => walkL temps segs (walkL temps segs a t) e
  | .switch _ _ as d => walkL temps segs (walkA temps segs a as) d
  | _ => a

def walkL (temps : Std.HashSet LocalId) (segs : Std.HashMap String (Array UInt8)) (a : An) :
    List Inst → An
  | [] => a
  | i :: is => walkL temps segs (walkI temps segs a i) is

def walkA (temps : Std.HashSet LocalId) (segs : Std.HashMap String (Array UInt8)) (a : An) :
    List (List Nat × List Inst) → An
  | [] => a
  | (_, b) :: rest => walkA temps segs (walkL temps segs a b) rest
end

/-- The segment bytes an address reads, and the fixed offset it reads them at. -/
def bytesAt (segs : Std.HashMap String (Array UInt8)) (an : An) (a : Addr) :
    Option (Array UInt8 × Nat) := do
  let .local b := a.base | none
  let seg ← an.segs.get? b
  let bytes ← segs.get? seg
  let off ← match a.index with
    | none => some a.offset
    | some i => (an.val i).map (a.offset + · * a.scale)
  pure (bytes, off)

mutual
def foldI (segs : Std.HashMap String (Array UInt8)) (dt : An) :
    Inst → Inst
  | .load d w a =>
    match bytesAt segs dt a with
    | some (bytes, off) =>
      match readLE bytes off w.bytes with
      -- a `bv 1` byte must be 0 or 1 (a load of any other is an error, kept as it is)
      | some v => if w == .w1 && v > 1 then .load d w a else .mov d (.imm w v)
      | none => .load d w a
    | none => .load d w a
  | .vload d lane n a =>
    match bytesAt segs dt a with
    | some (bytes, off) =>
      let lanes := (List.range n).map fun k => readLE bytes (off + k * lane.bytes) lane.bytes
      if lane != .w1 && lanes.all Option.isSome then
        .prim [d] (.vec (.cons lane n)) (lanes.map fun v => .imm lane (v.getD 0))
      else .vload d lane n a
    | none => .vload d lane n a
  | .block l b => .block l (foldL segs dt b)
  | .loop l b => .loop l (foldL segs dt b)
  | .ite c t e => .ite c (foldL segs dt t) (foldL segs dt e)
  | .switch c w as d => .switch c w (foldA segs dt as) (foldL segs dt d)
  | i => i

def foldL (segs : Std.HashMap String (Array UInt8)) (dt : An) :
    List Inst → List Inst
  | [] => []
  | i :: is => foldI segs dt i :: foldL segs dt is

def foldA (segs : Std.HashMap String (Array UInt8)) (dt : An) :
    List (List Nat × List Inst) → List (List Nat × List Inst)
  | [] => []
  | (ks, b) :: rest => (ks, foldL segs dt b) :: foldA segs dt rest
end

def foldFn (segs : Std.HashMap String (Array UInt8)) (f : Func) : Func :=
  let temps : Std.HashSet LocalId :=
    f.locals.foldl (fun h l => if l.mutable || f.params.contains l.id then h else h.insert l.id) {}
  let an := walkL temps segs {} f.body
  if an.segs.isEmpty then f else { f with body := foldL segs an f.body }

def run (m : Module) : Module :=
  let segs : Std.HashMap String (Array UInt8) := m.datas.foldl (fun h d => h.insert d.name d.bytes) {}
  if segs.isEmpty then m else { m with funcs := m.funcs.map (foldFn segs) }

end Clever.Flow.DataFold
