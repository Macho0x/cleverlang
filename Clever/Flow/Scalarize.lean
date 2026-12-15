import Std.Data.HashMap
import Std.Data.HashSet
import Clever.Flow.IR

/-!
# Clever.Flow.Scalarize — vectors as lanes, for the scalar targets

The JS printer's 32-bit target (`.w32`, SPEC-v3 §11.2) has no SIMD. Before its legalization,
this pass rewrites every `Vec` value into one scalar local per lane (SPEC-v1 §7.4, "later,
optional: scalarize every lane in Legalize"), so programs that use vectors, among them every
program that uses a hardware intrinsic of the prelude (§8.1), run there through the same
reference bodies as in the interpreter:

* a local of type `vec l n` becomes `n` locals of type `bv l` (lane 0 first), with the
  vector's mutability; a parameter or result becomes `n` parameters or results; call
  arguments, call results and returned values are flattened the same way;
* `vload` / `vstore` become one `load` / `store` per lane at `offset + i * l.bytes`
  (Lower has already checked the whole range);
* `mov` and `select` of a vector act lane by lane;
* each vector primitive becomes scalar instructions computing `VecPrim.eval` lane by lane
  (`sar` from logical shifts; `from` by shifting and masking the little-endian image;
  `mulHiDbl` / `mulHiDblRound` at twice the lane width, as the portable C does);
* a `lookup16` / `lookup32` / `lookup64` whose table is a constant (a temp written by a
  `Vec<U8, N>(..)` of immediates; a temp is written once and read only where that write
  dominates, `Flow/IR.lean`) becomes one `load` per lane from a data segment of 256 bytes
  holding the table and then zeros: the index is a byte, so every index is inside it and
  one beyond the table reads 0, as the primitive gives. A table computed at run time keeps
  the tree of selects;
* `tbl16`, whose operands may be secret, never becomes a load or a select: four lanes at a
  time in a 32-bit word, the index bits are made into masks and the table bytes picked by a
  fixed tree of `a ^ ((a ^ b) & m)`.

The scalar instructions are at the lane width; the wasm legalizer then widens `bv 8/16`
as for any scalar. Every rewrite reads all source lanes before writing a destination lane
(copies are taken first when a destination is also a source), so `x = f(x)` is safe.

Owner: Vector.
-/

namespace Clever.Flow.Scalarize

structure St where
  locals : Array Local := #[]
  next   : Nat := 0
  /-- Lanes of every vector local: lane width and the scalar locals, lane 0 first. -/
  lanes  : Std.HashMap LocalId (W × List LocalId) := {}
  out    : Array Inst := #[]
  /-- The temps of the function (`mutable = false`: written by exactly one instruction). -/
  temps  : Std.HashSet LocalId := {}
  /-- The vector temps that hold a constant, with their byte lanes. -/
  consts : Std.HashMap LocalId (List Nat) := {}
  /-- The data segments made for constant lookup tables, in every function so far. -/
  tables : Array DataSeg := #[]
  /-- The lanes of the vector temps (each written once, like a temp). -/
  stable : Std.HashSet LocalId := {}
  /-- Byte lanes known to be byte `i` of a word `src` of width `w` (a narrowing `cast` took
  it apart; `src` an immediate, a temp or a temp's lane): `(src, i, w)`. -/
  bytesOf : Std.HashMap LocalId (Operand × Nat × W) := {}

abbrev SM := StateT St (Except String)

def fresh (ty : VTy) (name : String) (mutable : Bool := false) : SM LocalId := do
  let s ← get
  set { s with locals := s.locals.push { id := s.next, name, ty, mutable }, next := s.next + 1 }
  pure s.next

def emit (i : Inst) : SM Unit := modify fun s => { s with out := s.out.push i }

def isVec (id : LocalId) : SM Bool := return (← get).lanes.contains id

/-- The lanes of a vector operand. -/
def lanesOf (o : Operand) : SM (List Operand) := do
  match o with
  | .local id =>
    match (← get).lanes.get? id with
    | some (_, ls) => pure (ls.map .local)
    | none => throw s!"Scalarize: local {id} is not a vector"
  | .imm .. => throw "Scalarize: an immediate is not a vector"

def dstLanes (d : LocalId) : SM (List LocalId) := do
  match (← get).lanes.get? d with
  | some (_, ls) => pure ls
  | none => throw s!"Scalarize: local {d} is not a vector"

/-- Call arguments / returned values with every vector operand replaced by its lanes. -/
def flatOps (os : List Operand) : SM (List Operand) := do
  let mut r := #[]
  for o in os do
    match o with
    | .local id => if ← isVec id then r := r ++ (← lanesOf o).toArray else r := r.push o
    | _ => r := r.push o
  pure r.toList

def flatIds (ds : List LocalId) : SM (List LocalId) := do
  let mut r := #[]
  for d in ds do
    if ← isVec d then r := r ++ (← dstLanes d).toArray else r := r.push d
  pure r.toList

/-- `dst := op_w a b` into a fresh temp. -/
def bin (op : BinOp) (w : W) (a b : Operand) : SM Operand := do
  let d ← fresh (.bv (if op.isComparison then .w1 else w)) "lane"
  emit (.bin d op w a b)
  pure (.local d)

def imm (w : W) (n : Nat) : Operand := .imm w (n % w.modulus)

/-- The lanes of the vector operands of a primitive; copies when the primitive writes one
of the vectors it reads, so that every lane is read before any is written. -/
def readArgs (ds : List LocalId) (args : List Operand) : SM (List (List Operand)) := do
  args.mapM fun a => do
    match a with
    | .local id =>
      if !(← isVec id) then return [a]
      let ls ← lanesOf a
      if !ds.contains id then return ls
      let (l, _) := ((← get).lanes.get? id).getD (.w8, [])
      ls.mapM fun x => do
        let t ← fresh (.bv l) "lane_copy"
        emit (.mov t x)
        pure (.local t)
    | _ => pure [a]

def scalarOf (xs : List Operand) : SM Operand := do
  match xs with
  | [x] => pure x
  | _ => throw "Scalarize: expected a scalar operand"

private def signExtendLane (l w : W) (x : Operand) : SM Operand := do
  let top := imm w (2 ^ (l.bits - 1))
  let z ← fresh (.bv w) "lane"
  emit (.zext z l w x)
  bin .sub w (← bin .xor w (.local z) top) top

/-- `mulHiDbl` / `mulHiDblRound` on one lane (`l` is `w16` or `w32`), as the portable C
computes it: the lanes sign-extended to twice the width, `2ab (+ 2^(bits-1))` there, its
upper half; the one product that overflows (`a = b = -2^(bits-1)`) gives `-2^(bits-1)`,
and flipping every bit of it gives the saturated `2^(bits-1) - 1`. -/
def mulHiDbl (round : Bool) (l : W) (a b : Operand) : SM Operand := do
  let w := VecPrim.dbl l
  let top := 2 ^ (l.bits - 1)
  let prod ← bin .mul w (← signExtendLane l w a) (← signExtendLane l w b)
  let t ← bin .add w prod prod
  let t ← if round then bin .add w t (imm w top) else pure t
  let r ← fresh (.bv l) "lane"
  emit (.trunc r w l (← bin .lshr w t (imm w l.bits)))
  let both ← bin .and .w1 (← bin .eq l a (imm l top)) (← bin .eq l b (imm l top))
  let m ← fresh (.bv l) "lane"
  emit (.select m (.bv l) both (imm l (l.modulus - 1)) (imm l 0))
  bin .xor l (.local r) (.local m)

/-- Is the operand's value the same wherever it is read (an immediate, a temp, a lane of a
vector temp)? -/
def isStable : Operand → SM Bool
  | .imm .. => pure true
  | .local x => do let s ← get; pure (s.stable.contains x || s.temps.contains x)

/-- What `bytesOf` knows of an operand. -/
def byteOf : Operand → SM (Option (Operand × Nat × W))
  | .local t => do pure ((← get).bytesOf.get? t)
  | .imm .. => pure none

/-- The `r` byte lanes of one result lane of a widening `cast` from `w8` to `l2`, lowest
first, when they are the bytes of one word `src` of width `l2`: `(src, true)` in reverse
order (its byte swap: a big-endian load or store, `Lower`'s `vswap`), `(src, false)` in
order (the word itself). -/
def wordOf (l l2 : W) (r : Nat) (parts : List (Option (Operand × Nat × W))) :
    Option (Operand × Bool) :=
  if l != .w8 || !(l2 == .w16 || l2 == .w32 || l2 == .w64) || parts.length != r then none else
  match parts.head? with
  | some (some (src, _, w)) =>
    if w != l2 then none
    else if parts.zipIdx.all (fun (p, k) => p == some (src, r - 1 - k, w)) then some (src, true)
    else if parts.zipIdx.all (fun (p, k) => p == some (src, k, w)) then some (src, false)
    else none
  | _ => none

/-- `c ? a : b` at width `w`, into a fresh temp. -/
def sel (w : W) (c a b : Operand) : SM Operand := do
  let d ← fresh (.bv w) "lane"
  emit (.select d (.bv w) c a b)
  pure (.local d)

/-- The data segment of a constant lookup table: its bytes, then zeros up to 256 (one per
table in a module, whatever the number of lookups). -/
def tableSeg (table : List Nat) : SM String := do
  let bytes : Array UInt8 := ((List.range 256).map fun i => UInt8.ofNat (table.getD i 0)).toArray
  let s ← get
  match s.tables.find? (·.bytes == bytes) with
  | some d => pure d.name
  | none =>
    let name := s!"vec$lut{s.tables.size}"
    set { s with tables := s.tables.push { name, bytes, align := 16 } }
    pure name

/-- `tbl16` (`VecPrim.tbl16`): no load, branch, comparison or `select` depends on an operand.
For four lanes at a time, the 32-bit word `x` of their indices gives one mask per index bit
(the bit of every lane, times 255) and the mask of the lanes whose high four bits are 0; the
16 table bytes, each splatted to a word, go through a tree of masked selects. The word is
zero-extended bytes shifted and or-ed, and the result's bytes are taken out the same way. -/
def tbl16 (tab idx : Nat → Operand) : SM (List Operand) := do
  let w := W.w32
  let zext (x : Operand) : SM Operand := do
    let z ← fresh (.bv w) "lane"
    emit (.zext z .w8 w x)
    pure (.local z)
  let shr (x : Operand) (k : Nat) : SM Operand :=
    if k == 0 then pure x else bin .lshr w x (imm w k)
  let one := imm w 0x01010101
  -- `u * 255` for bytes that are 0 or 1
  let mask (u : Operand) : SM Operand := do bin .sub w (← bin .shl w u (imm w 8)) u
  let pick (m a b : Operand) : SM Operand := do
    bin .xor w a (← bin .and w (← bin .xor w a b) m)
  let table ← (List.range 16).mapM fun k => do
    let z ← zext (tab k)
    let h ← bin .or w z (← bin .shl w z (imm w 8))
    bin .or w h (← bin .shl w h (imm w 16))
  let mut out : Array Operand := #[]
  for g in List.range 4 do
    let mut x ← zext (idx (4 * g))
    for k in [1, 2, 3] do
      x ← bin .or w x (← bin .shl w (← zext (idx (4 * g + k))) (imm w (8 * k)))
    let mut level := table
    for b in List.range 4 do
      let m ← mask (← bin .and w (← shr x b) one)
      let mut next : List Operand := []
      for k in List.range (level.length / 2) do
        next := next ++ [← pick m level[2 * k]! level[2 * k + 1]!]
      level := next
    let high ← bin .or w (← bin .or w (← shr x 4) (← shr x 5))
      (← bin .or w (← shr x 6) (← shr x 7))
    let inRange ← mask (← bin .xor w (← bin .and w high one) one)
    let r ← bin .and w (level.headD (imm w 0)) inRange
    for k in List.range 4 do
      let d ← fresh (.bv .w8) "lane"
      emit (.trunc d w .w8 (← shr r (8 * k)))
      out := out.push (.local d)
  pure out.toList

/-- One vector primitive as scalar instructions. -/
def prim (ds : List LocalId) (p : VecPrim) (args : List Operand) : SM Unit := do
  let as ← readArgs ds args
  let lane (k i : Nat) : Operand := (as[k]?.bind (·[i]?)).getD (.imm .w8 0)
  let outs ← ds.mapM fun d => do if ← isVec d then dstLanes d else pure [d]
  let out := outs.headD []
  let set (i : Nat) (v : Operand) : SM Unit := do
    let some d := out[i]? | throw s!"Scalarize: primitive `{p.name}`: no result lane {i}"
    emit (.mov d v)
    -- a byte lane copied into a lane of a vector temp is still that byte
    if let some e ← byteOf v then
      if (← get).stable.contains d then
        modify fun s => { s with bytesOf := s.bytesOf.insert d e }
  match p with
  | .cons l n =>
    for i in List.range n do set i (← scalarOf (as[i]?.getD []))
    -- a temp of constant bytes: a table `lookup` can read from memory
    let vals := args.filterMap fun | .imm _ v => some v | _ => none
    if let [d] := ds then
      if l == .w8 && vals.length == n && args.length == n && (← get).temps.contains d then
        modify fun s => { s with consts := s.consts.insert d vals }
  | .splat _ n => let x ← scalarOf (as[0]?.getD []); for i in List.range n do set i x
  | .bin op l n =>
    for i in List.range n do
      let (a, b) := (lane 0 i, lane 1 i)
      let r ← match op with
        | .add => bin .add l a b
        | .sub => bin .sub l a b
        | .mul => bin .mul l a b
        | .and => bin .and l a b
        | .or => bin .or l a b
        | .xor => bin .xor l a b
        | .mulHi => bin .mulhiU l a b
        | .eq | .lt =>
          let c ← bin (if op == .eq then .eq else .ult) l a b
          let d ← fresh (.bv l) "lane"
          emit (.select d (.bv l) c (imm l (l.modulus - 1)) (imm l 0))
          pure (.local d)
        | .mulHiDbl | .mulHiDblRound => mulHiDbl (op == .mulHiDblRound) l a b
        | .ltS =>
          let c ← bin .slt l a b
          sel l c (imm l (l.modulus - 1)) (imm l 0)
        | .min => sel l (← bin .ult l a b) a b
        | .max => sel l (← bin .ult l a b) b a
        | .minS => sel l (← bin .slt l a b) a b
        | .maxS => sel l (← bin .slt l a b) b a
        | .addSat =>
          let s ← bin .add l a b
          sel l (← bin .ult l s a) (imm l (l.modulus - 1)) s
        | .subSat => sel l (← bin .ult l a b) (imm l 0) (← bin .sub l a b)
        | .addSatS | .subSatS =>
          -- the wrapped result; it overflowed when the sign of `(a ^ r) & (b ^ r)` (sum) or
          -- `(a ^ b) & (a ^ r)` (difference) is set, and then the result is the bound on
          -- the side of `a`'s sign: `2^(bits-1) - 1` plus the sign bit
          let r ← bin (if op == .addSatS then .add else .sub) l a b
          let x ← bin .xor l a (if op == .addSatS then r else b)
          let y ← bin .xor l (if op == .addSatS then b else a) r
          let ovf ← bin .slt l (← bin .and l x y) (imm l 0)
          let sign ← bin .lshr l a (imm l (l.bits - 1))
          sel l ovf (← bin .add l (imm l (l.modulus / 2 - 1)) sign) r
      set i r
  | .mulLane roundHigh l n idx =>
    for i in List.range n do
      let (a, b) := (lane 0 i, lane 1 idx)
      set i (← if roundHigh then mulHiDbl true l a b else bin .mul l a b)
  | .mulAcc sub l n idx =>
    for i in List.range n do
      let product ← bin .mul l (lane 1 i) (lane 2 (idx.getD i))
      set i (← bin (if sub then .sub else .add) l (lane 0 i) product)
  | .not l n =>
    for i in List.range n do
      let d ← fresh (.bv l) "lane"
      emit (.not d l (lane 0 i))
      set i (.local d)
  | .shift op l n k =>
    for i in List.range n do
      let a := lane 0 i
      let r ← match op with
        | .shl => bin .shl l a (imm l k)
        | .shr => bin .lshr l a (imm l k)
        | .rotl => bin .rotl l a (imm l k)
        | .rotr => bin .rotr l a (imm l k)
        | .sar =>
          -- the logical shift, with the copies of the sign bit or-ed in above it
          if k == 0 then pure a else do
          let s ← bin .lshr l a (imm l (l.bits - 1))
          let m ← bin .sub l (imm l 0) s
          let hi ← bin .shl l m (imm l (l.bits - k))
          let lo ← bin .lshr l a (imm l k)
          bin .or l lo hi
      set i r
  | .mulWide hi l n =>
    let w := VecPrim.dbl l
    for j in List.range (n / 2) do
      let i := (if hi then n / 2 else 0) + j
      let za ← fresh (.bv w) "lane"
      emit (.zext za l w (lane 0 i))
      let zb ← fresh (.bv w) "lane"
      emit (.zext zb l w (lane 1 i))
      set j (← bin .mul w (.local za) (.local zb))
  | .mulWideS accumulate hi l n =>
    let w := VecPrim.dbl l
    let a := if accumulate then 1 else 0
    for j in List.range (n / 2) do
      let i := (if hi then n / 2 else 0) + j
      let x ← signExtendLane l w (lane a i)
      let y ← signExtendLane l w (lane (a + 1) i)
      let product ← bin .mul w x y
      set j (← if accumulate then bin .add w (lane 0 j) product else pure product)
  | .lane _ _ i =>
    let some d := ds.head? | throw "Scalarize: `lane` without a result"
    emit (.mov d (lane 0 i))
  | .withLane _ n i =>
    let x ← scalarOf (as[1]?.getD [])
    for j in List.range n do set j (if j == i then x else lane 0 j)
  | .shuffle _ _ idx => for (k, j) in idx.zipIdx do set j (lane 0 k)
  | .shuffle2 _ n idx =>
    for (k, j) in idx.zipIdx do set j (if k < n then lane 0 k else lane 1 (k - n))
  | .cast l n l2 n2 =>
    if l == l2 then
      for i in List.range n do set i (lane 0 i)
    else if l2.bits < l.bits then
      -- each source lane holds `r` result lanes, lowest first
      let r := l.bits / l2.bits
      for j in List.range n2 do
        let src := lane 0 (j / r)
        let sh := (j % r) * l2.bits
        let v ← if sh == 0 then pure src else bin .lshr l src (imm l sh)
        let d ← fresh (.bv l2) "lane"
        emit (.trunc d l l2 v)
        if l2 == .w8 && (← isStable src) then
          modify fun s => { s with bytesOf := s.bytesOf.insert d (src, j % r, l) }
        set j (.local d)
    else
      -- each result lane is `r` source lanes, the lowest in the low bits
      let r := l2.bits / l.bits
      for j in List.range n2 do
        let parts ← (List.range r).mapM fun k => byteOf (lane 0 (j * r + k))
        match wordOf l l2 r parts with
        | some (src, true) =>
          let d ← fresh (.bv l2) "lane"
          emit (.prim [d] (.scalar (.byteSwap l2)) [src])
          set j (.local d)
        | some (src, false) => set j src
        | none =>
          let mut acc : Option Operand := none
          for k in List.range r do
            let z ← fresh (.bv l2) "lane"
            emit (.zext z l l2 (lane 0 (j * r + k)))
            let part ← if k == 0 then pure (.local z) else bin .shl l2 (.local z) (imm l2 (k * l.bits))
            acc := some (← match acc with
              | none => pure part
              | some a => bin .or l2 a part)
          set j (acc.getD (imm l2 0))
  | .eor3 n =>
    for i in List.range n do
      set i (← bin .xor .w64 (← bin .xor .w64 (lane 0 i) (lane 1 i)) (lane 2 i))
  | .rax1 n =>
    for i in List.range n do
      set i (← bin .xor .w64 (lane 0 i) (← bin .rotl .w64 (lane 1 i) (imm .w64 1)))
  | .xar n k =>
    for i in List.range n do
      set i (← bin .rotr .w64 (← bin .xor .w64 (lane 0 i) (lane 1 i)) (imm .w64 (k % 64)))
  | .bcax n =>
    for i in List.range n do
      let nc ← fresh (.bv .w64) "lane"
      emit (.not nc .w64 (lane 2 i))
      set i (← bin .xor .w64 (lane 0 i) (← bin .and .w64 (lane 1 i) (.local nc)))
  | .deinterleave3 =>
    -- three results of 16 lanes each: result `k` lane `i` is operand lane `3i + k`
    for (lanes, k) in outs.zipIdx do
      for i in List.range 16 do
        let some d := lanes[i]? | throw "Scalarize: `deinterleave3`: no result lane"
        emit (.mov d (lane 0 (3 * i + k)))
  | .interleave4 =>
    for j in List.range 64 do set j (lane (j % 4) (j / 4))
  | .deinterleave4 =>
    -- four results of 16 lanes each: result `k` lane `i` is operand lane `4i + k`
    for (lanes, k) in outs.zipIdx do
      for i in List.range 16 do
        let some d := lanes[i]? | throw "Scalarize: `deinterleave4`: no result lane"
        emit (.mov d (lane 0 (4 * i + k)))
  | .interleave3 =>
    for j in List.range 48 do set j (lane (j % 3) (j / 3))
  | .reduce op l n =>
    let some d := ds.head? | throw "Scalarize: a reduction without a result"
    let lanes := (List.range n).map (lane 0)
    let fold (f : Operand → Operand → SM Operand) (xs : List Operand) : SM Operand := do
      let mut acc := xs.headD (imm l 0)
      for x in xs.drop 1 do acc ← f acc x
      pure acc
    let r ← match op with
      | .any => bin .ne l (← fold (bin .or l) lanes) (imm l 0)
      | .all => fold (bin .and .w1) (← lanes.mapM fun x => bin .ne l x (imm l 0))
      | .or => fold (bin .or l) lanes
      | .max => fold (fun r x => do sel l (← bin .ult l r x) x r) lanes
      | .min => fold (fun r x => do sel l (← bin .ult l x r) x r) lanes
      | .mask =>
        -- the top bit of lane `i`, widened, at bit `i`
        let bits ← lanes.zipIdx.mapM fun (x, i) => do
          let top ← bin .lshr l x (imm l (l.bits - 1))
          let z ← if l == .w64 then pure top else do
            let z ← fresh (.bv .w64) "lane"
            emit (.zext z l .w64 top)
            pure (Operand.local z)
          if i == 0 then pure z else bin .shl .w64 z (imm .w64 i)
        fold (bin .or .w64) bits
    emit (.mov d r)
  | .popcount l n =>
    -- pairs, nibbles, bytes: the count of every group of bits in place, then the bytes
    -- added by a multiply whose top byte is their sum
    let rep (byte : Nat) : Operand := imm l ((List.range l.bytes).foldl (fun acc k => acc + byte * 256 ^ k) 0)
    for i in List.range n do
      let a := lane 0 i
      let x ← bin .sub l a (← bin .and l (← bin .lshr l a (imm l 1)) (rep 0x55))
      let x ← bin .add l (← bin .and l x (rep 0x33)) (← bin .and l (← bin .lshr l x (imm l 2)) (rep 0x33))
      let x ← bin .and l (← bin .add l x (← bin .lshr l x (imm l 4))) (rep 0x0F)
      let r ← if l == .w8 then pure x
        else bin .lshr l (← bin .mul l x (rep 0x01)) (imm l (l.bits - 8))
      set i r
  | .maskBits n =>
    -- bit `i % 8` of lane `i`, widened, at bit `i`
    let some d := ds.head? | throw "Scalarize: `maskBits` without a result"
    let mut acc : Operand := imm .w64 0
    for i in List.range n do
      let b ← bin .and .w8 (← bin .lshr .w8 (lane 0 i) (imm .w8 (i % 8))) (imm .w8 1)
      let z ← fresh (.bv .w64) "lane"
      emit (.zext z .w8 .w64 b)
      let sh ← if i == 0 then pure (Operand.local z) else bin .shl .w64 (.local z) (imm .w64 i)
      acc ← bin .or .w64 acc sh
    emit (.mov d acc)
  | .compress n =>
    -- `before[i]`: how many lanes below `i` are kept; output lane `j` is the kept lane `i`
    -- with `before[i] = j` (only `i >= j` can be), or 0; the count is the last running sum
    let k ← scalarOf (as[1]?.getD [])
    let mut cnt : Operand := imm .w64 0
    let mut keep : Array Operand := #[]
    let mut before : Array Operand := #[]
    for i in List.range n do
      let b ← bin .and .w64 (← bin .lshr .w64 k (imm .w64 i)) (imm .w64 1)
      keep := keep.push (← bin .ne .w64 b (imm .w64 0))
      before := before.push cnt
      cnt ← bin .add .w64 cnt b
    for j in List.range n do
      let mut acc : Operand := imm .w8 0
      for i in (List.range n).drop j do
        let c ← bin .and .w1 keep[i]! (← bin .eq .w64 before[i]! (imm .w64 j))
        acc ← sel .w8 c (lane 0 i) acc
      set j acc
    let some cd := (outs[1]?.getD []).head? | throw "Scalarize: `compressLanes` without a count"
    emit (.mov cd cnt)
  | .compressWide l n =>
    let k ← scalarOf (as[1]?.getD [])
    let mut cnt := imm .w64 0
    let mut packed := #[imm l 0]
    for i in (List.range n).reverse do
      let keep ← bin .and .w64 (← bin .lshr .w64 k (imm .w64 i)) (imm .w64 1)
      cnt ← bin .add .w64 cnt keep
      let bit ← fresh (.bv l) "lane"
      emit (.trunc bit .w64 l keep)
      let mask ← bin .sub l (imm l 0) (.local bit)
      packed ← (Array.range (n - i)).mapM fun j => do
        let a := packed[j]?.getD (imm l 0)
        let b := if j == 0 then lane 0 i else packed[j - 1]!
        let delta ← bin .xor l a b
        bin .xor l a (← bin .and l mask delta)
    for (x, i) in packed.toList.zipIdx do set i x
    let some cd := (outs[1]?.getD []).head? | throw s!"Scalarize: `{p.name}` without a count"
    emit (.mov cd cnt)
  | .concat _ n =>
    for i in List.range (2 * n) do set i (if i < n then lane 0 i else lane 1 (i - n))
  | .half hi _ n =>
    for i in List.range (n / 2) do set i (lane 0 ((if hi then n / 2 else 0) + i))
  | .blend l n =>
    for i in List.range n do
      let nm ← fresh (.bv l) "lane"
      emit (.not nm l (lane 0 i))
      set i (← bin .or l (← bin .and l (lane 0 i) (lane 1 i)) (← bin .and l (.local nm) (lane 2 i)))
  | .tbl16 => for (v, j) in (← tbl16 (lane 0) (lane 1)).zipIdx do set j v
  | .lookup tn n =>
    let consts := (← get).consts
    let table? := match args with
      | .local t :: _ => consts.get? t
      | _ => none
    if let some table := table? then
      -- a constant table: one load per lane, at the index, from its segment of 256 bytes
      let seg ← tableSeg (table.take tn)
      let p ← fresh .ptr "lut"
      emit (.dataAddr p seg)
      for j in List.range n do
        let d ← fresh (.bv .w8) "lane"
        emit (.load d .w8 { base := .local p, index := some (lane 1 j), scale := 1, offset := 0 })
        set j (.local d)
      return
    -- per index lane: a tree of selects over the table lanes, one level per index bit, then
    -- 0 when the index is beyond the table
    let sel (c a b : Operand) : SM Operand := do
      let d ← fresh (.bv .w8) "lane"
      emit (.select d (.bv .w8) c a b)
      pure (.local d)
    let levels := if tn == 16 then 4 else if tn == 32 then 5 else 6
    for j in List.range n do
      let ix := lane 1 j
      let mut level : List Operand := (List.range tn).map (lane 0)
      for b in List.range levels do
        let bit ← bin .and .w8 ix (imm .w8 (2 ^ b))
        let clear ← bin .eq .w8 bit (imm .w8 0)
        let mut next : List Operand := []
        for k in List.range (level.length / 2) do
          next := next ++ [← sel clear (level[2 * k]!) (level[2 * k + 1]!)]
        level := next
      let inRange ← bin .ult .w8 ix (imm .w8 tn)
      set j (← sel inRange (level.headD (imm .w8 0)) (imm .w8 0))

def laneAddr (a : Addr) (l : W) (i : Nat) : Addr := { a with offset := a.offset + i * l.bytes }

/-- A primitive of another family at a vector type (`select`, `ctSelect`, `declassify`):
the same primitive at the lane type, once per lane; scalar operands go to every lane. -/
def laneWise (ds : List LocalId) (p : VTy → Prim) (l : W) (args : List Operand) : SM Unit := do
  let as ← readArgs ds args
  let some d := ds.head? | throw "Scalarize: primitive without a result"
  for (dl, k) in (← dstLanes d).zipIdx do
    let xs := as.map fun a => match a with
      | [x] => x
      | ls => ls[k]?.getD (imm l 0)
    emit (.prim [dl] (p (.bv l)) xs)

partial def inst (i : Inst) : SM Unit := do
  match i with
  | .prim ds (.vec p) args => prim ds p args
  | .prim ds (.scalar (.select (.vec l _))) args => laneWise ds (.scalar ∘ .select) l args
  | .prim ds (.ct (.ctSelect (.vec l _))) args => laneWise ds (.ct ∘ .ctSelect) l args
  | .prim ds (.ct (.declassify (.vec l _))) args => laneWise ds (.ct ∘ .declassify) l args
  | .prim ds p args =>
    if (← ds.anyM isVec) || (← args.anyM fun | .local id => isVec id | _ => pure false) then
      throw (notInReference s!"primitive `{p.name}` on a vector")
    emit i
  | .mov d s =>
    if ← isVec d then
      let src ← readArgs [d] [s]
      for (dl, sl) in (← dstLanes d).zip (src.headD []) do emit (.mov dl sl)
      -- a temp copied from a constant temp holds the same constant
      if let .local t := s then
        if let some vals := (← get).consts.get? t then
          if (← get).temps.contains d then
            modify fun st => { st with consts := st.consts.insert d vals }
    else emit i
  | .select d (.vec l _) c a b =>
    let src ← readArgs [d] [a, b]
    let ls ← dstLanes d
    for (dl, k) in ls.zipIdx do
      emit (.select dl (.bv l) c ((src[0]?.bind (·[k]?)).getD (imm l 0))
        ((src[1]?.bind (·[k]?)).getD (imm l 0)))
  | .vload d l _ a =>
    for (dl, k) in (← dstLanes d).zipIdx do emit (.load dl l (laneAddr a l k))
  | .vstore l _ a v =>
    for (x, k) in (← lanesOf v).zipIdx do emit (.store l (laneAddr a l k) x)
  | .call kind ds callee args => emit (.call kind (← flatIds ds) callee (← flatOps args))
  | .ret vs => emit (.ret (← flatOps vs))
  | .block l b => emit (.block l (← body b))
  | .loop l b => emit (.loop l (← body b))
  | .ite c t e =>
    let t' ← body t
    emit (.ite c t' (← body e))
  | .switch c w as d =>
    let as' ← as.mapM fun (ks, b) => do pure (ks, ← body b)
    emit (.switch c w as' (← body d))
  | _ => emit i
where
  body (xs : List Inst) : SM (List Inst) := do
    let saved := (← get).out
    modify fun s => { s with out := #[] }
    for x in xs do inst x
    let r := (← get).out
    modify fun s => { s with out := saved }
    pure r.toList

def hasVec (f : Func) : Bool := f.locals.any (·.ty matches .vec ..)

def func (tables : Array DataSeg) (f : Func) : Except String (Func × Array DataSeg) := do
  if !hasVec f then return (f, tables)
  let act : SM Func := do
    for l in f.locals do
      match l.ty with
      | .vec lw n =>
        let ls ← (List.range n).mapM fun k => fresh (.bv lw) s!"{l.name}_{k}" l.mutable
        modify fun s => { s with lanes := s.lanes.insert l.id (lw, ls) }
        if !l.mutable && !f.params.contains l.id then
          modify fun s => { s with stable := ls.foldl (·.insert ·) s.stable }
      | _ => modify fun s => { s with locals := s.locals.push l }
    let params ← flatIds f.params
    let results := f.results.flatMap fun
      | .vec lw n => List.replicate n (VTy.bv lw)
      | t => [t]
    for x in f.body do inst x
    let s ← get
    pure { f with params, results, locals := s.locals.toList, body := s.out.toList }
  let temps : Std.HashSet LocalId :=
    f.locals.foldl (fun h l => if l.mutable || f.params.contains l.id then h else h.insert l.id) {}
  let (g, s) ← act.run { next := f.nextLocalId, temps, tables }
  pure (g, s.tables)

/-- Every function of `m` with its vectors as lanes (identity for a module without any). -/
def run (m : Module) : Except String Module := do
  let mut funcs : Array Func := #[]
  let mut tables : Array DataSeg := #[]
  for f in m.funcs do
    let (g, ts) ← func tables f
    funcs := funcs.push g
    tables := ts
  pure { m with funcs := funcs.toList, datas := m.datas ++ tables.toList }

/-- Selectively scalarize only functions where `keep f.name == false`. Callers must ensure no
kept function shares a vector-typed call ABI with a scalarized function. -/
def runSelective (m : Module) (keep : String → Bool) : Except String Module := do
  let mut funcs : Array Func := #[]
  let mut tables : Array DataSeg := #[]
  for f in m.funcs do
    if keep f.name then
      funcs := funcs.push f
    else
      let (g, ts) ← func tables f
      funcs := funcs.push g
      tables := ts
  pure { m with funcs := funcs.toList, datas := m.datas ++ tables.toList }

end Clever.Flow.Scalarize
