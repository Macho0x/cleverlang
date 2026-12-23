import Std.Data.HashMap
import Clever.Flow.IR

/-!
# Clever.Flow.SplitVec — wide vectors as 128-bit parts

A target whose registers hold 128 bits (`simd128`) computes a `Vec<U8, 64>` as four parts. This
pass rewrites every local of 256, 384 or 512 bits as that many 128-bit vectors, lane 0 in the
first, so the emitter sees only types and primitives it has instructions for; without it such a
function falls back to `Scalarize`, one local per lane.

* loads, stores, moves, selects and lanewise primitives act part by part;
* everything that moves lanes (`shuffle`, `shuffle2`, the interleaves) is `gather`: at most one
  shuffle per source part of each result part;
* a 32- or 64-byte table is a `lookup16` per 16 bytes at `idx - 16 r`: an index of another
  register wraps to 16 or more, which gives 0, and the results are or-ed;
* `orLanes`, `maxLane`, `minLane` and `maskBits`, which `simd128` does not have at any width,
  become shuffles and lanewise operations (also at 128 bits).

Every part of an operand is read before a part of the result is written, as in `Scalarize`.
A function with `compressLanes` / `compressU16` / `compressU32` of a wide vector is left alone
(`splittable`).

Owner: Vector.
-/

namespace Clever.Flow.SplitVec

/-- The 128-bit parts of a vector type, if it is a whole number (at least one) of them. -/
def parts? (l : W) (n : Nat) : Option Nat :=
  if n > 0 && l.bits * n % 128 == 0 then some (l.bits * n / 128) else none

def isWide : VTy → Bool
  | .vec l n => l.bits * n > 128
  | _ => false

structure St where
  locals : Array Local := #[]
  next   : Nat := 0
  /-- The parts of every vector local (a 128-bit one is its own only part). -/
  parts  : Std.HashMap LocalId (List LocalId) := {}
  out    : Array Inst := #[]

abbrev SM := StateT St (Except String)

def fresh (ty : VTy) (name : String) : SM LocalId := do
  let s ← get
  set { s with locals := s.locals.push { id := s.next, name, ty }, next := s.next + 1 }
  pure s.next

def emit (i : Inst) : SM Unit := modify fun s => { s with out := s.out.push i }

def partsOf : Operand → SM (List Operand)
  | o@(.local id) => return ((← get).parts.get? id).elim [o] (·.map .local)
  | o => return [o]

def flatOps (os : List Operand) : SM (List Operand) := return (← os.mapM partsOf).flatten

def flatIds (ds : List LocalId) : SM (List LocalId) := do
  let s ← get
  return ds.flatMap fun d => (s.parts.get? d).getD [d]

/-- The lanes of one part. -/
def lanes (l : W) : Nat := 128 / l.bits

/-- `p args` into a fresh temp of type `t`. -/
def prim1 (t : VTy) (p : VecPrim) (args : List Operand) : SM Operand := do
  let d ← fresh t "part"
  emit (.prim [d] (.vec p) args)
  pure (.local d)

def bin (op : VBin) (l : W) (a b : Operand) : SM Operand :=
  prim1 (.vec l (lanes l)) (.bin op l (lanes l)) [a, b]

/-- The `lanes l` lanes `idx` of the concatenation of the parts `srcs`. -/
def gather (l : W) (srcs : Array Operand) (idx : List Nat) : SM Operand := do
  let c := lanes l
  let t := VTy.vec l c
  let src (s : Nat) : SM Operand := match srcs[s]? with
    | some x => pure x
    | none => throw "SplitVec: a lane beyond the vector"
  match (idx.map (· / c)).eraseDups with
  | [] => throw "SplitVec: an empty shuffle"
  | [s] =>
    if idx == (List.range c).map (· + c * s) then src s
    else prim1 t (.shuffle l c (idx.map (· % c))) [← src s]
  | s0 :: s1 :: more =>
    let pick (s base other : Nat) (i : Nat) := if i / c == s then base + i % c else other
    let mut acc ← prim1 t (.shuffle2 l c (idx.map fun i => pick s0 0 (pick s1 c 0 i) i)) [← src s0, ← src s1]
    for s in more do
      acc ← prim1 t (.shuffle2 l c (idx.zipIdx.map fun (i, j) => pick s c j i)) [acc, ← src s]
    pure acc

/-- One `lookup16` of 16 indices per 16 table bytes. -/
def lookup (table : List Operand) (ix : Operand) : SM Operand := do
  let t := VTy.vec .w8 16
  let mut acc := ix
  for (q, r) in table.zipIdx do
    let i ← if r == 0 then pure ix else
      bin .sub .w8 ix (← prim1 t (.splat .w8 16) [.imm .w8 (16 * r)])
    let x ← prim1 t (.lookup 16 16) [q, i]
    acc ← if r == 0 then pure x else bin .or .w8 acc x
  pure acc

def fold1 (f : Operand → Operand → SM Operand) : List Operand → SM Operand
  | [] => throw "SplitVec: a vector without parts"
  | x :: xs => xs.foldlM f x

/-- `Σ masks[k] << (c k)`, the masks of `c` lanes each as `U64`s. -/
def joinMasks (c : Nat) (masks : List Operand) : SM Operand := do
  let mut acc := Operand.imm .w64 0
  for (m, k) in masks.zipIdx do
    if k == 0 then acc := m else
      let s ← fresh (.bv .w64) "mask"
      emit (.bin s .shl .w64 m (.imm .w64 (c * k)))
      let o ← fresh (.bv .w64) "mask"
      emit (.bin o .or .w64 acc (.local s))
      acc := .local o
  pure acc

/-- The result of a primitive as operands: the parts of a vector, or one scalar. `xs` are the
parts of each operand. `none`: the primitive stays as it is. -/
def prim (p : VecPrim) (xs : Array (List Operand)) : SM (Option (List (List Operand))) := do
  let x (k : Nat) : List Operand := xs[k]?.getD []
  let one (r : List Operand) : SM (Option (List (List Operand))) := pure (some [r])
  -- the same primitive on the corresponding parts
  let each (l : W) (q : VecPrim) : SM (Option (List (List Operand))) := do
    let k := (x 0).length
    unless xs.all (·.length == k) do throw s!"SplitVec: `{p.name}` of vectors of two widths"
    one (← (List.range k).mapM fun j =>
      prim1 (.vec l (lanes l)) q (xs.toList.map fun ps => ps[j]?.getD (.imm l 0)))
  let gathered (l : W) (srcs : List Operand) (n : Nat) (at_ : Nat → Nat) : SM (List Operand) :=
    (List.range (n / lanes l)).mapM fun j =>
      gather l srcs.toArray ((List.range (lanes l)).map fun i => at_ (lanes l * j + i))
  let wideMul (hi : Bool) (l : W) (n : Nat) (q : Bool → VecPrim) (acc a b : List Operand) :
      SM (Option (List (List Operand))) := do
    let w := VecPrim.dbl l
    let k := n / lanes l
    one (← (List.range k).mapM fun j => do
      let h := (if hi then k else 0) + j
      let some s := a[h / 2]? | throw "SplitVec: a product beyond the vector"
      let some t := b[h / 2]? | throw "SplitVec: a product beyond the vector"
      prim1 (.vec w (lanes w)) (q (h % 2 == 1)) (acc[j]?.toList ++ [s, t]))
  match p with
  | .cons l n =>
    let all := xs.toList.flatten
    one (← (List.range (n / lanes l)).mapM fun j =>
      prim1 (.vec l (lanes l)) (.cons l (lanes l)) ((all.drop (lanes l * j)).take (lanes l)))
  | .splat l n => do
    let s ← prim1 (.vec l (lanes l)) (.splat l (lanes l)) (x 0)
    one (List.replicate (n / lanes l) s)
  | .bin op l _ => each l (.bin op l (lanes l))
  | .not l _ => each l (.not l (lanes l))
  | .shift op l _ k => each l (.shift op l (lanes l) k)
  | .blend l _ => each l (.blend l (lanes l))
  | .popcount l _ => each l (.popcount l (lanes l))
  | .eor3 _ => each .w64 (.eor3 2)
  | .rax1 _ => each .w64 (.rax1 2)
  | .xar _ k => each .w64 (.xar 2 k)
  | .bcax _ => each .w64 (.bcax 2)
  | .cast _ _ l2 _ => do
    one (← (x 0).mapM fun a => do
      let .cast l .. := p | throw "SplitVec: cast"
      prim1 (.vec l2 (lanes l2)) (.cast l (lanes l) l2 (lanes l2)) [a])
  | .mulLane r l _ idx => do
    let some b := (x 1)[idx / lanes l]? | throw "SplitVec: a lane beyond the vector"
    one (← (x 0).mapM fun a => prim1 (.vec l (lanes l)) (.mulLane r l (lanes l) (idx % lanes l)) [a, b])
  | .mulAcc sub l _ none => each l (.mulAcc sub l (lanes l) none)
  | .mulAcc sub l _ (some idx) => do
    let some b := (x 2)[idx / lanes l]? | throw "SplitVec: a lane beyond the vector"
    one (← ((x 0).zip (x 1)).mapM fun (c, a) =>
      prim1 (.vec l (lanes l)) (.mulAcc sub l (lanes l) (some (idx % lanes l))) [c, a, b])
  | .mulWide hi l n => wideMul hi l n (fun h => .mulWide h l (lanes l)) [] (x 0) (x 1)
  | .mulWideS false hi l n => wideMul hi l n (fun h => .mulWideS false h l (lanes l)) [] (x 0) (x 1)
  | .mulWideS true hi l n => wideMul hi l n (fun h => .mulWideS true h l (lanes l)) (x 0) (x 1) (x 2)
  | .lane l _ i => do
    let some a := (x 0)[i / lanes l]? | throw "SplitVec: a lane beyond the vector"
    one [← prim1 (.bv l) (.lane l (lanes l) (i % lanes l)) [a]]
  | .withLane l _ i => do
    one (← (x 0).zipIdx.mapM fun (a, j) =>
      if j == i / lanes l then prim1 (.vec l (lanes l)) (.withLane l (lanes l) (i % lanes l)) (a :: x 1)
      else pure a)
  | .shuffle l n idx => do one (← gathered l (x 0) n fun j => idx[j]?.getD 0)
  | .shuffle2 l n idx => do one (← gathered l (x 0 ++ x 1) n fun j => idx[j]?.getD 0)
  | .interleave3 => do one (← gathered .w8 xs.toList.flatten 48 fun j => 16 * (j % 3) + j / 3)
  | .interleave4 => do one (← gathered .w8 xs.toList.flatten 64 fun j => 16 * (j % 4) + j / 4)
  | .deinterleave3 => do
    pure (some (← (List.range 3).mapM fun k => gathered .w8 (x 0) 16 fun j => 3 * j + k))
  | .deinterleave4 => do
    pure (some (← (List.range 4).mapM fun k => gathered .w8 (x 0) 16 fun j => 4 * j + k))
  | .concat .. => one (x 0 ++ x 1)
  | .half hi _ _ =>
    let k := (x 0).length / 2
    one (if hi then (x 0).drop k else (x 0).take k)
  | .lookup .. => do one (← (x 1).mapM (lookup (x 0)))
  | .maskBits _ => do
    let t := VTy.vec .w8 16
    let w ← prim1 t (.cons .w8 16) ((List.range 16).map fun i => .imm .w8 (2 ^ (i % 8)))
    -- a lane that keeps its own bit equals the weight
    let ms ← (x 0).mapM fun a => do
      prim1 (.bv .w64) (.reduce .mask .w8 16) [← bin .eq .w8 (← bin .and .w8 a w) w]
    one [← joinMasks 16 ms]
  | .reduce .mask l _ => do
    let ms ← (x 0).mapM fun a => prim1 (.bv .w64) (.reduce .mask l (lanes l)) [a]
    one [← joinMasks (lanes l) ms]
  | .reduce .any l _ => do
    one [← prim1 (.bv .w1) (.reduce .any l (lanes l)) [← fold1 (bin .or l) (x 0)]]
  | .reduce .all l _ => do
    let bs ← (x 0).mapM fun a => prim1 (.bv .w1) (.reduce .all l (lanes l)) [a]
    one [← fold1 (fun a b => do
      let d ← fresh (.bv .w1) "all"
      emit (.bin d .and .w1 a b)
      pure (.local d)) bs]
  | .reduce op l _ => do
    let f := bin (match op with | .or => VBin.or | .max => .max | _ => .min) l
    let mut acc ← fold1 f (x 0)
    -- fold the upper half onto the lower one until one lane is left
    let mut h := lanes l / 2
    while h > 0 do
      let k := h
      let up ← gather l #[acc] ((List.range (lanes l)).map fun i => (i + k) % lanes l)
      acc ← f acc up
      h := h / 2
    one [← prim1 (.bv l) (.lane l (lanes l) 0) [acc]]
  | .tbl16 | .compress .. | .compressWide .. => pure none

/-- Does the pass rewrite this primitive (the others stay as they are)? A reduction to a lane
of 64-bit lanes needs a 64-bit minimum or maximum, which no 128-bit target here has. -/
def rewrites (p : VecPrim) : Bool :=
  let s := p.flowSig
  let wide := (s.params ++ s.results).any isWide
  match p with
  | .maskBits _ => true
  | .reduce op l _ => wide || op == .or || ((op == .max || op == .min) && l != .w64)
  | _ => wide

/-- Write the operands `src` to the locals `ds`. -/
def assign (ds : List LocalId) (src : List Operand) : SM Unit := do
  unless ds.length == src.length do throw "SplitVec: a result of another width"
  for (d, s) in ds.zip src do emit (.mov d s)

def partAddr (a : Addr) (k : Nat) : Addr := { a with offset := a.offset + 16 * k }

partial def inst (i : Inst) : SM Unit := do
  match i with
  | .prim ds (.vec p) args =>
    if !rewrites p then emit i else
    match ← prim p (← args.toArray.mapM partsOf) with
    | none => throw s!"SplitVec: `{p.name}`"
    | some rs =>
      -- the results are operands that may be parts of a destination: fresh copies first
      let mut srcs := #[]
      let dst ← flatIds ds
      for (r, d) in rs.zip ds do
        let r ← r.mapM fun o => do
          match o with
          | .local v =>
            if !dst.contains v then return o
            let some l := (← get).locals.find? (·.id == v) | return o
            let t ← fresh l.ty "copy"
            emit (.mov t o)
            pure (.local t)
          | _ => pure o
        srcs := srcs.push (d, r)
      for (d, r) in srcs do assign (← flatIds [d]) r
  | .prim ds (.scalar (.select t)) args => byPart ds (.scalar ∘ .select) t args
  | .prim ds (.ct (.ctSelect t)) args => byPart ds (.ct ∘ .ctSelect) t args
  | .prim ds (.ct (.declassify t)) args => byPart ds (.ct ∘ .declassify) t args
  | .mov d s =>
    if (← get).parts.contains d then
      for (x, y) in (← flatIds [d]).zip (← partsOf s) do emit (.mov x y)
    else emit i
  | .select d t@(.vec l _) c a b =>
    if !isWide t then emit i else
    let as_ ← partsOf a
    let bs ← partsOf b
    for (x, k) in (← flatIds [d]).zipIdx do
      emit (.select x (.vec l (lanes l)) c (as_[k]?.getD c) (bs[k]?.getD c))
  | .vload d l n a =>
    if !isWide (.vec l n) then emit i else
    for (x, k) in (← flatIds [d]).zipIdx do emit (.vload x l (lanes l) (partAddr a k))
  | .vstore l n a v =>
    if !isWide (.vec l n) then emit i else
    for (x, k) in (← partsOf v).zipIdx do emit (.vstore l (lanes l) (partAddr a k) x)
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
  /-- A primitive of another family at a vector type: the same one part by part; scalar
  operands go to every part. -/
  byPart (ds : List LocalId) (p : VTy → Prim) (t : VTy) (args : List Operand) : SM Unit := do
    match t with
    | .vec l _ =>
      if !isWide t then emit i else
      let as_ ← args.mapM partsOf
      for (d, k) in (← flatIds ds).zipIdx do
        emit (.prim [d] (p (.vec l (lanes l))) (as_.map fun ps => match ps with
          | [x] => x
          | ps => ps[k]?.getD (.imm l 0)))
    | _ => emit i
  body (xs : List Inst) : SM (List Inst) := do
    let saved := (← get).out
    modify fun s => { s with out := #[] }
    for x in xs do inst x
    let r := (← get).out
    modify fun s => { s with out := saved }
    pure r.toList

mutual
def anyPrimI (p : VecPrim → Bool) : Inst → Bool
  | .prim _ (.vec q) _ => p q
  | .block _ b | .loop _ b => anyPrimL p b
  | .ite _ t e => anyPrimL p t || anyPrimL p e
  | .switch _ _ as d => anyPrimA p as || anyPrimL p d
  | _ => false

def anyPrimL (p : VecPrim → Bool) : List Inst → Bool
  | [] => false
  | i :: is => anyPrimI p i || anyPrimL p is

def anyPrimA (p : VecPrim → Bool) : List (List Nat × List Inst) → Bool
  | [] => false
  | (_, b) :: as => anyPrimL p b || anyPrimA p as
end

/-- Can every wide vector of `f` be split? -/
def splittable (f : Func) : Bool :=
  f.locals.all (fun l => match l.ty with | .vec l n => (parts? l n).isSome | _ => true) &&
  !anyPrimL (fun p => (p matches .compress .. | .compressWide ..) && rewrites p) f.body

/-- Is there something for the pass to do in `f`? -/
def needed (f : Func) : Bool := f.locals.any (isWide ·.ty) || anyPrimL rewrites f.body

/-- `f` with its wide vectors in parts, its parameters and results among them. -/
def func (f : Func) : Except String Func := do
  let act : SM Func := do
    for l in f.locals do
      match l.ty with
      | .vec w n =>
        if !isWide l.ty then modify fun s => { s with locals := s.locals.push l } else
        let k := (parts? w n).getD 0
        let ps ← (List.range k).mapM fun j => do
          let id ← fresh (.vec w (lanes w)) s!"{l.name}_{j}"
          modify fun s => { s with locals := s.locals.map fun x => if x.id == id then { x with mutable := l.mutable } else x }
          pure id
        modify fun s => { s with parts := s.parts.insert l.id ps }
      | _ => modify fun s => { s with locals := s.locals.push l }
    let params ← flatIds f.params
    let results := f.results.flatMap fun t => match t with
      | .vec w n => if isWide t then List.replicate ((parts? w n).getD 0) (.vec w (lanes w)) else [t]
      | _ => [t]
    for x in f.body do inst x
    let s ← get
    pure { f with params, results, locals := s.locals.toList, body := s.out.toList }
  (·.1) <$> act.run { next := f.nextLocalId }

end Clever.Flow.SplitVec
