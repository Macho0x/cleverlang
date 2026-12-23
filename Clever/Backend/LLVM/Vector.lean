import Clever.Backend.LLVM.Base

namespace Clever.Backend.LLVM
open Flow

private def vec (l : W) (n : Nat) := ty (.vec l n)
private def lanes (w n : Nat) (f : Nat → Nat) :=
  "<" ++ ", ".intercalate ((List.range n).map fun i => s!"i{w} {f i}") ++ ">"
private def splat (l : W) (n v : Nat) := lanes l.bits n fun _ => v

private def shuffle (t x y : String) (idx : List Nat) : M String := do
  let mask := "<" ++ ", ".intercalate (idx.map fun i => s!"i32 {i}") ++ ">"
  bindVal s!"shufflevector {t} {x}, {t} {y}, <{idx.length} x i32> {mask}"

private def slice (l : W) (n : Nat) (hi : Bool) (a : String) :=
  shuffle (vec l n) a "poison" ((List.range (n/2)).map (· + (if hi then n/2 else 0)))

/-- A comparison wider than a register, one register at a time with each result behind an empty
`asm`: see `VecPrim.wideCompareHelper`, whose reason (LLVM keeps the whole as a vector of `i1`
and then takes it apart lane by lane) is the same here. -/
private def wideCompare (arm : Bool) (p : String) (l : W) (n : Nat) (a b : String) : M String := do
  let c := 128 / l.bits
  let t := vec l c
  let mut parts ← (List.range (n / c)).mapM fun j => do
    let half (v : String) := shuffle (vec l n) v "poison" ((List.range c).map (· + c * j))
    let r ← cast "sext" s!"<{c} x i1>" t (← bindVal s!"icmp {p} {t} {← half a}, {← half b}")
    bindVal s!"call {t} asm \"\", \"={if arm then "w" else "x"},0\"({t} {r})"
  let mut lanes := c
  while lanes < n do
    let k := lanes
    let ps := parts
    parts ← (List.range (ps.length / 2)).mapM fun j =>
      shuffle (vec l k) ps[2 * j]! ps[2 * j + 1]! (List.range (2 * k))
    lanes := 2 * lanes
  return parts[0]!

private def vbin (op : VBin) (l : W) (n : Nat) (a b : String) : M String := do
  let t := vec l n
  match op with
  | .eq | .lt | .ltS =>
    let p := if op == .eq then "eq" else if op == .lt then "ult" else "slt"
    cast "sext" s!"<{n} x i1>" t (← bindVal s!"icmp {p} {t} {a}, {b}")
  | .mulHi | .mulHiDbl | .mulHiDblRound =>
    let w := 2*l.bits
    let wide := s!"<{n} x i{w}>"
    let ext := if op == .mulHi then "zext" else "sext"
    let x ← cast ext t wide a
    let y ← cast ext t wide b
    let mut p ← bindVal s!"mul {wide} {x}, {y}"
    if op == .mulHiDblRound then
      p ← bindVal s!"add {wide} {p}, {lanes w n fun _ => 2^(l.bits-2)}"
    let k := if op == .mulHi then l.bits else l.bits-1
    let high ← bindVal s!"ashr {wide} {p}, {lanes w n fun _ => k}"
    let trunc ← cast "trunc" wide t high
    if op == .mulHi then return trunc
    let over ← bindVal s!"icmp sgt {wide} {high}, {lanes w n fun _ => l.minBits-1}"
    bindVal s!"select <{n} x i1> {over}, {t} {splat l n (l.minBits-1)}, {t} {trunc}"
  | .add | .sub | .mul | .and | .or | .xor =>
    let instr := match op with
      | .add => "add" | .sub => "sub" | .mul => "mul" | .and => "and" | .or => "or" | _ => "xor"
    bindVal s!"{instr} {t} {a}, {b}"
  | .min | .max | .minS | .maxS | .addSat | .subSat | .addSatS | .subSatS =>
    let instr := match op with
      | .min => "umin" | .max => "umax" | .minS => "smin" | .maxS => "smax"
      | .addSat => "uadd.sat" | .subSat => "usub.sat" | .addSatS => "sadd.sat" | _ => "ssub.sat"
    intrinsic s!"{instr}.v{n}{l}" t [(t,a),(t,b)]

private def vshift (op : VShift) (l : W) (n k : Nat) (a : String) : M String := do
  let t := vec l n
  let amt := splat l n k
  match op with
  | .rotl | .rotr =>
    let instr := if op == .rotl then "fshl" else "fshr"
    intrinsic s!"{instr}.v{n}{l}" t [(t,a),(t,a),(t,amt)]
  | _ =>
    let instr := if op == .shl then "shl" else if op == .shr then "lshr" else "ashr"
    bindVal s!"{instr} {t} {a}, {amt}"

/-- The mask of byte lanes that hold 0 or their weight `2^(i%8)` (arm64). Repeated pairwise
sums pack a group of eight disjoint bits per byte. Consume two registers per step while there
is a pair. -/
private def packMask (n : Nat) (y : String) : M String := do
  let t := vec .w8 16
  let mut chunks ← (List.range (n/16)).mapM fun i =>
    shuffle (vec .w8 n) y "poison" ((List.range 16).map (· + 16*i))
  for _ in [:3] do
    chunks ← (List.range ((chunks.length+1)/2)).mapM fun i => do
      let a := chunks[2*i]!
      intrinsic "aarch64.neon.addp.v16i8" t [(t,a),(t,chunks.getD (2*i+1) a)]
  let pair ← cast "bitcast" t "<2 x i64>" chunks[0]!
  let lo ← bindVal s!"extractelement <2 x i64> {pair}, i32 0"
  if n == 64 then return lo
  bindVal s!"and i64 {lo}, {2^n-1}"

/-- On the little-endian targets lane zero corresponds to the low bit. -/
private def mask64 (arm : Bool) (n : Nat) (bits : String) : M String := do
  if arm && [16,32,64].contains n then
    let x ← cast "sext" s!"<{n} x i1>" (vec .w8 n) bits
    return ← packMask n (← vbin .and .w8 n x (lanes 8 n fun i => 2^(i%8)))
  resize n 64 (← cast "bitcast" s!"<{n} x i1>" s!"i{n}" bits)

/-- `laneMask` of byte lanes that are 0 or all ones, on arm64: the weights go straight on. -/
def knownMask (n : Nat) (a : String) : M String := do
  let y ← vbin .and .w8 n a (lanes 8 n fun i => 2^(i%8))
  packMask n y

private def reduce (arm : Bool) (op : VRed) (l : W) (n : Nat) (a : String) : M String := do
  let t := vec l n
  match op with
  | .mask => mask64 arm n (← bindVal s!"icmp slt {t} {a}, zeroinitializer")
  | .any | .all =>
    let cmp ← bindVal s!"icmp ne {t} {a}, zeroinitializer"
    let fn := if op == .any then "or" else "and"
    intrinsic s!"vector.reduce.{fn}.v{n}i1" "i1" [(s!"<{n} x i1>",cmp)]
  | _ =>
    let fn := if op == .max then "umax" else if op == .min then "umin" else "or"
    intrinsic s!"vector.reduce.{fn}.v{n}{l}" (toString l) [(t,a)]

private def table (arm : Bool) (level : Nat) (tn n : Nat) (a b : String) : M String := do
  -- A TBL zeroes out-of-range indices, matching public lookup exactly.
  -- Each chunk of indices addresses the entire table, even for TBL4.
  if arm && [16,32,48,64].contains tn && [16,32,64].contains n then
    let t := vec .w8 16
    let parts (v : String) (size : Nat) := (List.range (size/16)).mapM fun i =>
      shuffle (vec .w8 size) v "poison" ((List.range 16).map (· + 16*i))
    let tbl ← parts a tn
    let idx ← parts b n
    let lanes ← idx.mapM fun v =>
      intrinsic s!"aarch64.neon.tbl{tn/16}.v16i8" t ((tbl ++ [v]).map (t, ·))
    if n == 16 then return lanes[0]!
    let lo ← shuffle t lanes[0]! lanes[1]! (List.range 32)
    if n == 32 then return lo
    let hi ← shuffle t lanes[2]! lanes[3]! (List.range 32)
    return ← shuffle (vec .w8 32) lo hi (List.range 64)
  -- PSHUFB (128 bits from x86-64-v2, 256 from v3) reads the low four bits of an index and gives
  -- 0 when its top bit is set: `0x70` added with saturation sets it for every index of 16 or more.
  if !arm && level ≥ 2 && [16,32,48,64].contains tn && [16,32,64].contains n then
    let c := if level ≥ 3 && n ≥ 32 then 32 else 16
    let t := vec .w8 c
    let name := if c == 32 then "x86.avx2.pshuf.b" else "x86.ssse3.pshuf.b.128"
    let regs ← (List.range (tn/16)).mapM fun r =>
      shuffle (vec .w8 tn) a "poison" ((List.range c).map (· % 16 + 16*r))
    let mut parts ← (List.range (n/c)).mapM fun j => do
      let idx ← shuffle (vec .w8 n) b "poison" ((List.range c).map (· + c*j))
      let mut acc := ""
      for (q, r) in regs.zipIdx do
        let i ← if r == 0 then pure idx else vbin .sub .w8 c idx (splat .w8 c (16*r))
        let i ← intrinsic s!"uadd.sat.v{c}i8" t [(t,i),(t,splat .w8 c 0x70)]
        let x ← intrinsic name t [(t,q),(t,i)]
        acc ← if r == 0 then pure x else vbin .or .w8 c acc x
      pure acc
    let mut lanes := c
    while lanes < n do
      let k := lanes
      let ps := parts
      parts ← (List.range (ps.length / 2)).mapM fun j =>
        shuffle (vec .w8 k) ps[2*j]! ps[2*j+1]! (List.range (2*k))
      lanes := 2 * lanes
    return parts[0]!
  let t := vec .w8 n
  let mut out := "poison"
  for i in [:n] do
    let k ← bindVal s!"extractelement {t} {b}, i32 {i}"
    let x ← bindVal s!"extractelement <{tn} x i8> {a}, i8 {k}"
    let ok ← bindVal s!"icmp ult i8 {k}, {tn}"
    let byte ← bindVal s!"select i1 {ok}, i8 {x}, i8 0"
    out ← bindVal s!"insertelement {t} {out}, i8 {byte}, i32 {i}"
  return out

/-- Secret lookup indexes never participate in an address. TBL on arm64,
PSHUFB from x86-64-v2, or sixteen fixed broadcasts and vector equality masks on baseline x86. -/
private def tbl16 (arm : Bool) (level : Nat) (a b : String) : M String := do
  let t := vec .w8 16
  if arm then return ← intrinsic "aarch64.neon.tbl1.v16i8" t [(t,a),(t,b)]
  if level ≥ 2 then
    let i ← intrinsic "uadd.sat.v16i8" t [(t,b),(t,splat .w8 16 0x70)]
    return ← intrinsic "x86.ssse3.pshuf.b.128" t [(t,a),(t,i)]
  let mut x := "zeroinitializer"
  for i in [:16] do
    let lane ← shuffle t a "poison" (List.replicate 16 i)
    let hit ← vbin .eq .w8 16 b (splat .w8 16 i)
    x ← vbin .or .w8 16 x (← vbin .and .w8 16 lane hit)
  return x

/-- Stable vector compaction with fixed shuffles only, including for secret
masks. A kept lane moves left by the number of discarded predecessors.
Consume the distance bits low to high. After k stages each live position
is its final rank plus its distance rounded down to a multiple of 2^k,
so the live lanes stay strictly ordered and never collide. -/
private def compress (l : W) (n : Nat) (a b : String) : M (List String) := do
  let t := vec l n
  let mask ← resize 64 n b
  let bits ← cast "bitcast" s!"i{n}" s!"<{n} x i1>" mask
  let keep ← cast "sext" s!"<{n} x i1>" t bits
  let mut gaps ← vbin .add l n keep (splat l n 1)
  for i in [:Nat.log2 n] do
    let k := 2^i
    let right ← shuffle t "zeroinitializer" gaps ((List.range n).map (· + (n-k)))
    gaps ← vbin .add l n gaps right
  let mut x ← vbin .and l n a keep
  gaps ← vbin .and l n gaps keep
  for i in [:Nat.log2 n] do
    let k := 2^i
    let bit ← vbin .and l n gaps (splat l n k)
    let stay ← vbin .eq l n bit "zeroinitializer"
    let step (v : String) : M String := do
      let fixed ← vbin .and l n v stay
      let moved ← vbin .xor l n v fixed
      let left ← shuffle t moved "zeroinitializer" ((List.range n).map (· + k))
      vbin .or l n fixed left
    x ← step x
    gaps ← step gaps
  let count ← intrinsic s!"ctpop.i{n}" s!"i{n}" [(s!"i{n}",mask)]
  return [x, ← resize n 64 count]

private def wideProduct (sg acc hi : Bool) (l : W) (n : Nat) (args : List String) : M String := do
  let wide := vec (VecPrim.dbl l) (n/2)
  let widen (a : String) : M String := do
    cast (if sg then "sext" else "zext") (vec l (n/2)) wide (← slice l n hi a)
  let k := if acc then 1 else 0
  let p ← bindVal s!"mul {wide} {← widen args[k]!}, {← widen args[k+1]!}"
  if acc then bindVal s!"add {wide} {args[0]!}, {p}" else return p

/-- `LaneBound.Test` on the vector `a`: one lane compare and its mask against zero. -/
def laneTest (r : LaneBound.Reduction) (t : LaneBound.Test) (a : String) : M String := do
  let hit ← bindVal s!"icmp {if r.isMax then "uge" else "ult"} {vec .w8 r.lanes} {a}, {splat .w8 r.lanes t.bound}"
  let bits ← cast "bitcast" s!"<{r.lanes} x i1>" s!"i{r.lanes}" hit
  bindVal s!"icmp {if t.negate then "eq" else "ne"} i{r.lanes} {bits}, 0"

def vector (arm : Bool) (level : Nat) (op : VecPrim) (args : List String) : M (List String) := do
  let a := args[0]!
  let b := args.getD 1 ""
  let c := args.getD 2 ""
  match op with
  | .cons l n =>
    let mut x := "poison"
    for (v,i) in args.zipIdx do x ← bindVal s!"insertelement {vec l n} {x}, {l} {v}, i32 {i}"
    return [x]
  | .splat l n =>
    let x ← bindVal s!"insertelement {vec l n} poison, {l} {a}, i32 0"
    return [← shuffle (vec l n) x "poison" (List.replicate n 0)]
  | .bin instr l n =>
    if VecPrim.isWideCompare instr l n then
      return [← wideCompare arm (if instr == .eq then "eq" else if instr == .lt then "ult" else "slt") l n a b]
    return [← vbin instr l n a b]
  | .mulLane rnd l n idx =>
    let y ← shuffle (vec l n) b "poison" (List.replicate n idx)
    return [← vbin (if rnd then .mulHiDblRound else .mul) l n a y]
  | .mulAcc sub l n idx =>
    let y ← match idx with
      | some i => shuffle (vec l n) c "poison" (List.replicate n i)
      | none => pure c
    return [← vbin (if sub then .sub else .add) l n a (← vbin .mul l n b y)]
  | .not l n => return [← vbin .xor l n a (splat l n l.mask)]
  | .shift instr l n k => return [← vshift instr l n k a]
  | .mulWide hi l n => return [← wideProduct false false hi l n args]
  | .mulWideS acc hi l n => return [← wideProduct true acc hi l n args]
  | .lane l n i => return [← bindVal s!"extractelement {vec l n} {a}, i32 {i}"]
  | .withLane l n i => return [← bindVal s!"insertelement {vec l n} {a}, {l} {b}, i32 {i}"]
  | .shuffle l n idx => return [← shuffle (vec l n) a "poison" idx]
  | .shuffle2 l n idx => return [← shuffle (vec l n) a b idx]
  | .cast l n w m => return [← cast "bitcast" (vec l n) (vec w m) a]
  | .eor3 n => return [← vbin .xor .w64 n (← vbin .xor .w64 n a b) c]
  | .rax1 n => return [← vbin .xor .w64 n a (← vshift .rotl .w64 n 1 b)]
  | .xar n k => return [← vshift .rotr .w64 n k (← vbin .xor .w64 n a b)]
  | .bcax n =>
    let inv ← vbin .xor .w64 n c (splat .w64 n W.w64.mask)
    return [← vbin .xor .w64 n a (← vbin .and .w64 n b inv)]
  | .lookup tn n => return [← table arm level tn n a b]
  | .tbl16 => return [← tbl16 arm level a b]
  | .deinterleave3 | .deinterleave4 =>
    let k := op.flowSig.results.length
    (List.range k).mapM fun j =>
      shuffle (vec .w8 (k*16)) a "poison" ((List.range 16).map fun i => k*i+j)
  | .interleave3 | .interleave4 =>
    let k := args.length
    let mut out := "poison"
    for i in [:16*k] do
      let x ← bindVal s!"extractelement <16 x i8> {args[i%k]!}, i32 {i/k}"
      out ← bindVal s!"insertelement <{16*k} x i8> {out}, i8 {x}, i32 {i}"
    return [out]
  | .reduce r l n => return [← reduce arm r l n a]
  | .blend l n =>
    let diff ← vbin .xor l n b c
    return [← vbin .xor l n c (← vbin .and l n a diff)]
  | .popcount l n => return [← intrinsic s!"ctpop.v{n}{l}" (vec l n) [(vec l n,a)]]
  | .concat l n => return [← shuffle (vec l n) a b (List.range (n*2))]
  | .half hi l n => return [← slice l n hi a]
  | .compress n => compress .w8 n a b
  | .compressWide l n => compress l n a b
  | .maskBits n =>
    let v ← vbin .and .w8 n a (lanes 8 n fun i => 2^(i%8))
    return [← mask64 arm n (← bindVal s!"icmp ne {vec .w8 n} {v}, zeroinitializer")]

end Clever.Backend.LLVM
