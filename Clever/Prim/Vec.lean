import Clever.Prim.Base
import Clever.Prim.Hw

/-!
# Clever.Prim.Vec — vector primitives (SPEC-v1 §7)

Owner: Vector. Every operation on `Vec<T, N>` except the loads and stores (which touch
memory and are `Core.SliceOp.vload` / `vstore`) is a primitive of this family: pure, total,
never traps. `eval` is **the reference semantics**; `emitC` (C vector extensions, hardware
intrinsics only inside `#if` blocks with the portable expression as the other arm) and
`emitLean` are tested against it per primitive (`tests/vec/run.sh`).

Direct Wasm selects supported 128-bit operations in `Backend/WasmIsel.lean` and
uses `Flow/Scalarize.lean` for the other vector operations.
-/

namespace Clever

open Clever.Flow (W VTy LocalId Operand)
open Clever.Prim

/-- Lanewise binary operations. -/
inductive VBin where
  | add | sub | mul | and | or | xor
  /-- All ones if equal / unsigned less, else 0. -/
  | eq | lt
  /-- High half of the unsigned lane product (`T <= U32`). -/
  | mulHi
  /-- Lanes read as two's complement: `sat((2ab) >> bits)`, and the rounding form
  `sat((2ab + 2^(bits-1)) >> bits)` (`T` is `U16` or `U32`). -/
  | mulHiDbl | mulHiDblRound
  /-- All ones if less, the lanes read as two's complement. -/
  | ltS
  /-- The smaller / larger lane, unsigned, and with the lanes read as two's complement. -/
  | min | max | minS | maxS
  /-- Saturating sum and difference: clamped to `0 .. 2^bits - 1`, and (`addSatS`,
  `subSatS`) with the lanes read as two's complement, clamped to
  `-2^(bits-1) .. 2^(bits-1) - 1`. -/
  | addSat | subSat | addSatS | subSatS
  deriving Repr, BEq, Inhabited

/-- Reductions of a vector to a scalar. -/
inductive VRed where
  /-- `anyNonZero` / `allNonZero`: is some lane / every lane non-zero (a `Bool`). -/
  | any | all
  /-- `orLanes` / `maxLane` / `minLane`: the bitwise or, the unsigned maximum and the
  unsigned minimum of the lanes (a lane). -/
  | or | max | min
  /-- `laneMask`: bit `i` of the `U64` result is the top bit of lane `i`; the bits from
  `n` on are 0. -/
  | mask
  deriving Repr, BEq, Inhabited

/-- Lanewise operations with a constant amount `k < bits`. -/
inductive VShift where
  | shl | shr | sar | rotl | rotr
  deriving Repr, BEq, Inhabited

/-- The vector primitives. `l` is the lane width and `n` the lane count of the (first)
operand. Constant arguments (shift amounts, lane and shuffle indices) are part of the
primitive. -/
inductive VecPrim where
  /-- `Vec<T,N>(e0, .., eN-1)`: `n` scalars to a vector, lane 0 first. -/
  | cons (l : W) (n : Nat)
  /-- `Vec<T,N>.splat(x)`. -/
  | splat (l : W) (n : Nat)
  | bin (op : VBin) (l : W) (n : Nat)
  /-- Wrapping multiply, or signed saturating rounding doubling multiply-high, using
  one compile-time lane of the second operand for every product. -/
  | mulLane (roundHigh : Bool) (l : W) (n idx : Nat)
  /-- Wrapping `acc ± a * b`. When `lane` is present, broadcast that lane of `b`. -/
  | mulAcc (sub : Bool) (l : W) (n : Nat) (lane : Option Nat)
  /-- `~a`. -/
  | not (l : W) (n : Nat)
  | shift (op : VShift) (l : W) (n : Nat) (k : Nat)
  /-- `mulWideLo` / `mulWideHi`: full products of lanes `0..n/2-1` / `n/2..n-1`, as
  `n/2` lanes of twice the width. -/
  | mulWide (hi : Bool) (l : W) (n : Nat)
  /-- Signed products of one half, sign-extended into twice-wide lanes. With `accumulate`,
  add them to the wide accumulator modulo the wide lane width. -/
  | mulWideS (accumulate hi : Bool) (l : W) (n : Nat)
  /-- `a.lane(i)`. -/
  | lane (l : W) (n : Nat) (i : Nat)
  /-- `a.withLane(i, x)`. -/
  | withLane (l : W) (n : Nat) (i : Nat)
  /-- `a.shuffle(i0, ..)`: result lane `j` is lane `idx[j]` of `a`. -/
  | shuffle (l : W) (n : Nat) (idx : List Nat)
  /-- `shuffle2(a, b, i0, ..)`: an index `< n` picks from `a`, `n..2n-1` from `b`. -/
  | shuffle2 (l : W) (n : Nat) (idx : List Nat)
  /-- `Vec<U,M>.from(a)`: reinterpret the little-endian byte image as `n2` lanes of `l2`. -/
  | cast (l : W) (n : Nat) (l2 : W) (n2 : Nat)
  /-- `eor3(a, b, c) = a ^ b ^ c` on U64 vectors. -/
  | eor3 (n : Nat)
  /-- `rax1(a, b) = a ^ rotl(b, 1)`. -/
  | rax1 (n : Nat)
  /-- `xar(a, b, k) = rotr(a ^ b, k)`. -/
  | xar (n k : Nat)
  /-- `bcax(a, b, c) = a ^ (b & ~c)`. -/
  | bcax (n : Nat)
  /-- `lookup16` / `lookup32` / `lookup64` `(table, idx)`: a byte-table lookup with indices
  computed at run time. `table` is a `Vec<U8, tn>` (`tn` is 16, 32 or 64), `idx` and the
  result are `Vec<U8, n>`: result lane `j` is table lane `idx[j]` when `idx[j] < tn`, and 0
  otherwise. -/
  | lookup (tn : Nat) (n : Nat)
  /-- `tbl16(table, idx)` on `Vec<U8, 16>`: the value of `lookup16` (result lane `j` is table
  lane `idx[j]` when `idx[j] < 16`, and 0 otherwise), by a lowering that reads the table at no
  address and takes no branch that depends on `idx` on any target. `Core/Secrecy.lean` accepts
  secret operands here and not in `lookup16`; every lowering of this primitive must keep that
  property, whatever the labels of one program are (they are erased before Flow). -/
  | tbl16
  /-- `deinterleave3(w)`: the three byte streams of a `Vec<U8, 48>`: results `a`, `b`, `c`
  (`Vec<U8, 16>` each) with `a[i] = w[3i]`, `b[i] = w[3i+1]`, `c[i] = w[3i+2]`. -/
  | deinterleave3
  /-- `interleave4(a, b, c, d)`: four `Vec<U8, 16>` to one `Vec<U8, 64>` whose lane `4i + k`
  is lane `i` of the `k`-th operand. -/
  | interleave4
  /-- `deinterleave4(w)`: the four byte streams of a `Vec<U8, 64>`: results `a`, `b`, `c`,
  `d` (`Vec<U8, 16>` each) with `a[i] = w[4i]`, `b[i] = w[4i+1]`, `c[i] = w[4i+2]`,
  `d[i] = w[4i+3]`: the inverse of `interleave4`. -/
  | deinterleave4
  /-- `interleave3(a, b, c)`: three `Vec<U8, 16>` to one `Vec<U8, 48>` whose lane `3i + k`
  is lane `i` of the `k`-th operand: the inverse of `deinterleave3`. -/
  | interleave3
  /-- `anyNonZero(a)`, `allNonZero(a)`, `orLanes(a)`, `maxLane(a)`, `minLane(a)`,
  `laneMask(a)`: all lanes to one scalar. -/
  | reduce (op : VRed) (l : W) (n : Nat)
  /-- `blend(m, a, b)`: every bit of the result is the bit of `a` where the bit of `m` is
  set, and the bit of `b` where it is clear: `(m & a) | (~m & b)`. -/
  | blend (l : W) (n : Nat)
  /-- `countBits(a)`: every lane becomes the number of its set bits. -/
  | popcount (l : W) (n : Nat)
  /-- `concat(a, b)`: two vectors of `n` lanes to one of `2n`: the lanes of `a`, then the
  lanes of `b`. -/
  | concat (l : W) (n : Nat)
  /-- `lowHalf(a)` / `highHalf(a)`: lanes `0 .. n/2-1` / `n/2 .. n-1` of a vector of `n`
  lanes. -/
  | half (hi : Bool) (l : W) (n : Nat)
  /-- `compressLanes(v, keep)`: the lanes `i` of a `Vec<U8, n>` whose bit `i` of the `U64`
  `keep` is set, moved in order to the low lanes; the other lanes are 0. The second result
  is their number, the population count of `keep`'s low `n` bits. -/
  | compress (n : Nat)
  /-- `compressU16` / `compressU32`: stable compaction of a vector followed by
  zero lanes, and the number of lanes kept. Both inputs may be secret. -/
  | compressWide (l : W) (n : Nat)
  /-- `maskBits(a)`: bit `i` of the `U64` result is bit `i % 8` of byte lane `i` of a
  `Vec<U8, n>` (`n` is 16, 32 or 64); the bits from `n` on are 0. On lanes that are 0 or
  0xFF it is `laneMask`; it costs no test of the top bit. -/
  | maskBits (n : Nat)
  deriving Repr, BEq, Inhabited

namespace VecPrim

/-- Reserved function names (call form). Operators and methods are not identifiers a user
could declare, so they are not listed. -/
def names : List String :=
  ["mulWideLo", "mulWideHi", "mulWideSLo", "mulWideSHi", "mlaWideSLo", "mlaWideSHi",
   "mulHiDbl", "mulHiDblRound", "mla", "mls", "mulLane",
   "mlaLane", "mlsLane", "mulHiDblRoundLane", "sar", "shuffle2",
   "eor3", "rax1", "xar", "bcax", "lookup16", "lookup32", "lookup64", "tbl16", "deinterleave3", "interleave4",
   "deinterleave4", "interleave3",
   "anyNonZero", "allNonZero", "orLanes", "maxLane", "minLane", "laneMask",
   "blend", "min", "max", "minS", "maxS", "addSat", "subSat", "addSatS", "subSatS",
   "countBits", "concat", "lowHalf", "highHalf", "compressLanes", "compressU16", "compressU32", "maskBits"]

/-- Method names handled by `VecPrim` under `.method` dispatch. -/
def methodNames : List String :=
  ["eq", "lt", "ltS", "lane", "withLane", "shuffle"]

def binName : VBin → String
  | .add => "+%" | .sub => "-%" | .mul => "*%" | .and => "&" | .or => "|" | .xor => "^"
  | .eq => "eq" | .lt => "lt" | .mulHi => "mulHi" | .mulHiDbl => "mulHiDbl"
  | .mulHiDblRound => "mulHiDblRound"
  | .ltS => "ltS" | .min => "min" | .max => "max" | .minS => "minS" | .maxS => "maxS"
  | .addSat => "addSat" | .subSat => "subSat" | .addSatS => "addSatS" | .subSatS => "subSatS"

def redName : VRed → String
  | .any => "anyNonZero" | .all => "allNonZero" | .or => "orLanes" | .max => "maxLane"
  | .min => "minLane" | .mask => "laneMask"

/-- The lanewise functions of two vectors written `f(a, b)` and defined on every lane type. -/
def binFns : List (String × VBin) :=
  [("min", .min), ("max", .max), ("minS", .minS), ("maxS", .maxS), ("addSat", .addSat),
   ("subSat", .subSat), ("addSatS", .addSatS), ("subSatS", .subSatS)]

def redFns : List (String × VRed) :=
  [VRed.any, .all, .or, .max, .min, .mask].map fun r => (redName r, r)

def shiftName : VShift → String
  | .shl => "<<" | .shr => ">>" | .sar => "sar" | .rotl => "rotl" | .rotr => "rotr"

def name : VecPrim → String
  | .cons .. => "Vec" | .splat .. => "splat" | .bin op .. => binName op | .not .. => "~"
  | .mulLane roundHigh .. => if roundHigh then "mulHiDblRoundLane" else "mulLane"
  | .mulAcc sub _ _ idx => (if sub then "mls" else "mla") ++ (if idx.isSome then "Lane" else "")
  | .shift op .. => shiftName op
  | .mulWide hi .. => if hi then "mulWideHi" else "mulWideLo"
  | .mulWideS acc hi .. => (if acc then "mlaWideS" else "mulWideS") ++ (if hi then "Hi" else "Lo")
  | .lane .. => "lane" | .withLane .. => "withLane" | .shuffle .. => "shuffle"
  | .shuffle2 .. => "shuffle2" | .cast .. => "from" | .eor3 _ => "eor3" | .rax1 _ => "rax1"
  | .xar .. => "xar" | .bcax _ => "bcax" | .lookup tn _ => s!"lookup{tn}"
  | .tbl16 => "tbl16"
  | .deinterleave3 => "deinterleave3" | .interleave4 => "interleave4"
  | .deinterleave4 => "deinterleave4" | .interleave3 => "interleave3"
  | .reduce op .. => redName op | .blend .. => "blend" | .popcount .. => "countBits"
  | .concat .. => "concat" | .half hi .. => if hi then "highHalf" else "lowHalf"
  | .compress _ => "compressLanes"
  | .compressWide l _ => s!"compressU{l.bits}"
  | .maskBits _ => "maskBits"

/-- Flow width ↦ Core width (lanes are never `w1`). -/
def cw : W → Core.Width
  | .w8 | .w1 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64 | .w128 => .w128

/-- The width with twice the bits. -/
def dbl : W → W
  | .w1 | .w8 => .w16 | .w16 => .w32 | .w32 => .w64 | .w64 | .w128 => .w128

private def vty (l : W) (n : Nat) : Core.Ty := .vec (cw l) n

private def vecOf? (a : ArgInfo) : Option (W × Nat) :=
  match a.ty with
  | some (.vec l n) => some (wOf l, n)
  | _ => none

private def tyName (a : ArgInfo) : String :=
  match a.ty with
  | some t => toString t
  | none => "an integer literal"

private abbrev R := Option (Except String (Typing VecPrim))

private def ok (p : VecPrim) (argTys : List Core.Ty) (ret : Core.Ty) : R :=
  some (.ok { prim := p, argTys, constArgs := argTys.map fun _ => false, ret })

/-- Like `ok`, with the arguments that are compile-time constants marked. -/
private def okC (p : VecPrim) (argTys : List Core.Ty) (ret : Core.Ty) (consts : List Bool) : R :=
  some (.ok { prim := p, argTys, constArgs := consts, ret })

private def err (m : String) : R := some (.error m)

/-- The values of constant arguments, all `< bound`. -/
private def constsBelow (as : List ArgInfo) (bound : Nat) (what : String) :
    Except String (List Nat) :=
  as.mapM fun a => match a.const with
    | some k =>
      if k < bound then .ok k else .error s!"{what} {k} is out of range (must be < {bound})"
    | none => .error s!"{what} must be a literal or a `const`"

/-- The two-vector forms: both operands have the same vector type. `none` if neither
operand is a vector. -/
private def same2 (args : List ArgInfo) (what : String) (k : W → Nat → R) : R :=
  match args with
  | [a, b] =>
    match vecOf? a, vecOf? b with
    | some (l, n), some (l2, n2) =>
      if l == l2 && n == n2 then k l n
      else err s!"type mismatch: {what} needs two vectors of the same type, found {tyName a} and {tyName b}"
    | some _, none | none, some _ =>
      err s!"{what} needs two vectors of the same type, found {tyName a} and {tyName b}; there is no implicit splat (write `Vec<T, N>.splat(x)`)"
    | none, none => none
  | _ => err s!"{what} takes 2 arguments, got {args.length}"

private def binOp (args : List ArgInfo) (op : VBin) : R :=
  same2 args s!"`{binName op}`" fun l n =>
    let t := vty l n
    match op with
    | .mulHi =>
      if l.bits ≤ 32 then ok (.bin op l n) [t, t] t
      else err s!"`mulHi` on a vector needs lanes of at most 32 bits, found {t}"
    | .mulHiDbl | .mulHiDblRound =>
      if l == .w16 || l == .w32 then ok (.bin op l n) [t, t] t
      else err s!"`{binName op}` needs U16 or U32 lanes, found {t}"
    | _ => ok (.bin op l n) [t, t] t

private def shiftOp (args : List ArgInfo) (op : VShift) : R :=
  match args with
  | [a, k] =>
    match vecOf? a with
    | some (l, n) =>
      match constsBelow [k] l.bits s!"the amount of `{shiftName op}` on a vector" with
      | .ok [k] => okC (.shift op l n k) [vty l n, .uint (cw l)] (vty l n) [false, true]
      | .ok _ => err "internal error: shift amount"
      | .error m => err m
    | none => if op == .sar then err s!"`sar` needs a vector, found {tyName a}" else none
  | _ => err s!"`{shiftName op}` takes 2 arguments, got {args.length}"

private def vecWidthOk (l : W) (n : Nat) : Bool :=
  let bits := l.bits * n
  bits == 128 || bits == 256 || bits == 512

private def sha3 (name : String) (args : List ArgInfo) (arity : Nat)
    (finish : Nat → Core.Ty → R) : R :=
  if args.length != arity then err s!"`{name}` takes {arity} arguments, got {args.length}"
  else
    let bad := err s!"`{name}` needs matching U64 vectors{if name == "eor3" then " or U64 scalars" else ""}, found {", ".intercalate (args.map tyName)}"
    match args.head?.bind vecOf? with
    | some (.w64, n) =>
      let t := vty .w64 n
      if vecWidthOk .w64 n && args.all (fun a => a.ty == some t) then finish n t else bad
    | _ => bad

private def sha3Op (name : String) (args : List ArgInfo) (p : Nat → VecPrim) (arity : Nat) : R :=
  sha3 name args arity fun n t => ok (p n) (List.replicate arity t) t

private def hasVec (args : List ArgInfo) : Bool := args.any fun a => (vecOf? a).isSome

/-- Multiply forms over matching U16 or U32 vectors. -/
private def mulForm (name : String) (args : List ArgInfo) : R :=
  let indexed := name.endsWith "Lane"
  let acc := name.startsWith "mla" || name.startsWith "mls"
  let arity := if acc then 3 else 2
  let count := arity + (if indexed then 1 else 0)
  if args.length != count then err s!"`{name}` takes {count} arguments, got {args.length}"
  else
    let vals := args.take arity
    match vals.head?.bind vecOf? with
    | some (l, n) =>
      if (l == .w16 || l == .w32) && vecWidthOk l n &&
          vals.all (fun a => vecOf? a == some (l, n)) then
        let t := vty l n
        let ts := List.replicate arity t
        let sub := name.startsWith "mls"
        if indexed then
          match constsBelow (args.drop arity) n "the lane index" with
          | .ok [i] =>
            let p := if acc then .mulAcc sub l n (some i)
                else .mulLane (name == "mulHiDblRoundLane") l n i
            okC p (ts ++ [.u64]) t (List.replicate arity false ++ [true])
          | .ok _ => err "internal error: lane index"
          | .error m => err m
        else ok (.mulAcc sub l n none) ts t
      else err s!"`{name}` needs matching Vec<U16, 8> or Vec<U32, 4> operands, or their 256- or 512-bit forms"
    | none => err s!"`{name}` needs matching Vec<U16, 8> or Vec<U32, 4> operands, or their 256- or 512-bit forms"

private def signedWideForm (name : String) (args : List ArgInfo) : R :=
  let acc := name.startsWith "mla"
  let count := if acc then 3 else 2
  if args.length != count then err s!"`{name}` takes {count} arguments, got {args.length}"
  else
    let operands := args.drop (if acc then 1 else 0)
    let bad := err s!"`{name}` needs matching Vec<U16, 8> or Vec<U32, 4> multiplicands, or their 256- or 512-bit forms"
    match operands.head?.bind vecOf? with
    | some (l, n) =>
      if (l == .w16 || l == .w32) && vecWidthOk l n &&
          operands.all (fun a => vecOf? a == some (l, n)) then
        let wide := vty (dbl l) (n / 2)
        let narrow := vty l n
        if acc && (args.head?.bind (·.ty)) != some wide then
          err s!"`{name}` needs an accumulator of type {wide}"
        else
          ok (.mulWideS acc (name.endsWith "Hi") l n)
            (if acc then [wide, narrow, narrow] else [narrow, narrow]) wide
      else bad
    | none => bad

/-- Type an application (`none`: not a vector primitive). -/
def typeOf (name : String) (form : Form) (args : List ArgInfo) : R :=
  match form with
  | .vecStatic lw n =>
    let l := wOf lw
    let t := vty l n
    match name with
    | "" =>
      if args.length == n then ok (.cons l n) (List.replicate n (.uint lw)) t
      else err s!"`{t}(..)` takes {n} lanes, got {args.length}"
    | "splat" =>
      if args.length == 1 then ok (.splat l n) [.uint lw] t
      else err s!"`{t}.splat` takes 1 argument, got {args.length}"
    | "from" =>
      match args with
      | [a] =>
        match vecOf? a with
        | some (l1, n1) =>
          if l1.bits * n1 == l.bits * n then ok (.cast l1 n1 l n) [vty l1 n1] t
          else err s!"`{t}.from` needs a vector of {l.bits * n} bits, found {tyName a}"
        | none => err s!"`{t}.from` needs a vector, found {tyName a}"
      | _ => err s!"`{t}.from` takes 1 argument, got {args.length}"
    | m => err s!"unknown constructor `{t}.{m}` (known: splat, from, loadLe, loadBe, load, loadPartial)"
  | .method =>
    match args with
    | recv :: rest =>
      match vecOf? recv with
      | none => none
      | some (l, n) =>
        let t := vty l n
        match name with
        | "eq" => binOp args .eq
        | "lt" => binOp args .lt
        | "ltS" => binOp args .ltS
        | "lane" =>
          match rest with
          | [i] =>
            match constsBelow [i] n "the lane index" with
            | .ok [i] => okC (.lane l n i) [t, .u64] (.uint (cw l)) [false, true]
            | .ok _ => err "internal error: lane index"
            | .error m => err m
          | _ => err s!"`lane` takes 1 argument, got {rest.length}"
        | "withLane" =>
          match rest with
          | [i, _] =>
            match constsBelow [i] n "the lane index" with
            | .ok [i] => okC (.withLane l n i) [t, .u64, .uint (cw l)] t [false, true, false]
            | .ok _ => err "internal error: lane index"
            | .error m => err m
          | _ => err s!"`withLane` takes 2 arguments, got {rest.length}"
        | "shuffle" =>
          if rest.length != n then err s!"`shuffle` on {t} takes {n} indices, got {rest.length}"
          else match constsBelow rest n "a shuffle index" with
            | .ok idx => okC (.shuffle l n idx) (t :: rest.map fun _ => .u64) t
                (false :: rest.map fun _ => true)
            | .error m => err m
        | m =>
          -- the functions of SPEC-v1 §7.1 are not methods: say how to write them
          if ["rotl", "rotr", "sar", "mulHi", "mulWideLo", "mulWideHi", "mulWideSLo", "mulWideSHi",
              "mlaWideSLo", "mlaWideSHi", "mulHiDbl",
              "mulHiDblRound", "mla", "mls", "mulLane", "mlaLane", "mlsLane", "mulHiDblRoundLane",
              "shuffle2", "eor3", "rax1", "xar", "bcax", "select", "blend", "countBits", "concat",
              "lowHalf", "highHalf", "compressLanes", "compressU16", "compressU32", "maskBits",
              "lookup16", "lookup32", "lookup64",
              "tbl16"].contains m || (binFns.lookup m).isSome || (redFns.lookup m).isSome then
            err s!"`{m}` on {t} is a function, not a method: write `{m}(a, ...)` (SPEC-v1 §7.1)"
          else err s!"unknown method `{m}` on {t}"
    | [] => none
  | .call =>
    match name with
    | "+%" => binOp args .add | "-%" => binOp args .sub | "*%" => binOp args .mul
    | "&" => binOp args .and | "|" => binOp args .or | "^" => binOp args .xor
    | "mulHi" => binOp args .mulHi
    | "mla" | "mls" | "mulLane" | "mlaLane" | "mlsLane" | "mulHiDblRoundLane" => mulForm name args
    | "mulWideSLo" | "mulWideSHi" | "mlaWideSLo" | "mlaWideSHi" => signedWideForm name args
    | "mulHiDbl" | "mulHiDblRound" =>
      match binOp args (if name == "mulHiDbl" then .mulHiDbl else .mulHiDblRound) with
      | some r => some r
      | none => err s!"`{name}` needs two vectors, found {", ".intercalate (args.map tyName)}"
    | "+" | "-" | "*" =>
      if hasVec args then
        err s!"checked `{name}` is not defined on Vec values; use the wrapping `{name}%`"
      else none
    | "/" | "%" =>
      if hasVec args then err s!"`{name}` is not defined on Vec values" else none
    | "mulWide" =>
      if hasVec args then
        err "`mulWide` is not defined on Vec values; use `mulWideLo` / `mulWideHi`"
      else none
    | "~" =>
      match args with
      | [a] => match vecOf? a with
        | some (l, n) => ok (.not l n) [vty l n] (vty l n)
        | none => none
      | _ => none
    | "<<" => shiftOp args .shl | ">>" => shiftOp args .shr | "sar" => shiftOp args .sar
    | "rotl" => shiftOp args .rotl | "rotr" => shiftOp args .rotr
    | "mulWideLo" | "mulWideHi" =>
      match same2 args s!"`{name}`" (fun l n =>
          if l.bits ≤ 32 then
            ok (.mulWide (name == "mulWideHi") l n) [vty l n, vty l n] (vty (dbl l) (n / 2))
          else err s!"`{name}` needs lanes of at most 32 bits, found {vty l n}") with
      | some r => some r
      | none => err s!"`{name}` needs two vectors, found {", ".intercalate (args.map tyName)}"
    | "shuffle2" =>
      match args with
      | a :: b :: rest =>
        match vecOf? a, vecOf? b with
        | some (l, n), some (l2, n2) =>
          let t := vty l n
          if !(l == l2 && n == n2) then
            err s!"type mismatch: `shuffle2` needs two vectors of the same type, found {tyName a} and {tyName b}"
          else if rest.length != n then
            err s!"`shuffle2` on {t} takes {n} indices, got {rest.length}"
          else match constsBelow rest (2 * n) "a shuffle index" with
            | .ok idx => okC (.shuffle2 l n idx) (t :: t :: rest.map fun _ => .u64) t
                (false :: false :: rest.map fun _ => true)
            | .error m => err m
        | _, _ => err s!"`shuffle2` needs two vectors, found {tyName a} and {tyName b}"
      | _ => err "`shuffle2` takes two vectors and one index per lane"
    | "lookup16" | "lookup32" | "lookup64" =>
      let tn := if name == "lookup16" then 16 else if name == "lookup32" then 32 else 64
      match args with
      | [t, i] =>
        if vecOf? t != some (.w8, tn) then
          err s!"`{name}` needs a table of type Vec<U8, {tn}>, found {tyName t}"
        else match vecOf? i with
          | some (.w8, n) => ok (.lookup tn n) [vty .w8 tn, vty .w8 n] (vty .w8 n)
          | _ => err s!"`{name}` needs indices of type Vec<U8, N>, found {tyName i}"
      | _ => err s!"`{name}` takes a table and indices, got {args.length} arguments"
    | "tbl16" =>
      match args with
      | [t, i] =>
        if vecOf? t != some (.w8, 16) then
          err s!"`tbl16` needs a table of type Vec<U8, 16>, found {tyName t}"
        else if vecOf? i != some (.w8, 16) then
          err s!"`tbl16` needs indices of type Vec<U8, 16>, found {tyName i}"
        else ok .tbl16 [vty .w8 16, vty .w8 16] (vty .w8 16)
      | _ => err s!"`tbl16` takes a table and indices, got {args.length} arguments"
    | "deinterleave3" =>
      match args with
      | [w] =>
        if vecOf? w == some (.w8, 48) then
          ok .deinterleave3 [vty .w8 48] (.tuple (List.replicate 3 (vty .w8 16)))
        else err s!"`deinterleave3` needs a Vec<U8, 48>, found {tyName w}"
      | _ => err s!"`deinterleave3` takes 1 argument, got {args.length}"
    | "interleave4" =>
      if args.length != 4 then err s!"`interleave4` takes 4 arguments, got {args.length}"
      else if args.all fun a => vecOf? a == some (.w8, 16) then
        ok .interleave4 (List.replicate 4 (vty .w8 16)) (vty .w8 64)
      else err s!"`interleave4` needs four Vec<U8, 16>, found {", ".intercalate (args.map tyName)}"
    | "deinterleave4" =>
      match args with
      | [w] =>
        if vecOf? w == some (.w8, 64) then
          ok .deinterleave4 [vty .w8 64] (.tuple (List.replicate 4 (vty .w8 16)))
        else err s!"`deinterleave4` needs a Vec<U8, 64>, found {tyName w}"
      | _ => err s!"`deinterleave4` takes 1 argument, got {args.length}"
    | "interleave3" =>
      if args.length != 3 then err s!"`interleave3` takes 3 arguments, got {args.length}"
      else if args.all fun a => vecOf? a == some (.w8, 16) then
        ok .interleave3 (List.replicate 3 (vty .w8 16)) (vty .w8 48)
      else err s!"`interleave3` needs three Vec<U8, 16>, found {", ".intercalate (args.map tyName)}"
    | "blend" =>
      match args with
      | [m, a, b] =>
        match vecOf? m, vecOf? a, vecOf? b with
        | some (l, n), some (l2, n2), some (l3, n3) =>
          let t := vty l n
          if l == l2 && n == n2 && l == l3 && n == n3 then ok (.blend l n) [t, t, t] t
          else err s!"type mismatch: `blend` needs a mask and two vectors of the same type, found {tyName m}, {tyName a} and {tyName b}"
        | _, _, _ =>
          err s!"`blend` needs a mask and two vectors of the same type, found {tyName m}, {tyName a} and {tyName b}; for a `Bool` condition use `select(c, a, b)`"
      | _ => err s!"`blend` takes 3 arguments, got {args.length}"
    | "countBits" =>
      match args with
      | [a] =>
        match vecOf? a with
        | some (l, n) => ok (.popcount l n) [vty l n] (vty l n)
        -- not a vector: no primitive
        | none => none
      | _ => err s!"`countBits` takes 1 argument, got {args.length}"
    | "concat" =>
      match same2 args "`concat`" (fun l n =>
          if l.bits * n == 128 || l.bits * n == 256 then
            ok (.concat l n) [vty l n, vty l n] (vty l (2 * n))
          else err s!"`concat` needs two vectors of 128 or 256 bits, found {vty l n}") with
      | some r => some r
      | none => err s!"`concat` needs two vectors, found {", ".intercalate (args.map tyName)}"
    | "lowHalf" | "highHalf" =>
      match args with
      | [a] =>
        match vecOf? a with
        | some (l, n) =>
          if l.bits * n == 256 || l.bits * n == 512 then
            ok (.half (name == "highHalf") l n) [vty l n] (vty l (n / 2))
          else err s!"`{name}` needs a vector of 256 or 512 bits, found {vty l n}"
        | none => err s!"`{name}` needs a vector, found {tyName a}"
      | _ => err s!"`{name}` takes 1 argument, got {args.length}"
    | "compressLanes" | "compressU16" | "compressU32" =>
      let l := if name == "compressU16" then W.w16 else if name == "compressU32" then .w32 else .w8
      match args with
      | [v, k] =>
        match vecOf? v with
        | some (w, n) =>
          if w != l || !vecWidthOk l n then
            err s!"`{name}` needs a {vty l (128 / l.bits)} or its 256- or 512-bit form, found {tyName v}"
          else if !(k.ty == some .u64 || k.ty == none) then
            err s!"`{name}` needs the lanes to keep as a U64 bit mask (bit i keeps lane i), found {tyName k}"
          else
            let t := vty l n
            ok (if l == .w8 then .compress n else .compressWide l n) [t, .u64] (.tuple [t, .u64])
        | none => err s!"`{name}` needs a vector of U{l.bits} lanes, found {tyName v}"
      | _ => err s!"`{name}` takes a vector and a U64 bit mask, got {args.length} arguments"
    | "maskBits" =>
      match args with
      | [a] =>
        match vecOf? a with
        | some (.w8, n) =>
          if n == 16 || n == 32 || n == 64 then ok (.maskBits n) [vty .w8 n] .u64
          else err s!"`maskBits` needs a Vec<U8, 16>, Vec<U8, 32> or Vec<U8, 64>, found {tyName a}"
        | _ => err s!"`maskBits` needs a Vec<U8, 16>, Vec<U8, 32> or Vec<U8, 64>, found {tyName a}"
      | _ => err s!"`maskBits` takes 1 argument, got {args.length}"
    | "eor3" => sha3Op name args .eor3 3
    | "rax1" => sha3Op name args .rax1 2
    | "bcax" => sha3Op name args .bcax 3
    | "xar" =>
      match args with
      | [a, b, k] => sha3 name [a, b] 2 fun n t =>
        match constsBelow [k] 64 "the amount of `xar`" with
        | .ok [r] => okC (.xar n r) [t, t, .u64] t [false, false, true]
        | .ok _ => err "internal error: xar amount"
        | .error m => err m
      | _ => err s!"`xar` takes 3 arguments, got {args.length}"
    | _ =>
      match binFns.lookup name, redFns.lookup name with
      | some op, _ =>
        match binOp args op with
        | some r => some r
        | none => err s!"`{name}` needs two vectors, found {", ".intercalate (args.map tyName)}"
      | none, some r =>
        match args with
        | [a] =>
          match vecOf? a with
          | some (l, n) =>
            ok (.reduce r l n) [vty l n] (match r with
              | .any | .all => .bool
              | .mask => .u64
              | _ => .uint (cw l))
          | none => err s!"`{name}` needs a vector, found {tyName a}"
        | _ => err s!"`{name}` takes 1 argument, got {args.length}"
      | none, none => none

/-- An upper bound of result `k`, where it is below the type's: the count of
`compressLanes` is at most the lane count and `laneMask` of `n` lanes is below `2^n`. Used by the
optimizer's intervals, the linear engine and the translation validator; proven against
`eval` in `Clever/Prim/BoundsProofs.lean` (`resultMax_sound`) and tested by
`Clever/Tests/PrimBounds.lean`. -/
def resultMax : VecPrim → Nat → Option Nat
  | .compress n, 1 => some n
  | .compressWide _ n, 1 => some n
  | .reduce .mask _ n, 0 => some (2 ^ n - 1)
  | _, _ => none

def flowSig : VecPrim → Sig
  | .cons l n => ⟨List.replicate n (.bv l), [.vec l n]⟩
  | .splat l n => ⟨[.bv l], [.vec l n]⟩
  | .bin _ l n => ⟨[.vec l n, .vec l n], [.vec l n]⟩
  | .mulLane _ l n _ => ⟨[.vec l n, .vec l n], [.vec l n]⟩
  | .mulAcc _ l n _ => ⟨List.replicate 3 (.vec l n), [.vec l n]⟩
  | .not l n => ⟨[.vec l n], [.vec l n]⟩
  | .shift _ l n _ => ⟨[.vec l n], [.vec l n]⟩
  | .mulWide _ l n => ⟨[.vec l n, .vec l n], [.vec (dbl l) (n / 2)]⟩
  | .mulWideS acc _ l n =>
    let wide := VTy.vec (dbl l) (n / 2)
    ⟨(if acc then [wide] else []) ++ [.vec l n, .vec l n], [wide]⟩
  | .lane l n _ => ⟨[.vec l n], [.bv l]⟩
  | .withLane l n _ => ⟨[.vec l n, .bv l], [.vec l n]⟩
  | .shuffle l n _ => ⟨[.vec l n], [.vec l n]⟩
  | .shuffle2 l n _ => ⟨[.vec l n, .vec l n], [.vec l n]⟩
  | .cast l n l2 n2 => ⟨[.vec l n], [.vec l2 n2]⟩
  | .eor3 n | .bcax n => ⟨List.replicate 3 (.vec .w64 n), [.vec .w64 n]⟩
  | .rax1 n | .xar n _ => ⟨List.replicate 2 (.vec .w64 n), [.vec .w64 n]⟩
  | .lookup tn n => ⟨[.vec .w8 tn, .vec .w8 n], [.vec .w8 n]⟩
  | .tbl16 => ⟨List.replicate 2 (.vec .w8 16), [.vec .w8 16]⟩
  | .deinterleave3 => ⟨[.vec .w8 48], List.replicate 3 (.vec .w8 16)⟩
  | .interleave4 => ⟨List.replicate 4 (.vec .w8 16), [.vec .w8 64]⟩
  | .deinterleave4 => ⟨[.vec .w8 64], List.replicate 4 (.vec .w8 16)⟩
  | .interleave3 => ⟨List.replicate 3 (.vec .w8 16), [.vec .w8 48]⟩
  | .reduce op l n => ⟨[.vec l n], [match op with
      | .any | .all => .bv .w1
      | .mask => .bv .w64
      | _ => .bv l]⟩
  | .blend l n => ⟨List.replicate 3 (.vec l n), [.vec l n]⟩
  | .popcount l n => ⟨[.vec l n], [.vec l n]⟩
  | .concat l n => ⟨[.vec l n, .vec l n], [.vec l (2 * n)]⟩
  | .half _ l n => ⟨[.vec l n], [.vec l (n / 2)]⟩
  | .compress n => ⟨[.vec .w8 n, .bv .w64], [.vec .w8 n, .bv .w64]⟩
  | .compressWide l n => ⟨[.vec l n, .bv .w64], [.vec l n, .bv .w64]⟩
  | .maskBits n => ⟨[.vec .w8 n], [.bv .w64]⟩

/-! ## Reference semantics -/

/-- The two's-complement value of a `bits`-wide lane. -/
def toSigned (bits x : Nat) : Int := if x < 2 ^ (bits - 1) then x else (x : Int) - 2 ^ bits

/-- The lane holding the integer `x` modulo `2^bits`. -/
def ofSigned (bits : Nat) (x : Int) : Nat := (x % (2 ^ bits : Int)).toNat

def rotlNat (bits x k : Nat) : Nat :=
  let k := k % bits
  ((x <<< k) ||| (x >>> (bits - k))) % 2 ^ bits

/-- One lane of a binary operation. -/
def evalBin (op : VBin) (bits a b : Nat) : Nat :=
  let m := 2 ^ bits
  match op with
  | .add => (a + b) % m
  | .sub => (a + m - b) % m
  | .mul => (a * b) % m
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .eq => if a == b then m - 1 else 0
  | .lt => if a < b then m - 1 else 0
  | .mulHi => (a * b) >>> bits
  | .mulHiDbl | .mulHiDblRound =>
    let rnd : Int := if op == .mulHiDblRound then 2 ^ (bits - 1) else 0
    let r := Int.fdiv (2 * toSigned bits a * toSigned bits b + rnd) (2 ^ bits)
    let hi : Int := 2 ^ (bits - 1) - 1
    let lo : Int := -(2 ^ (bits - 1))
    ofSigned bits (if r > hi then hi else if r < lo then lo else r)
  | .ltS => if toSigned bits a < toSigned bits b then m - 1 else 0
  | .min => if a < b then a else b
  | .max => if a < b then b else a
  | .minS => if toSigned bits a < toSigned bits b then a else b
  | .maxS => if toSigned bits a < toSigned bits b then b else a
  | .addSat => if a + b < m then a + b else m - 1
  | .subSat => a - b
  | .addSatS | .subSatS =>
    let r := if op == .addSatS then toSigned bits a + toSigned bits b
      else toSigned bits a - toSigned bits b
    let hi : Int := 2 ^ (bits - 1) - 1
    let lo : Int := -(2 ^ (bits - 1))
    ofSigned bits (if r > hi then hi else if r < lo then lo else r)

/-- A reduction of the lanes `a` (each `bits` wide). -/
def evalRed (op : VRed) (bits : Nat) (a : Array Nat) : Nat :=
  match op with
  | .any => if a.any (· != 0) then 1 else 0
  | .all => if a.all (· != 0) then 1 else 0
  | .or => a.foldl (· ||| ·) 0
  | .max => a.foldl Nat.max 0
  | .min => a.foldl Nat.min (2 ^ bits - 1)
  | .mask => (a.toList.zipIdx.map fun (x, i) => (x >>> (bits - 1)) <<< i).foldl (· + ·) 0

/-- One lane of a constant shift (`k < bits`). -/
def evalShift (op : VShift) (bits k a : Nat) : Nat :=
  match op with
  | .shl => (a <<< k) % 2 ^ bits
  | .shr => a >>> k
  | .sar => ofSigned bits (Int.fdiv (toSigned bits a) (2 ^ k))
  | .rotl => rotlNat bits a k
  | .rotr => rotlNat bits a (bits - k % bits)

/-- The little-endian byte image of a vector, as one number. -/
def image (bits : Nat) (xs : Array Nat) : Nat :=
  (xs.toList.zipIdx.map fun (x, i) => x <<< (i * bits)).foldl (· + ·) 0

/-- Keep lanes selected by the low `n` bits and pad the result with zeros. -/
def evalCompress (l : W) (n : Nat) : List PVal → List PVal
  | [.vec _ v, .bv _ k] =>
    let kept := (Array.range n).foldl (fun acc i =>
      if (k >>> i) % 2 == 1 then acc.push v[i]! else acc) #[]
    [.vec l (kept ++ Array.replicate (n - kept.size) 0), .bv .w64 kept.size]
  | _ => []

/-- **Reference semantics.** Ill-typed argument lists give `[]` (the interpreter's checker
rules them out). -/
def eval : VecPrim → List PVal → List PVal
  | .cons l n, args =>
    let xs := args.filterMap fun | .bv _ x => some x | _ => none
    if xs.length == n && args.length == n then [.vec l xs.toArray] else []
  | .splat l n, [.bv _ x] => [.vec l (Array.replicate n x)]
  | .bin op l _, [.vec _ a, .vec _ b] => [.vec l (Array.zipWith (evalBin op l.bits) a b)]
  | .mulLane roundHigh l _ idx, [.vec _ a, .vec _ b] =>
    let op := if roundHigh then VBin.mulHiDblRound else .mul
    [.vec l (a.map fun x => evalBin op l.bits x b[idx]!)]
  | .mulAcc sub l n idx, [.vec _ acc, .vec _ a, .vec _ b] =>
    let op := if sub then VBin.sub else .add
    [.vec l ((Array.range n).map fun i =>
      evalBin op l.bits acc[i]! (evalBin .mul l.bits a[i]! b[idx.getD i]!))]
  | .not l _, [.vec _ a] => [.vec l (a.map fun x => l.modulus - 1 - x)]
  | .shift op l _ k, [.vec _ a] => [.vec l (a.map (evalShift op l.bits k))]
  | .mulWide hi l n, [.vec _ a, .vec _ b] =>
    let h := n / 2
    let base := if hi then h else 0
    [.vec (dbl l) ((Array.range h).map fun i => a[base + i]! * b[base + i]!)]
  | .mulWideS accumulate hi l n, args =>
    let h := n / 2
    let base := if hi then h else 0
    let product (acc a b : Array Nat) : PVal :=
      .vec (dbl l) ((Array.range h).map fun i =>
        ofSigned (dbl l).bits (((acc[i]?.getD 0 : Nat) : Int) +
          toSigned l.bits a[base + i]! * toSigned l.bits b[base + i]!))
    match accumulate, args with
    | false, [.vec _ a, .vec _ b] => [product #[] a b]
    | true, [.vec _ acc, .vec _ a, .vec _ b] => [product acc a b]
    | _, _ => []
  | .lane l _ i, [.vec _ a] => [.bv l a[i]!]
  | .withLane l _ i, [.vec _ a, .bv _ x] => [.vec l (a.set! i x)]
  | .shuffle l _ idx, [.vec _ a] => [.vec l (idx.map (a[·]!)).toArray]
  | .shuffle2 l n idx, [.vec _ a, .vec _ b] =>
    [.vec l (idx.map fun i => if i < n then a[i]! else b[i - n]!).toArray]
  | .cast l _ l2 n2, [.vec _ a] =>
    let img := image l.bits a
    [.vec l2 ((Array.range n2).map fun j => (img >>> (j * l2.bits)) % l2.modulus)]
  | .eor3 n, [.vec _ a, .vec _ b, .vec _ c] =>
    [.vec .w64 ((Array.range n).map fun i => a[i]! ^^^ b[i]! ^^^ c[i]!)]
  | .rax1 n, [.vec _ a, .vec _ b] =>
    [.vec .w64 ((Array.range n).map fun i => a[i]! ^^^ rotlNat 64 b[i]! 1)]
  | .xar n k, [.vec _ a, .vec _ b] =>
    [.vec .w64 ((Array.range n).map fun i => rotlNat 64 (a[i]! ^^^ b[i]!) (64 - k % 64))]
  | .bcax n, [.vec _ a, .vec _ b, .vec _ c] =>
    [.vec .w64 ((Array.range n).map fun i =>
      a[i]! ^^^ (b[i]! &&& (W.w64.modulus - 1 - c[i]!)))]
  | .lookup tn _, [.vec _ t, .vec _ i] =>
    [.vec .w8 (i.map fun k => if k < tn then t[k]! else 0)]
  | .tbl16, [.vec _ t, .vec _ i] =>
    [.vec .w8 (i.map fun k => if k < 16 then t[k]! else 0)]
  | .deinterleave3, [.vec _ w] =>
    (List.range 3).map fun k => .vec .w8 ((Array.range 16).map fun i => w[3 * i + k]!)
  | .interleave4, [.vec _ a, .vec _ b, .vec _ c, .vec _ d] =>
    [.vec .w8 ((Array.range 64).map fun j =>
      (match j % 4 with | 0 => a | 1 => b | 2 => c | _ => d)[j / 4]!)]
  | .deinterleave4, [.vec _ w] =>
    (List.range 4).map fun k => .vec .w8 ((Array.range 16).map fun i => w[4 * i + k]!)
  | .interleave3, [.vec _ a, .vec _ b, .vec _ c] =>
    [.vec .w8 ((Array.range 48).map fun j =>
      (match j % 3 with | 0 => a | 1 => b | _ => c)[j / 3]!)]
  | .reduce op l _, [.vec _ a] =>
    [.bv (match op with | .any | .all => .w1 | .mask => .w64 | _ => l) (evalRed op l.bits a)]
  | .blend l n, [.vec _ m, .vec _ a, .vec _ b] =>
    [.vec l ((Array.range n).map fun i =>
      (m[i]! &&& a[i]!) ||| ((l.modulus - 1 - m[i]!) &&& b[i]!))]
  | .popcount l _, [.vec _ a] =>
    [.vec l (a.map fun x => ((List.range l.bits).filter fun i => x.testBit i).length)]
  | .concat l _, [.vec _ a, .vec _ b] => [.vec l (a ++ b)]
  | .half hi l n, [.vec _ a] =>
    [.vec l ((Array.range (n / 2)).map fun i => a[(if hi then n / 2 else 0) + i]!)]
  | .compress n, args => evalCompress .w8 n args
  | .compressWide l n, args => evalCompress l n args
  | .maskBits n, [.vec _ a] =>
    [.bv .w64 ((List.range n).foldl (fun acc i =>
      if (a[i]?.getD 0).testBit (i % 8) then acc + 2 ^ i else acc) 0)]
  | _, _ => []

/-! ## C -/

/-- C type of a lane. -/
def cLane (l : W) : String := s!"uint{l.bits}_t"

/-- C vector types: `clv_v4u32` (unsigned lanes) and `clv_v4i32` (the same bits, signed
lanes, for `sar` and the doubling multiplies). The C printer emits both typedefs for every
shape a module's locals use and for `cTypes` of its primitives. -/
def cTy (l : W) (n : Nat) : String := s!"clv_v{n}u{l.bits}"
def cTyS (l : W) (n : Nat) : String := s!"clv_v{n}i{l.bits}"

/-- The typedefs of one vector shape. -/
def cTypedefs (l : W) (n : Nat) : List String :=
  [s!"typedef uint{l.bits}_t {cTy l n} __attribute__((vector_size({n * l.bytes})));",
   s!"typedef int{l.bits}_t {cTyS l n} __attribute__((vector_size({n * l.bytes})));"]

/-- Vector shapes a primitive's C needs beyond the types of the module's locals. -/
def cTypes : VecPrim → List (W × Nat)
  | .bin .mulHi l n | .bin .mulHiDbl l n | .bin .mulHiDblRound l n => [(l, n), (dbl l, n)]
  | .bin .eq l n | .bin .lt l n | .bin .ltS l n =>
    if l.bits * n > 128 then [(l, n), (l, 256 / l.bits), (l, 128 / l.bits)] else []
  | .mulLane true l n _ => [(l, n), (dbl l, n)]
  | .mulWide _ l n | .mulWideS _ _ l n => [(l, n), (dbl l, n / 2)]
  | .cast l n l2 n2 => [(l, n), (l2, n2)]
  | .lookup tn n => [(.w8, tn), (.w8, n), (.w8, 16), (.w8, 32)]
  | .tbl16 => [(.w8, 16)]
  | .deinterleave3 => [(.w8, 48), (.w8, 16)]
  | .interleave4 => [(.w8, 16), (.w8, 32), (.w8, 64)]
  | .deinterleave4 => [(.w8, 64), (.w8, 16)]
  | .interleave3 => [(.w8, 16), (.w8, 32), (.w8, 48)]
  | .reduce .mask l _ => [(l, 128 / l.bits)]
  | .concat l n => [(l, n), (l, 2 * n)]
  | .half _ l n => [(l, n), (l, n / 2)]
  | .compress n => [(.w8, n), (.w8, 16)]
  | .compressWide l n => [(l, n), (l, 128 / l.bits)]
  | .maskBits n => [(.w8, 16), (.w8, n)]
  | _ => []

private def commas (xs : List String) : String := ", ".intercalate xs

/-- Name of the helper function of a lanewise multiply. -/
private def helperName (op : VBin) (l : W) (n : Nat) : String :=
  let base := match op with
    | .mulHi => "mulhi" | .mulHiDbl => "mulhidbl" | .mulHiDblRound => "mulhidblr"
    | op => (binName op).toLower
  s!"clv_{base}_{n}u{l.bits}"

/-- Is the operation's C a helper function with a compiler-builtin arm (`builtinIf`)? -/
private def isBuiltinBin : VBin → Bool
  | .min | .max | .minS | .maxS | .addSat | .subSat | .addSatS | .subSatS => true
  | _ => false

private def redHelperName (op : VRed) (l : W) (n : Nat) : String :=
  s!"clv_{(redName op).toLower}_{n}u{l.bits}"

/-- `laneMask` of a vector whose lanes are 0 or all ones: on NEON the bit weights can be and-ed
to the lanes as they are. Printed next to the general helper for 32 and 64 byte lanes. -/
def hasKnownMask (n : Nat) : Bool := n == 32 || n == 64
def knownMaskName (n : Nat) : String := s!"{redHelperName .mask .w8 n}_known"

/-- The C function that asks whether some byte lane is at least (`isMax`) or below a bound
(`Clever/Backend/LaneBound.lean`); printed with the reduction it stands for. -/
def laneBoundName (isMax : Bool) (n : Nat) : String :=
  s!"clv_some_{if isMax then "ge" else "lt"}_{n}u8"

/-- Does the primitive's C use a NEON intrinsic (inside an `#if`)? -/
def usesNeon : VecPrim → Bool
  | .bin .mulHiDbl l n | .bin .mulHiDblRound l n => l.bits * n == 128
  | .mulLane .. | .mulAcc .. | .mulWideS .. => true
  | .eor3 n | .rax1 n | .xar n _ | .bcax n => n == 2
  | .lookup .. | .tbl16 | .compress .. | .compressWide .. | .maskBits _ => true
  | .reduce .mask .w8 n => n == 32 || n == 64
  | _ => false

private def aarch64If : String := "#if defined(__aarch64__) && !defined(CLEVER_NO_HW)"

private def x86Elif (features : String) : String :=
  "#elif defined(__x86_64__) && !defined(CLEVER_NO_HW) && " ++ features

private def avx2Elif : String := x86Elif "defined(__AVX2__)"
private def avx512Elif : String := x86Elif "defined(__AVX512F__) && defined(__AVX512VL__)"
private def vbmi2Elif : String :=
  x86Elif "defined(__AVX512VBMI2__) && defined(__AVX512VL__) && defined(__AVX512BW__)"

private def x86If (features : String) : String :=
  "#if defined(__x86_64__) && !defined(CLEVER_NO_HW) && " ++ features

private def avx512Features (bits : Nat) : String :=
  "defined(__AVX512F__)" ++ (if bits < 512 then " && defined(__AVX512VL__)" else "")

private def wideFeatures (l : W) (bits : Nat) : String :=
  if bits == 256 then "defined(__AVX2__)"
  else avx512Features bits ++ (if l.bits < 32 then " && defined(__AVX512BW__)" else "")

private def x86Prefix (bits : Nat) : String := s!"_mm{bits}"
private def x86Vec (bits : Nat) (x : String) : String := s!"(__m{bits}i)({x})"

private def x86WideBin (op : String) (l : W) (bits : Nat) (a b : String) : String :=
  s!"{x86Prefix bits}_{op}_epi{l.bits}({x86Vec bits a}, {x86Vec bits b})"

private def x86WideMulName (l : W) (n : Nat) : String := s!"clv_x86_mul_{n}u{l.bits}"

/-- Low products of byte pairs use the two halves of each U16. Without AVX-512DQ,
a U64 product needs only its low-low and two cross U32 products. -/
private def x86WideMul (l : W) (n : Nat) : List String :=
  let bits := l.bits * n
  let p := x86Prefix bits
  let t := s!"__m{bits}i"
  [x86If (wideFeatures l bits),
   s!"static inline __attribute__((always_inline, unused)) {t} {x86WideMulName l n}({t} a, {t} b) \{"] ++
  (match l with
   | .w8 =>
     [s!"  {t} lo = {p}_mullo_epi16(a, b);",
      s!"  {t} hi = {p}_mullo_epi16({p}_srli_epi16(a, 8), {p}_srli_epi16(b, 8));",
      s!"  return {p}_or_si{bits}({p}_and_si{bits}(lo, {p}_set1_epi16(255)), {p}_slli_epi16(hi, 8));"]
   | .w64 =>
     ["#if " ++ avx512Features bits ++ " && defined(__AVX512DQ__)",
      s!"  return {p}_mullo_epi64(a, b);", "#else",
      s!"  {t} lo = {p}_mul_epu32(a, b);",
      s!"  {t} cross = {p}_add_epi64({p}_mul_epu32({p}_srli_epi64(a, 32), b), {p}_mul_epu32(a, {p}_srli_epi64(b, 32)));",
      s!"  return {p}_add_epi64(lo, {p}_slli_epi64(cross, 32));", "#endif"]
   | _ => [s!"  return {p}_mullo_epi{l.bits}(a, b);"]) ++
  ["}", "#endif"]

private def wideArm (l : W) (bits : Nat) (hardware portable : String) : List String :=
  [x86If (wideFeatures l bits), hardware, "#else", portable, "#endif"]

private def x86Ssse3If : String :=
  "#if defined(__x86_64__) && defined(__SSSE3__) && !defined(CLEVER_NO_HW)"

private def m128 (x : String) : String := s!"(__m128i)({x})"

private def x86MulLo (l : W) (a b : String) : String :=
  s!"_mm_mullo_epi{l.bits}({m128 a}, {m128 b})"

private def x86MulWideS (hi : Bool) (l : W) (a b : String) : String :=
  let x := m128 a
  let y := m128 b
  let part := if hi then "hi" else "lo"
  if l == .w16 then
    s!"_mm_unpack{part}_epi16(_mm_mullo_epi16({x}, {y}), _mm_mulhi_epi16({x}, {y}))"
  else
    s!"_mm_mul_epi32(_mm_unpack{part}_epi32({x}, {x}), _mm_unpack{part}_epi32({y}, {y}))"

private def x86WideSignedProduct (hi : Bool) (l : W) (n : Nat) (a b : String) : String :=
  let bits := l.bits * n
  let p := x86Prefix bits
  let half := n / 2
  let start := if hi then half else 0
  let part (x : String) := x86Vec (bits / 2)
    s!"__builtin_shufflevector({x}, {x}, {commas ((List.range half).map fun i => toString (start + i))})"
  if l == .w16 then
    s!"{p}_mullo_epi32({p}_cvtepi16_epi32({part a}), {p}_cvtepi16_epi32({part b}))"
  else
    let dup (x : String) := x86Vec bits
      s!"__builtin_shufflevector({x}, {x}, {commas ((List.range n).map fun i => toString (start + i / 2))})"
    s!"{p}_mul_epi32({dup a}, {dup b})"

def isWideCompare (op : VBin) (l : W) (n : Nat) : Bool :=
  (op == .eq || op == .lt || op == .ltS) && (l.bits * n == 256 || l.bits * n == 512)

private def wideCompareName (op : VBin) (l : W) (n : Nat) : String :=
  s!"clv_cmp_{match op with | .eq => "eq" | .lt => "lt" | _ => "lts"}_{n}u{l.bits}"

private def wideCompressName (l : W) (n : Nat) : String :=
  s!"clv_compress_{n}u{l.bits}"

private def cBroadcast (n idx : Nat) (b : String) : String :=
  s!"__builtin_shufflevector({b}, {b}, {commas (List.replicate n (toString idx))})"

/-- SHA-3 vector operations above 128 bits use EVEX ternary logic and rotates.
The ordinary vector expression splits into the target's native register widths. -/
private def wideSha3 (n : Nat) (d op : String) (args : List String) (k : Nat := 0) : List String :=
  let bits := 64 * n
  let p := x86Prefix bits
  let t := cTy .w64 n
  let arg (i : Nat) := args[i]!
  let v (i : Nat) := x86Vec bits (arg i)
  let a := arg 0
  let b := arg 1
  let xor := s!"({a} ^ {b})"
  let (hw, portable) := match op with
    | "eor3" => (s!"{p}_ternarylogic_epi64({v 0}, {v 1}, {v 2}, 0x96)", s!"{xor} ^ {arg 2}")
    | "bcax" => (s!"{p}_ternarylogic_epi64({v 0}, {v 2}, {v 1}, 0xD2)", s!"{a} ^ ({b} & ~{arg 2})")
    | "rax1" => (s!"{p}_xor_si{bits}({v 0}, {p}_rol_epi64({v 1}, 1))",
                  s!"{a} ^ (({b} << 1) | ({b} >> 63))")
    | _ => (s!"{p}_ror_epi64({p}_xor_si{bits}({v 0}, {v 1}), {k})",
              s!"({xor} >> {k}) | ({xor} << {64 - k})")
  if op == "xar" && k == 0 then [s!"{d} = {xor};"]
  else [x86If (avx512Features bits), s!"{d} = ({t}){hw};", "#else", s!"{d} = {portable};", "#endif"]

/-- C statements computing `dsts` from `args` (C expressions of the Flow types; in the
`wasm32` dialect a narrow scalar is a `uint32_t` holding the value, so scalar arguments are
cast to the lane type). -/
def emitC (p : VecPrim) (_wasm : Bool) (dsts args : List String) : Except String (List String) :=
  let bad : Except String (List String) :=
    .error s!"C backend: primitive {p.name}: wrong number of operands"
  match p, dsts, args with
  | .cons l n, [d], xs =>
    if xs.length != n then bad else
    .ok [s!"{d} = ({cTy l n})\{{commas (xs.map fun x => s!"({cLane l})({x})")}};"]
  | .splat l n, [d], [x] =>
    .ok [s!"{d} = ({cTy l n})\{{commas (List.replicate n s!"({cLane l})({x})")}};"]
  | .bin op l n, [d], [a, b] =>
    let bits := l.bits * n
    let t := cTy l n
    let portable := match op with
      | .add => s!"{d} = {a} + {b};"
      | .sub => s!"{d} = {a} - {b};"
      | .mul => s!"{d} = {a} * {b};"
      | .and => s!"{d} = {a} & {b};"
      | .or => s!"{d} = {a} | {b};"
      | .xor => s!"{d} = {a} ^ {b};"
      | .eq => s!"{d} = ({t})({a} == {b});"
      | .lt => s!"{d} = ({t})({a} < {b});"
      | .ltS => s!"{d} = ({t})(({cTyS l n}){a} < ({cTyS l n}){b});"
      | _ => s!"{d} = {helperName op l n}({a}, {b});"
    if bits != 256 && bits != 512 then .ok [portable]
    else if op == .eq || op == .lt || op == .ltS then .ok [s!"{d} = {wideCompareName op l n}({a}, {b});"]
    else
      let x86 := match op with
        | .add => some (x86WideBin "add" l bits a b)
        | .sub => some (x86WideBin "sub" l bits a b)
        | .mul => some s!"{x86WideMulName l n}({x86Vec bits a}, {x86Vec bits b})"
        | _ => none
      match x86 with
      | some expr => .ok (wideArm l bits s!"{d} = ({t}){expr};" portable)
      | none => .ok [portable]

  | .mulLane roundHigh l n idx, [d], [a, b] =>
    let t := cTy l n
    let sign := if roundHigh then "s" else "u"
    let nt := s!"{if roundHigh then "" else "u"}int{l.bits}x{n}_t"
    let op := if roundHigh then "vqrdmulhq" else "vmulq"
    let broadcast := cBroadcast n idx b
    let portable := if roundHigh then s!"{helperName .mulHiDblRound l n}({a}, {broadcast})"
      else s!"{a} * {broadcast}"
    let bits := l.bits * n
    if bits != 128 then
      if roundHigh then .ok [s!"{d} = {portable};"]
      else .ok (wideArm l bits
        s!"{d} = ({t}){x86WideBin "mullo" l bits a broadcast};" s!"{d} = {portable};")
    else
      .ok [aarch64If, s!"{d} = ({t}){op}_laneq_{sign}{l.bits}(({nt}){a}, ({nt}){b}, {idx});",
      avx2Elif, s!"{d} = {if roundHigh then portable else s!"({t}){x86MulLo l a broadcast}"};",
      "#else", s!"{d} = {portable};", "#endif"]
  | .mulAcc sub l n idx, [d], [acc, a, b] =>
    let t := cTy l n
    let nt := s!"uint{l.bits}x{n}_t"
    let op := if sub then "vmlsq" else "vmlaq"
    let (suffix, idx, rhs) := match idx with
      | none => ("", "", b)
      | some i => ("_laneq", s!", {i}", cBroadcast n i b)
    let x86Op := if sub then "sub" else "add"
    let bits := l.bits * n
    let portable := s!"{d} = {acc} {if sub then "-" else "+"} ({a} * {rhs});"
    if bits != 128 then
      let product := x86WideBin "mullo" l bits a rhs
      .ok (wideArm l bits s!"{d} = ({t}){x86WideBin x86Op l bits acc product};" portable)
    else
      .ok [aarch64If, s!"{d} = ({t}){op}{suffix}_u{l.bits}(({nt}){acc}, ({nt}){a}, ({nt}){b}{idx});",
      avx2Elif, s!"{d} = ({t})_mm_{x86Op}_epi{l.bits}({m128 acc}, {x86MulLo l a rhs});",
      "#else", portable, "#endif"]
  | .not _ _, [d], [a] => .ok [s!"{d} = ~{a};"]
  | .shift op l n k, [d], [a] =>
    let rot (k : Nat) : String :=
      if k % l.bits == 0 then s!"{d} = {a};"
      else s!"{d} = ({a} << {k % l.bits}) | ({a} >> {l.bits - k % l.bits});"
    .ok [match op with
      | .shl => if k == 0 then s!"{d} = {a};" else s!"{d} = {a} << {k};"
      | .shr => if k == 0 then s!"{d} = {a};" else s!"{d} = {a} >> {k};"
      | .sar => if k == 0 then s!"{d} = {a};" else s!"{d} = ({cTy l n})(({cTyS l n}){a} >> {k});"
      | .rotl => rot k
      | .rotr => rot (l.bits - k % l.bits)]
  | .mulWide hi l n, [d], [a, b] =>
    let h := n / 2
    let idx := commas ((List.range h).map fun i => toString ((if hi then h else 0) + i))
    let t := cTy (dbl l) h
    .ok [s!"{d} = __builtin_convertvector(__builtin_shufflevector({a}, {a}, {idx}), {t}) * " ++
         s!"__builtin_convertvector(__builtin_shufflevector({b}, {b}, {idx}), {t});"]
  | .mulWideS accumulate hi l n, [d], _ =>
    let h := n / 2
    let w := dbl l
    let wide := cTy w h
    let signedWide := cTyS w h
    let nt := s!"int{l.bits}x{n}_t"
    let wt := s!"int{w.bits}x{h}_t"
    let part (x : String) := if hi then s!"({nt}){x}" else s!"vget_low_s{l.bits}(({nt}){x})"
    let op := (if accumulate then "vmlal" else "vmull") ++ (if hi then "_high" else "")
    let idx := commas ((List.range h).map fun i => toString ((if hi then h else 0) + i))
    let sx (x : String) :=
      s!"({wide})__builtin_convertvector(__builtin_shufflevector(({cTyS l n}){x}, ({cTyS l n}){x}, {idx}), {signedWide})"
    let emit (acc : Option String) (a b : String) : Except String (List String) :=
      let armAcc := (acc.map fun x => s!"({wt}){x}, ").getD ""
      let portableAcc := (acc.map fun x => s!"{x} + ").getD ""
      let bits := l.bits * n
      let portable := s!"{d} = {portableAcc}({sx a} * {sx b});"
      if bits != 128 then
        let product := x86WideSignedProduct hi l n a b
        let x86 := (acc.map fun x => x86WideBin "add" w bits x product).getD product
        .ok (wideArm .w32 bits s!"{d} = ({wide}){x86};" portable)
      else
        let product := x86MulWideS hi l a b
        let x86 := (acc.map fun x => s!"_mm_add_epi{w.bits}({m128 x}, {product})").getD product
        .ok [aarch64If, s!"{d} = ({wide}){op}_s{l.bits}({armAcc}{part a}, {part b});",
          avx2Elif, s!"{d} = ({wide}){x86};", "#else",
          portable, "#endif"]
    match accumulate, args with
    | false, [a, b] => emit none a b
    | true, [acc, a, b] => emit (some acc) a b
    | _, _ => bad
  | .lane _ _ i, [d], [a] => .ok [s!"{d} = {a}[{i}];"]
  | .withLane l _ i, [d], [a, x] => .ok [s!"{d} = {a};", s!"{d}[{i}] = ({cLane l})({x});"]
  | .shuffle _ _ idx, [d], [a] =>
    .ok [s!"{d} = __builtin_shufflevector({a}, {a}, {commas (idx.map toString)});"]
  | .shuffle2 _ _ idx, [d], [a, b] =>
    .ok [s!"{d} = __builtin_shufflevector({a}, {b}, {commas (idx.map toString)});"]
  | .cast _ _ l2 n2, [d], [a] => .ok [s!"{d} = ({cTy l2 n2}){a};"]
  | .eor3 2, [d], [a, b, c] => .ok [s!"{d} = clv_eor3({a}, {b}, {c});"]
  | .rax1 2, [d], [a, b] => .ok [s!"{d} = clv_rax1({a}, {b});"]
  | .xar 2 k, [d], [a, b] => .ok [s!"{d} = CLV_XAR({a}, {b}, {k});"]
  | .bcax 2, [d], [a, b, c] => .ok [s!"{d} = clv_bcax({a}, {b}, {c});"]
  | .eor3 n, [d], [a, b, c] => .ok (wideSha3 n d "eor3" [a, b, c])
  | .rax1 n, [d], [a, b] => .ok (wideSha3 n d "rax1" [a, b])
  | .xar n k, [d], [a, b] => .ok (wideSha3 n d "xar" [a, b] k)
  | .bcax n, [d], [a, b, c] => .ok (wideSha3 n d "bcax" [a, b, c])
  | .lookup tn n, [d], [t, i] => .ok [s!"{d} = clv_lookup{tn}_{n}({t}, {i});"]
  | .tbl16, [d], [t, i] => .ok [s!"{d} = clv_tbl16({t}, {i});"]
  -- strided shuffles of one vector: of a loaded value LLVM makes one LD3
  | .deinterleave3, [da, db, dc], [w] =>
    let stride (k : Nat) : String := commas ((List.range 16).map fun i => toString (3 * i + k))
    .ok ([da, db, dc].zipIdx.map fun (d, k) => s!"{d} = __builtin_shufflevector({w}, {w}, {stride k});")
  -- one interleaving shuffle: of a stored value LLVM makes one ST4
  | .interleave4, [d], [a, b, c, e] =>
    let r32 := commas ((List.range 32).map toString)
    let mask := commas ((List.range 64).map fun j => toString ((j % 4) * 16 + j / 4))
    .ok [s!"{d} = __builtin_shufflevector(__builtin_shufflevector({a}, {b}, {r32}), " ++
         s!"__builtin_shufflevector({c}, {e}, {r32}), {mask});"]
  -- strided shuffles of one vector: of a loaded value LLVM makes one LD4
  | .deinterleave4, [da, db, dc, dd], [w] =>
    let stride (k : Nat) : String := commas ((List.range 16).map fun i => toString (4 * i + k))
    .ok ([da, db, dc, dd].zipIdx.map fun (d, k) => s!"{d} = __builtin_shufflevector({w}, {w}, {stride k});")
  -- one interleaving shuffle (the third operand widened to the width of the first two, its
  -- upper 16 lanes unused): of a stored value LLVM makes one ST3
  | .interleave3, [d], [a, b, c] =>
    let r32 := commas ((List.range 32).map toString)
    let wide := commas ((List.range 32).map fun i => if i < 16 then toString i else "-1")
    let mask := commas ((List.range 48).map fun j => toString ((j % 3) * 16 + j / 3))
    .ok [s!"{d} = __builtin_shufflevector(__builtin_shufflevector({a}, {b}, {r32}), " ++
         s!"__builtin_shufflevector({c}, {c}, {wide}), {mask});"]
  | .reduce op l n, [d], [a] => .ok [s!"{d} = {redHelperName op l n}({a});"]
  -- the bitwise select: LLVM makes it one BSL (or BIT / BIF) on NEON
  | .blend _ _, [d], [m, a, b] => .ok [s!"{d} = ({m} & {a}) | (~{m} & {b});"]
  | .popcount l n, [d], [a] => .ok [s!"{d} = clv_popcount_{n}u{l.bits}({a});"]
  -- shuffles that only move whole registers: no instruction for vectors of 128-bit parts
  | .concat _ n, [d], [a, b] =>
    .ok [s!"{d} = __builtin_shufflevector({a}, {b}, {commas ((List.range (2 * n)).map toString)});"]
  | .half hi _ n, [d], [a] =>
    let base := if hi then n / 2 else 0
    .ok [s!"{d} = __builtin_shufflevector({a}, {a}, {commas ((List.range (n / 2)).map fun i => toString (base + i))});"]
  | .maskBits n, [d], [a] => .ok [s!"{d} = clv_maskbits_{n}({a});"]
  | .compress 16, [d, c], [v, k] =>
    .ok [x86Ssse3If, s!"{c} = clv_x86_count16((unsigned)({k}) & 65535u);", "#else",
         s!"{c} = (uint64_t)clv_compress_count[(uint64_t)({k}) & 255] + clv_compress_count[((uint64_t)({k}) >> 8) & 255];",
         "#endif",
         s!"{d} = clv_compress16({v}, (uint64_t)({k}));"]
  | .compress n, [d, c], [v, k] =>
    .ok [s!"{d} = {wideCompressName .w8 n}({v}, (uint64_t)({k}), &{c});"]
  | .compressWide l n, [d, c], [v, k] =>
    let f := if l.bits * n == 128 then s!"clv_compress_u{l.bits}" else wideCompressName l n
    .ok [s!"{d} = {f}({v}, (uint64_t)({k}), &{c});"]
  | _, _, _ => bad

private def inl : String := "static inline __attribute__((always_inline, unused))"

/-- The condition of every NEON arm. `-DCLEVER_NO_HW` selects the portable arm, which is
how the two are tested against each other. -/
def neonIf : String := "#if defined(__ARM_NEON) && !defined(CLEVER_NO_HW)"
def sha3If : String := "#if defined(__ARM_FEATURE_SHA3) && !defined(CLEVER_NO_HW)"

/-- The condition of every arm written with clang's generic vector builtins
(`__builtin_reduce_max`, `__builtin_elementwise_add_sat`, vectors of `_Bool`): one
instruction on the targets that have it (NEON `UMAXV`, `UQADD`, ...; x86 `PADDUSB`,
`PMOVMSKB`, ...). The other arm is plain vector arithmetic or a loop over the lanes;
`-DCLEVER_NO_HW` selects it. -/
def builtinIf : String :=
  "#if defined(__clang__) && __clang_major__ >= 15 && !defined(CLEVER_NO_HW)"

/-- `#include <arm_neon.h>` under its feature test. -/
def neonInclude : List String := [neonIf, "#include <arm_neon.h>", "#endif"]

/-- The x86-64 SIMD intrinsics, available only to hardware-enabled builds. -/
def immintrinInclude : List String :=
  Prim.Hw.x86Include "defined(__x86_64__) && !defined(CLEVER_NO_HW)" "immintrin.h"

/-- The condition of the x86 arm of the byte-table lookups (`PSHUFB`, SSSE3 and later). -/
def ssse3If : String := "#if defined(__SSSE3__) && !defined(CLEVER_NO_HW)"

private def mulHelper (op : VBin) (l : W) (n : Nat) : List String :=
  let t := cTy l n
  let tw := cTy (dbl l) n
  let b := l.bits
  let head := s!"{inl} {t} {helperName op l n}({t} a, {t} b) \{"
  match op with
  | .mulHi =>
    [head,
     s!"  return __builtin_convertvector((__builtin_convertvector(a, {tw}) * __builtin_convertvector(b, {tw})) >> {b}, {t});",
     "}"]
  | _ =>
    let round := op == .mulHiDblRound
    let minLane := s!"({cLane l}){2 ^ (b - 1)}u"
    let mins := s!"({t})\{{commas (List.replicate n minLane)}}"
    let sx (x : String) : String :=
      s!"({tw})__builtin_convertvector(({cTyS l n}){x}, {cTyS (dbl l) n})"
    let portable :=
      [s!"  {tw} x = {sx "a"}, y = {sx "b"};",
       s!"  {tw} t = ((x * y) << 1){if round then s!" + ({cLane (dbl l)}){2 ^ (b - 1)}u" else ""};",
       s!"  {t} r = __builtin_convertvector(t >> {b}, {t});",
       s!"  return r ^ ({t})((a == {mins}) & (b == {mins}));"]
    if b * n == 128 then
      let q := s!"vq{if round then "r" else ""}dmulhq_s{b}"
      let nt := s!"int{b}x{n}_t"
      let x86 := if !round then [] else
        (if l == .w16 then
          [x86Elif "defined(__SSSE3__)",
           "  __m128i p = _mm_mulhrs_epi16((__m128i)a, (__m128i)b);"]
        else
          [avx2Elif,
           "  __m128i x = (__m128i)a, y = (__m128i)b;",
           "  __m128i bias = _mm_set1_epi64x(1LL << 30);",
           "  __m128i even = _mm_mul_epi32(x, y);",
           "  __m128i odd = _mm_mul_epi32(_mm_srli_epi64(x, 32), _mm_srli_epi64(y, 32));",
           "  even = _mm_srli_epi64(_mm_add_epi64(even, bias), 31);",
           "  odd = _mm_srli_epi64(_mm_add_epi64(odd, bias), 31);",
           "  __m128i p = _mm_blend_epi16(even, _mm_slli_epi64(odd, 32), 0xCC);"]) ++
        -- The sole overflowing product is min * min, which saturates to max.
        [s!"  return ({t})p ^ ({t})((a == {mins}) & (b == {mins}));"]
      [head, neonIf, s!"  return ({t}){q}(({nt})a, ({nt})b);"] ++ x86 ++ ["#else"] ++ portable ++
      ["#endif", "}"]
    else if round then
      let bits := b * n
      let p := x86Prefix bits
      let rt := s!"__m{bits}i"
      let x86 := if l == .w16 then
        [s!"  {rt} p = {p}_mulhrs_epi16({x86Vec bits "a"}, {x86Vec bits "b"});"]
      else
        let bias := if bits == 256 then "_mm256_set1_epi64x(1LL << 30)" else "_mm512_set1_epi64(1LL << 30)"
        let blend := if bits == 256 then "_mm256_blend_epi32(even, odd, 0xAA)"
          else "_mm512_mask_blend_epi32(0xAAAA, even, odd)"
        [s!"  {rt} x = {x86Vec bits "a"}, y = {x86Vec bits "b"};",
         s!"  {rt} even = {p}_mul_epi32(x, y);",
         s!"  {rt} odd = {p}_mul_epi32({p}_srli_epi64(x, 32), {p}_srli_epi64(y, 32));",
         s!"  even = {p}_srli_epi64({p}_add_epi64(even, {bias}), 31);",
         s!"  odd = {p}_slli_epi64({p}_srli_epi64({p}_add_epi64(odd, {bias}), 31), 32);",
         s!"  {rt} p = {blend};"]
      [head, x86If (wideFeatures l bits)] ++ x86 ++
        [s!"  return ({t})p ^ ({t})((a == {mins}) & (b == {mins}));", "#else"] ++ portable ++ ["#endif", "}"]
    else [head] ++ portable ++ ["}"]

/-- Compact four lanes at a time by shuffling each rank's fixed 16-entry table in a
register. The resulting byte indices refer to the original group, or have bit 7
set for an absent lane. Join adjacent groups in one shuffle per level. -/
private def x86CompressShuffle (l : W) : List String :=
  let size := l.bytes
  let group := 4 * size
  let bytes := List.range 16
  let signedByte (x : Nat) := if x < 128 then toString x else s!"-{256 - x}"
  let vec (f : Nat → Nat) := s!"_mm_setr_epi8({commas (bytes.map (signedByte ∘ f))})"
  let masks := (List.range (16 / group)).map fun i =>
    s!"_mm_set1_epi8((keep >> {4 * i}) & 15u)"
  let mask := if size == 4 then masks[0]!
    else if size == 2 then s!"_mm_unpacklo_epi64({masks[0]!}, {masks[1]!})"
    else
      let nibble (i : Nat) := s!"(((unsigned)(keep >> {4 * i}) & 15u) * 0x01010101u)"
      s!"_mm_setr_epi32({commas ((List.range 4).map nibble)})"
  let rank (r : Nat) := vec fun k =>
    let kept := (List.range 4).filter (fun j => k.testBit j)
    (kept[r]?.map (· * size)).getD 128
  let parts := (List.range 4).map fun r =>
    s!"_mm_and_si128(_mm_shuffle_epi8({rank r}, mask), {vec fun j => if j / size % 4 == r then 255 else 0})"
  let idx := parts.foldl (fun x y => s!"_mm_or_si128({x}, {y})") "_mm_setzero_si128()"
  let offsets := vec fun j => j / group * group + j % size
  [s!"  __m128i mask = {mask};",
   s!"  __m128i idx = _mm_add_epi8({idx}, {offsets});",
   "  __m128i packed = _mm_shuffle_epi8((__m128i)v, idx);"] ++
  (if size < 4 then [s!"  const __m128i bytes = {vec id};"] else []) ++
  (if size == 1 then
    [s!"  __m128i counts = _mm_shuffle_epi8({vec fun k => (List.range 4).countP (k.testBit ·)}, mask);",
     "  __m128i cuts = _mm_shuffle_epi32(counts, _MM_SHUFFLE(2, 2, 0, 0));",
     s!"  packed = clv_x86_compress_join(packed, bytes, {vec (· % 8)}, cuts, 4);"]
   else []) ++
  (if size < 4 then
    [s!"  __m128i cut = _mm_set1_epi8({size} * clv_x86_count16((unsigned)keep & {if size == 1 then 255 else 15}u));",
     "  packed = clv_x86_compress_join(packed, bytes, bytes, cut, 8);"]
   else [])

/-- `compressLanes` in C. On NEON it is two table lookups of the data,
as in simdjson's minifier: each half of the 16-bit mask selects from `clv_compress_thin` the
eight indices of its kept lanes, in order, followed by `0x80` (an index beyond the table:
`TBL` and `PSHUFB` both give 0); the high half's indices get 8 added. The first `TBL`
packs each half in place; the second, by the row of `clv_compress_join` for the low half's
count `c`, moves the high half's lanes down to `c ..` and leaves 0 above them. The counts
come from `clv_compress_count` (the population count of a byte: one load instead of a
move to a vector register, `CNT`, `ADDV` and a move back). The portable arm is a loop over
the lanes. -/
def compressHelper : List String :=
  let thin (b : Nat) : String :=
    let kept := (List.range 8).filter fun i => (b >>> i) % 2 == 1
    let bytes := kept ++ List.replicate (8 - kept.length) 0x80
    let v := (bytes.zipIdx.map fun (x, j) => x <<< (8 * j)).foldl (· + ·) 0
    s!"0x{String.mk ((Nat.toDigits 16 v).reverse ++ List.replicate 16 '0' |>.take 16).reverse}ull"
  let join (c : Nat) : String :=
    let row := (List.range 16).map fun j =>
      if j < c then j else if j < c + 8 then 8 + j - c else 0x80
    s!"  \{{commas (row.map toString)}}"
  let rows (xs : List String) : List String :=
    xs.zipIdx.map fun (x, i) => if i + 1 == xs.length then x else x ++ ","
  let thinRows := (List.range 32).map fun r =>
    "  " ++ commas ((List.range 8).map fun c => thin (8 * r + c))
  let countRows := (List.range 16).map fun r =>
    "  " ++ commas ((List.range 16).map fun c => toString ((Nat.toDigits 2 (16 * r + c)).filter (· == '1')).length)
  [s!"static const uint64_t clv_compress_thin[256] __attribute__((unused, aligned(64))) = \{"] ++
  rows thinRows ++ ["};",
   s!"static const uint8_t clv_compress_count[256] __attribute__((unused, aligned(64))) = \{"] ++
  rows countRows ++ ["};",
   s!"static const uint8_t clv_compress_join[9][16] __attribute__((unused, aligned(16))) = \{"] ++
  rows ((List.range 9).map join) ++ ["};",
   s!"{inl} {cTy .w8 16} clv_compress16({cTy .w8 16} v, uint64_t k) \{",
   neonIf,
   "  uint64_t lo = clv_compress_thin[k & 255];",
   "  uint64_t hi = clv_compress_thin[(k >> 8) & 255] + 0x0808080808080808ull;",
   "  uint8x16_t t = vqtbl1q_u8((uint8x16_t)v, vcombine_u8(vcreate_u8(lo), vcreate_u8(hi)));",
   s!"  return ({cTy .w8 16})vqtbl1q_u8(t, vld1q_u8(clv_compress_join[clv_compress_count[k & 255]]));",
   vbmi2Elif,
   s!"  return ({cTy .w8 16})_mm_maskz_compress_epi8((__mmask16)k, (__m128i)v);",
   x86Elif "defined(__SSSE3__)",
   "  uint64_t keep = k;"] ++ x86CompressShuffle .w8 ++
  [s!"  return ({cTy .w8 16})packed;",
   "#el" ++ ssse3If.drop 1,
   "  uint64_t lo = clv_compress_thin[k & 255];",
   "  uint64_t hi = clv_compress_thin[(k >> 8) & 255] + 0x0808080808080808ull;",
   "  __m128i t = _mm_shuffle_epi8((__m128i)v, _mm_set_epi64x((long long)hi, (long long)lo));",
   s!"  return ({cTy .w8 16})_mm_shuffle_epi8(t, _mm_loadu_si128((const __m128i *)clv_compress_join[clv_compress_count[k & 255]]));",
   "#else",
   s!"  {cTy .w8 16} r = \{0};",
   "  int c = 0;",
   "  for (int i = 0; i < 16; i++) if ((k >> i) & 1) r[c++] = v[i];",
   "  return r;",
   "#endif", "}"]

/-- `tbl16` in C: one `TBL` (AArch64 NEON), one `PSHUFB` after the saturating add that gives
every index of 16 or more its top bit (SSSE3; see `lookups` in `cPrelude`), one
`i8x16.swizzle` (wasm SIMD), or portable code. None of them has an address or a branch that
depends on the index lanes.

The portable code works on eight lanes in a 64-bit word. Each of the four low index bits
becomes a mask (all ones in the lanes whose bit is set), and so does "the high four bits are
0"; then a fixed tree of 15 masked selects over the 16 splatted table bytes, each
`a ^ ((a ^ b) & m)`, and the range mask. The five masks pass through the value barrier of
`clv_ct_bool` (`Clever/Prim/Ct.lean`), so the compiler does not know that a mask byte is 0 or
all ones and cannot turn the selects into branches or the tree into a table read; vectors are
not used because a target without them would compare lane by lane. -/
def tbl16Helper : List String :=
  let t16 := cTy .w8 16
  let splat (j : Nat) : String :=
    s!"((({if j < 8 then "a" else "b"} >> {8 * (j % 8)}) & 255u) * one)"
  let pick (m a b : String) : String := s!"clv_tbl16_pick({m}, {a}, {b})"
  let mask (k : Nat) : String :=
    s!"  uint64_t m{k} = clv_tbl16_mask({if k == 0 then "x" else s!"(x >> {k})"} & one);"
  let level (out inp : String) (n m : Nat) : List String := (List.range n).map fun k =>
    s!"  uint64_t {out}{k} = {pick s!"m{m}" s!"{inp}{2 * k}" s!"{inp}{2 * k + 1}"};"
  ["#if !((defined(__ARM_NEON) && defined(__aarch64__)) || defined(__SSSE3__) || defined(__wasm_simd128__)) || defined(CLEVER_NO_HW)",
   s!"{inl} uint64_t clv_tbl16_mask(uint64_t u) \{",
   "  uint64_t m = (u << 8) - u;",
   "#if defined(__clang__) || defined(__GNUC__)",
   "  __asm__ volatile(\"\" : \"+r\"(m));",
   "#endif",
   "  return m;", "}",
   s!"{inl} uint64_t clv_tbl16_pick(uint64_t m, uint64_t a, uint64_t b) \{ return a ^ ((a ^ b) & m); }",
   s!"{inl} uint64_t clv_tbl16_half(uint64_t a, uint64_t b, uint64_t x) \{",
   "  const uint64_t one = 0x0101010101010101ull;"] ++
  (List.range 4).map mask ++
  ["  uint64_t in = clv_tbl16_mask(~((x >> 4) | (x >> 5) | (x >> 6) | (x >> 7)) & one);"] ++
  ((List.range 8).map fun k =>
    s!"  uint64_t p{k} = {pick "m0" (splat (2 * k)) (splat (2 * k + 1))};") ++
  level "q" "p" 4 1 ++ level "s" "q" 2 2 ++
  [s!"  return {pick "m3" "s0" "s1"} & in;", "}", "#endif",
   s!"{inl} {t16} clv_tbl16({t16} t, {t16} i) \{",
   "#if defined(__ARM_NEON) && defined(__aarch64__) && !defined(CLEVER_NO_HW)",
   s!"  return ({t16})vqtbl1q_u8((uint8x16_t)t, (uint8x16_t)i);",
   "#el" ++ ssse3If.drop 1,
   s!"  return ({t16})_mm_shuffle_epi8((__m128i)t, _mm_adds_epu8((__m128i)i, _mm_set1_epi8(0x70)));",
   "#elif defined(__wasm_simd128__) && !defined(CLEVER_NO_HW)",
   "  typedef signed char i8x16 __attribute__((vector_size(16)));",
   s!"  return ({t16})__builtin_wasm_swizzle_i8x16((i8x16)t, (i8x16)i);",
   "#else",
   "  uint64_t a, b, x, y, r[2];",
   s!"  {t16} d;",
   "  __builtin_memcpy(&a, &t, 8);",
   "  __builtin_memcpy(&b, (const char *)&t + 8, 8);",
   "  __builtin_memcpy(&x, &i, 8);",
   "  __builtin_memcpy(&y, (const char *)&i + 8, 8);",
   "  r[0] = clv_tbl16_half(a, b, x);",
   "  r[1] = clv_tbl16_half(a, b, y);",
   "  __builtin_memcpy(&d, r, 16);",
   "  return d;",
   "#endif", "}"]

private def compressInsert (l : W) (n i : Nat) : String :=
  let sources := commas ((i :: (List.range (n - 1)).map (· + n)).map toString)
  s!"  packed ^= (packed ^ __builtin_shufflevector(v, packed, {sources})) & " ++
    s!"({cLane l})(0u - ((keep >> {i}) & 1u));"

/-- For each of four output ranks, a 16-byte table maps the keep nibble to the source
byte offset of that rank. Missing ranks use an out-of-range index. Both halves of the
eight-lane form do this in parallel, then a second shuffle joins them at the low count.
The only reads are of fixed constants or operands. The portable path inserts each lane
under a bit mask, scanning from the highest lane down so the ordering is stable. -/
private def compressWideHelper (l : W) (n : Nat) : List String :=
  let t := cTy l n
  let byteOffsets := List.range 16
  let vecBytes (f : Nat → Nat) := s!"\{{commas (byteOffsets.map (toString ∘ f))}}"
  let byteIndex (rank mask : Nat) : Nat :=
    let kept := (List.range 4).filter (fun i => mask.testBit i)
    (kept[rank]?.map (· * l.bytes)).getD 128
  let table := (List.range 4).map fun r => vecBytes (byteIndex r)
  let join := if n == 8 then
    ["  const uint8x16_t bytes = " ++ vecBytes id ++ ";",
     "  uint8x16_t cut = vdupq_n_u8((uint8_t)(2 * __builtin_popcount((unsigned)keep & 15u)));",
     "  uint8x16_t high = vaddq_u8(bytes, vsubq_u8(vdupq_n_u8(8), cut));",
     "  packed = vqtbl1q_u8(packed, vbslq_u8(vcltq_u8(bytes, cut), bytes, high));"] else []
  [s!"{inl} {t} clv_compress_u{l.bits}({t} v, uint64_t keep, uint64_t *count) \{",
   x86Ssse3If, s!"  *count = clv_x86_count16((unsigned)keep & {2 ^ n - 1}u);",
   "#else", s!"  *count = (uint64_t)__builtin_popcount((unsigned)keep & {2 ^ n - 1}u);", "#endif",
   aarch64If,
   s!"  const uint8x16x4_t table = \{ .val = \{{commas table}} };",
   "  const uint8x16_t ranks = " ++ vecBytes (fun j => 16 * (j / l.bytes % 4)) ++ ";",
   "  const uint8x16_t offsets = " ++ vecBytes (fun j => (if n == 8 && j >= 8 then 8 else 0) + j % l.bytes) ++ ";",
   "  uint8_t lo = (uint8_t)(keep & 15u);"] ++
  (if n == 8 then
    ["  uint8_t hi = (uint8_t)((keep >> 4) & 15u);",
     "  uint8x16_t mask = vcombine_u8(vdup_n_u8(lo), vdup_n_u8(hi));"]
   else ["  uint8x16_t mask = vdupq_n_u8(lo);"]) ++
  ["  uint8x16_t idx = vqtbl4q_u8(table, vaddq_u8(mask, ranks));",
   "  uint8x16_t packed = vqtbl1q_u8((uint8x16_t)v, vaddq_u8(idx, offsets));"] ++ join ++
  [s!"  return ({t})packed;", if l == .w16 then vbmi2Elif else avx512Elif,
   s!"  return ({t})_mm_maskz_compress_epi{l.bits}((__mmask8)keep, (__m128i)v);",
   x86Elif "defined(__SSSE3__)"] ++ x86CompressShuffle l ++
  [s!"  return ({t})packed;", "#else", s!"  {t} packed = ({t})\{0};"] ++
  ((List.range n).reverse.map (compressInsert l n)) ++ ["  return packed;", "#endif", "}"]

/-- AVX2 compacts each 128-bit chunk, then places its bytes at the prefix count.
PSHUFB sees offsets 0..15 with bit 7 clear and zeroes every other position. Both
the lookup and the merge for U16/U32 use fixed addresses, even with a secret mask. -/
private def wideCompressHelper (l : W) (n : Nat) : List String := Id.run do
  let bits := l.bits * n
  let t := cTy l n
  let lanes := 128 / l.bits
  let half := cTy l lanes
  let regs := bits / 256
  let features := avx512Features bits ++
    (if l == .w32 then "" else " && defined(__AVX512BW__) && defined(__AVX512VBMI2__)")
  let mask := if n == 64 then "keep" else s!"keep & {2^n - 1}ull"
  let mut avx2 := #[
    s!"  const __m256i ranks = _mm256_setr_epi8({commas ((List.range 32).map toString)});",
    "  const __m256i bound = _mm256_set1_epi8(0x70);",
    "  unsigned offset = 0;"]
  for j in [0:regs] do
    avx2 := avx2.push s!"  __m256i out{j} = _mm256_setzero_si256();"
  for i in [0:2*regs] do
    let indices := commas ((List.range lanes).map fun j => toString (i * lanes + j))
    avx2 := avx2 ++ #["  {",
      s!"    uint64_t k = (keep >> {lanes*i}) & {2^lanes-1}u;",
      s!"    {half} chunk = __builtin_shufflevector(v, v, {indices});",
      "    uint64_t count;"]
    avx2 := avx2 ++ (if l == .w8 then #["    __m128i packed = (__m128i)clv_compress16(chunk, k);",
        "    count = clv_x86_count16((unsigned)k);"]
      else #[s!"    __m128i packed = (__m128i)clv_compress_u{l.bits}(chunk, k, &count);"])
    avx2 := avx2.push "    __m256i bytes = _mm256_broadcastsi128_si256(packed);"
    for j in [0:i/2+1] do
      avx2 := avx2 ++ #[
        s!"    __m256i r{j} = _mm256_sub_epi8(ranks, _mm256_set1_epi8((char)((int)offset - {32*j})));",
        s!"    out{j} = _mm256_or_si256(out{j}, _mm256_shuffle_epi8(bytes, _mm256_adds_epu8(r{j}, bound)));"]
    avx2 := avx2 ++ #[s!"    offset += (unsigned)count * {l.bytes};", "  }"]
  let joined := if regs == 1 then s!"({t})out0" else
    let half := cTy l (n / 2)
    s!"__builtin_shufflevector(({half})out0, ({half})out1, {commas ((List.range n).map toString)})"
  let portable := if l == .w8 then
    ["  unsigned c = 0;", s!"  for (unsigned i = 0; i < {n}; i++) if ((keep >> i) & 1) packed[c++] = v[i];"]
    else (List.range n).reverse.map (compressInsert l n)
  return [s!"{inl} {t} {wideCompressName l n}({t} v, uint64_t keep, uint64_t *out_count) \{",
    x86If features, s!"  *out_count = (uint64_t)__builtin_popcountll({mask});",
    s!"  return ({t}){x86Prefix bits}_maskz_compress_epi{l.bits}((__mmask{max n 8})keep, {x86Vec bits "v"});",
    avx2Elif] ++ avx2.toList ++
    [s!"  *out_count = offset / {l.bytes};", s!"  return {joined};",
     "#else", s!"  *out_count = (uint64_t)__builtin_popcountll({mask});", s!"  {t} packed = \{0};"] ++
    portable ++ ["  return packed;", "#endif", "}"]

private def rangeList (a b : Nat) : String := commas ((List.range (b - a)).map fun k => toString (a + k))

/-- `body` for wasm SIMD, `rest` elsewhere. -/
private def wasmArm (l : W) (body rest : List String) : List String :=
  ["#if defined(__wasm_simd128__) && !defined(CLEVER_NO_HW)",
   s!"  typedef int{l.bits}_t sv __attribute__((vector_size(16)));",
   s!"  typedef {cLane l} uv __attribute__((vector_size(16)));"] ++ body ++ ["#else"] ++ rest ++ ["#endif"]

/-- The `k`-th 16-byte part of `x`, `n` lanes of width `l`, as a wasm vector of signed lanes. -/
private def wasmPart (x : String) (l : W) (n k : Nat) : String :=
  let c := 128 / l.bits
  if n == c then s!"(sv){x}"
  else s!"(sv)__builtin_shufflevector({x}, {x}, {rangeList (c * k) (c * k + c)})"

/-- `laneMask` in wasm SIMD: one `bitmask` per 16 bytes. -/
private def wasmLaneMask (l : W) (n : Nat) : List String :=
  let c := 128 / l.bits
  let part (k : Nat) := s!"((uint64_t)(uint32_t)__builtin_wasm_bitmask_i{l.bits}x{c}({wasmPart "a" l n k}) << {c * k})"
  [s!"  return {" | ".intercalate ((List.range (n / c)).map part)};"]

/-- `maskBits` in wasm SIMD: keep each lane's own bit, then the lanes that are not 0. -/
private def wasmMaskBits (n : Nat) : List String :=
  let part (k : Nat) :=
    s!"((uint64_t)(uint32_t)__builtin_wasm_bitmask_i8x16((sv)(((uv){wasmPart "a" .w8 n k} & w) != 0)) << {16 * k})"
  [s!"  const uv w = \{1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128};",
   s!"  return {" | ".intercalate ((List.range (n / 16)).map part)};"]

/-- `lookupN` in wasm SIMD: one `swizzle` (0 for an index of 16 or more) per 16 table bytes
and 16 indices. -/
private def wasmLookup (tn n : Nat) : List String :=
  let part (k : Nat) : List String :=
    s!"  const uv x{k} = (uv){wasmPart "i" .w8 n k};" ::
    [s!"  const uv p{k} = {" | ".intercalate ((List.range (tn / 16)).map fun r =>
      s!"(uv)__builtin_wasm_swizzle_i8x16({wasmPart "t" .w8 tn r}, (sv)(x{k} - {16 * r}))")};"]
  (List.range (n / 16)).flatMap part ++
  (if n == 16 then ["  return p0;"]
   else if n == 32 then [s!"  return __builtin_shufflevector(p0, p1, {rangeList 0 32});"]
   else
    [s!"  const {cTy .w8 32} lo = __builtin_shufflevector(p0, p1, {rangeList 0 32});",
     s!"  const {cTy .w8 32} hi = __builtin_shufflevector(p2, p3, {rangeList 0 32});",
     s!"  return __builtin_shufflevector(lo, hi, {rangeList 0 64});"])

/-- The `k`-th `part`-bit register of `x`, a vector of `total` bits with lanes of `lane` bits. -/
private def x86Part (x : String) (total lane part k : Nat) : String :=
  if total == part then s!"(__m{part}i){x}"
  else
    let c := part / lane
    s!"(__m{part}i)__builtin_shufflevector({x}, {x}, {rangeList (c * k) (c * k + c)})"

/-- One arm per x86 register width for a vector of `total` bits: AVX-512 for a 512-bit vector
(under `features512`), AVX2 for 256 bits or more, else SSE2, which every x86-64 has. `body`
prints the arm for a register width. -/
private def x86Arms (total : Nat) (features512 : String) (body : Nat → List String) :
    List (String × List String) :=
  (if total == 512 then [(features512, body 512)] else []) ++
  (if total >= 256 then [("defined(__AVX2__)", body 256)] else []) ++
  [("defined(__SSE2__)", body 128)]

private def printX86Arms (arms : List (String × List String)) : List String :=
  arms.flatMap fun (cond, body) => x86Elif cond :: body

/-- `laneMask` on x86: the instructions that collect the top bit of every lane. U16 lanes have
none below AVX-512BW, so a signed saturating pack to bytes (it keeps the sign) comes first. -/
private def x86LaneMask (l : W) (n : Nat) : List String :=
  let total := l.bits * n
  let join (parts : List String) (lanes : Nat) : List String :=
    [s!"  return {" | ".intercalate (parts.zipIdx.map fun (p, k) =>
        if k == 0 then s!"(uint64_t)({p})" else s!"((uint64_t)({p}) << {lanes * k})")};"]
  let feature := if l.bits < 32 then "defined(__AVX512F__) && defined(__AVX512BW__)"
    else "defined(__AVX512F__) && defined(__AVX512DQ__)"
  let part := x86Part "a" total l.bits
  printX86Arms <| x86Arms total feature fun reg =>
    let regs := (List.range (total / reg)).map (part reg)
    let p := if reg == 128 then "_mm" else s!"_mm{reg}"
    if reg == 512 then join [s!"_mm512_movepi{l.bits}_mask((__m512i)a)"] n
    else match l with
      | .w8 => join (regs.map fun r => s!"(uint32_t){p}_movemask_epi8({r})") (reg / 8)
      | .w16 =>
        if total == 128 then [s!"  return (uint64_t)((uint32_t)_mm_movemask_epi8(_mm_packs_epi16({part 128 0}, _mm_setzero_si128())));"]
        else if reg == 256 && total == 512 then
          ["  __m256i p = _mm256_packs_epi16(" ++ commas regs ++ ");",
           "  return (uint64_t)(uint32_t)_mm256_movemask_epi8(_mm256_permute4x64_epi64(p, 0xD8));"]
        else
          let xs := (List.range (total / 256)).map fun k =>
            s!"(uint32_t)_mm_movemask_epi8(_mm_packs_epi16({part 128 (2 * k)}, {part 128 (2 * k + 1)}))"
          join xs 16
      | _ =>
        let (suffix, ty) := if l == .w32 then ("ps", "") else ("pd", "d")
        join (regs.map fun r => s!"(uint32_t){p}_movemask_{suffix}((__m{reg}{ty}){r})") (reg / l.bits)

/-- `maskBits` on x86: a byte equals its weight after the `and` exactly when its bit is set. -/
private def x86MaskBits (n : Nat) : List String :=
  let total := 8 * n
  printX86Arms <| x86Arms total "defined(__AVX512F__) && defined(__AVX512BW__)" fun reg =>
    let w := "(long long)0x8040201008040201ull"
    if reg == 512 then
      [s!"  return (uint64_t)_mm512_test_epi8_mask((__m512i)a, _mm512_set1_epi64({w}));"]
    else
      let p := if reg == 128 then "_mm" else "_mm256"
      let parts := (List.range (total / reg)).map fun k =>
        let x := s!"(uint64_t)(uint32_t){p}_movemask_epi8({p}_cmpeq_epi8({p}_and_si{reg}({x86Part "a" total 8 reg k}, w), w))"
        if k == 0 then x else s!"({x} << {reg / 8 * k})"
      [s!"  const __m{reg}i w = {p}_set1_epi64x({w});", s!"  return {" | ".intercalate parts};"]

/-- Is some lane nonzero (`any`), or every lane (`all`)? On x86 a compare against zero and a
byte mask: LLVM's own reduction for `all` goes through `PHMINPOSUW`, twice the latency. For
`any` the registers are or-ed first; for `all` it is the compare results. -/
private def x86AnyAll (all : Bool) (l : W) (n : Nat) : List String :=
  let total := l.bits * n
  let feature := if l.bits < 32 then "defined(__AVX512F__) && defined(__AVX512BW__)"
    else "defined(__AVX512F__)"
  printX86Arms <| (x86Arms total feature fun reg =>
    if reg == 512 then
      [s!"  return _mm512_test_epi{l.bits}_mask((__m512i)a, (__m512i)a) {if all then s!"== (__mmask{n}){2 ^ n - 1}ull" else "!= 0"};"]
    else
      let p := if reg == 128 then "_mm" else "_mm256"
      let full := if reg == 128 then "0xFFFF" else "-1"
      -- SSE2 has no 64-bit compare: a U64 lane is zero when both its U32 halves are
      let cmp (x : String) := if l == .w64 && reg == 128 && all then
          s!"clv_x86_zero64({x})" else s!"{p}_cmpeq_epi{if all then l.bits else 8}({x}, {p}_setzero_si{reg}())"
      let regs := (List.range (total / reg)).map (x86Part "a" total l.bits reg)
      let orAll (xs : List String) := match xs with
        | [] => ""
        | x :: xs => xs.foldl (fun a b => s!"{p}_or_si{reg}({a}, {b})") x
      if all then [s!"  return {p}_movemask_epi8({orAll (regs.map cmp)}) == 0;"]
      else [s!"  return {p}_movemask_epi8({cmp (orAll regs)}) != {full};"])

/-- `lookupN` for 32 or 64 indices on x86 with registers of 256 or 512 bits: `PSHUFB` looks up
within each 128-bit part, so every 16 bytes of the table are broadcast to all parts. The index
bias is that of the 128-bit form. With AVX-512 VBMI a table of 32 or 64 bytes is one `VPERMB`
under the range mask. -/
private def x86WideLookup (tn n : Nat) : List String :=
  let regs := tn / 16
  let total := 8 * n
  let rt := cTy .w8 n
  let vbmi : List (String × List String) := if tn == 16 then [] else
    let tableV := if tn == 64 then "(__m512i)t" else "_mm512_castsi256_si512((__m256i)t)"
    let index := if n == 64 then "(__m512i)i" else if n == 32 then "_mm512_castsi256_si512((__m256i)i)"
      else "_mm512_castsi128_si512((__m128i)i)"
    let r := s!"_mm512_maskz_permutexvar_epi8(_mm512_cmplt_epu8_mask(x, _mm512_set1_epi8({tn})), x, {tableV})"
    [("defined(__AVX512F__) && defined(__AVX512BW__) && defined(__AVX512VBMI__)",
      [s!"  const __m512i x = {index};",
       s!"  return ({rt}){if n == 64 then r else s!"_mm512_castsi512_si{total}({r})"};"])]
  let wide (reg : Nat) : List String :=
    let p := s!"_mm{reg}"
    let bcast := if reg == 256 then "_mm256_broadcastsi128_si256" else "_mm512_broadcast_i32x4"
    let one (j r : Nat) : String :=
      let x := if r == 0 then s!"x{j}" else s!"{p}_sub_epi8(x{j}, {p}_set1_epi8({16 * r}))"
      s!"{p}_shuffle_epi8(q{r}, {p}_adds_epu8({x}, k))"
    let part (j : Nat) : List String :=
      let all := (List.range regs).foldl (fun acc r =>
        if r == 0 then one j 0 else s!"{p}_or_si{reg}({acc}, {one j r})") ""
      [s!"  const __m{reg}i x{j} = {x86Part "i" total 8 reg j};", s!"  const __m{reg}i p{j} = {all};"]
    [s!"  const __m{reg}i k = {p}_set1_epi8(0x70);"] ++
    ((List.range regs).map fun r => s!"  const __m{reg}i q{r} = {bcast}({x86Part "t" (8 * tn) 8 128 r});") ++
    (List.range (total / reg)).flatMap part ++
    [if total == reg then s!"  return ({rt})p0;"
     else s!"  return __builtin_shufflevector(({cTy .w8 32})p0, ({cTy .w8 32})p1, {rangeList 0 64});"]
  printX86Arms <| vbmi ++
    (if n == 64 then [("defined(__AVX512F__) && defined(__AVX512BW__)", wide 512)] else []) ++
    (if n >= 32 then [("defined(__AVX2__)", wide 256)] else [])

/-- `laneBoundName` in C. On x86 the registers are first merged by the minimum (maximum), then
one compare and a byte mask decide; elsewhere the reduction is compared. -/
private def laneBoundHelper (isMax : Bool) (n : Nat) : List String :=
  let total := 8 * n
  let arms := x86Arms total "defined(__AVX512F__) && defined(__AVX512BW__)" fun reg =>
    let p := if reg == 128 then "_mm" else s!"_mm{reg}"
    if reg == 512 then
      [s!"  return _mm512_cmp{if isMax then "ge" else "lt"}_epu8_mask((__m512i)a, _mm512_set1_epi8((char)b)) != 0;"]
    else
      let op := s!"{p}_{if isMax then "max" else "min"}_epu8"
      let m := match (List.range (total / reg)).map (x86Part "a" total 8 reg) with
        | [] => ""
        | x :: xs => xs.foldl (fun x y => s!"{op}({x}, {y})") x
      let bound := if isMax then "b" else "(b - 1)"
      [s!"  const __m{reg}i m = {m};"] ++
      (if isMax then [s!"  if (b == 128) return {p}_movemask_epi8(m) != 0;"] else []) ++
      [s!"  return {p}_movemask_epi8({p}_cmpeq_epi8({op}(m, {p}_set1_epi8((char){bound})), m)) != 0;"]
  let printed := printX86Arms arms
  [s!"static inline __attribute__((always_inline, unused)) _Bool {laneBoundName isMax n}({cTy .w8 n} a, uint8_t b) \{",
   "#" ++ printed.head!.drop 3] ++ printed.tail ++
  ["#else", s!"  return {redHelperName (if isMax then .max else .min) .w8 n}(a) {if isMax then ">=" else "<"} b;",
   "#endif", "}"]

/-- Primitives whose helpers have an arm in x86 intrinsics. -/
def usesX86 : VecPrim → Bool
  | .maskBits _ | .lookup .. | .reduce .mask .. | .reduce .any .. | .reduce .all .. => true
  | .reduce .min .w8 _ | .reduce .max .w8 _ => true
  | _ => false

/-- A comparison of vectors wider than the machine's registers, one register at a time, each
result behind an empty `asm`. LLVM otherwise keeps the whole result as a vector of `i1` (64
lanes of it on AVX2 or NEON), and once that reaches a mask, a test or an `and` with another
comparison it is taken apart lane by lane: over a hundred `VPEXTRB` / `UMOV` per block. Behind
the `asm` a result is what the instruction gives, bytes in a register. Where one register holds
the vector the plain comparison is right. -/
private def wideCompareHelper (op : VBin) (l : W) (n : Nat) : List String :=
  let total := l.bits * n
  let t := cTy l n
  let st (c : Nat) := if op == .ltS then cTyS l c else cTy l c
  let sym := if op == .eq then "==" else "<"
  let plain := s!"  return ({t})(({st n})a {sym} ({st n})b);"
  let split (reg : Nat) (constraint : String) : List String :=
    let c := reg / l.bits
    let h := cTy l c
    let k := total / reg
    let half (v : String) (j : Nat) :=
      s!"({st c})__builtin_shufflevector({v}, {v}, {rangeList (c * j) (c * j + c)})"
    let rec join (fuel : Nat) (xs : List String) (lanes : Nat) : String := match fuel, xs with
      | _, [x] => x
      | 0, _ => ""
      | f + 1, xs =>
        let m := xs.length / 2
        s!"__builtin_shufflevector({join f (xs.take m) (lanes / 2)}, {join f (xs.drop m) (lanes / 2)}, {rangeList 0 lanes})"
    (List.range k).flatMap (fun j =>
      [s!"  {h} r{j} = ({h})({half "a" j} {sym} {half "b" j});",
       s!"  __asm__(\"\" : \"+{constraint}\"(r{j}));"]) ++
    [s!"  return {join 3 ((List.range k).map fun j => s!"r{j}") n};"]
  let native := "defined(__x86_64__) && " ++ wideFeatures l total
  [s!"static inline __attribute__((always_inline, unused)) {t} {wideCompareName op l n}({t} a, {t} b) \{",
   s!"#if defined(CLEVER_NO_HW) || !(defined(__clang__) || defined(__GNUC__)) || ({native})", plain] ++
  (if total == 512 then ["#elif defined(__x86_64__) && defined(__AVX2__)"] ++ split 256 "x" else []) ++
  ["#elif defined(__x86_64__)"] ++ split 128 "x" ++
  ["#elif defined(__aarch64__)"] ++ split 128 "w" ++ ["#else", plain, "#endif", "}"]

/-- C definitions the emitted statements need (helper functions; the typedefs come from the
C printer, see `cTypes`). -/
def cPrelude (_wasm : Bool) (used : List VecPrim) (headers := true) : List String :=
  let wideX86 := used.any fun
    | .bin op l n => (l.bits * n == 256 || l.bits * n == 512) &&
      (op == .add || op == .sub || op == .mul || op == .mulHiDblRound)
    | .eor3 n | .rax1 n | .xar n _ | .bcax n => n > 2
    | _ => false
  let incl := if !headers then [] else (if used.any usesNeon then neonInclude else []) ++
    (if wideX86 || used.any (fun p => usesNeon p || usesX86 p) then immintrinInclude else []) ++
    (if used.any (fun p => p matches .lookup .. || p == .tbl16 || p matches .compress ..) then
      Prim.Hw.x86Include "defined(__SSSE3__) && !defined(CLEVER_NO_HW)" "tmmintrin.h" else [])
  let muls := (used.filterMap fun
    | .bin op l n => if op == .mulHi || op == .mulHiDbl || op == .mulHiDblRound
        then some (op, l, n) else none
    | .mulLane true l n _ => some (.mulHiDblRound, l, n)
    | _ => none).eraseDups.flatMap fun (op, l, n) => mulHelper op l n
  let t := cTy .w64 2
  let nv (x : String) : String := s!"(uint64x2_t){x}"
  let fn3 (name neon ternary avx2 portable : String) : List String :=
    [s!"{inl} {t} clv_{name}({t} a, {t} b, {t} c) \{", sha3If,
     s!"  return ({t}){neon}({nv "a"}, {nv "b"}, {nv "c"});",
     avx512Elif, s!"  return ({t})_mm_ternarylogic_epi64({ternary});",
     avx2Elif, s!"  return ({t})_mm_xor_si128((__m128i)a, {avx2});", "#else",
     s!"  return {portable};", "#endif", "}"]
  let eor3 := if used.contains (.eor3 2) then
    fn3 "eor3" "veor3q_u64" "(__m128i)a, (__m128i)b, (__m128i)c, 0x96"
      "_mm_xor_si128((__m128i)b, (__m128i)c)" "a ^ b ^ c" else []
  let bcax := if used.contains (.bcax 2) then
    fn3 "bcax" "vbcaxq_u64" "(__m128i)a, (__m128i)c, (__m128i)b, 0xD2"
      "_mm_andnot_si128((__m128i)c, (__m128i)b)" "a ^ (b & ~c)" else []
  let rax1 := if used.contains (.rax1 2) then
    [s!"{inl} {t} clv_rax1({t} a, {t} b) \{", sha3If,
     s!"  return ({t})vrax1q_u64({nv "a"}, {nv "b"});",
     avx512Elif, s!"  return ({t})_mm_xor_si128((__m128i)a, _mm_rol_epi64((__m128i)b, 1));",
     avx2Elif, s!"  return ({t})_mm_xor_si128((__m128i)a, _mm_or_si128(_mm_slli_epi64((__m128i)b, 1), _mm_srli_epi64((__m128i)b, 63)));",
     "#else",
     "  return a ^ ((b << 1) | (b >> 63));", "#endif", "}"] else []
  let xar := if used.any (· matches .xar 2 _) then
    [s!"{inl} {t} clv_xar({t} a, {t} b, unsigned k) \{",
     s!"  {t} x = a ^ b;",
     "  return (x >> (k & 63)) | (x << ((64 - k) & 63));", "}",
     sha3If,
     s!"#define CLV_XAR(a, b, k) (({t})vxarq_u64((uint64x2_t)(a), (uint64x2_t)(b), (k)))",
     avx512Elif,
     s!"#define CLV_XAR(a, b, k) (({t})_mm_ror_epi64(_mm_xor_si128({m128 "a"}, {m128 "b"}), (k)))",
     avx2Elif,
     s!"{inl} {t} clv_xar_avx2({t} a, {t} b, unsigned k) \{",
     "  __m128i x = _mm_xor_si128((__m128i)a, (__m128i)b);",
     s!"  return ({t})_mm_or_si128(_mm_srl_epi64(x, _mm_cvtsi32_si128(k)), _mm_sll_epi64(x, _mm_cvtsi32_si128(64 - k)));",
     "}",
     "#define CLV_XAR(a, b, k) clv_xar_avx2((a), (b), (k))",
     "#else",
     "#define CLV_XAR(a, b, k) clv_xar((a), (b), (k))",
     "#endif"] else []
  -- `lookupN`: on NEON one TBL over the table's 16-byte registers per 16 indices
  -- (`vqtbl1q_u8` / `vqtbl2q_u8` / `vqtbl4q_u8`, which also give 0 for an index beyond the
  -- table); on x86 with SSSE3 one PSHUFB per 16 table bytes and 16 indices; else lane by
  -- lane. PSHUFB reads the low four bits of an index and gives 0 when its top bit is set,
  -- so the index is first moved to `16 r` below (wrapping) and `0x70` added with unsigned
  -- saturation: an index of this table register `r` becomes `0x70 .. 0x7F`, which selects
  -- its low four bits, and every other index becomes `0x80` or more, which selects 0.
  let range (a b : Nat) : String := commas ((List.range (b - a)).map fun k => toString (a + k))
  let lookups := (used.filterMap fun | .lookup tn n => some (tn, n) | _ => none).eraseDups.flatMap
    fun (tn, n) =>
    let rt := cTy .w8 n
    let t16 := cTy .w8 16
    let regs := tn / 16
    let tbl := if regs == 1 then "vqtbl1q_u8" else s!"vqtbl{regs}q_u8"
    let part (j : Nat) : String :=
      let ix := if n == 16 then "(uint8x16_t)i"
        else s!"(uint8x16_t)__builtin_shufflevector(i, i, {range (16 * j) (16 * j + 16)})"
      s!"  {t16} p{j} = ({t16}){tbl}(q, {ix});"
    let join : List String :=
      if n == 16 then ["  return p0;"]
      else if n == 32 then [s!"  return __builtin_shufflevector(p0, p1, {range 0 32});"]
      else
        [s!"  {cTy .w8 32} lo = __builtin_shufflevector(p0, p1, {range 0 32});",
         s!"  {cTy .w8 32} hi = __builtin_shufflevector(p2, p3, {range 0 32});",
         s!"  return __builtin_shufflevector(lo, hi, {range 0 64});"]
    let table : List String :=
      if regs == 1 then ["  uint8x16_t q = (uint8x16_t)t;"]
      else
        [s!"  uint8x16x{regs}_t q = \{\{"] ++
        (List.range regs).map (fun r =>
          s!"    (uint8x16_t)__builtin_shufflevector(t, t, {range (16 * r) (16 * r + 16)})" ++
            (if r + 1 == regs then "}};" else ","))
    let xTable : List String := (List.range regs).map fun r =>
      s!"  const __m128i q{r} = (__m128i){if regs == 1 then "t" else
        s!"__builtin_shufflevector(t, t, {range (16 * r) (16 * r + 16)})"};"
    let xPart (j : Nat) : List String :=
      let ix := if n == 16 then "i"
        else s!"__builtin_shufflevector(i, i, {range (16 * j) (16 * j + 16)})"
      let one (r : Nat) : String :=
        let x := if r == 0 then s!"x{j}" else s!"_mm_sub_epi8(x{j}, _mm_set1_epi8({16 * r}))"
        s!"_mm_shuffle_epi8(q{r}, _mm_adds_epu8({x}, k))"
      let all := (List.range regs).foldl (fun acc r =>
        if r == 0 then one 0 else s!"_mm_or_si128({acc}, {one r})") ""
      [s!"  const __m128i x{j} = (__m128i){ix};", s!"  {t16} p{j} = ({t16}){all};"]
    [s!"{inl} {rt} clv_lookup{tn}_{n}({cTy .w8 tn} t, {rt} i) \{"] ++
    wasmArm .w8 (wasmLookup tn n) ([neonIf] ++ table ++
    (List.range (n / 16)).map part ++ join ++ x86WideLookup tn n ++
    ["#el" ++ ssse3If.drop 1, "  const __m128i k = _mm_set1_epi8(0x70);"] ++ xTable ++
    (List.range (n / 16)).flatMap xPart ++ join ++
    ["#else",
     s!"  {rt} r;",
     s!"  for (int k = 0; k < {n}; k++) r[k] = i[k] < {tn} ? t[i[k]] : 0;",
     "  return r;", "#endif"]) ++ ["}"]
  -- lanewise minimum, maximum and saturating arithmetic: the builtin, or the same in
  -- plain vector arithmetic
  let binHelpers := (used.filterMap fun
      | .bin op l n => if isBuiltinBin op then some (op, l, n) else none
      | _ => none).eraseDups.flatMap fun (op, l, n) =>
    let t := cTy l n
    let s := cTyS l n
    let b := l.bits
    let signed := op == .minS || op == .maxS || op == .addSatS || op == .subSatS
    let fn := match op with
      | .min | .minS => "__builtin_elementwise_min"
      | .max | .maxS => "__builtin_elementwise_max"
      | .addSat | .addSatS => "__builtin_elementwise_add_sat"
      | _ => "__builtin_elementwise_sub_sat"
    let builtin := if signed then s!"  return ({t}){fn}(({s})a, ({s})b);"
      else s!"  return {fn}(a, b);"
    let pick (c : String) : List String :=
      [s!"  {t} m = ({t})({c});", "  return (a & m) | (b & ~m);"]
    -- signed saturation: the wrapped result, or where it overflowed the bound on the side
    -- of `a`'s sign (`a >> (bits-1)` is 0 or all ones; xor `2^(bits-1) - 1` gives the
    -- largest or the smallest lane)
    let satS (r ovf : String) : List String :=
      let maxS := s!"({t})\{{commas (List.replicate n s!"({cLane l}){2 ^ (b - 1) - 1}u")}}"
      [s!"  {t} r = {r};",
       s!"  {t} o = ({t})(({s})({ovf}) < 0);",
       s!"  {t} lim = ({t})(({s})a >> {b - 1}) ^ {maxS};",
       "  return (r & ~o) | (lim & o);"]
    let portable := match op with
      | .min => pick "a < b"
      | .max => pick "a > b"
      | .minS => pick s!"({s})a < ({s})b"
      | .maxS => pick s!"({s})a > ({s})b"
      | .addSat => [s!"  {t} r = a + b;", s!"  return r | ({t})(r < a);"]
      | .subSat => [s!"  return (a - b) & ({t})(a > b);"]
      | .addSatS => satS "a + b" "(a ^ r) & (b ^ r)"
      | _ => satS "a - b" "(a ^ b) & (a ^ r)"
    [s!"{inl} {t} {helperName op l n}({t} a, {t} b) \{", builtinIf, builtin, "#else"] ++
    portable ++ ["#endif", "}"]
  let zero64 := if used.any (· matches .reduce .all .w64 _) then
    ["#if defined(__x86_64__) && !defined(CLEVER_NO_HW)",
     s!"{inl} __m128i clv_x86_zero64(__m128i x) \{",
     "  x = _mm_cmpeq_epi32(x, _mm_setzero_si128());",
     "  return _mm_and_si128(x, _mm_shuffle_epi32(x, _MM_SHUFFLE(2, 3, 0, 1)));", "}", "#endif"] else []
  -- reductions: the builtin (NEON `UMAXV` / `UMINV`; the lane mask through a vector of
  -- `_Bool`, whose bits are the lanes in order), or a loop over the lanes
  let redHelpers := (used.filterMap fun
      | .reduce op l n => some (op, l, n)
      | _ => none).eraseDups.flatMap fun (op, l, n) =>
    let t := cTy l n
    let lt := cLane l
    let ret := match op with | .any | .all => "_Bool" | .mask => "uint64_t" | _ => lt
    let loop (init step : String) (res : String := "r") : List String :=
      [s!"  {lt} r = {init};", s!"  for (int k = 0; k < {n}; k++) {step};", s!"  return {res};"]
    let (builtin, portable) : List String × List String := match op with
      | .any => (["  return __builtin_reduce_or(a) != 0;"], loop "0" "r |= a[k]" "r != 0")
      | .all => (["  return __builtin_reduce_min(a) != 0;"],
          ["  _Bool r = 1;", s!"  for (int k = 0; k < {n}; k++) r &= a[k] != 0;", "  return r;"])
      | .or => (["  return __builtin_reduce_or(a);"], loop "0" "r |= a[k]")
      | .max => (["  return __builtin_reduce_max(a);"], loop "0" "r = a[k] > r ? a[k] : r")
      | .min => (["  return __builtin_reduce_min(a);"],
          loop s!"({lt})~({lt})0" "r = a[k] < r ? a[k] : r")
      | .mask =>
        -- 128 bits at a time: the comparison as a vector of `_Bool`, whose bytes are the
        -- lanes' bits in order (wider vectors of `_Bool` are not used: LLVM splits them)
        let c := 128 / l.bits
        let bt := s!"clv_b{c}u{l.bits}"
        let part (j : Nat) : String :=
          let x := if n == c then "a" else s!"__builtin_shufflevector(a, a, {range (c * j) (c * j + c)})"
          s!"  \{ {bt} m = __builtin_convertvector(({cTyS l c}){x} < 0, {bt}); uint16_t t = 0; " ++
          s!"__builtin_memcpy(&t, &m, sizeof m); r |= (uint64_t)(t & {2 ^ c - 1}u) << {c * j}; }"
        ([s!"  typedef _Bool {bt} __attribute__((ext_vector_type({c})));",
          "  uint64_t r = 0;"] ++ (List.range (n / c)).map part ++ ["  return r;"],
         ["  uint64_t r = 0;",
          s!"  for (int k = 0; k < {n}; k++) r |= (uint64_t)(a[k] >> {l.bits - 1}) << k;",
          "  return r;"])
    -- 32 and 64 byte lanes on NEON: the top bits as 0 / 0xFF, each and-ed with its bit of
    -- the byte, then three pairwise adds bring every 8 lanes into one byte
    let x86Red := match op with
      | .mask => x86LaneMask l n
      | .any => x86AnyAll false l n
      | .all => x86AnyAll true l n
      | _ => []
    let neonMask (known : Bool) : List String :=
      if op == .mask && l == .w8 && (n == 32 || n == 64) then
        let part (j : Nat) : String :=
          let x := s!"__builtin_shufflevector(a, a, {range (16 * j) (16 * j + 16)})"
          if known then s!"vandq_u8((uint8x16_t){x}, w)"
          else s!"vandq_u8((uint8x16_t)vcltzq_s8((int8x16_t){x}), w)"
        [neonIf,
         "  const uint8x16_t w = {1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128};",
         s!"  uint8x16_t s = vpaddq_u8({part 0}, {part 1});"] ++
        (if n == 64 then
          [s!"  uint8x16_t u = vpaddq_u8({part 2}, {part 3});",
           "  s = vpaddq_u8(s, u);", "  s = vpaddq_u8(s, s);",
           "  return vgetq_lane_u64((uint64x2_t)s, 0);"]
         else
          ["  s = vpaddq_u8(s, s);", "  s = vpaddq_u8(s, s);",
           "  return vgetq_lane_u32((uint32x4_t)s, 0);"]) ++
        x86Red ++ ["#el" ++ builtinIf.drop 1]
      else if x86Red.isEmpty then [builtinIf]
      else ("#" ++ x86Red.head!.drop 3) :: x86Red.tail ++ ["#el" ++ builtinIf.drop 1]
    let fn (name : String) (known : Bool) : List String :=
      [s!"{inl} {ret} {name}({t} a) \{"] ++
      (let arms := neonMask known ++ builtin ++ ["#else"] ++ portable ++ ["#endif"]
       if op == .mask then wasmArm l (wasmLaneMask l n) arms else arms) ++ ["}"]
    fn (redHelperName op l n) false ++
    (if op == .mask && l == .w8 && hasKnownMask n then fn (knownMaskName n) true else []) ++
    (if l == .w8 && (op == .min || op == .max) then laneBoundHelper (op == .max) n else [])
  -- `countBits`: the builtin (NEON `CNT` on bytes), or the bit count of every lane
  let popcounts := (used.filterMap fun | .popcount l n => some (l, n) | _ => none).eraseDups.flatMap
    fun (l, n) =>
    let t := cTy l n
    [s!"{inl} {t} clv_popcount_{n}u{l.bits}({t} a) \{",
     "#if defined(__has_builtin) && __has_builtin(__builtin_elementwise_popcount) && !defined(CLEVER_NO_HW)",
     "  return __builtin_elementwise_popcount(a);", "#else",
     -- counts within bit pairs, nibbles, bytes, then the bytes of a lane summed: plain vector
     -- arithmetic, so a compiler without the builtin still keeps it in registers
     s!"  {t} r = a - ((a >> 1) & ({cLane l})0x5555555555555555ull);",
     s!"  r = (r & ({cLane l})0x3333333333333333ull) + ((r >> 2) & ({cLane l})0x3333333333333333ull);",
     s!"  r = (r + (r >> 4)) & ({cLane l})0x0F0F0F0F0F0F0F0Full;"] ++
    ([8, 16, 32].filter (· < l.bits)).map (fun k => s!"  r += r >> {k};") ++
    [if l == .w8 then "  return r;" else s!"  return r & ({cLane l}){2 * l.bits - 1}u;", "#endif", "}"]
  -- `maskBits`: on NEON each byte and-ed with its bit, then pairwise adds bring every 8
  -- lanes into one byte (no test of the top bit: that is the difference from laneMask);
  -- else a loop over the lanes
  let maskBitsH := (used.filterMap fun | .maskBits n => some n | _ => none).eraseDups.flatMap
    fun n =>
    let part (j : Nat) : String :=
      let x := if n == 16 then "(uint8x16_t)a"
        else s!"(uint8x16_t)__builtin_shufflevector(a, a, {range (16 * j) (16 * j + 16)})"
      s!"vandq_u8({x}, w)"
    let neon : List String :=
      if n == 16 then
        [s!"  uint8x16_t s = vpaddq_u8({part 0}, {part 0});",
         "  s = vpaddq_u8(s, s);", "  s = vpaddq_u8(s, s);",
         "  return vgetq_lane_u16((uint16x8_t)s, 0);"]
      else if n == 32 then
        [s!"  uint8x16_t s = vpaddq_u8({part 0}, {part 1});",
         "  s = vpaddq_u8(s, s);", "  s = vpaddq_u8(s, s);",
         "  return vgetq_lane_u32((uint32x4_t)s, 0);"]
      else
        [s!"  uint8x16_t s = vpaddq_u8({part 0}, {part 1});",
         s!"  uint8x16_t u = vpaddq_u8({part 2}, {part 3});",
         "  s = vpaddq_u8(s, u);", "  s = vpaddq_u8(s, s);",
         "  return vgetq_lane_u64((uint64x2_t)s, 0);"]
    [s!"{inl} uint64_t clv_maskbits_{n}({cTy .w8 n} a) \{"] ++
    wasmArm .w8 (wasmMaskBits n) ([neonIf,
     "  const uint8x16_t w = {1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128};"] ++ neon ++ x86MaskBits n ++
    ["#else", "  uint64_t r = 0;",
     s!"  for (int k = 0; k < {n}; k++) r |= (uint64_t)((a[k] >> (k % 8)) & 1u) << k;",
     "  return r;", "#endif"]) ++ ["}"]
  let compressCount := if used.any (· matches .compress .. | .compressWide ..) then
    [x86Ssse3If, s!"{inl} unsigned clv_x86_count16(unsigned v) \{",
     "#if defined(__POPCNT__)", "  return (unsigned)__builtin_popcount(v);", "#else",
     "  v -= (v >> 1) & 0x5555u;",
     "  v = (v & 0x3333u) + ((v >> 2) & 0x3333u);",
     "  v = (v + (v >> 4)) & 0x0f0fu;",
     "  return (v + (v >> 8)) & 31u;",
     "#endif", "}", "#endif"] else []
  let compressJoin := if used.any (fun p => p matches .compress .. || p matches .compressWide .w16 _) then
    [x86Ssse3If,
     s!"{inl} __m128i clv_x86_compress_join(__m128i packed, __m128i bytes, __m128i local, __m128i cut, int half) \{",
     "  __m128i offset = _mm_sub_epi8(_mm_set1_epi8(half), cut);",
     "  __m128i within = _mm_add_epi8(local, offset);",
     "  __m128i past = _mm_cmpgt_epi8(within, _mm_set1_epi8(2 * half - 1));",
     "  __m128i upper = _mm_or_si128(_mm_add_epi8(bytes, offset), past);",
     "  __m128i lower = _mm_cmpgt_epi8(cut, local);",
     "  return _mm_shuffle_epi8(packed, _mm_or_si128(_mm_and_si128(lower, bytes), _mm_andnot_si128(lower, upper)));",
     "}", "#endif"] else []
  let wideMuls := (used.filterMap fun
    | .bin .mul l n => if l.bits * n == 256 || l.bits * n == 512 then some (l, n) else none
    | _ => none).eraseDups.flatMap fun (l, n) => x86WideMul l n
  let wideCompares := (used.filterMap fun
    | .bin op l n => if isWideCompare op l n then some (op, l, n) else none
    | _ => none).eraseDups.flatMap fun (op, l, n) => wideCompareHelper op l n
  let compacts := (used.filterMap fun
    | .compress n => some (W.w8, n)
    | .compressWide l n => some (l, n)
    | _ => none).eraseDups
  let narrow := (compacts.map Prod.fst).eraseDups.flatMap fun l =>
    if l == .w8 then compressHelper else compressWideHelper l (128 / l.bits)
  let wide := compacts.flatMap fun (l, n) =>
    if l.bits * n > 128 then wideCompressHelper l n else []
  incl ++ muls ++ wideMuls ++ wideCompares ++ eor3 ++ rax1 ++ xar ++ bcax ++ lookups ++ compressCount ++ compressJoin ++
    (if used.contains .tbl16 then tbl16Helper else []) ++ binHelpers ++ zero64 ++ redHelpers ++ popcounts ++ maskBitsH ++
    narrow ++ wide

/-! ## Lean model -/

private def lu (l : W) : String := s!"UInt{l.bits}"
private def lvec (l : W) (n : Nat) : String := s!"(Vector {lu l} {n})"

private def signedWideLean (hi : Bool) (l : W) (n : Nat) (acc : Option String)
    (a b : String) : String :=
  let h := n / 2
  let w := dbl l
  let base := if hi then h else 0
  let sx (v : String) (i : Nat) :=
    s!"((BitVec.ofNat {l.bits} (idxU {v} {i}).toNat).signExtend {w.bits}).toNat"
  let lanes := (List.range h).map fun i =>
    let add := if acc.isSome then s!"(idxU vacc {i}).toNat + " else ""
    s!"{lu w}.ofNat ({add}{sx "va" (base + i)} * {sx "vb" (base + i)})"
  let bindAcc := (acc.map fun x => s!"let vacc := {x}; ").getD ""
  s!"({bindAcc}let va := {a}; let vb := {b}; (#v[{commas lanes}] : {lvec w h}))"

/-- Model term for an application: a `Vector UIntN n` (or a lane). The terms use only core
`Vector` functions, the model's `idxU` / `vset` and the helpers of `leanPrelude`. -/
def emitLean (p : VecPrim) (args : List String) : String :=
  let zip (u f a b : String) : String :=
    s!"(Vector.zipWith (fun (x y : {u}) => {f}) {a} {b})"
  match p, args with
  | .cons l n, xs => s!"(#v[{commas xs}] : {lvec l n})"
  | .splat l n, [x] => s!"(Vector.replicate {n} {x} : {lvec l n})"
  | .bin op l _, [a, b] =>
    let u := lu l
    let top := s!"({2 ^ (l.bits - 1)} : {u})"
    zip u (match op with
      | .add => "x + y"
      | .sub => "x - y"
      | .mul => "x * y"
      | .and => "x &&& y"
      | .or => "x ||| y"
      | .xor => "x ^^^ y"
      | .eq => s!"if x == y then ~~~(0 : {u}) else 0"
      | .lt => s!"if x < y then ~~~(0 : {u}) else 0"
      | .mulHi => s!"{u}.ofNat ((x.toNat * y.toNat) >>> {l.bits})"
      | .mulHiDbl => s!"{u}.ofNat (clvMulHiDbl {l.bits} false x.toNat y.toNat)"
      | .mulHiDblRound => s!"{u}.ofNat (clvMulHiDbl {l.bits} true x.toNat y.toNat)"
      -- flipping the top bit turns the two's-complement order into the unsigned one
      | .ltS => s!"if (x ^^^ {top}) < (y ^^^ {top}) then ~~~(0 : {u}) else 0"
      | .min => "if x < y then x else y"
      | .max => "if x < y then y else x"
      | .minS => s!"if (x ^^^ {top}) < (y ^^^ {top}) then x else y"
      | .maxS => s!"if (x ^^^ {top}) < (y ^^^ {top}) then y else x"
      | .addSat => s!"if x + y < x then ~~~(0 : {u}) else x + y"
      | .subSat => "if x < y then 0 else x - y"
      | .addSatS => s!"{u}.ofNat (clvSatS {l.bits} false x.toNat y.toNat)"
      | .subSatS => s!"{u}.ofNat (clvSatS {l.bits} true x.toNat y.toNat)") a b
  | .mulLane roundHigh l n idx, [a, b] =>
    let u := lu l
    let term := if roundHigh then s!"{u}.ofNat (clvMulHiDbl {l.bits} true x.toNat y.toNat)"
      else "x * y"
    zip u term a s!"(Vector.replicate {n} (idxU {b} {idx}))"
  | .mulAcc sub l n idx, [acc, a, b] =>
    let u := lu l
    let b := match idx with
      | none => b
      | some idx => s!"(Vector.replicate {n} (idxU {b} {idx}))"
    zip u (if sub then "x - y" else "x + y") acc (zip u "x * y" a b)
  | .not l _, [a] => s!"(Vector.map (fun (x : {lu l}) => ~~~x) {a})"
  | .shift op l _ k, [a] =>
    let u := lu l
    let map (f : String) : String := s!"(Vector.map (fun (x : {u}) => {f}) {a})"
    let rot (k : Nat) : String :=
      if k % l.bits == 0 then a
      else map s!"(x <<< ({k % l.bits} : {u})) ||| (x >>> ({l.bits - k % l.bits} : {u}))"
    match op with
    | .shl => map s!"x <<< ({k} : {u})"
    | .shr => map s!"x >>> ({k} : {u})"
    | .sar => map s!"{u}.ofNat (clvSar {l.bits} {k} x.toNat)"
    | .rotl => rot k
    | .rotr => rot (l.bits - k % l.bits)
  | .mulWide hi l n, [a, b] =>
    let h := n / 2
    let base := if hi then h else 0
    let u2 := lu (dbl l)
    let lanes := (List.range h).map fun i =>
      s!"{u2}.ofNat ((idxU va {base + i}).toNat * (idxU vb {base + i}).toNat)"
    s!"(let va := {a}; let vb := {b}; (#v[{commas lanes}] : {lvec (dbl l) h}))"
  | .mulWideS false hi l n, [a, b] => signedWideLean hi l n none a b
  | .mulWideS true hi l n, [acc, a, b] => signedWideLean hi l n (some acc) a b
  | .lane _ _ i, [a] => s!"(idxU {a} {i})"
  | .withLane _ _ i, [a, x] => s!"(vset {a} {i} {x})"
  | .shuffle l n idx, [a] =>
    s!"(let va := {a}; (#v[{commas (idx.map fun i => s!"idxU va {i}")}] : {lvec l n}))"
  | .shuffle2 l n idx, [a, b] =>
    let pick (i : Nat) : String := if i < n then s!"idxU va {i}" else s!"idxU vb {i - n}"
    s!"(let va := {a}; let vb := {b}; (#v[{commas (idx.map pick)}] : {lvec l n}))"
  | .cast l _ l2 n2, [a] =>
    let lanes := (List.range n2).map fun j => s!"{lu l2}.ofNat (img >>> {j * l2.bits})"
    s!"(let img := clvImage {l.bits} ({a}.toList.map (·.toNat)); (#v[{commas lanes}] : {lvec l2 n2}))"
  | .eor3 _, [a, b, c] => zip "UInt64" "x ^^^ y" (zip "UInt64" "x ^^^ y" a b) c
  | .rax1 _, [a, b] => zip "UInt64" "x ^^^ ((y <<< (1 : UInt64)) ||| (y >>> (63 : UInt64)))" a b
  | .xar _ k, [a, b] =>
    if k % 64 == 0 then zip "UInt64" "x ^^^ y" a b
    else zip "UInt64"
      s!"((x ^^^ y) >>> ({k} : UInt64)) ||| ((x ^^^ y) <<< ({64 - k} : UInt64))" a b
  | .bcax _, [a, b, c] => zip "UInt64" "x ^^^ y" a (zip "UInt64" "x &&& ~~~y" b c)
  -- an index beyond the table's lanes reads the default, 0
  | .lookup _ _, [t, i] =>
    s!"(let vt := {t}; Vector.map (fun (x : UInt8) => vt.toArray.getD x.toNat 0) {i})"
  | .tbl16, [t, i] => s!"(let vt := {t}; Vector.map (fun (x : UInt8) => clvTbl16 vt x) {i})"
  | .deinterleave3, [w] =>
    let part (k : Nat) : String :=
      s!"(#v[{commas ((List.range 16).map fun i => s!"idxU vw {3 * i + k}")}] : {lvec .w8 16})"
    s!"(let vw := {w}; ({part 0}, {part 1}, {part 2}))"
  | .interleave4, [a, b, c, d] =>
    let lane (j : Nat) : String := s!"idxU {["va", "vb", "vc", "vd"][j % 4]!} {j / 4}"
    s!"(let va := {a}; let vb := {b}; let vc := {c}; let vd := {d}; " ++
      s!"(#v[{commas ((List.range 64).map lane)}] : {lvec .w8 64}))"
  | .deinterleave4, [w] =>
    let part (k : Nat) : String :=
      s!"(#v[{commas ((List.range 16).map fun i => s!"idxU vw {4 * i + k}")}] : {lvec .w8 16})"
    s!"(let vw := {w}; ({part 0}, {part 1}, {part 2}, {part 3}))"
  | .interleave3, [a, b, c] =>
    let lane (j : Nat) : String := s!"idxU {["va", "vb", "vc"][j % 3]!} {j / 3}"
    s!"(let va := {a}; let vb := {b}; let vc := {c}; " ++
      s!"(#v[{commas ((List.range 48).map lane)}] : {lvec .w8 48}))"
  | .reduce op l _, [a] =>
    let u := lu l
    match op with
    | .any => s!"({a}.toList.any (fun (x : {u}) => x != 0))"
    | .all => s!"({a}.toList.all (fun (x : {u}) => x != 0))"
    | .or => s!"({a}.toList.foldl (fun (r x : {u}) => r ||| x) 0)"
    | .max => s!"({a}.toList.foldl (fun (r x : {u}) => if r < x then x else r) 0)"
    | .min => s!"({a}.toList.foldl (fun (r x : {u}) => if x < r then x else r) (~~~(0 : {u})))"
    | .mask => s!"(UInt64.ofNat (clvLaneMask {l.bits} ({a}.toList.map (·.toNat))))"
  | .popcount l _, [a] =>
    s!"(Vector.map (fun (x : {lu l}) => {lu l}.ofNat (clvPopcount x.toNat)) {a})"
  | .concat _ _, [a, b] => s!"({a} ++ {b})"
  | .half hi l n, [a] =>
    let base := if hi then n / 2 else 0
    s!"(let va := {a}; (#v[{commas ((List.range (n / 2)).map fun i => s!"idxU va {base + i}")}] : {lvec l (n / 2)}))"
  | .maskBits _, [a] => s!"(UInt64.ofNat (clvMaskBits ({a}.toList.map (·.toNat))))"
  | .compress 16, [v, k] =>
    s!"(let vv := {v}; let kk := ({k}).toNat; " ++
      s!"(clvVecOf 16 UInt8.ofNat (clvCompress (vv.toList.map (·.toNat)) kk), " ++
      "UInt64.ofNat (16 - clvZeros kk)))"
  | .compress n, [v, k] =>
    s!"(let vv := {v}; let kk := ({k}).toNat; " ++
      s!"(clvVecOf {n} UInt8.ofNat (clvCompress (vv.toList.map (·.toNat)) kk), " ++
      s!"UInt64.ofNat (clvPopcount (kk % {2 ^ n}))))"
  | .compressWide l n, [v, k] =>
    s!"(let vv := {v}; let kk := ({k}).toNat; " ++
      s!"(clvVecOf {n} {lu l}.ofNat (clvCompress (vv.toList.map (·.toNat)) kk), " ++
      s!"UInt64.ofNat (clvPopcount (kk % {2 ^ n}))))"
  | .blend l _, [m, a, b] =>
    let u := lu l
    s!"(let vm := {m}; {zip u "x ||| y" (zip u "x &&& y" "vm" a) (zip u "~~~x &&& y" "vm" b)})"
  | _, _ => "sorry"

/-- Model prelude for programs that use a vector primitive. The helpers work on naturals
and are written differently from `eval` (no `Int`), so the differential test of the model
against `eval` compares two independent definitions. -/
def leanPrelude (used : List VecPrim) : List String :=
  if used.isEmpty then [] else
  ["/-- `n` lanes of `k` bytes each at byte offset `off` of `a`, lane 0 first; each lane",
   "little-endian, or big-endian if `be`. Bytes out of range read 0 (only used after a check). -/",
   "def clvVLoad (k : Nat) (be : Bool) (a : Array UInt8) (off n : Nat) : List Nat :=",
   "  (List.range n).map fun i => (List.range k).foldl (fun acc j =>",
   "    acc + ((a.getD (off + i * k + j) 0).toNat <<< (8 * (if be then k - 1 - j else j)))) 0",
   "",
   "/-- The inverse of `clvVLoad`: write the lanes `xs` at byte offset `off`. -/",
   "def clvVStore (k : Nat) (be : Bool) (a : Array UInt8) (off : Nat) (xs : List Nat) : Array UInt8 :=",
   "  xs.zipIdx.foldl (fun a (x, i) => (List.range k).foldl (fun a j =>",
   "    a.setIfInBounds (off + i * k + j) (UInt8.ofNat (x >>> (8 * (if be then k - 1 - j else j))))) a) a",
   "",
   "/-- Write the lanes `xs` to the elements `off ..` of `a`. -/",
   "def clvVStoreEl {α : Type} (a : Array α) (off : Nat) (xs : List α) : Array α :=",
   "  xs.zipIdx.foldl (fun a (x, i) => a.setIfInBounds (off + i) x) a",
   "",
   "/-- The vector whose lane `i` is `f xs[i]`. -/",
   "def clvVecOf {α : Type} (n : Nat) (f : Nat → α) (xs : List Nat) : Vector α n :=",
   "  Vector.ofFn fun i => f (xs.getD i.val 0)",
   "",
   "/-- The little-endian byte image of the lanes `xs` (each `bits` wide). -/",
   "def clvImage (bits : Nat) (xs : List Nat) : Nat :=",
   "  xs.foldr (fun x acc => x + (acc <<< bits)) 0",
   "",
   "/-- Arithmetic shift right of a `bits`-wide two's-complement lane. -/",
   "def clvSar (bits k x : Nat) : Nat :=",
   "  if x < 2 ^ (bits - 1) then x >>> k else (x >>> k) ||| (2 ^ bits - 2 ^ (bits - k))",
   "",
   "/-- `sat((2ab [+ 2^(bits-1)]) >> bits)` on two's-complement lanes: the product is taken",
   "modulo `2^(2 bits)` of the sign-extended operands; only `a = b = -2^(bits-1)` saturates. -/",
   "def clvMulHiDbl (bits : Nat) (round : Bool) (a b : Nat) : Nat :=",
   "  let m := 2 ^ (2 * bits)",
   "  let sx := fun (x : Nat) => if x < 2 ^ (bits - 1) then x else x + m - 2 ^ bits",
   "  let t := (2 * (sx a * sx b) + (if round then 2 ^ (bits - 1) else 0)) % m",
   "  if a == 2 ^ (bits - 1) && b == 2 ^ (bits - 1) then 2 ^ (bits - 1) - 1",
   "  else (t >>> bits) % 2 ^ bits",
   "",
   "/-- Saturating `a + b` (`a - b` if `sub`) on two's-complement lanes. The lanes are moved",
   "to `0 .. 2^bits - 1` by adding `2^(bits-1)`, where the signed bounds are 0 and",
   "`2^bits - 1`, and the result is moved back. -/",
   "def clvSatS (bits : Nat) (sub : Bool) (a b : Nat) : Nat :=",
   "  let h := 2 ^ (bits - 1)",
   "  let m := 2 ^ bits",
   "  let x := (a + h) % m",
   "  let y := (b + h) % m",
   "  let r := if sub then (if x + h < y then 0 else min (x + h - y) (m - 1))",
   "    else (if x + y < h then 0 else min (x + y - h) (m - 1))",
   "  (r + h) % m",
   "",
   "/-- Bit `i` is the top bit of the `i`-th lane (each `bits` wide). -/",
   "def clvLaneMask (bits : Nat) (xs : List Nat) : Nat :=",
   "  xs.foldr (fun x acc => (if x < 2 ^ (bits - 1) then 0 else 1) + 2 * acc) 0",
   "",
   "/-- The number of set bits of `x` (below `2^64`). -/",
   "def clvPopcount (x : Nat) : Nat :=",
   "  (List.range 64).foldl (fun acc i => acc + (x >>> i) % 2) 0",
   "",
   "/-- The lanes `xs[i]` with bit `i` of `k` set, in order, then zeros to the original length. -/",
   "def clvCompress (xs : List Nat) (k : Nat) : List Nat :=",
   "  let kept := (xs.zipIdx.filter fun (_, i) => (k >>> i) % 2 == 1).map (·.1)",
   "  kept ++ List.replicate (xs.length - kept.length) 0",
   "",
   "/-- Bit `i` is bit `i % 8` of the `i`-th byte lane. -/",
   "def clvMaskBits (xs : List Nat) : Nat :=",
   "  (xs.zipIdx.map fun (x, i) => ((x >>> (i % 8)) % 2) <<< i).foldl (· + ·) 0",
   "",
   "/-- The number of clear bits among the low 16 bits of `k`. -/",
   "def clvZeros (k : Nat) : Nat :=",
   "  ((List.range 16).filter fun i => (k >>> i) % 2 == 0).length"] ++
  (if !used.contains .tbl16 then [] else
  ["",
   "/-- Lane `x` of the table, or 0 for an index of 16 or more: a case per table lane, so a",
   "proof about a table of variables has no array index in it. -/",
   "def clvTbl16 (t : Vector UInt8 16) (x : UInt8) : UInt8 :="] ++
  ((List.range 16).map fun k => s!"  if x = {k} then t[{k}] else") ++
  ["  0"])

def expand? (_p : VecPrim) (_dsts : List LocalId) (_args : List Operand) (_fresh : LocalId) :
    Option Expansion := none

end VecPrim
end Clever
