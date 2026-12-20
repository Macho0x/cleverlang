import Clever.Backend.LLVM.Base

namespace Clever.Backend.LLVM
open Flow

/-- Long division for the one scalar width for which llc would import
compiler-rt. The partial dividend fits 128 bits at every step. -/
private def wideDivision := r#"
define internal {i128, i128} @clv.divrem(i128 %a, i128 %b) {
entry:
  br label %loop
loop:
  %x = phi i128 [%a, %entry], [%xx, %loop]
  %r = phi i128 [0, %entry], [%rr, %loop]
  %i = phi i32 [128, %entry], [%next, %loop]
  %hi = lshr i128 %x, 127
  %l = shl i128 %r, 1
  %v = or i128 %l, %hi
  %ge = icmp uge i128 %v, %b
  %sub = sub i128 %v, %b
  %rr = select i1 %ge, i128 %sub, i128 %v
  %bit = zext i1 %ge to i128
  %sh = shl i128 %x, 1
  %xx = or i128 %sh, %bit
  %next = sub i32 %i, 1
  %done = icmp eq i32 %next, 0
  br i1 %done, label %exit, label %loop
exit:
  %q = insertvalue {i128, i128} poison, i128 %xx, 0
  %out = insertvalue {i128, i128} %q, i128 %rr, 1
  ret {i128, i128} %out
}"#

private def signedBy (x sign : String) : M String := do
  let flipped ← bindVal s!"xor i128 {x}, {sign}"
  bindVal s!"sub i128 {flipped}, {sign}"

def binary (op : BinOp) (w : W) (a b : String) : M String := do
  if op.isComparison then return ← bindVal s!"icmp {op.mnemonic} {w} {a}, {b}"
  match op with
  | .mulhiU | .mulhiS =>
    let t := s!"i{2*w.bits}"
    let ext := if op == .mulhiU then "zext" else "sext"
    let x ← cast ext (toString w) t a
    let y ← cast ext (toString w) t b
    let p ← bindVal s!"mul {t} {x}, {y}"
    cast "trunc" t (toString w) (← bindVal s!"lshr {t} {p}, {w.bits}")
  | .rotl | .rotr =>
    let t := toString w
    intrinsic ((if op == .rotl then "fshl." else "fshr.") ++ t) t [(t,a),(t,a),(t,b)]
  | .udiv | .urem | .sdiv | .srem =>
    if w != .w128 then return ← bindVal s!"{op.mnemonic} {w} {a}, {b}"
    declare wideDivision
    let rem := op == .urem || op == .srem
    let sa ← if op.isSigned then bindVal s!"ashr i128 {a}, 127" else pure "0"
    let sb ← if op.isSigned then bindVal s!"ashr i128 {b}, 127" else pure "0"
    let x ← signedBy a sa
    let y ← signedBy b sb
    let pair ← bindVal s!"call \{i128, i128} @clv.divrem(i128 {x}, i128 {y})"
    let r ← bindVal s!"extractvalue \{i128, i128} {pair}, {if rem then 1 else 0}"
    let sign ← if rem then pure sa else bindVal s!"xor i128 {sa}, {sb}"
    signedBy r sign
  | _ => bindVal s!"{op.mnemonic} {w} {a}, {b}"

def overflow (op : String) (w : W) (a b : String) : M (String × String) := do
  let t := toString w
  let pair := "{ " ++ t ++ ", i1 }"
  let r ← intrinsic s!"{op}.with.overflow.{w}" pair [(t,a),(t,b)]
  return (← bindVal s!"extractvalue {pair} {r}, 0", ← bindVal s!"extractvalue {pair} {r}, 1")

def scalar (op : ScalarPrim) (args : List String) : M (List String) := do
  let a := args[0]!
  let b := args.getD 1 ""
  let d := args.getD 2 ""
  match op with
  | .addCarry w | .subBorrow w =>
    let instr := if op == .addCarry w then "uadd" else "usub"
    let (x, c) ← overflow instr w a b
    let (y, k) ← overflow instr w x (← resize 1 w.bits d)
    return [y, ← bindVal s!"or i1 {c}, {k}"]
  | .byteSwap w =>
    if w.bits ≤ 8 then return [a]
    return [← intrinsic s!"bswap.{w}" (toString w) [(toString w,a)]]
  | .clz w | .ctz w =>
    let fn := if op == .clz w then "ctlz" else "cttz"
    let md := if w.bits < 2 then "" else
      ", !range !{" ++ s!"{w} 0, {w} {w.bits+1}" ++ "}"
    return [← intrinsic s!"{fn}.{w}" (toString w) [(toString w,a),("i1","false")] md]
  | .expect _ => return [a]
  | .select t => return [← bindVal s!"select i1 {a}, {ty t} {b}, {ty t} {d}"]
  | .limb p => throw s!"LLVM: unexpanded limb operation {repr p}"

/-- Hide the selected mask from branch-forming and pattern-matching passes.
The data blend then has only bitwise dependencies on the secret. -/
def barrier (x : String) : M String :=
  bindVal s!"call i64 asm sideeffect \"\", \"=r,0\"(i64 {x})"

def secret (op : CtPrim) (args : List String) : M String := do
  let x := args[0]!
  match op with
  | .declassify _ => return x
  | .ctBool => barrier (← resize 1 64 x)
  | .ctSelect t =>
    let b ← resize 64 1 x
    let m ← barrier (← bindVal s!"select i1 {b}, i64 -1, i64 0")
    let mask ← match t with
      | .bv w => cast (if w.bits > 64 then "sext" else "trunc") "i64" (ty t) m
      | .vec w n => do
        let lane ← resize 64 w.bits m
        let one ← bindVal s!"insertelement {ty t} poison, {w} {lane}, i32 0"
        bindVal s!"shufflevector {ty t} {one}, {ty t} poison, <{n} x i32> zeroinitializer"
      | .ptr => throw "LLVM: secret pointer selection"
    let v ← bindVal s!"xor {ty t} {args[1]!}, {args[2]!}"
    let k ← bindVal s!"and {ty t} {v}, {mask}"
    bindVal s!"xor {ty t} {args[2]!}, {k}"

def fp (w : W) : String := if w == .w32 then "float" else "double"
def asFloat (w : W) := cast "bitcast" (toString w) (fp w)
def asBits (w : W) := cast "bitcast" (fp w) (toString w)

private def fits (sg : Bool) (src dst : W) (x : String) : M String := do
  let f := FloatPrim.fmtOf src
  let bound := 2 ^ (dst.bits - (if sg then 1 else 0))
  let precise := dst.bits ≤ f.mb + 1
  let lower := if sg then bound + (if precise then 1 else 0) else 1
  let lo ← asFloat src (toString (SoftFloat.ofInt f true lower))
  let hi ← asFloat src (toString (SoftFloat.ofInt f false bound))
  let test := if sg && !precise then "oge" else "ogt"
  let a ← bindVal s!"fcmp {test} {fp src} {x}, {lo}"
  let b ← bindVal s!"fcmp olt {fp src} {x}, {hi}"
  bindVal s!"and i1 {a}, {b}"

def floating (bare : Bool) (op : FloatPrim) (args : List String) : M String := do
  let a := args[0]!
  let b := args.getD 1 ""
  match op with
  | .fast p => floating bare p args
  | .add w | .sub w | .mul w | .div w =>
    let instr := match op with
      | .add _ => "fadd" | .sub _ => "fsub" | .mul _ => "fmul" | _ => "fdiv"
    asBits w (← bindVal s!"{instr} {fp w} {← asFloat w a}, {← asFloat w b}")
  | .neg w => bindVal s!"xor {w} {a}, {w.minBits}"
  | .abs w => bindVal s!"and {w} {a}, {w.minBits - 1}"
  | .cmp pred w =>
    let pred := match pred with
      | .eq => "oeq" | .ne => "une" | .lt => "olt" | .le => "ole" | .gt => "ogt" | .ge => "oge"
    bindVal s!"fcmp {pred} {fp w} {← asFloat w a}, {← asFloat w b}"
  | .sqrt w | .rsqrt w =>
    let r ← if bare && w == .w64 then do
        asFloat w (← bindVal s!"call i64 @sysio_sqrt(i64 {a})")
      else do intrinsic s!"sqrt.f{w.bits}" (fp w) [(fp w, ← asFloat w a)]
    if op == .sqrt w then asBits w r
    else asBits w (← bindVal s!"fdiv {fp w} 1.0, {r}")
  | .fma w =>
    let inputs ← args.mapM fun x => do pure (fp w, ← asFloat w x)
    asBits w (← intrinsic s!"fma.f{w.bits}" (fp w) inputs)
  | .cvt s t =>
    asBits t (← cast (if s.bits < t.bits then "fpext" else "fptrunc") (fp s) (fp t) (← asFloat s a))
  | .ofInt sg s t =>
    asBits t (← cast (if sg then "sitofp" else "uitofp") (toString s) (fp t) a)
  | .toIntOk sg s t => fits sg s t (← asFloat s a)
  | .toInt sg s t =>
    let x ← asFloat s a
    let good ← fits sg s t x
    let v ← cast (if sg then "fptosi" else "fptoui") (fp s) (toString t) x
    bindVal s!"select i1 {good}, {t} {v}, {t} 0"
  | .fromBits _ | .relabel _ => return a
  | .toBits w =>
    let x ← asFloat w a
    let nan ← bindVal s!"fcmp uno {fp w} {x}, {x}"
    bindVal s!"select i1 {nan}, {w} {(FloatPrim.fmtOf w).qnan}, {w} {a}"

end Clever.Backend.LLVM
