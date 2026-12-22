import Clever.Backend.LLVM.Base

namespace Clever.Backend.LLVM
open Flow

/-! ## 128-bit division

The one scalar operation for which llc would import compiler-rt (`__udivti3`). There are
three lowerings, none with a libcall: a multiplication by the reciprocal for a constant
divisor, `@clv.divrem` for public operands, and the bit-serial `@clv.divrem.ct`, whose time
does not depend on the operands, in functions that handle secrets. -/

/-- One quotient bit per step. The partial dividend fits 128 bits throughout. -/
private def serialDivision := r#"
define internal {i128, i128} @clv.divrem.ct(i128 %a, i128 %b) nounwind {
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

/-- Divide `hi:lo` by `d`, where `hi < d`: `div` on x86-64, else Knuth's algorithm D with
two 32-bit quotient digits, each corrected at most twice. -/
private def shortDivision (arm : Bool) :=
  if arm then r#"
define internal {i64, i64} @clv.div2by1(i64 %hi, i64 %lo, i64 %d) alwaysinline nounwind {
  %s = call i64 @llvm.ctlz.i64(i64 %d, i1 false)
  %v = shl i64 %d, %s
  %u = call i64 @llvm.fshl.i64(i64 %hi, i64 %lo, i64 %s)
  %w = shl i64 %lo, %s
  %w1 = lshr i64 %w, 32
  %w0 = and i64 %w, 4294967295
  %q1 = call i64 @clv.digit(i64 %u, i64 %w1, i64 %v)
  %u.s = shl i64 %u, 32
  %u.a = or i64 %u.s, %w1
  %u.m = mul i64 %q1, %v
  %u2 = sub i64 %u.a, %u.m
  %q0 = call i64 @clv.digit(i64 %u2, i64 %w0, i64 %v)
  %r.s = shl i64 %u2, 32
  %r.a = or i64 %r.s, %w0
  %r.m = mul i64 %q0, %v
  %r.n = sub i64 %r.a, %r.m
  %r = lshr i64 %r.n, %s
  %q.s = shl i64 %q1, 32
  %q = add i64 %q.s, %q0
  %o = insertvalue {i64, i64} poison, i64 %q, 0
  %out = insertvalue {i64, i64} %o, i64 %r, 1
  ret {i64, i64} %out
}
define internal i64 @clv.digit(i64 %u, i64 %next, i64 %v) alwaysinline nounwind {
  %v1 = lshr i64 %v, 32
  %v0 = and i64 %v, 4294967295
  %q = udiv i64 %u, %v1
  %m = mul i64 %q, %v1
  %r = sub i64 %u, %m
  %big = icmp ugt i64 %q, 4294967295
  %p = mul i64 %q, %v0
  %rs = shl i64 %r, 32
  %l = or i64 %rs, %next
  %over = icmp ugt i64 %p, %l
  %fix = or i1 %big, %over
  %qd = sub i64 %q, 1
  %rd = add i64 %r, %v1
  %q2 = select i1 %fix, i64 %qd, i64 %q
  %r2 = select i1 %fix, i64 %rd, i64 %r
  %small = icmp ule i64 %r2, 4294967295
  %big2 = icmp ugt i64 %q2, 4294967295
  %p2 = mul i64 %q2, %v0
  %rs2 = shl i64 %r2, 32
  %l2 = or i64 %rs2, %next
  %over2 = icmp ugt i64 %p2, %l2
  %fix2 = or i1 %big2, %over2
  %again = and i1 %small, %fix2
  %qd2 = sub i64 %q2, 1
  %q3 = select i1 %again, i64 %qd2, i64 %q2
  ret i64 %q3
}"#
  else r#"
define internal {i64, i64} @clv.div2by1(i64 %hi, i64 %lo, i64 %d) alwaysinline nounwind {
  %r = call {i64, i64} asm "divq $4", "={ax},={dx},0,1,r,~{flags}"(i64 %lo, i64 %hi, i64 %d)
  ret {i64, i64} %r
}"#

/-- Public operands. A divisor below 2^64 takes one or two word divisions. Above it the
quotient fits a word: divide the leading 128 bits of `a/2` by the leading word of `b`, which
gives the quotient or one more, then correct with the full remainder (Hacker's Delight
§9-5). -/
private def fastDivision := r#"
define internal {i128, i128} @clv.divrem(i128 %a, i128 %b) nounwind {
entry:
  %al = trunc i128 %a to i64
  %as = lshr i128 %a, 64
  %ah = trunc i128 %as to i64
  %bl = trunc i128 %b to i64
  %bs = lshr i128 %b, 64
  %bh = trunc i128 %bs to i64
  %narrow = icmp eq i64 %bh, 0
  br i1 %narrow, label %word, label %wide
word:
  %tiny = icmp eq i64 %ah, 0
  br i1 %tiny, label %one, label %two
one:
  %oq = udiv i64 %al, %bl
  %om = mul i64 %oq, %bl
  %or = sub i64 %al, %om
  %oq.w = zext i64 %oq to i128
  %or.w = zext i64 %or to i128
  br label %exit
two:
  %tq1 = udiv i64 %ah, %bl
  %tm = mul i64 %tq1, %bl
  %tr = sub i64 %ah, %tm
  %td = call {i64, i64} @clv.div2by1(i64 %tr, i64 %al, i64 %bl)
  %tq0 = extractvalue {i64, i64} %td, 0
  %tr0 = extractvalue {i64, i64} %td, 1
  %tq1.w = zext i64 %tq1 to i128
  %tq1.s = shl i128 %tq1.w, 64
  %tq0.w = zext i64 %tq0 to i128
  %tq.w = or i128 %tq1.s, %tq0.w
  %tr.w = zext i64 %tr0 to i128
  br label %exit
wide:
  %n = call i64 @llvm.ctlz.i64(i64 %bh, i1 false)
  %v = call i64 @llvm.fshl.i64(i64 %bh, i64 %bl, i64 %n)
  %uh = lshr i64 %ah, 1
  %ul = call i64 @llvm.fshl.i64(i64 %ah, i64 %al, i64 63)
  %wd = call {i64, i64} @clv.div2by1(i64 %uh, i64 %ul, i64 %v)
  %wq = extractvalue {i64, i64} %wd, 0
  %wq.w = zext i64 %wq to i128
  %n.w = zext i64 %n to i128
  %wq.s = shl i128 %wq.w, %n.w
  %wq.e = lshr i128 %wq.s, 63
  %zero = icmp eq i128 %wq.e, 0
  %less = sub i128 %wq.e, 1
  %q0 = select i1 %zero, i128 0, i128 %less
  %m = mul i128 %q0, %b
  %r0 = sub i128 %a, %m
  %more = icmp uge i128 %r0, %b
  %q0.i = add i128 %q0, 1
  %r0.d = sub i128 %r0, %b
  %wq.f = select i1 %more, i128 %q0.i, i128 %q0
  %wr.f = select i1 %more, i128 %r0.d, i128 %r0
  br label %exit
exit:
  %q = phi i128 [ %oq.w, %one ], [ %tq.w, %two ], [ %wq.f, %wide ]
  %r = phi i128 [ %or.w, %one ], [ %tr.w, %two ], [ %wr.f, %wide ]
  %o = insertvalue {i128, i128} poison, i128 %q, 0
  %out = insertvalue {i128, i128} %o, i128 %r, 1
  ret {i128, i128} %out
}"#

private def highProduct := r#"
define internal i128 @clv.mulhi128(i128 %a, i128 %b) alwaysinline nounwind {
  %a0 = and i128 %a, 18446744073709551615
  %a1 = lshr i128 %a, 64
  %b0 = and i128 %b, 18446744073709551615
  %b1 = lshr i128 %b, 64
  %p00 = mul nuw i128 %a0, %b0
  %p01 = mul nuw i128 %a0, %b1
  %p10 = mul nuw i128 %a1, %b0
  %p11 = mul nuw i128 %a1, %b1
  %c0 = lshr i128 %p00, 64
  %m0 = add nuw i128 %p10, %c0
  %m0l = and i128 %m0, 18446744073709551615
  %m0h = lshr i128 %m0, 64
  %m1 = add nuw i128 %p01, %m0l
  %m1h = lshr i128 %m1, 64
  %h0 = add nuw i128 %p11, %m0h
  %h = add nuw i128 %h0, %m1h
  ret i128 %h
}"#

/-- `⌊2^128 (2^l - d) / d⌋ + 1` with `l = ⌈log2 d⌉` (Granlund and Montgomery 1994, figure
4.1): the multiplier and the final shift of the exact quotient for every dividend. -/
def reciprocal (d : Nat) : Nat × Nat :=
  let l := Nat.log2 (d - 1) + 1
  (2^128 * (2^l - d) / d + 1, l - 1)

#guard ([3, 5, 7, 10, 641, 10^9, 2^64 - 1, 2^64 + 1, 10^19, 10^38, 2^127 - 1, 2^127 + 1, 2^128 - 1] : List Nat).all fun d =>
  let (m, s) := reciprocal d
  m < 2^128 && ([0, 1, d - 1, d, d + 1, 2^64 - 1, 2^64, 2^127, (2^128 - 1) / d * d - 1, (2^128 - 1) / d * d,
      2^128 - 2, 2^128 - 1] : List Nat).all fun n =>
    n ≥ 2^128 || (let t := m * n / 2^128; (t + (n - t) / 2) / 2^s == n / d)

/-- Quotient (or remainder) by a nonzero constant. -/
private def divideBy (a : String) (d : Nat) (rem : Bool) : M String := do
  if d == 2 ^ Nat.log2 d then
    return ← bindVal (if rem then s!"and i128 {a}, {d - 1}" else s!"lshr i128 {a}, {Nat.log2 d}")
  let (m, s) := reciprocal d
  declare highProduct
  let t ← bindVal s!"call i128 @clv.mulhi128(i128 {a}, i128 {m})"
  let x ← bindVal s!"sub nuw i128 {a}, {t}"
  let x ← bindVal s!"lshr i128 {x}, 1"
  let x ← bindVal s!"add nuw i128 {x}, {t}"
  let q ← bindVal s!"lshr i128 {x}, {s}"
  if !rem then return q
  bindVal s!"sub nuw i128 {a}, {← bindVal s!"mul nuw i128 {q}, {d}"}"

private def signedBy (x sign : String) : M String := do
  let flipped ← bindVal s!"xor i128 {x}, {sign}"
  bindVal s!"sub i128 {flipped}, {sign}"

def binary (op : BinOp) (w : W) (a b : String) (arm : Bool) (secret := false) : M String := do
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
    let rem := op == .urem || op == .srem
    let sg := op.isSigned
    let sa ← if sg then bindVal s!"ashr i128 {a}, 127" else pure "0"
    let x ← if sg then signedBy a sa else pure a
    let (r, sb) ← match if secret then none else b.toNat? with
      | some d@(_ + 1) =>
        let neg := sg && d ≥ 2^127
        pure (← divideBy x (if neg then 2^128 - d else d) rem, if neg then "-1" else "0")
      | _ => do
        let sb ← if sg then bindVal s!"ashr i128 {b}, 127" else pure "0"
        let y ← if sg then signedBy b sb else pure b
        let fn := if secret then "@clv.divrem.ct" else "@clv.divrem"
        if secret then declare serialDivision
        else
          for d in [fastDivision, shortDivision arm] do declare d
          for d in ["i64 @llvm.ctlz.i64(i64, i1)", "i64 @llvm.fshl.i64(i64, i64, i64)"] do declare ("declare " ++ d)
        let pair ← bindVal s!"call \{i128, i128} {fn}(i128 {x}, i128 {y})"
        pure (← bindVal s!"extractvalue \{i128, i128} {pair}, {if rem then 1 else 0}", sb)
    if !sg then return r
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

def floating (op : FloatPrim) (args : List String) : M String := do
  let a := args[0]!
  let b := args.getD 1 ""
  match op with
  | .fast p => floating p args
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
    -- `fsqrt` / `sqrtsd` on every target: never a libm call
    let r ← intrinsic s!"sqrt.f{w.bits}" (fp w) [(fp w, ← asFloat w a)]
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
