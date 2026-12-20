import Clever.Backend.LLVM.Base
import Clever.Prim.Hw

/-! The public CPU feature gate is initialized from Linux's initial stack
or CPUID before any application code or worker. Only the accelerated leaf
has the extended ISA. The original checked Flow is the portable path. -/
namespace Clever.Backend.LLVM.Crypto
open Flow

def supported (f : Func) : Bool := f.hw.any Prim.Hw.rtMember

def probe (arm : Bool) : M Unit := do
  line "@clv.crypto = internal global i1 false"
  line "define internal void @clv.detect(ptr %stack) {"
  if arm then
    -- Search auxv for AT_HWCAP. Bits 3 and 4 are AES and PMULL.
    line r#"entry:
  %argc = load i64, ptr %stack
  %first = add i64 %argc, 2
  %env = getelementptr i64, ptr %stack, i64 %first
  br label %scan
scan:
  %p = phi ptr [ %env, %entry ], [ %next, %scan ]
  %v = load i64, ptr %p
  %next = getelementptr i64, ptr %p, i64 1
  %end = icmp eq i64 %v, 0
  br i1 %end, label %aux, label %scan
aux:
  %a = phi ptr [ %next, %scan ], [ %pair, %aux ]
  %type = load i64, ptr %a
  %pair = getelementptr i64, ptr %a, i64 2
  switch i64 %type, label %aux [i64 0, label %done i64 16, label %found]
found:
  %q = getelementptr i64, ptr %a, i64 1
  %hw = load i64, ptr %q
  %bits = and i64 %hw, 24
  %ok = icmp eq i64 %bits, 24
  store i1 %ok, ptr @clv.crypto
  br label %done
done:"#
  else
    line r#"  %hw = call i32 asm sideeffect "cpuid", "={cx},{ax},~{bx},~{dx},~{flags}"(i32 1)
  %bits = and i32 %hw, 33554434
  %ok = icmp eq i32 %bits, 33554434
  store i1 %ok, ptr @clv.crypto"#
  line "  ret void\n}"

private def bytes := "<16 x i8>"
private def words := "<2 x i64>"

private def clmul (arm high : Bool) (a b : String) : M String := do
  if arm then
    let lane := if high then 1 else 0
    let x ← bindVal s!"extractelement {words} {a}, i32 {lane}"
    let y ← bindVal s!"extractelement {words} {b}, i32 {lane}"
    let z ← intrinsic "aarch64.neon.pmull64" bytes [("i64",x),("i64",y)]
    cast "bitcast" bytes words z
  else
    intrinsic "x86.pclmulqdq" words [(words,a),(words,b),("i8",if high then "17" else "0")]

private def aes (arm : Bool) (op a b : String) : M String := do
  let dec := op.startsWith "aesDec"
  let last := op.contains "Last"
  let inv := op == "aesInvMixColumns"
  if arm then
    if inv then return ← intrinsic "aarch64.crypto.aesimc" bytes [(bytes,a)]
    -- Arm adds the key before SubBytes. Use zero there and XOR
    -- after the optional column mix for the Clever round semantics.
    let fn := if dec then "aesd" else "aese"
    let x ← intrinsic ("aarch64.crypto." ++ fn) bytes [(bytes,a),(bytes,"zeroinitializer")]
    let fn := if dec then "aesimc" else "aesmc"
    let y ← if last then pure x else intrinsic ("aarch64.crypto." ++ fn) bytes [(bytes,x)]
    bindVal s!"xor {bytes} {y}, {b}"
  else
    let fn := if inv then "aesimc" else (if dec then "aesdec" else "aesenc") ++ (if last then "last" else "")
    let x ← cast "bitcast" bytes words a
    let args ← if inv then pure [(words,x)] else do
      pure [(words,x),(words,← cast "bitcast" bytes words b)]
    cast "bitcast" words bytes (← intrinsic ("x86.aesni." ++ fn) words args)

def leaf (arm : Bool) (sym params : String) (f : Func) (args : List String) : M Unit := do
  let op := f.hw.getD ""
  let t := resultTy f.results
  let features := if arm then "+aes" else "+aes,+pclmul"
  line s!"define internal fastcc {t} {sym}.hw({params}) \"target-features\"=\"{features}\" \{"
  let mut v := "poison"
  if op == "aesHardware" then
    v := "1"
  else if op.startsWith "clmul" then
    v ← clmul arm (op == "clmulHi") args[0]! args[1]!
  else if op == "aesSubWord" then
    let init ← bindVal s!"insertelement <4 x i32> poison, i32 {args[0]!}, i32 0"
    let all ← bindVal s!"shufflevector <4 x i32> {init}, <4 x i32> poison, <4 x i32> zeroinitializer"
    let z ← aes arm "aesEncLastRound" (← cast "bitcast" "<4 x i32>" bytes all) "zeroinitializer"
    let x ← cast "bitcast" bytes "<4 x i32>" z
    v ← bindVal s!"extractelement <4 x i32> {x}, i32 0"
  else if op.endsWith "4" then
    for i in [:4] do
      let x ← aes arm op args[i]! args[4]!
      v ← bindVal s!"insertvalue {t} {v}, {bytes} {x}, {i}"
  else
    v ← aes arm op args[0]! (args.getD 1 "")
  emit s!"ret {t} {v}"
  line "}"

def dispatch (sym : String) (f : Func) (args : List String) : M Unit := do
  let vs := ", ".intercalate ((f.paramTys.zip args).map fun (t,v) => ty t ++ " " ++ v)
  let t := resultTy f.results
  let ok ← bindVal "load i1, ptr @clv.crypto"
  terminate s!"br i1 {ok}, label %native, label %portable"
  label "native"
  let r ← bindVal s!"tail call fastcc {t} {sym}.hw({vs})"
  terminate s!"ret {t} {r}"
  label "portable"

end Clever.Backend.LLVM.Crypto
