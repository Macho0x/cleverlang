import Clever.Backend.LLVM.Base
import Clever.Prim.Hw

/-! The public CPU feature gate is initialized from Linux's initial stack
or CPUID before any application code or worker. Only the accelerated leaf
has the extended ISA. The original checked Flow is the portable path.
Every arm64 Mac has the instructions: there the leaf is the hardware path alone. -/
namespace Clever.Backend.LLVM.Crypto
open Flow

/-- Instructions which come and go together, with the flag that says so. -/
structure Group where
  flag  : String
  names : List String
  arm   : String
  x86   : Option String

def groups : List Group := [
  { flag := "@clv.crypto", names := Prim.Hw.rtNames, arm := "+aes", x86 := some "+aes,+pclmul" },
  { flag := "@clv.sha256", names := ["sha256Rounds4", "sha256Sched4"], arm := "+sha2"
    x86 := some "+sha,+sse4.1,+ssse3" },
  -- LLVM files FEAT_SHA512 under its sha3 feature
  { flag := "@clv.sha512", names := ["sha512Rounds2", "sha512Sched2"], arm := "+sha3", x86 := none }]

def group? (arm : Bool) (f : Func) : Option Group := do
  let n ← f.hw
  groups.find? fun g => g.names.contains n && (arm || g.x86.isSome)

def supported (arm : Bool) (f : Func) : Bool := (group? arm f).isSome

def Group.features (g : Group) (arm : Bool) : String := if arm then g.arm else g.x86.getD ""

def probe (arm : Bool) : M Unit := do
  for g in groups do line s!"{g.flag} = internal global i1 false"
  if arm then
    -- Search auxv for AT_HWCAP. Bits 3 and 4 are AES and PMULL, 6 is SHA2, 21 is SHA512.
    -- LLVM's sha3 feature covers FEAT_SHA3 too, and LLVM then merges XORs into EOR3 and
    -- BCAX on its own: ask for bit 17 as well.
    line r#"define internal void @clv.detect(ptr %stack) {
entry:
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
  %b2 = and i64 %hw, 64
  %ok2 = icmp ne i64 %b2, 0
  store i1 %ok2, ptr @clv.sha256
  %b5 = and i64 %hw, 2228224
  %ok5 = icmp eq i64 %b5, 2228224
  store i1 %ok5, ptr @clv.sha512
  br label %done
done:
  ret void
}"#
  else
    -- Leaf 1: AES and PCLMULQDQ (with SSE3, SSSE3 and SSE4.1 for the SHA code). Leaf 7, where
    -- there is one: SHA. The instruction writes all four registers, its inputs included.
    line r#"define internal {i32, i32, i32, i32} @clv.cpuid(i32 %leaf) {
  %r = call {i32, i32, i32, i32} asm sideeffect "cpuid", "={ax},={bx},={cx},={dx},0,2,~{flags}"(i32 %leaf, i32 0)
  ret {i32, i32, i32, i32} %r
}
define internal void @clv.detect(ptr %stack) {
  %r0 = call {i32, i32, i32, i32} @clv.cpuid(i32 0)
  %max = extractvalue {i32, i32, i32, i32} %r0, 0
  %r1 = call {i32, i32, i32, i32} @clv.cpuid(i32 1)
  %hw = extractvalue {i32, i32, i32, i32} %r1, 2
  %bits = and i32 %hw, 33554434
  %ok = icmp eq i32 %bits, 33554434
  store i1 %ok, ptr @clv.crypto
  %vec = and i32 %hw, 524801
  %okv = icmp eq i32 %vec, 524801
  %has7 = icmp uge i32 %max, 7
  %try = and i1 %okv, %has7
  br i1 %try, label %seven, label %done
seven:
  %r7 = call {i32, i32, i32, i32} @clv.cpuid(i32 7)
  %ext = extractvalue {i32, i32, i32, i32} %r7, 1
  %sha = and i32 %ext, 536870912
  %ok2 = icmp ne i32 %sha, 0
  store i1 %ok2, ptr @clv.sha256
  br label %done
done:
  ret void
}"#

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

private def lanes4 := "<4 x i32>"

private def pick (t a b : String) (idx : List Nat) : M String :=
  let mask := ", ".intercalate (idx.map fun i => s!"i32 {i}")
  bindVal s!"shufflevector {t} {a}, {t} {b}, <{idx.length} x i32> <{mask}>"

/-- Four rounds and one schedule step of SHA-256. x86 keeps the state as `(a,b,e,f)` and
`(c,d,g,h)`, each from its last lane down, and does two rounds per instruction. -/
private def sha256 (arm sched : Bool) (xs : List String) : M (List String) := do
  let call (name : String) (vs : List String) := intrinsic name lanes4 (vs.map (lanes4, ·))
  let [a, b, c] := xs.take 3 | throw "LLVM: SHA-256 arity"
  if sched then
    let d := xs.getD 3 ""
    if arm then
      let s ← call "aarch64.crypto.sha256su0" [a, b]
      return [← call "aarch64.crypto.sha256su1" [s, c, d]]
    let s ← call "x86.sha256msg1" [a, b]
    let s ← bindVal s!"add {lanes4} {s}, {← pick lanes4 c d [1, 2, 3, 4]}"
    return [← call "x86.sha256msg2" [s, d]]
  if arm then
    let round (name x y : String) := intrinsic name lanes4 [(lanes4, x), (lanes4, y), (lanes4, c)]
    return [← round "aarch64.crypto.sha256h" a b, ← round "aarch64.crypto.sha256h2" b a]
  let abef ← pick lanes4 a b [5, 4, 1, 0]
  let cdgh ← pick lanes4 a b [7, 6, 3, 2]
  let high ← pick lanes4 c "poison" [2, 3, 2, 3]
  let mid ← call "x86.sha256rnds2" [cdgh, abef, c]
  let last ← call "x86.sha256rnds2" [abef, mid, high]
  return [← pick lanes4 last mid [3, 2, 7, 6], ← pick lanes4 last mid [1, 0, 5, 4]]

/-- As `Prim.Hw.sha512Rounds2` and `sha512Sched2`, instruction for instruction. -/
private def sha512 (sched : Bool) (xs : List String) : M (List String) := do
  let call (name : String) (vs : List String) :=
    intrinsic ("aarch64.crypto." ++ name) words (vs.map (words, ·))
  let ext (a b : String) := pick words a b [1, 2]
  let [a, b, c, d, e] := xs | throw "LLVM: SHA-512 arity"
  if sched then
    return [← call "sha512su1" [← call "sha512su0" [a, b], e, ← ext c d]]
  let s ← bindVal s!"add {words} {← pick words e "poison" [1, 0]}, {d}"
  let t ← call "sha512h" [s, ← ext c d, ← ext b c]
  return [← call "sha512h2" [t, b, a], a, ← bindVal s!"add {words} {b}, {t}", c]

/-- The accelerated function under the symbol `sym`. -/
def leaf (arm : Bool) (g : Group) (sym params attrs : String) (f : Func) (args : List String) : M Unit := do
  let op := f.hw.getD ""
  let t := resultTy f.results
  line s!"define internal fastcc {t} {sym}({params}) {attrs} \"target-features\"=\"{g.features arm}\" \{"
  modify fun s => { s with closed := false, next := 0 }
  if op.startsWith "sha" then
    let xs ← if op.startsWith "sha256" then sha256 arm (op == "sha256Sched4") args
      else sha512 (op == "sha512Sched2") args
    let v ← match xs with
      | [x] => pure x
      | _ => do
        let mut v := "poison"
        for ((x, l), i) in (xs.zip f.results).zipIdx do
          v ← bindVal s!"insertvalue {t} {v}, {ty l} {x}, {i}"
        pure v
    emit s!"ret {t} {v}"
    line "}"
    return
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

/-- Enter the accelerated copy `sym` when the CPU has every group of `gs`. -/
def dispatch (gs : List Group) (sym : String) (f : Func) (args : List String) : M Unit := do
  let vs := ", ".intercalate ((f.paramTys.zip args).map fun (t,v) => ty t ++ " " ++ v)
  let t := resultTy f.results
  let mut ok := "true"
  for g in gs do
    let x ← bindVal s!"load i1, ptr {g.flag}"
    ok ← if ok == "true" then pure x else bindVal s!"and i1 {ok}, {x}"
  terminate s!"br i1 {ok}, label %native, label %portable"
  label "native"
  let instr := s!"tail call fastcc {t} {sym}({vs})"
  if f.results.isEmpty then
    emit instr
    terminate "ret void"
  else terminate s!"ret {t} {← bindVal instr}"
  label "portable"

end Clever.Backend.LLVM.Crypto
