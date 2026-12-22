import Clever.Backend.LLVM.Base

/-!
# The C boundary of library IR

Flow functions call each other with first-class LLVM values. A C host does not: it extends
narrow integers, passes floats in FP registers and returns structs by the platform's rules.
Everything which crosses that boundary goes through a wrapper printed here:

* `exportWrapper`: the external symbol of an export, around its internal body `@clv_f_NAME`.
  The body has a name of our own, so LLVM cannot take a call of a Clever function named `abs`
  or `strlen` for the C library's;
* `importShim`: an internal function `@clv.import.NAME` around a foreign one.

**Extension.** What we hand out is always extended (`zeroext`, or `signext` for `I8`/`I16`).
What we receive is only *assumed* extended where the platform promises it (Darwin arm64 and,
as clang does, x86-64). AAPCS64 on Linux leaves the upper bits unspecified, and there an
attribute on an incoming value would turn garbage into an out-of-range `U8`.

**Structs.** A multi-word result is the struct `clever header` prints. Above 16 bytes it is
returned through `sret`; else packed into one or two 64-bit registers. Both layouts are
computed here instead of trusting the module's data layout.
-/
namespace Clever.Backend.LLVM
open Flow

def extension (w : Word) : VTy → String
  | .bv b => if b.bits < 32 then (if w == .signed then "signext " else "zeroext ") else ""
  | _ => ""

/-- May a value we receive be assumed extended to 32 bits? -/
def Context.trustsExtension (c : Context) : Bool := c.darwin || !c.arm

/-- The extension a value we receive carries, when the code may rely on it. Never a signed one:
`clever header` says `int8_t`, the prototypes of the C backend say `uint8_t`, and a host built
against either has to work, so those are extended again here. -/
def Context.received (c : Context) (w : Word) (t : VTy) : String :=
  if c.trustsExtension && !(w matches .signed) then extension w t else ""

private def fpType (w : Word) (t : VTy) : String :=
  match w, t with
  | .float, .bv .w32 => "float"
  | .float, .bv .w64 => "double"
  | _, t => ty t

private def bytesOf : VTy → Nat
  | .ptr => 8
  | .bv w => w.bytes
  | .vec l n => l.bytes * n

/-- Offsets, size and alignment of the C struct of `ts`. -/
def structLayout (ts : List VTy) : List Nat × Nat × Nat := Id.run do
  let up (n a : Nat) := (n + a - 1) / a * a
  let mut offs := []
  let mut size := 0
  let mut align := 1
  for t in ts do
    let n := max 1 (bytesOf t)
    size := up size n
    offs := size :: offs
    size := size + n
    align := max align n
  return (offs.reverse, up size align, align)

inductive Return where
  /-- No result or one word. -/
  | plain
  /-- A struct of at most 16 bytes, as this LLVM type. -/
  | packed (type : String)
  /-- A struct in memory the caller owns. -/
  | memory
  /-- An AArch64 homogeneous vector aggregate: LLVM's own convention is C's. -/
  | vectors

def returnKind (arm : Bool) (ts : List VTy) : Return :=
  if ts.length < 2 then .plain
  else if arm && ts.length ≤ 4 && ts.all (· == ts.head!) &&
      (ts.head! matches .vec ..) && bytesOf ts.head! ≤ 16 then .vectors
  else
    let (_, size, _) := structLayout ts
    if size > 16 then .memory else .packed (if size ≤ 8 then "i64" else "[2 x i64]")

/-- A `bool` occupies a byte in memory. -/
private def storeField (base : String) (off : Nat) (t : VTy) (v : String) : M Unit := do
  let p ← bindVal s!"getelementptr inbounds i8, ptr {base}, i64 {off}"
  if t == .bv .w1 then emit s!"store i8 {← cast "zext" "i1" "i8" v}, ptr {p}, align 1"
  else emit s!"store {ty t} {v}, ptr {p}, align {max 1 (bytesOf t)}"

private def loadField (base : String) (off : Nat) (t : VTy) : M String := do
  let p ← bindVal s!"getelementptr inbounds i8, ptr {base}, i64 {off}"
  if t == .bv .w1 then cast "trunc" "i8" "i1" (← bindVal s!"load i8, ptr {p}, align 1")
  else bindVal s!"load {ty t}, ptr {p}, align {max 1 (bytesOf t)}"

private def word (ws : List Word) (i : Nat) : Word := ws.getD i .unsigned

/-- The external symbol `@sym` of a function whose body is `body`. `params` are the body's
printed parameters: the wrapper repeats the borrow facts, so nothing is lost when LLVM
inlines the body into it. -/
def exportWrapper (c : Context) (sym link body cc attrs : String) (tys results : List VTy)
    (params names : List String) (sig : Signature) (extra : M (List String)) : M Unit := do
  let kind := returnKind c.arm results
  let (offs, size, align) := structLayout results
  let own := (tys.zip (params.zip names)).zipIdx.map fun ((t, p, x), i) =>
    let e := c.received (word sig.params i) t
    if e.isEmpty then p else s!"{ty t} {e}{x}"
  let own := if kind matches .memory then
      s!"ptr noalias nonnull sret([{size} x i8]) align {align} %ret" :: own else own
  let rt := match kind with
    | .plain => (match results with | [t] => extension (word sig.results 0) t | _ => "") ++ resultTy results
    | .packed t => t
    | .memory => "void"
    | .vectors => resultTy results
  line s!"define {link}{rt} @{sym}({", ".intercalate own}) {attrs} \{"
  line "entry:"
  modify fun s => { s with closed := false, values := {}, buffers := [], next := 0 }
  let out ← match kind with
    | .packed t => do
      let p ← bindVal s!"alloca {t}, align 16"
      -- padding must not show the host what the stack held
      emit s!"store {t} zeroinitializer, ptr {p}, align 16"
      pure p
    | _ => pure "%ret"
  let args := (tys.zip names).map (fun (t, x) => ty t ++ " " ++ x) ++ (← extra)
  let call := s!"call {cc}{resultTy results} {body}({", ".intercalate args})"
  if results.isEmpty then
    emit call
    terminate "ret void"
  else
    let r ← bindVal call
    match kind with
    | .plain | .vectors => terminate s!"ret {resultTy results} {r}"
    | .packed _ | .memory =>
      for ((t, off), i) in (results.zip offs).zipIdx do
        storeField out off t (← bindVal s!"extractvalue {resultTy results} {r}, {i}")
      match kind with
      | .packed t => terminate s!"ret {t} {← bindVal s!"load {t}, ptr {out}, align 16"}"
      | _ => terminate "ret void"
  line "}\n"

def importSymbol (name : String) : String := "@clv.import." ++ name

/-- Declare the foreign function `im` and print its shim, which has the Flow signature.
Neither may be taken for a C library function: the host decides what `name` does. -/
def importShim (c : Context) (im : Import) (sig : Signature) : M Unit := do
  let kind := returnKind c.arm im.results
  let (offs, size, align) := structLayout im.results
  let ps := im.params.zipIdx.map fun (t, i) =>
    let w := word sig.params i
    (t, fpType w t, extension w t, s!"%a{i}")
  let sret := s!"ptr sret([{size} x i8]) align {align}"
  let rword := word sig.results 0
  let rt := match kind, im.results with
    | .plain, [t] => fpType rword t
    | .plain, _ => "void"
    | .packed t, _ => t
    | .memory, _ => "void"
    | .vectors, ts => resultTy ts
  let rext := match kind, im.results with
    | .plain, [t] => c.received rword t
    | _, _ => ""
  let hidden := if kind matches .memory then [sret] else []
  let protos := hidden ++ ps.map fun (_, t, e, _) => (t ++ " " ++ e).trimAsciiEnd.toString
  declare s!"declare {rext}{rt} @{im.name}({", ".intercalate protos}) nobuiltin"
  let formals := ps.map fun (t, _, _, x) => ty t ++ " " ++ x
  line s!"define internal {resultTy im.results} {importSymbol im.name}({", ".intercalate formals}) alwaysinline \{"
  line "entry:"
  modify fun s => { s with closed := false, values := {}, buffers := [], next := 0 }
  let tmp ← match kind with
    | .memory => bindVal s!"alloca [{size} x i8], align {align}"
    | .packed t => bindVal s!"alloca {t}, align 16"
    | _ => pure ""
  let args ← ps.mapM fun (t, f, e, x) => do pure s!"{f} {e}{← cast "bitcast" (ty t) f x}"
  let args := if kind matches .memory then s!"{sret} {tmp}" :: args else args
  let call := s!"call {rext}{rt} @{im.name}({", ".intercalate args}) nobuiltin"
  match kind, im.results with
  | .plain, [t] => terminate s!"ret {ty t} {← cast "bitcast" rt (ty t) (← bindVal call)}"
  | .plain, _ => emit call; terminate "ret void"
  | .vectors, ts => terminate s!"ret {resultTy ts} {← bindVal call}"
  | _, ts =>
    if let .packed t := kind then emit s!"store {t} {← bindVal call}, ptr {tmp}, align 16"
    else emit call
    let mut r := "poison"
    for ((t, off), i) in (ts.zip offs).zipIdx do
      r ← bindVal s!"insertvalue {resultTy ts} {r}, {ty t} {← loadField tmp off t}, {i}"
    terminate s!"ret {resultTy ts} {r}"
  line "}\n"

/-! ## Stack limits of library code

The recursive functions of a library compare their frame with the stack of the thread that
entered them (SPEC-v3 §2.5). `@clv.stack.limit` finds that stack once per thread; inside a
recursion the limit travels as a parameter. On a stack the thread does not own, such as a
host's coroutine, the entry may use 256 KiB below its frame. -/

private def darwinStack := r#"  %self = call ptr @pthread_self()
  %n0 = call i64 @pthread_get_stacksize_np(ptr %self)
  %top = call ptr @pthread_get_stackaddr_np(ptr %self)
  %topi = ptrtoint ptr %top to i64
  %b0 = sub i64 %topi, %n0
  br label %probed
probed:
  %base = phi i64 [ %b0, %probe ]
  %n = phi i64 [ %n0, %probe ]"#

/-- The main thread's stack grows on demand: musl reports only what is mapped so far, and
the kernel keeps 1 MiB clear above the next mapping. RLIMIT_STACK bounds both. -/
private def linuxStack (arm : Bool) :=
  let (tid, pid) := if arm then ("178", "172") else ("186", "39")
  s!"  %attr = alloca [256 x i8], align 16
  %lowp = alloca ptr, align 8
  %np = alloca i64, align 8
  %rl = alloca [2 x i64], align 8
  store ptr null, ptr %lowp
  store i64 0, ptr %np
  %self = call i64 @pthread_self()
  %e0 = call i32 @pthread_getattr_np(i64 %self, ptr %attr)
  %ok0 = icmp eq i32 %e0, 0
  br i1 %ok0, label %attrs, label %probed
attrs:
  %e1 = call i32 @pthread_attr_getstack(ptr %attr, ptr %lowp, ptr %np)
  %e2 = call i32 @pthread_attr_destroy(ptr %attr)
  %lp = load ptr, ptr %lowp
  %b0 = ptrtoint ptr %lp to i64
  %n0 = load i64, ptr %np
  %tid = call i64 (i64, ...) @syscall(i64 {tid})
  %pid = call i64 (i64, ...) @syscall(i64 {pid})
  %main = icmp eq i64 %tid, %pid
  br i1 %main, label %first, label %probed
first:
  %top = add i64 %b0, %n0
  %e3 = call i32 @getrlimit(i32 3, ptr %rl)
  %rok = icmp eq i32 %e3, 0
  %r0 = load i64, ptr %rl
  %inf = icmp eq i64 %r0, -1
  %r1 = select i1 %inf, i64 8388608, i64 %r0
  %r2 = select i1 %rok, i64 %r1, i64 %n0
  %gapq = lshr i64 %r2, 2
  %gap = call i64 @llvm.umin.i64(i64 %gapq, i64 1048576)
  %n1 = sub i64 %r2, %gap
  %b1 = sub i64 %top, %n1
  br label %probed
probed:
  %base = phi i64 [ 0, %probe ], [ %b0, %attrs ], [ %b1, %first ]
  %n = phi i64 [ 0, %probe ], [ %n0, %attrs ], [ %n1, %first ]"

def stackLimit (arm darwin : Bool) (reserve : Nat) : M Unit := do
  for g in ["limit", "size", "low"] do
    line s!"@clv.stack.{g}.tl = internal thread_local global i64 0, align 8"
  for d in ["ptr @llvm.frameaddress.p0(i32)", "i64 @llvm.umin.i64(i64, i64)"] ++
      (if darwin then ["ptr @pthread_self()", "i64 @pthread_get_stacksize_np(ptr)",
        "ptr @pthread_get_stackaddr_np(ptr)"]
      else ["i64 @pthread_self()", "i32 @pthread_getattr_np(i64, ptr)",
        "i32 @pthread_attr_getstack(ptr, ptr, ptr)", "i32 @pthread_attr_destroy(ptr)",
        "i64 @syscall(i64, ...)", "i32 @getrlimit(i32, ptr)"]) do
    declare ("declare " ++ d)
  line s!"define internal i64 @clv.stack.limit() noinline nounwind \{
entry:
  %fp = call ptr @llvm.frameaddress.p0(i32 0)
  %sp = ptrtoint ptr %fp to i64
  %limit = load i64, ptr @clv.stack.limit.tl
  %size = load i64, ptr @clv.stack.size.tl
  %d = sub i64 %sp, %limit
  %in = icmp ult i64 %d, %size
  br i1 %in, label %hit, label %slow
hit:
  ret i64 %limit
slow:
  %low = load i64, ptr @clv.stack.low.tl
  %known = icmp ne i64 %low, 0
  br i1 %known, label %outside, label %probe
probe:
{if darwin then darwinStack else linuxStack arm}
  %half = lshr i64 %n, 1
  %res = call i64 @llvm.umin.i64(i64 {reserve}, i64 %half)
  %limit1 = add i64 %base, %res
  %size1 = sub i64 %n, %res
  %low1 = call i64 @llvm.umax.i64(i64 %base, i64 1)
  store i64 %limit1, ptr @clv.stack.limit.tl
  store i64 %size1, ptr @clv.stack.size.tl
  store i64 %low1, ptr @clv.stack.low.tl
  %d1 = sub i64 %sp, %limit1
  %in1 = icmp ult i64 %d1, %size1
  br i1 %in1, label %hit1, label %outside
hit1:
  ret i64 %limit1
outside:
  %lim = phi i64 [ %limit, %slow ], [ %limit1, %probed ]
  %lo = phi i64 [ %low, %slow ], [ %low1, %probed ]
  %under = icmp ult i64 %sp, %lim
  %above = icmp uge i64 %sp, %lo
  %full = and i1 %under, %above
  %foreign = call i64 @llvm.usub.sat.i64(i64 %sp, i64 {262144 - min reserve 131072})
  %r = select i1 %full, i64 %lim, i64 %foreign
  ret i64 %r
}\n"
  declare "declare i64 @llvm.umax.i64(i64, i64)"
  declare "declare i64 @llvm.usub.sat.i64(i64, i64)"

/-! ## Erasure after a secret computation (SPEC-v1 §9.7) -/

/-- Zero the `n` bytes below the caller's frame, where the frames of the call that just
returned were. The stores are volatile and their address escapes, so they stay.

It is a loop and not `memset`, because it must not call anything. The registers still hold
what the computation left in them, and the first call through a lazily bound PLT saves all
argument and vector registers on the stack, below what is erased here (glibc's
`_dl_runtime_resolve`; seen on arm64). The wrapper clears those registers when it returns
(`clearRegisters`), for the same reason: its caller's next call may be such a one. -/
def scrubber : String := r#"define internal void @clv.stack.scrub(i64 %n) noinline nounwind "no-builtins" {
entry:
  %p = alloca i8, i64 %n, align 16
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %j, %loop ]
  %q = getelementptr i8, ptr %p, i64 %i
  store volatile <2 x i64> zeroinitializer, ptr %q, align 16
  %j = add nuw i64 %i, 16
  %more = icmp ult i64 %j, %n
  br i1 %more, label %loop, label %done
done:
  call void asm sideeffect "", "r,~{memory}"(ptr %p)
  ret void
}"#

/-- The attribute of an erasing wrapper: every call-used register but the result is zero when
it returns. -/
def clearRegisters : String := "\"zero-call-used-regs\"=\"all\""

end Clever.Backend.LLVM
