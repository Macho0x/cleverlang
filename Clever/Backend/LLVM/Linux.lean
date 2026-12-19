import Clever.Backend.LLVM.Darwin
import Clever.Flow.Atomic
import Clever.Flow.Locked

/-! Target-specific instructions. Syscall numbers, TLS layout, the allocator,
thread protocol and OS services are supplied by the checked Clever module. -/
namespace Clever.Backend.LLVM
open Flow

def triple (arm : Bool) (darwin := false) :=
  if darwin then Darwin.triple else if arm then "aarch64-unknown-linux-gnu" else "x86_64-unknown-linux-gnu"

def start (arm : Bool) : String :=
  let asm := if arm then
      "mov x0, sp\\0Abl clever_entry\\0Abrk #0"
    else "movq %rsp, %rdi\\0Aandq $$-16, %rsp\\0Acallq clever_entry\\0Aud2"
  "define void @_start() naked noreturn nounwind {\n  call void asm sideeffect \"" ++
    asm ++ "\", \"~{memory}\"()\n  unreachable\n}\n"

private def tls (c : Context) : M String := do
  if c.darwin then return ← bindVal "load ptr, ptr @clv.local, align 8"
  let asm := if c.arm then "mrs $0, tpidr_el0" else "movq %fs:0, $0"
  bindVal ("call ptr asm sideeffect \"" ++ asm ++ "\", \"=r,~{memory}\"()")

/-- The clone child begins on a different stack and cannot execute any
spill or reload from its parent's frame. Branch before leaving the asm. -/
private def syscall (arm clone : Bool) (args : List String) : M String := do
  let asm := if arm then
      if clone then "svc #0\\0Acbnz x0, 1f\\0Abl sysio_worker\\0Abrk #0\\0A1:" else "svc #0"
    else if clone then "syscall\\0Atestq %rax, %rax\\0Ajnz 1f\\0Acallq sysio_worker\\0Aud2\\0A1:"
    else "syscall"
  let regs := if arm then
      (if clone then "={x0},{x8},0,{x1},{x3}" else "={x0},{x8},0,{x1},{x2},{x3},{x4},{x5}") ++
      ",~{cc},~{memory}"
    else
      (if clone then "={ax},0,{di},{si},{r8}" else "={ax},0,{di},{si},{dx},{r10},{r8},{r9}") ++
      ",~{rcx},~{r11},~{flags},~{memory}"
  let actual := ", ".intercalate (args.map ("i64 " ++ ·))
  bindVal s!"call i64 asm sideeffect \"{asm}\", \"{regs}\"({actual})"

private def atomic (op : String) (bits : Nat) (order : String) (args : List String) : M String := do
  let t := s!"i{bits}"
  let p := args[0]!
  let v := args.getD 1 ""
  let align := s!", align {bits/8}"
  let failOrder := if order == "seq_cst" then order else "monotonic"
  match op with
  | "load" =>
    if order == "release" || order == "acq_rel" then throw "invalid atomic load ordering"
    bindVal s!"load atomic {t}, ptr {p} {order}{align}"
  | "store" =>
    if order == "acquire" || order == "acq_rel" then throw "invalid atomic store ordering"
    emit s!"store atomic {t} {v}, ptr {p} {order}{align}"
    return ""
  | "cas" =>
    let pair ← bindVal s!"cmpxchg ptr {p}, {t} {v}, {t} {args[2]!} {order} {failOrder}{align}"
    bindVal ("extractvalue { " ++ t ++ ", i1 } " ++ pair ++ ", 1")
  | "swap" | "xchg" | "fetchAdd" | "add" | "sub" | "and" | "or" =>
    let instr := match op with | "swap" => "xchg" | "fetchAdd" => "add" | _ => op
    bindVal s!"atomicrmw {instr} ptr {p}, {t} {v} {order}{align}"
  | _ => throw s!"unknown atomic operation {op}"

/-- Only reachable when printing the embedded Linux unit. -/
def privileged (c : Context) (name : String) (args : List String) : M String := do
  if !c.system then throw s!"LLVM: private operation {name}"
  if c.globals.contains name then return "@" ++ name
  match name with
  | "sysabi_addr" => cast "ptrtoint" "ptr" "i64" args[0]!
  | "sysabi_ptr" => cast "inttoptr" "i64" "ptr" args[0]!
  | "sysabi_tls" =>
    if c.single then bindVal "load ptr, ptr @clv.local, align 8" else tls c
  | "sysabi_callback" =>
    unless c.darwin do throw "LLVM: expected Darwin worker callback"
    cast "ptrtoint" "ptr" "i64" "@sysio_thread"
  | "sysabi_raw" | "sysabi_clone" =>
    if c.darwin then throw "LLVM: Linux syscall in Darwin runtime"
    syscall c.arm (name == "sysabi_clone") args
  | "sysabi_install" =>
    if c.darwin then
      emit s!"store ptr {args[0]!}, ptr @clv.local, align 8"
      return ""
    if c.arm then
      emit ("call void asm sideeffect \"msr tpidr_el0, $0\", \"r,~{memory}\"(ptr " ++ args[0]! ++ ")")
    else
      let p ← cast "ptrtoint" "ptr" "i64" args[0]!
      discard <| syscall false false ["158","4098",p,"0","0","0","0"]
    -- Materialize the installed pointer once if no worker can be
    -- launched. LLVM can now reuse it across independent memory accesses.
    if c.single then emit s!"store ptr {← tls c}, ptr @clv.local, align 8"
    return ""
  | "sysabi_main" => bindVal "call i64 @sysabi_main()"
  | "sysabi_invoke" =>
    let fn ← cast "inttoptr" "i64" "ptr" args[0]!
    let ctx ← cast "inttoptr" "i64" "ptr" args[1]!
    emit s!"call void {fn}(ptr {ctx}, i64 {args[2]!}, i64 {args[3]!})"
    return ""
  | "sysabi_dispatch" =>
    let fn ← cast "inttoptr" "i64" "ptr" args[0]!
    bindVal s!"call i64 {fn}(i64 {args[1]!}, ptr {args[2]!}, ptr {args[3]!})"
  | "sysabi_jit_call4" =>
    let fn ← cast "inttoptr" "i64" "ptr" args[0]!
    bindVal s!"call i64 {fn}(i64 {args[1]!}, i64 {args[2]!}, i64 {args[3]!}, i64 {args[4]!})"
  | "sysabi_jit_call_mem" =>
    let fn ← cast "inttoptr" "i64" "ptr" args[0]!
    bindVal s!"call i64 {fn}(ptr {args[1]!}, i64 {args[2]!}, i64 {args[3]!}, i64 {args[4]!})"
  | "sysabi_clear_cache" =>
    if c.arm && !c.darwin then
      let asm :=
        "cbz $1, 3f\\0A" ++
        "mrs x9, ctr_el0\\0A" ++
        "ubfx x10, x9, #16, #4\\0A" ++
        "mov x11, #4\\0A" ++
        "lsl x10, x11, x10\\0A" ++
        "sub x12, x10, #1\\0A" ++
        "add x13, $0, $1\\0A" ++
        "bic x12, $0, x12\\0A" ++
        "1: dc cvau, x12\\0A" ++
        "add x12, x12, x10\\0A" ++
        "cmp x12, x13\\0A" ++
        "b.lo 1b\\0A" ++
        "dsb ish\\0A" ++
        "and x10, x9, #15\\0A" ++
        "lsl x10, x11, x10\\0A" ++
        "sub x12, x10, #1\\0A" ++
        "bic x12, $0, x12\\0A" ++
        "2: ic ivau, x12\\0A" ++
        "add x12, x12, x10\\0A" ++
        "cmp x12, x13\\0A" ++
        "b.lo 2b\\0A" ++
        "dsb ish\\0A" ++
        "isb\\0A" ++
        "3:"
      emit s!"call void asm sideeffect \"{asm}\", \"r,r,~\{x9},~\{x10},~\{x11},~\{x12},~\{x13},~\{cc},~\{memory}\"(ptr {args[0]!}, i64 {args[1]!})"
    return ""
  | _ =>
    let op := (name.drop 7).toString
    let narrow := op.endsWith "32"
    let op := if narrow then (op.dropEnd 2).toString else op
    let order ← match args.getLast? with
      | some "0" => pure "monotonic"
      | some "2" => pure "acquire"
      | some "3" => pure "release"
      | some "4" => pure "acq_rel"
      | some "5" => pure "seq_cst"
      | _ => throw s!"LLVM: unknown private operation or memory ordering {name} {args}"
    atomic op (if narrow then 32 else 64) order args

/-- Override the interpreter's sequential scheduling hooks and single-step
atomics at their definitions, leaving the dispatch and coroutine bodies in Flow. -/
def runtimeBody (c : Context) (f : Func) (args : List String) : M Bool := do
  if f.name.startsWith Atomic.prefix_ then
    let [_,_,op,bits] := f.name.splitOn "$" | throw "invalid atomic name"
    let x ← atomic op bits.toNat! "seq_cst" args
    terminate s!"ret {resultTy f.results} {x}"
    return true
  if !c.bare then return false
  let p := args.getD 0 ""
  let key := args.getD 1 ""
  match f.name with
  | "clv$locked$lock" => emit s!"call void @sysio_lock(ptr {p})"
  | "clv$locked$unlock" => emit s!"call void @sysio_unlock(ptr {p})"
  | "clv$sched$lock" => emit s!"call void @sysio_taskLock(ptr {p})"
  | "clv$sched$unlock" => emit s!"call void @sysio_taskUnlock(ptr {p})"
  | "clv$sched$waitid" | "clv$sched$waitptr" | "clv$sched$sigid" | "clv$sched$sigptr" =>
    let k ← if f.name.endsWith "ptr" then cast "ptrtoint" "ptr" "i64" key else pure key
    let fn := if f.name.startsWith "clv$sched$wait" then "sysio_waitKey" else "sysio_signal"
    emit s!"call void @{fn}(i64 {k})"
  | "clv$sched$waitstatus" =>
    terminate s!"ret {resultTy f.results} 3"
    return true
  | "clv$sched$run" =>
    let some fn := c.names.get? "clv$dispatch" | throw "LLVM: missing coroutine dispatcher"
    emit s!"call void @sysio_tasks(ptr {p}, i64 ptrtoint (ptr {fn} to i64))"
  | _ => return false
  terminate "ret void"
  return true

def stackCheck (c : Context) : M Unit := do
  let frame ← intrinsic "frameaddress.p0" "ptr" [("i32","0")]
  let limit ← bindVal s!"getelementptr i8, ptr {← tls c}, i64 32"
  let low ← bindVal s!"load ptr, ptr {limit}, align 8"
  let ok ← bindVal s!"icmp uge ptr {frame}, {low}"
  terminate s!"br i1 {ok}, label %body, label %overflow{← weights false}"
  label "overflow"
  trap c.arm
  label "body"

/-- Precomputed byte images for the initial Io and capability records. -/
def entry (arm darwin : Bool) (args : List (Array UInt8)) (results : List VTy)
    (sandbox : Option (Bool × Bool × Bool)) : M Unit := do
  line (if darwin then Darwin.entry else start arm)
  for (bs, i) in args.zipIdx do
    line s!"@cap{i} = internal global [{bs.size} x i8] {byteString bs}, align 16"
  line "define internal i64 @sysabi_main() {"
  if let some (fs, net, jit) := sandbox then
    if darwin then throw "cleverlibc --sandbox requires Linux Landlock"
    emit s!"call void @sysio_sandbox(i64 {if fs then 1 else 0}, i64 {if net then 1 else 0}, i64 {if jit then 1 else 0})"

  let actual := ", ".intercalate (args.zipIdx.map fun (_, i) => s!"ptr @cap{i}")
  let call := s!"call {resultTy results} @clever_main({actual})"
  match results with
  | [] => emit call; emit "ret i64 0"
  | [.bv w] =>
    let r ← resize w.bits 64 (← bindVal call)
    emit s!"ret i64 {r}"
  | _ => throw "unsupported entry result"
  line "}"

end Clever.Backend.LLVM
