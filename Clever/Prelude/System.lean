import Clever.Syntax.Parser
import Clever.Core.Walk

namespace Clever.SystemIO

open Core

/-- The complete allowlist. No source read by the package loader participates.
Keep in sync with the embedded files (include_str revision 77). -/
def sources : List (String × String) := [
  ("memory.clvr", include_str "../../lib/std/src/sys/memory.clvr"),
  ("handles.clvr", include_str "../../lib/std/src/sys/handles.clvr"),
  ("console.clvr", include_str "../../lib/std/src/sys/console.clvr"),
  ("clock.clvr", include_str "../../lib/std/src/sys/clock.clvr"),
  ("args.clvr", include_str "../../lib/std/src/sys/args.clvr"),
  ("files.clvr", include_str "../../lib/std/src/sys/files.clvr"),
  ("metadata.clvr", include_str "../../lib/std/src/sys/metadata.clvr"),
  ("scan.clvr", include_str "../../lib/std/src/sys/scan.clvr"),
  ("listing.clvr", include_str "../../lib/std/src/sys/listing.clvr"),
  ("network.clvr", include_str "../../lib/std/src/sys/network.clvr"),
  ("sockets.clvr", include_str "../../lib/std/src/sys/sockets.clvr"),
  ("poll.clvr", include_str "../../lib/std/src/sys/poll.clvr")]

def mark (origin : ModuleOrigin) : Syntax.Decl → Syntax.Decl
  | .func f => .func { f with origin, isUnsafe := f.isUnsafe || (origin.isSystem && f.isExtern) }
  | .data d => .data { d with capMembers := d.capMembers.map fun f => { f with origin } }
  | d => d

/-- Even a scalar could represent an fd. The private unit has no Clever-facing
exports at all. C dispatch roots are selected only after checking the unit. -/
def checkPrivate (prog : Syntax.Program) : Except String Unit := do
  for d in prog.decls do
    if let .func f := d then
      if f.isExport then
        throw (f.pos.errorAt "a system module cannot export platform handles or scratch storage")

def program (_ : Unit := ()) : Except String Syntax.Program := do
  let mut ds := []
  for (file, src) in sources do
    let p ← (Syntax.Parser.parseProgram src).mapError (s!"sys/{file}:" ++ ·)
    checkPrivate p
    ds := ds ++ p.decls.map (mark (.system file))
  return { decls := ds }

/-- Inspect nested fields too. A record or alias must not hide a foreign
address in a host signature, including after generic specialization. -/
private partial def hasAddress (env : RecordEnv) (seen : List String) : Ty → Bool
  | .rawPtr => true
  | .tuple ts => ts.any (hasAddress env seen)
  | .array t _ | .slice t | .buf t => hasAddress env seen t
  | .adt n ts => ts.any (hasAddress env seen) || hasAddress env seen (.record n)
  | .record n =>
    !seen.contains n && (env.find? n).any fun d =>
      (d.fields ++ d.variants.flatMap (·.fields)).any fun field =>
        hasAddress env (n :: seen) field.ty
  | _ => false

/-- Check the defining function after specialization. A privileged caller
cannot confer its origin on a user callback, nor can a package import the
private unit. Only private code can call its syscalls. -/
def checkBoundary (p : Core.Program) : Except String Unit := do
  let privateNames : Std.HashSet String := p.funcs.foldl (fun names f =>
    if f.origin.isSystem then names.insert f.name else names) {}
  for f in p.funcs do
    if !f.origin.isSystem then
      if f.isExport || f.isExtern || f.origin == .ioPrelude then
        if (f.ret :: f.params.map (·.ty)).any (hasAddress p.datas []) then
          throw (f.pos.errorAt "a RawPtr cannot cross an export or extern boundary (including nested fields)")
        if f.origin == .ioPrelude && f.ret matches .slice _ then
          throw (f.pos.errorAt "a public system function cannot return borrowed scratch storage")
      if !privateNames.isEmpty then
        for name in f.codeExprs.flatMap Core.Expr.callees do
          if privateNames.contains name then
            throw (f.pos.errorAt s!"private platform operation `{name}` is not available here")


/-- Private Linux syntax is elaborated only for include_str literals here, never
for a path, package name, or user-selected target source. Storage accessors
and intrinsics go through the same RawPtr and unsafe checks as the host ABI. -/
structure LinuxUnit where
  /-- False only when no kernel worker can access the Linux heap. -/
  sharedHeap : Bool
  ast : Syntax.Program
  globals : List (String × Nat × Nat)
  entry : String

def darwinSources : List (String × String) := [
  ("darwin_arm64/system.clvr", include_str "../../lib/std/src/sys/cleverlibc/darwin_arm64/system.clvr"),
  ("darwin_arm64/events.clvr", include_str "../../lib/std/src/sys/cleverlibc/darwin_arm64/events.clvr")]

def linuxSources : List (String × String) := [
  ("linux.clvr", include_str "../../lib/std/src/sys/cleverlibc/linux.clvr"),
  ("abi.clvr", include_str "../../lib/std/src/sys/cleverlibc/abi.clvr"),
  ("bytes.clvr", include_str "../../lib/std/src/sys/cleverlibc/bytes.clvr"),
  ("sync.clvr", include_str "../../lib/std/src/sys/cleverlibc/sync.clvr"),
  ("laws.clvr", include_str "../../lib/std/src/sys/cleverlibc/laws.clvr"),
  ("mem.clvr", include_str "../../lib/std/src/sys/cleverlibc/mem.clvr"),
  ("threads.clvr", include_str "../../lib/std/src/sys/cleverlibc/threads.clvr"),
  ("io.clvr", include_str "../../lib/std/src/sys/cleverlibc/io.clvr"),
  ("jit.clvr", include_str "../../lib/std/src/sys/cleverlibc/jit.clvr"),
  ("fs.clvr", include_str "../../lib/std/src/sys/cleverlibc/fs.clvr"),
  ("mapping.clvr", include_str "../../lib/std/src/sys/cleverlibc/mapping.clvr"),
  ("scan.clvr", include_str "../../lib/std/src/sys/cleverlibc/scan.clvr"),
  ("net.clvr", include_str "../../lib/std/src/sys/cleverlibc/net.clvr"),
  ("uring.clvr", include_str "../../lib/std/src/sys/cleverlibc/uring.clvr"),
  ("proc.clvr", include_str "../../lib/std/src/sys/cleverlibc/proc.clvr"),
  ("signals.clvr", include_str "../../lib/std/src/sys/cleverlibc/signals.clvr"),
  ("dns.clvr", include_str "../../lib/std/src/sys/cleverlibc/dns.clvr"),
  ("math.clvr", include_str "../../lib/std/src/sys/cleverlibc/math.clvr"),
  ("memory.clvr", include_str "../../lib/std/src/sys/memory.clvr"),
  ("console.clvr", include_str "../../lib/std/src/sys/console.clvr"),
  ("clock.clvr", include_str "../../lib/std/src/sys/clock.clvr"),
  ("args.clvr", include_str "../../lib/std/src/sys/args.clvr")]

def linuxProgram (arm : Bool) (heap : Nat) (sharedHeap := true) (darwin := false) (guarded := false)
    (ringPoller := false) : Except String LinuxUnit := do
  let mut ds := []
  let mut globals := []
  let mut entry := ""
  let files := if darwin then darwinSources ++ linuxSources.filter (·.1 != "linux.clvr") else linuxSources
  -- `sysio_jit_signal`, the process's signal entry point, has one definition: guard.clvr
  -- extends the stop flag of signals.clvr with the recovery of guarded machine code.
  -- What cleverlibc defines itself replaces the shared world routine of that name.
  let mut own : Std.HashSet String := {}
  let files := if guarded then files.filter (·.1 != "signals.clvr") ++
    [("guard.clvr", include_str "../../lib/std/src/sys/cleverlibc/guard.clvr")] else files
  for (file, src) in files do
    let mut lines := #[]
    for line in src.splitOn "\n" do
      match line.splitOn " " with
      | ["@sys_global", ty, n, sym] =>
        let width ← match ty with
          | "Atomic<U32>" | "Atomic<I32>" => pure 4
          | "Atomic<U64>" | "Atomic<I64>" => pure 8
          | _ => throw "system globals require a word-sized Atomic<T>"
        let some bytes := n.toNat? | throw "invalid global extent"
        if bytes == 0 || bytes % width != 0 then throw "misaligned atomic global"
        globals := (sym, bytes, width) :: globals
        lines := lines.push s!"extern fun {sym}(): RawPtr"
      | ["@sys_tls", n, "sysabi_tls"] =>
        let some bytes := n.toNat? | throw "invalid TLS extent"
        if bytes < 131072 || bytes % 16 != 0 then throw "invalid Linux TLS size"
        lines := lines.push s!"extern fun sysabi_tls(): RawPtr\nconst tlsSize: U64 = {bytes}u64"
      | ["@repr(C)", ty, field, a, x] =>
        let some off := (if arm then a else x).toNat? | throw "invalid kernel ABI offset"
        lines := lines.push s!"const {ty}_{field}: U64 = {off}u64"
      | ["@entry(\"_start\")", sym] =>
        unless entry.isEmpty do throw "duplicate Linux entry"
        entry := sym
      | _ => lines := lines.push (line.replace "@syscall(" "sysabi_raw(")
    let code := "\n".intercalate lines.toList
    let p ← (Syntax.Parser.parseProgram code).mapError (s!"sys/{file}:" ++ ·)
    checkPrivate p
    for d in p.decls do
      -- Shared world routines declare the host adapters as externs. On Linux
      -- their definitions instead come from the checked unit above.
      if let .func f := d then
        if f.isExtern && file != "abi.clvr" && file != "guard.clvr" && !file.startsWith "darwin_arm64/" then continue
        if file == "console.clvr" then
          if own.contains f.name then continue
        else own := own.insert f.name
      ds := mark (.system file) d :: ds
  let limit ← Syntax.Parser.parseProgram s!"const heapLimit: U64 = {heap}u64\nconst sharedHeap: Bool = {sharedHeap}\nconst ringPoller: Bool = {ringPoller}"
  if entry != "sysio_boot" then throw "expected Linux _start entry sysio_boot"
  return { sharedHeap, ast := { decls := limit.decls ++ ds.reverse }, globals := globals.reverse, entry }

private def atomicInstructions (bits suffix : String) : String :=
  let code := r#"
typedef uintBITS_t __attribute__((may_alias)) sysabi_wordBITS;
static inline uintBITS_t sysabi_loadSUFFIX(uint8_t *p,uint64_t o) { return __atomic_load_n((sysabi_wordBITS *)p,o); }
static inline void sysabi_storeSUFFIX(uint8_t *p,uintBITS_t v,uint64_t o) { __atomic_store_n((sysabi_wordBITS *)p,v,o); }
static inline uintBITS_t sysabi_xchgSUFFIX(uint8_t *p,uintBITS_t v,uint64_t o) { return __atomic_exchange_n((sysabi_wordBITS *)p,v,o); }
static inline bool sysabi_casSUFFIX(uint8_t *p,uintBITS_t old,uintBITS_t v,uint64_t o) {
  return __atomic_compare_exchange_n((sysabi_wordBITS *)p,&old,v,0,o,__ATOMIC_RELAXED);
}
static inline uintBITS_t sysabi_fetchAddSUFFIX(uint8_t *p,uintBITS_t v,uint64_t o) { return __atomic_fetch_add((sysabi_wordBITS *)p,v,o); }
"#
  (code.replace "BITS" bits).replace "SUFFIX" suffix

/-- Instruction selection for the embedded unit. The clone variant of syscall
must transfer directly to a fresh call frame before any compiler spill/reload.
No child returns through the parent's frame. -/
def linuxInstructions (u : LinuxUnit) (arm : Bool) (darwin := false) : String :=
  let arch := if darwin then
    r#"
static _Thread_local uint8_t *sysabi_local;
static inline uint8_t *sysabi_tls(void) { return sysabi_local; }
static inline void sysabi_install(uint8_t *p) { sysabi_local=p; }
uint8_t *sysio_thread(uint8_t *);
static inline uint64_t sysabi_callback(void) { return (uintptr_t)sysio_thread; }
static inline uint64_t sysabi_jit_restorer(void) { return 0; }
"#
    else if arm then
    r#"
static inline uint8_t *sysabi_tls(void) { uint8_t *p; __asm__ volatile("mrs %0,tpidr_el0":"=r"(p)::"memory"); return p; }
static inline void sysabi_install(uint8_t *p) { __asm__ volatile("msr tpidr_el0,%0"::"r"(p):"memory"); }
static inline uint64_t sysabi_raw(uint64_t n,uint64_t a,uint64_t b,uint64_t c,uint64_t d,uint64_t e,uint64_t f) {
  register uint64_t x8 __asm__("x8")=n, x0 __asm__("x0")=a, x1 __asm__("x1")=b,
    x2 __asm__("x2")=c, x3 __asm__("x3")=d, x4 __asm__("x4")=e, x5 __asm__("x5")=f;
  __asm__ volatile("svc #0":"+r"(x0):"r"(x8),"r"(x1),"r"(x2),"r"(x3),"r"(x4),"r"(x5):"memory","cc");
  return x0;
}
static inline uint64_t sysabi_clone(uint64_t n,uint64_t a,uint64_t b,uint64_t t) {
  register uint64_t x8 __asm__("x8")=n, x0 __asm__("x0")=a, x1 __asm__("x1")=b, x3 __asm__("x3")=t;
  __asm__ volatile("svc #0\n cbnz x0,1f\n bl sysio_worker\n brk #0\n1:":"+r"(x0):"r"(x8),"r"(x1),"r"(x3):"memory","cc");
  return x0;
}
static inline uint64_t sysabi_jit_restorer(void) { return 0; }
__asm__(".text\n.globl _start\n_start:\n mov x0,sp\n bl ENTRY\n brk #0");
"#
  else
    r#"
static inline uint8_t *sysabi_tls(void) { uint8_t *p; __asm__ volatile("movq %%fs:0,%0":"=r"(p)::"memory"); return p; }
static inline uint64_t sysabi_raw(uint64_t n,uint64_t a,uint64_t b,uint64_t c,uint64_t d,uint64_t e,uint64_t f) {
  register uint64_t r10 __asm__("r10")=d, r8 __asm__("r8")=e, r9 __asm__("r9")=f;
  __asm__ volatile("syscall":"+a"(n):"D"(a),"S"(b),"d"(c),"r"(r10),"r"(r8),"r"(r9):"rcx","r11","memory","cc");
  return n;
}
static inline void sysabi_install(uint8_t *p) { sysabi_raw(158,0x1002,(uintptr_t)p,0,0,0,0); }
static inline uint64_t sysabi_clone(uint64_t n,uint64_t a,uint64_t b,uint64_t t) {
  register uint64_t r8 __asm__("r8")=t;
  __asm__ volatile("syscall\n test %%rax,%%rax\n jnz 1f\n call sysio_worker\n ud2\n1:":"+a"(n):"D"(a),"S"(b),"r"(r8):"rcx","r11","memory","cc");
  return n;
}
/* The x86-64 kernel returns from a handler through SA_RESTORER only. */
__asm__(".text\n.globl clv_sigreturn\n.hidden clv_sigreturn\nclv_sigreturn:\n mov $15,%rax\n syscall\n ud2");
extern __attribute__((visibility("hidden"))) void clv_sigreturn(void);
static inline uint64_t sysabi_jit_restorer(void) { return (uintptr_t)clv_sigreturn; }
__asm__(".text\n.globl _start\n_start:\n mov %rsp,%rdi\n and $-16,%rsp\n call ENTRY\n ud2");
"#
  let storage := String.join <| u.globals.map fun (sym, bytes, width) =>
    s!"static _Alignas(128) uint{width*8}_t {sym}_words[{bytes/width}];\n" ++
          s!"static inline uint8_t *{sym}(void) \{ return (uint8_t *){sym}_words; }\n"
  storage ++ (arch.replace "ENTRY" u.entry) ++
    atomicInstructions "64" "" ++ atomicInstructions "32" "32" ++
    r#"
static void sysio_jit_signal(uint32_t,uint8_t *,uint8_t *);
static inline uint64_t sysabi_jit_handler(void) { return (uintptr_t)sysio_jit_signal; }
static void sysio_trap_signal(uint32_t,uint8_t *,uint8_t *);
static inline uint64_t sysabi_trap_handler(void) { return (uintptr_t)sysio_trap_signal; }
static inline uint64_t sysabi_addr(uint8_t *p) { return (uintptr_t)p; }
static inline uint8_t *sysabi_ptr(uint64_t p) { return (uint8_t *)p; }
static inline void sysabi_invoke(uint64_t fn,uint64_t ctx,uint64_t lo,uint64_t hi) {
  ((void(*)(void *,uint64_t,uint64_t))fn)((void *)ctx,lo,hi);
}
static inline uint64_t sysabi_dispatch(uint64_t cb,uint64_t fn,uint8_t *frame,uint8_t *s) {
  return ((uint64_t(*)(uint64_t,uint8_t *,uint8_t *))cb)(fn,frame,s);
}
static inline uint64_t sysabi_jit_call4(uint64_t fn,uint64_t a0,uint64_t a1,uint64_t a2,uint64_t a3) {
  return ((uint64_t(*)(uint64_t,uint64_t,uint64_t,uint64_t))fn)(a0,a1,a2,a3);
}
static inline uint64_t sysabi_jit_call_mem(uint64_t fn,uint8_t *mem,uint64_t len,uint64_t a0,uint64_t a1) {
  return ((uint64_t(*)(uint8_t *,uint64_t,uint64_t,uint64_t))fn)(mem,len,a0,a1);
}
static inline void sysabi_clear_cache(uint8_t *p,uint64_t n) {
#if !defined(__APPLE__) && defined(__aarch64__)
  if (n) {
    uint64_t ctr;
    __asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr));
    uint64_t dstep = 4ull << ((ctr >> 16) & 15u);
    uint64_t istep = 4ull << (ctr & 15u);
    uintptr_t start = (uintptr_t)p, end = start + (uintptr_t)n;
    for (uintptr_t a = start & ~(uintptr_t)(dstep - 1u); a < end; a += dstep)
      __asm__ volatile("dc cvau, %0" :: "r"(a) : "memory");
    __asm__ volatile("dsb ish" ::: "memory");
    for (uintptr_t a = start & ~(uintptr_t)(istep - 1u); a < end; a += istep)
      __asm__ volatile("ic ivau, %0" :: "r"(a) : "memory");
    __asm__ volatile("dsb ish\n isb" ::: "memory");
  }
#else
  (void)p; (void)n;
#endif
}

#define __builtin_sqrt(x) clv_f64(sysio_sqrt(clv_b64(x)))
#define clv_tasks_lock sysio_taskLock
#define clv_tasks_unlock sysio_taskUnlock
#define clv_tasks_signal sysio_signal
#define clv_tasks_wait_key sysio_waitKey
#define clv_tasks_io_key sysio_ioKey
#define clv_tasks_run(s,f) sysio_tasks((s),(uintptr_t)(f))
#define clv_par_for(n,c,f) sysio_parallel((n),(uintptr_t)(c),(uintptr_t)(f))
#define clv_halloc sysio_alloc
#define clv_hfree sysio_free
#define clv_hrealloc sysio_resize
#define clv_arena_enter sysio_enter
#define clv_arena_exit sysio_leave
/* Reserve the word between the arena counter and stat scratch for
   measured stack erasure. The raw Linux ABI has no ELF TLS block. */
#define CLV_SCRUB_SLOT ((uintptr_t *)(sysabi_tls()+368))
#define clv_stack_limit() clv_ld64(sysabi_tls()+32)
#define CLV_STACK_LOW(limit) ((uintptr_t)__builtin_frame_address(0)<(limit))
"#

end Clever.SystemIO
