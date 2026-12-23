// In-process `opt` + `llc` through the C API of libLLVM, loaded with dlopen: the compiler has no
// link-time dependency on LLVM, and `Clever/Cli/LLVM.lean` runs the tools where there is no library.
// The Lean toolchain ships no system or LLVM headers, so what is used is declared here.
#include <lean/lean.h>

extern void *dlopen(const char *, int);
extern void *dlsym(void *, const char *);
extern char *strstr(const char *, const char *);
#define RTLD_NOW 2

typedef void *Ref;
typedef void (*DiagHandler)(Ref, void *);

#define API(X) \
    X(void, LLVMGetVersion, (unsigned *, unsigned *, unsigned *)) \
    X(Ref, LLVMContextCreate, (void)) \
    X(void, LLVMContextDispose, (Ref)) \
    X(void, LLVMContextSetDiagnosticHandler, (Ref, DiagHandler, void *)) \
    X(char *, LLVMGetDiagInfoDescription, (Ref)) \
    X(int, LLVMGetDiagInfoSeverity, (Ref)) \
    X(Ref, LLVMCreateMemoryBufferWithMemoryRangeCopy, (const char *, size_t, const char *)) \
    X(int, LLVMParseIRInContext, (Ref, Ref, Ref *, char **)) \
    X(void, LLVMDisposeModule, (Ref)) \
    X(void, LLVMDisposeMessage, (char *)) \
    X(int, LLVMGetTargetFromTriple, (const char *, Ref *, char **)) \
    X(Ref, LLVMCreateTargetMachine, (Ref, const char *, const char *, const char *, int, int, int)) \
    X(void, LLVMDisposeTargetMachine, (Ref)) \
    X(Ref, LLVMCreatePassBuilderOptions, (void)) \
    X(void, LLVMDisposePassBuilderOptions, (Ref)) \
    X(Ref, LLVMRunPasses, (Ref, const char *, Ref, Ref)) \
    X(char *, LLVMGetErrorMessage, (Ref)) \
    X(void, LLVMDisposeErrorMessage, (char *)) \
    X(int, LLVMTargetMachineEmitToFile, (Ref, Ref, const char *, int, char **))

#define DECL(r, n, a) static r (*p##n) a;
API(DECL)

// 0: not tried, 1: a thread is loading, 2: loaded, 3: unusable
static int state;
static unsigned major;

static void initTarget(void *lib, const char *arch) {
    static const char *parts[] = { "TargetInfo", "Target", "TargetMC", "AsmPrinter", "AsmParser" };
    for (int i = 0; i < 5; i++) {
        char name[64];
        __builtin_snprintf(name, sizeof name, "LLVMInitialize%s%s", arch, parts[i]);
        void (*init)(void) = (void (*)(void))dlsym(lib, name);
        if (init) init();
    }
}

static int load(const char *path) {
    void *lib = dlopen(path, RTLD_NOW);
    if (!lib) return 0;
#define LOAD(r, n, a) if (!(p##n = (r (*) a)dlsym(lib, #n))) return 0;
    API(LOAD)
    unsigned minor, patch;
    pLLVMGetVersion(&major, &minor, &patch);
    initTarget(lib, "AArch64");
    initTarget(lib, "X86");
    return 1;
}

// The library at `path`, once per process (the first path asked for): its major version, or 0.
uint32_t clever_llvm_load(b_lean_obj_arg path) {
    int expected = 0;
    if (__atomic_compare_exchange_n(&state, &expected, 1, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE))
        __atomic_store_n(&state, load(lean_string_cstr(path)) ? 2 : 3, __ATOMIC_RELEASE);
    while (__atomic_load_n(&state, __ATOMIC_ACQUIRE) == 1) {}
    return state == 2 ? major : 0;
}

struct diag { char text[1024]; };

// The default handler of a context ends the process on an error: keep the text instead.
static void onDiag(Ref info, void *data) {
    struct diag *d = data;
    if (pLLVMGetDiagInfoSeverity(info) != 0) return;  // 0 is LLVMDSError
    char *s = pLLVMGetDiagInfoDescription(info);
    if (!d->text[0]) __builtin_snprintf(d->text, sizeof d->text, "%s", s);
    pLLVMDisposeMessage(s);
}

// Parse the module `ir`, run `passes` over it (none when empty) and write an object file to `out`.
// The result is the error, empty on success. Every call has its own context: calls run in parallel.
lean_obj_res clever_llvm_compile(b_lean_obj_arg ir, b_lean_obj_arg out, b_lean_obj_arg triple,
        b_lean_obj_arg cpu, b_lean_obj_arg features, b_lean_obj_arg passes, uint32_t level) {
    if (__atomic_load_n(&state, __ATOMIC_ACQUIRE) != 2) return lean_mk_string("libLLVM is not loaded");
    struct diag d;
    d.text[0] = 0;
    char *msg = 0;
    Ref ctx = pLLVMContextCreate(), mod = 0, tm = 0, target = 0;
    pLLVMContextSetDiagnosticHandler(ctx, onDiag, &d);
    // (the parser takes ownership of the buffer)
    Ref buf = pLLVMCreateMemoryBufferWithMemoryRangeCopy(lean_string_cstr(ir), lean_string_size(ir) - 1, "module");
    if (pLLVMParseIRInContext(ctx, buf, &mod, &msg)) goto done;
    if (pLLVMGetTargetFromTriple(lean_string_cstr(triple), &target, &msg)) goto done;
    // relocation model 2: PIC; code model 0: default
    tm = pLLVMCreateTargetMachine(target, lean_string_cstr(triple), lean_string_cstr(cpu),
        lean_string_cstr(features), (int)level, 2, 0);
    if (!tm) { __builtin_snprintf(d.text, sizeof d.text, "no target machine for %s", lean_string_cstr(triple)); goto done; }
    if (lean_string_size(passes) > 1) {
        Ref opts = pLLVMCreatePassBuilderOptions();
        Ref err = pLLVMRunPasses(mod, lean_string_cstr(passes), tm, opts);
        pLLVMDisposePassBuilderOptions(opts);
        if (err) {
            char *s = pLLVMGetErrorMessage(err);
            __builtin_snprintf(d.text, sizeof d.text, "%s", s);
            pLLVMDisposeErrorMessage(s);
            goto done;
        }
    }
    pLLVMTargetMachineEmitToFile(tm, mod, lean_string_cstr(out), 1 /* object */, &msg);
done:
    if (msg && !d.text[0]) __builtin_snprintf(d.text, sizeof d.text, "%s", msg);
    if (msg) pLLVMDisposeMessage(msg);
    if (tm) pLLVMDisposeTargetMachine(tm);
    if (mod) pLLVMDisposeModule(mod);
    pLLVMContextDispose(ctx);
    return lean_mk_string(d.text);
}
