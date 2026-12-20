// BaseIO UInt32 uses an unboxed return in Lean 4.34.
#if defined(__aarch64__) && __has_include("../.lake/natir/backend.s") && __has_include("../.lake/natir/run.s")
#include <lean/lean.h>
extern uint32_t nat_run(const char *, size_t, char **, uint32_t, uint32_t);

uint32_t clever_nat_run(b_lean_obj_arg ir, b_lean_obj_arg args, uint32_t repeat, uint32_t rows) {
    size_t n = lean_array_size(args);
    char **argv = __builtin_malloc(n * sizeof(char *));
    if (!argv) return 2;
    for (size_t i = 0; i < n; i++)
        argv[i] = (char *)lean_string_cstr(lean_array_get_core(args, i));
    uint32_t status = nat_run(lean_string_cstr(ir), n, argv, repeat, rows);
    __builtin_free(argv);
    return status;
}
#else
// A bootstrap compiler can generate its own JIT backend.
unsigned clever_nat_run(void *ir, void *args, unsigned repeat, unsigned rows) { return 256; }
#endif
