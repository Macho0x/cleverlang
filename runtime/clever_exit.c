// Leave a one-shot command without releasing its heap: the operating system takes it back.
#include <lean/lean.h>
extern int fflush(void *);
extern _Noreturn void _exit(int);

// `keep` is what the caller still holds, passed so that it is not released first.
lean_object *clever_fast_exit(uint32_t code, b_lean_obj_arg keep) {
    fflush(0);
    _exit((int)code);
}
