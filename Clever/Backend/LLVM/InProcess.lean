/-! `opt` and `llc` inside the compiler's own process, through the C API of libLLVM
(`runtime/clever_llvm_ffi.c`, which loads the library with `dlopen`: nothing links it). -/

namespace Clever.Backend.LLVM.InProcess

/-- Load the library at `path`, once per process: its major version, or 0. -/
@[extern "clever_llvm_load"]
opaque load (path : @& String) : BaseIO UInt32

/-- Parse the textual module `ir`, run `passes` over it (none when empty), and write a
position-independent object file to `out`, at codegen level `level` (0 to 3). The result is
the error, empty on success. Needs `load`. Calls run in parallel. -/
@[extern "clever_llvm_compile"]
opaque compile (ir out triple cpu features passes : @& String) (level : UInt32) : BaseIO String

end Clever.Backend.LLVM.InProcess
