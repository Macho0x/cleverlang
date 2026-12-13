import Clever.Backend.LLVM.Base

/-! Apple Silicon entry and ABI details. The checked Darwin unit owns
process initialization, thread state and all libSystem operation choices. -/
namespace Clever.Backend.LLVM.Darwin
open Flow

def triple := "arm64-apple-macos15.0"

def entry := r#"define i32 @main(i32 %argc, ptr %argv, ptr %env) {
  %n = zext i32 %argc to i64
  %v = ptrtoint ptr %argv to i64
  %e = ptrtoint ptr %env to i64
  %result = call i64 @clever_entry(i64 %n, i64 %v, i64 %e)
  %status = trunc i64 %result to i32
  ret i32 %status
}"#

/-- Only the embedded system module may resolve these symbols. Darwin
arm64 passes variadic arguments on the stack, including the mode argument
of openat and the argument after fcntl's command. -/
def systemImport (im : Import) : Option Import := do
  guard (im.name.startsWith "sysabi_darwin_")
  let name := (im.name.drop "sysabi_darwin_".length).toString
  let fixed := if ["openat","fcntl"].contains name then some (im.params.length - 1) else none
  return { im with name, fixed }

end Clever.Backend.LLVM.Darwin
