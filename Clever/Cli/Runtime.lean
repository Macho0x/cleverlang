import Clever.Driver
/-!
# Clever.Cli.Runtime — `clever runtime`

    clever runtime DIR     write this compiler's C runtime and standard library into DIR,
                           print DIR

The C a build emits links against the runtime files (`clever cuda` output against
`clever_cuda.c`, `par for` and tasks against `clever_rt.c`, ...), and a program that writes
`import std.*` needs package `std` (`DIR/std`, for `[deps]` of its `clever.toml`). Both are
embedded in the compiler, so a project outside this repository gets exactly the versions its
compiler was built with:

    RT := $(shell $(CLEVER) runtime build/clever-runtime)
    cc -O3 -I$(RT) out.c $(RT)/clever_cuda.c -lcuda -lnvrtc -lm -lpthread

Lake does not track `include_str`: after editing a runtime or `lib/std` file, edit this
comment too (rev 78) so the binary is rebuilt with it.

-/

namespace Clever.Cli.Runtime

def usage : List String := ["clever runtime DIR    (the C runtime and package std, for builds outside this repository)"]

/-- `(file name, contents)` of every runtime file. -/
def files : List (String × String) := [
  ("clever_rt.h", include_str "../../runtime/clever_rt.h"),
  ("clever_rt.c", include_str "../../runtime/clever_rt.c"),
  ("clever_arena.h", Backend.C.arenaRuntime),
  ("clever_heap.h", include_str "../../runtime/clever_heap.h"),
  ("clever_heap_host.h", include_str "../../runtime/clever_heap_host.h"),
  ("clever_sys.c", include_str "../../runtime/clever_sys.c"),
  ("clever_io.c", include_str "../../runtime/clever_io.c"),
  ("clever_uring.c", include_str "../../runtime/clever_uring.c"),
  ("clever_prof.h", include_str "../../runtime/clever_prof.h"),
  ("clever_prof.c", include_str "../../runtime/clever_prof.c"),
  ("clever_cuda.h", include_str "../../runtime/clever_cuda.h"),
  ("clever_cuda.c", include_str "../../runtime/clever_cuda.c"),
  ("clever_metal.h", include_str "../../runtime/clever_metal.h"),
  ("clever_metal.m", include_str "../../runtime/clever_metal.m"),
  ("clever_rt.mjs", include_str "../../runtime/clever_rt.mjs")]

/-- `(relative path, contents)` of package `std` (`lib/std`, directory modules under `src/`). -/
def stdFiles : List (String × String) :=
  ((SystemIO.linuxSources ++ SystemIO.darwinSources).filterMap fun (name, src) =>
    if SystemIO.sources.any (·.1 == name) then none else some ("src/sys/cleverlibc/" ++ name, src)) ++
  (SystemIO.sources.map fun entry => ("src/sys/" ++ entry.1, entry.2)) ++ [
  ("src/sys/cleverlibc/guard.clvr", include_str "../../lib/std/src/sys/cleverlibc/guard.clvr"),
  ("src/sys/cleverlibc/scan.clvr", include_str "../../lib/std/src/sys/cleverlibc/scan.clvr"),
  ("src/sys/clever.toml", include_str "../../lib/std/src/sys/clever.toml"),
  ("clever.toml", include_str "../../lib/std/clever.toml"),
  ("src/algebra.clvr", include_str "../../lib/std/src/algebra.clvr"),
  ("src/std.clvr", include_str "../../lib/std/src/std.clvr"),
  ("src/async/async.clvr", include_str "../../lib/std/src/async/async.clvr"),
  ("src/base64/base64.clvr", include_str "../../lib/std/src/base64/base64.clvr"),
  ("src/collections/collections.clvr", include_str "../../lib/std/src/collections/collections.clvr"),
  ("src/collections/hashmap.clvr", include_str "../../lib/std/src/collections/hashmap.clvr"),
  ("src/hash/hash.clvr", include_str "../../lib/std/src/hash/hash.clvr"),
  ("src/io/io.clvr", include_str "../../lib/std/src/io/io.clvr"),
  ("src/io/scan.clvr", include_str "../../lib/std/src/io/scan.clvr"),
  ("src/json/json.clvr", include_str "../../lib/std/src/json/json.clvr"),
  ("src/log/log.clvr", include_str "../../lib/std/src/log/log.clvr"),
  ("src/math/bignum.clvr", include_str "../../lib/std/src/math/bignum.clvr"),
  ("src/math/floattext.clvr", include_str "../../lib/std/src/math/floattext.clvr"),
  ("src/math/math.clvr", include_str "../../lib/std/src/math/math.clvr"),
  ("src/mem/dma.clvr", include_str "../../lib/std/src/mem/dma.clvr"),
  ("src/mem/unsafe_buf.clvr", include_str "../../lib/std/src/mem/unsafe_buf.clvr"),
  ("src/path/path.clvr", include_str "../../lib/std/src/path/path.clvr"),
  ("src/regex/regex.clvr", include_str "../../lib/std/src/regex/regex.clvr"),
  ("src/strings/strings.clvr", include_str "../../lib/std/src/strings/strings.clvr"),
  ("src/time/time.clvr", include_str "../../lib/std/src/time/time.clvr")]

def run (dir : String) : IO UInt32 := do
  try
    IO.FS.createDirAll (System.FilePath.mk dir / "std")
    let sys ← IO.ofExcept (Driver.systemC Core.Platform.host true)
    for (name, text) in [("clever_sys.inc", sys)] ++ files ++ stdFiles.map fun (n, t) => ("std/" ++ n, t) do
      let path := System.FilePath.mk dir / name
      if let some p := path.parent then IO.FS.createDirAll p
      -- unchanged files keep their time stamps, so builds that depend on them stay fresh
      let old ← if ← path.pathExists then IO.FS.readFile path else pure ""
      if old != text then IO.FS.writeFile path text
    IO.println (← IO.FS.realPath dir)
    return 0
  catch e =>
    IO.eprintln s!"clever runtime: cannot write {dir}: {e}"
    return 2

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | ["runtime", dir] => some (run dir)
  | _ => none

end Clever.Cli.Runtime
