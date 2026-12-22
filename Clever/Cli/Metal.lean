import Clever.Driver
import Clever.Backend.Metal
import Clever.Proof.Prove

/-!
# Clever.Cli.Metal — `clever metal` (SPEC-v1 §10.5)

    clever metal F [-o out.c] [--no-opt] [--use-proofs M]   host C with the launch stubs
    clever metal F --msl-source [-o out.c] ...              the same, kernels compiled at run time
    clever metal F --msl [-o out.metal] [--no-opt]          the MSL of every kernel

The C is the output of `clever c` with every `par(gpu) for` replaced by a call of its
launch stub, followed by the stubs. Each stub embeds its kernel's MSL source and, by
default, the kernel compiled ahead of time (SPEC-v3 §5.3): `clever metal` runs
`xcrun -sdk macosx metal -fno-fast-math -fmetal-math-mode=safe -ffp-contract=off` and
`xcrun -sdk macosx metallib` on every kernel and embeds the `.metallib`, which the runtime
loads with `newLibraryWithData`. Without the Metal toolchain this is an error that names
`--msl-source`, which keeps the source only (`newLibraryWithSource` at the first launch,
with the safe math mode). Build either with the runtime:

    clang -O3 out.c runtime/clever_metal.m -fobjc-arc -framework Metal -framework Foundation

A program without `par(gpu) for` gives exactly the output of `clever c`.

Owner: Metal.
-/

namespace Clever.Cli.Metal

def usage : List String :=
  ["clever metal F [-o out.c] [--msl | --msl-source] [--no-opt] [--use-proofs M] [--emit-reflection FILE]"]

structure Opts where
  out : Option String := none
  reflection : Option String := none
  msl : Bool := false
  /-- Embed the MSL source only; the runtime compiles it at the first launch. -/
  mslSource : Bool := false
  optimize : Bool := true
  useProofs : Option String := none

def parse : List String → List String → Opts → List String × Opts
  | "-o" :: p :: rest, pos, o => parse rest pos { o with out := some p }
  | "--emit-reflection" :: p :: rest, pos, o => parse rest pos { o with reflection := some p }
  | "--msl" :: rest, pos, o => parse rest pos { o with msl := true }
  | "--msl-source" :: rest, pos, o => parse rest pos { o with mslSource := true }
  | "--no-opt" :: rest, pos, o => parse rest pos { o with optimize := false }
  | "--use-proofs" :: m :: rest, pos, o => parse rest pos { o with useProofs := some m }
  | a :: rest, pos, o => parse rest (pos ++ [a]) o
  | [], pos, o => (pos, o)

/-- The flags of the ahead-of-time compile: fast math off on every route (SPEC-v3 §5.7;
all three are accepted by the host's Metal toolchain 27.1, metalfe-32023.921.6). -/
def metalFlags : List String := ["-fno-fast-math", "-fmetal-math-mode=safe", "-ffp-contract=off"]

/-- Compile one kernel's MSL to `.metallib` bytes with the host's Metal toolchain. -/
def aot (name msl : String) : IO ByteArray := do
  let dir ← IO.FS.createTempDir
  try
    let src := dir / s!"{name}.metal"
    let air := dir / s!"{name}.air"
    let lib := dir / s!"{name}.metallib"
    IO.FS.writeFile src msl
    let step (args : List String) : IO Unit := do
      let r ← try IO.Process.output { cmd := "xcrun", args := ("-sdk" :: "macosx" :: args).toArray }
        catch _ => throw (IO.userError "the Metal toolchain (`xcrun metal`) is not available; build with --msl-source to compile the kernels at run time instead")
      unless r.exitCode == 0 do
        throw (IO.userError s!"`xcrun {" ".intercalate args}` failed ({r.exitCode}): {r.stderr.trim}; build with --msl-source to compile the kernels at run time instead")
    step (["metal"] ++ metalFlags ++ ["-c", src.toString, "-o", air.toString])
    step ["metallib", air.toString, "-o", lib.toString]
    let b ← IO.FS.readBinFile lib
    IO.FS.removeDirAll dir
    pure b
  catch e =>
    try IO.FS.removeDirAll dir catch _ => pure ()
    throw e

/-- Write the source and its requested companion manifest from one checked module. -/
def writeShader (file : String) (out reflection : Option String)
    (result : Except String (String × String)) : IO UInt32 := do
  if out.isSome && out == reflection then
    IO.eprintln "shader source and reflection need distinct output paths"
    return 2
  match result with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok (source, manifest) =>
    if let some p := reflection then IO.FS.writeFile p manifest
    if let some p := out then IO.FS.writeFile p source else IO.print source
    return 0

def run (file : String) (o : Opts) : IO UInt32 := do
  let src ← try Driver.loadSource file catch e =>
    IO.eprintln s!"clever: cannot read {file}: {e}"
    return 2
  let proven ← match o.useProofs with
    | none => pure []
    | some m =>
      match Driver.frontend src with
      | .error e => IO.eprintln (Driver.formatError file e); return 1
      | .ok core =>
        try pure (← Proof.loadProven core m src).1
        catch e => IO.eprintln s!"clever: cannot use {m}: {e}"; return 1
  if o.msl then
    return ← writeShader file o.out o.reflection (Driver.compileMSLParts src o.optimize proven o.reflection.isSome)
  if o.reflection.isSome then
    IO.eprintln "clever metal: --emit-reflection requires --msl"
    return 2
  let r : Except String String ← if o.mslSource then pure (Driver.compileMetal src o.optimize proven)
    else match Driver.compileMetalParts src o.optimize proven with
      | .error e => pure (.error e)
      | .ok (c, []) => pure (.ok c)
      | .ok (c, ks) =>
        match ← (ks.mapM fun (kd : Flow.GpuKernel.Kernel × String) => aot kd.1.name kd.2).toBaseIO with
        | .ok libs => pure (.ok (c ++ Backend.Metal.emitStubs ks libs ++ "\n"))
        | .error e =>
          IO.eprintln s!"clever metal: {e}"
          return 1
  match r with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok text =>
    match o.out with
    | some p => IO.FS.writeFile p text
    | none => IO.print text
    return 0

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "metal" :: rest =>
    match parse rest [] {} with
    | ([file], o) => some (run file o)
    | _ => none
  | _ => none

end Clever.Cli.Metal
