import Clever.Driver
import Clever.Backend.Cuda
import Clever.Proof.Prove

/-!
# Clever.Cli.Cuda — `clever cuda`

    clever cuda F [-o out.c] [--no-opt] [--use-proofs M] [--tv=MODE]   host C with embedded CUDA launch stubs
    clever cuda F --cu [-o out.cu] [--no-opt] [--use-proofs M] [--tv=MODE]  pure CUDA C++ kernels

`--tv=off|on|strict` (default `$CLEVER_TV`, else `on`; SPEC-v3 §6.12) is the translation
validator's mode for the host module and every kernel module, as for `clever c`: `strict`
makes a function the validator rejects a compile error. (`log`, which prints each rejection,
is `clever c`'s: `clever cuda` refuses it.)

The C output replaces every `par(gpu) for` with a call to its CUDA launch stub and appends
the stubs embedding NVRTC-ready CUDA C++ kernel sources. Link with:

    cc -O3 out.c runtime/clever_cuda.c runtime/clever_rt.c -lcuda -lnvrtc -lm -lpthread

A program without `par(gpu) for` produces byte-for-byte identical C to `clever c`.
With `--cu`, emits pure CUDA C++ source for all `par(gpu) for` loops and standalone
`kernel fun` declarations in `F`.
-/

namespace Clever.Cli.Cuda

def usage : List String :=
  ["clever cuda F [-o out.c] [--cu | --exe [--platform linux-x86_64]] [--no-opt] [--use-proofs M] [--tv=off|on|strict]"]

structure Opts where
  out : Option String := none
  cu : Bool := false
  /-- `--exe`: a whole program of `main(io: Io)`, its I/O runtime and process entry included. -/
  exe : Bool := false
  /-- `--platform P` (with `--exe`): the machine that compiles the C (its system layer). -/
  platform : Option String := none
  optimize : Bool := true
  useProofs : Option String := none
  tv : Option String := none

def parse : List String → List String → Opts → List String × Opts
  | "-o" :: p :: rest, pos, o => parse rest pos { o with out := some p }
  | "--cu" :: rest, pos, o => parse rest pos { o with cu := true }
  | "--exe" :: rest, pos, o => parse rest pos { o with exe := true }
  | "--platform" :: p :: rest, pos, o => parse rest pos { o with platform := some p }
  | "--no-opt" :: rest, pos, o => parse rest pos { o with optimize := false }
  | "--use-proofs" :: m :: rest, pos, o => parse rest pos { o with useProofs := some m }
  | a :: rest, pos, o =>
    if a.startsWith "--tv=" then parse rest pos { o with tv := some (a.drop 5).toString }
    else parse rest (pos ++ [a]) o
  | [], pos, o => (pos, o)

def run (file : String) (o : Opts) : IO UInt32 := do
  if o.platform.isSome && !o.exe then
    IO.eprintln "clever cuda: --platform goes with --exe"
    return 2
  if o.exe && (o.cu || o.useProofs.isSome) then
    IO.eprintln "clever cuda: --exe does not go with --cu or --use-proofs"
    return 2
  let platform ← match o.platform with
    | none => pure Core.Platform.host
    | some p => match Core.Platform.ofCross? p with
      | some q => pure q
      | none => IO.eprintln s!"clever cuda: unknown --platform {p}"; return 2
  let tv := o.tv.getD ((← IO.getEnv "CLEVER_TV").getD "on")
  if tv == "log" then
    IO.eprintln "clever cuda: --tv=log (CLEVER_TV=log) prints nothing here: use `clever c --tv=log` on the same file"
    return 2
  unless ["off", "on", "strict"].contains tv do
    IO.eprintln s!"clever: --tv={tv}: expected off, on or strict"
    return 2
  let opts : Flow.Optimize.Options := { validate := tv != "off", tvStrict := tv == "strict" }
  let src ← try Driver.loadSource file catch e =>
    IO.eprintln s!"clever: cannot read {file}: {e}"
    return 2
  let proven ← match o.useProofs with
    | none => pure []
    | some m =>
      match Driver.frontend src (gpu := .cuda) with
      | .error e => IO.eprintln (Driver.formatError file e); return 1
      | .ok core =>
        try pure (← Proof.loadProven core m src).1
        catch e => IO.eprintln s!"clever: cannot use {m}: {e}"; return 1
  let r : Except String String :=
    if o.cu then Driver.compileCU src o.optimize proven opts
    else if o.exe then Driver.compileCudaExe src o.optimize opts platform
    else Driver.compileCuda src o.optimize proven opts
  match r with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok text =>
    match o.out with
    | some p => IO.FS.writeFile p text
    | none => IO.print text
    return 0

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "cuda" :: rest =>
    match parse rest [] {} with
    | ([file], o) => some (run file o)
    | _ => none
  | _ => none

end Clever.Cli.Cuda
