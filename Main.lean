-- What the program runs, module by module. `import Clever` would add the soundness proofs, which
-- no command runs: a change to one of them, or to what they are about, would relink the compiler
-- after minutes of proofs. They are checked by the library target, which `lake build` (without
-- `clever`) builds too (`defaultTargets` in lakefile.toml).
import Clever.Build.FrontCache
import Clever.Backend.NatIR
import Clever.Driver
import Clever.Build.Cache
import Clever.Pkg.Build
import Clever.Cross
import Clever.Toolchain
import Clever.Cli.Opts
import Clever.Cli.LLVM
import Clever.Cli.Trust
import Clever.Cli.Gate
import Clever.Cli.Core
import Clever.Cli.Checks
import Clever.Cli.Measure
import Clever.Cli.Effects
import Clever.Cli.Interop
import Clever.Cli.Pkg
import Clever.Cli.Script
import Clever.Cli.Sim
import Clever.Cli.Kernel
import Clever.Cli.Tools
import Clever.Cli.Vector
import Clever.Cli.Safety
import Clever.Cli.Metal
import Clever.Cli.Cuda
import Clever.Cli.Runtime

/-!
# `clever` CLI

```
clever check F                 parse + elaborate + ownership check; prints `ok`
clever run F fn args...        run `fn` in the interpreter (args: see Driver)
clever run ... --interp=spec   run it in the reference interpreter (default: the fast one,
                               SPEC-v3 §6.11); `check`: the reference's result, after comparing
                               the fast one's with it (outcome, memory, steps, heap, output);
                               `fast-only`: no fallback to the reference. --stats prints
                               instructions, time and ns per instruction on standard error
clever run F --calls CALLS     every `fn args...` line of CALLS, the program compiled once; per
                               call a header `>>> CODE NOUT NERR` then the lines `clever run F fn
                               args...` prints on stdout and stderr (CODE: its exit code)
clever run F fn args... --target c|wasm|js [--no-opt]
                               interpret the Flow that target's backend prints instead
                               (`js`: the module legalized for `w32`, SPEC-v3 §11.1)
clever c F [-o out.c]          emit C (stdout if no -o)
clever c F --exe -o prog       a native executable of main(io: Io), by direct LLVM and
                               `cleverlibc` (no C compiler, no C runtime): opt, llc and the
                               system's linker. --keep-ll keeps the IR as prog.ll
clever c F --exe --via-c -o prog [--keep-c]
                               the same through C and $CC (also --backend c): the C goes to a
                               temporary directory removed after $CC runs; --keep-c (and -g)
                               keep it as prog.c, with the parallel runtime in prog.rt/. Taken
                               by itself for what only it has: --link, --asan, -g, --keep-c,
                               --split-units, --caps=host, --trap=return, --heap=host, --dit,
                               --check-elisions, --count-checks, --trust-report, a program with
                               foreign functions or an `@sandbox(..)` policy, a machine without
                               LLVM. With --llvm (--backend llvm) those are errors
clever c F --count-checks      the counting build (SPEC-v2 §7.3): a 64-bit counter before every
                               guard and at every function entry, written at exit to
                               clever-counts.json (or $CLEVER_COUNTS); never for timing
clever c F --check-stack       the abstract stack costs (SPEC-v3 §2.5): per check point (export,
                               `main`, recursive function) its frame and chain in bytes and the
                               deepest chain; exit 1 if an export's chain exceeds
                               `@limits(stack = ..)`. Emits no C
clever wasm F -o out.wasm      emit a wasm binary (-o required) by the LLVM route: wasm32 C
                               (`wasm-c`) linked with clang (`CLEVER_CC`, else the first clang
                               found with the wasm32 target); `CLEVER_WASM_CFLAGS` replaces the
                               default `-O3`. `--via-c` names this route explicitly.
                               `--wasm-features=modern` lets clang use 128-bit SIMD, bulk memory,
                               sign extension and saturating conversions (default `mvp`)
clever wasm F -o out.wasm --direct
                               Clever's own Wasm 2.0 emitter (Backend/WasmDirect.lean): no clang,
                               no LLVM, no wasm-opt; the same exports, imports and ABI. Proved in
                               Backend/WasmSound.lean (`emitWasm_sound`); CLEVER_WASM_DIRECT_REPORT=1
                               lists the functions in the proven fragment
clever wasm-c F [-o out.c]     emit the freestanding wasm32 C of the LLVM route
clever lean F [-o Model.lean] [--calls CALLS]
                               emit the Lean model (namespace = output file stem, or Model);
                               with --calls, append an `#eval` per line `fn args...` of CALLS
                               that prints `>>> fn args...` and the call's `clever run` output
clever js F [-o out.mjs]       emit an ES module (SPEC-v3 §11.2)
clever spirv F -o out.spv      emit a native SPIR-V 1.5 shader module for Vulkan
clever wgsl F [-o out.wgsl]    emit WebGPU WGSL shaders (SPEC-v3 §5.8)
clever ast F | core F | flow F [--target T]   debug dumps (Repr)
clever expand F                the program's source: for a file of a package (SPEC-v3 §8.1), the
                               entry file and every other file of its build after a marker line
clever expand --derive F       the impls `@derive(...)` generates for F's types, as Clever (§3.6)
```
`c`, `wasm`, `wasm-c`, `js` and `flow` run `Flow.Optimize` unless `--no-opt` is given;
`--no-opt` restores the unoptimized lowering. `--opt-off P1,P2,...` turns off optimizer phases
(`inline`, `fold`, `facts`, `linear`, `decide`, `promote`, `expand`, `sched`; SPEC-v2 §7.2): it can keep
checks a phase would have removed, never drop one. `run` (the reference interpreter) and `lean` never
optimize; `run --target c|wasm` interprets the optimized Flow of that target, as a check.
Exit codes: 0 success; 1 compile error; 2 usage / IO error (including a failing clang);
3 `run` trapped
(the trap line is still printed on stdout).
-/

open Clever
open Clever.Cli (Opts parseOpts tvModes)

def usage : String :=
"usage:
  clever check F
  clever run F fn args... [--target c|wasm|js [--no-opt]] [--interp=fast|spec] [--stats]
  clever run F --calls CALLS [--target c|wasm|js [--no-opt]] [--interp=fast|spec]
  clever c F [-o out.c] [--no-opt] [--opt-off P1,P2,...] [--count-checks] [--freestanding]
  clever c F --check-stack                      the stack cost of every export and recursive function; exit 1 above @limits(stack = ..)
  clever wasm F -o out.wasm [--no-opt] [--opt-off P1,P2,...] [--via-c | --direct]
    wasm (C route), build --target wasm: [--wasm-features=mvp|modern]  modern: SIMD, bulk memory, sign extension, saturating conversions
  clever wasm-c F [-o out.c] [--no-opt]
    c, wasm, wasm-c: [--caps=host] [--trap=return] [--heap=host (wasm)]
    c, wasm, wasm-c: [--no-zeroize-secrets]  keep the stack of secret computations (erased by default, SPEC-v1 §9.7)
    c: [--dit]  exports that handle Secret<..> data run with the ARMv8.4 DIT bit set
    c, check: [--cache | --no-cache]  the content-hash cache, on when $CLEVER_CACHE is set (SPEC-v3 §6.5)
  clever c F --natir | --backend natir [--exe -o prog [--keep-natir] [--platform darwin-arm64|linux-arm64|linux-x86_64]]
  clever c F --exe -o prog [--dev|--release] [--cgu N] [--keep-ll]
      a native executable of main(io: Io), by direct LLVM and cleverlibc (the default; needs LLVM's opt and llc)
      --cpu x86-64-v2|x86-64-v3|x86-64-v4  an x86-64 program that needs a CPU of that level (v3: AVX2, BMI2); default x86-64
  clever c F --exe --via-c | --backend c -o prog [--link host.c ...] [--keep-c] [--asan] [-g]
      the same through C and $CC. Also taken, without --via-c, for an option LLVM does not have (--link, --asan, -g,
      --keep-c, --split-units, --caps=host, --trap=return, --heap=host, --dit, --check-elisions, --count-checks,
      --trust-report), a program with foreign functions or an @sandbox(..) policy, or without LLVM installed;
      with --llvm | --backend llvm these are errors
      --keep-c keeps the C source as prog.c (removed by default; -g keeps it)
  clever c F --exe --platform linux-arm64|linux-x86_64|darwin-arm64 -o prog      an executable for another machine
  clever c F --exe --sandbox [--print-sandbox]      the kernel denies what main's reachable capabilities do not grant (Seatbelt / Landlock+seccomp)
  clever c F --exe --via-c --cleverlibc [--platform P] [--keep-c] -o prog      through C, with cleverlibc for a runtime
  clever c F --backend llvm [-o module.ll]          emit LLVM IR, not C (--llvm is equivalent)
    c, wasm, wasm-c, js: [-g]  debug information for the .clvr lines, unoptimized (docs/guides/DEBUGGING.md)
  clever run --jit|--natir|--clang F [--calls FILE] [--jit-bench N] [-- ARGS]
  clever run F main [--clock T] [--seed S]       main(io: Io) on this process's input
      [--root DIR] [--net FILE] [-- ARGS...]       its file system, network oracle, arguments
      [--env NAME=VALUE ...]                       its environment (nothing else is visible)
  clever lean F [-o Model.lean] [--calls CALLS]
  clever js F [-o out.mjs] [--no-opt] [--opt-off P1,P2,...]
  clever spirv F -o out.spv [--emit-reflection FILE]
  clever wgsl F [-o out.wgsl] [--emit-reflection FILE] [--no-opt] [--use-proofs M]
  clever ast F | clever core F | clever flow F [--target c|wasm|w32|interp] [--no-opt]
  clever expand [--derive] F
    --opt-off phases: switch, inline, fold, facts, linear, decide, promote, shadow, expand, sched (SPEC-v2 §7.2)"

def readSource (file : String) : IO (Option String) := do
  try
    return some (← Driver.loadSource file)
  catch e =>
    IO.eprintln s!"clever: cannot read {file}: {e}"
    return none

def writeText (out : Option String) (s : String) : IO UInt32 := do
  match out with
  | some p => IO.FS.writeFile p s
  | none => IO.print s
  return 0

def reportError (file : String) (e : String) : IO UInt32 := do
  IO.eprintln (Driver.formatError file (← Driver.withImportHelp e))
  return 1

/-- Module name for the Lean model: the output file's stem, default `Model`. -/
def leanModuleName (out : Option String) : String :=
  match out with
  | some p => (System.FilePath.mk p).fileStem.getD "Model"
  | none => "Model"

def withSource (file : String) (k : String → IO UInt32) : IO UInt32 := do
  match ← readSource file with
  | none => return 2
  | some src => k src

/-- Emit text produced by a compile function, or report its error. -/
def emitWith (file : String) (out : Option String) (k : String → Except String String) :
    IO UInt32 :=
  withSource file fun src => do
    match k src with
    | .ok s => writeText out s
    | .error e => reportError file e

/-- The `ensures` clauses a `--use-proofs` manifest proves for this source: entries with
`status: proven` whose key matches the code being compiled, and the kernel's verdicts
(`ensures` and loop invariants) when the manifest was written for exactly this source
(`Proof.accepted`). `verify` (`--verify`): first prove everything again, without the cache,
and fail on any difference (`Proof.verifyManifest`). -/
def provenOf (file : String) (src : String) (manifest : Option String) (verify : Bool := false) :
    IO (Except String (List (String × Nat × String))) := do
  match manifest with
  | none => pure (.ok [])
  | some m =>
    match Driver.frontend src with
    | .error e => pure (.error (Driver.formatError file e))
    | .ok core =>
      try
        if verify then
          if let some why ← Proof.verifyManifest file src core m then
            return .error s!"clever: --verify: {why}"
        pure (.ok (← Proof.loadProven core m src).1)
      catch e => pure (.error s!"clever: cannot use {m}: {e}")

/-- `emitWith` for the commands that accept `--use-proofs`. -/
def emitProven (file : String) (out manifest : Option String) (verify : Bool)
    (k : String → List (String × Nat × String) → Except String String) : IO UInt32 :=
  withSource file fun src => do
    match ← provenOf file src manifest verify with
    | .error e => IO.eprintln e; return 1
    | .ok proven =>
      match k src proven with
      | .ok s => writeText out s
      | .error e => reportError file e

/-- `_exit` once the output is flushed, leaving the heap for the system to take back.
`keep` stays unreleased. -/
@[extern "clever_fast_exit"]
opaque fastExit {α : Type} (code : UInt32) (keep : @& α) : BaseIO Unit

/-- End a one-shot command without releasing `keep` (`CLEVER_CLEAN_EXIT=1` releases, for leak
and address checkers). -/
def finish {α : Type} (code : UInt32) (keep : α) : IO UInt32 := do
  if (← IO.getEnv "CLEVER_CLEAN_EXIT") != some "1" then fastExit code keep
  return code

def cmdCheck (file : String) (cache? : Option System.FilePath := none) : IO UInt32 :=
  withSource file fun src => do
    -- the content-hash cache (`$CLEVER_CACHE`, `Build.Cache`): this exact source checked before
    if let some d := cache? then
      if let some (line, ws) ← Build.Cache.checkHit? d file src then
        for w in ws do IO.eprintln w
        IO.println line
        return 0
    -- one thread unless `CLEVER_CHECK_JOBS` says more: the passes share the whole program, and
    -- tasks cost more CPU in atomic reference counts and waking than they save in time
    Par.widthRef.set (((← IO.getEnv "CLEVER_CHECK_JOBS").bind (·.toNat?)).getD 1)
    -- under `--cache` / `$CLEVER_CACHE`, a package's unchanged files and functions are not
    -- parsed and elaborated again
    let front ← match cache? with
      | some d =>
        Build.FrontCache.load d (← Pkg.Build.compilerId (← Pkg.Build.cacheRoot)) Core.Platform.host src
      | none => pure {}
    match Driver.checkSource src front.parsed front.snap front.snapPath.isSome with
    | .ok (core, snap) =>
      front.keep snap
      let shaders := if core.shaders.funcs.isEmpty then "" else s!", {core.shaders.funcs.length} shader functions"
      let ws := Driver.frontWarnings file src core
      for w in ws do IO.eprintln w
      let line := s!"ok: {core.funcs.length} functions, {core.laws.length} laws{shaders}"
      IO.println line
      if let some d := cache? then Build.Cache.checkStore d file src line ws
      finish 0 core
    | .error e => reportError file e

/-- `clever c F --check-stack` (SPEC-v3 §2.5): exit 0 when every export's chain is within the
stack limit (or there is none), 1 when one exceeds it or on a compile error. -/
def cmdCheckStack (file : String) : IO UInt32 :=
  withSource file fun src => do
    match Driver.stackReport src with
    | .ok (lines, ok) =>
      for l in lines do IO.println l
      return if ok then 0 else 1
    | .error e => reportError file e

/-- Everything on standard input. -/
partial def readStdin : IO ByteArray := do
  let h ← IO.getStdin
  let rec go (acc : ByteArray) : IO ByteArray := do
    let b ← h.read 65536
    if b.isEmpty then pure acc else go (acc ++ b)
  go .empty

/-- `clever run F fn args...`. `core?` is the program when the caller has checked it already, for
this machine: it is used when the target answers `targetOs()` the same way. -/
def cmdRunSrc (file src fnName : String) (args : List String) (target : Option String)
    (optimize : Bool) (manifest : Option String := none)
    (opts : Flow.Optimize.Options := {}) (engine : Flow.InterpFast.Engine := .fast)
    (stats : Bool := false) (core? : Option Core.Program := none) : IO UInt32 := do
  let t ← match target with
    | none => pure Flow.Target.interp
    | some s => match Flow.Target.ofString? (if s == "js" then "w32" else s) with
      | some t => pure t
      | none => IO.eprintln s!"clever run: unknown target {s}"; return 2
  let proven ← match ← provenOf file src manifest with
    | .ok p => pure p
    | .error e => IO.eprintln e; return 1
  let host := Core.Platform.host
  let pf := Driver.platformOf t
  let prepared := match core? with
    | some core =>
      if pf.os == host.os && pf.arch == host.arch then
        Driver.prepareRunCore core fnName args t optimize proven opts
      else Driver.prepareRun src fnName args t optimize proven opts
    | none => Driver.prepareRun src fnName args t optimize proven opts
  let res ← match prepared with
    | .error e => pure (.error e)
    | .ok (core, m, vals) =>
      if !stats then pure (Driver.runPrepared engine core m fnName vals) else do
      let t0 ← IO.monoNanosNow
      -- `t0 - t0` keeps the run after the first clock reading
      let r := Driver.runPrepared engine core m fnName (vals.take (vals.length + (t0 - t0)))
      match r with
      | .error e => pure (.error e)
      | .ok r =>
        let t1 ← IO.monoNanosNow
        let ns := t1 - t0
        let per := if r.steps == 0 then 0 else ns * 100 / r.steps
        IO.eprintln s!"stats: engine {engine.name}, \
          {r.steps} instructions, {ns / 1000} us, {per / 100}.{toString (per % 100 + 100) |>.drop 1} ns/instruction"
        pure (.ok r)
  match res with
  | .ok r =>
    IO.println r.render
    return (if r.outcome matches .ok _ then 0 else 3)
  | .error e => reportError file e

def cmdRun (file fnName : String) (args : List String) (target : Option String)
    (optimize : Bool) (manifest : Option String := none)
    (opts : Flow.Optimize.Options := {}) (engine : Flow.InterpFast.Engine := .fast)
    (stats : Bool := false) : IO UInt32 :=
  withSource file fun src =>
    cmdRunSrc file src fnName args target optimize manifest opts engine stats

/-- `clever run F main`: `main(io: Io)` (SPEC-v3 §4.5; `[--clock T] [--seed S] [--root DIR]
[--net FILE] [-- ARGS]`) runs with the world in the reference interpreter (`Driver.runWorld`); a
`main` without capabilities is an ordinary function. The front end runs once, to tell which. -/
def cmdRunMain (file : String) (o : Opts) (opts : Flow.Optimize.Options)
    (engine : Flow.InterpFast.Engine) : IO UInt32 :=
  withSource file fun src => do
    match Driver.frontend src with
    | .error e => reportError file e
    | .ok core =>
      if (core.findFunc? "clever_main").isNone then
        return ← cmdRunSrc file src "main" [] o.target o.optimizes o.useProofs opts engine o.stats (some core)
      match ← Driver.runWorld core o.clock o.seed engine o.root o.net o.progArgs o.env with
      | .ok code => return code
      | .error e => reportError file e

/-- `clever run F --calls CALLS [--target T]`: every call of CALLS (one `fn args...` per
line; blank lines skipped) against the program elaborated and lowered once (`Driver.runCall`).
For each call it prints a header `>>> CODE NOUT NERR MS` and then NOUT lines of standard output
and NERR lines of standard error: exactly what `clever run F fn args...` prints on each stream,
with CODE its exit code (0 returned, 3 trapped, 1 compile or argument error) and MS the call's
time in milliseconds (so a test runner can keep a per-call time limit). Exits 0 when every call
was answered (traps included). -/
def cmdRunCalls (file callsFile : String) (target : Option String) (optimize : Bool)
    (manifest : Option String := none) (opts : Flow.Optimize.Options := {})
    (engine : Flow.InterpFast.Engine := .fast) : IO UInt32 :=
  withSource file fun src => do
    let some text ← readSource callsFile | return 2
    let calls := (text.splitOn "\n").filterMap fun line =>
      match (line.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "") with
      | [] => none
      | fn :: args => some (fn, args)
    let t ← match target with
      | none => pure Flow.Target.interp
      | some s => match Flow.Target.ofString? (if s == "js" then "w32" else s) with
        | some t => pure t
        | none => IO.eprintln s!"clever run: unknown target {s}"; return 2
    let proven ← match ← provenOf file src manifest with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 1
    let lines (s : String) : List String := if s.isEmpty then [] else s.splitOn "\n"
    let stdout ← IO.getStdout
    let emit (code : Nat) (out err : List String) (ms : Nat) : IO Unit := do
      stdout.putStrLn s!">>> {code} {out.length} {err.length} {ms}"
      for l in out ++ err do stdout.putStrLn l
      stdout.flush
    let t0 ← IO.monoMsNow
    let prepared := do
      let core ← Driver.frontend src (platform := Driver.platformOf t)
      pure (core, Driver.toFlow core t optimize proven opts)
    match prepared with
    | .error e =>
      -- the program itself does not compile: every call reports it, as `run` would
      let ms := (← IO.monoMsNow) - t0
      for _ in calls do emit 1 [] (lines (Driver.formatError file e)) ms
    | .ok (core, m) =>
      -- the lowering is shared: its time is charged to the first call, as in `run`
      let mut start := t0
      for (fn, args) in calls do
        let r := Driver.runCall core m fn args engine
        match r with
        | .ok r =>
          let now ← IO.monoMsNow
          emit (if r.outcome matches .ok _ then 0 else 3) (lines r.render) [] (now - start)
        | .error e =>
          let now ← IO.monoMsNow
          emit 1 [] (lines (Driver.formatError file e)) (now - start)
        start ← IO.monoMsNow
    return 0

/-- Does `cc --print-targets` list wasm32? -/
def hasWasm32 (cc : String) : IO Bool := do
  try
    let o ← IO.Process.output { cmd := cc, args := #["--print-targets"] }
    return o.exitCode == 0 && (o.stdout.splitOn "wasm32").length > 1
  catch _ => return false

/-- clang for the LLVM wasm route: `CLEVER_CC` if set, else the first candidate whose
`--print-targets` lists wasm32 (Homebrew's LLVM first, which ships wasm-ld). -/
def findWasmCC : IO (Option String) := do
  if let some cc ← IO.getEnv "CLEVER_CC" then
    if cc != "" then return some cc
  for cc in ["/opt/homebrew/opt/llvm/bin/clang", "/usr/local/opt/llvm/bin/clang", "clang"] do
    if ← hasWasm32 cc then return some cc
  return none

/-- `clever wasm --direct`: the direct Wasm 2.0 emitter (`Driver.compileWasmDirect`).
`CLEVER_WASM_DIRECT_PASSES=0` skips its stackification, coalescing and peephole passes. -/
def cmdWasmDirect (file : String) (out : Option String) (optimize : Bool)
    (manifest : Option String := none) (opts : Flow.Optimize.Options := {})
    (noabort verify : Bool := false) : IO UInt32 :=
  withSource file fun src => do
    let some p := out
      | IO.eprintln "clever wasm: -o out.wasm is required"; return 2
    let proven ← match ← provenOf file src manifest verify with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 1
    let passes := (← IO.getEnv "CLEVER_WASM_DIRECT_PASSES") != some "0"
    let flow := ((← IO.getEnv "CLEVER_WASM_DIRECT_FLOW").filter (· != "")).getD "hybrid"
    let simd := (← IO.getEnv "CLEVER_WASM_DIRECT_SIMD") != some "0"
    if (← IO.getEnv "CLEVER_WASM_DIRECT_REPORT") == some "1" then
      match Driver.compileWasmDirectReport src optimize proven opts passes flow simd noabort with
      | .ok (bytes, inFrag, total) =>
        IO.FS.writeBinFile p bytes
        IO.eprintln s!"wasm-direct: {inFrag.length} of {total} functions in the proven fragment (emitWasm_sound): {", ".intercalate inFrag}"
        return 0
      | .error e => reportError file e
    else
    match Driver.compileWasmDirect src optimize proven opts passes flow simd noabort with
    | .ok bytes => IO.FS.writeBinFile p bytes; return 0
    | .error e => reportError file e

/-- `clever wasm` (the default route, also `--via-c`): wasm32 C (`Driver.compileWasmC`)
written to a temporary file and linked by clang with `Driver.wasmCFlags`. -/
def cmdWasmViaC (file : String) (out : Option String) (optimize : Bool)
    (manifest : Option String := none) (opts : Flow.Optimize.Options := {})
    (host : Backend.C.HostOpts := {}) (noabort verify : Bool := false) : IO UInt32 :=
  withSource file fun src => do
    let some p := out
      | IO.eprintln "clever wasm: -o out.wasm is required"; return 2
    let proven ← match ← provenOf file src manifest verify with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 1
    match Driver.compileWasmC src optimize proven opts host noabort with
    | .error e => reportError file e
    | .ok csrc =>
      let some cc ← findWasmCC
        | IO.eprintln "clever wasm: no clang with the wasm32 target found; set CLEVER_CC"
          return 2
      let opt := match ← IO.getEnv "CLEVER_WASM_CFLAGS" with
        | some s => (s.splitOn " ").filter (· != "")
        | none => if host.debugFile.isSome then ["-g", "-O1", "-w"] else Driver.wasmCOptFlags
      let (h, tmp) ← IO.FS.createTempFile
      try
        h.putStr csrc
        h.flush
        let args := Driver.wasmCFlags ++ (← Driver.wasmFeatureFlags) ++ Driver.wasmCExtraFlags csrc ++ opt ++
          ["-x", "c", tmp.toString, "-o", p]
        let r ← IO.Process.output { cmd := cc, args := args.toArray }
        unless r.stderr.isEmpty do IO.eprint r.stderr
        if r.exitCode != 0 then
          IO.eprintln s!"clever wasm: {cc} failed (exit {r.exitCode})"
          return 2
        return 0
      catch e =>
        IO.eprintln s!"clever wasm: cannot run {cc}: {e}"
        return 2
      finally
        try IO.FS.removeFile tmp catch _ => pure ()

/-- `clever c F --exe -o prog` (SPEC-v3 §4.5): the program with its `main(io: Io)` entry and
the C host of the standard capabilities, compiled by `$CC` (default `cc`) with `-O3`. The C
source is an intermediate file, removed after `$CC` runs, unless `keepC` (`--keep-c`) or `-g`. -/
def cmdExe (file : String) (out : Option String) (optimize : Bool) (manifest : Option String)
    (opts : Flow.Optimize.Options) (host : Backend.C.HostOpts) (links : List String)
    (noabort verify : Bool := false) (platform : Option String := none) (keepC cleverlibc release : Bool := false) :
    IO UInt32 :=
  withSource file fun src => do
    let some p := out | IO.eprintln "clever c --exe: -o prog is required"; return 2
    -- `--platform`: clang and the target pack (Cross), resolved before compiling anything
    let target ← match platform with
      | none => pure none
      | some pl =>
        if let some why := Cross.unsupported links then
          IO.eprintln s!"clever c --exe --platform {pl}: {why}"; return 2
        try pure (some (← (if cleverlibc then Cross.linuxBare else Cross.load) pl (← Pkg.Build.cacheRoot)))
        catch e => IO.eprintln s!"clever c --exe: {e}"; return 2
    let proven ← match ← provenOf file src manifest verify with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 1
    -- `targetOs()` / `targetArch()` answer for the `--platform` machine (`Core.Platform`)
    let pf := (platform.bind Core.Platform.ofCross?).getD Core.Platform.host
    match Driver.compileExe src optimize proven opts { host with debugCFile := p ++ ".c" } noabort pf cleverlibc with
    | .error e => reportError file e
    | .ok csrc =>
      let envCC := ((← IO.getEnv "CC").filter (· != "")).getD "cc"
      let cc := match target with
        | some t => t.cc
        | none => envCC
      -- `$CC` on the C source `cfile`, with the parallel runtime in `rtDir` when it needs one
      let build (cfile : String) (rtDir : System.FilePath) : IO UInt32 := do
        IO.FS.writeFile cfile csrc
        -- `par for` and the task executor need the parallel runtime, beside the compiler's
        -- build tree
        let rt ← if !cleverlibc && ((csrc.splitOn "clv_par_for(").length > 1 || (csrc.splitOn "clv_tasks_run(").length > 1) then do
            -- the runtime embedded in this compiler (`clever runtime`), written beside the C
            IO.FS.createDirAll rtDir
            for (n, t) in Cli.Runtime.files do
              let f := rtDir / n
              let same ← if ← f.pathExists then pure ((← IO.FS.readFile f) == t) else pure false
              unless same do IO.FS.writeFile f t
            pure [(rtDir / "clever_rt.c").toString]
          else pure []
        -- `-g` (SPEC-v3 §6.6): debug information, no optimization, so each line steps
        let opt := if host.debugFile.isSome then #["-g", "-O0"] else #["-O3"]
        -- functions and data nothing reaches are left out (cleverlibc's target does so itself)
        let (stripCc, stripLd) := if host.debugFile.isSome || cleverlibc then ([], [])
          else Pkg.Build.deadStrip pf.os
        let ccArgs := #["-std=c11"] ++ opt ++ stripCc.toArray ++ stripLd.toArray ++ #["-w", cfile] ++ rt.toArray ++ links.toArray ++ #["-o", p] ++
          (if cleverlibc then (if release && pf.os == "linux" then #["-Wl,-s"] else #[]) else #["-lpthread"])
        let ccArgs := match target with
          | some t => t.linkPre.toArray ++ ccArgs ++ t.linkPost.toArray
          | none => ccArgs
        let r ← IO.Process.output { cmd := cc, args := ccArgs }
        unless r.stderr.isEmpty do IO.eprint r.stderr
        if r.exitCode != 0 then
          IO.eprintln s!"clever c --exe: {cc} failed (exit {r.exitCode})"
          return 2
        return 0
      -- `--keep-c`, and `-g`, whose debug information names the C file: `<prog>.c` and
      -- `<prog>.rt/` beside the executable; otherwise a temporary directory, removed whether
      -- `$CC` succeeded or not
      if keepC || host.debugFile.isSome then build (p ++ ".c") (p ++ ".rt")
      else IO.FS.withTempDir fun d =>
        build (d / (((System.FilePath.mk p).fileName.getD "prog") ++ ".c")).toString (d / "rt")

/-- `clever c F --exe --split-units` / `--cache` / `--dev|--release|--asan`: the executable built
by `Pkg.Build` (split C units compiled in parallel, the whole-build, Flow and object caches).
A profile flag implies split units; `--cache` alone keeps one C unit. Without a profile flag
the C compiler flags are those of `cmdExe` (`-O3`). -/
def cmdExeIncremental (file : String) (out : Option String) (optimize : Bool) (manifest : Option String)
    (opts : Flow.Optimize.Options) (host : Backend.C.HostOpts) (links : List String)
    (noabort verify split noCache : Bool) (jobs : Nat) (profile : Option String)
    (_tv : String) (tvGiven : Bool) (platform : Option String := none) : IO UInt32 :=
  withSource file fun src => do
    let some p := out | IO.eprintln "clever c --exe: -o prog is required"; return 2
    if let some pl := platform then
      if let some why := Cross.unsupported links (profile == some "asan") then
        IO.eprintln s!"clever c --exe --platform {pl}: {why}"; return 2
    let proven ← match ← provenOf file src manifest verify with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 1
    let base : Pkg.Build.Profile := { name := "exe", opt := "-O3" }
    let prof ← match profile with
      | none => pure base
      | some n => match Pkg.Build.builtinProfile n with
        | some pr => pure pr
        | none => IO.eprintln s!"clever c: unknown profile {n}"; return 2
    -- an explicit `--tv=` or `$CLEVER_TV` wins over the profile's validator mode
    let prof := if tvGiven then { prof with tv := none } else prof
    let prof := { prof with noabort := prof.noabort || noabort }
    let rq : Pkg.Build.Request := {
      name := file, src := src, out := p, profile := prof, jobs := jobs,
      useCache := !noCache, split := split, optimize := optimize, proven := proven, opts := opts,
      host := { host with debugFile := none }, links := links.map System.FilePath.mk,
      extraKey := s!"clever c --exe {file}", platform := platform }
    try
      let r ← Pkg.Build.build rq
      IO.eprintln (r.summary file prof.name p)
      return 0
    catch e =>
      reportError file (toString e)

/-- `clever c F --exe` by direct LLVM and `cleverlibc`. What only the C backend can build is left
to `viaC`, unless LLVM was asked for by name. -/
def cmdExeLLVM (file : String) (o : Opts) (opts : Flow.Optimize.Options) (viaC : IO UInt32) :
    IO UInt32 :=
  withSource file fun src => do
    let some path := o.out | IO.eprintln "clever c --exe: -o prog is required"; return 2
    let platform := (o.platform.bind Core.Platform.ofCross?).getD Core.Platform.host
    let proven ← match ← provenOf file src o.useProofs o.verify with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 1
    -- the validator is strict in a release, as in `Pkg.Build`'s, unless its mode is given
    let opts := if o.profile == some "release" && o.tv.isNone && (← IO.getEnv "CLEVER_TV").isNone then
        { opts with validate := true, tvStrict := true, tvLog := false }
      else opts
    -- what `compileShards` cannot use is said the same way here
    let limit (why : String) : IO UInt32 := do
      -- (`--cleverlibc` through C has the same limits)
      if o.forcesLLVM || o.cleverlibc then return ← reportError file why
      Pkg.Build.noteC file why
      viaC
    -- with the caches, through `Pkg.Build`, as `clever build`: an edit optimizes and schedules
    -- only the functions it reaches, and a build with no edit copies the artifact
    if !o.noCache && !o.debug then
      let level := Cli.LLVM.Level.ofProfile o.profile
      let native ← Cli.LLVM.native level o.cgu o.forcesLLVM o.keepLL
        (o.platform.getD Cross.hostPlatform)
      let rq : Pkg.Build.Request := {
        name := file, src := src, out := path, jobs := o.jobs, proven := proven, opts := opts,
        profile := { name := o.profile.getD "exe", noabort := o.requireNoabort },
        -- (the dev level runs no Flow optimizer: see `Cli.Pkg.buildTargets`)
        optimize := o.optimizes && !(o.profile == some "dev" && !o.requireNoabort),
        host := o.host, platform := o.platform, native := some native,
        extraKey := s!"clever c --exe --llvm {file}" }
      try
        match ← Pkg.Build.buildBy rq with
        | .ok _ => return 0
        | .error why => return ← limit why
      catch e =>
        return ← reportError file (toString e)
    match Cli.LLVM.compileShards src o opts platform proven with
    | .ok shards => Cli.LLVM.buildShards shards path platform o.keepLL o.profile o.jobs (!o.noCache)
    | .error (.source e) => reportError file e
    | .error (.unsupported e) => limit e

def cmdLean (file : String) (out calls : Option String) : IO UInt32 := do
  let name := leanModuleName out
  match calls with
  | none => emitWith file out (Driver.compileLean · name)
  | some cf =>
    let some text ← readSource cf | return 2
    emitWith file out (Driver.compileLeanWithCalls · name (text.splitOn "\n"))

@[extern "clever_nat_run"]
opaque runNatJit (ir : @& String) (args : @& Array String) (repeatCount rows : UInt32) : BaseIO UInt32

/-- Direct native compilation. The only subprocess is the NatIR image writer. -/
def cmdNatIR (file : String) (o : Opts) (opts : Flow.Optimize.Options)
    (jit : Option (Array String × UInt32 × Bool) := none) : IO UInt32 :=
  withSource file fun src => do
    let host := Core.Platform.host
    let arch := if host.arch == "aarch64" then "arm64" else host.arch
    let target := o.platform.orElse (fun _ => o.target) |>.getD (host.os ++ "-" ++ arch)
    unless ["darwin-arm64", "linux-arm64", "linux-x86_64"].contains target do
      IO.eprintln s!"clever: unsupported NatIR target {target}"
      return 2
    let proven ← match ← provenOf file src o.useProofs o.verify with
      | .ok p => pure p
      | .error e => IO.eprintln e; return 1
    let calls ← match o.calls with
      | none => pure none
      | some f => do
        let some text ← readSource f | return 2
        pure (some (text.splitOn "\n"))
    let build := do
      let core ← Driver.frontend src (platform := (Core.Platform.ofCross? target).getD host)
      let m ← Driver.toFlow core .c o.optimizes proven opts
      if o.requireNoabort then Driver.checkNoAbortBuild core m
      Backend.NatIR.emit core m calls o.exe
    match build with
    | .error e => reportError file e
    | .ok ir =>
      if let some (args, count, allRows) := jit then
        let rows := if allRows then ((calls.getD []).filter (!·.trimAscii.isEmpty)).length else 0
        if allRows && (rows == 0 || rows >= 2^32) then
          IO.eprintln "expected a nonempty call file with fewer than 2^32 rows"
          return 2
        let rc ← runNatJit ir args count rows.toUInt32
        if rc == 256 then
          IO.eprintln "clever: build the ARM64 JIT with sh tools/build-natir-jit.sh"
          return 2
        return rc
      unless o.exe do return ← writeText o.out ir
      let some out := o.out | IO.eprintln "clever c --exe: -o prog is required"; return 2
      let compile (path : String) : IO UInt32 := do
        IO.FS.writeFile path ir
        -- A local paired checkout can run without modifying the user's PATH.
        let bin ← IO.appDir
        let sibling := bin / "../../../.." / "clever-nat-04/bin/clever-nat"
        let cmd ← match ← IO.getEnv "CLEVER_NAT" with
          | some path => pure path
          | none => do
            if ← sibling.pathExists then pure sibling.toString else pure "clever-nat"
        let args := #["compile-ir", path, "-o", out, "--target", target, if o.optimizes then "-O2" else "-O0"]
        try
          let r ← IO.Process.output { cmd, args }
          IO.eprint r.stderr
          IO.print r.stdout
          return r.exitCode
        catch e =>
          IO.eprintln s!"clever: cannot run {cmd} (set CLEVER_NAT): {e}"
          return 2
      if o.keepNatir then compile (out ++ ".natir")
      else IO.FS.withTempDir fun d => compile (d / "program.natir").toString

def mainCompiler (argv : List String) : IO UInt32 := do
  let (pos, o) := parseOpts argv
  if let some b := o.badBackend then
    IO.eprintln s!"clever: --backend {b}: expected llvm, c or natir"
    return 2
  if o.natir && o.llvm then
    IO.eprintln "clever: choose one backend (--llvm or --natir)"
    return 2
  if o.viaC && (o.natir || o.forcesLLVM) then
    IO.eprintln s!"clever: choose one backend (--via-c or {if o.natir then "--natir" else o.llvmFlag})"
    return 2
  if o.viaC && !["c", "wasm"].contains (pos.headD "") then
    IO.eprintln "clever: --via-c (--backend c) is an option of `clever c`, `clever wasm` and `clever build`"
    return 2
  let exeC := pos.head? == some "c" && o.exe && !o.natir
  -- the backend of an executable: LLVM, unless the C one is named, needed or all there is here
  let mut llvmExe := exeC && !o.viaC && o.needsC.isEmpty
  if llvmExe && !o.forcesLLVM then
    if let some why ← Cli.LLVM.missing? (o.platform.getD Cross.hostPlatform) then
      Pkg.Build.noteC ((pos.drop 1).headD "the program") why
      llvmExe := false
  -- `cleverlibc` through C is built by the target of a named platform
  let o := if exeC && !llvmExe && o.cleverlibc && o.platform.isNone then
      { o with platform := some Cross.hostPlatform } else o
  let { out, target, calls, useProofs, .. } := o
  if o.keepNatir && !(o.natir && o.exe) then
    IO.eprintln "clever: --keep-natir requires --natir --exe"
    return 2
  if o.natir && (pos.head? != some "c" || o.keepC || o.debug || o.splitUnits || o.cache ||
      o.profile.any (· != "release") || o.cleverlibc || !o.links.isEmpty || o.host.caps ||
      o.host.trapReturn || o.host.heapHost || o.host.freestanding || o.host.sandbox || o.host.dit ||
      o.printSandbox || o.countChecks || o.checkStack || (o.target.isSome && o.platform.isSome)) then
    IO.eprintln "use clever c FILE --natir [--exe -o OUT] with one target and no C runtime, linking, debug or cache options"
    return 2
  let countChecks := o.countChecks
  let optOff := o.optOff
  if let some p := optOff.find? (!Flow.Optimize.phases.contains ·) then
    IO.eprintln s!"clever: unknown phase {p} for --opt-off (phases: {", ".intercalate Flow.Optimize.phases})"
    return 2
  let tv ← o.tvMode
  unless tvModes.contains tv do
    IO.eprintln s!"clever: --tv={tv}: expected off, on, strict or log"
    return 2
  let opts := o.flow tv
  let optimize := o.optimizes
  if o.reflection.isSome && !["wgsl", "metal", "spirv"].contains (pos.headD "") then
    IO.eprintln "clever: --emit-reflection is available on spirv, wgsl and metal --msl"
    return 2
  if o.verify && (useProofs.isNone || !["c", "wasm", "wasm-c", "js", "wgsl"].contains (pos.headD "")) then
    IO.eprintln "clever: --verify re-proves the manifest of `--use-proofs M` (clever c, wasm, wasm-c, js, wgsl)"
    return 2
  if o.debug && !["c", "wasm", "wasm-c", "js"].contains (pos.headD "") then
    IO.eprintln "clever: -g is an option of `clever c`, `clever wasm`, `clever wasm-c` and `clever js` (SPEC-v3 §6.6)"
    return 2
  let debugFile ← if o.debug then
      match pos with
      | _ :: f :: _ => do
        let r ← (IO.FS.realPath ⟨f⟩).toBaseIO
        pure (some (match r with | .ok q => q.toString | .error _ => f))
      | _ => pure none
    else pure none
  if countChecks && pos.head? != some "c" then
    IO.eprintln "clever: --count-checks is an option of `clever c` (SPEC-v2 §7.3)"
    return 2
  if o.checkStack && pos.head? != some "c" then
    IO.eprintln "clever: --check-stack is an option of `clever c` (SPEC-v3 §2.5)"
    return 2
  if o.checkStack && (o.exe || countChecks || o.host.freestanding || out.isSome) then
    IO.eprintln "clever c: --check-stack prints a report and emits no C; it takes no -o, --exe, --count-checks or --freestanding"
    return 2
  if o.host.freestanding && pos.head? != some "c" then
    IO.eprintln "clever: --freestanding is an option of `clever c`"
    return 2
  if o.host.freestanding && o.exe then
    IO.eprintln "clever c: --freestanding cannot be combined with --exe"
    return 2
  if o.keepLL && !exeC then
    IO.eprintln "clever: --keep-ll is an option of `clever c F --exe` (and `clever build`)"
    return 2
  if o.cgu.isSome && !exeC then
    IO.eprintln "clever: --cgu is an option of `clever c F --exe` (and `clever build`)"
    return 2
  if o.cpu.isSome && !(pos.head? == some "c" && (exeC || o.llvm)) then
    IO.eprintln "clever: --cpu is an option of `clever c F --exe` or `--llvm` (and `clever build`)"
    return 2
  if let some e := Backend.C.cpuError? o.cpu (o.platform.getD Cross.hostPlatform) then
    IO.eprintln s!"clever: {e}"
    return 2
  if o.forcesLLVM && !o.needsC.isEmpty then
    IO.eprintln (Cli.llvmConflict o.llvmFlag o.needsC)
    return 2
  if o.llvm && (pos.head? != some "c" || o.checkStack || o.host.freestanding || o.printSandbox ||
      o.platform.any (fun pl => pl != "darwin-arm64" && !Cross.platforms.contains pl)) then
    IO.eprintln "use clever c FILE --llvm [-o module.ll] or --llvm --exe [--platform linux-arm64|linux-x86_64|darwin-arm64] [--dev|--release] [--cgu N] [--keep-ll] -o prog"
    return 2
  if o.keepC && !(pos.head? == some "c" && o.exe) then
    IO.eprintln "clever: --keep-c is an option of `clever c F --exe`: without --exe the C is the output (-o)"
    return 2
  if o.cleverlibc && (!exeC ||
      !o.links.isEmpty || o.splitUnits || (!llvmExe && o.cache) || o.host.trapReturn || o.host.heapHost ||
      o.host.dit || o.profile.any (fun p => p != "release" && !(llvmExe && p == "dev"))) then
    IO.eprintln "use clever c FILE --exe --cleverlibc [--platform linux-arm64|linux-x86_64|darwin-arm64] [--release] [--via-c [--keep-c]] without host runtime options or links"
    return 2
  if o.keepC && !o.cleverlibc && (o.splitUnits || o.cache || o.profile.isSome) && !o.debug then
    IO.eprintln "clever c --exe: --keep-c is not an option of the incremental build (--split-units, --cache, --dev, --release, --asan), whose C units stay in its cache; CLEVER_BUILD_DUMP=DIR writes them to DIR"
    return 2
  if o.host.freestanding && countChecks then
    IO.eprintln "clever c: --freestanding cannot be combined with --count-checks"
    return 2
  if o.platform.isSome && !(pos.head? == some "c" && (o.exe || o.llvm || o.natir)) &&
      !(pos.head? == some "cuda" && o.exe) then
    IO.eprintln "clever: --platform is an option of `clever c F --exe` (and `clever build`): it builds an executable for another machine"
    return 2
  if o.platform.isSome && o.debug then
    IO.eprintln "clever c: --platform cannot be combined with --debug (debugging runs on this machine)"
    return 2
  if (o.host.sandbox || o.printSandbox) && !(pos.head? == some "c" && o.exe) then
    IO.eprintln "clever: --sandbox and --print-sandbox are options of `clever c F --exe` (and `clever build`): the kernel sandbox is installed by an executable's main"
    return 2
  if o.printSandbox then
    let some file := (pos.drop 1).head? | IO.eprintln usage; return 2
    let src ← Driver.loadSource file
    match (do
      let core ← Driver.frontend src o.host.caps
      Driver.exeMainCheck core true
      pure (core, ← Driver.toFlow core .c o.optimizes)) with
    | .error e => IO.eprintln (Driver.formatError file e); return 1
    | .ok (core, m) => IO.print (Backend.Sandbox.describe (Backend.Sandbox.capsOf m) core.netPolicy); return 0
  let debugCFile := match out with
    | some p => if p.endsWith ".c" then p else p ++ ".c"
    | none => "clever.c"
  let host := { o.host with debugFile, debugCFile }
  let hostSet := host.caps || host.trapReturn || host.heapHost
  if hostSet && !["c", "wasm", "wasm-c"].contains (pos.headD "") then
    IO.eprintln "clever: --caps=host, --trap=return and --heap=host are options of `clever c`, `clever wasm` and `clever wasm-c` (the interpreter and the Lean model run model mode, SPEC-v3 §4.6)"
    return 2
  let engine ← match o.interp with
    | none => pure Flow.InterpFast.Engine.fast
    | some s => match Flow.InterpFast.Engine.ofString? s with
      | some e => pure e
      | none => IO.eprintln s!"clever: unknown interpreter {s} (--interp=fast, spec, check or fast-only)"; return 2
  if (o.interp.isSome || o.stats) && pos.head? != some "run" then
    IO.eprintln "clever: --interp and --stats are options of `clever run`"
    return 2
  match pos with
  | ["check", file] => cmdCheck file (← Build.Cache.dir? o.cache o.noCache)
  | ["run", file, "main"] => cmdRunMain file o opts engine
  | ["run", file] =>
    match calls with
    | some cf => cmdRunCalls file cf target optimize useProofs opts engine
    | none => do IO.eprintln usage; return 2
  | "run" :: file :: fnName :: args =>
    cmdRun file fnName args target optimize useProofs opts engine o.stats
  | ["c", file] =>
    let exeViaC : IO UInt32 := do
      if !o.cleverlibc && (o.splitUnits || o.cache || o.profile.isSome) && !o.debug then
        cmdExeIncremental file out optimize useProofs opts host o.links o.requireNoabort o.verify
          (o.splitUnits || o.profile.isSome) o.noCache o.jobs o.profile (← o.tvMode) (o.tv.isSome || (← IO.getEnv "CLEVER_TV").isSome)
          o.platform
      else cmdExe file out optimize useProofs opts host o.links o.requireNoabort o.verify o.platform o.keepC o.cleverlibc (o.profile == some "release")
    if o.natir then cmdNatIR file o opts
    else if llvmExe then cmdExeLLVM file o opts exeViaC
    else if o.llvm then withSource file fun src => do
      let platform := (o.platform.bind Core.Platform.ofCross?).getD Core.Platform.host
      let proven ← match ← provenOf file src useProofs o.verify with
        | .ok p => pure p
        | .error e => IO.eprintln e; return 1
      match Cli.LLVM.compileShards src o opts platform proven with
      | .error e => reportError file e.text
      | .ok parts => match (parts[0]?.map (·.text ())).getD (.error "no module") with
        | .ok ir => writeText out ir
        | .error e => reportError file e
    else if o.checkStack then cmdCheckStack file
    else if o.exe then exeViaC
    else withSource file fun src => do
      match ← provenOf file src useProofs o.verify with
      | .error e => IO.eprintln e; return 1
      | .ok proven =>
        -- the content-hash cache (`$CLEVER_CACHE` or `--cache`, `Build.Cache`); not with `-g`,
        -- whose `#line` directives hold source positions
        let cache? ← if host.debugFile.isSome then pure none else Build.Cache.dir? o.cache o.noCache
        let r ← match cache? with
          | some d => Build.Cache.compileCWarn d file src optimize proven opts countChecks host o.requireNoabort
          | none => pure (Driver.compileCWarn file src optimize proven opts countChecks host o.requireNoabort)
        match r with
        | .ok (c, ws) =>
          for w in ws do IO.eprintln w
          writeText out c
        | .error e => reportError file e
  | ["wasm", file] =>
    if o.direct && o.viaC then do
      IO.eprintln "clever wasm: --via-c and --direct are mutually exclusive"
      return 2
    else if o.direct then
      if hostSet || o.debug then do
        IO.eprintln "clever wasm --direct: --caps=host, --trap=return, --heap=host and -g need the C route"
        return 2
      else cmdWasmDirect file out optimize useProofs opts o.requireNoabort o.verify
    else cmdWasmViaC file out optimize useProofs opts host o.requireNoabort o.verify
  | ["wasm-c", file] => emitProven file out useProofs o.verify fun src proven =>
      Driver.compileWasmC src optimize proven opts host
  | ["lean", file] => cmdLean file out calls
  | ["js", file] => emitProven file out useProofs o.verify fun src proven => do
      let js ← Driver.compileJs src optimize proven opts
      pure (match host.debugFile with
        | some f => Driver.withSourceMap js f
        | none => js)
  | ["spirv", file] => withSource file fun src => do
      let some p := out | IO.eprintln "clever spirv requires -o FILE"; return 2
      if some p == o.reflection then
        IO.eprintln "SPIR-V and reflection need distinct output paths"
        return 2
      match Driver.compileSPIRV src o.reflection.isSome with
      | .error e => IO.eprintln (Driver.formatError file e); return 1
      | .ok (bytes, manifest, warnings) =>
        for w in warnings do IO.eprintln s!"{file}: warning: {w}"
        IO.FS.writeBinFile p bytes
        if let some path := o.reflection then IO.FS.writeFile path manifest
        return 0
  | ["wgsl", file] => withSource file fun src => do
      match ← provenOf file src useProofs o.verify with
      | .error e => IO.eprintln e; return 1
      | .ok proven =>
        let shader := Driver.compileWGSLParts src optimize proven o.reflection.isSome
        Cli.Metal.writeShader file out o.reflection shader
  | ["expand", file] => emitWith file out fun src => pure src
  | ["expand", "--derive", file] | ["expand", file, "--derive"] =>
    emitWith file out Driver.expandDerive
  | ["ast", file] => emitWith file out fun src => do
      return s!"{repr (← Driver.parse src)}\n"
  | ["core", file] => emitWith file out fun src => do
      return s!"{repr (← Driver.frontend src)}\n"
  | ["flow", file] =>
    let t := (target.bind fun s => Flow.Target.ofString? (if s == "js" then "w32" else s)).getD .interp
    -- `CLEVER_FLOW_FN=NAME`: only that function, as readable text, built with the options
    -- given (`--opt-off`), for reading what the optimizer left
    let only ← IO.getEnv "CLEVER_FLOW_FN"
    -- `CLEVER_FLOW_DIRECT=1`: the Flow `clever wasm --direct` hands its emitter
    let direct := (← IO.getEnv "CLEVER_FLOW_DIRECT") == some "1"
    emitWith file out fun src => do
      match only with
      | some n =>
        let m ← if direct then
            Driver.toFlowWasmDirect (← Driver.frontend src (platform := Core.Platform.wasm)) optimize [] opts
          else Driver.toFlow (← Driver.frontend src (platform := Driver.platformOf t)) t optimize [] opts
        match m.findFunc? n with
        | some f => return "\n".intercalate (Flow.Validate.showInsts "" f.body) ++ "\n"
        | none => throw s!"no function {n} (functions: {", ".intercalate (m.funcs.map (·.name))})"
      | none =>
        return s!"{repr (← Driver.toFlow (← Driver.frontend src (platform := Driver.platformOf t)) t optimize)}\n"
  | _ =>
    -- commands of the other implementers (SPEC-v1 §2 F5): they see the raw arguments
    match Cli.Vector.dispatch argv with
    | some act => act
    | none =>
      match Cli.Safety.dispatch argv with
      | some act => act
      | none =>
        match Cli.Metal.dispatch argv with
        | some act => act
        | none =>
          match Cli.Cuda.dispatch argv with
          | some act => act
          | none =>
          match Cli.Runtime.dispatch argv with
          | some act => act
          | none => do
            IO.eprintln usage
            for l in Cli.Core.usage ++ Cli.Checks.usage ++ Cli.Measure.usage ++ Cli.Tools.usage ++ Cli.Vector.usage ++ Cli.Safety.usage ++ Cli.Metal.usage ++ Cli.Cuda.usage ++ Cli.Runtime.usage ++ Cli.Effects.usage ++ Cli.Interop.usage ++ Cli.Pkg.usage ++ Cli.Script.usage ++ Cli.Trust.usage ++ Cli.Gate.usage ++ Cli.Sim.usage ++ Cli.Kernel.usage do
              IO.eprintln ("  " ++ l)
            return 2

/-- Explicit native execution modes leave the interpreter's run syntax intact. -/
def runNative (mode file : String) (rest : List String) : IO UInt32 := do
  let flags := rest.takeWhile (· != "--")
  let args := (rest.drop (flags.length + 1)).toArray
  let mut calls := none
  let mut count := 0
  let mut allRows := false
  let mut fs := flags
  while !fs.isEmpty do
    match fs with
    | "--calls" :: path :: tail =>
      if mode == "--clang" then
        IO.eprintln "use --calls with --jit or --natir"
        return 2
      calls := some path
      fs := tail
    | "--jit-all" :: tail =>
      allRows := true
      fs := tail
    | "--jit-bench" :: n :: tail =>
      count := n.toNat?.getD 0
      unless mode == "--jit" && count > 0 && count < 2^32 do
        IO.eprintln "--jit-bench needs --jit and a positive UInt32 count"
        return 2
      fs := tail
    | _ =>
      IO.eprintln "expected [--calls FILE] [--jit-bench N] [-- ARGS]"
      return 2
  Driver.loadMemoOn.set true
  if allRows && (mode != "--jit" || calls.isNone || !args.isEmpty || count != 0) then
    IO.eprintln "use --jit-all with --jit --calls FILE and no program arguments or repeats"
    return 2
  let o : Opts := { exe := true, natir := true, calls }
  let opts := o.flow (← o.tvMode)
  if mode == "--jit" then
    return ← cmdNatIR file o opts (some (#[file] ++ (if allRows then #["0"] else args), count.toUInt32, allRows))
  IO.FS.withTempDir fun d => do
    let cmd := (d / "program").toString
    let rc ← if mode == "--natir" then cmdNatIR file { o with out := some cmd } opts
             else cmdExe file (some cmd) true none opts {} []
    if rc != 0 then return rc
    let child ← IO.Process.spawn { cmd, args }
    child.wait

def runCommand (argv0 : List String) : IO UInt32 := do
  if let "run" :: mode :: file :: rest := argv0 then
    if ["--jit", "--natir", "--clang"].contains mode then
      return ← runNative mode file rest
  if argv0 == ["--version"] || argv0 == ["version"] || argv0 == ["-V"] then
    IO.println (← Toolchain.versionLine)
    return 0
  -- `clever toolchain ...` and `clever self ...` are answered by the shim in ~/.clever/bin
  -- (install.sh); reaching the compiler means this `clever` is not that shim
  if ["toolchain", "self"].contains (argv0.headD "") then
    IO.eprintln s!"clever {argv0.headD ""}: answered by ~/.clever/bin/clever, which an install before the toolchain commands does not have; run the install command again:\n  curl -fsSL https://cleverlang.org/install.sh | sh"
    return 2
  -- `--consensus` (SPEC-v3 §5.7) applies to every command that reads a program
  if argv0.contains "--consensus" then Driver.consensusBuild.set true
  let argv := argv0.filter (· != "--consensus")
  -- `--wasm-features=SET` (before `--`; what follows is the program's) likewise
  let own := argv.takeWhile (· != "--")
  let isFeat := fun (a : String) => a == "--wasm-features" || a.startsWith "--wasm-features="
  let feats := own.filter isFeat
  let argv := own.filter (!isFeat ·) ++ argv.drop own.length
  if let some f := feats.getLast? then
    let set := (f.drop "--wasm-features=".length).toString
    if f == "--wasm-features" || (Driver.wasmFeatureSets.lookup set).isNone then
      IO.eprintln s!"clever: {f}: expected --wasm-features={"|".intercalate (Driver.wasmFeatureSets.map (·.1))}"
      return 2
    let viaC := match argv.head? with
      | some "wasm" => !own.contains "--direct"
      | some "build" => ((own.dropWhile (· != "--target")).drop 1).head? == some "wasm"
      | _ => false
    unless viaC do
      IO.eprintln "clever: --wasm-features is an option of `clever wasm` by the C route and of `clever build --target wasm`: clang chooses the instructions there"
      return 2
    Driver.wasmFeatures.set set
  -- the one-shot compile commands read their program once (`Driver.loadSource`)
  if ["c", "wasm"].contains ((parseOpts argv).1.headD "") then Driver.loadMemoOn.set true
  -- `--require-noabort` (SPEC-v3 §4.3) with a command that does not check it is an error, not
  -- an unchecked run (the arguments after `--` are the program's)
  if (argv.takeWhile (· != "--")).contains "--require-noabort" &&
      !["c", "wasm"].contains ((parseOpts argv).1.headD "") then
    IO.eprintln Cli.Effects.noabortUsage
    return 2
  -- `clever prove` / `clever trust` (SPEC-v1 §11.4, §11.5) and the law tools (§11.1–§11.3)
  -- take the raw arguments
  match Cli.Trust.dispatch argv with
  | some act => act
  | none =>
  match Cli.Gate.dispatch argv with
  | some act => act
  | none =>
  match Cli.Core.dispatch argv with
  | some act => act
  | none =>
  match Cli.Checks.dispatch argv with
  | some act => act
  | none =>
  match Cli.Measure.dispatch argv with
  | some act => act
  | none =>
  match Cli.Effects.dispatch argv with
  | some act => act
  | none =>
  match Cli.Interop.dispatch argv with
  | some act => act
  | none =>
  match Cli.Pkg.dispatch argv with
  | some act => act
  | none =>
  match Cli.Script.dispatch argv with
  | some act => act
  | none =>
  match Cli.Sim.dispatch argv with
  | some act => act
  | none =>
  match Cli.Kernel.dispatch argv with
  | some act => act
  | none =>
    match Cli.Tools.dispatch argv with
    | some act => act
    | none =>
      -- `@budget(code = ..)` (SPEC-v3 §6.7): measured after the output is written
      let compile (argv : List String) : IO UInt32 := Cli.Trust.checkBudget argv mainCompiler
      -- `--trust-report R` (SPEC-v3 §6.1): the report of the build just made
      if argv.contains "--trust-report" then Cli.Trust.withReport argv compile
      else compile argv

/-- A command, then what is still buffered of standard output: the process's exit would drop
an error of that last write (SPEC-v3 §4.4, "I/O errors"). -/
def main (argv : List String) : IO UInt32 := do
  let code ← runCommand argv
  try
    (← IO.getStdout).flush
    return code
  catch e =>
    -- nobody reads the pipe any more: quiet, as for other command-line tools
    if e matches .resourceVanished .. then return if code != 0 then code else 141
    try IO.eprintln s!"error: cannot write standard output: {e}" catch _ => pure ()
    return if code != 0 then code else 1
