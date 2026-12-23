import Clever.Driver

/-!
# Clever.Cli.Opts — the options of the compile commands

One reading of the command line for everything that needs it: the compile itself
(`Main.lean`), `--trust-report` and `@budget` (`Clever/Cli/Trust.lean`). So a report or a
check is never about another file, manifest or optimizer setting than the build's.
-/

namespace Clever.Cli

/-- Options given anywhere on the command line. -/
structure Opts where
  out : Option String := none
  reflection : Option String := none
  target : Option String := none
  calls : Option String := none
  /-- Run `Flow.Optimize` for the C, wasm and WGSL paths (`--no-opt` clears it). -/
  optimize : Bool := true
  /-- `--via-c`, `--backend c`: `clever c F --exe` through C and `$CC`, not direct LLVM;
  `clever wasm` through wasm32 C and clang (its default route). -/
  viaC : Bool := false
  /-- `clever wasm --direct`: Clever's own Wasm 2.0 emitter, no clang. -/
  direct : Bool := false
  /-- `--use-proofs M`: the proof manifest whose proven `ensures` clauses the optimized
  pipeline may assume (SPEC-v1 §6.4, §11.4). -/
  useProofs : Option String := none
  /-- `--check-elisions` (SPEC-v2 §1.7): keep every guard the linear engine removes as an
  assumption that a test build checks. -/
  checkElisions : Bool := false
  /-- `--count-checks` (SPEC-v2 §7.3): the counting build of `clever c`. -/
  countChecks : Bool := false
  /-- `--check-stack` (SPEC-v3 §2.5): `clever c` prints the stack costs of every check point
  and fails if an export's chain exceeds `@limits(stack = ..)`. -/
  checkStack : Bool := false
  /-- `--opt-off P1,P2,...` (SPEC-v2 §7.2): optimizer phases to turn off. -/
  optOff : List String := []
  /-- `--seed S` (SPEC-v3 §10.3): the seed of the deterministic task scheduler. -/
  seed : Nat := 0
  /-- `--caps=host`, `--trap=return`, `--heap=host` (SPEC-v3 §2.4, §4.6): a build for a
  long-running host (`clever c`, `clever wasm`, `clever wasm-c`). -/
  host : Backend.C.HostOpts := {}
  /-- `--clock T` (SPEC-v3 §4.4): the first reading of the interpreter's clock. -/
  clock : Nat := 0
  /-- `--root DIR` (`clever run F main`): the directory the run's `Fs` is confined to. -/
  root : Option String := none
  /-- `--net FILE` (`clever run F main`): the network oracle, one peer per line. -/
  net : Option String := none
  /-- `--env NAME=VALUE` (repeatable, with `clever run F main`): the run's environment. -/
  env : List (String × String) := []
  /-- The program's arguments, after `--` (`clever run F main -- a b`). -/
  progArgs : List String := []
  /-- `--exe` (SPEC-v3 §4.5): `clever c` builds a native executable of `main(io: Io)`. -/
  exe : Bool := false
  /-- `--keep-c` (with `--exe`): keep the C source as `<prog>.c` (and the parallel runtime in
  `<prog>.rt/`) beside the executable; by default they are written to a temporary directory
  that is removed once `$CC` has run. `-g` keeps them too: its debug information names the C
  file. -/
  keepC : Bool := false
  natir : Bool := false
  keepNatir : Bool := false
  /-- `--link F` (with `--exe`): more C sources or objects for `$CC`, such as the host of a
  `--caps=host` capability. -/
  links : List String := []
  /-- `--interp=fast|spec` (SPEC-v3 §6.11): the engine of `clever run`; `spec` is the reference
  interpreter (`Clever/Flow/Interp.lean`). -/
  interp : Option String := none
  /-- `--stats` (with `clever run`): print the instructions executed, the time and the time
  per instruction on standard error. -/
  stats : Bool := false
  /-- `-g` (SPEC-v3 §6.6, with `clever c` and `clever wasm`): `#line` directives naming the
  `.clv` lines, no Flow optimizer, and `-g -O0` for the C compiler of `--exe` and `wasm`. -/
  debug : Bool := false
  /-- `--tv=off|on|strict|log` (SPEC-v3 §6.12): the optimizer's translation validator; `strict`
  makes a rejected function a compile error, `log` prints each rejection as a note. Default:
  `$CLEVER_TV`, else `on`. -/
  tv : Option String := none
  /-- `--require-noabort` (SPEC-v3 §4.3, `clever c` and `clever wasm`): a failed `@noabort`
  obligation of the module the command emits fails the build. -/
  requireNoabort : Bool := false
  /-- `--verify` (SPEC-v1 §11.4): with `--use-proofs M`, prove everything again without the
  cache and fail unless `M` says exactly that, before the build uses it. -/
  verify : Bool := false
  /-- `--split-units` (with `clever c F --exe`): the incremental build of `Pkg.Build`: split C
  units compiled in parallel, the Flow and object caches. -/
  splitUnits : Bool := false
  /-- `--cache` (with `--exe`): the incremental build's caches with one C unit. Without `--exe`
  (`clever c`, `clever check`): the content-hash cache of `Build.Cache` in its default directory
  when `$CLEVER_CACHE` is not set. -/
  cache : Bool := false
  /-- `--no-cache`: the incremental build, and `clever c` and `clever check` (`Build.Cache`),
  read and write no cache. -/
  noCache : Bool := false
  /-- `--jobs N`: parallel C compilations (default: the CPU count). -/
  jobs : Nat := 0
  /-- `--dev`, `--release`, `--asan`: the build profile of the incremental build. -/
  profile : Option String := none
  /-- `--platform P` (with `--exe`): build the executable for another machine (`Cross`). -/
  platform : Option String := none
  /-- `--cleverlibc`: the runtime written in Clever. Direct LLVM has no other; with `--via-c`
  it takes the place of `runtime/clever_io.c`. -/
  cleverlibc : Bool := false
  /-- `--llvm`, `--backend llvm`: direct LLVM. The default of `--exe`, but asked for by name it
  never gives way to C (`Opts.forcesLLVM`). -/
  llvm : Bool := false
  /-- `--keep-ll` (with `--exe`): keep the LLVM IR beside the executable. -/
  keepLL : Bool := false
  /-- `--cpu C` (direct LLVM): the x86-64 level the program needs (`Backend.C.x86Cpus`). -/
  cpu : Option String := none
  /-- `--backend X` for an X that is none. -/
  badBackend : Option String := none
  /-- `--cgu N` (with `--exe`): number of parallel LLVM codegen units (`none` = auto). -/
  cgu : Option Nat := none
  /-- `--print-sandbox` (with `--exe`): print the capabilities the build can exercise and the
  kernel sandbox `--sandbox` derives from them, instead of building. -/
  printSandbox : Bool := false

/-- Split `-o path` / `--target t` / `--calls file` / `--no-opt` / `--via-c` options from
positional arguments. -/
def parseOpts (args : List String) : List String × Opts :=
  go args [] {}
where
  go : List String → List String → Opts → List String × Opts
    | "-o" :: p :: rest, pos, o => go rest pos { o with out := some p }
    | "--emit-reflection" :: p :: rest, pos, o => go rest pos { o with reflection := some p }
    | "--target" :: t :: rest, pos, o => go rest pos { o with target := some t }
    | "--calls" :: f :: rest, pos, o => go rest pos { o with calls := some f }
    | "--no-opt" :: rest, pos, o => go rest pos { o with optimize := false }
    | "--via-c" :: rest, pos, o => go rest pos { o with viaC := true }
    | "--direct" :: rest, pos, o => go rest pos { o with direct := true }
    | "--use-proofs" :: m :: rest, pos, o => go rest pos { o with useProofs := some m }
    | "--check-elisions" :: rest, pos, o => go rest pos { o with checkElisions := true }
    | "--require-noabort" :: rest, pos, o => go rest pos { o with requireNoabort := true }
    | "--verify" :: rest, pos, o => go rest pos { o with verify := true }
    | "--count-checks" :: rest, pos, o => go rest pos { o with countChecks := true }
    | "--check-stack" :: rest, pos, o => go rest pos { o with checkStack := true }
    | "--caps=host" :: rest, pos, o => go rest pos { o with host := { o.host with caps := true } }
    | "--caps=model" :: rest, pos, o => go rest pos { o with host := { o.host with caps := false } }
    | "--trap=return" :: rest, pos, o => go rest pos { o with host := { o.host with trapReturn := true } }
    | "--trap=abort" :: rest, pos, o => go rest pos { o with host := { o.host with trapReturn := false } }
    | "--heap=host" :: rest, pos, o => go rest pos { o with host := { o.host with heapHost := true } }
    | "--heap=builtin" :: rest, pos, o => go rest pos { o with host := { o.host with heapHost := false } }
    | "--freestanding" :: rest, pos, o => go rest pos { o with host := { o.host with freestanding := true } }
    | "--no-zeroize-secrets" :: rest, pos, o => go rest pos { o with host := { o.host with zeroize := false } }
    | "--zeroize-secrets" :: rest, pos, o => go rest pos { o with host := { o.host with zeroize := true } }
    | "--dit" :: rest, pos, o => go rest pos { o with host := { o.host with dit := true } }
    | "--sandbox" :: rest, pos, o => go rest pos { o with host := { o.host with sandbox := true } }
    | "--print-sandbox" :: rest, pos, o => go rest pos { o with printSandbox := true }
    | "--clock" :: s :: rest, pos, o =>
      go rest pos { o with clock := (Driver.parseNat? s).getD o.clock }
    | "--exe" :: rest, pos, o => go rest pos { o with exe := true }
    | "--backend" :: "natir" :: rest, pos, o
    | "--backend=natir" :: rest, pos, o
    | "--natir" :: rest, pos, o => go rest pos { o with natir := true }
    | "--keep-natir" :: rest, pos, o => go rest pos { o with keepNatir := true }
    | "--keep-c" :: rest, pos, o => go rest pos { o with keepC := true }
    | "--split-units" :: rest, pos, o => go rest pos { o with splitUnits := true }
    | "--cache" :: rest, pos, o => go rest pos { o with cache := true }
    | "--no-cache" :: rest, pos, o => go rest pos { o with noCache := true }
    | "--jobs" :: n :: rest, pos, o => go rest pos { o with jobs := (Driver.parseNat? n).getD o.jobs }
    | "--dev" :: rest, pos, o => go rest pos { o with profile := some "dev" }
    | "--release" :: rest, pos, o => go rest pos { o with profile := some "release" }
    | "--asan" :: rest, pos, o => go rest pos { o with profile := some "asan" }
    | "--llvm" :: rest, pos, o | "--backend" :: "llvm" :: rest, pos, o
    | "--backend=llvm" :: rest, pos, o => go rest pos { o with llvm := true }
    | "--backend" :: "c" :: rest, pos, o | "--backend=c" :: rest, pos, o => go rest pos { o with viaC := true }
    | "--backend" :: b :: rest, pos, o => go rest pos { o with badBackend := some b }
    | "--keep-ll" :: rest, pos, o => go rest pos { o with keepLL := true }
    | "--cgu" :: n :: rest, pos, o => go rest pos { o with cgu := Driver.parseNat? n }
    | "--cleverlibc" :: rest, pos, o => go rest pos { o with cleverlibc := true }
    | "--cpu" :: c :: rest, pos, o =>
      go rest pos { o with cpu := some c, host := { o.host with x86Level := Backend.C.x86LevelOf (some c) } }
    | "--platform" :: p :: rest, pos, o => go rest pos { o with platform := some p }
    | "--root" :: d :: rest, pos, o => go rest pos { o with root := some d }
    | "--net" :: f :: rest, pos, o => go rest pos { o with net := some f }
    | "--env" :: kv :: rest, pos, o =>
      let k := (kv.splitOn "=").headD ""
      go rest pos { o with env := o.env ++ [(k, (kv.drop (k.length + 1)).toString)] }
    | "--" :: rest, pos, o => (pos, { o with progArgs := rest })
    | "--stats" :: rest, pos, o => go rest pos { o with stats := true }
    | "-g" :: rest, pos, o => go rest pos { o with debug := true }
    | "--link" :: f :: rest, pos, o => go rest pos { o with links := o.links ++ [f] }
    | "--seed" :: s :: rest, pos, o =>
      go rest pos { o with seed := (Driver.parseNat? s).getD o.seed }
    | "--opt-off" :: ps :: rest, pos, o =>
      go rest pos { o with optOff := o.optOff ++ (ps.splitOn ",").filter (· != "") }
    | a :: rest, pos, o =>
      if a.startsWith "--interp=" then go rest pos { o with interp := some (a.drop 9).toString }
      else if a.startsWith "--tv=" then go rest pos { o with tv := some (a.drop 5).toString }
      else if a.startsWith "--backend=" then go rest pos { o with badBackend := some (a.drop 10).toString }
      else if a.startsWith "--cgu=" then go rest pos { o with cgu := Driver.parseNat? (a.drop 6).toString }
      else go rest (pos ++ [a]) o
    | [], pos, o => (pos, o)

/-! ## The backend of a native executable

`clever c F --exe` and `clever build` make an executable by direct LLVM and `cleverlibc`.
`--via-c` (`--backend c`) takes C and the C compiler instead, and so does an option only that
route has (`Opts.needsC`), unless LLVM was asked for by name: then the two are an error. -/

/-- Is LLVM asked for by name, or by an option only it has? -/
def Opts.forcesLLVM (o : Opts) : Bool := o.llvm || o.keepLL || o.cgu.isSome || o.cpu.isSome

/-- The options given that direct LLVM and `cleverlibc` do not have. -/
def Opts.needsC (o : Opts) : List String :=
  let on (b : Bool) (n : String) := if b then [n] else []
  on (!o.links.isEmpty) "--link" ++ on (o.profile == some "asan") "--asan" ++ on o.debug "-g" ++
  on o.keepC "--keep-c" ++ on o.splitUnits "--split-units" ++ on o.host.caps "--caps=host" ++
  on o.host.trapReturn "--trap=return" ++ on o.host.heapHost "--heap=host" ++ on o.host.dit "--dit" ++
  on o.checkElisions "--check-elisions" ++ on o.countChecks "--count-checks"

/-- LLVM by name (`flag`) with options that need C. -/
def llvmConflict (flag : String) (needsC : List String) : String :=
  s!"clever: {flag} is of the LLVM backend, which does not support {", ".intercalate needsC}; use --backend c (or --via-c) instead"

/-- The option that asks for LLVM, for messages. -/
def Opts.llvmFlag (o : Opts) : String :=
  if o.llvm then "--llvm" else if o.keepLL then "--keep-ll" else if o.cgu.isSome then "--cgu" else "--cpu"

/-- The modes of `--tv` (SPEC-v3 §6.12). -/
def tvModes : List String := ["off", "on", "strict", "log"]

/-- The translation validator's mode: `--tv=MODE`, else `$CLEVER_TV`, else `on`. -/
def Opts.tvMode (o : Opts) : IO String := do
  pure (o.tv.getD ((← IO.getEnv "CLEVER_TV").getD "on"))

/-- The optimizer's options of a command line, with the validator's mode `tv`. -/
def Opts.flow (o : Opts) (tv : String) : Flow.Optimize.Options :=
  { checkElisions := o.checkElisions, off := o.optOff, sched := !o.optOff.contains "sched",
    seed := o.seed, debugLines := o.debug,
    validate := tv != "off", tvStrict := tv == "strict", tvLog := tv == "log" }

/-- Does the command line ask for the optimizer? `-g` (SPEC-v3 §6.6) is unoptimized Flow, so
every statement keeps its own code. -/
def Opts.optimizes (o : Opts) : Bool := o.optimize && !o.debug

end Clever.Cli
