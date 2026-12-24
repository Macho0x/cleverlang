import Clever.Driver
import Clever.Backend.Sandbox
import Clever.Proof.Prove
import Clever.Flow.NoAbort
import Clever.Hash.Canon
import Clever.Trust.Json
import Clever.Trust.Legalize

/-!
# Clever.Trust.Report — the per-build trust report (SPEC-v3 §6.1)

`clever trust F.clv [--target c|wasm] [--use-proofs M] [--json] [--no-env]`,
and the same report written by `clever c` / `clever wasm` with `--trust-report PATH`
(JSON when `PATH` ends in `.json`).

The report is a list of rows under the five headings of DESIGN §13 and SPEC-v1 §12:

* `build` and `target`: the Core hash of the program (§6.4, `Hash.programHash`), the
  compiler's identity, the route and the limits it was built with;
* `proven`: laws whose manifest entry (`--use-proofs`) is for this code and checked
  (statements about the model: no resource traps, program fragment opaque), checks the
  optimizer removed by proof, `@noabort` obligations, Mono instances (whose `.mono`
  theorems are checked with the model), legalization rewrites with a lemma;
* `checked`: the trap sites left in the build, by reason; scheduled regions validated;
* `tested`: the passes and printers the build used (differential testing, never proof),
  legalization rewrites without a lemma, the heap runtime;
* `assumed`: laws not proven, extern contracts, capability refinements, host
  obligations of the exports, the `extern.*` axioms laws rest on, hardware intrinsics;
* `trusted`: the trusted base, itemised with tool identities (Lean kernel and compiler,
  the C compiler, wasm-ld, the runtimes, the CPU);
* `size`: the code size of the linked output, when the command produced one.

A row appears only when the build uses the component. The report is deterministic (no
timestamps, everything sorted or in source order). Tool identities depend on the machine;
`--no-env` leaves them out (the golden reports under `tests/trust/` use it), and leaves
out the size, which depends on the C compiler.

After the rows the text form keeps the per-function blocks of SPEC-v1 §12; `--json`
gives every row with its items and the same blocks as objects.

Owner: `trust`. The v1 report (`Proof.cmdTrust`) moved here.
-/

namespace Clever.Trust

open Clever.Proof
open Clever.Backend.LeanModel (modelParts)

/-! ## Routes and builds -/

/-- What a report is about: the native C route or the LLVM wasm route (the consensus route,
SPEC-v3 §0.4). -/
inductive Route where
  | c | wasmC
  deriving BEq, Inhabited

def Route.ofString? : String → Option Route
  | "c" => some .c
  | "wasm" | "wasm-c" => some .wasmC
  | _ => none

def Route.name : Route → String
  | .c => "c" | .wasmC => "wasm-c"

def Route.describe : Route → String
  | .c => "c (native; C printed for the host's C compiler)"
  | .wasmC => "wasm-c (consensus route, SPEC-v3 §0.4: wasm32 C linked by clang/LLVM)"

/-- A build plus the module as it was before legalization (for the rewrite accounting of
§6.2). -/
structure Build where
  built : Driver.Built
  preLegal : Flow.Module

/-- The build a route compiles: the same passes as `Driver.compileC`,
`Driver.compileWasmC`, keeping what the report needs. -/
def build (core : Core.Program) (r : Route) (optimize : Bool)
    (proven : List (String × Nat × String)) (opts : Flow.Optimize.Options) :
    Except String Build := do
  match r with
  | .c =>
    let b ← Driver.buildFlow core .c optimize proven opts
    pure { built := b, preLegal := b.module }
  | .wasmC =>
    -- `Driver.toFlowWasmC`, with the optimizer's log
    let (m, notes) ← Flow.Lower.lowerProgramWith core (optimize && opts.on "expand") false
      optimize (if optimize then proven else [])
    let (m, elisions, linear) ← if optimize then Flow.Optimize.optimizeFull m false (Driver.wasmOpts m opts)
      else pure (m, [], {})
    let pre := m
    let m ← Flow.Legalize.legalizeWasmC m
    let m ← if optimize then Flow.Optimize.cleanup m else pure m
    let m := if optimize then Flow.StackSlots.run m else m
    pure { built := { module := m, notes, elisions, linear }, preLegal := pre }

/-! ## Facts about a module -/

partial def anyInst (p : Flow.Inst → Bool) (xs : List Flow.Inst) : Bool := xs.any fun i =>
  p i || match i with
    | .block _ b | .loop _ b => anyInst p b
    | .ite _ t e => anyInst p t || anyInst p e
    | .switch _ _ as d => as.any (anyInst p ·.2) || anyInst p d
    | _ => false

def Flow.Module.anyInst (m : Flow.Module) (p : Flow.Inst → Bool) : Bool :=
  m.funcs.any fun f => Clever.Trust.anyInst p f.body

def usesHeap (m : Flow.Module) : Bool :=
  Flow.Module.anyInst m fun
    | .halloc .. | .hfree .. | .hrealloc .. | .arenaEnter .. | .arenaExit .. => true
    | _ => false

def usesPar (m : Flow.Module) : Bool :=
  Flow.Module.anyInst m fun | .par .. => true | _ => false

def reasonName : Flow.TrapReason → String
  | .overflow => "overflow" | .divByZero => "div" | .outOfBounds => "bounds"
  | .badShift => "shift" | .unreachable => "unreachable" | .contract => "precondition"
  | .overlap => "overlap" | .measure => "measure" | .recMeasure => "recursion measure"
  | .unwrap => "unwrap" | .outOfMemory => "out of memory" | .deadlock => "deadlock"
  | .boundary => "boundary" | .stackOverflow => "stack overflow"

/-- `overflow 3, bounds 2` in first-occurrence order; `none` for nothing. -/
def countBy (xs : List String) : String :=
  let names := xs.eraseDups
  if names.isEmpty then "none"
  else ", ".intercalate (names.map fun n => s!"{n} {(xs.filter (· == n)).length}")

def countJ (xs : List String) : J :=
  .obj (xs.eraseDups.map fun n => (n, .num (xs.filter (· == n)).length))

/-! ## Environment: tool identities -/

/-- The identities that depend on the machine (`--no-env` leaves them out). -/
structure Env where
  compiler : String
  /-- The C compiler: its `--version` line and the SHA-256 of its binary. -/
  cc : Option (String × String × String) := none
  /-- The linker clang runs for wasm32 (`-print-prog-name=wasm-ld`): its path and hash. -/
  ld : Option (String × String) := none

/-- SHA-256 of a file: `sha256sum` or `shasum -a 256` when present (fast), otherwise
`Proof.Sha256` (the same function, slow on a compiler binary). -/
def fileSha (path : String) : IO String := do
  for (cmd, args) in [("sha256sum", #[path]), ("shasum", #["-a", "256", path])] do
    try
      let o ← IO.Process.output { cmd, args }
      if o.exitCode == 0 then
        let h := (o.stdout.splitOn " ").headD ""
        if h.length == 64 then return h
    catch _ => pure ()
  return Sha256.hex (← IO.FS.readBinFile path)

/-- The resolved path of a command on `PATH`. -/
def which (cmd : String) : IO (Option String) := do
  try
    let o ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v \"$0\"", cmd] }
    let p := o.stdout.trimAscii.toString
    if o.exitCode != 0 || p.isEmpty then return none
    let r ← IO.FS.realPath p
    return some r.toString
  catch _ => return none

/-- `clang version 21.0.0 ...`: the first line of `cc --version`, and its binary's hash. -/
def ccIdentity (cc : String) : IO (Option (String × String × String)) := do
  try
    let path ← match ← which cc with
      | some p => pure p
      | none => return none
    let o ← IO.Process.output { cmd := path, args := #["--version"] }
    let line := ((o.stdout.splitOn "\n").headD "").trimAscii.toString
    return some (cc, line, ← fileSha path)
  catch _ => return none

/-- The `wasm-ld` that `cc` runs, and its hash. -/
def ldIdentity (cc : String) : IO (Option (String × String)) := do
  try
    let o ← IO.Process.output { cmd := cc, args := #["-print-prog-name=wasm-ld"] }
    let p := o.stdout.trimAscii.toString
    if o.exitCode != 0 || p.isEmpty then return none
    let some path ← which p | return none
    return some (path, ← fileSha path)
  catch _ => return none

def envOf (cc : String) (wasm : Bool) : IO Env := do
  let app ← IO.appPath
  pure { compiler := ← fileSha app.toString, cc := ← ccIdentity cc,
         ld := ← if wasm then ldIdentity cc else pure none }

/-! ## Wasm code size -/

def readLeb (b : ByteArray) (i : Nat) : Nat × Nat := Id.run do
  let mut n := 0
  let mut sh := 0
  let mut j := i
  while j < b.size do
    let x := b.get! j
    n := n + (x.toNat % 128) * 2 ^ sh
    sh := sh + 7
    j := j + 1
    if x < 128 then break
  return (n, j)

/-- Bytes of the code section (id 10) of a wasm binary. -/
def wasmCodeSize (b : ByteArray) : Option Nat := Id.run do
  if b.size < 8 then return none
  let mut i := 8
  while i < b.size do
    let id := b.get! i
    let (len, j) := readLeb b (i + 1)
    if id == 10 then return some len
    i := j + len
  return none

/-! ## The report -/

structure Row where
  sec   : String
  label : String
  text  : String
  items : List J := []

structure Input where
  file      : String
  core      : Core.Program
  route     : Route
  build     : Build
  /-- The `--use-proofs` manifest: its path and its text. -/
  manifest  : Option (String × String) := none
  env       : Option Env := none
  optimize  : Bool := true
  /-- Code size of the linked output, when the command produced one. -/
  size      : Option (String × Nat) := none
  /-- The host-build options (SPEC-v3 §2.4, §4.6). -/
  host      : Backend.C.HostOpts := {}
  /-- The combined source text the program was elaborated from (for `source_sha256` verification
  of Clever kernel verdicts and `unsafe fun` / `unsafe { .. }` reporting). -/
  src       : Option String := none
  /-- `--verify`: the manifest was proven again and compared before the build used it. -/
  verified  : Bool := false

/-- Each law of the program with its status from the manifest: `proven`, `proven
(assuming ..)`, `proven-native`, `proven (clever kernel)`, `proven (clever kernel + lean)`,
`unproven`, `failed`, `stale` (the entry is for other code, or a Clever kernel verdict whose
`source_sha256` is missing or mismatches `src`), `missing` (no entry) or `not checked` (no
manifest); and the axioms it uses. -/
def lawStatuses (core : Core.Program) (manifest : Option (String × String))
    (src : Option String := none) :
    List (String × String × List String) :=
  match modelParts core Proof.modelName with
  | .error _ => []
  | .ok parts =>
    match manifest with
    | none => parts.laws.map fun l => (l.name, "not checked", [])
    | some (_, text) =>
      let (ver, recordedSrcHash, entries) := parseManifestFull text
      let kernelSrcOk := !recordedSrcHash.isEmpty &&
        match src with
        | some s => !s.isEmpty && recordedSrcHash == sourceHash s
        | none => true
      (keys ver parts).map fun k =>
        match entries.find? (·.name == k.law.name) with
        | none => (k.law.name, "missing", [])
        | some e =>
          if e.key != k.key then (k.law.name, "stale", [])
          else if isKernelStatus e.status && !kernelSrcOk then (k.law.name, "stale", [])
          else (k.law.name, e.status, e.axioms)

def isProven (st : String) : Bool :=
  st == "proven" || st == "proven-native" || st.startsWith "proven (assuming" ||
    isKernelStatus st

/-- Was this law checked and proven by Lean itself (not only by Clever's kernel, nor failed/unproven)? -/
def isLeanProven (st : String) : Bool :=
  st == "proven" || st == "proven-native" || st.startsWith "proven (assuming"

private def rawOpName : Core.SliceOp → Option String
  | .rawAlloc => some "alloc"
  | .rawFree => some "free"
  | .rawLoad => some "load"
  | .rawStore => some "store"
  | .rawOffset => some "offset"
  | _ => none

mutual
private partial def syntaxUnsafeBlocksE : Syntax.Expr → List Syntax.Expr
  | .call _ "unsafe" [.mk _ none b@(.block ..) _] => b :: syntaxUnsafeBlocksE b
  | .unary _ _ a | .field _ a _ | .tupleField _ a _ | .tryE _ a | .unwrap _ a | .isE _ a .. =>
    syntaxUnsafeBlocksE a
  | .binary _ _ l r | .index _ l r | .elvis _ l r =>
    syntaxUnsafeBlocksE l ++ syntaxUnsafeBlocksE r
  | .call _ _ as | .tyCall _ _ _ as | .vecCons _ _ _ _ as | .bufCons _ _ _ as =>
    as.flatMap fun a => syntaxUnsafeBlocksE a.value
  | .methodCall _ r _ as =>
    syntaxUnsafeBlocksE r ++ as.flatMap fun a => syntaxUnsafeBlocksE a.value
  | .safeMember _ r _ as =>
    syntaxUnsafeBlocksE r ++ (as.getD []).flatMap fun a => syntaxUnsafeBlocksE a.value
  | .ifE _ c t e =>
    syntaxUnsafeBlocksE c ++ syntaxUnsafeBlocksE t ++ (e.map syntaxUnsafeBlocksE |>.getD [])
  | .whenE _ arms e =>
    arms.flatMap (fun a => syntaxUnsafeBlocksE a.cond ++ syntaxUnsafeBlocksE a.body) ++
      (e.map syntaxUnsafeBlocksE |>.getD [])
  | .whenS _ s arms e =>
    syntaxUnsafeBlocksE s ++ arms.flatMap (fun a => syntaxUnsafeBlocksE a.body) ++
      (e.map syntaxUnsafeBlocksE |>.getD [])
  | .block _ ss | .lambda _ _ ss => ss.flatMap syntaxUnsafeBlocksS
  | .arena _ b => syntaxUnsafeBlocksE b
  | .arrayLit _ es | .tuple _ es | .strLit _ _ es => es.flatMap syntaxUnsafeBlocksE
  | .arrayRepeat _ e _ => syntaxUnsafeBlocksE e
  | .parReduce _ _ g _ srcs b =>
    (g.map syntaxUnsafeBlocksE |>.getD []) ++
      srcs.flatMap (fun c => syntaxUnsafeBlocksE c.src ++ syntaxUnsafeBlocksE c.size) ++
      syntaxUnsafeBlocksE b
  | _ => []

private partial def syntaxUnsafeBlocksLV : Syntax.LValue → List Syntax.Expr
  | .var .. => []
  | .index _ b i => syntaxUnsafeBlocksLV b ++ syntaxUnsafeBlocksE i
  | .field _ b _ => syntaxUnsafeBlocksLV b

private partial def syntaxUnsafeBlocksS : Syntax.Stmt → List Syntax.Expr
  | .valDecl _ _ _ e | .varDecl _ _ _ e | .expr _ e | .valTuple _ _ e => syntaxUnsafeBlocksE e
  | .assign _ lv _ e => syntaxUnsafeBlocksLV lv ++ syntaxUnsafeBlocksE e
  | .ret _ e => (e.map syntaxUnsafeBlocksE |>.getD [])
  | .forRange _ _ _ lo hi b | .lanesFor _ _ _ _ lo hi b =>
    syntaxUnsafeBlocksE lo ++ syntaxUnsafeBlocksE hi ++ b.flatMap syntaxUnsafeBlocksS
  | .forChunks _ _ _ srcs b =>
    srcs.flatMap (fun c => syntaxUnsafeBlocksE c.src ++ syntaxUnsafeBlocksE c.size) ++
      b.flatMap syntaxUnsafeBlocksS
  | .whileLoop _ c m b =>
    syntaxUnsafeBlocksE c ++ (m.map syntaxUnsafeBlocksE |>.getD []) ++ b.flatMap syntaxUnsafeBlocksS
  | .forIn _ _ s b => syntaxUnsafeBlocksE s ++ b.flatMap syntaxUnsafeBlocksS
  | .brk _ => []
end

private def syntaxFunBodyBlocks : Syntax.FunBody → List Syntax.Expr
  | .expr e => syntaxUnsafeBlocksE e
  | .block _ ss => ss.flatMap syntaxUnsafeBlocksS
  | .none => []

private partial def syntaxUnsafeDecls (ds : List Syntax.Decl) : List String × List (String × Nat) :=
  let rec visitFun (name : String) (fd : Syntax.FunDecl)
      (acc : List String × List (String × Nat)) : List String × List (String × Nat) :=
    let (uf, ub) := acc
    let uf := if fd.isUnsafe && !uf.contains name then uf ++ [name] else uf
    let bs := syntaxFunBodyBlocks fd.body
    let ub := if bs.isEmpty then ub else ub ++ [(name, bs.length)]
    (uf, ub)
  let rec go (acc : List String × List (String × Nat)) : List Syntax.Decl → List String × List (String × Nat)
    | [] => acc
    | d :: rest =>
      let acc := match d with
        | .func fd => visitFun fd.name fd acc
        | .data dd => (dd.capMembers ++ dd.actorMembers ++ dd.members).foldl
            (fun a fd => visitFun s!"{dd.name}${fd.name}" fd a) acc
        | .enum ed => ed.members.foldl (fun a fd => visitFun s!"{ed.name}${fd.name}" fd a) acc
        | .trait td => td.methods.foldl (fun a fd => visitFun s!"{td.name}.{fd.name}" fd a) acc
        | .impl im => im.methods.foldl (fun a fd => visitFun s!"{im.trait}.{fd.name}" fd a) acc
        | .module _ _ _ sub => go acc sub
        | _ => acc
      go acc rest
  go ([], []) ds

/-- Unsafe code summary of the build (SPEC-v3 §11.4): `unsafe fun` declarations, `unsafe { .. }`
blocks, `RawPtr` operations, and `Buf.resizeUninit` calls. -/
private structure UnsafeUsage where
  unsafeFuns    : List String := []
  unsafeBlocks  : List (String × Nat) := []
  rawOps        : List String := []
  rawOpFuns     : List String := []
  resizeUninit  : List String := []

private def collectUnsafeUsage (core : Core.Program) (src : Option String) : UnsafeUsage := Id.run do
  let mut rawOps : List String := []
  let mut rawOpFuns : List String := []
  let mut resizeUninit : List String := []
  for f in core.funcs ++ core.generics do
    let (ops, hasUninit) := f.codeExprs.foldl (fun (acc : List String × Bool) e =>
      Core.foldExpr (fun (os, ru) x => match x with
        | .sliceOp _ _ op _ _ _ =>
          let os := match rawOpName op with
            | some nm => if os.contains nm then os else os ++ [nm]
            | none => os
          (os, ru || op == .bufResizeUninit)
        | _ => (os, ru)) acc e) ([], false)
    unless ops.isEmpty do
      if !rawOpFuns.contains f.name then rawOpFuns := rawOpFuns ++ [f.name]
      for o in ops do
        if !rawOps.contains o then rawOps := rawOps ++ [o]
    if hasUninit && !resizeUninit.contains f.name then
      resizeUninit := resizeUninit ++ [f.name]
  let (unsafeFuns, unsafeBlocks) := match src with
    | some s =>
      if (s.splitOn "unsafe").length > 1 then
        match Driver.parse s with
        | .ok ast => syntaxUnsafeDecls ast.decls
        | .error _ => ([], [])
      else ([], [])
    | none => ([], [])
  return { unsafeFuns, unsafeBlocks, rawOps, rawOpFuns, resizeUninit }

/-- Does Flow code use a signed op (SPEC-v2 §2.4)? Its C relies on clang's two's-complement
conversions and arithmetic `>>`. -/
partial def usesSigned (xs : List Flow.Inst) : Bool := xs.any fun
  | .bin _ op _ _ _ => op.isSigned
  | .sext .. => true
  | .block _ b | .loop _ b => usesSigned b
  | .ite _ t e => usesSigned t || usesSigned e
  | .switch _ _ as d => as.any (usesSigned ·.2) || usesSigned d
  | _ => false

def mib (n : Nat) : String :=
  if n % (1024 * 1024) == 0 then s!"{n / (1024 * 1024)} MiB"
  else if n % 1024 == 0 then s!"{n / 1024} KiB" else s!"{n} B"

/-! ## What the build uses

SPEC-v3 §6.1: a row appears only when the build uses the component. A program that imports
one `std` module has all of `std` (its externs, capability classes, laws and functions) in its
Core; the report shows only what the program's own code reaches. -/

/-- Where a declaration is: its file, its line there, and whether it is the program's own (in
the entry file, or a file of the root package) rather than a dependency's, `std`'s or a
prelude's. -/
structure Place where
  file : String
  line : Nat
  own  : Bool
  deriving Inhabited

/-- The words and single symbols of a text (`\n` kept, other blanks dropped). -/
def textTokens (text : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut w := ""
  for c in text.toList do
    if c.isAlphanum || c == '_' then w := w.push c
    else
      if !w.isEmpty then out := out.push w; w := ""
      if c == '\n' || !c.isWhitespace then out := out.push (String.singleton c)
  if !w.isEmpty then out := out.push w
  return out

/-- The names a text declares: the identifier after `fun` (after its type parameters,
`fun <T> f`; `A` of `fun A.m`), `data`, `class`, `enum`, `trait`, `law`, `record`, `object` or
`instance`; the identifiers of an `impl` line; and for `@derive(Eq, Show)` on a type `P`,
the instance keys `Eq<P` and `Show<P` (`instKey`). Enough to tell which file a declaration's
position is in (`Files.place`); not a parser. -/
def declWords (text : String) : Std.HashSet String := Id.run do
  let kws := ["fun", "data", "class", "enum", "trait", "law", "record", "object", "instance"]
  let toks := textTokens text
  let mut h : Std.HashSet String := {}
  let mut derives : List String := []
  let mut i := 0
  while i < toks.size do
    let t := toks[i]!
    if t == "@" && toks[i+1]? == some "derive" && toks[i+2]? == some "(" then
      -- the traits up to the closing parenthesis, for the type the next keyword declares
      let mut j := i + 3
      while j < toks.size && toks[j]! != ")" do
        if (toks[j]!.front).isAlpha then derives := toks[j]! :: derives
        j := j + 1
      i := j
    else if kws.contains t then
      -- skip the type parameters of `fun <T> f`
      let mut j := i + 1
      if toks[j]? == some "<" then
        let mut depth := 0
        while j < toks.size do
          if toks[j]! == "<" then depth := depth + 1
          if toks[j]! == ">" then depth := depth - 1
          j := j + 1
          if depth == 0 then break
      if let some n := toks[j]? then
        if (n.front).isAlpha || n.front == '_' then
          h := h.insert n
          if t != "fun" && t != "law" then
            for d in derives do h := h.insert (d ++ "<" ++ n)
            derives := []
      i := j
    else if t == "impl" then
      let mut j := i + 1
      while j < toks.size && toks[j]! != "{" && toks[j]! != "\n" do
        h := h.insert toks[j]!
        j := j + 1
      i := j
    else i := i + 1
  return h

/-- The names a text declares as module-template instances (`instance Fp = PastaField(..)`):
their functions have the positions of the template's lines, which may be in another file. -/
def instanceWords (text : String) : Std.HashSet String := Id.run do
  let mut h : Std.HashSet String := {}
  for l in text.splitOn "\n" do
    let t := l.trimAsciiStart.toString
    if t.startsWith "instance " then
      let n := String.ofList ((t.drop 9).toString.toList.takeWhile fun c => c.isAlphanum || c == '_')
      unless n.isEmpty do h := h.insert n
  return h

/-- A file of the build: its first line in the combined source, its line count, its path,
whether it is the program's own, and the names it declares. -/
structure FileSpan where
  start : Nat
  lines : Nat
  path : String
  own : Bool
  decls : Std.HashSet String

/-- The files of a build (`Pkg.segments`; the entry first), and the compiler's preludes
(`Driver.withPrelude` and the rest), whose declarations keep the positions of their own text. -/
structure Files where
  files : List FileSpan := []
  preludes : List (String × Std.HashSet String) := []
  /-- Module-template instances, and whether the program's own files declare them. -/
  instances : Std.HashMap String Bool := {}
  deriving Inhabited

def Files.ofSrc (file : String) (src : Option String) : Files :=
  let preludes := [("hw", Driver.hwPrelude), ("gpu", Driver.gpuPrelude), ("text", Driver.textPrelude),
    ("ord", Driver.ordPrelude), ("ord_text", Driver.ordTextPrelude), ("show", Driver.showPrelude),
    ("codec", Driver.codecPrelude), ("json", Driver.jsonPrelude), ("io", Driver.ioPrelude),
    ("unsafe", Driver.unsafePrelude), ("mmio", Driver.mmioPrelude)].map fun (n, t) =>
      (s!"Clever/Prelude/{n}.clvr", declWords t)
  match src with
  | some s =>
    if !Pkg.isCombined s then
      { files := [{ start := 1, lines := (s.splitOn "\n").length, path := file, own := true, decls := declWords s }],
        preludes, instances := (instanceWords s).fold (fun h n => h.insert n true) {} }
    else
      let (segs, _) := Pkg.segments s
      let rootPkg := ((segs.find? (·.isEntry)).map (·.pkg)).getD ""
      let isOwn (g : Pkg.Seg) := g.isEntry || (!rootPkg.isEmpty && g.pkg == rootPkg && g.pkg != "std")
      { files := segs.map fun g =>
          { start := g.start, lines := (g.text.splitOn "\n").length,
            path := if g.isEntry then file else g.path, own := isOwn g, decls := declWords g.text },
        preludes,
        instances := segs.foldl (fun h g => (instanceWords g.text).fold (fun h n =>
          h.insert n (isOwn g || h.getD n false)) h) {} }
  | none => { preludes }

/-- The instance a trait member's name is of: `Eq<P` for `Eq.eq<P>`, `Eq.reflexive<P>` or
`Eq.eq<P<U8>>` (the trait and the head of the type), matched against `@derive` (`declWords`). -/
def instKey (n : String) : String :=
  let n := ((n.splitOn "::").getLast?).getD n
  match n.splitOn "<" with
  | tr :: rest@(_ :: _) =>
    let ty := String.ofList (("<".intercalate rest).toList.takeWhile fun c => c.isAlphanum || c == '_')
    ((tr.splitOn ".").headD tr) ++ "<" ++ ty
  | _ => ""

/-- The source name a Core name comes from: `A` of a method `A$m`, `Eq` of `Eq.eq<U64>`,
`pick` of an instance `pick<U64>`, `f` of a dependency's `pkg::file::f`. -/
def sourceWord (n : String) : String :=
  let n := ((n.splitOn "::").getLast?).getD n
  String.ofList (n.toList.takeWhile fun c => c != '$' && c != '.' && c != '<' && c != ':')

/-- Where the declaration `name` at combined-source line `line` is: the file whose lines hold
`line` when that file declares the name; else the prelude that does (the prelude's line);
else the compiler made it (a map instance, a derived impl...). -/
def Files.place (fs : Files) (name : String) (line : Nat) : Place :=
  let w := sourceWord name
  let notInFile : Place := match fs.preludes.find? (·.2.contains w) with
    | some (p, _) => { file := p, line, own := false }
    | none => { file := "generated", line, own := false }
  match fs.files.find? fun f => f.start ≤ line && line < f.start + f.lines with
  | some f =>
    if f.decls.contains w || f.decls.contains (instKey name) then
      { file := f.path, line := line + 1 - f.start, own := f.own }
    else match fs.instances.get? w with
      -- a function of a module-template instance: at the template's line, the program's own
      -- when the instance is declared in its own files
      | some own => { file := f.path, line := line + 1 - f.start, own := own || f.own }
      | none => notInFile
  | none => notInFile

/-- What the build uses: every function the program's own code reaches (its exports,
`main` and every function declared in its own files, through calls in bodies, `requires`,
`ensures`, `decreases`, `@native` alternatives and `models`), and every function the
emitted code calls (`Backend.C.dropUnreachable` of the build's module, so nothing the
build runs is left out). -/
structure Used where
  files : Files
  funcs : Std.HashSet String

def Used.has (u : Used) (f : String) : Bool := u.funcs.contains f

def usedOf (i : Input) : Used := Id.run do
  let core := i.core
  let files := Files.ofSrc i.file i.src
  let live := Backend.C.dropUnreachable i.build.built.module
  let flowNames := live.funcs.map fun g => ((g.name.dropSuffix "$impl").toString)
  let externs := (Backend.C.flatInsts (live.funcs.flatMap (·.body))).filterMap fun
    | .call .extern _ n _ => some n
    | _ => none
  let roots := (core.funcs.filter fun f =>
    f.isExport || f.name == "clever_main" || (files.place f.name f.pos.line).own).map (·.name)
  let mut seen : Std.HashSet String := {}
  let mut todo := roots ++ flowNames ++ externs
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    if let some f := core.findFunc? n then
      let es := f.codeExprs ++ f.ensures.map (·.claim) ++ f.decreases
      todo := es.flatMap Core.Expr.callees ++ f.native.toList ++ f.models.toList ++ todo
  return { files, funcs := seen }

/-- Is law `n` (a `law`, or `f.ensures.k`) about what the build uses: declared in the
program's own files, or about a function the build uses? -/
def Used.law (u : Used) (i : Input) (n : String) : Bool :=
  match i.core.findLaw? n with
  | some l => (u.files.place l.name l.pos.line).own || l.claim.callees.any u.has
  | none =>
    match n.splitOn ".ensures." with
    | [f, _] => u.has f
    | _ =>
      -- a law only the Lean model states for a trait instance (`Eq.lawful<I8>`): used when
      -- a method of that instance is (`Eq.eq<I8>`)
      match n.splitOn "<" with
      | tr :: _ :: _ =>
        let trait := (tr.splitOn ".").headD tr
        let args := (n.drop tr.length).toString
        u.funcs.toList.any fun g => g.startsWith (trait ++ ".") && g.endsWith args
      | _ => true

/-- Is capability refinement `C ⊑ M` used: a member of `C` or `M` is used, or a used host
symbol has a model function in `M` (`Program.worldModels`)? -/
def Used.cap (u : Used) (core : Core.Program) (c m : String) : Bool :=
  u.funcs.toList.any (fun n => n.startsWith (c ++ "$") || n.startsWith (m ++ "$")) ||
    core.worldModels.any fun (sym, model) => u.has sym && model.startsWith (m ++ "$")

/-- The per-function blocks of SPEC-v1 §12: text lines and JSON objects. -/
def functionBlocks (i : Input) (u : Used) (statuses : List (String × String × List String)) :
    List String × List J := Id.run do
  let core := i.core
  let built := i.build.built
  let mut lines : List String := []
  let mut js : List J := []
  for f in core.funcs do
    unless u.has f.name do continue
    -- a function with `requires` is the wrapper `f` and the body `f$impl`
    let mine (g : String) := g == f.name || g == Core.implName f.name
    let flows := built.module.funcs.filter (mine ·.name)
    let remaining := flows.flatMap fun g => (Flow.Optimize.trapSites g.body).map reasonName
    let removed := built.elisions.filter (mine ·.func)
    let checksOut := removed.filter (·.reason != .contract)
    let discharged := removed.filter (·.reason == .contract)
    let assumed := ((built.notes.assumed.filter (mine ·.1)).map (·.2)).eraseDups
    let notUsed := built.notes.notUsed.filter fun (l, _) =>
      (List.range f.ensures.length).any fun k => l == Core.ensuresName f.name k
    let sched := built.sched.filter fun l => mine l.func && l.regions + l.skipped > 0
    if f.ensures.isEmpty && remaining.isEmpty && removed.isEmpty && assumed.isEmpty &&
      sched.isEmpty then continue
    let loc := u.files.place f.name f.pos.line
    lines := lines ++ [s!"function {f.name}  ({loc.file}:{loc.line})"]
    let mut lawsJ : List J := []
    for (e, k) in f.ensures.zipIdx do
      let name := Core.ensuresName f.name k
      let st := ((statuses.find? (·.1 == name)).map (·.2.1)).getD "not checked"
      lines := lines ++ [s!"  laws        {name}  {st}  ({e.text})"]
      lawsJ := lawsJ ++ [.obj [("name", .str name), ("status", .str st), ("text", .str e.text)]]
    lines := lines ++ [s!"  checks      remaining      {countBy remaining}"]
    unless checksOut.isEmpty do
      lines := lines ++
        [s!"              removed        {countBy (checksOut.map fun e => s!"{reasonName e.reason} ({e.by_})")}"]
    unless discharged.isEmpty do
      lines := lines ++
        [s!"  preconds    discharged     {countBy (discharged.map fun e => s!"by {e.by_}")}"]
    unless assumed.isEmpty do
      lines := lines ++ [s!"  assumptions emitted        {"; ".intercalate assumed}"]
    for (l, why) in notUsed do
      lines := lines ++ [s!"              not used       {l}  proven, not used: {why}"]
    for l in sched do
      lines := lines ++ [s!"  schedule    reordered      {l.regions} regions ({l.items} items), validated" ++
        (if l.skipped > 0 then s!"; {l.skipped} over {Flow.Sched.maxRegion} items left as written" else "")]
    js := js ++ [.obj [
      ("name", .str f.name), ("file", .str loc.file), ("line", .num loc.line), ("laws", .arr lawsJ),
      ("remaining", countJ remaining),
      ("removed", .arr (checksOut.map fun e =>
        .obj [("reason", .str (reasonName e.reason)), ("by", .str e.by_)])),
      ("discharged", .arr (discharged.map fun e => .str e.by_)),
      ("assumptions", .arr (assumed.map .str)),
      ("notUsed", .arr (notUsed.map fun (l, why) => .obj [("law", .str l), ("why", .str why)])),
      ("scheduled", .arr (sched.map fun l =>
        .obj [("regions", .num l.regions), ("items", .num l.items), ("skipped", .num l.skipped)]))]]
  return (lines, js)

/-- Was kernel law `n` proved by the word kernel, whose translation from Core is proven
(`Clever/Kernel/FromCoreSound.lean`)? The other kernel laws (over data, and the facts of
derived instances, which have no proof text) went to the data kernel, whose translation is
tested. `core` has no branch hints (`Core.Hints.erase`). -/
def wordTranslated (core : Core.Program) (n : String) : Bool :=
  match core.findLaw? n with
  | some l => l.proof.isSome && (Kernel.FromCore.law core l).isOk
  | none =>
    match n.splitOn ".ensures." with
    | [f, k] => match k.toNat? with
      | some k => (Kernel.FromCore.ensuresLaw core f k).isOk
      | none => false
    | _ => false

/-- The rows of the report. -/
def rows (i : Input) (u : Used) (statuses : List (String × String × List String)) : List Row := Id.run do
  let core := i.core
  let built := i.build.built
  let m := built.module
  let heap := usesHeap m
  let par := usesPar m
  let mut rs : List Row := []
  let add (r : Row) (rs : List Row) : List Row := rs ++ [r]
  -- build and target
  let hashes := Hash.hashProgram core
  rs := add { sec := "build", label := "program", text := s!"sha256:{Hash.programHash hashes}  (Core hash of the program, SPEC-v3 §6.4; `clever hash` per definition)",
              items := [.obj [("hash", .str (Hash.programHash hashes)), ("definitions", .num hashes.length)]] } rs
  if let some e := i.env then
    rs := add { sec := "build", label := "compiler", text := s!"sha256:{e.compiler}",
                items := [.str e.compiler] } rs
  rs := add { sec := "target", label := "route", text := i.route.describe,
              items := [.str i.route.name] } rs
  let hostFlags := (if i.host.caps then ["--caps=host"] else []) ++
    (if i.host.trapReturn then ["--trap=return"] else []) ++ (if i.host.heapHost then ["--heap=host"] else [])
  unless hostFlags.isEmpty do
    rs := add { sec := "target", label := "host build", text := " ".intercalate hostFlags ++ " (SPEC-v3 §2.4, §4.6)",
                items := hostFlags.map .str } rs
  if heap then
    rs := add { sec := "target", label := "limits", text := s!"heap {mib m.limits.heap} (SPEC-v3 §2.5)",
                items := [.obj [("heap", .num m.limits.heap)]] } rs
  -- proven
  let proven := statuses.filter (isProven ·.2.1)
  -- `.mono` theorems are only checked when Lean itself ran and proved at least one law
  -- (not for failed, unproven, stale, missing, or Clever-kernel-only manifests).
  let monoProven := statuses.any fun (_, st, _) => isLeanProven st
  unless proven.isEmpty do
    let ext := proven.filter (·.2.1.startsWith "proven (assuming")
    let native := proven.filter (·.2.1 == "proven-native")
    let kernel := proven.filter (isKernelStatus ·.2.1)
    let kernelNote := if kernel.isEmpty then "" else s!", {kernel.length} by the Clever kernel"
    rs := add { sec := "proven", label := "laws",
                text := s!"{proven.length} (of which {ext.length} assuming extern axioms, {native.length} native{kernelNote}); statements about the model: no resource traps, program fragment opaque",
                items := proven.map fun (n, st, axs) =>
                  .obj [("name", .str n), ("status", .str st), ("axioms", .arr (axs.map .str)),
                        ("about", .str "model")] } rs
    let hintless := Core.Hints.erase core
    let word := kernel.filter fun (n, _, _) => wordTranslated hintless n
    unless word.isEmpty do
      rs := add { sec := "proven", label := "kernel translation",
                  text := s!"{word.length} of the {kernel.length} kernel laws: fromCore preserves the meaning of Core (CoreSem), traps included (Lean: FromCoreSound.law_sound, ensures_sound)",
                  items := word.map fun (n, _, _) => .str n } rs
  let checksOut := built.elisions.filter (·.reason != .contract)
  unless checksOut.isEmpty do
    rs := add { sec := "proven", label := "removed checks",
                text := s!"{checksOut.length} ({countBy (checksOut.map (reasonName ·.reason))})",
                items := checksOut.map fun e =>
                  .obj [("function", .str e.func), ("reason", .str (reasonName e.reason)), ("by", .str e.by_)] } rs
  let discharged := built.elisions.filter (·.reason == .contract)
  unless discharged.isEmpty do
    rs := add { sec := "proven", label := "preconditions",
                text := s!"{discharged.length} discharged at the call site",
                items := discharged.map fun e => .obj [("function", .str e.func), ("by", .str e.by_)] } rs
  let (naLines, _) := Flow.NoAbort.report core m
  let naFailed := naLines.filter fun l => (l.splitOn "FAILED").length > 1
  let naProven := naLines.filter fun l => (l.splitOn "FAILED").length == 1
  unless naProven.isEmpty do
    let strict := naProven.filter fun l => (l.splitOn ": noabort: proven").length > 1
    rs := add { sec := "proven", label := "noabort",
                text := s!"{naProven.length} (excluding resource, boundary and host traps; strict {strict.length})",
                items := naProven.map fun l => .str ((l.drop 12).toString) } rs
  let insts := core.funcs.filter fun f => f.instOf.isSome && u.has f.name
  if !insts.isEmpty && monoProven then
    rs := add { sec := "proven", label := "mono instances",
                text := s!"{insts.length} (`.mono` theorems checked with the model by `clever prove`)",
                items := insts.map fun f => .str f.name } rs
  let leg := match i.route with
    | .c => []
    | .wasmC => Legalize.uses false i.build.preLegal
  let withLemma := leg.filter (·.lemma.isSome)
  unless withLemma.isEmpty do
    rs := add { sec := "proven", label := "legalization",
                text := s!"{withLemma.length} rewrites with a lemma: {", ".intercalate (withLemma.map (·.rewrite))} (the algorithm; its emission as Flow is tested)",
                items := withLemma.map fun u => .obj [("rewrite", .str u.rewrite), ("lemma", .str (u.lemma.getD "")),
                  ("uses", .num u.uses)] } rs
  -- failed obligations
  let failedLaws := statuses.filter (·.2.1 == "failed")
  unless failedLaws.isEmpty do
    rs := add { sec := "failed", label := "laws", text := s!"{failedLaws.length}",
                items := failedLaws.map fun (n, _, _) => .str n } rs
  unless naFailed.isEmpty do
    rs := add { sec := "failed", label := "noabort", text := s!"{naFailed.length}",
                items := naFailed.map fun l => .str ((l.drop 12).toString) } rs
  -- checked
  let sites := m.funcs.flatMap fun f => (Flow.Optimize.trapSites f.body).map reasonName
  rs := add { sec := "checked", label := "trap sites",
              text := if sites.isEmpty then "0" else s!"{sites.length} ({countBy sites})",
              items := [countJ sites] } rs
  -- SPEC-v3 §2.5: the recursive functions of the emitted unit, its stack check points
  let recs := Flow.CallGraph.recursiveNames (Backend.C.dropUnreachable m)
  if i.route == .c && !recs.isEmpty then
    rs := add { sec := "checked", label := "stack checks",
                text := s!"{recs.length} recursive functions compare the stack at entry and trap `stack overflow` (tested; where depends on the build): {", ".intercalate recs}",
                items := recs.map .str } rs
  let sched := built.sched.filter (·.regions > 0)
  unless sched.isEmpty do
    rs := add { sec := "checked", label := "scheduled order",
                text := s!"{(sched.map (·.regions)).sum} regions reordered, each validated against the dependency table at compile time (SPEC-v2 §6)",
                items := sched.map fun l => .obj [("function", .str l.func), ("regions", .num l.regions)] } rs
  -- SPEC-v3 §6.12: the translation validator's verdicts, and what it does not cover
  let tv := built.linear.tv
  let tvOk := tv.filter (·.ok)
  let tvBad := tv.filter (!·.ok)
  let linRechecked := (tv.map (·.linRechecked.length)).sum
  let linAssumed := (tv.map (·.linAssumed.length)).sum
  let linText := if linRechecked == 0 && linAssumed == 0 then
      "linear removals: none"
    else if linAssumed == 0 then
      s!"linear removals: {linRechecked} re-derived (proven certificate checker)"
    else
      s!"linear removals: {linRechecked} re-derived, {linAssumed} assumed from the linear engine's walk (certificate checked, premises not re-derived)"
  unless tv.isEmpty do
    rs := add { sec := "checked", label := "optimizer",
                text := s!"{tvOk.length} of {tv.length} functions: the output refines the input, checked at compile time (SPEC-v3 §6.12); " ++
                  s!"inlining (in {(tv.filter (·.inlining)).length} of {tv.length}; the inliners emit a certificate), " ++
                  "fold, prune, promote, field shadows, zero fills, ghost code: validated (unproved checker, proven value rules); " ++
                  linText,
                items := tv.map fun v => .obj [("function", .str v.func), ("validated", .bool v.ok),
                  ("inlining", .bool v.inlining), ("why", .str v.why), ("inliningWhy", .str v.inlWhy),
                  ("linRechecked", .num v.linRechecked.length), ("linAssumed", .num v.linAssumed.length)] } rs
  unless tvBad.isEmpty do
    rs := add { sec := "tested", label := "not validated",
                text := s!"{tvBad.length} functions the optimizer's validator could not check: " ++
                  ", ".intercalate (tvBad.map (·.func)),
                items := tvBad.map fun v => .obj [("function", .str v.func), ("why", .str v.why)] } rs
  -- tested
  let passes := ["Parser", "Elab"] ++ (if core.caps.isEmpty then [] else ["Caps"]) ++
    ["Effects", "Secrecy"] ++ (if par then ["ParOutline"] else []) ++
    ["Ownership", "Moves"] ++ (if insts.isEmpty then [] else ["Mono"]) ++ ["Lower"] ++
    (if i.optimize then ["Optimize (" ++ (if tv.any (!·.inlining) then "inlining in some functions, " else "") ++
      "loop expansion in Lower" ++ (if tv.any (·.switchFold) then ", switch folding" else "") ++
      ": not validated)"] else []) ++
    (if built.sched.isEmpty then [] else ["Sched"]) ++ ["Legalize"] ++
    (if i.optimize then ["StackSlots"] else []) ++
    [match i.route with
     | .c => "C printer" | .wasmC => "C printer (wasm32)"]
  rs := add { sec := "tested", label := "passes",
              text := ", ".intercalate passes ++ " (differential: interp, c, wasm, lean)",
              items := passes.map .str } rs
  unless proven.isEmpty && !monoProven do
    rs := add { sec := "tested", label := "LeanModel printer",
                text := "links \"proven about the model\" to the code (the model runs every test call)" } rs
  let noLemma := leg.filter (·.lemma.isNone)
  unless noLemma.isEmpty do
    rs := add { sec := "tested", label := "legalization",
                text := s!"{noLemma.length} rewrites without a lemma: {", ".intercalate (noLemma.map (·.rewrite))}",
                items := noLemma.map fun u => .obj [("rewrite", .str u.rewrite), ("uses", .num u.uses)] } rs
  if heap then
    rs := add { sec := "tested", label := "heap runtime",
                text := "refines the model (Flow helpers and allocator; differential and sanitizer builds)" } rs
  -- secret data (SPEC-v1 §9.7): the erasure of this build's entries of secret computations
  let secretLive := Backend.C.dropUnreachable m
  let (secretScrub, secretDit) := Backend.C.secretEntries secretLive i.host (dit := i.route == .c)
  unless m.secretFns.isEmpty do
    let names := (secretLive.funcs.filter fun f =>
      (secretScrub.get? f.name).isSome || secretDit.contains f.name).map (·.name)
    let maxKiB := (secretScrub.fold (fun a _ n => max a n) 0) / 1024
    let erase := if !i.host.zeroize then "off (--no-zeroize-secrets): secret values stay in freed stack memory"
      else if names.isEmpty then "no entry of a secret computation in this build"
      else
        let measured := if i.route == .c && !i.host.freestanding then
            (Backend.C.measuredEntries secretLive secretScrub).size else 0
        let how := if measured == 0 then s!"zero up to {maxKiB} KiB of the stack they used"
          else if measured == names.length then
            s!"zero the stack they used, measured at run time (every function records its stack pointer; on AArch64 and x86-64, elsewhere up to {maxKiB} KiB)"
          else
            s!"zero the stack they used, {measured} of them measured at run time (every function records its stack pointer; on AArch64 and x86-64), the others and other targets up to {maxKiB} KiB"
        s!"{names.length} {if names.length == 1 then "entry" else "entries"} of secret computations {how} when they return (clv_stack_scrub: memset_s / explicit_bzero behind a barrier; not registers, caller memory or deeper frames)"
    rs := add { sec := "tested", label := "secret erasure",
                text := erase ++ "; machine code: `clever secrets F --verify-bin`",
                items := names.map .str } rs
  -- `--sandbox` (Backend.Sandbox): the kernel enforces the capabilities this build can exercise
  if i.host.sandbox || core.netPolicy.isSome then
    let caps := Backend.Sandbox.capsOf m
    let ports := match core.netPolicy with
      | some p =>
        let tcp := if caps.net then [s!"TCP connect {p.connect}, listen {p.listen}"] else []
        -- `read = [..]`: readable beneath, never writable (a path inside the Fs root: exit 70)
        let rd := if p.read.isEmpty then [] else [s!"read-only {p.read}"]
        if tcp.isEmpty && rd.isEmpty then "" else s!" (@sandbox: {"; ".intercalate (tcp ++ rd)})"
      | none => ""
    rs := add { sec := "tested", label := "kernel sandbox",
                text := s!"{", ".intercalate caps.names}{ports}: what main's reachable code can call; the executable installs it before main (macOS Seatbelt, tests/sandbox/run.sh; Linux Landlock + seccomp-bpf, tests/sandbox/linux.sh) and exits 70 if it cannot",
                items := caps.names.map .str } rs
  -- Attribute native operations to the embedded definition, never to a
  -- similarly named user declaration. Use the optimized live call graph.
  if i.route == .c then
    let ops := ((Backend.C.flatInsts (secretLive.funcs.flatMap (·.body))).filterMap fun
      | .call .extern _ n _ =>
        if (core.findFunc? n).any (·.origin == .ioPrelude) then some n else none
      | _ => none).eraseDups
    unless ops.isEmpty do
      rs := add { sec := "trusted", label := "privileged I/O",
                  text := ", ".intercalate ops, items := ops.map .str } rs
      -- The C stack adapters supply short-lived storage. Follow their entry
      -- points too, then walk the private unit without rooting unused exports.
      let roots := ops.map fun
        | "clever_io_print_u64" => "sysio_decimal"
        | "clever_io_read_byte" => "sysio_readByte"
        | "clever_io_random" => "sysio_random"
        | "clever_fs_file_size" | "clever_fs_size" => "sysio_size"
        | "clever_fs_stat" => "sysio_stat"
        | "clever_fs_mtime" => "sysio_mtime"
        | "clever_fs_links" => "sysio_links"
        | "clever_fs_read_link" => "sysio_readLink"
        | "clever_fs_rename" => "sysio_rename"
        | "clever_fs_is_dir" => "sysio_isDir"
        | "clever_fs_set_mode" => "sysio_setMode"
        | "clever_fs_copy_owner" => "sysio_copyOwner"
        | "clever_fs_mkdir" | "clever_fs_remove" => "sysio_mutate"
        | "clever_fs_map_read" => "sysio_mapRead"
        | "clever_net_send_file" => "sysio_sendFile"
        | "clever_net_watch" => "sysio_watch"
        | "clever_net_watch_batch" => "sysio_batch"
        | "clever_net_wait" => "sysio_poll"
        | "clever_fs_move_to" => "sysio_move"
        | "clever_fs_scan_unlink" => "sysio_scanUnlink"
        | "clever_fs_scan_open" | "clever_fs_scan_open_file" => "sysio_scanOpen"
        | "clever_fs_scan_read" | "clever_fs_scan_read_full" => "sysio_scanRead"
        | "clever_fs_scan_read_slim" | "clever_fs_scan_read_names" => "sysio_scanSlim"
        | "clever_fs_scan_read_file" => "sysio_scanReadFile"
        | "clever_fs_scan_close" => "sysio_retire"
        | "clever_fs_entry" => "sysio_collect"
        | n => n
      if let .ok sys := Driver.systemCore Core.Platform.host then
        let leaves := (sys.reach roots).filter (·.startsWith "sysabi_")
        unless leaves.isEmpty do
          rs := add { sec := "trusted", label := "private platform calls",
                      text := ", ".intercalate leaves, items := leaves.map .str } rs
      let assumptions := ["POSIX ABI and syscall results", "valid model and buffer borrows for the duration of each call"] ++
        (if ops.any (·.startsWith "clever_fs_") then ["pinned directory descriptors and kernel no-follow semantics"] else []) ++
        (if ops.any (·.startsWith "clever_net_") then ["socket descriptor ownership and readiness notifications"] else []) ++
        (if ops.any (·.startsWith "clever_io_random") then ["OS entropy unless CLEVER_SEED is set"] else []) ++
        (if ops.any (·.startsWith "clever_jit_") then ["dynamic executable code generation (JIT) and handle-table isolation"] else [])
      rs := add { sec := "assumed", label := "platform I/O",
                  text := ", ".intercalate assumptions, items := assumptions.map .str } rs
  -- assumed
  let notProven := statuses.filter fun (_, st, _) => !isProven st && st != "failed"
  unless notProven.isEmpty do
    rs := add { sec := "assumed", label := "laws",
                text := s!"{notProven.length} not proven ({countBy (notProven.map (·.2.1))})",
                items := notProven.map fun (n, st, _) => .obj [("name", .str n), ("status", .str st)] } rs
  if !insts.isEmpty && !monoProven then
    rs := add { sec := "assumed", label := "mono instances",
                text := s!"{insts.length} (`.mono` theorems not checked: no manifest for this code)",
                items := insts.map fun f => .str f.name } rs
  let externs := core.funcs.filter fun f => f.isExtern && u.has f.name
  unless externs.isEmpty do
    rs := add { sec := "assumed", label := "extern contracts",
                text := s!"{externs.length}: " ++ ", ".intercalate (externs.map fun f =>
                  f.name ++ (match f.models with | some g => s!" models {g}" | none => "")),
                items := externs.map fun f => .obj [("name", .str f.name), ("pure", .bool f.isPure),
                  ("models", match f.models with | some g => .str g | none => .null),
                  ("requires", .arr (f.requires.map (.str ·.text))),
                  ("ensures", .arr (f.ensures.map (.str ·.text)))] } rs
  let caps := core.caps.filter fun (c, mm) => u.cap core c mm
  unless caps.isEmpty do
    rs := add { sec := "assumed", label := "capability refinements",
                text := s!"{caps.length}: " ++ ", ".intercalate (caps.map fun (c, mm) => s!"{c} ⊑ {mm}"),
                items := caps.map fun (c, mm) => .obj [("class", .str c), ("model", .str mm)] } rs
  let hosts := core.funcs.filter fun f => f.isExport && f.params.any (·.mode != .own)
  unless hosts.isEmpty do
    rs := add { sec := "assumed", label := "host obligations",
                text := s!"{hosts.length} exports: valid, non-overlapping buffers; discard `&mut` memory (and the wasm instance) after a trap",
                items := hosts.map fun f => .str f.name } rs
  if i.host.dit && !secretDit.isEmpty then
    rs := add { sec := "assumed", label := "DIT",
                text := s!"{secretDit.size} {if secretDit.size == 1 then "entry sets" else "entries set"} PSTATE.DIT where the CPU has FEAT_DIT; Arm's list of data-independent-time instructions is relied on" } rs
  if i.host.trapReturn then
    let exps := core.funcs.filter (·.isExport)
    rs := add { sec := "assumed", label := "reset after a trap",
                text := s!"{exps.length} exports return a status; after a nonzero one the host calls clv_reset() before the next call (SPEC-v3 §2.4)",
                items := exps.map fun f => .str f.name } rs
  if i.host.caps && !caps.isEmpty then
    let syms := core.funcs.filter fun f => f.isExtern && !f.isPure && u.has f.name
    rs := add { sec := "assumed", label := "host capabilities",
                text := s!"{syms.length} host symbols implement their members' models: " ++ ", ".intercalate (syms.map (·.name)),
                items := syms.map fun f => .str f.name } rs
  -- SPEC-v3 §4.13: `Fs.withMappedFile` lends the mapped memory itself on the C target (the
  -- other hosts lend a copy), so nothing in the program fixes its bytes
  let mapping := core.funcs.filter fun f => u.has f.name && f.body.any (·.callees.contains "clever_fs_map_view")
  unless mapping.isEmpty || i.route != .c do
    rs := add { sec := "assumed", label := "mapped files",
                text := s!"{mapping.length} uses of Fs.withMappedFile: while a file is mapped, no other process " ++
                  "writes it (its bytes would change behind a `&Bytes` the optimizer takes as constant, " ++
                  "checks of them included) or truncates it (a read past its new end is SIGBUS); this program " ++
                  "itself cannot open it for writing meanwhile. Fs.readAt copies instead (SPEC-v3 §4.13)",
                items := mapping.map fun f => .str f.name } rs
  let axs := (statuses.flatMap (·.2.2)).filter (isExternAxiom core) |>.eraseDups
  unless axs.isEmpty do
    rs := add { sec := "assumed", label := "axioms",
                text := s!"{axs.length}: " ++ ", ".intercalate axs, items := axs.map .str } rs
  -- SPEC-v3 §11.4: unsafe code (`unsafe fun`, `unsafe { .. }`, `RawPtr` ops, `resizeUninit`)
  let uu := collectUnsafeUsage core i.src
  unless uu.unsafeFuns.isEmpty && uu.unsafeBlocks.isEmpty && uu.rawOps.isEmpty &&
      uu.resizeUninit.isEmpty do
    let mut parts : List String := []
    unless uu.unsafeFuns.isEmpty do
      parts := parts ++ [s!"{uu.unsafeFuns.length} unsafe fun ({", ".intercalate uu.unsafeFuns})"]
    unless uu.unsafeBlocks.isEmpty do
      let nBlocks := (uu.unsafeBlocks.map (·.2)).sum
      let fnNames := uu.unsafeBlocks.map (·.1)
      parts := parts ++ [s!"{nBlocks} unsafe block(s) in {", ".intercalate fnNames}"]
    unless uu.rawOps.isEmpty do
      parts := parts ++ [s!"RawPtr ops ({", ".intercalate uu.rawOps}) in {", ".intercalate uu.rawOpFuns}"]
    unless uu.resizeUninit.isEmpty do
      parts := parts ++ [s!"resizeUninit in {", ".intercalate uu.resizeUninit}"]
    rs := add { sec := "assumed", label := "unsafe code",
                text := "; ".intercalate parts ++ " (SPEC-v3 §11.4; memory safety and initialization assumed, not proven)",
                items := [.obj [
                  ("unsafeFuns", .arr (uu.unsafeFuns.map .str)),
                  ("unsafeBlocks", .arr (uu.unsafeBlocks.map fun (fn, cnt) =>
                    .obj [("function", .str fn), ("count", .num cnt)])),
                  ("rawPtrOps", .arr (uu.rawOps.map .str)),
                  ("rawPtrFuns", .arr (uu.rawOpFuns.map .str)),
                  ("resizeUninit", .arr (uu.resizeUninit.map .str))]] } rs
  -- SPEC-v1 §8.5: the optimized C build calls each `@native` alternative in place of its
  -- reference; that the two agree is a tested law, not a proof
  let natives := (Core.Native.pairs core).filter (u.has ·.1)
  if i.route == .c && i.optimize && !natives.isEmpty then
    -- the laws of this program that run both bodies (through the functions they call)
    let lawsOf (f g : String) : List String := core.laws.filterMap fun l =>
      let cs := (Core.Recursion.callsOf l.claim).map (·.1)
      if cs.any (Core.Native.reaches core · f) && cs.any (Core.Native.reaches core · g) then some l.name
      else none
    rs := add { sec := "assumed", label := "native alternatives",
                text := s!"{natives.length}: this build calls the alternative, which computes its " ++
                  "reference body (the interpreter, the model, wasm and JS run the reference; tested by the " ++
                  "library's laws and every differential test, SPEC-v1 §8.5): " ++
                  ", ".intercalate (natives.map fun (f, g) => s!"{f} = {g}"),
                items := natives.map fun (f, g) => .obj [("reference", .str f), ("alternative", .str g),
                  ("laws", .arr ((lawsOf f g).map .str))] } rs
  if i.route == .c then
    let hw := core.funcs.filterMap fun f => if u.has f.name then f.hw.bind Prim.Hw.find? else none
    let (qs, cs) := hw.partition (·.query)
    unless cs.isEmpty do
      rs := add { sec := "assumed", label := "intrinsics",
                  text := s!"{cs.length}: the instruction computes its reference body (tests/hw)",
                  items := cs.map fun h => .str (Prim.Hw.trustLine h) } rs
    -- a query (SPEC-v1 §8.2) differs from its reference body by design
    unless qs.isEmpty do
      rs := add { sec := "assumed", label := "hardware queries",
                  text := s!"{qs.length}: answered by the C compiler's target, not by the reference " ++
                    "body that the interpreter, the model and wasm see; proofs cover the reference " ++
                    "answer only (SPEC-v1 §8.2; tests/hw): " ++ ", ".intercalate (qs.map (·.name)),
                  items := qs.map fun h => .str (Prim.Hw.trustLine h) } rs
    -- shared state (SPEC-v3 §10.12): in Flow the lock and the atomics are plain code on one
    -- thread; in C they are a spin lock and `__atomic` builtins, which nothing proves
    let lockedFns := m.funcs.filter fun f =>
      f.name.startsWith "clv$locked$" && f.name != "clv$locked$lock" && f.name != "clv$locked$unlock"
    let atomicFns := m.funcs.filter fun f => f.name.startsWith "clv$atomic$"
    unless lockedFns.isEmpty && atomicFns.isEmpty do
      rs := add { sec := "assumed", label := "shared state",
                  text := s!"{lockedFns.length} locked members, {atomicFns.length} atomic operations: " ++
                    "clv$locked$lock/unlock exclude and order (acquire/release), the C compiler's " ++
                    "__atomic builtins are sequentially consistent (SPEC-v3 §10.12; tested: " ++
                    "ThreadSanitizer, tests/sim)",
                  items := (lockedFns ++ atomicFns).map fun f => .str f.name } rs
  -- trusted
  let mut tr : List (String × String) := []
  let kernelLaws := proven.filter (isKernelStatus ·.2.1)
  let pureKernelLaws := proven.filter (·.2.1 == kernelStatus)
  unless (proven.length == pureKernelLaws.length) && !monoProven do
    tr := tr ++ [("Lean kernel", "checks every proof listed as proven")]
  unless kernelLaws.isEmpty do
    tr := tr ++ [("Clever kernel", s!"checks {kernelLaws.length} laws (SPEC-v3 §9): Lean's verified bit-blaster and LRAT checker, run compiled")]
    let hintless := Core.Hints.erase core
    let word := kernelLaws.filter fun (n, _, _) => wordTranslated hintless n
    let data := kernelLaws.length - word.length
    unless word.isEmpty do
      tr := tr ++ [("CoreSem", s!"the semantics the translation of {word.length} kernel laws is proven against: tested against the interpreter (clever kernel diff), not proven")]
    unless data == 0 do
      tr := tr ++ [("kernel translation", s!"{data} kernel laws over data: Rec.FromCore is tested against the interpreter (clever kernel rec-diff), not proven")]
  let nativeLaws := proven.filter (·.2.1 == "proven-native")
  unless nativeLaws.isEmpty do
    tr := tr ++ [("Lean compiler", s!"bv_decide native: {nativeLaws.length} laws")]
  match i.route with
  | .c =>
    let ccText := match i.env.bind (·.cc) with
      | some (cc, ver, h) => s!"{cc}: {ver} sha256:{h} (as found when the report was written)"
      | none => "the host's C compiler (identity left out: --no-env)"
    tr := tr ++ [("C compiler", ccText)]
    if m.funcs.any (usesSigned ·.body) then
      tr := tr ++ [("C semantics", "signed conversion and `>>` are two's complement (clang)")]
  | .wasmC =>
    let ccText := match i.env.bind (·.cc) with
      | some (cc, ver, h) => s!"{cc}: {ver} sha256:{h}"
      | none => "clang/LLVM with the wasm32 target (identity left out: --no-env)"
    let ldText := match i.env.bind (·.ld) with
      | some (p, h) => s!"{p} sha256:{h}"
      | none => "the linker clang runs (identity left out: --no-env)"
    tr := tr ++ [("clang/LLVM", ccText ++ " (not validated: SPEC-v3 §6.8)"), ("wasm-ld", ldText)]
  let runtimes := (if heap then [if i.host.trapReturn || i.host.heapHost then "clever_heap_host.h" else "clever_heap.h"] else []) ++ (if par then ["clever_rt.c"] else [])
  unless runtimes.isEmpty do
    tr := tr ++ [("runtimes", ", ".intercalate runtimes)]
  if heap && i.route == .c then tr := tr ++ [("libc", "calloc, free, mmap and mprotect")]
  if heap && i.host.heapHost then
    tr := tr ++ [("host allocator", "ext_allocator_malloc_version_1 / ext_allocator_free_version_1 return usable, disjoint blocks")]
  if i.route != .c then
    tr := tr ++ [("wasm engine", "the host engine runs the module as the wasm specification says")]
  if i.route != .c && !recs.isEmpty then
    tr := tr ++ [("engine call stack", s!"ends an unbounded recursion; no stack check in the module: {", ".intercalate recs}")]
  tr := tr ++ [("CPU", "executes the instructions as documented")]
  for (l, t) in tr do
    rs := add { sec := "trusted", label := l, text := t } rs
  -- size
  if let some b := core.codeBudget then
    rs := add { sec := "size", label := "budget", text := s!"{b} B (@budget; checked by `clever c|wasm -o`)",
                items := [.num b] } rs
  if let some (what, n) := i.size then
    rs := add { sec := "size", label := what, text := s!"{n} B", items := [.num n] } rs
  if let some (p, _) := i.manifest then
    let how := if i.verified then "re-verified" else s!"not re-verified: `clever prove --verify {p}`"
    rs := add { sec := "manifest", label := "proofs", text := s!"{p} ({how})" } rs
  return rs

def renderText (rs : List Row) (blocks : List String) : String := Id.run do
  let pad (s : String) (n : Nat) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')
  let mut out := ""
  let mut last := ""
  for r in rs do
    let sec := if r.sec == last then "" else r.sec
    last := r.sec
    out := out ++ pad sec 11 ++ pad r.label 24 ++ " " ++ r.text ++ "\n"
  unless blocks.isEmpty do
    out := out ++ "\n" ++ "\n".intercalate blocks ++ "\n"
  return out

def renderJson (i : Input) (rs : List Row) (blocks : List J) : String :=
  (J.obj [
    ("version", .num 3), ("file", .str i.file), ("target", .str i.route.name),
    ("rows", .arr (rs.map fun r => .obj [("section", .str r.sec), ("label", .str r.label),
      ("text", .str r.text), ("items", .arr r.items)])),
    ("functions", .arr blocks)]).render ++ "\n"

/-- The report as text, or as JSON. -/
def report (i : Input) (json : Bool) : String :=
  let u := usedOf i
  -- the laws of what the build uses (the statuses are of the whole program: its manifest
  -- keys and hash do not change)
  let st := (lawStatuses i.core i.manifest i.src).filter (u.law i ·.1)
  let rs := rows i u st
  let (lines, js) := functionBlocks i u st
  if json then renderJson i rs js else renderText rs lines

end Clever.Trust
