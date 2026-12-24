import Std.Data.HashMap
import Std.Data.HashSet
import Clever.Syntax.Parser
import Clever.Syntax.Parse.Packages
import Clever.Kernel.Script
import Clever.Par

/-!
# Clever.Pkg.Resolve — packages, imports, visibility (SPEC-v3 §8.1, stage PK1)

Owner: `packages`. Pure: works on the **combined source** that `Pkg.Load` (IO) builds, so every
command keeps taking one source string (`Driver.frontend src`).

## The combined source

The entry file's text comes first, unchanged (its positions do not move). Every other file
of the build follows after a marker line, and a last marker describes the entry:

```
<entry file text>
// ---- clever file pkg=crypto deps=- path=lib/crypto/safegcd.clv ----
<text>
// ---- clever entry pkg=crypto deps=- mode=file path=lib/crypto/x25519.clv ----
```

`pkg` is the file's package, `deps` the packages that package lists in `[deps]` (`-` for
none), `mode` is `file` (a program rooted at the entry file) or `package` (`clever build`:
rooted at every file of the entry's package). Each file is lexed on its own and its tokens
are moved to their lines in the combined text, so an error position is a line of the
combined source; `relocate` turns it back into `path:line:col`.

## Names

Every top-level declaration of the program keeps one global name (its *gname*):

* declarations of the **entry file** keep their source name, so a program that is one file
  compiles exactly as before;
* a declaration of any other file is `pkg::name`, a `private` one `pkg::file::name`
  (`file` is the file's stem, and a dotted package `a.b` is written `a/b`, since the later
  passes read `.` in a name as `X.d` or `E.V`); `::` cannot occur in a source name, so no
  gname can clash with a source name;
* an `extern` keeps its source name everywhere: it is a link symbol, and so does a public
  declaration of package `std` (the standard library's names are the language's);
* an extension function or operator `fun R.m` is `<gname of R>$m`, so method lookup (which
  builds `R$m` from the receiver's type) finds it;
* in `package` mode the entry package's non-private declarations keep their source names.

A name written in file `F` of package `P` resolves, in this order, to: a local (parameter,
`val`, `var`, loop variable, type parameter, module member); a declaration of `F` (any
visibility: a `private` declaration shadows the package's); a public or `internal`
declaration of another file of `P`; an explicitly imported declaration; a public
declaration of a package imported with `.*` (visible from two such packages: an error where
used). A name that resolves to none of these is left as written (built-in types,
intrinsics, the `@hw` prelude, variant names), and Elab decides.

Visibility: public by default; `internal` is visible in the package only; `private` in the
file only. Within a package, a public or `internal` name is declared once (across all its
files); `private` names are per file.

## What a program contains

The program is the entry file's declarations (all files of the entry's package in
`package` mode) and every declaration they reach, transitively; an `impl` is kept when its
trait is, and its type is kept or built in, and an extension function or operator when its
receiver type is. Only the root files' `export`s are exports: another file's `export fun` is
an ordinary function of this program. A `law` of another file is not part of the program
and the `proof` of another file's `ensures` is dropped (the claim stays): proofs are checked
where they are written, when that file is built or proved (`clever prove`, `clever update
--review`); laws of dependencies are recorded in the lock (§8.4). `@limits` of another file
is ignored (limits are the entry's).
-/

namespace Clever.Pkg

open Clever (Pos)
open Clever.Syntax
open Clever.Syntax.Parse.Packages (Modifier Header Import)

/-- One file of a combined source. -/
structure Seg where
  path : String
  pkg : String
  /-- The file's module inside its package: its directory below the package's `src/`,
  segments joined by `/`; `""` is the package's root module. -/
  mod : String := ""
  deps : List String
  /-- Line of the combined source that is the file's line 1. -/
  start : Nat
  text : String
  isEntry : Bool := false
  /-- The package's content hash, when the loader recorded it (`hash=`; packages in a
  dependency conflict). -/
  hash : String := ""
  deriving Repr, Inhabited

/-- The package an isolated version `name__<hash8>` is a version of (`Load.collect`). -/
def pkgBase (pkg : String) : String :=
  match pkg.splitOn "__" with
  | [b, h] => if h.length == 8 && h.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then b else pkg
  | _ => pkg

/-- The package an import of `q` names in a file whose `deps=` list is `deps`: `q` itself, or
the isolated version the list maps it to (`q=q__<hash8>`); `none` when `q` is not a dependency. -/
def depTarget (deps : List String) (q : String) : Option String :=
  deps.findSome? fun e =>
    if e == q then some q
    else match e.splitOn "=" with
      | [a, b] => if a == q then some b else none
      | _ => none

def markerPrefix : String := "// ---- clever "

/-- ` mod=a/b` in a marker; nothing for the root module (so a flat package's markers are as
before modules). -/
def modField (mod : String) : String := if mod.isEmpty then "" else s!" mod={mod}"

/-- The marker line for a file. -/
def fileMarker (pkg : String) (deps : List String) (path : String) (hash : Option String := none)
    (mod : String := "") : String :=
  s!"{markerPrefix}file pkg={pkg} deps={if deps.isEmpty then "-" else ",".intercalate deps}{(hash.map (" hash=" ++ ·)).getD ""}{modField mod} path={path} ----"

def entryMarker (pkg : String) (deps : List String) (mode path : String) (mod : String := "") : String :=
  s!"{markerPrefix}entry pkg={if pkg.isEmpty then "-" else pkg} deps={if deps.isEmpty then "-" else ",".intercalate deps} mode={mode}{modField mod} path={path} ----"

/-- The error for `@native` outside the prelude and package `std` (SPEC-v1 §8.5). -/
def nativeReserved : String :=
  "`@native` is reserved for the compiler's prelude and the standard library (package `std`): its claim, that the alternative computes the reference, is assumed (SPEC-v1 §8.5)"

private def matchesAt (b m : ByteArray) (i k : Nat) : Bool :=
  if h : k < m.size then b.get! (i + k) == m[k] && matchesAt b m i (k + 1) else true
termination_by m.size - k

/-- The loop of `markerSpans`: its state is in the arguments, which are not allocated. -/
private partial def markerScan (b m : ByteArray) (i start line : Nat) (marker : Bool)
    (out : Array (Nat × Nat × Nat)) : Array (Nat × Nat × Nat) :=
  if i < b.size then
    let c := b.get! i
    let marker := if i == start && c == 47 then i + m.size ≤ b.size && matchesAt b m i 0 else marker
    if c == 10 then
      markerScan b m (i + 1) (i + 1) (line + 1) false
        (if marker then out.push (start, i, line) else out)
    else markerScan b m (i + 1) start line marker out
  else if marker && start < b.size then out.push (start, b.size, line) else out

/-- The lines of `src` that start with `markerPrefix`: the bytes they span (without the
newline) and their line numbers. (A scan of the bytes: `splitOn` over a whole program, several
times a run, is a measurable part of the front end.) -/
private def markerSpans (src : String) : Array (Nat × Nat × Nat) :=
  markerScan src.toUTF8 markerPrefix.toUTF8 0 0 1 false #[]

private def slice (src : String) (a b : Nat) : String :=
  String.Pos.Raw.extract src ⟨a⟩ ⟨b⟩

def isCombined (src : String) : Bool :=
  (markerSpans src).any fun (a, b, line) =>
    line > 1 && (slice src a b).startsWith (markerPrefix ++ "entry ")

/-- The program marked as consensus code (SPEC-v3 §5.7): `@consensus` added as the last line
of the program's own text, so no position in the user's text moves. In a combined source
that is the entry file's text, which comes before the first marker line (the segment reader
drops anything after the last marker, so `@consensus` there would be lost). -/
def markConsensus (src : String) : String :=
  if !isCombined src then src ++ "\n@consensus\n" else
  match src.splitOn ("\n" ++ markerPrefix) with
  | entry :: rest@(_ :: _) => ("\n" ++ markerPrefix).intercalate ((entry ++ "\n@consensus") :: rest)
  | _ => src

private def field (l key : String) : String :=
  match (l.splitOn s!" {key}=").drop 1 |>.head? with
  | some r =>
    let v := if key == "path" then (r.dropEnd 5).toString else (r.splitOn " ").headD ""
    v
  | none => ""

private def listField (l key : String) : List String :=
  let v := field l key
  if v == "-" || v == "" then [] else v.splitOn ","

/-- The files of a combined source and the build mode (`file` or `package`). -/
def segments (src : String) : List Seg × String := Id.run do
  let mut segs : Array Seg := #[]
  let mut curHdr : Option String := none
  -- where the text after the last marker line starts: its byte and its line
  let mut start := 1
  let mut from_ := 0
  let mut entryText : Option (String × Nat) := none
  let mut mode := "file"
  for (a, b, line) in markerSpans src do
    let l := slice src a b
    let text := if a ≤ from_ then "" else slice src from_ (a - 1)
    match curHdr with
    | none => entryText := some (text, start)
    | some h =>
      segs := segs.push { path := field h "path", pkg := field h "pkg", mod := field h "mod",
                          deps := listField h "deps", start, text, hash := field h "hash" }
    if l.startsWith (markerPrefix ++ "entry ") then
      let (t, s) := entryText.getD ("", 1)
      let pkg := field l "pkg"
      mode := field l "mode"
      segs := #[{ path := field l "path", pkg := if pkg == "-" then "" else pkg, mod := field l "mod",
                  deps := listField l "deps", start := s, text := t, isEntry := true }] ++ segs
      break
    curHdr := some l
    from_ := b + 1
    start := line + 1
  return (segs.toList, mode)

/-- An error `line:col: msg` at a line of a combined source, as `path:line:col: msg` when
the line is in a file other than the entry (the entry's own positions are unchanged). A
position the message cites in its text, `at L:C` (`the first is at 11:1`, written by a pass
that sees only the combined source, `Core.Traits`), is moved the same way. -/
def relocate (src e : String) : String :=
  if !isCombined src then e else
  let (segs, _) := segments src
  Diag.map (relocateOne segs) e
where
  /-- `path:line` of line `ln` of the combined source, when it is in a file other than the entry. -/
  fileLine? (segs : List Seg) (ln : Nat) : Option (String × Nat) :=
    let hit := segs.find? fun s =>
      !s.isEntry && s.start ≤ ln && ln < s.start + (s.text.splitOn "\n").length
    hit.map fun s => (s.path, ln + 1 - s.start)
  /-- Every `at L:C` in `t` at a line of another file, as `at path:L':C`. -/
  inText (segs : List Seg) (t : String) : String :=
    match t.splitOn "at " with
    | [] => t
    | first :: rest => rest.foldl (fun acc part =>
        let digits (x : String) := x.takeWhile Char.isDigit |>.toString
        let l := digits part
        let afterL := (part.drop l.length).toString
        let c := digits (afterL.drop 1).toString
        -- the word `at` (not the end of `that`, `format`)
        let word := acc.isEmpty || acc.endsWith " " || acc.endsWith "("
        if word && !l.isEmpty && afterL.startsWith ":" && !c.isEmpty then
          match fileLine? segs l.toNat! with
          | some (path, ln) => acc ++ "at " ++ s!"{path}:{ln}" ++ afterL
          | none => acc ++ "at " ++ part
        else acc ++ "at " ++ part) first
  relocateOne (segs : List Seg) (e : String) : String :=
    match e.splitOn ":" with
    | l :: c :: _ =>
      match l.toNat?, c.toNat? with
      | some ln, some _ =>
        let rest := inText segs (e.drop (l.length + 1)).toString
        match fileLine? segs ln with
        | some (path, ln') => s!"{path}:{ln'}:" ++ rest
        | none => l ++ ":" ++ rest
      | _, _ => inText segs e
    | _ => inText segs e

/-! ## Global declarations -/

inductive Vis where
  | pub | internal | priv
  deriving Repr, BEq, Inhabited

def Vis.word : Vis → String
  | .pub => "public" | .internal => "internal" | .priv => "private"

structure GDecl where
  name : String
  gname : String
  pkg : String
  /-- The module of the package it is declared in (`Seg.mod`). -/
  mod : String := ""
  file : Nat
  vis : Vis
  transparent : Bool
  pos : Pos
  deriving Repr, Inhabited

/-- A parsed file. -/
structure PFile where
  seg : Seg
  idx : Nat
  hdr : Header
  decls : List Decl
  mods : List (Pos × Modifier)
  deriving Inhabited

def stem (path : String) : String :=
  let base := (path.splitOn "/").getLastD path
  if base.endsWith ".clvr" then (base.dropEnd 5).toString
  else if base.endsWith ".clv" then (base.dropEnd 4).toString
  else base

/-- Is this a declaration with a name of its own in the namespace (not an extension function
or operator `R$m`, not an `impl` or `@limits`, not the `@unroll` hints of the file's loops)? -/
def namedDecl : Decl → Bool
  | .impl _ | .limits .. | .budget .. | .sandbox .. | .consensus .. | .loopHints .. => false
  | .func f => !f.name.contains '$'
  | _ => true

def isExternDecl : Decl → Bool
  | .func f => f.isExtern
  | _ => false

/-- `public import` in a file of module `scope`: the names (all public ones, for `.*`) of
module `target` are also `scope`'s, for whoever imports `scope` (SPEC-v3 §8.1). -/
structure ReExp where
  scope : String × String
  target : String × String
  names : Option (List (Pos × String))
  /-- `x as y`: (source name, exported name). -/
  aliases : List (String × String) := []
  deriving Inhabited

/-- The source name in the target of the name `n` a re-export offers (`x as n`: `x`). -/
def ReExp.sourceOf (r : ReExp) (n : String) : Option String :=
  match r.names with
  | none => if r.aliases.any (·.1 == n) then none else some n
  | some ns =>
    match r.aliases.find? (·.2 == n) with
    | some (x, _) => some x
    | none => if ns.any (·.2 == n) && !r.aliases.any (·.1 == n) then some n else none

/-- A module as written in an import and in messages: `pkg` or `pkg.a.b`. -/
def scopeName (pkg mod : String) : String :=
  if mod.isEmpty then pkg else pkg ++ "." ++ mod.replace "/" "."

/-- What resolution needs: every named declaration, and per file its imports. -/
structure Tables where
  files : Array PFile
  decls : Array GDecl
  /-- Per file: explicitly imported names → declaration index. -/
  explicit : Array (List (String × Nat))
  /-- Per file: modules (package, module) imported with `.*`. -/
  wild : Array (List (String × String))
  /-- Name ↦ the indices in `decls` of the declarations of that name, ascending. Empty:
  `named` scans `decls`. -/
  byName : Std.HashMap String (Array Nat) := {}
  /-- The source names declared by the root package (`files[0]`'s), any visibility; built
  once by `tables` (`renameDecl` reads it for every declaration). -/
  rootNames : Std.HashSet String := {}
  /-- Every `public import` of the build. -/
  reexps : Array ReExp := #[]
  deriving Inhabited

/-- The declarations named `n`, in `decls` order. -/
def Tables.named (t : Tables) (n : String) : Array GDecl :=
  if t.byName.isEmpty then t.decls.filter (·.name == n)
  else (t.byName.getD n #[]).filterMap (t.decls[·]?)

/-- The declaration that name `n` of module (`pkg`, `mod`) is for an importer: a public
declaration of the module (or an `internal` one, with `allowInt`: an importer in the same
package), else what the module re-exports under that name: a name its `public import ..{n}`
lists, else one of its `public import ...*`. Two different declarations from wildcard
re-exports are an error (at `p`), so the order of files and lines never picks one. -/
partial def Tables.exported (t : Tables) (p : Pos) (pkg mod n : String) (allowInt : Bool)
    (seen : List (String × String) := []) : Except String (Option Nat) := do
  if seen.contains (pkg, mod) then return none
  let idx := if t.byName.isEmpty then (List.range t.decls.size).toArray.filter (t.decls[·]!.name == n)
    else t.byName.getD n #[]
  let direct := idx.find? fun i =>
    let d := t.decls[i]!
    d.pkg == pkg && d.mod == mod && d.name == n && (d.vis == .pub || (allowInt && d.vis == .internal))
  if let some i := direct then return some i
  let mine := t.reexps.toList.filter (·.scope == (pkg, mod))
  let seen' := (pkg, mod) :: seen
  let mut explicit : List (Nat × ReExp) := []
  for r in mine.filter (fun r => r.names.isSome && (r.sourceOf n).isSome) do
    if let some i ← t.exported p r.target.1 r.target.2 ((r.sourceOf n).getD n) false seen' then
      unless explicit.any (·.1 == i) do explicit := explicit ++ [(i, r)]
  match explicit with
  | [(i, _)] => return some i
  | (_, r0) :: (_, r1) :: _ =>
    throw (p.errorAt s!"`{n}` is re-exported by `{scopeName pkg mod}` by name from both `{scopeName r0.target.1 r0.target.2}` and `{scopeName r1.target.1 r1.target.2}`, two different declarations; keep one `public import ..{"{"}{n}}`")
  | [] => pure ()
  let mut wild : List (Nat × ReExp) := []
  for r in mine.filter (·.names.isNone) do
    if let some i ← t.exported p r.target.1 r.target.2 n false seen' then
      unless wild.any (·.1 == i) do wild := wild ++ [(i, r)]
  match wild with
  | [] => return none
  | [(i, _)] => return some i
  | hits =>
    let from_ := hits.map fun (_, r) => s!"`{scopeName r.target.1 r.target.2}`"
    let r0 := hits[0]!.2
    throw (p.errorAt s!"`{n}` is re-exported by `{scopeName pkg mod}` from {" and ".intercalate from_}, two different declarations; re-export the one meant by name (`public import {scopeName r0.target.1 r0.target.2}.{"{"}{n}}`)")

/-- Every declaration module (`pkg`, `mod`) offers its importers: its public declarations and,
transitively, what it re-exports. -/
partial def Tables.exportsOf (t : Tables) (pkg mod : String) (seen : List (String × String) := []) :
    Except String (List Nat) := do
  if seen.contains (pkg, mod) then return []
  let mut out : List Nat := (List.range t.decls.size).filter fun i =>
    let d := t.decls[i]!
    d.pkg == pkg && d.mod == mod && d.vis == .pub
  for r in t.reexps.toList.filter (·.scope == (pkg, mod)) do
    match r.names with
    | some ns =>
      for (p, n) in ns do
        if let some i ← t.exported p r.target.1 r.target.2 n false ((pkg, mod) :: seen) then out := out ++ [i]
    | none => out := out ++ (← t.exportsOf r.target.1 r.target.2 ((pkg, mod) :: seen))
  return out.eraseDups

/-- `(k, gname)` for each declaration of another package that package `k` re-exports
(`public import`): through `k`, an importer reaches it without listing its package, so the
`caps` budget a manifest gives `k` covers it (`Cli.Pkg.checkBudgets`). -/
def Tables.crossReexports (t : Tables) : Except String (List (String × String)) := do
  let mut out : List (String × String) := []
  for r in t.reexps do
    if r.scope.1 == r.target.1 then continue
    let idx ← match r.names with
      | some ns => ns.filterMapM fun (p, n) => t.exported p r.target.1 r.target.2 n false [r.scope]
      | none => t.exportsOf r.target.1 r.target.2 [r.scope]
    for i in idx do
      let d := t.decls[i]!
      if d.pkg != r.scope.1 then out := out ++ [(r.scope.1, d.gname)]
  return out.eraseDups

/-- Names written in a file that resolve to a declaration (see the module doc). When
`deferHidden` is true, hidden-declaration visibility errors are returned as `(none, some msg)`
instead of throwing immediately so `Elab` reports them only if `this` does not resolve the name. -/
def Tables.lookup (t : Tables) (fi : Nat) (p : Pos) (n : String) (deferHidden : Bool := false) :
    Except String (Option GDecl × Option String) := do
  let f := t.files[fi]!
  let pkg := f.seg.pkg
  let mod := f.seg.mod
  let cands := t.named n
  -- the file itself
  if let some d := cands.find? (fun d => d.file == fi && d.name == n) then return (some d, none)
  -- the rest of the module
  let same := cands.filter fun d => d.pkg == pkg && d.mod == mod && d.file != fi && d.name == n
  if let some d := same.find? (·.vis != .priv) then return (some d, none)
  -- explicit imports
  if let some (_, i) := (t.explicit[fi]!).find? (·.1 == n) then return (some t.decls[i]!, none)
  -- wildcard imports
  let ws := t.wild[fi]!
  let mut hits : List (String × String × Nat) := []
  for (wp, wm) in ws do
    if let some i ← t.exported p wp wm n (wp == pkg) then
      unless hits.any (·.2.2 == i) do hits := hits ++ [(wp, wm, i)]
  if hits.length > 1 then
    let names := hits.map fun (wp, wm, _) => scopeName wp wm
    throw (p.errorAt s!"`{n}` is visible from two wildcard imports ({", ".intercalate names}); import it by name (`import {names[0]!}.{n}`)")
  if let some (_, _, i) := hits[0]? then return (some t.decls[i]!, none)
  -- helpful errors for a name that exists but is not visible here
  let hiddenMsg? : Option String :=
    if let some d := same[0]? then
      some s!"`{n}` is private to {t.files[d.file]!.seg.path}"
    else
      let hidden := cands.filter fun d => ws.contains (d.pkg, d.mod) && d.vis != .pub && d.name == n
      if let some d := hidden[0]? then
        some s!"`{n}` is {d.vis.word} to {if d.vis == .priv then t.files[d.file]!.seg.path else "package `" ++ d.pkg ++ "`"}"
      else if !pkg.isEmpty then
        (cands.find? (fun d => d.pkg == pkg && d.mod != mod && d.vis != .priv)).map fun d =>
          s!"`{n}` is declared in module `{scopeName d.pkg d.mod}`: import it (`import {scopeName d.pkg d.mod}.{n}`)"
      else none
  if let some msg := hiddenMsg? then
    if deferHidden then return (none, some msg)
    throw (p.errorAt msg)
  return (none, none)

/-! ## Renaming -/

structure Env where
  t : Tables
  file : Nat
  locals : List String := []
  inThis : Bool := false

def Env.bind (env : Env) (ns : List String) : Env := { env with locals := ns ++ env.locals }

structure RState where
  refs : Array String := #[]
  hiddenErrs : Array (Pos × String × String) := #[]
  aliasSrc : Array (Pos × String × String) := #[]

/-- Global names referenced, for reachability, plus deferred visibility/alias metadata for `Elab`. -/
abbrev R := StateT RState (Except String)

private def liftR {α} (x : Except String α) : R α := fun s => do return (← x, s)

def Env.name (env : Env) (p : Pos) (n : String) : R String := do
  if env.locals.contains n then return n
  match ← liftR (env.t.lookup env.file p n) with
  | (some d, _) => modify fun s => { s with refs := s.refs.push d.gname }; return d.gname
  | (none, _) => return n

/-- Resolve a value/callee/lvalue name `n` at `p`, returning `(resolved, hitGlobal)`. Inside
`env.inThis` (methods/impls with `this` or lambdas/call-blocks whose implicit `this`/`it`
bindings `Elab` determines), hidden visibility errors are deferred to `hiddenErrs` and aliased
imports are recorded in `aliasSrc`; outside `env.inThis`, visibility errors fail immediately
(so unreachable functions in dependency modules are still checked). -/
def Env.valNameHit (env : Env) (p : Pos) (n : String) : R (String × Bool) := do
  if env.locals.contains n then return (n, false)
  match ← liftR (env.t.lookup env.file p n (deferHidden := env.inThis)) with
  | (some d, _) =>
    modify fun s =>
      let refs := s.refs.push d.gname
      let aliasSrc := if env.inThis && d.name != n then s.aliasSrc.push (p, d.gname, n) else s.aliasSrc
      { s with refs, aliasSrc }
    return (d.gname, true)
  | (none, some msg) =>
    modify fun s => { s with hiddenErrs := s.hiddenErrs.push (p, n, msg) }
    return (n, false)
  | (none, none) => return (n, false)

def Env.valName (env : Env) (p : Pos) (n : String) : R String :=
  (·.1) <$> env.valNameHit p n

/-- `Y.d` in a type or a length: `Y` resolved. -/
def Env.dotted (env : Env) (p : Pos) (n : String) : R String := do
  match n.splitOn "." with
  | y :: rest@(_ :: _) => return ".".intercalate ((← env.name p y) :: rest)
  | _ => env.name p n

/-- A qualified variant name `E.V` / `Y.C`, or a plain name (a variant, `null`, a constant). -/
def Env.qual (env : Env) (p : Pos) (q : String) : R String := env.dotted p q

def Env.len (env : Env) : ArrayLen → R ArrayLen
  | .lit n => pure (.lit n)
  | .name p n => return .name p (← env.dotted p n)

partial def Env.ty (env : Env) : TypeExpr → R TypeExpr
  | .named p n => return .named p (← env.dotted p n)
  | .array p e l => return .array p (← env.ty e) (← env.len l)
  | .app p n as => return .app p (← env.dotted p n) (← as.mapM env.ty)
  | .intArg p v => pure (.intArg p v)
  | .tuple p ts => return .tuple p (← ts.mapM env.ty)
  | .optional p t => return .optional p (← env.ty t)
  | .fn p ps r o hr => return .fn p (← ps.mapM fun (m, t) => do pure (m, ← env.ty t)) (← env.ty r) o hr

mutual
partial def Env.expr (env : Env) : Expr → R Expr
  | .intLit p v s => pure (.intLit p v s)
  | .floatLit p m e b => pure (.floatLit p m e b)
  | .boolLit p b => pure (.boolLit p b)
  | .unitLit p => pure (.unitLit p)
  | .null p => pure (.null p)
  | .bytesLit p bs => pure (.bytesLit p bs)
  | .strLit p ts es => return .strLit p ts (← es.mapM env.expr)
  | .ident p n => return .ident p (← env.valName p n)
  | .unary p op a => return .unary p op (← env.expr a)
  | .binary p op a b => return .binary p op (← env.expr a) (← env.expr b)
  | .call p f as => do
    let as' ← as.mapM env.arg
    if env.locals.contains f then return .call p f as'
    let (resolved, hit) ← env.valNameHit p f
    -- an unqualified call inside a method, impl or receiver lambda may target an
    -- extension function of a built-in receiver type (`trim()` on `String`, `triple()` on `U32`)
    if env.inThis && !hit then
      modify fun s => { s with refs := s.refs.push ("$" ++ f) }
    return .call p resolved as'
  | .tyCall p f ts as => do
    let ts' ← ts.mapM env.ty
    let as' ← as.mapM env.arg
    if env.locals.contains f then return .tyCall p f ts' as'
    let (resolved, hit) ← env.valNameHit p f
    if env.inThis && !hit then
      modify fun s => { s with refs := s.refs.push ("$" ++ f) }
    return .tyCall p resolved ts' as'
  | .methodCall p r m as => do
    if m.startsWith "records<" && m.endsWith ">" then
      -- The parser stores the record type in the built-in method's name.
      let ty := ((m.drop 8).dropEnd 1).toString
      let resolved ← env.dotted p ty
      return .methodCall p (← env.expr r) s!"records<{resolved}>" (← as.mapM env.arg)
    -- a method call may name an extension function of a built-in type (`x.toStr()` on an
    -- F64, `s.trim()` on a String), which no type name in the text brings in
    modify fun s => { s with refs := s.refs.push ("$" ++ m) }
    return .methodCall p (← env.expr r) m (← as.mapM env.arg)
  | .field p r n => return .field p (← env.expr r) n
  | .index p a i => return .index p (← env.expr a) (← env.expr i)
  | .ifE p c a b => return .ifE p (← env.expr c) (← env.expr a) (← b.mapM env.expr)
  | .whenE p arms e => do
    let arms' ← arms.mapM fun (.mk q c b) => return WhenArm.mk q (← env.expr c) (← env.expr b)
    return .whenE p arms' (← e.mapM env.expr)
  | .block p ss => return .block p (← env.stmts ss)
  | .arrayLit p es => return .arrayLit p (← es.mapM env.expr)
  | .arrayRepeat p e n => return .arrayRepeat p (← env.expr e) (← env.len n)
  | .tuple p es => return .tuple p (← es.mapM env.expr)
  | .tupleField p r k => return .tupleField p (← env.expr r) k
  | .vecCons p l n m as => return .vecCons p (← env.ty l) (← env.ty n) m (← as.mapM env.arg)
  | .bufCons p t m as => return .bufCons p (← env.ty t) m (← as.mapM env.arg)
  | .safeMember p r n as => do
    if as.isSome then
      modify fun s => { s with refs := s.refs.push ("$" ++ n) }
    return .safeMember p (← env.expr r) n (← as.mapM (·.mapM env.arg))
  | .elvis p a b => return .elvis p (← env.expr a) (← env.expr b)
  | .tryE p e => return .tryE p (← env.expr e)
  | .unwrap p e => return .unwrap p (← env.expr e)
  | .isE p e neg q => return .isE p (← env.expr e) neg (← env.qual p q)
  | .whenS p subj arms el => do
    let pat : WhenPat → R WhenPat
      | .name q n => return .name q (← env.qual q n)
      | .isV q n => return .isV q (← env.qual q n)
      | .lit e => return .lit (← env.expr e)
    let arms' ← arms.mapM fun (.mk q ps b) => return WhenSArm.mk q (← ps.mapM pat) (← env.expr b)
    return .whenS p (← env.expr subj) arms' (← el.mapM env.expr)
  | .parReduce p gpu grain idx srcs body => do
    let srcs' ← srcs.mapM fun (.mk q n s z ex el) => return ChunkSrc.mk q n (← env.expr s) (← env.expr z) ex el
    let inner := env.bind (idx :: srcs.map (·.name))
    return .parReduce p gpu (← grain.mapM env.expr) idx srcs' (← inner.expr body)
  | .lambda p ps body => do
    let inner := { env.bind ((ps.map (·.map (·.2))).getD []) with inThis := true }
    return .lambda p ps (← inner.stmts body)
  | .arena p body => return .arena p (← env.expr body)

partial def Env.arg (env : Env) : Arg → R Arg
  | .mk p n (.block bp ss) tr =>
    return .mk p n (.block bp (← ({ env with inThis := true }).stmts ss)) tr
  | .mk p n v tr => return .mk p n (← env.expr v) tr

partial def Env.lv (env : Env) : LValue → R LValue
  | .var p n => return .var p (← env.valName p n)
  | .index p b i => return .index p (← env.lv b) (← env.expr i)
  | .field p b n => return .field p (← env.lv b) n

partial def Env.stmts (env : Env) : List Stmt → R (List Stmt)
  | [] => pure []
  | s :: rest => do
    let (s', bound) ← env.stmt s
    return s' :: (← (env.bind bound).stmts rest)

partial def Env.stmt (env : Env) : Stmt → R (Stmt × List String)
  | .valDecl p n t e => return (.valDecl p n (← t.mapM env.ty) (← env.expr e), [n])
  | .varDecl p n t e => return (.varDecl p n (← t.mapM env.ty) (← env.expr e), [n])
  | .assign p lv op v => return (.assign p (← env.lv lv) op (← env.expr v), [])
  | .forRange p v t lo hi body =>
    return (.forRange p v (← t.mapM env.ty) (← env.expr lo) (← env.expr hi)
      (← (env.bind [v]).stmts body), [])
  | .lanesFor p fp v t lo hi body =>
    return (.lanesFor p fp v (← t.mapM env.ty) (← env.expr lo) (← env.expr hi)
      (← (env.bind [v]).stmts body), [])
  | .whileLoop p c m body =>
    return (.whileLoop p (← env.expr c) (← m.mapM env.expr) (← env.stmts body), [])
  | .forIn p vs src body =>
    return (.forIn p vs (← env.expr src) (← (env.bind vs).stmts body), [])
  | .brk p => pure (.brk p, [])
  | .ret p v => return (.ret p (← v.mapM env.expr), [])
  | .expr p e => return (.expr p (← env.expr e), [])
  | .valTuple p pats e => return (.valTuple p pats (← env.expr e), pats.filterMap id)
  | .forChunks p par idx srcs body => do
    let srcs' ← srcs.mapM fun (.mk q n s z ex el) => return ChunkSrc.mk q n (← env.expr s) (← env.expr z) ex el
    return (.forChunks p par idx srcs' (← (env.bind (idx :: srcs.map (·.name))).stmts body), [])
end

def Env.param (env : Env) (q : Param) : R Param := do
  return { q with ty := ← env.ty q.ty, default := ← q.default.mapM env.expr }

/-- Parameters in order: types in `tenv`; a default value sees the parameters before it
(SPEC-v3 §1.2). -/
def Env.params (tenv : Env) (ps : List Param) : R (List Param) := do
  let mut env := tenv
  let mut out : List Param := []
  for q in ps do
    out := out ++ [{ q with ty := ← tenv.ty q.ty, default := ← q.default.mapM env.expr }]
    env := env.bind [q.name]
  return out

/-- Record or variant fields in order: a default value sees the fields before it. -/
def Env.fields (tenv : Env) (fs : List FieldDecl) : R (List FieldDecl) := do
  let mut env := tenv
  let mut out : List FieldDecl := []
  for fd in fs do
    out := out ++ [{ fd with ty := ← tenv.ty fd.ty, default := ← fd.default.mapM env.expr }]
    env := env.bind [fd.name]
  return out

/-- A trait reference: `Tr`, or `Codec<Scale>` with its marker arguments. -/
def Env.traitRef (env : Env) (p : Pos) (r : String) : R String := do
  match r.splitOn "<" with
  | [n, rest] =>
    let as ← ((rest.dropEnd 1).toString.splitOn ", ").mapM (env.name p)
    return s!"{← env.name p n}<{", ".intercalate as}>"
  | _ => env.name p r

def Env.body (env : Env) : FunBody → R FunBody
  | .expr e => return .expr (← env.expr e)
  | .block p ss => return .block p (← env.stmts ss)
  | .none => pure .none

/-- A function; `name` is its new name. `keepProofs = false` drops `ensures` proofs, except
those whose text `keepEnsures` accepts. -/
def Env.func (env : Env) (f : FunDecl) (name : String) (keepProofs : Bool)
    (keepEnsures : String → Bool := fun _ => false) : R FunDecl := do
  let tenv := env.bind ("This" :: f.tparams.map (·.2))
  let localNames := f.params.map (·.name) ++ f.sharedVars.map (·.name)
  let inner := { tenv.bind localNames with
                 inThis := env.inThis || (match f.params with | p :: _ => p.name == "this" | [] => false) }
  let ens := inner.bind ["result", "old"]
  let params ← tenv.params f.params
  let sharedVars ← tenv.params f.sharedVars
  let ret ← f.ret.mapM tenv.ty
  let body ← inner.body f.body
  let requires ← f.requires.mapM fun (p, e) => return (p, ← inner.expr e)
  let ensures ← f.ensures.mapM fun e => do
    let claim ← ens.expr e.claim
    return { e with claim, proof := if keepProofs || e.proof.any keepEnsures then e.proof else none }
  let invEnv := inner.bind (match f.body with | .block _ ss => Syntax.stmtNames ss | _ => [])
  let loopInvs ← f.loopInvs.mapM fun (lp, li) => do
    let claim ← invEnv.expr li.claim
    return (lp, { li with claim, start := if keepProofs then li.start else none,
                          step := if keepProofs then li.step else none })
  let decreases ← f.decreases.mapM inner.expr
  let models ← f.models.mapM fun (p, g) => return (p, ← env.name p g)
  let native ← f.native.mapM fun (p, g) => return (p, ← env.name p g)
  let bounds ← f.bounds.mapM fun (tv, trs) => return (tv, ← trs.mapM (env.traitRef f.pos))
  return { f with name, params, sharedVars, ret, body, requires, ensures, loopInvs, decreases, models, native, bounds }

/-- The new name of an extension function or operator `R$m`. -/
def Env.extName (env : Env) (p : Pos) (n : String) : R String := do
  match n.splitOn "$" with
  | [r, m] => return (← env.name p r) ++ "$" ++ m
  | _ => return n

/-! ## The program -/

structure Options where
  /-- `package` mode: every file of the entry's package is a root (`clever build`). -/
  wholePackage : Bool := false
  /-- Keep the laws of non-root files that mention a kept declaration (the lock's surface,
  §8.4); their proofs are dropped. -/
  depLaws : Bool := false
  /-- What `parseFile` answered for each file, by index, where the caller knows it
  (`Build.AstCache`). -/
  parsed : Array (Option (PFile × Array Token)) := #[]

/-- The result of resolution. -/
structure Resolved where
  prog : Program
  /-- gname → package, for every declaration kept. -/
  owner : List (String × String)
  /-- gnames declared `transparent`. -/
  transparent : List String := []
  /-- The files of the build. -/
  segs : List Seg
  /-- The entry's package (`""` for a single file without a header). -/
  rootPkg : String
  /-- Source text of each kept law (gname → statement), for the lock and update review. -/
  lawText : List (String × String) := []
  /-- The tokens of every file (`parseFilesToks`): what lexing the combined source gives, up
  to newlines between files. -/
  toks : Array Token := #[]
  /-- `(k, gname)`: package `k` re-exports `gname`, a declaration of another package
  (`Tables.crossReexports`). -/
  reexported : List (String × String) := []
  /-- `(gname, key)`: the lock's name (SPEC-v3 §8.4) of a public declaration of a module of a
  package, where it differs from its gname: its public path, the module nearest the package's
  root that offers it (`mlib::/net::fetch` offered by `mlib` itself: `mlib::fetch`), so moving
  it between modules behind a re-export changes no lock (`Tables.publicKeys`). -/
  publicKeys : List (String × String) := []
  deriving Inhabited

private def lexFile (s : Seg) : Except String (Array Token) := do
  let toks ← Lexer.tokenize s.text |>.mapError fun e =>
    -- a lexer error is `line:col: msg` in the file: move it to the combined source
    match e.splitOn ":" with
    | l :: _ => match l.toNat? with
      | some n => s!"{n + s.start - 1}" ++ (e.drop l.length).toString
      | none => e
    | _ => e
  return toks.map (Parse.Packages.shiftTok (s.start - 1))

/-- Parse one file: header, modifiers, declarations, checked against the package the loader
put it in; also its tokens (moved to the combined source's lines). -/
def parseFile (s : Seg) (i : Nat) : Except String (PFile × Array Token) := do
  let toks ← lexFile s
  let (hdr, rest) ← Parse.Packages.splitHeader toks
  let (rest, mods) ← Parse.Packages.stripModifiers rest
  let prog ← Parser.parseTokens rest
  -- the header matches the package the loader put the file in
  match hdr.pkg, s.pkg with
  | some (p, n), pk =>
    if pk == "" then throw (p.errorAt s!"`package {n}` needs a clever.toml with `name = \"{n}\"` in this file's directory")
    if n != pkgBase pk then throw (p.errorAt s!"this file is in package `{pk}` (its directory's clever.toml), not `{n}`")
  | none, pk =>
    if pk != "" then throw ((Pos.mk s.start 1).errorAt s!"every file of package `{pk}` starts with `package {pk}`")
  -- every modifier belongs to a declaration
  for (p, m) in mods do
    unless prog.decls.any (·.pos == p) do
      throw (p.errorAt s!"`{m.toString}` applies to a top-level declaration")
  return ({ seg := s, idx := i, hdr, decls := prog.decls, mods }, toks)

/-- Parse every file (`parseFile`), each in its own task; the first error in file order is
the error, as if they were parsed one after the other. Also the tokens of every file, in file
order without their `eof`s, and one `eof` at the end: the tokens of the combined source
(`Driver.finishParse` reads its identifiers instead of lexing the combined text again). -/
def parseFilesToks (segs : List Seg) (parsed : Array (Option (PFile × Array Token)) := #[]) :
    Except String (Array PFile × Array Token) := do
  let tasks := segs.zipIdx.map fun (s, i) =>
    if let some (some r) := parsed[i]? then Task.pure (Except.ok r)
    else if Par.width segs.length == 1 then Task.pure (parseFile s i)
    else Task.spawn fun _ => parseFile s i
  let mut out : Array PFile := #[]
  let mut all : Array Token := #[]
  let mut last : Pos := ⟨1, 1⟩
  for t in tasks do
    let (f, toks) ← t.get
    out := out.push f
    for tk in toks do
      if tk.tok == .eof then last := tk.pos else all := all.push tk
  return (out, all.push { tok := .eof, pos := last, stop := last })

/-- Parse every file: header, modifiers, declarations. -/
def parseFiles (segs : List Seg) : Except String (Array PFile) :=
  (·.1) <$> parseFilesToks segs

def modsOf (f : PFile) (d : Decl) : List Modifier :=
  f.mods.filterMap fun (p, m) => if p == d.pos then some m else none

/-- Is file `f` a root of the build? -/
def isRoot (opts : Options) (rootPkg : String) (f : PFile) : Bool :=
  f.seg.isEntry || (opts.wholePackage && f.seg.pkg == rootPkg)

/-- A package name inside a gname: `a.b` is written `a/b`, because the passes after
resolution read a `.` in a name as an instance member (`X.d`) or a variant (`E.V`). -/
def pkgPart (pkg : String) : String := pkg.replace "." "/"

/-- A module inside a gname: `/a/b::`, nothing for the root module. -/
def modPart (mod : String) : String := if mod.isEmpty then "" else "/" ++ mod ++ "::"

def isExportDecl : Decl → Bool
  | .func f => f.isExport
  | _ => false

def gnameOf (opts : Options) (rootPkg : String) (f : PFile) (d : Decl) (vis : Vis) : String :=
  if isExternDecl d then d.name
  -- the standard library's public/internal names are the language's (`Monoid` for `par reduce`,
  -- `Hash` for `@derive(Hash)`): visibility and imports are still enforced per module under `src/`
  else if f.seg.pkg == "std" && vis != .priv then d.name
  else if f.seg.isEntry && !opts.wholePackage then d.name
  else if opts.wholePackage && f.seg.pkg == rootPkg && vis != .priv && (f.seg.mod.isEmpty || isExportDecl d) then d.name
  -- a module's names carry its path, `/` first (a file stem has no `/`), so the same name in
  -- two modules, or in a module and a file of the root module, are two names
  else if vis == .priv then s!"{pkgPart f.seg.pkg}::{modPart f.seg.mod}{stem f.seg.path}::{d.name}"
  else s!"{pkgPart f.seg.pkg}::{modPart f.seg.mod}{d.name}"

/-- Build the tables: declarations with gnames, checked imports. -/
def tables (opts : Options) (files : Array PFile) : Except String Tables := do
  let rootPkg := files[0]!.seg.pkg
  let mut decls : Array GDecl := #[]
  -- `export fun`s of the root package, by name: an export is a C symbol, one per program
  let mut exportsSeen : List (String × Nat) := []
  for f in files do
    for d in f.decls do
      if isExportDecl d && f.seg.pkg == rootPkg then
        if let some (_, j) := exportsSeen.find? (·.1 == d.name) then
          if files[j]!.seg.mod != f.seg.mod then
            throw (d.pos.errorAt s!"`export fun {d.name}` is also exported by {files[j]!.seg.path} (module `{scopeName rootPkg files[j]!.seg.mod}`); an exported name is a symbol of the program, one per package (rename one)")
        exportsSeen := exportsSeen ++ [(d.name, f.idx)]
        -- the root module's names keep their source name in a package build, as an export
        -- does: a module's `export fun parse` and the root module's `parse` would be one name
        unless f.seg.mod.isEmpty do
          for g in files do
            if g.seg.pkg == rootPkg && g.seg.mod.isEmpty then
              if let some d2 := g.decls.find? (fun d2 => namedDecl d2 && d2.name == d.name && !(modsOf g d2).contains .priv) then
                throw (d.pos.errorAt s!"`export fun {d.name}` of module `{scopeName rootPkg f.seg.mod}` has the name of `{d.name}` in the root module ({g.seg.path}); an exported name is a symbol of the program, and the root module's names keep theirs (rename one, or make the root one `private`)")
      unless namedDecl d do
        if !(modsOf f d).isEmpty then
          throw (d.pos.errorAt "visibility modifiers apply to named declarations (not to `impl`, extension functions or operators)")
        continue
      let ms := modsOf f d
      let vis := if ms.contains .priv then Vis.priv else if ms.contains .internal then .internal else .pub
      if ms.contains .transparent then
        match d with
        | .func fd => if fd.isExtern then throw (d.pos.errorAt "`transparent` applies to functions with a body")
        | _ => throw (d.pos.errorAt "`transparent` applies to functions (`transparent fun`)")
      -- a public or internal name is declared once per module
      if vis != .priv then
        if let some o := decls.find? (fun o => o.pkg == f.seg.pkg && o.mod == f.seg.mod && o.name == d.name && o.vis != .priv && o.file != f.idx) then
          let where_ := if f.seg.mod.isEmpty then s!"package `{f.seg.pkg}`" else s!"module `{scopeName f.seg.pkg f.seg.mod}`"
          throw (d.pos.errorAt s!"`{d.name}` is also declared in {files[o.file]!.seg.path} ({where_}); a public or internal name is declared once per module (make one `private`)")
      decls := decls.push { name := d.name, gname := gnameOf opts rootPkg f d vis, pkg := f.seg.pkg,
                            mod := f.seg.mod, file := f.idx, vis, transparent := ms.contains .transparent, pos := d.pos }
  let byName : Std.HashMap String (Array Nat) := decls.zipIdx.foldl
    (fun h (d, i) => h.insert d.name ((h.getD d.name #[]).push i)) {}
  -- the modules of the build
  let modules : Std.HashSet (String × String) := files.foldl (fun s f => s.insert (f.seg.pkg, f.seg.mod)) {}
  let pkgs := (files.toList.map (·.seg.pkg)).eraseDups
  -- imports, first their modules: a prefix of the path is the package, the rest the module
  let mut targets : Array (List (String × String)) := #[]
  let mut reexps : Array ReExp := #[]
  for f in files do
    let mut ts : List (String × String) := []
    for im in f.hdr.imports do
      let segs := im.path
      let own := f.seg.pkg
      let mut found : List (String × String) := []
      let mut missing : Option (String × String) := none
      for k in [1:segs.length + 1] do
        let q0 := ".".intercalate (segs.take k)
        let rest := "/".intercalate (segs.drop k)
        -- `self.a.b`: module `a.b` of this file's own package
        let tp? := if !own.isEmpty && (q0 == own || q0 == pkgBase own || q0 == "self") then some own else depTarget f.seg.deps q0
        if let some tp := tp? then
          if rest.isEmpty || modules.contains (tp, rest) then found := found ++ [(tp, rest)]
          else missing := some (tp, rest)
      let q0 := ".".intercalate segs
      if segs.head? == some "self" && own.isEmpty then
        throw (im.pos.errorAt "`import self..` names a module of this file's package; this file is in none")
      match found with
      | [] =>
        if let some (tp, rest) := missing then
          throw (im.pos.errorAt s!"package `{pkgBase tp}` has no module `{rest.replace "/" "."}` (a directory src/{rest} with .clvr files)")
        let q := (depTarget f.seg.deps q0).getD q0
        let longer := pkgs.filter fun k => k.startsWith (q ++ ".")
        let hint := if pkgs.contains q then s!"; add it to [deps] in the clever.toml of package `{f.seg.pkg}`"
          else if longer.isEmpty then "" else s!" (did you mean `import {longer[0]!}.*`?)"
        throw (im.pos.errorAt s!"`{q}` is not a dependency of {if f.seg.pkg.isEmpty then "this program" else "package `" ++ f.seg.pkg ++ "`"}{hint}")
      | [(tp, rest)] =>
        if tp == own && rest == f.seg.mod then
          if rest.isEmpty then
            throw (im.pos.errorAt s!"`{q0}` is this file's own package: its declarations need no import")
          throw (im.pos.errorAt s!"`{q0}` is this file's own module: its declarations need no import")
        ts := ts ++ [(tp, rest)]
        if im.pub then
          if f.seg.pkg.isEmpty then throw (im.pos.errorAt "`public import` re-exports from a module of a package; this file is in none")
          reexps := reexps.push { scope := (f.seg.pkg, f.seg.mod), target := (tp, rest), names := im.names, aliases := im.aliases }
      | many =>
        throw (im.pos.errorAt s!"`import {q0}` could name {" or ".intercalate (many.map fun (tp, rest) => if rest.isEmpty then s!"package `{tp}`" else s!"module `{rest.replace "/" "."}` of package `{tp}`")}; rename one of them")
    targets := targets.push ts
  let t0 : Tables := { files, decls, explicit := #[], wild := #[], byName, reexps }
  -- then the names
  let mut explicit : Array (List (String × Nat)) := #[]
  let mut wild : Array (List (String × String)) := #[]
  for f in files do
    let mut ex : List (String × Nat) := []
    let mut wl : List (String × String) := []
    for (im, (tp, rest)) in f.hdr.imports.zip (targets[f.idx]!) do
      let what := if rest.isEmpty then s!"package `{tp}`" else s!"module `{scopeName tp rest}`"
      match im.names with
      | none => unless wl.contains (tp, rest) do wl := wl ++ [(tp, rest)]
      | some ns =>
        for (p, n) in ns do
          -- `n as a`: the declaration is `a` in this file
          let a := im.localName n
          match ← t0.exported p tp rest n (tp == f.seg.pkg) with
          | some i =>
            if let some (_, j) := ex.find? (·.1 == a) then
              if j != i then throw (p.errorAt s!"`{a}` is imported twice, from `{scopeName decls[j]!.pkg decls[j]!.mod}` and `{scopeName tp rest}`{if a == n then s!"; rename one (`import {scopeName tp rest}.{"{"}{n} as ..}`)" else ""}")
            if decls.any (fun d => d.pkg == f.seg.pkg && d.mod == f.seg.mod && d.name == a && (d.vis != .priv || d.file == f.idx)) then
              throw (p.errorAt s!"`{a}` is imported from `{scopeName tp rest}` and also declared in {if f.seg.mod.isEmpty then "package `" ++ f.seg.pkg ++ "`" else "module `" ++ scopeName f.seg.pkg f.seg.mod ++ "`"}")
            if im.pub && (← t0.exported p tp rest n false).isNone then
              throw (p.errorAt s!"`{n}` is internal to package `{tp}`: only public declarations are re-exported")
            ex := ex ++ [(a, i)]
          | none =>
            match decls.find? (fun d => d.pkg == tp && d.mod == rest && d.name == n) with
            | some d => throw (p.errorAt s!"`{n}` is {d.vis.word} to {if d.vis == .priv then files[d.file]!.seg.path else "package `" ++ tp ++ "`"}")
            | none =>
              let sub := if rest.isEmpty then n else rest ++ "/" ++ n
              if modules.contains (tp, sub) then
                throw (p.errorAt s!"`{n}` is a module of {what}, not a declaration: import its names (`import {scopeName tp sub}.{"{"}..}` or `import {scopeName tp sub}.*`)")
              throw (p.errorAt s!"{what} has no declaration `{n}`")
    explicit := explicit.push ex
    wild := wild.push wl
  let rootNames : Std.HashSet String := decls.foldl (fun acc g =>
    if g.pkg == rootPkg then acc.insert g.name else acc) {}
  return { files, decls, explicit, wild, byName, rootNames, reexps }

/-- The proof of a law that is not the entry file's, for the lock's surface (`Options.depLaws`).
A Clever script names its lemmas as its file does, and here they are renamed (`dep::L`) or not
kept, so it cannot be read against this program: the names that `t` has are checked here, and
what stays is that the law has a proof (`clever prove` checks it where it is written). A lemma
that no file declares stays in the script, for `Driver.checkLemmaGraph` to refuse. -/
def surfaceProof (t : Tables) (proof : Option String) : Option String :=
  match proof, Kernel.route proof with
  | some txt, .ok (.clever ts) =>
    let lemmas := Kernel.scriptLaws ts
    if lemmas.isEmpty then some txt else
      -- (an `ensures` clause is a lemma under its function's name: `f.ensures.0`)
      let unknown := lemmas.filter fun n => (t.named ((n.splitOn ".").headD n)).isEmpty
      -- (`lean:` without a text: a claim that names nothing)
      if unknown.isEmpty then some "lean: --" else some ("\n".intercalate (unknown.map ("exact " ++ ·)))
  | _, _ => proof

/-- One declaration of file `f` renamed, with the gnames it references and deferred `this`-scope
visibility/alias metadata. -/
def renameDecl (t : Tables) (opts : Options) (rootPkg : String) (f : PFile) (d : Decl) :
    Except String (Decl × List String × List (Pos × String × String) × List (Pos × String × String)) := do
  let env : Env := { t, file := f.idx }
  let root := isRoot opts rootPkg f
  let keepProofs := f.seg.isEntry && !opts.wholePackage
  let lawProof (proof : Option String) : Option String :=
    if keepProofs then proof else if opts.depLaws then surfaceProof t proof else none
  -- another file of the entry's package: its declarations are renamed (`p::f`), so a proof
  -- text that names one of them would no longer check; an `ensures` proof that names none
  -- (`bv`, `linear`, ..) is kept, so `clever prove` of the entry proves it for this program
  -- and the build's `--use-proofs` can assume it at call sites (SPEC-v3 §8.9)
  let pkgNames : Std.HashSet String :=
    if !t.rootNames.isEmpty && t.files[0]?.any (·.seg.pkg == rootPkg) then t.rootNames
    else t.decls.foldl (fun acc g => if g.pkg == rootPkg then acc.insert g.name else acc) {}
  -- and a proof that names a dependency's declaration (renamed `dep::..` here) is dropped too
  let keepEnsures (proof : String) : Bool :=
    !f.seg.isEntry && !opts.wholePackage && f.seg.pkg == rootPkg &&
      (proof.split (fun (c : Char) => !(c.isAlphanum || c == '_'))).all
        (fun w => !pkgNames.contains w.toString &&
          !(t.named w.toString).any (fun g => g.pkg != rootPkg && g.pkg != "std" && g.gname != g.name))
  -- the lock's surface (`depLaws`) records which laws have a proof where they are declared
  let derived : DerivedProofs :=
    { pkg := f.seg.pkg
      role := if keepProofs || opts.depLaws then .own
        else if (f.seg.pkg == rootPkg && !opts.wholePackage) || f.seg.pkg == "std" then .support
        else .foreign }
  let gn (n : String) : String :=
    match (t.named n).find? (fun g => g.file == f.idx && g.name == n) with
    | some g => g.gname
    | none => n
  let act : R Decl := match d with
    | .limits p h s => pure (.limits p h s)
    | .budget p c => pure (.budget p c)
    | .sandbox p c l r => pure (.sandbox p c l r)
    | .consensus p => pure (.consensus p)
    | .loopHints hs => pure (.loopHints hs)
    | .typeAlias p n t => return .typeAlias p (gn n) (← env.ty t)
    | .const c => return .const { c with name := gn c.name, ty := ← env.ty c.ty, value := ← env.expr c.value }
    | .data dd => do
      -- a private field is visible in the lines of this file only (SPEC-v3 §8.1)
      let lines := (f.seg.text.splitOn "\n").length
      let tenv := env.bind (dd.tparams.map (·.2))
      let fields ← (← tenv.fields dd.fields).mapM fun fd => do
        let privLines := if fd.priv then some (f.seg.start, f.seg.start + lines) else none
        return { fd with privLines }
      let requires ← dd.requires.mapM fun (p, e) => do
        return (p, ← (tenv.bind (dd.fields.map (·.name))).expr e)
      let delegates ← dd.delegates.mapM fun (p, tr, fl) => do
        return (p, ← env.traitRef p tr, fl)
      let capModel ← dd.capModel.mapM fun (p, m) => return (p, ← env.name p m)
      let capMembers ← dd.capMembers.mapM fun m => env.func m m.name keepProofs
      -- the members of an actor or locked class (SPEC-v3 §10.2, §10.12) read the state by
      -- name: resolved with the state fields as their first parameters, which are dropped
      let k := dd.fields.length
      let actorMembers ← dd.actorMembers.mapM fun m => do
        let st : List Param := dd.fields.map fun f => { pos := f.pos, name := f.name, mode := .refMut, ty := f.ty }
        let r ← env.func { m with params := st ++ m.params } m.name keepProofs
        return { r with params := r.params.drop k }
      return .data { dd with name := gn dd.name, fields, requires, delegates, capModel, capMembers, actorMembers
                             derivedProofs := derived }
    | .enum e => do
      let tenv := env.bind (e.tparams.map (·.2))
      let variants ← e.variants.mapM fun v => do
        return { v with fields := ← tenv.fields v.fields }
      let repr ← e.repr.mapM env.ty
      return .enum { e with name := gn e.name, repr, variants,
                            derivedProofs := derived }
    | .func fd => do
      -- `@native` (SPEC-v1 §8.5) is the standard library's
      if let some (np, _) := fd.native then
        unless f.seg.pkg == "std" do throw (np.errorAt nativeReserved)
      let name ← if fd.name.contains '$' then env.extName fd.pos fd.name else pure (gn fd.name)
      let fd' ← env.func fd name keepProofs keepEnsures
      return .func { fd' with isExport := fd.isExport && root }
    | .law l => do
      let inner := env.bind (l.params.map (·.name))
      return .law { l with name := gn l.name, params := ← env.params l.params,
                           claim := ← inner.expr l.claim,
                           -- the lock's surface (`depLaws`) records whether it has a proof;
                           -- such a build is never printed as a model
                           proof := lawProof l.proof }
    | .module p n ps ds => do
      -- members shadow everything else inside the module (SPEC-v2 §3.1)
      let inner := env.bind (ps.map (·.name) ++ ds.map (·.name))
      let ps' ← env.params ps
      let ds' ← ds.mapM fun md => match md with
        | .const c => return Decl.const { c with ty := ← inner.ty c.ty, value := ← inner.expr c.value }
        | .data dd => do
          let tenv := inner.bind (dd.tparams.map (·.2))
          let fields ← tenv.fields dd.fields
          let requires ← dd.requires.mapM fun (p, e) => do
            return (p, ← (tenv.bind (dd.fields.map (·.name))).expr e)
          let delegates ← dd.delegates.mapM fun (p, tr, fl) => do
            return (p, ← inner.traitRef p tr, fl)
          return .data { dd with fields, requires, delegates }
        | .enum e => do
          let tenv := inner.bind (e.tparams.map (·.2))
          let variants ← e.variants.mapM fun v => do
            return { v with fields := ← tenv.fields v.fields }
          return .enum { e with variants }
        | .func fd => return .func (← inner.func fd fd.name keepProofs)
        | .typeAlias tp tn t => return .typeAlias tp tn (← inner.ty t)
        | .law l => do
          let li := inner.bind (l.params.map (·.name))
          return .law { l with params := ← inner.params l.params, claim := ← li.expr l.claim,
                               proof := if keepProofs then l.proof else none }
        | other => pure other
      return .module p (gn n) ps' ds'
    | .inst i => do
      let m ← env.name i.modulePos i.module
      return .inst { i with name := gn i.name, module := m, args := ← i.args.mapM env.expr }
    | .trait tr => do
      let supers ← tr.supers.mapM (env.name tr.pos)
      let inner := env.bind ("This" :: tr.tparams.map (·.2))
      let methods ← tr.methods.mapM fun m => inner.func m m.name keepProofs
      return .trait { tr with name := gn tr.name, supers, methods }
    | .impl im => do
      let trait ← env.name im.pos im.trait
      let tenv := env.bind (im.tparams.map (·.2))
      let bounds ← im.bounds.mapM fun (tv, trs) => return (tv, ← trs.mapM (env.name im.pos))
      let head ← tenv.ty im.head
      let inner := tenv.bind ["This"]
      let methods ← im.methods.mapM fun m => inner.func m m.name keepProofs
      -- the proofs an impl gives for its trait's laws go like those of a `law`: another
      -- file's are dropped (its laws stay stated for this program, unproven), since the
      -- renamed and possibly sealed (SPEC-v3 §8.1) definitions they name do not unfold here
      let laws := if keepProofs then im.laws else if opts.depLaws then
          im.laws.map fun (p, n, pr, pp) => (p, n, (surfaceProof t (some pr)).getD pr, pp)
        else []
      return .impl { im with trait, bounds, head, methods, laws }
  let (d', st) ← act.run {}
  return (d', st.refs.toList.eraseDups, st.hiddenErrs.toList, st.aliasSrc.toList)

/-- The name a kept-ness test uses for a declaration (`impl` and the
loop hints of a file have none). -/
private def keyOf (d : Decl) : Option String :=
  match d with
  | .impl _ | .limits .. | .budget .. | .sandbox .. | .consensus .. | .loopHints .. => none
  | d => some d.name

/-- The receiver type's gname of an extension function or operator `G$m`. -/
private def recvOf (d : Decl) : Option String :=
  match d with
  | .func f => match f.name.splitOn "$" with
    | [r, _] => if r.isEmpty then none else some r
    | _ => none
  | _ => none

private def headName : TypeExpr → Option String
  | .named _ n => some n
  | .app _ n _ => some n
  | _ => none

/-- The package (as the error names it) of a file: `package P`, or the file itself when it
has no package. -/
private def pkgWord (f : PFile) : String :=
  if f.seg.pkg.isEmpty then s!"file {f.seg.path}" else s!"package `{f.seg.pkg}`"

/-- Coherence rule 2, the orphan rule (SPEC-v3 §3.4): an `impl Tr for H` is in the package
(for a file without one, the file) that declares `Tr` or the one that declares `H`, so two
packages that each build cannot clash when a third uses both. A trait or type of the
language, built in (the prelude's `Eq`, `Ord`, `Show`, `Codec`; the scalars, `String`,
`Bytes`, `Buf`) or of package `std` (whose names are the language's, §8.1: `Monoid`), is no
user package's: an impl of a language trait for a language type is in `std` or in the
build's root package, the program itself, which no other package depends on (`impl Monoid
for U64` for a `par reduce`, §5.4); in any other package it is an orphan, since two
libraries could each write one. Checked at every impl of the build, before reachability,
so the package that wrote it fails on its own. `todo` holds the declarations as written,
`all` the same ones renamed (gnames). A single-file program (no combined source) never gets
here: it is one package. -/
private def checkOrphans (t : Tables) (rootPkg : String) (todo : Array (Decl × PFile))
    (all : Array (Decl × List String × PFile)) : Except String Unit := do
  let ownerOf : Std.HashMap String String := t.decls.foldl (fun h g => h.insert g.gname g.pkg) {}
  for i in [0:all.size] do
    let (d, _, f) := all[i]!
    let .impl im := d | continue
    let .impl src := todo[i]!.1 | continue
    let here := f.seg.pkg
    let trPkg := ownerOf.get? ((im.trait.splitOn "<").headD im.trait)
    let hdPkg := (headName im.head).bind ownerOf.get?
    if trPkg == some here || hdPkg == some here then continue
    let lang (k : Option String) : Bool := k.isNone || k == some "std"
    if lang trPkg && lang hdPkg && (here == "std" || here == rootPkg) then continue
    let hd := (headName src.head).getD "its type"
    let whose (what n : String) : Option String → String
      | some k => if k.isEmpty then s!"{what} `{n}` is declared in the entry file"
        else s!"{what} `{n}` is declared in package `{k}`"
      | none => s!"{what} `{n}` is built in"
    let lib := if lang trPkg && lang hdPkg then
        "; an impl of a built-in or `std` trait for a built-in or `std` type is written only in the program's own package"
      else ""
    throw (src.pos.errorAt s!"orphan impl: `impl {src.trait} for {hd}` is in {pkgWord f}, but {whose "trait" src.trait trPkg} and {whose "type" hd hdPkg}; an impl is written in the package of its trait or of its type (SPEC-v3 §3.4 rule 2){lib}")

/-- Two versions of one package in a build (an isolated `name__<hash8>`, `Load.collect`) may
coexist only while neither meets the other: no package that requested a version may expose
that version's types in its public API (a public function's parameter or result, a public
type's field). Otherwise the build fails, naming both content hashes, who requested each, the
exposed type and the `[override]` that unifies them. -/
def checkIsolation (files : Array PFile) (rootPkg : String) : Except String Unit := do
  -- the directory of a file's package: the file's own, less `src/` and its module path in a
  -- package that keeps its sources in src/
  let pkgDir (f : PFile) : List String :=
    let d := (f.seg.path.splitOn "/").dropLast
    let srcMode := files.any fun g => g.seg.pkg == f.seg.pkg && !g.seg.mod.isEmpty
    if !srcMode then d else
    let d := d.take (d.length - (if f.seg.mod.isEmpty then 0 else (f.seg.mod.splitOn "/").length))
    if d.getLast? == some "src" then d.dropLast else d
  -- every package name that has an isolated version
  let isolated := (files.toList.map (·.seg.pkg)).eraseDups.filter fun p => pkgBase p != p
  for iso in isolated do
    let base := pkgBase iso
    let versions := (files.toList.map (·.seg.pkg)).eraseDups.filter fun p => p == base || pkgBase p == base
    -- requesters of each version: packages whose `deps=` resolves `base` to it
    let reqs (v : String) : List String :=
      (files.toList.filter fun f => depTarget f.seg.deps base == some v).map (·.seg.pkg) |>.eraseDups
    let typesOf (v : String) : List String :=
      (files.toList.filter (·.seg.pkg == v)).flatMap fun f => f.decls.filterMap fun d =>
        match d with
        | .data dd => if (f.mods.any fun (p, m) => p == dd.pos && (m == .priv || m == .internal)) then none else some dd.name
        | .enum ed => if (f.mods.any fun (p, m) => p == ed.pos && (m == .priv || m == .internal)) then none else some ed.name
        | _ => none
    let mut exposed : Option (String × String × String) := none
    for v in versions do
      let tys := typesOf v
      if tys.isEmpty then continue
      for r in reqs v do
        if r == rootPkg && r != "" then continue
        for f in files.toList.filter (·.seg.pkg == r) do
          for d in f.decls do
            let isPriv := f.mods.any fun (p, m) => p == d.pos && (m == .priv || m == .internal)
            if isPriv then continue
            let (dn, sig) := match d with
              | .func fd => (fd.name, reprStr fd.params ++ reprStr fd.ret)
              | .data dd => (dd.name, reprStr dd.fields)
              | _ => ("", "")
            if dn.isEmpty then continue
            if let some t := tys.find? (fun t => (sig.splitOn s!"\"{t}\"").length > 1) then
              if exposed.isNone then exposed := some (r, dn, t)
          -- `public import base.{T}` (or `.*`) hands the version's type to `r`'s importers
          for im in f.hdr.imports do
            if !im.pub || im.path.head? != some base then continue
            let hit := match im.names with
              | none => tys.head?
              | some ns => tys.find? fun t => ns.any (·.2 == t)
            if let some t := hit then
              if exposed.isNone then exposed := some (r, "public import " ++ ".".intercalate im.path, t)
    if let some (r, dn, t) := exposed then
      let line (v : String) : String :=
        let h := ((files.toList.find? (·.seg.pkg == v)).map (·.seg.hash)).getD ""
        let dir := ((files.toList.find? (·.seg.pkg == v)).map fun f => "/".intercalate (pkgDir f)).getD ""
        let rs := reqs v
        s!"  {if h.isEmpty then "(hash)" else h} at {if dir.isEmpty then "." else dir}, required by {if rs.isEmpty then "-" else ", ".intercalate (rs.map fun x => "`" ++ (if x.isEmpty then "the program" else x) ++ "`")}"
      -- the override's path, relative to the root package's directory when both are
      -- written the same way (both relative to the working directory, or both absolute)
      let rootDir := (files[0]?.map pkgDir).getD []
      let relTo (target : String) : String := Id.run do
        let ts := target.splitOn "/"
        if rootDir.isEmpty then return target
        if (rootDir.headD "" == "") != (ts.headD "" == "") then return target
        let mut i := 0
        while i < rootDir.length && i < ts.length && rootDir[i]! == ts[i]! do i := i + 1
        let parts := List.replicate (rootDir.length - i) ".." ++ ts.drop i
        return if parts.isEmpty then "." else "/".intercalate parts
      let first := versions.headD base
      let fh := ((files.toList.find? (·.seg.pkg == first)).map (·.seg.hash)).getD ""
      let fdir := ((files.toList.find? (·.seg.pkg == first)).map fun f => "/".intercalate (pkgDir f)).getD "."
      let key := if base.contains '.' then "\"" ++ base ++ "\"" else base
      throw (s!"dependency conflict: package `{base}` is required at {versions.length} different content hashes:\n" ++
        "\n".intercalate (versions.map line) ++ "\n" ++
        s!"`{r}` exposes `{base}`'s type `{t}` in its public API (`{dn}`), so the versions cannot be isolated.\n" ++
        s!"Unify them with an override in the root clever.toml (paths relative to it):\n[override]\n{key} = {"{"} path = \"{relTo fdir}\", hash = \"{fh}\" }")

/-- `(gname, key)` for each public declaration of a module (not the root module) of a package
that a module nearer the root offers too: its key is its name there (`pkg::name`, or
`pkg::/a::name`), the shallowest module first, then by path; a key that is already another
declaration's gname or key is not taken. -/
def Tables.publicKeys (t : Tables) : Except String (List (String × String)) := do
  let mods := (t.files.toList.map fun f => (f.seg.pkg, f.seg.mod)).eraseDups
  let depth (m : String) : Nat := if m.isEmpty then 0 else (m.splitOn "/").length
  let ordered := mods.mergeSort fun (p1, a) (p2, b) =>
    p1 < p2 || (p1 == p2 && (depth a < depth b || (depth a == depth b && a ≤ b)))
  let mut taken : Std.HashSet String := t.decls.foldl (fun s g => s.insert g.gname) {}
  let mut keyed : Std.HashSet Nat := {}
  let mut out : List (String × String) := []
  for (k, m) in ordered do
    if k == "std" then continue
    for i in ← t.exportsOf k m do
      let d := t.decls[i]!
      if d.pkg != k || d.mod.isEmpty || d.vis != .pub || keyed.contains i then continue
      if depth m ≥ depth d.mod then continue
      let key := s!"{pkgPart k}::{modPart m}{d.name}"
      if taken.contains key then continue
      taken := taken.insert key
      keyed := keyed.insert i
      out := out ++ [(d.gname, key)]
  return out

/-- Resolve a combined source into one program (see the module doc). -/
def resolve (src : String) (opts : Options := {}) : Except String Resolved := do
  let (segs, mode) := segments src
  let opts := if mode == "package" then { opts with wholePackage := true } else opts
  let (files, toks) ← parseFilesToks segs opts.parsed
  let rootPkg := files[0]!.seg.pkg
  checkIsolation files rootPkg
  let t ← tables opts files
  -- rename every declaration, remembering what it references
  -- the declarations to rename, then each renamed on its own in parallel tasks (in order;
  -- the first error in that order is the error)
  let mut todo : Array (Decl × PFile) := #[]
  for f in files do
    for d in f.decls do
      let root := isRoot opts rootPkg f
      if !root then
        match d with
        | .limits .. | .budget .. | .sandbox .. | .consensus .. => continue
        | .law l => if !opts.depLaws || l.test then continue
        | _ => pure ()
      if root && opts.wholePackage then
        if let .law _ := d then continue
      todo := todo.push (d, f)
  let renamed ← Par.parMapE (fun (d, f) => renameDecl t opts rootPkg f d) todo (minChunk := 8)
  let all : Array (Decl × List String × PFile) :=
    (renamed.zip todo).map fun ((d', refs, _, _), (_, f)) => (d', refs, f)
  checkOrphans t rootPkg todo all
  -- reachability from the root files (a worklist over names)
  let globals : Std.HashSet String := t.decls.foldl (fun s g => s.insert g.gname) {}
  let mut byName : Std.HashMap String (List Nat) := {}
  let mut byRecv : Std.HashMap String (List Nat) := {}
  -- extension functions of built-in receiver types, by `$m`: kept when a method call names `m`
  let mut byMeth : Std.HashMap String (List Nat) := {}
  let mut impls : List Nat := []
  let mut laws : List Nat := []
  for i in [0:all.size] do
    let (d, _, _) := all[i]!
    if let some n := keyOf d then byName := byName.insert n (i :: byName.getD n [])
    if let some r := recvOf d then
      byRecv := byRecv.insert r (i :: byRecv.getD r [])
      if !globals.contains r then
        let k := "$" ++ ((d.name.splitOn "$").getD 1 "")
        byMeth := byMeth.insert k (i :: byMeth.getD k [])
    if let .impl _ := d then impls := impls ++ [i]
    if let .law _ := d then laws := laws ++ [i]
  -- (the `@unroll` / `@rolled` hints of every file: they name loops by position, not by name)
  let mut kept : Array Bool := all.map fun (d, _, f) => isRoot opts rootPkg f || d matches .loopHints _
  let mut keptNames : Std.HashSet String := {}
  let mut work : List Nat := (List.range all.size).filter (kept[·]!)
  let mut more := true
  while more do
    while !work.isEmpty do
      let i := work.head!
      work := work.tail
      let (d, refs, _) := all[i]!
      if let some n := keyOf d then keptNames := keptNames.insert n
      let mut next : List (List Nat) := []
      for r in refs do
        next := byName.getD r [] :: byRecv.getD r [] :: byMeth.getD r [] :: next
      if let some n := keyOf d then next := byRecv.getD n [] :: next
      for js in next do
        for j in js do
          if !kept[j]! then
            match all[j]!.1 with
            | .law _ => pure ()
            | _ => kept := kept.set! j true; work := j :: work
    -- an impl whose trait is kept and whose type is kept or built in
    more := false
    for j in impls do
      if kept[j]! then continue
      let .impl im := all[j]!.1 | continue
      -- a method call names neither the trait nor the impl: an impl comes with its type,
      -- or, for a built-in type, with any kept declaration of its package
      let pkgKept := (List.range all.size).any fun k => kept[k]! && all[k]!.2.2.seg.pkg == all[j]!.2.2.seg.pkg
      let want := match headName im.head with
        | some h => if globals.contains h then keptNames.contains h else pkgKept
        | none => pkgKept
      if want then
        kept := kept.set! j true; work := j :: work; more := true
    -- with `depLaws`: a law that mentions a kept declaration
    if opts.depLaws then
      for j in laws do
        if kept[j]! then continue
        if all[j]!.2.1.any keptNames.contains then
          kept := kept.set! j true; work := j :: work; more := true
  let out := (all.zip kept).toList.filterMap fun ((d, _, _), k) => if k then some d else none
  let owner := (all.zip kept).toList.filterMap fun ((d, _, f), k) =>
    if k then (match d with
      | .impl _ | .limits .. | .budget .. | .sandbox .. | .consensus .. | .loopHints .. => none
      | d => some (d.name, f.seg.pkg)) else none
  let transparent := t.decls.toList.filterMap fun g => if g.transparent then some g.gname else none
  -- the statement text of every kept law, from its source lines
  let lines := (src.splitOn "\n").toArray
  let lawText := out.filterMap fun d => match d with
    | .law l =>
      let stop := if l.proof.isSome then l.proofPos.line else l.pos.line + 1
      let body := (List.range (stop - l.pos.line)).map fun k => (lines[l.pos.line - 1 + k]?.getD "")
      let txt := (" ".intercalate (body.map (·.trimAscii.toString))).trimAscii.toString
      let txt := ((txt.splitOn " proof by").headD txt).trimAscii.toString
      some (l.name, txt)
    | _ => none
  let mut hiddenErrs : Array (Pos × String × String) := #[]
  let mut aliasSrc : Array (Pos × String × String) := #[]
  for i in [0:renamed.size] do
    if kept[i]! then
      let (_, _, hs, as_) := renamed[i]!
      for h in hs do hiddenErrs := hiddenErrs.push h
      for a in as_ do aliasSrc := aliasSrc.push a
  let reexported ← t.crossReexports
  let publicKeys ← t.publicKeys
  return { prog := { decls := out, hiddenErrs := hiddenErrs.toList, aliasSrc := aliasSrc.toList },
           owner, transparent, segs, rootPkg, lawText, toks, reexported, publicKeys }

end Clever.Pkg
