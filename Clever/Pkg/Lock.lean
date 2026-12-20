import Clever.Core.Walk
import Clever.Core.Caps
import Clever.Proof.Sha256
import Clever.Hash.Canon
import Clever.Pkg.Resolve
import Clever.Core.ParOutline

/-!
# Clever.Pkg.Lock — definition hashes and the trust surface in `clever.lock` (SPEC-v3 §8.3, §8.4)

Owner: `packages`. Pure: from the checked Core of a package build (every file of the root
package is a root, the laws of dependencies that mention a used definition are kept,
`Resolve.Options.depLaws`) it computes, **per dependency**, the lines `clever.lock` records,
and compares two such sets.

What a dependency contributes is only what the build **uses** (the definitions reachable
from the root package, §8.3), so an update that changes nothing used is no change. Per
dependency, sorted:

```
def <name> <kind> code=sha256:… spec=sha256:… [sig=(T1, &T2): R]   every used definition
requires <fn>#<k> <text>  /  ensures <fn>#<k> <text>                its contracts, as written
extern <symbol> pure=<b> models=<g|-> sig=(..): R                    every extern it declares
cap <class> models <model>                                           every capability class
intrinsic <name>                                                     hardware intrinsics and
                                                                     primitive families used
law <name> <claimed|tested> <statement>                              its laws about used code
```

`claimed` means the law carries a proof clause (`proof by ..`) that the lock has **not**
checked: the lock is a pure function of the sources (hermetic, §8.5), so it cannot run the
prover, and a proof clause is only a claim until `clever prove` (or `clever update --review`,
which re-proves a new version's laws and refuses `--accept` when one fails) checks it.
`tested` means the law has no proof clause. The lock never says `proven`: a false law with a
`proof by lean: decide` clause would otherwise be recorded as proven (SPEC-v3 §8.4). `unsafe` blocks, comptime, macros, floats and
`FastF32` (§8.4) are added by the streams that build them (§15).

**Hashes.** A definition's code and spec hashes are the content hashes of §6.4
(`Hash.hashProgram`, what `clever hash` prints): Merkle hashes, so a change in a callee also
changes its callers' code hashes.
-/

namespace Clever.Pkg

open Clever.Core

/-- `repr` text without source positions (`{ line := l, col := c }`). -/
def stripPositions (s : String) : String :=
  match s.splitOn "{ line := " with
  | [] => s
  | first :: rest => rest.foldl (fun acc part =>
      -- part = "<l>, col := <c> }<more>"
      match part.splitOn " }" with
      | p :: more => if (p.splitOn ", col := ").length == 2 then acc ++ "_" ++ " }".intercalate more
                     else acc ++ "{ line := " ++ part
      | [] => acc ++ "{ line := " ++ part) first

def sha (s : String) : String := "sha256:" ++ Proof.Sha256.hexOfString s

def codeHashOf {α} [Repr α] (x : α) : String := sha (stripPositions (reprStr x))

/-- The parts of a function that run (body, contracts that are checked, the flags that change
code) and the parts that do not (laws about it). -/
def funcCode (f : Func) : Func :=
  { f with pos := {}, ensures := [], noabort := false, noabortStrict := false,
           cold := false, inlineAlways := false, musttail := false, preserveNone := false,
           requires := f.requires.map fun r => { r with text := "" }, eff := {} }

def funcSpec (f : Func) : List Ensures × Bool × Bool :=
  (f.ensures.map fun e => { e with text := "" }, f.noabort, f.noabortStrict)

/-- `(name, kind, code, spec)` for every definition of a program: the content hashes of
SPEC-v3 §6.4 (`Hash.hashProgram`, the same as `clever hash`). -/
def defHashes (p : Program) : List (String × String × String × String) :=
  let kindOf (n k : String) : String :=
    if k == "fun" || k == "generic" then
      match (p.funcs ++ p.generics).find? (·.name == n) with
      | some f => if f.isExtern then "extern" else if f.tparams.isEmpty then "fun" else "generic"
      | none => k
    else k
  (Hash.hashProgram p).map fun e => (e.name, kindOf e.name e.kind, "sha256:" ++ e.code, "sha256:" ++ e.spec)

/-- `(T1, &T2, &mut T3): R` -/
def sigOf (f : Func) : String :=
  let ps := f.params.map fun q =>
    (match q.mode with | .own => "" | .ref => "&" | .refMut => "&mut ") ++ toString q.ty
  s!"({", ".intercalate ps}): {f.ret}"

/-- `s` with every occurrence of a gname `g` of `keys` (not inside a longer name) written as its
key (`Resolved.publicKeys`). -/
def withKeys (keys : List (String × String)) (s : String) : String := Id.run do
  if keys.isEmpty || !(s.splitOn "::/").length > 1 then return s
  let word (c : Char) := c.isAlphanum || c == '_'
  let mut out := s
  for (g, k) in keys do
    let parts := out.splitOn g
    if parts.length < 2 then continue
    let mut acc := parts.headD ""
    for p in parts.drop 1 do
      -- a match ends where the name ends (`fetch` is not the start of `fetchAll`) and starts
      -- where one starts
      let endsOk := p.isEmpty || !word (p.get 0)
      let startsOk := acc.isEmpty || !(word acc.back || acc.back == ':' || acc.back == '/')
      acc := acc ++ (if endsOk && startsOk then k else g) ++ p
    out := acc
  return out

/-- One line of the lock: its key (the first two words) and the rest. -/
structure Item where
  kind : String
  name : String
  rest : String
  deriving Repr, BEq, Inhabited

def Item.render (i : Item) : String :=
  s!"  {i.kind} {i.name}" ++ (if i.rest.isEmpty then "" else " " ++ i.rest)

/-- The package whose file holds line `ln` of the combined source. -/
def pkgOfLine (r : Resolved) (ln : Nat) : Option String :=
  -- (a file of `k` newlines has `k + 1` lines: `(text.splitOn "\n").length`, counted)
  (r.segs.find? fun s => s.start ≤ ln &&
    ln < s.start + s.text.foldl (fun n c => if c == '\n' then n + 1 else n) 1).map (·.pkg)

/-- The package a definition of the program belongs to. A gname `a/b::x` is in package `a.b`;
anything else (an extern, a prelude function, the root package's own names) is looked up in
`owner`. What a `<..>` names does not count: an instance `f<a::T>` belongs to its generic's
package. A method or a law of an impl (`Tr.m<H>`) belongs to the package of the impl, which
neither its trait nor its head tells (`impl a::Tr for Mine` is the root package's, `impl Eq
for a::T` written in `a` is `a`'s): the impl's position does. -/
def pkgOfWith (owner : String → Option String) (r : Resolved) (p : Program) (n : String) :
    Option String :=
  let plain (n : String) : Option String :=
    match ((n.splitOn "<").headD n).splitOn "::" with
    | q :: _ :: _ => some (q.replace "/" ".")
    | _ => owner n
  -- an impl without a package's name in it is the root package's or the prelude's
  if (n.splitOn "::").length ≤ 1 || !n.contains '<' then plain n else
  let n := (n.splitOn Core.ParOutline.parMark).headD n
  let impls := p.impls ++ p.genericImpls.map fun (tr, h, _, _) => (tr, h)
  match impls.find? fun (tr, h) => n.startsWith s!"{tr}." && n.endsWith s!"<{toString h}>" with
  | none => plain n
  | some (tr, h) =>
    -- a method of the impl itself (a default method's instance is the trait's)
    let fs := (p.funcs ++ p.generics).filter fun f =>
      f.name.startsWith s!"{tr}." && f.name.endsWith s!"<{toString h}>" &&
        (f.instOf.map (·.1 |>.endsWith ">")).getD true
    match fs.find? (·.name == n) <|> fs.head? with
    | some f => pkgOfLine r f.pos.line <|> plain n
    | none => plain n

/-- `owner` as a map: the first entry of each name (what `owner.find?` finds). -/
def ownerIndex (r : Resolved) : Std.HashMap String String :=
  r.owner.foldl (fun h (n, k) => if h.contains n then h else h.insert n k) {}

/-- `pkgOfWith` with `owner` looked up by `find?`. -/
def pkgOf (r : Resolved) (p : Program) (n : String) : Option String :=
  pkgOfWith (fun n => (r.owner.find? (·.1 == n)).map (·.2)) r p n

/-- One line, flattened (a statement spanning lines becomes one). -/
def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map (·.trimAscii.toString) |>.filter (· != ""))

private def rawOpName : Core.SliceOp → Option String
  | .rawAlloc => some "rawAlloc"
  | .rawFree => some "rawFree"
  | .rawLoad => some "rawLoad"
  | .rawStore => some "rawStore"
  | .rawOffset => some "rawOffset"
  | _ => none

mutual
private partial def unsafeBlocksE : Syntax.Expr → List Syntax.Expr
  | .call _ "unsafe" [.mk _ none b@(.block ..) _] => b :: unsafeBlocksE b
  | .unary _ _ a | .field _ a _ | .tupleField _ a _ | .tryE _ a | .unwrap _ a | .isE _ a .. =>
    unsafeBlocksE a
  | .binary _ _ l r | .index _ l r | .elvis _ l r =>
    unsafeBlocksE l ++ unsafeBlocksE r
  | .call _ _ as | .tyCall _ _ _ as | .vecCons _ _ _ _ as | .bufCons _ _ _ as =>
    as.flatMap fun a => unsafeBlocksE a.value
  | .methodCall _ r _ as =>
    unsafeBlocksE r ++ as.flatMap fun a => unsafeBlocksE a.value
  | .safeMember _ r _ as =>
    unsafeBlocksE r ++ (as.getD []).flatMap fun a => unsafeBlocksE a.value
  | .ifE _ c t e =>
    unsafeBlocksE c ++ unsafeBlocksE t ++ (e.map unsafeBlocksE |>.getD [])
  | .whenE _ arms e =>
    arms.flatMap (fun a => unsafeBlocksE a.cond ++ unsafeBlocksE a.body) ++
      (e.map unsafeBlocksE |>.getD [])
  | .whenS _ s arms e =>
    unsafeBlocksE s ++ arms.flatMap (fun a => unsafeBlocksE a.body) ++
      (e.map unsafeBlocksE |>.getD [])
  | .block _ ss | .lambda _ _ ss => ss.flatMap unsafeBlocksS
  | .arena _ b => unsafeBlocksE b
  | .arrayLit _ es | .tuple _ es | .strLit _ _ es => es.flatMap unsafeBlocksE
  | .arrayRepeat _ e _ => unsafeBlocksE e
  | .parReduce _ _ g _ srcs b =>
    (g.map unsafeBlocksE |>.getD []) ++
      srcs.flatMap (fun c => unsafeBlocksE c.src ++ unsafeBlocksE c.size) ++
      unsafeBlocksE b
  | _ => []

private partial def unsafeBlocksLV : Syntax.LValue → List Syntax.Expr
  | .var .. => []
  | .index _ b i => unsafeBlocksLV b ++ unsafeBlocksE i
  | .field _ b _ => unsafeBlocksLV b

private partial def unsafeBlocksS : Syntax.Stmt → List Syntax.Expr
  | .valDecl _ _ _ e | .varDecl _ _ _ e | .expr _ e | .valTuple _ _ e => unsafeBlocksE e
  | .assign _ lv _ e => unsafeBlocksLV lv ++ unsafeBlocksE e
  | .ret _ e => (e.map unsafeBlocksE |>.getD [])
  | .forRange _ _ _ lo hi b | .lanesFor _ _ _ _ lo hi b =>
    unsafeBlocksE lo ++ unsafeBlocksE hi ++ b.flatMap unsafeBlocksS
  | .forChunks _ _ _ srcs b =>
    srcs.flatMap (fun c => unsafeBlocksE c.src ++ unsafeBlocksE c.size) ++ b.flatMap unsafeBlocksS
  | .whileLoop _ c m b =>
    unsafeBlocksE c ++ (m.map unsafeBlocksE |>.getD []) ++ b.flatMap unsafeBlocksS
  | .forIn _ _ s b => unsafeBlocksE s ++ b.flatMap unsafeBlocksS
  | .brk _ => []
end

private def funBodyUnsafeBlocks : Syntax.FunBody → List Syntax.Expr
  | .expr e => unsafeBlocksE e
  | .block _ ss => ss.flatMap unsafeBlocksS
  | .none => []

/-- The package that owns line `ln` of the combined source, if it is a dependency. -/
private def depOfPos (r : Resolved) (ln : Nat) : Option String :=
  match r.segs.find? fun s =>
      !s.isEntry && s.start ≤ ln && ln < s.start + (s.text.splitOn "\n").length with
  | some s => if s.pkg == r.rootPkg || s.pkg == "" then none else some s.pkg
  | none => none

private def visitSyntaxFns (r : Resolved) (dep : String → Option String)
    (k? : Option String) (name : String) (fd : Syntax.FunDecl)
    (acc : List (String × Item)) : List (String × Item) :=
  let k? := k?.orElse (fun _ => dep name) |>.orElse (fun _ => depOfPos r fd.pos.line)
  match k? with
  | none => acc
  | some k =>
    let acc := if fd.isUnsafe then
      acc ++ [(k, { kind := "unsafe", name, rest := s!"fun code={codeHashOf fd}" })]
    else acc
    let blocks := funBodyUnsafeBlocks fd.body
    blocks.zipIdx.foldl (fun a (b, idx) =>
      a ++ [(k, { kind := "unsafe", name := s!"{name}#block{idx + 1}",
                  rest := s!"block hash={codeHashOf b}" })]) acc

private partial def visitSyntaxDecls (r : Resolved) (dep : String → Option String)
    (ds : List Syntax.Decl) (acc : List (String × Item)) : List (String × Item) :=
  ds.foldl (fun a d => match d with
    | .func fd => visitSyntaxFns r dep (dep fd.name) fd.name fd a
    | .data dd =>
      let kd := dep dd.name
      (dd.capMembers ++ dd.actorMembers ++ dd.members).foldl
        (fun acc fd => visitSyntaxFns r dep kd s!"{dd.name}${fd.name}" fd acc) a
    | .enum ed =>
      let ke := dep ed.name
      ed.members.foldl (fun acc fd => visitSyntaxFns r dep ke s!"{ed.name}${fd.name}" fd acc) a
    | .trait td =>
      let kt := dep td.name
      td.methods.foldl (fun acc fd => visitSyntaxFns r dep kt s!"{td.name}.{fd.name}" fd acc) a
    | .impl im =>
      im.methods.foldl
        (fun acc fd => visitSyntaxFns r dep (depOfPos r fd.pos.line) s!"{im.trait}.{fd.name}" fd acc) a
    | .module _ _ _ sub => visitSyntaxDecls r dep sub a
    | _ => a) acc

/-- The surface of every dependency used by the root package (see the module doc). -/
def surface (r : Resolved) (p : Program) : List (String × List Item) := Id.run do
  let dep (n : String) : Option String :=
    match pkgOf r p n with
    | some k => if k == r.rootPkg || k == "" then none else some k
    | none => none
  let hashes := defHashes p
  let hwFns := p.funcs.filterMap fun f => f.hw.map fun h => (f.name, h)
  let mut items : List (String × Item) := []
  for (n, kind, code, spec) in hashes do
    let some k := dep n | continue
    if kind == "law" then continue
    let sig := match (p.funcs ++ p.generics).find? (·.name == n) with
      | some f => " sig=" ++ sigOf f
      | none => ""
    items := items ++ [(k, { kind := "def", name := n, rest := s!"{kind} code={code} spec={spec}{sig}" })]
  for f in p.funcs ++ p.generics do
    let some k := dep f.name | continue
    for (rq, i) in f.requires.zipIdx do
      items := items ++ [(k, { kind := "requires", name := s!"{f.name}#{i + 1}", rest := oneLine rq.text })]
    for (en, i) in f.ensures.zipIdx do
      items := items ++ [(k, { kind := "ensures", name := s!"{f.name}#{i + 1}", rest := oneLine en.text })]
    if f.isExtern then
      let mo := f.models.getD "-"
      let rest := s!"pure={f.isPure} models={mo} sig={sigOf f}"
      items := items ++ [(k, { kind := "extern", name := f.name, rest })]
    -- hardware intrinsics, primitive families, RawPtr ops and resizeUninit (SPEC-v3 §8.4, §11.4)
    let mut used : List String := []
    let mut rawUsed : List String := []
    let mut usesUninit := false
    for e in f.codeExprs do
      let (u, rw, ru) := foldExpr (fun (s, rw, ru) e => match e with
        | .call _ _ c _ => match hwFns.find? (·.1 == c) with
          | some (_, h) => (if s.contains h then s else s ++ [h], rw, ru)
          | none => (s, rw, ru)
        | .intrinsic _ op _ => let t := (reprStr op).replace "Clever.Core.Intrinsic." ""
                               (if s.contains t then s else s ++ [t], rw, ru)
        | .prim _ op _ =>
          -- the primitive family: the constructor, without its operands
          let t := "prim." ++ (((reprStr op).replace "Clever.Prim." "").splitOn " ").headD ""
          (if s.contains t then s else s ++ [t], rw, ru)
        | .sliceOp _ _ op _ _ _ =>
          let rw := match rawOpName op with
            | some nm => if rw.contains nm then rw else rw ++ [nm]
            | none => rw
          (s, rw, ru || op == .bufResizeUninit)
        | _ => (s, rw, ru)) (used, rawUsed, usesUninit) e
      used := u; rawUsed := rw; usesUninit := ru
    for u in used do
      items := items ++ [(k, { kind := "intrinsic", name := oneLine u, rest := "" })]
    for rw in rawUsed do
      items := items ++ [(k, { kind := "unsafe", name := s!"{f.name}.{rw}", rest := "rawptr" })]
    if usesUninit then
      items := items ++ [(k, { kind := "unsafe", name := s!"{f.name}.resizeUninit", rest := "uninit" })]
  -- `unsafe fun` declarations and `unsafe { .. }` blocks (by hash, SPEC-v3 §8.4, §11.4)
  items := visitSyntaxDecls r dep r.prog.decls items
  for (c, m) in p.caps do
    let some k := dep c | continue
    items := items ++ [(k, { kind := "cap", name := c, rest := s!"models {m}" })]
  for l in p.laws do
    let some k := dep l.name | continue
    let text := ((r.lawText.find? (·.1 == l.name)).map (·.2)).getD ""
    -- a proof clause is a claim here: the lock does not run the prover (see above)
    let st := if l.proof.isSome then "claimed" else "tested"
    let rest := s!"{st} {oneLine text}"
    items := items ++ [(k, { kind := "law", name := l.name, rest })]
  -- a module's public declaration under its public path (`Resolved.publicKeys`)
  unless r.publicKeys.isEmpty do
    items := items.map fun (k, i) => (k, { i with name := withKeys r.publicKeys i.name, rest := withKeys r.publicKeys i.rest })
  let pkgs := (items.map (·.1)).eraseDups.mergeSort (· ≤ ·)
  return pkgs.map fun k =>
    let its := (items.filter (·.1 == k)).map (·.2) |>.eraseDups
    (k, its.mergeSort fun a b => a.kind < b.kind || (a.kind == b.kind && a.name ≤ b.name))

/-- The whole lock file. -/
structure LockFile where
  toolchain : List (String × String) := []
  deps : List (String × List Item) := []
  deriving Inhabited

def LockFile.render (l : LockFile) : String :=
  let head := "# clever.lock (SPEC-v3 §8.4): the trust surface of every dependency this package\n" ++
    "# uses. Written by `clever lock --accept`; `clever build` fails when it differs.\nversion 1\n"
  let tc := String.join (l.toolchain.map fun (k, v) => s!"toolchain {k} {v}\n")
  let ds := String.join (l.deps.map fun (k, its) =>
    s!"dep {k}\n" ++ String.join (its.map (·.render ++ "\n")))
  head ++ tc ++ ds

def parseLock (text : String) : Except String LockFile := do
  let mut l : LockFile := {}
  let mut cur : Option String := none
  let mut ln := 0
  for raw in text.splitOn "\n" do
    ln := ln + 1
    if raw.startsWith "#" || raw.trimAscii.isEmpty then continue
    if raw.startsWith "version " then
      unless raw == "version 1" do throw s!"clever.lock:{ln}: unknown version"
      continue
    if raw.startsWith "toolchain " then
      match ((raw.drop 10).toString.splitOn " ") with
      | k :: rest => l := { l with toolchain := l.toolchain ++ [(k, " ".intercalate rest)] }
      | [] => throw s!"clever.lock:{ln}: bad toolchain line"
      continue
    if raw.startsWith "dep " then
      let k := (raw.drop 4).toString
      cur := some k
      l := { l with deps := l.deps ++ [(k, [])] }
      continue
    if raw.startsWith "  " then
      let some k := cur | throw s!"clever.lock:{ln}: an item outside a `dep`"
      match ((raw.drop 2).toString.splitOn " ") with
      | kind :: name :: rest =>
        let it : Item := { kind, name, rest := " ".intercalate rest }
        l := { l with deps := l.deps.map fun (k', its) => if k' == k then (k', its ++ [it]) else (k', its) }
      | _ => throw s!"clever.lock:{ln}: bad item"
      continue
    throw s!"clever.lock:{ln}: unexpected line"
  return l

private def statusOf (i : Item) : String := (i.rest.splitOn " ").headD ""

private def describe (i : Item) : String :=
  match i.kind with
  | "def" => s!"definition {i.name}"
  | "extern" => s!"extern {i.name}"
  | "law" => s!"law {i.name}"
  | "cap" => s!"capability class {i.name}"
  | "intrinsic" => s!"intrinsic {i.name}"
  | "requires" => s!"requires {i.name}"
  | "ensures" => s!"ensures {i.name}"
  | "unsafe" => s!"unsafe {i.name}"
  | k => s!"{k} {i.name}"

/-- What changed from `old` to `new`, one line per change (`crypto: new extern ext_foo`). -/
def diff (old new : LockFile) : List String := Id.run do
  let mut out : List String := []
  for (k, v) in new.toolchain do
    match old.toolchain.find? (·.1 == k) with
    | some (_, v0) => if v0 != v then out := out ++ [s!"toolchain: {k} changed from {v0} to {v}"]
    | none => out := out ++ [s!"toolchain: new {k} {v}"]
  for (k, v) in old.toolchain do
    unless new.toolchain.any (·.1 == k) do out := out ++ [s!"toolchain: {k} {v} no longer used"]
  let pkgs := ((old.deps ++ new.deps).map (·.1)).eraseDups.mergeSort (· ≤ ·)
  for k in pkgs do
    let o := ((old.deps.find? (·.1 == k)).map (·.2)).getD []
    let n := ((new.deps.find? (·.1 == k)).map (·.2)).getD []
    if o.isEmpty && !n.isEmpty then out := out ++ [s!"{k}: new dependency"]
    if n.isEmpty && !o.isEmpty then out := out ++ [s!"{k}: no longer used"]
    -- a definition under another name with the same code, spec and signature: moved (to
    -- another module), not a new definition and a removed one
    let gone := o.filter fun j => !n.any fun i => j.kind == i.kind && j.name == i.name
    let mut movedFrom : List String := []
    for i in n do
      match o.find? (fun j => j.kind == i.kind && j.name == i.name) with
      | none =>
        match gone.find? (fun j => j.kind == "def" && i.kind == "def" && j.rest == i.rest && !movedFrom.contains j.name) with
        | some j =>
          movedFrom := movedFrom ++ [j.name]
          out := out ++ [s!"{k}: definition {j.name} moved to {i.name} (the same code, spec and signature)"]
        | none => out := out ++ [s!"{k}: new {describe i}"]
      | some j =>
        if j.rest == i.rest then continue
        let msg := match i.kind with
          | "law" =>
            if statusOf j != statusOf i then s!"law {i.name} changed from {statusOf j} to {statusOf i}"
            else s!"law {i.name} changed: {i.rest}"
          | "def" =>
            let part (r : String) (p : String) := ((r.splitOn s!"{p}=").drop 1).headD "" |>.splitOn " " |>.headD ""
            let what := (if part j.rest "code" != part i.rest "code" then ["code"] else []) ++
              (if part j.rest "spec" != part i.rest "spec" then ["spec"] else [])
            let sigOf (r : String) := ((r.splitOn " sig=").drop 1).headD ""
            let sd := if sigOf j.rest != sigOf i.rest then s!"; signature {sigOf j.rest} -> {sigOf i.rest}" else ""
            s!"definition {i.name} changed ({", ".intercalate what}){sd}"
          | _ => s!"{describe i} changed: {j.rest} -> {i.rest}"
        out := out ++ [s!"{k}: {msg}"]
    for j in o do
      unless n.any (fun i => j.kind == i.kind && j.name == i.name) || movedFrom.contains j.name do
        out := out ++ [s!"{k}: {describe j} removed"]
  return out

/-- What each dependency package of a build *uses* of the capability system (SPEC-v3 §4.4,
§8.4), for the `caps = [..]` budgets of `[deps]`: `(package, class, function)` for every
function of the package that takes a capability (a parameter whose type is a capability's
model, or `Io`, which holds every world capability), `extern` for every extern it declares
and `unsafe` for every raw-pointer operation or `unsafe` block. Capabilities cannot be made,
only passed down from `main`, so taking one is the only way to use it. -/
def capUses (r : Resolved) (p : Program) : List (String × String × String) := Id.run do
  let dep (n : String) : Option String :=
    match pkgOf r p n with
    | some k => if k == r.rootPkg || k == "" then none else some k
    | none => none
  let mut out : List (String × String × String) := []
  -- a record that holds a capability (`data Env(val net: Net)`, transitively) hands it to
  -- whoever takes the record: the classes each holder carries
  let mentions (tys c m : String) : Bool :=
    (tys.splitOn s!"\"{m}\"").length > 1 || (tys.splitOn s!"\"{c}\"").length > 1
  let holders := Core.Caps.capHolders p.datas p.caps
  let mut held : List (String × List String) := holders.map (·, [])
  for _ in [0:holders.length + 1] do
    for h in holders do
      let some d := p.datas.find? (·.name == h) | continue
      let tys := reprStr (d.fields.map (·.ty)) ++ reprStr (d.variants.map fun v => v.fields.map (·.ty))
      let mut cs : List String := (p.caps.filter fun (c, m) => mentions tys c m).map (·.1)
      if (tys.splitOn "\"Io\"").length > 1 then cs := cs ++ p.worldCaps
      for (h2, cs2) in held do
        if h2 != h && (tys.splitOn s!"\"{h2}\"").length > 1 then cs := cs ++ cs2
      held := held.map fun (x, old) => if x == h then (x, (old ++ cs).eraseDups) else (x, old)
  for f in p.funcs ++ p.generics do
    let some k := dep f.name | continue
    let tys := reprStr (f.params.map (·.ty)) ++ reprStr f.ret
    for (c, m) in p.caps do
      if mentions tys c m then
        out := out ++ [(k, c, f.name)]
    if (tys.splitOn "\"Io\"").length > 1 then
      for c in p.worldCaps do out := out ++ [(k, c, f.name)]
    for (h, cs) in held do
      if (tys.splitOn s!"\"{h}\"").length > 1 then
        for c in cs do out := out ++ [(k, c, f.name)]
    if f.isExtern then out := out ++ [(k, "extern", f.name)]
  for (k, items) in surface r p do
    for i in items do
      if i.kind == "unsafe" then out := out ++ [(k, "unsafe", i.name)]
  return out.eraseDups

end Clever.Pkg
