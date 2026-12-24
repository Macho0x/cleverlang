import Clever.Driver
import Clever.Fmt.Format
import Clever.Tools.Test
import Clever.Script.Mode

/-!
# Clever.Script.Run — CleverScript (`.clvs`): `clever script`, `clever promote` (SPEC-v3 §7.1)

A script is the same language with three relaxations:

* **top-level statements**, mixed with declarations, form the function `main(io: Io)` with
  `io` in scope (when they name `io`; otherwise `main()`, which is the same program); its
  result is the value of the last statement (the type is inferred). `clever script` runs it
  with the world (standard input, `--root`, `--net`, the arguments after `--`, as `clever run
  F main`), prints what it writes, then its result unless that is `Unit`;
* **literal defaults**: an unsuffixed integer literal with no expected type is a `U64`;
* **relaxed ownership**: a move of a heap value that is used again later becomes a
  `share()` (`Script.Mode`). Borrow rules and everything else are unchanged.

`clever script F.clvs` runs `main` in the reference interpreter; `clever script --test
F.clvs` runs `clever test` on the script's laws. `clever promote F.clvs -o F.clv` writes the
typed program: every inserted `share()` and literal suffix written out, the top-level
statements moved into `fun main(): T { .. }`, the result formatted by `clever fmt`; it is
an error if the result does not check. `clever script --native` is `Script.Native`. Not
built: the content-hash cache of compiled Flow (it needs `trust`'s hashes, §6.5).

Owner: `script`.
-/

namespace Clever.Script

open Clever.Syntax

/-- Identifier uses and loop extents of a script, from its tokens. -/
def infoOf (toks : Array Token) : Info := Id.run do
  let uses := toks.filterMap fun t => match t.tok with
    | .ident n => some (n, t.pos)
    | _ => none
  let mut loops : Array (Pos × Pos) := #[]
  for k in [0:toks.size] do
    let t := toks[k]!
    if t.tok == .kw .for || t.tok == .kw .while then
      -- skip the header `( .. )`, then the body: a `{ .. }` block or the rest of the line
      let mut j := k + 1
      let mut depth := 0
      let mut stop : Option Pos := none
      let mut started := false
      while stop.isNone && j < toks.size do
        let u := toks[j]!
        match u.tok with
        | .lparen | .lbracket => depth := depth + 1
        | .rparen | .rbracket => depth := depth - 1
        | .lbrace =>
          depth := depth + 1
          started := true
        | .rbrace =>
          depth := depth - 1
          if started && depth == 0 then stop := some u.stop
        | .newline | .eof =>
          if depth == 0 && !started && j > k + 1 && toks[j - 1]!.tok != .rparen then
            stop := some u.pos
        | _ => pure ()
        j := j + 1
      loops := loops.push (t.pos, stop.getD (toks.back?.map (·.pos) |>.getD t.pos))
  return { uses, loops }

/-- A script, elaborated. -/
structure Elaborated where
  core : Core.Program
  index : Array Core.Index.Entry
  /-- The script's own declarations and top-level statements. -/
  decls : List Decl
  stmts : List Stmt
  /-- The implicit `main` takes `io: Io` (the statements name `io`). -/
  usesIo : Bool := false

/-- The script's own text: all of `src`, or the entry file of a combined source (a script
with imports, `Pkg.combine`), whose line 1 is line 1 of `src`. -/
def ownText (src : String) : String :=
  if !Pkg.isCombined src then src else
    (((Pkg.segments src).1.find? (·.isEntry)).map (·.text)).getD src

/-- `elaborate`, with errors at lines of the combined source. -/
private def elaborateCombined (src : String) : Except String Elaborated := do
  let combined := Pkg.isCombined src
  let entry := (Pkg.segments src).1.find? (·.isEntry)
  if combined && entry.any (!·.pkg.isEmpty) then
    throw "a script that is part of a package is not supported yet (SPEC-v3 §7.9)"
  let toks ← Lexer.tokenize (ownText src)
  Parser.checkReserved toks
  let (hdr, rest) ← if combined then Parse.Packages.splitHeader toks else pure ({}, toks)
  let (prog, stmts) ← Parser.parseScriptP.run' { toks := rest }
  let mut decls := prog.decls
  -- the statements see `io` (SPEC-v3 §7.1) when they name it
  let usesIo := !stmts.isEmpty && toks.any fun t => t.tok == .ident "io"
  if !stmts.isEmpty then
    if let some d := decls.find? (·.name == "main") then
      throw (d.pos.errorAt "a script with top-level statements has an implicit `main`; rename this declaration")
    let p := (stmts.head!).pos
    let params : List Param := if usesIo then [{ pos := p, name := "io", ty := .named p "Io" }] else []
    decls := decls ++ [.func { pos := p, name := "main", params, ret := none,
                               body := .expr (.block p stmts) }]
  -- the preludes a script uses (the standard capabilities when it names `io`)
  let ast ← match combined, entry with
    | true, some seg =>
      let p := (stmts.head?.map (·.pos)).getD ⟨1, 1⟩
      let named := if usesIo then #[{ tok := .ident "Io", pos := p, stop := p : Token }] else #[]
      let file : Pkg.PFile := { seg, idx := 0, hdr, decls, mods := [] }
      let r ← Pkg.resolve src { parsed := #[some (file, named ++ toks)] }
      Driver.finishParse r.prog src r.toks
    | _, _ => Driver.finishParse { decls } (if usesIo then src ++ "\nIo" else src)
  let (core, index) ← Driver.checkAstWith ast true (some (infoOf toks))
  return { core, index, decls := prog.decls, stmts, usesIo }

/-- Parse and elaborate a script's source (as `Driver.loadSource` reads it). The packages a
script imports are resolved as those of a single-file program (`Pkg.resolve`), with the
script as the entry file. -/
def elaborate (src : String) : Except String Elaborated :=
  (elaborateCombined src).mapError (Pkg.relocate src)

def readScript (file : String) : IO (Option String) := do
  try return some (← Driver.loadSource file)
  catch e =>
    IO.eprintln s!"clever: cannot read {file}: {e}"
    return none

/-- `clever script F.clvs`: run `main`, print its result (exit 3 on a trap). The fast
interpreter runs it (SPEC-v3 §6.11); `--interp=spec` the reference. -/
def cmdRun (file : String) (engine : Flow.InterpFast.Engine := .fast)
    (root net : Option String := none) (progArgs : List String := []) : IO UInt32 := do
  let some src ← readScript file | return 2
  match elaborate src with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok el =>
    if el.core.funcs.any (·.name == "clever_main") then
      match ← Driver.runWorld el.core 0 0 engine root net progArgs with
      | .ok code => return code
      | .error e => IO.eprintln (Driver.formatError file e); return 1
    unless el.core.funcs.any (·.name == "main") do
      IO.eprintln s!"{file}: nothing to run: no top-level statements and no `main`"
      return 2
    match Driver.toFlow el.core .interp >>= fun m =>
        Flow.InterpFast.runFunctionWith engine { fuel := 1000000000 } el.core m "main" [] with
    | .error e => IO.eprintln (Driver.formatError file e); return 1
    | .ok r =>
      IO.println r.render
      return (if r.outcome matches .ok _ then 0 else 3)

/-- `clever script --test F.clvs [--law NAME] [--seed S] [--n N]`: `clever test` on the
script's laws (or only `only`). -/
def cmdTest (file : String) (n seed : Nat) (only : Option String := none) : IO UInt32 := do
  let some src ← readScript file | return 2
  match elaborate src >>= fun el => Tools.Harness.build el.core with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok h =>
    if let some l := only then
      unless h.cases.any (·.name == l) do
        IO.eprintln s!"clever script --test: {file} has no law named `{l}`"
        return 2
    let results := h.testAll n seed only
    for r in results do
      for l in r.lines file n seed "clever script --test" do IO.println l
    IO.println s!"{results.length} laws (tested, not proven)"
    return (if results.any (·.status == "fail") then 4 else 0)

/-! ## Promotion -/

/-- Text edits: at a source position, a replacement for the token there. -/
structure Edit where
  pos : Pos
  /-- The token's text is replaced by this text (`{t}` stands for the token's text). -/
  repl : String → String

/-- Apply token edits to `src` (positions are of tokens of `src`). -/
def applyEdits (src : String) (toks : Array Token) (edits : List Edit) : String := Id.run do
  let cs := src.toList.toArray
  let ls := Fmt.Lines.make cs
  let mut out := ""
  let mut k := 0
  for t in toks do
    match edits.find? (·.pos == t.pos) with
    | none => pure ()
    | some e =>
      let a := ls.index t.pos
      let b := ls.index t.stop
      out := out ++ Fmt.slice cs k a ++ e.repl (Fmt.slice cs a b)
      k := b
  return out ++ Fmt.slice cs k cs.size

/-- The text of `src` from position `a` (inclusive) to `b` (exclusive), by lines. -/
def textBetween (src : String) (a : Pos) (b : Option Pos) : String :=
  let cs := src.toList.toArray
  let ls := Fmt.Lines.make cs
  let i := ls.starts[a.line - 1]?.getD 0
  let j := match b with
    | some b => ls.starts[b.line - 1]?.getD cs.size
    | none => cs.size
  Fmt.slice cs i j

/-- The typed program of a script (`clever promote`). -/
def promote (src : String) : Except String String := do
  let el ← elaborate src
  let packages := (src.drop (ownText src).length).toString
  let src := ownText src
  let toks := ((← Lexer.tokenize src).filter (·.tok != .newline))
  let edits : List Edit := el.index.toList.filterMap fun e =>
    if e.what == "litU64" then some { pos := e.pos, repl := (· ++ "u64") }
    else if e.what == "share" then some { pos := e.pos, repl := (· ++ ".share()") }
    else none
  let edited := applyEdits src toks edits
  -- top-level items in source order; each owns the lines up to the next one
  let items : List (Pos × Bool) :=
    ((el.decls.map (fun d => (d.pos, true))) ++ el.stmts.map (fun s => (s.pos, false))).mergeSort
      (fun a b => !Pos.lt b.1 a.1)
  let firstLine := (items.head?.map (·.1.line)).getD 1
  let header := textBetween edited ⟨1, 1⟩ (some ⟨firstLine, 1⟩)
  let mut declText := ""
  let mut mainText := ""
  let mut rest := items
  while !rest.isEmpty do
    let (p, isDecl) := rest.head!
    rest := rest.tail
    let next := rest.head?.map (·.1)
    -- an item that starts on the line of the previous one was already taken with it
    let chunk := textBetween edited ⟨p.line, 1⟩ (next.map fun q => ⟨q.line, 1⟩)
    if next.any (·.line == p.line) then
      throw (p.errorAt "promote: put each top-level declaration and statement on its own line")
    if isDecl then declText := declText ++ chunk else mainText := mainText ++ chunk
  let ret := match el.core.funcs.find? (fun f => f.name == "main" || f.name == "clever_main") with
    | some f => if f.ret == Core.Ty.unit then "" else s!": {f.ret}"
    | none => ""
  let params := if el.usesIo then "io: Io" else ""
  let mainDecl := if el.stmts.isEmpty then "" else
    let body := "\n".intercalate ((mainText.splitOn "\n").map fun l =>
      if l.isEmpty then l else "  " ++ l)
    s!"\nfun main({params}){ret} \{\n{body.trimAsciiEnd.toString}\n}\n"
  let out ← Fmt.format (header ++ declText.trimAsciiEnd.toString ++ "\n" ++ mainDecl)
  -- the promoted program must check as an ordinary `.clv`
  match Driver.frontend (out ++ packages) with
  | .ok _ => pure out
  | .error e => throw s!"promote: the typed program does not check: {e}"

def cmdPromote (file : String) (out : Option String) : IO UInt32 := do
  let some src ← readScript file | return 2
  match promote src with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok text =>
    match out with
    | some p => IO.FS.writeFile p text
    | none => IO.print text
    return 0

end Clever.Script
