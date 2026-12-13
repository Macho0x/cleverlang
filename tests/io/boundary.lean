import Clever.Driver

open Clever

def main : IO Unit := do
  for src in ["export unsafe fun leak(p: RawPtr): RawPtr = p",
              "export fun descriptor(): U64 = 1",
              "export fun scratch(p: &Bytes): U64 = p.len"] do
    let ast ← IO.ofExcept (Syntax.Parser.parseProgram src)
    if (SystemIO.checkPrivate ast).isOk then
      throw (IO.userError "accepted a public platform signature")
  let p ← IO.ofExcept (Driver.systemCore Core.Platform.host)
  unless (p.findFunc? "sysabi_transfer").any (·.origin.isSystem) do
    throw (IO.userError "missing embedded syscall")
  let forged := { p with funcs := p.funcs.map fun f =>
    if f.name == "transfer" then { f with origin := .user } else f }
  if (SystemIO.checkBoundary forged).isOk then
    throw (IO.userError "accepted an unprivileged call to the private platform ABI")
  IO.println "embedded I/O admission and private signatures OK"
  -- Exercise both kinds of specialization on a mixed test AST. The caller
  -- and template are trusted here, but their callback remains user code.
  let demo ← IO.ofExcept (Syntax.Parser.parseProgram "
fun <T> identityOf(x: T): T = x
fun invoke(x: U64, f: (U64) -> U64): U64 = f(x)
fun callback(x: U64): U64 = x
fun caller(): U64 = invoke(identityOf(7u64)) { x -> callback(x) }")
  let tagged := demo.decls.map fun d =>
    if d.name == "callback" then d else SystemIO.mark (.system "fixture") d
  let checked ← IO.ofExcept (Driver.checkAst {demo with decls := tagged})
  for baseName in ["invoke", "identityOf"] do
    unless checked.funcs.any (fun f => f.name.startsWith baseName && f.name != baseName && f.origin.isSystem) do
      throw (IO.userError s!"lost origin during specialization of {baseName}")
  unless (checked.findFunc? "callback").any (·.origin == .user) do
    throw (IO.userError "a callback inherited its caller's privilege")
  IO.println "generic, template and callback origins OK"
