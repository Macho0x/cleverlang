import Clever.Syntax.Parser
import Clever.Core.Walk

namespace Clever.SystemIO

open Core

/-- The complete allowlist. No source read by the package loader participates.
Keep in sync with the embedded files (include_str revision 5). -/
def sources : List (String × String) := [
  ("memory.clvr", include_str "../../lib/std/src/sys/memory.clvr"),
  ("handles.clvr", include_str "../../lib/std/src/sys/handles.clvr"),
  ("console.clvr", include_str "../../lib/std/src/sys/console.clvr"),
  ("clock.clvr", include_str "../../lib/std/src/sys/clock.clvr"),
  ("args.clvr", include_str "../../lib/std/src/sys/args.clvr"),
  ("files.clvr", include_str "../../lib/std/src/sys/files.clvr"),
  ("metadata.clvr", include_str "../../lib/std/src/sys/metadata.clvr"),
  ("scan.clvr", include_str "../../lib/std/src/sys/scan.clvr"),
  ("listing.clvr", include_str "../../lib/std/src/sys/listing.clvr"),
  ("network.clvr", include_str "../../lib/std/src/sys/network.clvr"),
  ("sockets.clvr", include_str "../../lib/std/src/sys/sockets.clvr"),
  ("poll.clvr", include_str "../../lib/std/src/sys/poll.clvr")]

def mark (origin : ModuleOrigin) : Syntax.Decl → Syntax.Decl
  | .func f => .func { f with origin, isUnsafe := f.isUnsafe || (origin.isSystem && f.isExtern) }
  | .data d => .data { d with capMembers := d.capMembers.map fun f => { f with origin } }
  | d => d

/-- Even a scalar could represent an fd. The private unit has no Clever-facing
exports at all. C dispatch roots are selected only after checking the unit. -/
def checkPrivate (prog : Syntax.Program) : Except String Unit := do
  for d in prog.decls do
    if let .func f := d then
      if f.isExport then
        throw (f.pos.errorAt "a system module cannot export platform handles or scratch storage")

def program : Except String Syntax.Program := do
  let mut ds := []
  for (file, src) in sources do
    let p ← (Syntax.Parser.parseProgram src).mapError (s!"sys/{file}:" ++ ·)
    checkPrivate p
    ds := ds ++ p.decls.map (mark (.system file))
  return { decls := ds }

/-- Inspect nested fields too. A record or alias must not hide a foreign
address in a host signature, including after generic specialization. -/
private partial def hasAddress (env : RecordEnv) (seen : List String) : Ty → Bool
  | .rawPtr => true
  | .tuple ts => ts.any (hasAddress env seen)
  | .array t _ | .slice t | .buf t => hasAddress env seen t
  | .adt n ts => ts.any (hasAddress env seen) || hasAddress env seen (.record n)
  | .record n =>
    !seen.contains n && (env.find? n).any fun d =>
      (d.fields ++ d.variants.flatMap (·.fields)).any fun field =>
        hasAddress env (n :: seen) field.ty
  | _ => false

/-- Check the defining function after specialization. A privileged caller
cannot confer its origin on a user callback, nor can a package import the
private unit. Only private code can call its syscalls. -/
def checkBoundary (p : Core.Program) : Except String Unit := do
  let privateNames : Std.HashSet String := p.funcs.foldl (fun names f =>
    if f.origin.isSystem then names.insert f.name else names) {}
  for f in p.funcs do
    if !f.origin.isSystem then
      if f.isExport || f.isExtern || f.origin == .ioPrelude then
        if (f.ret :: f.params.map (·.ty)).any (hasAddress p.datas []) then
          throw (f.pos.errorAt "a RawPtr cannot cross an export or extern boundary (including nested fields)")
        if f.origin == .ioPrelude && f.ret matches .slice _ then
          throw (f.pos.errorAt "a public system function cannot return borrowed scratch storage")
      if !privateNames.isEmpty then
        for name in f.codeExprs.flatMap Core.Expr.callees do
          if privateNames.contains name then
            throw (f.pos.errorAt s!"private platform operation `{name}` is not available here")

end Clever.SystemIO
