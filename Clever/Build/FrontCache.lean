import Clever.Build.AstCache
import Clever.Build.ElabCache
import Clever.Pkg.Resolve

/-!
What the front end of a package build can start from: the parsed files (`Build.AstCache`) and
the elaboration snapshot (`Build.ElabCache`), both under one cache directory.
-/

namespace Clever.Build.FrontCache
open System (FilePath)

structure Loaded where
  parsed : Array (Option (Pkg.PFile × Array Syntax.Token)) := #[]
  snap : Option Core.Elab.Snapshot := none
  /-- Where the snapshot lives; `none`: nothing is cached. -/
  snapPath : Option FilePath := none

/-- What `dir` holds for the combined source `src` (a single file is not cached: it is small).
`CLEVER_ELAB_CACHE=0` elaborates everything (to compare). -/
def load (dir : FilePath) (compiler : String) (platform : Core.Platform) (src : String) :
    IO Loaded := do
  unless Pkg.isCombined src do return {}
  let parsed ← AstCache.files (dir / "ast") compiler src
  if (← IO.getEnv "CLEVER_ELAB_CACHE") == some "0" then return { parsed }
  let p := ElabCache.path (dir / "elab") compiler (reprStr platform)
    ((Pkg.segments src).1.map (·.path))
  return { parsed, snap := ← ElabCache.read p, snapPath := some p }

/-- Keep the snapshot the elaborator made, when it made one. It makes none where the loaded one
served. -/
def Loaded.keep (l : Loaded) (new : Option Core.Elab.Snapshot) : IO Unit := do
  if let some p := l.snapPath then
    if (← IO.getEnv "CLEVER_ELAB_VERBOSE") == some "1" then
      IO.eprintln s!"clever cache: elaboration {if new.isNone then "resumed from the snapshot" else "whole, snapshot written"}"
    if let some s := new then ElabCache.write p s

end Clever.Build.FrontCache
