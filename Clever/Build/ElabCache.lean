import Clever.Build.Region
import Clever.Core.Elab
import Clever.Hash.Fast

/-!
The elaboration snapshot of a program (`Core.Elab.Snapshot`), kept in `$CLEVER_CACHE/elab`.
The file is named by the compiler, the platform and the files of the build; whether it serves
is decided by the elaborator, which compares the declarations themselves.
-/

namespace Clever.Build.ElabCache
open System (FilePath)

/-- Where the snapshot of the program of the files `paths` lives. -/
def path (dir : FilePath) (compiler platform : String) (paths : List String) : FilePath :=
  let name := Hash.Fast.hexStr s!"elab1 {compiler} {platform} {paths}"
  dir / (name.take 2).toString / (name ++ ".elab")

def read (p : FilePath) : IO (Option Core.Elab.Snapshot) :=
  Region.read? Core.Elab.Snapshot p

def write (p : FilePath) (s : Core.Elab.Snapshot) : IO Unit :=
  Region.write p (p.fileName.getD "elab") s

end Clever.Build.ElabCache
