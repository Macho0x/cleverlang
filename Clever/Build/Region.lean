import Lean.CompactedRegion

/-!
Objects kept in a file and mapped back in (`Lean.CompactedRegion`): good only for the compiler
that wrote them, which the caller's name for the file must say, and read as the type the
writer had. Mapping a damaged file would crash the compiler, so each has its bytes' checksum
beside it (`.sum`), checked first.
-/

namespace Clever.Build.Region
open System (FilePath)

/-- A checksum of `bytes` (`runtime/clever_exit.c`; `Hash.Fast` is ten times the cost here). -/
@[extern "clever_sum64"]
private opaque sum64 (bytes : @& ByteArray) : UInt64

private unsafe def readImpl (α : Type) [Nonempty α] (path : FilePath) : IO α :=
  -- (the region is never freed: the objects live in it)
  return (← Lean.CompactedRegion.read (α := α) path #[]).1

@[implemented_by readImpl] private opaque readRegion (α : Type) [Nonempty α] (path : FilePath) :
    IO α

private unsafe def writeImpl {α : Type} (path : FilePath) (name : String) (x : α) : IO Unit := do
  discard <| Lean.CompactedRegion.save path (.str .anonymous name) x #[] none

@[implemented_by writeImpl] private opaque writeRegion {α : Type} (path : FilePath)
    (name : String) (x : α) : IO Unit

private def sumFile (path : FilePath) : FilePath := path.toString ++ ".sum"

/-- What `write` put at `path`; `none` where there is nothing sound there. -/
def read? (α : Type) [Nonempty α] (path : FilePath) : IO (Option α) := do
  try
    let sum ← IO.FS.readFile (sumFile path)
    if sum != toString (sum64 (← IO.FS.readBinFile path)) then return none
    return some (← readRegion α path)
  catch _ => return none

/-- Keep `x` at `path`. A cache that cannot be written is one that has nothing. -/
def write {α : Type} (path : FilePath) (name : String) (x : α) : IO Unit := do
  try
    if let some d := path.parent then IO.FS.createDirAll d
    let tmp : FilePath := s!"{path}.tmp{← IO.Process.getPID}"
    writeRegion tmp name x
    let sum := toString (sum64 (← IO.FS.readBinFile tmp))
    IO.FS.rename tmp path
    IO.FS.writeFile tmp sum
    IO.FS.rename tmp (sumFile path)
  catch _ => pure ()

end Clever.Build.Region
