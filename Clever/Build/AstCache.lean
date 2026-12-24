import Clever.Build.Region
import Clever.Pkg.Resolve
import Clever.Hash.Fast

/-!
The parsed files of a package build, kept in `$CLEVER_CACHE/ast`: a file whose text and place
in the combined source did not change is neither lexed nor parsed again (`Pkg.parseFile` is a
function of those). An entry is the objects themselves, mapped back in
(`Build.Region`), so it is good only for the compiler that wrote it, which its key
names (`Build.Region`).
-/

namespace Clever.Build.AstCache
open System (FilePath)

/-- What an entry holds: its whole key, and what `Pkg.parseFile` answered. -/
structure Entry where
  key : String
  file : Pkg.PFile
  toks : Array Syntax.Token
  deriving Inhabited

/-- Everything `Pkg.parseFile s i` reads, and the compiler. -/
private def keyOf (compiler : String) (s : Pkg.Seg) (i : Nat) : String :=
  s!"ast1 {compiler} {i} {s.start} {s.isEntry} {repr (s.path, s.pkg, s.mod, s.deps, s.hash)} " ++
    s!"{s.text.utf8ByteSize} {Hash.Fast.hexStr s.text}"

/-- Re-exported for callers (`Pkg.Build` Flow snapshot checksums). -/
abbrev sum64 := Region.sum64

/-- `Pkg.parseFile` of every file of the combined source `src`, from `dir` where it is there,
else parsed now and kept. `none`: the file does not parse (`Pkg.resolve` says why). A cache
that cannot be read or written is one that has nothing. -/
def files (dir : FilePath) (compiler src : String) :
    IO (Array (Option (Pkg.PFile × Array Syntax.Token))) := do
  let mut out := #[]
  for (s, i) in (Pkg.segments src).1.zipIdx do
    let key := keyOf compiler s i
    let name := Hash.Fast.hexStr key
    let path := dir / (name.take 2).toString / (name ++ ".ast")
    let mut found := none
    if let some e ← Region.read? Entry path then
      if e.key == key then found := some (e.file, e.toks)
    if found.isNone then
      if let .ok (file, toks) := Pkg.parseFile s i then
        found := some (file, toks)
        Region.write path name ({ key, file, toks } : Entry)
    out := out.push found
  return out

end Clever.Build.AstCache
