import Lean.CompactedRegion
import Clever.Pkg.Resolve
import Clever.Hash.Fast

/-!
The parsed files of a package build, kept in `$CLEVER_CACHE/ast`: a file whose text and place
in the combined source did not change is neither lexed nor parsed again (`Pkg.parseFile` is a
function of those). An entry is the objects themselves, mapped back in
(`Lean.CompactedRegion`), so it is good only for the compiler that wrote it, which its key
names. Mapping a damaged entry would crash the compiler: each has its bytes' hash beside it
(`.sum`), checked first.
-/

namespace Clever.Build.AstCache
open System (FilePath)

/-- What an entry holds: its whole key, and what `Pkg.parseFile` answered. -/
structure Entry where
  key : String
  file : Pkg.PFile
  toks : Array Syntax.Token

/-- Everything `Pkg.parseFile s i` reads, and the compiler. -/
private def keyOf (compiler : String) (s : Pkg.Seg) (i : Nat) : String :=
  s!"ast1 {compiler} {i} {s.start} {s.isEntry} {repr (s.path, s.pkg, s.mod, s.deps, s.hash)} " ++
    s!"{s.text.utf8ByteSize} {Hash.Fast.hexStr s.text}"

/-- A checksum of `bytes` (`runtime/clever_exit.c`; `Hash.Fast` is ten times the cost here). -/
@[extern "clever_sum64"]
private opaque sum64 (bytes : @& ByteArray) : UInt64

private unsafe def readImpl (path : FilePath) : IO Entry :=
  -- (the region is never freed: the entry's objects live in it)
  return (← Lean.CompactedRegion.read (α := Entry) path #[]).1

@[implemented_by readImpl] private opaque read (path : FilePath) : IO Entry :=
  throw (IO.userError "unreachable")

private unsafe def writeImpl (path : FilePath) (name : String) (e : Entry) : IO Unit := do
  discard <| Lean.CompactedRegion.save path (.str .anonymous name) e #[] none

@[implemented_by writeImpl] private opaque write (path : FilePath) (name : String) (e : Entry) :
    IO Unit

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
    let sum : FilePath := path.toString ++ ".sum"
    let mut found := none
    try
      if (← IO.FS.readFile sum) == toString (sum64 (← IO.FS.readBinFile path)) then
        let e ← read path
        if e.key == key then found := some (e.file, e.toks)
    catch _ => pure ()
    if found.isNone then
      if let .ok (file, toks) := Pkg.parseFile s i then
        found := some (file, toks)
        try
          if let some d := path.parent then IO.FS.createDirAll d
          let tmp : FilePath := s!"{path}.tmp{← IO.Process.getPID}"
          write tmp name { key, file, toks }
          let hash := toString (sum64 (← IO.FS.readBinFile tmp))
          IO.FS.rename tmp path
          IO.FS.writeFile tmp hash
          IO.FS.rename tmp sum
        catch _ => pure ()
    out := out.push found
  return out

end Clever.Build.AstCache
