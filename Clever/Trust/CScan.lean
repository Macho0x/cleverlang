import Std.Data.HashMap

/-!
# Clever.Trust.CScan — identifiers of a C file that is not comment, string or inactive macro

`clever gate` counts trap and heap identifiers in the C it emits. A text search would count
the header comment that explains traps; this reads the file as C tokens: comments, string
and character literals are skipped, and a `#define` is not code where it stands. A macro
whose body holds a wanted identifier counts at every use instead. Conditional code counts on
every branch, except the one the compiler emits for test builds: the `#ifdef
CLEVER_CHECK_ASSUMES` branch of `CLV_ASSUME` is off unless the host defines it.

Owner: `gate`.
-/

namespace Clever.Trust.CScan

/-- An identifier and its line (1-based). -/
structure Ident where
  name : String
  line : Nat
  deriving Repr, Inhabited, BEq

def isStart (c : Char) : Bool := c.isAlpha || c == '_'
def isCont (c : Char) : Bool := c.isAlphanum || c == '_'

/-- `text` with comments, string literals and character literals blanked (newlines kept). -/
def blank (text : String) : String := Id.run do
  let cs := text.toList.toArray
  let mut out : Array Char := Array.mkEmpty cs.size
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    let n := cs[i + 1]?
    if c == '/' && n == some '/' then
      while i < cs.size && cs[i]! != '\n' do
        out := out.push ' '
        i := i + 1
    else if c == '/' && n == some '*' then
      out := (out.push ' ').push ' '
      i := i + 2
      while i < cs.size && !(cs[i]! == '*' && cs[i + 1]? == some '/') do
        out := out.push (if cs[i]! == '\n' then '\n' else ' ')
        i := i + 1
      out := (out.push ' ').push ' '
      i := i + 2
    else if c == '"' || c == '\'' then
      out := out.push ' '
      i := i + 1
      while i < cs.size && cs[i]! != c && cs[i]! != '\n' do
        if cs[i]! == '\\' && i + 1 < cs.size then
          out := out.push ' '
          i := i + 1
        out := out.push (if cs[i]! == '\n' then '\n' else ' ')
        i := i + 1
      out := out.push (if i < cs.size && cs[i]! == '\n' then '\n' else ' ')
      i := i + 1
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

/-- The identifiers of one line. -/
def lineIdents (l : String) : List String := Id.run do
  let cs := l.toList.toArray
  let mut out : Array String := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if isStart c then
      let mut j := i
      while j < cs.size && isCont cs[j]! do j := j + 1
      out := out.push (String.ofList (cs.extract i j).toList)
      i := j
    else if c.isDigit then
      -- a number and its suffix
      let mut j := i
      while j < cs.size && (isCont cs[j]! || cs[j]! == '.') do j := j + 1
      i := j
    else i := i + 1
  return out.toList

/-- Occurrences of the identifiers `want` in the code of a C file. -/
def occurrences (text : String) (want : List String) : List Ident := Id.run do
  let lines := ((blank text).splitOn "\n").toArray
  let mut macros : List (String × List String) := []
  let mut out : Array Ident := #[]
  -- nesting of conditionals: is this branch the test-build one?
  let mut conds : List Bool := []
  let mut i := 0
  while i < lines.size do
    let start := i
    let mut l := lines[i]!
    -- a directive continues over lines ending in `\`
    let t := l.trimAsciiStart.toString
    if t.startsWith "#" then
      while l.endsWith "\\" && i + 1 < lines.size do
        i := i + 1
        l := (l.dropEnd 1).toString ++ " " ++ lines[i]!
      let d := ((l.trimAsciiStart.toString).drop 1).toString.trimAsciiStart.toString
      if d.startsWith "if" then
        conds := (d.startsWith "ifdef" && (lineIdents d).contains "CLEVER_CHECK_ASSUMES") :: conds
      else if d.startsWith "elif" || d.startsWith "else" then
        conds := false :: conds.drop 1
      else if d.startsWith "endif" then conds := conds.drop 1
      else if d.startsWith "define" && !conds.any id then
        match lineIdents d with
        | _ :: name :: body =>
          let hits := body.flatMap fun b =>
            if want.contains b then [b] else (macros.lookup b).getD []
          unless hits.isEmpty do macros := (name, hits) :: macros
        | _ => pure ()
    else if !conds.any id then
      for n in lineIdents l do
        -- a host function under its private C name (`Backend.C.importCName`)
        let n := if n.startsWith "clv_host_" then (n.drop 9).toString else n
        if want.contains n then out := out.push ⟨n, start + 1⟩
        else if let some hits := macros.lookup n then
          out := out ++ (hits.map fun h => (⟨s!"{h} (in {n})", start + 1⟩ : Ident)).toArray
    i := i + 1
  return out.toList

/-- Identifiers that end the program when they run. -/
def trapIdents : List String :=
  ["__builtin_trap", "__builtin_abort", "abort", "_abort", "exit", "_exit", "_Exit", "quick_exit",
   "assert", "__assert_fail", "__assert_rtn", "__debugbreak", "raise", "clv_trap_set", "clv_heap_abort"]

/-- Identifiers that take or give back heap memory: libc's, the kernel's, the heap runtime's
(`runtime/clever_heap.h`, `clever_heap_host.h`) and the thread runtime's entry points
(`runtime/clever_rt.c` allocates). -/
def heapIdents : List String :=
  ["malloc", "calloc", "realloc", "reallocarray", "free", "aligned_alloc", "posix_memalign",
   "memalign", "valloc", "alloca", "__builtin_alloca", "__builtin_malloc", "__builtin_calloc",
   "__builtin_free", "__builtin_realloc", "strdup", "mmap", "munmap", "sbrk", "brk",
   "__builtin_wasm_memory_grow", "clv_halloc", "clv_hfree", "clv_hrealloc", "clv_arena_enter", "clv_arena_exit", "clv_par_for", "clv_tasks_run"]

end Clever.Trust.CScan
