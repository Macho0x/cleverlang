import Clever.Driver
import Clever.Script.Run

/-!
# Clever.Script.Native — `clever script --native F.clvs` (SPEC-v3 §7.1)

The script is built through the C backend instead of being interpreted: its `main` becomes
the export `clever_script_main`, the C text gets a `main` that calls it and prints the
result as `clever run` renders it, and `$CC` (default `cc`) compiles it with `-O2`.

The binary is cached by content: the key is a hash of the C text (which determines the
binary, together with the compiler command, which is part of the key). The cache directory
(`$CLEVER_CACHE`, else `$XDG_CACHE_HOME/clever/script`, else `$HOME/.cache/clever/script`)
holds `K.c` and `K` for each key `K`; a hit also requires the stored `K.c` to equal the C
text byte for byte, so a hash collision rebuilds instead of running another script's binary.
This is the interim for §6.5's content hashes of compiled Flow, which have not landed.

Results: `Bool`, `U8`..`U128`, `I8`..`I128` and `Unit` print exactly as `clever script`
prints them. Other result types are refused (run without `--native`). A trap is
`__builtin_trap()` in C, which carries no reason: the native run prints `trap` and exits 3
(the interpreter names the reason).

Owner: `script`.
-/

namespace Clever.Script.Native

open Clever.Core

/-- The C symbol of a native script's `main`. -/
def entry : String := "clever_script_main"

/-- The C statements that print a value of type `t` held in `r` like `Value.render`, or
`none` when `t` is not printable natively. -/
def printer : Ty → Option String
  | .bool => some "  puts(r ? \"true\" : \"false\");"
  | .unit => some "  puts(\"()\");"
  | .uint .w128 => some "  clv_script_put_u128(r, 0);"
  | .sint .w128 => some "  clv_script_put_u128(r, 1);"
  | .uint _ => some "  printf(\"%llu\\n\", (unsigned long long)r);"
  | .sint .w8 => some "  printf(\"%d\\n\", (int)(int8_t)r);"
  | .sint .w16 => some "  printf(\"%d\\n\", (int)(int16_t)r);"
  | .sint .w32 => some "  printf(\"%d\\n\", (int)(int32_t)r);"
  | .sint .w64 => some "  printf(\"%lld\\n\", (long long)(int64_t)r);"
  | _ => none

/-- The C type an exported function returns a scalar of type `t` in (signed values as their
unsigned bit pattern, as the C backend does). -/
def cTy : Ty → String
  | .bool => "bool"
  | .uint w | .sint w => match w with
    | .w8 => "uint8_t" | .w16 => "uint16_t" | .w32 => "uint32_t" | .w64 => "uint64_t"
    | .w128 => "clv_u128"
  | _ => "void"

/-- The C `main` appended to the script's C text. -/
def harness (t : Ty) (body : String) : String :=
  let call := if t == .unit then s!"  {entry}();\n" else
    s!"  {cTy t} r = {entry}();\n"
  "\n/* clever script --native: the process entry point */\n#include <stdio.h>\n" ++
  "static void clv_script_put_u128(clv_u128 v, int sgn) {\n" ++
  "  char b[48]; int i = 47; b[i] = 0; int neg = 0;\n" ++
  "  if (sgn && (v >> 127)) { v = ~v + 1; neg = 1; }\n" ++
  "  do { b[--i] = (char)('0' + (int)(v % 10)); v /= 10; } while (v);\n" ++
  "  if (neg) b[--i] = '-';\n  puts(b + i);\n}\n" ++
  "int main(void) {\n" ++ call ++ body ++
  "\n  return fflush(stdout) != 0 || ferror(stdout) ? 1 : 0;\n}\n"

/-- The script's C text with the printing `main`, or an error. -/
def cText (el : Script.Elaborated) : Except String String := do
  let some f := el.core.funcs.find? (·.name == "main")
    | throw "nothing to run: no top-level statements and no `main`"
  unless f.params.isEmpty do throw "--native: `main` must take no parameters"
  if el.core.funcs.any (·.name == entry) then
    throw s!"--native: the name `{entry}` is reserved for the script's entry point"
  let some body := printer f.ret
    | throw s!"--native prints results of type Bool, U8..U128, I8..I128 or Unit; this script's result is {f.ret} (run it without --native)"
  let funcs := el.core.funcs.map fun g =>
    if g.name == "main" then { g with name := entry, isExport := true } else g
  let core := { el.core with funcs }
  let c ← Backend.C.emitCWith .native (← Driver.toFlow core .c) false
  return c ++ harness f.ret body

/-- FNV-1a, 64 bits, as 16 hex digits (the cache key; collisions are caught by comparing
the stored C text). -/
def fnv (s : String) : String := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for b in s.toUTF8 do
    h := (h ^^^ b.toUInt64) * 0x100000001b3
  let d (k : UInt64) : Char := "0123456789abcdef".toList.getD k.toNat '0'
  return String.ofList ((List.range 16).reverse.map fun i => d ((h >>> (4 * i).toUInt64) &&& 15))

def cacheDir : IO System.FilePath := do
  if let some d ← IO.getEnv "CLEVER_CACHE" then
    if !d.isEmpty then return d
  if let some d ← IO.getEnv "XDG_CACHE_HOME" then return System.FilePath.mk d / "clever" / "script"
  let home := (← IO.getEnv "HOME").getD "."
  return System.FilePath.mk home / ".cache" / "clever" / "script"

/-- The status of `clever script --native` for that of its executable: 3 for a trap, as when
the script is interpreted (it ended by a signal of a failed check, or with 125, out of memory),
and else the program's own. So 1 stays 1, the status of an I/O error (SPEC-v3 §4.4). -/
def exitStatus (code : UInt32) : UInt32 :=
  -- 128 + SIGILL, SIGTRAP, SIGABRT, SIGBUS (macOS 10, Linux 7), SIGFPE, SIGSEGV
  if [125, 132, 133, 134, 135, 136, 138, 139].contains code.toNat then 3 else code

/-- `clever script --native F.clvs`: build (or reuse) the binary and run it. A script over
`io` is a native executable of `main(io: Io)` (`clever c --exe`): it runs with this
process's standard streams, the arguments after `--`, `--root` as `CLEVER_ROOT` and `--net`
as `CLEVER_NET`. -/
def cmdRun (file : String) (root net : Option String := none) (progArgs : List String := []) :
    IO UInt32 := do
  let some src ← Script.readScript file | return 2
  let withIo := match Script.elaborate src with
    | .ok el => el.core.funcs.any (·.name == "clever_main")
    | .error _ => false
  match Script.elaborate src >>= fun el =>
      if withIo then Driver.compileExeCore el.core else cText el with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok c =>
    let cc := (← IO.getEnv "CC").getD "cc"
    let flags := ["-O2", "-w"]
    let key := fnv (s!"{cc} {" ".intercalate flags}\n" ++ c)
    let dir ← cacheDir
    IO.FS.createDirAll dir
    let cfile := dir / s!"{key}.c"
    let exe := dir / key
    let hit ← do
      if (← exe.pathExists) && (← cfile.pathExists) then
        pure ((← IO.FS.readFile cfile) == c)
      else pure false
    unless hit do
      -- build under a private name, then rename: a concurrent run never sees half a binary
      let tmpC := dir / s!"{key}.{← IO.monoNanosNow}.c"
      let tmpExe := dir / s!"{key}.{← IO.monoNanosNow}.out"
      IO.FS.writeFile tmpC c
      let out ← IO.Process.output
        { cmd := cc, args := (flags ++ ["-o", tmpExe.toString, tmpC.toString]).toArray }
      if out.exitCode != 0 then
        IO.eprintln s!"{file}: --native: {cc} failed:\n{out.stderr}"
        try IO.FS.removeFile tmpC catch _ => pure ()
        return 1
      IO.FS.rename tmpExe exe
      IO.FS.rename tmpC cfile
    if (← IO.getEnv "CLEVER_SCRIPT_VERBOSE").isSome then
      IO.eprintln s!"clever script --native: {if hit then "cached" else "built"} {exe}"
    if withIo then
      let env := #[("CLEVER_ROOT", root), ("CLEVER_NET", net)]
      let child ← IO.Process.spawn { cmd := exe.toString, args := progArgs.toArray, env }
      let code ← child.wait
      return exitStatus code
    let out ← IO.Process.output { cmd := exe.toString, args := #[] }
    if out.exitCode == 0 then
      IO.print out.stdout
      return 0
    let status := exitStatus out.exitCode
    if status == 3 then IO.println "trap"
    else IO.eprintln "error: cannot write standard output"
    return status

end Clever.Script.Native
