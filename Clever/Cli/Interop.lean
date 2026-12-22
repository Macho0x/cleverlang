import Clever.Driver

/-!
# Clever.Cli.Interop — `clever header` and `clever rust` (SPEC-v3 §4.8, E4)

    clever header F.clv [-o F.h]  [--caps=host] [--trap=return]
    clever rust F.clv [-o f.rs]   [--caps=host] [--trap=return]

C or Rust code that calls a program's exports declares them from the program itself: every
export's prototype, the records it passes as C structs (`#[repr(C)]` structs in Rust) with
assertions on their size and field offsets, enums and other sums as opaque, correctly sized
and aligned byte blocks, and, when the module has them, the heap ABI functions of §2.4. The
types come from Core (the declared parameter and record types), the calling convention from
the Flow module the C backend prints (`Driver.toFlow`, `Lower.paramVTys`), so a header
cannot drift from the code: `tests/interop/run.sh` compiles C and Rust drivers against them
and links the C that `clever c` emits.

Every export's host obligations (SPEC-v3 §4.8) are written above its prototype: valid,
non-overlapping buffers; after a trap, `&mut` memory is unspecified and the process ends
(or, with `--trap=return`, the status says so and `clv_reset` must be called); an owned heap
argument passes to Clever, a heap result to the host (release it with `clv_drop`).

Owner: `effects`.
-/

namespace Clever.Cli.Interop

open Clever.Core

def usage : List String :=
  ["clever header F.clvr [-o F.h] [--caps=host] [--trap=return]",
   "clever rust F.clvr [-o f.rs] [--caps=host] [--trap=return]"]

/-- Which language a declaration is printed in. -/
inductive Lang where
  | c | rust
  deriving BEq

/-- C (and Rust) keywords a field or parameter name must not be; such a name gets a `_`
suffix in C and the raw-identifier prefix `r#` in Rust. -/
def cReserved : List String :=
  Backend.C.cKeywords ++ ["bool", "true", "false", "restrict"]

def rustReserved : List String :=
  ["as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for",
   "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return",
   "static", "struct", "trait", "true", "type", "unsafe", "use", "where", "while", "async",
   "await", "dyn", "abstract", "become", "box", "do", "final", "macro", "override", "priv",
   "typeof", "unsized", "virtual", "yield", "try", "gen"]

def ident (l : Lang) (n : String) : String :=
  match l with
  | .c => if cReserved.contains n then n ++ "_" else n
  | .rust => if n == "self" || n == "Self" || n == "super" then n ++ "_"
    else if rustReserved.contains n then "r#" ++ n else n

/-- A C/Rust type name for a record, enum or generic instance: its Clever name with every
character that is not a letter, digit or `_` replaced by `_`. -/
def typeName (t : Ty) : String :=
  String.ofList ((toString t).toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

def scalar (l : Lang) : Ty → Option String
  | .bool => some "bool"
  | .uint w => some (match l, w with
    | .c, .w128 => "unsigned __int128" | .c, w => s!"uint{w.bits}_t"
    | .rust, w => s!"u{w.bits}")
  | .sint w => some (match l, w with
    | .c, .w128 => "__int128" | .c, w => s!"int{w.bits}_t"
    | .rust, w => s!"i{w.bits}")
  | .buf _ => some (if l == .c then "clv_block *" else "*mut ClvBlock")
  | _ => none

/-- The type of a field or array element in a struct. -/
partial def fieldTy (l : Lang) : Ty → Except String String
  | .array e n => do
    let t ← fieldTy l e
    pure (if l == .c then s!"{t}[{n}]" else s!"[{t}; {n}]")
  | .record r => pure (if l == .c then s!"struct {r}" else r)
  | t@(.adt ..) => pure (if l == .c then s!"struct {typeName t}" else typeName t)
  | t => match scalar l t with
    | some s => pure s
    | none => throw s!"clever header: a field of type {t} has no C or Rust equivalent yet"

/-- A C declaration `T name` for a field type, arrays written after the name. -/
partial def cDecl (t : Ty) (name : String) : Except String String :=
  match t with
  | .array e n => cDecl e s!"{name}[{n}]"
  | t => do pure s!"{← fieldTy .c t} {name}"

/-- The record and sum types a type mentions, innermost first. -/
partial def typesIn (env : RecordEnv) : Ty → List Ty
  | .array e _ | .slice e => typesIn env e
  | .tuple ts => ts.flatMap (typesIn env)
  | t@(.record r) =>
    ((env.find? r).map fun d => d.fields.flatMap (typesIn env ·.ty)).getD [] ++ [t]
  | t@(.adt ..) => [t]
  | _ => []

/-- The struct (C) or `#[repr(C)]` struct (Rust) of a record or sum type, with the
assertions on its layout. -/
def emitType (l : Lang) (env : RecordEnv) (t : Ty) : Except String (List String) := do
  let size := Ty.sizeOf env t
  let align := Ty.alignOf env t
  match t with
  | .record r =>
    let some d := env.find? r | throw s!"clever header: unknown record {r}"
    let offs := fieldOffsets env d
    match l with
    | .c =>
      let fs ← d.fields.zipIdx.mapM fun (f, i) => do
        let al := if i == 0 && d.align > 1 then s!"_Alignas({align}) " else ""
        pure s!"  {al}{← cDecl f.ty (ident .c f.name)};"
      pure ([s!"/* data {r} */", s!"struct {r} \{"] ++ fs ++ ["};",
        s!"_Static_assert(sizeof(struct {r}) == {size}, \"{r}: size\");",
        s!"_Static_assert(_Alignof(struct {r}) == {align}, \"{r}: alignment\");"] ++
        (d.fields.zip offs).map (fun (f, o) =>
          s!"_Static_assert(offsetof(struct {r}, {ident .c f.name}) == {o}, \"{r}.{f.name}: offset\");") ++ [""])
    | .rust =>
      let fs ← d.fields.mapM fun f => do pure s!"    pub {ident .rust f.name}: {← fieldTy .rust f.ty},"
      let reprAttr := if d.align > 1 then s!"#[repr(C, align({align}))]" else "#[repr(C)]"
      pure ([s!"/// `data {r}`", reprAttr, "#[derive(Clone, Copy, Debug, PartialEq, Eq)]",
        s!"pub struct {r} \{"] ++ fs ++ ["}",
        s!"const _: () = assert!(core::mem::size_of::<{r}>() == {size});",
        s!"const _: () = assert!(core::mem::align_of::<{r}>() == {align});"] ++
        (d.fields.zip offs).map (fun (f, o) =>
          s!"const _: () = assert!(core::mem::offset_of!({r}, {ident .rust f.name}) == {o});") ++ [""])
  | t =>
    -- a sum type: an opaque block of its size and alignment (§1.3 gives the layout)
    let n := typeName t
    match l with
    | .c => pure [s!"/* {t}: opaque (layout SPEC-v3 §1.3) */",
        s!"struct {n} \{ _Alignas({align}) uint8_t bytes[{size}]; };",
        s!"_Static_assert(sizeof(struct {n}) == {size}, \"{t}: size\");", ""]
    | .rust => pure [s!"/// `{t}`: opaque (layout SPEC-v3 §1.3)", s!"#[repr(C, align({align}))]",
        "#[derive(Clone, Copy)]", s!"pub struct {n} \{ pub bytes: [u8; {size}] }",
        s!"const _: () = assert!(core::mem::size_of::<{n}>() == {size});", ""]

/-- The pointer type for a value of type `t` behind a pointer parameter. -/
def ptrTo (l : Lang) (t : Ty) (mutable : Bool) : Except String String := do
  let elem ← match t with
    | .array e _ => fieldTy l e   -- an array is passed as a pointer to its first element
    | t => fieldTy l t
  pure (match l with
    | .c => (if mutable then "" else "const ") ++ elem ++ " *"
    | .rust => (if mutable then "*mut " else "*const ") ++ elem)

/-- One parameter: its declarations `(name, type)` (a slice is two). -/
def paramDecls (l : Lang) (p : Param) : Except String (List (String × String)) := do
  let n := ident l p.name
  if p.ty.isUnit then return []
  match p.ty with
  | .slice e =>
    let mutable := p.mode == .refMut
    return [(n, ← ptrTo l e mutable), (n ++ "_len", if l == .c then "uint64_t" else "u64")]
  | .buf _ =>
    if p.mode == .own then return [(n, (scalar l p.ty).getD "")]
    -- `&Buf` / `&mut Buf`: the address of the caller's cell holding the handle (§2.4)
    let cell := if l == .c then (if p.mode == .refMut then "clv_block **" else "clv_block *const *")
      else (if p.mode == .refMut then "*mut *mut ClvBlock" else "*const *mut ClvBlock")
    return [(n, cell)]
  | t =>
    if p.mode == .own then
      if let some s := scalar l t then return [(n, s)]
      -- a by-value aggregate: a pointer to a copy the callee may overwrite
      return [(n, ← ptrTo l t true)]
    return [(n, ← ptrTo l t (p.mode == .refMut))]

/-- The result of a Flow function as a C / Rust type (`void`/`()` for none). -/
def resultTy (l : Lang) (f : Func) (ff : Flow.Func) : Except String String := do
  match ff.results with
  | [] => pure (if l == .c then "void" else "")
  | [_] =>
    match scalar l f.ret with
    | some s => pure s
    | none => throw s!"clever header: export {f.name}: result type {f.ret} has no C or Rust equivalent yet"
  | rs => pure (if l == .c then Backend.C.retTyName rs else retStructName rs)
where
  retStructName (rs : List Flow.VTy) : String :=
    "ClvRet_" ++ "_".intercalate (rs.map Backend.C.tyTag)

/-- The struct of a multi-word result (a tuple), as the C backend declares it. -/
def retStruct (l : Lang) (rs : List Flow.VTy) : List String :=
  let rty : Flow.VTy → String := fun
    | .bv .w1 => "bool" | .bv w => s!"u{w.bits}" | .ptr => "*mut u8" | .vec .. => "()"
  match l with
  | .c =>
    -- `clv_u128` is a typedef of the generated C, not of the header
    let field (t : Flow.VTy) (k : Nat) : String :=
      if t == .bv .w128 then s!"unsigned __int128 r{k};" else Backend.C.declare t s!"r{k}" ++ ";"
    [Backend.C.retTyName rs ++ " { " ++ " ".intercalate (rs.zipIdx.map fun (t, k) => field t k) ++ " };", ""]
  | .rust =>
    let n := "ClvRet_" ++ "_".intercalate (rs.map Backend.C.tyTag)
    ["#[repr(C)]", "#[derive(Clone, Copy, Debug, PartialEq, Eq)]",
     s!"pub struct {n} \{ " ++ ", ".intercalate (rs.zipIdx.map fun (t, k) => s!"pub r{k}: {rty t}") ++ " }", ""]

/-- The obligations a host takes on when it calls `f` (SPEC-v3 §4.8). -/
def obligations (f : Func) (trapRet : Bool) : List String :=
  let ptrs := f.params.any fun p => p.mode != .own || p.ty.isAggregate
  let heapIn := f.params.filter fun p => p.mode == .own && p.ty.isHeap
  (if ptrs then ["pointers: valid for the parameter's type, and the memory behind a `&mut` or result pointer overlaps no other argument"] else []) ++
  (if heapIn.isEmpty then [] else [s!"ownership of {", ".intercalate (heapIn.map (·.name))} passes to Clever"]) ++
  (if f.ret.isHeap then ["the result is the host's: release it with clv_drop"] else []) ++
  (if trapRet then ["returns the status (0 ok, else the trap's code); after a nonzero status, call clv_reset() before the next call"]
   else ["a trap ends the process (__builtin_trap); `&mut` memory is then unspecified"])

/-- `clever header` / `clever rust` text of a program. -/
def emit (l : Lang) (src : String) (host : Backend.C.HostOpts) : Except String String := do
  let core ← Driver.frontend src host.caps
  let m ← Driver.toFlow core .c
  let env := core.recordEnv
  let exports := core.funcs.filter fun f => f.isExport && f.tparams.isEmpty
  -- the types the exports mention, each once, records after the types of their fields
  let mut types : List Ty := []
  for f in exports do
    for t in f.params.map (·.ty) ++ [f.ret] do
      for u in typesIn env t do
        unless types.contains u do types := types ++ [u]
  let typeLines ← types.flatMapM (emitType l env)
  let mut rets : List (List Flow.VTy) := []
  let mut protos : List String := []
  for f in exports do
    let some ff := m.findFunc? f.name | throw s!"clever header: no Flow function for export {f.name}"
    let sym := ff.export_.getD f.name
    let ps ← f.params.flatMapM (paramDecls l)
    let res ← resultTy l f ff
    if ff.results.length ≥ 2 && !rets.contains ff.results then rets := rets ++ [ff.results]
    -- an aggregate result: the caller's storage, first
    let sret ← if ff.sret then do pure [("ret", ← ptrTo l f.ret true)] else pure []
    let (ps, res) :=
      if host.trapReturn then
        let out := if res.isEmpty || res == "void" then []
          else [("clv_out", if l == .c then res ++ " *" else "*mut " ++ res)]
        (sret ++ ps ++ out, if l == .c then "uint32_t" else "u32")
      else (sret ++ ps, res)
    let doc := (obligations f host.trapReturn).map fun o =>
      if l == .c then s!" *   {o}" else s!"    ///   {o}"
    match l with
    | .c =>
      let args := if ps.isEmpty then "void" else ", ".intercalate (ps.map fun (n, t) =>
        if t.endsWith "*" then t ++ n else t ++ " " ++ n)
      let resSp := if res.endsWith "*" then res else res ++ " "
      protos := protos ++ [s!"/* export {f.name}", " * host obligations:"] ++ doc ++
        [" */", s!"{resSp}{sym}({args});", ""]
    | .rust =>
      let args := ", ".intercalate (ps.map fun (n, t) => s!"{n}: {t}")
      let ret := if res.isEmpty then "" else s!" -> {res}"
      protos := protos ++ [s!"    /// export `{f.name}`; host obligations:"] ++ doc ++
        [s!"    pub fn {sym}({args}){ret};", ""]
  let heap := m.funcs.any fun f => f.export_ == some "clv_bytes_new"
  let heapApi := match l, heap with
    | .c, true => ["/* heap values (SPEC-v3 §2.4): a Bytes is a handle to a block */",
        "clv_block *clv_bytes_new(uint64_t len);", "uint8_t *clv_bytes_data(clv_block *b);",
        "uint64_t clv_bytes_len(clv_block *b);", "void clv_drop(clv_block *b);", ""]
    | .rust, true => ["    /// heap values (SPEC-v3 §2.4): a Bytes is a handle to a block",
        "    pub fn clv_bytes_new(len: u64) -> *mut ClvBlock;",
        "    pub fn clv_bytes_data(b: *mut ClvBlock) -> *mut u8;",
        "    pub fn clv_bytes_len(b: *mut ClvBlock) -> u64;",
        "    pub fn clv_drop(b: *mut ClvBlock);", ""]
    | _, false => []
  let trapApi := match l, host.trapReturn with
    | .c, true => ["/* --trap=return (SPEC-v3 §2.4) */", "uint32_t clv_trap_status(void);",
        "void clv_reset(void);", ""]
    | .rust, true => ["    /// --trap=return (SPEC-v3 §2.4)", "    pub fn clv_trap_status() -> u32;",
        "    pub fn clv_reset();", ""]
    | _, false => []
  let mode := (if host.caps then " --caps=host" else "") ++ (if host.trapReturn then " --trap=return" else "")
  let rs := rets.flatMap (retStruct l)
  match l with
  | .c =>
    pure ("\n".intercalate (["/* Generated by `clever header" ++ mode ++ "` (SPEC-v3 §4.8). Do not edit.",
      " * The declarations of the program's exports for C hosts: link the C of `clever c" ++ mode ++ "`. */",
      "#pragma once", "#include <stdbool.h>", "#include <stddef.h>", "#include <stdint.h>", "",
      "/* a heap block (SPEC-v3 §2.4); hosts only hold handles */",
      "#ifdef __cplusplus", "extern \"C\" {", "#endif", "",
      "typedef struct clv_block clv_block;", ""] ++ typeLines ++ rs ++ protos ++ heapApi ++ trapApi ++
      ["#ifdef __cplusplus", "}", "#endif"]) ++ "\n")
  | .rust =>
    pure ("\n".intercalate (["// Generated by `clever rust" ++ mode ++ "` (SPEC-v3 §4.8). Do not edit.",
      "// The declarations of the program's exports for Rust hosts: link the C of `clever c" ++ mode ++ "`.",
      -- no inner attribute, so the file can be `include!`d (from OUT_DIR, say): each item carries its own
      -- `allow`, and the block is `unsafe extern`, which edition 2024 requires and 2021 accepts
      "",
      "/// A heap block (SPEC-v3 §2.4); hosts only hold handles.",
      "#[allow(dead_code)]", "#[repr(C)]", "pub struct ClvBlock { _private: [u8; 0] }", ""] ++
      ((typeLines ++ rs).flatMap fun ln =>
        if ln.startsWith "#[repr(C" then ["#[allow(non_camel_case_types, non_snake_case, dead_code)]", ln] else [ln]) ++
      ["#[allow(non_snake_case, improper_ctypes)]", "unsafe extern \"C\" {"] ++ protos ++ heapApi ++ trapApi ++ ["}"]) ++ "\n")

def cmd (l : Lang) (args : List String) : IO UInt32 := do
  let mut host : Backend.C.HostOpts := {}
  let mut out : Option String := none
  let mut files : List String := []
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "-o" :: p :: r => out := some p; rest := r
    | "--caps=host" :: r => host := { host with caps := true }; rest := r
    | "--trap=return" :: r => host := { host with trapReturn := true }; rest := r
    | a :: r => files := files ++ [a]; rest := r
    | [] => rest := []
  let [file] := files | IO.eprintln s!"usage: {usage.headD ""}"; return 2
  let src ← try Driver.loadSource file
    catch e => IO.eprintln s!"clever: cannot read {file}: {e}"; return 2
  match emit l src host with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok text =>
    match out with
    | some p => IO.FS.writeFile p text
    | none => IO.print text
    return 0

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "header" :: args => some (cmd .c args)
  | "rust" :: args => some (cmd .rust args)
  | _ => none

end Clever.Cli.Interop
