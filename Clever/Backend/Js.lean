import Std.Data.HashMap
import Clever.Flow.IR
import Clever.Backend.C
import Clever.Flow.Unswitch
import Clever.Flow.Lower
import Clever.Core.Core

/-!
# Clever.Backend.Js — Flow (legalized for `w32`) → an ES module (SPEC-v3 §11.2)

`emitJs` prints a module legalized for `Target.w32` (only `bv 32` values and 32-bit
pointers, `Clever/Flow/Legalize.lean`) as one self-contained ES module:

* every value is a JS number in `[0, 2^32)`; an operation that can leave that range ends in
  `>>> 0`; the low product is `Math.imul`; signed ops at 32 bits read their operands as
  `x | 0`;
* memory is one `ArrayBuffer` read and written through a little-endian `DataView`;
* structured control is labelled blocks (`L: { … break L; }`) and loops
  (`L: for (;;) { … continue L; … break L; }`);
* a trap is `throw new CleverTrap(reason)`, with the interpreter's reason text;
* `halloc` / `hfree` are the runtime's free-list allocator with the heap accounting of
  SPEC-v3 §2.4 (`runtime/clever_rt.mjs`, printed into the module); the heap values' own
  code (counts, copy-on-write, growth) is the Lower-generated Flow, as on every backend;
* a `par for` arrives as a plain call of its body over the whole range (Legalize `w32`).

The module exports `CleverTrap` and `instantiate(imports)`, which makes a fresh instance
(memory, stack, heap) and returns `{ exports, memory }`. `exports` holds every exported
function in the **w32 ABI**: one number per `bv 32` limb (a `U64` is `lo, hi`, a `U128`
four limbs, lowest first; a slice is `ptr, len_lo, len_hi`), several results as an array
(inside the module a function returns its first result and leaves the others in the
instance variables `R1`, `R2`, …, so a call allocates nothing);
plus `memory` (`.buffer`, `.grow(pages)`) and `__heap_base` (`.value`), so a harness drives
it as it drives a wasm instance (`tools/wasm_run.mjs --js`). The typed API of SPEC-v3
§11.2 (`number`, `bigint`, `Uint8Array`) is `Clever.Backend.Js.typedApi`, generated from the
Core signatures. After a trap, an instance must be discarded (its stack and heap are not
unwound).
-/

namespace Clever.Backend.Js

open Clever.Flow

/-- The runtime (`runtime/clever_rt.mjs`): its module-level part and its instance part.
Lake does not track `include_str`: after editing the runtime, rebuild this file (any edit
here, or `lake build` after removing its `.olean`; rev 8: 60 MB worker stack + arenas, SPEC-v3 §2.6). -/
def runtimeText : String := include_str "../../runtime/clever_rt.mjs"

def runtimeParts : String × String :=
  let lines := runtimeText.splitOn "\n"
  let modPart := lines.takeWhile (fun l => !l.startsWith "function clvInstanceTemplate")
  let afterBegin := (lines.dropWhile (fun l => !(l.trimAscii.toString == "// BEGIN INSTANCE"))).drop 1
  let inst := afterBegin.takeWhile (fun l => !(l.trimAscii.toString == "// END INSTANCE"))
  ("\n".intercalate modPart, "\n".intercalate inst)

/-- Keep `[A-Za-z0-9_$]`, map everything else to `_`. -/
def sanitize (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' || c == '$' then c else '_')

def hexNat (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def num (n : Nat) : String := if n < 65536 then toString n else hexNat n

def hexByte (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length == 1 then "0" ++ s else s

/-- A JS string literal. -/
def quote (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\"
    else if c.toNat < 0x20 || c.toNat ≥ 0x7f then
      let h := String.ofList (Nat.toDigits 16 c.toNat)
      "\\u" ++ String.ofList (List.replicate (4 - h.length) '0') ++ h
    else c.toString) ++ "\""

/-! ## Printing one function -/

structure FCtx where
  f      : Func
  /-- JS name of every local. -/
  names  : Std.HashMap LocalId String
  /-- JS name of every function of the module. -/
  funcs  : Std.HashMap String String
  /-- JS name of every import. -/
  imps   : Std.HashMap String String
  /-- Address of every data segment. -/
  datas  : Std.HashMap String Nat
  /-- Number of results of every callee (functions and imports). -/
  nres   : Std.HashMap String Nat
  /-- The function allocates stack memory: restore `SP` before returning. -/
  stack  : Bool

abbrev M := StateT (Array String) (Except String)

def emit (ind : String) (line : String) : M Unit := modify (·.push (ind ++ line))

def jfail {α} (fc : FCtx) (msg : String) : M α :=
  throw s!"JS backend: in `{fc.f.name}`: {msg}"

/-- A 32-bit value as the `int32` the generated code keeps it as (see `binExpr`). -/
def snum (n : Nat) : String :=
  let n := n % 2 ^ 32
  if n < 2 ^ 31 then num n else "-" ++ num (2 ^ 32 - n)

def opnd (fc : FCtx) : Operand → M String
  | .imm _ n => pure (snum n)
  | .local id => match fc.names.get? id with
    | some n => pure n
    | none => jfail fc s!"undeclared local {id}"

def lname (fc : FCtx) (id : LocalId) : M String := opnd fc (.local id)

/-- An operand read as unsigned (`uint32`): an immediate as written, a local `x >>> 0`. -/
def uopnd (fc : FCtx) : Operand → M String
  | .imm _ n => pure (num (n % 2 ^ 32))
  | o => do pure s!"({← opnd fc o} >>> 0)"

/-- The address `base + index·scale + offset` (unsigned 32-bit base and index). -/
def addr (fc : FCtx) (a : Addr) : M String := do
  let b ← uopnd fc a.base
  let idx ← match a.index with
    | none => pure ""
    | some i =>
      let x ← uopnd fc i
      pure (if a.scale == 1 then s!" + {x}" else s!" + {x} * {a.scale}")
  let off := if a.offset == 0 then "" else s!" + {num a.offset}"
  pure (b ++ idx ++ off)

/-- The expression of `a op b` at 32 bits. Every local and intermediate value is kept as a
JS `int32` (the bits of the `bv 32`, read as two's complement): V8 holds those unboxed, so
the hot code allocates nothing, where `uint32` values of 2^31 and above are heap numbers.
The operations whose meaning depends on the sign (unsigned comparisons, division and
remainder, `mulhiU`) read their operands as `uint32` (`x >>> 0`), and every result is
brought back into `int32` (`| 0`, or an operator that yields `int32`). Shift counts are
masked to 5 bits by JS, as by the Flow semantics at 32 bits. -/
def binExpr (fc : FCtx) (op : BinOp) (w : W) (a b : Operand) : M String := do
  unless w == .w32 do jfail fc s!"{op.mnemonic} at width {w} (module not legalized for w32)"
  let x ← opnd fc a
  let y ← opnd fc b
  let ux ← uopnd fc a
  let uy ← uopnd fc b
  -- a rotation by a constant without the runtime helper (V8 does not inline helpers into
  -- large functions)
  let rot (l : Bool) : String := match b with
    | .imm _ k =>
      let k := k % 32
      if k == 0 then x
      else if l then s!"({x} << {k}) | ({x} >>> {32 - k})"
      else s!"({x} >>> {k}) | ({x} << {32 - k})"
    | _ => if l then s!"({x} << {y}) | ({x} >>> (32 - {y}))"
      else s!"({x} >>> {y}) | ({x} << (32 - {y}))"
  pure <| match op with
  | .add => s!"({x} + {y}) | 0"
  | .sub => s!"({x} - {y}) | 0"
  | .mul => s!"Math.imul({x}, {y})"
  -- the high word of the 64-bit product: `x·(y mod 2^16)` and `x·⌊y / 2^16⌋` are below
  -- 2^48, so these float operations are exact
  | .mulhiU => s!"Math.floor(({ux} * ({y} >>> 16) + Math.floor({ux} * ({y} & 65535) / 65536)) / 65536) | 0"
  | .udiv => s!"({ux} / {uy}) | 0"
  | .urem => s!"({ux} % {uy}) | 0"
  | .and => s!"{x} & {y}"
  | .or => s!"{x} | {y}"
  | .xor => s!"{x} ^ {y}"
  | .shl => s!"{x} << {y}"
  | .lshr => s!"({x} >>> {y}) | 0"
  | .rotl => rot true
  | .rotr => rot false
  | .eq => s!"+({x} === {y})"
  | .ne => s!"+({x} !== {y})"
  | .ult => s!"+({ux} < {uy})"
  | .ule => s!"+({ux} <= {uy})"
  | .ugt => s!"+({ux} > {uy})"
  | .uge => s!"+({ux} >= {uy})"
  | .sdiv => s!"({x} / {y}) | 0"
  | .srem => s!"({x} % {y}) | 0"
  | .ashr => s!"{x} >> {y}"
  | .slt => s!"+({x} < {y})"
  | .sle => s!"+({x} <= {y})"
  | .sgt => s!"+({x} > {y})"
  | .sge => s!"+({x} >= {y})"
  | .mulhiS => "undefined"

def cond (fc : FCtx) (o : Operand) : M String := do
  match o with
  | .imm _ n => pure (if n == 0 then "false" else "true")
  | _ => pure s!"{← opnd fc o} !== 0"

def restoreSP (fc : FCtx) (ind : String) : M Unit := do
  if fc.stack then emit ind "SP = sp0;"

/-- Labels: kind (`true` = loop) and JS name. -/
abbrev Labels := List (String × Bool × String)

partial def insts (fc : FCtx) (ind : String) (ls : Labels) (is : List Inst) : M Unit :=
  is.forM (inst fc ind ls)
where
  jump (ls : Labels) (l : String) : M String := do
    match ls.find? (·.1 == l) with
    | some (_, true, n) => pure s!"continue {n};"
    | some (_, false, n) => pure s!"break {n};"
    | none => jfail fc s!"branch to unknown label {l}"
  inst (fc : FCtx) (ind : String) (ls : Labels) : Inst → M Unit
  | .bin d op w a b => do
    if op == .mulhiS then jfail fc "mulhiS survived legalization"
    emit ind s!"{← lname fc d} = {← binExpr fc op w a b};"
  | .not d _ a => do emit ind s!"{← lname fc d} = ~{← opnd fc a};"
  | .zext d f t a | .trunc d f t a => do
    unless f == .w32 && t == .w32 do jfail fc s!"width conversion {f} to {t} survived legalization"
    emit ind s!"{← lname fc d} = {← opnd fc a};"
  | .sext .. => jfail fc "sext survived legalization"
  | .select d _ c a b => do
    emit ind s!"{← lname fc d} = {← cond fc c} ? {← opnd fc a} : {← opnd fc b};"
  | .mov d s => do emit ind s!"{← lname fc d} = {← opnd fc s};"
  | .alloca d size al => do emit ind s!"{← lname fc d} = alloca({size}, {max al 1});"
  | .dataAddr d seg => do
    let some a := fc.datas.get? seg | jfail fc s!"unknown data segment {seg}"
    emit ind s!"{← lname fc d} = {num a};"
  | .addr d a => do emit ind s!"{← lname fc d} = ({← addr fc a}) | 0;"
  | .load d w a => do
    let x ← addr fc a
    let e := match w with
      | .w1 | .w8 => s!"dv.getUint8({x})"
      | .w16 => s!"dv.getUint16({x}, true)"
      | _ => s!"dv.getInt32({x}, true)"
    -- `w64` only for a pointer slot: the address is its low half
    unless w.bits ≤ 32 || w == .w64 do jfail fc s!"load of width {w}"
    emit ind s!"{← lname fc d} = {e};"
  | .store w a v => do
    let x ← addr fc a
    let y ← opnd fc v
    match w with
    | .w1 => emit ind s!"dv.setUint8({x}, {y} & 1);"
    | .w8 => emit ind s!"dv.setUint8({x}, {y});"
    | .w16 => emit ind s!"dv.setUint16({x}, {y}, true);"
    | .w32 => emit ind s!"dv.setInt32({x}, {y}, true);"
    | .w64 =>
      -- a pointer slot: the address in the low half
      emit ind s!"dv.setInt32({x}, {y}, true);"
      emit ind s!"dv.setUint32({x} + 4, 0, true);"
    | _ => jfail fc s!"store of width {w}"
  | .memcpy d s n => do
    let s' ← addr fc s
    emit ind s!"u8.copyWithin({← addr fc d}, {s'}, {s'} + {n});"
  | .memset d b n => do
    let d' ← addr fc d
    emit ind s!"u8.fill({b}, {d'}, {d'} + {n});"
  | .copyBytes d s n => do
    let s' ← addr fc s
    emit ind s!"u8.copyWithin({← addr fc d}, {s'}, {s'} + {← uopnd fc n});"
  | .fillBytes d b n => do
    let d' ← addr fc d
    emit ind s!"u8.fill({← opnd fc b} & 255, {d'}, {d'} + {← uopnd fc n});"
  | .prim ds (.float fp) args => do
    -- SPEC-v3 §5.7: the runtime's float helpers on limbs (`F64` as lo, hi; Legalize w32)
    let as ← args.mapM (opnd fc)
    let dn ← ds.mapM (lname fc)
    let A := ", ".intercalate as
    let f32? (w : W) := w == .w32
    let num (w : W) (k : Nat) : String :=
      if f32? w then s!"clvF32({as[k]!})" else s!"clvF64({as[k]!}, {as[k + 1]!})"
    -- `FastF32` (SPEC-v3 §5.7) is IEEE on JS: its operations are the exact ones
    let call : String ← match fp.exact with
      | .add w => pure s!"clvFAdd{w.bits}({A})"
      | .sub w => pure s!"clvFSub{w.bits}({A})"
      | .mul w => pure s!"clvFMul{w.bits}({A})"
      | .div w => pure s!"clvFDiv{w.bits}({A})"
      | .sqrt w => pure s!"clvFSqrt{w.bits}({A})"
      | .rsqrt w =>
        if f32? w then pure s!"clvFDiv32(0x3f800000, clvFSqrt32({A}))"
        else pure s!"clvFDiv64(0, 0x3ff00000, clvFSqrt64({A}), clvFH)"
      | .fma w => pure s!"clvFFma{w.bits}({A})"
      | .neg w =>
        if f32? w then pure s!"({as[0]!} ^ 0x80000000)"
        else do emit ind s!"clvFH = {as[1]!} ^ 0x80000000;"; pure s!"{as[0]!} | 0"
      | .abs w =>
        if f32? w then pure s!"({as[0]!} & 0x7fffffff)"
        else do emit ind s!"clvFH = {as[1]!} & 0x7fffffff;"; pure s!"{as[0]!} | 0"
      | .cmp op w =>
        let k := match op with | .eq => 0 | .ne => 1 | .lt => 2 | .le => 3 | .gt => 4 | .ge => 5
        pure s!"clvFCmp({k}, {num w 0}, {num w (if f32? w then 1 else 2)})"
      | .cvt s _ =>
        if f32? s then pure s!"clvB64({num s 0})" else pure s!"clvB32(Math.fround({num s 0}))"
      | .ofInt sg s d =>
        pure s!"clvFOfInt({sg}, {s.bits}, {d.bits}, {as[0]!}, {if s == .w64 then as[1]! else "0"})"
      | .toInt sg s d => pure s!"clvFToInt({sg}, {d.bits}, {num s 0})"
      | .toIntOk sg s d => pure s!"clvFToIntOk({sg}, {d.bits}, {num s 0})"
      | .toBits w => pure s!"clvFToBits{w.bits}({A})"
      | .fast _ => jfail fc "a fast float primitive is not exact"
      | .fromBits w | .relabel w =>
        if f32? w then pure s!"{as[0]!} | 0"
        else do emit ind s!"clvFH = {as[1]!} | 0;"; pure s!"{as[0]!} | 0"
    match dn with
    | [d] => emit ind s!"{d} = {call};"
    | [d0, d1] => emit ind s!"{d0} = {call};"; emit ind s!"{d1} = clvFH;"
    | _ => jfail fc s!"float primitive {(Prim.float fp).name}: {dn.length} results"
  | .prim .. => jfail fc "a primitive survived legalization"
  | .vload .. | .vstore .. => jfail fc "vectors are not supported on w32"
  | .assume .. => pure ()
  | .par .. => jfail fc "par survived legalization"
  | .call kind ds callee args => do
    let fname ← match kind with
      | .direct => match fc.funcs.get? callee with
        | some n => pure n
        | none => jfail fc s!"call of unknown function {callee}"
      | .extern => match fc.imps.get? callee with
        | some n => pure n
        | none => jfail fc s!"call of unknown import {callee}"
    let as ← args.mapM (opnd fc)
    let call := s!"{fname}({", ".intercalate as})"
    match ds, kind with
    | [], _ => emit ind (call ++ ";")
    | [d], _ => emit ind s!"{← lname fc d} = {call};"
    | d :: rest, .direct =>
      -- a direct callee returns its first result and leaves the others in `R1`, `R2`, …
      -- (no array per call on a hot path)
      emit ind s!"{← lname fc d} = {call};"
      for (d', k) in rest.zipIdx do emit ind s!"{← lname fc d'} = R{k + 1};"
    | _, .extern =>
      emit ind s!"\{ const r = {call};"
      for (d, k) in ds.zipIdx do emit (ind ++ "  ") s!"{← lname fc d} = r[{k}];"
      emit ind "}"
  | .trap r _ => emit ind s!"throw new CleverTrap({quote r.toString});"
  | .block l body => do
    let n := s!"L{ls.length}"
    -- `-g` (SPEC-v3 §6.6): the marker `Driver.withSourceMap` reads
    let mark := if l.startsWith "line$" then
        match ((l.drop 5).toString.splitOn "$").head?.bind (·.toNat?) with
        | some k => s!" // clv:line {k}"
        | none => ""
      else ""
    emit ind s!"{n}: \{{mark}"
    insts fc (ind ++ "  ") ((l, false, n) :: ls) body
    emit ind "}"
  | .loop l body => do
    let n := s!"L{ls.length}"
    emit ind s!"{n}: for (;;) \{"
    insts fc (ind ++ "  ") ((l, true, n) :: ls) body
    emit (ind ++ "  ") s!"break {n};"
    emit ind "}"
  | .ite c t e => do
    emit ind s!"if ({← cond fc c}) \{"
    insts fc (ind ++ "  ") ls t
    if e.isEmpty then emit ind "}"
    else
      emit ind "} else {"
      insts fc (ind ++ "  ") ls e
      emit ind "}"
  | .switch .. => jfail fc "internal error: switch not unswitched"
  | .br l => do emit ind (← jump ls l)
  | .brIf c l => do emit ind s!"if ({← cond fc c}) {← jump ls l}"
  | .ret vs => do
    restoreSP fc ind
    let xs ← vs.mapM (opnd fc)
    match xs with
    | [] => emit ind "return;"
    | [x] => emit ind s!"return {x};"
    | x :: rest =>
      for (y, k) in rest.zipIdx do emit ind s!"R{k + 1} = {y};"
      emit ind s!"return {x};"
  | .halloc d n al => do emit ind s!"{← lname fc d} = halloc({← uopnd fc n}, {al});"
  | .hfree p => do emit ind s!"hfree({← uopnd fc p});"
  | .hrealloc d p n => do
    let q ← match p with
      | some p => uopnd fc p
      | none => pure "0"
    emit ind s!"{← lname fc d} = hrealloc({q}, {← uopnd fc n});"
  | .arenaEnter d => do emit ind s!"{← lname fc d} = arenaEnter();"
  | .arenaExit a => do emit ind s!"arenaExit({← uopnd fc a});"

partial def hasAlloca (is : List Inst) : Bool := is.any fun
  | .alloca .. => true
  | .block _ b | .loop _ b => hasAlloca b
  | .ite _ t e => hasAlloca t || hasAlloca e
  | .switch _ _ as d => as.any (hasAlloca ·.2) || hasAlloca d
  | _ => false

/-- A local's JS name: its source name (sanitized) and id, so never a keyword. -/
def localName (l : Local) : String :=
  let base := sanitize l.name
  let base := if base.isEmpty then "v" else base
  let base := if base.front.isDigit then "v" ++ base else base
  s!"{base}_{l.id}"

partial def chunks (xs : List String) : List (List String) :=
  if xs.isEmpty then [] else xs.take 8 :: chunks (xs.drop 8)

def emitFunc (funcs imps : Std.HashMap String String) (datas : Std.HashMap String Nat)
    (nres : Std.HashMap String Nat) (jname : String) (f : Func) :
    Except String (Array String) := do
  let names := f.locals.foldl (fun h l => h.insert l.id (localName l)) {}
  let fc : FCtx := { f, names, funcs, imps, datas, nres, stack := hasAlloca f.body }
  let act : M Unit := do
    let ps ← f.params.mapM (lname fc)
    let doc := match f.export_ with
      | some e => s!"// `{f.name}`, exported as {quote e}"
      | none => s!"// `{f.name}`"
    emit "  " doc
    emit "  " s!"function {jname}({", ".intercalate ps}) \{"
    -- only the locals the body names (legalization leaves the original ids of split values)
    let (rs, ws) := Backend.C.usesDefs f.body
    let named : Std.HashMap LocalId Unit := (rs ++ ws).foldl (·.insert · ()) {}
    let others := f.locals.filter fun l => !f.params.contains l.id && named.contains l.id
    -- declarations, a few per line
    let decls := others.map fun l => s!"{localName l} = 0"
    for c in chunks decls do emit "    " s!"let {", ".intercalate c};"
    if fc.stack then emit "    " "const sp0 = SP;"
    insts fc "    " [] f.body
    if fc.stack then emit "    " "SP = sp0;"
    emit "  " "}"
  let ((), out) ← act.run #[]
  pure out

/-! ## The typed API (SPEC-v3 §11.2)

`instantiate(..).api` has one method per export whose parameters are `Bool`, integers, and
`&Bytes` / `&mut Bytes` / owned `Bytes`, and whose result is one of those or `Unit`:
`number` for widths up to 32 (signed types as JS signed numbers), `bigint` for 64 and 128
bits, `Uint8Array` for bytes (copied in; a `&mut Bytes` is copied back into the caller's
array after the call; a `Bytes` result is a fresh array). Other exports are only in the
w32-ABI `exports`. -/

/-- A parameter or result of the typed API. -/
inductive ApiTy where
  | bool
  | int (bits : Nat) (signed : Bool)
  /-- `F32`/`F64` (SPEC-v3 §5.7): a JS number (an `F32` rounded with `Math.fround`). -/
  | float (bits : Nat)
  | bytesRef (isMut : Bool)
  | bytesOwn
  | unit
  deriving Repr, BEq, Inhabited

/-- The typed-API signature of one export. -/
structure ApiSig where
  name   : String
  params : List (String × ApiTy)
  ret    : ApiTy
  /-- `false`: the typed API has no method for it (an export with other types, or an extern).
  The entry only carries the masks below. -/
  typed  : Bool := true
  /-- For each w32 word of the parameters of an export: the mask of a `U8`/`I8`/`U16`/`I16`.
  Inside, such a value is below `2^8` or `2^16`, and its use as an index relies on that. -/
  masks  : List (Option Nat) := []
  /-- The same for the results of an extern. -/
  results : List (Option Nat) := []
  extern : Bool := false
  deriving Repr, Inhabited

/-- The masks of the words a Flow type becomes in the w32 ABI. -/
def wordMasks : VTy → List (Option Nat)
  | .ptr => [none]
  | .bv .w8 => [some 0xff]
  | .bv .w16 => [some 0xffff]
  | .bv w => List.replicate (max 1 (w.bits / 32)) none
  | .vec l n => List.replicate (n * max 1 (l.bits / 32)) none

def apiParam? (p : Core.Param) : Option ApiTy :=
  match p.ty, p.mode with
  | .bool, .own => some .bool
  | .uint w, .own => some (.int w.bits false)
  | .sint w, .own => some (.int w.bits true)
  | .float w _, .own => some (.float w.bits)
  | .slice (.uint .w8), .ref => some (.bytesRef false)
  | .slice (.uint .w8), .refMut => some (.bytesRef true)
  | .buf (.uint .w8), .own => some .bytesOwn
  | _, _ => none

def apiRet? : Core.Ty → Option ApiTy
  | .bool => some .bool
  | .uint w => some (.int w.bits false)
  | .sint w => some (.int w.bits true)
  | .float w _ => some (.float w.bits)
  | .buf (.uint .w8) => some .bytesOwn
  | .unit => some .unit
  | _ => none

/-- The typed-API signatures of the exports of `p` that the API covers, and the masks of the
narrow integers in every export and extern (`ApiSig.typed = false` where there is no more). -/
def apiSigs (p : Core.Program) : List ApiSig :=
  p.funcs.filterMap fun f => do
    unless f.isExport || f.isExtern do none
    let masks := (if f.ret.isAggregate then [none] else []) ++
      f.params.flatMap fun q => (Lower.paramVTys q).flatMap wordMasks
    let results := (Lower.resultVTys f.ret).flatMap wordMasks
    let bare : ApiSig := { name := f.name, params := [], ret := .unit, typed := false, masks, results,
                           extern := f.isExtern }
    let sig? : Option ApiSig := do
      if f.isExtern then none
      let ps ← f.params.mapM fun q => do pure (q.name, ← apiParam? q)
      pure { bare with params := ps, ret := ← apiRet? f.ret, typed := true }
    pure (sig?.getD bare)

/-- The method of `api` for one export (`exports[name]` is its w32-ABI function). -/
def apiMethod (sig : ApiSig) : List String := Id.run do
  let ps := sig.params.zipIdx.map fun ((n, _), k) => s!"{sanitize n}_{k}"
  let mut pre : Array String := #[]
  let mut args : Array String := #[]
  let mut post : Array String := #[]
  let mut frees : Array String := #[]
  for (((_, t), k), x) in sig.params.zipIdx.zip ps do
    match t with
    | .bool => args := args.push s!"...clvArg({x}, 1)"
    | .int bits _ => args := args.push s!"...clvArg({x}, {bits})"
    | .float bits => args := args.push s!"...clvFArg({x}, {bits})"
    | .bytesRef isMut =>
      pre := pre.push s!"const p{k} = hostBytes({x});"
      args := args.push s!"p{k}, {x}.length, 0"
      if isMut then post := post.push s!"{x}.set(new Uint8Array(memory.buffer, p{k}, {x}.length));"
      frees := frees.push s!"blockFree(p{k});"
    | .bytesOwn =>
      pre := pre.push s!"const h{k} = exports.clv_bytes_new({x}.length, 0);"
      pre := pre.push s!"new Uint8Array(memory.buffer).set({x}, exports.clv_bytes_data(h{k}));"
      args := args.push s!"h{k}"
    | .unit => pure ()
  let call := s!"exports[{quote sig.name}]({", ".intercalate args.toList})"
  let res : List String := match sig.ret with
    | .unit => [s!"{call};"]
    | .bool => [s!"r = clvRes({call}, 1, false);"]
    | .int bits sg => [s!"r = clvRes({call}, {bits}, {sg});"]
    | .float bits => [s!"r = clvFRes({call}, {bits});"]
    | .bytesOwn =>
      [s!"const h = {call};",
       "const n = clvRes(exports.clv_bytes_len(h), 64, false);",
       "r = new Uint8Array(memory.buffer, exports.clv_bytes_data(h), Number(n)).slice();",
       "exports.clv_drop(h);"]
    | .bytesRef _ => []
  let body := pre.toList ++ ["let r;"] ++
    (if frees.isEmpty then res ++ post.toList
     else ["try {"] ++ (res ++ post.toList).map ("  " ++ ·) ++ ["} finally {"] ++
       frees.toList.map ("  " ++ ·) ++ ["}"]) ++
    (if sig.ret == .unit then [] else ["return r;"])
  [s!"    {quote sig.name}({", ".intercalate ps}) \{"] ++ body.map ("      " ++ ·) ++ ["    },"]

/-- The kind of a typed-API value for the script entry (`clvParseArg` in the runtime). -/
def ApiTy.kind : ApiTy → String
  | .bool => "bool"
  | .int bits sg => (if sg then "i" else "u") ++ toString bits
  | .float bits => s!"f{bits}"
  | .bytesRef isMut => if isMut then "mbytes" else "bytes"
  | .bytesOwn => "bytes"
  | .unit => "unit"

/-- The script entry's table of the typed API (`clvRunMain`). -/
def scriptSigs (api : List ApiSig) : String :=
  let one (sig : ApiSig) : String :=
    let ps := sig.params.map fun (n, t) => s!"[{quote n}, {quote t.kind}]"
    s!"  {quote sig.name}: [[{", ".intercalate ps}], {quote sig.ret.kind}],"
  "\n".intercalate (["const clvSigs = {"] ++ api.map one ++ ["};"])

/-! ## The module -/

/-- What a host needs to place buffers and the stack: the data segments' addresses. -/
structure Layout where
  datas     : List (Nat × DataSeg)
  stackBase : Nat
  heapBase  : Nat

def layout (m : Module) : Layout := Id.run do
  let mut pos := 16
  let mut ds : List (Nat × DataSeg) := []
  for d in m.datas do
    let a := max d.align 1
    pos := (pos + a - 1) / a * a
    ds := ds ++ [(pos, d)]
    pos := pos + d.bytes.size
  let stackBase := (pos + 15) / 16 * 16
  let heapBase := stackBase + m.limits.stack
  { datas := ds, stackBase, heapBase := (heapBase + 15) / 16 * 16 }

/-- Print a module legalized for `Target.w32` as an ES module (see the module doc); `api`:
the exports of the typed API (`apiSigs`). -/
def emitJs (m : Module) (api : List ApiSig := []) (ioMain : Bool := false) :
    Except String String := do
  if m.target != some .w32 then throw "JS backend: module not legalized for target w32"
  let masksOf (ext : Bool) (n : String) : Option ApiSig :=
    api.find? fun s => s.extern == ext && s.name == n
  let wrap (x : String) : Option Nat → String
    | some k => s!"{x} & {k}"
    | none => s!"{x} | 0"
  let sigs := api
  let api := sigs.filter (·.typed)
  let m := Backend.C.dropUnreachable m
  -- (no `switch` reaches the printer: `Legalize.legalize .w32` unswitches first)
  let lay := layout m
  let mut funcs : Std.HashMap String String := {}
  let mut nres : Std.HashMap String Nat := {}
  for (f, k) in m.funcs.zipIdx do
    if funcs.contains f.name then throw s!"JS backend: duplicate function `{f.name}`"
    funcs := funcs.insert f.name s!"f{k}_{sanitize f.name}"
    nres := nres.insert f.name f.results.length
  let mut imps : Std.HashMap String String := {}
  for (i, k) in m.imports.zipIdx do
    if imps.contains i.name then throw s!"JS backend: duplicate import `{i.name}`"
    imps := imps.insert i.name s!"imp{k}_{sanitize i.name}"
  let datas : Std.HashMap String Nat := lay.datas.foldl (fun h (a, d) => h.insert d.name a) {}
  let (modPart, instPart) := runtimeParts
  let mut out : Array String := #[
    "// Generated by `clever js` (SPEC-v3 §11.2): a Flow module legalized for w32, printed as",
    "// an ES module. ABI: see `instantiate` below.",
    ""]
  out := out ++ (modPart.splitOn "\n").toArray
  out := out.push ""
  out := out.push "/** A fresh instance: `{ exports, memory, api }`. `imports.env` holds the externs. */"
  out := out.push "export function instantiate(imports = {}) {"
  out := out.push "  const env = imports.env ?? {};"
  let dataLits := lay.datas.map fun (a, d) =>
    s!"[{a}, \"{String.join (d.bytes.toList.map hexByte)}\"]"
  out := out.push s!"  const L = \{ initialBytes: {num ((lay.heapBase + 65535) / 65536 * 65536)}, stackBase: {lay.stackBase}, stackSize: {m.limits.stack}, heapLimit: {m.limits.heap},"
  out := out.push s!"    datas: [{", ".intercalate dataLits}] };"
  out := out ++ (instPart.splitOn "\n").toArray
  for (i, k) in m.imports.zipIdx do
    let n := s!"imp{k}_{sanitize i.name}"
    out := out.push s!"  const {n} = (...a) => \{"
    out := out.push s!"    const f = env[{quote i.name}];"
    out := out.push s!"    if (typeof f !== \"function\") throw new Error({quote s!"clever: extern {i.name} is not provided"});"
    -- the w32 ABI at the boundary: `uint32` arguments, results back to `int32`
    out := out.push "    const r = f(...a.map((x) => x >>> 0));"
    -- a host that answers -1 for an `I8` means 0xff
    let rs := match masksOf true i.name with
      | some s => if s.results.length == i.results.length then s.results else []
      | none => []
    out := out.push (match rs with
      | [some k] => s!"    return r & {k};"
      | rs => if rs.any (·.isSome) then
          s!"    return [{", ".intercalate (rs.zipIdx.map fun (k, j) => wrap s!"r[{j}]" k)}];"
        else "    return Array.isArray(r) ? r.map((x) => x | 0) : r | 0;")
    out := out.push "  };"
  -- the results after the first of a multi-result function (see `.ret`)
  let maxRes := m.funcs.foldl (fun n f => max n f.results.length) 0
  if maxRes > 1 then
    let rs := (List.range (maxRes - 1)).map fun k => s!"R{k + 1} = 0"
    out := out.push s!"  let {", ".intercalate rs};"
  for f in m.funcs do
    let some jn := funcs.get? f.name | throw "JS backend: internal error"
    out := out.push ""
    out := out ++ (← emitFunc funcs imps datas nres jn f)
  out := out.push ""
  let mut exps : Array String := #[]
  let mut seen : List String := ["memory", "__heap_base"]
  for f in m.funcs do
    if let some e := f.export_ then
      if seen.contains e then throw s!"JS backend: duplicate export `{e}`"
      seen := e :: seen
      let jn := funcs.getD f.name ""
      -- the w32 ABI: `uint32` numbers in and out (inside, `int32`; see `binExpr`), several
      -- results as an array
      let ps := (List.range f.params.length).map fun k => s!"a{k}"
      let masks := match masksOf false e with
        | some s => if s.masks.length == ps.length then s.masks else ps.map fun _ => none
        | none => ps.map fun _ => none
      let call := s!"{jn}({", ".intercalate ((ps.zip masks).map fun (p, k) => wrap p k)})"
      let rs := (List.range (f.results.length - 1)).map fun k => s!"R{k + 1} >>> 0"
      let body := match f.results.length with
        | 0 => call
        | 1 => s!"{call} >>> 0"
        | _ => s!"[{call} >>> 0, {", ".intercalate rs}]"
      exps := exps.push s!"    {quote e}: ({", ".intercalate ps}) => {body},"
  out := out.push "  const exports = {"
  out := out ++ exps
  out := out.push s!"    __heap_base: \{ value: {lay.heapBase} },"
  out := out.push "    memory,"
  out := out.push "  };"
  out := out.push "  // the typed API (SPEC-v3 §11.2): number, bigint, Uint8Array"
  out := out.push "  const api = {"
  for sig in api do
    if seen.contains sig.name then out := out ++ (apiMethod sig).toArray
  out := out.push "  };"
  out := out.push "  return { exports, memory, api };"
  out := out.push "}"
  -- the script entry: `node f.mjs FN ARGS...` prints what `clever run F FN ARGS...` prints
  let api := api.filter fun sig => seen.contains sig.name
  out := out.push ""
  out := out.push (scriptSigs api)
  -- run on a worker thread with a 60 MB stack (`clvRunScript`), which loads this module
  -- again: there the module is not the main entry, and `workerData` says to run the call
  out := out.push "if (typeof process === \"object\" && (import.meta.main ??"
  out := out.push "    (import.meta.filename !== undefined && import.meta.filename === process.argv?.[1]))) {"
  out := out.push s!"  clvRunScript(instantiate, clvSigs, import.meta.url, process.argv.slice(2), {ioMain});"
  out := out.push "} else if (typeof process === \"object\" && process.versions?.node !== undefined) {"
  out := out.push "  import(clvWorkerThreads).then((wt) => {"
  out := out.push "    if (!wt.isMainThread && wt.workerData?.clvScript)"
  out := out.push s!"      clvRunScript(instantiate, clvSigs, import.meta.url, wt.workerData.argv, {ioMain});"
  out := out.push "  }, () => {});"
  out := out.push "}"
  pure ("\n".intercalate out.toList ++ "\n")

end Clever.Backend.Js
