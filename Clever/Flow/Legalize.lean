import Clever.Par
import Std.Data.HashMap
import Clever.Flow.IR
import Clever.Flow.LegalizeLimb
import Clever.Flow.Scalarize
import Clever.Flow.Unswitch

/-!
# Clever.Flow.Legalize — per-target rewrites of Flow

Owner: legalization component. Each rewrite must preserve the interpreter semantics exactly
(and the backend preconditions documented in `Clever/Flow/IR.lean`).

## Targets
* `interp` — identity.
* `c` — identity (C has `unsigned __int128`); the module is checked for `mulhiU` at 128 bits.
* `wasm` — values are `bv 32`, `bv 64` or `ptr`:
  - **narrow** `bv 1/8/16` live in `bv 32` locals holding the zero-extended value (so a widened
    boolean is 0 or 1). Ops are done at 32 bits and re-masked where the result could exceed the
    width (`add sub mul shl not`, rotates); `udiv urem and or xor lshr` and comparisons need no
    mask; `mulhiU` is `mul` + `lshr`. Loads/stores of narrow widths use the relaxed forms.
  - **native** `bv 32/64` stay, except `mulhiU` (64: four 32×32→64 multiplies on halves,
    three for a square; or kept as is by `legalizeWasmC`; 32: via a 64-bit product).
  - **pairs**: `bv 128` becomes `(lo, hi) : bv 64` (params, results, call args, imports: lo
    first). `add sub` with carry/borrow, `mul` = `lo·lo` (+ `mulhiU 64` expansion) + cross
    terms, bitwise per limb, shifts by `n = amount.lo` with `n = 0 / n < 64 / n ≥ 64` cases,
    rotates as a half swap plus a sub-64 rotation, comparisons lexicographic, `udiv urem` via
    the helper function `__clever_udivmod128` (restoring shift-subtract, 128 iterations, with a
    64-bit fast path; for divisor 0 it yields `q = 2^128-1, r = a`, matching the interpreter).
    128-bit loads/stores become two 64-bit accesses (lo at +0, hi at +8).
  - comparisons write `bv 32` (relaxed form) and every condition is a `bv 32`;
  - the `index` of every `Addr` is a `bv 32` (wider indices are truncated: Lower only uses
    bounds-checked indices, which are < the array length, hence < 2^32).
* `w32` (SPEC-v3 §11.1, the JS printer's target) — values are `bv 32` and `ptr`. Two
  passes of the same rewrite: first the wasm one (`wasmCfg`, keeping `mulhiU 64`), which
  leaves `bv 32`, `bv 64` and `ptr`; then `w32Cfg`, which splits every `bv 64` into
  `(lo, hi) : bv 32` pairs with the same `LegalizeLimb` algorithms at limb width 32. So a
  `bv 128` is four 32-bit limbs, the wasm `__clever_udivmod128` helper is itself split, and
  `udiv urem` at 64 bits go through `__clever_udivmod64`. `mulhiU 64` is the high pair of
  a 4-limb product (`pairMulHi`), `mulhiU 32` uses 16-bit halves (`Limb.mulhiShort`).
  `rotl/rotr 32` stay (JS prints them). Signed ops at 64 bits and `sext 32→64` are
  desugared first (`desugarSigned`), as for any width the target lacks. In the second pass
  `par` becomes a call of its body over the whole range (the JS target runs `par for`
  sequentially), and the counts of `copyBytes`/`fillBytes` and the size of `halloc` are
  narrowed to their low limb (`halloc`: clamped to `2^32 - 1` when the high limb is not
  zero, which always exceeds the heap limit, and a heap limit of 4 GiB or more is refused).

Shift amounts keep their precondition (`amount < w`, guaranteed by Lower's checks); the
legalized shift code relies on it (for a pair it only reads `amount.lo`).

After a wasm/w32 rewrite the result is checked with `validate`.
-/

namespace Clever.Flow.Legalize

/-! ## Validation (also used by the tests) -/

section Validate

structure VEnv where
  m          : Module
  t          : Option Target
  /-- Exact forms only (Lower output, C). -/
  exact      : Bool
  f          : Func
  tys        : Std.HashMap LocalId Local
  allowIdx64 : Bool := false
  /-- The module's functions by name (the first of each name, as `Module.findFunc?`). -/
  fix        : Std.HashMap String Func := {}

/-- Width of byte counts and heap sizes: `bv 32` on `w32`, else `bv 64`. -/
def VEnv.countW (e : VEnv) : W := if e.t == some .w32 then .w32 else .w64

abbrev VM := ReaderT VEnv (StateT (Std.HashMap LocalId Nat) (Except String))

def vfail {α : Type} (msg : String) : VM α := do
  throw s!"invalid Flow in `{(← read).f.name}`: {msg}"

def opTy (o : Operand) : VM VTy := do
  match o with
  | .imm w n =>
    if n < w.modulus then pure (.bv w) else vfail s!"immediate {n} does not fit {w}"
  | .local id =>
    match (← read).tys[id]? with
    | some l => pure l.ty
    | none => vfail s!"undeclared local {id}"

def expectTy (o : Operand) (t : VTy) (what : String) : VM Unit := do
  let t' ← opTy o
  unless t' == t do vfail s!"{what}: operand {repr o} has type {t'}, expected {t}"

def bvWidth (o : Operand) (what : String) : VM W := do
  match ← opTy o with
  | .bv w => pure w
  | t => vfail s!"{what}: expected a bitvector, got {t}"

def dstTy (d : LocalId) : VM VTy := do
  let some l := (← read).tys[d]? | vfail s!"undeclared local {d}"
  if !l.mutable then
    modify fun m => m.insert d (m.getD d 0 + 1)
  pure l.ty

def checkCond (c : Operand) : VM Unit := do
  let w ← bvWidth c "condition"
  let e ← read
  if e.exact && w != .w1 then vfail s!"condition of width {w} in an exact-form module"
  match e.t with
  | some .wasm => unless w == .w32 do vfail s!"wasm condition of width {w}"
  | some .w32 => unless w == .w32 do vfail s!"w32 condition of width {w}"
  | _ => pure ()

def noNarrowOp (w : W) (what : String) : VM Unit := do
  let t := (← read).t
  if (t == some .wasm || t == some .w32) && (w == .w1 || w == .w8 || w == .w16) then
    vfail s!"{t.getD .wasm}: {what} at width {w}"

def checkAddr (a : Addr) : VM Unit := do
  expectTy a.base .ptr "address base"
  match a.index with
  | none => pure ()
  | some i =>
    let w ← bvWidth i "address index"
    let e ← read
    let t := e.t
    if (t == some .wasm || t == some .w32) && !e.allowIdx64 && w != .w32 then
      vfail s!"{t.getD .wasm} address index of width {w}"

partial def vInsts (labels : List String) (is : List Inst) : VM Unit :=
  is.forM fun i => vInst labels i
where
  vInst (labels : List String) (i : Inst) : VM Unit := do
    let e ← read
    match i with
    | .bin d op w a b =>
      unless op.validAt w do vfail s!"{op.mnemonic} at width {w}"
      if op.isSigned && (e.t == some .wasm || e.t == some .w32) then
        if op == .mulhiS && !e.allowIdx64 then vfail s!"{op.mnemonic} survived legalization"
        unless w == .w32 || (w == .w64 && e.t == some .wasm) do
          vfail s!"{op.mnemonic} at width {w} survived legalization"
      expectTy a (.bv w) op.mnemonic
      expectTy b (.bv w) op.mnemonic
      let dt ← dstTy d
      if op.isComparison then
        match dt with
        | .bv dw =>
          if e.exact && dw != .w1 then vfail "comparison into a non-bv1 local"
          match e.t with
          | some .wasm => unless dw == .w32 || dw == .w64 do vfail s!"wasm comparison dst {dw}"
          | some .w32 => unless dw == .w32 do vfail s!"w32 comparison dst {dw}"
          | _ => pure ()
        | _ => vfail "comparison into a ptr or vec"
      else
        unless dt == .bv w do vfail s!"{op.mnemonic}: dst type {dt}, expected {VTy.bv w}"
        noNarrowOp w op.mnemonic
    | .not d w a =>
      expectTy a (.bv w) "not"
      unless (← dstTy d) == .bv w do vfail "not: dst type"
      noNarrowOp w "not"
    | .zext d f t a | .trunc d f t a =>
      expectTy a (.bv f) "zext/trunc"
      unless (← dstTy d) == .bv t do vfail "zext/trunc: dst type"
      if (i matches .zext ..) && f.bits > t.bits then vfail "zext to a narrower width"
      if (i matches .trunc ..) && f.bits < t.bits then vfail "trunc to a wider width"
      noNarrowOp f "zext/trunc"
      noNarrowOp t "zext/trunc"
    | .sext d f t a =>
      expectTy a (.bv f) "sext"
      unless (← dstTy d) == .bv t do vfail "sext: dst type"
      if f.bits > t.bits || f == .w1 then vfail "sext to a narrower width or from bv1"
      match e.t with
      | some .wasm => unless f == .w32 && t == .w64 do vfail s!"wasm: sext from {f} to {t}"
      | some .w32 => vfail "w32: sext"
      | _ => pure ()
    | .select d ty c a b =>
      let _ ← bvWidth c "select condition"
      if e.t == some .w32 || e.t == some .wasm then checkCond c
      else if e.exact then checkCond c
      expectTy a ty "select"
      expectTy b ty "select"
      unless (← dstTy d) == ty do vfail "select: dst type"
    | .mov d s =>
      let st ← opTy s
      unless (← dstTy d) == st do vfail s!"mov: dst/src types differ ({st})"
    | .alloca d _ al =>
      unless (← dstTy d) == .ptr do vfail "alloca: dst not ptr"
      if al == 0 then vfail "alloca: alignment 0"
    | .dataAddr d seg =>
      unless (← dstTy d) == .ptr do vfail "dataAddr: dst not ptr"
      if (e.m.findData? seg).isNone then vfail s!"unknown data segment {seg}"
    | .addr d a =>
      checkAddr a
      unless (← dstTy d) == .ptr do vfail "addr: dst not ptr"
    | .load d w a =>
      checkAddr a
      match ← dstTy d with
      | .bv dw =>
        if e.exact then unless dw == w do vfail "load: dst width differs (exact form)"
        if dw.bits < w.bits then vfail "load: dst narrower than the access"
        noNarrowOp dw "load dst"
      | .ptr => unless w == .w64 do vfail "load into a ptr: a pointer slot is 64 bits"
      | _ => vfail "load into a vec"
    | .store w a v =>
      checkAddr a
      if (← opTy v) == .ptr then
        unless w == .w64 do vfail "store of a ptr: a pointer slot is 64 bits"
      else
      let vw ← bvWidth v "store value"
      if e.exact then unless vw == w do vfail "store: value width differs (exact form)"
      if vw.bits < w.bits then vfail "store: value narrower than the access"
    | .memcpy a b _ => checkAddr a; checkAddr b
    | .memset a byte _ =>
      checkAddr a
      if byte ≥ 256 then vfail "memset: byte ≥ 256"
    | .prim ds p args =>
      let sig := p.flowSig
      -- on `w32` a float primitive's 64-bit operands and results are limb pairs
      let limbs (ts : List VTy) : Nat :=
        if e.t == some .w32 && p matches .float _ then
          ts.foldl (fun n t => n + (if t == .bv .w64 then 2 else 1)) 0
        else ts.length
      unless limbs sig.params == args.length do vfail s!"primitive {p.name}: argument count"
      unless limbs sig.results == ds.length do vfail s!"primitive {p.name}: result count"
      -- exact forms only: a primitive that survives legalization for wasm keeps its
      -- signature (the relaxed widths are the business of whoever keeps it)
      if e.exact then
        for (a, t) in args.zip sig.params do expectTy a t s!"argument of primitive {p.name}"
        for (d, r) in ds.zip sig.results do
          unless (← dstTy d) == r do vfail s!"primitive {p.name}: result type"
      else
        for a in args do let _ ← opTy a
        for d in ds do let _ ← dstTy d
    | .vload d lane n a =>
      checkAddr a
      unless (← dstTy d) == .vec lane n do vfail "vload: dst type"
    | .vstore lane n a v =>
      checkAddr a
      expectTy v (.vec lane n) "vstore"
    | .assume c _ => checkCond c
    | .par callee ctx count =>
      match e.fix.get? callee with
      | some g =>
        unless g.paramTys == [.ptr, .bv .w64, .bv .w64] && g.results.isEmpty do
          vfail s!"par: `{callee}` must take (ptr, i64, i64) and return nothing"
      | none => vfail s!"par: unknown function {callee}"
      expectTy ctx .ptr "par context"
      expectTy count (.bv .w64) "par count"
    | .copyBytes a b n =>
      checkAddr a; checkAddr b
      expectTy n (.bv e.countW) "copyBytes count"
    | .fillBytes a byte n =>
      checkAddr a
      let bw ← bvWidth byte "fillBytes byte"
      if e.exact then unless bw == .w8 do vfail "fillBytes: byte is not a bv 8 (exact form)"
      expectTy n (.bv e.countW) "fillBytes count"
    | .call kind ds callee args =>
      let (ps, rs) ← match kind with
        | .direct =>
          match e.fix.get? callee with
          | some g => pure (g.paramTys, g.results)
          | none => vfail s!"call of unknown function {callee}"
        | .extern =>
          match e.m.findImport? callee with
          | some g => pure (g.params, g.results)
          | none => vfail s!"call of unknown import {callee}"
      unless ps.length == args.length do vfail s!"call of {callee}: argument count"
      for (a, p) in args.zip ps do expectTy a p s!"argument of {callee}"
      unless rs.length == ds.length do vfail s!"call of {callee}: result count"
      for (d, r) in ds.zip rs do
        unless (← dstTy d) == r do vfail s!"call of {callee}: result type"
    | .halloc d n al =>
      expectTy n (.bv e.countW) "halloc size"
      unless (← dstTy d) == .ptr do vfail "halloc: dst not ptr"
      unless al ≥ 1 && al ≤ 16 do vfail "halloc: alignment must be 1..16"
    | .hfree p => expectTy p .ptr "hfree operand"
    | .arenaEnter d => unless (← dstTy d) == .bv .w32 do vfail "arenaEnter: dst not bv 32"
    | .arenaExit a => expectTy a (.bv .w32) "arenaExit operand"
    | .hrealloc d p n =>
      if let some p := p then expectTy p .ptr "hrealloc operand"
      expectTy n (.bv e.countW) "hrealloc size"
      unless (← dstTy d) == .ptr do vfail "hrealloc: dst not ptr"
    | .trap .. => pure ()
    | .block l body => vInsts (l :: labels) body
    | .loop l body => vInsts (l :: labels) body
    | .ite c t el =>
      checkCond c
      vInsts labels t
      vInsts labels el
    | .switch s w as d =>
      expectTy s (.bv w) "switch scrutinee"
      let mut seen : Std.HashSet Nat := {}
      for (ks, b) in as do
        for k in ks do
          unless k < w.modulus do vfail s!"switch key {k} does not fit {w}"
          if seen.contains k then vfail s!"switch key {k} appears twice"
          seen := seen.insert k
        vInsts labels b
      vInsts labels d
    | .br l => unless labels.contains l do vfail s!"br to unknown label {l}"
    | .brIf c l =>
      checkCond c
      unless labels.contains l do vfail s!"br_if to unknown label {l}"
    | .ret vs =>
      unless vs.length == e.f.results.length do vfail "ret: value count"
      for (v, r) in vs.zip e.f.results do expectTy v r "ret"

/-- The functions of `m` by name: the first of each name, as `Module.findFunc?` finds. -/
def funcsByName (m : Module) : Std.HashMap String Func :=
  m.funcs.foldl (fun s f => s.insertIfNew f.name f) {}

/-- `fix`: `funcsByName m`. -/
def validateFunc (m : Module) (t : Option Target) (exact : Bool) (fix : Std.HashMap String Func)
    (f : Func) (allowVec : Bool := false) (allowIdx64 : Bool := false) : Except String Unit := do
  let mut tys : Std.HashMap LocalId Local := {}
  for l in f.locals do
    if tys.contains l.id then throw s!"invalid Flow in `{f.name}`: duplicate local {l.id}"
    if let some t := t then
      unless t.supports l.ty || (allowVec && l.ty matches .vec ..) do
        throw s!"invalid Flow in `{f.name}`: local {l.id} of type {l.ty} not supported by {t}"
    tys := tys.insert l.id l
  for p in f.params do
    unless tys.contains p do throw s!"invalid Flow in `{f.name}`: undeclared parameter {p}"
  let env : VEnv := { m, t, exact, f, tys, allowIdx64, fix }
  let ((), writes) ← ((vInsts [] f.body).run env).run {}
  for (id, n) in writes.toList do
    if f.params.contains id then
      throw s!"invalid Flow in `{f.name}`: parameter {id} is written"
    if n > 1 then
      throw s!"invalid Flow in `{f.name}`: temp {id} is written by {n} instructions"

/-- Structural / type check of a module: declared locals, operand and result types (exact
forms if `t` is `none` or `c`, relaxed forms otherwise), call signatures, labels in scope,
single static writes of temps, `mulhiU` widths, and (for `some t`) `Target.supports` plus the
wasm/w32 restrictions. Does not check dominance of temps. -/
def validate (t : Option Target) (m : Module) (allowVec : Bool := false)
    (allowIdx64 : Bool := false) : Except String Unit := do
  let exact := t == none || t == some .c
  let fix := funcsByName m
  -- every function on its own, in parallel tasks; the first failure in module order is the
  -- error, as one after the other
  discard <| Par.parMapE (fun f => validateFunc m t exact fix f allowVec allowIdx64) m.funcs.toArray
  if let some t := t then
    for i in m.imports do
      for ty in i.params ++ i.results do
        unless t.supports ty do throw s!"import {i.name}: type {ty} not supported by {t}"

end Validate

/-! ## Rewriting machinery -/

/-- Per-target configuration of the wasm/w32 rewrite. -/
structure Cfg where
  target : Target
  /-- Width of one limb of a split pair. -/
  limb   : W
  /-- The width that is split into a `(lo, hi)` pair of limbs. -/
  wide   : W
  /-- Width of booleans (comparison results, conditions). -/
  boolW  : W
  /-- Widths stored widened (zero-extended) in `bv 32`. -/
  narrow : List W
  /-- Widths kept as they are. -/
  native : List W
  /-- Keep `mulhiU` at the limb width instead of expanding it (`legalizeWasmC`). -/
  keepMulhi : Bool := false
  /-- Keep `Vec` locals, vector primitives and `vload` / `vstore` as they are
  (`legalizeWasmC`: clang compiles them with `-msimd128`). The reference emitter has no
  vectors and rejects them. -/
  keepVec : Bool := false
  /-- Keep the float primitives (SPEC-v3 §5.7), operands and results as limbs: `w32`, whose
  printer calls the JS runtime's float helpers. -/
  keepFloat : Bool := false
  fname  : String := ""
  /-- Use the two-step middle column for the high limb product (`mulhiLimb`). `--no-opt`
  turns it off and gets the original four-sum expansion, byte for byte. -/
  shortMulhi : Bool := true
  /-- Keep 64-bit `Addr.index` without truncating to 32-bit (64-bit GPU backends: CUDA). -/
  keepIdx64 : Bool := false
  /-- Keep native 32/64-bit `ScalarPrim`s (`addCarry`, `subBorrow`, `clz`, `ctz`, `byteSwap`,
  `select`) and `mulhiU 32` / `mulhiS 32/64` for targets with hardware PTX/GPU support. -/
  keepScalarPrim : Bool := false

def wasmCfg : Cfg :=
  { target := .wasm, limb := .w64, wide := .w128, boolW := .w32,
    narrow := [.w1, .w8, .w16], native := [.w32, .w64] }

/-- The second pass of the `w32` legalization, over a module already legalized for wasm
(so only `bv 32`, `bv 64` and `ptr` remain). -/
def w32Cfg : Cfg :=
  { target := .w32, limb := .w32, wide := .w64, boolW := .w32,
    narrow := [], native := [.w32] }

inductive Cat where
  | narrow | native | pair
  deriving BEq, Inhabited

/-- How an original local is represented after the rewrite. -/
inductive Rep where
  /-- One local of (physical) width `w`. -/
  | one (id : LocalId) (w : W)
  | ptr (id : LocalId)
  | two (lo hi : LocalId)
  /-- A kept vector local (`Cfg.keepVec`). -/
  | vec (id : LocalId) (ty : VTy)
  deriving Inhabited

/-- A rewritten operand. -/
inductive LV where
  | one (o : Operand) (w : W)
  | ptr (o : Operand)
  | two (lo hi : Operand)
  | vec (o : Operand) (ty : VTy)
  deriving Inhabited

structure LSt where
  locals  : Array Local := #[]
  next    : Nat := 0
  code    : Array Inst := #[]
  reps    : Std.HashMap LocalId Rep := {}
  needDiv : Bool := false

abbrev LM := ReaderT Cfg (StateT LSt (Except String))

instance {α : Type} : Inhabited (LM α) := ⟨throw "Legalize: internal error"⟩

def lfail {α : Type} (msg : String) : LM α := do
  let c ← read
  throw s!"Legalize ({c.target}): in function `{c.fname}`: {msg}"

def catOf (w : W) : LM Cat := do
  let c ← read
  if c.narrow.contains w then pure .narrow
  else if c.native.contains w then pure .native
  else if w == c.wide then pure .pair
  else lfail s!"{w} values are not supported on {c.target}"

def physOf (w : W) : LM W := do
  match ← catOf w with
  | .narrow => pure .w32
  | .native => pure w
  | .pair => pure (← read).limb

def freshL (ty : VTy) (name : String := "lg") (mutable : Bool := false) : LM LocalId := do
  let s ← get
  set { s with next := s.next + 1, locals := s.locals.push { id := s.next, name, ty, mutable } }
  pure s.next

def emitL (i : Inst) : LM Unit := modify fun s => { s with code := s.code.push i }

def collectL {α : Type} (k : LM α) : LM (α × List Inst) := do
  let saved := (← get).code
  modify fun s => { s with code := #[] }
  let r ← k
  let body := (← get).code
  modify fun s => { s with code := saved }
  pure (r, body.toList)

def imm (w : W) (n : Nat) : Operand := .imm w (n % w.modulus)

/-- `a op_w b` into a fresh temp (comparisons: a `boolW` temp). -/
def bn (op : BinOp) (w : W) (a b : Operand) : LM Operand := do
  let c ← read
  let d ← freshL (if op.isComparison then .bv c.boolW else .bv w)
  emitL (.bin d op w a b)
  pure (.local d)

def notL (w : W) (a : Operand) : LM Operand := do
  let d ← freshL (.bv w)
  emitL (.not d w a)
  pure (.local d)

def zextL (f t : W) (a : Operand) : LM Operand := do
  if f == t then pure a
  else
    let d ← freshL (.bv t)
    emitL (.zext d f t a)
    pure (.local d)

def truncL (f t : W) (a : Operand) : LM Operand := do
  if f == t then pure a
  else
    let d ← freshL (.bv t)
    emitL (.trunc d f t a)
    pure (.local d)

def selL (ty : VTy) (c a b : Operand) : LM Operand := do
  let d ← freshL ty
  emitL (.select d ty c a b)
  pure (.local d)

def boolToLimb (b : Operand) : LM Operand := do
  let c ← read
  zextL c.boolW c.limb b

def repOf (id : LocalId) : LM Rep := do
  match (← get).reps[id]? with
  | some r => pure r
  | none => lfail s!"unknown local {id}"

def rd (o : Operand) : LM LV := do
  match o with
  | .imm w n =>
    match ← catOf w with
    | .narrow => pure (.one (.imm .w32 n) .w32)
    | .native => pure (.one (.imm w n) w)
    | .pair =>
      let L := (← read).limb
      pure (.two (imm L n) (imm L (n >>> L.bits)))
  | .local id =>
    match ← repOf id with
    | .one i w => pure (.one (.local i) w)
    | .ptr i => pure (.ptr (.local i))
    | .two a b => pure (.two (.local a) (.local b))
    | .vec i t => pure (.vec (.local i) t)

def rdOne (o : Operand) : LM (Operand × W) := do
  match ← rd o with
  | .one x w => pure (x, w)
  | _ => lfail s!"expected a single value for {repr o}"

/-- Flatten a rewritten operand into call arguments / return values. -/
def LV.flat : LV → List Operand
  | .one x _ => [x]
  | .ptr x => [x]
  | .two a b => [a, b]
  | .vec x _ => [x]

def Rep.flat : Rep → List LocalId
  | .one i _ => [i]
  | .ptr i => [i]
  | .two a b => [a, b]
  | .vec i _ => [i]

def flatTy (t : VTy) : LM (List VTy) := do
  match t with
  | .ptr =>
    unless (← read).target.supports .ptr do lfail "pointers are not supported"
    pure [.ptr]
  | .bv w =>
    match ← catOf w with
    | .narrow => pure [.bv .w32]
    | .native => pure [.bv w]
    | .pair => let L := (← read).limb; pure [.bv L, .bv L]
  | .vec .. => if (← read).keepVec then pure [t] else lfail (notInReference "Vec")

/-- Turn any value into a target condition (`boolW`, true iff nonzero). -/
def cond (o : Operand) : LM Operand := do
  let c ← read
  match ← rd o with
  | .one x w => if w == c.boolW then pure x else bn .ne w x (.imm w 0)
  | .two a b =>
    let t ← bn .or c.limb a b
    bn .ne c.limb t (.imm c.limb 0)
  | .ptr _ | .vec .. => lfail "pointer or vector used as a condition"

/-! ## Limb arithmetic -/

/-- Boolean `and` / `or` at `boolW`. -/
def band (a b : Operand) : LM Operand := do bn .and (← read).boolW a b
def bor (a b : Operand) : LM Operand := do bn .or (← read).boolW a b

def slotL (name : String) : LM LocalId := do
  let c ← read
  freshL (.bv c.limb) name true

/-- `if c then t else e` on pairs: two mutable slots written at the end of each arm. -/
def ite2L (c : Operand) (t e : LM (Operand × Operand)) : LM (Operand × Operand) := do
  let r0 ← slotL "sel_lo"
  let r1 ← slotL "sel_hi"
  let arm (k : LM (Operand × Operand)) : LM (List Inst) := do
    let (_, body) ← collectL do
      let p ← k
      emitL (.mov r0 p.1)
      emitL (.mov r1 p.2)
    pure body
  let tb ← arm t
  let eb ← arm e
  emitL (.ite c tb eb)
  pure (.local r0, .local r1)

/-- The limb operations of `Clever/Flow/LegalizeLimb.lean` as emitted Flow: each operation
is one instruction at the limb width into a fresh temp (comparisons: a `boolW` temp). The
pair rewrites below are those generic definitions run with these operations, and
`Clever/Flow/LegalizeProofs.lean` proves the same definitions correct when each operation
means what the interpreter says the instruction computes. -/
def limbOps : LM (LimbOps LM Operand Operand) := do
  let L := (← read).limb
  pure {
    bits := L.bits, const := imm L, same := fun a b => a == b
    add := bn .add L, sub := bn .sub L, mul := bn .mul L
    and := bn .and L, or := bn .or L, shl := bn .shl L, lshr := bn .lshr L
    eq := bn .eq L, ne := bn .ne L, ult := bn .ult L, ule := bn .ule L
    band := band, bor := bor, ofBool := boolToLimb, ite2 := ite2L }

/-- High half of the `2L`-bit product at the limb width: `Limb.mulhiShort` (four multiplies
on half limbs, three for a square), or `Limb.mulhiSum` for `--no-opt`, whose output must
stay identical to the unoptimized compiler. A configuration with `keepMulhi` gets a single
`mulhiU L` instead. -/
def mulhiLimb (a b : Operand) : LM Operand := do
  if (← read).keepMulhi then return ← bn .mulhiU (← read).limb a b
  if (← read).shortMulhi then Limb.mulhiShort (← limbOps) a b
  else Limb.mulhiSum (← limbOps) a b

abbrev Pair := Operand × Operand

def pairAdd (a b : Pair) : LM Pair := do Limb.pairAdd (← limbOps) a b

def pairSub (a b : Pair) : LM Pair := do Limb.pairSub (← limbOps) a b

def pairMul (a b : Pair) : LM Pair := do Limb.pairMul (← limbOps) mulhiLimb a b

/-- High pair of the 4-limb product (used for `mulhiU` at the split width on w32). -/
def pairMulHi (a b : Pair) : LM Pair := do
  let L := (← read).limb
  let (a0, a1) := a
  let (b0, b1) := b
  let p00h ← mulhiLimb a0 b0
  let p01l ← bn .mul L a0 b1
  let p01h ← mulhiLimb a0 b1
  let p10l ← bn .mul L a1 b0
  let p10h ← mulhiLimb a1 b0
  let p11l ← bn .mul L a1 b1
  let p11h ← mulhiLimb a1 b1
  -- limb 1 (only its carries matter)
  let t1 ← bn .add L p00h p01l
  let k1 ← bn .ult L t1 p00h
  let t1b ← bn .add L t1 p10l
  let k1b ← bn .ult L t1b t1
  let c1a ← boolToLimb k1
  let c1b ← boolToLimb k1b
  let c1 ← bn .add L c1a c1b
  -- limb 2
  let t2 ← bn .add L p11l p01h
  let k2 ← bn .ult L t2 p11l
  let t2b ← bn .add L t2 p10h
  let k2b ← bn .ult L t2b t2
  let t2c ← bn .add L t2b c1
  let k2c ← bn .ult L t2c t2b
  -- limb 3
  let c2a ← boolToLimb k2
  let c2b ← boolToLimb k2b
  let c2c ← boolToLimb k2c
  let s0 ← bn .add L p11h c2a
  let s1 ← bn .add L s0 c2b
  let hi ← bn .add L s1 c2c
  pure (t2c, hi)

def Cmp.ofBinOp? : BinOp → Option Cmp
  | .eq => some .eq | .ne => some .ne | .ult => some .ult | .ule => some .ule
  | .ugt => some .ugt | .uge => some .uge | _ => none

def pairCmp (op : BinOp) (a b : Pair) : LM Operand := do
  match Cmp.ofBinOp? op with
  | some k => Limb.pairCmp (← limbOps) k a b
  | none => lfail s!"pairCmp: {op.mnemonic} is not a comparison"

/-- `a << n` / `a >> n` for a pair, `n < 2L` (the shift precondition). -/
def pairShift (left : Bool) (a : Pair) (n : Operand) : LM Pair := do
  Limb.pairShift (← limbOps) left a n

/-- Rotate a pair left by `k mod 2L` (`k` = low limb of the amount; `2L` divides `2^L`). -/
def pairRotl (a : Pair) (k : Operand) : LM Pair := do
  let L := (← read).limb
  let Lb := L.bits
  let k' ← bn .and L k (imm L (2 * Lb - 1))
  let hb ← bn .and L k' (imm L Lb)
  let sw ← bn .ne L hb (imm L 0)
  let x0 ← selL (.bv L) sw a.2 a.1
  let x1 ← selL (.bv L) sw a.1 a.2
  let m ← bn .and L k' (imm L (Lb - 1))
  let r0 ← slotL "rot_lo"
  let r1 ← slotL "rot_hi"
  let z ← bn .eq L m (imm L 0)
  let (_, zb) ← collectL do
    emitL (.mov r0 x0)
    emitL (.mov r1 x1)
  let (_, nzb) ← collectL do
    let s ← bn .sub L (imm L Lb) m
    let t1 ← bn .shl L x0 m
    let t2 ← bn .lshr L x1 s
    emitL (.bin r0 .or L t1 t2)
    let t3 ← bn .shl L x1 m
    let t4 ← bn .lshr L x0 s
    emitL (.bin r1 .or L t3 t4)
  emitL (.ite z zb nzb)
  pure (.local r0, .local r1)

def divName (c : Cfg) : String := s!"__clever_udivmod{c.wide.bits}"

def pairDivMod (a b : Pair) : LM (Pair × Pair) := do
  let c ← read
  let L := c.limb
  let q0 ← freshL (.bv L) "q_lo"
  let q1 ← freshL (.bv L) "q_hi"
  let r0 ← freshL (.bv L) "r_lo"
  let r1 ← freshL (.bv L) "r_hi"
  emitL (.call .direct [q0, q1, r0, r1] (divName c) [a.1, a.2, b.1, b.2])
  modify fun s => { s with needDiv := true }
  pure ((.local q0, .local q1), (.local r0, .local r1))

/-- `(x << k) | (x >> s)` rotation on a single value of width `w` held in a `p`-bit local
(`p = w` or a widened narrow value), rotate amount `k mod w`, result masked to `w` bits. -/
def rotSingle (left : Bool) (w p : W) (x k : Operand) : LM Operand := do
  if w == .w1 then pure x
  else
    let k' ← bn .and p k (imm p (w.bits - 1))
    let s0 ← bn .sub p (imm p w.bits) k'
    let s ← bn .and p s0 (imm p (w.bits - 1))
    let (u, v) ← if left then do pure (← bn .shl p x k', ← bn .lshr p x s)
                 else do pure (← bn .lshr p x k', ← bn .shl p x s)
    let o ← bn .or p u v
    if w == p then pure o else bn .and p o (imm p w.mask)

/-! ## Instruction rewrite -/

def writeOne (dst : LocalId) (v : Operand) : LM Unit := do
  match ← repOf dst with
  | .one d _ => emitL (.mov d v)
  | .ptr d | .vec d _ => emitL (.mov d v)
  | .two .. => lfail "single value written to a pair"

def writeTwo (dst : LocalId) (p : Pair) : LM Unit := do
  match ← repOf dst with
  | .two lo hi =>
    emitL (.mov lo p.1)
    emitL (.mov hi p.2)
  | _ => lfail "pair written to a single local"

/-- Write a boolean (`boolW`, 0/1) into `dst`, whatever its representation. -/
def writeBool (dst : LocalId) (b : Operand) : LM Unit := do
  let c ← read
  match ← repOf dst with
  | .one d w =>
    if w == c.boolW then emitL (.mov d b)
    else if w.bits > c.boolW.bits then emitL (.zext d c.boolW w b)
    else
      -- boolean into a narrower local (wasm 0/1 i32 into a native bv1: not reachable)
      emitL (.trunc d c.boolW w b)
  | .two lo hi =>
    emitL (.mov lo (← boolToLimb b))
    emitL (.mov hi (imm c.limb 0))
  | .ptr _ | .vec .. => lfail "boolean written to a pointer or vector"

def legAddr (a : Addr) : LM Addr := do
  let c ← read
  let base ← match ← rd a.base with
    | .ptr p => pure p
    | _ => lfail "address base is not a pointer"
  let index ← match a.index with
    | none => pure none
    | some i =>
      match ← rd i with
      | .one x w =>
        if c.target == .wasm && !c.keepIdx64 && w != .w32 then some <$> truncL w .w32 x else pure (some x)
      | .two x _ =>
        if c.target == .wasm && !c.keepIdx64 then some <$> truncL c.limb .w32 x else pure (some x)
      | .ptr _ | .vec .. => lfail "pointer or vector used as an address index"
  pure { a with base, index }

/-- A byte count (`copyBytes`, `fillBytes`): on `w32` the low limb of a `bv 64` pair. The
count of an access that runs is the size of a buffer in memory, below `2^32` on a 32-bit
target, so the high limb is zero whenever the instruction executes. -/
def countOf (n : Operand) : LM Operand := do
  match ← rd n with
  | .one x _ => pure x
  | .two lo _ =>
    if (← read).target == .w32 then pure lo else lfail "byte count is a pair"
  | _ => lfail "byte count is a pointer or vector"

/-- Comparison of two rewritten operands at original width `w`; returns a `boolW` value. -/
def cmpLV (op : BinOp) (_w : W) (A B : LV) : LM Operand := do
  match A, B with
  | .two a0 a1, .two b0 b1 => pairCmp op (a0, a1) (b0, b1)
  | .one x p, .one y _ =>
    bn op p x y
  | _, _ => lfail s!"{op.mnemonic}: operand shapes differ"

def nativeBin (d : LocalId) (op : BinOp) (w : W) (x y : Operand) : LM Unit := do
  let c ← read
  if op == .mulhiU then
    if w == c.limb then emitL (.mov d (← mulhiLimb x y))
    else if w == .w32 then
      if c.keepScalarPrim then emitL (.bin d .mulhiU .w32 x y)
      else
        -- wasm: through a 64-bit product
        let zx ← zextL .w32 .w64 x
        let zy ← zextL .w32 .w64 y
        let p ← bn .mul .w64 zx zy
        let h ← bn .lshr .w64 p (imm .w64 32)
        emitL (.trunc d .w64 .w32 h)
    else if w == .w1 then emitL (.mov d (imm .w1 0))
    else lfail s!"mulhiU at {w}"
  else emitL (.bin d op w x y)

def narrowBin (d : LocalId) (op : BinOp) (w : W) (x y : Operand) : LM Unit := do
  let p := W.w32
  match op with
  | .add | .sub | .mul | .shl =>
    let t ← bn op p x y
    emitL (.bin d .and p t (imm p w.mask))
  | .mulhiU =>
    let t ← bn .mul p x y
    emitL (.bin d .lshr p t (imm p w.bits))
  | .udiv | .urem | .and | .or | .xor | .lshr => emitL (.bin d op p x y)
  | .rotl | .rotr => emitL (.mov d (← rotSingle (op == .rotl) w p x y))
  | _ => lfail s!"narrowBin: {op.mnemonic}"

def pairBin (op : BinOp) (a b : Pair) : LM Pair := do
  let c ← read
  let L := c.limb
  match op with
  | .add => pairAdd a b
  | .sub => pairSub a b
  | .mul => pairMul a b
  | .mulhiU =>
    if c.target == .w32 then pairMulHi a b
    else lfail s!"mulhiU at {c.wide} is ill-formed"
  | .udiv => do pure (← pairDivMod a b).1
  | .urem => do pure (← pairDivMod a b).2
  | .and | .or | .xor => do pure (← bn op L a.1 b.1, ← bn op L a.2 b.2)
  | .shl => pairShift true a b.1
  | .lshr => pairShift false a b.1
  | .rotl => pairRotl a b.1
  | .rotr => do pairRotl a (← bn .sub L (imm L 0) b.1)
  | _ => lfail s!"pairBin: {op.mnemonic}"

mutual

/-- Rewrite one instruction (appending its rewrite to `LSt.code`). -/
def legInst (i : Inst) : LM Unit := do
  let c ← read
  match i with
  | .bin dst op w a b =>
    unless op.validAt w do lfail s!"{op.mnemonic} at width {w} is ill-formed"
    let A ← rd a
    let B ← rd b
    if op.isComparison then writeBool dst (← cmpLV op w A B)
    else
      match ← catOf w, A, B with
      | .pair, .two a0 a1, .two b0 b1 => writeTwo dst (← pairBin op (a0, a1) (b0, b1))
      | .narrow, .one x _, .one y _ =>
        let .one d _ ← repOf dst | lfail "bin: dst shape"
        narrowBin d op w x y
      | .native, .one x _, .one y _ =>
        let .one d _ ← repOf dst | lfail "bin: dst shape"
        nativeBin d op w x y
      | _, _, _ => lfail s!"{op.mnemonic}: operand shapes"
  | .not dst w a =>
    match ← catOf w, ← rd a, ← repOf dst with
    | .narrow, .one x _, .one d _ => emitL (.bin d .xor .w32 x (imm .w32 w.mask))
    | .native, .one x _, .one d _ => emitL (.not d w x)
    | .pair, .two x0 x1, .two d0 d1 =>
      emitL (.not d0 c.limb x0)
      emitL (.not d1 c.limb x1)
    | _, _, _ => lfail "not: shapes"
  | .zext dst _ _ a =>
    match ← repOf dst, ← rd a with
    | .two lo hi, .two x0 x1 =>
      emitL (.mov lo x0)
      emitL (.mov hi x1)
    | .two lo hi, .one x p =>
      emitL (.mov lo (← zextL p c.limb x))
      emitL (.mov hi (imm c.limb 0))
    | .one d p', .one x p =>
      if p == p' then emitL (.mov d x)
      else if p.bits < p'.bits then emitL (.zext d p p' x)
      else lfail "zext: physical widths"
    | _, _ => lfail "zext: shapes"
  | .trunc dst f t a =>
    match ← repOf dst, ← rd a with
    | .two lo hi, .two x0 x1 =>
      emitL (.mov lo x0)
      emitL (.mov hi x1)
    | .one d p', A =>
      let (x, p) ← match A with
        | .two x0 _ => pure (x0, c.limb)
        | .one x p => pure (x, p)
        | .ptr _ | .vec .. => lfail "trunc of a pointer or vector"
      let needMask := t.bits < p'.bits && t.bits < f.bits
      if p.bits > p'.bits then
        if needMask then
          let y ← truncL p p' x
          emitL (.bin d .and p' y (imm p' t.mask))
        else emitL (.trunc d p p' x)
      else if p == p' then
        if needMask then emitL (.bin d .and p' x (imm p' t.mask))
        else emitL (.mov d x)
      else lfail "trunc: physical widths"
    | _, _ => lfail "trunc: shapes"
  | .sext dst f t a =>
    -- `desugarSigned` leaves only native widths
    match ← repOf dst, ← rd a with
    | .one d p', .one x p =>
      if p == f && p' == t then emitL (.sext d f t x) else lfail s!"sext from {f} to {t}"
    | _, _ => lfail "sext: shapes"
  | .select dst ty cnd a b =>
    let cv ← cond cnd
    match ← repOf dst, ← rd a, ← rd b with
    | .one d p, .one x _, .one y _ => emitL (.select d (.bv p) cv x y)
    | .ptr d, .ptr x, .ptr y => emitL (.select d .ptr cv x y)
    | .vec d t, .vec x _, .vec y _ => emitL (.select d t cv x y)
    | .two d0 d1, .two x0 x1, .two y0 y1 =>
      emitL (.select d0 (.bv c.limb) cv x0 y0)
      emitL (.select d1 (.bv c.limb) cv x1 y1)
    | _, _, _ => lfail s!"select ({ty}): shapes"
  | .mov dst src =>
    match ← repOf dst, ← rd src with
    | .one d _, .one x _ => emitL (.mov d x)
    | .ptr d, .ptr x => emitL (.mov d x)
    | .vec d _, .vec x _ => emitL (.mov d x)
    | .two d0 d1, .two x0 x1 =>
      emitL (.mov d0 x0)
      emitL (.mov d1 x1)
    | _, _ => lfail "mov: shapes"
  | .alloca dst size al =>
    let .ptr d ← repOf dst | lfail "alloca: dst"
    emitL (.alloca d size al)
  | .dataAddr dst seg =>
    let .ptr d ← repOf dst | lfail "dataAddr: dst"
    emitL (.dataAddr d seg)
  | .addr dst a =>
    let .ptr d ← repOf dst | lfail "addr: dst"
    emitL (.addr d (← legAddr a))
  | .load dst w a =>
    let a' ← legAddr a
    match ← repOf dst with
    | .one d p =>
      if w.bits ≤ p.bits then emitL (.load d w a') else lfail "load: dst too narrow"
    | .two lo hi =>
      if w == c.wide then
        emitL (.load lo c.limb a')
        emitL (.load hi c.limb { a' with offset := a'.offset + c.limb.bytes })
      else if w.bits ≤ c.limb.bits then
        emitL (.load lo w a')
        emitL (.mov hi (imm c.limb 0))
      else lfail "load: width"
    | .ptr d => if w == .w64 then emitL (.load d w a') else lfail "load into a pointer"
    | .vec .. => lfail "load into a vector"
  | .store w a v =>
    let a' ← legAddr a
    match ← rd v with
    | .one x _ => emitL (.store w a' x)
    | .two x0 x1 =>
      if w == c.wide then
        emitL (.store c.limb a' x0)
        emitL (.store c.limb { a' with offset := a'.offset + c.limb.bytes } x1)
      else emitL (.store w a' x0)
    | .ptr x => if w == .w64 then emitL (.store w a' x) else lfail "store of a pointer"
    | .vec .. => lfail "store of a vector"
  | .memcpy d s n => emitL (.memcpy (← legAddr d) (← legAddr s) n)
  | .memset d b n => emitL (.memset (← legAddr d) b n)
  | .prim [d] (.ct .ctBool) [a] =>
    -- the value barrier (v1 §9.5): the wasm C dialect keeps it (clang accepts the empty
    -- `asm` for wasm32); for the reference emitter it is the zero extension it means
    let cv ← cond a
    match ← repOf d with
    | .one d' w =>
      if c.keepMulhi then emitL (.prim [d'] (.ct .ctBool) [cv])
      else emitL (.zext d' c.boolW w cv)
    | .two .. =>
      -- w32: a 64-bit result (the second pass meets the barrier the wasm pass kept)
      writeBool d cv
    | _ => lfail "ctBool: result is not a single value"
  | .prim ds (.float fp) args =>
    -- a float primitive (SPEC-v3 §5.7): kept by the LLVM route (`keepVec`, the C printer
    -- casts the widened operands) and by `w32` (`keepFloat`), where an `F64` (and a 64-bit
    -- integer operand) is its `(lo, hi)` limbs, in order, and the JS printer calls the
    -- runtime's float helpers on them. The reference emitter has no floats.
    unless c.keepVec || c.keepFloat do lfail (notInReference s!"primitive `{(Prim.float fp).name}`")
    let args' ← args.mapM fun a => do
      match ← rd a with
      | .one x _ => pure [x]
      | .two x0 x1 => if c.keepFloat then pure [x0, x1] else lfail s!"primitive `{(Prim.float fp).name}`: operand shape"
      | _ => lfail s!"primitive `{(Prim.float fp).name}`: operand shape"
    let ds' ← ds.mapM fun d => do
      match ← repOf d with
      | .one i _ => pure [i]
      | .two i0 i1 => if c.keepFloat then pure [i0, i1] else lfail s!"primitive `{(Prim.float fp).name}`: result shape"
      | _ => lfail s!"primitive `{(Prim.float fp).name}`: result shape"
    emitL (.prim ds'.flatten (.float fp) args'.flatten)
  | .prim ds p args =>
    -- a primitive without an `expand?` rewrite: the vector primitives, which only the LLVM
    -- route keeps. Its scalar operands are in their widened form (the C printer casts them)
    unless c.keepVec do lfail (notInReference s!"primitive `{p.name}`")
    let args' ← args.mapM fun a => do
      match ← rd a with
      | .one x _ | .vec x _ => pure x
      | _ => lfail s!"primitive `{p.name}`: operand shape"
    let ds' ← ds.mapM fun d => do
      match ← repOf d with
      | .one i _ | .vec i _ => pure i
      | _ => lfail s!"primitive `{p.name}`: result shape"
    emitL (.prim ds' p args')
  | .vload d lane n a =>
    let .vec d' _ ← repOf d | lfail (notInReference "Vec")
    emitL (.vload d' lane n (← legAddr a))
  | .vstore lane n a v =>
    let .vec x _ ← rd v | lfail (notInReference "Vec")
    emitL (.vstore lane n (← legAddr a) x)
  | .assume cnd origin => emitL (.assume (← cond cnd) origin)
  | .par callee ctx count =>
    let .ptr cx ← rd ctx | lfail "par: context is not a pointer"
    if c.target == .w32 then
      -- the JS target runs a `par for` sequentially: its body over the whole range
      let n ← rd count
      emitL (.call .direct [] callee (cx :: imm c.limb 0 :: imm c.limb 0 :: n.flat))
    else
      let (n, _) ← rdOne count
      emitL (.par callee cx n)
  | .copyBytes d s n =>
    let n' ← countOf n
    emitL (.copyBytes (← legAddr d) (← legAddr s) n')
  | .fillBytes d b n =>
    let (b', _) ← rdOne b
    let n' ← countOf n
    emitL (.fillBytes (← legAddr d) b' n')
  | .call kind dsts callee args =>
    let args' ← args.mapM fun a => do pure (← rd a).flat
    let dsts' ← dsts.mapM fun d => do pure (← repOf d).flat
    emitL (.call kind dsts'.flatten callee args'.flatten)
  | .halloc dst n al =>
    let .ptr d ← repOf dst | lfail "halloc: dst"
    match ← rd n with
    | .two lo hi =>
      -- w32: a size of 2^32 or more becomes 2^32 - 1, which exceeds every heap limit the
      -- target accepts (`legalize .w32`), so it traps `out of memory` exactly as before
      let big ← bn .ne c.limb hi (imm c.limb 0)
      let sz ← selL (.bv c.limb) big (imm c.limb c.limb.mask) lo
      emitL (.halloc d sz al)
    | _ =>
      let (n', _) ← rdOne n
      emitL (.halloc d n' al)
  | .hfree p =>
    let .ptr x ← rd p | lfail "hfree: operand is not a pointer"
    emitL (.hfree x)
  | .arenaEnter dst =>
    let .one d _ ← repOf dst | lfail "arenaEnter: dst"
    emitL (.arenaEnter d)
  | .arenaExit a =>
    let (a', _) ← rdOne a
    emitL (.arenaExit a')
  | .hrealloc dst p n =>
    let .ptr d ← repOf dst | lfail "hrealloc: dst"
    let p' ← match p with
      | some p => do
        let .ptr x ← rd p | lfail "hrealloc: operand is not a pointer"
        pure (some x)
      | none => pure none
    match ← rd n with
    | .two lo hi =>
      -- as `halloc`: a size of 2^32 or more traps `out of memory` exactly as before
      let big ← bn .ne c.limb hi (imm c.limb 0)
      let sz ← selL (.bv c.limb) big (imm c.limb c.limb.mask) lo
      emitL (.hrealloc d p' sz)
    | _ =>
      let (n', _) ← rdOne n
      emitL (.hrealloc d p' n')
  | .trap r k => emitL (.trap r k)
  | .block l body =>
    let (_, b) ← collectL (legInsts body)
    emitL (.block l b)
  | .loop l body =>
    let (_, b) ← collectL (legInsts body)
    emitL (.loop l b)
  | .ite cnd t e =>
    let cv ← cond cnd
    let (_, t') ← collectL (legInsts t)
    let (_, e') ← collectL (legInsts e)
    emitL (.ite cv t' e')
  | .switch s w as d =>
    -- a narrow value is held exactly in its `bv 32` local, so the keys stay; a switch at the
    -- split width was expanded into `ite`s before the rewrite (`legalizeWith`)
    match ← rd s with
    | .one x w' =>
      let as' ← legArms as
      let (_, d') ← collectL (legInsts d)
      emitL (.switch x w' as' d')
    | _ => lfail s!"switch at {w}, a split width"
  | .br l => emitL (.br l)
  | .brIf cnd l =>
    let cv ← cond cnd
    emitL (.brIf cv l)
  | .ret vs =>
    let vs' ← vs.mapM fun v => do pure (← rd v).flat
    emitL (.ret vs'.flatten)

/-- Rewrite the arms of a switch, in order: same keys, each body collected. -/
def legArms : List (List Nat × List Inst) → LM (List (List Nat × List Inst))
  | [] => pure []
  | (ks, b) :: rest => do
    let (_, b') ← collectL (legInsts b)
    let rest' ← legArms rest
    pure ((ks, b') :: rest')

/-- Rewrite a list of instructions, in order (`List.forM legInst`). -/
def legInsts : List Inst → LM Unit
  | [] => pure ()
  | i :: is => do legInst i; legInsts is

end

def legFunc (f : Func) : LM Func := do
  let c ← read
  modify fun s => { s with next := f.nextLocalId }
  -- representation of every original local (the lo limb keeps the original id)
  for l in f.locals do
    let push (ty : VTy) (name : String) : LM Unit :=
      modify fun s => { s with locals := s.locals.push { l with ty, name } }
    match l.ty with
    | .ptr =>
      unless c.target.supports .ptr do lfail "pointers (aggregates, borrows) are not supported"
      push .ptr l.name
      modify fun s => { s with reps := s.reps.insert l.id (.ptr l.id) }
    | .bv w =>
      match ← catOf w with
      | .narrow =>
        push (.bv .w32) l.name
        modify fun s => { s with reps := s.reps.insert l.id (.one l.id .w32) }
      | .native =>
        push (.bv w) l.name
        modify fun s => { s with reps := s.reps.insert l.id (.one l.id w) }
      | .pair =>
        push (.bv c.limb) (l.name ++ "_lo")
        let hi ← freshL (.bv c.limb) (l.name ++ "_hi") l.mutable
        modify fun s => { s with reps := s.reps.insert l.id (.two l.id hi) }
    | .vec .. =>
      unless c.keepVec do lfail (notInReference "Vec")
      push l.ty l.name
      modify fun s => { s with reps := s.reps.insert l.id (.vec l.id l.ty) }
  let params ← f.params.mapM fun p => do pure (← repOf p).flat
  let results ← f.results.mapM flatTy
  let (_, body) ← collectL (legInsts f.body)
  pure { f with params := params.flatten, results := results.flatten,
                locals := (← get).locals.toList, body }

/-- `(q, r) = (a / b, a % b)` on pairs, as a Flow function with params `alo ahi blo bhi` and
results `qlo qhi rlo rhi`. Restoring division: 2L iterations of shift-in-one-bit, compare,
subtract (the bit shifted out of `r` counts: `r' = 2r + bit < 2b`, so the subtraction is
exact mod `2^(2L)`). Fast path when both high limbs are 0 and `blo ≠ 0`. -/
def divHelper (c : Cfg) : Except String Func := do
  let act : LM (List LocalId) := do
    let L := c.limb
    let Lb := L.bits
    let a0 ← freshL (.bv L) "alo"
    let a1 ← freshL (.bv L) "ahi"
    let b0 ← freshL (.bv L) "blo"
    let b1 ← freshL (.bv L) "bhi"
    let (A0, A1, B0, B1) := ((.local a0 : Operand), (.local a1 : Operand),
                             (.local b0 : Operand), (.local b1 : Operand))
    let o ← bn .or L A1 B1
    let z ← bn .eq L o (imm L 0)
    let nz ← bn .ne L B0 (imm L 0)
    let fast ← band z nz
    let (_, fb) ← collectL do
      let q ← bn .udiv L A0 B0
      let r ← bn .urem L A0 B0
      emitL (.ret [q, imm L 0, r, imm L 0])
    emitL (.ite fast fb [])
    let x0 ← slotL "x_lo"
    let x1 ← slotL "x_hi"
    let q0 ← slotL "q_lo"
    let q1 ← slotL "q_hi"
    let r0 ← slotL "r_lo"
    let r1 ← slotL "r_hi"
    let i ← slotL "i"
    emitL (.mov x0 A0)
    emitL (.mov x1 A1)
    for s in [q0, q1, r0, r1, i] do emitL (.mov s (imm L 0))
    let top := imm L (Lb - 1)
    let one := imm L 1
    let (X0, X1, Q0, Q1, R0, R1, I) := ((.local x0 : Operand), (.local x1 : Operand),
      (.local q0 : Operand), (.local q1 : Operand), (.local r0 : Operand),
      (.local r1 : Operand), (.local i : Operand))
    let (_, body) ← collectL do
      let d ← bn .uge L I (imm L (2 * Lb))
      emitL (.brIf d "div_end")
      let carry ← bn .lshr L R1 top
      let t1 ← bn .shl L R1 one
      let t2 ← bn .lshr L R0 top
      emitL (.bin r1 .or L t1 t2)
      let t3 ← bn .shl L R0 one
      let t4 ← bn .lshr L X1 top
      emitL (.bin r0 .or L t3 t4)
      let t5 ← bn .shl L X1 one
      let t6 ← bn .lshr L X0 top
      emitL (.bin x1 .or L t5 t6)
      emitL (.bin x0 .shl L X0 one)
      let t7 ← bn .shl L Q1 one
      let t8 ← bn .lshr L Q0 top
      emitL (.bin q1 .or L t7 t8)
      emitL (.bin q0 .shl L Q0 one)
      let cz ← bn .ne L carry (imm L 0)
      let ge ← pairCmp .uge (R0, R1) (B0, B1)
      let g ← bor cz ge
      let (_, sb) ← collectL do
        let (s0, s1) ← pairSub (R0, R1) (B0, B1)
        emitL (.mov r0 s0)
        emitL (.mov r1 s1)
        emitL (.bin q0 .or L Q0 one)
      emitL (.ite g sb [])
      emitL (.bin i .add L I one)
      emitL (.br "div_loop")
    emitL (.block "div_end" [.loop "div_loop" body])
    emitL (.ret [Q0, Q1, R0, R1])
    pure [a0, a1, b0, b1]
  let (ps, st) ← ((act.run { c with fname := divName c }).run {})
  pure { name := divName c, params := ps, results := List.replicate 4 (.bv c.limb),
         locals := st.locals.toList, body := st.code.toList }

def legImport (c : Cfg) (i : Import) : Except String Import := do
  let act : LM Import := do
    pure { i with params := (← i.params.mapM flatTy).flatten,
                  results := (← i.results.mapM flatTy).flatten }
  let (r, _) ← (act.run { c with fname := s!"import {i.name}" }).run {}
  pure r

/-- Does a CUDA target keep this `ScalarPrim` natively instead of expanding it? -/
private def keepNativePrim : Prim → Bool
  | .scalar (.addCarry w) | .scalar (.subBorrow w)
  | .scalar (.clz w) | .scalar (.ctz w) | .scalar (.byteSwap w) => w == .w32 || w == .w64
  | .scalar (.select (.bv w)) => w == .w32 || w == .w64
  | _ => false

/-- Repeated squaring expands to the scalar square inside a public-count loop.
Keep the working limbs distinct from the destinations and the modulus operand. -/
private def expandPMSqrN (ds : List LocalId) (args : List Operand) (fresh : LocalId) :
    Option (List Local × List Inst) := do
  let [d0, d1, d2, d3] := ds | none
  let [a0, a1, a2, a3, c, count] := args | none
  let words := (List.range 4).map (fresh + ·)
  let remaining := fresh + 4
  let done := fresh + 5
  let work := words.map Operand.local
  let sq ← LimbPrim.expand? .sqrModPM256 words (work ++ [c]) (fresh + 6)
  let slots := (words ++ [remaining]).map fun id => { id, name := "pm", ty := .bv .w64, mutable := true : Local }
  let test : Local := { id := done, name := "pmDone", ty := .bv .w1 }
  let exit := s!"lg_pm_exit_{fresh}"
  let loop := s!"lg_pm_loop_{fresh}"
  let body := [.bin done .eq .w64 (.local remaining) (.imm .w64 0), .brIf (.local done) exit] ++
    sq.insts.map xinst ++ [.bin remaining .sub .w64 (.local remaining) (.imm .w64 1), .br loop]
  return (slots ++ [test] ++ sq.locals,
    (words.zip [a0, a1, a2, a3]).map (fun (w, a) => .mov w a) ++ [.mov remaining count,
      .block exit [.loop loop body]] ++ (([d0, d1, d2, d3].zip work).map fun (d, w) => .mov d w))

/-- Replace every primitive that has an `expand?` rewrite by that rewrite (plain scalar
Flow). Both wasm routes do this before the limb rewrite, so a scalar primitive needs no
wasm-specific code: wasm has no carry flag, and LLVM compiles the expansion of `addCarry` as
it would the builtin. A primitive without a rewrite is left in place. -/
def expandPrims (f : Func) (keepNative := false) (limbsOnly := false) : Func :=
  let (body, locals) := go f.body (f.locals.toArray, f.nextLocalId) #[]
  { f with body := body.toList, locals := locals.1.toList }
where
  /-- Rewrite `is` after the instructions `out` already emitted; `st` holds the locals and
  the next free id. -/
  go : List Inst → Array Local × Nat → Array Inst → Array Inst × (Array Local × Nat)
    | [], st, out => (out, st)
    | i :: is, st, out =>
      match i with
      | .prim ds (.scalar (.limb .sqrNModPM256)) args =>
        match expandPMSqrN ds args st.2 with
        | some (locals, code) => go is (st.1 ++ locals.toArray, st.2 + locals.length) (out ++ code.toArray)
        | none => go is st (out.push i)
      | .prim ds p args =>
        if (keepNative && keepNativePrim p) || (limbsOnly && !(p matches .scalar (.limb _))) then
          go is st (out.push i)
        else match p.expand? ds args st.2 with
        | some x =>
          go is (st.1 ++ x.locals.toArray, st.2 + x.locals.length)
            (out ++ (x.insts.map xinst).toArray)
        | none => go is st (out.push i)
      | .block l b =>
        let (b', st') := go b st #[]
        go is st' (out.push (.block l b'.toList))
      | .loop l b =>
        let (b', st') := go b st #[]
        go is st' (out.push (.loop l b'.toList))
      | .ite c t e =>
        let (t', st') := go t st #[]
        let (e', st'') := go e st' #[]
        go is st'' (out.push (.ite c t'.toList e'.toList))
      | .switch c w as d =>
        let (as', st') := goArms as st #[]
        let (d', st'') := go d st' #[]
        go is st'' (out.push (.switch c w as'.toList d'.toList))
      | _ => go is st (out.push i)
  /-- `go` on each arm of a switch, in order. -/
  goArms : List (List Nat × List Inst) → Array Local × Nat → Array (List Nat × List Inst) →
      Array (List Nat × List Inst) × (Array Local × Nat)
    | [], st, acc => (acc, st)
    | (ks, b) :: rest, st, acc =>
      let (b', st') := go b st #[]
      goArms rest st' (acc.push (ks, b'.toList))

/-! ## Signed ops on targets without them (SPEC-v2 §2.4)

`desugarSigned native f` rewrites every signed op whose width the target has no instruction
for (`native` says which `(op, w)` it has) into unsigned Flow ops, before the limb rewrite,
so pairs and widened narrow values need no signed code of their own:

* `slt a b` = `ult (a ^ MIN) (b ^ MIN)` (and `sle sgt sge` alike);
* `ashr a k` = `lshr (a ^ m) k ^ m` with `m = 0 - (a >> (w-1))` (all ones iff `a < 0`);
* `sdiv`/`srem` on magnitudes `|x| = (x ^ s) - s`, `s = 0 - (x >> (w-1))`: `q = |a| / |b|`
  negated iff the signs differ, `r = |a| % |b|` negated iff `a < 0` (under the Flow
  precondition `b ≠ 0`, not `MIN / -1`);
* `mulhiS a b` = `mulhiU a b - (a < 0 ? b : 0) - (b < 0 ? a : 0)` (always: no target keeps it);
* `sext_f→t a` = `(zext a ^ 2^(f-1)) - 2^(f-1)` at width `t`.

Each identity is checked by `bv_decide` in `Clever/Tests/SignedProofs.lean`. -/

structure DSt where
  locals : Array Local
  next   : Nat

abbrev DM := StateM DSt

def dFresh (ty : VTy) : DM LocalId := do
  let s ← get
  set { s with locals := s.locals.push { id := s.next, name := "sg", ty }, next := s.next + 1 }
  pure s.next

def desugarSigned (native : BinOp → W → Bool) (nativeSext : W → W → Bool) (f : Func) :
    Func :=
  let (body, st) := (go f.body #[]).run { locals := f.locals.toArray, next := f.nextLocalId }
  { f with body, locals := st.locals.toList }
where
  /-- Rewrite `is` after the instructions `out` already emitted. -/
  go : List Inst → Array Inst → DM (List Inst)
    | [], out => pure out.toList
    | i :: is, out =>
      match i with
      | .bin d op w a b => do
        if op.isSigned && !(native op w && op != .mulhiS) then
          go is (out ++ (← binOp d op w a b).toArray)
        else go is (out.push i)
      | .sext d f t a => do
        if nativeSext f t then go is (out.push i)
        else
          let z ← dFresh (.bv t)
          let x ← dFresh (.bv t)
          let m : Operand := .imm t f.minBits
          go is (out.push (if f == t then .mov z a else .zext z f t a)
            |>.push (.bin x .xor t (.local z) m) |>.push (.bin d .sub t (.local x) m))
      | .block l b => do go is (out.push (.block l (← go b #[])))
      | .loop l b => do go is (out.push (.loop l (← go b #[])))
      | .ite c t e => do
        let t' ← go t #[]
        let e' ← go e #[]
        go is (out.push (.ite c t' e'))
      | .switch c w as d => do
        let as' ← goArms as
        let d' ← go d #[]
        go is (out.push (.switch c w as' d'))
      | _ => go is (out.push i)
  /-- `go` on each arm of a switch, in order. -/
  goArms : List (List Nat × List Inst) → DM (List (List Nat × List Inst))
    | [] => pure []
    | (ks, b) :: rest => do
      let b' ← go b #[]
      pure ((ks, b') :: (← goArms rest))
  /-- `0 - (x >> (w-1))`: all ones iff `x` is negative. -/
  signMask (w : W) (x : Operand) : DM (LocalId × List Inst) := do
    let s ← dFresh (.bv w)
    let m ← dFresh (.bv w)
    pure (m, [.bin s .lshr w x (.imm w (w.bits - 1)), .bin m .sub w (.imm w 0) (.local s)])
  /-- `(x ^ s) - s` for a mask `s` (negate iff `s` is all ones). -/
  condNeg (d : LocalId) (w : W) (x : Operand) (s : LocalId) : DM (List Inst) := do
    let t ← dFresh (.bv w)
    pure [.bin t .xor w x (.local s), .bin d .sub w (.local t) (.local s)]
  binOp (d : LocalId) (op : BinOp) (w : W) (a b : Operand) : DM (List Inst) := do
    let mn : Operand := .imm w w.minBits
    match op with
    | .slt | .sle | .sgt | .sge =>
      let x ← dFresh (.bv w)
      let y ← dFresh (.bv w)
      let u : BinOp := match op with
        | .slt => .ult | .sle => .ule | .sgt => .ugt | _ => .uge
      pure [.bin x .xor w a mn, .bin y .xor w b mn, .bin d u w (.local x) (.local y)]
    | .ashr =>
      let (m, c1) ← signMask w a
      let t ← dFresh (.bv w)
      let u ← dFresh (.bv w)
      pure (c1 ++ [.bin t .xor w a (.local m), .bin u .lshr w (.local t) b,
        .bin d .xor w (.local u) (.local m)])
    | .sdiv | .srem =>
      let (sa, c1) ← signMask w a
      let (sb, c2) ← signMask w b
      let ma ← dFresh (.bv w)
      let mb ← dFresh (.bv w)
      let c3 ← condNeg ma w a sa
      let c4 ← condNeg mb w b sb
      let r ← dFresh (.bv w)
      if op == .sdiv then
        let sq ← dFresh (.bv w)
        let c5 ← condNeg d w (.local r) sq
        pure (c1 ++ c2 ++ c3 ++ c4 ++ [.bin r .udiv w (.local ma) (.local mb),
          .bin sq .xor w (.local sa) (.local sb)] ++ c5)
      else
        let c5 ← condNeg d w (.local r) sa
        pure (c1 ++ c2 ++ c3 ++ c4 ++ [.bin r .urem w (.local ma) (.local mb)] ++ c5)
    | .mulhiS =>
      let h ← dFresh (.bv w)
      let (sa, c1) ← signMask w a
      let (sb, c2) ← signMask w b
      let t1 ← dFresh (.bv w)
      let t2 ← dFresh (.bv w)
      let h1 ← dFresh (.bv w)
      pure ([.bin h .mulhiU w a b] ++ c1 ++ c2 ++ [.bin t1 .and w (.local sa) b,
        .bin t2 .and w (.local sb) a, .bin h1 .sub w (.local h) (.local t1),
        .bin d .sub w (.local h1) (.local t2)])
    | _ => pure [.bin d op w a b]

/-- The signed ops each target has: wasm `i32`/`i64` `div_s rem_s shr_s lt_s ..` and
`i64.extend_i32_s`; wgsl `i32` only; CUDA also has native `mulhiS` (`__mulhi`/`__mul64hi`). -/
def signedNative (c : Cfg) (op : BinOp) (w : W) : Bool :=
  (op != .mulhiS || c.keepScalarPrim) && (w == .w32 || (c.target == .wasm && w == .w64))

def sextNative (c : Cfg) (f t : W) : Bool := c.target == .wasm && f == .w32 && t == .w64

def legalizeWith (c : Cfg) (m : Module) : Except String Module := do
  -- a switch at the split width becomes the `ite` chain it stands for (its values are pairs)
  let m := { m with funcs := m.funcs.map (fun f =>
    desugarSigned (signedNative c) (sextNative c)
      (Unswitch.unswitchFunc (expandPrims f c.keepScalarPrim) (· != c.wide))) }
  let mut fs : Array Func := #[]
  let mut needDiv := false
  for f in m.funcs do
    let (f', st) ← ((legFunc f).run { c with fname := f.name }).run {}
    needDiv := needDiv || st.needDiv
    fs := fs.push f'
  if needDiv then
    if (m.findFunc? (divName c)).isSome then
      throw s!"Legalize ({c.target}): function name {divName c} is reserved"
    fs := fs.push (← divHelper c)
  let imports ← m.imports.mapM (legImport c)
  pure { m with funcs := fs.toList, imports, target := some c.target }

/-- `mulhiU` must not occur at 128 bits in any module. -/
partial def checkMulhi (m : Module) : Except String Unit := do
  for f in m.funcs do go f.name f.body
where
  go (fn : String) (is : List Inst) : Except String Unit :=
    is.forM fun i => match i with
      | .bin _ op w _ _ =>
        if op.validAt w then pure () else throw s!"Legalize: in `{fn}`: {op.mnemonic} at {w}"
      | .block _ b | .loop _ b => go fn b
      | .ite _ t e => do go fn t; go fn e
      | .switch _ _ as d => do as.forM (go fn ·.2); go fn d
      | _ => pure ()

/-- What a value the host hands over needs before the code may rely on its narrow type. -/
inductive HostFix where
  /-- A `Bool` (`bv 1` widened to `bv 32`): trap `boundary` unless it is 0 or 1. -/
  | bool
  /-- A `bv 8` or `bv 16` widened to `bv 32`: keep the low bits (`and` with this mask). A host
  may pass `-1` for an `I8`; the widened form is zero-extended. -/
  | mask (m : Nat)

/-- The check a host value of type `t` needs on a target that widens narrow integers. -/
def HostFix.of : VTy → Option HostFix
  | .bv .w1 => some .bool
  | .bv .w8 => some (.mask W.w8.mask)
  | .bv .w16 => some (.mask W.w16.mask)
  | _ => none

/-- How many values one `bv` or `ptr` of type `t` became on target `tgt` (`flatTy`: pairs of
limbs, split again on `w32`). Vectors that are left at this point stay one value. -/
def flatCount (tgt : Target) : VTy → Nat
  | .bv .w128 => if tgt == .w32 then 4 else 2
  | .bv .w64 => if tgt == .w32 then 2 else 1
  | _ => 1

/-- The positions among the legalized results of `i` that need a check, with the check. -/
def importFixes (tgt : Target) (i : Import) : Array (Nat × HostFix) :=
  (i.results.foldl (fun (k, out) t =>
    (k + flatCount tgt t, match HostFix.of t with
      | some h => out.push (k, h)
      | none => out)) ((0, #[]) : Nat × Array (Nat × HostFix))).2

/-- The locals and trap sites added so far while host values are checked. -/
private structure HostSt where
  next   : LocalId
  locals : Array Local := #[]
  sites  : Array Site

/-- A new `bv 32` temp. -/
private def HostSt.temp (s : HostSt) (name : String) : LocalId × HostSt :=
  (s.next, { s with next := s.next + 1,
                    locals := s.locals.push { id := s.next, name, ty := .bv .w32 } })

/-- Trap `boundary` (at a new site described by `text`) unless `x` is 0 or 1. -/
private def HostSt.checkBool (s : HostSt) (x : LocalId) (name text : String) :
    List Inst × HostSt :=
  let (bad, s) := s.temp name
  let k := s.sites.size
  ([.bin bad .ugt .w32 (.local x) (.imm .w32 1), .ite (.local bad) [.trap .boundary k] []],
   { s with sites := s.sites.push { reason := .boundary, text } })

/-- Collect locals directly checked as `Bool` (`ugt x 1` followed by `trap .boundary`, allowing
`mov` copies between the comparison and the branch) so widening `bv 8` extern results for
`boolResultBytes` does not mask away high bits before the `> 1` trap, even before post-legalize
copy propagation removes the `mov` or after `$checked` wrappers are inlined into callers. -/
private partial def collectBoolChecked (is : List Inst) : Std.HashSet LocalId := Id.run do
  let mut s : Std.HashSet LocalId := {}
  let mut ugts : Std.HashMap LocalId LocalId := {}
  for inst in is do
    match inst with
    | .bin bad .ugt .w32 (.local x) (.imm .w32 1) =>
      ugts := ugts.insert bad x
    | .mov dst (.local src) =>
      if let some x := ugts.get? src then
        ugts := ugts.insert dst x
      else
        ugts := ugts.erase dst
    | .ite (.local bad') [.trap .boundary _] [] =>
      if let some x := ugts.get? bad' then
        s := s.insert x
    | .ite _ t e =>
      s := (collectBoolChecked t).fold (·.insert ·) ((collectBoolChecked e).fold (·.insert ·) s)
    | .block _ b | .loop _ b =>
      s := (collectBoolChecked b).fold (·.insert ·) s
    | .switch _ _ as d =>
      for (_, b) in as do s := (collectBoolChecked b).fold (·.insert ·) s
      s := (collectBoolChecked d).fold (·.insert ·) s
    | _ => pure ()
  return s

/-- Check and mask the narrow results of every call of an `extern` import (`fixes`: the
positions by import): a masked result is written to a new temp first. -/
private partial def rwExtResults (fixes : Std.HashMap String (Array (Nat × HostFix)))
    (boolChecked : Std.HashSet LocalId) (is : List Inst) : StateM HostSt (List Inst) := do
  let mut out : Array Inst := #[]
  for i in is do
    match i with
    | .call .extern ds callee args =>
      match fixes.get? callee with
      | none => out := out.push i
      | some fs =>
        let mut ds := ds.toArray
        let mut post : List Inst := []
        for (k, h) in fs do
          let some d := ds[k]? | continue
          match h with
          | .bool =>
            let (c, s) := (← get).checkBool d "bad_ext_bool" s!"result of extern `{callee}`"
            set s
            post := post ++ c
          | .mask m =>
            if m == W.w8.mask && boolChecked.contains d then
              continue
            let (raw, s) := (← get).temp "ext_raw"
            set s
            ds := ds.set! k raw
            post := post ++ [.bin d .and .w32 (.local raw) (.imm .w32 m)]
        out := (out.push (.call .extern ds.toList callee args)) ++ post.toArray
    | .ite c t e => out := out.push (.ite c (← rwExtResults fixes boolChecked t) (← rwExtResults fixes boolChecked e))
    | .block l b => out := out.push (.block l (← rwExtResults fixes boolChecked b))
    | .loop l b => out := out.push (.loop l (← rwExtResults fixes boolChecked b))
    | .switch c w as d =>
      let as ← as.mapM fun (ks, b) => do pure (ks, ← rwExtResults fixes boolChecked b)
      out := out.push (.switch c w as (← rwExtResults fixes boolChecked d))
    | _ => out := out.push i
  return out.toList

/-- Make the narrow values the host hands over valid: the parameters of exported functions at
entry, and the results of `extern` imports after each call, whatever their number (SPEC-v3
§1.2, §1.5; issue #77). Legalization widens `bv 1/8/16` to `bv 32` and everything after it
relies on the value being below `2^1/2^8/2^16` (a `U8` index into 256 elements has no bounds
check), but a wasm or JS host passes any 32 bits.

* a `Bool` other than `0` or `1` traps `boundary`. With `skipSecret` (wasm targets) the
  parameters in `f.secretParams` are skipped, so that constant-time `Secret<Bool>` exports keep
  zero secret-dependent branches (SPEC-v1 §9), while public `Bool` parameters of functions
  that also take another `Secret` parameter are still checked (issue #78);
* a `bv 8` or `bv 16` keeps its low bits: one `and`, no branch, so secret values get it too.

`orig` is the module before legalization, `leg` after it (`leg.target`). -/
def checkExportBools (orig leg : Module) (skipSecret : Bool := false) : Except String Module := do
  let tgt := leg.target.getD .wasm
  let mut byName : Std.HashMap String (List (LocalId × String × HostFix)) := {}
  for f in orig.funcs do
    if f.export_.isSome then
      let tys : Std.HashMap LocalId Local := f.locals.foldl (fun m l => m.insertIfNew l.id l) {}
      let ps := f.params.filterMap fun id => do
        let l ← tys.get? id
        let h ← HostFix.of l.ty
        if h matches .bool then guard !(skipSecret && f.secretParams.contains id)
        pure (id, l.name, h)
      if !ps.isEmpty then byName := byName.insert f.name ps
  let mut fixes : Std.HashMap String (Array (Nat × HostFix)) := {}
  for i in orig.imports do
    let fs := importFixes tgt i
    if fs.isEmpty then continue
    if let some i' := leg.findImport? i.name then
      unless (i.results.map (flatCount tgt)).sum == i'.results.length do
        throw s!"Legalize ({tgt}): internal error: the results of import {i.name} do not line up"
    fixes := fixes.insert i.name fs
  if byName.isEmpty && fixes.isEmpty then return leg
  let mut sites := leg.sites
  let mut fs : Array Func := #[]
  for f in leg.funcs do
    let mut st : HostSt := { next := f.nextLocalId, sites }
    let mut entry : Array Inst := #[]
    -- a masked parameter keeps its name in the body as a temp; the host's value arrives in a
    -- new parameter
    let mut raws : Std.HashMap LocalId LocalId := {}
    for (p, name, h) in byName[f.name]?.getD [] do
      unless f.params.contains p do continue
      match h with
      | .bool =>
        let (c, st') := st.checkBool p "bad_bool" s!"parameter {name} from the host"
        st := st'
        entry := entry ++ c.toArray
      | .mask m =>
        let (raw, st') := st.temp name
        st := st'
        raws := raws.insert p raw
        entry := entry.push (.bin p .and .w32 (.local raw) (.imm .w32 m))
    let boolChecked := collectBoolChecked f.body
    let (body, st') := if fixes.isEmpty then (f.body, st) else (rwExtResults fixes boolChecked f.body).run st
    sites := st'.sites
    let host (x : LocalId) : LocalId := raws.getD x x
    fs := fs.push { f with
      params := f.params.map host
      -- a secret value is secret in the parameter and in the temp
      secretParams := f.secretParams.flatMap fun x => if raws.contains x then [host x, x] else [x]
      extents := f.extents.map fun (p, n, k) =>
        (p, (match n with | .local x => .local (host x) | o => o), k)
      locals := f.locals ++ st'.locals.toList
      body := entry.toList ++ body }
  return { leg with funcs := fs.toList, sites }

/-- Legalize for `Target.wasm`, but keep `mulhiU 64` (also inside 128-bit multiplies) as one
instruction, for the LLVM wasm route (`Backend.C.emitCWith .wasm32`), which prints it as a
helper clang compiles to straight-line `i64` code. The result is valid wasm Flow (the direct
backend expands a kept `mulhiU 64` the same way Legalize does). -/
def legalizeWasmC (m : Module) : Except String Module := do
  let m' ← legalizeWith { wasmCfg with keepMulhi := true, keepVec := true } m
  let m' ← checkExportBools m m' (skipSecret := true)
  validate (some .wasm) m' (allowVec := true)
  pure m'

/-- Legalize for `Target.wasm` for the direct emitter (`Backend.WasmDirect`, `clever wasm
--direct`): `mulhiU 64` stays one instruction (the emitter expands it inline into four
32×32→64-bit multiplies), and with `keepVec` the 128-bit vectors stay vectors (`v128`). A
module whose vectors the emitter cannot keep (`WasmDirect.vecOk`) is passed with `keepVec =
false` and scalarized first, as for the reference route. -/
def legalizeWasmDirect (m : Module) (keepVec : Bool) (shortMulhi : Bool := true) :
    Except String Module := do
  -- the emitter has no `br_table` lowering: every `switch` becomes its `ite` chain before
  -- legalization widens the chain's `bv 1` tests
  let m := Unswitch.unswitchModule m
  let m ← if keepVec then pure m else Scalarize.run m
  let m' ← legalizeWith { wasmCfg with keepMulhi := true, keepVec, shortMulhi } m
  let m' ← checkExportBools m m' (skipSecret := true)
  validate (some .wasm) m' (allowVec := keepVec)
  pure m'

/-- Per-function selective version of `legalizeWasmDirect`: functions in `keepFns` retain `v128`
SIMD instructions, while other functions with vectors are scalarized first. -/
def legalizeWasmDirectSelective (m : Module) (keepFns : Std.HashSet String)
    (shortMulhi : Bool := true) : Except String Module := do
  let m := Unswitch.unswitchModule m
  let anyKept := !keepFns.isEmpty
  let m ← if anyKept then Scalarize.runSelective m keepFns.contains else Scalarize.run m
  let keepVec := anyKept || !m.funcs.any (fun f => f.locals.any (·.ty matches .vec ..))
  let m' ← legalizeWith { wasmCfg with keepMulhi := true, keepVec, shortMulhi } m
  let m' ← checkExportBools m m' (skipSecret := true)
  validate (some .wasm) m' (allowVec := keepVec)
  pure m'

/-- Legalize for CUDA: split `U128` into `(lo, hi) : bv 64`, keep 64-bit address indices,
keep `mulhiU`/`mulhiS` at 32/64 bits, and keep native 32/64-bit `ScalarPrim`s (`addCarry`,
`subBorrow`, `clz`, `ctz`, `byteSwap`, `select`) for hardware PTX emission. -/
def legalizeCuda (m : Module) : Except String Module := do
  let cfg := { wasmCfg with keepMulhi := true, keepVec := true, keepIdx64 := true, keepScalarPrim := true }
  -- the CUDA printer prints structured `if`s only: every `switch` becomes its `ite` chain
  -- before legalization widens the chain's `bv 1` tests
  let m' ← legalizeWith cfg (Unswitch.unswitchModule m)
  validate (some .wasm) m' (allowVec := true) (allowIdx64 := true)
  pure m'

/-- Rewrite `m` so that it only uses what `t` supports (`Target.supports` plus the per-target
notes in `IR.lean`), and set `target := some t`.

* `.interp`: identity (apart from setting `target`).
* `.c`: identity in v0 (C has `unsigned __int128`; `mulhiU w128` never occurs).
* `.wasm`: widen `bv 1/8/16` to `bv 32` using the relaxed forms of `IR.lean` (*Typing
  rules*): comparisons into `bv 32`, `bv 32` conditions, narrow loads/stores with `bv 32`
  values; keep widened booleans 0/1; split `bv 128` values, params and results into
  `(lo, hi)` pairs of `bv 64` (params/results/imports included, lo first); expand 64-bit
  `mulhiU` and 128-bit ops (helper functions may be added to the module).
* `.w32`: the wasm rewrite, then every `bv 64` split into `bv 32` limbs (module doc).

Errors are plain messages naming the function and the unsupported construct. -/
def legalize (t : Target) (m : Module) (shortMulhi : Bool := true) : Except String Module :=
  match t with
  | .interp => .ok { m with target := some .interp }
  | .c => do
    checkMulhi m
    validate (some .c) m
    pure { m with target := some .c }
  | .wasm => do
    -- the reference emitter has no SIMD: vectors become lanes first (`Scalarize`), and no
    -- `switch` (`WasmIsel`): each becomes its `ite` chain before the `bv 1` tests widen
    let m0 ← Scalarize.run (Unswitch.unswitchModule m)
    let m' ← legalizeWith { wasmCfg with shortMulhi } m0
    let m' ← checkExportBools m0 m' (skipSecret := true)
    validate (some .wasm) m'
    pure m'
  | .w32 => do
    if m.limits.heap ≥ 2 ^ 32 then
      throw s!"Legalize (w32): a heap limit of {m.limits.heap} bytes does not fit a 32-bit target"
    -- the JS printer keeps 32-bit values signed and wider ones as BigInt, and the second
    -- pass splits `bv 64`: every `switch` becomes its `ite` chain here, before the first
    -- pass widens the chain's `bv 1` tests
    let m := Unswitch.unswitchModule m
    let m0 ← Scalarize.run m
    let m1 ← legalizeWith { wasmCfg with shortMulhi, keepMulhi := true, keepFloat := true } m0
    -- `mulhiU 32` stays one instruction: the JS printer computes it exactly with two
    -- float products (`Backend.Js.binExpr`), the interpreter natively
    let m' ← legalizeWith { w32Cfg with shortMulhi, keepMulhi := true, keepFloat := true } m1
    let m' ← checkExportBools m0 m' (skipSecret := false)
    validate (some .w32) m'
    pure m'

end Clever.Flow.Legalize
