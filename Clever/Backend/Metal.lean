import Clever.Flow.GpuKernel
import Clever.Flow.Legalize

/-!
# Clever.Backend.Metal — MSL compute kernels and their C launch stubs (SPEC-v1 §10.5)

`emitMSL` prints one outlined `par(gpu) for` body (`Flow.GpuKernel.Kernel`, its module
optimized and then legalized by `Legalize.legalizeWasmC`: only `bv 32`, `bv 64` and `ptr`
values, `U128` already split into pairs, `mulhiU 64` kept) as a Metal Shading Language
compute kernel with one GPU thread per chunk. `emitStubs` prints, as C, the launch stub of
each kernel: the function the host code calls in place of the loop. It embeds the MSL text
and calls `clv_metal_launch` of `runtime/clever_metal.m`, which compiles the source at run
time (`newLibraryWithSource`; no Xcode `metal` tool is needed).

## Values

`bv 32` is `uint`, `bv 64` is `ulong`; `mulhiU` is MSL's `mulhi`, rotations are `rotate`.
Division and shifts keep their Flow preconditions (Lower's checks precede them).

## Memory

Flow memory is flat and byte addressed; MSL pointers carry an **address space** (`device`:
the chunk buffers, `thread`: stack buffers, `constant`: data segments) and an element type,
and the Metal compiler assumes strict aliasing (measured: a `uint` store through a cast
pointer is not seen by a later `ulong` load). So the printer never casts between element
types. `analyse` finds, for every memory **root** (a chunk buffer, a data segment, an
`alloca`), every access that can reach it, following pointers through calls. A root whose
accesses all have one width `w`, at offsets that are multiples of `w`, is declared with
elements of that width and accessed as `p[k]`. Any other root is an array of `uchar`, and
wider accesses to it are assembled from bytes (`clv_ld32`, `clv_st64`, ...; `uchar` may alias
anything). Either way an access means what the interpreter's little-endian memory means.

A function is printed once per combination of address space and element type of its
pointer arguments (`Inst`ances): MSL has no pointer that is generic in either.

Rejected (a compile error, part of the kernel profile): a pointer chosen at run time among
different roots (`select` / a mutable pointer local), primitives without a scalar expansion.

## Control flow

MSL has no `goto`. `block l` is `do { ... } while (false)`, `loop l` is `for (;;) { ...
break; }`; a `block` that holds only a `loop` (every `for` Lower emits) is one `for (;;)`.
`br` to the innermost construct is `break` / `continue`; any other `br` sets `clv_br` to
the label's number and breaks, and each construct on the way out tests it.

## Traps

A `trap` sets the thread's flag and returns; every call of a function that can trap is
followed by a test that returns. The kernel then writes 1 to the trap buffer, and the
launch stub traps (`__builtin_trap()`) after the dispatch. Other threads keep running and
may have written their chunks: memory after a trap is unspecified (§1.2 rule 1).

## Trusted

This printer, the Metal compiler, the GPU driver and the runtime are trusted; agreement
with the interpreter is **tested** on `tests/metal` only (§10.5).

Owner: Metal.
-/

namespace Clever.Backend.Metal

open Clever.Flow
open Clever.Flow.GpuKernel (Kernel usesDefs flat sanitize)

/-! ## Pointer types -/

inductive Space where
  | device | thread | constant
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

def Space.kw : Space → String
  | .device => "device" | .thread => "thread" | .constant => "constant"

/-- An MSL pointer type: address space and bytes per element (1, 2, 4 or 8). -/
structure PTy where
  space : Space
  elem  : Nat
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

def elemTy : Nat → String
  | 8 => "ulong" | 4 => "uint" | 2 => "ushort" | _ => "uchar"

def PTy.str (p : PTy) : String := s!"{p.space.kw} {elemTy p.elem}*"

/-- A memory root: chunk buffer `k`, a data segment, or the `alloca` `id` of function `fn`. -/
inductive Root where
  | buf (k : Nat)
  | data (seg : String)
  | stack (fn : String) (id : LocalId)
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

def Root.space : Root → Space
  | .buf _ => .device | .data _ => .constant | .stack .. => .thread

/-! ## Root analysis -/

structure RootInfo where
  /-- Widths (bytes) of the loads and stores that reach the root. -/
  widths : List Nat := []
  /-- gcd of every scale, offset and size used with the root (0: only offset 0). -/
  gcd    : Nat := 0
  /-- A run-time-sized copy or fill reaches it: bytes. -/
  force  : Bool := false
  deriving Inhabited

structure ASt where
  info    : Std.HashMap Root RootInfo := {}
  links   : List (Root × Root) := []
  visited : Std.HashSet (String × List Root) := {}

abbrev AM := StateT ASt (Except String)

def profileErr {α : Type} (k : Kernel) (msg : String) : Except String α :=
  throw (k.pos.errorAt s!"{k.what}: {msg}; this is outside the GPU kernel profile (SPEC-v1 §10.5)")

def note (r : Root) (f : RootInfo → RootInfo) : AM Unit :=
  modify fun s => { s with info := s.info.insert r (f (s.info.getD r {})) }

def noteAddr (r : Root) (a : Addr) (extra : Nat := 0) : AM Unit :=
  note r fun i => { i with gcd := Nat.gcd (Nat.gcd (Nat.gcd i.gcd extra) a.offset)
                                    (if a.index.isSome then a.scale else 0) }

def isPtr (f : Func) : Operand → Bool
  | .local id => (f.findLocal? id).map (·.ty == .ptr) |>.getD false
  | .imm .. => false

/-- Roots of the pointer locals of `f`, given the roots of its pointer parameters, by one
pass in program order (a temp is written before it is read). A pointer that could be one
of two roots is an error. -/
def rootEnv (k : Kernel) (f : Func) (args : List Root) :
    Except String (Std.HashMap LocalId Root) := do
  let ptrParams := f.params.filter fun id => isPtr f (.local id)
  unless ptrParams.length == args.length do
    throw s!"Metal backend: internal error: `{f.name}` called with {args.length} pointers, expected {ptrParams.length}"
  let mut env : Std.HashMap LocalId Root := {}
  for (id, r) in ptrParams.zip args do env := env.insert id r
  let set (env : Std.HashMap LocalId Root) (d : LocalId) (r : Root) :
      Except String (Std.HashMap LocalId Root) :=
    match env[d]? with
    | some r0 =>
      if r0 == r then pure env
      else profileErr k s!"in `{f.name}` a pointer is chosen at run time between different arrays"
    | none => pure (env.insert d r)
  let look (env : Std.HashMap LocalId Root) (o : Operand) : Except String Root :=
    match o with
    | .local id => match env[id]? with
      | some r => pure r
      | none => throw s!"Metal backend: internal error: `{f.name}`: pointer local {id} has no known origin"
    | .imm .. => throw s!"Metal backend: internal error: `{f.name}`: immediate used as a pointer"
  for i in flat f.body do
    match i with
    | .alloca d _ _ => env ← set env d (.stack f.name d)
    | .dataAddr d seg => env ← set env d (.data seg)
    | .addr d a => env ← set env d (← look env a.base)
    | .mov d s => if isPtr f s then env ← set env d (← look env s)
    | .select d .ptr _ a b =>
      let ra ← look env a
      let rb ← look env b
      unless ra == rb do
        profileErr k s!"in `{f.name}` a pointer is chosen at run time between different arrays"
      env ← set env d ra
    | _ => pure ()
  pure env

partial def analyseFunc (k : Kernel) (m : Module) (fname : String) (args : List Root) :
    AM Unit := do
  if (← get).visited.contains (fname, args) then return
  modify fun s => { s with visited := s.visited.insert (fname, args) }
  let some f := m.findFunc? fname
    | throw s!"Metal backend: internal error: unknown function `{fname}`"
  let env ← liftM (m := Except String) (rootEnv k f args)
  let look (o : Operand) : AM Root :=
    match o with
    | .local id => match env[id]? with
      | some r => pure r
      | none => throw s!"Metal backend: internal error: `{f.name}`: pointer local {id} has no known origin"
    | .imm .. => throw s!"Metal backend: internal error: `{f.name}`: immediate used as a pointer"
  for i in flat f.body do
    match i with
    | .alloca d size _ => note (.stack f.name d) fun i => { i with gcd := Nat.gcd i.gcd size }
    | .dataAddr _ seg =>
      let n := (m.findData? seg).map (·.bytes.size) |>.getD 0
      note (.data seg) fun i => { i with gcd := Nat.gcd i.gcd n }
    | .addr _ a => noteAddr (← look a.base) a
    | .load _ w a | .store w a _ =>
      let r ← look a.base
      noteAddr r a
      note r fun i => { i with widths := if i.widths.contains w.bytes then i.widths else w.bytes :: i.widths }
    | .memcpy d s size =>
      let rd ← look d.base
      let rs ← look s.base
      noteAddr rd d size
      noteAddr rs s size
      modify fun st => { st with links := (rd, rs) :: st.links }
    | .memset d _ size => noteAddr (← look d.base) d size
    | .copyBytes d s _ =>
      note (← look d.base) fun i => { i with force := true }
      note (← look s.base) fun i => { i with force := true }
    | .fillBytes d _ _ => note (← look d.base) fun i => { i with force := true }
    | .call .direct _ callee as_ =>
      let roots ← (as_.filter (isPtr f)).mapM look
      analyseFunc k m callee roots
    | _ => pure ()

/-- Bytes per element of every root (see the module doc). -/
def analyse (k : Kernel) (m : Module) : Except String (Std.HashMap Root Nat) := do
  let strides := k.strides ++ k.capBufs
  let bufs := (List.range strides.length).map Root.buf
  let init : AM Unit := do
    for (r, s) in bufs.zip strides do
      note r fun i => { i with gcd := Nat.gcd i.gcd s }
    analyseFunc k m k.entry bufs
  let ((), st) ← init.run {}
  let mut e : Std.HashMap Root Nat := {}
  for (r, i) in st.info.toList do
    let w := if i.force then 1 else match i.widths with
      | [] => 0
      | [w] => if i.gcd % w == 0 then w else 1
      | _ => 1
    e := e.insert r w
  -- two roots of one copy have the same element; an untyped root takes its partner's
  for _ in [: st.links.length + 2] do
    for (a, b) in st.links do
      let ea := e.getD a 0
      let eb := e.getD b 0
      let ga := (st.info.getD a {}).gcd
      let gb := (st.info.getD b {}).gcd
      if ea == eb then continue
      if ea == 0 && ga % eb == 0 then e := e.insert a eb
      else if eb == 0 && gb % ea == 0 then e := e.insert b ea
      else
        e := e.insert a 1
        e := e.insert b 1
  -- roots that are only copied: the widest element all of them allow
  let loose := e.toList.filter (·.2 == 0) |>.map (·.1)
  let wide := [8, 4, 2, 1].find? (fun w => loose.all fun r => (st.info.getD r {}).gcd % w == 0)
    |>.getD 1
  for r in loose do e := e.insert r wide
  pure e

/-- Whether a float operation reads or writes an F64 (SPEC-v3 §5.7: Metal has no `double`). -/
def usesF64 (fp : FloatPrim) : Bool := match fp.exact with
  | .add w | .sub w | .mul w | .div w | .sqrt w | .rsqrt w | .fma w | .neg w | .abs w | .cmp _ w
  | .toBits w | .fromBits w | .relabel w => w == .w64
  | .fast _ => false
  | .cvt .. => true
  | .ofInt _ _ dw => dw == .w64
  | .toInt _ sw _ | .toIntOk _ sw _ => sw == .w64

/-- The Metal F64 diagnostic (SPEC-v3 §5.7, `err_gpu_f64`). -/
def f64Msg : String := "F64 is not available in Metal kernels (Apple GPUs have no `double`; SPEC-v3 §5.7)"

/-! ## Printing -/

structure PSt where
  /-- Function instances: `(function, pointer types of its pointer parameters)`. -/
  insts  : Array (String × List PTy) := #[]
  protos : Array String := #[]
  out    : Array String := #[]
  /-- Print an F64 operation as a placeholder instead of rejecting it: the frontend's check
  of a program built for another GPU backend (`Driver.GpuBackend`), whose text is dropped. -/
  allowF64 : Bool := false

abbrev M := StateT PSt (Except String)

def emit (line : String) : M Unit := modify fun s => { s with out := s.out.push line }

def fail {α : Type} (msg : String) : M α := throw s!"Metal backend: {msg}"

def instIndex (f : String) (ptys : List PTy) : M Nat := do
  let s ← get
  match s.insts.findIdx? (· == (f, ptys)) with
  | some i => pure i
  | none =>
    set { s with insts := s.insts.push (f, ptys) }
    pure s.insts.size

def instName (f : String) (i : Nat) : String := s!"clv_f{i}_{sanitize f}"

def bvTy (fname : String) (w : W) : Except String String :=
  match w with
  | .w32 => pure "uint"
  | .w64 => pure "ulong"
  | w => throw s!"Metal backend: `{fname}`: a {w} value survived legalization"

def tyTag : VTy → String
  | .bv w => s!"u{w.bits}" | .ptr => "p" | .vec l n => s!"v{n}u{l.bits}"

def retTyName (fname : String) (rs : List VTy) : Except String String :=
  match rs with
  | [] => pure "void"
  | [.bv w] => bvTy fname w
  | rs =>
    if rs.all (· matches .bv ..) then pure ("clv_r_" ++ "_".intercalate (rs.map tyTag))
    else throw s!"Metal backend: `{fname}`: a function cannot return a pointer"

def lit (w : W) (n : Nat) : String := if w.bits ≤ 32 then s!"{n}u" else s!"{n}ul"

inductive Frame where
  | block (l : String)
  | loop (l : String)
  /-- `block exit [loop l ..]` printed as one `for (;;)`. -/
  | merged (exit l : String)

structure FCtx where
  m       : Module
  k       : Kernel
  elems   : Std.HashMap Root Nat
  f       : Func
  locals  : Std.HashMap LocalId Local
  ptys    : Std.HashMap LocalId PTy
  labels  : Std.HashMap String Nat
  /-- Functions that can trap (they take the thread's trap flag). -/
  traps   : Std.HashSet String
  /-- `return` of a zero value, for the paths that leave after a trap. -/
  retZero : String

def FCtx.fname (fc : FCtx) : String := fc.f.name

def localTy (fc : FCtx) (id : LocalId) : M VTy :=
  match fc.locals[id]? with
  | some l => pure l.ty
  | none => fail s!"`{fc.fname}`: undeclared local {id}"

def opnd (_fc : FCtx) : Operand → String
  | .local id => s!"l{id}"
  | .imm w n => lit w n

def opTy (fc : FCtx) : Operand → M String
  | .local id => do
    match ← localTy fc id with
    | .bv w => liftM (m := Except String) (bvTy fc.fname w)
    | _ => fail s!"`{fc.fname}`: local {id} is not a scalar"
  | .imm w _ => pure (if w.bits ≤ 32 then "uint" else "ulong")

def ptyOf (fc : FCtx) (o : Operand) : M PTy :=
  match o with
  | .local id => match fc.ptys[id]? with
    | some p => pure p
    | none => fail s!"`{fc.fname}`: pointer local {id} has no known origin"
  | .imm .. => fail s!"`{fc.fname}`: immediate used as a pointer"

/-- The element offset `index * scale + offset` of `a`, in elements of `e` bytes. -/
def offExpr (fc : FCtx) (a : Addr) (e : Nat) : M String := do
  unless a.offset % e == 0 && (a.index.isNone || a.scale % e == 0) do
    fail s!"`{fc.fname}`: internal error: an address is not a multiple of its element size"
  match a.index with
  | none => pure s!"{a.offset / e}ul"
  | some (.imm _ n) => pure s!"{((n * a.scale + a.offset) % 2 ^ 64) / e}ul"
  | some ix =>
    let i := s!"(ulong){opnd fc ix}"
    let i := if a.scale / e == 1 then i else s!"{i} * {a.scale / e}ul"
    pure (if a.offset == 0 then i else s!"{i} + {a.offset / e}ul")

/-- `base + offset` as a pointer expression. -/
def addrExpr (fc : FCtx) (a : Addr) : M (String × PTy) := do
  let p ← ptyOf fc a.base
  let off ← offExpr fc a p.elem
  pure ((if off == "0ul" then opnd fc a.base else s!"({opnd fc a.base} + ({off}))"), p)

/-- An rvalue that loads `w` at `a` (zero-extended to at least `w`). -/
def loadExpr (fc : FCtx) (w : W) (a : Addr) : M String := do
  let p ← ptyOf fc a.base
  if p.elem == w.bytes then
    pure s!"{opnd fc a.base}[{← offExpr fc a p.elem}]"
  else if p.elem == 1 then
    pure s!"clv_ld{w.bits}({(← addrExpr fc a).1})"
  else fail s!"`{fc.fname}`: internal error: load of {w} from elements of {p.elem} bytes"

def storeStmt (fc : FCtx) (w : W) (a : Addr) (v : String) : M String := do
  let p ← ptyOf fc a.base
  let v := if w == .w1 then s!"(({v}) & 1u)" else v
  if p.elem == w.bytes then
    pure s!"{opnd fc a.base}[{← offExpr fc a p.elem}] = ({elemTy p.elem})({v});"
  else if p.elem == 1 then
    pure s!"clv_st{w.bits}({(← addrExpr fc a).1}, {v});"
  else fail s!"`{fc.fname}`: internal error: store of {w} to elements of {p.elem} bytes"

def cmpOp : BinOp → String
  | .eq => "==" | .ne => "!=" | .ult | .slt => "<" | .ule | .sle => "<=" | .ugt | .sgt => ">"
  | _ => ">="

/-- The signed MSL type of the same width as `uint` / `ulong`. -/
def sTyOf (t : String) : String := if t == "ulong" then "long" else "int"

def binExpr (fc : FCtx) (op : BinOp) (w : W) (a b : Operand) : M String := do
  let t ← liftM (m := Except String) (bvTy fc.fname w)
  let x := opnd fc a
  let y := opnd fc b
  let bits := w.bits
  let sh := match b with
    | .imm _ n => s!"({t}){n % bits}"
    | _ => s!"(({t}){y} & ({t}){bits - 1})"
  match op with
  | .add => pure s!"{x} + {y}"
  | .sub => pure s!"{x} - {y}"
  | .mul => pure s!"{x} * {y}"
  | .mulhiU => pure s!"mulhi(({t}){x}, ({t}){y})"
  -- signed (SPEC-v2 §2.3), through `int` / `long`: Flow guarantees `y ≠ 0`, not
  -- `MIN / -1` and `amount < w`, so no MSL operation below overflows
  | .mulhiS => pure s!"({t})mulhi(({sTyOf t}){x}, ({sTyOf t}){y})"
  | .sdiv => pure s!"({t})(({sTyOf t}){x} / ({sTyOf t}){y})"
  | .srem => pure s!"({t})(({sTyOf t}){x} % ({sTyOf t}){y})"
  | .ashr => pure s!"({t})(({sTyOf t}){x} >> {sh})"
  | .slt | .sle | .sgt | .sge => pure s!"({sTyOf t}){x} {cmpOp op} ({sTyOf t}){y}"
  | .udiv => pure s!"{x} / {y}"
  | .urem => pure s!"{x} % {y}"
  | .and => pure s!"{x} & {y}"
  | .or => pure s!"{x} | {y}"
  | .xor => pure s!"{x} ^ {y}"
  | .shl => pure s!"{x} << {sh}"
  | .lshr => pure s!"{x} >> {sh}"
  | .rotl =>
    match b with
    | .imm _ n => pure s!"rotate(({t}){x}, ({t}){n % bits})"
    | _ => pure s!"rotate(({t}){x}, ({t})({y} & {bits - 1}))"
  | .rotr =>
    match b with
    | .imm _ n => pure s!"rotate(({t}){x}, ({t}){(bits - n % bits) % bits})"
    | _ => pure s!"rotate(({t}){x}, ({t})(({bits} - ({y} & {bits - 1})) & {bits - 1}))"
  | c => pure s!"{x} {cmpOp c} {y}"

partial def labelsOf (is : List Inst) : List String × List String :=
  (flat is).foldl (fun (d, u) i => match i with
    | .block l _ | .loop l _ => (l :: d, u)
    | .br l | .brIf _ l => (d, l :: u)
    | _ => (d, u)) ([], [])

/-- Labels branched to from inside `is` that `is` does not define. -/
def escaping (own : List String) (is : List Inst) : List String :=
  let (d, u) := labelsOf is
  u.eraseDups.filter fun l => !(d.contains l || own.contains l)

def labelId (fc : FCtx) (l : String) : M Nat :=
  match fc.labels[l]? with
  | some n => pure n
  | none => fail s!"`{fc.fname}`: branch to unknown label {l}"

def brCode (fc : FCtx) (frames : List Frame) (l : String) : M String := do
  let multi : M String := do pure s!"\{ clv_br = {← labelId fc l}u; break; }"
  match frames with
  | .loop x :: _ => if x == l then pure "continue;" else multi
  | .block x :: _ => if x == l then pure "break;" else multi
  | .merged e x :: _ => if x == l then pure "continue;" else if e == l then pure "break;" else multi
  | [] => fail s!"`{fc.fname}`: branch to {l} outside any block"

/-- After a construct that a multi-level `br` may have left: act on `clv_br` in the
enclosing construct. -/
def propagate (fc : FCtx) (frames : List Frame) (ind : String) (esc : List String) : M Unit := do
  if esc.isEmpty then return
  let own : List (String × String) := match frames.head? with
    | some (.loop x) => [(x, "continue;")]
    | some (.block x) => [(x, "break;")]
    | some (.merged e x) => [(x, "continue;"), (e, "break;")]
    | none => []
  if frames.isEmpty then fail s!"`{fc.fname}`: branch out of the function"
  for (l, act) in own do
    if esc.contains l then
      emit s!"{ind}if (clv_br == {← labelId fc l}u) \{ clv_br = 0u; {act} }"
  if esc.any fun l => !(own.any (·.1 == l)) then emit s!"{ind}if (clv_br != 0u) break;"

def retStmt (fc : FCtx) (vals : List Operand) : M String := do
  match vals with
  | [] => pure "return;"
  | [v] => pure s!"return {opnd fc v};"
  | vs =>
    let t ← liftM (m := Except String) (retTyName fc.fname fc.f.results)
    let sets := vs.zipIdx.map fun (v, i) => s!"clv_rv.r{i} = {opnd fc v};"
    pure ("{ " ++ t ++ " clv_rv; " ++ " ".intercalate sets ++ " return clv_rv; }")

mutual
partial def insts (fc : FCtx) (frames : List Frame) (ind : String) (is : List Inst) : M Unit :=
  is.forM (inst fc frames ind)

partial def inst (fc : FCtx) (frames : List Frame) (ind : String) : Inst → M Unit
  | .bin d op w a b => do
    let e ← binExpr fc op w a b
    if op.isComparison then
      let t ← opTy fc (.local d)
      emit s!"{ind}l{d} = ({t})({e});"
    else emit s!"{ind}l{d} = {e};"
  | .not d _ a => emit s!"{ind}l{d} = ~{opnd fc a};"
  | .zext d _ _ a => do emit s!"{ind}l{d} = ({← opTy fc (.local d)}){opnd fc a};"
  | .sext d f t a => do
    -- after `legalizeWasmC` the only sign extension is 32 → 64 bits
    unless f == .w32 && t == .w64 do fail s!"`{fc.fname}`: sext from {f} to {t} survived legalization"
    emit s!"{ind}l{d} = (ulong)(long)(int){opnd fc a};"
  | .trunc d _ t a => do
    let ty ← opTy fc (.local d)
    if t == .w32 || t == .w64 then emit s!"{ind}l{d} = ({ty}){opnd fc a};"
    else emit s!"{ind}l{d} = ({ty}){opnd fc a} & {t.mask}u;"
  | .select d _ c a b => emit s!"{ind}l{d} = ({opnd fc c} != 0) ? {opnd fc a} : {opnd fc b};"
  | .mov d s => emit s!"{ind}l{d} = {opnd fc s};"
  | .alloca d size _ => do
    let e := fc.elems.getD (.stack fc.fname d) 1
    let n := max 1 (size / e)
    let inLoop := frames.any fun
      | .loop _ | .merged _ _ => true
      | .block _ => false
    if size > 0 && inLoop then
      if n ≤ 8 then
        let zs := (List.range n).map fun i => s!"m{d}[{i}] = 0;"
        emit (ind ++ " ".intercalate zs)
      else
        emit s!"{ind}for (uint clv_i = 0u; clv_i < {n}u; clv_i++) m{d}[clv_i] = 0;"
    emit s!"{ind}l{d} = m{d};"
  | .dataAddr d seg => emit s!"{ind}l{d} = clv_d_{sanitize seg};"
  | .addr d a => do emit s!"{ind}l{d} = {(← addrExpr fc a).1};"
  | .load d w a => do
    let t ← opTy fc (.local d)
    emit s!"{ind}l{d} = ({t}){← loadExpr fc w a};"
  | .store w a v => do emit s!"{ind}{← storeStmt fc w a (opnd fc v)}"
  | .memcpy dst src size => do
    let (d, pd) ← addrExpr fc dst
    let (s, ps) ← addrExpr fc src
    unless pd.elem == ps.elem && size % pd.elem == 0 do
      fail s!"`{fc.fname}`: internal error: copy between different element sizes"
    let n := size / pd.elem
    let t := elemTy pd.elem
    if n == 0 then pure ()
    else if n ≤ 32 then
      -- read everything, then write: correct for any overlap
      let rd := (List.range n).map fun i => s!"{t} clv_t{i} = {s}[{i}];"
      let wr := (List.range n).map fun i => s!"{d}[{i}] = clv_t{i};"
      emit (ind ++ "{ " ++ " ".intercalate (rd ++ wr) ++ " }")
    else
      emit (ind ++ "{ " ++ s!"{t} clv_t[{n}]; for (uint clv_i = 0u; clv_i < {n}u; clv_i++) clv_t[clv_i] = {s}[clv_i]; " ++
        s!"for (uint clv_i = 0u; clv_i < {n}u; clv_i++) {d}[clv_i] = clv_t[clv_i];" ++ " }")
  | .memset dst byte size => do
    let (d, pd) ← addrExpr fc dst
    unless size % pd.elem == 0 do
      fail s!"`{fc.fname}`: internal error: fill of a partial element"
    let v := (List.range pd.elem).foldl (fun acc i => acc + byte * 256 ^ i) 0
    let n := size / pd.elem
    if n > 0 then
      emit s!"{ind}for (uint clv_i = 0u; clv_i < {n}u; clv_i++) {d}[clv_i] = ({elemTy pd.elem}){v}ul;"
  | .copyBytes dst src n => do
    let (d, _) ← addrExpr fc dst
    let (s, _) ← addrExpr fc src
    emit s!"{ind}for (ulong clv_i = 0ul; clv_i < (ulong){opnd fc n}; clv_i++) {d}[clv_i] = {s}[clv_i];"
  | .fillBytes dst byte n => do
    let (d, _) ← addrExpr fc dst
    emit s!"{ind}for (ulong clv_i = 0ul; clv_i < (ulong){opnd fc n}; clv_i++) {d}[clv_i] = (uchar){opnd fc byte};"
  | .prim [d] (.float fp) args => do
    -- SPEC-v3 §5.7: F32 in a kernel (fast math is off on both routes), bit-identical to the
    -- CPU targets; F64 is rejected (no `double` on Apple GPUs)
    let err (msg : String) : M Unit :=
      liftM (m := Except String) (profileErr fc.k s!"{msg} (in `{fc.fname}`)")
    if usesF64 fp then
      if (← get).allowF64 then
        return ← emit s!"{ind}/* F64 */"
      return ← err f64Msg
    let a := args.map (opnd fc)
    let f (k : Nat) : String := s!"as_type<float>((uint){a[k]!})"
    let bitsOf (e : String) : String := s!"as_type<uint>({e})"
    let t ← opTy fc (.local d)
    -- measured on the host (SPEC-v3 §15, G4): the Apple M5 Max GPU flushes F32 subnormal
    -- operands and results of `+ - * fma` and comparisons to zero even in safe math mode,
    -- so arithmetic goes through `floatHelpers` (the hardware operation, checked, else an
    -- exact integer routine), comparisons are integer comparisons of the bits, and sign
    -- operations, bits and conversions need no FPU (an integer never converts to a
    -- subnormal; a subnormal truncates to 0)
    -- FastF32 (SPEC-v3 §5.7): the native operations, which flush subnormals; `/` and `sqrt`
    -- from Metal's fast math; comparisons on the FPU
    let native (op : String) : String := bitsOf s!"{f 0} {op} {f 1}"
    let rhs : String ← match fp with
      | .fast (.add _) => pure (native "+")
      | .fast (.sub _) => pure (native "-")
      | .fast (.mul _) => pure (native "*")
      | .fast (.div _) => pure (bitsOf s!"fast::divide({f 0}, {f 1})")
      | .fast (.sqrt _) => pure (bitsOf s!"fast::sqrt({f 0})")
      | .fast (.rsqrt _) => pure (bitsOf s!"fast::rsqrt({f 0})")
      | .fast (.fma _) => pure (bitsOf s!"fma({f 0}, {f 1}, {f 2})")
      | .fast (.cmp op _) => do
        let t ← opTy fc (.local d)
        pure s!"({t})({f 0} {FCmp.cOp op} {f 1})"
      | .fast (.neg _) => pure s!"(uint){a[0]!} ^ 0x80000000u"
      | .fast (.abs _) => pure s!"(uint){a[0]!} & 0x7fffffffu"
      | .fast p => do
        err s!"the FastF32 primitive `{p.name}` has no GPU form"
        pure ""
      | .relabel _ => pure s!"(uint){a[0]!}"
      | .add _ => pure s!"clv_f32_add((uint){a[0]!}, (uint){a[1]!})"
      | .sub _ => pure s!"clv_f32_add((uint){a[0]!}, (uint){a[1]!} ^ 0x80000000u)"
      | .mul _ => pure s!"clv_f32_mul((uint){a[0]!}, (uint){a[1]!})"
      | .fma _ => pure s!"clv_f32_fma((uint){a[0]!}, (uint){a[1]!}, (uint){a[2]!})"
      | .div _ => pure s!"clv_f32_div((uint){a[0]!}, (uint){a[1]!})"
      | .sqrt _ => pure s!"clv_f32_sqrt((uint){a[0]!})"
      | .rsqrt _ => pure s!"clv_f32_div(0x3f800000u, clv_f32_sqrt((uint){a[0]!}))"
      | .neg _ => pure s!"(uint){a[0]!} ^ 0x80000000u"
      | .abs _ => pure s!"(uint){a[0]!} & 0x7fffffffu"
      | .cmp op _ =>
        -- IEEE order on the bits: a NaN is unordered, ±0 are equal, otherwise the
        -- sign-magnitude value as a signed integer
        let x := s!"(uint){a[0]!}"
        let y := s!"(uint){a[1]!}"
        let key (v : String) : String := s!"((({v}) >> 31) != 0u ? -(long)(({v}) & 0x7fffffffu) : (long)(({v}) & 0x7fffffffu))"
        let nan := s!"((({x}) & 0x7fffffffu) > 0x7f800000u || (({y}) & 0x7fffffffu) > 0x7f800000u)"
        let c := s!"{key x} {FCmp.cOp op} {key y}"
        pure (if op == .ne then s!"({t})({nan} || {c})" else s!"({t})(!{nan} && {c})")
      | .ofInt sg sw _ =>
        let src := match sg, sw with
          | true, .w8 => s!"(char)(uint){a[0]!}" | true, .w16 => s!"(short)(uint){a[0]!}"
          | true, .w32 => s!"(int)(uint){a[0]!}" | true, _ => s!"(long)(ulong){a[0]!}"
          | false, .w64 => s!"(ulong){a[0]!}" | false, _ => s!"(uint){a[0]!}"
        pure (bitsOf s!"(float)({src})")
      | .toInt sg _ dw =>
        let it := if dw == .w64 then (if sg then "long" else "ulong") else (if sg then "int" else "uint")
        let x := f 0
        pure s!"{FloatPrim.rangeC sg .w32 dw x} ? ({t})({it}){x} : ({t})0"
      | .toIntOk sg _ dw => pure s!"({t})({FloatPrim.rangeC sg .w32 dw (f 0)})"
      | .toBits _ => pure s!"(((uint){a[0]!} & 0x7fffffffu) > 0x7f800000u) ? 0x7fc00000u : (uint){a[0]!}"
      | .fromBits _ => pure s!"(uint){a[0]!}"
      | .cvt .. => pure ""
    -- narrow integer results (`truncI8` ..) keep their zero-extended bits
    let rhs := match fp with
      | .toInt _ _ dw => if dw == W.w8 || dw == W.w16 then s!"({t})(({rhs}) & {dw.mask}u)" else rhs
      | _ => rhs
    emit s!"{ind}l{d} = {rhs};"
  | .prim _ p _ =>
    liftM (m := Except String) (profileErr fc.k s!"the primitive `{p.name}` (in `{fc.fname}`) has no GPU form")
  | .vload .. | .vstore .. =>
    liftM (m := Except String) (profileErr fc.k s!"`Vec` values cannot be used on the GPU (in `{fc.fname}`)")
  | .par .. =>
    liftM (m := Except String) (profileErr fc.k s!"a `par for` cannot run inside a GPU kernel (in `{fc.fname}`)")
  | .halloc .. | .hfree .. | .hrealloc .. | .arenaEnter .. | .arenaExit .. =>
    liftM (m := Except String) (profileErr fc.k s!"heap allocation cannot happen inside a GPU kernel (in `{fc.fname}`)")
  | .assume .. => pure ()
  | .call kind dsts callee args => do
    if kind == .extern then
      liftM (m := Except String) (profileErr fc.k s!"the extern function `{callee}` cannot be called from the GPU")
    let some g := fc.m.findFunc? callee | fail s!"`{fc.fname}`: call to unknown function {callee}"
    let ptys ← (args.filter (isPtr fc.f)).mapM (ptyOf fc)
    let name := instName callee (← instIndex callee ptys)
    let canTrap := fc.traps.contains callee
    let as_ := args.map (opnd fc) ++ (if canTrap then ["clv_tf"] else [])
    let call := s!"{name}({", ".intercalate as_})"
    match dsts with
    | [] => emit s!"{ind}{call};"
    | [d] => emit s!"{ind}l{d} = {call};"
    | ds =>
      let t ← liftM (m := Except String) (retTyName callee g.results)
      let gets := ds.zipIdx.map fun (d, i) => s!"l{d} = clv_rv.r{i};"
      emit (ind ++ "{ " ++ s!"{t} clv_rv = {call}; " ++ " ".intercalate gets ++ " }")
    if canTrap then emit s!"{ind}if (*clv_tf != 0u) {fc.retZero}"
  | .trap .. => emit s!"{ind}\{ *clv_tf = 1u; {fc.retZero} }"
  | .block l [.loop lp body] => do
    emit s!"{ind}for (;;) \{"
    insts fc (.merged l lp :: frames) (ind ++ "  ") body
    emit s!"{ind}  break;"
    emit s!"{ind}}"
    propagate fc frames ind (escaping [l, lp] body)
  | .block l body => do
    emit s!"{ind}do \{"
    insts fc (.block l :: frames) (ind ++ "  ") body
    emit (ind ++ "} while (false);")
    propagate fc frames ind (escaping [l] body)
  | .loop l body => do
    emit s!"{ind}for (;;) \{"
    insts fc (.loop l :: frames) (ind ++ "  ") body
    emit s!"{ind}  break;"
    emit s!"{ind}}"
    propagate fc frames ind (escaping [l] body)
  | .ite c t e => do
    emit s!"{ind}if ({opnd fc c} != 0) \{"
    insts fc frames (ind ++ "  ") t
    unless e.isEmpty do
      emit (ind ++ "} else {")
      insts fc frames (ind ++ "  ") e
    emit s!"{ind}}"
  | .switch .. => throw "Metal backend: internal error: switch not unswitched"
  | .br l => do emit s!"{ind}{← brCode fc frames l}"
  | .brIf c l => do emit s!"{ind}if ({opnd fc c} != 0) {← brCode fc frames l}"
  | .ret vals => do emit s!"{ind}{← retStmt fc vals}"
end

/-- Can a function trap (directly or through a call)? -/
def trapSet (m : Module) : Std.HashSet String := Id.run do
  let mut s : Std.HashSet String := {}
  for _ in [: m.funcs.length + 1] do
    for f in m.funcs do
      if s.contains f.name then continue
      if (flat f.body).any (fun
          | .trap .. => true
          | .call .direct _ c _ => s.contains c
          | _ => false) then
        s := s.insert f.name
  return s

/-- Pointer types of the pointer locals of an instance. -/
def ptrTypes (k : Kernel) (elems : Std.HashMap Root Nat) (f : Func) (ptys : List PTy) :
    Except String (Std.HashMap LocalId PTy) := do
  let ptrParams := f.params.filter fun id => isPtr f (.local id)
  let mut env : Std.HashMap LocalId PTy := {}
  for (id, p) in ptrParams.zip ptys do env := env.insert id p
  let set (env : Std.HashMap LocalId PTy) (d : LocalId) (p : PTy) :
      Except String (Std.HashMap LocalId PTy) :=
    match env[d]? with
    | some p0 =>
      if p0 == p then pure env
      else profileErr k s!"in `{f.name}` a pointer is chosen at run time between different arrays"
    | none => pure (env.insert d p)
  let look (env : Std.HashMap LocalId PTy) (o : Operand) : Except String PTy :=
    match o with
    | .local id => match env[id]? with
      | some p => pure p
      | none => throw s!"Metal backend: internal error: `{f.name}`: pointer local {id} has no known origin"
    | .imm .. => throw s!"Metal backend: internal error: `{f.name}`: immediate used as a pointer"
  for i in flat f.body do
    match i with
    | .alloca d _ _ => env ← set env d ⟨.thread, elems.getD (.stack f.name d) 1⟩
    | .dataAddr d seg => env ← set env d ⟨.constant, elems.getD (.data seg) 1⟩
    | .addr d a => env ← set env d (← look env a.base)
    | .mov d s => if isPtr f s then env ← set env d (← look env s)
    | .select d .ptr _ a _ => env ← set env d (← look env a)
    | _ => pure ()
  pure env

def printInstance (m : Module) (k : Kernel) (elems : Std.HashMap Root Nat)
    (traps : Std.HashSet String) (idx : Nat) (fname : String) (ptys : List PTy) : M Unit := do
  let some f := m.findFunc? fname | fail s!"unknown function `{fname}`"
  let env ← liftM (m := Except String) (ptrTypes k elems f ptys)
  let locals : Std.HashMap LocalId Local := f.locals.foldl (fun h l => h.insert l.id l) {}
  let (defs, _) := labelsOf f.body
  let labels : Std.HashMap String Nat :=
    defs.reverse.zipIdx.foldl (fun h (l, i) => h.insert l (i + 1)) {}
  let ret ← liftM (m := Except String) (retTyName fname f.results)
  let retZero := match f.results with
    | [] => "return;"
    | [_] => "return 0;"
    | rs => "{ " ++ ret ++ " clv_rz; " ++
        " ".intercalate (rs.zipIdx.map fun (_, i) => s!"clv_rz.r{i} = 0;") ++ " return clv_rz; }"
  let fc : FCtx := { m, k, elems, f, locals, ptys := env, labels, traps, retZero }
  let canTrap := traps.contains fname
  -- signature
  let mut ps : List String := []
  for id in f.params do
    match ← localTy fc id with
    | .ptr => ps := ps ++ [s!"{(← ptyOf fc (.local id)).str} l{id}"]
    | .bv w => ps := ps ++ [s!"{← liftM (m := Except String) (bvTy fname w)} l{id}"]
    | .vec .. => fail s!"`{fname}`: vector parameter"
  if canTrap then ps := ps ++ ["thread uint* clv_tf"]
  let sig := s!"static {ret} {instName fname idx}({", ".intercalate ps})"
  modify fun s => { s with protos := s.protos.push (sig ++ ";") }
  emit (sig ++ " {")
  -- locals
  let (reads, writes) := usesDefs f.body
  let used : Std.HashSet LocalId := (reads ++ writes).foldl (·.insert ·) {}
  for l in f.locals do
    if f.params.contains l.id || !used.contains l.id then continue
    match l.ty with
    | .bv w => emit s!"  {← liftM (m := Except String) (bvTy fname w)} l{l.id} = 0;"
    | .ptr => if let some p := env[l.id]? then emit s!"  {p.str} l{l.id};"
    | .vec .. => fail s!"`{fname}`: vector local"
  for i in flat f.body do
    if let .alloca d size _ := i then
      let e := elems.getD (.stack fname d) 1
      emit s!"  {elemTy e} m{d}[{max 1 (size / e)}] = \{};"
  let rec needsBr : List Inst → Bool
    | [] => false
    | i :: rest =>
      (match i with
        | .block l [.loop lp b] => !(escaping [l, lp] b).isEmpty || needsBr b
        | .block l b => !(escaping [l] b).isEmpty || needsBr b
        | .loop l b => !(escaping [l] b).isEmpty || needsBr b
        | .ite _ t e => needsBr t || needsBr e
        | _ => false) || needsBr rest
  if needsBr f.body then emit "  uint clv_br = 0u;"
  insts fc [] "  " f.body
  let falls := match f.body.getLast? with
    | some (.ret _) => false
    | _ => true
  if falls && !f.results.isEmpty then emit s!"  {retZero}"
  emit "}"
  emit ""

/-- Little-endian elements of `e` bytes of a data segment. -/
def dataWords (bytes : Array UInt8) (e : Nat) : List Nat :=
  (List.range (bytes.size / e)).map fun i =>
    (List.range e).foldl (fun acc j => acc + (bytes[i * e + j]!).toNat * 256 ^ j) 0

partial def dataRefs (is : List Inst) : List String :=
  (flat is).filterMap fun | .dataAddr _ s => some s | _ => none

def byteHelpers : List String := Id.run do
  let mut out : List String := []
  for sp in ["device", "thread", "constant"] do
    out := out ++ [
      s!"static inline uint clv_ld16({sp} uchar* p) \{ return (uint)p[0] | ((uint)p[1] << 8); }",
      s!"static inline uint clv_ld32({sp} uchar* p) \{ return (uint)p[0] | ((uint)p[1] << 8) | ((uint)p[2] << 16) | ((uint)p[3] << 24); }",
      s!"static inline ulong clv_ld64({sp} uchar* p) \{ return (ulong)clv_ld32(p) | ((ulong)clv_ld32(p + 4) << 32); }"]
  for sp in ["device", "thread"] do
    out := out ++ [
      s!"static inline void clv_st16({sp} uchar* p, uint v) \{ p[0] = (uchar)v; p[1] = (uchar)(v >> 8); }",
      s!"static inline void clv_st32({sp} uchar* p, uint v) \{ p[0] = (uchar)v; p[1] = (uchar)(v >> 8); p[2] = (uchar)(v >> 16); p[3] = (uchar)(v >> 24); }",
      s!"static inline void clv_st64({sp} uchar* p, ulong v) \{ clv_st32(p, (uint)v); clv_st32(p + 4, (uint)(v >> 32)); }"]
  return out

/-- Exact `F32` in kernels (SPEC-v3 §5.7). The routines `clv_sf_*` compute `+ * fma / sqrt`
in integers (round to nearest even, subnormals kept, canonical NaN). `clv_f32_*` run the
hardware operation (which flushes subnormals to zero) and call them only when the result,
and for `fma` the operands, show that flushing may have changed it, or, for `/` and `sqrt`,
when a remainder test computed with `fma` does not prove the hardware result correctly
rounded. The routines are not inlined: inlined, the kernels ran 30% slower (n-body,
bench/gpu). Tested against the host FPU on random and edge operands with a simulated
flushing GPU whose `/` and `sqrt` are off by up to two ulps (every F32 for `sqrt`), and on
the device (`gpu_flt_arith`; every F32 for `sqrt`). -/
def floatHelpers : String := r#"// Exact binary32 in integers (SPEC-v3 §5.7): round to nearest even, subnormals kept, every
// NaN result the canonical quiet NaN.
static inline uint clv_sf_round(uint s, int e, ulong m) {
  // the value m * 2^e (m < 2^62; a sticky bit, if any, at least two bits below the
  // rounding point), rounded to binary32
  if (m == 0ul) return s << 31;
  int n = 63 - (int)clz(m);
  int sh = n - 23;
  if (-149 - e > sh) sh = -149 - e;
  ulong q;
  if (sh <= 0) {
    q = m << (uint)(-sh);
  } else {
    if (sh > 62) return s << 31;
    q = m >> (uint)sh;
    ulong rem = m & ((1ul << (uint)sh) - 1ul), hf = 1ul << (uint)(sh - 1);
    if (rem > hf || (rem == hf && (q & 1ul) != 0ul)) q += 1ul;
  }
  if (q >= 0x1000000ul) { q >>= 1; sh += 1; }
  if (q < 0x800000ul) return (s << 31) | (uint)q;
  int be = sh + e + 23 + 127;
  if (be >= 255) return (s << 31) | 0x7f800000u;
  return (s << 31) | ((uint)be << 23) | ((uint)q & 0x7fffffu);
}
// the significand and exponent of a finite binary32: x = m * 2^e
static inline ulong clv_sf_unpack(uint x, thread int* e) {
  uint f = (x >> 23) & 0xffu, m = x & 0x7fffffu;
  if (f == 0u) { *e = -149; return (ulong)m; }
  *e = (int)f - 150;
  return (ulong)(m | 0x800000u);
}
static inline bool clv_sf_isnan(uint x) { return (x & 0x7fffffffu) > 0x7f800000u; }
static inline bool clv_sf_isinf(uint x) { return (x & 0x7fffffffu) == 0x7f800000u; }
// sa·ma·2^ea + sb·mb·2^eb (both nonzero, ma, mb < 2^61), rounded once
static inline uint clv_sf_addm(uint sa, int ea, ulong ma, uint sb, int eb, ulong mb) {
  int na = 63 - (int)clz(ma), nb = 63 - (int)clz(mb);
  ma <<= (uint)(60 - na); ea -= 60 - na;
  mb <<= (uint)(60 - nb); eb -= 60 - nb;
  if (ea < eb) { uint ts = sa; sa = sb; sb = ts; int te = ea; ea = eb; eb = te; ulong tm = ma; ma = mb; mb = tm; }
  int d = ea - eb;
  if (d > 0) {
    if (d > 62) mb = 1ul;
    else { ulong lost = mb & ((1ul << (uint)d) - 1ul); mb = (mb >> (uint)d) | (lost != 0ul ? 1ul : 0ul); }
  }
  if (sa == sb) return clv_sf_round(sa, ea + 1, (ma + mb) >> 1 | ((ma + mb) & 1ul));
  if (ma == mb) return 0u;
  if (ma > mb) return clv_sf_round(sa, ea, ma - mb);
  return clv_sf_round(sb, ea, mb - ma);
}
__attribute__((noinline)) static uint clv_sf_add(uint x, uint y) {
  if (clv_sf_isnan(x) || clv_sf_isnan(y)) return 0x7fc00000u;
  if (clv_sf_isinf(x)) return (clv_sf_isinf(y) && x != y) ? 0x7fc00000u : x;
  if (clv_sf_isinf(y)) return y;
  int ex, ey;
  ulong mx = clv_sf_unpack(x, &ex), my = clv_sf_unpack(y, &ey);
  if (mx == 0ul && my == 0ul) return x & y & 0x80000000u;
  if (mx == 0ul) return y;
  if (my == 0ul) return x;
  return clv_sf_addm(x >> 31, ex, mx, y >> 31, ey, my);
}
__attribute__((noinline)) static uint clv_sf_mul(uint x, uint y) {
  uint s = (x ^ y) >> 31;
  if (clv_sf_isnan(x) || clv_sf_isnan(y)) return 0x7fc00000u;
  if (clv_sf_isinf(x) || clv_sf_isinf(y)) {
    if ((x & 0x7fffffffu) == 0u || (y & 0x7fffffffu) == 0u) return 0x7fc00000u;
    return (s << 31) | 0x7f800000u;
  }
  int ex, ey;
  ulong mx = clv_sf_unpack(x, &ex), my = clv_sf_unpack(y, &ey);
  return clv_sf_round(s, ex + ey, mx * my);
}
__attribute__((noinline)) static uint clv_sf_fma(uint x, uint y, uint z) {
  uint s = (x ^ y) >> 31;
  if (clv_sf_isnan(x) || clv_sf_isnan(y) || clv_sf_isnan(z)) return 0x7fc00000u;
  if (clv_sf_isinf(x) || clv_sf_isinf(y)) {
    if ((x & 0x7fffffffu) == 0u || (y & 0x7fffffffu) == 0u) return 0x7fc00000u;
    if (clv_sf_isinf(z) && (z >> 31) != s) return 0x7fc00000u;
    return (s << 31) | 0x7f800000u;
  }
  if (clv_sf_isinf(z)) return z;
  int ex, ey, ez;
  ulong mx = clv_sf_unpack(x, &ex), my = clv_sf_unpack(y, &ey), mz = clv_sf_unpack(z, &ez);
  ulong p = mx * my;
  if (p == 0ul) {
    if (mz == 0ul) return (s == (z >> 31)) ? (s << 31) : 0u;
    return z;
  }
  if (mz == 0ul) return clv_sf_round(s, ex + ey, p);
  return clv_sf_addm(s, ex + ey, p, z >> 31, ez, mz);
}
__attribute__((noinline)) static uint clv_sf_div(uint x, uint y) {
  uint s = (x ^ y) >> 31;
  if (clv_sf_isnan(x) || clv_sf_isnan(y)) return 0x7fc00000u;
  if (clv_sf_isinf(x)) return clv_sf_isinf(y) ? 0x7fc00000u : ((s << 31) | 0x7f800000u);
  if (clv_sf_isinf(y)) return s << 31;
  int ex, ey;
  ulong mx = clv_sf_unpack(x, &ex), my = clv_sf_unpack(y, &ey);
  if (my == 0ul) return mx == 0ul ? 0x7fc00000u : ((s << 31) | 0x7f800000u);
  if (mx == 0ul) return s << 31;
  int nx = 63 - (int)clz(mx), ny = 63 - (int)clz(my);
  mx <<= (uint)(62 - nx); ex -= 62 - nx;
  my <<= (uint)(23 - ny); ey -= 23 - ny;
  ulong q = mx / my, r = mx - q * my;
  return clv_sf_round(s, ex - ey, q | (r != 0ul ? 1ul : 0ul));
}
__attribute__((noinline)) static uint clv_sf_sqrt(uint x) {
  if (clv_sf_isnan(x)) return 0x7fc00000u;
  if ((x & 0x7fffffffu) == 0u) return x;
  if ((x >> 31) != 0u) return 0x7fc00000u;
  if (x == 0x7f800000u) return x;
  int e;
  ulong m = clv_sf_unpack(x, &e);
  int n = 63 - (int)clz(m);
  int k = 61 - n;
  if (((e - k) & 1) != 0) k -= 1;
  m <<= (uint)k; e -= k;
  ulong r = 0ul, bit = 1ul << 62;
  while (bit > m) bit >>= 2;
  while (bit != 0ul) {
    if (m >= r + bit) { m -= r + bit; r = (r >> 1) + bit; } else r >>= 1;
    bit >>= 2;
  }
  return clv_sf_round(0u, e / 2, r | (m != 0ul ? 1ul : 0ul));
}
// F32 `+ - * fma / sqrt` in a kernel (SPEC-v3 §5.7): the hardware operation, kept when its
// operands and result show that flushing subnormals to zero cannot have changed it (and,
// for `/` and `sqrt`, when a remainder test proves it correctly rounded); otherwise the
// exact routine above. A subnormal operand of `+` is below half an ulp of a result of at
// least 2^-101, so `+` tests the result only (not so the addend of `fma`, whose product is
// not rounded).
static inline uint clv_f32_add(uint x, uint y) {
  uint r = as_type<uint>(as_type<float>(x) + as_type<float>(y));
  if ((r & 0x7fffffffu) < 0x0d000000u) return clv_sf_add(x, y);
  return r;
}
// a flushed operand makes the product ±0 (or NaN with ±∞): the result tests suffice
static inline uint clv_f32_mul(uint x, uint y) {
  uint r = as_type<uint>(as_type<float>(x) * as_type<float>(y));
  if ((r & 0x7fffffffu) - 0x01000000u > 0x7e800000u) return clv_sf_mul(x, y);
  return r;
}
static inline uint clv_f32_fma(uint x, uint y, uint z) {
  uint r = as_type<uint>(fma(as_type<float>(x), as_type<float>(y), as_type<float>(z)));
  uint ex = (x >> 23) & 0xffu, ey = (y >> 23) & 0xffu;
  if (ex == 0u || ey == 0u || ex + ey < 129u || (z & 0x7fffffffu) - 1u < 0x7fffffu || (r & 0x7fffffffu) < 0x0d000000u ||
      (r & 0x7fffffffu) > 0x7f800000u) return clv_sf_fma(x, y, z);
  return r;
}
// q (normal, not a power of two) is the correctly rounded x / y iff |x - q·y| < |y|·ulp(q)/2
// (a quotient is never a midpoint); the remainder rounded by `fma` is below that bound,
// itself a float, only if the exact remainder is
static inline uint clv_f32_div(uint x, uint y) {
  float fx = as_type<float>(x), fy = as_type<float>(y);
  uint q = as_type<uint>(precise::divide(fx, fy));
  uint ex = (x >> 23) & 0xffu, ey = (y >> 23) & 0xffu, eq = (q >> 23) & 0xffu;
  if (ex - 1u < 254u && ey - 1u < 254u && eq - 25u < 229u && (q & 0x7fffffu) != 0u &&
      ey + eq >= 154u) {
    float r = fma(-as_type<float>(q), fy, fx);
    float b = fabs(fy) * as_type<float>((eq - 24u) << 23);
    if (fabs(r) < b) return q;
  }
  return clv_sf_div(x, y);
}
// q (normal, not a power of two) is the correctly rounded sqrt(x) iff
// -(q·u - u²/4) < x - q² < q·u + u²/4, u = ulp(q); tested with the floats (q - u)·u and q·u
static inline uint clv_f32_sqrt(uint x) {
  float fx = as_type<float>(x);
  uint q = as_type<uint>(precise::sqrt(fx));
  uint eq = (q >> 23) & 0xffu;
  if (x - 0x00800000u < 0x7f000000u && eq - 76u < 178u && (q & 0x7fffffu) != 0u) {
    float fq = as_type<float>(q), u = as_type<float>((eq - 23u) << 23);
    float r = fma(-fq, fq, fx);
    if (-(as_type<float>(q - 1u) * u) < r && r < fq * u) return q;
  }
  return clv_sf_sqrt(x);
}
"#

/-- Print kernel `k` as MSL. `m` is `k.module` after `Optimize` and `Legalize.legalizeWasmC`
(the entry keeps its name and parameter order). -/
def emitMSL (k : Kernel) (m : Module) (allowF64 : Bool := false)
    (constants : List String := []) : Except String String := do
  unless m.target == some .wasm do
    throw "Metal backend: the kernel module is not legalized (Legalize.legalizeWasmC)"
  -- kernels print structured `if`s only: a `switch` becomes its chain of `ite`s
  let m := Flow.Unswitch.unswitchModule m
  let some entry := m.findFunc? k.entry
    | throw s!"Metal backend: kernel function `{k.entry}` not found"
  let nc := k.strides.length
  let nb := nc + k.capBufs.length
  -- What Metal binds (the frontend also prints kernels of other targets, with `allowF64`): 31
  -- buffers, of which the captured scalars and the trap flag take two; and 4096 bytes of
  -- `setBytes`, whose first word is the base index (runtime/clever_metal.m).
  unless allowF64 do
    for (n, max, what) in [(nb, 29, "arrays"), (k.caps.length, 511, "64-bit words of captured scalars")] do
      if n > max then
        throw (k.pos.errorAt s!"{k.what}: the body uses {n} {what}; a Metal launch takes at most {max}")
  let elems ← analyse k m
  let traps := trapSet m
  -- A captured `@constant` parameter is read through the `constant` address space, and so
  -- is every helper instance it reaches.
  let space (i : Nat) : Space :=
    if i ≥ nc && (k.capNames[i - nc]?.any constants.contains) then .constant else .device
  let bufTys : List PTy := (List.range nb).map fun i => ⟨space i, elems.getD (.buf i) 1⟩
  unless entry.params.length == 1 + nb + k.caps.length do
    throw s!"Metal backend: kernel `{k.entry}`: unexpected parameter list after legalization"
  let act : M Unit := do
    let _ ← instIndex k.entry bufTys
    let mut done := 0
    for _ in [: 100000] do
      let all := (← get).insts
      if done ≥ all.size then break
      let (f, ptys) := all[done]!
      printInstance m k elems traps done f ptys
      done := done + 1
  let ((), st) ← act.run { allowF64 }
  -- result structs
  let mut structs : List String := []
  for f in m.funcs do
    if f.results.length ≥ 2 then
      let n ← retTyName f.name f.results
      let mut fields : List String := []
      for (t, i) in f.results.zipIdx do
        match t with
        | .bv w => fields := fields ++ [s!"{← bvTy f.name w} r{i};"]
        | _ => throw s!"Metal backend: `{f.name}`: a function cannot return a pointer"
      let line := s!"struct {n} \{ {" ".intercalate fields} };"
      unless structs.contains line do structs := structs ++ [line]
  -- data segments that the kernel can reach
  let refs := m.funcs.flatMap (dataRefs ·.body)
  let mut datas : List String := []
  for d in m.datas do
    if !refs.contains d.name then continue
    let e := elems.getD (.data d.name) 1
    let ws := dataWords d.bytes e
    let body := ", ".intercalate (ws.map fun w => if e == 8 then s!"{w}ul" else s!"{w}u")
    datas := datas ++ [s!"constant {elemTy e} clv_d_{sanitize d.name}[{max 1 ws.length}] = \{ {if ws.isEmpty then "0" else body} };"]
  -- the kernel: one thread per chunk
  let canTrap := traps.contains k.entry
  let mut params : List String := []
  let mut args : List String := ["clv_i"]
  for (p, i) in bufTys.zipIdx do
    params := params ++ [s!"{p.str} clv_b{i} [[buffer({i})]]"]
    if i < nc then
      let per := k.strides[i]! / p.elem
      args := args ++ [s!"clv_b{i} + clv_i * {per}ul"]
    else
      -- captured read-only memory (SPEC-v3 §5.3): every thread sees all of it
      args := args ++ [s!"clv_b{i}"]
  for (id, i) in (entry.params.drop (1 + nb)).zipIdx do
    let t ← match ((entry.findLocal? id).map (·.ty) : Option VTy) with
      | some (.bv w) => bvTy k.entry w
      | _ => throw s!"Metal backend: kernel `{k.entry}`: capture {i} is not a scalar"
    args := args ++ [s!"({t})clv_caps[{i + 1}]"]
  params := params ++ [s!"constant ulong* clv_caps [[buffer({nb})]]",
    s!"device atomic_uint* clv_trap [[buffer({nb + 1})]]",
    "uint clv_gid [[thread_position_in_grid]]"]
  if canTrap then args := args ++ ["&clv_tfv"]
  let kernel := [
    s!"kernel void {k.name}({", ".intercalate params}) \{",
    "  ulong clv_i = clv_caps[0] + (ulong)clv_gid;"] ++
    (if canTrap then ["  uint clv_tfv = 0u;"] else []) ++
    [s!"  {instName k.entry 0}({", ".intercalate args});"] ++
    (if canTrap then ["  if (clv_tfv != 0u) atomic_store_explicit(clv_trap, 1u, memory_order_relaxed);"] else []) ++
    ["}"]
  let header := [
    s!"// Clever kernel {k.name}: the body of the par(gpu) for at {k.pos} in `{k.host}`.",
    "// One thread per chunk. Generated by `clever metal`; do not edit.",
    "#include <metal_stdlib>",
    "using namespace metal;", ""]
  let usesBytes := st.out.any fun l => (l.splitOn "clv_ld").length > 1 || (l.splitOn "clv_st").length > 1
  let usesFloat := st.out.any fun l => (l.splitOn "clv_f32_").length > 1
  let lines := header ++ (if usesBytes then byteHelpers ++ [""] else []) ++
    (if usesFloat then [floatHelpers] else []) ++
    (if structs.isEmpty then [] else structs ++ [""]) ++
    (if datas.isEmpty then [] else datas ++ [""]) ++
    st.protos.toList ++ [""] ++ st.out.toList ++ kernel
  pure ("\n".intercalate lines ++ "\n")

/-! ## `kernel fun` declarations (SPEC-v3 §5.2) -/

/-- The Flow half of the kernel profile for `kernel fun f`, on `m`, the program's
unoptimized lowering: `f` and everything it calls pass `GpuKernel.checkProfile` (which also
rejects heap allocation), and no pointer is chosen at run time between two arrays (each
pointer parameter of `f` is its own root, as a launch's buffers are). With `metal`, no F64
operation either (SPEC-v3 §5.7: rejected at the declaration, not only at a launch); CUDA has
`double`, and WGSL rejects F64 with its own message. -/
def checkKernelFun (m : Module) (f : Core.Func) (metal : Bool := true) : Except String Unit := do
  let who := s!"kernel fun {f.name}"
  let fs := GpuKernel.reachable m [f.name]
  let km : Module := { funcs := fs, imports := [], datas := m.datas, sites := m.sites }
  GpuKernel.checkProfile f.pos km who
  if metal then
    for g in km.funcs do
      if (GpuKernel.flat g.body).any (fun i => match i with
          | .prim _ (.float fp) _ => usesF64 fp
          | _ => false) then
        throw (f.pos.errorAt s!"{who}: {f64Msg} (in `{g.name}`); this is outside the GPU kernel profile (SPEC-v1 §10.5)")
  let some ff := km.findFunc? f.name | return
  let ptrs := ff.params.filter fun id => isPtr ff (.local id)
  let k : Kernel := { name := f.name, entry := f.name, module := km, strides := [],
                      writable := [], caps := [], pos := f.pos, host := f.name, what := who }
  let _ ← (analyseFunc k km f.name ((List.range ptrs.length).map Root.buf)).run {}
  pure ()

/-! ## Launch stubs (C) -/

def cString (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
    else if c == '\t' then "\\t" else String.singleton c) ++ "\""

def cTy : W → String
  | .w1 => "bool" | .w8 => "uint8_t" | .w16 => "uint16_t" | .w32 => "uint32_t"
  | .w64 => "uint64_t" | .w128 => "unsigned __int128"

/-- The bytes of a compiled `.metallib` as the lines of a C array initializer. -/
def byteLines (b : ByteArray) : List String :=
  let xs := b.toList.map (fun x => toString x.toNat)
  let rec go (xs : List String) (fuel : Nat) (acc : Array String) : Array String :=
    match fuel with
    | 0 => acc
    | fuel + 1 =>
      if xs.isEmpty then acc else go (xs.drop 24) fuel (acc.push ("  " ++ ",".intercalate (xs.take 24) ++ ","))
  (go xs (xs.length / 24 + 1) #[]).toList

/-- The C launch stubs of the kernels, to append to the host C (`Backend.C.emitC` of the
host module, which declares each stub as an import). `msl` is the kernel's MSL text,
embedded as its source; `libs`, when given (one per kernel, SPEC-v3 §5.3), are the
kernels compiled ahead of time to `.metallib` bytes, which the runtime loads with
`newLibraryWithData` instead of compiling the source. -/
def emitStubs (ks : List (Kernel × String)) (libs : List ByteArray := []) : String := Id.run do
  let mut out : List String := [
    "", "/* ---- Metal launch stubs (clever metal, SPEC-v1 §10.5) ----",
    "   Each stub replaces one `par(gpu) for`: it hands the chunk buffers and the captured",
    "   scalars to runtime/clever_metal.m, which runs the embedded MSL kernel with one GPU",
    "   thread per chunk and traps if any thread trapped. */",
    "typedef struct { const char *name; const char *source; void *state;",
    "                 const unsigned char *lib; uint64_t lib_len; } clv_metal_kernel;",
    "typedef struct { void *ptr; uint64_t stride; int writable; uint64_t bytes; } clv_metal_buf;",
    "extern void clv_metal_launch(clv_metal_kernel *k, uint64_t count,",
    "                             const clv_metal_buf *bufs, uint32_t nbufs,",
    "                             uint64_t *caps, uint32_t ncaps);", ""]
  for ((k, msl), j) in ks.zipIdx do
    out := out ++ [s!"static const char {k.name}_src[] ="]
    out := out ++ ((msl.splitOn "\n").filter (· != "")).map fun l => "  " ++ cString (l ++ "\n")
    out := out ++ ["  ;"]
    match libs[j]? with
    | some b =>
      out := out ++ [s!"/* {k.name}_src compiled ahead of time (xcrun metal, metallib): {b.size} bytes */",
        s!"static const unsigned char {k.name}_lib[] = \{"] ++ byteLines b ++ ["};",
        s!"static clv_metal_kernel {k.name}_k = \{ \"{k.name}\", {k.name}_src, 0, {k.name}_lib, sizeof {k.name}_lib };"]
    | none =>
      out := out ++ [s!"static clv_metal_kernel {k.name}_k = \{ \"{k.name}\", {k.name}_src, 0, 0, 0 };"]
    let nc := k.strides.length
    let nb := nc + k.capBufs.length
    let ps := ["uint64_t count"] ++ (List.range nc).map (fun i => s!"uint8_t *b{i}") ++
      (k.capBufs.zipIdx.flatMap fun (_, j) => [s!"uint8_t *g{j}", s!"uint64_t gn{j}"]) ++
      k.caps.zipIdx.map fun (w, i) => s!"{cTy w} c{i}"
    out := out ++ [s!"void {k.name}({", ".intercalate ps}) \{", "  if (count == 0) return;"]
    let bufs := ((k.strides.zip k.writable).zipIdx.map fun ((s, w), i) =>
      s!"\{ b{i}, UINT64_C({s}), {if w then 1 else 0}, 0 }") ++
      k.capBufs.zipIdx.map fun (sc, j) => s!"\{ g{j}, 0, 0, gn{j} * UINT64_C({sc}) }"
    out := out ++ [s!"  clv_metal_buf bufs[{max 1 nb}] = \{ {", ".intercalate bufs} };"]
    let caps := "0" :: k.caps.zipIdx.map fun (_, i) => s!"(uint64_t)c{i}"
    out := out ++ [s!"  uint64_t caps[{caps.length}] = \{ {", ".intercalate caps} };",
      s!"  clv_metal_launch(&{k.name}_k, count, bufs, {nb}, caps, {caps.length});", "}", ""]
  return "\n".intercalate out

end Clever.Backend.Metal
