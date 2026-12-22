import Clever.Flow.GpuKernel
import Clever.Flow.GpuWarp
import Clever.Flow.GpuFence
import Clever.Flow.Legalize
import Clever.Core.Core

/-!
# Clever.Backend.Cuda — CUDA C++ compute kernels and their C launch stubs

`emitCU` prints one outlined `par(gpu) for` body (`Flow.GpuKernel.Kernel`, its module
optimized and then legalized by `Legalize.legalizeWasmC`: only `bv 32`, `bv 64` and `ptr`
values, `U128` already split into pairs, `mulhiU 64` kept) as a self-contained NVRTC-ready
CUDA C++ compute kernel (`extern "C" __global__`) with one GPU thread per chunk.

`emitCUModule` emits a unified `.cu` file containing every `par(gpu) for` kernel and every
standalone `kernel fun` in a program (`clever cuda F --cu`).

`emitStubs` prints, as C, the launch stub of each `par(gpu) for` kernel: the function the
host code calls in place of the loop. It embeds the CUDA C++ text and calls
`clv_cuda_launch` of `runtime/clever_cuda.c`, which compiles the source on demand via NVRTC
(cached per kernel) and launches it through the CUDA Driver API.

## Values & Intrinsics

- `bv 32` is `clv_u32` (`unsigned int`), `bv 64` is `clv_u64` (`unsigned long long`).
- `mulhiU 32/64` -> `__umulhi` / `__umul64hi`; `mulhiS 32/64` -> `__mulhi` / `__mul64hi`.
- 32-bit rotations -> `__funnelshift_l` / `__funnelshift_r` (single PTX `shf.wrap.b32`).
- Exact `F32` / `F64` -> IEEE-754 hardware intrinsics (`__fadd_rn`, `__fsub_rn`,
  `__fmul_rn`, `__fdiv_rn`, `__fsqrt_rn`, `fmaf`, and `double` equivalents) with
  subnormals preserved and no unintended FMA contraction.
- `FastF32` -> native `float` arithmetic, `__fdividef`, `sqrtf`, `fmaf`.

## Memory

`analyse` finds, for every memory root (chunk buffer, captured buffer, data segment, or
`alloca`), every access that can reach it across calls. A root whose accesses all have one
width `w` at offsets that are multiples of `w` is typed with elements of width `w` (`p[k]`)
and passed as `__restrict__` on `__global__` entry points; any mixed or unaligned root uses
`clv_u8*` with little-endian `clv_ld*`/`clv_st*` helpers.

## Traps

A `trap` sets the thread's `*clv_tf = 1u` flag and returns immediately; callers of trapping
functions check `*clv_tf != 0u` and return. The `__global__` entry records any trap with
`atomicExch(clv_trap, 1u)`, and the host runtime executes `__builtin_trap()` after sync.

The overflow check of an unsigned add (`s = a + b`, `s <u a`) prints as `b > ~a`
(`addCarryCheck?`), a test that does not read the sum.
-/

namespace Clever.Backend.Cuda

open Clever.Flow
open Clever.Flow.GpuKernel (Kernel usesDefs flat sanitize opLocals addrLocals)

/-! ## Pointer types & memory roots -/

/-- A CUDA pointer type: element width in bytes (`1`, `2`, `4`, `8`), constness, and
whether this parameter is known non-aliasing (`__restrict__`) with all writable sibling
parameters at its call site. -/
structure PTy where
  elem    : Nat
  isConst : Bool
  noAlias : Bool := false
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

def elemTy : Nat → String
  | 8 => "clv_u64" | 4 => "clv_u32" | 2 => "clv_u16" | _ => "clv_u8"

def PTy.str (p : PTy) : String :=
  if p.isConst then s!"const {elemTy p.elem}*" else s!"{elemTy p.elem}*"

def PTy.restrictStr (p : PTy) : String :=
  if p.isConst then s!"const {elemTy p.elem}* CLV_RESTRICT" else s!"{elemTy p.elem}* CLV_RESTRICT"

def PTy.paramStr (p : PTy) : String :=
  if p.noAlias then p.restrictStr else p.str

/-- A memory root: buffer parameter `k`, a data segment, or the `alloca` `id` of function `fn`. -/
inductive Root where
  | buf (k : Nat)
  | data (seg : String)
  | stack (fn : String) (id : LocalId)
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

/-! ## Root analysis -/

structure RootInfo where
  widths : List Nat := []
  gcd    : Nat := 0
  force  : Bool := false
  deriving Inhabited

structure ASt where
  info    : Std.HashMap Root RootInfo := {}
  links   : List (Root × Root) := []
  visited : Std.HashSet (String × List Root) := {}

abbrev AM := StateT ASt (Except String)

def profileErr {α : Type} (pos : Pos) (what msg : String) : Except String α :=
  throw (pos.errorAt s!"{what}: {msg}; this is outside the GPU kernel profile (SPEC-v1 §10.5)")

def note (r : Root) (f : RootInfo → RootInfo) : AM Unit :=
  modify fun s => { s with info := s.info.insert r (f (s.info.getD r {})) }

def noteAddr (r : Root) (a : Addr) (extra : Nat := 0) : AM Unit :=
  note r fun i => { i with gcd := Nat.gcd (Nat.gcd (Nat.gcd i.gcd extra) a.offset)
                                    (if a.index.isSome then a.scale else 0) }

def isPtr (f : Func) : Operand → Bool
  | .local id => (f.findLocal? id).map (·.ty == .ptr) |>.getD false
  | .imm .. => false

def rootEnv (pos : Pos) (what : String) (f : Func) (args : List Root) :
    Except String (Std.HashMap LocalId Root) := do
  let ptrParams := f.params.filter fun id => isPtr f (.local id)
  unless ptrParams.length == args.length do
    throw s!"CUDA backend: internal error: `{f.name}` called with {args.length} pointers, expected {ptrParams.length}"
  let mut env : Std.HashMap LocalId Root := {}
  for (id, r) in ptrParams.zip args do env := env.insert id r
  let set (env : Std.HashMap LocalId Root) (d : LocalId) (r : Root) :
      Except String (Std.HashMap LocalId Root) :=
    match env[d]? with
    | some r0 =>
      if r0 == r then pure env
      else profileErr pos what s!"in `{f.name}` a pointer is chosen at run time between different arrays"
    | none => pure (env.insert d r)
  let look (env : Std.HashMap LocalId Root) (o : Operand) : Except String Root :=
    match o with
    | .local id => match env[id]? with
      | some r => pure r
      | none => throw s!"CUDA backend: internal error: `{f.name}`: pointer local {id} has no known origin"
    | .imm .. => throw s!"CUDA backend: internal error: `{f.name}`: immediate used as a pointer"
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
        profileErr pos what s!"in `{f.name}` a pointer is chosen at run time between different arrays"
      env ← set env d ra
    | _ => pure ()
  pure env

partial def analyseFunc (pos : Pos) (what : String) (m : Module) (fname : String)
    (args : List Root) : AM Unit := do
  if (← get).visited.contains (fname, args) then return
  modify fun s => { s with visited := s.visited.insert (fname, args) }
  let some f := m.findFunc? fname
    | throw s!"CUDA backend: internal error: unknown function `{fname}`"
  let env ← liftM (m := Except String) (rootEnv pos what f args)
  let look (o : Operand) : AM Root :=
    match o with
    | .local id => match env[id]? with
      | some r => pure r
      | none => throw s!"CUDA backend: internal error: `{f.name}`: pointer local {id} has no known origin"
    | .imm .. => throw s!"CUDA backend: internal error: `{f.name}`: immediate used as a pointer"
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
      analyseFunc pos what m callee roots
    | _ => pure ()

/-- Compute element width in bytes (`1`, `2`, `4`, `8`) for every memory root reachable from `entry`. -/
def analyseRoots (pos : Pos) (what : String) (m : Module) (entry : String)
    (bufStrides : List Nat) : Except String (Std.HashMap Root Nat) := do
  let bufs := (List.range bufStrides.length).map Root.buf
  let init : AM Unit := do
    for (r, s) in bufs.zip bufStrides do
      note r fun i => { i with gcd := Nat.gcd i.gcd s }
    analyseFunc pos what m entry bufs
  let ((), st) ← init.run {}
  let mut e : Std.HashMap Root Nat := {}
  for (r, i) in st.info.toList do
    let w := if i.force then 1 else match i.widths with
      | [] => 0
      | [w] => if i.gcd % w == 0 then w else 1
      | _ => 1
    e := e.insert r w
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
  let loose := e.toList.filter (·.2 == 0) |>.map (·.1)
  let wide := [8, 4, 2, 1].find? (fun w => loose.all fun r => (st.info.getD r {}).gcd % w == 0)
    |>.getD 1
  for r in loose do e := e.insert r wide
  pure e

/-! ## Code emission -/

structure PSt where
  insts     : Array (String × List PTy × List Root) := #[]
  /-- Chunk buffers of the kernel that lane 0 alone writes (`FCtx.lanedChunks`). -/
  laned     : List Nat := []
  protos    : Array String := #[]
  out       : Array String := #[]
  usesBytes : Bool := false
  usesRot64 : Bool := false

abbrev M := StateT PSt (Except String)

def emit (line : String) : M Unit := modify fun s => { s with out := s.out.push line }

def fail {α : Type} (msg : String) : M α := throw s!"CUDA backend: {msg}"

/-- What the code of an instance depends on in the roots of its pointer parameters, beyond
their types: which are chunks that lane 0 alone writes (`lanedChunk`), and which are the same
array (the `noAlias` of its own calls). A `__shared__` tile is never passed to a function
(`dirtyStackScan`), so a stack root needs no more. -/
def rootClasses (laned : List Nat) (roots : List Root) : List (Bool × Nat) :=
  roots.map fun r => (match r with | .buf k => laned.contains k | _ => false, roots.idxOf r)

def instIndex (f : String) (ptys : List PTy) (roots : List Root) : M Nat := do
  let s ← get
  let cls := rootClasses s.laned
  match s.insts.findIdx? (fun (g, ps, rs) => g == f && ps == ptys && cls rs == cls roots) with
  | some i => pure i
  | none =>
    set { s with insts := s.insts.push (f, ptys, roots) }
    pure s.insts.size

def instName (pfx f : String) (i : Nat) : String :=
  if pfx.isEmpty then s!"clv_f{i}_{sanitize f}"
  else s!"clv_{pfx}_f{i}_{sanitize f}"

def bvTy (fname : String) (w : W) : Except String String :=
  match w with
  | .w32 => pure "clv_u32"
  | .w64 => pure "clv_u64"
  | w => throw s!"CUDA backend: `{fname}`: a {w} value survived legalization"

def tyTag : VTy → String
  | .bv w => s!"u{w.bits}" | .ptr => "p" | .vec l n => s!"v{n}u{l.bits}"

def retTyName (fname : String) (rs : List VTy) : Except String String :=
  match rs with
  | [] => pure "void"
  | [.bv w] => bvTy fname w
  | rs =>
    if rs.all (· matches .bv ..) then pure ("clv_r_" ++ "_".intercalate (rs.map tyTag))
    else throw s!"CUDA backend: `{fname}`: a function cannot return a pointer"

def lit (w : W) (n : Nat) : String := if w.bits ≤ 32 then s!"{n}u" else s!"{n}ull"

inductive Frame where
  | block (l : String)
  | loop (l : String)
  | merged (exit l : String)

/-- A recognized `gpuLoadTile` loop that can be promoted to a cooperative `__shared__` tile load. -/
structure TileLoopInfo where
  exitLabel : String
  dstAlloca : LocalId
  srcPtr    : LocalId
  offOp     : Operand
  availOp   : Operand
  countN    : Nat
  elemW     : W
  deriving Repr, Inhabited

structure FCtx where
  pfx           : String
  pos           : Pos
  what          : String
  m             : Module
  elems         : Std.HashMap Root Nat
  f             : Func
  locals        : Std.HashMap LocalId Local
  useCounts     : Std.HashMap LocalId Nat
  ptys          : Std.HashMap LocalId PTy
  roots         : Std.HashMap LocalId Root
  labels        : Std.HashMap String Nat
  traps         : Std.HashSet String
  retZero       : String
  sharedAllocas : Std.HashSet LocalId := {}
  tileLoops     : Std.HashMap String TileLoopInfo := {}
  hasShared     : Bool := false
  /-- Writable chunk buffers that lane 0 alone writes (a kernel with `lanes > 1`). -/
  lanedChunks   : List Nat := []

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
  | .imm w _ => pure (if w.bits ≤ 32 then "clv_u32" else "clv_u64")

def ptyOf (fc : FCtx) (o : Operand) : M PTy :=
  match o with
  | .local id => match fc.ptys[id]? with
    | some p => pure p
    | none => fail s!"`{fc.fname}`: pointer local {id} has no known origin"
  | .imm .. => fail s!"`{fc.fname}`: immediate used as a pointer"

def rootOf (fc : FCtx) (o : Operand) : M Root :=
  match o with
  | .local id => match fc.roots[id]? with
    | some r => pure r
    | none => fail s!"`{fc.fname}`: pointer local {id} has no known root"
  | .imm .. => fail s!"`{fc.fname}`: immediate used as a pointer"

def offExpr (fc : FCtx) (a : Addr) (e : Nat) : M String := do
  unless a.offset % e == 0 && (a.index.isNone || a.scale % e == 0) do
    fail s!"`{fc.fname}`: internal error: an address is not a multiple of its element size"
  match a.index with
  | none => pure s!"{a.offset / e}ull"
  | some (.imm _ n) => pure s!"{((n * a.scale + a.offset) % 2 ^ 64) / e}ull"
  | some ix =>
    let i := s!"(clv_u64){opnd fc ix}"
    let i := if a.scale / e == 1 then i else s!"{i} * {a.scale / e}ull"
    pure (if a.offset == 0 then i else s!"{i} + {a.offset / e}ull")

def addrExpr (fc : FCtx) (a : Addr) : M (String × PTy) := do
  let p ← ptyOf fc a.base
  let off ← offExpr fc a p.elem
  pure ((if off == "0ull" then opnd fc a.base else s!"({opnd fc a.base} + ({off}))"), p)

def loadExpr (fc : FCtx) (w : W) (a : Addr) : M String := do
  let p ← ptyOf fc a.base
  let baseName : String := match a.base with
    | .local b => match fc.roots[b]? with
      | some (.stack fn da) =>
        if fn == fc.fname && fc.sharedAllocas.contains da then s!"m{da}" else opnd fc a.base
      | _ => opnd fc a.base
    | _ => opnd fc a.base
  if p.elem == w.bytes then
    pure s!"{baseName}[{← offExpr fc a p.elem}]"
  else if p.elem == 1 then
    modify fun s => { s with usesBytes := true }
    pure s!"clv_ld{w.bits}({(← addrExpr fc a).1})"
  else fail s!"`{fc.fname}`: internal error: load of {w} from elements of {p.elem} bytes"

def storeStmt (fc : FCtx) (w : W) (a : Addr) (v : String) : M String := do
  let p ← ptyOf fc a.base
  let v := if w == .w1 then s!"(({v}) & 1u)" else v
  if p.elem == w.bytes then
    pure s!"{opnd fc a.base}[{← offExpr fc a p.elem}] = ({elemTy p.elem})({v});"
  else if p.elem == 1 then
    modify fun s => { s with usesBytes := true }
    pure s!"clv_st{w.bits}({(← addrExpr fc a).1}, {v});"
  else fail s!"`{fc.fname}`: internal error: store of {w} to elements of {p.elem} bytes"

/-- Is `a` in a writable chunk of a kernel with a warp per iteration? Every lane computes
the same values there, so lane 0 alone writes, between warp barriers that order the write
after every lane's earlier reads and before their later ones (`Flow.GpuWarp`). -/
def lanedChunk (fc : FCtx) (a : Addr) : Bool :=
  match a.base with
  | .local b => match fc.roots[b]? with
    | some (.buf k) => fc.lanedChunks.contains k
    | _ => false
  | .imm .. => false

def emitWrite (fc : FCtx) (ind : String) (a : Addr) (stmt : String) : M Unit :=
  if lanedChunk fc a then
    emit s!"{ind}__syncwarp(); if ((threadIdx.x & 31u) == 0u) \{ {stmt} } __syncwarp();"
  else emit s!"{ind}{stmt}"

/-- The CUDA expression of a `Flow.GpuWarp` builtin applied to `args`. -/
def gpuBuiltin? (callee : String) (args : List String) : Option String :=
  if callee == GpuWarp.laneName then some "(threadIdx.x & 31u)"
  else if callee == GpuWarp.syncName then some "__syncwarp()"
  else if [W.w32, W.w64].any (GpuWarp.shflDownName · == callee) then
    some s!"__shfl_down_sync(0xffffffffu, {args[0]!}, {args[1]!})"
  else if [W.w32, W.w64].any (GpuWarp.shflName · == callee) then
    some s!"__shfl_sync(0xffffffffu, {args[0]!}, {args[1]!})"
  else none

def cmpOp : BinOp → String
  | .eq => "==" | .ne => "!=" | .ult | .slt => "<" | .ule | .sle => "<=" | .ugt | .sgt => ">"
  | _ => ">="

def sTyOf (t : String) : String := if t == "clv_u64" then "clv_i64" else "clv_i32"

def binExpr (fc : FCtx) (op : BinOp) (w : W) (a b : Operand) : M String := do
  let t ← liftM (m := Except String) (bvTy fc.fname w)
  let x := opnd fc a
  let y := opnd fc b
  let bits := w.bits
  let sh := match b with
    | .imm _ n => s!"{n % bits}u"
    | _ => s!"((clv_u32){y} & {bits - 1}u)"
  match op with
  | .add => pure s!"{x} + {y}"
  | .sub => pure s!"{x} - {y}"
  | .mul => pure s!"{x} * {y}"
  | .mulhiU =>
    if w == .w64 then pure s!"__umul64hi((clv_u64){x}, (clv_u64){y})"
    else pure s!"__umulhi((clv_u32){x}, (clv_u32){y})"
  | .mulhiS =>
    if w == .w64 then pure s!"(clv_u64)__mul64hi((clv_i64){x}, (clv_i64){y})"
    else pure s!"(clv_u32)__mulhi((clv_i32){x}, (clv_i32){y})"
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
    if w == .w32 then
      pure s!"__funnelshift_l((clv_u32){x}, (clv_u32){x}, {sh})"
    else
      match b with
      | .imm _ n =>
        let k := n % 64
        if k == 0 then pure s!"(clv_u64){x}"
        else pure s!"(((clv_u64){x} << {k}u) | ((clv_u64){x} >> {64 - k}u))"
      | _ =>
        modify fun s => { s with usesRot64 := true }
        pure s!"clv_rotl64((clv_u64){x}, (clv_u32){y})"
  | .rotr =>
    if w == .w32 then
      pure s!"__funnelshift_r((clv_u32){x}, (clv_u32){x}, {sh})"
    else
      match b with
      | .imm _ n =>
        let k := n % 64
        if k == 0 then pure s!"(clv_u64){x}"
        else pure s!"(((clv_u64){x} >> {k}u) | ((clv_u64){x} << {64 - k}u))"
      | _ =>
        modify fun s => { s with usesRot64 := true }
        pure s!"clv_rotr64((clv_u64){x}, (clv_u32){y})"
  | c => pure s!"{x} {cmpOp c} {y}"

partial def labelsOf (is : List Inst) : List String × List String :=
  (flat is).foldl (fun (d, u) i => match i with
    | .block l _ | .loop l _ => (l :: d, u)
    | .br l | .brIf _ l => (d, l :: u)
    | _ => (d, u)) ([], [])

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

/-- Emit a float primitive in CUDA C++ (native IEEE-754 F32 and F64, plus FastF32). -/
def floatExpr (fc : FCtx) (d : LocalId) (fp : FloatPrim) (args : List Operand) : M String := do
  let a := args.map (opnd fc)
  let t ← opTy fc (.local d)
  let f32 (k : Nat) : String := s!"__uint_as_float((clv_u32){a[k]!})"
  let f64 (k : Nat) : String := s!"__longlong_as_double((clv_i64){a[k]!})"
  let b32 (e : String) : String := s!"__float_as_uint({e})"
  let b64 (e : String) : String := s!"(clv_u64)__double_as_longlong({e})"
  let fIn (w : W) (k : Nat) : String := if w == .w32 then f32 k else f64 k
  let fOut (w : W) (e : String) : String := if w == .w32 then b32 e else b64 e
  let err (msg : String) : M String :=
    liftM (m := Except String) (profileErr fc.pos fc.what s!"{msg} (in `{fc.fname}`)")
  let rhs : String ← match fp with
    -- FastF32: native FP32 with hardware FMA contraction and fast divide
    | .fast (.add .w32) => pure (b32 s!"({f32 0} + {f32 1})")
    | .fast (.sub .w32) => pure (b32 s!"({f32 0} - {f32 1})")
    | .fast (.mul .w32) => pure (b32 s!"({f32 0} * {f32 1})")
    | .fast (.div .w32) => pure (b32 s!"__fdividef({f32 0}, {f32 1})")
    | .fast (.sqrt .w32) => pure (b32 s!"sqrtf({f32 0})")
    | .fast (.rsqrt .w32) => pure (b32 s!"rsqrtf({f32 0})")
    | .fast (.fma .w32) => pure (b32 s!"fmaf({f32 0}, {f32 1}, {f32 2})")
    | .fast (.cmp op .w32) => pure s!"({t})({f32 0} {FCmp.cOp op} {f32 1})"
    | .fast (.neg .w32) => pure s!"(clv_u32){a[0]!} ^ 0x80000000u"
    | .fast (.abs .w32) => pure s!"(clv_u32){a[0]!} & 0x7fffffffu"
    | .fast p => err s!"the fast float primitive `{p.name}` has no CUDA form"
    | .relabel w => pure (if w == .w32 then s!"(clv_u32){a[0]!}" else s!"(clv_u64){a[0]!}")
    -- Exact IEEE-754 F32 and F64: explicit `_rn` intrinsics prevent unintended FMA
    -- contraction even under default NVRTC/nvcc flags, and keep subnormals intact
    | .add .w32 => pure (b32 s!"__fadd_rn({f32 0}, {f32 1})")
    | .sub .w32 => pure (b32 s!"__fsub_rn({f32 0}, {f32 1})")
    | .mul .w32 => pure (b32 s!"__fmul_rn({f32 0}, {f32 1})")
    | .div .w32 => pure (b32 s!"__fdiv_rn({f32 0}, {f32 1})")
    | .sqrt .w32 => pure (b32 s!"__fsqrt_rn({f32 0})")
    | .fma .w32 => pure (b32 s!"fmaf({f32 0}, {f32 1}, {f32 2})")
    | .add .w64 => pure (b64 s!"__dadd_rn({f64 0}, {f64 1})")
    | .sub .w64 => pure (b64 s!"__dsub_rn({f64 0}, {f64 1})")
    | .mul .w64 => pure (b64 s!"__dmul_rn({f64 0}, {f64 1})")
    | .div .w64 => pure (b64 s!"__ddiv_rn({f64 0}, {f64 1})")
    | .sqrt .w64 => pure (b64 s!"__dsqrt_rn({f64 0})")
    | .fma .w64 => pure (b64 s!"fma({f64 0}, {f64 1}, {f64 2})")
    | .add w | .sub w | .mul w | .div w | .sqrt w | .rsqrt w | .fma w =>
      err s!"unsupported float width {w}"
    | .neg w =>
      if w == .w32 then pure s!"(clv_u32){a[0]!} ^ 0x80000000u"
      else pure s!"(clv_u64){a[0]!} ^ 0x8000000000000000ull"
    | .abs w =>
      if w == .w32 then pure s!"(clv_u32){a[0]!} & 0x7fffffffu"
      else pure s!"(clv_u64){a[0]!} & 0x7fffffffffffffffull"
    | .cmp op w =>
      pure s!"({t})({fIn w 0} {FCmp.cOp op} {fIn w 1})"
    | .cvt s dst =>
      if s == .w32 && dst == .w64 then pure (b64 s!"(double){f32 0}")
      else pure (b32 s!"(float){f64 0}")
    | .ofInt sg sw dw =>
      let src := match sg, sw with
        | true, .w8 => s!"(clv_i8)(clv_u32){a[0]!}"
        | true, .w16 => s!"(clv_i16)(clv_u32){a[0]!}"
        | true, .w32 => s!"(clv_i32)(clv_u32){a[0]!}"
        | true, _ => s!"(clv_i64)(clv_u64){a[0]!}"
        | false, .w8 => s!"((clv_u32){a[0]!} & 0xffu)"
        | false, .w16 => s!"((clv_u32){a[0]!} & 0xffffu)"
        | false, .w64 => s!"(clv_u64){a[0]!}"
        | false, _ => s!"(clv_u32){a[0]!}"
      let dstTy := if dw == .w32 then "float" else "double"
      pure (fOut dw s!"({dstTy})({src})")
    | .toInt sg sw dw =>
      let it := if dw == .w64 then (if sg then "clv_i64" else "clv_u64")
                else (if sg then "clv_i32" else "clv_u32")
      let x := fIn sw 0
      pure s!"({FloatPrim.rangeC sg sw dw x} ? ({t})({it})({x}) : ({t})0)"
    | .toIntOk sg sw dw =>
      pure s!"({t})({FloatPrim.rangeC sg sw dw (fIn sw 0)})"
    | .toBits w =>
      if w == .w32 then
        pure s!"(((clv_u32){a[0]!} & 0x7fffffffu) > 0x7f800000u) ? 0x7fc00000u : (clv_u32){a[0]!}"
      else
        pure s!"(((clv_u64){a[0]!} & 0x7fffffffffffffffull) > 0x7ff0000000000000ull) ? 0x7ff8000000000000ull : (clv_u64){a[0]!}"
    | .fromBits w =>
      pure (if w == .w32 then s!"(clv_u32){a[0]!}" else s!"(clv_u64){a[0]!}")
  let rhs := match fp with
    | .toInt _ _ dw => if dw == W.w8 || dw == W.w16 then s!"({t})(({rhs}) & {dw.mask}u)" else rhs
    | _ => rhs
  pure rhs

/-- Pure, non-trapping instruction that can be scheduled before a carry chain. Returns
`(writtenLocal, readLocals, isLoad)`. -/
def pureScalarInfo : Inst → Option (LocalId × List LocalId × Bool)
  | .bin d op _ a b =>
    match op with
    | .udiv | .urem | .sdiv | .srem => none
    | _ => some (d, opLocals a ++ opLocals b, false)
  | .not d _ a | .zext d _ _ a | .trunc d _ _ a | .sext d _ _ a | .mov d a =>
    some (d, opLocals a, false)
  | .select d _ c a b => some (d, opLocals c ++ opLocals a ++ opLocals b, false)
  | .load d _ a => some (d, addrLocals a, true)
  | _ => none

/-- Try to fuse a multi-limb 64-bit `addCarry` or `subBorrow` chain (up to 8 limbs) into a
single hardware PTX carry-flag chain (`add.cc.u64` / `addc.cc.u64` or `sub.cc.u64` /
`subc.cc.u64`), scheduling independent loads/ALU ops before the chain and dependent stores
into scalar temps after it. Returns `some (isSub, pre, chain, post, tail)` when at least
2 links are fused. -/
def tryCarryChain (fc : FCtx) (is : List Inst) :
    Option (Bool × List Inst × List (LocalId × LocalId × Operand × Operand) × List Inst × List Inst) :=
  let isImmZero (o : Operand) : Bool := match o with | .imm _ 0 => true | _ => false
  let singleUseCarry (id : LocalId) : Bool :=
    ((fc.locals[id]?.map (!·.mutable)).getD false) && fc.useCounts.getD id 0 == 1
  let start? : Option (Bool × LocalId × LocalId × Operand × Operand × List Inst) :=
    match is with
    | .prim [s0, c0] (.scalar (.addCarry .w64)) [a0, b0, .imm _ 0] :: rest =>
      if !(isImmZero a0 && isImmZero b0) && s0 != c0 && singleUseCarry c0 then
        some (false, s0, c0, a0, b0, rest)
      else none
    | .prim [s0, c0] (.scalar (.subBorrow .w64)) [a0, b0, .imm _ 0] :: rest =>
      if !isImmZero b0 && s0 != c0 && singleUseCarry c0 then
        some (true, s0, c0, a0, b0, rest)
      else none
    | _ => none
  match start? with
  | none => none
  | some (isSub, s0, c0, a0, b0, rest0) => Id.run do
    let insAll (st : Std.HashSet LocalId) (xs : List LocalId) : Std.HashSet LocalId :=
      xs.foldl (fun h x => h.insert x) st
    let hasAny (st : Std.HashSet LocalId) (xs : List LocalId) : Bool :=
      xs.any (st.contains ·)
    let mut pre : Array Inst := #[]
    let mut chain : Array (LocalId × LocalId × Operand × Operand) := #[(s0, c0, a0, b0)]
    let mut post : Array Inst := #[]
    let mut afterRegs : Std.HashSet LocalId := insAll {} [s0, c0]
    let mut chainInputs : Std.HashSet LocalId := insAll {} (opLocals a0 ++ opLocals b0)
    let mut postInputs : Std.HashSet LocalId := {}
    let mut liveCarry : LocalId := c0
    let mut best : Option (List Inst × List (LocalId × LocalId × Operand × Operand) × List Inst × List Inst) := none
    let mut cur := rest0
    while !cur.isEmpty && chain.size < 8 do
      let ins := cur.head!
      let next := cur.tail
      let matchedLink? : Option (LocalId × LocalId × Operand × Operand) :=
        match isSub, ins with
        | false, .prim [s', c'] (.scalar (.addCarry .w64)) [a', b', .local lc] =>
          if lc == liveCarry then some (s', c', a', b') else none
        | true, .prim [s', c'] (.scalar (.subBorrow .w64)) [a', b', .local lc] =>
          if lc == liveCarry then some (s', c', a', b') else none
        | _, _ => none
      if let some (s', c', a', b') := matchedLink? then
        let inOps := opLocals a' ++ opLocals b'
        if s' != c' && !hasAny afterRegs inOps &&
           !afterRegs.contains s' && !afterRegs.contains c' &&
           !chainInputs.contains s' && !chainInputs.contains c' &&
           !postInputs.contains s' && !postInputs.contains c' then
          chain := chain.push (s', c', a', b')
          afterRegs := insAll afterRegs [s', c']
          chainInputs := insAll chainInputs inOps
          best := some (pre.toList, chain.toList, post.toList, next)
          if singleUseCarry c' then
            liveCarry := c'
            cur := next
          else
            break
        else
          break
      else if let some (d, rs, isLoad) := pureScalarInfo ins then
        if rs.contains liveCarry then
          break
        else if !hasAny afterRegs rs &&
                !afterRegs.contains d && !chainInputs.contains d && !postInputs.contains d then
          pre := pre.push ins
          cur := next
        else if !isLoad && !postInputs.contains d && !chainInputs.contains d then
          post := post.push ins
          afterRegs := afterRegs.insert d
          postInputs := insAll postInputs rs
          cur := next
        else
          break
      else
        break
    match best with
    | some (p, ch, q, tl) => some (isSub, p, ch, q, tl)
    | none => none

/-- Emit a fused multi-limb 64-bit PTX carry/borrow chain (`chain.length ≥ 2`). -/
def emitCarryChain (fc : FCtx) (ind : String) (isSub : Bool)
    (chain : List (LocalId × LocalId × Operand × Operand)) : M Unit := do
  let k := chain.length
  let lastCo := (chain.getLast!).2.1
  let needCo := fc.useCounts.getD lastCo 0 > 0
  let isImmZero (o : Operand) : Bool := match o with | .imm _ 0 => true | _ => false
  let mut outs : Array String := #[]
  for (s, _, _, _) in chain do
    outs := outs.push s!"\"=&l\"(l{s})"
  if needCo then
    outs := outs.push s!"\"=r\"(l{lastCo})"
  let mut ins : Array String := #[]
  let mut nextSlot : Nat := outs.size
  let mut ptx : Array String := #[]
  for ((_, _, a, b), j) in chain.zipIdx do
    let isLast := j + 1 == k
    let (pa, pb) ← do
      if !isSub && isImmZero a && !isImmZero b then
        -- Commute `0 + b` -> `b + 0` so literal `0` sits in operand 2
        let sb := s!"%{nextSlot}"
        nextSlot := nextSlot + 1
        ins := ins.push s!"\"l\"((clv_u64){opnd fc b})"
        pure (sb, "0")
      else
        let sa := s!"%{nextSlot}"
        nextSlot := nextSlot + 1
        ins := ins.push s!"\"l\"((clv_u64){opnd fc a})"
        if isImmZero b then
          pure (sa, "0")
        else
          let sb := s!"%{nextSlot}"
          nextSlot := nextSlot + 1
          ins := ins.push s!"\"l\"((clv_u64){opnd fc b})"
          pure (sa, sb)
    let op :=
      if j == 0 then
        if isSub then "sub.cc.u64" else "add.cc.u64"
      else if isLast && !needCo then
        if isSub then "subc.u64" else "addc.u64"
      else
        if isSub then "subc.cc.u64" else "addc.cc.u64"
    ptx := ptx.push s!"{op} %{j}, {pa}, {pb};"
  if needCo then
    if isSub then
      ptx := ptx.push s!"subc.u32 %{k}, 0, 0; neg.s32 %{k}, %{k};"
    else
      ptx := ptx.push s!"addc.u32 %{k}, 0, 0;"
  let ptxStr := " ".intercalate ptx.toList
  let outStr := ", ".intercalate outs.toList
  let inStr := ", ".intercalate ins.toList
  emit s!"{ind}asm(\"{ptxStr}\" : {outStr} : {inStr});"

/-- Fused 64-bit multi-limb multiply-accumulate row (`T + A * B`) eligible for 32-bit PTX
`mad.lo.cc.u32` / `madc.hi.cc.u32` emission. -/
structure MulRowInfo where
  pre    : List Inst
  mult   : Operand
  /-- `(out_j, t_j, a_j)` for `j = 0 .. K-1` (`out_0` is the low limb of chain 1, `out_{1..K-1}` from chain 2). -/
  limbs  : List (LocalId × Operand × Operand)
  outTop : LocalId
  tTop   : Operand
  post   : List Inst
  tail   : List Inst

/-- Resolve a local through single-assignment `mov` aliases accumulated inside `pre`. -/
private def resolveOp (aliases : Std.HashMap LocalId Operand) (o : Operand) : Operand :=
  match o with
  | .local id =>
    let rec go (fuel : Nat) (cur : LocalId) : Operand :=
      match fuel with
      | 0 => .local cur
      | fuel + 1 =>
        match aliases[cur]? with
        | some (.local nxt) => go fuel nxt
        | some imm => imm
        | none => .local cur
    go 8 id
  | imm => imm

/-- Recognize two consecutive 64-bit `addCarry` chains forming a full multi-limb multiply-accumulate
row `(u_0, u_1, ..., u_K) = (t_0, ..., t_{K-1}, tTop) + (a_0, ..., a_{K-1}) * b`, as generated by
`PastaField.mul` (SOS and CIOS), `PastaField.round`, `MontField`, and `X25519`. -/
def tryMulRow (fc : FCtx) (is : List Inst) : Option MulRowInfo := do
  -- Scan past pure scalar setup before chain 1 (e.g. `l138 = l615; l140 = l139 * l23; ...`)
  let (lead, rest1) := Id.run do
    let mut acc : Array Inst := #[]
    let mut cur := is
    while !cur.isEmpty && acc.size < 32 do
      match cur.head! with
      | .prim [_, _] (.scalar (.addCarry .w64)) [_, _, .imm _ 0] => break
      | ins =>
        if (pureScalarInfo ins).isSome then
          acc := acc.push ins
          cur := cur.tail
        else
          break
    pure (acc.toList, cur)
  let (false, pre1, ch1, post1, tl1) ← tryCarryChain fc rest1 | none
  let k := ch1.length - 1
  if k < 2 || k > 6 then none
  -- Scan past pure scalar setup before chain 2 (e.g. `mulhiU`s for chain 2)
  let (mid, rest2) := Id.run do
    let mut acc : Array Inst := #[]
    let mut cur := tl1
    while !cur.isEmpty && acc.size < 32 do
      match cur.head! with
      | .prim [_, _] (.scalar (.addCarry .w64)) [_, _, .imm _ 0] => break
      | ins =>
        if (pureScalarInfo ins).isSome then
          acc := acc.push ins
          cur := cur.tail
        else
          break
    pure (acc.toList, cur)
  let (false, pre2, ch2, post2, tl2) ← tryCarryChain fc rest2 | none
  if ch2.length != k then none
  -- Final carry outs of both chains must be unused
  let lastCo1 := (ch1.getLast!).2.1
  let lastCo2 := (ch2.getLast!).2.1
  if fc.useCounts.getD lastCo1 0 != 0 || fc.useCounts.getD lastCo2 0 != 0 then none
  -- Build def maps over `lead ++ pre1 ++ mid ++ pre2`
  let allPre := lead ++ pre1 ++ mid ++ pre2
  -- The row is one `asm`, printed after `mid ++ pre2` and before `post1`. In source order chain 1
  -- and `post1` come before `mid ++ pre2`, and `post1` before chain 2, so none of what trades
  -- places may touch what the other writes.
  let toSet (xs : List LocalId) : Std.HashSet LocalId := xs.foldl (·.insert ·) {}
  let disjoint (s : Std.HashSet LocalId) (xs : List LocalId) : Bool := !xs.any s.contains
  let (midReads, midWrites) := usesDefs (mid ++ pre2)
  let midWriteSet := toSet midWrites
  let (post1Reads, post1Writes) := usesDefs post1
  let ch1Defs := ch1.flatMap fun (s, c, _, _) => [s, c]
  let ch2Defs := toSet (ch2.flatMap fun (s, c, _, _) => [s, c])
  unless disjoint (toSet midReads) (ch1Defs ++ post1Writes) &&
      disjoint midWriteSet (ch1Defs ++ post1Reads ++ post1Writes) do none
  -- Which `post1` writes are immediately overwritten by `post2`?
  let post2WriteSet : Std.HashSet LocalId := toSet (usesDefs post2).2
  let post1Kept := post1.filter fun ins =>
    match ins with
    | .mov d _ => !post2WriteSet.contains d
    | _ => true
  let (post1KeptReads, post1KeptWrites) := usesDefs post1Kept
  let post1KeptReadSet : Std.HashSet LocalId := toSet post1KeptReads
  unless disjoint ch2Defs (post1KeptReads ++ post1KeptWrites) do none
  -- A dropped copy must have no reader left: neither in `post1` nor in `post2` before its new value
  let dropped := post1.filterMap fun
    | .mov d _ => if post2WriteSet.contains d then some d else none
    | _ => none
  unless disjoint post1KeptReadSet dropped do none
  let mut stale := toSet dropped
  for ins in post2 do
    let (rs, ws) := usesDefs [ins]
    unless disjoint stale rs do none
    stale := ws.foldl (·.erase ·) stale
  -- Check that `lead ++ pre1 ++ mid ++ pre2` defines each local at most once
  let mut defCount : Std.HashMap LocalId Nat := {}
  for ins in allPre do
    if let some (d, _, _) := pureScalarInfo ins then
      defCount := defCount.insert d (defCount.getD d 0 + 1)
  let isSingleDef (id : LocalId) : Bool :=
    ((fc.locals[id]?.map (!·.mutable)).getD false) && defCount.getD id 0 == 1
  -- Track aliases (including duplicate pure loads from the exact same address in `allPre`),
  -- mul, mulhiU (plus power-of-2 shl/lshr as virtual mul/mulhiU!)
  let mut aliases : Std.HashMap LocalId Operand := {}
  let mut loadSeen : List (W × Addr × LocalId) := []
  let mut muls : Std.HashMap LocalId (Operand × Operand) := {}
  let mut mulhis : Std.HashMap LocalId (Operand × Operand) := {}
  for ins in allPre do
    match ins with
    | .mov d s => if isSingleDef d then aliases := aliases.insert d s
    | .load d w a =>
      if isSingleDef d then
        match loadSeen.find? (fun (w', a', _) => w' == w && a' == a) with
        | some (_, _, prev) => aliases := aliases.insert d (.local prev)
        | none => loadSeen := (w, a, d) :: loadSeen
    | .bin d .mul .w64 x y => if isSingleDef d then muls := muls.insert d (x, y)
    | .bin d .mulhiU .w64 x y => if isSingleDef d then mulhis := mulhis.insert d (x, y)
    | .bin d .shl .w64 x (.imm .w64 sh) =>
      if isSingleDef d && sh > 0 && sh < 64 then
        muls := muls.insert d (x, .imm .w64 (2 ^ sh))
    | .bin d .lshr .w64 x (.imm .w64 sh) =>
      if isSingleDef d && sh > 0 && sh < 64 then
        mulhis := mulhis.insert d (x, .imm .w64 (2 ^ (64 - sh)))
    | _ => pure ()
  let res (o : Operand) : Operand := resolveOp aliases o
  let isZero (o : Operand) : Bool := match o with | .imm _ 0 => true | _ => false
  -- Match ch1[0..k-1] and ch2[0..k-1]
  let (hi0, _, topA, topB) := ch1[k]!
  let (uK, _, last2A, last2B) := ch2[k - 1]!
  -- Last link of chain 2 must be `(hi0, 0)` or `(0, hi0)`
  let hi0Ok := (last2A == .local hi0 && isZero last2B) || (last2B == .local hi0 && isZero last2A)
  if !hi0Ok || fc.useCounts.getD hi0 0 != 1 then none
  -- Helper: check if operand `o` is a single-use mul/mulhiU and return its `(x, y)` resolved
  let getMul (o : Operand) : Option (LocalId × Operand × Operand) :=
    match o with
    | .local id =>
      if fc.useCounts.getD id 0 == 1 then
        (muls[id]?).map fun (x, y) => (id, res x, res y)
      else none
    | _ => none
  let getMulhi (o : Operand) : Option (LocalId × Operand × Operand) :=
    match o with
    | .local id =>
      if fc.useCounts.getD id 0 == 1 then
        (mulhis[id]?).map fun (x, y) => (id, res x, res y)
      else none
    | _ => none
  let samePair (x1 y1 x2 y2 : Operand) : Bool :=
    (x1 == x2 && y1 == y2) || (x1 == y2 && y1 == x2)
  -- For each lane j in 0..k-1, match lo-product in ch1[j] with hi-product in ch2[j] (or ch1[k] for j = k-1)
  let mut consumed : Std.HashSet LocalId := {}
  let mut rawPairs : Array (LocalId × Operand × Option (Operand × Operand)) := #[]
  let mut tTopOp : Operand := .imm .w64 0
  for j in [: k] do
    let (sj, _, a1, b1) := ch1[j]!
    let (outJ, hiOpOpt) : LocalId × Option (Operand × Operand) ← do
      if j + 1 < k then
        -- `s_{j+1}` (computed at ch1[j+1]) feeds ch2[j]; wait: match ch1[j]'s mul with ch2[j]'s mulhi!
        -- First verify ch2[j] adds `s_{j+1}` and `hi_j`
        let (sNext, _, _, _) := ch1[j + 1]!
        let (_, _, c2a, c2b) := ch2[j]!
        -- `sNext` must only be used in ch2[j] (and possibly overwritten dead movs in post1!)
        if post1KeptReadSet.contains sNext then none
        let deadMoves := post1.foldl (fun acc ins => match ins with
          | .mov d (.local s) => if post2WriteSet.contains d && s == sNext then acc + 1 else acc
          | _ => acc) 0
        if fc.useCounts.getD sNext 0 != 1 + deadMoves then none
        let hiOp ←
          if c2a == .local sNext then some c2b
          else if c2b == .local sNext then some c2a
          else none
        let hiPair ←
          if isZero hiOp then some none
          else match getMulhi hiOp with
            | some (hid, hx, hy) =>
              consumed := consumed.insert hid
              some (some (hx, hy))
            | none => none
        pure (if j == 0 then sj else (ch2[j - 1]!).1, hiPair)
      else
        -- j == k - 1: high half sits in ch1[k] `(topA, topB)` alongside `tTop`
        let (hiPair, tTop) ←
          if let some (hid, hx, hy) := getMulhi topA then
            consumed := consumed.insert hid
            some (some (hx, hy), res topB)
          else if let some (hid, hx, hy) := getMulhi topB then
            consumed := consumed.insert hid
            some (some (hx, hy), res topA)
          else if isZero topA then
            some (none, res topB)
          else if isZero topB then
            some (none, res topA)
          else none
        tTopOp := tTop
        pure ((ch2[j - 1]!).1, hiPair)
    -- Match lo product in ch1[j] `(a1, b1)` against `hiOpOpt`
    match hiOpOpt with
    | none =>
      -- Zero multiplicand limb: one of (a1, b1) must be 0
      if isZero b1 then rawPairs := rawPairs.push (outJ, res a1, none)
      else if isZero a1 then rawPairs := rawPairs.push (outJ, res b1, none)
      else none
    | some (hx, hy) =>
      if let some (mid_, mx, my) := getMul b1 then
        if samePair mx my hx hy then
          consumed := consumed.insert mid_
          rawPairs := rawPairs.push (outJ, res a1, some (mx, my))
        else none
      else if let some (mid_, mx, my) := getMul a1 then
        if samePair mx my hx hy then
          consumed := consumed.insert mid_
          rawPairs := rawPairs.push (outJ, res b1, some (mx, my))
        else none
      else none
  -- Find a common multiplier `mult` shared across all non-zero `(mx, my)` pairs
  let nonZeroPairs := rawPairs.toList.filterMap (·.2.2)
  if nonZeroPairs.length < 2 then none
  let (cand1, cand2) := nonZeroPairs.head!
  let commonMult? : Option Operand :=
    let ok (m : Operand) : Bool := nonZeroPairs.all fun (x, y) => x == m || y == m
    if ok cand2 then some cand2
    else if ok cand1 then some cand1
    else none
  let mult ← commonMult?
  -- Reject immediate common multiplier (not useful and needs reg)
  match mult with
  | .imm .. => none
  | .local _ => pure ()
  let mut limbs : Array (LocalId × Operand × Operand) := #[]
  for (outJ, tJ, pair?) in rawPairs do
    let aJ := match pair? with
      | none => .imm .w64 0
      | some (x, y) => if y == mult then x else y
    limbs := limbs.push (outJ, tJ, aJ)
  -- Safety: ensure outputs do not alias any input local, and no two live outputs are the same local
  let outLocals := (limbs.toList.map (·.1) ++ [uK]).filter (fc.useCounts.getD · 0 > 0)
  let inLocals := opLocals mult ++ opLocals tTopOp ++
    limbs.toList.flatMap fun (_, tJ, aJ) => opLocals tJ ++ opLocals aJ
  if outLocals.any (inLocals.contains ·) then none
  if outLocals.eraseDups.length != outLocals.length then none
  -- Check that `allPre` does not overwrite any `inLocals` after it was resolved, and filter out consumed mul/mulhiU
  -- Also ensure `tJ` / `aJ` / `mult` / `tTopOp` locals are not mutated by later insts in `allPre`
  let mut preKept : Array Inst := #[]
  let mut preMutated : Std.HashSet LocalId := {}
  for ins in allPre do
    match pureScalarInfo ins with
    | some (d, _, _) =>
      if consumed.contains d then continue
      preKept := preKept.push ins
      if (fc.locals[d]?.map (·.mutable)).getD false then
        preMutated := preMutated.insert d
    | none => preKept := preKept.push ins
  if inLocals.any (preMutated.contains ·) then none
  -- Make sure `preKept` has no references to consumed mul/mulhiU outputs
  let (pkReads, _) := usesDefs preKept.toList
  if pkReads.any (consumed.contains ·) then none
  some { pre := preKept.toList, mult, limbs := limbs.toList, outTop := uK, tTop := tTopOp,
         post := post1Kept ++ post2, tail := tl2 }

private inductive PtxAtom where
  | imm (v : Nat)
  | reg (name : String)
  deriving Inhabited

/-- Emit a fused 32-bit PTX `mad.lo.cc.u32` / `madc.hi.cc.u32` multi-limb multiply-accumulate row.
Exact modulo `2^(64*(K+1))` for all 64-bit inputs (including `0xFFFFFFFFFFFFFFFF`). -/
def emitMulRow (fc : FCtx) (ind : String) (row : MulRowInfo) : M Unit := do
  let k := row.limbs.length
  let n32 := 2 * k
  let isZ (o : Operand) : Bool := match o with | .imm _ 0 => true | _ => false
  let allTZero := row.limbs.all (isZ ·.2.1) && isZ row.tTop
  -- Build output constraints
  let mut outs : Array String := #[]
  let mut outSlots : Array (Option Nat) := #[]
  for (outJ, _, _) in row.limbs do
    if fc.useCounts.getD outJ 0 > 0 then
      outSlots := outSlots.push (some outs.size)
      outs := outs.push s!"\"=&l\"(l{outJ})"
    else
      outSlots := outSlots.push none
  if fc.useCounts.getD row.outTop 0 > 0 then
    outSlots := outSlots.push (some outs.size)
    outs := outs.push s!"\"=&l\"(l{row.outTop})"
  else
    outSlots := outSlots.push none
  if outs.isEmpty then return
  -- Build deduplicated input constraints for 64-bit locals
  let mut ins : Array String := #[]
  let mut inMap : Std.HashMap LocalId Nat := {}
  let mut nextSlot : Nat := outs.size
  let addIn (o : Operand) (ins : Array String) (inMap : Std.HashMap LocalId Nat) (nextSlot : Nat) :
      (Option Nat × Array String × Std.HashMap LocalId Nat × Nat) :=
    match o with
    | .imm .. => (none, ins, inMap, nextSlot)
    | .local id =>
      match inMap[id]? with
      | some s => (some s, ins, inMap, nextSlot)
      | none =>
        let s := nextSlot
        (some s, ins.push s!"\"l\"((clv_u64)l{id})", inMap.insert id s, nextSlot + 1)
  let (bSlot?, ins', inMap', nextSlot') := addIn row.mult ins inMap nextSlot
  ins := ins'; inMap := inMap'; nextSlot := nextSlot'
  let mut tSlots : Array (Option Nat) := #[]
  let mut aSlots : Array (Option Nat) := #[]
  for (_, tJ, aJ) in row.limbs do
    let (ts, i1, m1, n1) := addIn tJ ins inMap nextSlot
    tSlots := tSlots.push ts
    let (as_, i2, m2, n2) := addIn aJ i1 m1 n1
    aSlots := aSlots.push as_
    ins := i2; inMap := m2; nextSlot := n2
  let (tTopSlot?, i3, m3, n3) := addIn row.tTop ins inMap nextSlot
  ins := i3; inMap := m3; nextSlot := n3
  -- Build PTX instructions inside `{ ... }` using even/odd 64-bit aligned accumulators `e` and `o`
  -- so ptxas fuses every (mad.lo.cc, madc.hi.cc) pair into a single hardware `IMAD.WIDE.U32(.X)`.
  let mut ptx : Array String := #[]
  let mut regs : Array String := #["b0", "b1", "oc"]
  for m in [: n32 + 2] do regs := regs.push s!"e{m}"
  for m in [: n32] do regs := regs.push s!"o{m}"
  -- Map each 32-bit `a_m` to either `PtxAtom.imm constVal` or `PtxAtom.reg regName`
  let mut a32 : Array PtxAtom := #[]
  let mut aUnpack : Array String := #[]
  let mut aRegIdx : Nat := 0
  for ((_, _, aJ), j) in row.limbs.zipIdx do
    match aJ with
    | .imm _ v =>
      let lo := v % (2 ^ 32)
      let hi := (v / (2 ^ 32)) % (2 ^ 32)
      a32 := a32.push (.imm lo)
      a32 := a32.push (.imm hi)
    | .local _ =>
      let rLo := s!"a{aRegIdx}"
      let rHi := s!"a{aRegIdx + 1}"
      aRegIdx := aRegIdx + 2
      regs := regs.push rLo
      regs := regs.push rHi
      a32 := a32.push (.reg rLo)
      a32 := a32.push (.reg rHi)
      aUnpack := aUnpack.push s!"mov.b64 \{{rLo}, {rHi}}, %{aSlots[j]!.get!};"
  ptx := ptx.push s!"\{ .reg .u32 {", ".intercalate regs.toList};"
  ptx := ptx.push s!"mov.b64 \{b0, b1}, %{bSlot?.get!};"
  for u in aUnpack do ptx := ptx.push u
  -- Unpack T[0..k-1] and tTop into e[0..n32+1] (unless allTZero)
  if !allTZero then
    for ((_, tJ, _), j) in row.limbs.zipIdx do
      match tJ with
      | .imm _ v =>
        ptx := ptx.push s!"mov.u32 e{2 * j}, {v % (2 ^ 32)};"
        ptx := ptx.push s!"mov.u32 e{2 * j + 1}, {(v / (2 ^ 32)) % (2 ^ 32)};"
      | .local _ =>
        ptx := ptx.push s!"mov.b64 \{e{2 * j}, e{2 * j + 1}}, %{tSlots[j]!.get!};"
    match row.tTop with
    | .imm _ v =>
      ptx := ptx.push s!"mov.u32 e{n32}, {v % (2 ^ 32)};"
      ptx := ptx.push s!"mov.u32 e{n32 + 1}, {(v / (2 ^ 32)) % (2 ^ 32)};"
    | .local _ =>
      ptx := ptx.push s!"mov.b64 \{e{n32}, e{n32 + 1}}, %{tTopSlot?.get!};"
  -- Helper: emit an aligned 64-bit pair `(d0, d1) += aOp * bReg (+ cin)` fusing to `IMAD.WIDE.U32(.X)`.
  let emitWideAdd (hasCin : Bool) (setCC : Bool) (d0 d1 bReg : String) (aOp : PtxAtom) : List String :=
    let cPfx := if hasCin then "c" else ""
    let ccSfx := if setCC then ".cc" else ""
    match aOp with
    | .imm 0 =>
      if !hasCin then []
      else [s!"addc.cc.u32 {d0}, {d0}, 0;", s!"addc{ccSfx}.u32 {d1}, {d1}, 0;"]
    | .imm 1 =>
      [s!"add{cPfx}.cc.u32 {d0}, {d0}, {bReg};", s!"addc{ccSfx}.u32 {d1}, {d1}, 0;"]
    | .imm v =>
      [s!"mad{cPfx}.lo.cc.u32 {d0}, {bReg}, {v}, {d0};",
       s!"madc.hi{ccSfx}.u32 {d1}, {bReg}, {v}, {d1};"]
    | .reg r =>
      [s!"mad{cPfx}.lo.cc.u32 {d0}, {bReg}, {r}, {d0};",
       s!"madc.hi{ccSfx}.u32 {d1}, {bReg}, {r}, {d1};"]
  let isAtomZero (a : PtxAtom) : Bool := match a with | .imm 0 => true | _ => false
  -- Pass 1: e[0..n32-1] += a_even * b0, carry into e[n32..n32+1]
  if allTZero then
    for j in [: k] do
      match a32[2 * j]! with
      | .imm 0 =>
        ptx := ptx.push s!"mov.u32 e{2 * j}, 0;"
        ptx := ptx.push s!"mov.u32 e{2 * j + 1}, 0;"
      | .imm 1 =>
        ptx := ptx.push s!"mov.u32 e{2 * j}, b0;"
        ptx := ptx.push s!"mov.u32 e{2 * j + 1}, 0;"
      | .imm v =>
        ptx := ptx.push s!"mul.lo.u32 e{2 * j}, b0, {v};"
        ptx := ptx.push s!"mul.hi.u32 e{2 * j + 1}, b0, {v};"
      | .reg r =>
        ptx := ptx.push s!"mul.lo.u32 e{2 * j}, b0, {r};"
        ptx := ptx.push s!"mul.hi.u32 e{2 * j + 1}, b0, {r};"
    ptx := ptx.push s!"mov.u32 e{n32}, 0;"
    ptx := ptx.push s!"mov.u32 e{n32 + 1}, 0;"
  else
    let mut started1 := false
    for j in [: k] do
      if !started1 && isAtomZero a32[2 * j]! then continue
      for s in emitWideAdd started1 true s!"e{2 * j}" s!"e{2 * j + 1}" "b0" a32[2 * j]! do
        ptx := ptx.push s
      started1 := true
    if started1 then
      if isZ row.tTop then
        ptx := ptx.push s!"addc.u32 e{n32}, 0, 0;"
        ptx := ptx.push s!"mov.u32 e{n32 + 1}, 0;"
      else
        ptx := ptx.push s!"addc.cc.u32 e{n32}, e{n32}, 0;"
        ptx := ptx.push s!"addc.u32 e{n32 + 1}, e{n32 + 1}, 0;"
    else if isZ row.tTop then
      ptx := ptx.push s!"mov.u32 e{n32}, 0;"
      ptx := ptx.push s!"mov.u32 e{n32 + 1}, 0;"
  -- Pass 2: o[0..n32-1] = a_odd * b0 (fresh aligned multiplies, zero carry chain)
  for j in [: k] do
    match a32[2 * j + 1]! with
    | .imm 0 =>
      ptx := ptx.push s!"mov.u32 o{2 * j}, 0;"
      ptx := ptx.push s!"mov.u32 o{2 * j + 1}, 0;"
    | .imm 1 =>
      ptx := ptx.push s!"mov.u32 o{2 * j}, b0;"
      ptx := ptx.push s!"mov.u32 o{2 * j + 1}, 0;"
    | .imm v =>
      ptx := ptx.push s!"mul.lo.u32 o{2 * j}, b0, {v};"
      ptx := ptx.push s!"mul.hi.u32 o{2 * j + 1}, b0, {v};"
    | .reg r =>
      ptx := ptx.push s!"mul.lo.u32 o{2 * j}, b0, {r};"
      ptx := ptx.push s!"mul.hi.u32 o{2 * j + 1}, b0, {r};"
  -- Pass 3: o[0..n32-1] += a_even * b1, carry out into oc
  let mut started3 := false
  for j in [: k] do
    if !started3 && isAtomZero a32[2 * j]! then continue
    for s in emitWideAdd started3 true s!"o{2 * j}" s!"o{2 * j + 1}" "b1" a32[2 * j]! do
      ptx := ptx.push s
    started3 := true
  if started3 then
    ptx := ptx.push "addc.u32 oc, 0, 0;"
  else
    ptx := ptx.push "mov.u32 oc, 0;"
  -- Pass 4: e[2..n32+1] += a_odd * b1 (aligned even pairs `(e2,e3)..(e_{n32},e_{n32+1})`)
  let mut started4 := false
  for j in [: k] do
    let isLast := j + 1 == k
    if !started4 && isAtomZero a32[2 * j + 1]! then continue
    for s in emitWideAdd started4 (!isLast) s!"e{2 * j + 2}" s!"e{2 * j + 3}" "b1" a32[2 * j + 1]! do
      ptx := ptx.push s
    started4 := true
  -- Pass 5: merge `e[1..n32] += o[0..n32-1]` and `e[n32+1] += oc`
  ptx := ptx.push "add.cc.u32 e1, e1, o0;"
  for m in [1 : n32] do
    ptx := ptx.push s!"addc.cc.u32 e{m + 1}, e{m + 1}, o{m};"
  ptx := ptx.push s!"addc.u32 e{n32 + 1}, e{n32 + 1}, oc;"
  -- Pack live 64-bit outputs
  for j in [: k + 1] do
    if let some sl := outSlots[j]! then
      ptx := ptx.push s!"mov.b64 %{sl}, \{e{2 * j}, e{2 * j + 1}};"
  ptx := ptx.push "}"
  let ptxStr := " ".intercalate ptx.toList
  let outStr := ", ".intercalate outs.toList
  let inStr := ", ".intercalate ins.toList
  emit s!"{ind}asm(\"{ptxStr}\" : {outStr} : {inStr});"

/-- Match a `gpuLoadTile` loop emitted by `Core.Elab.elabGpuLoadTile` (`clv$gpu_tile` counter). -/
def matchTileLoop (locals : Std.HashMap LocalId Local) (renv : Std.HashMap LocalId Root)
    (fname exitL lpL : String) (body : List Inst) : Option TileLoopInfo := do
  -- Head: `bin cmp .uge .w64 (.local k) (.imm .w64 countN) :: brIf (.local cmp') exitL :: rest`
  let (k, countN, rest) ← match body with
    | .bin c .uge .w64 (.local k) (.imm .w64 n) :: .brIf (.local c') l :: rest =>
      if c == c' && l == exitL && n > 0 then some (k, n, rest) else none
    | _ => none
  let kName := (locals[k]?.map (·.name)).getD ""
  unless kName.startsWith "clv$gpu_tile" do none
  if rest.length < 4 then none
  -- Tail: `[.bin k' .add .w64 (.local k'') (.imm .w64 1), .br lpL]`
  match rest.drop (rest.length - 2) with
  | [.bin k' .add .w64 (.local k'') (.imm .w64 1), .br l] =>
    unless k' == k && k'' == k && l == lpL do none
  | _ => none
  let mid := rest.take (rest.length - 2)
  -- Collect pure defs in `mid`
  let mut ultAvail : Std.HashMap LocalId Operand := {}
  let mut addOff : Std.HashMap LocalId Operand := {}
  let mut movs : Std.HashMap LocalId LocalId := {}
  for ins in mid do
    match ins with
    | .bin d .ult .w64 (.local a) b => if a == k then ultAvail := ultAvail.insert d b
    | .bin d .add .w64 a (.local b) => if b == k then addOff := addOff.insert d a
    | .bin d .add .w64 (.local a) b => if a == k then addOff := addOff.insert d b
    | .mov d (.local s) => movs := movs.insert d s
    | _ => pure ()
  -- Find the `ite (.local condId) thenB elseB` for `k < avail` and the final `store` into `dst[k]`
  let mut foundIte : Option (Operand × List Inst × List Inst) := none
  let mut foundStore : Option (LocalId × W × LocalId) := none
  for ins in mid do
    match ins with
    | .ite (.local cid) t e =>
      if let some av := ultAvail[cid]? then
        if foundIte.isNone then foundIte := some (av, t, e)
    | .store w { base := .local dstPtr, index := some (.local ix), scale, offset := 0 } (.local vLoc) =>
      if ix == k && scale == w.bytes then
        if let some (.stack fn dAlloca) := renv[dstPtr]? then
          if fn == fname && foundStore.isNone then
            foundStore := some (dAlloca, w, vLoc)
    | _ => pure ()
  let (availOp, thenB, elseB) ← foundIte
  let (dstAlloca, elemW, vStore) ← foundStore
  -- In `elseB`, verify `vStore` is assigned 0 (possibly via fromBits/relabel/mov)
  let mut zeroLocs : Std.HashSet LocalId := {}
  let mut elseOk := false
  for ins in flat elseB do
    match ins with
    | .mov d (.imm _ 0) => zeroLocs := zeroLocs.insert d
    | .mov d (.local s) => if zeroLocs.contains s then zeroLocs := zeroLocs.insert d
    | .prim [d] (.float (.fromBits _)) [.imm _ 0] => zeroLocs := zeroLocs.insert d
    | .prim [d] (.float (.relabel _)) [.local s] => if zeroLocs.contains s then zeroLocs := zeroLocs.insert d
    | _ => pure ()
  if zeroLocs.contains vStore then elseOk := true
  unless elseOk do none
  -- In `thenB`, find the `load lv w srcAddr` where `srcAddr` indexes `srcPtr` by `off + k`
  let mut thenAddOff := addOff
  let mut srcFound : Option (LocalId × Operand × LocalId) := none
  let mut thenMovs : Std.HashMap LocalId LocalId := {}
  for ins in flat thenB do
    match ins with
    | .bin d .add .w64 a (.local b) => if b == k then thenAddOff := thenAddOff.insert d a
    | .bin d .add .w64 (.local a) b => if a == k then thenAddOff := thenAddOff.insert d b
    | .load lv w { base := .local srcPtr, index := some (.local si), scale, offset := 0 } =>
      if w == elemW && scale == w.bytes then
        if let some offOp := thenAddOff[si]? then
          srcFound := some (srcPtr, offOp, lv)
    | .mov d (.local s) => thenMovs := thenMovs.insert d s
    | _ => pure ()
  let (srcPtr, offOp, lv) ← srcFound
  -- Verify `vStore` comes from `lv` in `thenB` (directly or via mov)
  let vMatches := vStore == lv || thenMovs[vStore]? == some lv || movs[vStore]? == some lv
  unless vMatches do none
  some { exitLabel := exitL, dstAlloca, srcPtr, offOp, availOp, countN, elemW }

private partial def collectTileCands (locals : Std.HashMap LocalId Local)
    (renv : Std.HashMap LocalId Root) (fname : String) (is : List Inst) : List TileLoopInfo :=
  is.flatMap fun i => match i with
    | .block l [.loop lp body] =>
      match matchTileLoop locals renv fname l lp body with
      | some tl => [tl]
      | none => collectTileCands locals renv fname body
    | .block _ body | .loop _ body => collectTileCands locals renv fname body
    | .ite _ t e => collectTileCands locals renv fname t ++ collectTileCands locals renv fname e
    | _ => []

/-- Where the threads of a block may part ways, for `analyzeSharedTiles`. -/
private structure Uniformity where
  /-- Locals whose value may differ between the threads. -/
  nu  : Std.HashSet LocalId
  /-- Tile loops (exit labels) that some threads may reach while others do not. -/
  bad : Std.HashSet String := {}

/-- Scan `is`, which only some threads run if `split`. Returns the places that a part of the
threads may have left for by the end: labels, and `none` for the function's end. Until such a
label's block closes, whatever follows is run by the remaining threads only; and if a loop can
be left that way, so is every iteration after the first. -/
private partial def scanNonUniform (candExits : Std.HashSet String) (ptys : Std.HashMap LocalId PTy)
    (split : Bool) (is : List Inst) : StateM Uniformity (List (Option String)) := do
  let mut left : List (Option String) := []
  for i in is do
    let split := split || !left.isEmpty
    let nu := (← get).nu
    let varies (ids : List LocalId) : Bool := split || ids.any nu.contains
    let define (ds : List LocalId) (v : Bool) : StateM Uniformity Unit :=
      if v then modify fun s => { s with nu := ds.foldl (·.insert ·) s.nu } else pure ()
    match i with
    | .block l body =>
      if candExits.contains l then
        if split then modify fun s => { s with bad := s.bad.insert l }
      else
        left := left ++ (← scanNonUniform candExits ptys split body).filter (· != some l)
    | .loop l body =>
      let out ← scanNonUniform candExits ptys split body
      let falls := match body.getLast? with | some (.br _) | some (.ret _) => false | _ => true
      -- leaving for `l` itself is `continue`: those threads are back for the next iteration
      let exits := out.filter (· != some l)
      if !split && (!exits.isEmpty || (falls && !out.isEmpty)) then
        discard <| scanNonUniform candExits ptys true body
      left := left ++ exits
    | .ite c t e =>
      let split := varies (opLocals c)
      left := left ++ (← scanNonUniform candExits ptys split t) ++
        (← scanNonUniform candExits ptys split e)
    | .br l => if split then left := some l :: left
    | .brIf c l => if varies (opLocals c) then left := some l :: left
    | .ret _ => if split then left := none :: left
    | .bin d _ _ a b => define [d] (varies (opLocals a ++ opLocals b))
    | .not d _ a | .zext d _ _ a | .trunc d _ _ a | .sext d _ _ a | .mov d a =>
      define [d] (varies (opLocals a))
    | .select d _ c a b => define [d] (varies (opLocals c ++ opLocals a ++ opLocals b))
    | .addr d a => define [d] (varies (addrLocals a))
    | .load d _ a =>
      let ro := match a.base with | .local b => (ptys[b]?.map (·.isConst)).getD false | _ => false
      define [d] (!ro || varies (addrLocals a))
    | .prim ds _ as_ => define ds (varies (as_.flatMap opLocals))
    | .call _ ds _ _ => define ds true
    | .alloca d _ _ => define [d] true
    | _ => pure ()
  return left

private partial def dirtyStackScan (candExits : Std.HashSet String) (renv : Std.HashMap LocalId Root)
    (fname : String) (is : List Inst) (dirty : Std.HashSet LocalId) : Std.HashSet LocalId :=
  is.foldl (fun dirty i => match i with
    | .block l [.loop _ body] => if candExits.contains l then dirty else dirtyStackScan candExits renv fname body dirty
    | .block _ body | .loop _ body => dirtyStackScan candExits renv fname body dirty
    | .ite _ t e => dirtyStackScan candExits renv fname e (dirtyStackScan candExits renv fname t dirty)
    | .store _ a _ | .memset a _ _ | .fillBytes a _ _ | .memcpy a _ _ | .copyBytes a _ _ =>
      match a.base with
      | .local b => match renv[b]? with
        | some (.stack fn d) => if fn == fname then dirty.insert d else dirty
        | _ => dirty
      | _ => dirty
    | .call _ _ _ as_ =>
      as_.foldl (fun dt o => match o with
        | .local b => match renv[b]? with
          | some (.stack fn d) => if fn == fname then dt.insert d else dt
          | _ => dt
        | _ => dt) dirty
    | _ => dirty) dirty

/-- Statically verify which `gpuLoadTile` loops in a `par(gpu) for` kernel entry can be safely
promoted to CUDA `__shared__` memory + cooperative coalesced loads + `__syncthreads()`. -/
def analyzeSharedTiles (f : Func) (nc : Nat) (elems : Std.HashMap Root Nat)
    (renv : Std.HashMap LocalId Root) (ptys : Std.HashMap LocalId PTy) :
    Std.HashSet LocalId × Std.HashMap String TileLoopInfo := Id.run do
  let locals : Std.HashMap LocalId Local := f.locals.foldl (fun h l => h.insert l.id l) {}
  let cands := collectTileCands locals renv f.name f.body
  if cands.isEmpty then return ({}, {})
  let candExits : Std.HashSet String := cands.foldl (·.insert ·.exitLabel) {}
  let mut nonUnif : Std.HashSet LocalId := (f.params.take (1 + nc)).foldl (·.insert ·) {}
  let mut split : Std.HashSet String := {}
  let opNonUnif (nu : Std.HashSet LocalId) (o : Operand) : Bool :=
    (opLocals o).any (nu.contains ·)
  for _ in [: f.locals.length + 2] do
    let (_, st) := (scanNonUniform candExits ptys false f.body).run { nu := nonUnif }
    split := st.bad
    if st.nu.size == nonUnif.size then break
    nonUnif := st.nu
  let mut allocaSize : Std.HashMap LocalId Nat := {}
  for ins in flat f.body do
    if let .alloca d sz _ := ins then allocaSize := allocaSize.insert d sz
  let dirtyAllocas := dirtyStackScan candExits renv f.name f.body {}
  let safe (tl : TileLoopInfo) : Bool :=
    let sz := allocaSize.getD tl.dstAlloca 0
    let dstElem := elems.getD (.stack f.name tl.dstAlloca) 1
    let srcOk := match renv[tl.srcPtr]?, ptys[tl.srcPtr]? with
      | some (.buf _), some p => p.isConst && p.elem == tl.elemW.bytes
      | _, _ => false
    -- every thread of the block must bring its share of the tile and meet the others at the barrier
    let ctlUnif := !split.contains tl.exitLabel
    let opsUnif := !opNonUnif nonUnif tl.offOp && !opNonUnif nonUnif tl.availOp
    !dirtyAllocas.contains tl.dstAlloca && dstElem == tl.elemW.bytes &&
      tl.countN * tl.elemW.bytes ≤ sz && srcOk && ctlUnif && opsUnif
  -- A tile loop that is not promoted stays a loop in which each thread writes the whole array, so
  -- the array is each thread's own unless all its tile loops are promoted.
  let unshared : Std.HashSet LocalId := cands.foldl (init := {}) fun h tl =>
    if safe tl then h else h.insert tl.dstAlloca
  let mut promotedAllocas : Std.HashSet LocalId := {}
  let mut promotedMap : Std.HashMap String TileLoopInfo := {}
  let mut totalSharedBytes : Nat := 0
  for tl in cands do
    let sz := allocaSize.getD tl.dstAlloca 0
    let budgetOk := promotedAllocas.contains tl.dstAlloca || totalSharedBytes + sz ≤ 49152
    if !unshared.contains tl.dstAlloca && budgetOk then
      unless promotedAllocas.contains tl.dstAlloca do
        promotedAllocas := promotedAllocas.insert tl.dstAlloca
        totalSharedBytes := totalSharedBytes + sz
      promotedMap := promotedMap.insert tl.exitLabel tl
  (promotedAllocas, promotedMap)

/-- Fuse Goldilocks-64 carry/borrow fold patterns:
  1. Full double-fold `add64`: `(s,c1)=addCarry(a,b,0); m1=sel(c1,EPS,0); (t,c2)=addCarry(s,m1,0); m2=sel(c2,EPS,0); r=t+m2`
  2. Single-fold `addRc64`: `(s,c)=addCarry(a,b,0); m=sel(c,EPS,0); r=s+m`
  3. Single-fold `subBorrow`: `(d,b)=subBorrow(a,b,0); m=sel(b,EPS,0); r=d-m`
into compact 32-bit PTX carry-flag folds (saving 3-8 SASS insns and predicate regs per Goldilocks op). -/
def tryGl64Fold (fc : FCtx) : List Inst → Option (Nat × LocalId × Operand × Operand × List Inst)
  -- mode 2: full double-fold add64
  | .prim [s, c1] (.scalar (.addCarry .w64)) [a, b, .imm _ 0] ::
    .prim [m1] (.scalar (.select _)) [.local c1', .imm _ 4294967295, .imm _ 0] ::
    .prim [t, c2] (.scalar (.addCarry .w64)) [.local s', .local m1', .imm _ 0] ::
    .prim [m2] (.scalar (.select _)) [.local c2', .imm _ 4294967295, .imm _ 0] ::
    .bin r .add .w64 (.local t') (.local m2') :: rest =>
    if c1 == c1' && s == s' && m1 == m1' && c2 == c2' && t == t' && m2 == m2' &&
       fc.useCounts.getD s 0 == 1 && fc.useCounts.getD c1 0 == 1 && fc.useCounts.getD m1 0 == 1 &&
       fc.useCounts.getD t 0 == 1 && fc.useCounts.getD c2 0 == 1 && fc.useCounts.getD m2 0 == 1 then
      some (2, r, a, b, rest)
    else none
  -- mode 1: subBorrow(a, b, 0) + select(bo, 0xFFFFFFFF, 0) + sub(d, sel)
  | .prim [d, bo] (.scalar (.subBorrow .w64)) [a, b, .imm _ 0] ::
    .prim [m] (.scalar (.select _)) [.local bo', .imm _ 4294967295, .imm _ 0] ::
    .bin r .sub .w64 (.local d') (.local m') :: rest =>
    if bo == bo' && d == d' && m == m' &&
       fc.useCounts.getD d 0 == 1 && fc.useCounts.getD bo 0 == 1 && fc.useCounts.getD m 0 == 1 then
      some (1, r, a, b, rest)
    else none
  -- mode 0: addCarry(a, b, 0) + select(co, 0xFFFFFFFF, 0) + add(s, sel)
  | .prim [s, co] (.scalar (.addCarry .w64)) [a, b, .imm _ 0] ::
    .prim [m] (.scalar (.select _)) [.local co', .imm _ 4294967295, .imm _ 0] ::
    .bin r .add .w64 (.local s') (.local m') :: rest =>
    if co == co' && s == s' && m == m' &&
       fc.useCounts.getD s 0 == 1 && fc.useCounts.getD co 0 == 1 && fc.useCounts.getD m 0 == 1 then
      some (0, r, a, b, rest)
    else none
  | _ => none

def emitGl64Fold (fc : FCtx) (ind : String) (mode : Nat) (r : LocalId) (a b : Operand) : M Unit := do
  let sa := opnd fc a
  let sb := opnd fc b
  match mode with
  | 1 =>
    emit s!"{ind}asm(\"\{ .reg .u32 a0, a1, b0, b1, m; mov.b64 \{a0, a1}, %1; mov.b64 \{b0, b1}, %2; sub.cc.u32 a0, a0, b0; subc.cc.u32 a1, a1, b1; subc.u32 m, 0, 0; sub.cc.u32 a0, a0, m; subc.u32 a1, a1, 0; mov.b64 %0, \{a0, a1}; }\" : \"=l\"(l{r}) : \"l\"((clv_u64){sa}), \"l\"((clv_u64){sb}));"
  | 2 =>
    emit s!"{ind}asm(\"\{ .reg .u32 a0, a1, b0, b1, c, m; mov.b64 \{a0, a1}, %1; mov.b64 \{b0, b1}, %2; add.cc.u32 a0, a0, b0; addc.cc.u32 a1, a1, b1; addc.u32 c, 0, 0; neg.s32 m, c; add.cc.u32 a0, a0, m; addc.cc.u32 a1, a1, 0; addc.u32 c, 0, 0; neg.s32 m, c; add.cc.u32 a0, a0, m; addc.u32 a1, a1, 0; mov.b64 %0, \{a0, a1}; }\" : \"=l\"(l{r}) : \"l\"((clv_u64){sa}), \"l\"((clv_u64){sb}));"
  | _ =>
    emit s!"{ind}asm(\"\{ .reg .u32 a0, a1, b0, b1, c, m; mov.b64 \{a0, a1}, %1; mov.b64 \{b0, b1}, %2; add.cc.u32 a0, a0, b0; addc.cc.u32 a1, a1, b1; addc.u32 c, 0, 0; neg.s32 m, c; add.cc.u32 a0, a0, m; addc.u32 a1, a1, 0; mov.b64 %0, \{a0, a1}; }\" : \"=l\"(l{r}) : \"l\"((clv_u64){sa}), \"l\"((clv_u64){sb}));"

/-- Match the branchless Goldilocks 128→64 fold (`reduce128_64`) and optionally fuse with preceding
`mul` + `mulhiU` (or `mul` + `mulhiU` + `addCarry` for `mulAdd64`) into `IMAD.WIDE.U32` PTX. -/
private def matchGl64ReduceBody (fc : FCtx) : List Inst → Option (LocalId × Operand × Operand × List Inst)
  | .bin hiLo .and .w64 hi (.imm _ 4294967295) ::
    .bin hiHi .lshr .w64 hi' (.imm _ 32) ::
    .bin sh .shl .w64 (.local hiLo1) (.imm _ 32) ::
    .bin t1 .sub .w64 (.local sh') (.local hiLo2) ::
    .prim [s0, c0] (.scalar (.addCarry .w64)) [lo, .local t1', .imm _ 0] ::
    .prim [s1, b0] (.scalar (.subBorrow .w64)) [.local s0', .local hiHi', .imm _ 0] ::
    .prim [cu] (.scalar (.select _)) [.local c0', .imm _ 1, .imm _ 0] ::
    .prim [bu] (.scalar (.select _)) [.local b0', .imm _ 1, .imm _ 0] ::
    .bin c .sub .w64 (.local cu') (.local bu') ::
    .bin nc .sub .w64 (.imm _ 0) (.local c1) ::
    .bin adjLo .and .w64 (.local nc') (.imm _ 4294967295) ::
    .bin adjHi .and .w64 (.local c2) (.imm _ 18446744069414584320) ::
    .bin adj .or .w64 (.local adjLo') (.local adjHi') ::
    .bin r .add .w64 (.local s1') (.local adj') :: rest =>
    if hi == hi' && hiLo == hiLo1 && hiLo == hiLo2 && sh == sh' && t1 == t1' &&
       s0 == s0' && hiHi == hiHi' && c0 == c0' && b0 == b0' && cu == cu' && bu == bu' &&
       c == c1 && c == c2 && nc == nc' && adjLo == adjLo' && adjHi == adjHi' &&
       s1 == s1' && adj == adj' &&
       fc.useCounts.getD hiLo 0 == 2 && fc.useCounts.getD hiHi 0 == 1 &&
       fc.useCounts.getD sh 0 == 1 && fc.useCounts.getD t1 0 == 1 &&
       fc.useCounts.getD s0 0 == 1 && fc.useCounts.getD c0 0 == 1 &&
       fc.useCounts.getD s1 0 == 1 && fc.useCounts.getD b0 0 == 1 &&
       fc.useCounts.getD cu 0 == 1 && fc.useCounts.getD bu 0 == 1 &&
       fc.useCounts.getD c 0 == 2 && fc.useCounts.getD nc 0 == 1 &&
       fc.useCounts.getD adjLo 0 == 1 && fc.useCounts.getD adjHi 0 == 1 &&
       fc.useCounts.getD adj 0 == 1 then
      some (r, lo, hi, rest)
    else none
  | _ => none

private def tryGl64MulReduce (fc : FCtx) : List Inst →
    Option (Nat × LocalId × Operand × Operand × Operand × List Inst)
  -- mode 0: fused `mul64(a, b)` = mul + mulhiU + block [ reduce128_64 ; mov dst r ; br ]
  | .bin lo .mul .w64 a b ::
    .bin hi .mulhiU .w64 a' b' ::
    .block l bBody :: rest =>
    if ((a == a' && b == b') || (a == b' && b == a')) &&
       fc.useCounts.getD lo 0 == 1 && fc.useCounts.getD hi 0 == 2 then
      match matchGl64ReduceBody fc bBody with
      | some (r, .local lo', .local hi', [.mov dst (.local r'), .br l']) =>
        if l == l' && lo == lo' && hi == hi' && r == r' && fc.useCounts.getD r 0 == 1 then
          some (0, dst, a, b, .imm .w64 0, rest)
        else none
      | _ => none
    else none
  -- mode 1: fused `mulAdd64(a, b, acc)` = mul + addCarry(prod, acc, 0) + mulhiU + sel(c,1,0) + add(hi,sel) + block [ reduce128_64 ; mov dst r ; br ]
  | .bin prod .mul .w64 a b ::
    .prim [lo, c] (.scalar (.addCarry .w64)) [.local prod', acc, .imm _ 0] ::
    .bin mh .mulhiU .w64 a' b' ::
    .prim [c1] (.scalar (.select _)) [.local c', .imm _ 1, .imm _ 0] ::
    .bin hi .add .w64 (.local mh') (.local c1') ::
    .block l bBody :: rest =>
    if prod == prod' && c == c' && mh == mh' && c1 == c1' &&
       ((a == a' && b == b') || (a == b' && b == a')) &&
       fc.useCounts.getD prod 0 == 1 && fc.useCounts.getD c 0 == 1 &&
       fc.useCounts.getD mh 0 == 1 && fc.useCounts.getD c1 0 == 1 &&
       fc.useCounts.getD lo 0 == 1 && fc.useCounts.getD hi 0 == 2 then
      match matchGl64ReduceBody fc bBody with
      | some (r, .local lo', .local hi', [.mov dst (.local r'), .br l']) =>
        if l == l' && lo == lo' && hi == hi' && r == r' && fc.useCounts.getD r 0 == 1 then
          some (1, dst, a, b, acc, rest)
        else none
      | _ => none
    else none
  -- mode 2: standalone `reduce128_64(lo, hi)`
  | is =>
    match matchGl64ReduceBody fc is with
    | some (r, lo, hi, rest) => some (2, r, lo, hi, .imm .w64 0, rest)
    | none => none

private def emitGl64MulReduce (fc : FCtx) (ind : String) (mode : Nat) (dst : LocalId)
    (x y z : Operand) : M Unit := do
  let sx := opnd fc x
  let sy := opnd fc y
  let sz := opnd fc z
  let redPtx :=
    "mad.lo.cc.u32 t0, t2, 4294967295, t0; madc.hi.cc.u32 t1, t2, 4294967295, t1; addc.u32 c, 0, 0; " ++
    "sub.cc.u32 t0, t0, t3; subc.cc.u32 t1, t1, 0; subc.u32 c, c, 0; " ++
    "neg.s32 c0, c; shr.s32 c1, c, 31; add.cc.u32 t0, t0, c0; addc.u32 t1, t1, c1; " ++
    "mov.b64 %0, {t0, t1};"
  match mode with
  | 0 =>
    emit s!"{ind}asm(\"\{ .reg .u32 a0, a1, b0, b1, t0, t1, t2, t3, c, c0, c1; mov.b64 \{a0, a1}, %1; mov.b64 \{b0, b1}, %2; mul.lo.u32 t0, a0, b0; mul.hi.u32 t1, a0, b0; mul.lo.u32 t2, a1, b1; mul.hi.u32 t3, a1, b1; mad.lo.cc.u32 t1, a0, b1, t1; madc.hi.cc.u32 t2, a0, b1, t2; addc.u32 c, 0, 0; mad.lo.cc.u32 t1, a1, b0, t1; madc.hi.cc.u32 t2, a1, b0, t2; addc.u32 t3, t3, c; {redPtx} }\" : \"=l\"(l{dst}) : \"l\"((clv_u64){sx}), \"l\"((clv_u64){sy}));"
  | 1 =>
    emit s!"{ind}asm(\"\{ .reg .u32 a0, a1, b0, b1, t0, t1, t2, t3, c, c0, c1; mov.b64 \{a0, a1}, %1; mov.b64 \{b0, b1}, %2; mov.b64 \{t0, t1}, %3; mad.lo.cc.u32 t0, a0, b0, t0; madc.hi.cc.u32 t1, a0, b0, t1; addc.u32 c, 0, 0; mul.lo.u32 t2, a1, b1; mul.hi.u32 t3, a1, b1; add.cc.u32 t2, t2, c; addc.u32 t3, t3, 0; mad.lo.cc.u32 t1, a0, b1, t1; madc.hi.cc.u32 t2, a0, b1, t2; addc.u32 c, 0, 0; mad.lo.cc.u32 t1, a1, b0, t1; madc.hi.cc.u32 t2, a1, b0, t2; addc.u32 t3, t3, c; {redPtx} }\" : \"=l\"(l{dst}) : \"l\"((clv_u64){sx}), \"l\"((clv_u64){sy}), \"l\"((clv_u64){sz}));"
  | _ =>
    emit s!"{ind}asm(\"\{ .reg .u32 t0, t1, t2, t3, c, c0, c1; mov.b64 \{t0, t1}, %1; mov.b64 \{t2, t3}, %2; {redPtx} }\" : \"=l\"(l{dst}) : \"l\"((clv_u64){sx}), \"l\"((clv_u64){sy}));"

/-- `s = add a b`, copies that overwrite none of `s`, `a`, `b`, then `c = ult s a` (or
`ult s b`) at 32 or 64 bits: an unsigned overflow check as `Flow.Lower` writes it (`trap
overflow if r <u a`). Returns the add and the copies, `c`, the other addend, the compared one
and the rest. -/
def addCarryCheck? : List Inst → Option (List Inst × LocalId × Operand × Operand × List Inst)
  | add@(.bin s .add w a b) :: rest =>
    let keep := s :: (opLocals a ++ opLocals b)
    let movs := rest.takeWhile fun | .mov d _ => !keep.contains d | _ => false
    match rest.drop movs.length with
    | .bin c .ult w' (.local s') r :: tl =>
      if s' == s && w == w' && (w == .w32 || w == .w64) && !(opLocals a ++ opLocals b).contains s then
        if r == a then some (add :: movs, c, b, a, tl)
        else if r == b then some (add :: movs, c, a, b, tl)
        else none
      else none
    | _ => none
  | _ => none

mutual
partial def insts (fc : FCtx) (frames : List Frame) (ind : String) : List Inst → M Unit
  | [] => pure ()
  | is@(i :: rest) => do
    -- the carry of `s = a + b` as `b > ~a`, which does not read `s` (equal to `s < a`)
    if let some (pre, c, x, y, tl) := addCarryCheck? is then
      for p in pre do inst fc frames ind p
      emit s!"{ind}l{c} = ({← opTy fc (.local c)})({opnd fc x} > ~{opnd fc y});"
      insts fc frames ind tl
      return
    match tryGl64MulReduce fc is with
    | some (mode, dst, x, y, z, tl) =>
      emitGl64MulReduce fc ind mode dst x y z
      insts fc frames ind tl
    | none =>
      match tryGl64Fold fc is with
      | some (mode, r, a, b, tl) =>
        emitGl64Fold fc ind mode r a b
        insts fc frames ind tl
      | none =>
        match tryMulRow fc is with
        | some row =>
          insts fc frames ind row.pre
          emitMulRow fc ind row
          insts fc frames ind row.post
          insts fc frames ind row.tail
        | none =>
          match tryCarryChain fc is with
          | some (isSub, pre, ch, post, tl) =>
            insts fc frames ind pre
            emitCarryChain fc ind isSub ch
            insts fc frames ind post
            insts fc frames ind tl
          | none =>
            inst fc frames ind i
            insts fc frames ind rest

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
    unless f == .w32 && t == .w64 do fail s!"`{fc.fname}`: sext from {f} to {t} survived legalization"
    emit s!"{ind}l{d} = (clv_u64)(clv_i64)(clv_i32){opnd fc a};"
  | .trunc d _ t a => do
    let ty ← opTy fc (.local d)
    if t == .w32 || t == .w64 then emit s!"{ind}l{d} = ({ty}){opnd fc a};"
    else emit s!"{ind}l{d} = ({ty}){opnd fc a} & {t.mask}u;"
  | .select d _ c a b => emit s!"{ind}l{d} = ({opnd fc c} != 0) ? {opnd fc a} : {opnd fc b};"
  | .mov d s => emit s!"{ind}l{d} = {opnd fc s};"
  | .alloca d size _ => do
    let e := fc.elems.getD (.stack fc.fname d) 1
    let n := max 1 (size / e)
    if fc.sharedAllocas.contains d then
      if size > 0 then
        emit s!"{ind}for (clv_u32 clv_ti = threadIdx.x; clv_ti < {n}u; clv_ti += blockDim.x) m{d}[clv_ti] = 0;"
        emit s!"{ind}__syncthreads();"
      emit s!"{ind}l{d} = m{d};"
    else
      -- `m{d}` is zero-initialized (`= {}`) at function entry, so re-zeroing is only
      -- needed when the `.alloca` sits inside a loop and can execute multiple times.
      let inLoop := frames.any fun
        | .loop _ | .merged _ _ => true
        | .block _ => false
      if size > 0 && inLoop then
        if n ≤ 8 then
          let zs := (List.range n).map fun i => s!"m{d}[{i}] = 0;"
          emit (ind ++ " ".intercalate zs)
        else
          emit s!"{ind}for (clv_u32 clv_i = 0u; clv_i < {n}u; clv_i++) m{d}[clv_i] = 0;"
      emit s!"{ind}l{d} = m{d};"
  | .dataAddr d seg =>
    let e := fc.elems.getD (.data seg) 1
    emit s!"{ind}l{d} = clv_d{e}_{sanitize seg};"
  | .addr d a => do emit s!"{ind}l{d} = {(← addrExpr fc a).1};"
  | .load d w a => do
    let t ← opTy fc (.local d)
    let isSharedLoad := match a.base with
      | .local b => match fc.roots[b]? with
        | some (.stack fn da) => fn == fc.fname && fc.sharedAllocas.contains da
        | _ => false
      | _ => false
    if fc.hasShared && fc.traps.contains fc.fname && !isSharedLoad then
      emit s!"{ind}l{d} = (*clv_tf == 0u) ? ({t}){← loadExpr fc w a} : 0;"
    else
      emit s!"{ind}l{d} = ({t}){← loadExpr fc w a};"
  | .store w a v => do
    let st ← storeStmt fc w a (opnd fc v)
    emitWrite fc ind a (if fc.hasShared && fc.traps.contains fc.fname then s!"if (*clv_tf == 0u) {st}" else st)
  | .memcpy dst src size => do
    let (d, pd) ← addrExpr fc dst
    let (s, ps) ← addrExpr fc src
    unless pd.elem == ps.elem && size % pd.elem == 0 do
      fail s!"`{fc.fname}`: internal error: copy between different element sizes"
    let n := size / pd.elem
    let t := elemTy pd.elem
    if n == 0 then pure ()
    else if n ≤ 32 then
      let rd := (List.range n).map fun i => s!"{t} clv_t{i} = {s}[{i}];"
      let wr := (List.range n).map fun i => s!"{d}[{i}] = clv_t{i};"
      emitWrite fc ind dst ("{ " ++ " ".intercalate (rd ++ wr) ++ " }")
    else
      emitWrite fc ind dst ("{ " ++ s!"{t} clv_t[{n}]; for (clv_u32 clv_i = 0u; clv_i < {n}u; clv_i++) clv_t[clv_i] = {s}[clv_i]; " ++
        s!"for (clv_u32 clv_i = 0u; clv_i < {n}u; clv_i++) {d}[clv_i] = clv_t[clv_i];" ++ " }")
  | .memset dst byte size => do
    let (d, pd) ← addrExpr fc dst
    unless size % pd.elem == 0 do
      fail s!"`{fc.fname}`: internal error: fill of a partial element"
    let v := (List.range pd.elem).foldl (fun acc i => acc + byte * 256 ^ i) 0
    let n := size / pd.elem
    if n > 0 then
      emitWrite fc ind dst s!"for (clv_u32 clv_i = 0u; clv_i < {n}u; clv_i++) {d}[clv_i] = ({elemTy pd.elem}){v}ull;"
  | .copyBytes dst src n => do
    let (d, _) ← addrExpr fc dst
    let (s, _) ← addrExpr fc src
    emitWrite fc ind dst s!"for (clv_u64 clv_i = 0ull; clv_i < (clv_u64){opnd fc n}; clv_i++) {d}[clv_i] = {s}[clv_i];"
  | .fillBytes dst byte n => do
    let (d, _) ← addrExpr fc dst
    emitWrite fc ind dst s!"for (clv_u64 clv_i = 0ull; clv_i < (clv_u64){opnd fc n}; clv_i++) {d}[clv_i] = (clv_u8){opnd fc byte};"
  | .prim [d] (.ct .ctBool) [a] => do
    emit s!"{ind}\{ clv_u64 clv_cb = ({opnd fc a} != 0u) ? 1ull : 0ull; asm volatile(\"\" : \"+l\"(clv_cb)); l{d} = clv_cb; }"
  | .prim [s, co] (.scalar (.addCarry w)) [a, b, cin] => do
    let sa := opnd fc a
    let sb := opnd fc b
    let sc := opnd fc cin
    let isZ (o : Operand) : Bool := match o with | .imm _ 0 => true | _ => false
    if w == .w64 then
      if isZ a && isZ cin then
        emit s!"{ind}l{s} = (clv_u64){sb}; l{co} = 0u;"
      else if isZ b && isZ cin then
        emit s!"{ind}l{s} = (clv_u64){sa}; l{co} = 0u;"
      else if isZ cin then
        emit s!"{ind}asm(\"add.cc.u64 %0, %2, %3; addc.u32 %1, 0, 0;\" : \"=l\"(l{s}), \"=r\"(l{co}) : \"l\"((clv_u64){sa}), \"l\"((clv_u64){sb}));"
      else if isZ a then
        emit s!"{ind}asm(\"add.cc.u64 %0, %2, %3; addc.u32 %1, 0, 0;\" : \"=l\"(l{s}), \"=r\"(l{co}) : \"l\"((clv_u64){sb}), \"l\"((clv_u64){sc}));"
      else if isZ b then
        emit s!"{ind}asm(\"add.cc.u64 %0, %2, %3; addc.u32 %1, 0, 0;\" : \"=l\"(l{s}), \"=r\"(l{co}) : \"l\"((clv_u64){sa}), \"l\"((clv_u64){sc}));"
      else
        emit s!"{ind}\{ clv_u32 clv_cc; asm(\"add.cc.u32 %0, %5, 0xffffffffU; addc.cc.u64 %1, %3, %4; addc.u32 %2, 0, 0;\" : \"=&r\"(clv_cc), \"=&l\"(l{s}), \"=r\"(l{co}) : \"l\"((clv_u64){sa}), \"l\"((clv_u64){sb}), \"r\"((clv_u32){sc})); }"
    else if w == .w32 then
      if isZ a && isZ cin then
        emit s!"{ind}l{s} = (clv_u32){sb}; l{co} = 0u;"
      else if isZ b && isZ cin then
        emit s!"{ind}l{s} = (clv_u32){sa}; l{co} = 0u;"
      else if isZ cin then
        emit s!"{ind}asm(\"add.cc.u32 %0, %2, %3; addc.u32 %1, 0, 0;\" : \"=r\"(l{s}), \"=r\"(l{co}) : \"r\"((clv_u32){sa}), \"r\"((clv_u32){sb}));"
      else
        emit s!"{ind}\{ clv_u32 clv_cc; asm(\"add.cc.u32 %0, %5, 0xffffffffU; addc.cc.u32 %1, %3, %4; addc.u32 %2, 0, 0;\" : \"=&r\"(clv_cc), \"=&r\"(l{s}), \"=r\"(l{co}) : \"r\"((clv_u32){sa}), \"r\"((clv_u32){sb}), \"r\"((clv_u32){sc})); }"
    else fail s!"`{fc.fname}`: addCarry at width {w} survived legalization"
  | .prim [s, co] (.scalar (.subBorrow w)) [a, b, bin] => do
    let sa := opnd fc a
    let sb := opnd fc b
    let sc := opnd fc bin
    let isZ (o : Operand) : Bool := match o with | .imm _ 0 => true | _ => false
    if w == .w64 then
      if isZ b && isZ bin then
        emit s!"{ind}l{s} = (clv_u64){sa}; l{co} = 0u;"
      else if isZ bin then
        emit s!"{ind}asm(\"sub.cc.u64 %0, %2, %3; subc.u32 %1, 0, 0; neg.s32 %1, %1;\" : \"=l\"(l{s}), \"=r\"(l{co}) : \"l\"((clv_u64){sa}), \"l\"((clv_u64){sb}));"
      else if isZ b then
        emit s!"{ind}asm(\"sub.cc.u64 %0, %2, %3; subc.u32 %1, 0, 0; neg.s32 %1, %1;\" : \"=l\"(l{s}), \"=r\"(l{co}) : \"l\"((clv_u64){sa}), \"l\"((clv_u64){sc}));"
      else
        emit s!"{ind}\{ clv_u32 clv_cc; asm(\"sub.cc.u32 %0, 0, %5; subc.cc.u64 %1, %3, %4; subc.u32 %2, 0, 0; neg.s32 %2, %2;\" : \"=&r\"(clv_cc), \"=&l\"(l{s}), \"=r\"(l{co}) : \"l\"((clv_u64){sa}), \"l\"((clv_u64){sb}), \"r\"((clv_u32){sc})); }"
    else if w == .w32 then
      if isZ b && isZ bin then
        emit s!"{ind}l{s} = (clv_u32){sa}; l{co} = 0u;"
      else if isZ bin then
        emit s!"{ind}asm(\"sub.cc.u32 %0, %2, %3; subc.u32 %1, 0, 0; neg.s32 %1, %1;\" : \"=r\"(l{s}), \"=r\"(l{co}) : \"r\"((clv_u32){sa}), \"r\"((clv_u32){sb}));"
      else
        emit s!"{ind}\{ clv_u32 clv_cc; asm(\"sub.cc.u32 %0, 0, %5; subc.cc.u32 %1, %3, %4; subc.u32 %2, 0, 0; neg.s32 %2, %2;\" : \"=&r\"(clv_cc), \"=&r\"(l{s}), \"=r\"(l{co}) : \"r\"((clv_u32){sa}), \"r\"((clv_u32){sb}), \"r\"((clv_u32){sc})); }"
    else fail s!"`{fc.fname}`: subBorrow at width {w} survived legalization"
  | .prim [d] (.scalar (.clz w)) [a] => do
    if w == .w64 then emit s!"{ind}l{d} = (clv_u64)__clzll((clv_i64){opnd fc a});"
    else emit s!"{ind}l{d} = (clv_u32)__clz((clv_i32){opnd fc a});"
  | .prim [d] (.scalar (.ctz w)) [a] => do
    let x := opnd fc a
    if w == .w64 then emit s!"{ind}l{d} = ({x} == 0ull) ? 64ull : (clv_u64)(__ffsll((clv_i64){x}) - 1);"
    else emit s!"{ind}l{d} = ({x} == 0u) ? 32u : (clv_u32)(__ffs((clv_i32){x}) - 1);"
  | .prim [d] (.scalar (.byteSwap w)) [a] => do
    let x := opnd fc a
    if w == .w64 then
      emit s!"{ind}l{d} = ((clv_u64)__byte_perm((clv_u32){x}, 0u, 0x0123u) << 32) | (clv_u64)__byte_perm((clv_u32)({x} >> 32), 0u, 0x0123u);"
    else
      emit s!"{ind}l{d} = __byte_perm((clv_u32){x}, 0u, 0x0123u);"
  | .prim [d] (.scalar (.select _)) [c, a, b] => do
    emit s!"{ind}l{d} = ({opnd fc c} != 0u) ? {opnd fc a} : {opnd fc b};"
  | .prim [d] (.float fp) args => do
    let rhs ← floatExpr fc d fp args
    emit s!"{ind}l{d} = {rhs};"
  | .prim _ p _ =>
    liftM (m := Except String) (profileErr fc.pos fc.what s!"the primitive `{p.name}` (in `{fc.fname}`) has no GPU form")
  | .vload .. | .vstore .. =>
    liftM (m := Except String) (profileErr fc.pos fc.what s!"`Vec` values cannot be used on the GPU (in `{fc.fname}`)")
  | .par .. =>
    liftM (m := Except String) (profileErr fc.pos fc.what s!"a `par for` cannot run inside a GPU kernel (in `{fc.fname}`)")
  | .halloc .. | .hfree .. | .hrealloc .. | .arenaEnter .. | .arenaExit .. =>
    liftM (m := Except String) (profileErr fc.pos fc.what s!"heap allocation cannot happen inside a GPU kernel (in `{fc.fname}`)")
  | .assume .. => pure ()
  | .call .extern dsts callee args => do
    match gpuBuiltin? callee (args.map (opnd fc)), dsts with
    | some e, [d] => emit s!"{ind}l{d} = {e};"
    | some e, [] => emit s!"{ind}{e};"
    | _, _ => liftM (m := Except String) (profileErr fc.pos fc.what s!"the extern function `{callee}` cannot be called from the GPU")
  | .call _ dsts callee args => do
    let some g := fc.m.findFunc? callee | fail s!"`{fc.fname}`: call to unknown function {callee}"
    let ptrArgs := args.filter (isPtr fc.f)
    let rawPtys ← ptrArgs.mapM (ptyOf fc)
    let argRoots ← ptrArgs.mapM (rootOf fc)
    let prZip := (rawPtys.zip argRoots).zipIdx
    let ptys := prZip.map fun ((p, r), j) =>
      let aliases := prZip.any fun ((pk, rk), k) =>
        k != j && rk == r && (!p.isConst || !pk.isConst)
      { p with noAlias := !aliases }
    let name := instName fc.pfx callee (← instIndex callee ptys argRoots)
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
    if canTrap then
      -- a warp reduction's lane function or an update's worker: a trap in any lane is every
      -- lane's, before the shuffles or the barrier that need all 32 (`Flow.GpuWarp`)
      if GpuWarp.isWarpOp fc.f then
        emit s!"{ind}if (__any_sync(0xffffffffu, *clv_tf != 0u)) \{ *clv_tf = 1u; {fc.retZero} }"
      else emit s!"{ind}if (*clv_tf != 0u) {fc.retZero}"
  | .trap .. =>
    if fc.hasShared then emit s!"{ind}*clv_tf = 1u;"
    else emit s!"{ind}\{ *clv_tf = 1u; {fc.retZero} }"
  | .block l [.loop lp body] => do
    if let some tl := fc.tileLoops[l]? then
      if fc.traps.contains fc.fname then
        emit s!"{ind}if (__syncthreads_or(*clv_tf != 0u)) {fc.retZero}"
      else
        emit s!"{ind}__syncthreads();"
      emit s!"{ind}for (clv_u32 clv_ti = threadIdx.x; clv_ti < {tl.countN}u; clv_ti += blockDim.x) \{"
      emit s!"{ind}  m{tl.dstAlloca}[clv_ti] = ((clv_u64)clv_ti < (clv_u64){opnd fc tl.availOp}) ? l{tl.srcPtr}[(clv_u64){opnd fc tl.offOp} + (clv_u64)clv_ti] : 0;"
      emit s!"{ind}}"
      emit s!"{ind}__syncthreads();"
    else
      if (flat body).length ≥ 350 then emit s!"{ind}#pragma unroll 1"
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
    if (flat body).length ≥ 350 then emit s!"{ind}#pragma unroll 1"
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
  | .switch .. => throw "CUDA backend: internal error: switch not unswitched"
  | .br l => do emit s!"{ind}{← brCode fc frames l}"
  | .brIf c l => do emit s!"{ind}if ({opnd fc c} != 0) {← brCode fc frames l}"
  | .ret vals => do emit s!"{ind}{← retStmt fc vals}"
end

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

def ptrTypes (pos : Pos) (what : String) (elems : Std.HashMap Root Nat)
    (f : Func) (ptys : List PTy) : Except String (Std.HashMap LocalId PTy) := do
  let ptrParams := f.params.filter fun id => isPtr f (.local id)
  let mut env : Std.HashMap LocalId PTy := {}
  for (id, p) in ptrParams.zip ptys do env := env.insert id p
  let set (env : Std.HashMap LocalId PTy) (d : LocalId) (p : PTy) :
      Except String (Std.HashMap LocalId PTy) :=
    match env[d]? with
    | some p0 =>
      if p0.elem == p.elem && p0.isConst == p.isConst then
        pure (env.insert d { p0 with noAlias := p0.noAlias && p.noAlias })
      else profileErr pos what s!"in `{f.name}` a pointer is chosen at run time between different arrays"
    | none => pure (env.insert d p)
  let look (env : Std.HashMap LocalId PTy) (o : Operand) : Except String PTy :=
    match o with
    | .local id => match env[id]? with
      | some p => pure p
      | none => throw s!"CUDA backend: internal error: `{f.name}`: pointer local {id} has no known origin"
    | .imm .. => throw s!"CUDA backend: internal error: `{f.name}`: immediate used as a pointer"
  for i in flat f.body do
    match i with
    | .alloca d _ _ => env ← set env d { elem := elems.getD (.stack f.name d) 1, isConst := false }
    | .dataAddr d seg => env ← set env d { elem := elems.getD (.data seg) 1, isConst := true }
    | .addr d a => env ← set env d (← look env a.base)
    | .mov d s => if isPtr f s then env ← set env d (← look env s)
    | .select d .ptr _ a _ => env ← set env d (← look env a)
    | _ => pure ()
  pure env

def printInstance (pfx : String) (pos : Pos) (what : String) (m : Module)
    (elems : Std.HashMap Root Nat) (traps : Std.HashSet String)
    (idx : Nat) (fname : String) (ptys : List PTy) (roots : List Root)
    (ncShared : Option Nat := none) (lanedChunks : List Nat := []) : M Unit := do
  let some f := m.findFunc? fname | fail s!"unknown function `{fname}`"
  let env ← liftM (m := Except String) (ptrTypes pos what elems f ptys)
  let renv ← liftM (m := Except String) (rootEnv pos what f roots)
  let (sharedAllocas, tileLoops) := match ncShared with
    | some nc => analyzeSharedTiles f nc elems renv env
    | none => ({}, {})
  let hasShared := !sharedAllocas.isEmpty
  let locals : Std.HashMap LocalId Local := f.locals.foldl (fun h l => h.insert l.id l) {}
  let (allReads, _) := usesDefs f.body
  let useCounts : Std.HashMap LocalId Nat :=
    allReads.foldl (fun h id => h.insert id (h.getD id 0 + 1)) {}
  let (defs, _) := labelsOf f.body
  let labels : Std.HashMap String Nat :=
    defs.reverse.zipIdx.foldl (fun h (l, i) => h.insert l (i + 1)) {}
  let ret ← liftM (m := Except String) (retTyName fname f.results)
  let retZero := match f.results with
    | [] => "return;"
    | [_] => "return 0;"
    | rs => "{ " ++ ret ++ " clv_rz; " ++
        " ".intercalate (rs.zipIdx.map fun (_, i) => s!"clv_rz.r{i} = 0;") ++ " return clv_rz; }"
  let fc : FCtx := { pfx, pos, what, m, elems, f, locals, useCounts, ptys := env, roots := renv,
                     labels, traps, retZero, sharedAllocas, tileLoops, hasShared, lanedChunks }
  let canTrap := traps.contains fname
  let mut ps : List String := []
  for id in f.params do
    match ← localTy fc id with
    | .ptr => ps := ps ++ [s!"{(← ptyOf fc (.local id)).paramStr} l{id}"]
    | .bv w => ps := ps ++ [s!"{← liftM (m := Except String) (bvTy fname w)} l{id}"]
    | .vec .. => fail s!"`{fname}`: vector parameter"
  if canTrap then ps := ps ++ ["clv_u32* CLV_RESTRICT clv_tf"]
  let sig := s!"__device__ __forceinline__ static {ret} {instName pfx fname idx}({", ".intercalate ps})"
  modify fun s => { s with protos := s.protos.push (sig ++ ";") }
  emit (sig ++ " {")
  -- a scalar GPU intrinsic: its instruction instead of its reference body (Prim/GpuHw.lean)
  if let some sc := f.hw.bind Prim.GpuHw.findScalar? then
    for l in sc.cuda (f.params.map (s!"l{·}")) do emit l
    emit "}"
    emit ""
    return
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
      if sharedAllocas.contains d then
        emit s!"  __shared__ {elemTy e} m{d}[{max 1 (size / e)}];"
      else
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
  if needsBr f.body then emit "  clv_u32 clv_br = 0u;"
  insts fc [] "  " f.body
  let falls := match f.body.getLast? with
    | some (.ret _) => false
    | _ => true
  if falls && !f.results.isEmpty then emit s!"  {retZero}"
  emit "}"
  emit ""

def dataWords (bytes : Array UInt8) (e : Nat) : List Nat :=
  (List.range (bytes.size / e)).map fun i =>
    (List.range e).foldl (fun acc j => acc + (bytes[i * e + j]!).toNat * 256 ^ j) 0

partial def dataRefs (is : List Inst) : List String :=
  (flat is).filterMap fun | .dataAddr _ s => some s | _ => none

/-- The first statements of every kernel. With `CLV_PDL` (programmatic dependent launch, sm_90+,
runtime/clever_cuda.c): once every block of this launch has started, the next launch in the
stream may begin; and before any memory access, wait until the launches before this one have
finished and their writes are visible. So memory effects keep plain stream order. -/
def pdlEntry : List String := [
  "#ifdef CLV_PDL",
  "  asm volatile(\"griddepcontrol.launch_dependents;\" ::: \"memory\");",
  "  asm volatile(\"griddepcontrol.wait;\" ::: \"memory\");",
  "#endif"]

def typePrelude : List String := [
  -- `CLV_PDL`: the runtime launches this kernel with programmatic dependent launch
  -- (runtime/clever_cuda.c), so the kernel waits at `griddepcontrol.wait` for the kernels before
  -- it. A load through a `const __restrict__` pointer may become `ld.global.nc`, which the PTX
  -- memory model does not order after that wait (llama.cpp #24030): such pointers then lose the
  -- qualifier.
  "#ifdef CLV_PDL",
  "#define CLV_RESTRICT",
  "#else",
  "#define CLV_RESTRICT __restrict__",
  "#endif",
  "typedef unsigned char      clv_u8;",
  "typedef unsigned short     clv_u16;",
  "typedef unsigned int       clv_u32;",
  "typedef unsigned long long clv_u64;",
  "typedef signed char        clv_i8;",
  "typedef short              clv_i16;",
  "typedef int                clv_i32;",
  "typedef long long          clv_i64;",
  ""]

def byteHelpers : List String := [
  "__device__ __forceinline__ static clv_u32 clv_ld16(const clv_u8* p) { return (clv_u32)p[0] | ((clv_u32)p[1] << 8); }",
  "__device__ __forceinline__ static clv_u32 clv_ld32(const clv_u8* p) { return (clv_u32)p[0] | ((clv_u32)p[1] << 8) | ((clv_u32)p[2] << 16) | ((clv_u32)p[3] << 24); }",
  "__device__ __forceinline__ static clv_u64 clv_ld64(const clv_u8* p) { return (clv_u64)clv_ld32(p) | ((clv_u64)clv_ld32(p + 4) << 32); }",
  "__device__ __forceinline__ static void clv_st16(clv_u8* p, clv_u32 v) { p[0] = (clv_u8)v; p[1] = (clv_u8)(v >> 8); }",
  "__device__ __forceinline__ static void clv_st32(clv_u8* p, clv_u32 v) { p[0] = (clv_u8)v; p[1] = (clv_u8)(v >> 8); p[2] = (clv_u8)(v >> 16); p[3] = (clv_u8)(v >> 24); }",
  "__device__ __forceinline__ static void clv_st64(clv_u8* p, clv_u64 v) { clv_st32(p, (clv_u32)v); clv_st32(p + 4, (clv_u32)(v >> 32)); }",
  ""]

def rot64Helpers : List String := [
  "__device__ __forceinline__ static clv_u64 clv_rotl64(clv_u64 x, clv_u32 s) { s &= 63u; return s ? ((x << s) | (x >> (64u - s))) : x; }",
  "__device__ __forceinline__ static clv_u64 clv_rotr64(clv_u64 x, clv_u32 s) { s &= 63u; return s ? ((x >> s) | (x << (64u - s))) : x; }",
  ""]

/-- Emitted pieces for one kernel, before top-level assembly. -/
private structure EmittedUnit where
  structs   : List String
  datas     : List (String × Nat × DataSeg)
  protos    : List String
  funcs     : List String
  entry     : List String
  usesBytes : Bool
  usesRot64 : Bool

/-- Emit one `par(gpu) for` kernel (`Flow.GpuKernel.Kernel` + legalized module `m`). -/
private def emitGpuKernelUnit (pfx : String) (k : Kernel) (m : Module) :
    Except String EmittedUnit := do
  unless m.target == some .wasm do
    throw "CUDA backend: the kernel module is not legalized (Legalize.legalizeWasmC)"
  -- kernels print structured `if`s only: a `switch` becomes its chain of `ite`s
  let m := Flow.Unswitch.unswitchModule m
  let some entry := m.findFunc? k.entry
    | throw s!"CUDA backend: kernel function `{k.entry}` not found"
  let strides := k.strides ++ k.capBufs
  -- `CLV_BUF_POOL_MAX` and `CLV_CAPS_MAX` of runtime/clever_cuda.c
  for (n, max, what) in [(strides.length, 64, "arrays"), (k.caps.length, 256, "64-bit words of captured scalars")] do
    if n > max then
      throw (k.pos.errorAt s!"{k.what}: the body uses {n} {what}; a CUDA launch takes at most {max}")
  let elems ← analyseRoots k.pos k.what m k.entry strides
  let traps := trapSet m
  let nc := k.strides.length
  let nb := nc + k.capBufs.length
  let bufTys : List PTy := (List.range nb).map fun i =>
    let isRo := if i < nc then !(k.writable.getD i false) else true
    ⟨elems.getD (.buf i) 1, isRo, true⟩
  let bufRoots : List Root := (List.range nb).map Root.buf
  unless entry.params.length == 1 + nb + k.caps.length do
    throw s!"CUDA backend: kernel `{k.entry}`: unexpected parameter list after legalization"
  let lanedChunks := if k.lanes > 1 then (List.range nc).filter (k.writable.getD · false) else []
  let act : M Unit := do
    let _ ← instIndex k.entry bufTys bufRoots
    let mut done := 0
    for _ in [: 100000] do
      let all := (← get).insts
      if done ≥ all.size then break
      let (f, ptys, roots) := all[done]!
      let ncSh := if done == 0 then some nc else none
      -- a warp update's worker writes its lane's own elements (`Flow.GpuWarp`)
      printInstance pfx k.pos k.what m elems traps done f ptys roots ncSh
        (if k.laneWriters.contains f then [] else lanedChunks)
      done := done + 1
  let ((), st) ← act.run { laned := lanedChunks }
  let mut structs : List String := []
  for f in m.funcs do
    if f.results.length ≥ 2 then
      let n ← retTyName f.name f.results
      let mut fields : List String := []
      for (t, i) in f.results.zipIdx do
        match t with
        | .bv w => fields := fields ++ [s!"{← bvTy f.name w} r{i};"]
        | _ => throw s!"CUDA backend: `{f.name}`: a function cannot return a pointer"
      let line := s!"struct {n} \{ {" ".intercalate fields} };"
      unless structs.contains line do structs := structs ++ [line]
  let refs := m.funcs.flatMap (dataRefs ·.body)
  let mut datas : List (String × Nat × DataSeg) := []
  for d in m.datas do
    if !refs.contains d.name then continue
    let e := elems.getD (.data d.name) 1
    datas := datas ++ [(d.name, e, d)]
  let canTrap := traps.contains k.entry
  let mut params : List String := []
  let mut args : List String := ["clv_i"]
  for (p, i) in bufTys.zipIdx do
    params := params ++ [s!"{p.restrictStr} clv_b{i}"]
    if i < nc then
      let per := k.strides[i]! / p.elem
      args := args ++ [s!"clv_b{i} + clv_i * {per}ull"]
    else
      args := args ++ [s!"clv_b{i}"]
  -- captured scalars by value: a queued launch keeps its own (runtime/clever_cuda.c)
  for (id, i) in (entry.params.drop (1 + nb)).zipIdx do
    let t ← match ((entry.findLocal? id).map (·.ty) : Option VTy) with
      | some (.bv w) => bvTy k.entry w
      | _ => throw s!"CUDA backend: kernel `{k.entry}`: capture {i} is not a scalar"
    params := params ++ [s!"clv_u64 clv_c{i}"]
    args := args ++ [s!"({t})clv_c{i}"]
  params := params ++ [
    "clv_u32* CLV_RESTRICT clv_trap",
    "clv_u64 clv_base",
    "clv_u64 clv_n"]
  if canTrap then args := args ++ ["&clv_tfv"]
  let kernel := [
    s!"// Clever kernel {k.name}: the body of the par(gpu) for at {k.pos} in `{k.host}`.",
    s!"extern \"C\" __global__ void {k.name}({", ".intercalate params}) \{",
    ] ++ pdlEntry ++ [
    "  clv_u64 clv_gid = ((clv_u64)blockIdx.x * (clv_u64)blockDim.x + (clv_u64)threadIdx.x)" ++
      (if k.lanes > 1 then s!" / {k.lanes}ull;" else ";"),
    "  if (clv_gid >= clv_n) return;",
    "  clv_u64 clv_i = clv_base + clv_gid;"] ++
    (if canTrap then ["  clv_u32 clv_tfv = 0u;"] else []) ++
    [s!"  {instName pfx k.entry 0}({", ".intercalate args});"] ++
    (if canTrap then ["  if (clv_tfv != 0u) atomicExch(clv_trap, 1u);"] else []) ++
    ["}", ""]
  pure {
    structs, datas, protos := st.protos.toList, funcs := st.out.toList, entry := kernel,
    usesBytes := st.usesBytes, usesRot64 := st.usesRot64 }

/-- Print one `par(gpu) for` kernel `k` as self-contained CUDA C++ source (NVRTC-ready). -/
def emitCU (k : Kernel) (m : Module) : Except String String := do
  let u ← emitGpuKernelUnit "" k m
  let mut dataLines : List String := []
  for (_, e, d) in u.datas do
    let ws := dataWords d.bytes e
    let body := ", ".intercalate (ws.map fun w => if e == 8 then s!"{w}ull" else s!"{w}u")
    dataLines := dataLines ++ [
      s!"__device__ static const {elemTy e} clv_d{e}_{sanitize d.name}[{max 1 ws.length}] = \{ {if ws.isEmpty then "0" else body} };"]
  let header := [
    s!"// Clever CUDA kernel {k.name}: the body of the par(gpu) for at {k.pos} in `{k.host}`.",
    "// One thread per chunk. Generated by `clever cuda`; do not edit.", ""]
  let lines := header ++ typePrelude ++
    (if u.usesBytes then byteHelpers else []) ++
    (if u.usesRot64 then rot64Helpers else []) ++
    (if u.structs.isEmpty then [] else u.structs ++ [""]) ++
    (if dataLines.isEmpty then [] else dataLines ++ [""]) ++
    u.protos ++ [""] ++ u.funcs ++ u.entry
  pure ("\n".intercalate lines)

/-! ## Standalone `kernel fun` emission (for `clever cuda --cu`) -/

private def isAggTy : Core.Ty → Bool
  | .array .. | .record .. | .tuple .. | .adt .. => true
  | _ => false

private def isThreadIdxParam (p : Core.Param) : Bool :=
  p.mode == .own &&
  (p.ty == .uint .w32 || p.ty == .uint .w64) &&
  ["i", "idx", "tid", "gid", "thread_id", "global_id"].contains p.name

/-- The `extern "C"` name of each `kernel fun` in a `.cu` file: `clever_kernel_` and the
function's name, so that it is neither a C++ keyword nor a name this file or CUDA declares; made
unique where two Clever names have the same spelling in C. -/
def kernelFunNames (names : List String) : List String := Id.run do
  let mut used : List String := []
  for n in names do
    let base := s!"clever_kernel_{sanitize n}"
    let mut name := base
    for i in [: used.length + 1] do
      if !used.contains name then break
      name := s!"{base}_{i + 2}"
    used := used ++ [name]
  return used

private def emitKernelFunUnit (pfx symbol : String) (core : Core.Program) (cf : Core.Func) (m : Module) :
    Except String EmittedUnit := do
  unless m.target == some .wasm do
    throw "CUDA backend: kernel fun module is not legalized (Legalize.legalizeWasmC)"
  let m := Flow.Unswitch.unswitchModule m
  let some entry := m.findFunc? cf.name
    | throw s!"CUDA backend: kernel fun `{cf.name}` not found after legalization"
  let who := s!"kernel fun {cf.name}"
  let mut bufStrides : List Nat := []
  let mut bufRo : List Bool := []
  let mut bufNames : List String := []
  let mut sretStride : Nat := 0
  if entry.sret then
    sretStride := Core.Ty.sizeOf core.recordEnv cf.ret
    bufStrides := bufStrides ++ [sretStride]
    bufRo := bufRo ++ [false]
    bufNames := bufNames ++ ["clv_sret"]
  -- Walk Core params to compute buffer strides & read-only flags matching Flow's pointer params
  let mut flowPos : Nat := if entry.sret then 1 else 0
  for p in cf.params do
    if p.ty.isUnit then continue
    match p.ty with
    | .slice _ =>
      let ro := p.mode != .refMut
      bufStrides := bufStrides ++ [0]
      bufRo := bufRo ++ [ro]
      bufNames := bufNames ++ [s!"clv_p_{sanitize p.name}"]
      flowPos := flowPos + 2
    | _ =>
      if p.mode == .ref || p.mode == .refMut || isAggTy p.ty then
        let flowId := entry.params.getD flowPos 0
        let ro := p.mode == .ref || (p.mode == .own && entry.readOnly.contains flowId)
        let stride := if p.mode == .refMut then Core.Ty.sizeOf core.recordEnv p.ty else 0
        bufStrides := bufStrides ++ [stride]
        bufRo := bufRo ++ [ro]
        bufNames := bufNames ++ [s!"clv_p_{sanitize p.name}"]
        flowPos := flowPos + 1
      else
        -- U128 / I128 split into 2 u64 params under legalizeWasmC; other scalars are 1 param
        let nFlow := match p.ty with | .uint .w128 | .sint .w128 => 2 | _ => 1
        flowPos := flowPos + nFlow
  let elems ← analyseRoots cf.pos who m cf.name bufStrides
  let traps := trapSet m
  let bufTys : List PTy := (List.range bufStrides.length).map fun i =>
    ⟨elems.getD (.buf i) 1, bufRo.getD i true, true⟩
  let bufRoots : List Root := (List.range bufStrides.length).map Root.buf
  let act : M Unit := do
    let _ ← instIndex cf.name bufTys bufRoots
    let mut done := 0
    for _ in [: 100000] do
      let all := (← get).insts
      if done ≥ all.size then break
      let (f, ptys, roots) := all[done]!
      printInstance pfx cf.pos who m elems traps done f ptys roots
      done := done + 1
  let ((), st) ← act.run {}
  let mut structs : List String := []
  for f in m.funcs do
    if f.results.length ≥ 2 then
      let n ← retTyName f.name f.results
      let mut fields : List String := []
      for (t, i) in f.results.zipIdx do
        match t with
        | .bv w => fields := fields ++ [s!"{← bvTy f.name w} r{i};"]
        | _ => throw s!"CUDA backend: `{f.name}`: a function cannot return a pointer"
      let line := s!"struct {n} \{ {" ".intercalate fields} };"
      unless structs.contains line do structs := structs ++ [line]
  let refs := m.funcs.flatMap (dataRefs ·.body)
  let mut datas : List (String × Nat × DataSeg) := []
  for d in m.datas do
    if !refs.contains d.name then continue
    let e := elems.getD (.data d.name) 1
    datas := datas ++ [(d.name, e, d)]
  let canTrap := traps.contains cf.name
  let useGidFirst := cf.ret.isUnit && match cf.params.head? with
    | some p => isThreadIdxParam p
    | none => false
  let mut kParams : List String := []
  let mut callArgs : List String := []
  let mut bIdx : Nat := 0
  let mut pIdx : Nat := 0
  if entry.sret then
    let pt := bufTys[0]!
    kParams := kParams ++ [s!"{pt.restrictStr} clv_sret"]
    let per := sretStride / pt.elem
    callArgs := callArgs ++ [s!"clv_sret + clv_gid * {per}ull"]
    bIdx := 1
    pIdx := 1
  for (p, idx) in cf.params.zipIdx do
    if p.ty.isUnit then continue
    let pn := s!"clv_p_{sanitize p.name}"
    match p.ty with
    | .slice _ =>
      let pt := bufTys[bIdx]!
      kParams := kParams ++ [s!"{pt.restrictStr} {pn}", s!"clv_u64 {pn}_len"]
      callArgs := callArgs ++ [pn, s!"{pn}_len"]
      bIdx := bIdx + 1
      pIdx := pIdx + 2
    | _ =>
      if p.mode == .ref || p.mode == .refMut || isAggTy p.ty then
        let pt := bufTys[bIdx]!
        let stride := bufStrides[bIdx]!
        kParams := kParams ++ [s!"{pt.restrictStr} {pn}"]
        if stride > 0 then
          let per := stride / pt.elem
          callArgs := callArgs ++ [s!"{pn} + clv_gid * {per}ull"]
        else
          callArgs := callArgs ++ [pn]
        bIdx := bIdx + 1
        pIdx := pIdx + 1
      else if idx == 0 && useGidFirst then
        if p.ty == .uint .w64 then callArgs := callArgs ++ ["clv_gid"]
        else callArgs := callArgs ++ ["(clv_u32)clv_gid"]
        pIdx := pIdx + 1
      else
        match p.ty with
        | .uint .w128 | .sint .w128 =>
          kParams := kParams ++ [s!"clv_u64 {pn}_lo", s!"clv_u64 {pn}_hi"]
          callArgs := callArgs ++ [s!"{pn}_lo", s!"{pn}_hi"]
          pIdx := pIdx + 2
        | _ =>
          let fid := entry.params.getD pIdx 0
          let ft ← match ((entry.findLocal? fid).map (·.ty) : Option VTy) with
            | some (.bv w) => bvTy cf.name w
            | _ => pure "clv_u64"
          kParams := kParams ++ [s!"{ft} {pn}"]
          callArgs := callArgs ++ [pn]
          pIdx := pIdx + 1
  -- Scalar return buffer when the `kernel fun` returns non-Unit without sret
  let hasRetBuf := !entry.results.isEmpty
  if hasRetBuf then
    let retTy ← retTyName cf.name entry.results
    kParams := kParams ++ [s!"{retTy}* CLV_RESTRICT clv_ret"]
  if canTrap then
    kParams := kParams ++ ["clv_u32* CLV_RESTRICT clv_trap"]
    callArgs := callArgs ++ ["&clv_tfv"]
  kParams := kParams ++ ["clv_u64 clv_n"]
  let callExpr := s!"{instName pfx cf.name 0}({", ".intercalate callArgs})"
  let callLines : List String :=
    if hasRetBuf then [s!"  clv_ret[clv_gid] = {callExpr};"]
    else [s!"  {callExpr};"]
  let kernel := [
    s!"// Clever CUDA kernel `{symbol}` (kernel fun {cf.name} at {cf.pos}).",
    s!"extern \"C\" __global__ void {symbol}({", ".intercalate kParams}) \{"] ++
    pdlEntry ++ [
    "  clv_u64 clv_gid = (clv_u64)blockIdx.x * (clv_u64)blockDim.x + (clv_u64)threadIdx.x;",
    "  if (clv_gid >= clv_n) return;"] ++
    (if canTrap then ["  clv_u32 clv_tfv = 0u;"] else []) ++
    callLines ++
    (if canTrap then ["  if (clv_tfv != 0u) atomicExch(clv_trap, 1u);"] else []) ++
    ["}", ""]
  pure {
    structs, datas, protos := st.protos.toList, funcs := st.out.toList, entry := kernel,
    usesBytes := st.usesBytes, usesRot64 := st.usesRot64 }

/-- Emit a single unified `.cu` file for all `par(gpu) for` kernels and standalone
`kernel fun` declarations (`clever cuda F --cu`). -/
def emitCUModule (ks : List (Kernel × Module))
    (kfs : List (Core.Program × Core.Func × Module)) : Except String String := do
  if ks.isEmpty && kfs.isEmpty then
    throw "CUDA backend: no GPU kernels (`par(gpu) for` or `kernel fun`) found in this program"
  let mut units : List EmittedUnit := []
  let mut idx := 0
  for (k, km) in ks do
    units := units ++ [← emitGpuKernelUnit s!"k{idx}" k km]
    idx := idx + 1
  for ((core, cf, km), symbol) in kfs.zip (kernelFunNames (kfs.map (·.2.1.name))) do
    units := units ++ [← emitKernelFunUnit s!"k{idx}" symbol core cf km]
    idx := idx + 1
  let usesBytes := units.any (·.usesBytes)
  let usesRot64 := units.any (·.usesRot64)
  let mut structs : List String := []
  let mut seenData : List (String × Nat) := []
  let mut dataLines : List String := []
  for u in units do
    for s in u.structs do
      unless structs.contains s do structs := structs ++ [s]
    for (name, e, d) in u.datas do
      if seenData.any (fun (n, w) => n == name && w == e) then continue
      seenData := (name, e) :: seenData
      let ws := dataWords d.bytes e
      let body := ", ".intercalate (ws.map fun w => if e == 8 then s!"{w}ull" else s!"{w}u")
      dataLines := dataLines ++ [
        s!"__device__ static const {elemTy e} clv_d{e}_{sanitize d.name}[{max 1 ws.length}] = \{ {if ws.isEmpty then "0" else body} };"]
  let header := [
    "// Generated by `clever cuda --cu` (CUDA C++). Do not edit.", ""]
  let mut lines := header ++ typePrelude ++
    (if usesBytes then byteHelpers else []) ++
    (if usesRot64 then rot64Helpers else []) ++
    (if structs.isEmpty then [] else structs ++ [""]) ++
    (if dataLines.isEmpty then [] else dataLines ++ [""])
  for u in units do
    lines := lines ++ u.protos ++ [""] ++ u.funcs ++ u.entry
  pure ("\n".intercalate lines)

/-! ## Launch stubs (C) -/

def cString (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
    else if c == '\t' then "\\t" else String.singleton c) ++ "\""

def cTy : W → String
  | .w1 => "bool" | .w8 => "uint8_t" | .w16 => "uint16_t" | .w32 => "uint32_t"
  | .w64 => "uint64_t" | .w128 => "unsigned __int128"

/-- The C launch stubs of the CUDA kernels, appended to the host C emitted by
`Backend.C.emitC`. Link with `runtime/clever_cuda.c -lcuda -lnvrtc -lm -lpthread`. -/
def emitStubs (ks : List (Kernel × String)) : String := Id.run do
  let mut out : List String := [
    "", "/* ---- CUDA launch stubs (clever cuda) ----",
    "   Each stub replaces one `par(gpu) for`: it hands the chunk buffers and the captured",
    "   scalars to runtime/clever_cuda.c, which compiles the embedded CUDA C++ kernel via",
    "   NVRTC and runs it with one GPU thread (or warp) per chunk. A launch over device",
    "   buffers is queued; the host waits in clv_cuda_sync (Flow/GpuFence.lean). */",
    "typedef struct { const char *name; const char *source; void *state;",
    "                 const unsigned char *ptx; uint64_t ptx_len; uint32_t lanes; } clv_cuda_kernel;",
    "typedef struct { void *ptr; uint64_t stride; int writable; uint64_t bytes; } clv_cuda_buf;",
    "extern void clv_cuda_launch(clv_cuda_kernel *k, uint64_t count,",
    "                            const clv_cuda_buf *bufs, uint32_t nbufs,",
    "                            const uint64_t *caps, uint32_t ncaps);",
    "extern void clv_cuda_sync(void);",
    s!"void {GpuFence.fenceName}(void) \{ clv_cuda_sync(); }", ""]
  for (k, cu) in ks do
    out := out ++ [s!"static const char {k.name}_src[] ="]
    out := out ++ ((cu.splitOn "\n").filter (· != "")).map fun l => "  " ++ cString (l ++ "\n")
    out := out ++ ["  ;"]
    out := out ++ [s!"static clv_cuda_kernel {k.name}_k = \{ \"{k.name}\", {k.name}_src, 0, 0, 0, {k.lanes} };"]
    let nc := k.strides.length
    let nb := nc + k.capBufs.length
    let ps := ["uint64_t count"] ++ (List.range nc).map (fun i => s!"uint8_t *b{i}") ++
      (k.capBufs.zipIdx.flatMap fun (_, j) => [s!"uint8_t *g{j}", s!"uint64_t gn{j}"]) ++
      k.caps.zipIdx.map fun (w, i) => s!"{cTy w} c{i}"
    out := out ++ [s!"void {k.name}({", ".intercalate ps}) \{", "  if (count == 0) return;"]
    let bufs := ((k.strides.zip k.writable).zipIdx.map fun ((s, w), i) =>
      s!"\{ b{i}, UINT64_C({s}), {if w then 1 else 0}, 0 }") ++
      k.capBufs.zipIdx.map fun (sc, j) => s!"\{ g{j}, 0, 0, gn{j} * UINT64_C({sc}) }"
    out := out ++ [s!"  clv_cuda_buf bufs[{max 1 nb}] = \{ {", ".intercalate bufs} };"]
    let caps := k.caps.zipIdx.map fun (_, i) => s!"(uint64_t)c{i}"
    out := out ++ [s!"  uint64_t caps[{max 1 caps.length}] = \{ {if caps.isEmpty then "0" else ", ".intercalate caps} };",
      s!"  clv_cuda_launch(&{k.name}_k, count, bufs, {nb}, caps, {caps.length});", "}", ""]
  return "\n".intercalate out

end Clever.Backend.Cuda
