import Clever.Flow.GpuKernel
import Clever.Flow.Legalize

/-!
# Clever.Backend.WGSL — WebGPU WGSL compute shaders (SPEC-v3 §5.8)

Compiles Clever GPU kernels — both `par(gpu) for` extracted loops (`Flow.GpuKernel.Kernel`)
and standalone `kernel fun` declarations (`Core.Func` with `isKernel = true`) — into valid,
self-contained **WebGPU WGSL 1.0** compute shaders (`@compute @workgroup_size(64)`).

## Pipeline & Values
Each kernel module is optimized and legalized via `Flow.Legalize.legalize .w32` (32-bit
limbs, SPEC-v3 §11.1): WGSL has no native `u64`/`i64` or `f64`.
* `bv 32` is WGSL `u32` (wrapping arithmetic matches Flow modulo `2^32`). Signed 32-bit ops
  (`sdiv`, `srem`, `ashr`, `slt`..`sge`) reinterpret via `bitcast<i32>`/`bitcast<u32>`.
* `U64`/`I64` are split into `(lo, hi)` `u32` pairs; `U128` into four `u32` limbs.
* Shifts mask counts with `& 31u` so every WGSL shift is strictly in range.
* `F32`/`FastF32` live in `u32` bit patterns and use WGSL `bitcast<f32>`/`bitcast<u32>` and
  native `f32` math helpers (`sqrt`, `fma`, `sin`, `cos`, `abs`, `min`, `max`). `F64` is
  rejected with a clear GPU profile error.

## Memory & Pointers (Core WGSL 1.0 — zero pointer extensions)
WGSL pointers do not support pointer arithmetic and core WGSL 1.0 does not allow
`ptr<storage, ...>` function parameters. Because the GPU kernel profile guarantees every
pointer local derives from a single static memory root (`buf k`, `data seg`, or `stack fn id`),
each pointer value is represented at run time simply as a `u32` element (or byte) offset into
its statically known root:
* Storage buffers (`@group(0) @binding(N) var<storage, read|read_write>`) are accessed
  directly at module scope (`array<u32>`, `array<f32>`, or `array<atomic<u32>>` for writable
  byte-packed buffers so concurrent sub-word writes never race).
* Constant data segments live in `var<private> ... : array<u32, N>`.
* Stack `alloca`s live in function-scope `var mN: array<u32, K>` and pass to callees as
  core-legal `ptr<function, array<u32, K>>` plus a `u32` offset.

## Control flow & Traps
* `block l [loop lp body]` and `loop l body` emit `loop { ... break; }`.
* Standalone `block l body` emits `switch (0u) { default: { ... } }`.
* `ite` emits `if (c != 0u) { ... } else { ... }`.
* Multi-level branches use a local `clv_br: u32` flag.
* Traps set a per-thread flag `clv_tf: ptr<function, u32>`, unwind, and the entry point
  records it via `atomicStore(&clv_trap[0u], 1u)` into `@group(0) @binding(B) var<storage, read_write> ... : array<atomic<u32>>`.
-/

namespace Clever.Backend.WGSL

open Clever.Flow
open Clever.Flow.GpuKernel (Kernel usesDefs flat sanitize)

/-! ## Identifier sanitization -/

/-- WGSL 1.0 keywords and reserved words (WGSL Spec §15). -/
def wgslReserved : List String := [
  "alias", "break", "case", "const", "const_assert", "continue", "continuing", "default",
  "diagnostic", "discard", "else", "enable", "false", "fn", "for", "if", "let", "loop",
  "override", "requires", "return", "struct", "switch", "true", "var", "while",
  "array", "atomic", "bool", "f16", "f32", "i32", "u32", "ptr", "sampler", "sampler_comparison",
  "vec2", "vec3", "vec4", "mat2x2", "mat2x3", "mat2x4", "mat3x2", "mat3x3", "mat3x4",
  "mat4x2", "mat4x3", "mat4x4", "texture_1d", "texture_2d", "texture_3d", "texture_cube",
  "NULL", "Self", "abstract", "active", "alignas", "alignof", "as", "asm", "asm_fragment",
  "async", "attribute", "auto", "await", "become", "binding_array", "cast", "catch", "class",
  "co_await", "co_return", "co_yield", "coherent", "column_major", "common", "compile",
  "compile_fragment", "concept", "const_cast", "consteval", "constexpr", "constinit", "crate",
  "debugger", "decltype", "delete", "demote", "demote_to_helper", "do", "dynamic_cast", "enum",
  "explicit", "export", "extends", "extern", "external", "fallthrough", "filter", "final",
  "finally", "friend", "from", "fxgroup", "get", "goto", "groupshared", "highp", "impl",
  "implements", "import", "inline", "instanceof", "interface", "layout", "lowp", "macro", "macro_rules",
  "match", "mediump", "meta", "mod", "module", "move", "mut", "mutable", "namespace", "new",
  "nil", "noexcept", "noinline", "nointerpolation", "non_coherent", "noncoherent", "noperspective", "null", "nullptr", "of",
  "operator", "package", "packoffset", "partition", "pass", "patch", "pixelfragment", "precise",
  "precision", "premerge", "priv", "protected", "pub", "public", "readonly", "ref", "regardless",
  "register", "reinterpret_cast", "require", "resource", "restrict", "self", "set", "shared",
  "sizeof", "smooth", "snorm", "static", "static_assert", "static_cast", "std", "subroutine",
  "super", "target", "template", "this", "thread_local", "throw", "trait", "try", "type",
  "typedef", "typeid", "typename", "typeof", "union", "unless", "unorm", "unsafe", "unsized",
  "use", "using", "varying", "vec", "virtual", "volatile", "wgsl", "where", "with", "writeonly", "yield",
  "in", "out", "inout", "uniform", "storage", "workgroup", "private", "function", "read",
  "write", "read_write", "sqrt", "fma", "sin", "cos", "abs", "min", "max", "select", "bitcast",
  "atomicLoad", "atomicStore", "atomicCompareExchangeWeak", "countLeadingZeros", "inverseSqrt"
]

/-- Predeclared names that shader entry points (`Gpu.emit`) use besides those: a kernel of such a
name would hide the function from them. -/
def wgslShaderBuiltins : List String := [
  "acos", "all", "any", "arrayLength", "asin", "atan", "atan2", "ceil", "clamp", "countOneBits",
  "cross", "degrees", "distance", "dot", "dpdx", "dpdy", "exp", "exp2", "faceForward", "floor",
  "fract", "fwidth", "length", "log", "log2", "mix", "normalize", "pow", "radians", "reflect",
  "refract", "reverseBits", "round", "saturate", "sign", "smoothstep", "step", "tan", "transpose",
  "trunc", "textureLoad", "textureSample", "textureSampleLevel", "subgroupShuffle"
]

/-- Sanitize a Clever identifier into a guaranteed-valid WGSL identifier (no leading `__`,
no leading digit, only `[A-Za-z0-9_]`, never a WGSL keyword/reserved word). -/
def sanitizeWgsl (s : String) : String :=
  let raw := sanitize s
  let raw := if raw.isEmpty then "v" else raw
  let raw := if raw.startsWith "__" || raw == "_" then "clv_" ++ raw.dropWhile (· == '_') else raw
  let raw := if raw.isEmpty then "clv_v" else raw
  let raw := if raw.front.isDigit then "clv_" ++ raw else raw
  if wgslReserved.contains raw then "clv_" ++ raw else raw

/-! ## Kernel descriptor -/

/-- A storage buffer binding of a WGSL compute entry point. -/
structure BufSpec where
  name      : String
  writable  : Bool
  /-- Bytes per thread (`0` for whole-buffer / slice / read-only capture). -/
  stride    : Nat := 0
  /-- Hint from Core types that elements are `f32` (honored when `elem == 4`). -/
  floatHint : Bool := false
  deriving Repr, Inhabited

/-- How each Flow parameter of `entry` (after `.w32` legalization) is fed by the `@compute`
entry point wrapper. -/
inductive ParamFeed where
  | buf (bufIdx : Nat)
  | uniform (uIdx : Nat)
  | gidLo
  | gidHi
  deriving Repr, Inhabited

/-- A single WGSL compute entry point and its legalized (`Target.w32`) Flow module. -/
structure WgslKernel where
  /-- WGSL entry point function name (sanitized, unique within a shader). -/
  name     : String
  /-- Name of the Flow entry function inside `module`. -/
  entry    : String
  /-- Legalized (`Target.w32`) Flow module for this kernel. -/
  module   : Flow.Module
  /-- Storage buffer bindings (`@binding(0 .. bufs.length - 1)`). -/
  bufs     : List BufSpec
  /-- Uniform `u32` scalar field names (after `count`, and `base_lo`/`base_hi` when `hasBase`). -/
  uniforms : List String
  /-- One feed per parameter of `entry`, in `entry.params` order. -/
  feeds    : List ParamFeed
  /-- Include `base_lo`/`base_hi` in params and add `clv_gid.x` as 64-bit `(lo, hi)` (`par(gpu)`). -/
  hasBase  : Bool := false
  /-- For a `kernel fun` returning a non-Unit value: whether the return value is `F32`/`FastF32`. -/
  retFloat : Bool := false
  pos      : Clever.Pos := {}
  what     : String := "wgsl"
  deriving Repr, Inhabited

/-! ## Memory root & pointer origin analysis -/

/-- A memory root within one kernel: buffer binding `k`, data segment `seg`, or stack `alloca`. -/
inductive Root where
  | buf (k : Nat)
  | data (seg : String)
  | stack (fn : String) (id : LocalId)
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

/-- Pointer parameter origin used to monomorphize helper functions per root. -/
inductive PtrOrigin where
  /-- Module-scope storage buffer `k`, `elem` bytes (1 or 4), `writable`, `isFloat`. -/
  | buf (k : Nat) (elem : Nat) (writable : Bool) (isFloat : Bool)
  /-- Module-scope private data array `seg`, `elem` bytes (1 or 4). -/
  | data (seg : String) (elem : Nat)
  /-- Caller stack array of `nWords` `u32` words, `elem` bytes (1 or 4). -/
  | stack (nWords : Nat) (elem : Nat)
  deriving Repr, BEq, Inhabited, DecidableEq, Hashable

/-- Concrete WGSL backing storage for a pointer local inside a function body. -/
inductive PtrLoc where
  | buf (varName : String) (elem : Nat) (writable : Bool) (isFloat : Bool)
  | data (varName : String) (elem : Nat)
  | localStack (allocaId : LocalId) (nWords : Nat) (elem : Nat)
  | paramStack (paramId : LocalId) (nWords : Nat) (elem : Nat)
  deriving Repr, BEq, Inhabited

def PtrLoc.elem : PtrLoc → Nat
  | .buf _ e _ _ | .data _ e | .localStack _ _ e | .paramStack _ _ e => e

def PtrLoc.isFloat : PtrLoc → Bool
  | .buf _ _ _ fl => fl
  | _ => false

def PtrLoc.isAtomic : PtrLoc → Bool
  | .buf _ e w _ => e == 1 && w
  | _ => false

/-- WGSL lvalue array expression for indexing (`arr[idx]`). -/
def PtrLoc.arrExpr : PtrLoc → String
  | .buf v .. => v
  | .data v .. => v
  | .localStack id .. => s!"m{id}"
  | .paramStack id .. => s!"(*p{id})"

structure RootInfo where
  widths : List Nat := []
  gcd    : Nat := 0
  force  : Bool := false
  size   : Nat := 0
  deriving Inhabited

structure ASt where
  info    : Std.HashMap Root RootInfo := {}
  links   : List (Root × Root) := []
  visited : Std.HashSet (String × List Root) := {}

abbrev AM := StateT ASt (Except String)

def profileErr {α : Type} (wk : WgslKernel) (msg : String) : Except String α :=
  throw (wk.pos.errorAt s!"{wk.what}: {msg}; this is outside the GPU kernel profile (SPEC-v3 §5.8)")

def note (r : Root) (f : RootInfo → RootInfo) : AM Unit :=
  modify fun s => { s with info := s.info.insert r (f (s.info.getD r {})) }

def noteAddr (r : Root) (a : Addr) (extra : Nat := 0) : AM Unit :=
  note r fun i => { i with gcd := Nat.gcd (Nat.gcd (Nat.gcd i.gcd extra) a.offset)
                                    (if a.index.isSome then a.scale else 0) }

def isPtr (f : Func) : Operand → Bool
  | .local id => (f.findLocal? id).map (·.ty == .ptr) |>.getD false
  | .imm .. => false

/-- Map every pointer local of `f` to its single static `Root`. Rejects runtime selection
between distinct roots. -/
def rootEnv (wk : WgslKernel) (f : Func) (args : List Root) :
    Except String (Std.HashMap LocalId Root) := do
  let ptrParams := f.params.filter fun id => isPtr f (.local id)
  unless ptrParams.length == args.length do
    throw s!"WGSL backend: internal error: `{f.name}` called with {args.length} pointers, expected {ptrParams.length}"
  let mut env : Std.HashMap LocalId Root := {}
  for (id, r) in ptrParams.zip args do env := env.insert id r
  let set (env : Std.HashMap LocalId Root) (d : LocalId) (r : Root) :
      Except String (Std.HashMap LocalId Root) :=
    match env[d]? with
    | some r0 =>
      if r0 == r then pure env
      else profileErr wk s!"in `{f.name}` a pointer is chosen at run time between different arrays"
    | none => pure (env.insert d r)
  let look (env : Std.HashMap LocalId Root) (o : Operand) : Except String Root :=
    match o with
    | .local id => match env[id]? with
      | some r => pure r
      | none => throw s!"WGSL backend: internal error: `{f.name}`: pointer local {id} has no known origin"
    | .imm .. => throw s!"WGSL backend: internal error: `{f.name}`: immediate used as a pointer"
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
        profileErr wk s!"in `{f.name}` a pointer is chosen at run time between different arrays"
      env ← set env d ra
    | _ => pure ()
  pure env

partial def analyseFunc (wk : WgslKernel) (m : Module) (fname : String) (args : List Root) :
    AM Unit := do
  if (← get).visited.contains (fname, args) then return
  modify fun s => { s with visited := s.visited.insert (fname, args) }
  let some f := m.findFunc? fname
    | throw s!"WGSL backend: internal error: unknown function `{fname}`"
  let env ← liftM (m := Except String) (rootEnv wk f args)
  let look (o : Operand) : AM Root :=
    match o with
    | .local id => match env[id]? with
      | some r => pure r
      | none => throw s!"WGSL backend: internal error: `{f.name}`: pointer local {id} has no known origin"
    | .imm .. => throw s!"WGSL backend: internal error: `{f.name}`: immediate used as a pointer"
  for i in flat f.body do
    match i with
    | .alloca d size _ =>
      note (.stack f.name d) fun i => { i with gcd := Nat.gcd i.gcd size, size := max i.size size }
    | .dataAddr _ seg =>
      let n := (m.findData? seg).map (·.bytes.size) |>.getD 0
      note (.data seg) fun i => { i with gcd := Nat.gcd i.gcd n, size := max i.size n }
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
      analyseFunc wk m callee roots
    | _ => pure ()

/-- Determine element size (`4` for word-addressed `u32`/`f32`, or `1` for byte-packed)
and stack byte sizes for every root of `wk`. -/
def analyse (wk : WgslKernel) :
    Except String (Std.HashMap Root Nat × Std.HashMap Root Nat × List (Root × Root)) := do
  let m := wk.module
  let entryPtrRoots : List Root := wk.feeds.filterMap fun
    | .buf k => some (.buf k)
    | _ => none
  let init : AM Unit := do
    for (b, i) in wk.bufs.zipIdx do
      note (.buf i) fun info => { info with gcd := Nat.gcd info.gcd b.stride }
    analyseFunc wk m wk.entry entryPtrRoots
  let ((), st) ← init.run {}
  let mut e : Std.HashMap Root Nat := {}
  let mut sz : Std.HashMap Root Nat := {}
  for (r, i) in st.info.toList do
    sz := sz.insert r i.size
    let w := if i.force then 1 else match i.widths with
      | [] => 0
      | [4] => if i.gcd % 4 == 0 then 4 else 1
      | _ => 1
    e := e.insert r w
  for _ in [: st.links.length + 2] do
    for (a, b) in st.links do
      let ea := e.getD a 0
      let eb := e.getD b 0
      let ga := (st.info.getD a {}).gcd
      let gb := (st.info.getD b {}).gcd
      if ea == eb then continue
      if ea == 0 && eb == 4 && ga % 4 == 0 then e := e.insert a 4
      else if eb == 0 && ea == 4 && gb % 4 == 0 then e := e.insert b 4
      else
        e := e.insert a 1
        e := e.insert b 1
  for (r, w) in e.toList do
    if w == 0 then
      let g := (st.info.getD r {}).gcd
      e := e.insert r (if g % 4 == 0 then 4 else 1)
  pure (e, sz, st.links)

/-- Infer which `elem == 4` storage buffers hold `f32` values (for idiomatic `array<f32>`
bindings). Always safe: falls back to `array<u32>` if any access is non-float or linked via
`memcpy` to a non-float root. -/
def inferFloatBufs (wk : WgslKernel) (elems : Std.HashMap Root Nat) (links : List (Root × Root)) :
    Array Bool := Id.run do
  let m := wk.module
  let nb := wk.bufs.length
  let mut floatLocals : Std.HashMap String (Std.HashSet LocalId) := {}
  for f in m.funcs do
    let mut fl : Std.HashSet LocalId := {}
    let isF32Res (fp : FloatPrim) : Bool := match fp.exact with
      | .add .w32 | .sub .w32 | .mul .w32 | .div .w32 | .sqrt .w32 | .rsqrt .w32 | .fma .w32
      | .neg .w32 | .abs .w32 | .ofInt _ _ .w32 | .fromBits .w32 | .relabel .w32 => true
      | _ => false
    let isF32Arg (fp : FloatPrim) : Bool := match fp.exact with
      | .add .w32 | .sub .w32 | .mul .w32 | .div .w32 | .sqrt .w32 | .rsqrt .w32 | .fma .w32
      | .neg .w32 | .abs .w32 | .cmp _ .w32 | .toInt _ .w32 _ | .toIntOk _ .w32 _
      | .toBits .w32 | .relabel .w32 => true
      | _ => false
    for i in flat f.body do
      match i with
      | .prim ds (.float fp) args =>
        if isF32Res fp then
          for d in ds do fl := fl.insert d
        if isF32Arg fp then
          for a in args do
            if let .local id := a then fl := fl.insert id
      | _ => pure ()
    -- propagate through mov / select
    for _ in [: 4] do
      for i in flat f.body do
        match i with
        | .mov d (.local s) =>
          if fl.contains d || fl.contains s then fl := (fl.insert d).insert s
        | .select d (.bv .w32) _ a b =>
          let af := match a with | .local id => fl.contains id | _ => false
          let bf := match b with | .local id => fl.contains id | _ => false
          if fl.contains d || af || bf then
            fl := fl.insert d
            if let .local id := a then fl := fl.insert id
            if let .local id := b then fl := fl.insert id
        | _ => pure ()
    floatLocals := floatLocals.insert f.name fl
  -- Track per-buffer float/non-float evidence across entry (and direct helpers).
  let mut sawFloat := Array.replicate nb false
  let mut sawInt := Array.replicate nb false
  let entryPtrRoots : List Root := wk.feeds.filterMap fun
    | .buf k => some (.buf k)
    | _ => none
  if let some ef := m.findFunc? wk.entry then
    if let .ok env := rootEnv wk ef entryPtrRoots then
      let fl := floatLocals.getD ef.name {}
      for i in flat ef.body do
        match i with
        | .load d .w32 a =>
          if let .local bid := a.base then
            if let some (.buf k) := env[bid]? then
              if k < nb then
                if fl.contains d then sawFloat := sawFloat.set! k true
                else sawInt := sawInt.set! k true
        | .store .w32 a (.local v) =>
          if let .local bid := a.base then
            if let some (.buf k) := env[bid]? then
              if k < nb then
                if fl.contains v then sawFloat := sawFloat.set! k true
                else sawInt := sawInt.set! k true
        | _ => pure ()
  let mut res := Array.replicate nb false
  for i in [: nb] do
    let hint := (wk.bufs[i]!).floatHint
    let okElem := elems.getD (.buf i) 1 == 4
    let isLinkedNonBuf := links.any fun (a, b) => a == .buf i || b == .buf i
    let inferred := sawFloat[i]! && !sawInt[i]!
    res := res.set! i (okElem && !isLinkedNonBuf && (hint || inferred))
  return res

/-! ## Shared WGSL helpers -/

/-- Pure 32-bit unsigned high-product (`mulhiU 32`) using 16-bit halves (zero 64-bit types). -/
def mulhiU32Helper : String :=
"fn clv_mulhi_u32(a: u32, b: u32) -> u32 {
  let a0: u32 = a & 0xffffu;
  let a1: u32 = a >> 16u;
  let b0: u32 = b & 0xffffu;
  let b1: u32 = b >> 16u;
  let p00: u32 = a0 * b0;
  let p01: u32 = a0 * b1;
  let p10: u32 = a1 * b0;
  let p11: u32 = a1 * b1;
  let t: u32 = (p00 >> 16u) + (p01 & 0xffffu) + (p10 & 0xffffu);
  return p11 + (p01 >> 16u) + (p10 >> 16u) + (t >> 16u);
}
"

/-- 32-bit bit rotations with safe shift masking. -/
def rotHelpers : String :=
"fn clv_rotl_u32(x: u32, k: u32) -> u32 {
  let s: u32 = k & 31u;
  if (s == 0u) {
    return x;
  }
  return (x << s) | (x >> (32u - s));
}

fn clv_rotr_u32(x: u32, k: u32) -> u32 {
  let s: u32 = k & 31u;
  if (s == 0u) {
    return x;
  }
  return (x >> s) | (x << (32u - s));
}
"

/-- Exact binary32 for the `F32` operations (SPEC-v3 §5.7), after `Metal.floatHelpers` with
64-bit integers as `(lo, hi)` pairs: round to nearest even, subnormals kept, every NaN result the
canonical quiet NaN. WGSL promises none of that: `/` and `sqrt` may be several ulps off, `fma` may
round twice, subnormals may be flushed, and infinities and NaNs may be assumed away. `+` and `*`
of finite values are correctly rounded, so those use the hardware wherever flushing cannot have
changed the result. -/
def exactFloatHelpers : String :=
"// Exact binary32 (round to nearest even, subnormals kept) in 32-bit integers
fn clv_sf_shl(v: vec2<u32>, n: u32) -> vec2<u32> {
  if (n == 0u) { return v; }
  if (n >= 32u) { return vec2<u32>(0u, v.x << (n - 32u)); }
  return vec2<u32>(v.x << n, (v.y << n) | (v.x >> (32u - n)));
}

// v >> n for n < 64, with the bits shifted out or-ed into the lowest one
fn clv_sf_shr(v: vec2<u32>, n: u32) -> vec2<u32> {
  if (n == 0u) { return v; }
  if (n >= 32u) {
    let k: u32 = n - 32u;
    let lost: bool = (v.x | (v.y & ((1u << k) - 1u))) != 0u;
    return vec2<u32>((v.y >> k) | select(0u, 1u, lost), 0u);
  }
  let lost: bool = (v.x & ((1u << n) - 1u)) != 0u;
  return vec2<u32>((v.x >> n) | (v.y << (32u - n)) | select(0u, 1u, lost), v.y >> n);
}

// the highest set bit of v, which is not zero
fn clv_sf_top(v: vec2<u32>) -> u32 {
  if (v.y != 0u) { return 63u - countLeadingZeros(v.y); }
  return 31u - countLeadingZeros(v.x);
}

// (-1)^s * v * 2^e0, rounded once; the lowest bit of a v of 27 bits or more may be a sticky bit
fn clv_sf_round(s: u32, e0: i32, v: vec2<u32>) -> u32 {
  if ((v.x | v.y) == 0u) { return s << 31u; }
  // m: 26 bits (the significand, a round bit and a sticky bit), or fewer for a subnormal
  let top: i32 = i32(clv_sf_top(v));
  let sh: i32 = max(top - 25, -151 - e0);
  if (sh > 63) { return s << 31u; }
  var m: u32;
  if (sh >= 0) { m = clv_sf_shr(v, u32(sh)).x; } else { m = clv_sf_shl(v, u32(-sh)).x; }
  let low: u32 = m & 3u;
  m = m >> 2u;
  if (low == 3u || (low == 2u && (m & 1u) != 0u)) { m = m + 1u; }
  if (m < 0x800000u) { return (s << 31u) | m; }
  // m carries its own hidden bit, and a round up to 2^24, into the exponent field
  let be: i32 = e0 + sh + 2 + 149;
  if (be >= 254) { return (s << 31u) | 0x7f800000u; }
  return (s << 31u) | ((u32(be) << 23u) + m);
}

fn clv_sf_isnan(x: u32) -> bool { return (x & 0x7fffffffu) > 0x7f800000u; }
fn clv_sf_isinf(x: u32) -> bool { return (x & 0x7fffffffu) == 0x7f800000u; }

// a finite x is sig * 2^exp
fn clv_sf_sig(x: u32) -> u32 {
  return (x & 0x7fffffu) | select(0u, 0x800000u, (x & 0x7f800000u) != 0u);
}
fn clv_sf_exp(x: u32) -> i32 { return max(i32((x >> 23u) & 0xffu), 1) - 150; }

// (-1)^sa * a * 2^ea + (-1)^sb * b * 2^eb, neither zero, rounded once
fn clv_sf_addm(sa: u32, ea: i32, a: vec2<u32>, sb: u32, eb: i32, b: vec2<u32>) -> u32 {
  // both with highest bit 61, the larger exponent first
  let na: u32 = 61u - clv_sf_top(a);
  let nb: u32 = 61u - clv_sf_top(b);
  var x: vec2<u32> = clv_sf_shl(a, na);
  var y: vec2<u32> = clv_sf_shl(b, nb);
  var ex: i32 = ea - i32(na);
  var ey: i32 = eb - i32(nb);
  var sx: u32 = sa;
  var sy: u32 = sb;
  if (ex < ey || (ex == ey && (x.y < y.y || (x.y == y.y && x.x < y.x)))) {
    let tv: vec2<u32> = x; x = y; y = tv;
    let te: i32 = ex; ex = ey; ey = te;
    let ts: u32 = sx; sx = sy; sy = ts;
  }
  y = clv_sf_shr(y, u32(min(ex - ey, 63)));
  if (sx == sy) {
    let lo: u32 = x.x + y.x;
    return clv_sf_round(sx, ex, vec2<u32>(lo, x.y + y.y + select(0u, 1u, lo < x.x)));
  }
  let d: vec2<u32> = vec2<u32>(x.x - y.x, x.y - y.y - select(0u, 1u, x.x < y.x));
  if ((d.x | d.y) == 0u) { return 0u; }
  return clv_sf_round(sx, ex, d);
}

fn clv_sf_add(x: u32, y: u32) -> u32 {
  if (clv_sf_isnan(x) || clv_sf_isnan(y)) { return 0x7fc00000u; }
  if (clv_sf_isinf(x)) { return select(x, 0x7fc00000u, clv_sf_isinf(y) && x != y); }
  if (clv_sf_isinf(y)) { return y; }
  let mx: u32 = clv_sf_sig(x);
  let my: u32 = clv_sf_sig(y);
  if (mx == 0u && my == 0u) { return x & y; }
  if (mx == 0u) { return y; }
  if (my == 0u) { return x; }
  return clv_sf_addm(x >> 31u, clv_sf_exp(x), vec2<u32>(mx, 0u),
                     y >> 31u, clv_sf_exp(y), vec2<u32>(my, 0u));
}

fn clv_sf_mul(x: u32, y: u32) -> u32 {
  let s: u32 = (x ^ y) >> 31u;
  if (clv_sf_isnan(x) || clv_sf_isnan(y)) { return 0x7fc00000u; }
  let mx: u32 = clv_sf_sig(x);
  let my: u32 = clv_sf_sig(y);
  if (clv_sf_isinf(x) || clv_sf_isinf(y)) {
    return select((s << 31u) | 0x7f800000u, 0x7fc00000u, mx == 0u || my == 0u);
  }
  return clv_sf_round(s, clv_sf_exp(x) + clv_sf_exp(y), vec2<u32>(mx * my, clv_mulhi_u32(mx, my)));
}

fn clv_sf_finite(x: u32) -> bool { return (x & 0x7f800000u) != 0x7f800000u; }

fn clv_f32_add(x: u32, y: u32) -> u32 {
  let r: u32 = bitcast<u32>(bitcast<f32>(x) + bitcast<f32>(y));
  // a result of at least 2^-101 is the same with subnormal operands flushed
  if (clv_sf_finite(x) && clv_sf_finite(y) && clv_sf_finite(r) &&
      (r & 0x7fffffffu) >= 0x0d000000u) { return r; }
  return clv_sf_add(x, y);
}

fn clv_f32_sub(x: u32, y: u32) -> u32 {
  // a NaN stays one with its sign flipped
  return clv_f32_add(x, y ^ 0x80000000u);
}

fn clv_f32_mul(x: u32, y: u32) -> u32 {
  let r: u32 = bitcast<u32>(bitcast<f32>(x) * bitcast<f32>(y));
  // flushing makes a product zero, or a rounded one at the edge of the subnormals
  if (clv_sf_finite(x) && clv_sf_finite(y) && clv_sf_finite(r) &&
      (r & 0x7fffffffu) >= 0x01000000u) { return r; }
  return clv_sf_mul(x, y);
}

fn clv_f32_fma(x: u32, y: u32, z: u32) -> u32 {
  let s: u32 = (x ^ y) >> 31u;
  if (clv_sf_isnan(x) || clv_sf_isnan(y) || clv_sf_isnan(z)) { return 0x7fc00000u; }
  let mx: u32 = clv_sf_sig(x);
  let my: u32 = clv_sf_sig(y);
  if (clv_sf_isinf(x) || clv_sf_isinf(y)) {
    if (mx == 0u || my == 0u || (clv_sf_isinf(z) && (z >> 31u) != s)) { return 0x7fc00000u; }
    return (s << 31u) | 0x7f800000u;
  }
  if (clv_sf_isinf(z)) { return z; }
  let mz: u32 = clv_sf_sig(z);
  if (mx == 0u || my == 0u) {
    if (mz == 0u) { return (s << 31u) & z; }
    return z;
  }
  let e: i32 = clv_sf_exp(x) + clv_sf_exp(y);
  let p: vec2<u32> = vec2<u32>(mx * my, clv_mulhi_u32(mx, my));
  if (mz == 0u) { return clv_sf_round(s, e, p); }
  return clv_sf_addm(s, e, p, z >> 31u, clv_sf_exp(z), vec2<u32>(mz, 0u));
}

fn clv_f32_div(x: u32, y: u32) -> u32 {
  let s: u32 = (x ^ y) >> 31u;
  if (clv_sf_isnan(x) || clv_sf_isnan(y)) { return 0x7fc00000u; }
  if (clv_sf_isinf(x)) { return select((s << 31u) | 0x7f800000u, 0x7fc00000u, clv_sf_isinf(y)); }
  if (clv_sf_isinf(y)) { return s << 31u; }
  var mx: u32 = clv_sf_sig(x);
  var my: u32 = clv_sf_sig(y);
  if (my == 0u) { return select((s << 31u) | 0x7f800000u, 0x7fc00000u, mx == 0u); }
  if (mx == 0u) { return s << 31u; }
  let nx: u32 = countLeadingZeros(mx) - 8u;
  let ny: u32 = countLeadingZeros(my) - 8u;
  mx = mx << nx;
  my = my << ny;
  // long division, 26 bits after the first: mx * 2^26 = q * my + r
  let q0: u32 = (mx << 8u) / my;
  let r0: u32 = (mx << 8u) - q0 * my;
  let q1: u32 = (r0 << 8u) / my;
  let r1: u32 = (r0 << 8u) - q1 * my;
  let q2: u32 = (r1 << 8u) / my;
  let r2: u32 = (r1 << 8u) - q2 * my;
  let q3: u32 = (r2 << 2u) / my;
  let r3: u32 = (r2 << 2u) - q3 * my;
  let q: u32 = (q0 << 18u) | (q1 << 10u) | (q2 << 2u) | q3;
  let e: i32 = (clv_sf_exp(x) - i32(nx)) - (clv_sf_exp(y) - i32(ny)) - 26;
  return clv_sf_round(s, e - 1, vec2<u32>((q << 1u) | select(0u, 1u, r3 != 0u), 0u));
}

fn clv_f32_sqrt(x: u32) -> u32 {
  if ((x & 0x7fffffffu) == 0u) { return x; }
  if (clv_sf_isnan(x) || (x >> 31u) != 0u) { return 0x7fc00000u; }
  if (x == 0x7f800000u) { return x; }
  // x = m * 2^(e - 23) with m in [2^23, 2^25) and e even
  var m: u32 = clv_sf_sig(x);
  let n: u32 = countLeadingZeros(m) - 8u;
  m = m << n;
  var e: i32 = clv_sf_exp(x) - i32(n) + 23;
  if ((e & 1) != 0) { m = m << 1u; e = e - 1; }
  // one bit of the root at a time (25 of them)
  var rem: u32 = m << 1u;
  var twice: u32 = 0u;
  var root: u32 = 0u;
  for (var bit: u32 = 0x1000000u; bit != 0u; bit = bit >> 1u) {
    let t: u32 = twice + bit;
    if (t <= rem) {
      twice = t + bit;
      rem = rem - t;
      root = root + bit;
    }
    rem = rem << 1u;
  }
  let up: u32 = (root + (root & select(0u, 1u, rem != 0u))) >> 1u;
  return u32(e / 2 + 126) * 0x800000u + up;
}
"

/-- Pure WGSL 1.0 float & math helper library: the `_fast` operations of `FastF32` (`sqrt`, `fma`, `sin`, `cos`, `abs`, `min`, `max`,
`bitcast<f32>`/`bitcast<u32>`, bit-level IEEE comparisons, and exact 32-bit-limb `u64`/`i64`
conversions). Emitted when a shader uses `F32`/`FastF32` operations. -/
def emitFloatMathHelpers : String :=
"// Clever WGSL float & math helpers (pure 32-bit WebGPU WGSL 1.0)
fn clv_f32_add_fast(x: u32, y: u32) -> u32 {
  return bitcast<u32>(bitcast<f32>(x) + bitcast<f32>(y));
}

fn clv_f32_sub_fast(x: u32, y: u32) -> u32 {
  return bitcast<u32>(bitcast<f32>(x) - bitcast<f32>(y));
}

fn clv_f32_mul_fast(x: u32, y: u32) -> u32 {
  return bitcast<u32>(bitcast<f32>(x) * bitcast<f32>(y));
}

fn clv_f32_div_fast(x: u32, y: u32) -> u32 {
  return bitcast<u32>(bitcast<f32>(x) / bitcast<f32>(y));
}

fn clv_f32_sqrt_fast(x: u32) -> u32 {
  return bitcast<u32>(sqrt(bitcast<f32>(x)));
}

fn clv_f32_fma_fast(a: u32, b: u32, c: u32) -> u32 {
  return bitcast<u32>(fma(bitcast<f32>(a), bitcast<f32>(b), bitcast<f32>(c)));
}

fn clv_f32_abs(x: u32) -> u32 {
  return bitcast<u32>(abs(bitcast<f32>(x)));
}

fn clv_f32_min(a: u32, b: u32) -> u32 {
  return bitcast<u32>(min(bitcast<f32>(a), bitcast<f32>(b)));
}

fn clv_f32_max(a: u32, b: u32) -> u32 {
  return bitcast<u32>(max(bitcast<f32>(a), bitcast<f32>(b)));
}

fn clv_f32_sin(x: u32) -> u32 {
  return bitcast<u32>(sin(bitcast<f32>(x)));
}

fn clv_f32_cos(x: u32) -> u32 {
  return bitcast<u32>(cos(bitcast<f32>(x)));
}

fn clv_f32_isnan(x: u32) -> bool {
  return (x & 0x7fffffffu) > 0x7f800000u;
}

fn clv_f32_cmp_key(x: u32) -> i32 {
  let mag: i32 = i32(x & 0x7fffffffu);
  return select(mag, -mag, (x >> 31u) != 0u);
}

fn clv_f32_of_u64(lo: u32, hi: u32) -> u32 {
  if (hi == 0u) {
    return bitcast<u32>(f32(lo));
  }
  let lz: u32 = countLeadingZeros(hi);
  let bit: u32 = 63u - lz;
  let sh: u32 = bit - 23u;
  var q: u32 = 0u;
  var rem_hi: u32 = 0u;
  var rem_lo: u32 = 0u;
  var half_hi: u32 = 0u;
  var half_lo: u32 = 0u;
  if (sh < 32u) {
    q = (hi << (32u - sh)) | (lo >> sh);
    rem_lo = lo & ((1u << sh) - 1u);
    half_lo = 1u << (sh - 1u);
  } else if (sh == 32u) {
    q = hi;
    rem_lo = lo;
    half_lo = 0x80000000u;
  } else {
    let s2: u32 = sh - 32u;
    q = hi >> s2;
    rem_hi = hi & ((1u << s2) - 1u);
    rem_lo = lo;
    half_hi = 1u << (s2 - 1u);
  }
  let gt: bool = (rem_hi > half_hi) || ((rem_hi == half_hi) && (rem_lo > half_lo));
  let eq: bool = (rem_hi == half_hi) && (rem_lo == half_lo);
  var mant: u32 = q;
  var exp: u32 = bit + 127u;
  if (gt || (eq && ((mant & 1u) != 0u))) {
    mant = mant + 1u;
    if (mant >= 0x1000000u) {
      mant = mant >> 1u;
      exp = exp + 1u;
    }
  }
  return (exp << 23u) | (mant & 0x7fffffu);
}

fn clv_f32_of_i64(lo: u32, hi: u32) -> u32 {
  if ((hi & 0x80000000u) != 0u) {
    let nlo: u32 = 0u - lo;
    let nhi: u32 = (0u - hi) - select(0u, 1u, lo != 0u);
    return clv_f32_of_u64(nlo, nhi) | 0x80000000u;
  }
  return clv_f32_of_u64(lo, hi);
}

fn clv_f32_to_u64(x: u32) -> vec2<u32> {
  if ((x & 0x80000000u) != 0u) {
    return vec2<u32>(0u, 0u);
  }
  let e_raw: u32 = (x >> 23u) & 0xffu;
  if (e_raw < 127u || e_raw >= 191u) {
    return vec2<u32>(0u, 0u);
  }
  let exp: u32 = e_raw - 127u;
  let sig: u32 = (x & 0x7fffffu) | 0x800000u;
  if (exp <= 23u) {
    return vec2<u32>(sig >> (23u - exp), 0u);
  } else if (exp < 55u) {
    let sh: u32 = exp - 23u;
    return vec2<u32>(sig << sh, sig >> (32u - sh));
  } else {
    return vec2<u32>(0u, sig << (exp - 55u));
  }
}

fn clv_f32_to_i64(x: u32) -> vec2<u32> {
  let neg: bool = (x & 0x80000000u) != 0u;
  let mag: u32 = x & 0x7fffffffu;
  let e_raw: u32 = (mag >> 23u) & 0xffu;
  if (e_raw < 127u) {
    return vec2<u32>(0u, 0u);
  }
  if (neg && (mag == 0x5f000000u)) {
    return vec2<u32>(0u, 0x80000000u);
  }
  if (e_raw >= 190u) {
    return vec2<u32>(0u, 0u);
  }
  let u: vec2<u32> = clv_f32_to_u64(mag);
  if (neg) {
    let nlo: u32 = 0u - u.x;
    let nhi: u32 = (0u - u.y) - select(0u, 1u, u.x != 0u);
    return vec2<u32>(nlo, nhi);
  }
  return u;
}
"

/-- Its argument, as a value known only at run time. WGSL evaluates an expression of constants in
the validator, where an overflow, a zero divisor or an infinity is an error. -/
def runtimeHelper : String :=
"fn clv_rt(x: u32) -> u32 {
  return x;
}
"

/-! ## Printing one kernel -/

structure PSt where
  /-- Monomorphized helper instances: `(fname, ptr parameter origins)`. -/
  insts     : Array (String × List PtrOrigin) := #[]
  out       : Array String := #[]
  retArities : Array Nat := #[]
  useMulhi  : Bool := false
  useRot    : Bool := false
  useFloat  : Bool := false
  /-- `F32` arithmetic, by `exactFloatHelpers`. -/
  useExact  : Bool := false
  /-- An immediate behind `runtimeHelper`. -/
  useRt     : Bool := false

abbrev M := StateT PSt (Except String)

def emit (line : String) : M Unit := modify fun s => { s with out := s.out.push line }

def fail {α : Type} (msg : String) : M α := throw s!"WGSL backend: {msg}"

def instIndex (f : String) (origins : List PtrOrigin) : M Nat := do
  let s ← get
  match s.insts.findIdx? (· == (f, origins)) with
  | some i => pure i
  | none =>
    set { s with insts := s.insts.push (f, origins) }
    pure s.insts.size

def instName (kPrefix f : String) (i : Nat) : String :=
  sanitizeWgsl s!"clv_{kPrefix}_f{i}_{sanitize f}"

def retStructName (n : Nat) : String := s!"ClvRet_{n}"

def noteRetArity (n : Nat) : M Unit := do
  if n ≥ 2 then
    modify fun s =>
      if s.retArities.contains n then s else { s with retArities := s.retArities.push n }

def retTyStr (fname : String) (rs : List VTy) : M String := do
  match rs with
  | [] => pure ""
  | [.bv .w32] => pure " -> u32"
  | rs =>
    if rs.all (· == .bv .w32) then
      noteRetArity rs.length
      pure s!" -> {retStructName rs.length}"
    else fail s!"`{fname}`: unsupported return type after w32 legalization"

def litU32 (n : Nat) : String := s!"{n % 2 ^ 32}u"

inductive Frame where
  | block (l : String)
  | loop (l : String)
  /-- `block exit [loop l ..]` emitted as one `loop { ... break; }`. -/
  | merged (exit l : String)

structure FCtx where
  kPrefix   : String
  wk        : WgslKernel
  m         : Module
  elems     : Std.HashMap Root Nat
  sizes     : Std.HashMap Root Nat
  bufNames  : Array String
  f         : Func
  locals    : Std.HashMap LocalId Local
  plocs     : Std.HashMap LocalId PtrLoc
  labels    : Std.HashMap String Nat
  traps     : Std.HashSet String
  retZero   : String

def FCtx.fname (fc : FCtx) : String := fc.f.name

def localTy (fc : FCtx) (id : LocalId) : M VTy :=
  match fc.locals[id]? with
  | some l => pure l.ty
  | none => fail s!"`{fc.fname}`: undeclared local {id}"

def opnd (_fc : FCtx) : Operand → String
  | .local id => s!"l{id}"
  | .imm _ n => litU32 n

/-- An operand of an operation WGSL would evaluate, and may reject, at compile time: an immediate
goes through `clv_rt`. -/
def rtOpnd (fc : FCtx) (o : Operand) : M String := do
  if o matches .imm .. then
    modify fun s => { s with useRt := true }
    pure s!"clv_rt({opnd fc o})"
  else pure (opnd fc o)

/-- `bitcast<f32>` of an operand; not a constant expression if it is an infinity or a NaN. -/
def floatOpnd (fc : FCtx) (o : Operand) : M String := do
  let special := match o with | .imm _ n => (n / 2 ^ 23) % 256 == 255 | _ => false
  pure s!"bitcast<f32>({← if special then rtOpnd fc o else pure (opnd fc o)})"

def plocOf (fc : FCtx) (o : Operand) : M PtrLoc :=
  match o with
  | .local id => match fc.plocs[id]? with
    | some p => pure p
    | none => fail s!"`{fc.fname}`: pointer local {id} has no known origin"
  | .imm .. => fail s!"`{fc.fname}`: immediate used as a pointer"

/-- Compute `index * scale + offset` in units of `e` bytes (`e ∈ {1, 4}`), as a `u32` expression. -/
def offExpr (fc : FCtx) (a : Addr) (e : Nat) : M String := do
  unless a.offset % e == 0 && (a.index.isNone || a.scale % e == 0) do
    fail s!"`{fc.fname}`: internal error: address not a multiple of element size {e}"
  match a.index with
  | none => pure s!"{(a.offset % 2 ^ 32) / e}u"
  | some (.imm _ n) => pure s!"{((n * a.scale + a.offset) % 2 ^ 32) / e}u"
  | some ix =>
    let i := opnd fc ix
    let scaled := if a.scale / e == 1 then i else s!"({i} * {a.scale / e}u)"
    pure (if a.offset == 0 then scaled else s!"({scaled} + {(a.offset % 2 ^ 32) / e}u)")

/-- Total offset `base_off + addr_off` as a `u32` expression. -/
def fullOffExpr (fc : FCtx) (a : Addr) (e : Nat) : M String := do
  let b := opnd fc a.base
  let off ← offExpr fc a e
  if off == "0u" then pure b else pure s!"({b} + {off})"

/-- Expression reading one byte from `ploc` at byte-offset expression `posExpr`. -/
def readByteExpr (ploc : PtrLoc) (posExpr : String) : String :=
  let arr := ploc.arrExpr
  if ploc.isAtomic then
    s!"((atomicLoad(&{arr}[({posExpr}) >> 2u]) >> ((({posExpr}) & 3u) * 8u)) & 0xffu)"
  else
    s!"(({arr}[({posExpr}) >> 2u] >> ((({posExpr}) & 3u) * 8u)) & 0xffu)"

/-- Emit statements storing byte `byteExpr` into `ploc` at byte-offset expression `posExpr`. -/
def emitStoreByte (ind : String) (ploc : PtrLoc) (posExpr byteExpr : String) : M Unit := do
  let arr := ploc.arrExpr
  if ploc.isAtomic then
    emit s!"{ind}\{"
    emit s!"{ind}  let clv_bp: u32 = {posExpr};"
    emit s!"{ind}  let clv_bw: u32 = clv_bp >> 2u;"
    emit s!"{ind}  let clv_bs: u32 = (clv_bp & 3u) * 8u;"
    emit s!"{ind}  let clv_bm: u32 = ~(0xffu << clv_bs);"
    emit s!"{ind}  let clv_bv: u32 = (({byteExpr}) & 0xffu) << clv_bs;"
    emit s!"{ind}  loop \{"
    emit s!"{ind}    let clv_old: u32 = atomicLoad(&{arr}[clv_bw]);"
    emit s!"{ind}    let clv_nxt: u32 = (clv_old & clv_bm) | clv_bv;"
    emit s!"{ind}    if (atomicCompareExchangeWeak(&{arr}[clv_bw], clv_old, clv_nxt).exchanged) \{ break; }"
    emit s!"{ind}  }"
    emit s!"{ind}}"
  else
    emit s!"{ind}\{"
    emit s!"{ind}  let clv_bp: u32 = {posExpr};"
    emit s!"{ind}  let clv_bw: u32 = clv_bp >> 2u;"
    emit s!"{ind}  let clv_bs: u32 = (clv_bp & 3u) * 8u;"
    emit s!"{ind}  {arr}[clv_bw] = ({arr}[clv_bw] & ~(0xffu << clv_bs)) | ((({byteExpr}) & 0xffu) << clv_bs);"
    emit s!"{ind}}"

def emitLoad (fc : FCtx) (ind : String) (d : LocalId) (w : W) (a : Addr) : M Unit := do
  let p ← plocOf fc a.base
  if p.elem == 4 && w == .w32 then
    let idx ← fullOffExpr fc a 4
    let r := s!"{p.arrExpr}[{idx}]"
    let r := if p.isFloat then s!"bitcast<u32>({r})" else r
    emit s!"{ind}l{d} = {r};"
  else if p.elem == 1 then
    let pos ← fullOffExpr fc a 1
    match w with
    | .w1 | .w8 =>
      emit s!"{ind}l{d} = {readByteExpr p pos};"
    | .w16 =>
      emit s!"{ind}\{"
      emit s!"{ind}  let clv_o: u32 = {pos};"
      emit s!"{ind}  let clv_b0: u32 = {readByteExpr p "clv_o"};"
      emit s!"{ind}  let clv_b1: u32 = {readByteExpr p "clv_o + 1u"};"
      emit s!"{ind}  l{d} = clv_b0 | (clv_b1 << 8u);"
      emit s!"{ind}}"
    | .w32 =>
      emit s!"{ind}\{"
      emit s!"{ind}  let clv_o: u32 = {pos};"
      emit s!"{ind}  let clv_b0: u32 = {readByteExpr p "clv_o"};"
      emit s!"{ind}  let clv_b1: u32 = {readByteExpr p "clv_o + 1u"};"
      emit s!"{ind}  let clv_b2: u32 = {readByteExpr p "clv_o + 2u"};"
      emit s!"{ind}  let clv_b3: u32 = {readByteExpr p "clv_o + 3u"};"
      emit s!"{ind}  l{d} = clv_b0 | (clv_b1 << 8u) | (clv_b2 << 16u) | (clv_b3 << 24u);"
      emit s!"{ind}}"
    | _ => fail s!"`{fc.fname}`: load of width {w} survived w32 legalization"
  else
    fail s!"`{fc.fname}`: internal error: load of {w} from elements of {p.elem} bytes"

def emitStore (fc : FCtx) (ind : String) (w : W) (a : Addr) (o : Operand) : M Unit := do
  let p ← plocOf fc a.base
  let v := opnd fc o
  let v := if w == .w1 then s!"(({v}) & 1u)" else v
  if p.elem == 4 && w == .w32 then
    let idx ← fullOffExpr fc a 4
    let rhs ← if p.isFloat then floatOpnd fc o else pure v
    emit s!"{ind}{p.arrExpr}[{idx}] = {rhs};"
  else if p.elem == 1 then
    let pos ← fullOffExpr fc a 1
    match w with
    | .w1 | .w8 =>
      emitStoreByte ind p pos v
    | .w16 =>
      emit s!"{ind}\{"
      emit s!"{ind}  let clv_o: u32 = {pos};"
      emit s!"{ind}  let clv_sv: u32 = {v};"
      emitStoreByte (ind ++ "  ") p "clv_o" "clv_sv"
      emitStoreByte (ind ++ "  ") p "clv_o + 1u" "clv_sv >> 8u"
      emit s!"{ind}}"
    | .w32 =>
      emit s!"{ind}\{"
      emit s!"{ind}  let clv_o: u32 = {pos};"
      emit s!"{ind}  let clv_sv: u32 = {v};"
      emitStoreByte (ind ++ "  ") p "clv_o" "clv_sv"
      emitStoreByte (ind ++ "  ") p "clv_o + 1u" "clv_sv >> 8u"
      emitStoreByte (ind ++ "  ") p "clv_o + 2u" "clv_sv >> 16u"
      emitStoreByte (ind ++ "  ") p "clv_o + 3u" "clv_sv >> 24u"
      emit s!"{ind}}"
    | _ => fail s!"`{fc.fname}`: store of width {w} survived w32 legalization"
  else
    fail s!"`{fc.fname}`: internal error: store of {w} to elements of {p.elem} bytes"

def cmpOp : BinOp → String
  | .eq => "==" | .ne => "!=" | .ult | .slt => "<" | .ule | .sle => "<=" | .ugt | .sgt => ">"
  | _ => ">="

def binExpr (fc : FCtx) (op : BinOp) (w : W) (a b : Operand) : M String := do
  unless w == .w32 do fail s!"`{fc.fname}`: {op.mnemonic} at width {w} survived w32 legalization"
  -- a constant operation, or a constant zero divisor, is left to the GPU
  let isImm (o : Operand) : Bool := o matches .imm ..
  let isDiv := op matches .udiv | .urem | .sdiv | .srem
  let x ← if isImm a && isImm b then rtOpnd fc a else pure (opnd fc a)
  let y ← if isDiv && b matches .imm _ 0 then rtOpnd fc b else pure (opnd fc b)
  let sh := match b with
    | .imm _ n => s!"{n % 32}u"
    | _ => s!"({y} & 31u)"
  match op with
  | .add => pure s!"({x} + {y})"
  | .sub => pure s!"({x} - {y})"
  | .mul => pure s!"({x} * {y})"
  | .mulhiU =>
    modify fun s => { s with useMulhi := true }
    pure s!"clv_mulhi_u32({x}, {y})"
  | .mulhiS => fail s!"`{fc.fname}`: mulhiS survived w32 legalization"
  | .udiv => pure s!"({x} / {y})"
  | .urem => pure s!"({x} % {y})"
  | .and => pure s!"({x} & {y})"
  | .or => pure s!"({x} | {y})"
  | .xor => pure s!"({x} ^ {y})"
  | .shl => pure s!"({x} << {sh})"
  | .lshr => pure s!"({x} >> {sh})"
  | .rotl =>
    modify fun s => { s with useRot := true }
    pure s!"clv_rotl_u32({x}, {y})"
  | .rotr =>
    modify fun s => { s with useRot := true }
    pure s!"clv_rotr_u32({x}, {y})"
  | .sdiv => pure s!"bitcast<u32>(bitcast<i32>({x}) / bitcast<i32>({y}))"
  | .srem => pure s!"bitcast<u32>(bitcast<i32>({x}) % bitcast<i32>({y}))"
  | .ashr => pure s!"bitcast<u32>(bitcast<i32>({x}) >> {sh})"
  | .slt | .sle | .sgt | .sge =>
    pure s!"select(0u, 1u, bitcast<i32>({x}) {cmpOp op} bitcast<i32>({y}))"
  | c =>
    pure s!"select(0u, 1u, {x} {cmpOp c} {y})"

/-- WGSL `f32` range check for `toInt` / `toIntOk`. -/
def rangeWGSL (sg : Bool) (d : W) (x : String) : String :=
  let lit (i : Int) : String := s!"{i}.0f"
  let n := d.bits
  if !sg then s!"(({x} > {lit (-1)}) && ({x} < {lit (2 ^ n)}))"
  else
    let lo : String := if n ≤ 24 then s!"({x} > {lit (-(2 ^ (n - 1) : Int) - 1)})"
      else s!"({x} >= {lit (-(2 ^ (n - 1) : Int))})"
    s!"({lo} && ({x} < {lit (2 ^ (n - 1))}))"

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
  | .loop x :: _ => if x == l then pure "{ continue; }" else multi
  | .block x :: _ => if x == l then pure "{ break; }" else multi
  | .merged e x :: _ => if x == l then pure "{ continue; }" else if e == l then pure "{ break; }" else multi
  | [] => fail s!"`{fc.fname}`: branch to {l} outside any block"

def brStmt (fc : FCtx) (frames : List Frame) (l : String) : M String := do
  let multi : M String := do pure s!"clv_br = {← labelId fc l}u; break;"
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
  if esc.any fun l => !(own.any (·.1 == l)) then
    emit s!"{ind}if (clv_br != 0u) \{ break; }"

def retStmt (fc : FCtx) (vals : List Operand) : M String := do
  match vals with
  | [] => pure "return;"
  | [v] => pure s!"return {opnd fc v};"
  | vs =>
    noteRetArity vs.length
    let args := ", ".intercalate (vs.map (opnd fc))
    pure s!"return {retStructName vs.length}({args});"

mutual
partial def insts (fc : FCtx) (frames : List Frame) (ind : String) (is : List Inst) : M Unit :=
  is.forM (inst fc frames ind)

partial def inst (fc : FCtx) (frames : List Frame) (ind : String) : Inst → M Unit
  | .bin d op w a b => do
    let e ← binExpr fc op w a b
    emit s!"{ind}l{d} = {e};"
  | .not d _ a => emit s!"{ind}l{d} = ~{opnd fc a};"
  | .zext d _ _ a => emit s!"{ind}l{d} = {opnd fc a};"
  | .sext .. => fail s!"`{fc.fname}`: sext survived w32 legalization"
  | .trunc d _ t a => do
    if t.bits < 32 then emit s!"{ind}l{d} = ({opnd fc a} & {t.mask}u);"
    else emit s!"{ind}l{d} = {opnd fc a};"
  | .select d _ c a b =>
    -- WGSL select(false_val, true_val, cond)
    emit s!"{ind}l{d} = select({opnd fc b}, {opnd fc a}, {opnd fc c} != 0u);"
  | .mov d s => emit s!"{ind}l{d} = {opnd fc s};"
  | .alloca d size _ => do
    let e := fc.elems.getD (.stack fc.fname d) 1
    let nWords := max 1 (if e == 4 then size / 4 else (size + 3) / 4)
    if size > 0 then
      emit s!"{ind}for (var clv_i: u32 = 0u; clv_i < {nWords}u; clv_i += 1u) \{ m{d}[clv_i] = 0u; }"
    emit s!"{ind}l{d} = 0u;"
  | .dataAddr d _ => emit s!"{ind}l{d} = 0u;"
  | .addr d a => do
    let p ← plocOf fc a.base
    emit s!"{ind}l{d} = {← fullOffExpr fc a p.elem};"
  | .load d w a => emitLoad fc ind d w a
  | .store w a v => emitStore fc ind w a v
  | .memcpy dst src size => do
    let pd ← plocOf fc dst.base
    let ps ← plocOf fc src.base
    unless pd.elem == ps.elem && size % pd.elem == 0 do
      fail s!"`{fc.fname}`: internal error: memcpy between mismatched element sizes"
    let dOff ← fullOffExpr fc dst pd.elem
    let sOff ← fullOffExpr fc src ps.elem
    if pd.elem == 4 then
      let n := size / 4
      if n > 0 then
        emit s!"{ind}\{"
        emit s!"{ind}  let clv_do: u32 = {dOff};"
        emit s!"{ind}  let clv_so: u32 = {sOff};"
        emit s!"{ind}  var clv_t: array<u32, {n}>;"
        let r := s!"{ps.arrExpr}[clv_so + clv_i]"
        let r := if ps.isFloat then s!"bitcast<u32>({r})" else r
        emit s!"{ind}  for (var clv_i: u32 = 0u; clv_i < {n}u; clv_i += 1u) \{ clv_t[clv_i] = {r}; }"
        let w := if pd.isFloat then "bitcast<f32>(clv_t[clv_i])" else "clv_t[clv_i]"
        emit s!"{ind}  for (var clv_i: u32 = 0u; clv_i < {n}u; clv_i += 1u) \{ {pd.arrExpr}[clv_do + clv_i] = {w}; }"
        emit s!"{ind}}"
    else if size > 0 then
      emit s!"{ind}\{"
      emit s!"{ind}  let clv_do: u32 = {dOff};"
      emit s!"{ind}  let clv_so: u32 = {sOff};"
      emit s!"{ind}  var clv_t: array<u32, {size}>;"
      emit s!"{ind}  for (var clv_i: u32 = 0u; clv_i < {size}u; clv_i += 1u) \{"
      emit s!"{ind}    clv_t[clv_i] = {readByteExpr ps "clv_so + clv_i"};"
      emit s!"{ind}  }"
      emit s!"{ind}  for (var clv_i: u32 = 0u; clv_i < {size}u; clv_i += 1u) \{"
      emitStoreByte (ind ++ "    ") pd "clv_do + clv_i" "clv_t[clv_i]"
      emit s!"{ind}  }"
      emit s!"{ind}}"
  | .memset dst byte size => do
    let pd ← plocOf fc dst.base
    let dOff ← fullOffExpr fc dst pd.elem
    if pd.elem == 4 && size % 4 == 0 then
      let n := size / 4
      let v := byte * 0x01010101
      if n > 0 then
        let rhs ← if pd.isFloat then floatOpnd fc (.imm .w32 v) else pure s!"{v}u"
        emit s!"{ind}\{"
        emit s!"{ind}  let clv_do: u32 = {dOff};"
        emit s!"{ind}  for (var clv_i: u32 = 0u; clv_i < {n}u; clv_i += 1u) \{ {pd.arrExpr}[clv_do + clv_i] = {rhs}; }"
        emit s!"{ind}}"
    else if size > 0 then
      emit s!"{ind}\{"
      emit s!"{ind}  let clv_do: u32 = {dOff};"
      emit s!"{ind}  for (var clv_i: u32 = 0u; clv_i < {size}u; clv_i += 1u) \{"
      emitStoreByte (ind ++ "    ") pd "clv_do + clv_i" s!"{byte}u"
      emit s!"{ind}  }"
      emit s!"{ind}}"
  | .copyBytes dst src n => do
    let pd ← plocOf fc dst.base
    let ps ← plocOf fc src.base
    let dOff ← fullOffExpr fc dst 1
    let sOff ← fullOffExpr fc src 1
    emit s!"{ind}\{"
    emit s!"{ind}  let clv_do: u32 = {dOff};"
    emit s!"{ind}  let clv_so: u32 = {sOff};"
    emit s!"{ind}  let clv_cn: u32 = {opnd fc n};"
    emit s!"{ind}  for (var clv_i: u32 = 0u; clv_i < clv_cn; clv_i += 1u) \{"
    emit s!"{ind}    let clv_cb: u32 = {readByteExpr ps "clv_so + clv_i"};"
    emitStoreByte (ind ++ "    ") pd "clv_do + clv_i" "clv_cb"
    emit s!"{ind}  }"
    emit s!"{ind}}"
  | .fillBytes dst byte n => do
    let pd ← plocOf fc dst.base
    let dOff ← fullOffExpr fc dst 1
    emit s!"{ind}\{"
    emit s!"{ind}  let clv_do: u32 = {dOff};"
    emit s!"{ind}  let clv_fb: u32 = {opnd fc byte};"
    emit s!"{ind}  let clv_fn: u32 = {opnd fc n};"
    emit s!"{ind}  for (var clv_i: u32 = 0u; clv_i < clv_fn; clv_i += 1u) \{"
    emitStoreByte (ind ++ "    ") pd "clv_do + clv_i" "clv_fb"
    emit s!"{ind}  }"
    emit s!"{ind}}"
  | .prim [d] (.ct .ctBool) [a] =>
    emit s!"{ind}l{d} = select(0u, 1u, {opnd fc a} != 0u);"
  | .prim ds (.float fp) args => do
    let err (msg : String) : M Unit :=
      liftM (m := Except String) (profileErr fc.wk s!"{msg} (in `{fc.fname}`)")
    let w64 : Bool := match fp.exact with
      | .add w | .sub w | .mul w | .div w | .sqrt w | .rsqrt w | .fma w | .neg w | .abs w | .cmp _ w
      | .toBits w | .fromBits w | .relabel w => w == .w64
      | .fast _ => false
      | .cvt .. => true
      | .ofInt _ _ dw => dw == .w64
      | .toInt _ sw _ | .toIntOk _ sw _ => sw == .w64
    if w64 then
      return ← err "F64 is not available in WGSL kernels (WebGPU WGSL has no `f64`)"
    modify fun s => { s with useFloat := true }
    let a := args.map (opnd fc)
    -- operands of WGSL's own operators and conversions
    let r (k : Nat) : M String := rtOpnd fc (args.getD k (.imm .w32 0))
    let f (k : Nat) : M String := do pure s!"bitcast<f32>({← r k})"
    let exact (call : String) : M String := do
      modify fun s => { s with useExact := true, useMulhi := true }
      pure call
    let bitsOf (e : String) : String := s!"bitcast<u32>({e})"
    match fp, ds with
    | .toInt sg .w32 .w64, [dLo, dHi] =>
      let fnName := if sg then "clv_f32_to_i64" else "clv_f32_to_u64"
      emit s!"{ind}\{"
      emit s!"{ind}  let clv_t64: vec2<u32> = {fnName}({a[0]!});"
      emit s!"{ind}  l{dLo} = clv_t64.x;"
      emit s!"{ind}  l{dHi} = clv_t64.y;"
      emit s!"{ind}}"
    | _, [d] =>
      let rhs : String ← match fp with
        | .fast (.add _) => pure s!"clv_f32_add_fast({a[0]!}, {a[1]!})"
        | .fast (.sub _) => pure s!"clv_f32_sub_fast({a[0]!}, {a[1]!})"
        | .fast (.mul _) => pure s!"clv_f32_mul_fast({a[0]!}, {a[1]!})"
        | .fast (.div _) => pure s!"clv_f32_div_fast({a[0]!}, {a[1]!})"
        | .fast (.sqrt _) => pure s!"clv_f32_sqrt_fast({a[0]!})"
        | .fast (.fma _) => pure s!"clv_f32_fma_fast({a[0]!}, {a[1]!}, {a[2]!})"
        | .fast (.rsqrt _) => pure (bitsOf s!"inverseSqrt({← f 0})")
        | .add _ => exact s!"clv_f32_add({a[0]!}, {a[1]!})"
        | .sub _ => exact s!"clv_f32_sub({a[0]!}, {a[1]!})"
        | .mul _ => exact s!"clv_f32_mul({a[0]!}, {a[1]!})"
        | .div _ => exact s!"clv_f32_div({a[0]!}, {a[1]!})"
        | .sqrt _ => exact s!"clv_f32_sqrt({a[0]!})"
        | .rsqrt _ => exact s!"clv_f32_div(0x3f800000u, clv_f32_sqrt({a[0]!}))"
        | .fma _ => exact s!"clv_f32_fma({a[0]!}, {a[1]!}, {a[2]!})"
        | .fast (.neg _) | .neg _ => pure s!"({a[0]!} ^ 0x80000000u)"
        | .fast (.abs _) | .abs _ => pure s!"({a[0]!} & 0x7fffffffu)"
        | .fast (.cmp op _) => pure s!"select(0u, 1u, {← f 0} {FCmp.cOp op} {← f 1})"
        | .cmp op _ =>
          let nan := s!"(clv_f32_isnan({a[0]!}) || clv_f32_isnan({a[1]!}))"
          let c := s!"(clv_f32_cmp_key({a[0]!}) {FCmp.cOp op} clv_f32_cmp_key({a[1]!}))"
          pure (if op == .ne then s!"select(0u, 1u, {nan} || {c})"
                else s!"select(0u, 1u, (!{nan}) && {c})")
        | .fast p =>
          err s!"the FastF32 primitive `{p.name}` has no WGSL form"
          pure "0u"
        | .relabel _ | .fromBits _ => pure a[0]!
        | .toBits _ => pure s!"select({a[0]!}, 0x7fc00000u, clv_f32_isnan({a[0]!}))"
        | .ofInt sg sw _ =>
          match sg, sw with
          | false, .w8 => pure (bitsOf s!"f32({← r 0} & 0xffu)")
          | true, .w8 => pure (bitsOf s!"f32((bitcast<i32>({← r 0}) << 24u) >> 24u)")
          | false, .w16 => pure (bitsOf s!"f32({← r 0} & 0xffffu)")
          | true, .w16 => pure (bitsOf s!"f32((bitcast<i32>({← r 0}) << 16u) >> 16u)")
          | false, .w32 => pure (bitsOf s!"f32({← r 0})")
          | true, .w32 => pure (bitsOf s!"f32(bitcast<i32>({← r 0}))")
          | false, .w64 => pure s!"clv_f32_of_u64({a[0]!}, {a[1]!})"
          | true, .w64 => pure s!"clv_f32_of_i64({a[0]!}, {a[1]!})"
          | _, _ =>
            err s!"unsupported integer width {sw} in float conversion"
            pure "0u"
        | .toInt sg _ dw =>
          let x ← f 0
          let rng := rangeWGSL sg dw x
          let raw := if sg then s!"bitcast<u32>(i32({x}))" else s!"u32({x})"
          let masked := if dw == .w8 || dw == .w16 then s!"({raw} & {dw.mask}u)" else raw
          pure s!"select(0u, {masked}, {rng})"
        | .toIntOk sg _ dw =>
          pure s!"select(0u, 1u, {rangeWGSL sg dw (← f 0)})"
        | .cvt .. => pure "0u"
      emit s!"{ind}l{d} = {rhs};"
    | _, _ => fail s!"`{fc.fname}`: float primitive `{fp.name}`: unexpected result count {ds.length}"
  | .prim _ p _ =>
    liftM (m := Except String) (profileErr fc.wk s!"the primitive `{p.name}` (in `{fc.fname}`) has no GPU form")
  | .vload .. | .vstore .. =>
    liftM (m := Except String) (profileErr fc.wk s!"`Vec` values cannot be used on the GPU (in `{fc.fname}`)")
  | .par .. =>
    liftM (m := Except String) (profileErr fc.wk s!"a `par for` cannot run inside a GPU kernel (in `{fc.fname}`)")
  | .halloc .. | .hfree .. | .hrealloc .. | .arenaEnter .. | .arenaExit .. =>
    liftM (m := Except String) (profileErr fc.wk s!"heap allocation cannot happen inside a GPU kernel (in `{fc.fname}`)")
  | .assume .. => pure ()
  | .call kind dsts callee args => do
    if kind == .extern then
      liftM (m := Except String) (profileErr fc.wk s!"the extern function `{callee}` cannot be called from the GPU")
    let some g := fc.m.findFunc? callee | fail s!"`{fc.fname}`: call to unknown function {callee}"
    let mut origins : List PtrOrigin := []
    let mut callArgs : List String := []
    for arg in args do
      if isPtr fc.f arg then
        let pl ← plocOf fc arg
        match pl with
        | .buf v e w fl =>
          let idx := (fc.bufNames.findIdx? (· == v)).getD 0
          origins := origins ++ [.buf idx e w fl]
          callArgs := callArgs ++ [opnd fc arg]
        | .data v e =>
          let seg := (v.drop 6).toString
          origins := origins ++ [.data seg e]
          callArgs := callArgs ++ [opnd fc arg]
        | .localStack aid nw e =>
          origins := origins ++ [.stack nw e]
          callArgs := callArgs ++ [s!"&m{aid}", opnd fc arg]
        | .paramStack pid nw e =>
          origins := origins ++ [.stack nw e]
          callArgs := callArgs ++ [s!"p{pid}", opnd fc arg]
      else
        callArgs := callArgs ++ [opnd fc arg]
    let name := instName fc.kPrefix callee (← instIndex callee origins)
    let canTrap := fc.traps.contains callee
    if canTrap then callArgs := callArgs ++ ["clv_tf"]
    let call := s!"{name}({", ".intercalate callArgs})"
    match dsts with
    | [] => emit s!"{ind}{call};"
    | [d] => emit s!"{ind}l{d} = {call};"
    | ds =>
      noteRetArity g.results.length
      emit s!"{ind}\{"
      emit s!"{ind}  let clv_rv: {retStructName g.results.length} = {call};"
      for (d, i) in ds.zipIdx do
        emit s!"{ind}  l{d} = clv_rv.r{i};"
      emit s!"{ind}}"
    if canTrap then emit s!"{ind}if (*clv_tf != 0u) \{ {fc.retZero} }"
  | .trap .. => emit s!"{ind}\{ *clv_tf = 1u; {fc.retZero} }"
  | .block l [.loop lp body] => do
    emit s!"{ind}loop \{"
    insts fc (.merged l lp :: frames) (ind ++ "  ") body
    emit s!"{ind}  break;"
    emit s!"{ind}}"
    propagate fc frames ind (escaping [l, lp] body)
  | .block l body => do
    emit s!"{ind}switch (0u) \{"
    emit s!"{ind}  default: \{"
    insts fc (.block l :: frames) (ind ++ "    ") body
    emit s!"{ind}  }"
    emit s!"{ind}}"
    propagate fc frames ind (escaping [l] body)
  | .loop l body => do
    emit s!"{ind}loop \{"
    insts fc (.loop l :: frames) (ind ++ "  ") body
    emit s!"{ind}  break;"
    emit s!"{ind}}"
    propagate fc frames ind (escaping [l] body)
  | .ite c t e => do
    emit s!"{ind}if ({opnd fc c} != 0u) \{"
    insts fc frames (ind ++ "  ") t
    unless e.isEmpty do
      emit s!"{ind}} else \{"
      insts fc frames (ind ++ "  ") e
    emit s!"{ind}}"
  | .switch .. => throw "WGSL backend: internal error: switch not unswitched"
  | .br l => do emit s!"{ind}{← brStmt fc frames l}"
  | .brIf c l => do emit s!"{ind}if ({opnd fc c} != 0u) {← brCode fc frames l}"
  | .ret vals => do emit s!"{ind}{← retStmt fc vals}"
end

/-- Functions that can trap directly or through a direct call. -/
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

/-- Resolve concrete `PtrLoc` for every pointer local of one function instance. -/
def resolvePtrLocs (wk : WgslKernel) (bufNames : Array String) (elems sizes : Std.HashMap Root Nat)
    (f : Func) (origins : List PtrOrigin) : Except String (Std.HashMap LocalId PtrLoc) := do
  let ptrParams := f.params.filter fun id => isPtr f (.local id)
  let mut env : Std.HashMap LocalId PtrLoc := {}
  for (id, orig) in ptrParams.zip origins do
    let loc : PtrLoc := match orig with
      | .buf k e w fl => .buf (bufNames.getD k s!"clv_b{k}") e w fl
      | .data seg e => .data s!"clv_d_{sanitize seg}" e
      | .stack nw e => .paramStack id nw e
    env := env.insert id loc
  let set (env : Std.HashMap LocalId PtrLoc) (d : LocalId) (p : PtrLoc) :
      Except String (Std.HashMap LocalId PtrLoc) :=
    match env[d]? with
    | some p0 =>
      if p0 == p then pure env
      else profileErr wk s!"in `{f.name}` a pointer is chosen at run time between different arrays"
    | none => pure (env.insert d p)
  let look (env : Std.HashMap LocalId PtrLoc) (o : Operand) : Except String PtrLoc :=
    match o with
    | .local id => match env[id]? with
      | some p => pure p
      | none => throw s!"WGSL backend: internal error: `{f.name}`: pointer local {id} has no known origin"
    | .imm .. => throw s!"WGSL backend: internal error: `{f.name}`: immediate used as a pointer"
  for i in flat f.body do
    match i with
    | .alloca d size _ =>
      let e := elems.getD (.stack f.name d) 1
      let s := max size (sizes.getD (.stack f.name d) size)
      let nw := max 1 (if e == 4 then s / 4 else (s + 3) / 4)
      env ← set env d (.localStack d nw e)
    | .dataAddr d seg =>
      let e := elems.getD (.data seg) 1
      env ← set env d (.data s!"clv_d_{sanitize seg}" e)
    | .addr d a => env ← set env d (← look env a.base)
    | .mov d s => if isPtr f s then env ← set env d (← look env s)
    | .select d .ptr _ a _ => env ← set env d (← look env a)
    | _ => pure ()
  pure env

def printInstance (kPrefix : String) (wk : WgslKernel) (bufNames : Array String)
    (elems sizes : Std.HashMap Root Nat) (traps : Std.HashSet String)
    (idx : Nat) (fname : String) (origins : List PtrOrigin) : M Unit := do
  let m := wk.module
  let some f := m.findFunc? fname | fail s!"unknown function `{fname}`"
  let plocs ← liftM (m := Except String) (resolvePtrLocs wk bufNames elems sizes f origins)
  let locals : Std.HashMap LocalId Local := f.locals.foldl (fun h l => h.insert l.id l) {}
  let (defs, _) := labelsOf f.body
  let labels : Std.HashMap String Nat :=
    defs.reverse.zipIdx.foldl (fun h (l, i) => h.insert l (i + 1)) {}
  let retStr ← retTyStr fname f.results
  let retZero := match f.results with
    | [] => "return;"
    | [_] => "return 0u;"
    | rs =>
      let zeros := ", ".intercalate (List.replicate rs.length "0u")
      s!"return {retStructName rs.length}({zeros});"
  let fc : FCtx := { kPrefix, wk, m, elems, sizes, bufNames, f, locals, plocs, labels, traps, retZero }
  let canTrap := traps.contains fname
  -- signature
  let mut ps : List String := []
  for id in f.params do
    match ← localTy fc id with
    | .ptr =>
      match plocs[id]? with
      | some (.paramStack pid nw _) =>
        ps := ps ++ [s!"p{pid}: ptr<function, array<u32, {nw}>>", s!"l{id}: u32"]
      | _ =>
        ps := ps ++ [s!"l{id}: u32"]
    | .bv .w32 => ps := ps ++ [s!"l{id}: u32"]
    | t => fail s!"`{fname}`: unsupported parameter type {t} after w32 legalization"
  if canTrap then ps := ps ++ ["clv_tf: ptr<function, u32>"]
  emit s!"fn {instName kPrefix fname idx}({", ".intercalate ps}){retStr} \{"
  -- locals
  let (reads, writes) := usesDefs f.body
  let used : Std.HashSet LocalId := (reads ++ writes).foldl (·.insert ·) {}
  for l in f.locals do
    if f.params.contains l.id || !used.contains l.id then continue
    match l.ty with
    | .bv .w32 => emit s!"  var l{l.id}: u32 = 0u;"
    | .ptr => emit s!"  var l{l.id}: u32 = 0u;"
    | t => fail s!"`{fname}`: unsupported local type {t} after w32 legalization"
  for i in flat f.body do
    if let .alloca d size _ := i then
      let e := elems.getD (.stack fname d) 1
      let nw := max 1 (if e == 4 then size / 4 else (size + 3) / 4)
      emit s!"  var m{d}: array<u32, {nw}>;"
  let (_, uses) := labelsOf f.body
  unless uses.isEmpty do emit "  var clv_br: u32 = 0u;"
  insts fc [] "  " f.body
  let falls := match f.body.getLast? with
    | some (.ret _) => false
    | _ => true
  if falls && !f.results.isEmpty then emit s!"  {retZero}"
  emit "}"
  emit ""

/-- Little-endian `u32` words of a data segment (zero-padded to a 4-byte multiple). -/
def dataWords32 (bytes : Array UInt8) : List Nat :=
  let nWords := max 1 ((bytes.size + 3) / 4)
  (List.range nWords).map fun w =>
    let b (j : Nat) : Nat :=
      let idx := w * 4 + j
      if idx < bytes.size then (bytes[idx]!).toNat else 0
    b 0 + b 1 * 256 + b 2 * 65536 + b 3 * 16777216

partial def dataRefs (is : List Inst) : List String :=
  (flat is).filterMap fun | .dataAddr _ s => some s | _ => none

/-- Compiled output of one WGSL kernel before module assembly. -/
structure EmittedKernel where
  bindings   : List String
  funcs      : List String
  entry      : List String
  datas      : List (String × DataSeg)
  retArities : List Nat
  useMulhi   : Bool
  useRot     : Bool
  useFloat   : Bool
  useExact   : Bool
  useRt      : Bool

/-- Emit one `WgslKernel` (with unique resource prefix `kPrefix` so multiple kernels can
coexist cleanly in one WGSL module). -/
def emitOneKernel (kPrefix : String) (wk : WgslKernel) : Except String EmittedKernel := do
  let m := wk.module
  unless m.target == some .w32 do
    throw s!"WGSL backend: kernel `{wk.name}` module is not legalized for Target.w32"
  let some entry := m.findFunc? wk.entry
    | throw s!"WGSL backend: kernel entry function `{wk.entry}` not found"
  unless entry.params.length == wk.feeds.length do
    throw s!"WGSL backend: kernel `{wk.name}` parameter count mismatch ({entry.params.length} vs {wk.feeds.length})"
  let (elems, sizes, links) ← analyse wk
  let floatBufs := inferFloatBufs wk elems links
  let traps := trapSet m
  let nb := wk.bufs.length
  let bufNames : Array String := (List.range nb).toArray.map fun i =>
    sanitizeWgsl s!"{kPrefix}_b{i}"
  -- buffer bindings
  let mut bindings : List String := []
  for (b, i) in wk.bufs.zipIdx do
    let e := elems.getD (.buf i) 1
    let fl := floatBufs[i]!
    let access := if b.writable then "read_write" else "read"
    let elemStr := if e == 1 && b.writable then "atomic<u32>"
                   else if fl then "f32"
                   else "u32"
    bindings := bindings ++ [
      s!"@group(0) @binding({i}) var<storage, {access}> {bufNames[i]!}: array<{elemStr}>;"]
  -- optional return buffer for value-returning `kernel fun`
  let hasRetBuf := !entry.results.isEmpty
  let retBufName := sanitizeWgsl s!"{kPrefix}_ret"
  let mut nextBind := nb
  if hasRetBuf then
    let rElem := if wk.retFloat && entry.results.length == 1 then "f32" else "u32"
    bindings := bindings ++ [
      s!"@group(0) @binding({nextBind}) var<storage, read_write> {retBufName}: array<{rElem}>;"]
    nextBind := nextBind + 1
  -- uniform params struct
  let paramsStruct := sanitizeWgsl s!"ClvParams_{kPrefix}"
  let paramsVar := sanitizeWgsl s!"{kPrefix}_params"
  let mut uFields : List String := ["  count: u32,"]
  if wk.hasBase then
    uFields := uFields ++ ["  base_lo: u32,", "  base_hi: u32,"]
  let mut uFieldNames : Array String := #[]
  for (un, i) in wk.uniforms.zipIdx do
    let fn := sanitizeWgsl s!"u{i}_{un}"
    uFieldNames := uFieldNames.push fn
    uFields := uFields ++ [s!"  {fn}: u32,"]
  bindings := bindings ++
    [s!"struct {paramsStruct} \{"] ++ uFields ++ ["}"] ++
    [s!"@group(0) @binding({nextBind}) var<uniform> {paramsVar}: {paramsStruct};"]
  nextBind := nextBind + 1
  -- trap flag buffer
  let canTrap := traps.contains wk.entry
  let trapVar := sanitizeWgsl s!"{kPrefix}_trap"
  if canTrap then
    bindings := bindings ++ [
      s!"@group(0) @binding({nextBind}) var<storage, read_write> {trapVar}: array<atomic<u32>>;"]
  -- build entry pointer origins
  let entryOrigins : List PtrOrigin := wk.feeds.filterMap fun
    | .buf k =>
      let b := wk.bufs[k]!
      let e := elems.getD (.buf k) 1
      let fl := floatBufs[k]!
      some (.buf k e b.writable fl)
    | _ => none
  let act : M Unit := do
    let _ ← instIndex wk.entry entryOrigins
    let mut done := 0
    for _ in [: 100000] do
      let all := (← get).insts
      if done ≥ all.size then break
      let (f, origs) := all[done]!
      printInstance kPrefix wk bufNames elems sizes traps done f origs
      done := done + 1
  let ((), st) ← act.run {}
  -- entry point body
  let mut body : List String := [
    s!"// Clever WGSL kernel `{wk.name}` ({wk.what} at {wk.pos})",
    "@compute @workgroup_size(64)",
    s!"fn {wk.name}(@builtin(global_invocation_id) clv_gid: vec3<u32>) \{",
    "  let clv_idx: u32 = clv_gid.x;",
    s!"  if (clv_idx >= {paramsVar}.count) \{",
    "    return;",
    "  }"]
  if wk.hasBase then
    body := body ++ [
      s!"  let clv_i_lo: u32 = {paramsVar}.base_lo + clv_idx;",
      s!"  let clv_i_hi: u32 = {paramsVar}.base_hi + select(0u, 1u, clv_i_lo < {paramsVar}.base_lo);"]
  if canTrap then
    body := body ++ ["  var clv_tf: u32 = 0u;"]
  let mut callArgs : List String := []
  for feed in wk.feeds do
    match feed with
    | .gidLo => callArgs := callArgs ++ [if wk.hasBase then "clv_i_lo" else "clv_idx"]
    | .gidHi => callArgs := callArgs ++ [if wk.hasBase then "clv_i_hi" else "0u"]
    | .buf k =>
      let b := wk.bufs[k]!
      let e := elems.getD (.buf k) 1
      if b.stride == 0 then
        callArgs := callArgs ++ ["0u"]
      else
        let per := b.stride / e
        let idxVar := if wk.hasBase then "clv_i_lo" else "clv_idx"
        if per == 1 then callArgs := callArgs ++ [idxVar]
        else callArgs := callArgs ++ [s!"({idxVar} * {per}u)"]
    | .uniform ui =>
      callArgs := callArgs ++ [s!"{paramsVar}.{uFieldNames[ui]!}"]
  if canTrap then callArgs := callArgs ++ ["&clv_tf"]
  let callExpr := s!"{instName kPrefix wk.entry 0}({", ".intercalate callArgs})"
  if entry.results.isEmpty then
    body := body ++ [s!"  {callExpr};"]
  else if entry.results.length == 1 then
    let storeVal := if wk.retFloat then "bitcast<f32>(clv_res)" else "clv_res"
    body := body ++ [
      s!"  let clv_res: u32 = {callExpr};",
      s!"  {retBufName}[clv_idx] = {storeVal};"]
  else
    let nr := entry.results.length
    body := body ++ [s!"  let clv_res: {retStructName nr} = {callExpr};"]
    for i in [: nr] do
      body := body ++ [s!"  {retBufName}[(clv_idx * {nr}u) + {i}u] = clv_res.r{i};"]
  if canTrap then
    body := body ++ [
      "  if (clv_tf != 0u) {",
      s!"    atomicStore(&{trapVar}[0u], 1u);",
      "  }"]
  body := body ++ ["}"]
  -- referenced data segments
  let refs := m.funcs.flatMap (dataRefs ·.body)
  let datas := m.datas.filterMap fun d =>
    if refs.contains d.name then some (d.name, d) else none
  let retArities := if entry.results.length ≥ 2 && !st.retArities.contains entry.results.length
    then st.retArities.push entry.results.length else st.retArities
  pure {
    bindings, funcs := st.out.toList, entry := body, datas,
    retArities := retArities.toList,
    useMulhi := st.useMulhi, useRot := st.useRot, useFloat := st.useFloat,
    useExact := st.useExact, useRt := st.useRt }

/-- Has `n` the form of a name this file declares: `clv_..`, `ClvParams_..`, `ClvRet_..`, or
`k<digits>_..` for the bindings of a kernel? (`clv_` and a reserved word is `sanitizeWgsl`'s.) -/
def isGeneratedName (n : String) : Bool :=
  (n.startsWith "clv_" && !wgslReserved.contains (n.drop 4).toString) || n.startsWith "Clv" ||
    (n.startsWith "k" && match (n.drop 1).toString.splitOn "_" with
      | digits :: _ :: _ => !digits.isEmpty && digits.all Char.isDigit
      | _ => false)

/-- Allocate entry point names once for emission and reflection. -/
def nameKernels (ks : List WgslKernel) (hasShaders := false) : List WgslKernel := Id.run do
  let mut used : List String := []
  let mut out := #[]
  for (wk, idx) in ks.zipIdx do
    let raw := sanitizeWgsl wk.name
    let base := if hasShaders && raw.startsWith "cs_" then "legacy_" ++ raw
      else if isGeneratedName (sanitize wk.name) || (hasShaders && wgslShaderBuiltins.contains raw)
      then "kernel_" ++ raw else raw
    let mut n := base
    for i in [:used.length + 1] do
      if !used.contains n then break
      n := s!"{base}_{idx + i}"
    used := n :: used
    out := out.push { wk with name := n }
  return out.toList

/-- Assemble named kernels into a single WGSL module. -/
def emitNamedKernels (ks : List WgslKernel) : Except String String := do
  if ks.isEmpty then
    throw "WGSL backend: no GPU kernels (`par(gpu) for` or `kernel fun`) found in this program"
  let emitted ← ks.zipIdx.mapM fun (wk, idx) => emitOneKernel s!"k{idx}" wk
  let useMulhi := emitted.any (·.useMulhi)
  let useRot := emitted.any (·.useRot)
  let useFloat := emitted.any (·.useFloat)
  -- deduplicated multi-return structs
  let mut arities : List Nat := []
  for e in emitted do
    for n in e.retArities do
      unless arities.contains n do arities := arities ++ [n]
  let structs : List String := arities.map fun n =>
    let fs := (List.range n).map fun i => s!"r{i}: u32"
    s!"struct {retStructName n} \{ {", ".intercalate fs} }"
  -- deduplicated data segments
  let mut seenData : List String := []
  let mut dataLines : List String := []
  for e in emitted do
    for (name, d) in e.datas do
      if seenData.contains name then continue
      seenData := name :: seenData
      let ws := dataWords32 d.bytes
      let body := ", ".intercalate (ws.map fun w => s!"{w}u")
      dataLines := dataLines ++ [
        s!"var<private> clv_d_{sanitize name}: array<u32, {ws.length}> = array<u32, {ws.length}>({body});"]
  let mut parts : List String := [
    "// Generated by `clever wgsl` (WebGPU WGSL 1.0, 32-bit limbs). Do not edit.",
    ""]
  if useMulhi then parts := parts ++ [mulhiU32Helper]
  if useRot then parts := parts ++ [rotHelpers]
  if useFloat then parts := parts ++ [emitFloatMathHelpers]
  if emitted.any (·.useExact) then parts := parts ++ [exactFloatHelpers]
  if emitted.any (·.useRt) then parts := parts ++ [runtimeHelper]
  unless structs.isEmpty do parts := parts ++ structs ++ [""]
  unless dataLines.isEmpty do parts := parts ++ dataLines ++ [""]
  for e in emitted do
    parts := parts ++ e.bindings ++ [""] ++ e.funcs ++ e.entry ++ [""]
  pure ("\n".intercalate parts)

def emitWGSLKernels (ks : List WgslKernel) : Except String String :=
  emitNamedKernels (nameKernels ks)


/-! ## Building `WgslKernel`s from `par(gpu) for` and `kernel fun` -/

/-- Does a Core type consist purely of `F32` / `FastF32` elements? -/
def isFloatTy : Core.Ty → Bool
  | .float .w32 _ => true
  | .array e _ => isFloatTy e
  | .slice e => isFloatTy e
  | _ => false

/-- Is a Core type passed by pointer in Flow even when owned (aggregates)? -/
def isAggTy : Core.Ty → Bool
  | .array .. | .record .. | .tuple .. | .adt .. => true
  | _ => false

/-- Number of `bv 32` limbs a scalar Core type expands to under `Target.w32`. -/
def scalarLimbs : Core.Ty → Nat
  | .unit => 0
  | .bool => 1
  | .uint w | .sint w | .float w _ =>
    if w == .w128 then 4 else if w == .w64 then 2 else 1
  | _ => 1

/-- Convert an extracted `par(gpu) for` `Kernel` (with its `.w32`-legalized module `km`)
into a `WgslKernel`. -/
def ofGpuKernel (k : Kernel) (km : Module) : Except String WgslKernel := do
  let some entry := km.findFunc? k.entry
    | throw s!"WGSL backend: kernel entry `{k.entry}` not found after legalization"
  let nc := k.strides.length
  let nb := nc + k.capBufs.length
  if entry.params.length < 2 + nb then
    throw s!"WGSL backend: kernel `{k.entry}` has too few parameters ({entry.params.length})"
  let nCapLimbs := entry.params.length - (2 + nb)
  let chunkBufs : List BufSpec := (k.strides.zip k.writable).zipIdx.map fun ((st, w), i) =>
    { name := s!"chunk{i}", writable := w, stride := st }
  let capBufSpecs : List BufSpec := k.capBufs.zipIdx.map fun (_, i) =>
    { name := s!"capbuf{i}", writable := false, stride := 0 }
  let feeds : List ParamFeed :=
    [.gidLo, .gidHi] ++
    (List.range nb).map ParamFeed.buf ++
    (List.range nCapLimbs).map ParamFeed.uniform
  let uniforms : List String := (List.range nCapLimbs).map fun i => s!"cap{i}"
  let wName := sanitizeWgsl (k.name.replace "clever_metal_" "clever_wgsl_")
  pure {
    name := wName, entry := k.entry, module := km,
    bufs := chunkBufs ++ capBufSpecs, uniforms, feeds,
    hasBase := true, pos := k.pos, what := k.what }

/-- Names recognized as an explicit thread-index first parameter of a `kernel fun`. -/
def isThreadIdxParam (p : Core.Param) : Bool :=
  p.mode == .own &&
  (p.ty == .uint .w32 || p.ty == .uint .w64) &&
  ["i", "idx", "tid", "gid", "thread_id", "global_id"].contains p.name

/-- Convert a standalone `kernel fun` (`Core.Func` with `isKernel = true`) and its
`.w32`-legalized module `km` into a `WgslKernel`. -/
def ofKernelFun (core : Core.Program) (cf : Core.Func) (km : Module) : Except String WgslKernel := do
  let some entry := km.findFunc? cf.name
    | throw s!"WGSL backend: kernel fun `{cf.name}` not found after legalization"
  let mut bufs : List BufSpec := []
  let mut uniforms : List String := []
  let mut feeds : List ParamFeed := []
  let mut paramPos : Nat := 0
  -- hidden sret destination pointer (aggregate return value)
  if entry.sret then
    let sz := Core.Ty.sizeOf core.recordEnv cf.ret
    bufs := bufs ++ [{ name := "ret", writable := true, stride := sz, floatHint := isFloatTy cf.ret }]
    feeds := feeds ++ [.buf 0]
    paramPos := 1
  let useGidFirst := cf.ret.isUnit && match cf.params.head? with
    | some p => isThreadIdxParam p
    | none => false
  for (p, idx) in cf.params.zipIdx do
    if p.ty.isUnit then continue
    match p.ty with
    | .slice elem =>
      let bIdx := bufs.length
      bufs := bufs ++ [{
        name := p.name, writable := (p.mode == .refMut), stride := 0,
        floatHint := isFloatTy elem }]
      let u0 := uniforms.length
      uniforms := uniforms ++ [s!"{p.name}_len_lo", s!"{p.name}_len_hi"]
      feeds := feeds ++ [.buf bIdx, .uniform u0, .uniform (u0 + 1)]
      paramPos := paramPos + 3
    | _ =>
      if p.mode == .ref || p.mode == .refMut || isAggTy p.ty then
        let bIdx := bufs.length
        let flowId := entry.params.getD paramPos 0
        let writable := p.mode == .refMut || (p.mode == .own && !entry.readOnly.contains flowId)
        let stride := if p.mode == .refMut then Core.Ty.sizeOf core.recordEnv p.ty else 0
        bufs := bufs ++ [{
          name := p.name, writable, stride, floatHint := isFloatTy p.ty }]
        feeds := feeds ++ [.buf bIdx]
        paramPos := paramPos + 1
      else if idx == 0 && useGidFirst then
        if p.ty == .uint .w64 then
          feeds := feeds ++ [.gidLo, .gidHi]
          paramPos := paramPos + 2
        else
          feeds := feeds ++ [.gidLo]
          paramPos := paramPos + 1
      else
        let n := scalarLimbs p.ty
        let u0 := uniforms.length
        if n == 1 then
          uniforms := uniforms ++ [p.name]
          feeds := feeds ++ [.uniform u0]
        else if n == 2 then
          uniforms := uniforms ++ [s!"{p.name}_lo", s!"{p.name}_hi"]
          feeds := feeds ++ [.uniform u0, .uniform (u0 + 1)]
        else
          for j in [: n] do
            uniforms := uniforms ++ [s!"{p.name}_{j}"]
            feeds := feeds ++ [.uniform (u0 + j)]
        paramPos := paramPos + n
  unless feeds.length == entry.params.length do
    throw s!"WGSL backend: kernel fun `{cf.name}` parameter count mismatch ({feeds.length} vs {entry.params.length})"
  pure {
    name := sanitizeWgsl cf.name, entry := cf.name, module := km,
    bufs, uniforms, feeds,
    hasBase := false, retFloat := isFloatTy cf.ret,
    pos := cf.pos, what := s!"kernel fun {cf.name}" }

/-- Emit WGSL directly from a single `.w32`-legalized `Flow.Module` whose first exported
(or first) function is treated as a kernel entry point. -/
def emitWGSL (m : Flow.Module) : Except String String := do
  let m ← if m.target == some .w32 then pure m else Flow.Legalize.legalize .w32 m true
  let m := Flow.Unswitch.unswitchModule m
  let some f := (m.funcs.find? (·.export_.isSome)).orElse (fun _ => m.funcs.head?)
    | throw "WGSL backend: module has no functions"
  let mut bufs : List BufSpec := []
  let mut uniforms : List String := []
  let mut feeds : List ParamFeed := []
  for (id, i) in f.params.zipIdx do
    match ((f.findLocal? id).map (·.ty) : Option VTy) with
    | some .ptr =>
      let bIdx := bufs.length
      bufs := bufs ++ [{ name := s!"b{bIdx}", writable := !f.readOnly.contains id, stride := 0 }]
      feeds := feeds ++ [.buf bIdx]
    | some (.bv .w32) =>
      let uIdx := uniforms.length
      uniforms := uniforms ++ [s!"p{i}"]
      feeds := feeds ++ [.uniform uIdx]
    | _ => throw s!"WGSL backend: unsupported parameter type in `{f.name}`"
  emitWGSLKernels [{
    name := sanitizeWgsl (f.export_.getD f.name), entry := f.name, module := m,
    bufs, uniforms, feeds, what := s!"function {f.name}" }]

end Clever.Backend.WGSL
