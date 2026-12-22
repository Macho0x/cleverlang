import Clever.Syntax.AST
import Clever.Prim.SoftFloat

/-! Elaboration of the native shader profile. Only checked IR reaches either printer. -/
namespace Clever.Gpu

abbrev Check := Except String

private def error {α : Type} (p : Pos) (msg : String) : Check α := .error (p.errorAt s!"GPU shader: {msg}")

private def numName (s : String) : Option Ty := Id.run do
  for (stem, scalar) in [("Float", Scalar.f32), ("UInt", .u32), ("Int", .i32)] do
    for n in [2, 3, 4] do
      if s == stem ++ toString n then return some (.num scalar n)
  return none

def resolveTy (records : List String) (t : Syntax.TypeExpr) : Check Ty := do
  match t with
  | .named p n =>
    match n with
    | "F32" => return f32
    | "U32" => return u32
    | "I32" => return i32
    | "Bool" => return .bool
    | "Unit" => return .unit
    | "AccelStruct" => return .accel false
    | "MotionAccelStruct" => return .accel true
    | "RayQuery" => return .rayQuery (.trace false)
    | "Float4x3" => return .mat4x3
    | "Sampler" => return .sampler
    | "Texture2DF32" | "Texture2D" => return .texture false
    | "DepthTexture2D" => return .texture true
    | _ =>
      if let some v := numName n then return v
      if records.contains n then return .record n
      error p s!"unknown shader type `{n}`"
  | .app _ "Texture2D" [.named _ "F32"] => return .texture false
  | .app p "Array" [el] =>
    match ← resolveTy records el with
    | t@(.num ..) | t@(.record _) | t@(.texture false) => return .runtimeArray t
    | _ => error p "`Array<T>` holds numbers, records or `Texture2D` handles"
  | .app _ "Vec" [lane, .intArg _ n] =>
    if let .num s 1 ← resolveTy records lane then
      if [2, 3, 4].contains n then return .num s n
    error t.pos "expected a two-, three- or four-lane numeric vector"
  | .array p el (.lit n) =>
    unless n > 0 && n < 2^32 do error p "array size must be a positive U32"
    let ty ← resolveTy records el
    return .array ty n
  | _ => error t.pos "unsupported shader type"

private def Ty.numeric : Ty → Bool | .num .. => true | _ => false
private def Ty.floating : Ty → Bool | .num .f32 _ => true | _ => false
private def Ty.value : Ty → Bool | .num .. | .record _ | .bool | .mat4x3 => true | _ => false

private def checkBuiltin (p : Pos) (stage : Stage) (output : Bool) (f : Field) : Check Unit := do
  match f.attr with
  | .location n =>
    -- Fragment outputs are color attachments: Metal and WebGPU have eight of them.
    let limit := if stage == .fragment && output then 8 else 16
    unless stage != .compute && n < limit && f.ty.numeric do
      error p s!"expected a numeric graphics location in 0..{limit - 1}"
  | .builtin n =>
    let expected := match stage, output, n with
      | .vertex, false, "vertex_index" | .vertex, false, "instance_index"
      | .compute, false, "local_invocation_index" => some u32
      | .vertex, true, "position" | .fragment, false, "position" => some (.num .f32 4)
      | .compute, false, "global_invocation_id" | .compute, false, "local_invocation_id"
      | .compute, false, "workgroup_id" => some (.num .u32 3)
      | _, _, _ => none
    unless expected == some f.ty do error p s!"invalid stage, direction or type for @builtin({n})"
  | _ => error p "each stage I/O field needs a @location or @builtin"

private def ioFields (rs : List Record) (p : Pos) (t : Ty) : Check (List Field) := do
  if let .record n := t then
    if let some r := rs.find? (·.name == n) then return r.fields
  error p "expected a stage I/O record"

private def checkInterface (rs : List Record) (p : Pos) (f : Func) : Check Unit := do
  let mut inputs : List Field := []
  let mut binds : List Nat := []
  let mut specs : List Nat := []
  for a in f.params do
    match f.stage, a.attr with
    | .helper, .plain =>
      unless a.ty.value || (a.ty matches .texture _ | .sampler | .accel _) do error p "unsupported helper parameter type"
    | .helper, _ => error p "helper parameters cannot have interface attributes"
    | _, .binding n =>
      if binds.contains n then error p s!"duplicate @binding({n})"
      binds := n :: binds
    | _, .specialize n =>
      if specs.contains n then error p s!"duplicate @specialize({n})"
      specs := n :: specs
    | _, .plain => inputs := inputs ++ (← ioFields rs p a.ty)
    | _, _ => inputs := inputs ++ [a.toField]
  if f.stage == .helper then
    unless f.result.value || f.result == .unit do error p "unsupported helper result"
    return
  let outputs ← match f.stage, f.result with
    | .compute, .unit => pure []
    | .compute, _ => error p "compute entry points return Unit"
    | .fragment, .num .. => pure [⟨"color", f.result, .location 0⟩]
    | _, _ => ioFields rs p f.result
  if f.stage == .vertex && !(outputs.any (·.attr == .builtin "position")) then
    error p "vertex output needs @builtin(position)"
  for (out, fs) in [(false, inputs), (true, outputs)] do
    if (fs.map (·.attr)).eraseDups.length != fs.length then error p "duplicate stage I/O attribute"
    for v in fs do checkBuiltin p f.stage out v

private def makeRecord (d : Syntax.DataDecl) : Check Record := do
  unless d.tparams.isEmpty && d.align == 0 && d.derives.isEmpty && d.delegates.isEmpty do
    error d.pos "unsupported shader record modifier"
  let fs ← d.fields.mapM fun v => do
    let t ← resolveTy [] v.ty
    unless t.numeric && !v.mutable && v.default.isNone && !v.priv do
      error v.pos "shader fields must be public numeric val fields without defaults"
    if v.gpuAttr matches .binding _ | .specialize _ then error v.pos "@binding and @specialize apply to entry-point parameters"
    pure ({ name := v.name, ty := t, attr := v.gpuAttr } : Field)
  if fs.isEmpty || (fs.map (·.name)).eraseDups.length != fs.length then error d.pos "expected distinct fields in a nonempty shader record"
  pure ⟨d.name, fs⟩

private def signature (rs : List Record) (d : Syntax.FunDecl) : Check Func := do
  let names := rs.map (·.name)
  let st := d.gpuStage.getD .helper
  unless d.tparams.isEmpty && d.requires.isEmpty && d.ensures.isEmpty && d.loopInvs.isEmpty &&
      d.decreases.isEmpty && !d.noabort && !d.cold && !d.musttail && !d.inlineAlways do
    error d.pos "unsupported shader function modifier or contract"
  let ps ← d.params.mapM fun a => do
    let ty ← resolveTy names a.ty
    if a.default.isSome then error a.pos "shader parameters cannot have defaults"
    match a.gpuAttr, ty with
    | .binding n, _ =>
      if n ≥ 31 then error a.pos "binding index exceeds the portable Metal range"
      match ty with
      | .texture .. | .sampler | .accel _ | .runtimeArray (.texture _) =>
        unless a.mode == .own do error a.pos "pass shader resource handles by value"
        if ty == .sampler && n ≥ 16 then error a.pos "Metal sampler index must be below 16"
      | .array el _ | .runtimeArray el =>
        unless a.mode != .own && (el.numeric || (el matches .record _)) do error a.pos "buffer parameters borrow arrays of numeric values or records"
      | .record _ => unless a.mode == .ref do error a.pos "record bindings use &Record"
      | _ => error a.pos "@binding needs a texture, sampler, or borrowed buffer"
    | .specialize n, _ =>
      unless n < 256 && ty == u32 && a.mode == .own do error a.pos "@specialize(0..255) needs a U32 parameter"
    | _, _ => unless a.mode == .own do error a.pos "a borrowed buffer needs @binding"
    if a.gpuConstant then
      unless (a.gpuAttr matches .binding _) && a.mode == .ref do
        error a.pos "@constant applies to a read-only `&` buffer binding"
    pure ({ name := a.name, ty, attr := a.gpuAttr, writable := a.mode == .refMut, constant := a.gpuConstant } : Param)
  let sharedVars ← d.sharedVars.mapM fun a => do
    let ty ← resolveTy names a.ty
    unless (ty matches .array (.num ..) _) do error a.pos "@shared needs a fixed numeric array"
    pure ({ name := a.name, ty } : Field)
  let sharedBytes : Nat := sharedVars.foldl (fun bytes v => match v.ty with
    | .array (.num _ lanes) count => bytes + (if lanes == 3 then 4 else lanes) * 4 * count
    | _ => bytes) 0
  if sharedBytes > 16384 then error d.pos "workgroup storage exceeds 16 KiB"
  let locals := ps.map (·.name) ++ sharedVars.map (·.name)
  if locals.eraseDups.length != locals.length then error d.pos "duplicate shader parameter or shared name"
  let dims := (if d.workgroup.isEmpty then [64] else d.workgroup)
  if dims.prod > 256 || dims[2]?.getD 1 > 64 then error d.pos "workgroup exceeds portable WebGPU limits"
  let f : Func := { name := d.name, stage := st, params := ps, sharedVars, body := [], callees := [], intrinsics := []
                    result := (← d.ret.mapM (resolveTy names)).getD .unit
                    workgroup := (dims ++ [1, 1]).take 3 }
  checkInterface rs d.pos f
  return f

private structure Local where
  name : String
  ty : Ty
  writable : Bool := false

private structure Context where
  records : List Record
  funcs : List Func
  locals : List Local
  result : Ty
  divergent : Bool := false
  lastQuery : Option String := none
  /-- Source names of query locals whose IR name differs (see `queryNames`). -/
  renames : List (String × String) := []

private structure Uses where
  intrinsics : List String := []
  callees : List String := []
  conditional : List (Pos × String) := []
  queryCount : Nat := 0
  /-- IR names of the function's query locals. Sibling scopes may reuse a source name, but
  the Metal printer finds a query's kind by its IR name, so a reused name gets a suffix. -/
  queryNames : List String := []
  /-- Temporaries that fix the evaluation order (`settle`), by IR name. -/
  temps : List (String × Ty) := []

private abbrev M := StateT Uses Check
private abbrev Value := Ty × Expr

/-- Operations on one ray query: whether they need a step query (`rayQueryBegin`), and
their result. Committed state is available from every query. -/
def queryOp? : String → Option (Bool × Ty)
  | "rayQueryCommittedHit" | "rayQueryCommittedFrontFace" => some (false, .bool)
  | "rayQueryCommittedT" => some (false, f32)
  | "rayQueryCommittedInstanceId" | "rayQueryCommittedPrimId" | "rayQueryUserInstanceId" => some (false, u32)
  | "rayQueryCommittedBary" => some (false, .num .f32 2)
  | "rayQueryObjectToWorld" | "rayQueryWorldToObject" => some (false, .mat4x3)
  | "rayQueryCandidateHit" | "rayQueryCandidateFrontFace" | "rayQueryProceed" => some (true, .bool)
  | "rayQueryCandidateT" => some (true, f32)
  | "rayQueryCandidateInstanceId" | "rayQueryCandidatePrimId" | "rayQueryCandidateUserInstanceId" => some (true, u32)
  | "rayQueryCandidateBary" => some (true, .num .f32 2)
  | "rayQueryConfirmIntersection" | "rayQueryTerminate" => some (true, .unit)
  | _ => none

private def mathType (p : Pos) (n : String) (ts : List Ty) : Check Ty := do
  let f3 := Ty.num .f32 3
  match n, ts with
  | "rayQueryTrace", [.accel false, .num .f32 3, .num .f32 1, .num .f32 3, .num .f32 1] => return .rayQuery (.trace false)
  | "rayQueryTraceMasked", [.accel false, o, d, .num .f32 1, .num .f32 1, .num .u32 1]
  | "rayQueryTraceAny", [.accel false, o, d, .num .f32 1, .num .f32 1, .num .u32 1] =>
    if o == f3 && d == f3 then return .rayQuery (.trace false)
  | "rayQueryTraceMotion", [.accel true, o, d, .num .f32 1, .num .f32 1, .num .u32 1, .num .f32 1] =>
    if o == f3 && d == f3 then return .rayQuery (.trace true)
  | "rayQueryBegin", [.accel false, o, d, .num .f32 1, .num .f32 1, .num .u32 1] =>
    if o == f3 && d == f3 then return .rayQuery .step
  | "rayQueryTraceMotion", .accel false :: _ => error p "rayQueryTraceMotion needs a MotionAccelStruct"
  | "rayQueryBegin", .accel true :: _ =>
    error p "step queries traverse a static AccelStruct (Metal intersection_query has no instance motion)"
  | _, [.rayQuery k] =>
    if let some (step, t) := queryOp? n then
      if step && k != .step then error p s!"`{n}` needs a step query from rayQueryBegin"
      return t
  | "workgroupBarrier", [] => return .unit
  | "simdShuffle", [t, lane] => if t.numeric && lane == u32 then return t
  | "texSample", [.texture d, .sampler, .num .f32 2] => return if d then f32 else .num .f32 4
  | "texSampleLevel", [.texture d, .sampler, .num .f32 2, level] =>
    if level == (if d then i32 else f32) then return if d then f32 else .num .f32 4
  | "texLoad", [.texture d, .num .i32 2, .num .i32 1] => return if d then f32 else .num .f32 4
  | "dot", [t@(.num .f32 lanes), v] => if lanes > 1 && t == v then return f32
  | _, [t] =>
    if ["dpdx", "dpdy", "fwidth", "abs", "floor", "fract", "sqrt", "log2", "exp2", "normalize"].contains n &&
        t.floating && (n != "normalize" || t != f32) then return t
  | _, [t, b] =>
    if ["min", "max", "pow"].contains n && t == b && t.floating then return t
  | _, [t, b, c] =>
    if ["clamp", "smoothstep", "mix"].contains n && t == b && t.floating &&
        (t == c || (n == "mix" && c == f32)) then return t
  | _, _ => pure ()
  error p s!"unknown shader operation or incompatible operands for `{n}`"

private def binary (p : Pos) (op : Syntax.BinOp) (a b : Value) : Check Value := do
  let (x, l) := a
  let (y, r) := b
  let ans (t : Ty) (s : String := op.toString) := (t, Expr.binary s l r)
  match op with
  | .add | .sub | .mul | .div =>
    if x == y && x.floating then return ans x
    if op == .mul && x == .mat4x3 && y == .num .f32 4 then return ans (.num .f32 3)
    if op == .mul && x == .num .f32 3 && y == .mat4x3 then return ans (.num .f32 4)
    if op == .mul && x.floating && y.floating && (x == f32 || y == f32) then return ans (if x == f32 then y else x)
  | .addWrap | .subWrap | .mulWrap =>
    if x == y && (x matches .num .u32 _) then return ans x (op.toString.dropEnd 1).toString
  | .lt | .le | .gt | .ge | .eq | .ne =>
    if x == y && ((x matches .num _ 1) || (x == .bool && (op == .eq || op == .ne))) then return ans .bool
  | .and | .or => if x == .bool && y == .bool then return ans .bool
  | .shl | .shr =>
    if x == u32 && y == u32 then
      -- Shifting by 32 or more is undefined on GPUs: a constant below 32, or `n & constant`.
      match r with
      | .literal _ _ bits | .binary "&" _ (.literal _ _ bits) => if bits < 32 then return ans x
      | _ => pure ()
  | .band | .bor | .bxor => if x == y && x == u32 then return ans x
  | _ => pure ()
  error p s!"unsupported operands for `{op.toString}` (unsigned arithmetic uses +%, -%, *%)"

private def constructor (c : Context) (p : Pos) (t : Ty) (vs : List Value) : Check Value := do
  let ts := vs.map Prod.fst
  let ok : Bool := match t with
    | .num s n =>
      match ts with
      | [.num k m] => (m == n || (m == 1 && s == k))
      | _ => ts.all (fun | .num k _ => k == s | _ => false) &&
          (ts.map (fun | .num _ k => k | _ => 0)).sum == n
    | .record name => (c.records.find? (·.name == name)).any fun r => r.fields.map (·.ty) == ts
    | _ => false
  unless ok do error p "incompatible shader constructor arguments"
  return (t, .call (.construct t) (vs.map Prod.snd))

/-- Print short source decimals directly. Very small or large values use scientific
notation. Range-check before producing a target literal, including enormous exponents. -/
private def floatLiteral (p : Pos) (m : Nat) (k : Int) : Check Expr := do
  let zero := Expr.literal "0.0f" f32 0
  if m == 0 then return zero
  let digits := toString m
  let point := (digits.length : Int) + k
  if point > 39 then error p "literal exceeds finite F32 range"
  if point < -45 then return zero
  let bits := SoftFloat.ofDecimal SoftFloat.f32 false m k
  if bits == SoftFloat.f32.inf false then error p "literal exceeds finite F32 range"
  if bits == 0 then return zero
  let text := if k == 0 then digits ++ ".0f"
    else if k < 0 && point > 0 then s!"{digits.take point.toNat}.{digits.drop point.toNat}f"
    else if point ≤ 0 && point ≥ -5 then "0." ++ String.ofList (List.replicate (-point).toNat '0') ++ digits ++ "f"
    else s!"{m}.0e{k}f"
  return .literal text f32 bits

/-- A call on a handle from an empty texture table does not run and yields zero: there is no
handle to pass. -/
private def guardHandles (call : List Expr → Expr) (t : Ty) (args : List Expr) : Expr :=
  let tables := args.filterMap fun | .guarded arr (.texture _) _ => some arr | _ => none
  let args := args.map fun | .guarded _ (.texture _) x => x | x => x
  tables.eraseDups.foldl (fun e arr => .guarded arr t e) (call args)

private partial def expr (c : Context) (e : Syntax.Expr) : M Value := do
  match e with
  | .ident p n =>
    let some l := c.locals.find? (·.name == n) | error p s!"unknown shader value `{n}`"
    return (l.ty, .var ((c.renames.lookup n).getD n))
  | .floatLit p m k bits =>
    unless bits.getD 32 == 32 do error p "shader literals must be F32"
    return (f32, ← floatLiteral p m k)
  | .intLit p n suffix =>
    let s := suffix.getD .u32
    unless (s == .u32 && n < 2^32) || (s == .i32 && n < 2^31) do error p "expected a 32-bit integer literal"
    let t := if s.signed then i32 else u32
    return (t, .literal (toString n ++ (if s.signed then "" else "u")) t n)
  | .boolLit _ b => return (.bool, .literal (toString b) .bool b.toNat)
  | .unary p op arg =>
    let (t, a) ← expr c arg
    if op == .neg && t.floating then return (t, .unary "-" a)
    if op == .not && t == .bool then return (t, .unary "!" a)
    error p "unsupported unary operator"
  | .binary p op l r =>
    let rhs := { c with divergent := c.divergent || op == .and || op == .or }
    binary p op (← expr c l) (← expr rhs r)
  | .field p base n =>
    let (t, a) ← expr c base
    match t with
    | .record rn =>
      let some f := (c.records.find? (·.name == rn)).bind (fun r => r.fields.find? (·.name == n))
        | error p s!"unknown field `{rn}.{n}`"
      -- The guard of an empty buffer stays outermost, so one field is read, not the record.
      if let .guarded arr _ x := a then return (f.ty, .guarded arr f.ty (.field x n false))
      return (f.ty, .field a n false)
    | .num s lanes =>
      if lanes > 1 && n.length > 0 && n.length ≤ 4 && n.toList.all ("xyzw".toList.take lanes |>.contains ·) then
        return (.num s n.length, .field a n true)
      error p s!"invalid vector swizzle `{n}`"
    | _ => error p "expected a shader record or vector"
  | .index p base idx =>
    if let (.runtimeArray el, a) ← expr c base then
      let (t, i) ← expr c idx
      unless t == u32 do error p "array indices must be U32"
      let .var root := a | error p "expected an array"
      -- Clamp to the host-supplied element count; a count of 0 has no last index.
      return (el, .guarded root el (.index a (.call (.intrinsic "min") [i, .call (.intrinsic "$lastIndex") [a]])))
    let (.array el count, a) ← expr c base | error p "expected an array"
    let (t, i) ← expr c idx
    unless t == u32 do error p "array indices must be U32"
    if let .intLit _ n _ := idx then
      if n ≥ count then error p "array index out of bounds"
      return (el, .index a i)
    return (el, .index a (.call (.intrinsic "min") [i, .literal s!"{count - 1}u" u32 (count - 1)]))
  | .vecCons p lane n none args =>
    let t ← resolveTy [] (.app p "Vec" [lane, n])
    if args.any (·.name.isSome) then error p "expected positional vector components"
    constructor c p t (← args.mapM fun a => expr c a.value)
  | .call p n args =>
    if args.any (·.name.isSome) then error p "expected positional shader arguments"
    let helper := c.funcs.find? (·.name == n)
    let implicitQuery := args.isEmpty && helper.isNone && (queryOp? n).isSome &&
      !c.records.any (·.name == n)
    let vs ← if implicitQuery then do
        let some q := c.lastQuery | error p "no preceding ray query in this scope"
        let some l := c.locals.find? (·.name == q) | error p "no preceding ray query in this scope"
        pure [(l.ty, Expr.var q)]
      else args.mapM fun a => expr c a.value
    let ts := vs.map Prod.fst
    let as_ := vs.map Prod.snd
    if let .ok t := resolveTy (c.records.map (·.name)) (.named p n) then return ← constructor c p t vs
    if c.divergent then modify fun s => { s with conditional := (p, n) :: s.conditional }
    if let some f := helper then
      unless f.stage == .helper && f.params.map (·.ty) == ts do error p s!"invalid call to shader function `{n}`"
      modify fun s => { s with callees := n :: s.callees }
      return (f.result, guardHandles (.call (.helper n)) f.result as_)
    if n == "atomicAdd" then
      -- The first operand is a place, not a value: an element of a writable U32 array.
      let place : Option String := match (args.map (fun a => a.value) : List Syntax.Expr) with
        | [.index _ (.ident _ root) _, _] => some root
        | _ => none
      let some root := place | error p "atomicAdd needs an element of a U32 array and a U32"
      unless ts == [u32, u32] do error p "atomicAdd needs an element of a U32 array and a U32"
      unless (c.locals.find? (·.name == root)).any (·.writable) do error p s!"cannot write immutable `{root}`"
      modify fun s => { s with intrinsics := n :: s.intrinsics }
      match as_ with
      | [.guarded arr _ dest, v] => return (u32, .guarded arr u32 (.call (.intrinsic n) [dest, v]))
      | _ => return (u32, .call (.intrinsic n) as_)
    let t ← mathType p n ts
    modify fun s => { s with intrinsics := n :: s.intrinsics }
    return (t, guardHandles (.call (.intrinsic n)) t as_)
  | _ => error e.pos "expression outside the shader profile"

private def isQueryConstructor : Expr → Bool
  | .call (.intrinsic n) _ => queryConstructors.contains n
  | _ => false

private def bindLocal (c : Context) (p : Pos) (l : Local) : Check Context := do
  if c.locals.any (·.name == l.name) then error p s!"duplicate shader local `{l.name}`"
  return { c with locals := l :: c.locals }

private def lvalue : Syntax.LValue → Syntax.Expr
  | .var p n => .ident p n
  | .index p base i => .index p (lvalue base) i
  | .field p base n => .field p (lvalue base) n

/-! ### Evaluation order

Clever evaluates operands from left to right and an assignment's index before its value. C++
leaves the order of operands and arguments open and evaluates the value of an assignment
first, so an expression with an effect (`atomicAdd`, `rayQueryProceed`) whose order a printer
could change is split into temporaries here. Everything else is pure and stays one expression. -/

private def isEffect : Expr → Bool
  | .call (.intrinsic n) _ => n == "atomicAdd" || n == "rayQueryProceed"
  | .guarded _ _ e => isEffect e
  | _ => false

/-- The operands evaluated before the node itself, in source order. The array of an index is a
place and not evaluated. -/
private partial def operands : Expr → List Expr
  | .literal .. | .var _ => []
  | .unary _ a | .field a _ _ => [a]
  | .binary _ l r => [l, r]
  | .index _ i => [i]
  | .call (.intrinsic "atomicAdd") [.index _ i, v] => [i, v]
  | .call _ args => args
  | .guarded _ _ e => operands e

private partial def withOperands : Expr → List Expr → Expr
  | .unary op _, [a] => .unary op a
  | .field _ n sw, [a] => .field a n sw
  | .binary op _ _, [l, r] => .binary op l r
  | .index a _, [i] => .index a i
  | .call fn@(.intrinsic "atomicAdd") [.index a _, _], [i, v] => .call fn [.index a i, v]
  | .call fn _, args => .call fn args
  | .guarded arr t e, xs => .guarded arr t (withOperands e xs)
  | e, _ => e

private partial def hasEffect (e : Expr) : Bool := isEffect e || (operands e).any hasEffect

/-- An effect cannot change the value of `e`: it reads no buffer and no ray query. -/
private partial def stable : Expr → Bool
  | .index .. => false
  | .call (.intrinsic n) args => !isEffect (.call (.intrinsic n) args) && !n.startsWith "rayQuery" && args.all stable
  | .guarded _ _ e => stable e
  | e => (operands e).all stable

/-- Every target evaluates `e` in source order as it stands: at most one operand of each node
has an effect and the others do not depend on it, or the node is a C++ `&&` or `||`. -/
private partial def sequenced (e : Expr) : Bool :=
  !hasEffect e || match e with
  | .binary "&&" l r | .binary "||" l r => sequenced l && sequenced r
  | _ =>
    let (effects, rest) := (operands e).partition hasEffect
    match e, effects with
    | _, [] => true
    | .guarded .., _ => false  -- an operand runs whether the buffer is empty or not
    | _, [x] => rest.all stable && sequenced x
    | _, _ => false

private partial def typeOf (c : Context) (temps : List (String × Ty)) : Expr → Ty
  | .literal _ t _ | .guarded _ t _ | .call (.construct t) _ => t
  | .var n => (temps.lookup n).getD (((c.locals.find? (·.name == n)).map (·.ty)).getD .unit)
  | .unary _ a => typeOf c temps a
  | .binary op l r =>
    let (a, b) := (typeOf c temps l, typeOf c temps r)
    if ["==", "!=", "<", "<=", ">", ">=", "&&", "||"].contains op then .bool
    else if a == .mat4x3 then .num .f32 3 else if b == .mat4x3 then .num .f32 4
    else if a == f32 then b else a
  | .call (.helper n) _ => ((c.funcs.find? (·.name == n)).map (·.result)).getD .unit
  | .call (.intrinsic n) args =>
    if n == "atomicAdd" || n == "$lastIndex" then u32 else
    let ts := args.map (typeOf c temps)
    match mathType {} n ts with | .ok t => t | .error _ => ts.headD .unit
  | .field a n sw =>
    match typeOf c temps a with
    | .num s _ => if sw then .num s n.length else .unit
    | .record r => (((c.records.find? (·.name == r)).bind fun r => r.fields.find? (·.name == n)).map (·.ty)).getD .unit
    | _ => .unit
  | .index a _ => match typeOf c temps a with | .array el _ | .runtimeArray el => el | _ => .unit

/-- Statements to run first, then what is left of the expression. -/
private abbrev Settle := StateT (Array Stmt) M

private def temp (c : Context) (e : Expr) (mutable := false) : Settle Expr := do
  let temps := (← getThe Uses).temps
  let n := s!"$t{temps.length}"
  let t := typeOf c temps e
  modifyThe Uses fun s => { s with temps := (n, t) :: temps }
  modify (·.push (.decl n t mutable e))
  return .var n

mutual
/-- `e` without effects: each one runs in a temporary, in source order. -/
private partial def settle (c : Context) (e : Expr) : Settle Expr := do
  unless hasEffect e do return e
  match e with
  | .binary "&&" l r | .binary "||" l r =>
    if hasEffect r then
      -- The right side runs only when the left side leaves the result open.
      let flag ← temp c (← settle c l) true
      let (r, body) ← (settle c r).run #[]
      modify (·.push (.branch (if e matches .binary "&&" .. then flag else .unary "!" flag)
        (body.push (.assign flag r)).toList []))
      return flag
  | _ => pure ()
  let e' := withOperands e (← settleAll c (operands e))
  if isEffect e then temp c e' else return e'

/-- Operands from left to right. One that a later effect could change is read before it. -/
private partial def settleAll (c : Context) (es : List Expr) : Settle (List Expr) := do
  match es with
  | [] => return []
  | e :: rest =>
    let e ← settle c e
    let e ← if rest.any hasEffect && !stable e then temp c e else pure e
    return e :: (← settleAll c rest)
end

private def ordered (c : Context) (e : Expr) : Settle Expr :=
  if sequenced e then return e else settle c e

/-- Assign to `dest`, whose index is evaluated before `value`. A store to an empty unsized
buffer is skipped; its operands still run. -/
private def assignTo (c : Context) (dest value : Expr) : Settle Unit := do
  match dest with
  | .guarded arr _ (.index a i) =>
    let xs ← settleAll c [i, value]
    modify (·.push (.branch (.call (.intrinsic "$nonEmpty") [.var arr]) [.assign (.index a xs[0]!) xs[1]!] []))
  | .index a i =>
    let inPlace := if hasEffect i then sequenced i && stable value else !hasEffect value || (stable i && sequenced value)
    let (i, value) ← if inPlace then pure (i, value) else do
      let xs ← settleAll c [i, value]
      pure (xs[0]!, xs[1]!)
    modify (·.push (.assign (.index a i) value))
  | _ =>
    let value ← ordered c value
    modify (·.push (.assign dest value))

private partial def block (ctx : Context) (ss : List Syntax.Stmt) (top : Bool) : M (List Stmt) := do
  let mut c := ctx
  let mut body := #[]
  for (s, k) in ss.zipIdx do
    let last := top && k + 1 == ss.length
    match s with
    | .valDecl p n ty init | .varDecl p n ty init =>
      let (t, a) ← expr c init
      if t.isQuery then
        unless isQueryConstructor a && (s matches .valDecl ..) do
          error p "RayQuery must be an immutable local initialized by rayQueryTrace, rayQueryTraceMasked, rayQueryTraceAny, rayQueryTraceMotion or rayQueryBegin"
      else unless t.value do error p "expected a shader value"
      if let some ann := ty then
        let annTy ← resolveTy (c.records.map (·.name)) ann
        unless t == annTy || (t.isQuery && annTy.isQuery) do error p "local type mismatch"
      let mutVar := s matches .varDecl ..
      c ← bindLocal c p ⟨n, t, mutVar⟩
      let mut irName := n
      if t.isQuery then
        let used := (← get).queryNames
        if used.contains n then
          irName := s!"{n}${used.length}"
          c := { c with renames := (n, irName) :: c.renames, locals := ⟨irName, t, false⟩ :: c.locals }
        modify fun uses => { uses with queryNames := irName :: uses.queryNames }
        c := { c with lastQuery := some irName }
      let (a, pre) ← (ordered c a).run #[]
      body := (body ++ pre).push (.decl irName t mutVar a)
    | .assign p dest op value =>
      let some v := c.locals.find? (·.name == dest.root) | error p "unknown assignment target"
      unless v.writable do error p s!"cannot write immutable `{v.name}`"
      if dest matches .field .. then error p "record fields and vector swizzles are immutable"
      let d ← expr c (lvalue dest)
      unless d.1.value do error p "cannot assign an entire buffer"
      -- `a[i] op= x` reads and writes one element: `i` is evaluated once.
      let (d, pre) ← if op.isNone then pure (d, #[]) else (do
        let [i] := operands d.2 | return d
        let i ← settle c i
        let i ← if stable i then pure i else temp c i
        return (d.1, withOperands d.2 [i]) : Settle Value).run #[]
      let r ← expr c value
      let r ← match op with | some o => binary p o d r | none => pure r
      unless d.1 == r.1 do error p "assignment type mismatch"
      let ((), store) ← (assignTo c d.2 r.2).run #[]
      body := body ++ pre ++ store
    | .expr p (.ifE _ cond (.block _ yes) no) =>
      let (t, test) ← expr c cond
      unless t == .bool do error p "if condition must be Bool"
      let branchCtx := { c with divergent := c.divergent || !(cond matches .boolLit ..) }
      let els ← match no with
        | none => pure []
        | some (.block _ xs) => block branchCtx xs false
        | _ => error p "expected a shader else block"
      let (test, pre) ← (ordered c test).run #[]
      body := (body ++ pre).push (.branch test (← block branchCtx yes false) els)
    | .forRange p n ty lo hi ss =>
      let (lt, l) ← expr c lo
      let (ht, h) ← expr c hi
      unless lt == u32 && ht == u32 && (← ty.mapM (fun a => liftM (m := Check) (resolveTy [] a))).getD u32 == u32 do error p "shader range bounds must be U32"
      let inner ← bindLocal c p ⟨n, u32, false⟩
      let uniformBounds := (lo matches .intLit ..) && (hi matches .intLit ..)
      -- The bounds are read once, before the first iteration: the body may write what they read.
      let fixed : Bool := match h with
        | .literal .. => true
        | .var n => !(c.locals.find? (·.name == n)).any (·.writable)
        | _ => false
      let ((l, h), pre) ← (do
        let [l, h] ← settleAll c [l, h] | return (l, h)
        return (l, ← if fixed then pure h else temp c h) : Settle (Expr × Expr)).run #[]
      body := (body ++ pre).push (.range n l h (← block { inner with divergent := c.divergent || !uniformBounds } ss false))
    | .whileLoop p cond measure ss =>
      if measure.isSome then error p "shader loops take no `decreases` measure"
      -- The condition runs again after each iteration, so it is divergent too.
      let inner := { c with divergent := true }
      let (t, test) ← expr inner cond
      unless t == .bool do error p "while condition must be Bool"
      let ss ← block inner ss false
      if sequenced test then body := body.push (.loop test ss)
      else
        -- The condition needs statements of its own: before the loop and after each iteration.
        let (flag, pre) ← (do temp c (← settle c test) true).run #[]
        let (test, again) ← (settle c test).run #[]
        body := (body ++ pre).push (.loop flag (ss ++ again.toList ++ [.assign flag test]))
    | .ret p none =>
      unless last && c.result == .unit do error p "expected a final return matching the result type"
      body := body.push (.ret none)
    | .ret p (some e) | .expr p e =>
      let (t, a) ← expr c e
      let (a, pre) ← (ordered c a).run #[]
      body := body ++ pre
      if (s matches .ret ..) || (last && c.result != .unit) then
        unless last && t == c.result && t != .unit do error p "shader return type mismatch or non-final return"
        body := body.push (.ret (some a))
      else
        if t.isQuery && isQueryConstructor a then
          let id := (← get).queryCount
          modify fun uses => { uses with queryCount := id + 1 }
          let n := s!"$query{id}"
          c := { c with lastQuery := some n, locals := ⟨n, t, false⟩ :: c.locals }
          body := body.push (.decl n t false a)
        else
          unless t == .unit do error p "unused shader value"
          body := body.push (.eval a)
    | _ => error s.pos "statement outside the shader profile"
  if top && c.result != .unit && !(body.back?.any (· matches .ret _)) then
    error (ss.getLast?.map (·.pos) |>.getD {}) "missing shader result"
  return body.toList

private def isShader : Syntax.Decl → Bool
  | .func f => f.gpuStage.isSome
  | .data d => d.gpu || d.fields.any (·.gpuAttr != .plain)
  | _ => false

/-- Order helpers before callers for Metal, propagate intrinsic requirements through calls,
and reject recursive shaders (also invalid in WGSL). -/
private def order (fs : List (Pos × Func)) : Check (List Func) := do
  let mut done : List Func := []
  let mut pending := fs
  for _ in [:fs.length] do
    if pending.isEmpty then break
    let (ready, rest) := pending.partition fun (_, f) => f.callees.all fun n => done.any (·.name == n)
    if ready.isEmpty then error pending.head!.1 "recursive shader call graph"
    for (p, f) in ready do
      let ops := (f.intrinsics ++ (done.filter (f.callees.contains ·.name)).flatMap (·.intrinsics)).eraseDups
      if f.stage != .helper then
        if f.stage != .fragment && ops.any (["dpdx", "dpdy", "fwidth", "texSample"].contains ·) then
          error p "derivatives and implicit texture sampling require a fragment entry point"
        if f.stage != .compute && ops.contains "workgroupBarrier" then error p "workgroupBarrier requires a compute entry point"
        if f.stage == .vertex && ops.contains "simdShuffle" then error p "simdShuffle requires a compute or fragment entry point"
      done := done ++ [{ f with intrinsics := ops }]
    pending := rest
  return done

def elaborate (ast : Syntax.Program) : Check (Syntax.Program × Module) := do
  let (ds, host) := ast.decls.partition isShader
  if ds.isEmpty then return (ast, {})
  let mut names := host.map (·.name)
  for d in ds do
    if names.contains d.name then error d.pos s!"duplicate shader declaration `{d.name}`"
    names := d.name :: names
  let rs ← (ds.filterMap fun | .data d => some d | _ => none).mapM makeRecord
  let decls := ds.filterMap fun | .func d => some d | _ => none
  let sigs ← decls.mapM (signature rs)
  let lengths := (Module.mk rs sigs).lengthsBinding
  for (d, f) in decls.zip sigs do
    if !f.unsized.isEmpty && lengths ≥ 31 then
      error d.pos s!"the hidden element-count buffer of `Array<T>` bindings needs @binding({lengths}), past the portable Metal range"
  let bodies ← (decls.zip sigs).mapM fun (d, f) => do
    let locals := f.params.map (fun a => Local.mk a.name a.ty a.writable) ++
      f.sharedVars.map (fun a => Local.mk a.name a.ty true)
    let ss ← match d.body with
      | .block _ ss => pure ss
      | .expr e => pure [Syntax.Stmt.expr e.pos e]
      | .none => error d.pos "missing shader body"
    let (body, uses) ← (block ⟨rs, sigs, locals, f.result, false, none, []⟩ ss true).run {}
    return ((d.pos, { f with body, intrinsics := uses.intrinsics.eraseDups, callees := uses.callees.eraseDups }), uses.conditional)
  let fs ← order (bodies.map Prod.fst)
  for (p, n) in bodies.flatMap Prod.snd do
    let ops := (fs.find? (·.name == n)).map (·.intrinsics) |>.getD [n]
    if ops.any (["workgroupBarrier", "dpdx", "dpdy", "fwidth", "texSample", "simdShuffle"].contains ·) then
      error p s!"`{n}` requires uniform control flow"
  return ({ ast with decls := host }, ⟨rs, fs⟩)

end Clever.Gpu
