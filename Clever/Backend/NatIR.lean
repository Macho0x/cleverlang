import Clever.Driver
import Clever.Flow.CallGraph
import Clever.Flow.Scalarize

/-! Flow → clever-nat's text interchange. Keep immutable temporaries in SSA. Only
mutable slots need mem2reg. The same builder emits the process entry and call harness. -/
namespace Clever.Backend.NatIR
open Flow

def ty : VTy → String
  | .ptr => "i64"
  | .bv w => toString w
  | .vec l n => s!"v{n}i{l.bits}"

def hex (bs : Array UInt8) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut s := ""
  for b in bs do
    s := (s.push digits[b.toNat / 16]!).push digits[b.toNat % 16]!
  return s

structure State where
  lines : Array String := #[]
  decls : Array String := #[]
  globals : Array String := #[]
  segments : Std.HashMap String Nat := {}
  names : Std.HashMap String String := {}
  types : Std.HashMap Nat VTy := {}
  vars : Std.HashMap Nat Nat := {}
  temps : Std.HashMap Nat String := {}
  inverted : Std.HashMap Nat (String × String × String) := {}
  labels : Std.HashMap String Nat := {}
  next : Nat := 0
  blocks : Nat := 1
  slots : Nat := 0
  closed : Bool := false
  wide : Bool := false
  stack : Option (Nat × Nat) := none
  indirect : Option String := none
  deriving Inhabited

abbrev Emit := StateT State (Except String)

def line (s : String) : Emit Unit := modify fun st => { st with lines := st.lines.push s }
def fresh : Emit String := do
  let i := (← get).next
  modify fun s => { s with next := i+1 }
  return s!"%{i}"

def valOf (rhs : String) : Emit String := do
  let v ← fresh
  line s!"  {v} = {rhs}"
  return v

def constOf (n : Nat) (t := "i64") := valOf s!"const {t} #{n}"
def blockId : Emit Nat := do
  let n := (← get).blocks
  modify fun s => { s with blocks := n+1 }
  return n

def term (s : String) : Emit Unit := do
  unless (← get).closed do
    line ("  " ++ s)
    modify fun st => { st with closed := true }

def start (b : Nat) : Emit Unit := do
  term s!"br b{b}"
  line s!"b{b}:"
  modify fun st => { st with closed := false }

def global (bs : Array UInt8) (mut_ := false) (al := 16) : Emit Nat := do
  let i := (← get).globals.size
  let attr := if mut_ then "mut " else ""
  let init := if bs.isEmpty then "zero 1" else "hex \"" ++ hex bs ++ "\""
  modify fun s => { s with globals := s.globals.push s!"global {attr}#{i} align {al} {init}" }
  return i

def data (bs : Array UInt8) (writable := false) : Emit String := do
  valOf s!"gaddr i64 #{← global bs writable}"

def slot (n al : Nat) : Emit String := do
  let i := (← get).slots
  modify fun s => { s with slots := i+1, decls := s.decls.push s!"slot #{i} size {max n 1} align {al}" }
  valOf s!"slotaddr i64 #{i}"

def typeOf (d : Nat) : Emit VTy := do
  let some t := (← get).types[d]? | throw s!"unknown local {d}"
  return t

def put (d : Nat) (v : String) : Emit Unit := do
  if let some k := (← get).vars[d]? then line s!"  vset #{k} {v}"
  else modify fun s => { s with temps := s.temps.insert d v }

def operand : Operand → Emit String
  | .imm w n => constOf n (toString w)
  | .local d => do
    if let some k := (← get).vars[d]? then valOf s!"vget {ty (← typeOf d)} #{k}"
    else
      let some v := (← get).temps[d]? | throw s!"undefined local {d}"
      return v

def opTy : Operand → Emit String
  | .imm w _ => pure (toString w)
  | .local d => do return ty (← typeOf d)

def cast (op src dst v : String) : Emit String :=
  if src == dst then pure v else valOf s!"{op} {dst} {v}"

def extend (v : Operand) : Emit String := do cast "zext" (← opTy v) "i64" (← operand v)
def condOf (v : Operand) : Emit String := do
  let t ← opTy v
  if t == "i1" then operand v else valOf s!"icmp i1 ne {← operand v}, {← constOf 0 t}"

def addr (a : Addr) : Emit String := do
  let mut p ← operand a.base
  if let some i := a.index then
    let mut x ← extend i
    if a.scale != 1 then x ← valOf s!"mul i64 {x}, {← constOf a.scale}"
    p ← valOf s!"add i64 {p}, {x}"
  if a.offset != 0 then p ← valOf s!"add i64 {p}, {← constOf (W.w64.wrap a.offset)}"
  return p

def call (name : String) (args : List String) (result := "i64") : Emit String :=
  valOf s!"call {result} @{name} {", ".intercalate args}"

def invoke (name : String) (args : List String) : Emit Unit :=
  line s!"  call @{name} {", ".intercalate args}"

def results (name : String) (args ts : List String) : Emit (List String) := do
  -- The common result-register budget is nine. Large tuples (including
  -- scalarized SIMD groups) use an extra pointer to caller-owned storage.
  if ts.length > 9 then
    let buf ← slot (16*ts.length) 16
    invoke name (buf :: args)
    return ← ts.zipIdx.mapM fun (t,i) => valOf s!"load {t} #{16*i} {buf}"
  let t :: rest := ts | invoke name args; return []
  let v ← call name args t
  let mut vs := [v]
  for (u,k) in rest.zipIdx do
    vs := vs ++ [← valOf s!"res2 {u} #{k+1} {v}"]
  return vs

def symbol (n : String) : Emit String := do
  let some s := (← get).names[n]? | throw s!"unknown function {n}"
  return s

def hostCall (n : String) (args : List String) : Emit (String × List String) := do
  match n with
  | "clever_io_clock_now" => return ("__rt_clock_mono_ns", [])
  | "clever_io_wall_now" => return ("__rt_clock_wall_ns", [])
  | "ioArgCount" => return ("__rt_flow_args", args)
  | "ioArgLen" => return ("__rt_flow_arglen", args)
  | "ioArgByte" => return ("__rt_flow_argbyte", args)
  | "ioEnvLen" => return ("__rt_flow_envlen", args)
  | "ioEnvByte" => return ("__rt_flow_envbyte", args)
  | "clever_io_read" =>
    let [stream, p, len] := args | throw "invalid In.read arguments"
    return ("__rt_read_full", [← valOf s!"load i64 {stream}", p, len])
  | "clever_io_read_some" => return ("__rt_flow_read", args)
  | "clever_io_read_byte" => return ("__rt_flow_read_byte", args)
  | "clever_io_write" => return ("__rt_flow_write", args)
  | "clever_io_println" => return ("__rt_flow_println", args)
  | "clever_io_print_u64" => return ("__rt_flow_print", args)
  | _ => throw s!"unsupported host import {n}"

def trapCode : TrapReason → Nat
  | .overflow => 1 | .divByZero => 2 | .badShift => 3 | .outOfBounds => 4
  | .unreachable => 5 | .unwrap => 6 | .contract => 8 | .measure => 9
  | .outOfMemory => 10 | .overlap => 11 | .recMeasure => 12
  | .deadlock => 13 | .boundary => 14 | .stackOverflow => 15

def assign (d : Nat) (rhs : String) : Emit Unit := do put d (← valOf rhs)
def dest (d : Nat) : Emit String := do return ty (← typeOf d)

-- Flow keeps IEEE bits in integer locals. Cross into the FP register class
-- only around FP operations, canonicalizing NaNs at observable boundaries.
def canonical (w : W) (x : String) : Emit String := do
  let f := FloatPrim.fmtOf w
  let t := toString w
  let mag ← valOf s!"and {w} {x}, {← constOf (w.minBits-1) t}"
  let nan ← valOf s!"icmp i1 ugt {mag}, {← constOf (f.expMax * 2^f.mb) t}"
  valOf s!"select {w} {nan}, {← constOf f.qnan t}, {x}"

def floating (p : FloatPrim) (vs : List String) (t : String) : Emit String := do
  let x :: _ := vs | throw "missing floating-point operand"
  let fp (w : W) := s!"f{w.bits}"
  let bits (v : String) := valOf s!"bitcast {t} {v}"
  let asFP (w : W) (v : String) := valOf s!"bitcast {fp w} {v}"
  match p.exact with
  | .fromBits _ | .relabel _ => return x
  | .toBits w => canonical w x
  | .ofInt sg src dst =>
    let op := if sg then "sitofp" else "uitofp"
    let a ← if src.bits < 32 then cast (if sg then "sext" else "zext") (toString src) "i32" x else pure x
    bits (← valOf s!"{op} {fp dst} {a}")
  | .cvt src dst =>
    let op := if src == .w32 then "fpext" else "fptrunc"
    bits (← valOf s!"{op} {fp dst} {← asFP src x}")
  | .cmp op w =>
    let cc := if op == .eq || op == .ne then op.name else "s" ++ op.name
    let c ← valOf s!"fcmp i1 {cc} {", ".intercalate (← vs.mapM (asFP w))}"
    cast "zext" "i1" t c
  | .toIntOk sg src dst =>
    let f := FloatPrim.fmtOf src
    let bound := 2 ^ (dst.bits - (if sg then 1 else 0))
    let hi ← constOf (SoftFloat.ofInt f false bound) (fp src)
    -- When MIN-1 rounds to MIN, MIN itself is the first admissible FP value.
    let exact := sg && SoftFloat.ofInt f true (bound+1) == SoftFloat.ofInt f true bound
    let lo ← constOf (SoftFloat.ofInt f true (if sg then bound+1 else 1)) (fp src)
    let a ← asFP src x
    let left ← valOf s!"fcmp i1 {if exact then "sge" else "sgt"} {a}, {lo}"
    let right ← valOf s!"fcmp i1 slt {a}, {hi}"
    cast "zext" "i1" t (← valOf s!"and i1 {left}, {right}")
  | .toInt sg src dst =>
    -- SSE has only signed 64-bit conversion. Translate the upper half
    -- exactly by 2^63 and restore that bit after the signed conversion.
    if !sg && dst == .w64 then
      let a ← asFP src x
      let half ← constOf (SoftFloat.ofInt (FloatPrim.fmtOf src) false (2^63)) (fp src)
      let upper ← valOf s!"fcmp i1 sge {a}, {half}"
      let delta ← valOf s!"fsub {fp src} {a}, {half}"
      let biased ← valOf s!"bitcast {src} {delta}"
      let raw ← valOf s!"select {src} {upper}, {biased}, {x}"
      let lo ← asFP src raw
      let sign ← valOf s!"select i64 {upper}, {← constOf (2^63)}, {← constOf 0}"
      return ← valOf s!"xor i64 {← valOf s!"fptosi i64 {lo}"}, {sign}"
    let op := if sg then "fptosi" else "fptoui"
    let u := if dst.bits < 32 then "i32" else toString dst
    cast "trunc" u t (← valOf s!"{op} {u} {← asFP src x}")
  | .rsqrt w =>
    let root ← valOf s!"fsqrt {fp w} {← asFP w x}"
    let one ← constOf (SoftFloat.ofInt (FloatPrim.fmtOf w) false 1) (fp w)
    bits (← valOf s!"fdiv {fp w} {one}, {root}")
  | .add w | .sub w | .mul w | .div w | .neg w | .abs w | .sqrt w | .fma w =>
    let op := match p.exact with
      | .add _ => "fadd" | .sub _ => "fsub" | .mul _ => "fmul" | .div _ => "fdiv"
      | .neg _ => "fneg" | .abs _ => "fabs" | .sqrt _ => "fsqrt" | _ => "fma"
    bits (← valOf s!"{op} {fp w} {", ".intercalate (← vs.mapM (asFP w))}")
  | .fast _ => throw "unexpected nested fast float"

def prim (ds : List Nat) (p : Prim) (xs : List Operand) : Emit Unit := do
  let vs ← xs.mapM operand
  let d :: _ := ds | throw s!"empty primitive {p.name}"
  let t ← dest d
  let args := ", ".intercalate vs
  match p, ds, vs with
  | .float f, _, _ => put d (← floating f vs t)
  | .ct .ctBool, _, [v] => put d (← cast "zext" (← opTy xs.head!) "i64" v)
  | .ct (.declassify _), _, [v] => put d v
  | .scalar (.addCarry _), [lo,hi], _ | .scalar (.subBorrow _), [lo,hi], _ =>
    let op := if p.name == "addCarry" then "adc" else "sbc"
    let [a,b,cin] := vs | throw "carry arity"
    let carry ← cast "zext" (← opTy xs.getLast!) t cin
    let v ← valOf s!"{op} {t} {a}, {b}, {carry}"
    let c ← valOf s!"{op}o i1 {a}, {b}, {carry}"
    put lo v
    put hi (← cast "zext" "i1" (← dest hi) c)
  | .scalar (.byteSwap _), _, _ => assign d s!"bswap {t} {args}"
  | .scalar (.clz _), _, _ | .scalar (.ctz _), _, _ | .scalar (.select _), _, _ =>
    assign d s!"{p.name} {t} {args}"
  | .scalar (.expect _), _, [a] => put d a
  | .vec .tbl16, _, _ | .vec (.lookup 16 16), _, _ => assign d s!"vtbl1 {t} {args}"
  | .vec (.splat ..), _, _ => assign d s!"splat {t} {args}"
  | .vec (.lane _ _ k), _, _ => assign d s!"extract {t} #{k} {args}"
  | .vec (.withLane _ _ k), _, _ => assign d s!"insert {t} #{k} {args}"
  | .vec (.cons ..), _, a :: rest =>
    let mut v ← valOf s!"splat {t} {a}"
    for (x,k) in rest.zipIdx do v ← valOf s!"insert {t} #{k+1} {v}, {x}"
    put d v
  | .vec (.bin op ..), _, [a,b] =>
    let code ← match op with
      | .add => pure "add" | .sub => pure "sub" | .mul => pure "mul"
      | .and => pure "and" | .or => pure "or" | .xor => pure "xor"
      | .eq => pure "vcmpeq" | .lt => pure "vcmhi" | .ltS => pure "vcmgt"
      | _ => throw "unsupported SIMD operation"
    let operands := if op == .lt || op == .ltS then s!"{b}, {a}" else args
    assign d s!"{code} {t} {operands}"
  | _, _, _ => throw s!"unsupported primitive {p.name}"

def label (l : String) : Emit Nat := do
  let some b := (← get).labels[l]? | throw s!"unbound label {l}"
  return b

partial def body (is : List Inst) : Emit Unit := do
  for i in is do
    if (← get).closed then break
    match i with
    | .bin d op w a b =>
      let x ← operand a
      let y ← operand b
      if (op == .uge || op == .sge) && !(← get).vars.contains d then
        let cc := if op == .uge then "ult" else "slt"
        modify fun s => { s with inverted := s.inverted.insert d (cc,x,y) }
      if op.isComparison then
        let c ← valOf s!"icmp i1 {op.mnemonic} {x}, {y}"
        put d (← cast "zext" "i1" (← dest d) c)
      else if op == .mulhiU || op == .mulhiS then
        let signed := op == .mulhiS
        if w == .w64 then
          assign d s!"{if signed then "smulh" else "umulh"} i64 {x}, {y}"
        else
          let ext := if signed then "sext" else "zext"
          let m ← valOf s!"mul i64 {← cast ext (toString w) "i64" x}, {← cast ext (toString w) "i64" y}"
          assign d s!"trunc {w} {← valOf s!"lshr i64 {m}, {← constOf w.bits}"}"
      else assign d s!"{op.mnemonic} {w} {x}, {y}"
    | .mov d a => put d (← operand a)
    | .not d w a => assign d s!"xor {w} {← operand a}, {← constOf w.mask (toString w)}"
    | .zext d f t a => put d (← cast "zext" (toString f) (toString t) (← operand a))
    | .sext d f t a => put d (← cast "sext" (toString f) (toString t) (← operand a))
    | .trunc d f t a => put d (← cast "trunc" (toString f) (toString t) (← operand a))
    | .select d _ c a b => assign d s!"select {← dest d} {← condOf c}, {← operand a}, {← operand b}"
    | .alloca d n al =>
      let p ← slot n al
      put d p
      discard <| call "__rt_memset" [p, ← constOf 0, ← constOf n]
    | .dataAddr d n =>
      let some k := (← get).segments[n]? | throw s!"unknown segment {n}"
      assign d s!"gaddr i64 #{k}"
    | .addr d a => put d (← addr a)
    | .load d w a =>
      let t := if w == .w1 then "i8" else toString w
      let x ← valOf s!"load {t} #{W.w64.wrap a.offset} {← addr { a with offset := 0 }}"
      put d (← cast (if (← dest d) == "i1" then "trunc" else "zext") t (← dest d) x)
    | .store w a v =>
      let t := if w == .w1 then "i8" else toString w
      let x ← cast (if (← opTy v) == "i1" then "zext" else "trunc") (← opTy v) t (← operand v)
      line s!"  store #{W.w64.wrap a.offset} {x}, {← addr { a with offset := 0 }}"
    | .memcpy a b n => discard <| call "__rt_memmove" [← addr a, ← addr b, ← constOf n]
    | .memset a b n => discard <| call "__rt_memset" [← addr a, ← constOf b, ← constOf n]
    | .copyBytes a b n => discard <| call "__rt_memcpy" [← addr a, ← addr b, ← extend n]
    | .fillBytes a b n => discard <| call "__rt_memset" [← addr a, ← extend b, ← extend n]
    | .prim ds p xs => prim ds p xs
    | .vload d _ _ a => assign d s!"load {← dest d} #{W.w64.wrap a.offset} {← addr { a with offset := 0 }}"
    | .vstore _ _ a v => line s!"  store #{W.w64.wrap a.offset} {← operand v}, {← addr { a with offset := 0 }}"
    | .par n ctx count => invoke (← symbol n) [← operand ctx, ← constOf 0, ← operand count]
    | .call kind ds n xs =>
      let args ← xs.mapM operand
      let (name, args) ← if kind == .direct then do pure (← symbol n, args) else hostCall n args
      let vs ← results name args (← ds.mapM dest)
      for (d,v) in ds.zip vs do
        if name == "__rt_read_full" then
          -- Unlike __rt_flow_read, the full read returns -errno on failure.
          let failed ← valOf s!"icmp i1 ugt {v}, {← constOf (2^64 - 4096)}"
          assign d s!"select i64 {failed}, {← constOf 0}, {v}"
        else put d v
    | .trap r _ => term s!"trap #{trapCode r}"
    | .block l xs | .loop l xs =>
      let b ← blockId
      modify fun s => { s with labels := s.labels.insert l b }
      if let .loop .. := i then start b
      body xs
      if let .block .. := i then start b
    | .ite c [.trap r _] [] => line s!"  trapif #{trapCode r} {← condOf c}"
    | .ite c [] [.trap r _] =>
      line s!"  trapif #{trapCode r} {← valOf s!"xor i1 {← condOf c}, {← constOf 1 "i1"}"}"
    | .ite c t e =>
      let a ← blockId
      let b ← blockId
      let j ← blockId
      term s!"cbr {← condOf c}, b{a}, b{b}"
      start a
      body t
      term s!"br b{j}"
      start b
      body e
      start j
    | .switch c w arms defBody =>
      let sv ← operand c
      let j ← blockId
      for (ks, armBody) in arms do
        let armBlk ← blockId
        for k in ks do
          let nxt ← blockId
          let cmp ← valOf s!"icmp i1 eq {sv}, {← constOf k (toString w)}"
          term s!"cbr {cmp}, b{armBlk}, b{nxt}"
          start nxt
        let skipBlk ← blockId
        term s!"br b{skipBlk}"
        start armBlk
        body armBody
        term s!"br b{j}"
        start skipBlk
      body defBody
      term s!"br b{j}"
      start j
    | .br l => term s!"br b{← label l}"
    | .brIf c l =>
      let b ← blockId
      -- Canonical counted loop: i < n enters the body, false exits.
      -- Keep the original comparison if it has other uses (DCE otherwise).
      let inversions := (← get).inverted
      let inv := match c with
        | .local d => inversions[d]?
        | _ => none
      if let some (cc,x,y) := inv then
        term s!"cbr {← valOf s!"icmp i1 {cc} {x}, {y}"}, b{b}, b{← label l}"
      else term s!"cbr {← condOf c}, b{← label l}, b{b}"
      start b
    | .ret xs =>
      if let some buf := (← get).indirect then
        for (v,k) in xs.zipIdx do line s!"  store #{16*k} {← operand v}, {buf}"
        term "ret"
      else term ("ret " ++ ", ".intercalate (← xs.mapM operand))
    | .halloc d n _ | .hrealloc d none n => put d (← call "__rt_flow_alloc" [← extend n])
    | .hfree p => invoke "__rt_flow_free" [← operand p]
    | .hrealloc d (some p) n => put d (← call "__rt_flow_resize" [← operand p, ← extend n])
    | .arenaEnter d => put d (← call "__rt_flow_enter" [] "i32")
    | .arenaExit a => invoke "__rt_flow_exit" [← operand a]
    | .assume c origin =>
      unless Flow.isGhost origin do
        let b ← blockId
        let dead ← blockId
        term s!"cbr {← condOf c}, b{b}, b{dead}"
        start dead
        term "trap #5"
        start b

def function (name : String) (ps rs : List String) (attrs : String) (code : Emit Unit) : Emit String := do
  let st ← get
  set ({ names := st.names, globals := st.globals, segments := st.segments, wide := st.wide, stack := st.stack } : State)
  line "b0:"
  code
  term (if rs.isEmpty then "ret" else "trap #5")
  let ret := match rs with
    | [] => "void" | [r] => r | _ => "(" ++ ", ".intercalate rs ++ ")"
  let s ← get
  let header := s!"fun @{name}({", ".intercalate ps}): {ret}{attrs} " ++ "{"
  return "\n".intercalate ([header] ++ s.decls.toList ++ s.lines.toList ++ ["}\n"])

/-- Split a guarded, single-write Buf loop at its first iteration. Reserve
preserves length and returns a unique handle. The loop can only write scalar
payload, so the handle, reference count and lengths stay invariant. Keep the
zero-trip exit ahead of ALL memory traffic, including the COW slow path. -/
private def uniqueLoop? (params mutableIds : List Nat) (iv : Nat) (exit back : String)
    (xs : List Inst) : Option (List Inst) := do
  let [.bin test .uge .w64 (.local i) n, .brIf (.local cond) out] := xs.take 2 | none
  guard (iv == i && cond == test && out == exit)
  let cow := (xs.drop 2).take 5
  let [.load h .w64 cell, .load rc .w64 r, .load len .w64 l,
       .bin eq .eq .w64 (.local rc') (.imm .w64 1),
       .ite (.local ok) [.mov dst (.local h')]
         [.call .direct [res] "clv$buf$reserve" [.local src, .local size, .imm _ _, .imm _ _],
          .store .w64 saved (.local v)]] := cow | none
  let .local p := cell.base | none
  guard (params.contains p && cell == {base := .local p} && saved == cell &&
    r == {base := .local h} && l == {base := .local h, offset := 8} &&
    rc == rc' && eq == ok && dst == res && res == v && h == src && h == h' && len == size)
  let tail := xs.drop 7
  let [.store _ a _, .bin inc .add .w64 (.local j) (.imm .w64 1), .br toBack] :=
    tail.drop (tail.length - 3) | none
  guard (toBack == back && iv == j && iv == inc && a.base == .local dst && a.offset == 32)
  let mid := tail.take (tail.length - 3)
  -- The checks and address arithmetic below must define single-assignment
  -- temporaries. The only loop-carried state is the induction variable.
  guard (!(writes mid).any mutableIds.contains)
  let changed := writes xs
  let invariant := fun (op : Operand) => match op with
    | .imm .. => true
    | .local d => !changed.contains d
  guard (invariant n && !changed.contains p && !(writes mid).contains iv &&
    !(writes mid).contains dst && ![h,rc,len,eq].any (reads tail).contains)
  -- Re-load through the cell after reserve. This gives dependence analysis
  -- the same pointer for payload reads and writes on both incoming edges.
  let mut pre := xs.take 2 ++ cow ++ [.load dst .w64 cell]
  let mut inner := xs.take 2
  let mut handles := [dst]
  let mut lengths : List Nat := []
  let mut offsets : List (Nat × Operand) := []
  let mut pending := none
  for inst in mid do
    if let some (testId, index, bound) := pending then
      let .ite (.local c) [.trap .outOfBounds site] [] := inst | none
      guard (c == testId && lengths.contains bound && (reads tail).count c == 1)
      let trap := Inst.ite (.local c) [.trap .outOfBounds site] []
      if index == iv then
        pre := pre ++ [.bin c .ugt .w64 n (.local bound), trap]
      else
        -- For [off, off+n), test by subtraction, never by wrapping off+n.
        -- Any failure reaches the same bounds trap before observable effects.
        let some off := offsets.lookup index | none
        pre := pre ++ [.bin c .ugt .w64 off (.local bound), trap,
          .bin index .sub .w64 (.local bound) off, .bin c .ugt .w64 n (.local index), trap]
      pending := none
      continue
    match inst with
    | .load d .w64 addr =>
      if let .local base := addr.base then
        if addr.index.isNone && addr.offset == 0 && params.contains base && invariant addr.base then
          handles := d :: handles
          pre := pre ++ [inst]
          continue
        if addr.index.isNone && addr.offset == 8 && handles.contains base then
          lengths := d :: lengths
          pre := pre ++ [inst]
          continue
    | .bin c .uge .w64 (.local idx) (.local b) =>
      pending := some (c, idx, b)
      continue
    | .bin d .add .w64 off (.local k) =>
      if k == iv && invariant off then offsets := (d,off) :: offsets
    | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .prim .. | .load .. => pure ()
    | _ => none
    inner := inner ++ [inst]
  guard pending.isNone
  return pre ++ [.loop back (inner ++ tail.drop (tail.length - 3))]

private partial def uniqueLoops (params mutableIds : List Nat) (xs : List Inst) : List Inst := Id.run do
  let mut prev := none
  let mut result := #[]
  for inst in xs do
    let next := match inst with
      | .block exit ys =>
        let opt := do
          let some iv := prev | none
          let [.loop back zs] := ys | none
          uniqueLoop? params mutableIds iv exit back zs
        Inst.block exit (match opt with | some zs => zs | none => uniqueLoops params mutableIds ys)
      | .loop l ys => .loop l (uniqueLoops params mutableIds ys)
      | .ite c a b => .ite c (uniqueLoops params mutableIds a) (uniqueLoops params mutableIds b)
      | other => other
    result := result.push next
    prev := match inst with
      | .mov i (.imm .w64 0) => some i
      | _ => prev.filter fun d => !(writes [inst]).contains d
  return result.toList

def emitFunc (f : Func) (recursive library : Bool) : Emit String := do
  let alias := if f.aliased.isEmpty then "" else " mayalias"
  -- Inlining reserve propagates mayalias from the cold copy path to the
  -- entire caller, hiding disjoint payload accesses from the vectorizer.
  let noinline := f.noinline || f.cold || f.name == Flow.Heap.reserveFn
  let attrs := (if library && f.export_.isSome then " export" else "") ++ alias ++ (if noinline then " noinline" else "")
  let indirect := f.results.length > 9
  let ps := (if indirect then ["i64"] else []) ++ f.paramTys.map ty
  function (← symbol f.name) ps (if indirect then [] else f.results.map ty) attrs do
    if indirect then
      let p ← valOf "param i64 #0"
      modify fun s => { s with indirect := some p }
    for l in f.locals do
      modify fun s => { s with types := s.types.insert l.id l.ty }
      if l.mutable then
        modify fun s => { s with vars := s.vars.insert l.id s.vars.size, decls := s.decls.push s!"var #{s.vars.size} {ty l.ty}" }
    for (d,i) in f.params.zipIdx do assign d s!"param {← dest d} #{i + (if indirect then 1 else 0)}"
    if recursive then
      if let some (g,limit) := (← get).stack then
        let base ← valOf s!"load i64 {← valOf s!"gaddr i64 #{g}"}"
        let used ← valOf s!"sub i64 {base}, {← slot 8 8}"
        line s!"  trapif #15 {← valOf s!"icmp i1 sgt {used}, {← constOf limit}"}"
    body (if f.aliased.isEmpty then uniqueLoops f.params (f.locals.filter (·.mutable) |>.map (·.id)) f.body else f.body)

def writeText (s : String) : Emit Unit := do
  discard <| call "__rt_write" [← constOf 1, ← data s.toUTF8.data, ← constOf s.utf8ByteSize]

def plus (p : String) (n : Nat) : Emit String := do
  if n == 0 then return p
  valOf s!"add i64 {p}, {← constOf n}"

def load (p : String) (off := 0) (t := "i64") := valOf s!"load {t} #{off} {p}"

open Flow.Interp.Marshal

def scalarType (t : Core.Ty) : Emit String := do
  let some w := scalarW? t | throw s!"expected scalar {t}"
  return if (← get).wide && w.bits < 32 then "i32" else toString w

def printScalar (t : Core.Ty) (v : String) (hi := "") : Emit Unit := do
  let fd ← constOf 1
  if hi != "" then
    invoke (if t matches .sint _ then "__rt_print_i128" else "__rt_print_u128") [fd,v,hi]
    return
  let some w := scalarW? t | throw s!"cannot print {t}"
  match t with
  | .bool => invoke "__rt_print_bool" [fd,v]
  | .uint _ => invoke "__rt_print_u64_raw" [fd, ← cast "zext" (toString w) "i64" v]
  | .sint _ => invoke "__rt_print_i64" [fd, ← cast "sext" (toString w) "i64" v]
  | .float .w32 _ => invoke "__rt_print_f32bits" [fd, ← cast "zext" "i32" "i64" (← canonical .w32 v)]
  | .float .w64 _ => invoke "__rt_print_fbits" [fd,← canonical .w64 v]
  | _ => throw s!"cannot print {t}"

partial def printAt (env : Core.RecordEnv) (t : Core.Ty) (p : String) : Emit Unit := do
  match t with
  | .unit => writeText "()"
  | .array e n => elements e p (← constOf n)
  | .buf e =>
    let h ← load p
    if e == .u8 then invoke "__rt_flow_bytes" [h]
    else
      writeText "Buf"
      elements e (← plus h 32) (← load h 8)
  | .str => invoke "__rt_flow_string" [← load p]
  | .record r =>
    let some d := env.find? r | throw s!"unknown record {r}"
    let name := Core.Value.srcName r
    unless name.startsWith "Tuple$" do writeText name
    fields (d.fields.map (·.ty)) (Core.fieldOffsets env d)
  | .adt n _ =>
    let some d := env.enumDef? t | throw s!"unknown enum {n}"
    if d.variants.any (fun v => v.fields.any (·.boxed)) then
      throw s!"the NatIR call harness cannot render boxed fields of {n}"
    let w := toString (coreW d.tagWidth)
    let tag ← load p 0 w
    let join ← blockId
    for v in d.variants do
      let hit ← blockId
      let miss ← blockId
      let test ← valOf s!"icmp i1 eq {tag}, {← constOf v.discr w}"
      term s!"cbr {test}, b{hit}, b{miss}"
      start hit
      writeText (if n == "Option" || n == "Result" then v.name else Core.Value.srcName n ++ "." ++ v.name)
      unless v.fields.isEmpty do fields (v.fields.map (·.ty)) (Core.variantFieldOffsets env d v)
      term s!"br b{join}"
      start miss
    term "trap #14"
    start join
  | _ =>
    let some w := scalarW? t | throw s!"unsupported result {t}"
    if w == .w128 then printScalar t (← load p) (← load p 8)
    else if w == .w1 then printScalar t (← cast "trunc" "i8" "i1" (← load p 0 "i8"))
    else printScalar t (← load p 0 (toString w))
where
  fields (ts : List Core.Ty) (offs : List Nat) : Emit Unit := do
    writeText "("
    for ((u,o),k) in (ts.zip offs).zipIdx do
      if k > 0 then writeText ", "
      printAt env u (← plus p o)
    writeText ")"
  elements (e : Core.Ty) (ptr len : String) : Emit Unit := do
    let size := Core.Ty.sizeOf env e
    if e.isScalar && size <= 8 then
      let kind := match e with
        | .sint _ => 1 | .bool => 2 | .float .w32 _ => 3 | .float .. => 4 | _ => 0
      invoke "__rt_print_elems" [ptr,len,← constOf size,← constOf kind]
    else
      writeText "["
      let k := (← get).vars.size
      modify fun s => { s with vars := s.vars.insert k k, decls := s.decls.push s!"var #{k} i64" }
      line s!"  vset #{k} {← constOf 0}"
      let head ← blockId
      let step ← blockId
      let sep ← blockId
      let elem ← blockId
      let exit ← blockId
      start head
      let i ← valOf s!"vget i64 #{k}"
      term s!"cbr {← valOf s!"icmp i1 ult {i}, {len}"}, b{step}, b{exit}"
      start step
      term s!"cbr {← valOf s!"icmp i1 eq {i}, {← constOf 0}"}, b{elem}, b{sep}"
      start sep
      writeText ", "
      start elem
      let off ← valOf s!"mul i64 {i}, {← constOf size}"
      printAt env e (← valOf s!"add i64 {ptr}, {off}")
      line s!"  vset #{k} {← plus i 1}"
      term s!"br b{head}"
      start exit
      writeText "]"

/-- Each row starts with the function index, followed by (offset, count) pairs.
Arguments live in a writable image so an &mut invocation can update them in place. -/
def word (n : Nat) : Array UInt8 := (List.range 8).toArray.map fun i => (n >>> (8*i)).toUInt8

def pack (core : Core.Program) (calls : List (String × List String)) (ns : List String) :
    Except String (Array UInt8) := do
  let env := core.recordEnv
  let mut index := #[]
  let mut rows := #[]
  for (fn,args) in calls do
    let some f := core.findFunc? fn | throw s!"unknown function {fn}"
    unless args.length == f.params.length do throw s!"wrong argument count for {fn}"
    let tys := (f.hostSig.map Prod.fst).getD (f.params.map (·.ty))
    index := index ++ word (8*calls.length + rows.size)
    let mut row := word (ns.idxOf fn)
    let mut payload := #[]
    for ((q,u),arg) in (f.params.zip tys).zip args do
      -- Raw boundary fixtures may supply the exact byte image of a plain
      -- enum or record. Never accept fabricated pointers or heap handles.
      let raw := arg.startsWith "raw:"
      if raw && (!f.isExport || !(q.ty matches .adt .. | .record _) || heapAgg env q.ty) then
        throw s!"raw argument requires a plain exported aggregate in {fn}"
      let input := if raw then Core.Ty.array .u8 (Core.Ty.sizeOf env q.ty) else u
      let v ← Driver.parseValue env input (if raw then (arg.drop 4).toString else arg)
      let (t,x,count) := match v with
        | .slice e xs | .buf e xs => (Core.Ty.array e xs.length, Core.Value.array e xs, xs.length)
        | _ => (if raw then input else q.ty,v,0)
      let n := Core.Ty.sizeOf env t
      let bs ← encode env t x (Flow.Interp.zeroBytes n) 0
      row := row ++ word (8+16*args.length+payload.size) ++ word count
      payload := payload ++ bs.data ++ Array.replicate (Core.alignUp (max n 1) 16 - n) 0
    rows := rows ++ row ++ payload
  return index ++ rows

def runCall (core : Core.Program) (m : Flow.Module) (n row : String) : Emit Unit := do
  let some f := core.findFunc? n | throw s!"unknown function {n}"
  let some ff := m.findFunc? n | throw s!"no Flow for {n}"
  let env := core.recordEnv
  let mut args := []
  let mut mutated : List (String × Core.Ty × String × Option String) := []
  if ff.sret then args := [← slot (Core.Ty.sizeOf env f.ret) 16]
  for (q,i) in f.params.zipIdx do
    let p ← valOf s!"add i64 {row}, {← load row (8+16*i)}"
    let len ← load row (16+16*i)
    if let .slice e := q.ty then
      args := args ++ [p,len]
      if q.mode == .refMut then mutated := mutated ++ [(q.name,e,p,some len)]
    else if let .buf e := q.ty then
      let size ← valOf s!"mul i64 {len}, {← constOf (Core.Ty.sizeOf env e)}"
      let h ← call "__rt_flow_alloc" [← plus size 32]
      line s!"  store {← constOf 1}, {h}"
      line s!"  store #8 {len}, {h}"
      line s!"  store #16 {len}, {h}"
      discard <| call "__rt_memcpy" [← plus h 32,p,size]
      if q.mode == .own then args := args ++ [h]
      else
        let cell ← slot 8 8
        line s!"  store {h}, {cell}"
        args := args ++ [cell]
        if q.mode == .refMut then mutated := mutated ++ [(q.name,q.ty,cell,none)]
    else if q.mode == .own && q.ty.isScalar then
      let some w := scalarW? q.ty | throw "expected scalar"
      if w == .w128 then args := args ++ [← load p, ← load p 8]
      else
        let t := if w == .w1 then "i8" else toString w
        let u ← scalarType q.ty
        args := args ++ [← cast (if u == "i1" then "trunc" else "zext") t u (← load p 0 t)]
    else
      args := args ++ [p]
      if q.mode == .refMut then mutated := mutated ++ [(q.name,q.ty,p,none)]
  let vs ← results (← symbol n) args (ff.results.map ty)
  if ff.sret then
    let p :: _ := args | throw s!"missing aggregate result storage for {n}"
    printAt env f.ret p
  else if f.ret.isHeap then
    let cell ← slot 8 8
    let [h] := vs | throw s!"expected one heap handle from {n}"
    line s!"  store {h}, {cell}"
    printAt env (f.hostSig.map (·.2) |>.getD f.ret) cell
  else if f.ret == .unit then writeText "()"
  else
    let tuple := f.ret matches .tuple _
    if tuple then writeText "("
    let mut j := 0
    for (t,i) in f.ret.components.zipIdx do
      if i > 0 then writeText ", "
      let some w := scalarW? t | throw s!"unsupported result {t}"
      let some lo := vs[j]? | throw s!"missing result {j} from {n}"
      if w == .w128 then
        let some hi := vs[j+1]? | throw s!"missing high limb from {n}"
        printScalar t lo hi
        j := j+2
      else
        printScalar t (← cast "trunc" (← scalarType t) (toString w) lo)
        j := j+1
    if tuple then writeText ")"
  for (name,t,p,count) in mutated do
    writeText ("\n" ++ name ++ " = ")
    if let some len := count then printAt.elements env t p len
    else printAt env t p
  invoke "__rt_nl" [← constOf 1]
  term s!"ret {← constOf 0}"

def entry (core : Core.Program) (m : Flow.Module) (calls : Option (List (String × List String))) :
    Emit String := function "main" [] ["i64"] " mayalias" do
  if let some (g,_) := (← get).stack then
    line s!"  store {← slot 8 8}, {← valOf s!"gaddr i64 #{g}"}"
  invoke "__rt_flow_init" [← constOf m.limits.heap]
  if let some cs := calls then
    let ns := (cs.map Prod.fst).eraseDups
    let table ← data (← liftM (pack core cs ns)) true
    let argc ← call "__rt_argc" []
    let arg ← blockId
    let bad ← blockId
    term s!"cbr {← valOf s!"icmp i1 eq {argc}, {← constOf 2}"}, b{arg}, b{bad}"
    start bad
    term s!"ret {← constOf 2}"
    start arg
    let i ← call "__rt_parse_u64" [← call "__rt_argv" [← constOf 1]]
    let ok ← blockId
    term s!"cbr {← valOf s!"icmp i1 ult {i}, {← constOf cs.length}"}, b{ok}, b{bad}"
    start ok
    let pos ← valOf s!"mul i64 {i}, {← constOf 8}"
    let off ← load (← valOf s!"add i64 {table}, {pos}")
    let row ← valOf s!"add i64 {table}, {off}"
    let fn ← load row
    for (n,k) in ns.zipIdx do
      let hit ← blockId
      let miss ← blockId
      term s!"cbr {← valOf s!"icmp i1 eq {fn}, {← constOf k}"}, b{hit}, b{miss}"
      start hit
      runCall core m n row
      start miss
    term "trap #5"
  else
    let some f := core.findFunc? "clever_main" | throw "no main"
    let some ff := m.findFunc? "clever_main" | throw "no Flow main"
    let mut args := []
    for (q,v) in f.params.zip (← liftM (Driver.mainArgs core)) do
      let n := Core.Ty.sizeOf core.recordEnv q.ty
      args := args ++ [← data (Flow.Lower.writeValue core.recordEnv (Array.replicate n 0) 0 v) true]
    let vs ← results (← symbol f.name) args (ff.results.map ty)
    let status ← match vs, ff.results with
      | [x], [t] => cast "zext" (ty t) "i64" x
      | _, _ => constOf 0
    term s!"ret {status}"

def nativeVec (f : Func) : Bool :=
  f.locals.all (fun l => match l.ty with
    | .vec w n => w.bits*n == 128
    | _ => true) && (GpuKernel.flat f.body).all fun
      | .select _ (.vec ..) .. | .prim _ (.scalar (.select (.vec ..))) _
      | .prim _ (.ct (.ctSelect (.vec ..))) _ => false
      | .prim _ (.vec v) _ => match v with
        | .splat .. | .cons .. | .lane .. | .withLane .. | .tbl16 | .lookup 16 16 => true
        | .bin op w _ => [.add,.sub,.and,.or,.xor,.lt,.ltS,.eq].contains op ||
            (op == .mul && (w == .w16 || w == .w32))
        | _ => false
      | _ => true

def prepare (m : Flow.Module) : Except String (Flow.Module × Bool) := do
  let keep := Std.HashSet.ofList ((m.funcs.filter nativeVec).map (·.name))
  -- Vector-valued calls share a calling convention. Scalarize the module
  -- together if a callee or caller with such an edge needs lane expansion.
  let vectorABI := m.funcs.any fun f => (f.paramTys ++ f.results).any (· matches .vec ..)
  let m ← if vectorABI && keep.size != m.funcs.length then Scalarize.run m
          else Scalarize.runSelective m keep.contains
  let wide := m.funcs.any fun f => f.results.contains (.bv .w128) || f.locals.any fun l => l.ty == .bv .w128
  if wide then return (← Legalize.legalizeCuda m, true)
  return ({ m with funcs := m.funcs.map (Legalize.expandPrims · true) }, false)

/-- In a closed call harness, some host calls are provably dead. A parameter
is constant only if every entry row and every internal call agrees on the
same literal. The original function still handles all nonconstant arguments.
Do not assume anything about a thunk's implicit arguments. -/
def foldImports (core : Core.Program) (m : Flow.Module) (cs : List (String × List String)) :
    Except String Flow.Module := do
  let mut fs := #[]
  for f in m.funcs do
    let foreign := (GpuKernel.flat f.body).any fun
      | .call .extern _ n _ => !n.startsWith "clever_io_" && !n.startsWith "ioArg" && !n.startsWith "ioEnv"
      | _ => false
    if !foreign then
      fs := fs.push f
      continue
    let mut known : Option (List (Option Operand)) := none
    for caller in m.funcs do
      for inst in GpuKernel.flat caller.body do
        match inst with
        | .call .direct _ n xs =>
          if n == f.name then
            known := merge known (xs.map fun | x@(.imm ..) => some x | _ => none)
        | .par n .. => if n == f.name then known := some []
        | _ => pure ()
    for (n,args) in cs do
      if n != f.name then continue
      let some cf := core.findFunc? n | throw s!"no function {n}"
      let values ← Driver.parseCall core n args
      let mut row := if f.sret then [none] else []
      for (p,v) in cf.params.zip values do
        if p.ty matches .slice _ then row := row ++ [none,none]
        else if p.mode != .own then row := row ++ [none]
        else
          let literal := match v with
            | .bool b => some (Operand.imm .w1 b.toNat)
            | .uint w x | .sint w x | .float w x => some (.imm (coreW w) x)
            | _ => none
          row := row ++ [literal]
      known := merge known row
    let mut values : Std.HashMap Nat Operand := {}
    for (id,x) in f.params.zip (known.getD []) do
      if let some k := x then values := Std.HashMap.insert values id k
    fs := fs.push (Optimize.foldFunc { values } f).1
  return { m with funcs := fs.toList }
where
  merge (old : Option (List (Option Operand))) (xs : List (Option Operand)) :=
    some (match old with
      | none => xs
      | some ys => (ys.zip xs).map fun (a,b) => if a == b then a else none)

def emit (core : Core.Program) (input : Flow.Module) (calls : Option (List String)) (exe : Bool) :
    Except String String := do
  let cs := calls.map fun lines => lines.filterMap fun s =>
    match (s.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "") with
    | [] => none
    | fn :: args => some (fn, args)
  let hasMain := (core.findFunc? "clever_main").isSome
  if cs.isNone && (exe || hasMain) then Driver.exeMainCheck core
  -- The prelude includes capability methods even in pure programs. Only lower
  -- reachable definitions, including the sequential entry of each par thunk.
  let roots := match cs with
    | some calls => calls.map Prod.fst
    | none => if hasMain then ["clever_main"] else input.exports.map (·.2.name)
  let byName := Std.HashMap.ofList (input.funcs.map fun f => (f.name,f))
  let mut todo := roots
  let mut seen := ({} : Std.HashSet String)
  for _ in [:input.funcs.length+1] do
    if todo.isEmpty then break
    let mut more := []
    for n in todo do
      if seen.contains n then continue
      seen := seen.insert n
      if let some f := byName[n]? then
        for i in GpuKernel.flat f.body do
          match i with
          | .call .direct _ c _ | .par c .. => more := c :: more
          | _ => pure ()
    todo := more
  let live := { input with funcs := input.funcs.filter fun f => seen.contains f.name }
  let live ← if let some rows := cs then foldImports core live rows else pure live
  let (m, wide) ← prepare live
  let code : Emit String := do
    for d in m.datas do
      let i ← global d.bytes false d.align
      modify fun s => { s with segments := s.segments.insert d.name i }
    for (f,k) in m.funcs.zipIdx do
      let n := s!"f{k}_" ++ (f.name.map fun c => if c.isAlphanum && c.toNat < 128 then c else '_')
      let n := if cs.isNone && !hasMain then f.export_.getD n else n
      modify fun s => { s with names := s.names.insert f.name n }
    let recs := CallGraph.recursive m
    unless recs.isEmpty do
      let g ← global (word 0) true
      modify fun s => { s with stack := some (g, m.limits.stack) }
    let mut fs := #[]
    for f in m.funcs do
      try fs := fs.push (← emitFunc f (recs.contains f.name) (cs.isNone && !hasMain))
      catch e => throw s!"NatIR in {f.name}: {e}"
    if cs.isSome || hasMain then fs := fs.push (← entry core m cs)
    return "\n".intercalate ((← get).globals.toList ++ fs.toList)
  return (← code.run { wide }).1

end Clever.Backend.NatIR
