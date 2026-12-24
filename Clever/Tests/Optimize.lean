import Clever.Driver
import Clever.Flow.NoAbort
import Clever.Flow.Checks
import Clever.Flow.Coro

/-! Optimizer safety boundaries and abstract arithmetic checks.
Run: `lake env lean --run Clever/Tests/Optimize.lean`.
The source-level regression corpus is tests/cases/optimizer.{clv,expect}.
-/
open Clever.Flow

private def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def same (a b : Except String (Interp.Outcome × ByteArray)) : Bool :=
  match a, b with
  | .ok (x, m), .ok (y, n) => x == y && m.data == n.data
  | .error x, .error y => x == y
  | _, _ => false

private def hasAlloca (f : Func) : Bool := f.body.any fun
  | .alloca .. => true
  | _ => false

private def buffer (body : List Inst) : Func := {
  name := "buffer", params := [], results := [.bv .w64]
  locals := [⟨0, "buf", .ptr, false, none⟩, ⟨1, "value", .bv .w64, false, none⟩,
    ⟨2, "byte", .bv .w8, false, none⟩, ⟨3, "index", .bv .w64, false, none⟩]
  body := .alloca 0 16 8 :: body }

private def memoryTests : IO Unit := do
  let a : Addr := { base := .local 0 }
  let plain := buffer [.store .w64 a (.imm .w64 42), .load 1 .w64 a, .ret [.local 1]]
  let promoted := Optimize.promote plain
  check (!hasAlloca promoted) "fixed buffer was not promoted"
  let raw : Module := { funcs := [plain] }
  let opt : Module := { funcs := [promoted] }
  check (same (Interp.callFunc raw "buffer" [] ByteArray.empty)
    (Interp.callFunc opt "buffer" [] ByteArray.empty)) "promotion changed memory semantics"
  let zero := buffer [.load 1 .w64 a, .ret [.local 1]]
  check (same (Interp.callFunc { funcs := [Optimize.promote zero] } "buffer" [] ByteArray.empty)
    (.ok (.returned [.bv .w64 0], ByteArray.empty))) "zero initialization was lost"
  let mixed := buffer [.store .w64 a (.imm .w64 42), .load 2 .w8 a, .ret [.imm .w64 0]]
  check (hasAlloca (Optimize.promote mixed)) "mixed-width overlap was promoted"
  let partialOverlap := buffer [.store .w64 a (.imm .w64 42),
    .load 2 .w8 { a with offset := 1 }, .ret [.imm .w64 0]]
  check (hasAlloca (Optimize.promote partialOverlap)) "partial overlap was promoted"
  let escape := buffer [.call .extern [] "observe" [.local 0], .ret [.imm .w64 0]]
  check (hasAlloca (Optimize.promote escape)) "escaping pointer was promoted"
  let dynamic := buffer [.mov 3 (.imm .w64 0),
    .load 1 .w64 { a with index := some (.local 3), scale := 8 }, .ret [.local 1]]
  check (hasAlloca (Optimize.promote dynamic)) "dynamic offset was promoted"
  let tooLarge := { plain with body := .alloca 0 512 8 :: plain.body.tail }
  check (hasAlloca (Optimize.promote tooLarge)) "promotion exceeded its size budget"

private def shLocals : List Local :=
  [⟨0, "rec", .ptr, false, none⟩, ⟨1, "a", .bv .w64, false, none⟩, ⟨2, "b", .bv .w64, false, none⟩, ⟨3, "p", .ptr, false, none⟩,
   ⟨4, "s", .bv .w64, true, none⟩, ⟨5, "arg", .ptr, false, none⟩, ⟨6, "x", .bv .w64, true, none⟩]

/-- `h(p)`: `p[8] += 5` through its parameter; it keeps nothing. -/
private def shH : Func := {
  name := "h", params := [5], results := [], locals := shLocals
  body := [.load 6 .w64 { base := .local 5, offset := 8 }, .bin 6 .add .w64 (.local 6) (.imm .w64 5),
           .store .w64 { base := .local 5, offset := 8 } (.local 6), .ret []] }

/-- `keep(p, cell)`: stores `p` into the cell it is given, so it keeps parameter 0. -/
private def shKeep : Func := {
  name := "keep", params := [5, 3], results := [], locals := shLocals
  body := [.store .w64 { base := .local 3 } (.local 5), .ret []] }

/-- `rd(p)`: reads `p[8]`; it neither keeps nor writes its parameter. -/
private def shRd : Func := {
  name := "rd", params := [5], results := [.bv .w64], locals := shLocals
  body := [.load 6 .w64 { base := .local 5, offset := 8 }, .ret [.local 6]] }

/-- A record with a handle at 0, a word at 8 that the function stores to and a word at 16
that it only loads, lent to `h`. -/
private def shHandle : Func := {
  name := "f", params := [], results := [.bv .w64], locals := shLocals
  body := [.alloca 0 24 8, .load 3 .w64 { base := .local 0 }, .store .w64 { base := .local 0, offset := 8 } (.imm .w64 1),
           .call .direct [] "h" [.local 0], .load 1 .w64 { base := .local 0, offset := 8 },
           .load 2 .w64 { base := .local 0, offset := 16 }, .ret [.local 1]] }

/-- `shadowCert` (SPEC-v3 §2.13, "Field shadows"): which stack buffers get shadows, and that
the rewritten function computes what the original does. -/
private def shadowTests : IO Unit := do
  let ls := shLocals
  let h := shH
  let keep := shKeep
  let a (off : Nat) : Addr := { base := .local 0, offset := off }
  let mk (body : List Inst) : Func :=
    { name := "f", params := [], results := [.bv .w64], locals := ls, body := .alloca 0 16 8 :: body }
  let m (f : Func) : Module := { funcs := [f, h, keep] }
  let shadows (f : Func) : Nat := (Optimize.shadowCert (Optimize.paramSets (m f)) f).2.1.length
  let agree (f : Func) (what : String) : IO Unit := do
    let g := (Optimize.shadowCert (Optimize.paramSets (m f)) f).1
    let r := Interp.callFunc (m f) "f" [] ByteArray.empty
    check (r.toOption.isSome) s!"the reference run failed: {what}: {repr (r.map (·.1))}"
    check (same r (Interp.callFunc (m g) "f" [] ByteArray.empty))
      s!"field shadows changed the result: {what}"
  -- read, call, read: the second read is the callee's value
  let lent := mk [.store .w64 (a 8) (.imm .w64 7), .load 1 .w64 (a 8), .call .direct [] "h" [.local 0],
    .load 2 .w64 (a 8), .bin 4 .add .w64 (.local 1) (.local 2), .ret [.local 4]]
  check (shadows lent == 1) "a record lent to a call got no shadow"
  agree lent "a call given the record"
  match Interp.callFunc (m lent) "f" [] ByteArray.empty with
  | .ok (.returned [.bv _ 19], _) => pure ()
  | r => throw (IO.userError s!"the reference result of the lent record is not 7 + (7 + 5): {repr (r.map (·.1))}")
  -- a store through a derived pointer, at a fixed and at an unknown offset
  let alias := mk [.store .w64 (a 8) (.imm .w64 7), .addr 3 (a 8), .store .w64 { base := .local 3 } (.imm .w64 9),
    .load 1 .w64 (a 8), .mov 4 (.imm .w64 1),
    .store .w64 { base := .local 0, index := some (.local 4), scale := 8 } (.imm .w64 11),
    .load 2 .w64 (a 8), .call .direct [] "h" [.local 0], .bin 4 .add .w64 (.local 1) (.local 2), .ret [.local 4]]
  check (shadows alias == 1) "a record written through a derived pointer got no shadow"
  agree alias "stores through other pointers into the record"
  -- the address is kept: stored, passed to a keeping callee, to an extern, to a `par`
  let stored := mk [.store .w64 (a 0) (.local 0), .load 1 .w64 (a 8), .ret [.local 1]]
  check (shadows stored == 0) "a record whose address is stored got a shadow"
  let kept := mk [.addr 3 (a 0), .call .direct [] "keep" [.local 3, .local 0], .load 1 .w64 (a 8), .ret [.local 1]]
  check (shadows kept == 0) "a record lent to a callee that keeps it got a shadow"
  let ext := mk [.call .extern [] "host" [.local 0], .load 1 .w64 (a 8), .ret [.local 1]]
  check (shadows ext == 0) "a record passed to an extern got a shadow"
  let toPar := mk [Inst.par "thunk" (Operand.local 0) (.imm .w64 2), .load 1 .w64 (a 8), .ret [.local 1]]
  check (shadows toPar == 0) "a record passed to a par got a shadow"
  let unknown := mk [.call .direct [] "nowhere" [.local 0], .load 1 .w64 (a 8), .ret [.local 1]]
  check (shadows unknown == 0) "a record passed to a function outside the module got a shadow"
  -- a callee that only reads the record leaves the shadow valid: no reload after the call
  let rd := shRd
  let readOnly := mk [.store .w64 (a 8) (.imm .w64 7), .call .direct [1] "rd" [.local 0],
    .load 2 .w64 (a 8), .bin 4 .add .w64 (.local 1) (.local 2), .ret [.local 4]]
  let mr : Module := { funcs := [readOnly, h, keep, rd] }
  let (ro, roCert, _) := Optimize.shadowCert (Optimize.paramSets mr) readOnly
  check (roCert.length == 1) "a record lent to a reader got no shadow"
  let loads := (Optimize.allInsts ro.body #[]).foldl (fun n i => match i with | .load .. => n + 1 | _ => n) 0
  check (loads == 0) s!"a call that only reads the record made its shadow stale ({loads} loads left)"
  check (same (Interp.callFunc mr "f" [] ByteArray.empty)
    (Interp.callFunc { mr with funcs := [ro, h, keep, rd] } "f" [] ByteArray.empty)) "a reader changed the result"
  -- a handle (a pointer cell) stays in memory
  let handle := shHandle
  -- (and so does a word the function never stores to: offset 16)
  check ((Optimize.shadowCert (Optimize.paramSets (m handle)) handle).2.1.map (·.2.2.1) == [8])
    "only the word the function stores to gets a shadow, not the handle or the word it only loads"
  -- a load outside the buffer gets no shadow
  let outside := mk [.load 1 .w64 (a 12), .call .direct [] "h" [.local 0], .ret [.local 1]]
  check (shadows outside == 0) "a load reaching outside the buffer got a shadow"

private def samples (r : Optimize.Range) : List Nat :=
  [r.lo, r.lo + (r.hi - r.lo) / 2, r.hi].eraseDups

private def intervalTests : IO Unit := do
  let mut tested := 0
  for w in [W.w1, .w8, .w16, .w32, .w64, .w128] do
    let ranges : List Optimize.Range :=
      [⟨0, 0⟩, ⟨1, 1⟩, ⟨0, w.mask⟩, ⟨1, w.mask⟩,
       ⟨0, w.mask / 2⟩, ⟨w.mask / 2, w.mask⟩, ⟨w.mask - 1, w.mask⟩,
       ⟨0, min 31 w.mask⟩, ⟨w.mask, w.mask⟩]
    for op in [BinOp.add, .sub, .mul, .mulhiU, .and, .lshr, .shl,
        .udiv, .urem, .ult, .ule, .ugt, .uge, .eq, .ne] do
      if !op.validAt w then continue
      for a in ranges do
        for b in ranges do
          let r := Optimize.resultRange op w a b
          for x in samples a do
            for y in samples b do
              let v := Interp.binNat op w x y
              check (r.lo ≤ v && v ≤ r.hi)
                s!"unsound interval: {w} {op.mnemonic} {repr a} {repr b}: {x}, {y} -> {v}, range {repr r}"
              tested := tested + 1
  IO.println s!"interval samples: {tested} passed"

private def pipelineTests : IO Unit := do
  let src := "export fun f(x: U64): U64 { var a = [0u64; 4]\nfor (i in 0u32 until 4u32) { a[i] = x + i.toU64() }\na[0] + a[3] }"
  let .ok core := Clever.Driver.frontend src | throw (IO.userError "frontend failed")
  let .ok raw := Lower.lowerProgram core | throw (IO.userError "raw lowering failed")
  let .ok expanded := Lower.lowerProgram core true | throw (IO.userError "unrolling failed")
  let .ok opt := Optimize.optimize expanded | throw (IO.userError "optimization failed")
  check (!hasAlloca opt.funcs.head!) "pipeline did not expose fixed elements"
  for x in [0, 1, 99, 2^64 - 4, 2^64 - 3, 2^64 - 1] do
    let a := Interp.callFunc raw "f" [.bv .w64 x] ByteArray.empty
    let b := Interp.callFunc opt "f" [.bv .w64 x] ByteArray.empty
    check (same a b) s!"raw/optimized Flow disagreement for {x}"
  let .ok c := Clever.Driver.compileC src false | throw (IO.userError "--no-opt failed")
  check (c.contains 'f') "baseline C missing"

private partial def ites (xs : List Inst) : List (List Inst × List Inst) := xs.flatMap fun
  | .ite _ t e => (t, e) :: (ites t ++ ites e)
  | .block _ b | .loop _ b => ites b
  | _ => []

private partial def hasCall (xs : List Inst) : Bool := xs.any fun
  | .call .. => true
  | .block _ b | .loop _ b => hasCall b
  | .ite _ t e => hasCall t || hasCall e
  | _ => false

/-- The wasm-only steps (scalar flattening, bool selects, if-conversion) on unlegalized Flow,
compared with the unoptimized module in the interpreter. -/
private def wasmStepTests : IO Unit := do
  let src := "const K: U64 = 0xFFFF_FFFF\n" ++
    "fun inc(x: U64): U64 = x + 1\n" ++
    "fun twice(x: U64): U64 = inc(inc(x))\n" ++
    "export fun arm(a: U64, b: U64): U64 { val s = a +% b\n" ++
    "  if (s < a) { inc(s) + K } else { (s < b).toU64() *% K } }\n" ++
    "export fun chain(x: U64): U64 = twice(x) *% 3\n" ++
    "export fun divs(x: U64, y: U64): U64 = if (y != 0u64) { x / y } else { 7u64 }\n" ++
    -- `t` lives only in the outer then-arm: if-conversion must not `select` its old value
    -- on the else path, where it was never written (audit finding: read of uninitialized local)
    "export fun armLocal(c: U64, x: U64): U64 { var y = x\n" ++
    "  if (c < 5u64) {\n    var t = x\n    if (x < 3u64) { t = t +% 1u64 }\n    y = t\n  }\n  y }"
  let .ok core := Clever.Driver.frontend src | throw (IO.userError "frontend failed")
  let .ok raw := Lower.lowerProgram core | throw (IO.userError "raw lowering failed")
  let .ok opt := Optimize.optimize raw true | throw (IO.userError "wasm optimization failed")
  let some arm := opt.findFunc? "arm" | throw (IO.userError "arm missing")
  check (!hasCall arm.body) "scalar helpers were not flattened"
  check ((opt.findFunc? "chain").any fun f => !hasCall f.body) "nested helpers were not flattened"
  check ((ites arm.body).all fun (t, e) => (t matches [.trap ..]) && e.isEmpty)
    "if-conversion left a branch that is not a trap guard"
  let some divs := opt.findFunc? "divs" | throw (IO.userError "divs missing")
  check ((ites divs.body).any fun (t, _) => !(t matches [.trap ..]))
    "a division arm was speculated"
  let some armLocal := opt.findFunc? "armLocal" | throw (IO.userError "armLocal missing")
  check (ites armLocal.body).isEmpty "the arm-local slot stopped if-conversion"
  let edge := [0, 1, 2, 2^32, 2^63, 2^64 - 2^32, 2^64 - 2, 2^64 - 1]
  for f in ["arm", "divs", "chain", "armLocal"] do
    for x in edge do
      for y in edge do
        let args := if f == "chain" then [Interp.Val.bv .w64 x] else [.bv .w64 x, .bv .w64 y]
        check (same (Interp.callFunc raw f args ByteArray.empty)
          (Interp.callFunc opt f args ByteArray.empty)) s!"wasm steps changed {f} {x} {y}"
  let .ok copt := Optimize.optimize raw | throw (IO.userError "C optimization failed")
  check ((copt.findFunc? "arm").any fun f => !(ites f.body).isEmpty && hasCall f.body)
    "the wasm-only steps ran without the wasm flag"
  IO.println "wasm optimizer steps: ok"

/-- The interval of a loop counter is refined from the loop test, also when the bound only
becomes a constant after inlining, and the refinement dies when the counter is written. -/
private def loopBoundTests : IO Unit := do
  let src :=
    "inline fun sumTo(a: &Array<U32, 8>, n: U32): U32 {\n" ++
    "  var t = 0u32\n" ++
    "  for (i in 0u32 until n) { t = t +% a[i] }\n" ++
    "  t\n" ++
    "}\n" ++
    "export fun sum6(a: &Array<U32, 8>): U32 = sumTo(a, 6)\n" ++
    "export fun sum9(a: &Array<U32, 8>): U32 = sumTo(a, 9)\n" ++
    "export fun skip(a: &Array<U32, 8>): U32 {\n" ++
    "  var t = 0u32\n" ++
    "  var j = 0u32\n" ++
    "  for (i in 0u32 until 4) {\n" ++
    "    if (j < 8) { j = j + 5; t = t +% a[j] }\n" ++
    "  }\n" ++
    "  t\n" ++
    "}\n"
  let .ok core := Clever.Driver.frontend src | throw (IO.userError "frontend failed")
  let .ok raw := Lower.lowerProgram core | throw (IO.userError "raw lowering failed")
  let .ok built := Clever.Driver.buildFlow core .c | throw (IO.userError "C pipeline failed")
  let traps (name : String) : Nat :=
    ((built.module.findFunc? name).map fun f => (Optimize.trapSites f.body).length).getD 999
  check (traps "sum6" == 0) s!"sum6: the inlined loop keeps {traps "sum6"} trap sites"
  check (traps "sum9" ≥ 1) "sum9: the bounds check of a[8] was removed"
  check (traps "skip" ≥ 1) "skip: a check on a counter written after its test was removed"
  let arr (xs : List Nat) : ByteArray :=
    xs.foldl (fun b x => (List.range 4).foldl (fun b k => b.push (UInt8.ofNat (x >>> (8 * k)))) b)
      ByteArray.empty
  let mem := arr [1, 2, 3, 4, 5, 6, 7, 8]
  for f in ["sum6", "sum9", "skip"] do
    check (same (Interp.callFunc raw f [.ptr 0] mem)
      (Interp.callFunc built.module f [.ptr 0] mem)) s!"loop-bound refinement changed {f}"
  IO.println "loop counter intervals: ok"

private partial def loopCount (xs : List Inst) : Nat := xs.foldl (fun n i => n + match i with
  | .loop _ b => 1 + loopCount b
  | .block _ b => loopCount b
  | .ite _ t e => loopCount t + loopCount e
  | _ => 0) 0

/-- An `inline fun` with loops, called with constant flags from small functions (SPEC-v1 §4.7):
the unspecialised one is not called, whoever calls those functions, and what is called has only
the loop its flags select. -/
private def kernelTests : IO Unit := do
  let src :=
    "inline fun kernel(h: &Slice<U8>, c: U8, fold: Bool, count: Bool): U64 {\n" ++
    "  var n = 0u64\n" ++
    "  if (fold) { for (i in 0u64 until h.len) { if ((h[i] | 32u8) == c) { if (!count) { return i }; n = n +% 1u64 } } }\n" ++
    "  else { for (i in 0u64 until h.len) { if (h[i] == c) { if (!count) { return i }; n = n +% 1u64 } } }\n" ++
    "  n\n" ++
    "}\n" ++
    "inline fun viaInline(h: &Slice<U8>, c: U8): U64 = kernel(h, c, true, false)\n" ++
    "fun countPlain(h: &Slice<U8>, c: U8): U64 = kernel(h, c, false, true)\n" ++
    "fun findFold(h: &Slice<U8>, c: U8): U64 = viaInline(h, c)\n" ++
    "export fun both(h: &Slice<U8>, c: U8): U64 = countPlain(h, c) +% findFold(h, c)\n"
  let .ok core := Clever.Driver.frontend src | throw (IO.userError "frontend failed")
  let .ok raw := Lower.lowerProgram core | throw (IO.userError "raw lowering failed")
  let .ok built := Clever.Driver.buildFlow core .c | throw (IO.userError "C pipeline failed")
  for f in built.module.funcs do
    check (!(Optimize.directCallees f.body).contains "kernel")
      s!"{f.name} calls a kernel that was to be specialised"
  let loops (n : String) := ((built.module.findFunc? n).map (loopCount ·.body)).getD 99
  let rawLoops := ((raw.findFunc? "kernel").map (loopCount ·.body)).getD 0
  check (rawLoops == 2) s!"the kernel has {rawLoops} loops"
  check (loops "findFold" == 1) s!"findFold has {loops "findFold"} loops"
  let mem := ByteArray.mk #[97, 65, 98, 97]
  for c in [65, 97, 98, 99] do
    check (same (Interp.callFunc raw "both" [.ptr 0, .bv .w64 4, .bv .w8 c] mem)
      (Interp.callFunc built.module "both" [.ptr 0, .bv .w64 4, .bv .w8 c] mem)) s!"both({c})"
  for f in built.module.funcs do
    if f.name != "kernel" then check (loopCount f.body ≤ 1) s!"{f.name} has {loopCount f.body} loops"
  -- the facts of a caller reach the checks of a small function that calls a kernel
  let src := src ++
    "fun at(h: &Slice<U8>, i: U64): U64 { val q = kernel(h, 97u8, false, true)\n q +% h[i].toU64() }\n" ++
    "fun atHalf(h: &Slice<U8>, i: U64): U64 = at(h, i >> 1)\n" ++
    "export fun guarded(h: &Slice<U8>, i: U64): U64 = if (i < h.len) { at(h, i) +% atHalf(h, i) } else { 0u64 }\n"
  let .ok core := Clever.Driver.frontend src | throw (IO.userError "frontend failed")
  let build (opts : Optimize.Options) : IO Module := do
    let .ok built := Clever.Driver.buildFlow core .c (opts := opts) | throw (IO.userError "C pipeline failed")
    pure built.module
  let sites (m : Module) : Nat := ((m.findFunc? "guarded").map fun f => (Optimize.trapSites f.body).length).getD 99
  let m ← build { tvStrict := true }
  check (sites m == 0) s!"guarded has {sites m} checks"
  let guarded ← match m.findFunc? "guarded" with
    | some f => pure f
    | none => throw (IO.userError "no guarded")
  let calls := Optimize.directCallees guarded.body
  -- `at` is copied, and its copies share one kernel, whatever their number
  check (calls.length == 2 && calls.eraseDups.length == 1 && calls.all (·.startsWith "kernel$with$"))
    s!"guarded calls {calls}"
  -- `--opt-off inline` turns this copying off with the rest of the heuristic inliner
  let off ← build { off := ["inline"] }
  check (((off.findFunc? "guarded").map (Optimize.directCallees ·.body)).getD [] == ["at", "atHalf"])
    "--opt-off inline copies a caller of a kernel"
  IO.println "inline kernels with constant flags: ok"

/-- The bytes of the stack buffers of `f`. -/
private def stackBytes (f : Func) : Nat := (Optimize.allInsts f.body #[]).foldl (fun n i => match i with
  | .alloca _ k _ => n + k
  | _ => n) 0

/-- What is copied for a kernel, and how the stack buffers of inlined bodies share memory
(`Flow/StackSlots.lean`, SPEC-v3 §2.5). -/
private def stackSlotTests : IO Unit := do
  let kernel := "inline fun kern(h: &Slice<U8>, c: U8, m: Bool): U64 {\n" ++
    "  var n = 0u64\n  var t: Array<U8, 8192> = [0u8; 8192]\n" ++
    "  for (i in 0u64 until h.len) {\n    t[i & 8191u64] = t[(i *% 7u64) & 8191u64] +% h[i]\n" ++
    "    if (h[i] == c) { if (m) { n = n *% 3u64 +% i } else { n = n ^ i } }\n  }\n" ++
    "  n +% t[n & 8191u64].toU64()\n}\n"
  let lines (n : Nat) (call : Nat → String) : String :=
    String.join ((List.range n).map fun k => s!"  r = r *% 3u64 +% {call k}\n")
  let mem := ByteArray.mk #[97, 65, 98, 97, 97, 1, 2, 200]
  let build (src : String) (t : Target := .c) : IO (Module × Module) := do
    let .ok core := Clever.Driver.frontend src | throw (IO.userError "frontend failed")
    let .ok raw := Lower.lowerProgram core | throw (IO.userError "raw lowering failed")
    let .ok built := Clever.Driver.buildFlow core t (opts := { tvStrict := true })
      | throw (IO.userError "pipeline failed")
    for n in [0, 5, 8] do
      check (same (Interp.callFunc raw "f" [.ptr 0, .bv .w64 n] mem)
        (Interp.callFunc built.module "f" [.ptr 0, .bv .w64 n] mem)) s!"f({n}) changed"
    pure (raw, built.module)
  let func (m : Module) (n : String) : IO Func := match m.findFunc? n with
    | some f => pure f
    | none => throw (IO.userError s!"no {n}")
  let head := "export fun f(h: &Slice<U8>): U64 {\n  var r = 0u64\n"
  for t in [Target.c, .wasm] do
    -- copies of a small caller of a kernel: no buffer moves into `f`, and the kernel is there once
    let (_, m) ← build (kernel ++ "fun at(h: &Slice<U8>, i: U64): U64 = kern(h, 97u8, true) +% i\n" ++
      head ++ lines 40 (fun k => s!"at(h, {k}u64)") ++ "  r\n}\n") t
    check (stackBytes (← func m "f") == 0) s!"f has {stackBytes (← func m "f")} bytes of buffers"
    let ks := m.funcs.filter fun f => (f.name.startsWith "kern$with$")
    check (ks.length == 1) s!"{ks.length} specialised kernels"
    -- direct calls of an `inline fun`, one after another, in a loop, in arms, one inside another
    let (raw, m) ← build (kernel ++
      "inline fun two(h: &Slice<U8>, c: U8): U64 {\n  var t: Array<U8, 4096> = [1u8; 4096]\n" ++
      "  t[h.len & 4095u64] = c\n  val k = kern(h, 98u8, true)\n  kern(h, c, false) +% t[k & 4095u64].toU64()\n}\n" ++
      head ++ lines 20 (fun k => s!"kern(h, {90 + k}u8, true)") ++
      "  for (i in 0u64 until 3u64) { r = r *% 5u64 +% kern(h, i.truncU8(), false) +% two(h, 1u8) }\n" ++
      "  if (h.len > 5u64) { r = r +% two(h, 97u8) } else { r = r ^ two(h, 65u8) }\n  r\n}\n") t
    check (stackBytes (← func raw "f") == 0) "the raw f has buffers"
    check (stackBytes (← func m "f") == 8192 + 4096) s!"f has {stackBytes (← func m "f")} bytes of buffers"
  -- a buffer read after the call that follows it keeps its memory, and so does one that carries
  -- a value round a loop
  let (_, m) ← build ("inline fun fill(h: &Slice<U8>, c: U8): U64 {\n  var t: Array<U8, 8192> = [c; 8192]\n" ++
    "  for (i in 0u64 until h.len) { t[i] = h[i] }\n  t[h.len].toU64() +% t[1].toU64()\n}\n" ++
    "export fun f(h: &Slice<U8>): U64 {\n  if (h.len > 9u64) { return 0u64 }\n" ++
    "  var a: Array<U8, 8192> = [3u8; 8192]\n  a[h.len] = 9u8\n  var r = fill(h, 7u8)\n" ++
    "  for (i in 0u64 until 4u64) { a[i] = a[i +% 1u64] +% 1u8\n    r = r *% 3u64 +% fill(h, a[i]) }\n" ++
    "  r +% a[h.len].toU64() +% a[2].toU64()\n}\n")
  check (stackBytes (← func m "f") == 2 * 8192) s!"f has {stackBytes (← func m "f")} bytes of buffers"
  IO.println "stack buffers of inlined bodies: ok"

/-- The expansion cost model (`Flow/ExpandCost.lean`) and the `@unroll` / `@rolled` hints
(SPEC-v2 §7.2): which loops Lower expands. A loop left in the lowered function shows as a
`loop` instruction. -/
private def expandTests : IO Unit := do
  -- the rules on their own
  let d := ExpandCost.decide
  check (d none 16 6 .strong 12000) "a small body indexing an array is expanded"
  check (d none 10 40 .none 12000) "a tiny body is expanded"
  check (!d none 10 192 .none 12000) "a large body that gains no constant stays rolled"
  check (!d none 10 680 .weak 12000) "a large body with only offsets stays rolled"
  check (d none 10 603 .strong 12000) "a large body indexing a table is expanded"
  check (!d none 10 603 .strong 5000) "the copies must fit the budget"
  check (!d none 17 4 .strong 12000) "more than 16 iterations stay rolled"
  check (!d (some .rolled) 4 4 .strong 12000) "@rolled keeps the loop"
  check (d (some .unroll) 64 900 .none 0) "@unroll expands up to 64 iterations"
  check (!d (some .unroll) 65 1 .none 12000) "@unroll stops at 64 iterations"
  -- gains, through `val`s computed from the variable
  let src :=
    "const T: Array<U64, 8> = [1, 2, 3, 4, 5, 6, 7, 8]\n" ++
    "inline fun big(a: U64, b: U64): U64 = ((a *% b) ^ (a >> 7)) +% ((b *% 3u64) ^ (a << 5)) +% ((a ^ b) *% 0x9e3779b97f4a7c15u64) +% ((a +% b) >> 11)\n" ++
    "inline fun big4(a: U64, b: U64): U64 = big(big(a, b), big(b, a)) ^ big(big(b, b), big(a, a))\n" ++
    "export fun tableRounds(x: U64): U64 {\n" ++
    "  var s = x\n" ++
    "  for (r in 0u64 until 8) { val k = 8u64 - 1u64 - r; s = big4(s, T[k]) }\n" ++
    "  s\n" ++
    "}\n" ++
    "export fun plainRounds(x: U64): U64 {\n" ++
    "  var s = x\n" ++
    "  for (r in 0u64 until 8) { s = big4(s, s >> 1) }\n" ++
    "  s\n" ++
    "}\n" ++
    "export fun forced(x: U64): U64 {\n" ++
    "  var s = x\n" ++
    "  @unroll for (r in 0u64 until 8) { s = big4(s, s >> 1) }\n" ++
    "  s\n" ++
    "}\n" ++
    "export fun small(a: &Array<U64, 8>): U64 {\n" ++
    "  var s = 0u64\n" ++
    "  for (i in 0u64 until 8) { s = s +% a[i] }\n" ++
    "  s\n" ++
    "}\n" ++
    "export fun kept(a: &Array<U64, 8>): U64 {\n" ++
    "  var s = 0u64\n" ++
    "  @rolled for (i in 0u64 until 8) { s = s +% a[i] }\n" ++
    "  s\n" ++
    "}\n" ++
    "fun mixNonInline(a: U64, r: U64): U64 = big4(a, r)\n" ++
    "export fun nonInlineRounds(x: U64): U64 {\n" ++
    "  var s = x\n" ++
    "  for (r in 0u64 until 8) { s = big4(s, mixNonInline(s, r)) }\n" ++
    "  s\n" ++
    "}\n"
  let .ok core := Clever.Driver.frontend src | throw (IO.userError "frontend failed")
  check (core.loopHints.length == 2) s!"the two hints reach Core ({core.loopHints.length})"
  let .ok (m, _) := Lower.lowerProgramWith core true | throw (IO.userError "lowering failed")
  let rolled (name : String) : Bool :=
    ((m.findFunc? name).map fun f => decide (loopCount f.body > 0)).getD false
  check (!rolled "tableRounds") "a round loop indexing a const table is expanded"
  check (rolled "plainRounds") "a large round body that gains no constant stays rolled"
  check (rolled "nonInlineRounds") "passing a loop variable to a non-inline call must not force unrolling"
  check (!rolled "forced") "@unroll expands the large body"
  check (!rolled "small") "a small body indexing an array is expanded"
  check (rolled "kept") "@rolled keeps the small loop"
  -- the hints change no result: the expanded and the rolled builds agree with the
  -- unexpanded lowering on every export
  let .ok raw := Lower.lowerProgram core | throw (IO.userError "raw lowering failed")
  let .ok built := Clever.Driver.buildFlow core .c | throw (IO.userError "C pipeline failed")
  for (f, x) in [("tableRounds", 5), ("plainRounds", 5), ("forced", 5),
                 ("tableRounds", 0xffffffffffffffff), ("forced", 0x1234)] do
    check (same (Interp.callFunc raw f [.bv .w64 x] ByteArray.empty)
      (Interp.callFunc built.module f [.bv .w64 x] ByteArray.empty)) s!"expansion changed {f}"
  IO.println "loop expansion cost model and hints: ok"

private def noAbortAndChecksTests : IO Unit := do
  -- 1. `@noabort` calling a `par for` whose body traps MUST fail; a wrapping `par for` succeeds
  let parSrc :=
    "@noabort\n" ++
    "export fun badPar(a: &mut Slice<U64>) {\n" ++
    "  par for (i, o in a.chunksExact(1)) { o[0] = o[0] + 1u64 }\n" ++
    "}\n" ++
    "@noabort\n" ++
    "export fun goodPar(a: &mut Slice<U64>) {\n" ++
    "  par for (i, o in a.chunksExact(1)) { o[0] = o[0] +% 1u64 }\n" ++
    "}\n"
  let .ok corePar := Clever.Driver.frontend parSrc | throw (IO.userError "noabort par frontend failed")
  let .ok builtPar := Clever.Driver.buildFlow corePar .c | throw (IO.userError "noabort par build failed")
  let (linesPar, okPar) := NoAbort.report corePar builtPar.module
  check (!okPar) s!"@noabort accepted a trapping par for: {linesPar}"
  check (linesPar.any fun l => (l.splitOn "badPar: FAILED").length > 1)
    s!"expected badPar to fail noabort: {linesPar}"
  check (linesPar.any fun l => (l.splitOn "goodPar: noabort").length > 1)
    s!"expected goodPar to pass noabort: {linesPar}"
  -- 2. `NoAbort.reach` handles `.par`, `.trap .outOfMemory`, and `.trap .boundary`
  let mNA : Module := {
    funcs := [
      { name := "oom", params := [], results := [], locals := [], body := [.trap .outOfMemory 0] },
      { name := "bnd", params := [], results := [], locals := [], body := [.trap .boundary 1] }
    ]
    sites := #[{ reason := .outOfMemory }, { reason := .boundary }]
  }
  let rOom := NoAbort.reach mNA ["oom"]
  check (rOom.sites.isEmpty && rOom.allocates) "NoAbort.reach missed .trap .outOfMemory allocates flag"
  let rBnd := NoAbort.reach mNA ["bnd"]
  check (rBnd.sites.isEmpty && rBnd.checkPoints == 1) "NoAbort.reach missed .trap .boundary checkPoints count"
  -- 3. `Checks.report` backward slice includes `.sext`, `.load`, and `.prim`
  let fSlice : Func := {
    name := "slice", params := [0], results := [],
    locals := [⟨0, "p", .ptr, false, none⟩, ⟨1, "x", .bv .w32, false, none⟩, ⟨2, "s", .bv .w64, false, none⟩,
               ⟨3, "c", .bv .w64, false, none⟩, ⟨4, "g", .bv .w1, false, none⟩],
    body := [
      .load 1 .w32 { base := .local 0 },
      .sext 2 .w32 .w64 (.local 1),
      .prim [3] (.scalar default) [.local 2],
      .bin 4 .eq .w64 (.local 3) (.imm .w64 0),
      .ite (.local 4) [.trap .overflow 0] []
    ]
  }
  let rows := Checks.report { funcs := [fSlice], sites := #[{ reason := .overflow }] } {}
  check (rows.length == 1 && rows[0]!.cost == 5)
    s!"Checks.report backward slice expected cost 5 (guard + bin + prim + sext + load), got {repr rows}"
  -- 4. `Legalize.legalize .c` validates the module (not just checkMulhi)
  let badMod : Module := {
    funcs := [{ name := "bad", params := [], results := [.bv .w64], locals := [], body := [.ret [.local 99]] }]
  }
  match Legalize.legalize .c badMod with
  | .ok _ => throw (IO.userError "Legalize.legalize .c accepted an undeclared local")
  | .error _ => pure ()
  -- 5. `Coro.run` with >16-byte result (`Vec<U64, 4>` = 32 bytes) in suspend fun & actor
  let vty : VTy := .vec .w64 4
  let actorMember : Func := {
    name := "A$mix", params := [0, 1, 2], results := [vty],
    locals := [⟨0, "st", .ptr, false, none⟩, ⟨1, "v", vty, false, none⟩, ⟨2, "tag", .bv .w64, false, none⟩],
    body := [.store .w64 { base := .local 0 } (.local 2), .ret [.local 1]]
  }
  let sender : Func := {
    name := "runActor", params := [0, 1], results := [vty], export_ := some "runActor",
    locals := [⟨0, "v", vty, false, none⟩, ⟨1, "tag", .bv .w64, false, none⟩, ⟨2, "st", .ptr, false, none⟩,
               ⟨3, "aid", .bv .w64, false, none⟩, ⟨4, "res", vty, false, none⟩],
    body := [
      .alloca 2 8 8,
      .call .extern [3] "clv$start$A" [.local 2],
      .call .extern [4] "clv$send$A$mix" [.local 3, .local 0, .local 1],
      .ret [.local 4]
    ]
  }
  let coroMod : Module := {
    funcs := [actorMember, sender],
    imports := [
      { name := "clv$start$A", params := [.ptr], results := [.bv .w64] },
      { name := "clv$send$A$mix", params := [.bv .w64, vty, .bv .w64], results := [vty] }
    ]
  }
  let aInfo : Coro.ActorInfo := { name := "A", size := 8, offsets := [0], members := ["mix"] }
  let .ok coroOut := Coro.run coroMod ["runActor"] [] 0 [aInfo]
    | throw (IO.userError "Coro.run failed on wide-vector actor")
  let .ok () := Legalize.validate none coroOut
    | throw (IO.userError "Coro.run wide-vector output failed Flow validation")
  let sampleVec : Interp.Val := .vec .w64 #[11, 22, 33, 44]
  match Interp.callFunc coroOut "runActor" [sampleVec, .bv .w64 99] ByteArray.empty with
  | .ok (.returned [r], _) =>
    check (r == sampleVec) s!"Coro wide-vector actor corrupted result: {repr r}"
  | other => throw (IO.userError s!"Coro wide-vector actor failed in Interp: {repr (other.map (·.1))}")
  -- Channel with >16-byte element must be rejected cleanly
  let badChan : Func := {
    name := "badCh", params := [0, 1], results := [], export_ := some "badCh",
    locals := [⟨0, "ch", .bv .w64, false, none⟩, ⟨1, "v", vty, false, none⟩],
    body := [.call .extern [] "clv$chsend$v" [.local 0, .local 1], .ret []]
  }
  let badChanMod : Module := {
    funcs := [badChan],
    imports := [{ name := "clv$chsend$v", params := [.bv .w64, vty], results := [] }]
  }
  match Coro.run badChanMod ["badCh"] [] 0 [] with
  | .ok _ => throw (IO.userError "Coro.run accepted >16-byte channel element")
  | .error _ => pure ()
  IO.println "noabort, checks slice, legalize .c, and coro >16B validation: ok"

/-- `FactSet` transitivity (`lt`-`lt` and `eq` chaining), swapped constant-on-LHS interval
refinement, and proven `ensures` assumptions removing real bounds/overflow traps in C and
Wasm with strict translation validation. -/
private def factsAndProvenEnsuresTests : IO Unit := do
  -- 1. `FactSet.holds`: `a < b ∧ b < c ⇒ a < c` and `a == b ∧ b < c ⇒ a < c`
  let l0 : Operand := .local 0
  let l1 : Operand := .local 1
  let l2 : Operand := .local 2
  let fs1 : FactSet := ((FactSet.mk []).add .ult l0 l1 true "o1").add .ult l1 l2 true "o2"
  check (fs1.decide .ult l0 l2 == some (true, "o1, o2")) "FactSet missed a < b ∧ b < c ⇒ a < c"
  check (fs1.decide .uge l0 l2 == some (false, "o1, o2")) "FactSet missed ¬(a >= c) from a < b < c"
  let fs2 : FactSet := ((FactSet.mk []).add .eq l0 l1 true "e1").add .ult l1 l2 true "e2"
  check (fs2.decide .ult l0 l2 == some (true, "e1, e2")) "FactSet missed a == b ∧ b < c ⇒ a < c"
  let fs3 : FactSet := ((FactSet.mk []).add .eq l1 l0 true "e1").add .ult l1 l2 true "e2"
  check (fs3.decide .ult l0 l2 == some (true, "e1, e2")) "FactSet missed b == a ∧ b < c ⇒ a < c"
  -- 2. Proven `ensures` (including swapped constant-on-LHS `100 > result` and `result < n`)
  --    deletes both bounds and overflow trap sites when passed via `proven` (`--use-proofs`)
  let src :=
    "fun pickIdx(n: U64): U64\n" ++
    "  requires n > 0u64\n" ++
    "  ensures result < n\n" ++
    "{ n - 1u64 }\n" ++
    "fun capped(x: U64): U64\n" ++
    "  ensures 100u64 > result\n" ++
    "{ if (x < 100u64) { x } else { 99u64 } }\n" ++
    "export fun useEnsures(a: &Slice<U64>, x: U64): U64 {\n" ++
    "  if (a.len == 0u64) { return 0u64 }\n" ++
    "  val k = pickIdx(a.len)\n" ++
    "  val c = capped(x)\n" ++
    "  a[k] +% (c + 1u64)\n" ++
    "}\n" ++
    "export fun swappedGuard(a: &Array<U64, 8>, i: U64): U64 =\n" ++
    "  if (8u64 > i) { a[i] } else { 0u64 }\n"
  let .ok core := Clever.Driver.frontend src | throw (IO.userError "ensures frontend failed")
  let .ok raw := Lower.lowerProgram core | throw (IO.userError "ensures raw lowering failed")
  let trapsIn (m : Module) (name : String) : Nat :=
    ((m.findFunc? name).map fun f => (Optimize.trapSites f.body).length).getD 999
  -- Without proven ensures: `useEnsures` keeps the bounds check on `a[k]` and overflow on `c + 1`
  let .ok plain := Clever.Driver.buildFlow core .c true [] { tvStrict := true }
    | throw (IO.userError "ensures plain C build failed")
  check (trapsIn plain.module "useEnsures" ≥ 2)
    s!"without --use-proofs expected ≥2 traps in useEnsures, got {trapsIn plain.module "useEnsures"}"
  check (trapsIn plain.module "swappedGuard" == 0)
    s!"swappedGuard (8 > i) kept {trapsIn plain.module "swappedGuard"} traps"
  -- With proven ensures (`--use-proofs`): BOTH traps in `useEnsures` disappear on C and Wasm!
  let proven : List (String × Nat × String) :=
    [("pickIdx", 0, "k_pick"), ("capped", 0, "k_cap")]
  let .ok withC := Clever.Driver.buildFlow core .c true proven { tvStrict := true }
    | throw (IO.userError "ensures proven C build (tvStrict) failed")
  check (trapsIn withC.module "useEnsures" == 0)
    s!"with --use-proofs expected 0 traps in C useEnsures, got {trapsIn withC.module "useEnsures"}"
  let withWasm ← match Clever.Driver.buildFlow core .wasm true proven { tvStrict := true } with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"ensures proven wasm build (tvStrict) failed: {e}")
  check (trapsIn withWasm.module "useEnsures" == 0)
    s!"with --use-proofs expected 0 traps in wasm useEnsures, got {trapsIn withWasm.module "useEnsures"}"
  -- Optimized output agrees with unoptimized interpreter
  let mem := ByteArray.mk (Array.replicate 64 (5 : UInt8))
  for (len, x) in [(0, 10), (1, 0), (4, 50), (4, 500)] do
    let args : List Interp.Val := [.ptr 0, .bv .w64 len, .bv .w64 x]
    check (same (Interp.callFunc raw "useEnsures" args mem)
      (Interp.callFunc withC.module "useEnsures" args mem))
      s!"useEnsures disagreed for len={len}, x={x}"
  IO.println "facts transitivity, swapped refine, and proven ensures elision: ok"

/-- GPU register-lean passes: uniform `CopySplit` tiling (12B struct -> 3×w32, never w64+w32),
promoted-only splitting on Metal/CUDA, no redundant prologue zero-init loops, and no unused `clv_br`. -/
private def gpuRegisterLeanTests : IO Unit := do
  -- 1. Uniform gap tiling for 12-byte structs (e.g. V3 = 3 × U32/F32)
  check (CopySplit.plan [] 12 0 0 == some [(0, .w32), (4, .w32), (8, .w32)])
    s!"12-byte CopySplit.plan must tile uniformly as 3×w32, got {repr (CopySplit.plan [] 12 0 0)}"
  check (CopySplit.plan [] 16 0 0 == some [(0, .w64), (8, .w64)])
    s!"16-byte CopySplit.plan should still tile as 2×w64, got {repr (CopySplit.plan [] 16 0 0)}"
  -- 2. End-to-end Metal & CUDA codegen on a kernel with by-value 12-byte record copies
  let src :=
    "data V3(val x: U32, val y: U32, val z: U32)\n" ++
    "fun add3(a: V3, b: V3): V3 = V3(a.x +% b.x, a.y +% b.y, a.z +% b.z)\n" ++
    "export fun run(dst: &mut Slice<U32>, src: &Slice<U32>) {\n" ++
    "  par(gpu) for (i, o in dst.chunksExact(3), s in src.chunksExact(3)) {\n" ++
    "    var v = V3(s[0], s[1], s[2])\n" ++
    "    for (k in 0u32 until 4u32) {\n" ++
    "      v = add3(v, V3(k, k +% 1u32, k +% 2u32))\n" ++
    "    }\n" ++
    "    o[0] = v.x; o[1] = v.y; o[2] = v.z\n" ++
    "  }\n" ++
    "}\n"
  let hasSub (hay needle : String) : Bool := (hay.splitOn needle).length > 1
  let msl ← match Clever.Driver.compileMSL src true with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"compileMSL failed: {e}")
  check (!hasSub msl "uchar*") "Metal kernel degraded 12-byte struct pointer to uchar*"
  check (!hasSub msl "clv_ld32") "Metal kernel fell back to byte-wise clv_ld32"
  check (!hasSub msl "for (uint clv_i = 0u;") "Metal kernel emitted redundant prologue alloca zero-init loop"
  check (!hasSub msl "uint clv_br = 0u;") "Metal kernel emitted unused clv_br variable"
  check (!hasSub msl "uint m") "Metal kernel failed to promote by-value V3 stack buffers to registers"
  let cu ← match Clever.Driver.compileCU src true with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"compileCU failed: {e}")
  check (!hasSub cu "clv_u8*") "CUDA kernel degraded 12-byte struct pointer to clv_u8*"
  check (!hasSub cu "for (clv_u32 clv_i = 0u;") "CUDA kernel emitted redundant prologue alloca zero-init loop"
  check (!hasSub cu "clv_u32 clv_br = 0u;") "CUDA kernel emitted unused clv_br variable"
  check (!hasSub cu "clv_u32 m") "CUDA kernel failed to promote by-value V3 stack buffers to registers"
  IO.println "gpu register-lean (CopySplit uniform tiling, Metal/CUDA codegen): ok"

/-- `optimizeFull` optimizes the functions in parallel, each against the module's own site
table, and moves the sites each one appended to their place (`shiftSites`): the module, the
logs and the site table must be the ones of a sequential run, where every function starts from
the table the one before it left. -/
private def parallelTests : IO Unit := do
  let src := "fun at(t: &Array<U32, 8>, i: U32, op: U32): U32 = when (op) {\n" ++
    "  0u32 -> t[i]\n  1u32 -> t[i] + i\n  2u32 -> t[i] * 3u32\n  3u32 -> i / t[i]\n  else -> 0u32\n}\n" ++
    String.join ((List.range 24).map fun k =>
      s!"export fun f{k}(t: &Array<U32, 8>, i: U32): U32 = at(t, i, {k}u32 % 5u32) + at(t, i + {k}u32, i)\n")
  let .ok core := Clever.Driver.frontend src | throw (IO.userError "parallel test: frontend failed")
  for wasm in [false, true] do
    let .ok lw := Clever.Driver.lowerStage core (if wasm then .wasm else .c)
      | throw (IO.userError "parallel test: lowering failed")
    let .ok (m, es, lg) := Optimize.optimizeFull lw.module wasm
      | throw (IO.userError "parallel test: optimizeFull failed")
    let m0 := if wasm then Optimize.inlineScalars lw.module else lw.module
    let (m0, folded) := Optimize.prepareModule {} m0
    check (folded.contains "at") "switchFoldModule left the helper's `when` a chain"
    let (kept, vkept) := (Optimize.paramSets m0, Validate.paramUse m0)
    let mut sites := m0.sites
    let mut fs : Array Func := #[]
    let mut es0 : List Elision := []
    let mut always : List (String × Nat) := []
    let mut keptSites : List (String × Nat) := []
    for f in m0.funcs do
      let (((g, e), l), s) := Optimize.optimizeFunc m0 wasm {} sites f kept vkept folded
      fs := fs.push g
      es0 := es0 ++ e
      always := always ++ l.always
      keptSites := keptSites ++ l.kept.map fun (n, k, _) => (n, k)
      sites := s
    check (sites.size > m0.sites.size + 24) "parallel test: the inliner appended no sites"
    check (m.funcs == fs.toList) "optimizeFull differs from the sequential optimizer"
    check (m.sites == sites) "optimizeFull: another site table than the sequential optimizer"
    check (es.map (fun e => (e.func, e.reason, e.by_)) == es0.map fun e => (e.func, e.reason, e.by_))
      "optimizeFull: another elision log than the sequential optimizer"
    check (lg.always == always && lg.kept.map (fun (n, k, _) => (n, k)) == keptSites)
      "optimizeFull: another site log than the sequential optimizer"
  IO.println "parallel optimizer = sequential optimizer (functions, sites, logs): ok"

/-- Fast interpreter matches reference interpreter on 128-bit immediate switch scrutinees
(both 64-bit words preserved; a single-word scrutinee never matches keys ≥ 2^64). -/
private def switch128FastTest : IO Unit := do
  let kHi : Nat := 1 <<< 64
  let mkMod (scrut : Nat) : Module := {
    funcs := [{
      name := "sw128", params := [], results := [.bv .w64], locals := [],
      body := [.switch (.imm .w128 scrut) .w128
        [([0], [.ret [.imm .w64 10]]), ([kHi], [.ret [.imm .w64 20]])]
        [.ret [.imm .w64 30]]],
      export_ := some "sw128"
    }]
  }
  for (scrut, want) in [(0, 10), (kHi, 20), (kHi + 1, 30)] do
    let m := mkMod scrut
    let cfg : Interp.Config := { fuel := 10000 }
    let rSpec := match Interp.callFuncWith cfg m "sw128" [] ByteArray.empty {} [] with
      | .ok r => match r.outcome with | .returned [.bv .w64 v] => v | _ => 999
      | .error _ => 999
    let rFast := match InterpFast.callFuncWith cfg m "sw128" [] ByteArray.empty {} [] (strict := true) with
      | .ok r => match r.outcome with | .returned [.bv .w64 v] => v | _ => 888
      | .error _ => 888
    check (rSpec == want) s!"sw128 spec({scrut}): got {rSpec}, want {want}"
    check (rFast == want) s!"sw128 fast({scrut}): got {rFast}, want {want}"
  IO.println "InterpFast 128-bit immediate switch scrutinee: ok"

/-! ## Loops the passes after the validator must leave alone -/

private def lt (id : Nat) (ty : VTy) (m := false) : Local := { id, name := s!"x{id}", ty, mutable := m }

/-- `for i in 0 until n { b.push(v) }` with `b`'s cell at `%1`; the push's own length is `%5`. -/
private def pushLoop (v : Operand) : Func :=
  let l (i : Nat) : Operand := .local i
  let a (b off : Nat) : Addr := { base := l b, offset := off }
  { name := "p", params := [0, 1], results := []
    locals := [lt 0 (.bv .w64), lt 1 .ptr, lt 2 (.bv .w64) true, lt 3 (.bv .w1), lt 4 .ptr, lt 5 (.bv .w64),
      lt 6 (.bv .w64), lt 7 (.bv .w64), lt 8 (.bv .w64), lt 9 (.bv .w1), lt 10 (.bv .w1), lt 11 (.bv .w1),
      lt 12 .ptr true]
    body := [.mov 2 (.imm .w64 0), .block "x" [.loop "l" [
      .bin 3 .uge .w64 (l 2) (l 0), .brIf (l 3) "x",
      .load 4 .w64 (a 1 0), .load 5 .w64 (a 4 Heap.offLen), .bin 6 .add .w64 (l 5) (.imm .w64 1),
      .load 7 .w64 (a 4 Heap.offRc), .load 8 .w64 (a 4 Heap.offCap), .bin 9 .eq .w64 (l 7) (.imm .w64 1),
      .bin 10 .ule .w64 (l 6) (l 8), .bin 11 .and .w1 (l 9) (l 10),
      .ite (l 11) [.mov 12 (l 4)] [.call .direct [12] Heap.reserveFn [l 4, l 6, .imm .w64 8, .imm .w64 4]],
      .store .w64 (a 1 0) (l 12),
      .store .w64 { base := l 12, index := some (l 5), scale := 8, offset := Heap.offData } v,
      .store .w64 (a 12 Heap.offLen) (l 6),
      .bin 2 .add .w64 (l 2) (.imm .w64 1), .br "l"]]] }

/-- `for i in 0 until n { if (p[i] == 0) return i }; return n` over the bytes at `%1 + off`. -/
private def scanLoop (off : Nat) (extents : List (LocalId × Operand × Nat)) (len : List Inst := [])
    (loadBounds : List (LocalId × Nat) := []) : Func :=
  let l (i : Nat) : Operand := .local i
  { name := "s", params := [0, 1], results := [.bv .w64], extents, loadBounds
    locals := [lt 0 (.bv .w64), lt 1 .ptr, lt 2 (.bv .w64) true, lt 3 (.bv .w1), lt 4 (.bv .w8), lt 5 (.bv .w1),
      lt 6 (.bv .w64)]
    body := len ++ [.mov 2 (.imm .w64 0), .block "x" [.loop "l" [
      .bin 3 .uge .w64 (l 2) (l 0), .brIf (l 3) "x",
      .load 4 .w8 { base := l 1, index := some (l 2), scale := 1, offset := off },
      .bin 5 .eq .w8 (l 4) (.imm .w8 0), .ite (l 5) [.ret [l 2]] [],
      .bin 2 .add .w64 (l 2) (.imm .w64 1), .br "l"]], .ret [l 0]] }

def loopPassTests : IO Unit := do
  let need (ok : Bool) (msg : String) : IO Unit := unless ok do throw (IO.userError s!"FAIL: {msg}")
  let strips (v : Operand) : Bool := (PushStrip.runFunc (fun _ => none) (pushLoop v)).2
  need (strips (.local 2)) "PushStrip: a push of the counter is strip-mined"
  -- the inner loop would store the length of the checked push again and again
  need (!strips (.local 5)) "PushStrip: a push of the push's own length must stay"
  need (!strips (.local 6)) "PushStrip: a push of the push's new length must stay"
  let vec (f : Func) : Bool := (ByteLoop.runFunc false f).2
  need (vec (scanLoop 0 [(1, .local 0, 1)])) "ByteLoop: a scan of a slice is vectorized"
  need (vec (scanLoop Heap.offData [] [.load 6 .w64 { base := .local 1, offset := Heap.offLen }] [(6, Heap.maxCap)]))
    "ByteLoop: a scan of a Buf is vectorized"
  -- nothing says how far these bytes go: unsafe code may rely on the byte that ends the scan
  need (!vec (scanLoop 0 [])) "ByteLoop: a scan at a raw address must stay"
  need (!vec (scanLoop Heap.offData [])) "ByteLoop: a scan at a raw address + 32 must stay"
  need (!vec (scanLoop Heap.offData [] [.load 6 .w64 { base := .local 1, offset := Heap.offLen }]))
    "ByteLoop: a word at + 8 is not a length unless Lower says so"

def main : IO Unit := do
  memoryTests
  loopPassTests
  shadowTests
  intervalTests
  pipelineTests
  wasmStepTests
  loopBoundTests
  kernelTests
  stackSlotTests
  expandTests
  noAbortAndChecksTests
  factsAndProvenEnsuresTests
  gpuRegisterLeanTests
  parallelTests
  switch128FastTest
  IO.println "optimizer tests: ALL OK"
