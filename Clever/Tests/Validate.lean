import Clever

/-!
# Tests of the optimizer's translation validator (SPEC-v3 §6.12)

    lake build test-validate && .lake/build/bin/test-validate

Pairs of Flow functions (input, output): rewrites the optimizer makes, which the validator
must accept, and wrong rewrites, which it must reject (each a bug a pass could have:
a wrong constant, a check dropped without a reason, an interval off by one, stores
reordered or dropped, a scalar mapped to the wrong cell, a zero fill dropped on a written
buffer, a value cached across a call that can change it (also a field shadow not loaded
again after a call given its record, after a store through another pointer into it, or
at a loop's back edge, and a record lent to a callee that keeps it), a loop-carried value treated as
invariant, a different trap reason or call argument, an inlined copy with a wrong argument
or result, a temp written in one arm of an `if` read after it). Then the optimizer itself, with the
validator in strict mode, on Clever programs that exercise every validated step.
-/

open Clever Clever.Flow Clever.Flow.Validate

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"FAIL: {msg}")

def b64 : VTy := .bv .w64
def b32 : VTy := .bv .w32
def b1 : VTy := .bv .w1

def loc (i : Nat) (ty : VTy) (m : Bool := false) : Local := { id := i, name := s!"x{i}", ty, mutable := m }

def fn (params : List Nat) (results : List VTy) (locals : List Local) (body : List Inst) : Func :=
  { name := "f", params, results, locals, body }

def i64 (n : Nat) : Operand := .imm .w64 n
def i32 (n : Nat) : Operand := .imm .w32 n
def lv (i : Nat) : Operand := .local i
def grd (c : Nat) (k : Nat) (r : TrapReason := .outOfBounds) : Inst := .ite (lv c) [.trap r k] []
def at_ (base : Nat) (off : Nat := 0) : Addr := { base := lv base, offset := off }

/-- One case: the verdict expected (`true`: accepted). -/
structure Case where
  name : String
  f : Func
  g : Func
  hints : Hints := {}
  accept : Bool

def runCase (c : Case) : IO Unit := do
  match checkFunc c.f c.g c.hints with
  | .ok _ => check c.accept s!"{c.name}: accepted a wrong rewrite"
  | .error e => check (!c.accept) s!"{c.name}: rejected a correct rewrite: {e}"

/-! ## Rewrites the optimizer makes -/

/-- `x + 0` and constants folded; a dead definition pruned. -/
def foldPrune : Case :=
  let ls := [loc 0 b64, loc 1 b64, loc 2 b64, loc 3 b64]
  { name := "fold and prune", accept := true
    f := fn [0] [b64] ls [.bin 1 .add .w64 (i64 2) (i64 3), .bin 2 .mul .w64 (lv 0) (lv 1),
           .bin 3 .sub .w64 (lv 0) (lv 0), .ret [lv 2]]
    g := fn [0] [b64] ls [.bin 2 .mul .w64 (lv 0) (i64 5), .ret [lv 2]] }

/-- A bounds check inside `if (i < 4)` goes (`guarded` of tests/cases/optimizer.clv). -/
def rangeGuard (dropInner : Bool) (k : Nat) (acc : Bool) : Case :=
  let ls := [loc 0 b32, loc 1 b1, loc 2 b1, loc 3 b64, loc 4 b1]
  let inner (keep : Bool) : List Inst :=
    (if keep then [.bin 2 .uge .w32 (lv 0) (i32 k), grd 2 0] else []) ++
    [.load 3 .w64 { base := lv 5, index := some (lv 0), scale := 8 }, .ret [lv 3]]
  { name := s!"range guard (k = {k})", accept := acc
    f := fn [0, 5] [b64] (loc 5 .ptr :: ls)
      [.bin 1 .ult .w32 (lv 0) (i32 4), .ite (lv 1) (inner true) [], .ret [i64 0]]
    g := fn [0, 5] [b64] (loc 5 .ptr :: ls)
      [.bin 1 .ult .w32 (lv 0) (i32 4), .ite (lv 1) (inner !dropInner) [], .ret [i64 0]] }

/-- A stack buffer replaced by scalars, also across a loop (`promote`, with its
certificate), and its redundant zero fill. -/
def promoteLoop (certOff : Nat) (acc : Bool) : Case :=
  -- for (i in 0 until n) { a[1] = a[1] + 1 }; return a[1]
  let ls := [loc 0 b64, loc 1 .ptr, loc 2 b64 true, loc 3 b1, loc 4 b64, loc 5 b64, loc 9 b64 true]
  let f := fn [0] [b64] ls
    [.alloca 1 16 8, .memset (at_ 1) 0 16, .mov 2 (i64 0),
     .block "end" [.loop "head" [
       .bin 3 .uge .w64 (lv 2) (lv 0), .brIf (lv 3) "end",
       .load 4 .w64 (at_ 1 8), .bin 5 .add .w64 (lv 4) (i64 1), .store .w64 (at_ 1 8) (lv 5),
       .bin 2 .add .w64 (lv 2) (i64 1), .br "head"]],
     .load 4 .w64 (at_ 1 8), .ret [lv 4]]
  let g := fn [0] [b64] ls
    [.mov 9 (i64 0), .mov 2 (i64 0),
     .block "end" [.loop "head" [
       .bin 3 .uge .w64 (lv 2) (lv 0), .brIf (lv 3) "end",
       .bin 5 .add .w64 (lv 9) (i64 1), .mov 9 (lv 5),
       .bin 2 .add .w64 (lv 2) (i64 1), .br "head"]],
     .ret [lv 9]]
  { name := s!"promote across a loop (certificate offset {certOff})", accept := acc, f, g,
    hints := { cert := [(9, 1, certOff, .w64)] } }

/-- A whole-buffer zero fill of a buffer still zero goes; one of a written buffer must
stay. -/
def zeroFill (written : Bool) : Case :=
  let ls := [loc 0 b64, loc 1 .ptr, loc 2 b64]
  let pre : List Inst := [.alloca 1 16 8] ++ (if written then [.store .w64 (at_ 1) (lv 0)] else [])
  { name := s!"zero fill (buffer written: {written})", accept := !written
    f := fn [0] [b64] ls (pre ++ [.memset (at_ 1) 0 16, .load 2 .w64 (at_ 1), .ret [lv 2]])
    g := fn [0] [b64] ls (pre ++ [.load 2 .w64 (at_ 1), .ret [lv 2]]) }

/-- Ghost code goes; a guard the linear engine removed (by its site) goes. -/
def ghostLinear (sites : List Nat) (acc : Bool) : Case :=
  let ls := [loc 0 b64, loc 1 b1, loc 2 b1]
  { name := s!"ghost code, linear removal (sites {sites})", accept := acc, hints := { linSites := sites }
    f := fn [0] [b64] ls
      [.block "ghost$0" [.bin 1 .ule .w64 (lv 0) (i64 9), .assume (lv 1) "ghost"],
       .bin 2 .ugt .w64 (lv 0) (i64 100), grd 2 7 .overflow, .ret [lv 0]]
    g := fn [0] [b64] ls [.ret [lv 0]] }

/-- The step that takes a branch the linear engine decided (`Linear.guardDecided`,
`Linear.takeDecided`): `if (c) { 1 } else { 2 }`, marked as always `truth`. The output takes the
arm `arm`; without `claim` the validator is not told of the engine's guard. -/
def decidedIte (truth arm claim : Bool) (acc : Bool) : Case :=
  let ls := [loc 0 b64, loc 1 b1, loc 2 b64 true]
  let marked (t : Bool) := fn [0] [b64] ls
    [.bin 1 .ult .w64 (lv 0) (i64 5),
     .block (Linear.decidedMark t) [.ite (lv 1) [.mov 2 (i64 1)] [.mov 2 (i64 2)]], .ret [lv 2]]
  let (d, sites) := Linear.guardDecided 40 (marked truth)
  { name := s!"decided if ({truth}, arm {arm}, claimed {claim})", accept := acc
    hints := { linSites := if claim then sites else [] }
    f := Linear.dropDecided d
    g := Linear.takeDecided false (Linear.guardDecided 40 (marked arm)).1 }

/-- The same for a loop's exit test. -/
def decidedExit (truth arm : Bool) (acc : Bool) : Case :=
  let ls := [loc 0 b64, loc 1 b1, loc 2 b1, loc 3 b64 true]
  let marked (t : Bool) := fn [0] [b64] ls
    [.mov 3 (i64 0),
     .block "end" [.loop "head" [
       .bin 1 .uge .w64 (lv 3) (lv 0), .brIf (lv 1) "end",
       .bin 2 .ugt .w64 (lv 3) (lv 0), .block (Linear.decidedMark t) [.brIf (lv 2) "end"],
       .bin 3 .add .w64 (lv 3) (i64 1), .br "head"]],
     .ret [lv 3]]
  let (d, sites) := Linear.guardDecided 40 (marked truth)
  { name := s!"decided exit ({truth}, arm {arm})", accept := acc, hints := { linSites := sites }
    f := Linear.dropDecided d
    g := Linear.takeDecided false (Linear.guardDecided 40 (marked arm)).1 }

/-- Two guards the linear engine removed pin `x` to 5, so `x - 5` is 0 after them: the output,
which has no guards, folds the same term with their facts (both sides learn them before the
output runs on; the output once built its terms first, without them, and met the input's
folded ones). -/
def linearFacts (off : Nat) (acc : Bool) : Case :=
  let ls := [loc 0 b64, loc 1 b1, loc 2 b1, loc 3 b64]
  { name := s!"facts of removed guards (x - {off})", accept := acc, hints := { linSites := [7, 8] }
    f := fn [0] [b64] ls
      [.bin 1 .ult .w64 (lv 0) (i64 5), grd 1 7 .overflow, .bin 2 .ugt .w64 (lv 0) (i64 5),
       grd 2 8 .overflow, .bin 3 .sub .w64 (lv 0) (i64 5), .ret [lv 3]]
    g := fn [0] [b64] ls [.bin 3 .sub .w64 (lv 0) (i64 off), .ret [lv 3]] }

/-- A slot the loop never changes keeps its entry value after the loop (the second walk). -/
def invariantSlot : Case :=
  -- hi = 0; for (i in 0 until 4) { if (i < 4) {} else { hi = 1 } }; return hi == 0
  let ls := [loc 0 b64, loc 1 b64 true, loc 2 b64 true, loc 3 b1, loc 4 b1, loc 5 b1]
  let loopOf (els : List Inst) : List Inst :=
    [.mov 1 (i64 0), .mov 2 (i64 0),
     .block "end" [.loop "head" [
       .bin 3 .uge .w64 (lv 2) (i64 4), .brIf (lv 3) "end",
       .bin 4 .ult .w64 (lv 2) (i64 4), .ite (lv 4) [] els,
       .bin 2 .add .w64 (lv 2) (i64 1), .br "head"]]]
  { name := "loop-invariant slot", accept := true
    f := fn [0] [b1] ls (loopOf [.mov 1 (i64 1)] ++ [.bin 5 .eq .w64 (lv 1) (i64 0), .ret [lv 5]])
    g := fn [0] [b1] ls (loopOf [] ++ [.ret [.imm .w1 1]]) }

/-! ## Wrong rewrites -/

/-- A temp written before a loop and again in it (two defining instructions: the interpreter
rejects that, a backend runs it): at the head of a later iteration it holds what the body
wrote. The walker once kept its term from before the loop there (`1`), took the exit test to
be false in every iteration, and accepted a different return after the loop (the input
returns 2). -/
def loopTemp : Case :=
  let ls := [loc 0 b64, loc 1 b64, loc 2 b64 true, loc 3 b1]
  let loop : List Inst :=
    [.mov 1 (i64 1), .mov 2 (i64 0),
     .block "end" [.loop "head" [
       .mov 2 (lv 1), .mov 1 (i64 2), .bin 3 .eq .w64 (lv 2) (i64 2), .brIf (lv 3) "end",
       .br "head"]]]
  { name := "temp written before a loop and in it", accept := false
    f := fn [0] [b64] ls (loop ++ [.ret [lv 2]])
    g := fn [0] [b64] ls (loop ++ [.ret [i64 1]]) }

/-- A ghost block still runs on the input side: one that rewrites a live local (the slot
`x1`) or that traps cannot be skipped as if it were not there (it once was, whatever it
held: the input returns 7, or traps, where the output returns its argument). -/
def ghostObserved (trap : Bool) : Case :=
  let ls := [loc 0 b64, loc 1 b64 true, loc 2 b1]
  { name := s!"ghost block that {if trap then "traps" else "rewrites a live local"}", accept := false
    f := fn [0] [b64] ls
      [.mov 1 (lv 0),
       .block "ghost$0" (if trap then [.bin 2 .ugt .w64 (lv 0) (i64 9), grd 2 3 .overflow]
                        else [.mov 1 (i64 7)]),
       .ret [lv 1]]
    g := fn [0] [b64] ls [.mov 1 (lv 0), .ret [lv 1]] }

def wrongConst : Case :=
  { name := "wrong constant", accept := false
    f := fn [] [b64] [loc 1 b64] [.bin 1 .mul .w64 (i64 6) (i64 7), .ret [lv 1]]
    g := fn [] [b64] [loc 1 b64] [.ret [i64 43]] }

/-- `if (i < 4) { if (i == 3) { return 7 } }` with `i == 3` folded to false (an interval off
by one: the refinement of `i < 4` taken as `i ≤ 2`). -/
def offByOne : Case :=
  let ls := [loc 0 b32, loc 1 b1, loc 2 b1]
  { name := "interval off by one", accept := false
    f := fn [0] [b32] ls [.bin 1 .ult .w32 (lv 0) (i32 4),
      .ite (lv 1) [.bin 2 .eq .w32 (lv 0) (i32 3), .ite (lv 2) [.ret [i32 7]] [], .ret [i32 1]] [],
      .ret [i32 0]]
    g := fn [0] [b32] ls [.bin 1 .ult .w32 (lv 0) (i32 4), .ite (lv 1) [.ret [i32 1]] [], .ret [i32 0]] }

def storeOrder (swap : Bool) (drop : Bool) : Case :=
  let ls := [loc 0 .ptr, loc 1 b64]
  let s1 := Inst.store .w64 (at_ 0) (i64 1)
  let s2 := Inst.store .w64 (at_ 0) (i64 2)
  { name := s!"stores (swapped {swap}, dropped {drop})", accept := false
    f := fn [0] [] ls [s1, s2, .ret []]
    g := fn [0] [] ls ((if drop then [s2] else if swap then [s2, s1] else [s1, s2]) ++ [.ret []]) }

/-- A buffer passed to a call escapes: its contents after the call are the callee's. -/
def cachedAcrossCall : Case :=
  let ls := [loc 1 .ptr, loc 2 b64]
  { name := "value cached across a call", accept := false
    f := fn [] [b64] ls [.alloca 1 8 8, .store .w64 (at_ 1) (i64 5), .call .direct [] "h" [lv 1],
      .load 2 .w64 (at_ 1), .ret [lv 2]]
    g := fn [] [b64] ls [.alloca 1 8 8, .store .w64 (at_ 1) (i64 5), .call .direct [] "h" [lv 1],
      .ret [i64 5]] }

/-- A loop-carried sum treated as if the loop did not change it. -/
def loopCarried : Case :=
  let ls := [loc 0 b64, loc 1 b64 true, loc 2 b64 true, loc 3 b1]
  let loop : List Inst :=
    [.block "end" [.loop "head" [
       .bin 3 .uge .w64 (lv 2) (lv 0), .brIf (lv 3) "end",
       .bin 1 .add .w64 (lv 1) (i64 2), .bin 2 .add .w64 (lv 2) (i64 1), .br "head"]]]
  { name := "loop-carried value", accept := false
    f := fn [0] [b64] ls ([.mov 1 (i64 0), .mov 2 (i64 0)] ++ loop ++ [.ret [lv 1]])
    g := fn [0] [b64] ls ([.mov 1 (i64 0), .mov 2 (i64 0)] ++ loop ++ [.ret [i64 0]]) }

def trapReason : Case :=
  let ls := [loc 0 b64, loc 1 b1]
  { name := "trap reason", accept := false
    f := fn [0] [] ls [.bin 1 .ugt .w64 (lv 0) (i64 9), grd 1 0 .overflow, .ret []]
    g := fn [0] [] ls [.bin 1 .ugt .w64 (lv 0) (i64 9), grd 1 0 .outOfBounds, .ret []] }

def callArgs : Case :=
  let ls := [loc 0 b64, loc 1 b64]
  { name := "call argument", accept := false
    f := fn [0] [] ls [.bin 1 .add .w64 (lv 0) (i64 1), .call .direct [] "h" [lv 1], .ret []]
    g := fn [0] [] ls [.call .direct [] "h" [lv 0], .ret []] }

/-- A temp written in one arm of an `if` only, read after the join: when the other arm
runs, the output reads a local it never wrote (an interpreter error) while the input
returns 5. The join must not keep the first arm's binding (it once did, from the first
path's locals). A slot both arms write is still joined (accepted). -/
def oneArmTemp (both : Bool) : Case :=
  let ls := [loc 0 b1, loc 1 b64 both]
  { name := s!"temp written in {if both then "both arms" else "one arm"}", accept := both
    f := fn [0] [b64] ls [.ite (lv 0) [] [], .ret [i64 5]]
    g := fn [0] [b64] ls
      [.ite (lv 0) [.mov 1 (i64 5)] (if both then [.mov 1 (i64 5)] else []), .ret [lv 1]] }

/-- Inlining checked against the input before it, from the inliner's log: the right copy,
and copies with a wrong argument or a wrong return value. -/
def inlined (arg : Operand) (k : Nat) (acc : Bool) : Case :=
  let callee : Func := Func.mk "h" [0] [b64] [loc 0 b64, loc 1 b64]
    [.bin 1 .add .w64 (lv 0) (i64 1), .ret [lv 1]] none false none [] [] [] [] [] true false false false false false
  let m : Module := { funcs := [callee] }
  let fls := [loc 0 b64, loc 1 b64 true]
  let ls := [loc 0 b64, loc 1 b64 true, loc 100 b64, loc 101 b64]
  { name := s!"inlining (argument {repr arg}, constant {k})", accept := acc
    hints := { module := some m, inlAlways := [(0, 100, 0)] }
    f := fn [0] [b64] fls [.call .direct [1] "h" [lv 0], .ret [lv 1]]
    g := fn [0] [b64] ls [.mov 100 arg,
      .block "inl_100_exit" [.bin 101 .add .w64 (lv 100) (i64 k), .mov 1 (lv 101), .br "inl_100_exit"],
      .ret [lv 1]] }

/-! ## Field shadows (`Optimize.shadowCert`): a stack record lent to a call -/

def keptOf (n : Nat) : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert "h" n

/-- A field read before and after a call that is given the record. The shadow (local 9) is
loaded again after the call (`reload`); without that it still holds the value from before.
`kept`: the parameters `h` keeps (1: it keeps the record's address, so nothing may be
remembered about the record at all). -/
def shadowCall (reload : Bool) (kept : Nat) (acc : Bool) : Case :=
  let ls := [loc 0 b64, loc 1 .ptr, loc 2 b64, loc 3 b64, loc 4 b64, loc 9 b64 true]
  let f := fn [0] [b64] ls
    [.alloca 1 16 8, .store .w64 (at_ 1 8) (lv 0), .load 2 .w64 (at_ 1 8),
     .call .direct [] "h" [lv 1], .load 3 .w64 (at_ 1 8), .bin 4 .add .w64 (lv 2) (lv 3), .ret [lv 4]]
  let g := fn [0] [b64] ls
    ([.alloca 1 16 8, .load 9 .w64 (at_ 1 8), .store .w64 (at_ 1 8) (lv 0), .mov 9 (lv 0),
      .mov 2 (lv 9), .call .direct [] "h" [lv 1]] ++
     (if reload then [.load 9 .w64 (at_ 1 8)] else []) ++
     [.mov 3 (lv 9), .bin 4 .add .w64 (lv 2) (lv 3), .ret [lv 4]])
  { name := s!"field shadow across a call (reloaded {reload}, callee keeps {kept})", accept := acc, f, g,
    hints := { cert := [(9, 1, 8, .w64)], kept := keptOf kept } }

/-- A store through another pointer into the record (`x6 := &rec[8]`): the shadow must be
loaded again after it. -/
def shadowAlias (reload : Bool) : Case :=
  let ls := [loc 0 b64, loc 1 .ptr, loc 2 b64, loc 6 .ptr, loc 9 b64 true]
  let f := fn [0] [b64] ls
    [.alloca 1 16 8, .store .w64 (at_ 1 8) (lv 0), .addr 6 (at_ 1 8), .store .w64 (at_ 6) (i64 3),
     .call .direct [] "h" [lv 1], .load 2 .w64 (at_ 1 8), .ret [lv 2]]
  let g := fn [0] [b64] ls
    ([.alloca 1 16 8, .load 9 .w64 (at_ 1 8), .store .w64 (at_ 1 8) (lv 0), .mov 9 (lv 0),
      .addr 6 (at_ 1 8), .store .w64 (at_ 6) (i64 3)] ++
     (if reload then [.load 9 .w64 (at_ 1 8)] else []) ++
     [.call .direct [] "h" [lv 1], .load 9 .w64 (at_ 1 8), .mov 2 (lv 9), .ret [lv 2]])
  -- (the wrong one also drops the reload after the call: it returns the stale shadow)
  let g := if reload then g else fn [0] [b64] ls
    [.alloca 1 16 8, .load 9 .w64 (at_ 1 8), .store .w64 (at_ 1 8) (lv 0), .mov 9 (lv 0),
     .addr 6 (at_ 1 8), .store .w64 (at_ 6) (i64 3), .mov 2 (lv 9),
     .call .direct [] "h" [lv 1], .ret [lv 2]]
  let f := if reload then f else fn [0] [b64] ls
    [.alloca 1 16 8, .store .w64 (at_ 1 8) (lv 0), .addr 6 (at_ 1 8), .store .w64 (at_ 6) (i64 3),
     .load 2 .w64 (at_ 1 8), .call .direct [] "h" [lv 1], .ret [lv 2]]
  { name := s!"field shadow and a store through an alias (reloaded {reload})", accept := reload, f, g,
    hints := { cert := [(9, 1, 8, .w64)], kept := keptOf 0 } }

/-- A field kept in its shadow around a loop that hands the record to a call in every
iteration; `reload = false` leaves the shadow stale at the back edge. -/
def shadowLoop (reload : Bool) : Case :=
  let ls := [loc 0 b64, loc 1 .ptr, loc 2 b64 true, loc 3 b1, loc 4 b64, loc 5 b64, loc 9 b64 true]
  let f := fn [0] [b64] ls
    [.alloca 1 16 8, .mov 2 (i64 0),
     .block "end" [.loop "head" [
       .bin 3 .uge .w64 (lv 2) (lv 0), .brIf (lv 3) "end",
       .load 4 .w64 (at_ 1 8), .bin 5 .add .w64 (lv 4) (i64 1), .store .w64 (at_ 1 8) (lv 5),
       .call .direct [] "h" [lv 1],
       .bin 2 .add .w64 (lv 2) (i64 1), .br "head"]],
     .load 4 .w64 (at_ 1 8), .ret [lv 4]]
  let g := fn [0] [b64] ls
    [.alloca 1 16 8, .load 9 .w64 (at_ 1 8), .mov 2 (i64 0),
     .block "end" [.loop "head" ([
       .bin 3 .uge .w64 (lv 2) (lv 0), .brIf (lv 3) "end",
       .mov 4 (lv 9), .bin 5 .add .w64 (lv 4) (i64 1), .store .w64 (at_ 1 8) (lv 5), .mov 9 (lv 5),
       .call .direct [] "h" [lv 1]] ++ (if reload then [.load 9 .w64 (at_ 1 8)] else []) ++
       [.bin 2 .add .w64 (lv 2) (i64 1), .br "head"])],
     .mov 4 (lv 9), .ret [lv 4]]
  { name := s!"field shadow around a loop (reloaded {reload})", accept := reload, f, g,
    hints := { cert := [(9, 1, 8, .w64)], kept := keptOf 0, shadows := [9], shadowHeads := [("head", 9)] } }

/-- What else the loop of `keptCell` writes: nothing, the cell the output folded, a part of
it, or that cell through a pointer that points beside it in the first iteration only (the
scan of the body, `entryKeep`, takes it for a write beside the cell: `checkKeep` must see it). -/
inductive KeptWrite where
  | none | cell | half | moving
  deriving Repr, BEq

/-- `n = 5; i = 0; while (!(n > x)) { i += 1 }; i` with `n` and `i` in one record: the loop
writes `i` only, so the optimizer reads `n` as 5 in every iteration, and the output's exit
test has no load left. The first walk already needs `n`'s value from the entry (it had a
symbol for the whole record there and met `load > x` against `5 > x`). -/
def keptCell (other : KeptWrite) : Case :=
  let ls := [loc 0 b64, loc 1 .ptr, loc 2 b64, loc 3 b1, loc 4 b64, loc 5 b64, loc 6 .ptr true, loc 7 b64,
             loc 8 .ptr, loc 9 b64 true]
  let body (test : List Inst) : List Inst :=
    [.alloca 1 16 8, .store .w64 (at_ 1) (i64 5), .store .w64 (at_ 1 8) (i64 0),
     .addr 8 (at_ 1 8), .mov 6 (lv 8),
     .block "end" [.loop "head" (test ++
       [.brIf (lv 3) "end",
        .load 4 .w64 (at_ 1 8), .bin 5 .add .w64 (lv 4) (i64 1), .store .w64 (at_ 1 8) (lv 5)] ++
       (match other with
        | .none => []
        | .cell => [.store .w64 (at_ 1) (i64 9)]
        | .half => [.store .w32 (at_ 1 4) (i32 9)]
        | .moving => [.store .w64 (at_ 6) (i64 9), .mov 6 (lv 1)]) ++
       [.br "head"])],
     .load 7 .w64 (at_ 1 8), .ret [lv 7]]
  { name := s!"record field a loop does not write, folded (the loop writes: {repr other})"
    accept := other == .none
    f := fn [0] [b64] ls (body [.load 2 .w64 (at_ 1), .bin 3 .ugt .w64 (lv 2) (lv 0)])
    g := fn [0] [b64] ls (body [.bin 3 .ugt .w64 (i64 5) (lv 0)])
    hints := { cert := [(9, 1, 0, .w64)], shadows := [9], shadowHeads := [("head", 9)] } }

/-- A shadow that is stale at a loop's head (the body hands the record to a call and reads
the field only after the loop): the optimizer claims nothing at that head (`shadowHeads`),
so the shadow is reloaded before its read. `reload = false` reads it stale; `claim` says
the shadow is valid at the head, which the back edge refutes. -/
def shadowStaleLoop (reload : Bool) (claim : Bool) (acc : Bool) : Case :=
  let ls := [loc 0 b64, loc 1 .ptr, loc 2 b64 true, loc 3 b1, loc 4 b64, loc 9 b64 true]
  let loop : List Inst :=
    [.mov 2 (i64 0),
     .block "end" [.loop "head" [
       .bin 3 .uge .w64 (lv 2) (lv 0), .brIf (lv 3) "end",
       .call .direct [] "h" [lv 1],
       .bin 2 .add .w64 (lv 2) (i64 1), .br "head"]]]
  let f := fn [0] [b64] ls ([.alloca 1 16 8, .store .w64 (at_ 1 8) (lv 0)] ++ loop ++
    [.load 4 .w64 (at_ 1 8), .ret [lv 4]])
  let g := fn [0] [b64] ls ([.alloca 1 16 8, .store .w64 (at_ 1 8) (lv 0), .mov 9 (lv 0)] ++ loop ++
    (if reload then [.load 9 .w64 (at_ 1 8)] else []) ++ [.mov 4 (lv 9), .ret [lv 4]])
  { name := s!"field shadow stale at a loop head (reloaded {reload}, claimed valid {claim})", accept := acc, f, g,
    hints := { cert := [(9, 1, 8, .w64)], kept := keptOf 0, shadows := [9],
               shadowHeads := if claim then [("head", 9)] else [] } }

/-- A call that is not given the record leaves it alone: the value stored before the call
is the value after it (the record goes to `h` later, so it stays in memory). -/
def shadowOtherCall (kept : Nat) (acc : Bool) : Case :=
  let ls := [loc 0 b64, loc 1 .ptr, loc 2 b64, loc 9 b64 true]
  let f := fn [0] [b64] ls
    [.alloca 1 16 8, .store .w64 (at_ 1 8) (lv 0), .call .direct [] "k" [lv 0],
     .load 2 .w64 (at_ 1 8), .call .direct [] "h" [lv 1], .ret [lv 2]]
  let g := fn [0] [b64] ls
    [.alloca 1 16 8, .load 9 .w64 (at_ 1 8), .store .w64 (at_ 1 8) (lv 0), .mov 9 (lv 0),
     .call .direct [] "k" [lv 0], .mov 2 (lv 9), .call .direct [] "h" [lv 1], .ret [lv 2]]
  { name := s!"field shadow across a call of another function (h keeps {kept})", accept := acc, f, g,
    hints := { cert := [(9, 1, 8, .w64)], kept := (keptOf kept).insert "k" 0 } }

/-- A call of a function that only reads the record (it neither keeps nor writes its
parameter) leaves the shadow valid: no reload. `writes`: the callee may write, and then the
shadow kept across the call is stale. -/
def shadowReadOnly (writes : Nat) (acc : Bool) : Case :=
  let ls := [loc 0 b64, loc 1 .ptr, loc 2 b64, loc 3 b64, loc 4 b64, loc 9 b64 true]
  let f := fn [0] [b64] ls
    [.alloca 1 16 8, .store .w64 (at_ 1 8) (lv 0), .call .direct [3] "r" [lv 1],
     .load 2 .w64 (at_ 1 8), .bin 4 .add .w64 (lv 2) (lv 3), .ret [lv 4]]
  let g := fn [0] [b64] ls
    [.alloca 1 16 8, .store .w64 (at_ 1 8) (lv 0), .mov 9 (lv 0), .call .direct [3] "r" [lv 1],
     .mov 2 (lv 9), .bin 4 .add .w64 (lv 2) (lv 3), .ret [lv 4]]
  let one (n : Nat) : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert "r" n
  { name := s!"field shadow across a call that only reads the record (callee writes {writes})", accept := acc, f, g,
    hints := { cert := [(9, 1, 8, .w64)], kept := one 0, written := one writes, shadows := [9] } }

/-- What each function of a small module keeps (bit `k`: parameter `k`), for `keptParams`
of the validator and of the optimizer: a store of the pointer, a return, an `extern`, a
`par`, a pointer derived and passed on, a parameter only read or written through. -/
def keptModule : Module × List (String × Nat) :=
  let p (name : String) (params : List Nat) (results : List VTy) (body : List Inst) : Func :=
    { name, params, results, locals := [loc 0 .ptr, loc 1 .ptr, loc 2 b64, loc 3 .ptr], body }
  ({ funcs := [
      p "reads" [0] [b64] [.load 2 .w64 (at_ 0 8), .store .w64 (at_ 0) (lv 2), .ret [lv 2]],
      p "stores" [0, 1] [] [.store .w64 (at_ 1) (lv 0), .ret []],
      p "returns" [0] [.ptr] [.addr 3 (at_ 0 8), .ret [lv 3]],
      p "toExtern" [0] [] [.call .extern [] "host" [lv 0], .ret []],
      p "toPar" [0] [] [.par "thunk" (lv 0) (i64 4), .ret []],
      p "passesOn" [0, 1] [] [.addr 3 (at_ 0 8), .call .direct [] "stores" [lv 3, lv 1], .ret []],
      p "lends" [0, 1] [] [.mov 3 (lv 0), .call .direct [] "reads" [lv 3],
                           .call .direct [] "stores" [lv 1, lv 0], .ret []],
      p "unknown" [0] [] [.call .direct [] "nowhere" [lv 0], .ret []],
      p "clv$atomic$add" [0] [] [.load 2 .w64 (at_ 0), .ret []]] },
   [("reads", 0), ("stores", 1), ("returns", 1), ("toExtern", 1), ("toPar", 1), ("passesOn", 1),
    ("lends", 2), ("unknown", 1), ("clv$atomic$add", 1)])

/-- The parameters each function of `keptModule` may write through (or keeps): `reads`
stores into the block its parameter points to; `stores` writes through parameter 1 and
keeps parameter 0; `lends` hands parameter 0 to `reads` (written) and parameter 1 to the
kept position of `stores`. -/
def writtenWant : List (String × Nat) :=
  [("reads", 1), ("stores", 3), ("returns", 1), ("toExtern", 1), ("toPar", 1), ("passesOn", 3),
   ("lends", 3), ("unknown", 1), ("clv$atomic$add", 1)]

/-- A mutable local unbound on entry to a loop (written in one arm of a preceding `if`):
`checkLoopRel` once compared `opnd` on both sides (`undef == undef`) and bound both heads to a
shared `lphi`, accepting a loop that returned `7` on the input and `9` on the output. -/
def loopUnboundJoint : Case :=
  let ls := [loc 0 b64, loc 1 b64 true, loc 2 b1]
  let mk (k : Nat) : List Inst :=
    [.bin 2 .eq .w64 (lv 0) (i64 0),
     .ite (lv 2) [.mov 1 (i64 k)] [],
     .loop "head" [.ite (lv 2) [.ret [lv 1]] [], .mov 1 (i64 1), .br "head"]]
  { name := "unbound joint local at loop head", accept := false
    f := fn [0] [b64] ls (mk 7)
    g := fn [0] [b64] ls (mk 9) }

/-- A mutable pointer parameter overwritten with a local `alloca` in one branch: `regionScan`
once failed to treat parameters as non-region sources, assigning `roots[p] = some buf` and
routing the store through `p` into the local region instead of `world`, allowing the output to
drop the store to caller memory. -/
def paramReassignedToAlloca : Case :=
  let ls := [loc 0 .ptr true, loc 1 .ptr, loc 2 b1]
  { name := "mutable pointer param reassigned to alloca", accept := false
    f := fn [0, 2] [] ls
      [.alloca 1 16 8, .ite (lv 2) [.mov 0 (lv 1)] [], .store .w64 (at_ 0) (i64 42), .ret []]
    g := fn [0, 2] [] ls
      [.alloca 1 16 8, .ite (lv 2) [.mov 0 (lv 1)] [], .ret []] }

/-- Different-width cells at the same offset in two arms of an `if` (`w64` then, `w32` else):
`joinSide` once overwrote offset 0 with the narrower `w32` entry while keeping `clean = true`,
making a subsequent load of offset 4 fold to `0` even though the `then` arm wrote `1` there. -/
def joinCellWidthOverwrite : Case :=
  let ls := [loc 0 b1, loc 1 .ptr, loc 2 b32]
  { name := "join cell width overwrite keeps clean", accept := false
    f := fn [0] [b32] ls
      [.alloca 1 8 8,
       .ite (lv 0) [.store .w64 (at_ 1 0) (i64 (1 <<< 32))] [.store .w32 (at_ 1 0) (i32 0)],
       .load 2 .w32 (at_ 1 4), .ret [lv 2]]
    g := fn [0] [b32] ls [.ret [i32 0]] }

/-- Storing `w8` and loading `w1` on the output: `w1` and `w8` both have `bytes = 1`, so
`loadReg` once forwarded the `w8` value to a `w1` load even though the interpreter errors on
bytes above 1. -/
def storeW8LoadW1 : Case :=
  let b8 : VTy := .bv .w8
  let ls := [loc 0 b8, loc 1 .ptr, loc 2 b8]
  { name := "store w8 then load w1 on output", accept := false
    f := fn [0] [b8] ls [.alloca 1 8 8, .store .w8 (at_ 1) (lv 0), .load 2 .w8 (at_ 1), .ret [lv 2]]
    g := fn [0] [b8] ls [.alloca 1 8 8, .store .w8 (at_ 1) (lv 0), .load 2 .w1 (at_ 1), .ret [lv 2]] }

/-- Out-of-bounds load from a clean region on the output: `loadReg` once folded it to `0`
without checking bounds unless the destination was in `cert`. -/
def oobRegionLoad : Case :=
  let ls := [loc 1 .ptr, loc 2 b64]
  { name := "out-of-bounds load from clean region on output", accept := false
    f := fn [] [b64] ls [.ret [i64 0]]
    g := fn [] [b64] ls [.alloca 1 8 8, .load 2 .w64 (at_ 1 100), .ret [lv 2]] }

/-- Inlining replay with a colliding renaming base (`base = 0`): `replay` once failed to check
that `base + l.id` is disjoint from caller locals, letting the callee clobber caller local `0`. -/
def inlinedBaseCollision : Case :=
  let callee : Func := Func.mk "h" [0] [b64] [loc 0 b64 true]
    [.mov 0 (i64 99), .ret [lv 0]] none false none [] [] [] [] [] true false false false false false
  let m : Module := { funcs := [callee] }
  let ls := [loc 0 b64 true, loc 1 b64 true]
  { name := "inlining replay local base collision", accept := false
    hints := { module := some m, inlAlways := [(0, 0, 0)] }
    f := fn [0] [b64] ls [.call .direct [1] "h" [lv 0], .ret [lv 0]]
    g := fn [0] [b64] ls [.ret [i64 99]] }

/-- Inlining replay where a callee has an unused declared local `0 : bv1` and `base = 0`:
`funcLocalIds` once omitted unused `f.locals` entries, letting `expandInlined` append `0 : bv1`
to `f'.locals` and overwrite caller param `0 : bv8` in `tyMap`, making `0 < 2` fold to `1`. -/
def inlinedUnusedLocalCollision : Case :=
  let b8 : VTy := .bv .w8
  let callee : Func := Func.mk "h_dead" [2] [b64] [loc 0 b1, loc 2 b64]
    [.ret [lv 2]] none false none [] [] [] [] [] true false false false false false
  let m : Module := { funcs := [callee] }
  let ls := [loc 0 b8, loc 1 b64, loc 3 b1]
  { name := "inlining replay unused local type shadow", accept := false
    hints := { module := some m, inlBody := [(0, 0, 0)] }
    f := fn [0] [b1] ls
      [.call .direct [1] "h_dead" [i64 5], .bin 3 .ult .w8 (lv 0) (.imm .w8 2), .ret [lv 3]]
    g := fn [0] [b1] ls [.ret [.imm .w1 1]] }

def cases : List Case := [
  shadowCall true 0 true, shadowCall false 0 false, shadowCall true 1 false,
  shadowAlias true, shadowAlias false, shadowLoop true, shadowLoop false,
  keptCell .none, keptCell .cell, keptCell .half, keptCell .moving,
  shadowOtherCall 0 true, shadowOtherCall 1 false,
  shadowReadOnly 0 true, shadowReadOnly 1 false,
  shadowStaleLoop true false true, shadowStaleLoop false false false, shadowStaleLoop true true false,
  inlined (lv 0) 1 true, inlined (i64 0) 1 false, inlined (lv 0) 2 false,
  foldPrune, rangeGuard true 4 true, rangeGuard true 3 false, rangeGuard false 4 true,
  promoteLoop 8 true, promoteLoop 0 false, zeroFill false, zeroFill true,
  ghostLinear [7] true, ghostLinear [] false, linearFacts 5 true, linearFacts 4 false,
  decidedIte true true true true, decidedIte false false true true, decidedIte true false true false,
  decidedIte false true true false, decidedIte true true false false, decidedIte false false false false,
  decidedExit false false true, decidedExit false true false,
  invariantSlot, ghostObserved false, ghostObserved true, loopTemp,
  loopUnboundJoint, paramReassignedToAlloca, joinCellWidthOverwrite, storeW8LoadW1, oobRegionLoad,
  inlinedBaseCollision, inlinedUnusedLocalCollision,
  wrongConst, offByOne, storeOrder true false, storeOrder false true, cachedAcrossCall,
  loopCarried, trapReason, callArgs, oneArmTemp false, oneArmTemp true]

/-! ## The optimizer, validated strictly -/

def programs : List (String × String) := [
  ("folding, guards and loops", "
export fun guarded(i: U32, a: &Array<U64, 4>): U64 {
  var s = 0u64
  for (j in 0u32 until 4u32) { if (i < 4) { s = s +% a[i] } }
  s
}
export fun counted(n: U32): U32 {
  var x = 0u32
  for (i in 0u32 until n) { if (x < 1000) { x = x + 1 } }
  x
}"),
  ("scalar replacement and zero fills", "
fun touch(a: &mut Array<U64, 4>, stop: Bool): U64 {
  a[0] = a[0] + 1
  if (stop) { return a[0] }
  a[1] = a[0] + 7
  a[1]
}
export fun early(stop: Bool): U64 {
  var a = [0u64; 4]
  val r = touch(a, stop)
  r + a[0] + a[1]
}
export fun nested(): U64 {
  var a = [0u64; 4]
  for (i in 0u32 until 4u32) {
    for (j in 0u32 until 4u32) { a[i] = a[i] + j.toU64() }
  }
  a[0] + a[1] + a[2] + a[3]
}
export fun rolled(n: U32): U64 {
  var a = [0u64; 4]
  for (i in 0u32 until n) { a[1] = a[1] +% i.toU64() }
  a[1]
}"),
  ("a requires that calls (no ghost code for it)", "
fun small(x: U64): Bool = x < 100
fun half(x: U64): U64 requires small(x) && x != 7 = x / 2
export fun viaCall(x: U64): U64 = if (x < 100 && x != 7) { half(x) } else { 0 }"),
  -- clever-torture seed 285: inside the loop `i < 1` pins `i` to 0; the optimizer passes
  -- `0` to `g` and the validator's `0 + i` must fold to the same constant (`addZeroKeeps`)
  ("a path that pins a value read through `0 + x` (clever-torture seed 285)", "
fun g(n: U64): U64 = n *% 3u64
export fun pinned(a: U64): U64 {
  var h = 1u64
  for (i in a until 1u64) { h = g(0u64 +% i) }
  h
}")]

/-! ## The passes after the validator (`Flow.PostCheck`) -/

/-- `s = 0; for i in 0 until n { s = s + i }; return s`, the slot `s` (1) carried by the loop. -/
def carried : Func :=
  fn [0] [b64] [loc 0 b64, loc 1 b64 true, loc 2 b64 true, loc 3 b1, loc 4 b64]
    [.mov 1 (i64 0), .mov 2 (i64 0), .block "x" [.loop "l" (sumBody 1 2 3 4 "x" "l")], .ret [lv 1]]
where
  sumBody (s i t u : Nat) (x l : String) : List Inst :=
    [.bin t .uge .w64 (lv i) (lv 0), .brIf (lv t) x, .bin u .add .w64 (lv s) (lv i), .mov s (lv u),
     .bin i .add .w64 (lv i) (i64 1), .br l]

/-- `carried` with its loop versioned on `n <= 8`; the fast copy names the sum `s`, set to
`init` first if given. Issue #93 is `s = 11` with no `init`. -/
def versioned (s : Nat) (init : Option Operand := none) (tail : List Inst := []) : Func :=
  let body := carried.sumBody
  { carried with
    locals := carried.locals ++ [loc 10 b1, loc 11 b64 true, loc 13 b1, loc 14 b64]
    body := [.mov 1 (i64 0), .mov 2 (i64 0), .bin 10 .ule .w64 (lv 0) (i64 8),
      .ite (lv 10) ((init.map (Inst.mov s ·)).toList ++
          [.block "fx" [.loop "fl" (body s 2 13 14 "fx" "fl")]] ++ tail)
        [.block "x" [.loop "l" (body 1 2 3 4 "x" "l")]],
      .ret [lv 1]] }

def postCases : List (String × Func × Func × Bool) := [
  ("the same function", carried, carried, true),
  ("a versioned loop that shares its variables", carried, versioned 1, true),
  ("a partial sum added back", carried, versioned 11 (some (i64 0)) [.mov 1 (lv 11)], true),
  ("a renamed variable read before it is written (issue #93)", carried, versioned 11, false),
  ("a renamed variable whose result is lost", carried, versioned 11 (some (i64 0)), false),
  ("a temp read after the arm that writes it", carried,
    { carried with body := [.mov 1 (i64 0), .bin 3 .eq .w64 (lv 0) (i64 1),
        .ite (lv 3) [.bin 4 .add .w64 (lv 0) (i64 1)] [], .ret [lv 4]] }, false),
  ("a new trap", carried, { carried with body := [.trap .overflow 9] }, false),
  ("a new call", carried, { carried with body := .call .direct [] "g" [] :: carried.body }, false)]

/-! ## Removals shown again (`Validate.Recheck`)

What `verdict` calls re-derived must be true. The oracle is every value of an 8-bit `x`:
`p = x * k` and `t = p + c` behind their overflow checks (each left out in turn), then a guard on
`u = p + d` that the engine is said to have removed. -/

inductive Removed where
  /-- `u < p`: the overflow check of `u`. -/
  | wraps
  /-- `u < n`, as it is and as `(u >= n) == 0`, which is how a decided branch says it. -/
  | below (n : Nat)
  | undecided (n : Nat)
  deriving Repr

def recheckFunc (k c d : Nat) (mulOk addOk : Bool) (r : Removed) : Func × Func :=
  let i8 (n : Nat) : Operand := .imm .w8 n
  let b8 : VTy := .bv .w8
  let ls := [loc 0 b8, loc 1 b8, loc 2 b1, loc 3 b8, loc 4 b8, loc 5 b1, loc 6 b8, loc 7 b1, loc 8 b1]
  let pre : List Inst :=
    [.bin 1 .mulhiU .w8 (i8 k) (lv 0), .bin 2 .ne .w8 (lv 1) (i8 0)] ++
    (if mulOk then [grd 2 1 .overflow] else []) ++
    [.bin 3 .mul .w8 (i8 k) (lv 0), .bin 4 .add .w8 (lv 3) (i8 c), .bin 5 .ult .w8 (lv 4) (lv 3)] ++
    (if addOk then [grd 5 2 .overflow] else []) ++
    [.bin 6 .add .w8 (lv 3) (i8 d)]
  let cond : List Inst := match r with
    | .wraps => [.bin 8 .ult .w8 (lv 6) (lv 3)]
    | .below n => [.bin 8 .ult .w8 (lv 6) (i8 n)]
    | .undecided n => [.bin 7 .uge .w8 (lv 6) (i8 n), .bin 8 .eq .w1 (lv 7) (.imm .w1 0)]
  (fn [0] [b8] ls (pre ++ cond ++ [grd 8 9, .ret [lv 6]]), fn [0] [b8] ls (pre ++ cond ++ [.ret [lv 6]]))

/-- Does the removed guard fire for some `x` that passes the others? -/
def firesFor (k c d : Nat) (mulOk addOk : Bool) (r : Removed) : Bool :=
  (List.range 256).any fun x =>
    let p := x * k % 256
    let u := (p + d) % 256
    !(mulOk && x * k ≥ 256) && !(addOk && p + c ≥ 256) && match r with
      | .wraps => decide (p + d ≥ 256)
      | .below n | .undecided n => decide (u < n)

def recheckTest : IO (Nat × Nat) := do
  let mut total := 0
  let mut shown := 0
  for k in [1, 2, 3, 5, 7, 64, 85, 128, 255] do
    for c in [0, 1, 2, 3, 10, 200, 255] do
      for d in [0, 1, 2, 3, 4, 5, 11, 201, 255] do
        for (mulOk, addOk) in [(true, true), (true, false), (false, true), (false, false)] do
          for r in [Removed.wraps, .below 1, .below 2, .undecided 1, .undecided 2, .below 200, .undecided 200] do
            let (f, g) := recheckFunc k c d mulOk addOk r
            let v := Validate.verdict f f g { linSites := [9] }
            let what := s!"removal shown again (k {k}, c {c}, d {d}, checks {mulOk} {addOk}, {repr r})"
            check v.ok s!"{what}: rejected: {v.why}"
            check (v.linRechecked.length + v.linAssumed.length == 1) s!"{what}: not reported"
            total := total + 1
            unless v.linRechecked.isEmpty do
              shown := shown + 1
              check (!firesFor k c d mulOk addOk r) s!"{what}: the guard can fire"
  -- the ones of a signed window's bit index `5 i + j - 1` (lib/crypto, `window`)
  for d in [2, 3, 4, 5] do
    for r in [Removed.wraps, .below 1, .undecided 1] do
      let (f, g) := recheckFunc 5 1 d true true r
      check (!firesFor 5 1 d true true r) s!"window index, {repr r}: the oracle says it fires"
      check (Validate.verdict f f g { linSites := [9] }).linAssumed.isEmpty s!"window index {d}, {repr r}: only assumed"
  return (total, shown)

def main : IO Unit := do
  for c in cases do runCase c
  for (name, f, g, ok) in postCases do
    match PostCheck.check f g with
    | .ok _ => check ok s!"PostCheck: accepted {name}"
    | .error e => check (!ok) s!"PostCheck: rejected {name}: {e}"
  let (removals, shown) ← recheckTest
  -- the validator's and the optimizer's summaries of the same module, each its own code
  let (km, want) := keptModule
  let vk := Validate.keptParams km
  let ok := Optimize.keptParams km
  for (name, bits) in want do
    check (vk.get? name == some bits) s!"keptParams (validator): {name}: {vk.get? name}, expected {bits}"
    check (ok.get? name == some bits) s!"keptParams (optimizer): {name}: {ok.get? name}, expected {bits}"
  let vw := (Validate.paramUse km).written
  let ow := (Optimize.paramSets km).written
  for (name, bits) in writtenWant do
    check (vw.get? name == some bits) s!"written (validator): {name}: {vw.get? name}, expected {bits}"
    check (ow.get? name == some bits) s!"written (optimizer): {name}: {ow.get? name}, expected {bits}"
  -- verdict must check `e.locals == f.locals` for inlining validation
  let callee : Func := Func.mk "h" [0] [b64] [loc 0 b64, loc 1 b64]
    [.bin 1 .add .w64 (lv 0) (i64 1), .ret [lv 1]] none false none [] [] [] [] [] true false false false false false
  let mInl : Module := { funcs := [callee] }
  let f0 := fn [0] [b64] [loc 0 b64, loc 1 b64] [.call .direct [1] "h" [lv 0], .ret [lv 1]]
  let fInlBody : List Inst := [.mov 100 (lv 0),
    .block "inl_100_exit" [.bin 101 .add .w64 (lv 100) (i64 1), .mov 1 (lv 101), .br "inl_100_exit"],
    .ret [lv 1]]
  let fInlGood := fn [0] [b64] [loc 0 b64, loc 1 b64 true, { id := 100, name := "x0", ty := b64 }, { id := 101, name := "x1", ty := b64 }] fInlBody
  let fInlBadLocals := fn [0] [b64] [loc 0 b64, loc 1 b64 false, { id := 100, name := "x0", ty := b64 }, { id := 101, name := "x1", ty := b64 }] fInlBody
  let vGood := Validate.verdict f0 fInlGood fInlGood { module := some mInl, inlAlways := [(0, 100, 0)] }
  check (vGood.ok && vGood.inlining) s!"verdict rejected valid inlining: {vGood.why} / {vGood.inlWhy}"
  let vBadLoc := Validate.verdict f0 fInlBadLocals fInlBadLocals { module := some mInl, inlAlways := [(0, 100, 0)] }
  check (!vBadLoc.inlining) "verdict accepted inlining with mismatched locals"
  let mut fns := 0
  for (what, src) in programs do
    for wasm in [false, true] do
      let core ← match Driver.frontend src with
        | .ok c => pure c
        | .error e => throw (IO.userError s!"FAIL: {what}: {e}")
      let t := if wasm then Target.wasm else .c
      match Driver.buildFlow core t true [] { tvStrict := true } with
      | .ok b =>
        check (!b.linear.tv.isEmpty) s!"{what}: nothing validated"
        check (b.linear.tv.all fun v => v.ok && v.inlining) s!"{what}: verdict missing ok or inlining"
        fns := fns + b.linear.tv.length
      | .error e => throw (IO.userError s!"FAIL: {what} ({t}): {e}")
  IO.println s!"validator: {cases.length} rewrite cases ({(cases.filter (·.accept)).length} correct, {(cases.filter (!·.accept)).length} wrong), {fns} optimized functions validated strictly; {shown} of {removals} removals shown again, none that can fire: ok"
