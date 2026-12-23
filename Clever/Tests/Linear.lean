import Clever

/-!
# Tests of the linear fact engine (SPEC-v2 §1.12)

    lake env lean --run Clever/Tests/Linear.lean

1. The certificate checker accepts the certificates the search finds for 100 generated
   goals and rejects forged ones (a negative multiplier, a wrong sum, a tightening by a
   non-divisor, a final row with bound 0).
2. Each fact rule of §1.3 on edge values `{0, 1, 2^w−2, 2^w−1}` against the interpreter's
   arithmetic (redundant with `Linear/Lemmas.lean`; a guard against a mis-stated lemma).
3. Engine unit tests: Flow fragments and Clever programs with the guards that must go and
   the ones that must stay.
-/

open Clever Clever.Flow Clever.Flow.Linear

def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError s!"FAIL: {msg}")

/-! ## 1. Certificates -/

/-- Find and check a certificate (`none`: not refuted). -/
def certOf (hyps : Array LFact) : Option Cert :=
  match search hyps with
  | .refuted rows last => some (extractCert rows last)
  | .unknown _ => none

def x (i : Nat) : Lin := Lin.atom i
def k (n : Int) : Lin := Lin.ofInt n

/-- 100 goals with known refutations: bounds `xᵢ ≤ uᵢ`, `xᵢ ≥ 0` and a positive
combination that exceeds them, some needing integer tightening. -/
def goals : List (Array LFact) := (List.range 100).map fun i =>
  let n := 1 + i % 3
  let us : List Int := (List.range n).map fun j => ((i * 7 + j * 13) % 50 : Nat)
  let as : List Int := (List.range n).map fun j => (1 + (i + 3 * j) % 5 : Nat)
  let bounds := (List.range n).flatMap fun j =>
    [LFact.le (x j) (k us[j]!), LFact.le (k 0) (x j)]
  let total := (as.zip us).foldl (fun s (a, u) => s + a * u) 0
  let sum := ((List.range n).zip as).foldl (fun l (j, a) => l + (x j).scale a) (k 0)
  if i % 4 == 0 then
    -- parity: 2·x₀ = 2·x₁ + 1 has no integer solution (needs tightening)
    #[LFact.le ((x 0).scale 2) (((x 1).scale 2).addConst 1),
      LFact.le (((x 1).scale 2).addConst 1) ((x 0).scale 2)]
  else (bounds ++ [LFact.le (k (total + 1 + (i % 3 : Nat))) sum]).toArray

def certTests : IO Unit := do
  let mut n := 0
  for g in goals do
    let some c := certOf g | throw (IO.userError s!"FAIL: no refutation of {repr g}")
    let (dense, _) := densify g.toList
    check (Linear.check dense c) s!"checker rejects a found certificate for {repr g}"
    n := n + 1
  -- forged certificates over x ≤ 0, -x ≤ -1 (and variants)
  let h1 : List Linear.Fact := [{ coeffs := [1], bound := 0 }, { coeffs := [-1], bound := -1 }]
  check (Linear.check h1 [.hyp 0, .hyp 1, .comb 1 0 1 1]) "valid certificate rejected"
  check (!Linear.check h1 [.hyp 0, .hyp 1, .comb (-1) 0 1 1]) "negative multiplier accepted"
  check (!Linear.check h1 [.hyp 0, .hyp 1, .comb 2 0 1 1]) "wrong sum accepted"
  check (!Linear.check h1 [.hyp 0, .hyp 1, .comb 1 0 1 5]) "a step naming a missing row accepted"
  check (!Linear.check h1 [.hyp 2]) "a missing hypothesis accepted"
  let h2 : List Linear.Fact := [{ coeffs := [2], bound := 1 }, { coeffs := [-2], bound := -1 }]
  check (Linear.check h2 [.hyp 0, .tighten 0 2, .hyp 1, .tighten 2 2, .comb 1 1 1 3])
    "valid tightening rejected"
  check (!Linear.check h2 [.hyp 0, .tighten 0 3, .hyp 1, .tighten 2 3, .comb 1 1 1 3])
    "tightening by a non-divisor accepted"
  check (!Linear.check h2 [.hyp 0, .tighten 0 0]) "tightening by 0 accepted"
  let h3 : List Linear.Fact := [{ coeffs := [1], bound := 0 }, { coeffs := [-1], bound := 0 }]
  check (!Linear.check h3 [.hyp 0, .hyp 1, .comb 1 0 1 1]) "final row with bound 0 accepted"
  check (!Linear.check h1 []) "empty certificate accepted"
  -- a satisfiable set is not refuted
  check (certOf #[LFact.le (x 0) (k 5), LFact.le (k 5) (x 0)]).isNone "x = 5 refuted"
  IO.println s!"certificates: {n} found and checked, forged ones rejected"

/-! ## 2. Fact rules against the interpreter -/

def ruleTests : IO Unit := do
  let mut n := 0
  for w in [W.w8, W.w16, W.w32, W.w64] do
    let m := w.modulus
    let vals := [0, 1, m - 2, m - 1]
    for a in vals do
      for b in vals do
        let bin (op : BinOp) := Interp.binNat op w a b
        -- add: exact iff it fits; the checked-add guard `d ≥ a` is passed iff exact
        check ((a + b < m) == (bin .add == a + b)) s!"add {a} {b} at {w}"
        check ((bin .add ≥ a) == (a + b < m)) s!"checked add guard {a} {b} at {w}"
        if b ≤ a then check (bin .sub == a - b) s!"sub {a} {b} at {w}"
        check (bin .and ≤ a && bin .and ≤ b) s!"and {a} {b}"
        check (a ≤ bin .or && b ≤ bin .or) s!"or {a} {b}"
        check ((bin .ult == 1) == decide (a < b) && (bin .ule == 1) == decide (a ≤ b))
          s!"compare {a} {b}"
        n := n + 6
      for kk in [1, 3, 13] do
        let d := Interp.binNat .udiv w a kk
        check (kk * d ≤ a && a ≤ kk * d + kk - 1) s!"udiv {a} {kk}"
        let r := Interp.binNat .urem w a kk
        check (r ≤ kk - 1 && r ≤ a) s!"urem {a} {kk}"
        if kk < m then
          let h := Interp.binNat .mulhiU w a kk
          check (m * h ≤ a * kk && a * kk ≤ m * h + m - 1) s!"mulhi {a} {kk} at {w}"
          check ((h == 0) == (a * kk < m)) s!"checked mul guard {a} {kk} at {w}"
        n := n + 3
      for s in [0, 1, w.bits - 1] do
        let d := Interp.binNat .lshr w a s
        check (2 ^ s * d ≤ a && a ≤ 2 ^ s * d + 2 ^ s - 1) s!"lshr {a} {s} at {w}"
        if a * 2 ^ s < m then check (Interp.binNat .shl w a s == a * 2 ^ s) s!"shl {a} {s}"
        n := n + 2
  IO.println s!"fact rules: {n} edge cases agree with the interpreter"

/-! ## 3. The engine -/

def mkFn (name : String) (params : List (LocalId × VTy)) (locals : List (LocalId × VTy))
    (body : List Inst) (results : List VTy := []) : Func :=
  { name, params := params.map (·.1), results, body
    locals := (params ++ locals).map fun (id, ty) => { id, name := s!"l{id}", ty } }

def o (i : Nat) : Operand := .local i
def c64 (n : Nat) : Operand := .imm .w64 n

/-- Number of guards the engine removes from `f`. -/
def removed (f : Func) : Nat := (runFunc f).removed.length

def fragmentTests : IO Unit := do
  let i64 : VTy := .bv .w64
  let b1 : VTy := .bv .w1
  -- d := a + b wrapping, guard d < a: no fact, so it stays (exactness is not assumed)
  let addG := [Inst.bin 2 .add .w64 (o 0) (o 1), .bin 3 .ult .w64 (o 2) (o 0),
               .ite (o 3) [.trap .overflow 0] []]
  let f := mkFn "wrap" [(0, i64), (1, i64)] [(2, i64), (3, b1)] addG
  check (removed f == 0) "a +% b with no fact was treated as exact"
  -- with a ≤ 10 and b ≤ 10 assumed, the same guard goes
  let pre := [Inst.bin 4 .ule .w64 (o 0) (c64 10), .assume (o 4) "t",
              .bin 5 .ule .w64 (o 1) (c64 10), .assume (o 5) "t"]
  let g := mkFn "wrapOk" [(0, i64), (1, i64)] [(2, i64), (3, b1), (4, b1), (5, b1)] (pre ++ addG)
  check (removed g == 1) "a + b with a, b ≤ 10 kept its overflow guard"
  -- a fact about a value does not survive the slot being written: x := p; x < 8; x := q
  let slot := mkFn "slot" [(0, i64), (1, i64)] [(2, i64), (3, b1), (4, b1)]
    [.mov 2 (o 0), .bin 3 .ult .w64 (o 2) (c64 8), .assume (o 3) "t", .mov 2 (o 1),
     .bin 4 .uge .w64 (o 2) (c64 8), .ite (o 4) [.trap .outOfBounds 0] []]
  check (removed slot == 0) "a fact about an overwritten slot was used"
  -- a value reloaded after a call is a new atom
  let reload := mkFn "reload" [(0, .ptr)] [(1, i64), (2, b1), (3, i64), (4, b1)]
    [.load 1 .w64 { base := o 0 }, .bin 2 .ult .w64 (o 1) (c64 8), .assume (o 2) "t",
     .call .direct [] "other" [o 0],
     .load 3 .w64 { base := o 0 }, .bin 4 .uge .w64 (o 3) (c64 8),
     .ite (o 4) [.trap .outOfBounds 0] []]
  check (removed reload == 0) "a fact about a load survived a call"
  -- branches: after x < 8, `x < 9` is known and `x < 7` is not; an arm's fact is gone after it
  let dec (body : List Inst) : Nat := (runFunc (mkFn "dec" [(0, i64)]
    [(1, b1), (2, b1), (3, i64)] body)).decided
  let br (n : Nat) : List Inst := [.bin 2 .ult .w64 (o 0) (c64 n), .ite (o 2) [.mov 3 (c64 1)] [.mov 3 (c64 2)]]
  let lt8 : Inst := .bin 1 .ult .w64 (o 0) (c64 8)
  check (dec ([lt8, .assume (o 1) "t"] ++ br 9) == 1) "x < 9 was not decided after x < 8"
  check (dec ([lt8, .assume (o 1) "t"] ++ br 8) == 1) "x < 8 was not decided after x < 8"
  check (dec ([lt8, .assume (o 1) "t"] ++ br 7) == 0) "x < 7 was decided after x < 8"
  check (dec ([lt8, .ite (o 1) [.mov 3 (c64 0)] []] ++ br 9) == 0) "an arm's fact decided a branch after it"
  check (dec ([lt8, .ite (o 1) (br 9) (br 8)] ) == 2) "the arms of x < 8 did not decide x < 9 and x < 8"
  -- a certificate the checker rejects would be an internal error: none here
  check (runFunc g).errors.isEmpty "internal errors"
  IO.println "engine fragments: ok"

/-- Programs: `(function, expected trap sites in its optimized C body)`; `none` means at
least one must stay. -/
def programTests : IO Unit := do
  let src :=
    -- §1.1: one precondition, no check in the loop
    "inline fun ends(r: &Array<U64, 13>): U64 = r[0] +% r[12]\n" ++
    "fun scaleAll(s: &Slice<U64>, pend: U64, m: U64): U64\n" ++
    "  requires pend <= s.len && 13 * m <= s.len - pend\n" ++
    "{\n  var acc = 0u64\n" ++
    "  for (i in 0u64 until m) { acc = acc +% ends(s.sub(pend + 13 * i, 13)) }\n  acc\n}\n" ++
    -- off-by-one twin: a 14-element view needs 13 m + 1 elements
    "inline fun ends14(r: &Array<U64, 14>): U64 = r[0] +% r[13]\n" ++
    "fun scaleOver(s: &Slice<U64>, pend: U64, m: U64): U64\n" ++
    "  requires pend <= s.len && 13 * m <= s.len - pend\n" ++
    "{\n  var acc = 0u64\n" ++
    "  for (i in 0u64 until m) { acc = acc +% ends14(s.sub(pend + 13 * i, 14)) }\n  acc\n}\n" ++
    -- i < m against i <= m
    "fun upTo(s: &Slice<U64>, m: U64): U64\n  requires m < s.len\n{\n" ++
    "  var t = 0u64\n  for (i in 0u64 until m + 1) { t = t +% s[i] }\n  t\n}\n" ++
    "fun upToOver(s: &Slice<U64>, m: U64): U64\n  requires m <= s.len\n{\n" ++
    "  var t = 0u64\n  for (i in 0u64 until m + 1) { t = t +% s[i] }\n  t\n}\n" ++
    -- a fact from inside a loop body is not a fact after it
    "export fun afterLoop(a: &Array<U64, 8>, n: U64): U64 {\n" ++
    "  var t = 0u64\n  for (i in 0u64 until n) { if (n < 8) { t = 1 } }\n  a[n] +% t\n}\n" ++
    -- a fact from inside an arm is not a fact after it
    "export fun afterArm(a: &Array<U64, 8>, n: U64): U64 {\n" ++
    "  var t = 0u64\n  if (n < 8) { t = 1 }\n  a[n] +% t\n}\n" ++
    -- nor are the definition axioms of a term over a form exact only in the arm: `7 - p`
    -- (an audit found `x <= 7 - p, x >= 0` proving `p <= 7` after the `if`)
    "export fun axiomArm(a: &Array<U64, 8>, p: U64): U64 {\n" ++
    "  var t = 0u64\n  if (p <= 7) { t = (7 - p) % 4 }\n  t +% a[p]\n}\n" ++
    "export fun carryArm(a: &Array<U64, 8>, p: U64): U64 {\n" ++
    "  var t = 0u64\n  if (p <= 7) { val (x, _) = addCarry(7 - p, 0, false)\n t = x }\n" ++
    "  t +% a[p]\n}\n" ++
    -- paths: three joins (8 paths) keep k ≤ 7; four (16) are weakened
    "export fun paths8(a: &Array<U64, 64>, c0: Bool, c1: Bool, c2: Bool): U64 {\n" ++
    "  var k = 0u64\n  if (c0) { k = k + 1 }\n  if (c1) { k = k + 2 }\n  if (c2) { k = k + 4 }\n" ++
    "  a[k + 56]\n}\n" ++
    "export fun paths16(a: &Array<U64, 64>, c0: Bool, c1: Bool, c2: Bool, c3: Bool): U64 {\n" ++
    "  var k = 0u64\n  if (c0) { k = k + 1 }\n  if (c1) { k = k + 2 }\n  if (c2) { k = k + 4 }\n" ++
    "  if (c3) { k = k + 8 }\n  a[k + 48]\n}\n" ++
    -- T2: j = 2 i in the loop
    "fun evens(a: &Array<U64, 8>, n: U64): U64\n  requires n <= 4\n{\n" ++
    "  var t = 0u64\n  var j = 0u64\n" ++
    "  for (i in 0u64 until n) { t = t +% a[j]; j = j + 2 }\n  t\n}\n" ++
    -- T2 fails consecution for the upper bound: j advances by 2 twice per iteration
    "fun twice(a: &Array<U64, 8>, n: U64): U64\n  requires n <= 4\n{\n" ++
    "  var t = 0u64\n  var j = 0u64\n" ++
    "  for (i in 0u64 until n) { t = t +% a[j]; j = j + 2; j = j + 2 }\n  t\n}\n" ++
    -- T1: k < 8 is preserved by halving, not by incrementing
    "export fun halves(a: &Array<U64, 8>, x: U64, n: U64): U64 {\n" ++
    "  var k = x\n  if (k >= 8) { return 0 }\n  var t = 0u64\n" ++
    "  for (i in 0u64 until n) { t = t +% a[k]; k = k / 2 }\n  t\n}\n" ++
    "export fun grows(a: &Array<U64, 8>, x: U64, n: U64): U64 {\n" ++
    "  var k = x\n  if (k >= 8) { return 0 }\n  var t = 0u64\n" ++
    "  for (i in 0u64 until n) { t = t +% a[k]; k = k + 1 }\n  t\n}\n" ++
    -- a requires clause with a wrapping operation gives no fact
    "fun wrapReq(a: &Array<U64, 8>, x: U64): U64\n  requires x +% 1 <= 8\n{ a[x] }\n" ++
    "fun exactReq(a: &Array<U64, 8>, x: U64): U64\n  requires x + 1 <= 8\n{ a[x] }\n" ++
    "export fun use(s: &Slice<U64>, a: &Array<U64, 8>, m: U64, x: U64): U64 =\n" ++
    "  scaleAll(s, 0, m) +% scaleOver(s, 0, m) +% upTo(s, m) +% upToOver(s, m) +% evens(a, m) +%\n" ++
    "  twice(a, m) +% wrapReq(a, x) +% exactReq(a, x)\n"
  let .ok core := Clever.Driver.frontend src | throw (IO.userError "frontend failed")
  let .ok built := Clever.Driver.buildFlow core .c | throw (IO.userError "C pipeline failed")
  let traps (name : String) : Nat :=
    ((built.module.findFunc? name).map fun f => (Optimize.trapSites f.body).length).getD 999
  let expect : List (String × Option Nat) := [
    ("scaleAll$impl", some 0), ("scaleOver$impl", none), ("upTo$impl", some 0),
    ("upToOver$impl", none), ("afterLoop", none), ("afterArm", none), ("axiomArm", none),
    ("carryArm", none), ("paths8", some 0),
    ("paths16", none), ("evens$impl", some 0), ("twice$impl", none), ("halves", some 0),
    ("grows", none), ("wrapReq$impl", none), ("exactReq$impl", some 0)]
  for (f, e) in expect do
    match e with
    | some n => check (traps f == n) s!"{f}: {traps f} trap sites left, expected {n}"
    | none => check (traps f ≥ 1) s!"{f}: every check was removed, one must stay"
  check built.linear.errors.isEmpty "internal errors"
  -- the removals do not change results: interpreter on the optimized module against the
  -- reference module, on inputs that reach the edges
  let .ok raw := Lower.lowerProgram core | throw (IO.userError "raw lowering failed")
  let arr (xs : List Nat) : ByteArray :=
    xs.foldl (fun b x => (List.range 8).foldl (fun b k => b.push (UInt8.ofNat (x >>> (8 * k)))) b)
      ByteArray.empty
  let mem := arr (List.range 64)
  let same (a b : Except String (Interp.Outcome × ByteArray)) : Bool := match a, b with
    | .ok (.returned x, _), .ok (.returned y, _) => x == y
    | .ok (.trapped _, _), .ok (.trapped _, _) => true
    | _, _ => false
  let mut n := 0
  let u (v : Nat) : Interp.Val := .bv .w64 v
  let bo (v : Nat) : Interp.Val := .bv .w1 v
  let runs : List (String × List Interp.Val) :=
    [("afterLoop", [u 7]), ("afterLoop", [u 8]), ("afterLoop", [u 3]),
     ("afterArm", [u 7]), ("afterArm", [u 8]), ("afterArm", [u 100]),
     ("axiomArm", [u 3]), ("axiomArm", [u 8]), ("axiomArm", [u 1000]),
     ("carryArm", [u 3]), ("carryArm", [u 8]), ("carryArm", [u 1000]),
     ("paths8", [bo 1, bo 1, bo 1]), ("paths8", [bo 0, bo 1, bo 0]),
     ("paths16", [bo 1, bo 0, bo 1, bo 1]), ("paths16", [bo 1, bo 1, bo 1, bo 1]),
     ("halves", [u 5, u 9]), ("halves", [u 7, u 0]), ("halves", [u 9, u 3]),
     ("grows", [u 5, u 2]), ("grows", [u 5, u 4]), ("grows", [u 0, u 9])]
  for (f, args) in runs do
    let vals : List Interp.Val := .ptr 0 :: args
    check (same (Interp.callFunc raw f vals mem) (Interp.callFunc built.module f vals mem))
      s!"{f} {repr args}: optimized result differs"
    n := n + 1
  IO.println s!"engine programs: {expect.length} functions as expected, {n} runs agree"

/-- SPEC-v2 §5.3/§5.5: the measure check of a `while` whose measure provably decreases at
the back edge goes; the others stay. -/
def whileTests : IO Unit := do
  let src :=
    -- the counting loop: no trap site at all (`n - i` and `i + 1` under `i < n`, the
    -- measure through the probe)
    "export fun up(n: U64): U64 {\n  var i = 0u64\n" ++
    "  while (i < n) decreases (n - i) { i = i + 1 }\n  i\n}\n" ++
    -- `n - i'` is exact only under the next condition `i' < n`: the measure check goes, the
    -- overflow check of `i + 5` stays
    "export fun up5(n: U64): U64 {\n  var i = 0u64\n" ++
    "  while (i < n) decreases (n - i) { i = i + 5 }\n  i\n}\n" ++
    -- a step that may be 0: the measure check stays
    "export fun stuck(n: U64, step: U64): U64 {\n  var i = 0u64\n" ++
    "  while (i < n) decreases (n - i) { i = i + step }\n  i\n}\n" ++
    -- halving: x / 2 < x when x > 0
    "export fun halve(x0: U64): U64 {\n  var x = x0\n  var k = 0u64\n" ++
    "  while (x > 0) decreases (x) { x = x / 2; k = k +% 1 }\n  k\n}\n" ++
    -- a break and a decrease on one path only: the other path keeps the check
    "export fun onePath(n: U64, c: Bool): U64 {\n  var i = 0u64\n" ++
    "  while (i < n) decreases (n - i) { if (c) { i = i + 1 } }\n  i\n}\n" ++
    "export fun brk(n: U64, stop: U64): U64 {\n  var i = 0u64\n" ++
    "  while (i < n) decreases (n - i) { if (i == stop) { break }; i = i + 1 }\n  i\n}\n" ++
    -- a measure read from memory is not probed: the check stays
    "export fun mem(a: &Array<U64, 4>, n: U64): U64 {\n  var i = 0u64\n" ++
    "  while (i < n) decreases (a[0] -% i) { i = i + 1 }\n  i\n}\n"
  let .ok core := Clever.Driver.frontend src | throw (IO.userError "frontend failed")
  let .ok built := Clever.Driver.buildFlow core .c | throw (IO.userError "C pipeline failed")
  let sites (name : String) : List TrapReason :=
    ((built.module.findFunc? name).map fun f => Optimize.trapSites f.body).getD []
  let measures (name : String) : Nat := ((sites name).filter (· == .measure)).length
  check ((sites "up").length == 0) s!"up: {(sites "up").length} trap sites left, expected none"
  check (measures "up5" == 0 && (sites "up5").length == 1) "up5: only `i + 5` may stay"
  check (measures "stuck" == 1) "stuck: the measure check must stay"
  check (measures "halve" == 0) "halve: the measure check must go"
  check (measures "onePath" == 1) "onePath: the measure check must stay"
  check (measures "brk" == 0) "brk: the measure check must go"
  check (measures "mem" == 1) "mem: a measure with a load is not probed"
  check built.linear.errors.isEmpty "internal errors"
  -- no probe survives into the optimized code
  let rec probes : List Inst → Nat
    | [] => 0
    | i :: is => probes is + match i with
      | .block l b => (if Linear.isMeasureProbe l then 1 else 0) + probes b
      | .loop _ b => probes b
      | .ite _ t e => probes t + probes e
      | _ => 0
  check (built.module.funcs.all fun f => probes f.body == 0) "a measure probe was left"
  -- the removals change no result: the optimized module against the reference one
  let .ok raw := Lower.lowerProgram core | throw (IO.userError "raw lowering failed")
  let mem := ByteArray.mk (Array.replicate 64 (0 : UInt8)) |>.set! 0 10
  let same (a b : Except String (Interp.Outcome × ByteArray)) : Bool := match a, b with
    | .ok (.returned x, _), .ok (.returned y, _) => x == y
    | .ok (.trapped r, _), .ok (.trapped r', _) => r == r'
    | _, _ => false
  let u (v : Nat) : Interp.Val := .bv .w64 v
  let bo (v : Nat) : Interp.Val := .bv .w1 v
  let max := 2 ^ 64 - 1
  let runs : List (String × List Interp.Val) :=
    [("up", [u 0]), ("up", [u 7]), ("up5", [u 12]), ("up5", [u 0]),
     ("stuck", [u 9, u 2]), ("stuck", [u 9, u 0]), ("halve", [u 0]), ("halve", [u max]),
     ("onePath", [u 3, bo 1]), ("onePath", [u 3, bo 0]), ("brk", [u 9, u 4]),
     ("brk", [u 9, u 99]), ("mem", [u 3]), ("mem", [u 30])]
  let mut n := 0
  for (f, args) in runs do
    let vals : List Interp.Val := if f == "mem" then .ptr 0 :: args else args
    check (same (Interp.callFunc raw f vals mem) (Interp.callFunc built.module f vals mem))
      s!"{f} {repr args}: optimized result differs"
    n := n + 1
  IO.println s!"while loops: measure checks as expected, {n} runs agree"

/-- Compound `&&`, `||`, `!`, long chains, and `.w1` bitwise `and`/`or` in `assume`. -/
def compoundCondTests : IO Unit := do
  -- 1. Hand-built Flow IR: `assume (c1 && c2)` via `.bin .and .w1` eliminates both guards
  let i64 : VTy := .bv .w64
  let b1 : VTy := .bv .w1
  let asmAnd := mkFn "asmAnd" [(0, i64), (1, i64), (2, i64)]
    [(3, b1), (4, b1), (5, b1), (6, b1), (7, b1)]
    [.bin 3 .ult .w64 (o 0) (o 2),
     .bin 4 .ult .w64 (o 1) (o 2),
     .bin 5 .and .w1 (o 3) (o 4),
     .assume (o 5) "compound-assume",
     .bin 6 .uge .w64 (o 0) (o 2), .ite (o 6) [.trap .outOfBounds 0] [],
     .bin 7 .uge .w64 (o 1) (o 2), .ite (o 7) [.trap .outOfBounds 1] []]
  check (removed asmAnd == 2) s!"assume (c1 && c2) removed {removed asmAnd} guards, expected 2"
  -- 2. Source-level `&&`, `||`, `!`, `while`, long chains, and trapping twins (with TV strict!)
  let src :=
    "export fun andTwo(a: &Slice<U64>, i: U64, j: U64): U64 =\n" ++
    "  if (i < a.len && j < a.len) { a[i] +% a[j] } else { 0u64 }\n" ++
    "export fun orRet(a: &Slice<U64>, i: U64, j: U64): U64 {\n" ++
    "  if (i >= a.len || j >= a.len) { return 0u64 }\n  a[i] +% a[j]\n}\n" ++
    "export fun orRead(b: &Slice<U8>, i: U64): U8 {\n" ++
    "  if (i >= b.len || b[i] == 0u8) { return 0u8 }\n  b[i]\n}\n" ++
    "export fun demorgan(a: &Slice<U64>, i: U64, j: U64): U64 =\n" ++
    "  if (!(i >= a.len || j >= a.len)) { a[i] +% a[j] } else { 0u64 }\n" ++
    "export fun whileAnd(b: &Slice<U8>, i: U64, e: U64): U64 {\n" ++
    "  var k = i\n" ++
    "  while (k < e && k < b.len) decreases (b.len - k) {\n" ++
    "    if (b[k] == 10u8) { break }\n    k = k + 1u64\n  }\n  k\n}\n" ++
    "export fun longAnd(a: &Array<U64, 8>, i0: U64, i1: U64, i2: U64, i3: U64, i4: U64, i5: U64, i6: U64, i7: U64, i8: U64, i9: U64): U64 =\n" ++
    "  if (i0 < 8 && i1 < 8 && i2 < 8 && i3 < 8 && i4 < 8 && i5 < 8 && i6 < 8 && i7 < 8 && i8 < 8 && i9 < 8) {\n" ++
    "    a[i0] +% a[i4] +% a[i9]\n  } else { 0u64 }\n" ++
    "export fun longOr(a: &Array<U64, 8>, i0: U64, i1: U64, i2: U64, i3: U64, i4: U64, i5: U64, i6: U64, i7: U64, i8: U64, i9: U64): U64 {\n" ++
    "  if (i0 >= 8 || i1 >= 8 || i2 >= 8 || i3 >= 8 || i4 >= 8 || i5 >= 8 || i6 >= 8 || i7 >= 8 || i8 >= 8 || i9 >= 8) { return 0u64 }\n" ++
    "  a[i0] +% a[i4] +% a[i9]\n}\n" ++
    "export fun badOr(a: &Array<U64, 8>, i: U64, j: U64): U64 =\n" ++
    "  if (i < 8 || j < 8) { a[i] } else { 0u64 }\n" ++
    "export fun badAnd(a: &Array<U64, 8>, i: U64, j: U64): U64 =\n" ++
    "  if (i < 8 && j < 9) { a[i] +% a[j] } else { 0u64 }\n" ++
    "export fun badEarlyAnd(a: &Array<U64, 8>, i: U64, j: U64): U64 {\n" ++
    "  if (i >= 8 && j >= 8) { return 0u64 }\n  a[i]\n}\n"
  let .ok core := Clever.Driver.frontend src | throw (IO.userError "compound frontend failed")
  let .ok built := Clever.Driver.buildFlow core .c true [] { tvStrict := true }
    | throw (IO.userError "compound C pipeline (tvStrict) failed")
  let traps (name : String) : Nat :=
    ((built.module.findFunc? name).map fun f => (Optimize.trapSites f.body).length).getD 999
  for f in ["andTwo", "orRet", "orRead", "demorgan", "whileAnd", "longAnd", "longOr"] do
    check (traps f == 0) s!"{f}: {traps f} trap sites left, expected 0"
  for f in ["badOr", "badAnd", "badEarlyAnd"] do
    check (traps f ≥ 1) s!"{f}: trap site was unsoundly removed"
  check built.linear.errors.isEmpty "compound internal errors"
  -- Interpreter agreement on safe and trapping inputs
  let .ok raw := Lower.lowerProgram core | throw (IO.userError "compound raw lowering failed")
  let mem := ByteArray.mk (Array.replicate 64 (7 : UInt8))
  let same (a b : Except String (Interp.Outcome × ByteArray)) : Bool := match a, b with
    | .ok (.returned x, _), .ok (.returned y, _) => x == y
    | .ok (.trapped _, _), .ok (.trapped _, _) => true
    | _, _ => false
  let u (v : Nat) : Interp.Val := .bv .w64 v
  for (f, args) in [
      ("andTwo", [.ptr 0, u 4, u 1, u 3]), ("andTwo", [.ptr 0, u 4, u 1, u 4]),
      ("orRet", [.ptr 0, u 4, u 0, u 3]), ("orRet", [.ptr 0, u 4, u 4, u 1]),
      ("demorgan", [.ptr 0, u 4, u 2, u 3]), ("demorgan", [.ptr 0, u 4, u 2, u 9]),
      ("badOr", [.ptr 0, u 8, u 1]), ("badOr", [.ptr 0, u 1, u 8]),
      ("badAnd", [.ptr 0, u 1, u 8]), ("badEarlyAnd", [.ptr 0, u 8, u 1])] do
    check (same (Interp.callFunc raw f args mem) (Interp.callFunc built.module f args mem))
      s!"compound {f} {repr args}: optimized result differs"
  IO.println "compound &&/||/! conditions: ok"

/-- Decided branches leave no check that goes without them: a loop of 8 unrolled steps whose last
exit always runs (what follows it is dead code with a guard in it), with the phase on and off
(off, the arms that do not run stay, and so must be walked). -/
def decideTests : IO Unit := do
  let src :=
    "export fun matchLen(src: &Bytes, a: U64, b: U64, max: U64): U64 {\n" ++
    "  if (a >= b || b > src.len || max > src.len - b) { return 0u64 }\n  var k = 0u64\n" ++
    "  for (it in 0u64 until (max >> 3) + 1u64) {\n" ++
    "    if (k > max || max - k < 8u64) { break }\n" ++
    "    val x = src.loadLe64(a + k) ^ src.loadLe64(b + k)\n" ++
    "    if (x != 0u64) { return k + (ctz(x).toU64() >> 3) }\n    k = k + 8u64\n  }\n" ++
    "  for (j in 0u64 until 8u64) {\n" ++
    "    if (k >= max || src[a + k] != src[b + k]) { break }\n    k = k + 1u64\n  }\n  k\n}\n"
  let core ← match Driver.frontend src with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"FAIL: decided branches: {e}")
  for off in [[], ["decide"]] do
    match Driver.buildFlow core .c true [] { tvStrict := true, off } with
    | .ok b =>
      let left := (b.module.funcs.flatMap fun f => Optimize.trapSites f.body).length
      check (left == 0) s!"matchLen keeps {left} checks (off: {off})"
    | .error e => throw (IO.userError s!"FAIL: decided branches: {e}")
  IO.println "decided branches keep no check: ok"

def main : IO Unit := do
  certTests
  decideTests
  ruleTests
  fragmentTests
  programTests
  whileTests
  compoundCondTests
  IO.println "linear engine tests: ALL OK"
