import Clever.Flow.IR
import Clever.Flow.Interp

/-!
# Clever.Flow.SwitchFold — `if (x == c1) .. else if (x == c2) ..` chains as one `switch`

A chain of four or more tests of one local `x` against constants, each in the `else` of the
one before, becomes `switch x w [(K1, A1), (K2, A2), ..] D`: one O(1) dispatch (a C `switch`,
a wasm `br_table`) instead of a chain of nested `if`s as deep as the number of cases. Lower
emits such chains for an integer `when (x) { 1, 2 -> A; 3 -> B; .. else -> D }` (SPEC-v3
§1.1) and for a hand-written `if`/`else if` ladder.

A test is the code that computes its condition (its *prefix*) and the `ite`:

```
t := eq_w x k                                  -- `x == k`
t1 := eq_w x k1; ite t1 [o := 1] [t2 := eq_w x k2; o := t2]   -- `x == k1 || x == k2`
```

The prefix is evaluated symbolically (`evalPre`): every boolean local it writes is `x ∈ K` for
a set of constants `K`, `lo ≤ x ≤ hi` (an unsigned comparison with a constant, or `&&` of
two), or a constant (a constant computed first, as in `x == (K +% 1).truncU8()`, counts); an interval of at most 256 values is the set of its values, so
`op >= 16 && op <= 19 || op == 224` is a test too. A test whose condition is `x ∈ K` is the arm `(K, then)`
of the switch, and its `else` is the next test. What follows an `ite` in the `else` branch
(Lower's `outer := inner` of a value `when`, one per component of a tuple) is pushed into both of its arms
(`ite c T E; P = ite c (T; P) (E; P)`), so each level is again "prefix, `ite`".

The rewrite drops the prefixes. It is done only when every local a prefix writes is read
nowhere but in the prefixes and conditions of the chain (counted over the whole function),
and no prefix writes `x`: then the tests see the same `x` the switch reads, and nothing else
sees the dropped locals. The `switch` picks the first arm whose keys hold `x` (`Inst.pick`),
which is the first test of the chain that holds. Keys taken by an earlier arm are dropped
from later ones (switch keys are distinct).
-/

namespace Clever.Flow.SwitchFold

/-- What a prefix computes for a local: a boolean, or a constant number. -/
inductive BV where
  /-- `x ∈ ks`, `x` read at width `w`. -/
  | inSet (x : LocalId) (w : W) (ks : List Nat)
  /-- `lo ≤ x ≤ hi` (unsigned), an interval of more than 256 values. -/
  | rng (x : LocalId) (w : W) (lo hi : Nat)
  | const (b : Bool)
  /-- The number `n` (wider than one bit), as conversions and arithmetic of constants compute
  it (`(K +% 1).truncU8()`: this pass runs before constant folding). -/
  | num (n : Nat)
  deriving BEq, Inhabited

/-- The largest interval kept as a set of keys. -/
def maxSpan : Nat := 256

/-- `lo ≤ x ≤ hi`: a set of keys when it has at most `maxSpan` values. -/
def BV.range (x : LocalId) (w : W) (lo hi : Nat) : BV :=
  if hi < lo then .const false
  else if hi - lo < maxSpan then .inSet x w (List.range' lo (hi - lo + 1))
  else .rng x w lo hi

/-- `a || b`. -/
def BV.or : BV → BV → Option BV
  | .inSet x w a, .inSet y w' b =>
    if x == y && w == w' then some (.inSet x w (a ++ b.filter (!a.contains ·))) else none
  | .const true, _ | _, .const true => some (.const true)
  | .const false, v | v, .const false => some v
  | _, _ => none

/-- `a && b`. -/
def BV.and : BV → BV → Option BV
  | .inSet x w a, .inSet y w' b =>
    if x == y && w == w' then some (.inSet x w (a.filter b.contains)) else none
  | .inSet x w a, .rng y w' lo hi | .rng y w' lo hi, .inSet x w a =>
    if x == y && w == w' then some (.inSet x w (a.filter fun k => lo ≤ k && k ≤ hi)) else none
  | .rng x w lo hi, .rng y w' lo' hi' =>
    if x == y && w == w' then some (BV.range x w (max lo lo') (min hi hi')) else none
  | .const false, _ | _, .const false => some (.const false)
  | .const true, v | v, .const true => some v
  | _, _ => none

/-- `x op k` for an unsigned comparison or `==` (`k op x` is passed swapped). -/
def cmpBV (op : BinOp) (x : LocalId) (w : W) (k : Nat) : Option BV :=
  let top := 2 ^ w.bits - 1
  match op with
  | .eq => some (.inSet x w [k])
  | .ult => some (if k == 0 then .const false else BV.range x w 0 (k - 1))
  | .ule => some (BV.range x w 0 k)
  | .ugt => some (BV.range x w (k + 1) top)
  | .uge => some (BV.range x w k top)
  | _ => none

abbrev Env := List (LocalId × BV)

def opBV (env : Env) : Operand → Option BV
  | .local t => env.lookup t
  | .imm _ n => some (.const (n != 0))

/-- The number an operand holds, when the prefix makes it a constant. -/
def opNum (env : Env) : Operand → Option Nat
  | .local t => match env.lookup t with
    | some (.num n) => some n
    | _ => none
  | .imm _ n => some n

/-- `k op x` is `x (swapOp op) k`. -/
def swapOp : BinOp → Option BinOp
  | .eq => some .eq
  | .ult => some .ugt | .ule => some .uge
  | .ugt => some .ult | .uge => some .ule
  | _ => none

/-- Wrapping arithmetic on numbers wider than one bit, as `K +% 1` computes one. -/
def isArith : BinOp → Bool
  | .add | .sub | .mul | .and | .or | .xor | .shl | .lshr => true
  | _ => false

/-- A comparison of `a` with `b`, one of them a local the prefix does not know and the other
a constant. -/
def cmpOps (env : Env) (op : BinOp) (w : W) (a b : Operand) : Option BV :=
  match opNum env a, opNum env b with
  | none, some k => match a with
    | .local x => cmpBV op x w k
    | _ => none
  | some k, none => match b with
    | .local x => do cmpBV (← swapOp op) x w k
    | _ => none
  | _, _ => none

/-- The values of the locals `xs` writes, if `xs` is a prefix: comparisons of a local with a
constant, conversions and arithmetic of constants, `or` at `bv 1`, `mov` of such values, and `ite`s on such conditions whose arms
are prefixes writing the same locals. -/
partial def evalPre (env : Env) : List Inst → Option Env
  | [] => some env
  | i :: rest => do
    let env ← match i with
      | .bin d .or .w1 a b => do some ((d, ← (← opBV env a).or (← opBV env b)) :: env)
      | .bin d .and .w1 a b => do some ((d, ← (← opBV env a).and (← opBV env b)) :: env)
      | .bin d op w a b =>
        if w != .w1 && isArith op then do
          some ((d, .num (Interp.binNat op w (← opNum env a) (← opNum env b))) :: env)
        else do some ((d, ← cmpOps env op w a b) :: env)
      | .trunc d _ to a => do some ((d, .num ((← opNum env a) % 2 ^ to.bits)) :: env)
      | .zext d _ _ a => do some ((d, .num (← opNum env a)) :: env)
      | .mov d (.imm w n) => some ((d, if w == .w1 then .const (n != 0) else .num n) :: env)
      | .mov d a => do some ((d, ← opBV env a) :: env)
      | .ite c t e => do
        let cv ← opBV env c
        let et ← evalPre env t
        let ee ← evalPre env e
        let wt := (writes t).eraseDups
        let we := (writes e).eraseDups
        -- a local only one arm writes has no known value after the `ite`
        let env := env.filter fun (y, _) => !wt.contains y && !we.contains y
        (wt.filter we.contains).foldlM (fun env d => do
          let vt ← et.lookup d
          let ve ← ee.lookup d
          let v ← match cv, vt with
            | .const true, _ => some vt
            | .const false, _ => some ve
            | _, _ =>
              if vt == ve then some vt
              -- `c ? true : ve` is `c || ve`, `c ? vt : false` is `c && vt`
              else if vt == .const true then cv.or ve
              else if ve == .const false then cv.and vt
              else none
          some ((d, v) :: env)) env
      | _ => none
    evalPre env rest

/-- One test of a chain: its keys, its arm, and the code it drops (the prefix and the
condition local). -/
structure Level where
  keys : List Nat
  arm : List Inst
  pre : List Inst
  cond : LocalId

/-- In `ms`, the `mov`s after `a := _`: the first `c := a`, as `c` and the `mov`s without it,
when `c := _` can move to the front (the `mov`s before it neither mention `c` nor write `a`). -/
def forward (a : LocalId) (pre : List Inst) : List Inst → Option (LocalId × List Inst)
  | .mov c y :: rest =>
    if y == .local a then
      if c != a && pre.all (fun i => match i with
          | .mov d z => d != c && z != .local c
          | _ => false) then some (c, pre.reverse ++ rest) else none
    else if c == a then none
    else forward a (.mov c y :: pre) rest
  | _ => none

/-- `a := b; ..; c := a` is `c := b; ..` when `a` is read nowhere else in the function (`total`
counts the reads of the whole body): the `outer := inner` copies a value `when` leaves after
each level (one per component of a tuple) collapse to one set, so pushing them into the arms
adds one set to each arm instead of one per enclosing level. `fuel`: the length of the list. -/
def squash (total : Std.HashMap LocalId Nat) : Nat → List Inst → List Inst
  | fuel + 1, .mov a b :: rest =>
    match if b != .local a && total.getD a 0 == 1 then forward a [] rest else none with
    | some (c, rest') => squash total fuel (.mov c b :: rest')
    | none => .mov a b :: squash total fuel rest
  | fuel + 1, i :: rest => i :: squash total fuel rest
  | _, xs => xs

/-- The most `mov`s after an `ite` that `splitTest` pushes into its arms. They replace the ones
each level of the chain had, so a switch holds no more copies than the chain did. -/
def maxPost : Nat := 16

/-- `xs` as a test of `x` at width `w` (when given): prefix, `ite`, and the `mov`s after it
(at most `maxPost` once squashed), the prefix evaluating the condition to `x ∈ K`. The last `ite` of
`xs` that works is taken (a multi-key prefix has `ite`s of its own). -/
def splitTest (total : Std.HashMap LocalId Nat) (want : Option (LocalId × W)) (xs : List Inst) :
    Option (LocalId × W × List Nat × List Inst × LocalId × List Inst × List Inst × List Inst) :=
  let arr := xs.toArray
  let idxs := (List.range arr.size).reverse.filter fun j => arr[j]! matches .ite ..
  idxs.firstM fun j => do
    let .ite (.local c) t e := arr[j]! | none
    let pre := (arr.extract 0 j).toList
    let post := (arr.extract (j + 1) arr.size).toList
    let post := squash total post.length post
    guard (post.length ≤ maxPost && post.all (· matches .mov ..))
    let env ← evalPre [] pre
    let .inSet x w ks ← env.lookup c | none
    if let some (x', w') := want then guard (x == x' && w == w')
    guard (!(writes pre).contains x)
    some (x, w, ks, pre, c, t, e, post)

/-- How often each local is read in `xs` (once per mention). -/
def readCounts (xs : List Inst) : Std.HashMap LocalId Nat :=
  (reads xs).foldl (fun m x => m.insert x (m.getD x 0 + 1)) {}

/-- Is every local `dropped` writes read by `dropped` and the conditions `conds` only
(`total`: the reads of the whole body)? -/
def isPrivate (total : Std.HashMap LocalId Nat) (dropped : List Inst) (conds : List LocalId) : Bool :=
  let inner := conds.foldl (fun m c => m.insert c (m.getD c 0 + 1)) (readCounts dropped)
  (writes dropped).all fun y => total.getD y 0 == inner.getD y 0

/-- The tests of `x` at width `w` from `xs` on: the levels, and the default. A test whose prefix
computes something the program reads elsewhere (`else { st = 2; if (x == ..) ..`) is not one:
the chain ends before it, and the code from there on is the default. -/
partial def levels (total : Std.HashMap LocalId Nat) (x : LocalId) (w : W) (xs : List Inst) :
    List Level × List Inst :=
  match splitTest total (some (x, w)) xs with
  | some (_, _, ks, pre, c, t, e, post) =>
    if !isPrivate total pre [c] then ([], xs) else
    let (lv, d) := levels total x w (e ++ post)
    ({ keys := ks, arm := t ++ post, pre, cond := c } :: lv, d)
  | none => ([], xs)

/-- The minimum number of tests a chain needs to become a switch. -/
def minTests : Nat := 4

/-- The arms of the switch for a chain of tests, each its keys and its code: the keys below
`2^w`, once, that no earlier test (`seen`) took, and no arm without keys. -/
def armsOf (w : W) (seen : List Nat) : List (List Nat × List Inst) → List (List Nat × List Inst)
  | [] => []
  | (ks, b) :: rest =>
    let ks := (ks.filter (· < 2 ^ w.bits)).eraseDups.filter (!seen.contains ·)
    if ks.isEmpty then armsOf w seen rest else (ks, b) :: armsOf w (seen ++ ks) rest

/-- The switch for the chain made of `lv` and `d`, if its dropped code is private. -/
def toSwitch (total : Std.HashMap LocalId Nat) (x : LocalId) (w : W) (lv : List Level)
    (d : List Inst) : Option Inst := do
  guard (lv.length ≥ minTests)
  guard (isPrivate total (lv.flatMap (·.pre)) (lv.map (·.cond)))
  some (.switch (.local x) w (armsOf w [] (lv.map fun l => (l.keys, l.arm))) d)

/-- Fold every chain of `xs` (nested code included); `total`: the read counts of the whole
function body. -/
partial def foldList (total : Std.HashMap LocalId Nat) (xs : List Inst) : List Inst := Id.run do
  let arr := xs.toArray
  let mut out : Array Inst := #[]
  -- `arr[barrier..j)` are the last `j - barrier` instructions of `out`, one for one
  let mut barrier := 0
  for j in [:arr.size] do
    let i := arr[j]!
    let mut folded := false
    if let .ite (.local _) _ e := i then
      -- the shortest prefix ending here that makes this `ite` the first test of a chain
      for n in [:9] do
        if folded || n > j - barrier then break
        let start := j - n
        match splitTest total none (arr.extract start (j + 1)).toList with
        | some (x, w, ks, pre, c, t, _, []) =>
          let (lv, d) := levels total x w e
          if let some (.switch s w arms d) :=
              toSwitch total x w ({ keys := ks, arm := t, pre, cond := c } :: lv) d then
            out := out.extract 0 (out.size - n)
            out := out.push (.switch s w (arms.map fun (ks, b) => (ks, foldList total b))
              (foldList total d))
            barrier := j + 1
            folded := true
        | _ => pure ()
    unless folded do out := out.push (recurse total i)
  return out.toList
where
  recurse (total : Std.HashMap LocalId Nat) : Inst → Inst
    | .block l b => .block l (foldList total b)
    | .loop l b => .loop l (foldList total b)
    | .ite c t e => .ite c (foldList total t) (foldList total e)
    | .switch c w as d => .switch c w (as.map fun (ks, b) => (ks, foldList total b)) (foldList total d)
    | i => i

/-- Is there, anywhere in `xs`, a chain of `n` `ite`s each in the `else` of the one before?
(`run`: how many more the chain `xs` continues needs.) Without one of `minTests` no chain of
tests is that long, and `foldList` returns `xs` as it is. -/
partial def hasChain (run : Nat) (xs : List Inst) : Bool :=
  xs.any fun i => match i with
    | .ite _ t e => run ≤ 1 || hasChain (run - 1) e || hasChain minTests e || hasChain minTests t
    | .block _ b | .loop _ b => hasChain minTests b
    | .switch _ _ as d => as.any (fun a => hasChain minTests a.2) || hasChain minTests d
    | _ => false

/-- `f` with its test chains folded into switches. -/
def foldFunc (f : Func) : Func :=
  { f with body := foldList (readCounts f.body) f.body }

end Clever.Flow.SwitchFold
