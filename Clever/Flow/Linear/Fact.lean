import Clever.Flow.IR
import Clever.Flow.Linear.Cert
import Std.Data.HashMap

/-!
# Clever.Flow.Linear.Fact — linear forms and facts of the engine (SPEC-v2 §1.2)

The engine reasons about **atoms**, numbered values it does not look inside (§1.2), and
about **linear forms** over them, `Σ cₖ·xₖ + k` (`Lin`: sparse, sorted by atom, no zero
coefficients, so two equal forms are equal as data). A local whose value the engine
understands is mapped to a `Lin`; an exact `d := add w a b` maps `d` to `lin a + lin b`, so
no atom and no equation is needed for it.

A fact `LFact` is `lin ≤ 0`. Comparisons are unsigned: every atom of width `w` lies in
`[0, 2^w − 1]` (its range axiom, added by the query).
-/

namespace Clever.Flow.Linear

/-- Hash of a canonical sorted term list. -/
@[inline] def hashTerms (ts : List (Nat × Int)) : UInt64 :=
  ts.foldl (fun h (x, c) => mixHash h (mixHash (hash x) (hash c))) 7

/-- `Σ c·x + const`, terms sorted by atom, no zero coefficient.
`termsHash` caches `hashTerms terms` so `HashSet`/`HashMap` lookups hash in O(1). -/
structure Lin where
  terms     : List (Nat × Int) := []
  const     : Int := 0
  termsHash : UInt64 := hashTerms terms
  deriving Repr, Inhabited

instance : BEq Lin where
  beq a b := a.termsHash == b.termsHash && a.const == b.const && a.terms == b.terms

instance : Hashable Lin where
  hash a := mixHash a.termsHash (hash a.const)

/-- Linear part (`terms`) paired with its cached hash, for O(1)-hash dominance maps. -/
structure LinTerms where
  terms : List (Nat × Int)
  thash : UInt64
  deriving Inhabited

instance : BEq LinTerms where
  beq a b := a.thash == b.thash && a.terms == b.terms

instance : Hashable LinTerms where
  hash a := a.thash

namespace Lin

@[inline] def termsKey (a : Lin) : LinTerms := ⟨a.terms, a.termsHash⟩

partial def merge : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], ys => ys
  | xs, [] => xs
  | (a, c) :: xs, (b, d) :: ys =>
    if a < b then (a, c) :: merge xs ((b, d) :: ys)
    else if b < a then (b, d) :: merge ((a, c) :: xs) ys
    else
      let s := c + d
      if s == 0 then merge xs ys else (a, s) :: merge xs ys

partial def mergeSub : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], ys => ys.map fun (b, d) => (b, -d)
  | xs, [] => xs
  | (a, c) :: xs, (b, d) :: ys =>
    if a < b then (a, c) :: mergeSub xs ((b, d) :: ys)
    else if b < a then (b, -d) :: mergeSub ((a, c) :: xs) ys
    else
      let s := c - d
      if s == 0 then mergeSub xs ys else (a, s) :: mergeSub xs ys

@[inline] def ofInt (k : Int) : Lin := { terms := [], const := k, termsHash := 7 }
@[inline] def atom (x : Nat) : Lin :=
  { terms := [(x, 1)], const := 0, termsHash := mixHash 7 (mixHash (hash x) (hash (1 : Int))) }
def add (a b : Lin) : Lin :=
  let ts := merge a.terms b.terms
  { terms := ts, const := a.const + b.const, termsHash := hashTerms ts }
def scale (k : Int) (a : Lin) : Lin :=
  if k == 0 then ofInt 0
  else if k == 1 then a
  else if k == -1 then
    let ts := a.terms.map fun (x, c) => (x, -c)
    { terms := ts, const := -a.const, termsHash := hashTerms ts }
  else
    let ts := a.terms.map fun (x, c) => (x, k * c)
    { terms := ts, const := k * a.const, termsHash := hashTerms ts }
def sub (a b : Lin) : Lin :=
  let ts := mergeSub a.terms b.terms
  { terms := ts, const := a.const - b.const, termsHash := hashTerms ts }
@[inline] def addConst (a : Lin) (k : Int) : Lin := { a with const := a.const + k }

instance : HAdd Lin Lin Lin := ⟨add⟩
instance : HSub Lin Lin Lin := ⟨sub⟩

def isConst? (a : Lin) : Option Int := if a.terms.isEmpty then some a.const else none
def isAtom? (a : Lin) : Option Nat := match a.terms, a.const with
  | [(x, 1)], 0 => some x
  | _, _ => none
def atoms (a : Lin) : List Nat := a.terms.map (·.1)
def mentions (a : Lin) (x : Nat) : Bool :=
  let rec go : List (Nat × Int) → Bool
    | [] => false
    | (y, _) :: ys => if y == x then true else if y > x then false else go ys
  go a.terms
def coeff (a : Lin) (x : Nat) : Int :=
  let rec go : List (Nat × Int) → Int
    | [] => 0
    | (y, c) :: ys => if y == x then c else if y > x then 0 else go ys
  go a.terms

/-- Replace atoms by forms. -/
def subst (σ : Nat → Option Lin) (a : Lin) : Lin :=
  a.terms.foldl (fun acc (x, c) => match σ x with
    | some e => acc + e.scale c
    | none => acc + { terms := [(x, c)], const := 0, termsHash := mixHash 7 (mixHash (hash x) (hash c)) }) (ofInt a.const)

/-- Greatest common divisor of the coefficients (0 for a constant). -/
def gcdCoeffs (a : Lin) : Nat :=
  let rec go (g : Nat) : List (Nat × Int) → Nat
    | [] => g
    | (_, c) :: ys =>
      if c == 1 || c == -1 then 1
      else
        let ca := c.natAbs
        let g' := if g == 0 then ca else Nat.gcd g ca
        if g' == 1 then 1 else go g' ys
  go 0 a.terms

def toString (name : Nat → String) (a : Lin) : String :=
  let ts := a.terms.map fun (x, c) =>
    if c == 1 then name x else if c == -1 then s!"-{name x}" else s!"{c}*{name x}"
  let s := " + ".intercalate ts
  if a.const == 0 then (if s.isEmpty then "0" else s)
  else if s.isEmpty then s!"{a.const}" else s!"{s} + {a.const}"

end Lin

/-- `lin ≤ 0`. -/
structure LFact where
  lin : Lin
  deriving Repr, Inhabited

instance : BEq LFact where
  beq a b := a.lin == b.lin

instance : Hashable LFact where
  hash a := hash a.lin

namespace LFact

/-- `a ≤ b`. -/
def le (a b : Lin) : LFact := ⟨a - b⟩
/-- `a < b`, over the integers `a + 1 ≤ b`. -/
def lt (a b : Lin) : LFact := ⟨(a - b).addConst 1⟩
/-- `¬ (lin ≤ 0)`, over the integers `lin ≥ 1`. -/
def neg (f : LFact) : LFact := ⟨(f.lin.scale (-1)).addConst 1⟩
def atoms (f : LFact) : List Nat := f.lin.atoms
def subst (σ : Nat → Option Lin) (f : LFact) : LFact := ⟨f.lin.subst σ⟩
/-- `0 ≤ 0`-like facts that say nothing. -/
def trivial (f : LFact) : Bool := f.lin.terms.isEmpty && f.lin.const ≤ 0

end LFact

/-- The facts that comparison `op a b` (unsigned) has truth value `truth`, or `none` when
they are not linear (`a ≠ b` other than `x ≠ 0`, S19). -/
def cmpFacts (op : BinOp) (a b : Lin) (truth : Bool) : Option (List LFact) :=
  let eqF := [LFact.le a b, LFact.le b a]
  -- `x ≠ 0` for an unsigned `x` is `x ≥ 1`
  let neF : Option (List LFact) :=
    if b.isConst? == some 0 then some [LFact.le (Lin.ofInt 1) a]
    else if a.isConst? == some 0 then some [LFact.le (Lin.ofInt 1) b]
    else none
  match op, truth with
  | .ult, true | .uge, false => some [LFact.lt a b]
  | .ult, false | .uge, true => some [LFact.le b a]
  | .ule, true | .ugt, false => some [LFact.le a b]
  | .ule, false | .ugt, true => some [LFact.lt b a]
  | .eq, true | .ne, false => some eqF
  | .eq, false | .ne, true => neF
  | _, _ => none

/-- Dense facts over atoms renumbered `0 .. n-1` (the checker's input format), with the
renumbering. -/
def densify (fs : List LFact) : List Fact × List Nat := Id.run do
  let mut idx : Std.HashMap Nat Nat := {}
  let mut idsArr : Array Nat := #[]
  for f in fs do
    for (x, _) in f.lin.terms do
      unless idx.contains x do
        idx := idx.insert x idsArr.size
        idsArr := idsArr.push x
  let n := idsArr.size
  let row (f : LFact) : Fact :=
    let arr := f.lin.terms.foldl (fun (a : Array Int) (x, c) => a.set! (idx.getD x 0) c)
      (Array.replicate n 0)
    { coeffs := arr.toList, bound := -f.lin.const }
  return (fs.map row, idsArr.toList)

end Clever.Flow.Linear
