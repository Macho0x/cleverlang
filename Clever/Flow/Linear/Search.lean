import Clever.Flow.Linear.Fact
import Std.Data.HashSet

/-!
# Clever.Flow.Linear.Search — Fourier–Motzkin refutation (SPEC-v2 §1.6)

Untrusted search for a certificate that a set of facts has no integer solution:
Fourier–Motzkin elimination with integer tightening, at most 12 atoms eliminated and 4,096
rows. A refutation is returned as a `Cert` over the input facts; the caller runs the proven
checker (`Cert.check`) on it before using it.
-/

namespace Clever.Flow.Linear

/-- How a row was obtained (mirrors `Step`, with row numbers of the search). -/
inductive Deriv where
  | hyp (k : Nat)
  | comb (a : Int) (s : Nat) (b : Int) (t : Nat)
  | tighten (s : Nat) (g : Int)
  deriving Repr, Inhabited

structure Row where
  lin : Lin
  d   : Deriv
  deriving Inhabited

/-- Limits of the search. -/
structure Limits where
  elim : Nat := 64
  rows : Nat := 4096

/-- The outcome of a search. -/
inductive Outcome where
  /-- Refuted: the rows of the search and the index of the contradictory row. -/
  | refuted (rows : Array Row) (last : Nat)
  /-- Not refuted within the limits (or the facts may be satisfiable). -/
  | unknown (budget : Bool)

def isContra (l : Lin) : Bool := l.terms.isEmpty && l.const > 0
def isTrivial (l : Lin) : Bool := l.terms.isEmpty && l.const ≤ 0

/-- Divide `lin ≤ 0` by the gcd `g > 1` of its coefficients: `Σ c x ≤ -k` becomes
`Σ (c/g) x ≤ ⌊-k / g⌋`. -/
def tightenLin (l : Lin) (g : Nat) : Lin :=
  let gi : Int := g
  { terms := l.terms.map fun (x, c) => (x, c / gi), const := -((-l.const) / gi) }

/-- Push `r` and, when its coefficients share a factor, its tightening; returns the index
of the final row. -/
def pushRow (rows : Array Row) (r : Row) : Array Row × Nat :=
  let rows := rows.push r
  let i := rows.size - 1
  let g := r.lin.gcdCoeffs
  if g > 1 then
    let rows := rows.push { lin := tightenLin r.lin g, d := .tighten i g }
    (rows, rows.size - 1)
  else (rows, i)

/-- The rows a search has met. -/
structure Seen where
  /-- Drop a row when one with the same terms and a constant at least as large (`lin ≤ 0`: a
  stronger fact) was met; otherwise only exact duplicates. -/
  dominance : Bool
  exact : Std.HashSet Lin := {}
  /-- The largest constant met for each linear part. -/
  best  : Std.HashMap (List (Nat × Int)) Int := {}

/-- Does `l` add nothing to the rows met? -/
def Seen.covers (s : Seen) (l : Lin) : Bool :=
  if s.dominance then (s.best.get? l.terms).any (· ≥ l.const) else s.exact.contains l

def Seen.insert (s : Seen) (l : Lin) : Seen :=
  if s.dominance then { s with best := s.best.insert l.terms l.const }
  else { s with exact := s.exact.insert l }

/-- Fourier–Motzkin over `hyps`. With `dominance`, a row is dropped when a stronger one with the
same terms exists. The search divides rows and rounds, so dropping rows changes which atoms
are eliminated first and can lose a proof that only integers give (`refute` tries again). -/
partial def search (hyps : Array LFact) (lim : Limits := {}) (dominance : Bool := true) :
    Outcome := Id.run do
  let mut rows : Array Row := #[]
  let mut active : Array Nat := #[]
  let mut seen : Seen := { dominance }
  for h : k in [0:hyps.size] do
    let (rs, i) := pushRow rows { lin := hyps[k].lin, d := .hyp k }
    rows := rs
    let l := rows[i]!.lin
    if isContra l then return .refuted rows i
    if isTrivial l || seen.covers l then continue
    seen := seen.insert l
    active := active.push i
  for _ in [0:lim.elim] do
    -- the atom with the fewest new rows
    let mut counts : Std.HashMap Nat (Nat × Nat) := {}
    for i in active do
      for (x, c) in rows[i]!.lin.terms do
        let (p, n) := counts.getD x (0, 0)
        counts := counts.insert x (if c > 0 then (p + 1, n) else (p, n + 1))
    if counts.isEmpty then return .unknown false
    let best := counts.fold (fun (acc : Option (Nat × Nat)) x (p, n) =>
      let cost := p * n
      match acc with
      | none => some (x, cost)
      | some (y, cy) => if cost < cy || (cost == cy && x < y) then some (x, cost) else acc) none
    let some (x, _) := best | return .unknown false
    let mut next : Array Nat := #[]
    let mut pos : Array Nat := #[]
    let mut neg : Array Nat := #[]
    for i in active do
      let c := rows[i]!.lin.coeff x
      if c > 0 then pos := pos.push i
      else if c < 0 then neg := neg.push i
      else next := next.push i
    for p in pos do
      for n in neg do
        let cp := rows[p]!.lin.coeff x
        let cn := -(rows[n]!.lin.coeff x)
        let g : Int := Nat.gcd cp.natAbs cn.natAbs
        let a := cn / g
        let b := cp / g
        let lin := rows[p]!.lin.scale a + rows[n]!.lin.scale b
        let (rs, i) := pushRow rows { lin, d := .comb a p b n }
        rows := rs
        let l := rows[i]!.lin
        if isContra l then return .refuted rows i
        if rows.size > lim.rows then return .unknown true
        if isTrivial l || seen.covers l then continue
        seen := seen.insert l
        next := next.push i
    active := next
    if active.isEmpty then return .unknown false
  return .unknown true

/-- The certificate for row `last`: the rows it depends on, renumbered in order. -/
def extractCert (rows : Array Row) (last : Nat) : Cert := Id.run do
  -- mark the ancestors of `last` (rows only depend on earlier rows)
  let mut need : Array Bool := Array.replicate rows.size false
  need := need.set! last true
  for j in [0:rows.size] do
    let i := rows.size - 1 - j
    if need[i]! then
      match rows[i]!.d with
      | .hyp _ => pure ()
      | .comb _ s _ t => need := (need.set! s true).set! t true
      | .tighten s _ => need := need.set! s true
  let mut pos : Array Nat := Array.replicate rows.size 0
  let mut cert : Array Step := #[]
  for i in [0:rows.size] do
    if need[i]! then
      pos := pos.set! i cert.size
      let st : Step := match rows[i]!.d with
        | .hyp k => .hyp k
        | .comb a s b t => .comb a pos[s]! b pos[t]!
        | .tighten s g => .tighten pos[s]! g
      cert := cert.push st
  return cert.toList

/-- The search `refute` runs: with dominance and, when that ends without a contradiction, once
more without it on few rows. The first is far smaller on the queries that have no proof (which
used to fill the row limit); the second finds the rare proofs it loses. The first one looked at
everything, so the second running out of its few rows is no lack of budget. -/
def searchBoth (hyps : Array LFact) (lim : Limits := {}) : Outcome :=
  match search hyps lim with
  | .unknown false =>
    match search hyps { lim with rows := min lim.rows 256 } (dominance := false) with
    | .unknown _ => .unknown false
    | r => r
  | r => r

/-- Refute `hyps`: a checked certificate (`some (cert, number of hypotheses it uses)`), or
`none`. A certificate the checker rejects is an internal error (`Except.error`). -/
def refute (hyps : Array LFact) (lim : Limits := {}) :
    Except String (Option (Cert × Nat)) ⊕ Bool :=
  match searchBoth hyps lim with
  | .unknown budget => .inr budget
  | .refuted rows last =>
    let cert := extractCert rows last
    let (dense, _) := densify hyps.toList
    if check dense cert then
      .inl (.ok (some (cert, (cert.filter (· matches .hyp _)).length)))
    else .inl (.error s!"linear: the certificate checker rejected a refutation of {hyps.size} facts")

end Clever.Flow.Linear
