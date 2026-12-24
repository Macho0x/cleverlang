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
  let ts := l.terms.map fun (x, c) => (x, c / gi)
  { terms := ts, const := -((-l.const) / gi), termsHash := hashTerms ts }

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
  best  : Std.HashMap LinTerms Int := {}

/-- Does `l` add nothing to the rows met? -/
def Seen.covers (s : Seen) (l : Lin) : Bool :=
  if s.dominance then (s.best.get? l.termsKey).any (· ≥ l.const) else s.exact.contains l

def Seen.insert (s : Seen) (l : Lin) : Seen :=
  if s.dominance then { s with best := s.best.insert l.termsKey l.const }
  else { s with exact := s.exact.insert l }

/-! ### Compact flat-array internal engine for `search` -/

/-- Flat parallel-array linear terms with cached hash (no `List`/`Prod` heap cells). -/
private structure FLinTerms where
  xs    : Array Nat
  cs    : Array Int
  thash : UInt64
  deriving Inhabited

private instance : BEq FLinTerms where
  beq a b := a.thash == b.thash && a.xs == b.xs && a.cs == b.cs

private instance : Hashable FLinTerms where
  hash a := a.thash

/-- Flat parallel-array linear form over dense atom indices `0 .. numAtoms - 1`. -/
private structure FLin where
  xs    : Array Nat
  cs    : Array Int
  const : Int
  thash : UInt64
  deriving Inhabited

private instance : BEq FLin where
  beq a b := a.thash == b.thash && a.const == b.const && a.xs == b.xs && a.cs == b.cs

private instance : Hashable FLin where
  hash a := mixHash a.thash (hash a.const)

@[inline] private def FLin.termsKey (l : FLin) : FLinTerms := ⟨l.xs, l.cs, l.thash⟩
@[inline] private def FLin.isContra (l : FLin) : Bool := l.xs.isEmpty && l.const > 0
@[inline] private def FLin.isTrivial (l : FLin) : Bool := l.xs.isEmpty && l.const ≤ 0

/-- Convert a `Lin` into a dense `FLin` and return `(flin, gcdCoeffs)`. -/
private def FLin.ofLin (atomMap : Std.HashMap Nat Nat) (l : Lin) : FLin × Nat := Id.run do
  let mut xs : Array Nat := Array.mkEmpty l.terms.length
  let mut cs : Array Int := Array.mkEmpty l.terms.length
  let mut h : UInt64 := 7
  let mut g : Nat := 0
  for (origX, c) in l.terms do
    let x := atomMap.getD origX 0
    xs := xs.push x
    cs := cs.push c
    h := mixHash h (mixHash (hash x) (hash c))
    if g != 1 then
      if c == 1 || c == -1 then g := 1
      else
        let ca := c.natAbs
        g := if g == 0 then ca else Nat.gcd g ca
  return ({ xs, cs, const := l.const, thash := h }, g)

/-- Convert a dense `FLin` back to a `Lin` using `origAtoms`. -/
private def FLin.toLin (origAtoms : Array Nat) (l : FLin) : Lin := Id.run do
  let mut ts : List (Nat × Int) := []
  let n := l.xs.size
  for k in [0:n] do
    let idx := n - 1 - k
    ts := (origAtoms[l.xs[idx]!]!, l.cs[idx]!) :: ts
  return { terms := ts, const := l.const, termsHash := hashTerms ts }

/-- Divide `l` by `g > 1`. -/
private def FLin.tighten (l : FLin) (g : Nat) : FLin := Id.run do
  let gi : Int := g
  let n := l.xs.size
  let mut cs : Array Int := Array.mkEmpty n
  let mut h : UInt64 := 7
  for i in [0:n] do
    let c' := l.cs[i]! / gi
    cs := cs.push c'
    h := mixHash h (mixHash (hash l.xs[i]!) (hash c'))
  return { xs := l.xs, cs, const := -((-l.const) / gi), thash := h }

/-- Fast coefficient lookup of dense atom `x` in sorted `l.xs` (tail-recursive, zero allocation). -/
@[inline] private def FLin.coeff (l : FLin) (x : Nat) : Int :=
  let rec go (i : Nat) : Int :=
    if h : i < l.xs.size then
      let y := l.xs[i]
      if y == x then l.cs[i]!
      else if y > x then 0
      else go (i + 1)
    else 0
  termination_by l.xs.size - i
  go 0

private def emptyFLin : FLin := { xs := #[], cs := #[], const := 0, thash := 7 }

@[inline] private def stepGcd (g : Nat) (sc : Int) : Nat :=
  if g == 1 then 1
  else if sc == 1 || sc == -1 then 1
  else
    let ca := sc.natAbs
    if g == 0 then ca else Nat.gcd g ca

private def combineUnitTailP (p : FLin) (const : Int) (i : Nat)
    (xs : Array Nat) (cs : Array Int) (h : UInt64) (g : Nat) : FLin × Nat :=
  if hi : i < p.xs.size then
    let xi := p.xs[i]
    let sc := p.cs[i]!
    combineUnitTailP p const (i + 1) (xs.push xi) (cs.push sc)
      (mixHash h (mixHash (hash xi) (hash sc))) (stepGcd g sc)
  else
    ({ xs, cs, const, thash := h }, g)
termination_by p.xs.size - i

private def combineUnitTailQ (q : FLin) (const : Int) (j : Nat)
    (xs : Array Nat) (cs : Array Int) (h : UInt64) (g : Nat) : FLin × Nat :=
  if hj : j < q.xs.size then
    let xj := q.xs[j]
    let sc := q.cs[j]!
    combineUnitTailQ q const (j + 1) (xs.push xj) (cs.push sc)
      (mixHash h (mixHash (hash xj) (hash sc))) (stepGcd g sc)
  else
    ({ xs, cs, const, thash := h }, g)
termination_by q.xs.size - j

private def combineUnitGo (p q : FLin) (i j : Nat)
    (xs : Array Nat) (cs : Array Int) (h : UInt64) (g : Nat) : FLin × Nat :=
  if hi : i < p.xs.size then
    if hj : j < q.xs.size then
      let xi := p.xs[i]
      let xj := q.xs[j]
      if xi < xj then
        let sc := p.cs[i]!
        combineUnitGo p q (i + 1) j (xs.push xi) (cs.push sc)
          (mixHash h (mixHash (hash xi) (hash sc))) (stepGcd g sc)
      else if xj < xi then
        let sc := q.cs[j]!
        combineUnitGo p q i (j + 1) (xs.push xj) (cs.push sc)
          (mixHash h (mixHash (hash xj) (hash sc))) (stepGcd g sc)
      else
        let sc := p.cs[i]! + q.cs[j]!
        if sc != 0 then
          combineUnitGo p q (i + 1) (j + 1) (xs.push xi) (cs.push sc)
            (mixHash h (mixHash (hash xi) (hash sc))) (stepGcd g sc)
        else
          combineUnitGo p q (i + 1) (j + 1) xs cs h g
    else
      combineUnitTailP p (p.const + q.const) i xs cs h g
  else
    combineUnitTailQ q (p.const + q.const) j xs cs h g
termination_by (p.xs.size - i) + (q.xs.size - j)

/-- Fast-path fused `p + q` (`a = 1, b = 1`) in a single tail-recursive register loop. -/
@[inline] private def FLin.combineUnit (p q : FLin) : FLin × Nat :=
  let cap := p.xs.size + q.xs.size - 2
  combineUnitGo p q 0 0 (Array.mkEmpty cap) (Array.mkEmpty cap) 7 0

private def combineScaledTail (a : Int) (a1 : Bool) (p : FLin) (const : Int) (i : Nat)
    (xs : Array Nat) (cs : Array Int) (h : UInt64) (g : Nat) : FLin × Nat :=
  if hi : i < p.xs.size then
    let xi := p.xs[i]
    let c := p.cs[i]!
    let sc := if a1 then c else a * c
    combineScaledTail a a1 p const (i + 1) (xs.push xi) (cs.push sc)
      (mixHash h (mixHash (hash xi) (hash sc))) (stepGcd g sc)
  else
    ({ xs, cs, const, thash := h }, g)
termination_by p.xs.size - i

private def combineScaledGo (a : Int) (a1 : Bool) (p : FLin) (b : Int) (b1 : Bool) (q : FLin)
    (i j : Nat) (xs : Array Nat) (cs : Array Int) (h : UInt64) (g : Nat) : FLin × Nat :=
  if hi : i < p.xs.size then
    if hj : j < q.xs.size then
      let xi := p.xs[i]
      let xj := q.xs[j]
      if xi < xj then
        let c := p.cs[i]!
        let sc := if a1 then c else a * c
        combineScaledGo a a1 p b b1 q (i + 1) j (xs.push xi) (cs.push sc)
          (mixHash h (mixHash (hash xi) (hash sc))) (stepGcd g sc)
      else if xj < xi then
        let c := q.cs[j]!
        let sc := if b1 then c else b * c
        combineScaledGo a a1 p b b1 q i (j + 1) (xs.push xj) (cs.push sc)
          (mixHash h (mixHash (hash xj) (hash sc))) (stepGcd g sc)
      else
        let cp := p.cs[i]!
        let cq := q.cs[j]!
        let sc := (if a1 then cp else a * cp) + (if b1 then cq else b * cq)
        if sc != 0 then
          combineScaledGo a a1 p b b1 q (i + 1) (j + 1) (xs.push xi) (cs.push sc)
            (mixHash h (mixHash (hash xi) (hash sc))) (stepGcd g sc)
        else
          combineScaledGo a a1 p b b1 q (i + 1) (j + 1) xs cs h g
    else
      let const := (if a1 then p.const else a * p.const) + (if b1 then q.const else b * q.const)
      combineScaledTail a a1 p const i xs cs h g
  else
    let const := (if a1 then p.const else a * p.const) + (if b1 then q.const else b * q.const)
    combineScaledTail b b1 q const j xs cs h g
termination_by (p.xs.size - i) + (q.xs.size - j)

/-- Fused `a * p + b * q` in a single tail-recursive register loop, computing `thash` and `gcd` on the fly. -/
@[inline] private def FLin.combine (a : Int) (p : FLin) (b : Int) (q : FLin) : FLin × Nat :=
  let a1 := a == 1
  let b1 := b == 1
  if a1 && b1 then FLin.combineUnit p q
  else
    let cap := p.xs.size + q.xs.size - 2
    combineScaledGo a a1 p b b1 q 0 0 (Array.mkEmpty cap) (Array.mkEmpty cap) 7 0

private def addRowCounts (posCount negCount : Array Nat) (l : FLin) : Array Nat × Array Nat :=
  let rec go (j : Nat) (pc nc : Array Nat) : Array Nat × Array Nat :=
    if hj : j < l.xs.size then
      let x := l.xs[j]
      if l.cs[j]! > 0 then go (j + 1) (pc.set! x (pc[x]! + 1)) nc
      else go (j + 1) pc (nc.set! x (nc[x]! + 1))
    else (pc, nc)
  termination_by l.xs.size - j
  go 0 posCount negCount

private def subRowCounts (posCount negCount : Array Nat) (l : FLin) : Array Nat × Array Nat :=
  let rec go (j : Nat) (pc nc : Array Nat) : Array Nat × Array Nat :=
    if hj : j < l.xs.size then
      let x := l.xs[j]
      if l.cs[j]! > 0 then go (j + 1) (pc.set! x (pc[x]! - 1)) nc
      else go (j + 1) pc (nc.set! x (nc[x]! - 1))
    else (pc, nc)
  termination_by l.xs.size - j
  go 0 posCount negCount

private def findBestAtom (posCount negCount : Array Nat) (numAtoms : Nat) : Nat × Nat :=
  let rec go (x bestX bestCost : Nat) : Nat × Nat :=
    if hx : x < numAtoms then
      let p := posCount[x]!
      let n := negCount[x]!
      if p > 0 || n > 0 then
        let cost := p * n
        if bestX == numAtoms || cost < bestCost then go (x + 1) x cost
        else go (x + 1) bestX bestCost
      else go (x + 1) bestX bestCost
    else (bestX, bestCost)
  termination_by numAtoms - x
  go 0 numAtoms 0

private inductive FastOutcome where
  | refuted (derivs : Array Deriv) (flins : Array FLin) (origAtoms : Array Nat) (last : Nat)
  | unknown (budget : Bool)

private def pushFLin (derivs : Array Deriv) (flins : Array FLin) (l : FLin) (g : Nat) (d : Deriv) :
    Array Deriv × Array FLin × Nat :=
  let derivs := derivs.push d
  let flins := flins.push l
  let i := derivs.size - 1
  if g > 1 then
    let derivs := derivs.push (.tighten i g)
    let flins := flins.push (l.tighten g)
    (derivs, flins, derivs.size - 1)
  else (derivs, flins, i)

private partial def searchFast (hyps : Array LFact) (lim : Limits := {}) (dominance : Bool := true) :
    FastOutcome := Id.run do
  -- Order-preserving dense atom numbering (`origAtoms` sorted ascending so dense `<` matches original `<`)
  let mut seenAtoms : Std.HashSet Nat := {}
  let mut origAtoms : Array Nat := Array.mkEmpty 32
  for h in hyps do
    for (x, _) in h.lin.terms do
      unless seenAtoms.contains x do
        seenAtoms := seenAtoms.insert x
        origAtoms := origAtoms.push x
  origAtoms := origAtoms.qsort (· < ·)
  let numAtoms := origAtoms.size
  let mut atomMap : Std.HashMap Nat Nat := {}
  for i in [0:numAtoms] do
    atomMap := atomMap.insert origAtoms[i]! i
  let initCap := min lim.rows 128
  let mut derivs : Array Deriv := Array.mkEmpty initCap
  let mut flins : Array FLin := Array.mkEmpty initCap
  let mut active : Array Nat := Array.mkEmpty hyps.size
  let mut seenExact : Std.HashSet FLin := {}
  let mut seenBest : Std.HashMap FLinTerms Int := {}
  let mut posCount : Array Nat := Array.replicate numAtoms 0
  let mut negCount : Array Nat := Array.replicate numAtoms 0
  for h : k in [0:hyps.size] do
    let (fl, g) := FLin.ofLin atomMap hyps[k].lin
    let (ds, fs, i) := pushFLin derivs flins fl g (.hyp k)
    derivs := ds
    flins := fs
    let l := flins[i]!
    if l.isContra then return .refuted derivs flins origAtoms i
    if l.isTrivial then continue
    if dominance then
      let tk := l.termsKey
      if (seenBest.get? tk).any (· ≥ l.const) then continue
      seenBest := seenBest.insert tk l.const
    else
      if seenExact.contains l then continue
      seenExact := seenExact.insert l
    let (pc, nc) := addRowCounts posCount negCount l
    posCount := pc
    negCount := nc
    active := active.push i
  if active.isEmpty || numAtoms == 0 then return .unknown false
  for _ in [0:lim.elim] do
    let (bestX, bestCost) := findBestAtom posCount negCount numAtoms
    if bestX == numAtoms then return .unknown false
    let mut next : Array Nat := Array.mkEmpty active.size
    if bestCost == 0 then
      -- Pure literal: eliminate all rows mentioning `bestX` without generating combinations
      for i in active do
        let l := flins[i]!
        if l.coeff bestX == 0 then
          next := next.push i
        else
          let (pc, nc) := subRowCounts posCount negCount l
          posCount := pc
          negCount := nc
      active := next
      if active.isEmpty then return .unknown false
      continue
    let mut pos : Array (Nat × Int) := Array.mkEmpty posCount[bestX]!
    let mut neg : Array (Nat × Int) := Array.mkEmpty negCount[bestX]!
    for i in active do
      let l := flins[i]!
      let c := l.coeff bestX
      if c == 0 then
        next := next.push i
      else
        if c > 0 then pos := pos.push (i, c)
        else neg := neg.push (i, -c)
        let (pc, nc) := subRowCounts posCount negCount l
        posCount := pc
        negCount := nc
    for (p, cp) in pos do
      let fp := flins[p]!
      let fpSingle := fp.xs.size == 1
      for (n, cn) in neg do
        let fn := flins[n]!
        let (a, b) :=
          if cp == cn then (1, 1)
          else if cp == 1 then (cn, 1)
          else if cn == 1 then (1, cp)
          else
            let g : Int := Nat.gcd cp.natAbs cn.natAbs
            (cn / g, cp / g)
        if fpSingle && fn.xs.size == 1 then
          -- Both rows only contain `bestX`, which cancels: 0-term result without array alloc
          let const := (if a == 1 then fp.const else a * fp.const) +
            (if b == 1 then fn.const else b * fn.const)
          let derivs' := derivs.push (.comb a p b n)
          let flins' := flins.push { emptyFLin with const }
          derivs := derivs'
          flins := flins'
          let i := derivs.size - 1
          if const > 0 then return .refuted derivs flins origAtoms i
          if derivs.size > lim.rows then return .unknown true
          continue
        let (fl, g) := FLin.combine a fp b fn
        let (ds, fs, i) := pushFLin derivs flins fl g (.comb a p b n)
        derivs := ds
        flins := fs
        let l := flins[i]!
        if l.isContra then return .refuted derivs flins origAtoms i
        if derivs.size > lim.rows then return .unknown true
        if l.isTrivial then continue
        if dominance then
          let tk := l.termsKey
          if (seenBest.get? tk).any (· ≥ l.const) then continue
          seenBest := seenBest.insert tk l.const
        else
          if seenExact.contains l then continue
          seenExact := seenExact.insert l
        let (pc, nc) := addRowCounts posCount negCount l
        posCount := pc
        negCount := nc
        next := next.push i
    active := next
    if active.isEmpty then return .unknown false
  return .unknown true

/-- Extract a certificate directly from an array of derivations. -/
private def extractCertDerivs (derivs : Array Deriv) (last : Nat) : Cert := Id.run do
  let n := derivs.size
  let mut need : Array Bool := Array.replicate n false
  need := need.set! last true
  for j in [0:n] do
    let i := n - 1 - j
    if need[i]! then
      match derivs[i]! with
      | .hyp _ => pure ()
      | .comb _ s _ t => need := (need.set! s true).set! t true
      | .tighten s _ => need := need.set! s true
  let mut pos : Array Nat := Array.replicate n 0
  let mut cert : Array Step := #[]
  for i in [0:n] do
    if need[i]! then
      pos := pos.set! i cert.size
      let st : Step := match derivs[i]! with
        | .hyp k => .hyp k
        | .comb a s b t => .comb a pos[s]! b pos[t]!
        | .tighten s g => .tighten pos[s]! g
      cert := cert.push st
  return cert.toList

private def FastOutcome.toOutcome : FastOutcome → Outcome
  | .unknown b => .unknown b
  | .refuted derivs flins origAtoms last =>
    let rows := Array.ofFn (n := derivs.size) fun i =>
      { lin := flins[i.1]!.toLin origAtoms, d := derivs[i.1]! }
    .refuted rows last

/-- Fourier–Motzkin over `hyps`. With `dominance`, a row is dropped when a stronger one with the
same terms exists. The search divides rows and rounds, so dropping rows changes which atoms
are eliminated first and can lose a proof that only integers give (`refute` tries again). -/
def search (hyps : Array LFact) (lim : Limits := {}) (dominance : Bool := true) :
    Outcome := (searchFast hyps lim dominance).toOutcome

/-- The certificate for row `last`: the rows it depends on, renumbered in order. -/
def extractCert (rows : Array Row) (last : Nat) : Cert :=
  extractCertDerivs (rows.map (·.d)) last

/-- The search `refute` runs: with dominance and, when that ends without a contradiction, once
more without it on few rows. The first is far smaller on the queries that have no proof (which
used to fill the row limit); the second finds the rare proofs it loses. The first one looked at
everything, so the second running out of its few rows is no lack of budget. -/
def searchBoth (hyps : Array LFact) (lim : Limits := {}) : Outcome :=
  match searchFast hyps lim true with
  | .unknown false =>
    match searchFast hyps { lim with rows := min lim.rows 256 } false with
    | .unknown _ => .unknown false
    | r => r.toOutcome
  | r => r.toOutcome

/-- Check the refutation a search found (`refute`). -/
private def certify (hyps : Array LFact) (out : FastOutcome) :
    Except String (Option (Cert × Nat)) ⊕ Bool :=
  match out with
  | .unknown budget => .inr budget
  | .refuted derivs _ _ last =>
    let cert0 := extractCertDerivs derivs last
    -- Compact to only the hypotheses referenced by `cert0` before densifying and checking
    let (usedHyps, cert, hypCount) : Array LFact × Cert × Nat := Id.run do
      let mut usedMap : Std.HashMap Nat Nat := {}
      let mut usedHyps : Array LFact := #[]
      let mut certArr : Array Step := Array.mkEmpty cert0.length
      let mut hypCount := 0
      for st in cert0 do
        match st with
        | .hyp k =>
          hypCount := hypCount + 1
          let k' := match usedMap.get? k with
            | some idx => idx
            | none => usedHyps.size
          unless usedMap.contains k do
            usedMap := usedMap.insert k k'
            usedHyps := usedHyps.push hyps[k]!
          certArr := certArr.push (.hyp k')
        | _ => certArr := certArr.push st
      return (usedHyps, certArr.toList, hypCount)
    let (dense, _) := densify usedHyps.toList
    if check dense cert then
      .inl (.ok (some (cert, hypCount)))
    else .inl (.error s!"linear: the certificate checker rejected a refutation of {hyps.size} facts")

/-- Refute `hyps`: a checked certificate (`some (cert, number of hypotheses it uses)`), or
`none`. A certificate the checker rejects is an internal error (`Except.error`). -/
def refute (hyps : Array LFact) (lim : Limits := {}) :
    Except String (Option (Cert × Nat)) ⊕ Bool :=
  let out := match searchFast hyps lim true with
    | .unknown false =>
      match searchFast hyps { lim with rows := min lim.rows 256 } false with
      | .unknown _ => FastOutcome.unknown false
      | r => r
    | r => r
  certify hyps out

/-- One search with few rows: is there a refutation, checked as in `refute`? -/
def refuteQuick (hyps : Array LFact) : Except String Bool :=
  match certify hyps (searchFast hyps { rows := 384 } true) with
  | .inl r => r.map Option.isSome
  | .inr _ => .ok false

end Clever.Flow.Linear
