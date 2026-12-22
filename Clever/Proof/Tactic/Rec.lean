import Clever.Kernel.Rec.Sound
import Clever.Kernel.Rec.FromCore
import Clever.Kernel.Script

/-!
# Clever.Proof.Tactic.Rec — proof scripts for laws over data (SPEC-v3 §9.3 K1, K2)

The untrusted half of the data kernel (`Clever/Kernel/Rec/`): it turns a script into a proof
object that `Rec.checkLaw` checks. Nothing here is trusted: a wrong match, abstraction or
instance makes the kernel refuse the proof, never accept it.

The tactics:

* `induction x` (`induction x generalizing y, z`) — structural induction on a parameter of an
  enum type: one goal per variant, the variant's fields new variables (`x.0`, `x.1`, ..), and
  the claim at each field of the enum itself as the lemma `ih`;
* `cases x` — the same without induction hypotheses; on a `Bool` parameter, both values;
* `simp`, `simp [L, ..]` — the simplifier (below), which must close the goal;
* `rfl` — `s == s`;
* `decide` — a claim without variables, by evaluation;
* `intro` — `h` implies `c`: `h` becomes a hypothesis.

## The simplifier

`simp` repeats, until the goal closes or nothing applies:

1. close: the goal is `true`, a hypothesis, `s == s` with `s` shown to evaluate, or the
   hypotheses contradict each other;
2. normalize (`Tm.norm`), treating calls already shown to evaluate as values;
3. rewrite with a hypothesis: an equation left to right, a Boolean fact to its value;
4. instantiate a lemma (the induction hypotheses and the laws named in `[..]`) where its left
   side matches, and keep the instance as a hypothesis;
5. unfold a call whose argument is shown to evaluate, when the function is not recursive or
   the unfolded body's first test is decided;
6. hand a goal over words and Booleans (its evaluating calls taken as unknown words) to the
   SAT solver, whose certificate the word kernel checks;
7. split a top-level implication or conjunction, then any undecided `if`.

A term is **shown to evaluate** when it is well typed and has no call, trap or payload read
(`simpleDef`), when it occurs in an evaluated position of a hypothesis or of a lemma instance
(`defSub`), or when its calls are (generalization, `gen`).
-/

namespace Clever.Proof.Tactic.Rec

open Clever.Kernel.Rec

abbrev EM := ExceptT String IO

/-! ## Terms -/

partial def occurs (s : Tm) (t : Tm) : Bool :=
  t == s ||
    match t with
    | .op1 _ a | .call _ a => occurs s a
    | .op2 _ a b => occurs s a || occurs s b
    | .ite c a b => occurs s c || occurs s a || occurs s b
    | _ => false

/-- Replace every occurrence of `s` by `r`. -/
partial def replaceT (s r : Tm) (t : Tm) : Tm :=
  if t == s then r else
  match t with
  | .op1 o a => .op1 o (replaceT s r a)
  | .op2 o a b => .op2 o (replaceT s r a) (replaceT s r b)
  | .ite c a b => .ite (replaceT s r c) (replaceT s r a) (replaceT s r b)
  | .call f a => .call f (replaceT s r a)
  | t => t

/-- The outermost call subterms. -/
partial def maxCalls (t : Tm) : List Tm :=
  match t with
  | .call .. => [t]
  | .op1 _ a => maxCalls a
  | .op2 _ a b => (maxCalls a ++ maxCalls b).eraseDups
  | .ite c a b => (maxCalls c ++ maxCalls a ++ maxCalls b).eraseDups
  | _ => []

/-- Every call subterm, inner ones first. -/
partial def allCalls (t : Tm) : List Tm :=
  match t with
  | .call _ a => (allCalls a ++ [t]).eraseDups
  | .op1 _ a => allCalls a
  | .op2 _ a b => (allCalls a ++ allCalls b).eraseDups
  | .ite c a b => (allCalls c ++ allCalls a ++ allCalls b).eraseDups
  | _ => []

/-- The call subterms not under a branch of an `if` (evaluated whenever the term is). -/
partial def strictCalls (t : Tm) : List Tm :=
  match t with
  | .call _ a => (strictCalls a ++ [t]).eraseDups
  | .op1 _ a => strictCalls a
  | .op2 _ a b => (strictCalls a ++ strictCalls b).eraseDups
  | .ite c _ _ => strictCalls c
  | _ => []

/-- Every subterm, the term itself first. -/
partial def subterms (t : Tm) : List Tm :=
  t :: match t with
    | .op1 _ a | .call _ a => subterms a
    | .op2 _ a b => subterms a ++ subterms b
    | .ite c a b => subterms c ++ subterms a ++ subterms b
    | _ => []

/-- The conditions of the `if`s of a term that are not literals, outer ones first. -/
partial def iteConds (t : Tm) : List Tm :=
  match t with
  | .ite c a b =>
    (match c with
     | .lit _ => []
     | _ => [c]) ++ iteConds c ++ iteConds a ++ iteConds b
  | .op1 _ a | .call _ a => iteConds a
  | .op2 _ a b => iteConds a ++ iteConds b
  | _ => []

/-- First-order matching: pattern variables (`isPat`) of `pat` are bound to subterms of `t`. -/
partial def mtch (isPat : Nat → Bool) (pat t : Tm) (σ : Array (Option Tm)) :
    Option (Array (Option Tm)) :=
  match pat, t with
  | .var i, _ =>
    if isPat i then
      match σ[i]? with
      | some (some u) => if u == t then some σ else none
      | some none => some (σ.set! i (some t))
      | none => none
    else if t == .var i then some σ else none
  | .lit v, .lit v' => if v == v' then some σ else none
  | .trap T, .trap T' => if T == T' then some σ else none
  | .op1 o a, .op1 o' a' => if o == o' then mtch isPat a a' σ else none
  | .op2 o a b, .op2 o' a' b' => if o == o' then (mtch isPat a a' σ).bind (mtch isPat b b') else none
  | .ite c a b, .ite c' a' b' =>
    ((mtch isPat c c' σ).bind (mtch isPat a a')).bind (mtch isPat b b')
  | .call f a, .call f' a' => if f == f' then mtch isPat a a' σ else none
  | _, _ => none

/-! ## Contexts and goals -/

structure Cx where
  S : Sig
  fnNames : List String
  /-- Functions that can reach themselves through calls. -/
  recFns : List Nat
  /-- The solver: a certificate the word kernel accepts for a claim over words, if it finds
  one (`Clever/Proof/Tactic/BV.lean`). -/
  bv : Clever.Kernel.Tm .bool → IO (Option String) := fun _ => pure none
  /-- The statements of the laws (the claims a mutual induction may name). -/
  stmts : List (String × FromCore.RLaw) := []
  /-- The loop invariants of the signature (SPEC-v3 §9.7): `simp` uses the exit law of a loop
  (named as the invariant) where the loop function is called, proving the invariant on entry
  with the invariant's `start` script. -/
  invs : List FromCore.InvGen := []
  /-- The `decreases` measures of the measured functions, over one variable per parameter. -/
  measures : List (Nat × Tm) := []
  /-- The steps of `simp` so far for this law, and how many it may take (a failing search can
  be long; counted, so that the verdict does not depend on the machine's speed). -/
  steps : Option (IO.Ref Nat) := none
  stepLimit : Nat := 0

/-- The functions a term calls. -/
partial def callees (t : Tm) : List Nat :=
  match t with
  | .call f a => (f :: callees a).eraseDups
  | .op1 _ a => callees a
  | .op2 _ a b => (callees a ++ callees b).eraseDups
  | .ite c a b => (callees c ++ callees a ++ callees b).eraseDups
  | _ => []

def mkCx (S : Sig) (fnNames : List String)
    (bv : Clever.Kernel.Tm .bool → IO (Option String) := fun _ => pure none) : Cx := Id.run do
  let direct : Array (List Nat) := (S.fns.map fun fn => callees fn.body).toArray
  let mut recs : List Nat := []
  for f in List.range S.fns.length do
    -- reachability from f
    let mut seen : List Nat := []
    let mut todo : List Nat := direct[f]!
    let mut fuel := S.fns.length * S.fns.length + 1
    while !todo.isEmpty && fuel > 0 do
      fuel := fuel - 1
      match todo with
      | [] => pure ()
      | g :: rest =>
        todo := rest
        if !seen.contains g then
          seen := g :: seen
          todo := todo ++ direct[g]!
    if seen.contains f then recs := f :: recs
  return { S, fnNames, recFns := recs, bv }

structure G where
  lemmas : List (String × Law)
  tys : List Ty
  names : List String
  hyps : List Tm
  claim : Tm
  /-- The script's expression arguments, translated over the law's parameters. -/
  exprs : List (String × Tm) := []

/-! ## Printing -/

def valStr : Val → String
  | .bool b => toString b
  | .bv w x => s!"{x.toNat}u{w}"
  | .unit => "()"
  | .pair a b => s!"({valStr a}, {valStr b})"
  | .tag _ k v => s!"#{k}({valStr v})"

partial def render (cx : Cx) (names : List String) : Tm → String
  | .var i => (names[i]?).getD s!"x{i}"
  | .lit v => valStr v
  | .trap _ => "trap"
  | .op1 o a =>
    let s := render cx names a
    match o with
    | .not => s!"~{s}"
    | .bnot => s!"!{s}"
    | .cast v => s!"cast{v}({s})"
    | .extract lo len => s!"bits[{lo},{len}]({s})"
    | .fst => s!"{s}.0"
    | .snd => s!"{s}.1"
    | .tag _ k => s!"#{k}({s})"
    | .isTag k => s!"({s} is #{k})"
    | .untag k => s!"{s}.as#{k}"
  | .op2 o a b =>
    let x := render cx names a; let y := render cx names b
    match o with
    | .bin op => s!"({x} {op.sym} {y})"
    | .cmp op => s!"({x} {op.sym} {y})"
    | .eq => s!"({x} == {y})"
    | .pair => s!"({x}, {y})"
  | .ite c a b => s!"(if {render cx names c} then {render cx names a} else {render cx names b})"
  | .call f a => s!"{(cx.fnNames[f]?).getD s!"f{f}"}({render cx names a})"

def G.show (cx : Cx) (g : G) : String :=
  let hs := g.hyps.map fun h => s!"  have {render cx g.names h}\n"
  s!"{String.join hs}  show {render cx g.names g.claim}"

/-! ## Showing that a term evaluates -/

def firstSome {α β} (xs : List α) (f : α → Option β) : Option β :=
  xs.foldl (fun acc x => match acc with | some r => some r | none => f x) none

def freshFor (ts : List Tm) (g : G) : Nat :=
  ts.foldl (fun m t => max m t.varBound) g.tys.length + 1

/-- The substitution a lemma is instantiated with: its rigid variables stay. -/
def lemmaIsPat (L : Law) (i : Nat) : Bool := i < L.tys.length && !L.rigid.contains i

mutual

/-- A proof of `s == s` ("`s` evaluates") in goal `g`. -/
partial def defP (cx : Cx) (g : G) (s : Tm) (depth : Nat := 6) : Option Proof :=
  if s.simple && (wt cx.S g.tys s).isSome then some .simpleDef else
  if depth == 0 then none else
  -- an evaluated position of a hypothesis
  let viaHyp := firstSome g.hyps.zipIdx fun (h, i) =>
    if occurs s h then
      let y := freshFor [h] g
      let P := replaceT s (.var y) h
      if P.strictIn y then some (Proof.defSub P y (.hyp i)) else none
    else none
  match viaHyp with
  | some p => some p
  | none =>
  -- an evaluated position of a lemma instance
  let viaLemma := firstSome g.lemmas.zipIdx fun ((_, L), k) =>
    firstSome (subterms L.claim) fun u =>
      match u with
      | .call .. =>
        match mtch (lemmaIsPat L) u.norm s (Array.replicate L.tys.length none) with
        | some σ0 =>
          match instP cx g k L σ0 (depth - 1) with
          | some (inst, pinst) =>
            let instN := inst.norm
            let pN := if instN == inst then pinst else Proof.norm inst pinst
            let y := freshFor [instN] g
            let P := replaceT s (.var y) instN
            if P.strictIn y then some (Proof.defSub P y pN) else none
          | none => none
        | none => none
      | _ => none
  match viaLemma with
  | some p => some p
  | none =>
  -- its calls evaluate: generalize them
  match s with
  | .call .. => none
  | _ => genClose cx g (Tm.defined s) depth

/-- Close `target` (a claim that needs only that its calls evaluate: `s == s`, or "is a
Boolean") by generalizing its outermost calls, larger ones first. -/
partial def genClose (cx : Cx) (g : G) (target : Tm) (depth : Nat) : Option Proof :=
  let cs := (maxCalls target).toArray.qsort (fun a b => a.size > b.size) |>.toList
  match cs with
  | [] =>
    -- no call left: the target itself must be a simple fact
    match target with
    | .op2 .eq t t' => if t == t' && t.simple && (wt cx.S g.tys t).isSome then some .simpleDef else
        -- or a part a hypothesis shows evaluates (a side of an equation): generalized
        genHypPart cx g target depth
    | .ite b (.lit (.bool true)) (.lit (.bool true)) =>
      if b.simple && wt cx.S g.tys b == some .bool then some .simpleDef else genHypPart cx g target depth
    | _ => none
  | c :: _ =>
    match defP cx g c (depth - 1), wt cx.S g.tys c with
    | some pd, some T =>
      let z := g.tys.length
      let P := replaceT c (.var z) target
      let g' : G := { g with tys := g.tys ++ [T], names := g.names ++ [s!"_{z}"] }
      (genClose cx g' P depth).map fun p => Proof.gen P T c pd p
    | _, _ => none

/-- Close `target` by generalizing a part of it that is a side of an equation among the
hypotheses (so it evaluates): `m == m` makes the measure `m`, a term with a trap in a branch,
a value. -/
partial def genHypPart (cx : Cx) (g : G) (target : Tm) (depth : Nat) : Option Proof :=
  if depth == 0 then none else
  let sides := g.hyps.flatMap fun h => match h with
    | .op2 .eq l r | .op2 (.cmp _) l r => [l, r]
    | _ => []
  let cands := (sides.filter fun u => !u.simple && occurs u target).toArray.qsort (fun a b => a.size > b.size) |>.toList
  match cands with
  | [] => none
  | c :: _ =>
    match defP cx g c (depth - 1), wt cx.S g.tys c with
    | some pd, some T =>
      let z := g.tys.length
      let P := replaceT c (.var z) target
      let g' : G := { g with tys := g.tys ++ [T], names := g.names ++ [s!"_{z}"] }
      (genClose cx g' P (depth - 1)).map fun p => Proof.gen P T c pd p
    | _, _ => none

/-- Lemma `k` at the matched substitution: the instance and its proof. -/
partial def instP (cx : Cx) (g : G) (k : Nat) (L : Law) (σ0 : Array (Option Tm)) (depth : Nat) :
    Option (Tm × Proof) := do
  let (σ, pds) ← instArgs cx g L σ0 depth
  -- a lemma's hypotheses must be hypotheses of the goal (an in-bounds fact, `i < len(b)`)
  let phs ← L.hyps.mapM fun h => (g.hyps.idxOf? (h.subst σ)).map Proof.hyp
  pure (L.claim.subst σ, .inst k σ pds phs)

/-- The arguments of a lemma at the matched substitution, each shown to evaluate. -/
partial def instArgs (cx : Cx) (g : G) (L : Law) (σ0 : Array (Option Tm)) (depth : Nat) :
    Option (List Tm × List Proof) := do
  let mut σ : List Tm := []
  for i in List.range L.tys.length do
    if L.rigid.contains i then σ := σ ++ [.var i]
    else
      match σ0[i]? with
      | some (some t) => σ := σ ++ [t]
      -- a variable the pattern does not mention: itself, when the goal has it at this type
      | _ => σ := σ ++ [.var i]
  let mut pds : List Proof := []
  for (s, T) in σ.zip L.tys do
    if wt cx.S g.tys s != some T then none
    pds := pds ++ [← defP cx g s depth]
  pure (σ, pds)

end

/-- A proof that `b` evaluates to a Boolean. -/
def boolP (cx : Cx) (g : G) (b : Tm) : Option Proof :=
  if b.simple && wt cx.S g.tys b == some .bool then some .simpleDef else
  -- a hypothesis: it holds, so it is a Boolean
  match g.hyps.idxOf? b with
  | some i =>
    let y := freshFor [b] g
    some (.rwBool false true (.ite (.var y) .tt .tt) y b (.hyp i) (.norm .tt (.eval 0)))
  | none =>
    match g.hyps.idxOf? b.bnot with
    | some i =>
      let y := freshFor [b] g
      some (.rwBool false false (.ite (.var y) .tt .tt) y b (.hyp i) (.norm .tt (.eval 0)))
    | none =>
      match genClose cx g b.isBool 6 with
      | some p => some p
      | none =>
        -- at an evaluated position of a hypothesis (the test of a conjunction that holds):
        -- it evaluates, so as a new Boolean variable it is a Boolean
        if wt cx.S g.tys b != some .bool then none else
        firstSome g.hyps.zipIdx fun (h, i) =>
          if !occurs b h then none else
          let y := freshFor [h, b] g
          let P := replaceT b (.var y) h
          if !P.strictIn y then none else
          let z := g.tys.length
          if !(g.hyps.all fun h => h.varBound ≤ z) then none else
          if !(g.lemmas.all fun (_, L) => L.rigid.all (· < z)) then none else
          some (.gen (.ite (.var z) .tt .tt) .bool b (.defSub P y (.hyp i)) .simpleDef)

/-- `boolP`, also for a condition that is itself an `if` (`a && b`, `a || b`) whose branches are
Booleans only under its own test (`lo == 0 || b[lo - 1] < x`): by cases on the test. -/
partial def boolPH (cx : Cx) (g : G) (b : Tm) (depth : Nat := 4) : Option Proof :=
  match boolP cx g b with
  | some p => some p
  | none =>
    if depth == 0 then none else
    match b with
    | .ite p _ _ => do
      let pdp ← boolPH cx g p (depth - 1)
      let C := b.isBool
      let y := freshFor [C] g
      let P := replaceT p (.var y) C
      let n := g.hyps.length
      let branch (val : Bool) (hyp : Tm) : Option Proof := do
        let raw := P.subst1 y (.lit (.bool val))
        let t := raw.norm
        if t.norm != t then none
        let pt ← match t with
          | .ite q (.lit (.bool true)) (.lit (.bool true)) => boolPH cx { g with hyps := g.hyps ++ [hyp] } q (depth - 1)
          | .lit (.bool true) => some (.eval 0)
          | _ => none
        pure (.rwBool false val P y p (.hyp n) (.norm t pt))
      let pt ← branch true p
      let pf ← branch false p.bnot
      pure (.cases p pdp pt pf)
    | _ => none

/-! ## Normalizing around calls that evaluate -/

/-- A projection of a pair or a test or payload of a constructor application, inside `t`. -/
partial def hasRedex (t : Tm) : Bool :=
  match t with
  | .op1 .fst (.op2 .pair ..) | .op1 .snd (.op2 .pair ..) => true
  | .op1 (.isTag _) (.op1 (.tag ..) _) | .op1 (.untag _) (.op1 (.tag ..) _) => true
  | .op1 _ a | .call _ a => hasRedex a
  | .op2 _ a b => hasRedex a || hasRedex b
  | .ite c a b => hasRedex c || hasRedex a || hasRedex b
  | _ => false

mutual
/-- The claim with its evaluating outermost calls abstracted: `(P, ss, pds)` with
`claim = P.subst (vars ++ ss)`. -/
partial def definedCalls (cx : Cx) (g : G) (t : Tm) : List (Tm × Proof) :=
  match t with
  | .call _ a =>
    -- an argument with a projection of a pair or a test of a constructor: normalized first
    -- (`len((b, i + 1).0)` is `len(b)`), so the call is not kept with it
    if hasRedex a then definedCalls cx g a else
    match defP cx g t with
    | some pd => [(t, pd)]
    | none => definedCalls cx g a
  -- the payload of a constructor tested or read, and the component a projection drops: once
  -- they are values, `norm` decides the test or the projection
  | .op1 o (.op1 (.tag d j) x) =>
    match o with
    | .isTag _ | .untag _ => valParts cx g x
    | _ => definedCalls cx g (.op1 (.tag d j) x)
  | .op1 .fst (.op2 .pair x y) | .op1 .snd (.op2 .pair y x) =>
    definedCalls cx g x ++ valParts cx g y
  | .op2 .eq (.op1 (.tag _ _) x) (.op1 (.tag _ _) y) =>
    valParts cx g x ++ valParts cx g y
  | .op1 _ a => definedCalls cx g a
  | .op2 _ a b => definedCalls cx g a ++ definedCalls cx g b
  | .ite c a b => definedCalls cx g c ++ definedCalls cx g a ++ definedCalls cx g b
  | _ => []

/-- The parts of a constructor or tuple term that are not values, each shown to evaluate
(abstracting them makes the term a value), or else the calls inside them. -/
partial def valParts (cx : Cx) (g : G) (t : Tm) : List (Tm × Proof) :=
  if t.isVal then [] else
  match t with
  | .op2 .pair a b => valParts cx g a ++ valParts cx g b
  | .op1 (.tag _ _) a => valParts cx g a
  | _ =>
    match defP cx g t with
    | some pd => [(t, pd)]
    | none => definedCalls cx g t
end

/-- The calls shown to evaluate that have no call in their argument. -/
partial def innerDefinedCalls (cx : Cx) (g : G) (t : Tm) : List (Tm × Proof) :=
  match t with
  | .call _ a =>
    let inner := innerDefinedCalls cx g a
    if (allCalls a).isEmpty then
      match defP cx g t with
      | some pd => [(t, pd)]
      | none => []
    else inner
  | .op1 _ a => innerDefinedCalls cx g a
  | .op2 _ a b => innerDefinedCalls cx g a ++ innerDefinedCalls cx g b
  | .ite c a b => innerDefinedCalls cx g c ++ innerDefinedCalls cx g a ++ innerDefinedCalls cx g b
  | _ => []

def abstractDefined (cx : Cx) (g : G) (c : Tm) (inner : Bool := false) :
    Tm × List Tm × List Proof := Id.run do
  -- the outermost calls shown to evaluate (inside a call that is not, those of its argument),
  -- or with `inner` the innermost ones (so that the arguments of the others are normalized)
  let found := if inner then innerDefinedCalls cx g c else definedCalls cx g c
  let cs := found.toArray.qsort (fun a b => a.1.size > b.1.size) |>.toList
  let mut P := c
  let mut ss : List Tm := []
  let mut pds : List Proof := []
  for (s, pd) in cs do
    if !ss.contains s && occurs s P then
      P := replaceT s (.var (g.tys.length + ss.length)) P
      ss := ss ++ [s]
      pds := pds ++ [pd]
  return (P, ss, pds)

def idSubst (g : G) (ss : List Tm) : List Tm := (List.range g.tys.length).map Tm.var ++ ss

/-- `c` normalized, treating its evaluating calls as values. -/
def gnormOf (cx : Cx) (g : G) (c : Tm) (inner : Bool := false) : Tm × Tm × List Tm × List Proof :=
  let (P, ss, pds) := abstractDefined cx g c inner
  (P.norm.subst (idSubst g ss), P, ss, pds)

def eqSides : Tm → Option (Tm × Tm)
  | .op2 .eq a b => some (a, b)
  | .op2 (.cmp .eq) a b => some (a, b)
  | _ => none

def isLit : Tm → Bool
  | .lit _ => true
  | _ => false

/-! ## Words: bit-blasting -/

/-- Close a goal that is, once its evaluating calls are replaced by variables, a claim over
words and Booleans: the hypotheses of that form become premises (`mp`), the calls are
generalized (`gen`), and the solver's certificate closes the rest (`bv`). -/
def bvClose (cx : Cx) (g : G) : IO (Option Proof) := do
  let cs0 := (g.hyps ++ [g.claim]).flatMap (definedCalls cx g)
  -- components of a call's tuple (a loop's answer: the locals), as words of their own
  let callsD := cs0.map (·.1)
  let rec base : Tm → Tm
    | .op1 .fst a | .op1 .snd a => base a
    | t => t
  let projs := (g.hyps ++ [g.claim]).flatMap subterms |>.filter fun t =>
    match t with
    | .op1 .fst _ | .op1 .snd _ => callsD.contains (base t)
    | _ => false
  let cs := ((callsD ++ projs).eraseDups).toArray.qsort (fun a b => a.size > b.size) |>.toList
  -- the calls of a word or Boolean type
  let cs := cs.filter fun s => match wt cx.S g.tys s with
    | some (.bv _) | some .bool => true
    | _ => false
  let n := g.tys.length
  let abs (t : Tm) : Tm := (cs.zipIdx).foldl (fun acc (s, j) => replaceT s (.var (n + j)) acc) t
  let Γ' := g.tys ++ cs.filterMap fun s => wt cx.S g.tys s
  let isWord (t : Tm) : Bool := match toWord Γ' (abs t) with
    | some ⟨.bool, _⟩ => true
    | _ => false
  let hsel := g.hyps.zipIdx.filter fun (h, _) => isWord h
  let F := hsel.foldr (fun (h, _) acc => Tm.imp h acc) g.claim
  match toWord Γ' (abs F) with
  | some ⟨.bool, t⟩ =>
    let some cert ← cx.bv t | return none
    -- generalize the calls, outermost first; each is shown to evaluate in the goal so far
    let rec gens (j : Nat) (P : Tm) (gj : G) : List Tm → Option Proof
      | [] => some (.bv cert)
      | s :: rest =>
        let P' := replaceT s (.var (n + j)) P
        match defP cx gj s, wt cx.S gj.tys s with
        | some pd, some T =>
          (gens (j + 1) P' { gj with tys := gj.tys ++ [T], names := gj.names ++ [s!"_{n + j}"] } rest).map
            fun p => Proof.gen P' T s pd p
        | _, _ => none
    let some pF := gens 0 F g cs | return none
    return some (hsel.foldl (fun p (h, i) => Proof.mp h p (.hyp i)) pF)
  | _ => return none

/-- `boolPH`, with the bounds of the element reads at its condition's evaluated positions shown
by the solver (`k <= len && (k == len || b[k] == 0)`: `b[k]` is in bounds where it is read). -/
partial def boolPE (cx : Cx) (g : G) (b : Tm) (depth : Nat := 4) : EM (Option Proof) := do
  if let some p := boolPH cx g b then return some p
  if depth == 0 then return none
  -- an element read whose bound follows from the hypotheses: the bound, then again
  for u in strictCalls b do
    let .call f (.op2 .pair xs i) := u | continue
    if !((cx.fnNames[f]?).getD "").startsWith "$get" then continue
    if (defP cx g u).isSome then continue
    let some (.data d) := wt cx.S g.tys xs | continue
    let some lenF := cx.fnNames.idxOf? s!"$len{d}" | continue
    let bound := Tm.op2 (.cmp .ult) i (.call lenF xs)
    if g.hyps.contains bound then continue
    if let some pb ← bvClose cx { g with claim := bound } then
      if let some p ← boolPE cx { g with hyps := g.hyps ++ [bound] } b (depth - 1) then
        return some (.cut bound pb p)
  match b with
  | .ite p _ _ =>
    let some pdp ← boolPE cx g p (depth - 1) | return none
    let C := b.isBool
    let y := freshFor [C] g
    let P := replaceT p (.var y) C
    let n := g.hyps.length
    let branch (val : Bool) (hyp : Tm) : EM (Option Proof) := do
      let raw := P.subst1 y (.lit (.bool val))
      let t := raw.norm
      if t.norm != t then return none
      let pt? ← match t with
        | .ite q (.lit (.bool true)) (.lit (.bool true)) => boolPE cx { g with hyps := g.hyps ++ [hyp] } q (depth - 1)
        | .lit (.bool true) => pure (some (.eval 0))
        | _ => pure none
      return pt?.map fun pt => .rwBool false val P y p (.hyp n) (.norm t pt)
    let some pt ← branch true p | return none
    let some pf ← branch false p.bnot | return none
    return some (.cases p pdp pt pf)
  | _ => return none

/-! ## Conjunctions among the hypotheses -/

/-- The goal with its hypotheses at `todo` split at their conjunctions: from `a && b` (`if a
then b else false`), `a` (by cases on `a`: when it is false the hypothesis is `false`) and
`b` (the hypothesis with `a` true), so that `simp` can use them one by one. -/
partial def splitHyps (cx : Cx) (g : G) (todo : List Nat) (k : G → EM Proof) : EM Proof := do
  match todo with
  | [] => k g
  | ih :: rest =>
    let some h := g.hyps[ih]? | splitHyps cx g rest k
    match h with
    | .ite a b (.lit (.bool false)) =>
      if a == .tt || a == .ff then return ← splitHyps cx g rest k
      let some pd ← boolPE cx g a | return ← splitHyps cx g rest k
      let y := freshFor [h] g
      let P := replaceT a (.var y) h
      let n := g.hyps.length
      let pA : Proof := .cases a pd (.hyp n)
        (.absurd (.norm (P.subst1 y .ff) (.rwBool true false P y a (.hyp n) (.hyp ih))))
      let g1 := { g with hyps := g.hyps ++ [a] }
      let bt := (P.subst1 y .tt).norm
      if bt.norm != bt || bt == .tt || g1.hyps.contains bt then
        return .cut a pA (← splitHyps cx g1 (rest ++ [n]) k)
      let pB : Proof := .norm (P.subst1 y .tt) (.rwBool true true P y a (.hyp n) (.hyp ih))
      let g2 := { g1 with hyps := g1.hyps ++ [bt] }
      return .cut a pA (.cut bt pB (← splitHyps cx g2 (rest ++ [n, n + 1]) k))
    | _ => splitHyps cx g rest k

/-! ## The simplifier -/

partial def simp (cx : Cx) (lemmas : List String) (g : G) (fuel : Nat := 200)
    (withHyps : Bool := true) : EM Proof := do
  if fuel == 0 then throw s!"simp: no progress after 200 steps\n{g.show cx}"
  if let some r := cx.steps then
    let n ← r.modifyGet fun n => (n, n + 1)
    if n ≥ cx.stepLimit then throw s!"simp: no proof within {cx.stepLimit} steps\n{g.show cx}"
  if (← IO.getEnv "CLEVER_SIMP_TRACE").isSome then IO.eprintln s!"--- simp {fuel}\n{g.show cx}"
  let c := g.claim
  let step (g' : G) : EM Proof := simp cx lemmas g' (fuel - 1) withHyps
  let isHelperFn (f : Nat) : Bool := ((cx.fnNames[f]?).getD "").startsWith "$"
  -- Functions named by user-supplied `simp [L, ..]` lemmas stay opaque instead of being eagerly
  -- unfolded (for equations `l == r`, only callees in `l`; for property lemmas, callees in `L.claim`).
  let opaqueFns : List Nat := ((g.lemmas.filter fun (n, _) => lemmas.contains n).flatMap fun (_, L) =>
    let src := match eqSides L.claim with
      | some (l, _) => [l, l.norm]
      | none => [L.claim, L.claim.norm]
    (src.flatMap callees).filter (!isHelperFn ·)).eraseDups
  -- a lemma with hypotheses (a measure's induction hypothesis or conditional user lemma):
  -- returns `(σ, pds, phs)` so callers can build either `.inst` or `.rwLaw`.
  let instRaw (L : Law) (σ0 : Array (Option Tm)) : EM (Option (List Tm × List Proof × List Proof)) := do
    if L.hyps.isEmpty then
      return (instArgs cx g L σ0 6).map fun (σ, pds) => (σ, pds, [])
    if !withHyps then return none
    let some (σ, pds) := instArgs cx g L σ0 6 | return none
    let mut phs : List Proof := []
    for h in L.hyps.map (Tm.subst σ) do
      let r : Option Proof ← tryCatch (some <$> simp cx lemmas { g with claim := h } 40 false)
        (fun _ => pure none)
      match r with
      | some p => phs := phs ++ [p]
      | none => return none
    return some (σ, pds, phs)
  let instH (k : Nat) (L : Law) (σ0 : Array (Option Tm)) : EM (Option (Tm × Proof)) := do
    return (← instRaw L σ0).map fun (σ, pds, phs) => (L.claim.subst σ, .inst k σ pds phs)
  -- 1. close
  if c == .tt then return .eval 0
  if let some i := g.hyps.idxOf? c then return .hyp i
  if let some i := g.hyps.idxOf? .ff then return .absurd (.hyp i)
  for (h, i) in g.hyps.zipIdx do
    if let some j := g.hyps.idxOf? h.bnot then
      -- `h` and `!h`: false
      let y := freshFor [h] g
      return .absurd (.norm (Tm.bnot .tt) (.rwBool true true (Tm.bnot (.var y)) y h (.hyp i) (.hyp j)))
  if let .op2 .eq a b := c then
    if a == b then
      if let some p := defP cx g a then return p
      if (← IO.getEnv "CLEVER_SIMP_TRACE").isSome then IO.eprintln s!"close: no defP for {render cx g.names a}"
  -- 1b. a conjunction among the hypotheses: its parts
  if withHyps then
    for (h, i) in g.hyps.zipIdx do
      if let .ite a _ (.lit (.bool false)) := h then
        if !isLit a && !g.hyps.contains a && (← boolPE cx g a).isSome then
          return ← splitHyps cx g [i] step
  -- 1c. an `if` among the hypotheses whose condition is known: its branch
  if withHyps then
    for (h, i) in g.hyps.zipIdx do
      if let .ite a _ _ := h then
        if isLit a then continue
        let val? : Option (Bool × Nat) := match g.hyps.idxOf? a with
          | some j => some (true, j)
          | none => (g.hyps.idxOf? a.bnot).map (false, ·)
        let some (val, j) := val? | continue
        let y := freshFor [h] g
        let P := replaceT a (.var y) h
        let raw := P.subst1 y (.lit (.bool val))
        let t := raw.norm
        if t.norm != t || g.hyps.contains t || t == .tt then continue
        return .cut t (.norm raw (.rwBool true val P y a (.hyp j) (.hyp i))) (← step { g with hyps := g.hyps ++ [t] })
  -- 2. normalize: as it is, then with the calls that evaluate as values (outermost, then
  -- innermost, so that the arguments of calls are simplified too)
  if c.norm != c then
    return .norm c.norm (← step { g with claim := c.norm })
  for inner in [false, true] do
    let (c', P, ss, pds) := gnormOf cx g c inner
    if c' != c then
      return .gnorm P ss pds (← step { g with claim := c' })
  -- 3. rewrite with hypotheses
  for (h, i) in g.hyps.zipIdx do
    if let some (l, r) := eqSides h then
      if !isLit l && l != r && occurs l c && !occurs l r then
        if let .op2 .eq _ _ := h then
          let y := freshFor [c] g
          let P := replaceT l (.var y) c
          return .rw false P y l r (.hyp i) (← step { g with claim := P.subst1 y r })
    if !isLit h && h != c && occurs h c then
      let y := freshFor [c] g
      let P := replaceT h (.var y) c
      return .rwBool false true P y h (.hyp i) (← step { g with claim := P.subst1 y .tt })
    if let .op1 .bnot b := h then
      if !isLit b && occurs b c then
        let y := freshFor [c] g
        let P := replaceT b (.var y) c
        return .rwBool false false P y b (.hyp i) (← step { g with claim := P.subst1 y .ff })
  -- 4. instantiate lemmas (and rewrite directly with user-supplied equational lemmas via `rwLaw`)
  for ((name, L), k) in g.lemmas.zipIdx do
    -- the induction hypotheses, the laws named, and the facts (not equations) of derived
    -- instances (`Eq.reflexive<E>`)
    let eq? := eqSides L.claim
    let isEq := eq?.isSome
    if (name == "ih" || lemmas.contains name || (name.contains '<' && !isEq)) &&
        (L.hyps.isEmpty || name == "ih" || lemmas.contains name) then
      -- Direct opaque rewrite for user-supplied equational lemmas (`==` on any type or word)
      if lemmas.contains name then
        if let some (lPat, _) := eq? then
          if !isLit lPat then
            for pat in [lPat, lPat.norm].eraseDups do
              if let .var _ := pat then continue
              for u in subterms c do
                if let some σ0 := mtch (lemmaIsPat L) pat u (Array.replicate L.tys.length none) then
                  if let some (σ, pds, phs) ← instRaw L σ0 then
                    if let some (lσ, rσ) := eqSides (L.claim.subst σ) then
                      if lσ == u && lσ != rσ && !occurs lσ rσ then
                        let y := freshFor [c] g
                        let P := replaceT u (.var y) c
                        if P.subst1 y lσ == c then
                          return .rwLaw false P y k σ pds phs (← step { g with claim := P.subst1 y rσ })
      let pat := (match eq? with
        | some (l, _) => l
        | none => L.claim).norm
      -- an induction hypothesis or user-supplied property lemma is also matched at its calls
      -- (e.g. `lower_bound_spec` matches `lowerBound(b, x)` without unfolding `lowerBound`)
      let extraPats :=
        if name == "ih" then (allCalls L.claim.norm).filter (· != pat)
        else if lemmas.contains name && !isEq then
          (allCalls L.claim.norm).filter fun u => match u with
            | .call f _ => u != pat && !isHelperFn f
            | _ => false
        else []
      let pats := pat :: extraPats
      for pat in pats do
      if let .var _ := pat then continue
      for u in subterms c do
        if let some σ0 := mtch (lemmaIsPat L) pat u (Array.replicate L.tys.length none) then
          if let some (inst, pinst) ← instH k L σ0 then
            -- the instance in normal form, as the goal is
            let instN := inst.norm
            let pN := if instN == inst then pinst else Proof.norm inst pinst
            if instN == c then return pN
            if (← IO.getEnv "CLEVER_SIMP_TRACE").isSome then IO.eprintln s!"4 {name}: instance\n  {render cx g.names instN}\n  vs {render cx g.names c}"
            if !g.hyps.contains instN && instN != .tt then
              return .cut instN pN (← step { g with hyps := g.hyps ++ [instN] })
  -- 4b. a loop with an invariant (SPEC-v3 §9.7): its exit law where the loop function is
  -- called, the invariant on entry proven by its `start` script (or `simp`), the other
  -- hypothesis (`i <= hi`, or the `while` guard) by `simp`; the facts it gives are split
  if withHyps then
    for ig in cx.invs do
      let some (k, L) := g.lemmas.zipIdx.reverse.findSome? fun ((n, L), k) =>
        if n == ig.name then some (k, L) else none | continue
      let pat := Tm.call ig.lf (FromCore.tupleTm ((List.range ig.names.length).map Tm.var))
      for u in allCalls c do
        let .call f _ := u | continue
        if f != ig.lf then continue
        let tr := (← IO.getEnv "CLEVER_SIMP_TRACE").isSome
        -- (a literal tuple of the locals, folded by `norm`, as a tuple of literals)
        let rec explode (t : Tm) : Tm :=
          match t with
          | .lit (.pair a b) => .op2 .pair (explode (.lit a)) (explode (.lit b))
          | .op2 .pair a b => .op2 .pair (explode a) (explode b)
          | .call f a => .call f (explode a)
          | t => t
        let some σ0 := mtch (lemmaIsPat L) pat (explode u) (Array.replicate L.tys.length none)
          | if tr then IO.eprintln s!"4b {ig.name}: no match {render cx g.names u}"
            continue
        let some (σ, pds) := instArgs cx g L σ0 6
          | if tr then IO.eprintln s!"4b {ig.name}: arguments"
            continue
        let inst := L.claim.subst σ
        if g.hyps.contains inst then continue
        let mut phs : List Proof := []
        let mut ok := true
        -- a `for` whose start may be past its bound: on `lo <= hi` (the loop runs from `lo` to
        -- `hi`); otherwise it does not run, which `simp` sees by unfolding it
        let hs := L.hyps.map (Tm.subst σ)
        let mut split? : Option Tm := none
        for (h, j) in hs.zipIdx do
          if j == 1 && ig.isFor && !g.hyps.contains h && !g.hyps.contains h.bnot then
            let r : Option Proof ← tryCatch (some <$> simp cx lemmas { g with claim := h } 60 false) (fun _ => pure none)
            if r.isNone && (boolP cx g h).isSome then split? := some h
        if let some h := split? then
          let some pd := boolP cx g h | continue
          let pt ← step { g with hyps := g.hyps ++ [h] }
          let pf ← step { g with hyps := g.hyps ++ [h.bnot] }
          return .cases h pd pt pf
        for (h, j) in hs.zipIdx do
          if let some i := g.hyps.idxOf? h then
            phs := phs ++ [.hyp i]
            continue
          let ts : List Clever.Kernel.Tactic := match (if j == 0 then ig.start? else none).map Clever.Kernel.parseScript with
            | some (.ok ts) => ts
            | _ => [.simp []]
          let gh := { g with claim := h }
          let r : Option Proof ← tryCatch (do
              match ts with
              | [.simp ls] => some <$> simp cx (lemmas ++ ls) gh 60 false
              | [.bv _] => bvClose cx gh
              | [.decide] => pure (if h.varBound == 0 then some (.eval 10000) else none)
              | _ => some <$> simp cx lemmas gh 60 false)
            (fun _ => pure none)
          match r with
          | some p => phs := phs ++ [p]
          | none =>
            if tr then IO.eprintln s!"4b {ig.name}: hypothesis {j} not proven: {render cx g.names h}"
            ok := false; break
        if !ok then continue
        let pI : Proof := .inst k σ pds phs
        let instN := inst.norm
        let (inst, pI) := if instN != inst && instN.norm == instN then (instN, Proof.norm inst pI) else (inst, pI)
        if g.hyps.contains inst then continue
        return .cut inst pI (← splitHyps cx { g with hyps := g.hyps ++ [inst] } [g.hyps.length] step)
  -- 3c. calls of one function whose arguments differ in words the solver shows equal
  -- (`f(b, (i + 1) - 1)` in the claim, `f(b, i)` in a hypothesis): the claim's word becomes the
  -- other one, so that the calls are one term
  if withHyps then
    let callsC := allCalls c
    let callsAll := (callsC ++ g.hyps.flatMap allCalls).eraseDups
    let rec parts (t : Tm) : List Tm :=
      match t with
      | .op2 .pair x y => x :: parts y
      | t => [t]
    for u in callsC do
      let .call f a := u | continue
      for v in callsAll do
        let .call f' a' := v | continue
        if f != f' || u == v then continue
        -- (here before unfolding: functions that are not recursive, which `5` would unfold)
        if cx.recFns.contains f then continue
        let (pa, pb) := (parts a, parts a')
        if pa.length != pb.length then continue
        let diffs := (pa.zip pb).filter fun (x, y) => x != y
        let some (x, y) := diffs.head? | continue
        if diffs.length != 1 then continue
        -- `x` (in the claim) becomes `y` (no larger: the claim's call is then the other one)
        if y.size > x.size then continue
        if !callsC.contains u then continue
        if y.size == x.size && callsC.contains v then continue
        let some (.bv _) := wt cx.S g.tys x | continue
        if (wt cx.S g.tys y).isNone then continue
        let eqT := Tm.eq x y
        if let some pe ← bvClose cx { g with claim := eqT } then
          let n := g.hyps.length
          let z := freshFor [c, x, y] g
          let P := replaceT x (.var z) c
          return .cut eqT pe (.rw false P z x y (.hyp n) (← step { g with hyps := g.hyps ++ [eqT], claim := P.subst1 z y }))
  -- 5. unfold
  for u in (allCalls c).reverse ++ allCalls c do
    if let .call f a := u then
      if let some fn := cx.S.fns[f]? then
        if let some pd := defP cx g a then
          let body := fn.body.subst [a]
          let (nb, _, _, _) := gnormOf cx g body
          let decided := match nb with
            | .ite .. => false
            | _ => true
          -- in a measure induction, a recursive call at variables is unfolded: the calls of
          -- its body are at smaller measures, where the hypothesis applies
          let atVars := (allCalls a).isEmpty && a.isVal &&
            g.lemmas.any (fun (n, L) => n == "ih" && !L.hyps.isEmpty) &&
            -- (not the sequence operations: the induction is not on them)
            !((cx.fnNames[f]?).getD "").startsWith "$"
          if !opaqueFns.contains f && (!cx.recFns.contains f || decided || atVars) then
            let y := freshFor [c] g
            let P := replaceT u (.var y) c
            return .unfold false P y f a pd (← step { g with claim := P.subst1 y body })
  -- 6. words: the solver; or hypotheses over words that contradict each other
  if let some p ← bvClose cx g then return p
  if !g.hyps.isEmpty then
    if let some p ← bvClose cx { g with claim := .ff } then return .absurd p
  -- 6a. the steps that ask the solver, when nothing cheaper applied
  -- a condition of the claim over words that follows from the hypotheses (or whose negation
  -- does): a hypothesis (`n - 1` under `n != 0` loses its trap)
  if withHyps then
    for b in (iteConds c).eraseDups do
      if g.hyps.contains b || g.hyps.contains b.bnot then continue
      -- (small conditions over words only: the guards of checked arithmetic)
      if !b.simple || b.size > 12 then continue
      if let some pb ← bvClose cx { g with claim := b } then
        return .cut b pb (← step { g with hyps := g.hyps ++ [b] })
      if let some pb ← bvClose cx { g with claim := b.bnot } then
        return .cut b.bnot pb (← step { g with hyps := g.hyps ++ [b.bnot] })
  -- 4a. an element read whose bound follows from the hypotheses over words: the bound as a
  -- hypothesis, so that the in-bounds lemma shows the read evaluates
  if withHyps then
    for u in allCalls c do
      let .call f (.op2 .pair xs i) := u | continue
      if !((cx.fnNames[f]?).getD "").startsWith "$get" then continue
      if (defP cx g u).isSome then continue
      let some (.data d) := wt cx.S g.tys xs | continue
      let some lenF := cx.fnNames.idxOf? s!"$len{d}" | continue
      let bound := Tm.op2 (.cmp .ult) i (.call lenF xs)
      if g.hyps.contains bound then continue
      if let some pb ← bvClose cx { g with claim := bound } then
        return .cut bound pb (← step { g with hyps := g.hyps ++ [bound] })
  -- 3b. an implication among the hypotheses (`if a then b else true`, an induction hypothesis
  -- or a lemma instance) whose premise is a hypothesis or follows from them over words: `b`
  if withHyps then
    for (h, i) in g.hyps.zipIdx do
      if let .ite a b (.lit (.bool true)) := h then
        if b == .tt || isLit a then continue
        let y := freshFor [h] g
        let P := replaceT a (.var y) h
        let bt := (P.subst1 y .tt).norm
        if bt.norm != bt || g.hyps.contains bt || bt == .tt then continue
        let pa? : Option Proof ← match g.hyps.idxOf? a with
          | some j => pure (some (.hyp j))
          | none => bvClose cx { g with claim := a }
        if let some pa := pa? then
          let n := g.hyps.length
          let pB : Proof := .cut a pa (.norm (P.subst1 y .tt) (.rwBool true true P y a (.hyp n) (.hyp i)))
          return .cut bt pB (← step { g with hyps := g.hyps ++ [bt] })
  -- 3c (recursive functions). calls of one function whose arguments differ in words the solver shows equal
  -- (`f(b, (i + 1) - 1)` in the claim, `f(b, i)` in a hypothesis): the claim's word becomes the
  -- other one, so that the calls are one term
  if withHyps then
    let callsC := allCalls c
    let callsAll := (callsC ++ g.hyps.flatMap allCalls).eraseDups
    let rec parts2 (t : Tm) : List Tm :=
      match t with
      | .op2 .pair x y => x :: parts2 y
      | t => [t]
    for u in callsC do
      let .call f a := u | continue
      for v in callsAll do
        let .call f' a' := v | continue
        if f != f' || u == v then continue
        let (pa, pb) := (parts2 a, parts2 a')
        if pa.length != pb.length then continue
        let diffs := (pa.zip pb).filter fun (x, y) => x != y
        let some (x, y) := diffs.head? | continue
        if diffs.length != 1 then continue
        -- `x` (in the claim) becomes `y` (no larger: the claim's call is then the other one)
        if y.size > x.size then continue
        if !callsC.contains u then continue
        if y.size == x.size && callsC.contains v then continue
        let some (.bv _) := wt cx.S g.tys x | continue
        if (wt cx.S g.tys y).isNone then continue
        let eqT := Tm.eq x y
        if let some pe ← bvClose cx { g with claim := eqT } then
          let n := g.hyps.length
          let z := freshFor [c, x, y] g
          let P := replaceT x (.var z) c
          return .cut eqT pe (.rw false P z x y (.hyp n) (← step { g with hyps := g.hyps ++ [eqT], claim := P.subst1 z y }))
  -- 6c. unfold a recursive call whose first test follows from the hypotheses over words (a
  -- spec function at `i + 1` under `i < len`), or whose negation does
  if withHyps then
    for u in (strictCalls c).reverse do
      if let .call f a := u then
        if !cx.recFns.contains f || opaqueFns.contains f then continue
        -- (not at variables alone: the claim is about the call as it is)
        let rec onlyVars : Tm → Bool
          | .var _ => true
          | .op2 .pair x y => onlyVars x && onlyVars y
          | _ => false
        if onlyVars a then continue
        -- (not the function an induction hypothesis is about: that one is for it)
        if g.lemmas.any (fun (n, L) => n == "ih" && (allCalls L.claim).any fun | .call f' _ => f' == f | _ => false) then continue
        if let some fn := cx.S.fns[f]? then
          if let some pd := defP cx g a then
            let body := fn.body.subst [a]
            -- the first test with the argument's parts as values (so that its projections
            -- go), then the parts put back
            let base := freshFor [c, a] g
            let rec absArg (t : Tm) (k : Nat) : Tm × List Tm × Nat :=
              match t with
              | .op2 .pair x y =>
                let (x', xs, k) := absArg x k
                let (y', ys, k) := absArg y k
                (.op2 .pair x' y', xs ++ ys, k)
              | .var _ | .lit _ => (t, [], k)
              | _ => (.var k, [t], k + 1)
            let (a', parts, _) := absArg a base
            let nb := (fn.body.subst [a']).norm
            let back (t : Tm) : Tm := parts.zipIdx.foldl (fun acc (pt, j) => acc.subst1 (base + j) pt) t
            if let .ite c0' _ _ := nb then
              let c0 := back c0'
              if g.hyps.contains c0 || g.hyps.contains c0.bnot then continue
              if g.hyps.contains c0 || g.hyps.contains c0.bnot then continue
              let dec ← (do
                if (← bvClose cx { g with claim := c0 }).isSome then return true
                return (← bvClose cx { g with claim := c0.bnot }).isSome)
              if dec then
                let y := freshFor [c] g
                let P := replaceT u (.var y) c
                return .unfold false P y f a pd (← step { g with claim := P.subst1 y body })
  -- 6b. unfold a recursive call whose first test is decided (a list of known shape: its
  -- next test, on the index or the length, is split below)
  for u in (allCalls c).reverse do
    if let .call f a := u then
      if let some fn := cx.S.fns[f]? then
        if let some pd := defP cx g a then
          let body := fn.body.subst [a]
          let (nb, _, _, _) := gnormOf cx g body
          let headDecided := match nb, body with
            | .ite c' .., .ite c0 .. => c' != c0 && c' != c0.norm && c' != (gnormOf cx g c0).1
            | _, _ => false
          let ihFn := g.lemmas.any fun (n, L) => n == "ih" && (allCalls L.claim).any fun | .call f' _ => f' == f | _ => false
          -- (the function an induction hypothesis is about is unfolded only at a constructor)
          let atCtor := (subterms a).any fun | .op1 (.tag ..) _ => true | _ => false
          if !opaqueFns.contains f && cx.recFns.contains f && headDecided && (!ihFn || atCtor) then
            let y := freshFor [c] g
            let P := replaceT u (.var y) c
            return .unfold false P y f a pd (← step { g with claim := P.subst1 y body })
  -- 7. split the claim
  match c with
  | .ite h c₀ (.lit (.bool true)) =>
    if let some pd := boolP cx g h then
      return .intro pd (← step { g with hyps := g.hyps ++ [h], claim := c₀ })
  | .ite a _ (.lit (.bool false)) =>
    -- a conjunction: the first part, then the rest with it as a hypothesis
    let pa ← step { g with claim := a }
    return .cut a pa (← step { g with hyps := g.hyps ++ [a] })
  | _ => pure ()
  for b in iteConds c do
    if !g.hyps.contains b && !g.hyps.contains b.bnot then
      if let some pd ← boolPE cx g b then
        let pt ← step { g with hyps := g.hyps ++ [b] }
        let pf ← step { g with hyps := g.hyps ++ [b.bnot] }
        return .cases b pd pt pf
  throw s!"simp cannot close the goal\n{g.show cx}"

/-! ## Induction and case analysis -/

def inductP (cx : Cx) (g : G) (x : Nat) (gen : List Nat) (withIH : Bool)
    (k : G → EM Proof) : EM Proof := do
  unless g.hyps.isEmpty do throw "induction: the goal has hypotheses (use it before `intro`)"
  let some (.data d) := g.tys[x]? | throw "induction: the parameter is not of an enum type"
  let some cs := cx.S.datas[d]? | throw "induction: unknown datatype"
  let Gs := x :: gen
  let xn := (g.names[x]?).getD s!"x{x}"
  let mut ps : List Proof := []
  for (T, kk) in cs.zipIdx do
    let fields := spine T
    let Γ' := g.tys ++ fields
    let ihs := if withIH then ihLaws Γ' Gs g.claim x d g.tys.length T else []
    let g' : G := {
      lemmas := g.lemmas ++ ihs.map fun L => ("ih", L)
      tys := Γ'
      names := g.names ++ (List.range fields.length).map fun j => s!"{xn}.{j}"
      hyps := []
      claim := caseClaim g.claim x d kk g.tys.length T }
    -- the kernel adds the induction hypotheses whether the script uses them or not
    let p ← k { g' with lemmas := g.lemmas ++ (ihLaws Γ' Gs g.claim x d g.tys.length T).map fun L =>
                  ((if withIH then "ih" else "_"), L) }
    ps := ps ++ [p]
  return .induct x Gs ps

/-! ## Running a script -/

def paramIdx (g : G) (n : String) : EM Nat :=
  match g.names.idxOf? n with
  | some i => pure i
  | none => throw s!"`{n}` is not a variable of the goal ({", ".intercalate g.names})"

/-- Well-founded induction on the `w`-bit measure `m`, generalizing `G`: the case has the
measure's value as a new variable `z`, the hypothesis `m == z`, and the lemma `ih`: the claim
wherever the measure is below `z`. -/
def measureP (cx : Cx) (g : G) (m : Tm) (gen : List Nat) (k : G → EM Proof) : EM Proof := do
  let some (.bv w) := wt cx.S g.tys m | throw "induction: the measure is not a word"
  let some pd := defP cx g m | throw "induction: cannot show that the measure evaluates"
  let z := g.tys.length
  -- the goal's hypotheses stay, and the induction hypothesis holds where they hold
  let L := measureLaw g.tys gen g.claim m w g.hyps
  let p ← k { g with lemmas := g.lemmas ++ [("ih", L)], tys := g.tys ++ [.bv w],
                     names := g.names ++ ["measure"], hyps := g.hyps ++ [.eq m (.var z)] }
  return .measure m w gen pd p

/-- Mutual induction on `x` with the family `fam` (its first member the goal's). -/
def minductFam (cx : Cx) (g : G) (x : Nat) (gen : List Nat) (fam : List (Nat × Tm))
    (k : G → EM Proof) : EM Proof := do
  let Gs := x :: gen
  let xn := (g.names[x]?).getD s!"x{x}"
  let mut ps : List Proof := []
  for q in fam do
    let some cs := cx.S.datas[q.1]? | throw "induction: unknown datatype"
    for (T, kk) in cs.zipIdx do
      let fields := spine T
      let Γ' := g.tys.set x (.data q.1) ++ fields
      let ihs := mihLaws fam Γ' Gs x g.tys.length T
      ps := ps ++ [← k {
        lemmas := g.lemmas ++ ihs.map fun L => ("ih", L)
        tys := Γ'
        names := g.names ++ (List.range fields.length).map fun j => s!"{xn}.{j}"
        hyps := []
        claim := q.2.subst1 x (.op1 (.tag q.1 kk) (spineTm g.tys.length T))
        exprs := g.exprs }]
  return .minduct x Gs fam ps

/-- Mutual induction on `x`: the goal's claim and, for each law named, its claim for another
enum (its parameters matched by name with the goal's, the one of an enum type left over
becoming `x`); the cases are those of `mcases`, with every member's claim at the fields of a
member type as `ih`. -/
def minductP (cx : Cx) (g : G) (x : Nat) (gen : List Nat) (withs : List String)
    (k : G → EM Proof) : EM Proof := do
  unless g.hyps.isEmpty do throw "induction: the goal has hypotheses (use it before `intro`)"
  let some (.data d) := g.tys[x]? | throw "induction: the parameter is not of an enum type"
  let mut fam : List (Nat × Tm) := [(d, g.claim)]
  for ln in withs do
    let some rl := cx.stmts.lookup ln | throw s!"induction: `{ln}` is not a law the data kernel translated"
    let mut σ : List Tm := []
    let mut dj : Option Nat := none
    for (pn, T) in rl.params do
      match g.names.idxOf? pn with
      | some i =>
        if i != x && g.tys[i]? == some T then σ := σ ++ [.var i]
        else match T with
          | .data d' => if dj.isNone then dj := some d'; σ := σ ++ [.var x] else throw s!"induction: `{ln}` has two parameters of enum types not in the goal"
          | _ => throw s!"induction: parameter `{pn}` of `{ln}` does not match the goal's"
      | none =>
        match T with
        | .data d' =>
          if dj.isNone then dj := some d'; σ := σ ++ [.var x]
          else throw s!"induction: `{ln}` has two parameters of enum types not in the goal"
        | _ => throw s!"induction: parameter `{pn}` of `{ln}` is not a parameter of the goal"
    let some d' := dj | throw s!"induction: `{ln}` has no parameter of another enum type"
    fam := fam ++ [(d', rl.law.claim.subst σ)]
  minductFam cx g x gen fam k

/-- A lemma by name: its position in the goal's lemmas. -/
def lemmaIdx (g : G) (n : String) : EM (Nat × Law) :=
  match (g.lemmas.zipIdx.reverse.find? (·.1.1 == n)) with
  | some ((_, L), k) => pure (k, L)
  | none => throw s!"`{n}` is not a law proven before this one (over data, a lemma must be proven by the data kernel or translated by it)"

/-- Law `n` at the script's argument expressions, or (`args = none`) matched against `target`:
the instance and its proof. Hypotheses of the lemma are proven by `simp`. -/
def lemmaInst (cx : Cx) (g : G) (n : String) (args : Option (List String)) (target : Option Tm) :
    EM (Tm × Proof) := do
  let (k, L) ← lemmaIdx g n
  let σ0 ← match args with
    | some as =>
      let ts ← as.mapM fun a => match g.exprs.lookup a with
        | some t => pure t
        | none => throw s!"`{a}`: the data kernel could not translate this expression"
      if ts.length != (L.tys.length - L.rigid.length) then
        throw s!"`{n}` takes {L.tys.length} arguments"
      pure ((ts.map some).toArray)
    | none =>
      let some t := target | throw s!"`{n}` needs arguments here"
      let pats := [(L.claim, t), (L.claim.norm, t.norm)]
      match firstSome pats fun (pat, u) => mtch (lemmaIsPat L) pat u (Array.replicate L.tys.length none) with
      | some σ0 => pure σ0
      | none => throw s!"`{n}` does not match the goal\n{g.show cx}"
  let some (σ, pds) := instArgs cx g L σ0 6
    | throw s!"`{n}`: cannot show that its arguments evaluate (or they have the wrong types)"
  let mut phs : List Proof := []
  for h in L.hyps.map (Tm.subst σ) do
    phs := phs ++ [← simp cx [] { g with claim := h } 40 false]
  return (L.claim.subst σ, .inst k σ pds phs)

/-- Close a goal that is `true` or `s == s` after normalizing, if it is. -/
def closeTrivial (cx : Cx) (g : G) : Option Proof :=
  if g.claim == .tt then some (.eval 0)
  else if g.claim.norm == .tt then some (.norm .tt (.eval 0))
  else match g.claim with
    | .op2 .eq a b => if a == b then defP cx g a else none
    | _ => none

partial def run (cx : Cx) (ts : List Clever.Kernel.Tactic) (g : G) : EM Proof := do
  match ts with
  | [] => throw s!"the script ends with an open goal\n{g.show cx}"
  | t :: rest =>
    match t with
    | .induction spec =>
      if spec.startsWith "decreasing " then
        let e := (spec.drop 11).toString
        let some m := g.exprs.lookup e | throw s!"induction: the data kernel could not translate the measure `{e}`"
        -- every variable is generalized but those a lemma fixes
        let fixed := g.lemmas.flatMap (·.2.rigid)
        let Gs := (List.range g.tys.length).filter (!fixed.contains ·)
        return ← measureP cx g m Gs (run cx rest)
      let ws := (spec.replace "," " ").splitOn " " |>.filter (· != "")
      match ws with
      | x :: more =>
        let gen ← match more with
          | "generalizing" :: ys => (ys.takeWhile (· != "with")).mapM (paramIdx g)
          | _ => pure []
        let withs := (more.dropWhile (· != "with")).drop 1
        let xi ← paramIdx g x
        match g.tys[xi]? with
        | some (.bv _) =>
          unless withs.isEmpty do throw "induction: `with` is for enums"
          measureP cx g (.var xi) (xi :: gen) (run cx rest)
        | _ =>
          if withs.isEmpty then inductP cx g xi gen true (run cx rest)
          else minductP cx g xi gen withs (run cx rest)
      | [] => throw "`induction` needs a parameter name"
    | .cases e =>
      match g.names.idxOf? e with
      | some x =>
        match g.tys[x]? with
        | some (.data _) => inductP cx g x [] false (run cx rest)
        | some .bool =>
          let b : Tm := .var x
          let pt ← run cx rest { g with hyps := g.hyps ++ [b] }
          let pf ← run cx rest { g with hyps := g.hyps ++ [b.bnot] }
          pure (.cases b .simpleDef pt pf)
        | _ => throw s!"cases: `{e}` is neither of an enum type nor a Bool"
      | none =>
        let some b := g.exprs.lookup e
          | throw s!"cases: `{e}` is not a parameter, and the data kernel could not translate it"
        match wt cx.S g.tys b with
        | some .bool =>
          let some pd := boolP cx g b | throw s!"cases: cannot show that `{e}` evaluates"
          let pt ← run cx rest { g with hyps := g.hyps ++ [b] }
          let pf ← run cx rest { g with hyps := g.hyps ++ [b.bnot] }
          pure (.cases b pd pt pf)
        | some (.data d) =>
          let some pd := defP cx g b | throw s!"cases: cannot show that `{e}` evaluates"
          let some cs := cx.S.datas[d]? | throw "cases: unknown datatype"
          let mut ps : List Proof := []
          for (T, kk) in cs.zipIdx do
            let fields := spine T
            ps := ps ++ [← run cx rest { g with
              tys := g.tys ++ fields
              names := g.names ++ (List.range fields.length).map fun j => s!"_{e}.{j}"
              hyps := g.hyps ++ [.eq b (.op1 (.tag d kk) (spineTm g.tys.length T))] }]
          pure (.ecases b pd ps)
        | _ => throw s!"cases: `{e}` is neither a Bool nor of an enum type"
    | .simp ls => simp cx ls g
    | .rfl =>
      match g.claim with
      | .op2 .eq a b =>
        if a == b then
          match defP cx g a with
          | some p => pure p
          | none => throw s!"rfl: cannot show that the term evaluates\n{g.show cx}"
        else throw s!"rfl: the sides differ\n{g.show cx}"
      | _ => throw s!"rfl: the goal is not an equation\n{g.show cx}"
    | .decide =>
      if g.claim.varBound == 0 then pure (.eval 10000)
      else throw "decide: the claim has variables (laws over data are decided only when closed)"
    | .intro =>
      match g.claim with
      | .ite h c₀ (.lit (.bool true)) =>
        match boolP cx g h with
        | some pd => pure (.intro pd (← run cx rest { g with hyps := g.hyps ++ [h], claim := c₀ }))
        | none => throw s!"intro: cannot show that the hypothesis is a Boolean\n{g.show cx}"
      | _ => throw s!"intro: the goal is not an implication\n{g.show cx}"
    | .exact n args =>
      unless rest.isEmpty do throw "`exact` closes the goal: nothing may follow it"
      let (inst, p) ← lemmaInst cx g n args (some g.claim)
      if inst == g.claim then pure p
      else if inst.norm == g.claim.norm then pure (.norm inst p)
      else throw s!"exact: `{n}` is not the goal\n{g.show cx}"
    | .use n args =>
      let (inst, p) ← lemmaInst cx g n (some args) none
      pure (.cut inst p (← run cx rest { g with hyps := g.hyps ++ [inst] }))
    | .rewrite ls =>
      let mut g := g
      let mut wraps : List (Proof → Proof) := []
      for n in ls do
        let (k, L) ← lemmaIdx g n
        let some (l, _) := eqSides L.claim
          | throw s!"rewrite: `{n}` is not an equation the data kernel can rewrite with (`==` of words, Booleans or tuples)"
        -- every instance of the left side in the goal, again in what the rewriting produced
        -- (a few rounds: an equation that reproduces its left side does not loop)
        let insts0 := (subterms g.claim).filter fun u =>
          (mtch (lemmaIsPat L) l u (Array.replicate L.tys.length none)).isSome
        if insts0.isEmpty then throw s!"rewrite: no instance of the left side of `{n}`\n{g.show cx}"
        for _ in List.range 8 do
        let insts := (subterms g.claim).filter fun u =>
          (mtch (lemmaIsPat L) l u (Array.replicate L.tys.length none)).isSome
        if insts.isEmpty then break
        for u in insts.eraseDups do
          if !occurs u g.claim then continue
          let some σ0 := mtch (lemmaIsPat L) l u (Array.replicate L.tys.length none) | continue
          let some (σ, pds) := instArgs cx g L σ0 6
            | throw s!"rewrite: cannot show that the arguments of `{n}` evaluate"
          let mut phs : List Proof := []
          for h in L.hyps.map (Tm.subst σ) do
            phs := phs ++ [← simp cx [] { g with claim := h } 40 false]
          let inst := L.claim.subst σ
          let some (lσ, rσ) := eqSides inst | throw "rewrite: internal error"
          if lσ != u then continue
          let y := freshFor [g.claim] g
          let P := replaceT u (.var y) g.claim
          wraps := wraps ++ [fun pb => Proof.rwLaw false P y k σ pds phs pb]
          g := { g with claim := P.subst1 y rσ }
      let pb ← match rest, closeTrivial cx g with
        | [], some p => pure p
        | [], none => throw s!"the script ends with an open goal\n{g.show cx}"
        | _, _ => run cx rest g
      pure (wraps.foldr (fun w p => w p) pb)
    | .bv _ =>
      unless rest.isEmpty do throw "`bv` closes the goal: nothing may follow it"
      match ← bvClose cx g with
      | some p => pure p
      | none => throw s!"bv: not a claim over words the solver refutes\n{g.show cx}"
    | .linear =>
      throw "linear: only supported for laws over words (not recursive data)"
    | .ring =>
      throw "ring: only supported for laws over words (not recursive data)"
    | .modp =>
      throw "modp: only supported for laws over words (not recursive data)"

/-! ## Loop invariants (SPEC-v3 §9.7)

An invariant's two laws (`FromCore.InvGen`): the **step** law is proven by the invariant's
`step` script (default `simp`); the **exit** law by induction on the loop's measure (`hi -% i`,
or for a `while` `first ? 2^w : prev` at `w + 1` bits), here: unfold the loop function at the
variables, split on its test, use the step law at the variables, split on the pass's answer
(`Next`, `Brk`, `Ret`), and close each case with `simp` and the induction hypothesis (at
`Next`) or the step law's fact. Everything is checked by the kernel; a script or a step here
that does not hold makes the kernel refuse, never accept. -/

/-- The goal of one of an invariant's laws (its script's expressions are the loop's locals). -/
def invGoal (ig : FromCore.InvGen) (lemmas : List (String × Law)) (L : Law) : G :=
  { lemmas, tys := L.tys, names := ig.names, hyps := L.hyps, claim := L.claim,
    exprs := ig.names.zipIdx.map fun (n, j) => (n, .var j) }

/-- Continue with `c.norm` when the normal form is a fixed point (the kernel's `norm` rule
compares normal forms), else with `c`. -/
def normTo (g : G) (k : G → EM Proof) : EM Proof := do
  let c' := g.claim.norm
  if c' != g.claim && c'.norm == c' then return .norm c' (← k { g with claim := c' })
  k g

/-- Replace `s` by `r` in the claim, from the hypothesis `s == r` at `i`. -/
def rwHyp (g : G) (s r : Tm) (i : Nat) (k : G → EM Proof) : EM Proof := do
  let y := freshFor [g.claim, s, r] g
  let P := replaceT s (.var y) g.claim
  return .rw false P y s r (.hyp i) (← k { g with claim := P.subst1 y r })

/-- Replace the condition `b` by `val` in the claim, from the hypothesis `b` / `!b` at `i`. -/
def rwCond (g : G) (b : Tm) (val : Bool) (i : Nat) (k : G → EM Proof) : EM Proof := do
  let y := freshFor [g.claim, b] g
  let P := replaceT b (.var y) g.claim
  return .rwBool false val P y b (.hyp i) (← k { g with claim := P.subst1 y (.lit (.bool val)) })

/-- Hypothesis `j` with the condition `b` replaced by `val` (from hypothesis `i`), normalized,
as a new hypothesis (when its normal form is a fixed point). -/
def cutCond (g : G) (j : Nat) (b : Tm) (val : Bool) (i : Nat) (k : G → EM Proof) : EM Proof := do
  let some h := g.hyps[j]? | k g
  let y := freshFor [h, b] g
  let P := replaceT b (.var y) h
  let raw := P.subst1 y (.lit (.bool val))
  let t := raw.norm
  if t.norm != t || g.hyps.contains t then return ← k g
  return .cut t (.norm raw (.rwBool true val P y b (.hyp i) (.hyp j)))
    (← k { g with hyps := g.hyps ++ [t] })

/-- Unfold the (non-recursive) call of `f` in the claim at an argument that is simple. -/
def unfoldCall (cx : Cx) (g : G) (f : Nat) (k : G → EM Proof) : EM Proof := do
  let some u := (allCalls g.claim).find? fun | .call f' _ => f' == f | _ => false
    | throw s!"invariant: no call to unfold\n{g.show cx}"
  let .call _ a := u | throw "invariant: internal error"
  let some fn := cx.S.fns[f]? | throw "invariant: unknown function"
  let some pd := defP cx g a | throw s!"invariant: cannot show the argument evaluates\n{g.show cx}"
  let y := freshFor [g.claim] g
  let P := replaceT u (.var y) g.claim
  return .unfold false P y f a pd (← k { g with claim := P.subst1 y (fn.body.subst [a]) })

/-- The claim as an instance of the induction hypothesis (the last lemma named `ih`), its
hypotheses at the instance proven by `simp`. -/
def ihClose (cx : Cx) (g : G) : EM (Option Proof) := do
  let some ((_, L), k) := g.lemmas.zipIdx.reverse.find? (·.1.1 == "ih") | return none
  let c := g.claim
  for pat in [L.claim, L.claim.norm] do
    let some σ0 := mtch (lemmaIsPat L) pat c (Array.replicate L.tys.length none) | continue
    let some (σ, pds) := instArgs cx g L σ0 6 | continue
    let mut phs : List Proof := []
    let mut ok := true
    for h in L.hyps.map (Tm.subst σ) do
      match g.hyps.idxOf? h with
      | some j => phs := phs ++ [.hyp j]
      | none =>
        let r : Option Proof ← tryCatch (some <$> simp cx [] { g with claim := h } 40 false) (fun _ => pure none)
        match r with
        | some p => phs := phs ++ [p]
        | none => ok := false; break
    if !ok then continue
    let inst := L.claim.subst σ
    let pI : Proof := .inst k σ pds phs
    if inst == c then return some pI
    if inst.norm == c.norm then return some (.norm inst pI)
  return none

/-- The pass's answer: the step law at the variables, then one case per answer, each closed by
`simp` (the induction hypothesis at `Next`). `ci` is the hypothesis of the loop's test. -/
def invPassCases (cx : Cx) (ig : FromCore.InvGen) (stepIdx : Nat) (lemmas : List String) (g : G)
    (ci : Nat) : EM Proof := do
  let n := ig.names.length
  let vs := (List.range n).map Tm.var
  let some (_, stepL) := g.lemmas[stepIdx]? | throw "invariant: no step law"
  let F := stepL.claim.subst vs
  -- the step law's hypotheses: the invariant, the test, and (a `for` from a fixed start)
  -- `lo <= i`, the exit law's third
  let pF : Proof := .inst stepIdx vs (vs.map fun _ => .simpleDef)
    ([.hyp 0, .hyp ci] ++ (if stepL.hyps.length > 2 then [Proof.hyp 2] else []))
  let e := Tm.call ig.pass (FromCore.tupleTm vs)
  let g1 := { g with hyps := g.hyps ++ [F] }
  let fi := g.hyps.length
  let some pd := defP cx g1 e | throw s!"invariant: cannot show the pass evaluates\n{g1.show cx}"
  let some cs := cx.S.datas[ig.passData]? | throw "invariant: no pass datatype"
  let mut ps : List Proof := []
  for (T, kk) in cs.zipIdx do
    let fields := spine T
    let base := g1.tys.length
    let tag := Tm.op1 (.tag ig.passData kk) (spineTm base T)
    let fnames : List String := (List.range fields.length).map fun j => "pass." ++ toString j
    let gk : G := { g1 with tys := g1.tys ++ fields, names := g1.names ++ fnames,
                            hyps := g1.hyps ++ [Tm.eq e tag] }
    let ei := g1.hyps.length
    -- the step law's fact at this answer
    let y := freshFor [F, e] gk
    let P := replaceT e (.var y) F
    let raw := P.subst1 y tag
    let pRaw : Proof := .rw true P y e tag (.hyp ei) (.hyp fi)
    let t := raw.norm
    let (facts, wrap) : List Tm × (Proof → Proof) :=
      if t.norm == t && t != raw then ([raw, t], fun p => .cut raw pRaw (.cut t (.norm raw (.hyp (ei + 1))) p))
      else ([raw], fun p => .cut raw pRaw p)
    let gk := { gk with hyps := gk.hyps ++ facts }
    let p ← rwHyp gk e tag ei fun g2 => normTo g2 fun g3 => unfoldCall cx g3 ig.disp fun g4 =>
      normTo g4 fun g5 => splitHyps cx g5 [g5.hyps.length - 1] fun g6 => do
        -- at `Next`: the induction hypothesis at the next state, its hypotheses by `simp`
        if let some p ← ihClose cx g6 then return p
        simp cx lemmas g6
    ps := ps ++ [wrap p]
  return .cut F pF (.ecases e pd ps)

/-- The exit law of an invariant, given the step law at `stepIdx` of the lemmas. -/
def proveExit (cx : Cx) (lemmas : List (String × Law)) (stepIdx : Nat) (ig : FromCore.InvGen)
    (simpLemmas : List String) : EM Proof := do
  let n := ig.names.length
  let vs := (List.range n).map Tm.var
  let g0 := invGoal ig lemmas ig.exit
  let gen := (List.range n).filter (· ≥ ig.nro)
  measureP cx g0 ig.meas gen fun g1 => do
    let some fn := cx.S.fns[ig.lf]? | throw "invariant: no loop function"
    let a := FromCore.tupleTm vs
    let y := freshFor [g1.claim] g1
    let P := replaceT (.call ig.lf a) (.var y) g1.claim
    let body := fn.body.subst [a]
    let pU (k : G → EM Proof) : EM Proof := do
      return .unfold false P y ig.lf a .simpleDef (← normTo { g1 with claim := P.subst1 y body } k)
    let .ite c0 _ _ := fn.body | throw "invariant: the loop function is not a test"
    let cond := (c0.subst [a]).norm
    pU fun g2 => do
      let some pd := boolP cx g2 cond | throw s!"invariant: cannot show the loop's test is a Boolean\n{g2.show cx}"
      let ci := g2.hyps.length
      -- the test holds: one pass
      let gt := { g2 with hyps := g2.hyps ++ [cond] }
      let pt ← rwCond gt cond true ci fun g3 => normTo g3 fun g4 => do
        if ig.isFor then invPassCases cx ig stepIdx simpLemmas g4 ci
        else
          -- `while`: the guard with the test true, then cases on `first`
          cutCond g4 1 cond true ci fun g5 => do
            let gi := g5.hyps.length - 1
            let first := Tm.var ig.nro
            let prev := Tm.var (ig.nro + 1)
            let mv := ((match fn.body with
              | .ite _ (.op1 .snd (.op2 .pair mm _)) _ => mm
              | _ => .lit .unit).subst [a]).norm
            let afterSeq (g6 : G) : EM Proof := do
              -- `seq(m, X)`: `m` evaluates (a hypothesis), so the pair's first part goes
              let z := g6.tys.length
              let Q := replaceT mv (.var z) g6.claim
              let some pdm := defP cx g6 mv | throw s!"invariant: cannot show the measure evaluates\n{g6.show cx}"
              let c' := Q.norm.subst (idSubst g6 [mv])
              return .gnorm Q [mv] [pdm] (← normTo { g6 with claim := c' } fun g7 => invPassCases cx ig stepIdx simpLemmas g7 ci)
            -- the guard `first || m < prev` of the pass, by cases on `first` (the claim keeps
            -- `first` itself: the pass is called with it)
            let g2c := ((match fn.body with
              | .ite _ (.op1 .snd (.op2 .pair _ (.ite gc _ _))) _ => gc
              | _ => .lit .unit).subst [a]).norm
            let guardBy (gq : G) (val : Bool) (fi : Nat) (factIdx : Option Nat) : EM Proof := do
              let y := freshFor [gq.claim, g2c] gq
              let Q := replaceT first (.var y) g2c
              let qv := (Q.subst1 y (.lit (.bool val))).norm
              let pq : Proof ← if qv == .tt then pure (.eval 0) else match factIdx with
                | some li => pure (.hyp li)
                | none => throw s!"invariant: no measure fact\n{gq.show cx}"
              let pb : Proof := .rwBool false val Q y first (.hyp fi) (.norm qv pq)
              let z := freshFor [gq.claim, g2c] gq
              let P := replaceT g2c (.var z) gq.claim
              return .rwBool false true P z g2c pb (← normTo { gq with claim := P.subst1 z .tt } afterSeq)
            let pT ← cutCond { g5 with hyps := g5.hyps ++ [first] } gi first true g5.hyps.length fun g6 =>
              guardBy g6 true g5.hyps.length none
            let pF ← cutCond { g5 with hyps := g5.hyps ++ [first.bnot] } gi first false g5.hyps.length fun g6 => do
              let lt := Tm.op2 (.cmp .ult) mv prev
              guardBy g6 false g5.hyps.length (g6.hyps.idxOf? lt)
            return .cases first .simpleDef pT pF
      -- the test fails: the loop's answer
      let gf := { g2 with hyps := g2.hyps ++ [cond.bnot] }
      let pf ← rwCond gf cond false ci fun g3 => normTo g3 fun g4 => do
        if ig.isFor && !ig.hasBrk then
          let eqT := Tm.eq ig.hiT (.var ig.nro)
          match ← bvClose cx { g4 with claim := eqT } with
          | some pe => return .cut eqT pe (← simp cx simpLemmas { g4 with hyps := g4.hyps ++ [eqT] })
          | none => throw s!"invariant: cannot show i == hi at the exit\n{g4.show cx}"
        else simp cx simpLemmas g4
      return .cases cond pd pt pf

/-- The start law's proof (the invariant on entry, over the function's parameters), by the
invariant's `start` script (default `simp`). -/
def proveStart (cx : Cx) (lemmas : List (String × Law)) (ig : FromCore.InvGen) (L : Law) : EM Proof := do
  let ts ← match ig.start? with
    | none => pure [Clever.Kernel.Tactic.simp []]
    | some t => match Clever.Kernel.parseScript t with
      | .ok ts => pure ts
      | .error e => throw e
  run cx ts { lemmas, tys := L.tys, names := ig.startNames, hyps := L.hyps, claim := L.claim }

/-- The step law's proof, by the invariant's `step` script (default `simp`). -/
def proveStep (cx : Cx) (lemmas : List (String × Law)) (ig : FromCore.InvGen) : EM Proof := do
  let ts ← match ig.step? with
    | none => pure [Clever.Kernel.Tactic.simp []]
    | some t => match Clever.Kernel.parseScript t with
      | .ok ts => pure ts
      | .error e => throw e
  run cx ts (invGoal ig lemmas ig.step)

/-! ## Proofs nobody wrote -/

/-- "`f` evaluates at every argument": the lemma `simp` needs before it can unfold a call
whose argument contains a call of `f`. -/
def totalLaw (f : Nat) (fn : Fn) : Law :=
  { tys := spine fn.arg, claim := Tm.defined (.call f (spineTm 0 fn.arg)) }

/-- Try `simp`, then `induction x; simp` on each variable of an enum type. -/
def autoProve (cx : Cx) (lemmas : List (String × Law)) (L : Law) (names : List String)
    (fuel : Nat := 80) : IO (Option Proof) := do
  let g : G := { lemmas, tys := L.tys, names, hyps := L.hyps, claim := L.claim }
  if let .ok p ← (simp cx [] g fuel).run then return some p
  for (T, x) in L.tys.zipIdx do
    if let .data _ := T then
      if let .ok p ← (inductP cx g x [] true (fun g' => simp cx [] g' fuel)).run then return some p
  return none

/-- Proofs found before, by the name of what they prove (`Tactic.RecFile`, the proof cache). A
proof it returns is checked like one just found. `failed` says that the search for a proof with
these lemmas is known to find none: believing it can only lose a lemma. -/
structure ProofStore where
  get : String → List (String × Law) → Law → IO (Option Proof) := fun _ _ _ => pure none
  put : String → List (String × Law) → Law → Proof → IO Unit := fun _ _ _ _ => pure ()
  failed : String → List (String × Law) → Law → IO Bool := fun _ _ _ => pure false
  putFailed : String → List (String × Law) → Law → IO Unit := fun _ _ _ => pure ()

/-- The functions `roots` reach through calls, themselves included; with a list's `$get`, its
`$len`, which the lemma about reads in bounds names (`autoTotals`). -/
def reachFns (cx : Cx) (roots : List Nat) : Std.HashSet Nat := Id.run do
  let bodies := cx.S.fns.toArray
  let mut seen : Std.HashSet Nat := {}
  let mut todo := roots
  while !todo.isEmpty do
    let batch := todo
    todo := []
    for f in batch do
      if seen.contains f then continue
      seen := seen.insert f
      let some fn := bodies[f]? | continue
      todo := callees fn.body ++ todo
      if ((cx.fnNames[f]?).getD "").startsWith "$get" then
        if let .pair (.data d) _ := fn.arg then
          if let some l := cx.fnNames.idxOf? s!"$len{d}" then todo := l :: todo
  return seen

/-- The totality lemmas the kernel accepts, for the functions of the signature (callees
first; two rounds, so that a function may use the totality of one translated after it), after
`known`, lemmas found before. With `roots`, only for the functions those reach: a proof about them
meets no other, and a signature holds every function of every law, most of them in laws that ask
nothing of this kernel. -/
def autoTotals (cx : Cx) (store : ProofStore := {}) (roots : Option (List Nat) := none)
    (known : List (String × Law) := []) : IO (List (String × Law)) := do
  -- no solver here: totality is structural (the bounds lemmas below use it)
  let bvSolver := cx.bv
  let cxm := { cx with steps := some (← IO.mkRef 0), stepLimit := 100000 }
  let cx := { cx with bv := fun _ => pure none }
  let mut out : List (String × Law) := known
  let has (out : List (String × Law)) (n : String) : Bool := out.any (·.1 == n)
  let nameOf (f : Nat) : String := (cx.fnNames[f]?).getD s!"f{f}"
  let mut done : List Nat := (List.range cx.S.fns.length).filter fun f => has known (nameOf f ++ ".total")
  -- the other enums' functions a mutual induction for `f` takes along
  let family (f d : Nat) : List (Nat × Nat) := Id.run do
    let mut fam : List (Nat × Nat) := [(d, f)]
    for (fn', f') in cx.S.fns.zipIdx do
      if let .data d' := fn'.arg then
        if f' != f && !fam.any (·.1 == d') then fam := fam ++ [(d', f')]
    return fam
  let mut wanted : Option (Std.HashSet Nat) := roots.map (reachFns cx)
  let mut now := wanted
  for pass in [0, 1] do
   if pass == 1 then
    -- what a mutual induction below takes along, and what that calls
    let some w := wanted | break
    let more := (cx.S.fns.zipIdx.filter fun (_, f) => w.contains f && !done.contains f).flatMap fun (fn, f) =>
      match fn.arg with
      | .data d => (family f d).map (·.2)
      | _ => []
    let new := (reachFns cx more).filter (!w.contains ·)
    if new.isEmpty then break
    wanted := some (new.fold (·.insert ·) w)
    now := some new
   let skip (f : Nat) : Bool := match now with | some w => !w.contains f | none => false
   for round in [0, 1, 2] do
     if round == 1 then
       -- in bounds, an element read evaluates: `i < len(xs) → get(xs, i)` (by induction on `xs`,
       -- the index generalized), then the same with the bound a hypothesis (`defP` uses it)
       for (fn, f) in cx.S.fns.zipIdx do
         let some nm := cx.fnNames[f]? | continue
         if !nm.startsWith "$get" || skip f || has out (nm ++ ".inbounds0") then continue
         let .pair (.data d) (.bv 64) := fn.arg | continue
         let some lenF := cx.fnNames.idxOf? s!"$len{d}" | continue
         if lenF ≥ cx.S.fns.length then continue
         let cond := Tm.op2 (.cmp .ult) (.var 1) (.call lenF (.var 0))
         let dget := Tm.defined (.call f (.op2 .pair (.var 0) (.var 1)))
         let L0 : Law := { tys := [.data d, .bv 64], claim := .ite cond dget .tt }
         let g : G := { lemmas := out, tys := L0.tys, names := ["xs", "i"], hyps := [], claim := L0.claim }
         let cxb := { cx with bv := bvSolver }
         -- per constructor: on `Cons`, the index zero or not first
         let byCase (g' : G) : EM Proof := do
           if g'.tys.length ≤ 2 then return ← simp cxb [] g' 80
           let z := Tm.eq (.var 1) (.bvLit 64 0)
           -- the bound a hypothesis first, so that the induction hypothesis's premise follows
           unfoldCall cxb g' lenF fun g1 => normTo g1 fun g1 => do
             let .ite h c₀ (.lit (.bool true)) := g1.claim | throw "inbounds: not an implication"
             let some ph := boolP cxb g1 h | throw "inbounds: the bound is not a Boolean"
             let g2 := { g1 with hyps := g1.hyps ++ [h], claim := c₀ }
             let pt ← simp cxb [] { g2 with hyps := g2.hyps ++ [z] } 80
             let pf ← simp cxb [] { g2 with hyps := g2.hyps ++ [z.bnot] } 80
             return .intro ph (.cases z .simpleDef pt pf)
         let what := nm ++ ".inbounds0"
         let kept ← match ← store.get what out L0 with
           | some p => pure (if checkLaw cx.S (out.map (·.2)) L0 p then some p else none)
           | none => pure none
         if kept.isNone && (← store.failed what out L0) then continue
         let r ← match kept with
           | some p => pure (.ok p)
           | none => (inductP cxb g 0 [1] true byCase).run
         if let .error m := r then
           if (← IO.getEnv "CLEVER_KERNEL_DEBUG").isSome then IO.eprintln s!"inbounds {nm}: {m}"
           store.putFailed what out L0
         if let .ok p := r then
           let ok := kept.isSome || checkLaw cx.S (out.map (·.2)) L0 p
           if !ok then
             if (← IO.getEnv "CLEVER_KERNEL_DEBUG").isSome then IO.eprintln s!"inbounds {nm}: kernel rejected"
           if ok then
             if kept.isNone then store.put what out L0 p
             out := out ++ [(nm ++ ".inbounds0", L0)]
             let L1 : Law := { tys := L0.tys, hyps := [cond], claim := dget }
             let p1 : Proof := .mp cond (.inst (out.length - 1) [.var 0, .var 1] [.simpleDef, .simpleDef] []) (.hyp 0)
             if checkLaw cx.S (out.map (·.2)) L1 p1 then out := out ++ [(nm ++ ".inbounds", L1)]
     for (fn, f) in (cx.S.fns.zipIdx).reverse do
       if done.contains f || skip f then continue
       let L := totalLaw f fn
       let names := (List.range L.tys.length).map fun i => s!"a{i}"
       let nm := (cx.fnNames[f]?).getD ""
       let what := s!"{nm}.total"
       let accept := (cx.fnNames[f]?).getD s!"f{f}" ++ ".total"
       if let some p ← store.get what out L then
         if checkLaw cx.S (out.map (·.2)) L p then
           out := out ++ [(accept, L)]
           done := f :: done
           continue
       -- (the last round is another search, with the solver)
       let attempt := s!"{what}.{if round == 2 then 2 else 0}"
       if ← store.failed attempt out L then continue
       let mut proof ← autoProve cx out L names
       -- a function of the program (not one the translation made) whose element reads are in
       -- bounds by its tests: with the solver
       if proof.isNone && round == 2 && !nm.contains '$' && (cx.measures.lookup f).isNone then
         proof ← autoProve { cxm with steps := some (← IO.mkRef 0), stepLimit := 400 } out L names
       -- a measured function: induction on its measure, every parameter generalized
       if proof.isNone then
         if let some m := cx.measures.lookup f then
           let g : G := { lemmas := out, tys := L.tys, names, hyps := [], claim := L.claim }
           let cxm := { cxm with steps := some (← IO.mkRef 0), stepLimit := 400 }
           match ← (measureP cxm g m (List.range L.tys.length) (fun g' => simp cxm [] g' 80)).run with
           | .ok p => proof := some p
           | .error e => if (← IO.getEnv "CLEVER_KERNEL_DEBUG").isSome then IO.eprintln s!"total {f}: {e}"
       if let some p := proof then
         if checkLaw cx.S (out.map (·.2)) L p then
           store.put what out L p
           out := out ++ [(accept, L)]
           done := f :: done
       else store.putFailed attempt out L
  -- functions of one enum argument that call each other through another enum (a tree and a
  -- forest): mutual induction, with the totality of one function of each other enum
  for (fn, f) in (cx.S.fns.zipIdx).reverse do
    if done.contains f || (match wanted with | some w => !w.contains f | none => false) then continue
    let .data d := fn.arg | continue
    let fam : List (Nat × Tm) := (family f d).filterMap fun (d', f') =>
      (cx.S.fns[f']?).map fun fn' => (d', (totalLaw f' fn').claim)
    if fam.length < 2 then continue
    let L := totalLaw f fn
    let g : G := { lemmas := out, tys := L.tys, names := ["a0"], hyps := [], claim := L.claim }
    if let .ok p ← (minductFam cx g 0 [] fam (fun g' => simp cx [] g' 80)).run then
      if checkLaw cx.S (out.map (·.2)) L p then
        out := out ++ [((cx.fnNames[f]?).getD s!"f{f}" ++ ".total", L)]
        done := f :: done
  return out

/-- Run a script on a translated law, with the laws proven before as lemmas. -/
def prove (cx : Cx) (lemmas : List (String × Law)) (l : FromCore.RLaw)
    (ts : List Clever.Kernel.Tactic) (exprs : List (String × Tm) := []) : EM Proof :=
  run cx ts { lemmas, tys := l.law.tys, names := l.params.map (·.1), hyps := l.law.hyps,
              claim := l.law.claim, exprs }

end Clever.Proof.Tactic.Rec
