import Clever.Backend.LLVM.Base
import Clever.Flow.Optimize

/-! Replay Flow's unsigned interval transfers on the final instruction
stream. A checked operation which can overflow stays unflagged: the flag
must never poison the very test that implements a Clever trap. -/
namespace Clever.Backend.LLVM
open Flow Flow.Optimize

def forgetWrites (c : Context) (s : Facts) (body : List Inst) : Facts :=
  forget s ((writes body).filter fun id => (c.locals.get? id).any (·.mutable))

def onEdge (s : Facts) (cond : Operand) (truth : Bool) : Facts :=
  refine (addFact s cond truth "LLVM edge") cond truth

def record (c : Context) (s : Facts) (i : Inst) : Facts := Id.run do
  let next := forgetWrites c s [i]
  let put (d : LocalId) (r : Optimize.Range) := { next with ranges := next.ranges.insert d r }
  match i with
  | .bin d k w a b =>
    if k.isComparison then
      if a == .local d || b == .local d then return next
      return { next with cmps := next.cmps.insert d (k,a,b) }
    return put d (resultRange k w (range s w a) (range s w b))
  | .zext d fw tw a | .trunc d fw tw a =>
    let r := range s fw a
    return put d (if r.hi <= tw.mask then r else full tw)
  | .mov d v =>
    let some l := c.locals.get? d | return next
    let .bv w := l.ty | return next
    return put d (range s w v)
  | .load d w _ =>
    let some hi := c.bounds.get? d | return next
    if hi == 0 || hi >= w.modulus then return next
    return put d ⟨0,hi-1⟩
  | .brIf cond _ => return onEdge s cond false
  | .assume cond _ => return onEdge s cond true
  | .ite cond t e =>
    let edge := if endsInTrapOrRet t then onEdge s cond false
      else if endsInTrapOrRet e then onEdge s cond true else s
    return forgetWrites c edge [i]
  | _ => return next

/-- Unsigned intervals which straddle the sign bit give no useful signed
information. Split neither the interval nor a control path to guess. -/
private def signed (w : W) (r : Optimize.Range) : Int × Int :=
  if r.hi < w.minBits then (r.lo,r.hi)
  else if r.lo >= w.minBits then ((r.lo : Int) - w.modulus,(r.hi : Int) - w.modulus)
  else (-(w.minBits : Int), (w.minBits : Int)-1)

/-- A constant mask or left shift proves divisibility by a power of
two even if the high bits wrapped. Only retain these proofs for SSA. -/
def withMultiple (c : Context) (i : Inst) : Context := Id.run do
  let .bin d k w a b := i | return c
  if (c.locals.get? d).any (·.mutable) then return c
  let n := match k, a, b with
    | .shl, _, .imm _ s => if s < w.bits then 2^s else 1
    | .and, _, .imm _ m | .and, .imm _ m, _ |
      .mul, _, .imm _ m | .mul, .imm _ m, _ => Nat.gcd m w.modulus
    | _,_,_ => 1
  if n == 1 then return c
  return { c with multiples := c.multiples.insert d n }

def arithmeticFlags (c : Context) (s : Facts) (k : BinOp) (w : W) (a b : Operand) : String := Id.run do
  if !(k matches .add | .sub | .mul | .lshr | .udiv) then return ""
  let x := range s w a
  let y := range s w b
  if k == .udiv || k == .lshr then
    if y.lo != y.hi || (k == .udiv && w == .w128) then return ""
    if k == .lshr && y.lo >= w.bits then return ""
    let divisor := if k == .lshr then 2^y.lo else y.lo
    let multiple := match a with
      | .local id => c.multiples.getD id 1
      | _ => 1
    let proven := multiple % divisor == 0 || (x.lo == x.hi && x.lo % divisor == 0)
    return if divisor > 0 && proven then " exact" else ""
  let nuw : Bool := match k with
    | .sub => y.hi <= x.lo || (s.fs.holds .le b a).isSome
    | .add => x.hi + y.hi <= w.mask ||
        (y.hi == 1 && s.fs.facts.any fun f => f.rel == .lt && f.a == a)
    | _ => x.hi * y.hi <= w.mask
  let (l,h) := signed w x
  let (p,q) := signed w y
  let within (v : Int) := decide (-(w.minBits : Int) <= v ∧ v < w.minBits)
  let nsw := match k with
    | .add => within (l+p) && within (h+q)
    | .sub => within (l-q) && within (h-p)
    | _ => within (l*p) && within (l*q) && within (h*p) && within (h*q)
  return (if nuw then " nuw" else "") ++ (if nsw then " nsw" else "")

/-- Keep the proof on the dominated edge. In particular, never hoist
a bounds assumption in front of the failing edge of a check. -/
def assumeEdge (c : Context) (s : Facts) (cond : Operand) (truth : Bool) : M Unit := do
  let .local d := cond | return
  let some (op,a,b) := s.cmps.get? d | return
  let some (rel,_,_) := FactSet.norm op a b truth | return
  unless rel == .lt || rel == .le do return
  let k ← value c cond
  let v ← if truth then pure k else bindVal s!"xor i1 {k}, true"
  discard <| intrinsic "assume" "void" [("i1",v)]

end Clever.Backend.LLVM
