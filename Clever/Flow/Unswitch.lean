import Clever.Flow.IR

/-!
# Clever.Flow.Unswitch — `switch` as a chain of `ite`s

`unswitchFunc keep f` rewrites every `switch s w arms dflt` of `f` whose width `keep` rejects
into the chain it stands for (`Inst.pick`): the first arm runs iff `s` equals one of its keys,
else the next arm is tried, and `dflt` runs when none matches.

```
switch s w [([k1, k2], A), ([k3], B)] D
  ⟶  t1 := eq_w s k1; t2 := eq_w s k2; c := or_1 t1 t2
     ite c A [t3 := eq_w s k3; ite t3 B D]
```

Every comparison writes a fresh `bv 1` local, so the chain reads `s` and no local the arms
write. Arms without keys are never chosen and are dropped. It serves the consumers that do not
handle `switch` themselves: Legalize at a split width (`bv 128` on wasm, `bv 64` on w32, whose
values are limb pairs), the GPU backends and coroutine lowering.
-/

namespace Clever.Flow.Unswitch

structure St where
  next   : Nat
  locals : Array Local

abbrev UM := StateM St

def fresh : UM LocalId := do
  let s ← get
  set { s with next := s.next + 1, locals := s.locals.push { id := s.next, name := "sw", ty := .bv .w1 } }
  pure s.next

/-- The code that sets a fresh `bv 1` local iff `s` is one of `ks` (nonempty), and that local. -/
def anyEq (s : Operand) (w : W) : List Nat → UM (List Inst × Operand)
  | [] => pure ([], .imm .w1 0)
  | [k] => do
    let t ← fresh
    pure ([.bin t .eq w s (.imm w k)], .local t)
  | k :: ks => do
    let t ← fresh
    let (code, c) ← anyEq s w ks
    let o ← fresh
    pure (.bin t .eq w s (.imm w k) :: code ++ [.bin o .or .w1 (.local t) c], .local o)

/-- The chain for arms `as` (already rewritten) and default `d`. -/
def chain (s : Operand) (w : W) : List (List Nat × List Inst) → List Inst → UM (List Inst)
  | [], d => pure d
  | ([], _) :: rest, d => chain s w rest d
  | (ks, b) :: rest, d => do
    let (code, c) ← anyEq s w ks
    let e ← chain s w rest d
    pure (code ++ [.ite c b e])

partial def go (keep : W → Bool) (xs : List Inst) : UM (List Inst) := do
  let mut out : Array Inst := #[]
  for i in xs do
    match i with
    | .block l b => out := out.push (.block l (← go keep b))
    | .loop l b => out := out.push (.loop l (← go keep b))
    | .ite c t e => out := out.push (.ite c (← go keep t) (← go keep e))
    | .switch s w as d =>
      let as ← as.mapM fun (ks, b) => do pure (ks, ← go keep b)
      let d ← go keep d
      if keep w then out := out.push (.switch s w as d)
      else out := out ++ (← chain s w as d).toArray
    | i => out := out.push i
  return out.toList

/-- Does `xs` contain a `switch` (at any depth)? -/
partial def hasSwitch (xs : List Inst) : Bool := xs.any fun
  | .switch .. => true
  | .block _ b | .loop _ b => hasSwitch b
  | .ite _ t e => hasSwitch t || hasSwitch e
  | _ => false

/-- Expand the switches of `f` whose width `keep` rejects (all of them by default). -/
def unswitchFunc (f : Func) (keep : W → Bool := fun _ => false) : Func :=
  if !hasSwitch f.body then f else
  let (body, st) := (go keep f.body).run { next := f.nextLocalId, locals := f.locals.toArray }
  { f with body, locals := st.locals.toList }

def unswitchModule (m : Module) (keep : W → Bool := fun _ => false) : Module :=
  { m with funcs := m.funcs.map (unswitchFunc · keep) }

end Clever.Flow.Unswitch
