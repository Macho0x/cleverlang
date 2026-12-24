import Clever.Flow.Optimize

/-!
# Clever.Flow.StackSlots — stack buffers with disjoint lifetimes share memory (SPEC-v3 §2.5)

`Lower` and the inliner put every stack buffer (`alloca`) of a function in its prologue: a
function that calls an `inline fun` with a 64 KiB table twenty times has twenty tables, although
only one call runs at a time, and the C compiler does not merge them. The stack costs the
compiler reports and checks (`Core.StackCost`) count one: an inlined body's frame is gone when
the body ends, as after a call. This pass makes that true of the emitted code, on every route. It
runs last, on the module a backend prints (after the scheduler, which may move a use of one
buffer past the first use of another).

**Lifetimes.** Number the instructions in program order. The *home* of a buffer is the innermost
instruction list that contains every use of a pointer into it (`mov`, `addr` and what follows
from them); it lives from the first statement of its home that uses it to the end of the last
one, loops inside them included. Two buffers whose intervals do not meet are never in use
together, on two conditions:

* its contents do not matter before the interval. A home that is not in a loop is run once, and a
  buffer is zero when its interval begins (`alloca` zero-fills): the pass fills it with zeros
  there if the memory may have been used before. In a loop its first use must be a fill or a copy
  over the whole of it; otherwise it keeps its memory for itself;
* no pointer to it that the pass cannot see is used outside the interval. Flow has no casts, so
  such a pointer comes from memory or a call that was handed one (`Optimize.ptrUses`,
  `Optimize.paramSets`). A buffer whose address is never kept has none. One whose address is
  kept, in an inlined body, lives as long as that body (`inl_<base>_exit`): it is a local
  of the inlined function, whose frame is gone after the call. Any other keeps its memory.

**Sharing.** Buffers are placed largest first, in the first shared buffer with room beside those
in use at the same time; one of less than `small` bytes only at the start of another small one.
Distinct buffers are what the C compiler and LLVM optimize best (they split a buffer into
registers and forward copies), so the pass does no more than the reported stack needs: a function
that would save less than `minSaved` bytes is left as it is, and so is a small buffer that is only
read and written at fixed offsets, which becomes registers. -/
namespace Clever.Flow.StackSlots

open Optimize (PUse ptrUses ParamSets paramSets)

/-- Sharing that saves a function less than this many bytes of stack is not done. -/
def minSaved : Nat := 4096

/-- A buffer of less than this many bytes is small. -/
def small : Nat := 256

/-- One use of a local as a pointer: the instruction, the local, how. -/
structure Use where
  node : Nat
  x    : LocalId
  use  : PUse

/-- The instructions of a body in program order, each nested one after its parent. -/
structure Tree where
  /-- One past the last instruction inside each instruction (itself included). -/
  ends   : Array Nat := #[]
  /-- The list each instruction is in. -/
  listOf : Array Nat := #[]
  insts  : Array Inst := #[]
  /-- Does the instruction use an address with an index, or copy a number of bytes only known at
  run time? -/
  indexed : Array Bool := #[]
  /-- Of each list: the instruction it belongs to (`none`: the body), one past its last
  instruction, and whether it is inside a loop. -/
  owner  : Array (Option Nat) := #[]
  lends  : Array Nat := #[]
  inLoop : Array Bool := #[]
  uses   : Array Use := #[]

partial def scan (owner : Option Nat) (inLoop : Bool) (xs : List Inst) : StateM Tree Unit := do
  let l := (← get).owner.size
  modify fun t => { t with owner := t.owner.push owner, lends := t.lends.push 0,
                           inLoop := t.inLoop.push inLoop }
  for i in xs do
    let n := (← get).insts.size
    modify fun t => { t with
      insts := t.insts.push (match i with | .block l _ => .block l [] | .loop .. | .ite .. | .switch .. => .br "" | i => i)
      indexed := t.indexed.push (match i with
        | .load _ _ a | .store _ a _ | .vload _ _ _ a | .vstore _ _ a _ | .memset a .. => a.index.isSome
        | .memcpy a b _ => a.index.isSome || b.index.isSome
        | .copyBytes .. | .fillBytes .. => true
        | _ => false)
      ends := t.ends.push (n + 1), listOf := t.listOf.push l
      uses := (ptrUses i).foldl (fun us (o, u) => match o with
        | .local x => us.push { node := n, x, use := u }
        | _ => us) t.uses }
    match i with
    | .block _ b => scan (some n) inLoop b
    | .loop _ b => scan (some n) true b
    | .ite _ t e => scan (some n) inLoop t; scan (some n) inLoop e
    | .switch _ _ as d => for (_, b) in as do scan (some n) inLoop b
                          scan (some n) inLoop d
    | _ => pure ()
    modify fun t => { t with ends := t.ends.set! n t.insts.size }
  modify fun t => { t with lends := t.lends.set! l t.insts.size }

/-- A buffer with its lifetime. -/
structure Buffer where
  id    : LocalId
  size  : Nat
  align : Nat
  /-- The interval `[first, last)` of instructions; `none`: it shares with nothing. -/
  live  : Option (Nat × Nat) := none
  /-- The instruction before which it must be zero (`none`: its first use sets all of it). -/
  zeroAt : Option Nat := none
  deriving Inhabited

/-- The statement of list `l` that instruction `n` is, or is inside of. -/
partial def Tree.stmtIn (t : Tree) (l n : Nat) : Nat :=
  if t.listOf[n]! == l then n else match t.owner[t.listOf[n]!]! with
    | some p => t.stmtIn l p
    | none => n

/-- The innermost list that contains instructions `a ≤ b`. -/
partial def Tree.home (t : Tree) (a b : Nat) : Nat :=
  go t.listOf[a]!
where go (l : Nat) : Nat :=
  if b < t.lends[l]! then l else match t.owner[l]! with
    | some p => go t.listOf[p]!
    | none => l

/-- The base in an inlined body's label, `inl_<base>_exit` (`Optimize.inlineAlways`). -/
def inlinedBase? (label : String) : Option Nat :=
  if label.startsWith "inl_" && label.endsWith "_exit" then
    ((label.drop 4).dropEnd 5).toString.toNat?
  else none

/-- The buffers of `f` with their lifetimes. -/
def buffers (kept : Std.HashMap String Nat) (f : Func) (cands : Array Buffer) : Array Buffer := Id.run do
  let t := ((scan none false f.body).run {}).2
  -- the pointers into each buffer: everything derived from it, from it alone or not
  let next : Std.HashMap LocalId (List LocalId) := t.uses.foldl (fun m u => match u.use with
    | .derive d _ => m.insert u.x (d :: m.getD u.x [])
    | _ => m) {}
  let mut into : Std.HashMap LocalId (List Nat) := {}
  for (b, k) in cands.zipIdx do
    let mut work := [b.id]
    let mut seen : Std.HashSet LocalId := {}
    while true do
      let x :: rest := work | break
      work := rest
      if seen.contains x then continue
      seen := seen.insert x
      into := into.insert x (k :: into.getD x [])
      work := next.getD x [] ++ work
  let mut span : Array (Option (Nat × Nat)) := cands.map fun _ => none
  let mut keeps : Array Bool := cands.map fun _ => false
  let mut memory : Array Bool := cands.map fun b => b.size ≥ small
  for u in t.uses do
    let some ks := into.get? u.x | continue
    let escapes := match u.use with
      | .base _ | .derive .. => false
      | .arg g k => match kept.get? g with
        | some km => km &&& (1 <<< k) != 0
        | none => true
      | .other => true
    let inMemory := match u.use with
      | .base _ => t.indexed[u.node]!
      | .derive _ d => d.isNone
      | .arg .. | .other => true
    for k in ks do
      span := span.set! k (some (match span[k]! with
        | some (a, b) => (min a u.node, max b u.node)
        | none => (u.node, u.node)))
      if escapes then keeps := keeps.set! k true
      if inMemory then memory := memory.set! k true
  -- inlined bodies, by the first local id of their copy
  let bodies : Array (Nat × Nat) := (t.insts.zipIdx.filterMap fun (i, n) => match i with
    | .block l _ => (inlinedBase? l).map (·, n)
    | _ => none).qsort (·.1 < ·.1)
  let mut out := cands
  for (b, k) in cands.zipIdx do
    let some (a, z) := span[k]! | continue
    -- registers soon, whatever memory it has
    if !memory[k]! then continue
    let home := t.home a z
    let s := t.stmtIn home a
    -- the first use sets the whole buffer
    let whole (d : Addr) (n : Nat) : Bool := d.base == .local b.id && d.index.isNone && d.offset == 0 && n == b.size
    let sets := s == a && match t.insts[a]! with
      | .memset d _ n => whole d n
      | .memcpy d src n => whole d n && !(match src.base with
        | .local y => (into.getD y []).contains k
        | _ => false)
      | _ => false
    if t.inLoop[home]! && !sets then continue
    let live : Option (Nat × Nat) :=
      if !keeps[k]! then some (s, t.ends[t.stmtIn home z]!) else
        -- the innermost inlined body whose locals start at or before this one's id
        match (bodies.toList.takeWhile (·.1 ≤ b.id)).getLast? with
        | some (base, n) =>
          if n < a && z < t.ends[n]! && (bodies.filter (·.1 == base)).size == 1 then some (n, t.ends[n]!) else none
        | none => none
    out := out.set! k { b with live, zeroAt := if sets then none else some s }
  return out

/-- A buffer in shared memory. -/
structure Placed where
  buf : Buffer
  off : Nat
  deriving Inhabited

def meet (a b : Buffer) : Bool := match a.live, b.live with
  | some (a0, a1), some (b0, b1) => a0 < b1 && b0 < a1
  | _, _ => true

/-- The offset for `b` in a shared buffer of `size` bytes, if there is room. -/
def room (size : Nat) (in_ : Array Placed) (b : Buffer) : Option Nat := Id.run do
  let busy := (in_.filter (meet ·.buf b)).qsort (·.off < ·.off)
  let mut off := 0
  for p in busy do
    if off + b.size ≤ p.off then break
    let al := max b.align 1
    off := max off ((p.off + p.buf.size + al - 1) / al * al)
  if off + b.size ≤ size && (b.size ≥ small || (off == 0 && size < small)) then some off else none

/-- Largest first, each into the first shared buffer with room for it. -/
def place (bs : Array Buffer) : Array (Array Placed) := Id.run do
  let sorted := bs.zipIdx.qsort fun (a, i) (b, j) => a.size > b.size || (a.size == b.size && i < j)
  let mut slots : Array (Array Placed) := #[]
  for (b, _) in sorted do
    let mut done := false
    if b.live.isSome then
      for k in [:slots.size] do
        if let some off := room slots[k]![0]!.buf.size slots[k]! b then
          slots := slots.modify k (·.push { buf := b, off })
          done := true
          break
    if !done then slots := slots.push #[{ buf := b, off := 0 }]
  return slots

/-- Insert zero fills before instructions (numbered as `scan` does). -/
partial def insertFills (at_ : Std.HashMap Nat (List Inst)) (xs : List Inst) : StateM Nat (List Inst) := do
  let mut out : Array Inst := #[]
  for i in xs do
    let n ← get
    set (n + 1)
    out := out ++ ((at_.getD n []).toArray)
    match i with
    | .block l b => out := out.push (.block l (← insertFills at_ b))
    | .loop l b => out := out.push (.loop l (← insertFills at_ b))
    | .ite c t e =>
      let t ← insertFills at_ t
      let e ← insertFills at_ e
      out := out.push (.ite c t e)
    | .switch c w as d =>
      let as ← as.mapM fun (ks, b) => do pure (ks, ← insertFills at_ b)
      out := out.push (.switch c w as (← insertFills at_ d))
    | i => out := out.push i
  return out.toList

/-- The prologue buffers of `f` that nothing else writes the pointer of. -/
def candidates (f : Func) : Array Buffer := Id.run do
  let found := (f.body.filterMap fun
    | .alloca d size align => if size > 0 then some ({ id := d, size, align } : Buffer) else none
    | _ => none).toArray
  if found.size < 2 || found.foldl (· + ·.size) 0 ≤ minSaved then return #[]
  let defs := (writes f.body).foldl (fun m d => m.insert d (m.getD d 0 + 1)) ({} : Std.HashMap LocalId Nat)
  return found.filter (defs.getD ·.id 0 == 1)

def runFunc (kept : Std.HashMap String Nat) (f : Func) : Func := Id.run do
  let cands := candidates f
  if cands.size < 2 then return f
  let slots := (place (buffers kept f cands)).filter (·.size > 1)
  -- what the buffers after the first of each shared one took
  let saved := slots.foldl (fun n slot => (slot.extract 1 slot.size).foldl (· + ·.buf.size) n) 0
  if saved < minSaved then return f
  let mut head : Array Inst := #[]
  let mut tail : Array Inst := #[]
  let mut fills : Std.HashMap Nat (List Inst) := {}
  let mut moved : Std.HashSet LocalId := {}
  for slot in slots do
    let lead := slot[0]!.buf
    head := head.push (.alloca lead.id lead.size (slot.foldl (max · ·.buf.align) 1))
    for p in slot do
      moved := moved.insert p.buf.id
      if p.buf.id != lead.id then
        tail := tail.push (if p.off == 0 then .mov p.buf.id (.local lead.id)
          else .addr p.buf.id { base := .local lead.id, offset := p.off })
      -- the shared buffer is zero in the prologue: whoever comes first needs no fill
      if let some n := p.buf.zeroAt then
        let start := ((p.buf.live).map (·.1)).getD 0
        if slot.any fun q => q.buf.id != p.buf.id && ((q.buf.live).map (·.1)).getD 0 < start &&
            q.off < p.off + p.buf.size && p.off < q.off + q.buf.size then
          fills := fills.insert n (.memset { base := .local p.buf.id } 0 p.buf.size :: fills.getD n [])
  let body := ((insertFills fills f.body).run 0).1.filter fun
    | .alloca d .. => !moved.contains d
    | _ => true
  return { f with body := head.toList ++ tail.toList ++ body }

/-- Share the stack buffers of every function of `m`, the module a backend is about to print. -/
def run (m : Module) : Module :=
  if m.funcs.all fun f => (candidates f).size < 2 then m else
  let kept := (paramSets m).kept
  { m with funcs := (Par.parMap (runFunc kept) m.funcs.toArray).toList }

end Clever.Flow.StackSlots
