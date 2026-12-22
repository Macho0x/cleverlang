import Clever.Flow.Interp

/-!
# Clever.Flow.InterpFast — the fast interpreter (SPEC-v3 §6.11)

Same meaning as `Clever.Flow.Interp` (the reference, which stays normative), executed by a
register machine instead of the tree walk:

* every function is **translated once** (`translate`) from the reference's checked compiled
  form (`CFunc`) into flat bytecode (`FI`): structured control becomes jumps with resolved
  targets, labels and callees are indices, operands are byte offsets of register slots;
* registers live in one **unboxed register file** (`ByteArray`, 8-byte slots, two for a
  `bv 128`; a window per call frame); immediates are constant slots written at frame entry;
  vectors live in a side array of their own;
* fuel is charged **once per basic block** (the block's number of reference instructions,
  plus one per loop back edge, as the reference counts them), so the hot path neither
  allocates nor counts per instruction.

**Exactness by fallback.** The fast machine runs only the cases it implements exactly. On
anything else it gives up (`Res.bail`) and the whole call is re-run by the reference
(`callFuncWith`), which computes the outcome, memory, step count and error message: every
error of the reference (a read of an uninitialized local, an invalid memory access, a
violated `assume`, an overlapping `copyBytes`, a host error, the depth limit, running out of
fuel), an address that does not fit 64 bits, a value of a host that does not fit its
registers. Runs are deterministic and host functions are pure, so the re-run is the
reference's answer. Running out of fuel is detected at a basic block's start, before any of
its instructions: when the fast run never runs short, the reference (which charges the same
instructions later, never earlier) never runs short either, and the step counts agree (a trap
in the middle of a block refunds the rest of the block, `FFunc.rest`).

**Uninitialized locals.** `translate` proves statically, by a forward must-analysis over the
structured code, which reads see a written local (the reference's dominance rule makes that
every read in compiler output). A read it cannot prove gets a run-time check: the local gets
a flag slot, cleared at frame entry, set after each write, tested before the read.

The `UInt64` fast paths of the ops are the reference's (`bin64`, `bin128`, `notRV`, …) or are
proved equal to the `Nat` specifications (`Clever/Flow/InterpFastProofs.lean`); the raw
register and memory accessors are `@[extern c inline]` functions whose Lean bodies are their
specification (little-endian bytes), used only on in-bounds offsets.
-/

namespace Clever.Flow.InterpFast

open Clever.Flow.Interp

/-! ## Raw little-endian access

Each accessor's Lean body is its specification; the compiled code uses the `extern` C, which
does no bounds check: every caller passes an offset whose bytes lie inside the array (register
slots are below the window size, memory accesses are checked against the stack top or the
heap block first). -/

/-- `n` bytes at `o`, little-endian. -/
def leRead (a : ByteArray) (o n : Nat) : UInt64 :=
  (List.range n).foldr (fun k acc => (acc <<< 8) ||| (a.get! (o + k)).toUInt64) 0

/-- Write the low `n` bytes of `v` at `o`, little-endian. -/
def leWrite (a : ByteArray) (o n : Nat) (v : UInt64) : ByteArray :=
  (List.range n).foldl (fun a k => a.set! (o + k) (v >>> (8 * k).toUInt64).toUInt8) a

@[extern c inline "({ uint64_t v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + #2, 8); v_; })"]
def rd64 (a : @& ByteArray) (o : USize) : UInt64 := leRead a o.toNat 8

@[extern c inline "({ uint32_t v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + #2, 4); (uint64_t)v_; })"]
def rd32 (a : @& ByteArray) (o : USize) : UInt64 := leRead a o.toNat 4

@[extern c inline "({ uint16_t v_; __builtin_memcpy(&v_, lean_sarray_cptr(#1) + #2, 2); (uint64_t)v_; })"]
def rd16 (a : @& ByteArray) (o : USize) : UInt64 := leRead a o.toNat 2

@[extern c inline "((uint64_t)(lean_sarray_cptr(#1)[#2]))"]
def rd8 (a : @& ByteArray) (o : USize) : UInt64 := leRead a o.toNat 1

@[extern c inline "({ lean_object * r_ = lean_is_exclusive(#1) ? #1 : lean_copy_byte_array(#1); uint64_t v_ = #3; __builtin_memcpy(lean_sarray_cptr(r_) + #2, &v_, 8); r_; })"]
def wr64 (a : ByteArray) (o : USize) (v : UInt64) : ByteArray := leWrite a o.toNat 8 v

@[extern c inline "({ lean_object * r_ = lean_is_exclusive(#1) ? #1 : lean_copy_byte_array(#1); uint32_t v_ = (uint32_t)#3; __builtin_memcpy(lean_sarray_cptr(r_) + #2, &v_, 4); r_; })"]
def wr32 (a : ByteArray) (o : USize) (v : UInt64) : ByteArray := leWrite a o.toNat 4 v

@[extern c inline "({ lean_object * r_ = lean_is_exclusive(#1) ? #1 : lean_copy_byte_array(#1); uint16_t v_ = (uint16_t)#3; __builtin_memcpy(lean_sarray_cptr(r_) + #2, &v_, 2); r_; })"]
def wr16 (a : ByteArray) (o : USize) (v : UInt64) : ByteArray := leWrite a o.toNat 2 v

@[extern c inline "({ lean_object * r_ = lean_is_exclusive(#1) ? #1 : lean_copy_byte_array(#1); lean_sarray_cptr(r_)[#2] = (uint8_t)#3; r_; })"]
def wr8 (a : ByteArray) (o : USize) (v : UInt64) : ByteArray := leWrite a o.toNat 1 v

/-- `n` copies of byte `b` at `o`. -/
@[extern c inline "({ lean_object * r_ = lean_is_exclusive(#1) ? #1 : lean_copy_byte_array(#1); __builtin_memset(lean_sarray_cptr(r_) + #2, #4, #3); r_; })"]
def fillRaw (a : ByteArray) (o n : USize) (b : UInt8) : ByteArray :=
  (List.range n.toNat).foldl (fun a k => a.set! (o.toNat + k) b) a

/-- Copy `n` bytes from `s` to `d` inside one array (overlap allowed, as `memmove`). -/
@[extern c inline "({ lean_object * r_ = lean_is_exclusive(#1) ? #1 : lean_copy_byte_array(#1); __builtin_memmove(lean_sarray_cptr(r_) + #2, lean_sarray_cptr(r_) + #3, #4); r_; })"]
def moveRaw (a : ByteArray) (d s n : USize) : ByteArray :=
  (a.extract s.toNat (s.toNat + n.toNat)).copySlice 0 a d.toNat n.toNat

/-- A load of `n ∈ {1, 2, 4, 8}` bytes. -/
@[inline] def ldRaw (a : @& ByteArray) (o : USize) (n : UInt8) : UInt64 :=
  match n with
  | 1 => rd8 a o | 2 => rd16 a o | 4 => rd32 a o | _ => rd64 a o

/-- A store of the low `n ∈ {1, 2, 4, 8}` bytes. -/
@[inline] def stRaw (a : ByteArray) (o : USize) (n : UInt8) (v : UInt64) : ByteArray :=
  match n with
  | 1 => wr8 a o v | 2 => wr16 a o v | 4 => wr32 a o v | _ => wr64 a o v

/-! ## Bytecode -/

/-- Where a value lives: one slot, two slots (`bv 128`: low word first) or a vector register.
Slot operands are byte offsets into the frame's register window. -/
inductive FD where
  | s (o : USize)
  | s2 (o : USize)
  | v (i : Nat)
  deriving Inhabited, Repr

def FD.o : FD → USize
  | .s o | .s2 o => o
  | .v _ => 0

/-- A general address `base + index·scale + offset` (`maxI`: the largest index whose product
with the scale fits 64 bits). -/
structure FA where
  b     : USize
  i     : FD
  hasI  : Bool
  sc    : UInt64
  maxI  : UInt64
  off   : UInt64
  deriving Inhabited, Repr

/-- Instructions. `d a b c` are slot offsets; jump targets are instruction indices. -/
inductive FI where
  /-- Start of a basic block: charge `n` units of fuel. -/
  | fuel (n : UInt64)
  | jmp (t : USize)
  /-- A loop back edge: charge `n`, jump. -/
  | jmpF (t : USize) (n : UInt64)
  /-- Jump (charging `n`) if the one-slot / two-slot condition is nonzero. -/
  | brnz (c t : USize) (n : UInt64)
  | brnz2 (c t : USize) (n : UInt64)
  /-- Jump (charging `n`) if the condition is zero. -/
  | brz (c t : USize) (n : UInt64)
  | brz2 (c t : USize) (n : UInt64)
  -- widths ≤ 64 (`m`: the width's mask, `k`: its bit count)
  | add (d a b : USize) (m : UInt64)
  | sub (d a b : USize) (m : UInt64)
  | mul (d a b : USize) (m : UInt64)
  | and (d a b : USize)
  | or (d a b : USize)
  | xor (d a b : USize)
  | shl (d a b : USize) (k m : UInt64)
  | lshr (d a b : USize) (k : UInt64)
  | mulhi64 (d a b : USize)
  /-- `mulhiU` below 64 bits: the product fits a word. -/
  | mulhiN (d a b : USize) (k : UInt64)
  | rotl (d a b : USize) (k m : UInt64)
  | rotr (d a b : USize) (k m : UInt64)
  | udiv (d a b : USize) (m : UInt64)
  | urem (d a b : USize)
  | eq (d a b : USize)
  | ne (d a b : USize)
  | ult (d a b : USize)
  | ule (d a b : USize)
  | bin (d a b : USize) (op : BinOp) (w : W)
  | not (d a : USize) (m : UInt64)
  | trunc (d a : USize) (m : UInt64)
  | sext (d a : USize) (f t : W)
  -- width 128
  | add2 (d a b : USize)
  | sub2 (d a b : USize)
  | mul2 (d a b : USize)
  | shl2 (d a b : USize)
  | lshr2 (d a b : USize)
  | bin2 (d a b : USize) (op : BinOp)
  | cmp2 (d a b : USize) (op : BinOp)
  | not2 (d a : USize)
  | sext2 (d a : USize) (f : W)
  -- moves
  | mov (d a : USize)
  | mov2 (d a : USize)
  | setz (d : USize)
  | sel (d c a b : USize)
  | selG (d c a b : FD)
  -- memory
  | alloca (d : USize) (size align : UInt64)
  | addr (d b : USize) (off : UInt64)
  | addrG (d : USize) (a : FA)
  | ld (d b : USize) (off : UInt64) (n : UInt8)
  | ldx (d b i : USize) (sc maxI off : UInt64) (n : UInt8)
  | ldG (d : FD) (a : FA) (w : W)
  | st (b : USize) (off : UInt64) (v : USize) (n : UInt8)
  | stx (b i : USize) (sc maxI off : UInt64) (v : USize) (n : UInt8)
  | stG (a : FA) (v : FD) (w : W)
  | memcpy (d s : FA) (n : UInt64)
  | memset (d : FA) (byte : UInt8) (n : UInt64)
  | copyBytes (d s : FA) (n : USize)
  | fillBytes (d : FA) (b n : USize)
  | vload (d : Nat) (lane : W) (n : Nat) (a : FA)
  | vstore (lane : W) (n : Nat) (a : FA) (v : Nat)
  -- primitives (`adc`/`sbb`: `addCarry`/`subBorrow` at width `k ≤ 64`)
  | adc (s co a b c : USize) (k : UInt64)
  | sbb (s bo a b c : USize) (k : UInt64)
  | prim (dsts : Array FD) (p : Prim) (args : Array FD) (tys : Array VTy)
  | assume (c : FD)
  -- calls
  | call (fi : Nat) (args dsts : Array FD)
  | callExt (ii : Nat) (args dsts : Array FD)
  | ret (vals : Array FD)
  | retv
  | trap (r : TrapReason)
  | halloc (d sz : USize)
  | hfree (p : USize)
  /-- `hrealloc`: `fresh` means no old block (`p` is then unused). -/
  | hrealloc (d p sz : USize) (fresh : Bool)
  | arenaEnter (d : USize)
  | arenaExit (a : USize)
  -- checks: `ite c [trap r] []` (trap when `c ≠ 0`) or `ite c [] [trap r]` (`onZero`)
  | trapIf (c : FD) (onZero : Bool) (r : TrapReason)
  -- superinstructions (`peephole`): each stands for the instructions it replaces, which
  -- stay in place unexecuted; `k` is a comparison (0 `eq`, 1 `ne`, 2 `ult`, 3 `ule`)
  /-- `cmp d a b; trapIf d` (continues at `pc + 2`). -/
  | tcmp (k : UInt8) (d a b : USize) (onZero : Bool) (r : TrapReason)
  /-- `cmp d a b; brz d t` / `brnz d t n` (continues at `pc + 2`). -/
  | jcmp (k : UInt8) (d a b t : USize) (onZero : Bool) (n : UInt64)
  /-- `mov d a; setz (d + 8)`: zero extension to 128 bits (continues at `pc + 2`). -/
  | zext2 (d a : USize)
  /-- `zext2 x a; zext2 y b; mul2 p x y`: the full product of two words (`pc + 5`). -/
  | mulw (p x y a b : USize)
  -- run-time definedness checks (only for reads the static analysis cannot prove)
  | chk (f : USize)
  | mark (f : USize)
  /-- Give up: the reference re-runs the call. -/
  | bail
  deriving Inhabited, Repr

/-- A translated function. -/
structure FFunc where
  name    : String
  code    : Array FI := #[]
  /-- Bytes of the register window. -/
  size    : USize := 0
  /-- Vector registers. -/
  vsize   : Nat := 0
  params  : Array FD := #[]
  results : Array VTy := #[]
  /-- Slots written at frame entry: the constants and the cleared definedness flags. -/
  init    : Array (USize × UInt64) := #[]
  /-- Per instruction: the fuel charged for its basic block after it (refunded on a trap). -/
  rest    : Array UInt64 := #[]
  deriving Inhabited

/-! ## Translation -/

/-- Number of 8-byte slots of a value of type `t` (vectors: none). -/
def slotsOf : VTy → Nat
  | .bv .w128 => 2
  | .vec _ _ => 0
  | _ => 1

private structure TS where
  code   : Array FI := #[]
  bbOf   : Array Nat := #[]
  thru   : Array Nat := #[]
  bbCost : Array (Nat × Nat) := #[]
  cur    : Nat := 0
  cost   : Nat := 0
  next   : Nat := 0
  c1     : Std.HashMap UInt64 Nat := {}
  c2     : Std.HashMap (UInt64 × UInt64) Nat := {}
  init   : Array (USize × UInt64) := #[]
  labels : Array (Option Nat) := #[]
  used   : Array Bool := #[]
  exits  : Array (Option (Array Bool)) := #[]
  patches : Array (Nat × Nat) := #[]
  D      : Array Bool := #[]
  reach  : Bool := true
  unproven : Array Bool := #[]

private structure TEnv where
  tys    : Array VTy
  fds    : Array FD
  flags  : Array (Option Nat)
  calleeParams : Array (Array VTy)
  imports : Array Import
  results : Array VTy

private abbrev TM := ReaderT TEnv (StateM TS)

private def closeBB : TM Unit := modify fun s =>
  { s with code := s.code.set! s.cur (.fuel s.cost.toUInt64)
           bbCost := s.bbCost.push (s.cur, s.cost) }

private def emit (i : FI) : TM Unit := modify fun s =>
  { s with code := s.code.push i, bbOf := s.bbOf.push s.cur, thru := s.thru.push s.cost }

private def startBB : TM Unit := do
  closeBB
  modify fun s => { s with cur := s.code.size, cost := 0 }
  emit (.fuel 0)

private def charge (k : Nat := 1) : TM Unit := modify fun s => { s with cost := s.cost + k }

private def newLabel : TM Nat := modify (fun s =>
  { s with labels := s.labels.push none, used := s.used.push false, exits := s.exits.push none })
  *> (return (← get).labels.size - 1)

/-- Bind label `l` here (a new basic block). -/
private def place (l : Nat) : TM Unit := do
  startBB
  modify fun s => { s with labels := s.labels.set! l (some s.cur) }

/-- Emit a jump instruction whose target field is label `l` (patched at the end). -/
private def emitJ (i : FI) (l : Nat) : TM Unit := modify fun s =>
  { s with code := s.code.push i, bbOf := s.bbOf.push s.cur, thru := s.thru.push s.cost
           patches := s.patches.push (s.code.size, l), used := s.used.set! l true }

private def meet (a : Array Bool) (ra : Bool) (b : Array Bool) (rb : Bool) : Array Bool :=
  if !ra then b else if !rb then a else Id.run do
    let mut r := a
    for i in [0:a.size] do
      if !(b[i]?.getD false) then r := r.set! i false
    r

private def slotOff (n : Nat) : USize := (n * 8).toUSize

/-- A constant slot holding `lo` (one slot) or `(lo, hi)` (two slots). -/
private def const1 (lo : UInt64) : TM USize := do
  let s ← get
  match s.c1.get? lo with
  | some o => pure (slotOff o)
  | none =>
    let o := s.next
    set { s with next := o + 1, c1 := s.c1.insert lo o, init := s.init.push (slotOff o, lo) }
    pure (slotOff o)

private def const2 (lo hi : UInt64) : TM USize := do
  let s ← get
  match s.c2.get? (lo, hi) with
  | some o => pure (slotOff o)
  | none =>
    let o := s.next
    set { s with next := o + 2, c2 := s.c2.insert (lo, hi) o,
                 init := (s.init.push (slotOff o, lo)).push (slotOff (o + 1), hi) }
    pure (slotOff o)

/-- A read of local `i`: proven written, or checked at run time. -/
private def useLoc (i : Nat) : TM Unit := do
  let s ← get
  if s.reach && !(s.D[i]?.getD false) then
    set { s with unproven := s.unproven.set! i true }
    if let some (some f) := (← read).flags[i]? then emit (.chk (slotOff f))

/-- An operand; `two`: a two-slot value is wanted (immediates then take two slots). -/
private def opnd (o : COp) (two : Bool := false) : TM FD := do
  match o with
  | .loc i => useLoc i; pure ((← read).fds[i]?.getD (.s 0))
  | .imm (.v lo hi) => if two then pure (.s2 (← const2 lo hi)) else pure (.s (← const1 lo))
  | .imm _ => pure (.s (← const1 0))

private def isTwo : FD → Bool | .s2 _ => true | _ => false

/-- Local `i` as a destination (the write itself is recorded by `wrote`). -/
private def dstOf (i : Nat) : TM FD := do pure ((← read).fds[i]?.getD (.s 0))

/-- After the instruction that writes local `i`. -/
private def wrote (i : Nat) : TM Unit := do
  modify fun s => { s with D := s.D.set! i true }
  if let some (some f) := (← read).flags[i]? then emit (.mark (slotOff f))

/-- A two-slot destination written with a one-slot value gets a zero high word. -/
private def hiZero (d : FD) : TM Unit := do
  if let .s2 o := d then emit (.setz (o + 8))

private def maxIdx (sc : Nat) : UInt64 :=
  if sc ≤ 1 then 0xFFFFFFFFFFFFFFFF else UInt64.ofNat ((2 ^ 64 - 1) / sc)

/-- A general address (`none`: a scale or offset beyond 64 bits). -/
private def faddr (a : CAddr) : TM (Option FA) := do
  let b ← opnd a.base
  if a.scale ≥ 2 ^ 64 || a.offset ≥ 2 ^ 64 then return none
  match a.index with
  | none => pure (some { b := b.o, i := .s 0, hasI := false, sc := 0, maxI := 0,
                         off := a.offset.toUInt64 })
  | some (.imm (.v lo hi)) =>
    let off := (hi.toNat <<< 64) + lo.toNat
    let total := off * a.scale + a.offset
    if total ≥ 2 ^ 64 then return none
    pure (some { b := b.o, i := .s 0, hasI := false, sc := 0, maxI := 0,
                 off := total.toUInt64 })
  | some i =>
    let fi ← opnd i
    pure (some { b := b.o, i := fi, hasI := true, sc := a.scale.toUInt64,
                 maxI := maxIdx a.scale, off := a.offset.toUInt64 })

private def bytesN (w : W) : Option UInt8 :=
  match w with
  | .w8 => some 1 | .w16 => some 2 | .w32 => some 4 | .w64 => some 8 | _ => none

/-- The label stack: per enclosing `block`/`loop`, its label and whether it is a loop. -/
private abbrev Labels := List (Nat × Bool)

mutual
private partial def tInst (ls : Labels) (ci : CInst) : TM Unit := do
  match ci with
  | .bin dst op w a b =>
    charge
    if w == .w128 then
      let fa ← opnd a true
      let fb ← opnd b true
      let d ← dstOf dst
      if op.isComparison then
        emit (.cmp2 d.o fa.o fb.o op); hiZero d
      else
        match op with
        | .add => emit (.add2 d.o fa.o fb.o)
        | .sub => emit (.sub2 d.o fa.o fb.o)
        | .mul => emit (.mul2 d.o fa.o fb.o)
        | .shl => emit (.shl2 d.o fa.o fb.o)
        | .lshr => emit (.lshr2 d.o fa.o fb.o)
        | _ => emit (.bin2 d.o fa.o fb.o op)
    else
      let fa ← opnd a
      let fb ← opnd b
      let d ← dstOf dst
      let m := maskU w
      let (x, y) := (fa.o, fb.o)
      match op with
      | .add => emit (.add d.o x y m)
      | .sub => emit (.sub d.o x y m)
      | .mul => emit (.mul d.o x y m)
      | .and => emit (.and d.o x y)
      | .or => emit (.or d.o x y)
      | .xor => emit (.xor d.o x y)
      | .shl => emit (.shl d.o x y (bitsU w) m)
      | .lshr => emit (.lshr d.o x y (bitsU w))
      | .mulhiU => if w == .w64 then emit (.mulhi64 d.o x y) else emit (.mulhiN d.o x y (bitsU w))
      | .rotl => emit (.rotl d.o x y (bitsU w) m)
      | .rotr => emit (.rotr d.o x y (bitsU w) m)
      | .udiv => emit (.udiv d.o x y m)
      | .urem => emit (.urem d.o x y)
      | .eq => emit (.eq d.o x y)
      | .ne => emit (.ne d.o x y)
      | .ult => emit (.ult d.o x y)
      | .ule => emit (.ule d.o x y)
      | .ugt => emit (.ult d.o y x)
      | .uge => emit (.ule d.o y x)
      | _ => emit (.bin d.o x y op w)
      if op.isComparison then hiZero d
    wrote dst
  | .not dst w a =>
    charge
    let fa ← opnd a (w == .w128)
    let d ← dstOf dst
    if w == .w128 then emit (.not2 d.o fa.o) else emit (.not d.o fa.o (maskU w))
    wrote dst
  | .trunc dst w a =>
    charge
    let fa ← opnd a (w == .w128)
    let d ← dstOf dst
    if w == .w128 then emit (.mov2 d.o fa.o) else emit (.trunc d.o fa.o (maskU w))
    wrote dst
  | .sext dst f t a =>
    charge
    let fa ← opnd a (f == .w128)
    let d ← dstOf dst
    if f == t then
      if t == .w128 then emit (.mov2 d.o fa.o) else emit (.mov d.o fa.o)
    else if t == .w128 then emit (.sext2 d.o fa.o f)
    else emit (.sext d.o fa.o f t)
    wrote dst
  | .mov dst a =>
    charge
    let d ← dstOf dst
    match d with
    | .s o => let fa ← opnd a; emit (.mov o fa.o)
    | .s2 o =>
      let fa ← opnd a true
      match fa with
      | .s2 x => emit (.mov2 o x)
      | x => emit (.mov o x.o); emit (.setz (o + 8))
    | .v _ => let fa ← opnd a; emit (.selG d (.s (← const1 1)) fa fa)
    wrote dst
  | .select dst c a b =>
    charge
    let fc ← opnd c
    let d ← dstOf dst
    let two := isTwo d
    let fa ← opnd a two
    let fb ← opnd b two
    match fc, d, fa, fb with
    | .s c, .s o, .s x, .s y => emit (.sel o c x y)
    | _, _, _, _ => emit (.selG d fc fa fb)
    wrote dst
  | .alloca dst size align =>
    charge
    let d ← dstOf dst
    if size ≥ 2 ^ 40 || align ≥ 2 ^ 40 then emit .bail
    else emit (.alloca d.o size.toUInt64 align.toUInt64)
    wrote dst
  | .addr dst a =>
    charge
    let fa? ← faddr a
    let d ← dstOf dst
    match fa? with
    | none => emit .bail
    | some fa =>
      if !fa.hasI then emit (.addr d.o fa.b fa.off) else emit (.addrG d.o fa)
    wrote dst
  | .load dst w a =>
    charge
    let fa? ← faddr a
    let d ← dstOf dst
    match fa?, bytesN w with
    | none, _ => emit .bail
    | some fa, some n =>
      if !fa.hasI then emit (.ld d.o fa.b fa.off n)
      else match fa.i with
        | .s i => emit (.ldx d.o fa.b i fa.sc fa.maxI fa.off n)
        | _ => emit (.ldG d fa w)
      hiZero d
    | some fa, none => emit (.ldG d fa w)
    wrote dst
  | .store w a v =>
    charge
    let fa? ← faddr a
    let fv ← opnd v (w == .w128)
    match fa?, bytesN w with
    | none, _ => emit .bail
    | some fa, some n =>
      if !fa.hasI then emit (.st fa.b fa.off fv.o n)
      else match fa.i with
        | .s i => emit (.stx fa.b i fa.sc fa.maxI fa.off fv.o n)
        | _ => emit (.stG fa fv w)
    | some fa, none => emit (.stG fa fv w)
  | .memcpy d s n =>
    charge
    match ← faddr d, ← faddr s with
    | some fd, some fs => if n ≥ 2 ^ 40 then emit .bail else emit (.memcpy fd fs n.toUInt64)
    | _, _ => emit .bail
  | .memset d b n =>
    charge
    match ← faddr d with
    | some fd => if n ≥ 2 ^ 40 then emit .bail else emit (.memset fd b n.toUInt64)
    | none => emit .bail
  | .copyBytes d s n =>
    charge
    let fd? ← faddr d
    let fs? ← faddr s
    let fn ← opnd n
    match fd?, fs? with
    | some fd, some fs => emit (.copyBytes fd fs fn.o)
    | _, _ => emit .bail
  | .fillBytes d b n =>
    charge
    let fd? ← faddr d
    let fb ← opnd b
    let fn ← opnd n
    match fd? with
    | some fd => emit (.fillBytes fd fb.o fn.o)
    | none => emit .bail
  | .prim dsts p args tys =>
    charge
    let fas : Array FD ← (args.zip tys).mapM fun (a, t) => opnd a (t == .bv .w128)
    let fds ← dsts.mapM dstOf
    match p, fds.toList, fas.toList with
    | .scalar (.addCarry w), [.s s, .s co], [.s a, .s b, .s c] =>
      if w == .w128 then emit (.prim fds p fas tys) else emit (.adc s co a b c (bitsU w))
    | .scalar (.subBorrow w), [.s s, .s bo], [.s a, .s b, .s c] =>
      if w == .w128 then emit (.prim fds p fas tys) else emit (.sbb s bo a b c (bitsU w))
    | .scalar (.select _), [.s d], [.s c, .s a, .s b] => emit (.sel d c a b)
    | _, _, _ => emit (.prim fds p fas tys)
    for d in dsts do wrote d
  | .vload dst lane n a =>
    charge
    let fa? ← faddr a
    let d ← dstOf dst
    match fa?, d with
    | some fa, .v i => emit (.vload i lane n fa)
    | _, _ => emit .bail
    wrote dst
  | .vstore lane n a v =>
    charge
    let fa? ← faddr a
    let fv ← opnd v
    match fa?, fv with
    | some fa, .v i => emit (.vstore lane n fa i)
    | _, _ => emit .bail
  | .assume c _ =>
    charge
    let fc ← opnd c
    emit (.assume fc)
  | .call dsts fi args =>
    charge
    let pts := ((← read).calleeParams[fi]?).getD #[]
    let fas ← args.mapIdxM fun k a => opnd a (pts[k]? == some (.bv .w128))
    let fds ← dsts.mapM dstOf
    emit (.call fi fas fds)
    for d in dsts do wrote d
  | .callExt dsts ii args =>
    charge
    let pts := (((← read).imports[ii]?).map (·.params.toArray)).getD #[]
    let fas ← args.mapIdxM fun k a => opnd a (pts[k]? == some (.bv .w128))
    let fds ← dsts.mapM dstOf
    emit (.callExt ii fas fds)
    for d in dsts do wrote d
  | .trap r =>
    charge
    emit (.trap r)
    modify fun s => { s with reach := false }
    startBB
  | .halloc dst cs =>
    charge
    let fs ← opnd cs
    let d ← dstOf dst
    emit (.halloc d.o fs.o)
    wrote dst
  | .hfree cq =>
    charge
    let fq ← opnd cq
    emit (.hfree fq.o)
  | .hrealloc dst cq cs =>
    charge
    let fs ← opnd cs
    let fq ← match cq with
      | some cq => some <$> opnd cq
      | none => pure none
    let d ← dstOf dst
    emit (.hrealloc d.o ((fq.map (·.o)).getD fs.o) fs.o fq.isNone)
    wrote dst
  | .arenaEnter dst =>
    charge
    let d ← dstOf dst
    emit (.arenaEnter d.o)
    wrote dst
  | .arenaExit ca =>
    charge
    let fa ← opnd ca
    emit (.arenaExit fa.o)
  | .block body =>
    charge
    let l ← newLabel
    tBody ((l, false) :: ls) body
    let s ← get
    let ex := s.exits[l]!
    let D := match ex with
      | some e => meet s.D s.reach e true
      | none => s.D
    let reach := s.reach || ex.isSome
    if s.used[l]! then place l
    modify fun s => { s with D, reach }
  | .loop body =>
    charge
    let l ← newLabel
    place l
    tBody ((l, true) :: ls) body
  | .ite c t e =>
    charge
    let fc ← opnd c
    match t.toList, e.toList with
    | [.trap r], [] => emit (.trapIf fc false r)
    | [], [.trap r] => emit (.trapIf fc true r)
    | _, _ =>
    let lElse ← newLabel
    match fc with
    | .s2 o => emitJ (.brz2 o 0 0) lElse
    | x => emitJ (.brz x.o 0 0) lElse
    startBB
    let s0 ← get
    let (D0, r0) := (s0.D, s0.reach)
    tBody ls t
    let s1 ← get
    let (D1, r1) := (s1.D, s1.reach)
    if e.isEmpty then
      place lElse
      modify fun s => { s with D := meet D1 r1 D0 r0, reach := r1 || r0 }
    else
      let lEnd ← newLabel
      emitJ (.jmp 0) lEnd
      place lElse
      modify fun s => { s with D := D0, reach := r0 }
      tBody ls e
      let s2 ← get
      place lEnd
      modify fun s => { s with D := meet D1 r1 s2.D s2.reach, reach := r1 || s2.reach }
  | .switch c tbl arms d =>
    -- a chain of `eq tmp c k; brnz tmp arm` in table order, then the default arm; every arm
    -- starts from the state at the switch, and they meet at its end
    charge
    let two := match c with
      | .imm (.v _ hi) => hi != 0 || tbl.toList.any (fun (k, _) => k ≥ 2 ^ 64)
      | _ => false
    let fc ← opnd c two
    let tmp ← modifyGet fun s => (slotOff s.next, { s with next := s.next + 1 })
    let ls' ← arms.mapM fun _ => newLabel
    let lDflt ← newLabel
    let lEnd ← newLabel
    for (k, ai) in tbl.toArray.qsort (fun a b => a.1 < b.1) do
      match fc with
      | .s2 o =>
        let kc ← const2 (UInt64.ofNat k) (UInt64.ofNat (k >>> 64))
        emit (.cmp2 tmp o kc .eq)
      | x =>
        if k ≥ 2 ^ 64 then continue
        emit (.eq tmp x.o (← const1 (UInt64.ofNat k)))
      emitJ (.brnz tmp 0 0) ls'[ai]!
    emitJ (.jmp 0) lDflt
    let s0 ← get
    let (D0, r0) := (s0.D, s0.reach)
    let mut acc : Option (Array Bool × Bool) := none
    for (b, l) in (arms.push d).zip (ls'.push lDflt) do
      place l
      modify fun s => { s with D := D0, reach := r0 }
      tBody ls b
      let s1 ← get
      if s1.reach then emitJ (.jmp 0) lEnd
      acc := some (match acc with
        | none => (s1.D, s1.reach)
        | some (Da, ra) => (meet Da ra s1.D s1.reach, ra || s1.reach))
    place lEnd
    let (Df, rf) := acc.getD (D0, r0)
    modify fun s => { s with D := Df, reach := rf }
  | .br k =>
    charge
    match ls[k]? with
    | none => emit .bail
    | some (l, isLoop) =>
      if isLoop then emitJ (.jmpF 0 1) l
      else
        emitJ (.jmp 0) l
        let s ← get
        if s.reach then
          modify fun s => { s with exits := s.exits.set! l (some (match s.exits[l]! with
            | some e => meet e true s.D true
            | none => s.D)) }
    modify fun s => { s with reach := false }
    startBB
  | .brIf c k =>
    charge
    let fc ← opnd c
    match ls[k]? with
    | none => emit .bail
    | some (l, isLoop) =>
      let n : UInt64 := if isLoop then 1 else 0
      match fc with
      | .s2 o => emitJ (.brnz2 o 0 n) l
      | x => emitJ (.brnz x.o 0 n) l
      if !isLoop then
        let s ← get
        if s.reach then
          modify fun s => { s with exits := s.exits.set! l (some (match s.exits[l]! with
            | some e => meet e true s.D true
            | none => s.D)) }
    startBB
  | .ret vals =>
    charge
    let rts := (← read).results
    let fas ← vals.mapIdxM fun k v => opnd v (rts[k]? == some (.bv .w128))
    emit (.ret fas)
    modify fun s => { s with reach := false }
    startBB

private partial def tBody (ls : Labels) (body : Array CInst) : TM Unit := do
  for ci in body do tInst ls ci
end

/-- Set the target field of a jump instruction. -/
private def setTarget (t : USize) : FI → FI
  | .jmp _ => .jmp t
  | .jmpF _ n => .jmpF t n
  | .brnz c _ n => .brnz c t n
  | .brnz2 c _ n => .brnz2 c t n
  | .brz c _ n => .brz c t n
  | .brz2 c _ n => .brz2 c t n
  | i => i

/-- The comparison kind of a one-slot comparison instruction. -/
private def cmpOf : FI → Option (UInt8 × USize × USize × USize)
  | .eq d a b => some (0, d, a, b)
  | .ne d a b => some (1, d, a, b)
  | .ult d a b => some (2, d, a, b)
  | .ule d a b => some (3, d, a, b)
  | _ => none

/-- Fuse adjacent instructions into superinstructions, and let jumps charge the fuel of the
block they enter. Translation makes every jump target a `fuel`, and no group starts at a
`fuel`, so a fused group is always entered at its first instruction (also after the jumps
are moved past the `fuel` they target); the replaced instructions stay in place
(unexecuted) and keep their `rest` entries. -/
private def peephole (code : Array FI) : Array FI := Id.run do
  let mut code := code
  for i in [0:code.size] do
    match code[i]!, code[i + 1]? with
    | .mov d a, some (.setz h) => if h == d + 8 then code := code.set! i (.zext2 d a)
    | x, some y =>
      match cmpOf x, y with
      | some (k, d, a, b), .trapIf (.s c) z r =>
        if c == d then code := code.set! i (.tcmp k d a b z r)
      | some (k, d, a, b), .brz c t n =>
        if c == d then code := code.set! i (.jcmp k d a b t true n)
      | some (k, d, a, b), .brnz c t n =>
        if c == d then code := code.set! i (.jcmp k d a b t false n)
      | _, _ => pure ()
    | _, _ => pure ()
  -- a jump to a basic block charges the block's fuel itself and skips its `fuel`
  for i in [0:code.size] do
    let merge (t : USize) (k : USize → UInt64 → FI) (n : UInt64) : FI :=
      match code[t.toNat]? with
      | some (.fuel m) => k (t + 1) (n + m)
      | _ => k t n
    match code[i]! with
    | .jmp t => code := code.set! i (merge t .jmpF 0)
    | .jmpF t n => code := code.set! i (merge t .jmpF n)
    | .brnz c t n => code := code.set! i (merge t (.brnz c) n)
    | .brnz2 c t n => code := code.set! i (merge t (.brnz2 c) n)
    | .brz c t n => code := code.set! i (merge t (.brz c) n)
    | .brz2 c t n => code := code.set! i (merge t (.brz2 c) n)
    | .jcmp k d a b t z n => code := code.set! i (merge t (fun t n => .jcmp k d a b t z n) n)
    | _ => pure ()
  for i in [0:code.size] do
    match code[i]!, code[i + 2]?, code[i + 4]? with
    | .zext2 x a, some (.zext2 y b), some (.mul2 p x' y') =>
      if x == x' && y == y' then code := code.set! i (.mulw p x y a b)
    | _, _, _ => pure ()
  code

/-- Translate one function. `tracked`: locals whose reads need run-time checks (from a first
pass); the result's last component lists the locals with an unproven read. -/
private def translateWith (f : CFunc) (tys : Array VTy) (calleeParams : Array (Array VTy))
    (imports : Array Import) (tracked : Array Bool) : FFunc × Array Bool := Id.run do
  -- slot layout: locals, then flags, then constants (allocated during translation)
  let mut next := 0
  let mut vnext := 0
  let mut fds : Array FD := #[]
  for i in [0:f.nLocals] do
    let t := tys[i]?.getD (.bv .w64)
    match t with
    | .vec _ _ => fds := fds.push (.v vnext); vnext := vnext + 1
    | t => if slotsOf t == 2 then fds := fds.push (.s2 (slotOff next)); next := next + 2
           else fds := fds.push (.s (slotOff next)); next := next + 1
  let mut flags : Array (Option Nat) := #[]
  let mut init : Array (USize × UInt64) := #[]
  for i in [0:f.nLocals] do
    if tracked[i]?.getD false then
      flags := flags.push (some next); init := init.push (slotOff next, 0); next := next + 1
    else flags := flags.push none
  let mut D := Array.replicate f.nLocals false
  for p in f.params do D := D.set! p true
  let env : TEnv := { tys, fds, flags, calleeParams, imports, results := f.results }
  let st0 : TS := { next, init, D, unproven := Array.replicate f.nLocals false }
  let prog : TM Unit := do
    emit (.fuel 0)
    tBody [] f.body
    -- falling off the end
    if f.results.isEmpty then emit .retv else emit .bail
    closeBB
  let ((), s) := (prog.run env).run st0
  -- resolve labels
  let mut code := s.code
  for (pc, l) in s.patches do
    let t := (s.labels[l]!).getD 0
    code := code.set! pc (setTarget t.toUSize code[pc]!)
  code := peephole code
  -- refunds
  let mut total := Array.replicate code.size 0
  for (b, c) in s.bbCost do total := total.set! b c
  let rest := (List.range code.size).toArray.map fun pc =>
    UInt64.ofNat (total[s.bbOf[pc]!]! - s.thru[pc]!)
  let ff : FFunc := { name := f.name, code, size := slotOff s.next, vsize := vnext
                      params := f.params.map fun p => fds[p]!, results := f.results
                      init := s.init, rest }
  (ff, s.unproven)

/-- Translate a function: a first pass finds the reads the static analysis cannot prove, a
second (only if there are any) adds their checks. -/
def translate (f : CFunc) (tys : Array VTy) (calleeParams : Array (Array VTy))
    (imports : Array Import) : FFunc :=
  let (ff, unproven) := translateWith f tys calleeParams imports #[]
  if unproven.any id then (translateWith f tys calleeParams imports unproven).1 else ff

/-! ## The machine -/

/-- Standard output and error so far. -/
structure Aux where
  out : ByteArray := .empty
  err : ByteArray := .empty
  ws  : WState := {}

structure Frame where
  fi  : Nat
  pc  : USize
  bp  : USize
  vbp : Nat
  sp  : UInt64
  dsts : Array FD
  deriving Inhabited

structure Ctx where
  P  : Prog
  fs : Array FFunc

inductive Res where
  | done (vals : Array RV) (B : ByteArray) (H : Heap) (X : Aux) (fuel : UInt64)
  | trap (r : TrapReason) (B : ByteArray) (H : Heap) (X : Aux) (fuel : UInt64)
  | bail

instance : Inhabited Res := ⟨.bail⟩

/-- The sentinel of an address that does not fit 64 bits. -/
@[inline] def ovf : UInt64 := 0xFFFFFFFFFFFFFFFF

@[inline] def hbase : UInt64 := 0x4000000000000000

@[inline] def rs (R : @& ByteArray) (bp o : USize) : UInt64 := rd64 R (bp + o)

/-- `base + i·sc + off`, or `ovf` when it does not fit 64 bits. -/
@[inline] def ea (base i sc maxI off : UInt64) : UInt64 :=
  if i > maxI then ovf else
  let x := base + i * sc
  if x < base then ovf else
  let y := x + off
  if y < x then ovf else y

@[inline] def eaFA (R : @& ByteArray) (bp : USize) (a : FA) : UInt64 :=
  let base := rs R bp a.b
  if !a.hasI then
    let y := base + a.off
    if y < base then ovf else y
  else
    match a.i with
    | .s o => ea base (rs R bp o) a.sc a.maxI a.off
    | .s2 o => if rs R bp (o + 8) != 0 then ovf else ea base (rs R bp o) a.sc a.maxI a.off
    | .v _ => ovf

/-- Is `[x, x + n)` inside a live heap block (`x ≥ heapBase`)? -/
def heapOk (H : @& Heap) (x n : UInt64) : Bool :=
  let r := x - hbase
  let id := (r >>> 32).toNat
  let off := r &&& 0xFFFFFFFF
  if h : id < H.blocks.size then
    match H.blocks[id] with
    | some b => off + n ≤ b.size.toUInt64
    | none => false
  else false

/-- `n ∈ {1, 2, 4, 8}` bytes at heap address `x` (after `heapOk`). -/
def heapRd (H : @& Heap) (x : UInt64) (n : UInt8) : UInt64 :=
  let r := x - hbase
  let id := (r >>> 32).toNat
  let off := (r &&& 0xFFFFFFFF).toUSize
  if h : id < H.blocks.size then
    match H.blocks[id] with
    | some b => ldRaw b off n
    | none => 0
  else 0

/-- Store the low `n ∈ {1, 2, 4, 8}` bytes of `v` at heap address `x` (after `heapOk`). -/
def heapWr (H : Heap) (x : UInt64) (n : UInt8) (v : UInt64) : Heap :=
  match H with
  | ⟨blocks, used, ars, arOf⟩ =>
    let r := x - hbase
    let id := (r >>> 32).toNat
    let off := (r &&& 0xFFFFFFFF).toUSize
    if h : id < blocks.size then
      match blocks[id] with
      | some b =>
        let blocks := blocks.set id none
        ⟨blocks.set! id (some (stRaw b off n v)), used, ars, arOf⟩
      | none => ⟨blocks, used, ars, arOf⟩
    else ⟨blocks, used, ars, arOf⟩

/-- `n` bytes at `x` (flat below the stack top, or inside one live heap block). -/
def readBytes (B : @& ByteArray) (H : @& Heap) (x n sp : UInt64) : Option ByteArray :=
  if x ≥ hbase then
    if heapOk H x n then
      let r := x - hbase
      match H.blocks[(r >>> 32).toNat]! with
      | some b => let o := (r &&& 0xFFFFFFFF).toNat; some (b.extract o (o + n.toNat))
      | none => none
    else none
  else if x < sp && n ≤ sp - x then some (B.extract x.toNat (x.toNat + n.toNat))
  else none

/-- Write `bs` at `x` (heap block, or flat below the stack top outside the read-only data). -/
def writeBytes (B : ByteArray) (H : Heap) (x : UInt64) (bs : ByteArray) (sp roLo roHi : UInt64) :
    Option (ByteArray × Heap) :=
  let n := bs.size.toUInt64
  if x ≥ hbase then
    if heapOk H x n then
      match H with
      | ⟨blocks, used, ars, arOf⟩ =>
        let r := x - hbase
        let id := (r >>> 32).toNat
        match blocks[id]! with
        | some b =>
          let blocks := blocks.set! id none
          let o := (r &&& 0xFFFFFFFF).toNat
          some (B, ⟨blocks.set! id (some (bs.copySlice 0 b o bs.size)), used, ars, arOf⟩)
        | none => none
    else none
  else if x < sp && n ≤ sp - x && (x + n ≤ roLo || roHi ≤ x) then
    some (bs.copySlice 0 B x.toNat bs.size, H)
  else none

def getRV (R : @& ByteArray) (V : @& Array (Array Nat)) (bp : USize) (vbp : Nat) : FD → RV
  | .s o => .v (rs R bp o) 0
  | .s2 o => .v (rs R bp o) (rs R bp (o + 8))
  | .v i => .vec (V[vbp + i]?.getD #[])

/-- Write `r` into `d` (`none`: it does not fit, e.g. a high word in a one-slot register). -/
def setRV (R : ByteArray) (V : Array (Array Nat)) (bp : USize) (vbp : Nat) (d : FD) (r : RV) :
    Option (ByteArray × Array (Array Nat)) :=
  match d, r with
  | .s o, .v lo hi => if hi != 0 then none else some (wr64 R (bp + o) lo, V)
  | .s2 o, .v lo hi => some (wr64 (wr64 R (bp + o) lo) (bp + o + 8) hi, V)
  | .v i, .vec xs => some (R, V.set! (vbp + i) xs)
  | _, _ => none

def setRVs (R : ByteArray) (V : Array (Array Nat)) (bp : USize) (vbp : Nat) (ds : Array FD)
    (rs : Array RV) : Option (ByteArray × Array (Array Nat)) := Id.run do
  if ds.size != rs.size then return none
  let mut R := R
  let mut V := V
  for h : k in [0:ds.size] do
    match setRV R V bp vbp ds[k] rs[k]! with
    | some (R', V') => R := R'; V := V'
    | none => return none
  some (R, V)

/-- Copy values between frames (caller `fs` at `bp`/`vbp` to callee `ds` at `nbp`/`nvbp`). -/
def moveVals (R : ByteArray) (V : Array (Array Nat)) (bp : USize) (vbp : Nat) (fs : Array FD)
    (nbp : USize) (nvbp : Nat) (ds : Array FD) : ByteArray × Array (Array Nat) := Id.run do
  let mut R := R
  let mut V := V
  for h : k in [0:fs.size] do
    match fs[k], ds[k]? with
    | .s a, some (.s d) => R := wr64 R (nbp + d) (rs R bp a)
    | .s a, some (.s2 d) => R := wr64 (wr64 R (nbp + d) (rs R bp a)) (nbp + d + 8) 0
    | .s2 a, some (.s2 d) =>
      let lo := rs R bp a
      let hi := rs R bp (a + 8)
      R := wr64 (wr64 R (nbp + d) lo) (nbp + d + 8) hi
    | .s2 a, some (.s d) => R := wr64 R (nbp + d) (rs R bp a)
    | .v a, some (.v d) => V := V.set! (nvbp + d) (V[vbp + a]?.getD #[])
    | _, _ => pure ()
  (R, V)

def initSlots (R : ByteArray) (bp : USize) (init : Array (USize × UInt64)) : ByteArray :=
  init.foldl (fun R (o, v) => wr64 R (bp + o) v) R

/-- Make the register file at least `need` bytes. -/
def growR (R : ByteArray) (need : USize) : ByteArray :=
  if need.toNat ≤ R.size then R
  else R ++ ByteArray.mk (Array.replicate (max need.toNat (2 * R.size) - R.size) 0)

def growV (V : Array (Array Nat)) (need : Nat) : Array (Array Nat) :=
  if need ≤ V.size then V else V ++ Array.replicate (max need (2 * V.size) - V.size) #[]

@[inline] def restAt (C : Ctx) (fi : Nat) (pc : USize) : UInt64 :=
  match C.fs[fi]? with
  | some f => f.rest[pc.toNat]?.getD 0
  | none => 0

/-- The fuel the reference has left when a trap at `pc` of function `fi` ends the run: the
rest of every unfinished basic block is refunded. -/
def refund (C : Ctx) (frs : Array Frame) (fi : Nat) (pc : USize) (fuel : UInt64) : UInt64 :=
  frs.foldl (fun acc fr => acc + restAt C fr.fi fr.pc) (fuel + restAt C fi pc)

/-- Comparison `k` (0 `eq`, 1 `ne`, 2 `ult`, 3 `ule`). -/
@[inline] def cmpK (k : UInt8) (a b : UInt64) : Bool :=
  match k with
  | 0 => a == b | 1 => a != b | 2 => a < b | _ => a ≤ b

@[inline] def isTrueFD (R : @& ByteArray) (bp : USize) : FD → Bool
  | .s o => rs R bp o != 0
  | .s2 o => rs R bp o != 0 || rs R bp (o + 8) != 0
  | .v _ => false

/-- `alignUp` on words (no overflow: `sp` and `align` are below 2^62). -/
@[inline] def alignUpU (n a : UInt64) : UInt64 := if a == 0 then n else (n + a - 1) / a * a

/-- The memory part of `alloca` (as `Interp.exec`): zero `[base, top)` and grow. -/
def allocaMem (B : ByteArray) (base top : UInt64) : ByteArray :=
  let size := B.size
  let lo := min base.toNat size
  let hi := min top.toNat size
  let B := if lo < hi then fillRaw B lo.toUSize (hi - lo).toUSize 0 else B
  if top.toNat ≤ B.size then B
  else B ++ ByteArray.mk (Array.replicate (max top.toNat (2 * B.size) - B.size) 0)

/-- 64-bit `addCarry`/`subBorrow` at width `k` on in-range operands, carry in `c ∈ {0,1}`. -/
@[inline] def adcU (k a b c : UInt64) : UInt64 × UInt64 :=
  if k == 64 then
    let s1 := a + b
    let s2 := s1 + c
    (s2, b2u (s1 < a || s2 < s1))
  else
    let t := a + b + c
    (t &&& ((1 <<< k) - 1), t >>> k)

@[inline] def sbbU (k a b c : UInt64) : UInt64 × UInt64 :=
  if k == 64 then
    let d1 := a - b
    let d2 := d1 - c
    (d2, b2u (a < b || d1 < c))
  else
    ((a - b - c) &&& ((1 <<< k) - 1), b2u (a < b + c))

/-- 128-bit addition and subtraction on limbs (agree with `binNat .add/.sub .w128`). -/
@[inline] def add128 (alo ahi blo bhi : UInt64) : UInt64 × UInt64 :=
  let lo := alo + blo
  (lo, ahi + bhi + b2u (lo < alo))

@[inline] def sub128 (alo ahi blo bhi : UInt64) : UInt64 × UInt64 :=
  (alo - blo, ahi - bhi - b2u (alo < blo))

/-- 128-bit product on limbs, modulo `2^128` (agrees with `binNat .mul .w128`). -/
@[inline] def mul128 (alo ahi blo bhi : UInt64) : UInt64 × UInt64 :=
  (alo * blo, mulhi64 alo blo + alo * bhi + ahi * blo)

/-- 128-bit shifts on limbs (amount `(blo, bhi)`; agree with `binNat .shl/.lshr .w128`). -/
@[inline] def shl128 (lo hi blo bhi : UInt64) : UInt64 × UInt64 :=
  if bhi != 0 || blo ≥ 128 then (0, 0)
  else if blo == 0 then (lo, hi)
  else if blo < 64 then (lo <<< blo, (hi <<< blo) ||| (lo >>> (64 - blo)))
  else (0, lo <<< (blo - 64))

@[inline] def lshr128 (lo hi blo bhi : UInt64) : UInt64 × UInt64 :=
  if bhi != 0 || blo ≥ 128 then (0, 0)
  else if blo == 0 then (lo, hi)
  else if blo < 64 then ((lo >>> blo) ||| (hi <<< (64 - blo)), hi >>> blo)
  else (hi >>> (blo - 64), 0)

/-- The machine. `frs`: the callers' frames; `fi`/`f`: the running function; `bp`/`vbp`: its
register windows; `B`: flat memory, `H`: the heap, `X`: output; `sp`: stack top. -/
partial def go (C : Ctx) (frs : Array Frame) (fi : Nat) (f : FFunc) (pc bp : USize) (vbp : Nat)
    (R : ByteArray) (V : Array (Array Nat)) (B : ByteArray) (H : Heap) (X : Aux)
    (sp fuel : UInt64) : Res :=
  let code := f.code
  if h : pc.toNat < code.size then
    match code.uget pc h with
    | .fuel n =>
      if fuel < n then .bail
      else go C frs fi f (pc + 1) bp vbp R V B H X sp (fuel - n)
    | .jmp t => go C frs fi f t bp vbp R V B H X sp fuel
    | .jmpF t n =>
      if fuel < n then .bail
      else go C frs fi f t bp vbp R V B H X sp (fuel - n)
    | .brnz c t n =>
      if rs R bp c != 0 then
        if fuel < n then .bail
        else go C frs fi f t bp vbp R V B H X sp (fuel - n)
      else go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
    | .brnz2 c t n =>
      if rs R bp c != 0 || rs R bp (c + 8) != 0 then
        if fuel < n then .bail
        else go C frs fi f t bp vbp R V B H X sp (fuel - n)
      else go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
    | .brz c t n =>
      if rs R bp c == 0 then
        if fuel < n then .bail else go C frs fi f t bp vbp R V B H X sp (fuel - n)
      else go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
    | .brz2 c t n =>
      if rs R bp c == 0 && rs R bp (c + 8) == 0 then
        if fuel < n then .bail else go C frs fi f t bp vbp R V B H X sp (fuel - n)
      else go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
    | .add d a b m =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) ((rs R bp a + rs R bp b) &&& m)) V B H X sp fuel
    | .sub d a b m =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) ((rs R bp a - rs R bp b) &&& m)) V B H X sp fuel
    | .mul d a b m =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) ((rs R bp a * rs R bp b) &&& m)) V B H X sp fuel
    | .and d a b =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (rs R bp a &&& rs R bp b)) V B H X sp fuel
    | .or d a b =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (rs R bp a ||| rs R bp b)) V B H X sp fuel
    | .xor d a b =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (rs R bp a ^^^ rs R bp b)) V B H X sp fuel
    | .shl d a b k m =>
      let s := rs R bp b
      let v := if s ≥ k then 0 else (rs R bp a <<< s) &&& m
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) v) V B H X sp fuel
    | .lshr d a b k =>
      let s := rs R bp b
      let v := if s ≥ k then 0 else rs R bp a >>> s
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) v) V B H X sp fuel
    | .mulhiN d a b k =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) ((rs R bp a * rs R bp b) >>> k)) V B H X sp fuel
    | .mulhi64 d a b =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (mulhi64 (rs R bp a) (rs R bp b))) V B H X sp fuel
    | .rotl d a b k m =>
      let x := rs R bp a
      let s := rs R bp b % k
      let v := if s == 0 then x else ((x <<< s) ||| (x >>> (k - s))) &&& m
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) v) V B H X sp fuel
    | .rotr d a b k m =>
      let x := rs R bp a
      let s := rs R bp b % k
      let v := if s == 0 then x else ((x >>> s) ||| (x <<< (k - s))) &&& m
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) v) V B H X sp fuel
    | .udiv d a b m =>
      let y := rs R bp b
      let v := if y == 0 then m else rs R bp a / y
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) v) V B H X sp fuel
    | .urem d a b =>
      let x := rs R bp a
      let y := rs R bp b
      let v := if y == 0 then x else x % y
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) v) V B H X sp fuel
    | .eq d a b =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (b2u (rs R bp a == rs R bp b))) V B H X sp fuel
    | .ne d a b =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (b2u (rs R bp a != rs R bp b))) V B H X sp fuel
    | .ult d a b =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (b2u (rs R bp a < rs R bp b))) V B H X sp fuel
    | .ule d a b =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (b2u (rs R bp a ≤ rs R bp b))) V B H X sp fuel
    | .bin d a b op w =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (bin64 op w (rs R bp a) (rs R bp b))) V B H X sp fuel
    | .not d a m =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) ((~~~(rs R bp a)) &&& m)) V B H X sp fuel
    | .trunc d a m =>
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (rs R bp a &&& m)) V B H X sp fuel
    | .sext d a fw tw =>
      match sextRV fw tw (rs R bp a) 0 with
      | .v lo _ => go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) lo) V B H X sp fuel
      | _ => .bail
    | .add2 d a b =>
      let (lo, hi) := add128 (rs R bp a) (rs R bp (a + 8)) (rs R bp b) (rs R bp (b + 8))
      go C frs fi f (pc + 1) bp vbp (wr64 (wr64 R (bp + d) lo) (bp + d + 8) hi) V B H X sp fuel
    | .sub2 d a b =>
      let (lo, hi) := sub128 (rs R bp a) (rs R bp (a + 8)) (rs R bp b) (rs R bp (b + 8))
      go C frs fi f (pc + 1) bp vbp (wr64 (wr64 R (bp + d) lo) (bp + d + 8) hi) V B H X sp fuel
    | .mul2 d a b =>
      let (lo, hi) := mul128 (rs R bp a) (rs R bp (a + 8)) (rs R bp b) (rs R bp (b + 8))
      go C frs fi f (pc + 1) bp vbp (wr64 (wr64 R (bp + d) lo) (bp + d + 8) hi) V B H X sp fuel
    | .shl2 d a b =>
      let (lo, hi) := shl128 (rs R bp a) (rs R bp (a + 8)) (rs R bp b) (rs R bp (b + 8))
      go C frs fi f (pc + 1) bp vbp (wr64 (wr64 R (bp + d) lo) (bp + d + 8) hi) V B H X sp fuel
    | .lshr2 d a b =>
      let (lo, hi) := lshr128 (rs R bp a) (rs R bp (a + 8)) (rs R bp b) (rs R bp (b + 8))
      go C frs fi f (pc + 1) bp vbp (wr64 (wr64 R (bp + d) lo) (bp + d + 8) hi) V B H X sp fuel
    | .bin2 d a b op =>
      match bin128 op (rs R bp a) (rs R bp (a + 8)) (rs R bp b) (rs R bp (b + 8)) with
      | .v lo hi =>
        go C frs fi f (pc + 1) bp vbp (wr64 (wr64 R (bp + d) lo) (bp + d + 8) hi) V B H X sp fuel
      | _ => .bail
    | .cmp2 d a b op =>
      match bin128 op (rs R bp a) (rs R bp (a + 8)) (rs R bp b) (rs R bp (b + 8)) with
      | .v lo _ => go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) lo) V B H X sp fuel
      | _ => .bail
    | .not2 d a =>
      let lo := ~~~(rs R bp a)
      let hi := ~~~(rs R bp (a + 8))
      go C frs fi f (pc + 1) bp vbp (wr64 (wr64 R (bp + d) lo) (bp + d + 8) hi) V B H X sp fuel
    | .sext2 d a fw =>
      match sextRV fw .w128 (rs R bp a) 0 with
      | .v lo hi =>
        go C frs fi f (pc + 1) bp vbp (wr64 (wr64 R (bp + d) lo) (bp + d + 8) hi) V B H X sp fuel
      | _ => .bail
    | .mov d a => go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (rs R bp a)) V B H X sp fuel
    | .mov2 d a =>
      let lo := rs R bp a
      let hi := rs R bp (a + 8)
      go C frs fi f (pc + 1) bp vbp (wr64 (wr64 R (bp + d) lo) (bp + d + 8) hi) V B H X sp fuel
    | .setz d => go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) 0) V B H X sp fuel
    | .sel d c a b =>
      let v := if rs R bp c != 0 then rs R bp a else rs R bp b
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) v) V B H X sp fuel
    | .selG d c a b =>
      let r := getRV R V bp vbp (if isTrueFD R bp c then a else b)
      match setRV R V bp vbp d r with
      | some (R, V) => go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
      | none => .bail
    | .alloca d size align =>
      let base := alignUpU sp align
      let top := base + size
      if top ≥ hbase then .bail
      else go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) base) V (allocaMem B base top) H X top fuel
    | .addr d b off =>
      let base := rs R bp b
      let y := base + off
      if y < base || y == ovf then .bail
      else go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) y) V B H X sp fuel
    | .addrG d a =>
      let y := eaFA R bp a
      if y == ovf then .bail
      else go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) y) V B H X sp fuel
    | .ld d b off n =>
      let base := rs R bp b
      let x := base + off
      let nn := n.toUInt64
      if x < base then .bail
      else if x < sp && nn ≤ sp - x then
        go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (ldRaw B x.toUSize n)) V B H X sp fuel
      else if x ≥ hbase && heapOk H x nn then
        go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (heapRd H x n)) V B H X sp fuel
      else .bail
    | .ldx d b i sc maxI off n =>
      let x := ea (rs R bp b) (rs R bp i) sc maxI off
      let nn := n.toUInt64
      if x < sp && nn ≤ sp - x then
        go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (ldRaw B x.toUSize n)) V B H X sp fuel
      else if x != ovf && x ≥ hbase && heapOk H x nn then
        go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) (heapRd H x n)) V B H X sp fuel
      else .bail
    | .ldG d a w =>
      let x := eaFA R bp a
      if x == ovf then .bail else
      match readBytes B H x w.bytes.toUInt64 sp with
      | none => .bail
      | some bs =>
        let r : Option RV := match w with
          | .w128 => some (.v (leRead bs 0 8) (leRead bs 8 8))
          | .w1 => let b := bs.get! 0; if b ≤ 1 then some (.v b.toUInt64 0) else none
          | w => some (.v (leRead bs 0 w.bytes) 0)
        match r with
        | none => .bail
        | some r =>
          match setRV R V bp vbp d r with
          | some (R, V) => go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
          | none => .bail
    | .st b off v n =>
      let base := rs R bp b
      let x := base + off
      let nn := n.toUInt64
      if x < base then .bail
      else if x < sp && nn ≤ sp - x && (x + nn ≤ C.P.roLo.toUInt64 || C.P.roHi.toUInt64 ≤ x) then
        go C frs fi f (pc + 1) bp vbp R V (stRaw B x.toUSize n (rs R bp v)) H X sp fuel
      else if x ≥ hbase && heapOk H x nn then
        go C frs fi f (pc + 1) bp vbp R V B (heapWr H x n (rs R bp v)) X sp fuel
      else .bail
    | .stx b i sc maxI off v n =>
      let x := ea (rs R bp b) (rs R bp i) sc maxI off
      let nn := n.toUInt64
      if x < sp && nn ≤ sp - x && (x + nn ≤ C.P.roLo.toUInt64 || C.P.roHi.toUInt64 ≤ x) then
        go C frs fi f (pc + 1) bp vbp R V (stRaw B x.toUSize n (rs R bp v)) H X sp fuel
      else if x != ovf && x ≥ hbase && heapOk H x nn then
        go C frs fi f (pc + 1) bp vbp R V B (heapWr H x n (rs R bp v)) X sp fuel
      else .bail
    | .stG a v w =>
      let x := eaFA R bp a
      if x == ovf then .bail else
      let bs : ByteArray := match w, getRV R V bp vbp v with
        | .w128, .v lo hi => leWrite (leWrite (zeroBytes 16) 0 8 lo) 8 8 hi
        | .w1, .v lo _ => ByteArray.mk #[(lo &&& 1).toUInt8]
        | w, .v lo _ => leWrite (zeroBytes w.bytes) 0 w.bytes lo
        | _, _ => .empty
      if bs.size != w.bytes then .bail else
      match writeBytes B H x bs sp C.P.roLo.toUInt64 C.P.roHi.toUInt64 with
      | some (B, H) => go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
      | none => .bail
    | .memcpy d s n =>
      let xd := eaFA R bp d
      let xs := eaFA R bp s
      if xd == ovf || xs == ovf then .bail
      else if n == 0 then go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
      else if xs < sp && n ≤ sp - xs && xd < sp && n ≤ sp - xd &&
          (xd + n ≤ C.P.roLo.toUInt64 || C.P.roHi.toUInt64 ≤ xd) then
        go C frs fi f (pc + 1) bp vbp R V (moveRaw B xd.toUSize xs.toUSize n.toUSize) H X sp fuel
      else
        match readBytes B H xs n sp with
        | none => .bail
        | some tmp =>
          match writeBytes B H xd tmp sp C.P.roLo.toUInt64 C.P.roHi.toUInt64 with
          | some (B, H) => go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
          | none => .bail
    | .copyBytes d s cn =>
      let xd := eaFA R bp d
      let xs := eaFA R bp s
      let n := rs R bp cn
      if xd == ovf || xs == ovf then .bail
      else if n == 0 then go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
      else if n ≥ hbase then .bail
      else if xd < xs + n && xs < xd + n then .bail
      else if xs < sp && n ≤ sp - xs && xd < sp && n ≤ sp - xd &&
          (xd + n ≤ C.P.roLo.toUInt64 || C.P.roHi.toUInt64 ≤ xd) then
        go C frs fi f (pc + 1) bp vbp R V (moveRaw B xd.toUSize xs.toUSize n.toUSize) H X sp fuel
      else
        match readBytes B H xs n sp with
        | none => .bail
        | some tmp =>
          match writeBytes B H xd tmp sp C.P.roLo.toUInt64 C.P.roHi.toUInt64 with
          | some (B, H) => go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
          | none => .bail
    | .memset d byte n =>
      let xd := eaFA R bp d
      if xd == ovf then .bail
      else if n == 0 then go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
      else if xd < hbase && xd < sp && n ≤ sp - xd &&
          (xd + n ≤ C.P.roLo.toUInt64 || C.P.roHi.toUInt64 ≤ xd) then
        go C frs fi f (pc + 1) bp vbp R V (fillRaw B xd.toUSize n.toUSize byte) H X sp fuel
      else if n ≥ hbase then .bail
      else
        match writeBytes B H xd (fillRaw (zeroBytes n.toNat) 0 n.toUSize byte) sp
            C.P.roLo.toUInt64 C.P.roHi.toUInt64 with
        | some (B, H) => go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
        | none => .bail
    | .fillBytes d cb cn =>
      let xd := eaFA R bp d
      let byte := (rs R bp cb).toUInt8
      let n := rs R bp cn
      if xd == ovf then .bail
      else if n == 0 then go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
      else if xd < hbase && xd < sp && n ≤ sp - xd &&
          (xd + n ≤ C.P.roLo.toUInt64 || C.P.roHi.toUInt64 ≤ xd) then
        go C frs fi f (pc + 1) bp vbp R V (fillRaw B xd.toUSize n.toUSize byte) H X sp fuel
      else if n ≥ hbase then .bail
      else
        match writeBytes B H xd (fillRaw (zeroBytes n.toNat) 0 n.toUSize byte) sp
            C.P.roLo.toUInt64 C.P.roHi.toUInt64 with
        | some (B, H) => go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
        | none => .bail
    | .vload d lane n a =>
      let x := eaFA R bp a
      let k := lane.bytes
      if x == ovf then .bail else
      match readBytes B H x (n * k).toUInt64 sp with
      | none => .bail
      | some bs =>
        let lanes := (Array.range n).map fun j => (leRead bs (j * k) k).toNat
        go C frs fi f (pc + 1) bp vbp R (V.set! (vbp + d) lanes) B H X sp fuel
    | .vstore lane n a v =>
      let x := eaFA R bp a
      let k := lane.bytes
      if x == ovf then .bail else
      let lanes := V[vbp + v]?.getD #[]
      let bs := (List.range n).foldl
        (fun bs j => leWrite bs (j * k) k (UInt64.ofNat (lanes.getD j 0))) (zeroBytes (n * k))
      match writeBytes B H x bs sp C.P.roLo.toUInt64 C.P.roHi.toUInt64 with
      | some (B, H) => go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
      | none => .bail
    | .adc s co a b c k =>
      let (r, cy) := adcU k (rs R bp a) (rs R bp b) (rs R bp c)
      go C frs fi f (pc + 1) bp vbp (wr64 (wr64 R (bp + s) r) (bp + co) cy) V B H X sp fuel
    | .sbb s bo a b c k =>
      let (r, br) := sbbU k (rs R bp a) (rs R bp b) (rs R bp c)
      go C frs fi f (pc + 1) bp vbp (wr64 (wr64 R (bp + s) r) (bp + bo) br) V B H X sp fuel
    | .prim dsts p args tys =>
      let pvs := (tys.toList.zip args.toList).map fun (t, a) => (getRV R V bp vbp a).toPVal t
      let rs := p.eval pvs
      let rs := match p with
        | .float _ => if rs.length != dsts.size then FloatPrim.splitLimbs rs else rs
        | _ => rs
      if rs.length != dsts.size then .bail else
      match setRVs R V bp vbp dsts (rs.map RV.ofPVal).toArray with
      | some (R, V) => go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
      | none => .bail
    | .assume c =>
      if isTrueFD R bp c then go C frs fi f (pc + 1) bp vbp R V B H X sp fuel else .bail
    | .call gi args dsts =>
      if frs.size + 1 > C.P.maxDepth then .bail else
      match C.fs[gi]? with
      | none => .bail
      | some g =>
        let nbp := bp + f.size
        let nvbp := vbp + f.vsize
        let R := growR R (nbp + g.size)
        let V := if g.vsize == 0 then V else growV V (nvbp + g.vsize)
        let (R, V) := moveVals R V bp vbp args nbp nvbp g.params
        let R := initSlots R nbp g.init
        go C (frs.push { fi, pc, bp, vbp, sp, dsts }) gi g 0 nbp nvbp R V B H X sp fuel
    | .ret vals =>
      if frs.isEmpty then .done (vals.map (getRV R V bp vbp)) B H X fuel
      else
        let fr := frs.back!
        match C.fs[fr.fi]? with
        | none => .bail
        | some cf =>
          let (R, V) := moveVals R V bp vbp vals fr.bp fr.vbp fr.dsts
          go C frs.pop fr.fi cf (fr.pc + 1) fr.bp fr.vbp R V B H X fr.sp fuel
    | .retv =>
      if frs.isEmpty then .done #[] B H X fuel
      else
        let fr := frs.back!
        match C.fs[fr.fi]? with
        | none => .bail
        | some cf => go C frs.pop fr.fi cf (fr.pc + 1) fr.bp fr.vbp R V B H X fr.sp fuel
    | .trap r => .trap r B H X (refund C frs fi pc fuel)
    | .callExt ii args dsts =>
      match C.P.imports[ii]? with
      | none => .bail
      | some imp =>
        let vals := args.map (getRV R V bp vbp)
        let vs := (imp.params.zip vals.toList).map fun (t, r) => r.toVal t
        let M : Mem := { b := B, h := H, out := X.out, err := X.err, ws := X.ws }
        let size := B.size
        let builtIn := (mmioCall imp.name vs M sp.toNat C.P.roLo C.P.roHi).orElse fun _ =>
          C.P.world.bind (ioCall · imp.name vs M sp.toNat C.P.roLo C.P.roHi)
        let res : Option (Outcome × Mem) :=
          match builtIn with
          | some (.error _) => none
          | some (.ok r) => some r
          | none =>
            match C.P.host imp.name vs M.b with
            | .error _ => none
            | .ok (.trapped r, B') => some (.trapped r, { M with b := B' })
            | .ok (.returned rs, B') =>
              if B'.size != size then none
              else if rs.length != imp.results.length ||
                  !(rs.zip imp.results).all (fun (v, t) => v.hasTy t) then none
              else some (.returned rs, { M with b := B' })
        match res with
        | none => .bail
        | some (.trapped r, M') =>
          .trap r M'.b M'.h { out := M'.out, err := M'.err, ws := M'.ws } (refund C frs fi pc fuel)
        | some (.returned rs, M') =>
          match setRVs R V bp vbp dsts (rs.map RV.ofVal).toArray with
          | some (R, V) =>
            go C frs fi f (pc + 1) bp vbp R V M'.b M'.h { out := M'.out, err := M'.err, ws := M'.ws } sp fuel
          | none => .bail
    | .halloc d cs =>
      let size := (rs R bp cs).toNat
      if H.used + heapCost size > C.P.heapLimit then
        .trap .outOfMemory B H X (refund C frs fi pc fuel)
      else if size ≥ 2 ^ 32 then .bail
      else
        let (H, a) := H.alloc size
        go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) a.toUInt64) V B H X sp fuel
    | .hfree q =>
      match H.free? (rs R bp q).toNat with
      | some H => go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
      | none => .bail
    | .hrealloc d q cs fresh =>
      let size := (rs R bp cs).toNat
      if H.used + heapCost size > C.P.heapLimit then
        .trap .outOfMemory B H X (refund C frs fi pc fuel)
      else if size ≥ 2 ^ 32 then .bail
      else
        match H.realloc? (if fresh then none else some (rs R bp q).toNat) size with
        | some (H, a) => go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) a.toUInt64) V B H X sp fuel
        | none => .bail
    | .arenaEnter d =>
      let (H, a) := H.enterArena
      go C frs fi f (pc + 1) bp vbp (wr64 R (bp + d) a.toUInt64) V B H X sp fuel
    | .arenaExit q =>
      match H.exitArena (rs R bp q).toNat with
      | .ok H => go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
      | .error _ => .bail
    | .trapIf c z r =>
      if isTrueFD R bp c != z then
        let fuel := refund C frs fi pc fuel
        if fuel < 1 then .bail else .trap r B H X (fuel - 1)
      else go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
    | .tcmp k d a b z r =>
      let c := cmpK k (rs R bp a) (rs R bp b)
      if c != z then
        let fuel := refund C frs fi (pc + 1) fuel
        if fuel < 1 then .bail else .trap r B H X (fuel - 1)
      else go C frs fi f (pc + 2) bp vbp (wr64 R (bp + d) (b2u c)) V B H X sp fuel
    | .jcmp k d a b t z n =>
      let c := cmpK k (rs R bp a) (rs R bp b)
      let R := wr64 R (bp + d) (b2u c)
      if c != z then
        if fuel < n then .bail
        else go C frs fi f t bp vbp R V B H X sp (fuel - n)
      else go C frs fi f (pc + 2) bp vbp R V B H X sp fuel
    | .zext2 d a =>
      go C frs fi f (pc + 2) bp vbp (wr64 (wr64 R (bp + d) (rs R bp a)) (bp + d + 8) 0) V B H X sp fuel
    | .mulw p x y a b =>
      let va := rs R bp a
      let vb := rs R bp b
      let R := wr64 (wr64 R (bp + x) va) (bp + x + 8) 0
      let R := wr64 (wr64 R (bp + y) vb) (bp + y + 8) 0
      go C frs fi f (pc + 5) bp vbp (wr64 (wr64 R (bp + p) (va * vb)) (bp + p + 8) (mulhi64 va vb)) V B H X sp fuel
    | .chk o =>
      if rs R bp o == 0 then .bail else go C frs fi f (pc + 1) bp vbp R V B H X sp fuel
    | .mark o => go C frs fi f (pc + 1) bp vbp (wr64 R (bp + o) 1) V B H X sp fuel
    | .bail => .bail
  else .bail

/-! ## Entry -/

/-- The functions a body calls. -/
partial def callees (body : Array CInst) (acc : Array Nat) : Array Nat :=
  body.foldl (fun acc i => match i with
    | .call _ fi _ => acc.push fi
    | .block b | .loop b => callees b acc
    | .ite _ t e => callees e (callees t acc)
    | .switch _ _ arms d => callees d (arms.foldl (fun acc b => callees b acc) acc)
    | _ => acc) acc

/-- The functions reachable by calls from function `entry`. -/
def reachable (P : Prog) (entry : Nat) : Array Bool := Id.run do
  let mut seen := Array.replicate P.funcs.size false
  let mut todo := #[entry]
  while h : todo.size > 0 do
    let fi := todo.back
    todo := todo.pop
    if seen[fi]?.getD true then continue
    seen := seen.set! fi true
    if let some f := P.funcs[fi]? then todo := callees f.body todo
  seen

/-- Translate the functions of a compiled module reachable from `entry` (the Flow module
`m` gives local types); the others become a single `bail`, never executed. -/
def translateModule (P : Prog) (m : Module) (entry : Nat) : Array FFunc :=
  let funcs := m.funcs.toArray
  let calleeParams := P.funcs.map (·.paramTys)
  let live := reachable P entry
  (P.funcs.zip funcs).mapIdx fun i (cf, f) =>
    if !(live[i]?.getD false) then { name := cf.name, code := #[.bail] } else
    let tys := Id.run do
      let mut tys := Array.replicate cf.nLocals (VTy.bv .w64)
      for l in f.locals do
        if l.id < tys.size then tys := tys.set! l.id l.ty
      tys
    translate cf tys calleeParams P.imports

/-- A prepared module (`Interp.prepare`) with the functions one entry reaches translated for the
fast machine. -/
structure PreparedFn where
  prep  : Prepared
  /-- The entry's number. -/
  entry : Nat
  fs    : Array FFunc

/-- Translate what `fn` reaches; `none` if `m` (which `P` was prepared from) has no such
function. -/
def prepareFn (P : Prepared) (m : Module) (fn : String) : Option PreparedFn := do
  let fi ← P.prog.funcs.findIdx? (·.name == fn)
  pure { prep := P, entry := fi, fs := translateModule P.prog m fi }

/-- `Interp.callPrepared` on the fast machine; `none` when it gives up. -/
def callPreparedFn (F : PreparedFn) (fuel : Nat) (args : List Val) (mem : ByteArray)
    (heap : Heap) (cells : List Nat) : Option CallResult := do
  let P := { F.prep.prog with fuel0 := fuel }
  let sp := F.prep.sp
  guard (mem.size ≤ F.prep.base && fuel < 2 ^ 63 && sp < 2 ^ 40)
  let empty := (P.dataAddrs.lookup "clv$empty").getD 0
  let args := args.map fun
    | .ptr a => if a == emptyMarker then .ptr empty else .ptr a
    | v => v
  let M := cells.foldl (fun M c =>
    if leRead M c 8 == UInt64.ofNat emptyMarker then leWrite M c 8 (UInt64.ofNat empty)
    else M) (F.prep.memory mem)
  let f ← P.funcs[F.entry]?
  guard (args.length == f.paramTys.size && (args.zip f.paramTys.toList).all fun (a, t) => a.hasTy t)
  let g ← F.fs[F.entry]?
  let C : Ctx := { P, fs := F.fs }
  -- the arguments into the first window
  let R := growR (ByteArray.mk (Array.replicate 4096 0)) g.size
  let V := growV #[] g.vsize
  let (R, V) ← setRVs R V 0 0 g.params (args.map RV.ofVal).toArray
  let R := initSlots R 0 g.init
  match go C #[] F.entry g 0 0 0 R V M heap {} sp.toUInt64 fuel.toUInt64 with
  | .bail => none
  | .done vals B H X left =>
    let final : Mem := { b := B, h := H, out := X.out, err := X.err, ws := X.ws }
    let outcome := Outcome.returned ((f.results.toList.zip vals.toList).map fun (t, v) => v.toVal t)
    pure { outcome, mem := B.extract 0 mem.size, steps := fuel - left.toNat, final }
  | .trap r B H X left =>
    let final : Mem := { b := B, h := H, out := X.out, err := X.err, ws := X.ws }
    pure { outcome := .trapped r, mem := B.extract 0 mem.size, steps := fuel - left.toNat, final }

/-- `Interp.callFuncWith` on the fast machine: the same result, computed by the reference
whenever the fast machine gives up. -/
def callFuncWith (cfg : Config) (m : Module) (fn : String) (args : List Val) (mem : ByteArray)
    (heap : Heap := {}) (cells : List Nat := []) (strict : Bool := false) :
    Except String CallResult := do
  let P ← prepare cfg m mem.size
  match (prepareFn P m fn).bind (callPreparedFn · cfg.fuel args mem heap cells) with
  | some r => pure r
  | none =>
    if strict then throw "InterpFast: the fast interpreter gave up (--interp=fast-only)"
    else callPrepared P cfg.fuel fn args mem heap cells

/-! ## Engines -/

/-- Which interpreter runs a call: the fast machine (default) or the reference. -/
inductive Engine where
  | fast
  | spec
  /-- The fast machine without the fallback: where it would give up, the call is an error
  (a diagnostic for tests: which calls does the fast machine run itself?). -/
  | fastOnly
  /-- Both: the reference's result, after checking that the fast machine's (if it does not
  give up) is the same in every part: outcome, memory, steps, heap, output. -/
  | check
  deriving BEq, Inhabited, Repr

def Engine.ofString? : String → Option Engine
  | "fast" => some .fast
  | "spec" => some .spec
  | "fast-only" => some .fastOnly
  | "check" => some .check
  | _ => none

def Engine.name : Engine → String
  | .fast => "fast" | .spec => "spec" | .fastOnly => "fast-only" | .check => "check"

private def sameBytes (a b : ByteArray) : Bool := a.data == b.data

private def sameHeap (a b : Heap) : Bool :=
  a.used == b.used && a.blocks.size == b.blocks.size && a.arenas.size == b.arenas.size &&
  (a.blocks.zip b.blocks).all fun
    | (some x, some y) => sameBytes x y
    | (none, none) => true
    | _ => false

/-- The first part in which two call results differ, if any. -/
def diffResults (a b : CallResult) : Option String :=
  if a.outcome != b.outcome then some s!"outcome {a.outcome} vs {b.outcome}"
  else if !sameBytes a.mem b.mem then some "caller memory"
  else if a.steps != b.steps then some s!"steps {a.steps} vs {b.steps}"
  else if !sameBytes a.final.b b.final.b then some "final flat memory"
  else if !sameHeap a.final.h b.final.h then some "final heap"
  else if !sameBytes a.final.out b.final.out || !sameBytes a.final.err b.final.err then
    some "output"
  else none

/-- `Engine.check`: the reference's result, after comparing the fast machine's with it. -/
def callChecked (cfg : Config) (m : Module) (fn : String) (args : List Val) (mem : ByteArray)
    (heap : Heap) (cells : List Nat) : Except String CallResult := do
  let r ← Interp.callFuncWith cfg m fn args mem heap cells
  match callFuncWith cfg m fn args mem heap cells (strict := true) with
  | .error e =>
    if e.startsWith "InterpFast: the fast interpreter gave up" then pure r
    else throw s!"InterpFast: `{fn}`: the fast interpreter failed ({e}) where the reference \
      returned {r.outcome}"
  | .ok q =>
    match diffResults r q with
    | none => pure r
    | some d => throw s!"InterpFast: `{fn}`: the fast interpreter differs from the reference: {d}"

/-- The low-level call of an engine. -/
def callWith : Engine → CallFn
  | .fast => fun cfg m fn args mem heap cells => callFuncWith cfg m fn args mem heap cells
  | .fastOnly => fun cfg m fn args mem heap cells =>
    callFuncWith cfg m fn args mem heap cells (strict := true)
  | .spec => fun cfg m fn args mem heap cells => Interp.callFuncWith cfg m fn args mem heap cells
  | .check => fun cfg m fn args mem heap cells => callChecked cfg m fn args mem heap cells

/-- `Interp.runFunctionWith` on engine `e`. -/
def runFunctionWith (e : Engine) (cfg : Config) (core : Core.Program) (m : Module) (fn : String)
    (args : List Core.Value) : Except String RunResult :=
  runFunctionVia (callWith e) cfg core m fn args

/-- `Interp.runFunction` on engine `e`. -/
def runFunction (e : Engine) (core : Core.Program) (m : Module) (fn : String)
    (args : List Core.Value) : Except String RunResult :=
  runFunctionWith e { fuel := runFuel } core m fn args

end Clever.Flow.InterpFast
