import Clever.Flow.Interp
import Clever.Flow.Validate
import Clever.Flow.ValidateSem

/-!
# Clever.Flow.ValidateMemSem — total Flow semantics with memory, regions and direct calls

This file extends the total big-step semantics of `Clever/Flow/ValidateSem.lean` to cover:

* **Byte-addressed memory** (`Bytes := Nat → UInt8`): little-endian `loadW`/`storeW` (exact
  match to `Interp.ldRV`/`Interp.stBytes`, including the `w1` byte `≤ 1` check), `fillBytes`,
  and `copyBytes`, with their read-after-write, disjointness and zero-buffer algebraic laws;
* **Separated stack regions, read-only data segments, and world memory**: non-escaping stack
  `alloca`s reside in region address space `[regBase, 2^62)` (one `2^32`-byte slot per region
  id, mirroring `Interp.Heap.blockAddr`), read-only data segments in `[dataBase, regBase)`,
  and caller/heap/escaping memory in `[0, dataBase)`;
* **Direct calls** in two forms:
  1. `exec` parameterized by an arbitrary black-box `CallOracle` (for proving the symbolic
     validator `Validate.checkFunc` sound on functions containing direct calls and lent
     non-escaping regions);
  2. `execMod` resolving `.call .direct` against a `Module` (for proving inlining replay
     `Validate.expandInlined` / `Validate.replay` / `Validate.renameCopy` / `Validate.hoist`
     sound).

Standard axioms only (`proofs/validate_audit.lean`).
-/

namespace Clever.Flow.MemSem

open Clever.Flow

/-! ## Byte memory and little-endian operations -/

/-- A flat byte memory: byte address ↦ byte value. -/
abbrev Bytes := Nat → UInt8

def zeroBytes : Bytes := fun _ => 0

/-- Little-endian read of `k` bytes starting at `off`. -/
def readLE (B : Bytes) (off : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (B off).toNat + 256 * readLE B (off + 1) k

def writeByte (B : Bytes) (off : Nat) (b : UInt8) : Bytes :=
  fun i => if i = off then b else B i

/-- Little-endian write of the low `k` bytes of `v` starting at `off`. -/
def writeLE (B : Bytes) (off v : Nat) : Nat → Bytes
  | 0 => B
  | k + 1 => writeLE (writeByte B off (UInt8.ofNat (v % 256))) (off + 1) (v / 256) k

/-- Fill `n` bytes starting at `off` with `b`. -/
def fillBytes (B : Bytes) (off : Nat) (b : UInt8) (n : Nat) : Bytes :=
  fun i => if off ≤ i ∧ i < off + n then b else B i

/-- Copy `n` bytes from `src` at `soff` into `dst` at `doff`. -/
def copyBytes (dst src : Bytes) (doff soff n : Nat) : Bytes :=
  fun i => if doff ≤ i ∧ i < doff + n then src (soff + (i - doff)) else dst i

/-- Load a value of width `w` at `off` (`none` when `w = .w1` and the byte exceeds 1). -/
def loadW (B : Bytes) (off : Nat) (w : W) : Option Nat :=
  match w with
  | .w1 =>
    let b := (B off).toNat
    if b ≤ 1 then some b else none
  | _ => some (readLE B off w.bytes)

/-- Store the low `w` bits of `v` at `off`. -/
def storeW (B : Bytes) (off : Nat) (w : W) (v : Nat) : Bytes :=
  match w with
  | .w1 => writeByte B off (UInt8.ofNat (v % 2))
  | _ => writeLE B off (v % w.modulus) w.bytes

/-! ### Algebraic laws of byte memory -/

theorem pow_256_eq_modulus (w : W) (hw : w ≠ .w1) : 256 ^ w.bytes = w.modulus := by
  cases w with
  | w1 => exact absurd rfl hw
  | w8 | w16 | w32 | w64 | w128 => decide

theorem readLE_lt (B : Bytes) : ∀ (k off : Nat), readLE B off k < 256 ^ k
  | 0, _ => by simp [readLE]
  | k + 1, off => by
    simp only [readLE]
    have hb : (B off).toNat < 256 := (B off).toNat_lt
    have ih := readLE_lt B k (off + 1)
    rw [Nat.pow_succ']
    omega

theorem loadW_lt {B : Bytes} {off : Nat} {w : W} {v : Nat} (h : loadW B off w = some v) :
    v < w.modulus := by
  cases w with
  | w1 =>
    simp only [loadW] at h
    split at h
    · cases h; simp [W.modulus, W.bits]; omega
    · cases h
  | w8 | w16 | w32 | w64 | w128 =>
    simp only [loadW, Option.some.injEq] at h
    subst h
    rw [← pow_256_eq_modulus _ (by decide)]
    exact readLE_lt B _ off

theorem readLE_zero : ∀ (k off : Nat), readLE zeroBytes off k = 0
  | 0, _ => rfl
  | k + 1, off => by simp [readLE, zeroBytes, readLE_zero k (off + 1)]

theorem loadW_zeroBytes (off : Nat) (w : W) : loadW zeroBytes off w = some 0 := by
  cases w with
  | w1 => simp [loadW, zeroBytes]
  | w8 | w16 | w32 | w64 | w128 => simp [loadW, readLE_zero]

theorem readLE_congr {B1 B2 : Bytes} : ∀ (k off : Nat),
    (∀ i, off ≤ i → i < off + k → B1 i = B2 i) → readLE B1 off k = readLE B2 off k
  | 0, _, _ => rfl
  | k + 1, off, h => by
    simp only [readLE]
    rw [h off (Nat.le_refl _) (by omega)]
    rw [readLE_congr k (off + 1) (fun i h1 h2 => h i (by omega) (by omega))]

theorem loadW_congr {B1 B2 : Bytes} {off : Nat} {w : W}
    (h : ∀ i, off ≤ i → i < off + w.bytes → B1 i = B2 i) : loadW B1 off w = loadW B2 off w := by
  cases w with
  | w1 =>
    simp only [loadW]
    rw [h off (Nat.le_refl _) (by simp [W.bytes])]
  | w8 | w16 | w32 | w64 | w128 =>
    simp only [loadW]
    exact congrArg some (readLE_congr _ off h)

theorem writeLE_outside : ∀ (k : Nat) (B : Bytes) (off v i : Nat),
    (i < off ∨ off + k ≤ i) → writeLE B off v k i = B i
  | 0, _, _, _, _, _ => rfl
  | k + 1, B, off, v, i, h => by
    simp only [writeLE]
    have h1 : i < off + 1 ∨ off + 1 + k ≤ i := by omega
    rw [writeLE_outside k _ (off + 1) (v / 256) i h1]
    simp only [writeByte]
    have hne : i ≠ off := by omega
    simp [hne]

theorem uint8_toNat_ofNat_mod (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]

theorem readLE_writeLE_same : ∀ (k : Nat) (B : Bytes) (off v : Nat),
    readLE (writeLE B off v k) off k = v % 256 ^ k
  | 0, _, _, _ => by simp [readLE, Nat.mod_one]
  | k + 1, B, off, v => by
    simp only [readLE, writeLE]
    have h0 : writeLE (writeByte B off (UInt8.ofNat (v % 256))) (off + 1) (v / 256) k off =
        UInt8.ofNat (v % 256) := by
      rw [writeLE_outside k _ (off + 1) (v / 256) off (Or.inl (by omega))]
      simp [writeByte]
    rw [h0, readLE_writeLE_same k _ (off + 1) (v / 256)]
    have hmod : (UInt8.ofNat (v % 256)).toNat = v % 256 := by
      rw [uint8_toNat_ofNat_mod, Nat.mod_mod]
    rw [hmod, Nat.pow_succ']
    have hdiv : v % (256 * 256 ^ k) = v % 256 + 256 * ((v / 256) % 256 ^ k) := by
      rw [Nat.mod_mul]
    exact hdiv.symm

theorem loadW_storeW_same {B : Bytes} {off : Nat} {w : W} {v : Nat} (hv : v < w.modulus) :
    loadW (storeW B off w v) off w = some v := by
  cases w with
  | w1 =>
    simp only [W.modulus, W.bits] at hv
    simp only [loadW, storeW, writeByte, ↓reduceIte]
    have hm : (UInt8.ofNat (v % 2)).toNat = v := by
      rw [uint8_toNat_ofNat_mod]; omega
    rw [hm]; simp [show v ≤ 1 by omega]
  | w8 | w16 | w32 | w64 | w128 =>
    simp only [loadW, storeW, Option.some.injEq]
    rw [readLE_writeLE_same, pow_256_eq_modulus _ (by decide), Nat.mod_mod, Nat.mod_eq_of_lt hv]

theorem loadW_storeW_w1_w8 {B : Bytes} {off v : Nat} (hv : v < 2) :
    loadW (storeW B off .w1 v) off .w8 = some v := by
  simp only [loadW, storeW, W.bytes, readLE, writeByte, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
  rw [uint8_toNat_ofNat_mod]
  exact congrArg some (by omega)

theorem loadW_storeW_compat {B : Bytes} {off : Nat} {ws wl : W} {v : Nat}
    (hc : Validate.widthCompat ws wl = true) (hv : v < ws.modulus) :
    loadW (storeW B off ws v) off wl = some v := by
  unfold Validate.widthCompat at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with heq | ⟨h1, h2⟩
  · have : ws = wl := by cases ws <;> cases wl <;> first | rfl | exact absurd heq (by decide)
    subst this; exact loadW_storeW_same hv
  · have hws : ws = .w1 := by cases ws <;> first | rfl | exact absurd h1 (by decide)
    have hwl : wl = .w8 := by cases wl <;> first | rfl | exact absurd h2 (by decide)
    subst hws hwl
    exact loadW_storeW_w1_w8 (by simpa [W.modulus, W.bits] using hv)

theorem storeW_outside {B : Bytes} {o' i : Nat} {w' : W} {v : Nat}
    (h : i < o' ∨ o' + w'.bytes ≤ i) : storeW B o' w' v i = B i := by
  cases w' with
  | w1 =>
    simp only [storeW, writeByte]
    have hne : i ≠ o' := by simp [W.bytes] at h; omega
    simp [hne]
  | w8 | w16 | w32 | w64 | w128 =>
    exact writeLE_outside _ B o' _ i h

theorem loadW_storeW_disj {B : Bytes} {o o' v : Nat} {w w' : W}
    (h : o' + w'.bytes ≤ o ∨ o + w.bytes ≤ o') :
    loadW (storeW B o' w' v) o w = loadW B o w :=
  loadW_congr fun i h1 h2 => storeW_outside (by omega)

theorem loadW_fillBytes_disj {B : Bytes} {o o' n : Nat} {b : UInt8} {w : W}
    (h : o' + n ≤ o ∨ o + w.bytes ≤ o') :
    loadW (fillBytes B o' b n) o w = loadW B o w :=
  loadW_congr fun i h1 h2 => by
    simp only [fillBytes]
    have hnot : ¬ (o' ≤ i ∧ i < o' + n) := by omega
    simp [hnot]

theorem loadW_fillBytes_zero {B : Bytes} {o o' n : Nat} {w : W}
    (h1 : o' ≤ o) (h2 : o + w.bytes ≤ o' + n) :
    loadW (fillBytes B o' 0 n) o w = some 0 := by
  rw [← loadW_zeroBytes o w]
  exact loadW_congr fun i hi1 hi2 => by
    simp only [fillBytes, zeroBytes]
    have : o' ≤ i ∧ i < o' + n := by omega
    simp [this]

theorem loadW_copyBytes_disj {dst src : Bytes} {o o' so n : Nat} {w : W}
    (h : o' + n ≤ o ∨ o + w.bytes ≤ o') :
    loadW (copyBytes dst src o' so n) o w = loadW dst o w :=
  loadW_congr fun i h1 h2 => by
    simp only [copyBytes]
    have hnot : ¬ (o' ≤ i ∧ i < o' + n) := by omega
    simp [hnot]

theorem fillBytes_zero_eq {B : Bytes} {size : Nat} (h : ∀ i, size ≤ i → B i = 0) :
    fillBytes B 0 0 size = zeroBytes := by
  funext i
  simp only [fillBytes, zeroBytes]
  by_cases hi : i < size
  · simp [hi]
  · simp [hi]; exact h i (by omega)

theorem storeW_zero_above {B : Bytes} {size o v : Nat} {w : W}
    (h : ∀ i, size ≤ i → B i = 0) (hb : o + w.bytes ≤ size) :
    ∀ i, size ≤ i → storeW B o w v i = 0 := fun i hi => by
  rw [storeW_outside (Or.inr (by omega))]; exact h i hi

theorem fillBytes_zero_above {B : Bytes} {size o n : Nat} {b : UInt8}
    (h : ∀ i, size ≤ i → B i = 0) (hb : o + n ≤ size) :
    ∀ i, size ≤ i → fillBytes B o b n i = 0 := fun i hi => by
  simp only [fillBytes]
  have : ¬ (o ≤ i ∧ i < o + n) := by omega
  simp [this]; exact h i hi

theorem copyBytes_zero_above {dst src : Bytes} {size o so n : Nat}
    (h : ∀ i, size ≤ i → dst i = 0) (hb : o + n ≤ size) :
    ∀ i, size ≤ i → copyBytes dst src o so n i = 0 := fun i hi => by
  simp only [copyBytes]
  have : ¬ (o ≤ i ∧ i < o + n) := by omega
  simp [this]; exact h i hi

/-! ## Address space: world, read-only data, and stack regions -/

/-- World addresses lie strictly below `dataBase`. -/
def dataBase : Nat := 2 ^ 60
/-- Region addresses lie in `[regBase, 2^62)`. -/
def regBase : Nat := 2 ^ 61
/-- Each region and data segment occupies a `2^32`-byte stride (as in `Interp.Heap`). -/
def regStride : Nat := 2 ^ 32

/-- Base address of stack region `g`. -/
def regAddr (g : LocalId) : Nat := regBase + g * regStride

/-- Decode a region address `x ≥ regBase` into `(regionId, offset)`. -/
def regLoc (x : Nat) : LocalId × Nat := ((x - regBase) / regStride, (x - regBase) % regStride)

theorem regAddr_ge (g o : Nat) : regBase ≤ regAddr g + o := by
  unfold regAddr; omega

theorem regAddr_lt (g o : Nat) (hg : g < 2 ^ 28) (ho : o < regStride) :
    regAddr g + o < 2 ^ 64 := by
  unfold regAddr regBase regStride at *; omega

theorem regLoc_regAddr (g o : Nat) (ho : o < regStride) : regLoc (regAddr g + o) = (g, o) := by
  unfold regLoc regAddr
  have hsub : regBase + g * regStride + o - regBase = o + regStride * g := by
    rw [Nat.mul_comm]; omega
  rw [hsub]
  have hpos : 0 < regStride := by decide
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ho, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho]

/-- A read-only data segment environment: maps segment names to distinct base addresses in
`[dataBase, regBase)` and immutable byte contents. -/
structure DataEnv where
  addr  : String → Nat := fun _ => dataBase
  bytes : String → Bytes := fun _ => zeroBytes
  segAt : Nat → Option (String × Nat) := fun _ => none

/-- Well-formedness of a data environment: every segment address decodes back to `(seg, off)`
and lies strictly in `[dataBase, regBase)`. -/
structure DataEnv.Good (D : DataEnv) : Prop where
  inRange : ∀ seg o, o < regStride → dataBase ≤ D.addr seg + o ∧ D.addr seg + o < regBase
  decode  : ∀ seg o, o < regStride → D.segAt (D.addr seg + o) = some (seg, o)

/-- A non-escaping stack region buffer: its declared size (below `regStride`) and bytes
(zero above `size`). -/
structure RegMem where
  size  : Nat
  bytes : Bytes := zeroBytes

def RegMem.WellFormed (r : RegMem) : Prop :=
  r.size < regStride ∧ ∀ i, r.size ≤ i → r.bytes i = 0

theorem RegMem.wf_zero (size : Nat) (hs : size < regStride) :
    RegMem.WellFormed { size, bytes := zeroBytes } :=
  ⟨hs, fun _ _ => rfl⟩

/-! ## Execution state and outcomes -/

structure State where
  env   : Std.TreeMap Nat Nat := {}
  world : Bytes := zeroBytes
  regs  : Std.TreeMap LocalId RegMem := {}

def State.set (σ : State) (x : LocalId) (v : Nat) : State :=
  { σ with env := σ.env.insert x v }

def State.setMany (σ : State) : List LocalId → List Nat → State
  | [], _ => σ
  | _, [] => σ
  | d :: ds, v :: vs => (σ.set d v).setMany ds vs

def State.setReg (σ : State) (g : LocalId) (r : RegMem) : State :=
  { σ with regs := σ.regs.insert g r }

/-- How running a list of instructions ends. -/
inductive Out where
  | next (σ : State)
  | br (l : String) (σ : State)
  | ret (vs : List Nat) (world : Bytes)
  | trap (r : TrapReason) (world : Bytes)
  | err

/-- Observable outcome of a function call: returned values or trap reason, plus final world
memory. -/
inductive Res where
  | ret (vs : List Nat) (world : Bytes)
  | trap (r : TrapReason) (world : Bytes)

def opnd (σ : State) : Operand → Option Nat
  | .imm _ n => some n
  | .local x => σ.env[x]?

/-- Evaluate an address `base + index*scale + offset` modulo `2^64` (matching `Validate.addrT`). -/
def evalAddr (σ : State) (a : Addr) : Option Nat :=
  match opnd σ a.base with
  | none => none
  | some base =>
    match a.index with
    | none => some ((base + a.offset % 2 ^ 64) % 2 ^ 64)
    | some ix =>
      match opnd σ ix with
      | none => none
      | some iv => some ((base + (iv * a.scale) % 2 ^ 64 + a.offset % 2 ^ 64) % 2 ^ 64)

/-- Read `w` at address `x` from regions, read-only data segments, or world memory. -/
def memLoad (D : DataEnv) (σ : State) (x : Nat) (w : W) : Option Nat :=
  if regBase ≤ x then
    let (g, o) := regLoc x
    match σ.regs[g]? with
    | some r => if o + w.bytes ≤ r.size then loadW r.bytes o w else none
    | none => none
  else if dataBase ≤ x then
    match D.segAt x with
    | some (seg, o) => loadW (D.bytes seg) o w
    | none => none
  else
    loadW σ.world x w

/-- Write `w` of `v` at address `x` into a region or world memory (writing data is an error). -/
def memStore (σ : State) (x : Nat) (w : W) (v : Nat) : Option State :=
  if regBase ≤ x then
    let (g, o) := regLoc x
    match σ.regs[g]? with
    | some r =>
      if o + w.bytes ≤ r.size then
        some (σ.setReg g { r with bytes := storeW r.bytes o w v })
      else none
    | none => none
  else if dataBase ≤ x then none
  else some { σ with world := storeW σ.world x w v }

/-- Fill `n` bytes with `byte` at address `x` in a region or world memory. -/
def memSet (σ : State) (x : Nat) (byte : UInt8) (n : Nat) : Option State :=
  if n == 0 then some σ
  else if regBase ≤ x then
    let (g, o) := regLoc x
    match σ.regs[g]? with
    | some r =>
      if o + n ≤ r.size then
        some (σ.setReg g { r with bytes := fillBytes r.bytes o byte n })
      else none
    | none => none
  else if dataBase ≤ x then none
  else some { σ with world := fillBytes σ.world x byte n }

/-- Read the `(bytes, offset)` source of `n` bytes at `x` (for `memcpy`). -/
def memSrc (D : DataEnv) (σ : State) (x n : Nat) : Option (Bytes × Nat) :=
  if regBase ≤ x then
    let (g, o) := regLoc x
    match σ.regs[g]? with
    | some r => if o + n ≤ r.size then some (r.bytes, o) else none
    | none => none
  else if dataBase ≤ x then
    match D.segAt x with
    | some (seg, o) => some (D.bytes seg, o)
    | none => none
  else some (σ.world, x)

/-- Copy `n` bytes from `xs` to `xd`. -/
def memCopy (D : DataEnv) (σ : State) (xd xs n : Nat) : Option State :=
  if n == 0 then some σ
  else
    match memSrc D σ xs n with
    | none => none
    | some (srcB, so) =>
      if regBase ≤ xd then
        let (g, o) := regLoc xd
        match σ.regs[g]? with
        | some r =>
          if o + n ≤ r.size then
            some (σ.setReg g { r with bytes := copyBytes r.bytes srcB o so n })
          else none
        | none => none
      else if dataBase ≤ xd then none
      else some { σ with world := copyBytes σ.world srcB xd so n }

/-! ## Black-box direct call oracle -/

/-- Outcome of a black-box direct call. -/
inductive CallOut where
  | ret (vs : List Nat) (world : Bytes) (updates : List (LocalId × Bytes))
  | trap (r : TrapReason) (world : Bytes)
  | err

/-- Sorted distinct region ids passed in `args` (each address `≥ regBase` that is live). -/
def lentRegions (regs : Std.TreeMap LocalId RegMem) (args : List Nat) : List LocalId :=
  let gs := args.filterMap fun x =>
    if regBase ≤ x then
      let g := (regLoc x).1
      if regs.contains g then some g else none
    else none
  (Validate.dedup gs).toArray.qsort (· < ·) |>.toList

/-- Apply the callee's updates to its writable lent regions. -/
def applyRegUpdates (regs : Std.TreeMap LocalId RegMem) :
    List (LocalId × Bytes) → Std.TreeMap LocalId RegMem
  | [] => regs
  | (g, bs) :: rest =>
    let regs' := match regs[g]? with
      | some r => regs.insert g { r with bytes := bs }
      | none => regs
    applyRegUpdates regs' rest

/-- A black-box direct-call oracle: given callee name, argument values, world memory, and the
contents of the lent regions (in sorted id order), returns results, updated world memory, and
updated bytes for writable lent regions (or a trap / error). -/
abbrev CallOracle :=
  String → List Nat → Bytes → List (LocalId × Bytes) → CallOut

/-- Region policy for `alloca`: which `alloca` locals are treated as non-escaping stack regions
(allocated in `[regBase, 2^62)`), and the world address of any escaping `alloca`. -/
structure AllocPolicy where
  isRegion : LocalId → Bool := fun _ => true
  escAddr  : LocalId → Nat := fun _ => 0

/-- Big-step execution with memory, regions and a black-box direct-call oracle. -/
def exec (D : DataEnv) (O : CallOracle) (P : AllocPolicy) : Nat → List Inst → State → Out
  | 0, _, _ => .err
  | _ + 1, [], σ => .next σ
  | fuel + 1, i :: rest, σ =>
    match i with
    | .bin d op w a b =>
      match opnd σ a, opnd σ b with
      | some x, some y => exec D O P fuel rest (σ.set d (Interp.binNat op w x y))
      | _, _ => .err
    | .not d w a =>
      match opnd σ a with
      | some x => exec D O P fuel rest (σ.set d (Interp.notNat w x))
      | none => .err
    | .zext d _ _ a =>
      match opnd σ a with
      | some x => exec D O P fuel rest (σ.set d x)
      | none => .err
    | .trunc d _ t a =>
      match opnd σ a with
      | some x => exec D O P fuel rest (σ.set d (FlowSem.truncNat t x))
      | none => .err
    | .sext d f t a =>
      match opnd σ a with
      | some x => exec D O P fuel rest (σ.set d (Interp.sextNat f t x))
      | none => .err
    | .select d _ c a b =>
      match opnd σ c, opnd σ a, opnd σ b with
      | some vc, some va, some vb => exec D O P fuel rest (σ.set d (if vc ≠ 0 then va else vb))
      | _, _, _ => .err
    | .mov d a =>
      match opnd σ a with
      | some x => exec D O P fuel rest (σ.set d x)
      | none => .err
    | .alloca d size _ =>
      if P.isRegion d then
        if d < 2 ^ 28 && size < regStride then
          exec D O P fuel rest ((σ.set d (regAddr d)).setReg d { size, bytes := zeroBytes })
        else .err
      else
        exec D O P fuel rest (σ.set d (P.escAddr d))
    | .dataAddr d seg =>
      exec D O P fuel rest (σ.set d (D.addr seg))
    | .addr d a =>
      match evalAddr σ a with
      | some x => exec D O P fuel rest (σ.set d x)
      | none => .err
    | .load d w a =>
      match evalAddr σ a with
      | none => .err
      | some x =>
        match memLoad D σ x w with
        | some v => exec D O P fuel rest (σ.set d v)
        | none => .err
    | .store w a v =>
      match evalAddr σ a, opnd σ v with
      | some x, some val =>
        match memStore σ x w val with
        | some σ' => exec D O P fuel rest σ'
        | none => .err
      | _, _ => .err
    | .memset a byte n =>
      match evalAddr σ a with
      | some x =>
        match memSet σ x (UInt8.ofNat byte) n with
        | some σ' => exec D O P fuel rest σ'
        | none => .err
      | none => .err
    | .memcpy d src n =>
      match evalAddr σ d, evalAddr σ src with
      | some xd, some xs =>
        match memCopy D σ xd xs n with
        | some σ' => exec D O P fuel rest σ'
        | none => .err
      | _, _ => .err
    | .call .direct ds callee args =>
      match args.mapM (opnd σ) with
      | none => .err
      | some vs =>
        let gs := lentRegions σ.regs vs
        let lent := gs.map fun g => (g, (σ.regs[g]?.map (·.bytes)).getD zeroBytes)
        match O callee vs σ.world lent with
        | .ret rvs w' ups =>
          if rvs.length == ds.length then
            let σ' : State := { σ with world := w', regs := applyRegUpdates σ.regs ups }
            exec D O P fuel rest (σ'.setMany ds rvs)
          else .err
        | .trap r w' => .trap r w'
        | .err => .err
    | .assume c _ =>
      match opnd σ c with
      | some v => if v ≠ 0 then exec D O P fuel rest σ else .err
      | none => .err
    | .ite c t e =>
      match opnd σ c with
      | some v =>
        match exec D O P fuel (if v ≠ 0 then t else e) σ with
        | .next σ' => exec D O P fuel rest σ'
        | o => o
      | none => .err
    | .switch c _ as d =>
      match opnd σ c with
      | some v =>
        match exec D O P fuel (Inst.pick v as d) σ with
        | .next σ' => exec D O P fuel rest σ'
        | o => o
      | none => .err
    | .block l body =>
      match exec D O P fuel body σ with
      | .next σ' => exec D O P fuel rest σ'
      | .br l' σ' => if l' = l then exec D O P fuel rest σ' else .br l' σ'
      | o => o
    | .loop l body =>
      match exec D O P fuel body σ with
      | .next σ' => exec D O P fuel rest σ'
      | .br l' σ' => if l' = l then exec D O P fuel (i :: rest) σ' else .br l' σ'
      | o => o
    | .br l => .br l σ
    | .brIf c l =>
      match opnd σ c with
      | some v => if v ≠ 0 then .br l σ else exec D O P fuel rest σ
      | none => .err
    | .ret vs =>
      match vs.mapM (opnd σ) with
      | some xs => .ret xs σ.world
      | none => .err
    | .trap r _ => .trap r σ.world
    | _ => .err

/-- Run `f` with `args` and initial `world0`. -/
def run (D : DataEnv) (O : CallOracle) (P : AllocPolicy) (fuel : Nat) (f : Func)
    (args : List Nat) (world0 : Bytes) : Option Res :=
  if !FlowSem.argsOk f args then none else
  let σ : State := {
    env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}
    world := world0
  }
  match exec D O P fuel f.body σ with
  | .ret vs w => some (.ret vs w)
  | .trap r w => some (.trap r w)
  | .next σ' => if f.results.isEmpty then some (.ret [] σ'.world) else none
  | _ => none

/-- `g` refines `f` with memory, regions and direct calls: on every typed argument list and
initial world memory, if `f` returns `(vs, w)` or traps `(r, w)`, `g` does the same with the
exact same final world memory `w`. -/
def Refines (D : DataEnv) (O : CallOracle) (Pf Pg : AllocPolicy) (f g : Func) : Prop :=
  ∀ (args : List Nat) (world0 : Bytes) (fuel : Nat) (r : Res),
    run D O Pf fuel f args world0 = some r →
    ∃ fuel', run D O Pg fuel' g args world0 = some r

/-! ## Typing rules extended to memory and direct calls -/

/-- Well-typedness of an address operand: base is `.ptr`, optional index is a `bv w` (`w ≤ 64`). -/
def AddrTy (tm : Std.HashMap LocalId VTy) (a : Addr) : Prop :=
  FlowSem.OpTy tm a.base .ptr ∧
  (∀ ix, a.index = some ix → ∃ w : W, w.bits ≤ 64 ∧ FlowSem.OpTy tm ix (.bv w)) ∧
  a.scale < 2 ^ 64

/-- Typing of instructions for memory, regions, direct calls and structured control. -/
def InstTy (sigs : String → Option (List VTy × List VTy)) (tm : Std.HashMap LocalId VTy)
    (results : List VTy) : Inst → Prop
  | .bin d op w a b => FlowSem.OpTy tm a (.bv w) ∧ FlowSem.OpTy tm b (.bv w) ∧
      (if op.isComparison then ∃ v, tm.get? d = some (.bv v) else tm.get? d = some (.bv w))
  | .not d w a => FlowSem.OpTy tm a (.bv w) ∧ tm.get? d = some (.bv w)
  | .zext d f t a => FlowSem.OpTy tm a (.bv f) ∧ tm.get? d = some (.bv t) ∧ f.bits ≤ t.bits
  | .trunc d f t a => FlowSem.OpTy tm a (.bv f) ∧ tm.get? d = some (.bv t)
  | .sext d f t a => FlowSem.OpTy tm a (.bv f) ∧ tm.get? d = some (.bv t)
  | .select d ty c a b => (∃ v, FlowSem.OpTy tm c (.bv v)) ∧ FlowSem.OpTy tm a ty ∧
      FlowSem.OpTy tm b ty ∧ tm.get? d = some ty
  | .mov d a => ∃ t, FlowSem.OpTy tm a t ∧ tm.get? d = some t
  | .alloca d _ _ => tm.get? d = some .ptr
  | .dataAddr d _ => tm.get? d = some .ptr
  | .addr d a => AddrTy tm a ∧ tm.get? d = some .ptr
  | .load d w a => AddrTy tm a ∧
      (tm.get? d = some .ptr ∧ w = .w64 ∨ ∃ v, tm.get? d = some (.bv v) ∧ w.bits ≤ v.bits)
  | .store w a v => AddrTy tm a ∧
      (FlowSem.OpTy tm v .ptr ∧ w = .w64 ∨ ∃ u, FlowSem.OpTy tm v (.bv u) ∧ w.bits ≤ u.bits)
  | .memset a b _ => AddrTy tm a ∧ b < 256
  | .memcpy d src _ => AddrTy tm d ∧ AddrTy tm src
  | .call .direct ds callee args =>
      ∃ pts rts, sigs callee = some (pts, rts) ∧
        args.length = pts.length ∧ (∀ p ∈ args.zip pts, FlowSem.OpTy tm p.1 p.2) ∧
        ds.length = rts.length ∧ (∀ p ∈ ds.zip rts, tm.get? p.1 = some p.2)
  | .ret vs => vs.length = results.length ∧ ∀ p ∈ vs.zip results, FlowSem.OpTy tm p.1 p.2
  | .ite c _ _ => ∃ v, FlowSem.OpTy tm c (.bv v)
  | .switch c w _ _ => FlowSem.OpTy tm c (.bv w)
  | .brIf c _ => ∃ v, FlowSem.OpTy tm c (.bv v)
  | .assume c _ => ∃ v, FlowSem.OpTy tm c (.bv v)
  | _ => True

mutual
def AllTy (sigs : String → Option (List VTy × List VTy)) (tm : Std.HashMap LocalId VTy)
    (results : List VTy) : List Inst → Prop
  | [] => True
  | i :: rest => InstTy sigs tm results i ∧ AllTy sigs tm results rest ∧
      match i with
      | .block _ b | .loop _ b => AllTy sigs tm results b
      | .ite _ t e => AllTy sigs tm results t ∧ AllTy sigs tm results e
      | .switch _ _ as d => AllTyArms sigs tm results as ∧ AllTy sigs tm results d
      | _ => True

def AllTyArms (sigs : String → Option (List VTy × List VTy)) (tm : Std.HashMap LocalId VTy)
    (results : List VTy) : List (List Nat × List Inst) → Prop
  | [] => True
  | (_, b) :: rest => AllTy sigs tm results b ∧ AllTyArms sigs tm results rest
end

def WellTyped (sigs : String → Option (List VTy × List VTy)) (f : Func) : Prop :=
  AllTy sigs (FlowSem.tyMap f) f.results f.body

/-! ## Fuel monotonicity and reachability for `MemSem.exec` -/

theorem exec_mono (D : DataEnv) (O : CallOracle) (P : AllocPolicy) :
    ∀ (n m : Nat) (xs : List Inst) (σ : State), exec D O P n xs σ ≠ .err →
    exec D O P (n + m) xs σ = exec D O P n xs σ := by
  intro n
  induction n with
  | zero => intro m xs σ h; simp [exec] at h
  | succ n ih =>
    intro m xs σ h
    rw [show n + 1 + m = (n + m) + 1 by omega]
    cases xs with
    | nil => rfl
    | cons i rest =>
      cases i with
      | bin d op w a b =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> cases hb : opnd σ b <;> simp only [ha, hb] at h ⊢ <;>
          first | exact absurd rfl h | exact ih m _ _ h
      | not d w a | zext d _ _ a | trunc d _ _ a | sext d _ _ a | mov d a =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> simp only [ha] at h ⊢ <;>
          first | exact absurd rfl h | exact ih m _ _ h
      | select d ty c a b =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c <;> cases ha : opnd σ a <;> cases hb : opnd σ b <;>
          simp only [hc, ha, hb] at h ⊢ <;> first | exact absurd rfl h | exact ih m _ _ h
      | alloca d sz al =>
        simp only [exec] at h ⊢
        by_cases hr : P.isRegion d = true
        · simp only [hr, ↓reduceIte] at h ⊢
          split at h
          · next hc => simp only [hc, ↓reduceIte]; exact ih m _ _ h
          · exact absurd rfl h
        · simp only [hr] at h ⊢
          exact ih m _ _ h
      | dataAddr d seg => exact ih m _ _ h
      | addr d a =>
        simp only [exec] at h ⊢
        cases ha : evalAddr σ a <;> simp only [ha] at h ⊢ <;>
          first | exact absurd rfl h | exact ih m _ _ h
      | load d w a =>
        simp only [exec] at h ⊢
        cases ha : evalAddr σ a with
        | none => simp [ha] at h
        | some x =>
          simp only [ha] at h ⊢
          cases hl : memLoad D σ x w <;> simp only [hl] at h ⊢ <;>
            first | exact absurd rfl h | exact ih m _ _ h
      | store w a v =>
        simp only [exec] at h ⊢
        cases ha : evalAddr σ a <;> cases hv : opnd σ v <;> simp only [ha, hv] at h ⊢ <;>
          try exact absurd rfl h
        rename_i x val
        cases hs : memStore σ x w val <;> simp only [hs] at h ⊢ <;>
          first | exact absurd rfl h | exact ih m _ _ h
      | memset a byte cnt =>
        simp only [exec] at h ⊢
        cases ha : evalAddr σ a with
        | none => simp [ha] at h
        | some x =>
          simp only [ha] at h ⊢
          cases hs : memSet σ x (UInt8.ofNat byte) cnt <;> simp only [hs] at h ⊢ <;>
            first | exact absurd rfl h | exact ih m _ _ h
      | memcpy d src cnt =>
        simp only [exec] at h ⊢
        cases hd : evalAddr σ d <;> cases hs : evalAddr σ src <;> simp only [hd, hs] at h ⊢ <;>
          try exact absurd rfl h
        rename_i xd xs'
        cases hc : memCopy D σ xd xs' cnt <;> simp only [hc] at h ⊢ <;>
          first | exact absurd rfl h | exact ih m _ _ h
      | call k ds callee args =>
        cases k with
        | extern => simp [exec] at h
        | direct =>
          simp only [exec] at h ⊢
          cases ha : args.mapM (opnd σ) with
          | none => simp [ha] at h
          | some vs =>
            simp only [ha] at h ⊢
            cases ho : O callee vs σ.world
                ((lentRegions σ.regs vs).map fun g => (g, (σ.regs[g]?.map (·.bytes)).getD zeroBytes)) with
            | ret rvs w' ups =>
              simp only [ho] at h ⊢
              split at h
              · next hl => simp only [hl, ↓reduceIte]; exact ih m _ _ h
              · exact absurd rfl h
            | trap r w' => rfl
            | err => simp [ho] at h
      | assume c org =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          split
          · next hv => simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h; exact ih m _ _ h
          · rfl
      | ite c t e =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          have hb : exec D O P n (if v ≠ 0 then t else e) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [ih m _ _ hb]
          cases hx : exec D O P n (if v ≠ 0 then t else e) σ with
          | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
          | _ => rfl
      | switch c w as d =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          have hb : exec D O P n (Inst.pick v as d) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [ih m _ _ hb]
          cases hx : exec D O P n (Inst.pick v as d) σ with
          | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
          | _ => rfl
      | block l body =>
        simp only [exec] at h ⊢
        have hb : exec D O P n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [ih m _ _ hb]
        cases hx : exec D O P n body σ with
        | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          split
          · next hl => simp only [hl, ↓reduceIte] at h; exact ih m _ _ h
          · rfl
        | _ => rfl
      | loop l body =>
        simp only [exec] at h ⊢
        have hb : exec D O P n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [ih m _ _ hb]
        cases hx : exec D O P n body σ with
        | next σ' => simp only [hx] at h ⊢; exact ih m _ _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          split
          · next hl => simp only [hl, ↓reduceIte] at h; exact ih m _ _ h
          · rfl
        | _ => rfl
      | brIf c l =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          split
          · rfl
          · next hv => simp only [hv, ↓reduceIte] at h; exact ih m _ _ h
      | ret vs => simp only [exec]
      | trap r k => simp only [exec]
      | br l => simp only [exec]
      | _ => simp [exec] at h

/-- `xs` run from `σ` reaches `o` (with enough fuel; never `err`). -/
def Reach (D : DataEnv) (O : CallOracle) (P : AllocPolicy) (xs : List Inst) (σ : State)
    (o : Out) : Prop :=
  ∃ n, exec D O P n xs σ = o ∧ o ≠ .err

theorem exec_det {D O P n m xs σ o o'} (h : exec D O P n xs σ = o) (ho : o ≠ .err)
    (h' : exec D O P m xs σ = o') (ho' : o' ≠ .err) : o = o' := by
  have e1 := exec_mono D O P n m xs σ (by rw [h]; exact ho)
  have e2 := exec_mono D O P m n xs σ (by rw [h']; exact ho')
  rw [Nat.add_comm] at e2
  rw [← h, ← h', ← e1, e2]

theorem Reach.det {D O P xs σ o o'} (h : Reach D O P xs σ o) (h' : Reach D O P xs σ o') :
    o = o' := by
  obtain ⟨n, hn, ho⟩ := h; obtain ⟨m, hm, ho'⟩ := h'; exact exec_det hn ho hm ho'

def Stops : Out → Prop
  | .next _ | .err => False
  | _ => True

def thenK (D : DataEnv) (O : CallOracle) (P : AllocPolicy) (n : Nat) (ys : List Inst) : Out → Out
  | .next σ' => exec D O P n ys σ'
  | o => o

theorem then_succ (D O P n ys r) (h : thenK D O P n ys r ≠ .err) :
    thenK D O P n ys r = thenK D O P (n + 1) ys r := by
  cases r with
  | next σ' => exact (exec_mono D O P n 1 ys σ' h).symm
  | _ => rfl

theorem exec_append_le (D : DataEnv) (O : CallOracle) (P : AllocPolicy) :
    ∀ (n : Nat) (xs ys : List Inst) (σ : State),
    exec D O P n (xs ++ ys) σ ≠ .err →
    exec D O P n (xs ++ ys) σ = thenK D O P n ys (exec D O P n xs σ) := by
  intro n
  induction n with
  | zero => intro xs ys σ h; simp [exec] at h
  | succ n ih =>
    intro xs ys σ h
    cases xs with
    | nil => simp [exec, thenK]
    | cons i xs =>
      have rest : ∀ σ', exec D O P n (xs ++ ys) σ' ≠ .err →
          exec D O P n (xs ++ ys) σ' = thenK D O P (n + 1) ys (exec D O P n xs σ') := by
        intro σ' h'
        have e := ih xs ys σ' h'
        rw [e]; exact then_succ D O P n ys _ (by rw [← e]; exact h')
      simp only [List.cons_append] at h ⊢
      cases i with
      | bin d op w a b =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> cases hb : opnd σ b <;> simp only [ha, hb] at h ⊢ <;>
          first | rfl | exact rest _ h
      | not d w a | zext d _ _ a | trunc d _ _ a | sext d _ _ a | mov d a =>
        simp only [exec] at h ⊢
        cases ha : opnd σ a <;> simp only [ha] at h ⊢ <;> first | rfl | exact rest _ h
      | select d ty c a b =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c <;> cases ha : opnd σ a <;> cases hb : opnd σ b <;>
          simp only [hc, ha, hb] at h ⊢ <;> first | rfl | exact rest _ h
      | alloca d sz al =>
        simp only [exec] at h ⊢
        by_cases hr : P.isRegion d = true
        · simp only [hr, ↓reduceIte] at h ⊢
          split at h
          · next hc => simp only [hc, ↓reduceIte]; exact rest _ h
          · exact absurd rfl h
        · simp only [hr] at h ⊢
          exact rest _ h
      | dataAddr d seg => exact rest _ h
      | addr d a =>
        simp only [exec] at h ⊢
        cases ha : evalAddr σ a <;> simp only [ha] at h ⊢ <;> first | rfl | exact rest _ h
      | load d w a =>
        simp only [exec] at h ⊢
        cases ha : evalAddr σ a with
        | none => rfl
        | some x =>
          simp only [ha] at h ⊢
          cases hl : memLoad D σ x w <;> simp only [hl] at h ⊢ <;> first | rfl | exact rest _ h
      | store w a v =>
        simp only [exec] at h ⊢
        cases ha : evalAddr σ a <;> cases hv : opnd σ v <;> simp only [ha, hv] at h ⊢ <;> try rfl
        rename_i x val
        cases hs : memStore σ x w val <;> simp only [hs] at h ⊢ <;> first | rfl | exact rest _ h
      | memset a byte cnt =>
        simp only [exec] at h ⊢
        cases ha : evalAddr σ a with
        | none => rfl
        | some x =>
          simp only [ha] at h ⊢
          cases hs : memSet σ x (UInt8.ofNat byte) cnt <;> simp only [hs] at h ⊢ <;>
            first | rfl | exact rest _ h
      | memcpy d src cnt =>
        simp only [exec] at h ⊢
        cases hd : evalAddr σ d <;> cases hs : evalAddr σ src <;> simp only [hd, hs] at h ⊢ <;> try rfl
        rename_i xd xs'
        cases hc : memCopy D σ xd xs' cnt <;> simp only [hc] at h ⊢ <;> first | rfl | exact rest _ h
      | call k ds callee args =>
        cases k with
        | extern => simp [exec] at h
        | direct =>
          simp only [exec] at h ⊢
          cases ha : args.mapM (opnd σ) with
          | none => rfl
          | some vs =>
            simp only [ha] at h ⊢
            cases ho : O callee vs σ.world
                ((lentRegions σ.regs vs).map fun g => (g, (σ.regs[g]?.map (·.bytes)).getD zeroBytes)) with
            | ret rvs w' ups =>
              simp only [ho] at h ⊢
              split
              · next hl => simp only [hl, ↓reduceIte] at h; exact rest _ h
              · rfl
            | trap r w' => simp [thenK]
            | err => simp [ho] at h
      | assume c org =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h ⊢; exact rest _ h
          · simp only [hv, ↓reduceIte]; rfl
      | ite c t e =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          cases hx : exec D O P n (if v ≠ 0 then t else e) σ <;> simp only [hx] at h ⊢ <;>
            first | rfl | exact rest _ h
      | switch c w as d =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          cases hx : exec D O P n (Inst.pick v as d) σ <;> simp only [hx] at h ⊢ <;>
            first | rfl | exact rest _ h
      | block l body =>
        simp only [exec] at h ⊢
        cases hx : exec D O P n body σ with
        | next σ' => simp only [hx] at h ⊢; exact rest _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h ⊢; exact rest _ h
          · simp only [hl, ↓reduceIte]; rfl
        | _ => rfl
      | loop l body =>
        simp only [exec] at h ⊢
        cases hx : exec D O P n body σ with
        | next σ' => simp only [hx] at h ⊢; exact rest _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h ⊢
            have := ih (Inst.loop l body :: xs) ys σ' (by simpa using h)
            simp only [List.cons_append] at this
            rw [this]; exact then_succ D O P n ys _ (by rw [← this]; exact h)
          · simp only [hl, ↓reduceIte]; rfl
        | _ => rfl
      | brIf c l =>
        simp only [exec] at h ⊢
        cases hc : opnd σ c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
          · simp only [hv, ↓reduceIte] at h ⊢; exact rest _ h
      | ret vs => simp only [exec]; cases vs.mapM (opnd σ) <;> rfl
      | trap r k => rfl
      | br l => rfl
      | _ => simp [exec] at h

theorem exec_append_ge (D : DataEnv) (O : CallOracle) (P : AllocPolicy) :
    ∀ (n m : Nat) (xs ys : List Inst) (σ : State) (o : Out),
    exec D O P n xs σ ≠ .err → thenK D O P m ys (exec D O P n xs σ) = o → o ≠ .err →
    exec D O P (n + m) (xs ++ ys) σ = o := by
  intro n
  induction n with
  | zero => intro m xs ys σ o h; simp [exec] at h
  | succ n ih =>
    intro m xs ys σ o h hk ho
    rw [show n + 1 + m = (n + m) + 1 by omega]
    cases xs with
    | nil =>
      simp only [exec, thenK] at hk; subst hk
      simp only [List.nil_append]
      rw [show n + m + 1 = m + (n + 1) by omega]
      exact exec_mono D O P m (n + 1) ys σ ho
    | cons i xs =>
      have go : ∀ σ', exec D O P n xs σ' ≠ .err → thenK D O P m ys (exec D O P n xs σ') = o →
          exec D O P (n + m) (xs ++ ys) σ' = o := fun σ' h1 h2 => ih m xs ys σ' o h1 h2 ho
      simp only [List.cons_append]
      cases i with
      | bin d op w a b =>
        simp only [exec] at h hk ⊢
        cases ha : opnd σ a <;> cases hb : opnd σ b <;> simp only [ha, hb] at h hk ⊢ <;>
          first | exact absurd rfl h | exact go _ h hk
      | not d w a | zext d _ _ a | trunc d _ _ a | sext d _ _ a | mov d a =>
        simp only [exec] at h hk ⊢
        cases ha : opnd σ a <;> simp only [ha] at h hk ⊢ <;>
          first | exact absurd rfl h | exact go _ h hk
      | select d ty c a b =>
        simp only [exec] at h hk ⊢
        cases hc : opnd σ c <;> cases ha : opnd σ a <;> cases hb : opnd σ b <;>
          simp only [hc, ha, hb] at h hk ⊢ <;> first | exact absurd rfl h | exact go _ h hk
      | alloca d sz al =>
        simp only [exec] at h hk ⊢
        by_cases hr : P.isRegion d = true
        · simp only [hr, ↓reduceIte] at h hk ⊢
          split at h
          · next hc => simp only [hc, ↓reduceIte] at hk ⊢; exact go _ h hk
          · exact absurd rfl h
        · simp only [hr] at h hk ⊢
          exact go _ h hk
      | dataAddr d seg => exact go _ h hk
      | addr d a =>
        simp only [exec] at h hk ⊢
        cases ha : evalAddr σ a <;> simp only [ha] at h hk ⊢ <;>
          first | exact absurd rfl h | exact go _ h hk
      | load d w a =>
        simp only [exec] at h hk ⊢
        cases ha : evalAddr σ a with
        | none => simp [ha] at h
        | some x =>
          simp only [ha] at h hk ⊢
          cases hl : memLoad D σ x w <;> simp only [hl] at h hk ⊢ <;>
            first | exact absurd rfl h | exact go _ h hk
      | store w a v =>
        simp only [exec] at h hk ⊢
        cases ha : evalAddr σ a <;> cases hv : opnd σ v <;> simp only [ha, hv] at h hk ⊢ <;>
          try exact absurd rfl h
        rename_i x val
        cases hs : memStore σ x w val <;> simp only [hs] at h hk ⊢ <;>
          first | exact absurd rfl h | exact go _ h hk
      | memset a byte cnt =>
        simp only [exec] at h hk ⊢
        cases ha : evalAddr σ a with
        | none => simp [ha] at h
        | some x =>
          simp only [ha] at h hk ⊢
          cases hs : memSet σ x (UInt8.ofNat byte) cnt <;> simp only [hs] at h hk ⊢ <;>
            first | exact absurd rfl h | exact go _ h hk
      | memcpy d src cnt =>
        simp only [exec] at h hk ⊢
        cases hd : evalAddr σ d <;> cases hs : evalAddr σ src <;> simp only [hd, hs] at h hk ⊢ <;>
          try exact absurd rfl h
        rename_i xd xs'
        cases hc : memCopy D σ xd xs' cnt <;> simp only [hc] at h hk ⊢ <;>
          first | exact absurd rfl h | exact go _ h hk
      | call k ds callee args =>
        cases k with
        | extern => simp [exec] at h
        | direct =>
          simp only [exec] at h hk ⊢
          cases ha : args.mapM (opnd σ) with
          | none => simp [ha] at h
          | some vs =>
            simp only [ha] at h hk ⊢
            cases ho' : O callee vs σ.world
                ((lentRegions σ.regs vs).map fun g => (g, (σ.regs[g]?.map (·.bytes)).getD zeroBytes)) with
            | ret rvs w' ups =>
              simp only [ho'] at h hk ⊢
              split at h
              · next hl => simp only [hl, ↓reduceIte] at hk ⊢; exact go _ h hk
              · exact absurd rfl h
            | trap r w' => simp only [ho', thenK] at hk ⊢; exact hk
            | err => simp [ho'] at h
      | assume c org =>
        simp only [exec] at h hk ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h hk ⊢; exact go _ h hk
          · simp only [hv, ↓reduceIte] at h; exact absurd rfl h
      | ite c t e =>
        simp only [exec] at h hk ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          have ha : exec D O P n (if v ≠ 0 then t else e) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [exec_mono D O P n m _ σ ha]
          cases hx : exec D O P n (if v ≠ 0 then t else e) σ <;> simp only [hx] at h hk ⊢
          case next σ' => exact go _ h hk
          all_goals (simp only [thenK] at hk; exact hk)
      | switch c w as d =>
        simp only [exec] at h hk ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          have ha : exec D O P n (Inst.pick v as d) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [exec_mono D O P n m _ σ ha]
          cases hx : exec D O P n (Inst.pick v as d) σ <;> simp only [hx] at h hk ⊢
          case next σ' => exact go _ h hk
          all_goals (simp only [thenK] at hk; exact hk)
      | block l body =>
        simp only [exec] at h hk ⊢
        have hb : exec D O P n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [exec_mono D O P n m _ σ hb]
        cases hx : exec D O P n body σ <;> simp only [hx] at h hk ⊢
        case next σ' => exact go _ h hk
        case br l' σ' =>
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h hk ⊢; exact go _ h hk
          · simp only [hl, ↓reduceIte, thenK] at hk ⊢; exact hk
        all_goals (simp only [thenK] at hk; exact hk)
      | loop l body =>
        simp only [exec] at h hk ⊢
        have hb : exec D O P n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [exec_mono D O P n m _ σ hb]
        cases hx : exec D O P n body σ <;> simp only [hx] at h hk ⊢
        case next σ' => exact go _ h hk
        case br l' σ' =>
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h hk ⊢
            have := ih m (Inst.loop l body :: xs) ys σ' o h hk ho
            simpa using this
          · simp only [hl, ↓reduceIte, thenK] at hk ⊢; exact hk
        all_goals (simp only [thenK] at hk; exact hk)
      | brIf c l =>
        simp only [exec] at h hk ⊢
        cases hc : opnd σ c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte, thenK] at hk ⊢; exact hk
          · simp only [hv, ↓reduceIte] at h hk ⊢; exact go _ h hk
      | ret vs =>
        simp only [exec] at h hk ⊢
        cases hv : vs.mapM (opnd σ) <;> simp only [hv, thenK] at h hk ⊢
        · exact absurd rfl h
        · exact hk
      | trap r k => simp only [exec, thenK] at hk ⊢; exact hk
      | br l => simp only [exec, thenK] at hk ⊢; exact hk
      | _ => simp [exec] at h

theorem reach_ite {D O P c t e rest σ v o} (hc : opnd σ c = some v) :
    Reach D O P (Inst.ite c t e :: rest) σ o ↔
      Reach D O P ((if v ≠ 0 then t else e) ++ rest) σ o := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [exec] at hN; exact absurd hN.symm ho
    | succ N =>
      simp only [exec, hc] at hN
      have harm : exec D O P N (if v ≠ 0 then t else e) σ ≠ .err := by
        intro he; rw [he] at hN; exact ho hN.symm
      refine ⟨N + N, exec_append_ge D O P N N _ rest σ o harm ?_ ho, ho⟩
      cases hx : exec D O P N (if v ≠ 0 then t else e) σ <;> rw [hx] at hN <;> exact hN
  · rintro ⟨N, hN, ho⟩
    refine ⟨N + 1, ?_, ho⟩
    simp only [exec, hc]
    have he := exec_append_le D O P N (if v ≠ 0 then t else e) rest σ (by rw [hN]; exact ho)
    rw [hN] at he
    cases hx : exec D O P N (if v ≠ 0 then t else e) σ <;> rw [hx] at he <;> exact he.symm

theorem reach_append {D O P xs ys σ o} :
    Reach D O P (xs ++ ys) σ o ↔ ∃ r, Reach D O P xs σ r ∧
      ((∃ σ', r = .next σ' ∧ Reach D O P ys σ' o) ∨ (Stops r ∧ r = o)) := by
  constructor
  · rintro ⟨N, hN, ho⟩
    have e := exec_append_le D O P N xs ys σ (by rw [hN]; exact ho)
    rw [hN] at e
    cases hx : exec D O P N xs σ with
    | next σ' => rw [hx] at e; exact ⟨_, ⟨N, hx, by simp⟩, Or.inl ⟨σ', rfl, N, e.symm, ho⟩⟩
    | err => rw [hx] at e; exact absurd e ho
    | br l σ' => rw [hx] at e; exact ⟨_, ⟨N, hx, by simp⟩, Or.inr ⟨trivial, e.symm⟩⟩
    | ret vs w => rw [hx] at e; exact ⟨_, ⟨N, hx, by simp⟩, Or.inr ⟨trivial, e.symm⟩⟩
    | trap r w => rw [hx] at e; exact ⟨_, ⟨N, hx, by simp⟩, Or.inr ⟨trivial, e.symm⟩⟩
  · rintro ⟨r, ⟨N, hN, hr⟩, ⟨σ', rfl, M, hM, ho⟩ | ⟨hs, rfl⟩⟩
    · refine ⟨N + M, exec_append_ge D O P N M xs ys σ o (by rw [hN]; exact hr) ?_ ho, ho⟩
      rw [hN]; exact hM
    · refine ⟨N + 0, exec_append_ge D O P N 0 xs ys σ r (by rw [hN]; exact hr) ?_ hr, hr⟩
      rw [hN]; cases r <;> simp_all [Stops, thenK]

theorem reach_block {D O P l body rest σ o} :
    Reach D O P (Inst.block l body :: rest) σ o ↔ ∃ r, Reach D O P body σ r ∧
      ((∃ σ', (r = .next σ' ∨ r = .br l σ') ∧ Reach D O P rest σ' o) ∨
        (Stops r ∧ (∀ σ', r ≠ .br l σ') ∧ r = o)) := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [exec] at hN; exact absurd hN.symm ho
    | succ N =>
      simp only [exec] at hN
      cases hb : exec D O P N body σ with
      | next σ' => rw [hb] at hN; exact ⟨_, ⟨N, hb, by simp⟩, Or.inl ⟨σ', Or.inl rfl, N, hN, ho⟩⟩
      | br l' σ' =>
        rw [hb] at hN
        by_cases hl : l' = l
        · subst hl; simp only [↓reduceIte] at hN
          exact ⟨_, ⟨N, hb, by simp⟩, Or.inl ⟨σ', Or.inr rfl, N, hN, ho⟩⟩
        · simp only [hl, ↓reduceIte] at hN
          exact ⟨_, ⟨N, hb, by simp⟩, Or.inr ⟨trivial, fun σ'' h => hl (by cases h; rfl), hN⟩⟩
      | ret vs w => rw [hb] at hN; exact ⟨_, ⟨N, hb, by simp⟩, Or.inr ⟨trivial, fun _ h => (by cases h), hN⟩⟩
      | trap r w => rw [hb] at hN; exact ⟨_, ⟨N, hb, by simp⟩, Or.inr ⟨trivial, fun _ h => (by cases h), hN⟩⟩
      | err => rw [hb] at hN; exact absurd hN.symm ho
  · rintro ⟨r, ⟨N, hN, hr⟩, ⟨σ', hσ, M, hM, ho⟩ | ⟨hs, hnb, rfl⟩⟩
    · refine ⟨N + M + 1, ?_, ho⟩
      simp only [exec]
      rw [exec_mono D O P N M body σ (by rw [hN]; exact hr), hN]
      rcases hσ with rfl | rfl
      · simp only; rw [Nat.add_comm]; exact (exec_mono D O P M N rest σ' (by rw [hM]; exact ho)).trans hM
      · simp only [↓reduceIte]; rw [Nat.add_comm]; exact (exec_mono D O P M N rest σ' (by rw [hM]; exact ho)).trans hM
    · refine ⟨N + 1, ?_, hr⟩
      simp only [exec]; rw [hN]
      cases r with
      | next _ => exact absurd hs id
      | err => exact absurd hs id
      | br l' σ' =>
        have : l' ≠ l := fun he => hnb σ' (by rw [he])
        simp only [this, ↓reduceIte]
      | ret _ _ => rfl
      | trap _ _ => rfl

theorem reach_br {D O P l rest σ o} :
    Reach D O P (Inst.br l :: rest) σ o ↔ o = .br l σ := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [exec] at hN; exact absurd hN.symm ho
    | succ N => simp only [exec] at hN; exact hN.symm
  · rintro rfl; exact ⟨1, rfl, by simp⟩

theorem reach_brIf {D O P c l rest σ v o} (hc : opnd σ c = some v) :
    Reach D O P (Inst.brIf c l :: rest) σ o ↔
      (v ≠ 0 ∧ o = .br l σ) ∨ (v = 0 ∧ Reach D O P rest σ o) := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [exec] at hN; exact absurd hN.symm ho
    | succ N =>
      simp only [exec, hc] at hN
      by_cases hv : v ≠ 0
      · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at hN; exact Or.inl ⟨hv, hN.symm⟩
      · simp only [hv, ↓reduceIte] at hN; exact Or.inr ⟨by simpa using hv, N, hN, ho⟩
  · rintro (⟨hv, rfl⟩ | ⟨hv, N, hN, ho⟩)
    · exact ⟨1, by simp [exec, hc, hv], by simp⟩
    · exact ⟨N + 1, by simp [exec, hc, hv, hN], ho⟩

theorem reach_assume {D O P c org rest σ v o} (hc : opnd σ c = some v) :
    Reach D O P (Inst.assume c org :: rest) σ o ↔ v ≠ 0 ∧ Reach D O P rest σ o := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [exec] at hN; exact absurd hN.symm ho
    | succ N =>
      simp only [exec, hc] at hN
      by_cases hv : v ≠ 0
      · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at hN; exact ⟨hv, N, hN, ho⟩
      · simp only [hv, ↓reduceIte] at hN; exact absurd hN.symm ho
  · rintro ⟨hv, N, hN, ho⟩
    exact ⟨N + 1, by simp [exec, hc, hv, hN], ho⟩

theorem reach_deadGuard {D O P c rest σ v o} (hc : opnd σ c = some v) :
    Reach D O P (FlowSem.deadGuard c :: rest) σ o ↔ v = 0 ∧ Reach D O P rest σ o := by
  unfold FlowSem.deadGuard
  rw [reach_ite hc]
  by_cases hv : v ≠ 0
  · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte, List.cons_append, false_and, iff_false]
    rw [reach_assume (v := 0) rfl]; simp
  · simp only [hv, ↓reduceIte, List.nil_append]
    simp only [ne_eq, Decidable.not_not] at hv; exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩

theorem Refines.trans {D O Pf Pg Ph f g h} (h1 : Refines D O Pf Pg f g)
    (h2 : Refines D O Pg Ph g h) : Refines D O Pf Ph f h := by
  intro args w0 fuel r hr
  obtain ⟨fuel', h'⟩ := h1 args w0 fuel r hr
  exact h2 args w0 fuel' r h'

/-! ## Module-level direct call semantics (for inlining replay soundness) -/

/-- Runtime state for module-level execution: `State` plus a monotonic region allocator counter
so nested direct calls allocate fresh stack regions without colliding with caller locals or
regions, and inlined `alloca`s receive identical addresses to the calls they replace. -/
structure ModState where
  st      : State := {}
  nextReg : Nat   := 0

def ModState.set (σ : ModState) (d : LocalId) (v : Nat) : ModState :=
  { σ with st := σ.st.set d v }

def ModState.setMany (σ : ModState) (ds : List LocalId) (vs : List Nat) : ModState :=
  { σ with st := σ.st.setMany ds vs }

/-- Outcome of module-level execution: `ret` carries the updated `regs` and `nextReg` back to
the caller so callee writes to lent caller stack regions persist across calls. -/
inductive ModOut where
  | next (σ : ModState)
  | ret  (vs : List Nat) (world : Bytes) (regs : Std.TreeMap LocalId RegMem) (nextReg : Nat)
  | br   (l : String) (σ : ModState)
  | trap (r : TrapReason) (world : Bytes)
  | err

/-- Big-step execution with direct calls resolved inside module `m`. -/
def execMod (m : Module) (D : DataEnv) : Nat → List Inst → ModState → ModOut
  | 0, _, _ => .err
  | _ + 1, [], σ => .next σ
  | fuel + 1, i :: rest, σ =>
    match i with
    | .bin d op w a b =>
      match opnd σ.st a, opnd σ.st b with
      | some x, some y => execMod m D fuel rest (σ.set d (Interp.binNat op w x y))
      | _, _ => .err
    | .not d w a =>
      match opnd σ.st a with
      | some x => execMod m D fuel rest (σ.set d (Interp.notNat w x))
      | none => .err
    | .zext d _ _ a =>
      match opnd σ.st a with
      | some x => execMod m D fuel rest (σ.set d x)
      | none => .err
    | .trunc d _ t a =>
      match opnd σ.st a with
      | some x => execMod m D fuel rest (σ.set d (FlowSem.truncNat t x))
      | none => .err
    | .sext d f t a =>
      match opnd σ.st a with
      | some x => execMod m D fuel rest (σ.set d (Interp.sextNat f t x))
      | none => .err
    | .select d _ c a b =>
      match opnd σ.st c, opnd σ.st a, opnd σ.st b with
      | some vc, some va, some vb => execMod m D fuel rest (σ.set d (if vc ≠ 0 then va else vb))
      | _, _, _ => .err
    | .mov d a =>
      match opnd σ.st a with
      | some x => execMod m D fuel rest (σ.set d x)
      | none => .err
    | .alloca d size _ =>
      let rid := σ.nextReg
      if rid < 2 ^ 28 && size < regStride then
        execMod m D fuel rest
          { st := (σ.st.set d (regAddr rid)).setReg rid { size, bytes := zeroBytes }
            nextReg := rid + 1 }
      else .err
    | .dataAddr d seg =>
      execMod m D fuel rest (σ.set d (D.addr seg))
    | .addr d a =>
      match evalAddr σ.st a with
      | some x => execMod m D fuel rest (σ.set d x)
      | none => .err
    | .load d w a =>
      match evalAddr σ.st a with
      | none => .err
      | some x =>
        match memLoad D σ.st x w with
        | some v => execMod m D fuel rest (σ.set d v)
        | none => .err
    | .store w a v =>
      match evalAddr σ.st a, opnd σ.st v with
      | some x, some val =>
        match memStore σ.st x w val with
        | some st' => execMod m D fuel rest { σ with st := st' }
        | none => .err
      | _, _ => .err
    | .memset a byte n =>
      match evalAddr σ.st a with
      | some x =>
        match memSet σ.st x (UInt8.ofNat byte) n with
        | some st' => execMod m D fuel rest { σ with st := st' }
        | none => .err
      | none => .err
    | .memcpy d src n =>
      match evalAddr σ.st d, evalAddr σ.st src with
      | some xd, some xs =>
        match memCopy D σ.st xd xs n with
        | some st' => execMod m D fuel rest { σ with st := st' }
        | none => .err
      | _, _ => .err
    | .call .direct ds callee args =>
      match m.findFunc? callee, args.mapM (opnd σ.st) with
      | some f, some vs =>
        if f.params.length == vs.length && f.results.length == ds.length then
          let cσ : ModState := {
            st := {
              env := (f.params.zip vs).foldl (fun acc (p, v) => acc.insert p v) {}
              world := σ.st.world
              regs := σ.st.regs
            }
            nextReg := σ.nextReg
          }
          match execMod m D fuel f.body cσ with
          | .ret rvs w' regs' nr' =>
            if rvs.length == ds.length then
              execMod m D fuel rest
                (ModState.setMany { st := { σ.st with world := w', regs := regs' }, nextReg := nr' } ds rvs)
            else .err
          | .next cσ' =>
            if f.results.isEmpty then
              execMod m D fuel rest
                { st := { σ.st with world := cσ'.st.world, regs := cσ'.st.regs }, nextReg := cσ'.nextReg }
            else .err
          | .trap r w' => .trap r w'
          | _ => .err
        else .err
      | _, _ => .err
    | .assume c _ =>
      match opnd σ.st c with
      | some v => if v ≠ 0 then execMod m D fuel rest σ else .err
      | none => .err
    | .ite c t e =>
      match opnd σ.st c with
      | some v =>
        match execMod m D fuel (if v ≠ 0 then t else e) σ with
        | .next σ' => execMod m D fuel rest σ'
        | o => o
      | none => .err
    | .switch c _ as d =>
      match opnd σ.st c with
      | some v =>
        match execMod m D fuel (Inst.pick v as d) σ with
        | .next σ' => execMod m D fuel rest σ'
        | o => o
      | none => .err
    | .block l body =>
      match execMod m D fuel body σ with
      | .next σ' => execMod m D fuel rest σ'
      | .br l' σ' => if l' = l then execMod m D fuel rest σ' else .br l' σ'
      | o => o
    | .loop l body =>
      match execMod m D fuel body σ with
      | .next σ' => execMod m D fuel rest σ'
      | .br l' σ' => if l' = l then execMod m D fuel (i :: rest) σ' else .br l' σ'
      | o => o
    | .br l => .br l σ
    | .brIf c l =>
      match opnd σ.st c with
      | some v => if v ≠ 0 then .br l σ else execMod m D fuel rest σ
      | none => .err
    | .ret vs =>
      match vs.mapM (opnd σ.st) with
      | some xs => .ret xs σ.st.world σ.st.regs σ.nextReg
      | none => .err
    | .trap r _ => .trap r σ.st.world
    | _ => .err

/-- Run `f` inside module `m` with `args` and initial `world0`. -/
def runMod (m : Module) (D : DataEnv) (fuel : Nat) (f : Func) (args : List Nat)
    (world0 : Bytes) : Option Res :=
  if !FlowSem.argsOk f args then none else
  let σ : ModState := {
    st := {
      env := (f.params.zip args).foldl (fun acc (p, v) => acc.insert p v) {}
      world := world0
    }
    nextReg := 0
  }
  match execMod m D fuel f.body σ with
  | .ret vs w _ _ => some (.ret vs w)
  | .trap r w => some (.trap r w)
  | .next σ' => if f.results.isEmpty then some (.ret [] σ'.st.world) else none
  | _ => none

def ReachMod (m : Module) (D : DataEnv) (xs : List Inst) (σ : ModState) (o : ModOut) : Prop :=
  ∃ n, execMod m D n xs σ = o ∧ o ≠ .err

def RefinesMod (m : Module) (D : DataEnv) (f g : Func) : Prop :=
  ∀ (args : List Nat) (world0 : Bytes) (fuel : Nat) (r : Res),
    runMod m D fuel f args world0 = some r →
    ∃ fuel', runMod m D fuel' g args world0 = some r

theorem execMod_mono (m : Module) (D : DataEnv) :
    ∀ (n k : Nat) (xs : List Inst) (σ : ModState), execMod m D n xs σ ≠ .err →
    execMod m D (n + k) xs σ = execMod m D n xs σ := by
  intro n
  induction n with
  | zero => intro k xs σ h; simp [execMod] at h
  | succ n ih =>
    intro k xs σ h
    rw [show n + 1 + k = (n + k) + 1 by omega]
    cases xs with
    | nil => rfl
    | cons i rest =>
      cases i with
      | bin d op w a b =>
        simp only [execMod] at h ⊢
        cases ha : opnd σ.st a <;> cases hb : opnd σ.st b <;> simp only [ha, hb] at h ⊢ <;>
          first | exact absurd rfl h | exact ih k _ _ h
      | not d w a | zext d _ _ a | trunc d _ _ a | sext d _ _ a | mov d a =>
        simp only [execMod] at h ⊢
        cases ha : opnd σ.st a <;> simp only [ha] at h ⊢ <;>
          first | exact absurd rfl h | exact ih k _ _ h
      | select d ty c a b =>
        simp only [execMod] at h ⊢
        cases hc : opnd σ.st c <;> cases ha : opnd σ.st a <;> cases hb : opnd σ.st b <;>
          simp only [hc, ha, hb] at h ⊢ <;> first | exact absurd rfl h | exact ih k _ _ h
      | alloca d sz al =>
        simp only [execMod] at h ⊢
        split at h
        · next hc => simp only [hc, ↓reduceIte]; exact ih k _ _ h
        · exact absurd rfl h
      | dataAddr d seg => exact ih k _ _ h
      | addr d a =>
        simp only [execMod] at h ⊢
        cases ha : evalAddr σ.st a <;> simp only [ha] at h ⊢ <;>
          first | exact absurd rfl h | exact ih k _ _ h
      | load d w a =>
        simp only [execMod] at h ⊢
        cases ha : evalAddr σ.st a with
        | none => simp [ha] at h
        | some x =>
          simp only [ha] at h ⊢
          cases hl : memLoad D σ.st x w <;> simp only [hl] at h ⊢ <;>
            first | exact absurd rfl h | exact ih k _ _ h
      | store w a v =>
        simp only [execMod] at h ⊢
        cases ha : evalAddr σ.st a <;> cases hv : opnd σ.st v <;> simp only [ha, hv] at h ⊢ <;>
          try exact absurd rfl h
        rename_i x val
        cases hs : memStore σ.st x w val <;> simp only [hs] at h ⊢ <;>
          first | exact absurd rfl h | exact ih k _ _ h
      | memset a byte cnt =>
        simp only [execMod] at h ⊢
        cases ha : evalAddr σ.st a with
        | none => simp [ha] at h
        | some x =>
          simp only [ha] at h ⊢
          cases hs : memSet σ.st x (UInt8.ofNat byte) cnt <;> simp only [hs] at h ⊢ <;>
            first | exact absurd rfl h | exact ih k _ _ h
      | memcpy d src cnt =>
        simp only [execMod] at h ⊢
        cases hd : evalAddr σ.st d <;> cases hs : evalAddr σ.st src <;> simp only [hd, hs] at h ⊢ <;>
          try exact absurd rfl h
        rename_i xd xs'
        cases hc : memCopy D σ.st xd xs' cnt <;> simp only [hc] at h ⊢ <;>
          first | exact absurd rfl h | exact ih k _ _ h
      | call ck ds callee args =>
        cases ck with
        | extern => simp [execMod] at h
        | direct =>
          simp only [execMod] at h ⊢
          cases hf : m.findFunc? callee <;> cases ha : args.mapM (opnd σ.st) <;>
            simp only [hf, ha] at h ⊢ <;> try exact absurd rfl h
          rename_i f vs
          split at h
          · next hlen =>
            simp only [hlen, ↓reduceIte]
            have hb : execMod m D n f.body
                { st := { env := (f.params.zip vs).foldl (fun acc (p, v) => acc.insert p v) {},
                          world := σ.st.world, regs := σ.st.regs },
                  nextReg := σ.nextReg } ≠ .err := by
              intro he; rw [he] at h; exact h rfl
            rw [ih k _ _ hb]
            cases hx : execMod m D n f.body
                { st := { env := (f.params.zip vs).foldl (fun acc (p, v) => acc.insert p v) {},
                          world := σ.st.world, regs := σ.st.regs },
                  nextReg := σ.nextReg } with
            | ret rvs w' regs' nr' =>
              simp only [hx] at h ⊢
              split at h
              · next hl => simp only [hl, ↓reduceIte]; exact ih k _ _ h
              · exact absurd rfl h
            | next cσ' =>
              simp only [hx] at h ⊢
              split at h
              · next hl => simp only [hl, ↓reduceIte]; exact ih k _ _ h
              · exact absurd rfl h
            | trap r w' => rfl
            | br l cσ' => simp [hx] at h
            | err => simp [hx] at h
          · exact absurd rfl h
      | assume c org =>
        simp only [execMod] at h ⊢
        cases hc : opnd σ.st c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          split
          · next hv => simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h; exact ih k _ _ h
          · rfl
      | ite c t e =>
        simp only [execMod] at h ⊢
        cases hc : opnd σ.st c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          have hb : execMod m D n (if v ≠ 0 then t else e) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [ih k _ _ hb]
          cases hx : execMod m D n (if v ≠ 0 then t else e) σ with
          | next σ' => simp only [hx] at h ⊢; exact ih k _ _ h
          | _ => rfl
      | switch c w as d =>
        simp only [execMod] at h ⊢
        cases hc : opnd σ.st c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          have hb : execMod m D n (Inst.pick v as d) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [ih k _ _ hb]
          cases hx : execMod m D n (Inst.pick v as d) σ with
          | next σ' => simp only [hx] at h ⊢; exact ih k _ _ h
          | _ => rfl
      | block l body =>
        simp only [execMod] at h ⊢
        have hb : execMod m D n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [ih k _ _ hb]
        cases hx : execMod m D n body σ with
        | next σ' => simp only [hx] at h ⊢; exact ih k _ _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          split
          · next hl => simp only [hl, ↓reduceIte] at h; exact ih k _ _ h
          · rfl
        | _ => rfl
      | loop l body =>
        simp only [execMod] at h ⊢
        have hb : execMod m D n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [ih k _ _ hb]
        cases hx : execMod m D n body σ with
        | next σ' => simp only [hx] at h ⊢; exact ih k _ _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          split
          · next hl => simp only [hl, ↓reduceIte] at h; exact ih k _ _ h
          · rfl
        | _ => rfl
      | brIf c l =>
        simp only [execMod] at h ⊢
        cases hc : opnd σ.st c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h ⊢
          split
          · rfl
          · next hv => simp only [hv, ↓reduceIte] at h; exact ih k _ _ h
      | ret vs => simp only [execMod]
      | trap r k => simp only [execMod]
      | br l => simp only [execMod]
      | _ => simp [execMod] at h

theorem RefinesMod.trans {m D f g h} (h1 : RefinesMod m D f g) (h2 : RefinesMod m D g h) :
    RefinesMod m D f h := by
  intro args w0 fuel r hr
  obtain ⟨fuel', h'⟩ := h1 args w0 fuel r hr
  exact h2 args w0 fuel' r h'

/-! ## Region address & cache soundness (`Validate.Reg` / `dropCells` / `loadReg` / `hoist`) -/

theorem treeMap_getElem?_insert_nat {α : Type} (m : Std.TreeMap Nat α) (k : Nat) (v : α) (x : Nat) :
    (m.insert k v)[x]? = if k = x then some v else m[x]? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : k = x
  · subst h; simp
  · simp [h]

theorem treeMap_getElem?_erase_nat {α : Type} (m : Std.TreeMap Nat α) (k : Nat) (x : Nat) :
    (m.erase k)[x]? = if k = x then none else m[x]? := by
  rw [Std.TreeMap.getElem?_erase]
  by_cases h : k = x
  · subst h; simp
  · simp [h]

theorem memLoad_reg_eq (D : DataEnv) (σ : State) (g o : Nat) (w : W) (r : RegMem)
    (ho : o < regStride) (hr : σ.regs[g]? = some r) (hb : o + w.bytes ≤ r.size) :
    memLoad D σ (regAddr g + o) w = loadW r.bytes o w := by
  unfold memLoad
  have hge : regBase ≤ regAddr g + o := regAddr_ge g o
  simp only [hge, ↓reduceIte, regLoc_regAddr g o ho, hr, hb]

theorem memStore_reg_eq (σ : State) (g o v : Nat) (w : W) (r : RegMem)
    (ho : o < regStride) (hr : σ.regs[g]? = some r) (hb : o + w.bytes ≤ r.size) :
    memStore σ (regAddr g + o) w v = some (σ.setReg g { r with bytes := storeW r.bytes o w v }) := by
  unfold memStore
  have hge : regBase ≤ regAddr g + o := regAddr_ge g o
  simp only [hge, ↓reduceIte, regLoc_regAddr g o ho, hr, hb]

theorem memSet_reg_eq (σ : State) (g o n : Nat) (b : UInt8) (r : RegMem)
    (hn : n > 0) (ho : o < regStride) (hr : σ.regs[g]? = some r) (hb : o + n ≤ r.size) :
    memSet σ (regAddr g + o) b n = some (σ.setReg g { r with bytes := fillBytes r.bytes o b n }) := by
  unfold memSet
  have hne : (n == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hge : regBase ≤ regAddr g + o := regAddr_ge g o
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hge, regLoc_regAddr g o ho, hr, hb]

theorem memLoad_data_eq (D : DataEnv) (hD : D.Good) (σ : State) (seg : String) (o : Nat) (w : W)
    (ho : o < regStride) :
    memLoad D σ (D.addr seg + o) w = loadW (D.bytes seg) o w := by
  unfold memLoad
  obtain ⟨hlo, hhi⟩ := hD.inRange seg o ho
  have hlt : ¬ regBase ≤ D.addr seg + o := by omega
  simp only [hlt, ↓reduceIte, hlo, hD.decode seg o ho]

/-- Soundness of hoisting an `alloca d n a` to the prologue and zero-filling it in place
(`Validate.hoistI`): filling a well-formed region `[0, r.size)` with `0` yields `zeroBytes`. -/
theorem hoist_memset_equiv (D : DataEnv) (O : CallOracle) (P : AllocPolicy)
    (d : LocalId) (r : RegMem) (σ : State) (rest : List Inst) (fuel : Nat)
    (hd : d < 2 ^ 28) (hloc : σ.env[d]? = some (regAddr d))
    (hreg : σ.regs[d]? = some r) (hwf : r.WellFormed) (hpos : r.size > 0) :
    exec D O P (fuel + 1) (.memset { base := .local d } 0 r.size :: rest) σ =
    exec D O P fuel rest (σ.setReg d { r with bytes := zeroBytes }) := by
  simp only [exec, evalAddr, opnd, hloc]
  have haddr : (regAddr d + 0 % 2 ^ 64) % 2 ^ 64 = regAddr d + 0 := by
    have hlt := regAddr_lt d 0 hd (by decide : 0 < regStride)
    omega
  rw [haddr]
  have hms := memSet_reg_eq σ d 0 r.size (UInt8.ofNat 0) r hpos (by decide) hreg (by omega)
  rw [hms]
  have hz : fillBytes r.bytes 0 (UInt8.ofNat 0) r.size = zeroBytes :=
    fillBytes_zero_eq hwf.2
  rw [hz]

/-- Every cell recorded in `Validate.Reg.cells` matches the concrete bytes of `RegMem`, and when
`r.clean = true`, every byte outside all recorded cells is `0`. -/
structure RegCacheOK (eval : Nat → Nat) (r : Validate.Reg) (rm : RegMem) : Prop where
  size_eq : r.size = rm.size
  wf      : rm.WellFormed
  cells   : ∀ o wc v, r.cells[o]? = some (wc, v) →
              loadW rm.bytes o wc = some (eval v) ∧ eval v < wc.modulus
  clean   : r.clean = true → ∀ i,
              (∀ o wc v, r.cells[o]? = some (wc, v) → ¬ (o ≤ i ∧ i < o + wc.bytes)) →
              rm.bytes i = 0

theorem regCacheOK_zero (eval : Nat → Nat) (st size : Nat) (hs : size < regStride) :
    RegCacheOK eval { state := st, size := size } { size := size, bytes := zeroBytes } := by
  refine ⟨rfl, RegMem.wf_zero size hs, fun o wc v h => by simp at h, fun _ _ _ => rfl⟩

/-- `Validate.loadReg` cell hit: any cached cell with `widthCompat wc w` returns the exact
concrete `loadW` value. -/
theorem regCacheOK_load_cell {eval : Nat → Nat} {r : Validate.Reg} {rm : RegMem}
    (hok : RegCacheOK eval r rm) {o : Nat} {wc w : W} {v : Nat}
    (hcell : r.cells[o]? = some (wc, v)) (hcompat : Validate.widthCompat wc w = true) :
    loadW rm.bytes o w = some (eval v) := by
  obtain ⟨hld, hlt⟩ := hok.cells o wc v hcell
  unfold Validate.widthCompat at hcompat
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hcompat
  rcases hcompat with heq | ⟨h1, h2⟩
  · have : wc = w := by cases wc <;> cases w <;> first | rfl | exact absurd heq (by decide)
    subst this; exact hld
  · have hwc : wc = .w1 := by cases wc <;> first | rfl | exact absurd h1 (by decide)
    have hw : w = .w8 := by cases w <;> first | rfl | exact absurd h2 (by decide)
    subst hwc hw
    simp only [loadW, W.bytes, readLE, Nat.mul_zero, Nat.add_zero] at hld ⊢
    split at hld
    · exact hld
    · cases hld

/-- `Validate.loadReg` clean-region miss: when `r.clean = true` and no cell overlaps
`[o, o + w.bytes)`, `loadW rm.bytes o w = some 0`. -/
theorem regCacheOK_load_clean {eval : Nat → Nat} {r : Validate.Reg} {rm : RegMem}
    (hok : RegCacheOK eval r rm) (hcl : r.clean = true) {o : Nat} {w : W}
    (hdisj : ∀ o' wc' v', r.cells[o']? = some (wc', v') → o' + wc'.bytes ≤ o ∨ o + w.bytes ≤ o') :
    loadW rm.bytes o w = some 0 := by
  rw [← loadW_zeroBytes o w]
  exact loadW_congr fun i hi1 hi2 => hok.clean hcl i fun o' wc' v' hc ⟨h1, h2⟩ => by
    have := hdisj o' wc' v' hc
    omega

private theorem forIn_id_inv {α β : Type} (I : List α → β → Prop) (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β))
    (h0 : I xs init)
    (hstep : ∀ a rest acc, I (a :: rest) acc →
      ∃ acc', f a acc = .yield acc' ∧ I rest acc') :
    I [] (forIn (m := Id) xs init f) := by
  induction xs generalizing init with
  | nil => exact h0
  | cons a rest ih =>
    obtain ⟨acc', hf, hi⟩ := hstep a rest init h0
    have h1 : forIn (m := Id) (a :: rest) init f = forIn (m := Id) rest acc' f := by
      simp only [forIn, List.forIn'_cons, hf]; rfl
    rw [h1]; exact ih acc' hi

private theorem forIn_id_elim {α β : Type} (I : List α → β → Prop)
    (xs : List α) (init : β) (f : α → β → Id (ForInStep β)) (P : β → Prop)
    (h0 : I xs init)
    (hstep : ∀ a rest acc, I (a :: rest) acc → ∃ acc', f a acc = .yield acc' ∧ I rest acc')
    (hdone : ∀ res, I [] res → P res) : P (forIn (m := Id) xs init f) :=
  hdone _ (forIn_id_inv I xs init f h0 hstep)

/-- `dropCells` specification: after `Validate.dropCells r o? n? covered`, surviving cells are
a subset of `r.cells` disjoint from `[o, o + n)` (empty if `o?` or `n?` is `none`), and if
`clean` remains `true`, then `covered = true`, `r.clean = true`, `o? = some o`, `n? = some n`,
and every dropped cell was contained in `[o, o + n)`. -/
theorem dropCells_spec (r : Validate.Reg) (o? n? : Option Nat) (covered : Bool) :
    let r' := Validate.dropCells r o? n? covered
    r'.size = r.size ∧
    (∀ o' wc' v', r'.cells[o']? = some (wc', v') →
      r.cells[o']? = some (wc', v') ∧
      ∃ o n, o? = some o ∧ n? = some n ∧ (o' + wc'.bytes ≤ o ∨ o + n ≤ o')) ∧
    (r'.clean = true →
      covered = true ∧ r.clean = true ∧
      ∃ o n, o? = some o ∧ n? = some n ∧
        ∀ o' wc' v', r.cells[o']? = some (wc', v') →
          r'.cells[o']? = none → o ≤ o' ∧ o' + wc'.bytes ≤ o + n) := by
  let hitFn (o' : Nat) (wc' : W) : Bool :=
    match o?, n? with
    | some o, some n => o' < o + n && o < o' + wc'.bytes
    | _, _ => true
  let inFn (o' : Nat) (wc' : W) : Bool :=
    match o?, n? with
    | some o, some n => o ≤ o' && o' + wc'.bytes ≤ o + n
    | _, _ => false
  let Inv (xs : List (Nat × W × Nat)) (acc : Std.TreeMap Nat (W × Nat) × Bool) : Prop :=
    (∀ p ∈ xs, r.cells[p.1]? = some p.2) ∧
    (∀ (o' : Nat) (wc' : W) (v' : Nat), acc.1[o']? = some (wc', v') → r.cells[o']? = some (wc', v')) ∧
    (acc.2 = true → r.clean = true) ∧
    (∀ (o' : Nat) (wc' : W) (v' : Nat), r.cells[o']? = some (wc', v') → acc.1[o']? = none →
      acc.2 = true → covered = true ∧ inFn o' wc' = true) ∧
    (∀ (o' : Nat) (wc' : W) (v' : Nat), acc.1[o']? = some (wc', v') → (o', wc', v') ∉ xs → hitFn o' wc' = false)
  unfold Validate.dropCells
  dsimp only [Id.run]
  refine forIn_id_elim Inv r.cells.toList (r.cells, r.clean) _
    (fun res =>
      ({ r with cells := res.1, clean := res.2 && (covered && o?.isSome && n?.isSome) } : Validate.Reg).size = r.size ∧
      (∀ o' wc' v', res.1[o']? = some (wc', v') →
        r.cells[o']? = some (wc', v') ∧
        ∃ o n, o? = some o ∧ n? = some n ∧ (o' + wc'.bytes ≤ o ∨ o + n ≤ o')) ∧
      ((res.2 && (covered && o?.isSome && n?.isSome)) = true →
        covered = true ∧ r.clean = true ∧
        ∃ o n, o? = some o ∧ n? = some n ∧
          ∀ o' wc' v', r.cells[o']? = some (wc', v') →
            res.1[o']? = none → o ≤ o' ∧ o' + wc'.bytes ≤ o + n))
    ?_ ?_ ?_
  · dsimp only [Inv]
    exact ⟨fun p hp => (Std.TreeMap.mem_toList_iff_getElem?_eq_some).mp hp,
      fun _ _ _ h => h, fun h => h,
      (fun o' wc' v' hr hn _ => by rw [hr] at hn; cases hn),
      fun o' wc' v' h hnot => absurd ((Std.TreeMap.mem_toList_iff_getElem?_eq_some).mpr h) hnot⟩
  · rintro ⟨ko, kwc, kv'⟩ rest ⟨cs, cl⟩ ⟨hxs, hsub, hcl, hdrop, hkeep⟩
    dsimp only [Inv] at hxs hsub hcl hdrop hkeep ⊢
    by_cases hhit : hitFn ko kwc = true
    · refine ⟨(cs.erase ko, if (covered && inFn ko kwc) = true then cl else false), ?_,
        fun p hp => hxs p (List.mem_cons_of_mem _ hp), ?_, ?_, ?_, ?_⟩
      · cases ho : o? with
        | none => simp_all [hitFn, inFn, pure]
        | some o =>
          cases hn : n? with
          | none => simp_all [hitFn, inFn, pure]
          | some n =>
            simp_all [hitFn, inFn, pure]
            split
            · simp_all
            · next hnot =>
              have hf : (covered && (decide (o ≤ ko) && decide (ko + kwc.bytes ≤ o + n))) = false := by
                cases covered <;> simp_all
              simp [hf]
      · intro o' wc' v' h
        rw [treeMap_getElem?_erase_nat] at h
        split at h
        · cases h
        · exact hsub o' wc' v' h
      · intro hc
        split at hc
        · exact hcl hc
        · cases hc
      · intro o' wc' v' hr hn hc
        by_cases heq : ko = o'
        · subst heq
          have hkv := hxs (ko, kwc, kv') (List.mem_cons_self ..)
          rw [hr] at hkv
          cases hkv
          split at hc
          · next hci => simp only [Bool.and_eq_true] at hci; exact hci
          · cases hc
        · rw [treeMap_getElem?_erase_nat] at hn
          simp only [heq, ↓reduceIte] at hn
          have hc' : cl = true := by
            split at hc
            · exact hc
            · cases hc
          exact hdrop o' wc' v' hr hn hc'
      · intro o' wc' v' h hnot
        rw [treeMap_getElem?_erase_nat] at h
        split at h
        · cases h
        · next hne =>
          exact hkeep o' wc' v' h fun hm => by
            rcases List.mem_cons.mp hm with heq | hrest
            · exact hne (congrArg Prod.fst heq.symm)
            · exact hnot hrest
    · refine ⟨(cs, cl), ?_,
        fun p hp => hxs p (List.mem_cons_of_mem _ hp), hsub, hcl, hdrop, ?_⟩
      · cases ho : o? with
        | none => simp_all [hitFn, inFn, pure]
        | some o =>
          cases hn : n? with
          | none => simp_all [hitFn, inFn, pure]
          | some n =>
            simp only [hitFn, ho, hn, Bool.and_eq_true, decide_eq_true_eq] at hhit
            simp only [ho, hn, pure]
            have hcond : (decide (ko < o + n) && decide (o < ko + kwc.bytes)) = false := by
              apply Bool.eq_false_iff.mpr; intro hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact hhit hc
            simp [hcond]
      intro o' wc' v' h hnot
      by_cases hmeq : (o', wc', v') = (ko, kwc, kv')
      · cases hmeq; exact Bool.eq_false_iff.mpr hhit
      · exact hkeep o' wc' v' h fun hm => by
          rcases List.mem_cons.mp hm with heq | hrest
          · exact hmeq heq
          · exact hnot hrest
  · rintro ⟨cs, cl⟩ ⟨_, hsub, hcl, hdrop, hkeep⟩
    refine ⟨rfl, fun o' wc' v' h => ?_, fun hc => ?_⟩
    · have hnh := hkeep o' wc' v' h (by simp)
      refine ⟨hsub o' wc' v' h, ?_⟩
      cases ho : o? with
      | none => simp [hitFn, ho] at hnh
      | some o =>
        cases hn : n? with
        | none => simp [hitFn, ho, hn] at hnh
        | some n =>
          simp only [hitFn, ho, hn, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnh
          exact ⟨o, n, rfl, rfl, by omega⟩
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨hr2, ⟨⟨hcov, hoS⟩, hnS⟩⟩ := hc
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hoS
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hnS
      refine ⟨hcov, hcl hr2, o, n, ho, hn, fun o' wc' v' hr hnone => ?_⟩
      have hin := (hdrop o' wc' v' hr hnone hr2).2
      simp only [inFn, ho, hn, Bool.and_eq_true, decide_eq_true_eq] at hin
      exact hin

/-- `Validate.exec1` `.store` on a tracked region preserves `RegCacheOK`. -/
theorem regCacheOK_store {eval : Nat → Nat} {r : Validate.Reg} {rm : RegMem}
    (hok : RegCacheOK eval r rm) {o st' v : Nat} {w : W}
    (hv : eval v < w.modulus) (hb : o + w.bytes ≤ rm.size) :
    let r1 := Validate.dropCells r (some o) (some w.bytes) true
    let r2 := { r1 with cells := r1.cells.insert o (w, v), state := st' }
    RegCacheOK eval r2 { rm with bytes := storeW rm.bytes o w (eval v) } := by
  have ⟨hsz, hsurv, hcl⟩ := dropCells_spec r (some o) (some w.bytes) true
  refine ⟨by simpa [hsz] using hok.size_eq,
    ⟨hok.wf.1, storeW_zero_above hok.wf.2 hb⟩,
    fun o' wc' v' hc => ?_,
    fun hc i hout => ?_⟩
  · simp only [treeMap_getElem?_insert_nat] at hc
    by_cases heq : o = o'
    · subst heq; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨loadW_storeW_same hv, hv⟩
    · simp only [heq, ↓reduceIte] at hc
      obtain ⟨hr, o0, n0, ho0, hn0, hdisj⟩ := hsurv o' wc' v' hc
      cases ho0; cases hn0
      obtain ⟨hld, hlt⟩ := hok.cells o' wc' v' hr
      dsimp only
      rw [loadW_storeW_disj hdisj.symm]
      exact ⟨hld, hlt⟩
  · have hnotIn : ¬ (o ≤ i ∧ i < o + w.bytes) :=
      hout o w v (by simp [treeMap_getElem?_insert_nat])
    dsimp only
    rw [storeW_outside (by omega)]
    obtain ⟨_, hrclean, o0, n0, ho0, hn0, hdrop⟩ := hcl hc
    cases ho0; cases hn0
    apply hok.clean hrclean i
    intro o' wc' v' hr hin
    cases h1 : (Validate.dropCells r (some o) (some w.bytes) true).cells[o']? with
    | some p =>
      rcases p with ⟨wc'', v''⟩
      obtain ⟨hr', o0', n0', ho0', hn0', hdisj⟩ := hsurv o' wc'' v'' h1
      cases ho0'; cases hn0'
      rw [hr] at hr'; cases hr'
      have hne : o ≠ o' := by cases w <;> cases wc' <;> simp [W.bytes] at hdisj <;> omega
      have h2 : ((Validate.dropCells r (some o) (some w.bytes) true).cells.insert o (w, v))[o']? = some (wc', v') := by
        rw [treeMap_getElem?_insert_nat]; simp [hne, h1]
      exact hout o' wc' v' h2 hin
    | none =>
      have ⟨h1', h2'⟩ := hdrop o' wc' v' hr h1
      exact hnotIn ⟨by omega, by omega⟩

/-- `Validate.exec1` `.memset` with `byte = 0` on a tracked region preserves `RegCacheOK`. -/
theorem regCacheOK_memset_zero {eval : Nat → Nat} {r : Validate.Reg} {rm : RegMem}
    (hok : RegCacheOK eval r rm) {o n st' : Nat} (hb : o + n ≤ rm.size) :
    let r1 := Validate.dropCells r (some o) (some n) true
    RegCacheOK eval { r1 with state := st' } { rm with bytes := fillBytes rm.bytes o 0 n } := by
  have ⟨hsz, hsurv, hcl⟩ := dropCells_spec r (some o) (some n) true
  refine ⟨by simpa [hsz] using hok.size_eq,
    ⟨hok.wf.1, fillBytes_zero_above hok.wf.2 hb⟩,
    fun o' wc' v' hc => ?_,
    fun hc i hout => ?_⟩
  · obtain ⟨hr, o0, n0, ho0, hn0, hdisj⟩ := hsurv o' wc' v' hc
    cases ho0; cases hn0
    obtain ⟨hld, hlt⟩ := hok.cells o' wc' v' hr
    dsimp only
    rw [loadW_fillBytes_disj hdisj.symm]
    exact ⟨hld, hlt⟩
  · dsimp only [fillBytes]
    by_cases hi : o ≤ i ∧ i < o + n
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      obtain ⟨_, hrclean, o0, n0, ho0, hn0, hdrop⟩ := hcl hc
      cases ho0; cases hn0
      apply hok.clean hrclean i
      intro o' wc' v' hr hin
      cases h1 : (Validate.dropCells r (some o) (some n) true).cells[o']? with
      | some p =>
        rcases p with ⟨wc'', v''⟩
        obtain ⟨hr', _⟩ := hsurv o' wc'' v'' h1
        rw [hr] at hr'; cases hr'
        exact hout o' wc' v' h1 hin
      | none =>
        have ⟨h1', h2'⟩ := hdrop o' wc' v' hr h1
        exact hi ⟨by omega, by omega⟩

/-- `Validate.exec1` `.memset` with nonzero byte or `.memcpy` (uncovered write to `[o, o + n)`)
on a tracked region preserves `RegCacheOK`. -/
theorem regCacheOK_write_uncovered {eval : Nat → Nat} {r : Validate.Reg} {rm : RegMem}
    (hok : RegCacheOK eval r rm) {o n st' : Nat} {B' : Bytes}
    (houtside : ∀ i, (i < o ∨ o + n ≤ i) → B' i = rm.bytes i)
    (habove : ∀ i, rm.size ≤ i → B' i = 0) :
    let r1 := Validate.dropCells r (some o) (some n) false
    RegCacheOK eval { r1 with state := st', clean := false } { rm with bytes := B' } := by
  have ⟨hsz, hsurv, _⟩ := dropCells_spec r (some o) (some n) false
  refine ⟨by simpa [hsz] using hok.size_eq, ⟨hok.wf.1, habove⟩, fun o' wc' v' hc => ?_, fun h => by cases h⟩
  obtain ⟨hr, o0, n0, ho0, hn0, hdisj⟩ := hsurv o' wc' v' hc
  cases ho0; cases hn0
  obtain ⟨hld, hlt⟩ := hok.cells o' wc' v' hr
  rw [loadW_congr fun i h1 h2 => houtside i (by omega)]
  exact ⟨hld, hlt⟩

/-! ## Cells a loop keeps (`Validate.entryKeep`, `Validate.checkKeep`) -/

/-- `Validate.loopRound` gives a kept cell, at the head of a loop, the value `v` it had on
entry, whatever the region's state term `st'` is there: if the bytes hold `v`, `RegCacheOK`
still holds. (A head forgets the other cells and that the rest is zero: `clean = false`.) -/
theorem regCacheOK_head_cell {eval : Nat → Nat} {r : Validate.Reg} {rm : RegMem}
    (hok : RegCacheOK eval r rm) {o st' v : Nat} {w : W}
    (hld : loadW rm.bytes o w = some (eval v)) (hv : eval v < w.modulus) :
    RegCacheOK eval { r with state := st', cells := r.cells.insert o (w, v), clean := false } rm := by
  refine ⟨hok.size_eq, hok.wf, fun o' wc' v' hc => ?_, fun h => by cases h⟩
  simp only [treeMap_getElem?_insert_nat] at hc
  by_cases heq : o = o'
  · subst heq
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨hld, hv⟩
  · simp only [heq, ↓reduceIte] at hc
    exact hok.cells o' wc' v' hc

/-- The states of a buffer at the head of a loop: the one on entry, and what an iteration
(`step`) from such a state leaves at a back edge. -/
inductive HeadMem (step : RegMem → RegMem → Prop) (entry : RegMem) : RegMem → Prop where
  | entry : HeadMem step entry entry
  | back {rm rm' : RegMem} : HeadMem step entry rm → step rm rm' → HeadMem step entry rm'

/-- What `Validate.checkKeep` rests on: if a cell holds `v` on entry, and an iteration that
starts with `v` in it reaches every back edge with `v` in it (the walk, which supposes `v` at
the head, finds the same term there), then it holds `v` at the head of every iteration. -/
theorem loop_keeps_cell {step : RegMem → RegMem → Prop} {rm0 : RegMem} {o v : Nat} {w : W}
    (hentry : loadW rm0.bytes o w = some v)
    (hback : ∀ rm rm', loadW rm.bytes o w = some v → step rm rm' → loadW rm'.bytes o w = some v) :
    ∀ rm, HeadMem step rm0 rm → loadW rm.bytes o w = some v := by
  intro rm h
  induction h with
  | entry => exact hentry
  | back _ hs ih => exact hback _ _ ih hs

/-! ## Inlining replay soundness (`Validate.expandInlined` / `replay` / `renameCopy` / `mapSitesV`) -/

theorem hashSet_foldl_contains {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (xs : List α) (init : Std.HashSet α) (y : α) :
    (xs.foldl (fun s x => s.insert x) init).contains y = true ↔
      init.contains y = true ∨ ∃ x ∈ xs, (x == y) = true := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨x, hx, hxy⟩)
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, Or.inr hx, hxy⟩
    · rintro (h | ⟨x, rfl | hx, hxy⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl hxy)
      · exact Or.inr ⟨x, hx, hxy⟩

private theorem mem_dedup_aux (xs : List Nat) (seen : Std.HashSet Nat) (out : Array Nat) (x : Nat) :
    (x ∈ (xs.foldl (fun (p : Std.HashSet Nat × Array Nat) y =>
      if p.1.contains y then p else (p.1.insert y, p.2.push y)) (seen, out)).2.toList) ↔
      (x ∈ out.toList ∨ (x ∈ xs ∧ seen.contains x = false)) := by
  induction xs generalizing seen out with
  | nil => simp
  | cons y rest ih =>
    simp only [List.foldl_cons]
    by_cases hc : seen.contains y = true
    · simp only [hc, ↓reduceIte, ih]
      constructor
      · rintro (h | ⟨hr, hs⟩)
        · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_of_mem y hr, hs⟩
      · rintro (h | ⟨hm, hs⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hm with rfl | hr
          · rw [hc] at hs; cases hs
          · exact Or.inr ⟨hr, hs⟩
    · have hcf : seen.contains y = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, ih, Array.toList_push, List.mem_append,
        List.mem_singleton, Std.HashSet.contains_insert, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      constructor
      · rintro ((h | rfl) | ⟨hr, hne, hs⟩)
        · exact Or.inl h
        · exact Or.inr ⟨List.mem_cons_self .., hcf⟩
        · exact Or.inr ⟨List.mem_cons_of_mem y hr, hs⟩
      · rintro (h | ⟨hm, hs⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hm with rfl | hr
          · exact Or.inl (Or.inr rfl)
          · by_cases hxy : y = x
            · subst hxy; exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hr, hxy, hs⟩

theorem mem_dedup (xs : List Nat) (x : Nat) : x ∈ Validate.dedup xs ↔ x ∈ xs := by
  unfold Validate.dedup
  rw [mem_dedup_aux]
  simp

theorem string_append_left_inj (a b c : String) (h : a ++ b = a ++ c) : b = c := by
  have h1 : (a ++ b).toList = (a ++ c).toList := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at h1
  have h2 : b.toList = c.toList := List.append_cancel_left h1
  have h3 := congrArg String.ofList h2
  simpa using h3

theorem prefix_label_inj (pfx : String) (base : Nat) (l1 l2 : String)
    (h : s!"{pfx}_{base}_{l1}" = s!"{pfx}_{base}_{l2}") : l1 = l2 := by
  have h' : ("" ++ toString pfx ++ "_" ++ toString base ++ "_") ++ l1 =
      ("" ++ toString pfx ++ "_" ++ toString base ++ "_") ++ l2 := h
  exact string_append_left_inj _ l1 l2 h'

def thenKMod (m : Module) (D : DataEnv) (n : Nat) (ys : List Inst) : ModOut → ModOut
  | .next σ' => execMod m D n ys σ'
  | o => o

theorem execMod_append_ge (m : Module) (D : DataEnv) :
    ∀ (n k : Nat) (xs ys : List Inst) (σ : ModState) (o : ModOut),
    execMod m D n xs σ ≠ .err → thenKMod m D k ys (execMod m D n xs σ) = o → o ≠ .err →
    execMod m D (n + k) (xs ++ ys) σ = o := by
  intro n
  induction n with
  | zero => intro k xs ys σ o h; simp [execMod] at h
  | succ n ih =>
    intro k xs ys σ o h hk ho
    rw [show n + 1 + k = (n + k) + 1 by omega]
    cases xs with
    | nil =>
      simp only [execMod, thenKMod] at hk; subst hk
      simp only [List.nil_append]
      rw [show n + k + 1 = k + (n + 1) by omega]
      exact execMod_mono m D k (n + 1) ys σ ho
    | cons i xs =>
      have go : ∀ σ', execMod m D n xs σ' ≠ .err → thenKMod m D k ys (execMod m D n xs σ') = o →
          execMod m D (n + k) (xs ++ ys) σ' = o := fun σ' h1 h2 => ih k xs ys σ' o h1 h2 ho
      simp only [List.cons_append]
      cases i with
      | bin d op w a b =>
        simp only [execMod] at h hk ⊢
        cases ha : opnd σ.st a <;> cases hb : opnd σ.st b <;> simp only [ha, hb] at h hk ⊢ <;>
          first | exact absurd rfl h | exact go _ h hk
      | not d w a | zext d _ _ a | trunc d _ _ a | sext d _ _ a | mov d a =>
        simp only [execMod] at h hk ⊢
        cases ha : opnd σ.st a <;> simp only [ha] at h hk ⊢ <;>
          first | exact absurd rfl h | exact go _ h hk
      | select d ty c a b =>
        simp only [execMod] at h hk ⊢
        cases hc : opnd σ.st c <;> cases ha : opnd σ.st a <;> cases hb : opnd σ.st b <;>
          simp only [hc, ha, hb] at h hk ⊢ <;> first | exact absurd rfl h | exact go _ h hk
      | alloca d sz al =>
        simp only [execMod] at h hk ⊢
        split at h
        · next hc => simp only [hc, ↓reduceIte] at hk ⊢; exact go _ h hk
        · exact absurd rfl h
      | dataAddr d seg => exact go _ h hk
      | addr d a =>
        simp only [execMod] at h hk ⊢
        cases ha : evalAddr σ.st a <;> simp only [ha] at h hk ⊢ <;>
          first | exact absurd rfl h | exact go _ h hk
      | load d w a =>
        simp only [execMod] at h hk ⊢
        cases ha : evalAddr σ.st a with
        | none => simp [ha] at h
        | some x =>
          simp only [ha] at h hk ⊢
          cases hl : memLoad D σ.st x w <;> simp only [hl] at h hk ⊢ <;>
            first | exact absurd rfl h | exact go _ h hk
      | store w a v =>
        simp only [execMod] at h hk ⊢
        cases ha : evalAddr σ.st a <;> cases hv : opnd σ.st v <;> simp only [ha, hv] at h hk ⊢ <;>
          try exact absurd rfl h
        rename_i x val
        cases hs : memStore σ.st x w val <;> simp only [hs] at h hk ⊢ <;>
          first | exact absurd rfl h | exact go _ h hk
      | memset a byte cnt =>
        simp only [execMod] at h hk ⊢
        cases ha : evalAddr σ.st a with
        | none => simp [ha] at h
        | some x =>
          simp only [ha] at h hk ⊢
          cases hs : memSet σ.st x (UInt8.ofNat byte) cnt <;> simp only [hs] at h hk ⊢ <;>
            first | exact absurd rfl h | exact go _ h hk
      | memcpy d src cnt =>
        simp only [execMod] at h hk ⊢
        cases hd : evalAddr σ.st d <;> cases hs : evalAddr σ.st src <;> simp only [hd, hs] at h hk ⊢ <;>
          try exact absurd rfl h
        rename_i xd xs'
        cases hc : memCopy D σ.st xd xs' cnt <;> simp only [hc] at h hk ⊢ <;>
          first | exact absurd rfl h | exact go _ h hk
      | call ck ds callee args =>
        cases ck with
        | extern => simp [execMod] at h
        | direct =>
          simp only [execMod] at h hk ⊢
          cases hf : m.findFunc? callee <;> cases ha : args.mapM (opnd σ.st) <;>
            simp only [hf, ha] at h hk ⊢ <;> try exact absurd rfl h
          rename_i f vs
          split at h
          · next hlen =>
            simp only [hlen, ↓reduceIte] at hk ⊢
            have hb : execMod m D n f.body
                { st := { env := (f.params.zip vs).foldl (fun acc (p, v) => acc.insert p v) {},
                          world := σ.st.world, regs := σ.st.regs },
                  nextReg := σ.nextReg } ≠ .err := by
              intro he; rw [he] at h; exact h rfl
            rw [execMod_mono m D n k _ _ hb]
            cases hx : execMod m D n f.body
                { st := { env := (f.params.zip vs).foldl (fun acc (p, v) => acc.insert p v) {},
                          world := σ.st.world, regs := σ.st.regs },
                  nextReg := σ.nextReg } with
            | ret rvs w' regs' nr' =>
              simp only [hx] at h hk ⊢
              split at h
              · next hl => simp only [hl, ↓reduceIte] at hk ⊢; exact go _ h hk
              · exact absurd rfl h
            | next cσ' =>
              simp only [hx] at h hk ⊢
              split at h
              · next hl => simp only [hl, ↓reduceIte] at hk ⊢; exact go _ h hk
              · exact absurd rfl h
            | trap r w' => simp only [hx, thenKMod] at hk ⊢; exact hk
            | br l cσ' => simp [hx] at h
            | err => simp [hx] at h
          · exact absurd rfl h
      | assume c org =>
        simp only [execMod] at h hk ⊢
        cases hc : opnd σ.st c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h hk ⊢; exact go _ h hk
          · simp only [hv, ↓reduceIte] at h; exact absurd rfl h
      | ite c t e =>
        simp only [execMod] at h hk ⊢
        cases hc : opnd σ.st c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          have ha : execMod m D n (if v ≠ 0 then t else e) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [execMod_mono m D n k _ σ ha]
          cases hx : execMod m D n (if v ≠ 0 then t else e) σ <;> simp only [hx] at h hk ⊢
          case next σ' => exact go _ h hk
          all_goals (simp only [thenKMod] at hk; exact hk)
      | switch c w as d =>
        simp only [execMod] at h hk ⊢
        cases hc : opnd σ.st c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          have ha : execMod m D n (Inst.pick v as d) σ ≠ .err := by
            intro he; rw [he] at h; exact h rfl
          rw [execMod_mono m D n k _ σ ha]
          cases hx : execMod m D n (Inst.pick v as d) σ <;> simp only [hx] at h hk ⊢
          case next σ' => exact go _ h hk
          all_goals (simp only [thenKMod] at hk; exact hk)
      | block l body =>
        simp only [execMod] at h hk ⊢
        have hb : execMod m D n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [execMod_mono m D n k _ σ hb]
        cases hx : execMod m D n body σ <;> simp only [hx] at h hk ⊢
        case next σ' => exact go _ h hk
        case br l' σ' =>
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h hk ⊢; exact go _ h hk
          · simp only [hl, ↓reduceIte, thenKMod] at hk ⊢; exact hk
        all_goals (simp only [thenKMod] at hk; exact hk)
      | loop l body =>
        simp only [execMod] at h hk ⊢
        have hb : execMod m D n body σ ≠ .err := by intro he; rw [he] at h; exact h rfl
        rw [execMod_mono m D n k _ σ hb]
        cases hx : execMod m D n body σ <;> simp only [hx] at h hk ⊢
        case next σ' => exact go _ h hk
        case br l' σ' =>
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h hk ⊢
            have := ih k (Inst.loop l body :: xs) ys σ' o h hk ho
            simpa using this
          · simp only [hl, ↓reduceIte, thenKMod] at hk ⊢; exact hk
        all_goals (simp only [thenKMod] at hk; exact hk)
      | brIf c l =>
        simp only [execMod] at h hk ⊢
        cases hc : opnd σ.st c with
        | none => simp [hc] at h
        | some v =>
          simp only [hc] at h hk ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte, thenKMod] at hk ⊢; exact hk
          · simp only [hv, ↓reduceIte] at h hk ⊢; exact go _ h hk
      | ret vs =>
        simp only [execMod] at h hk ⊢
        cases hv : vs.mapM (opnd σ.st) <;> simp only [hv, thenKMod] at h hk ⊢
        · exact absurd rfl h
        · exact hk
      | trap r _ => simp only [execMod, thenKMod] at hk ⊢; exact hk
      | br l => simp only [execMod, thenKMod] at hk ⊢; exact hk
      | _ => simp [execMod] at h

/-- Renumbering trap sites (`Validate.mapSitesV`) preserves `execMod` identically. -/
theorem mapSitesV_execMod (m : Module) (D : DataEnv) (f : Nat → Nat) :
    ∀ (n : Nat) (xs : List Inst) (σ : ModState),
      execMod m D n (Validate.mapSitesV f xs) σ = execMod m D n xs σ := by
  intro n
  induction n with
  | zero => intro xs σ; rfl
  | succ n ih =>
    intro xs σ
    cases xs with
    | nil => rfl
    | cons i rest =>
      simp only [Validate.mapSitesV]
      cases i with
      | bin d op w a b =>
        simp only [Validate.mapSitesVI, execMod]
        cases opnd σ.st a <;> cases opnd σ.st b <;> dsimp only <;> first | rfl | exact ih _ _
      | not d w a | zext d _ _ a | trunc d _ _ a | sext d _ _ a | mov d a =>
        simp only [Validate.mapSitesVI, execMod]
        cases opnd σ.st a <;> dsimp only <;> first | rfl | exact ih _ _
      | select d ty c a b =>
        simp only [Validate.mapSitesVI, execMod]
        cases opnd σ.st c <;> cases opnd σ.st a <;> cases opnd σ.st b <;> dsimp only <;> first | rfl | exact ih _ _
      | alloca d sz al =>
        simp only [Validate.mapSitesVI, execMod]
        split <;> first | rfl | exact ih _ _
      | dataAddr d seg => exact ih _ _
      | addr d a =>
        simp only [Validate.mapSitesVI, execMod]
        cases evalAddr σ.st a <;> dsimp only <;> first | rfl | exact ih _ _
      | load d w a =>
        simp only [Validate.mapSitesVI, execMod]
        cases evalAddr σ.st a with
        | none => rfl
        | some x => dsimp only; cases memLoad D σ.st x w <;> dsimp only <;> first | rfl | exact ih _ _
      | store w a v =>
        simp only [Validate.mapSitesVI, execMod]
        cases evalAddr σ.st a <;> cases opnd σ.st v <;> dsimp only <;> try rfl
        rename_i x val
        cases memStore σ.st x w val <;> dsimp only <;> first | rfl | exact ih _ _
      | memset a byte cnt =>
        simp only [Validate.mapSitesVI, execMod]
        cases evalAddr σ.st a with
        | none => rfl
        | some x => dsimp only; cases memSet σ.st x (UInt8.ofNat byte) cnt <;> dsimp only <;> first | rfl | exact ih _ _
      | memcpy d src cnt =>
        simp only [Validate.mapSitesVI, execMod]
        cases evalAddr σ.st d <;> cases evalAddr σ.st src <;> dsimp only <;> try rfl
        rename_i xd xs'
        cases memCopy D σ.st xd xs' cnt <;> dsimp only <;> first | rfl | exact ih _ _
      | call ck ds callee args =>
        cases ck with
        | extern => rfl
        | direct =>
          simp only [Validate.mapSitesVI, execMod]
          cases m.findFunc? callee <;> cases args.mapM (opnd σ.st) <;> dsimp only <;> try rfl
          split
          · cases execMod m D n _ _ with
            | ret rvs w' regs' nr' => dsimp only; split <;> first | rfl | exact ih _ _
            | next cσ' => dsimp only; split <;> first | rfl | exact ih _ _
            | _ => rfl
          · rfl
      | assume c org =>
        simp only [Validate.mapSitesVI, execMod]
        cases opnd σ.st c with
        | none => rfl
        | some v => dsimp only; split <;> first | rfl | exact ih _ _
      | ite c t e =>
        simp only [Validate.mapSitesVI, execMod]
        cases opnd σ.st c with
        | none => rfl
        | some v =>
          dsimp only
          have hcond : (if v ≠ 0 then Validate.mapSitesV f t else Validate.mapSitesV f e) =
              Validate.mapSitesV f (if v ≠ 0 then t else e) := by split <;> rfl
          rw [hcond, ih]
          cases execMod m D n (if v ≠ 0 then t else e) σ with
          | next σ' => exact ih _ _
          | _ => rfl
      | switch c w as d =>
        simp only [Validate.mapSitesVI, execMod]
        cases opnd σ.st c with
        | none => rfl
        | some v =>
          dsimp only
          have hcond : Inst.pick v (Validate.mapSitesVA f as) (Validate.mapSitesV f d) =
              Validate.mapSitesV f (Inst.pick v as d) := Validate.mapSitesV_pick f v as d
          rw [hcond, ih]
          cases execMod m D n (Inst.pick v as d) σ with
          | next σ' => exact ih _ _
          | _ => rfl
      | block l body =>
        simp only [Validate.mapSitesVI, execMod]
        rw [ih]
        cases execMod m D n body σ with
        | next σ' => exact ih _ _
        | br l' σ' => dsimp only; split <;> first | rfl | exact ih _ _
        | _ => rfl
      | loop l body =>
        simp only [Validate.mapSitesVI, execMod]
        rw [ih]
        cases execMod m D n body σ with
        | next σ' => exact ih _ _
        | br l' σ' =>
          dsimp only
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte]
            have := ih (Inst.loop l body :: rest) σ'
            simpa [Validate.mapSitesV, Validate.mapSitesVI] using this
          · simp only [hl, ↓reduceIte]
        | _ => rfl
      | brIf c l =>
        simp only [Validate.mapSitesVI, execMod]
        cases opnd σ.st c with
        | none => rfl
        | some v => dsimp only; split <;> first | rfl | exact ih _ _
      | ret vs => rfl
      | trap r k => rfl
      | br l => rfl
      | _ => rfl

/-- Relation between callee state `cσ` and caller state `σ` executing a `renameCopy base ...` copy:
same world, regions, and `nextReg`, and every bound callee local `id ∈ U` holds the same value
at `base + id` in `σ`. -/
def RenameRel (base : Nat) (U : LocalId → Prop) (cσ σ : ModState) : Prop :=
  σ.st.world = cσ.st.world ∧
  σ.st.regs = cσ.st.regs ∧
  σ.nextReg = cσ.nextReg ∧
  ∀ id v, U id → cσ.st.env[id]? = some v → σ.st.env[base + id]? = some v

/-- Caller locals outside `{base + id | U id}` are unchanged from `σ0` to `σ1`. -/
def SameOutside (U : LocalId → Prop) (base : Nat) (σ0 σ1 : ModState) : Prop :=
  ∀ x, (∀ id, U id → base + id ≠ x) → σ1.st.env[x]? = σ0.st.env[x]?

theorem SameOutside.refl (U : LocalId → Prop) (base : Nat) (σ : ModState) :
    SameOutside U base σ σ := fun _ _ => rfl

theorem SameOutside.trans {U : LocalId → Prop} {base : Nat} {σ0 σ1 σ2 : ModState}
    (h1 : SameOutside U base σ0 σ1) (h2 : SameOutside U base σ1 σ2) :
    SameOutside U base σ0 σ2 := fun x hx => (h2 x hx).trans (h1 x hx)

def renameOp (base : Nat) : Operand → Operand
  | .local n => .local (base + n)
  | o => o

def renameAddr (base : Nat) (a : Addr) : Addr :=
  { a with base := renameOp base a.base, index := a.index.map (renameOp base) }

def OpIn (U : LocalId → Prop) : Operand → Prop
  | .local x => U x
  | .imm _ _ => True

private theorem opnd_rename {base : Nat} {U : LocalId → Prop} {cσ σ : ModState}
    (hr : RenameRel base U cσ σ) {a : Operand} {v : Nat}
    (hU : OpIn U a) (h : opnd cσ.st a = some v) : opnd σ.st (renameOp base a) = some v := by
  cases a with
  | imm w n => exact h
  | «local» x => exact hr.2.2.2 x v hU h

private theorem evalAddr_rename {base : Nat} {U : LocalId → Prop} {cσ σ : ModState}
    (hr : RenameRel base U cσ σ) {a : Addr} {x : Nat}
    (hUb : OpIn U a.base)
    (hUi : ∀ ix, a.index = some ix → OpIn U ix)
    (h : evalAddr cσ.st a = some x) : evalAddr σ.st (renameAddr base a) = some x := by
  unfold evalAddr at h ⊢
  dsimp only [renameAddr]
  cases hb : opnd cσ.st a.base with
  | none => simp [hb] at h
  | some bv =>
    rw [hb] at h
    rw [opnd_rename hr hUb hb]
    cases hi : a.index with
    | none => simpa [hi] using h
    | some ix =>
      simp only [hi, Option.map_some] at h ⊢
      cases hix : opnd cσ.st ix with
      | none => simp [hix] at h
      | some iv =>
        rw [hix] at h
        rw [opnd_rename hr (hUi ix hi) hix]
        exact h

private theorem mapM_opnd_rename {base : Nat} {U : LocalId → Prop} {cσ σ : ModState}
    (hr : RenameRel base U cσ σ) :
    ∀ (args : List Operand) (vs : List Nat),
      (∀ a ∈ args, OpIn U a) →
      args.mapM (opnd cσ.st) = some vs →
      (args.map (renameOp base)).mapM (opnd σ.st) = some vs
  | [], vs, _, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; cases h; rfl
  | a :: rest, vs, hU, h => by
    simp only [List.map_cons, List.mapM_cons, bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, hv, rs, hrs, heq⟩ := h
    simp only [pure, Option.some.injEq] at heq
    subst heq
    exact ⟨v, opnd_rename hr (hU a (List.mem_cons_self ..)) hv, rs,
      mapM_opnd_rename hr rest rs (fun b hb => hU b (List.mem_cons_of_mem a hb)) hrs, rfl⟩

private theorem opnd_rename_fn {base : Nat} {U : LocalId → Prop} {cσ σ : ModState}
    (hr : RenameRel base U cσ σ) {a : Operand} {v : Nat}
    (hU : OpIn U a) (h : opnd cσ.st a = some v)
    (f : Operand → Operand) (hf : ∀ x, f (.local x) = .local (base + x))
    (hi : ∀ w n, f (.imm w n) = .imm w n) :
    opnd σ.st (f a) = some v := by
  cases a with
  | imm w n => rw [hi]; exact h
  | «local» x => rw [hf]; exact hr.2.2.2 x v hU h

private theorem evalAddr_rename_fn {base : Nat} {U : LocalId → Prop} {cσ σ : ModState}
    (hr : RenameRel base U cσ σ) {a : Addr} {x : Nat}
    (hUb : OpIn U a.base) (hUi : ∀ ix, a.index = some ix → OpIn U ix)
    (h : evalAddr cσ.st a = some x)
    (f : Operand → Operand) (hf : ∀ y, f (.local y) = .local (base + y))
    (hi : ∀ w n, f (.imm w n) = .imm w n) :
    evalAddr σ.st { a with base := f a.base, index := a.index.map f } = some x := by
  have heq : { a with base := f a.base, index := a.index.map f } = renameAddr base a := by
    unfold renameAddr
    have h1 : f a.base = renameOp base a.base := by cases a.base with | imm w n => exact hi w n | «local» y => exact hf y
    have h2 : a.index.map f = a.index.map (renameOp base) := by
      cases a.index with
      | none => rfl
      | some ix => cases ix with | imm w n => simp [hi, renameOp] | «local» y => simp [hf, renameOp]
    rw [h1, h2]
  rw [heq]; exact evalAddr_rename hr hUb hUi h

private theorem mapM_opnd_rename_fn {base : Nat} {U : LocalId → Prop} {cσ σ : ModState}
    (hr : RenameRel base U cσ σ) {args : List Operand} {vs : List Nat}
    (hU : ∀ a ∈ args, OpIn U a) (h : args.mapM (opnd cσ.st) = some vs)
    (f : Operand → Operand) (hf : ∀ y, f (.local y) = .local (base + y))
    (hi : ∀ w n, f (.imm w n) = .imm w n) :
    (args.map f).mapM (opnd σ.st) = some vs := by
  have heq : args.map f = args.map (renameOp base) :=
    List.map_congr_left fun a _ => by cases a with | imm w n => exact hi w n | «local» y => exact hf y
  rw [heq]; exact mapM_opnd_rename hr args vs hU h

/-- Outcome relation for `renameCopy_execMod`. -/
def RenameOutRel (m : Module) (D : DataEnv) (base : Nat) (pfx exit : String)
    (ds : List LocalId) (U : LocalId → Prop) (xs : List Inst) (σ : ModState) : ModOut → Prop
  | .next cσ' =>
    ∃ k σ', execMod m D k (Validate.renameCopy base pfx exit ds xs) σ = .next σ' ∧
      RenameRel base U cσ' σ' ∧ SameOutside U base σ σ'
  | .br l cσ' =>
    ∃ k σ', execMod m D k (Validate.renameCopy base pfx exit ds xs) σ = .br s!"{pfx}_{base}_{l}" σ' ∧
      RenameRel base U cσ' σ' ∧ SameOutside U base σ σ'
  | .ret rvs w' regs' nr' =>
    rvs.length = ds.length →
    ∃ k σ', execMod m D k (Validate.renameCopy base pfx exit ds xs) σ = .br exit σ' ∧
      σ'.st.world = w' ∧ σ'.st.regs = regs' ∧ σ'.nextReg = nr' ∧
      SameOutside U base (σ.setMany ds rvs) σ'
  | .trap r w' =>
    ∃ k, execMod m D k (Validate.renameCopy base pfx exit ds xs) σ = .trap r w'
  | .err => True

private theorem sameOutside_setMany {base : Nat} {U : LocalId → Prop} :
    ∀ (ds0 : List LocalId) (vs0 : List Nat) (s1 s2 : ModState),
      SameOutside U base s1 s2 → SameOutside U base (s1.setMany ds0 vs0) (s2.setMany ds0 vs0)
  | [], _, _, _, hs => hs
  | _ :: _, [], _, _, hs => hs
  | d0 :: ds0, v0 :: vs0, s1, s2, hs =>
    sameOutside_setMany ds0 vs0 (s1.set d0 v0) (s2.set d0 v0) fun y hy => by
      simp only [ModState.set, State.set, treeMap_getElem?_insert_nat]
      split
      · rfl
      · exact hs y hy

private theorem renameRel_set {base : Nat} {U : LocalId → Prop} {cσ σ : ModState}
    (hr : RenameRel base U cσ σ) (d v : Nat) :
    RenameRel base U (cσ.set d v) (σ.set (base + d) v) := by
  refine ⟨hr.1, hr.2.1, hr.2.2.1, fun id v' hU h => ?_⟩
  simp only [ModState.set, State.set, treeMap_getElem?_insert_nat] at h ⊢
  by_cases heq : d = id
  · subst heq; simp only [↓reduceIte] at h ⊢; exact h
  · have hne : base + d ≠ base + id := by omega
    simp only [heq, hne, ↓reduceIte] at h ⊢
    exact hr.2.2.2 id v' hU h

private theorem sameOutside_set {base : Nat} {U : LocalId → Prop} {σ0 σ : ModState}
    (hs : SameOutside U base σ0 σ) {d : Nat} (hd : U d) (v : Nat) :
    SameOutside U base σ0 (σ.set (base + d) v) := by
  intro x hx
  simp only [ModState.set, State.set, treeMap_getElem?_insert_nat]
  have hne : base + d ≠ x := hx d hd
  simp only [hne, ↓reduceIte]
  exact hs x hx

private theorem setMany_rename {base : Nat} {U : LocalId → Prop} :
    ∀ (ds : List LocalId) (vs : List Nat) (cσ σ σ0 : ModState),
      RenameRel base U cσ σ → SameOutside U base σ0 σ →
      (∀ d ∈ ds, U d) →
      RenameRel base U (cσ.setMany ds vs) (σ.setMany (ds.map (base + ·)) vs) ∧
      SameOutside U base σ0 (σ.setMany (ds.map (base + ·)) vs)
  | [], _, cσ, σ, σ0, hr, hs, _ => ⟨hr, hs⟩
  | _ :: _, [], cσ, σ, σ0, hr, hs, _ => ⟨hr, hs⟩
  | d :: ds, v :: vs, cσ, σ, σ0, hr, hs, hU =>
    setMany_rename ds vs (cσ.set d v) (σ.set (base + d) v) σ0
      (renameRel_set hr d v) (sameOutside_set hs (hU d (List.mem_cons_self ..)) v)
      (fun d' hd' => hU d' (List.mem_cons_of_mem d hd'))

private theorem execMod_movs_br (m : Module) (D : DataEnv) (base : Nat) (exit : String)
    (U : LocalId → Prop) :
    ∀ (ds : List LocalId) (vs : List Operand) (rvs : List Nat) (cσ σ : ModState),
      RenameRel base U cσ σ →
      (∀ d ∈ ds, ∀ id, U id → base + id ≠ d) →
      (∀ a ∈ vs, OpIn U a) →
      vs.mapM (opnd cσ.st) = some rvs →
      ds.length = rvs.length →
      execMod m D (ds.length + 1)
        ((ds.zip vs).map (fun (d, x) => Inst.mov d (renameOp base x)) ++ [.br exit]) σ =
        .br exit (σ.setMany ds rvs)
  | [], [], [], cσ, σ, _, _, _, _, _ => by simp [execMod, ModState.setMany, State.setMany]
  | [], _ :: _, [], _, _, _, _, _, h, _ => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, he⟩ := h; cases he
  | [], _, _ :: _, _, _, _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, h, hlen => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; simp at hlen
  | _ :: _, _ :: _, [], _, _, _, _, _, _, hlen => by simp at hlen
  | d :: ds, a :: vs, v :: rvs, cσ, σ, hr, hds, hvs, hm, hlen => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at hm
    obtain ⟨v0, hv0, rs, hrs, heq⟩ := hm
    cases heq
    simp only [List.zip_cons_cons, List.map_cons, List.cons_append, List.length_cons]
    have hstep : opnd σ.st (renameOp base a) = some v :=
      opnd_rename hr (hvs a (List.mem_cons_self ..)) hv0
    simp only [execMod, hstep]
    have hr' : RenameRel base U cσ (σ.set d v) := by
      refine ⟨hr.1, hr.2.1, hr.2.2.1, fun id v' hUid hget => ?_⟩
      simp only [ModState.set, State.set, treeMap_getElem?_insert_nat]
      have hne : d ≠ base + id := (hds d (List.mem_cons_self ..) id hUid).symm
      simp only [hne, ↓reduceIte]
      exact hr.2.2.2 id v' hUid hget
    exact execMod_movs_br m D base exit U ds vs rvs cσ (σ.set d v) hr'
      (fun d' hd' => hds d' (List.mem_cons_of_mem d hd'))
      (fun a' ha' => hvs a' (List.mem_cons_of_mem a ha'))
      hrs (by simpa using hlen)

set_option maxHeartbeats 800000 in
/-- Core simulation theorem for `Validate.renameCopy`: running a callee body `xs` from `cσ`
is simulated by running `renameCopy base pfx exit ds xs` from a caller state `σ` satisfying
`RenameRel base U cσ σ`, preserving all caller locals outside `{base + id | U id}`. -/
theorem renameCopy_execMod (m : Module) (D : DataEnv) (base : Nat) (pfx exit : String)
    (ds : List LocalId) (U : LocalId → Prop)
    (hds : ∀ d ∈ ds, ∀ id, U id → base + id ≠ d) :
    ∀ (n : Nat) (xs : List Inst) (cσ σ : ModState) (o : ModOut),
      execMod m D n xs cσ = o → o ≠ .err →
      RenameRel base U cσ σ →
      (∀ id ∈ Validate.readsOf xs ++ Validate.writesOf xs, U id) →
      (∀ l ∈ Validate.labelsOf xs, s!"{pfx}_{base}_{l}" ≠ exit) →
      RenameOutRel m D base pfx exit ds U xs σ o := by
  intro n
  induction n with
  | zero => intro xs cσ σ o h ho; simp [execMod] at h; exact absurd h.symm ho
  | succ n ih =>
    intro xs cσ σ o h ho hr hU hlab
    cases xs with
    | nil =>
      simp only [execMod] at h; subst h
      exact ⟨1, σ, rfl, hr, SameOutside.refl U base σ⟩
    | cons i rest =>
      have hUi : ∀ id ∈ Validate.readsOfI i ++ Validate.writesOfI i, U id := fun id hid => by
        apply hU id
        simp only [Validate.readsOf, Validate.writesOf, List.mem_append] at hid ⊢
        rcases hid with h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h1)
      have hUr : ∀ id ∈ Validate.readsOf rest ++ Validate.writesOf rest, U id := fun id hid => by
        apply hU id
        simp only [Validate.readsOf, Validate.writesOf, List.mem_append] at hid ⊢
        rcases hid with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h1)
      have hlabi : ∀ l ∈ Validate.labelsOfI i, s!"{pfx}_{base}_{l}" ≠ exit := fun l hl =>
        hlab l (by simp [Validate.labelsOf, hl])
      have hlabr : ∀ l ∈ Validate.labelsOf rest, s!"{pfx}_{base}_{l}" ≠ exit := fun l hl =>
        hlab l (by simp [Validate.labelsOf, hl])
      -- Helper to lift a single-step `ModState` transition across `ih` on `rest`
      have step_rest : ∀ {i0 : Inst} (cσ1 σ1 : ModState),
          (∀ k, execMod m D (k + 1) (Validate.renameCopy base pfx exit ds (i0 :: rest)) σ =
            execMod m D k (Validate.renameCopy base pfx exit ds rest) σ1) →
          execMod m D n rest cσ1 = o →
          RenameRel base U cσ1 σ1 → SameOutside U base σ σ1 →
          RenameOutRel m D base pfx exit ds U (i0 :: rest) σ o := by
        intro i0 cσ1 σ1 hstep hrest hr1 hs1
        have hih := ih rest cσ1 σ1 o hrest ho hr1 hUr hlabr
        cases o with
        | next cσ' =>
          obtain ⟨k, σ', hk, hr', hs'⟩ := hih
          exact ⟨k + 1, σ', by rw [hstep k, hk], hr', hs1.trans hs'⟩
        | br l cσ' =>
          obtain ⟨k, σ', hk, hr', hs'⟩ := hih
          exact ⟨k + 1, σ', by rw [hstep k, hk], hr', hs1.trans hs'⟩
        | ret rvs w' regs' nr' =>
          intro hlen
          obtain ⟨k, σ', hk, hw', hrg', hnr', hs'⟩ := hih hlen
          exact ⟨k + 1, σ', by rw [hstep k, hk], hw', hrg', hnr', (sameOutside_setMany ds rvs σ σ1 hs1).trans hs'⟩
        | trap r w' =>
          obtain ⟨k, hk⟩ := hih
          exact ⟨k + 1, by rw [hstep k, hk]⟩
        | err => trivial
      cases i with
      | bin d op w a b =>
        simp only [execMod] at h
        cases ha : opnd cσ.st a <;> cases hb : opnd cσ.st b <;> simp only [ha, hb] at h
        · exact absurd h.symm ho
        · exact absurd h.symm ho
        · exact absurd h.symm ho
        · rename_i x y
          have hUa : OpIn U a := by
            cases a with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
          have hUb : OpIn U b := by
            cases b with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
          have hUd : U d := hUi d (by simp [Validate.writesOfI])
          exact step_rest (i0 := .bin d op w a b) _ _
            (fun k => by
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              cases a <;> cases b <;> simp_all [opnd, OpIn, hr.2.2.2])
            h (renameRel_set hr d _) (sameOutside_set (SameOutside.refl U base σ) hUd _)
      | not d w a =>
        simp only [execMod] at h
        cases ha : opnd cσ.st a with
        | none => rw [ha] at h; exact absurd h.symm ho
        | some x =>
          rw [ha] at h
          have hUa : OpIn U a := by
            cases a with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
          have hUd : U d := hUi d (by simp [Validate.writesOfI])
          exact step_rest (i0 := .not d w a) _ _
            (fun k => by
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              cases a <;> simp_all [opnd, OpIn, hr.2.2.2])
            h (renameRel_set hr d _) (sameOutside_set (SameOutside.refl U base σ) hUd _)
      | zext d f t a =>
        simp only [execMod] at h
        cases ha : opnd cσ.st a with
        | none => rw [ha] at h; exact absurd h.symm ho
        | some x =>
          rw [ha] at h
          have hUa : OpIn U a := by
            cases a with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
          have hUd : U d := hUi d (by simp [Validate.writesOfI])
          exact step_rest (i0 := .zext d f t a) _ _
            (fun k => by
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              cases a <;> simp_all [opnd, OpIn, hr.2.2.2])
            h (renameRel_set hr d _) (sameOutside_set (SameOutside.refl U base σ) hUd _)
      | trunc d f t a =>
        simp only [execMod] at h
        cases ha : opnd cσ.st a with
        | none => rw [ha] at h; exact absurd h.symm ho
        | some x =>
          rw [ha] at h
          have hUa : OpIn U a := by
            cases a with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
          have hUd : U d := hUi d (by simp [Validate.writesOfI])
          exact step_rest (i0 := .trunc d f t a) _ _
            (fun k => by
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              cases a <;> simp_all [opnd, OpIn, hr.2.2.2])
            h (renameRel_set hr d _) (sameOutside_set (SameOutside.refl U base σ) hUd _)
      | sext d f t a =>
        simp only [execMod] at h
        cases ha : opnd cσ.st a with
        | none => rw [ha] at h; exact absurd h.symm ho
        | some x =>
          rw [ha] at h
          have hUa : OpIn U a := by
            cases a with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
          have hUd : U d := hUi d (by simp [Validate.writesOfI])
          exact step_rest (i0 := .sext d f t a) _ _
            (fun k => by
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              cases a <;> simp_all [opnd, OpIn, hr.2.2.2])
            h (renameRel_set hr d _) (sameOutside_set (SameOutside.refl U base σ) hUd _)
      | select d ty c a b =>
        simp only [execMod] at h
        cases hc : opnd cσ.st c <;> cases ha : opnd cσ.st a <;> cases hb : opnd cσ.st b <;>
          simp only [hc, ha, hb] at h <;> try exact absurd h.symm ho
        rename_i vc va vb
        have hUc : OpIn U c := by
          cases c with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
        have hUa : OpIn U a := by
          cases a with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
        have hUb : OpIn U b := by
          cases b with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
        have hUd : U d := hUi d (by simp [Validate.writesOfI])
        exact step_rest (i0 := .select d ty c a b) _ _
          (fun k => by
            simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
            cases c <;> cases a <;> cases b <;> simp_all [opnd, OpIn, hr.2.2.2])
          h (renameRel_set hr d _) (sameOutside_set (SameOutside.refl U base σ) hUd _)
      | mov d a =>
        simp only [execMod] at h
        cases ha : opnd cσ.st a with
        | none => rw [ha] at h; exact absurd h.symm ho
        | some x =>
          rw [ha] at h
          have hUa : OpIn U a := by
            cases a with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
          have hUd : U d := hUi d (by simp [Validate.writesOfI])
          exact step_rest (i0 := .mov d a) _ _
            (fun k => by
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              cases a <;> simp_all [opnd, OpIn, hr.2.2.2])
            h (renameRel_set hr d _) (sameOutside_set (SameOutside.refl U base σ) hUd _)
      | alloca d sz al =>
        simp only [execMod] at h
        split at h
        · next hcond =>
          have hUd : U d := hUi d (by simp [Validate.writesOfI])
          have hcond' : (σ.nextReg < 2 ^ 28 && sz < regStride) = true := by rw [hr.2.2.1]; exact hcond
          refine step_rest (i0 := .alloca d sz al) _
            { st := (σ.st.set (base + d) (regAddr σ.nextReg)).setReg σ.nextReg { size := sz, bytes := zeroBytes },
              nextReg := σ.nextReg + 1 }
            (fun k => by simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod, hcond', ↓reduceIte]) h ?_ ?_
          · refine ⟨hr.1, ?_, by simp [hr.2.2.1], fun id v' hUid hget => ?_⟩
            · simp only [State.setReg, State.set, hr.2.1, hr.2.2.1]
            · simp only [State.setReg, State.set, treeMap_getElem?_insert_nat] at hget ⊢
              by_cases heq : d = id
              · subst heq; simp only [↓reduceIte, hr.2.2.1] at hget ⊢; exact hget
              · have hne : base + d ≠ base + id := fun h' => heq (Nat.add_left_cancel h')
                simp only [heq, hne, ↓reduceIte] at hget ⊢
                exact hr.2.2.2 id v' hUid hget
          · intro x hx
            simp only [State.setReg, State.set, treeMap_getElem?_insert_nat]
            have hne : base + d ≠ x := hx d hUd
            simp [hne]
        · exact absurd h.symm ho
      | dataAddr d seg =>
        simp only [execMod] at h
        have hUd : U d := hUi d (by simp [Validate.writesOfI])
        exact step_rest (i0 := .dataAddr d seg) _ _ (fun k => rfl) h
          (renameRel_set hr d _) (sameOutside_set (SameOutside.refl U base σ) hUd _)
      | addr d a =>
        simp only [execMod] at h
        cases ha : evalAddr cσ.st a with
        | none => rw [ha] at h; exact absurd h.symm ho
        | some x =>
          rw [ha] at h
          have hUb : OpIn U a.base := by
            cases hb : a.base with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI, hb])
          have hUix : ∀ ix, a.index = some ix → OpIn U ix := by
            intro ix hix; cases ix with
            | imm _ _ => trivial
            | «local» id => exact hUi id (by simp [Validate.readsOfI, hix])
          have hUd : U d := hUi d (by simp [Validate.writesOfI])
          exact step_rest (i0 := .addr d a) _ _
            (fun k => by
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              have ha' := evalAddr_rename hr hUb hUix ha
              rcases a with ⟨ab, ai, asc, aoff⟩
              cases ab <;> cases ai with
              | none => simp_all [renameAddr, renameOp]
              | some ix => cases ix <;> simp_all [renameAddr, renameOp])
            h (renameRel_set hr d _) (sameOutside_set (SameOutside.refl U base σ) hUd _)
      | load d w a =>
        simp only [execMod] at h
        cases ha : evalAddr cσ.st a with
        | none => simp only [ha] at h; exact absurd h.symm ho
        | some x =>
          simp only [ha] at h
          cases hl : memLoad D cσ.st x w with
          | none => simp only [hl] at h; exact absurd h.symm ho
          | some v =>
            simp only [hl] at h
            have hUb : OpIn U a.base := by
              cases hb : a.base with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI, hb])
            have hUix : ∀ ix, a.index = some ix → OpIn U ix := by
              intro ix hix; cases ix with
              | imm _ _ => trivial
              | «local» id => exact hUi id (by simp [Validate.readsOfI, hix])
            have hUd : U d := hUi d (by simp [Validate.writesOfI])
            have hl' : memLoad D σ.st x w = some v := by
              unfold memLoad at hl ⊢; rw [hr.1, hr.2.1]; exact hl
            exact step_rest (i0 := .load d w a) _ _
              (fun k => by
                simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
                have ha' := evalAddr_rename hr hUb hUix ha
                rcases a with ⟨ab, ai, asc, aoff⟩
                cases ab <;> cases ai with
                | none => simp_all [renameAddr, renameOp]
                | some ix => cases ix <;> simp_all [renameAddr, renameOp])
              h (renameRel_set hr d _) (sameOutside_set (SameOutside.refl U base σ) hUd _)
      | store w a v =>
        simp only [execMod] at h
        cases ha : evalAddr cσ.st a <;> cases hv : opnd cσ.st v <;> simp only [ha, hv] at h <;>
          try exact absurd h.symm ho
        rename_i x val
        cases hs : memStore cσ.st x w val with
        | none => simp only [hs] at h; exact absurd h.symm ho
        | some st1 =>
          simp only [hs] at h
          have hUb : OpIn U a.base := by
            cases hb : a.base with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI, hb])
          have hUix : ∀ ix, a.index = some ix → OpIn U ix := by
            intro ix hix; cases ix with
            | imm _ _ => trivial
            | «local» id => exact hUi id (by simp [Validate.readsOfI, hix])
          have hUv : OpIn U v := by
            cases v with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
          have hms : ∃ st2, memStore σ.st x w val = some st2 ∧
              st2.env = σ.st.env ∧ st2.world = st1.world ∧ st2.regs = st1.regs ∧ st1.env = cσ.st.env := by
            unfold memStore at hs ⊢
            by_cases h1 : regBase ≤ x
            · simp only [h1, ↓reduceIte] at hs ⊢
              rw [hr.2.1]
              cases hrg : cσ.st.regs[(regLoc x).1]? with
              | none => simp [hrg] at hs
              | some r =>
                simp only [hrg] at hs ⊢
                by_cases h2 : (regLoc x).2 + w.bytes ≤ r.size
                · simp only [h2, ↓reduceIte, Option.some.injEq] at hs ⊢
                  subst hs
                  exact ⟨_, rfl, rfl, hr.1, by simp [State.setReg, hr.2.1], rfl⟩
                · simp only [h2, ↓reduceIte] at hs; cases hs
            · simp only [h1, ↓reduceIte] at hs ⊢
              by_cases h2 : dataBase ≤ x
              · simp only [h2, ↓reduceIte] at hs; cases hs
              · simp only [h2, ↓reduceIte, Option.some.injEq] at hs ⊢
                subst hs
                exact ⟨_, rfl, rfl, by simp [hr.1], hr.2.1, rfl⟩
          obtain ⟨st2, hms2, henv2, hw2, hrg2, henv1⟩ := hms
          exact step_rest (i0 := .store w a v) _ { σ with st := st2 }
            (fun k => by
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              have ha' := evalAddr_rename hr hUb hUix ha
              rcases a with ⟨ab, ai, asc, aoff⟩
              cases ab <;> cases ai with
              | none => cases v <;> simp_all [renameAddr, renameOp, opnd, OpIn, hr.2.2.2]
              | some ix => cases ix <;> cases v <;> simp_all [renameAddr, renameOp, opnd, OpIn, hr.2.2.2])
            h ⟨hw2, hrg2, hr.2.2.1, fun id v' hUid hget => by rw [henv2]; rw [henv1] at hget; exact hr.2.2.2 id v' hUid hget⟩
            (fun y _ => by simp [henv2])
      | memset a byte cnt =>
        simp only [execMod] at h
        cases ha : evalAddr cσ.st a with
        | none => simp only [ha] at h; exact absurd h.symm ho
        | some x =>
          simp only [ha] at h
          cases hs : memSet cσ.st x (UInt8.ofNat byte) cnt with
          | none => simp only [hs] at h; exact absurd h.symm ho
          | some st1 =>
            simp only [hs] at h
            have hUb : OpIn U a.base := by
              cases hb : a.base with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI, hb])
            have hUix : ∀ ix, a.index = some ix → OpIn U ix := by
              intro ix hix; cases ix with
              | imm _ _ => trivial
              | «local» id => exact hUi id (by simp [Validate.readsOfI, hix])
            have hms : ∃ st2, memSet σ.st x (UInt8.ofNat byte) cnt = some st2 ∧
                st2.env = σ.st.env ∧ st2.world = st1.world ∧ st2.regs = st1.regs ∧ st1.env = cσ.st.env := by
              unfold memSet at hs ⊢
              cases h0 : (cnt == 0) with
              | true =>
                simp only [h0, ↓reduceIte, Option.some.injEq] at hs ⊢
                subst hs; exact ⟨σ.st, rfl, rfl, hr.1, hr.2.1, rfl⟩
              | false =>
                simp only [h0, Bool.false_eq_true, ↓reduceIte] at hs ⊢
                by_cases h1 : regBase ≤ x
                · simp only [h1, ↓reduceIte] at hs ⊢
                  rw [hr.2.1]
                  cases hrg : cσ.st.regs[(regLoc x).1]? with
                  | none => simp [hrg] at hs
                  | some r =>
                    simp only [hrg] at hs ⊢
                    by_cases h2 : (regLoc x).2 + cnt ≤ r.size
                    · simp only [h2, ↓reduceIte, Option.some.injEq] at hs ⊢
                      subst hs
                      exact ⟨_, rfl, rfl, hr.1, by simp [State.setReg, hr.2.1], rfl⟩
                    · simp only [h2, ↓reduceIte] at hs; cases hs
                · simp only [h1, ↓reduceIte] at hs ⊢
                  by_cases h2 : dataBase ≤ x
                  · simp only [h2, ↓reduceIte] at hs; cases hs
                  · simp only [h2, ↓reduceIte, Option.some.injEq] at hs ⊢
                    subst hs
                    exact ⟨_, rfl, rfl, by simp [hr.1], hr.2.1, rfl⟩
            obtain ⟨st2, hms2, henv2, hw2, hrg2, henv1⟩ := hms
            exact step_rest (i0 := .memset a byte cnt) _ { σ with st := st2 }
              (fun k => by
                simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
                have ha' := evalAddr_rename hr hUb hUix ha
                rcases a with ⟨ab, ai, asc, aoff⟩
                cases ab <;> cases ai with
                | none => simp_all [renameAddr, renameOp]
                | some ix => cases ix <;> simp_all [renameAddr, renameOp])
              h ⟨hw2, hrg2, hr.2.2.1, fun id v' hUid hget => by rw [henv2]; rw [henv1] at hget; exact hr.2.2.2 id v' hUid hget⟩
              (fun y _ => by simp [henv2])
      | memcpy d src cnt =>
        simp only [execMod] at h
        cases hd : evalAddr cσ.st d <;> cases hs : evalAddr cσ.st src <;> simp only [hd, hs] at h <;>
          try exact absurd h.symm ho
        rename_i xd xs'
        cases hc : memCopy D cσ.st xd xs' cnt with
        | none => simp only [hc] at h; exact absurd h.symm ho
        | some st1 =>
          simp only [hc] at h
          have hUdb : OpIn U d.base := by
            cases hb : d.base with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI, hb])
          have hUdi : ∀ ix, d.index = some ix → OpIn U ix := by
            intro ix hix; cases ix with
            | imm _ _ => trivial
            | «local» id => exact hUi id (by simp [Validate.readsOfI, hix])
          have hUsb : OpIn U src.base := by
            cases hb : src.base with
            | imm _ _ => trivial
            | «local» id =>
              apply hUi id
              simp only [Validate.readsOfI, List.mem_append]
              exact Or.inl (List.mem_filterMap.mpr ⟨.local id, by simp [hb], rfl⟩)
          have hUsi : ∀ ix, src.index = some ix → OpIn U ix := by
            intro ix hix; cases ix with
            | imm _ _ => trivial
            | «local» id =>
              apply hUi id
              simp only [Validate.readsOfI, List.mem_append]
              exact Or.inl (List.mem_filterMap.mpr ⟨.local id, by simp [hix], rfl⟩)
          have hsrc_eq : memSrc D σ.st xs' cnt = memSrc D cσ.st xs' cnt := by
            unfold memSrc; rw [hr.1, hr.2.1]
          have hmc : ∃ st2, memCopy D σ.st xd xs' cnt = some st2 ∧
              st2.env = σ.st.env ∧ st2.world = st1.world ∧ st2.regs = st1.regs ∧ st1.env = cσ.st.env := by
            unfold memCopy at hc ⊢
            rw [hsrc_eq]
            cases h0 : (cnt == 0) with
            | true =>
              simp only [h0, ↓reduceIte, Option.some.injEq] at hc ⊢
              subst hc; exact ⟨σ.st, rfl, rfl, hr.1, hr.2.1, rfl⟩
            | false =>
              simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc ⊢
              cases hmsrc : memSrc D cσ.st xs' cnt with
              | none => simp [hmsrc] at hc
              | some sp =>
                simp only [hmsrc] at hc ⊢
                by_cases h1 : regBase ≤ xd
                · simp only [h1, ↓reduceIte] at hc ⊢
                  rw [hr.2.1]
                  cases hrg : cσ.st.regs[(regLoc xd).1]? with
                  | none => simp [hrg] at hc
                  | some r =>
                    simp only [hrg] at hc ⊢
                    by_cases h2 : (regLoc xd).2 + cnt ≤ r.size
                    · simp only [h2, ↓reduceIte, Option.some.injEq] at hc ⊢
                      subst hc
                      exact ⟨_, rfl, rfl, hr.1, by simp [State.setReg, hr.2.1], rfl⟩
                    · simp only [h2, ↓reduceIte] at hc; cases hc
                · simp only [h1, ↓reduceIte] at hc ⊢
                  by_cases h2 : dataBase ≤ xd
                  · simp only [h2, ↓reduceIte] at hc; cases hc
                  · simp only [h2, ↓reduceIte, Option.some.injEq] at hc ⊢
                    subst hc
                    exact ⟨_, rfl, rfl, by simp [hr.1], hr.2.1, rfl⟩
          obtain ⟨st2, hmc2, henv2, hw2, hrg2, henv1⟩ := hmc
          exact step_rest (i0 := .memcpy d src cnt) _ { σ with st := st2 }
            (fun k => by
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              have hd' := evalAddr_rename hr hUdb hUdi hd
              have hs' := evalAddr_rename hr hUsb hUsi hs
              have hboth : ∀ (a1 a2 : Addr), evalAddr σ.st a1 = some xd → evalAddr σ.st a2 = some xs' →
                  (match evalAddr σ.st a1, evalAddr σ.st a2 with
                   | some xd1, some xs1 =>
                     match memCopy D σ.st xd1 xs1 cnt with
                     | some st' => execMod m D k (Validate.renameCopy base pfx exit ds rest) { st := st', nextReg := σ.nextReg }
                     | none => ModOut.err
                   | _, _ => ModOut.err) =
                  execMod m D k (Validate.renameCopy base pfx exit ds rest) { st := st2, nextReg := σ.nextReg } := by
                intro a1 a2 h1 h2; rw [h1, h2]; simp only [hmc2]
              apply hboth
              · rcases d with ⟨ab, ai, asc, aoff⟩
                cases ab <;> cases ai with
                | none => exact hd'
                | some ix => cases ix <;> exact hd'
              · rcases src with ⟨ab, ai, asc, aoff⟩
                cases ab <;> cases ai with
                | none => exact hs'
                | some ix => cases ix <;> exact hs')
            h ⟨hw2, hrg2, hr.2.2.1, fun id v' hUid hget => by rw [henv2]; rw [henv1] at hget; exact hr.2.2.2 id v' hUid hget⟩
            (fun y _ => by simp [henv2])
      | call ck ds' callee args =>
        cases ck with
        | extern => simp [execMod] at h; exact absurd h.symm ho
        | direct =>
          simp only [execMod] at h
          cases hf : m.findFunc? callee <;> cases ha : args.mapM (opnd cσ.st) <;>
            simp only [hf, ha] at h <;> try exact absurd h.symm ho
          rename_i fn vs
          split at h
          · next hlen =>
            have hUargs : ∀ a ∈ args, OpIn U a := fun a ha' => by
              cases a with
              | imm _ _ => trivial
              | «local» id =>
                apply hUi id
                simp only [Validate.readsOfI, List.mem_append]
                exact Or.inl (List.mem_filterMap.mpr ⟨.local id, ha', rfl⟩)
            have ha' := mapM_opnd_rename hr args vs hUargs ha
            have hUds' : ∀ d ∈ ds', U d := fun d hd => hUi d (by simp [Validate.writesOfI, hd])
            have hcst_eq : ({ st := { env := (fn.params.zip vs).foldl (fun acc (p, v) => acc.insert p v) {},
                                      world := σ.st.world, regs := σ.st.regs },
                              nextReg := σ.nextReg } : ModState) =
                { st := { env := (fn.params.zip vs).foldl (fun acc (p, v) => acc.insert p v) {},
                          world := cσ.st.world, regs := cσ.st.regs },
                  nextReg := cσ.nextReg } := by
              rw [hr.1, hr.2.1, hr.2.2.1]
            cases hcb : execMod m D n fn.body
                { st := { env := (fn.params.zip vs).foldl (fun acc (p, v) => acc.insert p v) {},
                          world := cσ.st.world, regs := cσ.st.regs },
                  nextReg := cσ.nextReg } with
            | ret rvs w' regs' nr' =>
              simp only [hcb] at h
              split at h
              · next hrlen =>
                have hbase_r : RenameRel base U
                    { st := { cσ.st with world := w', regs := regs' }, nextReg := nr' }
                    { st := { σ.st with world := w', regs := regs' }, nextReg := nr' } :=
                  ⟨rfl, rfl, rfl, hr.2.2.2⟩
                obtain ⟨hr1, hs1⟩ := setMany_rename ds' rvs
                  { st := { cσ.st with world := w', regs := regs' }, nextReg := nr' }
                  { st := { σ.st with world := w', regs := regs' }, nextReg := nr' }
                  σ hbase_r (fun _ _ => rfl) hUds'
                have hih := ih rest _ _ o h ho hr1 hUr hlabr
                have hstep : ∀ k, execMod m D (n + k + 1)
                    (Validate.renameCopy base pfx exit ds (.call .direct ds' callee args :: rest)) σ =
                    execMod m D (n + k) (Validate.renameCopy base pfx exit ds rest)
                      (ModState.setMany { st := { σ.st with world := w', regs := regs' }, nextReg := nr' }
                        (ds'.map (base + ·)) rvs) := by
                  intro k
                  simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod, hf]
                  rw [mapM_opnd_rename_fn hr hUargs ha _ (fun _ => rfl) (fun _ _ => rfl)]
                  simp only [List.length_map, hlen, ↓reduceIte, hcst_eq]
                  rw [execMod_mono m D n k _ _ (by rw [hcb]; simp), hcb]
                  simp only [hrlen, ↓reduceIte]
                cases o with
                | next cσ' =>
                  obtain ⟨k, σ', hk, hr', hs'⟩ := hih
                  exact ⟨n + k + 1, σ', by
                    rw [hstep k, show n + k = k + n by omega, execMod_mono m D k n _ _ (by rw [hk]; simp), hk],
                    hr', hs1.trans hs'⟩
                | br l cσ' =>
                  obtain ⟨k, σ', hk, hr', hs'⟩ := hih
                  exact ⟨n + k + 1, σ', by
                    rw [hstep k, show n + k = k + n by omega, execMod_mono m D k n _ _ (by rw [hk]; simp), hk],
                    hr', hs1.trans hs'⟩
                | ret rvs' w'' regs'' nr'' =>
                  intro hlen'
                  obtain ⟨k, σ', hk, hw'', hrg'', hnr'', hs'⟩ := hih hlen'
                  refine ⟨n + k + 1, σ', by
                    rw [hstep k, show n + k = k + n by omega, execMod_mono m D k n _ _ (by rw [hk]; simp), hk],
                    hw'', hrg'', hnr'', fun x hx => ?_⟩
                  rw [hs' x hx]
                  have hsm : ∀ (ds0 : List LocalId) (vs0 : List Nat) (s1 s2 : ModState),
                      (∀ y, (∀ id, U id → base + id ≠ y) → s2.st.env[y]? = s1.st.env[y]?) →
                      (s2.setMany ds0 vs0).st.env[x]? = (s1.setMany ds0 vs0).st.env[x]? := by
                    intro ds0
                    induction ds0 with
                    | nil => intro vs0 s1 s2 hs; exact hs x hx
                    | cons d0 ds0 ihd =>
                      intro vs0 s1 s2 hs
                      cases vs0 with
                      | nil => exact hs x hx
                      | cons v0 vs0 =>
                        apply ihd vs0 (s1.set d0 v0) (s2.set d0 v0)
                        intro y hy
                        simp only [ModState.set, State.set, treeMap_getElem?_insert_nat]
                        split
                        · rfl
                        · exact hs y hy
                  exact hsm ds rvs' σ _ hs1
                | trap r w'' =>
                  obtain ⟨k, hk⟩ := hih
                  exact ⟨n + k + 1, by
                    rw [hstep k, show n + k = k + n by omega, execMod_mono m D k n _ _ (by rw [hk]; simp), hk]⟩
                | err => trivial
              · exact absurd h.symm ho
            | next cσ' =>
              simp only [hcb] at h
              split at h
              · next hemp =>
                have hr1 : RenameRel base U
                    { st := { cσ.st with world := cσ'.st.world, regs := cσ'.st.regs }, nextReg := cσ'.nextReg }
                    { st := { σ.st with world := cσ'.st.world, regs := cσ'.st.regs }, nextReg := cσ'.nextReg } :=
                  ⟨rfl, rfl, rfl, hr.2.2.2⟩
                have hs1 : SameOutside U base σ
                    { st := { σ.st with world := cσ'.st.world, regs := cσ'.st.regs }, nextReg := cσ'.nextReg } :=
                  fun _ _ => rfl
                have hih := ih rest _ _ o h ho hr1 hUr hlabr
                have hstep : ∀ k, execMod m D (n + k + 1)
                    (Validate.renameCopy base pfx exit ds (.call .direct ds' callee args :: rest)) σ =
                    execMod m D (n + k) (Validate.renameCopy base pfx exit ds rest)
                      { st := { σ.st with world := cσ'.st.world, regs := cσ'.st.regs }, nextReg := cσ'.nextReg } := by
                  intro k
                  simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod, hf]
                  rw [mapM_opnd_rename_fn hr hUargs ha _ (fun _ => rfl) (fun _ _ => rfl)]
                  simp only [List.length_map, hlen, ↓reduceIte, hcst_eq]
                  rw [execMod_mono m D n k _ _ (by rw [hcb]; simp), hcb]
                  simp only [hemp, ↓reduceIte]
                cases o with
                | next cσ'' =>
                  obtain ⟨k, σ', hk, hr', hs'⟩ := hih
                  exact ⟨n + k + 1, σ', by
                    rw [hstep k, show n + k = k + n by omega, execMod_mono m D k n _ _ (by rw [hk]; simp), hk],
                    hr', hs1.trans hs'⟩
                | br l cσ'' =>
                  obtain ⟨k, σ', hk, hr', hs'⟩ := hih
                  exact ⟨n + k + 1, σ', by
                    rw [hstep k, show n + k = k + n by omega, execMod_mono m D k n _ _ (by rw [hk]; simp), hk],
                    hr', hs1.trans hs'⟩
                | ret rvs' w'' regs'' nr'' =>
                  intro hlen'
                  obtain ⟨k, σ', hk, hw'', hrg'', hnr'', hs'⟩ := hih hlen'
                  refine ⟨n + k + 1, σ', by
                    rw [hstep k, show n + k = k + n by omega, execMod_mono m D k n _ _ (by rw [hk]; simp), hk],
                    hw'', hrg'', hnr'', fun x hx => ?_⟩
                  rw [hs' x hx]
                  have hsm : ∀ (ds0 : List LocalId) (vs0 : List Nat) (s1 s2 : ModState),
                      (∀ y, (∀ id, U id → base + id ≠ y) → s2.st.env[y]? = s1.st.env[y]?) →
                      (s2.setMany ds0 vs0).st.env[x]? = (s1.setMany ds0 vs0).st.env[x]? := by
                    intro ds0
                    induction ds0 with
                    | nil => intro vs0 s1 s2 hs; exact hs x hx
                    | cons d0 ds0 ihd =>
                      intro vs0 s1 s2 hs
                      cases vs0 with
                      | nil => exact hs x hx
                      | cons v0 vs0 =>
                        apply ihd vs0 (s1.set d0 v0) (s2.set d0 v0)
                        intro y hy
                        simp only [ModState.set, State.set, treeMap_getElem?_insert_nat]
                        split
                        · rfl
                        · exact hs y hy
                  exact hsm ds rvs' σ _ hs1
                | trap r w'' =>
                  obtain ⟨k, hk⟩ := hih
                  exact ⟨n + k + 1, by
                    rw [hstep k, show n + k = k + n by omega, execMod_mono m D k n _ _ (by rw [hk]; simp), hk]⟩
                | err => trivial
              · exact absurd h.symm ho
            | trap r w' =>
              rw [hcb] at h; subst h
              refine ⟨n + 1, ?_⟩
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod, hf]
              rw [mapM_opnd_rename_fn hr hUargs ha _ (fun _ => rfl) (fun _ _ => rfl)]
              simp only [List.length_map, hlen, ↓reduceIte, hcst_eq, hcb]
            | br _ _ => rw [hcb] at h; exact absurd h.symm ho
            | err => rw [hcb] at h; exact absurd h.symm ho
          · exact absurd h.symm ho
      | assume c org =>
        simp only [execMod] at h
        cases hc : opnd cσ.st c with
        | none => simp only [hc] at h; exact absurd h.symm ho
        | some v =>
          simp only [hc] at h
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h
            have hUc : OpIn U c := by
              cases c with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
            exact step_rest (i0 := .assume c org) _ _
              (fun k => by
                simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
                cases c <;> simp_all [opnd, OpIn, hr.2.2.2])
              h hr (SameOutside.refl U base σ)
          · simp only [hv, ↓reduceIte] at h; exact absurd h.symm ho
      | ite c t e =>
        simp only [execMod] at h
        cases hc : opnd cσ.st c with
        | none => simp only [hc] at h; exact absurd h.symm ho
        | some v =>
          simp only [hc] at h
          have hUc : OpIn U c := by
            cases c with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
          have hUt : ∀ id ∈ Validate.readsOf t ++ Validate.writesOf t, U id := fun id hid => by
            apply hUi id; simp only [Validate.readsOfI, Validate.writesOfI, List.mem_append] at hid ⊢
            rcases hid with h1 | h1
            · exact Or.inl (Or.inl (Or.inr h1))
            · exact Or.inr (Or.inl h1)
          have hUe : ∀ id ∈ Validate.readsOf e ++ Validate.writesOf e, U id := fun id hid => by
            apply hUi id; simp only [Validate.readsOfI, Validate.writesOfI, List.mem_append] at hid ⊢
            rcases hid with h1 | h1
            · exact Or.inl (Or.inr h1)
            · exact Or.inr (Or.inr h1)
          have hUarm : ∀ id ∈ Validate.readsOf (if v ≠ 0 then t else e) ++ Validate.writesOf (if v ≠ 0 then t else e), U id := by
            by_cases hv : v ≠ 0
            · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]; exact hUt
            · simp only [hv, ↓reduceIte]; exact hUe
          have hlab_arm : ∀ l ∈ Validate.labelsOf (if v ≠ 0 then t else e), s!"{pfx}_{base}_{l}" ≠ exit := fun l hl => by
            apply hlabi l
            by_cases hv : v ≠ 0
            · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at hl; simp [Validate.labelsOfI, hl]
            · simp only [hv, ↓reduceIte] at hl; simp [Validate.labelsOfI, hl]
          have hcond_eq : (if v ≠ 0 then Validate.renameCopy base pfx exit ds t else Validate.renameCopy base pfx exit ds e) =
              Validate.renameCopy base pfx exit ds (if v ≠ 0 then t else e) := by split <;> rfl
          have hc_ren : ∀ (f : Operand → Operand), (∀ y, f (.local y) = .local (base + y)) →
              (∀ w n, f (.imm w n) = .imm w n) → opnd σ.st (f c) = some v :=
            fun f hf hi => opnd_rename_fn hr hUc hc f hf hi
          cases harm : execMod m D n (if v ≠ 0 then t else e) cσ with
          | err => simp only [harm] at h; exact absurd h.symm ho
          | next cσ1 =>
            simp only [harm] at h
            obtain ⟨k1, σ1, hk1, hr1, hs1⟩ := ih _ cσ σ _ harm (by simp) hr hUarm hlab_arm
            have hih := ih rest cσ1 σ1 o h ho hr1 hUr hlabr
            have hite_step : ∀ k2, execMod m D (k1 + k2 + 1)
                (Validate.renameCopy base pfx exit ds (.ite c t e :: rest)) σ =
                execMod m D (k1 + k2) (Validate.renameCopy base pfx exit ds rest) σ1 := by
              intro k2
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              cases c with
              | imm _ _ =>
                simp only [opnd] at hc ⊢; cases hc
                rw [hcond_eq, execMod_mono m D k1 k2 _ _ (by rw [hk1]; simp), hk1]
              | «local» id =>
                simp only [opnd, hr.2.2.2 id v hUc hc]
                rw [hcond_eq, execMod_mono m D k1 k2 _ _ (by rw [hk1]; simp), hk1]
            cases o with
            | next cσ' =>
              obtain ⟨k2, σ', hk2, hr', hs'⟩ := hih
              exact ⟨k1 + k2 + 1, σ', by
                rw [hite_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
                hr', hs1.trans hs'⟩
            | br l cσ' =>
              obtain ⟨k2, σ', hk2, hr', hs'⟩ := hih
              exact ⟨k1 + k2 + 1, σ', by
                rw [hite_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
                hr', hs1.trans hs'⟩
            | ret rvs w' regs' nr' =>
              intro hlen
              obtain ⟨k2, σ', hk2, hw', hrg', hnr', hs'⟩ := hih hlen
              exact ⟨k1 + k2 + 1, σ', by
                rw [hite_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
                hw', hrg', hnr', (sameOutside_setMany ds rvs σ σ1 hs1).trans hs'⟩
            | trap r w' =>
              obtain ⟨k2, hk2⟩ := hih
              exact ⟨k1 + k2 + 1, by
                rw [hite_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2]⟩
            | err => trivial
          | br l cσ1 =>
            simp only [harm] at h; subst h
            obtain ⟨k1, σ1, hk1, hr1, hs1⟩ := ih _ cσ σ _ harm (by simp) hr hUarm hlab_arm
            refine ⟨k1 + 1, σ1, ?_, hr1, hs1⟩
            simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
            cases c with
            | imm _ _ => simp only [opnd] at hc ⊢; cases hc; rw [hcond_eq, hk1]
            | «local» id => simp only [opnd, hr.2.2.2 id v hUc hc]; rw [hcond_eq, hk1]
          | ret rvs w' regs' nr' =>
            simp only [harm] at h; subst h
            intro hlen
            obtain ⟨k1, σ1, hk1, hw', hrg', hnr', hs1⟩ := ih _ cσ σ _ harm (by simp) hr hUarm hlab_arm hlen
            refine ⟨k1 + 1, σ1, ?_, hw', hrg', hnr', hs1⟩
            simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
            cases c with
            | imm _ _ => simp only [opnd] at hc ⊢; cases hc; rw [hcond_eq, hk1]
            | «local» id => simp only [opnd, hr.2.2.2 id v hUc hc]; rw [hcond_eq, hk1]
          | trap r w' =>
            simp only [harm] at h; subst h
            obtain ⟨k1, hk1⟩ := ih _ cσ σ _ harm (by simp) hr hUarm hlab_arm
            refine ⟨k1 + 1, ?_⟩
            simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
            cases c with
            | imm _ _ => simp only [opnd] at hc ⊢; cases hc; rw [hcond_eq, hk1]
            | «local» id => simp only [opnd, hr.2.2.2 id v hUc hc]; rw [hcond_eq, hk1]
      | switch c w as d =>
        simp only [execMod] at h
        cases hc : opnd cσ.st c with
        | none => simp only [hc] at h; exact absurd h.symm ho
        | some v =>
          simp only [hc] at h
          have hUc : OpIn U c := by
            cases c with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
          have hUarm : ∀ id ∈ Validate.readsOf (Inst.pick v as d) ++ Validate.writesOf (Inst.pick v as d), U id := fun id hid => by
            apply hUi id
            simp only [List.mem_append] at hid
            rcases hid with h1 | h1
            · rcases Validate.pick_reads h1 with h2 | h2 <;> simp [Validate.readsOfI, Validate.writesOfI, h2]
            · rcases Validate.pick_writes h1 with h2 | h2 <;> simp [Validate.readsOfI, Validate.writesOfI, h2]
          have hlab_arm : ∀ l ∈ Validate.labelsOf (Inst.pick v as d), s!"{pfx}_{base}_{l}" ≠ exit := fun l hl => by
            apply hlabi l
            rcases Validate.pick_labels hl with h2 | h2 <;> simp [Validate.labelsOfI, h2]
          have hcond_eq : Inst.pick v (Validate.renameCopyA base pfx exit ds as) (Validate.renameCopy base pfx exit ds d) =
              Validate.renameCopy base pfx exit ds (Inst.pick v as d) := Validate.renameCopy_pick base pfx exit ds v as d
          have hc_ren : ∀ (f : Operand → Operand), (∀ y, f (.local y) = .local (base + y)) →
              (∀ w n, f (.imm w n) = .imm w n) → opnd σ.st (f c) = some v :=
            fun f hf hi => opnd_rename_fn hr hUc hc f hf hi
          cases harm : execMod m D n (Inst.pick v as d) cσ with
          | err => simp only [harm] at h; exact absurd h.symm ho
          | next cσ1 =>
            simp only [harm] at h
            obtain ⟨k1, σ1, hk1, hr1, hs1⟩ := ih _ cσ σ _ harm (by simp) hr hUarm hlab_arm
            have hih := ih rest cσ1 σ1 o h ho hr1 hUr hlabr
            have hite_step : ∀ k2, execMod m D (k1 + k2 + 1)
                (Validate.renameCopy base pfx exit ds (.switch c w as d :: rest)) σ =
                execMod m D (k1 + k2) (Validate.renameCopy base pfx exit ds rest) σ1 := by
              intro k2
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              cases c with
              | imm _ _ =>
                simp only [opnd] at hc ⊢; cases hc
                rw [hcond_eq, execMod_mono m D k1 k2 _ _ (by rw [hk1]; simp), hk1]
              | «local» id =>
                simp only [opnd, hr.2.2.2 id v hUc hc]
                rw [hcond_eq, execMod_mono m D k1 k2 _ _ (by rw [hk1]; simp), hk1]
            cases o with
            | next cσ' =>
              obtain ⟨k2, σ', hk2, hr', hs'⟩ := hih
              exact ⟨k1 + k2 + 1, σ', by
                rw [hite_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
                hr', hs1.trans hs'⟩
            | br l cσ' =>
              obtain ⟨k2, σ', hk2, hr', hs'⟩ := hih
              exact ⟨k1 + k2 + 1, σ', by
                rw [hite_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
                hr', hs1.trans hs'⟩
            | ret rvs w' regs' nr' =>
              intro hlen
              obtain ⟨k2, σ', hk2, hw', hrg', hnr', hs'⟩ := hih hlen
              exact ⟨k1 + k2 + 1, σ', by
                rw [hite_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
                hw', hrg', hnr', (sameOutside_setMany ds rvs σ σ1 hs1).trans hs'⟩
            | trap r w' =>
              obtain ⟨k2, hk2⟩ := hih
              exact ⟨k1 + k2 + 1, by
                rw [hite_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2]⟩
            | err => trivial
          | br l cσ1 =>
            simp only [harm] at h; subst h
            obtain ⟨k1, σ1, hk1, hr1, hs1⟩ := ih _ cσ σ _ harm (by simp) hr hUarm hlab_arm
            refine ⟨k1 + 1, σ1, ?_, hr1, hs1⟩
            simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
            cases c with
            | imm _ _ => simp only [opnd] at hc ⊢; cases hc; rw [hcond_eq, hk1]
            | «local» id => simp only [opnd, hr.2.2.2 id v hUc hc]; rw [hcond_eq, hk1]
          | ret rvs w' regs' nr' =>
            simp only [harm] at h; subst h
            intro hlen
            obtain ⟨k1, σ1, hk1, hw', hrg', hnr', hs1⟩ := ih _ cσ σ _ harm (by simp) hr hUarm hlab_arm hlen
            refine ⟨k1 + 1, σ1, ?_, hw', hrg', hnr', hs1⟩
            simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
            cases c with
            | imm _ _ => simp only [opnd] at hc ⊢; cases hc; rw [hcond_eq, hk1]
            | «local» id => simp only [opnd, hr.2.2.2 id v hUc hc]; rw [hcond_eq, hk1]
          | trap r w' =>
            simp only [harm] at h; subst h
            obtain ⟨k1, hk1⟩ := ih _ cσ σ _ harm (by simp) hr hUarm hlab_arm
            refine ⟨k1 + 1, ?_⟩
            simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
            cases c with
            | imm _ _ => simp only [opnd] at hc ⊢; cases hc; rw [hcond_eq, hk1]
            | «local» id => simp only [opnd, hr.2.2.2 id v hUc hc]; rw [hcond_eq, hk1]
      | block l body =>
        simp only [execMod] at h
        have hUb : ∀ id ∈ Validate.readsOf body ++ Validate.writesOf body, U id := hUi
        have hlab_b : ∀ l' ∈ Validate.labelsOf body, s!"{pfx}_{base}_{l'}" ≠ exit := fun l' hl' =>
          hlabi l' (by simp [Validate.labelsOfI, hl'])
        have hlab_l : s!"{pfx}_{base}_{l}" ≠ exit := hlabi l (by simp [Validate.labelsOfI])
        cases hb : execMod m D n body cσ with
        | err => rw [hb] at h; exact absurd h.symm ho
        | next cσ1 =>
          rw [hb] at h
          obtain ⟨k1, σ1, hk1, hr1, hs1⟩ := ih body cσ σ _ hb (by simp) hr hUb hlab_b
          have hih := ih rest cσ1 σ1 o h ho hr1 hUr hlabr
          have hblk_step : ∀ k2, execMod m D (k1 + k2 + 1)
              (Validate.renameCopy base pfx exit ds (.block l body :: rest)) σ =
              execMod m D (k1 + k2) (Validate.renameCopy base pfx exit ds rest) σ1 := by
            intro k2
            simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
            rw [execMod_mono m D k1 k2 _ _ (by rw [hk1]; simp), hk1]
          cases o with
          | next cσ' =>
            obtain ⟨k2, σ', hk2, hr', hs'⟩ := hih
            exact ⟨k1 + k2 + 1, σ', by
              rw [hblk_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
              hr', hs1.trans hs'⟩
          | br l' cσ' =>
            obtain ⟨k2, σ', hk2, hr', hs'⟩ := hih
            exact ⟨k1 + k2 + 1, σ', by
              rw [hblk_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
              hr', hs1.trans hs'⟩
          | ret rvs w' regs' nr' =>
            intro hlen
            obtain ⟨k2, σ', hk2, hw', hrg', hnr', hs'⟩ := hih hlen
            refine ⟨k1 + k2 + 1, σ', by
              rw [hblk_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
              hw', hrg', hnr', fun x hx => ?_⟩
            rw [hs' x hx]
            have hsm : ∀ (ds0 : List LocalId) (vs0 : List Nat) (s1 s2 : ModState),
                (∀ y, (∀ id, U id → base + id ≠ y) → s2.st.env[y]? = s1.st.env[y]?) →
                (s2.setMany ds0 vs0).st.env[x]? = (s1.setMany ds0 vs0).st.env[x]? := by
              intro ds0; induction ds0 with
              | nil => intro vs0 s1 s2 hs; exact hs x hx
              | cons d0 ds0 ihd =>
                intro vs0 s1 s2 hs; cases vs0 with
                | nil => exact hs x hx
                | cons v0 vs0 =>
                  apply ihd vs0 (s1.set d0 v0) (s2.set d0 v0); intro y hy
                  simp only [ModState.set, State.set, treeMap_getElem?_insert_nat]
                  split
                  · rfl
                  · exact hs y hy
            exact hsm ds rvs σ σ1 hs1
          | trap r w' =>
            obtain ⟨k2, hk2⟩ := hih
            exact ⟨k1 + k2 + 1, by
              rw [hblk_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2]⟩
          | err => trivial
        | br l' cσ1 =>
          rw [hb] at h
          obtain ⟨k1, σ1, hk1, hr1, hs1⟩ := ih body cσ σ _ hb (by simp) hr hUb hlab_b
          by_cases hl : l' = l
          · subst hl; simp only [↓reduceIte] at h
            have hih := ih rest cσ1 σ1 o h ho hr1 hUr hlabr
            have hblk_step : ∀ k2, execMod m D (k1 + k2 + 1)
                (Validate.renameCopy base pfx exit ds (.block l' body :: rest)) σ =
                execMod m D (k1 + k2) (Validate.renameCopy base pfx exit ds rest) σ1 := by
              intro k2
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              rw [execMod_mono m D k1 k2 _ _ (by rw [hk1]; simp), hk1]
              simp only [↓reduceIte]
            cases o with
            | next cσ' =>
              obtain ⟨k2, σ', hk2, hr', hs'⟩ := hih
              exact ⟨k1 + k2 + 1, σ', by
                rw [hblk_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
                hr', hs1.trans hs'⟩
            | br l2 cσ' =>
              obtain ⟨k2, σ', hk2, hr', hs'⟩ := hih
              exact ⟨k1 + k2 + 1, σ', by
                rw [hblk_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
                hr', hs1.trans hs'⟩
            | ret rvs w' regs' nr' =>
              intro hlen
              obtain ⟨k2, σ', hk2, hw', hrg', hnr', hs'⟩ := hih hlen
              refine ⟨k1 + k2 + 1, σ', by
                rw [hblk_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
                hw', hrg', hnr', fun x hx => ?_⟩
              rw [hs' x hx]
              have hsm : ∀ (ds0 : List LocalId) (vs0 : List Nat) (s1 s2 : ModState),
                  (∀ y, (∀ id, U id → base + id ≠ y) → s2.st.env[y]? = s1.st.env[y]?) →
                  (s2.setMany ds0 vs0).st.env[x]? = (s1.setMany ds0 vs0).st.env[x]? := by
                intro ds0; induction ds0 with
                | nil => intro vs0 s1 s2 hs; exact hs x hx
                | cons d0 ds0 ihd =>
                  intro vs0 s1 s2 hs; cases vs0 with
                  | nil => exact hs x hx
                  | cons v0 vs0 =>
                    apply ihd vs0 (s1.set d0 v0) (s2.set d0 v0); intro y hy
                    simp only [ModState.set, State.set, treeMap_getElem?_insert_nat]
                    split
                    · rfl
                    · exact hs y hy
              exact hsm ds rvs σ σ1 hs1
            | trap r w' =>
              obtain ⟨k2, hk2⟩ := hih
              exact ⟨k1 + k2 + 1, by
                rw [hblk_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2]⟩
            | err => trivial
          · simp only [hl, ↓reduceIte] at h; subst h
            have hne : s!"{pfx}_{base}_{l'}" ≠ s!"{pfx}_{base}_{l}" := fun he => hl (prefix_label_inj pfx base l' l he)
            refine ⟨k1 + 1, σ1, ?_, hr1, hs1⟩
            simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod, hk1, hne, ↓reduceIte]
        | ret rvs w' regs' nr' =>
          rw [hb] at h; subst h
          intro hlen
          obtain ⟨k1, σ1, hk1, hw', hrg', hnr', hs1⟩ := ih body cσ σ _ hb (by simp) hr hUb hlab_b hlen
          have hne : exit ≠ s!"{pfx}_{base}_{l}" := hlab_l.symm
          refine ⟨k1 + 1, σ1, ?_, hw', hrg', hnr', hs1⟩
          simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod, hk1, hne, ↓reduceIte]
        | trap r w' =>
          rw [hb] at h; subst h
          obtain ⟨k1, hk1⟩ := ih body cσ σ _ hb (by simp) hr hUb hlab_b
          refine ⟨k1 + 1, ?_⟩
          simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod, hk1]
      | loop l body =>
        simp only [execMod] at h
        have hUb : ∀ id ∈ Validate.readsOf body ++ Validate.writesOf body, U id := hUi
        have hlab_b : ∀ l' ∈ Validate.labelsOf body, s!"{pfx}_{base}_{l'}" ≠ exit := fun l' hl' =>
          hlabi l' (by simp [Validate.labelsOfI, hl'])
        have hlab_l : s!"{pfx}_{base}_{l}" ≠ exit := hlabi l (by simp [Validate.labelsOfI])
        cases hb : execMod m D n body cσ with
        | err => rw [hb] at h; exact absurd h.symm ho
        | next cσ1 =>
          rw [hb] at h
          obtain ⟨k1, σ1, hk1, hr1, hs1⟩ := ih body cσ σ _ hb (by simp) hr hUb hlab_b
          have hih := ih rest cσ1 σ1 o h ho hr1 hUr hlabr
          have hlp_step : ∀ k2, execMod m D (k1 + k2 + 1)
              (Validate.renameCopy base pfx exit ds (.loop l body :: rest)) σ =
              execMod m D (k1 + k2) (Validate.renameCopy base pfx exit ds rest) σ1 := by
            intro k2
            simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
            rw [execMod_mono m D k1 k2 _ _ (by rw [hk1]; simp), hk1]
          cases o with
          | next cσ' =>
            obtain ⟨k2, σ', hk2, hr', hs'⟩ := hih
            exact ⟨k1 + k2 + 1, σ', by
              rw [hlp_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
              hr', hs1.trans hs'⟩
          | br l' cσ' =>
            obtain ⟨k2, σ', hk2, hr', hs'⟩ := hih
            exact ⟨k1 + k2 + 1, σ', by
              rw [hlp_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
              hr', hs1.trans hs'⟩
          | ret rvs w' regs' nr' =>
            intro hlen
            obtain ⟨k2, σ', hk2, hw', hrg', hnr', hs'⟩ := hih hlen
            refine ⟨k1 + k2 + 1, σ', by
              rw [hlp_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
              hw', hrg', hnr', fun x hx => ?_⟩
            rw [hs' x hx]
            have hsm : ∀ (ds0 : List LocalId) (vs0 : List Nat) (s1 s2 : ModState),
                (∀ y, (∀ id, U id → base + id ≠ y) → s2.st.env[y]? = s1.st.env[y]?) →
                (s2.setMany ds0 vs0).st.env[x]? = (s1.setMany ds0 vs0).st.env[x]? := by
              intro ds0; induction ds0 with
              | nil => intro vs0 s1 s2 hs; exact hs x hx
              | cons d0 ds0 ihd =>
                intro vs0 s1 s2 hs; cases vs0 with
                | nil => exact hs x hx
                | cons v0 vs0 =>
                  apply ihd vs0 (s1.set d0 v0) (s2.set d0 v0); intro y hy
                  simp only [ModState.set, State.set, treeMap_getElem?_insert_nat]
                  split
                  · rfl
                  · exact hs y hy
            exact hsm ds rvs σ σ1 hs1
          | trap r w' =>
            obtain ⟨k2, hk2⟩ := hih
            exact ⟨k1 + k2 + 1, by
              rw [hlp_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2]⟩
          | err => trivial
        | br l' cσ1 =>
          rw [hb] at h
          obtain ⟨k1, σ1, hk1, hr1, hs1⟩ := ih body cσ σ _ hb (by simp) hr hUb hlab_b
          by_cases hl : l' = l
          · subst hl; simp only [↓reduceIte] at h
            have hih := ih (.loop l' body :: rest) cσ1 σ1 o h ho hr1 hU hlab
            have hlp_step : ∀ k2, execMod m D (k1 + k2 + 1)
                (Validate.renameCopy base pfx exit ds (.loop l' body :: rest)) σ =
                execMod m D (k1 + k2) (Validate.renameCopy base pfx exit ds (.loop l' body :: rest)) σ1 := by
              intro k2
              simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
              rw [execMod_mono m D k1 k2 _ _ (by rw [hk1]; simp), hk1]
              simp only [↓reduceIte]
            cases o with
            | next cσ' =>
              obtain ⟨k2, σ', hk2, hr', hs'⟩ := hih
              exact ⟨k1 + k2 + 1, σ', by
                rw [hlp_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
                hr', hs1.trans hs'⟩
            | br l2 cσ' =>
              obtain ⟨k2, σ', hk2, hr', hs'⟩ := hih
              exact ⟨k1 + k2 + 1, σ', by
                rw [hlp_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
                hr', hs1.trans hs'⟩
            | ret rvs w' regs' nr' =>
              intro hlen
              obtain ⟨k2, σ', hk2, hw', hrg', hnr', hs'⟩ := hih hlen
              refine ⟨k1 + k2 + 1, σ', by
                rw [hlp_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2],
                hw', hrg', hnr', fun x hx => ?_⟩
              rw [hs' x hx]
              have hsm : ∀ (ds0 : List LocalId) (vs0 : List Nat) (s1 s2 : ModState),
                  (∀ y, (∀ id, U id → base + id ≠ y) → s2.st.env[y]? = s1.st.env[y]?) →
                  (s2.setMany ds0 vs0).st.env[x]? = (s1.setMany ds0 vs0).st.env[x]? := by
                intro ds0; induction ds0 with
                | nil => intro vs0 s1 s2 hs; exact hs x hx
                | cons d0 ds0 ihd =>
                  intro vs0 s1 s2 hs; cases vs0 with
                  | nil => exact hs x hx
                  | cons v0 vs0 =>
                    apply ihd vs0 (s1.set d0 v0) (s2.set d0 v0); intro y hy
                    simp only [ModState.set, State.set, treeMap_getElem?_insert_nat]
                    split
                    · rfl
                    · exact hs y hy
              exact hsm ds rvs σ σ1 hs1
            | trap r w' =>
              obtain ⟨k2, hk2⟩ := hih
              exact ⟨k1 + k2 + 1, by
                rw [hlp_step k2, show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; simp), hk2]⟩
            | err => trivial
          · simp only [hl, ↓reduceIte] at h; subst h
            have hne : s!"{pfx}_{base}_{l'}" ≠ s!"{pfx}_{base}_{l}" := fun he => hl (prefix_label_inj pfx base l' l he)
            refine ⟨k1 + 1, σ1, ?_, hr1, hs1⟩
            simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod, hk1, hne, ↓reduceIte]
        | ret rvs w' regs' nr' =>
          rw [hb] at h; subst h
          intro hlen
          obtain ⟨k1, σ1, hk1, hw', hrg', hnr', hs1⟩ := ih body cσ σ _ hb (by simp) hr hUb hlab_b hlen
          have hne : exit ≠ s!"{pfx}_{base}_{l}" := hlab_l.symm
          refine ⟨k1 + 1, σ1, ?_, hw', hrg', hnr', hs1⟩
          simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod, hk1, hne, ↓reduceIte]
        | trap r w' =>
          rw [hb] at h; subst h
          obtain ⟨k1, hk1⟩ := ih body cσ σ _ hb (by simp) hr hUb hlab_b
          refine ⟨k1 + 1, ?_⟩
          simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod, hk1]
      | br l =>
        simp only [execMod] at h; subst h
        exact ⟨1, σ, rfl, hr, SameOutside.refl U base σ⟩
      | brIf c l =>
        simp only [execMod] at h
        cases hc : opnd cσ.st c with
        | none => rw [hc] at h; exact absurd h.symm ho
        | some v =>
          rw [hc] at h
          have hUc : OpIn U c := by
            cases c with | imm _ _ => trivial | «local» id => exact hUi id (by simp [Validate.readsOfI])
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h; subst h
            refine ⟨1, σ, ?_, hr, SameOutside.refl U base σ⟩
            simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
            cases c <;> simp_all [opnd, OpIn, hr.2.2.2]
          · simp only [hv, ↓reduceIte] at h
            exact step_rest (i0 := .brIf c l) _ _
              (fun k => by
                simp only [Validate.renameCopy, Validate.renameCopyI, List.singleton_append, execMod]
                cases c <;> simp_all [opnd, OpIn, hr.2.2.2])
              h hr (SameOutside.refl U base σ)
      | ret vs =>
        simp only [execMod] at h
        cases hv : vs.mapM (opnd cσ.st) with
        | none => rw [hv] at h; exact absurd h.symm ho
        | some rvs =>
          rw [hv] at h; subst h
          intro hlen
          have hUvs : ∀ a ∈ vs, OpIn U a := fun a ha => by
            cases a with
            | imm _ _ => trivial
            | «local» id =>
              apply hUi id
              simp only [Validate.readsOfI, List.mem_append]
              exact Or.inl (List.mem_filterMap.mpr ⟨.local id, ha, rfl⟩)
          have hmv := execMod_movs_br m D base exit U ds vs rvs cσ σ hr hds hUvs hv hlen.symm
          have hret : execMod m D ((ds.length + 1) + 0)
              (Validate.renameCopy base pfx exit ds (.ret vs :: rest)) σ =
              .br exit (σ.setMany ds rvs) := by
            change execMod m D ((ds.length + 1) + 0)
              (((ds.zip vs).map (fun (d, x) => Inst.mov d (renameOp base x)) ++ [.br exit]) ++
                Validate.renameCopy base pfx exit ds rest) σ = _
            exact execMod_append_ge m D (ds.length + 1) 0 _ _ σ _ (by rw [hmv]; simp)
              (by rw [hmv]; rfl) (by simp)
          have hset_w : ∀ (ds0 : List LocalId) (vs0 : List Nat) (s0 : ModState),
              (s0.setMany ds0 vs0).st.world = s0.st.world ∧
              (s0.setMany ds0 vs0).st.regs = s0.st.regs ∧
              (s0.setMany ds0 vs0).nextReg = s0.nextReg := by
            intro ds0; induction ds0 with
            | nil => intro _ _; exact ⟨rfl, rfl, rfl⟩
            | cons d0 ds0 ihd =>
              intro vs0 s0; cases vs0 with
              | nil => exact ⟨rfl, rfl, rfl⟩
              | cons v0 vs0 => exact ihd vs0 (s0.set d0 v0)
          obtain ⟨hw', hrg', hnr'⟩ := hset_w ds rvs σ
          exact ⟨(ds.length + 1) + 0, σ.setMany ds rvs, hret,
            hw'.trans hr.1, hrg'.trans hr.2.1, hnr'.trans hr.2.2.1,
            SameOutside.refl U base _⟩
      | trap r k =>
        simp only [execMod] at h; subst h
        exact ⟨1, by simp [Validate.renameCopy, Validate.renameCopyI, execMod, hr.1]⟩
      | _ => simp [execMod] at h; exact absurd h.symm ho

/-! ## End-to-end soundness of `Validate.replayL` and `Validate.expandInlined` -/

theorem thenKMod_succ (m : Module) (D : DataEnv) (n : Nat) (ys : List Inst) (r : ModOut)
    (h : thenKMod m D n ys r ≠ .err) :
    thenKMod m D n ys r = thenKMod m D (n + 1) ys r := by
  cases r with
  | next σ' => exact (execMod_mono m D n 1 ys σ' h).symm
  | _ => rfl

theorem execMod_append_le (m : Module) (D : DataEnv) :
    ∀ (n : Nat) (xs ys : List Inst) (σ : ModState),
      execMod m D n (xs ++ ys) σ ≠ .err →
      execMod m D n (xs ++ ys) σ = thenKMod m D n ys (execMod m D n xs σ) := by
  intro n
  induction n with
  | zero => intro xs ys σ h; simp [execMod] at h
  | succ n ih =>
    intro xs ys σ h
    cases xs with
    | nil => simp [execMod, thenKMod]
    | cons i xs =>
      have rest : ∀ σ', execMod m D n (xs ++ ys) σ' ≠ .err →
          execMod m D n (xs ++ ys) σ' = thenKMod m D (n + 1) ys (execMod m D n xs σ') := by
        intro σ' h'
        have e := ih xs ys σ' h'
        rw [e]; exact thenKMod_succ m D n ys _ (by rw [← e]; exact h')
      simp only [List.cons_append] at h ⊢
      cases i with
      | bin d op w a b =>
        simp only [execMod] at h ⊢
        cases ha : opnd σ.st a <;> cases hb : opnd σ.st b <;> simp only [ha, hb] at h ⊢ <;>
          first | rfl | exact rest _ h
      | not d w a | zext d _ _ a | trunc d _ _ a | sext d _ _ a | mov d a =>
        simp only [execMod] at h ⊢
        cases ha : opnd σ.st a <;> simp only [ha] at h ⊢ <;> first | rfl | exact rest _ h
      | select d ty c a b =>
        simp only [execMod] at h ⊢
        cases hc : opnd σ.st c <;> cases ha : opnd σ.st a <;> cases hb : opnd σ.st b <;>
          simp only [hc, ha, hb] at h ⊢ <;> first | rfl | exact rest _ h
      | alloca d sz al =>
        simp only [execMod] at h ⊢
        split at h
        · next hc => simp only [hc, ↓reduceIte]; exact rest _ h
        · exact absurd rfl h
      | dataAddr d seg => exact rest _ h
      | addr d a =>
        simp only [execMod] at h ⊢
        cases ha : evalAddr σ.st a <;> simp only [ha] at h ⊢ <;> first | rfl | exact rest _ h
      | load d w a =>
        simp only [execMod] at h ⊢
        cases ha : evalAddr σ.st a with
        | none => rfl
        | some x =>
          simp only [ha] at h ⊢
          cases hl : memLoad D σ.st x w <;> simp only [hl] at h ⊢ <;> first | rfl | exact rest _ h
      | store w a v =>
        simp only [execMod] at h ⊢
        cases ha : evalAddr σ.st a <;> cases hv : opnd σ.st v <;> simp only [ha, hv] at h ⊢ <;> try rfl
        rename_i x val
        cases hs : memStore σ.st x w val <;> simp only [hs] at h ⊢ <;> first | rfl | exact rest _ h
      | memset a byte cnt =>
        simp only [execMod] at h ⊢
        cases ha : evalAddr σ.st a with
        | none => rfl
        | some x =>
          simp only [ha] at h ⊢
          cases hs : memSet σ.st x (UInt8.ofNat byte) cnt <;> simp only [hs] at h ⊢ <;>
            first | rfl | exact rest _ h
      | memcpy d src cnt =>
        simp only [execMod] at h ⊢
        cases hd : evalAddr σ.st d <;> cases hs : evalAddr σ.st src <;> simp only [hd, hs] at h ⊢ <;> try rfl
        rename_i xd xs'
        cases hc : memCopy D σ.st xd xs' cnt <;> simp only [hc] at h ⊢ <;> first | rfl | exact rest _ h
      | call ck ds callee args =>
        cases ck with
        | extern => simp [execMod] at h
        | direct =>
          simp only [execMod] at h ⊢
          cases hf : m.findFunc? callee <;> cases ha : args.mapM (opnd σ.st) <;>
            simp only [hf, ha] at h ⊢ <;> try rfl
          rename_i fn vs
          split at h
          · next hlen =>
            simp only [hlen, ↓reduceIte]
            cases hx : execMod m D n fn.body
                { st := { env := (fn.params.zip vs).foldl (fun acc (p, v) => acc.insert p v) {},
                          world := σ.st.world, regs := σ.st.regs },
                  nextReg := σ.nextReg } with
            | ret rvs w' regs' nr' =>
              simp only [hx] at h ⊢
              split at h
              · next hl => simp only [hl, ↓reduceIte]; exact rest _ h
              · exact absurd rfl h
            | next cσ' =>
              simp only [hx] at h ⊢
              split at h
              · next hl => simp only [hl, ↓reduceIte]; exact rest _ h
              · exact absurd rfl h
            | trap r w' => simp [hx, thenKMod]
            | br l cσ' => simp [hx] at h
            | err => simp [hx] at h
          · exact absurd rfl h
      | assume c org =>
        simp only [execMod] at h ⊢
        cases hc : opnd σ.st c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h ⊢; exact rest _ h
          · simp only [hv, ↓reduceIte]; rfl
      | ite c t e =>
        simp only [execMod] at h ⊢
        cases hc : opnd σ.st c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          cases hx : execMod m D n (if v ≠ 0 then t else e) σ <;> simp only [hx] at h ⊢ <;>
            first | rfl | exact rest _ h
      | switch c w as d =>
        simp only [execMod] at h ⊢
        cases hc : opnd σ.st c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          cases hx : execMod m D n (Inst.pick v as d) σ <;> simp only [hx] at h ⊢ <;>
            first | rfl | exact rest _ h
      | block l body =>
        simp only [execMod] at h ⊢
        cases hx : execMod m D n body σ with
        | next σ' => simp only [hx] at h ⊢; exact rest _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h ⊢; exact rest _ h
          · simp only [hl, ↓reduceIte]; rfl
        | _ => rfl
      | loop l body =>
        simp only [execMod] at h ⊢
        cases hx : execMod m D n body σ with
        | next σ' => simp only [hx] at h ⊢; exact rest _ h
        | br l' σ' =>
          simp only [hx] at h ⊢
          by_cases hl : l' = l
          · simp only [hl, ↓reduceIte] at h ⊢
            have := ih (Inst.loop l body :: xs) ys σ' (by simpa using h)
            simp only [List.cons_append] at this
            rw [this]; exact thenKMod_succ m D n ys _ (by rw [← this]; exact h)
          · simp only [hl, ↓reduceIte]; rfl
        | _ => rfl
      | brIf c l =>
        simp only [execMod] at h ⊢
        cases hc : opnd σ.st c with
        | none => rfl
        | some v =>
          simp only [hc] at h ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
          · simp only [hv, ↓reduceIte] at h ⊢; exact rest _ h
      | ret vs => simp only [execMod]; cases vs.mapM (opnd σ.st) <;> rfl
      | trap r k => rfl
      | br l => rfl
      | _ => simp [execMod] at h

/-- Two module states agree on world, regions, nextReg, and all locals satisfying `S`. -/
def AgreeOn (S : LocalId → Prop) (σ1 σ2 : ModState) : Prop :=
  σ1.st.world = σ2.st.world ∧ σ1.st.regs = σ2.st.regs ∧ σ1.nextReg = σ2.nextReg ∧
  ∀ x, S x → σ2.st.env[x]? = σ1.st.env[x]?

theorem AgreeOn.refl (S : LocalId → Prop) (σ : ModState) : AgreeOn S σ σ :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem AgreeOn.symm {S : LocalId → Prop} {σ1 σ2 : ModState} (h : AgreeOn S σ1 σ2) :
    AgreeOn S σ2 σ1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, fun x hx => (h.2.2.2 x hx).symm⟩

theorem AgreeOn.trans {S : LocalId → Prop} {σ1 σ2 σ3 : ModState}
    (h1 : AgreeOn S σ1 σ2) (h2 : AgreeOn S σ2 σ3) : AgreeOn S σ1 σ3 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
   fun x hx => (h2.2.2.2 x hx).trans (h1.2.2.2 x hx)⟩

theorem AgreeOn.mono {S1 S2 : LocalId → Prop} {σ1 σ2 : ModState}
    (hsub : ∀ x, S1 x → S2 x) (h : AgreeOn S2 σ1 σ2) : AgreeOn S1 σ1 σ2 :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx => h.2.2.2 x (hsub x hx)⟩

/-- Outcome agreement on locals satisfying `S`. -/
def ModOutRel (S : LocalId → Prop) : ModOut → ModOut → Prop
  | .next σ1, .next σ2 => AgreeOn S σ1 σ2
  | .br l1 σ1, .br l2 σ2 => l1 = l2 ∧ AgreeOn S σ1 σ2
  | .ret vs1 w1 r1 nr1, .ret vs2 w2 r2 nr2 => vs1 = vs2 ∧ w1 = w2 ∧ r1 = r2 ∧ nr1 = nr2
  | .trap r1 w1, .trap r2 w2 => r1 = r2 ∧ w1 = w2
  | _, _ => False

theorem ModOutRel.mono {S1 S2 : LocalId → Prop} {o1 o2 : ModOut}
    (hsub : ∀ x, S1 x → S2 x) (h : ModOutRel S2 o1 o2) : ModOutRel S1 o1 o2 := by
  cases o1 with
  | next σ1 =>
    cases o2 with
    | next σ2 => exact AgreeOn.mono hsub h
    | _ => exact h
  | br l1 σ1 =>
    cases o2 with
    | br l2 σ2 => exact ⟨h.1, AgreeOn.mono hsub h.2⟩
    | _ => exact h
  | ret vs1 w1 r1 nr1 =>
    cases o2 with
    | ret vs2 w2 r2 nr2 => exact h
    | _ => exact h
  | trap r1 w1 =>
    cases o2 with
    | trap r2 w2 => exact h
    | _ => exact h
  | err => cases o2 <;> exact h

private theorem opnd_agreeOn {S : LocalId → Prop} {σ1 σ2 : ModState}
    (h : AgreeOn S σ1 σ2) {a : Operand} (ha : OpIn S a) :
    opnd σ2.st a = opnd σ1.st a := by
  cases a with
  | imm _ _ => rfl
  | «local» id => exact h.2.2.2 id ha

private theorem evalAddr_agreeOn {S : LocalId → Prop} {σ1 σ2 : ModState}
    (h : AgreeOn S σ1 σ2) {a : Addr} (hb : OpIn S a.base)
    (hi : match a.index with | some ix => OpIn S ix | none => True) :
    evalAddr σ2.st a = evalAddr σ1.st a := by
  unfold evalAddr
  rw [opnd_agreeOn h hb]
  cases hix : a.index with
  | none => rfl
  | some ix =>
    rw [hix] at hi
    simp only [opnd_agreeOn h hi]

private theorem mapM_opnd_agreeOn {S : LocalId → Prop} {σ1 σ2 : ModState}
    (h : AgreeOn S σ1 σ2) :
    ∀ (args : List Operand), (∀ a ∈ args, OpIn S a) →
      args.mapM (opnd σ2.st) = args.mapM (opnd σ1.st)
  | [], _ => rfl
  | a :: rest, hS => by
    simp only [List.mapM_cons, opnd_agreeOn h (hS a (List.mem_cons_self ..)),
      mapM_opnd_agreeOn h rest (fun a' ha' => hS a' (List.mem_cons_of_mem a ha'))]

private theorem agreeOn_set {S : LocalId → Prop} {σ1 σ2 : ModState}
    (h : AgreeOn S σ1 σ2) (d v : Nat) : AgreeOn S (σ1.set d v) (σ2.set d v) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_⟩
  simp only [ModState.set, State.set, treeMap_getElem?_insert_nat]
  split
  · rfl
  · exact h.2.2.2 x hx

private theorem agreeOn_setMany {S : LocalId → Prop} :
    ∀ (ds : List LocalId) (vs : List Nat) (σ1 σ2 : ModState),
      AgreeOn S σ1 σ2 → AgreeOn S (σ1.setMany ds vs) (σ2.setMany ds vs)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | d :: ds, v :: vs, σ1, σ2, h =>
    agreeOn_setMany ds vs (σ1.set d v) (σ2.set d v) (agreeOn_set h d v)

private theorem memLoad_agreeOn {S : LocalId → Prop} {σ1 σ2 : ModState}
    (D : DataEnv) (h : AgreeOn S σ1 σ2) (x : Nat) (w : W) :
    memLoad D σ2.st x w = memLoad D σ1.st x w := by
  unfold memLoad; rw [h.1, h.2.1]

private theorem memStore_agreeOn {S : LocalId → Prop} {σ1 σ2 : ModState}
    (h : AgreeOn S σ1 σ2) (x : Nat) (w : W) (val : Nat) {st1 : State}
    (hs : memStore σ1.st x w val = some st1) :
    ∃ st2, memStore σ2.st x w val = some st2 ∧
      AgreeOn S { σ1 with st := st1 } { σ2 with st := st2 } := by
  unfold memStore at hs ⊢
  rw [← h.1, ← h.2.1]
  by_cases hreg : regBase ≤ x
  · simp only [hreg, ↓reduceIte] at hs ⊢
    cases hg : σ1.st.regs[(regLoc x).1]? with
    | none => simp only [hg] at hs; cases hs
    | some reg =>
      simp only [hg] at hs ⊢
      split at hs
      · next hb =>
        simp only [hb, ↓reduceIte] at hs ⊢
        cases hs; exact ⟨_, rfl, h.1, by simp [State.setReg, h.2.1], h.2.2.1, h.2.2.2⟩
      · cases hs
  · simp only [hreg, ↓reduceIte] at hs ⊢
    by_cases hdat : dataBase ≤ x
    · simp only [hdat, ↓reduceIte] at hs; cases hs
    · simp only [hdat, ↓reduceIte] at hs ⊢
      cases hs; exact ⟨_, rfl, rfl, rfl, h.2.2.1, h.2.2.2⟩

private theorem memSet_agreeOn {S : LocalId → Prop} {σ1 σ2 : ModState}
    (h : AgreeOn S σ1 σ2) (x : Nat) (b : UInt8) (cnt : Nat) {st1 : State}
    (hs : memSet σ1.st x b cnt = some st1) :
    ∃ st2, memSet σ2.st x b cnt = some st2 ∧
      AgreeOn S { σ1 with st := st1 } { σ2 with st := st2 } := by
  unfold memSet at hs ⊢
  by_cases h0 : (cnt == 0) = true
  · simp only [h0, ↓reduceIte] at hs ⊢
    cases hs; exact ⟨_, rfl, h⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    rw [← h.1, ← h.2.1]
    by_cases hreg : regBase ≤ x
    · simp only [hreg, ↓reduceIte] at hs ⊢
      cases hg : σ1.st.regs[(regLoc x).1]? with
      | none => simp only [hg] at hs; cases hs
      | some reg =>
        simp only [hg] at hs ⊢
        split at hs
        · next hb =>
          simp only [hb, ↓reduceIte] at hs ⊢
          cases hs; exact ⟨_, rfl, h.1, by simp [State.setReg, h.2.1], h.2.2.1, h.2.2.2⟩
        · cases hs
    · simp only [hreg, ↓reduceIte] at hs ⊢
      by_cases hdat : dataBase ≤ x
      · simp only [hdat, ↓reduceIte] at hs; cases hs
      · simp only [hdat, ↓reduceIte] at hs ⊢
        cases hs; exact ⟨_, rfl, rfl, rfl, h.2.2.1, h.2.2.2⟩

private theorem memCopy_agreeOn {S : LocalId → Prop} {σ1 σ2 : ModState}
    (D : DataEnv) (h : AgreeOn S σ1 σ2) (xd xs : Nat) (cnt : Nat) {st1 : State}
    (hs : memCopy D σ1.st xd xs cnt = some st1) :
    ∃ st2, memCopy D σ2.st xd xs cnt = some st2 ∧
      AgreeOn S { σ1 with st := st1 } { σ2 with st := st2 } := by
  unfold memCopy at hs ⊢
  by_cases h0 : (cnt == 0) = true
  · simp only [h0, ↓reduceIte] at hs ⊢
    cases hs; exact ⟨_, rfl, h⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    have hsrc : memSrc D σ2.st xs cnt = memSrc D σ1.st xs cnt := by
      unfold memSrc; rw [h.1, h.2.1]
    rw [hsrc]
    cases hr : memSrc D σ1.st xs cnt with
    | none => simp only [hr] at hs; cases hs
    | some sb =>
      simp only [hr] at hs ⊢
      rw [← h.1, ← h.2.1]
      by_cases hreg : regBase ≤ xd
      · simp only [hreg, ↓reduceIte] at hs ⊢
        cases hg : σ1.st.regs[(regLoc xd).1]? with
        | none => simp only [hg] at hs; cases hs
        | some reg =>
          simp only [hg] at hs ⊢
          split at hs
          · next hb =>
            simp only [hb, ↓reduceIte] at hs ⊢
            cases hs; exact ⟨_, rfl, h.1, by simp [State.setReg, h.2.1], h.2.2.1, h.2.2.2⟩
          · cases hs
      · simp only [hreg, ↓reduceIte] at hs ⊢
        by_cases hdat : dataBase ≤ xd
        · simp only [hdat, ↓reduceIte] at hs; cases hs
        · simp only [hdat, ↓reduceIte] at hs ⊢
          cases hs; exact ⟨_, rfl, rfl, rfl, h.2.2.1, h.2.2.2⟩

/-- If two states agree on all locals read by `xs`, executing `xs` preserves `AgreeOn`. -/
theorem execMod_agreeOn (m : Module) (D : DataEnv) (S : LocalId → Prop) :
    ∀ (n : Nat) (xs : List Inst) (σ1 σ2 : ModState) (o1 : ModOut),
      execMod m D n xs σ1 = o1 → o1 ≠ .err →
      AgreeOn S σ1 σ2 →
      (∀ x ∈ Validate.readsOf xs, S x) →
      ∃ o2, execMod m D n xs σ2 = o2 ∧ ModOutRel S o1 o2 := by
  intro n
  induction n with
  | zero => intro xs σ1 σ2 o1 h ho; simp [execMod] at h; exact absurd h.symm ho
  | succ n ih =>
    intro xs σ1 σ2 o1 h ho ha hS
    cases xs with
    | nil =>
      simp only [execMod] at h; subst h
      exact ⟨.next σ2, rfl, ha⟩
    | cons i rest =>
      have hSi : ∀ x ∈ Validate.readsOfI i, S x := fun x hx =>
        hS x (by simp [Validate.readsOf, hx])
      have hSr : ∀ x ∈ Validate.readsOf rest, S x := fun x hx =>
        hS x (by simp [Validate.readsOf, hx])
      cases i with
      | bin d op w a b =>
        simp only [execMod] at h ⊢
        have hSa : OpIn S a := by cases a with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI])
        have hSb : OpIn S b := by cases b with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI])
        rw [opnd_agreeOn ha hSa, opnd_agreeOn ha hSb]
        cases h1 : opnd σ1.st a <;> cases h2 : opnd σ1.st b <;> simp only [h1, h2] at h ⊢
        · exact absurd h.symm ho
        · exact absurd h.symm ho
        · exact absurd h.symm ho
        · exact ih rest _ _ o1 h ho (agreeOn_set ha d _) hSr
      | not d w a | zext d _ _ a | trunc d _ _ a | sext d _ _ a | mov d a =>
        simp only [execMod] at h ⊢
        have hSa : OpIn S a := by cases a with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI])
        rw [opnd_agreeOn ha hSa]
        cases h1 : opnd σ1.st a <;> simp only [h1] at h ⊢
        · exact absurd h.symm ho
        · exact ih rest _ _ o1 h ho (agreeOn_set ha d _) hSr
      | select d ty c a b =>
        simp only [execMod] at h ⊢
        have hSc : OpIn S c := by cases c with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI])
        have hSa : OpIn S a := by cases a with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI])
        have hSb : OpIn S b := by cases b with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI])
        rw [opnd_agreeOn ha hSc, opnd_agreeOn ha hSa, opnd_agreeOn ha hSb]
        cases h1 : opnd σ1.st c <;> cases h2 : opnd σ1.st a <;> cases h3 : opnd σ1.st b <;>
          simp only [h1, h2, h3] at h ⊢ <;> first | exact absurd h.symm ho | exact ih rest _ _ o1 h ho (agreeOn_set ha d _) hSr
      | alloca d sz al =>
        simp only [execMod] at h ⊢
        rw [← ha.2.2.1]
        split at h
        · next hc =>
          simp only [hc, ↓reduceIte]
          have ha' : AgreeOn S
              { st := ((σ1.st.set d (regAddr σ1.nextReg)).setReg σ1.nextReg ⟨sz, zeroBytes⟩),
                nextReg := σ1.nextReg + 1 }
              { st := ((σ2.st.set d (regAddr σ1.nextReg)).setReg σ1.nextReg ⟨sz, zeroBytes⟩),
                nextReg := σ1.nextReg + 1 } := by
            refine ⟨ha.1, by simp [State.setReg, State.set, ha.2.1], rfl, fun x hx => ?_⟩
            simp only [State.setReg, State.set, treeMap_getElem?_insert_nat]
            split
            · rfl
            · exact ha.2.2.2 x hx
          exact ih rest _ _ o1 h ho ha' hSr
        · exact absurd h.symm ho
      | dataAddr d seg =>
        simp only [execMod] at h ⊢
        exact ih rest _ _ o1 h ho (agreeOn_set ha d _) hSr
      | addr d a =>
        simp only [execMod] at h ⊢
        have hSb : OpIn S a.base := by
          cases hb : a.base with
          | imm _ _ => trivial
          | «local» id => exact hSi id (by simp [Validate.readsOfI, hb])
        have hSix : match a.index with | some ix => OpIn S ix | none => True := by
          cases hix : a.index with
          | none => trivial
          | some ix => cases ix with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI, hix])
        rw [evalAddr_agreeOn ha hSb hSix]
        cases h1 : evalAddr σ1.st a <;> simp only [h1] at h ⊢
        · exact absurd h.symm ho
        · exact ih rest _ _ o1 h ho (agreeOn_set ha d _) hSr
      | load d w a =>
        simp only [execMod] at h ⊢
        have hSb : OpIn S a.base := by
          cases hb : a.base with
          | imm _ _ => trivial
          | «local» id => exact hSi id (by simp [Validate.readsOfI, hb])
        have hSix : match a.index with | some ix => OpIn S ix | none => True := by
          cases hix : a.index with
          | none => trivial
          | some ix => cases ix with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI, hix])
        rw [evalAddr_agreeOn ha hSb hSix]
        cases h1 : evalAddr σ1.st a with
        | none => simp only [h1] at h; exact absurd h.symm ho
        | some x =>
          simp only [h1, memLoad_agreeOn D ha x w] at h ⊢
          cases h2 : memLoad D σ1.st x w with
          | none => simp only [h2] at h; exact absurd h.symm ho
          | some v => simp only [h2] at h ⊢; exact ih rest _ _ o1 h ho (agreeOn_set ha d v) hSr
      | store w a v =>
        simp only [execMod] at h ⊢
        have hSb : OpIn S a.base := by
          cases hb : a.base with
          | imm _ _ => trivial
          | «local» id => exact hSi id (by simp [Validate.readsOfI, hb])
        have hSix : match a.index with | some ix => OpIn S ix | none => True := by
          cases hix : a.index with
          | none => trivial
          | some ix => cases ix with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI, hix])
        have hSv : OpIn S v := by
          cases v with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI])
        rw [evalAddr_agreeOn ha hSb hSix, opnd_agreeOn ha hSv]
        cases h1 : evalAddr σ1.st a <;> cases h2 : opnd σ1.st v <;> simp only [h1, h2] at h ⊢
        · exact absurd h.symm ho
        · exact absurd h.symm ho
        · exact absurd h.symm ho
        · rename_i x val
          cases h3 : memStore σ1.st x w val with
          | none => simp only [h3] at h; exact absurd h.symm ho
          | some st1 =>
            simp only [h3] at h
            obtain ⟨st2, hst2, ha'⟩ := memStore_agreeOn ha x w val h3
            rw [hst2]; exact ih rest _ _ o1 h ho ha' hSr
      | memset a byte cnt =>
        simp only [execMod] at h ⊢
        have hSb : OpIn S a.base := by
          cases hb : a.base with
          | imm _ _ => trivial
          | «local» id => exact hSi id (by simp [Validate.readsOfI, hb])
        have hSix : match a.index with | some ix => OpIn S ix | none => True := by
          cases hix : a.index with
          | none => trivial
          | some ix => cases ix with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI, hix])
        rw [evalAddr_agreeOn ha hSb hSix]
        cases h1 : evalAddr σ1.st a with
        | none => simp only [h1] at h; exact absurd h.symm ho
        | some x =>
          simp only [h1] at h ⊢
          cases h2 : memSet σ1.st x (UInt8.ofNat byte) cnt with
          | none => simp only [h2] at h; exact absurd h.symm ho
          | some st1 =>
            simp only [h2] at h
            obtain ⟨st2, hst2, ha'⟩ := memSet_agreeOn ha x (UInt8.ofNat byte) cnt h2
            rw [hst2]; exact ih rest _ _ o1 h ho ha' hSr
      | memcpy d src cnt =>
        simp only [execMod] at h ⊢
        have hSdb : OpIn S d.base := by
          cases hb : d.base with
          | imm _ _ => trivial
          | «local» id => exact hSi id (by simp [Validate.readsOfI, hb])
        have hSdix : match d.index with | some ix => OpIn S ix | none => True := by
          cases hix : d.index with
          | none => trivial
          | some ix => cases ix with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI, hix])
        have hSsb : OpIn S src.base := by
          cases hb : src.base with
          | imm _ _ => trivial
          | «local» id =>
            exact hSi id (by simp only [Validate.readsOfI, List.mem_filterMap]; exact ⟨.local id, by simp [hb], rfl⟩)
        have hSsix : match src.index with | some ix => OpIn S ix | none => True := by
          cases hix : src.index with
          | none => trivial
          | some ix =>
            cases ix with
            | imm _ _ => trivial
            | «local» id =>
              exact hSi id (by simp only [Validate.readsOfI, List.mem_filterMap]; exact ⟨.local id, by simp [hix], rfl⟩)
        rw [evalAddr_agreeOn ha hSdb hSdix, evalAddr_agreeOn ha hSsb hSsix]
        cases h1 : evalAddr σ1.st d <;> cases h2 : evalAddr σ1.st src <;> simp only [h1, h2] at h ⊢
        · exact absurd h.symm ho
        · exact absurd h.symm ho
        · exact absurd h.symm ho
        · rename_i xd xs'
          cases h3 : memCopy D σ1.st xd xs' cnt with
          | none => simp only [h3] at h; exact absurd h.symm ho
          | some st1 =>
            simp only [h3] at h
            obtain ⟨st2, hst2, ha'⟩ := memCopy_agreeOn D ha xd xs' cnt h3
            rw [hst2]; exact ih rest _ _ o1 h ho ha' hSr
      | call ck ds callee args =>
        cases ck with
        | extern => simp [execMod] at h; exact absurd h.symm ho
        | direct =>
          simp only [execMod] at h ⊢
          have hSargs : ∀ a ∈ args, OpIn S a := fun a hmem => by
            cases a with
            | imm _ _ => trivial
            | «local» id => exact hSi id (by simp [Validate.readsOfI]; exact ⟨.local id, hmem, rfl⟩)
          rw [mapM_opnd_agreeOn ha args hSargs]
          cases hf : m.findFunc? callee <;> cases hm : args.mapM (opnd σ1.st) <;> simp only [hf, hm] at h ⊢
          · exact absurd h.symm ho
          · exact absurd h.symm ho
          · exact absurd h.symm ho
          · rename_i fn vs
            split at h
            · next hlen =>
              simp only [hlen, ↓reduceIte, ← ha.1, ← ha.2.1, ← ha.2.2.1]
              cases hx : execMod m D n fn.body
                  { st := { env := (fn.params.zip vs).foldl (fun acc (p, v) => acc.insert p v) {},
                            world := σ1.st.world, regs := σ1.st.regs },
                    nextReg := σ1.nextReg } with
              | ret rvs w' regs' nr' =>
                simp only [hx] at h ⊢
                split at h
                · next hl =>
                  simp only [hl, ↓reduceIte]
                  exact ih rest _ _ o1 h ho (agreeOn_setMany ds rvs _ _ ⟨rfl, rfl, rfl, ha.2.2.2⟩) hSr
                · exact absurd h.symm ho
              | next cσ' =>
                simp only [hx] at h ⊢
                split at h
                · next hl =>
                  simp only [hl, ↓reduceIte]
                  exact ih rest _ _ o1 h ho ⟨rfl, rfl, rfl, ha.2.2.2⟩ hSr
                · exact absurd h.symm ho
              | trap r w' =>
                simp only [hx] at h ⊢; subst h; exact ⟨.trap r w', rfl, rfl, rfl⟩
              | br _ _ => simp only [hx] at h; exact absurd h.symm ho
              | err => simp only [hx] at h; exact absurd h.symm ho
            · exact absurd h.symm ho
      | assume c org =>
        simp only [execMod] at h ⊢
        have hSc : OpIn S c := by cases c with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI])
        rw [opnd_agreeOn ha hSc]
        cases h1 : opnd σ1.st c with
        | none => simp only [h1] at h; exact absurd h.symm ho
        | some v =>
          simp only [h1] at h ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h ⊢; exact ih rest _ _ o1 h ho ha hSr
          · simp only [hv, ↓reduceIte] at h; exact absurd h.symm ho
      | ite c t e =>
        simp only [execMod] at h ⊢
        have hSc : OpIn S c := by cases c with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI])
        rw [opnd_agreeOn ha hSc]
        cases h1 : opnd σ1.st c with
        | none => simp only [h1] at h; exact absurd h.symm ho
        | some v =>
          simp only [h1] at h ⊢
          have hSarm : ∀ x ∈ Validate.readsOf (if v ≠ 0 then t else e), S x := fun x hx => by
            apply hSi x; simp only [Validate.readsOfI]
            by_cases hv : v ≠ 0
            · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at hx; simp [hx]
            · simp only [hv, ↓reduceIte] at hx; simp [hx]
          cases hx : execMod m D n (if v ≠ 0 then t else e) σ1 with
          | err => simp only [hx] at h; exact absurd h.symm ho
          | next σ1' =>
            simp only [hx] at h
            obtain ⟨o2', ho2', hrel'⟩ := ih _ σ1 σ2 _ hx (by simp) ha hSarm
            cases o2' with
            | next σ2' => rw [ho2']; exact ih rest σ1' σ2' o1 h ho hrel' hSr
            | _ => simp [ModOutRel] at hrel'
          | br l σ1' =>
            simp only [hx] at h; subst h
            obtain ⟨o2', ho2', hrel'⟩ := ih _ σ1 σ2 _ hx (by simp) ha hSarm
            cases o2' with
            | br l2 σ2' => exact ⟨.br l2 σ2', by rw [ho2'], hrel'⟩
            | _ => simp [ModOutRel] at hrel'
          | ret rvs w' r' nr' =>
            simp only [hx] at h; subst h
            obtain ⟨o2', ho2', hrel'⟩ := ih _ σ1 σ2 _ hx (by simp) ha hSarm
            cases o2' with
            | ret rvs2 w2 r2 nr2 => exact ⟨.ret rvs2 w2 r2 nr2, by rw [ho2'], hrel'⟩
            | _ => simp [ModOutRel] at hrel'
          | trap r w' =>
            simp only [hx] at h; subst h
            obtain ⟨o2', ho2', hrel'⟩ := ih _ σ1 σ2 _ hx (by simp) ha hSarm
            cases o2' with
            | trap r2 w2 => exact ⟨.trap r2 w2, by rw [ho2'], hrel'⟩
            | _ => simp [ModOutRel] at hrel'
      | switch c w as d =>
        simp only [execMod] at h ⊢
        have hSc : OpIn S c := by cases c with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI])
        rw [opnd_agreeOn ha hSc]
        cases h1 : opnd σ1.st c with
        | none => simp only [h1] at h; exact absurd h.symm ho
        | some v =>
          simp only [h1] at h ⊢
          have hSarm : ∀ x ∈ Validate.readsOf (Inst.pick v as d), S x := fun x hx => by
            apply hSi x
            rcases Validate.pick_reads hx with h2 | h2 <;> simp [Validate.readsOfI, h2]
          cases hx : execMod m D n (Inst.pick v as d) σ1 with
          | err => simp only [hx] at h; exact absurd h.symm ho
          | next σ1' =>
            simp only [hx] at h
            obtain ⟨o2', ho2', hrel'⟩ := ih _ σ1 σ2 _ hx (by simp) ha hSarm
            cases o2' with
            | next σ2' => rw [ho2']; exact ih rest σ1' σ2' o1 h ho hrel' hSr
            | _ => simp [ModOutRel] at hrel'
          | br l σ1' =>
            simp only [hx] at h; subst h
            obtain ⟨o2', ho2', hrel'⟩ := ih _ σ1 σ2 _ hx (by simp) ha hSarm
            cases o2' with
            | br l2 σ2' => exact ⟨.br l2 σ2', by rw [ho2'], hrel'⟩
            | _ => simp [ModOutRel] at hrel'
          | ret rvs w' r' nr' =>
            simp only [hx] at h; subst h
            obtain ⟨o2', ho2', hrel'⟩ := ih _ σ1 σ2 _ hx (by simp) ha hSarm
            cases o2' with
            | ret rvs2 w2 r2 nr2 => exact ⟨.ret rvs2 w2 r2 nr2, by rw [ho2'], hrel'⟩
            | _ => simp [ModOutRel] at hrel'
          | trap r w' =>
            simp only [hx] at h; subst h
            obtain ⟨o2', ho2', hrel'⟩ := ih _ σ1 σ2 _ hx (by simp) ha hSarm
            cases o2' with
            | trap r2 w2 => exact ⟨.trap r2 w2, by rw [ho2'], hrel'⟩
            | _ => simp [ModOutRel] at hrel'
      | block l body =>
        simp only [execMod] at h ⊢
        have hSb : ∀ x ∈ Validate.readsOf body, S x := hSi
        cases hx : execMod m D n body σ1 with
        | err => simp only [hx] at h; exact absurd h.symm ho
        | next σ1' =>
          simp only [hx] at h
          obtain ⟨o2', ho2', hrel'⟩ := ih body σ1 σ2 _ hx (by simp) ha hSb
          cases o2' with
          | next σ2' => rw [ho2']; exact ih rest σ1' σ2' o1 h ho hrel' hSr
          | _ => simp [ModOutRel] at hrel'
        | br l' σ1' =>
          simp only [hx] at h
          obtain ⟨o2', ho2', hrel'⟩ := ih body σ1 σ2 _ hx (by simp) ha hSb
          cases o2' with
          | br l2 σ2' =>
            obtain ⟨rfl, ha'⟩ := hrel'
            rw [ho2']
            by_cases hl : l' = l
            · simp only [hl, ↓reduceIte] at h ⊢; exact ih rest σ1' σ2' o1 h ho ha' hSr
            · simp only [hl, ↓reduceIte] at h ⊢; subst h; exact ⟨.br l' σ2', rfl, rfl, ha'⟩
          | _ => simp [ModOutRel] at hrel'
        | ret rvs w' r' nr' =>
          simp only [hx] at h; subst h
          obtain ⟨o2', ho2', hrel'⟩ := ih body σ1 σ2 _ hx (by simp) ha hSb
          cases o2' with
          | ret rvs2 w2 r2 nr2 => exact ⟨.ret rvs2 w2 r2 nr2, by rw [ho2'], hrel'⟩
          | _ => simp [ModOutRel] at hrel'
        | trap r w' =>
          simp only [hx] at h; subst h
          obtain ⟨o2', ho2', hrel'⟩ := ih body σ1 σ2 _ hx (by simp) ha hSb
          cases o2' with
          | trap r2 w2 => exact ⟨.trap r2 w2, by rw [ho2'], hrel'⟩
          | _ => simp [ModOutRel] at hrel'
      | loop l body =>
        simp only [execMod] at h ⊢
        have hSb : ∀ x ∈ Validate.readsOf body, S x := hSi
        cases hx : execMod m D n body σ1 with
        | err => simp only [hx] at h; exact absurd h.symm ho
        | next σ1' =>
          simp only [hx] at h
          obtain ⟨o2', ho2', hrel'⟩ := ih body σ1 σ2 _ hx (by simp) ha hSb
          cases o2' with
          | next σ2' => rw [ho2']; exact ih rest σ1' σ2' o1 h ho hrel' hSr
          | _ => simp [ModOutRel] at hrel'
        | br l' σ1' =>
          simp only [hx] at h
          obtain ⟨o2', ho2', hrel'⟩ := ih body σ1 σ2 _ hx (by simp) ha hSb
          cases o2' with
          | br l2 σ2' =>
            obtain ⟨rfl, ha'⟩ := hrel'
            rw [ho2']
            by_cases hl : l' = l
            · simp only [hl, ↓reduceIte] at h ⊢
              exact ih (.loop l body :: rest) σ1' σ2' o1 h ho ha' hS
            · simp only [hl, ↓reduceIte] at h ⊢; subst h; exact ⟨.br l' σ2', rfl, rfl, ha'⟩
          | _ => simp [ModOutRel] at hrel'
        | ret rvs w' r' nr' =>
          simp only [hx] at h; subst h
          obtain ⟨o2', ho2', hrel'⟩ := ih body σ1 σ2 _ hx (by simp) ha hSb
          cases o2' with
          | ret rvs2 w2 r2 nr2 => exact ⟨.ret rvs2 w2 r2 nr2, by rw [ho2'], hrel'⟩
          | _ => simp [ModOutRel] at hrel'
        | trap r w' =>
          simp only [hx] at h; subst h
          obtain ⟨o2', ho2', hrel'⟩ := ih body σ1 σ2 _ hx (by simp) ha hSb
          cases o2' with
          | trap r2 w2 => exact ⟨.trap r2 w2, by rw [ho2'], hrel'⟩
          | _ => simp [ModOutRel] at hrel'
      | br l =>
        simp only [execMod] at h; subst h
        exact ⟨.br l σ2, rfl, rfl, ha⟩
      | brIf c l =>
        simp only [execMod] at h ⊢
        have hSc : OpIn S c := by cases c with | imm _ _ => trivial | «local» id => exact hSi id (by simp [Validate.readsOfI])
        rw [opnd_agreeOn ha hSc]
        cases h1 : opnd σ1.st c with
        | none => simp only [h1] at h; exact absurd h.symm ho
        | some v =>
          simp only [h1] at h ⊢
          by_cases hv : v ≠ 0
          · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at h ⊢; subst h; exact ⟨.br l σ2, rfl, rfl, ha⟩
          · simp only [hv, ↓reduceIte] at h ⊢; exact ih rest _ _ o1 h ho ha hSr
      | ret vs =>
        simp only [execMod] at h ⊢
        have hSvs : ∀ a ∈ vs, OpIn S a := fun a hmem => by
          cases a with
          | imm _ _ => trivial
          | «local» id => exact hSi id (by simp [Validate.readsOfI]; exact ⟨.local id, hmem, rfl⟩)
        rw [mapM_opnd_agreeOn ha vs hSvs]
        cases h1 : vs.mapM (opnd σ1.st) with
        | none => simp only [h1] at h; exact absurd h.symm ho
        | some rvs =>
          simp only [h1] at h ⊢; subst h
          exact ⟨.ret rvs σ2.st.world σ2.st.regs σ2.nextReg, rfl, rfl, ha.1, ha.2.1, ha.2.2.1⟩
      | trap r k =>
        simp only [execMod] at h; subst h
        exact ⟨.trap r σ2.st.world, rfl, rfl, ha.1⟩
      | _ => simp [execMod] at h; exact absurd h.symm ho

/-- Executing parameter-initialization `mov`s for an inlined call establishes `RenameRel`
for the callee's initial state while preserving all caller locals in `S`. -/
theorem execMod_init (m : Module) (D : DataEnv) (base : Nat) (S : LocalId → Prop) :
    ∀ (ps : List LocalId) (args : List Operand) (vs : List Nat) (env0 : FlowSem.Env) (σ : ModState),
      args.mapM (opnd σ.st) = some vs →
      ps.length = args.length →
      (∀ p ∈ ps, ¬ S (base + p)) →
      (∀ a ∈ args, OpIn S a) →
      RenameRel base (fun _ => True)
        { st := { env := env0, world := σ.st.world, regs := σ.st.regs }, nextReg := σ.nextReg } σ →
      ∃ σ1, execMod m D (ps.length + 1)
          ((ps.zip args).map (fun (p, a) => Inst.mov (base + p) a)) σ = .next σ1 ∧
        AgreeOn S σ σ1 ∧
        RenameRel base (fun _ => True)
          { st := { env := (ps.zip vs).foldl (fun acc (p, v) => acc.insert p v) env0,
                    world := σ.st.world, regs := σ.st.regs }, nextReg := σ.nextReg } σ1 := by
  intro ps
  induction ps with
  | nil =>
    intro args vs env0 σ hm hlen _ _ hr
    cases args with
    | nil =>
      simp only [List.mapM_nil, pure, Option.some.injEq] at hm; subst hm
      exact ⟨σ, rfl, AgreeOn.refl S σ, hr⟩
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro args vs env0 σ hm hlen hp hargs hr
    cases args with
    | nil => simp at hlen
    | cons a args =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at hm
      obtain ⟨v, hv, vs', hvs', heq⟩ := hm
      cases heq
      have hnp : ¬ S (base + p) := hp p (List.mem_cons_self ..)
      have ha_step : AgreeOn S σ (σ.set (base + p) v) := by
        refine ⟨rfl, rfl, rfl, fun x hx => ?_⟩
        simp only [ModState.set, State.set, treeMap_getElem?_insert_nat]
        have hne : base + p ≠ x := fun he => hnp (he ▸ hx)
        simp only [hne, ↓reduceIte]
      have hargs' : ∀ a' ∈ args, OpIn S a' := fun a' ha' => hargs a' (List.mem_cons_of_mem a ha')
      have hm' : args.mapM (opnd (σ.set (base + p) v).st) = some vs' := by
        rw [mapM_opnd_agreeOn ha_step args hargs']; exact hvs'
      have hr' : RenameRel base (fun _ => True)
          { st := { env := env0.insert p v, world := σ.st.world, regs := σ.st.regs },
            nextReg := σ.nextReg } (σ.set (base + p) v) :=
        renameRel_set hr p v
      obtain ⟨σ1, hexec, hag, hr1⟩ :=
        ih args vs' (env0.insert p v) (σ.set (base + p) v) hm' (by simpa using hlen)
          (fun p' hp' => hp p' (List.mem_cons_of_mem p hp')) hargs' hr'
      refine ⟨σ1, ?_, ha_step.trans hag, hr1⟩
      simp only [List.zip_cons_cons, List.map_cons, List.length_cons, execMod, hv]
      exact hexec

-- Syntactic preservation of reads/writes/labels under `mapSitesV` and `renameCopy`
private theorem mapSitesVI_rwl (f : Nat → Nat) :
    ∀ (i : Inst),
      Validate.readsOfI (Validate.mapSitesVI f i) = Validate.readsOfI i ∧
      Validate.writesOfI (Validate.mapSitesVI f i) = Validate.writesOfI i ∧
      Validate.labelsOfI (Validate.mapSitesVI f i) = Validate.labelsOfI i
  | .block l b => by
    have hb := mapSitesV_rwl f b
    simp [Validate.mapSitesVI, Validate.readsOfI, Validate.writesOfI, Validate.labelsOfI, hb]
  | .loop l b => by
    have hb := mapSitesV_rwl f b
    simp [Validate.mapSitesVI, Validate.readsOfI, Validate.writesOfI, Validate.labelsOfI, hb]
  | .ite c t e => by
    have ht := mapSitesV_rwl f t
    have he := mapSitesV_rwl f e
    simp [Validate.mapSitesVI, Validate.readsOfI, Validate.writesOfI, Validate.labelsOfI, ht, he]
  | .switch c w as d => by
    have ht := mapSitesVA_rwl f as
    have he := mapSitesV_rwl f d
    simp [Validate.mapSitesVI, Validate.readsOfI, Validate.writesOfI, Validate.labelsOfI, ht, he]
  | .trap _ _ => by simp [Validate.mapSitesVI, Validate.readsOfI, Validate.writesOfI, Validate.labelsOfI]
  | .bin _ _ _ _ _ | .not _ _ _ | .zext _ _ _ _ | .trunc _ _ _ _ | .sext _ _ _ _
  | .select _ _ _ _ _ | .mov _ _ | .alloca _ _ _ | .dataAddr _ _ | .addr _ _
  | .load _ _ _ | .store _ _ _ | .memset _ _ _ | .memcpy _ _ _ | .call _ _ _ _
  | .prim _ _ _ | .vload _ _ _ _ | .vstore _ _ _ _ | .par _ _ _
  | .copyBytes _ _ _ | .fillBytes _ _ _ | .halloc _ _ _ | .hfree _ | .hrealloc _ _ _
  | .arenaEnter _ | .arenaExit _ | .assume _ _ | .br _ | .brIf _ _ | .ret _ =>
    ⟨rfl, rfl, rfl⟩
where
  mapSitesV_rwl (f : Nat → Nat) :
      ∀ (xs : List Inst),
        Validate.readsOf (Validate.mapSitesV f xs) = Validate.readsOf xs ∧
        Validate.writesOf (Validate.mapSitesV f xs) = Validate.writesOf xs ∧
        Validate.labelsOf (Validate.mapSitesV f xs) = Validate.labelsOf xs
    | [] => ⟨rfl, rfl, rfl⟩
    | i :: rest => by
      have hi := mapSitesVI_rwl f i
      have hr := mapSitesV_rwl f rest
      simp [Validate.mapSitesV, Validate.readsOf, Validate.writesOf, Validate.labelsOf, hi, hr]
  mapSitesVA_rwl (f : Nat → Nat) :
      ∀ (as : List (List Nat × List Inst)),
        Validate.readsOfArms (Validate.mapSitesVA f as) = Validate.readsOfArms as ∧
        Validate.writesOfArms (Validate.mapSitesVA f as) = Validate.writesOfArms as ∧
        Validate.labelsOfArms (Validate.mapSitesVA f as) = Validate.labelsOfArms as
    | [] => ⟨rfl, rfl, rfl⟩
    | (k, b) :: rest => by
      have hb := mapSitesV_rwl f b
      have hr := mapSitesVA_rwl f rest
      simp [Validate.mapSitesVA, Validate.readsOfArms, Validate.writesOfArms, Validate.labelsOfArms, hb, hr]

private theorem readsOf_append (xs ys : List Inst) :
    Validate.readsOf (xs ++ ys) = Validate.readsOf xs ++ Validate.readsOf ys := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp [Validate.readsOf, ih, List.append_assoc]

private theorem writesOf_append (xs ys : List Inst) :
    Validate.writesOf (xs ++ ys) = Validate.writesOf xs ++ Validate.writesOf ys := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp [Validate.writesOf, ih, List.append_assoc]

private theorem labelsOf_append (xs ys : List Inst) :
    Validate.labelsOf (xs ++ ys) = Validate.labelsOf xs ++ Validate.labelsOf ys := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp [Validate.labelsOf, ih, List.append_assoc]

private theorem mem_readsOf_movs_br (base : Nat) (exit : String)
    (op : Operand → Operand) (hop_imm : ∀ w n, op (.imm w n) = .imm w n)
    (hop_loc : ∀ y, op (.local y) = .local (base + y)) :
    ∀ (ds : List LocalId) (vs : List Operand) (x : LocalId),
      x ∈ Validate.readsOf ((ds.zip vs).map (fun p => Inst.mov p.1 (op p.2)) ++ [.br exit]) →
      ∃ y ∈ vs.filterMap (fun o => match o with | Operand.local lid => some lid | _ => none), x = base + y
  | [], _, x, hx => by simp [Validate.readsOf, Validate.readsOfI] at hx
  | _ :: _, [], x, hx => by simp [Validate.readsOf, Validate.readsOfI] at hx
  | d :: ds, a :: vs, x, hx => by
    simp only [List.zip_cons_cons, List.map_cons, List.cons_append, Validate.readsOf,
      Validate.readsOfI, List.mem_append] at hx
    rcases hx with h1 | h2
    · cases a with
      | imm w n => rw [hop_imm] at h1; simp at h1
      | «local» y =>
        rw [hop_loc] at h1
        simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at h1
        exact ⟨y, by simp, h1⟩
    · obtain ⟨y, hy, rfl⟩ := mem_readsOf_movs_br base exit op hop_imm hop_loc ds vs x h2
      exact ⟨y, by cases a <;> simp [hy], rfl⟩

private theorem mem_writesOf_movs_br (base : Nat) (exit : String) (op : Operand → Operand) :
    ∀ (ds : List LocalId) (vs : List Operand) (x : LocalId),
      x ∈ Validate.writesOf ((ds.zip vs).map (fun p => Inst.mov p.1 (op p.2)) ++ [.br exit]) →
      x ∈ ds
  | [], _, x, hx => by simp [Validate.writesOf, Validate.writesOfI] at hx
  | _ :: _, [], x, hx => by simp [Validate.writesOf, Validate.writesOfI] at hx
  | d :: ds, a :: vs, x, hx => by
    simp only [List.zip_cons_cons, List.map_cons, List.cons_append, Validate.writesOf,
      Validate.writesOfI, List.singleton_append, List.mem_cons] at hx
    rcases hx with rfl | h2
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem d (mem_writesOf_movs_br base exit op ds vs x h2)

private theorem labelsOf_map_br {α : Type} (exit : String) (f : α → Inst)
    (hf : ∀ a, Validate.labelsOfI (f a) = []) :
    ∀ (xs : List α), Validate.labelsOf (xs.map f ++ [.br exit]) = []
  | [] => rfl
  | a :: rest => by
    simp only [List.map_cons, List.cons_append, Validate.labelsOf, hf a, List.nil_append]
    exact labelsOf_map_br exit f hf rest

/-- Generic local-id extraction through `List.filterMap` of an operand-renaming list. -/
private theorem mem_filterMap_op (base : Nat)
    (op : Operand → Operand) (hop_imm : ∀ w n, op (.imm w n) = .imm w n)
    (hop_loc : ∀ y, op (.local y) = .local (base + y))
    (ext : Operand → Option LocalId) (hext_imm : ∀ w n, ext (.imm w n) = none)
    (hext_loc : ∀ y, ext (.local y) = some y)
    (xs : List Operand) (x : LocalId) (hx : x ∈ (xs.map op).filterMap ext) :
    ∃ y ∈ xs.filterMap ext, x = base + y := by
  induction xs with
  | nil => simp at hx
  | cons a rest ih =>
    cases a with
    | imm w n =>
      simp only [List.map_cons, List.filterMap_cons, hop_imm, hext_imm] at hx ⊢
      exact ih hx
    | «local» y =>
      simp only [List.map_cons, List.filterMap_cons, hop_loc, hext_loc, List.mem_cons] at hx ⊢
      rcases hx with rfl | hrest
      · exact ⟨y, Or.inl rfl, rfl⟩
      · obtain ⟨y', hy', rfl⟩ := ih hrest
        exact ⟨y', Or.inr hy', rfl⟩

private theorem mem_filterMap_addr_list (base : Nat)
    (op : Operand → Operand) (hop_imm : ∀ w n, op (.imm w n) = .imm w n)
    (hop_loc : ∀ y, op (.local y) = .local (base + y))
    (ext : Operand → Option LocalId) (hext_imm : ∀ w n, ext (.imm w n) = none)
    (hext_loc : ∀ y, ext (.local y) = some y)
    (a : Addr) (x : LocalId)
    (hx : x ∈ (op a.base :: (a.index.map op).toList).filterMap ext) :
    ∃ y ∈ (a.base :: a.index.toList).filterMap ext, x = base + y := by
  have hmap : op a.base :: (a.index.map op).toList = (a.base :: a.index.toList).map op := by
    cases a.index <;> rfl
  rw [hmap] at hx
  exact mem_filterMap_op base op hop_imm hop_loc ext hext_imm hext_loc (a.base :: a.index.toList) x hx

private theorem mem_filterMap_ops_gen (base : Nat)
    (op : Operand → Operand) (hop_imm : ∀ w n, op (.imm w n) = .imm w n)
    (hop_loc : ∀ y, op (.local y) = .local (base + y))
    (ext : Operand → Option LocalId) (hext_imm : ∀ w n, ext (.imm w n) = none)
    (hext_loc : ∀ y, ext (.local y) = some y)
    (xs ys : List Operand) (hmap : ys = xs.map op) (x : LocalId) (hx : x ∈ ys.filterMap ext) :
    ∃ y ∈ xs.filterMap ext, x = base + y := by
  rw [hmap] at hx
  exact mem_filterMap_op base op hop_imm hop_loc ext hext_imm hext_loc xs x hx

private theorem renameCopyI_rwl (base : Nat) (pfx exit : String) (ds : List LocalId) :
    ∀ (i : Inst),
      (∀ x ∈ Validate.readsOf (Validate.renameCopyI base pfx exit ds i),
        ∃ y ∈ Validate.readsOfI i, x = base + y) ∧
      (∀ x ∈ Validate.writesOf (Validate.renameCopyI base pfx exit ds i),
        x ∈ ds ∨ ∃ y ∈ Validate.writesOfI i, x = base + y) ∧
      (∀ l ∈ Validate.labelsOf (Validate.renameCopyI base pfx exit ds i),
        ∃ lb ∈ Validate.labelsOfI i, l = s!"{pfx}_{base}_{lb}")
  | .bin d op w a b => by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    · simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
      exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
        (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) [a, b] _ rfl x hx
    · simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil, List.mem_singleton] at hx ⊢
      exact Or.inr ⟨d, rfl, hx⟩
  | .not d w a | .zext d _ _ a | .trunc d _ _ a | .sext d _ _ a | .mov d a => by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    · simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
      exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
        (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) [a] _ rfl x hx
    · simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil, List.mem_singleton] at hx ⊢
      exact Or.inr ⟨d, rfl, hx⟩
  | .select d ty c a b => by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    · simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
      exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
        (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) [c, a, b] _ rfl x hx
    · simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil, List.mem_singleton] at hx ⊢
      exact Or.inr ⟨d, rfl, hx⟩
  | .alloca d sz al | .dataAddr d seg => by
    refine ⟨fun x hx => by simp [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI] at hx,
      fun x hx => ?_, fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil, List.mem_singleton] at hx ⊢
    exact Or.inr ⟨d, rfl, hx⟩
  | .addr d a | .load d _ a | .vload d _ _ a => by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    · simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
      exact mem_filterMap_addr_list base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
        (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) a x hx
    · simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil, List.mem_singleton] at hx ⊢
      exact Or.inr ⟨d, rfl, hx⟩
  | .store _ a v | .vstore _ _ a v => by
    refine ⟨fun x hx => ?_, fun x hx => by simp [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI] at hx,
      fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
    exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
      (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl)
      (v :: a.base :: a.index.toList) _ (by cases a.index <;> rfl) x hx
  | .memset a byte cnt => by
    refine ⟨fun x hx => ?_, fun x hx => by simp [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI] at hx,
      fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
    exact mem_filterMap_addr_list base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
      (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) a x hx
  | .memcpy d src cnt => by
    refine ⟨fun x hx => ?_, fun x hx => by simp [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI] at hx,
      fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
    exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
      (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl)
      (d.base :: d.index.toList ++ src.base :: src.index.toList) _ (by cases d.index <;> cases src.index <;> rfl) x hx
  | .copyBytes d src n => by
    refine ⟨fun x hx => ?_, fun x hx => by simp [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI] at hx,
      fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
    exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
      (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl)
      (n :: d.base :: d.index.toList ++ src.base :: src.index.toList) _ (by cases d.index <;> cases src.index <;> rfl) x hx
  | .fillBytes a b n => by
    refine ⟨fun x hx => ?_, fun x hx => by simp [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI] at hx,
      fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
    exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
      (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl)
      (b :: n :: a.base :: a.index.toList) _ (by cases a.index <;> rfl) x hx
  | .halloc d n a => by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    · simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
      exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
        (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) [n] _ rfl x hx
    · simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil, List.mem_singleton] at hx ⊢
      exact Or.inr ⟨d, rfl, hx⟩
  | .hfree p => by
    refine ⟨fun x hx => ?_, fun x hx => by simp [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI] at hx,
      fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
    exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
      (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) [p] _ rfl x hx
  | .arenaEnter d => by
    refine ⟨fun x hx => by simp [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI] at hx,
      fun x hx => ?_, fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil, List.mem_singleton] at hx ⊢
    exact Or.inr ⟨d, rfl, hx⟩
  | .arenaExit p => by
    refine ⟨fun x hx => ?_, fun x hx => by simp [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI] at hx,
      fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
    exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
      (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) [p] _ rfl x hx
  | .hrealloc d p n => by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    · simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
      exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
        (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl)
        (n :: p.toList) _ (by cases p <;> rfl) x hx
    · simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil, List.mem_singleton] at hx ⊢
      exact Or.inr ⟨d, rfl, hx⟩
  | .par g c n => by
    refine ⟨fun x hx => ?_, fun x hx => by simp [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI] at hx,
      fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
    exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
      (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) [c, n] _ rfl x hx
  | .call ck cds callee args => by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    · simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
      exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
        (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) args _ rfl x hx
    · simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil, List.mem_map] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := hx
      exact Or.inr ⟨y, hy, rfl⟩
  | .prim pds op args => by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    · simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
      exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
        (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) args _ rfl x hx
    · simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil, List.mem_map] at hx ⊢
      obtain ⟨y, hy, rfl⟩ := hx
      exact Or.inr ⟨y, hy, rfl⟩
  | .assume c org => by
    refine ⟨fun x hx => ?_, fun x hx => by simp [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI] at hx,
      fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
    exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
      (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) [c] _ rfl x hx
  | .ite c t e => by
    have ht := renameCopy_rwl base pfx exit ds t
    have he := renameCopy_rwl base pfx exit ds e
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => ?_⟩
    · simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil, List.mem_append] at hx ⊢
      rcases hx with (hc | h1) | h2
      · obtain ⟨y, hy, rfl⟩ :=
          mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
            (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) [c] _ rfl x hc
        exact ⟨y, Or.inl (Or.inl hy), rfl⟩
      · obtain ⟨y, hy, rfl⟩ := ht.1 x h1; exact ⟨y, Or.inl (Or.inr hy), rfl⟩
      · obtain ⟨y, hy, rfl⟩ := he.1 x h2; exact ⟨y, Or.inr hy, rfl⟩
    · simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil, List.mem_append] at hx ⊢
      rcases hx with h1 | h2
      · rcases ht.2.1 x h1 with hd | ⟨y, hy, rfl⟩
        · exact Or.inl hd
        · exact Or.inr ⟨y, Or.inl hy, rfl⟩
      · rcases he.2.1 x h2 with hd | ⟨y, hy, rfl⟩
        · exact Or.inl hd
        · exact Or.inr ⟨y, Or.inr hy, rfl⟩
    · simp only [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI, List.append_nil, List.mem_append] at hl ⊢
      rcases hl with h1 | h2
      · obtain ⟨lb, hlb, rfl⟩ := ht.2.2 l h1; exact ⟨lb, Or.inl hlb, rfl⟩
      · obtain ⟨lb, hlb, rfl⟩ := he.2.2 l h2; exact ⟨lb, Or.inr hlb, rfl⟩
  | .switch c w as d => by
    have ht := renameCopyA_rwl base pfx exit ds as
    have he := renameCopy_rwl base pfx exit ds d
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => ?_⟩
    · simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil, List.mem_append] at hx ⊢
      rcases hx with (hc | h1) | h2
      · obtain ⟨y, hy, rfl⟩ :=
          mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
            (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) [c] _ rfl x hc
        exact ⟨y, Or.inl (Or.inl hy), rfl⟩
      · obtain ⟨y, hy, rfl⟩ := ht.1 x h1; exact ⟨y, Or.inl (Or.inr hy), rfl⟩
      · obtain ⟨y, hy, rfl⟩ := he.1 x h2; exact ⟨y, Or.inr hy, rfl⟩
    · simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil, List.mem_append] at hx ⊢
      rcases hx with h1 | h2
      · rcases ht.2.1 x h1 with hd | ⟨y, hy, rfl⟩
        · exact Or.inl hd
        · exact Or.inr ⟨y, Or.inl hy, rfl⟩
      · rcases he.2.1 x h2 with hd | ⟨y, hy, rfl⟩
        · exact Or.inl hd
        · exact Or.inr ⟨y, Or.inr hy, rfl⟩
    · simp only [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI, List.append_nil, List.mem_append] at hl ⊢
      rcases hl with h1 | h2
      · obtain ⟨lb, hlb, rfl⟩ := ht.2.2 l h1; exact ⟨lb, Or.inl hlb, rfl⟩
      · obtain ⟨lb, hlb, rfl⟩ := he.2.2 l h2; exact ⟨lb, Or.inr hlb, rfl⟩
  | .block lb body => by
    have hb := renameCopy_rwl base pfx exit ds body
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => ?_⟩
    · simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
      exact hb.1 x hx
    · simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil] at hx ⊢
      exact hb.2.1 x hx
    · simp only [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI, List.append_nil, List.mem_cons] at hl ⊢
      rcases hl with rfl | hrest
      · exact ⟨lb, Or.inl rfl, rfl⟩
      · obtain ⟨lb', hlb', rfl⟩ := hb.2.2 l hrest; exact ⟨lb', Or.inr hlb', rfl⟩
  | .loop lb body => by
    have hb := renameCopy_rwl base pfx exit ds body
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => ?_⟩
    · simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
      exact hb.1 x hx
    · simp only [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI, List.append_nil] at hx ⊢
      exact hb.2.1 x hx
    · simp only [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI, List.append_nil, List.mem_cons] at hl ⊢
      rcases hl with rfl | hrest
      · exact ⟨lb, Or.inl rfl, rfl⟩
      · obtain ⟨lb', hlb', rfl⟩ := hb.2.2 l hrest; exact ⟨lb', Or.inr hlb', rfl⟩
  | .br _ => by
    exact ⟨fun x hx => by simp [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI] at hx,
      fun x hx => by simp [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI] at hx,
      fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
  | .brIf c _ => by
    refine ⟨fun x hx => ?_, fun x hx => by simp [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI] at hx,
      fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
    simp only [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI, List.append_nil] at hx ⊢
    exact mem_filterMap_ops_gen base (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl)
      (fun | .local x => some x | _ => none) (fun _ _ => rfl) (fun _ => rfl) [c] _ rfl x hx
  | .ret vs => by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => ?_⟩
    · simp only [Validate.renameCopyI, Validate.readsOfI] at hx ⊢
      exact mem_readsOf_movs_br base exit (fun | .local n => .local (base + n) | o => o) (fun _ _ => rfl) (fun _ => rfl) ds vs x hx
    · simp only [Validate.renameCopyI] at hx
      exact Or.inl (mem_writesOf_movs_br base exit (fun | .local n => .local (base + n) | o => o) ds vs x hx)
    · simp only [Validate.renameCopyI] at hl
      rw [labelsOf_map_br exit _ (fun _ => rfl)] at hl; simp at hl
  | .trap _ _ => by
    exact ⟨fun x hx => by simp [Validate.renameCopyI, Validate.readsOf, Validate.readsOfI] at hx,
      fun x hx => by simp [Validate.renameCopyI, Validate.writesOf, Validate.writesOfI] at hx,
      fun l hl => by simp [Validate.renameCopyI, Validate.labelsOf, Validate.labelsOfI] at hl⟩
where
  renameCopy_rwl (base : Nat) (pfx exit : String) (ds : List LocalId) :
      ∀ (xs : List Inst),
        (∀ x ∈ Validate.readsOf (Validate.renameCopy base pfx exit ds xs),
          ∃ y ∈ Validate.readsOf xs, x = base + y) ∧
        (∀ x ∈ Validate.writesOf (Validate.renameCopy base pfx exit ds xs),
          x ∈ ds ∨ ∃ y ∈ Validate.writesOf xs, x = base + y) ∧
        (∀ l ∈ Validate.labelsOf (Validate.renameCopy base pfx exit ds xs),
          ∃ lb ∈ Validate.labelsOf xs, l = s!"{pfx}_{base}_{lb}")
    | [] => ⟨fun _ h => by simp [Validate.renameCopy, Validate.readsOf] at h,
             fun _ h => by simp [Validate.renameCopy, Validate.writesOf] at h,
             fun _ h => by simp [Validate.renameCopy, Validate.labelsOf] at h⟩
    | i :: rest => by
      have hi := renameCopyI_rwl base pfx exit ds i
      have hr := renameCopy_rwl base pfx exit ds rest
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => ?_⟩
      · simp only [Validate.renameCopy, readsOf_append, Validate.readsOf, List.mem_append] at hx ⊢
        rcases hx with h1 | h2
        · obtain ⟨y, hy, rfl⟩ := hi.1 x h1; exact ⟨y, Or.inl hy, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := hr.1 x h2; exact ⟨y, Or.inr hy, rfl⟩
      · simp only [Validate.renameCopy, writesOf_append, Validate.writesOf, List.mem_append] at hx ⊢
        rcases hx with h1 | h2
        · rcases hi.2.1 x h1 with hd | ⟨y, hy, rfl⟩
          · exact Or.inl hd
          · exact Or.inr ⟨y, Or.inl hy, rfl⟩
        · rcases hr.2.1 x h2 with hd | ⟨y, hy, rfl⟩
          · exact Or.inl hd
          · exact Or.inr ⟨y, Or.inr hy, rfl⟩
      · simp only [Validate.renameCopy, labelsOf_append, Validate.labelsOf, List.mem_append] at hl ⊢
        rcases hl with h1 | h2
        · obtain ⟨lb, hlb, rfl⟩ := hi.2.2 l h1; exact ⟨lb, Or.inl hlb, rfl⟩
        · obtain ⟨lb, hlb, rfl⟩ := hr.2.2 l h2; exact ⟨lb, Or.inr hlb, rfl⟩
  renameCopyA_rwl (base : Nat) (pfx exit : String) (ds : List LocalId) :
      ∀ (as : List (List Nat × List Inst)),
        (∀ x ∈ Validate.readsOfArms (Validate.renameCopyA base pfx exit ds as),
          ∃ y ∈ Validate.readsOfArms as, x = base + y) ∧
        (∀ x ∈ Validate.writesOfArms (Validate.renameCopyA base pfx exit ds as),
          x ∈ ds ∨ ∃ y ∈ Validate.writesOfArms as, x = base + y) ∧
        (∀ l ∈ Validate.labelsOfArms (Validate.renameCopyA base pfx exit ds as),
          ∃ lb ∈ Validate.labelsOfArms as, l = s!"{pfx}_{base}_{lb}")
    | [] => ⟨fun _ h => by simp [Validate.renameCopyA, Validate.readsOfArms] at h,
             fun _ h => by simp [Validate.renameCopyA, Validate.writesOfArms] at h,
             fun _ h => by simp [Validate.renameCopyA, Validate.labelsOfArms] at h⟩
    | (k, b) :: rest => by
      have hi := renameCopy_rwl base pfx exit ds b
      have hr := renameCopyA_rwl base pfx exit ds rest
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun l hl => ?_⟩
      · simp only [Validate.renameCopyA, Validate.readsOfArms, List.mem_append] at hx ⊢
        rcases hx with h1 | h2
        · obtain ⟨y, hy, rfl⟩ := hi.1 x h1; exact ⟨y, Or.inl hy, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := hr.1 x h2; exact ⟨y, Or.inr hy, rfl⟩
      · simp only [Validate.renameCopyA, Validate.writesOfArms, List.mem_append] at hx ⊢
        rcases hx with h1 | h2
        · rcases hi.2.1 x h1 with hd | ⟨y, hy, rfl⟩
          · exact Or.inl hd
          · exact Or.inr ⟨y, Or.inl hy, rfl⟩
        · rcases hr.2.1 x h2 with hd | ⟨y, hy, rfl⟩
          · exact Or.inl hd
          · exact Or.inr ⟨y, Or.inr hy, rfl⟩
      · simp only [Validate.renameCopyA, Validate.labelsOfArms, List.mem_append] at hl ⊢
        rcases hl with h1 | h2
        · obtain ⟨lb, hlb, rfl⟩ := hi.2.2 l h1; exact ⟨lb, Or.inl hlb, rfl⟩
        · obtain ⟨lb, hlb, rfl⟩ := hr.2.2 l h2; exact ⟨lb, Or.inr hlb, rfl⟩

-- `forIn` invariants for the collision-checking loops in `Validate.replayI`
private theorem replay_forIn_locals (base : Nat)
    (errAct : LocalId → Std.HashSet LocalId → StateT Validate.Replay (Except String) (ForInStep (Std.HashSet LocalId)))
    (herr : ∀ lid ul s, ∃ e, errAct lid ul s = .error e) :
    ∀ (ids : List LocalId) (ul0 ul1 : Std.HashSet LocalId) (st st1 : Validate.Replay),
      (forIn ids ul0 (fun lid ul =>
        if ul.contains (base + lid) = true then errAct lid ul
        else StateT.pure (ForInStep.yield (ul.insert (base + lid)))) : StateT Validate.Replay (Except String) (Std.HashSet LocalId)) st =
        .ok (ul1, st1) →
      st1 = st ∧
      (∀ x, ul0.contains x = true → ul1.contains x = true) ∧
      (∀ lid ∈ ids, ul0.contains (base + lid) = false) ∧
      (∀ lid ∈ ids, ul1.contains (base + lid) = true) := by
  intro ids
  induction ids with
  | nil =>
    intro ul0 ul1 st st1 h
    rw [List.forIn_nil] at h
    simp only [pure, StateT.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ hx => hx, fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩
  | cons lid rest ih =>
    intro ul0 ul1 st st1 h
    rw [List.forIn_cons] at h
    by_cases hc : ul0.contains (base + lid) = true
    · simp only [hc, ↓reduceIte, bind, StateT.bind] at h
      obtain ⟨e, he⟩ := herr lid ul0 st
      rw [he] at h; cases h
    · have hcF : ul0.contains (base + lid) = false := Bool.eq_false_iff.mpr hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.pure, bind, StateT.bind, Except.bind] at h
      obtain ⟨hst, hmono, hdisj, hmem⟩ := ih (ul0.insert (base + lid)) ul1 st st1 h
      refine ⟨hst, fun x hx => hmono x (by simp [Std.HashSet.contains_insert, hx]), fun lid' hlid' => ?_, fun lid' hlid' => ?_⟩
      · rcases List.mem_cons.mp hlid' with rfl | hrest
        · exact hcF
        · have h1 := hdisj lid' hrest
          simp only [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at h1
          exact h1.2
      · rcases List.mem_cons.mp hlid' with rfl | hrest
        · exact hmono (base + lid') (by simp [Std.HashSet.contains_insert])
        · exact hmem lid' hrest

private theorem replay_forIn_labels (base : Nat) (pfx exit : String)
    (errAct : String → Std.HashSet String → StateT Validate.Replay (Except String) (ForInStep (Std.HashSet String)))
    (herr : ∀ lb ub s, ∃ e, errAct lb ub s = .error e) :
    ∀ (labs : List String) (ub0 ub1 : Std.HashSet String) (st st1 : Validate.Replay),
      (forIn labs ub0 (fun lb ub =>
        if (s!"{pfx}_{base}_{lb}" == exit || ub.contains s!"{pfx}_{base}_{lb}") = true then errAct lb ub
        else StateT.pure (ForInStep.yield (ub.insert s!"{pfx}_{base}_{lb}"))) : StateT Validate.Replay (Except String) (Std.HashSet String)) st =
        .ok (ub1, st1) →
      st1 = st ∧
      (∀ l, ub0.contains l = true → ub1.contains l = true) ∧
      (∀ lb ∈ labs, s!"{pfx}_{base}_{lb}" ≠ exit ∧ ub0.contains s!"{pfx}_{base}_{lb}" = false) ∧
      (∀ lb ∈ labs, ub1.contains s!"{pfx}_{base}_{lb}" = true) := by
  intro labs
  induction labs with
  | nil =>
    intro ub0 ub1 st st1 h
    rw [List.forIn_nil] at h
    simp only [pure, StateT.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ hl => hl, fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩
  | cons lb rest ih =>
    intro ub0 ub1 st st1 h
    rw [List.forIn_cons] at h
    by_cases hc : (s!"{pfx}_{base}_{lb}" == exit || ub0.contains s!"{pfx}_{base}_{lb}") = true
    · simp only [hc, ↓reduceIte, bind, StateT.bind] at h
      obtain ⟨e, he⟩ := herr lb ub0 st
      rw [he] at h; cases h
    · have hcF : (s!"{pfx}_{base}_{lb}" == exit || ub0.contains s!"{pfx}_{base}_{lb}") = false :=
        Bool.eq_false_iff.mpr hc
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hcF
      simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.pure, bind, StateT.bind, Except.bind] at h
      obtain ⟨hst, hmono, hdisj, hmem⟩ := ih (ub0.insert s!"{pfx}_{base}_{lb}") ub1 st st1 h
      refine ⟨hst, fun l hl => hmono l (by simp [Std.HashSet.contains_insert, hl]), fun lb' hlb' => ?_, fun lb' hlb' => ?_⟩
      · rcases List.mem_cons.mp hlb' with rfl | hrest
        · exact hcF
        · obtain ⟨hne, hcon⟩ := hdisj lb' hrest
          simp only [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at hcon
          exact ⟨hne, hcon.2⟩
      · rcases List.mem_cons.mp hlb' with rfl | hrest
        · exact hmono _ (by simp [Std.HashSet.contains_insert])
        · exact hmem lb' hrest

/-- Simulation invariant for `Validate.replayL` / `Validate.replayI` (for `pfx ≠ "inl"`). -/
def ReplaySimProp (m : Module) (D : DataEnv) (S : LocalId → Prop)
    (xs xs' : List Inst) (st st' : Validate.Replay) : Prop :=
  st'.hoisted = st.hoisted ∧
  (∀ x, st.usedLocals.contains x = true → st'.usedLocals.contains x = true) ∧
  (∀ l, st.usedLabels.contains l = true → st'.usedLabels.contains l = true) ∧
  (∀ l ∈ st'.locals.toList, l ∈ st.locals.toList ∨ st.usedLocals.contains l.id = false) ∧
  (∀ n σ1 σ2 o1, execMod m D n xs σ1 = o1 → o1 ≠ .err → AgreeOn S σ1 σ2 →
    ∃ k o2, execMod m D k xs' σ2 = o2 ∧ ModOutRel S o1 o2)

private theorem stateT_bind_ok {σ α β : Type} {a : StateT σ (Except String) α}
    {f : α → StateT σ (Except String) β} {s s' : σ} {b : β}
    (h : (a >>= f).run s = .ok (b, s')) :
    ∃ x s1, a.run s = .ok (x, s1) ∧ (f x).run s1 = .ok (b, s') := by
  simp only [bind, StateT.bind, StateT.run] at h
  cases ha : a s with
  | error e => simp only [ha, Except.bind] at h; cases h
  | ok p =>
    simp only [ha, Except.bind] at h
    exact ⟨p.1, p.2, ha, h⟩

private theorem stateT_throw_bind {σ α β : Type} (msg : String)
    (f : α → StateT σ (Except String) β) (s : σ) :
    StateT.bind (throw msg : StateT σ (Except String) α) f s = .error msg := rfl

private theorem stateT_bind_ok' {σ α β : Type} {a : StateT σ (Except String) α}
    {f : α → StateT σ (Except String) β} {s s' : σ} {b : β}
    (h : StateT.bind a f s = .ok (b, s')) :
    ∃ x s1, a s = .ok (x, s1) ∧ f x s1 = .ok (b, s') := by
  simp only [StateT.bind] at h
  cases ha : a s with
  | error e => simp only [ha, Except.bind] at h; cases h
  | ok p =>
    rcases p with ⟨x, s1⟩
    simp only [ha, Except.bind] at h
    exact ⟨x, s1, rfl, h⟩

private theorem execMod_loop_sim (m : Module) (D : DataEnv) (S : LocalId → Prop)
    (l : String) (b b' : List Inst)
    (hb : ∀ n σ1 σ2 o1, execMod m D n b σ1 = o1 → o1 ≠ .err → AgreeOn S σ1 σ2 →
      ∃ k o2, execMod m D k b' σ2 = o2 ∧ ModOutRel S o1 o2) :
    ∀ n σ1 σ2 o1, execMod m D n [.loop l b] σ1 = o1 → o1 ≠ .err → AgreeOn S σ1 σ2 →
      ∃ k o2, execMod m D k [.loop l b'] σ2 = o2 ∧ ModOutRel S o1 o2 := by
  intro n
  induction n with
  | zero => intro σ1 σ2 o1 h ho; simp [execMod] at h; exact absurd h.symm ho
  | succ n ih =>
    intro σ1 σ2 o1 h ho ha
    simp only [execMod] at h
    cases hx : execMod m D n b σ1 with
    | err => simp only [hx] at h; exact absurd h.symm ho
    | next σ1' =>
      simp only [hx] at h
      obtain ⟨k1, o2', hk1, hrel1⟩ := hb n σ1 σ2 _ hx (by simp) ha
      cases o2' with
      | next σ2' =>
        cases n with
        | zero => simp [execMod] at h; exact absurd h.symm ho
        | succ n' =>
          simp only [execMod] at h; subst h
          exact ⟨k1 + 2, .next σ2', by
            simp only [execMod]
            rw [execMod_mono m D k1 1 _ _ (by rw [hk1]; simp), hk1], hrel1⟩
      | _ => simp [ModOutRel] at hrel1
    | br l' σ1' =>
      simp only [hx] at h
      obtain ⟨k1, o2', hk1, hrel1⟩ := hb n σ1 σ2 _ hx (by simp) ha
      cases o2' with
      | br l2 σ2' =>
        obtain ⟨rfl, ha1⟩ := hrel1
        by_cases hl : l' = l
        · subst hl; simp only [↓reduceIte] at h
          obtain ⟨k2, o2, hk2, hrel2⟩ := ih σ1' σ2' o1 h ho ha1
          refine ⟨k1 + k2 + 1, o2, ?_, hrel2⟩
          simp only [execMod]
          rw [execMod_mono m D k1 k2 _ _ (by rw [hk1]; simp), hk1]
          simp only [↓reduceIte]
          rw [show k1 + k2 = k2 + k1 by omega, execMod_mono m D k2 k1 _ _ (by rw [hk2]; cases o1 <;> cases o2 <;> simp [ModOutRel] at hrel2 ⊢), hk2]
        · simp only [hl, ↓reduceIte] at h; subst h
          exact ⟨k1 + 1, .br l' σ2', by simp [execMod, hk1, hl], rfl, ha1⟩
      | _ => simp [ModOutRel] at hrel1
    | ret rvs w' r' nr' =>
      simp only [hx] at h; subst h
      obtain ⟨k1, o2', hk1, hrel1⟩ := hb n σ1 σ2 _ hx (by simp) ha
      cases o2' with
      | ret rvs2 w2 r2 nr2 => exact ⟨k1 + 1, .ret rvs2 w2 r2 nr2, by simp [execMod, hk1], hrel1⟩
      | _ => simp [ModOutRel] at hrel1
    | trap r w' =>
      simp only [hx] at h; subst h
      obtain ⟨k1, o2', hk1, hrel1⟩ := hb n σ1 σ2 _ hx (by simp) ha
      cases o2' with
      | trap r2 w2 => exact ⟨k1 + 1, .trap r2 w2, by simp [execMod, hk1], hrel1⟩
      | _ => simp [ModOutRel] at hrel1

private theorem execMod_noninline_sim (m : Module) (D : DataEnv) (S : LocalId → Prop) (i : Inst)
    (hS : ∀ x ∈ Validate.readsOfI i ++ Validate.writesOfI i, S x) :
    ∀ n σ1 σ2 o1, execMod m D n [i] σ1 = o1 → o1 ≠ .err → AgreeOn S σ1 σ2 →
      ∃ k o2, execMod m D k [i] σ2 = o2 ∧ ModOutRel S o1 o2 := by
  intro n σ1 σ2 o1 hex ho ha
  obtain ⟨o2, ho2, hrel⟩ := execMod_agreeOn m D S n [i] σ1 σ2 o1 hex ho ha
    (fun x hx => hS x (by simp [Validate.readsOf] at hx; simp [hx]))
  exact ⟨n, o2, ho2, hrel⟩

private theorem replaySim_id (m : Module) (D : DataEnv) (S : LocalId → Prop) (i : Inst)
    (st st' : Validate.Replay)
    (hh : st'.hoisted = st.hoisted)
    (hul : st'.usedLocals = st.usedLocals)
    (hub : st'.usedLabels = st.usedLabels)
    (hloc : st'.locals = st.locals)
    (hS : ∀ x ∈ Validate.readsOfI i ++ Validate.writesOfI i, S x) :
    ReplaySimProp m D S [i] [i] st st' :=
  ⟨hh, fun _ hx => hul ▸ hx, fun _ hl => hub ▸ hl, fun _ hl => Or.inl (hloc ▸ hl),
   execMod_noninline_sim m D S i hS⟩

/-- `xs'` simulates `xs` (the last part of `ReplaySimProp`). -/
def CodeSim (m : Module) (D : DataEnv) (S : LocalId → Prop) (xs xs' : List Inst) : Prop :=
  ∀ n σ1 σ2 o1, execMod m D n xs σ1 = o1 → o1 ≠ .err → AgreeOn S σ1 σ2 →
    ∃ k o2, execMod m D k xs' σ2 = o2 ∧ ModOutRel S o1 o2

/-- The arms of `as'` have the keys of those of `as`, and each simulates its counterpart. -/
def ArmsSim (m : Module) (D : DataEnv) (S : LocalId → Prop) :
    List (List Nat × List Inst) → List (List Nat × List Inst) → Prop
  | [], [] => True
  | (k, b) :: r, (k', b') :: r' => k = k' ∧ CodeSim m D S b b' ∧ ArmsSim m D S r r'
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- The code a switch picks is simulated by the code the other switch picks. -/
theorem ArmsSim.pick {m : Module} {D : DataEnv} {S : LocalId → Prop} (v : Nat)
    {d d' : List Inst} (hd : CodeSim m D S d d') :
    ∀ {as as' : List (List Nat × List Inst)}, ArmsSim m D S as as' →
      CodeSim m D S (Inst.pick v as d) (Inst.pick v as' d')
  | [], [], _ => hd
  | (k, b) :: r, (k', b') :: r', h => by
    obtain ⟨hk, hb, hr⟩ := h
    subst hk
    simp only [Inst.pick]
    split
    · exact hb
    · exact ArmsSim.pick v hd hr
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

set_option maxHeartbeats 800000 in
mutual
/-- End-to-end simulation of `Validate.replayI` (for non-hoisting passes, `pfx ≠ "inl"`). -/
theorem replayI_sim (fuel : Nat) (m : Module) (D : DataEnv) (pfx : String) (hpfx : pfx ≠ "inl")
    (i : Inst) (xs' : List Inst) (st st' : Validate.Replay) (S : LocalId → Prop)
    (h : (Validate.replayI fuel m pfx i).run st = .ok (xs', st'))
    (hSul : ∀ x, S x → st.usedLocals.contains x = true)
    (hS : ∀ x ∈ Validate.readsOfI i ++ Validate.writesOfI i, S x)
    (hUb : ∀ l ∈ Validate.labelsOfI i, st.usedLabels.contains l = true) :
    ReplaySimProp m D S [i] xs' st st' := by
  cases i with
  | block l b =>
    simp only [Validate.replayI] at h
    obtain ⟨b', st1, hrep, hret⟩ := stateT_bind_ok h
    simp only [pure, StateT.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hSb : ∀ x ∈ Validate.readsOf b ++ Validate.writesOf b, S x := hS
    have hUbb : ∀ l' ∈ Validate.labelsOf b, st.usedLabels.contains l' = true := fun l' hl' =>
      hUb l' (by simp [Validate.labelsOfI, hl'])
    obtain ⟨hh, hul, hub, hloc, hsim⟩ := replayL_sim fuel m D pfx hpfx b b' st st' S hrep hSul hSb hUbb
    refine ⟨hh, hul, hub, hloc, fun n σ1 σ2 o1 hex ho ha => ?_⟩
    cases n with
    | zero => simp [execMod] at hex; exact absurd hex.symm ho
    | succ n =>
      simp only [execMod] at hex
      cases hx : execMod m D n b σ1 with
      | err => simp only [hx] at hex; exact absurd hex.symm ho
      | next σ1' =>
        simp only [hx] at hex
        obtain ⟨k1, o2', hk1, hrel1⟩ := hsim n σ1 σ2 _ hx (by simp) ha
        cases o2' with
        | next σ2' =>
          cases n with
          | zero => simp [execMod] at hex; exact absurd hex.symm ho
          | succ n' =>
            simp only [execMod] at hex; subst hex
            exact ⟨k1 + 2, .next σ2', by
              simp only [execMod]
              rw [execMod_mono m D k1 1 _ _ (by rw [hk1]; simp), hk1], hrel1⟩
        | _ => simp [ModOutRel] at hrel1
      | br l' σ1' =>
        simp only [hx] at hex
        obtain ⟨k1, o2', hk1, hrel1⟩ := hsim n σ1 σ2 _ hx (by simp) ha
        cases o2' with
        | br l2 σ2' =>
          obtain ⟨rfl, ha1⟩ := hrel1
          by_cases hl : l' = l
          · subst hl; simp only [↓reduceIte] at hex
            cases n with
            | zero => simp [execMod] at hex; exact absurd hex.symm ho
            | succ n' =>
              simp only [execMod] at hex; subst hex
              exact ⟨k1 + 2, .next σ2', by
                simp only [execMod]
                rw [execMod_mono m D k1 1 _ _ (by rw [hk1]; simp), hk1]; simp [execMod], ha1⟩
          · simp only [hl, ↓reduceIte] at hex; subst hex
            exact ⟨k1 + 1, .br l' σ2', by simp [execMod, hk1, hl], rfl, ha1⟩
        | _ => simp [ModOutRel] at hrel1
      | ret rvs w' r' nr' =>
        simp only [hx] at hex; subst hex
        obtain ⟨k1, o2', hk1, hrel1⟩ := hsim n σ1 σ2 _ hx (by simp) ha
        cases o2' with
        | ret rvs2 w2 r2 nr2 => exact ⟨k1 + 1, .ret rvs2 w2 r2 nr2, by simp [execMod, hk1], hrel1⟩
        | _ => simp [ModOutRel] at hrel1
      | trap r w' =>
        simp only [hx] at hex; subst hex
        obtain ⟨k1, o2', hk1, hrel1⟩ := hsim n σ1 σ2 _ hx (by simp) ha
        cases o2' with
        | trap r2 w2 => exact ⟨k1 + 1, .trap r2 w2, by simp [execMod, hk1], hrel1⟩
        | _ => simp [ModOutRel] at hrel1
  | loop l b =>
    simp only [Validate.replayI] at h
    obtain ⟨b', st1, hrep, hret⟩ := stateT_bind_ok h
    simp only [pure, StateT.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hSb : ∀ x ∈ Validate.readsOf b ++ Validate.writesOf b, S x := hS
    have hUbb : ∀ l' ∈ Validate.labelsOf b, st.usedLabels.contains l' = true := fun l' hl' =>
      hUb l' (by simp [Validate.labelsOfI, hl'])
    obtain ⟨hh, hul, hub, hloc, hsim⟩ := replayL_sim fuel m D pfx hpfx b b' st st' S hrep hSul hSb hUbb
    exact ⟨hh, hul, hub, hloc, execMod_loop_sim m D S l b b' hsim⟩
  | ite c t e =>
    simp only [Validate.replayI] at h
    obtain ⟨t', st1, hrept, hrest⟩ := stateT_bind_ok h
    obtain ⟨e', st2, hrepe, hret⟩ := stateT_bind_ok hrest
    simp only [pure, StateT.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hSc : OpIn S c := by
      cases c with | imm _ _ => trivial | «local» id => exact hS id (by simp [Validate.readsOfI])
    have hSt : ∀ x ∈ Validate.readsOf t ++ Validate.writesOf t, S x := fun x hx => by
      apply hS x; simp only [Validate.readsOfI, Validate.writesOfI, List.mem_append] at hx ⊢
      rcases hx with h1 | h1; exact Or.inl (Or.inl (Or.inr h1)); exact Or.inr (Or.inl h1)
    have hSe : ∀ x ∈ Validate.readsOf e ++ Validate.writesOf e, S x := fun x hx => by
      apply hS x; simp only [Validate.readsOfI, Validate.writesOfI, List.mem_append] at hx ⊢
      rcases hx with h1 | h1; exact Or.inl (Or.inr h1); exact Or.inr (Or.inr h1)
    have hUbt : ∀ l ∈ Validate.labelsOf t, st.usedLabels.contains l = true := fun l hl =>
      hUb l (by simp [Validate.labelsOfI, hl])
    have hUbe : ∀ l ∈ Validate.labelsOf e, st.usedLabels.contains l = true := fun l hl =>
      hUb l (by simp [Validate.labelsOfI, hl])
    obtain ⟨hh1, hul1, hub1, hloc1, hsimt⟩ := replayL_sim fuel m D pfx hpfx t t' st st1 S hrept hSul hSt hUbt
    obtain ⟨hh2, hul2, hub2, hloc2, hsime⟩ :=
      replayL_sim fuel m D pfx hpfx e e' st1 st' S hrepe
        (fun x hx => hul1 x (hSul x hx)) hSe (fun l hl => hub1 l (hUbe l hl))
    refine ⟨hh2.trans hh1, fun x hx => hul2 x (hul1 x hx), fun l hl => hub2 l (hub1 l hl),
      fun l hl => ?_, fun n σ1 σ2 o1 hex ho ha => ?_⟩
    · rcases hloc2 l hl with h' | h'
      · exact hloc1 l h'
      · exact Or.inr (Bool.eq_false_iff.mpr fun ht => by rw [hul1 l.id ht] at h'; cases h')
    · cases n with
      | zero => simp [execMod] at hex; exact absurd hex.symm ho
      | succ n =>
        simp only [execMod] at hex
        cases hc1 : opnd σ1.st c with
        | none => simp only [hc1] at hex; exact absurd hex.symm ho
        | some v =>
          simp only [hc1] at hex
          have hc2 : opnd σ2.st c = some v := by rw [opnd_agreeOn ha hSc]; exact hc1
          have harm_sim : ∀ (o1' : ModOut), execMod m D n (if v ≠ 0 then t else e) σ1 = o1' → o1' ≠ .err →
              ∃ k1 o2', execMod m D k1 (if v ≠ 0 then t' else e') σ2 = o2' ∧ ModOutRel S o1' o2' := by
            intro o1' harm ho1'
            by_cases hv : v ≠ 0
            · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte] at harm ⊢
              exact hsimt n σ1 σ2 o1' harm ho1' ha
            · simp only [hv, ↓reduceIte] at harm ⊢
              exact hsime n σ1 σ2 o1' harm ho1' ha
          cases hx : execMod m D n (if v ≠ 0 then t else e) σ1 with
          | err => simp only [hx] at hex; exact absurd hex.symm ho
          | next σ1' =>
            simp only [hx] at hex
            obtain ⟨k1, o2', hk1, hrel1⟩ := harm_sim _ hx (by simp)
            cases o2' with
            | next σ2' =>
              cases n with
              | zero => simp [execMod] at hex; exact absurd hex.symm ho
              | succ n' =>
                simp only [execMod] at hex; subst hex
                exact ⟨k1 + 2, .next σ2', by
                  simp only [execMod, hc2]
                  rw [execMod_mono m D k1 1 _ _ (by rw [hk1]; simp), hk1], hrel1⟩
            | _ => simp [ModOutRel] at hrel1
          | br l' σ1' =>
            simp only [hx] at hex; subst hex
            obtain ⟨k1, o2', hk1, hrel1⟩ := harm_sim _ hx (by simp)
            cases o2' with
            | br l2 σ2' => exact ⟨k1 + 1, .br l2 σ2', by simp only [execMod, hc2, hk1], hrel1⟩
            | _ => simp [ModOutRel] at hrel1
          | ret rvs w' r' nr' =>
            simp only [hx] at hex; subst hex
            obtain ⟨k1, o2', hk1, hrel1⟩ := harm_sim _ hx (by simp)
            cases o2' with
            | ret rvs2 w2 r2 nr2 => exact ⟨k1 + 1, .ret rvs2 w2 r2 nr2, by simp only [execMod, hc2, hk1], hrel1⟩
            | _ => simp [ModOutRel] at hrel1
          | trap r w' =>
            simp only [hx] at hex; subst hex
            obtain ⟨k1, o2', hk1, hrel1⟩ := harm_sim _ hx (by simp)
            cases o2' with
            | trap r2 w2 => exact ⟨k1 + 1, .trap r2 w2, by simp only [execMod, hc2, hk1], hrel1⟩
            | _ => simp [ModOutRel] at hrel1
  | switch c w as d =>
    simp only [Validate.replayI] at h
    obtain ⟨as', st1, hrepa, hrest⟩ := stateT_bind_ok h
    obtain ⟨d', st2, hrepd, hret⟩ := stateT_bind_ok hrest
    simp only [pure, StateT.pure, StateT.run] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hSc : OpIn S c := by
      cases c with | imm _ _ => trivial | «local» id => exact hS id (by simp [Validate.readsOfI])
    have hSa : ∀ x ∈ Validate.readsOfArms as ++ Validate.writesOfArms as, S x := fun x hx => by
      apply hS x; simp only [Validate.readsOfI, Validate.writesOfI, List.mem_append] at hx ⊢
      rcases hx with h1 | h1; exact Or.inl (Or.inl (Or.inr h1)); exact Or.inr (Or.inl h1)
    have hSd : ∀ x ∈ Validate.readsOf d ++ Validate.writesOf d, S x := fun x hx => by
      apply hS x; simp only [Validate.readsOfI, Validate.writesOfI, List.mem_append] at hx ⊢
      rcases hx with h1 | h1; exact Or.inl (Or.inr h1); exact Or.inr (Or.inr h1)
    have hUba : ∀ l ∈ Validate.labelsOfArms as, st.usedLabels.contains l = true := fun l hl =>
      hUb l (by simp [Validate.labelsOfI, hl])
    have hUbd : ∀ l ∈ Validate.labelsOf d, st.usedLabels.contains l = true := fun l hl =>
      hUb l (by simp [Validate.labelsOfI, hl])
    obtain ⟨hh1, hul1, hub1, hloc1, hsima⟩ := replayA_sim fuel m D pfx hpfx as as' st st1 S hrepa hSul hSa hUba
    obtain ⟨hh2, hul2, hub2, hloc2, hsimd⟩ :=
      replayL_sim fuel m D pfx hpfx d d' st1 st' S hrepd
        (fun x hx => hul1 x (hSul x hx)) hSd (fun l hl => hub1 l (hUbd l hl))
    refine ⟨hh2.trans hh1, fun x hx => hul2 x (hul1 x hx), fun l hl => hub2 l (hub1 l hl),
      fun l hl => ?_, fun n σ1 σ2 o1 hex ho ha => ?_⟩
    · rcases hloc2 l hl with h' | h'
      · exact hloc1 l h'
      · exact Or.inr (Bool.eq_false_iff.mpr fun ht => by rw [hul1 l.id ht] at h'; cases h')
    · cases n with
      | zero => simp [execMod] at hex; exact absurd hex.symm ho
      | succ n =>
        simp only [execMod] at hex
        cases hc1 : opnd σ1.st c with
        | none => simp only [hc1] at hex; exact absurd hex.symm ho
        | some v =>
          simp only [hc1] at hex
          have hc2 : opnd σ2.st c = some v := by rw [opnd_agreeOn ha hSc]; exact hc1
          have harm_sim : ∀ (o1' : ModOut), execMod m D n (Inst.pick v as d) σ1 = o1' → o1' ≠ .err →
              ∃ k1 o2', execMod m D k1 (Inst.pick v as' d') σ2 = o2' ∧ ModOutRel S o1' o2' :=
            fun o1' harm ho1' => ArmsSim.pick v hsimd hsima n σ1 σ2 o1' harm ho1' ha
          cases hx : execMod m D n (Inst.pick v as d) σ1 with
          | err => simp only [hx] at hex; exact absurd hex.symm ho
          | next σ1' =>
            simp only [hx] at hex
            obtain ⟨k1, o2', hk1, hrel1⟩ := harm_sim _ hx (by simp)
            cases o2' with
            | next σ2' =>
              cases n with
              | zero => simp [execMod] at hex; exact absurd hex.symm ho
              | succ n' =>
                simp only [execMod] at hex; subst hex
                exact ⟨k1 + 2, .next σ2', by
                  simp only [execMod, hc2]
                  rw [execMod_mono m D k1 1 _ _ (by rw [hk1]; simp), hk1], hrel1⟩
            | _ => simp [ModOutRel] at hrel1
          | br l' σ1' =>
            simp only [hx] at hex; subst hex
            obtain ⟨k1, o2', hk1, hrel1⟩ := harm_sim _ hx (by simp)
            cases o2' with
            | br l2 σ2' => exact ⟨k1 + 1, .br l2 σ2', by simp only [execMod, hc2, hk1], hrel1⟩
            | _ => simp [ModOutRel] at hrel1
          | ret rvs w' r' nr' =>
            simp only [hx] at hex; subst hex
            obtain ⟨k1, o2', hk1, hrel1⟩ := harm_sim _ hx (by simp)
            cases o2' with
            | ret rvs2 w2 r2 nr2 => exact ⟨k1 + 1, .ret rvs2 w2 r2 nr2, by simp only [execMod, hc2, hk1], hrel1⟩
            | _ => simp [ModOutRel] at hrel1
          | trap r w' =>
            simp only [hx] at hex; subst hex
            obtain ⟨k1, o2', hk1, hrel1⟩ := harm_sim _ hx (by simp)
            cases o2' with
            | trap r2 w2 => exact ⟨k1 + 1, .trap r2 w2, by simp only [execMod, hc2, hk1], hrel1⟩
            | _ => simp [ModOutRel] at hrel1
  | call ck ds name args =>
    cases ck with
    | extern =>
      simp only [Validate.replayI, pure, StateT.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact replaySim_id m D S _ st st rfl rfl rfl rfl hS
    | direct =>
      simp only [Validate.replayI, get, getThe, MonadStateOf.get, set, StateT.get, StateT.set,
        pure, Except.pure, bind, StateT.bind, StateT.run, Except.bind] at h
      cases htodo : st.todo with
      | nil =>
        simp only [htodo, pure, StateT.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact replaySim_id m D S _ st { st with visits := st.visits + 1 } rfl rfl rfl rfl hS
      | cons hd rest =>
        rcases hd with ⟨v, base, siteBase⟩
        simp only [htodo] at h
        by_cases hv : (v == st.visits) = true
        · simp only [hv, ↓reduceIte] at h
          cases hf : m.findFunc? name with
          | none =>
            simp only [hf, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind] at h
            cases h
          | some fn =>
            simp only [hf] at h
            by_cases hpa : (fn.params.length == args.length) = true
            · simp only [hpa, ↓reduceIte, pure, StateT.pure, Except.bind] at h
              by_cases hrd : (fn.results.length == ds.length) = true
              · simp only [hrd, ↓reduceIte, pure, StateT.pure, Except.bind] at h
                by_cases hdp : (Validate.dedup fn.params == fn.params) = true
                · simp only [hdp, ↓reduceIte, pure, StateT.pure, Except.bind] at h
                  obtain ⟨ul, st1, hfor1, hrest1⟩ := stateT_bind_ok' h
                  obtain ⟨hst1, hul_mono, hul_disj, hul_mem⟩ :=
                    replay_forIn_locals base _
                      (fun _ _ s => ⟨_, stateT_throw_bind _ _ s⟩)
                      (Validate.funcLocalIds fn) st.usedLocals ul _ st1 hfor1
                  subst hst1
                  let exit := s!"{pfx}_{base}_exit"
                  by_cases hexit : st.usedLabels.contains s!"{pfx}_{base}_exit" = true
                  · simp only [hexit, ↓reduceIte] at hrest1
                    rw [stateT_throw_bind] at hrest1; cases hrest1
                  · simp only [hexit, Bool.false_eq_true, ↓reduceIte] at hrest1
                    obtain ⟨ub, st2, hfor2, hrest2⟩ := stateT_bind_ok' hrest1
                    obtain ⟨hst2, hub_mono, hub_disj, hub_mem⟩ :=
                      replay_forIn_labels base pfx exit _
                        (fun _ _ s => ⟨_, stateT_throw_bind _ _ s⟩)
                        (Validate.labelsOf fn.body) (st.usedLabels.insert exit) ub _ st2 hfor2
                    subst hst2
                    have hpfx_b : (pfx == "inl") = false := beq_false_of_ne hpfx
                    simp only [hpfx_b, Bool.false_eq_true, ↓reduceIte, modify, modifyGet,
                      MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure,
                      bind, StateT.bind, Except.bind] at hrest2
                    cases fuel with
                    | zero =>
                      simp only [throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp,
                        Except.bind] at hrest2
                      cases hrest2
                    | succ fuel' =>
                      let body0 := Validate.renameCopy base pfx exit ds fn.body
                      let ids := (Validate.siteIdsV body0).eraseDups
                      let tbl : Std.HashMap Nat Nat :=
                        ids.zipIdx.foldl (fun t (k, j) => t.insert k (siteBase + j)) {}
                      let body1 := Validate.mapSitesV (fun k => tbl.getD k k) body0
                      let fresh := (fn.locals.map fun l => Local.mk (base + l.id) l.name l.ty l.mutable l.hint).toArray
                      let st_mid : Validate.Replay := {
                        visits := st.visits + 1, todo := rest, slots := st.slots ++ ds,
                        hoisted := st.hoisted, locals := st.locals ++ fresh,
                        usedLocals := ul, usedLabels := ub }
                      obtain ⟨body2, st3, hrep_body, hret_body⟩ := stateT_bind_ok' hrest2
                      simp only [pure, StateT.pure, Except.ok.injEq, Prod.mk.injEq] at hret_body
                      obtain ⟨rfl, rfl⟩ := hret_body
                      -- Set up `U` and `S_inner`
                      let U : LocalId → Prop := fun id => id ∈ Validate.funcLocalIds fn
                      let S_inner : LocalId → Prop := fun x => S x ∨ ∃ id, U id ∧ x = base + id
                      have hS_inner_ul : ∀ x, S_inner x → st_mid.usedLocals.contains x = true := by
                        intro x hx
                        rcases hx with h1 | ⟨id, hid, rfl⟩
                        · exact hul_mono x (hSul x h1)
                        · exact hul_mem id hid
                      have hbody1_S : ∀ x ∈ Validate.readsOf body1 ++ Validate.writesOf body1, S_inner x := by
                        intro x hx
                        have hms := mapSitesVI_rwl.mapSitesV_rwl (fun k => tbl.getD k k) body0
                        rw [hms.1, hms.2.1] at hx
                        have hrc := renameCopyI_rwl.renameCopy_rwl base pfx exit ds fn.body
                        simp only [List.mem_append] at hx
                        rcases hx with hr | hw
                        · obtain ⟨y, hy, rfl⟩ := hrc.1 x hr
                          refine Or.inr ⟨y, ?_, rfl⟩
                          unfold U Validate.funcLocalIds
                          rw [mem_dedup]
                          simp [hy]
                        · rcases hrc.2.1 x hw with hd | ⟨y, hy, rfl⟩
                          · exact Or.inl (hS x (by simp [Validate.writesOfI, hd]))
                          · refine Or.inr ⟨y, ?_, rfl⟩
                            unfold U Validate.funcLocalIds
                            rw [mem_dedup]
                            simp [hy]
                      have hbody1_ub : ∀ l ∈ Validate.labelsOf body1, st_mid.usedLabels.contains l = true := by
                        intro l hl
                        have hms := mapSitesVI_rwl.mapSitesV_rwl (fun k => tbl.getD k k) body0
                        rw [hms.2.2] at hl
                        have hrc := renameCopyI_rwl.renameCopy_rwl base pfx exit ds fn.body
                        obtain ⟨lb, hlb, rfl⟩ := hrc.2.2 l hl
                        exact hub_mem lb hlb
                      obtain ⟨hh_b, hul_b, hub_b, hloc_b, hsim_b⟩ :=
                        replayL_sim fuel' m D pfx hpfx body1 body2 st_mid st' S_inner
                          hrep_body hS_inner_ul hbody1_S hbody1_ub
                      -- Disjointness facts from `hul_disj`
                      have hU_not_S : ∀ id, U id → ¬ S (base + id) := fun id hid hSb => by
                        have ht := hSul (base + id) hSb
                        rw [hul_disj id hid] at ht; cases ht
                      have hds_disj : ∀ d ∈ ds, ∀ id, U id → base + id ≠ d := fun d hd id hid heq =>
                        hU_not_S id hid (heq ▸ hS d (by simp [Validate.writesOfI, hd]))
                      have hparams_not_S : ∀ p ∈ fn.params, ¬ S (base + p) := fun p hp =>
                        hU_not_S p (by unfold U Validate.funcLocalIds; rw [mem_dedup]; simp [hp])
                      have hargs_S : ∀ a ∈ args, OpIn S a := fun a hmem => by
                        cases a with
                        | imm _ _ => trivial
                        | «local» id => exact hS id (by simp [Validate.readsOfI]; exact Or.inl ⟨.local id, hmem, rfl⟩)
                      have hfn_U : ∀ id ∈ Validate.readsOf fn.body ++ Validate.writesOf fn.body, U id := by
                        intro id hid
                        unfold U Validate.funcLocalIds
                        rw [mem_dedup]
                        simp only [List.mem_append] at hid ⊢
                        rcases hid with hr | hw
                        · exact Or.inr hr
                        · exact Or.inl (Or.inr hw)
                      have hfn_lab : ∀ l ∈ Validate.labelsOf fn.body, s!"{pfx}_{base}_{l}" ≠ exit :=
                        fun l hl => (hub_disj l hl).1
                      have hpa_eq : fn.params.length = args.length := beq_iff_eq.mp hpa
                      have hrd_eq : fn.results.length = ds.length := beq_iff_eq.mp hrd
                      refine ⟨hh_b, fun x hx => hul_b x (hul_mono x hx),
                        fun l hl => hub_b l (hub_mono l (by simp [Std.HashSet.contains_insert, hl])),
                        fun l hl => ?_, fun n σ1 σ2 o1 hex ho ha => ?_⟩
                      · rcases hloc_b l hl with hmid | hnew
                        · simp only [st_mid, Array.toList_append, List.mem_append] at hmid
                          rcases hmid with hold | hfr
                          · exact Or.inl hold
                          · simp only [fresh, List.toList_toArray, List.mem_map] at hfr
                            obtain ⟨l0, hl0, rfl⟩ := hfr
                            refine Or.inr (hul_disj l0.id ?_)
                            unfold Validate.funcLocalIds
                            rw [mem_dedup]
                            simp only [List.mem_append, List.mem_map]
                            exact Or.inl (Or.inl (Or.inl ⟨l0, hl0, rfl⟩))
                        · exact Or.inr (Bool.eq_false_iff.mpr fun ht => by
                            have := hul_mono l.id ht; rw [this] at hnew; cases hnew)
                      · -- Simulation of the inlined direct call
                        cases n with
                        | zero => simp [execMod] at hex; exact absurd hex.symm ho
                        | succ n =>
                          simp only [execMod, hf] at hex
                          cases hm : args.mapM (opnd σ1.st) with
                          | none => simp only [hm] at hex; exact absurd hex.symm ho
                          | some vs =>
                            simp only [hm] at hex
                            have hlen_vs : vs.length = args.length := by
                              have : ∀ (as : List Operand) (ys : List Nat), as.mapM (opnd σ1.st) = some ys → ys.length = as.length := by
                                intro as; induction as with
                                | nil => intro ys h'; simp at h'; subst h'; rfl
                                | cons a as' ih' =>
                                  intro ys h'; simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at h'
                                  obtain ⟨_, _, ys', hys', heq⟩ := h'
                                  simp only [pure, Option.some.injEq] at heq; subst heq
                                  simp [ih' ys' hys']
                              exact this args vs hm
                            have hchk : (fn.params.length == vs.length && fn.results.length == ds.length) = true := by
                              simp [hpa_eq, hrd_eq, hlen_vs]
                            simp only [hchk, ↓reduceIte] at hex
                            have hm2 : args.mapM (opnd σ2.st) = some vs := by
                              rw [mapM_opnd_agreeOn ha args hargs_S]; exact hm
                            -- Step A: run `init` from `σ2`
                            have hr_empty : RenameRel base (fun _ => True)
                                { st := { env := {}, world := σ2.st.world, regs := σ2.st.regs }, nextReg := σ2.nextReg } σ2 :=
                              ⟨rfl, rfl, rfl, fun id v _ hget => by simp at hget⟩
                            obtain ⟨σ2_init, hinit_exec, hinit_ag, hinit_ren⟩ :=
                              execMod_init m D base S fn.params args vs {} σ2 hm2 hpa_eq hparams_not_S hargs_S hr_empty
                            let cσ : ModState := {
                              st := { env := (fn.params.zip vs).foldl (fun acc (p, v) => acc.insert p v) {},
                                      world := σ1.st.world, regs := σ1.st.regs },
                              nextReg := σ1.nextReg }
                            have hinit_ren_cσ : RenameRel base U cσ σ2_init := by
                              refine ⟨hinit_ren.1.trans ha.1.symm, hinit_ren.2.1.trans ha.2.1.symm,
                                hinit_ren.2.2.1.trans ha.2.2.1.symm, fun id v _ hget => hinit_ren.2.2.2 id v trivial hget⟩
                            have hag_init : AgreeOn S σ1 σ2_init := AgreeOn.trans ha hinit_ag
                            change (match execMod m D n fn.body cσ with
                              | .ret rvs w' regs' nr' =>
                                if rvs.length == ds.length then
                                  execMod m D n []
                                    (ModState.setMany { st := { σ1.st with world := w', regs := regs' }, nextReg := nr' } ds rvs)
                                else .err
                              | .next cσ' =>
                                if fn.results.isEmpty then
                                  execMod m D n []
                                    { st := { σ1.st with world := cσ'.st.world, regs := cσ'.st.regs }, nextReg := cσ'.nextReg }
                                else .err
                              | .trap r w' => .trap r w'
                              | _ => .err) = o1 at hex
                            -- Step B + C + D + E by cases on `execMod m D n fn.body cσ`
                            cases hcb : execMod m D n fn.body cσ with
                            | err => simp only [hcb] at hex; exact absurd hex.symm ho
                            | br _ _ => simp only [hcb] at hex; exact absurd hex.symm ho
                            | ret rvs w' regs' nr' =>
                              simp only [hcb] at hex
                              by_cases hrvs : (rvs.length == ds.length) = true
                              · simp only [hrvs, ↓reduceIte] at hex
                                cases n with
                                | zero => simp [execMod] at hex; exact absurd hex.symm ho
                                | succ n' =>
                                  simp only [execMod] at hex; subst hex
                                  have hren := renameCopy_execMod m D base pfx exit ds U hds_disj (n' + 1) fn.body cσ σ2_init
                                    (.ret rvs w' regs' nr') hcb (by simp) hinit_ren_cσ hfn_U hfn_lab (beq_iff_eq.mp hrvs)
                                  obtain ⟨k1, σ2_b, hk1, hw', hrg', hnr', hsame⟩ := hren
                                  have hk1_ms : execMod m D k1 body1 σ2_init = .br exit σ2_b := by
                                    rw [mapSitesV_execMod]; exact hk1
                                  obtain ⟨k2, o2', hk2, hrel2⟩ :=
                                    hsim_b k1 σ2_init σ2_init (.br exit σ2_b) hk1_ms (by simp) (AgreeOn.refl S_inner σ2_init)
                                  cases o2' with
                                  | br l2 σ2_b' =>
                                    obtain ⟨rfl, hag_b⟩ := hrel2
                                    have hag_b_S : AgreeOn S σ2_b σ2_b' := AgreeOn.mono (fun x hx => Or.inl hx) hag_b
                                    have hag_fin : AgreeOn S
                                        (ModState.setMany { st := { σ1.st with world := w', regs := regs' }, nextReg := nr' } ds rvs) σ2_b := by
                                      have hset_ag : AgreeOn S (σ1.setMany ds rvs) (σ2_init.setMany ds rvs) :=
                                        agreeOn_setMany ds rvs σ1 σ2_init hag_init
                                      have hset_fields : ∀ (ds0 : List LocalId) (vs0 : List Nat) (s0 s1 : ModState),
                                          (s0.setMany ds0 vs0).st.world = s0.st.world ∧
                                          (s0.setMany ds0 vs0).st.regs = s0.st.regs ∧
                                          (s0.setMany ds0 vs0).nextReg = s0.nextReg ∧
                                          (s0.st.env = s1.st.env → (s0.setMany ds0 vs0).st.env = (s1.setMany ds0 vs0).st.env) := by
                                        intro ds0; induction ds0 with
                                        | nil => intro _ _ _; exact ⟨rfl, rfl, rfl, fun h => h⟩
                                        | cons d0 ds0 ihd =>
                                          intro vs0 s0 s1; cases vs0 with
                                          | nil => exact ⟨rfl, rfl, rfl, fun h => h⟩
                                          | cons v0 vs0 =>
                                            obtain ⟨h1, h2, h3, h4⟩ := ihd vs0 (s0.set d0 v0) (s1.set d0 v0)
                                            exact ⟨h1, h2, h3, fun he => h4 (by simp [ModState.set, State.set, he])⟩
                                      obtain ⟨hf1, hf2, hf3, hf4⟩ := hset_fields ds rvs
                                        { st := { σ1.st with world := w', regs := regs' }, nextReg := nr' } σ1
                                      refine ⟨hf1.trans hw'.symm, hf2.trans hrg'.symm, hf3.trans hnr'.symm, fun x hx => ?_⟩
                                      rw [hsame x (fun id hid heq => hU_not_S id hid (heq ▸ hx))]
                                      rw [hset_ag.2.2.2 x hx, hf4 rfl]
                                    have hblk : execMod m D (k2 + 2) [.block exit body2] σ2_init = .next σ2_b' := by
                                      simp only [execMod]
                                      rw [execMod_mono m D k2 1 _ _ (by rw [hk2]; simp), hk2]
                                      simp only [↓reduceIte, execMod]
                                    refine ⟨(fn.params.length + 1) + (k2 + 2), .next σ2_b', ?_, AgreeOn.trans hag_fin hag_b_S⟩
                                    exact execMod_append_ge m D (fn.params.length + 1) (k2 + 2) _ [.block exit body2] σ2
                                      (.next σ2_b') (by rw [hinit_exec]; simp)
                                      (by rw [hinit_exec]; simp [thenKMod, hblk]) (by simp)
                                  | _ => simp [ModOutRel] at hrel2
                              · simp only [hrvs, Bool.false_eq_true, ↓reduceIte] at hex; exact absurd hex.symm ho
                            | next cσ' =>
                              simp only [hcb] at hex
                              by_cases hemp : fn.results.isEmpty = true
                              · simp only [hemp, ↓reduceIte] at hex
                                cases n with
                                | zero => simp [execMod] at hex; exact absurd hex.symm ho
                                | succ n' =>
                                  simp only [execMod] at hex; subst hex
                                  have hren := renameCopy_execMod m D base pfx exit ds U hds_disj (n' + 1) fn.body cσ σ2_init
                                    (.next cσ') hcb (by simp) hinit_ren_cσ hfn_U hfn_lab
                                  obtain ⟨k1, σ2_b, hk1, hren', hsame⟩ := hren
                                  have hk1_ms : execMod m D k1 body1 σ2_init = .next σ2_b := by
                                    rw [mapSitesV_execMod]; exact hk1
                                  obtain ⟨k2, o2', hk2, hrel2⟩ :=
                                    hsim_b k1 σ2_init σ2_init (.next σ2_b) hk1_ms (by simp) (AgreeOn.refl S_inner σ2_init)
                                  cases o2' with
                                  | next σ2_b' =>
                                    have hag_b_S : AgreeOn S σ2_b σ2_b' := AgreeOn.mono (fun x hx => Or.inl hx) hrel2
                                    have hag_fin : AgreeOn S
                                        { st := { σ1.st with world := cσ'.st.world, regs := cσ'.st.regs }, nextReg := cσ'.nextReg } σ2_b := by
                                      refine ⟨hren'.1.symm, hren'.2.1.symm, hren'.2.2.1.symm, fun x hx => ?_⟩
                                      rw [hsame x (fun id hid heq => hU_not_S id hid (heq ▸ hx))]
                                      exact hag_init.2.2.2 x hx
                                    have hblk : execMod m D (k2 + 2) [.block exit body2] σ2_init = .next σ2_b' := by
                                      simp only [execMod]
                                      rw [execMod_mono m D k2 1 _ _ (by rw [hk2]; simp), hk2]
                                    refine ⟨(fn.params.length + 1) + (k2 + 2), .next σ2_b', ?_, AgreeOn.trans hag_fin hag_b_S⟩
                                    exact execMod_append_ge m D (fn.params.length + 1) (k2 + 2) _ [.block exit body2] σ2
                                      (.next σ2_b') (by rw [hinit_exec]; simp)
                                      (by rw [hinit_exec]; simp [thenKMod, hblk]) (by simp)
                                  | _ => simp [ModOutRel] at hrel2
                              · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hex; exact absurd hex.symm ho
                            | trap r w' =>
                              simp only [hcb] at hex; subst hex
                              have hren := renameCopy_execMod m D base pfx exit ds U hds_disj n fn.body cσ σ2_init
                                (.trap r w') hcb (by simp) hinit_ren_cσ hfn_U hfn_lab
                              obtain ⟨k1, hk1⟩ := hren
                              have hk1_ms : execMod m D k1 body1 σ2_init = .trap r w' := by
                                rw [mapSitesV_execMod]; exact hk1
                              obtain ⟨k2, o2', hk2, hrel2⟩ :=
                                hsim_b k1 σ2_init σ2_init (.trap r w') hk1_ms (by simp) (AgreeOn.refl S_inner σ2_init)
                              cases o2' with
                              | trap r2 w2 =>
                                obtain ⟨rfl, rfl⟩ := hrel2
                                have hblk : execMod m D (k2 + 1) [.block exit body2] σ2_init = .trap r w' := by
                                  simp only [execMod, hk2]
                                refine ⟨(fn.params.length + 1) + (k2 + 1), .trap r w', ?_, rfl, rfl⟩
                                exact execMod_append_ge m D (fn.params.length + 1) (k2 + 1) _ [.block exit body2] σ2
                                  (.trap r w') (by rw [hinit_exec]; simp)
                                  (by rw [hinit_exec]; simp [thenKMod, hblk]) (by simp)
                              | _ => simp [ModOutRel] at hrel2
                · simp only [hdp, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind] at h
                  cases h
              · simp only [hrd, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind] at h
                cases h
            · simp only [hpa, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, StateT.lift, Except.bind] at h
              cases h
        · simp only [hv, ↓reduceIte, pure, StateT.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact replaySim_id m D S _ st { st with visits := st.visits + 1 } rfl rfl rfl rfl hS
  | bin _ _ _ _ _ | not _ _ _ | zext _ _ _ _ | trunc _ _ _ _ | sext _ _ _ _
  | select _ _ _ _ _ | mov _ _ | alloca _ _ _ | dataAddr _ _ | addr _ _
  | load _ _ _ | store _ _ _ | memset _ _ _ | memcpy _ _ _
  | prim _ _ _ | vload _ _ _ _ | vstore _ _ _ _ | par _ _ _
  | copyBytes _ _ _ | fillBytes _ _ _ | halloc _ _ _ | hfree _ | hrealloc _ _ _
  | arenaEnter _ | arenaExit _ | assume _ _ | br _ | brIf _ _ | ret _ | trap _ _ =>
    simp only [Validate.replayI, pure, StateT.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact replaySim_id m D S _ st st rfl rfl rfl rfl hS
termination_by (fuel, sizeOf i)

/-- `replayI_sim` for the arms of a switch: the keys are kept, each arm's code simulated. -/
theorem replayA_sim (fuel : Nat) (m : Module) (D : DataEnv) (pfx : String) (hpfx : pfx ≠ "inl") :
    ∀ (as as' : List (List Nat × List Inst)) (st st' : Validate.Replay) (S : LocalId → Prop),
    (Validate.replayA fuel m pfx as).run st = .ok (as', st') →
    (∀ x, S x → st.usedLocals.contains x = true) →
    (∀ x ∈ Validate.readsOfArms as ++ Validate.writesOfArms as, S x) →
    (∀ l ∈ Validate.labelsOfArms as, st.usedLabels.contains l = true) →
    st'.hoisted = st.hoisted ∧
    (∀ x, st.usedLocals.contains x = true → st'.usedLocals.contains x = true) ∧
    (∀ l, st.usedLabels.contains l = true → st'.usedLabels.contains l = true) ∧
    (∀ l ∈ st'.locals.toList, l ∈ st.locals.toList ∨ st.usedLocals.contains l.id = false) ∧
    ArmsSim m D S as as'
  | [], as', st, st', S, h, hSul, hS, hUb => by
    simp only [Validate.replayA, pure, StateT.pure, StateT.run] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ hx => hx, fun _ hl => hl, fun _ hl => Or.inl hl, trivial⟩
  | (k, b) :: rest, as', st, st', S, h, hSul, hS, hUb => by
    simp only [Validate.replayA] at h
    obtain ⟨b', st1, hrepb, hrest⟩ := stateT_bind_ok h
    obtain ⟨r', st2, hrepr, hret⟩ := stateT_bind_ok hrest
    simp only [pure, StateT.pure, StateT.run] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hSb : ∀ x ∈ Validate.readsOf b ++ Validate.writesOf b, S x := fun x hx => by
      apply hS x; simp only [Validate.readsOfArms, Validate.writesOfArms, List.mem_append] at hx ⊢
      rcases hx with h' | h'; exact Or.inl (Or.inl h'); exact Or.inr (Or.inl h')
    have hSr : ∀ x ∈ Validate.readsOfArms rest ++ Validate.writesOfArms rest, S x := fun x hx => by
      apply hS x; simp only [Validate.readsOfArms, Validate.writesOfArms, List.mem_append] at hx ⊢
      rcases hx with h' | h'; exact Or.inl (Or.inr h'); exact Or.inr (Or.inr h')
    have hUbb : ∀ l ∈ Validate.labelsOf b, st.usedLabels.contains l = true := fun l hl =>
      hUb l (by simp [Validate.labelsOfArms, hl])
    have hUbr : ∀ l ∈ Validate.labelsOfArms rest, st.usedLabels.contains l = true := fun l hl =>
      hUb l (by simp [Validate.labelsOfArms, hl])
    obtain ⟨hh1, hul1, hub1, hloc1, hsim1⟩ :=
      replayL_sim fuel m D pfx hpfx b b' st st1 S hrepb hSul hSb hUbb
    obtain ⟨hh2, hul2, hub2, hloc2, hsim2⟩ :=
      replayA_sim fuel m D pfx hpfx rest r' st1 st' S hrepr
        (fun x hx => hul1 x (hSul x hx)) hSr (fun l hl => hub1 l (hUbr l hl))
    refine ⟨hh2.trans hh1, fun x hx => hul2 x (hul1 x hx), fun l hl => hub2 l (hub1 l hl),
      fun l hl => ?_, ⟨rfl, hsim1, hsim2⟩⟩
    rcases hloc2 l hl with h' | h'
    · exact hloc1 l h'
    · exact Or.inr (Bool.eq_false_iff.mpr fun ht => by rw [hul1 l.id ht] at h'; cases h')
termination_by as => (fuel, sizeOf as)
decreasing_by
  all_goals
    apply Prod.Lex.right
    simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
    omega

/-- End-to-end simulation of `Validate.replayL` (for non-hoisting passes, `pfx ≠ "inl"`). -/
theorem replayL_sim (fuel : Nat) (m : Module) (D : DataEnv) (pfx : String) (hpfx : pfx ≠ "inl")
    (xs xs' : List Inst) (st st' : Validate.Replay) (S : LocalId → Prop)
    (h : (Validate.replayL fuel m pfx xs).run st = .ok (xs', st'))
    (hSul : ∀ x, S x → st.usedLocals.contains x = true)
    (hS : ∀ x ∈ Validate.readsOf xs ++ Validate.writesOf xs, S x)
    (hUb : ∀ l ∈ Validate.labelsOf xs, st.usedLabels.contains l = true) :
    ReplaySimProp m D S xs xs' st st' := by
  cases xs with
  | nil =>
    simp only [Validate.replayL, pure, StateT.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ hx => hx, fun _ hl => hl, fun _ hl => Or.inl hl,
      fun n σ1 σ2 o1 hex ho ha => by
        cases n with
        | zero => simp [execMod] at hex; exact absurd hex.symm ho
        | succ n' => simp only [execMod] at hex; subst hex; exact ⟨1, .next σ2, rfl, ha⟩⟩
  | cons i rest =>
    simp only [Validate.replayL] at h
    obtain ⟨h1, st1, hrepI, hrest⟩ := stateT_bind_ok h
    obtain ⟨t1, st2, hrepL, hret⟩ := stateT_bind_ok hrest
    simp only [pure, StateT.pure, StateT.run, Except.ok.injEq, Prod.mk.injEq] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hSi : ∀ x ∈ Validate.readsOfI i ++ Validate.writesOfI i, S x := fun x hx => by
      apply hS x; simp only [Validate.readsOf, Validate.writesOf, List.mem_append] at hx ⊢
      rcases hx with h' | h'; exact Or.inl (Or.inl h'); exact Or.inr (Or.inl h')
    have hSr : ∀ x ∈ Validate.readsOf rest ++ Validate.writesOf rest, S x := fun x hx => by
      apply hS x; simp only [Validate.readsOf, Validate.writesOf, List.mem_append] at hx ⊢
      rcases hx with h' | h'; exact Or.inl (Or.inr h'); exact Or.inr (Or.inr h')
    have hUbi : ∀ l ∈ Validate.labelsOfI i, st.usedLabels.contains l = true := fun l hl =>
      hUb l (by simp [Validate.labelsOf, hl])
    have hUbr : ∀ l ∈ Validate.labelsOf rest, st.usedLabels.contains l = true := fun l hl =>
      hUb l (by simp [Validate.labelsOf, hl])
    obtain ⟨hh1, hul1, hub1, hloc1, hsim1⟩ := replayI_sim fuel m D pfx hpfx i h1 st st1 S hrepI hSul hSi hUbi
    obtain ⟨hh2, hul2, hub2, hloc2, hsim2⟩ :=
      replayL_sim fuel m D pfx hpfx rest t1 st1 st' S hrepL
        (fun x hx => hul1 x (hSul x hx)) hSr (fun l hl => hub1 l (hUbr l hl))
    refine ⟨hh2.trans hh1, fun x hx => hul2 x (hul1 x hx), fun l hl => hub2 l (hub1 l hl),
      fun l hl => ?_, fun n σ1 σ2 o1 hex ho ha => ?_⟩
    · rcases hloc2 l hl with h' | h'
      · exact hloc1 l h'
      · exact Or.inr (Bool.eq_false_iff.mpr fun ht => by rw [hul1 l.id ht] at h'; cases h')
    · have hex_app : execMod m D n ([i] ++ rest) σ1 = o1 := hex
      have hne_app : execMod m D n ([i] ++ rest) σ1 ≠ .err := by rw [hex_app]; exact ho
      have hsplit := execMod_append_le m D n [i] rest σ1 hne_app
      rw [hex_app] at hsplit
      cases hi_out : execMod m D n [i] σ1 with
      | err => simp only [hi_out, thenKMod] at hsplit; exact absurd hsplit ho
      | next σ1' =>
        simp only [hi_out, thenKMod] at hsplit
        obtain ⟨k1, o2', hk1, hrel1⟩ := hsim1 n σ1 σ2 _ hi_out (by simp) ha
        cases o2' with
        | next σ2' =>
          obtain ⟨k2, o2, hk2, hrel2⟩ := hsim2 n σ1' σ2' o1 hsplit.symm ho hrel1
          have ho2_ne : o2 ≠ .err := by cases o1 <;> cases o2 <;> simp [ModOutRel] at hrel2 ⊢
          refine ⟨k1 + k2, o2, ?_, hrel2⟩
          exact execMod_append_ge m D k1 k2 h1 t1 σ2 o2 (by rw [hk1]; simp)
            (by rw [hk1]; simp [thenKMod, hk2]) ho2_ne
        | _ => simp [ModOutRel] at hrel1
      | br l σ1' =>
        simp only [hi_out, thenKMod] at hsplit; subst hsplit
        obtain ⟨k1, o2', hk1, hrel1⟩ := hsim1 n σ1 σ2 _ hi_out (by simp) ha
        cases o2' with
        | br l2 σ2' =>
          exact ⟨k1 + 0, .br l2 σ2',
            execMod_append_ge m D k1 0 h1 t1 σ2 _ (by rw [hk1]; simp) (by rw [hk1]; rfl) (by simp), hrel1⟩
        | _ => simp [ModOutRel] at hrel1
      | ret rvs w' r' nr' =>
        simp only [hi_out, thenKMod] at hsplit; subst hsplit
        obtain ⟨k1, o2', hk1, hrel1⟩ := hsim1 n σ1 σ2 _ hi_out (by simp) ha
        cases o2' with
        | ret rvs2 w2 r2 nr2 =>
          exact ⟨k1 + 0, .ret rvs2 w2 r2 nr2,
            execMod_append_ge m D k1 0 h1 t1 σ2 _ (by rw [hk1]; simp) (by rw [hk1]; rfl) (by simp), hrel1⟩
        | _ => simp [ModOutRel] at hrel1
      | trap r w' =>
        simp only [hi_out, thenKMod] at hsplit; subst hsplit
        obtain ⟨k1, o2', hk1, hrel1⟩ := hsim1 n σ1 σ2 _ hi_out (by simp) ha
        cases o2' with
        | trap r2 w2 =>
          exact ⟨k1 + 0, .trap r2 w2,
            execMod_append_ge m D k1 0 h1 t1 σ2 _ (by rw [hk1]; simp) (by rw [hk1]; rfl) (by simp), hrel1⟩
        | _ => simp [ModOutRel] at hrel1
termination_by (fuel, sizeOf xs)
end

-- `tyMap` preservation when appending locals disjoint from `p` and mutating only `mutable`
private theorem tyMap_foldl_disj (extra : List Local) (p : LocalId)
    (hdisj : ∀ l ∈ extra, l.id ≠ p) :
    ∀ (acc : Std.HashMap LocalId VTy),
      (extra.foldl (fun m l => if m.contains l.id then m else m.insert l.id l.ty) acc).get? p =
      acc.get? p := by
  induction extra with
  | nil => intro acc; rfl
  | cons l rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih (fun l' hl' => hdisj l' (List.mem_cons_of_mem l hl'))]
    split
    · rfl
    · have hne : l.id ≠ p := hdisj l (List.mem_cons_self ..)
      simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_false_of_ne hne]

private theorem tyMap_foldl_map_mut (ls : List Local) (slots : List LocalId) :
    ∀ (acc : Std.HashMap LocalId VTy),
      ((ls.map fun l => if slots.contains l.id then { l with mutable := true } else l).foldl
        (fun m l => if m.contains l.id then m else m.insert l.id l.ty) acc) =
      ls.foldl (fun m l => if m.contains l.id then m else m.insert l.id l.ty) acc := by
  induction ls with
  | nil => intro acc; rfl
  | cons l rest ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons]
    have hstep : (let l' := if slots.contains l.id then { l with mutable := true } else l
        if acc.contains l'.id then acc else acc.insert l'.id l'.ty) =
        (if acc.contains l.id then acc else acc.insert l.id l.ty) := by
      split <;> rfl
    simpa only [hstep] using ih (if acc.contains l.id then acc else acc.insert l.id l.ty)

/-- End-to-end soundness of `Validate.expandInlined` for body inlining (`always = []`):
whenever `expandInlined m f [] inlBody = .ok f'`, `f'` refines `f` under full module
semantics `MemSem.RefinesMod` (arbitrary memory, regions, direct calls, and structured
control flow including loops). -/
theorem expandInlined_refinesMod (m : Module) (D : DataEnv) (f f' : Func)
    (inlBody : List Validate.InlinedCall)
    (h : Validate.expandInlined m f [] inlBody = .ok f') :
    RefinesMod m D f f' := by
  unfold Validate.expandInlined at h
  by_cases hemp : inlBody.isEmpty = true
  · simp only [List.forIn_cons, List.forIn_nil, List.isEmpty_nil,
      ↓reduceIte, hemp, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at h
    subst h
    intro args w0 fuel r hr
    exact ⟨fuel, hr⟩
  · simp only [List.forIn_cons, List.forIn_nil, List.isEmpty_nil,
      ↓reduceIte, hemp, Bool.false_eq_true, pure, Except.pure, bind, Except.bind, Validate.replay,
      get, getThe, MonadStateOf.get, StateT.get, StateT.bind, StateT.run] at h
    let ul : Std.HashSet LocalId := (Validate.funcLocalIds f).foldl (fun s x => s.insert x) {}
    let ub : Std.HashSet String := (Validate.labelsOf f.body).foldl (fun s l => s.insert l) {}
    let st0 : Validate.Replay := { todo := inlBody, usedLocals := ul, usedLabels := ub }
    cases hrep : (Validate.replayL inlBody.length m "opt_inline" f.body).run st0 with
    | error e =>
      simp only [StateT.run] at hrep
      rw [hrep] at h; cases h
    | ok p =>
      rcases p with ⟨b, st⟩
      simp only [StateT.run] at hrep
      rw [hrep] at h
      dsimp only at h
      by_cases htodo : st.todo.isEmpty = true
      · simp only [htodo, ↓reduceIte, Except.ok.injEq] at h
        subst h
        let S : LocalId → Prop := fun x => x ∈ Validate.funcLocalIds f
        have hSul : ∀ x, S x → st0.usedLocals.contains x = true := fun x hx =>
          (hashSet_foldl_contains (Validate.funcLocalIds f) {} x).mpr (Or.inr ⟨x, hx, beq_self_eq_true x⟩)
        have hS : ∀ x ∈ Validate.readsOf f.body ++ Validate.writesOf f.body, S x := fun x hx => by
          unfold S Validate.funcLocalIds
          rw [mem_dedup]
          simp only [List.mem_append] at hx ⊢
          rcases hx with hr | hw
          · exact Or.inr hr
          · exact Or.inl (Or.inr hw)
        have hUb : ∀ l ∈ Validate.labelsOf f.body, st0.usedLabels.contains l = true := fun l hl =>
          (hashSet_foldl_contains (Validate.labelsOf f.body) {} l).mpr (Or.inr ⟨l, hl, beq_self_eq_true l⟩)
        obtain ⟨hh, _, _, hloc, hsim⟩ :=
          replayL_sim inlBody.length m D "opt_inline" (by decide) f.body b st0 st S hrep hSul hS hUb
        -- `st.hoisted = #[]`, so `st.hoisted.toList ++ b = b`
        have hhoist : st.hoisted.toList = [] := by rw [hh]
        -- `FlowSem.argsOk` is preserved because newly added locals cannot collide with `f.params`
        let f_out : Func := {
          f with
          body := st.hoisted.toList ++ b
          locals := (f.locals ++ st.locals.toList).map fun l =>
            if st.slots.contains l.id then { l with mutable := true } else l
        }
        have hty_param : ∀ p ∈ f.params, (FlowSem.tyMap f_out).get? p = (FlowSem.tyMap f).get? p := by
          intro p hp
          simp only [FlowSem.tyMap, f_out]
          rw [tyMap_foldl_map_mut, List.foldl_append]
          apply tyMap_foldl_disj st.locals.toList p
          intro l hl heq
          rcases hloc l hl with h0 | hnew
          · simp [st0] at h0
          · have hpmem : p ∈ Validate.funcLocalIds f := by
              unfold Validate.funcLocalIds; rw [mem_dedup]; simp [hp]
            have ht := hSul p hpmem
            rw [← heq] at ht
            rw [hnew] at ht; cases ht
        have hargsOk : ∀ args, FlowSem.argsOk f_out args = FlowSem.argsOk f args := by
          intro args
          simp only [FlowSem.argsOk, f_out]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true]
          refine ⟨fun h1 pv hpv => ?_, fun h1 pv hpv => ?_⟩
          · rw [← hty_param pv.1 (List.of_mem_zip hpv).1]; exact h1 pv hpv
          · rw [hty_param pv.1 (List.of_mem_zip hpv).1]; exact h1 pv hpv
        -- Finish `RefinesMod`
        intro args w0 fuel r hr
        unfold runMod at hr ⊢
        rw [hargsOk args]
        by_cases haok : (!FlowSem.argsOk f args) = true
        · simp only [haok, ↓reduceIte] at hr; cases hr
        · simp only [haok, Bool.false_eq_true, ↓reduceIte] at hr ⊢
          let σ0 : ModState := {
            st := { env := (f.params.zip args).foldl (fun acc x => acc.insert x.1 x.2) {},
                    world := w0 },
            nextReg := 0 }
          change (match execMod m D fuel f.body σ0 with
            | .ret vs w _ _ => some (.ret vs w)
            | .trap r w => some (.trap r w)
            | .next σ' => if f.results.isEmpty then some (.ret [] σ'.st.world) else none
            | _ => none) = some r at hr
          cases hex : execMod m D fuel f.body σ0 with
          | err => simp only [hex] at hr; cases hr
          | br _ _ => simp only [hex] at hr; cases hr
          | ret vs w _ _ =>
            simp only [hex, Option.some.injEq] at hr; subst hr
            obtain ⟨k, o2, hk, hrel⟩ := hsim fuel σ0 σ0 _ hex (by simp) (AgreeOn.refl S σ0)
            cases o2 with
            | ret vs2 w2 _ _ =>
              obtain ⟨rfl, rfl, _, _⟩ := hrel
              refine ⟨k, ?_⟩
              simp only [hhoist, List.nil_append]
              change (match execMod m D k b σ0 with
                | .ret vs w _ _ => some (Res.ret vs w)
                | .trap r w => some (Res.trap r w)
                | .next σ' => if f.results.isEmpty then some (Res.ret [] σ'.st.world) else none
                | _ => none) = _
              rw [hk]
            | _ => simp [ModOutRel] at hrel
          | trap tr w =>
            simp only [hex, Option.some.injEq] at hr; subst hr
            obtain ⟨k, o2, hk, hrel⟩ := hsim fuel σ0 σ0 _ hex (by simp) (AgreeOn.refl S σ0)
            cases o2 with
            | trap tr2 w2 =>
              obtain ⟨rfl, rfl⟩ := hrel
              refine ⟨k, ?_⟩
              simp only [hhoist, List.nil_append]
              change (match execMod m D k b σ0 with
                | .ret vs w _ _ => some (Res.ret vs w)
                | .trap r w => some (Res.trap r w)
                | .next σ' => if f.results.isEmpty then some (Res.ret [] σ'.st.world) else none
                | _ => none) = _
              rw [hk]
            | _ => simp [ModOutRel] at hrel
          | next σ1' =>
            simp only [hex] at hr
            by_cases hres : f.results.isEmpty = true
            · simp only [hres, ↓reduceIte, Option.some.injEq] at hr; subst hr
              obtain ⟨k, o2, hk, hrel⟩ := hsim fuel σ0 σ0 _ hex (by simp) (AgreeOn.refl S σ0)
              cases o2 with
              | next σ2' =>
                refine ⟨k, ?_⟩
                simp only [hhoist, List.nil_append]
                change (match execMod m D k b σ0 with
                  | .ret vs w _ _ => some (Res.ret vs w)
                  | .trap r w => some (Res.trap r w)
                  | .next σ' => if f.results.isEmpty then some (Res.ret [] σ'.st.world) else none
                  | _ => none) = _
                rw [hk]; simp only [hres, ↓reduceIte, hrel.1]
              | _ => simp [ModOutRel] at hrel
            · simp only [hres, Bool.false_eq_true, ↓reduceIte] at hr; cases hr
      · simp only [htodo, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h
        cases h

end Clever.Flow.MemSem
