import Clever.Flow.Interp
import Clever.Flow.SchedCheck

/-!
# Clever.Flow.SchedSem — a total model of the Flow machine, for the scheduler's proofs

`Interp.exec` (the reference machine) is a `partial def` over the compiled form, so the Lean
kernel can prove nothing about it. This file restates its semantics as a total function on
`Flow.Inst` (`exec`, `execL`), instruction by instruction, using the interpreter's own
definitions for every value and memory operation (`binRV`, `notRV`, `truncRV`, `sextRV`,
`RV`, `ldRV`, `stBytes`, `loadLE`, `storeLE`, `fill`, `Mem.read`, `Mem.write`, the `Heap`
functions, `Prim.eval`). `SchedProofs` proves the scheduler's validator sound against it.

Where the model differs from `Interp.exec`, and why:

* **Calls** (direct, `extern`, `par`) go to an oracle, `Ctx.call`: any function of the
  callee, the argument values, the whole memory and the stack pointer. Every theorem holds
  for every oracle, so for whatever the callee (or the host) does.
* **Fuel** is spent only by loop iterations (`loopIter`); the interpreter's per-instruction
  budget and call depth are resource limits, not semantics. A reordering executes the same
  instructions, so it needs the same number of loop iterations.
* **Reading an uninitialized local** in a value operation (`bin`, `not`, `zext`, `trunc`,
  `sext`, `select`, `mov`, `prim`) or in a branch condition (`ite`, `brIf`) yields `undef`
  (a condition `undef` is false) instead of the interpreter's error. The interpreter reports
  such a read as a broken dominance invariant of Lower/Legalize; on every run on which the
  interpreter does not report it the two agree. Making it non-fatal is what lets pure code
  move above a trap (as in C, where speculating an arithmetic operation is not undefined).
  Reads in addresses, stored values, call arguments, `assume`, `ret` and the heap
  operations keep the interpreter's error. The same holds for the two other failures of
  pure operations the interpreter can report: a primitive returning the wrong number of
  values, and an unknown data segment (the interpreter rejects both when it compiles).
* **Memory** is accessed only through `Mem.read` / `Mem.write` (the interpreter takes a
  shortcut on the flat memory for `load`, `store`, `memset` and `fillBytes` that computes the
  same bytes), and a flat access must also lie inside the byte array (the interpreter keeps
  the stack pointer inside it, so this never fails there).
* **Objects** (`restrict`, SPEC-v1 §3.4): an access through a pointer whose root
  (`SchedCheck.Root`, from `Env.roots`) is an `alloca`, a pointer parameter or a data
  segment must stay inside that root's object, `Ctx.obj`; otherwise the access is an error
  (undefined behaviour, as in C). The theorems assume only that the objects of distinct
  roots are disjoint and that data segments are read-only (`Ctx.Good`); they hold for every
  such assignment of objects, and say nothing about a run that leaves its objects.
* Branch targets are label names (the interpreter resolves them to depths; labels are
  unique in a function, which `Interp.compileModule` checks).
-/

namespace Clever.Flow.Sched.Sem

open Clever.Flow Interp

/-- What a call does: returns values and the new memory, traps, or fails. -/
inductive CallRes where
  | ret (vals : List RV) (M : Mem)
  | trap (r : TrapReason) (M : Mem)
  | err

/-- The context of a function activation. -/
structure Ctx where
  /-- The read-only data segments `[roLo, roHi)`. -/
  roLo : Nat
  roHi : Nat
  /-- The heap limit (`Module.limits.heap`). -/
  heapLimit : Nat
  /-- The address of every data segment. -/
  datas : List (String × Nat)
  /-- The Flow type of every local (for the arguments of float primitives). -/
  ltype : LocalId → VTy
  /-- The callee oracle: kind, callee, arguments, memory, stack pointer. -/
  call : CallKind → String → List RV → Mem → Nat → CallRes
  /-- `obj r x n`: the `n` bytes at `x` lie inside the object of root `r`. -/
  obj : Root → Nat → Nat → Bool

/-- Machine state: the locals, the memory, the stack pointer. -/
structure St where
  L : LocalId → RV
  M : Mem
  sp : Nat

/-- How an instruction (or a list) ends. -/
inductive Out where
  | ok (s : St)
  /-- Branching to the enclosing block or loop labelled `l`. -/
  | br (l : String) (s : St)
  | ret (vals : List RV) (M : Mem)
  | trap (r : TrapReason) (M : Mem)
  | err
  /-- Out of fuel (loop iterations). -/
  | oof

/-- A memory event of a run: an access through `a` of the `n` bytes at `x`, or a call
(which may touch any memory). -/
inductive Ev where
  | acc (a : Access) (x n : Nat)
  | all

/-- An outcome and the memory events that led to it. -/
structure Res where
  out : Out
  log : List Ev

def St.set (s : St) (d : LocalId) (v : RV) : St :=
  { s with L := fun x => if x = d then v else s.L x }

/-- `dsts[j] := vals[j]` in order (`undef` past the end of `vals`), as `Interp.setDsts`. -/
def St.setMany (s : St) : List LocalId → List RV → St
  | [], _ => s
  | d :: ds, vs => (s.set d (vs.headD .undef)).setMany ds vs.tail

def rdOp (s : St) : Operand → RV
  | .local id => s.L id
  | .imm _ n => RV.ofNat n

/-- The address of an access, as `Interp.evalAddr` computes it. -/
def accAddr (s : St) (a : Access) : Option Nat :=
  match rdOp s a.base with
  | .v base _ =>
    match a.index with
    | none => some (base.toNat + a.off)
    | some (i, sc) =>
      match rdOp s i with
      | .undef => none
      | r => some (base.toNat + r.toNat * sc + a.off)
  | _ => none

/-- The object check of an access (none for an unknown root). -/
def rootOk (σ : Ctx) (r : Root) (x n : Nat) : Bool :=
  match r with
  | .unknown => true
  | r => σ.obj r x n

/-- A flat access lies inside the byte array (a heap access is checked by `Heap`). -/
def inMem (M : Mem) (x n : Nat) : Bool := heapBase ≤ x || x + n ≤ M.b.size

def mread (σ : Ctx) (s : St) (a : Access) (x n : Nat) : Option ByteArray :=
  if rootOk σ a.root x n && inMem s.M x n then Mem.read s.M x n s.sp else none

def mwrite (σ : Ctx) (s : St) (a : Access) (x : Nat) (bs : ByteArray) : Option Mem :=
  if rootOk σ a.root x bs.size && inMem s.M x bs.size then
    Mem.write s.M x bs s.sp σ.roLo σ.roHi
  else none

/-- The Flow type of an operand. -/
def opTy (σ : Ctx) : Operand → VTy
  | .local id => σ.ltype id
  | .imm w _ => .bv w

/-- The signature a primitive is compiled with (`Interp.cinst`: a float primitive of a
module legalized for `w32` takes and gives limbs). -/
def primSig (σ : Ctx) (p : Prim) (ds : List LocalId) (args : List Operand) : Clever.Prim.Sig :=
  match p with
  | .float fp =>
    let fs := fp.flowSig
    if fs.params.length != args.length || fs.results.length != ds.length then fp.limbSig
    else if args.map (opTy σ) == fs.params && ds.map σ.ltype == fs.results then fs
    else fp.limbSig
  | _ => p.flowSig

/-- The values a primitive writes (all `undef` if an argument is, or if it returns the wrong
number of values). -/
def primVals (σ : Ctx) (p : Prim) (ds : List LocalId) (args : List Operand) (s : St) :
    List RV :=
  let vals := args.map (rdOp s)
  if vals.any (· matches .undef) then ds.map fun _ => .undef else
  let pvs := ((primSig σ p ds args).params.zip vals).map fun (t, r) => r.toPVal t
  let rs := p.eval pvs
  let rs := match p with
    | .float _ => if rs.length != ds.length then FloatPrim.splitLimbs rs else rs
    | _ => rs
  if rs.length != ds.length then ds.map fun _ => .undef else rs.map RV.ofPVal

/-- The bytes `vstore` writes. -/
def vstoreBytes (lane : W) (n : Nat) (lanes : Array Nat) : ByteArray :=
  let k := lane.bytes
  (List.range n).foldl (fun B j => storeLE B (j * k) (UInt64.ofNat (lanes.getD j 0)) k)
    (zeroBytes (n * k))

/-- `alloca`, as the interpreter does it. -/
def allocaSt (s : St) (d : LocalId) (size align : Nat) : St :=
  let base := Core.alignUp s.sp (max align 1)
  let top := base + size
  let B := fill s.M.b 0 base (min top s.M.b.size - min base s.M.b.size)
  let B := if top ≤ B.size then B else Id.run do
    let mut B := B
    for _ in [B.size:max top (2 * B.size)] do B := B.push 0
    B
  { (s.set d (RV.ofNat base)) with M := { s.M with b := B }, sp := top }

def okR (s : St) : Res := ⟨.ok s, []⟩
def errR : Res := ⟨.err, []⟩

/-- A call through the oracle with already-read arguments. -/
def callR (σ : Ctx) (s : St) (k : CallKind) (callee : String) (ds : List LocalId)
    (vals : List RV) : Res :=
  if vals.any (· matches .undef) then errR else
  match σ.call k callee vals s.M s.sp with
  | .ret vs M => ⟨.ok ({ s with M }.setMany ds vs), [.all]⟩
  | .trap r M => ⟨.trap r M, [.all]⟩
  | .err => errR

/-- Every instruction but `block`, `loop` and `ite`. -/
def step (σ : Ctx) (env : Env) (i : Inst) (s : St) : Res :=
  match i with
  | .bin d op w a b =>
    okR (s.set d (match rdOp s a, rdOp s b with
      | .v alo ahi, .v blo bhi => binRV op w alo ahi blo bhi
      | _, _ => .undef))
  | .not d w a => okR (s.set d (match rdOp s a with | .v lo hi => notRV w lo hi | _ => .undef))
  | .zext d _ _ a => okR (s.set d (rdOp s a))
  | .trunc d _ tw a =>
    okR (s.set d (match rdOp s a with | .v lo hi => truncRV tw lo hi | _ => .undef))
  | .sext d fw tw a =>
    okR (s.set d (match rdOp s a with | .v lo hi => sextRV fw tw lo hi | _ => .undef))
  | .select d _ c a b => okR (s.set d (if (rdOp s c).isTrue then rdOp s a else rdOp s b))
  | .mov d a => okR (s.set d (rdOp s a))
  | .dataAddr d seg => okR (s.set d (((σ.datas.lookup seg).map RV.ofNat).getD .undef))
  | .prim ds p args => okR (s.setMany ds (primVals σ p ds args s))
  | .addr d a =>
    match accAddr s (env.access false a none) with
    | some x => okR (s.set d (RV.ofNat x))
    | none => errR
  | .load d w a =>
    let acc := env.access false a (some w.bytes)
    match accAddr s acc with
    | none => errR
    | some x =>
      match mread σ s acc x w.bytes with
      | none => errR
      | some B =>
        match ldRV B 0 w with
        | some r => ⟨.ok (s.set d r), [.acc acc x w.bytes]⟩
        | none => errR
  | .vload d lane n a =>
    let acc := env.access false a (some (lane.bytes * n))
    match accAddr s acc with
    | none => errR
    | some x =>
      let k := lane.bytes
      match mread σ s acc x (n * k) with
      | none => errR
      | some B =>
        let lanes := (Array.range n).map fun j => (loadLE B (j * k) k 0).toNat
        ⟨.ok (s.set d (.vec lanes)), [.acc acc x (n * k)]⟩
  | .store w a v =>
    let acc := env.access true a (some w.bytes)
    match accAddr s acc, rdOp s v with
    | some x, .v lo hi =>
      let bs := stBytes w lo hi
      match mwrite σ s acc x bs with
      | some M => ⟨.ok { s with M }, [.acc acc x bs.size]⟩
      | none => errR
    | _, _ => errR
  | .vstore lane n a v =>
    let acc := env.access true a (some (lane.bytes * n))
    match accAddr s acc, rdOp s v with
    | some x, .vec lanes =>
      let bs := vstoreBytes lane n lanes
      match mwrite σ s acc x bs with
      | some M => ⟨.ok { s with M }, [.acc acc x bs.size]⟩
      | none => errR
    | _, _ => errR
  | .memcpy d src n =>
    let ad := env.access true d (some n)
    let as := env.access false src (some n)
    match accAddr s ad, accAddr s as with
    | some xd, some xs =>
      if n = 0 then okR s else
      match mread σ s as xs n with
      | none => errR
      | some tmp =>
        match mwrite σ s ad xd tmp with
        | some M => ⟨.ok { s with M }, [.acc as xs n, .acc ad xd tmp.size]⟩
        | none => errR
    | _, _ => errR
  | .memset d b n =>
    let ad := env.access true d (some n)
    match accAddr s ad with
    | some xd =>
      if n = 0 then okR s else
      let bs := fill (zeroBytes n) b.toUInt8 0 n
      match mwrite σ s ad xd bs with
      | some M => ⟨.ok { s with M }, [.acc ad xd bs.size]⟩
      | none => errR
    | none => errR
  | .copyBytes d src cn =>
    let ad := env.access true d none
    let as := env.access false src none
    match accAddr s ad, accAddr s as, rdOp s cn with
    | some xd, some xs, .v nlo _ =>
      let n := nlo.toNat
      if n = 0 then okR s
      else if xd < xs + n ∧ xs < xd + n then errR
      else
        match mread σ s as xs n with
        | none => errR
        | some tmp =>
          match mwrite σ s ad xd tmp with
          | some M => ⟨.ok { s with M }, [.acc as xs n, .acc ad xd tmp.size]⟩
          | none => errR
    | _, _, _ => errR
  | .fillBytes d cb cn =>
    let ad := env.access true d none
    match accAddr s ad, rdOp s cb, rdOp s cn with
    | some xd, .v b _, .v nlo _ =>
      let n := nlo.toNat
      if n = 0 then okR s else
      let bs := fill (zeroBytes n) b.toUInt8 0 n
      match mwrite σ s ad xd bs with
      | some M => ⟨.ok { s with M }, [.acc ad xd bs.size]⟩
      | none => errR
    | _, _, _ => errR
  | .assume c _ =>
    match rdOp s c with
    | .undef => errR
    | rc => if rc.isTrue then okR s else errR
  | .call k ds callee args => callR σ s k callee ds (args.map (rdOp s))
  | .par callee ctx count => callR σ s .direct callee [] [rdOp s ctx, RV.zero, rdOp s count]
  | .trap r _ => ⟨.trap r s.M, []⟩
  | .br l => ⟨.br l s, []⟩
  | .brIf c l => if (rdOp s c).isTrue then ⟨.br l s, []⟩ else okR s
  | .ret vs =>
    let vals := vs.map (rdOp s)
    if vals.any (· matches .undef) then errR else ⟨.ret vals s.M, []⟩
  | .alloca d size align => ⟨.ok (allocaSt s d size align), [.all]⟩
  | .halloc d cs _ =>
    match rdOp s cs with
    | .v lo _ =>
      let size := lo.toNat
      if s.M.h.used + heapCost size > σ.heapLimit then ⟨.trap .outOfMemory s.M, [.all]⟩
      else if size ≥ 2 ^ 32 then errR
      else
        let (h, a) := s.M.h.alloc size
        ⟨.ok { (s.set d (RV.ofNat a)) with M := { s.M with h } }, [.all]⟩
    | _ => errR
  | .hfree cq =>
    match rdOp s cq with
    | .v lo _ =>
      match s.M.h.free? lo.toNat with
      | some h => ⟨.ok { s with M := { s.M with h } }, [.all]⟩
      | none => errR
    | _ => errR
  | .hrealloc d cq cs =>
    match rdOp s cs, cq.map (rdOp s) with
    | .v lo _, q =>
      let size := lo.toNat
      let old : Option (Option Nat) := match q with
        | none => some none
        | some (.v a _) => some (some a.toNat)
        | some _ => none
      match old with
      | none => errR
      | some old =>
        if s.M.h.used + heapCost size > σ.heapLimit then ⟨.trap .outOfMemory s.M, [.all]⟩
        else if size ≥ 2 ^ 32 then errR
        else
          match s.M.h.realloc? old size with
          | some (h, a) => ⟨.ok { (s.set d (RV.ofNat a)) with M := { s.M with h } }, [.all]⟩
          | none => errR
    | _, _ => errR
  | .arenaEnter d =>
    let (h, a) := s.M.h.enterArena
    ⟨.ok { (s.set d (RV.ofNat a)) with M := { s.M with h } }, [.all]⟩
  | .arenaExit cq =>
    match rdOp s cq with
    | .v lo _ =>
      match s.M.h.exitArena lo.toNat with
      | .ok h => ⟨.ok { s with M := { s.M with h } }, [.all]⟩
      | .error _ => errR
    | _ => errR
  | .block .. | .loop .. | .ite .. | .switch .. => errR

/-- Run a loop body until it falls off the end or branches outward; a branch to the loop's
own label starts the next iteration, which costs one unit of fuel. -/
def loopIter (l : String) (body : St → Res) : Nat → St → Res
  | 0, _ => ⟨.oof, []⟩
  | n + 1, s =>
    let r := body s
    match r.out with
    | .br l' s' =>
      if l' = l then
        let r2 := loopIter l body n s'
        ⟨r2.out, r.log ++ r2.log⟩
      else r
    | _ => r

mutual
/-- Run one instruction. -/
def exec (σ : Ctx) (env : Env) (fuel : Nat) : Inst → St → Res
  | .block l b, s =>
    let r := execL σ env fuel b s
    match r.out with
    | .br l' s' => if l' = l then ⟨.ok s', r.log⟩ else r
    | _ => r
  | .loop l b, s => loopIter l (fun s => execL σ env fuel b s) fuel s
  | .ite c t e, s =>
    if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s
  | .switch c _ as d, s => execArms σ env fuel (rdOp s c).toNat as (execL σ env fuel d s) s
  | .bin d op w a b, s => step σ env (.bin d op w a b) s
  | .not d w a, s => step σ env (.not d w a) s
  | .zext d f t a, s => step σ env (.zext d f t a) s
  | .trunc d f t a, s => step σ env (.trunc d f t a) s
  | .sext d f t a, s => step σ env (.sext d f t a) s
  | .select d ty c a b, s => step σ env (.select d ty c a b) s
  | .mov d a, s => step σ env (.mov d a) s
  | .alloca d n al, s => step σ env (.alloca d n al) s
  | .dataAddr d g, s => step σ env (.dataAddr d g) s
  | .addr d a, s => step σ env (.addr d a) s
  | .load d w a, s => step σ env (.load d w a) s
  | .store w a v, s => step σ env (.store w a v) s
  | .memcpy d src n, s => step σ env (.memcpy d src n) s
  | .memset d b n, s => step σ env (.memset d b n) s
  | .prim ds p as, s => step σ env (.prim ds p as) s
  | .vload d l n a, s => step σ env (.vload d l n a) s
  | .vstore l n a v, s => step σ env (.vstore l n a v) s
  | .assume c o, s => step σ env (.assume c o) s
  | .par f c n, s => step σ env (.par f c n) s
  | .copyBytes d src n, s => step σ env (.copyBytes d src n) s
  | .fillBytes d b n, s => step σ env (.fillBytes d b n) s
  | .call k ds f as, s => step σ env (.call k ds f as) s
  | .trap r n, s => step σ env (.trap r n) s
  | .br l, s => step σ env (.br l) s
  | .brIf c l, s => step σ env (.brIf c l) s
  | .ret vs, s => step σ env (.ret vs) s
  | .halloc d n a, s => step σ env (.halloc d n a) s
  | .hfree p, s => step σ env (.hfree p) s
  | .hrealloc d p n, s => step σ env (.hrealloc d p n) s
  | .arenaEnter d, s => step σ env (.arenaEnter d) s
  | .arenaExit a, s => step σ env (.arenaExit a) s

/-- Run a list of instructions, first to last, until one does not fall through. -/
def execL (σ : Ctx) (env : Env) (fuel : Nat) : List Inst → St → Res
  | [], s => okR s
  | i :: is, s =>
    let r := exec σ env fuel i s
    match r.out with
    | .ok s' =>
      let r2 := execL σ env fuel is s'
      ⟨r2.out, r.log ++ r2.log⟩
    | _ => r

/-- The arm of a switch on `v` (`Inst.pick`), run from `s`; `dflt` is what the default arm
does (passed in, so that the recursion stays structural). -/
def execArms (σ : Ctx) (env : Env) (fuel : Nat) (v : Nat) :
    List (List Nat × List Inst) → Res → St → Res
  | [], dflt, _ => dflt
  | (ks, b) :: rest, dflt, s =>
    if ks.contains v then execL σ env fuel b s else execArms σ env fuel v rest dflt s
end


/-- The objects respect the assumptions the dependency table relies on: the objects of
distinct `alloca`s and pointer parameters do not overlap (`restrict`, fresh stack memory),
data segments lie in the read-only range, and that range is below the heap. -/
structure Ctx.Good (σ : Ctx) : Prop where
  distinct : ∀ r1 r2 x1 n1 x2 n2, r1.distinct r2 = true → σ.obj r1 x1 n1 = true →
    σ.obj r2 x2 n2 = true → n1 = 0 ∨ n2 = 0 ∨ x1 + n1 ≤ x2 ∨ x2 + n2 ≤ x1
  data : ∀ g x n, σ.obj (.data g) x n = true → n = 0 ∨ (σ.roLo ≤ x ∧ x + n ≤ σ.roHi)
  roHi : σ.roHi ≤ heapBase

end Clever.Flow.Sched.Sem
