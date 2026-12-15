import Clever.Flow.SchedProofs.Mem
import Clever.Flow.SchedProofs.Info

/-!
# Clever.Flow.SchedProofs.Footprint — what a run of an instruction touches

For a loop-free instruction that is not a barrier (every item the scheduler may move, and
every instruction inside such a unit), `frame` shows that a run from `s`

* writes no local outside `(info env i).writes` and keeps the stack pointer;
* changes no byte outside the locations its log marks as written, and keeps the memory's
  shape unless it called a function (`Changed`);
* logs only accesses that `info` accounts for (`EvOk`): an access through one of its `mem`
  records, inside that record's object, of the record's size, outside the read-only data if
  it writes, at the address the record gives in `s` when the instruction does not write the
  record's base or index;
* never returns or runs out of fuel.
-/

namespace Clever.Flow.Sched.Sem

open Clever.Flow Interp Sched

/-! ## Byte strings the instructions build -/

theorem foldl_push_size (l : List Nat) (b : ByteArray) :
    (l.foldl (fun b _ => b.push 0) b).size = b.size + l.length := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, ByteArray.size_push, List.length_cons]; omega

theorem zeroBytes_size (n : Nat) : (zeroBytes n).size = n := by
  unfold zeroBytes
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind]
  rw [foldl_push_size]
  have : (ByteArray.emptyWithCapacity n).size = 0 := rfl
  simp [Std.Legacy.Range.size, this]

theorem foldl_set_size (l : List Nat) (B : ByteArray) (b : UInt8) :
    (l.foldl (fun B i => B.set! i b) B).size = B.size := by
  induction l generalizing B with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, ByteArray.size_set!]

theorem fill_size (M : ByteArray) (b : UInt8) (a n : Nat) : (fill M b a n).size = M.size := by
  unfold fill
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind]
  exact foldl_set_size _ _ _

theorem storeLE_size : ∀ (M : ByteArray) (a : Nat) (v : UInt64) (k : Nat),
    (storeLE M a v k).size = M.size
  | M, _, _, 0 => by simp [storeLE]
  | M, a, v, k + 1 => by simp only [storeLE]; rw [storeLE_size]; simp

theorem stBytes_size (w : W) (lo hi : UInt64) : (stBytes w lo hi).size = w.bytes := by
  cases w <;> simp [stBytes, storeLE_size, zeroBytes_size, W.bytes] <;> rfl

theorem vstoreBytes_size (lane : W) (n : Nat) (lanes : Array Nat) :
    (vstoreBytes lane n lanes).size = lane.bytes * n := by
  unfold vstoreBytes
  have : ∀ (l : List Nat) (B : ByteArray),
      (l.foldl (fun B j => storeLE B (j * lane.bytes) (UInt64.ofNat (lanes.getD j 0)) lane.bytes)
        B).size = B.size := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => intro B; simp only [List.foldl_cons]; rw [ih, storeLE_size]
  rw [this, zeroBytes_size, Nat.mul_comm]

theorem memsetBytes_size (n : Nat) (b : UInt8) : (fill (zeroBytes n) b 0 n).size = n := by
  rw [fill_size, zeroBytes_size]

/-! ## Events, logs and what a run changed -/

/-- The locations an event touches (every location, for a call). -/
def Ev.locs : Ev → Loc → Prop
  | .acc _ x n => touches x n
  | .all => fun _ => True

/-- The locations an event writes. -/
def Ev.wlocs : Ev → Loc → Prop
  | .acc a x n => fun ℓ => a.write = true ∧ touches x n ℓ
  | .all => fun _ => True

def logLocs (log : List Ev) (ℓ : Loc) : Prop := ∃ e ∈ log, e.locs ℓ

def logW (log : List Ev) (ℓ : Loc) : Prop := ∃ e ∈ log, e.wlocs ℓ

theorem logW_locs {log : List Ev} {ℓ : Loc} (h : logW log ℓ) : logLocs log ℓ := by
  obtain ⟨e, he, hw⟩ := h
  refine ⟨e, he, ?_⟩
  cases e with
  | acc a x n => exact hw.2
  | all => trivial

theorem logLocs_append {l1 l2 : List Ev} {ℓ : Loc} :
    logLocs (l1 ++ l2) ℓ ↔ logLocs l1 ℓ ∨ logLocs l2 ℓ := by
  simp only [logLocs, List.mem_append]
  constructor
  · rintro ⟨e, he | he, h⟩; exact Or.inl ⟨e, he, h⟩; exact Or.inr ⟨e, he, h⟩
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩); exact ⟨e, Or.inl he, h⟩; exact ⟨e, Or.inr he, h⟩

theorem logW_append {l1 l2 : List Ev} {ℓ : Loc} :
    logW (l1 ++ l2) ℓ ↔ logW l1 ℓ ∨ logW l2 ℓ := by
  simp only [logW, List.mem_append]
  constructor
  · rintro ⟨e, he | he, h⟩; exact Or.inl ⟨e, he, h⟩; exact Or.inr ⟨e, he, h⟩
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩); exact ⟨e, Or.inl he, h⟩; exact ⟨e, Or.inr he, h⟩

/-- Memories of one shape that agree on every location a log touches. -/
def MemAgree (log : List Ev) (M1 M2 : Mem) : Prop :=
  skel M1 = skel M2 ∧ AgreeOn (logLocs log) M1 M2

/-- What a run did to the memory: no byte outside the written locations changed, and,
unless it called a function, the shape is the same. -/
def Changed (log : List Ev) (M' M : Mem) : Prop :=
  AgreeOn (fun ℓ => ¬ logW log ℓ) M' M ∧ (Ev.all ∉ log → skel M' = skel M)

theorem Changed.refl (M : Mem) : Changed [] M M := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- `Changed` composes along a run. -/
theorem Changed.trans {l1 l2 : List Ev} {M M1 M2 : Mem} (h1 : Changed l1 M1 M)
    (h2 : Changed l2 M2 M1) : Changed (l1 ++ l2) M2 M := by
  refine ⟨fun ℓ hℓ => ?_, fun hall => ?_⟩
  · have hℓ : ¬ logW (l1 ++ l2) ℓ := hℓ
    rw [logW_append] at hℓ
    exact (h2.1 ℓ fun h => hℓ (Or.inr h)).trans (h1.1 ℓ fun h => hℓ (Or.inl h))
  · simp only [List.mem_append, not_or] at hall
    exact (h2.2 hall.2).trans (h1.2 hall.1)

/-- The locals an access's address is built from. -/
def accLocals (a : Access) : List LocalId :=
  (opLocals a.base).toList ++ ((a.index.map fun p => (opLocals p.1).toList).getD [])

/-- A logged event is accounted for by the `Info` `I` of an instruction run from `s`. -/
def EvOk (σ : Ctx) (I : Info) (s : St) : Ev → Prop
  | .all => I.call = true
  | .acc a x n =>
    a ∈ I.mem.toList ∧ rootOk σ a.root x n = true ∧ (∀ m, a.size = some m → n = m) ∧
    (a.write = true → heapBase ≤ x ∨ x + n ≤ σ.roLo ∨ σ.roHi ≤ x) ∧
    ((∀ l ∈ accLocals a, l ∉ I.writes.toList) → accAddr s a = some x)

/-- Everything `frame` says about one run. -/
structure FrameR (σ : Ctx) (I : Info) (s : St) (R : Res) : Prop where
  ok : ∀ s', (R.out = .ok s' ∨ ∃ l, R.out = .br l s') →
    (∀ x, x ∉ I.writes.toList → s'.L x = s.L x) ∧ s'.sp = s.sp ∧ Changed R.log s'.M s.M
  trap : ∀ r M', R.out = .trap r M' → Changed R.log M' s.M
  evs : ∀ e ∈ R.log, EvOk σ I s e
  noret : ∀ vs M, R.out ≠ .ret vs M
  nooof : R.out ≠ .oof

/-! ## Basic facts -/

@[simp] theorem set_L (s : St) (d : LocalId) (v : RV) (x : LocalId) :
    (s.set d v).L x = if x = d then v else s.L x := rfl
@[simp] theorem set_M (s : St) (d : LocalId) (v : RV) : (s.set d v).M = s.M := rfl
@[simp] theorem set_sp (s : St) (d : LocalId) (v : RV) : (s.set d v).sp = s.sp := rfl

theorem setMany_M (s : St) (ds : List LocalId) (vs : List RV) : (s.setMany ds vs).M = s.M := by
  induction ds generalizing s vs with
  | nil => rfl
  | cons d ds ih => simp only [St.setMany]; rw [ih]; rfl

theorem setMany_sp (s : St) (ds : List LocalId) (vs : List RV) :
    (s.setMany ds vs).sp = s.sp := by
  induction ds generalizing s vs with
  | nil => rfl
  | cons d ds ih => simp only [St.setMany]; rw [ih]; rfl

theorem setMany_other (s : St) (ds : List LocalId) (vs : List RV) (x : LocalId) (hx : x ∉ ds) :
    (s.setMany ds vs).L x = s.L x := by
  induction ds generalizing s vs with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [St.setMany]; rw [ih _ _ hx.2]; simp [hx.1]

theorem setMany_congr (s t : St) (ds : List LocalId) (vs : List RV) (x : LocalId) (hx : x ∈ ds) :
    (t.setMany ds vs).L x = (s.setMany ds vs).L x := by
  induction ds generalizing s t vs with
  | nil => cases hx
  | cons d ds ih =>
    simp only [St.setMany]
    by_cases h : x ∈ ds
    · exact ih _ _ _ h
    · have hd : x = d := by simpa [h] using hx
      rw [setMany_other _ _ _ _ h, setMany_other _ _ _ _ h]; simp [hd]

theorem rdOp_congr {s t : St} {o : Operand} (h : ∀ x ∈ (opLocals o).toList, t.L x = s.L x) :
    rdOp t o = rdOp s o := by
  cases o with
  | «local» id => exact h id (by simp [opLocals])
  | imm w n => rfl

theorem accAddr_congr {s t : St} {a : Access} (h : ∀ x ∈ accLocals a, t.L x = s.L x) :
    accAddr t a = accAddr s a := by
  have hb : rdOp t a.base = rdOp s a.base :=
    rdOp_congr fun x hx => h x (by simp only [accLocals, List.mem_append]; exact Or.inl hx)
  unfold accAddr
  rw [hb]
  cases hi : a.index with
  | none => rfl
  | some p =>
    have hp : rdOp t p.1 = rdOp s p.1 :=
      rdOp_congr fun x hx => h x (by simp only [accLocals, List.mem_append, hi]; exact Or.inr (by simpa using hx))
    obtain ⟨i, sc⟩ := p
    simp only at hp
    dsimp only
    rw [hp]

@[simp] theorem access_write (env : Env) (w : Bool) (a : Addr) (sz : Option Nat) :
    (env.access w a sz).write = w := rfl
@[simp] theorem access_size (env : Env) (w : Bool) (a : Addr) (sz : Option Nat) :
    (env.access w a sz).size = sz := rfl

theorem accLocals_access (env : Env) (w : Bool) (a : Addr) (sz : Option Nat) :
    accLocals (env.access w a sz) = (addrLocals a).toList := by
  simp only [accLocals, Env.access, addrLocals, Array.toList_append]
  cases a.index <;> simp

theorem mread_spec {σ : Ctx} {s : St} {a : Access} {x n : Nat} {B : ByteArray}
    (h : mread σ s a x n = some B) :
    rootOk σ a.root x n = true ∧ inMem s.M x n = true ∧ Mem.read s.M x n s.sp = some B := by
  unfold mread at h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc; exact ⟨hc.1, hc.2, h⟩
  · cases h

theorem mwrite_spec {σ : Ctx} {s : St} {a : Access} {x : Nat} {bs : ByteArray} {M : Mem}
    (h : mwrite σ s a x bs = some M) :
    rootOk σ a.root x bs.size = true ∧ inMem s.M x bs.size = true ∧
      Mem.write s.M x bs s.sp σ.roLo σ.roHi = some M := by
  unfold mwrite at h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true] at hc; exact ⟨hc.1, hc.2, h⟩
  · cases h

/-- A successful write through a write record changes only what it touches. -/
theorem mwrite_changed {σ : Ctx} {s : St} {a : Access} {x : Nat} {bs : ByteArray} {M : Mem}
    (hw : a.write = true) (h : mwrite σ s a x bs = some M) :
    Changed [.acc a x bs.size] M s.M := by
  obtain ⟨-, hin, hm⟩ := mwrite_spec h
  have hs := write_spec hin hm
  refine ⟨fun ℓ hℓ => hs.2.1 ℓ fun ht => hℓ ⟨_, List.mem_singleton_self _, hw, ht⟩, fun _ => hs.1⟩

theorem EvOk.mono {σ : Ctx} {I J : Info} {s : St} {e : Ev} (hIJ : Sub I J) (h : EvOk σ I s e) :
    EvOk σ J s e := by
  cases e with
  | all => exact hIJ.call h
  | acc a x n =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨hIJ.mem a h1, h2, h3, h4, fun hl => h5 fun l hl' hw => hl l hl' (hIJ.writes l hw)⟩

theorem FrameR.mono {σ : Ctx} {I J : Info} {s : St} {R : Res} (hIJ : Sub I J)
    (h : FrameR σ I s R) : FrameR σ J s R :=
  ⟨fun s' hs' => let ⟨a, b, c⟩ := h.ok s' hs'; ⟨fun x hx => a x fun hw => hx (hIJ.writes x hw), b, c⟩,
   h.trap, fun e he => (h.evs e he).mono hIJ, h.noret, h.nooof⟩

theorem frame_err {σ : Ctx} {I : Info} {s : St} : FrameR σ I s errR :=
  ⟨by simp [errR], by simp [errR], by simp [errR], by simp [errR], by simp [errR]⟩

theorem frame_okR {σ : Ctx} {I : Info} {s : St} : FrameR σ I s (okR s) :=
  ⟨by intro s' h; simp only [okR] at h; rcases h with h | ⟨l, h⟩ <;> cases h;
      exact ⟨fun _ _ => rfl, rfl, Changed.refl _⟩,
   by simp [okR], by simp [okR], by simp [okR], by simp [okR]⟩

theorem frame_set {σ : Ctx} {I : Info} {s : St} {d : LocalId} {v : RV}
    (hd : d ∈ I.writes.toList) : FrameR σ I s (okR (s.set d v)) :=
  ⟨by
    intro s' h; simp only [okR] at h; rcases h with h | ⟨l, h⟩ <;> cases h
    refine ⟨fun x hx => ?_, rfl, Changed.refl _⟩
    have : x ≠ d := fun h => hx (h ▸ hd)
    simp [this],
   by simp [okR], by simp [okR], by simp [okR], by simp [okR]⟩

theorem frame_setMany {σ : Ctx} {I : Info} {s : St} {ds : List LocalId} {vs : List RV}
    (hd : ∀ d ∈ ds, d ∈ I.writes.toList) : FrameR σ I s (okR (s.setMany ds vs)) :=
  ⟨by
    intro s' h; simp only [okR] at h; rcases h with h | ⟨l, h⟩ <;> cases h
    refine ⟨fun x hx => setMany_other _ _ _ _ fun h => hx (hd x h), setMany_sp _ _ _, ?_⟩
    rw [setMany_M]; exact Changed.refl _,
   by simp [okR], by simp [okR], by simp [okR], by simp [okR]⟩

theorem EvOk.transfer {σ : Ctx} {I : Info} {s s1 : St} {e : Ev} (h : EvOk σ I s1 e)
    (hs : ∀ x, x ∉ I.writes.toList → s1.L x = s.L x) : EvOk σ I s e := by
  cases e with
  | all => exact h
  | acc a x n =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, h2, h3, h4, fun hl => ?_⟩
    rw [← h5 hl]
    exact (accAddr_congr fun y hy => hs y (hl y hy)).symm

theorem frame_read {σ : Ctx} {I : Info} {s : St} {acc : Access} {x n : Nat} {B : ByteArray}
    {d : LocalId} {r : RV} (hd : d ∈ I.writes.toList) (hm : acc ∈ I.mem.toList)
    (hw : acc.write = false) (hsz : ∀ m, acc.size = some m → n = m)
    (ha : accAddr s acc = some x) (hr : mread σ s acc x n = some B) :
    FrameR σ I s ⟨.ok (s.set d r), [.acc acc x n]⟩ := by
  obtain ⟨hroot, -, -⟩ := mread_spec hr
  refine ⟨?_, by simp, ?_, by simp, by simp⟩
  · intro s' h; rcases h with h | ⟨l, h⟩ <;> cases h
    refine ⟨fun y hy => ?_, rfl, fun _ _ => rfl, fun _ => rfl⟩
    have : y ≠ d := fun h => hy (h ▸ hd)
    simp [this]
  · intro e he
    simp only [List.mem_singleton] at he; subst he
    exact ⟨hm, hroot, hsz, by simp [hw], fun _ => ha⟩

theorem frame_write {σ : Ctx} {I : Info} {s : St} {acc : Access} {x : Nat} {bs : ByteArray}
    {M : Mem} (hm : acc ∈ I.mem.toList) (hw : acc.write = true)
    (hsz : ∀ m, acc.size = some m → bs.size = m) (ha : accAddr s acc = some x)
    (h : mwrite σ s acc x bs = some M) :
    FrameR σ I s ⟨.ok { s with M }, [.acc acc x bs.size]⟩ := by
  obtain ⟨hroot, -, hmw⟩ := mwrite_spec h
  refine ⟨?_, by simp, ?_, by simp, by simp⟩
  · intro s' h'; rcases h' with h' | ⟨l, h'⟩ <;> cases h'
    exact ⟨fun _ _ => rfl, rfl, mwrite_changed hw h⟩
  · intro e he
    simp only [List.mem_singleton] at he; subst he
    exact ⟨hm, hroot, hsz, fun _ => write_ro hmw, fun _ => ha⟩

/-- A copy: a read through `as`, then a write through `ad` of the bytes read. -/
theorem frame_copy {σ : Ctx} {I : Info} {s : St} {as ad : Access} {xs xd n : Nat}
    {tmp : ByteArray} {M : Mem} (hms : as ∈ I.mem.toList) (hmd : ad ∈ I.mem.toList)
    (hws : as.write = false) (hwd : ad.write = true)
    (hszs : ∀ m, as.size = some m → n = m) (hszd : ∀ m, ad.size = some m → n = m)
    (has : accAddr s as = some xs) (had : accAddr s ad = some xd)
    (hr : mread σ s as xs n = some tmp) (h : mwrite σ s ad xd tmp = some M) :
    FrameR σ I s ⟨.ok { s with M }, [.acc as xs n, .acc ad xd tmp.size]⟩ := by
  obtain ⟨hroots, hins, hrd⟩ := mread_spec hr
  obtain ⟨hrootd, -, hmw⟩ := mwrite_spec h
  have htmp : tmp.size = n := read_size hins hrd
  refine ⟨?_, by simp, ?_, by simp, by simp⟩
  · intro s' h'; rcases h' with h' | ⟨l, h'⟩ <;> cases h'
    refine ⟨fun _ _ => rfl, rfl, ?_⟩
    have := Changed.trans (l1 := [.acc as xs n]) (M := s.M) ⟨fun _ _ => rfl, fun _ => rfl⟩ (mwrite_changed hwd h)
    refine ⟨fun ℓ hℓ => this.1 ℓ ?_, fun _ => this.2 (by simp)⟩
    intro hw'; apply hℓ
    rw [logW_append] at hw'
    rcases hw' with ⟨e, he, hw'⟩ | ⟨e, he, hw'⟩
    · simp only [List.mem_singleton] at he; subst he; simp [Ev.wlocs, hws] at hw'
    · exact ⟨e, by simp only [List.mem_cons, List.mem_singleton] at he ⊢; exact Or.inr he, hw'⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨hms, hroots, hszs, by simp [hws], fun _ => has⟩
    · exact ⟨hmd, hrootd, fun m hm => htmp.trans (hszd m hm), fun _ => write_ro hmw, fun _ => had⟩

theorem mem_info_mem_single {env : Env} {i : Inst} {a : Access} (h : (info env i).mem = #[a]) :
    a ∈ (info env i).mem.toList := by simp [h]

mutual
theorem frame (σ : Ctx) (env : Env) (fuel : Nat) : ∀ (i : Inst) (s : St),
    (info env i).barrier = false → noLoop i = true →
    FrameR σ (info env i) s (exec σ env fuel i s)
  | .block l b, s, hb, hl => by
    have hr := frameL σ env fuel b (info env (.block l b)) s
      (fun j hj => sub_infoList_mem env {} b j hj)
      (fun j hj => by
        cases h : (info env j).barrier
        · rfl
        · exact absurd ((sub_infoList_mem env {} b j hj).barrier h) (by simp [info] at hb ⊢; exact hb))
      (by simpa [noLoop] using hl)
    show FrameR σ _ s (match (execL σ env fuel b s).out with
      | .br l' s' => if l' = l then ⟨.ok s', (execL σ env fuel b s).log⟩ else execL σ env fuel b s
      | _ => execL σ env fuel b s)
    split
    · rename_i l' s' heq
      split
      · refine ⟨?_, by simp, hr.evs, by simp, by simp⟩
        intro s'' h; rcases h with h | ⟨_, h⟩ <;> cases h
        exact hr.ok s' (Or.inr ⟨l', heq⟩)
      · exact hr
    · exact hr
  | .ite c t e, s, hb, hl => by
    simp only [noLoop, Bool.and_eq_true] at hl
    have hbj : ∀ (L : List Inst), Sub (infoList env {} L) (info env (.ite c t e)) →
        ∀ j ∈ L, (info env j).barrier = false := by
      intro L hL j hj
      cases h : (info env j).barrier
      · rfl
      · exact absurd (((sub_infoList_mem env {} L j hj).trans hL).barrier h) (by simp [hb])
    show FrameR σ _ s (if (rdOp s c).isTrue then execL σ env fuel t s else execL σ env fuel e s)
    split
    · exact frameL σ env fuel t _ s (fun j hj => (sub_infoList_mem env {} t j hj).trans (sub_ite_t ..))
        (hbj t (sub_ite_t ..)) hl.1
    · exact frameL σ env fuel e _ s (fun j hj => (sub_infoList_mem env {} e j hj).trans (sub_ite_e ..))
        (hbj e (sub_ite_e ..)) hl.2
  | .loop .., _, _, hl => by simp [noLoop] at hl
  | .switch .., _, _, hl => by simp [noLoop] at hl
  | .bin d op w a b, s, _, _ => frame_set (by simp [info])
  | .not d w a, s, _, _ => frame_set (by simp [info])
  | .zext d f t a, s, _, _ => frame_set (by simp [info])
  | .trunc d f t a, s, _, _ => frame_set (by simp [info])
  | .sext d f t a, s, _, _ => frame_set (by simp [info])
  | .select d ty c a b, s, _, _ => frame_set (by simp [info])
  | .mov d a, s, _, _ => frame_set (by simp [info])
  | .dataAddr d g, s, _, _ => frame_set (by simp [info])
  | .prim ds p as, s, _, _ => frame_setMany (by simp [info])
  | .alloca .., _, hb, _ => by simp [info] at hb
  | .assume .., _, hb, _ => by simp [info] at hb
  | .par .., _, hb, _ => by simp [info] at hb
  | .ret .., _, hb, _ => by simp [info] at hb
  | .halloc .., _, hb, _ => by simp [info] at hb
  | .hfree .., _, hb, _ => by simp [info] at hb
  | .hrealloc .., _, hb, _ | .arenaEnter .., _, hb, _ | .arenaExit .., _, hb, _ => by simp [info] at hb
  | .addr d a, s, _, _ => by
    show FrameR σ _ s (step σ env (.addr d a) s)
    simp only [step]
    split
    · exact frame_set (by simp [info])
    · exact frame_err
  | .load d w a, s, _, _ => by
    show FrameR σ _ s (step σ env (.load d w a) s)
    simp only [step]
    split
    · exact frame_err
    · rename_i x hx
      split
      · exact frame_err
      · rename_i B hB
        split
        · exact frame_read (by simp [info]) (by simp [info]) rfl (by simp) hx hB
        · exact frame_err
  | .vload d lane n a, s, _, _ => by
    show FrameR σ _ s (step σ env (.vload d lane n a) s)
    simp only [step]
    split
    · exact frame_err
    · rename_i x hx
      split
      · exact frame_err
      · rename_i B hB
        exact frame_read (by simp [info]) (by simp [info]) rfl
          (by simp [Nat.mul_comm]) hx hB
  | .store w a v, s, _, _ => by
    show FrameR σ _ s (step σ env (.store w a v) s)
    simp only [step]
    split
    · rename_i x lo hi hx hv
      split
      · rename_i M hM
        exact frame_write (by simp [info]) rfl (by simp [stBytes_size]) hx hM
      · exact frame_err
    · exact frame_err
  | .vstore lane n a v, s, _, _ => by
    show FrameR σ _ s (step σ env (.vstore lane n a v) s)
    simp only [step]
    split
    · rename_i x lanes hx hv
      split
      · rename_i M hM
        exact frame_write (by simp [info]) rfl (by simp [vstoreBytes_size]) hx hM
      · exact frame_err
    · exact frame_err
  | .memcpy d src n, s, _, _ => by
    show FrameR σ _ s (step σ env (.memcpy d src n) s)
    simp only [step]
    split
    · rename_i xd xs hd hs
      split
      · exact frame_okR
      · split
        · exact frame_err
        · rename_i tmp htmp
          split
          · rename_i M hM
            exact frame_copy (by simp [info]) (by simp [info]) rfl rfl (by simp) (by simp)
              hs hd htmp hM
          · exact frame_err
    · exact frame_err
  | .memset d b n, s, _, _ => by
    show FrameR σ _ s (step σ env (.memset d b n) s)
    simp only [step]
    split
    · rename_i xd hd
      split
      · exact frame_okR
      · split
        · rename_i M hM
          exact frame_write (by simp [info]) rfl (by simp [memsetBytes_size]) hd hM
        · exact frame_err
    · exact frame_err
  | .copyBytes d src cn, s, _, _ => by
    show FrameR σ _ s (step σ env (.copyBytes d src cn) s)
    simp only [step]
    split
    · rename_i xd xs nlo nhi hd hs hn
      split
      · exact frame_okR
      · split
        · exact frame_err
        · split
          · exact frame_err
          · rename_i tmp htmp
            split
            · rename_i M hM
              exact frame_copy (by simp [info]) (by simp [info]) rfl rfl (by simp) (by simp)
                hs hd htmp hM
            · exact frame_err
    · exact frame_err
  | .fillBytes d cb cn, s, _, _ => by
    show FrameR σ _ s (step σ env (.fillBytes d cb cn) s)
    simp only [step]
    split
    · rename_i xd b bhi nlo nhi hd hb' hn
      split
      · exact frame_okR
      · split
        · rename_i M hM
          exact frame_write (by simp [info]) rfl (by simp) hd hM
        · exact frame_err
    · exact frame_err
  | .call k ds f as, s, _, _ => by
    show FrameR σ _ s (callR σ s k f ds (as.map (rdOp s)))
    unfold callR
    split
    · exact frame_err
    · split
      · rename_i vs M hcall
        refine ⟨?_, by simp, ?_, by simp, by simp⟩
        · intro s' h; rcases h with h | ⟨_, h⟩ <;> cases h
          refine ⟨fun x hx => ?_, setMany_sp _ _ _, fun ℓ hℓ => absurd ⟨_, List.mem_singleton_self _, trivial⟩ hℓ,
            fun h => absurd (List.mem_singleton_self _) h⟩
          rw [setMany_other _ _ _ _ (by simpa [info] using hx)]
        · intro e he; simp only [List.mem_singleton] at he; subst he; simp [EvOk, info]
      · refine ⟨by simp, ?_, ?_, by simp, by simp⟩
        · intro r M h; cases h
          exact ⟨fun ℓ hℓ => absurd ⟨_, List.mem_singleton_self _, trivial⟩ hℓ,
            fun h => absurd (List.mem_singleton_self _) h⟩
        · intro e he; simp only [List.mem_singleton] at he; subst he; simp [EvOk, info]
      · exact frame_err
  | .trap r n, s, _, _ => by
    refine ⟨by simp [exec, step], ?_, by simp [exec, step], by simp [exec, step], by simp [exec, step]⟩
    intro r M h; simp only [exec, step, Out.trap.injEq] at h; obtain ⟨-, rfl⟩ := h
    exact Changed.refl _
  | .br l, s, _, _ => by
    refine ⟨?_, by simp [exec, step], by simp [exec, step], by simp [exec, step], by simp [exec, step]⟩
    intro s' h; simp only [exec, step] at h
    rcases h with h | ⟨_, h⟩ <;> cases h
    exact ⟨fun _ _ => rfl, rfl, Changed.refl _⟩
  | .brIf c l, s, _, _ => by
    show FrameR σ _ s (step σ env (.brIf c l) s)
    simp only [step]
    split
    · refine ⟨?_, by simp, by simp, by simp, by simp⟩
      intro s' h; rcases h with h | ⟨_, h⟩ <;> cases h
      exact ⟨fun _ _ => rfl, rfl, Changed.refl _⟩
    · exact frame_okR

theorem frameL (σ : Ctx) (env : Env) (fuel : Nat) : ∀ (l : List Inst) (I : Info) (s : St),
    (∀ j ∈ l, Sub (info env j) I) → (∀ j ∈ l, (info env j).barrier = false) →
    noLoopL l = true → FrameR σ I s (execL σ env fuel l s)
  | [], I, s, _, _, _ => frame_okR
  | j :: js, I, s, hI, hb, hl => by
    simp only [noLoopL, Bool.and_eq_true] at hl
    have hj := (frame σ env fuel j s (hb j (List.mem_cons_self ..)) hl.1).mono (hI j (List.mem_cons_self ..))
    show FrameR σ I s (match (exec σ env fuel j s).out with
      | .ok s' => ⟨(execL σ env fuel js s').out, (exec σ env fuel j s).log ++ (execL σ env fuel js s').log⟩
      | _ => exec σ env fuel j s)
    split
    · rename_i s1 h1
      obtain ⟨hL1, hsp1, hM1⟩ := hj.ok s1 (Or.inl h1)
      have hr := frameL σ env fuel js I s1 (fun k hk => hI k (List.mem_cons_of_mem _ hk))
        (fun k hk => hb k (List.mem_cons_of_mem _ hk)) hl.2
      refine ⟨?_, ?_, ?_, hr.noret, hr.nooof⟩
      · intro s' h
        obtain ⟨hL2, hsp2, hM2⟩ := hr.ok s' h
        exact ⟨fun x hx => (hL2 x hx).trans (hL1 x hx), hsp2.trans hsp1, hM1.trans hM2⟩
      · intro r M h
        exact hM1.trans (hr.trap r M h)
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact hj.evs e he
        · exact (hr.evs e he).transfer hL1
    · exact hj
end

end Clever.Flow.Sched.Sem
