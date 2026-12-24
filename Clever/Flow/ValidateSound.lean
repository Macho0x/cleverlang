import Clever.Flow.Validate
import Clever.Flow.ValidateProofs
import Clever.Flow.ValidateSem

/-!
# Clever.Flow.ValidateSound — the translation validator is sound

`checkFunc_sound`: when `Validate.checkFunc f g` accepts, `g` refines `f` in the semantics
of `Clever/Flow/ValidateSem.lean` (`FlowSem.Refines`), for every pair of well-typed
functions made of the instructions that semantics describes and the walker below covers.
`checkFunc_sound_cf` (end of the file) extends it to blocks, branches out, assumptions, ghost
code and the guards the linear engine removed.

The proof follows the walker. Both sides are evaluated over one hash-consed term graph
(`Store`); a term's meaning is `val`, its value given the arguments, computed over the
graph (an operation from its operands' values, with the interpreter's own operations). The
invariant `Inv` says the graph is well formed (operands come before the node), the
hash-consing index only maps a node to its own id, and every node's static interval holds
its value. Each side's symbolic state is related to the state of its run (`SideRel`: each
local the walker binds holds its term's value; on the input side, each local it does not
bind was never written), and the facts of the path hold (`PathOK`). Every function of the
walker the proof goes through is shown to keep these, by a lemma on what it computes when it
succeeds (`Ok`); a rejection (`throw`) proves nothing and needs nothing.

Standard axioms only (`proofs/validate_audit.lean`).
-/

namespace Clever.Flow.Validate

open Interp (binNat)

/-! ## Running the walker's monad -/

/-- `x`, run with configuration `cfg` from state `st`, succeeds with `a`, in state `st'`. -/
def Ok {α : Type} (x : M α) (cfg : Cfg) (st : St) (a : α) (st' : St) : Prop :=
  ((x.run cfg).run).run st = (.ok a, st')

theorem run_bind {α β} (x : M α) (f : α → M β) (cfg st) :
    (((x >>= f).run cfg).run).run st =
      match ((x.run cfg).run).run st with
      | (.ok a, s1) => (((f a).run cfg).run).run s1
      | (.error e, s1) => (.error e, s1) := by
  rw [ReaderT.run_bind, ExceptT.run_bind, StateT.run_bind]
  rcases h : StateT.run (ExceptT.run (ReaderT.run x cfg)) st with ⟨_ | a, s1⟩ <;> rfl

theorem ok_bind {α β} {x : M α} {f : α → M β} {cfg st b st'} :
    Ok (x >>= f) cfg st b st' ↔ ∃ a st1, Ok x cfg st a st1 ∧ Ok (f a) cfg st1 b st' := by
  simp only [Ok, run_bind]
  constructor
  · intro h
    revert h
    rcases hx : StateT.run (ExceptT.run (ReaderT.run x cfg)) st with ⟨_ | a, s1⟩
    · intro h; injection h with h1; cases h1
    · intro h; exact ⟨a, s1, rfl, h⟩
  · rintro ⟨a, s1, h1, h2⟩
    simp only [h1]; exact h2

theorem ok_pure {α} {a b : α} {cfg st st'} : Ok (pure a : M α) cfg st b st' ↔ b = a ∧ st' = st := by
  simp only [Ok]
  show (Except.ok a, st) = (Except.ok b, st') ↔ _
  simp [eq_comm]

theorem not_ok_throw {α} {e : String} {cfg st a st'} : ¬ Ok (throw e : M α) cfg st a st' := by
  simp only [Ok]
  show ¬ (Except.error e, st) = (Except.ok a, st')
  simp

theorem ok_get {cfg st a st'} : Ok (get : M St) cfg st a st' ↔ a = st ∧ st' = st := by
  simp only [Ok]; show (Except.ok st, st) = (Except.ok a, st') ↔ _; simp [eq_comm]

theorem ok_read {cfg st a st'} : Ok (read : M Cfg) cfg st a st' ↔ a = cfg ∧ st' = st := by
  simp only [Ok]; show (Except.ok cfg, st) = (Except.ok a, st') ↔ _; simp [eq_comm]

theorem ok_set {cfg st s' a st'} : Ok (set s' : M Unit) cfg st a st' ↔ st' = s' := by
  simp only [Ok]; show (Except.ok (), s') = (Except.ok a, st') ↔ _; simp [eq_comm]

theorem ok_modify {f : St → St} {cfg st a st'} : Ok (modify f : M Unit) cfg st a st' ↔ st' = f st := by
  simp only [Ok]; show (Except.ok (), f st) = (Except.ok a, st') ↔ _; simp [eq_comm]

theorem ok_modifyGet {α} {f : St → α × St} {cfg st a st'} :
    Ok (modifyGet f : M α) cfg st a st' ↔ a = (f st).1 ∧ st' = (f st).2 := by
  simp only [Ok]; show (Except.ok (f st).1, (f st).2) = (Except.ok a, st') ↔ _; simp [eq_comm]

theorem ok_ite {α} {c : Prop} [Decidable c] {x y : M α} {cfg st a st'} :
    Ok (if c then x else y) cfg st a st' ↔ (c ∧ Ok x cfg st a st') ∨ (¬ c ∧ Ok y cfg st a st') := by
  by_cases h : c <;> simp [h]

/-! ## The meaning of a term

A term's value is computed over the graph from the arguments (`Env`): an operation from its
operands' values, with the interpreter's operations; a parameter is its argument. Every
other node (an `undef` read, the world, ...) has the value 0 here: nothing the proof uses
depends on it. An operand that does not come before its node (never, by `Inv.wf`) makes the
value 0, which keeps `val` total. -/

/-- The values of the function's inputs, the path each join takes, and the loop-head symbol values. -/
structure Env where
  arg  : Nat → Nat
  pick : Nat → Nat := fun _ => 0
  lval : Nat → Nat → Nat → Nat := fun _ _ _ => 0

/-- The operands of a node. -/
def Node.args : Node → List Nat
  | .bin _ _ a b => [a, b]
  | .un _ _ _ a => [a]
  | .sel c a b => [c, a, b]
  | .ptr r o => [r, o]
  | .mem _ as _ => as
  | .load s a _ _ => [s, a]
  | .phi _ ins => ins
  | .op _ as _ => as
  | .res e _ => [e]
  | _ => []

def val (E : Env) (nodes : Array Node) (i : Nat) : Nat :=
  match nodes[i]? with
  | some (.imm n) => n
  | some (.sym k _) => E.arg k
  | some (.bin op w a b) =>
    if h : a < i ∧ b < i then binNat op w (val E nodes a) (val E nodes b) else 0
  | some (.un k fw tw a) => if h : a < i then FlowSem.unNat k fw tw (val E nodes a) else 0
  | some (.sel c a b) =>
    if h : c < i ∧ a < i ∧ b < i then
      (if val E nodes c ≠ 0 then val E nodes a else val E nodes b)
    else 0
  | some (.phi j ins) =>
    match ins[E.pick j]? with
    | some a => if h : a < i then val E nodes a else 0
    | none => 0
  | some (.lphi j k s) => E.lval j k s
  | _ => 0
termination_by i

/-- The value of node `n` from the values of its operands. -/
def nodeVal (E : Env) (nodes : Array Node) : Node → Nat
  | .imm n => n
  | .sym k _ => E.arg k
  | .bin op w a b => binNat op w (val E nodes a) (val E nodes b)
  | .un k fw tw a => FlowSem.unNat k fw tw (val E nodes a)
  | .sel c a b => if val E nodes c ≠ 0 then val E nodes a else val E nodes b
  | .phi j ins =>
    match ins[E.pick j]? with
    | some a => val E nodes a
    | none => 0
  | .lphi j k s => E.lval j k s
  | _ => 0

theorem val_eq (E : Env) (nodes : Array Node) (i : Nat) (n : Node) (h : nodes[i]? = some n)
    (hw : ∀ a ∈ n.args, a < i) : val E nodes i = nodeVal E nodes n := by
  rw [val]; rw [h]
  cases n <;> simp_all [Node.args, nodeVal]
  case phi j ins =>
    cases hp : ins[E.pick j]? with
    | none => rfl
    | some a => simp [hw a (List.mem_of_getElem? hp)]

/-- `nodes'` extends `nodes`: the same nodes at the same ids, maybe more after them. -/
def Prefix (nodes nodes' : Array Node) : Prop :=
  nodes.size ≤ nodes'.size ∧ ∀ i, i < nodes.size → nodes'[i]? = nodes[i]?

theorem Prefix.refl (nodes : Array Node) : Prefix nodes nodes := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Prefix.trans {a b c : Array Node} (h1 : Prefix a b) (h2 : Prefix b c) : Prefix a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => by rw [h2.2 i (Nat.lt_of_lt_of_le hi h1.1), h1.2 i hi]⟩

theorem Prefix.push (nodes : Array Node) (n : Node) : Prefix nodes (nodes.push n) :=
  ⟨by simp, fun i hi => by simp [Array.getElem?_push, Nat.ne_of_lt hi]⟩

/-- Adding nodes after `i` leaves its value alone. -/
theorem val_prefix (E : Env) {nodes nodes' : Array Node} (hp : Prefix nodes nodes') :
    ∀ i, i < nodes.size → val E nodes' i = val E nodes i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rw [val, val, hp.2 i hi]
    split <;> try rfl
    · split
      · next h => rw [ih _ h.1 (by omega), ih _ h.2 (by omega)]
      · rfl
    · split
      · next h => rw [ih _ h (by omega)]
      · rfl
    · split
      · next h => rw [ih _ h.1 (by omega), ih _ h.2.1 (by omega), ih _ h.2.2 (by omega)]
      · rfl
    · split
      · split
        · next h => rw [ih _ h (by omega)]
        · rfl
      · rfl

/-! ## The term graph's invariant -/

structure Inv (E : Env) (S : Store) : Prop where
  size : S.srng.size = S.nodes.size
  /-- The hash-consing index maps a node only to its own id. -/
  ix   : ∀ (n : Node) (i : Nat), S.ix[n]? = some i → S.nodes[i]? = some n
  /-- Operands come before their node. -/
  wf   : ∀ (i : Nat) (n : Node), S.nodes[i]? = some n → ∀ a ∈ n.args, a < i
  /-- The static interval of every node holds its value. -/
  srng : ∀ (i : Nat) (r : Rng), S.srng[i]? = some r → r.Mem (val E S.nodes i)
  /-- The operand of a width conversion is a value of its source width. -/
  un   : ∀ (i k : Nat) (fw tw : W) (a : Nat), S.nodes[i]? = some (.un k fw tw a) →
    val E S.nodes a < fw.modulus
  /-- The operands of an operation at width `w` are values of the width. -/
  binOk : ∀ (i : Nat) (op : BinOp) (w : W) (a b : Nat), S.nodes[i]? = some (.bin op w a b) →
    val E S.nodes a < w.modulus ∧ val E S.nodes b < w.modulus

theorem Inv.lt {E : Env} {S : Store} (h : Inv E S) {i : Nat} {n : Node} (hn : S.nodes[i]? = some n) : i < S.nodes.size := by
  rcases Nat.lt_or_ge i S.nodes.size with hi | hi
  · exact hi
  · simp [Array.getElem?_eq_none hi] at hn

theorem Inv.val_eq {E : Env} {S : Store} (h : Inv E S) {i : Nat} {n : Node} (hn : S.nodes[i]? = some n) :
    val E S.nodes i = nodeVal E S.nodes n :=
  Validate.val_eq E S.nodes i n hn (h.wf i n hn)

theorem nodeVal_prefix (E : Env) {nodes nodes' : Array Node} (hp : Prefix nodes nodes')
    (n : Node) (hn : ∀ a ∈ n.args, a < nodes.size) : nodeVal E nodes' n = nodeVal E nodes n := by
  cases n
  case phi j ins =>
    simp only [nodeVal, Node.args] at hn ⊢
    cases hq : ins[E.pick j]? with
    | none => rfl
    | some a => exact val_prefix E hp a (hn a (List.mem_of_getElem? hq))
  all_goals simp only [nodeVal, Node.args, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq] at hn ⊢
  all_goals first
    | rfl
    | (rw [val_prefix E hp _ hn.1, val_prefix E hp _ hn.2])
    | (rw [val_prefix E hp _ hn])
    | (rw [val_prefix E hp _ hn.1, val_prefix E hp _ hn.2.1, val_prefix E hp _ hn.2.2])

/-- The operand of a width conversion is of its source width (what `Inv.un` keeps). -/
def UnOk (E : Env) (nodes : Array Node) : Node → Prop
  | .un _ fw _ a => val E nodes a < fw.modulus
  | .bin _ w a b => val E nodes a < w.modulus ∧ val E nodes b < w.modulus
  | _ => True

theorem getElem?_push_size {α} (xs : Array α) (x : α) : (xs.push x)[xs.size]? = some x := by
  simp [Array.getElem?_push]

theorem getElem?_push_lt {α} (xs : Array α) (x : α) {i : Nat} (h : i < xs.size) :
    (xs.push x)[i]? = xs[i]? := by
  simp [Array.getElem?_push, Nat.ne_of_lt h]

/-- `mk n r` returns an id of node `n`. When the node is new, `r` must hold its value
(`hr`) and its operands must exist (`hargs`); the graph keeps its invariant. -/
theorem mk_spec {E : Env} {n : Node} {r : Rng} {cfg : Cfg} {st st' : St} {i : Nat}
    (hinv : Inv E st.store) (hargs : ∀ a ∈ n.args, a < st.store.nodes.size)
    (hr : r.Mem (nodeVal E st.store.nodes n)) (hun : UnOk E st.store.nodes n)
    (h : Ok (mk n r) cfg st i st') :
    Inv E st'.store ∧ Prefix st.store.nodes st'.store.nodes ∧ st'.store.nodes[i]? = some n ∧
      val E st'.store.nodes i = nodeVal E st.store.nodes n ∧ st'.exits = st.exits ∧
      st'.next = st.next ∧ st'.loads = st.loads := by
  unfold mk at h
  rw [ok_modifyGet] at h
  obtain ⟨hi, hst⟩ := h
  rcases st with ⟨⟨nodes, ix, srng⟩, exits, next, steps, trail, loads⟩
  have hsz : srng.size = nodes.size := hinv.size
  have hix : ∀ (n : Node) (i : Nat), ix[n]? = some i → nodes[i]? = some n := hinv.ix
  have hwf : ∀ (i : Nat) (n : Node), nodes[i]? = some n → ∀ a ∈ n.args, a < i := hinv.wf
  have hsr : ∀ (i : Nat) (r : Rng), srng[i]? = some r → r.Mem (val E nodes i) := hinv.srng
  have hu : ∀ (i k : Nat) (fw tw : W) (a : Nat), nodes[i]? = some (.un k fw tw a) →
      val E nodes a < fw.modulus := hinv.un
  have hbo : ∀ (i : Nat) (op : BinOp) (w : W) (a b : Nat), nodes[i]? = some (.bin op w a b) →
      val E nodes a < w.modulus ∧ val E nodes b < w.modulus := hinv.binOk
  simp only at hargs hr hun hi hst ⊢
  cases hj : ix.get? n with
  | some j =>
    simp only [hj] at hi hst; subst hi; subst hst
    have hn := hix n i (by simpa using hj)
    exact ⟨hinv, Prefix.refl _, hn, Validate.val_eq E nodes i n hn (hwf i n hn), rfl, rfl, rfl⟩
  | none =>
    simp only [hj] at hi hst; subst hi; subst hst
    have hp : Prefix nodes (nodes.push n) := Prefix.push nodes n
    have hv : val E (nodes.push n) nodes.size = nodeVal E nodes n := by
      rw [val_eq E (nodes.push n) nodes.size n (getElem?_push_size _ _) hargs]
      exact nodeVal_prefix E hp n hargs
    -- the ids of the new graph: an old one, or the new node's
    have cases_id : ∀ i', (nodes.push n)[i']? ≠ none →
        (i' < nodes.size ∧ (nodes.push n)[i']? = nodes[i']?) ∨ i' = nodes.size := by
      intro i' hne
      rcases Nat.lt_or_ge i' nodes.size with hlt | hge
      · exact Or.inl ⟨hlt, getElem?_push_lt _ _ hlt⟩
      · right
        rcases Nat.lt_or_ge i' (nodes.size + 1) with hlt' | hge'
        · omega
        · exact absurd (Array.getElem?_eq_none (by simp; omega)) hne
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hp, getElem?_push_size _ _, hv, rfl, rfl, rfl⟩
    · simp [hsz]
    · intro n' i' h'
      simp only at h'
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next he =>
        have : n = n' := by simpa using he
        subst this; cases h'; exact getElem?_push_size _ _
      · have := hix n' i' h'
        rw [getElem?_push_lt _ _ (Inv.lt (S := ⟨nodes, ix, srng⟩) hinv this)]; exact this
    · intro i' n' h'
      simp only at h'
      rcases cases_id i' (by rw [h']; simp) with ⟨hlt, he⟩ | rfl
      · rw [he] at h'; exact hwf i' n' h'
      · rw [getElem?_push_size] at h'; cases h'; exact hargs
    · intro i' r' h'
      simp only at h'
      have hne : (nodes.push n)[i']? ≠ none := by
        intro hn
        have : (srng.push r)[i']? = none := Array.getElem?_eq_none (by
          have := (Array.getElem?_eq_none_iff).1 hn; simp at this ⊢; omega)
        rw [this] at h'; cases h'
      simp only
      rcases cases_id i' hne with ⟨hlt, _⟩ | rfl
      · rw [getElem?_push_lt _ _ (by omega)] at h'
        rw [val_prefix E hp i' hlt]; exact hsr i' r' h'
      · rw [← hsz, getElem?_push_size] at h'; cases h'
        rw [hv]; exact hr
    · intro i' k fw tw a h'
      simp only at h' ⊢
      rcases cases_id i' (by rw [h']; simp) with ⟨hlt, he⟩ | rfl
      · rw [he] at h'
        have ha : a < nodes.size := Nat.lt_trans (hwf i' _ h' a (by simp [Node.args])) hlt
        rw [val_prefix E hp a ha]; exact hu i' k fw tw a h'
      · rw [getElem?_push_size] at h'; cases h'
        have ha : a < nodes.size := hargs a (by simp [Node.args])
        rw [val_prefix E hp a ha]; exact hun
    · intro i' op w a b h'
      simp only at h' ⊢
      rcases cases_id i' (by rw [h']; simp) with ⟨hlt, he⟩ | rfl
      · rw [he] at h'
        have ha : a < nodes.size := Nat.lt_trans (hwf i' _ h' a (by simp [Node.args])) hlt
        have hb : b < nodes.size := Nat.lt_trans (hwf i' _ h' b (by simp [Node.args])) hlt
        rw [val_prefix E hp a ha, val_prefix E hp b hb]; exact hbo i' op w a b h'
      · rw [getElem?_push_size] at h'; cases h'
        have ha : a < nodes.size := hargs a (by simp [Node.args])
        have hb : b < nodes.size := hargs b (by simp [Node.args])
        rw [val_prefix E hp a ha, val_prefix E hp b hb]; exact hun

theorem node_spec {cfg : Cfg} {st st' : St} {i : Nat} {n : Node} (h : Ok (node i) cfg st n st') :
    st' = st ∧ n = st.store.nodes[i]! := by
  unfold node at h
  rw [ok_bind] at h
  obtain ⟨a, st1, h1, h2⟩ := h
  rw [ok_get] at h1; obtain ⟨ha, hs⟩ := h1
  rw [ok_pure] at h2; obtain ⟨hn, hs'⟩ := h2
  rw [hs', hs, hn, ha]; exact ⟨rfl, rfl⟩

theorem getElem!_some {xs : Array Node} {i : Nat} (h : i < xs.size) : xs[i]? = some xs[i]! := by
  simp [h]

theorem immOf_spec {E : Env} {cfg : Cfg} {st st' : St} {i : Nat} {o : Option Nat}
    (hinv : Inv E st.store) (hi : i < st.store.nodes.size) (h : Ok (immOf? i) cfg st o st') :
    st' = st ∧ ∀ n, o = some n → st.store.nodes[i]? = some (Node.imm n) ∧
      val E st.store.nodes i = n := by
  unfold immOf? at h
  rw [ok_bind] at h
  obtain ⟨nd, st1, h1, h2⟩ := h
  obtain ⟨hs1, hnd⟩ := node_spec h1
  rw [hs1] at h2
  split at h2 <;> rw [ok_pure] at h2 <;> obtain ⟨ho, hs⟩ := h2 <;> subst ho
  · next _ n =>
    refine ⟨hs, fun m hm => ?_⟩
    cases hm
    have : st.store.nodes[i]? = some (Node.imm n) := by rw [getElem!_some hi, ← hnd]
    exact ⟨this, by rw [hinv.val_eq this]; rfl⟩
  · exact ⟨hs, fun _ hm => by cases hm⟩

theorem srngOf_spec {E : Env} {cfg : Cfg} {st st' : St} {i : Nat} {r : Rng}
    (hinv : Inv E st.store) (hi : i < st.store.nodes.size) (h : Ok (srngOf i) cfg st r st') :
    st' = st ∧ r.Mem (val E st.store.nodes i) := by
  unfold srngOf at h
  rw [ok_bind] at h
  obtain ⟨a, st1, h1, h2⟩ := h
  rw [ok_get] at h1; obtain ⟨ha, hs⟩ := h1
  rw [ok_pure] at h2; obtain ⟨hr, hs'⟩ := h2
  rw [hs', hs, hr, ha]
  refine ⟨rfl, ?_⟩
  have hs : i < st.store.srng.size := by rw [hinv.size]; exact hi
  have : st.store.srng[i]? = some st.store.srng[i] := by simp [hs]
  simp only [this, Option.getD_some]
  exact hinv.srng i _ this

/-- The facts a path knows about terms of the graph hold. -/
structure PathOK (E : Env) (S : Store) (s : Side) : Prop where
  rng     : ∀ t r, s.rng[t]? = some r → t < S.nodes.size ∧ r.Mem (val E S.nodes t)
  truth   : ∀ t v, s.truth[t]? = some v → t < S.nodes.size ∧ (val E S.nodes t != 0) = v
  rel     : ∀ a p, p ∈ facts s a → a < S.nodes.size ∧ p.2 < S.nodes.size ∧
              relSem p.1 (val E S.nodes a) (val E S.nodes p.2)

theorem PathOK.prefix {E : Env} {S S' : Store} {s : Side} (h : PathOK E S s)
    (hp : Prefix S.nodes S'.nodes) : PathOK E S' s where
  rng t r ht := by
    obtain ⟨h1, h2⟩ := h.rng t r ht
    exact ⟨Nat.lt_of_lt_of_le h1 hp.1, by rw [val_prefix E hp t h1]; exact h2⟩
  truth t v ht := by
    obtain ⟨h1, h2⟩ := h.truth t v ht
    exact ⟨Nat.lt_of_lt_of_le h1 hp.1, by rw [val_prefix E hp t h1]; exact h2⟩
  rel a p hm := by
    obtain ⟨h1, h2, h3⟩ := h.rel a p hm
    exact ⟨Nat.lt_of_lt_of_le h1 hp.1, Nat.lt_of_lt_of_le h2 hp.1,
      by rw [val_prefix E hp a h1, val_prefix E hp p.2 h2]; exact h3⟩

theorem rangeOf_spec {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {t : Nat} {r : Rng}
    (hinv : Inv E st.store) (hp : PathOK E st.store s) (ht : t < st.store.nodes.size)
    (h : Ok (rangeOf s t) cfg st r st') : st' = st ∧ r.Mem (val E st.store.nodes t) := by
  unfold rangeOf at h
  split at h
  · next r' hr =>
    rw [ok_pure] at h; obtain ⟨h1, h2⟩ := h; rw [h1, h2]; exact ⟨rfl, (hp.rng t r' hr).2⟩
  · exact srngOf_spec hinv ht h

theorem mkImm_spec {E : Env} {cfg : Cfg} {st st' : St} {n i : Nat} (hinv : Inv E st.store)
    (h : Ok (mkImm n) cfg st i st') :
    Inv E st'.store ∧ Prefix st.store.nodes st'.store.nodes ∧ i < st'.store.nodes.size ∧
      val E st'.store.nodes i = n ∧ st'.exits = st.exits ∧ st'.next = st.next ∧
      st'.loads = st.loads := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mk_spec (n := .imm n) (r := Rng.exact n) hinv
    (by simp [Node.args]) (by simp [nodeVal, Rng.exact, Rng.Mem]) (by simp [UnOk]) h
  exact ⟨h1, h2, h1.lt h3, h4, h5⟩

/-! ## Terms of operations -/

/-- Step through one `bind` of a successful run: `ok_step h as a st₁ h₁` splits
`h : Ok (x >>= f) ..` into `h₁ : Ok x .. a st₁` and `h : Ok (f a) ..`. -/
local macro "ok_step " h:ident " as " a:ident st:ident h1:ident : tactic =>
  `(tactic| (rw [ok_bind] at $h:ident
             obtain ⟨$a:ident, $st:ident, $h1:ident, $h:ident⟩ := $h:ident
             try simp only [] at $h:ident))

/-- What a step of the walker that makes a term keeps: the graph only grows, keeps its
invariant, and holds the term `t`, of value `v`. -/
structure Made (E : Env) (st st' : St) (t v : Nat) : Prop where
  inv   : Inv E st'.store
  pre   : Prefix st.store.nodes st'.store.nodes
  lt    : t < st'.store.nodes.size
  eqv   : val E st'.store.nodes t = v
  exits : st'.exits = st.exits
  next  : st'.next = st.next

/-- `binRng` holds the result of `op` on `x` and `y` whatever intervals hold them. -/
def RngOk (op : BinOp) (w : W) (x y : Nat) : Prop :=
  ∀ ra rb : Rng, ra.Mem x → rb.Mem y → (binRng op w ra rb).Mem (binNat op w x y)

theorem rngOk_of_lt {op : BinOp} {w : W} {x y : Nat} (hx : x < w.modulus) (hy : y < w.modulus) :
    RngOk op w x y := fun ra rb ha hb => binRng_sound op w ra rb x y ha hb hx hy

/-- For `add`, whatever the operands. -/
theorem rngOk_add (w : W) (x y : Nat) : RngOk .add w x y := by
  intro ra rb ha hb
  unfold Rng.Mem at ha hb
  simp only [binRng]
  split
  · next h =>
    have : x + y < w.modulus := by rw [mask_eq] at h; have := modulus_pos w; omega
    simp only [binNat, Nat.mod_eq_of_lt this, Rng.Mem]; omega
  · unfold Rng.full Rng.Mem
    exact ⟨Nat.zero_le _, (lt_modulus_iff w _).mp (Nat.mod_lt _ (modulus_pos w))⟩

theorem cmp_le_one (op : BinOp) (w : W) (x y : Nat) (h : op.isComparison = true) :
    binNat op w x y ≤ 1 := by
  cases op <;> simp [BinOp.isComparison] at h <;> simp only [binNat] <;> exact toNat_le_one _

theorem Rng.mem_exact_iff {n x : Nat} : (Rng.exact n).Mem x ↔ x = n := by
  simp only [Rng.exact, Rng.Mem]; omega

/-- `binNode` makes a term of `a op b`. -/
theorem binNode_spec {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {op : BinOp} {w : W}
    {a b t : Nat} {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv : val E st.store.nodes b < w.modulus)
    (h : Ok (binNode s op w a b) cfg st (t, r) st') :
    Made E st st' t (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) := by
  have hok : RngOk op w (val E st.store.nodes a) (val E st.store.nodes b) := rngOk_of_lt hav hbv
  unfold binNode at h
  ok_step h as ra st1 h1
  obtain ⟨hs1, hra⟩ := rangeOf_spec hinv hp ha h1
  rw [hs1] at h
  ok_step h as rb st2 h2
  obtain ⟨hs2, hrb⟩ := rangeOf_spec hinv hp hb h2
  rw [hs2] at h
  have hv := hok ra rb hra hrb
  split at h
  · next hc =>
    ok_step h as i st3 h3
    rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
    cases heq; subst hst
    obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec hinv h3
    have hlo : (binRng op w ra rb).lo = binNat op w (val E st.store.nodes a) (val E st.store.nodes b) := by
      have := hv; unfold Rng.Mem at this; simp at hc; omega
    exact ⟨⟨i1, i2, i3, by rw [i4, hlo], i5, i6⟩, hv⟩
  · ok_step h as sa st3 h3
    obtain ⟨hs3, hsa⟩ := srngOf_spec hinv ha h3
    rw [hs3] at h
    ok_step h as sb st4 h4
    obtain ⟨hs4, hsb⟩ := srngOf_spec hinv hb h4
    rw [hs4] at h
    ok_step h as t' st5 h5
    obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec (n := .bin op w a b) hinv
      (by simp [Node.args, ha, hb]) (by simpa [nodeVal] using hok sa sb hsa hsb) ⟨hav, hbv⟩ h5
    have hval : val E st5.store.nodes t' =
        binNat op w (val E st.store.nodes a) (val E st.store.nodes b) := by rw [m4]; rfl
    have made : Made E st st5 t' (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) :=
      ⟨m1, m2, m1.lt m3, hval, m5, m6⟩
    have hp5 : PathOK E st5.store s := hp.prefix m2
    -- a constant of the comparison: the path decided it
    have const : ∀ (v : Bool) (i : Nat) st6,
        binNat op w (val E st.store.nodes a) (val E st.store.nodes b) = (if v then 1 else 0) →
        Ok (mkImm (if v then 1 else 0)) cfg st5 i st6 →
        Made E st st6 i (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
          (Rng.exact (if v then 1 else 0)).Mem
            (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) := by
      intro v i st6 hvv h6
      obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec m1 h6
      refine ⟨⟨i1, m2.trans i2, i3, by rw [i4, hvv], by rw [i5, m5], by rw [i6, m6]⟩, ?_⟩
      rw [Rng.mem_exact_iff]; exact hvv
    split at h
    · next hcmp =>
      split at h
      · next v hv' =>
        ok_step h as i st6 h6
        rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
        cases heq; subst hst
        apply const v _ _ _ h6
        obtain ⟨-, htv⟩ := hp5.truth t' v hv'
        have hle := cmp_le_one op w (val E st.store.nodes a) (val E st.store.nodes b) hcmp
        rw [hval] at htv
        cases v <;> simp at htv ⊢ <;> omega
      · split at h
        · next v hv' =>
          ok_step h as i st6 h6
          rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
          cases heq; subst hst
          apply const v _ _ _ h6
          have := decideCmpL_sound (facts s) (val E st.store.nodes) (fun a p hm => (hp.rel a p hm).2.2)
            op w a b v hv'
          rw [this]; cases v <;> rfl
        · rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
          cases heq; subst hst; exact ⟨made, hv⟩
    · rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      cases heq; subst hst; exact ⟨made, hv⟩

theorem Made.refl {E : Env} {st : St} {t : Nat} (hinv : Inv E st.store) (ht : t < st.store.nodes.size) :
    Made E st st t (Validate.val E st.store.nodes t) := ⟨hinv, Prefix.refl _, ht, rfl, rfl, rfl⟩

theorem Made.trans {E : Env} {st st1 st2 : St} {t1 v1 t v : Nat} (h1 : Made E st st1 t1 v1)
    (h2 : Made E st1 st2 t v) : Made E st st2 t v :=
  ⟨h2.inv, h1.pre.trans h2.pre, h2.lt, h2.eqv, by rw [h2.exits, h1.exits], by rw [h2.next, h1.next]⟩

theorem binOp_eq_of_beq {o o' : BinOp} (h : (o == o') = true) : o = o' := by
  cases o <;> cases o' <;> first | rfl | exact absurd h (by decide)

theorem w_eq_of_beq {o o' : W} (h : (o == o') = true) : o = o' := by
  cases o <;> cases o' <;> first | rfl | exact absurd h (by decide)

theorem binMul_spec {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {op : BinOp} {w : W}
    {a b t : Nat} {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv : val E st.store.nodes b < w.modulus)
    (h : Ok (binMul s op w a b) cfg st (t, r) st') :
    Made E st st' t (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) := by
  unfold binMul at h
  split at h
  · next hop =>
    have hop := binOp_eq_of_beq hop
    subst hop
    ok_step h as nd st1 h1
    obtain ⟨hs1, hnd⟩ := node_spec h1
    rw [hs1] at h
    split at h
    · next _ tw c =>
      have hna : st.store.nodes[a]? = some (Node.un 1 .w1 tw c) := by
        rw [getElem!_some ha, ← hnd]
      have hca : c < a := hinv.wf a _ hna c (by simp [Node.args])
      have hcv : val E st.store.nodes c < W.w1.modulus := hinv.un a 1 .w1 tw c hna
      have hav : val E st.store.nodes a = val E st.store.nodes c := by
        rw [hinv.val_eq hna]; rfl
      ok_step h as z st2 h2
      obtain ⟨z1, z2, z3, z4, z5, z6, -⟩ := mkImm_spec hinv h2
      have hb2 : b < st2.store.nodes.size := Nat.lt_of_lt_of_le hb z2.1
      ok_step h as sb st3 h3
      obtain ⟨hs3, hsb⟩ := srngOf_spec z1 hb2 h3
      rw [hs3] at h
      ok_step h as t' st4 h4
      have hc2 : c < st2.store.nodes.size := Nat.lt_of_lt_of_le (Nat.lt_trans hca ha) z2.1
      have hval : (if val E st2.store.nodes c ≠ 0 then val E st2.store.nodes b else val E st2.store.nodes z) =
          binNat .mul w (val E st.store.nodes a) (val E st.store.nodes b) := by
        rw [z4, val_prefix E z2 c (Nat.lt_trans hca ha), val_prefix E z2 b hb, hav]
        rw [mul_bool w _ _ (by simp [W.modulus, W.bits] at hcv; omega) hbv]
      obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec (n := .sel c b z) z1
        (by simp [Node.args]; exact ⟨hc2, hb2, z3⟩)
        (by
          simp only [nodeVal]
          apply hull_sound
          by_cases hc0 : val E st2.store.nodes c ≠ 0
          · left; simp only [hc0, ne_eq, not_false_eq_true, ↓reduceIte]; exact hsb
          · right; simp only [hc0, ↓reduceIte, Rng.mem_exact_iff]; exact z4)
        (by simp [UnOk]) h4
      ok_step h as rb st5 h5
      obtain ⟨hs5, hrb⟩ := rangeOf_spec m1 ((hp.prefix z2).prefix m2)
        (Nat.lt_of_lt_of_le hb2 m2.1) h5
      rw [hs5] at h
      have hv4 : val E st4.store.nodes t' = binNat .mul w (val E st.store.nodes a) (val E st.store.nodes b) := by
        rw [m4]; simp only [nodeVal]; exact hval
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]
      refine ⟨⟨m1, z2.trans m2, m1.lt m3, hv4, by rw [m5, z5], by rw [m6, z6]⟩, ?_⟩
      apply hull_sound
      rw [val_prefix E m2 b hb2, val_prefix E z2 b hb] at hrb
      rw [← hval, z4, val_prefix E z2 c (Nat.lt_trans hca ha), val_prefix E z2 b hb]
      by_cases hc0 : val E st.store.nodes c ≠ 0
      · left; simp only [hc0, ne_eq, not_false_eq_true, ↓reduceIte]; exact hrb
      · right; simp only [hc0, ↓reduceIte, Rng.mem_exact_iff]
    · exact binNode_spec hinv hp ha hb hav hbv h
  · exact binNode_spec hinv hp ha hb hav hbv h

/-- What the recursion of `binAdd` must do: make a term of `a + b`. -/
def AddSpec (E : Env) (cfg : Cfg) (rec : Side → BinOp → W → Nat → Nat → M (Nat × Rng)) : Prop :=
  ∀ {st st' : St} {s : Side} {w : W} {a b t : Nat} {r : Rng}, Inv E st.store →
    PathOK E st.store s → a < st.store.nodes.size → b < st.store.nodes.size →
    val E st.store.nodes a < w.modulus → val E st.store.nodes b < w.modulus →
    Ok (rec s .add w a b) cfg st (t, r) st' →
    Made E st st' t (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b))

theorem binAdd_spec {E : Env} {cfg : Cfg} {rec : Side → BinOp → W → Nat → Nat → M (Nat × Rng)}
    (hrec : AddSpec E cfg rec) {st st' : St} {s : Side} {w : W} {a b t : Nat} {ib : Option Nat}
    {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv' : val E st.store.nodes b < w.modulus)
    (hib : ∀ n, ib = some n → st.store.nodes[b]? = some (Node.imm n) ∧ val E st.store.nodes b = n)
    (h : Ok (binAdd rec s w a b ib) cfg st (t, r) st') :
    Made E st st' t (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) := by
  have fallback : Ok (binMul s .add w a b) cfg st (t, r) st' →
      Made E st st' t (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
        r.Mem (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) :=
    binMul_spec hinv hp ha hb hav hbv'
  unfold binAdd at h
  ok_step h as ra st1 h1
  obtain ⟨hs1, hra⟩ := rangeOf_spec hinv hp ha h1
  rw [hs1] at h
  split at h
  · next hc =>
    simp only [addZeroKeeps, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hib0, hhi, -⟩ := hc
    obtain ⟨-, hb0⟩ := hib 0 hib0
    ok_step h as ra' st2 h2
    obtain ⟨hs2, hra'⟩ := rangeOf_spec hinv hp ha h2
    rw [hs2] at h
    rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [hst]
    have hlt : val E st.store.nodes t < w.modulus := by
      rw [lt_modulus_iff]; exact Nat.le_trans hra.2 hhi
    rw [hb0, add_zero w _ hlt]
    exact ⟨Made.refl hinv ha, hra'⟩
  · split at h
    · next c₂ _ =>
      obtain ⟨-, hbv⟩ := hib c₂ rfl
      ok_step h as nd st2 h2
      obtain ⟨hs2, hnd⟩ := node_spec h2
      rw [hs2] at h
      split at h
      · next _ w' x c₁ =>
        have hna : st.store.nodes[a]? = some (Node.bin .add w' x c₁) := by
          rw [getElem!_some ha, ← hnd]
        have hxa : x < a := hinv.wf a _ hna x (by simp [Node.args])
        have hca : c₁ < a := hinv.wf a _ hna c₁ (by simp [Node.args])
        split at h
        · next hw =>
          have hw := w_eq_of_beq hw; subst hw
          ok_step h as oc st3 h3
          obtain ⟨hs3, hoc⟩ := immOf_spec hinv (Nat.lt_trans hca ha) h3
          rw [hs3] at h
          split at h
          · next c₁v =>
            obtain ⟨-, hc₁⟩ := hoc c₁v rfl
            ok_step h as k st4 h4
            obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := mkImm_spec hinv h4
            have hxv := (hinv.binOk a _ _ x c₁ hna).1
            obtain ⟨r1, r2⟩ := hrec k1 (hp.prefix k2)
              (Nat.lt_of_lt_of_le (Nat.lt_trans hxa ha) k2.1) k3
              (by rw [val_prefix E k2 x (Nat.lt_trans hxa ha)]; exact hxv)
              (by rw [k4]; exact Nat.mod_lt _ (modulus_pos _)) h
            have hv : binNat .add w' (val E st4.store.nodes x) (val E st4.store.nodes k) =
                binNat .add w' (val E st.store.nodes a) (val E st.store.nodes b) := by
              rw [val_prefix E k2 x (Nat.lt_trans hxa ha), k4, hinv.val_eq hna]
              simp only [nodeVal]
              rw [hc₁, hbv, addConst_sound]
            rw [hv] at r1 r2
            exact ⟨⟨r1.inv, k2.trans r1.pre, r1.lt, r1.eqv, by rw [r1.exits, k5],
              by rw [r1.next, k6]⟩, r2⟩
          · exact fallback h
        · exact fallback h
      · exact fallback h
    · next hnone =>
      ok_step h as nd st2 h2
      obtain ⟨hs2, hnd⟩ := node_spec h2
      rw [hs2] at h
      split at h
      · next _ w' x c =>
        have hna : st.store.nodes[a]? = some (Node.bin .add w' x c) := by
          rw [getElem!_some ha, ← hnd]
        have hxa : x < a := hinv.wf a _ hna x (by simp [Node.args])
        have hca : c < a := hinv.wf a _ hna c (by simp [Node.args])
        ok_step h as oc st3 h3
        obtain ⟨hs3, -⟩ := immOf_spec hinv (Nat.lt_trans hca ha) h3
        rw [hs3] at h
        split at h
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          have hw := w_eq_of_beq hc.1; subst hw
          ok_step h as p st4 h4
          obtain ⟨xb, rb⟩ := p
          have hbo := hinv.binOk a _ _ x c hna
          obtain ⟨p1, p2⟩ := hrec hinv hp (Nat.lt_trans hxa ha) hb hbo.1 hbv' h4
          simp only at h
          obtain ⟨q1, q2⟩ := hrec p1.inv (hp.prefix p1.pre) p1.lt
            (Nat.lt_of_lt_of_le (Nat.lt_trans hca ha) p1.pre.1)
            (by rw [p1.eqv]; exact Nat.mod_lt _ (modulus_pos _))
            (by rw [val_prefix E p1.pre c (Nat.lt_trans hca ha)]; exact hbo.2) h
          have hv : binNat .add w' (val E st4.store.nodes xb) (val E st4.store.nodes c) =
              binNat .add w' (val E st.store.nodes a) (val E st.store.nodes b) := by
            rw [p1.eqv, val_prefix E p1.pre c (Nat.lt_trans hca ha), hinv.val_eq hna]
            simp only [nodeVal]
            rw [add_reassoc]
          rw [hv] at q1 q2
          exact ⟨p1.trans q1, q2⟩
        · exact fallback h
      · exact fallback h

theorem binNat_comm (op : BinOp) (w : W) (x y : Nat)
    (h : (op == .add || op == .mul || op == .and || op == .or || op == .xor || op == .eq ||
      op == .ne) = true) : binNat op w y x = binNat op w x y := by
  cases op
  all_goals first
    | exact absurd h (by decide)
    | exact add_comm w y x
    | exact mul_comm w y x
    | exact and_comm w y x
    | exact or_comm w y x
    | exact xor_comm w y x
    | exact eq_comm' w y x
    | exact ne_comm' w y x

/-- `binTF` makes a term of `a op b`: its value is the interpreter's `op` on the operands'
values. Operands of an operation other than `add` are values of its width (the input of
`binT` is well typed); the rewrites of `add` need nothing. -/
theorem binTF_spec {E : Env} {cfg : Cfg} : ∀ (fuel : Nat) {st st' : St} {s : Side} {op : BinOp}
    {w : W} {a b t : Nat} {r : Rng}, Inv E st.store → PathOK E st.store s →
    a < st.store.nodes.size → b < st.store.nodes.size →
    val E st.store.nodes a < w.modulus → val E st.store.nodes b < w.modulus →
    Ok (binTF fuel s op w a b) cfg st (t, r) st' →
    Made E st st' t (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' s op w a b t r hinv hp ha hb hav hbv h
    rw [binTF.eq_1] at h
    exact binNode_spec hinv hp ha hb hav hbv h
  | succ fuel ih =>
    intro st st' s op w a b t r hinv hp ha hb hav hbv h
    rw [binTF.eq_2] at h
    ok_step h as ia st1 h1
    obtain ⟨hs1, hia⟩ := immOf_spec hinv ha h1
    rw [hs1] at h
    ok_step h as ib st2 h2
    obtain ⟨hs2, hib⟩ := immOf_spec hinv hb h2
    rw [hs2] at h
    have rest : Ok (if ((op == .add || op == .mul || op == .and || op == .or || op == .xor ||
          op == .eq || op == .ne) && ia.isSome) = true then binTF fuel s op w b a
        else if (op == .add) = true then binAdd (binTF fuel) s w a b ib else binMul s op w a b)
        cfg st (t, r) st' →
        Made E st st' t (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
          r.Mem (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) := by
      intro hr
      split at hr
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        rw [← binNat_comm op w _ _ hc.1]
        exact ih hinv hp hb ha hbv hav hr
      · split at hr
        · next hop =>
          have hop := binOp_eq_of_beq hop; subst hop
          exact binAdd_spec (fun hinv hp ha hb hav hbv h => ih hinv hp ha hb hav hbv h)
            hinv hp ha hb hav hbv hib hr
        · next hop =>
          exact binMul_spec hinv hp ha hb hav hbv hr
    split at h
    · next x y heq =>
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨-, hx⟩ := hia x rfl
      obtain ⟨-, hy⟩ := hib y rfl
      ok_step h as i st3 h3
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]
      obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec hinv h3
      rw [hx, hy]
      exact ⟨⟨i1, i2, i3, i4, i5, i6⟩, Rng.mem_exact_iff.mpr rfl⟩
    · split at h
      · next hab =>
        have hab : a = b := by simpa using hab
        subst hab
        split at h
        · next v hv =>
          ok_step h as i st3 h3
          rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          rw [hst]
          obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec hinv h3
          rw [selfOp_sound op w _ v hv]
          exact ⟨⟨i1, i2, i3, i4, i5, i6⟩, Rng.mem_exact_iff.mpr rfl⟩
        · exact rest h
      · exact rest h

/-- `binT` makes a term of `a op b` (`binTF_spec`). -/
theorem binT_spec {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {op : BinOp} {w : W}
    {a b t : Nat} {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv : val E st.store.nodes b < w.modulus)
    (h : Ok (binT s op w a b) cfg st (t, r) st') :
    Made E st st' t (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) :=
  binTF_spec termFuel hinv hp ha hb hav hbv h

/-! ## A side of the walker and the state of its run -/

/-- Side `s` of the walker describes the state `σ` of its run: each local it binds holds
the value of its term; with `strict` (the input side), each local it does not bind was
never written. -/
structure SideRel (E : Env) (S : Store) (s : Side) (σ : FlowSem.State) (strict : Bool) : Prop where
  vals : ∀ (x t : Nat), s.vals[x]? = some t → t < S.nodes.size ∧ σ.env[x]? = some (val E S.nodes t)
  unb  : strict = true → ∀ (x : Nat), s.vals[x]? = none → σ.env[x]? = none

theorem SideRel.prefix {E : Env} {S S' : Store} {s : Side} {σ : FlowSem.State} {strict : Bool}
    (h : SideRel E S s σ strict) (hp : Prefix S.nodes S'.nodes) : SideRel E S' s σ strict where
  vals x t hx := by
    obtain ⟨h1, h2⟩ := h.vals x t hx
    exact ⟨Nat.lt_of_lt_of_le h1 hp.1, by rw [val_prefix E hp t h1]; exact h2⟩
  unb := h.unb

theorem treeMap_getElem?_insert {β : Type} (m : Std.TreeMap Nat β) (k a : Nat) (v : β) :
    (m.insert k v)[a]? = if k = a then some v else m[a]? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : k = a
  · subst h; simp
  · simp [h]

theorem SideRel.bind {E : Env} {S : Store} {s : Side} {σ : FlowSem.State} {strict : Bool}
    (h : SideRel E S s σ strict) (d t : Nat) (ht : t < S.nodes.size) :
    SideRel E S (Validate.bind s d t) (σ.set d (val E S.nodes t)) strict where
  vals x t' hx := by
    simp only [Validate.bind, treeMap_getElem?_insert, FlowSem.State.set] at hx ⊢
    by_cases hdx : d = x
    · subst hdx; simp at hx; subst hx; exact ⟨ht, by simp⟩
    · simp only [hdx, ↓reduceIte] at hx ⊢; exact h.vals x t' hx
  unb hs x hx := by
    simp only [Validate.bind, treeMap_getElem?_insert, FlowSem.State.set] at hx ⊢
    by_cases hdx : d = x
    · simp [hdx] at hx
    · simp only [hdx, ↓reduceIte] at hx ⊢; exact h.unb hs x hx

theorem PathOK.bind {E : Env} {S : Store} {s : Side} (h : PathOK E S s) (d t : Nat) :
    PathOK E S (Validate.bind s d t) := ⟨h.rng, h.truth, h.rel⟩

theorem not_ok_throw_bind {α β} {e : String} {f : α → M β} {cfg st b st'} :
    ¬ Ok (throw e >>= f) cfg st b st' := by
  rw [ok_bind]; rintro ⟨a, st1, h1, -⟩; exact not_ok_throw h1

/-- An operand an instruction reads is a term of the value the run reads: `use` rejects a
local the walker has not bound, and a bound one holds its term's value. -/
theorem use_spec {E : Env} {cfg : Cfg} {st st' : St} {side : Nat} {s : Side} {σ : FlowSem.State}
    {strict : Bool} {o : Operand} {t : Nat} (hinv : Inv E st.store)
    (hrel : SideRel E st.store s σ strict) (h : Ok (use side s o) cfg st t st') :
    ∃ v, FlowSem.opnd σ o = some v ∧ Made E st st' t v := by
  unfold use at h
  simp only at h
  cases o with
  | imm w n =>
    simp only [opnd] at h
    obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec hinv h
    exact ⟨n, rfl, ⟨i1, i2, i3, i4, i5, i6⟩⟩
  | «local» x =>
    simp only at h
    split at h
    · next hc =>
      simp only [opnd] at h
      rw [Std.TreeMap.contains_eq_isSome_getElem?] at hc
      cases ht' : s.vals.get? x with
      | some t' =>
        rw [ht'] at h; simp only at h
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        rw [Std.TreeMap.get?_eq_getElem?] at ht'
        obtain ⟨h1, h2⟩ := hrel.vals x _ ht'
        exact ⟨_, h2, Made.refl hinv h1⟩
      | none =>
        rw [Std.TreeMap.get?_eq_getElem?] at ht'
        rw [ht'] at hc; cases hc
    · exact absurd h not_ok_throw_bind

/-- `noteRng` records a true interval for a term of the graph. -/
theorem noteRng_spec {E : Env} {cfg : Cfg} {st st' : St} {s s' : Side} {t : Nat} {r : Rng}
    (hinv : Inv E st.store) (hp : PathOK E st.store s) (ht : t < st.store.nodes.size)
    (hr : r.Mem (val E st.store.nodes t)) (h : Ok (noteRng s t r) cfg st s' st') :
    st' = st ∧ s'.vals = s.vals ∧ s'.regs = s.regs ∧ s'.world = s.world ∧ PathOK E st.store s' := by
  unfold noteRng at h
  ok_step h as old st1 h1
  obtain ⟨hs1, hold⟩ := rangeOf_spec hinv hp ht h1
  rw [hs1] at h
  split at h
  · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl, hp⟩
  · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, rfl, ⟨?_, hp.truth, hp.rel⟩⟩
    intro t' r' ht'
    simp only [treeMap_getElem?_insert] at ht'
    split at ht'
    · next he => subst he; cases ht'; exact ⟨ht, meet_sound _ _ _ hold hr⟩
    · exact hp.rng t' r' ht'

theorem bindR_spec {E : Env} {cfg : Cfg} {st st' : St} {s s' : Side} {σ : FlowSem.State}
    {strict : Bool} {d t : Nat} {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (hrel : SideRel E st.store s σ strict) (ht : t < st.store.nodes.size)
    (hr : r.Mem (val E st.store.nodes t)) (h : Ok (bindR s d t r) cfg st s' st') :
    st' = st ∧ PathOK E st.store s' ∧
      SideRel E st.store s' (σ.set d (val E st.store.nodes t)) strict ∧ s'.regs = s.regs := by
  unfold bindR at h
  obtain ⟨h1, h2, h3, -, h5⟩ := noteRng_spec hinv (hp.bind d t) ht hr h
  refine ⟨h1, h5, ?_, h3⟩
  have := hrel.bind d t ht
  exact ⟨fun x t' hx => this.vals x t' (by rw [← h2]; exact hx),
    fun hs x hx => this.unb hs x (by rw [← h2]; exact hx)⟩

/-- `decideCond` settles a condition only as it is: `true` iff its value is not 0. -/
theorem decideCond_spec {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {c : Nat}
    {o : Option Bool} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (hc : c < st.store.nodes.size) (h : Ok (decideCond s c) cfg st o st') :
    st' = st ∧ ∀ v, o = some v → (val E st.store.nodes c != 0) = v := by
  unfold decideCond at h
  ok_step h as nd st1 h1
  obtain ⟨hs1, hnd⟩ := node_spec h1
  rw [hs1] at h
  have hnc : st.store.nodes[c]? = some nd := by rw [getElem!_some hc, hnd]
  split at h
  · next _ n =>
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, fun v hv => ?_⟩
    cases hv; rw [hinv.val_eq (by rw [getElem!_some hc, ← hnd])]; rfl
  · split at h
    · next t ht =>
      rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, fun v hv => ?_⟩
      cases hv; rw [Std.TreeMap.get?_eq_getElem?] at ht; exact (hp.truth c t ht).2
    · ok_step h as r st2 h2
      obtain ⟨hs2, hr⟩ := rangeOf_spec hinv hp hc h2
      rw [hs2] at h
      unfold Rng.Mem at hr
      split at h
      · next hlo =>
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, fun v hv => ?_⟩
        cases hv; simp; omega
      · split at h
        · next hhi =>
          rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨rfl, fun v hv => ?_⟩
          cases hv; simp at hhi ⊢; omega
        · split at h
          · next op w a b _ =>
            rw [ok_pure] at h; obtain ⟨ho, hst⟩ := h; subst ho
            refine ⟨hst, fun v hv => ?_⟩
            have hv' := decideCmpL_sound (facts s) (val E st.store.nodes)
              (fun a p hm => (hp.rel a p hm).2.2) op w a b v hv
            rw [hinv.val_eq hnc]; simp only [nodeVal]; rw [hv']
            cases v <;> rfl
          · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨rfl, fun v hv => by cases hv⟩

theorem unNat_lt (k : Nat) (fw tw : W) (x : Nat) (hk : k ≠ 1) :
    FlowSem.unNat k fw tw x < tw.modulus := by
  have hm := modulus_pos tw
  rcases k with _ | _ | _ | k
  · simp only [FlowSem.unNat, Interp.notNat]; rw [mask_eq]; omega
  · exact absurd rfl hk
  · simp only [FlowSem.unNat, FlowSem.truncNat]; exact Nat.mod_lt _ hm
  · simp only [FlowSem.unNat, Interp.sextNat]; exact ofInt_lt _ _

theorem trunc_mem {R : Rng} {x : Nat} (tw : W) (h : R.Mem x) :
    (if R.hi ≤ tw.mask then R else Rng.full tw).Mem (x % tw.modulus) := by
  split
  · next hle =>
    have : x < tw.modulus := by rw [lt_modulus_iff]; exact Nat.le_trans h.2 hle
    rw [Nat.mod_eq_of_lt this]; exact h
  · unfold Rng.full Rng.Mem
    exact ⟨Nat.zero_le _, (lt_modulus_iff tw _).mp (Nat.mod_lt _ (modulus_pos tw))⟩

theorem full_mem {tw : W} {x : Nat} (h : x < tw.modulus) : (Rng.full tw).Mem x := by
  unfold Rng.full Rng.Mem; exact ⟨Nat.zero_le _, (lt_modulus_iff tw _).mp h⟩

theorem unFold_eq (k : Nat) (fw tw : W) (n : Nat) :
    (match k with
      | 0 => Interp.notNat tw n
      | 1 => n
      | 2 => truncNat tw n
      | _ => Interp.sextNat fw tw n) = FlowSem.unNat k fw tw n := by
  rcases k with _ | _ | _ | k <;> rfl

/-- `unT` makes a term of a width conversion or a `not`. -/
theorem unT_spec {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {k : Nat} {fw tw : W}
    {a t : Nat} {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (ha : a < st.store.nodes.size) (hav : val E st.store.nodes a < fw.modulus)
    (h : Ok (unT s k fw tw a) cfg st (t, r) st') :
    Made E st st' t (FlowSem.unNat k fw tw (val E st.store.nodes a)) ∧
      r.Mem (FlowSem.unNat k fw tw (val E st.store.nodes a)) := by
  unfold unT at h
  ok_step h as oa st1 h1
  obtain ⟨hs1, hoa⟩ := immOf_spec hinv ha h1
  rw [hs1] at h
  split at h
  · next n =>
    obtain ⟨-, hn⟩ := hoa n rfl
    ok_step h as i st2 h2
    rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [hst]
    obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec hinv h2
    rw [hn]
    rcases k with _ | _ | _ | k <;> simp only at i4 ⊢ <;>
      exact ⟨⟨i1, i2, i3, i4, i5, i6⟩, Rng.mem_exact_iff.mpr rfl⟩
  · ok_step h as ra st2 h2
    obtain ⟨hs2, hra⟩ := rangeOf_spec hinv hp ha h2
    rw [hs2] at h
    have hun : UnOk E st.store.nodes (Node.un k fw tw a) := hav
    split at h
    · next hpin =>
      have hlo : val E st.store.nodes a = ra.lo := by
        have hEq : ra.lo = ra.hi := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hpin; exact hpin.1
        have := hra; unfold Rng.Mem at this; omega
      ok_step h as i st3 h3
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]
      obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec hinv h3
      rw [hlo]
      rcases k with _ | _ | _ | k <;> simp only at i4 ⊢ <;>
        exact ⟨⟨i1, i2, i3, i4, i5, i6⟩, Rng.mem_exact_iff.mpr rfl⟩
    · split at h
      · ok_step h as sr st3 h3
        obtain ⟨hs3, hsr⟩ := srngOf_spec hinv ha h3
        rw [hs3] at h
        ok_step h as t' st4 h4
        obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec (n := .un 1 fw tw a) hinv
          (by simp [Node.args, ha]) (by simpa [nodeVal, FlowSem.unNat] using hsr) hav h4
        rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        rw [hst]
        exact ⟨⟨m1, m2, m1.lt m3, m4, m5, m6⟩, by simpa [FlowSem.unNat] using hra⟩
      · ok_step h as sr st3 h3
        obtain ⟨hs3, hsr⟩ := srngOf_spec hinv ha h3
        rw [hs3] at h
        ok_step h as t' st4 h4
        have htm := trunc_mem tw hsr
        have htr := trunc_mem tw hra
        obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec (n := .un 2 fw tw a) hinv
          (by simp [Node.args, ha]) (by simpa [nodeVal, FlowSem.unNat, FlowSem.truncNat] using htm)
          hav h4
        rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        rw [hst]
        exact ⟨⟨m1, m2, m1.lt m3, m4, m5, m6⟩, by simpa [FlowSem.unNat, FlowSem.truncNat] using htr⟩
      · next hk1 hk2 =>
        ok_step h as t' st3 h3
        have hlt := unNat_lt k fw tw (val E st.store.nodes a) hk1
        obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec (n := .un k fw tw a) hinv
          (by simp [Node.args, ha]) (by simp only [nodeVal]; exact full_mem hlt) hun h3
        rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        rw [hst]
        exact ⟨⟨m1, m2, m1.lt m3, m4, m5, m6⟩, full_mem hlt⟩

/-! ## Types of the run's values -/

/-- Every local the run wrote holds a value of its declared type. -/
def TyEnv (tm : Std.HashMap LocalId VTy) (σ : FlowSem.State) : Prop :=
  ∀ (x v : Nat), σ.env[x]? = some v → FlowSem.TyVal (tm.get? x) v

theorem opTy_tyVal {tm : Std.HashMap LocalId VTy} {σ : FlowSem.State} {o : Operand} {t : VTy}
    {v : Nat} (hty : TyEnv tm σ) (ho : FlowSem.OpTy tm o t) (hv : FlowSem.opnd σ o = some v) :
    FlowSem.TyVal (some t) v := by
  cases o with
  | imm w n =>
    obtain ⟨rfl, hn⟩ := ho; simp [FlowSem.opnd] at hv; subst hv; exact hn
  | «local» x =>
    simp only [FlowSem.OpTy] at ho; simp only [FlowSem.opnd] at hv
    have := hty x v hv; rw [ho] at this; exact this

theorem opTy_lt {tm : Std.HashMap LocalId VTy} {σ : FlowSem.State} {o : Operand} {w : W}
    {v : Nat} (hty : TyEnv tm σ) (ho : FlowSem.OpTy tm o (.bv w)) (hv : FlowSem.opnd σ o = some v) :
    v < w.modulus := opTy_tyVal hty ho hv

theorem TyEnv.set {tm : Std.HashMap LocalId VTy} {σ : FlowSem.State} {d v : Nat} (hty : TyEnv tm σ)
    (hd : FlowSem.TyVal (tm.get? d) v) : TyEnv tm (σ.set d v) := by
  intro x u hx
  simp only [FlowSem.State.set, treeMap_getElem?_insert] at hx
  by_cases hdx : d = x
  · subst hdx; simp at hx; subst hx; exact hd
  · simp only [hdx, ↓reduceIte] at hx; exact hty x u hx

theorem modulus_le {f t : W} (h : f.bits ≤ t.bits) : f.modulus ≤ t.modulus :=
  Nat.pow_le_pow_right (by decide) h

/-! ## Read-only steps -/

/-- `x` leaves the walker's state as it is. -/
def RO {α : Type} (x : M α) : Prop := ∀ cfg st a st', Ok x cfg st a st' → st' = st

theorem RO.node (i : Nat) : RO (node i) := fun _ _ _ _ h => (node_spec h).1

theorem RO.bind {α β} {x : M α} {f : α → M β} (hx : RO x) (hf : ∀ a, RO (f a)) : RO (x >>= f) := by
  intro cfg st b st' h
  rw [ok_bind] at h; obtain ⟨a, st1, h1, h2⟩ := h
  rw [hf a cfg st1 b st' h2, hx cfg st a st1 h1]

theorem RO.pure {α} (a : α) : RO (pure a : M α) := fun _ _ _ _ h => (ok_pure.mp h).2

theorem RO.throw {α} (e : String) : RO (throw e : M α) := fun _ _ _ _ h => absurd h not_ok_throw

theorem RO.regionOf (s : Side) (r : Nat) : RO (regionOf s r) := by
  unfold Validate.regionOf
  refine RO.bind (RO.node r) (fun nd => ?_)
  split <;> exact RO.pure _

theorem RO.regionPtr (s : Side) (t : Nat) : RO (regionPtr? s t) := by
  unfold regionPtr?
  refine RO.bind (RO.node t) (fun nd => ?_)
  split
  · exact RO.pure _
  · exact RO.regionOf s _
  · exact RO.pure _

theorem RO.forIn {α : Type} {ts : List α} {b : PUnit} {f : α → PUnit → M (ForInStep PUnit)}
    (hf : ∀ t b, RO (f t b)) : RO (forIn ts b f) := by
  induction ts generalizing b with
  | nil => exact RO.pure _
  | cons t ts ih =>
    rw [List.forIn_cons]
    refine RO.bind (hf t b) (fun r => ?_)
    split
    · exact RO.pure _
    · exact ih

theorem RO.noEscape (s : Side) (ts : List Nat) (what : String) : RO (noEscape s ts what) := by
  unfold Validate.noEscape
  refine RO.bind (RO.forIn (fun t b => RO.bind (RO.regionPtr s t) (fun o => ?_))) (fun _ => RO.pure _)
  split
  · exact RO.bind (RO.throw _) (fun _ => RO.pure _)
  · exact RO.pure _

/-! ## One instruction -/

/-- The instructions `exec1` runs that the proof covers: the scalar operations. -/
def ScalarInst : Inst → Prop
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .mov .. | .select .. => True
  | _ => False

/-- The operands instruction `i` reads are written in `σ`. -/
def OpsDef (σ : FlowSem.State) : Inst → Prop
  | .bin _ _ _ a b => (FlowSem.opnd σ a).isSome ∧ (FlowSem.opnd σ b).isSome
  | .not _ _ a => (FlowSem.opnd σ a).isSome
  | .zext _ _ _ a => (FlowSem.opnd σ a).isSome
  | .trunc _ _ _ a => (FlowSem.opnd σ a).isSome
  | .sext _ _ _ a => (FlowSem.opnd σ a).isSome
  | .mov _ a => (FlowSem.opnd σ a).isSome
  | .select _ _ c a b =>
    (FlowSem.opnd σ c).isSome ∧ (FlowSem.opnd σ a).isSome ∧ (FlowSem.opnd σ b).isSome
  | _ => True

/-- What a step of one side keeps: the graph grew with its invariant, the path's facts hold,
the side describes the run's new state, and that state is well typed. -/
structure Stepped (E : Env) (tm : Std.HashMap LocalId VTy) (st st' : St) (s' : Side)
    (σ' : FlowSem.State) (strict : Bool) : Prop where
  inv   : Inv E st'.store
  pre   : Prefix st.store.nodes st'.store.nodes
  path  : PathOK E st'.store s'
  rel   : SideRel E st'.store s' σ' strict
  ty    : TyEnv tm σ'
  exits : st'.exits = st.exits
  next  : st'.next = st.next

/-- Bind the destination to a term made by the instruction: what `bindR` keeps. -/
theorem stepped_bindR {E : Env} {tm : Std.HashMap LocalId VTy} {cfg : Cfg} {st st1 st2 : St}
    {s s' : Side} {σ : FlowSem.State} {strict : Bool} {d t v : Nat} {r : Rng}
    (hp : PathOK E st.store s) (hrel : SideRel E st.store s σ strict) (hm : Made E st st1 t v)
    (hr : r.Mem v) (hty : TyEnv tm σ) (hd : FlowSem.TyVal (tm.get? d) v)
    (h : Ok (bindR s d t r) cfg st1 s' st2) : Stepped E tm st st2 s' (σ.set d v) strict := by
  obtain ⟨hs, hp', hrel', -⟩ := bindR_spec hm.inv (hp.prefix hm.pre) (hrel.prefix hm.pre) hm.lt
    (by rw [hm.eqv]; exact hr) h
  subst hs
  rw [hm.eqv] at hrel'
  exact ⟨hm.inv, hm.pre, hp', hrel', hty.set hd, hm.exits, hm.next⟩

theorem stepped_bind {E : Env} {tm : Std.HashMap LocalId VTy} {st st1 : St}
    {s : Side} {σ : FlowSem.State} {strict : Bool} {d t v : Nat}
    (hp : PathOK E st.store s) (hrel : SideRel E st.store s σ strict) (hm : Made E st st1 t v)
    (hty : TyEnv tm σ) (hd : FlowSem.TyVal (tm.get? d) v) :
    Stepped E tm st st1 (Validate.bind s d t) (σ.set d v) strict := by
  have := (hrel.prefix hm.pre).bind d t hm.lt
  rw [hm.eqv] at this
  exact ⟨hm.inv, hm.pre, (hp.prefix hm.pre).bind d t, this, hty.set hd, hm.exits, hm.next⟩

theorem Made.prefix_val {E : Env} {st st1 : St} {t v : Nat} (h : Made E st st1 t v)
    {st2 : St} (hp : Prefix st1.store.nodes st2.store.nodes) : val E st2.store.nodes t = v := by
  rw [val_prefix E hp t h.lt, h.eqv]

/-- Two terms made one after the other: the first keeps its value. -/
theorem Made.then {E : Env} {st st1 st2 : St} {t1 v1 t2 v2 : Nat} (h1 : Made E st st1 t1 v1)
    (h2 : Made E st1 st2 t2 v2) : Made E st st2 t1 v1 :=
  ⟨h2.inv, h1.pre.trans h2.pre, Nat.lt_of_lt_of_le h1.lt h2.pre.1, h1.prefix_val h2.pre,
    by rw [h2.exits, h1.exits], by rw [h2.next, h1.next]⟩

/-- Read an operand on top of a made term. -/
theorem use_then {E : Env} {cfg : Cfg} {st st1 st2 : St} {side : Nat} {s : Side}
    {σ : FlowSem.State} {strict : Bool} {o : Operand} {t1 v1 t : Nat}
    (hrel : SideRel E st.store s σ strict) (hm : Made E st st1 t1 v1)
    (h : Ok (use side s o) cfg st1 t st2) :
    ∃ v, FlowSem.opnd σ o = some v ∧ Made E st st2 t v ∧ Made E st st2 t1 v1 := by
  obtain ⟨v, hv, m⟩ := use_spec hm.inv (hrel.prefix hm.pre) h
  exact ⟨v, hv, hm.trans m, hm.then m⟩

theorem exec1_spec {E : Env} {cfg : Cfg} {st st' : St} {side : Nat} {s s' : Side}
    {σ : FlowSem.State} {tm : Std.HashMap LocalId VTy} {results : List VTy} {i : Inst}
    {strict : Bool} (hsc : ScalarInst i) (hinv : Inv E st.store)
    (hp : PathOK E st.store s) (hrel : SideRel E st.store s σ strict) (hty : TyEnv tm σ)
    (hit : FlowSem.InstTy tm results i) (h : Ok (exec1 side i s) cfg st s' st') :
    ∃ σ', (∀ n rest, FlowSem.exec (n + 1) (i :: rest) σ = FlowSem.exec n rest σ') ∧
      Stepped E tm st st' s' σ' strict := by
  have m0 : Made E st st 0 (val E st.store.nodes 0) ∨ True := Or.inr trivial
  clear m0
  unfold exec1 at h
  cases i with
  | bin d op w a b =>
    obtain ⟨hta, htb, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨va, hva, ma⟩ := use_spec hinv hrel h1
    ok_step h as tb st2 h2
    obtain ⟨vb, hvb, mb, ma'⟩ := use_then hrel ma h2
    ok_step h as p st3 h3
    obtain ⟨t, r⟩ := p
    have hla := opTy_lt hty hta hva
    have hlb := opTy_lt hty htb hvb
    obtain ⟨mt, hr⟩ := binT_spec mb.inv (hp.prefix mb.pre) ma'.lt mb.lt
      (by rw [ma'.eqv]; exact hla) (by rw [mb.eqv]; exact hlb) h3
    rw [ma'.eqv, mb.eqv] at mt hr
    simp only at h
    ok_step h as s1 st4 h4
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨σ.set d (binNat op w va vb), fun n rest => by simp [FlowSem.exec, hva, hvb], ?_⟩
    refine stepped_bindR hp hrel (mb.trans mt) hr hty ?_ h4
    split at htd
    · next hc =>
      obtain ⟨v', hv'⟩ := htd
      rw [hv']
      exact Nat.lt_of_le_of_lt (cmp_le_one op w va vb hc)
        (Nat.lt_of_lt_of_le (by decide) (two_le_modulus v'))
    · rw [htd]; exact binNat_lt op w va vb hla hlb
  | not d w a =>
    obtain ⟨hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨va, hva, ma⟩ := use_spec hinv hrel h1
    ok_step h as p st2 h2
    obtain ⟨t, r⟩ := p
    have hla := opTy_lt hty hta hva
    obtain ⟨mt, hr⟩ := unT_spec ma.inv (hp.prefix ma.pre) ma.lt (by rw [ma.eqv]; exact hla) h2
    rw [ma.eqv] at mt hr
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨σ.set d (Interp.notNat w va), fun n rest => by simp [FlowSem.exec, hva], ?_⟩
    refine stepped_bindR hp hrel (ma.trans mt) hr hty ?_ h3
    rw [htd]; exact unNat_lt 0 w w va (by decide)
  | zext d f t a =>
    obtain ⟨hta, htd, hle⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨va, hva, ma⟩ := use_spec hinv hrel h1
    ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    have hla := opTy_lt hty hta hva
    obtain ⟨mt, hr⟩ := unT_spec ma.inv (hp.prefix ma.pre) ma.lt (by rw [ma.eqv]; exact hla) h2
    rw [ma.eqv] at mt hr
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨σ.set d va, fun n rest => by simp [FlowSem.exec, hva], ?_⟩
    refine stepped_bindR hp hrel (ma.trans mt) hr hty ?_ h3
    rw [htd]; exact Nat.lt_of_lt_of_le hla (modulus_le hle)
  | trunc d f t a =>
    obtain ⟨hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨va, hva, ma⟩ := use_spec hinv hrel h1
    ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    have hla := opTy_lt hty hta hva
    obtain ⟨mt, hr⟩ := unT_spec ma.inv (hp.prefix ma.pre) ma.lt (by rw [ma.eqv]; exact hla) h2
    rw [ma.eqv] at mt hr
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨σ.set d (FlowSem.truncNat t va), fun n rest => by simp [FlowSem.exec, hva], ?_⟩
    refine stepped_bindR hp hrel (ma.trans mt) hr hty ?_ h3
    rw [htd]; exact unNat_lt 2 f t va (by decide)
  | sext d f t a =>
    obtain ⟨hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨va, hva, ma⟩ := use_spec hinv hrel h1
    ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    have hla := opTy_lt hty hta hva
    obtain ⟨mt, hr⟩ := unT_spec ma.inv (hp.prefix ma.pre) ma.lt (by rw [ma.eqv]; exact hla) h2
    rw [ma.eqv] at mt hr
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨σ.set d (Interp.sextNat f t va), fun n rest => by simp [FlowSem.exec, hva], ?_⟩
    refine stepped_bindR hp hrel (ma.trans mt) hr hty ?_ h3
    rw [htd]; exact unNat_lt 3 f t va (by decide)
  | mov d a =>
    obtain ⟨ty, hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨va, hva, ma⟩ := use_spec hinv hrel h1
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨σ.set d va, fun n rest => by simp [FlowSem.exec, hva], ?_⟩
    refine stepped_bind hp hrel ma hty ?_
    rw [htd]; exact opTy_tyVal hty hta hva
  | select d ty c a b =>
    obtain ⟨⟨vw, htc⟩, hta, htb, htd⟩ := hit
    simp only at h
    ok_step h as tc st1 h1
    obtain ⟨vc, hvc, mc1⟩ := use_spec hinv hrel h1
    ok_step h as ta st2 h2
    obtain ⟨va, hva, ma2⟩ := use_spec mc1.inv (hrel.prefix mc1.pre) h2
    ok_step h as tb st3 h3
    obtain ⟨vb, hvb, mb3⟩ := use_spec ma2.inv ((hrel.prefix mc1.pre).prefix ma2.pre) h3
    have mc : Made E st st3 tc vc := (mc1.then ma2).then mb3
    have ma : Made E st st3 ta va := (mc1.trans ma2).then mb3
    have mb : Made E st st3 tb vb := (mc1.trans ma2).trans mb3
    have hres : FlowSem.TyVal (tm.get? d) (if vc ≠ 0 then va else vb) := by
      rw [htd]; split
      · exact opTy_tyVal hty hta hva
      · exact opTy_tyVal hty htb hvb
    have hexec : ∀ n rest, FlowSem.exec (n + 1) (Inst.select d ty c a b :: rest) σ =
        FlowSem.exec n rest (σ.set d (if vc ≠ 0 then va else vb)) := by
      intro n rest; simp [FlowSem.exec, hvc, hva, hvb]
    ok_step h as dc st4 h4
    obtain ⟨hs4, hdc⟩ := decideCond_spec mb.inv (hp.prefix mb.pre) mc.lt h4
    rw [hs4] at h
    rw [mc.eqv] at hdc
    refine ⟨_, hexec, ?_⟩
    split at h
    · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
      have hc : vc ≠ 0 := by have := hdc true rfl; simpa using this
      simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte] at hres ⊢
      exact stepped_bind hp hrel ma hty hres
    · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
      have hc : vc = 0 := by have := hdc false rfl; simpa using this
      simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte] at hres ⊢
      exact stepped_bind hp hrel mb hty hres
    · ok_step h as u st5 h5
      have hs5 := RO.noEscape s [ta, tb] "a select" cfg st3 u st5 h5
      rw [hs5] at h
      split at h
      · next hab =>
        have hab : ta = tb := by simpa using hab
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        have hvab : va = vb := by rw [← ma.eqv, ← mb.eqv, hab]
        have : (if vc ≠ 0 then va else vb) = va := by rw [hvab]; split <;> rfl
        rw [this] at hres ⊢
        exact stepped_bind hp hrel ma hty hres
      · ok_step h as ra st6 h6
        obtain ⟨hs6, hra⟩ := rangeOf_spec mb.inv (hp.prefix mb.pre) ma.lt h6
        rw [hs6] at h
        ok_step h as rb st7 h7
        obtain ⟨hs7, hrb⟩ := rangeOf_spec mb.inv (hp.prefix mb.pre) mb.lt h7
        rw [hs7] at h
        ok_step h as sa st8 h8
        obtain ⟨hs8, hsa⟩ := srngOf_spec mb.inv ma.lt h8
        rw [hs8] at h
        ok_step h as sb st9 h9
        obtain ⟨hs9, hsb⟩ := srngOf_spec mb.inv mb.lt h9
        rw [hs9] at h
        rw [ma.eqv] at hra hsa
        rw [mb.eqv] at hrb hsb
        ok_step h as t' st10 h10
        have hsel : nodeVal E st3.store.nodes (Node.sel tc ta tb) = if vc ≠ 0 then va else vb := by
          simp only [nodeVal, mc.eqv, ma.eqv, mb.eqv]
        obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec (n := .sel tc ta tb) mb.inv
          (by simp [Node.args]; exact ⟨mc.lt, ma.lt, mb.lt⟩)
          (by rw [hsel]; apply hull_sound; split
              · left; exact hsa
              · right; exact hsb)
          (by simp [UnOk]) h10
        have mt : Made E st st10 t' (if vc ≠ 0 then va else vb) :=
          mb.trans ⟨m1, m2, m1.lt m3, by rw [m4, hsel], m5, m6⟩
        ok_step h as s1 st11 h11
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        refine stepped_bindR hp hrel mt ?_ hty hres h11
        apply hull_sound; split
        · left; exact hra
        · right; exact hrb
  | _ => exact absurd hsc (by simp [ScalarInst])

theorem step_spec {cfg : Cfg} {st st' : St} {u : Unit} (h : Ok step cfg st u st') :
    st'.store = st.store ∧ st'.exits = st.exits ∧ st'.next = st.next := by
  unfold step at h
  ok_step h as a st1 h1
  rw [ok_get] at h1; obtain ⟨rfl, rfl⟩ := h1
  ok_step h as c st2 h2
  rw [ok_read] at h2; obtain ⟨rfl, rfl⟩ := h2
  split at h
  · exact absurd h not_ok_throw
  · rw [ok_set] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem Stepped.refl {E : Env} {tm : Std.HashMap LocalId VTy} {st : St} {s : Side}
    {σ : FlowSem.State} {strict : Bool} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (hrel : SideRel E st.store s σ strict) (hty : TyEnv tm σ) : Stepped E tm st st s σ strict :=
  ⟨hinv, Prefix.refl _, hp, hrel, hty, rfl, rfl⟩

theorem Stepped.trans {E : Env} {tm : Std.HashMap LocalId VTy} {st st1 st2 : St} {s1 s2 : Side}
    {σ1 σ2 : FlowSem.State} {strict : Bool} (h1 : Stepped E tm st st1 s1 σ1 strict)
    (h2 : Stepped E tm st1 st2 s2 σ2 strict) : Stepped E tm st st2 s2 σ2 strict :=
  ⟨h2.inv, h1.pre.trans h2.pre, h2.path, h2.rel, h2.ty, by rw [h2.exits, h1.exits],
    by rw [h2.next, h1.next]⟩

/-- A step that leaves the graph alone. -/
theorem Stepped.same {E : Env} {tm : Std.HashMap LocalId VTy} {st st' : St} {s : Side}
    {σ : FlowSem.State} {strict : Bool} (h : Stepped E tm st st s σ strict)
    (hs : st'.store = st.store) (he : st'.exits = st.exits) (hn : st'.next = st.next) :
    Stepped E tm st st' s σ strict := by
  refine ⟨?_, ?_, ?_, ?_, h.ty, he, hn⟩
  · rw [hs]; exact h.inv
  · rw [hs]; exact Prefix.refl _
  · rw [hs]; exact h.path
  · rw [hs]; exact h.rel

/-- A scalar instruction the run gets past reads only written locals. -/
theorem opsDef_of_ne_err {i : Inst} {n : Nat} {rest : List Inst} {σ : FlowSem.State}
    (hsc : ScalarInst i) (h : FlowSem.exec (n + 1) (i :: rest) σ ≠ .err) : OpsDef σ i := by
  cases i <;> simp only [ScalarInst] at hsc <;> simp only [FlowSem.exec] at h <;>
    simp only [OpsDef]
  all_goals (repeat' split at h) <;> simp_all

theorem isLocal_of_scalar {i : Inst} (h : ScalarInst i) : isLocal i = true := by
  cases i <;> first | rfl | exact absurd h (by simp [ScalarInst])

theorem scalar_not_ite {i : Inst} (h : ScalarInst i) {c : Operand} {t e : List Inst} :
    i ≠ .ite c t e := by
  rintro rfl; exact absurd h (by simp [ScalarInst])

theorem scalar_not_switch {i : Inst} (h : ScalarInst i) {c : Operand} {w : W}
    {ar : List (List Nat × List Inst)} {d : List Inst} : i ≠ .switch c w ar d := by
  rintro rfl; exact absurd h (by simp [ScalarInst])

theorem scalar_not_brIf {i : Inst} (h : ScalarInst i) {c : Operand} {l : String} :
    i ≠ .brIf c l := by
  rintro rfl; exact absurd h (by simp [ScalarInst])

/-- The straight-line fragment: scalar operations, `ret` and `trap`. -/
def StraightInst (i : Inst) : Prop := ScalarInst i ∨ (∃ vs, i = .ret vs) ∨ (∃ r k, i = .trap r k)

/-- Where `advance` stops on a straight-line list: a return, a trap, or the end. -/
def Stop : Option Inst → List Inst → Prop
  | none, rest => rest = []
  | some i, _ => (∃ vs, i = .ret vs) ∨ (∃ r k, i = .trap r k)

theorem advanceF_spec {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    {strict : Bool} :
    ∀ (fuel : Nat) {st st' : St} {side : Nat} {xs : List Inst} {s s' : Side}
      {oi : Option Inst} {rest : List Inst} {σ : FlowSem.State},
    (∀ i ∈ xs, StraightInst i) → (∀ i ∈ xs, FlowSem.InstTy tm results i) →
    Inv E st.store → PathOK E st.store s → SideRel E st.store s σ strict → TyEnv tm σ →
    Ok (advanceF fuel side xs s) cfg st (oi, rest, s') st' →
    ∃ σ' k, (∀ n, FlowSem.exec (n + k) xs σ = FlowSem.exec n (pushBack oi rest) σ') ∧
      Stepped E tm st st' s' σ' strict ∧ Stop oi rest := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' side xs s s' oi rest σ _ _ _ _ _ _ h
    rw [advanceF.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel ih =>
    intro st st' side xs s s' oi rest σ hfr hty' hinv hp hrel hty h
    cases xs with
    | nil =>
      rw [advanceF.eq_def] at h
      simp only at h
      rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨σ, 0, fun n => rfl, Stepped.refl hinv hp hrel hty, rfl⟩
    | cons i xs =>
      rw [advanceF.eq_def] at h
      simp only at h
      ok_step h as u st1 h1
      obtain ⟨hs1, he1, hn1⟩ := step_spec h1
      have hfi := hfr i (List.mem_cons_self ..)
      rcases hfi with hsc | ⟨vs, rfl⟩ | ⟨r, k, rfl⟩
      · -- a scalar instruction: `exec1`, then on
        have hloc : isLocal i = true := isLocal_of_scalar hsc
        split at h
        · next c t e => exact absurd rfl (scalar_not_ite hsc (c := c) (t := t) (e := e))
        · next c l => exact absurd rfl (scalar_not_brIf hsc (c := c) (l := l))
        · next c w ar d => exact absurd rfl (scalar_not_switch hsc (c := c) (w := w) (ar := ar) (d := d))
        · simp only [hloc, ↓reduceIte] at h
          ok_step h as s1 st2 h2
          have hinv1 : Inv E st1.store := by rw [hs1]; exact hinv
          have hp1 : PathOK E st1.store s := by rw [hs1]; exact hp
          have hrel1 : SideRel E st1.store s σ strict := by rw [hs1]; exact hrel
          obtain ⟨σ1, hex, hst⟩ := exec1_spec hsc hinv1 hp1 hrel1 hty
            (hty' i (List.mem_cons_self ..)) h2
          obtain ⟨σ', k, hex', hst', hstop⟩ := ih (fun j hj => hfr j (List.mem_cons_of_mem _ hj))
            (fun j hj => hty' j (List.mem_cons_of_mem _ hj)) hst.inv hst.path hst.rel hst.ty h
          refine ⟨σ', k + 1, fun n => ?_, ?_, hstop⟩
          · rw [show n + (k + 1) = (n + k) + 1 by omega, hex, hex']
          · have h0 : Stepped E tm st st1 s σ strict :=
              (Stepped.refl hinv hp hrel hty).same hs1 he1 hn1
            exact (h0.trans hst).trans hst'
      all_goals
        simp only at h
        simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
        refine ⟨σ, 0, fun n => rfl, (Stepped.refl hinv hp hrel hty).same hs1 he1 hn1, ?_⟩
        simp [Stop]

theorem advance_spec {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    {strict : Bool} {st st' : St} {side : Nat} {xs : List Inst} {s s' : Side}
    {oi : Option Inst} {rest : List Inst} {σ : FlowSem.State}
    (hfr : ∀ i ∈ xs, StraightInst i) (hty' : ∀ i ∈ xs, FlowSem.InstTy tm results i)
    (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (hrel : SideRel E st.store s σ strict) (hty : TyEnv tm σ)
    (h : Ok (advance side xs s) cfg st (oi, rest, s') st') :
    ∃ σ' k, (∀ n, FlowSem.exec (n + k) xs σ = FlowSem.exec n (pushBack oi rest) σ') ∧
      Stepped E tm st st' s' σ' strict ∧ Stop oi rest := by
  unfold advance at h
  ok_step h as c st1 h1
  rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
  exact advanceF_spec _ hfr hty' hinv hp hrel hty h

/-- An operand list read by an instruction: terms of the values the run reads. -/
theorem mapM_use_spec {E : Env} {cfg : Cfg} {side : Nat} {s : Side} {σ : FlowSem.State}
    {strict : Bool} :
    ∀ (vs : List Operand) {st st' : St} {ts : List Nat}, Inv E st.store →
    SideRel E st.store s σ strict → Ok (vs.mapM (use side s)) cfg st ts st' →
    ∃ vals, vs.mapM (FlowSem.opnd σ) = some vals ∧ Inv E st'.store ∧
      Prefix st.store.nodes st'.store.nodes ∧ ts.map (val E st'.store.nodes) = vals ∧
      (∀ t ∈ ts, t < st'.store.nodes.size) := by
  intro vs
  induction vs with
  | nil =>
    intro st st' ts hinv _ h
    rw [List.mapM_nil, ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, hinv, Prefix.refl _, rfl, by simp⟩
  | cons o vs ih =>
    intro st st' ts hinv hrel h
    rw [List.mapM_cons] at h
    ok_step h as t st1 h1
    obtain ⟨v, hv, m⟩ := use_spec hinv hrel h1
    ok_step h as ts' st2 h2
    obtain ⟨vals, hvals, i2, p2, e2, l2⟩ := ih m.inv (hrel.prefix m.pre) h2
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨v :: vals, by simp [List.mapM_cons, hv, hvals], i2, m.pre.trans p2, ?_, ?_⟩
    · simp [e2, m.prefix_val p2]
    · intro t' ht'
      simp only [List.mem_cons] at ht'
      rcases ht' with rfl | ht'
      · exact Nat.lt_of_lt_of_le m.lt p2.1
      · exact l2 t' ht'

theorem trapReason_eq_of_beq {r r' : TrapReason} (h : (r == r') = true) : r = r' := by
  cases r <;> cases r' <;> first | rfl | exact absurd h (by decide)

/-- How the runs of the two sides of a function end, matched: the same values returned,
the same trap, or both falling off the end. -/
def OutMatch : FlowSem.Out → FlowSem.Out → Prop
  | .ret vs _, .ret vs' _ => vs = vs'
  | .trap r _, .trap r' _ => r = r'
  | .next _, .next _ => True
  | _, _ => False

/-- The test `walk` makes after the input's side stopped: a guard the linear engine removed?
It changes nothing. -/
theorem removedGuard_spec {ia : Option Inst} {cfg : Cfg} {st st' : St} {r : Option (Nat × Operand)}
    (h : Ok (removedGuard? ia) cfg st r st') :
    st' = st ∧
      (∀ k c, r = some (k, c) →
        ∃ rs, ia = some (.ite c [.trap rs k] []) ∧ cfg.linSites.contains k = true) ∧
      (r = none → ∀ i k, ia = some i → guardSite? i = some k →
        cfg.linSites.contains k = false) := by
  unfold removedGuard? at h
  split at h
  · next c rs k =>
    ok_step h as cf st1 h1
    rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, fun k' c' hr => ?_, fun hr i k' hi hk => ?_⟩
    · split at hr
      · next hl => cases hr; exact ⟨rs, rfl, hl⟩
      · cases hr
    · cases hi; simp only [guardSite?, Option.some.injEq] at hk; subst hk
      split at hr
      · cases hr
      · next hl => simpa using hl
  · next hn =>
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, fun _ _ h => (by cases h), fun _ i k hi hk => ?_⟩
    subst hi
    unfold guardSite? at hk
    split at hk
    · next c rs k' => exact absurd rfl (hn c rs k')
    · cases hk

/-- `walk` on two straight-line lists: whenever the input's run ends (not in an error), the
output's run ends the same way. -/
theorem walk_spec {E : Env} {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy}
    {fuel : Nat} {st st' : St} {xs ys : List Inst} {a b : Side} {res : Option (Side × Side)}
    {σ1 σ2 : FlowSem.State}
    (hfx : ∀ i ∈ xs, StraightInst i) (hfy : ∀ i ∈ ys, StraightInst i)
    (htx : ∀ i ∈ xs, FlowSem.InstTy tm0 results i) (hty : ∀ i ∈ ys, FlowSem.InstTy tm1 results i)
    (hinv : Inv E st.store) (hpa : PathOK E st.store a) (hpb : PathOK E st.store b)
    (hra : SideRel E st.store a σ1 true) (hrb : SideRel E st.store b σ2 false)
    (hta : TyEnv tm0 σ1) (htb : TyEnv tm1 σ2)
    (h : Ok (walk fuel xs ys a b) cfg st res st') :
    ∀ N o, FlowSem.exec N xs σ1 = o → o ≠ .err → ∃ N', OutMatch o (FlowSem.exec N' ys σ2) := by
  intro N o hN ho
  cases fuel with
  | zero => rw [walk.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel =>
  rw [walk.eq_def] at h
  simp only at h
  ok_step h as pa st1 h1
  obtain ⟨ia, xs', a'⟩ := pa
  obtain ⟨σ1', k1, hex1, hs1, hstop1⟩ := advance_spec (side := 0) hfx htx hinv hpa hra hta h1
  simp only at h
  ok_step h as g st1' hg
  obtain ⟨hst, hgs, -⟩ := removedGuard_spec hg
  rw [hst] at h
  -- straight-line code has no guard to stop at
  obtain rfl : g = none := by
    cases g with
    | none => rfl
    | some kc => obtain ⟨rs, rfl, -⟩ := hgs kc.1 kc.2 rfl; simp [Stop] at hstop1
  simp only at h
  ok_step h as pb st2 h2
  obtain ⟨ib, ys', b'⟩ := pb
  obtain ⟨σ2', k2, hex2, hs2, hstop2⟩ := advance_spec (side := 1) hfy hty
    hs1.inv (hpb.prefix hs1.pre) (hrb.prefix hs1.pre) htb h2
  simp only at h
  -- the input's run from where its side stopped
  have hM : FlowSem.exec N (pushBack ia xs') σ1' = o := by
    rw [← hex1 N, FlowSem.exec_mono N k1 xs σ1 (by rw [hN]; exact ho), hN]
  rcases ia with _ | i <;> rcases ib with _ | j
  · simp only [Stop] at hstop1 hstop2; subst hstop1; subst hstop2
    cases N with
    | zero => simp [FlowSem.exec] at hM; exact absurd hM.symm ho
    | succ N =>
      simp only [pushBack, FlowSem.exec] at hM; subst hM
      exact ⟨1 + k2, by rw [hex2 1]; simp [pushBack, FlowSem.exec, OutMatch]⟩
  · simp only [Stop] at hstop1 hstop2; subst hstop1
    rcases hstop2 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ <;> simp only at h <;>
      (ok_step h as d st3 h3; exact absurd h not_ok_throw_bind)
  · simp only [Stop] at hstop1 hstop2; subst hstop2
    rcases hstop1 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ <;> simp only at h <;>
      (ok_step h as d st3 h3; exact absurd h not_ok_throw_bind)
  · simp only [Stop] at hstop1 hstop2
    -- the output's run from where its side stopped
    have hpost : ∀ n, FlowSem.exec (n + 1 + k2) ys σ2 = FlowSem.exec (n + 1) (j :: ys') σ2' :=
      fun n => hex2 (n + 1)
    -- the input's run got past the start of its last instruction
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := by
      cases N with
      | zero => simp [FlowSem.exec] at hM; exact absurd hM.symm ho
      | succ M => exact ⟨M, rfl⟩
    rcases hstop1 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ <;> rcases hstop2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ <;>
      simp only at h
    · -- both return: the same terms, so the same values
      simp only [pushBack, FlowSem.exec] at hM
      cases hv : vs.mapM (FlowSem.opnd σ1') with
      | none => rw [hv] at hM; exact absurd hM.symm ho
      | some vals =>
        rw [hv] at hM; subst hM
        ok_step h as ta st3 h3
        obtain ⟨vals1, hv1, i3, p3, e3, l3⟩ := mapM_use_spec (side := 0) vs hs2.inv
          (hs1.rel.prefix hs2.pre) h3
        rw [hv] at hv1; cases hv1
        ok_step h as u st4 h4
        rw [RO.noEscape a' ta "a return" cfg st3 u st4 h4] at h
        ok_step h as u st5 h5
        rw [RO.noEscape b' ta "a return" cfg st3 u st5 h5] at h
        ok_step h as tb st6 h6
        obtain ⟨vals2, hv2, i6, p6, e6, l6⟩ := mapM_use_spec (side := 1) vs' i3
          ((hs2.rel.prefix p3)) h6
        ok_step h as u st7 h7
        unfold eqTerms at h7
        split at h7
        · next heq =>
          have heq : ta = tb := by simpa using heq
          subst heq
          refine ⟨M + 1 + k2, ?_⟩
          rw [hpost M]
          simp only [FlowSem.exec, hv2, OutMatch]
          rw [← e6, ← e3]
          exact List.map_congr_left (fun t ht => (val_prefix E p6 t (l3 t ht)).symm)
        · exact absurd h7 not_ok_throw
    · ok_step h as d1 st3 h3; ok_step h as d2 st4 h4; exact absurd h not_ok_throw_bind
    · ok_step h as d1 st3 h3; ok_step h as d2 st4 h4; exact absurd h not_ok_throw_bind
    · -- both trap: the same reason
      simp only [pushBack, FlowSem.exec] at hM; subst hM
      split at h
      · next hr =>
        have hr : r = r' := trapReason_eq_of_beq hr
        subst hr
        exact ⟨M + 1 + k2, by rw [hpost M]; simp [FlowSem.exec, OutMatch]⟩
      · exact absurd h not_ok_throw_bind

/-! ## The whole function -/

theorem w_eq_of_beq' {o o' : W} (h : (o == o') = true) : o = o' := by
  cases o <;> cases o' <;> first | rfl | exact absurd h (by decide)

theorem w_beq_self (o : W) : (o == o) = true := by cases o <;> decide

/-- The derived equality test of value types is equality (the signature check of
`checkFunc` compares result types with it). -/
instance : LawfulBEq VTy where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp only [BEq.beq, Clever.Flow.instBEqVTy.beq] at h <;>
      first
      | exact absurd h (by decide)
      | rfl
      | exact congrArg VTy.bv (w_eq_of_beq' h)
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at h
         obtain ⟨h1, h2⟩ := h
         rw [w_eq_of_beq' h1, h2])
  rfl {a} := by
    cases a <;> simp only [BEq.beq, Clever.Flow.instBEqVTy.beq, Bool.and_eq_true, decide_true,
      and_true]
    all_goals exact w_beq_self _

theorem PathOK.empty {E : Env} {S : Store} (w : Nat) : PathOK E S { world := w } where
  rng t r h := by simp at h
  truth t v h := by simp at h
  rel a p h := by simp [facts] at h

theorem rngOfTy_mem {t : Option VTy} {v : Nat} (h : FlowSem.TyVal t v) : (rngOfTy t).Mem v := by
  unfold FlowSem.TyVal at h
  split at h
  · simp only [rngOfTy]; exact full_mem h
  · simp only [rngOfTy, anyRng, Rng.Mem]; constructor <;> omega
  · exact absurd h id

/-- The loop of `checkFunc` that gives each parameter its symbol: the side it makes describes
the run's state with the arguments in the parameters. -/
theorem params_spec {E : Env} {cfg : Cfg} (tm : Std.HashMap LocalId VTy) :
    ∀ (ps : List LocalId) (vs : List Nat) (k0 : Nat) (a0 : Side) (env0 : FlowSem.Env)
      {st st' : St} {a : Side} {k : Nat},
    vs.length = ps.length → (∀ j, j < ps.length → E.arg (k0 + j) = vs.getD j 0) →
    (∀ p ∈ (ps.zip vs), FlowSem.TyVal (tm.get? p.1) p.2) →
    Inv E st.store → PathOK E st.store a0 → SideRel E st.store a0 ⟨env0⟩ true →
    Ok (forIn ps (a0, k0) fun p (s : Side × Nat) => do
        let t ← mk (Node.sym s.2 (bitsOfTy (tm.get? p))) (rngOfTy (tm.get? p))
        pure (ForInStep.yield (Validate.bind s.1 p t, s.2 + 1))) cfg st (a, k) st' →
    Inv E st'.store ∧ Prefix st.store.nodes st'.store.nodes ∧ PathOK E st'.store a ∧
      SideRel E st'.store a ⟨(ps.zip vs).foldl (fun m (p, v) => m.insert p v) env0⟩ true := by
  intro ps
  induction ps with
  | nil =>
    intro vs k0 a0 env0 st st' a k hlen _ _ hinv hp hrel h
    rw [List.forIn_nil, ok_pure] at h; obtain ⟨heq, rfl⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    simp at hlen; subst hlen
    exact ⟨hinv, Prefix.refl _, hp, by simpa using hrel⟩
  | cons p ps ih =>
    intro vs k0 a0 env0 st st' a k hlen hE hty hinv hp hrel h
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.forIn_cons] at h
      ok_step h as r st1 h1
      ok_step h1 as t st2 h2
      rw [ok_pure] at h1; obtain ⟨rfl, rfl⟩ := h1
      simp only at h
      have hv : E.arg k0 = v := by simpa using hE 0 (by simp)
      have htv : FlowSem.TyVal (tm.get? p) v := hty (p, v) (by simp)
      obtain ⟨m1, m2, m3, m4, -, -, -⟩ := mk_spec (n := .sym k0 (bitsOfTy (tm.get? p))) hinv
        (by simp [Node.args]) (by simp only [nodeVal, hv]; exact rngOfTy_mem htv)
        (by simp [UnOk]) h2
      have hrel' := (hrel.prefix m2).bind p t (m1.lt m3)
      rw [m4] at hrel'; simp only [nodeVal, hv] at hrel'
      obtain ⟨i1, i2, i3, i4⟩ := ih vs (k0 + 1) _ (env0.insert p v) hlen
        (fun j hj => by rw [show k0 + 1 + j = k0 + (j + 1) by omega]; simpa using hE (j + 1) (by simp; omega))
        (fun q hq => hty q (by simp [hq]))
        m1 ((hp.prefix m2).bind p t) hrel' h
      exact ⟨i1, m2.trans i2, i3, by simpa using i4⟩

theorem except_throw_bind {α β : Type} (e : String) (f : α → Except String β) :
    ((throw e : Except String α) >>= f) = throw e := rfl

theorem except_throw_ne_ok {α : Type} {e : String} {a : α} : (throw e : Except String α) ≠ .ok a := by
  intro h; cases h

theorem inv_empty (E : Env) : Inv E {} where
  size := rfl
  ix n i h := by simp at h
  wf i n h := by simp at h
  srng i r h := by simp at h
  un i k fw tw a h := by simp at h
  binOk i op w a b h := by simp at h

theorem SideRel.loose {E : Env} {S : Store} {s : Side} {σ : FlowSem.State} {strict : Bool}
    (h : SideRel E S s σ strict) : SideRel E S s σ false := ⟨h.vals, fun h => by cases h⟩

/-- The run's state at a call: each parameter holds its argument, of its type. -/
theorem tyEnv_foldl (tm : Std.HashMap LocalId VTy) :
    ∀ (ps : List (LocalId × Nat)) (env0 : FlowSem.Env), TyEnv tm ⟨env0⟩ →
    (∀ p ∈ ps, FlowSem.TyVal (tm.get? p.1) p.2) →
    TyEnv tm ⟨ps.foldl (fun m (p, v) => m.insert p v) env0⟩ := by
  intro ps
  induction ps with
  | nil => intro env0 h _; exact h
  | cons q ps ih =>
    intro env0 h hq
    simp only [List.foldl_cons]
    apply ih _ _ (fun p hp => hq p (by simp [hp]))
    exact TyEnv.set (σ := ⟨env0⟩) h (hq q (by simp))

theorem allTy_mem {tm : Std.HashMap LocalId VTy} {res : List VTy} :
    ∀ {xs : List Inst}, FlowSem.AllTy tm res xs → ∀ i ∈ xs, FlowSem.InstTy tm res i := by
  intro xs
  induction xs with
  | nil => intro _ i hi; simp at hi
  | cons j xs ih =>
    intro h i hi
    unfold FlowSem.AllTy at h
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact h.1
    · exact ih h.2.1 i hi

/-- **The validator is sound on straight-line functions.** If `checkFunc` accepts `g` as the
optimized form of `f` (no inlining log), both well typed and made of scalar operations,
`ret` and `trap`, then `g` refines `f` in `FlowSem`: whenever `f` returns or traps on some
arguments, `g` returns the same values or traps for the same reason. -/
theorem checkFunc_sound_straight (f g : Func) (h : Hints) (n : Checked) (hmod : h.module = none)
    (hfx : ∀ i ∈ f.body, StraightInst i) (hfy : ∀ i ∈ g.body, StraightInst i)
    (hwf : FlowSem.WellTyped f) (hwg : FlowSem.WellTyped g)
    (hc : checkFunc f g h = .ok n) : FlowSem.Refines f g := by
  intro args fuel r hrun
  unfold checkFunc at hc
  rw [hmod] at hc
  simp only [pure_bind] at hc
  split at hc
  · next hsig =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hsig
    obtain ⟨hps, hres⟩ := hsig
    split at hc
    · next hpty =>
      split at hc
      · next a st heq =>
        -- the run of `f`
        simp only [FlowSem.run] at hrun
        split at hrun
        · cases hrun
        · next hargs =>
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hargs
          have hargs' := hargs
          simp only [FlowSem.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
            decide_eq_true_eq] at hargs'
          obtain ⟨hlen, htys⟩ := hargs'
          -- the walker's run: the world, the parameters, the bodies
          let E : Env := { arg := fun k => args.getD k 0 }
          have hok : Ok _ _ {} a st := heq
          ok_step hok as w st1 h1
          obtain ⟨m1, m2, m3, -, -, -, -⟩ := mk_spec (E := E) (n := .op "world" [] []) (inv_empty E)
            (by simp [Node.args]) (by simp [nodeVal, anyRng, Rng.Mem]) (by simp [UnOk]) h1
          ok_step hok as sk st2 h2
          obtain ⟨a0, k0⟩ := sk
          have htm : (#[FlowSem.tyMap f, FlowSem.tyMap g][0]! : Std.HashMap LocalId VTy) =
              FlowSem.tyMap f := rfl
          obtain ⟨p1, p2, p3, p4⟩ := params_spec (E := E) (FlowSem.tyMap f) f.params args 0
            { world := w } {} hlen (fun j _ => by simp [E])
            (fun q hq => htys q hq) m1 (PathOK.empty w) ⟨fun x t hx => by simp at hx,
              fun _ x _ => by simp⟩ h2
          ok_step hok as res st3 h3
          -- the two runs from the same state
          have hty0 : TyEnv (FlowSem.tyMap f)
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩ :=
            tyEnv_foldl _ _ _ (fun x v hx => by simp at hx) htys
          have hpty' : ∀ p ∈ f.params, (FlowSem.tyMap f).get? p = (FlowSem.tyMap g).get? p := by
            simpa [FlowSem.tyMap] using hpty
          have hty1 : TyEnv (FlowSem.tyMap g)
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩ :=
            tyEnv_foldl _ _ _ (fun x v hx => by simp at hx)
              (fun q hq => by rw [← hpty' q.1 (List.of_mem_zip hq).1]; exact htys q hq)
          have hwalk := walk_spec (results := f.results) hfx hfy (allTy_mem hwf)
            (by rw [hres]; exact allTy_mem hwg) p1 p3 p3 p4 p4.loose hty0 hty1 h3
          -- `f`'s run ends; so does `g`'s, the same way
          have hgargs : FlowSem.argsOk g args = true := by
            simp only [FlowSem.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
              decide_eq_true_eq, ← hps]
            exact ⟨hlen, fun q hq => by rw [← hpty' q.1 (List.of_mem_zip hq).1]; exact htys q hq⟩
          revert hrun
          cases ho : FlowSem.exec fuel f.body
              { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} } with
          | err => intro hrun; cases hrun
          | br l σ' => intro hrun; cases hrun
          | ret vs σ' =>
            intro hrun; cases hrun
            obtain ⟨N', hm⟩ := hwalk fuel _ ho (by intro h; cases h)
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps]
            revert hm
            cases FlowSem.exec N' g.body
              { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} } <;>
              simp [OutMatch] <;> exact fun h => h.symm
          | trap rr σ' =>
            intro hrun; cases hrun
            obtain ⟨N', hm⟩ := hwalk fuel _ ho (by intro h; cases h)
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps]
            revert hm
            cases FlowSem.exec N' g.body
              { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} } <;>
              simp [OutMatch] <;> exact fun h => h.symm
          | next σ' =>
            intro hrun
            obtain ⟨N', hm⟩ := hwalk fuel _ ho (by intro h; cases h)
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps]
            revert hm
            cases FlowSem.exec N' g.body
              { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} } <;>
              simp [OutMatch]
            simpa [← hres] using hrun
      · cases hc
    · rw [except_throw_bind] at hc; exact absurd hc except_throw_ne_ok
  · rw [except_throw_bind] at hc; exact absurd hc except_throw_ne_ok

/-! ## Joins: the path a run takes -/

/-- The fresh id owned by a join `phi` or loop-head `lphi` node, if any. -/
@[simp] def Node.freshId? : Node → Option Nat
  | .phi j _ => some j
  | .lphi j _ _ => some j
  | _ => none

/-- Every `phi` and `lphi` of the graph belongs to a fresh id numbered below `n` (the walker
numbers joins and loop rounds with `fresh`). -/
def Fresh (S : Store) (n : Nat) : Prop :=
  ∀ (i : Nat) (nd : Node) (j : Nat), S.nodes[i]? = some nd → nd.freshId? = some j → j < n

/-- `E` with the run taking path `k` at join `j`. -/
def Env.setPick (E : Env) (j k : Nat) : Env :=
  { E with pick := fun j' => if j' = j then k else E.pick j' }

/-- `E` with the loop-head symbols of round `j` set to `f`. -/
def Env.setLval (E : Env) (j : Nat) (f : Nat → Nat → Nat) : Env :=
  { E with lval := fun j' k s => if j' = j then f k s else E.lval j' k s }

/-- Choosing the path of a join no phi of the graph belongs to changes no value. -/
theorem val_setPick (E : Env) (nodes : Array Node) (j k : Nat)
    (hf : ∀ (i : Nat) (ins : List Nat), nodes[i]? = some (.phi j ins) → False) :
    ∀ i, val (E.setPick j k) nodes i = val E nodes i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [val, val]
    cases hn : nodes[i]? with
    | none => rfl
    | some n =>
      cases n <;> simp only
      case sym k' b => rfl
      case bin op w a b =>
        split
        · next h => rw [ih _ h.1, ih _ h.2]
        · rfl
      case un k' fw tw a =>
        split
        · next h => rw [ih _ h]
        · rfl
      case sel c a b =>
        split
        · next h => rw [ih _ h.1, ih _ h.2.1, ih _ h.2.2]
        · rfl
      case phi j' ins =>
        have hj : j' ≠ j := fun he => hf i ins (by rw [hn, he])
        have hp : (E.setPick j k).pick j' = E.pick j' := by simp [Env.setPick, hj]
        rw [hp]
        split
        · split
          · next h => rw [ih _ h]
          · rfl
        · rfl
      case lphi j' k' s' => rfl

/-- Setting loop-head values of a fresh id no `lphi` of the graph belongs to changes no value. -/
theorem val_setLval (E : Env) (nodes : Array Node) (j : Nat) (f : Nat → Nat → Nat)
    (hf : ∀ (i k s : Nat), nodes[i]? = some (.lphi j k s) → False) :
    ∀ i, val (E.setLval j f) nodes i = val E nodes i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [val, val]
    cases hn : nodes[i]? with
    | none => rfl
    | some n =>
      cases n <;> simp only
      case sym k' b => rfl
      case bin op w a b =>
        split
        · next h => rw [ih _ h.1, ih _ h.2]
        · rfl
      case un k' fw tw a =>
        split
        · next h => rw [ih _ h]
        · rfl
      case sel c a b =>
        split
        · next h => rw [ih _ h.1, ih _ h.2.1, ih _ h.2.2]
        · rfl
      case phi j' ins =>
        have hp : (E.setLval j f).pick j' = E.pick j' := rfl
        rw [hp]
        split
        · split
          · next h => rw [ih _ h]
          · rfl
        · rfl
      case lphi j' k' s' =>
        have hj : j' ≠ j := fun he => hf i k' s' (by rw [hn, he])
        simp [Env.setLval, hj]

/-- The invariants hold under any environment giving every node the same value. -/
theorem Inv.congr {E E' : Env} {S : Store} (h : Inv E S)
    (he : ∀ i, val E' S.nodes i = val E S.nodes i) : Inv E' S where
  size := h.size
  ix := h.ix
  wf := h.wf
  srng i r hr := by rw [he]; exact h.srng i r hr
  un i k fw tw a hn := by rw [he]; exact h.un i k fw tw a hn
  binOk i op w a b hn := by rw [he, he]; exact h.binOk i op w a b hn

theorem PathOK.congr {E E' : Env} {S : Store} {s : Side} (h : PathOK E S s)
    (he : ∀ i, val E' S.nodes i = val E S.nodes i) : PathOK E' S s where
  rng t r ht := by rw [he]; exact h.rng t r ht
  truth t v ht := by rw [he]; exact h.truth t v ht
  rel a p hm := by rw [he, he]; exact h.rel a p hm

theorem SideRel.congr {E E' : Env} {S : Store} {s : Side} {σ : FlowSem.State} {strict : Bool}
    (h : SideRel E S s σ strict) (he : ∀ i, val E' S.nodes i = val E S.nodes i) :
    SideRel E' S s σ strict where
  vals x t hx := by rw [he]; exact h.vals x t hx
  unb := h.unb

theorem Fresh.setPick {S : Store} {n : Nat} (hf : Fresh S n) (E : Env) (k : Nat) :
    ∀ i, val (E.setPick n k) S.nodes i = val E S.nodes i :=
  val_setPick E S.nodes n k (fun i ins h => Nat.lt_irrefl _ (hf i (.phi n ins) n h rfl))

theorem Fresh.setLval {S : Store} {n : Nat} (hf : Fresh S n) (E : Env) (f : Nat → Nat → Nat) :
    ∀ i, val (E.setLval n f) S.nodes i = val E S.nodes i :=
  val_setLval E S.nodes n f (fun i k s h => Nat.lt_irrefl _ (hf i (.lphi n k s) n h rfl))

theorem Fresh.mono {S : Store} {n m : Nat} (hf : Fresh S n) (h : n ≤ m) : Fresh S m :=
  fun i nd j hi hfr => Nat.lt_of_lt_of_le (hf i nd j hi hfr) h

/-- Every `rngOfTy` holds `0`. -/
theorem rngOfTy_zero (t : Option VTy) : (rngOfTy t).Mem 0 := by
  cases t with
  | none => simp [rngOfTy, anyRng, Rng.Mem]
  | some ty =>
    cases ty with
    | bv w => simp [rngOfTy, Rng.full, Rng.Mem]
    | ptr | vec _ _ => simp [rngOfTy, anyRng, Rng.Mem]

/-- Every loop-head symbol value in `E` is well typed for the corresponding local (whenever that
local has a scalar or pointer type) and lies in its static type range. -/
def TyLval (tm0 tm1 : Std.HashMap LocalId VTy) (E : Env) : Prop :=
  ∀ j x,
    (FlowSem.TyVal (tm0.get? x) 0 → FlowSem.TyVal (tm0.get? x) (E.lval j x 0) ∧ FlowSem.TyVal (tm0.get? x) (E.lval j x 2)) ∧
    (FlowSem.TyVal (tm1.get? x) 0 → FlowSem.TyVal (tm1.get? x) (E.lval j x 1) ∧ FlowSem.TyVal (tm1.get? x) (E.lval j x 2)) ∧
    (rngOfTy (tm0.get? x)).Mem (E.lval j x 0) ∧
    (rngOfTy (tm1.get? x)).Mem (E.lval j x 1) ∧
    (rngOfTy (tm0.get? x)).Mem (E.lval j x 2)

theorem tyLval_default (tm0 tm1 : Std.HashMap LocalId VTy) (arg : Nat → Nat) :
    TyLval tm0 tm1 { arg } :=
  fun _ _ => ⟨fun h => ⟨h, h⟩, fun h => ⟨h, h⟩, rngOfTy_zero _, rngOfTy_zero _, rngOfTy_zero _⟩

theorem TyLval.of_lval {tm0 tm1 : Std.HashMap LocalId VTy} {E E' : Env}
    (h : TyLval tm0 tm1 E) (hl : E'.lval = E.lval) : TyLval tm0 tm1 E' := by
  intro j x; rw [hl]; exact h j x

theorem TyLval.setLval {tm0 tm1 : Std.HashMap LocalId VTy} {E : Env} (h : TyLval tm0 tm1 E)
    (j : Nat) (f : Nat → Nat → Nat)
    (hf : ∀ x,
      (FlowSem.TyVal (tm0.get? x) 0 → FlowSem.TyVal (tm0.get? x) (f x 0) ∧ FlowSem.TyVal (tm0.get? x) (f x 2)) ∧
      (FlowSem.TyVal (tm1.get? x) 0 → FlowSem.TyVal (tm1.get? x) (f x 1) ∧ FlowSem.TyVal (tm1.get? x) (f x 2)) ∧
      (rngOfTy (tm0.get? x)).Mem (f x 0) ∧
      (rngOfTy (tm1.get? x)).Mem (f x 1) ∧
      (rngOfTy (tm0.get? x)).Mem (f x 2)) :
    TyLval tm0 tm1 (E.setLval j f) := by
  intro j' x
  simp only [Env.setLval]
  by_cases hj : j' = j
  · subst hj; simp only [↓reduceIte]; exact hf x
  · simp only [hj, ↓reduceIte]; exact h j' x

/-! ## What the walker keeps without a run

On the arm of a branch the run does not take, the path's facts are false, so the walker's
terms say nothing about any run; what it must still keep is the graph's invariant, the
numbering of joins, and the types of the terms its locals hold. -/

/-- A step of the walker that kept the graph's invariant and the numbering of its joins. -/
structure Grown (E : Env) (st st' : St) : Prop where
  inv   : Inv E st'.store
  pre   : Prefix st.store.nodes st'.store.nodes
  fresh : Fresh st.store st.next → Fresh st'.store st'.next
  next  : st.next ≤ st'.next

theorem Grown.refl {E : Env} {st : St} (h : Inv E st.store) : Grown E st st :=
  ⟨h, Prefix.refl _, id, Nat.le_refl _⟩

theorem Grown.trans {E : Env} {st st1 st2 : St} (h1 : Grown E st st1) (h2 : Grown E st1 st2) :
    Grown E st st2 :=
  ⟨h2.inv, h1.pre.trans h2.pre, fun hf => h2.fresh (h1.fresh hf), Nat.le_trans h1.next h2.next⟩

/-- A step that leaves the graph alone. -/
theorem Grown.same {E : Env} {st st' : St} (h : Inv E st.store) (hs : st'.store = st.store)
    (hn : st'.next = st.next) : Grown E st st' :=
  ⟨by rw [hs]; exact h, by rw [hs]; exact Prefix.refl _, fun hf => by rw [hs, hn]; exact hf,
    by rw [hn]; exact Nat.le_refl _⟩

/-- `mk` of a node that carries no fresh id at or above `st.next`. -/
theorem mk_grown {E : Env} {n : Node} {r : Rng} {cfg : Cfg} {st st' : St} {i : Nat}
    (hinv : Inv E st.store) (hargs : ∀ a ∈ n.args, a < st.store.nodes.size)
    (hr : r.Mem (nodeVal E st.store.nodes n)) (hun : UnOk E st.store.nodes n)
    (hph : ∀ j, n.freshId? = some j → j < st.next)
    (h : Ok (mk n r) cfg st i st') :
    Grown E st st' ∧ st'.store.nodes[i]? = some n ∧ val E st'.store.nodes i = nodeVal E st.store.nodes n ∧
      st'.exits = st.exits := by
  obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec hinv hargs hr hun h
  refine ⟨⟨m1, m2, fun hf i' nd j hi hfr => ?_, by rw [m6]; exact Nat.le_refl _⟩, m3, m4, m5⟩
  rw [m6]
  rcases Nat.lt_or_ge i' st.store.nodes.size with hlt | hge
  · rw [m2.2 i' hlt] at hi; exact hf i' nd j hi hfr
  · -- the only new node is `n`
    unfold mk at h
    rw [ok_modifyGet] at h
    obtain ⟨hi', hst⟩ := h
    revert hi
    rcases st with ⟨⟨nodes, ix, srng⟩, exits, next, steps, trail, loads⟩
    simp only at hi' hst hge ⊢
    cases hj : ix.get? n with
    | some j' =>
      simp only [hj] at hst; subst hst
      intro hi; simp [Array.getElem?_eq_none hge] at hi
    | none =>
      simp only [hj] at hst; subst hst
      simp only
      intro hi
      rcases Nat.lt_or_ge i' (nodes.size + 1) with hlt' | hge'
      · have : i' = nodes.size := by omega
        subst this; rw [getElem?_push_size] at hi; cases hi; exact hph j hfr
      · simp [Array.getElem?_push, show i' ≠ nodes.size by omega] at hi
        simp [Array.getElem?_eq_none (show nodes.size ≤ i' by omega)] at hi

theorem mkImm_grown {E : Env} {cfg : Cfg} {st st' : St} {n i : Nat} (hinv : Inv E st.store)
    (h : Ok (mkImm n) cfg st i st') :
    Grown E st st' ∧ i < st'.store.nodes.size ∧ val E st'.store.nodes i = n := by
  obtain ⟨g, h1, h2, -⟩ := mk_grown (n := .imm n) (r := Rng.exact n) hinv (by simp [Node.args])
    (by simp [nodeVal, Rng.exact, Rng.Mem]) (by simp [UnOk]) (by simp) h
  exact ⟨g, g.inv.lt h1, h2⟩

theorem RO.srngOf (i : Nat) : RO (srngOf i) := by
  unfold Validate.srngOf; exact RO.bind (fun _ _ _ _ h => (ok_get.mp h).2) (fun _ => RO.pure _)

theorem RO.rangeOf (s : Side) (t : Nat) : RO (rangeOf s t) := by
  unfold Validate.rangeOf; split
  · exact RO.pure _
  · exact RO.srngOf t

theorem RO.immOf (i : Nat) : RO (immOf? i) := by
  unfold immOf?; refine RO.bind (RO.node i) (fun nd => ?_); split <;> exact RO.pure _

theorem binRng_cmp_hi (op : BinOp) (w : W) (a b : Rng) (h : op.isComparison = true) :
    (binRng op w a b).hi ≤ 1 := by
  cases op <;> simp [BinOp.isComparison] at h <;> simp only [binRng] <;>
    first | exact truthRng_hi _ _ | exact Nat.le_refl _

/-- What a term of a `w`-bit operation is without a run: a value of the width (0 or 1 for a
comparison). -/
def BinRes (op : BinOp) (w : W) (v : Nat) : Prop := v < w.modulus ∧ (op.isComparison → v ≤ 1)

theorem binNode_ip {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {op : BinOp} {w : W}
    {a b t : Nat} {r : Rng} (hinv : Inv E st.store)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv : val E st.store.nodes b < w.modulus)
    (h : Ok (binNode s op w a b) cfg st (t, r) st') :
    Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes op w (val E st'.store.nodes t) := by
  have hm := modulus_pos w
  have small : ∀ v : Nat, v ≤ 1 → BinRes op w v := fun v hv =>
    ⟨Nat.lt_of_le_of_lt hv (Nat.lt_of_lt_of_le (by decide) (two_le_modulus w)), fun _ => hv⟩
  unfold binNode at h
  ok_step h as ra st1 h1
  rw [RO.rangeOf s a cfg st ra st1 h1] at h
  ok_step h as rb st2 h2
  rw [RO.rangeOf s b cfg st rb st2 h2] at h
  split at h
  · next hc =>
    ok_step h as i st3 h3
    rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [hst]
    obtain ⟨g, hl, hv⟩ := mkImm_grown hinv h3
    have hle := binRng_hi_le op w ra rb
    simp only [beq_iff_eq] at hc
    refine ⟨g, hl, ?_⟩
    rw [hv]
    refine ⟨by rw [hc, lt_modulus_iff]; exact hle, fun hcmp => ?_⟩
    rw [hc]; exact binRng_cmp_hi op w ra rb hcmp
  · ok_step h as sa st3 h3
    obtain ⟨hs3, hsa⟩ := srngOf_spec hinv ha h3
    rw [hs3] at h
    ok_step h as sb st4 h4
    obtain ⟨hs4, hsb⟩ := srngOf_spec hinv hb h4
    rw [hs4] at h
    ok_step h as t' st5 h5
    obtain ⟨g, m3, m4, -⟩ := mk_grown (n := .bin op w a b) hinv
      (by simp [Node.args, ha, hb]) (by simpa [nodeVal] using binRng_sound op w sa sb _ _ hsa hsb hav hbv)
      ⟨hav, hbv⟩ (by simp) h5
    have hres : BinRes op w (val E st5.store.nodes t') := by
      rw [m4]; exact ⟨binNat_lt op w _ _ hav hbv, fun hc => cmp_le_one op w _ _ hc⟩
    have made : Grown E st st5 ∧ t' < st5.store.nodes.size := ⟨g, g.inv.lt m3⟩
    have const : ∀ (v : Bool) (i : Nat) st6, Ok (mkImm (if v then 1 else 0)) cfg st5 i st6 →
        Grown E st st6 ∧ i < st6.store.nodes.size ∧ BinRes op w (val E st6.store.nodes i) := by
      intro v i st6 h6
      obtain ⟨g6, l6, v6⟩ := mkImm_grown g.inv h6
      exact ⟨g.trans g6, l6, by rw [v6]; exact small _ (by cases v <;> simp)⟩
    split at h
    · split at h
      · ok_step h as i st6 h6
        rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        rw [hst]; exact const _ _ _ h6
      · split at h
        · ok_step h as i st6 h6
          rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          rw [hst]; exact const _ _ _ h6
        · rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          rw [hst]; exact ⟨made.1, made.2, hres⟩
    · rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]; exact ⟨made.1, made.2, hres⟩

theorem binMul_ip {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {op : BinOp} {w : W}
    {a b t : Nat} {r : Rng} (hinv : Inv E st.store)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv : val E st.store.nodes b < w.modulus)
    (h : Ok (binMul s op w a b) cfg st (t, r) st') :
    Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes op w (val E st'.store.nodes t) := by
  unfold binMul at h
  split at h
  · next hop =>
    have hop := binOp_eq_of_beq hop
    subst hop
    ok_step h as nd st1 h1
    obtain ⟨hs1, hnd⟩ := node_spec h1
    rw [hs1] at h
    split at h
    · next _ tw c =>
      have hna : st.store.nodes[a]? = some (Node.un 1 .w1 tw c) := by
        rw [getElem!_some ha, ← hnd]
      have hca : c < a := hinv.wf a _ hna c (by simp [Node.args])
      ok_step h as z st2 h2
      obtain ⟨g2, z3, z4⟩ := mkImm_grown hinv h2
      have hb2 : b < st2.store.nodes.size := Nat.lt_of_lt_of_le hb g2.pre.1
      have hc2 : c < st2.store.nodes.size := Nat.lt_of_lt_of_le (Nat.lt_trans hca ha) g2.pre.1
      ok_step h as sb st3 h3
      obtain ⟨hs3, hsb⟩ := srngOf_spec g2.inv hb2 h3
      rw [hs3] at h
      ok_step h as t' st4 h4
      obtain ⟨g4, m3, m4, -⟩ := mk_grown (n := .sel c b z) g2.inv
        (by simp [Node.args]; exact ⟨hc2, hb2, z3⟩)
        (by
          simp only [nodeVal]
          apply hull_sound
          by_cases hc0 : val E st2.store.nodes c ≠ 0
          · left; simp only [hc0, ne_eq, not_false_eq_true, ↓reduceIte]; exact hsb
          · right; simp only [hc0, ↓reduceIte, Rng.mem_exact_iff]; exact z4)
        (by simp [UnOk]) (by simp) h4
      ok_step h as rb st5 h5
      rw [RO.rangeOf s b cfg st4 rb st5 h5] at h
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]
      refine ⟨g2.trans g4, g4.inv.lt m3, ?_, fun hc => absurd hc (by decide)⟩
      rw [m4]; simp only [nodeVal]
      split
      · rw [val_prefix E g2.pre b hb]; exact hbv
      · rw [z4]; exact modulus_pos w
    · exact binNode_ip hinv ha hb hav hbv h
  · exact binNode_ip hinv ha hb hav hbv h

/-- What the recursion of `binAdd` must do without a run. -/
def AddIP (E : Env) (cfg : Cfg) (rec : Side → BinOp → W → Nat → Nat → M (Nat × Rng)) : Prop :=
  ∀ {st st' : St} {s : Side} {w : W} {a b t : Nat} {r : Rng}, Inv E st.store →
    a < st.store.nodes.size → b < st.store.nodes.size →
    val E st.store.nodes a < w.modulus → val E st.store.nodes b < w.modulus →
    Ok (rec s .add w a b) cfg st (t, r) st' →
    Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes .add w (val E st'.store.nodes t)

theorem binAdd_ip {E : Env} {cfg : Cfg} {rec : Side → BinOp → W → Nat → Nat → M (Nat × Rng)}
    (hrec : AddIP E cfg rec) {st st' : St} {s : Side} {w : W} {a b t : Nat} {ib : Option Nat}
    {r : Rng} (hinv : Inv E st.store)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv' : val E st.store.nodes b < w.modulus)
    (hib : ∀ n, ib = some n → st.store.nodes[b]? = some (Node.imm n) ∧ val E st.store.nodes b = n)
    (h : Ok (binAdd rec s w a b ib) cfg st (t, r) st') :
    Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes .add w (val E st'.store.nodes t) := by
  have fallback : Ok (binMul s .add w a b) cfg st (t, r) st' →
      Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes .add w (val E st'.store.nodes t) :=
    binMul_ip hinv ha hb hav hbv'
  unfold binAdd at h
  ok_step h as ra st1 h1
  rw [RO.rangeOf s a cfg st ra st1 h1] at h
  split at h
  · ok_step h as ra' st2 h2
    rw [RO.rangeOf s a cfg st ra' st2 h2] at h
    rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [hst]
    exact ⟨Grown.refl hinv, ha, hav, fun hc => absurd hc (by decide)⟩
  · split at h
    · next c₂ _ =>
      ok_step h as nd st2 h2
      obtain ⟨hs2, hnd⟩ := node_spec h2
      rw [hs2] at h
      split at h
      · next _ w' x c₁ =>
        have hna : st.store.nodes[a]? = some (Node.bin .add w' x c₁) := by
          rw [getElem!_some ha, ← hnd]
        have hxa : x < a := hinv.wf a _ hna x (by simp [Node.args])
        split at h
        · next hw =>
          have hw := w_eq_of_beq hw; subst hw
          ok_step h as oc st3 h3
          rw [RO.immOf _ cfg st oc st3 h3] at h
          split at h
          · ok_step h as k st4 h4
            obtain ⟨g4, k3, k4⟩ := mkImm_grown hinv h4
            have hxv := (hinv.binOk a _ _ x c₁ hna).1
            obtain ⟨r1, r2, r3⟩ := hrec g4.inv (Nat.lt_of_lt_of_le (Nat.lt_trans hxa ha) g4.pre.1) k3
              (by rw [val_prefix E g4.pre x (Nat.lt_trans hxa ha)]; exact hxv)
              (by rw [k4]; exact Nat.mod_lt _ (modulus_pos _)) h
            exact ⟨g4.trans r1, r2, r3⟩
          · exact fallback h
        · exact fallback h
      · exact fallback h
    · ok_step h as nd st2 h2
      obtain ⟨hs2, hnd⟩ := node_spec h2
      rw [hs2] at h
      split at h
      · next _ w' x c =>
        have hna : st.store.nodes[a]? = some (Node.bin .add w' x c) := by
          rw [getElem!_some ha, ← hnd]
        have hxa : x < a := hinv.wf a _ hna x (by simp [Node.args])
        have hca : c < a := hinv.wf a _ hna c (by simp [Node.args])
        ok_step h as oc st3 h3
        rw [RO.immOf _ cfg st oc st3 h3] at h
        split at h
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          have hw := w_eq_of_beq hc.1; subst hw
          ok_step h as p st4 h4
          obtain ⟨xb, rb⟩ := p
          have hbo := hinv.binOk a _ _ x c hna
          obtain ⟨p1, p2, p3⟩ := hrec hinv (Nat.lt_trans hxa ha) hb hbo.1 hbv' h4
          simp only at h
          obtain ⟨q1, q2, q3⟩ := hrec p1.inv p2 (Nat.lt_of_lt_of_le (Nat.lt_trans hca ha) p1.pre.1)
            p3.1 (by rw [val_prefix E p1.pre c (Nat.lt_trans hca ha)]; exact hbo.2) h
          exact ⟨p1.trans q1, q2, q3⟩
        · exact fallback h
      · exact fallback h

theorem binTF_ip {E : Env} {cfg : Cfg} : ∀ (fuel : Nat) {st st' : St} {s : Side} {op : BinOp}
    {w : W} {a b t : Nat} {r : Rng}, Inv E st.store →
    a < st.store.nodes.size → b < st.store.nodes.size →
    val E st.store.nodes a < w.modulus → val E st.store.nodes b < w.modulus →
    Ok (binTF fuel s op w a b) cfg st (t, r) st' →
    Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes op w (val E st'.store.nodes t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' s op w a b t r hinv ha hb hav hbv h
    rw [binTF.eq_1] at h
    exact binNode_ip hinv ha hb hav hbv h
  | succ fuel ih =>
    intro st st' s op w a b t r hinv ha hb hav hbv h
    rw [binTF.eq_2] at h
    ok_step h as ia st1 h1
    obtain ⟨hs1, hia⟩ := immOf_spec hinv ha h1
    rw [hs1] at h
    ok_step h as ib st2 h2
    obtain ⟨hs2, hib⟩ := immOf_spec hinv hb h2
    rw [hs2] at h
    have konst : ∀ (v : Nat) (i : Nat) st3, v = binNat op w (val E st.store.nodes a) (val E st.store.nodes b) →
        Ok (mkImm v) cfg st i st3 →
        Grown E st st3 ∧ i < st3.store.nodes.size ∧ BinRes op w (val E st3.store.nodes i) := by
      intro v i st3 hv h3
      obtain ⟨g, l, e⟩ := mkImm_grown hinv h3
      exact ⟨g, l, by rw [e, hv]; exact ⟨binNat_lt op w _ _ hav hbv, fun hc => cmp_le_one op w _ _ hc⟩⟩
    have rest : Ok (if ((op == .add || op == .mul || op == .and || op == .or || op == .xor ||
          op == .eq || op == .ne) && ia.isSome) = true then binTF fuel s op w b a
        else if (op == .add) = true then binAdd (binTF fuel) s w a b ib else binMul s op w a b)
        cfg st (t, r) st' →
        Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes op w (val E st'.store.nodes t) := by
      intro hr
      split at hr
      · exact ih hinv hb ha hbv hav hr
      · split at hr
        · next hop =>
          have hop := binOp_eq_of_beq hop; subst hop
          exact binAdd_ip (fun hinv ha hb hav hbv h => ih hinv ha hb hav hbv h)
            hinv ha hb hav hbv hib hr
        · exact binMul_ip hinv ha hb hav hbv hr
    split at h
    · next x y heq =>
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨-, hx⟩ := hia x rfl
      obtain ⟨-, hy⟩ := hib y rfl
      ok_step h as i st3 h3
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]
      exact konst _ _ _ (by rw [hx, hy]) h3
    · split at h
      · next hab =>
        have hab : a = b := by simpa using hab
        subst hab
        split at h
        · next v hv =>
          ok_step h as i st3 h3
          rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          rw [hst]
          exact konst _ _ _ (selfOp_sound op w _ v hv).symm h3
        · exact rest h
      · exact rest h

theorem binT_ip {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {op : BinOp} {w : W}
    {a b t : Nat} {r : Rng} (hinv : Inv E st.store)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv : val E st.store.nodes b < w.modulus)
    (h : Ok (binT s op w a b) cfg st (t, r) st') :
    Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes op w (val E st'.store.nodes t) :=
  binTF_ip termFuel hinv ha hb hav hbv h

theorem unT_ip {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {k : Nat} {fw tw : W}
    {a t : Nat} {r : Rng} (hinv : Inv E st.store)
    (ha : a < st.store.nodes.size) (hav : val E st.store.nodes a < fw.modulus)
    (hz : k = 1 → fw.bits ≤ tw.bits)
    (h : Ok (unT s k fw tw a) cfg st (t, r) st') :
    Grown E st st' ∧ t < st'.store.nodes.size ∧ val E st'.store.nodes t < tw.modulus := by
  unfold unT at h
  ok_step h as oa st1 h1
  obtain ⟨hs1, hoa⟩ := immOf_spec hinv ha h1
  rw [hs1] at h
  split at h
  · next n =>
    obtain ⟨-, hn⟩ := hoa n rfl
    ok_step h as i st2 h2
    rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [hst]
    obtain ⟨g, l, e⟩ := mkImm_grown hinv h2
    refine ⟨g, l, ?_⟩
    rw [e]
    by_cases hk : k = 1
    · subst hk; simp only; rw [← hn]; exact Nat.lt_of_lt_of_le hav (modulus_le (hz rfl))
    · have := unNat_lt k fw tw n hk
      rcases k with _ | _ | _ | k <;> simpa [FlowSem.unNat, FlowSem.truncNat, truncNat] using this
  · ok_step h as ra st2 h2
    rw [RO.rangeOf s a cfg st ra st2 h2] at h
    have hun : UnOk E st.store.nodes (Node.un k fw tw a) := hav
    split at h
    · next hpin =>
      ok_step h as i st3 h3
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]
      obtain ⟨g, l, e⟩ := mkImm_grown hinv h3
      refine ⟨g, l, ?_⟩
      rw [e]
      by_cases hk : k = 1
      · subst hk
        simp only [Bool.and_eq_true, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at hpin
        exact hpin.2
      · have := unNat_lt k fw tw ra.lo hk
        rcases k with _ | _ | _ | k <;> simpa [FlowSem.unNat, FlowSem.truncNat, truncNat] using this
    · split at h
      · ok_step h as sr st3 h3
        obtain ⟨hs3, hsr⟩ := srngOf_spec hinv ha h3
        rw [hs3] at h
        ok_step h as t' st4 h4
        obtain ⟨g, m3, m4, -⟩ := mk_grown (n := .un 1 fw tw a) hinv
          (by simp [Node.args, ha]) (by simpa [nodeVal, FlowSem.unNat] using hsr) hav (by simp) h4
        rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        rw [hst]; exact ⟨g, g.inv.lt m3, by
          rw [m4]; exact Nat.lt_of_lt_of_le hav (modulus_le (hz rfl))⟩
      · ok_step h as sr st3 h3
        obtain ⟨hs3, hsr⟩ := srngOf_spec hinv ha h3
        rw [hs3] at h
        ok_step h as t' st4 h4
        have htm := trunc_mem tw hsr
        obtain ⟨g, m3, m4, -⟩ := mk_grown (n := .un 2 fw tw a) hinv
          (by simp [Node.args, ha]) (by simpa [nodeVal, FlowSem.unNat, FlowSem.truncNat] using htm)
          hav (by simp) h4
        rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        rw [hst]; exact ⟨g, g.inv.lt m3, by rw [m4]; exact unNat_lt 2 fw tw _ (by decide)⟩
      · next hk1 hk2 =>
        ok_step h as t' st3 h3
        have hlt := unNat_lt k fw tw (val E st.store.nodes a) hk1
        obtain ⟨g, m3, m4, -⟩ := mk_grown (n := .un k fw tw a) hinv
          (by simp [Node.args, ha]) (by simp only [nodeVal]; exact full_mem hlt) hun (by simp) h3
        rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        rw [hst]; exact ⟨g, g.inv.lt m3, by rw [m4]; exact hlt⟩

/-- The types of a side without a run: each local it binds holds a term whose value is of the
local's type. (On a path the run takes this follows from `SideRel` and `TyEnv`.) -/
def TySide (E : Env) (tm : Std.HashMap LocalId VTy) (S : Store) (s : Side) : Prop :=
  ∀ (x t : Nat), s.vals[x]? = some t → t < S.nodes.size ∧ FlowSem.TyVal (tm.get? x) (val E S.nodes t)

theorem TySide.prefix {E : Env} {tm : Std.HashMap LocalId VTy} {S S' : Store} {s : Side}
    (h : TySide E tm S s) (hp : Prefix S.nodes S'.nodes) : TySide E tm S' s := fun x t hx => by
  obtain ⟨h1, h2⟩ := h x t hx
  exact ⟨Nat.lt_of_lt_of_le h1 hp.1, by rw [val_prefix E hp t h1]; exact h2⟩

theorem TySide.bind {E : Env} {tm : Std.HashMap LocalId VTy} {S : Store} {s : Side}
    (h : TySide E tm S s) (d t : Nat) (ht : t < S.nodes.size)
    (hd : FlowSem.TyVal (tm.get? d) (val E S.nodes t)) : TySide E tm S (Validate.bind s d t) := by
  intro x t' hx
  simp only [Validate.bind, treeMap_getElem?_insert] at hx
  by_cases hdx : d = x
  · subst hdx; simp at hx; subst hx; exact ⟨ht, hd⟩
  · simp only [hdx, ↓reduceIte] at hx; exact h x t' hx

theorem TySide.of_rel {E : Env} {tm : Std.HashMap LocalId VTy} {S : Store} {s : Side}
    {σ : FlowSem.State} {strict : Bool} (hr : SideRel E S s σ strict) (ht : TyEnv tm σ) :
    TySide E tm S s := fun x t hx => by
  obtain ⟨h1, h2⟩ := hr.vals x t hx
  exact ⟨h1, ht x _ h2⟩

/-- An operand read without a run: a term of the operand's type. -/
theorem use_ip {E : Env} {cfg : Cfg} {st st' : St} {side : Nat} {s : Side}
    {tm : Std.HashMap LocalId VTy} {o : Operand} {ty : VTy} {t : Nat} (hinv : Inv E st.store)
    (hs : TySide E tm st.store s) (ho : FlowSem.OpTy tm o ty) (h : Ok (use side s o) cfg st t st') :
    Grown E st st' ∧ t < st'.store.nodes.size ∧ FlowSem.TyVal (some ty) (val E st'.store.nodes t) := by
  unfold use at h
  simp only at h
  cases o with
  | imm w n =>
    simp only [opnd] at h
    obtain ⟨g, l, e⟩ := mkImm_grown hinv h
    obtain ⟨rfl, hn⟩ := ho
    exact ⟨g, l, by rw [e]; exact hn⟩
  | «local» x =>
    simp only at h
    split at h
    · next hc =>
      simp only [opnd] at h
      rw [Std.TreeMap.contains_eq_isSome_getElem?] at hc
      cases ht' : s.vals.get? x with
      | some t' =>
        rw [ht'] at h; simp only at h
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        rw [Std.TreeMap.get?_eq_getElem?] at ht'
        obtain ⟨h1, h2⟩ := hs x _ ht'
        simp only [FlowSem.OpTy] at ho
        rw [ho] at h2
        exact ⟨Grown.refl hinv, h1, h2⟩
      | none =>
        rw [Std.TreeMap.get?_eq_getElem?] at ht'
        rw [ht'] at hc; cases hc
    · exact absurd h not_ok_throw_bind

theorem RO.decideCond (s : Side) (c : Nat) : RO (decideCond s c) := by
  unfold Validate.decideCond
  refine RO.bind (RO.node c) (fun nd => ?_)
  split
  · exact RO.pure _
  · split
    · exact RO.pure _
    · refine RO.bind (RO.rangeOf s c) (fun r => ?_)
      split
      · exact RO.pure _
      · split
        · exact RO.pure _
        · split <;> exact RO.pure _

theorem noteRng_ro {cfg : Cfg} {st st' : St} {s s' : Side} {t : Nat} {r : Rng}
    (h : Ok (noteRng s t r) cfg st s' st') :
    st' = st ∧ s'.vals = s.vals ∧ s'.regs = s.regs ∧ s'.world = s.world := by
  unfold noteRng at h
  ok_step h as old st1 h1
  rw [RO.rangeOf s t cfg st old st1 h1] at h
  split at h <;> (rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem bindR_ro {cfg : Cfg} {st st' : St} {s s' : Side} {d t : Nat} {r : Rng}
    (h : Ok (bindR s d t r) cfg st s' st') :
    st' = st ∧ s'.vals = (Validate.bind s d t).vals ∧ s'.regs = s.regs ∧ s'.world = s.world := by
  unfold bindR at h; exact noteRng_ro h

/-- After an instruction: the graph grew with its invariant, the side's locals are typed. -/
theorem stepped_ip {E : Env} {tm : Std.HashMap LocalId VTy} {cfg : Cfg} {st st1 st2 : St}
    {s s' : Side} {d t : Nat} {r : Rng} (hs : TySide E tm st.store s) (hg : Grown E st st1)
    (ht : t < st1.store.nodes.size) (hd : FlowSem.TyVal (tm.get? d) (val E st1.store.nodes t))
    (h : Ok (bindR s d t r) cfg st1 s' st2) :
    Grown E st st2 ∧ TySide E tm st2.store s' ∧ s'.regs = s.regs := by
  obtain ⟨hst, hv, hr, -⟩ := bindR_ro h
  subst hst
  refine ⟨hg, fun x t' hx => ?_, hr⟩
  rw [hv] at hx
  exact (hs.prefix hg.pre).bind d t ht hd x t' hx

theorem exec1_ip {E : Env} {cfg : Cfg} {st st' : St} {side : Nat} {s s' : Side}
    {tm : Std.HashMap LocalId VTy} {results : List VTy} {i : Inst}
    (hsc : ScalarInst i) (hinv : Inv E st.store) (hs : TySide E tm st.store s)
    (hit : FlowSem.InstTy tm results i) (h : Ok (exec1 side i s) cfg st s' st') :
    Grown E st st' ∧ TySide E tm st'.store s' ∧ s'.regs = s.regs := by
  unfold exec1 at h
  cases i with
  | bin d op w a b =>
    obtain ⟨hta, htb, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨g1, l1, v1⟩ := use_ip hinv hs hta h1
    ok_step h as tb st2 h2
    obtain ⟨g2, l2, v2⟩ := use_ip g1.inv (hs.prefix g1.pre) htb h2
    ok_step h as p st3 h3
    obtain ⟨t, r⟩ := p
    have hl1 := Nat.lt_of_lt_of_le l1 g2.pre.1
    obtain ⟨g3, l3, v3⟩ := binT_ip g2.inv hl1 l2
      (by rw [val_prefix E g2.pre ta l1]; exact v1) v2 h3
    simp only at h
    ok_step h as s1 st4 h4
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine stepped_ip hs ((g1.trans g2).trans g3) l3 ?_ h4
    split at htd
    · next hc =>
      obtain ⟨v', hv'⟩ := htd
      rw [hv']
      exact Nat.lt_of_le_of_lt (v3.2 hc) (Nat.lt_of_lt_of_le (by decide) (two_le_modulus v'))
    · rw [htd]; exact v3.1
  | not d w a =>
    obtain ⟨hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨g1, l1, v1⟩ := use_ip hinv hs hta h1
    ok_step h as p st2 h2
    obtain ⟨t, r⟩ := p
    obtain ⟨g2, l2, v2⟩ := unT_ip g1.inv l1 v1 (by simp) h2
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine stepped_ip hs (g1.trans g2) l2 ?_ h3
    rw [htd]; exact v2
  | zext d f t a =>
    obtain ⟨hta, htd, hle⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨g1, l1, v1⟩ := use_ip hinv hs hta h1
    ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    obtain ⟨g2, l2, v2⟩ := unT_ip g1.inv l1 v1 (fun _ => hle) h2
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine stepped_ip hs (g1.trans g2) l2 ?_ h3
    rw [htd]; exact v2
  | trunc d f t a =>
    obtain ⟨hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨g1, l1, v1⟩ := use_ip hinv hs hta h1
    ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    obtain ⟨g2, l2, v2⟩ := unT_ip g1.inv l1 v1 (by simp) h2
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine stepped_ip hs (g1.trans g2) l2 ?_ h3
    rw [htd]; exact v2
  | sext d f t a =>
    obtain ⟨hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨g1, l1, v1⟩ := use_ip hinv hs hta h1
    ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    obtain ⟨g2, l2, v2⟩ := unT_ip g1.inv l1 v1 (by simp) h2
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine stepped_ip hs (g1.trans g2) l2 ?_ h3
    rw [htd]; exact v2
  | mov d a =>
    obtain ⟨ty, hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨g1, l1, v1⟩ := use_ip hinv hs hta h1
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨g1, (hs.prefix g1.pre).bind d ta l1 (by rw [htd]; exact v1), rfl⟩
  | select d ty c a b =>
    obtain ⟨⟨vw, htc⟩, hta, htb, htd⟩ := hit
    simp only at h
    ok_step h as tc st1 h1
    obtain ⟨g1, l1, -⟩ := use_ip hinv hs htc h1
    ok_step h as ta st2 h2
    obtain ⟨g2, l2, v2⟩ := use_ip g1.inv (hs.prefix g1.pre) hta h2
    ok_step h as tb st3 h3
    obtain ⟨g3, l3, v3⟩ := use_ip g2.inv ((hs.prefix g1.pre).prefix g2.pre) htb h3
    have g := (g1.trans g2).trans g3
    have lc : tc < st3.store.nodes.size := Nat.lt_of_lt_of_le l1 (g2.pre.trans g3.pre).1
    have la : ta < st3.store.nodes.size := Nat.lt_of_lt_of_le l2 g3.pre.1
    have va : FlowSem.TyVal (some ty) (val E st3.store.nodes ta) := by
      rw [val_prefix E g3.pre ta l2]; exact v2
    have hs3 : TySide E tm st3.store s := hs.prefix g.pre
    have vb : FlowSem.TyVal (some ty) (val E st3.store.nodes tb) := v3
    ok_step h as dc st4 h4
    rw [RO.decideCond s tc cfg st3 dc st4 h4] at h
    split at h
    · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨g, hs3.bind d ta la (by rw [htd]; exact va), rfl⟩
    · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨g, hs3.bind d tb l3 (by rw [htd]; exact vb), rfl⟩
    · ok_step h as u st5 h5
      rw [RO.noEscape s [ta, tb] "a select" cfg st3 u st5 h5] at h
      split at h
      · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨g, hs3.bind d ta la (by rw [htd]; exact va), rfl⟩
      · ok_step h as ra st6 h6
        rw [RO.rangeOf s ta cfg st3 ra st6 h6] at h
        ok_step h as rb st7 h7
        rw [RO.rangeOf s tb cfg st3 rb st7 h7] at h
        ok_step h as sa st8 h8
        obtain ⟨hs8, hsa⟩ := srngOf_spec g.inv la h8
        rw [hs8] at h
        ok_step h as sb st9 h9
        obtain ⟨hs9, hsb⟩ := srngOf_spec g.inv l3 h9
        rw [hs9] at h
        ok_step h as t' st10 h10
        obtain ⟨g10, m3, m4, -⟩ := mk_grown (n := .sel tc ta tb) g.inv
          (by simp [Node.args]; exact ⟨lc, la, l3⟩)
          (by simp only [nodeVal]; apply hull_sound; split
              · left; exact hsa
              · right; exact hsb)
          (by simp [UnOk]) (by simp) h10
        ok_step h as s1 st11 h11
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        refine stepped_ip hs (g.trans g10) (g10.inv.lt m3) ?_ h11
        rw [htd, m4]; simp only [nodeVal]; split
        · exact va
        · exact vb
  | _ => exact absurd hsc (by simp [ScalarInst])

/-! ## Branch conditions as path facts -/

theorem PathOK.addRel {E : Env} {S : Store} {s : Side} (h : PathOK E S s) {r : Rel} {x y : Nat}
    (hx : x < S.nodes.size) (hy : y < S.nodes.size) (hr : relSem r (val E S.nodes x) (val E S.nodes y)) :
    PathOK E S (addRel s r x y) where
  rng := h.rng
  truth := h.truth
  rel a p hm := by
    simp only [facts, Validate.addRel, Std.TreeMap.get?_eq_getElem?, treeMap_getElem?_insert] at hm
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, Option.getD_some, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨hx, hy, hr⟩
      · exact h.rel x p (by simpa [facts] using hm)
    · simp only [hxa, ↓reduceIte] at hm; exact h.rel a p (by simpa [facts] using hm)

theorem refineRng_noncmp (op : BinOp) (n : Nat) (truth : Bool) (r : Rng)
    (h : op.isComparison = false) : refineRng op n truth r = r := by
  cases op <;> simp [BinOp.isComparison] at h <;> cases truth <;> rfl

/-- What `assumeCond` keeps: the side's locals, buffers and memory; and, when the condition
has the truth assumed (the path the run takes), the path's facts. -/
theorem assumeCond_spec {E : Env} {cfg : Cfg} {st st' : St} {s s' : Side} {c : Nat} {truth : Bool}
    (hinv : Inv E st.store) (hc : c < st.store.nodes.size)
    (h : Ok (assumeCond s c truth) cfg st s' st') :
    st' = st ∧ s'.vals = s.vals ∧ s'.regs = s.regs ∧ s'.world = s.world ∧
      (PathOK E st.store s → (val E st.store.nodes c != 0) = truth →
        val E st.store.nodes c ≤ 2 ^ 128 → PathOK E st.store s') := by
  unfold assumeCond at h
  simp only at h
  ok_step h as s1 st1 h1
  obtain ⟨hs1, hv1, hr1, hw1⟩ := noteRng_ro h1
  rw [hs1] at h
  -- the facts after the first note
  have hp1 : PathOK E st.store { s with truth := s.truth.insert c truth } →
      (val E st.store.nodes c != 0) = truth → val E st.store.nodes c ≤ 2 ^ 128 →
      PathOK E st.store s1 := fun hp htv hle =>
    (noteRng_spec hinv hp hc (by
      cases truth
      · simp only [Bool.false_eq_true, ↓reduceIte, Rng.Mem]
        simp only [bne_eq_false_iff_eq] at htv; omega
      · simp only [↓reduceIte, Rng.Mem]
        simp only [bne_iff_ne, ne_eq] at htv; omega) h1).2.2.2.2
  have hp0 : PathOK E st.store s → (val E st.store.nodes c != 0) = truth →
      PathOK E st.store { s with truth := s.truth.insert c truth } := fun hp htv =>
    ⟨hp.rng, fun t v ht => by
      simp only [treeMap_getElem?_insert] at ht
      split at ht
      · next he => subst he; cases ht; exact ⟨hc, htv⟩
      · exact hp.truth t v ht, hp.rel⟩
  ok_step h as nd st2 h2
  obtain ⟨hs2, hnd⟩ := node_spec h2
  rw [hs2] at h
  have hnc : st.store.nodes[c]? = some nd := by rw [getElem!_some hc, hnd]
  split at h
  · next op w a b =>
    have ha : a < st.store.nodes.size := Nat.lt_trans (hinv.wf c _ hnc a (by simp [Node.args])) hc
    have hb : b < st.store.nodes.size := Nat.lt_trans (hinv.wf c _ hnc b (by simp [Node.args])) hc
    have hcv : val E st.store.nodes c = binNat op w (val E st.store.nodes a) (val E st.store.nodes b) := by
      rw [hinv.val_eq hnc]; rfl
    -- the comparison's truth, when it is one
    have hcmp : (val E st.store.nodes c != 0) = truth → op.isComparison = true →
        binNat op w (val E st.store.nodes a) (val E st.store.nodes b) = truth.toNat := by
      intro htv hc'
      have hle := cmp_le_one op w (val E st.store.nodes a) (val E st.store.nodes b) hc'
      rw [← hcv] at hle ⊢
      cases truth <;> simp at htv ⊢ <;> omega
    split at h
    · next r flip hcr =>
      have hc' : op.isComparison = true := by
        cases op <;> cases truth <;> simp [cmpRel] at hcr <;> rfl
      have hrel : PathOK E st.store s → (val E st.store.nodes c != 0) = truth →
          if flip then relSem r (val E st.store.nodes b) (val E st.store.nodes a)
          else relSem r (val E st.store.nodes a) (val E st.store.nodes b) := by
        intro _ htv
        have hle := cmp_le_one op w (val E st.store.nodes a) (val E st.store.nodes b) hc'
        apply cmpRel_sound op w _ _ truth r flip hcr
        rw [← hcv] at hle ⊢
        cases truth <;> simp at htv ⊢ <;> omega
      let s2 := if flip = true then addRel s1 r b a else addRel s1 r a b
      have p2 : PathOK E st.store s → (val E st.store.nodes c != 0) = truth →
          val E st.store.nodes c ≤ 2 ^ 128 → PathOK E st.store s2 := by
        intro hp htv hle
        have q := hp1 (hp0 hp htv) htv hle
        have hr := hrel hp htv
        cases flip <;> simp only [s2, Bool.false_eq_true, ↓reduceIte] at hr ⊢
        · exact q.addRel ha hb hr
        · exact q.addRel hb ha hr
      have f2 : s2.vals = s.vals ∧ s2.regs = s.regs ∧ s2.world = s.world := by
        cases flip <;> simp only [s2, Bool.false_eq_true, ↓reduceIte, Validate.addRel] <;>
          exact ⟨hv1, hr1, hw1⟩
      split at h
      · next hre =>
        let s3 := if flip = true then addRel s2 r a b else addRel s2 r b a
        have p3 : PathOK E st.store s → (val E st.store.nodes c != 0) = truth →
            val E st.store.nodes c ≤ 2 ^ 128 → PathOK E st.store s3 := by
          intro hp htv hle
          have q := p2 hp htv hle
          have hr := hrel hp htv
          have hsym : r = .eq ∨ r = .ne := by
            cases r <;> first | (left; rfl) | (right; rfl) | exact absurd hre (by decide)
          cases flip <;> simp only [s3, Bool.false_eq_true, ↓reduceIte] at hr ⊢
          · exact q.addRel hb ha (by rcases hsym with rfl | rfl <;> simp only [relSem] at hr ⊢ <;> omega)
          · exact q.addRel ha hb (by rcases hsym with rfl | rfl <;> simp only [relSem] at hr ⊢ <;> omega)
        have f3 : s3.vals = s.vals ∧ s3.regs = s.regs ∧ s3.world = s.world := by
          cases flip <;> simp only [s3, Bool.false_eq_true, ↓reduceIte, Validate.addRel] <;>
            exact f2
        obtain ⟨e1, e2, e3⟩ := f3
        have hp2 := p3
        ok_step h as ob st3 h3
        obtain ⟨hs3, hob⟩ := immOf_spec hinv hb h3
        rw [hs3] at h
        ok_step h as oa st4 h4
        obtain ⟨hs4, hoa⟩ := immOf_spec hinv ha h4
        rw [hs4] at h
        split at h
        · obtain ⟨-, hbn⟩ := hob _ rfl
          ok_step h as ra st5 h5
          rw [RO.rangeOf _ a cfg st ra st5 h5] at h
          ok_step h as s3 st6 h6
          obtain ⟨hs6, hv6, hr6, hw6⟩ := noteRng_ro h6
          rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨hs6, by rw [hv6, e1], by rw [hr6, e2], by rw [hw6, e3], fun hp htv hle => ?_⟩
          have hp2' := hp2 hp htv hle
          obtain ⟨-, hra⟩ := rangeOf_spec hinv hp2' ha h5
          refine (noteRng_spec hinv hp2' ha ?_ h6).2.2.2.2
          cases hk : op.isComparison
          · rw [refineRng_noncmp op _ truth ra hk]; exact hra
          · exact refineRng_sound op w _ _ truth ra hra (by rw [← hbn]; exact hcmp htv hk)
        · obtain ⟨-, han⟩ := hoa _ rfl
          split at h
          · next op' hsw =>
            ok_step h as rb st5 h5
            rw [RO.rangeOf _ b cfg st rb st5 h5] at h
            first
              | (ok_step h as s3 st6 h6
                 rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h)
              | (have h6 := h; clear h)
            obtain ⟨hs6, hv6, hr6, hw6⟩ := noteRng_ro h6
            refine ⟨hs6, by rw [hv6, e1], by rw [hr6, e2], by rw [hw6, e3], fun hp htv hle => ?_⟩
            have hp2' := hp2 hp htv hle
            obtain ⟨-, hrb⟩ := rangeOf_spec hinv hp2' hb h5
            refine (noteRng_spec hinv hp2' hb ?_ h6).2.2.2.2
            have hc' : op.isComparison = true := by
              cases op <;> simp [swapCmp] at hsw <;> rfl
            refine refineRng_sound op' w _ _ truth rb hrb ?_
            rw [← refineRng_swap op op' w _ _ hsw, ← han]; exact hcmp htv hc'
          · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨rfl, e1, e2, e3, hp2⟩
        · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, e1, e2, e3, hp2⟩
      · obtain ⟨e1, e2, e3⟩ := f2
        have hp2 := p2
        ok_step h as ob st3 h3
        obtain ⟨hs3, hob⟩ := immOf_spec hinv hb h3
        rw [hs3] at h
        ok_step h as oa st4 h4
        obtain ⟨hs4, hoa⟩ := immOf_spec hinv ha h4
        rw [hs4] at h
        split at h
        · obtain ⟨-, hbn⟩ := hob _ rfl
          ok_step h as ra st5 h5
          rw [RO.rangeOf _ a cfg st ra st5 h5] at h
          ok_step h as s3 st6 h6
          obtain ⟨hs6, hv6, hr6, hw6⟩ := noteRng_ro h6
          rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨hs6, by rw [hv6, e1], by rw [hr6, e2], by rw [hw6, e3], fun hp htv hle => ?_⟩
          have hp2' := hp2 hp htv hle
          obtain ⟨-, hra⟩ := rangeOf_spec hinv hp2' ha h5
          refine (noteRng_spec hinv hp2' ha ?_ h6).2.2.2.2
          cases hk : op.isComparison
          · rw [refineRng_noncmp op _ truth ra hk]; exact hra
          · exact refineRng_sound op w _ _ truth ra hra (by rw [← hbn]; exact hcmp htv hk)
        · obtain ⟨-, han⟩ := hoa _ rfl
          split at h
          · next op' hsw =>
            ok_step h as rb st5 h5
            rw [RO.rangeOf _ b cfg st rb st5 h5] at h
            first
              | (ok_step h as s3 st6 h6
                 rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h)
              | (have h6 := h; clear h)
            obtain ⟨hs6, hv6, hr6, hw6⟩ := noteRng_ro h6
            refine ⟨hs6, by rw [hv6, e1], by rw [hr6, e2], by rw [hw6, e3], fun hp htv hle => ?_⟩
            have hp2' := hp2 hp htv hle
            obtain ⟨-, hrb⟩ := rangeOf_spec hinv hp2' hb h5
            refine (noteRng_spec hinv hp2' hb ?_ h6).2.2.2.2
            have hc' : op.isComparison = true := by
              cases op <;> simp [swapCmp] at hsw <;> rfl
            refine refineRng_sound op' w _ _ truth rb hrb ?_
            rw [← refineRng_swap op op' w _ _ hsw, ← han]; exact hcmp htv hc'
          · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨rfl, e1, e2, e3, hp2⟩
        · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, e1, e2, e3, hp2⟩
    · have e1 := hv1
      have e2 := hr1
      have e3 := hw1
      have hp2 : PathOK E st.store s → (val E st.store.nodes c != 0) = truth →
          val E st.store.nodes c ≤ 2 ^ 128 → PathOK E st.store s1 :=
        fun hp htv hle => hp1 (hp0 hp htv) htv hle
      ok_step h as ob st3 h3
      obtain ⟨hs3, hob⟩ := immOf_spec hinv hb h3
      rw [hs3] at h
      ok_step h as oa st4 h4
      obtain ⟨hs4, hoa⟩ := immOf_spec hinv ha h4
      rw [hs4] at h
      split at h
      · obtain ⟨-, hbn⟩ := hob _ rfl
        ok_step h as ra st5 h5
        rw [RO.rangeOf _ a cfg st ra st5 h5] at h
        ok_step h as s3 st6 h6
        obtain ⟨hs6, hv6, hr6, hw6⟩ := noteRng_ro h6
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨hs6, by rw [hv6, e1], by rw [hr6, e2], by rw [hw6, e3], fun hp htv hle => ?_⟩
        have hp2' := hp2 hp htv hle
        obtain ⟨-, hra⟩ := rangeOf_spec hinv hp2' ha h5
        refine (noteRng_spec hinv hp2' ha ?_ h6).2.2.2.2
        cases hk : op.isComparison
        · rw [refineRng_noncmp op _ truth ra hk]; exact hra
        · exact refineRng_sound op w _ _ truth ra hra (by rw [← hbn]; exact hcmp htv hk)
      · obtain ⟨-, han⟩ := hoa _ rfl
        split at h
        · next op' hsw =>
          ok_step h as rb st5 h5
          rw [RO.rangeOf _ b cfg st rb st5 h5] at h
          first
            | (ok_step h as s3 st6 h6
               rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h)
            | (have h6 := h; clear h)
          obtain ⟨hs6, hv6, hr6, hw6⟩ := noteRng_ro h6
          refine ⟨hs6, by rw [hv6, e1], by rw [hr6, e2], by rw [hw6, e3], fun hp htv hle => ?_⟩
          have hp2' := hp2 hp htv hle
          obtain ⟨-, hrb⟩ := rangeOf_spec hinv hp2' hb h5
          refine (noteRng_spec hinv hp2' hb ?_ h6).2.2.2.2
          have hc' : op.isComparison = true := by
            cases op <;> simp [swapCmp] at hsw <;> rfl
          refine refineRng_sound op' w _ _ truth rb hrb ?_
          rw [← refineRng_swap op op' w _ _ hsw, ← han]; exact hcmp htv hc'
        · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, e1, e2, e3, hp2⟩
      · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, e1, e2, e3, hp2⟩

  · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hv1, hr1, hw1, fun hp htv hle => hp1 (hp0 hp htv) htv hle⟩

/-! ## Joins -/

theorem treeMap_getElem?_erase {β : Type} (m : Std.TreeMap Nat β) (k a : Nat) :
    (m.erase k)[a]? = if k = a then none else m[a]? := by
  rw [Std.TreeMap.getElem?_erase]
  by_cases h : k = a
  · subst h; simp
  · simp [h]

/-- A loop whose body only computes the next state: its fold. -/
theorem ok_forIn_pure {α σ : Type} {xs : List α} {s0 : σ} {f : α → σ → M (ForInStep σ)}
    (g : α → σ → σ) (hf : ∀ x s cfg st r st', Ok (f x s) cfg st r st' → st' = st ∧ r = .yield (g x s))
    {cfg : Cfg} {st st' : St} {r : σ} (h : Ok (forIn xs s0 f) cfg st r st') :
    st' = st ∧ r = xs.foldl (fun s x => g x s) s0 := by
  induction xs generalizing s0 st with
  | nil => rw [List.forIn_nil, ok_pure] at h; exact ⟨h.2, h.1⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    ok_step h as y st1 h1
    obtain ⟨hs1, rfl⟩ := hf x s0 cfg st y st1 h1
    simp only at h
    obtain ⟨h2, h3⟩ := ih h
    exact ⟨by rw [h2, hs1], h3⟩

/-- One step of the first loop of `joinSide`: keep `x` if every path binds it to one term,
else unbind it. -/
def eraseStep (paths : List Side) (x : LocalId) (s : Side) : Side :=
  let ts := paths.map fun p => p.vals.get? x
  if ((ts.all fun y => y == ts.head!) && ts.head!.isSome) = true then s
  else { s with vals := s.vals.erase x }

/-- After the first loop over `ws` (from the bindings of the first path): every binding is the
first path's, and one of a local of `ws` is every path's. -/
theorem join_erase {paths : List Side} {p0 : Side} {rest : List Side} (hp : paths = p0 :: rest) :
    ∀ (ws done : List LocalId) (s0 : Side),
      (∀ x t, s0.vals[x]? = some t → p0.vals[x]? = some t ∧
        (x ∈ done → ∀ q ∈ paths, q.vals[x]? = some t)) →
      ∀ x t, (ws.foldl (fun s x => eraseStep paths x s) s0).vals[x]? = some t →
        p0.vals[x]? = some t ∧ (x ∈ done ++ ws → ∀ q ∈ paths, q.vals[x]? = some t) := by
  intro ws
  induction ws with
  | nil => intro done s0 h x t hx; simpa using h x t hx
  | cons y ws ih =>
    intro done s0 h x t hx
    simp only [List.foldl_cons] at hx
    have := ih (done ++ [y]) (eraseStep paths y s0) (by
      intro x' t' hx'
      simp only [eraseStep] at hx'
      split at hx'
      · next hc =>
        obtain ⟨h1, h2⟩ := h x' t' hx'
        refine ⟨h1, fun hm q hq => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact h2 hm q hq
        · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
          obtain ⟨hall, -⟩ := hc
          have hq' := hall _ (List.mem_map_of_mem hq)
          subst hp
          simp only [List.map_cons, List.head!, Std.TreeMap.get?_eq_getElem?] at hq'
          rw [hq', h1]
      · simp only [treeMap_getElem?_erase] at hx'
        split at hx'
        · cases hx'
        · next hne =>
          obtain ⟨h1, h2⟩ := h x' t' hx'
          refine ⟨h1, fun hm q hq => ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · exact h2 hm q hq
          · exact absurd hm.symm hne) x t hx
    simpa using this

/-- Reading a local every path binds: their terms, in order. -/
theorem mapM_opnd_bound {cfg : Cfg} {side : Nat} {x : LocalId} :
    ∀ (paths : List Side) {st st' : St} {vs : List Nat}, (∀ p ∈ paths, p.vals.contains x = true) →
    Ok (paths.mapM fun p => opnd side p (.local x)) cfg st vs st' →
    st' = st ∧ vs.length = paths.length ∧ ∀ (k : Nat) (p : Side), paths[k]? = some p → p.vals[x]? = vs[k]? := by
  intro paths
  induction paths with
  | nil => intro st st' vs _ h; rw [List.mapM_nil, ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | cons p ps ih =>
    intro st st' vs hc h
    rw [List.mapM_cons] at h
    ok_step h as t st1 h1
    have hp := hc p (List.mem_cons_self ..)
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at hp
    unfold opnd at h1
    simp only at h1
    rw [Std.TreeMap.get?_eq_getElem?] at h1
    obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp hp
    rw [htp] at h1; simp only at h1
    rw [ok_pure] at h1; obtain ⟨rfl, rfl⟩ := h1
    ok_step h as ts st2 h2
    obtain ⟨hs2, hl2, hk2⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) h2
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨hs2, by simp [hl2], fun k q hq => ?_⟩
    cases k with
    | zero => simp at hq; subst hq; simp [htp]
    | succ k => simp at hq ⊢; exact hk2 k q hq

/-- A type that holds 0: what a local of a typed value has. -/
theorem tyVal_zero {t : Option VTy} {v : Nat} (h : FlowSem.TyVal t v) : FlowSem.TyVal t 0 := by
  unfold FlowSem.TyVal at *; split at h <;> simp_all [modulus_pos]

/-- The value of a local after a join, on the path `p` the run takes. -/
def JoinedAs (E : Env) (S : Store) (p : Side) (s : Side) : Prop :=
  ∀ (x t : Nat), s.vals[x]? = some t → ∃ tk, p.vals[x]? = some tk ∧ t < S.nodes.size ∧
    val E S.nodes t = val E S.nodes tk

theorem JoinedAs.prefix {E : Env} {S S' : Store} {p s : Side} (h : JoinedAs E S p s)
    (hp : Prefix S.nodes S'.nodes) (hpt : ∀ (x tk : Nat), p.vals[x]? = some tk → tk < S.nodes.size) :
    JoinedAs E S' p s := fun x t hx => by
  obtain ⟨tk, h1, h2, h3⟩ := h x t hx
  exact ⟨tk, h1, Nat.lt_of_lt_of_le h2 hp.1, by
    rw [val_prefix E hp t h2, val_prefix E hp tk (hpt x tk h1)]; exact h3⟩

/-- A loop that keeps an invariant at every step keeps it. -/
theorem ok_forIn_inv {α σ : Type} (I : σ → St → Prop) {cfg : Cfg} {f : α → σ → M (ForInStep σ)}
    (hf : ∀ x s st r st', I s st → Ok (f x s) cfg st r st' → ∃ s', r = .yield s' ∧ I s' st') :
    ∀ {xs : List α} {s0 : σ} {st : St} {r : σ} {st' : St}, I s0 st →
    Ok (forIn xs s0 f) cfg st r st' → I r st' := by
  intro xs
  induction xs with
  | nil => intro s0 st r st' h0 h; rw [List.forIn_nil, ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact h0
  | cons x xs ih =>
    intro s0 st r st' h0 h
    rw [List.forIn_cons] at h
    ok_step h as y st1 h1
    obtain ⟨s1, rfl, hI⟩ := hf x s0 st y st1 h0 h1
    exact ih hI h

theorem tyOf_spec {cfg : Cfg} {st st' : St} {side : Nat} {x : LocalId} {t : Option VTy}
    (h : Ok (tyOf side x) cfg st t st') : st' = st ∧ t = cfg.ty[side]!.get? x := by
  unfold tyOf at h
  ok_step h as c st1 h1
  rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
  rw [ok_pure] at h; exact ⟨h.2, h.1⟩

theorem eraseStep_fields (paths : List Side) (x : LocalId) (s : Side) :
    (eraseStep paths x s).rng = s.rng ∧ (eraseStep paths x s).truth = s.truth ∧
      (eraseStep paths x s).rel = s.rel ∧ (eraseStep paths x s).regs = s.regs ∧
      (eraseStep paths x s).world = s.world := by
  unfold eraseStep; simp only; split <;> simp

theorem foldl_eraseStep_fields (paths : List Side) :
    ∀ (ws : List LocalId) (s0 : Side),
      (ws.foldl (fun s x => eraseStep paths x s) s0).rng = s0.rng ∧
      (ws.foldl (fun s x => eraseStep paths x s) s0).truth = s0.truth ∧
      (ws.foldl (fun s x => eraseStep paths x s) s0).rel = s0.rel ∧
      (ws.foldl (fun s x => eraseStep paths x s) s0).regs = s0.regs ∧
      (ws.foldl (fun s x => eraseStep paths x s) s0).world = s0.world := by
  intro ws
  induction ws with
  | nil => intro s0; simp
  | cons y ws ih =>
    intro s0
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (eraseStep paths y s0)
    obtain ⟨e1, e2, e3, e4, e5⟩ := eraseStep_fields paths y s0
    exact ⟨h1.trans e1, h2.trans e2, h3.trans e3, h4.trans e4, h5.trans e5⟩

/-- `joinSide` on the paths of a branch: the graph keeps its invariant, the joined side is
typed, keeps the facts from before the branch, and on the path `p` the run takes (the one
the join's choice names) each local it binds holds the value it has on `p`. -/
theorem joinSide_spec {E : Env} {cfg : Cfg} {st st' : St} {side j : Nat} {base : Side}
    {paths : List Side} {p0 : Side} {rest : List Side} {keys written : List LocalId} {s' : Side}
    {tm : Std.HashMap LocalId VTy} {w : Nat}
    (hp0 : paths = p0 :: rest) (htm : cfg.ty[side]! = tm)
    (hinv : Inv E st.store) (hj : j < st.next) (hfr : Fresh st.store st.next)
    (hty : ∀ q ∈ paths, TySide E tm st.store q) (hregs : p0.regs = ∅)
    (hw : ∀ q ∈ paths, q.world = w)
    (hunw : ∀ x, x ∉ written → ∀ q ∈ paths, q.vals[x]? = p0.vals[x]?)
    (h : Ok (joinSide side j base paths keys written) cfg st s' st') :
    Grown E st st' ∧ TySide E tm st'.store s' ∧ s'.regs = ∅ ∧ s'.world = w ∧
      s'.rng = base.rng ∧ s'.truth = base.truth ∧ s'.rel = base.rel ∧
      ∀ k p, paths[k]? = some p → E.pick j = k → JoinedAs E st'.store p s' := by
  have hfirst : paths.head! = p0 := by rw [hp0]; rfl
  unfold joinSide at h
  simp only at h
  ok_step h as s1 st1 h1
  obtain ⟨hs1, rfl⟩ := ok_forIn_pure (eraseStep paths) (fun x s cfg st r st' hb => by
      split at hb
      · next hc => rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb; simp only [eraseStep, hc, ↓reduceIte]; trivial
      · next hc =>
        rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb; simp only [eraseStep, hc]; trivial) h1
  rw [hs1] at h
  have hp0m : p0 ∈ paths := by rw [hp0]; exact List.mem_cons_self ..
  -- after the first loop, every binding is every path's
  have hall1 := join_erase hp0 written []
    { vals := paths.head!.vals, regs := base.regs, world := base.world, rng := base.rng,
      truth := base.truth, rel := base.rel } (by intro x t hx; rw [hfirst] at hx; exact ⟨hx, by simp⟩)
  obtain ⟨f1, f2, f3, -, -⟩ := foldl_eraseStep_fields paths written
    { vals := paths.head!.vals, regs := base.regs, world := base.world, rng := base.rng,
      truth := base.truth, rel := base.rel }
  generalize hS1 : written.foldl (fun s x => eraseStep paths x s)
    { vals := paths.head!.vals, regs := base.regs, world := base.world, rng := base.rng,
      truth := base.truth, rel := base.rel } = S1 at hall1 f1 f2 f3 h
  have hall : ∀ (x t : Nat), S1.vals[x]? = some t → ∀ q ∈ paths, q.vals[x]? = some t := by
    intro x t hx q hq
    obtain ⟨h1, h2⟩ := hall1 x t hx
    by_cases hw' : x ∈ written
    · exact h2 (by simpa using hw') q hq
    · rw [hunw x hw' q hq]; exact h1
  -- the second loop keeps this invariant
  let I : Side → St → Prop := fun sc stc =>
    Inv E stc.store ∧ Prefix st.store.nodes stc.store.nodes ∧ stc.next = st.next ∧
    (Fresh st.store st.next → Fresh stc.store stc.next) ∧ TySide E tm stc.store sc ∧
    sc.rng = base.rng ∧ sc.truth = base.truth ∧ sc.rel = base.rel ∧
    ∀ k p, paths[k]? = some p → E.pick j = k → JoinedAs E stc.store p sc
  have hI0 : I S1 st := by
    refine ⟨hinv, Prefix.refl _, rfl, id, fun x t hx => ?_, f1, f2, f3, fun k p hk _ x t hx => ?_⟩
    · have := (hty p0 hp0m) x t (hall x t hx p0 hp0m)
      exact this
    · have hpm : p ∈ paths := List.mem_of_getElem? hk
      exact ⟨t, hall x t hx p hpm, ((hty p0 hp0m) x t (hall x t hx p0 hp0m)).1, rfl⟩
  ok_step h as s2 st2 h2
  have hI2 : I s2 st2 := ok_forIn_inv I (fun x sc stc r stc' hI hb => by
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hI
    have htyc : ∀ q ∈ paths, TySide E tm stc.store q := fun q hq => (hty q hq).prefix i2
    try simp only at hb
    split at hb
    · next hc =>
      have hcon : ∀ q ∈ paths, q.vals.contains x = true := by simpa using hc
      ok_step hb as vs stc1 hv
      obtain ⟨hs1', hlen, hvk⟩ := mapM_opnd_bound paths hcon hv
      rw [hs1'] at hb
      -- the path terms are terms of the graph, of `x`'s type
      have hvs : ∀ a ∈ vs, a < stc.store.nodes.size ∧
          FlowSem.TyVal (tm.get? x) (val E stc.store.nodes a) := by
        intro a ha
        obtain ⟨k, hk⟩ := List.getElem?_of_mem ha
        have hkp : k < paths.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
        obtain ⟨q, hq⟩ : ∃ q, paths[k]? = some q := ⟨paths[k], by simp [hkp]⟩
        have := hvk k q hq; rw [hk] at this
        exact htyc q (List.mem_of_getElem? hq) x a this
      have hv0 : vs[0]? = p0.vals[x]? := by rw [hvk 0 p0 (by rw [hp0]; rfl)]
      split at hb
      · next hall' =>
        rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb
        have hhd : p0.vals[x]? = some vs.head! := by
          rw [← hv0]; cases vs with
          | nil => simp [hp0] at hlen
          | cons v vs => rfl
        have hhd' := htyc p0 hp0m x _ hhd
        refine ⟨_, rfl, i1, i2, i3, i4, i5.bind x _ hhd'.1 hhd'.2, i6, i7, i8, fun k p hk hpk => ?_⟩
        intro y t hy
        simp only [Validate.bind, treeMap_getElem?_insert] at hy
        by_cases hxy : x = y
        · subst hxy; simp at hy; subst hy
          refine ⟨vs.head!, ?_, hhd'.1, rfl⟩
          rw [hvk k p hk]
          have hkl : k < vs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
          have hmem : vs[k] ∈ vs := List.getElem_mem hkl
          simp only [List.all_eq_true, beq_iff_eq] at hall'
          rw [List.getElem?_eq_getElem hkl, hall' _ hmem]
        · simp only [hxy, ↓reduceIte] at hy; exact i9 k p hk hpk y t hy
      · ok_step hb as ty stc2 hty2
        obtain ⟨hs2', rfl⟩ := tyOf_spec hty2
        rw [hs2'] at hb
        rw [htm] at hb
        ok_step hb as t stc3 hmk
        -- the phi's value is that of the input the join's choice names, of `x`'s type
        have hpv : FlowSem.TyVal (tm.get? x) (nodeVal E stc.store.nodes (Node.phi j vs)) := by
          simp only [nodeVal]
          split
          · next a ha => exact (hvs a (List.mem_of_getElem? ha)).2
          · have := hvs (vs[0]'(by rw [hlen, hp0]; simp)) (List.getElem_mem _)
            exact tyVal_zero this.2
        have hargs : ∀ a ∈ (Node.phi j vs).args, a < stc.store.nodes.size := by
          simp only [Node.args]; exact fun a ha => (hvs a ha).1
        obtain ⟨g, m3, m4, -⟩ := mk_grown (n := .phi j vs) i1 hargs
          (rngOfTy_mem hpv) (by simp [UnOk]) (fun j' he => by simp at he; subst he; rw [i3]; exact hj) hmk
        obtain ⟨-, -, -, -, -, m6, -⟩ := mk_spec (n := .phi j vs) i1 hargs
          (rngOfTy_mem hpv) (by simp [UnOk]) hmk
        rw [ok_pure] at hb; obtain ⟨hsc, hst⟩ := hb
        subst hsc; rw [hst]
        have ht := g.inv.lt m3
        refine ⟨_, rfl, g.inv, i2.trans g.pre, by rw [m6, i3], fun hf => g.fresh (i4 hf),
          (i5.prefix g.pre).bind x t ht (by rw [m4]; exact hpv), i6, i7, i8, fun k p hk hpk => ?_⟩
        intro y t' hy
        simp only [Validate.bind, treeMap_getElem?_insert] at hy
        by_cases hxy : x = y
        · subst hxy; simp at hy; subst hy
          have hpx := hvk k p hk
          have hkl : k < vs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
          refine ⟨vs[k], by rw [hpx, List.getElem?_eq_getElem hkl], ht, ?_⟩
          rw [m4, val_prefix E g.pre _ (hvs _ (List.getElem_mem hkl)).1]
          simp only [nodeVal, hpk, List.getElem?_eq_getElem hkl]
        · simp only [hxy, ↓reduceIte] at hy
          exact (i9 k p hk hpk).prefix g.pre (fun z tk hz =>
            (htyc p (List.mem_of_getElem? hk) z tk hz).1) y t' hy
    · rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb
      exact ⟨sc, rfl, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩) hI0 h2
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hI2
  -- memory: every path has the world `w`
  have hhd : (paths.map (fun x => x.world)).head! = w := by
    rw [hp0]; exact hw p0 hp0m
  have hws : ((paths.map (fun x => x.world)).all fun x => x == (paths.map (fun x => x.world)).head!) = true := by
    rw [List.all_eq_true]
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    rw [beq_iff_eq, hw q hq, hhd]
  rw [if_pos hws] at h
  ok_step h as wv st3 h3
  rw [ok_pure] at h3; obtain ⟨rfl, rfl⟩ := h3
  rw [hfirst, hregs] at h
  ok_step h as rg st4 h4
  rw [show (∅ : Std.TreeMap Nat Reg compare).toList = [] from rfl, List.forIn_nil, ok_pure] at h4
  obtain ⟨rfl, rfl⟩ := h4
  rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨⟨i1, i2, fun hf => i4 hf, by rw [i3]; exact Nat.le_refl _⟩, i5, rfl, hhd,
    i6, i7, i8, i9⟩

/-! ## Branches -/

mutual
/-- An instruction of the fragment with branches: a straight-line one, or a branch of such. -/
def BrI : Inst → Prop
  | .ite _ t e => BrL t ∧ BrL e
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .mov .. | .select .. => True
  | .ret _ | .trap _ _ => True
  | _ => False

def BrL : List Inst → Prop
  | [] => True
  | i :: rest => BrI i ∧ BrL rest
end

theorem BrL.append : ∀ {xs ys : List Inst}, BrL xs → BrL ys → BrL (xs ++ ys)
  | [], _, _, h => h
  | _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, BrL.append h2 h⟩

theorem allTy_append {tm : Std.HashMap LocalId VTy} {res : List VTy} :
    ∀ {xs ys : List Inst}, FlowSem.AllTy tm res xs → FlowSem.AllTy tm res ys →
      FlowSem.AllTy tm res (xs ++ ys)
  | [], _, _, h => h
  | i :: xs, ys, h1, h2 => by
    unfold FlowSem.AllTy at h1 ⊢
    exact ⟨h1.1, allTy_append h1.2.1 h2, h1.2.2⟩

theorem writesOf_append : ∀ (xs ys : List Inst), writesOf (xs ++ ys) = writesOf xs ++ writesOf ys
  | [], _ => by simp [writesOf]
  | i :: xs, ys => by simp [writesOf, writesOf_append xs ys]

theorem RO.mapM {α β : Type} {f : α → M β} (hf : ∀ a, RO (f a)) : ∀ (xs : List α), RO (xs.mapM f)
  | [] => RO.pure _
  | x :: xs => by
    rw [List.mapM_cons]
    exact RO.bind (hf x) (fun _ => RO.bind (RO.mapM hf xs) (fun _ => RO.pure _))

theorem RO.showTerm : ∀ (d t : Nat), RO (showTerm d t)
  | 0, t => by unfold Validate.showTerm; exact RO.pure _
  | d + 1, t => by
    unfold Validate.showTerm
    refine RO.bind (RO.node t) (fun nd => ?_)
    have ih := RO.showTerm d
    cases nd <;> simp only
    all_goals
      repeat (first
        | exact RO.pure _
        | refine RO.bind (ih _) (fun _ => ?_)
        | refine RO.bind (RO.mapM ih _) (fun _ => ?_))

theorem note_spec {cfg : Cfg} {st st' : St} {msg : String} {u : Unit} (h : Ok (note msg) cfg st u st') :
    st'.store = st.store ∧ st'.next = st.next ∧ st'.exits = st.exits := by
  unfold note at h; rw [ok_modify] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem noteRemoved_spec {cfg : Cfg} {st st' : St} {k : Nat} {s : Side} {c : Nat} {shown : String}
    {u : Unit} (h : Ok (noteRemoved k s c shown) cfg st u st') :
    st'.store = st.store ∧ st'.next = st.next ∧ st'.exits = st.exits := by
  unfold noteRemoved at h; rw [ok_modify] at h; subst h; exact ⟨rfl, rfl, rfl⟩

/-- One instruction changes only the local it writes, never the side's buffers or memory. -/
theorem exec1_frame {cfg : Cfg} {st st' : St} {side : Nat} {s s' : Side} {i : Inst}
    (hsc : ScalarInst i) (h : Ok (exec1 side i s) cfg st s' st') :
    (∀ x, x ∉ writesOfI i → s'.vals[x]? = s.vals[x]?) ∧ s'.regs = s.regs ∧ s'.world = s.world := by
  have bnd : ∀ (d t : Nat) (x : Nat), x ∉ [d] → (Validate.bind s d t).vals[x]? = s.vals[x]? := by
    intro d t x hx
    simp only [Validate.bind, treeMap_getElem?_insert]
    have : d ≠ x := fun he => hx (by simp [he])
    simp [this]
  unfold exec1 at h
  cases i with
  | bin d op w a b =>
    simp only at h
    ok_step h as ta st1 h1; ok_step h as tb st2 h2; ok_step h as p st3 h3
    obtain ⟨t, r⟩ := p
    simp only at h
    ok_step h as s1 st4 h4
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hv, hr, hw⟩ := bindR_ro h4
    exact ⟨fun x hx => by rw [hv]; exact bnd d t x hx, hr, hw⟩
  | not d w a =>
    simp only at h
    ok_step h as ta st1 h1; ok_step h as p st2 h2
    obtain ⟨t, r⟩ := p
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hv, hr, hw⟩ := bindR_ro h3
    exact ⟨fun x hx => by rw [hv]; exact bnd d t x hx, hr, hw⟩
  | zext d f t a =>
    simp only at h
    ok_step h as ta st1 h1; ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hv, hr, hw⟩ := bindR_ro h3
    exact ⟨fun x hx => by rw [hv]; exact bnd d t' x hx, hr, hw⟩
  | trunc d f t a =>
    simp only at h
    ok_step h as ta st1 h1; ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hv, hr, hw⟩ := bindR_ro h3
    exact ⟨fun x hx => by rw [hv]; exact bnd d t' x hx, hr, hw⟩
  | sext d f t a =>
    simp only at h
    ok_step h as ta st1 h1; ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hv, hr, hw⟩ := bindR_ro h3
    exact ⟨fun x hx => by rw [hv]; exact bnd d t' x hx, hr, hw⟩
  | mov d a =>
    simp only at h
    ok_step h as ta st1 h1
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => bnd d ta x hx, rfl, rfl⟩
  | select d ty c a b =>
    simp only at h
    ok_step h as tc st1 h1; ok_step h as ta st2 h2; ok_step h as tb st3 h3
    ok_step h as dc st4 h4
    split at h
    · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨fun x hx => bnd d ta x hx, rfl, rfl⟩
    · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨fun x hx => bnd d tb x hx, rfl, rfl⟩
    · ok_step h as u st5 h5
      split at h
      · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨fun x hx => bnd d ta x hx, rfl, rfl⟩
      · ok_step h as ra st6 h6; ok_step h as rb st7 h7; ok_step h as sa st8 h8
        ok_step h as sb st9 h9; ok_step h as t st10 h10; ok_step h as s1 st11 h11
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨-, hv, hr, hw⟩ := bindR_ro h11
        exact ⟨fun x hx => by rw [hv]; exact bnd d t x hx, hr, hw⟩
  | _ => exact absurd hsc (by simp [ScalarInst])

/-- The graph grew under a side that did not change. -/
theorem Stepped.grow {E : Env} {tm : Std.HashMap LocalId VTy} {st st1 st2 : St} {s : Side}
    {σ : FlowSem.State} {strict : Bool} {t v : Nat} (h : Stepped E tm st st1 s σ strict)
    (hm : Made E st1 st2 t v) : Stepped E tm st st2 s σ strict :=
  ⟨hm.inv, h.pre.trans hm.pre, h.path.prefix hm.pre, h.rel.prefix hm.pre, h.ty,
    by rw [hm.exits, h.exits], by rw [hm.next, h.next]⟩

/-- A step that changed nothing the relation reads. -/
theorem Stepped.keep {E : Env} {tm : Std.HashMap LocalId VTy} {st st1 st2 : St} {s : Side}
    {σ : FlowSem.State} {strict : Bool} (h : Stepped E tm st st1 s σ strict)
    (hs : st2.store = st1.store) (he : st2.exits = st1.exits) (hn : st2.next = st1.next) :
    Stepped E tm st st2 s σ strict :=
  ⟨by rw [hs]; exact h.inv, by rw [hs]; exact h.pre, by rw [hs]; exact h.path,
    by rw [hs]; exact h.rel, h.ty, by rw [he, h.exits], by rw [hn, h.next]⟩

theorem writes_arm {c : Operand} {t e xs : List Inst} {v : Bool} {x : LocalId}
    (h : x ∈ writesOf ((if v = true then t else e) ++ xs)) : x ∈ writesOf (Inst.ite c t e :: xs) := by
  simp only [writesOf, writesOfI, writesOf_append, List.mem_append] at h ⊢
  cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · rcases h with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

/-- Where `advance` stops on the fragment with branches: a return, a trap, a branch it cannot
decide, or the end. -/
def StopB : Option Inst → List Inst → Prop
  | none, rest => rest = []
  | some i, _ => (∃ vs, i = .ret vs) ∨ (∃ r k, i = .trap r k) ∨ (∃ c t e, i = .ite c t e)

theorem brI_cases {i : Inst} (h : BrI i) : ScalarInst i ∨ (∃ vs, i = .ret vs) ∨
    (∃ r k, i = .trap r k) ∨ (∃ c t e, i = .ite c t e ∧ BrL t ∧ BrL e) := by
  cases i <;> simp only [BrI] at h
  all_goals first
    | exact Or.inl trivial
    | exact Or.inr (Or.inl ⟨_, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, h.1, h.2⟩))
    | exact absurd h id

theorem reach_step {i : Inst} {rest : List Inst} {σ σ' : FlowSem.State}
    (hex : ∀ n rest, FlowSem.exec (n + 1) (i :: rest) σ = FlowSem.exec n rest σ') (o : FlowSem.Out) :
    FlowSem.Reach (i :: rest) σ o ↔ FlowSem.Reach rest σ' o := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [FlowSem.exec] at hN; exact absurd hN.symm ho
    | succ N => exact ⟨N, by rw [← hex]; exact hN, ho⟩
  · rintro ⟨N, hN, ho⟩; exact ⟨N + 1, by rw [hex]; exact hN, ho⟩

theorem advanceF_br {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    {strict : Bool} (hlin : ∀ k, cfg.linSites.contains k = false) :
    ∀ (fuel : Nat) {st st' : St} {side : Nat} {xs : List Inst} {s s' : Side}
      {oi : Option Inst} {rest : List Inst} {σ : FlowSem.State},
    BrL xs → FlowSem.AllTy tm results xs →
    Inv E st.store → PathOK E st.store s → SideRel E st.store s σ strict → TyEnv tm σ →
    Ok (advanceF fuel side xs s) cfg st (oi, rest, s') st' →
    ∃ σ', (∀ o, FlowSem.Reach xs σ o ↔ FlowSem.Reach (pushBack oi rest) σ' o) ∧
      Stepped E tm st st' s' σ' strict ∧ s'.regs = s.regs ∧ s'.world = s.world ∧ StopB oi rest ∧
      BrL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) ∧
      (∀ x, x ∉ writesOf xs → s'.vals[x]? = s.vals[x]?) ∧
      (∀ x, x ∈ writesOf (pushBack oi rest) → x ∈ writesOf xs) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' side xs s s' oi rest σ _ _ _ _ _ _ h
    rw [advanceF.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel ih =>
    intro st st' side xs s s' oi rest σ hbr hty' hinv hp hrel hty h
    cases xs with
    | nil =>
      rw [advanceF.eq_def] at h
      simp only at h
      rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨σ, fun o => Iff.rfl, Stepped.refl hinv hp hrel hty, rfl, rfl, rfl,
        by simp [pushBack, BrL], by simp [pushBack, FlowSem.AllTy], fun _ _ => rfl, fun _ h => h⟩
    | cons i xs =>
      obtain ⟨hbi, hbr'⟩ := hbr
      unfold FlowSem.AllTy at hty'
      obtain ⟨hti, hty'', htyi⟩ := hty'
      rw [advanceF.eq_def] at h
      simp only at h
      ok_step h as u st1 h1
      obtain ⟨hs1, he1, hn1⟩ := step_spec h1
      have h0 : Stepped E tm st st1 s σ strict := (Stepped.refl hinv hp hrel hty).same hs1 he1 hn1
      have stop_here : ∀ (h : Ok (pure (some i, xs, s)) cfg st1 (oi, rest, s') st'),
          (∃ vs, i = .ret vs) ∨ (∃ r k, i = .trap r k) ∨ (∃ c t e, i = .ite c t e) →
          ∃ σ', (∀ o, FlowSem.Reach (i :: xs) σ o ↔ FlowSem.Reach (pushBack oi rest) σ' o) ∧
            Stepped E tm st st' s' σ' strict ∧ s'.regs = s.regs ∧ s'.world = s.world ∧
            StopB oi rest ∧ BrL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) ∧
            (∀ x, x ∉ writesOf (i :: xs) → s'.vals[x]? = s.vals[x]?) ∧
            (∀ x, x ∈ writesOf (pushBack oi rest) → x ∈ writesOf (i :: xs)) := by
        intro h hk
        rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
        refine ⟨σ, fun o => Iff.rfl, h0, rfl, rfl, hk, ⟨hbi, hbr'⟩, ?_, fun _ _ => rfl, fun _ h => h⟩
        unfold FlowSem.AllTy; exact ⟨hti, hty'', htyi⟩
      rcases brI_cases hbi with hsc | ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl, hbt, hbe⟩
      · -- a scalar instruction
        have hloc : isLocal i = true := isLocal_of_scalar hsc
        split at h
        · next c t e => exact absurd rfl (scalar_not_ite hsc (c := c) (t := t) (e := e))
        · next c l => exact absurd rfl (scalar_not_brIf hsc (c := c) (l := l))
        · next c w ar d => exact absurd rfl (scalar_not_switch hsc (c := c) (w := w) (ar := ar) (d := d))
        · simp only [hloc, ↓reduceIte] at h
          ok_step h as s1 st2 h2
          have hinv1 : Inv E st1.store := by rw [hs1]; exact hinv
          have hp1 : PathOK E st1.store s := by rw [hs1]; exact hp
          have hrel1 : SideRel E st1.store s σ strict := by rw [hs1]; exact hrel
          obtain ⟨σ1, hex, hst⟩ := exec1_spec hsc hinv1 hp1 hrel1 hty hti h2
          obtain ⟨hfr, hreg, hwor⟩ := exec1_frame hsc h2
          obtain ⟨σ', hre, hst', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
            ih hbr' hty'' hst.inv hst.path hst.rel hst.ty h
          refine ⟨σ', fun o => (reach_step hex o).trans (hre o), (h0.trans hst).trans hst',
            by rw [hr', hreg], by rw [hw', hwor], hstop, hb', ht', fun x hx => ?_, fun x hx => ?_⟩
          · simp only [writesOf, List.mem_append, not_or] at hx
            rw [hfr' x hx.2, hfr x hx.1]
          · simp only [writesOf, List.mem_append]; exact Or.inr (hwr' x hx)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inl ⟨vs, rfl⟩)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inl ⟨r, k, rfl⟩))
      · -- a branch: followed if this side decides it, else a stop
        simp only at h
        split at h
        · split at h
          · next k hk =>
            ok_step h as cf st1' h1'
            rw [ok_read] at h1'; obtain ⟨hcf, hs1'⟩ := h1'
            rw [hcf, hs1', hlin k] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            ok_step h as ct st2 h2
            obtain ⟨vc, hvc, mc⟩ := use_spec h0.inv h0.rel h2
            have h2s : Stepped E tm st st2 s σ strict := h0.grow mc
            ok_step h as dc st3 h3
            obtain ⟨hs3, hdc⟩ := decideCond_spec mc.inv (h0.path.prefix mc.pre) mc.lt h3
            rw [hs3] at h
            rw [mc.eqv] at hdc
            split at h
            · next v =>
              ok_step h as str st4 h4
              rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
              ok_step h as u st5 h5
              obtain ⟨hs5, hn5, he5⟩ := note_spec h5
              have h5s : Stepped E tm st st5 s σ strict := h2s.keep hs5 he5 hn5
              have hv : (if v = true then t else e) = (if vc ≠ 0 then t else e) := by
                have := hdc v rfl
                cases v <;> simp at this ⊢ <;> simp [this]
              obtain ⟨σ', hre, hst', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
                ih (xs := (if v = true then t else e) ++ xs)
                  (BrL.append (by split <;> assumption) hbr')
                  (allTy_append (by split <;> first | exact htyi.1 | exact htyi.2) hty'')
                  h5s.inv h5s.path h5s.rel h5s.ty h
              refine ⟨σ', fun o => (FlowSem.reach_ite hvc).trans (by rw [← hv]; exact hre o),
                h5s.trans hst', hr', hw', hstop, hb', ht', fun x hx => hfr' x (fun hm => hx (writes_arm hm)),
                fun x hx => writes_arm (hwr' x hx)⟩
            · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
              simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
              refine ⟨σ, fun o => Iff.rfl, h2s, rfl, rfl, Or.inr (Or.inr ⟨c, t, e, rfl⟩), ⟨⟨hbt, hbe⟩, hbr'⟩, ?_,
                fun _ _ => rfl, fun _ h => h⟩
              unfold FlowSem.AllTy; exact ⟨hti, hty'', htyi⟩
          · ok_step h as ct st2 h2
            obtain ⟨vc, hvc, mc⟩ := use_spec h0.inv h0.rel h2
            have h2s : Stepped E tm st st2 s σ strict := h0.grow mc
            ok_step h as dc st3 h3
            obtain ⟨hs3, hdc⟩ := decideCond_spec mc.inv (h0.path.prefix mc.pre) mc.lt h3
            rw [hs3] at h
            rw [mc.eqv] at hdc
            split at h
            · next v =>
              ok_step h as str st4 h4
              rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
              ok_step h as u st5 h5
              obtain ⟨hs5, hn5, he5⟩ := note_spec h5
              have h5s : Stepped E tm st st5 s σ strict := h2s.keep hs5 he5 hn5
              have hv : (if v = true then t else e) = (if vc ≠ 0 then t else e) := by
                have := hdc v rfl
                cases v <;> simp at this ⊢ <;> simp [this]
              obtain ⟨σ', hre, hst', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
                ih (xs := (if v = true then t else e) ++ xs)
                  (BrL.append (by split <;> assumption) hbr')
                  (allTy_append (by split <;> first | exact htyi.1 | exact htyi.2) hty'')
                  h5s.inv h5s.path h5s.rel h5s.ty h
              refine ⟨σ', fun o => (FlowSem.reach_ite hvc).trans (by rw [← hv]; exact hre o),
                h5s.trans hst', hr', hw', hstop, hb', ht', fun x hx => hfr' x (fun hm => hx (writes_arm hm)),
                fun x hx => writes_arm (hwr' x hx)⟩
            · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
              simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
              refine ⟨σ, fun o => Iff.rfl, h2s, rfl, rfl, Or.inr (Or.inr ⟨c, t, e, rfl⟩), ⟨⟨hbt, hbe⟩, hbr'⟩, ?_,
                fun _ _ => rfl, fun _ h => h⟩
              unfold FlowSem.AllTy; exact ⟨hti, hty'', htyi⟩
        · ok_step h as ct st2 h2
          obtain ⟨vc, hvc, mc⟩ := use_spec h0.inv h0.rel h2
          have h2s : Stepped E tm st st2 s σ strict := h0.grow mc
          ok_step h as dc st3 h3
          obtain ⟨hs3, hdc⟩ := decideCond_spec mc.inv (h0.path.prefix mc.pre) mc.lt h3
          rw [hs3] at h
          rw [mc.eqv] at hdc
          split at h
          · next v =>
            ok_step h as str st4 h4
            rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
            ok_step h as u st5 h5
            obtain ⟨hs5, hn5, he5⟩ := note_spec h5
            have h5s : Stepped E tm st st5 s σ strict := h2s.keep hs5 he5 hn5
            have hv : (if v = true then t else e) = (if vc ≠ 0 then t else e) := by
              have := hdc v rfl
              cases v <;> simp at this ⊢ <;> simp [this]
            obtain ⟨σ', hre, hst', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
              ih (xs := (if v = true then t else e) ++ xs)
                (BrL.append (by split <;> assumption) hbr')
                (allTy_append (by split <;> first | exact htyi.1 | exact htyi.2) hty'')
                h5s.inv h5s.path h5s.rel h5s.ty h
            refine ⟨σ', fun o => (FlowSem.reach_ite hvc).trans (by rw [← hv]; exact hre o),
              h5s.trans hst', hr', hw', hstop, hb', ht', fun x hx => hfr' x (fun hm => hx (writes_arm hm)),
              fun x hx => writes_arm (hwr' x hx)⟩
          · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
            simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
            refine ⟨σ, fun o => Iff.rfl, h2s, rfl, rfl, Or.inr (Or.inr ⟨c, t, e, rfl⟩), ⟨⟨hbt, hbe⟩, hbr'⟩, ?_,
              fun _ _ => rfl, fun _ h => h⟩
            unfold FlowSem.AllTy; exact ⟨hti, hty'', htyi⟩

theorem advanceF_ip {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    (hlin : ∀ k, cfg.linSites.contains k = false) :
    ∀ (fuel : Nat) {st st' : St} {side : Nat} {xs : List Inst} {s s' : Side}
      {oi : Option Inst} {rest : List Inst},
    BrL xs → FlowSem.AllTy tm results xs → Inv E st.store → TySide E tm st.store s →
    Ok (advanceF fuel side xs s) cfg st (oi, rest, s') st' →
    Grown E st st' ∧ TySide E tm st'.store s' ∧ s'.regs = s.regs ∧ s'.world = s.world ∧
      StopB oi rest ∧ BrL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) ∧
      (∀ x, x ∉ writesOf xs → s'.vals[x]? = s.vals[x]?) ∧
      (∀ x, x ∈ writesOf (pushBack oi rest) → x ∈ writesOf xs) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' side xs s s' oi rest _ _ _ _ h
    rw [advanceF.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel ih =>
    intro st st' side xs s s' oi rest hbr hty' hinv hs h
    cases xs with
    | nil =>
      rw [advanceF.eq_def] at h
      simp only at h
      rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨Grown.refl hinv, hs, rfl, rfl, rfl, by simp [pushBack, BrL],
        by simp [pushBack, FlowSem.AllTy], fun _ _ => rfl, fun _ h => h⟩
    | cons i xs =>
      obtain ⟨hbi, hbr'⟩ := hbr
      unfold FlowSem.AllTy at hty'
      obtain ⟨hti, hty'', htyi⟩ := hty'
      rw [advanceF.eq_def] at h
      simp only at h
      ok_step h as u st1 h1
      obtain ⟨hs1, he1, hn1⟩ := step_spec h1
      have g0 : Grown E st st1 := Grown.same hinv hs1 hn1
      have hs0 : TySide E tm st1.store s := by rw [hs1]; exact hs
      have stop_here : ∀ (h : Ok (pure (some i, xs, s)) cfg st1 (oi, rest, s') st'),
          (∃ vs, i = .ret vs) ∨ (∃ r k, i = .trap r k) ∨ (∃ c t e, i = .ite c t e) →
          Grown E st st' ∧ TySide E tm st'.store s' ∧ s'.regs = s.regs ∧ s'.world = s.world ∧
            StopB oi rest ∧ BrL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) ∧
            (∀ x, x ∉ writesOf (i :: xs) → s'.vals[x]? = s.vals[x]?) ∧
            (∀ x, x ∈ writesOf (pushBack oi rest) → x ∈ writesOf (i :: xs)) := by
        intro h hk
        rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
        refine ⟨g0, hs0, rfl, rfl, hk, ⟨hbi, hbr'⟩, ?_, fun _ _ => rfl, fun _ h => h⟩
        unfold FlowSem.AllTy; exact ⟨hti, hty'', htyi⟩
      rcases brI_cases hbi with hsc | ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl, hbt, hbe⟩
      · have hloc : isLocal i = true := isLocal_of_scalar hsc
        split at h
        · next c t e => exact absurd rfl (scalar_not_ite hsc (c := c) (t := t) (e := e))
        · next c l => exact absurd rfl (scalar_not_brIf hsc (c := c) (l := l))
        · next c w ar d => exact absurd rfl (scalar_not_switch hsc (c := c) (w := w) (ar := ar) (d := d))
        · simp only [hloc, ↓reduceIte] at h
          ok_step h as s1 st2 h2
          obtain ⟨g2, hs2, hr2⟩ := exec1_ip hsc g0.inv hs0 hti h2
          obtain ⟨hfr, -, hwor⟩ := exec1_frame hsc h2
          obtain ⟨g', hs', hr', hw', hstop, hb', ht', hfr', hwr'⟩ := ih hbr' hty'' g2.inv hs2 h
          refine ⟨(g0.trans g2).trans g', hs', by rw [hr', hr2], by rw [hw', hwor], hstop, hb', ht',
            fun x hx => ?_, fun x hx => ?_⟩
          · simp only [writesOf, List.mem_append, not_or] at hx
            rw [hfr' x hx.2, hfr x hx.1]
          · simp only [writesOf, List.mem_append]; exact Or.inr (hwr' x hx)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inl ⟨vs, rfl⟩)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inl ⟨r, k, rfl⟩))
      · simp only at h
        obtain ⟨vw, htc⟩ := hti
        split at h
        · split at h
          · next k hk =>
            ok_step h as cf st1' h1'
            rw [ok_read] at h1'; obtain ⟨hcf, hs1'⟩ := h1'
            rw [hcf, hs1', hlin k] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            ok_step h as ct st2 h2
            obtain ⟨g2, l2, -⟩ := use_ip g0.inv hs0 htc h2
            ok_step h as dc st3 h3
            rw [RO.decideCond s ct cfg st2 dc st3 h3] at h
            split at h
            · next v =>
              ok_step h as str st4 h4
              rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
              ok_step h as u st5 h5
              obtain ⟨hs5, hn5, -⟩ := note_spec h5
              have g5 : Grown E st st5 := (g0.trans g2).trans (Grown.same g2.inv hs5 hn5)
              obtain ⟨g', hs', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
                ih (xs := (if v = true then t else e) ++ xs) (BrL.append (by split <;> assumption) hbr')
                  (allTy_append (by split <;> first | exact htyi.1 | exact htyi.2) hty'') g5.inv
                  (hs.prefix g5.pre) h
              exact ⟨g5.trans g', hs', hr', hw', hstop, hb', ht',
                fun x hx => hfr' x (fun hm => hx (writes_arm hm)), fun x hx => writes_arm (hwr' x hx)⟩
            · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
              simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
              refine ⟨g0.trans g2, hs0.prefix g2.pre, rfl, rfl, Or.inr (Or.inr ⟨c, t, e, rfl⟩),
                ⟨⟨hbt, hbe⟩, hbr'⟩, ?_, fun _ _ => rfl, fun _ h => h⟩
              unfold FlowSem.AllTy; exact ⟨⟨vw, htc⟩, hty'', htyi⟩
          · ok_step h as ct st2 h2
            obtain ⟨g2, l2, -⟩ := use_ip g0.inv hs0 htc h2
            ok_step h as dc st3 h3
            rw [RO.decideCond s ct cfg st2 dc st3 h3] at h
            split at h
            · next v =>
              ok_step h as str st4 h4
              rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
              ok_step h as u st5 h5
              obtain ⟨hs5, hn5, -⟩ := note_spec h5
              have g5 : Grown E st st5 := (g0.trans g2).trans (Grown.same g2.inv hs5 hn5)
              obtain ⟨g', hs', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
                ih (xs := (if v = true then t else e) ++ xs) (BrL.append (by split <;> assumption) hbr')
                  (allTy_append (by split <;> first | exact htyi.1 | exact htyi.2) hty'') g5.inv
                  (hs.prefix g5.pre) h
              exact ⟨g5.trans g', hs', hr', hw', hstop, hb', ht',
                fun x hx => hfr' x (fun hm => hx (writes_arm hm)), fun x hx => writes_arm (hwr' x hx)⟩
            · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
              simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
              refine ⟨g0.trans g2, hs0.prefix g2.pre, rfl, rfl, Or.inr (Or.inr ⟨c, t, e, rfl⟩),
                ⟨⟨hbt, hbe⟩, hbr'⟩, ?_, fun _ _ => rfl, fun _ h => h⟩
              unfold FlowSem.AllTy; exact ⟨⟨vw, htc⟩, hty'', htyi⟩
        · ok_step h as ct st2 h2
          obtain ⟨g2, l2, -⟩ := use_ip g0.inv hs0 htc h2
          ok_step h as dc st3 h3
          rw [RO.decideCond s ct cfg st2 dc st3 h3] at h
          split at h
          · next v =>
            ok_step h as str st4 h4
            rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
            ok_step h as u st5 h5
            obtain ⟨hs5, hn5, -⟩ := note_spec h5
            have g5 : Grown E st st5 := (g0.trans g2).trans (Grown.same g2.inv hs5 hn5)
            obtain ⟨g', hs', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
              ih (xs := (if v = true then t else e) ++ xs) (BrL.append (by split <;> assumption) hbr')
                (allTy_append (by split <;> first | exact htyi.1 | exact htyi.2) hty'') g5.inv
                (hs.prefix g5.pre) h
            exact ⟨g5.trans g', hs', hr', hw', hstop, hb', ht',
              fun x hx => hfr' x (fun hm => hx (writes_arm hm)), fun x hx => writes_arm (hwr' x hx)⟩
          · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
            simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
            refine ⟨g0.trans g2, hs0.prefix g2.pre, rfl, rfl, Or.inr (Or.inr ⟨c, t, e, rfl⟩),
              ⟨⟨hbt, hbe⟩, hbr'⟩, ?_, fun _ _ => rfl, fun _ h => h⟩
            unfold FlowSem.AllTy; exact ⟨⟨vw, htc⟩, hty'', htyi⟩

theorem eraseStep_keep (paths : List Side) (y x : LocalId) (s : Side) (h : y ≠ x) :
    (eraseStep paths y s).vals[x]? = s.vals[x]? := by
  unfold eraseStep; simp only; split
  · rfl
  · simp only [treeMap_getElem?_erase, h, ↓reduceIte]

theorem foldl_eraseStep_keep (paths : List Side) (x : LocalId) :
    ∀ (ws : List LocalId) (s0 : Side), x ∉ ws →
      (ws.foldl (fun s y => eraseStep paths y s) s0).vals[x]? = s0.vals[x]? := by
  intro ws
  induction ws with
  | nil => intro s0 _; rfl
  | cons y ws ih =>
    intro s0 hx
    simp only [List.foldl_cons]
    simp only [List.mem_cons, not_or] at hx
    rw [ih _ hx.2, eraseStep_keep paths y x s0 (fun he => hx.1 he.symm)]

/-- A local no path of a join writes keeps the binding it had (on every path). -/
theorem joinSide_frame {cfg : Cfg} {st st' : St} {side j : Nat} {base : Side}
    {paths : List Side} {p0 : Side} {rest : List Side} {keys written : List LocalId} {s' : Side}
    (hp0 : paths = p0 :: rest)
    (hunw : ∀ x, x ∉ written → ∀ q ∈ paths, q.vals[x]? = p0.vals[x]?)
    (h : Ok (joinSide side j base paths keys written) cfg st s' st') :
    ∀ x, x ∉ written → s'.vals[x]? = p0.vals[x]? := by
  have hfirst : paths.head! = p0 := by rw [hp0]; rfl
  unfold joinSide at h
  simp only at h
  ok_step h as s1 st1 h1
  obtain ⟨hs1, rfl⟩ := ok_forIn_pure (eraseStep paths) (fun x s cfg st r st' hb => by
      split at hb
      · next hc => rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb; simp only [eraseStep, hc, ↓reduceIte]; trivial
      · next hc =>
        rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb; simp only [eraseStep, hc]; trivial) h1
  rw [hs1] at h
  have hk1 : ∀ x, x ∉ written → (written.foldl (fun s x => eraseStep paths x s)
      { vals := paths.head!.vals, regs := base.regs, world := base.world, rng := base.rng,
        truth := base.truth, rel := base.rel }).vals[x]? = p0.vals[x]? := by
    intro x hx; rw [foldl_eraseStep_keep paths x _ _ hx, hfirst]
  generalize written.foldl (fun s x => eraseStep paths x s)
    { vals := paths.head!.vals, regs := base.regs, world := base.world, rng := base.rng,
      truth := base.truth, rel := base.rel } = S1 at hk1 h
  ok_step h as s2 st2 h2
  have hk2 : ∀ x, x ∉ written → s2.vals[x]? = p0.vals[x]? :=
    ok_forIn_inv (fun (sc : Side) (_ : St) => ∀ x, x ∉ written → sc.vals[x]? = p0.vals[x]?)
      (fun y sc stc r stc' hI hb => by
        try simp only at hb
        split at hb
        · next hc =>
          have hcon : ∀ q ∈ paths, q.vals.contains y = true := by simpa using hc
          ok_step hb as vs stc1 hv
          obtain ⟨hs1', hlen, hvk⟩ := mapM_opnd_bound paths hcon hv
          rw [hs1'] at hb
          have hv0 : vs[0]? = p0.vals[y]? := by rw [hvk 0 p0 (by rw [hp0]; rfl)]
          split at hb
          · rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb
            refine ⟨_, rfl, fun x hx => ?_⟩
            simp only [Validate.bind, treeMap_getElem?_insert]
            by_cases hyx : y = x
            · subst hyx; simp only [↓reduceIte]
              rw [← hv0]; cases vs with
              | nil => simp [hp0] at hlen
              | cons v vs => rfl
            · simp only [hyx, ↓reduceIte]; exact hI x hx
          · next hne =>
            -- every path binds `y` alike unless a path writes it
            have hy : y ∈ written := by
              refine Classical.byContradiction fun hyw => ?_
              apply hne
              simp only [List.all_eq_true, beq_iff_eq]
              intro a ha
              obtain ⟨k, hk⟩ := List.getElem?_of_mem ha
              have hkp : k < paths.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
              obtain ⟨q, hq⟩ : ∃ q, paths[k]? = some q := ⟨paths[k], by simp [hkp]⟩
              have e1 := hvk k q hq
              rw [hk, hunw y hyw q (List.mem_of_getElem? hq), ← hv0] at e1
              cases vs with
              | nil => simp at ha
              | cons v vs => simp at e1 ⊢; exact e1.symm
            ok_step hb as ty stc2 hty2
            ok_step hb as t stc3 hmk
            rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb
            refine ⟨_, rfl, fun x hx => ?_⟩
            simp only [Validate.bind, treeMap_getElem?_insert]
            have : y ≠ x := fun he => hx (he ▸ hy)
            simp only [this, ↓reduceIte]; exact hI x hx
        · rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb
          exact ⟨sc, rfl, hI⟩) hk1 h2
  intro x hx
  split at h
  · ok_step h as wv st3 h3
    ok_step h as rg st4 h4
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact hk2 x hx
  · ok_step h as wv st3 h3
    ok_step h as rg st4 h4
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact hk2 x hx

theorem fresh_spec {cfg : Cfg} {st st' : St} {j : Nat} (h : Ok fresh cfg st j st') :
    j = st.next ∧ st'.store = st.store ∧ st'.next = st.next + 1 := by
  unfold fresh at h; rw [ok_modifyGet] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩

theorem RO.mutWrites (side : Nat) (xs : List Inst) : RO (mutWrites side xs) := by
  unfold Validate.mutWrites
  exact RO.bind (fun _ _ _ _ h => (ok_read.mp h).2) (fun _ => RO.pure _)

theorem RO.eqTerms (what : String) (xs ys : List Nat) : RO (eqTerms what xs ys) := by
  unfold Validate.eqTerms; split
  · exact RO.pure _
  · exact RO.throw _

theorem RO.worldDiff (a b : Side) (what : String) : RO (worldDiff a b what) := by
  unfold Validate.worldDiff; split
  · exact RO.pure _
  · exact RO.bind (RO.showTerm _ _) (fun _ => RO.bind (RO.showTerm _ _) (fun _ => RO.throw _))

theorem mapM_use_ip {E : Env} {cfg : Cfg} {side : Nat} {s : Side} {tm : Std.HashMap LocalId VTy} :
    ∀ (vs : List Operand) (tys : List VTy) {st st' : St} {ts : List Nat}, Inv E st.store →
    TySide E tm st.store s → vs.length = tys.length → (∀ p ∈ vs.zip tys, FlowSem.OpTy tm p.1 p.2) →
    Ok (vs.mapM (use side s)) cfg st ts st' → Grown E st st'
  | [], _, st, st', ts, hinv, _, _, _, h => by
    rw [List.mapM_nil, ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact Grown.refl hinv
  | o :: vs, [], _, _, _, _, _, hl, _, _ => by simp at hl
  | o :: vs, ty :: tys, st, st', ts, hinv, hs, hl, hty, h => by
    rw [List.mapM_cons] at h
    ok_step h as t st1 h1
    obtain ⟨g1, -, -⟩ := use_ip hinv hs (hty (o, ty) (by simp)) h1
    ok_step h as ts' st2 h2
    have g2 := mapM_use_ip vs tys g1.inv (hs.prefix g1.pre) (by simpa using hl)
      (fun p hp => hty p (by simp [hp])) h2
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact g1.trans g2

/-- What a walk keeps about a side without a run: its locals hold terms of their types, and it
has no buffers and the memory it started with (the fragment has no memory instructions). -/
def SideOk (E : Env) (tm : Std.HashMap LocalId VTy) (S : Store) (w : Nat) (s : Side) : Prop :=
  TySide E tm S s ∧ s.regs = ∅ ∧ s.world = w

theorem SideOk.prefix {E : Env} {tm : Std.HashMap LocalId VTy} {S S' : Store} {w : Nat} {s : Side}
    (h : SideOk E tm S w s) (hp : Prefix S.nodes S'.nodes) : SideOk E tm S' w s :=
  ⟨h.1.prefix hp, h.2.1, h.2.2⟩

theorem mem_dedup_aux (xs : List Nat) :
    ∀ (seen : Std.HashSet Nat) (out : Array Nat),
      (∀ y, seen.contains y = true ↔ y ∈ out.toList) →
      ∀ y, y ∈ (xs.foldl (fun (seen, out) x => if seen.contains x then (seen, out) else (seen.insert x, out.push x))
        (seen, out)).2.toList ↔ y ∈ out.toList ∨ y ∈ xs := by
  induction xs with
  | nil => intro seen out _ y; simp
  | cons x xs ih =>
    intro seen out hso y
    simp only [List.foldl_cons]
    by_cases hx : seen.contains x = true
    · simp only [hx, ↓reduceIte]
      rw [ih seen out hso y]
      have hxm : x ∈ out.toList := (hso x).mp hx
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem x h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl hxm
          · exact Or.inr h'
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      have hso' : ∀ z, (seen.insert x).contains z = true ↔ z ∈ (out.push x).toList := by
        intro z
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hso z, Array.toList_push, List.mem_append, List.mem_singleton]
        constructor
        · rintro (rfl | h); exact Or.inr rfl; exact Or.inl h
        · rintro (h | rfl); exact Or.inr h; exact Or.inl rfl
      rw [ih (seen.insert x) (out.push x) hso' y, Array.toList_push, List.mem_append, List.mem_singleton]
      simp only [List.mem_cons]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (h | (rfl | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h

theorem mem_dedup (xs : List Nat) (y : Nat) : y ∈ dedup xs ↔ y ∈ xs := by
  unfold dedup
  rw [mem_dedup_aux xs {} #[] (by intro z; simp) y]
  simp

/-- `joinPaths` on the paths of a branch, without a run (the paths agree on what they do not
write). -/
theorem joinPaths_ip {E : Env} {cfg : Cfg} {st st' : St} {pre : Side × Side}
    {paths : List (Side × Side)} {kIn kOut wIn wOut : List LocalId} {r : Option (Side × Side)}
    {tm0 tm1 : Std.HashMap LocalId VTy} {w : Nat}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1)
    (hinv : Inv E st.store) (hfr : Fresh st.store st.next)
    (hok : ∀ p ∈ paths, SideOk E tm0 st.store w p.1 ∧ SideOk E tm1 st.store w p.2)
    (hun0 : ∀ x, x ∉ wIn → ∀ p ∈ paths, ∀ q ∈ paths, p.1.vals[x]? = q.1.vals[x]?)
    (hun1 : ∀ x, x ∉ wOut → ∀ p ∈ paths, ∀ q ∈ paths, p.2.vals[x]? = q.2.vals[x]?)
    (h : Ok (joinPaths pre paths kIn kOut wIn wOut) cfg st r st') :
    Grown E st st' ∧ Fresh st'.store st'.next ∧ ∀ a b, r = some (a, b) →
      SideOk E tm0 st'.store w a ∧ SideOk E tm1 st'.store w b ∧
      (∀ x, x ∉ wIn → ∀ p ∈ paths, a.vals[x]? = p.1.vals[x]?) ∧
      (∀ x, x ∉ wOut → ∀ p ∈ paths, b.vals[x]? = p.2.vals[x]?) := by
  unfold joinPaths at h
  split at h
  · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grown.refl hinv, hfr, fun _ _ h => by cases h⟩
  · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨Grown.refl hinv, hfr, fun a b hab => ?_⟩
    cases hab
    obtain ⟨h1, h2⟩ := hok _ (List.mem_singleton_self _)
    refine ⟨h1, h2, fun x _ p hp => ?_, fun x _ p hp => ?_⟩ <;>
      (rw [List.mem_singleton] at hp; subst hp; rfl)
  · next hne1 hne2 =>
    obtain ⟨p0, rest, hp0⟩ := List.exists_cons_of_ne_nil (fun he => hne1 he)
    have hp0m : p0 ∈ paths := by rw [hp0]; exact List.mem_cons_self ..
    ok_step h as j st1 h1
    obtain ⟨rfl, hs1, hn1⟩ := fresh_spec h1
    have hinv1 : Inv E st1.store := by rw [hs1]; exact hinv
    have hfr1 : Fresh st1.store st1.next := by rw [hs1, hn1]; exact hfr.mono (Nat.le_succ _)
    have hj : st.next < st1.next := by rw [hn1]; exact Nat.lt_succ_self _
    ok_step h as a st2 h2
    obtain ⟨ga, ta, ra, wa, -, -, -, -⟩ := joinSide_spec (h := h2) (p0 := p0.1)
      (rest := rest.map (·.1)) (by rw [hp0]; rfl) htm0 hinv1 hj hfr1
      (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := (hok p hp).1.1; rw [hs1]; exact this)
      (hok p0 hp0m).1.2.1
      (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact (hok p hp).1.2.2)
      (fun x hx q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hun0 x hx p hp p0 hp0m)
    have fa := joinSide_frame (h := h2) (p0 := p0.1) (rest := rest.map (·.1)) (by rw [hp0]; rfl)
      (fun x hx q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hun0 x hx p hp p0 hp0m)
    ok_step h as b st3 h3
    obtain ⟨gb, tb, rb, wb, -, -, -, -⟩ := joinSide_spec (h := h3) (p0 := p0.2)
      (rest := rest.map (·.2)) (by rw [hp0]; rfl) htm1 ga.inv (Nat.lt_of_lt_of_le hj ga.next)
      (ga.fresh hfr1)
      (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := (hok p hp).2.1
        exact this.prefix (by have := ga.pre; rw [hs1] at this; exact this))
      (hok p0 hp0m).2.2.1
      (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact (hok p hp).2.2.2)
      (fun x hx q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hun1 x hx p hp p0 hp0m)
    have fb := joinSide_frame (h := h3) (p0 := p0.2) (rest := rest.map (·.2)) (by rw [hp0]; rfl)
      (fun x hx q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hun1 x hx p hp p0 hp0m)
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    have g1 : Grown E st st1 :=
      ⟨hinv1, by rw [hs1]; exact Prefix.refl _, fun _ => hfr1, by rw [hn1]; exact Nat.le_succ _⟩
    refine ⟨(g1.trans ga).trans gb, gb.fresh (ga.fresh hfr1), fun a' b' hab => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    exact ⟨⟨ta.prefix gb.pre, ra, wa⟩, ⟨tb, rb, wb⟩,
      fun x hx p hp => by rw [fa x hx, hun0 x hx p0 hp0m p hp],
      fun x hx p hp => by rw [fb x hx, hun1 x hx p0 hp0m p hp]⟩

theorem advance_ip {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    (hlin : ∀ k, cfg.linSites.contains k = false) {st st' : St} {side : Nat} {xs : List Inst}
    {s s' : Side} {oi : Option Inst} {rest : List Inst}
    (hbr : BrL xs) (hty : FlowSem.AllTy tm results xs) (hinv : Inv E st.store)
    (hs : TySide E tm st.store s) (h : Ok (advance side xs s) cfg st (oi, rest, s') st') :
    Grown E st st' ∧ TySide E tm st'.store s' ∧ s'.regs = s.regs ∧ s'.world = s.world ∧
      StopB oi rest ∧ BrL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) ∧
      (∀ x, x ∉ writesOf xs → s'.vals[x]? = s.vals[x]?) ∧
      (∀ x, x ∈ writesOf (pushBack oi rest) → x ∈ writesOf xs) := by
  unfold advance at h
  ok_step h as c st1 h1
  rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
  exact advanceF_ip hlin _ hbr hty hinv hs h

theorem joinPathsLazy_ip {E : Env} {cfg : Cfg} {st st' : St} {pre : Side × Side}
    {paths : List (Side × Side)} {bIn bOut : List Inst} {r : Option (Side × Side)}
    {tm0 tm1 : Std.HashMap LocalId VTy} {w : Nat}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1)
    (hinv : Inv E st.store) (hfr : Fresh st.store st.next)
    (hok : ∀ p ∈ paths, SideOk E tm0 st.store w p.1 ∧ SideOk E tm1 st.store w p.2)
    (hun0 : ∀ x, x ∉ writesOf bIn → ∀ p ∈ paths, ∀ q ∈ paths, p.1.vals[x]? = q.1.vals[x]?)
    (hun1 : ∀ x, x ∉ writesOf bOut → ∀ p ∈ paths, ∀ q ∈ paths, p.2.vals[x]? = q.2.vals[x]?)
    (h : Ok (joinPathsLazy pre paths bIn bOut) cfg st r st') :
    Grown E st st' ∧ Fresh st'.store st'.next ∧ ∀ a b, r = some (a, b) →
      SideOk E tm0 st'.store w a ∧ SideOk E tm1 st'.store w b ∧
      (∀ x, x ∉ writesOf bIn → ∀ p ∈ paths, a.vals[x]? = p.1.vals[x]?) ∧
      (∀ x, x ∉ writesOf bOut → ∀ p ∈ paths, b.vals[x]? = p.2.vals[x]?) := by
  unfold joinPathsLazy at h
  split at h
  · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grown.refl hinv, hfr, fun _ _ h => by cases h⟩
  · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨Grown.refl hinv, hfr, fun a b hab => ?_⟩
    cases hab
    obtain ⟨h1, h2⟩ := hok _ (List.mem_singleton_self _)
    refine ⟨h1, h2, fun x _ p hp => ?_, fun x _ p hp => ?_⟩ <;>
      (rw [List.mem_singleton] at hp; subst hp; rfl)
  · ok_step h as cf st1 h1
    rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨g, fr, hr⟩ := joinPaths_ip htm0 htm1 hinv hfr hok
      (fun x hx => hun0 x (fun hm => hx ((mem_dedup _ _).mpr hm)))
      (fun x hx => hun1 x (fun hm => hx ((mem_dedup _ _).mpr hm))) h
    refine ⟨g, fr, fun a b hab => ?_⟩
    obtain ⟨sa, sb, fa, fb⟩ := hr a b hab
    exact ⟨sa, sb, fun x hx => fa x (fun hm => hx ((mem_dedup _ _).mp hm)),
      fun x hx => fb x (fun hm => hx ((mem_dedup _ _).mp hm))⟩

theorem joinPathsLazy_nonempty {cfg : Cfg} {st st' : St} {pre : Side × Side}
    {paths : List (Side × Side)} {bIn bOut : List Inst} {a b : Side}
    (h : Ok (joinPathsLazy pre paths bIn bOut) cfg st (some (a, b)) st') :
    ∃ p, p ∈ paths := by
  cases paths with
  | nil => unfold joinPathsLazy at h; simp only at h; rw [ok_pure] at h; cases h.1
  | cons p ps => exact ⟨p, by simp⟩

theorem walk_ip {E : Env} {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy}
    {w : Nat} (hlin : ∀ k, cfg.linSites.contains k = false) (htm0 : cfg.ty[0]! = tm0)
    (htm1 : cfg.ty[1]! = tm1) :
    ∀ (fuel : Nat) {st st' : St} {xs ys : List Inst} {a b : Side} {res : Option (Side × Side)},
    BrL xs → BrL ys → FlowSem.AllTy tm0 results xs → FlowSem.AllTy tm1 results ys →
    Inv E st.store → Fresh st.store st.next → SideOk E tm0 st.store w a →
    SideOk E tm1 st.store w b → Ok (walk fuel xs ys a b) cfg st res st' →
    Grown E st st' ∧ Fresh st'.store st'.next ∧ ∀ a' b', res = some (a', b') →
      SideOk E tm0 st'.store w a' ∧ SideOk E tm1 st'.store w b' ∧
      (∀ x, x ∉ writesOf xs → a'.vals[x]? = a.vals[x]?) ∧
      (∀ x, x ∉ writesOf ys → b'.vals[x]? = b.vals[x]?) := by
  intro fuel
  induction fuel with
  | zero => intro st st' xs ys a b res _ _ _ _ _ _ _ _ h; rw [walk.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel ih =>
    intro st st' xs ys a b res hbx hby htx hty hinv hfr ha hb h
    rw [walk.eq_def] at h
    simp only at h
    ok_step h as pa st1 h1
    obtain ⟨ia, xs', a1⟩ := pa
    obtain ⟨g1, ta1, ra1, wa1, hst1, hbx1, htx1, fra1, wra1⟩ := advance_ip hlin hbx htx hinv ha.1 h1
    simp only at h
    ok_step h as g st1' hg
    obtain ⟨hst, hgs, -⟩ := removedGuard_spec hg
    rw [hst] at h
    -- no site was removed
    obtain rfl : g = none := by
      cases g with
      | none => rfl
      | some kc => obtain ⟨-, -, hk⟩ := hgs kc.1 kc.2 rfl; rw [hlin] at hk; cases hk
    simp only at h
    ok_step h as pb st2 h2
    obtain ⟨ib, ys', b1⟩ := pb
    obtain ⟨g2, tb1, rb1, wb1, hst2, hby1, hty1, frb1, wrb1⟩ := advance_ip hlin hby hty g1.inv
      (hb.1.prefix g1.pre) h2
    simp only at h
    have g12 := g1.trans g2
    have hfr2 := g12.fresh hfr
    have sa1 : SideOk E tm0 st2.store w a1 := ⟨ta1.prefix g2.pre, by rw [ra1]; exact ha.2.1, by rw [wa1]; exact ha.2.2⟩
    have sb1 : SideOk E tm1 st2.store w b1 := ⟨tb1, by rw [rb1]; exact hb.2.1, by rw [wb1]; exact hb.2.2⟩
    -- the throws of the dispatch: no successful run
    have thrown : ∀ {α β : Type} {x : M α} {e : α → String} {k : Unit → M β} {s0 b' st''},
        ¬ Ok (x >>= fun d => throw (e d) >>= k) cfg s0 b' st'' := by
      intro α β x e k s0 b' st'' hh
      ok_step hh as d st3 h3
      exact not_ok_throw_bind hh
    have thrown2 : ∀ {α γ β : Type} {x : M α} {y : M γ} {e : α → γ → String} {k : Unit → M β}
        {s0 b' st''}, ¬ Ok (x >>= fun d1 => y >>= fun d2 => throw (e d1 d2) >>= k) cfg s0 b' st'' := by
      intro α γ β x y e k s0 b' st'' hh
      ok_step hh as d st3 h3
      ok_step hh as d' st4 h4
      exact not_ok_throw_bind hh
    -- a return on both sides: the checks only read; the operands may add constants
    have rets : ∀ (vs vs' : List Operand) (xs'' ys'' : List Inst),
        FlowSem.AllTy tm0 results (Inst.ret vs :: xs'') → FlowSem.AllTy tm1 results (Inst.ret vs' :: ys'') →
        Ok (do
          let ta ← vs.mapM (use 0 a1)
          noEscape a1 ta "a return"
          noEscape b1 ta "a return"
          let tb ← vs'.mapM (use 1 b1)
          eqTerms "returned values" ta tb
          worldDiff a1 b1 "at a return"
          pure none) cfg st2 res st' →
        Grown E st st' ∧ Fresh st'.store st'.next ∧ ∀ a' b', res = some (a', b') →
          SideOk E tm0 st'.store w a' ∧ SideOk E tm1 st'.store w b' ∧
          (∀ x, x ∉ writesOf xs → a'.vals[x]? = a.vals[x]?) ∧
          (∀ x, x ∉ writesOf ys → b'.vals[x]? = b.vals[x]?) := by
      intro vs vs' xs'' ys'' hta htb hh
      unfold FlowSem.AllTy at hta htb
      obtain ⟨⟨hla, hza⟩, -, -⟩ := hta
      obtain ⟨⟨hlb, hzb⟩, -, -⟩ := htb
      ok_step hh as ta st3 h3
      have g3 := mapM_use_ip vs results g12.inv sa1.1 hla hza h3
      ok_step hh as u st4 h4
      rw [RO.noEscape a1 ta "a return" cfg st3 u st4 h4] at hh
      ok_step hh as u st5 h5
      rw [RO.noEscape b1 ta "a return" cfg st3 u st5 h5] at hh
      ok_step hh as tb st6 h6
      have g6 := mapM_use_ip vs' results g3.inv (sb1.1.prefix g3.pre) hlb hzb h6
      ok_step hh as u st7 h7
      rw [RO.eqTerms _ ta tb cfg st6 u st7 h7] at hh
      ok_step hh as u st8 h8
      rw [RO.worldDiff a1 b1 _ cfg st6 u st8 h8] at hh
      rw [ok_pure] at hh; obtain ⟨rfl, rfl⟩ := hh
      exact ⟨g12.trans (g3.trans g6), (g3.trans g6).fresh hfr2, fun _ _ h => by cases h⟩
    cases ia with
    | none =>
      simp only [StopB] at hst1; subst hst1
      cases ib with
      | none =>
        simp only [StopB] at hst2; subst hst2
        simp only at h
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨g12, hfr2, fun a' b' hab => by
          simp only [Option.some.injEq, Prod.mk.injEq] at hab; obtain ⟨rfl, rfl⟩ := hab
          exact ⟨sa1, sb1, fra1, frb1⟩⟩
      | some j =>
        rcases hst2 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl⟩ <;> simp only at h <;>
          exact absurd h thrown
    | some i =>
      rcases hst1 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl⟩
      · cases ib with
        | none => (try simp only at h); exact absurd h thrown
        | some j =>
          rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
          · exact rets vs vs' xs' ys' htx1 hty1 h
          · exact absurd h thrown2
          · exact absurd h thrown2
      · cases ib with
        | none => (try simp only at h); exact absurd h thrown
        | some j =>
          rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
          · exact absurd h thrown2
          · split at h
            · split at h
              · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
                exact ⟨g12, hfr2, fun _ _ h => by cases h⟩
              · exact absurd h not_ok_throw_bind
            · exact absurd h not_ok_throw_bind
          · exact absurd h thrown2
      · cases ib with
        | none => (try simp only at h); exact absurd h thrown
        | some j =>
          rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
          · exact absurd h thrown2
          · exact absurd h thrown2
          · try simp only at h
            unfold FlowSem.AllTy at htx1 hty1
            obtain ⟨⟨vw, htc⟩, htx', htt, hte⟩ := htx1
            obtain ⟨⟨vw', htc'⟩, hty', htt', hte'⟩ := hty1
            obtain ⟨⟨hbt, hbe⟩, hbx'⟩ := hbx1
            obtain ⟨⟨hbt', hbe'⟩, hby'⟩ := hby1
            ok_step h as ca st3 h3
            obtain ⟨g3, l3, -⟩ := use_ip g12.inv sa1.1 htc h3
            ok_step h as cb st4 h4
            obtain ⟨g4, l4, -⟩ := use_ip g3.inv (sb1.1.prefix g3.pre) htc' h4
            have g34 := g3.trans g4
            have l3' : ca < st4.store.nodes.size := Nat.lt_of_lt_of_le l3 g4.pre.1
            have hfr4 := g34.fresh hfr2
            split at h
            · ok_step h as aT st5 h5
              obtain ⟨hs5, hv5, hr5, hw5, -⟩ := assumeCond_spec g4.inv l3' h5
              rw [hs5] at h
              ok_step h as bt st6 h6
              obtain ⟨hs6, hv6, hr6, hw6, -⟩ := assumeCond_spec g4.inv l3' h6
              rw [hs6] at h
              have sat : SideOk E tm0 st4.store w aT := ⟨fun x t' hx => by rw [hv5] at hx; exact (sa1.1.prefix g34.pre) x t' hx,
                by rw [hr5]; exact sa1.2.1, by rw [hw5]; exact sa1.2.2⟩
              have sbt : SideOk E tm1 st4.store w bt := ⟨fun x t' hx => by rw [hv6] at hx; exact (sb1.1.prefix g34.pre) x t' hx,
                by rw [hr6]; exact sb1.2.1, by rw [hw6]; exact sb1.2.2⟩
              ok_step h as pt st7 h7
              obtain ⟨g7, hfr7, hpt⟩ := ih hbt hbt' htt htt' g4.inv hfr4 sat sbt h7
              ok_step h as ae st8 h8
              obtain ⟨hs8, hv8, hr8, hw8, -⟩ := assumeCond_spec g7.inv (Nat.lt_of_lt_of_le l3' g7.pre.1) h8
              rw [hs8] at h
              ok_step h as be st9 h9
              obtain ⟨hs9, hv9, hr9, hw9, -⟩ := assumeCond_spec g7.inv (Nat.lt_of_lt_of_le l3' g7.pre.1) h9
              rw [hs9] at h
              have sae : SideOk E tm0 st7.store w ae := ⟨fun x t' hx => by rw [hv8] at hx; exact (sa1.1.prefix (g34.trans g7).pre) x t' hx,
                by rw [hr8]; exact sa1.2.1, by rw [hw8]; exact sa1.2.2⟩
              have sbe : SideOk E tm1 st7.store w be := ⟨fun x t' hx => by rw [hv9] at hx; exact (sb1.1.prefix (g34.trans g7).pre) x t' hx,
                by rw [hr9]; exact sb1.2.1, by rw [hw9]; exact sb1.2.2⟩
              ok_step h as pe st10 h10
              obtain ⟨g10, hfr10, hpe⟩ := ih hbe hbe' hte hte' g7.inv hfr7 sae sbe h10
              ok_step h as jr st13 h13
              rw [joinPathsLazy2_eq] at h13
              -- the paths that fall through, each from the branch's state
              have hpaths : ∀ p ∈ [pt, pe].filterMap id, (SideOk E tm0 st10.store w p.1 ∧ SideOk E tm1 st10.store w p.2) ∧
                  (∀ x, x ∉ writesOf (t ++ e) → p.1.vals[x]? = a1.vals[x]?) ∧
                  (∀ x, x ∉ writesOf (t' ++ e') → p.2.vals[x]? = b1.vals[x]?) := by
                intro p hp
                simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hp
                obtain ⟨q, hq, hqp⟩ := hp
                rcases hq with rfl | rfl
                · obtain ⟨sa, sb, fa, fb⟩ := hpt p.1 p.2 hqp
                  refine ⟨⟨sa.prefix g10.pre, sb.prefix g10.pre⟩, fun x hx => ?_, fun x hx => ?_⟩
                  · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.1, hv5]
                  · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.1, hv6]
                · obtain ⟨sa, sb, fa, fb⟩ := hpe p.1 p.2 hqp
                  refine ⟨⟨sa, sb⟩, fun x hx => ?_, fun x hx => ?_⟩
                  · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.2, hv8]
                  · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.2, hv9]
              obtain ⟨g13, hfr13, hjr⟩ := joinPathsLazy_ip htm0 htm1 g10.inv hfr10
                (fun p hp => (hpaths p hp).1)
                (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx]) h13
              have gall : Grown E st st13 := (((g12.trans g34).trans g7).trans g10).trans g13
              rcases jr with _ | ⟨a2, b2⟩
              · simp only at h
                rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
                exact ⟨gall, hfr13, fun _ _ h => by cases h⟩
              · simp only at h
                obtain ⟨sa2, sb2, fa2, fb2⟩ := hjr a2 b2 rfl
                obtain ⟨g', hfr', hres⟩ := ih hbx' hby' htx' hty' g13.inv hfr13 sa2 sb2 h
                refine ⟨gall.trans g', hfr', fun a' b' hab => ?_⟩
                obtain ⟨sa', sb', fa', fb'⟩ := hres a' b' hab
                -- some path fell through
                obtain ⟨p, hp⟩ : ∃ p, p ∈ [pt, pe].filterMap id := joinPathsLazy_nonempty h13
                refine ⟨sa', sb', fun x hx => ?_, fun x hx => ?_⟩
                · have hx' : x ∉ writesOf (Inst.ite c t e :: xs') := fun hm => hx (wra1 x hm)
                  simp only [writesOf, writesOfI, List.mem_append, not_or] at hx'
                  have hte : x ∉ writesOf (t ++ e) := by rw [writesOf_append, List.mem_append]; exact fun hh => hh.elim hx'.1.1 hx'.1.2
                  rw [fa' x hx'.2, fa2 x hte p hp, (hpaths p hp).2.1 x hte, fra1 x hx]
                · have hx' : x ∉ writesOf (Inst.ite c' t' e' :: ys') := fun hm => hx (wrb1 x hm)
                  simp only [writesOf, writesOfI, List.mem_append, not_or] at hx'
                  have hte : x ∉ writesOf (t' ++ e') := by rw [writesOf_append, List.mem_append]; exact fun hh => hh.elim hx'.1.1 hx'.1.2
                  rw [fb' x hx'.2, fb2 x hte p hp, (hpaths p hp).2.2 x hte, frb1 x hx]
            · exact absurd h thrown2

theorem TySide.congr {E E' : Env} {tm : Std.HashMap LocalId VTy} {S : Store} {s : Side}
    (h : TySide E tm S s) (he : ∀ i, val E' S.nodes i = val E S.nodes i) : TySide E' tm S s :=
  fun x t hx => by obtain ⟨h1, h2⟩ := h x t hx; exact ⟨h1, by rw [he]; exact h2⟩

/-- `E'` gives the nodes of `S` the values `E` does. -/
def Agrees (E E' : Env) (S : Store) : Prop := ∀ i, val E' S.nodes i = val E S.nodes i

theorem Agrees.prefix {E E' : Env} {S S' : Store} (h : Agrees E E' S') (hp : Prefix S.nodes S'.nodes) :
    Agrees E E' S := fun i => by
  rcases Nat.lt_or_ge i S.nodes.size with hi | hi
  · rw [← val_prefix E' hp i hi, ← val_prefix E hp i hi]; exact h i
  · -- beyond the graph both are 0
    have hn : S.nodes[i]? = none := Array.getElem?_eq_none hi
    rw [val, val, hn]

theorem Agrees.trans {E E1 E2 : Env} {S : Store} (h1 : Agrees E E1 S) (h2 : Agrees E1 E2 S) :
    Agrees E E2 S := fun i => (h2 i).trans (h1 i)

/-- The input's run of a branch's list: the arm its condition picks, then the rest. -/
theorem reach_ite_split {c : Operand} {t e rest : List Inst} {σ : FlowSem.State} {v : Nat}
    {o : FlowSem.Out} (hc : FlowSem.opnd σ c = some v) (h : FlowSem.Reach (Inst.ite c t e :: rest) σ o) :
    ∃ r, FlowSem.Reach (if v ≠ 0 then t else e) σ r ∧
      ((∃ σ', r = .next σ' ∧ FlowSem.Reach rest σ' o) ∨ (FlowSem.Stops r ∧ r = o)) :=
  FlowSem.reach_append.mp ((FlowSem.reach_ite hc).mp h)

theorem reach_ite_join {c : Operand} {t e rest : List Inst} {σ : FlowSem.State} {v : Nat}
    {o : FlowSem.Out} (hc : FlowSem.opnd σ c = some v) (r : FlowSem.Out)
    (hr : FlowSem.Reach (if v ≠ 0 then t else e) σ r)
    (h : (∃ σ', r = .next σ' ∧ FlowSem.Reach rest σ' o) ∨ (FlowSem.Stops r ∧ r = o)) :
    FlowSem.Reach (Inst.ite c t e :: rest) σ o :=
  (FlowSem.reach_ite hc).mpr (FlowSem.reach_append.mpr ⟨r, hr, h⟩)

theorem outMatch_stops {o o' : FlowSem.Out} (h : OutMatch o o') (hs : FlowSem.Stops o) : FlowSem.Stops o' := by
  cases o <;> cases o' <;> simp_all [OutMatch, FlowSem.Stops]

theorem reach_nil {σ : FlowSem.State} {o : FlowSem.Out} (h : FlowSem.Reach [] σ o) : o = .next σ := by
  obtain ⟨N, hN, ho⟩ := h
  cases N with
  | zero => simp [FlowSem.exec] at hN; exact absurd hN.symm ho
  | succ N => simp [FlowSem.exec] at hN; exact hN.symm

theorem reach_nil' (σ : FlowSem.State) : FlowSem.Reach [] σ (.next σ) := ⟨1, rfl, by simp⟩

theorem reach_ret {vs : List Operand} {rest : List Inst} {σ : FlowSem.State} {o : FlowSem.Out} :
    FlowSem.Reach (Inst.ret vs :: rest) σ o ↔
      ∃ vals, vs.mapM (FlowSem.opnd σ) = some vals ∧ o = .ret vals σ := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [FlowSem.exec] at hN; exact absurd hN.symm ho
    | succ N =>
      simp only [FlowSem.exec] at hN
      cases hv : vs.mapM (FlowSem.opnd σ) with
      | none => rw [hv] at hN; exact absurd hN.symm ho
      | some vals => rw [hv] at hN; exact ⟨vals, rfl, hN.symm⟩
  · rintro ⟨vals, hv, rfl⟩
    exact ⟨1, by simp [FlowSem.exec, hv], by simp⟩

theorem reach_trap {r : TrapReason} {k : Nat} {rest : List Inst} {σ : FlowSem.State} {o : FlowSem.Out} :
    FlowSem.Reach (Inst.trap r k :: rest) σ o ↔ o = .trap r σ := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [FlowSem.exec] at hN; exact absurd hN.symm ho
    | succ N => simp only [FlowSem.exec] at hN; exact hN.symm
  · rintro rfl; exact ⟨1, rfl, by simp⟩

theorem advance_br {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    {strict : Bool} (hlin : ∀ k, cfg.linSites.contains k = false) {st st' : St} {side : Nat}
    {xs : List Inst} {s s' : Side} {oi : Option Inst} {rest : List Inst} {σ : FlowSem.State}
    (hbr : BrL xs) (hty' : FlowSem.AllTy tm results xs) (hinv : Inv E st.store)
    (hp : PathOK E st.store s) (hrel : SideRel E st.store s σ strict) (hty : TyEnv tm σ)
    (h : Ok (advance side xs s) cfg st (oi, rest, s') st') :
    ∃ σ', (∀ o, FlowSem.Reach xs σ o ↔ FlowSem.Reach (pushBack oi rest) σ' o) ∧
      Stepped E tm st st' s' σ' strict ∧ s'.regs = s.regs ∧ s'.world = s.world ∧ StopB oi rest ∧
      BrL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) := by
  unfold advance at h
  ok_step h as c st1 h1
  rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨σ', h1, h2, h3, h4, h5, h6, h7, -⟩ := advanceF_br hlin _ hbr hty' hinv hp hrel hty h
  exact ⟨σ', h1, h2, h3, h4, h5, h6, h7⟩

/-- The relation a walk leaves between the two sides and their runs when both fall through. -/
structure After (E : Env) (tm0 tm1 : Std.HashMap LocalId VTy) (S : Store) (w : Nat)
    (a b : Side) (σ1 σ2 : FlowSem.State) (strict : Bool) : Prop where
  pa : PathOK E S a
  pb : PathOK E S b
  ra : SideRel E S a σ1 strict
  rb : SideRel E S b σ2 strict
  ta : TyEnv tm0 σ1
  tb : TyEnv tm1 σ2
  ga : a.regs = ∅
  gb : b.regs = ∅
  wa : a.world = w
  wb : b.world = w

theorem SideRel.of_joined {E : Env} {S : Store} {p s : Side} {σ : FlowSem.State}
    (hj : JoinedAs E S p s) (hp : SideRel E S p σ false) : SideRel E S s σ false where
  vals x t hx := by
    obtain ⟨tk, h1, h2, h3⟩ := hj x t hx
    exact ⟨h2, by rw [h3]; exact (hp.vals x tk h1).2⟩
  unb h := by cases h

theorem PathOK.of_fields {E : Env} {S : Store} {s s' : Side} (h : PathOK E S s)
    (h1 : s'.rng = s.rng) (h2 : s'.truth = s.truth) (h3 : s'.rel = s.rel) : PathOK E S s' where
  rng t r ht := h.rng t r (by rw [← h1]; exact ht)
  truth t v ht := h.truth t v (by rw [← h2]; exact ht)
  rel a p hm := h.rel a p (by simp only [facts] at hm ⊢; rw [← h3]; exact hm)

theorem Agrees.setPick {E : Env} {S : Store} {n : Nat} (hf : Fresh S n) (k : Nat) :
    Agrees E (E.setPick n k) S := hf.setPick E k

theorem Agrees.setLval {E : Env} {S : Store} {n : Nat} (hf : Fresh S n) (f : Nat → Nat → Nat) :
    Agrees E (E.setLval n f) S := hf.setLval E f

theorem Agrees.refl (E : Env) (S : Store) : Agrees E E S := fun _ => rfl

theorem SideRel.of_vals {E : Env} {S : Store} {s s' : Side} {σ : FlowSem.State}
    (h : SideRel E S s σ false) (hv : s'.vals = s.vals) : SideRel E S s' σ false :=
  ⟨fun x t hx => h.vals x t (by rw [← hv]; exact hx), fun h => by cases h⟩

theorem TySide.of_vals {E : Env} {tm : Std.HashMap LocalId VTy} {S : Store} {s s' : Side}
    (h : TySide E tm S s) (hv : s'.vals = s.vals) : TySide E tm S s' :=
  fun x t hx => h x t (by rw [← hv]; exact hx)

/-- The join of a branch on the path the run took (at index `k` of the paths): with the
join's choice set to `k`, the joined sides describe the run. -/
theorem join_live {E1 : Env} {cfg : Cfg} {st st' : St} {a1 b1 : Side}
    {paths : List (Side × Side)} {kIn kOut wIn wOut : List LocalId} {a2 b2 : Side}
    {tm0 tm1 : Std.HashMap LocalId VTy} {w : Nat} {k : Nat} {aL bL : Side} {σ1 σ2 : FlowSem.State}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1)
    (hinv : Inv E1 st.store) (hfr : Fresh st.store st.next)
    (hk : paths[k]? = some (aL, bL))
    (hok : ∀ p ∈ paths, SideOk E1 tm0 st.store w p.1 ∧ SideOk E1 tm1 st.store w p.2)
    (hun0 : ∀ x, x ∉ wIn → ∀ p ∈ paths, ∀ q ∈ paths, p.1.vals[x]? = q.1.vals[x]?)
    (hun1 : ∀ x, x ∉ wOut → ∀ p ∈ paths, ∀ q ∈ paths, p.2.vals[x]? = q.2.vals[x]?)
    (hra : SideRel E1 st.store aL σ1 false) (hrb : SideRel E1 st.store bL σ2 false)
    (hta : TyEnv tm0 σ1) (htb : TyEnv tm1 σ2)
    (hpL : PathOK E1 st.store aL) (hpR : PathOK E1 st.store bL)
    (hpa : PathOK E1 st.store a1) (hpb : PathOK E1 st.store b1)
    (h : Ok (joinPaths (a1, b1) paths kIn kOut wIn wOut) cfg st (some (a2, b2)) st') :
    ∃ E2, Agrees E1 E2 st.store ∧ Inv E2 st'.store ∧ Fresh st'.store st'.next ∧
      After E2 tm0 tm1 st'.store w a2 b2 σ1 σ2 false ∧ E2.lval = E1.lval := by
  have hLm : (aL, bL) ∈ paths := List.mem_of_getElem? hk
  unfold joinPaths at h
  split at h
  · rw [ok_pure] at h; cases h.1
  · rw [ok_pure] at h; obtain ⟨hab, rfl⟩ := h
    simp only [Option.some.injEq] at hab
    rename_i p
    have : p = (aL, bL) := by simpa using List.mem_singleton.mp hLm |>.symm
    subst this
    simp only [Prod.mk.injEq] at hab; obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨⟨-, ga, wa⟩, ⟨-, gb, wb⟩⟩ := hok _ hLm
    exact ⟨E1, Agrees.refl _ _, hinv, hfr, ⟨hpL, hpR, hra, hrb, hta, htb, ga, gb, wa, wb⟩, rfl⟩
  · next hne1 hne2 =>
    obtain ⟨p0, rest, hp0⟩ := List.exists_cons_of_ne_nil (fun he => hne1 he)
    have hp0m : p0 ∈ paths := by rw [hp0]; exact List.mem_cons_self ..
    ok_step h as j st1 h1
    obtain ⟨rfl, hs1, hn1⟩ := fresh_spec h1
    -- the run took path `k` at this join
    let E2 := E1.setPick st.next k
    have hag : Agrees E1 E2 st.store := Agrees.setPick hfr k
    have hinv2 : Inv E2 st1.store := by rw [hs1]; exact hinv.congr hag
    have hfr1 : Fresh st1.store st1.next := by rw [hs1, hn1]; exact hfr.mono (Nat.le_succ _)
    have hj : st.next < st1.next := by rw [hn1]; exact Nat.lt_succ_self _
    have hok2 : ∀ p ∈ paths, SideOk E2 tm0 st1.store w p.1 ∧ SideOk E2 tm1 st1.store w p.2 := by
      intro p hp; rw [hs1]
      obtain ⟨⟨t1, g1, w1⟩, ⟨t2, g2, w2⟩⟩ := hok p hp
      exact ⟨⟨t1.congr hag, g1, w1⟩, ⟨t2.congr hag, g2, w2⟩⟩
    ok_step h as a st2 h2
    obtain ⟨ga, ta, rega, wora, rnga, trua, rela, jla⟩ := joinSide_spec (h := h2) (p0 := p0.1)
      (rest := rest.map (·.1)) (by rw [hp0]; rfl) htm0 hinv2 hj hfr1
      (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact (hok2 p hp).1.1)
      (hok2 p0 hp0m).1.2.1
      (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact (hok2 p hp).1.2.2)
      (fun x hx q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hun0 x hx p hp p0 hp0m)
    ok_step h as b st3 h3
    obtain ⟨gb, tb, regb, worb, rngb, trub, relb, jlb⟩ := joinSide_spec (h := h3) (p0 := p0.2)
      (rest := rest.map (·.2)) (by rw [hp0]; rfl) htm1 ga.inv (Nat.lt_of_lt_of_le hj ga.next)
      (ga.fresh hfr1)
      (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact (hok2 p hp).2.1.prefix ga.pre)
      (hok2 p0 hp0m).2.2.1
      (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact (hok2 p hp).2.2.2)
      (fun x hx q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hun1 x hx p hp p0 hp0m)
    rw [ok_pure] at h; obtain ⟨hab, rfl⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at hab; obtain ⟨rfl, rfl⟩ := hab
    have hpick : E2.pick st.next = k := by simp [E2, Env.setPick]
    have hk1 : (paths.map (·.1))[k]? = some aL := by simp [hk]
    have hk2 : (paths.map (·.2))[k]? = some bL := by simp [hk]
    have p01 : Prefix st.store.nodes st1.store.nodes := by rw [hs1]; exact Prefix.refl _
    have p03 : Prefix st.store.nodes _ := (p01.trans ga.pre).trans gb.pre
    have tyL : ∀ (x tk : Nat), aL.vals[x]? = some tk → tk < st2.store.nodes.size := fun x tk hx =>
      ((hok2 _ hLm).1.1.prefix ga.pre x tk hx).1
    refine ⟨E2, hag, gb.inv, gb.fresh (ga.fresh hfr1), ⟨?_, ?_, ?_, ?_, hta, htb, rega, regb, wora, worb⟩, rfl⟩
    · exact ((hpa.congr hag).prefix p03).of_fields rnga trua rela
    · exact ((hpb.congr hag).prefix p03).of_fields rngb trub relb
    · exact SideRel.of_joined ((jla k aL hk1 hpick).prefix gb.pre tyL) ((hra.congr hag).prefix p03)
    · exact SideRel.of_joined (jlb k bL hk2 hpick) ((hrb.congr hag).prefix p03)

theorem joinPathsLazy_live {E1 : Env} {cfg : Cfg} {st st' : St} {a1 b1 : Side}
    {paths : List (Side × Side)} {bIn bOut : List Inst} {a2 b2 aL bL : Side}
    {tm0 tm1 : Std.HashMap LocalId VTy} {w k : Nat} {σ1 σ2 : FlowSem.State}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1)
    (hinv : Inv E1 st.store) (hfr : Fresh st.store st.next)
    (hk : paths[k]? = some (aL, bL))
    (hok : ∀ p ∈ paths, SideOk E1 tm0 st.store w p.1 ∧ SideOk E1 tm1 st.store w p.2)
    (hun0 : ∀ x, x ∉ writesOf bIn → ∀ p ∈ paths, ∀ q ∈ paths, p.1.vals[x]? = q.1.vals[x]?)
    (hun1 : ∀ x, x ∉ writesOf bOut → ∀ p ∈ paths, ∀ q ∈ paths, p.2.vals[x]? = q.2.vals[x]?)
    (hra : SideRel E1 st.store aL σ1 false) (hrb : SideRel E1 st.store bL σ2 false)
    (hta : TyEnv tm0 σ1) (htb : TyEnv tm1 σ2)
    (hpL : PathOK E1 st.store aL) (hpR : PathOK E1 st.store bL)
    (hpa : PathOK E1 st.store a1) (hpb : PathOK E1 st.store b1)
    (h : Ok (joinPathsLazy (a1, b1) paths bIn bOut) cfg st (some (a2, b2)) st') :
    ∃ E2, Agrees E1 E2 st.store ∧ Inv E2 st'.store ∧ Fresh st'.store st'.next ∧
      After E2 tm0 tm1 st'.store w a2 b2 σ1 σ2 false ∧ E2.lval = E1.lval := by
  have hLm : (aL, bL) ∈ paths := List.mem_of_getElem? hk
  unfold joinPathsLazy at h
  split at h
  · rw [ok_pure] at h; cases h.1
  · rw [ok_pure] at h; obtain ⟨hab, rfl⟩ := h
    simp only [Option.some.injEq] at hab
    rename_i p
    have : p = (aL, bL) := by simpa using List.mem_singleton.mp hLm |>.symm
    subst this
    simp only [Prod.mk.injEq] at hab; obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨⟨-, ga, wa⟩, ⟨-, gb, wb⟩⟩ := hok _ hLm
    exact ⟨E1, Agrees.refl _ _, hinv, hfr, ⟨hpL, hpR, hra, hrb, hta, htb, ga, gb, wa, wb⟩, rfl⟩
  · ok_step h as cf st1 h1
    rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
    exact join_live htm0 htm1 hinv hfr hk hok
      (fun x hx => hun0 x (fun hm => hx ((mem_dedup _ _).mpr hm)))
      (fun x hx => hun1 x (fun hm => hx ((mem_dedup _ _).mpr hm)))
      hra hrb hta htb hpL hpR hpa hpb h

theorem walk_br {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy} {w : Nat}
    (hlin : ∀ k, cfg.linSites.contains k = false) (htm0 : cfg.ty[0]! = tm0)
    (htm1 : cfg.ty[1]! = tm1) :
    ∀ (fuel : Nat) {E : Env} {st st' : St} {xs ys : List Inst} {a b : Side}
      {res : Option (Side × Side)} {σ1 σ2 : FlowSem.State},
    BrL xs → BrL ys → FlowSem.AllTy tm0 results xs → FlowSem.AllTy tm1 results ys →
    Inv E st.store → Fresh st.store st.next → After E tm0 tm1 st.store w a b σ1 σ2 false →
    Ok (walk fuel xs ys a b) cfg st res st' →
    ∀ o, FlowSem.Reach xs σ1 o → ∃ o', FlowSem.Reach ys σ2 o' ∧ OutMatch o o' ∧
      ∀ σ1', o = .next σ1' → ∃ σ2' a' b' E', o' = .next σ2' ∧ res = some (a', b') ∧
        Agrees E E' st.store ∧ After E' tm0 tm1 st'.store w a' b' σ1' σ2' false := by
  intro fuel
  induction fuel with
  | zero =>
    intro E st st' xs ys a b res σ1 σ2 _ _ _ _ _ _ _ h
    rw [walk.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel ih =>
    intro E st st' xs ys a b res σ1 σ2 hbx hby htx hty hinv hfr hab h o ho
    -- the run-free facts of the whole walk
    obtain ⟨gw, hfrw, -⟩ := walk_ip (E := E) (w := w) hlin htm0 htm1 (fuel + 1) hbx hby htx hty hinv hfr
      ⟨TySide.of_rel hab.ra hab.ta, hab.ga, hab.wa⟩ ⟨TySide.of_rel hab.rb hab.tb, hab.gb, hab.wb⟩ h
    rw [walk.eq_def] at h
    simp only at h
    ok_step h as pa st1 h1
    obtain ⟨ia, xs', a1⟩ := pa
    obtain ⟨σ1', hre1, hs1, hra1, hwa1, hst1, hbx1, htx1⟩ := advance_br hlin hbx htx hinv hab.pa hab.ra hab.ta h1
    simp only at h
    ok_step h as g st1' hg
    obtain ⟨hst, hgs, -⟩ := removedGuard_spec hg
    rw [hst] at h
    -- no site was removed
    obtain rfl : g = none := by
      cases g with
      | none => rfl
      | some kc => obtain ⟨-, -, hk⟩ := hgs kc.1 kc.2 rfl; rw [hlin] at hk; cases hk
    simp only at h
    ok_step h as pb st2 h2
    obtain ⟨ib, ys', b1⟩ := pb
    obtain ⟨σ2', hre2, hs2, hrb1, hwb1, hst2, hby1, hty1⟩ := advance_br hlin hby hty hs1.inv
      (hab.pb.prefix hs1.pre) (hab.rb.prefix hs1.pre) hab.tb h2
    simp only at h
    have ho1 := (hre1 o).mp ho
    have thrown : ∀ {α β : Type} {x : M α} {e : α → String} {k : Unit → M β} {s0 b' st''},
        ¬ Ok (x >>= fun d => throw (e d) >>= k) cfg s0 b' st'' := by
      intro α β x e k s0 b' st'' hh
      ok_step hh as d st3 h3
      exact not_ok_throw_bind hh
    have thrown2 : ∀ {α γ β : Type} {x : M α} {y : M γ} {e : α → γ → String} {k : Unit → M β}
        {s0 b' st''}, ¬ Ok (x >>= fun d1 => y >>= fun d2 => throw (e d1 d2) >>= k) cfg s0 b' st'' := by
      intro α γ β x y e k s0 b' st'' hh
      ok_step hh as d st3 h3
      ok_step hh as d' st4 h4
      exact not_ok_throw_bind hh
    have hs12 := hs1.trans (Stepped.refl hs1.inv hs1.path hs1.rel hs1.ty)
    clear hs12
    cases ia with
    | none =>
      simp only [StopB] at hst1; subst hst1
      cases ib with
      | none =>
        simp only [StopB] at hst2; subst hst2
        simp only at h
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        have e1 := reach_nil ho1; subst e1
        refine ⟨.next σ2', (hre2 _).mpr (reach_nil' _), trivial, fun σ1'' he => ?_⟩
        cases he
        refine ⟨σ2', a1, b1, E, rfl, rfl, fun _ => rfl, ?_⟩
        exact ⟨hs1.path.prefix hs2.pre, hs2.path, hs1.rel.prefix hs2.pre, hs2.rel, hs1.ty, hs2.ty,
          by rw [hra1]; exact hab.ga, by rw [hrb1]; exact hab.gb, by rw [hwa1]; exact hab.wa,
          by rw [hwb1]; exact hab.wb⟩
      | some j =>
        rcases hst2 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl⟩ <;> simp only at h <;>
          exact absurd h thrown
    | some i =>
      rcases hst1 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl⟩
      · cases ib with
        | none => (try simp only at h); exact absurd h thrown
        | some j =>
          rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
          · -- both return: the same terms, so the same values
            obtain ⟨vals, hv, rfl⟩ := reach_ret.mp ho1
            ok_step h as ta st3 h3
            obtain ⟨vals1, hv1, i3, p3, e3, l3⟩ := mapM_use_spec (side := 0) vs hs2.inv
              (hs1.rel.prefix hs2.pre) h3
            rw [hv] at hv1; cases hv1
            ok_step h as u st4 h4
            rw [RO.noEscape a1 ta "a return" cfg st3 u st4 h4] at h
            ok_step h as u st5 h5
            rw [RO.noEscape b1 ta "a return" cfg st3 u st5 h5] at h
            ok_step h as tb st6 h6
            obtain ⟨vals2, hv2, i6, p6, e6, l6⟩ := mapM_use_spec (side := 1) vs' i3
              (hs2.rel.prefix p3) h6
            ok_step h as u st7 h7
            unfold eqTerms at h7
            split at h7
            · next heq =>
              have heq : ta = tb := by simpa using heq
              subst heq
              have hvv : vals = vals2 := by
                rw [← e6, ← e3]
                exact List.map_congr_left (fun t ht => (val_prefix E p6 t (l3 t ht)).symm)
              subst hvv
              refine ⟨.ret vals σ2', (hre2 _).mpr (reach_ret.mpr ⟨vals, hv2, rfl⟩), rfl, fun _ he => ?_⟩
              cases he
            · exact absurd h7 not_ok_throw
          · exact absurd h thrown2
          · exact absurd h thrown2
      · cases ib with
        | none => (try simp only at h); exact absurd h thrown
        | some j =>
          rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
          · exact absurd h thrown2
          · -- both trap: the same reason
            have e1 := reach_trap.mp ho1; subst e1
            split at h
            · next hr =>
              have hr : r = r' := trapReason_eq_of_beq hr
              subst hr
              refine ⟨.trap r σ2', (hre2 _).mpr (reach_trap.mpr rfl), rfl, fun _ he => ?_⟩
              cases he
            · exact absurd h not_ok_throw_bind
          · exact absurd h thrown2
      · cases ib with
        | none => (try simp only at h); exact absurd h thrown
        | some j =>
          rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
          · exact absurd h thrown2
          · exact absurd h thrown2
          · try simp only at h
            unfold FlowSem.AllTy at htx1 hty1
            obtain ⟨⟨vw, htc⟩, htx', htt, hte⟩ := htx1
            obtain ⟨⟨vw', htc'⟩, hty', htt', hte'⟩ := hty1
            obtain ⟨⟨hbt, hbe⟩, hbx'⟩ := hbx1
            obtain ⟨⟨hbt', hbe'⟩, hby'⟩ := hby1
            ok_step h as ca st3 h3
            obtain ⟨vc, hvc, mc⟩ := use_spec hs2.inv (hs1.rel.prefix hs2.pre) h3
            ok_step h as cb st4 h4
            obtain ⟨vc', hvc', mcb⟩ := use_spec mc.inv (hs2.rel.prefix mc.pre) h4
            have p24 : Prefix st2.store.nodes st4.store.nodes := mc.pre.trans mcb.pre
            have p14 : Prefix st1.store.nodes st4.store.nodes := hs2.pre.trans p24
            have p04 : Prefix st.store.nodes st4.store.nodes := hs1.pre.trans p14
            have l3 : ca < st4.store.nodes.size := Nat.lt_of_lt_of_le mc.lt mcb.pre.1
            have vca : val E st4.store.nodes ca = vc := mc.prefix_val mcb.pre
            have hvb : vc ≤ 2 ^ 128 := by
              have := opTy_lt hs1.ty htc hvc
              have : vw.modulus ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by cases vw <;> decide)
              omega
            have inv4 : Inv E st4.store := mcb.inv
            have hfr4 : Fresh st4.store st4.next := by
              have g1 := (advance_ip hlin hbx htx hinv (TySide.of_rel hab.ra hab.ta) h1).1
              have g2 := (advance_ip hlin hby hty g1.inv ((TySide.of_rel hab.rb hab.tb).prefix g1.pre) h2).1
              have g3 := (use_ip g2.inv ((TySide.of_rel hs1.rel hs1.ty).prefix g2.pre) htc h3).1
              have g4 := (use_ip g3.inv ((TySide.of_rel hs2.rel hs2.ty).prefix g3.pre) htc' h4).1
              exact (((g1.trans g2).trans g3).trans g4).fresh hfr
            -- the sides at the branch
            have pa4 : PathOK E st4.store a1 := hs1.path.prefix p14
            have pb4 : PathOK E st4.store b1 := hs2.path.prefix p24
            have ra4 : SideRel E st4.store a1 σ1' false := hs1.rel.prefix p14
            have rb4 : SideRel E st4.store b1 σ2' false := hs2.rel.prefix p24
            have sa4 : SideOk E tm0 st4.store w a1 := ⟨TySide.of_rel ra4 hs1.ty, by rw [hra1]; exact hab.ga, by rw [hwa1]; exact hab.wa⟩
            have sb4 : SideOk E tm1 st4.store w b1 := ⟨TySide.of_rel rb4 hs2.ty, by rw [hrb1]; exact hab.gb, by rw [hwb1]; exact hab.wb⟩
            -- the arm the condition picks runs on both sides (the conditions are one term)
            split at h
            · next hcc =>
              have hceq : ca = cb := by simpa using hcc
              have hvv : vc' = vc := by rw [← mcb.eqv, ← hceq, vca]
              ok_step h as aT st5 h5
              obtain ⟨hs5, hv5, hr5, hw5, hp5⟩ := assumeCond_spec inv4 l3 h5
              rw [hs5] at h
              ok_step h as bT st6 h6
              obtain ⟨hs6, hv6, hr6, hw6, hp6⟩ := assumeCond_spec inv4 l3 h6
              rw [hs6] at h
              ok_step h as pt st7 h7
              ok_step h as aE st8 h8
              ok_step h as bE st9 h9
              ok_step h as pe st10 h10
              ok_step h as jr st13 h13
              rw [joinPathsLazy2_eq] at h13
              have saT : SideOk E tm0 st4.store w aT :=
                ⟨sa4.1.of_vals hv5, by rw [hr5]; exact sa4.2.1, by rw [hw5]; exact sa4.2.2⟩
              have sbT : SideOk E tm1 st4.store w bT :=
                ⟨sb4.1.of_vals hv6, by rw [hr6]; exact sb4.2.1, by rw [hw6]; exact sb4.2.2⟩
              obtain ⟨r, hr, hcase⟩ := reach_ite_split hvc ho1
              have post : ∀ r', FlowSem.Reach (if vc ≠ 0 then t' else e') σ2' r' → ∀ o',
                  ((∃ σ', r' = .next σ' ∧ FlowSem.Reach ys' σ' o') ∨ (FlowSem.Stops r' ∧ r' = o')) →
                  FlowSem.Reach ys σ2 o' := by
                intro r' hr' o' hc'
                exact (hre2 o').mpr (reach_ite_join hvc' r' (by rw [hvv]; exact hr') hc')
              have jr_some : ∀ (p : Side × Side) (q : Option (Side × Side)),
                  p ∈ [pt, pe].filterMap id → jr ≠ none := by
                intro p q hp hjr
                subst hjr
                unfold joinPathsLazy at h13
                split at h13
                · next he => rw [he] at hp; simp at hp
                · rw [ok_pure] at h13; cases h13.1
                · ok_step h13 as cf st14' h14'
                  unfold joinPaths at h13
                  split at h13
                  · next he => rw [he] at hp; simp at hp
                  · rw [ok_pure] at h13; cases h13.1
                  · ok_step h13 as j st14 h14
                    ok_step h13 as a2 st15 h15
                    ok_step h13 as b2 st16 h16
                    rw [ok_pure] at h13; cases h13.1
              by_cases hv0 : vc ≠ 0
              · -- the then arm runs; the else arm does not
                simp only [hv0, ne_eq, not_false_eq_true, ↓reduceIte] at hr post
                have aftT : After E tm0 tm1 st4.store w aT bT σ1' σ2' false :=
                  ⟨hp5 pa4 (by rw [vca]; simpa using hv0) (by rw [vca]; exact hvb),
                   hp6 pb4 (by rw [vca]; simpa using hv0) (by rw [vca]; exact hvb),
                   ra4.of_vals hv5, rb4.of_vals hv6, hs1.ty, hs2.ty, saT.2.1, sbT.2.1, saT.2.2, sbT.2.2⟩
                obtain ⟨r', hr', hm, hnext⟩ := ih hbt hbt' htt htt' inv4 hfr4 aftT h7 r hr
                rcases hcase with ⟨σ'', rfl, hrest⟩ | ⟨hstop, rfl⟩
                · obtain ⟨σ2'', aT', bT', E1, rfl, hpt, hag1, aft1⟩ := hnext σ'' rfl
                  subst hpt
                  have inv14 : Inv E1 st4.store := inv4.congr hag1
                  obtain ⟨g7, hfr7, hpt7⟩ := walk_ip (E := E1) (w := w) hlin htm0 htm1 fuel hbt hbt' htt htt'
                    inv14 hfr4 ⟨saT.1.congr hag1, saT.2⟩ ⟨sbT.1.congr hag1, sbT.2⟩ h7
                  obtain ⟨hs8, hv8, hr8, hw8, -⟩ := assumeCond_spec g7.inv (Nat.lt_of_lt_of_le l3 g7.pre.1) h8
                  rw [hs8] at h9
                  obtain ⟨hs9, hv9, hr9, hw9, -⟩ := assumeCond_spec g7.inv (Nat.lt_of_lt_of_le l3 g7.pre.1) h9
                  rw [hs9] at h10
                  obtain ⟨g10, hfr10, hpe10⟩ := walk_ip (E := E1) (w := w) hlin htm0 htm1 fuel hbe hbe' hte hte'
                    g7.inv hfr7
                    ⟨((sa4.1.congr hag1).prefix g7.pre).of_vals hv8, by rw [hr8]; exact sa4.2.1, by rw [hw8]; exact sa4.2.2⟩
                    ⟨((sb4.1.congr hag1).prefix g7.pre).of_vals hv9, by rw [hr9]; exact sb4.2.1, by rw [hw9]; exact sb4.2.2⟩ h10
                  have hpaths : ∀ p ∈ [some (aT', bT'), pe].filterMap id,
                      (SideOk E1 tm0 st10.store w p.1 ∧ SideOk E1 tm1 st10.store w p.2) ∧
                      (∀ x, x ∉ writesOf (t ++ e) → p.1.vals[x]? = a1.vals[x]?) ∧
                      (∀ x, x ∉ writesOf (t' ++ e') → p.2.vals[x]? = b1.vals[x]?) := by
                    intro p hp
                    simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hp
                    obtain ⟨q, hq, hqp⟩ := hp
                    rcases hq with rfl | rfl
                    · cases hqp
                      obtain ⟨sa, sb, fa, fb⟩ := hpt7 aT' bT' rfl
                      refine ⟨⟨sa.prefix g10.pre, sb.prefix g10.pre⟩, fun x hx => ?_, fun x hx => ?_⟩
                      · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.1, hv5]
                      · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.1, hv6]
                    · obtain ⟨sa, sb, fa, fb⟩ := hpe10 p.1 p.2 hqp
                      refine ⟨⟨sa, sb⟩, fun x hx => ?_, fun x hx => ?_⟩
                      · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.2, hv8]
                      · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.2, hv9]
                  obtain ⟨g13, -, -⟩ := joinPathsLazy_ip htm0 htm1 g10.inv hfr10 (fun p hp => (hpaths p hp).1)
                    (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                    (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx]) h13
                  rcases jr with _ | ⟨a2, b2⟩
                  · exact absurd rfl (jr_some (aT', bT') none (by simp))
                  · simp only at h
                    obtain ⟨E2, hag2, inv13, hfr13, aft2, -⟩ := joinPathsLazy_live (k := 0) htm0 htm1 g10.inv hfr10
                      (by simp) (fun p hp => (hpaths p hp).1)
                      (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                      (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx])
                      (aft1.ra.prefix g10.pre) (aft1.rb.prefix g10.pre) aft1.ta aft1.tb
                      (aft1.pa.prefix g10.pre) (aft1.pb.prefix g10.pre)
                      ((pa4.congr hag1).prefix (g7.pre.trans g10.pre))
                      ((pb4.congr hag1).prefix (g7.pre.trans g10.pre)) h13
                    obtain ⟨o'', hro'', hm'', hn''⟩ := ih hbx' hby' htx' hty' inv13 hfr13 aft2 h o hrest
                    refine ⟨o'', post _ hr' o'' (Or.inl ⟨σ2'', rfl, hro''⟩), hm'', fun σf he => ?_⟩
                    obtain ⟨σ2f, a', b', E', h1', h2', hagE', aftE'⟩ := hn'' σf he
                    have p0_10 : Prefix st.store.nodes st10.store.nodes := p04.trans (g7.pre.trans g10.pre)
                    exact ⟨σ2f, a', b', E', h1', h2',
                      ((hag1.prefix p04).trans (hag2.prefix p0_10)).trans (hagE'.prefix (p0_10.trans g13.pre)),
                      aftE'⟩
                · refine ⟨r', post r' hr' r' (Or.inr ⟨outMatch_stops hm hstop, rfl⟩), hm, fun σf he => ?_⟩
                  subst he; exact absurd hstop (by simp [FlowSem.Stops])
              · -- the else arm runs; the then arm does not
                have hv0' : vc = 0 := by simpa using hv0
                simp only [hv0, ↓reduceIte] at hr post
                obtain ⟨g7, hfr7, hpt7⟩ := walk_ip (E := E) (w := w) hlin htm0 htm1 fuel hbt hbt' htt htt'
                  inv4 hfr4 saT sbT h7
                have l7 : ca < st7.store.nodes.size := Nat.lt_of_lt_of_le l3 g7.pre.1
                have vca7 : val E st7.store.nodes ca = vc := by rw [val_prefix E g7.pre ca l3, vca]
                obtain ⟨hs8, hv8, hr8, hw8, hp8⟩ := assumeCond_spec g7.inv l7 h8
                rw [hs8] at h9
                obtain ⟨hs9, hv9, hr9, hw9, hp9⟩ := assumeCond_spec g7.inv l7 h9
                rw [hs9] at h10
                have aftE : After E tm0 tm1 st7.store w aE bE σ1' σ2' false :=
                  ⟨hp8 (pa4.prefix g7.pre) (by rw [vca7, hv0']; decide) (by rw [vca7]; exact hvb),
                   hp9 (pb4.prefix g7.pre) (by rw [vca7, hv0']; decide) (by rw [vca7]; exact hvb),
                   (ra4.prefix g7.pre).of_vals hv8, (rb4.prefix g7.pre).of_vals hv9, hs1.ty, hs2.ty,
                   by rw [hr8]; exact sa4.2.1, by rw [hr9]; exact sb4.2.1, by rw [hw8]; exact sa4.2.2,
                   by rw [hw9]; exact sb4.2.2⟩
                obtain ⟨r', hr', hm, hnext⟩ := ih hbe hbe' hte hte' g7.inv hfr7 aftE h10 r hr
                rcases hcase with ⟨σ'', rfl, hrest⟩ | ⟨hstop, rfl⟩
                · obtain ⟨σ2'', aE', bE', E1, rfl, hpe, hag1, aft1⟩ := hnext σ'' rfl
                  subst hpe
                  have inv17 : Inv E1 st7.store := g7.inv.congr hag1
                  obtain ⟨g10, hfr10, hpe10⟩ := walk_ip (E := E1) (w := w) hlin htm0 htm1 fuel hbe hbe' hte hte'
                    inv17 hfr7
                    ⟨(((sa4.1).prefix g7.pre).congr hag1).of_vals hv8, by rw [hr8]; exact sa4.2.1, by rw [hw8]; exact sa4.2.2⟩
                    ⟨(((sb4.1).prefix g7.pre).congr hag1).of_vals hv9, by rw [hr9]; exact sb4.2.1, by rw [hw9]; exact sb4.2.2⟩ h10
                  have hpaths : ∀ p ∈ [pt, some (aE', bE')].filterMap id,
                      (SideOk E1 tm0 st10.store w p.1 ∧ SideOk E1 tm1 st10.store w p.2) ∧
                      (∀ x, x ∉ writesOf (t ++ e) → p.1.vals[x]? = a1.vals[x]?) ∧
                      (∀ x, x ∉ writesOf (t' ++ e') → p.2.vals[x]? = b1.vals[x]?) := by
                    intro p hp
                    simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hp
                    obtain ⟨q, hq, hqp⟩ := hp
                    rcases hq with rfl | rfl
                    · obtain ⟨sa, sb, fa, fb⟩ := hpt7 p.1 p.2 hqp
                      refine ⟨⟨⟨(sa.1.congr (hag1)).prefix g10.pre, sa.2⟩, ⟨(sb.1.congr hag1).prefix g10.pre, sb.2⟩⟩,
                        fun x hx => ?_, fun x hx => ?_⟩
                      · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.1, hv5]
                      · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.1, hv6]
                    · cases hqp
                      obtain ⟨sa, sb, fa, fb⟩ := hpe10 aE' bE' rfl
                      refine ⟨⟨sa, sb⟩, fun x hx => ?_, fun x hx => ?_⟩
                      · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.2, hv8]
                      · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.2, hv9]
                  obtain ⟨g13, -, -⟩ := joinPathsLazy_ip htm0 htm1 g10.inv hfr10 (fun p hp => (hpaths p hp).1)
                    (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                    (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx]) h13
                  obtain ⟨k, hk⟩ : ∃ k, ([pt, some (aE', bE')].filterMap id)[k]? = some (aE', bE') := by
                    cases pt with
                    | none => exact ⟨0, rfl⟩
                    | some p => exact ⟨1, rfl⟩
                  rcases jr with _ | ⟨a2, b2⟩
                  · exact absurd rfl (jr_some (aE', bE') none (by simp))
                  · simp only at h
                    obtain ⟨E2, hag2, inv13, hfr13, aft2, -⟩ := joinPathsLazy_live (k := k) htm0 htm1 g10.inv hfr10
                      hk (fun p hp => (hpaths p hp).1)
                      (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                      (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx])
                      aft1.ra aft1.rb aft1.ta aft1.tb aft1.pa aft1.pb
                      (((pa4.prefix g7.pre).congr hag1).prefix g10.pre)
                      (((pb4.prefix g7.pre).congr hag1).prefix g10.pre) h13
                    obtain ⟨o'', hro'', hm'', hn''⟩ := ih hbx' hby' htx' hty' inv13 hfr13 aft2 h o hrest
                    refine ⟨o'', post _ hr' o'' (Or.inl ⟨σ2'', rfl, hro''⟩), hm'', fun σf he => ?_⟩
                    obtain ⟨σ2f, a', b', E', h1', h2', hagE', aftE'⟩ := hn'' σf he
                    have p07 : Prefix st.store.nodes st7.store.nodes := p04.trans g7.pre
                    have p0_10 : Prefix st.store.nodes st10.store.nodes := p07.trans g10.pre
                    exact ⟨σ2f, a', b', E', h1', h2',
                      ((hag1.prefix p07).trans (hag2.prefix p0_10)).trans (hagE'.prefix (p0_10.trans g13.pre)),
                      aftE'⟩
                · refine ⟨r', post r' hr' r' (Or.inr ⟨outMatch_stops hm hstop, rfl⟩), hm, fun σf he => ?_⟩
                  subst he; exact absurd hstop (by simp [FlowSem.Stops])
            · exact absurd h thrown2


/-! ## The whole function, with branches and joins -/

/-- The parameter loop of `checkFunc` adds no phi and keeps the side's buffers and memory. -/
theorem params_ip {E : Env} {cfg : Cfg} (tm : Std.HashMap LocalId VTy) :
    ∀ (ps : List LocalId) (vs : List Nat) (k0 : Nat) (a0 : Side) {st st' : St} {a : Side} {k : Nat},
    vs.length = ps.length → (∀ j, j < ps.length → E.arg (k0 + j) = vs.getD j 0) →
    (∀ p ∈ (ps.zip vs), FlowSem.TyVal (tm.get? p.1) p.2) →
    Inv E st.store →
    Ok (forIn ps (a0, k0) fun p (s : Side × Nat) => do
        let t ← mk (Node.sym s.2 (bitsOfTy (tm.get? p))) (rngOfTy (tm.get? p))
        pure (ForInStep.yield (Validate.bind s.1 p t, s.2 + 1))) cfg st (a, k) st' →
    Grown E st st' ∧ a.regs = a0.regs ∧ a.world = a0.world := by
  intro ps
  induction ps with
  | nil =>
    intro vs k0 a0 st st' a k hlen _ _ hinv h
    rw [List.forIn_nil, ok_pure] at h; obtain ⟨heq, rfl⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    exact ⟨Grown.refl hinv, rfl, rfl⟩
  | cons p ps ih =>
    intro vs k0 a0 st st' a k hlen hE hty hinv h
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.forIn_cons] at h
      ok_step h as r st1 h1
      ok_step h1 as t st2 h2
      rw [ok_pure] at h1; obtain ⟨rfl, rfl⟩ := h1
      simp only at h
      have hv : E.arg k0 = v := by simpa using hE 0 (by simp)
      have htv : FlowSem.TyVal (tm.get? p) v := hty (p, v) (by simp)
      obtain ⟨g, -, -, -⟩ := mk_grown (n := .sym k0 (bitsOfTy (tm.get? p))) hinv
        (by simp [Node.args]) (by simp only [nodeVal, hv]; exact rngOfTy_mem htv)
        (by simp [UnOk]) (by simp) h2
      obtain ⟨g', h2', h3'⟩ := ih vs (k0 + 1) _ hlen
        (fun j hj => by rw [show k0 + 1 + j = k0 + (j + 1) by omega]; simpa using hE (j + 1) (by simp; omega))
        (fun q hq => hty q (by simp [hq])) g.inv h
      exact ⟨g.trans g', h2', h3'⟩

/-- **The validator is sound on branches and joins.** When `checkFunc f g` accepts a pair of
well-typed functions made of scalar instructions, `ret`, `trap` and nested `ite` of these
(`BrL`), with no inlining (`h.module = none`) and no trap sites removed by the linear engine
(`h.linSites = []`), `g` refines `f`: every run of `f` that returns or traps is matched by a
run of `g` with the same result. -/
theorem checkFunc_sound (f g : Func) (h : Hints) (n : Checked) (hmod : h.module = none)
    (hlins : h.linSites = []) (hfx : BrL f.body) (hfy : BrL g.body)
    (hwf : FlowSem.WellTyped f) (hwg : FlowSem.WellTyped g)
    (hc : checkFunc f g h = .ok n) : FlowSem.Refines f g := by
  intro args fuel r hrun
  unfold checkFunc at hc
  rw [hmod] at hc
  simp only [pure_bind] at hc
  split at hc
  · next hsig =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hsig
    obtain ⟨hps, hres⟩ := hsig
    split at hc
    · next hpty =>
      split at hc
      · next a st heq =>
        -- the run of `f`
        simp only [FlowSem.run] at hrun
        split at hrun
        · cases hrun
        · next hargs =>
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hargs
          have hargs' := hargs
          simp only [FlowSem.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
            decide_eq_true_eq] at hargs'
          obtain ⟨hlen, htys⟩ := hargs'
          -- the walker's run: the world, the parameters, the bodies
          let E : Env := { arg := fun k => args.getD k 0 }
          have hok : Ok _ _ {} a st := heq
          ok_step hok as w st1 h1
          obtain ⟨m1, m2, m3, -, -, -, -⟩ := mk_spec (E := E) (n := .op "world" [] []) (inv_empty E)
            (by simp [Node.args]) (by simp [nodeVal, anyRng, Rng.Mem]) (by simp [UnOk]) h1
          ok_step hok as sk st2 h2
          obtain ⟨a0, k0⟩ := sk
          obtain ⟨p1, p2, p3, p4⟩ := params_spec (E := E) (FlowSem.tyMap f) f.params args 0
            { world := w } {} hlen (fun j _ => by simp [E])
            (fun q hq => htys q hq) m1 (PathOK.empty w) ⟨fun x t hx => by simp at hx,
              fun _ x _ => by simp⟩ h2
          obtain ⟨gw, -, -, -⟩ := mk_grown (E := E) (n := .op "world" [] []) (inv_empty E)
            (by simp [Node.args]) (by simp [nodeVal, anyRng, Rng.Mem]) (by simp [UnOk])
            (by simp) h1
          obtain ⟨gp, hreg, hwld⟩ := params_ip (E := E) (FlowSem.tyMap f) f.params args 0
            { world := w } hlen (fun j _ => by simp [E]) (fun q hq => htys q hq) m1 h2
          have hfr : Fresh st2.store st2.next :=
            gp.fresh (gw.fresh (fun i nd j hi _ => by simp at hi))
          ok_step hok as res st3 h3
          -- the two runs from the same state
          have hty0 : TyEnv (FlowSem.tyMap f)
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩ :=
            tyEnv_foldl _ _ _ (fun x v hx => by simp at hx) htys
          have hpty' : ∀ p ∈ f.params, (FlowSem.tyMap f).get? p = (FlowSem.tyMap g).get? p := by
            simpa [FlowSem.tyMap] using hpty
          have hty1 : TyEnv (FlowSem.tyMap g)
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩ :=
            tyEnv_foldl _ _ _ (fun x v hx => by simp at hx)
              (fun q hq => by rw [← hpty' q.1 (List.of_mem_zip hq).1]; exact htys q hq)
          have hab : After E (FlowSem.tyMap f) (FlowSem.tyMap g) st2.store w a0 a0
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩ false :=
            ⟨p3, p3, p4.loose, p4.loose, hty0, hty1, hreg, hreg, hwld, hwld⟩
          have hwalk := walk_br (results := f.results) (tm0 := FlowSem.tyMap f) (tm1 := FlowSem.tyMap g)
            (fun k => by simp [hlins]) rfl rfl
            _ hfx hfy hwf (by rw [hres]; exact hwg) p1 hfr hab h3
          -- `f`'s run ends; so does `g`'s, the same way
          have hgargs : FlowSem.argsOk g args = true := by
            simp only [FlowSem.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
              decide_eq_true_eq, ← hps]
            exact ⟨hlen, fun q hq => by rw [← hpty' q.1 (List.of_mem_zip hq).1]; exact htys q hq⟩
          revert hrun
          cases ho : FlowSem.exec fuel f.body
              { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} } with
          | err => intro hrun; cases hrun
          | br l σ' => intro hrun; cases hrun
          | ret vs σ' =>
            intro hrun; cases hrun
            obtain ⟨o', ⟨N', hN', hne⟩, hm, -⟩ := hwalk _ ⟨fuel, ho, by intro h; cases h⟩
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps, hN']
            revert hm
            cases o' <;> simp [OutMatch] <;> exact fun h => h.symm
          | trap rr σ' =>
            intro hrun; cases hrun
            obtain ⟨o', ⟨N', hN', hne⟩, hm, -⟩ := hwalk _ ⟨fuel, ho, by intro h; cases h⟩
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps, hN']
            revert hm
            cases o' <;> simp [OutMatch] <;> exact fun h => h.symm
          | next σ' =>
            intro hrun
            obtain ⟨o', ⟨N', hN', hne⟩, hm, -⟩ := hwalk _ ⟨fuel, ho, by intro h; cases h⟩
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps, hN']
            revert hm
            cases o' <;> simp [OutMatch]
            simpa [← hres] using hrun
      · cases hc
    · rw [except_throw_bind] at hc; exact absurd hc except_throw_ne_ok
  · rw [except_throw_bind] at hc; exact absurd hc except_throw_ne_ok


/-! # Blocks, branches out, assumptions and removed guards

The fragment `CfL` adds to `BrL` the structured control of `IR.lean`: `block`, `br`, `brIf`,
`assume` and the guards the linear engine removed. A branch out is a path the walker records
in `St.exits` (`addExit`); the block it leaves joins it with its fallthrough (`blockBoth`).
The proof follows the same two halves as for branches: what a walk keeps without a run
(`IPres`: the graph, the numbering of joins, the types and memory of every path it makes,
including the recorded exits, `ExitsOK`), and what it shows about the two runs (`RNres`: the
outcomes match; a fallthrough is described by the walk's result, a branch out by a recorded
exit). Both are proven for `walk` and `blockBoth` together, by induction on the fuel
(`walk_cfip`, `walk_cf`). The input's run is the input with its removed guards ruled out
(`FlowSem.dropG`), which is what the linear engine's certificate is trusted for. Ghost code of
the input that the output dropped is skipped only when it cannot be observed (`ghostPure`,
`ghost_exec`), and the locals it writes are forgotten.
-/

/-! ## Exits kept -/

/-- A step of the walker that leaves the recorded branches (`St.exits`) alone. -/
structure XK {α : Type} (x : M α) : Prop where
  run : ∀ cfg st a st', Ok x cfg st a st' → st'.exits = st.exits

theorem XK.of_ro {α} {x : M α} (h : RO x) : XK x := ⟨fun cfg st a st' hx => by rw [h cfg st a st' hx]⟩

theorem XK.bind {α β} {x : M α} {f : α → M β} (hx : XK x) (hf : ∀ a, XK (f a)) : XK (x >>= f) := by
  refine ⟨fun cfg st b st' h => ?_⟩
  ok_step h as a st1 h1
  rw [(hf a).run cfg st1 b st' h, hx.run cfg st a st1 h1]

theorem XK.pure {α} (a : α) : XK (pure a : M α) := XK.of_ro (RO.pure a)
theorem XK.throw {α} (e : String) : XK (throw e : M α) := XK.of_ro (RO.throw e)
theorem XK.get : XK (get : M St) := ⟨fun _ _ _ _ h => by rw [(ok_get.mp h).2]⟩
theorem XK.read : XK (read : M Cfg) := ⟨fun _ _ _ _ h => by rw [(ok_read.mp h).2]⟩
theorem XK.modify {f : St → St} (hf : ∀ st, (f st).exits = st.exits) : XK (modify f : M Unit) :=
  ⟨fun _ st _ _ h => by rw [ok_modify.mp h, hf]⟩
theorem XK.modifyGet {α} {f : St → α × St} (hf : ∀ st, (f st).2.exits = st.exits) :
    XK (modifyGet f : M α) := ⟨fun _ st _ _ h => by
  rw [ok_modifyGet] at h; obtain ⟨-, rfl⟩ := h; exact hf st⟩
theorem XK.ite {α} {c : Prop} [Decidable c] {x y : M α} (hx : XK x) (hy : XK y) :
    XK (if c then x else y) := by split <;> assumption

theorem XK.forIn {α σ : Type} {ts : List α} {b : σ} {f : α → σ → M (ForInStep σ)}
    (hf : ∀ t b, XK (f t b)) : XK (forIn ts b f) := by
  induction ts generalizing b with
  | nil => exact XK.pure _
  | cons t ts ih =>
    rw [List.forIn_cons]
    refine XK.bind (hf t b) (fun r => ?_)
    split
    · exact XK.pure _
    · exact ih

theorem XK.mapM {α β : Type} {f : α → M β} (hf : ∀ a, XK (f a)) : ∀ (xs : List α), XK (xs.mapM f)
  | [] => by rw [List.mapM_nil]; exact XK.pure _
  | x :: xs => by
    rw [List.mapM_cons]
    exact XK.bind (hf x) (fun _ => XK.bind (XK.mapM hf xs) (fun _ => XK.pure _))

theorem XK.mkN (n : Node) (r : Rng) : XK (Validate.mk n r) := by
  unfold Validate.mk; apply XK.modifyGet; intro st; simp only; split <;> rfl

theorem XK.fresh : XK fresh := by unfold Validate.fresh; apply XK.modifyGet; intro st; rfl
theorem XK.step : XK step := ⟨fun _ _ _ _ h => (step_spec h).2.1⟩

set_option hygiene false in
/-- Leaves of `xk`: the steps already known to keep the exits (resolved where `xk` runs). -/
local macro "xk_leaf" : tactic => `(tactic| with_reducible first
  | exact XK.pure _ | exact XK.throw _ | exact XK.get | exact XK.read
  | exact XK.mkN _ _ | exact XK.fresh | exact XK.step
  | exact XK.of_ro (RO.node _) | exact XK.of_ro (RO.srngOf _) | exact XK.of_ro (RO.immOf _)
  | exact XK.of_ro (RO.rangeOf _ _) | exact XK.of_ro (RO.decideCond _ _)
  | exact XK.of_ro (RO.regionOf _ _) | exact XK.of_ro (RO.regionPtr _ _)
  | exact XK.of_ro (RO.noEscape _ _ _) | exact XK.of_ro (RO.showTerm _ _)
  | exact XK.of_ro (RO.mutWrites _ _) | exact XK.of_ro (RO.eqTerms _ _ _)
  | exact XK.of_ro (RO.worldDiff _ _ _)
  | exact XK.mkImm _ | exact XK.noteRng _ _ _
  | exact XK.use _ _ _ | exact XK.opnd _ _ _ | exact XK.note _
  | exact XK.binT _ _ _ _ _ | exact XK.unT _ _ _ _ _ | exact XK.bindR _ _ _ _
  | exact XK.addrT _ _ _ | exact XK.mkPtr _ _ | exact XK.addrR _ _ _ | exact XK.memK _ _ _
  | exact XK.loadReg _ _ _ | exact XK.loadState _ _ _ | exact XK.copyOp _ _ _ _ _ _ _
  | exact XK.exec1 _ _ _ | exact XK.assumeCond _ _ _ | exact XK.writeOf _ | exact XK.tyOf _ _)

set_option hygiene false in
local macro "xk" : tactic => `(tactic| repeat' (first
  | xk_leaf
  | (with_reducible apply XK.bind) | (with_reducible apply XK.forIn)
  | (with_reducible apply XK.mapM) | (with_reducible apply XK.ite)
  | (with_reducible apply XK.modify; intro _; rfl) | (with_reducible apply XK.modifyGet; intro _; rfl)
  | (intro _) | split | (dsimp only)))

theorem XK.noteRng (s : Side) (t : Nat) (r : Rng) : XK (noteRng s t r) := by
  unfold Validate.noteRng; xk

theorem XK.note (msg : String) : XK (note msg) := by
  unfold Validate.note; exact XK.modify (fun _ => rfl)

theorem XK.noteRemoved (k : Nat) (s : Side) (c : Nat) (shown : String) :
    XK (noteRemoved k s c shown) := by
  unfold Validate.noteRemoved; exact XK.modify (fun _ => rfl)

theorem XK.mkImm (n : Nat) : XK (mkImm n) := by unfold Validate.mkImm; exact XK.mkN _ _

theorem XK.opnd (side : Nat) (s : Side) (o : Operand) : XK (opnd side s o) := by
  unfold Validate.opnd Validate.tyOf; xk <;> exact XK.mkImm _

theorem XK.use (side : Nat) (s : Side) (o : Operand) : XK (use side s o) := by
  unfold Validate.use; xk <;> exact XK.opnd _ _ _

theorem XK.binNode (s : Side) (op : BinOp) (w : W) (a b : Nat) : XK (binNode s op w a b) := by
  unfold Validate.binNode; xk <;> exact XK.mkImm _

theorem XK.binMul (s : Side) (op : BinOp) (w : W) (a b : Nat) : XK (binMul s op w a b) := by
  unfold Validate.binMul; xk <;> first | exact XK.binNode _ _ _ _ _ | exact XK.mkImm _

theorem XK.binAdd {rec : Side → BinOp → W → Nat → Nat → M (Nat × Rng)}
    (hrec : ∀ s op w a b, XK (rec s op w a b)) (s : Side) (w : W) (a b : Nat) (ib : Option Nat) :
    XK (binAdd rec s w a b ib) := by
  unfold Validate.binAdd; xk <;> first | exact hrec _ _ _ _ _ | exact XK.binMul _ _ _ _ _ | exact XK.mkImm _

theorem XK.binTF : ∀ (fuel : Nat) (s : Side) (op : BinOp) (w : W) (a b : Nat), XK (binTF fuel s op w a b)
  | 0, s, op, w, a, b => by rw [Validate.binTF]; exact XK.binNode _ _ _ _ _
  | fuel + 1, s, op, w, a, b => by
    rw [Validate.binTF]
    xk
    all_goals first
      | exact XK.binTF fuel _ _ _ _ _
      | exact XK.binMul _ _ _ _ _
      | exact XK.binAdd (XK.binTF fuel) _ _ _ _ _
      | exact XK.mkImm _

theorem XK.binT (s : Side) (op : BinOp) (w : W) (a b : Nat) : XK (binT s op w a b) := XK.binTF _ _ _ _ _ _

theorem XK.unT (s : Side) (k : Nat) (fw tw : W) (a : Nat) : XK (unT s k fw tw a) := by
  unfold Validate.unT; xk <;> exact XK.mkImm _

theorem XK.bindR (s : Side) (d t : Nat) (r : Rng) : XK (bindR s d t r) := by
  unfold Validate.bindR; xk <;> exact XK.noteRng _ _ _

theorem XK.tyOf (side : Nat) (x : LocalId) : XK (tyOf side x) := by unfold Validate.tyOf; xk

theorem XK.add64 (s : Side) (a b : Nat) : XK (add64 s a b) := by
  unfold Validate.add64; exact XK.bind (XK.binT _ _ _ _ _) (fun _ => XK.pure _)

theorem XK.addrT (side : Nat) (s : Side) (a : Addr) : XK (addrT side s a) := by
  unfold Validate.addrT; xk <;> exact XK.add64 _ _ _

theorem XK.mkPtr (root off : Nat) : XK (mkPtr root off) := by unfold Validate.mkPtr; xk

theorem XK.addrR (side : Nat) (s : Side) (a : Addr) : XK (addrR side s a) := by
  unfold Validate.addrR; xk

theorem XK.memK (k : Nat) (args nums : List Nat) : XK (memK k args nums) := by
  unfold Validate.memK; xk

theorem XK.writeOf (nd : Node) : XK (writeOf nd) := by unfold Validate.writeOf; xk

theorem XK.loadFound (st o : Nat) (w : W) (passed : Array Nat) (found : Option Nat) :
    XK (loadFound st o w passed found) := by
  unfold Validate.loadFound; xk

theorem XK.loadGo : ∀ (fuel st o : Nat) (w : W) (passed : Array Nat), XK (loadGo fuel st o w passed)
  | 0, st, o, w, passed => by rw [Validate.loadGo]; exact XK.loadFound _ _ _ _ _
  | fuel + 1, st, o, w, passed => by
    rw [Validate.loadGo]
    xk
    all_goals first
      | exact XK.loadFound _ _ _ _ _
      | exact XK.loadGo fuel _ _ _ _

theorem XK.loadState (st0 o : Nat) (w : W) : XK (loadState st0 o w) := XK.loadGo _ _ _ _ _

theorem XK.loadReg (r : Reg) (off : Nat) (w : W) : XK (loadReg r off w) := by
  unfold Validate.loadReg; xk

theorem XK.copyOp (side : Nat) (s : Side) (d src : Addr) (nT : Nat) (nFix : Option Nat) (k : Nat) :
    XK (copyOp side s d src nT nFix k) := by
  unfold Validate.copyOp; xk

theorem XK.exec1 (side : Nat) (i : Inst) (s : Side) : XK (exec1 side i s) := by
  unfold Validate.exec1; xk

theorem XK.assumeCond (s : Side) (c : Nat) (truth : Bool) : XK (assumeCond s c truth) := by
  unfold Validate.assumeCond; xk

theorem XK.advanceF : ∀ (fuel side : Nat) (xs : List Inst) (s : Side), XK (advanceF fuel side xs s)
  | 0, _, _, _ => by rw [Validate.advanceF.eq_def]; exact XK.throw _
  | fuel + 1, side, [], s => by rw [Validate.advanceF.eq_def]; exact XK.pure _
  | fuel + 1, side, i :: rest, s => by
    rw [Validate.advanceF.eq_def]
    dsimp only
    xk
    all_goals exact XK.advanceF fuel _ _ _

theorem XK.advance (side : Nat) (xs : List Inst) (s : Side) : XK (advance side xs s) := by
  unfold Validate.advance; xk; exact XK.advanceF _ _ _ _

theorem XK.joinSide (side j : Nat) (base : Side) (paths : List Side) (keys written : List LocalId) :
    XK (joinSide side j base paths keys written) := by
  unfold Validate.joinSide; xk

theorem XK.joinPaths (pre : Side × Side) (paths : List (Side × Side)) (kIn kOut wIn wOut : List LocalId) :
    XK (joinPaths pre paths kIn kOut wIn wOut) := by
  unfold Validate.joinPaths; xk <;> exact XK.joinSide _ _ _ _ _ _

theorem XK.joinPathsLazy (pre : Side × Side) (paths : List (Side × Side)) (bIn bOut : List Inst) :
    XK (joinPathsLazy pre paths bIn bOut) := by
  unfold Validate.joinPathsLazy; xk <;> exact XK.joinPaths _ _ _ _ _ _

theorem XK.checkLoopRel (k : LoopKeys) (a b : Side) (w : String) : XK (checkLoopRel k a b w) := by
  unfold Validate.checkLoopRel; xk

theorem XK.callRegions (side : Nat) (s : Side) (kind : CallKind) (callee : String)
    (args : List Operand) (ts : List Nat) : XK (callRegions side s kind callee args ts) := by
  unfold Validate.callRegions; xk

/-! ## The fragment with blocks, branches out and assumptions -/

mutual
/-- An instruction of the fragment with structured control: a scalar operation, `ret`,
`trap`, `br`, `brIf`, `assume`, and `ite`, `block`, and `loop` of such. -/
def CfI : Inst → Prop
  | .ite _ t e => CfL t ∧ CfL e
  | .block _ b => CfL b
  | .loop _ b => CfL b
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .mov .. | .select .. => True
  | .ret _ | .trap _ _ | .br _ | .brIf _ _ | .assume _ _ => True
  | _ => False

def CfL : List Inst → Prop
  | [] => True
  | i :: rest => CfI i ∧ CfL rest
end

theorem CfL.append : ∀ {xs ys : List Inst}, CfL xs → CfL ys → CfL (xs ++ ys)
  | [], _, _, h => h
  | _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, CfL.append h2 h⟩

theorem cfI_cases {i : Inst} (h : CfI i) : ScalarInst i ∨ (∃ vs, i = .ret vs) ∨
    (∃ r k, i = .trap r k) ∨ (∃ c t e, i = .ite c t e ∧ CfL t ∧ CfL e) ∨
    (∃ l b, i = .block l b ∧ CfL b) ∨ (∃ l b, i = .loop l b ∧ CfL b) ∨
    (∃ l, i = .br l) ∨ (∃ c l, i = .brIf c l) ∨ (∃ c o, i = .assume c o) := by
  cases i <;> simp only [CfI] at h
  all_goals first
    | exact Or.inl trivial
    | exact Or.inr (Or.inl ⟨_, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, h.1, h.2⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, h⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, h⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))))))
    | exact absurd h id

/-- Where `advance` stops on this fragment: an instruction both sides must meet (a return,
a trap, a branch it cannot decide or a guard the linear engine removed, a block, a loop,
a branch out, an assumption), or the end. -/
def StopC : Option Inst → List Inst → Prop
  | none, rest => rest = []
  | some i, _ => (∃ vs, i = .ret vs) ∨ (∃ r k, i = .trap r k) ∨ (∃ c t e, i = .ite c t e) ∨
      (∃ l b, i = .block l b) ∨ (∃ l b, i = .loop l b) ∨ (∃ l, i = .br l) ∨
      (∃ c l, i = .brIf c l) ∨ (∃ c o, i = .assume c o)

/-- The guards a side skips (the input's, at the sites the linear engine removed). -/
def ksOf (cfg : Cfg) (side : Nat) : Nat → Bool := fun k => side == 0 && cfg.linSites.contains k

theorem guardSite_ite (c : Operand) (t e : List Inst) : guardSite? (.ite c t e) = FlowSem.guardOf t e := by
  unfold guardSite? FlowSem.guardOf
  split <;> split <;> simp_all

/-- The part of `advanceF` after the guard test of an `ite`: decide the condition. -/
def iteDecide (who : String) (fuel side : Nat) (i : Inst) (c : Operand) (t e rest : List Inst) (s : Side) :
    M (Option Inst × List Inst × Side) := do
  let ct ← use side s c
  match ← decideCond s ct with
  | some v =>
    let cs := match c with | .local x => s!"%{x}" | .imm _ n => toString n
    note s!"{who}: {cs} = {← showTerm 3 ct} decided {v}"
    advanceF fuel side ((if v then t else e) ++ rest) s
  | none => return (some i, rest, s)

theorem writes_brIf {c : Operand} {l : String} {xs : List Inst} {x : LocalId} (h : x ∈ writesOf xs) :
    x ∈ writesOf (Inst.brIf c l :: xs) := by
  simp only [writesOf, writesOfI, List.nil_append]; exact h

/-- What `advanceF` keeps without a run, on this fragment. -/
def AdvIP (E : Env) (tm : Std.HashMap LocalId VTy) (results : List VTy) (st st' : St)
    (xs : List Inst) (s s' : Side) (oi : Option Inst) (rest : List Inst) : Prop :=
  Grown E st st' ∧ TySide E tm st'.store s' ∧ s'.regs = s.regs ∧ s'.world = s.world ∧
    StopC oi rest ∧ CfL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) ∧
    (∀ x, x ∉ writesOf xs → s'.vals[x]? = s.vals[x]?) ∧
    (∀ x, x ∈ writesOf (pushBack oi rest) → x ∈ writesOf xs)

theorem AdvIP.stop {E : Env} {tm : Std.HashMap LocalId VTy} {results : List VTy} {st st' : St}
    {i : Inst} {xs : List Inst} {s : Side} (g : Grown E st st') (hs : TySide E tm st'.store s)
    (hk : StopC (some i) xs) (hc : CfL (i :: xs)) (ht : FlowSem.AllTy tm results (i :: xs)) :
    AdvIP E tm results st st' (i :: xs) s s (some i) xs :=
  ⟨g, hs, rfl, rfl, hk, hc, ht, fun _ _ => rfl, fun _ h => h⟩

theorem AdvIP.pre {E : Env} {tm : Std.HashMap LocalId VTy} {results : List VTy} {st st1 st' : St}
    {xs : List Inst} {s s' : Side} {oi : Option Inst} {rest : List Inst} (g : Grown E st st1)
    (h : AdvIP E tm results st1 st' xs s s' oi rest) : AdvIP E tm results st st' xs s s' oi rest :=
  ⟨g.trans h.1, h.2⟩

theorem iteDecide_ip {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    {who : String} {fuel side : Nat} {c : Operand} {t e xs : List Inst} {s s' : Side} {oi : Option Inst}
    {rest : List Inst} {st st' : St}
    (ih : ∀ {st st' : St} {xs : List Inst} {s' : Side} {oi : Option Inst} {rest : List Inst},
      CfL xs → FlowSem.AllTy tm results xs → Inv E st.store → TySide E tm st.store s →
      Ok (advanceF fuel side xs s) cfg st (oi, rest, s') st' → AdvIP E tm results st st' xs s s' oi rest)
    (hbt : CfL t) (hbe : CfL e) (hbr : CfL xs) (htc : ∃ v, FlowSem.OpTy tm c (.bv v))
    (htt : FlowSem.AllTy tm results t) (hte : FlowSem.AllTy tm results e)
    (htx : FlowSem.AllTy tm results xs) (hinv : Inv E st.store) (hs : TySide E tm st.store s)
    (h : Ok (iteDecide who fuel side (.ite c t e) c t e xs s) cfg st (oi, rest, s') st') :
    AdvIP E tm results st st' (Inst.ite c t e :: xs) s s' oi rest := by
  unfold iteDecide at h
  obtain ⟨vw, htc⟩ := htc
  ok_step h as ct st2 h2
  obtain ⟨g2, l2, -⟩ := use_ip hinv hs htc h2
  ok_step h as dc st3 h3
  rw [RO.decideCond s ct cfg st2 dc st3 h3] at h
  split at h
  · next v =>
    ok_step h as str st4 h4
    rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
    ok_step h as u st5 h5
    obtain ⟨hs5, hn5, -⟩ := note_spec h5
    have g5 : Grown E st st5 := g2.trans (Grown.same g2.inv hs5 hn5)
    obtain ⟨g', hs', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
      ih (xs := (if v = true then t else e) ++ xs) (CfL.append (by split <;> assumption) hbr)
        (allTy_append (by split <;> assumption) htx) g5.inv (hs.prefix g5.pre) h
    exact ⟨g5.trans g', hs', hr', hw', hstop, hb', ht',
      fun x hx => hfr' x (fun hm => hx (writes_arm hm)), fun x hx => writes_arm (hwr' x hx)⟩
  · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
    refine AdvIP.stop g2 (hs.prefix g2.pre) (Or.inr (Or.inr (Or.inl ⟨c, t, e, rfl⟩)))
      ⟨⟨hbt, hbe⟩, hbr⟩ ?_
    unfold FlowSem.AllTy; exact ⟨⟨vw, htc⟩, htx, htt, hte⟩

theorem advanceF_cfip {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy} :
    ∀ (fuel : Nat) {st st' : St} {side : Nat} {xs : List Inst} {s s' : Side}
      {oi : Option Inst} {rest : List Inst},
    CfL xs → FlowSem.AllTy tm results xs → Inv E st.store → TySide E tm st.store s →
    Ok (advanceF fuel side xs s) cfg st (oi, rest, s') st' → AdvIP E tm results st st' xs s s' oi rest := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' side xs s s' oi rest _ _ _ _ h
    rw [advanceF.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel ih =>
    intro st st' side xs s s' oi rest hbr hty' hinv hs h
    cases xs with
    | nil =>
      rw [advanceF.eq_def] at h
      simp only at h
      rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨Grown.refl hinv, hs, rfl, rfl, rfl, by simp [pushBack, CfL],
        by simp [pushBack, FlowSem.AllTy], fun _ _ => rfl, fun _ h => h⟩
    | cons i xs =>
      have hbr0 := hbr
      have hty0 := hty'
      obtain ⟨hbi, hbr'⟩ := hbr
      unfold FlowSem.AllTy at hty'
      obtain ⟨hti, hty'', htyi⟩ := hty'
      rw [advanceF.eq_def] at h
      simp only at h
      ok_step h as u st1 h1
      obtain ⟨hs1, he1, hn1⟩ := step_spec h1
      have g0 : Grown E st st1 := Grown.same hinv hs1 hn1
      have hs0 : TySide E tm st1.store s := by rw [hs1]; exact hs
      have stop_here : ∀ (h : Ok (pure (some i, xs, s)) cfg st1 (oi, rest, s') st'),
          StopC (some i) xs → AdvIP E tm results st st' (i :: xs) s s' oi rest := by
        intro h hk
        rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
        exact AdvIP.stop g0 hs0 hk hbr0 hty0
      rcases cfI_cases hbi with hsc | ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl, hbt, hbe⟩ |
        ⟨l, b, rfl, hbb⟩ | ⟨l, b, rfl, hbb⟩ | ⟨l, rfl⟩ | ⟨c, l, rfl⟩ | ⟨c, org, rfl⟩
      · have hloc : isLocal i = true := isLocal_of_scalar hsc
        split at h
        · next c t e => exact absurd rfl (scalar_not_ite hsc (c := c) (t := t) (e := e))
        · next c l => exact absurd rfl (scalar_not_brIf hsc (c := c) (l := l))
        · next c w ar d => exact absurd rfl (scalar_not_switch hsc (c := c) (w := w) (ar := ar) (d := d))
        · simp only [hloc, ↓reduceIte] at h
          ok_step h as s1 st2 h2
          obtain ⟨g2, hs2, hr2⟩ := exec1_ip hsc g0.inv hs0 hti h2
          obtain ⟨hfr, -, hwor⟩ := exec1_frame hsc h2
          obtain ⟨g', hs', hr', hw', hstop, hb', ht', hfr', hwr'⟩ := ih hbr' hty'' g2.inv hs2 h
          refine ⟨(g0.trans g2).trans g', hs', by rw [hr', hr2], by rw [hw', hwor], hstop, hb', ht',
            fun x hx => ?_, fun x hx => ?_⟩
          · simp only [writesOf, List.mem_append, not_or] at hx
            rw [hfr' x hx.2, hfr x hx.1]
          · simp only [writesOf, List.mem_append]; exact Or.inr (hwr' x hx)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inl ⟨vs, rfl⟩)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inl ⟨r, k, rfl⟩))
      · -- a branch: a guard this side skips is a stop; otherwise decided or a stop
        simp only at h
        have dec : ∀ who, Ok (iteDecide who fuel side (.ite c t e) c t e xs s) cfg st1 (oi, rest, s') st' →
            AdvIP E tm results st st' (Inst.ite c t e :: xs) s s' oi rest := fun _ h =>
          AdvIP.pre g0 (iteDecide_ip ih hbt hbe hbr' hti htyi.1 htyi.2 hty'' g0.inv hs0 h)
        split at h
        · split at h
          · ok_step h as cf st1' h1'
            rw [ok_read] at h1'; obtain ⟨rfl, rfl⟩ := h1'
            split at h
            · exact stop_here h (Or.inr (Or.inr (Or.inl ⟨c, t, e, rfl⟩)))
            · exact dec "input" h
          · exact dec "input" h
        · exact dec "output" h
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, b, rfl⟩))))
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, b, rfl⟩)))))
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))
      · -- `brIf`: followed if this side decides it
        simp only at h
        obtain ⟨vw, htc⟩ := hti
        ok_step h as ct st2 h2
        obtain ⟨g2, l2, -⟩ := use_ip g0.inv hs0 htc h2
        ok_step h as dc st3 h3
        rw [RO.decideCond s ct cfg st2 dc st3 h3] at h
        split at h
        · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
          refine ⟨g0.trans g2, hs0.prefix g2.pre, rfl, rfl,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))), ⟨trivial, hbr'⟩, ?_,
            fun _ _ => rfl, fun x hx => ?_⟩
          · unfold FlowSem.AllTy; exact ⟨trivial, hty'', trivial⟩
          · simp only [pushBack, writesOf, writesOfI, List.nil_append] at hx ⊢; exact hx
        · obtain ⟨g', hs', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
            ih hbr' hty'' g2.inv (hs0.prefix g2.pre) h
          exact ⟨(g0.trans g2).trans g', hs', hr', hw', hstop, hb', ht',
            fun x hx => hfr' x (fun hm => hx (writes_brIf hm)), fun x hx => writes_brIf (hwr' x hx)⟩
        · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
          exact AdvIP.stop (g0.trans g2) (hs0.prefix g2.pre)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, l, rfl⟩))))))) hbr0 hty0
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, org, rfl⟩)))))))

/-! ### `advance` against the run -/

theorem dropGI_keep {K : Nat → Bool} {c : Operand} {t e : List Inst}
    (hk : ∀ k, FlowSem.guardOf t e = some k → K k = false) :
    FlowSem.dropGI K (.ite c t e) = .ite c (FlowSem.dropG K t) (FlowSem.dropG K e) := by
  unfold FlowSem.dropGI
  split
  · next k hg =>
    rw [hk k hg]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold FlowSem.guardOf at hg
    split at hg
    · cases hg; simp [FlowSem.dropG, FlowSem.dropGI]
    · cases hg
  · rfl

theorem dropG_cons (K : Nat → Bool) (i : Inst) (xs : List Inst) :
    FlowSem.dropG K (i :: xs) = FlowSem.dropGI K i :: FlowSem.dropG K xs := rfl

theorem dropG_ite_arm (K : Nat → Bool) (v : Bool) (t e xs : List Inst) :
    FlowSem.dropG K ((if v = true then t else e) ++ xs) =
      (if v = true then FlowSem.dropG K t else FlowSem.dropG K e) ++ FlowSem.dropG K xs := by
  rw [FlowSem.dropG_append]; cases v <;> rfl

/-- What `advanceF` keeps against the run, on this fragment (`K`: the guards the side skips;
the run is of the list with those guards ruled out). -/
def AdvRun (E : Env) (tm : Std.HashMap LocalId VTy) (results : List VTy) (K : Nat → Bool)
    (st st' : St) (xs : List Inst) (s s' : Side) (σ σ' : FlowSem.State) (oi : Option Inst)
    (rest : List Inst) : Prop :=
  (∀ o, FlowSem.Reach (FlowSem.dropG K xs) σ o ↔ FlowSem.Reach (FlowSem.dropG K (pushBack oi rest)) σ' o) ∧
    Stepped E tm st st' s' σ' false ∧ s'.regs = s.regs ∧ s'.world = s.world ∧ StopC oi rest ∧
    CfL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) ∧
    (∀ x, x ∉ writesOf xs → s'.vals[x]? = s.vals[x]?) ∧
    (∀ x, x ∈ writesOf (pushBack oi rest) → x ∈ writesOf xs)

theorem AdvRun.stop {E : Env} {tm : Std.HashMap LocalId VTy} {results : List VTy} {K : Nat → Bool}
    {st st' : St} {i : Inst} {xs : List Inst} {s : Side} {σ : FlowSem.State}
    (hs : Stepped E tm st st' s σ false) (hk : StopC (some i) xs) (hc : CfL (i :: xs))
    (ht : FlowSem.AllTy tm results (i :: xs)) :
    AdvRun E tm results K st st' (i :: xs) s s σ σ (some i) xs :=
  ⟨fun _ => Iff.rfl, hs, rfl, rfl, hk, hc, ht, fun _ _ => rfl, fun _ h => h⟩

theorem AdvRun.pre {E : Env} {tm : Std.HashMap LocalId VTy} {results : List VTy} {K : Nat → Bool}
    {st st1 st' : St} {xs : List Inst} {s s' : Side} {σ σ' : FlowSem.State} {oi : Option Inst}
    {rest : List Inst} (g : Stepped E tm st st1 s σ false)
    (h : AdvRun E tm results K st1 st' xs s s' σ σ' oi rest) :
    AdvRun E tm results K st st' xs s s' σ σ' oi rest :=
  ⟨h.1, g.trans h.2.1, h.2.2⟩

theorem iteDecide_run {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    {K : Nat → Bool} {who : String} {fuel side : Nat} {c : Operand} {t e xs : List Inst}
    {s s' : Side} {oi : Option Inst} {rest : List Inst} {st st' : St} {σ : FlowSem.State}
    (ih : ∀ {st st' : St} {xs : List Inst} {s s' : Side} {oi : Option Inst} {rest : List Inst}
      {σ : FlowSem.State},
      CfL xs → FlowSem.AllTy tm results xs → Inv E st.store → PathOK E st.store s →
      SideRel E st.store s σ false → TyEnv tm σ →
      Ok (advanceF fuel side xs s) cfg st (oi, rest, s') st' →
      ∃ σ', AdvRun E tm results K st st' xs s s' σ σ' oi rest)
    (hk : ∀ k, FlowSem.guardOf t e = some k → K k = false)
    (hbt : CfL t) (hbe : CfL e) (hbr : CfL xs) (htc : ∃ v, FlowSem.OpTy tm c (.bv v))
    (htt : FlowSem.AllTy tm results t) (hte : FlowSem.AllTy tm results e)
    (htx : FlowSem.AllTy tm results xs) (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (hrel : SideRel E st.store s σ false) (hty : TyEnv tm σ)
    (h : Ok (iteDecide who fuel side (.ite c t e) c t e xs s) cfg st (oi, rest, s') st') :
    ∃ σ', AdvRun E tm results K st st' (Inst.ite c t e :: xs) s s' σ σ' oi rest := by
  unfold iteDecide at h
  obtain ⟨vw, htc⟩ := htc
  have h0 : Stepped E tm st st s σ false := Stepped.refl hinv hp hrel hty
  ok_step h as ct st2 h2
  obtain ⟨vc, hvc, mc⟩ := use_spec hinv hrel h2
  have h2s : Stepped E tm st st2 s σ false := h0.grow mc
  ok_step h as dc st3 h3
  obtain ⟨hs3, hdc⟩ := decideCond_spec mc.inv (hp.prefix mc.pre) mc.lt h3
  rw [hs3] at h
  rw [mc.eqv] at hdc
  have hdrop : ∀ o, FlowSem.Reach (FlowSem.dropG K (Inst.ite c t e :: xs)) σ o ↔
      FlowSem.Reach ((if vc ≠ 0 then FlowSem.dropG K t else FlowSem.dropG K e) ++ FlowSem.dropG K xs) σ o := by
    intro o; rw [dropG_cons, dropGI_keep hk]; exact FlowSem.reach_ite hvc
  split at h
  · next v =>
    ok_step h as str st4 h4
    rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
    ok_step h as u st5 h5
    obtain ⟨hs5, hn5, he5⟩ := note_spec h5
    have h5s : Stepped E tm st st5 s σ false := h2s.keep hs5 he5 hn5
    have hv : (if v = true then FlowSem.dropG K t else FlowSem.dropG K e) =
        (if vc ≠ 0 then FlowSem.dropG K t else FlowSem.dropG K e) := by
      have := hdc v rfl
      cases v <;> simp at this ⊢ <;> simp [this]
    obtain ⟨σ', hre, hst', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
      ih (xs := (if v = true then t else e) ++ xs) (CfL.append (by split <;> assumption) hbr)
        (allTy_append (by split <;> assumption) htx) h5s.inv h5s.path h5s.rel h5s.ty h
    refine ⟨σ', fun o => (hdrop o).trans ?_, h5s.trans hst', hr', hw', hstop, hb', ht',
      fun x hx => hfr' x (fun hm => hx (writes_arm hm)), fun x hx => writes_arm (hwr' x hx)⟩
    rw [← hv, ← dropG_ite_arm]; exact hre o
  · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
    refine ⟨σ, AdvRun.stop h2s (Or.inr (Or.inr (Or.inl ⟨c, t, e, rfl⟩))) ⟨⟨hbt, hbe⟩, hbr⟩ ?_⟩
    unfold FlowSem.AllTy; exact ⟨⟨vw, htc⟩, htx, htt, hte⟩

theorem advanceF_cf {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy} :
    ∀ (fuel : Nat) {st st' : St} {side : Nat} {xs : List Inst} {s s' : Side}
      {oi : Option Inst} {rest : List Inst} {σ : FlowSem.State},
    CfL xs → FlowSem.AllTy tm results xs → Inv E st.store → PathOK E st.store s →
    SideRel E st.store s σ false → TyEnv tm σ →
    Ok (advanceF fuel side xs s) cfg st (oi, rest, s') st' →
    ∃ σ', AdvRun E tm results (ksOf cfg side) st st' xs s s' σ σ' oi rest := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' side xs s s' oi rest σ _ _ _ _ _ _ h
    rw [advanceF.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel ih =>
    intro st st' side xs s s' oi rest σ hbr hty' hinv hp hrel hty h
    cases xs with
    | nil =>
      rw [advanceF.eq_def] at h
      simp only at h
      rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨σ, fun o => Iff.rfl, Stepped.refl hinv hp hrel hty, rfl, rfl, rfl,
        by simp [pushBack, CfL], by simp [pushBack, FlowSem.AllTy], fun _ _ => rfl, fun _ h => h⟩
    | cons i xs =>
      have hbr0 := hbr
      have hty0 := hty'
      obtain ⟨hbi, hbr'⟩ := hbr
      unfold FlowSem.AllTy at hty'
      obtain ⟨hti, hty'', htyi⟩ := hty'
      rw [advanceF.eq_def] at h
      simp only at h
      ok_step h as u st1 h1
      obtain ⟨hs1, he1, hn1⟩ := step_spec h1
      have h0 : Stepped E tm st st1 s σ false := (Stepped.refl hinv hp hrel hty).same hs1 he1 hn1
      have stop_here : ∀ (h : Ok (pure (some i, xs, s)) cfg st1 (oi, rest, s') st'),
          StopC (some i) xs → ∃ σ', AdvRun E tm results (ksOf cfg side) st st' (i :: xs) s s' σ σ' oi rest := by
        intro h hk
        rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
        exact ⟨σ, AdvRun.stop h0 hk hbr0 hty0⟩
      rcases cfI_cases hbi with hsc | ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl, hbt, hbe⟩ |
        ⟨l, b, rfl, hbb⟩ | ⟨l, b, rfl, hbb⟩ | ⟨l, rfl⟩ | ⟨c, l, rfl⟩ | ⟨c, org, rfl⟩
      · -- a scalar instruction: `exec1`, then on
        have hloc : isLocal i = true := isLocal_of_scalar hsc
        split at h
        · next c t e => exact absurd rfl (scalar_not_ite hsc (c := c) (t := t) (e := e))
        · next c l => exact absurd rfl (scalar_not_brIf hsc (c := c) (l := l))
        · next c w ar d => exact absurd rfl (scalar_not_switch hsc (c := c) (w := w) (ar := ar) (d := d))
        · simp only [hloc, ↓reduceIte] at h
          ok_step h as s1 st2 h2
          have hinv1 : Inv E st1.store := by rw [hs1]; exact hinv
          have hp1 : PathOK E st1.store s := by rw [hs1]; exact hp
          have hrel1 : SideRel E st1.store s σ false := by rw [hs1]; exact hrel
          obtain ⟨σ1, hex, hst⟩ := exec1_spec hsc hinv1 hp1 hrel1 hty hti h2
          obtain ⟨hfr, hreg, hwor⟩ := exec1_frame hsc h2
          obtain ⟨σ', hre, hst', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
            ih hbr' hty'' hst.inv hst.path hst.rel hst.ty h
          have hdi : FlowSem.dropGI (ksOf cfg side) i = i := by
            cases i <;> simp only [ScalarInst] at hsc <;> rfl
          refine ⟨σ', fun o => ?_, (h0.trans hst).trans hst',
            by rw [hr', hreg], by rw [hw', hwor], hstop, hb', ht', fun x hx => ?_, fun x hx => ?_⟩
          · rw [dropG_cons, hdi]; exact (reach_step (fun n rest => hex n rest) o).trans (hre o)
          · simp only [writesOf, List.mem_append, not_or] at hx
            rw [hfr' x hx.2, hfr x hx.1]
          · simp only [writesOf, List.mem_append]; exact Or.inr (hwr' x hx)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inl ⟨vs, rfl⟩)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inl ⟨r, k, rfl⟩))
      · -- a branch: a guard this side skips is a stop; otherwise decided or a stop
        simp only at h
        have dec : ∀ who, (∀ k, FlowSem.guardOf t e = some k → ksOf cfg side k = false) →
            Ok (iteDecide who fuel side (.ite c t e) c t e xs s) cfg st1 (oi, rest, s') st' →
            ∃ σ', AdvRun E tm results (ksOf cfg side) st st' (Inst.ite c t e :: xs) s s' σ σ' oi rest :=
          fun _ hk h => by
            obtain ⟨σ', hσ'⟩ := iteDecide_run ih hk hbt hbe hbr' hti htyi.1 htyi.2 hty'' h0.inv h0.path
              h0.rel h0.ty h
            exact ⟨σ', hσ'.pre h0⟩
        split at h
        · next hside =>
          split at h
          · next k hgk =>
            ok_step h as cf st1' h1'
            rw [ok_read] at h1'; obtain ⟨rfl, rfl⟩ := h1'
            split at h
            · exact stop_here h (Or.inr (Or.inr (Or.inl ⟨c, t, e, rfl⟩)))
            · next hc =>
              refine dec "input" (fun k' hk' => ?_) h
              rw [← guardSite_ite c, hgk] at hk'; cases hk'
              simp only [ksOf, Bool.and_eq_false_iff]; exact Or.inr (by simpa using hc)
          · next hng =>
            refine dec "input" (fun k' hk' => ?_) h
            rw [← guardSite_ite c] at hk'; exact absurd hk' (hng k')
        · next hside =>
          refine dec "output" (fun k' _ => ?_) h
          simp only [ksOf, Bool.and_eq_false_iff]; exact Or.inl (by simpa using hside)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, b, rfl⟩))))
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, b, rfl⟩)))))
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))
      · -- `brIf`: followed if this side decides it
        simp only at h
        obtain ⟨vw, htc⟩ := hti
        ok_step h as ct st2 h2
        obtain ⟨vc, hvc, mc⟩ := use_spec h0.inv h0.rel h2
        have h2s : Stepped E tm st st2 s σ false := h0.grow mc
        ok_step h as dc st3 h3
        obtain ⟨hs3, hdc⟩ := decideCond_spec mc.inv (h0.path.prefix mc.pre) mc.lt h3
        rw [hs3] at h
        rw [mc.eqv] at hdc
        split at h
        · -- decided taken: a branch out
          rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
          have hv : vc ≠ 0 := by have := hdc true rfl; simpa using this
          refine ⟨σ, fun o => ?_, h2s, rfl, rfl,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))), ⟨trivial, hbr'⟩, ?_,
            fun _ _ => rfl, fun x hx => ?_⟩
          · simp only [pushBack, dropG_cons]
            show FlowSem.Reach (Inst.brIf c l :: _) σ o ↔ FlowSem.Reach (Inst.br l :: _) σ o
            rw [FlowSem.reach_brIf hvc, FlowSem.reach_br]
            constructor
            · rintro (⟨_, h⟩ | ⟨h0, _⟩)
              · exact h
              · exact absurd h0 hv
            · intro h; exact Or.inl ⟨hv, h⟩
          · unfold FlowSem.AllTy; exact ⟨trivial, hty'', trivial⟩
          · simp only [pushBack, writesOf, writesOfI, List.nil_append] at hx ⊢; exact hx
        · -- decided not taken
          have hv : vc = 0 := by have := hdc false rfl; simpa using this
          obtain ⟨σ', hre, hst', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
            ih hbr' hty'' h2s.inv h2s.path h2s.rel h2s.ty h
          refine ⟨σ', fun o => ?_, h2s.trans hst', hr', hw', hstop, hb', ht',
            fun x hx => hfr' x (fun hm => hx (writes_brIf hm)), fun x hx => writes_brIf (hwr' x hx)⟩
          rw [dropG_cons]
          show FlowSem.Reach (Inst.brIf c l :: _) σ o ↔ _
          rw [FlowSem.reach_brIf hvc]
          constructor
          · rintro (⟨h0, _⟩ | ⟨_, h⟩)
            · exact absurd hv h0
            · exact (hre o).mp h
          · intro h; exact Or.inr ⟨hv, (hre o).mpr h⟩
        · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
          exact ⟨σ, AdvRun.stop h2s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, l, rfl⟩)))))))
            hbr0 hty0⟩
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, org, rfl⟩)))))))

/-! ### Branches out: the recorded exits -/

/-- The paths recorded so far that branch to `l`. -/
def ex (st : St) (l : String) : Array (Side × Side) := st.exits.getD l #[]

theorem ex_of_exits {st st' : St} (h : st'.exits = st.exits) (l : String) : ex st' l = ex st l := by
  simp only [ex, h]

theorem addExit_spec {cfg : Cfg} {st st' : St} {l : String} {p : Side × Side} {u : Unit}
    (h : Ok (addExit l p) cfg st u st') :
    st'.store = st.store ∧ st'.next = st.next ∧
      ∀ l', ex st' l' = if l' = l then ex st l ++ #[p] else ex st l' := by
  unfold addExit at h; rw [ok_modify] at h; subst h
  refine ⟨rfl, rfl, fun l' => ?_⟩
  simp only [ex, Std.HashMap.getD_insert, beq_iff_eq]
  by_cases hl : l' = l
  · subst hl; simp only [↓reduceIte, true_and]; exact Array.push_eq_append
  · simp [hl, Ne.symm hl]

theorem takeExits_spec {cfg : Cfg} {st st' : St} {l : String} {es : Array (Side × Side)}
    (h : Ok (takeExits l) cfg st es st') :
    es = ex st l ∧ st'.store = st.store ∧ st'.next = st.next ∧
      ∀ l', ex st' l' = if l' = l then #[] else ex st l' := by
  unfold takeExits at h; rw [ok_modifyGet] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, fun l' => ?_⟩
  simp only [ex, Std.HashMap.getD_erase, beq_iff_eq]
  by_cases hl : l' = l
  · subst hl; simp
  · simp [hl, Ne.symm hl]

/-- Putting back the exits of an outer block of the same label (`blockBoth`, `loopRound`). -/
theorem restore_spec {cfg : Cfg} {st st' : St} {l : String} {saved : Array (Side × Side)} {u : Unit}
    (h0 : ex st l = #[])
    (h : Ok (modify fun (st : St) => if saved.isEmpty then st else { st with exits := st.exits.insert l saved } : M Unit) cfg st u st') :
    st'.store = st.store ∧ st'.next = st.next ∧ ∀ l', ex st' l' = if l' = l then saved else ex st l' := by
  rw [ok_modify] at h; subst h
  split
  · next he =>
    refine ⟨rfl, rfl, fun l' => ?_⟩
    by_cases hl : l' = l
    · subst hl; simp only [↓reduceIte, h0]; exact (Array.isEmpty_iff.mp he).symm
    · simp [hl]
  · refine ⟨rfl, rfl, fun l' => ?_⟩
    simp only [ex, Std.HashMap.getD_insert, beq_iff_eq]
    by_cases hl : l' = l
    · subst hl; simp
    · simp [hl, Ne.symm hl]

/-- `a'` agrees with `a` on every local `xs` cannot write. -/
def Frame (xs : List Inst) (a a' : Side) : Prop := ∀ x, x ∉ writesOf xs → a'.vals[x]? = a.vals[x]?

theorem Frame.refl (xs : List Inst) (a : Side) : Frame xs a a := fun _ _ => rfl

theorem Frame.trans {xs xs1 : List Inst} {a a1 a2 : Side} (h1 : Frame xs a a1) (h2 : Frame xs1 a1 a2)
    (hw : ∀ x, x ∈ writesOf xs1 → x ∈ writesOf xs) : Frame xs a a2 :=
  fun x hx => by rw [h2 x (fun hm => hx (hw x hm)), h1 x hx]

/-- What a walk of `xs`, `ys` from `a`, `b` adds to the recorded exits: paths whose sides keep
the types and the memory, and agree with the start on what the lists cannot write. -/
def ExitsOK (E : Env) (tm0 tm1 : Std.HashMap LocalId VTy) (w : Nat) (xs ys : List Inst)
    (a b : Side) (st st' : St) : Prop :=
  ∀ l, ∃ new : Array (Side × Side), ex st' l = ex st l ++ new ∧ ∀ p ∈ new,
    SideOk E tm0 st'.store w p.1 ∧ SideOk E tm1 st'.store w p.2 ∧ Frame xs a p.1 ∧ Frame ys b p.2

theorem ExitsOK.same {E : Env} {tm0 tm1 : Std.HashMap LocalId VTy} {w : Nat} {xs ys : List Inst}
    {a b : Side} {st st' : St} (h : st'.exits = st.exits) : ExitsOK E tm0 tm1 w xs ys a b st st' :=
  fun l => ⟨#[], by rw [ex_of_exits h]; simp, fun p hp => by simp at hp⟩

theorem ExitsOK.trans {E : Env} {tm0 tm1 : Std.HashMap LocalId VTy} {w : Nat}
    {xs ys xs1 ys1 : List Inst} {a b a1 b1 : Side} {st st1 st' : St}
    (h1 : ExitsOK E tm0 tm1 w xs ys a b st st1) (hp : Prefix st1.store.nodes st'.store.nodes)
    (h2 : ExitsOK E tm0 tm1 w xs1 ys1 a1 b1 st1 st')
    (fa : Frame xs a a1) (fb : Frame ys b b1)
    (wa : ∀ x, x ∈ writesOf xs1 → x ∈ writesOf xs) (wb : ∀ x, x ∈ writesOf ys1 → x ∈ writesOf ys) :
    ExitsOK E tm0 tm1 w xs ys a b st st' := by
  intro l
  obtain ⟨n1, e1, p1⟩ := h1 l
  obtain ⟨n2, e2, p2⟩ := h2 l
  refine ⟨n1 ++ n2, by rw [e2, e1, Array.append_assoc], fun p hp' => ?_⟩
  rcases Array.mem_append.mp hp' with hm | hm
  · obtain ⟨s1, s2, f1, f2⟩ := p1 p hm
    exact ⟨s1.prefix hp, s2.prefix hp, f1, f2⟩
  · obtain ⟨s1, s2, f1, f2⟩ := p2 p hm
    exact ⟨s1, s2, fa.trans f1 wa, fb.trans f2 wb⟩

/-- What a walk keeps without a run, on this fragment. -/
structure IPres (E : Env) (tm0 tm1 : Std.HashMap LocalId VTy) (w : Nat) (xs ys : List Inst)
    (a b : Side) (st st' : St) (res : Option (Side × Side)) : Prop where
  grown : Grown E st st'
  fresh : Fresh st'.store st'.next
  fall  : ∀ a' b', res = some (a', b') →
    SideOk E tm0 st'.store w a' ∧ SideOk E tm1 st'.store w b' ∧ Frame xs a a' ∧ Frame ys b b'
  exits : ExitsOK E tm0 tm1 w xs ys a b st st'

/-- A walk that goes on from a later point: what holds from there holds from here. -/
theorem IPres.cont {E : Env} {tm0 tm1 : Std.HashMap LocalId VTy} {w : Nat}
    {xs ys xs1 ys1 : List Inst} {a b a1 b1 : Side} {st st1 st' : St} {res : Option (Side × Side)}
    (g : Grown E st st1) (hx : ExitsOK E tm0 tm1 w xs ys a b st st1)
    (fa : Frame xs a a1) (fb : Frame ys b b1)
    (wa : ∀ x, x ∈ writesOf xs1 → x ∈ writesOf xs) (wb : ∀ x, x ∈ writesOf ys1 → x ∈ writesOf ys)
    (h : IPres E tm0 tm1 w xs1 ys1 a1 b1 st1 st' res) : IPres E tm0 tm1 w xs ys a b st st' res where
  grown := g.trans h.grown
  fresh := h.fresh
  fall a' b' hr := by
    obtain ⟨s1, s2, f1, f2⟩ := h.fall a' b' hr
    exact ⟨s1, s2, fa.trans f1 wa, fb.trans f2 wb⟩
  exits := hx.trans h.grown.pre h.exits fa fb wa wb

/-- A walk that ends here (a return, a trap, a branch out recorded before). -/
theorem IPres.stop {E : Env} {tm0 tm1 : Std.HashMap LocalId VTy} {w : Nat}
    {xs ys : List Inst} {a b : Side} {st st' : St}
    (g : Grown E st st') (hf : Fresh st'.store st'.next) (hx : ExitsOK E tm0 tm1 w xs ys a b st st') :
    IPres E tm0 tm1 w xs ys a b st st' none :=
  ⟨g, hf, fun _ _ h => (by cases h), hx⟩

theorem advance_cfip {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    {st st' : St} {side : Nat} {xs : List Inst} {s s' : Side} {oi : Option Inst} {rest : List Inst}
    (hbr : CfL xs) (hty : FlowSem.AllTy tm results xs) (hinv : Inv E st.store)
    (hs : TySide E tm st.store s) (h : Ok (advance side xs s) cfg st (oi, rest, s') st') :
    AdvIP E tm results st st' xs s s' oi rest := by
  unfold advance at h
  ok_step h as c st1 h1
  rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
  exact advanceF_cfip _ hbr hty hinv hs h

theorem advance_cf {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    {st st' : St} {side : Nat} {xs : List Inst} {s s' : Side} {oi : Option Inst} {rest : List Inst}
    {σ : FlowSem.State} (hbr : CfL xs) (hty' : FlowSem.AllTy tm results xs) (hinv : Inv E st.store)
    (hp : PathOK E st.store s) (hrel : SideRel E st.store s σ false) (hty : TyEnv tm σ)
    (h : Ok (advance side xs s) cfg st (oi, rest, s') st') :
    ∃ σ', AdvRun E tm results (ksOf cfg side) st st' xs s s' σ σ' oi rest := by
  unfold advance at h
  ok_step h as c st1 h1
  rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
  exact advanceF_cf _ hbr hty' hinv hp hrel hty h

/-! ### Loop helpers -/

theorem ok_forIn_mem_inv {α σ : Type} (I : List α → σ → St → Prop) {cfg : Cfg}
    {f : α → σ → M (ForInStep σ)}
    (hf : ∀ done x s st r st', I done s st → Ok (f x s) cfg st r st' →
      ∃ s', r = .yield s' ∧ I (done ++ [x]) s' st') :
    ∀ {xs done : List α} {s0 : σ} {st : St} {r : σ} {st' : St}, I done s0 st →
    Ok (forIn xs s0 f) cfg st r st' → I (done ++ xs) r st' := by
  intro xs
  induction xs with
  | nil => intro done s0 st r st' h0 h; rw [List.forIn_nil, ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; simpa using h0
  | cons x xs ih =>
    intro done s0 st r st' h0 h
    rw [List.forIn_cons] at h
    ok_step h as y st1 h1
    obtain ⟨s1, rfl, hI⟩ := hf done x s0 st y st1 h0 h1
    simpa [List.append_assoc] using ih hI h

theorem writes_loop {l : String} {b xs : List Inst} {x : LocalId} (h : x ∈ writesOf b) :
    x ∈ writesOf (Inst.loop l b :: xs) := by
  simp only [writesOf, writesOfI, List.mem_append]; exact Or.inl h

mutual
theorem writesOfI_dropGI (K : Nat → Bool) : ∀ (i : Inst) (x : LocalId),
    x ∈ writesOfI (FlowSem.dropGI K i) → x ∈ writesOfI i
  | .ite c t e, x, hx => by
    unfold FlowSem.dropGI at hx
    split at hx
    · split at hx
      · simp only [FlowSem.deadGuard, writesOfI, writesOf, List.append_nil] at hx
        cases hx
      · exact hx
    · simp only [writesOfI, List.mem_append] at hx ⊢
      exact hx.elim (fun h => Or.inl (writesOf_dropG K t x h)) (fun h => Or.inr (writesOf_dropG K e x h))
  | .switch c w ar d, x, hx => by
    unfold FlowSem.dropGI at hx
    simp only [writesOfI, List.mem_append] at hx ⊢
    exact hx.elim (fun h => Or.inl (writesOfArms_dropGA K ar x h)) (fun h => Or.inr (writesOf_dropG K d x h))
  | .block l b, x, hx => by
    unfold FlowSem.dropGI at hx
    simp only [writesOfI] at hx ⊢
    exact writesOf_dropG K b x hx
  | .loop l b, x, hx => by
    unfold FlowSem.dropGI at hx
    simp only [writesOfI] at hx ⊢
    exact writesOf_dropG K b x hx
  | .bin .., _, hx | .not .., _, hx | .zext .., _, hx | .trunc .., _, hx | .sext .., _, hx
  | .select .., _, hx | .mov .., _, hx | .alloca .., _, hx | .dataAddr .., _, hx | .addr .., _, hx
  | .load .., _, hx | .store .., _, hx | .memcpy .., _, hx | .memset .., _, hx | .prim .., _, hx
  | .vload .., _, hx | .vstore .., _, hx | .assume .., _, hx | .par .., _, hx | .copyBytes .., _, hx
  | .fillBytes .., _, hx | .call .., _, hx | .trap .., _, hx | .halloc .., _, hx | .hfree .., _, hx
  | .hrealloc .., _, hx | .arenaEnter .., _, hx | .arenaExit .., _, hx | .br .., _, hx | .brIf .., _, hx | .ret .., _, hx => by
    simpa [FlowSem.dropGI] using hx

theorem writesOf_dropG (K : Nat → Bool) : ∀ (xs : List Inst) (x : LocalId),
    x ∈ writesOf (FlowSem.dropG K xs) → x ∈ writesOf xs
  | [], _, hx => hx
  | i :: rest, x, hx => by
    simp only [FlowSem.dropG, writesOf, List.mem_append] at hx ⊢
    exact hx.elim (fun h => Or.inl (writesOfI_dropGI K i x h)) (fun h => Or.inr (writesOf_dropG K rest x h))

theorem writesOfArms_dropGA (K : Nat → Bool) : ∀ (ar : List (List Nat × List Inst)) (x : LocalId),
    x ∈ writesOfArms (FlowSem.dropGA K ar) → x ∈ writesOfArms ar
  | [], _, hx => by simpa [FlowSem.dropGA] using hx
  | (ks, b) :: rest, x, hx => by
    simp only [FlowSem.dropGA, writesOfArms, List.mem_append] at hx ⊢
    exact hx.elim (fun h => Or.inl (writesOf_dropG K b x h)) (fun h => Or.inr (writesOfArms_dropGA K rest x h))
end

mutual
theorem memWritesI_cfI (roots : Std.HashMap LocalId LocalId) (written : Std.HashMap String Nat) :
    ∀ (i : Inst) (acc : Array LocalId × Bool), CfI i → memWritesI roots written i acc = acc
  | .ite _ t e, acc, ⟨ht, he⟩ => by
    simp only [memWritesI]
    rw [memWritesL_cfL roots written t acc ht, memWritesL_cfL roots written e acc he]
  | .block _ b, acc, hb => by
    simp only [memWritesI]; exact memWritesL_cfL roots written b acc hb
  | .loop _ b, acc, hb => by
    simp only [memWritesI]; exact memWritesL_cfL roots written b acc hb
  | .bin .., _, _ | .not .., _, _ | .zext .., _, _ | .trunc .., _, _ | .sext .., _, _
  | .mov .., _, _ | .select .., _, _ | .ret .., _, _ | .trap .., _, _
  | .br .., _, _ | .brIf .., _, _ | .assume .., _, _ => rfl
  | .alloca .., _, h | .dataAddr .., _, h | .addr .., _, h | .load .., _, h
  | .store .., _, h | .memcpy .., _, h | .memset .., _, h | .prim .., _, h
  | .vload .., _, h | .vstore .., _, h | .par .., _, h | .copyBytes .., _, h
  | .fillBytes .., _, h | .call .., _, h | .halloc .., _, h | .hfree .., _, h
  | .hrealloc .., _, h | .arenaEnter .., _, h | .arenaExit .., _, h => by exact absurd h id

theorem memWritesL_cfL (roots : Std.HashMap LocalId LocalId) (written : Std.HashMap String Nat) :
    ∀ (xs : List Inst) (acc : Array LocalId × Bool), CfL xs → memWritesL roots written xs acc = acc
  | [], _, _ => rfl
  | i :: rest, acc, ⟨hi, hr⟩ => by
    simp only [memWritesL]
    rw [memWritesI_cfI roots written i acc hi, memWritesL_cfL roots written rest acc hr]
end

theorem memWrites_cfL (roots : Std.HashMap LocalId LocalId) (written : Std.HashMap String Nat)
    {xs : List Inst} (h : CfL xs) : memWrites roots xs written = ([], false) := by
  simp only [memWrites, memWritesL_cfL roots written xs (#[], false) h]

theorem mem_setOf (xs : List Nat) (y : Nat) : (setOf xs).contains y = true ↔ y ∈ xs := by
  unfold setOf
  have h : ∀ (s : Std.HashSet Nat), (xs.foldl (·.insert ·) s).contains y = true ↔ s.contains y = true ∨ y ∈ xs := by
    induction xs with
    | nil => intro s; simp
    | cons x xs ih =>
      intro s
      rw [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | (rfl | h))
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
  rw [h ∅]; simp

theorem mutWrites_spec {cfg : Cfg} {st st' : St} {side : Nat} {xs : List Inst} {ws : List LocalId}
    (h : Ok (mutWrites side xs) cfg st ws st') :
    st' = st ∧ ws = dedup ((writesOf xs).filter (cfg.mut_[side]!.contains ·)) := by
  unfold mutWrites at h
  ok_step h as c st1 h1
  rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
  rw [ok_pure] at h; exact ⟨h.2, h.1⟩

theorem filter_false_nil {α : Type} : ∀ (xs : List α), xs.filter (fun _ => false) = []
  | [] => rfl
  | _ :: xs => filter_false_nil xs

theorem treeMap_contains_empty {α β : Type} [Ord α] (k : α) :
    (∅ : Std.TreeMap α β).contains k = false := rfl

theorem checkLoopRel_empty_spec {cfg : Cfg} {st st' : St} {k : LoopKeys} {a b : Side} {wh : String} {u : Unit}
    (hc : k.certd = []) (hr : k.regs = []) (h : Ok (checkLoopRel k a b wh) cfg st u st') :
    st' = st ∧ (∀ x ∈ k.joint, ∃ t, a.vals[x]? = some t ∧ b.vals[x]? = some t) ∧ a.world = b.world := by
  unfold checkLoopRel at h
  rw [hc, hr] at h
  ok_step h as u1 st1 h1
  have hj : st1 = st ∧ ∀ x ∈ k.joint, ∃ t, a.vals[x]? = some t ∧ b.vals[x]? = some t := by
    have := ok_forIn_mem_inv
      (I := fun (done : List LocalId) (_ : Unit) (s : St) =>
        s = st ∧ ∀ x ∈ done, ∃ t, a.vals[x]? = some t ∧ b.vals[x]? = some t)
      (fun done x _ s r s' ⟨hs, hd⟩ hx => by
        subst hs
        cases ha : a.vals.get? x with
        | none => simp only [ha] at hx; exact absurd hx not_ok_throw
        | some ta =>
          simp only [ha] at hx
          cases hb : b.vals.get? x with
          | none => simp only [hb] at hx; exact absurd hx not_ok_throw
          | some tb =>
            simp only [hb] at hx
            by_cases heq : ta = tb
            · subst heq; simp only [beq_self_eq_true, ↓reduceIte] at hx
              rw [ok_pure] at hx; obtain ⟨rfl, rfl⟩ := hx
              refine ⟨(), rfl, rfl, fun y hy => ?_⟩
              rcases List.mem_append.mp hy with hy | hy
              · exact hd y hy
              · simp only [List.mem_singleton] at hy; subst hy
                exact ⟨ta, by simpa using ha, by simpa using hb⟩
            · have hne : (ta == tb) = false := beq_eq_false_iff_ne.mpr heq
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at hx
              ok_step hx as s1 st2 h_1; ok_step hx as s2 st3 h_2
              exact absurd hx not_ok_throw_bind)
      (xs := k.joint) (done := []) ⟨rfl, fun _ hm => by simp at hm⟩ h1
    simpa using this
  obtain ⟨rfl, hjoint⟩ := hj
  ok_step h as u2 st2 h2
  rw [List.forIn_nil, ok_pure] at h2; obtain ⟨_, rfl⟩ := h2
  ok_step h as u3 st3 h3
  rw [List.forIn_nil, ok_pure] at h3; obtain ⟨_, rfl⟩ := h3
  unfold worldDiff at h
  by_cases hw : a.world = b.world
  · simp only [hw, beq_self_eq_true, ↓reduceIte] at h
    rw [ok_pure] at h; exact ⟨h.2, hjoint, hw⟩
  · have hne : (a.world == b.world) = false := beq_eq_false_iff_ne.mpr hw
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    ok_step h as s1 st4 h_1; ok_step h as s2 st5 h_2
    exact absurd h not_ok_throw

theorem for_backs_checkLoopRel_spec {cfg : Cfg} {st st' : St} {k : LoopKeys} {wh : String}
    {backs : Array (Side × Side)} {u : Unit}
    (hc : k.certd = []) (hr : k.regs = [])
    (h : Ok (forIn backs () fun p _ => do checkLoopRel k p.1 p.2 wh; pure (ForInStep.yield ())) cfg st u st') :
    st' = st ∧ ∀ p ∈ backs, (∀ x ∈ k.joint, ∃ t, p.1.vals[x]? = some t ∧ p.2.vals[x]? = some t) ∧
      p.1.world = p.2.world := by
  have hL : Ok (forIn backs.toList () fun p _ => do checkLoopRel k p.1 p.2 wh; pure (ForInStep.yield ())) cfg st u st' := by
    simpa [Array.forIn_toList] using h
  have := ok_forIn_mem_inv
    (I := fun done _ s => s = st ∧ ∀ p ∈ done, (∀ x ∈ k.joint, ∃ t, p.1.vals[x]? = some t ∧ p.2.vals[x]? = some t) ∧
      p.1.world = p.2.world)
    (fun done p _ s r s' ⟨hs, hd⟩ hp => by
      subst hs
      ok_step hp as u1 s1 h1
      obtain ⟨rfl, hj, hw⟩ := checkLoopRel_empty_spec hc hr h1
      rw [ok_pure] at hp; obtain ⟨rfl, rfl⟩ := hp
      refine ⟨(), rfl, rfl, fun q hq => ?_⟩
      rcases List.mem_append.mp hq with hq | hq
      · exact hd q hq
      · simp only [List.mem_singleton] at hq; subst hq; exact ⟨hj, hw⟩)
    (xs := backs.toList) (done := []) ⟨rfl, fun _ hm => by simp at hm⟩ hL
  simpa [Array.mem_toList_iff] using this

def tempInL (cfg : Cfg) (body : List Inst) : List LocalId :=
  (writesOf body).filter (!cfg.mut_[0]!.contains ·)

def tempOutL (cfg : Cfg) (body' : List Inst) : List LocalId :=
  (writesOf body').filter (!cfg.mut_[1]!.contains ·)

def PJoint (cfg : Cfg) (body body' : List Inst) (a b : Side) (x : LocalId) : Bool :=
  cfg.outReads.contains x && !cfg.cert.contains x && cfg.ty[0]!.contains x &&
    a.vals.contains x && b.vals.contains x &&
    !(setOf (tempInL cfg body)).contains x && !(setOf (tempOutL cfg body')).contains x

/-- Specification of the loop-head symbol binding loop in `loopRound`. -/
theorem loopHead_spec {E : Env} {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {w j : Nat}
    {a b a' b' : Side} {wInS wOutS jointS : Std.HashSet LocalId} {xs : List LocalId} {st st' : St}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1)
    (hinv : Inv E st.store) (hlv : TyLval tm0 tm1 E) (hj : j < st.next)
    (sa : SideOk E tm0 st.store w a) (sb : SideOk E tm1 st.store w b)
    (hjab : ∀ y, jointS.contains y = true → a.vals.contains y = true ∧ b.vals.contains y = true)
    (h : Ok (forIn xs (a, b) fun x r => do
      let mut a1 := r.1
      let mut b1 := r.2
      if jointS.contains x then
        let t ← mk (.lphi j x 2) (rngOfTy (← tyOf 0 x))
        a1 := bind a1 x t
        b1 := bind b1 x t
      else
        if wInS.contains x && a.vals.contains x then
          a1 := bind a1 x (← mk (.lphi j x 0) (rngOfTy (← tyOf 0 x)))
        if wOutS.contains x && b.vals.contains x then
          b1 := bind b1 x (← mk (.lphi j x 1) (rngOfTy (← tyOf 1 x)))
      pure (ForInStep.yield (a1, b1))) cfg st (a', b') st') :
    Grown E st st' ∧ st'.exits = st.exits ∧ st'.next = st.next ∧
      SideOk E tm0 st'.store w a' ∧ SideOk E tm1 st'.store w b' ∧
      a'.rng = a.rng ∧ a'.truth = a.truth ∧ a'.rel = a.rel ∧
      b'.rng = b.rng ∧ b'.truth = b.truth ∧ b'.rel = b.rel ∧
      (∀ y, y ∉ xs → a'.vals[y]? = a.vals[y]? ∧ b'.vals[y]? = b.vals[y]?) ∧
      (∀ y, y ∈ xs →
        (jointS.contains y = true → ∃ t, a'.vals[y]? = some t ∧ b'.vals[y]? = some t ∧
          t < st'.store.nodes.size ∧ st'.store.nodes[t]? = some (.lphi j y 2) ∧
          val E st'.store.nodes t = E.lval j y 2) ∧
        (jointS.contains y = false →
          (if wInS.contains y && a.vals.contains y then
            ∃ t, a'.vals[y]? = some t ∧ t < st'.store.nodes.size ∧
              st'.store.nodes[t]? = some (.lphi j y 0) ∧ val E st'.store.nodes t = E.lval j y 0
           else a'.vals[y]? = a.vals[y]?) ∧
          (if wOutS.contains y && b.vals.contains y then
            ∃ t, b'.vals[y]? = some t ∧ t < st'.store.nodes.size ∧
              st'.store.nodes[t]? = some (.lphi j y 1) ∧ val E st'.store.nodes t = E.lval j y 1
           else b'.vals[y]? = b.vals[y]?))) := by
  have tyA0 : ∀ y, a.vals.contains y = true → FlowSem.TyVal (tm0.get? y) 0 := fun y hy => by
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at hy
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hy
    exact tyVal_zero (sa.1 y t ht).2
  have tyB0 : ∀ y, b.vals.contains y = true → FlowSem.TyVal (tm1.get? y) 0 := fun y hy => by
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at hy
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hy
    exact tyVal_zero (sb.1 y t ht).2
  let InvL (done : List LocalId) (p : Side × Side) (s : St) : Prop :=
    Grown E st s ∧ s.exits = st.exits ∧ s.next = st.next ∧
      SideOk E tm0 s.store w p.1 ∧ SideOk E tm1 s.store w p.2 ∧
      p.1.rng = a.rng ∧ p.1.truth = a.truth ∧ p.1.rel = a.rel ∧
      p.2.rng = b.rng ∧ p.2.truth = b.truth ∧ p.2.rel = b.rel ∧
      (∀ y, y ∉ done → p.1.vals[y]? = a.vals[y]? ∧ p.2.vals[y]? = b.vals[y]?) ∧
      (∀ y, y ∈ done →
        (jointS.contains y = true → ∃ t, p.1.vals[y]? = some t ∧ p.2.vals[y]? = some t ∧
          t < s.store.nodes.size ∧ s.store.nodes[t]? = some (.lphi j y 2) ∧
          val E s.store.nodes t = E.lval j y 2) ∧
        (jointS.contains y = false →
          (if wInS.contains y && a.vals.contains y then
            ∃ t, p.1.vals[y]? = some t ∧ t < s.store.nodes.size ∧
              s.store.nodes[t]? = some (.lphi j y 0) ∧ val E s.store.nodes t = E.lval j y 0
           else p.1.vals[y]? = a.vals[y]?) ∧
          (if wOutS.contains y && b.vals.contains y then
            ∃ t, p.2.vals[y]? = some t ∧ t < s.store.nodes.size ∧
              s.store.nodes[t]? = some (.lphi j y 1) ∧ val E s.store.nodes t = E.lval j y 1
           else p.2.vals[y]? = b.vals[y]?)))
  have hres := ok_forIn_mem_inv (I := InvL) (fun done x p s r s' hi hx => by
    obtain ⟨g0, hx0, hn0, sa0, sb0, ar0, at0, al0, br0, bt0, bl0, hnot, hmem⟩ := hi
    have hj' : j < s.next := by rw [hn0]; exact hj
    by_cases hjs : jointS.contains x = true
    · simp only [hjs, ↓reduceIte] at hx
      ok_step hx as ty0 s1 hty0
      obtain ⟨rfl, rfl⟩ := tyOf_spec hty0
      rw [htm0] at hx
      ok_step hx as t s2 hmk
      obtain ⟨g2, m3, m4, hx2⟩ := mk_grown (n := .lphi j x 2) g0.inv (by simp [Node.args])
        (hlv j x).2.2.2.2 (by simp [UnOk]) (fun j' he => by simp at he; subst he; exact hj') hmk
      obtain ⟨-, -, -, -, -, hn2, -⟩ := mk_spec (n := .lphi j x 2) g0.inv (by simp [Node.args])
        (hlv j x).2.2.2.2 (by simp [UnOk]) hmk
      rw [ok_pure] at hx; obtain ⟨hr_eq, hs2_eq⟩ := hx; subst r; subst s'
      have ht : t < s2.store.nodes.size := g2.inv.lt m3
      have hvt : val E s2.store.nodes t = E.lval j x 2 := m4
      have hja := (hjab x hjs).1
      have hjb := (hjab x hjs).2
      refine ⟨(bind p.1 x t, bind p.2 x t), rfl, g0.trans g2, by rw [hx2, hx0], by rw [hn2, hn0],
        ⟨(sa0.1.prefix g2.pre).bind x t ht (by rw [hvt]; exact ((hlv j x).1 (tyA0 x hja)).2), sa0.2⟩,
        ⟨(sb0.1.prefix g2.pre).bind x t ht (by rw [hvt]; exact ((hlv j x).2.1 (tyB0 x hjb)).2), sb0.2⟩,
        ar0, at0, al0, br0, bt0, bl0, ?_, ?_⟩
      · intro y hy
        simp only [List.mem_append, List.mem_singleton, not_or] at hy
        obtain ⟨h1, h2⟩ := hnot y hy.1
        simp only [Validate.bind, treeMap_getElem?_insert, beq_iff_eq]
        have hne : x ≠ y := fun he => hy.2 he.symm
        simp [hne, h1, h2]
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · by_cases hxy : x = y
          · subst hxy
            refine ⟨fun _ => ⟨t, by simp [Validate.bind, treeMap_getElem?_insert],
              by simp [Validate.bind, treeMap_getElem?_insert], ht, m3, hvt⟩,
              fun hf => by rw [hjs] at hf; cases hf⟩
          · simp only [Validate.bind, treeMap_getElem?_insert, beq_iff_eq, hxy, ↓reduceIte]
            obtain ⟨hj1, hj2⟩ := hmem y hy
            refine ⟨fun h1 => ?_, fun h1 => ?_⟩
            · obtain ⟨t0, ha0, hb0, ht0, hn0', hv0⟩ := hj1 h1
              exact ⟨t0, ha0, hb0, Nat.lt_of_lt_of_le ht0 g2.pre.1, by rw [g2.pre.2 t0 ht0]; exact hn0',
                by rw [val_prefix E g2.pre t0 ht0]; exact hv0⟩
            · obtain ⟨ha0, hb0⟩ := hj2 h1
              constructor
              · by_cases hci : (wInS.contains y && a.vals.contains y) = true
                · simp only [hci, ↓reduceIte] at ha0 ⊢
                  obtain ⟨t0, h1', ht0, hn0', hv0⟩ := ha0
                  exact ⟨t0, h1', Nat.lt_of_lt_of_le ht0 g2.pre.1, by rw [g2.pre.2 t0 ht0]; exact hn0',
                    by rw [val_prefix E g2.pre t0 ht0]; exact hv0⟩
                · simp only [hci, Bool.false_eq_true, ↓reduceIte] at ha0 ⊢; exact ha0
              · by_cases hco : (wOutS.contains y && b.vals.contains y) = true
                · simp only [hco, ↓reduceIte] at hb0 ⊢
                  obtain ⟨t0, h1', ht0, hn0', hv0⟩ := hb0
                  exact ⟨t0, h1', Nat.lt_of_lt_of_le ht0 g2.pre.1, by rw [g2.pre.2 t0 ht0]; exact hn0',
                    by rw [val_prefix E g2.pre t0 ht0]; exact hv0⟩
                · simp only [hco, Bool.false_eq_true, ↓reduceIte] at hb0 ⊢; exact hb0
        · simp only [List.mem_singleton] at hy; subst hy
          exact ⟨fun _ => ⟨t, by simp [Validate.bind, treeMap_getElem?_insert],
            by simp [Validate.bind, treeMap_getElem?_insert], ht, m3, hvt⟩,
            fun hf => by rw [hjs] at hf; cases hf⟩
    · simp only [hjs, Bool.false_eq_true, ↓reduceIte] at hx
      have hjsF : jointS.contains x = false := by revert hjs; cases jointS.contains x <;> simp
      -- finish after step A has produced `(a1, s1)`
      have finishB : ∀ (a1 : Side) (s1 : St),
          Grown E s s1 → s1.exits = s.exits → s1.next = s.next →
          SideOk E tm0 s1.store w a1 → a1.rng = p.1.rng → a1.truth = p.1.truth → a1.rel = p.1.rel →
          (∀ y, y ≠ x → a1.vals[y]? = p.1.vals[y]?) →
          (if wInS.contains x && a.vals.contains x then
            ∃ t, a1.vals[x]? = some t ∧ t < s1.store.nodes.size ∧
              s1.store.nodes[t]? = some (.lphi j x 0) ∧ val E s1.store.nodes t = E.lval j x 0
           else a1.vals[x]? = p.1.vals[x]?) →
          Ok (if (wOutS.contains x && b.vals.contains x) = true then do
                let __do_lift ← tyOf 1 x
                let __do_lift ← mk (Node.lphi j x 1) (rngOfTy __do_lift)
                pure (ForInStep.yield (a1, bind p.2 x __do_lift))
              else pure (ForInStep.yield (a1, p.2))) cfg s1 r s' →
          ∃ s'_1, r = ForInStep.yield s'_1 ∧ InvL (done ++ [x]) s'_1 s' := by
        intro a1 s1 g1 hx1 hn1 sa1 ar1 at1 al1 hAother hAx hb1
        have hj1 : j < s1.next := by rw [hn1]; exact hj'
        have hB : ∃ b1, r = ForInStep.yield (a1, b1) ∧
            Grown E s1 s' ∧ s'.exits = s1.exits ∧ s'.next = s1.next ∧
            SideOk E tm1 s'.store w b1 ∧ b1.rng = p.2.rng ∧ b1.truth = p.2.truth ∧ b1.rel = p.2.rel ∧
            (∀ y, y ≠ x → b1.vals[y]? = p.2.vals[y]?) ∧
            (if wOutS.contains x && b.vals.contains x then
              ∃ t, b1.vals[x]? = some t ∧ t < s'.store.nodes.size ∧
                s'.store.nodes[t]? = some (.lphi j x 1) ∧ val E s'.store.nodes t = E.lval j x 1
             else b1.vals[x]? = p.2.vals[x]?) := by
          by_cases hco : (wOutS.contains x && b.vals.contains x) = true
          · simp only [hco, ↓reduceIte] at hb1 ⊢
            have hbx' : b.vals.contains x = true := (Bool.and_eq_true _ _ |>.mp hco).2
            ok_step hb1 as ty1 s1' hty1
            obtain ⟨rfl, rfl⟩ := tyOf_spec hty1
            rw [htm1] at hb1
            ok_step hb1 as t s2' hmk
            obtain ⟨g2, m3, m4, hx2⟩ := mk_grown (n := .lphi j x 1) g1.inv (by simp [Node.args])
              (hlv j x).2.2.2.1 (by simp [UnOk]) (fun j' he => by simp at he; subst he; exact hj1) hmk
            obtain ⟨-, -, -, -, -, hn2, -⟩ := mk_spec (n := .lphi j x 1) g1.inv (by simp [Node.args])
              (hlv j x).2.2.2.1 (by simp [UnOk]) hmk
            rw [ok_pure] at hb1; obtain ⟨hr_eq, hs2_eq⟩ := hb1; subst r; subst s'
            have ht : t < s2'.store.nodes.size := g2.inv.lt m3
            exact ⟨bind p.2 x t, rfl, g2, hx2, hn2,
              ⟨((sb0.1.prefix g1.pre).prefix g2.pre).bind x t ht (by rw [m4]; exact ((hlv j x).2.1 (tyB0 x hbx')).1), sb0.2⟩,
              rfl, rfl, rfl, fun y hy => by simp [Validate.bind, treeMap_getElem?_insert, Ne.symm hy],
              ⟨t, by simp [Validate.bind, treeMap_getElem?_insert], ht, m3, m4⟩⟩
          · simp only [hco, Bool.false_eq_true, ↓reduceIte] at hb1 ⊢
            rw [ok_pure] at hb1; obtain ⟨rfl, rfl⟩ := hb1
            exact ⟨p.2, rfl, Grown.refl g1.inv, rfl, rfl, sb0.prefix g1.pre, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
        obtain ⟨b1, rfl, g2, hx2, hn2, sb2, br2, bt2, bl2, hBother, hBx⟩ := hB
        have g12 := g1.trans g2
        have hAx' : if wInS.contains x && a.vals.contains x then
              ∃ t, a1.vals[x]? = some t ∧ t < s'.store.nodes.size ∧
                s'.store.nodes[t]? = some (.lphi j x 0) ∧ val E s'.store.nodes t = E.lval j x 0
            else a1.vals[x]? = a.vals[x]? := by
          by_cases hci : (wInS.contains x && a.vals.contains x) = true
          · simp only [hci, ↓reduceIte] at hAx ⊢
            obtain ⟨t, h1', ht, hn', hv⟩ := hAx
            exact ⟨t, h1', Nat.lt_of_lt_of_le ht g2.pre.1, by rw [g2.pre.2 t ht]; exact hn',
              by rw [val_prefix E g2.pre t ht]; exact hv⟩
          · simp only [hci, Bool.false_eq_true, ↓reduceIte] at hAx ⊢
            rw [hAx]
            by_cases hxd : x ∈ done
            · have := (hmem x hxd).2 hjsF |>.1
              simp only [hci, Bool.false_eq_true, ↓reduceIte] at this; exact this
            · exact (hnot x hxd).1
        have hBx' : if wOutS.contains x && b.vals.contains x then
              ∃ t, b1.vals[x]? = some t ∧ t < s'.store.nodes.size ∧
                s'.store.nodes[t]? = some (.lphi j x 1) ∧ val E s'.store.nodes t = E.lval j x 1
            else b1.vals[x]? = b.vals[x]? := by
          by_cases hco : (wOutS.contains x && b.vals.contains x) = true
          · simp only [hco, ↓reduceIte] at hBx ⊢; exact hBx
          · simp only [hco, Bool.false_eq_true, ↓reduceIte] at hBx ⊢
            rw [hBx]
            by_cases hxd : x ∈ done
            · have := (hmem x hxd).2 hjsF |>.2
              simp only [hco, Bool.false_eq_true, ↓reduceIte] at this; exact this
            · exact (hnot x hxd).2
        refine ⟨(a1, b1), rfl, g0.trans g12, by rw [hx2, hx1, hx0], by rw [hn2, hn1, hn0],
          sa1.prefix g2.pre, sb2, by rw [ar1, ar0], by rw [at1, at0], by rw [al1, al0],
          by rw [br2, br0], by rw [bt2, bt0], by rw [bl2, bl0], ?_, ?_⟩
        · intro y hy
          simp only [List.mem_append, List.mem_singleton, not_or] at hy
          obtain ⟨h1, h2⟩ := hnot y hy.1
          rw [hAother y hy.2, hBother y hy.2]; exact ⟨h1, h2⟩
        · intro y hy
          by_cases hyx : y = x
          · subst hyx
            exact ⟨fun ht => (by rw [hjsF] at ht; cases ht), fun _ => ⟨hAx', hBx'⟩⟩
          · have hyd : y ∈ done := by
              rcases List.mem_append.mp hy with h' | h'
              · exact h'
              · simp only [List.mem_singleton] at h'; exact absurd h' hyx
            rw [hAother y hyx, hBother y hyx]
            obtain ⟨hj1', hj2'⟩ := hmem y hyd
            refine ⟨fun h1 => ?_, fun h1 => ?_⟩
            · obtain ⟨t0, ha0, hb0, ht0, hn0', hv0⟩ := hj1' h1
              exact ⟨t0, ha0, hb0, Nat.lt_of_lt_of_le ht0 g12.pre.1, by rw [g12.pre.2 t0 ht0]; exact hn0',
                by rw [val_prefix E g12.pre t0 ht0]; exact hv0⟩
            · obtain ⟨ha0, hb0⟩ := hj2' h1
              constructor
              · by_cases hci : (wInS.contains y && a.vals.contains y) = true
                · simp only [hci, ↓reduceIte] at ha0 ⊢
                  obtain ⟨t0, h1', ht0, hn0', hv0⟩ := ha0
                  exact ⟨t0, h1', Nat.lt_of_lt_of_le ht0 g12.pre.1, by rw [g12.pre.2 t0 ht0]; exact hn0',
                    by rw [val_prefix E g12.pre t0 ht0]; exact hv0⟩
                · simp only [hci, Bool.false_eq_true, ↓reduceIte] at ha0 ⊢; exact ha0
              · by_cases hco : (wOutS.contains y && b.vals.contains y) = true
                · simp only [hco, ↓reduceIte] at hb0 ⊢
                  obtain ⟨t0, h1', ht0, hn0', hv0⟩ := hb0
                  exact ⟨t0, h1', Nat.lt_of_lt_of_le ht0 g12.pre.1, by rw [g12.pre.2 t0 ht0]; exact hn0',
                    by rw [val_prefix E g12.pre t0 ht0]; exact hv0⟩
                · simp only [hco, Bool.false_eq_true, ↓reduceIte] at hb0 ⊢; exact hb0
      by_cases hci : (wInS.contains x && a.vals.contains x) = true
      · simp only [hci, ↓reduceIte, bind_assoc, pure_bind] at hx
        have hax : a.vals.contains x = true := (Bool.and_eq_true _ _ |>.mp hci).2
        ok_step hx as ty0 s0' hty0
        obtain ⟨rfl, rfl⟩ := tyOf_spec hty0
        rw [htm0] at hx
        ok_step hx as t s1' hmk
        obtain ⟨g1, m3, m4, hx1⟩ := mk_grown (n := .lphi j x 0) g0.inv (by simp [Node.args])
          (hlv j x).2.2.1 (by simp [UnOk]) (fun j' he => by simp at he; subst he; exact hj') hmk
        obtain ⟨-, -, -, -, -, hn1, -⟩ := mk_spec (n := .lphi j x 0) g0.inv (by simp [Node.args])
          (hlv j x).2.2.1 (by simp [UnOk]) hmk
        have ht : t < s1'.store.nodes.size := g1.inv.lt m3
        exact finishB (bind p.1 x t) s1' g1 hx1 hn1
          ⟨(sa0.1.prefix g1.pre).bind x t ht (by rw [m4]; exact ((hlv j x).1 (tyA0 x hax)).1), sa0.2⟩
          rfl rfl rfl (fun y hy => by simp [Validate.bind, treeMap_getElem?_insert, Ne.symm hy])
          (by simp only [hci, ↓reduceIte]; exact ⟨t, by simp [Validate.bind, treeMap_getElem?_insert], ht, m3, m4⟩)
          hx
      · simp only [hci, Bool.false_eq_true, ↓reduceIte, pure_bind] at hx
        exact finishB p.1 s (Grown.refl g0.inv) rfl rfl sa0 rfl rfl rfl (fun _ _ => rfl)
          (by simp only [hci, Bool.false_eq_true, ↓reduceIte]) hx)
    (xs := xs) (done := [])
    ⟨Grown.refl hinv, rfl, rfl, sa, sb, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩,
      fun _ hm => by simp at hm⟩ h
  simpa [InvL] using hres

/-- The run-free invariant of `walk` at fuel `n`. -/
def IPw (cfg : Cfg) (tm0 tm1 : Std.HashMap LocalId VTy) (results : List VTy) (w : Nat) (n : Nat) : Prop :=
  ∀ (E : Env) {st st' : St} {xs ys : List Inst} {a b : Side} {res : Option (Side × Side)},
    CfL xs → CfL ys → FlowSem.AllTy tm0 results xs → FlowSem.AllTy tm1 results ys →
    Inv E st.store → Fresh st.store st.next → TyLval tm0 tm1 E →
    SideOk E tm0 st.store w a → SideOk E tm1 st.store w b →
    Ok (walk n xs ys a b) cfg st res st' → IPres E tm0 tm1 w xs ys a b st st' res

/-- The run-free invariant of `blockBoth` at fuel `n`. -/
def IPb (cfg : Cfg) (tm0 tm1 : Std.HashMap LocalId VTy) (results : List VTy) (w : Nat) (n : Nat) : Prop :=
  ∀ (E : Env) {st st' : St} {l : String} {body body' : List Inst} {a b : Side}
    {res : Option (Side × Side)},
    CfL body → CfL body' → FlowSem.AllTy tm0 results body → FlowSem.AllTy tm1 results body' →
    Inv E st.store → Fresh st.store st.next → TyLval tm0 tm1 E →
    SideOk E tm0 st.store w a → SideOk E tm1 st.store w b →
    Ok (blockBoth n l body body' a b) cfg st res st' → IPres E tm0 tm1 w body body' a b st st' res

/-- A loop that keeps no cell (this fragment has no buffers) checks none. -/
theorem checkKeep_nil (a b : Side) (backs : Array (Side × Side)) (l : String) :
    checkKeep [] a b backs l = pure () := rfl

/-- The run-free invariant of `loopRound` at fuel `n` (scalar/structured-control fragment). -/
def IPlr (cfg : Cfg) (tm0 tm1 : Std.HashMap LocalId VTy) (results : List VTy) (w : Nat) (n : Nat) : Prop :=
  ∀ (E : Env) {st st' : St} {l : String} {body body' : List Inst} {a b : Side}
    {wIn wOut : List LocalId} {round : Nat} {res : Option (Side × Side)},
    CfL body → CfL body' → FlowSem.AllTy tm0 results body → FlowSem.AllTy tm1 results body' →
    Inv E st.store → Fresh st.store st.next → TyLval tm0 tm1 E →
    SideOk E tm0 st.store w a → SideOk E tm1 st.store w b →
    (∀ x, x ∈ wIn → x ∈ writesOf body ∧ cfg.mut_[0]!.contains x = true) →
    (∀ x, x ∈ wOut → x ∈ writesOf body' ∧ cfg.mut_[1]!.contains x = true) →
    (∀ x, PJoint cfg body body' a b x = true → (x ∈ wIn ∨ x ∈ wOut) →
      (x ∉ wIn → x ∉ writesOf body) ∧ (x ∉ wOut → x ∉ writesOf body')) →
    Ok (loopRound n l body body' a b wIn wOut [] [] false round []) cfg st res st' →
    IPres E tm0 tm1 w body body' a b st st' res

/-- The run-free invariant of `loopBoth` at fuel `n`. -/
def IPl (cfg : Cfg) (tm0 tm1 : Std.HashMap LocalId VTy) (results : List VTy) (w : Nat) (n : Nat) : Prop :=
  ∀ (E : Env) {st st' : St} {l : String} {body body' : List Inst} {a b : Side}
    {res : Option (Side × Side)},
    CfL body → CfL body' → FlowSem.AllTy tm0 results body → FlowSem.AllTy tm1 results body' →
    Inv E st.store → Fresh st.store st.next → TyLval tm0 tm1 E →
    SideOk E tm0 st.store w a → SideOk E tm1 st.store w b →
    Ok (loopBoth n l body body' a b) cfg st res st' → IPres E tm0 tm1 w body body' a b st st' res

theorem blockBoth_cfip {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy} {w : Nat}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1) {n : Nat}
    (ihw : IPw cfg tm0 tm1 results w n) : IPb cfg tm0 tm1 results w (n + 1) := by
  intro E st st' l body body' a b res hbx hby htx hty hinv hfr hlv ha hb h
  rw [blockBoth.eq_def] at h
  simp only at h
  ok_step h as saved st1 h1
  obtain ⟨hsv, hs1, hn1, hx1⟩ := takeExits_spec h1
  ok_step h as p st2 h2
  have hw := ihw E hbx hby htx hty (by rw [hs1]; exact hinv) (by rw [hs1, hn1]; exact hfr) hlv
    (by rw [hs1]; exact ha) (by rw [hs1]; exact hb) h2
  ok_step h as es st3 h3
  obtain ⟨hes, hs3, hn3, hx3⟩ := takeExits_spec h3
  ok_step h as u st4 h4
  obtain ⟨hs4, hn4, hx4⟩ := restore_spec (by rw [hx3 l]; simp) h4
  -- the paths: the fallthrough and the branches to `l`, each from the block's entry
  obtain ⟨newl, enl, pnl⟩ := hw.exits l
  rw [hx1 l] at enl; simp only [↓reduceIte, Array.empty_append] at enl
  have hpaths : ∀ q ∈ p.toList ++ es.toList, (SideOk E tm0 st2.store w q.1 ∧ SideOk E tm1 st2.store w q.2) ∧
      Frame body a q.1 ∧ Frame body' b q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · cases p with
      | none => simp at hq
      | some p =>
        simp only [Option.toList_some, List.mem_singleton] at hq; subst hq
        obtain ⟨s1, s2, f1, f2⟩ := hw.fall q.1 q.2 rfl
        exact ⟨⟨s1, s2⟩, f1, f2⟩
    · rw [hes, enl] at hq
      obtain ⟨s1, s2, f1, f2⟩ := pnl q (Array.mem_toList_iff.mp hq)
      exact ⟨⟨s1, s2⟩, f1, f2⟩
  have hinv4 : Inv E st4.store := by rw [hs4, hs3]; exact hw.grown.inv
  have hfr4 : Fresh st4.store st4.next := by rw [hs4, hs3, hn4, hn3]; exact hw.fresh
  have hst42 : st4.store = st2.store := by rw [hs4, hs3]
  obtain ⟨gj, hfrj, hj⟩ := joinPathsLazy_ip htm0 htm1 hinv4 hfr4
    (fun q hq => by rw [hst42]; exact (hpaths q hq).1)
    (fun x hx q hq q' hq' => by rw [(hpaths q hq).2.1 x hx, (hpaths q' hq').2.1 x hx])
    (fun x hx q hq q' hq' => by rw [(hpaths q hq).2.2 x hx, (hpaths q' hq').2.2 x hx]) h
  have hxj := (XK.joinPathsLazy _ _ _ _).run _ _ _ _ h
  have g04 : Grown E st st4 := by
    have g01 : Grown E st st1 := Grown.same hinv hs1 hn1
    have g24 : Grown E st2 st4 := Grown.same hw.grown.inv hst42 (by rw [hn4, hn3])
    exact (g01.trans hw.grown).trans g24
  refine ⟨g04.trans gj, hfrj, fun a' b' hr => ?_, fun l' => ?_⟩
  · obtain ⟨sa, sb, fa, fb⟩ := hj a' b' hr
    -- some path falls through to the join
    obtain ⟨q, hq⟩ : ∃ q, q ∈ p.toList ++ es.toList := joinPathsLazy_nonempty (by rw [hr] at h; exact h)
    refine ⟨sa, sb, fun x hx => ?_, fun x hx => ?_⟩
    · rw [fa x hx q hq, (hpaths q hq).2.1 x hx]
    · rw [fb x hx q hq, (hpaths q hq).2.2 x hx]
  · rw [ex_of_exits hxj, hx4 l']
    by_cases hl : l' = l
    · subst hl; simp only [↓reduceIte, hsv]; exact ⟨#[], by simp, fun q hq => by simp at hq⟩
    · simp only [hl, ↓reduceIte]
      rw [hx3 l']; simp only [hl, ↓reduceIte]
      obtain ⟨nw, en, pn⟩ := hw.exits l'
      rw [hx1 l'] at en; simp only [hl, ↓reduceIte] at en
      refine ⟨nw, en, fun q hq => ?_⟩
      obtain ⟨s1, s2, f1, f2⟩ := pn q hq
      have hp : Prefix st2.store.nodes st'.store.nodes := by have := gj.pre; rw [hst42] at this; exact this
      exact ⟨s1.prefix hp, s2.prefix hp, f1, f2⟩

/-- Forget the locals `ws`. -/
def eraseVals (ws : List LocalId) (a : Side) : Side := ws.foldl (fun s x => { s with vals := s.vals.erase x }) a

theorem eraseVals_get : ∀ (ws : List LocalId) (a : Side) (y : LocalId),
    (eraseVals ws a).vals[y]? = if y ∈ ws then none else a.vals[y]?
  | [], a, y => by simp [eraseVals]
  | x :: ws, a, y => by
    simp only [eraseVals, List.foldl_cons] at *
    rw [show List.foldl (fun s x => { s with vals := s.vals.erase x }) { a with vals := a.vals.erase x } ws =
      eraseVals ws { a with vals := a.vals.erase x } from rfl, eraseVals_get ws _ y]
    simp only [List.mem_cons, treeMap_getElem?_erase]
    by_cases h1 : y = x
    · subst h1; simp
    · by_cases h2 : y ∈ ws
      · simp [h2]
      · simp [h1, h2, Ne.symm h1]

theorem eraseVals_fields : ∀ (ws : List LocalId) (a : Side),
    (eraseVals ws a).regs = a.regs ∧ (eraseVals ws a).world = a.world ∧ (eraseVals ws a).rng = a.rng ∧
      (eraseVals ws a).truth = a.truth ∧ (eraseVals ws a).rel = a.rel
  | [], a => by simp [eraseVals]
  | x :: ws, a => by
    have := eraseVals_fields ws { a with vals := a.vals.erase x }
    exact this

theorem eraseVals_ok {E : Env} {tm : Std.HashMap LocalId VTy} {S : Store} {w : Nat} {a : Side}
    (ws : List LocalId) (h : SideOk E tm S w a) : SideOk E tm S w (eraseVals ws a) := by
  obtain ⟨hr, hw, -, -, -⟩ := eraseVals_fields ws a
  refine ⟨fun x t hx => ?_, by rw [hr]; exact h.2.1, by rw [hw]; exact h.2.2⟩
  rw [eraseVals_get] at hx
  split at hx
  · cases hx
  · exact h.1 x t hx

theorem ok_if_unit {α : Type} {c : Bool} {act : M Unit} {k : M α} {cfg : Cfg} {st st' : St} {r : α}
    (h : Ok (if c = true then act >>= fun _ => k else k) cfg st r st') :
    ∃ st1, (c = true ∧ Ok act cfg st () st1 ∨ c = false ∧ st1 = st) ∧ Ok k cfg st1 r st' := by
  cases c with
  | false => exact ⟨st, Or.inr ⟨rfl, rfl⟩, h⟩
  | true =>
    simp only [↓reduceIte] at h
    ok_step h as u st1 h1
    exact ⟨st1, Or.inl ⟨rfl, h1⟩, h⟩

theorem ok_if_split {α : Type} {c : Bool} {t e : M α} {cfg : Cfg} {st st' : St} {r : α}
    (h : Ok (if c = true then t else e) cfg st r st') :
    (c = true ∧ Ok t cfg st r st') ∨ (c = false ∧ Ok e cfg st r st') := by
  cases c with
  | true => exact Or.inl ⟨rfl, h⟩
  | false => exact Or.inr ⟨rfl, h⟩

theorem loopRound_cfip {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy} {w : Nat}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1) {n : Nat}
    (ihw : IPw cfg tm0 tm1 results w n) (ihr : IPlr cfg tm0 tm1 results w n) :
    IPlr cfg tm0 tm1 results w (n + 1) := by
  intro E st st' l body body' a b wIn wOut round res hbx hby htx hty hinv hfr hlv ha hb hwIn hwOut hjsym h
  rw [loopRound.eq_def] at h
  simp only at h
  ok_step h as cf st0 h0
  rw [ok_read] at h0; obtain ⟨hcf, hst0⟩ := h0; subst cf; subst st0
  ok_step h as j st1 h1
  obtain ⟨hj_eq, hs1, hn1⟩ := fresh_spec h1
  subst j
  have hst1x : st1.exits = st.exits := (XK.fresh).run _ _ _ _ h1
  have hinv1 : Inv E st1.store := by rw [hs1]; exact hinv
  have hfr1 : Fresh st1.store st1.next := by rw [hs1, hn1]; exact hfr.mono (Nat.le_succ _)
  have hj1 : st.next < st1.next := by rw [hn1]; exact Nat.lt_succ_self _
  have sa1 : SideOk E tm0 st1.store w a := by rw [hs1]; exact ha
  have sb1 : SideOk E tm1 st1.store w b := by rw [hs1]; exact hb
  -- `certd` and `regsBoth` are empty because `a.regs = ∅` and `gIn = gOut = []`
  have hcertd : ∀ (xs : List (LocalId × LocalId × Nat × W)),
      xs.filter (fun (_, g, _, _) => a.regs.contains g) = [] := fun xs => by
    rw [ha.2.1]; simp [filter_false_nil]
  have hregsBoth : (dedup ([] ++ [])).filter (fun g => a.regs.contains g && b.regs.contains g) = [] := rfl
  let joint := (dedup (wIn ++ wOut)).filter (PJoint cfg body body' a b)
  let wInS := setOf wIn
  let wOutS := setOf wOut
  let jointS := setOf joint
  have hjab : ∀ y, jointS.contains y = true → a.vals.contains y = true ∧ b.vals.contains y = true := fun y hy => by
    have hpj := (List.mem_filter.mp ((mem_setOf joint y).mp hy)).2
    simp only [PJoint, Bool.and_eq_true] at hpj
    exact ⟨hpj.1.1.1.2, hpj.1.1.2⟩
  -- optional entry `checkLoopRel` (on round 1): read-only
  simp only [hcertd] at h
  obtain ⟨st2, h2, h⟩ := ok_if_unit h
  have hst2 : st2 = st1 := by
    rcases h2 with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact (checkLoopRel_empty_spec rfl hregsBoth h2).1
    · exact h2
  subst st2
  try simp only [] at h
  -- head symbol bindings for `dedup (wIn ++ wOut)`
  ok_step h as ab3 st3 h3
  obtain ⟨a3, b3⟩ := ab3
  obtain ⟨g3, hx3, hn3, sa3, sb3, ar3, at3, al3, br3, bt3, bl3, hnot3, hmem3⟩ :=
    loopHead_spec htm0 htm1 hinv1 hlv hj1 sa1 sb1 hjab h3
  -- empty loops over regions, world = false, keep = [], certd = []
  ok_step h as ab4 st4 h4
  have hab4 : ab4 = (a3, b3) ∧ st4 = st3 := by
    change Ok (forIn (dedup ([] ++ [])) (a3, b3) _) cfg st3 ab4 st4 at h4
    have hnil : dedup ([] ++ []) = [] := rfl
    rw [hnil, List.forIn_nil, ok_pure] at h4
    exact h4
  obtain ⟨hab4, hst4⟩ := hab4; subst ab4; subst st4
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  ok_step h as ab5 st5 h5
  rw [List.forIn_nil, ok_pure] at h5; obtain ⟨hab5, hst5⟩ := h5; subst ab5; subst st5
  ok_step h as b6 st6 h6
  rw [List.forIn_nil, ok_pure] at h6; obtain ⟨hb6, hst6⟩ := h6; subst b6; subst st6
  -- erase temps from `a3`, `b3`
  let a' := eraseVals (tempInL cfg body) a3
  let b' := eraseVals (tempOutL cfg body') b3
  have sa' : SideOk E tm0 st3.store w a' := eraseVals_ok _ sa3
  have sb' : SideOk E tm1 st3.store w b' := eraseVals_ok _ sb3
  have g01 : Grown E st st1 :=
    ⟨hinv1, by rw [hs1]; exact Prefix.refl _, fun _ => hfr1, by rw [hn1]; exact Nat.le_succ _⟩
  have g03 : Grown E st st3 := g01.trans g3
  have hfr3 : Fresh st3.store st3.next := g3.fresh hfr1
  -- save exits, walk body, take back edges, restore outer exits
  ok_step h as st_bef st7 h7
  rw [ok_get] at h7; obtain ⟨hst_bef, hst7⟩ := h7; subst st_bef; subst st7
  ok_step h as saved st8 h8
  obtain ⟨hsv, hs8, hn8, hx8⟩ := takeExits_spec h8
  ok_step h as p st9 h9
  have hw := ihw E hbx hby htx hty (by rw [hs8]; exact g3.inv) (by rw [hs8, hn8]; exact hfr3) hlv
    (by rw [hs8]; exact sa') (by rw [hs8]; exact sb') h9
  ok_step h as backs st10 h10
  obtain ⟨hbk, hs10, hn10, hx10⟩ := takeExits_spec h10
  ok_step h as u11 st11 h11
  obtain ⟨hs11, hn11, hx11⟩ := restore_spec (by rw [hx10 l]; simp) h11
  have hst11 : st11.store = st9.store := by rw [hs11, hs10]
  have hnt11 : st11.next = st9.next := by rw [hn11, hn10]
  have g0_11 : Grown E st st11 :=
    (g03.trans (Grown.same g3.inv hs8 hn8)).trans (hw.grown.trans (Grown.same hw.grown.inv hst11 hnt11))
  have hfr11 : Fresh st11.store st11.next := by rw [hst11, hnt11]; exact hw.fresh
  -- `more` loop over `cfg.cert.toList` does nothing since `gIn = []`
  ok_step h as more st12 h12
  have hmore : more = [] ∧ st12 = st11 :=
    ok_forIn_inv (I := fun r s => r = [] ∧ s = st11)
      (fun _ r s res' s' ⟨hr, hs⟩ hstep => by
        subst hr hs
        simp only [List.contains_nil, Bool.not_false, Bool.true_or, ↓reduceIte] at hstep
        rw [ok_pure] at hstep; obtain ⟨rfl, rfl⟩ := hstep; exact ⟨[], rfl, rfl, rfl⟩)
      ⟨rfl, rfl⟩ h12
  obtain ⟨hmore_eq, hst12⟩ := hmore; subst more; subst st12
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  -- helpers for `same`, `fixIn`, `fixOut`
  let same (side : Nat) (x : LocalId) : Bool :=
    match (if side == 0 then a' else b').vals.get? x with
    | some vh => backs.all fun (ba, bb) => (if side == 0 then ba else bb).vals.get? x == some vh
    | none => false
  let fixIn := wIn.filter fun x => if jointS.contains x then same 0 x && same 1 x else same 0 x
  let fixOut := wOut.filter fun x => if jointS.contains x then same 0 x && same 1 x else same 1 x
  let asym := joint.any fun x => !wInS.contains x || !wOutS.contains x
  -- split on whether `loopRound` recurses or checks back edges
  have h_split := ok_if_split h; clear h
  rcases h_split with ⟨hrec, h⟩ | ⟨hrec, h⟩
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    ok_step h as u13 st13 h13
    rw [ok_modify] at h13; subst h13
    have hx13 : ({ st11 with exits := st3.exits } : St).exits = st.exits := by rw [hx3, hst1x]
    have hwIn' : ∀ x, x ∈ wIn.filter (!(setOf fixIn).contains ·) → x ∈ writesOf body ∧ cfg.mut_[0]!.contains x = true :=
      fun x hx => hwIn x (List.mem_filter.mp hx).1
    have hwOut' : ∀ x, x ∈ wOut.filter (!(setOf fixOut).contains ·) → x ∈ writesOf body' ∧ cfg.mut_[1]!.contains x = true :=
      fun x hx => hwOut x (List.mem_filter.mp hx).1
    have hjsym' : ∀ x, PJoint cfg body body' a b x = true →
        (x ∈ wIn.filter (!(setOf fixIn).contains ·) ∨ x ∈ wOut.filter (!(setOf fixOut).contains ·)) →
        (x ∉ wIn.filter (!(setOf fixIn).contains ·) → x ∉ writesOf body) ∧
        (x ∉ wOut.filter (!(setOf fixOut).contains ·) → x ∉ writesOf body') := by
      intro x hpj hor
      have hor0 : x ∈ wIn ∨ x ∈ wOut := hor.elim (fun hm => Or.inl (List.mem_filter.mp hm).1)
        (fun hm => Or.inr (List.mem_filter.mp hm).1)
      have hxj : jointS.contains x = true := by
        rw [mem_setOf]; exact List.mem_filter.mpr ⟨(mem_dedup _ _).mpr (List.mem_append.mpr hor0), hpj⟩
      -- since `x ∈ joint`, both `fixIn` and `fixOut` test `same 0 x && same 1 x`
      have hnotS : ¬ (same 0 x && same 1 x) = true := by
        intro hs
        rcases hor with hm | hm
        · have hnf := (List.mem_filter.mp hm).2
          have hfi : x ∈ fixIn := List.mem_filter.mpr ⟨(List.mem_filter.mp hm).1, by simp [hxj, hs]⟩
          rw [Bool.not_eq_true', Bool.eq_false_iff] at hnf
          exact hnf ((mem_setOf fixIn x).mpr hfi)
        · have hnf := (List.mem_filter.mp hm).2
          have hfo : x ∈ fixOut := List.mem_filter.mpr ⟨(List.mem_filter.mp hm).1, by simp [hxj, hs]⟩
          rw [Bool.not_eq_true', Bool.eq_false_iff] at hnf
          exact hnf ((mem_setOf fixOut x).mpr hfo)
      have hsub := hjsym x hpj hor0
      refine ⟨fun hni => hsub.1 fun hwi => hni (List.mem_filter.mpr ⟨hwi, ?_⟩),
              fun hno => hsub.2 fun hwo => hno (List.mem_filter.mpr ⟨hwo, ?_⟩)⟩
      · rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hm
        have := (List.mem_filter.mp ((mem_setOf fixIn x).mp hm)).2
        simp only [hxj, ↓reduceIte] at this; exact hnotS this
      · rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hm
        have := (List.mem_filter.mp ((mem_setOf fixOut x).mp hm)).2
        simp only [hxj, ↓reduceIte] at this; exact hnotS this
    simp only [List.filter_nil] at h
    have hr' := ihr E (st := { st11 with exits := st3.exits }) hbx hby htx hty g0_11.inv hfr11 hlv (ha.prefix g0_11.pre) (hb.prefix g0_11.pre)
      hwIn' hwOut' hjsym' h
    exact IPres.cont (g0_11.trans (Grown.same (st' := { st11 with exits := st3.exits }) g0_11.inv rfl rfl)) (ExitsOK.same hx13) (Frame.refl _ _) (Frame.refl _ _) (fun _ h => h) (fun _ h => h) hr'
  · change ((round + 1 < 4 || asym) && !(fixIn.isEmpty && fixOut.isEmpty && true && true && !false)) = false at hrec
    rw [checkKeep_nil, pure_bind] at h
    ok_step h as u13 st13 h13
    obtain ⟨rfl, hbacks⟩ := for_backs_checkLoopRel_spec rfl hregsBoth h13
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    -- back edges are all recorded exits of `l` from the body walk
    obtain ⟨newl, enl, pnl⟩ := hw.exits l
    rw [hx8 l] at enl; simp only [↓reduceIte, Array.empty_append] at enl
    have hbk_fr : ∀ q ∈ backs, Frame body a' q.1 ∧ Frame body' b' q.2 := by
      intro q hq; rw [hbk, enl] at hq
      obtain ⟨-, -, f1, f2⟩ := pnl q hq; exact ⟨f1, f2⟩
    -- at the final round, every `x ∈ joint` belongs to BOTH `wIn` and `wOut`
    have hsym_final : ∀ x, x ∈ joint → x ∈ wIn ∧ x ∈ wOut := by
      intro x hxj
      have ⟨hmem, hpj⟩ := List.mem_filter.mp hxj
      have hor : x ∈ wIn ∨ x ∈ wOut := List.mem_append.mp ((mem_dedup _ _).mp hmem)
      have hjsT : jointS.contains x = true := (mem_setOf joint x).mpr hxj
      have hntIn : x ∉ tempInL cfg body := by
        have h1 : (!(setOf (tempInL cfg body)).contains x) = true := by
          simp only [PJoint, Bool.and_eq_true] at hpj; exact hpj.1.2
        intro hm; rw [Bool.not_eq_true', Bool.eq_false_iff] at h1; exact h1 ((mem_setOf _ _).mpr hm)
      have hntOut : x ∉ tempOutL cfg body' := by
        have h1 : (!(setOf (tempOutL cfg body')).contains x) = true := by
          simp only [PJoint, Bool.and_eq_true] at hpj; exact hpj.2
        intro hm; rw [Bool.not_eq_true', Bool.eq_false_iff] at h1; exact h1 ((mem_setOf _ _).mpr hm)
      obtain ⟨t, ha3t, hb3t, -, -, -⟩ := (hmem3 x hmem).1 hjsT
      have ha't : a'.vals[x]? = some t := by
        rw [eraseVals_get]; simp [hntIn, ha3t]
      have hb't : b'.vals[x]? = some t := by
        rw [eraseVals_get]; simp [hntOut, hb3t]
      have hsub := hjsym x hpj hor
      apply Classical.byContradiction; intro hnot
      have hasym : asym = true := by
        simp only [asym, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        refine ⟨x, hxj, ?_⟩
        by_cases hi : x ∈ wIn
        · have ho : x ∉ wOut := fun ho => hnot ⟨hi, ho⟩
          exact Or.inr (Bool.eq_false_iff.mpr fun hm => ho ((mem_setOf wOut x).mp hm))
        · exact Or.inl (Bool.eq_false_iff.mpr fun hm => hi ((mem_setOf wIn x).mp hm))
      have hfixne : (fixIn.isEmpty && fixOut.isEmpty) = false := by
        by_cases hi : x ∈ wIn
        · have ho : x ∉ wOut := fun ho => hnot ⟨hi, ho⟩
          have hnw : x ∉ writesOf body' := hsub.2 ho
          have hsame1 : same 1 x = true := by
            simp only [same, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
            have hb't' : b'.vals.get? x = some t := hb't
            rw [hb't']; simp only [Array.all_eq_true, beq_iff_eq]
            intro i hi
            have hq : backs[i] ∈ backs := Array.getElem_mem hi
            have : backs[i].2.vals[x]? = b'.vals[x]? := (hbk_fr backs[i] hq).2 x hnw
            simpa [hb't] using this
          have hsame0 : same 0 x = true := by
            simp only [same, beq_self_eq_true, ↓reduceIte]
            have ha't' : a'.vals.get? x = some t := ha't
            rw [ha't']; simp only [Array.all_eq_true, beq_iff_eq]
            intro i hi
            have hq : backs[i] ∈ backs := Array.getElem_mem hi
            obtain ⟨t', hq1, hq2⟩ := (hbacks backs[i] hq).1 x hxj
            have hq2' : backs[i].2.vals[x]? = some t := by rw [(hbk_fr backs[i] hq).2 x hnw, hb't]
            rw [hq2'] at hq2; cases hq2; simpa using hq1
          have hxfi : x ∈ fixIn := List.mem_filter.mpr ⟨hi, by simp [hjsT, hsame0, hsame1]⟩
          have hne : fixIn.isEmpty = false := by
            cases hfi : fixIn with
            | nil => rw [hfi] at hxfi; cases hxfi
            | cons _ _ => rfl
          simp [hne]
        · have ho : x ∈ wOut := hor.resolve_left hi
          have hnw : x ∉ writesOf body := hsub.1 hi
          have hsame0 : same 0 x = true := by
            simp only [same, beq_self_eq_true, ↓reduceIte]
            have ha't' : a'.vals.get? x = some t := ha't
            rw [ha't']; simp only [Array.all_eq_true, beq_iff_eq]
            intro i hi
            have hq : backs[i] ∈ backs := Array.getElem_mem hi
            have : backs[i].1.vals[x]? = a'.vals[x]? := (hbk_fr backs[i] hq).1 x hnw
            simpa [ha't] using this
          have hsame1 : same 1 x = true := by
            simp only [same, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
            have hb't' : b'.vals.get? x = some t := hb't
            rw [hb't']; simp only [Array.all_eq_true, beq_iff_eq]
            intro i hi
            have hq : backs[i] ∈ backs := Array.getElem_mem hi
            obtain ⟨t', hq1, hq2⟩ := (hbacks backs[i] hq).1 x hxj
            have hq1' : backs[i].1.vals[x]? = some t := by rw [(hbk_fr backs[i] hq).1 x hnw, ha't]
            rw [hq1'] at hq1; cases hq1; simpa using hq2
          have hxfo : x ∈ fixOut := List.mem_filter.mpr ⟨ho, by simp [hjsT, hsame0, hsame1]⟩
          have hne : fixOut.isEmpty = false := by
            cases hfo : fixOut with
            | nil => rw [hfo] at hxfo; cases hxfo
            | cons _ _ => rfl
          simp [hne]
      simp [hasym, hfixne] at hrec
    -- `Frame body a a'` and `Frame body' b b'` now follow immediately
    have hfrA : Frame body a a' := by
      intro x hx
      have hnt : x ∉ tempInL cfg body := fun hm => hx (List.mem_filter.mp hm).1
      rw [eraseVals_get]; simp only [hnt, ↓reduceIte]
      by_cases hm : x ∈ dedup (wIn ++ wOut)
      · have hnj : jointS.contains x = false := by
          apply Bool.eq_false_iff.mpr; intro hjt
          exact hx (hwIn x (hsym_final x ((mem_setOf joint x).mp hjt)).1).1
        have hnw : wInS.contains x = false := by
          apply Bool.eq_false_iff.mpr; intro hwt
          exact hx (hwIn x ((mem_setOf wIn x).mp hwt)).1
        have := (hmem3 x hm).2 hnj |>.1
        simp only [wInS, hnw, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at this; exact this
      · exact (hnot3 x hm).1
    have hfrB : Frame body' b b' := by
      intro x hx
      have hnt : x ∉ tempOutL cfg body' := fun hm => hx (List.mem_filter.mp hm).1
      rw [eraseVals_get]; simp only [hnt, ↓reduceIte]
      by_cases hm : x ∈ dedup (wIn ++ wOut)
      · have hnj : jointS.contains x = false := by
          apply Bool.eq_false_iff.mpr; intro hjt
          exact hx (hwOut x (hsym_final x ((mem_setOf joint x).mp hjt)).2).1
        have hnw : wOutS.contains x = false := by
          apply Bool.eq_false_iff.mpr; intro hwt
          exact hx (hwOut x ((mem_setOf wOut x).mp hwt)).1
        have := (hmem3 x hm).2 hnj |>.2
        simp only [wOutS, hnw, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at this; exact this
      · exact (hnot3 x hm).2
    have hex3 : ∀ x, ex st3 x = ex st x := fun x => by simp [ex, hx3, hst1x]
    refine ⟨g0_11, hfr11, fun a2 b2 hr => ?_, fun l' => ?_⟩
    · obtain ⟨s1, s2, f1, f2⟩ := hw.fall a2 b2 hr
      rw [hst11]
      exact ⟨s1, s2, hfrA.trans f1 (fun _ h => h), hfrB.trans f2 (fun _ h => h)⟩
    · rw [hx11 l']
      by_cases hl : l' = l
      · subst hl; simp only [↓reduceIte, hsv, hex3]
        exact ⟨#[], by simp, fun q hq => by simp at hq⟩
      · simp only [hl, ↓reduceIte]
        rw [hx10 l']; simp only [hl, ↓reduceIte]
        obtain ⟨nw, en, pn⟩ := hw.exits l'
        rw [hx8 l'] at en; simp only [hl, ↓reduceIte, hex3] at en
        refine ⟨nw, en, fun q hq => ?_⟩
        obtain ⟨s1, s2, f1, f2⟩ := pn q hq
        rw [hst11]
        exact ⟨s1, s2, hfrA.trans f1 (fun _ h => h), hfrB.trans f2 (fun _ h => h)⟩

theorem loopBoth_cfip {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy} {w : Nat}
    {n : Nat} (ihr : IPlr cfg tm0 tm1 results w n) : IPl cfg tm0 tm1 results w (n + 1) := by
  intro E st st' l body body' a b res hbx hby htx hty hinv hfr hlv ha hb h
  rw [loopBoth.eq_def] at h
  simp only at h
  ok_step h as cf st0 h0
  rw [ok_read] at h0; obtain ⟨hcf, hst0⟩ := h0; subst cf; subst st0
  rw [memWrites_cfL _ _ hbx, memWrites_cfL _ _ hby] at h
  simp only [Bool.or_self] at h
  ok_step h as wIn st1 h1
  obtain ⟨hst1, hwIn⟩ := mutWrites_spec h1; subst st1; subst wIn
  ok_step h as wOut st2 h2
  obtain ⟨hst2, hwOut⟩ := mutWrites_spec h2; subst st2; subst wOut
  have hnil0 : (dedup []).filter a.regs.contains = [] := rfl
  have hnil1 : (dedup []).filter b.regs.contains = [] := rfl
  rw [hnil0, hnil1] at h
  simp only [List.isEmpty_nil, Bool.true_or, ↓reduceIte, pure_bind] at h
  refine ihr E hbx hby htx hty hinv hfr hlv ha hb ?_ ?_ ?_ h
  · intro x hx; exact List.mem_filter.mp ((mem_dedup _ _).mp hx)
  · intro x hx; exact List.mem_filter.mp ((mem_dedup _ _).mp hx)
  · intro x hpj _
    have hntIn : x ∉ tempInL cfg body := by
      have h1 : (!(setOf (tempInL cfg body)).contains x) = true := by
        simp only [PJoint, Bool.and_eq_true] at hpj; exact hpj.1.2
      intro hm; rw [Bool.not_eq_true', Bool.eq_false_iff] at h1; exact h1 ((mem_setOf _ _).mpr hm)
    have hntOut : x ∉ tempOutL cfg body' := by
      have h1 : (!(setOf (tempOutL cfg body')).contains x) = true := by
        simp only [PJoint, Bool.and_eq_true] at hpj; exact hpj.2
      intro hm; rw [Bool.not_eq_true', Bool.eq_false_iff] at h1; exact h1 ((mem_setOf _ _).mpr hm)
    refine ⟨fun hni hwb => hni ?_, fun hno hwb => hno ?_⟩
    · rw [mem_dedup, List.mem_filter]; refine ⟨hwb, ?_⟩
      apply Classical.byContradiction; intro hnm; apply hntIn
      exact List.mem_filter.mpr ⟨hwb, by simp [Bool.eq_false_iff.mpr hnm]⟩
    · rw [mem_dedup, List.mem_filter]; refine ⟨hwb, ?_⟩
      apply Classical.byContradiction; intro hnm; apply hntOut
      exact List.mem_filter.mpr ⟨hwb, by simp [Bool.eq_false_iff.mpr hnm]⟩

/-- `walk`'s step at a guard the linear engine removed (as it elaborates). -/
theorem ok_linstep {n : Nat} {c : Operand} {a1 b1 : Side} {xs1 ys1 : List Inst} {k : Nat}
    {cfg : Cfg} {st st' : St} {r : Option (Side × Side)}
    (h : Ok (do
      let ca ← use 0 a1 c
      let a ← assumeCond a1 ca false
      let b ← assumeCond b1 ca false
      let s ← showTerm 3 ca
      noteRemoved k a1 ca s
      walk n xs1 ys1 a b) cfg st r st') :
    ∃ ca st1 a2 st2 b2 st3 st4, Ok (use 0 a1 c) cfg st ca st1 ∧ Ok (assumeCond a1 ca false) cfg st1 a2 st2 ∧
      Ok (assumeCond b1 ca false) cfg st2 b2 st3 ∧ st4.store = st3.store ∧ st4.next = st3.next ∧
      st4.exits = st3.exits ∧ Ok (walk n xs1 ys1 a2 b2) cfg st4 r st' := by
  ok_step h as ca st1 h1
  ok_step h as a2 st2 h2
  ok_step h as b2 st3 h3
  ok_step h as str st4 h4
  rw [RO.showTerm 3 ca cfg st3 str st4 h4] at h
  ok_step h as u st5 h5
  obtain ⟨hs5, hn5, he5⟩ := noteRemoved_spec h5
  exact ⟨ca, st1, a2, st2, b2, st3, st5, h1, h2, h3, hs5, hn5, he5, h⟩

/-- `walk`'s step at an `assume` of the output only (as it elaborates). -/
theorem ok_oassume {n : Nat} {c : Operand} {a1 b1 : Side} {xs1 ys1 : List Inst}
    {cfg : Cfg} {st st' : St} {r : Option (Side × Side)}
    (h : Ok (do
      let cb ← use 1 b1 c
      let d ← decideCond b1 cb
      if (d == some true) = true then walk n xs1 ys1 a1 b1
        else do
          throw "an assume of the output is not justified"
          walk n xs1 ys1 a1 b1) cfg st r st') :
    ∃ cb st1, Ok (use 1 b1 c) cfg st cb st1 ∧ Ok (decideCond b1 cb) cfg st1 (some true) st1 ∧
      Ok (walk n xs1 ys1 a1 b1) cfg st1 r st' := by
  ok_step h as cb st1 h1
  ok_step h as d st2 h2
  have e2 := RO.decideCond b1 cb cfg st1 d st2 h2
  subst st2
  split at h
  · next hd =>
    have : d = some true := by simpa using hd
    subst this
    exact ⟨cb, st1, h1, h2, h⟩
  · exact absurd h not_ok_throw_bind

theorem ExitsOK.mono {E : Env} {tm0 tm1 : Std.HashMap LocalId VTy} {w : Nat}
    {xs ys xs1 ys1 : List Inst} {a b a1 b1 : Side} {st st' : St}
    (h : ExitsOK E tm0 tm1 w xs1 ys1 a1 b1 st st') (fa : Frame xs a a1) (fb : Frame ys b b1)
    (wa : ∀ x, x ∈ writesOf xs1 → x ∈ writesOf xs) (wb : ∀ x, x ∈ writesOf ys1 → x ∈ writesOf ys) :
    ExitsOK E tm0 tm1 w xs ys a b st st' := fun l => by
  obtain ⟨new, e, p⟩ := h l
  exact ⟨new, e, fun q hq => by
    obtain ⟨s1, s2, f1, f2⟩ := p q hq
    exact ⟨s1, s2, fa.trans f1 wa, fb.trans f2 wb⟩⟩

theorem Frame.of_vals {xs : List Inst} {a a' : Side} (h : a'.vals = a.vals) : Frame xs a a' :=
  fun x _ => by rw [h]

theorem SideOk.of_fields {E : Env} {tm : Std.HashMap LocalId VTy} {S : Store} {w : Nat} {s s' : Side}
    (h : SideOk E tm S w s) (hv : s'.vals = s.vals) (hr : s'.regs = s.regs) (hw : s'.world = s.world) :
    SideOk E tm S w s' :=
  ⟨h.1.of_vals hv, by rw [hr]; exact h.2.1, by rw [hw]; exact h.2.2⟩

theorem writes_tail {i : Inst} {xs : List Inst} {x : LocalId} (h : x ∈ writesOf xs) : x ∈ writesOf (i :: xs) := by
  simp only [writesOf, List.mem_append]; exact Or.inr h

theorem writes_ite_t {c : Operand} {t e xs : List Inst} {x : LocalId} (h : x ∈ writesOf t) :
    x ∈ writesOf (Inst.ite c t e :: xs) := by
  simp only [writesOf, writesOfI, List.mem_append]; exact Or.inl (Or.inl h)

theorem writes_ite_e {c : Operand} {t e xs : List Inst} {x : LocalId} (h : x ∈ writesOf e) :
    x ∈ writesOf (Inst.ite c t e :: xs) := by
  simp only [writesOf, writesOfI, List.mem_append]; exact Or.inl (Or.inr h)

theorem writes_block {l : String} {b xs : List Inst} {x : LocalId} (h : x ∈ writesOf b) :
    x ∈ writesOf (Inst.block l b :: xs) := by
  simp only [writesOf, writesOfI, List.mem_append]; exact Or.inl h

theorem ExitsOK.addExit {E : Env} {tm0 tm1 : Std.HashMap LocalId VTy} {w : Nat} {xs ys : List Inst}
    {a b : Side} {cfg : Cfg} {st st' : St} {l : String} {p : Side × Side} {u : Unit}
    (h : Ok (addExit l p) cfg st u st') (s1 : SideOk E tm0 st.store w p.1) (s2 : SideOk E tm1 st.store w p.2)
    (f1 : Frame xs a p.1) (f2 : Frame ys b p.2) : ExitsOK E tm0 tm1 w xs ys a b st st' := by
  obtain ⟨hs, -, hx⟩ := addExit_spec h
  intro l'
  rw [hx l']
  by_cases hl : l' = l
  · simp only [hl, ↓reduceIte]
    exact ⟨#[p], rfl, fun q hq => by
      simp only [List.mem_singleton, Array.mem_def] at hq; subst hq
      rw [hs]; exact ⟨s1, s2, f1, f2⟩⟩
  · simp only [hl, ↓reduceIte]; exact ⟨#[], by simp, fun q hq => by simp at hq⟩

theorem eraseVals_frame {l : String} {bb xs : List Inst} {a : Side} :
    Frame (Inst.block l bb :: xs) a (eraseVals (writesOf bb) a) := fun x hx => by
  rw [eraseVals_get]
  have : x ∉ writesOf bb := fun hm => hx (writes_block hm)
  simp [this]

theorem walk_cfip_step {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy} {w : Nat}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1) {n : Nat}
    (ihw : IPw cfg tm0 tm1 results w n) (ihb : IPb cfg tm0 tm1 results w n)
    (ihl : IPl cfg tm0 tm1 results w n) :
    IPw cfg tm0 tm1 results w (n + 1) := by
  intro E st st' xs ys a b res hbx hby htx hty hinv hfr hlv ha hb h
  rw [walk.eq_def] at h
  simp only at h
  ok_step h as pa st1 h1
  obtain ⟨ia, xs', a1⟩ := pa
  have hx1 := (XK.advance _ _ _).run _ _ _ _ h1
  obtain ⟨g1, ta1, ra1, wa1, hst1, hbx1, htx1, fra1, wra1⟩ := advance_cfip hbx htx hinv ha.1 h1
  simp only at h
  ok_step h as g st1' hg
  obtain ⟨hst, hgs, -⟩ := removedGuard_spec hg
  rw [hst] at h
  cases g with
  | some kc =>
    -- a guard the linear engine removed: both sides know its condition is false, and the
    -- output goes on from where it was
    obtain ⟨k, c⟩ := kc
    obtain ⟨rs, rfl, -⟩ := hgs k c rfl
    simp only at h
    obtain ⟨ca, st3, a2, st4, b2, st5, st6, h3, h4, h5, hs6, hn6, hx6, hw⟩ := ok_linstep h
    simp only [pushBack] at htx1 hbx1
    unfold FlowSem.AllTy at htx1
    obtain ⟨⟨vw, htc⟩, htx', -, -⟩ := htx1
    unfold CfL CfI at hbx1
    obtain ⟨-, hbx'⟩ := hbx1
    have sa1 : SideOk E tm0 st1.store w a1 := ⟨ta1, by rw [ra1]; exact ha.2.1, by rw [wa1]; exact ha.2.2⟩
    obtain ⟨g3, l3, -⟩ := use_ip g1.inv sa1.1 htc h3
    have x3 := (XK.use _ _ _).run _ _ _ _ h3
    obtain ⟨hs4, hv4, hr4, hw4, -⟩ := assumeCond_spec g3.inv l3 h4
    subst st4
    obtain ⟨hs5, hv5, hr5, hw5, -⟩ := assumeCond_spec g3.inv l3 h5
    subst st5
    have g6 : Grown E st1 st6 := g3.trans (Grown.same g3.inv hs6 hn6)
    exact IPres.cont (g1.trans g6) (ExitsOK.same (by rw [hx6, x3, hx1]))
      (Frame.trans fra1 (Frame.of_vals hv4) wra1) (Frame.of_vals hv5)
      (fun x hx => wra1 x (writes_tail hx)) (fun _ h => h)
      (ihw E hbx' hby htx' hty g6.inv (g6.fresh (g1.fresh hfr)) hlv
        ((sa1.prefix g6.pre).of_fields hv4 hr4 hw4)
        ((hb.prefix (g1.pre.trans g6.pre)).of_fields hv5 hr5 hw5) hw)
  | none =>
  simp only at h
  ok_step h as pb st2 h2
  obtain ⟨ib, ys', b1⟩ := pb
  have hx2 := (XK.advance _ _ _).run _ _ _ _ h2
  obtain ⟨g2, tb1, rb1, wb1, hst2, hby1, hty1, frb1, wrb1⟩ := advance_cfip hby hty g1.inv
    (hb.1.prefix g1.pre) h2
  simp only at h
  have g12 := g1.trans g2
  have hfr2 := g12.fresh hfr
  have hx12 : st2.exits = st.exits := by rw [hx2, hx1]
  have sa1 : SideOk E tm0 st2.store w a1 :=
    ⟨ta1.prefix g2.pre, by rw [ra1]; exact ha.2.1, by rw [wa1]; exact ha.2.2⟩
  have sb1 : SideOk E tm1 st2.store w b1 := ⟨tb1, by rw [rb1]; exact hb.2.1, by rw [wb1]; exact hb.2.2⟩
  -- going on from `st2` with the lists after both stops
  have hx02 : ExitsOK E tm0 tm1 w xs ys a b st st2 := ExitsOK.same hx12
  have cont : ∀ {st3 : St} {xs1 ys1 : List Inst} {a2 b2 : Side}, Grown E st2 st3 →
      ExitsOK E tm0 tm1 w (pushBack ia xs') (pushBack ib ys') a1 b1 st2 st3 →
      Frame (pushBack ia xs') a1 a2 → Frame (pushBack ib ys') b1 b2 →
      (∀ x, x ∈ writesOf xs1 → x ∈ writesOf (pushBack ia xs')) →
      (∀ x, x ∈ writesOf ys1 → x ∈ writesOf (pushBack ib ys')) →
      IPres E tm0 tm1 w xs1 ys1 a2 b2 st3 st' res → IPres E tm0 tm1 w xs ys a b st st' res := by
    intro st3 xs1 ys1 a2 b2 g3 hx3 fa fb wa wb hr
    have hx03 := hx02.trans g3.pre hx3 fra1 frb1 wra1 wrb1
    exact IPres.cont (g12.trans g3) hx03 (Frame.trans fra1 fa wra1) (Frame.trans frb1 fb wrb1)
      (fun x hx => wra1 x (wa x hx)) (fun x hx => wrb1 x (wb x hx)) hr
  have fin : ∀ {st3 : St}, Grown E st2 st3 → Fresh st3.store st3.next →
      ExitsOK E tm0 tm1 w (pushBack ia xs') (pushBack ib ys') a1 b1 st2 st3 → st' = st3 → res = none →
      IPres E tm0 tm1 w xs ys a b st st' res := by
    intro st3 g3 hf3 hx3 hst hr
    subst hst hr
    exact IPres.stop (g12.trans g3) hf3 (hx02.trans g3.pre hx3 fra1 frb1 wra1 wrb1)
  -- the throws of the dispatch: no successful run
  have thrown : ∀ {α β : Type} {x : M α} {e : α → String} {k : Unit → M β} {s0 b' st''},
      ¬ Ok (x >>= fun d => throw (e d) >>= k) cfg s0 b' st'' := by
    intro α β x e k s0 b' st'' hh
    ok_step hh as d st3 h3
    exact not_ok_throw_bind hh
  have thrown2 : ∀ {α γ β : Type} {x : M α} {y : M γ} {e : α → γ → String} {k : Unit → M β}
      {s0 b' st''}, ¬ Ok (x >>= fun d1 => y >>= fun d2 => throw (e d1 d2) >>= k) cfg s0 b' st'' := by
    intro α γ β x y e k s0 b' st'' hh
    ok_step hh as d st3 h3
    ok_step hh as d' st4 h4
    exact not_ok_throw_bind hh
  -- going on with `walk` from a later point
  have go : ∀ {st3 : St} {xs1 ys1 : List Inst} {a2 b2 : Side}, Grown E st2 st3 →
      ExitsOK E tm0 tm1 w (pushBack ia xs') (pushBack ib ys') a1 b1 st2 st3 →
      Frame (pushBack ia xs') a1 a2 → Frame (pushBack ib ys') b1 b2 →
      (∀ x, x ∈ writesOf xs1 → x ∈ writesOf (pushBack ia xs')) →
      (∀ x, x ∈ writesOf ys1 → x ∈ writesOf (pushBack ib ys')) →
      CfL xs1 → CfL ys1 → FlowSem.AllTy tm0 results xs1 → FlowSem.AllTy tm1 results ys1 →
      SideOk E tm0 st3.store w a2 → SideOk E tm1 st3.store w b2 →
      Ok (walk n xs1 ys1 a2 b2) cfg st3 res st' → IPres E tm0 tm1 w xs ys a b st st' res :=
    fun g3 hx3 fa fb wa wb c1 c2 t1 t2 s1 s2 hw =>
      cont g3 hx3 fa fb wa wb (ihw E c1 c2 t1 t2 g3.inv (g3.fresh hfr2) hlv s1 s2 hw)
  -- an `assume` of the output only: decided true on its side
  have oassume : ∀ (c : Operand) (org : String), ib = some (.assume c org) →
      ∀ {st3 : St}, Ok (walk n (pushBack ia xs') ys' a1 b1) cfg st3 res st' → Grown E st2 st3 →
        st3.exits = st2.exits → IPres E tm0 tm1 w xs ys a b st st' res := by
    intro c org hib st3 hw g3 hx3
    subst hib
    simp only [pushBack] at hby1 hty1
    unfold CfL at hby1
    unfold FlowSem.AllTy at hty1
    exact go g3 (ExitsOK.same hx3) (Frame.refl _ _) (Frame.refl _ _) (fun _ h => h)
      (fun x hx => by simp only [pushBack, writesOf, writesOfI, List.nil_append]; exact hx)
      hbx1 hby1.2 htx1 hty1.2.1 (sa1.prefix g3.pre) (sb1.prefix g3.pre) hw
  have oassume' : ∀ (c : Operand) (org : String), ib = some (.assume c org) →
      Ok (do
        let cb ← use 1 b1 c
        let d ← decideCond b1 cb
        if (d == some true) = true then walk n (pushBack ia xs') ys' a1 b1
          else do
            throw "an assume of the output is not justified"
            walk n (pushBack ia xs') ys' a1 b1) cfg st2 res st' →
      IPres E tm0 tm1 w xs ys a b st st' res := by
    intro c org hib h
    obtain ⟨cb, st3, h3, -, hw⟩ := ok_oassume h
    have hty1' := hty1
    rw [hib] at hty1'
    simp only [pushBack, FlowSem.AllTy, FlowSem.InstTy] at hty1'
    obtain ⟨⟨vw, htc⟩, -, -⟩ := hty1'
    obtain ⟨g3, -, -⟩ := use_ip g12.inv sb1.1 htc h3
    exact oassume c org hib hw g3 ((XK.use _ _ _).run _ _ _ _ h3)
  cases ia with
  | none =>
    simp only [StopC] at hst1; subst hst1
    cases ib with
    | none =>
      simp only [StopC] at hst2; subst hst2
      simp only at h
      rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨g12, hfr2, fun a' b' hab => by
        simp only [Option.some.injEq, Prod.mk.injEq] at hab; obtain ⟨rfl, rfl⟩ := hab
        exact ⟨sa1, sb1, fra1, frb1⟩, hx02⟩
    | some j =>
      rcases hst2 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl⟩ | ⟨l, bb, rfl⟩ | ⟨l, bb, rfl⟩ |
        ⟨l, rfl⟩ | ⟨c, l, rfl⟩ | ⟨c, org, rfl⟩
      iterate 7 (· simp only at h; exact absurd h thrown)
      · simp only at h; exact oassume' c org rfl h
  | some i =>
    rcases hst1 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl⟩ | ⟨l, bb, rfl⟩ | ⟨l, bb, rfl⟩ |
      ⟨l, rfl⟩ | ⟨c, l, rfl⟩ | ⟨c, org, rfl⟩
    · -- a return
      cases ib with
      | none => simp only at h; exact absurd h thrown
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        · simp only at h
          simp only [pushBack] at htx1 hty1
          unfold FlowSem.AllTy at htx1 hty1
          obtain ⟨⟨hla, hza⟩, -, -⟩ := htx1
          obtain ⟨⟨hlb, hzb⟩, -, -⟩ := hty1
          ok_step h as ta st3 h3
          have g3 := mapM_use_ip vs results g12.inv sa1.1 hla hza h3
          have x3 := (XK.mapM (f := use 0 a1) (fun _ => XK.use _ _ _) vs).run _ _ _ _ h3
          ok_step h as u st4 h4
          rw [RO.noEscape a1 ta "a return" cfg st3 u st4 h4] at h
          ok_step h as u st5 h5
          rw [RO.noEscape b1 ta "a return" cfg st3 u st5 h5] at h
          ok_step h as tb st6 h6
          have g6 := mapM_use_ip vs' results g3.inv (sb1.1.prefix g3.pre) hlb hzb h6
          have x6 := (XK.mapM (f := use 1 b1) (fun _ => XK.use _ _ _) vs').run _ _ _ _ h6
          ok_step h as u st7 h7
          rw [RO.eqTerms _ ta tb cfg st6 u st7 h7] at h
          ok_step h as u st8 h8
          rw [RO.worldDiff a1 b1 _ cfg st6 u st8 h8] at h
          rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          exact fin (g3.trans g6) ((g3.trans g6).fresh hfr2) (ExitsOK.same (by rw [x6, x3])) rfl rfl
        iterate 6 (· simp only at h; exact absurd h thrown2)
        · simp only at h; exact oassume' c' org' rfl h
    · -- a trap
      cases ib with
      | none => simp only at h; exact absurd h thrown
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        · simp only at h; exact absurd h thrown2
        · simp only at h
          split at h
          · split at h
            · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
              exact fin (Grown.refl g12.inv) hfr2 (ExitsOK.same rfl) rfl rfl
            · exact absurd h not_ok_throw_bind
          · exact absurd h not_ok_throw_bind
        iterate 5 (· simp only at h; exact absurd h thrown2)
        · simp only at h; exact oassume' c' org' rfl h
    · -- a branch: both sides branch
      simp only [pushBack] at htx1 hbx1
      have htx0 := htx1
      have hbx0 := hbx1
      unfold FlowSem.AllTy at htx1
      obtain ⟨⟨vw, htc⟩, htx', htt, hte⟩ := htx1
      unfold CfL CfI at hbx1
      obtain ⟨⟨hbt, hbe⟩, hbx'⟩ := hbx1
      cases ib with
      | none => simp only at h; exact absurd h thrown
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        iterate 2 (· simp only at h; exact absurd h thrown2)
        · -- both branch: one condition, both arms walked, then the join
          simp only at h
          simp only [pushBack] at hty1 hby1
          unfold FlowSem.AllTy at hty1
          obtain ⟨⟨vw', htc'⟩, hty', htt', hte'⟩ := hty1
          unfold CfL CfI at hby1
          obtain ⟨⟨hbt', hbe'⟩, hby'⟩ := hby1
          ok_step h as ca st3 h3
          obtain ⟨g3, l3, -⟩ := use_ip g12.inv sa1.1 htc h3
          ok_step h as cb st4 h4
          obtain ⟨g4, l4, -⟩ := use_ip g3.inv (sb1.1.prefix g3.pre) htc' h4
          have x4 : st4.exits = st2.exits := by
            rw [(XK.use _ _ _).run _ _ _ _ h4, (XK.use _ _ _).run _ _ _ _ h3]
          have g34 := g3.trans g4
          have l3' : ca < st4.store.nodes.size := Nat.lt_of_lt_of_le l3 g4.pre.1
          have hfr4 := g34.fresh hfr2
          split at h
          · ok_step h as aT st5 h5
            obtain ⟨hs5, hv5, hr5, hw5, -⟩ := assumeCond_spec g4.inv l3' h5
            subst st5
            ok_step h as bT st6 h6
            obtain ⟨hs6, hv6, hr6, hw6, -⟩ := assumeCond_spec g4.inv l3' h6
            subst st6
            ok_step h as pt st7 h7
            have r7 := ihw E hbt hbt' htt htt' g4.inv hfr4 hlv
              ((sa1.prefix g34.pre).of_fields hv5 hr5 hw5) ((sb1.prefix g34.pre).of_fields hv6 hr6 hw6) h7
            have l7 : ca < st7.store.nodes.size := Nat.lt_of_lt_of_le l3' r7.grown.pre.1
            ok_step h as aE st8 h8
            obtain ⟨hs8, hv8, hr8, hw8, -⟩ := assumeCond_spec r7.grown.inv l7 h8
            subst st8
            ok_step h as bE st9 h9
            obtain ⟨hs9, hv9, hr9, hw9, -⟩ := assumeCond_spec r7.grown.inv l7 h9
            subst st9
            ok_step h as pe st10 h10
            have g47 := g34.trans r7.grown
            have r10 := ihw E hbe hbe' hte hte' r7.grown.inv r7.fresh hlv
              ((sa1.prefix g47.pre).of_fields hv8 hr8 hw8) ((sb1.prefix g47.pre).of_fields hv9 hr9 hw9) h10
            ok_step h as jr st13 h13
            rw [joinPathsLazy2_eq] at h13
            -- the paths that fall through, each from the branch's state
            have hpaths : ∀ p ∈ [pt, pe].filterMap id,
                (SideOk E tm0 st10.store w p.1 ∧ SideOk E tm1 st10.store w p.2) ∧
                (∀ x, x ∉ writesOf (t ++ e) → p.1.vals[x]? = a1.vals[x]?) ∧
                (∀ x, x ∉ writesOf (t' ++ e') → p.2.vals[x]? = b1.vals[x]?) := by
              intro p hp
              simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hp
              obtain ⟨q, hq, hqp⟩ := hp
              rcases hq with rfl | rfl
              · obtain ⟨sa, sb, fa, fb⟩ := r7.fall p.1 p.2 hqp
                refine ⟨⟨sa.prefix r10.grown.pre, sb.prefix r10.grown.pre⟩, fun x hx => ?_, fun x hx => ?_⟩
                · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.1, hv5]
                · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.1, hv6]
              · obtain ⟨sa, sb, fa, fb⟩ := r10.fall p.1 p.2 hqp
                refine ⟨⟨sa, sb⟩, fun x hx => ?_, fun x hx => ?_⟩
                · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.2, hv8]
                · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.2, hv9]
            obtain ⟨g13, hfr13, hjr⟩ := joinPathsLazy_ip htm0 htm1 r10.grown.inv r10.fresh
              (fun p hp => (hpaths p hp).1)
              (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
              (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx]) h13
            have x13 := (XK.joinPathsLazy _ _ _ _).run _ _ _ _ h13
            -- the exits of both arms, from the branch's state
            have ex13 : ExitsOK E tm0 tm1 w (Inst.ite c t e :: xs') (Inst.ite c' t' e' :: ys') a1 b1 st2 st13 := by
              have e1 : ExitsOK E tm0 tm1 w (Inst.ite c t e :: xs') (Inst.ite c' t' e' :: ys') a1 b1 st2 st4 :=
                ExitsOK.same x4
              have e2 := r7.exits.mono (xs := Inst.ite c t e :: xs') (ys := Inst.ite c' t' e' :: ys')
                (a := a1) (b := b1) (Frame.of_vals hv5) (Frame.of_vals hv6)
                (fun x hx => writes_ite_t hx) (fun x hx => writes_ite_t hx)
              have e3 := r10.exits.mono (xs := Inst.ite c t e :: xs') (ys := Inst.ite c' t' e' :: ys')
                (a := a1) (b := b1) (Frame.of_vals hv8) (Frame.of_vals hv9)
                (fun x hx => writes_ite_e hx) (fun x hx => writes_ite_e hx)
              have e4 : ExitsOK E tm0 tm1 w (Inst.ite c t e :: xs') (Inst.ite c' t' e' :: ys') a1 b1 st10 st13 :=
                ExitsOK.same x13
              exact ((e1.trans r7.grown.pre e2 (Frame.refl _ _) (Frame.refl _ _) (fun _ h => h) (fun _ h => h)).trans
                r10.grown.pre e3 (Frame.refl _ _) (Frame.refl _ _) (fun _ h => h) (fun _ h => h)).trans
                g13.pre e4 (Frame.refl _ _) (Frame.refl _ _) (fun _ h => h) (fun _ h => h)
            have gall : Grown E st2 st13 := ((g34.trans r7.grown).trans r10.grown).trans g13
            rcases jr with _ | ⟨a2, b2⟩
            · simp only at h
              rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
              exact fin gall hfr13 ex13 rfl rfl
            · simp only at h
              obtain ⟨sa2, sb2, fa2, fb2⟩ := hjr a2 b2 rfl
              -- some path fell through
              obtain ⟨p, hp⟩ : ∃ p, p ∈ [pt, pe].filterMap id := joinPathsLazy_nonempty h13
              refine go gall ex13 (fun x hx => ?_) (fun x hx => ?_) (fun x hx => writes_tail hx)
                (fun x hx => writes_tail hx) hbx' hby' htx' hty' sa2 sb2 h
              · have hte : x ∉ writesOf (t ++ e) := by
                  rw [writesOf_append, List.mem_append]
                  exact fun hh => hh.elim (fun hm => hx (writes_ite_t hm)) (fun hm => hx (writes_ite_e hm))
                rw [fa2 x hte p hp, (hpaths p hp).2.1 x hte]
              · have hte : x ∉ writesOf (t' ++ e') := by
                  rw [writesOf_append, List.mem_append]
                  exact fun hh => hh.elim (fun hm => hx (writes_ite_t hm)) (fun hm => hx (writes_ite_e hm))
                rw [fb2 x hte p hp, (hpaths p hp).2.2 x hte]
          · exact absurd h thrown2
        iterate 4 (· simp only at h; exact absurd h thrown2)
        · simp only at h; exact oassume' c' org' rfl h
    · -- a block: both sides, or ghost code of the input
      simp only [pushBack] at htx1 hbx1
      unfold FlowSem.AllTy at htx1
      obtain ⟨-, htx', htb⟩ := htx1
      unfold CfL CfI at hbx1
      obtain ⟨hbb, hbx'⟩ := hbx1
      have ghost : Ok (walk n xs' (pushBack ib ys') (eraseVals (writesOf bb) a1) b1) cfg st2 res st' →
          IPres E tm0 tm1 w xs ys a b st st' res := fun hw =>
        go (Grown.refl g12.inv) (ExitsOK.same rfl) eraseVals_frame (Frame.refl _ _)
          (fun x hx => writes_tail hx) (fun _ h => h) hbx' hby1 htx' hty1 (eraseVals_ok _ sa1) sb1 hw
      have ghost' : Ok (if isGhost l = true then
          if ghostPure [l] bb = true then walk n xs' (pushBack ib ys') (eraseVals (writesOf bb) a1) b1
          else do
            throw (toString "ghost block " ++ toString l ++ toString " may be observed")
            walk n xs' (pushBack ib ys') (eraseVals (writesOf bb) a1) b1
        else do
          throw (toString "block " ++ toString l ++ toString ": the sides differ")
          if ghostPure [l] bb = true then walk n xs' (pushBack ib ys') (eraseVals (writesOf bb) a1) b1
          else do
            throw (toString "ghost block " ++ toString l ++ toString " may be observed")
            walk n xs' (pushBack ib ys') (eraseVals (writesOf bb) a1) b1) cfg st2 res st' →
          IPres E tm0 tm1 w xs ys a b st st' res := by
        intro hw
        split at hw
        · split at hw
          · exact ghost hw
          · exact absurd hw not_ok_throw_bind
        · exact absurd hw not_ok_throw_bind
      cases ib with
      | none => simp only at h; exact ghost' h
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        iterate 3 (· simp only at h; exact ghost' h)
        · simp only at h
          split at h
          · -- both sides: the block, then on from its join
            simp only [pushBack] at hty1 hby1
            unfold FlowSem.AllTy at hty1
            obtain ⟨-, hty', htb'⟩ := hty1
            unfold CfL CfI at hby1
            obtain ⟨hbb', hby'⟩ := hby1
            ok_step h as rb st3 h3
            have r3 := ihb E hbb hbb' htb htb' g12.inv hfr2 hlv sa1 sb1 h3
            have ex3 := r3.exits.mono (xs := Inst.block l bb :: xs') (ys := Inst.block l' bb' :: ys')
              (a := a1) (b := b1) (Frame.refl _ _) (Frame.refl _ _) (fun x hx => writes_block hx)
              (fun x hx => writes_block hx)
            rcases rb with _ | ⟨a2, b2⟩
            · simp only at h
              rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
              exact fin r3.grown r3.fresh ex3 rfl rfl
            · simp only at h
              obtain ⟨sa2, sb2, fa2, fb2⟩ := r3.fall a2 b2 rfl
              exact go r3.grown ex3 (fun x hx => fa2 x (fun hm => hx (writes_block hm)))
                (fun x hx => fb2 x (fun hm => hx (writes_block hm))) (fun x hx => writes_tail hx)
                (fun x hx => writes_tail hx) hbx' hby' htx' hty' sa2 sb2 h
          · exact ghost' h
        iterate 3 (· simp only at h; exact ghost' h)
        · simp only at h; exact oassume' c' org' rfl h
    · -- a loop
      cases ib with
      | none => simp only at h; exact absurd h thrown
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        iterate 4 (· simp only at h; exact absurd h thrown2)
        · simp only at h
          split at h
          · simp only [pushBack] at htx1 hbx1 hty1 hby1
            unfold FlowSem.AllTy at htx1 hty1
            obtain ⟨-, htx', htb⟩ := htx1
            obtain ⟨-, hty', htb'⟩ := hty1
            unfold CfL CfI at hbx1 hby1
            obtain ⟨hbb, hbx'⟩ := hbx1
            obtain ⟨hbb', hby'⟩ := hby1
            ok_step h as rb st3 h3
            have r3 := ihl E hbb hbb' htb htb' g12.inv hfr2 hlv sa1 sb1 h3
            have ex3 := r3.exits.mono (xs := Inst.loop l bb :: xs') (ys := Inst.loop l' bb' :: ys')
              (a := a1) (b := b1) (Frame.refl _ _) (Frame.refl _ _) (fun x hx => writes_loop hx)
              (fun x hx => writes_loop hx)
            rcases rb with _ | ⟨a2, b2⟩
            · simp only at h
              rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
              exact fin r3.grown r3.fresh ex3 rfl rfl
            · simp only at h
              obtain ⟨sa2, sb2, fa2, fb2⟩ := r3.fall a2 b2 rfl
              exact go r3.grown ex3 (fun x hx => fa2 x (fun hm => hx (writes_loop hm)))
                (fun x hx => fb2 x (fun hm => hx (writes_loop hm))) (fun x hx => writes_tail hx)
                (fun x hx => writes_tail hx) hbx' hby' htx' hty' sa2 sb2 h
          · exact absurd h not_ok_throw_bind
        iterate 2 (· simp only at h; exact absurd h thrown2)
        · simp only at h; exact oassume' c' org' rfl h
    · -- a branch out
      cases ib with
      | none => simp only at h; exact absurd h thrown
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        iterate 5 (· simp only at h; exact absurd h thrown2)
        · simp only at h
          split at h
          · ok_step h as u st3 h3
            obtain ⟨hs3, hn3, -⟩ := addExit_spec h3
            rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
            exact fin (Grown.same g12.inv hs3 hn3) (by rw [hs3, hn3]; exact hfr2)
              (ExitsOK.addExit h3 sa1 sb1 (Frame.refl _ _) (Frame.refl _ _)) rfl rfl
          · exact absurd h not_ok_throw_bind
        iterate 1 (· simp only at h; exact absurd h thrown2)
        · simp only at h; exact oassume' c' org' rfl h
    · -- a conditional branch out
      cases ib with
      | none => simp only at h; exact absurd h thrown
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        iterate 6 (· simp only at h; exact absurd h thrown2)
        · simp only at h
          simp only [pushBack] at htx1 hty1 hbx1 hby1
          unfold FlowSem.AllTy at htx1 hty1
          obtain ⟨⟨vw, htc⟩, htx', -⟩ := htx1
          obtain ⟨⟨vw', htc'⟩, hty', -⟩ := hty1
          split at h
          · ok_step h as ca st3 h3
            obtain ⟨g3, l3, -⟩ := use_ip g12.inv sa1.1 htc h3
            ok_step h as cb st4 h4
            obtain ⟨g4, l4, -⟩ := use_ip g3.inv (sb1.1.prefix g3.pre) htc' h4
            have x4 : st4.exits = st2.exits := by
              rw [(XK.use _ _ _).run _ _ _ _ h4, (XK.use _ _ _).run _ _ _ _ h3]
            have g34 := g3.trans g4
            have l3' : ca < st4.store.nodes.size := Nat.lt_of_lt_of_le l3 g4.pre.1
            split at h
            · ok_step h as aT st5 h5
              obtain ⟨hs5, hv5, hr5, hw5, -⟩ := assumeCond_spec g4.inv l3' h5
              subst st5
              ok_step h as bT st6 h6
              obtain ⟨hs6, hv6, hr6, hw6, -⟩ := assumeCond_spec g4.inv l3' h6
              subst st6
              ok_step h as u st7 h7
              obtain ⟨hs7, hn7, -⟩ := addExit_spec h7
              have ex7 := ExitsOK.addExit (xs := Inst.brIf c l :: xs') (ys := Inst.brIf c' l' :: ys')
                (a := a1) (b := b1) h7 ((sa1.prefix g34.pre).of_fields hv5 hr5 hw5)
                ((sb1.prefix g34.pre).of_fields hv6 hr6 hw6) (Frame.of_vals hv5) (Frame.of_vals hv6)
              have g7 : Grown E st2 st7 := g34.trans (Grown.same g4.inv hs7 hn7)
              ok_step h as aE st8 h8
              obtain ⟨hs8, hv8, hr8, hw8, -⟩ := assumeCond_spec g7.inv (by rw [hs7]; exact l3') h8
              subst st8
              ok_step h as bE st9 h9
              obtain ⟨hs9, hv9, hr9, hw9, -⟩ := assumeCond_spec g7.inv (by rw [hs7]; exact l3') h9
              subst st9
              exact go g7 ((ExitsOK.same x4).trans (by rw [hs7]; exact Prefix.refl _) ex7 (Frame.refl _ _)
                  (Frame.refl _ _) (fun _ h => h) (fun _ h => h))
                (Frame.of_vals hv8) (Frame.of_vals hv9) (fun x hx => writes_brIf hx)
                (fun x hx => writes_brIf hx) hbx1.2 hby1.2 htx' hty'
                ((sa1.prefix g7.pre).of_fields hv8 hr8 hw8) ((sb1.prefix g7.pre).of_fields hv9 hr9 hw9) h
            · exact absurd h not_ok_throw_bind
          · exact absurd h not_ok_throw_bind
        · simp only at h; exact oassume' c' org' rfl h
    · -- an assumption of the input: both sides rely on it from here
      simp only at h
      simp only [pushBack] at htx1 hbx1
      unfold FlowSem.AllTy at htx1
      obtain ⟨⟨vw, htc⟩, htx', -⟩ := htx1
      ok_step h as ca st3 h3
      obtain ⟨g3, l3, -⟩ := use_ip g12.inv sa1.1 htc h3
      have x3 := (XK.use _ _ _).run _ _ _ _ h3
      -- both assume `ca`, then on
      have both : ∀ {st4 : St} {ys1 : List Inst} {aT bT : Side}, Grown E st3 st4 → st4.exits = st3.exits →
          Ok (assumeCond a1 ca true) cfg st4 aT st4 → Ok (assumeCond b1 ca true) cfg st4 bT st4 →
          (∀ x, x ∈ writesOf ys1 → x ∈ writesOf (pushBack ib ys')) → CfL ys1 →
          FlowSem.AllTy tm1 results ys1 → Ok (walk n xs' ys1 aT bT) cfg st4 res st' →
          IPres E tm0 tm1 w xs ys a b st st' res := by
        intro st4 ys1 aT bT g4 x4 h5 h6 wy c1 t1 hw
        have l4 : ca < st4.store.nodes.size := Nat.lt_of_lt_of_le l3 g4.pre.1
        obtain ⟨-, hv5, hr5, hw5, -⟩ := assumeCond_spec g4.inv l4 h5
        obtain ⟨-, hv6, hr6, hw6, -⟩ := assumeCond_spec g4.inv l4 h6
        have g24 := g3.trans g4
        exact go g24 (ExitsOK.same (by rw [x4, x3])) (Frame.of_vals hv5) (Frame.of_vals hv6)
          (fun x hx => writes_tail hx) wy hbx1.2 c1 htx' t1
          ((sa1.prefix g24.pre).of_fields hv5 hr5 hw5) ((sb1.prefix g24.pre).of_fields hv6 hr6 hw6) hw
      have st_of : ∀ {s s' : Side} {st4 st5 : St} {tr : Bool}, Grown E st3 st4 →
          Ok (assumeCond s ca tr) cfg st4 s' st5 → st5 = st4 := fun g4 h5 =>
        (assumeCond_spec g4.inv (Nat.lt_of_lt_of_le l3 g4.pre.1) h5).1
      split at h
      · -- the output assumes it too
        next c' org' =>
        ok_step h as cb st4 h4
        have tyb : FlowSem.InstTy tm1 results (Inst.assume c' org') ∧ FlowSem.AllTy tm1 results ys' := by
          simp only [pushBack] at hty1; unfold FlowSem.AllTy at hty1; exact ⟨hty1.1, hty1.2.1⟩
        obtain ⟨vw', htc'⟩ := tyb.1
        obtain ⟨g4, -, -⟩ := use_ip g3.inv (sb1.1.prefix g3.pre) htc' h4
        have x4 := (XK.use _ _ _).run _ _ _ _ h4
        have cby : CfL ys' := by simp only [pushBack] at hby1; unfold CfL at hby1; exact hby1.2
        split at h
        · ok_step h as aT st5 h5
          have := st_of g4 h5; subst st5
          ok_step h as bT st6 h6
          have := st_of g4 h6; subst st6
          exact both g4 x4 h5 h6 (fun x hx => writes_tail hx) cby tyb.2 h
        · ok_step h as aT st5 h5
          have := st_of g4 h5; subst st5
          ok_step h as bT st6 h6
          have := st_of g4 h6; subst st6
          exact both g4 x4 h5 h6 (fun _ h => h) hby1 hty1 h
      · ok_step h as aT st5 h5
        have := st_of (Grown.refl g3.inv) h5; subst st5
        ok_step h as bT st6 h6
        have := st_of (Grown.refl g3.inv) h6; subst st6
        exact both (Grown.refl g3.inv) rfl h5 h6 (fun _ h => h) hby1 hty1 h

/-- The run-free invariant of walks, blocks and loops at every fuel. -/
theorem walk_cfip {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy} {w : Nat}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1) :
    ∀ n, IPw cfg tm0 tm1 results w n ∧ IPb cfg tm0 tm1 results w n ∧
      IPl cfg tm0 tm1 results w n ∧ IPlr cfg tm0 tm1 results w n := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun E st st' xs ys a b res _ _ _ _ _ _ _ _ _ h => ?_,
      fun E st st' l body body' a b res _ _ _ _ _ _ _ _ _ h => ?_,
      fun E st st' l body body' a b res _ _ _ _ _ _ _ _ _ h => ?_,
      fun E st st' l body body' a b wIn wOut round res _ _ _ _ _ _ _ _ _ _ _ _ h => ?_⟩
    · rw [walk.eq_def] at h; exact absurd h not_ok_throw
    · rw [blockBoth.eq_def] at h; exact absurd h not_ok_throw
    · rw [loopBoth.eq_def] at h; exact absurd h not_ok_throw
    · rw [loopRound.eq_def] at h; exact absurd h not_ok_throw
  | succ n ih =>
    exact ⟨walk_cfip_step htm0 htm1 ih.1 ih.2.1 ih.2.2.1, blockBoth_cfip htm0 htm1 ih.1,
      loopBoth_cfip ih.2.2.2, loopRound_cfip htm0 htm1 ih.1 ih.2.2.2⟩

/-! ### Ghost code against the run -/

mutual
theorem dropGI_ghost (K : Nat → Bool) : ∀ (bound : List String) (i : Inst), ghostPureI bound i = true →
    FlowSem.dropGI K i = i
  | bound, .ite c t e, h => by
    simp only [ghostPureI, Bool.and_eq_true] at h
    unfold FlowSem.dropGI
    split
    · next k hg =>
      unfold FlowSem.guardOf at hg
      split at hg
      · simp [ghostPure, ghostPureI] at h
      · cases hg
    · rw [dropG_ghost K bound t h.1, dropG_ghost K bound e h.2]
  | bound, .block l b, h => by
    simp only [ghostPureI] at h
    unfold FlowSem.dropGI; rw [dropG_ghost K (l :: bound) b h]
  | _, .loop _ _, h => by simp [ghostPureI] at h
  | _, .switch .., h => by simp [ghostPureI] at h
  | _, .bin .., _ | _, .not .., _ | _, .zext .., _ | _, .trunc .., _ | _, .sext .., _
  | _, .select .., _ | _, .mov .., _ | _, .alloca .., _ | _, .dataAddr .., _ | _, .addr .., _
  | _, .load .., _ | _, .store .., _ | _, .memcpy .., _ | _, .memset .., _ | _, .prim .., _
  | _, .vload .., _ | _, .vstore .., _ | _, .assume .., _ | _, .par .., _ | _, .copyBytes .., _
  | _, .fillBytes .., _ | _, .call .., _ | _, .trap .., _ | _, .halloc .., _ | _, .hfree .., _
  | _, .hrealloc .., _ | _, .arenaEnter .., _ | _, .arenaExit .., _ | _, .br .., _ | _, .brIf .., _ | _, .ret .., _ => by unfold FlowSem.dropGI; rfl

/-- Ghost code has no guard to rule out. -/
theorem dropG_ghost (K : Nat → Bool) : ∀ (bound : List String) (xs : List Inst), ghostPure bound xs = true →
    FlowSem.dropG K xs = xs
  | _, [], _ => rfl
  | bound, i :: rest, h => by
    simp only [ghostPure, Bool.and_eq_true] at h
    simp only [FlowSem.dropG, dropGI_ghost K bound i h.1, dropG_ghost K bound rest h.2]
end

theorem state_set_get (σ : FlowSem.State) (d x : Nat) (v : Nat) (h : x ≠ d) :
    (σ.set d v).env[x]? = σ.env[x]? := by
  simp only [FlowSem.State.set, treeMap_getElem?_insert]; simp [Ne.symm h]

/-- A run of ghost code (`ghostPure`) falls through or branches to one of its own blocks,
changes only the locals it writes, and keeps the run's values well typed. -/
theorem ghost_exec {tm : Std.HashMap LocalId VTy} {res : List VTy} :
    ∀ (N : Nat) (bound : List String) (xs : List Inst) (σ : FlowSem.State) (o : FlowSem.Out),
    ghostPure bound xs = true → FlowSem.AllTy tm res xs → TyEnv tm σ →
    FlowSem.exec N xs σ = o → o ≠ .err →
    ∃ σ', (o = .next σ' ∨ ∃ l, l ∈ bound ∧ o = .br l σ') ∧
      (∀ x, x ∉ writesOf xs → σ'.env[x]? = σ.env[x]?) ∧ TyEnv tm σ' := by
  intro N
  induction N with
  | zero => intro bound xs σ o _ _ _ h ho; simp [FlowSem.exec] at h; exact absurd h.symm ho
  | succ N ih =>
    intro bound xs σ o hg hty0 hte h ho
    cases xs with
    | nil => simp only [FlowSem.exec] at h; subst h; exact ⟨σ, Or.inl rfl, fun _ _ => rfl, hte⟩
    | cons i rest =>
      simp only [ghostPure, Bool.and_eq_true] at hg
      obtain ⟨hgi, hgr⟩ := hg
      unfold FlowSem.AllTy at hty0
      obtain ⟨hti, htr, htsub⟩ := hty0
      -- one written local, then the rest
      have set_then : ∀ (d v : Nat), d ∈ writesOfI i → FlowSem.TyVal (tm.get? d) v →
          FlowSem.exec N rest (σ.set d v) = o →
          ∃ σ', (o = .next σ' ∨ ∃ l, l ∈ bound ∧ o = .br l σ') ∧
            (∀ x, x ∉ writesOf (i :: rest) → σ'.env[x]? = σ.env[x]?) ∧ TyEnv tm σ' := by
        intro d v hdi hd hr
        obtain ⟨σ', hσ', hfr, hty'⟩ := ih bound rest _ o hgr htr (hte.set hd) hr ho
        refine ⟨σ', hσ', fun x hx => ?_, hty'⟩
        have hxd : x ≠ d := by
          intro he; subst he; apply hx
          simp only [writesOf, List.mem_append]; exact Or.inl hdi
        rw [hfr x (fun hm => hx (writes_tail hm)), state_set_get σ d x v hxd]
      cases i with
      | bin d op w' a' b' =>
        obtain ⟨hta, htb, htd⟩ := hti
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> cases hb : FlowSem.opnd σ b' <;> simp only [ha, hb] at h <;>
          try exact absurd h.symm ho
        rename_i va vb
        refine set_then _ _ (by simp [writesOfI]) ?_ h
        have hla := opTy_lt hte hta ha
        have hlb := opTy_lt hte htb hb
        split at htd
        · next hc =>
          obtain ⟨v', hv'⟩ := htd
          rw [hv']
          exact Nat.lt_of_le_of_lt (cmp_le_one op w' va vb hc)
            (Nat.lt_of_lt_of_le (by decide) (two_le_modulus v'))
        · rw [htd]; exact binNat_lt op w' va vb hla hlb
      | not d w' a' =>
        obtain ⟨hta, htd⟩ := hti
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> simp only [ha] at h <;> try exact absurd h.symm ho
        refine set_then _ _ (by simp [writesOfI]) ?_ h
        rw [htd]; exact unNat_lt 0 w' w' _ (by decide)
      | zext d f t a' =>
        obtain ⟨hta, htd, hle⟩ := hti
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> simp only [ha] at h <;> try exact absurd h.symm ho
        refine set_then _ _ (by simp [writesOfI]) ?_ h
        rw [htd]; exact Nat.lt_of_lt_of_le (opTy_lt hte hta ha) (modulus_le hle)
      | trunc d f t a' =>
        obtain ⟨hta, htd⟩ := hti
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> simp only [ha] at h <;> try exact absurd h.symm ho
        refine set_then _ _ (by simp [writesOfI]) ?_ h
        rw [htd]; exact unNat_lt 2 f t _ (by decide)
      | sext d f t a' =>
        obtain ⟨hta, htd⟩ := hti
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> simp only [ha] at h <;> try exact absurd h.symm ho
        refine set_then _ _ (by simp [writesOfI]) ?_ h
        rw [htd]; exact unNat_lt 3 f t _ (by decide)
      | mov d a' =>
        obtain ⟨t', hta, htd⟩ := hti
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> simp only [ha] at h <;> try exact absurd h.symm ho
        refine set_then _ _ (by simp [writesOfI]) ?_ h
        rw [htd]; exact opTy_tyVal hte hta ha
      | select d ty c a' b' =>
        obtain ⟨-, hta, htb, htd⟩ := hti
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c <;> cases ha : FlowSem.opnd σ a' <;> cases hb : FlowSem.opnd σ b' <;>
          simp only [hc, ha, hb] at h <;> try exact absurd h.symm ho
        refine set_then _ _ (by simp [writesOfI]) ?_ h
        rw [htd]; split
        · exact opTy_tyVal hte hta ha
        · exact opTy_tyVal hte htb hb
      | assume c org =>
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c with
        | none => simp only [hc] at h; exact absurd h.symm ho
        | some v =>
          simp only [hc] at h
          split at h
          · obtain ⟨σ', h1, h2, h3⟩ := ih bound rest σ o hgr htr hte h ho
            exact ⟨σ', h1, fun x hx => h2 x (fun hm => hx (writes_tail hm)), h3⟩
          · exact absurd h.symm ho
      | br l =>
        simp only [ghostPureI, List.contains_iff_mem] at hgi
        simp only [FlowSem.exec] at h; subst h
        exact ⟨σ, Or.inr ⟨l, by simpa using hgi, rfl⟩, fun _ _ => rfl, hte⟩
      | brIf c l =>
        simp only [ghostPureI] at hgi
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c with
        | none => simp only [hc] at h; exact absurd h.symm ho
        | some v =>
          simp only [hc] at h
          split at h
          · subst h; exact ⟨σ, Or.inr ⟨l, by simpa using hgi, rfl⟩, fun _ _ => rfl, hte⟩
          · obtain ⟨σ', h1, h2, h3⟩ := ih bound rest σ o hgr htr hte h ho
            exact ⟨σ', h1, fun x hx => h2 x (fun hm => hx (writes_tail hm)), h3⟩
      | block l b =>
        simp only [ghostPureI] at hgi
        simp only [FlowSem.exec] at h
        have hb : FlowSem.exec N b σ ≠ .err := by intro he; rw [he] at h; exact ho h.symm
        obtain ⟨σb, hσb, hfb, htb⟩ := ih (l :: bound) b σ _ hgi htsub hte rfl hb
        rcases hσb with hn | ⟨l', hl', hbr⟩
        · rw [hn] at h
          obtain ⟨σ', h1, h2, h3⟩ := ih bound rest σb o hgr htr htb h ho
          refine ⟨σ', h1, fun x hx => ?_, h3⟩
          rw [h2 x (fun hm => hx (writes_tail hm)), hfb x (fun hm => hx (writes_block hm))]
        · rw [hbr] at h
          by_cases hll : l' = l
          · simp only [hll, ↓reduceIte] at h
            obtain ⟨σ', h1, h2, h3⟩ := ih bound rest σb o hgr htr htb h ho
            refine ⟨σ', h1, fun x hx => ?_, h3⟩
            rw [h2 x (fun hm => hx (writes_tail hm)), hfb x (fun hm => hx (writes_block hm))]
          · simp only [hll, ↓reduceIte] at h; subst h
            refine ⟨σb, Or.inr ⟨l', ?_, rfl⟩, fun x hx => hfb x (fun hm => hx (writes_block hm)), htb⟩
            simp only [List.mem_cons] at hl'; exact hl'.resolve_left hll
      | ite c t e =>
        simp only [ghostPureI, Bool.and_eq_true] at hgi
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c with
        | none => simp only [hc] at h; exact absurd h.symm ho
        | some v =>
          simp only [hc] at h
          have harm : ghostPure bound (if v ≠ 0 then t else e) = true := by split <;> simp [hgi.1, hgi.2]
          have harmt : FlowSem.AllTy tm res (if v ≠ 0 then t else e) := by
            split
            · exact htsub.1
            · exact htsub.2
          have hwa : ∀ x, x ∈ writesOf (if v ≠ 0 then t else e) → x ∈ writesOf (Inst.ite c t e :: rest) := by
            intro x hx; split at hx
            · exact writes_ite_t hx
            · exact writes_ite_e hx
          have hb : FlowSem.exec N (if v ≠ 0 then t else e) σ ≠ .err := by
            intro he; rw [he] at h; exact ho h.symm
          obtain ⟨σb, hσb, hfb, htb⟩ := ih bound _ σ _ harm harmt hte rfl hb
          rcases hσb with hn | ⟨l', hl', hbr⟩
          · rw [hn] at h
            obtain ⟨σ', h1, h2, h3⟩ := ih bound rest σb o hgr htr htb h ho
            exact ⟨σ', h1, fun x hx => by rw [h2 x (fun hm => hx (writes_tail hm)), hfb x (fun hm => hx (hwa x hm))], h3⟩
          · rw [hbr] at h; subst h
            exact ⟨σb, Or.inr ⟨l', hl', rfl⟩, fun x hx => hfb x (fun hm => hx (hwa x hm)), htb⟩
      | _ =>
        first
          | (simp only [FlowSem.exec] at h; exact absurd h.symm ho)
          | (simp [ghostPureI] at hgi)

/-! ### Runs change only what they write, and never drop bound locals -/

/-- A run of `xs` changes only the locals `xs` writes. -/
theorem exec_frame : ∀ (N : Nat) (xs : List Inst) (σ σ' : FlowSem.State),
    (FlowSem.exec N xs σ).state? = some σ' → ∀ x, x ∉ writesOf xs → σ'.env[x]? = σ.env[x]? := by
  intro N
  induction N with
  | zero => intro xs σ σ' h; simp [FlowSem.exec, FlowSem.Out.state?] at h
  | succ N ih =>
    intro xs σ σ' h x hx
    cases xs with
    | nil => simp only [FlowSem.exec, FlowSem.Out.state?, Option.some.injEq] at h; subst h; rfl
    | cons i rest =>
      have hr : x ∉ writesOf rest := fun hm => hx (writes_tail hm)
      have set_then : ∀ (d v : Nat), d ∈ writesOfI i → (FlowSem.exec N rest (σ.set d v)).state? = some σ' →
          σ'.env[x]? = σ.env[x]? := by
        intro d v hdi h
        have hxd : x ≠ d := by
          intro he; subst he; apply hx; simp only [writesOf, List.mem_append]; exact Or.inl hdi
        rw [ih rest _ σ' h x hr, state_set_get σ d x v hxd]
      cases i with
      | bin d op w' a' b' =>
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> cases hb : FlowSem.opnd σ b' <;> simp only [ha, hb] at h <;>
          first | (simp [FlowSem.Out.state?] at h; done) | exact set_then _ _ (by simp [writesOfI]) h
      | not d w' a' =>
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> simp only [ha] at h <;>
          first | (simp [FlowSem.Out.state?] at h; done) | exact set_then _ _ (by simp [writesOfI]) h
      | zext d f t a' =>
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> simp only [ha] at h <;>
          first | (simp [FlowSem.Out.state?] at h; done) | exact set_then _ _ (by simp [writesOfI]) h
      | trunc d f t a' =>
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> simp only [ha] at h <;>
          first | (simp [FlowSem.Out.state?] at h; done) | exact set_then _ _ (by simp [writesOfI]) h
      | sext d f t a' =>
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> simp only [ha] at h <;>
          first | (simp [FlowSem.Out.state?] at h; done) | exact set_then _ _ (by simp [writesOfI]) h
      | mov d a' =>
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> simp only [ha] at h <;>
          first | (simp [FlowSem.Out.state?] at h; done) | exact set_then _ _ (by simp [writesOfI]) h
      | select d ty c a' b' =>
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c <;> cases ha : FlowSem.opnd σ a' <;> cases hb : FlowSem.opnd σ b' <;>
          simp only [hc, ha, hb] at h <;>
          first | (simp [FlowSem.Out.state?] at h; done) | exact set_then _ _ (by simp [writesOfI]) h
      | assume c org =>
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c with
        | none => simp [hc, FlowSem.Out.state?] at h
        | some v =>
          simp only [hc] at h
          split at h
          · exact ih rest σ σ' h x hr
          · simp [FlowSem.Out.state?] at h
      | br l => simp only [FlowSem.exec, FlowSem.Out.state?, Option.some.injEq] at h; subst h; rfl
      | brIf c l =>
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c with
        | none => simp [hc, FlowSem.Out.state?] at h
        | some v =>
          simp only [hc] at h
          split at h
          · simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h; rfl
          · exact ih rest σ σ' h x hr
      | ret vs =>
        simp only [FlowSem.exec] at h
        cases hv : vs.mapM (FlowSem.opnd σ) <;> simp [hv, FlowSem.Out.state?] at h
        subst h; rfl
      | trap r k => simp only [FlowSem.exec, FlowSem.Out.state?, Option.some.injEq] at h; subst h; rfl
      | ite c t e =>
        have hwa : ∀ v : Nat, x ∉ writesOf (if v ≠ 0 then t else e) := fun v hm => by
          split at hm
          · exact hx (writes_ite_t hm)
          · exact hx (writes_ite_e hm)
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c with
        | none => simp [hc, FlowSem.Out.state?] at h
        | some v =>
          simp only [hc] at h
          cases hb : FlowSem.exec N (if v ≠ 0 then t else e) σ with
          | next σb =>
            rw [hb] at h
            rw [ih rest σb σ' h x hr, ih _ σ σb (by rw [hb]; rfl) x (hwa v)]
          | err => rw [hb] at h; simp [FlowSem.Out.state?] at h
          | br l σb | ret vs σb | trap r σb =>
            rw [hb] at h; simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h
            exact ih _ σ _ (by rw [hb]; rfl) x (hwa v)
      | switch c w ar d =>
        have hwa : ∀ v : Nat, x ∉ writesOf (Inst.pick v ar d) := fun v hm => by
          rcases Clever.Flow.Validate.pick_writes hm with h2 | h2 <;> exact hx (by simp [writesOf, writesOfI, h2])
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c with
        | none => simp [hc, FlowSem.Out.state?] at h
        | some v =>
          simp only [hc] at h
          cases hb : FlowSem.exec N (Inst.pick v ar d) σ with
          | next σb =>
            rw [hb] at h
            rw [ih rest σb σ' h x hr, ih _ σ σb (by rw [hb]; rfl) x (hwa v)]
          | err => rw [hb] at h; simp [FlowSem.Out.state?] at h
          | br l σb | ret vs σb | trap r σb =>
            rw [hb] at h; simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h
            exact ih _ σ _ (by rw [hb]; rfl) x (hwa v)
      | block l b =>
        have hb' : x ∉ writesOf b := fun hm => hx (writes_block hm)
        simp only [FlowSem.exec] at h
        cases hb : FlowSem.exec N b σ with
        | next σb => rw [hb] at h; rw [ih rest σb σ' h x hr, ih b σ σb (by rw [hb]; rfl) x hb']
        | br l' σb =>
          rw [hb] at h
          simp only at h
          split at h
          · rw [ih rest σb σ' h x hr, ih b σ σb (by rw [hb]; rfl) x hb']
          · simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h
            exact ih b σ _ (by rw [hb]; rfl) x hb'
        | err => rw [hb] at h; simp [FlowSem.Out.state?] at h
        | ret vs σb | trap r σb =>
          rw [hb] at h; simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h
          exact ih b σ _ (by rw [hb]; rfl) x hb'
      | loop l b =>
        have hb' : x ∉ writesOf b := fun hm => hx (by simp only [writesOf, writesOfI, List.mem_append]; exact Or.inl hm)
        simp only [FlowSem.exec] at h
        cases hb : FlowSem.exec N b σ with
        | next σb => rw [hb] at h; rw [ih rest σb σ' h x hr, ih b σ σb (by rw [hb]; rfl) x hb']
        | br l' σb =>
          rw [hb] at h
          simp only at h
          split at h
          · rw [ih _ σb σ' h x hx, ih b σ σb (by rw [hb]; rfl) x hb']
          · simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h
            exact ih b σ _ (by rw [hb]; rfl) x hb'
        | err => rw [hb] at h; simp [FlowSem.Out.state?] at h
        | ret vs σb | trap r σb =>
          rw [hb] at h; simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h
          exact ih b σ _ (by rw [hb]; rfl) x hb'
      | _ => simp [FlowSem.exec, FlowSem.Out.state?] at h

/-- A run of `xs` never unbinds a local that was already bound. -/
theorem exec_dom_mono : ∀ (N : Nat) (xs : List Inst) (σ σ' : FlowSem.State),
    (FlowSem.exec N xs σ).state? = some σ' → ∀ (x : LocalId), σ.env[x]?.isSome = true → σ'.env[x]?.isSome = true := by
  intro N
  induction N with
  | zero => intro xs σ σ' h; simp [FlowSem.exec, FlowSem.Out.state?] at h
  | succ N ih =>
    intro xs σ σ' h x hx
    have set_then : ∀ (d v : Nat) (rest : List Inst),
        (FlowSem.exec N rest (σ.set d v)).state? = some σ' → σ'.env[x]?.isSome = true := by
      intro d v rest h'
      apply ih rest _ σ' h' x
      simp only [FlowSem.State.set, treeMap_getElem?_insert]
      by_cases hdx : d = x
      · subst hdx; simp
      · simp [hdx, hx]
    cases xs with
    | nil => simp only [FlowSem.exec, FlowSem.Out.state?, Option.some.injEq] at h; subst h; exact hx
    | cons i rest =>
      cases i with
      | bin d op w' a' b' =>
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> cases hb : FlowSem.opnd σ b' <;> simp only [ha, hb] at h <;>
          first | (simp [FlowSem.Out.state?] at h; done) | exact set_then _ _ rest h
      | not d w' a' | zext d _ _ a' | trunc d _ _ a' | sext d _ _ a' | mov d a' =>
        simp only [FlowSem.exec] at h
        cases ha : FlowSem.opnd σ a' <;> simp only [ha] at h <;>
          first | (simp [FlowSem.Out.state?] at h; done) | exact set_then _ _ rest h
      | select d ty c a' b' =>
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c <;> cases ha : FlowSem.opnd σ a' <;> cases hb : FlowSem.opnd σ b' <;>
          simp only [hc, ha, hb] at h <;>
          first | (simp [FlowSem.Out.state?] at h; done) | exact set_then _ _ rest h
      | assume c org =>
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c with
        | none => simp [hc, FlowSem.Out.state?] at h
        | some v =>
          simp only [hc] at h
          split at h
          · exact ih rest σ σ' h x hx
          · simp [FlowSem.Out.state?] at h
      | br l => simp only [FlowSem.exec, FlowSem.Out.state?, Option.some.injEq] at h; subst h; exact hx
      | brIf c l =>
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c with
        | none => simp [hc, FlowSem.Out.state?] at h
        | some v =>
          simp only [hc] at h
          split at h
          · simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h; exact hx
          · exact ih rest σ σ' h x hx
      | ret vs =>
        simp only [FlowSem.exec] at h
        cases hv : vs.mapM (FlowSem.opnd σ) <;> simp [hv, FlowSem.Out.state?] at h
        subst h; exact hx
      | trap r k => simp only [FlowSem.exec, FlowSem.Out.state?, Option.some.injEq] at h; subst h; exact hx
      | ite c t e =>
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c with
        | none => simp [hc, FlowSem.Out.state?] at h
        | some v =>
          simp only [hc] at h
          cases hb : FlowSem.exec N (if v ≠ 0 then t else e) σ with
          | next σb => rw [hb] at h; exact ih rest σb σ' h x (ih _ σ σb (by rw [hb]; rfl) x hx)
          | err => rw [hb] at h; simp [FlowSem.Out.state?] at h
          | br l σb | ret vs σb | trap r σb =>
            rw [hb] at h; simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h
            exact ih _ σ _ (by rw [hb]; rfl) x hx
      | switch c w ar d =>
        simp only [FlowSem.exec] at h
        cases hc : FlowSem.opnd σ c with
        | none => simp [hc, FlowSem.Out.state?] at h
        | some v =>
          simp only [hc] at h
          cases hb : FlowSem.exec N (Inst.pick v ar d) σ with
          | next σb => rw [hb] at h; exact ih rest σb σ' h x (ih _ σ σb (by rw [hb]; rfl) x hx)
          | err => rw [hb] at h; simp [FlowSem.Out.state?] at h
          | br l σb | ret vs σb | trap r σb =>
            rw [hb] at h; simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h
            exact ih _ σ _ (by rw [hb]; rfl) x hx
      | block l b =>
        simp only [FlowSem.exec] at h
        cases hb : FlowSem.exec N b σ with
        | next σb => rw [hb] at h; exact ih rest σb σ' h x (ih b σ σb (by rw [hb]; rfl) x hx)
        | br l' σb =>
          rw [hb] at h; simp only at h
          split at h
          · exact ih rest σb σ' h x (ih b σ σb (by rw [hb]; rfl) x hx)
          · simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h
            exact ih b σ _ (by rw [hb]; rfl) x hx
        | err => rw [hb] at h; simp [FlowSem.Out.state?] at h
        | ret vs σb | trap r σb =>
          rw [hb] at h; simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h
          exact ih b σ _ (by rw [hb]; rfl) x hx
      | loop l b =>
        simp only [FlowSem.exec] at h
        cases hb : FlowSem.exec N b σ with
        | next σb => rw [hb] at h; exact ih rest σb σ' h x (ih b σ σb (by rw [hb]; rfl) x hx)
        | br l' σb =>
          rw [hb] at h; simp only at h
          split at h
          · exact ih _ σb σ' h x (ih b σ σb (by rw [hb]; rfl) x hx)
          · simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h
            exact ih b σ _ (by rw [hb]; rfl) x hx
        | err => rw [hb] at h; simp [FlowSem.Out.state?] at h
        | ret vs σb | trap r σb =>
          rw [hb] at h; simp only [FlowSem.Out.state?, Option.some.injEq] at h; subst h
          exact ih b σ _ (by rw [hb]; rfl) x hx
      | _ => simp [FlowSem.exec, FlowSem.Out.state?] at h

/-- A completed loop run never ends in a back-edge branch to the loop's own label. -/
theorem loopRuns_ne_br {l : String} {body : List Inst} {σ : FlowSem.State} {r : FlowSem.Out}
    (h : FlowSem.LoopRuns l body σ r) : ∀ σ', r ≠ .br l σ' := by
  induction h with
  | last _ hnb => exact hnb
  | again _ _ ih => exact ih

/-! ### Both sides against their runs -/

/-- How the runs of the two sides end, matched: the same values returned, the same trap, both
falling through, or both branching to the same label. -/
def OutEq : FlowSem.Out → FlowSem.Out → Prop
  | .ret vs _, .ret vs' _ => vs = vs'
  | .trap r _, .trap r' _ => r = r'
  | .next _, .next _ => True
  | .br l _, .br l' _ => l = l'
  | _, _ => False

theorem After.prefix {E : Env} {tm0 tm1 : Std.HashMap LocalId VTy} {S S' : Store} {w : Nat} {a b : Side}
    {σ1 σ2 : FlowSem.State} (h : After E tm0 tm1 S w a b σ1 σ2 false) (hp : Prefix S.nodes S'.nodes) :
    After E tm0 tm1 S' w a b σ1 σ2 false :=
  ⟨h.pa.prefix hp, h.pb.prefix hp, h.ra.prefix hp, h.rb.prefix hp, h.ta, h.tb, h.ga, h.gb, h.wa, h.wb⟩

theorem After.congr {E E' : Env} {tm0 tm1 : Std.HashMap LocalId VTy} {S : Store} {w : Nat} {a b : Side}
    {σ1 σ2 : FlowSem.State} (h : After E tm0 tm1 S w a b σ1 σ2 false) (hg : Agrees E E' S) :
    After E' tm0 tm1 S w a b σ1 σ2 false :=
  ⟨h.pa.congr hg, h.pb.congr hg, h.ra.congr hg, h.rb.congr hg, h.ta, h.tb, h.ga, h.gb, h.wa, h.wb⟩

theorem After.sideOk {E : Env} {tm0 tm1 : Std.HashMap LocalId VTy} {S : Store} {w : Nat} {a b : Side}
    {σ1 σ2 : FlowSem.State} (h : After E tm0 tm1 S w a b σ1 σ2 false) :
    SideOk E tm0 S w a ∧ SideOk E tm1 S w b :=
  ⟨⟨TySide.of_rel h.ra h.ta, h.ga, h.wa⟩, ⟨TySide.of_rel h.rb h.tb, h.gb, h.wb⟩⟩

/-- What a walk shows about the two runs from where it starts: whenever the input's run ends
(with its removed guards ruled out), the output's run ends the same way; if both fall
through, the walk's result describes them; if both branch out, a recorded exit does. -/
def RNres (E : Env) (tm0 tm1 : Std.HashMap LocalId VTy) (w : Nat) (st st' : St)
    (res : Option (Side × Side)) (ys : List Inst) (σ2 : FlowSem.State) (o : FlowSem.Out) : Prop :=
  ∃ o', FlowSem.Reach ys σ2 o' ∧ OutEq o o' ∧
    (∀ σ1', o = .next σ1' → ∃ σ2' a' b' E', o' = .next σ2' ∧ res = some (a', b') ∧
      Agrees E E' st.store ∧ TyLval tm0 tm1 E' ∧ After E' tm0 tm1 st'.store w a' b' σ1' σ2' false) ∧
    (∀ l σ1', o = .br l σ1' → ∃ σ2' E', ∃ k : Nat, ∃ p : Side × Side, o' = .br l σ2' ∧ (ex st' l)[k]? = some p ∧
      Agrees E E' st.store ∧ TyLval tm0 tm1 E' ∧ After E' tm0 tm1 st'.store w p.1 p.2 σ1' σ2' false)

/-- The run invariant of `walk` at fuel `n`. -/
def RNw (cfg : Cfg) (tm0 tm1 : Std.HashMap LocalId VTy) (results : List VTy) (w : Nat) (n : Nat) : Prop :=
  ∀ (E : Env) {st st' : St} {xs ys : List Inst} {a b : Side} {res : Option (Side × Side)}
    {σ1 σ2 : FlowSem.State},
    CfL xs → CfL ys → FlowSem.AllTy tm0 results xs → FlowSem.AllTy tm1 results ys →
    Inv E st.store → Fresh st.store st.next → TyLval tm0 tm1 E →
    After E tm0 tm1 st.store w a b σ1 σ2 false →
    Ok (walk n xs ys a b) cfg st res st' →
    ∀ o, FlowSem.Reach (FlowSem.dropG (ksOf cfg 0) xs) σ1 o → RNres E tm0 tm1 w st st' res ys σ2 o

/-- The run invariant of `blockBoth` at fuel `n`, about the outcome `r` of the input's body:
falling through or branching to the block's label goes on after the block on both sides. -/
def RNb (cfg : Cfg) (tm0 tm1 : Std.HashMap LocalId VTy) (results : List VTy) (w : Nat) (n : Nat) : Prop :=
  ∀ (E : Env) {st st' : St} {l : String} {body body' : List Inst} {a b : Side}
    {res : Option (Side × Side)} {σ1 σ2 : FlowSem.State},
    CfL body → CfL body' → FlowSem.AllTy tm0 results body → FlowSem.AllTy tm1 results body' →
    Inv E st.store → Fresh st.store st.next → TyLval tm0 tm1 E →
    After E tm0 tm1 st.store w a b σ1 σ2 false →
    Ok (blockBoth n l body body' a b) cfg st res st' →
    ∀ r, FlowSem.Reach (FlowSem.dropG (ksOf cfg 0) body) σ1 r →
    ∃ r', FlowSem.Reach body' σ2 r' ∧ OutEq r r' ∧
      (∀ σ1', (r = .next σ1' ∨ r = .br l σ1') → ∃ σ2' a' b' E', (r' = .next σ2' ∨ r' = .br l σ2') ∧
        res = some (a', b') ∧ Agrees E E' st.store ∧ TyLval tm0 tm1 E' ∧
        After E' tm0 tm1 st'.store w a' b' σ1' σ2' false) ∧
      (∀ l' σ1', l' ≠ l → r = .br l' σ1' → ∃ σ2' E', ∃ k : Nat, ∃ p : Side × Side, r' = .br l' σ2' ∧
        (ex st' l')[k]? = some p ∧ Agrees E E' st.store ∧ TyLval tm0 tm1 E' ∧
        After E' tm0 tm1 st'.store w p.1 p.2 σ1' σ2' false)

/-- Inductive relation held at the head of every iteration of a loop during round `(wIn, wOut)`. -/
structure HeadRel (cfg : Cfg) (E : Env) (tm0 tm1 : Std.HashMap LocalId VTy) (S : Store)
    (body body' : List Inst) (a b : Side) (wIn wOut : List LocalId)
    (σ1 σ2 : FlowSem.State) : Prop where
  ty1   : TyEnv tm0 σ1
  ty2   : TyEnv tm1 σ2
  domA  : ∀ x, a.vals.contains x = true → σ1.env[x]?.isSome = true
  domB  : ∀ x, b.vals.contains x = true → σ2.env[x]?.isSome = true
  fixA  : ∀ x t, a.vals[x]? = some t → x ∉ wIn → x ∉ tempInL cfg body →
            σ1.env[x]? = some (val E S.nodes t)
  fixB  : ∀ x t, b.vals[x]? = some t → x ∉ wOut → x ∉ tempOutL cfg body' →
            σ2.env[x]? = some (val E S.nodes t)
  joint : ∀ x, PJoint cfg body body' a b x = true → (x ∈ wIn ∨ x ∈ wOut) →
            ∃ v, σ1.env[x]? = some v ∧ σ2.env[x]? = some v

/-- The run invariant of `loopRound` at fuel `n` (scalar/structured-control fragment). -/
def RNlr (cfg : Cfg) (tm0 tm1 : Std.HashMap LocalId VTy) (results : List VTy) (w : Nat) (n : Nat) : Prop :=
  ∀ (E : Env) {st st' : St} {l : String} {body body' : List Inst} {a b : Side}
    {wIn wOut : List LocalId} {round : Nat} {res : Option (Side × Side)} {σ1 σ2 : FlowSem.State},
    CfL body → CfL body' → FlowSem.AllTy tm0 results body → FlowSem.AllTy tm1 results body' →
    Inv E st.store → Fresh st.store st.next → TyLval tm0 tm1 E →
    After E tm0 tm1 st.store w a b σ1 σ2 false →
    (∀ x, x ∈ wIn → x ∈ writesOf body ∧ cfg.mut_[0]!.contains x = true) →
    (∀ x, x ∈ wOut → x ∈ writesOf body' ∧ cfg.mut_[1]!.contains x = true) →
    (∀ x, PJoint cfg body body' a b x = true → (x ∈ wIn ∨ x ∈ wOut) →
      (x ∉ wIn → x ∉ writesOf body) ∧ (x ∉ wOut → x ∉ writesOf body')) →
    (round > 0 → ∀ x, PJoint cfg body body' a b x = true → (x ∈ wIn ∨ x ∈ wOut) →
      ∃ t, a.vals[x]? = some t ∧ b.vals[x]? = some t) →
    (∀ σa σb σa' σb', HeadRel cfg E tm0 tm1 st.store body body' a b wIn wOut σa σb →
      FlowSem.Reach (FlowSem.dropG (ksOf cfg 0) body) σa (.br l σa') →
      FlowSem.Reach body' σb (.br l σb') →
      (∀ x t, a.vals[x]? = some t → x ∉ wIn → x ∉ tempInL cfg body →
        σa'.env[x]? = some (val E st.store.nodes t)) ∧
      (∀ x t, b.vals[x]? = some t → x ∉ wOut → x ∉ tempOutL cfg body' →
        σb'.env[x]? = some (val E st.store.nodes t))) →
    Ok (loopRound n l body body' a b wIn wOut [] [] false round []) cfg st res st' →
    ∀ r, FlowSem.LoopRuns l (FlowSem.dropG (ksOf cfg 0) body) σ1 r →
    ∃ r', FlowSem.LoopRuns l body' σ2 r' ∧ OutEq r r' ∧
      (∀ σ1', r = .next σ1' → ∃ σ2' a' b' E', r' = .next σ2' ∧
        res = some (a', b') ∧ Agrees E E' st.store ∧ TyLval tm0 tm1 E' ∧
        After E' tm0 tm1 st'.store w a' b' σ1' σ2' false) ∧
      (∀ l' σ1', l' ≠ l → r = .br l' σ1' → ∃ σ2' E', ∃ k : Nat, ∃ p : Side × Side, r' = .br l' σ2' ∧
        (ex st' l')[k]? = some p ∧ Agrees E E' st.store ∧ TyLval tm0 tm1 E' ∧
        After E' tm0 tm1 st'.store w p.1 p.2 σ1' σ2' false)

/-- The run invariant of `loopBoth` at fuel `n`. -/
def RNl (cfg : Cfg) (tm0 tm1 : Std.HashMap LocalId VTy) (results : List VTy) (w : Nat) (n : Nat) : Prop :=
  ∀ (E : Env) {st st' : St} {l : String} {body body' : List Inst} {a b : Side}
    {res : Option (Side × Side)} {σ1 σ2 : FlowSem.State},
    CfL body → CfL body' → FlowSem.AllTy tm0 results body → FlowSem.AllTy tm1 results body' →
    Inv E st.store → Fresh st.store st.next → TyLval tm0 tm1 E →
    After E tm0 tm1 st.store w a b σ1 σ2 false →
    Ok (loopBoth n l body body' a b) cfg st res st' →
    ∀ r, FlowSem.LoopRuns l (FlowSem.dropG (ksOf cfg 0) body) σ1 r →
    ∃ r', FlowSem.LoopRuns l body' σ2 r' ∧ OutEq r r' ∧
      (∀ σ1', r = .next σ1' → ∃ σ2' a' b' E', r' = .next σ2' ∧
        res = some (a', b') ∧ Agrees E E' st.store ∧ TyLval tm0 tm1 E' ∧
        After E' tm0 tm1 st'.store w a' b' σ1' σ2' false) ∧
      (∀ l' σ1', l' ≠ l → r = .br l' σ1' → ∃ σ2' E', ∃ k : Nat, ∃ p : Side × Side, r' = .br l' σ2' ∧
        (ex st' l')[k]? = some p ∧ Agrees E E' st.store ∧ TyLval tm0 tm1 E' ∧
        After E' tm0 tm1 st'.store w p.1 p.2 σ1' σ2' false)

theorem joinPaths_some {cfg : Cfg} {st st' : St} {pre : Side × Side} {paths : List (Side × Side)}
    {kIn kOut wIn wOut : List LocalId} {r : Option (Side × Side)} (hne : paths ≠ [])
    (h : Ok (joinPaths pre paths kIn kOut wIn wOut) cfg st r st') : ∃ a b, r = some (a, b) := by
  have := (XK.joinPaths pre paths kIn kOut wIn wOut).run _ _ _ _ h
  unfold joinPaths at h
  split at h
  · exact absurd rfl hne
  · rw [ok_pure] at h; exact ⟨_, _, h.1⟩
  · ok_step h as j st1 h1
    ok_step h as a st2 h2
    ok_step h as b st3 h3
    rw [ok_pure] at h; exact ⟨_, _, h.1⟩

theorem joinPathsLazy_some {cfg : Cfg} {st st' : St} {pre : Side × Side}
    {paths : List (Side × Side)} {bIn bOut : List Inst} {r : Option (Side × Side)}
    (hne : paths ≠ []) (h : Ok (joinPathsLazy pre paths bIn bOut) cfg st r st') :
    ∃ a b, r = some (a, b) := by
  unfold joinPathsLazy at h
  split at h
  · exact absurd rfl hne
  · rw [ok_pure] at h; exact ⟨_, _, h.1⟩
  · ok_step h as cf st1 h1
    exact joinPaths_some hne h

theorem outEq_br {o : FlowSem.Out} {l : String} {σ : FlowSem.State} (h : OutEq (.br l σ) o) :
    ∃ σ', o = .br l σ' := by
  cases o <;> simp only [OutEq] at h
  subst h; exact ⟨_, rfl⟩

theorem outEq_next {o : FlowSem.Out} {σ : FlowSem.State} (h : OutEq (.next σ) o) : ∃ σ', o = .next σ' := by
  cases o <;> simp only [OutEq] at h
  exact ⟨_, rfl⟩

theorem blockBoth_cf {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy} {w : Nat}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1) {n : Nat}
    (ihr : RNw cfg tm0 tm1 results w n) : RNb cfg tm0 tm1 results w (n + 1) := by
  intro E st st' l body body' a b res σ1 σ2 hbx hby htx hty hinv hfr hlv hab h r hr
  have ipw : IPw cfg tm0 tm1 results w n := (walk_cfip htm0 htm1 n).1
  rw [blockBoth.eq_def] at h
  simp only at h
  ok_step h as saved st1 h1
  obtain ⟨hsv, hs1, hn1, hx1⟩ := takeExits_spec h1
  ok_step h as p st2 h2
  have hinv1 : Inv E st1.store := by rw [hs1]; exact hinv
  have hfr1 : Fresh st1.store st1.next := by rw [hs1, hn1]; exact hfr
  have hab1 : After E tm0 tm1 st1.store w a b σ1 σ2 false := by rw [hs1]; exact hab
  obtain ⟨r', hr', heq, hnx, hbr⟩ := ihr E hbx hby htx hty hinv1 hfr1 hlv hab1 h2 r hr
  ok_step h as es st3 h3
  obtain ⟨hes, hs3, hn3, hx3⟩ := takeExits_spec h3
  ok_step h as u st4 h4
  obtain ⟨hs4, hn4, hx4⟩ := restore_spec (by rw [hx3 l]; simp) h4
  have hxj := (XK.joinPathsLazy _ _ _ _).run _ _ _ _ h
  have hst42 : st4.store = st2.store := by rw [hs4, hs3]
  have hnt42 : st4.next = st2.next := by rw [hn4, hn3]
  -- under any environment that agrees on the start: the walk's run-free facts and the paths
  have under : ∀ E1 : Env, Agrees E E1 st.store → TyLval tm0 tm1 E1 →
      IPres E1 tm0 tm1 w body body' a b st1 st2 p ∧ Inv E1 st4.store ∧ Fresh st4.store st4.next ∧
      (∀ q ∈ p.toList ++ es.toList, (SideOk E1 tm0 st4.store w q.1 ∧ SideOk E1 tm1 st4.store w q.2) ∧
        Frame body a q.1 ∧ Frame body' b q.2) := by
    intro E1 hag hlv1
    have hag1 : Agrees E E1 st1.store := by rw [hs1]; exact hag
    obtain ⟨sa, sb⟩ := (hab1.congr hag1).sideOk
    have hw := ipw E1 hbx hby htx hty (hinv1.congr hag1) hfr1 hlv1 sa sb h2
    refine ⟨hw, by rw [hst42]; exact hw.grown.inv, by rw [hst42, hnt42]; exact hw.fresh, ?_⟩
    obtain ⟨newl, enl, pnl⟩ := hw.exits l
    rw [hx1 l] at enl; simp only [↓reduceIte, Array.empty_append] at enl
    intro q hq
    rw [hst42]
    rcases List.mem_append.mp hq with hq | hq
    · cases p with
      | none => simp at hq
      | some p =>
        simp only [Option.toList_some, List.mem_singleton] at hq; subst hq
        obtain ⟨s1, s2, f1, f2⟩ := hw.fall q.1 q.2 rfl
        exact ⟨⟨s1, s2⟩, f1, f2⟩
    · rw [hes, enl] at hq
      obtain ⟨s1, s2, f1, f2⟩ := pnl q (Array.mem_toList_iff.mp hq)
      exact ⟨⟨s1, s2⟩, f1, f2⟩
  -- the join, on the path the run took (index `k` of the paths)
  have joined : ∀ (E1 : Env) (k : Nat) (aL bL : Side) (σ1' σ2' : FlowSem.State), Agrees E E1 st.store →
      TyLval tm0 tm1 E1 →
      (p.toList ++ es.toList)[k]? = some (aL, bL) → After E1 tm0 tm1 st2.store w aL bL σ1' σ2' false →
      ∃ a' b' E', res = some (a', b') ∧ Agrees E E' st.store ∧ TyLval tm0 tm1 E' ∧
        After E' tm0 tm1 st'.store w a' b' σ1' σ2' false := by
    intro E1 k aL bL σ1' σ2' hag hlv1 hk aft
    obtain ⟨hw, inv4, fr4, hp⟩ := under E1 hag hlv1
    obtain ⟨a2, b2, rfl⟩ := joinPathsLazy_some (by intro he; rw [he] at hk; simp at hk) h
    have p14 : Prefix st.store.nodes st4.store.nodes := by rw [hst42, ← hs1]; exact hw.grown.pre
    have aft4 : After E1 tm0 tm1 st4.store w aL bL σ1' σ2' false := by rw [hst42]; exact aft
    obtain ⟨E2, hag2, -, -, aft2, hlval⟩ := joinPathsLazy_live htm0 htm1 inv4 fr4 hk (fun q hq => (hp q hq).1)
      (fun x hx q hq q' hq' => by rw [(hp q hq).2.1 x hx, (hp q' hq').2.1 x hx])
      (fun x hx q hq q' hq' => by rw [(hp q hq).2.2 x hx, (hp q' hq').2.2 x hx])
      aft4.ra aft4.rb aft4.ta aft4.tb aft4.pa aft4.pb
      ((hab.pa.congr hag).prefix p14) ((hab.pb.congr hag).prefix p14) h
    exact ⟨a2, b2, E2, rfl, hag.trans (hag2.prefix p14), hlv1.of_lval hlval, aft2⟩
  have hs1' : st1.store = st.store := hs1
  cases r with
  | next σ1' =>
    obtain ⟨σ2', a', b', E', rfl, rfl, hag', hlv', aft'⟩ := hnx σ1' rfl
    rw [hs1'] at hag'
    refine ⟨.next σ2', hr', trivial, fun σ1'' hσ => ?_, fun l' σ1'' _ h => by cases h⟩
    rcases hσ with hσ | hσ <;> cases hσ
    obtain ⟨a2, b2, E2, hres, hag2, hlv2, aft2⟩ := joined E' 0 a' b' σ1' σ2' hag' hlv' (by simp) aft'
    exact ⟨σ2', a2, b2, E2, Or.inl rfl, hres, hag2, hlv2, aft2⟩
  | br l' σ1' =>
    obtain ⟨σ2', E', k, q, rfl, hk, hag', hlv', aft'⟩ := hbr l' σ1' rfl
    rw [hs1'] at hag'
    by_cases hl : l' = l
    · subst hl
      refine ⟨.br l' σ2', hr', rfl, fun σ1'' hσ => ?_, fun l'' σ1'' hne h => by cases h; exact absurd rfl hne⟩
      rcases hσ with hσ | hσ <;> cases hσ
      have hk' : (p.toList ++ es.toList)[p.toList.length + k]? = some (q.1, q.2) := by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hes,
          Array.getElem?_toList, hk]
      obtain ⟨a2, b2, E2, hres, hag2, hlv2, aft2⟩ := joined E' _ q.1 q.2 σ1' σ2' hag' hlv' hk' aft'
      exact ⟨σ2', a2, b2, E2, Or.inr rfl, hres, hag2, hlv2, aft2⟩
    · refine ⟨.br l' σ2', hr', rfl, fun σ1'' hσ => ?_, fun l'' σ1'' _ h => ?_⟩
      · rcases hσ with hσ | hσ <;> cases hσ; exact absurd rfl hl
      · cases h
        obtain ⟨hw, inv4, fr4, hp⟩ := under E' hag' hlv'
        obtain ⟨gj, -, -⟩ := joinPathsLazy_ip htm0 htm1 inv4 fr4 (fun q hq => (hp q hq).1)
          (fun x hx q hq q' hq' => by rw [(hp q hq).2.1 x hx, (hp q' hq').2.1 x hx])
          (fun x hx q hq q' hq' => by rw [(hp q hq).2.2 x hx, (hp q' hq').2.2 x hx]) h
        refine ⟨σ2', E', k, q, rfl, ?_, hag', hlv', aft'.prefix (by have := gj.pre; rw [hst42] at this; exact this)⟩
        rw [ex_of_exits hxj, hx4 l', ite_eq_right_iff.mpr (fun he => absurd he hl), hx3 l',
          ite_eq_right_iff.mpr (fun he => absurd he hl)]; exact hk
  | ret vs σ1' =>
    exact ⟨r', hr', heq, fun _ h => (by rcases h with h | h <;> cases h), fun _ _ _ h => (by cases h)⟩
  | trap rr σ1' =>
    exact ⟨r', hr', heq, fun _ h => (by rcases h with h | h <;> cases h), fun _ _ _ h => (by cases h)⟩
  | err => obtain ⟨_, _, hne⟩ := hr; exact absurd rfl hne

set_option maxHeartbeats 1200000 in
theorem loopRound_cf {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy} {w : Nat}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1) {n : Nat}
    (ihw : RNw cfg tm0 tm1 results w n) (ihr : RNlr cfg tm0 tm1 results w n) :
    RNlr cfg tm0 tm1 results w (n + 1) := by
  intro E st st' l body body' a b wIn wOut round res σ1 σ2 hbx hby htx hty hinv hfr hlv hab
    hwIn hwOut hjsym hentry hpres h r hrun
  have ipw : IPw cfg tm0 tm1 results w n := (walk_cfip htm0 htm1 n).1
  rw [loopRound.eq_def] at h
  simp only at h
  ok_step h as cf st0 h0
  rw [ok_read] at h0; obtain ⟨hcf, hst0⟩ := h0; subst cf; subst st0
  ok_step h as j st1 h1
  obtain ⟨hj_eq, hs1, hn1⟩ := fresh_spec h1; subst j
  have hst1x : st1.exits = st.exits := (XK.fresh).run _ _ _ _ h1
  have hinv1 : Inv E st1.store := by rw [hs1]; exact hinv
  have hfr1 : Fresh st1.store st1.next := by rw [hs1, hn1]; exact hfr.mono (Nat.le_succ _)
  have hj1 : st.next < st1.next := by rw [hn1]; exact Nat.lt_succ_self _
  obtain ⟨sa0, sb0⟩ := hab.sideOk
  have sa1 : SideOk E tm0 st1.store w a := by rw [hs1]; exact sa0
  have sb1 : SideOk E tm1 st1.store w b := by rw [hs1]; exact sb0
  have hcertd : ∀ (xs : List (LocalId × LocalId × Nat × W)),
      xs.filter (fun (_, g, _, _) => a.regs.contains g) = [] := fun xs => by
    rw [hab.ga]; simp [filter_false_nil]
  have hregsBoth : (dedup ([] ++ [])).filter (fun g => a.regs.contains g && b.regs.contains g) = [] := rfl
  let joint := (dedup (wIn ++ wOut)).filter (PJoint cfg body body' a b)
  let wInS := setOf wIn
  let wOutS := setOf wOut
  let jointS := setOf joint
  have hjab : ∀ y, jointS.contains y = true → a.vals.contains y = true ∧ b.vals.contains y = true := fun y hy => by
    have hpj := (List.mem_filter.mp ((mem_setOf joint y).mp hy)).2
    simp only [PJoint, Bool.and_eq_true] at hpj
    exact ⟨hpj.1.1.1.2, hpj.1.1.2⟩
  -- entry check (on round 1) or inherited `hentry` gives `hjoint_eq`
  simp only [hcertd] at h
  obtain ⟨st2, h2, h⟩ := ok_if_unit h
  have hst2_eq : st2 = st1 ∧ ∀ x, PJoint cfg body body' a b x = true → (x ∈ wIn ∨ x ∈ wOut) →
      ∃ t, a.vals[x]? = some t ∧ b.vals[x]? = some t := by
    rcases h2 with ⟨_, h2⟩ | ⟨hr1, h2⟩
    · obtain ⟨hs2, hj2, -⟩ := checkLoopRel_empty_spec rfl hregsBoth h2
      exact ⟨hs2, fun x hpj hor => hj2 x (List.mem_filter.mpr ⟨(mem_dedup _ _).mpr (List.mem_append.mpr hor), hpj⟩)⟩
    · have hrpos : round > 0 := by
        cases round with
        | zero => simp at hr1
        | succ _ => exact Nat.succ_pos _
      exact ⟨h2, hentry hrpos⟩
  obtain ⟨hst2, hjoint_eq⟩ := hst2_eq
  subst st2
  try simp only [] at h
  -- head symbol bindings
  ok_step h as ab3 st3 h3
  obtain ⟨a3, b3⟩ := ab3
  obtain ⟨g3, hx3, hn3, sa3, sb3, ar3, at3, al3, br3, bt3, bl3, hnot3, hmem3⟩ :=
    loopHead_spec htm0 htm1 hinv1 hlv hj1 sa1 sb1 hjab h3
  -- empty loops over regions, world = false, keep = [], certd = []
  ok_step h as ab4 st4 h4
  have hab4 : ab4 = (a3, b3) ∧ st4 = st3 := by
    change Ok (forIn (dedup ([] ++ [])) (a3, b3) _) cfg st3 ab4 st4 at h4
    have hnil : dedup ([] ++ []) = [] := rfl
    rw [hnil, List.forIn_nil, ok_pure] at h4; exact h4
  obtain ⟨hab4, hst4⟩ := hab4; subst ab4; subst st4
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  ok_step h as ab5 st5 h5
  rw [List.forIn_nil, ok_pure] at h5; obtain ⟨hab5, hst5⟩ := h5; subst ab5; subst st5
  ok_step h as b6 st6 h6
  rw [List.forIn_nil, ok_pure] at h6; obtain ⟨hb6, hst6⟩ := h6; subst b6; subst st6
  let a' := eraseVals (tempInL cfg body) a3
  let b' := eraseVals (tempOutL cfg body') b3
  have g01 : Grown E st st1 :=
    ⟨hinv1, by rw [hs1]; exact Prefix.refl _, fun _ => hfr1, by rw [hn1]; exact Nat.le_succ _⟩
  have g03 : Grown E st st3 := g01.trans g3
  have hfr3 : Fresh st3.store st3.next := g3.fresh hfr1
  ok_step h as st_bef st7 h7
  rw [ok_get] at h7; obtain ⟨hst_bef, hst7⟩ := h7; subst st_bef; subst st7
  ok_step h as saved st8 h8
  obtain ⟨hsv, hs8, hn8, hx8⟩ := takeExits_spec h8
  ok_step h as p st9 h9
  ok_step h as backs st10 h10
  obtain ⟨hbk, hs10, hn10, hx10⟩ := takeExits_spec h10
  ok_step h as u11 st11 h11
  obtain ⟨hs11, hn11, hx11⟩ := restore_spec (by rw [hx10 l]; simp) h11
  have hst11 : st11.store = st9.store := by rw [hs11, hs10]
  have hnt11 : st11.next = st9.next := by rw [hn11, hn10]
  have hw_ip : IPres E tm0 tm1 w body body' a' b' st8 st9 p :=
    ipw E hbx hby htx hty (by rw [hs8]; exact g3.inv) (by rw [hs8, hn8]; exact hfr3) hlv
      (by rw [hs8]; exact eraseVals_ok _ sa3) (by rw [hs8]; exact eraseVals_ok _ sb3) h9
  have g0_11 : Grown E st st11 :=
    (g03.trans (Grown.same g3.inv hs8 hn8)).trans (hw_ip.grown.trans (Grown.same hw_ip.grown.inv hst11 hnt11))
  have hfr11 : Fresh st11.store st11.next := by rw [hst11, hnt11]; exact hw_ip.fresh
  -- `more` loop does nothing
  ok_step h as more st12 h12
  have hmore : more = [] ∧ st12 = st11 :=
    ok_forIn_inv (I := fun r s => r = [] ∧ s = st11)
      (fun _ r s res' s' ⟨hr, hs⟩ hstep => by
        subst hr hs
        simp only [List.contains_nil, Bool.not_false, Bool.true_or, ↓reduceIte] at hstep
        rw [ok_pure] at hstep; obtain ⟨rfl, rfl⟩ := hstep; exact ⟨[], rfl, rfl, rfl⟩)
      ⟨rfl, rfl⟩ h12
  obtain ⟨hmore_eq, hst12⟩ := hmore; subst more; subst st12
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  -- Given ANY `(σa, σb)` satisfying `HeadRel` for this round, construct `Ek := E.setLval st.next fk`
  -- such that `After Ek tm0 tm1 st8.store w a' b' σa σb false` holds and `Ek` agrees with `E` on `st.store`!
  have mkHeadEnv : ∀ (σa σb : FlowSem.State),
      HeadRel cfg E tm0 tm1 st.store body body' a b wIn wOut σa σb →
      ∃ Ek : Env, Agrees E Ek st.store ∧ Inv Ek st8.store ∧ TyLval tm0 tm1 Ek ∧
        After Ek tm0 tm1 st8.store w a' b' σa σb false ∧
        (∀ x, (jointS.contains x = true → ∃ v, σa.env[x]? = some v ∧ σb.env[x]? = some v ∧ Ek.lval st.next x 2 = v) ∧
              (a.vals.contains x = true → ∃ v, σa.env[x]? = some v ∧ Ek.lval st.next x 0 = v) ∧
              (b.vals.contains x = true → ∃ v, σb.env[x]? = some v ∧ Ek.lval st.next x 1 = v)) := by
    intro σa σb hhr
    let fk (x s : Nat) : Nat :=
      if s == 0 then σa.env[x]?.getD 0
      else if s == 1 then σb.env[x]?.getD 0
      else if jointS.contains x then σa.env[x]?.getD 0
      else 0
    let Ek : Env := E.setLval st.next fk
    have hag : Agrees E Ek st.store := Fresh.setLval hfr E fk
    have hag1 : Agrees E Ek st1.store := by rw [hs1]; exact hag
    have hlvK : TyLval tm0 tm1 Ek := hlv.setLval st.next fk fun x => by
      have h0 : (FlowSem.TyVal (tm0.get? x) 0 → FlowSem.TyVal (tm0.get? x) (fk x 0)) ∧
          (rngOfTy (tm0.get? x)).Mem (fk x 0) := by
        simp only [fk, beq_self_eq_true, ↓reduceIte]
        cases hx : σa.env[x]? with
        | none => exact ⟨id, rngOfTy_zero _⟩
        | some v => exact ⟨fun _ => hhr.ty1 x v hx, rngOfTy_mem (hhr.ty1 x v hx)⟩
      have h1 : (FlowSem.TyVal (tm1.get? x) 0 → FlowSem.TyVal (tm1.get? x) (fk x 1)) ∧
          (rngOfTy (tm1.get? x)).Mem (fk x 1) := by
        simp only [fk, show (1 == 0) = false by decide, beq_self_eq_true, ↓reduceIte]
        cases hx : σb.env[x]? with
        | none => exact ⟨id, rngOfTy_zero _⟩
        | some v => exact ⟨fun _ => hhr.ty2 x v hx, rngOfTy_mem (hhr.ty2 x v hx)⟩
      have h2 : (FlowSem.TyVal (tm0.get? x) 0 → FlowSem.TyVal (tm0.get? x) (fk x 2)) ∧
          (FlowSem.TyVal (tm1.get? x) 0 → FlowSem.TyVal (tm1.get? x) (fk x 2)) ∧
          (rngOfTy (tm0.get? x)).Mem (fk x 2) := by
        simp only [fk, show (2 == 0) = false by decide, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        by_cases hjx : jointS.contains x = true
        · simp only [hjx, ↓reduceIte]
          have hm := List.mem_filter.mp ((mem_setOf joint x).mp hjx)
          have hor := List.mem_append.mp ((mem_dedup _ _).mp hm.1)
          obtain ⟨v, hva, hvb⟩ := hhr.joint x hm.2 hor
          rw [hva]; simp only [Option.getD_some]
          exact ⟨fun _ => hhr.ty1 x v hva, fun _ => hhr.ty2 x v hvb, rngOfTy_mem (hhr.ty1 x v hva)⟩
        · simp only [hjx, Bool.false_eq_true, ↓reduceIte]
          exact ⟨id, id, rngOfTy_zero _⟩
      exact ⟨fun h => ⟨h0.1 h, h2.1 h⟩, fun h => ⟨h1.1 h, h2.2.1 h⟩, h0.2, h1.2, h2.2.2⟩
    -- Re-run `loopHead_spec` under `Ek`!
    obtain ⟨g3K, -, -, sa3K, sb3K, ar3K, at3K, al3K, br3K, bt3K, bl3K, hnot3K, hmem3K⟩ :=
      loopHead_spec htm0 htm1 (hinv1.congr hag1) hlvK hj1
        ⟨sa1.1.congr hag1, sa1.2⟩ ⟨sb1.1.congr hag1, sb1.2⟩ hjab h3
    have hinv8K : Inv Ek st8.store := by rw [hs8]; exact g3K.inv
    have p03 : Prefix st.store.nodes st3.store.nodes := by rw [← hs1]; exact g3K.pre
    have p08 : Prefix st.store.nodes st8.store.nodes := by rw [hs8]; exact p03
    have hval_old : ∀ t, t < st.store.nodes.size → val Ek st8.store.nodes t = val E st.store.nodes t := fun t ht => by
      rw [val_prefix Ek p08 t ht, hag t]
    obtain ⟨eraR, eraW, eraRng, eraT, eraRel⟩ := eraseVals_fields (tempInL cfg body) a3
    obtain ⟨erbR, erbW, erbRng, erbT, erbRel⟩ := eraseVals_fields (tempOutL cfg body') b3
    have hfk : ∀ x, (jointS.contains x = true → ∃ v, σa.env[x]? = some v ∧ σb.env[x]? = some v ∧ Ek.lval st.next x 2 = v) ∧
        (a.vals.contains x = true → ∃ v, σa.env[x]? = some v ∧ Ek.lval st.next x 0 = v) ∧
        (b.vals.contains x = true → ∃ v, σb.env[x]? = some v ∧ Ek.lval st.next x 1 = v) := by
      intro x
      refine ⟨fun hjx => ?_, fun hax => ?_, fun hbx' => ?_⟩
      · have hm := List.mem_filter.mp ((mem_setOf joint x).mp hjx)
        have hor := List.mem_append.mp ((mem_dedup _ _).mp hm.1)
        obtain ⟨v, hva, hvb⟩ := hhr.joint x hm.2 hor
        exact ⟨v, hva, hvb, by
          simp only [Ek, Env.setLval, ↓reduceIte, fk,
            show (2 == 0) = false by decide, show (2 == 1) = false by decide,
            Bool.false_eq_true, hjx, hva, Option.getD_some]⟩
      · obtain ⟨v, hva⟩ := Option.isSome_iff_exists.mp (hhr.domA x hax)
        exact ⟨v, hva, by simp only [Ek, Env.setLval, beq_self_eq_true, ↓reduceIte, fk, hva, Option.getD_some]⟩
      · obtain ⟨v, hvb⟩ := Option.isSome_iff_exists.mp (hhr.domB x hbx')
        exact ⟨v, hvb, by
          simp only [Ek, Env.setLval, beq_self_eq_true, ↓reduceIte, fk,
            show (1 == 0) = false by decide, Bool.false_eq_true, hvb, Option.getD_some]⟩
    refine ⟨Ek, hag, hinv8K, hlvK, ?_, hfk⟩
    refine ⟨((hab.pa.congr hag).prefix p08).of_fields (by rw [eraRng, ar3K]) (by rw [eraT, at3K]) (by rw [eraRel, al3K]),
      ((hab.pb.congr hag).prefix p08).of_fields (by rw [erbRng, br3K]) (by rw [erbT, bt3K]) (by rw [erbRel, bl3K]),
      ⟨fun x t hx => ?_, fun h => by cases h⟩, ⟨fun x t hx => ?_, fun h => by cases h⟩,
      hhr.ty1, hhr.ty2, by rw [eraR]; exact sa3K.2.1, by rw [erbR]; exact sb3K.2.1,
      by rw [eraW]; exact sa3K.2.2, by rw [erbW]; exact sb3K.2.2⟩
    · -- `SideRel` for `a'`
      rw [eraseVals_get] at hx
      by_cases hnt : x ∈ tempInL cfg body
      · simp only [hnt, ↓reduceIte] at hx; cases hx
      · simp only [hnt, ↓reduceIte] at hx
        by_cases hm : x ∈ dedup (wIn ++ wOut)
        · by_cases hjx : jointS.contains x = true
          · obtain ⟨t', ha3', -, ht', -, hv'⟩ := (hmem3K x hm).1 hjx
            rw [ha3'] at hx; cases hx
            obtain ⟨v, hva, -, hekv⟩ := (hfk x).1 hjx
            exact ⟨by rw [hs8]; exact ht', by rw [hs8, hv', hekv, hva]⟩
          · have hjF : jointS.contains x = false := by revert hjx; cases jointS.contains x <;> simp
            have hsub := ((hmem3K x hm).2 hjF).1
            by_cases hci : (wInS.contains x && a.vals.contains x) = true
            · simp only [wInS, hci, ↓reduceIte] at hsub
              obtain ⟨t', ha3', ht', -, hv'⟩ := hsub
              rw [ha3'] at hx; cases hx
              have hax : a.vals.contains x = true := (Bool.and_eq_true _ _ |>.mp hci).2
              obtain ⟨v, hva, hekv⟩ := (hfk x).2.1 hax
              exact ⟨by rw [hs8]; exact ht', by rw [hs8, hv', hekv, hva]⟩
            · simp only [wInS, hci, Bool.false_eq_true, ↓reduceIte] at hsub
              rw [hsub] at hx
              have hax : a.vals.contains x = true := by rw [Std.TreeMap.contains_eq_isSome_getElem?, hx]; rfl
              have hnw : x ∉ wIn := fun hwi => hci (by simp [wInS, (mem_setOf wIn x).mpr hwi, hax])
              have hlt : t < st.store.nodes.size := (hab.ra.vals x t hx).1
              exact ⟨Nat.lt_of_lt_of_le hlt p08.1, by rw [hval_old t hlt, hhr.fixA x t hx hnw hnt]⟩
        · rw [(hnot3K x hm).1] at hx
          have hnw : x ∉ wIn := fun hwi => hm ((mem_dedup _ _).mpr (List.mem_append.mpr (Or.inl hwi)))
          have hlt : t < st.store.nodes.size := (hab.ra.vals x t hx).1
          exact ⟨Nat.lt_of_lt_of_le hlt p08.1, by rw [hval_old t hlt, hhr.fixA x t hx hnw hnt]⟩
    · -- `SideRel` for `b'`
      rw [eraseVals_get] at hx
      by_cases hnt : x ∈ tempOutL cfg body'
      · simp only [hnt, ↓reduceIte] at hx; cases hx
      · simp only [hnt, ↓reduceIte] at hx
        by_cases hm : x ∈ dedup (wIn ++ wOut)
        · by_cases hjx : jointS.contains x = true
          · obtain ⟨t', -, hb3', ht', -, hv'⟩ := (hmem3K x hm).1 hjx
            rw [hb3'] at hx; cases hx
            obtain ⟨v, -, hvb, hekv⟩ := (hfk x).1 hjx
            exact ⟨by rw [hs8]; exact ht', by rw [hs8, hv', hekv, hvb]⟩
          · have hjF : jointS.contains x = false := by revert hjx; cases jointS.contains x <;> simp
            have hsub := ((hmem3K x hm).2 hjF).2
            by_cases hco : (wOutS.contains x && b.vals.contains x) = true
            · simp only [wOutS, hco, ↓reduceIte] at hsub
              obtain ⟨t', hb3', ht', -, hv'⟩ := hsub
              rw [hb3'] at hx; cases hx
              have hbx' : b.vals.contains x = true := (Bool.and_eq_true _ _ |>.mp hco).2
              obtain ⟨v, hvb, hekv⟩ := (hfk x).2.2 hbx'
              exact ⟨by rw [hs8]; exact ht', by rw [hs8, hv', hekv, hvb]⟩
            · simp only [wOutS, hco, Bool.false_eq_true, ↓reduceIte] at hsub
              rw [hsub] at hx
              have hbx' : b.vals.contains x = true := by rw [Std.TreeMap.contains_eq_isSome_getElem?, hx]; rfl
              have hnw : x ∉ wOut := fun hwo => hco (by simp [wOutS, (mem_setOf wOut x).mpr hwo, hbx'])
              have hlt : t < st.store.nodes.size := (hab.rb.vals x t hx).1
              exact ⟨Nat.lt_of_lt_of_le hlt p08.1, by rw [hval_old t hlt, hhr.fixB x t hx hnw hnt]⟩
        · rw [(hnot3K x hm).2] at hx
          have hnw : x ∉ wOut := fun hwo => hm ((mem_dedup _ _).mpr (List.mem_append.mpr (Or.inr hwo)))
          have hlt : t < st.store.nodes.size := (hab.rb.vals x t hx).1
          exact ⟨Nat.lt_of_lt_of_le hlt p08.1, by rw [hval_old t hlt, hhr.fixB x t hx hnw hnt]⟩
  -- helpers for `same`, `fixIn`, `fixOut`
  let same (side : Nat) (x : LocalId) : Bool :=
    match (if side == 0 then a' else b').vals.get? x with
    | some vh => backs.all fun (ba, bb) => (if side == 0 then ba else bb).vals.get? x == some vh
    | none => false
  let fixIn := wIn.filter fun x => if jointS.contains x then same 0 x && same 1 x else same 0 x
  let fixOut := wOut.filter fun x => if jointS.contains x then same 0 x && same 1 x else same 1 x
  let asym := joint.any fun x => !wInS.contains x || !wOutS.contains x
  have h_split := ok_if_split h; clear h
  rcases h_split with ⟨_, h⟩ | ⟨_, h⟩
  · -- Recursive round: narrow `(wIn, wOut)` to `(wIn', wOut')` and strengthen `hpres`!
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    ok_step h as u13 st13 h13
    rw [ok_modify] at h13; subst h13
    let wIn' := wIn.filter (!(setOf fixIn).contains ·)
    let wOut' := wOut.filter (!(setOf fixOut).contains ·)
    have hwIn' : ∀ x, x ∈ wIn' → x ∈ writesOf body ∧ cfg.mut_[0]!.contains x = true :=
      fun x hx => hwIn x (List.mem_filter.mp hx).1
    have hwOut' : ∀ x, x ∈ wOut' → x ∈ writesOf body' ∧ cfg.mut_[1]!.contains x = true :=
      fun x hx => hwOut x (List.mem_filter.mp hx).1
    have hjsym' : ∀ x, PJoint cfg body body' a b x = true → (x ∈ wIn' ∨ x ∈ wOut') →
        (x ∉ wIn' → x ∉ writesOf body) ∧ (x ∉ wOut' → x ∉ writesOf body') := by
      intro x hpj hor
      have hor0 : x ∈ wIn ∨ x ∈ wOut := hor.elim (fun hm => Or.inl (List.mem_filter.mp hm).1)
        (fun hm => Or.inr (List.mem_filter.mp hm).1)
      have hxj : jointS.contains x = true := by
        rw [mem_setOf]; exact List.mem_filter.mpr ⟨(mem_dedup _ _).mpr (List.mem_append.mpr hor0), hpj⟩
      have hnotS : ¬ (same 0 x && same 1 x) = true := by
        intro hs
        rcases hor with hm | hm
        · have hnf := (List.mem_filter.mp hm).2
          have hfi : x ∈ fixIn := List.mem_filter.mpr ⟨(List.mem_filter.mp hm).1, by simp [hxj, hs]⟩
          rw [Bool.not_eq_true', Bool.eq_false_iff] at hnf
          exact hnf ((mem_setOf fixIn x).mpr hfi)
        · have hnf := (List.mem_filter.mp hm).2
          have hfo : x ∈ fixOut := List.mem_filter.mpr ⟨(List.mem_filter.mp hm).1, by simp [hxj, hs]⟩
          rw [Bool.not_eq_true', Bool.eq_false_iff] at hnf
          exact hnf ((mem_setOf fixOut x).mpr hfo)
      have hsub := hjsym x hpj hor0
      refine ⟨fun hni => hsub.1 fun hwi => hni (List.mem_filter.mpr ⟨hwi, ?_⟩),
              fun hno => hsub.2 fun hwo => hno (List.mem_filter.mpr ⟨hwo, ?_⟩)⟩
      · rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hm
        have := (List.mem_filter.mp ((mem_setOf fixIn x).mp hm)).2
        simp only [hxj, ↓reduceIte] at this; exact hnotS this
      · rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hm
        have := (List.mem_filter.mp ((mem_setOf fixOut x).mp hm)).2
        simp only [hxj, ↓reduceIte] at this; exact hnotS this
    have hentry' : round + 1 > 0 → ∀ x, PJoint cfg body body' a b x = true → (x ∈ wIn' ∨ x ∈ wOut') →
        ∃ t, a.vals[x]? = some t ∧ b.vals[x]? = some t :=
      fun _ x hpj hor => hjoint_eq x hpj (hor.elim (fun hm => Or.inl (List.mem_filter.mp hm).1)
        (fun hm => Or.inr (List.mem_filter.mp hm).1))
    -- Any `(σa, σb)` satisfying `HeadRel` for `(wIn', wOut')` at `st11.store` satisfies `HeadRel` for `(wIn, wOut)` at `st.store`!
    have hhr_up : ∀ σa σb, HeadRel cfg E tm0 tm1 st11.store body body' a b wIn' wOut' σa σb →
        HeadRel cfg E tm0 tm1 st.store body body' a b wIn wOut σa σb := by
      intro σa σb hhr'
      refine ⟨hhr'.ty1, hhr'.ty2, hhr'.domA, hhr'.domB, fun x t hax hnw hnt => ?_,
        fun x t hbx' hnw hnt => ?_, fun x hpj hor => ?_⟩
      · have hnw' : x ∉ wIn' := fun hm => hnw (List.mem_filter.mp hm).1
        rw [hhr'.fixA x t hax hnw' hnt, val_prefix E g0_11.pre t (hab.ra.vals x t hax).1]
      · have hnw' : x ∉ wOut' := fun hm => hnw (List.mem_filter.mp hm).1
        rw [hhr'.fixB x t hbx' hnw' hnt, val_prefix E g0_11.pre t (hab.rb.vals x t hbx').1]
      · by_cases hor' : x ∈ wIn' ∨ x ∈ wOut'
        · exact hhr'.joint x hpj hor'
        · simp only [not_or] at hor'
          obtain ⟨t, hax, hbx'⟩ := hjoint_eq x hpj hor
          have hntA : x ∉ tempInL cfg body := by
            have h1 : (!(setOf (tempInL cfg body)).contains x) = true := by
              simp only [PJoint, Bool.and_eq_true] at hpj; exact hpj.1.2
            intro hm; rw [Bool.not_eq_true', Bool.eq_false_iff] at h1; exact h1 ((mem_setOf _ _).mpr hm)
          have hntB : x ∉ tempOutL cfg body' := by
            have h1 : (!(setOf (tempOutL cfg body')).contains x) = true := by
              simp only [PJoint, Bool.and_eq_true] at hpj; exact hpj.2
            intro hm; rw [Bool.not_eq_true', Bool.eq_false_iff] at h1; exact h1 ((mem_setOf _ _).mpr hm)
          exact ⟨val E st11.store.nodes t, hhr'.fixA x t hax hor'.1 hntA, hhr'.fixB x t hbx' hor'.2 hntB⟩
    -- Prove strengthened `hpres'` for `(wIn', wOut')`!
    have hpres' : ∀ σa σb σa' σb', HeadRel cfg E tm0 tm1 st11.store body body' a b wIn' wOut' σa σb →
        FlowSem.Reach (FlowSem.dropG (ksOf cfg 0) body) σa (.br l σa') →
        FlowSem.Reach body' σb (.br l σb') →
        (∀ x t, a.vals[x]? = some t → x ∉ wIn' → x ∉ tempInL cfg body →
          σa'.env[x]? = some (val E st11.store.nodes t)) ∧
        (∀ x t, b.vals[x]? = some t → x ∉ wOut' → x ∉ tempOutL cfg body' →
          σb'.env[x]? = some (val E st11.store.nodes t)) := by
      intro σa σb σa' σb' hhr' hra hrb
      have hhr0 := hhr_up σa σb hhr'
      obtain ⟨hpA, hpB⟩ := hpres σa σb σa' σb' hhr0 hra hrb
      obtain ⟨Ek, hagK, hinv8K, hlvK, aft8K, hfk⟩ := mkHeadEnv σa σb hhr0
      obtain ⟨o', hro', -, -, hbr_w⟩ := ihw Ek hbx hby htx hty hinv8K (by rw [hs8, hn8]; exact hfr3) hlvK aft8K h9 (.br l σa') hra
      obtain ⟨σb'', E', idx, q, rfl, hidx, hag', -, aft'⟩ := hbr_w l σa' rfl
      have hσb_eq : σb'' = σb' := by have := hro'.det hrb; cases this; rfl
      subst σb''
      have hq_mem : q ∈ backs := by rw [hbk]; exact Array.mem_of_getElem? hidx
      have p89 : Prefix st8.store.nodes st9.store.nodes := by
        have := (ipw Ek hbx hby htx hty hinv8K (by rw [hs8, hn8]; exact hfr3) hlvK
          aft8K.sideOk.1 aft8K.sideOk.2 h9).grown.pre
        exact this
      refine ⟨fun x t hax hnw' hnt => ?_, fun x t hbx' hnw' hnt => ?_⟩
      · by_cases hnw : x ∉ wIn
        · rw [val_prefix E g0_11.pre t (hab.ra.vals x t hax).1]; exact hpA x t hax hnw hnt
        · have hwi : x ∈ wIn := Classical.byContradiction hnw
          have hfi : x ∈ fixIn := by
            apply Classical.byContradiction; intro hnfi
            apply hnw'; exact List.mem_filter.mpr ⟨hwi, by simp [Bool.eq_false_iff.mpr fun hm => hnfi ((mem_setOf fixIn x).mp hm)]⟩
          have hsame0 : same 0 x = true := by
            have h2 := (List.mem_filter.mp hfi).2
            by_cases hjx : jointS.contains x = true
            · simp only [hjx, ↓reduceIte, Bool.and_eq_true] at h2; exact h2.1
            · simp only [hjx, Bool.false_eq_true, ↓reduceIte] at h2; exact h2
          simp only [same, beq_self_eq_true, ↓reduceIte] at hsame0
          cases hvh : a'.vals.get? x with
          | none => rw [hvh] at hsame0; cases hsame0
          | some vh =>
            rw [hvh] at hsame0
            simp only [Array.all_eq_true, beq_iff_eq] at hsame0
            obtain ⟨bi, hbi, hbeq⟩ := Array.mem_iff_getElem.mp hq_mem
            have hq1 : q.1.vals[x]? = some vh := by rw [← hbeq]; simpa using hsame0 bi hbi
            have ha'vh : a'.vals[x]? = some vh := by simpa using hvh
            have hvh_lt : vh < st8.store.nodes.size := (aft8K.ra.vals x vh ha'vh).1
            have hvh_val : some (val Ek st8.store.nodes vh) = σa.env[x]? := (aft8K.ra.vals x vh ha'vh).2.symm
            have hσa_val : σa.env[x]? = some (val E st11.store.nodes t) := hhr'.fixA x t hax hnw' hnt
            have hσa'_val : σa'.env[x]? = some (val E' st9.store.nodes vh) := (aft'.ra.vals x vh hq1).2
            rw [hσa'_val, val_prefix E' p89 vh hvh_lt, hag' vh, hvh_val, hσa_val]
      · by_cases hnw : x ∉ wOut
        · rw [val_prefix E g0_11.pre t (hab.rb.vals x t hbx').1]; exact hpB x t hbx' hnw hnt
        · have hwo : x ∈ wOut := Classical.byContradiction hnw
          have hfo : x ∈ fixOut := by
            apply Classical.byContradiction; intro hnfo
            apply hnw'; exact List.mem_filter.mpr ⟨hwo, by simp [Bool.eq_false_iff.mpr fun hm => hnfo ((mem_setOf fixOut x).mp hm)]⟩
          have hsame1 : same 1 x = true := by
            have h2 := (List.mem_filter.mp hfo).2
            by_cases hjx : jointS.contains x = true
            · simp only [hjx, ↓reduceIte, Bool.and_eq_true] at h2; exact h2.2
            · simp only [hjx, Bool.false_eq_true, ↓reduceIte] at h2; exact h2
          simp only [same, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hsame1
          cases hvh : b'.vals.get? x with
          | none => rw [hvh] at hsame1; cases hsame1
          | some vh =>
            rw [hvh] at hsame1
            simp only [Array.all_eq_true, beq_iff_eq] at hsame1
            obtain ⟨bi, hbi, hbeq⟩ := Array.mem_iff_getElem.mp hq_mem
            have hq2 : q.2.vals[x]? = some vh := by rw [← hbeq]; simpa using hsame1 bi hbi
            have hb'vh : b'.vals[x]? = some vh := by simpa using hvh
            have hvh_lt : vh < st8.store.nodes.size := (aft8K.rb.vals x vh hb'vh).1
            have hvh_val : some (val Ek st8.store.nodes vh) = σb.env[x]? := (aft8K.rb.vals x vh hb'vh).2.symm
            have hσb_val : σb.env[x]? = some (val E st11.store.nodes t) := hhr'.fixB x t hbx' hnw' hnt
            have hσb'_val : σb'.env[x]? = some (val E' st9.store.nodes vh) := (aft'.rb.vals x vh hq2).2
            rw [hσb'_val, val_prefix E' p89 vh hvh_lt, hag' vh, hvh_val, hσb_val]
    -- Call recursive `ihr`!
    simp only [List.filter_nil] at h
    obtain ⟨r', hr', heq, hn', hbr'⟩ := ihr E (st := { st11 with exits := st3.exits }) hbx hby htx hty g0_11.inv hfr11 hlv (hab.prefix g0_11.pre)
      hwIn' hwOut' hjsym' hentry' hpres' h r hrun
    refine ⟨r', hr', heq, fun σ1' h1' => ?_, fun l' σ1' hne h1' => ?_⟩
    · obtain ⟨σ2', a2, b2, E', h2', hres', hag', hlv', aft'⟩ := hn' σ1' h1'
      exact ⟨σ2', a2, b2, E', h2', hres', hag'.prefix g0_11.pre, hlv', aft'⟩
    · obtain ⟨σ2', E', k', q', h2', hk', hag', hlv', aft'⟩ := hbr' l' σ1' hne h1'
      exact ⟨σ2', E', k', q', h2', hk', hag'.prefix g0_11.pre, hlv', aft'⟩
  · -- Final round: check back edges, then induct on `LoopRuns`!
    rw [checkKeep_nil, pure_bind] at h
    ok_step h as u13 st13 h13
    obtain ⟨hst13, hbacks⟩ := for_backs_checkLoopRel_spec rfl hregsBoth h13; subst st13
    rw [ok_pure] at h; obtain ⟨hres_eq, hst_eq⟩ := h; subst res; subst st'
    -- Prove the result for ANY `(σa, σb)` satisfying `HeadRel`, by induction on `LoopRuns`!
    have hloop : ∀ {σa σb : FlowSem.State} {r : FlowSem.Out},
        FlowSem.LoopRuns l (FlowSem.dropG (ksOf cfg 0) body) σa r →
        HeadRel cfg E tm0 tm1 st.store body body' a b wIn wOut σa σb →
        ∃ r', FlowSem.LoopRuns l body' σb r' ∧ OutEq r r' ∧
          (∀ σ1', r = .next σ1' → ∃ σ2' a2 b2 E', r' = .next σ2' ∧
            p = some (a2, b2) ∧ Agrees E E' st.store ∧ TyLval tm0 tm1 E' ∧
            After E' tm0 tm1 st11.store w a2 b2 σ1' σ2' false) ∧
          (∀ l' σ1', l' ≠ l → r = .br l' σ1' → ∃ σ2' E', ∃ k : Nat, ∃ q : Side × Side, r' = .br l' σ2' ∧
            (ex st11 l')[k]? = some q ∧ Agrees E E' st.store ∧ TyLval tm0 tm1 E' ∧
            After E' tm0 tm1 st11.store w q.1 q.2 σ1' σ2' false) := by
      intro σa σb r hlr
      induction hlr generalizing σb with
      | @last σa r hb hnb =>
        intro hhr
        obtain ⟨Ek, hagK, hinv8K, hlvK, aft8K, -⟩ := mkHeadEnv σa σb hhr
        obtain ⟨r', hr', heq, hnx, hbr_w⟩ := ihw Ek hbx hby htx hty hinv8K (by rw [hs8, hn8]; exact hfr3) hlvK aft8K h9 r hb
        have hnb' : ∀ σ', r' ≠ .br l σ' := by
          intro σ' hr'eq; subst hr'eq
          cases r with
          | br l2 σ2 => simp only [OutEq] at heq; subst heq; exact hnb σ2 rfl
          | next _ | ret _ _ | trap _ _ | err => simp [OutEq] at heq
        have p08 : Prefix st.store.nodes st8.store.nodes := by rw [hs8, ← hs1]; exact g3.pre
        refine ⟨r', .last hr' hnb', heq, fun σ1' h1' => ?_, fun l' σ1' hne h1' => ?_⟩
        · obtain ⟨σ2', a2, b2, E', h2', hres', hag', hlv', aft'⟩ := hnx σ1' h1'
          exact ⟨σ2', a2, b2, E', h2', hres', hagK.trans (hag'.prefix p08), hlv', by rw [hst11]; exact aft'⟩
        · obtain ⟨σ2', E', k', q', h2', hk', hag', hlv', aft'⟩ := hbr_w l' σ1' h1'
          refine ⟨σ2', E', k', q', h2', ?_, hagK.trans (hag'.prefix p08), hlv', by rw [hst11]; exact aft'⟩
          rw [hx11 l', ite_eq_right_iff.mpr (fun he => absurd he hne),
              hx10 l', ite_eq_right_iff.mpr (fun he => absurd he hne)]; exact hk'
      | @again σa σa' r hb hrest ih =>
        intro hhr
        obtain ⟨Ek, hagK, hinv8K, hlvK, aft8K, -⟩ := mkHeadEnv σa σb hhr
        obtain ⟨r', hr', -, -, hbr_w⟩ := ihw Ek hbx hby htx hty hinv8K (by rw [hs8, hn8]; exact hfr3) hlvK aft8K h9 (.br l σa') hb
        obtain ⟨σb', E', k', q', rfl, hk', hag', -, aft'⟩ := hbr_w l σa' rfl
        have hq_mem : q' ∈ backs := by rw [hbk]; exact Array.mem_of_getElem? hk'
        obtain ⟨hpA, hpB⟩ := hpres σa σb σa' σb' hhr hb hr'
        have hhr_next : HeadRel cfg E tm0 tm1 st.store body body' a b wIn wOut σa' σb' := by
          refine ⟨aft'.ta, aft'.tb, fun x hax => ?_, fun x hbx' => ?_, hpA, hpB, fun x hpj hor => ?_⟩
          · obtain ⟨Na, hNa, -⟩ := hb
            exact exec_dom_mono Na _ σa σa' (by rw [hNa]; rfl) x (hhr.domA x hax)
          · obtain ⟨Nb, hNb, -⟩ := hr'
            exact exec_dom_mono Nb _ σb σb' (by rw [hNb]; rfl) x (hhr.domB x hbx')
          · have hxj : x ∈ joint := List.mem_filter.mpr ⟨(mem_dedup _ _).mpr (List.mem_append.mpr hor), hpj⟩
            obtain ⟨t, hq1, hq2⟩ := (hbacks q' hq_mem).1 x hxj
            exact ⟨val E' st9.store.nodes t, (aft'.ra.vals x t hq1).2, (aft'.rb.vals x t hq2).2⟩
        obtain ⟨r'', hr'', heq'', hn'', hbr''⟩ := ih hhr_next
        exact ⟨r'', .again hr' hr'', heq'', hn'', hbr''⟩
    -- Entry state `(σ1, σ2)` satisfies `HeadRel`!
    have hhr0 : HeadRel cfg E tm0 tm1 st.store body body' a b wIn wOut σ1 σ2 := by
      refine ⟨hab.ta, hab.tb, fun x hax => ?_, fun x hbx' => ?_,
        fun x t hx _ _ => (hab.ra.vals x t hx).2, fun x t hx _ _ => (hab.rb.vals x t hx).2,
        fun x hpj hor => ?_⟩
      · rw [Std.TreeMap.contains_eq_isSome_getElem?] at hax
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hax
        rw [(hab.ra.vals x t ht).2]; rfl
      · rw [Std.TreeMap.contains_eq_isSome_getElem?] at hbx'
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hbx'
        rw [(hab.rb.vals x t ht).2]; rfl
      · obtain ⟨t, hax, hbx'⟩ := hjoint_eq x hpj hor
        exact ⟨val E st.store.nodes t, (hab.ra.vals x t hax).2, (hab.rb.vals x t hbx').2⟩
    exact hloop hrun hhr0

theorem loopBoth_cf {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy} {w : Nat}
    {n : Nat} (ihr : RNlr cfg tm0 tm1 results w n) : RNl cfg tm0 tm1 results w (n + 1) := by
  intro E st st' l body body' a b res σ1 σ2 hbx hby htx hty hinv hfr hlv hab h r hrun
  rw [loopBoth.eq_def] at h
  simp only at h
  ok_step h as cf st0 h0
  rw [ok_read] at h0; obtain ⟨hcf, hst0⟩ := h0; subst cf; subst st0
  rw [memWrites_cfL _ _ hbx, memWrites_cfL _ _ hby] at h
  simp only [Bool.or_self] at h
  ok_step h as wIn st1 h1
  obtain ⟨hst1, hwIn⟩ := mutWrites_spec h1; subst st1; subst wIn
  ok_step h as wOut st2 h2
  obtain ⟨hst2, hwOut⟩ := mutWrites_spec h2; subst st2; subst wOut
  have hnil0 : (dedup []).filter a.regs.contains = [] := rfl
  have hnil1 : (dedup []).filter b.regs.contains = [] := rfl
  rw [hnil0, hnil1] at h
  simp only [List.isEmpty_nil, Bool.true_or, ↓reduceIte, pure_bind] at h
  refine ihr E hbx hby htx hty hinv hfr hlv hab ?_ ?_ ?_ (fun h => by cases h) ?_ h r hrun
  · intro x hx; exact List.mem_filter.mp ((mem_dedup _ _).mp hx)
  · intro x hx; exact List.mem_filter.mp ((mem_dedup _ _).mp hx)
  · intro x hpj _
    have hntIn : x ∉ tempInL cfg body := by
      have h1 : (!(setOf (tempInL cfg body)).contains x) = true := by
        simp only [PJoint, Bool.and_eq_true] at hpj; exact hpj.1.2
      intro hm; rw [Bool.not_eq_true', Bool.eq_false_iff] at h1; exact h1 ((mem_setOf _ _).mpr hm)
    have hntOut : x ∉ tempOutL cfg body' := by
      have h1 : (!(setOf (tempOutL cfg body')).contains x) = true := by
        simp only [PJoint, Bool.and_eq_true] at hpj; exact hpj.2
      intro hm; rw [Bool.not_eq_true', Bool.eq_false_iff] at h1; exact h1 ((mem_setOf _ _).mpr hm)
    refine ⟨fun hni hwb => hni ?_, fun hno hwb => hno ?_⟩
    · rw [mem_dedup, List.mem_filter]; refine ⟨hwb, ?_⟩
      apply Classical.byContradiction; intro hnm; apply hntIn
      exact List.mem_filter.mpr ⟨hwb, by simp [Bool.eq_false_iff.mpr hnm]⟩
    · rw [mem_dedup, List.mem_filter]; refine ⟨hwb, ?_⟩
      apply Classical.byContradiction; intro hnm; apply hntOut
      exact List.mem_filter.mpr ⟨hwb, by simp [Bool.eq_false_iff.mpr hnm]⟩
  · -- Base case of `hpres`: locals not in `wIn` and not in `tempInL` are not in `writesOf body`!
    intro σa σb σa' σb' hhr ⟨Na, hNa, _⟩ ⟨Nb, hNb, _⟩
    refine ⟨fun x t hax hnw hnt => ?_, fun x t hbx' hnw hnt => ?_⟩
    · have hnotW : x ∉ writesOf body := fun hwb => by
        by_cases hmut : cfg.mut_[0]!.contains x = true
        · exact hnw ((mem_dedup _ _).mpr (List.mem_filter.mpr ⟨hwb, hmut⟩))
        · exact hnt (List.mem_filter.mpr ⟨hwb, by simp [Bool.eq_false_iff.mpr hmut]⟩)
      rw [exec_frame Na _ σa σa' (by rw [hNa]; rfl) x (fun hm => hnotW (writesOf_dropG _ _ _ hm))]
      exact hhr.fixA x t hax hnw hnt
    · have hnotW : x ∉ writesOf body' := fun hwb => by
        by_cases hmut : cfg.mut_[1]!.contains x = true
        · exact hnw ((mem_dedup _ _).mpr (List.mem_filter.mpr ⟨hwb, hmut⟩))
        · exact hnt (List.mem_filter.mpr ⟨hwb, by simp [Bool.eq_false_iff.mpr hmut]⟩)
      rw [exec_frame Nb _ σb σb' (by rw [hNb]; rfl) x hnotW]
      exact hhr.fixB x t hbx' hnw hnt

theorem ksOf_one (cfg : Cfg) : ksOf cfg 1 = fun _ => false := by funext k; simp [ksOf]

theorem dropG_one (cfg : Cfg) (ys : List Inst) : FlowSem.dropG (ksOf cfg 1) ys = ys := by
  rw [ksOf_one]; exact FlowSem.dropG_none ys

theorem dropGI_dead {K : Nat → Bool} {c : Operand} {t e : List Inst} {k : Nat}
    (hg : FlowSem.guardOf t e = some k) (hk : K k = true) :
    FlowSem.dropGI K (.ite c t e) = FlowSem.deadGuard c := by
  unfold FlowSem.dropGI; rw [hg]; simp [hk]

theorem reach_err {xs : List Inst} {σ : FlowSem.State} (h : FlowSem.Reach xs σ .err) : False := by
  obtain ⟨_, _, hne⟩ := h; exact hne rfl

set_option maxHeartbeats 1200000 in
theorem walk_cf_step {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy} {w : Nat}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1) {n : Nat}
    (ihr : RNw cfg tm0 tm1 results w n) (ihb : RNb cfg tm0 tm1 results w n)
    (ihl : RNl cfg tm0 tm1 results w n) :
    RNw cfg tm0 tm1 results w (n + 1) := by
  intro E st st' xs ys a b res σ1 σ2 hbx hby htx hty hinv hfr hlv hab h o ho
  have ipw : IPw cfg tm0 tm1 results w n := (walk_cfip htm0 htm1 n).1
  have ipb : IPb cfg tm0 tm1 results w n := (walk_cfip htm0 htm1 n).2.1
  have ipl : IPl cfg tm0 tm1 results w n := (walk_cfip htm0 htm1 n).2.2.1
  -- going on with `walk` from a later point, with the runs from there
  have rgo : ∀ {E2 : Env} {st3 : St} {xs1 ys1 : List Inst} {a2 b2 : Side} {σa σb : FlowSem.State},
      Agrees E E2 st.store → Inv E2 st3.store → Fresh st3.store st3.next → TyLval tm0 tm1 E2 →
      Prefix st.store.nodes st3.store.nodes → After E2 tm0 tm1 st3.store w a2 b2 σa σb false →
      CfL xs1 → CfL ys1 → FlowSem.AllTy tm0 results xs1 → FlowSem.AllTy tm1 results ys1 →
      FlowSem.Reach (FlowSem.dropG (ksOf cfg 0) xs1) σa o →
      (∀ o', FlowSem.Reach ys1 σb o' → FlowSem.Reach ys σ2 o') →
      Ok (walk n xs1 ys1 a2 b2) cfg st3 res st' → RNres E tm0 tm1 w st st' res ys σ2 o := by
    intro E2 st3 xs1 ys1 a2 b2 σa σb hag inv3 fr3 lv3 p3 aft c1 c2 t1 t2 hra hout hw
    obtain ⟨o', hr', heq, hn, hb⟩ := ihr E2 c1 c2 t1 t2 inv3 fr3 lv3 aft hw o hra
    refine ⟨o', hout o' hr', heq, fun σ1'' he => ?_, fun l σ1'' he => ?_⟩
    · obtain ⟨σ2'', a', b', E', h1, h2, hag', hlv', aft'⟩ := hn σ1'' he
      exact ⟨σ2'', a', b', E', h1, h2, hag.trans (hag'.prefix p3), hlv', aft'⟩
    · obtain ⟨σ2'', E', k, q, h1, h2, hag', hlv', aft'⟩ := hb l σ1'' he
      exact ⟨σ2'', E', k, q, h1, h2, hag.trans (hag'.prefix p3), hlv', aft'⟩
  rw [walk.eq_def] at h
  simp only at h
  ok_step h as pa st1 h1
  obtain ⟨ia, xs', a1⟩ := pa
  obtain ⟨σ1', hre1, hs1, hra1, hwa1, hst1, hbx1, htx1, fra1, wra1⟩ :=
    advance_cf hbx htx hinv hab.pa hab.ra hab.ta h1
  have ip1 := advance_cfip hbx htx hinv (TySide.of_rel hab.ra hab.ta) h1
  have hx1 := (XK.advance _ _ _).run _ _ _ _ h1
  simp only at h
  ok_step h as g st1' hg
  obtain ⟨hst, hgs, hgn⟩ := removedGuard_spec hg
  rw [hst] at h
  cases g with
  | some kc =>
    -- a guard the linear engine removed: the run goes on only where it does not fire, and the
    -- output goes on from where it was
    obtain ⟨k, c⟩ := kc
    obtain ⟨rs, rfl, hlk⟩ := hgs k c rfl
    simp only at h
    obtain ⟨ca, st3, a2, st4, b2, st5, st6, h3, h4, h5, hs6, hn6, hx6, hw⟩ := ok_linstep h
    simp only [pushBack] at htx1 hbx1
    unfold FlowSem.AllTy at htx1
    obtain ⟨⟨vw, htc⟩, htx', -, -⟩ := htx1
    unfold CfL CfI at hbx1
    obtain ⟨-, hbx'⟩ := hbx1
    have hab1 : After E tm0 tm1 st1.store w a1 b σ1' σ2 false :=
      ⟨hs1.path, hab.pb.prefix hs1.pre, hs1.rel, hab.rb.prefix hs1.pre, hs1.ty, hab.tb,
        by rw [hra1]; exact hab.ga, hab.gb, by rw [hwa1]; exact hab.wa, hab.wb⟩
    obtain ⟨vc, hvc, mc⟩ := use_spec hs1.inv hab1.ra h3
    have hK : ksOf cfg 0 k = true := by simp [ksOf, hlk]
    have hg : FlowSem.guardOf [.trap rs k] [] = some k := by rw [← guardSite_ite c]; rfl
    have ho2 : FlowSem.Reach (FlowSem.deadGuard c :: FlowSem.dropG (ksOf cfg 0) xs') σ1' o := by
      have := (hre1 o).mp ho; simp only [pushBack, dropG_cons, dropGI_dead hg hK] at this; exact this
    obtain ⟨hv0, ho3⟩ := (FlowSem.reach_deadGuard hvc).mp ho2
    have hvb : vc ≤ 2 ^ 128 := by
      have := opTy_lt hab1.ta htc hvc
      have : vw.modulus ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by cases vw <;> decide)
      omega
    obtain ⟨hs4, hv4, hr4, hw4, hp4⟩ := assumeCond_spec mc.inv mc.lt h4
    subst st4
    obtain ⟨hs5, hv5, hr5, hw5, hp5⟩ := assumeCond_spec mc.inv mc.lt h5
    subst st5
    obtain ⟨sa1, -⟩ := hab1.sideOk
    obtain ⟨g3, -, -⟩ := use_ip hs1.inv sa1.1 htc h3
    have hs6' : st6.store = st3.store := hs6
    refine rgo (Agrees.refl _ _) (by rw [hs6']; exact mc.inv)
      (by rw [hs6', hn6]; exact g3.fresh (ip1.1.fresh hfr)) hlv (by rw [hs6']; exact hs1.pre.trans mc.pre)
      ?_ hbx' hby htx' hty ho3 (fun _ h => h) hw
    rw [hs6']
    exact ⟨hp4 (hab1.pa.prefix mc.pre) (by rw [mc.eqv, hv0]; decide) (by rw [mc.eqv]; exact hvb),
      hp5 (hab1.pb.prefix mc.pre) (by rw [mc.eqv, hv0]; decide) (by rw [mc.eqv]; exact hvb),
      (hab1.ra.prefix mc.pre).of_vals hv4, (hab1.rb.prefix mc.pre).of_vals hv5, hab1.ta, hab1.tb,
      by rw [hr4]; exact hab1.ga, by rw [hr5]; exact hab1.gb, by rw [hw4]; exact hab1.wa,
      by rw [hw5]; exact hab1.wb⟩
  | none =>
  have hng := hgn rfl
  simp only at h
  ok_step h as pb st2 h2
  obtain ⟨ib, ys', b1⟩ := pb
  obtain ⟨σ2', hre2, hs2, hrb1, hwb1, hst2, hby1, hty1, frb1, wrb1⟩ :=
    advance_cf hby hty hs1.inv (hab.pb.prefix hs1.pre) (hab.rb.prefix hs1.pre) hab.tb h2
  have ip2 := advance_cfip hby hty ip1.1.inv ((TySide.of_rel hab.rb hab.tb).prefix ip1.1.pre) h2
  have hx2 := (XK.advance _ _ _).run _ _ _ _ h2
  simp only at h
  simp only [dropG_one] at hre2
  have hfr2 : Fresh st2.store st2.next := (ip1.1.trans ip2.1).fresh hfr
  have hx12 : st2.exits = st.exits := by rw [hx2, hx1]
  have hab2 : After E tm0 tm1 st2.store w a1 b1 σ1' σ2' false :=
    ⟨hs1.path.prefix hs2.pre, hs2.path, hs1.rel.prefix hs2.pre, hs2.rel, hs1.ty, hs2.ty,
      by rw [hra1]; exact hab.ga, by rw [hrb1]; exact hab.gb, by rw [hwa1]; exact hab.wa,
      by rw [hwb1]; exact hab.wb⟩
  have hinv2 : Inv E st2.store := hs2.inv
  have p02 : Prefix st.store.nodes st2.store.nodes := hs1.pre.trans hs2.pre
  have ho1 := (hre1 o).mp ho
  have out2 : ∀ o', FlowSem.Reach (pushBack ib ys') σ2' o' → FlowSem.Reach ys σ2 o' := fun o' h => (hre2 o').mpr h
  obtain ⟨sa2, sb2⟩ := hab2.sideOk
  -- the runs end here (a return or a trap on both sides)
  have rend : ∀ o', FlowSem.Reach ys σ2 o' → OutEq o o' → (∀ σ, o ≠ .next σ) → (∀ l σ, o ≠ .br l σ) →
      RNres E tm0 tm1 w st st' res ys σ2 o :=
    fun o' hr heq hn hb => ⟨o', hr, heq, fun σ he => absurd he (hn σ), fun l σ he => absurd he (hb l σ)⟩
  -- the runs branch out to `l`, through an exit recorded at `st3` that the rest of the walk keeps
  have rexit : ∀ {E2 : Env} {st3 : St} {l : String} {k : Nat} {q : Side × Side} {σa σb : FlowSem.State},
      Agrees E E2 st.store → TyLval tm0 tm1 E2 → (ex st3 l)[k]? = some q →
      After E2 tm0 tm1 st3.store w q.1 q.2 σa σb false →
      Prefix st3.store.nodes st'.store.nodes → (∃ new, ex st' l = ex st3 l ++ new) →
      o = .br l σa → FlowSem.Reach ys σ2 (.br l σb) → RNres E tm0 tm1 w st st' res ys σ2 o := by
    intro E2 st3 l k q σa σb hag lv2 hk aft p3 hnew ho' hr
    subst ho'
    obtain ⟨new, hnew⟩ := hnew
    refine ⟨.br l σb, hr, rfl, fun _ h => (by cases h), fun l' σ' he => ?_⟩
    cases he
    have hlt : k < (ex st3 l).size := by
      rcases Nat.lt_or_ge k (ex st3 l).size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hk; cases hk
    refine ⟨σb, E2, k, q, rfl, ?_, hag, lv2, aft.prefix p3⟩
    rw [hnew, Array.getElem?_append_left hlt, hk]
  -- the throws of the dispatch: no successful run
  have thrown : ∀ {α β : Type} {x : M α} {e : α → String} {k : Unit → M β} {s0 b' st''},
      ¬ Ok (x >>= fun d => throw (e d) >>= k) cfg s0 b' st'' := by
    intro α β x e k s0 b' st'' hh
    ok_step hh as d st3 h3
    exact not_ok_throw_bind hh
  have thrown2 : ∀ {α γ β : Type} {x : M α} {y : M γ} {e : α → γ → String} {k : Unit → M β}
      {s0 b' st''}, ¬ Ok (x >>= fun d1 => y >>= fun d2 => throw (e d1 d2) >>= k) cfg s0 b' st'' := by
    intro α γ β x y e k s0 b' st'' hh
    ok_step hh as d st3 h3
    ok_step hh as d' st4 h4
    exact not_ok_throw_bind hh
  -- an `assume` of the output only: decided true on its side, so its run goes past it
  have roassume : ∀ (c : Operand) (org : String), ib = some (.assume c org) →
      Ok (do
        let cb ← use 1 b1 c
        let d ← decideCond b1 cb
        if (d == some true) = true then walk n (pushBack ia xs') ys' a1 b1
          else do
            throw "an assume of the output is not justified"
            walk n (pushBack ia xs') ys' a1 b1) cfg st2 res st' →
      RNres E tm0 tm1 w st st' res ys σ2 o := by
    intro c org hib h
    obtain ⟨cb, st3, h3, hd, hw⟩ := ok_oassume h
    have hty1' := hty1
    rw [hib] at hty1'
    simp only [pushBack] at hty1'
    unfold FlowSem.AllTy at hty1'
    obtain ⟨⟨vw, htc⟩, htys, -⟩ := hty1'
    have hby1' := hby1
    rw [hib] at hby1'
    simp only [pushBack] at hby1'
    unfold CfL at hby1'
    obtain ⟨vc, hvc, mc⟩ := use_spec hinv2 hab2.rb h3
    obtain ⟨-, hdc⟩ := decideCond_spec mc.inv (hab2.pb.prefix mc.pre) mc.lt hd
    have hv : vc ≠ 0 := by have := hdc true rfl; rw [mc.eqv] at this; simpa using this
    obtain ⟨g3, -, -⟩ := use_ip hinv2 sb2.1 htc h3
    refine rgo (Agrees.refl _ _) mc.inv (g3.fresh hfr2) hlv (p02.trans mc.pre) (hab2.prefix mc.pre)
      hbx1 hby1'.2 htx1 htys ho1 (fun o' hr => out2 o' ?_) hw
    rw [hib]; simp only [pushBack]; exact (FlowSem.reach_assume hvc).mpr ⟨hv, hr⟩
  cases ia with
  | none =>
    simp only [StopC] at hst1; subst hst1
    cases ib with
    | none =>
      simp only [StopC] at hst2; subst hst2
      simp only at h
      rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
      have e1 := reach_nil ho1
      subst e1
      refine ⟨.next σ2', out2 _ (reach_nil' _), trivial, fun σ1'' he => ?_, fun _ _ h => (by cases h)⟩
      cases he
      exact ⟨σ2', a1, b1, E, rfl, rfl, Agrees.refl _ _, hlv, hab2⟩
    | some j =>
      rcases hst2 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl⟩ | ⟨l, bb, rfl⟩ | ⟨l, bb, rfl⟩ |
        ⟨l, rfl⟩ | ⟨c, l, rfl⟩ | ⟨c, org, rfl⟩
      iterate 7 (· simp only at h; exact absurd h thrown)
      · simp only at h; exact roassume c org rfl h
  | some i =>
    rcases hst1 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl⟩ | ⟨l, bb, rfl⟩ | ⟨l, bb, rfl⟩ |
      ⟨l, rfl⟩ | ⟨c, l, rfl⟩ | ⟨c, org, rfl⟩
    · -- a return
      cases ib with
      | none => simp only at h; exact absurd h thrown
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        · simp only at h
          have ho2 : FlowSem.Reach (Inst.ret vs :: FlowSem.dropG (ksOf cfg 0) xs') σ1' o := ho1
          obtain ⟨vals, hv, rfl⟩ := reach_ret.mp ho2
          ok_step h as ta st3 h3
          obtain ⟨vals1, hv1, i3, p3, e3, l3⟩ := mapM_use_spec (side := 0) vs hinv2 hab2.ra h3
          rw [hv] at hv1; cases hv1
          ok_step h as u st4 h4
          rw [RO.noEscape a1 ta "a return" cfg st3 u st4 h4] at h
          ok_step h as u st5 h5
          rw [RO.noEscape b1 ta "a return" cfg st3 u st5 h5] at h
          ok_step h as tb st6 h6
          obtain ⟨vals2, hv2, i6, p6, e6, l6⟩ := mapM_use_spec (side := 1) vs' i3 (hab2.rb.prefix p3) h6
          ok_step h as u st7 h7
          unfold eqTerms at h7
          split at h7
          · next heq =>
            have heq : ta = tb := by simpa using heq
            subst heq
            have hvv : vals = vals2 := by
              rw [← e6, ← e3]
              exact List.map_congr_left (fun t ht => (val_prefix E p6 t (l3 t ht)).symm)
            subst hvv
            exact rend (.ret vals σ2') (out2 _ (reach_ret.mpr ⟨vals, hv2, rfl⟩)) rfl
              (fun _ h => by cases h) (fun _ _ h => by cases h)
          · exact absurd h7 not_ok_throw
        iterate 6 (· simp only at h; exact absurd h thrown2)
        · simp only at h; exact roassume c' org' rfl h
    · -- a trap
      cases ib with
      | none => simp only at h; exact absurd h thrown
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        · simp only at h; exact absurd h thrown2
        · simp only at h
          have ho2 : FlowSem.Reach (Inst.trap r k :: FlowSem.dropG (ksOf cfg 0) xs') σ1' o := ho1
          have e1 := reach_trap.mp ho2; subst e1
          split at h
          · next hr =>
            have hr : r = r' := trapReason_eq_of_beq hr
            subst hr
            exact rend (.trap r σ2') (out2 _ (reach_trap.mpr rfl)) rfl (fun _ h => by cases h)
              (fun _ _ h => by cases h)
          · exact absurd h not_ok_throw_bind
        iterate 5 (· simp only at h; exact absurd h thrown2)
        · simp only at h; exact roassume c' org' rfl h
    · -- a branch: both sides branch
      simp only [pushBack] at htx1 hbx1
      have htx0 := htx1
      unfold FlowSem.AllTy at htx1
      obtain ⟨⟨vw, htc⟩, htx', htt, hte⟩ := htx1
      have hbx0 := hbx1
      unfold CfL CfI at hbx1
      obtain ⟨⟨hbt, hbe⟩, hbx'⟩ := hbx1
      cases ib with
      | none => simp only at h; exact absurd h thrown
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        iterate 2 (· simp only at h; exact absurd h thrown2)
        · -- both branch on one condition: the arm the run takes, the other without a run, the join
          simp only at h
          simp only [pushBack] at hty1 hby1
          unfold FlowSem.AllTy at hty1
          obtain ⟨⟨vw', htc'⟩, hty', htt', hte'⟩ := hty1
          unfold CfL CfI at hby1
          obtain ⟨⟨hbt', hbe'⟩, hby'⟩ := hby1
          have hng' : ∀ k, FlowSem.guardOf t e = some k → ksOf cfg 0 k = false := fun k hk => by
            have := hng _ k rfl (by rw [guardSite_ite]; exact hk); simp [ksOf, this]
          have ho2 : FlowSem.Reach (Inst.ite c (FlowSem.dropG (ksOf cfg 0) t) (FlowSem.dropG (ksOf cfg 0) e) ::
              FlowSem.dropG (ksOf cfg 0) xs') σ1' o := by
            have := ho1; simp only [pushBack, dropG_cons, dropGI_keep hng'] at this; exact this
          ok_step h as ca st3 h3
          obtain ⟨vc, hvc, mc⟩ := use_spec hinv2 hab2.ra h3
          obtain ⟨g3, -, -⟩ := use_ip hinv2 sa2.1 htc h3
          ok_step h as cb st4 h4
          obtain ⟨vc', hvc', mcb⟩ := use_spec mc.inv (hab2.rb.prefix mc.pre) h4
          obtain ⟨g4, -, -⟩ := use_ip g3.inv (sb2.1.prefix g3.pre) htc' h4
          have x4 : st4.exits = st2.exits := by
            rw [(XK.use _ _ _).run _ _ _ _ h4, (XK.use _ _ _).run _ _ _ _ h3]
          have p24 : Prefix st2.store.nodes st4.store.nodes := mc.pre.trans mcb.pre
          have l3 : ca < st4.store.nodes.size := Nat.lt_of_lt_of_le mc.lt mcb.pre.1
          have vca : val E st4.store.nodes ca = vc := mc.prefix_val mcb.pre
          have hvb : vc ≤ 2 ^ 128 := by
            have := opTy_lt hab2.ta htc hvc
            have : vw.modulus ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by cases vw <;> decide)
            omega
          have hfr4 := (g3.trans g4).fresh hfr2
          have inv4 : Inv E st4.store := mcb.inv
          split at h
          · next hcc =>
            have hceq : ca = cb := by simpa using hcc
            have hvv : vc' = vc := by rw [← mcb.eqv, ← hceq, vca]
            ok_step h as aT st5 h5
            obtain ⟨hs5, hv5, hr5, hw5, hp5⟩ := assumeCond_spec inv4 l3 h5
            subst st5
            ok_step h as bT st6 h6
            obtain ⟨hs6, hv6, hr6, hw6, hp6⟩ := assumeCond_spec inv4 l3 h6
            subst st6
            ok_step h as pt st7 h7
            ok_step h as aE st8 h8
            ok_step h as bE st9 h9
            ok_step h as pe st10 h10
            ok_step h as jr st13 h13
            rw [joinPathsLazy2_eq] at h13
            have x13 := (XK.joinPathsLazy _ _ _ _).run _ _ _ _ h13
            -- the sides at the arms, under any environment agreeing on the branch's graph
            have saT : ∀ E1 : Env, Agrees E E1 st4.store → SideOk E1 tm0 st4.store w aT ∧ SideOk E1 tm1 st4.store w bT :=
              fun E1 hag => ⟨⟨((sa2.prefix p24).1.congr hag).of_vals hv5, by rw [hr5]; exact sa2.2.1, by rw [hw5]; exact sa2.2.2⟩,
                ⟨((sb2.prefix p24).1.congr hag).of_vals hv6, by rw [hr6]; exact sb2.2.1, by rw [hw6]; exact sb2.2.2⟩⟩
            -- the arms and the join without a run, under `E1`
            have arms : ∀ E1 : Env, Agrees E E1 st4.store → TyLval tm0 tm1 E1 →
                ∃ r7 : IPres E1 tm0 tm1 w t t' aT bT st4 st7 pt, ∃ r10 : IPres E1 tm0 tm1 w e e' aE bE st7 st10 pe,
                  (∀ q ∈ [pt, pe].filterMap id, (SideOk E1 tm0 st10.store w q.1 ∧ SideOk E1 tm1 st10.store w q.2) ∧
                    (∀ x, x ∉ writesOf (t ++ e) → q.1.vals[x]? = a1.vals[x]?) ∧
                    (∀ x, x ∉ writesOf (t' ++ e') → q.2.vals[x]? = b1.vals[x]?)) ∧
                  (val E1 st7.store.nodes ca = vc) ∧ True := by
              intro E1 hag lv1
              have r7 := ipw E1 hbt hbt' htt htt' (inv4.congr hag) hfr4 lv1 (saT E1 hag).1 (saT E1 hag).2 h7
              have l7 : ca < st7.store.nodes.size := Nat.lt_of_lt_of_le l3 r7.grown.pre.1
              obtain ⟨hs8, hv8, hr8, hw8, -⟩ := assumeCond_spec r7.grown.inv l7 h8
              subst st8
              obtain ⟨hs9, hv9, hr9, hw9, -⟩ := assumeCond_spec r7.grown.inv l7 h9
              subst st9
              have p47 := r7.grown.pre
              have r10 := ipw E1 hbe hbe' hte hte' r7.grown.inv r7.fresh lv1
                ⟨(((sa2.prefix p24).1.congr hag).prefix p47).of_vals hv8, by rw [hr8]; exact sa2.2.1, by rw [hw8]; exact sa2.2.2⟩
                ⟨(((sb2.prefix p24).1.congr hag).prefix p47).of_vals hv9, by rw [hr9]; exact sb2.2.1, by rw [hw9]; exact sb2.2.2⟩ h10
              refine ⟨r7, r10, fun q hq => ?_, by rw [val_prefix E1 p47 ca l3, hag ca, vca], trivial⟩
              simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hq
              obtain ⟨q', hq', hqq⟩ := hq
              rcases hq' with rfl | rfl
              · obtain ⟨sa, sb, fa, fb⟩ := r7.fall q.1 q.2 hqq
                refine ⟨⟨sa.prefix r10.grown.pre, sb.prefix r10.grown.pre⟩, fun x hx => ?_, fun x hx => ?_⟩
                · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.1, hv5]
                · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.1, hv6]
              · obtain ⟨sa, sb, fa, fb⟩ := r10.fall q.1 q.2 hqq
                refine ⟨⟨sa, sb⟩, fun x hx => ?_, fun x hx => ?_⟩
                · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.2, hv8]
                · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.2, hv9]
            -- after the arms: the join and the rest keep the exits recorded until `st10`
            have restx : ∀ E1 : Env, Agrees E E1 st4.store → TyLval tm0 tm1 E1 →
                Prefix st10.store.nodes st'.store.nodes ∧ ∀ l, ∃ new, ex st' l = ex st10 l ++ new := by
              intro E1 hag lv1
              obtain ⟨r7, r10, hp, -, -⟩ := arms E1 hag lv1
              obtain ⟨g13, hfr13, hjr⟩ := joinPathsLazy_ip htm0 htm1 r10.grown.inv r10.fresh
                (fun q hq => (hp q hq).1)
                (fun x hx q hq q' hq' => by rw [(hp q hq).2.1 x hx, (hp q' hq').2.1 x hx])
                (fun x hx q hq q' hq' => by rw [(hp q hq).2.2 x hx, (hp q' hq').2.2 x hx]) h13
              rcases jr with _ | ⟨a2, b2⟩
              · simp only at h
                rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
                exact ⟨g13.pre, fun l => ⟨#[], by rw [ex_of_exits x13]; simp⟩⟩
              · simp only at h
                obtain ⟨sa', sb', -, -⟩ := hjr a2 b2 rfl
                have r14 := ipw E1 hbx' hby' htx' hty' g13.inv hfr13 lv1 sa' sb' h
                refine ⟨g13.pre.trans r14.grown.pre, fun l => ?_⟩
                obtain ⟨nw, e, -⟩ := r14.exits l
                exact ⟨nw, by rw [e, ex_of_exits x13]⟩
            -- the join on the path the run took, then the rest
            have joined : ∀ (E1 : Env) (k : Nat) (aL bL : Side) (σa σb : FlowSem.State), Agrees E E1 st4.store →
                TyLval tm0 tm1 E1 →
                ([pt, pe].filterMap id)[k]? = some (aL, bL) →
                After E1 tm0 tm1 st10.store w aL bL σa σb false →
                FlowSem.Reach (FlowSem.dropG (ksOf cfg 0) xs') σa o →
                (∀ o', FlowSem.Reach ys' σb o' → FlowSem.Reach ys σ2 o') →
                RNres E tm0 tm1 w st st' res ys σ2 o := by
              intro E1 k aL bL σa σb hag lv1 hk aft hrest hout
              obtain ⟨r7, r10, hp, -, -⟩ := arms E1 hag lv1
              obtain ⟨a2, b2, rfl⟩ := joinPathsLazy_some (by intro he; rw [he] at hk; simp at hk) h13
              have p4_10 : Prefix st4.store.nodes st10.store.nodes := r7.grown.pre.trans r10.grown.pre
              obtain ⟨E2, hag2, inv13, hfr13, aft2, hlval⟩ := joinPathsLazy_live (k := k) htm0 htm1 r10.grown.inv r10.fresh
                hk (fun q hq => (hp q hq).1)
                (fun x hx q hq q' hq' => by rw [(hp q hq).2.1 x hx, (hp q' hq').2.1 x hx])
                (fun x hx q hq q' hq' => by rw [(hp q hq).2.2 x hx, (hp q' hq').2.2 x hx])
                aft.ra aft.rb aft.ta aft.tb aft.pa aft.pb
                (((hab2.pa.prefix p24).congr hag).prefix p4_10) (((hab2.pb.prefix p24).congr hag).prefix p4_10) h13
              simp only at h
              have p0_10 : Prefix st.store.nodes st10.store.nodes := (p02.trans p24).trans p4_10
              exact rgo ((hag.prefix (p02.trans p24)).trans (hag2.prefix p0_10)) inv13 hfr13 (lv1.of_lval hlval)
                (p0_10.trans (joinPathsLazy_ip htm0 htm1 r10.grown.inv r10.fresh (fun q hq => (hp q hq).1)
                  (fun x hx q hq q' hq' => by rw [(hp q hq).2.1 x hx, (hp q' hq').2.1 x hx])
                  (fun x hx q hq q' hq' => by rw [(hp q hq).2.2 x hx, (hp q' hq').2.2 x hx]) h13).1.pre)
                aft2 hbx' hby' htx' hty' hrest hout h
            obtain ⟨r, hr, hcase⟩ := reach_ite_split hvc ho2
            by_cases hv0 : vc ≠ 0
            · -- the then arm runs; the else arm does not
              simp only [hv0, ne_eq, not_false_eq_true, ↓reduceIte] at hr
              have aftT : After E tm0 tm1 st4.store w aT bT σ1' σ2' false :=
                ⟨hp5 (hab2.pa.prefix p24) (by rw [vca]; simpa using hv0) (by rw [vca]; exact hvb),
                 hp6 (hab2.pb.prefix p24) (by rw [vca]; simpa using hv0) (by rw [vca]; exact hvb),
                 (hab2.ra.prefix p24).of_vals hv5, (hab2.rb.prefix p24).of_vals hv6, hab2.ta, hab2.tb,
                 by rw [hr5]; exact hab2.ga, by rw [hr6]; exact hab2.gb, by rw [hw5]; exact hab2.wa,
                 by rw [hw6]; exact hab2.wb⟩
              obtain ⟨r', hr', heq, hn, hb⟩ := ihr E hbt hbt' htt htt' inv4 hfr4 hlv aftT h7 r hr
              have hout : ∀ o', (∃ σ', r' = .next σ' ∧ FlowSem.Reach ys' σ' o') ∨ (FlowSem.Stops r' ∧ r' = o') →
                  FlowSem.Reach ys σ2 o' := fun o' hc =>
                out2 o' (reach_ite_join hvc' r' (by rw [hvv]; simpa [hv0] using hr') hc)
              rcases hcase with ⟨σ'', rfl, hrest⟩ | ⟨hstop, rfl⟩
              · obtain ⟨σ2'', aT', bT', E1, rfl, rfl, hag1, lv1, aft1⟩ := hn σ'' rfl
                obtain ⟨r7, r10, -, -, -⟩ := arms E1 hag1 lv1
                exact joined E1 0 aT' bT' σ'' σ2'' hag1 lv1 (by simp) (aft1.prefix r10.grown.pre) hrest
                  (fun o' hro => hout o' (Or.inl ⟨σ2'', rfl, hro⟩))
              · cases r with
                | br l2 σ'' =>
                  obtain ⟨σ2'', E1, k, q, rfl, hk, hag1, lv1, aft1⟩ := hb l2 σ'' rfl
                  obtain ⟨r7, r10, -, -, -⟩ := arms E1 hag1 lv1
                  obtain ⟨p10, hx10⟩ := restx E1 hag1 lv1
                  obtain ⟨n10, e10, -⟩ := r10.exits l2
                  obtain ⟨n', e'⟩ := hx10 l2
                  exact rexit (hag1.prefix (p02.trans p24)) lv1 hk aft1 (r10.grown.pre.trans p10)
                    ⟨n10 ++ n', by rw [e', e10, Array.append_assoc]⟩ rfl
                    (hout _ (Or.inr ⟨trivial, rfl⟩))
                | ret vs σ'' =>
                  exact rend r' (hout r' (Or.inr ⟨by cases r' <;> simp_all [OutEq, FlowSem.Stops], rfl⟩)) heq
                    (fun _ h => by cases h) (fun _ _ h => by cases h)
                | trap rr σ'' =>
                  exact rend r' (hout r' (Or.inr ⟨by cases r' <;> simp_all [OutEq, FlowSem.Stops], rfl⟩)) heq
                    (fun _ h => by cases h) (fun _ _ h => by cases h)
                | next σ'' => exact absurd hstop id
                | err => exact absurd hstop id
            · -- the else arm runs; the then arm does not
              have hv0' : vc = 0 := by simpa using hv0
              simp only [hv0, ↓reduceIte] at hr
              have r7 := ipw E hbt hbt' htt htt' inv4 hfr4 hlv (saT E (Agrees.refl _ _)).1 (saT E (Agrees.refl _ _)).2 h7
              have l7 : ca < st7.store.nodes.size := Nat.lt_of_lt_of_le l3 r7.grown.pre.1
              have vca7 : val E st7.store.nodes ca = vc := by rw [val_prefix E r7.grown.pre ca l3, vca]
              obtain ⟨hs8, hv8, hr8, hw8, hp8⟩ := assumeCond_spec r7.grown.inv l7 h8
              subst st8
              obtain ⟨hs9, hv9, hr9, hw9, hp9⟩ := assumeCond_spec r7.grown.inv l7 h9
              subst st9
              have p27 : Prefix st2.store.nodes st7.store.nodes := p24.trans r7.grown.pre
              have aftE : After E tm0 tm1 st7.store w aE bE σ1' σ2' false :=
                ⟨hp8 (hab2.pa.prefix p27) (by rw [vca7, hv0']; decide) (by rw [vca7]; exact hvb),
                 hp9 (hab2.pb.prefix p27) (by rw [vca7, hv0']; decide) (by rw [vca7]; exact hvb),
                 (hab2.ra.prefix p27).of_vals hv8, (hab2.rb.prefix p27).of_vals hv9, hab2.ta, hab2.tb,
                 by rw [hr8]; exact hab2.ga, by rw [hr9]; exact hab2.gb, by rw [hw8]; exact hab2.wa,
                 by rw [hw9]; exact hab2.wb⟩
              obtain ⟨r', hr', heq, hn, hb⟩ := ihr E hbe hbe' hte hte' r7.grown.inv r7.fresh hlv aftE h10 r hr
              have hout : ∀ o', (∃ σ', r' = .next σ' ∧ FlowSem.Reach ys' σ' o') ∨ (FlowSem.Stops r' ∧ r' = o') →
                  FlowSem.Reach ys σ2 o' := fun o' hc =>
                out2 o' (reach_ite_join hvc' r' (by rw [hvv]; simpa [hv0'] using hr') hc)
              rcases hcase with ⟨σ'', rfl, hrest⟩ | ⟨hstop, rfl⟩
              · obtain ⟨σ2'', aE', bE', E1, rfl, rfl, hag1, lv1, aft1⟩ := hn σ'' rfl
                have hag1' : Agrees E E1 st4.store := hag1.prefix r7.grown.pre
                obtain ⟨k, hk⟩ : ∃ k, ([pt, some (aE', bE')].filterMap id)[k]? = some (aE', bE') := by
                  cases pt with
                  | none => exact ⟨0, rfl⟩
                  | some p => exact ⟨1, rfl⟩
                exact joined E1 k aE' bE' σ'' σ2'' hag1' lv1 hk aft1 hrest
                  (fun o' hro => hout o' (Or.inl ⟨σ2'', rfl, hro⟩))
              · cases r with
                | br l2 σ'' =>
                  obtain ⟨σ2'', E1, k, q, rfl, hk, hag1, lv1, aft1⟩ := hb l2 σ'' rfl
                  have hag1' : Agrees E E1 st4.store := hag1.prefix r7.grown.pre
                  obtain ⟨p10, hx10⟩ := restx E1 hag1' lv1
                  obtain ⟨n', e'⟩ := hx10 l2
                  exact rexit (hag1'.prefix (p02.trans p24)) lv1 hk aft1 p10 ⟨n', e'⟩ rfl
                    (hout _ (Or.inr ⟨trivial, rfl⟩))
                | ret vs σ'' =>
                  exact rend r' (hout r' (Or.inr ⟨by cases r' <;> simp_all [OutEq, FlowSem.Stops], rfl⟩)) heq
                    (fun _ h => by cases h) (fun _ _ h => by cases h)
                | trap rr σ'' =>
                  exact rend r' (hout r' (Or.inr ⟨by cases r' <;> simp_all [OutEq, FlowSem.Stops], rfl⟩)) heq
                    (fun _ h => by cases h) (fun _ _ h => by cases h)
                | next σ'' => exact absurd hstop id
                | err => exact absurd hstop id
          · exact absurd h thrown2
        iterate 4 (· simp only at h; exact absurd h thrown2)
        · simp only at h; exact roassume c' org' rfl h
    · -- a block: both sides, or ghost code of the input
      simp only [pushBack] at htx1 hbx1
      unfold FlowSem.AllTy at htx1
      obtain ⟨-, htx', htb⟩ := htx1
      unfold CfL CfI at hbx1
      obtain ⟨hbb, hbx'⟩ := hbx1
      have ho2 : FlowSem.Reach (Inst.block l (FlowSem.dropG (ksOf cfg 0) bb) :: FlowSem.dropG (ksOf cfg 0) xs') σ1' o := ho1
      obtain ⟨r, hr, hcase⟩ := FlowSem.reach_block.mp ho2
      -- ghost code: its run falls through to the rest, changing only what it writes
      have ghost : ghostPure [l] bb = true →
          Ok (walk n xs' (pushBack ib ys') (eraseVals (writesOf bb) a1) b1) cfg st2 res st' →
          RNres E tm0 tm1 w st st' res ys σ2 o := by
        intro hgp hw
        rw [dropG_ghost _ [l] bb hgp] at hr
        obtain ⟨N, hN, hne⟩ := hr
        obtain ⟨σb, hσb, hfb, htyb⟩ := ghost_exec N [l] bb σ1' r hgp htb hab2.ta hN hne
        have hcont : FlowSem.Reach (FlowSem.dropG (ksOf cfg 0) xs') σb o := by
          rcases hcase with ⟨σ'', hσ'', hrest⟩ | ⟨hs, hnb, _⟩
          · rcases hσb with rfl | ⟨l'', hl'', rfl⟩ <;> rcases hσ'' with h' | h' <;> cases h' <;> exact hrest
          · rcases hσb with rfl | ⟨l'', hl'', rfl⟩
            · exact absurd hs id
            · simp only [List.mem_singleton] at hl''; subst hl''; exact absurd rfl (hnb σb)
        obtain ⟨hr0, hw0, hrg0, htr0, hrl0⟩ := eraseVals_fields (writesOf bb) a1
        refine rgo (Agrees.refl _ _) hinv2 hfr2 hlv p02 ?_ hbx' hby1 htx' hty1 hcont out2 hw
        refine ⟨hab2.pa.of_fields hrg0 htr0 hrl0, hab2.pb, ⟨fun x t hx => ?_, fun h => by cases h⟩, hab2.rb,
          htyb, hab2.tb, by rw [hr0]; exact hab2.ga, hab2.gb, by rw [hw0]; exact hab2.wa, hab2.wb⟩
        rw [eraseVals_get] at hx
        split at hx
        · cases hx
        · next hxw =>
          obtain ⟨h1, h2⟩ := hab2.ra.vals x t hx
          exact ⟨h1, by rw [hfb x hxw]; exact h2⟩
      have ghost' : Ok (if isGhost l = true then
          if ghostPure [l] bb = true then walk n xs' (pushBack ib ys') (eraseVals (writesOf bb) a1) b1
          else do
            throw (toString "ghost block " ++ toString l ++ toString " may be observed")
            walk n xs' (pushBack ib ys') (eraseVals (writesOf bb) a1) b1
        else do
          throw (toString "block " ++ toString l ++ toString ": the sides differ")
          if ghostPure [l] bb = true then walk n xs' (pushBack ib ys') (eraseVals (writesOf bb) a1) b1
          else do
            throw (toString "ghost block " ++ toString l ++ toString " may be observed")
            walk n xs' (pushBack ib ys') (eraseVals (writesOf bb) a1) b1) cfg st2 res st' →
          RNres E tm0 tm1 w st st' res ys σ2 o := by
        intro hw
        split at hw
        · split at hw
          · next hgp => exact ghost hgp hw
          · exact absurd hw not_ok_throw_bind
        · exact absurd hw not_ok_throw_bind
      cases ib with
      | none => simp only at h; exact ghost' h
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        iterate 3 (· simp only at h; exact ghost' h)
        · simp only at h
          split at h
          · -- both sides: the block, then on from its join
            next hll =>
            have hl : l = l' := by simpa using hll
            subst hl
            simp only [pushBack] at hty1 hby1
            unfold FlowSem.AllTy at hty1
            obtain ⟨-, hty', htb'⟩ := hty1
            unfold CfL CfI at hby1
            obtain ⟨hbb', hby'⟩ := hby1
            ok_step h as rb st3 h3
            obtain ⟨r', hr', heq, hc1, hc2⟩ := ihb E hbb hbb' htb htb' hinv2 hfr2 hlv hab2 h3 r hr
            -- the block's run-free facts under an environment that agrees on its start
            have under : ∀ E1 : Env, Agrees E E1 st2.store → TyLval tm0 tm1 E1 → IPres E1 tm0 tm1 w bb bb' a1 b1 st2 st3 rb := by
              intro E1 hag lv1
              obtain ⟨sa, sb⟩ := (hab2.congr hag).sideOk
              exact ipb E1 hbb hbb' htb htb' (hinv2.congr hag) hfr2 lv1 sa sb h3
            rcases hcase with ⟨σ'', hσ'', hrest⟩ | ⟨hs, hnb, rfl⟩
            · obtain ⟨σ2'', a', b', E', hr'', rfl, hag', lv', aft'⟩ := hc1 σ'' hσ''
              simp only at h
              have u3 := under E' hag' lv'
              exact rgo (hag'.prefix p02) u3.grown.inv u3.fresh lv' (p02.trans u3.grown.pre) aft' hbx' hby' htx' hty'
                hrest (fun o' hro => out2 o' (FlowSem.reach_block.mpr ⟨r', hr', Or.inl ⟨σ2'', hr'', hro⟩⟩)) h
            · cases r with
              | br l2 σ'' =>
                have hl2 : l2 ≠ l := fun he => hnb σ'' (by rw [he])
                obtain ⟨σ2'', E', k, q, rfl, hk, hag', lv', aft'⟩ := hc2 l2 σ'' hl2 rfl
                have hout : FlowSem.Reach ys σ2 (.br l2 σ2'') := out2 _ (FlowSem.reach_block.mpr
                  ⟨_, hr', Or.inr ⟨trivial, fun σ he => hl2 (by cases he; rfl), rfl⟩⟩)
                have u3 := under E' hag' lv'
                rcases rb with _ | ⟨a', b'⟩
                · simp only at h
                  rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
                  exact rexit (hag'.prefix p02) lv' hk aft' (Prefix.refl _) ⟨#[], by simp⟩ rfl hout
                · simp only at h
                  obtain ⟨sa', sb', -, -⟩ := u3.fall a' b' rfl
                  have r4 := ipw E' hbx' hby' htx' hty' u3.grown.inv u3.fresh lv' sa' sb' h
                  exact rexit (hag'.prefix p02) lv' hk aft' r4.grown.pre
                    (by obtain ⟨nw, e, -⟩ := r4.exits l2; exact ⟨nw, e⟩) rfl hout
              | ret vs σ'' =>
                exact rend r' (out2 r' (FlowSem.reach_block.mpr ⟨r', hr', Or.inr ⟨by cases r' <;> simp_all [OutEq, FlowSem.Stops],
                  fun σ he => by subst he; simp [OutEq] at heq, rfl⟩⟩)) heq (fun _ h => by cases h) (fun _ _ h => by cases h)
              | trap rr σ'' =>
                exact rend r' (out2 r' (FlowSem.reach_block.mpr ⟨r', hr', Or.inr ⟨by cases r' <;> simp_all [OutEq, FlowSem.Stops],
                  fun σ he => by subst he; simp [OutEq] at heq, rfl⟩⟩)) heq (fun _ h => by cases h) (fun _ _ h => by cases h)
              | next σ'' => exact absurd hs id
              | err => exact absurd hs id
          · exact ghost' h
        iterate 3 (· simp only at h; exact ghost' h)
        · simp only at h; exact roassume c' org' rfl h
    · -- a loop: both sides run their iterations
      simp only [pushBack] at htx1 hbx1
      unfold FlowSem.AllTy at htx1
      obtain ⟨-, htx', htb⟩ := htx1
      unfold CfL CfI at hbx1
      obtain ⟨hbb, hbx'⟩ := hbx1
      have ho2 : FlowSem.Reach (Inst.loop l (FlowSem.dropG (ksOf cfg 0) bb) :: FlowSem.dropG (ksOf cfg 0) xs') σ1' o := ho1
      obtain ⟨r, hr, hcase⟩ := FlowSem.reach_loop.mp ho2
      cases ib with
      | none => simp only at h; exact absurd h thrown
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        iterate 4 (· simp only at h; exact absurd h thrown2)
        · simp only at h
          split at h
          · next hll =>
            have hl : l = l' := by simpa using hll
            subst hl
            simp only [pushBack] at hty1 hby1
            unfold FlowSem.AllTy at hty1
            obtain ⟨-, hty', htb'⟩ := hty1
            unfold CfL CfI at hby1
            obtain ⟨hbb', hby'⟩ := hby1
            ok_step h as rb st3 h3
            obtain ⟨r', hr', heq, hc1, hc2⟩ := ihl E hbb hbb' htb htb' hinv2 hfr2 hlv hab2 h3 r hr
            have under : ∀ E1 : Env, Agrees E E1 st2.store → TyLval tm0 tm1 E1 → IPres E1 tm0 tm1 w bb bb' a1 b1 st2 st3 rb := by
              intro E1 hag lv1
              obtain ⟨sa, sb⟩ := (hab2.congr hag).sideOk
              exact ipl E1 hbb hbb' htb htb' (hinv2.congr hag) hfr2 lv1 sa sb h3
            rcases hcase with ⟨σ'', rfl, hrest⟩ | ⟨hs, rfl⟩
            · obtain ⟨σ2'', a', b', E', rfl, rfl, hag', lv', aft'⟩ := hc1 σ'' rfl
              simp only at h
              have u3 := under E' hag' lv'
              exact rgo (hag'.prefix p02) u3.grown.inv u3.fresh lv' (p02.trans u3.grown.pre) aft' hbx' hby' htx' hty'
                hrest (fun o' hro => out2 o' (FlowSem.reach_loop.mpr ⟨.next σ2'', hr', Or.inl ⟨σ2'', rfl, hro⟩⟩)) h
            · cases r with
              | br l2 σ'' =>
                have hl2 : l2 ≠ l := fun he => loopRuns_ne_br hr σ'' (by rw [he])
                obtain ⟨σ2'', E', k, q, rfl, hk, hag', lv', aft'⟩ := hc2 l2 σ'' hl2 rfl
                have hout : FlowSem.Reach ys σ2 (.br l2 σ2'') := out2 _ (FlowSem.reach_loop.mpr
                  ⟨_, hr', Or.inr ⟨trivial, rfl⟩⟩)
                have u3 := under E' hag' lv'
                rcases rb with _ | ⟨a', b'⟩
                · simp only at h
                  rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
                  exact rexit (hag'.prefix p02) lv' hk aft' (Prefix.refl _) ⟨#[], by simp⟩ rfl hout
                · simp only at h
                  obtain ⟨sa', sb', -, -⟩ := u3.fall a' b' rfl
                  have r4 := ipw E' hbx' hby' htx' hty' u3.grown.inv u3.fresh lv' sa' sb' h
                  exact rexit (hag'.prefix p02) lv' hk aft' r4.grown.pre
                    (by obtain ⟨nw, e, -⟩ := r4.exits l2; exact ⟨nw, e⟩) rfl hout
              | ret vs σ'' =>
                exact rend r' (out2 r' (FlowSem.reach_loop.mpr ⟨r', hr', Or.inr ⟨by cases r' <;> simp_all [OutEq, FlowSem.Stops], rfl⟩⟩))
                  heq (fun _ h => by cases h) (fun _ _ h => by cases h)
              | trap rr σ'' =>
                exact rend r' (out2 r' (FlowSem.reach_loop.mpr ⟨r', hr', Or.inr ⟨by cases r' <;> simp_all [OutEq, FlowSem.Stops], rfl⟩⟩))
                  heq (fun _ h => by cases h) (fun _ _ h => by cases h)
              | next σ'' => exact absurd hs id
              | err => exact absurd hs id
          · exact absurd h not_ok_throw_bind
        iterate 2 (· simp only at h; exact absurd h thrown2)
        · simp only at h; exact roassume c' org' rfl h
    · -- a branch out
      cases ib with
      | none => simp only at h; exact absurd h thrown
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        iterate 5 (· simp only at h; exact absurd h thrown2)
        · simp only at h
          split at h
          · next hl =>
            have hl : l = l' := by simpa using hl
            subst hl
            ok_step h as u st3 h3
            obtain ⟨hs3, hn3, hx3⟩ := addExit_spec h3
            rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
            have ho2 : FlowSem.Reach (Inst.br l :: FlowSem.dropG (ksOf cfg 0) xs') σ1' o := ho1
            have e1 := FlowSem.reach_br.mp ho2; subst e1
            refine rexit (Agrees.refl _ _) hlv (k := (ex st2 l).size) (q := (a1, b1)) ?_
              (by rw [hs3]; exact hab2) (Prefix.refl _) ⟨#[], by simp⟩ rfl (out2 _ (FlowSem.reach_br.mpr rfl))
            rw [hx3 l]; simp
          · exact absurd h not_ok_throw_bind
        · simp only at h; exact absurd h thrown2
        · simp only at h; exact roassume c' org' rfl h
    · -- a conditional branch out
      cases ib with
      | none => simp only at h; exact absurd h thrown
      | some j =>
        rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ | ⟨l', bb', rfl⟩ | ⟨l', bb', rfl⟩ |
          ⟨l', rfl⟩ | ⟨c', l', rfl⟩ | ⟨c', org', rfl⟩
        iterate 6 (· simp only at h; exact absurd h thrown2)
        · simp only at h
          simp only [pushBack] at htx1 hty1 hbx1 hby1
          unfold FlowSem.AllTy at htx1 hty1
          obtain ⟨⟨vw, htc⟩, htx', -⟩ := htx1
          obtain ⟨⟨vw', htc'⟩, hty', -⟩ := hty1
          split at h
          · next hl =>
            have hl : l = l' := by simpa using hl
            subst hl
            ok_step h as ca st3 h3
            obtain ⟨vc, hvc, mc⟩ := use_spec hinv2 hab2.ra h3
            obtain ⟨g3, -, -⟩ := use_ip hinv2 sa2.1 htc h3
            ok_step h as cb st4 h4
            obtain ⟨vc', hvc', mcb⟩ := use_spec mc.inv (hab2.rb.prefix mc.pre) h4
            obtain ⟨g4, -, -⟩ := use_ip g3.inv (sb2.1.prefix g3.pre) htc' h4
            have x4 : st4.exits = st2.exits := by
              rw [(XK.use _ _ _).run _ _ _ _ h4, (XK.use _ _ _).run _ _ _ _ h3]
            have p24 : Prefix st2.store.nodes st4.store.nodes := mc.pre.trans mcb.pre
            have l3 : ca < st4.store.nodes.size := Nat.lt_of_lt_of_le mc.lt mcb.pre.1
            have vca : val E st4.store.nodes ca = vc := mc.prefix_val mcb.pre
            have hvb : vc ≤ 2 ^ 128 := by
              have := opTy_lt hab2.ta htc hvc
              have : vw.modulus ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by cases vw <;> decide)
              omega
            have hfr4 := (g3.trans g4).fresh hfr2
            split at h
            · next hcc =>
              have hceq : ca = cb := by simpa using hcc
              have hvv : vc' = vc := by rw [← mcb.eqv, ← hceq, vca]
              ok_step h as aT st5 h5
              obtain ⟨hs5, hv5, hr5, hw5, hp5⟩ := assumeCond_spec mcb.inv l3 h5
              subst st5
              ok_step h as bT st6 h6
              obtain ⟨hs6, hv6, hr6, hw6, hp6⟩ := assumeCond_spec mcb.inv l3 h6
              subst st6
              ok_step h as u st7 h7
              obtain ⟨hs7, hn7, hx7⟩ := addExit_spec h7
              ok_step h as aE st8 h8
              have inv7 : Inv E st7.store := by rw [hs7]; exact mcb.inv
              have l7 : ca < st7.store.nodes.size := by rw [hs7]; exact l3
              have vca7 : val E st7.store.nodes ca = vc := by rw [hs7]; exact vca
              obtain ⟨hs8, hv8, hr8, hw8, hp8⟩ := assumeCond_spec inv7 l7 h8
              subst st8
              ok_step h as bE st9 h9
              obtain ⟨hs9, hv9, hr9, hw9, hp9⟩ := assumeCond_spec inv7 l7 h9
              subst st9
              have ho2 : FlowSem.Reach (Inst.brIf c l :: FlowSem.dropG (ksOf cfg 0) xs') σ1' o := ho1
              have hfr7 : Fresh st7.store st7.next := by rw [hs7, hn7]; exact hfr4
              have p07 : Prefix st.store.nodes st7.store.nodes := by rw [hs7]; exact p02.trans p24
              rcases (FlowSem.reach_brIf hvc).mp ho2 with ⟨hv0, rfl⟩ | ⟨hv0, ho3⟩
              · -- taken: both branch out, through the exit just recorded
                have aftT : After E tm0 tm1 st7.store w aT bT σ1' σ2' false := by
                  rw [hs7]
                  exact ⟨hp5 (hab2.pa.prefix p24) (by rw [vca]; simpa using hv0) (by rw [vca]; exact hvb),
                    hp6 (hab2.pb.prefix p24) (by rw [vca]; simpa using hv0) (by rw [vca]; exact hvb),
                    (hab2.ra.prefix p24).of_vals hv5, (hab2.rb.prefix p24).of_vals hv6, hab2.ta, hab2.tb,
                    by rw [hr5]; exact hab2.ga, by rw [hr6]; exact hab2.gb, by rw [hw5]; exact hab2.wa,
                    by rw [hw6]; exact hab2.wb⟩
                have r9 := ipw E hbx1.2 hby1.2 htx' hty' inv7 hfr7 hlv
                  ((sa2.prefix (p24.trans (by rw [hs7]; exact Prefix.refl _))).of_fields hv8 hr8 hw8)
                  ((sb2.prefix (p24.trans (by rw [hs7]; exact Prefix.refl _))).of_fields hv9 hr9 hw9) h
                refine rexit (Agrees.refl _ _) hlv (k := (ex st4 l).size) (q := (aT, bT)) ?_ aftT r9.grown.pre
                  (by obtain ⟨nw, e, -⟩ := r9.exits l; exact ⟨nw, e⟩) rfl (out2 _ ?_)
                · rw [hx7 l]; simp
                · show FlowSem.Reach (Inst.brIf c' l :: ys') σ2' _
                  exact (FlowSem.reach_brIf hvc').mpr (Or.inl ⟨by rw [hvv]; exact hv0, rfl⟩)
              · -- not taken: both go on, knowing the condition is false
                refine rgo (Agrees.refl _ _) inv7 hfr7 hlv p07 ?_ hbx1.2 hby1.2 htx' hty' ho3
                  (fun o' hr => out2 o' ((FlowSem.reach_brIf hvc').mpr (Or.inr ⟨by rw [hvv]; exact hv0, hr⟩))) h
                have p27 : Prefix st2.store.nodes st7.store.nodes := by rw [hs7]; exact p24
                exact ⟨hp8 (hab2.pa.prefix p27) (by rw [vca7, hv0]; decide) (by rw [vca7]; exact hvb),
                  hp9 (hab2.pb.prefix p27) (by rw [vca7, hv0]; decide) (by rw [vca7]; exact hvb),
                  (hab2.ra.prefix p27).of_vals hv8, (hab2.rb.prefix p27).of_vals hv9, hab2.ta, hab2.tb,
                  by rw [hr8]; exact hab2.ga, by rw [hr9]; exact hab2.gb, by rw [hw8]; exact hab2.wa,
                  by rw [hw9]; exact hab2.wb⟩
            · exact absurd h not_ok_throw_bind
          · exact absurd h not_ok_throw_bind
        · simp only at h; exact roassume c' org' rfl h
    · -- an assumption of the input: the run goes on only where it holds
      simp only at h
      simp only [pushBack] at htx1 hbx1
      unfold FlowSem.AllTy at htx1
      obtain ⟨⟨vw, htc⟩, htx', -⟩ := htx1
      have ho2 : FlowSem.Reach (Inst.assume c org :: FlowSem.dropG (ksOf cfg 0) xs') σ1' o := ho1
      ok_step h as ca st3 h3
      obtain ⟨vc, hvc, mc⟩ := use_spec hinv2 hab2.ra h3
      obtain ⟨g3, -, -⟩ := use_ip hinv2 sa2.1 htc h3
      obtain ⟨hv0, ho3⟩ := (FlowSem.reach_assume hvc).mp ho2
      have hvb : vc ≤ 2 ^ 128 := by
        have := opTy_lt hab2.ta htc hvc
        have : vw.modulus ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by cases vw <;> decide)
        omega
      -- both sides assume `ca`, then on
      have both : ∀ {st4 : St} {ys1 : List Inst} {aT bT : Side} {σb : FlowSem.State},
          Made E st2 st4 ca vc → Grown E st3 st4 → After E tm0 tm1 st4.store w a1 b1 σ1' σb false →
          Ok (assumeCond a1 ca true) cfg st4 aT st4 → Ok (assumeCond b1 ca true) cfg st4 bT st4 →
          CfL ys1 → FlowSem.AllTy tm1 results ys1 → (∀ o', FlowSem.Reach ys1 σb o' → FlowSem.Reach ys σ2 o') →
          Ok (walk n xs' ys1 aT bT) cfg st4 res st' → RNres E tm0 tm1 w st st' res ys σ2 o := by
        intro st4 ys1 aT bT σb mc4 g4 aft4 h5 h6 c1 t1 hout hw
        obtain ⟨-, hv5, hr5, hw5, hp5⟩ := assumeCond_spec mc4.inv mc4.lt h5
        obtain ⟨-, hv6, hr6, hw6, hp6⟩ := assumeCond_spec mc4.inv mc4.lt h6
        refine rgo (Agrees.refl _ _) mc4.inv (g4.fresh (g3.fresh hfr2)) hlv (p02.trans mc4.pre) ?_ hbx1.2 c1 htx' t1
          ho3 hout hw
        exact ⟨hp5 aft4.pa (by rw [mc4.eqv]; simpa using hv0) (by rw [mc4.eqv]; exact hvb),
          hp6 aft4.pb (by rw [mc4.eqv]; simpa using hv0) (by rw [mc4.eqv]; exact hvb),
          aft4.ra.of_vals hv5, aft4.rb.of_vals hv6, aft4.ta, aft4.tb,
          by rw [hr5]; exact aft4.ga, by rw [hr6]; exact aft4.gb, by rw [hw5]; exact aft4.wa,
          by rw [hw6]; exact aft4.wb⟩
      have st_of : ∀ {s s' : Side} {st4 st5 : St} {tr : Bool}, Made E st2 st4 ca vc →
          Ok (assumeCond s ca tr) cfg st4 s' st5 → st5 = st4 := fun mc4 h5 =>
        (assumeCond_spec mc4.inv mc4.lt h5).1
      split at h
      · -- the output assumes it too
        next c' org' =>
        ok_step h as cb st4 h4
        have tyb : FlowSem.InstTy tm1 results (Inst.assume c' org') ∧ FlowSem.AllTy tm1 results ys' := by
          simp only [pushBack] at hty1; unfold FlowSem.AllTy at hty1; exact ⟨hty1.1, hty1.2.1⟩
        obtain ⟨vw', htc'⟩ := tyb.1
        obtain ⟨vc', hvc', mcb⟩ := use_spec mc.inv (hab2.rb.prefix mc.pre) h4
        obtain ⟨g4, -, -⟩ := use_ip g3.inv (sb2.1.prefix g3.pre) htc' h4
        have cby : CfL ys' := by simp only [pushBack] at hby1; unfold CfL at hby1; exact hby1.2
        have mc4 : Made E st2 st4 ca vc := mc.then mcb
        split at h
        · next hcc =>
          have hceq : ca = cb := by simpa using hcc
          have hvv : vc' = vc := by rw [← mcb.eqv, ← hceq, mc4.eqv]
          ok_step h as aT st5 h5
          have := st_of mc4 h5; subst st5
          ok_step h as bT st6 h6
          have := st_of mc4 h6; subst st6
          exact both mc4 g4 (hab2.prefix mc4.pre) h5 h6 cby tyb.2
            (fun o' hr => out2 o' ((FlowSem.reach_assume hvc').mpr ⟨by rw [hvv]; exact hv0, hr⟩)) h
        · ok_step h as aT st5 h5
          have := st_of mc4 h5; subst st5
          ok_step h as bT st6 h6
          have := st_of mc4 h6; subst st6
          exact both mc4 g4 (hab2.prefix mc4.pre) h5 h6 hby1 hty1 out2 h
      · ok_step h as aT st5 h5
        have := st_of mc h5; subst st5
        ok_step h as bT st6 h6
        have := st_of mc h6; subst st6
        exact both mc (Grown.refl g3.inv) (hab2.prefix mc.pre) h5 h6 hby1 hty1 out2 h

/-- The run invariant of walks, blocks and loops at every fuel. -/
theorem walk_cf {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy} {w : Nat}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1) :
    ∀ n, RNw cfg tm0 tm1 results w n ∧ RNb cfg tm0 tm1 results w n ∧
      RNl cfg tm0 tm1 results w n ∧ RNlr cfg tm0 tm1 results w n := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun E st st' xs ys a b res σ1 σ2 _ _ _ _ _ _ _ _ h => ?_,
      fun E st st' l body body' a b res σ1 σ2 _ _ _ _ _ _ _ _ h => ?_,
      fun E st st' l body body' a b res σ1 σ2 _ _ _ _ _ _ _ _ h => ?_,
      fun E st st' l body body' a b wIn wOut round res σ1 σ2 _ _ _ _ _ _ _ _ _ _ _ _ _ h => ?_⟩
    · rw [walk.eq_def] at h; exact absurd h not_ok_throw
    · rw [blockBoth.eq_def] at h; exact absurd h not_ok_throw
    · rw [loopBoth.eq_def] at h; exact absurd h not_ok_throw
    · rw [loopRound.eq_def] at h; exact absurd h not_ok_throw
  | succ n ih =>
    exact ⟨walk_cf_step htm0 htm1 ih.1 ih.2.1 ih.2.2.1, blockBoth_cf htm0 htm1 ih.1,
      loopBoth_cf ih.2.2.2, loopRound_cf htm0 htm1 ih.1 ih.2.2.2⟩

/-! ### The whole function, with blocks, branches out, assumptions and removed guards -/

theorem hashSet_foldl_contains (xs : List Nat) :
    ∀ (s : Std.HashSet Nat) (k : Nat), (xs.foldl (fun s k => s.insert k) s).contains k = (s.contains k || xs.contains k) := by
  induction xs with
  | nil => intro s k; simp
  | cons x xs ih =>
    intro s k
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert, List.contains_cons]
    have hxk : (x == k) = (k == x) := by
      by_cases hx : x = k
      · subst hx; rfl
      · rw [beq_eq_false_iff_ne.mpr hx, beq_eq_false_iff_ne.mpr (Ne.symm hx)]
    rw [hxk]
    cases (k == x) <;> cases s.contains k <;> rfl

/-- The guards the walker skips on the input side are the hints' removed sites. -/
theorem ksOf_zero_eq (cfg : Cfg) (ks : List Nat) (hc : cfg.linSites = ks.foldl (fun s k => s.insert k) {}) :
    ksOf cfg 0 = fun k => ks.contains k := by
  funext k
  simp only [ksOf, beq_self_eq_true, Bool.true_and, hc]
  rw [hashSet_foldl_contains]; simp

theorem reach_ks {cfg : Cfg} {ks : List Nat} (hc : cfg.linSites = ks.foldl (fun s k => s.insert k) {})
    {xs : List Inst} {σ : FlowSem.State} {o : FlowSem.Out}
    (h : FlowSem.Reach (FlowSem.dropG (fun k => ks.contains k) xs) σ o) :
    FlowSem.Reach (FlowSem.dropG (ksOf cfg 0) xs) σ o := by
  rw [ksOf_zero_eq cfg ks hc]; exact h

/-- **The validator is sound on blocks, branches out, assumptions and the guards the linear
engine removed.** When `checkFunc f g` accepts a pair of well-typed functions made of scalar
instructions, `ret`, `trap`, `br`, `brIf`, `assume`, and nested `ite` and `block` of these
(`CfL`, ghost blocks of the input included), with no inlining (`h.module = none`), `g` refines
`f` with the guards at the sites `h.linSites` ruled out (`FlowSem.dropGuards`): the validator
takes the linear engine's word that those guards never fire, and nothing else. -/
theorem checkFunc_sound_cf (f g : Func) (h : Hints) (n : Checked) (hmod : h.module = none)
    (hfx : CfL f.body) (hfy : CfL g.body)
    (hwf : FlowSem.WellTyped f) (hwg : FlowSem.WellTyped g)
    (hc : checkFunc f g h = .ok n) : FlowSem.Refines (FlowSem.dropGuards h.linSites f) g := by
  intro args fuel r hrun
  unfold checkFunc at hc
  rw [hmod] at hc
  simp only [pure_bind] at hc
  split at hc
  · next hsig =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hsig
    obtain ⟨hps, hres⟩ := hsig
    split at hc
    · next hpty =>
      split at hc
      · next a st heq =>
        -- the run of `f`, its removed guards ruled out
        simp only [FlowSem.run, FlowSem.dropGuards] at hrun
        change (if (!FlowSem.argsOk f args) = true then none else
          match FlowSem.exec fuel (FlowSem.dropG (fun k => h.linSites.contains k) f.body)
            { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} } with
          | .ret vs _ => some (.ret vs)
          | .trap r _ => some (.trap r)
          | .next _ => if f.results.isEmpty then some (.ret []) else none
          | _ => none) = some r at hrun
        split at hrun
        · cases hrun
        · next hargs =>
          have hargs' : FlowSem.argsOk f args = true := by simpa using hargs
          have hargs'' := hargs'
          simp only [FlowSem.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
            decide_eq_true_eq] at hargs''
          obtain ⟨hlen, htys⟩ := hargs''
          -- the walker's run: the world, the parameters, the bodies
          let E : Env := { arg := fun k => args.getD k 0 }
          have hok : Ok _ _ {} a st := heq
          ok_step hok as w st1 h1
          obtain ⟨m1, m2, m3, -, -, -, -⟩ := mk_spec (E := E) (n := .op "world" [] []) (inv_empty E)
            (by simp [Node.args]) (by simp [nodeVal, anyRng, Rng.Mem]) (by simp [UnOk]) h1
          ok_step hok as sk st2 h2
          obtain ⟨a0, k0⟩ := sk
          obtain ⟨p1, p2, p3, p4⟩ := params_spec (E := E) (FlowSem.tyMap f) f.params args 0
            { world := w } {} hlen (fun j _ => by simp [E])
            (fun q hq => htys q hq) m1 (PathOK.empty w) ⟨fun x t hx => by simp at hx,
              fun _ x _ => by simp⟩ h2
          obtain ⟨gw, -, -, -⟩ := mk_grown (E := E) (n := .op "world" [] []) (inv_empty E)
            (by simp [Node.args]) (by simp [nodeVal, anyRng, Rng.Mem]) (by simp [UnOk])
            (by simp) h1
          obtain ⟨gp, hreg, hwld⟩ := params_ip (E := E) (FlowSem.tyMap f) f.params args 0
            { world := w } hlen (fun j _ => by simp [E]) (fun q hq => htys q hq) m1 h2
          have hfr : Fresh st2.store st2.next :=
            gp.fresh (gw.fresh (fun i nd j hi _ => by simp at hi))
          ok_step hok as res st3 h3
          -- the two runs from the same state
          have hty0 : TyEnv (FlowSem.tyMap f)
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩ :=
            tyEnv_foldl _ _ _ (fun x v hx => by simp at hx) htys
          have hpty' : ∀ p ∈ f.params, (FlowSem.tyMap f).get? p = (FlowSem.tyMap g).get? p := by
            simpa [FlowSem.tyMap] using hpty
          have hty1 : TyEnv (FlowSem.tyMap g)
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩ :=
            tyEnv_foldl _ _ _ (fun x v hx => by simp at hx)
              (fun q hq => by rw [← hpty' q.1 (List.of_mem_zip hq).1]; exact htys q hq)
          have hab : After E (FlowSem.tyMap f) (FlowSem.tyMap g) st2.store w a0 a0
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩ false :=
            ⟨p3, p3, p4.loose, p4.loose, hty0, hty1, hreg, hreg, hwld, hwld⟩
          have hwalk := (walk_cf (results := f.results) (tm0 := FlowSem.tyMap f) (tm1 := FlowSem.tyMap g)
            (w := w) rfl rfl _).1 E hfx hfy hwf (by rw [hres]; exact hwg) p1 hfr
            (tyLval_default (FlowSem.tyMap f) (FlowSem.tyMap g) _) hab h3
          -- the walker's removed guards are the hints'
          -- `f`'s run ends; so does `g`'s, the same way
          have hgargs : FlowSem.argsOk g args = true := by
            simp only [FlowSem.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
              decide_eq_true_eq, ← hps]
            exact ⟨hlen, fun q hq => by rw [← hpty' q.1 (List.of_mem_zip hq).1]; exact htys q hq⟩
          revert hrun
          cases ho : FlowSem.exec fuel (FlowSem.dropG (fun k => h.linSites.contains k) f.body)
              { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} } with
          | err => intro hrun; cases hrun
          | br l σ' => intro hrun; cases hrun
          | ret vs σ' =>
            intro hrun; cases hrun
            obtain ⟨o', ⟨N', hN', hne⟩, hm, -⟩ := hwalk _ (reach_ks rfl ⟨fuel, ho, by intro h; cases h⟩)
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps, hN']
            revert hm
            cases o' <;> simp [OutEq] <;> exact fun h => h.symm
          | trap rr σ' =>
            intro hrun; cases hrun
            obtain ⟨o', ⟨N', hN', hne⟩, hm, -⟩ := hwalk _ (reach_ks rfl ⟨fuel, ho, by intro h; cases h⟩)
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps, hN']
            revert hm
            cases o' <;> simp [OutEq] <;> exact fun h => h.symm
          | next σ' =>
            intro hrun
            obtain ⟨o', ⟨N', hN', hne⟩, hm, -⟩ := hwalk _ (reach_ks rfl ⟨fuel, ho, by intro h; cases h⟩)
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps, hN']
            revert hm
            cases o' <;> simp [OutEq]
            simpa [← hres] using hrun
      · cases hc
    · rw [except_throw_bind] at hc; exact absurd hc except_throw_ne_ok
  · rw [except_throw_bind] at hc; exact absurd hc except_throw_ne_ok

/-- The same, end to end: when the linear engine's claim holds (its removed guards never
fire, so that ruling them out loses no run), `g` refines `f`. -/
theorem checkFunc_sound_lin (f g : Func) (h : Hints) (n : Checked) (hmod : h.module = none)
    (hfx : CfL f.body) (hfy : CfL g.body)
    (hwf : FlowSem.WellTyped f) (hwg : FlowSem.WellTyped g)
    (hlin : FlowSem.Refines f (FlowSem.dropGuards h.linSites f))
    (hc : checkFunc f g h = .ok n) : FlowSem.Refines f g :=
  hlin.trans (checkFunc_sound_cf f g h n hmod hfx hfy hwf hwg hc)

/-- Without removed guards: `g` refines `f`, for every function of the fragment (including loops). -/
theorem checkFunc_sound_blocks (f g : Func) (h : Hints) (n : Checked) (hmod : h.module = none)
    (hlins : h.linSites = []) (hfx : CfL f.body) (hfy : CfL g.body)
    (hwf : FlowSem.WellTyped f) (hwg : FlowSem.WellTyped g)
    (hc : checkFunc f g h = .ok n) : FlowSem.Refines f g := by
  have := checkFunc_sound_cf f g h n hmod hfx hfy hwf hwg hc
  rwa [hlins, FlowSem.dropGuards_nil] at this

end Clever.Flow.Validate
