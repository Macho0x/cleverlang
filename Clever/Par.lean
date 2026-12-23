import Std.Data.HashMap

/-!
# Clever.Par — deterministic data parallelism for pure passes

`parMapE f xs` is `xs.mapM f` in `Except`, computed in Lean tasks: the items are cut into
chunks, each chunk runs in its own task, and the results are collected in order. The error,
when there is one, is the error of the first item (in list order) that fails: exactly what
`mapM` returns, since `mapM` stops at that item. The output therefore never depends on
scheduling; only the time does.
-/

namespace Clever.Par

/-- `xs` in chunks of `n` (the last may be shorter). -/
def chunks {α} (n : Nat) (xs : Array α) : Array (Array α) := Id.run do
  let n := max n 1
  let mut out : Array (Array α) := #[]
  let mut i := 0
  while i < xs.size do
    out := out.push (xs.extract i (i + n))
    i := i + n
  return out

/-- Chunk size for `size` items: about 256 tasks (small chunks keep one large item from
holding up a whole chunk), at least `minChunk` items each. -/
def chunkSize (size minChunk : Nat) : Nat := max minChunk ((size + 255) / 256)

initialize widthRef : IO.Ref Nat ← IO.mkRef 0

private unsafe def widthImpl (_ : Nat) : Nat := unsafeBaseIO widthRef.get

/-- What `widthRef` holds: the number of tasks `parMapE` may use, 0 for no limit, 1 for none
(the caller's thread). The result of `parMapE` is the same for every value. -/
@[implemented_by widthImpl] opaque width (size : Nat) : Nat

/-- `xs.mapM f` (in `Except`), the chunks evaluated in parallel tasks; see the module doc. -/
def parMapE {ε α β} (f : α → Except ε β) (xs : Array α) (minChunk : Nat := 4) :
    Except ε (Array β) := do
  let w := width xs.size
  if xs.size ≤ minChunk || w == 1 then return ← xs.mapM f
  let size := if w == 0 then chunkSize xs.size minChunk else max minChunk ((xs.size + w - 1) / w)
  let tasks := (chunks size xs).map fun c =>
    Task.spawn fun _ => c.mapM f
  let mut out : Array β := Array.mkEmpty xs.size
  for t in tasks do
    out := out ++ (← t.get)
  return out

/-- `xs.map f`, the chunks evaluated in parallel tasks. -/
def parMap {α β} (f : α → β) (xs : Array α) (minChunk : Nat := 4) : Array β :=
  if xs.size ≤ minChunk then xs.map f else
  let tasks := (chunks (chunkSize xs.size minChunk) xs).map fun c => Task.spawn fun _ => c.map f
  tasks.foldl (fun acc t => acc ++ t.get) (Array.mkEmpty xs.size)

/-- `xs.map f` with one task per item, for items whose costs differ widely: the costly ones
(by `size`) start first, so that none is left to run alone at the end. The results are in the
order of `xs`. -/
def parMapBig {α β} (size : α → Nat) (f : α → β) (xs : Array α) : Array β :=
  if xs.size ≤ 1 then xs.map f else
  let order := (xs.mapIdx fun i x => (size x, i)).qsort fun a b => a.1 > b.1 || (a.1 == b.1 && a.2 < b.2)
  let tasks := order.foldl (spawnAt f xs) {}
  xs.mapIdx fun i x => match tasks[i]? with
    | some t => t.get
    | none => f x
where
  /-- Start the task of item `i`. -/
  spawnAt (f : α → β) (xs : Array α) (h : Std.HashMap Nat (Task β)) (p : Nat × Nat) :
      Std.HashMap Nat (Task β) :=
    match xs[p.2]? with
    | some x => h.insert p.2 (Task.spawn fun _ => f x)
    | none => h

/-- `parMapBig` is `map`: neither the order the tasks start in nor the one they end in shows. -/
theorem parMapBig_eq {α β} (size : α → Nat) (f : α → β) (xs : Array α) :
    parMapBig size f xs = xs.map f := by
  -- every task in the table computes `f` of the item at its index
  have inv : ∀ (l : List (Nat × Nat)) (h : Std.HashMap Nat (Task β)),
      (∀ (i : Nat) (t : Task β), h[i]? = some t → ∀ x, xs[i]? = some x → t.get = f x) →
      ∀ (i : Nat) (t : Task β), (l.foldl (parMapBig.spawnAt f xs) h)[i]? = some t →
        ∀ x, xs[i]? = some x → t.get = f x := by
    intro l
    induction l with
    | nil => intro h hh; exact hh
    | cons p l ih =>
      intro h hh
      refine ih _ ?_
      intro i t ht x hx
      unfold parMapBig.spawnAt at ht
      split at ht
      · rename_i y hy
        rw [Std.HashMap.getElem?_insert] at ht
        split at ht
        · rename_i he
          have he : p.2 = i := by simpa using he
          subst he
          rw [hy] at hx
          cases hx
          cases ht
          rfl
        · exact hh i t ht x hx
      · exact hh i t ht x hx
  unfold parMapBig
  split
  · rfl
  · apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_mapIdx, Array.getElem_map]
      split
      · rename_i t ht
        rw [← Array.foldl_toList] at ht
        exact inv _ {} (by simp) i t ht _ (by simp)
      · rfl

end Clever.Par
