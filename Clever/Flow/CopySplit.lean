import Clever.Flow.IR
import Clever.Flow.Optimize

/-!
# Clever.Flow.CopySplit — small copies of stack buffers as field moves

Used by `clever wasm --direct` (`Driver.toFlowWasmDirect`), after the optimizer and before
legalization. `promote` (`Flow.Optimize`) keeps a stack buffer in memory when a `memcpy`
reads or writes it, and a by-value array or record that is assigned (`var xm = x1`,
`xm = feSq(..)`) or passed by value is copied by one. On the LLVM route SROA splits such
copies; here a `memcpy` whose destination or source is a stack buffer (the `alloca`'s local
as the base, no index; the other side may be any address, an element of a heap buffer for
instance) becomes loads of the source's fields, then stores of them (all loads first:
`memcpy` has memmove semantics), and `promote` runs again, so the buffer's fields become
locals. Copies of at most 64 bytes are always split (the emitter unrolls them anyway,
`WasmIsel`, so one whose buffer stays in memory costs nothing more); copies of up to 256
bytes only when that makes `promote` take one of their buffers: a trial split of every
copy tells which buffers it takes (it decides per buffer, so the final split, which leaves
the other long copies as `memory.copy`, takes the same ones).

The fields of a copied range are the widths the function already loads and stores the
buffer(s) with at those offsets (`promote` needs one width per offset); where it has none,
the largest of 8, 4, 2, 1 bytes that both addresses are aligned to and that ends before the
next field. A range whose two buffers disagree (different widths at one offset, or a field
of one straddling a field of the other) keeps its `memcpy`.

Not validated: the translation validator checks the optimizer's passes, not this one; tested
by `tools/difftest.py --targets wasm-direct`.
-/

namespace Clever.Flow.CopySplit

open Clever.Flow

/-- The stack buffers `promote` considers: the `alloca`s at the top of the body. -/
def candidates (f : Func) : Std.HashMap LocalId Nat :=
  f.body.foldl (fun m i => match i with
    | .alloca id size _ => if size == 0 || size > 256 || m.contains id then m else m.insert id size
    | _ => m) {}

/-- Pointer base local of an address without an index. -/
def ptrBase (a : Addr) : Option LocalId :=
  match a.base, a.index with
  | .local c, none => some c
  | _, _ => none

/-- The candidate buffer an address is the base of, without an index. -/
def bufOf (cands : Std.HashMap LocalId Nat) (a : Addr) : Option LocalId :=
  match ptrBase a with
  | some c => if cands.contains c then some c else none
  | none => none

mutual
/-- Offset and width of every load and store through any fixed-offset pointer local
(both stack `alloca`s and pointer parameters, so copies to/from parameters match their
element widths and keep GPU typed pointers uniform). -/
def fieldsI (m : Std.HashMap LocalId (List (Nat × W))) :
    Inst → Std.HashMap LocalId (List (Nat × W))
  | .load _ w a | .store w a _ => match ptrBase a with
    | some c => m.insert c ((a.offset, w) :: m.getD c [])
    | none => m
  | .block _ b | .loop _ b => fieldsL m b
  | .ite _ t e => fieldsL (fieldsL m t) e
  | .switch _ _ as d => fieldsL (fieldsA m as) d
  | _ => m

def fieldsL (m : Std.HashMap LocalId (List (Nat × W))) :
    List Inst → Std.HashMap LocalId (List (Nat × W))
  | [] => m
  | i :: is => fieldsL (fieldsI m i) is

def fieldsA (m : Std.HashMap LocalId (List (Nat × W))) :
    List (List Nat × List Inst) → Std.HashMap LocalId (List (Nat × W))
  | [] => m
  | (_, b) :: rest => fieldsA (fieldsL m b) rest
end

def widthOf : Nat → Option W
  | 1 => some .w8 | 2 => some .w16 | 4 => some .w32 | 8 => some .w64 | _ => none

/-- The fields of a buffer accessed at `base + [0, n)`, relative to `base`. -/
def rel (fs : List (Nat × W)) (base n : Nat) : List (Nat × W) :=
  fs.filterMap fun (o, w) =>
    if base ≤ o && o < base + n then some (o - base, w)
    -- a field that starts before the range and reaches into it: no tiling
    else if o < base && base < o + w.bytes then some (0, .w128)
    else none

/-- The fields `[(pos, width)]` that tile `[0, n)`, given the fields `known` of the buffers
(relative offsets) and the alignments of the two addresses; `none` if they disagree. -/
def plan (known : List (Nat × W)) (n alignD alignS : Nat) : Option (List (Nat × W)) := Id.run do
  if known.any (·.2 == .w128) then return none
  let mut pos := 0
  let mut out : Array (Nat × W) := #[]
  -- at most one field per byte
  for _ in List.range (n + 1) do
    if pos ≥ n then break
    let here := (known.filter (·.1 == pos)).map (·.2) |>.eraseDups
    match here with
    | [w] =>
      if pos + w.bytes > n then return none
      -- a field of the other buffer must not start inside this one
      if known.any (fun (o, _) => pos < o && o < pos + w.bytes) then return none
      out := out.push (pos, w)
      pos := pos + w.bytes
    | [] =>
      let next := known.foldl (fun m (o, _) => if pos < o && o < m then o else m) n
      let gap := next - pos
      -- Prefer a uniform width that tiles the whole gap (e.g. 12 bytes -> 3 × 4B instead of
      -- 8B + 4B) so GPU pointer-root element-size analysis keeps typed pointers (`uint*`)
      -- instead of degrading mixed 8B/4B roots to byte pointers (`uchar*`).
      let uniform := [8, 4, 2].find? (fun k =>
          gap % k == 0 && (alignD + pos) % k == 0 && (alignS + pos) % k == 0)
      let some k := uniform.orElse fun _ => [8, 4, 2, 1].find? (fun k =>
          (alignD + pos) % k == 0 && (alignS + pos) % k == 0 && pos + k ≤ next)
        | return none
      out := out.push (pos, (widthOf k).getD .w8)
      pos := pos + k
    | _ => return none
  return if pos == n then some out.toList else none

structure St where
  next : Nat
  temps : Array Local := #[]

/-- What the split looks at: the fields of the pointer locals, the buffers whose copies
longer than 64 bytes are split too (or all copies when `promotedOnly` is set). -/
structure Env where
  fields : Std.HashMap LocalId (List (Nat × W))
  cands : Std.HashMap LocalId Nat
  long : Std.HashSet LocalId
  promotedOnly : Bool := false

/-- `memcpy d s n` as field loads, then field stores. -/
def split (env : Env) (d s : Addr) (n : Nat) : StateM St (Option (List Inst)) := do
  if n == 0 || n > 256 then return none
  let bd := bufOf env.cands d
  let bs := bufOf env.cands s
  if bd.isNone && bs.isNone then return none
  let touchesPromoted := [bd, bs].any fun | some c => env.long.contains c | none => false
  if (env.promotedOnly || n > 64) && !touchesPromoted then
    return none
  let pd := ptrBase d
  let ps := ptrBase s
  let known := (pd.map fun c => rel (env.fields.getD c []) d.offset n).getD [] ++
    (ps.map fun c => rel (env.fields.getD c []) s.offset n).getD []
  let some fs := plan known n d.offset s.offset | return none
  let mut loads : Array Inst := #[]
  let mut stores : Array Inst := #[]
  for (pos, w) in fs do
    let st ← get
    let t := st.next
    set { st with next := t + 1, temps := st.temps.push { id := t, name := "copy", ty := .bv w } }
    loads := loads.push (.load t w { s with offset := s.offset + pos })
    stores := stores.push (.store w { d with offset := d.offset + pos } (.local t))
  return some (loads ++ stores).toList

mutual
def rwI (env : Env) : Inst → StateM St (List Inst)
  | .memcpy d s n => do
    match ← split env d s n with
    | some is => pure is
    | none => pure [.memcpy d s n]
  | .block l b => do pure [.block l (← rwL env b)]
  | .loop l b => do pure [.loop l (← rwL env b)]
  | .ite c t e => do
    let t ← rwL env t
    pure [.ite c t (← rwL env e)]
  | .switch c w as d => do
    let as ← rwA env as
    pure [.switch c w as (← rwL env d)]
  | i => pure [i]

def rwL (env : Env) : List Inst → StateM St (List Inst)
  | [] => pure []
  | i :: is => do
    let i' ← rwI env i
    pure (i' ++ (← rwL env is))

def rwA (env : Env) : List (List Nat × List Inst) → StateM St (List (List Nat × List Inst))
  | [] => pure []
  | (ks, b) :: rest => do
    let b ← rwL env b
    pure ((ks, b) :: (← rwA env rest))
end

/-- `f` with its copies split as `env` says, then `promote` (unchanged without any). -/
def splitWith (f : Func) (env : Env) : Func :=
  let (body, st) := (rwL env f.body).run { next := f.nextLocalId }
  if st.temps.isEmpty then f else
  Optimize.promote { f with body, locals := f.locals ++ st.temps.toList }

/-- The small copies of `f`'s stack buffers split, then `promote`.
When `promotedOnly` is true (GPU backends), a `memcpy` is only split when doing so lets
`promote` eliminate at least one of its stack buffers, keeping remaining copies typed. -/
def splitFn (promotedOnly : Bool := false) (f : Func) : Func :=
  let cands := candidates f
  if cands.isEmpty then f else
  let fields := fieldsL {} f.body
  -- the trial: every copy of up to 256 bytes; the buffers `promote` took have no `alloca`
  let trial := splitWith f { fields, cands, long := cands.fold (fun s c _ => s.insert c) {} }
  let kept : Std.HashSet LocalId := trial.body.foldl (fun s i => match i with
    | .alloca id .. => s.insert id
    | _ => s) {}
  let long := cands.fold (fun s c _ => if kept.contains c then s else s.insert c) {}
  splitWith f { fields, cands, long, promotedOnly }

def run (m : Module) (promotedOnly : Bool := false) : Module :=
  { m with funcs := m.funcs.map (splitFn promotedOnly) }

end Clever.Flow.CopySplit
