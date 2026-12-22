import Clever.Core.Types
import Clever.Flow.Heap

/-!
# Clever.Flow.HeapEnum — drops and shares of heap enums (SPEC-v3 §1.7 D4, §2.3, §2.4)

Owner: `data`. A *heap enum* (`RecordEnv.isHeapEnum`) holds handles whose number and
offsets depend on its tag: a `Bytes` in one variant, a boxed field (a recursive enum's
cell) in another. Lower keeps it in memory like any enum and drops or shares it by calling
the generated functions below, one family per type (`index` numbers the types of a
module):

* `clv$hrel$i(a, wl)` releases the value of type `i` at `a`: for its variant, each handle
  is dropped (`clv$buf$drop`), each nested heap enum released in place, and each boxed field
  handed to `clv$cell$rel`, which decrements the cell's count or, when it reaches 0, pushes
  the cell on the worklist `wl`.
* A `Buf` whose elements hold more than plain handles (`Tables.listed`) is released like a
  cell: `clv$cell$rel` decrements its block's count or pushes the block, and
  `clv$helems$i(h, wl)` releases the elements when the block is popped. (The elements of any
  other heap `Buf`, e.g. `Buf<Bytes>`, are dropped in place: nothing nests below them.)
* `clv$cells$drain(wl)` pops blocks until the worklist is empty: each one's contents are
  released (their own cells and `Buf` blocks pushed), then the block is freed. So dropping a
  recursive value never recurses: the real stack stays constant whatever the depth (a chain
  of 10^6 cells or nested `Buf`s included), and no allocation happens during a drop (§2.4:
  the order of the `hfree`s is not observable).
* `clv$hdrop$i(a)` = release into a fresh worklist, then drain it.
* `clv$hshare$i(a)` increments the count of every handle and cell of the value at `a`
  (`clv$buf$share`, which is the same on every block: all blocks share the 32-byte header).

The worklist `wl` is a 16-byte stack block `{head : ptr, n : U64}`; a pushed block's `flags`
word (offset 24) holds the next block and its `cap` word (offset 16: unused in cells, and
no longer needed in a `Buf` block without references) the number of its content type: a
position in `cells`, or past those one in `listed`. So the worklist needs no memory of its
own.
-/

namespace Clever.Flow.HeapEnum

open Clever.Core (Ty RecordEnv DropItem)
open Clever.Flow.Heap

def relName (i : Nat) : String := s!"clv$hrel${i}"
def shareName (i : Nat) : String := s!"clv$hshare${i}"
def dropName (i : Nat) : String := s!"clv$hdrop${i}"
def elemsName (i : Nat) : String := s!"clv$helems${i}"
def cellRelFn : String := "clv$cell$rel"
def drainFn : String := "clv$cells$drain"

/-- The types a module needs these functions for: every heap enum reachable from `seeds`
(through enum variants, record fields and array elements), and every type held in a cell
(a boxed field's type). The second list is the cell types, numbered by position. -/
partial def collectTypes (env : RecordEnv) (seeds : List Ty) : List Ty × List Ty := Id.run do
  let mut seen : Std.HashSet Ty := {}
  let mut todo := seeds
  let mut heap : Array Ty := #[]
  let mut cells : Array Ty := #[]
  while !todo.isEmpty do
    let t := todo.head!
    todo := todo.tail!
    if seen.contains t then continue
    seen := seen.insert t
    match t with
    | .array e _ => todo := e :: todo
    | .buf e =>
      -- a `Buf` of heap elements (SPEC-v3 §2.13) drops and shares them by its functions
      if env.isHeapBuf t then heap := heap.push t
      todo := e :: todo
    | .record n =>
      if let some d := env.find? n then
        if !d.isEnum then todo := d.fields.map (·.ty) ++ todo
    | .adt "std$Map" _ | .adt "std$Set" _ => pure ()
    | .adt .. =>
      if let some d := env.enumDef? t then
        if env.isHeapEnum t then heap := heap.push t
        for v in d.variants do
          for f in v.fields do
            if f.boxed && !cells.contains f.ty then cells := cells.push f.ty
            todo := f.ty :: todo
    | _ => pure ()
  -- a cell's content type gets the functions too (a record or array holding the enum)
  for c in cells do
    if !heap.contains c then heap := heap.push c
  return (heap.toList, cells.toList)

/-- A pointer loaded from `p + off`. -/
def ldp (p : Operand) (off : Nat) : BM Operand := do
  let d ← fresh .ptr "p"
  emit (.load d .w64 { base := p, offset := off })
  pure (.local d)

/-- The address `p + off`. -/
def addrOf (p : Operand) (off : Nat) : BM Operand := do
  if off == 0 then return p
  let d ← fresh .ptr "a"
  emit (.addr d { base := p, offset := off })
  pure (.local d)

structure Tables where
  env   : RecordEnv
  heap  : List Ty
  cells : List Ty

def Tables.idx (tb : Tables) (t : Ty) : Nat := (tb.heap.idxOf? t).getD 0
def Tables.cellId (tb : Tables) (t : Ty) : Nat := (tb.cells.idxOf? t).getD 0

/-- Does an element of the heap `Buf` type `t` hold anything but plain handles (a cell, a heap
enum, a `Buf` of heap elements)? Dropping such an element can reach further blocks, so the
`Buf` goes on the worklist. -/
def Tables.viaList (tb : Tables) (t : Ty) : Bool :=
  match t with
  | .buf e => tb.env.isHeapBuf t && (tb.env.dropItems e).any fun | .handle _ => false | _ => true
  | _ => false

/-- The `Buf` types whose blocks go on the worklist, in order. -/
def Tables.listed (tb : Tables) : List Ty := tb.heap.filter tb.viaList

/-- The worklist number of the `Buf` type `t` (after those of the cell types). -/
def Tables.bufId (tb : Tables) (t : Ty) : Nat := tb.cells.length + (tb.listed.idxOf? t).getD 0

/-- Run `k` on the drop items of the value of type `t` at `a`: per variant for an enum (a
tag test each), all of them for any other type. -/
def onItems (tb : Tables) (t : Ty) (a : Operand) (k : DropItem → BM Unit) : BM Unit := do
  match t with
  | .adt .. =>
    match tb.env.enumDef? t with
    | some d =>
      let w : W := match d.tagWidth with
        | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64 | .w128 => .w128
      let tag ← fresh (.bv w) "tag"
      emit (.load tag w { base := a })
      for vd in d.variants do
        let items := (tb.env.variantDropItems d vd).flatMap (·.2.2)
        if items.isEmpty then continue
        let c ← bin .eq w (.local tag) (.imm w vd.discr)
        let body ← collect (items.forM k)
        emit (.ite c body [])
    | none => pure ()
  | _ => (tb.env.dropItems t).forM k

/-- Release one drop item of the value at `a` into the worklist `wl`. -/
def relItem (tb : Tables) (a wl : Operand) : DropItem → BM Unit
  | .handle o => do emit (.call .direct [] dropFn [← ldp a o])
  | .cell o ct => do emit (.call .direct [] cellRelFn [← ldp a o, wl, i64 (tb.cellId ct)])
  | .enm o et => do
    if tb.viaList et then emit (.call .direct [] cellRelFn [← ldp a o, wl, i64 (tb.bufId et)])
    else emit (.call .direct [] (relName (tb.idx et)) [← addrOf a o, wl])

/-- A second reference to one drop item of the value at `a`. -/
def shareItem (tb : Tables) (a : Operand) : DropItem → BM Unit
  | .handle o | .cell o _ => do emit (.call .direct [] shareFn [← ldp a o])
  | .enm o et => do emit (.call .direct [] (shareName (tb.idx et)) [← addrOf a o])

/-- `for (k in from until to) { body(address of element k of block h) }` over elements of
`esz` bytes. -/
def forElems (h fromK toK : Operand) (esz : Nat) (body : Operand → BM Unit) : BM Unit := do
  let k ← fresh (.bv .w64) "k" (mutable := true)
  emit (.mov k fromK)
  let inner ← collect do
    let done ← bin .uge .w64 (.local k) toK
    emit (.brIf done "elems_end")
    let ea ← fresh .ptr "e"
    emit (.addr ea { base := h, index := some (.local k), scale := esz, offset := offData })
    body (.local ea)
    emit (.bin k .add .w64 (.local k) (i64 1))
    emit (.br "elems")
  emit (.block "elems_end" [.loop "elems" inner])

/-- The element type and size of a `Buf` of heap elements. -/
def bufElem (tb : Tables) (t : Ty) : Ty × Nat :=
  match t with
  | .buf e => (e, max 1 (Core.Ty.sizeOf tb.env e))
  | _ => (.unit, 1)

def relFunc (tb : Tables) (t : Ty) : Func :=
  mkFunc (relName (tb.idx t)) [("a", .ptr), ("wl", .ptr)] [] fun
    | [a, wl] =>
      if tb.viaList t then relItem tb a wl (.enm 0 t)
      else if tb.env.isHeapBuf t then do
        -- the handle at `a`: its last reference releases every element, then the block
        let (e, esz) := bufElem tb t
        let h ← ldp a 0
        let rc ← ld h offRc "rc"
        let imm ← bin .uge .w64 rc (i64 immortal)
        emit (.ite imm [.ret []] [])
        let one ← bin .eq .w64 rc (i64 1)
        let last ← collect do
          let len ← ld h offLen "len"
          forElems h (i64 0) len esz fun ea => onItems tb e ea (relItem tb ea wl)
          emit (.hfree h)
        let dec ← collect do st h offRc (← bin .sub .w64 rc (i64 1))
        emit (.ite one last dec)
      else onItems tb t a (relItem tb a wl)
    | _ => pure ()

/-- `clv$helems$i(h, wl)`: release every element of the block `h` of the `Buf` type `i`, whose
last reference is gone, into the worklist (the block itself is the caller's to free). -/
def elemsFunc (tb : Tables) (t : Ty) : Func :=
  mkFunc (elemsName (tb.idx t)) [("h", .ptr), ("wl", .ptr)] [] fun
    | [h, wl] => do
      let (e, esz) := bufElem tb t
      forElems h (i64 0) (← ld h offLen "len") esz fun ea => onItems tb e ea (relItem tb ea wl)
    | _ => pure ()

def shareFunc (tb : Tables) (t : Ty) : Func :=
  mkFunc (shareName (tb.idx t)) [("a", .ptr)] [] fun
    | [a] =>
      -- a `Buf`'s elements are reached through its block: one more reference to it
      if tb.env.isHeapBuf t then do emit (.call .direct [] shareFn [← ldp a 0])
      else onItems tb t a (shareItem tb a)
    | _ => pure ()

def eshareName (i : Nat) : String := s!"clv$eshare${i}"
def edropName (i : Nat) : String := s!"clv$edrop${i}"

/-- `clv$eshare$i(h, from, to)`: a second reference to every heap part of the elements
`from ≤ k < to` of the block `h` of the heap-element `Buf` type `i` (their bytes were just
copied: growth from a shared block, `append`, `copyRange`, `resize`). -/
def eshareFunc (tb : Tables) (t : Ty) : Func :=
  mkFunc (eshareName (tb.idx t)) [("h", .ptr), ("from", .bv .w64), ("to", .bv .w64)] [] fun
    | [h, f, to] => do
      let (e, esz) := bufElem tb t
      forElems h f to esz fun ea => onItems tb e ea (shareItem tb ea)
    | _ => pure ()

/-- `clv$edrop$i(h, from, to)`: drop the elements `from ≤ k < to` of the unique block `h`
(`truncate`, `clear`, a shrinking `resize`). -/
def edropFunc (tb : Tables) (t : Ty) : Func :=
  mkFunc (edropName (tb.idx t)) [("h", .ptr), ("from", .bv .w64), ("to", .bv .w64)] [] fun
    | [h, f, to] => do
      let (e, esz) := bufElem tb t
      let wl ← fresh .ptr "wl"
      emit (.alloca wl 16 16)
      forElems h f to esz fun ea => onItems tb e ea (relItem tb ea (.local wl))
      emit (.call .direct [] drainFn [.local wl])
    | _ => pure ()

def dropFunc' (tb : Tables) (t : Ty) : Func :=
  mkFunc (dropName (tb.idx t)) [("a", .ptr)] [] fun
    | [a] => do
      let wl ← fresh .ptr "wl"
      emit (.alloca wl 16 16)
      emit (.call .direct [] (relName (tb.idx t)) [a, .local wl])
      emit (.call .direct [] drainFn [.local wl])
    | _ => pure ()

/-- `clv$cell$rel(c, wl, id)`: one reference to the block `c`, a cell or a `Buf` (content type
number `id`), is gone: nothing for an immortal block, else the count drops by one, and a
block whose count reaches 0 is pushed on the worklist. -/
def cellRelFunc : Func :=
  mkFunc cellRelFn [("c", .ptr), ("wl", .ptr), ("id", .bv .w64)] [] fun
    | [c, wl, id] => do
      let rc ← ld c offRc "rc"
      let imm ← bin .uge .w64 rc (i64 immortal)
      emit (.ite imm [.ret []] [])
      let one ← bin .eq .w64 rc (i64 1)
      let push ← collect do
        let n ← ld wl 8 "n"
        let nz ← bin .ne .w64 n (i64 0)
        let link ← collect do
          let h ← ldp wl 0
          emit (.store .w64 { base := c, offset := 24 } h)
        emit (.ite nz link [])
        st c offCap id
        emit (.store .w64 { base := wl } c)
        st wl 8 (← bin .add .w64 n (i64 1))
      let dec ← collect do st c offRc (← bin .sub .w64 rc (i64 1))
      emit (.ite one push dec)
    | _ => pure ()

/-- `clv$cells$drain(wl)`: release and free every block on the worklist (and those their
contents push), one at a time. -/
def drainFunc (tb : Tables) : Func :=
  mkFunc drainFn [("wl", .ptr)] [] fun
    | [wl] => do
      let body ← collect do
        let n ← ld wl 8 "n"
        let z ← bin .eq .w64 n (i64 0)
        emit (.brIf z "drain_end")
        let c ← ldp wl 0
        let n1 ← bin .sub .w64 n (i64 1)
        st wl 8 n1
        let nz ← bin .ne .w64 n1 (i64 0)
        let pop ← collect do
          let h ← ldp c 24
          emit (.store .w64 { base := wl } h)
        emit (.ite nz pop [])
        let id ← ld c offCap "id"
        let data ← if tb.cells.isEmpty then pure c else addrOf c offData
        -- what releases the contents of each kind of block: a cell's value, a `Buf`'s elements
        let kinds : List Inst :=
          tb.cells.map (fun ct => .call .direct [] (relName (tb.idx ct)) [data, wl]) ++
            tb.listed.map fun bt => .call .direct [] (elemsName (tb.idx bt)) [c, wl]
        let rec chain : List (Inst × Nat) → BM (List Inst)
          | [] => pure []
          | [(rel, _)] => pure [rel]
          | (rel, k) :: rest => do
            let isK ← bin .eq .w64 id (i64 k)
            let other ← chain rest
            pure [.ite isK [rel] other]
        (← chain kinds.zipIdx).forM emit
        emit (.hfree c)
        emit (.br "drain")
      emit (.block "drain_end" [.loop "drain" body])
    | _ => pure ()

/-! ## Shared cells of payload-free variants

A boxed field whose value is a variant without fields (`Leaf`, `Nil`) needs no block of its
own: the value is its tag and zeros (SPEC-v3 §1.3), the same every time, and a cell's
contents are never written (§1.7 D4: payloads are `val`). So for each such variant of a cell
type that is an enum, the module has one immortal cell `clv$nil$<cell>$<variant>` (a data
segment: the 32-byte header with `rc = 2^62`, then the value), and building a boxed field
stores its address when the field's tag is that variant's, instead of `halloc`. Sharing,
releasing and reading an immortal cell work as for any cell (`clv$cell$rel` and
`clv$buf$share` leave it alone), so only the accounting differs: such a field costs
nothing (SPEC-v3 §2.4). -/

def nilSegName (cell v : Nat) : String := s!"clv$nil${cell}${v}"

/-- The payload-free variants of the cell type `ct` with their tags and shared cells. -/
def nilCells (tb : Tables) (ct : Ty) : List (Nat × String) :=
  match tb.cells.idxOf? ct, tb.env.enumDef? ct with
  | some id, some d =>
    d.variants.zipIdx.filterMap fun (vd, k) =>
      if vd.fields.isEmpty then some (vd.discr, nilSegName id k) else none
  | _, _ => []

/-- The data segments of those shared cells. -/
def nilDatas (tb : Tables) : List DataSeg :=
  tb.cells.zipIdx.flatMap fun (ct, id) =>
    match tb.env.enumDef? ct with
    | some d =>
      let size := Core.Ty.sizeOf tb.env ct
      let tw := d.tagWidth.bytes
      d.variants.zipIdx.filterMap fun (vd, k) =>
        if vd.fields.isEmpty then
          let tag := (List.range size).map fun i =>
            if i < tw then UInt8.ofNat ((vd.discr >>> (8 * i)) % 256) else 0
          some { name := nilSegName id k, bytes := immortalHeader 0 ++ tag.toArray, align := 16 }
        else none
    | none => []

/-- Every function of this module for the types of `tb`. -/
def funcs (tb : Tables) : List Func :=
  tb.heap.flatMap (fun t => [relFunc tb t, shareFunc tb t, dropFunc' tb t] ++
      (if tb.env.isHeapBuf t then [eshareFunc tb t, edropFunc tb t] else []) ++
      (if tb.viaList t then [elemsFunc tb t] else [])) ++
    [cellRelFunc, drainFunc tb]

end Clever.Flow.HeapEnum
