import Clever.Flow.IR
import Std.Data.HashMap

/-!
# Clever.Flow.ParThunk — the thunk of a `par for` (SPEC-v1 §10.4)

Owner: Safety/Parallel. `Lower` lowers the loop of a `par for` once, inside the enclosing
function, as code that runs the indices `lo .. hi-1`. `build` then moves that code into a
function of its own,

    f$thunkK(ctx : ptr, lo : bv 64, hi : bv 64)

by closure conversion at the Flow level: every local of the enclosing function the loop
mentions is a *capture*. The enclosing function stores the captures into a context block
(`layout`); the thunk loads them back at entry, into temps, and runs the loop. `Inst.par
thunk ctx count` then means `thunk(ctx, 0, count)`, and a backend with a runtime may call
the thunk on any partition of `0 .. count` instead.

Captures are copied by value. A pointer capture is the address, so the thunk reads and
writes the caller's memory; a scalar slot (`var`) is captured as its value at the `par
for`, which is its value for the whole loop because the body may not assign an outer
variable (`Core/ParOutline.lean` rejects that; `build` fails if moved code writes an outer
local, so a checker bug cannot become a miscompilation).

Working on Flow keeps this independent of what the loop body is: the chunk addresses, the
call of the outlined body and anything Lower emits around them are moved as they are.
-/

namespace Clever.Flow.ParThunk

/-- The locals an instruction list reads or writes. -/
partial def localsOf (xs : List Inst) : List LocalId := xs.flatMap fun i =>
  let op : Operand → List LocalId := fun | .local n => [n] | _ => []
  let ad (a : Addr) : List LocalId := op a.base ++ (a.index.map op).getD []
  match i with
  | .bin d _ _ a b => d :: op a ++ op b
  | .not d _ a | .zext d _ _ a | .trunc d _ _ a | .sext d _ _ a | .mov d a => d :: op a
  | .select d _ c a b => d :: op c ++ op a ++ op b
  | .alloca d .. | .dataAddr d .. => [d]
  | .addr d a | .load d _ a | .vload d _ _ a => d :: ad a
  | .store _ a v | .vstore _ _ a v => ad a ++ op v
  | .memcpy a b _ => ad a ++ ad b
  | .memset a .. => ad a
  | .prim ds _ vs => ds ++ vs.flatMap op
  | .assume c _ => op c
  | .par _ c n => op c ++ op n
  | .copyBytes a b n => ad a ++ ad b ++ op n
  | .fillBytes a b n => ad a ++ op b ++ op n
  | .halloc d n _ => d :: op n
  | .hfree p | .arenaExit p => op p
  | .arenaEnter d => [d]
  | .hrealloc d p n => d :: (p.map op).getD [] ++ op n
  | .call _ ds _ vs => ds ++ vs.flatMap op
  | .block _ b | .loop _ b => localsOf b
  | .ite c t e => op c ++ localsOf t ++ localsOf e
  | .switch s _ as d => op s ++ as.flatMap (localsOf ·.2) ++ localsOf d
  | .brIf c _ => op c
  | .ret vs => vs.flatMap op
  | .br _ | .trap .. => []

/-- The locals an instruction list writes. -/
partial def writesOf (xs : List Inst) : List LocalId := xs.flatMap fun i =>
  match i with
  | .bin d .. | .not d .. | .zext d .. | .trunc d .. | .sext d .. | .select d .. | .mov d ..
  | .alloca d .. | .dataAddr d .. | .addr d .. | .load d .. | .vload d .. | .halloc d .. | .hrealloc d .. | .arenaEnter d => [d]
  | .call _ ds .. | .prim ds .. => ds
  | .block _ b | .loop _ b => writesOf b
  | .ite _ t e => writesOf t ++ writesOf e
  | .switch _ _ as d => as.flatMap (writesOf ·.2) ++ writesOf d
  | _ => []

/-- Rename every local. -/
partial def rename (id : LocalId → LocalId) (xs : List Inst) : List Inst := xs.map fun i =>
  let op : Operand → Operand := fun | .local n => .local (id n) | o => o
  let ad (a : Addr) : Addr := { a with base := op a.base, index := a.index.map op }
  match i with
  | .bin d k w a b => .bin (id d) k w (op a) (op b)
  | .not d w a => .not (id d) w (op a)
  | .zext d a b v => .zext (id d) a b (op v)
  | .trunc d a b v => .trunc (id d) a b (op v)
  | .sext d a b v => .sext (id d) a b (op v)
  | .select d ty c a b => .select (id d) ty (op c) (op a) (op b)
  | .mov d v => .mov (id d) (op v)
  | .alloca d n a => .alloca (id d) n a
  | .dataAddr d s => .dataAddr (id d) s
  | .addr d a => .addr (id d) (ad a)
  | .load d w a => .load (id d) w (ad a)
  | .store w a v => .store w (ad a) (op v)
  | .memcpy a b n => .memcpy (ad a) (ad b) n
  | .memset a b n => .memset (ad a) b n
  | .prim ds p vs => .prim (ds.map id) p (vs.map op)
  | .vload d l n a => .vload (id d) l n (ad a)
  | .vstore l n a v => .vstore l n (ad a) (op v)
  | .assume c o => .assume (op c) o
  | .par f c n => .par f (op c) (op n)
  | .copyBytes a b n => .copyBytes (ad a) (ad b) (op n)
  | .fillBytes a b n => .fillBytes (ad a) (op b) (op n)
  | .halloc d n a => .halloc (id d) (op n) a
  | .hfree p => .hfree (op p)
  | .arenaEnter d => .arenaEnter (id d)
  | .arenaExit a => .arenaExit (op a)
  | .hrealloc d p n => .hrealloc (id d) (p.map op) (op n)
  | .call k ds f vs => .call k (ds.map id) f (vs.map op)
  | .block l b => .block l (rename id b)
  | .loop l b => .loop l (rename id b)
  | .ite c t e => .ite (op c) (rename id t) (rename id e)
  | .switch s w as d => .switch (op s) w (as.map fun (ks, b) => (ks, rename id b)) (rename id d)
  | .br l => .br l
  | .brIf c l => .brIf (op c) l
  | .ret vs => .ret (vs.map op)
  | .trap r k => .trap r k

/-- Bytes a capture of type `t` takes in the context block: a multiple of 8, so every slot
is 8-byte aligned (accesses need no alignment anyway). A pointer is one 8-byte slot. -/
def slotSize : VTy → Nat
  | .bv .w128 => 16
  | .bv _ | .ptr => 8
  | .vec l n => (l.bytes * n + 7) / 8 * 8

/-- Offsets of the captures in the context block, and its size. -/
def layout (caps : List Local) : List (Local × Nat) × Nat :=
  caps.foldl (fun (acc, off) l => (acc ++ [(l, off)], off + slotSize l.ty)) ([], 0)

/-- Store (`toCtx = true`) or load the capture `l`, held in local `id`, at `ctx + off`. -/
def access (toCtx : Bool) (ctx : Operand) (l : Local) (id : LocalId) (off : Nat) : Inst :=
  let a : Addr := { base := ctx, offset := off }
  match l.ty, toCtx with
  | .bv w, true => .store w a (.local id)
  | .bv w, false => .load id w a
  | .ptr, true => .store .w64 a (.local id)
  | .ptr, false => .load id .w64 a
  | .vec lane n, true => .vstore lane n a (.local id)
  | .vec lane n, false => .vload id lane n a

/-- The result of `build`. -/
structure Thunk where
  func : Func
  /-- Instructions for the enclosing function: store every capture into the context block
  `ctx` (a pointer to `size` writable bytes). -/
  pack : Operand → List Inst
  /-- Size of the context block in bytes (at least 8, so the block always exists). -/
  size : Nat

/-- Move loop code out of its function.

* `locals`: all locals at the end of lowering the loop; ids `< outer` belong to the
  enclosing function, the rest were created for the loop.
* `lo`, `hi` (`≥ outer`, `bv 64`): the index range the code runs.
* `pro`: allocas and data addresses created while lowering the loop (they move too).
* `body`: the loop.

The thunk's locals: 0 `ctx`, 1 `lo`, 2 `hi`, then the captures, then the moved locals. -/
def build (name : String) (locals : Array Local) (outer : Nat) (lo hi : LocalId)
    (pro body : List Inst) : Except String Thunk := do
  let code := pro ++ body
  if let some w := (writesOf code).find? (· < outer) then
    let n := (locals[w]?.map (·.name)).getD "?"
    throw s!"Lower: `par for` thunk {name}: the loop writes the outer local `{n}` (id {w})"
  let capIds := ((localsOf code).filter (· < outer)).eraseDups
  let caps := capIds.filterMap fun id => locals[id]?
  unless caps.length == capIds.length do
    throw s!"Lower: `par for` thunk {name}: unknown outer local"
  let (slots, size) := layout caps
  let moved := (locals.toList.drop outer).filter fun l => l.id != lo && l.id != hi
  let base := 3 + caps.length
  let mut map : Std.HashMap LocalId LocalId := {}
  map := (map.insert lo 1).insert hi 2
  let mut k := 0
  for l in caps do
    map := map.insert l.id (3 + k)
    k := k + 1
  k := 0
  for l in moved do
    map := map.insert l.id (base + k)
    k := k + 1
  let id (n : LocalId) : LocalId := map.getD n n
  let thunkLocals : List Local :=
    [{ id := 0, name := "ctx", ty := .ptr }, { id := 1, name := "lo", ty := .bv .w64 },
     { id := 2, name := "hi", ty := .bv .w64 }] ++
    -- a capture is a temp of the thunk: written once, by the load below
    caps.map (fun l => { l with id := id l.id, mutable := false }) ++
    moved.map (fun l => { l with id := id l.id })
  let unpack := slots.map fun (l, off) => access false (.local 0) l (id l.id) off
  let func : Func := {
    name, params := [0, 1, 2], results := [], locals := thunkLocals
    body := rename id pro ++ unpack ++ rename id body }
  pure { func, size := max size 8
         pack := fun ctx => slots.map fun (l, off) => access true ctx l l.id off }

end Clever.Flow.ParThunk
