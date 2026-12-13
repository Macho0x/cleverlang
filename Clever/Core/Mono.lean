import Clever.Core.Core
import Clever.Core.Walk

/-!
# Clever.Core.Mono — monomorphisation (SPEC-v3 §3.2)

Owner: `poly`.

Elab checks a generic function once, with its type parameters as `Ty.tvar`s, and names each
use by its instance: a call of `fun <T> f(..)` with `T = U64` is the call of `f<U64>`, and
inside a generic body a call of `g` with `T` is the call of `g<T>`. `Program.instances`
maps every such name to its generic and its type arguments.

`run` starts from the instances used by monomorphic code (functions, laws, constants) and
copies each generic body with its type arguments substituted, renaming the instance calls
inside it (`g<T>` in `f` becomes `g<U64>` in `f<U64>`) and queueing those instances in turn.
The result has only monomorphic functions in `funcs`; the generics stay in
`Program.generics` for the Lean model. Flow, C and wasm never see a type parameter.

Termination: a chain of instances of one generic whose type arguments grow strictly three
times in a row is polymorphic recursion (it would never stop); it is an error showing the
chain. More than `maxInstances` instances is an error too.
-/

namespace Clever.Core.Mono

open Clever

/-- The cap on the number of instances (SPEC-v3 §3.2). -/
def maxInstances : Nat := 10000

/-- The name of the instance of `g` at `args`: `g<U64, Array<U8, 4>>`. -/
def instName (g : String) (args : List Ty) : String :=
  s!"{g}<{", ".intercalate (args.map toString)}>"

/-! ## Rewriting types and callees in Core -/

mutual
partial def mapExprX (ft : Ty → Ty) (fc : String → String) (fx : Expr → Expr) (e : Expr) : Expr :=
  fx <| match e with
  | .lit t n => .lit (ft t) n
  | .boolLit t b => .boolLit (ft t) b
  | .unit t => .unit (ft t)
  | .var t n m => .var (ft t) n m
  | .const t n => .const (ft t) n
  | .unary t op a => .unary (ft t) op (mapExprX ft fc fx a)
  | .binary t p op a b => .binary (ft t) p op (mapExprX ft fc fx a) (mapExprX ft fc fx b)
  | .cast t k a => .cast (ft t) k (mapExprX ft fc fx a)
  | .intrinsic t op as => .intrinsic (ft t) op (as.map (mapExprX ft fc fx))
  | .call t p c as => .call (ft t) p (fc c) (as.map (mapArgX ft fc fx))
  | .field t r rn n i =>
    -- a field of a generic record names the generic until its instance exists (§3.2)
    let r' := mapExprX ft fc fx r
    .field (ft t) r' (match r'.ty with | .record m => m | _ => rn) n i
  | .index t p a i c => .index (ft t) p (mapExprX ft fc fx a) (mapExprX ft fc fx i) c
  | .record t n fs =>
    let t' := ft t
    .record t' (match t' with | .record m => m | _ => n) (fs.map (mapExprX ft fc fx))
  | .arrayLit t es => .arrayLit (ft t) (es.map (mapExprX ft fc fx))
  | .arrayRepeat t e n => .arrayRepeat (ft t) (mapExprX ft fc fx e) n
  | .ite t c a b => .ite (ft t) (mapExprX ft fc fx c) (mapExprX ft fc fx a) (mapExprX ft fc fx b)
  | .block t ss r => .block (ft t) (ss.map (mapStmtX ft fc fx)) (mapExprX ft fc fx r)
  | .unreachable t => .unreachable (ft t)
  | .prim t p as => .prim (ft t) p (as.map (mapExprX ft fc fx))
  | .tuple t es => .tuple (ft t) (es.map (mapExprX ft fc fx))
  | .ofPlace t pl => .ofPlace (ft t) (mapPlaceX ft fc fx pl)
  | .sliceOp t p op ps as c =>
    let op := match op with
      | .plainTy u => .plainTy (ft u)
      | .wordTy u => .wordTy (ft u)
      | o => o
    .sliceOp (ft t) p op (ps.map (mapPlaceX ft fc fx)) (as.map (mapExprX ft fc fx)) c
  | .construct t v as => .construct (ft t) v (as.map (mapExprX ft fc fx))
  | .cases t sc arms d =>
    .cases (ft t) (mapExprX ft fc fx sc) (arms.map fun | .mk vs b => .mk vs (mapExprX ft fc fx b))
      (d.map (mapExprX ft fc fx))
  | .variantField t e v k => .variantField (ft t) (mapExprX ft fc fx e) v k
  | .unwrapFail t p => .unwrapFail (ft t) p

partial def mapArgX (ft : Ty → Ty) (fc : String → String) (fx : Expr → Expr) : CallArg → CallArg
  | .val e => .val (mapExprX ft fc fx e)
  | .ref p => .ref (mapPlaceX ft fc fx p)
  | .refMut p => .refMut (mapPlaceX ft fc fx p)
  | .refTemp e => .refTemp (mapExprX ft fc fx e)

partial def mapPlaceX (ft : Ty → Ty) (fc : String → String) (fx : Expr → Expr) : Place → Place
  | .var t n m => .var (ft t) n m
  | .const t n => .const (ft t) n
  | .index t p b i c => .index (ft t) p (mapPlaceX ft fc fx b) (mapExprX ft fc fx i) c
  | .field t b rn n i =>
    let b' := mapPlaceX ft fc fx b
    .field (ft t) b' (match b'.ty with | .record m => m | _ => rn) n i
  | .sub t p b o n c => .sub (ft t) p (mapPlaceX ft fc fx b) (mapExprX ft fc fx o) (mapExprX ft fc fx n) c
  | .records t p b o n c => .records (ft t) p (mapPlaceX ft fc fx b) (mapExprX ft fc fx o) (mapExprX ft fc fx n) c
  | .variantField t b v k => .variantField (ft t) (mapPlaceX ft fc fx b) v k

partial def mapStmtX (ft : Ty → Ty) (fc : String → String) (fx : Expr → Expr) : Stmt → Stmt
  | .let p n t m e => .let p n (ft t) m (mapExprX ft fc fx e)
  | .assign p pl e => .assign p (mapPlaceX ft fc fx pl) (mapExprX ft fc fx e)
  | .forRange p v w lo hi b => .forRange p v w (mapExprX ft fc fx lo) (mapExprX ft fc fx hi) (b.map (mapStmtX ft fc fx))
  | .ret p e => .ret p (mapExprX ft fc fx e)
  | .expr p e => .expr p (mapExprX ft fc fx e)
  | .letTuple p ns e => .letTuple p (ns.map fun (n, t) => (n, ft t)) (mapExprX ft fc fx e)
  | .forChunks p par i srcs b =>
    .forChunks p par i (srcs.map fun | .mk n src el k m => .mk n (mapPlaceX ft fc fx src) (ft el) k m)
      (b.map (mapStmtX ft fc fx))
  | .while p c m b => .while p (mapExprX ft fc fx c) (m.map (mapExprX ft fc fx)) (b.map (mapStmtX ft fc fx))
  | .brk p => .brk p
end

/-- `mapExprX` without a rewrite of the nodes. -/
def mapExpr (ft : Ty → Ty) (fc : String → String) : Expr → Expr := mapExprX ft fc id

/-- Rewrite every type and callee of a function (its signature, body, contracts, measure). -/
def mapFunc (ft : Ty → Ty) (fc : String → String) (f : Func) (fx : Expr → Expr := id) : Func :=
  { f with
    params := f.params.map fun q => { q with ty := ft q.ty }
    ret := ft f.ret
    body := f.body.map (mapExprX ft fc fx)
    requires := f.requires.map fun r => { r with clause := mapExprX ft fc fx r.clause }
    ensures := f.ensures.map fun e => { e with claim := mapExprX ft fc fx e.claim }
    loopInvs := f.loopInvs.map fun e => { e with claim := mapExprX ft fc fx e.claim }
    decreases := f.decreases.map (mapExprX ft fc fx) }


/-- Does a `Buf` element type contain a `Slice` or `Unit` anywhere? -/
partial def hasBadBufInner? : Ty → Option Ty
  | t@(.slice _) | t@(.unit) => some t
  | .array e _ | .buf e => hasBadBufInner? e
  | .tuple ts | .adt _ ts => ts.findSome? hasBadBufInner?
  | _ => none

/-- The element type of a `Buf` inside `t` that is invalid (`Slice` or `Unit`, directly
or nested inside an element type), if any (generic code may write `Buf<T>`; an instance
must not put a slice or `Unit` inside a `Buf`). -/
partial def badBufElem? : Ty → Option Ty
  | .buf e => hasBadBufInner? e
  | .array e _ | .slice e => badBufElem? e
  | .tuple ts | .adt _ ts => ts.findSome? badBufElem?
  | _ => none

/-! ## Inference support: first-order matching (§3.3) -/

/-- Match the parameter type `pat` (which may mention the type parameters `vars`) against the
argument type `t`, extending `σ`: a parameter not yet fixed is fixed by its first occurrence,
later occurrences must be equal. `none` on a mismatch. No subtyping, no conversion. -/
partial def matchTy (vars : List String) (σ : List (String × Ty)) (pat t : Ty) :
    Option (List (String × Ty)) :=
  match pat, t with
  | .tvar n, _ =>
    if !vars.contains n then (if pat == t then some σ else none)
    else match σ.lookup n with
      | some u => if u == t then some σ else none
      | none => some (σ ++ [(n, t)])
  | .array e n, .array e' n' => if n == n' then matchTy vars σ e e' else none
  | .slice e, .slice e' => matchTy vars σ e e'
  | .buf e, .buf e' => matchTy vars σ e e'
  | .adt n as, .adt n' bs =>
    if n != n' || as.length != bs.length then none
    else (as.zip bs).foldlM (fun σ (a, b) => matchTy vars σ a b) σ
  | .tuple ts, .tuple us =>
    if ts.length != us.length then none
    else (ts.zip us).foldlM (fun σ (a, b) => matchTy vars σ a b) σ
  | a, b => if a == b then some σ else none

/-! ## The pass -/

/-- Calls in a function's code (body, contracts, measure). -/
def funcCalls (f : Func) : List String :=
  (f.codeExprs ++ f.decreases).flatMap Expr.callees

/-- Monomorphise `p`: `p.funcs` holds the monomorphic functions as elaborated (their calls
already name instances), `p.generics` the generic ones, `p.instances` every instance name
used. Errors are `"line:col: message"`. -/
partial def run (p : Program) : Except String Program := do
  if p.generics.isEmpty then return p
  let table := p.instances
  -- roots: instances named by monomorphic code
  let monoExprs := p.funcs.flatMap (fun f => f.codeExprs ++ f.decreases) ++
    p.laws.map (·.claim) ++ p.consts.map (·.init) ++
    p.ctFuncs.flatMap fun (_, f) => f.codeExprs
  let isInst (c : String) : Bool := (table.find? (·.1 == c)).isSome
  let roots := (monoExprs.flatMap Expr.callees).filter isInst |>.eraseDups
  -- SPEC-v3 §3.4: every impl's default methods it does not override (the Lean model's
  -- instance needs all methods)
  let defaults : List (String × String × List Ty) := p.impls.flatMap fun (tr, h) =>
    (((p.traits.lookup tr).getD []).filter (·.2)).filterMap fun (m, _) =>
      let n := instName s!"{tr}.{m}" [h]
      if p.funcs.any (·.name == n) then none else some (n, s!"{tr}.{m}", [h])
  -- worklist of (instance, generic, arguments, chain of instances that led to it)
  let mut todo : List (String × String × List Ty × List (String × String × List Ty)) :=
    roots.filterMap (fun r => (table.find? (·.1 == r)).map fun (_, g, args) => (r, g, args, [])) ++
    defaults.map fun (n, g, args) => (n, g, args, [])
  let mut done : List String := []
  let mut out : Array Func := #[]
  while !todo.isEmpty do
    let (n, g, args, chain) := todo.head!
    todo := todo.tail!
    if done.contains n then continue
    done := n :: done
    -- an impl's own method (SPEC-v3 §3.4): already a function of the program
    if p.funcs.any (·.name == n) then continue
    if done.length > maxInstances then
      throw s!"more than {maxInstances} generic instances (SPEC-v3 §3.2); the last: {n}"
    if args.any Ty.hasTvar then
      throw s!"Mono: internal error: instance `{n}` of monomorphic code mentions a type parameter"
    -- a trait method at a type whose impl is generic (SPEC-v3 §3.4): the impl's generic
    -- method, at the arguments its head matches
    -- A trait method with type parameters of its own (SPEC-v3 §17.11) has them after
    -- `This`: the impl's method is generic in them (after a generic impl's own).
    let isTraitM := p.traits.any fun (tr, ms) => ms.any fun (m, _) => g == s!"{tr}.{m}"
    let viaImpl : Option (Func × List (String × Ty)) := match args with
      | h :: rest => (if rest.isEmpty then none else
          if !isTraitM then none else
          (p.generics.find? (·.name == s!"{g}<{toString h}>")).bind fun f =>
            if f.tparams.length == rest.length then some (f, f.tparams.zip rest) else none) <|>
        p.genericImpls.findSome? fun (tr, pat, tps, _) =>
          match matchTy tps [] pat h with
          | some σ =>
            if g.startsWith (tr ++ ".") then
              (p.generics.find? (·.name == s!"{g}<{toString pat}>")).bind fun f =>
                let more := f.tparams.drop tps.length
                if more.length == rest.length then some (f, σ ++ more.zip rest) else none
            else none
          | none => none
      | _ => none
    let some gf := (viaImpl.map (·.1)) <|> p.generics.find? (·.name == g)
      | throw s!"Mono: internal error: unknown generic function `{g}`"
    -- polymorphic recursion: an ancestor instance of the same generic with smaller arguments
    let total (as : List Ty) : Nat := (as.map Ty.size).foldl (· + ·) 0
    -- (two ancestors of the same generic with strictly growing arguments: a chain that
    -- grows a type, not a call of the generic at a fixed larger type)
    let same := chain.filter (·.2.1 == g)
    let growing := same.zip (same.drop 1) |>.find? fun ((_, _, a1), (_, _, a2)) =>
      total a1 < total a2 && total a2 < total args
    if let some ((anc, _, _), _) := growing then
      let shown := " → ".intercalate (((chain.map (·.1)).dropWhile (· != anc) ++ [n]).map fun c => s!"`{c}`")
      throw (gf.pos.errorAt s!"polymorphic recursion: the instances of `{g}` grow without end ({shown}); a generic function may call itself only at its own type parameters")
    if gf.body.isNone then
      throw s!"Mono: internal error: `{n}` needs an impl's `{g}` and there is none"
    let σ := match viaImpl with
      | some (_, σ') => σ'
      | none => gf.tparams.zip args
    let rename (c : String) : String :=
      match table.find? (·.1 == c) with
      | some (_, h, hargs) => instName h (hargs.map (Ty.subst σ))
      | none => c
    let inst := mapFunc (Ty.subst σ) rename gf
    let instOf := match viaImpl with
      | some (f, σ') => (f.name, f.tparams.map fun v => (σ'.lookup v).getD (.tvar v))
      | none => (g, args)
    -- `Buf<T>` in generic code (SPEC-v3 §2.2): its instances hold scalar elements only
    let tys := inst.ret :: inst.params.map (·.ty) ++
      (inst.body.map fun b => foldExpr (fun acc e => e.ty :: acc) [] b).getD []
    if let some e := tys.findSome? badBufElem? then
      throw (gf.pos.errorAt s!"not implemented yet: `Buf<{e}>` (elements of type Bool, U8..U128, I8..I128, F32 or F64), in the instance `{n}`")
    out := out.push { inst with name := n, origin := gf.origin, tparams := [], instOf := some instOf, recGroup := [],
                                bounds := [] }
    for c in funcCalls gf do
      if let some (_, h, hargs) := table.find? (·.1 == c) then
        let hargs' := hargs.map (Ty.subst σ)
        let cn := instName h hargs'
        if !done.contains cn then todo := todo ++ [(cn, h, hargs', chain ++ [(n, g, args)])]
  -- the instances' own names and arguments, for the Lean model
  let more := out.toList.filterMap (fun f => f.instOf.map fun (g, args) => (f.name, g, args)) ++
    p.impls.flatMap fun (tr, h) => ((p.traits.lookup tr).getD []).map fun (m, _) =>
      (instName s!"{tr}.{m}" [h], s!"{tr}.{m}", [h])
  let instances := table ++ more.filter fun (n, _) => !(table.any (·.1 == n))
  return { p with funcs := p.funcs ++ out.toList, instances }

/-! ## Generic types (SPEC-v3 §3.2, stage P2)

After the functions are monomorphised, every use of a generic `data`/`enum` at concrete type
arguments, `Ty.adt "Pair" [U32, U64]`, becomes its instance: the record
`Ty.record "Pair<U32, U64>"` or the enum `Ty.adt "E<U32>" []`, whose `DataDef` (the generic's
fields with the arguments substituted, `instOf` set) is added to `datas`. Record
constructions and field reads take the instance's name. The generic definitions stay in
`datas` (with their `tparams`) for the Lean model and the generic functions; nothing after
Mono reads them. -/

/-- The generic types of a program, by name. -/
def genericDatas (p : Program) : List DataDef := p.datas.filter (!·.tparams.isEmpty)

/-- A use of a generic type at concrete arguments ↦ its instance type (bottom up). -/
partial def instTy (gs : List DataDef) : Ty → Ty
  | .array e n => .array (instTy gs e) n
  | .slice e => .slice (instTy gs e)
  | .buf e => .buf (instTy gs e)
  | .tuple ts => .tuple (ts.map (instTy gs))
  | .adt n as =>
    let as' := as.map (instTy gs)
    match gs.find? (·.name == n) with
    | some d =>
      if as.any Ty.hasTvar then .adt n as'
      else if d.isEnum then .adt (instName n as) [] else .record (instName n as)
    | none => .adt n as'
  | t => t

/-- The concrete uses of generic types inside `t`, innermost first. -/
partial def genericUses (gs : List DataDef) : Ty → List (String × List Ty)
  | .array e _ | .slice e | .buf e => genericUses gs e
  | .tuple ts => ts.flatMap (genericUses gs)
  | .adt n as =>
    let inner := as.flatMap (genericUses gs)
    if gs.any (·.name == n) && !as.any Ty.hasTvar then inner ++ [(n, as)] else inner
  | _ => []

/-- Every type of a function's code: expression types, `let` types, parameters, result. -/
def funcTys (f : Func) : List Ty :=
  let fromE := fun (acc : List Ty) (e : Expr) =>
    let acc := e.ty :: acc
    match e with
    | .block _ ss _ => ss.foldl (fun acc s => match s with
        | .let _ _ t _ _ => t :: acc
        | _ => acc) acc
    -- the type `isPlain<T>()` asks about (its instance must exist to be looked at)
    | .sliceOp _ _ (.plainTy u) .. => u :: acc
    | .sliceOp _ _ (.wordTy u) .. => u :: acc
    | _ => acc
  f.params.map (·.ty) ++ [f.ret] ++ (f.codeExprs ++ f.decreases).foldl (foldExpr fromE) []

/-- A value of type `t` (before Mono) with its records and enums renamed to the instances. -/
partial def instValue (gs : List DataDef) (env : RecordEnv) (t : Ty) (v : Value) : Value :=
  match v, t with
  | .array e xs, _ => .array (instTy gs e) (xs.map (instValue gs env e))
  | .record n fs, _ =>
    let fts := match env.genericRecord? t with
      | some d => d.fields.map (·.ty)
      | none => ((env.find? n).map fun d => d.fields.map (·.ty)).getD []
    let n' := match instTy gs t with | .record m => m | _ => n
    .record n' ((fs.zip (fts ++ List.replicate fs.length .unit)).map fun (x, ft) => instValue gs env ft x)
  | .variant _ vn fs, _ =>
    let fts := match env.enumDef? t with
      | some d => match d.variant? vn with
        | some (_, vd) => vd.fields.map (·.ty)
        | none => []
      | none => []
    .variant (instTy gs t) vn
      ((fs.zip (fts ++ List.replicate fs.length .unit)).map fun (x, ft) => instValue gs env ft x)
  | .buf e xs, _ => .buf (instTy gs e) xs
  | .slice e xs, _ => .slice (instTy gs e) xs
  | v, _ => v

/-- Replace every use of a generic type at concrete arguments by its instance (see above). -/
partial def runData (p : Program) : Except String Program := do
  let gs := genericDatas p
  if gs.isEmpty then return p
  let env : RecordEnv := p.datas
  -- the instances needed: every concrete use in the program, and the uses inside the
  -- instances' own fields
  let progTys := p.funcs.flatMap funcTys ++ p.consts.map (·.ty) ++
    p.consts.flatMap (fun c => foldExpr (fun acc e => e.ty :: acc) [] c.init) ++
    p.laws.flatMap (fun l => l.params.map (·.ty) ++ foldExpr (fun acc e => e.ty :: acc) [] l.claim) ++
    p.ctFuncs.flatMap (fun (_, f) => funcTys f) ++
    (p.datas.filter (·.tparams.isEmpty)).flatMap fun d =>
      (d.fields ++ d.variants.flatMap (·.fields)).map (·.ty)
  let mut todo : List (String × List Ty) := progTys.flatMap (genericUses gs)
  let mut made : List String := []
  let mut out : Array DataDef := #[]
  while !todo.isEmpty do
    let (g, args) := todo.head!
    todo := todo.tail!
    let n := instName g args
    if made.contains n then continue
    made := n :: made
    if made.length > maxInstances then
      throw s!"more than {maxInstances} generic instances (SPEC-v3 §3.2); the last: {n}"
    let some d := gs.find? (·.name == g) | continue
    let di := d.instantiate args
    let fieldTys := (di.fields ++ di.variants.flatMap (·.fields)).map (·.ty)
    todo := todo ++ fieldTys.flatMap (genericUses gs)
    let fix (f : FieldDef) : FieldDef := { f with ty := instTy gs f.ty }
    out := out.push { di with name := n, tparams := [], instOf := some (g, args),
                              fields := di.fields.map fix,
                              variants := di.variants.map fun v => { v with fields := v.fields.map fix } }
  let ft := instTy gs
  let fixD (d : DataDef) : DataDef :=
    if !d.tparams.isEmpty then d else
    let fix (f : FieldDef) : FieldDef := { f with ty := ft f.ty }
    { d with fields := d.fields.map fix,
             variants := d.variants.map fun v => { v with fields := v.fields.map fix } }
  return { p with
    datas := p.datas.map fixD ++ out.toList
    funcs := p.funcs.map (mapFunc ft id)
    consts := p.consts.map fun c =>
      { c with ty := ft c.ty, init := mapExpr ft id c.init, value := instValue gs env c.ty c.value }
    laws := p.laws.map fun l =>
      { l with params := l.params.map (fun q => { q with ty := ft q.ty }), claim := mapExpr ft id l.claim }
    ctFuncs := p.ctFuncs.map fun (n, f) => (n, mapFunc ft id f) }

/-! ## `isPlain<T>()` (SPEC-v3 §3.2)

A generic body may ask whether its type parameter holds no heap value and choose how it moves
elements (one copy of the bytes, or a swap that changes no reference count). The question is
answered here, per instance, once every type is concrete: `SliceOp.plainTy t` becomes the
literal `plainTy t` (and a `!` of a literal the literal). The `if` stays, so an instance has
the shape of its generic; Lower compiles only the branch a literal condition takes. The Lean
model keeps the question in the generic definition (`ElemPlain.plain T`, instances by the
type's structure) and each instance's `.mono` theorem proves the answer given here equal to
the model's (§3.8). -/

/-- The answer of `isPlain<t>()` for a concrete type of `env`, by the type's structure:
scalars are plain, a `Buf` (so `Bytes`, `String`), `Map`, `Set` and a slice are not, an
array and a tuple are when their elements are, a record when every field is, an enum
(`Option` and `Result` among them) when no field is boxed and every field of every variant
is plain. Never plain when `holdsHeap` says the type holds a heap value. -/
partial def plainTy (env : RecordEnv) (t : Ty) : Bool :=
  !env.holdsHeap t && go t
where
  go : Ty → Bool
    | .bool | .uint _ | .sint _ | .float .. | .unit | .rawPtr | .vec .. => true
    | .buf _ | .str | .slice _ | .tvar _ => false
    | .array e _ => go e
    | .tuple ts => ts.all go
    | .record n => match env.find? n with
      | some d => !d.isEnum && d.fields.all fun f => !f.boxed && go f.ty
      | none => false
    | t@(.adt ..) =>
      if t.isHeap then false else
      match env.enumDef? t with
      | some d =>
        let fs := d.variants.flatMap (·.fields)
        !fs.any (·.boxed) && fs.all fun f => go f.ty
      | none => false

/-- The answer of `isWord<t>()` for a concrete type (SPEC-v3 §3.2): a `Bool`, an integer of
at most 64 bits, a float or a `RawPtr`, the types whose value is one machine word, so that a
comparison and a choice between two of them need no branch. Everything else (a record of one
word too) is not. The Lean model's `ElemWord` instances say the same of each type, and an
instance's `.mono` theorem proves the literal put here equal to them. -/
def wordTy : Ty → Bool
  | .bool | .float .. | .rawPtr => true
  | .uint w | .sint w => w != .w128
  | _ => false

/-- Replace every `isPlain<T>()` and `isWord<T>()` of the monomorphic code by its literal
(see above). -/
def resolvePlain (p : Program) : Program :=
  let env : RecordEnv := p.datas
  let uses (e : Expr) : Bool := foldExpr (fun acc x => acc || match x with
    | .sliceOp _ _ (.plainTy _) .. => true
    | .sliceOp _ _ (.wordTy _) .. => true
    | _ => false) false e
  if !(p.funcs.any fun f => (f.codeExprs ++ f.decreases).any uses) &&
     !(p.laws.any (uses ·.claim)) && !(p.consts.any (uses ·.init)) &&
     !(p.ctFuncs.any fun (_, f) => f.codeExprs.any uses) then p else
  let fx : Expr → Expr
    | .sliceOp _ _ (.plainTy t) .. => .boolLit .bool (plainTy env t)
    | .sliceOp _ _ (.wordTy t) .. => .boolLit .bool (wordTy t)
    | .unary t .not (.boolLit _ b) => .boolLit t !b
    | e => e
  let fixF (f : Func) : Func :=
    if (f.codeExprs ++ f.decreases).any uses then mapFunc id id f fx else f
  { p with
    funcs := p.funcs.map fixF
    consts := p.consts.map fun c => { c with init := mapExprX id id fx c.init }
    laws := p.laws.map fun l => { l with claim := mapExprX id id fx l.claim }
    ctFuncs := p.ctFuncs.map fun (n, f) => (n, fixF f) }

/-! ## Borrowed heap values read by generic code (SPEC-v3 §2.13)

Elab rejects reading a borrowed heap variable as a value (``cannot move `x` out of a borrowed
parameter``), but in a generic body the type of `x : &K` is the type parameter `K`, which is
not a heap type until Mono substitutes it. `fun <K, V> HashMap<K, V>.keyList(&this)` pushes
each borrowed key of `forEach { k, v -> b.push(k) }` into a `Buf<K>`: at `K = Bytes` that
was the map's own handle stored a second time without a second reference, so dropping the
list freed the map's keys (a use after free in safe code).

The rule of §2.13 ("generic code reads elements by sharing") covers it: in an instance of
a generic function or a copy of a generic template, a borrowed variable (`&` / `&mut`)
read as a value at a heap type is a second reference, exactly `x.share()` in user code — a
handle or heap enum `clv$buf$share`d, a heap record rebuilt from second references to its
heap fields. The positions are the ones `Moves` treats as moves of an owned variable (a
`val` initializer, an assigned value, a result, a by-value argument, a field of a new
record, enum or tuple, an operand of a `Buf` operation); a receiver of a field read, the
subject of `when`, an indexed array and an expression statement are read in place and stay
as they are. Monomorphic code never reaches here with such a read (Elab rejects it). -/

/-- `x.share()` of the place `pl` (a borrowed variable or a field of one) at type `t`, as
Elab's `shareOwned` builds it. -/
partial def shareOfPlace (env : RecordEnv) (pos : Pos) (pl : Place) : Expr :=
  let t := pl.ty
  if t.isHeap || env.isHeapEnum t then .sliceOp t pos .bufShare [pl] [] false
  else match t with
    | .record rn =>
      match env.find? rn with
      | some dd =>
        if dd.isEnum || !env.isHeapRecord t then placeE pl
        else .record t rn (dd.fields.zipIdx.map fun (f, k) =>
          shareOfPlace env pos (.field f.ty pl rn f.name k))
      | none => placeE pl
    | .array .. =>
      -- a fixed array of heap values is shared as a whole (Elab's `shareOwned`)
      if env.isHeapRecord t then .sliceOp t pos .bufShare [pl] [] false else placeE pl
    | _ => placeE pl
where
  placeE : Place → Expr
    | .var t n m => .var t n m
    | .field t b rn n k => if viaIndex b then .ofPlace t (.field t b rn n k) else .field t (placeE b) rn n k
    | pl => .ofPlace pl.ty pl
  viaIndex : Place → Bool
    | .index .. => true
    | .field _ b .. | .variantField _ b .. => viaIndex b
    | _ => false

/-- The place of a chain of field reads rooted at a variable (`r.a.b`), if `e` is one. -/
partial def fieldPlace? : Expr → Option Place
  | .var t n m => some (.var t n m)
  | .field t a rn n k => (fieldPlace? a).map fun b => .field t b rn n k
  | _ => none

mutual
/-- `e` in a position whose value is moved (`val = true`) or read in place. -/
partial def shareE (env : RecordEnv) (pos : Pos) (val : Bool) (e : Expr) : Expr :=
  let v := shareE env pos true
  let r := shareE env pos false
  match e with
  | .var t n m =>
    if val && m != .own && env.isHeapTy t then shareOfPlace env pos (.var t n m) else e
  | .lit .. | .boolLit .. | .unit _ | .const .. | .unreachable _ | .unwrapFail .. => e
  | .unary t op a => .unary t op (r a)
  | .binary t q op a b => .binary t q op (r a) (r b)
  | .cast t k a => .cast t k (r a)
  | .intrinsic t op as => .intrinsic t op (as.map r)
  | .prim t p as => .prim t p (as.map r)
  | .call t q c as => .call t q c (as.map (shareArg env (if q.isNone then pos else q)))
  | .field t a rn n i =>
    -- a field of type `T` read as a value (`val (v, n) = dec`, a destructured generic record):
    -- at a heap `T` it is a second reference, as Elab's `shareOwned` makes it in monomorphic
    -- code (SPEC-v3 §2.3, §2.13); the record keeps its own reference and drops it
    match val && env.isHeapTy t, fieldPlace? e with
    | true, some pl => shareOfPlace env pos pl
    | _, _ => .field t (r a) rn n i
  | .variantField t a vi k => .variantField t (r a) vi k
  | .index t q a i c => .index t q (r a) (r i) c
  | .record t n fs => .record t n (fs.map v)
  | .construct t vi as => .construct t vi (as.map v)
  | .tuple t es => .tuple t (es.map v)
  | .arrayLit t es => .arrayLit t (es.map v)
  | .arrayRepeat t a n => .arrayRepeat t (r a) n
  | .ite t c a b => .ite t (r c) (shareE env pos val a) (shareE env pos val b)
  | .block t ss x => .block t (ss.map (shareS env pos)) (shareE env pos val x)
  | .ofPlace t pl => .ofPlace t (shareP env pos pl)
  | .sliceOp t q op ps as c =>
    let q' := if q.isNone then pos else q
    if op == .bufShare then
      match ps with
      | [pl] => shareOfPlace env q' (shareP env q' pl)
      | _ => .sliceOp t q op (ps.map (shareP env q')) (as.map (shareE env q' op.isBuf)) c
    else
      .sliceOp t q op (ps.map (shareP env q')) (as.map (shareE env q' op.isBuf)) c
  | .cases t sc arms d =>
    .cases t (r sc) (arms.map fun | .mk vs b => .mk vs (shareE env pos val b))
      (d.map (shareE env pos val))

partial def shareArg (env : RecordEnv) (pos : Pos) : CallArg → CallArg
  | .val e => .val (shareE env pos true e)
  | .refTemp e => .refTemp (shareE env pos false e)
  | .ref pl => .ref (shareP env pos pl)
  | .refMut pl => .refMut (shareP env pos pl)

partial def shareP (env : RecordEnv) (pos : Pos) : Place → Place
  | pl@(.var ..) | pl@(.const ..) => pl
  | .index t q b i c => .index t q (shareP env pos b) (shareE env pos false i) c
  | .field t b rn n k => .field t (shareP env pos b) rn n k
  | .variantField t b vi k => .variantField t (shareP env pos b) vi k
  | .sub t q b o n c => .sub t q (shareP env pos b) (shareE env pos false o) (shareE env pos false n) c
  | .records t q b o n c => .records t q (shareP env pos b) (shareE env pos false o) (shareE env pos false n) c

partial def shareS (env : RecordEnv) (pos : Pos) (s : Stmt) : Stmt :=
  let q := if s.pos.isNone then pos else s.pos
  match s with
  | .let p n t m e => .let p n t m (shareE env q true e)
  | .letTuple p ns e => .letTuple p ns (shareE env q true e)
  | .assign p pl e => .assign p (shareP env q pl) (shareE env q true e)
  | .ret p e => .ret p (shareE env q true e)
  | .expr p e => .expr p (shareE env q false e)
  | .brk p => .brk p
  | .forRange p x w lo hi b => .forRange p x w (shareE env q false lo) (shareE env q false hi) (b.map (shareS env q))
  | .while p c m b => .while p (shareE env q false c) (m.map (shareE env q false)) (b.map (shareS env q))
  | .forChunks p par i srcs b =>
    .forChunks p par i (srcs.map fun | .mk n src el k m => .mk n (shareP env q src) el k m) (b.map (shareS env q))
end

/-- Every borrowed heap variable read as a value in an instance of a generic function or a
copy of a generic template becomes a second reference (see above). -/
def shareBorrowedReads (p : Program) : Program :=
  let env : RecordEnv := p.datas
  let fixF (f : Func) : Func :=
    if f.instOf.isNone && !f.genericBody then f else
    { f with body := f.body.map (shareE env f.pos true) }
  { p with funcs := p.funcs.map fixF }

end Clever.Core.Mono
