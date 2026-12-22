import Clever.Syntax.AST
import Clever.Core.Instantiate

/-!
# Clever.Core.Traits — traits and impls as functions (SPEC-v3 §3.4)

Owner: `poly`. Runs on the surface AST after `Instantiate`, before Elab.

A trait method `m` of `trait Tr` becomes the generic function `Tr.m` with the type parameter
`This: Tr` (its default body, or none: `FunDecl.traitReq`). The method `m` of
`impl Tr for H` becomes the monomorphic function named like the instance of `Tr.m` at `H`,
`Tr.m<H>`, with `This` replaced by `H` in its signature. A call of a trait method at a type
is then an ordinary generic call: Elab names the instance `Tr.m<H>` (or `Tr.m<T>` on a type
parameter), and Mono finds the impl's function under that name, or, for a default method the
impl does not override, copies the default body at `H`. Resolution is that name lookup: no
search, no backtracking.

Coherence (each checked here, at the `impl`): the trait exists; at most one impl per
(trait, head); the head is a named type (a record, an enum or a built-in scalar; never a
type parameter, so no blanket impls); the impl gives every method without a default, may
override defaults, and defines nothing else. Signatures are compared by Elab.
-/

namespace Clever.Core.Traits

open Clever (Pos)
open Clever.Syntax

/-- A trait as Elab and the Lean model see it: its methods, each with "has a default". -/
structure TraitInfo where
  pos     : Pos
  name    : String
  methods : List (String × Bool)
  /-- Its supertraits, transitively (SPEC-v3 §3.4). -/
  supers  : List String := []
  /-- Its associated constants (methods read as `T.NAME`). -/
  consts  : List String := []
  deriving Repr, Inhabited

/-- An impl: trait, head type name, position. -/
structure ImplInfo where
  pos   : Pos
  trait : String
  /-- The head's type constructor: `Rect`, `U64`, `Box`. -/
  head  : String
  /-- A generic impl `impl<T: B> Tr for Box<T>` (SPEC-v3 §3.4): its type parameters, their
  bounds and the head as written; its methods are generic functions `Tr.m<Box<T>>`. -/
  tparams : List String := []
  bounds  : List (String × List String) := []
  headTy  : TypeExpr := .named {} ""
  /-- How the head is written in the names of the impl's functions: `Rect`, `Box<T>`. -/
  headName : String := ""
  deriving Repr, Inhabited

def errAt {α} (p : Pos) (msg : String) : Except String α := throw (p.errorAt msg)

/-- The function implementing method `m` of trait `tr` for head `h`. -/
def implName (tr m h : String) : String := s!"{tr}.{m}<{h}>"

/-- A head type as `Ty.toString` writes it (`Box<T>`, `Pair<A, U32>`), for the names of a
generic impl's functions; `none` for a head this stage does not take. -/
partial def headText : TypeExpr → Option String
  | .named _ n => some n
  | .app _ n as => do
    let xs ← as.mapM headText
    pure s!"{n}<{", ".intercalate xs}>"
  | _ => none

/-! ## Unqualified calls of a trait's own methods

Inside a trait (default bodies, laws) `compare(this, other)` and `empty()` call the trait's
methods (SPEC-v3 §3.1): they become `this.compare(other)` and `This.empty()`, which Elab
resolves like any trait method call. -/

mutual
partial def qualE (ms : List (String × Option Nat)) (this : String) (tq : String) : Expr → Expr
  | .call p f as =>
    let as' := as.map (qualA ms this tq)
    match ms.lookup f with
    | some (some arity) =>
      if as'.length == arity then
        if tq != "" then .call p s!"{tq}.{f}" as'
        else match as' with
          | a :: rest => .methodCall p a.value f rest
          | [] => .call p f as'
      else .call p f as'
    | some none =>
      if tq != "" then .tyCall p s!"{tq}.{f}" [.named p this] as' else
      .methodCall p (.ident p this) f as'
    | none => .call p f as'
  | .tyCall p f ts as => .tyCall p f ts (as.map (qualA ms this tq))
  | .methodCall p r m as =>
    if tq != "" && (ms.lookup m).any Option.isSome then
      .call p s!"{tq}.{m}" (.mk p none (qualE ms this tq r) :: as.map (qualA ms this tq))
    else .methodCall p (qualE ms this tq r) m (as.map (qualA ms this tq))
  | .unary p o a => .unary p o (qualE ms this tq a)
  | .binary p o a b => .binary p o (qualE ms this tq a) (qualE ms this tq b)
  | .field p r n => .field p (qualE ms this tq r) n
  | .index p a i => .index p (qualE ms this tq a) (qualE ms this tq i)
  | .ifE p c a b => .ifE p (qualE ms this tq c) (qualE ms this tq a) (b.map (qualE ms this tq))
  | .whenE p arms e =>
    .whenE p (arms.map fun (.mk q c b) => WhenArm.mk q (qualE ms this tq c) (qualE ms this tq b))
      (e.map (qualE ms this tq))
  | .block p ss => .block p (ss.map (qualS ms this tq))
  | .arrayLit p es => .arrayLit p (es.map (qualE ms this tq))
  | .arrayRepeat p e n => .arrayRepeat p (qualE ms this tq e) n
  | .tuple p es => .tuple p (es.map (qualE ms this tq))
  | .tupleField p r k => .tupleField p (qualE ms this tq r) k
  | .safeMember p r n as => .safeMember p (qualE ms this tq r) n (as.map (·.map (qualA ms this tq)))
  | .elvis p a b => .elvis p (qualE ms this tq a) (qualE ms this tq b)
  | .tryE p e => .tryE p (qualE ms this tq e)
  | .unwrap p e => .unwrap p (qualE ms this tq e)
  | .isE p e n q => .isE p (qualE ms this tq e) n q
  | .whenS p subj arms el =>
    .whenS p (qualE ms this tq subj) (arms.map fun (.mk q ps b) => WhenSArm.mk q ps (qualE ms this tq b))
      (el.map (qualE ms this tq))
  | .lambda p ps ss => .lambda p ps (ss.map (qualS ms this tq))
  | .arena p b => .arena p (qualE ms this tq b)
  | .vecCons p l n m as => .vecCons p l n m (as.map (qualA ms this tq))
  | .bufCons p el m as => .bufCons p el m (as.map (qualA ms this tq))
  | .strLit p ts es => .strLit p ts (es.map (qualE ms this tq))
  | .parReduce p gpu gr idx srcs b =>
    .parReduce p gpu (gr.map (qualE ms this tq)) idx (srcs.map (qualC ms this tq)) (qualE ms this tq b)
  | e@(.intLit ..) | e@(.floatLit ..) | e@(.boolLit ..) | e@(.unitLit ..) | e@(.ident ..)
  | e@(.bytesLit ..) | e@(.null ..) => e

partial def qualC (ms : List (String × Option Nat)) (this : String) (tq : String) : ChunkSrc → ChunkSrc
  | .mk q n s sz ex el => .mk q n (qualE ms this tq s) (qualE ms this tq sz) ex el

partial def qualL (ms : List (String × Option Nat)) (this : String) (tq : String) : LValue → LValue
  | .var p n => .var p n
  | .index p b i => .index p (qualL ms this tq b) (qualE ms this tq i)
  | .field p b n => .field p (qualL ms this tq b) n

partial def qualA (ms : List (String × Option Nat)) (this : String) (tq : String) : Arg → Arg
  | .mk p n v tr => .mk p n (qualE ms this tq v) tr

partial def qualS (ms : List (String × Option Nat)) (this : String) (tq : String) : Stmt → Stmt
  | .valDecl p n t e => .valDecl p n t (qualE ms this tq e)
  | .varDecl p n t e => .varDecl p n t (qualE ms this tq e)
  | .assign p lv op v => .assign p (qualL ms this tq lv) op (qualE ms this tq v)
  | .forRange p v t lo hi b => .forRange p v t (qualE ms this tq lo) (qualE ms this tq hi) (b.map (qualS ms this tq))
  | .lanesFor p fp v t lo hi b =>
    .lanesFor p fp v t (qualE ms this tq lo) (qualE ms this tq hi) (b.map (qualS ms this tq))
  | .whileLoop p c m b => .whileLoop p (qualE ms this tq c) (m.map (qualE ms this tq)) (b.map (qualS ms this tq))
  | .ret p v => .ret p (v.map (qualE ms this tq))
  | .expr p e => .expr p (qualE ms this tq e)
  | .valTuple p ps e => .valTuple p ps (qualE ms this tq e)
  | .forChunks p par idx srcs b =>
    .forChunks p par idx (srcs.map (qualC ms this tq)) (b.map (qualS ms this tq))
  | .forIn p vs s b => .forIn p vs (qualE ms this tq s) (b.map (qualS ms this tq))
  | .brk p => .brk p
end

def qualBody (ms : List (String × Option Nat)) (this : String) : FunBody → FunBody
  | .expr e => .expr (qualE ms this "" e)
  | .block p ss => .block p (ss.map (qualS ms this ""))
  | .none => .none

/-- A trait method with the trait's methods in its contract qualified, like those of its body. -/
def qualContract (ms : List (String × Option Nat)) (m : FunDecl) : FunDecl :=
  { m with requires := m.requires.map fun (p, e) => (p, qualE ms "This" "" e)
           ensures := m.ensures.map fun e => { e with claim := qualE ms "This" "" e.claim } }

/-- The contract of a trait method holds of every impl (SPEC-v3 §3.4): the impl's method `m`
with the clauses of the trait's `tm` after its own, over `m`'s parameter names. The proof of a
trait clause is about the default body, so the impl's copy has none. -/
def withContract (ms : List (String × Option Nat)) (tm m : FunDecl) : Except String FunDecl := do
  let vars := (tm.params.zip m.params).map fun (a, b) => (a.name, b.name)
  let tm := qualContract ms tm
  let requires ← tm.requires.mapM fun (p, e) => return (p, ← Instantiate.renameClause vars e)
  let ensures ← tm.ensures.mapM fun e =>
    return { e with claim := ← Instantiate.renameClause vars e.claim, proof := none }
  return { m with requires := m.requires ++ requires, ensures := m.ensures ++ ensures }

mutual
/-- The name `This` in an expression (`This.empty()`, `This.SIZE`, etc.) replaced by the head's name. -/
partial def substThisE (h : String) (e : Expr) : Expr :=
  match e with
  | .methodCall p (.ident q "This") m as => .methodCall p (.ident q h) m (as.map (substThisA h))
  | .methodCall p r m as => .methodCall p (substThisE h r) m (as.map (substThisA h))
  | .call p f as => .call p f (as.map (substThisA h))
  | .tyCall p f ts as => .tyCall p f (ts.map (substThis (.named p h))) (as.map (substThisA h))
  | .binary p o a b => .binary p o (substThisE h a) (substThisE h b)
  | .unary p o a => .unary p o (substThisE h a)
  | .ifE p c a b => .ifE p (substThisE h c) (substThisE h a) (b.map (substThisE h))
  | .whenE p arms el =>
    .whenE p (arms.map fun (.mk q c b) => .mk q (substThisE h c) (substThisE h b)) (el.map (substThisE h))
  | .block p ss => .block p (ss.map (substThisS h))
  | .field p (.ident q "This") n => .field p (.ident q h) n
  | .field p r n => .field p (substThisE h r) n
  | .index p a i => .index p (substThisE h a) (substThisE h i)
  | .arrayLit p es => .arrayLit p (es.map (substThisE h))
  | .arrayRepeat p e n => .arrayRepeat p (substThisE h e) n
  | .tuple p es => .tuple p (es.map (substThisE h))
  | .tupleField p r k => .tupleField p (substThisE h r) k
  | .vecCons p l n m as => .vecCons p (substThis (.named p h) l) (substThis (.named p h) n) m (as.map (substThisA h))
  | .strLit p ts es => .strLit p ts (es.map (substThisE h))
  | .bufCons p el m as => .bufCons p (substThis (.named p h) el) m (as.map (substThisA h))
  | .safeMember p r n as => .safeMember p (substThisE h r) n (as.map (·.map (substThisA h)))
  | .elvis p a b => .elvis p (substThisE h a) (substThisE h b)
  | .tryE p x => .tryE p (substThisE h x)
  | .unwrap p x => .unwrap p (substThisE h x)
  | .isE p x neg q => .isE p (substThisE h x) neg q
  | .whenS p subj arms el =>
    .whenS p (substThisE h subj) (arms.map fun (.mk q ps b) => .mk q ps (substThisE h b)) (el.map (substThisE h))
  | .parReduce p gpu gr idx srcs b =>
    .parReduce p gpu (gr.map (substThisE h)) idx
      (srcs.map fun (.mk q n s sz ex el) => .mk q n (substThisE h s) (substThisE h sz) ex el) (substThisE h b)
  | .lambda p ps ss => .lambda p ps (ss.map (substThisS h))
  | .arena p b => .arena p (substThisE h b)
  | .intLit .. | .floatLit .. | .boolLit .. | .unitLit .. | .ident .. | .bytesLit .. | .null .. => e

partial def substThisA (h : String) : Arg → Arg
  | .mk p n v tr => .mk p n (substThisE h v) tr

partial def substThisL (h : String) : LValue → LValue
  | .var p n => .var p n
  | .index p b i => .index p (substThisL h b) (substThisE h i)
  | .field p b n => .field p (substThisL h b) n

partial def substThisS (h : String) : Stmt → Stmt
  | .valDecl p n t e => .valDecl p n (t.map (substThis (.named p h))) (substThisE h e)
  | .varDecl p n t e => .varDecl p n (t.map (substThis (.named p h))) (substThisE h e)
  | .assign p lv op v => .assign p (substThisL h lv) op (substThisE h v)
  | .forRange p v t lo hi b => .forRange p v (t.map (substThis (.named p h))) (substThisE h lo) (substThisE h hi) (b.map (substThisS h))
  | .lanesFor p fp v t lo hi b => .lanesFor p fp v (t.map (substThis (.named p h))) (substThisE h lo) (substThisE h hi) (b.map (substThisS h))
  | .whileLoop p c m b => .whileLoop p (substThisE h c) (m.map (substThisE h)) (b.map (substThisS h))
  | .forChunks p par idx srcs b =>
    .forChunks p par idx
      (srcs.map fun (.mk q n s sz ex el) => .mk q n (substThisE h s) (substThisE h sz) ex el) (b.map (substThisS h))
  | .forIn p vs s b => .forIn p vs (substThisE h s) (b.map (substThisS h))
  | .ret p v => .ret p (v.map (substThisE h))
  | .expr p e => .expr p (substThisE h e)
  | .valTuple p ps e => .valTuple p ps (substThisE h e)
  | .brk p => .brk p

/-- `This` replaced by `h` in a type. -/
partial def substThis (h : TypeExpr) : TypeExpr → TypeExpr
  | .named _ "This" => h
  | .array p e l => .array p (substThis h e) l
  | .optional p e => .optional p (substThis h e)
  | .app p n as => .app p n (as.map (substThis h))
  | .tuple p ts => .tuple p (ts.map (substThis h))
  | .fn p ps r o hr => .fn p (ps.map fun (m, t) => (m, substThis h t)) (substThis h r) o hr
  | t => t
end

/-- Does type parameter `v` occur as a type argument in head type `t`? -/
partial def headUsesTvar (v : String) : TypeExpr → Bool
  | .named _ n => n == v
  | .app _ _ as => as.any (headUsesTvar v)
  | .array _ e _ | .optional _ e => headUsesTvar v e
  | .tuple _ ts => ts.any (headUsesTvar v)
  | .fn _ ps r _ _ => ps.any (headUsesTvar v ·.2) || headUsesTvar v r
  | .intArg .. => false

/-- The builtin scalar type names an impl may be for. -/
def scalarNames : List String :=
  ["Bool", "U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128", "F32", "F64", "FastF32"]

/-- The built-in heap types an impl may name as its head (SPEC-v3 §3.4, §3.6: the heap
codecs). Not `String`: the Lean model's `String` is its bytes, so an impl for it would be a
second instance for `Buf<U8>`. -/
def heapHeads : List String := ["Bytes", "Buf", "String"]

/-- The supertraits of `t`, transitively, in order; an error on a cycle or an unknown name. -/
partial def superClosure (traits : List TraitDecl) (t : TraitDecl) (path : List String := []) :
    Except String (List String) := do
  if path.contains t.name then
    errAt t.pos s!"trait `{t.name}` is its own supertrait ({" : ".intercalate ((path.reverse ++ [t.name]))})"
  let mut out : List String := []
  for s in t.supers do
    let some sd := traits.find? (·.name == s)
      | errAt t.pos s!"unknown supertrait `{s}` of trait `{t.name}`"
    for x in (← superClosure traits sd (t.name :: path)) ++ [s] do
      unless out.contains x do out := out ++ [x]
  return out

/-- The methods a trait's body may call unqualified: its own and its supertraits', each with
`some arity` (total parameter count including `this`) when it has a receiver, or `none` for a
static method. -/
def ownMethods (traits : List TraitDecl) (t : TraitDecl) (supers : List String) :
    List (String × Option Nat) :=
  (t :: supers.filterMap fun s => traits.find? (·.name == s)).flatMap fun d =>
    d.methods.map fun m =>
      (m.name, if m.params.head?.any (·.name == "this") then some m.params.length else none)

/-- Does a type mention `This`? -/
partial def mentionsThis : TypeExpr → Bool
  | .named _ "This" => true
  | .array _ e _ | .optional _ e => mentionsThis e
  | .app _ _ as | .tuple _ as => as.any mentionsThis
  | .fn _ ps r _ _ => ps.any (mentionsThis ·.2) || mentionsThis r
  | _ => false

/-- `data C(val v: T) : Tr by v` (SPEC-v3 §3.4): the impl of `Tr` for `C` whose methods
unwrap every `This` argument to its field, call `T`'s method, and rewrap a `This` result
through the constructor `C(..)` (so whatever `C` checks is checked again). -/
def delegateImpl (traits : List TraitDecl) (d : DataDecl) (p : Pos) (tr f : String) :
    Except String Decl := do
  let some t := traits.find? (·.name == tr)
    | errAt p s!"unknown trait `{tr}` in `{tr} by {f}`"
  let [fd] := d.fields
    | errAt p s!"`{tr} by {f}`: delegation needs a record with a single field (SPEC-v3 §3.4); `{d.name}` has {d.fields.length}"
  unless fd.name == f do errAt p s!"`{d.name}` has no field `{f}`"
  unless d.tparams.isEmpty do errAt p s!"not implemented yet: delegation on the generic record `{d.name}`"
  let head : TypeExpr := .named p d.name
  let fieldTy := fd.ty
  let mut ms : List FunDecl := []
  for m in t.methods do
    let isThis (te : TypeExpr) : Bool := match te with | .named _ "This" => true | _ => false
    for q in m.params do
      if mentionsThis q.ty && !isThis q.ty then
        errAt p s!"`{tr}.{m.name}` takes a container of `This`, so `{tr}` cannot be delegated (SPEC-v3 §3.4)"
    if (m.ret.map fun r => mentionsThis r && !isThis r).getD false then
      errAt p s!"`{tr}.{m.name}` builds a container of `This`, so `{tr}` cannot be delegated (SPEC-v3 §3.4)"
    let args : List Arg := m.params.map fun q =>
      .mk p none (if isThis q.ty then .field p (.ident p q.name) f else .ident p q.name)
    let call : Expr := match args with
      | a :: rest =>
        if (m.params.head?.any (·.name == "this")) then .methodCall p a.value m.name rest
        else .methodCall p (.ident p "This$field") m.name args
      | [] => .methodCall p (.ident p "This$field") m.name []
    let call := match fieldTy with
      | .named fp n => match call with
        | .methodCall q (.ident _ "This$field") mn as => .methodCall q (.ident fp n) mn as
        | c => c
      | _ => call
    let body : Expr := if (m.ret.map isThis).getD false then .call p d.name [.mk p none call] else call
    ms := ms ++ [{ m with pos := p, params := m.params.map (fun q => { q with ty := substThis head q.ty }),
                          ret := m.ret.map (substThis head), body := .expr body, traitReq := false,
                          -- added from the trait to every impl (`withContract`)
                          requires := [], ensures := [] }]
  return .impl { pos := p, trait := tr, head, methods := ms }

/-! ## Marker type parameters (SPEC-v3 §3.4)

`trait Codec<F> { .. }` is a family of traits: each use `Codec<Scale>` (in a bound, an
`impl`, a supertrait list, a derive) names the trait `Codec<Scale>`, a copy of the declaration
with `F` replaced by `Scale` in its method signatures and law parameters. The copies are
ordinary traits, so coherence rule 1 is per (trait, marker arguments, head) as the spec says,
and resolution is the same name lookup. A marker parameter is used only to tell the copies
apart: default bodies and law claims do not name it. -/

/-- `Codec<Scale, Le>` ↦ (`Codec`, [`Scale`, `Le`]); a plain name has no arguments. -/
def splitRef (r : String) : String × List String :=
  match r.splitOn "<" with
  | [n, rest] => (n, ((rest.dropEnd 1).toString.splitOn ", ").filter (· != ""))
  | _ => (r, [])

/-- Every named type `F` in `σ` replaced in a type. -/
partial def substNamed (σ : List (String × TypeExpr)) : TypeExpr → TypeExpr
  | t@(.named _ n) => (σ.lookup n).getD t
  | .array p e l => .array p (substNamed σ e) l
  | .optional p e => .optional p (substNamed σ e)
  | .app p n as => .app p n (as.map (substNamed σ))
  | .tuple p ts => .tuple p (ts.map (substNamed σ))
  | .fn p ps r o hr => .fn p (ps.map fun (m, t) => (m, substNamed σ t)) (substNamed σ r) o hr
  | t => t

/-- The trait references a program makes: bounds, impls, supertraits, delegations. -/
def traitRefs (prog : Program) : List (Pos × String) :=
  prog.decls.flatMap fun d => match d with
    | .func f => f.bounds.flatMap fun (_, bs) => bs.map (f.pos, ·)
    | .impl i => (i.pos, i.trait) :: i.bounds.flatMap fun (_, bs) => bs.map (i.pos, ·)
    | .trait t => t.supers.map (t.pos, ·)
    | .data dd => dd.delegates.map fun (p, tr, _) => (p, tr)
    | _ => []

/-- Replace each trait with marker parameters by its copies at the marker arguments used. -/
def instMarkers (prog : Program) : Except String Program := do
  let generic : List TraitDecl := prog.decls.filterMap fun
    | .trait t => if t.tparams.isEmpty then none else some t | _ => none
  let typeNames : List String := prog.decls.filterMap fun
    | .data d => some d.name | .enum d => some d.name | _ => none
  let mut uses : List String := []
  for (p, r) in traitRefs prog do
    let (n, as) := splitRef r
    match generic.find? (·.name == n) with
    | some t =>
      unless as.length == t.tparams.length do
        errAt p s!"trait `{n}` takes {t.tparams.length} marker type argument(s): write `{n}<{", ".intercalate (t.tparams.map (·.2))}>`"
      for a in as do
        unless typeNames.contains a || scalarNames.contains a do
          errAt p s!"`{r}`: the marker `{a}` is not a type declared here"
      unless uses.contains r do uses := uses ++ [r]
    | none =>
      unless as.isEmpty do
        if prog.decls.any fun d => match d with | .trait t => t.name == n | _ => false then
          errAt p s!"trait `{n}` takes no type arguments"
  let mut out : Array Decl := #[]
  for d in prog.decls do
    match d with
    | .trait t =>
      if t.tparams.isEmpty then out := out.push d; continue
      for u in uses do
        let (n, as) := splitRef u
        unless n == t.name do continue
        let σ := t.tparams.zip as |>.map fun ((q, v), a) => (v, TypeExpr.named q a)
        let sub (q : Param) : Param := { q with ty := substNamed σ q.ty }
        let ms := t.methods.map fun m =>
          { m with params := m.params.map sub, ret := m.ret.map (substNamed σ) }
        let ls := t.laws.map fun l => { l with params := l.params.map sub }
        out := out.push (.trait { t with name := u, tparams := [], methods := ms, laws := ls })
    | d => out := out.push d
  return { prog with decls := out.toList }

/-- The type arguments at which the generic head `pat` (over `tps`) is the head `t`. -/
partial def matchHead (tps : List String) (pat t : TypeExpr) : Option (List (String × TypeExpr)) := do
  match pat, t with
  | .named _ v, t =>
    if tps.contains v then return [(v, t)]
    let .named _ n := t | none
    if n == v then some [] else none
  | .app _ n as, .app _ m bs =>
    if n != m || as.length != bs.length then none
    let σ := (← (as.zip bs).mapM fun (a, b) => matchHead tps a b).flatten
    -- a parameter written twice stands for one type
    if σ.all fun (v, x) => (σ.lookup v).all (headText · == headText x) then some σ else none
  | _, _ => none

/-- Does `t`, a type over the parameters `tps` with the bounds `bounds`, implement trait `b`?
As `Elab.implements`: a parameter by its bounds and their supertraits, another type by the
impl for its head and that impl's own bounds (on strictly smaller types, so this ends). -/
partial def holdsBound (supersOf : List (String × List String)) (impls : List ImplInfo)
    (tps : List String) (bounds : List (String × List String)) (t : TypeExpr) (b : String) : Bool :=
  let byImpl (h : String) : Bool := impls.any fun o => o.trait == b && o.head == h &&
    match matchHead o.tparams o.headTy t with
    | some σ => o.bounds.all fun (v, bs) => bs.all fun c =>
      (σ.lookup v).all (holdsBound supersOf impls tps bounds · c)
    | none => false
  match t with
  | .named _ n =>
    if tps.contains n then
      bounds.any fun (v, trs) => v == n && trs.any fun tr =>
        tr == b || ((supersOf.lookup tr).getD []).contains b
    -- the built-in marker; `Bytes` is `Buf<U8>`, so an impl for `Buf<T>` covers it
    else b == "Share" || byImpl n || (n == "Bytes" && impls.any fun o => o.trait == b && o.head == "Buf")
  | .app _ n as =>
    if b == "Share" then as.all (holdsBound supersOf impls tps bounds · b) else byImpl n
  | _ => true

/-- Desugar every `trait` and `impl` of `prog` (see the module doc). -/
def desugar (prog : Program) : Except String (Program × List TraitInfo × List ImplInfo) := do
  let prog ← instMarkers prog
  let traits0 : List TraitDecl := prog.decls.filterMap fun | .trait d => some d | _ => none
  -- `by` delegation: an impl like any other (SPEC-v3 §3.4)
  let prog : Program := { prog with decls := ← prog.decls.flatMapM fun d => match d with
    | .data dd => do pure (.data dd :: (← dd.delegates.mapM fun (p, tr, f) => delegateImpl traits0 dd p tr f))
    | d => pure [d] }
  let traits : List TraitDecl := prog.decls.filterMap fun | .trait d => some d | _ => none
  let typeNames : List String := prog.decls.filterMap fun
    | .data d => some d.name | .enum d => some d.name | _ => none
  let topFuns : List String := prog.decls.filterMap fun | .func f => some f.name | _ => none
  let mut supersOf : List (String × List String) := []
  for t in traits do supersOf := supersOf ++ [(t.name, ← superClosure traits t)]
  let mut infos : List TraitInfo := []
  let mut impls : List ImplInfo := []
  let mut out : Array Decl := #[]
  for d in prog.decls do
    match d with
    | .trait t =>
      if t.name == "Share" then
        errAt t.pos "`Share` is a built-in marker trait (SPEC-v3 §2.3, §3.4) and cannot be redeclared"
      let mut seen : List String := []
      let mut fs : Array Decl := #[]
      for m in t.methods do
        if seen.contains m.name then errAt m.pos s!"trait `{t.name}` declares `{m.name}` twice"
        seen := m.name :: seen
        -- a method with type parameters of its own (`fun <H: Hasher> hash(&this, h: &mut H)`,
        -- SPEC-v3 §3.2, §17.11): `Tr.m` is generic in `This` and then in them
        if m.tparams.any (·.2 == "This") then
          errAt m.pos s!"trait method `{t.name}.{m.name}`: `This` is not a type parameter name"
        if !m.tparams.isEmpty && !m.traitReq then
          errAt m.pos s!"not implemented yet: a default body for `{t.name}.{m.name}`, which has type parameters of its own (each impl gives it, SPEC-v3 §17.11)"
        if m.isExport || m.isExtern || m.hw.isSome || m.isConst || m.native.isSome then
          errAt m.pos s!"trait method `{t.name}.{m.name}` cannot be `export`, `extern`, `const`, `@hw` or `@native`"
        if let some q := (m.params.drop 1).find? (·.name == "this") then
          errAt q.pos s!"`this` must be the first parameter of `{t.name}.{m.name}`"
        -- a function-typed parameter makes the method a template (SPEC-v3 §3.5), and trait
        -- methods that are templates are not built (§3.11): reject it here, before the later
        -- passes meet a template call they cannot resolve
        if let some q := m.params.find? (fun q => q.ty matches .fn ..) then
          errAt q.pos s!"not implemented yet: trait method `{t.name}.{m.name}` takes the function-typed parameter `{q.name}`; a trait method cannot be a template (SPEC-v3 §3.11). Take the function in a top-level function, or pass a value the impls interpret"
        if m.ret.isNone && !m.traitReq then
          if let .expr _ := m.body then
            errAt m.pos s!"trait method `{t.name}.{m.name}`: declare its result type"
        let gname := t.name ++ "." ++ m.name
        let sups := (supersOf.lookup t.name).getD []
        let bs : List (String × List String) := [("This", sups ++ [t.name])]
        let own := ownMethods traits t sups
        let body := qualBody own "This" m.body
        let m := qualContract own m
        fs := fs.push (.func { m with name := gname, tparams := (t.pos, "This") :: m.tparams,
                                      bounds := bs ++ m.bounds, body })
      infos := infos ++ [{ pos := t.pos, name := t.name,
                           methods := t.methods.map (fun m => (m.name, !m.traitReq)),
                           supers := (supersOf.lookup t.name).getD [],
                           consts := (t.methods.filter (·.assocConst)).map (·.name) }]
      out := out ++ fs
    | .impl i =>
      if i.trait == "Share" then
        errAt i.pos "`Share` is a built-in marker trait implemented automatically for every non-affine type (SPEC-v3 §2.3, §3.4)"
      let some t := traits.find? (·.name == i.trait)
        | errAt i.pos s!"unknown trait `{i.trait}` in `impl {i.trait} for ..`"
      let tps := i.tparams.map (·.2)
      -- the head: a type name, or a generic type at arguments (a generic impl, §3.4)
      let (hp, h) ← match i.head with
        | .named hp h => pure (hp, h)
        | .app hp h _ => pure (hp, h)
        | _ => errAt i.pos s!"`impl {i.trait} for ..`: the head must be a type name or a generic type `H<T, ..>`"
      let some hname := headText i.head
        | errAt hp s!"`impl {i.trait} for ..`: the arguments of the head must be type names or type parameters"
      unless typeNames.contains h || scalarNames.contains h || heapHeads.contains h do
        errAt hp s!"`impl {i.trait} for {h}`: `{h}` is not a type declared here or a built-in scalar (impls for type parameters, blanket impls, are not allowed, SPEC-v3 §3.4 rule 3)"
      -- SPEC-v3 §5.7: NaN breaks reflexivity and totality, so floats have no `Eq`/`Ord`
      if (h == "F32" || h == "F64" || h == "FastF32") && (i.trait == "Eq" || i.trait == "Ord") then
        errAt hp s!"`impl {i.trait} for {h}`: floats implement neither `Eq` nor `Ord` (NaN is not equal to itself, SPEC-v3 §5.7)"
      -- rule 4: a generic impl's bounds are on the head's own parameters, which it names
      for (v, _) in i.bounds do
        unless tps.contains v do
          errAt i.pos s!"`impl {i.trait} for {hname}`: the bound on `{v}` is not on a type parameter of the impl"
      for (tp, v) in i.tparams do
        unless headUsesTvar v i.head do
          errAt tp s!"type parameter `{v}` of `impl {i.trait} for {hname}` does not occur in the head (SPEC-v3 §3.4 rule 4)"
      -- `Bytes` is `Buf<U8>`: an impl for each would be two impls for one type
      if let some o := impls.find? fun o => o.trait == i.trait &&
          ((o.head == "Bytes" && h == "Buf") || (o.head == "Buf" && h == "Bytes")) then
        errAt i.pos s!"`impl {i.trait} for {hname}` overlaps the impl for {o.head} at {o.pos}: `Bytes` is `Buf<U8>` (SPEC-v3 §3.4 rule 1)"
      if let some o := impls.find? fun o => o.trait == i.trait && o.head == h then
        errAt i.pos s!"a second `impl {i.trait} for {h}` (the first is at {o.pos}); at most one impl per trait and type (SPEC-v3 §3.4 rule 1)"
      for m in i.methods do
        unless t.methods.any (·.name == m.name) do
          errAt m.pos s!"`impl {i.trait} for {h}` defines `{m.name}`, which trait `{i.trait}` does not declare"
        if (i.methods.filter (·.name == m.name)).length > 1 then
          errAt m.pos s!"`impl {i.trait} for {h}` defines `{m.name}` twice"
        -- an impl method has the trait method's own type parameters, by the same names
        if let some tm := t.methods.find? (·.name == m.name) then
          unless m.tparams.map (·.2) == tm.tparams.map (·.2) do
            errAt m.pos s!"`{m.name}` of `impl {i.trait} for {h}` must have the type parameters of `{i.trait}.{m.name}`: <{", ".intercalate (tm.tparams.map (·.2))}>"
      for tm in t.methods do
        if tm.traitReq && !(i.methods.any (·.name == tm.name)) then
          errAt i.pos s!"`impl {i.trait} for {h}` does not define `{tm.name}`, which has no default"
      for (lp, ln, _, _) in i.laws do
        unless t.laws.any (·.name == ln) do
          errAt lp s!"trait `{i.trait}` has no law `{ln}`"
        unless tps.isEmpty do
          errAt lp s!"not implemented yet: a proof of law `{ln}` in the generic `impl {i.trait} for {hname}`. A trait's laws are stated for impls without type parameters only, so nothing would check this proof; remove it, or prove the law for `impl {i.trait}` of a concrete type"
      impls := impls ++ [{ pos := i.pos, trait := i.trait, head := h, tparams := tps,
                           bounds := i.bounds, headTy := i.head, headName := hname }]
      let sups := (supersOf.lookup t.name).getD []
      let own := ownMethods traits t sups
      -- a generic impl's methods are generic functions; the defaults it does not override
      -- are copied in (Mono copies them for a plain impl)
      let copied := if tps.isEmpty then [] else
        (t.methods.filter fun tm => !tm.traitReq && !i.methods.any (·.name == tm.name))
      for m in i.methods ++ copied do
        let params := m.params.map fun q => { q with ty := substThis i.head q.ty }
        let fname := implName i.trait m.name hname
        let ret := m.ret.map (substThis i.head)
        -- SPEC-v3 §16.9.4: inside an impl, too, the trait's methods (static ones included)
        -- are called unqualified, unless a top-level function has the name
        let ownImpl := own.filter fun (n, _) => !topFuns.contains n
        let body := if copied.any (·.name == m.name) && !i.methods.any (·.name == m.name)
          then qualBody own "This" m.body else qualBody ownImpl "This" m.body
        let m ← match t.methods.find? (·.name == m.name) with
          | some tm =>
            if i.methods.any (·.name == m.name) then withContract own tm m else pure (qualContract own m)
          | none => pure m
        out := out.push (.func { m with name := fname, params, ret, body,
                                        tparams := i.tparams ++ m.tparams,
                                        bounds := i.bounds ++ m.bounds })
      -- SPEC-v3 §3.4: each law of the trait, stated for a plain impl's head (proven when the
      -- impl gives a proof; otherwise tested like any law)
      if tps.isEmpty then
        for l in t.laws do
          let proof := i.laws.find? (·.2.1 == l.name)
          let params := l.params.map fun q => { q with ty := substThis i.head q.ty }
          -- a law of a trait with marker arguments names its methods by trait (`U32` may
          -- implement `Codec<Scale>` and `Codec<Le>`, so `x.encode(..)` is ambiguous there)
          let tq := if t.name.contains '<' then t.name else ""
          let own' := if tq == "" then own else
            t.methods.map fun m =>
              (m.name, if m.params.head?.any (·.name == "this") then some m.params.length else none)
          let claim := qualE own' h tq l.claim
          let claim := substThisE h claim
          out := out.push (.law { l with name := implName i.trait l.name hname, params, claim,
                                         proof := proof.map (·.2.2.1),
                                         proofPos := (proof.map (·.2.2.2)).getD l.proofPos })
    | d => out := out.push d
  -- an impl of a trait needs the impls of its supertraits for the same head (§3.4)
  for i in impls do
    for s in (supersOf.lookup i.trait).getD [] do
      let some o := impls.find? fun o => o.trait == s && o.head == i.head
        | errAt i.pos s!"`impl {i.trait} for {i.headName}` needs `impl {s} for {i.head}`: `{s}` is a supertrait of `{i.trait}`"
      -- ... at every type this impl is for: the bounds here imply that impl's
      let some σ := matchHead o.tparams o.headTy i.headTy
        | errAt i.pos s!"`impl {i.trait} for {i.headName}` needs an `impl {s}` for `{i.headName}` (`{s}` is a supertrait of `{i.trait}`), but the one at {o.pos} is for `{o.headName}` only"
      for (v, bs) in o.bounds do
        for b in bs do
          let some arg := σ.lookup v | continue
          unless holdsBound supersOf impls i.tparams i.bounds arg b do
            let argText := (headText arg).getD v
            let fix := if i.tparams.contains argText then s!"; write the bound `{argText}: {b}`" else ""
            errAt i.pos s!"`impl {i.trait} for {i.headName}` needs `impl {s} for {i.headName}` (`{s}` is a supertrait of `{i.trait}`), which holds only when `{argText}` implements `{b}`{fix}"
  -- a trait law is checked for a declared law parameter type
  for t in traits do
    for l in t.laws do
      if (traits.filter fun o => o.laws.any (·.name == l.name) && o.name == t.name).length > 1 ||
         (t.laws.filter (·.name == l.name)).length > 1 then
        errAt l.pos s!"trait `{t.name}` declares law `{l.name}` twice"
  return ({ prog with decls := out.toList }, infos, impls)

end Clever.Core.Traits
