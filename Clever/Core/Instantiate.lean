import Clever.Syntax.AST

/-!
# Clever.Core.Instantiate — modules and instances (SPEC-v2 §3.2)

Owner: `generics`. Runs on the surface AST, before elaboration (`Elab.elabProgram` calls
`run` first). For each `instance X = Name(e1, ..., ek)` every declaration `d` of module
`Name` is copied as the top-level declaration `X.d`, and each parameter `P` becomes the
constant `const X.P: T = ei`. Inside a copy, a name that is not bound locally and names a
member of the module (a declaration or a parameter) is rewritten to `X.name`; other names
are left for Elab, so they resolve to top-level declarations. Locals shadow members, members
shadow top-level declarations (§3.1).

Everywhere (top level and inside modules) `Y.d` with `Y` an instance becomes the name
`Y.d`: `Y.f(args)` (parsed as a method call) becomes a call of `Y.f`, `Y.C` (a field read)
the constant `Y.C`, and the types `Y.R` and lengths `Y.N` (parsed as dotted names) are
checked. An unknown member is an error; a module may not use an instance of itself.

A module that is never instantiated is still walked (so its references to instances are
resolved and checked), but not type-checked: only the copies reach Elab.

The result contains no `module` or `instance` declaration. Copies keep the module's source
positions; Elab adds `in instance X` to an error inside one.
-/

namespace Clever.Core.Instantiate

open Clever (Pos)
open Clever.Syntax

/-- What the renaming of one declaration needs. -/
structure Env where
  /-- Every instance: (name, module name, member names of the module). -/
  insts   : List (String × String × List String) := []
  /-- The module being copied (`none` at top level). -/
  module  : Option String := none
  /-- Its members (declarations and parameters), renamed to `pfx ++ name`. -/
  members : List String := []
  pfx     : String := ""
  /-- Names bound locally at this point (parameters, `val`, `var`, loop variables). -/
  locals  : List String := []
  /-- Module parameters that stand for an instance (SPEC-v3 §16.1): (parameter, the name
  `F.d` becomes `target.d`, the module whose members `d` may be, its member names). In an
  instance's copy the target is the argument instance; in the walk of an uninstantiated
  module it is the parameter itself, checked against the declared module. -/
  aliases : List (String × String × String × List String) := []
  /-- The `type E = T` members of the instances made so far (SPEC-v3 §16.9.2): `X.E` and
  its type, already renamed in `X`'s copy. A use of `X.E` (or `E` in `X`, or `F.E` with
  `F` bound to `X`) is replaced by the type. -/
  tyAliases : List (String × TypeExpr) := []
  /-- Used by `renameClause` (a contract copied to a function with other parameter names, after
  every instance is resolved): the new names of the variables. -/
  vars : List (String × String) := []

abbrev M := Except String

def errAt {α} (p : Pos) (msg : String) : M α := throw (p.errorAt msg)

def Env.bind (env : Env) (ns : List String) : Env := { env with locals := ns ++ env.locals }

/-- An unqualified name, as seen from inside the module being copied. -/
def Env.qualify (env : Env) (n : String) : String :=
  if env.locals.contains n then n
  else if env.members.contains n then env.pfx ++ n
  else n

/-- `y.d` when `y` names an instance (and is not shadowed by a local): the member's name, or
an error if the module has no member `d` or is the module being copied. -/
def Env.member? (env : Env) (p : Pos) (y d : String) : M (Option String) := do
  if env.locals.contains y then return none
  if let some (_, tgt, mod, ms) := env.aliases.find? (·.1 == y) then
    unless ms.contains d do
      errAt p s!"module parameter `{y}` (an instance of `{mod}`{if tgt == y then "" else s!", here `{tgt}`"}) has no member `{d}`"
    return some s!"{tgt}.{d}"
  if env.members.contains y then return none
  let some (_, mod, ms) := env.insts.find? (·.1 == y) | return none
  if env.module == some mod then
    errAt p s!"module `{mod}` uses its own instance `{y}`; a module cannot use itself (cycle)"
  unless ms.contains d do errAt p s!"instance `{y}` (of module `{mod}`) has no member `{d}`"
  return some s!"{y}.{d}"

/-- A variable. A local of the clause that has the new name of a parameter would capture it. -/
def Env.variable (env : Env) (p : Pos) (n : String) : M String := do
  if env.locals.contains n then return n
  let some m := env.vars.lookup n | return env.qualify n
  if env.locals.contains m then
    errAt p s!"the trait's parameter `{n}` is called `{m}` in this impl, but `{m}` is a local of the trait method's contract; rename the parameter of the impl"
  return m

/-- A dotted name `Y.d` written in a type or an array length. -/
def Env.dotted (env : Env) (p : Pos) (n : String) : M String := do
  unless env.vars.isEmpty do return n
  match n.splitOn "." with
  | [y, d] =>
    match ← env.member? p y d with
    | some q => pure q
    | none => errAt p s!"`{y}` is not an instance (in `{n}`)"
  | _ => pure (env.qualify n)

def renameLen (env : Env) : ArrayLen → M ArrayLen
  | .lit n => pure (.lit n)
  | .name p n => return .name p (← env.dotted p n)

partial def renameTy (env : Env) : TypeExpr → M TypeExpr
  | .named p n => do
    let q ← env.dotted p n
    match env.tyAliases.lookup q with
    | some t => pure t
    | none => pure (.named p q)
  | .array p e l => return .array p (← renameTy env e) (← renameLen env l)
  | .app p n as => return .app p (← env.dotted p n) (← as.mapM (renameTy env))
  | .intArg p v => pure (.intArg p v)
  | .tuple p ts => return .tuple p (← ts.mapM (renameTy env))
  | .optional p t => return .optional p (← renameTy env t)
  | .fn p ps r o hr =>
    return .fn p (← ps.mapM fun (m, t) => do pure (m, ← renameTy env t)) (← renameTy env r) o hr

/-- A qualified variant name `E.V` in a pattern: the enum name is qualified (SPEC-v3 §1). -/
def renameQual (env : Env) (q : String) : String :=
  match q.splitOn "." with
  | [e, v] => s!"{env.qualify e}.{v}"
  | _ => q

mutual
partial def renameE (env : Env) : Expr → M Expr
  | .ident p n => return .ident p (← env.variable p n)
  | .unary p op a => return .unary p op (← renameE env a)
  | .binary p op a b => return .binary p op (← renameE env a) (← renameE env b)
  | .call p f as => return .call p (env.qualify f) (← as.mapM (renameA env))
  | .tyCall p f ts as =>
    return .tyCall p (env.qualify f) (← ts.mapM (renameTy env)) (← as.mapM (renameA env))
  | .methodCall p r m as => do
    let as' ← as.mapM (renameA env)
    if let .ident _ y := r then
      if let some q ← env.member? p y m then return .call p q as'
    return .methodCall p (← renameE env r) m as'
  | .field p r n => do
    if let .ident _ y := r then
      if let some q ← env.member? p y n then return .ident p q
    return .field p (← renameE env r) n
  | .index p a i => return .index p (← renameE env a) (← renameE env i)
  | .ifE p c a b => return .ifE p (← renameE env c) (← renameE env a) (← b.mapM (renameE env))
  | .whenE p arms e => do
    let arms' ← arms.mapM fun (.mk q c b) => return WhenArm.mk q (← renameE env c) (← renameE env b)
    return .whenE p arms' (← e.mapM (renameE env))
  | .block p ss => return .block p (← renameSs env ss)
  | .arrayLit p es => return .arrayLit p (← es.mapM (renameE env))
  | .arrayRepeat p e n => return .arrayRepeat p (← renameE env e) (← renameLen env n)
  | .tuple p es => return .tuple p (← es.mapM (renameE env))
  | .tupleField p r k => return .tupleField p (← renameE env r) k
  | .vecCons p l n m as =>
    return .vecCons p (← renameTy env l) (← renameTy env n) m (← as.mapM (renameA env))
  | .safeMember p r n as =>
    return .safeMember p (← renameE env r) n (← as.mapM (·.mapM (renameA env)))
  | .elvis p a b => return .elvis p (← renameE env a) (← renameE env b)
  | .tryE p e => return .tryE p (← renameE env e)
  | .unwrap p e => return .unwrap p (← renameE env e)
  | .isE p e neg q => return .isE p (← renameE env e) neg (renameQual env q)
  | .whenS p subj arms el => do
    let pat : WhenPat → M WhenPat
      | .name q n => pure (.name q (renameQual env n))
      | .isV q n => pure (.isV q (renameQual env n))
      | .lit e => return .lit (← renameE env e)
    let arms' ← arms.mapM fun (.mk q ps b) => do
      return WhenSArm.mk q (← ps.mapM pat) (← renameE env b)
    return .whenS p (← renameE env subj) arms' (← el.mapM (renameE env))
  | .bufCons p t m as => return .bufCons p (← renameTy env t) m (← as.mapM (renameA env))
  | .strLit p ts es => return .strLit p ts (← es.mapM (renameE env))
  | .parReduce p g gr idx srcs body => do
    let srcs' ← srcs.mapM fun (.mk q n s z ex el) => do
      return ChunkSrc.mk q n (← renameE env s) (← renameE env z) ex el
    let inner := env.bind (idx :: srcs.map (·.name))
    return .parReduce p g (← gr.mapM (renameE env)) idx srcs' (← renameE inner body)
  | .lambda p ps body => do
    let inner := env.bind ("this" :: (ps.map (·.map (·.2))).getD ["it"])
    return .lambda p ps (← renameSs inner body)
  | .arena p body => return .arena p (← renameE env body)
  | e => pure e

partial def renameA (env : Env) : Arg → M Arg
  | .mk p n v tr => return .mk p n (← renameE env v) tr

partial def renameLV (env : Env) : LValue → M LValue
  | .var p n => return .var p (← env.variable p n)
  | .index p b i => return .index p (← renameLV env b) (← renameE env i)
  | .field p b n => return .field p (← renameLV env b) n

/-- A statement list: each binder is in scope for the statements after it. -/
partial def renameSs (env : Env) : List Stmt → M (List Stmt)
  | [] => pure []
  | s :: rest => do
    let (s', bound) ← renameS env s
    return s' :: (← renameSs (env.bind bound) rest)

/-- A statement and the names it binds for the rest of its block. -/
partial def renameS (env : Env) : Stmt → M (Stmt × List String)
  | .valDecl p n t e => return (.valDecl p n (← t.mapM (renameTy env)) (← renameE env e), [n])
  | .varDecl p n t e => return (.varDecl p n (← t.mapM (renameTy env)) (← renameE env e), [n])
  | .assign p lv op v => return (.assign p (← renameLV env lv) op (← renameE env v), [])
  | .forRange p v t lo hi body =>
    return (.forRange p v (← t.mapM (renameTy env)) (← renameE env lo) (← renameE env hi)
      (← renameSs (env.bind [v]) body), [])
  | .lanesFor p fp v t lo hi body =>
    return (.lanesFor p fp v (← t.mapM (renameTy env)) (← renameE env lo) (← renameE env hi)
      (← renameSs (env.bind [v]) body), [])
  | .whileLoop p c m body =>
    return (.whileLoop p (← renameE env c) (← m.mapM (renameE env)) (← renameSs env body), [])
  | .forIn p vs src body =>
    return (.forIn p vs (← renameE env src) (← renameSs (env.bind vs) body), [])
  | .brk p => pure (.brk p, [])
  | .ret p v => return (.ret p (← v.mapM (renameE env)), [])
  | .expr p e => return (.expr p (← renameE env e), [])
  | .valTuple p pats e => return (.valTuple p pats (← renameE env e), pats.filterMap id)
  | .forChunks p par idx srcs body => do
    let srcs' ← srcs.mapM fun (.mk q n s z ex el) => do
      return ChunkSrc.mk q n (← renameE env s) (← renameE env z) ex el
    let inner := env.bind (idx :: srcs.map (·.name))
    return (.forChunks p par idx srcs' (← renameSs inner body), [])
end

/-- `e` with its free variables renamed by `vars` (old name, new name). -/
def renameClause (vars : List (String × String)) (e : Expr) : M Expr :=
  let vars := vars.filter fun (a, b) => a != b
  if vars.isEmpty then pure e else renameE { vars } e

def renameBody (env : Env) : FunBody → M FunBody
  | .expr e => return .expr (← renameE env e)
  | .block p ss => return .block p (← renameSs env ss)
  | .none => pure .none

/-- Parameters in order: types in `tenv`; a default value sees the parameters before it
(SPEC-v3 §1.2). -/
def renameParams (tenv : Env) (ps : List Param) : M (List Param) := do
  let mut env := tenv
  let mut out : List Param := []
  for q in ps do
    out := out ++ [{ q with ty := ← renameTy tenv q.ty, default := ← q.default.mapM (renameE env) }]
    env := env.bind [q.name]
  return out

/-- Record or variant fields in order: a default value sees the fields before it. -/
def renameFields (tenv : Env) (fs : List FieldDecl) : M (List FieldDecl) := do
  let mut env := tenv
  let mut out : List FieldDecl := []
  for f in fs do
    out := out ++ [{ f with ty := ← renameTy tenv f.ty, default := ← f.default.mapM (renameE env) }]
    env := env.bind [f.name]
  return out

/-- A trait reference: `Tr`, or `Codec<Scale>` with its marker arguments. -/
def renameTraitRef (env : Env) (r : String) : String :=
  match r.splitOn "<" with
  | [n, rest] =>
    let as := ((rest.dropEnd 1).toString.splitOn ", ").map env.qualify
    s!"{env.qualify n}<{", ".intercalate as}>"
  | _ => env.qualify r

def renameBounds (env : Env) (bs : List (String × List String)) : List (String × List String) :=
  bs.map fun (v, trs) => (v, trs.map (renameTraitRef env))

/-- A function under its own name (a declaration's copy is renamed by the caller): every type,
expression and function or trait name in it. `scope`: names bound around it (`This`, the
state of an actor). -/
def renameFun (env : Env) (d : FunDecl) (scope : List String := []) : M FunDecl := do
  let tenv := env.bind (scope ++ d.tparams.map (·.2))
  let inner := tenv.bind (d.params.map (·.name) ++ d.sharedVars.map (·.name))
  -- `result` and `old` are bound in `ensures` (v1 §6.1)
  let ens := inner.bind ["result", "old"]
  let params ← renameParams tenv d.params
  let sharedVars ← renameParams tenv d.sharedVars
  let ret ← d.ret.mapM (renameTy tenv)
  let body ← renameBody inner d.body
  let requires ← d.requires.mapM fun (p, e) => do return (p, ← renameE inner e)
  let ensures ← d.ensures.mapM fun e => do
    let claim ← renameE ens e.claim
    return { e with claim }
  let decreases ← d.decreases.mapM (renameE inner)
  let invEnv := inner.bind (match d.body with | .block _ ss => Syntax.stmtNames ss | _ => [])
  let loopInvs ← d.loopInvs.mapM fun (lp, li) => do
    return (lp, { li with claim := ← renameE invEnv li.claim })
  return { d with params, sharedVars, ret, body, requires, ensures, decreases, loopInvs,
                  bounds := renameBounds env d.bounds,
                  native := d.native.map fun (p, g) => (p, env.qualify g),
                  models := d.models.map fun (p, g) => (p, env.qualify g) }

def renameLaw (env : Env) (d : LawDecl) (scope : List String := []) : M LawDecl := do
  let tenv := env.bind scope
  let params ← renameParams tenv d.params
  let claim ← renameE (tenv.bind (d.params.map (·.name))) d.claim
  return { d with params, claim }

/-- One declaration renamed in `env`; its own name becomes `env.pfx ++ name`. Every kind of
declaration has its case, so that a new one is an error here and not a declaration copied
with the names of another scope. -/
def renameDecl (env : Env) : Decl → M Decl
  | .limits p h s => pure (.limits p h s)
  | .budget p c => pure (.budget p c)
  | .sandbox p c l r => pure (.sandbox p c l r)
  | .consensus p => pure (.consensus p)
  | .loopHints hs => pure (.loopHints hs)
  | .const d => do
    let ty ← renameTy env d.ty
    let value ← renameE env d.value
    return .const { d with name := env.pfx ++ d.name, ty, value }
  | .data d => do
    let tenv := env.bind (d.tparams.map (·.2))
    let fields ← renameFields tenv d.fields
    let requires ← d.requires.mapM fun (p, e) => do
      return (p, ← renameE (tenv.bind (d.fields.map (·.name))) e)
    -- an actor's members see its state by name
    let actorMembers ← d.actorMembers.mapM (renameFun env · (d.fields.map (·.name)))
    let capMembers ← d.capMembers.mapM fun f => do
      return { ← renameFun env f with capOf := f.capOf.map (env.pfx ++ ·) }
    let members ← d.members.mapM (renameFun env ·)
    return .data { d with name := env.pfx ++ d.name, fields, requires, actorMembers, capMembers, members,
                          capModel := d.capModel.map fun (p, m) => (p, env.qualify m),
                          delegates := d.delegates.map fun (p, tr, f) => (p, renameTraitRef env tr, f) }
  | .enum d => do
    let tenv := env.bind (d.tparams.map (·.2))
    let variants ← d.variants.mapM fun v => do
      return { v with fields := ← renameFields tenv v.fields }
    let repr ← d.repr.mapM (renameTy env)
    let members ← d.members.mapM (renameFun env ·)
    return .enum { d with name := env.pfx ++ d.name, repr, variants, members }
  | .func d => return .func { ← renameFun env d with name := env.pfx ++ d.name }
  | .law d => return .law { ← renameLaw env d with name := env.pfx ++ d.name }
  | .typeAlias p n t => return .typeAlias p (env.pfx ++ n) (← renameTy env t)
  | .trait d => do
    let scope := "This" :: d.tparams.map (·.2)
    let methods ← d.methods.mapM (renameFun env · scope)
    let laws ← d.laws.mapM (renameLaw env · scope)
    return .trait { d with name := env.pfx ++ d.name, methods, laws,
                           supers := d.supers.map (renameTraitRef (env.bind scope)) }
  | .impl d => do
    let scope := "This" :: d.tparams.map (·.2)
    let head ← renameTy (env.bind scope) d.head
    let methods ← d.methods.mapM (renameFun env · scope)
    return .impl { d with trait := renameTraitRef env d.trait, head, methods,
                          bounds := renameBounds env d.bounds }
  | .module p .. => errAt p "internal error: a module inside a module"
  | .inst d => errAt d.pos "internal error: an instance inside a module"

def intTypes : List String :=
  ["Bool", "U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128"]

/-- A module parameter's type: `Bool`, an integer type, or an `Array` of one whose size is a
literal or an earlier parameter (`module F(N: U32, M: Array<U64, N>)`, §3.1 and SPEC-v3
§15). `earlier` holds the names of the parameters before this one. -/
def paramTyOk (earlier : List String) (modules : List String := []) : TypeExpr → Bool
  | .named _ n => intTypes.contains n || modules.contains n
  | .array _ (.named _ n) (.lit _) => intTypes.contains n
  | .array _ (.named _ n) (.name _ k) =>
    -- `N`, or `F.W` for an earlier parameter `F` that is an instance
    intTypes.contains n && earlier.contains ((k.splitOn ".").headD k)
  | _ => false

def isCapitalized (n : String) : Bool :=
  -- a declaration of another package is `pkg::Name` (SPEC-v3 §8.1): the source name counts
  match ((n.splitOn "::").getLastD n).toList with
  | c :: _ => c.isUpper
  | [] => false

/-- Replace every `module` and `instance` of `prog` by the instances' copies (see the module
doc). A program without either is returned unchanged. -/
def run (prog : Program) : Except String Program := do
  let isGeneric : Decl → Bool
    | .module .. | .inst _ => true
    | _ => false
  for d in prog.decls do
    if let .typeAlias p n _ := d then
      errAt p s!"`type {n}` is a module member (SPEC-v3 §16.9.2); at top level write the type itself"
  unless prog.decls.any isGeneric do return prog
  let modules := prog.decls.filterMap fun d => match d with
    | .module p n ps ds => some (n, p, ps, ds)
    | _ => none
  let topNames := prog.decls.filterMap fun d => match d with
    | .module .. | .inst _ => none
    | d => some d.name
  -- the instances, checked
  let mut insts : List (String × String × List String) := []
  for d in prog.decls do
    let .inst i := d | continue
    unless isCapitalized i.name do
      errAt i.pos s!"instance name `{i.name}` must be capitalized (write `{i.name.capitalize}`)"
    if topNames.contains i.name || insts.any (·.1 == i.name) then
      errAt i.pos s!"duplicate declaration `{i.name}`"
    let some (_, _, ps, ds) := modules.find? (·.1 == i.module)
      | errAt i.modulePos s!"unknown module `{i.module}`"
    if ps.length != i.args.length then
      errAt i.modulePos s!"module `{i.module}` takes {ps.length} arguments, got {i.args.length}"
    insts := insts ++ [(i.name, i.module, ps.map (·.name) ++ ds.map (·.name))]
  -- the modules: parameters, duplicate members, and every body walked once
  let mut seenMods : List String := []
  for (n, p, ps, ds) in modules do
    if seenMods.contains n || topNames.contains n then errAt p s!"duplicate declaration `{n}`"
    seenMods := seenMods ++ [n]
    let mut earlier : List String := []
    for q in ps do
      if q.mode != .own then
        errAt q.pos s!"module parameter `{q.name}` is passed by value (no `&` or `&mut`)"
      unless paramTyOk earlier (modules.map (·.1)) q.ty do
        errAt q.ty.pos s!"module parameter `{q.name}` must have type `Bool`, an integer type, or an `Array` of one with a literal size"
      earlier := earlier ++ [q.name]
    let mut seen : List String := ps.map (·.name)
    for d in ds do
      if seen.contains d.name then errAt d.pos s!"duplicate declaration `{d.name}` in module `{n}`"
      seen := seen ++ [d.name]
    let aliases := ps.filterMap fun q => match q.ty with
      | .named _ m => (modules.find? (·.1 == m)).map fun (_, _, mps, mds) =>
          (q.name, q.name, m, mps.map (·.name) ++ mds.map (·.name))
      | _ => none
    let env : Env := { insts, module := some n, members := seen, pfx := s!"{n}.", aliases }
    for d in ds do discard <| renameDecl env d
  -- instances in dependency order: an instance that takes another instance as an argument
  -- is expanded after it (the files of a package are merged in an order of their own, so
  -- the argument may be declared later in the merged program); a cycle is an error
  let instArgs : Decl → List (Pos × String) := fun d => match d with
    | .inst i => match modules.find? (·.1 == i.module) with
      | some (_, _, ps, _) => (ps.zip i.args).filterMap fun (q, a) => match q.ty, a with
        | .named _ m, .ident ap y =>
          if modules.any (·.1 == m) && insts.any (·.1 == y) then some (ap, y) else none
        | _, _ => none
      | none => []
    | _ => []
  let instDecls := prog.decls.filter fun d => match d with | .inst _ => true | _ => false
  let mut ordered : Array Decl := #[]
  let mut placed : List String := []
  -- each round places every instance whose instance arguments are all placed
  let mut pending := instDecls
  while !pending.isEmpty do
    let (ready, rest) := pending.partition fun d =>
      (instArgs d).all fun (_, y) => placed.contains y
    if ready.isEmpty then
      let some d := rest.head? | break
      let (ap, y) := ((instArgs d).find? fun (_, y) => !placed.contains y).getD (d.pos, d.name)
      errAt ap s!"`{y}` and `{d.name}` are instances of each other (a cycle of module parameters)"
    for d in ready do
      ordered := ordered.push d
      placed := placed ++ [d.name]
    pending := rest
  -- the program: top-level declarations renamed in place, the instances where the first
  -- one stood, in dependency order
  let mut decls : Array Decl := #[]
  let mut instsOut := false
  for d in prog.decls do
    match d with
    | .inst _ =>
      unless instsOut do
        decls := decls ++ ordered
        instsOut := true
    | d => decls := decls.push d
  -- the `type` members of every instance, in dependency order, so each is known wherever
  -- it is used (a member may use an earlier member and the members of its instance
  -- arguments)
  let mut tyAl : List (String × TypeExpr) := []
  for d in ordered.toList do
    let .inst i := d | continue
    let some (_, _, ps, ds) := modules.find? (·.1 == i.module) | continue
    let mut aliases : List (String × String × String × List String) := []
    for (q, a) in ps.zip i.args do
      let .named _ m := q.ty | continue
      unless modules.any (·.1 == m) do continue
      let .ident _ y := a | continue
      let some (_, ymod, yms) := insts.find? (·.1 == y) | continue
      aliases := aliases ++ [(q.name, y, ymod, yms)]
    for md in ds do
      let .typeAlias _ n t := md | continue
      let env : Env := { insts, module := some i.module,
                         members := ps.map (·.name) ++ ds.map (·.name), pfx := s!"{i.name}.",
                         aliases, tyAliases := tyAl }
      tyAl := tyAl ++ [(s!"{i.name}.{n}", ← renameTy env t)]
  let top : Env := { insts, tyAliases := tyAl }
  let mut out : Array Decl := #[]
  let mut done : List (String × String × List String) := []
  for d in decls.toList do
    match d with
    | .module .. => pure ()
    | .inst i =>
      let some (_, _, ps, ds) := modules.find? (·.1 == i.module) | pure ()
      -- module parameters: each argument must name an instance (placed before this one)
      let mut aliases : List (String × String × String × List String) := []
      for (q, a) in ps.zip i.args do
        let .named _ m := q.ty | continue
        unless modules.any (·.1 == m) do continue
        let .ident ap y := a
          | errAt a.pos s!"module parameter `{q.name}` of `{i.module}` takes an instance (of a module like `{m}`)"
        let some (_, ymod, yms) := done.find? (·.1 == y)
          | errAt ap s!"`{y}` is not an instance (module parameter `{q.name}` of `{i.module}`)"
        aliases := aliases ++ [(q.name, y, ymod, yms)]
      done := done ++ (insts.filter (·.1 == i.name))
      let env : Env := { insts, module := some i.module,
                         members := ps.map (·.name) ++ ds.map (·.name), pfx := s!"{i.name}.",
                         aliases, tyAliases := tyAl }
      for (q, a) in ps.zip i.args do
        if aliases.any (·.1 == q.name) then continue
        -- a size naming an earlier parameter `N` becomes `X.N`
        let ty ← renameTy env q.ty
        let value ← renameE top a
        out := out.push (.const { pos := a.pos, name := s!"{i.name}.{q.name}", ty, value })
      for md in ds do
        if let .typeAlias .. := md then continue
        out := out.push (← renameDecl env md)
    | d => out := out.push (← renameDecl top d)
  return { prog with decls := out.toList }

end Clever.Core.Instantiate
