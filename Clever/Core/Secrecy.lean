import Clever.Par
import Clever.Core.Walk
import Clever.Prim.Hw
import Clever.Syntax.Tests
import Std.Data.HashMap

/-!
# Clever.Core.Secrecy — secret-data checker (SPEC-v1 §9)

Owner: Safety/Parallel. `Driver.frontend` runs `check` after Elab. Elab erased `Secret<..>`
from every type and kept the declared labels beside it (`Param.labels`, `Func.retLabels`,
`Func.bindLabels`, `FieldDef.labels`). This pass

1. infers a label for every expression (two labels, `public ⊑ secret`; an array, slice or
   tuple has one label per element type / component; a record's labels are those of its
   declaration);
2. rejects what §9.2 forbids, each message naming the rule:
   *no secret control flow*, *no secret addresses*, *no secret traps*,
   *no secret in `requires`*, *no leak by typing*;
3. removes `declassify` (the identity) and gives the result the public label;
4. rewrites the two places where a secret `Bool` turns into data (§9.5):
   `select(c, a, b)` with a secret `c` becomes `ctSelect(ctBool(c), a, b)`, and
   `c.toUN()` becomes `ctBool(c)` (truncated or extended to `UN`).
   When `c` is a `val`, a by-value parameter or a tuple component, the barrier is a new
   `val c$ct = ctBool(c)` at its definition, so a loop that selects on one condition pays
   for one barrier.

A `Bool` can reach data only through `select` or a cast (`if`, `when`, `&&`, `||` on a
secret are rejected), so barriers at those two points cover hand-written masks too
(`0u64 -% (x < y).toU64()`). The result of a secret comparison is **not** separately
barriered: `ctBool` returns a `U64` that must stay wide to be opaque (`Clever/Prim/Ct.lean`),
and a comparison result is consumed as a `Bool`.

Inside `law` claims and `ensures` clauses nothing is rejected and no barrier is inserted (a
claim is not executed); `declassify` is still removed. A `requires` clause is executed at
every call, so it may not mention a secret at all.

A call of a hardware intrinsic takes secrets in any parameter and then gives only secrets
(§8.3, `intrinsicCall`); other functions are not label-polymorphic.

`&mut` borrows are invariant: the argument must have exactly the declared labels. A public
buffer passed as `&mut Slice<Secret<U8>>` would receive secrets, and a secret one passed as
`&mut Bytes` would be read as public.

Not proven. What the checker guarantees is stated in §9.4 and tested (`tests/cases/sec_*`,
`err_sec_*`, `tests/sec/run.sh`).
-/

namespace Clever.Core.Secrecy

open Clever (Pos)

/-! ## Labels -/

partial def anySecret : Labels → Bool
  | .leaf s => s
  | .elems e => anySecret e
  | .tuple es => es.any anySecret

/-- Give `l` the shape of `ty`: a leaf on an aggregate labels every element; a record's
labels come from its declaration, so a record value itself is a public leaf. -/
partial def norm (ty : Ty) (l : Labels) : Labels :=
  match ty, l with
  | .array e _, .elems x | .slice e, .elems x => .elems (norm e x)
  | .array e _, .leaf s | .slice e, .leaf s => .elems (norm e (.leaf s))
  | .tuple ts, .tuple ls =>
    .tuple ((ts.zip (ls ++ List.replicate (ts.length - ls.length) Labels.pub)).map
      fun (t, x) => norm t x)
  | .tuple ts, .leaf s => .tuple (ts.map (norm · (.leaf s)))
  | .record _, _ | .unit, _ => .leaf false
  | _, l => .leaf (anySecret l)

partial def join : Labels → Labels → Labels
  | .leaf a, .leaf b => .leaf (a || b)
  | .elems a, .elems b => .elems (join a b)
  | .tuple as, .tuple bs => .tuple ((as.zip bs).map fun (a, b) => join a b)
  | .leaf false, x | x, .leaf false => x
  | a, b => .leaf (anySecret a || anySecret b)

/-- `a ⊑ b`: a value labelled `a` may be used where `b` is declared. -/
partial def le : Labels → Labels → Bool
  | .leaf a, .leaf b => !a || b
  | .elems a, .elems b => le a b
  | .tuple as, .tuple bs => as.length == bs.length && (as.zip bs).all fun (a, b) => le a b
  | a, _ => !anySecret a

def elemOf : Labels → Labels
  | .elems x => x
  | l => l

def sec (l : Labels) : Bool := anySecret l

def displayName (n : String) : String := (n.splitOn "'").headD n

/-- Name of the mask variable of a `Bool` binder. `$` cannot occur in a source name. -/
def maskName (n : String) : String := n ++ "$ct"

/-- Is `f` a CPU intrinsic (`Clever/Prelude/hw.clv`)? `checkConstantTime` checks each with
every value secret, so a call may pass secrets to it. The GPU intrinsics also carry `hw`;
they compute on public values only. -/
def isCpuIntrinsic (f : Func) : Bool := f.hw.any fun n => (Prim.Hw.find? n).isSome

/-! ## The pass -/

structure Ctx where
  prog    : Program
  /-- `prog.funcIndex`. -/
  funcs   : Std.HashMap String Func
  fname   : String := ""
  /-- Inside a claim (`law`, `ensures`) or a `requires` clause: reject nothing, insert no
  barrier. -/
  lenient : Bool := false
  retTy   : Ty := .unit
  retL    : Labels := .pub
  /-- Declared labels of annotated bindings. -/
  bind    : List (String × Labels) := []
  /-- `none`: give every secret `Bool` binder a mask variable (first run, to learn which
  are used). `some s`: only those in `s`. -/
  hoist   : Option (List String) := none

structure St where
  env  : Std.HashMap String Labels := {}
  /-- `Bool` binder ↦ its mask variable. -/
  mask : Std.HashMap String String := {}
  /-- Binders whose mask variable was read. -/
  used : List String := []
  /-- A secret scalar was evaluated (for `requires`). -/
  sawSecret : Bool := false
  pos  : Pos := {}
  /-- Positions (of the enclosing statement or call) of the `declassify`s removed. -/
  declass : List Pos := []
  /-- Barriers (`ctBool`) and masked selects (`ctSelect`) inserted. -/
  barriers : Nat := 0
  ctSelects : Nat := 0

abbrev M := ReaderT Ctx (StateT St (Except String))

def fail {α : Type} (rule msg : String) : M α := do
  throw ((← get).pos.errorAt s!"{rule}: {msg} (in `{(← read).fname}`)")

/-- Reject unless in a claim. -/
def reject (rule msg : String) : M Unit := do
  unless (← read).lenient do fail rule msg

def setPos (p : Pos) : M Unit := modify fun s => { s with pos := p }

def labelOf (n : String) : M Labels := do pure (((← get).env[n]?).getD .pub)

def bind (n : String) (ty : Ty) (l : Labels) : M Unit :=
  modify fun s => { s with env := s.env.insert n (norm ty l) }

def note (ty : Ty) (l : Labels) : M Unit := do
  if sec l && !ty.isAggregate && !ty.isSlice && !ty.isTuple then
    modify fun s => { s with sawSecret := true }

def fieldLabels (r : String) (idx : Nat) (ty : Ty) : M Labels := do
  match (← read).prog.findData? r with
  | some d => pure (norm ty ((d.fields[idx]?.map (·.labels)).getD .pub))
  | none => pure .pub

/-- The `U64` mask of the secret `Bool` expression `c`: its mask variable if it has one,
otherwise a barrier here. -/
def maskExpr (c : Expr) : M Expr := do
  match c with
  | .prim _ (.ct .ctBool) _ => pure c
  | .var _ n _ =>
    match (← get).mask[n]? with
    | some m =>
      modify fun s => { s with used := if s.used.contains n then s.used else n :: s.used }
      pure (.var .u64 m .own)
    | none => barrier c
  | _ => barrier c
where
  barrier (c : Expr) : M Expr := do
    modify fun s => { s with barriers := s.barriers + 1 }
    pure (.prim .u64 (.ct .ctBool) [c])

/-- Should the binder `n` (a secret `Bool`) get a mask variable? If so, register it and
return the statement that defines it. -/
def hoistMask (n : String) : M (List Stmt) := do
  if (← read).lenient then return []
  let want := match (← read).hoist with
    | none => true
    | some s => s.contains n
  if !want then return []
  let m := maskName n
  modify fun s => { s with mask := s.mask.insert n m, barriers := s.barriers + 1 }
  pure [.let (← get).pos m .u64 false (.prim .u64 (.ct .ctBool) [.var .bool n .own])]

private def opName : BinOp → String := BinOp.toString

mutual

partial def expr (e : Expr) : M (Expr × Labels) := do
  let (e', l) ← exprCore e
  note e.ty l
  pure (e', l)

partial def exprCore (e : Expr) : M (Expr × Labels) := do
  match e with
  | .lit .. | .boolLit .. | .unit .. | .const .. | .unreachable .. => pure (e, .pub)
  | .var t n _ => pure (e, norm t (← labelOf n))
  | .unary t op a =>
    let (a', l) ← expr a
    pure (.unary t op a', l)
  | .binary t p op a b =>
    setPos p
    let (a', la) ← expr a
    let (b', lb) ← expr b
    setPos p
    let l := join la lb
    if sec l then
      match op with
      | .addChecked | .subChecked | .mulChecked | .saddChecked | .ssubChecked | .smulChecked =>
        reject "no secret traps" s!"checked `{opName op}` with a secret operand; write `{opName op}%`"
      | .udivChecked | .uremChecked | .udivNZ | .uremNZ | .sdivChecked | .sremChecked =>
        reject "no secret traps" s!"`{opName op}` with a secret operand (it traps on zero and its time depends on the operands)"
      | .shlChecked | .lshrChecked | .shlInRange | .lshrInRange | .ashrChecked | .ashrInRange =>
        if sec lb then
          reject "no secret traps" s!"`{opName op}` by a secret amount"
      | .and | .or =>
        reject "no secret control flow" s!"`{opName op}` with a secret operand; write `{if op == .and then "&" else "|"}`, which evaluates both sides"
      | _ => pure ()
    pure (.binary t p op a' b', norm t l)
  | .cast t k a =>
    let (a', l) ← expr a
    if k == .checked && sec l then
      reject "no secret traps" "`.checked..()` of a secret (it traps when the value does not fit); use `.trunc..()`"
    if k == .boolToUInt && sec l && !(← read).lenient then
      -- (c) of §9.5: the bit leaves the barrier as a U64 and never becomes a `Bool` again
      let m ← maskExpr a'
      let r := match t with
        | .uint .w64 => m
        | .uint .w128 => .cast t .zext m
        | _ => .cast t .trunc m
      pure (r, norm t l)
    else pure (.cast t k a', norm t l)
  | .intrinsic t op args =>
    let rs ← args.mapM expr
    let l := rs.foldl (fun acc r => join acc (.leaf (sec r.2))) .pub
    if (op == .rotl || op == .rotr) then
      if let some r := rs[1]? then
        if sec r.2 then reject "no secret traps" s!"`{op.name}` by a secret amount"
    pure (.intrinsic t op (rs.map (·.1)), norm t l)
  | .call t p callee args =>
    setPos p
    let some f := (← read).funcs[callee]?
      | throw (p.errorAt s!"Secrecy: unknown function {callee}")
    if isCpuIntrinsic f then
      let (out, l) ← intrinsicCall p f args
      return (.call t p callee out, norm t l)
    let mut out : List CallArg := []
    for (a, q) in args.zip f.params do
      let want := norm q.ty q.labels
      let leak (got : Labels) : M Unit := do
        setPos p
        unless le got want do
          reject "no leak by typing" s!"secret argument for the public parameter `{displayName q.name}` of `{callee}`"
      match a with
      | .val x =>
        let (x', l) ← expr x
        leak (norm q.ty l)
        out := out ++ [.val x']
      | .refTemp x =>
        let (x', l) ← expr x
        leak (norm q.ty l)
        out := out ++ [.refTemp x']
      | .ref pl =>
        let (pl', l) ← place pl
        leak (norm q.ty l)
        out := out ++ [.ref pl']
      | .refMut pl =>
        let (pl', l) ← place pl
        setPos p
        let got := norm q.ty l
        unless le got want do
          reject "no leak by typing" s!"secret memory borrowed as the public `&mut` parameter `{displayName q.name}` of `{callee}`"
        unless le want got do
          reject "no leak by typing" s!"public memory borrowed as the `&mut` parameter `{displayName q.name}` of `{callee}`, which is declared secret: the callee could store secrets in it (declare the memory Secret<..>)"
        out := out ++ [.refMut pl']
    setPos p
    pure (.call t p callee out, norm t f.retLabels)
  | .field t recv r name idx =>
    let (recv', _) ← expr recv
    pure (.field t recv' r name idx, ← fieldLabels r idx t)
  | .index t p arr idx chk =>
    setPos p
    let (arr', la) ← expr arr
    let (idx', li) ← expr idx
    setPos p
    if sec li then reject "no secret addresses" "secret index"
    pure (.index t p arr' idx' chk, norm t (elemOf la))
  | .record t name fields =>
    let mut out : List Expr := []
    let mut k := 0
    for fe in fields do
      let (fe', l) ← expr fe
      let want ← fieldLabels name k fe.ty
      unless le (norm fe.ty l) want do
        reject "no leak by typing" s!"secret value for a public field of `{name}` (field {k})"
      out := out ++ [fe']
      k := k + 1
    pure (.record t name out, .pub)
  | .arrayLit t es =>
    let rs ← es.mapM expr
    let l := rs.foldl (fun acc r => join acc r.2) .pub
    pure (.arrayLit t (rs.map (·.1)), norm t (.elems l))
  | .arrayRepeat t x n =>
    let (x', l) ← expr x
    pure (.arrayRepeat t x' n, norm t (.elems l))
  | .ite t c a b =>
    let (c', lc) ← expr c
    if sec lc then
      reject "no secret control flow" "secret condition of `if` / `when`; use `select(c, a, b)`"
    let (a', la) ← expr a
    let (b', lb) ← expr b
    pure (.ite t c' a' b', norm t (join la lb))
  | .block t ss r =>
    let ss' ← stmts ss
    let (r', l) ← expr r
    pure (.block t ss' r', l)
  | .prim t p args =>
    let rs ← args.mapM expr
    let args' := rs.map (·.1)
    let all := rs.foldl (fun acc r => acc || sec r.2) false
    match p, args', rs with
    | .ct (.declassify _), [a], _ =>
      unless (← read).lenient do
        modify fun s => { s with declass := s.declass ++ [s.pos] }
      pure (a, norm t .pub)
    | .scalar (.ctz _), _, (_, l) :: _ | .scalar (.clz _), _, (_, l) :: _ =>
      if sec l then
        reject "no secret control flow"
          s!"`{p.name}` of a secret operand (its C lowering tests for zero, and its time is not specified)"
      pure (.prim t p args', norm t (.leaf all))
    | .scalar (.select vt), [c, a, b], (_, lc) :: _ =>
      if sec lc && !(← read).lenient then
        modify fun s => { s with ctSelects := s.ctSelects + 1 }
        pure (.prim t (.ct (.ctSelect vt)) [← maskExpr c, a, b], norm t (.leaf true))
      else pure (.prim t p args', norm t (.leaf all))
    | .scalar (.limb .sqrNModPM256), _, _ =>
      if rs.getLast?.any (fun r => sec r.2) then
        reject "no secret control flow" "`sqrNModPM256` requires a public iteration count"
      pure (.prim t p args', norm t (.leaf all))
    | .scalar (.limb _), _, _ =>
      -- The carry and borrow are words. All lowerings use fixed register arithmetic.
      pure (.prim t p args', norm t (.leaf all))
    | .vec (.compress _), _, _ =>
      if all then
        reject "no secret addresses"
          s!"`{p.name}` with a secret operand (its lowering indexes lookup tables and branches on the mask)"
      pure (.prim t p args', norm t (.leaf all))
    | .vec (.compressWide ..), _, [_, (_, mask)] =>
      -- Compaction uses register lookups or fixed lanes. Only the count depends solely on the mask.
      pure (.prim t p args', norm t (.tuple [.leaf all, mask]))
    | .vec (.lookup _ _), _, [_, (_, li)] =>
      if sec li then
        reject "no secret addresses"
          s!"`{p.name}` with a secret index (its lowering may index a table by the index lanes{if p.name == "lookup16" then "; `tbl16` does not" else ""})"
      pure (.prim t p args', norm t (.leaf all))
    | .vec (.mulLane ..), _, _ | .vec (.mulAcc ..), _, _ | .vec (.mulWideS ..), _, _ =>
      -- Register arithmetic with compile-time lane indices, also in portable lowering.
      pure (.prim t p args', norm t (.leaf all))
    | _, _, _ => pure (.prim t p args', norm t (.leaf all))
  | .tuple t es =>
    let rs ← es.mapM expr
    pure (.tuple t (rs.map (·.1)), .tuple (rs.map (·.2)))
  | .ofPlace t pl =>
    let (pl', l) ← place pl
    pure (.ofPlace t pl', norm t l)
  | .sliceOp t p op places args chk =>
    setPos p
    let prs ← places.mapM place
    let ars ← args.mapM expr
    setPos p
    let e' := Expr.sliceOp t p op (prs.map (·.1)) (ars.map (·.1)) chk
    let pl (k : Nat) : Labels := elemOf ((prs[k]?.map (·.2)).getD .pub)
    let al (k : Nat) : Labels := (ars[k]?.map (·.2)).getD .pub
    match op with
    | .len | .plainTy _ | .wordTy _ => pure (e', .pub)
    | .load .. =>
      if sec (al 0) then reject "no secret addresses" "secret load offset"
      pure (e', norm t (pl 0))
    | .store .. =>
      if sec (al 0) then reject "no secret addresses" "secret store offset"
      unless le (.leaf (sec (al 1))) (.leaf (sec (pl 0))) do
        reject "no leak by typing" "secret value stored into public memory"
      pure (e', .pub)
    | .vload .. =>
      if sec (al 0) then reject "no secret addresses" "secret load offset"
      pure (e', norm t (pl 0))
    | .vstore .. =>
      -- arguments: the vector, then the offset
      if sec (al 1) then reject "no secret addresses" "secret store offset"
      unless le (.leaf (sec (al 0))) (.leaf (sec (pl 0))) do
        reject "no leak by typing" "secret value stored into public memory"
      pure (e', .pub)
    | .copyFrom =>
      unless le (pl 1) (pl 0) do
        reject "no leak by typing" "secret memory copied into public memory"
      pure (e', .pub)
    | .fill =>
      unless le (al 0) (pl 0) do
        reject "no leak by typing" "secret value stored into public memory"
      pure (e', .pub)
    | .disjoint =>
      -- the range starts and lengths of two views decide a branch (v2 §4.2)
      if (List.range 4).any (sec ∘ al) then reject "no secret addresses" "secret view offset"
      pure (e', .pub)
    -- `Buf` operations (SPEC-v3 §2.2): a `Buf`'s elements are public; its length and
    -- capacity decide allocations, so no secret may reach them
    | .bufPush | .bufPushInt .. | .bufResize | .bufResizeUninit | .bufAppend | .bufTruncate
    | .bufWithCap
    | .bufZeros | .bufOfSlice | .bufSwap =>
      if (List.range args.length).any (sec ∘ al) then
        reject "no leak by typing" "secret value stored into a Buf (its elements are public)"
      if (List.range places.length).any fun k => sec (pl k) then
        reject "no leak by typing" "secret memory copied into a Buf (its elements are public)"
      pure (e', .pub)
    | .bufNew | .bufLit _ | .bufShare => pure (e', .pub)
    -- `arena { body }` (SPEC-v3 §2.6): the body's value and label
    | .arena => pure (e', al 0)
    -- unsafe code (SPEC-v3 §11.4): no secret address, offset or size; what is loaded is
    -- public (raw memory carries no labels), a stored value must be public
    | .rawAlloc | .rawFree | .rawLoad | .rawStore | .rawOffset =>
      if sec (al 0) || sec (al 1) then reject "no secret addresses" "secret address, offset or size of unsafe memory"
      if op == .rawStore && sec (al 2) then reject "no leak by typing" "secret value stored into unsafe memory"
      pure (e', .pub)
    -- an atomic (SPEC-v3 §10.12) holds public values: other tasks read it
    | .atomic _ =>
      if sec (al 0) || sec (al 1) then reject "no leak by typing" "secret value stored into an Atomic (it is shared with other tasks)"
      pure (e', .pub)
  -- sum types (SPEC-v3 §1): every field of a variant is public (Elab rejects `Secret` in a
  -- variant field), so the tag a `when` branches on is public
  | .construct t v args =>
    let rs ← args.mapM expr
    if rs.any (sec ·.2) then
      reject "no leak by typing" "secret value for a field of an enum variant (enum fields are public)"
    pure (.construct t v (rs.map (·.1)), .pub)
  | .cases t s arms d =>
    let (s', _) ← expr s
    let arms' ← arms.mapM fun a => do
      let (b, l) ← expr a.body
      pure (CaseArm.mk a.variants b, l)
    let d' ← d.mapM expr
    let l := (arms'.map (·.2) ++ d'.toList.map (·.2)).foldl join .pub
    pure (.cases t s' (arms'.map (·.1)) (d'.map (·.1)), norm t l)
  | .variantField t x v k =>
    let (x', _) ← expr x
    pure (.variantField t x' v k, .pub)
  | .unwrapFail .. => pure (e, .pub)

/-- A call of a CPU intrinsic (§8.3): its parameters take any label. If one argument is
secret, every result is, and so must be all the memory it writes. -/
partial def intrinsicCall (p : Pos) (f : Func) (args : List CallArg) :
    M (List CallArg × Labels) := do
  let mut out : List CallArg := []
  let mut secret := false
  let mut written : List (String × Ty × Labels) := []
  for (a, q) in args.zip f.params do
    let (a', l) ← match a with
      | .val x => do let (x', l) ← expr x; pure (CallArg.val x', l)
      | .refTemp x => do let (x', l) ← expr x; pure (CallArg.refTemp x', l)
      | .ref pl => do let (pl', l) ← place pl; pure (CallArg.ref pl', l)
      | .refMut pl => do let (pl', l) ← place pl; pure (CallArg.refMut pl', l)
    let l := norm q.ty l
    secret := secret || sec l
    if a matches .refMut _ then written := written ++ [(q.name, q.ty, l)]
    out := out ++ [a']
  setPos p
  if secret then
    for (n, ty, l) in written do
      unless le (norm ty (.leaf true)) l do
        reject "no leak by typing" s!"public memory borrowed as the `&mut` parameter `{displayName n}` of the intrinsic `{f.name}`, which also takes a secret: it could store secrets in it (declare the memory Secret<..>)"
  pure (out, .leaf secret)

partial def place (p : Place) : M (Place × Labels) := do
  match p with
  | .var t n _ => pure (p, norm t (← labelOf n))
  | .const .. => pure (p, .pub)
  | .index t pos base idx chk =>
    let (base', lb) ← place base
    let (idx', li) ← expr idx
    setPos pos
    if sec li then reject "no secret addresses" "secret index"
    pure (.index t pos base' idx' chk, norm t (elemOf lb))
  | .field t base r name idx =>
    let (base', _) ← place base
    pure (.field t base' r name idx, ← fieldLabels r idx t)
  | .variantField t base v k =>
    let (base', _) ← place base
    pure (.variantField t base' v k, .pub)
  | .sub t pos base off n chk =>
    let (base', lb) ← place base
    let (off', lo) ← expr off
    let (n', ln) ← expr n
    setPos pos
    if sec lo || sec ln then reject "no secret addresses" "secret `sub` offset or length"
    pure (.sub t pos base' off' n' chk, norm t lb)
  | .records t pos base off n chk =>
    let (base', lb) ← place base
    let (off', lo) ← expr off
    let (n', ln) ← expr n
    setPos pos
    if sec lo || sec ln then reject "no secret addresses" "secret `records` offset or count"
    -- a record's fields carry their own declared labels; a view of secret memory would
    -- relabel it, so v2 only views public memory as records (SPEC-v2 §4.4)
    if sec lb then reject "no leak by typing" "`records` view of secret memory"
    pure (.records t pos base' off' n' chk, norm t lb)

partial def stmts (ss : List Stmt) : M (List Stmt) := do
  let mut out : List Stmt := []
  for s in ss do out := out ++ (← stmt s)
  pure out

partial def stmt (s : Stmt) : M (List Stmt) := do
  setPos s.pos
  match s with
  | .let p name ty mutable init =>
    let (init', l) ← expr init
    setPos p
    let l := norm ty l
    let l ← match (← read).bind.lookup name with
      | some d =>
        let d := norm ty d
        unless le l d do
          reject "no leak by typing" s!"secret value for `{displayName name}`, which is declared public; declare it Secret<..>"
        pure d
      | none => pure l
    bind name ty l
    let extra ← if !mutable && ty == .bool && sec l then hoistMask name else pure []
    pure (.let p name ty mutable init' :: extra)
  | .letTuple p names init =>
    let (init', l) ← expr init
    setPos p
    let ls := match l with
      | .tuple ls => ls
      | l => names.map fun _ => l
    let mut extra : List Stmt := []
    for ((n?, t), l) in names.zip ls do
      if let some n := n? then
        bind n t l
        if t == .bool && sec l then extra := extra ++ (← hoistMask n)
    pure (.letTuple p names init' :: extra)
  | .assign p pl v =>
    let (pl', lp) ← place pl
    let (v', lv) ← expr v
    setPos p
    unless le (norm pl.ty lv) lp do
      let r := pl.root
      let declared := ((← read).bind.lookup r).isSome
      let isParam := match pl with
        | .var _ _ m => m != .own
        | _ => pl.rootMode != .own
      if declared || isParam then
        reject "no leak by typing" s!"secret value stored into `{displayName r}`, which is declared public"
      else
        reject "no leak by typing" s!"secret value assigned to `{displayName r}`, whose label was inferred public; annotate the variable as Secret<..>"
    pure [.assign p pl' v']
  | .forRange p var w lo hi body =>
    let (lo', ll) ← expr lo
    let (hi', lh) ← expr hi
    setPos p
    if sec ll || sec lh then reject "no secret control flow" "secret `for` bound"
    bind var (.uint w) .pub
    pure [.forRange p var w lo' hi' (← stmts body)]
  | .ret p v =>
    let (v', l) ← expr v
    setPos p
    let c ← read
    unless le (norm c.retTy l) c.retL do
      reject "no leak by typing" s!"secret value returned from `{c.fname}`, whose result is public; declare the result Secret<..> or use `declassify`"
    pure [.ret p v']
  | .expr p e =>
    let (e', _) ← expr e
    pure [.expr p e']
  | .forChunks p par idx srcs body =>
    let mut srcs' : List ChunkBind := []
    for c in srcs do
      match c with
      | .mk name src elem n mode =>
        let (src', l) ← match n, src with
          -- the run-time chunk size of `par for (i, c in X.chunks(n))` (see `ParOutline`)
          | 0, .sub t sp base off size chk => do
            let (base', lb) ← place base
            let (size', ls) ← expr size
            setPos p
            if sec ls then reject "no secret control flow" "secret `chunks` size"
            pure (Place.sub t sp base' off size' chk, lb)
          | _, _ => place src
        bind name (if n == 0 then .slice elem else .array elem n) (.elems (elemOf l))
        srcs' := srcs' ++ [.mk name src' elem n mode]
    bind idx .u64 .pub
    pure [.forChunks p par idx srcs' (← stmts body)]
  | .while p c m body =>
    let (c', lc) ← expr c
    let (m', lm) ← match m with
      | some m => do let (m', lm) ← expr m; pure (some m', lm)
      | none => pure (none, Labels.pub)
    setPos p
    if sec lc then reject "no secret control flow" "secret `while` condition"
    if sec lm then reject "no secret traps" "secret `decreases` measure (the measure check traps when it does not decrease)"
    pure [.while p c' m' (← stmts body)]
  | .brk p => pure [.brk p]

end

/-- What the pass did to one function (for `clever secrets` and the trust report, §12). -/
structure FuncReport where
  name : String
  /-- Parameters with a secret label, and whether the result has one. -/
  secretParams : List String := []
  secretResult : Bool := false
  /-- Every `declassify`, by the position of its statement or call. Each one is an
  assumption: nothing checks that the value may be public. -/
  declassify : List Pos := []
  barriers : Nat := 0
  ctSelects : Nat := 0
  deriving Repr, Inhabited

/-- Run the pass over one function body. Returns the new function, the `Bool` binders
whose mask variable was read, the report, and whether a mask variable was made that nothing
read (else a run that makes only the read ones is this run). -/
def runFunc (prog : Program) (funcs : Std.HashMap String Func) (f : Func) (hoist : Option (List String)) :
    Except String (Func × List String × FuncReport × Bool) := do
  -- an in-source test (`Syntax.Tests`, only in the program `clever test` builds) is checked
  -- like a law's claim: it may compare secrets, it is never compiled. No source can declare
  -- such a name (`Parser.checkReserved`)
  let ctx : Ctx := { prog, funcs, fname := f.name, retTy := f.ret, retL := norm f.ret f.retLabels,
                     bind := f.bindLabels, hoist, lenient := Syntax.Tests.isTestFn f.name }
  let act : M Func := do
    setPos f.pos
    for q in f.params do bind q.name q.ty q.labels
    -- a `requires` clause runs at every call: it may not mention a secret (§9.2)
    let mut reqs : List Requires := []
    for r in f.requires do
      setPos r.pos
      modify fun s => { s with sawSecret := false }
      let (c, _) ← withReader (fun c => { c with lenient := true }) (expr r.clause)
      if (← get).sawSecret then
        setPos r.pos
        fail "no secret in `requires`" s!"the clause `{r.text}` mentions a secret value"
      reqs := reqs ++ [{ r with clause := c }]
    -- claims: labels are inferred, nothing is rejected, no barrier is inserted
    let mut enss : List Ensures := []
    for e in f.ensures do
      let saved := (← get).env
      let (c, _) ← withReader (fun c => { c with lenient := true }) (expr e.claim)
      modify fun s => { s with env := saved }
      enss := enss ++ [{ e with claim := c }]
    let body ← match f.body with
      | none => pure none
      | some b =>
        setPos f.pos
        -- barriers of secret by-value `Bool` parameters go at function entry
        let mut entry : List Stmt := []
        for q in f.params do
          if q.mode == .own && q.ty == .bool && sec (norm q.ty q.labels) then
            entry := entry ++ (← hoistMask q.name)
        let (b', l) ← expr b
        setPos f.pos
        unless le (norm f.ret l) (norm f.ret f.retLabels) do
          reject "no leak by typing" s!"secret value returned from `{f.name}`, whose result is public; declare the result Secret<..> or use `declassify`"
        let b' := if entry.isEmpty then b' else match b' with
          | .block t ss r => .block t (entry ++ ss) r
          | e => .block e.ty entry e
        pure (some b')
    pure { f with body, requires := reqs, ensures := enss }
  let (f', st) ← (act.run ctx).run {}
  let rep : FuncReport := {
    name := f.name
    secretParams := (f.params.filter fun q => sec (norm q.ty q.labels)).map (displayName ·.name)
    secretResult := sec (norm f.ret f.retLabels)
    declassify := st.declass, barriers := st.barriers, ctSelects := st.ctSelects }
  pure (f', st.used, rep, st.mask.keys.any (!st.used.contains ·))

def checkFunc (prog : Program) (funcs : Std.HashMap String Func) (f : Func) : Except String (Func × FuncReport) := do
  -- first run: every secret `Bool` binder gets a mask variable; keep those that are read
  let (f₁, used, rep₁, unread) ← runFunc prog funcs f none
  unless unread do return (f₁, rep₁)
  let (f', _, rep, _) ← runFunc prog funcs f (some used)
  pure (f', rep)

def checkLaw (prog : Program) (funcs : Std.HashMap String Func) (l : Law) :
    Except String Law := do
  let ctx : Ctx := { prog, funcs, fname := l.name, lenient := true }
  let act : M Law := do
    for q in l.params do bind q.name q.ty q.labels
    let (c, _) ← expr l.claim
    pure { l with claim := c }
  let (l', _) ← (act.run ctx).run {}
  pure l'

/-! ## Constant-time intrinsics (§8.3)

An intrinsic of the CPU table (`Prim.Hw.table`) is written without `Secret`: its parameters
and helpers are declared public. `checkConstantTime` checks its body once more with every
parameter, result and annotated variable of it and of the functions it calls labelled
secret. -/

/-- The functions that run when a CPU intrinsic does. -/
def intrinsicClosure (p : Program) : List Func := Id.run do
  let mut out : List Func := []
  let mut work := p.funcs.filter isCpuIntrinsic
  while !work.isEmpty do
    let f := work.head!
    work := work.tail
    if out.any (·.name == f.name) then continue
    out := out ++ [f]
    work := work ++ (((f.body.map Expr.callees).getD []).filterMap p.findFunc?)
  return out

/-- A type whose labels are all its own: a record's are those of its declaration. -/
partial def labelledHere : Ty → Bool
  | .bool | .uint _ | .sint _ | .float .. | .vec .. | .unit => true
  | .array e _ | .slice e => labelledHere e
  | .tuple ts => ts.all labelledHere
  | _ => false

def secretCopy (f : Func) : Func :=
  { f with
    params := f.params.map fun q => { q with labels := .leaf true }
    retLabels := .leaf true
    bindLabels := f.bindLabels.map fun (n, _) => (n, .leaf true) }

/-- Every CPU intrinsic of `p` accepts secrets: its body, with every value secret, obeys
§9.2, removes no label and needs no barrier (the body is compiled without one, as code over
public values is). -/
def checkConstantTime (p : Program) : Except String Unit := do
  let fs := intrinsicClosure p
  if fs.isEmpty then return
  let names := fs.map (·.name)
  let p' := { p with funcs := p.funcs.map fun f => if names.contains f.name then secretCopy f else f }
  for f in fs do
    let bad {α : Type} (m : String) : Except String α :=
      throw (f.pos.errorAt s!"`{f.name}` is (part of) a hardware intrinsic, which must be constant time (SPEC-v1 §8.3): {m}")
    unless (f.ret :: f.params.map (·.ty)).all labelledHere do
      bad "a parameter or result whose labels come from a declaration"
    if f.body.isNone then bad "it has no body"
    match runFunc p' p'.funcIndex (secretCopy f) (some []) with
    | .error e => bad e
    | .ok (_, _, rep, _) =>
      unless rep.declassify.isEmpty do bad "`declassify`"
      unless rep.barriers == 0 && rep.ctSelects == 0 do bad "a `Bool` becomes data"

/-- Check the secrecy rules and return the program with `declassify` removed and the
barriers inserted, and what was done per function. A program without any `Secret<..>` and
without `declassify` comes back unchanged. -/
def checkWithReport (p : Program) : Except String (Program × List FuncReport) := do
  checkConstantTime p
  -- every function on its own, in parallel tasks (the first error in program order is the
  -- error, as with `mapM`)
  let funcs := p.funcIndex
  let rs := (← Par.parMapE (checkFunc p funcs) p.funcs.toArray).toList
  let laws ← p.laws.mapM (checkLaw p funcs)
  pure ({ p with funcs := rs.map (·.1), laws }, rs.map (·.2))

def check (p : Program) : Except String Program := do
  pure (← checkWithReport p).1

end Clever.Core.Secrecy
