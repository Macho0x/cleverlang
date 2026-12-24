import Clever.Backend.LLVM.Abi
import Clever.Backend.LLVM.Crypto
import Clever.Backend.LLVM.Facts
import Clever.Backend.LLVM.Borrow
import Clever.Backend.LLVM.Scalar
import Clever.Backend.LLVM.Vector
import Clever.Backend.LLVM.Linux
import Clever.Flow.Legalize
import Clever.Flow.CallGraph
import Clever.Flow.TailCall
import Clever.Flow.Heap
import Clever.Par

/-!
# Direct native Flow → LLVM IR

The unit of emission is the 64-bit, exact-width Flow dialect. Core has
already laid out enums, structs, closures, arrays and slices. Preserve its
hidden aggregate result pointers and byte offsets instead of asking LLVM
to lay out an equivalent structure a second time.
-/
namespace Clever.Backend.LLVM
open Flow

private def returnType (c : Context) (ds : List LocalId) : M String := do
  return resultTy (← ds.mapM fun d => do pure (← lookup c d).ty)

private def wipe (c : Context) : M Unit := do
  if c.secret && c.zeroize then
    for (p, n) in ← getTheState (·.buffers) do fill p "0" (toString n) true

private def target (c : Context) (name : String) : M String := do
  let some sym := c.names.get? name | throw s!"LLVM: unknown function {name}"
  return sym

def prototype (im : Import) (sig : Signature := {}) : String :=
  let params := im.params.zipIdx.map fun (t, i) =>
    (ty t ++ " " ++ extension (sig.params.getD i .unsigned) t).trimAsciiEnd.toString
  let types := match im.fixed with
    | none => params
    | some n => params.take n ++ ["..."]
  "(" ++ ", ".intercalate types ++ ")"

/-- The native variadic ABI promotes narrow trailing arguments to int.
Flow retains signedness explicitly for just these parameters. -/
private def varArgs (c : Context) (im : Import) (args : List Operand) (sig : Signature := {}) :
    M (List String) := do
  let fixed := im.fixed.getD args.length
  args.zipIdx.mapM fun (a, i) => do
    let t ← operandTy c a
    if i >= fixed then
      if let .bv w := t then
        if w.bits < 32 then
          let op := if im.varSigned.getD (i-fixed) false then "sext" else "zext"
          return s!"i32 {← cast op (toString w) "i32" (← value c a)}"
    return s!"{ty t} {extension (sig.params.getD i .unsigned) t}{← value c a}"

/-- The stack limit to hand to a recursive library function. -/
private def stackLimitArg (c : Context) : M String := do
  if let some x := c.limit then return x
  bindVal "call i64 @clv.stack.limit()"

private def call (c : Context) (kind : CallKind) (ds : List LocalId) (name : String)
    (args : List Operand) : M Unit := do
  if c.system && kind == .extern then
    if let some im := c.systemImports.get? name then
      let params ← varArgs c im args
      let r := resultTy im.results
      let sig := if im.fixed.isSome then prototype im ++ " " else ""
      let instr := s!"call {r} {sig}@{im.name}({", ".intercalate params})"
      match ds with
      | [] => emit instr
      | [d] => assign c d (← bindVal instr)
      | _ => throw s!"LLVM: unsupported multi-result platform import {name}"
      return
    let x ← privileged c name (← args.mapM (value c))
    if let [d] := ds then assign c d x
    return
  let fn ← match kind with
    | .direct => do
      let fn ← target c name
      -- inside a secret computation the caller's entry erases this frame too
      let fn := if c.secret && c.tail.isEmpty then c.secretBodies.getD name fn else fn
      pure (if c.hwCopy then c.leaves.getD name fn else fn)
    | .extern =>
      if c.bare then pure (symbol name)
      else if c.variadic.contains name then pure ("@" ++ name) else pure (importSymbol name)
  let r ← returnType c ds
  let (sig, vs) ← match kind, c.variadic.get? name with
    | .extern, some (im, words) => do pure (prototype im ++ " ", ← varArgs c im args words)
    | _, _ => do pure ("", ← args.mapM (typed c))
  let vs ← if kind == .direct && c.limited.contains name then
      do pure (vs ++ ["i64 " ++ (← stackLimitArg c)]) else pure vs
  let cc := if kind == .direct then c.cc.getD name "" else ""
  let after := if kind == .extern && !c.bare && c.variadic.contains name then " nobuiltin" else ""
  let instr := s!"call {cc}{r} {sig}{fn}({", ".intercalate vs}){after}"
  if kind == .direct && c.tail.contains name then
    wipe c
    if ds.isEmpty then
      emit ("musttail " ++ instr)
      terminate "ret void"
    else
      let x ← bindVal ("musttail " ++ instr)
      terminate s!"ret {r} {x}"
    return
  match ds with
  | [] => emit instr
  | [d] => assign c d (← bindVal instr)
  | _ =>
    let x ← bindVal instr
    for (d, i) in ds.zipIdx do assign c d (← bindVal s!"extractvalue {r} {x}, {i}")

private def ret (c : Context) (vs : List Operand) : M Unit := do
  -- If the kernel rejects exit_group, fail closed instead of returning
  -- into the successful arm of an allocation or bounds check.
  if c.exits then return ← trap c.arm
  let args ← vs.mapM (typed c)
  wipe c
  match args with
  | [] => terminate "ret void"
  | [v] => terminate ("ret " ++ v)
  | _ =>
    let t := resultTy (← vs.mapM (operandTy c))
    let mut x := "poison"
    for (a,i) in args.zipIdx do x ← bindVal s!"insertvalue {t} {x}, {a}, {i}"
    terminate s!"ret {t} {x}"

private def primitive (c : Context) (ds : List LocalId) (p : Prim) (args : List Operand) : M Unit := do
  let xs ← args.mapM (value c)
  let values ← match p with
    | .scalar s => scalar s xs
    | .vec (.reduce .mask .w8 n) =>
      let known := args.any fun | .local v => c.laneMasks.contains v | _ => false
      if c.arm && known && [16,32,64].contains n then do pure [← knownMask n xs[0]!]
      else vector c.arm c.x86Level (.reduce .mask .w8 n) xs
    | .vec v => vector c.arm c.x86Level v xs
    | .ct op => do pure [← secret op xs]
    | .float op => do pure [← floating op xs]
  if values.length != ds.length then throw s!"LLVM: result count for {p.name}"
  for (d,x) in ds.zip values do assign c d x

private def destLabel (c : Context) (name : String) : M String := do
  let some l := c.labels.lookup name | throw s!"LLVM: unknown label {name}"
  return l

private def unlikely (c : Context) (xs : List Inst) : Bool :=
  xs.any fun
    | .trap .. => true
    | .call .direct _ f _ => c.coldFns.contains f
    | _ => false

private def condBr (c : Context) (cond : Operand) (yes no : String)
    (coldYes coldNo := false) : M Unit := do
  let hint ← if coldYes != coldNo then weights coldYes
    else if let .local d := cond then
      match (← lookup c d).hint with
      | some yes => weights (!yes)
      | none => pure ""
    else pure ""
  terminate s!"br i1 {← value c cond}, label %{yes}, label %{no}{hint}"

/-- Recognize the checked add/sub idioms of Lower.binScheme when still
adjacent. Keep the intermediate definitions (an optimizer may reuse them)
and replace only the final overflow condition by the intrinsic's flag. -/
private def checked? (xs : List Inst) : Option (String × W × Operand × Operand × LocalId) :=
  match xs with
  | .bin d .add w a b :: .bin k .ult _ (.local s) x :: _ =>
    if d == s && (x == a || x == b) then some ("uadd", w, a, b, k) else none
  | .bin d op w a b :: .bin u .xor _ x y :: .bin v .xor _ p q ::
    .bin z .and _ (.local r) (.local t) :: .bin k .slt _ (.local h) (.imm _ 0) :: _ =>
    if u != r || v != t || z != h || a != x || q != .local d then none
    else if op == .add && y == .local d && p == b then some ("sadd",w,a,b,k)
    else if op == .sub && y == b && p == a then some ("ssub",w,a,b,k)
    else none
  | _ => none

/-- Limb.wordChain emits *both* sums before the two comparisons.
Recover both flags while keeping each intermediate available to Flow.
Match only fresh SSA destinations, so moving the second arithmetic
instruction before a comparison cannot change its inputs. -/
private def limbPair? (c : Context) (xs : List Inst) :
    Option (String × Operand × Operand × Operand × LocalId × LocalId × LocalId) := do
  let .bin d op .w64 a b :: .bin e op' .w64 (.local x) carry ::
      .bin lo .ult .w64 u v :: .bin hi .ult .w64 p q :: _ := xs | none
  guard (op == op' && d == x && [d,e,lo,hi].all fun i => (c.locals.get? i).any (!·.mutable))
  if op == .add && u == .local d && v == a && p == .local e && q == .local d then
    return ("uadd",a,b,carry,e,lo,hi)
  if op == .sub && u == a && v == b && p == .local d && q == carry then
    return ("usub",a,b,carry,e,lo,hi)
  none

private def simple (c : Context) : Inst → M Unit
  | .bin d op w a b => do
    if let some (r, t) := LaneBound.find? c.laneReds op a b then
      return ← assign c d (← laneTest r t (← value c (.local r.vector)))
    assign c d (← binary op w (← value c a) (← value c b) c.arm c.secret)
  | .not d w a => do assign c d (← bindVal s!"xor {w} {← value c a}, -1")
  | .zext d s t a | .trunc d s t a => do assign c d (← resize s.bits t.bits (← value c a))
  | .sext d s t a => do assign c d (← cast "sext" (toString s) (toString t) (← value c a))
  | .mov d a => do assign c d (← value c a)
  | .select d t k a b => do
    assign c d (← bindVal s!"select i1 {← value c k}, {ty t} {← value c a}, {ty t} {← value c b}")
  | .alloca d size align => do
    let p ← bindVal s!"alloca [{max 1 size} x i8], align {max 1 align}"
    fill p "0" (toString size)
    if c.secret then modify fun s => { s with buffers := (p,size) :: s.buffers }
    assign c d p
  | .dataAddr d name => do
    let some p := c.data.get? name | throw s!"LLVM: missing segment {name}"
    assign c d p
  | .addr d a => do assign c d (← addr c a)
  | .load d _ a | .vload d _ _ a => do
    let t := (← lookup c d).ty
    assign c d (← bindVal s!"load {ty t}, ptr {← addr c a true}{memoryAttrs c a}{loadRange c d t}")
  | .store _ a x | .vstore _ _ a x => do
    emit s!"store {← typed c x}, ptr {← addr c a true}{memoryAttrs c a}"
  | .memcpy dst src n => do copy "memmove" (← addr c dst) (← addr c src) (toString n)
  | .memset dst b n => do fill (← addr c dst) (toString b) (toString n)
  | .copyBytes dst src n => do copy "memcpy" (← addr c dst) (← addr c src) (← value c n)
  | .fillBytes dst b n => do fill (← addr c dst) (← value c b) (← value c n)
  | .halloc d n align => do
    let attrs := if c.bare then "align 16 " else ""
    assign c d (← bindVal s!"call {attrs}ptr @sysio_alloc(i64 {← value c n}, i32 {align})")
  | .hrealloc d p n => do
    let ptr ← match p with | none => pure "null" | some a => value c a
    let attrs := if c.bare then "align 16 " else ""
    assign c d (← bindVal s!"call {attrs}ptr @sysio_resize(ptr {ptr}, i64 {← value c n})")
  | .hfree p => do emit s!"call void @sysio_free(ptr {← value c p})"
  | .arenaEnter d => do assign c d (← bindVal "call i32 @sysio_enter()")
  | .arenaExit a => do emit s!"call void @sysio_leave(i32 {← value c a})"
  | .prim ds p args => primitive c ds p args
  | .assume cond _ => do discard <| intrinsic "assume" "void" [("i1",← value c cond)]
  | .par name ctx count => do
    let fn ← target c name
    let p ← cast "ptrtoint" "ptr" "i64" (← value c ctx)
    emit s!"call void @sysio_parallel(i64 {← value c count}, i64 {p}, i64 ptrtoint (ptr {fn} to i64))"
  | .call kind ds name args => call c kind ds name args
  | .trap .. => trap c.arm
  | .ret vs => ret c vs
  | .br l => do jump (← destLabel c l)
  | .brIf cond l => do
    let next ← fresh "bb"
    condBr c cond (← destLabel c l) next
    label next
  | .ite .. | .block .. | .loop .. | .switch .. => throw "LLVM: expected simple instruction"

/-- Flatten structured control without conflating the exit of a block
with the back edge of a loop. A musttail call terminates its own block. -/
private partial def instructions (ctx : Context) (xs : List Inst) (initial : Optimize.Facts := {}) :
    M Unit := do
  let mut c := ctx
  let mut facts := initial
  let mut rest := xs
  let mut flags : Std.HashMap LocalId String := {}
  for i in xs do
    if ← getTheState (·.closed) then break
    let here := rest
    rest := rest.drop 1
    match i with
    | .block l body =>
      let exit ← fresh "bb"
      instructions { c with labels := (l,exit) :: c.labels } body facts
      label exit
    | .loop l body =>
      let top ← fresh "bb"
      label top
      instructions { c with labels := (l,top) :: c.labels } body (forgetWrites c facts body)
    | .ite cond t e =>
      let yes ← fresh "bb"
      let no ← fresh "bb"
      let done ← fresh "bb"
      condBr c cond yes no (unlikely c t) (unlikely c e)
      label yes
      instructions c t (onEdge facts cond true)
      jump done
      label no
      instructions c e (onEdge facts cond false)
      label done
      if endsInTrapOrRet t && e.isEmpty then
        assumeEdge c facts cond false
      else if endsInTrapOrRet e && !endsInTrapOrRet t && t.isEmpty then
        assumeEdge c facts cond true
    | .switch cond w arms defBody =>
      let sv ← value c cond
      let defLbl ← fresh "swdef"
      let done ← fresh "swdone"
      let mut armLbls : List (List Nat × List Inst × String) := []
      let mut cases : List String := []
      for (ks, body) in arms do
        let lbl ← fresh "sw"
        armLbls := armLbls ++ [(ks, body, lbl)]
        for k in ks do
          cases := cases ++ [s!"    {w} {k}, label %{lbl}"]
      emit s!"switch {w} {sv}, label %{defLbl} [\n{"\n".intercalate cases}\n  ]"
      modify fun s => { s with closed := true }
      for (_, body, lbl) in armLbls do
        label lbl
        instructions c body facts
        jump done
      label defLbl
      instructions c defBody facts
      jump done
      label done
    | .bin d k w a b =>
      if let some x := flags.get? d then
        assign c d x
        flags := flags.erase d
      else if let some (op,x,y,carry,e,lo,hi) := limbPair? c here then
        let (sum,c0) ← overflow op .w64 (← value c x) (← value c y)
        assign c d sum
        let (r,c1) ← overflow op .w64 sum (← value c carry)
        flags := ((flags.insert e r).insert lo c0).insert hi c1
      else if let some (op,w,a,b,k) := checked? here then
        let (v,ov) ← overflow op w (← value c a) (← value c b)
        assign c d v
        flags := flags.insert k ov
      else
        let attr := arithmeticFlags c facts k w a b
        if attr.isEmpty then simple c i
        else assign c d (← bindVal s!"{k.mnemonic}{attr} {w} {← value c a}, {← value c b}")
    | .brIf cond _ =>
      simple c i
      assumeEdge c facts cond false
    | _ => simple c i
    facts := record c facts i
    c := withMultiple (withPointer c i) i

def validName (s : String) : Bool :=
  !s.isEmpty && !s.toList.head!.isDigit &&
    s.toList.all fun ch => ch.isAlphanum || "_.$-".toList.contains ch

/-- The symbols the platform unit shows to the linker or to code LLVM generates. -/
def external (f : Func) : Bool :=
  match f.export_ with
  | none => false
  | some n => ["sysio_boot","sysio_worker","sysio_memcpy","sysio_memmove",
      "sysio_memset","sysio_memcmp","sysio_strlen","sysio_bzero"].contains n

/-- Routines LLVM may synthesize from a loop. The body of an export with such a name must not
be turned into a call of itself. -/
private def synthesized : List String :=
  ["memcpy", "memmove", "memset", "memcmp", "bcmp", "bzero", "strlen", "wcslen", "memchr"]

/-- A generic x86-64 target turns llvm.fma into an external libm call.
Request FMA only for functions that actually use fused arithmetic. -/
partial def usesFma (xs : List Inst) : Bool := xs.any fun
  | .prim _ (.float p) _ => (p.exact matches .fma _)
  | .block _ b | .loop _ b => usesFma b
  | .ite _ t e => usesFma t || usesFma e
  | .switch _ _ arms d => arms.any (fun (_, b) => usesFma b) || usesFma d
  | _ => false

private partial def directCallsInto (acc : Array String) (xs : List Inst) : Array String :=
  xs.foldl (init := acc) fun acc i => match i with
    | .call .direct _ n _ => acc.push n
    | .block _ b | .loop _ b => directCallsInto acc b
    | .ite _ t e => directCallsInto (directCallsInto acc t) e
    | .switch _ _ arms d => directCallsInto (arms.foldl (fun acc a => directCallsInto acc a.2) acc) d
    | _ => acc

def directCalls (xs : List Inst) : List String := (directCallsInto #[] xs).toList

private partial def foreignCallsInto (acc : Array String) (xs : List Inst) : Array String :=
  xs.foldl (init := acc) fun acc i => match i with
    | .call .extern _ n _ => acc.push n
    | .block _ b | .loop _ b => foreignCallsInto acc b
    | .ite _ t e => foreignCallsInto (foreignCallsInto acc t) e
    | .switch _ _ arms d => foreignCallsInto (arms.foldl (fun acc a => foreignCallsInto acc a.2) acc) d
    | _ => acc

def foreignCalls (xs : List Inst) : List String := (foreignCallsInto #[] xs).toList

/-- Does every return of `f` give storage that no other pointer reaches: an allocation made
here (or by a function of `known`) whose address goes nowhere but the result? The shared
empty block qualifies, since nothing ever writes it. -/
partial def returnsFresh (known : Std.HashSet String) (f : Func) : Bool := Id.run do
  if f.results != [.ptr] then return false
  let rec flat (xs : List Inst) : List Inst := xs.flatMap fun
    | .block _ b | .loop _ b => flat b
    | .ite c t e => .ite c [] [] :: (flat t ++ flat e)
    | .switch c w arms d => .switch c w [] [] :: (arms.flatMap (fun (_, b) => flat b) ++ flat d)
    | i => [i]
  let is := flat f.body
  let rets := is.filterMap fun | .ret [v] => some v | _ => none
  let ids := rets.filterMap fun | .local i => some i | _ => none
  if rets.isEmpty || ids.length != rets.length then return false
  return ids.eraseDups.all fun x => !f.params.contains x && is.all fun i =>
    let source := match i with
      | .halloc .. | .hrealloc _ none _ => true
      | .dataAddr _ n => n == Heap.emptySeg
      | .call .direct _ n _ => known.contains n
      | _ => false
    let addressed := match i with
      | .load _ _ a => a.index != some (.local x)
      | .store _ a v => v != .local x && a.index != some (.local x)
      | .ret _ => true
      | _ => false
    (!(writes [i]).contains x || source) &&
      (!(reads [i]).contains x || addressed)

/-- Facts from Core and the build which Flow does not carry. -/
structure Options where
  /-- By Flow name. -/
  exports : Std.HashMap String Signature := {}
  imports : Std.HashMap String Signature := {}
  /-- Entries of secret computations and the bytes of stack to erase after each. -/
  scrub : Std.HashMap String Nat := {}
  zeroize : Bool := true
  /-- Bytes a library keeps free below the stack limit of its recursive functions. -/
  stackReserve : Nat := 262144
  /-- `HostOpts.x86Level`. -/
  x86Level : Nat := 1

private def libraryStackCheck (limit : String) (c : Context) : M Unit := do
  let frame ← cast "ptrtoint" "ptr" "i64" (← intrinsic "frameaddress.p0" "ptr" [("i32","0")])
  let ok ← bindVal s!"icmp uge i64 {frame}, {limit}"
  terminate s!"br i1 {ok}, label %body, label %overflow{← weights false}"
  label "overflow"
  trap c.arm
  label "body"

/-- Promote the last emitted `define internal ` line to `define dso_local hidden ` when needed
for cross-shard CGU visibility (avoids touching `Crypto.lean`). -/
private def promoteLastDefine (startIdx : Nat) : M Unit :=
  modify fun st =>
    if h : startIdx < st.out.size then
      let ln := st.out[startIdx]
      if ln.startsWith "define internal " then
        { st with out := st.out.set! startIdx ("define dso_local hidden " ++ (ln.drop 16).toString) }
      else st
    else st

def function (ctx : Context) (m : Flow.Module) (opts : Options) (f : Func) : M Unit := do
  let (f, tail) ← if f.musttail then
      match TailCall.normalize m f with
      | .ok g => pure (g, TailCall.group m f)
      | .error bs => throw s!"LLVM: invalid musttail call in {f.name}: {bs.map (·.why)}"
    else pure (f, [])
  let f := Legalize.expandPrims f (limbsOnly := true)
  let locals := f.locals.foldl (fun (h : Std.HashMap LocalId Local) l => h.insert l.id l) {}
  let c := { ctx with locals, tail }
  let names := f.params.map fun i => s!"%a{i}"
  let info ← borrows c f
  let isTemp (id : LocalId) : Bool := (locals.get? id).any fun (l : Local) => !l.mutable
  let c := { c with laneMasks := LaneBound.maskVectors isTemp f.body }
  let c := { c with laneReds := if c.arm then {} else
    LaneBound.reductions isTemp f.body }
  let c := { c with pointers := info.pointers, bounds := Std.HashMap.ofList f.loadBounds }
  let sym ← target c f.name
  let cc := c.cc.getD f.name ""
  let takesLimit := c.limited.contains f.name
  let params := info.params ++ (if takesLimit then ["i64 %clv.sl"] else [])
  let cpu := if c.darwin then " \"target-cpu\"=\"apple-m1\""
    else if !c.arm && c.x86Level > 1 then s!" \"target-cpu\"=\"x86-64-v{c.x86Level}\"" else ""
  let shared := "nounwind" ++ cpu
  let secretBody := c.secretBodies.get? f.name
  let fresh := c.freshFns.contains f.name
  let attr := if c.coldFns.contains f.name then "cold noinline"
    else if f.noinline || fresh || secretBody.isSome then "noinline"
    else if f.alwaysInline then "alwaysinline" else ""
  let attr := attr ++ " " ++ shared ++ (if c.exits then " noreturn" else "")
  -- Darwin loop idiom recognition can otherwise introduce a libSystem
  -- pattern fill even though the checked module supplies the byte routines.
  let attr := if c.system || f.export_.any synthesized.contains then attr ++ " \"no-builtins\""
    else if c.darwin && c.bare then attr ++ " \"no-builtin-memset_pattern16\""
    else attr
  let attr := if c.system && f.export_ == some "sysio_alloc" then attr ++ " noinline" else attr
  let fma := !c.arm && usesFma f.body
  let own := if fresh || (c.system && f.export_ == some "sysio_alloc") then
      "noalias noundef nonnull " ++ (if c.bare then "align 16 " else "")
    else if c.bare && (f.name == Heap.reserveFn || f.name == Heap.cloneFn ||
        f.name == Heap.uniqueFn || (c.system && f.export_ == some "sysio_resize")) then
      "align 16 "
    else ""
  let group := if c.crypto && !c.system then Crypto.group? c.arm f else none
  if let some g := group then
    -- every Mac has these instructions: no copy, no test, and LLVM can inline the leaf
    if c.darwin then
      let idx ← getTheState (·.out.size)
      Crypto.leaf c.arm g sym (", ".intercalate params) shared f names
      if c.cguCross.contains f.name then promoteLastDefine idx
      return
    let idx ← getTheState (·.out.size)
    Crypto.leaf c.arm g (sym ++ ".hw") (", ".intercalate params) shared f names
    if c.cguCross.contains (f.name ++ ".hw") then promoteLastDefine idx
  -- Linux: a function that uses accelerated leaves is printed twice, so that the test for
  -- the CPU runs once and the leaves are inlined into the copy which has their features.
  let used := if c.leaves.isEmpty || group.isSome || c.guarded || f.musttail then [] else
    let ns := (directCalls f.body).filter c.leaves.contains
    Crypto.groups.filter fun g => m.funcs.any fun h =>
      ns.contains h.name && ((Crypto.group? c.arm h).any (·.flag == g.flag))
  let print (c : Context) (link sym cc : String) (features : List String) (enter : M Unit) : M Unit := do
    let features := features ++ (if fma then ["+fma"] else [])
    let attr := if features.isEmpty then attr
      else attr ++ s!" \"target-features\"=\"{",".intercalate features}\""
    line s!"define {link}{cc}{own}{resultTy f.results} {sym}({", ".intercalate params}) {attr} \{"
    line "entry:"
    modify fun s => { s with closed := false, values := {}, buffers := [], next := 0 }
    enter
    if c.crypto && !c.darwin && c.system && f.export_ == some "sysio_boot" then
      emit s!"call void @clv.detect(ptr {names[0]!})"
    if !(← runtimeBody c f names) then
      for decl in info.declarations do emit decl
      for l in f.locals do
        if l.mutable then
          emit s!"%slot{l.id} = alloca {ty l.ty}"
          emit s!"store {ty l.ty} zeroinitializer, ptr %slot{l.id}"
      for (p,v) in f.params.zip names do assign c p v
      let c ← if c.guarded && !c.bare then do
          let limit ← if takesLimit then pure "%clv.sl" else stackLimitArg c
          libraryStackCheck limit c
          pure { c with limit := some limit }
        else pure c
      if c.guarded && c.bare then stackCheck c
      instructions c f.body
      unless ← getTheState (·.closed) do
        if f.results.isEmpty then ret c [] else trap c.arm
    line "}\n"
  let link := if c.system then
      if c.cguSystem && (external f || f.export_.any c.cguCross.contains) then "dso_local hidden "
      else if external f then "hidden " else "internal "
    else if secretBody.isSome then
      if c.cguCross.contains (f.name ++ ".secret") then "dso_local hidden " else "internal "
    else if c.cguCross.contains f.name then "dso_local hidden " else "internal "
  let body := secretBody.getD sym
  if used.isEmpty then
    print c link body cc [] <| match group with
      | some g => Crypto.dispatch [g] (sym ++ ".hw") f names
      | none => pure ()
  else
    print { c with hwCopy := true } "internal " (body ++ ".hw") "fastcc " (used.map (·.features c.arm)) (pure ())
    print c link body cc [] (Crypto.dispatch used (body ++ ".hw") f names)
  let passed := (f.paramTys.zip names).map (fun (t, x) => ty t ++ " " ++ x) ++
    (if takesLimit then ["i64 %clv.sl"] else [])
  if secretBody.isSome then
    -- not inlined: the attribute that clears the registers belongs to this function
    let wlink := if c.cguCross.contains f.name then "dso_local hidden " else "internal "
    line s!"define {wlink}{cc}{resultTy f.results} {sym}({", ".intercalate params}) noinline {shared} {clearRegisters} \{"
    line "entry:"
    modify fun s => { s with closed := false, next := 0 }
    let instr := s!"notail call {cc}{resultTy f.results} {body}({", ".intercalate passed})"
    let r ← if f.results.isEmpty then do emit instr; pure "" else bindVal instr
    emit s!"notail call void @clv.stack.scrub(i64 {opts.scrub.getD f.name 4096})"
    terminate (if f.results.isEmpty then "ret void" else s!"ret {resultTy f.results} {r}")
    line "}\n"
  if let some n := f.export_ then
    if !c.system && (!c.bare || n == "clever_main") then
      exportWrapper c n (if c.bare then (if c.cguSystem then "dso_local hidden " else "hidden ") else "") sym cc (shared ++ " nobuiltin \"no-builtins\"")
        f.paramTys f.results info.params names (opts.exports.getD f.name {})
        (do if takesLimit then pure ["i64 " ++ (← stackLimitArg c)] else pure [])

private partial def callbacksInto (acc : Array String) (xs : List Inst) : Array String :=
  xs.foldl (init := acc) fun acc i => match i with
    | .par n .. => acc.push n
    | .block _ b | .loop _ b => callbacksInto acc b
    | .ite _ t e => callbacksInto (callbacksInto acc t) e
    | .switch _ _ arms d => callbacksInto (arms.foldl (fun acc a => callbacksInto acc a.2) acc) d
    | _ => acc

/-- Parallel thunks and the coroutine dispatcher escape through raw pointers.
Their caller uses the platform ABI. cc 21 is preserve_nonecc, in numeric
syntax so older assemblers can also read the module. An export of the
application is an internal body behind a wrapper with the platform ABI. -/
def callbacks (xs : List Inst) : List String := (callbacksInto #[] xs).toList

def conventions (m : Flow.Module) (arm system : Bool) :
    Std.HashMap String String × Std.HashSet String := Id.run do
  let cb := Std.HashSet.ofList ("clv$dispatch" :: m.funcs.flatMap (callbacks ·.body))
  let abi (f : Func) := (system && f.export_.isSome) || cb.contains f.name
  let preserve := !m.funcs.any (fun f => (f.musttail || f.preserveNone) && abi f)
  let mut cc := {}
  let mut cold := {}
  for f in m.funcs do
    -- growing or copying a buffer is the rare arm of every push and write
    let slow := f.cold || f.name == Heap.reserveFn ||
      (system && ["die", "mapPages", "unmap"].contains f.name)
    if slow then cold := Std.HashSet.insert cold f.name
    let conv := if abi f then "" else if f.musttail || f.preserveNone then (if preserve then "cc 21 " else "")
      else if slow && coldResults f.results then coldCC arm else "fastcc "
    cc := Std.HashMap.insert cc f.name conv
  return (cc,cold)

def unit (m : Flow.Module) (arm darwin system bare single crypto : Bool) (globals : List String)
    (opts : Options := {}) (cguSystem := false) (cguCross : Std.HashSet String := {}) : M Unit := do
  let (cc,coldFns) := conventions m arm system
  let mut systemImports := {}
  if system && darwin then
    for im in m.imports do
      if let some abi := Darwin.systemImport im then
        declare s!"declare {resultTy abi.results} @{abi.name}{prototype abi}"
        systemImports := Std.HashMap.insert systemImports im.name abi
  let tag := if system then "os" else "app"
  let mut names := {}
  let taken := Std.HashSet.ofList (m.funcs.filterMap (·.export_))
  for (f,i) in m.funcs.zipIdx do
    let sym ← match f.export_ with
      | some n => do
        unless validName n do throw s!"LLVM: invalid export {n}"
        let body := "clv_f_" ++ n
        pure (if system then symbol n else if taken.contains body then s!"@{tag}.f{i}" else "@" ++ body)
      | none => pure s!"@{tag}.f{i}"
    names := Std.HashMap.insert names f.name sym
  let mut data := {}
  for (d,i) in m.datas.zipIdx do
    let n := s!"@{tag}.d{i}"
    line s!"{n} = private unnamed_addr constant [{d.bytes.size} x i8] {byteString d.bytes}, align {max 1 d.align}"
    data := Std.HashMap.insert data d.name n
  let dataAlign := Std.HashMap.ofList (m.datas.map fun d => (d.name, max 1 d.align))
  -- the members of a `@musttail` cycle replace each other's frame
  let tb := CallGraph.tailBounded m
  let recs := ((CallGraph.recursive m).erase "clv$sched$run").filter (!tb.contains ·)
  let thunks := Std.HashSet.ofList ("clv$dispatch" :: m.funcs.flatMap (callbacks ·.body))
  let limited := if bare then {} else Std.HashSet.ofList (m.funcs.filterMap fun f =>
    if recs.contains f.name && !f.musttail && !thunks.contains f.name then some f.name else none)
  if !bare && m.funcs.any (recs.contains ·.name) then stackLimit arm darwin opts.stackReserve
  let secretFns := Std.HashSet.ofList m.secretFns
  let isSecret (n : String) := secretFns.contains n || secretFns.contains (n.splitOn "$").head!
  let secretBodies := Std.HashMap.ofList (m.funcs.filterMap fun f =>
    if opts.scrub.getD f.name 0 == 0 then none else some (f.name, names.getD f.name "" ++ ".secret"))
  if !secretBodies.isEmpty then
    declare "declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)"
    line scrubber
  let leaves := if !crypto || system || darwin then {} else Std.HashMap.ofList (m.funcs.filterMap fun f =>
    if Crypto.supported arm f then some (f.name, names.getD f.name "" ++ ".hw") else none)
  let mut freshFns : Std.HashSet String := {}
  if !system then
    -- helpers call helpers: two rounds reach `clv_bytes_new` through `alloc`
    for _ in [:2] do
      freshFns := m.funcs.foldl (fun h f => if returnsFresh h f then h.insert f.name else h) freshFns
  let mut hostVar := {}
  if !bare then
    let used := Std.HashSet.ofList (m.funcs.flatMap (foreignCalls ·.body))
    for im in m.imports do
      unless used.contains im.name do continue
      unless validName im.name do throw s!"LLVM: unsupported import {im.name}"
      let sig := opts.imports.getD im.name {}
      if im.fixed.isSome then
        unless im.results.length < 2 do throw s!"LLVM: variadic import {im.name} returns a tuple"
        declare s!"declare {resultTy im.results} @{im.name}{prototype im sig} nobuiltin"
        hostVar := Std.HashMap.insert hostVar im.name (im, sig)
      else importShim { arm, darwin, system, names, data } im sig
  let variadic := hostVar
  -- Every function is printed by a task with a state of its own. Only alias scopes are
  -- numbered across the module, so each task gets a range, by the same count on every run.
  let mut next ← getTheState (·.nextScope)
  let mut jobs := #[]
  for f in m.funcs do
    jobs := jobs.push (f, next)
    next := next + f.extents.length + 1
  modify fun s => { s with nextScope := next }
  let render (job : Func × Nat) : Except String (String × Std.HashSet String) := do
    let (f, scope) := job
    let c : Context := {
      arm, darwin, system, systemImports, single, crypto, names, data, globals, bare, variadic, cc, coldFns, dataAlign,
      limited, secretBodies, leaves, freshFns, zeroize := opts.zeroize, cguCross, cguSystem
      x86Level := opts.x86Level
      exits := system && f.name == "die"
      guarded := recs.contains f.name
      secret := isSecret f.name }
    match (function c m opts f).run { nextScope := scope } with
    | .error e => throw s!"in {f.name}: {e}"
    | .ok (_, st) =>
      if st.nextScope > scope + f.extents.length + 1 then throw s!"in {f.name}: LLVM: alias scope count"
      return ("\n".intercalate st.out.toList, st.decls)
  for (text, decls) in ← Par.parMapE render jobs do
    modify fun s => { s with out := s.out.push text, decls := decls.fold (·.insert ·) s.decls }

structure Runtime where
  sandbox : Option Sandbox := none

  single : Bool := false
  flow : Flow.Module
  globals : List (String × Nat × Nat)
  args : List (Array UInt8)

/-- Emit a single module. Without the platform runtime the result is relocatable
library IR whose imports and heap operations are supplied by its embedder. -/
def emitLLVM (app : Flow.Module) (arm : Bool) (runtime : Option Runtime := none) (darwin := false)
    (opts : Options := {}) : Except String String := do
  let render : M Unit := do
    line s!"target datalayout = \"{dataLayout arm darwin}\""
    line s!"target triple = \"{triple arm darwin}\""
    -- Every Mac has the crypto instructions. A Linux executable asks its CPU at start.
    let crypto := (runtime.isSome || darwin) && app.funcs.any (Crypto.supported arm)
    if crypto && !darwin then Crypto.probe arm
    if let some rt := runtime then
      -- Rosetta rejects a non-page-aligned, entirely zero-file-size
      -- writable PT_LOAD. Keep one file-backed byte next to .bss.
      unless arm do
        line "@clv.writable = internal global i8 1"
        line "@llvm.used = appending global [1 x ptr] [ptr @clv.writable], section \"llvm.metadata\""
      for (name, bytes, _) in rt.globals do
        line s!"@{name} = internal global [{bytes} x i8] zeroinitializer, align 64"
      if rt.single then line "@clv.local = internal global ptr null, align 8"
      else if darwin then line "@clv.local = internal thread_local global ptr null, align 8"
      unit rt.flow arm darwin true true rt.single crypto (rt.globals.map Prod.fst)
      let some (_,main) := app.exports.find? (·.1 == "clever_main") | throw "LLVM: missing main"
      entry arm darwin rt.args main.results rt.sandbox
    else
      -- The embedder's heap traps when it is out of memory: it never returns null.
      for sig in ["noalias noundef nonnull ptr @sysio_alloc(i64 noundef, i32 noundef) nounwind allocsize(0)",
                  "noalias noundef nonnull ptr @sysio_resize(ptr noundef, i64 noundef) nounwind allocsize(1)",
                  "void @sysio_free(ptr) nounwind",
                  "i32 @sysio_enter() nounwind","void @sysio_leave(i32) nounwind",
                  "void @sysio_parallel(i64, i64, i64) nounwind"] do
        declare ("declare " ++ sig)
    unit app arm darwin false runtime.isSome false crypto [] opts
  let (_,st) ← render.run {}
  return "\n".intercalate (st.out.toList ++ st.decls.toList.mergeSort) ++ "\n"

end Clever.Backend.LLVM
