import Clever.Flow.Executor
import Clever.Flow.ParThunk
import Clever.Flow.Unswitch
import Std.Data.HashMap

/-!
# Clever.Flow.Coro — `suspend` functions as state machines (SPEC-v3 §10.5, owner `concurrency`)

`Lower` lowers a `suspend fun` like any function; its suspension points are calls of the
scheduler operations Elab declared as externs (`clv$await$T`, `clv$scopeEnd`) and calls of
other `suspend` functions. This pass, run at the end of `Lower.lowerProgramWith`, turns every
such function `f` into two ordinary Flow functions:

* `f$new(params..) -> ptr` allocates `f`'s **frame** (a heap block, so it counts against the
  heap limit like any allocation) and stores the parameters in it;
* `f$step(frame, s) -> U64` runs `f` from where it last stopped until it returns (0, the
  result stored at offset 16 of the frame) or reaches a suspension point that cannot
  complete yet (1 if it made progress in this call, 2 if not; `Executor` uses that to find
  deadlocks and to pick only runnable tasks).

**Frame.** `{state : U64, _, result : 16 bytes}`, then `f`'s `alloca`s (so addresses of its
stack memory stay valid across suspensions: a task's `&` captures point into its parent's
frame), then one save slot per local. State 0 is "not started"; state `k` is "suspended at
point `k`".

**Resuming in structured code.** Points are numbered in program order, so the points inside
any instruction form a range. Every instruction list that contains points starts with a
dispatch: `brIf (state in range of item j) Bj`, where block `Bj` ends right before item
`j`, so a resumed step skips straight to the item holding its point; an `ite` holding a
point takes the branch that holds it; a loop is re-entered at its start and its body
dispatches again. Reaching the point clears the state, so later iterations run normally.
The locals a step may read before writing them (all but `stepLocals`) are restored from the
frame at entry and saved before every pending return (they are all mutable here). Ghost
code (SPEC-v2 §1.3) is dropped first: a resumed step skips the ghost blocks before its
point, and saving their locals in the frame would make ghost code observable. A point first
starts its operation (creates the child frame) only when it is not resuming, then polls it.

**Spawn** (`X$spawn(scope, captures..)`) becomes `X$new(captures..)` and
`Executor.add(s, frame, fn(X), scope)`; `clv$scopeBegin` becomes `Executor.scopeBegin`.
An exported `suspend fun f` becomes the plain export `f(params)`, which runs
`f$seeded(seed, params)`: a scheduler with that seed, `f`'s body as task 0, run to the end.
-/

namespace Clever.Flow.Coro

open Executor

def saveMarker : String := "clv$coro$save"

/-- What a call stands for. -/
inductive Op where
  | await | scopeEnd | scopeBegin
  | spawn (task : String)
  | child (callee : String)
  | start (actor : String)
  | send (actor member : String)
  | chanNew | chanSend | chanRecv
  | ioWait (tag : Nat)
  /-- a read wait bounded by a deadline (`clvWaitReadUntil`) -/
  | ioWaitUntil
  | plain

/-- An actor class as `Lower` lays it out: its state record's size and field offsets, and
the members that are sent messages (a member's index is its message number). -/
structure ActorInfo where
  name    : String
  size    : Nat
  offsets : List Nat
  members : List String
  /-- The element size of each member's result when it is a heap value (§10.11). -/
  resultEsz : List (Option Nat) := []
  /-- The heap fields of the state: offset and element size (§10.11). -/
  heapFields : List (Nat × Nat) := []
  deriving Inhabited

def alignUp (n a : Nat) : Nat := (n + a - 1) / a * a

def slotSize : VTy → Nat
  | .bv .w128 => 16
  | .bv _ | .ptr => 8
  | .vec l n => alignUp (l.bytes * n) 16

/-- Layout of an actor message block: `{next : ptr, member : U64, done : U64, _, result, args..}`.
Sizes the result slot dynamically (`max 16 (slotSize resTy)`) and each argument slot
(`max 16 (slotSize argTy)`) so values larger than 16 bytes (e.g. wide `Vec`) never overlap. -/
def msgLayout (resTys argTys : List VTy) : Except String (Nat × List Nat) := do
  if resTys.length > 1 then throw "Coro: actor member with several results"
  let resSize := match resTys with | [t] => max 16 (slotSize t) | _ => 16
  let mut off := 32 + resSize
  let mut argOffs : List Nat := []
  for ty in argTys do
    argOffs := argOffs ++ [off]
    off := off + max 16 (slotSize ty)
  pure (off, argOffs)

structure Ctx where
  /-- Names of the transformed functions (callers use `bodyName`). -/
  susp : List String
  /-- Exported suspend functions, renamed `f$body`. -/
  entries : List String
  /-- Task roots (entry bodies, spawn bodies, actors `A$actor`) and their function ids. -/
  fnids : List (String × Nat)
  actors : List ActorInfo := []
  /-- Precomputed `(totalMsgSize, argOffsets)` per actor member (`A$member`). -/
  actorMsgLayouts : Std.HashMap String (Nat × List Nat) := {}
  /-- By-value aggregate parameters `(flowParamLocalId, byteSize)` per suspend function,
  copied into the coroutine frame by `f$new` so spawned tasks never alias caller stack slots. -/
  ownRecs : Std.HashMap String (List (Nat × Nat)) := {}

def bodyName (c : Ctx) (f : String) : String := if c.entries.contains f then f ++ "$body" else f

def classify (c : Ctx) : Inst → Op
  | .call .extern _ n _ =>
    if n == "clv$scopeEnd" then .scopeEnd
    else if n == "clv$scopeBegin" then .scopeBegin
    else if n.startsWith "clv$await$" then .await
    else if n == "clv$channel$new" then .chanNew
    else if n.startsWith "clv$chsend$" then .chanSend
    else if n.startsWith "clv$chrecv$" then .chanRecv
    else if n == "clv$io$waitRead" then .ioWait keyIoRead
    else if n == "clv$io$waitWrite" then .ioWait keyIoWrite
    else if n == "clv$io$waitReadUntil" then .ioWaitUntil
    else if n == "clv$timer$wait" then .ioWait keyTimer
    else if n.startsWith "clv$start$" then .start (String.ofList (n.toList.drop "clv$start$".length))
    else if n.startsWith "clv$send$" then
      match n.splitOn "$" with
      | [_, _, a, m] => .send a m
      | _ => .plain
    else if n.endsWith "$spawn" then .spawn (String.ofList (n.toList.take (n.length - "$spawn".length)))
    else .plain
  | .call .direct _ n _ => if c.susp.contains n then .child (bodyName c n) else .plain
  | _ => .plain

structure TS where
  locals : Array Local
  next   : Nat
  point  : Nat := 0
  labels : Nat := 0
  /-- Locals added by the pass that must survive a suspension (child frames). -/
  saved  : Array LocalId := #[]
  fr     : LocalId := 0
  s      : LocalId := 0
  rs     : LocalId := 0
  moved  : LocalId := 0
  allocs : Std.HashMap LocalId Nat := {}
  /-- The destinations of the spawns whose `Task` nobody reads (`detachedSpawns`). -/
  detached : List LocalId := []

abbrev TM := ReaderT Ctx (StateT TS (Except String))

def newLocal (ty : VTy) (name : String) : TM LocalId := do
  let st ← get
  let id := st.next
  set { st with next := id + 1, locals := st.locals.push { id, name, ty, mutable := true } }
  pure id

def newLabel (base : String) : TM String := do
  let st ← get
  set { st with labels := st.labels + 1 }
  pure s!"coro_{base}{st.labels}"

def tyOf (id : LocalId) : TM VTy := do
  match (← get).locals.find? (·.id == id) with
  | some l => pure l.ty
  | none => throw s!"Coro: unknown local {id}"

/-- Load / store a local of type `ty` at `a`. -/
def loadAt (d : LocalId) (ty : VTy) (a : Addr) : Inst :=
  match ty with
  | .bv w => .load d w a
  | .ptr => .load d .w64 a
  | .vec l n => .vload d l n a

def storeAt (ty : VTy) (a : Addr) (v : Operand) : Inst :=
  match ty with
  | .bv w => .store w a v
  | .ptr => .store .w64 a v
  | .vec l n => .vstore l n a v

/-- `rs ∈ [lo, hi]` into a fresh `bv 1`. -/
def inRange (lo hi : Nat) : TM (List Inst × Operand) := do
  let rs := (← get).rs
  if lo == hi then
    let c ← newLocal (.bv .w1) "at"
    pure ([.bin c .eq .w64 (.local rs) (.imm .w64 lo)], .local c)
  else
    let a ← newLocal (.bv .w1) "ge"
    let b ← newLocal (.bv .w1) "le"
    let c ← newLocal (.bv .w1) "in"
    pure ([.bin a .uge .w64 (.local rs) (.imm .w64 lo), .bin b .ule .w64 (.local rs) (.imm .w64 hi),
           .bin c .and .w1 (.local a) (.local b)], .local c)

def merge : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | none, r | r, none => r
  | some (a, b), some (c, d) => some (min a c, max b d)

/-- Suspend at point `k`: save, record the point, report progress or `st`. Status 3 (one-shot
I/O or timer wait) is always preserved so a parent's `moved` flag never downgrades it to 1. -/
def pending (k : Nat) (st : Operand) : TM (List Inst) := do
  let s ← get
  let is3 ← newLocal (.bv .w1) "mustBlock"
  let r1 ← newLocal (.bv .w64) "poll1"
  let r ← newLocal (.bv .w64) "poll"
  pure [.call .direct [] saveMarker [], .store .w64 { base := .local s.fr, offset := frState } (.imm .w64 k),
        .select r1 (.bv .w64) (.local s.moved) (.imm .w64 1) st,
        .bin is3 .eq .w64 st (.imm .w64 3),
        .select r (.bv .w64) (.local is3) (.imm .w64 3) (.local r1),
        .ret [.local r]]

/-- Enter / leave the section of shared scheduler state (`Executor.lockFn`). -/
def lockI : TM Inst := do pure (.call .direct [] lockFn [.local (← get).s])
/-- `waitid(s, tag + id)` / `sigid(s, tag + id)` (`Executor.waitIdFn`). -/
def keyed (fn : String) (tag : Nat) (id : Operand) : TM (List Inst) := do
  let k ← newLocal (.bv .w64) "key"
  pure [.bin k .add .w64 id (.imm .w64 tag), .call .direct [] fn [.local (← get).s, .local k]]
def unlockI : TM Inst := do pure (.call .direct [] unlockFn [.local (← get).s])

def nextPoint : TM Nat := do
  let st ← get
  set { st with point := st.point + 1 }
  pure (st.point + 1)

/-- Read the result of a finished frame `f` into `ds`. -/
def readResult (ds : List LocalId) (f : Operand) (off : Nat := frResult) : TM (List Inst) := do
  match ds with
  | [d] => pure [loadAt d (← tyOf d) { base := f, offset := off }]
  | [] => pure []
  | _ => throw "Coro: a suspend function with several results"

/-- The allocas of a body, in order. -/
partial def allocasOf (xs : List Inst) : List (LocalId × Nat × Nat) := xs.flatMap fun
  | .alloca d n a => [(d, n, a)]
  | .block _ b | .loop _ b => allocasOf b
  | .ite _ t e => allocasOf t ++ allocasOf e
  | .switch _ _ as d => allocasOf (as.flatMap (·.2) ++ d)
  | _ => []

/-! ### Detached spawns

A spawn's `Task` is read only through the record `Lower` stores it in. When every use of a
spawn's destination is a store into an `alloca` that nothing ever reads (no load, address,
copy or call), nobody can await the task: it is *detached*, and its frame and slot are
freed once it finishes (`Executor.sweepFunc`) instead of at the end of its scope. Every
instruction is matched (no wildcard), so a new kind of read cannot be missed. -/

inductive Occ where
  /-- the base of an address that is only written through -/
  | wr
  /-- the value of a store at offset `_` of local `b` (no index) -/
  | val (b : LocalId)
  | other
  deriving BEq

def opLocals : Operand → List LocalId
  | .local x => [x]
  | _ => []

def occOther (os : List Operand) : List (LocalId × Occ) := (os.flatMap opLocals).map (·, Occ.other)
def occRead (a : Addr) : List (LocalId × Occ) := occOther (a.base :: a.index.toList)
def occWrite (a : Addr) : List (LocalId × Occ) :=
  (opLocals a.base).map (·, Occ.wr) ++ occOther a.index.toList

partial def occs : Inst → List (LocalId × Occ)
  | .bin _ _ _ a b => occOther [a, b]
  | .not _ _ a | .zext _ _ _ a | .trunc _ _ _ a | .sext _ _ _ a | .mov _ a => occOther [a]
  | .select _ _ c a b => occOther [c, a, b]
  | .alloca .. | .dataAddr .. | .trap .. | .br _ | .arenaEnter _ => []
  | .addr _ a | .load _ _ a | .vload _ _ _ a => occRead a
  | .store _ a v | .vstore _ _ a v =>
    (match v, a.base, a.index with
     | .local x, .local b, none => [(x, Occ.val b)]
     | _, _, _ => occOther [v]) ++ occWrite a
  | .memcpy d src _ => occWrite d ++ occRead src
  | .memset d _ _ => occWrite d
  | .prim _ _ args | .call _ _ _ args | .ret args => occOther args
  | .assume c _ | .brIf c _ | .hfree c | .arenaExit c => occOther [c]
  | .par _ c n => occOther [c, n]
  | .copyBytes d src n => occWrite d ++ occRead src ++ occOther [n]
  | .fillBytes d b n => occWrite d ++ occOther [b, n]
  | .block _ b | .loop _ b => b.flatMap occs
  | .ite c t e => occOther [c] ++ t.flatMap occs ++ e.flatMap occs
  | .switch c _ arms d => occOther [c] ++ arms.flatMap (·.2.flatMap occs) ++ d.flatMap occs
  | .halloc _ n _ => occOther [n]
  | .hrealloc _ p n => occOther (n :: p.toList)

/-- The spawn destinations of `body` that are detached. -/
partial def detachedSpawns (c : Ctx) (body : List Inst) : List LocalId :=
  let all := body.flatMap occs
  let allocs := (allocasOf body).map (·.1)
  let usesOf (x : LocalId) : List Occ := all.filterMap fun (y, o) => if y == x then some o else none
  let deadRec (b : LocalId) : Bool := allocs.contains b && (usesOf b).all (· == Occ.wr)
  let rec dests : Inst → List LocalId
    | i@(.call _ ds _ _) => match classify c i with
      | .spawn _ => ds
      | _ => []
    | .block _ b | .loop _ b => b.flatMap dests
    | .ite _ t e => t.flatMap dests ++ e.flatMap dests
    | .switch _ _ arms d => arms.flatMap (·.2.flatMap dests) ++ d.flatMap dests
    | _ => []
  (body.flatMap dests).filter fun d =>
    (usesOf d).all fun | .val b => deadRec b | _ => false

mutual
partial def trList (xs : List Inst) : TM (List Inst × Option (Nat × Nat)) := do
  let mut segs : Array (List Inst) := #[[]]
  let mut ranges : Array (Nat × Nat) := #[]
  let mut all : Option (Nat × Nat) := none
  for i in xs do
    let (code, r) ← trInst i
    match r with
    | none => segs := segs.modify (segs.size - 1) (· ++ code)
    | some rg =>
      ranges := ranges.push rg
      segs := segs.push code
      all := merge all (some rg)
  if ranges.isEmpty then return (segs[0]!, none)
  let mut labs : Array String := #[]
  for _ in ranges do labs := labs.push (← newLabel "res")
  let mut dispatch : List Inst := []
  for (rg, l) in ranges.toList.zip labs.toList do
    let (code, c) ← inRange rg.1 rg.2
    dispatch := dispatch ++ code ++ [.brIf c l]
  let mut nest := dispatch ++ segs[0]!
  for k in [0:ranges.size] do
    nest := [.block labs[k]! nest] ++ segs[k + 1]!
  pure (nest, all)

partial def trInst (i : Inst) : TM (List Inst × Option (Nat × Nat)) := do
  let c ← read
  let st ← get
  match i with
  | .block l b =>
    let (b', r) ← trList b
    pure ([.block l b'], r)
  | .loop l b =>
    let (b', r) ← trList b
    pure ([.loop l b'], r)
  | .ite cond t e =>
    let (t', rt) ← trList t
    let (e', re) ← trList e
    if rt.isNone && re.isNone then return ([.ite cond t' e'], none)
    let mut code : List Inst := []
    let c2 ← newLocal (.bv .w1) "branch"
    match rt, re with
    | some (a, b), _ =>
      let (cc, inT) ← inRange a b
      code := cc
      match re with
      | some (a2, b2) =>
        let (cc2, inE) ← inRange a2 b2
        let c1 ← newLocal (.bv .w1) "branch"
        code := code ++ cc2 ++ [.select c1 (.bv .w1) inE (.imm .w1 0) cond,
                                .select c2 (.bv .w1) inT (.imm .w1 1) (.local c1)]
      | none => code := code ++ [.select c2 (.bv .w1) inT (.imm .w1 1) cond]
    | none, some (a, b) =>
      let (cc, inE) ← inRange a b
      code := cc ++ [.select c2 (.bv .w1) inE (.imm .w1 0) cond]
    | none, none => pure ()
    pure (code ++ [.ite (.local c2) t' e'], merge rt re)
  | .alloca d _ _ =>
    match st.allocs[d]? with
    | some off => pure ([.addr d { base := .local st.fr, offset := off }], none)
    | none => throw "Coro: alloca without a frame slot"
  | .ret vals =>
    let store ← match vals with
      | [v] =>
        let ty ← match v with
          | .local id => tyOf id
          | .imm w _ => pure (VTy.bv w)
        -- a heap result (SPEC-v3 §10.11) is marked, so the scope that frees a task's
        -- frame drops it (every `await` cloned it)
        let mark := if ty == .ptr then [Inst.store .w64 { base := .local st.fr, offset := frHeapResult } (.imm .w64 1)] else []
        pure (storeAt ty { base := .local st.fr, offset := frResult } v :: mark)
      | [] => pure []
      | _ => throw "Coro: a suspend function with several results"
    pure (store ++ [.ret [.imm .w64 0]], none)
  | .call _ ds _ args =>
    match classify (← read) i with
    | .plain => pure ([i], none)
    | .start a =>
      let some info := c.actors.find? (·.name == a) | throw s!"Coro: unknown actor {a}"
      let some fid := c.fnids.lookup (a ++ "$actor") | throw s!"Coro: actor {a} has no task id"
      let some sp := args.head? | throw "Coro: start without a state"
      let blk ← newLocal .ptr "actor"
      pure ([.halloc blk (.imm .w64 (32 + info.size)) 16,
             .memcpy { base := .local blk, offset := 32 } { base := sp } info.size,
             ← lockI, .call .direct ds addFn [.local st.s, .local blk, .imm .w64 fid, .imm .w64 0],
             ← unlockI], none)
    | .send a m =>
      let some info := c.actors.find? (·.name == a) | throw s!"Coro: unknown actor {a}"
      let some j := info.members.idxOf? m | throw s!"Coro: actor {a} has no member {m}"
      let some (msgSize, argOffs) := c.actorMsgLayouts[a ++ "$" ++ m]?
        | throw s!"Coro: missing message layout for actor {a}.{m}"
      let some id := args.head? | throw "Coro: send without an actor"
      unless args.tail.length == argOffs.length do
        throw s!"Coro: actor {a}.{m} argument count mismatch"
      let k ← nextPoint
      let msg ← newLocal .ptr "msg"
      modify fun s => { s with saved := s.saved.push msg }
      let isk ← newLocal (.bv .w1) "resuming"
      let mut post : List Inst := [.halloc msg (.imm .w64 msgSize) 16,
        .store .w64 { base := .local msg, offset := 8 } (.imm .w64 j)]
      for (v, off) in args.tail.zip argOffs do
        let ty ← match v with
          | .local id => tyOf id
          | .imm w _ => pure (VTy.bv w)
        post := post ++ [storeAt ty { base := .local msg, offset := off } v]
      post := post ++ [← lockI, .call .direct [] postFn [.local st.s, id, .local msg], ← unlockI,
                       .mov st.moved (.imm .w1 1)]
      let dn ← newLocal (.bv .w64) "done"
      let z ← newLocal (.bv .w1) "waiting"
      let pend ← pending k (.imm .w64 2)
      let rd ← readResult ds (.local msg) (off := 32)
      pure ([.bin isk .eq .w64 (.local st.rs) (.imm .w64 k), .ite (.local isk) [] post,
             .mov st.rs (.imm .w64 0), ← lockI,
             .load dn .w64 { base := .local msg, offset := 16 },
             .bin z .eq .w64 (.local dn) (.imm .w64 0),
             .ite (.local z) ([.call .direct [] waitPtrFn [.local st.s, .local msg], ← unlockI] ++ pend)
               [← unlockI]] ++ rd ++
            [.hfree (.local msg), .mov st.moved (.imm .w1 1)], some (k, k))
    | .chanNew =>
      let some cap := args.head? | throw "Coro: channel without a capacity"
      pure ([← lockI, .call .direct ds chanNewFn [.local st.s, cap], ← unlockI], none)
    | .chanSend | .chanRecv =>
      let send := (match classify (← read) i with | .chanSend => true | _ => false)
      let k ← nextPoint
      let some id := args.head? | throw "Coro: channel operation without a channel"
      let ch ← newLocal .ptr "chan"
      let cap ← newLocal (.bv .w64) "cap"
      let len ← newLocal (.bv .w64) "len"
      let hd ← newLocal (.bv .w64) "head"
      let blocked ← newLocal (.bv .w1) "blocked"
      let pend ← pending k (.imm .w64 2)
      let chO : Operand := .local ch
      let lk ← lockI
      let ul ← unlockI
      -- a sender waits for space and signals an element; a receiver the other way round
      let wt ← keyed waitIdFn (if send then keyChanSpace else keyChan) id
      let sg ← keyed sigIdFn (if send then keyChan else keyChanSpace) id
      let pend := wt ++ ul :: pend
      let pre : List Inst := [.mov st.rs (.imm .w64 0), lk, .call .direct [ch] taskFrameFn [.local st.s, id],
        .load cap .w64 { base := chO, offset := 0 }, .load len .w64 { base := chO, offset := 8 },
        .load hd .w64 { base := chO, offset := 16 }]
      if send then
        let some v := args[1]? | throw "Coro: send without a value"
        let ty ← match v with
          | .local id => tyOf id
          | .imm w _ => pure (VTy.bv w)
        if slotSize ty > 16 then
          throw s!"Coro: channel element type {ty} exceeds 16-byte slot size"
        let sum ← newLocal (.bv .w64) "end"
        let pos ← newLocal (.bv .w64) "pos"
        let l1 ← newLocal (.bv .w64) "len1"
        pure (pre ++ [.bin blocked .uge .w64 (.local len) (.local cap), .ite (.local blocked) pend [],
               .bin sum .add .w64 (.local hd) (.local len), .bin pos .urem .w64 (.local sum) (.local cap),
               storeAt ty { base := chO, index := some (.local pos), scale := 16, offset := 32 } v] ++
               -- a channel of heap values (§10.11) is marked: its leftovers are dropped at the end
               (if ty == .ptr then [Inst.store .w64 { base := chO, offset := 24 } (.imm .w64 1)] else []) ++ [
               .bin l1 .add .w64 (.local len) (.imm .w64 1), .store .w64 { base := chO, offset := 8 } (.local l1)] ++
               sg ++ [ul, .mov st.moved (.imm .w1 1)], some (k, k))
      else
        let [d] := ds | throw "Coro: receive without a result"
        let dty ← tyOf d
        if slotSize dty > 16 then
          throw s!"Coro: channel element type {dty} exceeds 16-byte slot size"
        let h1 ← newLocal (.bv .w64) "head1"
        let h2 ← newLocal (.bv .w64) "head2"
        let l1 ← newLocal (.bv .w64) "len1"
        pure (pre ++ [.bin blocked .eq .w64 (.local len) (.imm .w64 0), .ite (.local blocked) pend [],
               loadAt d dty { base := chO, index := some (.local hd), scale := 16, offset := 32 },
               .bin h1 .add .w64 (.local hd) (.imm .w64 1), .bin h2 .urem .w64 (.local h1) (.local cap),
               .store .w64 { base := chO, offset := 16 } (.local h2),
               .bin l1 .sub .w64 (.local len) (.imm .w64 1), .store .w64 { base := chO, offset := 8 } (.local l1)] ++
               sg ++ [ul, .mov st.moved (.imm .w1 1)], some (k, k))
    | .ioWait tag =>
      let k ← nextPoint
      let some v := args.head? | throw "Coro: ioWait without an argument"
      let isk ← newLocal (.bv .w1) "resuming"
      let masked ← newLocal (.bv .w64) "masked"
      let key ← newLocal (.bv .w64) "key"
      let wstatus ← newLocal (.bv .w64) "wstatus"
      let maskVal : Nat := (1 <<< 60) - 1
      let suspBody : List Inst :=
        [.bin masked .and .w64 v (.imm .w64 maskVal),
         .bin key .or .w64 (.local masked) (.imm .w64 tag),
         .call .direct [] waitIdFn [.local st.s, .local key],
         .call .direct [wstatus] waitStatusFn [.local st.s],
         .call .direct [] saveMarker [],
         .store .w64 { base := .local st.fr, offset := frState } (.imm .w64 k),
         .ret [.local wstatus]]
      pure ([.bin isk .eq .w64 (.local st.rs) (.imm .w64 k),
             .mov st.rs (.imm .w64 0),
             .ite (.local isk) [.mov st.moved (.imm .w1 1)] suspBody], some (k, k))
    | .ioWaitUntil =>
      -- as `ioWait keyIoRead`, the key coming from `ioKeyFn`: the runtime registers the
      -- deadline with the readiness wait (one wake: data, close or expiry), or answers the
      -- `poll` timer key when it cannot combine them
      let k ← nextPoint
      let [fd, dl, poll] := args | throw "Coro: clvWaitReadUntil takes three arguments"
      let isk ← newLocal (.bv .w1) "resuming"
      let masked ← newLocal (.bv .w64) "masked"
      let key0 ← newLocal (.bv .w64) "key0"
      let pm ← newLocal (.bv .w64) "pollmasked"
      let keyT ← newLocal (.bv .w64) "keyT"
      let key ← newLocal (.bv .w64) "key"
      let wstatus ← newLocal (.bv .w64) "wstatus"
      let maskVal : Nat := (1 <<< 60) - 1
      let suspBody : List Inst :=
        [.bin masked .and .w64 fd (.imm .w64 maskVal),
         .bin key0 .or .w64 (.local masked) (.imm .w64 keyIoRead),
         .bin pm .and .w64 poll (.imm .w64 maskVal),
         .bin keyT .or .w64 (.local pm) (.imm .w64 keyTimer),
         .call .direct [key] ioKeyFn [.local st.s, .local key0, dl, .local keyT],
         .call .direct [] waitIdFn [.local st.s, .local key],
         .call .direct [wstatus] waitStatusFn [.local st.s],
         .call .direct [] saveMarker [],
         .store .w64 { base := .local st.fr, offset := frState } (.imm .w64 k),
         .ret [.local wstatus]]
      pure ([.bin isk .eq .w64 (.local st.rs) (.imm .w64 k),
             .mov st.rs (.imm .w64 0),
             .ite (.local isk) [.mov st.moved (.imm .w1 1)] suspBody], some (k, k))
    | .scopeBegin => pure ([← lockI, .call .direct ds scopeBeginFn [.local st.s], ← unlockI], none)
    | .spawn task =>
      let some fid := c.fnids.lookup task | throw s!"Coro: unknown task function {task}"
      let f2 ← newLocal .ptr "taskfr"
      let some sc := args.head? | throw "Coro: spawn without a scope"
      let det := if ds.all st.detached.contains then 1 else 0
      pure ([.call .direct [f2] (task ++ "$new") args.tail,
             ← lockI, .call .direct ds spawnFn [.local st.s, .local f2, .imm .w64 fid, sc, .imm .w64 det],
             ← unlockI], none)
    | .await =>
      let k ← nextPoint
      let some id := args.head? | throw "Coro: await without a task"
      let dn ← newLocal (.bv .w1) "done"
      let tf ← newLocal .ptr "tf"
      let pend ← pending k (.imm .w64 2)
      let rd ← readResult ds (.local tf)
      let ul ← unlockI
      let wt ← keyed waitIdFn keyTask id
      -- the result is in `aux` (the first await frees the frame), which a spawn on another
      -- worker can move: read it before unlocking
      pure ([.mov st.rs (.imm .w64 0), ← lockI, .call .direct [dn] taskDoneFn [.local st.s, id],
             .ite (.local dn) [] (wt ++ ul :: pend), .call .direct [tf] taskResultFn [.local st.s, id]] ++ rd ++
            [ul, .mov st.moved (.imm .w1 1)], some (k, k))
    | .scopeEnd =>
      let k ← nextPoint
      let some sc := args.head? | throw "Coro: scopeEnd without a scope"
      let dn ← newLocal (.bv .w1) "done"
      let pend ← pending k (.imm .w64 2)
      let ul ← unlockI
      let wt ← keyed waitIdFn keyScope sc
      pure ([.mov st.rs (.imm .w64 0), ← lockI, .call .direct [dn] scopeDoneFn [.local st.s, sc],
             .ite (.local dn) [] (wt ++ ul :: pend), .call .direct [] scopeEndFn [.local st.s, sc], ul,
             .mov st.moved (.imm .w1 1)], some (k, k))
    | .child g =>
      let k ← nextPoint
      let ch ← newLocal .ptr "child"
      modify fun s => { s with saved := s.saved.push ch }
      let isk ← newLocal (.bv .w1) "resuming"
      let res ← newLocal (.bv .w64) "status"
      let ne ← newLocal (.bv .w1) "pending"
      let pend ← pending k (.local res)
      let rd ← readResult ds (.local ch)
      pure ([.bin isk .eq .w64 (.local st.rs) (.imm .w64 k),
             .ite (.local isk) [] [.call .direct [ch] (g ++ "$new") args],
             .mov st.rs (.imm .w64 0),
             .call .direct [res] (g ++ "$step") [.local ch, .local st.s],
             .bin ne .ne .w64 (.local res) (.imm .w64 0),
             .ite (.local ne) pend []] ++ rd ++
            [.hfree (.local ch), .mov st.moved (.imm .w1 1)], some (k, k))
  | _ => pure ([i], none)
end

/-- The allocas of a body, in order. -/
partial def replaceSave (save : List Inst) (xs : List Inst) : List Inst := xs.flatMap fun
  | .call .direct [] n [] => if n == saveMarker then save else [.call .direct [] n []]
  | .block l b => [.block l (replaceSave save b)]
  | .loop l b => [.loop l (replaceSave save b)]
  | .ite c t e => [.ite c (replaceSave save t) (replaceSave save e)]
  | .switch c w as d =>
    [.switch c w (as.map fun (ks, b) => (ks, replaceSave save b)) (replaceSave save d)]
  | i => [i]

/-- The locals a step of the transformed body `xs` always writes before it reads them: written
once, at the top level of an instruction list, and read only in the instructions after that
write in the list. `trList` starts every segment of a list at its suspension point and a
resumed step enters a list only at a segment's start, so no suspension and no resumed entry
comes between such a write and its reads: they need no frame slot. -/
partial def stepLocals (xs : List Inst) : Std.HashSet LocalId :=
  go (count (writes xs)) (count (reads xs)) xs {}
where
  count (ids : List LocalId) (m : Std.HashMap LocalId Nat := {}) : Std.HashMap LocalId Nat :=
    ids.foldl (fun m x => m.insert x (m.getD x 0 + 1)) m
  /-- `acc` and the step locals written in `ys` (`nw`, `nr`: the writes and reads of each
  local in the whole body; `after`: its reads after the instruction looked at). -/
  go (nw nr : Std.HashMap LocalId Nat) (ys : List Inst) (acc : Std.HashSet LocalId) :
      Std.HashSet LocalId :=
    (ys.foldr (fun i (acc, after) =>
      let acc := match i with
        | .block _ b | .loop _ b => go nw nr b acc
        | .ite _ t e => go nw nr e (go nw nr t acc)
        | .switch _ _ as d => go nw nr d (as.foldl (fun acc a => go nw nr a.2 acc) acc)
        | _ => (writes [i]).foldl (fun acc x =>
            if nw.getD x 0 == 1 && after.getD x 0 == nr.getD x 0 then acc.insert x else acc) acc
      (acc, count (reads [i]) after)) (acc, {})).1

/-- A small straight-line wrapper with exactly one suspension. No labels, extra exits
or nested scopes: splicing one preserves the order of scheduler calls, and a resumed
step jumps past the parameter bindings, just as it skips child frame creation. -/
private def waitWrapper (c : Ctx) (f : Func) : Bool := Id.run do
  if f.noinline || f.cold || f.musttail || f.body.length > 16 then return false
  let .ret _ :: rest := f.body.reverse | return false
  let mut waits := 0
  let mut bytes := (c.ownRecs.getD f.name []).foldl (fun n p => n + p.2) 0
  for i in rest do
    match i with
    | .block .. | .loop .. | .ite .. | .switch .. | .br .. | .brIf .. | .ret .. | .trap .. =>
      return false
    | .alloca _ n _ => bytes := bytes + n
    | .call .. =>
      match classify c i with
      | .plain => pure ()
      | .child .. | .ioWait .. | .await | .send .. | .chanSend | .chanRecv => waits := waits + 1
      | _ => return false
    | _ => pure ()
  return waits == 1 && bytes ≤ 128

private structure Fusion where
  next : LocalId
  locals : Array Local
  budget : Nat := 64

/-- Splice before layout so the normal frame/save analysis handles all live values.
Give by-value records the same private copies as `$new`. Bound growth per caller and
never re-enter a wrapper already on this path (including mutual recursion). -/
private partial def fuseWaits (c : Ctx) (wrappers : Std.HashMap String Func)
    (path : List String) (xs : List Inst) : StateM Fusion (List Inst) := do
  let visit := fuseWaits c wrappers path
  let mut out : Array Inst := #[]
  for i in xs do
    match i with
    | .block l b => out := out.push (.block l (← visit b))
    | .loop l b => out := out.push (.loop l (← visit b))
    | .ite v t e => out := out.push (.ite v (← visit t) (← visit e))
    | .alloca d size _ =>
      -- A reused child slot must start zeroed on every call, including in a loop.
      out := out.push i
      if !path.tail.isEmpty then out := out.push (.memset { base := .local d } 0 size)
    | .call .direct ds n args =>
      let some f := wrappers[n]? | out := out.push i; continue
      let st ← get
      let cost := f.body.length + f.params.length
      if path.contains n || cost > st.budget then
        out := out.push i
        continue
      let base := st.next
      let ls := f.locals.map fun l => { l with id := base + l.id }
      set { st with next := base + f.nextLocalId, locals := st.locals ++ ls.toArray, budget := st.budget - cost }
      let copies := c.ownRecs.getD n []
      for (p, v) in f.params.zip args do
        if let some size := copies.lookup p then
          out := out.push (.alloca (base + p) size 16)
          out := out.push (.memcpy { base := .local (base + p) } { base := v } size)
        else
          out := out.push (.mov (base + p) v)
      let .ret vs :: body := (ParThunk.rename (base + ·) f.body).reverse | unreachable!
      out := out ++ (← fuseWaits c wrappers (n :: path) body.reverse).toArray
      for (d, v) in ds.zip vs do out := out.push (.mov d v)
    | _ => out := out.push i
  return out.toList

/-- `f` as `(f$new, f$step)`. -/
def transform (c : Ctx) (f : Func) (wrappers : Std.HashMap String Func := {}) :
    Except String (Func × Func) := do
  if f.results.length > 1 then throw s!"Coro: `{f.name}` has several results"
  -- the step function splits its body at suspension points through structured `ite`s only:
  -- a `switch` becomes its chain of `ite`s first
  let f := Unswitch.unswitchFunc f
  let f := if wrappers.isEmpty then f else
    let (body, st) := (fuseWaits c wrappers [f.name] f.body).run
      { next := f.nextLocalId, locals := f.locals.toArray }
    { f with body, locals := st.locals.toList }
  let name := bodyName c f.name
  let base := f.nextLocalId
  let locals0 := (f.locals.map fun l => { l with mutable := true }).toArray
  -- frame layout: header (`frState`, `frHeapResult`, dynamically-sized result slot),
  -- then owned aggregate parameter copies, then allocas, then the saves
  let resSize := match f.results with | [t] => max 16 (slotSize t) | _ => 16
  let frameHeader := frResult + resSize
  let mut off := frameHeader
  let mut ownCopies : List (LocalId × Nat × Nat) := []
  for (pid, sz) in c.ownRecs.getD f.name [] do
    off := alignUp off 16
    ownCopies := ownCopies ++ [(pid, off, sz)]
    off := off + sz
  let ownCopyIds : List LocalId := ownCopies.map (·.1)
  let mut allocs : Std.HashMap LocalId Nat := {}
  for (d, n, a) in allocasOf f.body do
    off := alignUp off (max (min a 16) 1)
    allocs := allocs.insert d off
    off := off + n
  let st0 : TS := { locals := locals0, next := base, allocs, detached := detachedSpawns c f.body }
  let setup : TM Unit := do
    let fr ← newLocal .ptr "frame"
    let s ← newLocal .ptr "sched"
    let rs ← newLocal (.bv .w64) "state"
    let mv ← newLocal (.bv .w1) "moved"
    modify fun t => { t with fr, s, rs, moved := mv }
  let act : TM (List Inst) := do
    setup
    let (b, _) ← trList (stripGhost f.body)
    pure b
  let (body, st) ← (act.run c).run st0
  -- saves: the locals of `f` a step may read before writing them, and the child frames
  let unsaved := stepLocals body
  let savedIds := (f.locals.map (·.id)).filter (fun id => !unsaved.contains id && !ownCopyIds.contains id) ++ st.saved.toList
  let mut slots : List (LocalId × VTy × Nat) := []
  for id in savedIds do
    let ty := ((st.locals.find? (·.id == id)).map (·.ty)).getD .ptr
    let sz := slotSize ty
    off := alignUp off (if sz ≥ 16 then 16 else 8)
    slots := slots ++ [(id, ty, off)]
    off := off + sz
  let size := alignUp (max off frameHeader) 16
  let fr : Operand := .local st.fr
  let save := slots.map fun (id, ty, o) => storeAt ty { base := fr, offset := o } (.local id)
  let restore := ownCopies.map (fun (pid, o, _) => Inst.addr pid { base := fr, offset := o }) ++
    slots.map fun (id, ty, o) => loadAt id ty { base := fr, offset := o }
  let entry := [.load st.rs .w64 { base := fr, offset := frState },
                .bin st.moved .eq .w64 (.local st.rs) (.imm .w64 0)] ++ restore
  let stepBody := entry ++ replaceSave save body ++ [.ret [.imm .w64 0]]
  let step : Func := { name := name ++ "$step", params := [st.fr, st.s], results := [.bv .w64],
                       locals := st.locals.toList, body := stepBody, aliased := [st.fr, st.s] }
  -- `f$new(params) -> frame`
  let newLocals := (f.params.map fun p =>
    ((f.findLocal? p).map fun l => { l with mutable := false }).getD { id := p, name := "p", ty := .ptr })
  let nf := f.nextLocalId
  let frL : Local := { id := nf, name := "frame", ty := .ptr }
  let copies := ownCopies.map fun (pid, o, sz) =>
    Inst.memcpy { base := .local nf, offset := o } { base := .local pid } sz
  let stores := f.params.filterMap fun p =>
    (slots.find? (·.1 == p)).map fun (_, ty, o) => storeAt ty { base := .local nf, offset := o } (.local p)
  let newF : Func := { name := name ++ "$new", params := f.params, results := [.ptr],
                       locals := newLocals ++ [frL],
                       body := [.halloc nf (.imm .w64 size) 16] ++ copies ++ stores ++ [.ret [.local nf]]
                       aliased := f.aliased }
  pure (newF, step)

/-- `f$seeded(seed, params..)` and the export `f(params..)` of an entry `f` (its body is
`f$body`, task 0 of its own scheduler run). -/
def entryFuncs (f : Func) (seed : Nat) (fid : Nat) : List Func :=
  let base := f.nextLocalId
  let paramLocals := f.params.map fun p =>
    ((f.findLocal? p).map fun l => { l with mutable := false }).getD { id := p, name := "p", ty := .ptr }
  let seedL : Local := { id := base, name := "seed", ty := .bv .w64 }
  let sL : Local := { id := base + 1, name := "sched", ty := .ptr }
  let frL : Local := { id := base + 2, name := "frame", ty := .ptr }
  let idL : Local := { id := base + 3, name := "root", ty := .bv .w64 }
  let resL : List Local := f.results.zipIdx.map fun (t, k) => { id := base + 4 + k, name := "result", ty := t }
  let seeded : Func :=
    { name := f.name ++ "$seeded", params := base :: f.params, results := f.results
      aliased := f.aliased
      locals := paramLocals ++ [seedL, sL, frL, idL] ++ resL
      body := [.call .direct [sL.id] newFn [.local base],
               .call .direct [frL.id] (f.name ++ "$body$new") (f.params.map .local),
               .call .direct [idL.id] addFn [.local sL.id, .local frL.id, .imm .w64 fid, .imm .w64 0],
               .call .direct [] runFn [.local sL.id]] ++
              resL.map (fun l => loadAt l.id l.ty { base := .local frL.id, offset := frResult }) ++
              [.hfree (.local frL.id), .call .direct [] freeFn [.local sL.id],
               .ret (resL.map (.local ·.id))] }
  let resL2 : List Local := f.results.zipIdx.map fun (t, k) => { id := base + k, name := "result", ty := t }
  let wrapper : Func :=
    { f with locals := paramLocals ++ resL2
             body := [.call .direct (resL2.map (·.id)) (f.name ++ "$seeded")
                        (.imm .w64 seed :: f.params.map .local), .ret (resL2.map (.local ·.id))] }
  [seeded, wrapper]

/-- `A$actor$step(blk, s)`: handle the first message of the mailbox, if any (`Executor.post`
has the layouts): run the member on the state, store its result and mark it done. -/
def actorStep (m : Module) (a : ActorInfo) : Except String Func := do
  let mut locals : Array Local := #[{ id := 0, name := "actor", ty := .ptr }, { id := 1, name := "sched", ty := .ptr }]
  let fresh (ls : Array Local) (ty : VTy) (n : String) : Array Local × LocalId :=
    (ls.push { id := ls.size, name := n, ty }, ls.size)
  let blk : Operand := .local 0
  let (ls, cnt) := fresh locals (.bv .w64) "count"; locals := ls
  let (ls, empty) := fresh locals (.bv .w1) "empty"; locals := ls
  let (ls, msg) := fresh locals .ptr "msg"; locals := ls
  let (ls, more) := fresh locals (.bv .w1) "more"; locals := ls
  let (ls, nx) := fresh locals .ptr "next"; locals := ls
  let (ls, c1) := fresh locals (.bv .w64) "count1"; locals := ls
  let (ls, mid) := fresh locals (.bv .w64) "member"; locals := ls
  let lk : Inst := .call .direct [] lockFn [.local 1]
  let ul : Inst := .call .direct [] unlockFn [.local 1]
  let mut body : List Inst := [lk, .load cnt .w64 { base := blk, offset := 16 },
    .bin empty .eq .w64 (.local cnt) (.imm .w64 0), .ite (.local empty) [.call .direct [] waitPtrFn [.local 1, blk], ul, .ret [.imm .w64 2]] [],
    .load msg .w64 { base := blk, offset := 0 },
    .bin more .ugt .w64 (.local cnt) (.imm .w64 1),
    .ite (.local more) [.load nx .w64 { base := .local msg, offset := 0 },
                        .store .w64 { base := blk, offset := 0 } (.local nx)] [],
    .bin c1 .sub .w64 (.local cnt) (.imm .w64 1), .store .w64 { base := blk, offset := 16 } (.local c1),
    ul, .load mid .w64 { base := .local msg, offset := 8 }]
  for (mn, j) in a.members.zipIdx do
    let fname := a.name ++ "$" ++ mn
    let some f := m.findFunc? fname | throw s!"Coro: no member function {fname}"
    let nf := a.offsets.length
    let (_, argOffs) ← msgLayout f.results (f.paramTys.drop nf)
    let mut arm : List Inst := []
    let mut cargs : List Operand := []
    for off in a.offsets do
      let (ls, p) := fresh locals .ptr "field"; locals := ls
      arm := arm ++ [.addr p { base := blk, offset := 32 + off }]
      cargs := cargs ++ [.local p]
    for (ty, off) in (f.paramTys.drop nf).zip argOffs do
      let (ls, v) := fresh locals ty "arg"; locals := ls
      arm := arm ++ [loadAt v ty { base := .local msg, offset := off }]
      cargs := cargs ++ [.local v]
    let mut rs : List LocalId := []
    for ty in f.results do
      let (ls, r) := fresh locals ty "result"; locals := ls
      rs := rs ++ [r]
    -- a heap result goes to the sender: unique first, as the member may return a share of
    -- the actor's state (§10.11)
    let mut uniq : List Inst := []
    let mut outs : List LocalId := rs
    if let (some (some esz), [r]) := (a.resultEsz[j]?, rs) then
      let (ls, u) := fresh locals .ptr "unique"; locals := ls
      uniq := [.call .direct [u] Heap.uniqueFn [.local r, .imm .w64 esz]]
      outs := [u]
    arm := arm ++ [.call .direct rs fname cargs] ++ uniq ++
      (outs.zip f.results).map (fun (r, ty) => storeAt ty { base := .local msg, offset := 32 } (.local r))
    let (ls, hit) := fresh locals (.bv .w1) "hit"; locals := ls
    body := body ++ [.bin hit .eq .w64 (.local mid) (.imm .w64 j), .ite (.local hit) arm []]
  body := body ++ [lk, .store .w64 { base := .local msg, offset := 16 } (.imm .w64 1),
                   .call .direct [] sigPtrFn [.local 1, .local msg], ul, .ret [.imm .w64 1]]
  pure { name := a.name ++ "$actor$step", params := [0, 1], results := [.bv .w64],
         locals := locals.toList, body, aliased := [0, 1] }

/-- Transform a lowered module. `susp`: the `suspend` functions with bodies (task bodies
included); `tasks`: the task functions (spawn bodies); `seed`: the entry points' seed. -/
def run (m : Module) (susp tasks : List String) (seed : Nat) (actors : List ActorInfo := [])
    (ownRecs : Std.HashMap String (List (Nat × Nat)) := {}) (fuse : Bool := false) :
    Except String Module := do
  if susp.isEmpty then return m
  let entries := (m.funcs.filter fun f => susp.contains f.name && f.export_.isSome).map (·.name)
  let isConc (n : String) : Bool :=
    n == "clv$scopeBegin" || n == "clv$scopeEnd" || n.startsWith "clv$await$" || n.endsWith "$spawn" ||
    n.startsWith "clv$start$" || n.startsWith "clv$send$" || n == "clv$channel$new" ||
    n.startsWith "clv$chsend$" || n.startsWith "clv$chrecv$" ||
    n == "clv$io$waitRead" || n == "clv$io$waitWrite" || n == "clv$timer$wait" ||
    n == "clv$io$waitReadUntil"
  -- If no exported suspend entry, spawned task or actor exists (e.g. a non-suspend `Io`
  -- program that only imported `io.clv`'s async helpers), drop the unreachable suspend
  -- functions so we do not pull in the task scheduler or `clever_rt.c`.
  if entries.isEmpty && tasks.isEmpty && actors.isEmpty then
    return { m with funcs := m.funcs.filter (!susp.contains ·.name)
                    imports := m.imports.filter (!isConc ·.name) }
  let roots := entries.map (· ++ "$body") ++ tasks ++ actors.map (·.name ++ "$actor")
  let mut actorMsgLayouts : Std.HashMap String (Nat × List Nat) := {}
  for a in actors do
    let nf := a.offsets.length
    for mn in a.members do
      let fname := a.name ++ "$" ++ mn
      let some f := m.findFunc? fname | throw s!"Coro: no member function {fname}"
      let lay ← msgLayout f.results (f.paramTys.drop nf)
      actorMsgLayouts := actorMsgLayouts.insert fname lay
  let c : Ctx := { susp, entries, fnids := roots.zipIdx, actors, actorMsgLayouts, ownRecs }
  let mut wrappers : Std.HashMap String Func := {}
  if fuse then
    for f in m.funcs do
      if susp.contains f.name && waitWrapper c f then wrappers := wrappers.insert f.name f
  let mut out : List Func := []
  for f in m.funcs do
    if susp.contains f.name then
      let (nf, sf) ← transform c f wrappers
      out := out ++ [nf, sf]
      if entries.contains f.name then
        out := out ++ entryFuncs f seed ((c.fnids.lookup (f.name ++ "$body")).getD 0)
    else out := out ++ [f]
  for a in actors do
    out := out ++ [← actorStep m a]
  -- `clv$actor$dropstate(fn, blk)`: the heap fields of a live actor, dropped by the run's end
  let heapActors := actors.filter (!·.heapFields.isEmpty)
  if !heapActors.isEmpty then
    let mut body : List Inst := []
    let mut locals : List Local := [{ id := 0, name := "fn", ty := .bv .w64 }, { id := 1, name := "blk", ty := .ptr }]
    for a in heapActors do
      let some fid := c.fnids.lookup (a.name ++ "$actor") | throw s!"Coro: actor {a.name} has no task id"
      let hit := locals.length
      locals := locals ++ [{ id := hit, name := "hit", ty := .bv .w1 }]
      let mut drops : List Inst := []
      for (off, _) in a.heapFields do
        let h := locals.length
        locals := locals ++ [{ id := h, name := "field", ty := .ptr }]
        drops := drops ++ [.load h .w64 { base := .local 1, offset := 32 + off },
                           .call .direct [] Heap.dropFn [.local h]]
      body := body ++ [.bin hit .eq .w64 (.local 0) (.imm .w64 fid), .ite (.local hit) drops []]
    out := out ++ [{ name := dropStateFn, params := [0, 1], results := [], locals
                     body := body ++ [.ret []], aliased := [1] }]
  let site := m.sites.size
  let sites := m.sites.push { reason := .deadlock, text := "scheduler" }
    |>.push { reason := .unreachable, text := "task dispatch" }
    |>.push { reason := .outOfMemory, text := "channel capacity" }
  -- `clv$dispatch(fn, frame, s)`: the step function of task function `fn`
  let fnL : Local := { id := 0, name := "fn", ty := .bv .w64 }
  let frL : Local := { id := 1, name := "frame", ty := .ptr }
  let sL : Local := { id := 2, name := "sched", ty := .ptr }
  let mut dlocals : List Local := [fnL, frL, sL]
  let mut dbody : List Inst := []
  for (r, k) in c.fnids do
    let hit : Local := { id := 3 + 2 * k, name := "hit", ty := .bv .w1 }
    let res : Local := { id := 4 + 2 * k, name := "res", ty := .bv .w64 }
    dlocals := dlocals ++ [hit, res]
    dbody := dbody ++ [.bin hit.id .eq .w64 (.local 0) (.imm .w64 k),
                       .ite (.local hit.id) [.call .direct [res.id] (r ++ "$step") [.local 1, .local 2],
                                            .ret [.local res.id]] []]
  let dispatch : Func := { name := dispatchFn, params := [0, 1, 2], results := [.bv .w64],
                           locals := dlocals, body := dbody ++ [.trap .unreachable (site + 1)], aliased := [1, 2] }
  let heap := m.funcs.any (·.name == Heap.dropFn)
  pure { m with funcs := out ++ helpers site heap (!heapActors.isEmpty) ++ [dispatch], sites
                imports := m.imports.filter (!isConc ·.name) }

end Clever.Flow.Coro
