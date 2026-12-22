import Clever.Driver
import Clever.Kernel.FromCore
import Clever.Kernel.CoreSem
import Clever.Proof.Tactic.BV
import Clever.Proof.Tactic.Rec

/-!
# Clever.Cli.Kernel — `clever kernel` (SPEC-v3 §9)

```
clever kernel fragment F            which functions and laws of F the kernel translates (K1)
clever kernel rec F                 the data kernel's view of F: datatypes, functions, laws
clever kernel rec-diff F [--n N]    evaluate every function the data kernel translates with its
                                    semantics and with the interpreter on N inputs each
clever kernel diff F [--n N]        evaluate every translated function with the kernel's
                                    semantics, with CoreSem and with the interpreter on N inputs
                                    each (edge values, then pseudo-random); exit 1 on a mismatch
clever kernel eval F fn args...     the kernel's value of `fn` (`trap` when it traps)
clever kernel cnf F law [-o OUT]    the DIMACS the kernel bit-blasts for `law`'s `bv` proof
clever kernel check F law CERT      check an LRAT certificate for `law` with the kernel only
clever kernel bench F...            time the checker on every `proof by bv` law of each F
                                    (translation, solver, kernel) and the translation of every
                                    function; one line per law, read by bench/compiler/bench_checker.py
```

`diff` tests the word layer against the interpreter (the reference semantics) on every
function `fromCore` covers, twice: the translated term's meaning (`den`), and `CoreSem`, the
Core semantics `fromCore` is proved to preserve (`Clever/Kernel/FromCoreSound.lean`). With the
proof, the second comparison is what the word translation still rests on: that `CoreSem`
means what the interpreter does.
-/

namespace Clever.Cli.Kernel

open Clever.Kernel

def usage : List String :=
  ["clever kernel fragment F | rec F | diff F [--n N] | rec-diff F [--n N] | eval F fn args... | cnf F law [-o OUT] | check F law CERT | bench F..."]

def load (file : String) : IO (Except String Core.Program) := do
  let src ← Driver.loadSource file
  pure ((Driver.frontend src).map Core.Hints.erase)

/-- An assignment giving variable `i` the `i`-th value. -/
def envOf : List (Σ w, BitVec w) → Env
  | [] => .leaf ⟨0#0⟩
  | vs => go 0 vs
where
  go (i : Nat) : List (Σ w, BitVec w) → Env
    | [] => .leaf ⟨0#0⟩
    | [⟨_, v⟩] => .leaf ⟨v⟩
    | ⟨_, v⟩ :: rest => .branch (i + 1) (.leaf ⟨v⟩) (go (i + 1) rest)

def renderVal : (t : Ty) → t.den → String
  | .bool, b => toString b
  | .bv _, v => toString v.toNat

/-- The kernel's value of a translated function on arguments. -/
def kernelEval (k : FromCore.KT) (args : List (Σ w, BitVec w)) : String :=
  match den (envOf args) k.2 with
  | some v => renderVal k.1 v
  | none => "trap"

def interpVal : Core.Value → Option String
  | .uint _ n => some (toString n)
  | .bool b => some (toString b)
  | _ => none

/-- Edge values for a width, then pseudo-random ones. -/
def edges (w : Nat) : List Nat :=
  let m := 2 ^ w
  let base := [0, 1, 2, m - 1, m - 2, 2 ^ (w - 1), 2 ^ (w - 1) - 1]
  let wide := if w ≥ 64 then [0xFFFF_FFFF_0000_0001, 0xFFFF_FFFF_0000_0000, 0xFFFF_FFFF_0000_0002,
    0xFFFF_FFFF, 0x1_0000_0000] else if w == 16 then [3329, 3328, 6658, 6657, 3330] else []
  (base ++ wide).map (· % m)

/-- A 64-bit LCG step. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def randVal (s w : Nat) : Nat :=
  if w ≤ 64 then s % 2 ^ w else (s * 2 ^ 64 + lcg s) % 2 ^ w

/-- Argument vectors: every combination of the first few edge values (bounded), then random. -/
def inputs (ws : List Nat) (n : Nat) (seed : Nat) : List (List Nat) := Id.run do
  let mut out : List (List Nat) := []
  -- diagonal edges: argument j takes edge (i + j) mod k
  for i in List.range 12 do
    out := out ++ [ws.zip (List.range ws.length) |>.map fun (w, j) =>
      let es := edges w
      es[(i + j) % es.length]!]
  let mut s := seed
  while out.length < n do
    let mut v := []
    for w in ws do
      s := lcg s
      v := v ++ [randVal s w]
    out := out ++ [v]
  return out.take n

def tyWidth : Ty → Nat
  | .bool => 1
  | .bv w => w

def toArgs (ps : List (String × Ty)) (xs : List Nat) : List (Σ w, BitVec w) :=
  (ps.zip xs).map fun ((_, t), x) => ⟨tyWidth t, BitVec.ofNat (tyWidth t) x⟩

def coreArgs (f : Core.Func) (xs : List Nat) : List Core.Value :=
  (f.params.zip xs).map fun (p, x) =>
    match p.ty with
    | .bool => .bool (x % 2 == 1)
    | .uint w => .uint w x
    | _ => .unit

def candidates (core : Core.Program) : List Core.Func :=
  core.funcs.filter fun f => f.body.isSome && !f.isExtern && f.tparams.isEmpty

def cmdFragment (file : String) : IO UInt32 := do
  match ← load file with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core =>
    let mut ok := 0
    let fs := candidates core
    for f in fs do
      match FromCore.func core f.name with
      | .ok (_, some k) => ok := ok + 1; IO.println s!"fun {f.name}: {k.2.sizeUpTo FromCore.maxSize} nodes"
      | .ok (_, none) => ok := ok + 1; IO.println s!"fun {f.name}: Unit"
      | .error e => IO.println s!"fun {f.name}: {e}"
    let mut lok := 0
    for l in core.laws do
      match FromCore.law core l with
      | .ok kl => lok := lok + 1; IO.println s!"law {l.name}: {kl.claim.sizeUpTo FromCore.maxSize} nodes"
      | .error e => IO.println s!"law {l.name}: {e}"
    IO.println s!"{ok}/{fs.length} functions and {lok}/{core.laws.length} laws in the kernel fragment"
    return 0

def cmdDiff (file : String) (n : Nat) : IO UInt32 := do
  match ← load file with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core =>
    let m ← match Driver.toFlow core .interp false with
      | .ok m => pure m
      | .error e => IO.eprintln (Driver.formatError file e); return 1
    let mut funcs := 0
    let mut calls := 0
    let mut bad := 0
    let mut badS := 0
    let mut errS := 0
    for f in candidates core do
      let .ok (ps, some k) := FromCore.func core f.name | continue
      funcs := funcs + 1
      for xs in inputs (ps.map (tyWidth ·.2)) n (f.name.hash.toNat + 1) do
        calls := calls + 1
        let kv := kernelEval k (toArgs ps xs)
        let iv := match Flow.Interp.runFunction core m f.name (coreArgs f xs) with
          | .ok r => match r.outcome with
            | .ok v => (interpVal v).getD "?"
            | .error _ => "trap"
          | .error e => s!"error: {e}"
        if kv != iv then
          bad := bad + 1
          if bad ≤ 20 then
            IO.println s!"MISMATCH {f.name} {" ".intercalate (xs.map toString)}: kernel {kv}, interpreter {iv}"
        match CoreSem.run core f.name (coreArgs f xs) with
        | .err => errS := errS + 1
        | r =>
          let sv := match r with
            | .ok v => (interpVal v).getD "?"
            | _ => "trap"
          if sv != iv then
            badS := badS + 1
            if badS ≤ 20 then
              IO.println s!"MISMATCH {f.name} {" ".intercalate (xs.map toString)}: CoreSem {sv}, interpreter {iv}"
    IO.println s!"{file}: {funcs} functions, {calls} calls, {bad} mismatches, CoreSem: {badS} mismatches, {errS} not described"
    return (if bad == 0 && badS == 0 then 0 else 1)

def cmdEval (file fn : String) (args : List String) : IO UInt32 := do
  match ← load file with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core =>
    match FromCore.func core fn with
    | .error e => IO.eprintln e; return 1
    | .ok (_, none) => IO.println "()"; return 0
    | .ok (ps, some k) =>
      let some xs := args.mapM String.toNat? | IO.eprintln "arguments must be naturals"; return 2
      IO.println (kernelEval k (toArgs ps xs))
      return 0

def lawOf (core : Core.Program) (name : String) : Except String FromCore.KLaw := do
  let some l := core.findLaw? name | throw s!"no law {name}"
  FromCore.law core l

def cmdCnf (file law : String) (out : Option String) : IO UInt32 := do
  match ← load file with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core =>
    match lawOf core law with
    | .error e => IO.eprintln e; return 1
    | .ok kl =>
      let d := Proof.Tactic.dimacsOf kl.claim
      match out with
      | some p => IO.FS.writeFile p d
      | none => IO.print d
      return 0

def cmdCheck (file law cert : String) : IO UInt32 := do
  match ← load file with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core =>
    match lawOf core law with
    | .error e => IO.eprintln e; return 1
    | .ok kl =>
      match checkLaw [] kl.claim (.bv kl.claim (← IO.FS.readFile cert)) with
      | .ok () => IO.println s!"accepted: {law}"; return 0
      | .error e => IO.println s!"rejected: {law}: {e}"; return 4

/-- `p cnf V C` → `(V, C)`. -/
def cnfSize (d : String) : Nat × Nat :=
  match ((d.splitOn "\n").find? (·.startsWith "p cnf ")).map (·.splitOn " ") with
  | some [_, _, v, c] => (v.toNat?.getD 0, c.trimAscii.toString.toNat?.getD 0)
  | _ => (0, 0)

def usSince (t0 : Nat) : IO Nat := do pure (((← IO.monoNanosNow) - t0) / 1000)

/-- `clever kernel bench F...`: for each file, the time to translate every function and law
(K1), then for each law proved `by bv`: the translation, the CNF the kernel rebuilds, the
solver (untrusted) and the kernel's check of the solver's certificate. Times in microseconds.
A law the solver or the kernel does not prove is reported and makes the exit code 4. -/
def cmdBench (files : List String) : IO UInt32 := do
  let mut bad := false
  for file in files do
    match ← load file with
    | .error e => IO.eprintln (Driver.formatError file e); return 1
    | .ok core =>
      -- translation of every definition (the kernel's K1 input)
      let t0 ← IO.monoNanosNow
      let mut defs := 0
      let mut nodes := 0
      let fs := candidates core
      for f in fs do
        match FromCore.func core f.name with
        | .ok (_, some k) => defs := defs + 1; nodes := nodes + k.2.sizeUpTo FromCore.maxSize
        | .ok (_, none) => defs := defs + 1
        | .error _ => pure ()
      for l in core.laws do
        if let .ok kl := FromCore.law core l then
          defs := defs + 1; nodes := nodes + kl.claim.sizeUpTo FromCore.maxSize
      let tt ← usSince t0
      IO.println s!"translate {file} defs {defs} of {fs.length + core.laws.length} nodes {nodes} us {tt}"
      for l in core.laws do
        let .ok (.clever [.bv timeout]) := Kernel.route l.proof | continue
        let t1 ← IO.monoNanosNow
        let .ok kl := FromCore.law core l
          | IO.println s!"law {file} {l.name} FAILED not in the kernel fragment"; bad := true
        let n := kl.claim.sizeUpTo FromCore.maxSize
        let ttr ← usSince t1
        if let some m := Proof.Tactic.tooLarge? kl.claim then
          IO.println s!"law {file} {l.name} FAILED {m}"
          bad := true
          continue
        let t2 ← IO.monoNanosNow
        let (v, c) := cnfSize (Proof.Tactic.dimacsOf kl.claim)
        let tcnf ← usSince t2
        let t3 ← IO.monoNanosNow
        let r ← Proof.Tactic.solve kl.claim timeout
        let tsolve ← usSince t3
        match r with
        | .cert cert =>
          let t4 ← IO.monoNanosNow
          let ok := (checkLaw [] kl.claim (.bv kl.claim cert)).isOk
          let tk ← usSince t4
          let verdict := if ok then "proven" else "REJECTED"
          if !ok then bad := true
          IO.println s!"law {file} {l.name} {verdict} nodes {n} gates {(Proof.Tactic.goalGates? kl.claim).getD 0} vars {v} clauses {c} lrat_bytes {cert.utf8ByteSize} translate_us {ttr} cnf_us {tcnf} solve_us {tsolve} kernel_us {tk}"
        | _ =>
          bad := true
          IO.println s!"law {file} {l.name} FAILED solver did not refute nodes {n} vars {v} clauses {c} solve_us {tsolve}"
  return (if bad then 4 else 0)

/-! ## The data kernel's translation against the interpreter -/

namespace RecDiff

open Clever.Kernel.Rec

/-- `v` with the bytes of its `U8` sequences below 128: a `String` parameter is one in Core, and the
interpreter refuses bytes that are not UTF-8 there (`Trap.boundary`), where the kernel, which
quantifies over all byte sequences, has a value. -/
partial def asciiBytes : Core.Value → Core.Value
  | .buf e xs => .buf e (xs.map (elem e))
  | .slice e xs => .slice e (xs.map (elem e))
  | .array e xs => .array e (xs.map (elem e))
  | .tuple xs => .tuple (xs.map asciiBytes)
  | .record n xs => .record n (xs.map asciiBytes)
  | .variant t n xs => .variant t n (xs.map asciiBytes)
  | v => v
where
  elem (e : Core.Ty) (v : Core.Value) : Core.Value := match e, v with
    | .uint .w8, .uint .w8 n => .uint .w8 (n % 128)
    | _, v => asciiBytes v

/-- A value of a Core type from a stream of pseudo-random numbers; enums nest at most `depth`
deep (then the first variant without a field of an enum type, if there is one). -/
partial def genValue (core : Core.Program) (depth : Nat) (t : Core.Ty) : StateM Nat Core.Value := do
  let next : StateM Nat Nat := modifyGet fun s => let s' := lcg s; (s' / 65536, s')
  match t with
  | .bool => return .bool ((← next) % 2 == 1)
  | .uint w =>
    let r ← next
    let r2 ← next
    let es := edges w.bits
    -- edges, small numbers (lengths, offsets and indices of sequences), or anything
    return .uint w (if r % 3 == 0 then es[(r / 3) % es.length]!
      else if r % 3 == 1 && r % 2 == 0 then r2 % 10 else randVal r2 w.bits)
  | .sint w =>
    let r ← next
    let r2 ← next
    let es := edges w.bits
    return .sint w (if r % 3 == 0 then es[(r / 3) % es.length]! else randVal r2 w.bits)
  | .unit => return .unit
  | .tuple ts => return .tuple (← ts.mapM (genValue core depth))
  -- sequences: up to 9 elements (a third of them with bytes of the RESP and glob syntax)
  | .buf e | .slice e =>
    let n := (← next) % 10
    let xs ← (List.range n).mapM fun _ => genElem e
    return if t matches .slice _ then .slice e xs else .buf e xs
  | .array e n => return .array e (← (List.range n).mapM fun _ => genElem e)
  | .record n =>
    match core.findData? n with
    | some d => return .record n (← d.fields.mapM fun f => genValue core depth f.ty)
    | none => return .unit
  | .adt .. =>
    match Core.RecordEnv.enumDef? core.datas t with
    | some dd =>
      let isEnumTy (u : Core.Ty) : Bool := match u with
        | .adt .. => true
        | _ => false
      let flat := dd.variants.filter fun v => !v.fields.any (isEnumTy ·.ty)
      let pool := if depth == 0 && !flat.isEmpty then flat else dd.variants
      let v := pool[(← next) % pool.length]!
      return .variant t v.name (← v.fields.mapM fun f => genValue core (depth - 1) f.ty)
    | none => return .unit
  | _ => return .unit
where
  genElem (e : Core.Ty) : StateM Nat Core.Value := do
    if e == .uint .w8 then
      let r ← modifyGet fun s => let s' := lcg s; (s' / 65536, s')
      if r % 3 == 0 then
        let special := [42, 63, 92, 91, 93, 94, 45, 13, 10, 36, 58, 43, 48, 49, 57]
        return .uint .w8 (special[(r / 3) % special.length]!)
    genValue core (depth - 1) e

/-- The kernel value of a Core value (`datas`: the Core type of each datatype). -/
partial def toVal (core : Core.Program) (datas : List Core.Ty) : Core.Value → Option Val
  | .bool b => some (.bool b)
  | .uint w n | .sint w n => some (.bv w.bits (BitVec.ofNat w.bits n))
  | .unit => some .unit
  | .tuple vs | .record _ vs => tuple (vs.map (toVal core datas))
  | .buf e xs | .array e xs | .slice e xs => do
    let d ← datas.idxOf? (.buf e)
    let vs ← xs.mapM (toVal core datas)
    some (vs.foldr (fun v acc => .tag d 1 (.pair v acc)) (.tag d 0 .unit))
  | .variant t name fs => do
    let d ← datas.idxOf? t
    let dd ← Core.RecordEnv.enumDef? core.datas t
    let k ← dd.variants.findIdx? (·.name == name)
    let payload ← tuple (fs.map (toVal core datas))
    some (.tag d k payload)
  | _ => none
where
  tuple : List (Option Val) → Option Val
    | [] => some .unit
    | [v] => v
    | v :: vs => do some (.pair (← v) (← tuple vs))

/-- The Core value of a kernel value at a Core type (to compare results). -/
partial def ofVal (core : Core.Program) (t : Core.Ty) (v : Val) : Option Core.Value :=
  match t, v with
  | .bool, .bool b => some (.bool b)
  | .uint w, .bv _ x => some (.uint w x.toNat)
  | .sint w, .bv _ x => some (.sint w x.toNat)
  | .unit, .unit => some .unit
  | .buf e, v => (elems e v).map (.buf e)
  | .array e _, v | .slice e, v => (elems e v).map (.array e)
  | .tuple ts, v => (fields ts v).map .tuple
  | .record n, v => do
    let d ← core.findData? n
    (fields (d.fields.map (·.ty)) v).map (.record n)
  | .adt .., .tag _ k payload => do
    let dd ← Core.RecordEnv.enumDef? core.datas t
    let vd ← dd.variants[k]?
    (fields (vd.fields.map (·.ty)) payload).map (.variant t vd.name)
  | _, _ => none
where
  fields : List Core.Ty → Val → Option (List Core.Value)
    | [], _ => some []
    | [t], v => (ofVal core t v).map ([·])
    | t :: ts, .pair a b => do some ((← ofVal core t a) :: (← fields ts b))
    | _, _ => none
  elems (e : Core.Ty) : Val → Option (List Core.Value)
    | .tag _ 0 .unit => some []
    | .tag _ 1 (.pair h t) => do some ((← ofVal core e h) :: (← elems e t))
    | _ => none

end RecDiff

/-- The kernel's evaluation with a count of the calls of each function (a profile, for
`CLEVER_REC_DIFF_VERBOSE=profile`). -/
partial def RecDiff.profRun (S : Rec.Sig) (n f : Nat) (x : Rec.Val) : StateM (Array Nat) Rec.Res := do
  if n == 0 then return .more
  modify fun a => if f < a.size then a.modify f (· + 1) else a
  match S.fns[f]? with
  | some fn => go (n - 1) (fun _ => x) fn.body
  | none => return .trap
where
  go (n : Nat) (A : Rec.Env) : Rec.Tm → StateM (Array Nat) Rec.Res
    | .var i => pure (.ok (A i))
    | .lit v => pure (.ok v)
    | .trap _ => pure .trap
    | .op1 o a => do
      match ← go n A a with
      | .ok x => pure (.ofOption (o.eval x))
      | r => pure r
    | .op2 o a b => do
      match ← go n A a with
      | .ok x => match ← go n A b with
        | .ok y => pure (.ofOption (o.eval x y))
        | r => pure r
      | r => pure r
    | .ite c a b => do
      match ← go n A c with
      | .ok (.bool true) => go n A a
      | .ok (.bool false) => go n A b
      | .ok _ => pure .trap
      | r => pure r
    | .call f a => do
      match ← go n A a with
      | .ok x => profRun S n f x
      | r => pure r

/-- `clever kernel rec-diff F [--n N]`: every function the data kernel translates, evaluated
with the kernel's semantics and by the interpreter on `N` inputs each. -/
def cmdRecDiff (file : String) (n : Nat) : IO UInt32 := do
  let src ← Driver.loadSource file
  match Driver.frontend src with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core0 =>
    -- the host cannot pass a borrowed value that holds heap values (a recursive enum), so a
    -- function with such a parameter is run through a wrapper that takes it by value
    let plain (nm : String) : Bool := nm.toList.all fun c => c.isAlphanum || c == '_'
    let scalar (t : Core.Ty) : Bool := t == .bool || t.isInt
    -- (sequences are passed borrowed by the host)
    let seqTy (t : Core.Ty) : Bool := t matches .slice _ | .buf _ | .array ..
    let wrapped := (candidates core0).filter fun f =>
      plain f.name && f.params.any (fun p => p.mode == .ref && !scalar p.ty && !seqTy p.ty) &&
        f.params.all (·.mode != .refMut)
    let wrappers := wrapped.map fun f =>
      let ps := ", ".intercalate (f.params.map fun p => s!"{p.name}: {p.ty}")
      let as := ", ".intercalate (f.params.map (·.name))
      s!"fun kdiff_{f.name}({ps}): {f.ret} = {f.name}({as})\n"
    let core := match Driver.frontend (src ++ "\n" ++ String.join wrappers) with
      | .ok c => Core.Hints.erase c
      | .error _ => core0
    let m ← match Driver.toFlow core .interp false with
      | .ok m => pure m
      | .error e => IO.eprintln (Driver.formatError file e); return 1
    let names := (candidates core).map (·.name)
    let (S, res, _) := Rec.FromCore.funcs core names
    let datas := Rec.FromCore.dataTypes core names
    if !S.ok then
      IO.println s!"{file}: the translated signature does not type-check"
      let (_, _, fnNames) := Rec.FromCore.funcs core names
      for (fn, nm) in S.fns.zip fnNames do
        let t := Rec.wt S [fn.arg] fn.body
        if t != some fn.ret then
          IO.println s!"  ill-typed: {nm} (body {repr t}, declared {repr fn.ret})"
      return 1
    let recFns := (Clever.Proof.Tactic.Rec.mkCx S []).recFns
    -- the functions that reach a recursive one (a loop function, too)
    let callsOf (f : Nat) : List Nat := match S.fns[f]? with
      | some fn => Clever.Proof.Tactic.Rec.callees fn.body
      | none => []
    let reachesRec (f : Nat) : Bool := Id.run do
      let mut seen : List Nat := []
      let mut todo := [f]
      for _ in List.range S.fns.length do
        match todo with
        | [] => break
        | g :: rest =>
          todo := rest
          if seen.contains g then continue
          seen := g :: seen
          if recFns.contains g then return true
          todo := todo ++ callsOf g
      return false
    let mut funcs := 0
    let mut calls := 0
    let mut bad := 0
    let mut undecided := 0
    let verbose := (← IO.getEnv "CLEVER_REC_DIFF_VERBOSE").isSome
    if (← IO.getEnv "CLEVER_REC_DIFF_VERBOSE") == some "refusals" then
      for (name, r) in res do
        if let .error e := r then IO.println s!"refused {name}: {e}"
      IO.println s!"{file}: {(res.filter (·.2 matches .ok _)).length} of {res.length} functions translated"
      return 0
    for (name, r) in res do
      let fi ← match r with
        | .ok fi => pure fi
        | .error e => do
          if verbose then IO.println s!"refused {name}: {e}"
          continue
      let some f := core.findFunc? name | continue
      funcs := funcs + 1
      let t0 ← IO.monoMsNow
      if verbose then
        IO.println s!"start {name}"
        (← IO.getStdout).flush
      let mut seed := name.hash.toNat + 1
      for k in List.range n do
        -- a time budget per function (the kernel's evaluator has no sharing across calls, so
        -- a large input can be slow): the inputs left are not run
        if (← IO.monoMsNow) - t0 > 4000 then
          undecided := undecided + (n - k)
          break
        let (args, seed') := (f.params.mapM fun p => RecDiff.genValue core (k % 5) p.ty).run seed
        seed := seed'
        let args := if f.requires.any (·.boundary) then args.map RecDiff.asciiBytes else args
        let some vals := args.mapM (RecDiff.toVal core datas) | continue
        let arg : Rec.Val := match vals with
          | [] => .unit
          | _ => vals.dropLast.foldr Rec.Val.pair (vals.getLast!)
        -- the fuel bounds the depth of calls (a loop's passes count), not the work: small
        -- first, more when that is not enough (an answer never changes with more fuel); a
        -- function that cannot reach itself ends, so it gets more (the continuations of
        -- shared locals nest one per `val`)
        let muts := f.params.filter (·.mode == .refMut)
        let retT : Core.Ty := if muts.isEmpty then f.ret else .tuple (f.ret :: muts.map (·.ty))
        if (← IO.getEnv "CLEVER_REC_DIFF_VERBOSE") == some "profile" then
          let (_, counts) := (RecDiff.profRun S 400 fi arg).run (Array.replicate S.fns.length 0)
          let (_, _, fnNames) := Rec.FromCore.funcs core names
          let top := ((counts.toList.zip fnNames).toArray.qsort (fun a b => a.1 > b.1)).toList.take 8
          IO.println s!"profile {name}: {top}"
        let r1 := match Rec.run S 32 fi arg with
          | .more => Rec.run S (if reachesRec fi then 400 else 4096) fi arg
          | r => r
        let kv : Option (Option Core.Value) := match r1 with
          | .ok v => (RecDiff.ofVal core retT v).map some
          | .trap => some none
          | .more => none
        let tk ← IO.monoMsNow
        let some kv := kv | do
          undecided := undecided + 1
          if verbose then IO.println s!"undecided {name} {repr args} ({tk - t0} ms so far)"
        if verbose then IO.println s!"  kernel answered at {tk - t0} ms"
        calls := calls + 1
        let (iv, note) : Option Core.Value × String := match Flow.Interp.runFunctionWith { fuel := 20000000 } core m name args with
          | .ok r => match r.outcome with
            | .ok v =>
              -- with `&mut` parameters: the result and their final values
              (some (if muts.isEmpty then v else .tuple (v :: r.mutated.map (·.2))), "")
            | .error t => (none, s!" (trap {repr t})")
          | .error e => (none, s!" (error: {e})")
        -- not run by the interpreter (a host limitation, not a result)
        -- (and memory exhaustion: the kernel's meaning, like the Lean model's, has no heap
        -- limit and no call depth limit, SPEC-v3 §2.9, §2.5; a program traps where the kernel
        -- does not)
        if note.startsWith " (error" || note == " (trap Clever.Flow.TrapReason.outOfMemory)" ||
            note == " (trap Clever.Flow.TrapReason.stackOverflow)" ||
            -- a value that no caller can pass
            note == " (trap Clever.Flow.TrapReason.boundary)" then
          calls := calls - 1
          undecided := undecided + 1
          continue
        if kv != iv then
          bad := bad + 1
          if bad ≤ 20 then
            IO.println s!"MISMATCH {name} {repr args}: kernel {repr kv}, interpreter {repr iv}{note}"
      if verbose then
        IO.println s!"time {name}: {(← IO.monoMsNow) - t0} ms"
        (← IO.getStdout).flush
    let large := (res.filter fun (_, r) => match r with
      | .error m => (m.splitOn "nodes").length > 1
      | .ok _ => false).length
    IO.println s!"{file}: {funcs} functions, {calls} calls, {bad} mismatches, {undecided} undecided, {large} too large"
    return (if bad == 0 then 0 else 1)

/-- `clever kernel rec F`: the data kernel's view of `F`: its datatypes, its functions (and
whether each body has its declared type), and every law it translates or why not. -/
def cmdRec (file : String) : IO UInt32 := do
  let core ← match ← load file with
    | .ok c => pure c
    | .error e => IO.eprintln e; return 1
  let (S, res, fns) := Rec.FromCore.laws core core.laws
  let cx := Clever.Proof.Tactic.Rec.mkCx S fns
  IO.println s!"datatypes: {S.datas.length}, functions: {S.fns.length}, signature well typed: {S.ok}"
  for (fn, name) in S.fns.zip fns do
    let t := Rec.wt S [fn.arg] fn.body
    let okS := if t == some fn.ret then "ok" else s!"ILL-TYPED (body {repr t}, declared {repr fn.ret})"
    IO.println s!"fun {name}: {okS}\n  {Clever.Proof.Tactic.Rec.render cx ["arg"] fn.body}"
  for (n, r) in res do
    match r with
    | .ok l =>
      IO.println s!"law {n}: {Clever.Proof.Tactic.Rec.render cx (l.params.map (·.1)) l.law.claim}"
    | .error m => IO.println s!"law {n}: {m}"
  return 0

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | ["kernel", "fragment", f] => some (cmdFragment f)
  | ["kernel", "rec", f] => some (cmdRec f)
  | ["kernel", "rec-diff", f] => some (cmdRecDiff f 40)
  | ["kernel", "rec-diff", f, "--n", n] => some (cmdRecDiff f (n.toNat?.getD 40))
  | ["kernel", "diff", f] => some (cmdDiff f 40)
  | ["kernel", "diff", f, "--n", n] => some (cmdDiff f (n.toNat?.getD 40))
  | "kernel" :: "eval" :: f :: fn :: args => some (cmdEval f fn args)
  | ["kernel", "cnf", f, l] => some (cmdCnf f l none)
  | ["kernel", "cnf", f, l, "-o", o] => some (cmdCnf f l (some o))
  | ["kernel", "check", f, l, c] => some (cmdCheck f l c)
  | "kernel" :: "bench" :: fs@(_ :: _) => some (cmdBench fs)
  | "kernel" :: _ => some (do IO.eprintln s!"usage: {usage.headD ""}"; return 2)
  | _ => none

end Clever.Cli.Kernel
