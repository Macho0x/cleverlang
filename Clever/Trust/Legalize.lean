import Clever.Flow.Legalize

/-!
# Clever.Trust.Legalize — which legalization rewrites a build used, and their lemmas
(SPEC-v3 §6.2)

`Flow.Legalize` rewrites a module for its target; `Clever/Flow/LegalizeProofs.lean` proves
the rewrites correct one by one. This module names every rewrite, says which theorem
proves it (`none`: no lemma yet, the rewrite is tested only), and counts how often a
module needs each one, by reading the module **before** legalization: every instruction
whose width or kind the target does not support is rewritten by exactly the rewrite
named here (`Legalize.legInst`, `narrowBin`, `pairBin`, `nativeBin`, `expandPrims`,
`desugarSigned`, `Scalarize`).

The lemmas prove the algorithm of a rewrite over `BitVec`/`Nat` (`binNat`, the
interpreter's semantics of `Inst.bin`); that the Flow instructions the rewrite emits
evaluate to that algorithm is the gap the file's header states, which is tested. The
trust report therefore lists a rewrite with a lemma under *proven (the algorithm; its
emission tested)* and one without under *tested*.

The C route needs no rewrite (`Legalize.legalize .c` is the identity: C has
`unsigned __int128`), so a C build lists none.

Owner: `trust`.
-/

namespace Clever.Trust.Legalize

open Clever.Flow

structure Use where
  rewrite : String
  lemma   : Option String
  uses    : Nat
  deriving Repr, Inhabited

/-- Whether a width is narrow (kept zero-extended in `bv 32`) on wasm. -/
def narrow (w : W) : Bool := w == .w1 || w == .w8 || w == .w16

/-- The rewrite (and its lemma) an instruction needs on a wasm route; `none` when the
instruction is kept as it is. `direct`: the reference emitter's route (expands `mulhiU 64`
and scalarizes vectors); otherwise the LLVM route (`legalizeWasmC`). -/
def classify (direct : Bool) : Inst → List (String × Option String)
  | .bin _ op w _ _ =>
    if w == .w128 then
      match op with
      | .add => [("pair add", some "Legalize.Proofs.pairAdd_correct")]
      | .sub => [("pair sub", some "Legalize.Proofs.pairSub_correct")]
      | .mul =>
        [("pair mul", some "Legalize.Proofs.pairMul_correct")] ++
          (if direct then [("mulhiU 64 expansion", some "Legalize.Proofs.mulhiShort_correct")] else [])
      | .shl => [("pair shl", some "Legalize.Proofs.pairShl_correct")]
      | .lshr => [("pair lshr", some "Legalize.Proofs.pairShr_correct")]
      | .eq | .ne | .ult | .ule | .ugt | .uge =>
        [("pair compare", some "Legalize.Proofs.pairCmp_correct")]
      | .and | .or | .xor => [("pair bitwise", some "Legalize.Proofs.pairBitwise_correct")]
      | .udiv | .urem => [("pair division (helper __clever_udivmod128)", none)]
      | .rotl | .rotr => [("pair rotate", none)]
      | _ => [("signed 128-bit desugaring", none)]
    else if narrow w then
      if op.isSigned then [("signed narrow desugaring", none)]
      else match op with
      | .add | .sub | .mul | .shl => [("narrow masked op", some "Legalize.Proofs.narrow_masked")]
      | .udiv | .urem | .and | .or | .xor | .lshr =>
        [("narrow unmasked op", some "Legalize.Proofs.narrow_unmasked")]
      | .eq | .ne | .ult | .ule | .ugt | .uge =>
        [("narrow compare", some "Legalize.Proofs.narrow_unmasked")]
      | .mulhiU => [("narrow mulhiU", some "Legalize.Proofs.narrow_mulhi")]
      | _ => [("narrow rotate", none)]
    else if op == .mulhiU && w == .w32 then
      [("mulhiU 32 via a 64-bit product", some "Legalize.Proofs.mulhi32_correct")]
    else if op == .mulhiU && w == .w64 && direct then
      [("mulhiU 64 expansion", some "Legalize.Proofs.mulhiShort_correct")]
    else if op.isSigned && !(w == .w32 || w == .w64) || op == .mulhiS then
      [("signed desugaring", none)]
    else []
  | .not _ w _ =>
    if narrow w then [("narrow not", some "Legalize.Proofs.narrow_not")]
    else if w == .w128 then [("pair not", none)] else []
  | .zext _ f t _ | .trunc _ f t _ =>
    if f == .w128 || t == .w128 then [("pair width conversion", none)]
    else if narrow f || narrow t then [("narrow width conversion", none)] else []
  | .sext _ f t _ =>
    if f == .w32 && t == .w64 then [] else [("sign extension desugaring", none)]
  | .load _ w _ | .store w _ _ =>
    if w == .w128 then [("128-bit memory access as two 64-bit accesses", none)]
    else if narrow w then [("narrow memory access (relaxed form)", none)] else []
  | .prim _ (.scalar (.limb .sqrNModPM256)) _ => [("public-count primitive loop expansion", none)]
  | .prim ds p args =>
    if (p.expand? ds args 0).isSome then [("primitive expansion", none)] else []
  | .vload .. | .vstore .. => if direct then [("vector scalarization", none)] else []
  | _ => []

partial def scan (direct : Bool) (xs : List Inst) : List String × List (String × Option String) :=
  xs.foldl (fun (acc : List String × List (String × Option String)) i =>
    let here := classify direct i
    let (ns, ls) := acc
    let acc := (ns ++ here.map (·.1), (here.foldl (fun l (n, lm) =>
      if l.any (·.1 == n) then l else l ++ [(n, lm)]) ls))
    match i with
    | .block _ b | .loop _ b =>
      let (n2, l2) := scan direct b
      (acc.1 ++ n2, l2.foldl (fun l (n, lm) => if l.any (·.1 == n) then l else l ++ [(n, lm)]) acc.2)
    | .switch _ _ as d =>
      let (n2, l2) := scan direct (as.flatMap (·.2) ++ d)
      (acc.1 ++ n2, l2.foldl (fun l (n, lm) => if l.any (·.1 == n) then l else l ++ [(n, lm)]) acc.2)
    | .ite _ t e =>
      let (n2, l2) := scan direct (t ++ e)
      (acc.1 ++ n2, l2.foldl (fun l (n, lm) => if l.any (·.1 == n) then l else l ++ [(n, lm)]) acc.2)
    | _ => acc) ([], [])

/-- The rewrites a module needs on a wasm route, sorted by name, with their counts. -/
def uses (direct : Bool) (m : Module) : List Use :=
  let (names, lemmas) := scan direct (m.funcs.flatMap (·.body))
  let sorted := lemmas.mergeSort fun a b => a.1 < b.1
  sorted.map fun (n, lm) => { rewrite := n, lemma := lm, uses := (names.filter (· == n)).length }

end Clever.Trust.Legalize
