#!/usr/bin/env python3
"""Names of a program in its Lean model (SPEC-v3 §3.8, "Names").

A Clever identifier may be spelled like a Lean keyword (`end`), a word Lean reads specially in
some position (`rec`), a name the model's prelude declares (`aidxU`), a Lean global the emitted
code mentions (`Array`), a generated helper (`f.stmt`), or a binder of the emitted code (`_t0`).
This script writes programs that use such words in every position that declares a name, and
checks that the model has no error and evaluates every call like `clever run`:

  locals    parameters (by value, `&`, `&mut`), `val`, `var`, loop variables, `while` state,
            tuple bindings, `when`-narrowed and lambda variables, `par for` index / chunk /
            element variables, parallel `let` components
  fun const data enum law       the global names, beside a program that uses every feature
  variant field tparam trait method instance member

Also proof texts that name such definitions, and laws with such names, under `clever prove`.
The words of a position that `clever check` rejects there are left out (bisection).

  tests/leanmodel/names.py            every word in every position (minutes)
  tests/leanmodel/names.py --fast     chosen words, every position, one model (seconds)
  tests/leanmodel/names.py --only locals,fun [--words a,b,c]

The positions, and the models of one position, run at once. Every compiler or Lean process
holds a token of the suite's core pool (tools/jobserver.py), so the script uses the cores the
other sections leave free; run by hand it starts at most --jobs of them (default: CLEVER_JOBS,
else the cores, up to 8).
"""
import argparse
import concurrent.futures as cf
import os
import re
import subprocess
import sys
import tempfile
import threading

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.environ.get("CLEVER", os.path.join(ROOT, ".lake", "build", "bin", "clever"))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import jobserver  # noqa: E402

os.environ["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ["PATH"]

# words Lean's parser treats specially somewhere, tactic names, Lean globals and auto-generated
# declarations; the keyword table, the prelude's names and `reservedNames` are read from their
# sources
CONTEXT = """
rec at from using only generalizing calc deriving termination_by decreasing_by this it nomatch
sorry Type Prop Sort match with where by do have let fun def theorem structure inductive class
instance section namespace open variable import end in then else if for return mut partial
private protected noncomputable unsafe macro syntax elab axiom opaque abbrev extends
set_option universe prefix infix notation example lemma obtain rcases rintro simp exact apply
intro induction cases rfl trivial nofun fix show assume suffices conv change admit stop next
case clear exists left right constructor decide omega unfold delta rw split injection
contradiction exfalso motive casesOn recOn noConfusion below brecOn ofNat toNat Fin Int Float
Char Prod Sum And Or Not Iff Eq HEq True False Exists Subtype Nat List Array String Option
Result Vector BitVec Except Id IO Unit Bool UInt8 UInt16 UInt32 UInt64 USize some none ok err
error propext Classical Quot Monad Functor Pure Bind Seq HAdd Add Sub Mul Div Mod Neg LT LE BEq
Hashable Ord Repr ToString Inhabited DecidableEq Decidable PUnit PProd ForIn ForInStep Std Lean
Meta Elab Tactic default inferInstance fst snd mp mpr pure bind map seq throw tryCatch get set
modify run check mk stmt impl host pre post mono measure measure_mono mono_aux ensures_0
satisfiable kernel renderImpl clvDecode clvEncode forIn forIn_eq sizeOf inj injEq ctorIdx
toCtorIdx ctorElim ctorElimType noConfusionType unary binary eq_1 eq_def eq_unfold induct
fun_cases match_1 congr_simp id cond panic print format mod div land lor eq ne lt le gt ge
absurd cast congr congrArg funext symm trans subst inv prev first cur fuel off acc size push
pop sum all any foldl extern Model This _t0 _t1 _r _x0 _y _a _b _g _n _ih _hrec _first _prev
a b e h i k m n o r t v x y u_x l_x f_x T_x v_mk
"""

# the fast check: words of each kind (keyword, contextual word, prelude name, Lean global,
# helper, generated declaration, binder of emitted code), all accepted in their positions
FAST_LOCALS = """rec at end open where have Type aidxU aset chkReq Trap Array Vector UInt64 Except
pure default stmt measure some id bind _t0 toVec mk List"""
FAST = {
    "fun": "rec end aidxU chkReq asub pure eq_def measure _t0 toString Nat mk",
    "const": "theorem aset id eq_1 _x0 decide",
    "data": "a b Vector Trap Render stmt",
    "enum": "at r Except Classical",
    "law": "where instance n default _h delta split",
    "variant": "casesOn String rec Array ofNat",
    "field": "Array mk UInt64 Vector end clvDecode",
    "tparam": "x T this Monad",
    "trait": "Inhabited Array open casesOn",
    "method": "pure mk UInt64 Except rec at",
}


def lean_text(name):
    return open(os.path.join(ROOT, "Clever", "Backend", name)).read()


def list_literal(text, start):
    body = text[text.index(start):]
    return re.findall(r'"([A-Za-z_][A-Za-z0-9_]*)"', body[:body.index("]")])


def declared(model):
    """The names the prelude of an emitted model declares at the top level."""
    text = model[model.index("/-! ## Prelude -/"):]
    text = text[:text.index("/-! ## ", 10)]
    return re.findall(r"^(?:@\[[^\]]*\] )?(?:noncomputable |partial )?"
                      r"(?:def|theorem|class|structure|inductive|abbrev|namespace) ([A-Za-z_]\w*)",
                      text, re.M)


# the program every global-name position is added to: it uses the prelude parts and the shapes
# of emitted code (contracts, loops, slices, bytes, buffers, sum types, generics, traits,
# recursion, `par`, floats, signed integers, laws)
SINK = """
data SkPt(val x: U64, val y: U64)
@derive(Eq, Ord)
data SkKey(val kx: U32, val ky: I16)
@derive(Eq)
enum SkSh { SkDot, SkAt(val p: SkKey), SkBox(val w: U32, val hh: U32) }
enum SkTree { SkLeaf(val lv: U64), SkNode(val lt: SkTree, val rt: SkTree) }
data SkPair<SkA, SkB>(val pa: SkA, val pb: SkB)
trait SkOp {
  fun skAp(&this, xx: U64): U64
  fun skTwice(&this, xx: U64): U64 = this.skAp(this.skAp(xx))
}
data SkAdd(val kk: U64)
impl SkOp for SkAdd { fun skAp(&this, xx: U64): U64 = xx +% this.kk }
fun <SkT: SkOp> skPar(op: &SkT, out: &mut Slice<U64>) {
  par for (ci, ch in out.chunks(2u64)) { for (jj in 0u64 until ch.len) { ch[jj] = op.skTwice(ci) } }
}
fun <SkT: SkOp> skRec(op: &SkT, nn: U64): U64 decreases (nn) =
  if (nn == 0u64) { op.skAp(1u64) } else { op.skAp(skRec(op, nn - 1u64)) }
fun skSum(tt: &SkTree, dd: U64): U64 decreases (dd) =
  if (dd == 0u64) { 0u64 } else { when (tt) {
    is SkTree.SkLeaf -> tt.lv
    is SkTree.SkNode -> skSum(tt.lt, dd - 1u64) +% skSum(tt.rt, dd - 1u64)
  } }
fun skReq(xx: U64, yy: U64): U64
  requires xx < 1000u64
  ensures result <= 1000u64
= if (yy < 1000u64) { yy } else { xx }
fun skBytes(bs: &Bytes, out: &mut Slice<U64>): U64 {
  var acc1 = 0u64
  for (ii in 0u64 until bs.len) { acc1 = acc1 *% 31u64 +% bs[ii].toU64() }
  if (out.len > 1u64) { out[1u64] = acc1 }
  var ww = 0u64
  while (ww < 3u64) decreases (3u64 - ww) { ww = ww + 1u64 }
  val arr = [acc1, ww, 3u64, 4u64]
  acc1 +% arr[ww]
}
fun skBuf(nn: U64): U64 {
  var bb = Buf<U64>()
  for (ii in 0u64 until nn) { bb.push(ii) }
  val oo: U64? = if (nn > 2u64) { bb[1u64] } else { null }
  val ss = -3i32
  (oo ?: 9u64) +% bb.len +% (if (ss < 0i32) { 1u64 } else { 0u64 })
}
export fun skOpt(xx: U64): I32? = if (xx > 2u64) { -4i32 } else { null }
fun skTwo(xx: U64): (U64, U64) = par(xx +% 1u64, xx +% 2u64)
fun skFloat(xx: F64): F64 = xx * 2.0f64
export fun skGo(xx: U64): U64 {
  var out = [0u64; 4]
  skPar(SkAdd(3u64), out)
  val bs = b"abc"
  val (ta, tb) = skTwo(xx)
  val tr = SkTree.SkNode(SkTree.SkLeaf(xx), SkTree.SkLeaf(2u64))
  val pp = SkPair(SkPt(xx, 1u64), SkKey(1u32, 2i16))
  val eq1 = SkSh.SkAt(pp.pb) == SkSh.SkAt(SkKey(1u32, 2i16))
  skBytes(bs, out) +% out[3] +% skRec(SkAdd(2u64), 3u64) +% skSum(tr, 5u64) +% skReq(5u64, xx) +%
    skBuf(4u64) +% ta *% tb +% pp.pa.x +% (if (eq1) { 1u64 } else { 0u64 })
}
law skLaw(xx: U64): skReq(5u64, xx) <= 1000u64
law skLean(xx: U64): xx +% 0u64 == xx
  proof by lean:
    intro xx
    simp
law skUse(xx: U64): xx +% 0u64 == xx
  proof by lean: exact skLean
"""


def pick(ws, k, j):
    """The j-th word of block k: every word takes every place (few words: padded)."""
    n = blocks(ws)
    return ws[(k + j) % n] if (k + j) % n < len(ws) else f"zz{j}"


def blocks(ws):
    """How many blocks give every word every place of the longest block."""
    return max(len(ws), MIN_BLOCKS)


MIN_BLOCKS = 24


def locals_block(ws, k):
    w = [pick(ws, k, j) for j in range(23)]
    return f"""fun locS{k}({w[0]}: U64, {w[1]}: &mut Slice<U64>, {w[2]}: &Bytes): U64
  requires {w[0]} < 100000u64
{{
  var {w[3]} = {w[0]} +% {w[1]}.len
  val {w[4]} = [{w[3]}, {w[0]}, 7u64, 9u64]
  for ({w[5]} in 0u64 until 4u64) {{
    {w[3]} = {w[3]} +% {w[4]}[{w[5]}]
    if ({w[5]} < {w[1]}.len) {{ {w[1]}[{w[5]}] = {w[3]} }}
  }}
  val ({w[6]}, {w[7]}) = locTwo({w[3]}, {w[0]})
  val ({w[8]}, {w[9]}) = par({w[6]} +% 1u64, {w[7]} +% 2u64)
  var {w[10]} = 0u64
  while ({w[10]} < 3u64) decreases (3u64 - {w[10]}) {{ {w[10]} = {w[10]} + 1u64 }}
  par for ({w[11]}, {w[12]} in {w[1]}.chunks(2u64)) {{
    for ({w[13]} in 0u64 until {w[12]}.len) {{ {w[12]}[{w[13]}] = {w[12]}[{w[13]}] +% {w[11]} +% {w[0]} }}
  }}
  par for ({w[14]}, {w[15]} in {w[1]}.elements()) {{ {w[15]} = {w[15]} +% {w[14]} }}
  val {w[16]} = if ({w[2]}.len > 1u64) {{ LocE.LocA({w[10]}) }} else {{ LocE.LocB }}
  when ({w[16]}) {{
    is LocE.LocA -> {{ {w[3]} = {w[3]} +% {w[16]}.lv }}
    is LocE.LocB -> {{}}
  }}
  var {w[17]} = Buf<U64>()
  {w[17]}.push({w[3]})
  {w[17]}.push({w[0]})
  for ({w[18]} in {w[17]}) {{ {w[3]} = {w[3]} +% {w[18]} }}
  val {w[19]}: U64? = if ({w[17]}.len > 1u64) {{ {w[17]}[1u64] }} else {{ null }}
  if ({w[19]} != null) {{ {w[3]} = {w[3]} +% {w[19]} }}
  val {w[20]} = LocR({w[3]}, {w[8]})
  val {w[21]} = {w[20]}.la +% {w[20]}.lb
  locApply({w[3]}) {{ {w[22]} -> {w[22]} *% 3u64 +% {w[8]} }} +% locRef({w[20]}, {w[1]}) +% {w[21]} +% {w[8]} *% {w[9]}
}}
export fun locX{k}(x: U64): U64 {{
  var s = [x; 5]
  locS{k}(x & 255u64, s, b"ab") +% s[0] +% s[3] *% 3u64
}}
"""


LOCALS_PRE = """data LocR(val la: U64, val lb: U64)
enum LocE { LocA(val lv: U64), LocB }
fun locTwo(a: U64, b: U64): (U64, U64) = (a +% b, a)
fun locApply(p: U64, q: (U64) -> U64): U64 = q(p) +% q(1u64)
fun locRef(p: &LocR, q: &Slice<U64>): U64 = p.la +% q.len
"""


def gen_locals(ws):
    n = range(blocks(ws))
    return LOCALS_PRE + "".join(locals_block(ws, k) for k in n), [f"locX{k} 41" for k in n]


def glob(decl, use):
    """A position of global names: one declaration per word, all used by exports."""
    def gen(ws):
        out, calls = SINK, ["skGo 7", "skOpt 3", "skOpt 1"]
        for k, w in enumerate(ws):
            out += decl.format(w=w, k=k) + "\n"
        for k, w in enumerate(ws):
            out += f"export fun use{k}(xq: U64): U64 {{\n  {use.format(w=w, k=k)}\n}}\n"
            calls.append(f"use{k} 5")
        return out, calls
    return gen


def gen_law(ws):
    out, calls = SINK, ["skGo 7", "skOpt 3", "skOpt 1"]
    for k, w in enumerate(ws):
        out += f"law {w}(xq: U64): (xq ^ {k}u64) ^ {k}u64 == xq\n  proof by lean:\n    intro xq\n    bv_decide\n"
    return out, calls


def gen_variant(ws):
    out, calls = "", []
    for k in range(blocks(ws)):
        w = [pick(ws, k, j) for j in range(6)]
        rec = f", {w[4]}(val {w[5]}: U64, val rr: VarE{k})" if k % 2 else f", {w[4]}(val {w[5]}: U64)"
        out += f"""enum VarE{k} {{ {w[0]}, {w[1]}(val {w[2]}: U64), {w[3]}(val ff: U32){rec} }}
export fun var{k}(x: U64): U64 {{
  val v = if (x > 3u64) {{ VarE{k}.{w[1]}(x) }} else {{ VarE{k}.{w[0]} }}
  when (v) {{
    is VarE{k}.{w[1]} -> v.{w[2]}
    is VarE{k}.{w[0]} -> 11u64
    else -> 12u64
  }}
}}
"""
        calls += [f"var{k} 5", f"var{k} 1"]
        if k % 2 == 0:
            out += f"export fun varR{k}(x: U64): VarE{k} = if (x > 3u64) {{ VarE{k}.{w[1]}(x) }} else {{ VarE{k}.{w[0]} }}\n"
            calls += [f"varR{k} 5", f"varR{k} 0"]
    return out, calls


def gen_field(ws):
    out, calls = "", []
    for k in range(blocks(ws)):
        w = [pick(ws, k, j) for j in range(6)]
        out += f"""@derive(Eq)
data FldI{k}(val {w[3]}: U32, val {w[4]}: Array<U32, 2>)
data FldR{k}<FT>(val {w[0]}: U64, val {w[1]}: Buf<FldI{k}>, val {w[2]}: FldI{k}, val {w[5]}: FT?)
export fun fld{k}(x: U64): U64 {{
  var r = FldR{k}<U64>({w[0]} = x, {w[1]} = Buf<FldI{k}>(), {w[2]} = FldI{k}(x.truncU32(), [1u32, 2u32]), {w[5]} = x)
  r.{w[1]}.push(FldI{k}(3u32, [4u32, 5u32]))
  val q = r.{w[5]}
  val same = r.{w[2]} == FldI{k}(7u32, [1u32, 2u32])
  r.{w[0]} +% r.{w[1]}.len +% r.{w[1]}[0u64].{w[3]}.toU64() +% r.{w[2]}.{w[4]}[1].toU64() +% (q ?: 0u64) +%
    (if (same) {{ 1u64 }} else {{ 0u64 }})
}}
export fun fldB{k}(b: &Bytes): U64 {{
  if (b.len < 24u64) {{ return 0u64 }}
  fldD{k}(b.records<FldI{k}>(0u64, 2u64))
}}
fun fldD{k}(rs: &Slice<FldI{k}>): U64 = rs[1u64].{w[3]}.toU64() +% rs[0u64].{w[4]}[1].toU64()
"""
        calls += [f"fld{k} 7", f'fldB{k} {list(range(24))}'.replace(" ", "").replace("[", " [")]
    return out, calls


def gen_tparam(ws):
    out, calls = SINK, []
    for k in range(blocks(ws)):
        a, b, c = (pick(ws, k, j) for j in range(3))
        out += f"""data TpD{k}<{a}, {b}>(val ta: {a}, val tb: {b})
fun <{a}, {c}: SkOp> tpF{k}(xa: {a}, xc: &{c}, n: U64): U64 decreases (n) {{
  val pr = TpD{k}(xa, n)
  if (n == 0u64) {{ xc.skAp(pr.tb) }} else {{ tpF{k}(pr.ta, xc, n - 1u64) +% xc.skTwice(pr.tb) }}
}}
fun <{c}: SkOp> tpP{k}(xc: &{c}, out: &mut Slice<U64>) {{
  par for (i, y in out.elements()) {{ y = xc.skAp(i) }}
}}
export fun tp{k}(x: U64): U64 {{
  var s = [x; 3]
  tpP{k}(SkAdd(4u64), s)
  tpF{k}(3u8, SkAdd(x), 2u64) +% s[2]
}}
"""
        calls.append(f"tp{k} 9")
    return out, calls


def gen_trait(ws):
    out, calls = SINK, []
    for k, w in enumerate(ws):
        out += f"""trait {w} {{
  fun trM{k}(&this, x: U64): U64
  fun trD{k}(&this, x: U64): U64 = this.trM{k}(x) +% 1u64
}}
impl {w} for SkPt {{ fun trM{k}(&this, x: U64): U64 = this.x +% x }}
fun <TA: {w}> trF{k}(v: &TA, x: U64): U64 = v.trD{k}(x)
export fun tr{k}(x: U64): U64 = trF{k}(SkPt(x, 2u64), 3u64)
"""
        calls.append(f"tr{k} 9")
    return out, calls


def gen_method(ws):
    out, calls = SINK, []
    for k in range(blocks(ws)):
        a, b, c = (pick(ws, k, j) for j in range(3))
        # a trait method, a default method calling it, and (elsewhere) global functions that
        # share their names with the methods of the trait whose namespace is open there
        out += f"""trait MtT{k} {{
  fun {a}(&this, x: U64): U64
  fun {b}(&this, y: &Array<U64, 2>): Buf<U64>
  fun {c}(&this, x: U64): U64 {{
    val zs = this.{b}([x, x])
    mtG{k}(this.{a}(x)) +% zs.len
  }}
}}
fun mtG{k}(x: U64): U64 = x *% 3u64
impl MtT{k} for SkPt {{
  fun {a}(&this, x: U64): U64 = this.x +% x
  fun {b}(&this, y: &Array<U64, 2>): Buf<U64> {{
    var bb = Buf<U64>()
    bb.push(y[0])
    bb
  }}
}}
fun <TA: MtT{k}> mtF{k}(v: &TA, x: U64): U64 = v.{c}(x)
export fun mt{k}(x: U64): U64 = mtF{k}(SkPt(x, 2u64), 3u64)
"""
        calls.append(f"mt{k} 9")
    return out, calls


def gen_instance(ws):
    out, calls = SINK, []
    for k, w in enumerate(ws):
        out += f"""module InM{k}(N: U64) {{
  fun add(x: U64): U64 = x +% N
  fun twice(x: U64): U64 = add(add(x))
  law inL(x: U64): add(x) == x +% N
}}
instance {w} = InM{k}({k + 1})
export fun in{k}(x: U64): U64 = {w}.twice(x)
"""
        calls.append(f"in{k} 9")
    return out, calls


def gen_member(ws):
    out, calls = SINK, []
    for k in range(blocks(ws)):
        a, b = (pick(ws, k, j) for j in range(2))
        # a global named like a member of another instance is called from that instance's file
        out += f"""module MbM{k}(N: U64) {{
  const {b}: U64 = N +% 1
  fun {a}(x: U64): U64 = x +% N +% {b}
  fun mbT(x: U64): U64 = {a}({a}(x)) +% skReq(1u64, x)
}}
instance MbI{k} = MbM{k}({k + 1})
export fun mb{k}(x: U64): U64 = MbI{k}.mbT(x)
"""
        calls.append(f"mb{k} 9")
    return out, calls


# programs that a list of words cannot describe: names of two kinds that meet
CROSS = """
// a trait method and a constant, a type and a global function share names
trait CrA { fun crStep(&this, x: U64): U64
  fun CrNum(&this, n: U64): U64
  fun crAll(&this, x: U64): U64 = this.CrNum(this.crStep(x)) }
data CrNum(val v: U64)
fun crPlus(n: CrNum): U64 = n.v *% 5u64
fun crStep(x: U64): U64 = x *% 5u64
data CrD(val v: U64)
impl CrA for CrD { fun crStep(&this, x: U64): U64 = x +% this.v
  fun CrNum(&this, n: U64): U64 = n +% this.v }
export fun crossTrait(x: U64): U64 = CrD(2u64).crAll(x) +% crStep(x)
// a member of an instance and a global function
fun crAdd(x: U64): U64 = x +% 100u64
module CrM(N: U64) {
  fun crAdd2(x: U64): U64 = x +% N
  fun crMul(x: U64): U64 = crAdd2(x) *% 2u64
}
instance CrI = CrM(3)
export fun crossInst(x: U64): U64 = CrI.crMul(x) +% crAdd(x)
// a recursive enum whose variants are named like the types its rendering mentions
enum CrJ { String(val s: U64), Array(val x: CrJ, val y: CrJ), Render, List(val o: CrJ?) }
export fun crossEnum(x: U64): U64 {
  val v = CrJ.Array(CrJ.String(x), CrJ.Render)
  when (v) { is CrJ.Array -> 1u64
    else -> x }
}
// a field named like the type of a later field; a type parameter named like a constant
data crT(val v: U64)
data CrF(val crT: U64, val w: crT, val CrF: U32)
const CrC: U64 = 9u64
fun <CrC> crossTp(x: CrC, n: U64): U64 = n +% 1u64
export fun crossField(x: U64): U64 {
  val f = CrF(x, crT(4u64), 3u32)
  f.crT +% f.w.v +% crossTp(f.CrF, CrC)
}
// helpers: a function of every suffix name, called where the namespace of another is open
fun stmt(x: U64): U64 = x +% 1u64
fun measure(x: U64): U64 = x +% 2u64
fun eq_1(x: U64): U64 = x +% 3u64
fun eq_def(x: U64): U64 = x +% 4u64
fun crEns(x: U64): U64
  ensures result == stmt(x)
    proof by lean:
      unfold crEns stmt
      simp
= x +% 1u64
fun crRec(n: U64): U64 decreases (n) = if (n == 0u64) { eq_def(0u64) } else { measure(crRec(n - 1u64)) }
law crStmt(x: U64): stmt(x) == x +% 1u64
  proof by lean:
    intro x
    unfold stmt
    simp
law crEq(x: U64): eq_1(x) +% eq_def(x) == x +% x +% 7u64
  proof by lean:
    intro x
    unfold eq_1 eq_def
    bv_decide
export fun crossHelpers(x: U64): U64 = crRec(x) +% crEns(x) +% stmt(x)
"""
CROSS_CALLS = ["crossTrait 3", "crossInst 4", "crossEnum 5", "crossField 6", "crossHelpers 3"]

# proof texts that name definitions as the model spells them, and laws named like keywords
# (the audit of `clever prove` must find their theorems)
PROOFS = """
fun end(at: U64, from: U64): U64
  ensures result == at +% from
    proof by lean:
      intro «at» «from»
      unfold «end»
      simp
= at +% from
fun aidxU(x: U64): U64 = x ^ 5u64
fun use(xs: &Slice<U64>): U64 = if (xs.len > 0u64) { xs[0u64] } else { 0u64 }
fun _t0(x: U64): U64 = x | 1u64
law rec(at: U64): end(at, 0u64) == at
  proof by lean:
    intro «at»
    unfold «end»
    simp
law theorem(x: U64): end(x, 0u64) == x
  proof by lean: exact «rec»
law instance(x: U64): aidxU(aidxU(x)) == x
  proof by lean:
    intro x
    unfold u_aidxU
    simp [UInt64.xor_assoc]
law List(x: U64): _t0(x) == x | 1u64
  proof by lean:
    intro x
    unfold u__t0
    simp
law default(pure: U64): end(pure, 1u64) == pure +% 1u64
  proof by bv
"""
PROOFS_WANT = {"rec": "proven", "theorem": "proven", "instance": "proven", "List": "proven",
               "default": "proven (clever kernel)", "end.ensures.0": "proven"}

POSITIONS = {
    "locals": gen_locals,
    "fun": glob("fun {w}(xq: U64): U64 = xq +% {k}u64", "{w}({w}(xq))"),
    "const": glob("const {w}: U64 = {k}u64", "{w} +% xq"),
    "data": glob("@derive(Eq)\ndata {w}(val ga: U64, val gb: U32)",
                 "val gv = {w}(xq, 2u32)\n  if (gv == {w}(5u64, 2u32)) {{ gv.ga }} else {{ 0u64 }}"),
    "enum": glob("@derive(Eq)\nenum {w} {{ Ga, Gb(val gx: U64), Gc(val gy: {w}) }}",
                 "val gv = {w}.Gb(xq)\n  when (gv) {{ is {w}.Gb -> gv.gx\n    else -> 0u64 }}"),
    "law": gen_law,
    "variant": gen_variant,
    "field": gen_field,
    "tparam": gen_tparam,
    "trait": gen_trait,
    "method": gen_method,
    "instance": gen_instance,
    "member": gen_member,
}


class Run:
    def __init__(self, d, jobs):
        self.d = d
        self.free = threading.Semaphore(jobs)
        self.seen = []

    def write(self, name, text):
        p = os.path.join(self.d, name)
        with open(p, "w") as f:
            f.write(text)
        return p

    def sh(self, *args, **kw):
        """Run one process, holding one core of the pool."""
        with self.free, jobserver.slot():
            return subprocess.run(args, capture_output=True, text=True, **kw)

    def check(self, text):
        p = self.write(f"check{threading.get_ident()}.clvr", text)  # positions run at once
        r = self.sh(CLEVER, "check", p)
        return r.returncode == 0, r.stdout + r.stderr

    def template(self, gen):
        """The position's program without any chosen word must pass (else no word would)."""
        if gen not in self.seen:
            self.seen.append(gen)
            ok, out = self.check(gen(["zzWord"])[0])
            # (an instance's name is capitalized)
            if not ok and not self.check(gen(["ZzWord"])[0])[0]:
                sys.exit(f"names.py: the program of a position is rejected: {out[:600]}")

    def accepted(self, gen, ws):
        """The words the front end takes in this position."""
        if not ws:
            return []
        ok, out = self.check(gen(ws)[0])
        if ok:
            return ws
        self.template(gen)
        named = {w for w in re.findall(r"`(\w+)`", out) if w in ws}
        if len(ws) == 1:
            return []
        if named and len(named) < len(ws) // 2:
            rest = self.accepted(gen, [w for w in ws if w not in named])
            return rest + [w for w in sorted(named) if self.check(gen([w])[0])[0]
                           and self.check(gen(rest + [w])[0])[0]]
        h = len(ws) // 2
        both = self.accepted(gen, ws[:h]) + self.accepted(gen, ws[h:])
        return both if both == ws or self.check(gen(both)[0])[0] else self.accepted(gen, both)

    def model(self, name, text, calls):
        """Errors of the model of `text`, with its calls compared with `clever run`."""
        src = self.write(name + ".clvr", text)
        cfile = self.write(name + ".calls", "\n".join(calls) + "\n")
        lean = os.path.join(self.d, name + ".lean")
        r = self.sh(CLEVER, "lean", src, "-o", lean, "--calls", cfile)
        if r.returncode:
            return [f"clever lean: {(r.stderr or r.stdout).strip()[:300]}"]
        lines = open(lean).read().split("\n")
        r = self.sh("lake", "env", "lean", lean, cwd=ROOT)
        bad = [f"{m[1][:140]}  [{lines[int(m[0]) - 1].strip()[:120]}]" for m in
               re.findall(r"^\S+?:(\d+):\d+: error[^:]*: (.*)$", r.stdout, re.M)]
        if bad or r.returncode:
            return bad or [r.stdout[-400:] + r.stderr[-400:]]

        def blocks(s):
            return [b.split("\n", 1)[1].strip() if "\n" in b else ""
                    for b in re.split(r"^>>> ", s, flags=re.M)[1:]]
        run = self.sh(CLEVER, "run", src, "--calls", cfile)
        want, got = blocks(run.stdout), blocks(r.stdout)
        if len(want) != len(calls) or len(got) != len(calls):
            return [f"{len(calls)} calls, {len(want)} results of clever run, {len(got)} of the model"]
        return [f"{c}: clever run gives {w!r}, the model {g!r}"
                for c, w, g in zip(calls, want, got) if w != g]


    def proofs(self):
        src = self.write("proofs.clvr", PROOFS)
        r = self.sh(CLEVER, "prove", src, "-o", os.path.join(self.d, "p.json"), "--cache",
                    os.path.join(self.d, "cache"), cwd=ROOT)
        got = {m[1]: m[0] for m in
               re.findall(r"^(proven \(clever kernel\)|\w+) +(\S+)", r.stdout, re.M)}
        return [f"{n}: {got.get(n)}, want {w} [{r.stderr.strip()[:200]}]"
                for n, w in PROOFS_WANT.items() if got.get(n) != w]


def report(title, errs):
    for e in errs[:8]:
        print(f"FAIL {title}: {e}")
    if len(errs) > 8:
        print(f"FAIL {title}: {len(errs) - 8} more")
    return bool(errs)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fast", action="store_true")
    ap.add_argument("--only")
    ap.add_argument("--words")
    ap.add_argument("--keep")
    ap.add_argument("--jobs", type=int, help="processes at once (default: the pool's tokens)")
    o = ap.parse_args()
    cores = os.cpu_count() or 2
    # with a pool the tokens are the bound; CLEVER_JOBS is for tools that take none
    jobs = o.jobs or (cores if os.environ.get(jobserver.ENV) else
                      int(os.environ.get("CLEVER_JOBS") or min(8, cores)))
    tmp = o.keep or tempfile.mkdtemp()
    os.makedirs(tmp, exist_ok=True)
    run = Run(tmp, max(1, jobs))
    bad = False
    if o.fast:
        # one model with every position: locals over chosen words, and a few words of each kind
        # as each kind of name
        models = []
        text, calls = LOCALS_PRE, []
        ws = FAST_LOCALS.split()
        for k in range(0, len(ws), 3):
            text += locals_block(ws, k)
            calls.append(f"locX{k} 41")
        models.append(("locals", text, calls))
        text, calls = SINK, ["skGo 7", "skOpt 3", "skOpt 1"]
        global MIN_BLOCKS
        MIN_BLOCKS = 7  # no position but the locals has more than 6 places
        for pos, names in FAST.items():
            t, c = POSITIONS[pos](names.split())
            text += t.replace(SINK, "").replace("use", "use" + pos)
            calls += [x.replace("use", "use" + pos) for x in c if not x.startswith("sk")]
        models += [("globals", text, calls), ("cross", CROSS, CROSS_CALLS)]
        with cf.ThreadPoolExecutor(len(models)) as ex:
            for m, errs in zip(models, ex.map(lambda m: run.model(*m), models)):
                bad |= report(m[0], errs)
    else:
        probe = os.path.join(tmp, "probe.lean")
        subprocess.run([CLEVER, "lean", run.write("probe.clvr", SINK), "-o", probe], check=True)
        src = lean_text("LeanModel.lean")
        words = (list_literal(lean_text("LeanKeywords.lean"), "def leanTokenWords") +
                 CONTEXT.split() + list_literal(src, "def reservedNames") +
                 list_literal(src, "def reservedFields") + list_literal(src, "def suffixName") +
                 declared(open(probe).read()))
        sink = set(re.findall(r"\w+", SINK + LOCALS_PRE))
        words = list(dict.fromkeys(w for w in words if w not in sink))
        if o.words:
            words = o.words.split(",")
        only = o.only.split(",") if o.only else list(POSITIONS) + ["cross", "proofs"]

        def position(pos):
            """The errors of one position, and how many words it takes."""
            if pos == "proofs":
                return run.proofs(), None
            if pos == "cross":
                return run.model("cross", CROSS, CROSS_CALLS), None
            g = POSITIONS[pos]
            ws = run.accepted(g, words)
            progs = [g(ws[i:i + 120]) for i in range(0, len(ws), 120)]
            with cf.ThreadPoolExecutor(max(1, len(progs))) as ex:
                errs = ex.map(lambda a: run.model(f"{pos}{a[0]}", *a[1]), enumerate(progs))
                return [e for es in errs for e in es], len(ws)

        # these threads only wait: `Run.sh` bounds the processes
        with cf.ThreadPoolExecutor(max(1, len(only))) as ex:
            for pos, (errs, n) in zip(only, ex.map(position, only)):
                bad |= report(pos, errs)
                if n is not None:
                    print(f"{pos}: {n} words of {len(words)}", flush=True)
    if not bad:
        print("leanmodel names: ok")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
