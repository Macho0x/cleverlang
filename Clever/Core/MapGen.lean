import Clever.Syntax.Token
import Clever.Core.Types

/-!
# Clever.Core.MapGen — `Map<K, V>` and `Set<K>` (SPEC-v3 §2.2, §2.9, §17.1; owner `bytes`)

A map is a B+tree in one byte buffer (SPEC-v3 §17.1, replacing Map v3.0's sorted array):
insertion, removal and lookup are O(log n), iteration walks the linked leaves in ascending key
order. A `Set<K>` is the same tree with no values. Elab types a map `Ty.adt "std$Map" [K, V]`
(a set `std$Set [K]`), so a map is never confused with its bytes, and `Core/Strings.lean`
erases it to `Bytes` like a `String`: moves, drops, `share()` and copy-on-write are those of
`Bytes`. The empty map is the empty buffer (no allocation), and a map whose last key is
removed becomes the empty buffer again.

Layout (all words little-endian `U64`):

* header, 48 bytes: `count`, `root` (offset of the root node), `height` (internal levels;
  0 when the root is a leaf), `free` (first node of the free list, 0 if none), `garbage`
  (bytes of free nodes and dead key blobs), `first` (the leftmost leaf, which never changes).
* node, `NB` bytes: `n` (keys), `next` (the next leaf; the free-list link of a free node),
  then `CAP + 1` key slots of `KS` bytes, then for a leaf `CAP + 1` values of `VS` bytes and
  for an internal node `CAP + 2` child offsets. A node holds at most `CAP` keys between
  operations (the extra slot lets an insertion overflow before the split), and every node
  but the root at least `HALF = CAP / 2`. An internal node's separator `i` is a key `s` with
  every key of child `i` below `s` and every key of child `i + 1` at least `s` (the least key
  of child `i + 1`'s subtree when it was made).
* key slot: a scalar key's little-endian bytes (`Bool` as 0/1, so the unsigned order is the
  key order); a byte-string key (`Bytes`, `String`) uses split parallel arrays inside the node:
  `CAP + 1` inline 8-byte big-endian zero-padded prefix words at `nd + 16` (the same layout as
  `U64` keys, so the sentinel-padded linear scan applies directly without touching any blob),
  followed by `CAP + 1` metadata words at `nd + 16 + (CAP + 1) * 8` holding either the exact
  key length (`0..8`, completely inline with no blob allocated!) or the offset (`> 8`) of a
  *blob* `[rc: U32][len: U32][bytes]` appended to the buffer, shared by a leaf slot and the
  separators copied from it (`rc` counts them); a blob whose count reaches 0 is garbage.
* pad: every key slot (prefix slot for byte-string keys) of a node at or past its count holds
  all ones, which is at least every key/prefix, so the in-node search (`lb`/`ub`) is a linear
  scan that stops at the first slot not below the search key/prefix without testing the count.
  Every operation that empties a slot pads it (`pad`, `pad1`); a node taken from the free list
  or appended is padded whole.

Removal rebalances (borrow from a sibling with more than `HALF` keys, else merge), so the
height is `O(log n)` in the current size, and finds the removed value on its one descent.
Freed nodes go to the free list; when the garbage is more than half of a buffer of at least
8 KiB, the map is rebuilt by bulk loading (leaves filled evenly in key order, then each
internal level), O(n), so amortised O(1) per removal. Node moves (`mv`) and the search take a
precondition that the node lies in the buffer, checked once per call, so their loops carry no
bounds checks (SPEC-v2 §1). A cursor (for iteration) is `leaf << 6 | slot`, 0 at the end.

The operations are ordinary Clever functions over the bytes, generated once per pair of key
and value types the program names (`Map<U64, U32>` makes `clvMap_U64_U32_get`, ...), and
appended to the program like the prelude (`Driver.withPrelude`). Elab's methods (`get`,
`set`, ...) and `for` loops call them. Keys: `U8`, `U16`, `U32`, `U64`, `Bool`, `Bytes`,
`String`; values: `U8`..`U64` and `Bool`.
-/

namespace Clever.Core.MapGen

/-- Byte size of a key or value type name; `none` if maps do not take it yet. -/
def sizeOf? : String → Option Nat
  | "Bool" | "U8" => some 1
  | "U16" => some 2
  | "U32" => some 4
  | "U64" => some 8
  | _ => none

/-- Byte size of a scalar key type (the tree's key slot): the value types of `sizeOf?`, and
the signed integers, stored with the sign bit flipped (`I32` `x` as the `U32`
`x.truncU32() ^ 2^31`), so the unsigned order of a slot is the signed order of its key and
the all-ones pad is above every key. `none` for any other key. -/
def keySizeOf? : String → Option Nat
  | "I8" => some 1
  | "I16" => some 2
  | "I32" => some 4
  | "I64" => some 8
  | k => sizeOf? k

/-- The prefix of the helpers of `Map<K, V>` (`v = none`: `Set<K>`). -/
def prefixOf (k : String) (v : Option String) : String :=
  match v with
  | some v => s!"clvMap_{k}_{v}_"
  | none => s!"clvSet_{k}_"

/-- An expression reading a `t` at byte offset `off` of the byte view `b`. -/
def load (t b off : String) : String :=
  match t with
  | "Bool" => s!"({b}[{off}] != 0u8)"
  | "U8" => s!"{b}[{off}]"
  | _ => s!"{b}.loadLe{(sizeOf? t).getD 8 * 8}({off})"

/-- A statement storing `x : t` at byte offset `off` of `b`. -/
def store (t b off x : String) : String :=
  match t with
  | "Bool" => s!"{b}[{off}] = if ({x}) \{ 1u8 } else \{ 0u8 }"
  | "U8" => s!"{b}[{off}] = {x}"
  | _ => s!"{b}.storeLe{(sizeOf? t).getD 8 * 8}({off}, {x})"

/-! ## Maps of any value type (SPEC-v3 §2.13)

A value type the tree does not store inline (a record, an enum, `U128`, a signed integer, a
float, a heap value such as `String`, `Buf<T>` or another `Map`) makes a *wide* map: the
record `R(val t: Bytes, val v: Buf<V?>, val f: Buf<U64>)`, whose tree `t` maps each key to
the index of its value in `v`, `f` listing the free slots of `v` (`null`) for reuse. Elab
types it `std$Map [K, V]` like any map; `Core/Strings.lean` erases it to the record, so its
moves, drops, `share()` and copy-on-write are a heap record's (§2.3), and dropping a map drops
its values. The helpers (`clvMapW_<K>_<V>_…`) are Clever over the tree of `Map<K, U64>`. -/

/-- A map value type stored out of line (a wide map). -/
def wide (v : String) : Bool := (sizeOf? v).isNone

/-- `v` as a part of an identifier, one name for each type: an underscore is written twice and
every other character that no identifier has as `_` and a capital, so a mangled name reads
back in one way only: `Buf<U64>` ↦ `Buf_LU64_G`, `A_B` ↦ `A__B`. No code is `_R` or `_` and a
small letter or digit: those end a mangled name in the names below. -/
def mangle (v : String) : String :=
  String.join (v.toList.filterMap fun c =>
    if c.isAlphanum then some c.toString
    else match c with
      | '_' => some "__" | '<' => some "_L" | '>' => some "_G" | ',' => some "_C" | '?' => some "_Q"
      | '[' => some "_S" | ']' => some "_E" | ' ' => none | c => some s!"_X{c.toNat}X")

/-- The prefix of the helpers of a wide `Map<k, v>` and the name of its record. -/
def widePrefix (k v : String) : String := s!"clvMapW_{k}_{mangle v}_"
def wideRec (k v : String) : String := widePrefix k v ++ "R"

/-- A type's text as it is written, without spaces (`Map<String, U64>` ↦
`Map<String,U64>`), the form `wide*` names are made from. -/
def tyText (t : Clever.Core.Ty) : String := String.join ((toString t).splitOn " ")

/-- Is `k` a key of an *ordered* map (SPEC-v3 §2.2): a record or enum of the program with an
`Ord` impl, derived or written, which the tree's key slots cannot hold? -/
def ordKey (k : String) : Bool := (keySizeOf? k).isNone && k != "Bytes" && k != "String"

/-- The prefix of the helpers of an ordered `Map<k, v>` (`v = none`: `Set<k>`) and the name
of its record. -/
def ordPrefix (k : String) (v : Option String) : String :=
  match v with
  -- `_0` ends the key: `Map<A_B, C>` and `Map<A, B_C>` are two maps
  | some v => s!"clvMapO_{mangle k}_0{mangle v}_"
  | none => s!"clvSetO_{mangle k}_"
def ordRec (k : String) (v : Option String) : String := ordPrefix k v ++ "R"

/-- The helper prefix and entry size of a map or set type (Elab's `std$Map` / `std$Set`). -/
def info? : Clever.Core.Ty → Option (String × Nat)
  | .adt "std$Map" [k, v] =>
    if ordKey (tyText k) then some (ordPrefix (tyText k) (some (tyText v)), 0) else
    let ks := (keySizeOf? (toString k)).getD 0
    let vs := (sizeOf? (toString v)).getD 0
    if wide (tyText v) then some (widePrefix (toString k) (tyText v), ks + 8)
    else some (prefixOf (toString k) (some (toString v)), ks + vs)
  | .adt "std$Set" [k] =>
    if ordKey (tyText k) then some (ordPrefix (tyText k) none, 0) else
    some (prefixOf (toString k) none, (keySizeOf? (toString k)).getD 0)
  | _ => none

/-- Is `k` a byte-string key type (`Bytes`, `String`)? -/
def byteKey (k : String) : Bool := k == "Bytes" || k == "String"

/-- Keys per node (at most, between operations) and the least a non-root node keeps. -/
def cap : Nat := 32
def half : Nat := cap / 2

/-- Insertion function body parameterized by its name, return type, found-key action and
inserted-key return expression (used for `ins` on all maps/sets, and `insNew` on `Map<K, U64>`
so wide maps insert or find an existing value index in one descent). -/
def insFun (fnName retTy foundBody insRet : String) : String := r#"
fun @P@"# ++ fnName ++ r#"(m: &mut Buf<U8>, k: @KT@@VPARAM@): "# ++ retTy ++ r#" {
  if (m.len == 0u64) {
    m.resize(48u64 + @NB@, 0u8)
    m.storeLe64(8u64, 48u64)
    m.storeLe64(40u64, 48u64)
    @P@pad(m, 48u64, 0u64)
  }
  @KPINIT@
  var path: Array<U64, 24> = [0; 24]
  var idx: Array<U64, 24> = [0; 24]
  var nd = m.loadLe64(8u64)
  val h = m.loadLe64(16u64)
  var d = 0u64
  while (d < h) decreases (h - d) {
    val j = @P@ub(m, nd, k@KPARG@)
    path[d] = nd
    idx[d] = j
    nd = @P@child(m, nd, j)
    d = d + 1u64
  }
  val i = @P@lb(m, nd, k@KPARG@)
  val n = m.loadLe64(nd)
  if (i < n && !@P@gtAt(m, nd, i, k@KPARG@)) {
    "# ++ foundBody ++ r#"
  }
  @P@kmv(m, nd, i + 1u64, nd, i, n - i)
  @P@mv(m, @P@va(nd, i + 1u64), @P@va(nd, i), (n - i) * @VS@)
  @P@kput(m, nd, i, k@KPARG@)
  @VPUT@
  m.storeLe64(nd, n + 1u64)
  m.storeLe64(0u64, m.loadLe64(0u64) + 1u64)
  if (n < @CAP@) { return "# ++ insRet ++ r#" }
  // the leaf overflowed: its upper part moves to a new leaf to its right
  val r = @P@alloc(m)
  @P@kmv(m, r, 0u64, nd, @HALF@, @CAP@ + 1u64 - @HALF@)
  @P@mv(m, @P@va(r, 0u64), @P@va(nd, @HALF@), (@CAP@ + 1u64 - @HALF@) * @VS@)
  m.storeLe64(r, @CAP@ + 1u64 - @HALF@)
  m.storeLe64(nd, @HALF@)
  @P@pad(m, nd, @HALF@)
  m.storeLe64(r + 8u64, m.loadLe64(nd + 8u64))
  m.storeLe64(nd + 8u64, r)
  // its first key, shared, separates the two in the parent
  var sk = @P@kraw(m, r, 0u64)
  @P@kref(m, sk)
  var right = r
  var dd = h
  while (dd > 0u64) decreases (dd) {
    dd = dd - 1u64
    val p = path[dd]
    val j = idx[dd]
    val pn = m.loadLe64(p)
    @P@kmv(m, p, j + 1u64, p, j, pn - j)
    @P@mv(m, @P@ca(p, j + 2u64), @P@ca(p, j + 1u64), (pn - j) * 8u64)
    @P@kset(m, p, j, sk)
    m.storeLe64(@P@ca(p, j + 1u64), right)
    m.storeLe64(p, pn + 1u64)
    if (pn < @CAP@) { return "# ++ insRet ++ r#" }
    // the internal node overflowed: the key in the middle moves up
    val q = @P@alloc(m)
    @P@kmv(m, q, 0u64, p, @HALF@ + 1u64, @CAP@ - @HALF@)
    @P@mv(m, @P@ca(q, 0u64), @P@ca(p, @HALF@ + 1u64), (@CAP@ - @HALF@ + 1u64) * 8u64)
    m.storeLe64(q, @CAP@ - @HALF@)
    m.storeLe64(p, @HALF@)
    sk = @P@kraw(m, p, @HALF@)
    @P@pad(m, p, @HALF@)
    right = q
  }
  // the root split: a new root above the old one
  val top = @P@alloc(m)
  m.storeLe64(top, 1u64)
  @P@kset(m, top, 0u64, sk)
  m.storeLe64(@P@ca(top, 0u64), m.loadLe64(8u64))
  m.storeLe64(@P@ca(top, 1u64), right)
  m.storeLe64(8u64, top)
  m.storeLe64(16u64, h + 1u64)
  "# ++ insRet ++ r#"
}
"#

/-- The tree, independent of the key type: `@KT@` is the type of a search key (`U64`, the raw
key bits, for scalar keys; `&Bytes` for byte-string keys), `@RK@` is the raw slot value type
(`U64` for scalar keys; `@P@K` holding `(prefix, meta)` for byte-string keys), and the
key-specific helpers `lb`, `ub`, `gtAt`, `kmv`, `kraw`, `kset`, `kput`, `kref`, `kunref` come
from `scalarKeys` / `bytesKeys`. -/
def tree : String := r#"
fun @P@len(m: &Bytes): U64 = if (m.len == 0u64) { 0u64 } else { m.loadLe64(0u64) }

fun @P@va(nd: U64, i: U64): U64 = nd + @KEND@ + i * @VS@
fun @P@ca(nd: U64, i: U64): U64 = nd + @KEND@ + i * 8u64
fun @P@child(m: &Bytes, nd: U64, i: U64): U64 = m.loadLe64(nd + @KEND@ + i * 8u64)

// move `n` bytes from `src` to `dst` (the ranges may overlap). The precondition is checked
// once at each call (or discharged there), so the copy loops carry no bounds checks
// (SPEC-v2 §1).
fun @P@mv(s: &mut Bytes, dst: U64, src: U64, n: U64)
  requires dst <= s.len && n <= s.len - dst && src <= s.len && n <= s.len - src
{
  if (n == 0u64 || dst == src) { return }
  val w = n / 8u64
  if (dst < src) {
    for (i in 0u64 until w) { s.storeLe64(dst + 8u64 * i, s.loadLe64(src + 8u64 * i)) }
    for (j in 8u64 * w until n) { s[dst + j] = s[src + j] }
  } else {
    for (r in 0u64 until n - 8u64 * w) {
      val j = n - 1u64 - r
      s[dst + j] = s[src + j]
    }
    for (r in 0u64 until w) {
      val o = 8u64 * (w - 1u64 - r)
      s.storeLe64(dst + o, s.loadLe64(src + o))
    }
  }
}

// the leaf that holds `k` if any leaf does (the map is not empty)
fun @P@leaf(m: &Bytes, k: @KT@@KPPARAM@): U64 {
  var nd = m.loadLe64(8u64)
  var d = m.loadLe64(16u64)
  while (d > 0u64) decreases (d) {
    nd = @P@child(m, nd, @P@ub(m, nd, k@KPARG@))
    d = d - 1u64
  }
  nd
}

// the cursor of slot `i` of leaf `nd`, or of the next leaf's first slot when `i` is past
// the end (a leaf other than the root is never empty)
fun @P@norm(m: &Bytes, nd: U64, i: U64): U64 {
  if (i < m.loadLe64(nd)) { return (nd << 6) | i }
  m.loadLe64(nd + 8u64) << 6
}

// cursors: the first entry, the first entry whose key is not below `k`, the next entry
fun @P@cur0(m: &Bytes): U64 = if (m.len == 0u64) { 0u64 } else { m.loadLe64(40u64) << 6 }

fun @P@seekK(m: &Bytes, k: @KT@): U64 {
  if (m.len == 0u64) { return 0u64 }
  @KPINIT@
  val nd = @P@leaf(m, k@KPARG@)
  @P@norm(m, nd, @P@lb(m, nd, k@KPARG@))
}

fun @P@next(m: &Bytes, c: U64): U64 = @P@norm(m, c >> 6, (c & 63u64) + 1u64)

// the cursor of `k`, 0 if absent
fun @P@at(m: &Bytes, k: @KT@): U64 {
  if (m.len == 0u64) { return 0u64 }
  @KPINIT@
  val nd = @P@leaf(m, k@KPARG@)
  val i = @P@lb(m, nd, k@KPARG@)
  if (i < m.loadLe64(nd) && !@P@gtAt(m, nd, i, k@KPARG@)) { (nd << 6) | i } else { 0u64 }
}

// the cursor of the greatest key (the map is not empty)
fun @P@lastCur(m: &Bytes): U64 {
  var nd = m.loadLe64(8u64)
  var d = m.loadLe64(16u64)
  while (d > 0u64) decreases (d) {
    nd = @P@child(m, nd, m.loadLe64(nd))
    d = d - 1u64
  }
  (nd << 6) | (m.loadLe64(nd) - 1u64)
}

// a node: from the free list, else appended
fun @P@alloc(m: &mut Buf<U8>): U64 {
  val f = m.loadLe64(24u64)
  if (f != 0u64) {
    m.storeLe64(24u64, m.loadLe64(f + 8u64))
    m.storeLe64(32u64, m.loadLe64(32u64) - @NB@)
    m.storeLe64(f, 0u64)
    m.storeLe64(f + 8u64, 0u64)
    @P@pad(m, f, 0u64)
    return f
  }
  val o = m.len
  m.resize(o + @NB@, 0u8)
  @P@pad(m, o, 0u64)
  o
}

fun @P@free(m: &mut Bytes, nd: U64) {
  m.storeLe64(nd + 8u64, m.loadLe64(24u64))
  m.storeLe64(24u64, nd)
  m.storeLe64(32u64, m.loadLe64(32u64) + @NB@)
}
"# ++ insFun "ins" "Bool" "@VPUT@\n    return false" "true" ++ r#"
// remove separator `s` and child `s + 1` of internal node `p`
fun @P@drop(m: &mut Bytes, p: U64, s: U64) {
  val pn = m.loadLe64(p)
  @P@kmv(m, p, s, p, s + 1u64, pn - s - 1u64)
  @P@mv(m, @P@ca(p, s + 1u64), @P@ca(p, s + 2u64), (pn - s - 1u64) * 8u64)
  m.storeLe64(p, pn - 1u64)
  @P@pad1(m, p, pn - 1u64)
}

// leaf `cur`, child `c` of `p`, has fewer than HALF keys: borrow or merge
fun @P@fixLeaf(m: &mut Buf<U8>, p: U64, c: U64, cur: U64) {
  val pn = m.loadLe64(p)
  val cn = m.loadLe64(cur)
  if (c > 0u64 && m.loadLe64(@P@child(m, p, c - 1u64)) > @HALF@) {
    val l = @P@child(m, p, c - 1u64)
    val ln = m.loadLe64(l)
    @P@kmv(m, cur, 1u64, cur, 0u64, cn)
    @P@mv(m, @P@va(cur, 1u64), @P@va(cur, 0u64), cn * @VS@)
    @P@kmv(m, cur, 0u64, l, ln - 1u64, 1u64)
    @P@mv(m, @P@va(cur, 0u64), @P@va(l, ln - 1u64), @VS@)
    m.storeLe64(l, ln - 1u64)
    @P@pad1(m, l, ln - 1u64)
    m.storeLe64(cur, cn + 1u64)
    @P@kunref(m, @P@kraw(m, p, c - 1u64))
    val nk = @P@kraw(m, cur, 0u64)
    @P@kref(m, nk)
    @P@kset(m, p, c - 1u64, nk)
  } else if (c < pn && m.loadLe64(@P@child(m, p, c + 1u64)) > @HALF@) {
    val r = @P@child(m, p, c + 1u64)
    val rn = m.loadLe64(r)
    @P@kmv(m, cur, cn, r, 0u64, 1u64)
    @P@mv(m, @P@va(cur, cn), @P@va(r, 0u64), @VS@)
    @P@kmv(m, r, 0u64, r, 1u64, rn - 1u64)
    @P@mv(m, @P@va(r, 0u64), @P@va(r, 1u64), (rn - 1u64) * @VS@)
    m.storeLe64(r, rn - 1u64)
    @P@pad1(m, r, rn - 1u64)
    m.storeLe64(cur, cn + 1u64)
    @P@kunref(m, @P@kraw(m, p, c))
    val nk = @P@kraw(m, r, 0u64)
    @P@kref(m, nk)
    @P@kset(m, p, c, nk)
  } else if (c > 0u64) {
    // merge into the left sibling
    val l = @P@child(m, p, c - 1u64)
    val ln = m.loadLe64(l)
    @P@kmv(m, l, ln, cur, 0u64, cn)
    @P@mv(m, @P@va(l, ln), @P@va(cur, 0u64), cn * @VS@)
    m.storeLe64(l, ln + cn)
    m.storeLe64(l + 8u64, m.loadLe64(cur + 8u64))
    @P@free(m, cur)
    @P@kunref(m, @P@kraw(m, p, c - 1u64))
    @P@drop(m, p, c - 1u64)
  } else {
    // merge the right sibling into this one
    val r = @P@child(m, p, c + 1u64)
    val rn = m.loadLe64(r)
    @P@kmv(m, cur, cn, r, 0u64, rn)
    @P@mv(m, @P@va(cur, cn), @P@va(r, 0u64), rn * @VS@)
    m.storeLe64(cur, cn + rn)
    m.storeLe64(cur + 8u64, m.loadLe64(r + 8u64))
    @P@free(m, r)
    @P@kunref(m, @P@kraw(m, p, c))
    @P@drop(m, p, c)
  }
}

// internal node `cur`, child `c` of `p`, has fewer than HALF keys: rotate or merge
// through the separator in `p` (keys move, no blob changes its count)
fun @P@fixNode(m: &mut Buf<U8>, p: U64, c: U64, cur: U64) {
  val pn = m.loadLe64(p)
  val cn = m.loadLe64(cur)
  if (c > 0u64 && m.loadLe64(@P@child(m, p, c - 1u64)) > @HALF@) {
    val l = @P@child(m, p, c - 1u64)
    val ln = m.loadLe64(l)
    @P@kmv(m, cur, 1u64, cur, 0u64, cn)
    @P@mv(m, @P@ca(cur, 1u64), @P@ca(cur, 0u64), (cn + 1u64) * 8u64)
    @P@kmv(m, cur, 0u64, p, c - 1u64, 1u64)
    m.storeLe64(@P@ca(cur, 0u64), @P@child(m, l, ln))
    @P@kmv(m, p, c - 1u64, l, ln - 1u64, 1u64)
    m.storeLe64(l, ln - 1u64)
    @P@pad1(m, l, ln - 1u64)
    m.storeLe64(cur, cn + 1u64)
  } else if (c < pn && m.loadLe64(@P@child(m, p, c + 1u64)) > @HALF@) {
    val r = @P@child(m, p, c + 1u64)
    val rn = m.loadLe64(r)
    @P@kmv(m, cur, cn, p, c, 1u64)
    m.storeLe64(@P@ca(cur, cn + 1u64), @P@child(m, r, 0u64))
    @P@kmv(m, p, c, r, 0u64, 1u64)
    @P@kmv(m, r, 0u64, r, 1u64, rn - 1u64)
    @P@mv(m, @P@ca(r, 0u64), @P@ca(r, 1u64), rn * 8u64)
    m.storeLe64(r, rn - 1u64)
    @P@pad1(m, r, rn - 1u64)
    m.storeLe64(cur, cn + 1u64)
  } else if (c > 0u64) {
    val l = @P@child(m, p, c - 1u64)
    val ln = m.loadLe64(l)
    @P@kmv(m, l, ln, p, c - 1u64, 1u64)
    @P@kmv(m, l, ln + 1u64, cur, 0u64, cn)
    @P@mv(m, @P@ca(l, ln + 1u64), @P@ca(cur, 0u64), (cn + 1u64) * 8u64)
    m.storeLe64(l, ln + 1u64 + cn)
    @P@free(m, cur)
    @P@drop(m, p, c - 1u64)
  } else {
    val r = @P@child(m, p, c + 1u64)
    val rn = m.loadLe64(r)
    @P@kmv(m, cur, cn, p, c, 1u64)
    @P@kmv(m, cur, cn + 1u64, r, 0u64, rn)
    @P@mv(m, @P@ca(cur, cn + 1u64), @P@ca(r, 0u64), (rn + 1u64) * 8u64)
    m.storeLe64(cur, cn + 1u64 + rn)
    @P@free(m, r)
    @P@drop(m, p, c)
  }
}

// rebuild the map in key order, without garbage: bulk loading, bottom-up. The `count`
// entries fill `L = ceil(count / CAP)` leaves evenly (each holds at least HALF when L > 1),
// linked in order; each internal level puts its `c` nodes under `ceil(c / (CAP + 1))` nodes
// evenly (each with at least HALF + 1 children when there is more than one), the separator
// before child `i` being the least key of child `i`'s subtree. O(count), no searching.
fun @P@compact(m: &mut Buf<U8>) {
  val cnt = @P@len(m)
  if (cnt == 0u64) { return }
  val leaves = (cnt + @CAP@ - 1u64) / @CAP@
  var total = leaves
  var lv = leaves
  while (lv > 1u64) decreases (lv) {
    lv = (lv + @CAP@) / (@CAP@ + 1u64)
    total = total + lv
  }
  var t = Bytes.zeros(48u64 + total * @NB@)
  t.storeLe64(0u64, cnt)
  t.storeLe64(40u64, 48u64)
  // the least key of each node of the level being built (raw key slot bits)
  var mins = Buf<@RK@>.withCapacity(leaves)
  var c = @P@cur0(m)
  val q = cnt / leaves
  val r = cnt % leaves
  for (j in 0u64 until leaves) {
    val nd = 48u64 + j * @NB@
    val e = if (j < r) { q + 1u64 } else { q }
    for (s in 0u64 until e) {
      @COPYENTRY@
      c = @P@next(m, c)
    }
    t.storeLe64(nd, e)
    @P@pad(t, nd, e)
    if (j + 1u64 < leaves) { t.storeLe64(nd + 8u64, nd + @NB@) }
    mins.push(@P@kraw(t, nd, 0u64))
  }
  var lo = 48u64
  var cn = leaves
  var at = 48u64 + leaves * @NB@
  var h = 0u64
  while (cn > 1u64) decreases (cn) {
    val pn = (cn + @CAP@) / (@CAP@ + 1u64)
    val pq = cn / pn
    val pr = cn % pn
    var up = Buf<@RK@>.withCapacity(pn)
    var ch = 0u64
    for (p in 0u64 until pn) {
      val nd = at + p * @NB@
      val e = if (p < pr) { pq + 1u64 } else { pq }
      for (s in 0u64 until e) {
        t.storeLe64(@P@ca(nd, s), lo + (ch + s) * @NB@)
        if (s > 0u64) {
          val sk = mins[ch + s]
          @P@kset(t, nd, s - 1u64, sk)
          @P@kref(t, sk)
        }
      }
      t.storeLe64(nd, e - 1u64)
      @P@pad(t, nd, e - 1u64)
      up.push(mins[ch])
      ch = ch + e
    }
    mins = up
    lo = at
    at = at + pn * @NB@
    cn = pn
    h = h + 1u64
  }
  t.storeLe64(8u64, lo)
  t.storeLe64(16u64, h)
  m.truncate(0u64)
  m.append(t)
}

// remove `k`: its value (`Set`: whether it was there), found by the one descent that
// removes it
fun @P@del(m: &mut Buf<U8>, k: @KT@): @DELT@ {
  if (m.len == 0u64) { return @DELNO@ }
  @KPINIT@
  var path: Array<U64, 24> = [0; 24]
  var idx: Array<U64, 24> = [0; 24]
  var nd = m.loadLe64(8u64)
  val h = m.loadLe64(16u64)
  var d = 0u64
  while (d < h) decreases (h - d) {
    val j = @P@ub(m, nd, k@KPARG@)
    path[d] = nd
    idx[d] = j
    nd = @P@child(m, nd, j)
    d = d + 1u64
  }
  val i = @P@lb(m, nd, k@KPARG@)
  val n = m.loadLe64(nd)
  if (!(i < n && !@P@gtAt(m, nd, i, k@KPARG@))) { return @DELNO@ }
  @DELREAD@
  val count = m.loadLe64(0u64)
  if (count == 1u64) {
    m.truncate(0u64)
    return @DELYES@
  }
  @P@kunref(m, @P@kraw(m, nd, i))
  @P@kmv(m, nd, i, nd, i + 1u64, n - i - 1u64)
  @P@mv(m, @P@va(nd, i), @P@va(nd, i + 1u64), (n - i - 1u64) * @VS@)
  m.storeLe64(nd, n - 1u64)
  @P@pad1(m, nd, n - 1u64)
  m.storeLe64(0u64, count - 1u64)
  // rebalance upwards while a node below the root is too small
  var cur = nd
  var lv = h
  if (lv > 0u64 && m.loadLe64(cur) < @HALF@) {
    lv = lv - 1u64
    @P@fixLeaf(m, path[lv], idx[lv], cur)
    cur = path[lv]
    while (lv > 0u64 && m.loadLe64(cur) < @HALF@) decreases (lv) {
      lv = lv - 1u64
      @P@fixNode(m, path[lv], idx[lv], cur)
      cur = path[lv]
    }
  }
  // an internal root left with one child: the child is the root
  val root = m.loadLe64(8u64)
  if (h > 0u64 && m.loadLe64(root) == 0u64) {
    m.storeLe64(8u64, @P@child(m, root, 0u64))
    m.storeLe64(16u64, h - 1u64)
    @P@free(m, root)
  }
  if (m.len >= 8192u64 && m.loadLe64(32u64) * 2u64 > m.len) { @P@compact(m) }
  @DELYES@
}
"#

/-- The in-node search of a scalar key `k` (raw bits) over the key slots of node `nd`, for
key slots of `ks` bytes: the number of the node's keys `x` with `x op k` (`op` is `<` for
`lb`, the first slot whose key is not below `k`; `<=` for `ub`, the child to descend into).

Every key slot of a node at or past its count `n` holds the *pad*, all ones (`@P@pad`), which
is at least every key, so the scan needs no test against `n`: it stops at the first slot
whose key fails `op`, a pad at the latest (a pad is never `< k`), or after the `CAP` slots.
A pad is `<= k` only when `k` is the greatest key, where every real key counts too, so `ub`
takes the minimum with `n`. The scan is a `for` loop with `break`, which clang unrolls; the
precondition (the whole node lies in the buffer) is checked once per call and lets every load
go unchecked (SPEC-v2 §1). A linear scan with predicted branches measured faster than a
branch-free binary search or a vectorized count on the same nodes (the comparisons do not
wait for each other, and the next node's address is speculated; SPEC-v3 §17.1.1). -/
def nodeSearch (name op : String) (ks : Nat) : String :=
  let ld (off : String) : String :=
    match ks with
    | 1 => "m[" ++ off ++ "].toU64()"
    | 8 => "m.loadLe64(" ++ off ++ ")"
    | n => "m.loadLe" ++ toString (n * 8) ++ "(" ++ off ++ ").toU64()"
  let result := if op == "<" then "  r\n"
    else "  val n = m.loadLe64(nd)\n  if (r > n) { n } else { r }\n"
  "fun @P@" ++ name ++ "(m: &Bytes, nd: U64, k: U64): U64\n" ++
  "  requires nd <= m.len && @NB@ <= m.len - nd\n{\n" ++
  "  var r = @CAP@\n  for (i in 0u64 until @CAP@) {\n" ++
  "    if (!(" ++ ld ("nd + 16u64 + " ++ toString ks ++ "u64 * i") ++ " " ++ op ++ " k)) {\n" ++
  "      r = i\n      break\n    }\n  }\n" ++ result ++ "}\n"

/-- `pad` for scalar key slots of `ks` bytes: slots `from..CAP` of node `nd` (all `CAP + 1`
key slots from `from` on) get the pad, all ones. -/
def padFun (ks : Nat) : String :=
  let st (off : String) : String :=
    match ks with
    | 1 => "m[" ++ off ++ "] = 255u8"
    | 2 => "m.storeLe16(" ++ off ++ ", 65535u16)"
    | 4 => "m.storeLe32(" ++ off ++ ", 4294967295u32)"
    | _ => "m.storeLe64(" ++ off ++ ", 18446744073709551615u64)"
  "\n// key slots `from..CAP` of node `nd` get the pad (all ones, at least every key)\n" ++
  "fun @P@pad(m: &mut Bytes, nd: U64, from: U64)\n" ++
  "  requires nd <= m.len && @NB@ <= m.len - nd\n{\n" ++
  "  for (i in from until @CAP@ + 1u64) { " ++ st ("nd + 16u64 + " ++ toString ks ++ "u64 * i") ++
  " }\n}\n" ++
  "\n// key slot `i` of node `nd` gets the pad (a node lost its last key)\n" ++
  "fun @P@pad1(m: &mut Bytes, nd: U64, i: U64)\n" ++
  "  requires nd <= m.len && @NB@ <= m.len - nd && i <= @CAP@\n{\n  " ++
  st ("nd + 16u64 + " ++ toString ks ++ "u64 * i") ++ "\n}\n"

/-- Key helpers for a scalar key type `k` (raw bits in a `U64`). -/
def scalarKeys (k : String) : String :=
  let ks := (keySizeOf? k).getD 8
  let raw := match ks with
    | 1 => "m[at].toU64()"
    | 8 => "m.loadLe64(at)"
    | n => s!"m.loadLe{n * 8}(at).toU64()"
  let put := match ks with
    | 1 => "m[at] = x.truncU8()"
    | 8 => "m.storeLe64(at, x)"
    | n => s!"m.storeLe{n * 8}(at, x.truncU{n * 8}())"
  -- a signed key's bits with the sign bit flipped (`keySizeOf?`)
  let sign := s!"{2 ^ (ks * 8 - 1)}u{ks * 8}"
  let dec := match k with
    | "Bool" => "x != 0u64"
    | "U64" => "x"
    | "I64" => s!"(x ^ {sign}).truncI64()"
    | "I8" | "I16" | "I32" => s!"(x.truncU{ks * 8}() ^ {sign}).trunc{k}()"
    | _ => s!"x.trunc{k}()"
  let enc := match k with
    | "Bool" => "if (k) { 1u64 } else { 0u64 }"
    | "U64" => "k"
    | "I64" => s!"k.truncU64() ^ {sign}"
    | "I8" | "I16" | "I32" => s!"(k.truncU{ks * 8}() ^ {sign}).toU64()"
    | _ => "k.toU64()"
  "\n// the first slot of leaf `nd` whose key is not below `k`\n" ++ nodeSearch "lb" "<" ks ++
  "\n// the child of internal node `nd` for `k`: the number of separators not above `k`\n" ++
  nodeSearch "ub" "<=" ks ++ padFun ks ++ r#"
fun @P@ka(nd: U64, i: U64): U64 = nd + 16u64 + i * @KS@
fun @P@kmv(m: &mut Bytes, dstNd: U64, dstI: U64, srcNd: U64, srcI: U64, cnt: U64) {
  @P@mv(m, @P@ka(dstNd, dstI), @P@ka(srcNd, srcI), cnt * @KS@)
}
fun @P@kraw(m: &Bytes, nd: U64, i: U64): U64 {
  val at = @P@ka(nd, i)
  "# ++ raw ++ r#"
}
fun @P@kset(m: &mut Bytes, nd: U64, i: U64, x: U64) {
  val at = @P@ka(nd, i)
  "# ++ put ++ r#"
}
fun @P@kput(m: &mut Buf<U8>, nd: U64, i: U64, x: U64) {
  val at = @P@ka(nd, i)
  "# ++ put ++ r#"
}
fun @P@kref(m: &mut Bytes, x: U64) { }
fun @P@kunref(m: &mut Bytes, x: U64) { }
fun @P@gtAt(m: &Bytes, nd: U64, i: U64, x: U64): Bool = @P@kraw(m, nd, i) > x
fun @P@dec(x: U64): @K@ = "# ++ dec ++ r#"
fun @P@enc(k: @K@): U64 = "# ++ enc ++ r#"
fun @P@key(m: &Bytes, c: U64): @K@ = @P@dec(@P@kraw(m, c >> 6, c & 63u64))
fun @P@first(m: &Bytes): @K@? = if (m.len == 0u64) { null } else { Some(@P@key(m, @P@cur0(m))) }
fun @P@last(m: &Bytes): @K@? = if (m.len == 0u64) { null } else { Some(@P@key(m, @P@lastCur(m))) }
fun @P@has(m: &Bytes, k: @K@): Bool = @P@at(m, @P@enc(k)) != 0u64
fun @P@seek(m: &Bytes, k: @K@): U64 = @P@seekK(m, @P@enc(k))
// the cursors of `lo` and `hi` (both of `lo` when `hi < lo`: an empty range)
fun @P@span(m: &Bytes, lo: @K@, hi: @K@): (U64, U64) {
  val a = @P@seekK(m, @P@enc(lo))
  if (@P@enc(hi) < @P@enc(lo)) { (a, a) } else { (a, @P@seekK(m, @P@enc(hi))) }
}
"#

/-- Key helpers for byte-string keys: split inline 8-byte big-endian prefix words at `nd + 16`
(padded with `U64_MAX`, searched by sentinel-padded linear scan like `U64` keys) and metadata
words at `nd + @MOFF@` (`0..8` = inline key length with no blob; `> 8` = offset of blob
`[rc: U32][len: U32][bytes]`). -/
def bytesKeys (k : String) : String :=
  let wrap (e : String) : String := if k == "String" then s!"String({e})" else e
  padFun 8 ++ r#"
data @P@K(val p: U64, val o: U64)

fun @P@pa(nd: U64, i: U64): U64 = nd + 16u64 + i * 8u64
fun @P@ma(nd: U64, i: U64): U64 = nd + @MOFF@ + i * 8u64

fun @P@kmv(m: &mut Bytes, dstNd: U64, dstI: U64, srcNd: U64, srcI: U64, cnt: U64) {
  @P@mv(m, @P@pa(dstNd, dstI), @P@pa(srcNd, srcI), cnt * 8u64)
  @P@mv(m, @P@ma(dstNd, dstI), @P@ma(srcNd, srcI), cnt * 8u64)
}

fun @P@kraw(m: &Bytes, nd: U64, i: U64): @P@K =
  @P@K(m.loadLe64(@P@pa(nd, i)), m.loadLe64(@P@ma(nd, i)))

fun @P@kset(m: &mut Bytes, nd: U64, i: U64, x: @P@K) {
  m.storeLe64(@P@pa(nd, i), x.p)
  m.storeLe64(@P@ma(nd, i), x.o)
}

// store `k` (with precomputed prefix `kp`) into slot `i` of `nd`: keys of at most 8 bytes sit
// completely inline (`meta = k.len`, no blob); longer keys append a blob `[rc=1][len][bytes]`
fun @P@kput(m: &mut Buf<U8>, nd: U64, i: U64, k: &Bytes, kp: U64) {
  m.storeLe64(@P@pa(nd, i), kp)
  val n = k.len
  if (n <= 8u64) {
    m.storeLe64(@P@ma(nd, i), n)
    return
  }
  val o = m.len
  m.resize(o + 8u64 + n, 0u8)
  m.storeLe32(o, 1u32)
  m.storeLe32(o + 4u64, n.truncU32())
  var j = 0u64
  while (j + 8u64 <= n) decreases (n - j) {
    m.storeLe64(o + 8u64 + j, k.loadLe64(j))
    j = j + 8u64
  }
  while (j < n) decreases (n - j) {
    m[o + 8u64 + j] = k[j]
    j = j + 1u64
  }
  m.storeLe64(@P@ma(nd, i), o)
}

// clone slot `ms` of `mnd` in `m` into slot `s` of `nd` in `t` (used by `compact`)
fun @P@kclone(t: &mut Buf<U8>, nd: U64, s: U64, m: &Bytes, mnd: U64, ms: U64) {
  val p = m.loadLe64(@P@pa(mnd, ms))
  val o = m.loadLe64(@P@ma(mnd, ms))
  t.storeLe64(@P@pa(nd, s), p)
  if (o <= 8u64) {
    t.storeLe64(@P@ma(nd, s), o)
    return
  }
  val n = m.loadLe32(o + 4u64).toU64()
  val to = t.len
  t.resize(to + 8u64 + n, 0u8)
  t.storeLe32(to, 1u32)
  t.storeLe32(to + 4u64, n.truncU32())
  var j = 0u64
  while (j + 8u64 <= n) decreases (n - j) {
    t.storeLe64(to + 8u64 + j, m.loadLe64(o + 8u64 + j))
    j = j + 8u64
  }
  while (j < n) decreases (n - j) {
    t[to + 8u64 + j] = m[o + 8u64 + j]
    j = j + 1u64
  }
  t.storeLe64(@P@ma(nd, s), to)
}

fun @P@kref(m: &mut Bytes, x: @P@K) {
  if (x.o > 8u64) { m.storeLe32(x.o, m.loadLe32(x.o) + 1u32) }
}

fun @P@kunref(m: &mut Bytes, x: @P@K) {
  if (x.o > 8u64) {
    val rc = m.loadLe32(x.o)
    m.storeLe32(x.o, rc - 1u32)
    if (rc == 1u32) { m.storeLe64(32u64, m.loadLe64(32u64) + 8u64 + m.loadLe32(x.o + 4u64).toU64()) }
  }
}

// the first 8 bytes of `k`, big-endian, zero-padded: keys' prefixes compare as integers
fun @P@pre(k: &Bytes): U64 {
  val n = k.len
  if (n >= 8u64) { return k.loadBe64(0u64) }
  var w = 0u64
  var j = 0u64
  if (n >= 4u64) {
    w = k.loadBe32(0u64).toU64() << 32u64
    j = 4u64
  }
  if (j + 2u64 <= n) {
    w = w | (k.loadBe16(j).toU64() << (48u64 - 8u64 * j))
    j = j + 2u64
  }
  if (j < n) {
    w = w | (k[j].toU64() << (56u64 - 8u64 * j))
  }
  w
}

// compare slot `i` of `nd` against `k` when their 8-byte prefixes are equal: -1, 0 or 1.
// Short keys (len <= 8) resolve completely inline by comparing lengths (`MapTree.pad_eq_short`);
// longer keys compare their blobs from byte 8 onwards (`MapTree.pad_eq_long_drop`).
fun @P@cmpEqPre(m: &Bytes, nd: U64, i: U64, k: &Bytes): I32
  requires nd <= m.len && @NB@ <= m.len - nd && i < @CAP@
{
  val o = m.loadLe64(nd + @MOFF@ + 8u64 * i)
  val kl = k.len
  if (o <= 8u64) {
    return if (o < kl) { -1i32 } else { if (o > kl) { 1i32 } else { 0i32 } }
  }
  if (kl <= 8u64) { return 1i32 }
  val n = m.loadLe32(o + 4u64).toU64()
  val l = if (n < kl) { n } else { kl }
  var j = 8u64
  while (j + 8u64 <= l) decreases (l - j) {
    val a = m.loadBe64(o + 8u64 + j)
    val b = k.loadBe64(j)
    if (a != b) { return if (a < b) { -1i32 } else { 1i32 } }
    j = j + 8u64
  }
  while (j < l) decreases (l - j) {
    val a = m[o + 8u64 + j]
    val b = k[j]
    if (a != b) { return if (a < b) { -1i32 } else { 1i32 } }
    j = j + 1u64
  }
  if (n < kl) { -1i32 } else { if (n > kl) { 1i32 } else { 0i32 } }
}

fun @P@gtAt(m: &Bytes, nd: U64, i: U64, k: &Bytes, kp: U64): Bool
  requires nd <= m.len && @NB@ <= m.len - nd && i < @CAP@
{
  val p = m.loadLe64(nd + 16u64 + 8u64 * i)
  if (p != kp) { return p > kp }
  @P@cmpEqPre(m, nd, i, k) > 0i32
}

// the first slot of leaf `nd` whose key is not below `k`: sentinel-padded linear scan over
// inline prefix words (`MapTree.scan_prefix_lt`), tie-breaking only on an 8-byte prefix match
fun @P@lb(m: &Bytes, nd: U64, k: &Bytes, kp: U64): U64
  requires nd <= m.len && @NB@ <= m.len - nd
{
  var r = @CAP@
  for (i in 0u64 until @CAP@) {
    if (!(m.loadLe64(nd + 16u64 + 8u64 * i) < kp)) {
      r = i
      break
    }
  }
  if (r < @CAP@ && m.loadLe64(nd + 16u64 + 8u64 * r) == kp) {
    val n = m.loadLe64(nd)
    val lim = if (n < @CAP@) { n } else { @CAP@ }
    while (r < lim && m.loadLe64(nd + 16u64 + 8u64 * r) == kp && @P@cmpEqPre(m, nd, r, k) < 0i32) decreases (lim - r) {
      r = r + 1u64
    }
  }
  r
}

// the child of internal node `nd` for `k`: the number of separators not above `k`
fun @P@ub(m: &Bytes, nd: U64, k: &Bytes, kp: U64): U64
  requires nd <= m.len && @NB@ <= m.len - nd
{
  var r = @CAP@
  for (i in 0u64 until @CAP@) {
    if (!(m.loadLe64(nd + 16u64 + 8u64 * i) < kp)) {
      r = i
      break
    }
  }
  if (r < @CAP@ && m.loadLe64(nd + 16u64 + 8u64 * r) == kp) {
    val n = m.loadLe64(nd)
    val lim = if (n < @CAP@) { n } else { @CAP@ }
    while (r < lim && m.loadLe64(nd + 16u64 + 8u64 * r) == kp && @P@cmpEqPre(m, nd, r, k) <= 0i32) decreases (lim - r) {
      r = r + 1u64
    }
  }
  r
}

// a copy of the key in slot `i` of `nd`
fun @P@kcopy(m: &Bytes, nd: U64, i: U64): Bytes {
  val o = m.loadLe64(@P@ma(nd, i))
  if (o <= 8u64) {
    val p = m.loadLe64(@P@pa(nd, i))
    var b = Bytes.withCapacity(o)
    for (j in 0u64 until o) { b.push(((p >> (56u64 - 8u64 * j)) & 255u64).truncU8()) }
    return b
  }
  val n = m.loadLe32(o + 4u64).toU64()
  var b = Bytes.withCapacity(n)
  for (j in 0u64 until n) { b.push(m[o + 8u64 + j]) }
  b
}

fun @P@key(m: &Bytes, c: U64): @K@ = "# ++ wrap "@P@kcopy(m, c >> 6, c & 63u64)" ++ r#"
fun @P@first(m: &Bytes): @K@? = if (m.len == 0u64) { null } else { Some(@P@key(m, @P@cur0(m))) }
fun @P@last(m: &Bytes): @K@? = if (m.len == 0u64) { null } else { Some(@P@key(m, @P@lastCur(m))) }
fun @P@has(m: &Bytes, k: &Bytes): Bool = @P@at(m, k) != 0u64
fun @P@seek(m: &Bytes, k: &Bytes): U64 = @P@seekK(m, k)
// the cursors of `lo` and `hi` (both of `lo` when `hi < lo`: an empty range)
fun @P@span(m: &Bytes, lo: &Bytes, hi: &Bytes): (U64, U64) {
  val a = @P@seekK(m, lo)
  if (hi < lo) { (a, a) } else { (a, @P@seekK(m, hi)) }
}
"#

/-- The public operations Elab calls, given the key parameter type `kp` and the expression
`ke` that turns it into a search key. -/
def ops (kp ke : String) (v : Option String) : String :=
  match v with
  | none => r#"
// add `k`; false if it was there
fun @P@add(m: &mut Buf<U8>, k: "# ++ kp ++ r#"): Bool = @P@ins(m, "# ++ ke ++ r#")

// remove `k`; false if it was not there
fun @P@remove(m: &mut Buf<U8>, k: "# ++ kp ++ r#"): Bool = @P@del(m, "# ++ ke ++ r#")
"#
  | some vt =>
    let wideHelpers := if vt == "U64" then
      insFun "insNew" "U64" "return @P@vget(m, @P@va(nd, i))" "18446744073709551615u64" ++ r#"
// scalar lookup with sentinel default (avoids Option sret for wide maps)
fun @P@getOr(m: &Bytes, k: "# ++ kp ++ r#", dflt: U64): U64 {
  val c = @P@at(m, "# ++ ke ++ r#")
  if (c == 0u64) { dflt } else { @P@vget(m, @P@va(c >> 6, c & 63u64)) }
}

// single-descent insert-if-absent for wide maps: returns existing value if present, else U64_MAX
fun @P@putNew(m: &mut Buf<U8>, k: "# ++ kp ++ r#", v: U64): U64 = @P@insNew(m, "# ++ ke ++ r#", v)
"#
      else ""
    r#"
fun @P@vget(m: &Bytes, at: U64): "# ++ vt ++ " = " ++ load vt "m" "at" ++ r#"
fun @P@vput(m: &mut Bytes, at: U64, v: "# ++ vt ++ ") { " ++ store vt "m" "at" "v" ++ r#" }

fun @P@value(m: &Bytes, c: U64): "# ++ vt ++ r#" = @P@vget(m, @P@va(c >> 6, c & 63u64))

fun @P@get(m: &Bytes, k: "# ++ kp ++ r#"): "# ++ vt ++ r#"? {
  val c = @P@at(m, "# ++ ke ++ r#")
  if (c == 0u64) { null } else { Some(@P@vget(m, @P@va(c >> 6, c & 63u64))) }
}

// insert or replace
fun @P@set(m: &mut Buf<U8>, k: "# ++ kp ++ ", v: " ++ vt ++ r#") {
  if (@P@ins(m, "# ++ ke ++ r#", v)) { }
}

// remove `k`: its value (one descent)
fun @P@remove(m: &mut Buf<U8>, k: "# ++ kp ++ r#"): "# ++ vt ++ r#"? = @P@del(m, "# ++ ke ++ r#")

// SPEC-v3 §2.8: lend the value at `k` to `f` as `&mut`, if present; whether it was
// (a byte-string `k` is a `&Buf<U8>`: a template's arguments are matched without the view
// conversion)
fun @P@update(m: &mut Buf<U8>, k: "# ++ (if kp == "&Bytes" then "&Buf<U8>" else kp) ++ ", f: (&mut " ++ vt ++ r#") -> Unit): Bool {
  val c = @P@at(m, "# ++ ke ++ r#")
  if (c == 0u64) { return false }
  val o = @P@va(c >> 6, c & 63u64)
  var v = @P@vget(m, o)
  f(v)
  @P@vput(m, o, v)
  true
}
"# ++ wideHelpers

/-- The Clever source of the helpers of `Map<k, v>` (`v = none`: `Set<k>`). -/
def source (k : String) (v : Option String) : String :=
  let bytes := byteKey k
  let ks := if bytes then 8 else (keySizeOf? k).getD 8
  let vs := (v.bind sizeOf?).getD 0
  let moff := 16 + (cap + 1) * 8
  let kend := if bytes then moff + (cap + 1) * 8 else 16 + (cap + 1) * ks
  let nb := kend + max ((cap + 1) * vs) ((cap + 2) * 8)
  let (kp, ke, kt) := if bytes then ("&Bytes", "k", "&Bytes") else (k, "@P@enc(k)", "U64")
  let rk := if bytes then "@P@K" else "U64"
  let (kpparam, kparg, kpinit) :=
    if bytes then (", kp: U64", ", kp", "val kp = @P@pre(k)") else ("", "", "")
  let vparam := if v.isSome then s!", v: {v.getD ""}" else ""
  let vput := if v.isSome then "@P@vput(m, @P@va(nd, i), v)" else ""
  -- `compact`: entry `c` of `m` into slot `s` of leaf `nd` of `t`
  let copyEntry :=
    let key := if bytes then
        "@P@kclone(t, nd, s, m, c >> 6, c & 63u64)"
      else "@P@kset(t, nd, s, @P@kraw(m, c >> 6, c & 63u64))"
    let vcopy := if v.isSome then
        "\n      @P@vput(t, @P@va(nd, s), @P@vget(m, @P@va(c >> 6, c & 63u64)))" else ""
    key ++ vcopy
  -- `del`'s result: the removed value (a map) or whether there was one (a set)
  let (delT, delNo, delYes, delRead) := match v with
    | some vt => (vt ++ "?", "null", "Some(old)", "val old = @P@vget(m, @P@va(nd, i))")
    | none => ("Bool", "false", "true", "")
  let keys := if bytes then bytesKeys k else scalarKeys k
  let n (x : Nat) : String := s!"{x}u64"
  let text := tree ++ keys ++ ops kp ke v
  let subst : List (String × String) := [("@COPYENTRY@", copyEntry), ("@DELT@", delT),
    ("@DELNO@", delNo), ("@DELYES@", delYes), ("@DELREAD@", delRead), ("@VPARAM@", vparam),
    ("@VPUT@", vput), ("@KPPARAM@", kpparam), ("@KPARG@", kparg), ("@KPINIT@", kpinit),
    ("@RK@", rk), ("@KT@", kt), ("@MOFF@", n moff), ("@KEND@", n kend), ("@KS@", n ks),
    ("@VS@", n vs), ("@NB@", n nb), ("@CAP@", n cap), ("@HALF@", n half), ("@K@", k),
    ("@P@", prefixOf k v)]
  subst.foldl (fun s (a, b) => s.replace a b) text

/-- The Clever source of the helpers of a wide `Map<k, v>` (`v` as written). -/
def wideSource (k v : String) : String :=
  let bytes := byteKey k
  let kp := if bytes then "&Bytes" else k
  let ku := if bytes then "&Buf<U8>" else k
  let T := prefixOf k (some "U64")
  let P := widePrefix k v
  let R := wideRec k v
  let subst : List (String × String) :=
    [("@T@", T), ("@P@", P), ("@R@", R), ("@V@", v), ("@KP@", kp), ("@KU@", ku), ("@K@", k)]
  subst.foldl (fun s (a, b) => s.replace a b) r#"
data @R@(val t: Bytes, val v: Buf<@V@?>, val f: Buf<U64>)

fun @P@len(m: &@R@): U64 = @T@len(m.t)
fun @P@has(m: &@R@, k: @KP@): Bool = @T@has(m.t, k)
fun @P@first(m: &@R@): @K@? = @T@first(m.t)
fun @P@last(m: &@R@): @K@? = @T@last(m.t)
fun @P@cur0(m: &@R@): U64 = @T@cur0(m.t)
fun @P@next(m: &@R@, c: U64): U64 = @T@next(m.t, c)
fun @P@key(m: &@R@, c: U64): @K@ = @T@key(m.t, c)
fun @P@span(m: &@R@, lo: @KP@, hi: @KP@): (U64, U64) = @T@span(m.t, lo, hi)
fun @P@value(m: &@R@, c: U64): @V@ = m.v[@T@value(m.t, c)].share()!!

fun @P@get(m: &@R@, k: @KP@): @V@? {
  val i = @T@getOr(m.t, k, 18446744073709551615u64)
  if (i == 18446744073709551615u64) { null } else { m.v[i].share() }
}

// insert or replace in place (one tree descent; the old value is dropped)
fun @P@set(m: &mut @R@, k: @KP@, x: @V@) {
  if (m.f.len > 0u64) {
    val j = m.f[m.f.len - 1u64]
    val old = @T@putNew(m.t, k, j)
    if (old != 18446744073709551615u64) {
      m.v[old] = x
    } else {
      val popped = m.f.pop()
      m.v[j] = x
    }
  } else {
    val old = @T@putNew(m.t, k, m.v.len)
    if (old != 18446744073709551615u64) {
      m.v[old] = x
    } else {
      m.v.push(x)
    }
  }
}

// remove `k` in place (one tree descent): its value, moved out
fun @P@remove(m: &mut @R@, k: @KP@): @V@? {
  // one lookup: no value index is 2^64 - 1
  val i = @T@remove(m.t, k) ?: 18446744073709551615u64
  if (i == 18446744073709551615u64) { return null }
  val old = m.v[i].share()
  m.v[i] = null
  if (@T@len(m.t) == 0u64) {
    m.v.truncate(0u64)
    m.f.truncate(0u64)
  } else {
    m.f.push(i)
  }
  old
}

// SPEC-v3 §2.8: lend the value at `k` to `g` as `&mut` in place, if present; whether it was
fun @P@update(m: &mut @R@, k: @KU@, g: (&mut @V@) -> Unit): Bool {
  // one lookup: no value index is 2^64 - 1
  val i = @T@getOr(m.t, k, 18446744073709551615u64)
  if (i == 18446744073709551615u64) { return false }
  val s = m.v[i].share()
  m.v[i] = null
  var x = s!!
  g(x)
  m.v[i] = x
  true
}
"#

/-- The Clever source of the helpers of an ordered `Map<k, v>` (`v = none`: `Set<k>`): the
keys of a record or enum with an `Ord` impl, kept sorted in a `Buf<k>` (and the values at
the same indices in a `Buf<v>`), searched by binary search through `compare` (SPEC-v3 §2.2).
So the order is exactly the impl's, which is why these keys are not encoded into the
tree's bytes: a written `Ord` need not be lexicographic. Lookup is O(log n) comparisons;
insertion and removal move O(n) elements (by `swap` and `removeAt`, no reference counting).
Moves, drops, `share()` and copy-on-write are those of the record of buffers; a lookup
borrows its key, `set` and `add` take theirs. A cursor (for iteration) is an index plus 1,
0 at the end, as the tree's. -/
def ordSource (k : String) (v : Option String) : String :=
  let P := ordPrefix k v
  let R := ordRec k v
  let common := r#"
// the first index whose key is not below `x`
fun @P@lb(m: &@R@, x: &@K@): U64 {
  var lo = 0u64
  var hi = m.k.len
  while (lo < hi) decreases (hi - lo) {
    val mid = lo + (hi - lo) / 2u64
    if (orderingIs(m.k[mid].compare(x), 0u8)) { lo = mid + 1u64 } else { hi = mid }
  }
  lo
}

// the index of `x` plus 1, 0 if it is not there
fun @P@at(m: &@R@, x: &@K@): U64 {
  val i = @P@lb(m, x)
  if (i < m.k.len) {
    if (orderingIs(m.k[i].compare(x), 1u8)) { return i + 1u64 }
  }
  0u64
}

fun @P@len(m: &@R@): U64 = m.k.len
fun @P@has(m: &@R@, x: &@K@): Bool = @P@at(m, x) != 0u64
fun @P@first(m: &@R@): @K@? = if (m.k.len == 0u64) { null } else { Some(m.k[0u64].share()) }
fun @P@last(m: &@R@): @K@? = if (m.k.len == 0u64) { null } else { Some(m.k[m.k.len - 1u64].share()) }
fun @P@cur0(m: &@R@): U64 = if (m.k.len == 0u64) { 0u64 } else { 1u64 }
fun @P@next(m: &@R@, c: U64): U64 = if (c >= m.k.len) { 0u64 } else { c + 1u64 }
fun @P@key(m: &@R@, c: U64): @K@ = m.k[c - 1u64].share()

// the cursor of the first key not below `x`
// move element `i` of `b` to its end by swaps (moves: no reference count changes), so
// `pop()` takes it out
fun <T> @P@toEnd(b: &mut Buf<T>, i: U64) {
  var j = i
  while (j + 1u64 < b.len) decreases (b.len - j) {
    b.swap(j, j + 1u64)
    j = j + 1u64
  }
}

// move the last element of `b` down to index `i` by swaps
fun <T> @P@sink(b: &mut Buf<T>, i: U64) {
  var j = b.len - 1u64
  while (j > i) decreases (j) {
    b.swap(j - 1u64, j)
    j = j - 1u64
  }
}

fun @P@seekC(m: &@R@, x: &@K@): U64 {
  val i = @P@lb(m, x)
  if (i >= m.k.len) { 0u64 } else { i + 1u64 }
}

// the cursors of `lo` and `hi` (both of `lo` when `hi < lo`: an empty range)
fun @P@span(m: &@R@, lo: &@K@, hi: &@K@): (U64, U64) {
  val a = @P@seekC(m, lo)
  if (orderingIs(hi.compare(lo), 0u8)) { (a, a) } else { (a, @P@seekC(m, hi)) }
}
"#
  let body := match v with
    | some _ => r#"
data @R@(val k: Buf<@K@>, val v: Buf<@V@>)
"# ++ common ++ r#"
fun @P@value(m: &@R@, c: U64): @V@ = m.v[c - 1u64].share()

fun @P@get(m: &@R@, x: &@K@): @V@? {
  val c = @P@at(m, x)
  if (c == 0u64) { null } else { Some(m.v[c - 1u64].share()) }
}

// insert or replace (the old value is dropped)
fun @P@set(m: &mut @R@, x: @K@, y: @V@) {
  val i = @P@lb(m, x)
  if (i < m.k.len) {
    if (orderingIs(m.k[i].compare(x), 1u8)) {
      m.v[i] = y
      return
    }
  }
  m.k.push(x)
  m.v.push(y)
  @P@sink(m.k, i)
  @P@sink(m.v, i)
}

// remove `x`: its value, moved out
fun @P@remove(m: &mut @R@, x: &@K@): @V@? {
  val c = @P@at(m, x)
  if (c == 0u64) { return null }
  @P@toEnd(m.k, c - 1u64)
  @P@toEnd(m.v, c - 1u64)
  val gone = m.k.pop()
  m.v.pop()
}

// SPEC-v3 §2.8: lend the value at `x` to `f` as `&mut` in place, if present; whether it was
fun @P@update(m: &mut @R@, x: &@K@, f: (&mut @V@) -> Unit): Bool {
  val c = @P@at(m, x)
  if (c == 0u64) { return false }
  f(m.v[c - 1u64])
  true
}
"#
    | none => r#"
data @R@(val k: Buf<@K@>)
"# ++ common ++ r#"
// add `x`; false if it was there
fun @P@add(m: &mut @R@, x: @K@): Bool {
  val i = @P@lb(m, x)
  if (i < m.k.len) {
    if (orderingIs(m.k[i].compare(x), 1u8)) { return false }
  }
  m.k.push(x)
  @P@sink(m.k, i)
  true
}

// remove `x`; false if it was not there
fun @P@remove(m: &mut @R@, x: &@K@): Bool {
  val c = @P@at(m, x)
  if (c == 0u64) { return false }
  @P@toEnd(m.k, c - 1u64)
  val gone = m.k.pop()
  true
}
"#
  let subst : List (String × String) :=
    [("@P@", P), ("@R@", R), ("@V@", v.getD ""), ("@K@", k)]
  subst.foldl (fun s (a, b) => s.replace a b) body

/-- `txt` followed by an optional `?` at `j`. -/
def optAt (toks : Array Syntax.Token) (txt : String) (ns : List String) (j : Nat) :
    String × List String × Nat :=
  match (toks[j]?.map (·.tok) : Option Syntax.Tok) with
  | some .question => (txt ++ "?", ns, j + 1)
  | _ => (txt, ns, j)

mutual
/-- Parse a type written in `toks` from `i`: its text without spaces, the names it uses and
the index after it (`none` if it is not a type). -/
partial def typeAt (toks : Array Syntax.Token) (i : Nat) : Option (String × List String × Nat) :=
  match (toks[i]?.map (·.tok) : Option Syntax.Tok) with
  | some (.ident n) =>
    match (toks[i + 1]?.map (·.tok) : Option Syntax.Tok) with
    | some .lt =>
      match typeArgs toks (i + 2) (n ++ "<") [n] with
      | some (txt, ns, j) => some (optAt toks txt ns j)
      | none => none
    | _ => some (optAt toks n [n] (i + 1))
  | _ => none

/-- The arguments of a type from `j` (after its `<`) to its `>`. -/
partial def typeArgs (toks : Array Syntax.Token) (j : Nat) (acc : String) (ns : List String) :
    Option (String × List String × Nat) := do
  let (a, ns', j') ← match (toks[j]?.map (·.tok) : Option Syntax.Tok) with
    | some (.intLit v _ _) => some (toString v, [], j + 1)
    | _ => typeAt toks j
  match (toks[j']?.map (·.tok) : Option Syntax.Tok) with
  | some .comma => typeArgs toks (j' + 1) (acc ++ a ++ ",") (ns ++ ns')
  | some .gt => some (acc ++ a ++ ">", ns ++ ns', j' + 1)
  | _ => none
end

/-- Type names a wide map's value may use: the built-in ones (with the declared ones of the
program, `known`). -/
def builtinTypes : List String :=
  ["Bool", "U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128", "F32", "F64",
   "Bytes", "String", "Buf", "Map", "Set", "Array", "Option", "Result"]

/-- The map and set types a program names, from its tokens: `Map<K, V>` and `Set<K>` with
`K` a simple type name and `V` a type whose names are built in or in `known` (the types the
program declares; others, such as type parameters, are reported by Elab). A wide map also
needs the tree of `Map<K, U64>`. -/
def instancesOf (toks : Array Syntax.Token) (known : List String := [])
    (ordered : List String := []) : List (String × Option String) := Id.run do
  let mut out : List (String × Option String) := []
  -- most programs name neither: one pass, no copy of the tokens
  unless toks.any (fun tk => match tk.tok with | .ident "Map" | .ident "Set" => true | _ => false) do
    return out
  -- `Map<K, Buf<Buf<U64>>>` ends in `>>` and `>`: split the `>>`
  let toks := toks.foldl (fun a tk => match tk.tok with
    | .shr => (a.push { tk with tok := .gt }).push { tk with tok := .gt }
    | _ => a.push tk) (Array.mkEmpty toks.size)
  let t (i : Nat) : Syntax.Tok := (toks[i]?.map (·.tok)).getD .eof
  for i in [0:toks.size] do
    match t i, t (i + 1), t (i + 2), t (i + 3) with
    | .ident "Map", .lt, .ident k, .comma =>
      if (keySizeOf? k).isSome || byteKey k then
        match typeAt toks (i + 4) with
        | some (v0, ns, j) =>
          let v := if v0 == "Buf<U8>" then "Bytes" else v0
          if t j == .gt && ns.all (fun n => builtinTypes.contains n || known.contains n) &&
              !v.endsWith "?" then
            if wide v then
              if !out.contains (k, some "U64") then out := out ++ [(k, some "U64")]
              if !out.contains (k, some ("wide:" ++ v)) then out := out ++ [(k, some ("wide:" ++ v))]
            else if !out.contains (k, some v) then out := out ++ [(k, some v)]
        | none => pure ()
      else if ordered.contains k then
        -- an ordered map (SPEC-v3 §2.2): a key type of the program with an `Ord` impl
        match typeAt toks (i + 4) with
        | some (v0, ns, j) =>
          let v := if v0 == "Buf<U8>" then "Bytes" else v0
          if t j == .gt && ns.all (fun n => builtinTypes.contains n || known.contains n) &&
              !v.endsWith "?" && !out.contains (k, some ("ord:" ++ v)) then
            out := out ++ [(k, some ("ord:" ++ v))]
        | none => pure ()
    | .ident "Set", .lt, .ident k, .gt =>
      if ((keySizeOf? k).isSome || byteKey k) && !out.contains (k, none) then out := out ++ [(k, none)]
      else if ordered.contains k && !out.contains (k, some "ordset:") then
        out := out ++ [(k, some "ordset:")]
    | _, _, _, _ => pure ()
  out

end Clever.Core.MapGen
