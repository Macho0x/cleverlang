import Clever.Syntax.AST

/-!
# Clever.Core.Derive — `@derive(Eq, Ord)` (SPEC-v3 §3.6)

Owner: `poly`. Runs on the surface AST before `Traits.desugar`: each derived trait becomes an
ordinary `impl` written in Clever (what `clever expand --derive` would print), so the rest of
the compiler sees nothing new.

* `Eq` on a record: `this.f1 == other.f1 && ..` (`true` without fields); on an enum: the same
  variant, and its fields equal in order (a `when` on `this`, then on `other`).
* `Ord` on a record: the fields compared in declaration order, the first difference decides
  (lexicographic); on an enum: by variant, in declaration order, then by the fields.

A generic type derives a generic impl whose type parameters are bounded by the trait
(`impl<T: Eq> Eq for Box<T>`). `Ord` needs `Eq` (its supertrait) derived or written too.
Field types compare through their own `Eq`/`Ord` impls (built in for integers and `Bool`).
-/

namespace Clever.Core.Derive

open Clever (Pos)
open Clever.Syntax

def errAt {α} (p : Pos) (msg : String) : Except String α := throw (p.errorAt msg)

private def I (p : Pos) (n : String) : Expr := .ident p n
private def fld (p : Pos) (r f : String) : Expr := .field p (I p r) f
private def arg (p : Pos) (e : Expr) : Arg := .mk p none e
private def ordering (p : Pos) (v : String) : Expr := .field p (I p "Ordering") v

private def andAll (p : Pos) : List Expr → Expr
  | [] => .boolLit p true
  | e :: es => es.foldl (fun acc x => .binary p .and acc x) e

/-- `val c = this.f.compare(other.f); if (c != Ordering.Equal) { return c }` for each field,
then `Ordering.Equal`. -/
private def lexCompare (p : Pos) (thisV otherV : String) (fs : List String) (k0 : Nat) :
    List Stmt :=
  let steps := fs.zipIdx.flatMap fun (f, k) =>
    let c := s!"c${k0 + k}"
    [Stmt.valDecl p c none (.methodCall p (fld p thisV f) "compare" [arg p (fld p otherV f)]),
     .expr p (.ifE p (.binary p .ne (I p c) (ordering p "Equal"))
       (.block p [.ret p (some (I p c))]) none)]
  steps ++ [.expr p (ordering p "Equal")]

/-- The head type of the impl: `R`, or `Box<T>` with the type parameters. -/
private def headOf (p : Pos) (n : String) (tps : List (Pos × String)) : TypeExpr :=
  if tps.isEmpty then .named p n else .app p n (tps.map fun (q, t) => .named q t)

private def method (p : Pos) (name : String) (head : TypeExpr) (ret : TypeExpr) (body : FunBody) :
    FunDecl :=
  { pos := p, name,
    params := [{ pos := p, name := "this", mode := .ref, ty := .named p "This" },
               { pos := p, name := "other", mode := .ref, ty := head }],
    ret := some ret, body }

private def implOf (p : Pos) (tr : String) (n : String) (tps : List (Pos × String))
    (m : FunDecl) : Decl :=
  .impl { pos := p, trait := tr, head := headOf p n tps, methods := [m], tparams := tps,
          bounds := tps.map fun (_, t) => (t, [tr]) }

/-! ### `Show` (SPEC-v3 §3.6): the rendering of §0.8 F7, appended to `out`. -/

/-- Append the bytes of `text` to `out`: a literal bound to a fresh name, then `append`. -/
private def emitText (p : Pos) (k : Nat) (text : String) : List Stmt :=
  if text.isEmpty then [] else
  let n := s!"show$t{k}"
  [.valDecl p n none (.bytesLit p (text.toUTF8.toList.map (·.toNat))),
   .expr p (.methodCall p (I p "out") "append$" [arg p (I p n)])]

/-- The built-in scalar types: never a heap value. -/
private def scalarName (n : String) : Bool :=
  ["Bool", "Unit", "Char", "U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128",
   "F32", "F64", "FastF32"].contains n

/-- May a type written in a field be a heap value (`Bytes`, `String`, `Buf`, `Map`, `Set`, or a
record or enum of the program, which may hold them)? Encoding `T?` or `Result` of one reads it
through a second reference (`share()`, a copy for a non-heap record), since the field is
borrowed in place and cannot be moved out of `this`. The declaration's type parameters `tps`
are not: an instance at a heap type shares the field in Mono (SPEC-v3 §2.13), and `share()` on
a type parameter needs a bound. -/
private partial def heapField (tps : List String) : TypeExpr → Bool
  | .named _ n => !scalarName n && !tps.contains n
  | .app _ n as =>
    -- a generic record at an argument that names a type parameter (`Box<T>?`) is left to
    -- Mono too
    ["Buf", "Map", "Set"].contains n || !as.any (mentionsTp tps)
  | .array _ e _ | .optional _ e => heapField tps e
  | _ => false
where
  mentionsTp (tps : List String) : TypeExpr → Bool
    | .named _ n => tps.contains n
    | .app _ _ as => as.any (mentionsTp tps)
    | .array _ e _ | .optional _ e => mentionsTp tps e
    | .tuple _ ts => ts.any (mentionsTp tps)
    | _ => false

/-- The statements appending the rendering of the value `e` (a field read) of type `t`;
`k` keeps the names of the generated locals apart. -/
private partial def showValue (tps : List String) (p : Pos) (k : Nat) (e : Expr) (t : TypeExpr) :
    Except String (List Stmt) := do
  match t with
  | .named _ "Bytes" =>
    pure (emitText p (k * 10) "x\"" ++
      [.expr p (.call p "strFmtHex" [arg p (I p "out"), arg p e])] ++
      emitText p (k * 10 + 1) "\"")
  | .named _ "String" =>
    pure [.expr p (.call p "strFmtJson" [arg p (I p "out"), arg p (.field p e "utf8")])]
  | .array _ et _ =>
    let i := s!"show$i{k}"
    let body ← showValue tps p (k * 10 + 3) (.index p e (I p i)) et
    pure (emitText p (k * 10) "[" ++
      [Stmt.forRange p i (some (.named p "U64")) (.intLit p 0 (some .u64)) (.field p e "len")
        ([.expr p (.ifE p (.binary p .gt (I p i) (.intLit p 0 (some .u64)))
          (.block p (emitText p (k * 10 + 1) ", ")) none)] ++ body)] ++
      emitText p (k * 10 + 2) "]")
  | .optional _ inner =>
    let o := s!"show$o{k}"
    -- in the `then` branch of `o != null`, `o` is smart-cast to its payload (SPEC-v3 §1.2)
    let v := s!"show$v{k}"
    let some_ ← showValue tps p (k * 10 + 3) (I p v) inner
    let some_ := Stmt.valDecl p v none (I p o) :: some_
    let e := if heapField tps inner then .methodCall p e "share$" [] else e
    pure [.valDecl p o none e,
      .expr p (.ifE p (.binary p .ne (I p o) (.null p))
        (.block p (emitText p (k * 10 + 1) "Some(" ++ some_ ++ emitText p (k * 10 + 2) ")"))
        (some (.block p (emitText p (k * 10) "None"))))]
  | .named _ _ | .app .. =>
    -- integers, `Bool`, records, enums and type parameters: their own `Show` impl
    pure [.expr p (.call p "Show.show" [arg p e, arg p (I p "out")])]
  | t => errAt t.pos "not implemented yet: `@derive(Show)` of a field of this type"

/-- `R(a, b)` from the fields `fs` read through `recv`. -/
private def showFields (tps : List String) (p : Pos) (k0 : Nat) (pre : String) (recv : String)
    (fs : List FieldDecl) : Except String (List Stmt) := do
  if fs.isEmpty then return emitText p k0 pre
  let mut out := emitText p k0 (pre ++ "(")
  for (f, k) in fs.zipIdx do
    if k > 0 then out := out ++ emitText p (k0 + 100 * (k + 1)) ", "
    out := out ++ (← showValue tps p (k0 + 100 * (k + 1) + 1) (fld p recv f.name) f.ty)
  pure (out ++ emitText p (k0 + 1) ")")

private def showMethod (p : Pos) (body : List Stmt) : FunDecl :=
  { pos := p, name := "show",
    params := [{ pos := p, name := "this", mode := .ref, ty := .named p "This" },
               { pos := p, name := "out", mode := .refMut, ty := .app p "Buf" [.named p "U8"] }],
    ret := none, body := .block p (body ++ [.expr p (.unitLit p)]) }


/-! ### `Hash` (SPEC-v3 §17.11): each field into the hasher, in declaration order; an
enum its variant's index first (an 8-byte word), then the variant's fields. -/

private def hashFieldStmts (p : Pos) (recv : String) (fs : List FieldDecl) : List Stmt :=
  fs.map fun f => .expr p (.methodCall p (fld p recv f.name) "hash" [arg p (I p "h")])

private def hashMethod (p : Pos) (body : List Stmt) : FunDecl :=
  { pos := p, name := "hash", tparams := [(p, "H")], bounds := [("H", ["Hasher"])],
    params := [{ pos := p, name := "this", mode := .ref, ty := .named p "This" },
               { pos := p, name := "h", mode := .refMut, ty := .named p "H" }],
    ret := none, body := .block p (body ++ [.expr p (.unitLit p)]) }

private def hashWord (p : Pos) (k : Nat) : Stmt :=
  .expr p (.methodCall p (I p "h") "writeWord"
    [arg p (.intLit p k (some .u64)), arg p (.intLit p 8 (some .u64))])

/-! ### `Codec<F>` (SPEC-v3 §3.6): field by field, through each field type's `Codec<F>`.

`encode` appends each field's encoding in order; `decode` reads them in order from the
offset `o`, each failure an `Err` (the `?` of the field's decoder, or `Eof`/`Invalid` of a
tag). Arrays, `T?` and `Result` are written out here (they have no impl head): arrays
element by element, `T?` a tag byte 0/1 then the value (`Bool?` one byte 0/1/2, as
parity-scale-codec), `Result` a tag 0 (`Ok`) / 1 (`Err`) then the payload; enums a one-byte
tag, the variant's discriminant. Every other field type goes through its own impl (integers,
`Bool`, `Compact<T>`, records, enums, type parameters). -/

private def u8Lit (p : Pos) (n : Nat) : Expr := .intLit p n (some .u8)
private def pushByte (p : Pos) (e : Expr) : Stmt := .expr p (.methodCall p (I p "out") "push$" [arg p e])
private def errE (p : Pos) (v : String) : Expr :=
  .block p [.ret p (some (.call p "Err" [arg p (.field p (I p "DecodeError") v)]))]

/-- The length of an array type as a `U64` expression. -/
private def lenE (p : Pos) : ArrayLen → Expr
  | .lit n => .intLit p n (some .u64)
  | .name q n => .methodCall p (I q n) "toU64$" []

private def isBoolTy : TypeExpr → Bool
  | .named _ "Bool" => true
  | _ => false

/-- The statements appending the encoding of `e` (of type `t`) to `out`. -/
private partial def encValue (tps : List String) (tr : String) (p : Pos) (k : Nat) (e : Expr) (t : TypeExpr) :
    Except String (List Stmt) := do
  match t with
  | .array _ (.named _ "U8") _ =>
    if tr == "Codec<Scale>" then
      -- SCALE writes each byte as it is: the array appended at once
      pure [.expr p (.methodCall p (I p "out") "append$" [arg p e])]
    else
      let i := s!"cdc$i{k}"
      let body ← encValue tps tr p (k * 10 + 1) (.index p e (I p i)) (.named p "U8")
      pure [.forRange p i (some (.named p "U64")) (.intLit p 0 (some .u64)) (lenE p (match t with
        | .array _ _ l => l | _ => .lit 0)) body]
  | .array _ et len =>
    let i := s!"cdc$i{k}"
    let body ← encValue tps tr p (k * 10 + 1) (.index p e (I p i)) et
    pure [.forRange p i (some (.named p "U64")) (.intLit p 0 (some .u64)) (lenE p len) body]
  | .optional _ inner =>
    let o := s!"cdc$o{k}"
    let v := s!"cdc$v{k}"
    let some_ ← if isBoolTy inner then
        pure [pushByte p (.ifE p (I p v) (u8Lit p 1) (some (u8Lit p 2)))]
      else do pure (pushByte p (u8Lit p 1) :: (← encValue tps tr p (k * 10 + 1) (I p v) inner))
    let e := if heapField tps inner then .methodCall p e "share$" [] else e
    pure [.valDecl p o none e,
      .expr p (.ifE p (.binary p .ne (I p o) (.null p))
        (.block p (Stmt.valDecl p v none (I p o) :: some_))
        (some (.block p [pushByte p (u8Lit p 0)])))]
  | .app _ "Result" [a, b] =>
    let r := s!"cdc$r{k}"
    let ok ← encValue tps tr p (k * 10 + 1) (.field p (I p r) "value") a
    let er ← encValue tps tr p (k * 10 + 2) (.field p (I p r) "error") b
    let e := if heapField tps a || heapField tps b then .methodCall p e "share$" [] else e
    pure [.valDecl p r none e,
      .expr p (.whenS p (I p r)
        [.mk p [.isV p "Ok"] (.block p (pushByte p (u8Lit p 0) :: ok ++ [.expr p (.unitLit p)])),
         .mk p [.isV p "Err"] (.block p (pushByte p (u8Lit p 1) :: er ++ [.expr p (.unitLit p)]))] none)]
  | .named _ "String" =>
    -- its UTF-8 bytes, as `Bytes` (`String` has no impl of its own)
    let u := s!"cdc$u{k}"
    pure [.valDecl p u none (.field p e "utf8"),
      .expr p (.tyCall p s!"{tr}.encode" [.named p "Bytes"] [arg p (I p u), arg p (I p "out")])]
  | .named _ "Bytes" | .app _ "Buf" [.named _ "U8"] =>
    if tr == "Codec<Scale>" then
      -- the Buf impl's bytes (a compact length, then the bytes), appended at once
      pure [.expr p (.call p "scaleCompactPut"
          [arg p (I p "out"), arg p (.methodCall p (.field p e "len") "toU128$" [])]),
        .expr p (.methodCall p (I p "out") "append$" [arg p e])]
    else
      pure [.expr p (.call p s!"{tr}.encode" [arg p e, arg p (I p "out")])]
  | .named _ _ | .app .. =>
    pure [.expr p (.call p s!"{tr}.encode" [arg p e, arg p (I p "out")])]
  | t => errAt t.pos s!"`@derive({tr})`: a field of this type has no encoding"

/-- The statements decoding a value of type `t` at `o` into the new binding `dest`,
advancing `o`; a failure returns its `Err`. -/
private partial def decValue (tr : String) (p : Pos) (k : Nat) (t : TypeExpr) (dest : String)
    (rec? : Option (String × List TypeExpr) := none) (sameHead : TypeExpr → Bool := fun _ => false) :
    Except String (List Stmt) := do
  let decValue (k : Nat) (t : TypeExpr) (dest : String) := decValue tr p k t dest rec? sameHead
  let tag (g : String) : List Stmt :=
    [.valDecl p g none (.elvis p (.methodCall p (I p "b") "get$" [arg p (I p "o")]) (errE p "Eof")),
     .assign p (.var p "o") none (.binary p .addWrap (I p "o") (.intLit p 1 (some .u64)))]
  let arm (n : Nat) (body : Expr) : WhenSArm := .mk p [.lit (u8Lit p n)] body
  match t with
  | .array _ (.named _ "U8") len =>
    if tr == "Codec<Scale>" then
      -- the bytes as they are: `Eof` unless all are there, then copied
      let i := s!"cdc$i{k}"
      let n := lenE p len
      pure [.expr p (.ifE p (.binary p .or (.binary p .gt (I p "o") (.field p (I p "b") "len"))
            (.binary p .lt (.binary p .sub (.field p (I p "b") "len") (I p "o")) n)) (errE p "Eof") none),
        .varDecl p dest none (.arrayRepeat p (u8Lit p 0) len),
        .forRange p i (some (.named p "U64")) (.intLit p 0 (some .u64)) n
          [.assign p (.index p (.var p dest) (I p i)) none
            (.index p (I p "b") (.binary p .add (I p "o") (I p i)))],
        .assign p (.var p "o") none (.binary p .addWrap (I p "o") n)]
    else
      let first := s!"cdc$f{k}"
      let i := s!"cdc$i{k}"
      let e := s!"cdc$e{k}"
      let d0 ← decValue (k * 10 + 1) (.named p "U8") first
      let d1 ← decValue (k * 10 + 2) (.named p "U8") e
      pure (d0 ++ [.varDecl p dest none (.arrayRepeat p (I p first) len),
        .forRange p i (some (.named p "U64")) (.intLit p 1 (some .u64)) (lenE p len)
          (d1 ++ [.assign p (.index p (.var p dest) (I p i)) none (I p e)])])
  | .array _ et len =>
    let first := s!"cdc$f{k}"
    let i := s!"cdc$i{k}"
    let e := s!"cdc$e{k}"
    let d0 ← decValue (k * 10 + 1) et first
    let d1 ← decValue (k * 10 + 2) et e
    pure (d0 ++ [.varDecl p dest none (.arrayRepeat p (I p first) len),
      .forRange p i (some (.named p "U64")) (.intLit p 1 (some .u64)) (lenE p len)
        (d1 ++ [.assign p (.index p (.var p dest) (I p i)) none (I p e)])])
  | .optional _ inner =>
    let g := s!"cdc$g{k}"
    let v := s!"cdc$v{k}"
    let arms ← if isBoolTy inner then
        pure [arm 0 (.null p), arm 1 (.boolLit p true), arm 2 (.boolLit p false)]
      else do
        let d ← decValue (k * 10 + 1) inner v
        pure [arm 0 (.null p), arm 1 (.block p (d ++ [.expr p (I p v)]))]
    pure (tag g ++ [.valDecl p dest (some t) (.whenS p (I p g) arms (some (errE p "Invalid")))])
  | .app _ "Result" [a, b] =>
    let g := s!"cdc$g{k}"
    let x := s!"cdc$x{k}"
    let y := s!"cdc$y{k}"
    let da ← decValue (k * 10 + 1) a x
    let db ← decValue (k * 10 + 2) b y
    pure (tag g ++ [.valDecl p dest (some t) (.whenS p (I p g)
      [arm 0 (.block p (da ++ [.expr p (.call p "Ok" [arg p (I p x)])])),
       arm 1 (.block p (db ++ [.expr p (.call p "Err" [arg p (I p y)])]))]
      (some (errE p "Invalid")))])
  | .named _ "String" =>
    -- `Bytes`, then valid UTF-8 or `Invalid`
    let u := s!"cdc$u{k}"
    let n := s!"cdc$n{k}"
    pure [.valTuple p [some u, some n]
        (.tryE p (.tyCall p s!"{tr}.decode" [.named p "Bytes"] [arg p (I p "b"), arg p (I p "o")])),
      .assign p (.var p "o") none (I p n),
      .valDecl p dest none
        (.elvis p (.methodCall p (I p "String") "fromUtf8" [arg p (I p u)]) (errE p "Invalid"))]
  | .named _ "Bytes" | .app _ "Buf" _ =>
    if tr != "Codec<Scale>" then
      let n := s!"cdc$n{k}"
      pure [.valTuple p [some dest, some n]
          (.tryE p (.tyCall p s!"{tr}.decode" [t] [arg p (I p "b"), arg p (I p "o")])),
        .assign p (.var p "o") none (I p n)]
    else do
      -- written out as the prelude's `impl Codec<Scale> for Buf<T>` (a compact count, `Eof`
      -- before allocating when the count exceeds the bytes left, then each element): the
      -- bytes of a `Bytes` copied at once, other elements decoded in a loop here, where their
      -- type is concrete
      let c := s!"cdc$c{k}"
      let n := s!"cdc$n{k}"
      let m := s!"cdc$m{k}"
      let u64 : TypeExpr := .named p "U64"
      let head : List Stmt :=
        [.valTuple p [some c, some n]
            (.tryE p (.call p "scaleCompactGet" [arg p (I p "b"), arg p (I p "o")])),
          .assign p (.var p "o") none (I p n),
          .expr p (.ifE p (.binary p .gt (I p "o") (.field p (I p "b") "len")) (errE p "Eof") none),
          .expr p (.ifE p (.binary p .gt (I p c)
              (.methodCall p (.binary p .sub (.field p (I p "b") "len") (I p "o")) "toU128$" []))
            (errE p "Eof") none),
          .valDecl p m (some u64) (.methodCall p (I p c) "truncU64$" [])]
      let isU8 := match t with
        | .named _ "Bytes" | .app _ "Buf" [.named _ "U8"] => true
        | _ => false
      if isU8 then
        pure (head ++ [.valDecl p dest none
            (.elvis p (.methodCall p (I p "b") "copyRange$" [arg p (I p "o"), arg p (I p m)]) (errE p "Eof")),
          .assign p (.var p "o") none (.binary p .addWrap (I p "o") (I p m))])
      else
        let et := match t with
          | .app _ "Buf" [x] => x
          | x => x
        let i := s!"cdc$i{k}"
        let e := s!"cdc$e{k}"
        let d1 ← decValue (k * 10 + 1) et e
        pure (head ++ [.varDecl p dest none (.bufCons p et none []),
          .forRange p i (some u64) (.intLit p 0 (some .u64)) (I p m)
            (d1 ++ [.expr p (.methodCall p (I p dest) "push$" [arg p (I p e)])])])
  | .named _ _ | .app .. =>
    -- `Decoded(value, next)` destructured, so a heap value is moved out, not copied
    let n := s!"cdc$n{k}"
    -- a field of the recursive enum being derived (SPEC-v3 §1.7 D4): its fuelled decoder,
    -- with one less fuel
    let call : Expr := match rec? with
      | some (fn, tys) =>
        if sameHead t then
          let as := [arg p (I p "b"), arg p (I p "o"),
            arg p (.binary p .sub (I p "fuel") (.intLit p 1 (some .u64)))]
          if tys.isEmpty then .call p fn as else .tyCall p fn tys as
        else .tyCall p s!"{tr}.decode" [t] [arg p (I p "b"), arg p (I p "o")]
      | none => .tyCall p s!"{tr}.decode" [t] [arg p (I p "b"), arg p (I p "o")]
    pure [.valTuple p [some dest, some n] (.tryE p call),
      .assign p (.var p "o") none (I p n)]
  | t => errAt t.pos s!"`@derive({tr})`: a field of this type has no encoding"

private def encMethod (p : Pos) (body : List Stmt) : FunDecl :=
  { pos := p, name := "encode",
    params := [{ pos := p, name := "this", mode := .ref, ty := .named p "This" },
               { pos := p, name := "out", mode := .refMut, ty := .app p "Buf" [.named p "U8"] }],
    ret := none, body := .block p (body ++ [.expr p (.unitLit p)]) }

private def decMethod (p : Pos) (head : TypeExpr) (body : List Stmt) : FunDecl :=
  { pos := p, name := "decode",
    params := [{ pos := p, name := "b", mode := .ref, ty := .named p "Bytes" },
               { pos := p, name := "off", mode := .own, ty := .named p "U64" }],
    ret := some (.app p "Result" [.app p "Decoded" [head], .named p "DecodeError"]),
    body := .block p (.varDecl p "o" none (I p "off") :: body) }

/-- `Ok(Decoded(v, o))`. -/
private def okDecoded (p : Pos) (v : Expr) : Expr :=
  .call p "Ok" [arg p (.call p "Decoded" [arg p v, arg p (I p "o")])]

private def codecImpl (p : Pos) (tr : String) (n : String) (tps : List (Pos × String))
    (enc : List Stmt) (dec : List Stmt) : Decl :=
  let head := headOf p n tps
  .impl { pos := p, trait := tr, head, methods := [encMethod p enc, decMethod p head dec],
          tparams := tps, bounds := tps.map fun (_, t) => (t, [tr]) }

/-! ### `Codec<Json>` (SPEC-v3 §17.5): a record is a JSON object of its fields in declaration
order, compact (`{"a":1,"b":"x"}`), so its encoding is self-delimiting and decoding accepts
exactly the encoding (the trait's `roundtrip` and `canonical` laws hold). Integers, `Bool`,
`String`, `Bytes` (a hex string), `T?` (`null` or the value), arrays and `Buf`s of those are
written out here through the helpers of `Clever/Prelude/json.clv`; a JSON number alone is not
self-delimiting, so no integer type has a `Codec<Json>` impl. Records and type parameters go
through their own `Codec<Json>` impls. -/

private def jsonInt? : String → Option (Bool × Nat)
  | "U8" => some (false, 255) | "U16" => some (false, 65535) | "U32" => some (false, 4294967295)
  | "U64" => some (false, 18446744073709551615)
  | "I8" => some (true, 127) | "I16" => some (true, 32767) | "I32" => some (true, 2147483647)
  | "I64" => some (true, 9223372036854775807)
  | _ => none

private def u64Lit (p : Pos) (n : Nat) : Expr := .intLit p n (some .u64)

/-- How deep a derived decoder of a recursive enum follows its input. The stack a decoder
uses grows with the nesting, which an input chooses, so without a limit 100 KB of nested tags
overflow it: a trap, where decoding must give an `Err`. -/
def maxDecodeDepth : Nat := 1024

/-- The fuel such a decoder starts with at `off` (`off <= b.len`): the bytes left plus one,
which valid input never uses up (every value takes at least a byte), and at most
`maxDecodeDepth`. Running out therefore means input nested too deeply. -/
private def startFuel (p : Pos) : Expr :=
  let left : Expr := .binary p .sub (.field p (I p "b") "len") (I p "off")
  .ifE p (.binary p .lt left (u64Lit p maxDecodeDepth))
    (.block p [.expr p (.binary p .addWrap left (u64Lit p 1))])
    (some (.block p [.expr p (u64Lit p maxDecodeDepth)]))
private def callS (p : Pos) (f : String) (as : List Expr) : Stmt := .expr p (.call p f (as.map (arg p)))
private def outE (p : Pos) : Expr := I p "out"
/-- `o = f(b, o, extra..)?` -/
private def advance (p : Pos) (f : String) (extra : List Expr) : Stmt :=
  .assign p (.var p "o") none (.tryE p (.call p f ((I p "b" :: I p "o" :: extra).map (arg p))))

/-- The bytes of a JSON key with its quotes and the colon: `"name":`. -/
private def keyBytes (n : String) : List Nat := ([34] ++ n.toUTF8.toList.map (·.toNat) ++ [34, 58])

/-- `{"name":`, the opening of a one-member object (a `Result`, an enum's payload variant). -/
private def jsonKeyOpen (n : String) : List Nat := 123 :: keyBytes n

/-- The statements appending the JSON of `e : t` to `out`. -/
private partial def jsonEnc (tps : List String) (p : Pos) (k : Nat) (e : Expr) (t : TypeExpr) : Except String (List Stmt) := do
  match t with
  | .named _ "Bool" => pure [callS p "jsonPutBool" [outE p, e]]
  | .named _ "String" =>
    let u := s!"cdc$u{k}"
    pure [.valDecl p u none (.field p e "utf8"), callS p "jsonPutStr" [outE p, I p u]]
  | .named _ "Bytes" => pure [callS p "jsonPutHex" [outE p, e]]
  | .named _ n =>
    match jsonInt? n with
    | some (true, _) => pure [callS p "jsonPutI64" [outE p, .methodCall p e "toI64$" []]]
    | some (false, _) => pure [callS p "jsonPutU64" [outE p, .methodCall p e "toU64$" []]]
    | none => pure [.expr p (.call p "Codec<Json>.encode" [arg p e, arg p (outE p)])]
  | .optional _ inner =>
    let o := s!"cdc$o{k}"
    let v := s!"cdc$v{k}"
    let some_ ← jsonEnc tps p (k * 10 + 1) (I p v) inner
    let e := if heapField tps inner then .methodCall p e "share$" [] else e
    pure [.valDecl p o none e,
      .expr p (.ifE p (.binary p .ne (I p o) (.null p))
        (.block p (Stmt.valDecl p v none (I p o) :: some_ ++ [.expr p (.unitLit p)]))
        (some (.block p [callS p "jsonPutNull" [outE p]])))]
  | .array _ et len =>
    let i := s!"cdc$i{k}"
    let body ← jsonEnc tps p (k * 10 + 1) (.index p e (I p i)) et
    let comma : Stmt := .expr p (.ifE p (.binary p .gt (I p i) (u64Lit p 0))
      (.block p [pushByte p (u8Lit p 44)]) none)
    pure ([pushByte p (u8Lit p 91),
      .forRange p i (some (.named p "U64")) (u64Lit p 0) (lenE p len) (comma :: body),
      pushByte p (u8Lit p 93)])
  | .app _ "Buf" [et] =>
    let i := s!"cdc$i{k}"
    let body ← jsonEnc tps p (k * 10 + 1) (.index p e (I p i)) et
    let comma : Stmt := .expr p (.ifE p (.binary p .gt (I p i) (u64Lit p 0))
      (.block p [pushByte p (u8Lit p 44)]) none)
    pure ([pushByte p (u8Lit p 91),
      .forRange p i (some (.named p "U64")) (u64Lit p 0) (.field p e "len") (comma :: body),
      pushByte p (u8Lit p 93)])
  | .app _ "Result" [a, b] =>
    -- `{"Ok":v}` or `{"Err":e}` (serde's form of a `Result`)
    let r := s!"cdc$r{k}"
    let ok ← jsonEnc tps p (k * 10 + 1) (.field p (I p r) "value") a
    let er ← jsonEnc tps p (k * 10 + 2) (.field p (I p r) "error") b
    -- read through a second reference (a copy of a value without heap parts): the field is
    -- borrowed in place, and a payload may be a record or enum holding heap values
    let e := .methodCall p e "share$" []
    let tagged (key : String) (j : Nat) (body : List Stmt) : Expr :=
      let kn := s!"cdc$t{k}_{j}"
      .block p ([.valDecl p kn none (.bytesLit p (jsonKeyOpen key)), callS p "jsonPutRaw" [outE p, I p kn]] ++
        body ++ [pushByte p (u8Lit p 125), .expr p (.unitLit p)])
    pure [.valDecl p r none e,
      .expr p (.whenS p (I p r)
        [.mk p [.isV p "Ok"] (tagged "Ok" 1 ok), .mk p [.isV p "Err"] (tagged "Err" 2 er)] none)]
  | .app _ "Result" _ => errAt t.pos "`@derive(Codec<Json>)`: a field of this type has no JSON form"
  | .app .. => pure [.expr p (.call p "Codec<Json>.encode" [arg p e, arg p (outE p)])]
  | t => errAt t.pos "`@derive(Codec<Json>)`: a field of this type has no JSON form"

/-- The statements decoding the JSON of a `t` at `o` into the new binding `dest`. -/
private partial def jsonDec (p : Pos) (k : Nat) (t : TypeExpr) (dest : String)
    (rec? : Option (String × List TypeExpr) := none) (sameHead : TypeExpr → Bool := fun _ => false) :
    Except String (List Stmt) := do
  let jsonDec (p : Pos) (k : Nat) (t : TypeExpr) (dest : String) := jsonDec p k t dest rec? sameHead
  -- the decoder of `t`: a field of the recursive enum being derived is decoded by its fuelled
  -- decoder with one less fuel (as `Codec<Scale>`'s, SPEC-v3 §1.7 D4)
  let decodeCall (t : TypeExpr) (bo : List Arg) : Expr := match rec? with
    | some (fn, tys) =>
      if sameHead t then
        let as := bo ++ [arg p (.binary p .sub (I p "fuel") (u64Lit p 1))]
        if tys.isEmpty then .call p fn as else .tyCall p fn tys as
      else .tyCall p "Codec<Json>.decode" [t] bo
    | none => .tyCall p "Codec<Json>.decode" [t] bo
  let viaDecoded (call : Expr) (ty : Option TypeExpr) : List Stmt :=
    let n := s!"cdc$n{k}"
    let x := s!"cdc$w{k}"
    [.valTuple p [some x, some n] (.tryE p call), .assign p (.var p "o") none (I p n),
     .valDecl p dest ty (I p x)]
  let bo := [arg p (I p "b"), arg p (I p "o")]
  match t with
  | .named _ "Bool" => pure (viaDecoded (.call p "jsonGetBool" bo) none)
  | .named _ "String" => pure (viaDecoded (.call p "jsonGetStr" bo) none)
  | .named _ "Bytes" => pure (viaDecoded (.call p "jsonGetHex" bo) none)
  | .named _ n =>
    match jsonInt? n with
    | some (signed, mx) =>
      let raw := s!"cdc$q{k}"
      let get := if signed then "jsonGetI64" else "jsonGetU64"
      let call := .call p get (bo ++ [arg p (if signed then .intLit p mx (some .i64) else u64Lit p mx)])
      let conv := if n == "U64" || n == "I64" then I p raw
        else .methodCall p (I p raw) s!"trunc{n}$" []
      let n' := s!"cdc$n{k}"
      pure [.valTuple p [some raw, some n'] (.tryE p call), .assign p (.var p "o") none (I p n'),
        .valDecl p dest none conv]
    | none =>
      let n' := s!"cdc$n{k}"
      pure [.valTuple p [some dest, some n'] (.tryE p (decodeCall t bo)),
        .assign p (.var p "o") none (I p n')]
  | .optional _ inner =>
    let v := s!"cdc$v{k}"
    let d ← jsonDec p (k * 10 + 1) inner v
    pure [.valDecl p dest (some t) (.ifE p (.call p "jsonIsNull" bo)
      (.block p [.assign p (.var p "o") none (.binary p .addWrap (I p "o") (u64Lit p 4)), .expr p (.null p)])
      (some (.block p (d ++ [.expr p (I p v)]))))]
  | .array _ et len =>
    let first := s!"cdc$f{k}"
    let i := s!"cdc$i{k}"
    let e := s!"cdc$e{k}"
    let d0 ← jsonDec p (k * 10 + 1) et first
    let d1 ← jsonDec p (k * 10 + 2) et e
    pure ([advance p "jsonExpect" [u8Lit p 91]] ++ d0 ++
      [.varDecl p dest none (.arrayRepeat p (I p first) len),
       .forRange p i (some (.named p "U64")) (u64Lit p 1) (lenE p len)
        ([advance p "jsonExpect" [u8Lit p 44]] ++ d1 ++
          [.assign p (.index p (.var p dest) (I p i)) none (I p e)]),
       advance p "jsonExpect" [u8Lit p 93]])
  | .app _ "Buf" [et] =>
    let e := s!"cdc$e{k}"
    let d1 ← jsonDec p (k * 10 + 1) et e
    let more := s!"cdc$m{k}"
    -- `[` then elements separated by `,` until `]`; the measure: bytes left
    pure ([advance p "jsonExpect" [u8Lit p 91],
      .varDecl p dest none (.bufCons p et none []),
      .varDecl p more none (.unary p .not (.call p "jsonAt" (bo ++ [arg p (u8Lit p 93)]))),
      .whileLoop p (I p more) (some (.binary p .subWrap (.field p (I p "b") "len") (I p "o")))
        (d1 ++ [.expr p (.methodCall p (I p dest) "push$" [arg p (I p e)]),
          .assign p (.var p more) none (.call p "jsonAt" (bo ++ [arg p (u8Lit p 44)])),
          .expr p (.ifE p (I p more) (.block p [.assign p (.var p "o") none
            (.binary p .addWrap (I p "o") (u64Lit p 1))]) none)]),
      advance p "jsonExpect" [u8Lit p 93]])
  | .app _ "Result" [a, b] =>
    -- `{"Ok":` then the value, or `{"Err":` then the error, then `}`
    let x := s!"cdc$x{k}"
    let y := s!"cdc$y{k}"
    let da ← jsonDec p (k * 10 + 1) a x
    let db ← jsonDec p (k * 10 + 2) b y
    let ko := s!"cdc$t{k}_1"
    let ke := s!"cdc$t{k}_2"
    let close := advance p "jsonExpect" [u8Lit p 125]
    pure [.valDecl p ko none (.bytesLit p (jsonKeyOpen "Ok")),
      .valDecl p ke none (.bytesLit p (jsonKeyOpen "Err")),
      .valDecl p dest (some t) (.ifE p (.binary p .eq (.call p "jsonMatchRaw" (bo ++ [arg p (I p ko)])) (u8Lit p 0))
        (.block p ([advance p "jsonExpectRaw" [I p ko]] ++ da ++ [close, .expr p (.call p "Ok" [arg p (I p x)])]))
        (some (.block p ([advance p "jsonExpectRaw" [I p ke]] ++ db ++ [close, .expr p (.call p "Err" [arg p (I p y)])]))))]
  | .app _ "Result" _ => errAt t.pos "`@derive(Codec<Json>)`: a field of this type has no JSON form"
  | .app .. =>
    let n' := s!"cdc$n{k}"
    pure [.valTuple p [some dest, some n'] (.tryE p (decodeCall t bo)),
      .assign p (.var p "o") none (I p n')]
  | t => errAt t.pos "`@derive(Codec<Json>)`: a field of this type has no JSON form"



def deriveJsonData (p : Pos) (d : DataDecl) : Except String Decl := do
  let tr := "Codec<Json>"
  let tps := d.tparams.map (·.2)
  if d.isValue && !d.requires.isEmpty then
    errAt p s!"not implemented yet: `@derive({tr})` on a value class with `requires` (its decoder must check the invariant without trapping, SPEC-v3 §3.6)"
  let mut enc : List Stmt := [pushByte p (u8Lit p 123)]
  let mut dec : List Stmt := [advance p "jsonExpect" [u8Lit p 123]]
  for (f, k) in d.fields.zipIdx do
    let key : Expr := .bytesLit p (keyBytes f.name)
    if k > 0 then
      enc := enc ++ [pushByte p (u8Lit p 44)]
      dec := dec ++ [advance p "jsonExpect" [u8Lit p 44]]
    enc := enc ++ [.valDecl p s!"cdc$k{k}" none key, callS p "jsonPutRaw" [outE p, I p s!"cdc$k{k}"]] ++
      (← jsonEnc tps p (k + 1) (fld p "this" f.name) f.ty)
    dec := dec ++ [.valDecl p s!"cdc$k{k}" none key, advance p "jsonExpectRaw" [I p s!"cdc$k{k}"]] ++
      (← jsonDec p (k + 1) f.ty s!"cdc$x{k}")
  enc := enc ++ [pushByte p (u8Lit p 125)]
  dec := dec ++ [advance p "jsonExpect" [u8Lit p 125]]
  let v : Expr := .call p d.name (d.fields.zipIdx.map fun (_, k) => arg p (I p s!"cdc$x{k}"))
  pure (codecImpl p tr d.name d.tparams enc (dec ++ [.expr p (okDecoded p v)]))

/-- Does the type mention the type named `n`? -/
private partial def mentionsName (n : String) : TypeExpr → Bool
  | .named _ m => m == n
  | .app _ m as => m == n || as.any (mentionsName n)
  | .array _ e _ | .optional _ e => mentionsName n e
  | .tuple _ ts => ts.any (mentionsName n)
  | _ => false

/-- The pattern of variant `v` in a `when`: `E.V` without fields, `is E.V` with. -/
private def pat (p : Pos) (en : String) (v : VariantDecl) : WhenPat :=
  if v.fields.isEmpty then .name p s!"{en}.{v.name}" else .isV p s!"{en}.{v.name}"

/-- `@derive(Codec<Json>)` on an enum (SPEC-v3 §17.5), serde's external tagging: a variant
without fields is its name as a JSON string (`"Red"`), one with fields a one-member object
whose key is the name and whose value is the object of the fields, as a record's
(`{"Rgb":{"r":1,"g":2,"b":3}}`). Names end at their quote, so no key is a prefix of another
and the encoding stays self-delimiting and canonical. `decode` tries each variant's opening
(`jsonMatchRaw`, nothing consumed): `Eof` when the input ends inside one, else `Invalid`. A
recursive enum decodes through `E$jsonDec(b, off, fuel)`, as `Codec<Scale>` does. -/
def deriveJsonEnum (p : Pos) (d : EnumDecl) : Except String (List Decl) := do
  let tr := "Codec<Json>"
  let tps := d.tparams.map (·.2)
  let en := d.name
  let head := headOf p en d.tparams
  let recursive := d.variants.any (·.fields.any (mentionsName en ·.ty))
  let tyArgs := d.tparams.map fun (q, t) => TypeExpr.named q t
  let recFn := s!"{en}$jsonDec"
  let rec? := if recursive then some (recFn, tyArgs) else none
  let sameHead (t : TypeExpr) : Bool := match t with
    | .named _ n => n == en && d.tparams.isEmpty
    | .app _ n as => n == en && as.length == d.tparams.length
    | _ => false
  let bo := [arg p (I p "b"), arg p (I p "o")]
  let mut encArms : List WhenSArm := []
  let mut dec : List Stmt := [.varDecl p "cdc$eof" none (.boolLit p false)]
  for (v, k) in d.variants.zipIdx do
    let kn := s!"cdc$k{k}"
    let m := s!"cdc$m{k}"
    let nameB := v.name.toUTF8.toList.map (·.toNat)
    if v.fields.isEmpty then
      let key := [34] ++ nameB ++ [34]
      encArms := encArms ++ [WhenSArm.mk p [pat p en v] (.block p
        [.valDecl p kn none (.bytesLit p key), callS p "jsonPutRaw" [outE p, I p kn], .expr p (.unitLit p)])]
      dec := dec ++ [.valDecl p kn none (.bytesLit p key),
        .valDecl p m none (.call p "jsonMatchRaw" (bo ++ [arg p (I p kn)])),
        .expr p (.ifE p (.binary p .eq (I p m) (u8Lit p 0))
          (.block p [.ret p (some (.call p "Ok" [arg p (.call p "Decoded"
            [arg p (.field p (I p en) v.name), arg p (.binary p .addWrap (I p "o") (u64Lit p key.length))])]))]) none),
        .expr p (.ifE p (.binary p .eq (I p m) (u8Lit p 1))
          (.block p [.assign p (.var p "cdc$eof") none (.boolLit p true)]) none)]
    else
      let key := jsonKeyOpen v.name ++ [123]
      let mut es : List Stmt := [.valDecl p kn none (.bytesLit p key), callS p "jsonPutRaw" [outE p, I p kn]]
      let mut ds : List Stmt := [.assign p (.var p "o") none (.binary p .addWrap (I p "o") (u64Lit p key.length))]
      for (f, j) in v.fields.zipIdx do
        let base := (k + 1) * 1000 + j + 1
        let fk := s!"cdc$f{k}_{j}"
        let fkey := (if j > 0 then [44] else []) ++ keyBytes f.name
        es := es ++ [.valDecl p fk none (.bytesLit p fkey), callS p "jsonPutRaw" [outE p, I p fk]] ++
          (← jsonEnc tps p base (fld p "this" f.name) f.ty)
        ds := ds ++ [.valDecl p fk none (.bytesLit p fkey), advance p "jsonExpectRaw" [I p fk]] ++
          (← jsonDec p base f.ty s!"cdc$x{k}_{j}" rec? sameHead)
      es := es ++ [pushByte p (u8Lit p 125), pushByte p (u8Lit p 125), .expr p (.unitLit p)]
      ds := ds ++ [advance p "jsonExpect" [u8Lit p 125], advance p "jsonExpect" [u8Lit p 125]]
      let val : Expr := .methodCall p (I p en) v.name
        (v.fields.zipIdx.map fun (_, j) => arg p (I p s!"cdc$x{k}_{j}"))
      encArms := encArms ++ [WhenSArm.mk p [pat p en v] (.block p es)]
      dec := dec ++ [.valDecl p kn none (.bytesLit p key),
        .valDecl p m none (.call p "jsonMatchRaw" (bo ++ [arg p (I p kn)])),
        .expr p (.ifE p (.binary p .eq (I p m) (u8Lit p 0))
          (.block p (ds ++ [.ret p (some (okDecoded p val))])) none),
        .expr p (.ifE p (.binary p .eq (I p m) (u8Lit p 1))
          (.block p [.assign p (.var p "cdc$eof") none (.boolLit p true)]) none)]
  dec := dec ++ [.expr p (.ifE p (I p "cdc$eof") (.block p [.ret p (some (.call p "Err"
      [arg p (.field p (I p "DecodeError") "Eof")]))]) none),
    .expr p (.call p "Err" [arg p (.field p (I p "DecodeError") "Invalid")])]
  let enc := [Stmt.expr p (.whenS p (I p "this") encArms none)]
  if !recursive then return [codecImpl p tr en d.tparams enc dec]
  let resTy : TypeExpr := .app p "Result" [.app p "Decoded" [head], .named p "DecodeError"]
  let fuelled : FunDecl :=
    { pos := p, name := recFn, tparams := d.tparams,
      bounds := d.tparams.map fun (_, t) => (t, [tr]),
      params := [{ pos := p, name := "b", mode := .ref, ty := .named p "Bytes" },
                 { pos := p, name := "off", mode := .own, ty := .named p "U64" },
                 { pos := p, name := "fuel", mode := .own, ty := .named p "U64" }],
      ret := some resTy, decreases := [I p "fuel"], decreasesPos := p,
      body := .block p ([.expr p (.ifE p (.binary p .eq (I p "fuel") (u64Lit p 0))
          (.block p [.ret p (some (.call p "Err" [arg p (.field p (I p "DecodeError") "Invalid")]))]) none),
        .varDecl p "o" none (I p "off")] ++ dec) }
  let start : List Stmt :=
    [.expr p (.ifE p (.binary p .gt (I p "off") (.field p (I p "b") "len"))
       (.block p [.ret p (some (.call p "Err" [arg p (.field p (I p "DecodeError") "Eof")]))]) none),
     let as := [arg p (I p "b"), arg p (I p "off"), arg p (startFuel p)]
     .expr p (if tyArgs.isEmpty then .call p recFn as else .tyCall p recFn tyArgs as)]
  let impl := match codecImpl p tr en d.tparams enc [] with
    | .impl i => Decl.impl { i with methods := i.methods.map fun m =>
        if m.name == "decode" then { m with body := .block p start } else m }
    | x => x
  pure [Decl.func fuelled, impl]

/-- Is `tr` a `Codec<..>` reference? -/
def isCodec (tr : String) : Bool := tr.startsWith "Codec<"

def deriveCodecData (p : Pos) (tr : String) (d : DataDecl) : Except String Decl := do
  if tr == "Codec<Json>" then return ← deriveJsonData p d
  let tps := d.tparams.map (·.2)
  if d.isValue && !d.requires.isEmpty then
    errAt p s!"not implemented yet: `@derive({tr})` on a value class with `requires` (its decoder must check the invariant without trapping, SPEC-v3 §3.6)"
  let mut enc : List Stmt := []
  let mut dec : List Stmt := []
  for (f, k) in d.fields.zipIdx do
    enc := enc ++ (← encValue tps tr p (k + 1) (fld p "this" f.name) f.ty)
    dec := dec ++ (← decValue tr p (k + 1) f.ty s!"cdc$x{k}")
  let v : Expr := .call p d.name (d.fields.zipIdx.map fun (_, k) => arg p (I p s!"cdc$x{k}"))
  pure (codecImpl p tr d.name d.tparams enc (dec ++ [.expr p (okDecoded p v)]))

/-! ### `Arbitrary` (SPEC-v3 §3.6, §7.2): the generator of `clever test`.

The generator is the law tools' structural one (`Tools/Gen.lean`), so the derive generates no
Clever code: it checks that every field has a generator, by type as written. A record is its
fields' values, an enum a variant chosen uniformly and its fields, a generic type its type
arguments' generators (the instance a law names, after Mono), a value class with `requires`
is built through its checked constructor `C$new` (`Tools/Test.lean`: a generated value that
breaks the invariant is not an input). -/

/-- The first part of a field type that has no generator: a function, a tuple, a `Vec`, a
`RawPtr`, a map or set inside a record (the host cannot pass one yet). -/
private partial def noGenerator? : TypeExpr → Option (Pos × String)
  | .named q n => if ["RawPtr", "Unit"].contains n then some (q, n) else none
  | .app q n as =>
    if ["Vec", "Slice", "Map", "Set"].contains n then some (q, n) else as.findSome? noGenerator?
  | .array _ e _ | .optional _ e => noGenerator? e
  | .tuple q _ => some (q, "a tuple")
  | t@(.fn ..) => some (t.pos, "a function")
  | .intArg .. => none

/-- `@derive(Arbitrary)`: no declaration, an error at a field without a generator. -/
def checkArbitrary (p : Pos) (what : String) (fs : List (String × TypeExpr)) : Except String Unit := do
  for (f, ty) in fs do
    if let some (_, k) := noGenerator? ty then
      errAt p s!"`@derive(Arbitrary)` on {what}: field `{f}` holds {if k.startsWith "a " then k else s!"a `{k}`"}, which `clever test` cannot generate (SPEC-v3 §7.2)"

/-- Does the type mention `F32`/`F64` (SPEC-v3 §5.7)? Floats implement neither `Eq` nor
`Ord` (NaN breaks reflexivity and totality), so a type holding one cannot derive them (nor
`Codec`). -/
partial def mentionsFloat : TypeExpr → Bool
  | .named _ n => n == "F32" || n == "F64" || n == "FastF32"
  | .array _ e _ | .optional _ e => mentionsFloat e
  | .app _ _ as | .tuple _ as => as.any mentionsFloat
  | .fn .. | .intArg .. => false

/-- Reject `Eq`, `Ord` and `Codec` derived on a type with a float field (SPEC-v3 §5.7). -/
def checkFloatFields (p : Pos) (tr : String) (what : String) (fs : List (String × TypeExpr)) :
    Except String Unit := do
  if tr == "Eq" || tr == "Ord" || tr.startsWith "Codec" then
    if let some (f, _) := fs.find? (mentionsFloat ·.2) then
      errAt p s!"`@derive({tr})` on {what}: field `{f}` is a float, and floats implement neither `Eq` nor `Ord` (NaN is not equal to itself, SPEC-v3 §5.7); write the impl by hand, e.g. comparing `toBits()`"

def deriveData (d : DataDecl) : Except String (List Decl) := do
  let fs := d.fields.map (·.name)
  let ds ← d.derives.mapM fun (p, tr) => do
    if tr == "Arbitrary" then
      checkArbitrary p s!"`{d.name}`" (d.fields.map fun f => (f.name, f.ty))
      return []
    pure [← deriveData1 d fs p tr]
  pure ds.flatten
where
  deriveData1 (d : DataDecl) (fs : List String) (p : Pos) (tr : String) : Except String Decl := do
    let tps := d.tparams.map (·.2)
    checkFloatFields p tr s!"`{d.name}`" (d.fields.map fun f => (f.name, f.ty))
    let head := headOf p d.name d.tparams
    match tr with
    | "Eq" =>
      let body := andAll p (fs.map fun f => .binary p .eq (fld p "this" f) (fld p "other" f))
      pure (implOf p "Eq" d.name d.tparams (method p "eq" head (.named p "Bool") (.expr body)))
    | "Ord" =>
      pure (implOf p "Ord" d.name d.tparams
        (method p "compare" head (.named p "Ordering") (.block p (lexCompare p "this" "other" fs 0))))
    | "Show" =>
      pure (implOf p "Show" d.name d.tparams (showMethod p (← showFields tps p 0 d.name "this" d.fields)))
    | "Hash" =>
      pure (implOf p "Hash" d.name d.tparams (hashMethod p (hashFieldStmts p "this" d.fields)))
    | "Codec" =>
      errAt p "`@derive(Codec)` names its format: `@derive(Codec<Scale>)` (SPEC-v3 §3.6)"
    | _ =>
      if isCodec tr then deriveCodecData p tr d
      else errAt p s!"`{tr}` cannot be derived; derivable traits are Eq, Ord, Show, Hash, Arbitrary and Codec<F> (SPEC-v3 §3.6)"

def deriveEnum (d : EnumDecl) : Except String (List Decl) := do
  let en := d.name
  let tps := d.tparams.map (·.2)
  let ds ← d.derives.mapM fun (p, tr) => do
    checkFloatFields p tr s!"`{en}`" (d.variants.flatMap fun v => v.fields.map fun f => (f.name, f.ty))
    let head := headOf p en d.tparams
    match tr with
    | "Eq" =>
      -- the same variant, then the fields
      let arms := d.variants.map fun v =>
        let inner : Expr :=
          if v.fields.isEmpty then .isE p (I p "other") false s!"{en}.{v.name}"
          else .whenS p (I p "other")
            [.mk p [pat p en v] (andAll p (v.fields.map fun f =>
              .binary p .eq (fld p "this" f.name) (fld p "other" f.name)))]
            (if d.variants.length > 1 then some (.boolLit p false) else none)
        WhenSArm.mk p [pat p en v] inner
      let body := Expr.whenS p (I p "this") arms none
      pure [implOf p "Eq" en d.tparams (method p "eq" head (.named p "Bool") (.expr body))]
    | "Ord" =>
      -- by variant in declaration order, then by the fields
      let rank (x : String) : Expr :=
        .whenS p (I p x) (d.variants.zipIdx.map fun (v, k) =>
          WhenSArm.mk p [pat p en v] (.intLit p k (some .u32))) none
      let arms := d.variants.map fun v =>
        let inner : Expr :=
          if v.fields.isEmpty then ordering p "Equal"
          else .whenS p (I p "other")
            [.mk p [pat p en v] (.block p (lexCompare p "this" "other" (v.fields.map (·.name)) 0))]
            (if d.variants.length > 1 then some (ordering p "Equal") else none)
        WhenSArm.mk p [pat p en v] inner
      let body : List Stmt :=
        [.valDecl p "r$a" none (rank "this"), .valDecl p "r$b" none (rank "other"),
         .expr p (.ifE p (.binary p .lt (I p "r$a") (I p "r$b"))
           (.block p [.ret p (some (ordering p "Less"))]) none),
         .expr p (.ifE p (.binary p .gt (I p "r$a") (I p "r$b"))
           (.block p [.ret p (some (ordering p "Greater"))]) none),
         .expr p (.whenS p (I p "this") arms none)]
      pure [implOf p "Ord" en d.tparams (method p "compare" head (.named p "Ordering") (.block p body))]
    | "Show" =>
      -- `E.V` or `E.V(a, b)`, the variant's fields read under the smart cast
      let mut arms : List WhenSArm := []
      for (v, k) in d.variants.zipIdx do
        let ss ← showFields tps p (k * 100000) s!"{en}.{v.name}" "this" v.fields
        arms := arms ++ [WhenSArm.mk p [pat p en v] (.block p (ss ++ [.expr p (.unitLit p)]))]
      let body : List Stmt := [.expr p (.whenS p (I p "this") arms none)]
      pure [implOf p "Show" en d.tparams (showMethod p body)]
    | "Hash" =>
      let arms := d.variants.zipIdx.map fun (v, k) =>
        WhenSArm.mk p [pat p en v] (.block p (hashWord p k :: hashFieldStmts p "this" v.fields ++
          [.expr p (.unitLit p)]))
      pure [implOf p "Hash" en d.tparams (hashMethod p [.expr p (.whenS p (I p "this") arms none)])]
    | "Arbitrary" =>
      checkArbitrary p s!"`{en}`" (d.variants.flatMap fun v => v.fields.map fun f => (f.name, f.ty))
      pure []
    | "Codec<Json>" => deriveJsonEnum p d
    | _ =>
      if isCodec tr then
        -- a one-byte tag, the variant's discriminant (declared, or one more than the last)
        let mut discrs : List Nat := []
        let mut next := 0
        for v in d.variants do
          let x := v.discr.getD next
          discrs := discrs ++ [x]
          next := x + 1
        if d.variants.length > 256 then
          errAt p s!"`@derive({tr})` on `{en}`: {d.variants.length} variants do not fit SCALE's one-byte tag (at most 256, SPEC-v3 §3.6)"
        if let some (v, x) := (d.variants.zip discrs).find? (·.2 > 255) then
          errAt p s!"`@derive({tr})` on `{en}`: the discriminant {x} of `{v.name}` does not fit SCALE's one-byte tag"
        let mut encArms : List WhenSArm := []
        let mut decArms : List WhenSArm := []
        -- a recursive enum (SPEC-v3 §1.7 D4) decodes through `E$codecDec(b, off, fuel)`, whose
        -- measure is the fuel: a field of the enum itself is decoded with one less, and the
        -- fuel starts at `startFuel`; input nested deeper than that is `Invalid`
        let recursive := d.variants.any (·.fields.any (mentionsName en ·.ty))
        let tyArgs := d.tparams.map fun (q, t) => TypeExpr.named q t
        let recFn := s!"{en}$codecDec"
        let rec? := if recursive then some (recFn, tyArgs) else none
        let sameHead (t : TypeExpr) : Bool := match t with
          | .named _ n => n == en && d.tparams.isEmpty
          | .app _ n as => n == en && as.length == d.tparams.length
          | _ => false
        for ((v, x), k) in (d.variants.zip discrs).zipIdx do
          let mut es : List Stmt := [pushByte p (u8Lit p x)]
          let mut ds : List Stmt := []
          for (f, j) in v.fields.zipIdx do
            es := es ++ (← encValue tps tr p ((k + 1) * 1000 + j + 1) (fld p "this" f.name) f.ty)
            ds := ds ++ (← decValue tr p ((k + 1) * 1000 + j + 1) f.ty s!"cdc$x{k}_{j}" rec? sameHead)
          encArms := encArms ++ [WhenSArm.mk p [pat p en v] (.block p (es ++ [.expr p (.unitLit p)]))]
          let val : Expr := if v.fields.isEmpty then .field p (I p en) v.name
            else .methodCall p (I p en) v.name (v.fields.zipIdx.map fun (_, j) => arg p (I p s!"cdc$x{k}_{j}"))
          decArms := decArms ++ [WhenSArm.mk p [.lit (u8Lit p x)] (.block p (ds ++ [.expr p (okDecoded p val)]))]
        let enc := [Stmt.expr p (.whenS p (I p "this") encArms none)]
        let dec : List Stmt :=
          [.valDecl p "cdc$tag" none (.elvis p (.methodCall p (I p "b") "get$" [arg p (I p "o")]) (errE p "Eof")),
           .assign p (.var p "o") none (.binary p .addWrap (I p "o") (.intLit p 1 (some .u64))),
           .expr p (.whenS p (I p "cdc$tag") decArms (some (errE p "Invalid")))]
        if !recursive then return [codecImpl p tr en d.tparams enc dec]
        let resTy : TypeExpr := .app p "Result" [.app p "Decoded" [head], .named p "DecodeError"]
        let fuelled : FunDecl :=
          { pos := p, name := recFn, tparams := d.tparams,
            bounds := d.tparams.map fun (_, t) => (t, [tr]),
            params := [{ pos := p, name := "b", mode := .ref, ty := .named p "Bytes" },
                       { pos := p, name := "off", mode := .own, ty := .named p "U64" },
                       { pos := p, name := "fuel", mode := .own, ty := .named p "U64" }],
            ret := some resTy, decreases := [I p "fuel"], decreasesPos := p,
            body := .block p ([.expr p (.ifE p (.binary p .eq (I p "fuel") (.intLit p 0 (some .u64)))
                (.block p [.ret p (some (errE p "Invalid"))]) none),
              .varDecl p "o" none (I p "off")] ++ dec) }
        let start : List Stmt :=
          [.expr p (.ifE p (.binary p .gt (I p "off") (.field p (I p "b") "len"))
             (.block p [.ret p (some (errE p "Eof"))]) none),
           let as := [arg p (I p "b"), arg p (I p "off"), arg p (startFuel p)]
           .expr p (if tyArgs.isEmpty then .call p recFn as else .tyCall p recFn tyArgs as)]
        let impl := match codecImpl p tr en d.tparams enc [] with
          | .impl i => Decl.impl { i with methods := i.methods.map fun m =>
              if m.name == "decode" then { m with body := .block p start } else m }
          | x => x
        pure [Decl.func fuelled, impl]
      else errAt p s!"`{tr}` cannot be derived; derivable traits are Eq, Ord, Show, Hash, Arbitrary and Codec<F> (SPEC-v3 §3.6)"
  pure ds.flatten

/-- The types whose derived `Eq` is equality (SPEC-v3 §3.4 `Eq.lawful`): non-generic records
and enums deriving `Eq` whose fields are integers, `Bool` or such types (a recursive type is
never added: its own field is not in the set yet), declared in the
entry file (`DataDecl.derivedProofs`), with the types of the package's other files and of `std`
that the fields of those name. Their `Eq` laws are proven in the Lean model by `clever_eq_laws`, from
the model's `Eq.lawful<T>`. Nothing is added unless `Eq` is the
standard one (`Clever/Prelude/ord.clv`: the method `eq` and the laws `reflexive`, `symmetric`,
`transitive`). -/
def lawfulEq (prog : Program) : List String := Id.run do
  let std := prog.decls.any fun
    | .trait t => t.name == "Eq" && t.methods.map (·.name) == ["eq"] &&
      t.laws.map (·.name) == ["reflexive", "symmetric", "transitive"]
    | _ => false
  unless std do return []
  let scalars := ["Bool", "U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128"]
  let cands : List (String × List TypeExpr × DerivedProofs) := prog.decls.filterMap fun
    | .data d =>
      if d.tparams.isEmpty && d.capModel.isNone && d.derives.any (·.2 == "Eq")
          && d.derivedProofs.role != .foreign
      then some (d.name, d.fields.map (·.ty), d.derivedProofs) else none
    | .enum e =>
      if e.tparams.isEmpty && e.derives.any (·.2 == "Eq") && e.derivedProofs.role != .foreign
      then some (e.name, e.variants.flatMap fun v => v.fields.map (·.ty), e.derivedProofs) else none
    | _ => none
  -- the proof about a type unfolds the `eq` of its fields' types: visible in one package, and
  -- `std`'s everywhere
  let visible (pkg x : String) : Bool := cands.any fun (n, _, dp) =>
    n == x && (dp.pkg == pkg || dp.pkg == "std")
  let mut ok : List String := []
  for _ in cands do
    for (n, tys, dp) in cands do
      if ok.contains n then continue
      if tys.all fun
          | .named _ x => scalars.contains x || (ok.contains x && visible dp.pkg x)
          | _ => false then
        ok := ok ++ [n]
  -- the entry file's types and what their proofs use
  let mut used : List String := (cands.filter (·.2.2.role == .own)).map (·.1)
  for _ in cands do
    for (n, tys, _) in cands do
      if used.contains n then
        for t in tys do
          if let .named _ x := t then
            unless used.contains x do used := used ++ [x]
  return ok.filter used.contains

/-- The derived `Eq` impl of a type in `lawfulEq` proves its three laws in the Lean model. -/
private def withEqLaws (lawful : List String) (n : String) : Decl → Decl
  | .impl i =>
    if i.trait == "Eq" && lawful.contains n then
      .impl { i with laws := ["reflexive", "symmetric", "transitive"].map fun l =>
        (i.pos, l, "lean: clever_eq_laws", i.pos) }
    else .impl i
  | d => d

/-- Each declaration that derives traits, with what `run` adds after it (`clever expand
--derive`, SPEC-v3 §3.6). -/
def derivedDecls (prog : Program) : Except String (List (Decl × List Decl)) := do
  let lawful := lawfulEq prog
  let mut out : Array (Decl × List Decl) := #[]
  for d in prog.decls do
    match d with
    | .data dd =>
      unless dd.derives.isEmpty do
        out := out.push (d, (← deriveData dd).map (withEqLaws lawful dd.name))
    | .enum ed =>
      unless ed.derives.isEmpty do
        out := out.push (d, (← deriveEnum ed).map (withEqLaws lawful ed.name))
    | _ => pure ()
  return out.toList

/-- Add the derived impls after each deriving declaration. -/
def run (prog : Program) : Except String Program := do
  let lawful := lawfulEq prog
  let mut out : Array Decl := #[]
  for d in prog.decls do
    out := out.push d
    match d with
    | .data dd =>
      if dd.capModel.isSome && !dd.derives.isEmpty then
        errAt dd.pos s!"a capability class cannot derive traits (it would duplicate a capability, SPEC-v3 §3.6)"
      for i in ← deriveData dd do out := out.push (withEqLaws lawful dd.name i)
    | .enum ed => for i in ← deriveEnum ed do out := out.push (withEqLaws lawful ed.name i)
    | _ => pure ()
  return { prog with decls := out.toList }

end Clever.Core.Derive
