/-!
# Clever.Util.Json — self-contained RFC 8259 JSON without `Lean.*` imports

Drop-in replacement for the subset of `Lean.Data.Json` used by Clever's CLI,
LSP server, GPU reflection, and proof cache/manifest loader. Importing only
`Init` avoids pulling the Lean elaborator (~100 MB, ~25 ms startup) into the
`clever` binary.
-/

namespace Clever.Util

/-- Exact decimal representation of a JSON number (`mantissa * 10^(-exponent)`). -/
structure JsonNumber where
  mantissa : Int
  exponent : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace JsonNumber

def fromNat (n : Nat) : JsonNumber := ⟨n, 0⟩
def fromInt (n : Int) : JsonNumber := ⟨n, 0⟩

instance : OfNat JsonNumber n := ⟨fromNat n⟩
instance : Coe Nat JsonNumber := ⟨fromNat⟩
instance : Coe Int JsonNumber := ⟨fromInt⟩
instance : Neg JsonNumber := ⟨fun j => { j with mantissa := -j.mantissa }⟩

/-- Convert to `Nat` when the number represents a non-negative integer. -/
def toNat? (j : JsonNumber) : Option Nat := Id.run do
  if j.mantissa < 0 then return none
  let mut m := j.mantissa.toNat
  let mut e := j.exponent
  while e > 0 do
    if m % 10 != 0 then return none
    m := m / 10
    e := e - 1
  return some m

/-- Convert to `Int` when the number represents an integer. -/
def toInt? (j : JsonNumber) : Option Int := Id.run do
  let neg := j.mantissa < 0
  let mut m := j.mantissa.natAbs
  let mut e := j.exponent
  while e > 0 do
    if m % 10 != 0 then return none
    m := m / 10
    e := e - 1
  return some (if neg then -(m : Int) else (m : Int))

protected def toString (j : JsonNumber) : String :=
  if j.exponent == 0 then
    ToString.toString j.mantissa
  else
    let sign := if j.mantissa < 0 then "-" else ""
    let digits := ToString.toString j.mantissa.natAbs
    if digits.length <= j.exponent then
      let zeros := String.ofList (List.replicate (j.exponent - digits.length) '0')
      s!"{sign}0.{zeros}{digits}"
    else
      let split := digits.length - j.exponent
      s!"{sign}{digits.take split}.{digits.drop split}"

instance : ToString JsonNumber := ⟨JsonNumber.toString⟩

end JsonNumber

/-- A JSON value. Object entries are kept sorted by key (no duplicate keys). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : JsonNumber)
  | str (s : String)
  | arr (elems : Array Json)
  | obj (kvPairs : Array (String × Json))
  deriving Inhabited, Repr

namespace Json

instance : Coe Bool Json := ⟨Json.bool⟩
instance : Coe Nat Json := ⟨fun n => Json.num (JsonNumber.fromNat n)⟩
instance : Coe Int Json := ⟨fun n => Json.num (JsonNumber.fromInt n)⟩
instance : Coe String Json := ⟨Json.str⟩
instance : Coe JsonNumber Json := ⟨Json.num⟩
instance : OfNat Json n := ⟨Json.num (JsonNumber.fromNat n)⟩

private def objFindIdx? (kvs : Array (String × Json)) (k : String) : Option Nat := Id.run do
  let mut lo : Nat := 0
  let mut hi : Nat := kvs.size
  while lo < hi do
    let mid := lo + (hi - lo) / 2
    match compare kvs[mid]!.1 k with
    | .lt => lo := mid + 1
    | .gt => hi := mid
    | .eq => return some mid
  return none

private def objInsert (kvs : Array (String × Json)) (k : String) (v : Json) : Array (String × Json) := Id.run do
  let mut lo : Nat := 0
  let mut hi : Nat := kvs.size
  while lo < hi do
    let mid := lo + (hi - lo) / 2
    match compare kvs[mid]!.1 k with
    | .lt => lo := mid + 1
    | .gt => hi := mid
    | .eq => return kvs.set! mid (k, v)
  let mut out := Array.mkEmpty (kvs.size + 1)
  for i in [:lo] do out := out.push kvs[i]!
  out := out.push (k, v)
  for i in [lo:kvs.size] do out := out.push kvs[i]!
  return out

/-- Construct a JSON object from key-value pairs (later duplicates overwrite earlier ones). -/
def mkObj (kvs : List (String × Json)) : Json :=
  .obj <| kvs.foldl (fun acc (k, v) => objInsert acc k v) #[]

/-- Insert or replace key `k` in a JSON object; non-objects are returned unchanged. -/
def setObjVal! (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj kvs => .obj (objInsert kvs k v)
  | other => other

def getObjVal? (j : Json) (k : String) : Except String Json :=
  match j with
  | .obj kvs =>
    match objFindIdx? kvs k with
    | some idx => .ok kvs[idx]!.2
    | none => .error s!"property not found: {k}"
  | _ => .error s!"object expected"

def getStr? : Json → Except String String
  | .str s => .ok s
  | _ => .error "string expected"

def getBool? : Json → Except String Bool
  | .bool b => .ok b
  | _ => .error "boolean expected"

def getNat? : Json → Except String Nat
  | .num n =>
    match n.toNat? with
    | some v => .ok v
    | none => .error s!"natural number expected, got {n}"
  | _ => .error "number expected"

def getInt? : Json → Except String Int
  | .num n =>
    match n.toInt? with
    | some v => .ok v
    | none => .error s!"integer expected, got {n}"
  | _ => .error "number expected"

def getArr? : Json → Except String (Array Json)
  | .arr a => .ok a
  | _ => .error "array expected"

/-! ## Serialization -/

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

def escapeString (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    match c with
    | '"' => out := out ++ "\\\""
    | '\\' => out := out ++ "\\\\"
    | '\n' => out := out ++ "\\n"
    | '\r' => out := out ++ "\\r"
    | '\t' => out := out ++ "\\t"
    | c =>
      let n := c.toNat
      if n == 0x08 then out := out ++ "\\b"
      else if n == 0x0c then out := out ++ "\\f"
      else if n < 0x20 then
        out := out ++ "\\u00"
        out := out.push (hexDigit (n / 16))
        out := out.push (hexDigit (n % 16))
      else
        out := out.push c
  return out.push '"'

partial def compress : Json → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .num n => toString n
  | .str s => escapeString s
  | .arr a =>
    let parts := a.toList.map compress
    "[" ++ ",".intercalate parts ++ "]"
  | .obj kvs =>
    let parts := kvs.toList.map fun (k, v) => escapeString k ++ ":" ++ compress v
    "{" ++ ",".intercalate parts ++ "}"

private partial def prettyAux (indent : Nat) : Json → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .num n => toString n
  | .str s => escapeString s
  | .arr a =>
    if a.isEmpty then "[]"
    else
      let pad := String.ofList (List.replicate (indent + 2) ' ')
      let closePad := String.ofList (List.replicate indent ' ')
      let parts := a.toList.map fun v => pad ++ prettyAux (indent + 2) v
      "[\n" ++ ",\n".intercalate parts ++ "\n" ++ closePad ++ "]"
  | .obj kvs =>
    if kvs.isEmpty then "{}"
    else
      let pad := String.ofList (List.replicate (indent + 2) ' ')
      let closePad := String.ofList (List.replicate indent ' ')
      let parts := kvs.toList.map fun (k, v) =>
        pad ++ escapeString k ++ ": " ++ prettyAux (indent + 2) v
      "{\n" ++ ",\n".intercalate parts ++ "\n" ++ closePad ++ "}"

def pretty (j : Json) (_width : Nat := 80) : String :=
  prettyAux 0 j

instance : ToString Json := ⟨compress⟩

/-! ## RFC 8259 Parser -/

private structure PState where
  bytes : ByteArray
  pos : Nat

private abbrev PM := StateT PState (Except String)

private def peek? : PM (Option UInt8) := do
  let s ← get
  if h : s.pos < s.bytes.size then return some s.bytes[s.pos]
  else return none

private def advance : PM Unit :=
  modify fun s => { s with pos := s.pos + 1 }

private def nextByte : PM UInt8 := do
  let s ← get
  if h : s.pos < s.bytes.size then
    set { s with pos := s.pos + 1 }
    return s.bytes[s.pos]
  else
    throw "unexpected end of JSON input"

private def skipWs : PM Unit := do
  let s ← get
  let mut i := s.pos
  let n := s.bytes.size
  while i < n do
    let b := s.bytes[i]!
    if b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d then
      i := i + 1
    else
      break
  set { s with pos := i }

private def expectLit (lit : String) : PM Unit := do
  for b in lit.toUTF8.toList do
    let got ← nextByte
    if got != b then throw s!"expected '{lit}'"

private def hexVal (b : UInt8) : Except String Nat :=
  if b >= 0x30 && b <= 0x39 then .ok (b.toNat - 0x30)
  else if b >= 0x61 && b <= 0x66 then .ok (b.toNat - 0x61 + 10)
  else if b >= 0x41 && b <= 0x46 then .ok (b.toNat - 0x41 + 10)
  else .error "invalid hex digit in \\u escape"

private def parseHex4 : PM Nat := do
  let b0 ← nextByte
  let b1 ← nextByte
  let b2 ← nextByte
  let b3 ← nextByte
  let d0 ← liftM (hexVal b0)
  let d1 ← liftM (hexVal b1)
  let d2 ← liftM (hexVal b2)
  let d3 ← liftM (hexVal b3)
  return (d0 <<< 12) ||| (d1 <<< 8) ||| (d2 <<< 4) ||| d3

private def pushUtf8 (acc : ByteArray) (cp : Nat) : ByteArray :=
  if cp < 0x80 then
    acc.push (UInt8.ofNat cp)
  else if cp < 0x800 then
    (acc.push (UInt8.ofNat (0xC0 ||| (cp >>> 6))))
      |>.push (UInt8.ofNat (0x80 ||| (cp &&& 0x3F)))
  else if cp < 0x10000 then
    ((acc.push (UInt8.ofNat (0xE0 ||| (cp >>> 12))))
      |>.push (UInt8.ofNat (0x80 ||| ((cp >>> 6) &&& 0x3F))))
      |>.push (UInt8.ofNat (0x80 ||| (cp &&& 0x3F)))
  else
    (((acc.push (UInt8.ofNat (0xF0 ||| (cp >>> 18))))
      |>.push (UInt8.ofNat (0x80 ||| ((cp >>> 12) &&& 0x3F))))
      |>.push (UInt8.ofNat (0x80 ||| ((cp >>> 6) &&& 0x3F))))
      |>.push (UInt8.ofNat (0x80 ||| (cp &&& 0x3F)))

private def parseString : PM String := do
  let q ← nextByte
  if q != 0x22 then throw "expected '\"'"
  let mut out : ByteArray := ByteArray.empty
  while true do
    let b ← nextByte
    if b == 0x22 then
      match String.fromUTF8? out with
      | some s => return s
      | none => throw "invalid UTF-8 in JSON string"
    else if b == 0x5c then -- '\\'
      let e ← nextByte
      match e.toNat with
      | 0x22 => out := out.push 0x22 -- \"
      | 0x5c => out := out.push 0x5c -- \\
      | 0x2f => out := out.push 0x2f -- \/
      | 0x62 => out := out.push 0x08 -- \b
      | 0x66 => out := out.push 0x0c -- \f
      | 0x6e => out := out.push 0x0a -- \n
      | 0x72 => out := out.push 0x0d -- \r
      | 0x74 => out := out.push 0x09 -- \t
      | 0x75 => -- \uXXXX
        let u1 ← parseHex4
        if u1 >= 0xD800 && u1 <= 0xDBFF then
          -- high surrogate: must be followed by \uXXXX low surrogate
          let s1 ← nextByte
          let s2 ← nextByte
          if s1 != 0x5c || s2 != 0x75 then throw "expected low surrogate after high surrogate"
          let u2 ← parseHex4
          if u2 < 0xDC00 || u2 > 0xDFFF then throw "invalid low surrogate"
          let cp := 0x10000 + ((u1 - 0xD800) <<< 10) + (u2 - 0xDC00)
          out := pushUtf8 out cp
        else if u1 >= 0xDC00 && u1 <= 0xDFFF then
          throw "unexpected lone low surrogate"
        else
          out := pushUtf8 out u1
      | _ => throw "invalid escape sequence in JSON string"
    else if b < 0x20 then
      throw "unescaped control character in JSON string"
    else
      out := out.push b
  throw "unterminated JSON string"

private def isDigitByte (b : UInt8) : Bool :=
  b >= 0x30 && b <= 0x39

private def parseNumber : PM JsonNumber := do
  let neg ← match ← peek? with
    | some 0x2d => do advance; pure true
    | _ => pure false
  let first ← nextByte
  let mut mantissa : Nat := 0
  if first == 0x30 then -- '0': no leading zeros allowed
    if let some next ← peek? then
      if isDigitByte next then throw "leading zero in JSON number"
  else if first >= 0x31 && first <= 0x39 then
    mantissa := first.toNat - 0x30
    while true do
      match ← peek? with
      | some b =>
        if isDigitByte b then
          advance
          mantissa := mantissa * 10 + (b.toNat - 0x30)
        else break
      | none => break
  else
    throw "expected digit in JSON number"
  let mut fracDigits : Nat := 0
  if (← peek?) == some 0x2e then -- '.'
    advance
    let d ← nextByte
    if !isDigitByte d then throw "expected digit after decimal point"
    mantissa := mantissa * 10 + (d.toNat - 0x30)
    fracDigits := 1
    while true do
      match ← peek? with
      | some b =>
        if isDigitByte b then
          advance
          mantissa := mantissa * 10 + (b.toNat - 0x30)
          fracDigits := fracDigits + 1
        else break
      | none => break
  let mut expSign : Int := 1
  let mut expVal : Nat := 0
  match ← peek? with
  | some 0x65 | some 0x45 => -- 'e' or 'E'
    advance
    match ← peek? with
    | some 0x2b => advance
    | some 0x2d => do advance; expSign := -1
    | _ => pure ()
    let d ← nextByte
    if !isDigitByte d then throw "expected digit in exponent"
    expVal := d.toNat - 0x30
    while true do
      match ← peek? with
      | some b =>
        if isDigitByte b then
          advance
          if expVal < 1000000 then
            expVal := expVal * 10 + (b.toNat - 0x30)
        else break
      | none => break
  | _ => pure ()
  let signedExp : Int := expSign * (expVal : Int) - (fracDigits : Int)
  let signedMantissa : Int := if neg then -(mantissa : Int) else (mantissa : Int)
  if signedExp >= 0 then
    let shift := signedExp.toNat
    if shift > 10000 then throw "exponent too large in JSON number"
    let mut m := signedMantissa
    for _ in [:shift] do m := m * 10
    return { mantissa := m, exponent := 0 }
  else
    return { mantissa := signedMantissa, exponent := (-signedExp).toNat }

private partial def parseValue : PM Json := do
  skipWs
  match ← peek? with
  | none => throw "unexpected end of JSON input"
  | some 0x6e => do expectLit "null"; return .null
  | some 0x74 => do expectLit "true"; return .bool true
  | some 0x66 => do expectLit "false"; return .bool false
  | some 0x22 => return .str (← parseString)
  | some 0x5b => do -- '['
    advance
    skipWs
    if (← peek?) == some 0x5d then
      advance
      return .arr #[]
    let mut elems : Array Json := #[]
    while true do
      elems := elems.push (← parseValue)
      skipWs
      match ← nextByte with
      | 0x2c => pure () -- ','
      | 0x5d => return .arr elems -- ']'
      | _ => throw "expected ',' or ']' in JSON array"
    return .arr elems
  | some 0x7b => do -- '{'
    advance
    skipWs
    if (← peek?) == some 0x7d then
      advance
      return .obj #[]
    let mut kvs : Array (String × Json) := #[]
    while true do
      skipWs
      let k ← parseString
      skipWs
      let colon ← nextByte
      if colon != 0x3a then throw "expected ':' in JSON object"
      let v ← parseValue
      kvs := objInsert kvs k v
      skipWs
      match ← nextByte with
      | 0x2c => pure () -- ','
      | 0x7d => return .obj kvs -- '}'
      | _ => throw "expected ',' or '}' in JSON object"
    return .obj kvs
  | some b =>
    if b == 0x2d || isDigitByte b then
      return .num (← parseNumber)
    else
      throw s!"unexpected byte {b} in JSON"

/-- Parse a complete JSON document (rejects trailing non-whitespace tokens). -/
def parse (s : String) : Except String Json := do
  let bytes := s.toUTF8
  let (v, st) ← (do
    let v ← parseValue
    skipWs
    return v).run { bytes, pos := 0 }
  if st.pos != bytes.size then
    throw s!"trailing characters in JSON at byte {st.pos}"
  return v

end Json

/-! ## `ToJson` and `FromJson` typeclasses -/

class ToJson (α : Type u) where
  toJson : α → Json

export ToJson (toJson)

instance : ToJson Json := ⟨id⟩
instance : ToJson Bool := ⟨Json.bool⟩
instance : ToJson Nat := ⟨fun n => Json.num (JsonNumber.fromNat n)⟩
instance : ToJson Int := ⟨fun n => Json.num (JsonNumber.fromInt n)⟩
instance : ToJson String := ⟨Json.str⟩
instance : ToJson JsonNumber := ⟨Json.num⟩

instance [ToJson α] : ToJson (Option α) where
  toJson
    | none => .null
    | some a => toJson a

instance [ToJson α] : ToJson (Array α) where
  toJson a := .arr (a.map toJson)

instance [ToJson α] : ToJson (List α) where
  toJson l := .arr (l.toArray.map toJson)

class FromJson (α : Type u) where
  fromJson? : Json → Except String α

export FromJson (fromJson?)

instance : FromJson Json := ⟨.ok⟩
instance : FromJson Bool := ⟨Json.getBool?⟩
instance : FromJson Nat := ⟨Json.getNat?⟩
instance : FromJson Int := ⟨Json.getInt?⟩
instance : FromJson String := ⟨Json.getStr?⟩

instance [FromJson α] : FromJson (Array α) where
  fromJson? j := do
    let a ← j.getArr?
    a.mapM fromJson?

instance [FromJson α] : FromJson (List α) where
  fromJson? j := do
    let a ← j.getArr?
    return (← a.mapM fromJson?).toList

instance [FromJson α] : FromJson (Option α) where
  fromJson?
    | .null => .ok none
    | j => some <$> fromJson? j

def Json.getObjValAs? (j : Json) (α : Type) [FromJson α] (k : String) : Except String α := do
  fromJson? (← j.getObjVal? k)

end Clever.Util

/-- Allow modules inside `namespace Clever.*` that previously inherited `Lean.Json` transitively
from `Clever.Proof.Cache` (`open Lean (Json)`) to resolve `Json` without importing `Lean.Data.Json`,
and without colliding with `_root_.Lean.Json` when `Lean.*` is imported in proof-only modules. -/
abbrev Clever.Lean.Json := Clever.Util.Json
abbrev Clever.Lean.Json.null := Clever.Util.Json.null
abbrev Clever.Lean.Json.bool := Clever.Util.Json.bool
abbrev Clever.Lean.Json.num := Clever.Util.Json.num
abbrev Clever.Lean.Json.str := Clever.Util.Json.str
abbrev Clever.Lean.Json.arr := Clever.Util.Json.arr
abbrev Clever.Lean.Json.obj := Clever.Util.Json.obj
abbrev Clever.Lean.Json.mkObj := Clever.Util.Json.mkObj
abbrev Clever.Lean.Json.parse := Clever.Util.Json.parse

