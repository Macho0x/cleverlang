import Clever.Core.Mono
import Clever.Core.MapGen

/-!
# Clever.Core.Strings — `String` after elaboration (SPEC-v3 §2.2, §2.7; owner `bytes`)

`String` is the value class `String(val utf8: Bytes) requires isUtf8(utf8)`: Elab types
it `Ty.str`, so a `String` is never a `Bytes` (no indexing, no growth, no `==` with a
`Bytes`), checks the invariant where a `String` is made from bytes (`String(b)`,
`String.fromUtf8(b)`) and knows that literals and templates are valid by construction.
Once the program is elaborated the class is erased: `erase` replaces `Ty.str` by `Bytes`
(`Ty.buf u8`) everywhere, so Ownership, Moves, Lower, every backend and the Lean model see
an ordinary owned `Bytes` with its moves, drops and copy-on-write. Only the host interface
needs to know: a function whose signature mentions `String` keeps the original in
`Func.hostSig`, which `clever run`, the harnesses and the Lean model's `run` use to read
and render the value as a JSON string (§0.8 F7).
-/

namespace Clever.Core.Strings

/-- `Ty.str` replaced by `Bytes`, inside any type. -/
partial def eraseTy : Ty → Ty
  -- a wide map (SPEC-v3 §2.13) is its record
  | .adt "std$Map" [k, v] =>
    -- an ordered map (§2.2) is its record too
    if MapGen.ordKey (MapGen.tyText k) then .record (MapGen.ordRec (MapGen.tyText k) (some (MapGen.tyText v)))
    else if MapGen.wide (MapGen.tyText v) then .record (MapGen.wideRec (toString k) (MapGen.tyText v))
    else .buf .u8
  | .adt "std$Set" [k] =>
    if MapGen.ordKey (MapGen.tyText k) then .record (MapGen.ordRec (MapGen.tyText k) none)
    else .buf .u8
  | .str | .adt "std$Set" _ => .buf .u8
  | .array e n => .array (eraseTy e) n
  | .slice e => .slice (eraseTy e)
  | .tuple ts => .tuple (ts.map eraseTy)
  | .adt n as => .adt n (as.map eraseTy)
  | .buf e => .buf (eraseTy e)
  | t => t

/-- `Map` and `Set` replaced by what they are in memory, inside any type. `String` stays: a
field's type tells the host interface how to render it, and its layout is that of `Bytes`. -/
partial def eraseMaps : Ty → Ty
  | t@(.adt "std$Map" [_, _]) | t@(.adt "std$Set" [_]) => eraseTy t
  | .array e n => .array (eraseMaps e) n
  | .slice e => .slice (eraseMaps e)
  | .tuple ts => .tuple (ts.map eraseMaps)
  | .adt n as => .adt n (as.map eraseMaps)
  | .buf e => .buf (eraseMaps e)
  | t => t

def eraseData (d : DataDef) : DataDef :=
  let field := fun (f : FieldDef) => { f with ty := eraseMaps f.ty }
  { d with
    fields := d.fields.map field
    variants := d.variants.map fun v => { v with fields := v.fields.map field } }

/-- Does the type mention `String`? -/
partial def hasStr : Ty → Bool
  | .str | .adt "std$Map" _ | .adt "std$Set" _ => true
  | .array e _ | .slice e | .buf e => hasStr e
  | .tuple ts | .adt _ ts => ts.any hasStr
  | _ => false

def eraseFunc (f : Func) : Func :=
  let sig := f.params.map (·.ty)
  let f' := Mono.mapFunc eraseTy id f
  if sig.any hasStr || hasStr f.ret then
    { f' with hostSig := some (sig, f.ret) }
  else f'

/-- The program with `String` erased to `Bytes` (see the module comment). -/
def erase (p : Program) : Program :=
  { p with
    datas := p.datas.map eraseData
    funcs := p.funcs.map eraseFunc
    generics := p.generics.map eraseFunc
    ctFuncs := p.ctFuncs.map fun (n, f) => (n, eraseFunc f)
    consts := p.consts.map fun c => { c with ty := eraseTy c.ty, init := Mono.mapExpr eraseTy id c.init }
    laws := p.laws.map fun l => { l with
      params := l.params.map fun q => { q with ty := eraseTy q.ty }
      hostParams := if l.params.any (hasStr ·.ty) then some (l.params.map (·.ty)) else none
      claim := Mono.mapExpr eraseTy id l.claim }
    instances := p.instances.map fun (i, g, ts) => (i, g, ts.map eraseTy) }

end Clever.Core.Strings
