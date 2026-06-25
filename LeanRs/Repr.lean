import Lean
/-!
`RustRepr` — derive the Rust-side representation descriptor from a Lean inductive.

The descriptor is the contract the reflective Rust interpreter consumes. We
introspect a type's constructors and classify each relevant field per the
reference manual's rules, then emit it as JSON (one encoding of the contract).
-/
open Lean Meta Elab

namespace RustRepr

/-- `{"uint": n}` — an unboxed integer scalar field of `n` bytes. -/
private def uintJ (n : Nat) : Json := Json.mkObj [("uint", toJson n)]

/-- If `n` is an *enum inductive* — at least 2 constructors, each with no fields —
    return its unboxed scalar width in bytes (`uint8`/`16`/`32`); else `none`. Such
    a type is represented unboxed *even as a constructor field*, so a field of this
    type is a scalar, not an object. -/
def enumWidth? (n : Name) : MetaM (Option Nat) := do
  let some (.inductInfo ival) := (← getEnv).find? n | return none
  if ival.ctors.length < 2 then return none
  for c in ival.ctors do
    if (← getConstInfoCtor c).numFields != 0 then return none  -- a ctor with fields ⇒ not an enum
  let k := ival.ctors.length
  return some (if k ≤ 256 then 1 else if k ≤ 65536 then 2 else 4)

/-- Classify a constructor field's type into the descriptor's `FieldRepr` JSON.
    Trivial wrappers are resolved to their underlying scalar (`Int64`→u8×8,
    `Char`→u32, `ISize`→`USize`); everything non-scalar is an `object` field
    tagged with the field's type name so the interpreter can recurse. -/
def fieldReprJson (fieldType : Expr) : MetaM Json := do
  let ft ← whnf fieldType
  match ft.getAppFn.constName? with
  | some ``UInt8  => return uintJ 1
  | some ``UInt16 => return uintJ 2
  | some ``UInt32 => return uintJ 4
  | some ``UInt64 => return uintJ 8
  | some ``Int8   => return uintJ 1
  | some ``Int16  => return uintJ 2
  | some ``Int32  => return uintJ 4
  | some ``Int64  => return uintJ 8
  | some ``USize  => return Json.str "usize"
  | some ``ISize  => return Json.str "usize"
  | some ``Char   => return uintJ 4
  | some ``Bool   => return uintJ 1
  | some ``Float  => return Json.str "float"
  | some n        =>
    -- A user enum inductive (e.g. `Test`) is unboxed as a scalar field, not boxed.
    if let some w ← enumWidth? n then
      return uintJ w
    else
      return Json.mkObj [("object", Json.str n.toString)]
  | none          => throwError "RustRepr: cannot represent field type {fieldType}"

/-- The descriptor for one constructor: its short name and its relevant fields, in
    declaration order (irrelevant proof/type fields are erased). -/
def ctorReprJson (ctorName : Name) (numParams : Nat) : MetaM Json := do
  let cval ← getConstInfoCtor ctorName
  forallTelescopeReducing cval.type fun args _ => do
    let mut fields := #[]
    for f in args.extract numParams args.size do
      if (← Meta.isProof f) then continue        -- proof field: erased
      let ft ← inferType f
      if ft.isSort then continue                 -- type field: erased
      fields := fields.push (← fieldReprJson ft)
    return Json.mkObj [("name", Json.str ctorName.getString!), ("fields", Json.arr fields)]

/-- The descriptor for an inductive type: its constructors indexed by `cidx`. -/
def typeReprJson (typeName : Name) : MetaM Json := do
  let ival ← getConstInfoInduct typeName
  let ctors ← ival.ctors.toArray.mapM (ctorReprJson · ival.numParams)
  return Json.mkObj [("name", Json.str typeName.toString), ("ctors", Json.arr ctors)]

/-- The schema (array of type descriptors) for a single type. -/
def schemaJson (typeName : Name) : MetaM Json :=
  return Json.arr #[← typeReprJson typeName]

end RustRepr

/-- `#derive_repr T` prints `T`'s representation descriptor as JSON. -/
elab "#derive_repr " id:ident : command =>
  Elab.Command.liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo id
    logInfo (← RustRepr.schemaJson name).compress

open Lean Elab Command in
/-- `#derive_repr_def T` compiles `T`'s descriptor into a string constant `T.repr`,
    so the reflective Rust interpreter can be handed it at runtime. -/
elab "#derive_repr_def " id:ident : command => do
  let (name, json) ← liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo id
    return (name, (← RustRepr.schemaJson name).compress)
  let defId := mkIdent (name ++ `repr)
  elabCommand (← `(def $defId : String := $(quote json)))

