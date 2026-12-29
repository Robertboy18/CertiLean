/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Construction
public import CertiLean.Tactic.Certify.Route.WrittenResult

/-! # Generate readback proofs for mixed constructors -/

public meta section
namespace CertiLean.Tactic.Certify.WrittenRoute
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.Source.Claim
open Lean.Elab.Term (TermElabM)

/-- Prepared objects occur in physical slot order. The proof checks
the entire preparation and the actual scalar selected by the store. -/
structure Plan where
  info : CtorInfo
  children : Array Construction.Tree

private def Plan.paths (p : Plan) := p.children.toList.flatMap Construction.Tree.paths

private def read (locals : List (FVarId × Construction.Tree)) (args : Array (Arg .impure)) :
    Option (Array Construction.Tree) :=
  args.mapM fun a => do
    let .fvar x := a | none
    locals.lookup x

private def planAt (locals : List (FVarId × Construction.Tree)) : Code .impure → Option Plan
  | .let d (.sset x n 0 _ _ (.return r)) => do
    let .ctor c args := d.value | none
    guard (x == d.fvarId && r == x && c.size == n && c.usize == 0 && c.ssize > 0 && c.ssize < 8)
    return ⟨c, ← read locals args⟩
  | .let d next => do
    match d.value with
    | .ctor c args =>
      guard (c.usize == 0 && c.ssize == 0)
      planAt ((d.fvarId, .node c (← read locals args)) :: locals) next
    | .lit _ => planAt (locals.filter fun p => p.1 != d.fvarId) next
    | _ => none
  | _ => none

def plan? (decl : Decl .impure) : Option Plan := do
  let .code code := decl.value | none
  let inputs := decl.params.toList.zipIdx.map fun (p, i) =>
    (p.fvarId, Construction.Tree.argument {index := i})
  planAt inputs.reverse code

private def scalarSlot (type : Expr) : MetaM Expr := do
  if ← isDefEq type (mkConst ``UInt8) then return mkConst ``Written.Slot.u8
  if ← isDefEq type (mkConst ``UInt16) then return mkConst ``Written.Slot.u16
  if ← isDefEq type (mkConst ``UInt32) then return mkConst ``Written.Slot.u32
  if ← isDefEq type (mkConst ``Bool) then return mkConst ``Written.Slot.bool
  let some kind ← LeanScalar.ofType? type | throwError "no scalar decoder for {type}"
  withLocalDeclD `x type fun x => do
    let encoded := kind.encode x
    let base ← match encoded.getAppFn.constName? with
      | some ``CertiLean.Runtime.Scalar.uint8 => pure (mkConst ``Written.Slot.u8)
      | some ``CertiLean.Runtime.Scalar.uint16 => pure (mkConst ``Written.Slot.u16)
      | some ``CertiLean.Runtime.Scalar.uint32 => pure (mkConst ``Written.Slot.u32)
      | _ => throwError "unsupported scalar width"
    mkAppM ``Written.Slot.convert #[base, ← mkLambdaFVars #[x] encoded.appArg!, ← kind.injective]

/-- Select source operands for the recursive field decoders. The packer
separately checks every field and the source constructor equality. -/
private partial def terms (c : CtorInfo) (value : Expr) : MetaM (Array Expr × Expr) := do
  let body ← whnf value
  let some name := body.getAppFn.constName? | throwError "missing source constructor"
  let ctor ← getConstInfoCtor name
  let args := body.getAppArgs
  let field := fun j => do
    let some x := args[ctor.numParams + j]? | throwError "missing field in {body}"
    pure x
  if name != c.name then
    let wrapper ← hasTrivialStructure? ctor.induct
    let some removed := wrapper <|> (← hasTrivialImpureStructure? ctor.induct)
      | throwError "expected {c.name}, found {name}"
    return ← terms c (← field removed.fieldIdx)
  let objects ← (Array.range c.size).mapM fun i => do
    field (← Construction.objectSlot name i).2
  let layout ← getCtorLayout name
  let some j := layout.fieldInfo.findIdx? fun
      | .scalar _ 0 _ => true
      | _ => false
    | throwError "missing scalar in {name}"
  return (objects, ← field j)

/-- Recover source order from the compiler layout. A removed wrapper may
have a single represented field plus proof fields. No erased data is
supplied by the source expression. -/
private partial def rebuild (align : Expr → Expr → MetaM Expr) (c : CtorInfo)
    (value : Expr) (objects : Array Expr) (word : Expr) : MetaM Expr := do
  let body ← whnf value
  let some name := body.getAppFn.constName? | throwError "missing source constructor"
  let ctor ← getConstInfoCtor name
  let args := body.getAppArgs
  let mut app := mkAppN body.getAppFn (args.extract 0 ctor.numParams)
  if name != c.name then
    let wrapper ← hasTrivialStructure? ctor.induct
    let some removed := wrapper <|> (← hasTrivialImpureStructure? ctor.induct)
      | throwError "expected {c.name}, found {name}"
    for j in [:ctor.numFields] do
      let .forallE _ type _ _ ← inferType app | throwError "expected wrapper field"
      let field := args[ctor.numParams + j]!
      if removed.fieldIdx == j then
        app := mkApp app (← rebuild align c field objects word)
      else if ← isProp type then app := mkApp app field
      else throwError "erased data field of {name}"
    return app
  let layout ← getCtorLayout name
  unless c.cidx == ctor.cidx && layout.ctorInfo.size == objects.size &&
      layout.ctorInfo.usize == 0 && layout.ctorInfo.ssize == c.ssize do
    throwError "different constructor layouts"
  let mut seen := false
  for field in layout.fieldInfo, j in [:ctor.numFields] do
    let .forallE _ type _ _ ← inferType app | throwError "expected constructor field"
    match field with
    | .object i _ => app := mkApp app (← align objects[i]! type)
    | .scalar size 0 _ =>
      unless !seen && size == c.ssize do throwError "expected a single scalar"
      app := mkApp app (← align word type)
      seen := true
    | .erased =>
      unless ← isProp type do throwError "erased data field of {name}"
      app := mkApp app args[ctor.numParams + j]!
    | _ => throwError "unsupported field of {name}"
  unless seen do throwError "missing scalar field"
  return app

private def pack (align : Expr → Expr → MetaM Expr) (plan : Plan)
    (value fields scalarType : Expr) : MetaM Expr := do
  withLocalDeclD `objects (← inferType fields).appArg! fun data =>
    withLocalDeclD `scalar scalarType fun word => do
      let mut objects := #[]
      let mut rest := data
      for _ in plan.children do
        objects := objects.push (← mkAppM ``Prod.fst #[rest])
        rest ← mkAppM ``Prod.snd #[rest]
      mkLambdaFVars #[data, word] (← rebuild align plan.info value objects word)

/-- Nested constructors use the ordinary object decoder. -/
abbrev Decoder := Construction.Tree → List (Construction.Path × Expr) → Expr → Option Expr → MetaM Expr

/-- Reuse the checked entry, including the header and full scalar signature. -/
private def proof (decode : Decoder) (align : Expr → Expr → MetaM Expr) (plan : Plan)
    (ns : Name) (vs : List (Construction.Path × Expr)) (inputs : Array Expr)
    (mask sig value : Expr) : MetaM Expr := do
  let input := mkConst (ns ++ `input)
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) input)
  let header ← mkEqRefl (mkApp (mkConst ``Closing.Input.header) input)
  let roots ← mkListLit (mkConst ``RootImage) inputs.toList
  let (objects, scalar) ← terms plan.info value
  unless objects.size == plan.children.size do throwError "unexpected number of stored fields"
  let mut fields := mkConst ``ConstructorFields.nil
  for (child, term) in (plan.children.zip objects).reverse do
    let v ← decode child vs term none
    fields ← mkAppM ``ConstructorFields.cons #[v, fields]
  let s ← inferType scalar
  let slot ← scalarSlot s
  let rebuild ← pack align plan value fields s
  let decl := mkApp (mkConst ``Closing.Input.declaration) input
  let params ← mkAppM ``Array.toList #[← mkAppM ``Signature.params
    #[← mkAppM ``Decl.toSignature #[decl]]]
  let code := mkApp (mkConst ``Closing.Input.code) input
  let split := mkApp (mkConst ``Written.splitSite) code
  let ds ← mkAppM ``Prod.fst #[split]
  let loc ← mkAppM ``Prod.snd #[split]
  let tag := mkRawNatLit plan.info.cidx
  let images ← mkAppM ``ConstructorFields.images #[fields]
  let encoded ← mkAppM ``Written.Slot.scalar #[slot, scalar]
  let size ← mkAppM ``Written.Slot.size #[slot]
  let checks ← checkedRecord (mkAppN (mkConst ``Written.Chain.mk)
    #[params, mask, roots, code, ds, loc, tag, images, encoded, size])
  let a := (← inferType fields).appArg!
  let b ← inferType value
  let some u := (← getLevel a).dec | throwError "expected field tuple"
  let some v := (← getLevel s).dec | throwError "expected scalar type"
  let some w := (← getLevel b).dec | throwError "expected constructor result"
  return mkAppN (mkConst ``Written.totalChain [u, v, w])
    #[input, mkConst (ns ++ `ready), header, graph, mask, sig, roots,
      ← mkEqRefl (mkRawNatLit inputs.size), ds, loc, tag, a, s, b, fields, slot,
      scalar, rebuild, value, ← mkEqRefl value, checks]

def total (represent : Construction.RepresentField) (decode : Decoder)
    (align : Expr → Expr → MetaM Expr)
    (spec : Name) (d : Decl .impure) (plan : Plan) (result : Certified) : DecisionM Certified := do
  let ns := spec ++ `certified
  unless (← getEnv).contains (ns ++ `ready) do return result
  let inputs := d.params.toList.filterMap fun p =>
    if p.type.isConstOf ``lcErased || p.type.isVoid then none
    else if EmitC.Direct.isObjectType p.type then some TotalRepresentation.retainedTree
    else some TotalRepresentation.scalar
  withObjectTotal spec result "writtenTotal"
    {runtime := .dispatcher, inputs, output := .constructor} do
      let info ← getConstInfo spec
      let f := mkConst spec (info.levelParams.map Level.param)
      let term ← forallBoundedTelescope (← inferType f) (some d.params.size) fun xs _ => do
        unless xs.size == d.params.size do throwError "the source and entry arities differ"
        let (mask, sig) ← Construction.signature ns d.params xs
        let p ← Construction.withInputs represent d.params xs plan.paths [] fun vs roots =>
          proof decode align plan ns vs roots mask sig (mkAppN f xs)
        mkLambdaFVars xs (← instantiateMVars p)
      addTheorem (ns ++ `total) (← inferType term) term
        s!"Every represented call terminates. Reading the object fields and the scalar bytes \
          from the returned constructor in final memory yields the Lean result of {spec}."

end CertiLean.Tactic.Certify.WrittenRoute
