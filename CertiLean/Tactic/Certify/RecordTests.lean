/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.RecordCalls
public import CertiLean.Tactic.Certify.Fresh
public import CertiLean.Tactic.Certify.PatternTests
import all CertiLean.Tactic.Certify.PatternTests
import all CertiLean.Tactic.Certify.SiblingTests
import all CertiLean.Tactic.Certify.ScalarPath

/-! # Select an object result using a stored enumeration

Rebuild the source constructor at each value of the stored field.
Select alternatives of the scalar parameters in their original order.
The resulting object expression uses the shared constructor and field
decoders. Its entire path is checked against the actual entry code.
-/

public meta section
namespace CertiLean.Tactic.Certify.RecordTests
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.Source.Claim
open Lean.Elab.Term (TermElabM)

private def load? (x : FVarId) : Code .impure → Option Nat
  | .let l (.cases c) => do
    let .sproj _ off y := l.value | none
    guard (x == y && c.discr == l.fvarId)
    return off
  | _ => none

private def candidate (x : FVarId) (body : Code .impure) : Bool :=
  match body with
  | .cases c => c.discr == x && c.alts.any (fun a => (load? x a.getCode).isSome)
  | _ => (load? x body).isSome

private def enumValues (dom : Expr) (k : Expr → UInt8 → TermElabM Expr) : TermElabM Expr :=
  SiblingTests.constructors dom fun ctor tag v => do
    unless (← getConstInfoCtor ctor).numFields == 0 && tag < 256 do
      throwError "expected a byte enumeration"
    k v tag.toUInt8

/-- Split the byte in its source telescope, preserving any dependencies
on earlier fields. An arm with no load needs only the constructor tag. -/
private def patterns (dom : Expr) (x : FVarId) (body : Code .impure)
    (k : Name → Expr → Array Expr → Option (Nat × UInt8) → Code .impure → TermElabM Expr) :
    TermElabM Expr :=
  SiblingTests.constructors dom fun ctor tag head => do
    let arm ← match body with
      | .cases c => do
        let some arm := selectAlt? tag c.alts.toList | throwError "missing constructor arm"
        pure arm
      | _ =>
        do
          let ind ← getConstInfoInduct (← getConstInfoCtor ctor).induct
          unless ind.ctors.length == 1 do throwError "expected a record"
          pure body
    let some off := load? x arm
      | return ← forallTelescope (← inferType head) fun fields _ => do
          mkLambdaFVars fields (← k ctor (mkAppN head fields) fields none arm)
    let data ← ScalarPath.fieldLayout ctor (some (← Construction.inputLayout ctor))
    let some j := data.fieldInfo.findIdx? (fun field => match field with
      | .scalar 1 i _ => i == off
      | _ => false)
      | throwError "missing byte at offset {off}"
    let .let _ (.cases c) := arm | throwError "missing field switch"
    forallBoundedTelescope (← inferType head) (some j) fun front tail => do
      let .forallE _ inner _ _ := tail | throwError "missing source field"
      mkLambdaFVars front (← enumValues inner fun field byte => do
        let some selected := selectAlt? byte.toNat c.alts.toList | throwError "missing byte arm"
        let stem := mkAppN head (front.push field)
        forallTelescope (← inferType stem) fun rest _ => do
          mkLambdaFVars rest (← k ctor (mkAppN stem rest) (front.push field ++ rest)
            (some (off, byte)) selected))

private partial def choose (values : List (FVarId × UInt8)) : Code .impure → Option (Code .impure)
  | .cases c => do
    let tag ← values.lookup c.discr
    choose values (← selectAlt? tag.toNat c.alts.toList)
  | code => some code

private partial def scalars (ps : List (Param .impure)) (f : Expr) (xs : Array Expr)
    (values : Array (FVarId × UInt8))
    (k : Array Expr → List (FVarId × UInt8) → TermElabM Expr) : TermElabM Expr := do
  let p :: ps := ps | return ← k xs values.toList
  let .forallE _ dom _ _ ← inferType (mkAppN f xs) | throwError "missing scalar argument"
  enumValues dom fun v byte => scalars ps f (xs.push v) (values.push (p.fvarId, byte)) k

/-- Reuse the input grouping and retain checks from fresh construction.
Only the root is allowed to carry non-object fields. -/
private def children (view : Expr) : MetaM Expr := do
  match view.getAppFnArgs with
  | (``FieldLayout.Root.record, #[_, fields, _, _]) => return fields
  | (``FieldLayout.Root.full, #[root]) =>
    match root.getAppFnArgs with
    | (``Dispatch.parentRoot, #[_, fields, _]) => return fields
    | (``Dispatch.taggedRoot, _) => mkListLit (mkConst ``RootImage) []
    | _ => throwError "unknown complete input"
  | _ => throwError "missing constructor view"

private def generate (spec : Name) (d : Decl .impure) (view : Construction.Body) :
    TermElabM Expr := do
  let ns := spec ++ `certified
  let id := mkCIdent (ns ++ `input)
  let input := mkConst (ns ++ `input)
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) input)
  let ctx := mkConst (ns ++ `shapes)
  let x ← elabClosed (ns ++ `total) (← `(($id).declaration.params[0]!))
  let ps ← elabClosed (ns ++ `total) (← `(($id).declaration.params.toList.tail))
  let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  let .forallE _ dom _ _ ← inferType f | throwError "missing input object"
  let p :: rest := d.params.toList | throwError "missing parameter"
  let fuel := mkRawNatLit view.fuel
  patterns dom p.fvarId view.code fun ctor arg fields data arm => do
    let known ← Construction.alternative 0 ctor fields
    scalars rest f #[arg] #[] fun xs selected => do
      let some body := choose selected arm | throwError "unexpected discriminator"
      let some (tree, heap) := view.output? body true | throwError "unsupported object expression"
      let (_, sig) ← Construction.signature ns d.params xs
      let values := toExpr (selected.map Prod.snd)
      let result := mkAppN f xs
      let type ← inferType result
      let some u := (← getLevel type).dec | throwError "expected source data"
      Construction.withInputs Fresh.withArgument d.params xs tree.paths heap
          (known? := some known) (views := true) fun vs roots => do
        let out ← Fresh.represent tree vs result none
        let image ← mkAppM ``ObjectArgument.image #[out]
        let root ← checkedRecord (mkApp3 (mkConst ``RecordTest.Root.mk)
          (SiblingTests.infoExpr known.info) (← children roots[0]!) (toExpr data))
          (·.isAppOf ``CtorReady)
        let frame ← checkedRecord (mkAppN (mkConst ``RecordTest.Frame.mk)
          #[input, ctx, root, values, x, ps])
        let locals := mkApp3 (mkConst ``RecordTest.locals) x ps values
        let goal := mkApp5 (mkConst ``RecordTest.check) root image fuel locals (mkConst (ns ++ `code))
        let proof ← dischargeChecks goal (fun t =>
          t.isAppOf ``RecordTest.check || t.isAppOf ``RecordTest.typed)
        return mkAppN (mkConst ``RecordTest.total [u])
          #[input, graph, ctx, mkConst (ns ++ `inline_closure), mkConst (ns ++ `refines),
            root, values, x, ps, frame, sig, type, result, out, result, ← mkEqRefl result, fuel, proof]

/-- Direct branch tables with counted constructor allocation or retention. -/
def total (spec : Name) (d : Decl .impure) (recording : Recording) (result : Certified) :
    DecisionM Certified := do
  if result.total?.isSome || result.fragment != "shaped" then return result
  let p :: rest := d.params.toList | return result
  unless EmitC.Direct.isObjectType p.type && !p.type.isVoid &&
      rest.all (fun q => !EmitC.Direct.isObjectType q.type) do return result
  let .code body := d.value | return result
  unless candidate p.fvarId body && EmitC.Direct.isObjectType d.type do return result
  let some view := Construction.body? recording d | return result
  let inputs := TotalRepresentation.recordFields :: rest.map fun _ => TotalRepresentation.scalar
  withObjectTotal spec result "recordTestTotal"
      { runtime := .headerDispatcher, inputs, output := .retainedTree } do
    let claim := mkConst (spec ++ `certified.refines)
    unless (← inferType claim).isAppOf
        ``CertiLean.CompCert.V318.Concrete.Runtime.CountedScalarShapedCallRefines do
      throwError "expected a counted scalar-shaped call"
    let proof ← generate spec d view
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"The selected branch of {spec} returns its represented object in final memory. \
        Each unchecked retain needs an allocated child image."

end CertiLean.Tactic.Certify.RecordTests
