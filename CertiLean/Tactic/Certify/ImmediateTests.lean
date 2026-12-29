/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.ImmediateTest
public import CertiLean.Tactic.Certify.Fresh
public import CertiLean.Tactic.Certify.SiblingTests
public import CertiLean.Tactic.Certify.FieldSwitch
import all CertiLean.Tactic.Certify.TagCases
import all CertiLean.Tactic.Certify.SiblingTests

/-! # Decode immediate results of an object switch

Use natural readback for bounded naturals and the checked constructor
decoder for nullary alternatives. A branch returning its input must
receive the actual tagged immediate, including when other alternatives
are allocated objects with scalar fields.
-/

public meta section
namespace CertiLean.Tactic.Certify.ImmediateTests
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd CertiLean.Source.Claim
open Lean.Elab.Term (TermElabM)

private def simple (x : FVarId) : Code .impure → Bool
  | .return y => x == y
  | .let l (.return y) =>
    l.fvarId == y && match l.value with
      | .lit (.nat _) => true
      | .ctor info args => info.isScalar && args.isEmpty
      | _ => false
  | _ => false

/-- The path is stronger on a self return, since knowing the header tag
of a pointer cannot establish that the pointer is an immediate. -/
private def output (c : CtorInfo) (result : Expr) (branch : Code .impure) :
    TermElabM (Expr × Expr × Expr) := do
  let tag := mkApp (mkConst ``ProjectTest.Path.last) (SiblingTests.infoExpr c)
  let pack (info : CtorInfo) := Fresh.represent (.node info #[]) [] result none
  match branch with
  | .return _ =>
    unless c.isScalar && c.cidx < 256 do throwError "expected an immediate input"
    let byte := mkApp (mkConst ``ProjectTest.Path.byte) (toExpr c.cidx.toUInt8)
    return (byte, result, ← pack c)
  | .let l _ =>
    match l.value with
    | .lit (.nat n) =>
      let value := mkRawNatLit n
      let bound := mkApp (mkConst ``Runtime.smallNatBound) (mkConst ``RuntimeLimits.lean64)
      let small ← mkDecideProof (← mkAppM ``LT.lt #[value, bound])
      return (tag, value, mkApp2 (mkConst ``Dispatch.natOutput) value small)
    | .ctor info _ => return (tag, result, ← pack info)
    | _ => throwError "expected a nullary constructor or natural literal"
  | _ => throwError "unexpected immediate branch"

private def generate (signature : ScalarPath.CheckSignature)
    (normalize : Expr → Expr → Expr → TermElabM Expr)
    (spec : Name) (d : Decl .impure) (c : Cases .impure) : TermElabM Expr := do
  let ns := spec ++ `certified
  let name := ns ++ `total
  let id := mkCIdent (ns ++ `input)
  let input := mkConst (ns ++ `input)
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) input)
  let inline := mkConst (ns ++ `inline_closure)
  let runs ← normalize input inline (mkConst (ns ++ `refines))
  let (``CertiLean.CompCert.V318.Concrete.Runtime.ScalarShapedCallRefines,
      #[_, _, _, _, ctx, fields, members, _, _, _]) := (← inferType runs).getAppFnArgs
    | throwError "expected a shaped refinement"
  let ps ← elabClosed name (← `(($id).declaration.params.toList.dropLast))
  let last ← elabClosed name (← `(($id).declaration.params.back!))
  let params ← elabClosed name (← `(($id).declaration.params.toList))
  let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  forallBoundedTelescope (← inferType f) (some (d.params.size - 1)) fun before tail => do
    let .forallE _ dom _ _ := tail | throwError "missing source argument"
    let (mask, sig) ← signature ns d.params before
    let slots ← mkAppM ``List.dropLast #[mask]
    let idle ← mkAppM ``Field.Ignored #[ctx, fields, ps]
    let frame := mkAppN (mkConst ``Field.Frame.mk)
      #[input, ctx, fields, ps, last, slots, ← mkEqRefl params,
        ← mkEqRefl (mkRawNatLit before.size), ← mkEqRefl (mkConst ``Bool.false),
        sig, ← dischargeChecks idle (·.isAppOf ``Field.Ignored)]
    mkLambdaFVars before (← SiblingTests.constructors dom fun ctor tag head => do
      let info := (← TagCases.layout c ctor tag).ctorInfo
      let some branch := selectAlt? tag c.alts.toList | throwError "missing alternative"
      forallTelescope (← inferType head) fun xs _ => do
        let result := mkAppN f (before.push (mkAppN head xs))
        let (path, value, out) ← output info result branch
        let type ← inferType result
        let some u := (← getLevel type).dec | throwError "expected source data"
        let image ← mkAppM ``ObjectArgument.image #[out]
        let expected ← mkEqRefl (← mkAppM ``Option.some #[image])
        mkLambdaFVars xs (mkAppN (mkConst ``ImmediateTest.total [u])
          #[input, graph, ctx, fields, inline, members, runs, ps, last, slots, frame,
            type, value, out, result, ← mkEqRefl value, path, ← mkEqRefl (mkConst ``Bool.true),
            expected]))

/-- Check literal, nullary and immediate self returns of a shaped switch. -/
def total (signature : ScalarPath.CheckSignature)
    (normalize : Expr → Expr → Expr → TermElabM Expr) (spec : Name) (d : Decl .impure)
    (result : Certified) : DecisionM Certified := do
  if result.total?.isSome || result.fragment != "shaped" then return result
  let .code (.cases c) := d.value | return result
  let some last := d.params.back? | return result
  unless c.discr == last.fvarId && EmitC.Direct.isObjectType d.type &&
      EmitC.Direct.isObjectType last.type && !last.type.isVoid &&
      c.alts.all (fun a => simple c.discr a.getCode) do return result
  let pre := d.params.toList.dropLast.filterMap fun p =>
    if p.type.isConstOf ``lcErased then none else some TotalRepresentation.ignored
  withObjectTotal spec result "immediateTestTotal"
      { runtime := .headerDispatcher, inputs := pre ++ [.shapedTests], output := .retainedTree } do
    let proof ← generate signature normalize spec d c
    addTheorem (spec ++ `certified.total) (← inferType proof) proof
      s!"The switch in {spec} returns the selected immediate. A branch returning its input \
        requires the actual tagged word."

end CertiLean.Tactic.Certify.ImmediateTests
