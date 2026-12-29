/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Route.FieldSwitch
public import CertiLean.Tactic.Certify.ScalarPath
import all CertiLean.Tactic.Certify.ScalarPath

/-! # Recover a switched field in its source telescope -/

public meta section
namespace CertiLean.Tactic.Certify.ScalarPath
open Lean Meta Elab Compiler.LCNF CertiLean.EndToEnd
open Lean.Elab.Term (TermElabM)

/-- Follow an uninterrupted chain rooted at the parameter, including the
zero-step path. Each return has a literal check in the kernel. -/
private def switchPath? (x : FVarId) : Code .impure → Option (List Nat × FVarId)
  | .let l tail => do
    let .oproj slot y := l.value | none
    guard (x == y)
    let (rest, discr) ← switchPath? l.fvarId tail
    return (slot :: rest, discr)
  | .cases c => do
    guard (x == c.discr && c.alts.all fun alt => match alt.getCode with
      | .let l (.return _) => (l.value matches .lit _)
      | _ => false)
    return ([], x)
  | _ => none

/-- The target tag is selected by the source constructor index. Keep the
entire source telescope when rebuilding each enclosing record. -/
private def tagCases (branches : Branches) (ctx discr : Expr) (dom : Expr)
    (slots : List Nat) (k : Expr → Expr → Expr → TermElabM Expr) : TermElabM Expr := do
  match slots with
  | [] =>
    branches dom fun ctor _ value => do
      let tag := mkRawNatLit (← getConstInfoCtor ctor).cidx
      let layout ← mkAppM ``Field.shapeAt #[ctx, discr, tag]
      let info ← mkAppM ``Field.layoutInfo #[layout]
      let ready ← mkAppM ``CtorReady #[mkConst ``RuntimeLimits.lean64, info]
      let ok ← mkDecideProof (← unfoldDefinition ready)
      let path := mkApp (mkConst ``Field.Path.tag) layout
      let fits := mkApp3 (mkConst ``Field.Fits.tag) (mkRawNatLit 0) layout ok
      k value path fits
  | slot :: rest =>
    let choose : CtorFieldInfo → Bool
      | .object j _ => j == slot
      | _ => false
    withField (α := Expr × Expr) dom choose (fun c type done => do
      let info := mkApp5 (mkConst ``CtorInfo.mk) (toExpr c.name)
        (mkRawNatLit c.cidx) (mkRawNatLit c.size) (mkRawNatLit c.usize) (mkRawNatLit c.ssize)
      let ready ← mkAppM ``CtorReady #[mkConst ``RuntimeLimits.lean64, info]
      let ok ← mkDecideProof (← unfoldDefinition ready)
      let j := mkRawNatLit slot
      let bound ← mkDecideProof (← mkAppM ``LT.lt #[j, mkRawNatLit c.size])
      tagCases branches ctx discr type rest fun v path fits =>
        done v (mkApp3 (mkConst ``Field.Path.step) info j path,
          mkAppN (mkConst ``Field.Fits.step) #[mkRawNatLit 0, info, j, path, ok, bound, fits]))
      fun x child => k x child.1 child.2

/-- Reuse the object projection route's scalar and pointer signature check. -/
abbrev CheckSignature := Name → Array (Param .impure) → Array Expr → TermElabM (Expr × Expr)

private def makeSwitch (branches : Branches) (signature : CheckSignature) (spec : Name)
    (d : Decl .impure) (slots : List Nat) (discr : FVarId) : TermElabM Expr := do
  let ns := spec ++ `certified
  let name := ns ++ `total
  let id := mkCIdent (ns ++ `input)
  let input := mkConst (ns ++ `input)
  let graph ← checkedRecord (mkApp (mkConst ``Mixed.Closed.mk) input)
  let ctx := mkConst (ns ++ `shapes)
  let inline := mkConst (ns ++ `inline_closure)
  let refines := mkConst (ns ++ `refines)
  let runs := if slots.isEmpty then
      mkApp4 (mkConst ``Field.withoutClaims) input ctx inline refines
    else refines
  let claims := (← inferType runs).getAppArgs[5]!
  let preceding ← elabClosed name (← `(($id).declaration.params.toList.dropLast))
  let last ← elabClosed name (← `(($id).declaration.params.back!))
  let x ← mkAppM ``Param.fvarId #[last]
  let disc := mkApp (mkConst ``FVarId.mk) (toExpr discr.name)
  let (``Option.some, #[_, shape]) := (← whnf (mkApp ctx disc)).getAppFnArgs
    | throwError "missing constructor shape"
  let check (goal : Expr) := dischargeChecks goal fun e =>
    e.isAppOf ``Field.Ignored || e.isAppOf ``Field.Required || e.isAppOf ``Field.Probe
  let f := mkConst spec ((← getConstInfo spec).levelParams.map Level.param)
  forallBoundedTelescope (← inferType f) (some (d.params.size - 1)) fun before type => do
    let .forallE _ dom body _ := type | throwError "missing argument"
    let (mask, sig) ← signature ns d.params before
    let initial ← mkAppM ``List.dropLast #[mask]
    let params ← elabClosed name (← `(($id).declaration.params.toList))
    let frame := mkAppN (mkConst ``Field.Frame.mk)
      #[input, ctx, claims, preceding, last, initial,
        ← mkEqRefl params, ← mkEqRefl (mkRawNatLit before.size), ← mkEqRefl (mkConst ``Bool.false),
        sig, ← check (← mkAppM ``Field.Ignored #[ctx, claims, preceding])]
    mkLambdaFVars before (← tagCases branches ctx disc dom slots fun v path fits => do
      let type := body.instantiate1 v
      let scalar ← resultScalar type
      let enc ← withLocalDeclD `r type fun r => mkLambdaFVars #[r] (scalar.encode r)
      let result := mkAppN f (before.push v)
      let required ← mkAppM ``Field.Required #[ctx, claims, x, shape, path]
      let probe ← mkAppM ``Field.Probe #[shape, scalar.encode result, path, x, mkConst (ns ++ `code)]
      return mkAppN (mkConst ``Field.switchTotal)
        #[input, graph, ctx, claims, inline, runs, preceding, last, initial, frame, type, enc,
          ← scalar.injective, result, path, fits, shape, ← check required, ← check probe])

/-- A switch with arbitrary ignored arguments or at a projected object.
Keep an existing result and leave other shapes to the remaining routes. -/
def fieldSwitch (branches : Branches) (signature : CheckSignature)
    (spec : Name) (d : Decl .impure) (result : Certified) : DecisionM Certified := do
  if result.total?.isSome || result.fragment != "shaped" then return result
  let some last := d.params.back? | return result
  unless EmitC.Direct.isObjectType last.type && !last.type.isVoid do return result
  let .code code := d.value | return result
  let some (slots, discr) := switchPath? last.fvarId code | return result
  if slots.isEmpty && d.params.size == 1 then return result
  let env ← getEnv
  let ns := spec ++ `certified
  unless env.contains (ns ++ `shapes) && env.contains (ns ++ `inline_closure) do return result
  let pre := d.params.toList.dropLast.filterMap fun p =>
    if p.type.isConstOf ``lcErased then none else some TotalRepresentation.ignored
  let final := if slots.isEmpty then TotalRepresentation.discriminant else .fieldSwitch
  withObjectTotal spec result "fieldSwitchTotal"
    { runtime := .headerDispatcher, output := .scalar, inputs := pre ++ [final] } do
    let proof ← makeSwitch branches signature spec d slots discr
    addTheorem (ns ++ `total) (← inferType proof) proof
      s!"Every represented call terminates with the scalar result of {spec}."

end CertiLean.Tactic.Certify.ScalarPath
