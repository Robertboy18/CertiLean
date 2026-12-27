/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.Simulation.Concrete.Body.Scalar.FreeRun

public import CertiLean.EndToEnd.Closing.Join.ShapedReads
public import CertiLean.Tactic.Certify.Join.Data
public import CertiLean.Tactic.Certify.Join.Shaped

/-!
# The shaped join route with call `let`s in the tactic

The terms of the closing theorem `Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked`
for `certilean`, at a profile, a list of links and a call table of the inline-closure
header (`JoinData.profileE` and the links and call table of the join route with projections):

* `callsBodyE`: the body facts `Closing.Input.JoinShapedCallsBody.of_check_of_evaluation_eq` at
  the kernel's evaluation of `Closing.Input.joinShapedCallsBodyWith`;
* `callsClaim`: the claim `ShapedCallRefines` of the route and its proof, or with field reads the
  claim `ScalarShapedCallRefines` of `Closing.Input.CalleeEntryReady.joinShapedReadsRefines_header`;
* `callsBody`: the body facts of `callsBodyE` at the profile of the declaration's globals, those
  of the closing theorem;
* `reads`, `claimName`, `noClaimsE`: whether a body has field reads, the name of its closing
  theorem, and the claim context with no claims.
-/

public meta section

namespace CertiLean.Tactic.Certify.JoinShaped

open Lean Meta
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The body facts `Closing.Input.JoinShapedCallsBody inputE shapesE letCheckE` and their proof
`Closing.Input.JoinShapedCallsBody.of_check_of_evaluation_eq` at the evaluation `evaluationBits`
with the proof `evaluationBitsEq` that it is the input's, whose check
`Closing.Input.joinShapedCallsBodyWith` the kernel evaluates to `true` (`Eq.refl true`). -/
def callsBodyE (inputE shapesE letCheckE evaluationBits evaluationBitsEq : Expr) : Expr × Expr :=
  (mkApp3 (mkConst ``Closing.Input.JoinShapedCallsBody) inputE shapesE letCheckE,
    mkAppN (mkConst ``Closing.Input.JoinShapedCallsBody.of_check_of_evaluation_eq)
      #[inputE, shapesE, letCheckE, evaluationBits, evaluationBitsEq,
        mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)])

/-- The claim of the route with call `let`s and its proof: `ShapedCallRefines` at
`Closing.Input.headerProgram inputE inlineE`, the runtime `Closing.Input.headerRuntime`, the
projection identifiers of the generated-main inline header and the primitives
`Source.Model.prims`, at the shape context `shapesE`, of the input's function, declaration and
body, from `Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked` at the entry readiness
`readyE`, the links `linksE` with their proof `linkedE`, the call table `moduleE` and the body
facts `bodyE` (the proof of `callsBodyE`). At a claim context `claims?` = `some claimsE` (a body
with field reads), the claim `ScalarShapedCallRefines` at `claimsE` of
`Closing.Input.CalleeEntryReady.joinShapedReadsRefines_header` at the same terms. -/
def callsClaim (inputE inlineE shapesE readyE linksE linkedE moduleE bodyE : Expr)
    (claims? : Option Expr := none) : MetaM (Expr × Expr) := do
  let terms := #[inputE, shapesE, readyE, inlineE, linksE, linkedE, moduleE, bodyE]
  let value := match claims? with
    | some claimsE => mkAppN
        (mkConst ``Closing.Input.CalleeEntryReady.joinShapedReadsRefines_header) (terms.push claimsE)
    | none => mkAppN (mkConst ``Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked) terms
  return (← inferType value, value)

/-- The body facts of the route with call `let`s at the input `inputE` evaluated with the
inline-closure header (`inlineE`), the shape context `shapesE`, the evaluation `evaluationBits`
with the proof `evaluationBitsEq` that it is the input's and the call table `moduleE`, as their
type and their proof: those of `callsBodyE` at the `let` check `JoinData.checkE` of the profile
`JoinData.profileE` at the globals `GlobalInfo.ofDecls [input.declaration]`, the call table and
the declarations `[input.declaration]`, the body facts that
`Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked` takes. With `reads`, the `let` check
takes a `let` of that check or a field read of `ScalarPrefix.readCheck`, the body facts that
`Closing.Input.CalleeEntryReady.joinShapedReadsRefines_header` takes. -/
def callsBody (inputE inlineE shapesE evaluationBits evaluationBitsEq moduleE : Expr)
    (reads : Bool := false) : MetaM (Expr × Expr) := do
  let declarationE := mkApp (mkConst ``Closing.Input.declaration) inputE
  let declarationsE ← mkListLit (← inferType declarationE) [declarationE]
  let profileE ← JoinData.profileE inputE inlineE
    (mkApp (mkConst ``CertiLean.GlobalInfo.ofDecls) declarationsE)
  let checkE ← JoinData.checkE inputE profileE moduleE declarationsE
  let checkE ← if !reads then pure checkE else
    withLocalDeclD `declaration (← whnf (← inferType checkE)).bindingDomain! fun declaration =>
      mkLambdaFVars #[declaration] (mkApp2 (mkConst ``or) (mkApp checkE declaration)
        (mkApp (mkConst ``ScalarPrefix.readCheck) declaration))
  return callsBodyE inputE shapesE checkE evaluationBits evaluationBitsEq

/-- Whether the body `code` has a scalar or `usize` field read (`.sproj`, `.uproj`), whose route
claims `ScalarShapedCallRefines` (`callsClaim` at a claim context). -/
def reads (code : Lean.Compiler.LCNF.Code .impure) : Bool :=
  !letsAll (fun declaration => !(declaration.value matches .sproj .. | .uproj ..)) code

/-- The claim context with no claims, `fun _ => []`. -/
def noClaimsE : MetaM Expr := do
  let claimType := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
    (mkConst ``CertiLean.Simulation.Concrete.Heap.ObjectShape)
  withLocalDeclD `localId (mkConst ``FVarId) fun localId =>
    mkLambdaFVars #[localId] (mkApp (mkConst ``List.nil [0]) claimType)

/-- The name of the closing theorem of the route for the body `code`. -/
def claimName (code : Lean.Compiler.LCNF.Code .impure) : String :=
  if reads code then "CalleeEntryReady.joinShapedReadsRefines_header"
  else "CalleeEntryReady.joinShapedDataRefines_linked"

end CertiLean.Tactic.Certify.JoinShaped
