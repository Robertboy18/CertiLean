/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Verdict.JoinShaped
import CertiLean.Tactic.Certify.Verdict.Routes

/-!
# The input and readiness of phase S in the certification decision

Blocks of `certifyRecordedCostingWithRoots` (`Tactic.Certify.Verdict`) for the body that `selectBody`
selects (`BodySelection`), each over the values of the decision that it reads:

* `fragmentExpr` and `objectFragmentExpr`: the expressions of the fragment of the plain route and
  of the fragment of the object-tag route;
* `inputClosing`: the name of the closing theorem that the docstring of the input
  `f.certified.input` cites;
* `readyClaim`: the statement, the proof and the docstring of the readiness theorem
  `f.certified.ready` of the route of the body, and the readiness parts that explain a failed kernel
  check (`falseReadinessParts`).

It is meta code and states no theorem itself.
-/

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta
open CertiLean.EndToEnd

/-- The expression of the fragment `fragment` of the plain route. -/
def fragmentExpr : Fragment → Expr
  | .return => mkConst ``Fragment.return
  | .straightLine => mkConst ``Fragment.straightLine
  | .casesLine => mkConst ``Fragment.casesLine

/-- The expression of the fragment `objectFragment` of the object-tag route. -/
def objectFragmentExpr : ObjectFragment → Expr
  | .tag => mkConst ``ObjectFragment.tag
  | .field => mkConst ``ObjectFragment.field

/-- The name of the closing theorem of the route of the body `selection` that
the docstring of its input cites: the counted wrapper closing (`Wrapper.Candidate.countedClosing`)
of a counted shaped callee of the wrapper candidate `wrapper?` outside the object-tag route
(`object`), and otherwise the theorem under `Closing.Input` of the object-tag route, of the shaped
route (at the shaped candidate `shaped?`, by its counted members, the members of the body's module
(`members`), its field reads, its counted field reads, its counted body and its scalar reads), of
the wrapper route, of the join routes (with `joinDataHeader`, the join route with projections at
the header with the data rows;
`joinShapedCalls`, the join route with object `cases` and call `let`s, `JoinShaped.claimName`),
of the line route, of the callee route, or `refines`. -/
def inputClosing (selection : BodySelection) (object joinDataHeader joinShapedCalls members : Bool)
    (shaped? : Option Shaped.Candidate) (wrapper? : Option Wrapper.Candidate) : String :=
  let code := selection.code
  let line := selection.line
  let callee := selection.callee
  let fragmentText := selection.fragmentText
  let joins := fragmentText == "joins"
  let joinSteps := fragmentText == "joinSteps"
  let joinCalls := fragmentText == "joinCalls"
  let joinShaped := fragmentText == "joinShaped"
  if !object && wrapper?.any (·.shaped.counted) then
    (wrapper?.map Wrapper.Candidate.countedClosing).getD ""
  else "EndToEnd.Closing.Input." ++ (if object then "objectRefines"
    else if shaped?.isSome then
      if shaped?.any (·.countedMembers) then
        "scalarShapedCallRefinesWith_of_memberCalls"
      else if members then
        if shaped?.any (·.scalarReads) then
          "scalarShapedModuleCallRefines_of_validateScalarShaped"
        else "shapedModuleCallRefines_of_validateShaped"
      else if shaped?.any (·.field) then
        "fieldShapedCallRefines_of_validateFieldShaped"
      else if shaped?.any (·.countedReads) then
        "countedScalarShapedCallRefines_of_validateCountedScalarShaped"
      else if shaped?.any (·.counted) then
        "countedShapedCallRefines_of_validateCountedShaped"
      else if shaped?.any (·.scalarReads) then
        "scalarShapedCallRefines_of_validateScalarShaped"
      else "shapedCallRefines_of_validateShaped"
    else if wrapper?.any (·.top) then "scalarShapedCallRefines_of_memberCalls"
    else if wrapper?.isSome then "wrapperCallRefines"
    else if joins then "JoinsReady.refines"
    else if joinCalls then
      if joinDataHeader then ScalarPrefix.claimName code
      else "CalleeEntryReady.joinCallsRefine_profile"
    else if joinSteps then "JoinStepsReady.callRefines_unfiltered"
    else if joinShapedCalls then JoinShaped.claimName code
    else if joinShaped then "JoinShapedReady.shapedCallRefines"
    else if line then "LineCalleeReady.callRefines"
    else if callee then "CalleeReady.callRefines" else "refines")

/-- The readiness theorem `f.certified.ready` of the body `selection` of `f` (`ns` is `f.certified`),
whose input is `inputE`: its statement, its proof, its docstring and the parts of its check that
`falseReadinessParts` names when the kernel rejects it. The proof is the kernel's reduction of the
check of the route to `true` on the input with the evaluation's identifiers computed from character
lists (`evaluationBits`, with the equation `evaluationBitsEq`): `Closing.Input.objectCheck` on the
object-tag route (`object`), and otherwise, by the route that S selects, the check of the line
route, of the line route after partial applications, of the callee route, the entry check of the
join route with call `let`s (also for `joinShapedCalls`, the join route with object `cases` and
call `let`s), the check of the join route with object `cases` at the shape context `ns ++ shapes`
(`joinShapedReady`), of the join route with steps, of the join route, or of the plain route at its
fragment. -/
def readyClaim (f ns : Name) (selection : BodySelection) (object joinShapedCalls : Bool)
    (inputE evaluationBits evaluationBitsEq : Expr) : Expr × Expr × String × List (Name × String) :=
  let line := selection.line
  let papLine := selection.papLine
  let callee := selection.callee
  let fragment := selection.fragment
  let fragmentText := selection.fragmentText
  let joins := fragmentText == "joins"
  let joinSteps := fragmentText == "joinSteps"
  let joinCalls := fragmentText == "joinCalls"
  let joinShaped := fragmentText == "joinShaped"
  let objectText := objectFragmentText selection.objectFragment
  let fragmentE := fragmentExpr fragment
  let objectFragmentE := objectFragmentExpr selection.objectFragment
  if object then
    (mkApp2 (mkConst ``Closing.Input.ObjectReady) inputE objectFragmentE,
      mkAppN (mkConst ``Closing.Input.of_objectCheck_of_evaluation_eq)
        #[inputE, objectFragmentE, evaluationBits, evaluationBitsEq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)],
      s!"The body of `{f}` is ready for the fragment `{objectText}` of the object-tag \
        closing theorem (`Closing.Input.ObjectReady`), from the kernel's reduction of \
        `Closing.Input.objectCheck` to `true` on the input with the evaluation's \
        identifiers computed from character lists.", objectReadinessParts)
  else if line then
    (mkApp (mkConst ``Closing.Input.LineCalleeReady) inputE,
      mkAppN (mkConst ``Closing.Input.of_lineCalleeCheck_of_evaluation_eq)
        #[inputE, evaluationBits, evaluationBitsEq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)],
      s!"The body of `{f}` is ready for the line route of the validator \
        (`Closing.Input.LineCalleeReady`): its parameters are scalars of the rows or objects \
        and its body is of the line route (`Closing.LineReady`) with the globals \
        `Closing.lineGlobals`, from the kernel's reduction of \
        `Closing.Input.lineCalleeCheck` to `true` on the input with the evaluation's \
        identifiers computed from character lists.", calleeReadinessParts)
  else if papLine then
    (mkApp (mkConst ``Closing.Input.PapLineCalleeReady) inputE,
      mkAppN (mkConst ``Closing.Input.of_papLineCalleeCheck_of_evaluation_eq)
        #[inputE, evaluationBits, evaluationBitsEq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)],
      s!"The body of `{f}` is ready for the line route of the validator after partial \
        applications (`Closing.Input.PapLineCalleeReady`): its parameters are scalars of the \
        rows or objects and its body is of the line route after increments and partial \
        applications (`Closing.PapLineReady`), or a tree of `cases` blocks whose leaves are such \
        bodies (`Closing.PapCasesReady`), with the globals `Closing.lineGlobals`, from the \
        kernel's reduction of `Closing.Input.papLineCalleeCheck` to `true` on the input with \
        the evaluation's identifiers computed from character lists.", calleeReadinessParts)
  else if callee then
    (mkApp (mkConst ``Closing.Input.CalleeReady) inputE,
      mkAppN (mkConst ``Closing.Input.of_calleeCheck_of_evaluation_eq)
        #[inputE, evaluationBits, evaluationBitsEq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)],
      s!"The body of `{f}` is ready for the validator route of the closing theorem \
        (`Closing.Input.CalleeReady`): its parameters are scalars of the rows or objects and \
        its body is of the fragment `casesLine` after increments, field projections, `UInt32` \
        unboxes, partial applications and constructors (`Closing.ProjectedLineReady`), from \
        the kernel's \
        reduction of `Closing.Input.calleeCheck` to `true` on the input with the evaluation's \
        identifiers computed from character lists.", calleeReadinessParts)
  else if joinCalls || joinShapedCalls then
    (mkApp (mkConst ``Closing.Input.CalleeEntryReady) inputE,
      mkAppN (mkConst ``Closing.Input.of_joinCallsEntryCheck_of_evaluation_eq)
        #[inputE, evaluationBits, evaluationBitsEq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)],
      s!"The declaration of `{f}` has the entry facts of the join route with call `let`s \
        (`Closing.Input.CalleeEntryReady`): it has a body, it is an active function of the \
        emitter context, its parameters are scalars of the rows or objects and its names are \
        distinct, from the kernel's reduction of `Closing.Input.joinCallsEntryCheck` to \
        `true` on the input with the evaluation's identifiers computed from character \
        lists.", joinCallsReadinessParts)
  else if joinShaped then
    Verdict.joinShapedReady f (ns ++ `shapes) inputE evaluationBits evaluationBitsEq
  else if joinSteps then
    (mkApp (mkConst ``Closing.Input.JoinStepsReady) inputE,
      mkAppN (mkConst ``Closing.Input.of_joinStepsCheck_of_evaluation_eq)
        #[inputE, evaluationBits, evaluationBitsEq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)],
      s!"The body of `{f}` is ready for the join route with steps of the closing theorem \
        (`Closing.Input.JoinStepsReady`): it declares join points, `JoinBodyReady.check` \
        accepts it with no leaf and the `let` step check `JoinLetStep.check`, it passes \
        `Closing.joinLexicalCheck`, and its parameters are \
        scalars of the rows or objects, from the kernel's reduction of \
        `Closing.Input.joinStepsCheck` to `true` on the input with the evaluation's \
        identifiers computed from character lists.", joinStepsReadinessParts)
  else if joins then
    (mkApp (mkConst ``Closing.Input.JoinsReady) inputE,
      mkAppN (mkConst ``Closing.Input.of_joinsCheck_of_evaluation_eq)
        #[inputE, evaluationBits, evaluationBitsEq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)],
      s!"The body of `{f}` is ready for the join route of the closing theorem \
        (`Closing.Input.JoinsReady`): it declares join points, `JoinBodyReady.check` accepts \
        it with no leaf and it passes `Closing.joinLexicalCheck`, from the kernel's reduction of \
        `Closing.Input.joinsCheck` to `true` on the input with the evaluation's identifiers \
        computed from character lists.", joinsReadinessParts)
  else
    (mkApp2 (mkConst ``Closing.Input.Ready) inputE fragmentE,
      mkAppN (mkConst ``Closing.Input.of_check_of_evaluation_eq)
        #[inputE, fragmentE, evaluationBits, evaluationBitsEq,
          mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)],
      s!"The body of `{f}` is ready for the fragment `{fragment.text}` of the closing \
        theorem (`Closing.Input.Ready`), from the kernel's reduction of \
        `Closing.Input.check` to `true` on the input with the evaluation's identifiers \
        computed from character lists.", readinessParts)

end CertiLean.Tactic.Certify.Verdict
