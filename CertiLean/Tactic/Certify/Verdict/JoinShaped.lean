/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Decision
public import CertiLean.Tactic.Certify.Join.Fields
public import CertiLean.Tactic.Certify.Join.ShapedCalls
public import CertiLean.Tactic.Certify.Statics

/-!
# The join route with object `cases` on parameters in the certification decision

Blocks of `certifyRecordedCostingWithRoots` (`Tactic.Certify.Verdict`) for a body that `selectBody`
gives the fragment `joinShaped`, a candidate of the join route with object `cases` on parameters
(`JoinShaped.candidate?`), each over the values of the decision that it reads:

* `addInlineClosure`: the theorem `f.certified.inline_closure` that the input is evaluated with the
  inline-closure header (also that of the join route with projections);
* `joinShapedShapes`: the definition `f.certified.shapes`, the shape context of the candidate's
  claims and of its field claims (`JoinFields.shapesE`);
* `joinShapedReady`: the statement, the proof and the docstring of `f.certified.ready`
  (`JoinShaped.readyE`, `Closing.Input.JoinShapedReady`) and the readiness parts that explain a
  failed kernel check;
* `joinShapedRefines`: the theorem `f.certified.refines`, `ShapedCallRefines` at the inline-closure
  header (`JoinShaped.claim`);
* `joinShapedCalls`: whether the body has call `let`s (full applications), or projection or unbox
  `let`s outside the covered route with reset blocks, which only the route with call `let`s takes
  (`Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked`);
* `joinShapedCallsRefines`: the theorem `f.certified.refines` of that route, `ShapedCallRefines` at
  the inline-closure header with the calls of the functions of `lean.h` with a header row
  (`JoinShaped.callsClaim`).

It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta
open CertiLean.EndToEnd

/-- The theorem `ns ++ inline_closure` that the input `inputE` (the constant `ns ++ input`) of `f`
is evaluated with the inline-closure header (`Closing.Input.inlineClosure inputE = true`, by
`rfl`), and the constant of that theorem. -/
def addInlineClosure (f ns : Name) (inputE : Expr) : DecisionM Expr :=
  inPhase "I (instantiation)" do
    let inlineName := ns ++ `inline_closure
    discard <| addTheorem inlineName
      (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) inputE) (mkConst ``Bool.true))
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      s!"The input `{ns ++ `input}` of `{f}` is evaluated with the inline-closure header \
        (`Config.lp64InlineClosure`)."
    return mkConst inlineName

/-- The definition `ns ++ shapes`, the shape context of the claims `claims?` of the candidate of
the route for `f` and of its field claims `fields` (`JoinFields.shapesE`, with the docstring
`JoinFields.shapesDoc`); a rejection in S when there are none. -/
def joinShapedShapes (f ns : Name)
    (claims? : Option (List (FVarId × Name × List Lean.Compiler.LCNF.CtorInfo)))
    (fields : List (FVarId × CertiLean.Simulation.Concrete.Heap.ObjectShape) := []) :
    DecisionM Unit := do
  let some claims := claims? | reject "S (selection)" "joinShaped: the route has no claims"
  inPhase "S (selection)" do
    addDefinition (ns ++ `shapes) (mkConst ``CertiLean.Simulation.Concrete.Heap.ShapeContext)
      (← JoinFields.shapesE claims fields) (JoinFields.shapesDoc f (ns ++ `code) claims fields)

/-- The readiness of the body of `f` for the route at the shape context `shapesName`: its
statement `Closing.Input.JoinShapedReady inputE shapesName` and its proof (`JoinShaped.readyE` at
the evaluation `evaluationBits` with its proof `evaluationBitsEq`), its docstring, and the parts of
`Closing.Input.joinShapedCheck` that read the input alone (`joinShapedReadinessParts`). -/
def joinShapedReady (f shapesName : Name) (inputE evaluationBits evaluationBitsEq : Expr) :
    Expr × Expr × String × List (Name × String) :=
  let (type, value) := JoinShaped.readyE inputE (mkConst shapesName) evaluationBits
    evaluationBitsEq
  (type, value,
    s!"The body of `{f}` is ready for the join route with object `cases` on parameters \
      (`Closing.Input.JoinShapedReady`) at the shape context `{shapesName}`: it declares join \
      points, `JoinBodyReady.checkWith` accepts it at the heap-shape tests of `{shapesName}` \
      with no call `let`, no leaf and no other `let` step, it passes `Closing.joinLexicalCheck`, \
      and its parameters are scalars of the rows or objects. \
      The kernel checks `Closing.Input.joinShapedCheck` for this input.",
    joinShapedReadinessParts)

/-- The theorem `ns ++ refines` of the route for `f`, whose input `inputE` is evaluated with the
inline-closure header and is not filtered (`unfit` is false; a rejection in S otherwise), at the
shape context `ns ++ shapes` and the readiness `ns ++ ready`, for the declaration `declaration`:
it adds `ns ++ inline_closure` (`addInlineClosure`) and `ns ++ refines`, the `ShapedCallRefines`
of `JoinShaped.claim`; the kernel's cost of `refines` and the names it adds. -/
def joinShapedRefines (f ns declaration : Name) (inputE : Expr) (unfit : Bool) :
    DecisionM (KernelCost × List Name) := do
  if unfit then
    reject "S (selection)" s!"joinShaped: the join route with object `cases` on parameters \
      states its claim for an input that is not filtered and has the inline closure \
      (`Closing.Input.JoinShapedReady.shapedCallRefines`)"
  let inlineE ← addInlineClosure f ns inputE
  let shapesName := ns ++ `shapes
  let kernel ← inPhase "I (instantiation)" do
    let (type, value) ← JoinShaped.claim inputE inlineE (mkConst shapesName)
      (mkConst (ns ++ `ready))
    addTheorem (ns ++ `refines) type value
      s!"The Clight function of `{f}` in the program of its input at the inline-closure header \
        refines the impure LCNF body `{ns ++ `code}` of the declaration `{declaration}`, which \
        declares join points, in the model of the closed calls of the declaration over the \
        top-half primitives (`ShapedCallRefines`), from arguments of the parameter types with the \
        parameter shapes of `{shapesName}`: every \
        terminating run of the body is a `ClightCallRun` of the function whose result has the \
        generated type of the declaration's result type."
  return (kernel, [inlineE.constName!, ns ++ `refines])

/-- Whether the route with call `let`s takes the body `code`: `code` has a call `let` (a full
application `.fap`, in a join point body or an alternative too), or, when the covered route with
reset blocks does not take it (`covered` is false), a projection, unbox or field read `let`
(`.oproj`, `.unbox`, `.sproj`, `.uproj`). The route's check `Closing.joinShapedBodyCheck` takes
none of these `let`s; the route with call `let`s takes those of `joinStepCheck` at the call table,
and its claim is `Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked`, or with field
reads `Closing.Input.CalleeEntryReady.joinShapedReadsRefines_header` (`JoinShaped.reads`). -/
def joinShapedCalls (code : Lean.Compiler.LCNF.Code .impure) (covered : Bool) : Bool :=
  !letsAll (fun declaration => !(declaration.value matches .fap ..)) code ||
    !covered && !letsAll (fun declaration =>
      !(declaration.value matches .oproj .. | .unbox _ | .sproj .. | .uproj ..)) code

/-- Reject the shaped join route when the header table is the only remaining
source of call targets and it cannot supply every callee. -/
def rejectUntargeted (f : Name) (untargeted : List Name) : DecisionM Unit := do
  unless untargeted.isEmpty do
    reject "S (selection)" s!"joinShaped: the body of {f} calls {untargeted}, for which the call \
      table of the join route with object `cases` on parameters has no target: its targets are \
      the functions of `lean.h` with a header row"

/-- The theorem `ns ++ refines` of the route with call `let`s for `f`, whose input `inputE` is
evaluated with the inline-closure header and is not filtered (`unfit` is false), at the shape
context `ns ++ shapes` and the entry readiness `ns ++ ready` (`Closing.Input.CalleeEntryReady`),
for the declaration `declaration` with the body `code`: a rejection in S when `unfit` holds or the
body calls a function that no header of `headers` names (`Calls.untargetedCallees`); otherwise it
adds `ns ++ inline_closure` (`addInlineClosure`) and `ns ++ refines`, the `ShapedCallRefines` of
`JoinShaped.callsClaim` at the links `ns ++ links` of `headers` (none when `headers` is empty)
with their proof from `linkedE` (`Calls.externLinked`), the call table
`BodyModule.ofTargets` of the header targets over the lookup of the links, and the body facts of
`JoinShaped.callsBody` at the evaluation `evaluationBits` with its proof `evaluationBitsEq`; for a
body with field reads (`JoinShaped.reads`), the `ScalarShapedCallRefines` at the claim context
with no claims of the same terms with the field reads in the `let` check; the kernel's cost of
`refines` and the names it adds. -/
def joinShapedCallsRefines (f ns declaration : Name) (inputE : Expr)
    (code : Lean.Compiler.LCNF.Code .impure) (headers : List Calls.HeaderNode)
    (linkedE evaluationBits evaluationBitsEq : Expr) (unfit : Bool) :
    DecisionM (KernelCost × List Name) := do
  if unfit then
    reject "S (selection)" s!"joinShaped: the join route with object `cases` on parameters and \
      call `let`s states its claim for an input that is not filtered and has the inline closure \
      (`Closing.Input.CalleeEntryReady.joinShapedDataRefines_linked`)"
  let untargeted := Calls.untargetedCallees headers code
  rejectUntargeted f untargeted
  let inlineE ← addInlineClosure f ns inputE
  let shapesName := ns ++ `shapes
  let kernel ← inPhase "I (instantiation)" do
    let linksE := if headers.isEmpty then mkApp (mkConst ``List.nil [0]) Calls.linkType
      else mkConst (ns ++ `links)
    let linkedE := if headers.isEmpty then Calls.externLinksNil
      else Calls.externLinked headers linksE linkedE
    let programE := JoinData.programE inputE inlineE
    let functionsE ← Statics.linkedFunctionsExpr linksE
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    let targetsE ← mkListLit
      (mkApp2 (mkConst ``CompCert.V318.Concrete.Runtime.CallTarget) programE functionsE)
      (headers.map (·.target programE functionsE namesNodupE))
    let moduleE := mkApp3 (mkConst ``CompCert.V318.Concrete.Runtime.BodyModule.ofTargets)
      programE functionsE targetsE
    let reads := JoinShaped.reads code
    let (_, bodyE) ← JoinShaped.callsBody inputE inlineE (mkConst shapesName) evaluationBits
      evaluationBitsEq moduleE reads
    let (type, value) ← JoinShaped.callsClaim inputE inlineE (mkConst shapesName)
      (mkConst (ns ++ `ready)) linksE linkedE moduleE bodyE
      (← if reads then some <$> JoinShaped.noClaimsE else pure none)
    let claim := if reads then "ScalarShapedCallRefines, from every caller memory with \
      ScalarHeapReady at the claim context with no claims" else "ShapedCallRefines"
    addTheorem (ns ++ `refines) type value
      s!"The Clight function of `{f}` in the program of its input at the inline-closure header \
        refines the impure LCNF body `{ns ++ `code}` of the declaration `{declaration}`, which \
        declares join points and calls functions of `lean.h` with a header row, in the model of \
        the closed calls of the declaration over the top-half primitives (`{claim}`), \
        from arguments of the parameter types with the parameter shapes of `{shapesName}`: \
        every terminating run of the body is a \
        `ClightCallRun` of the function whose result has the generated type of the \
        declaration's result type. The kernel evaluates the body check \
        `Closing.Input.joinShapedCallsBodyWith` with the `let` check `joinStepCheck` at the call \
        table of the header targets{if reads then " or `ScalarPrefix.readCheck`" else ""}."
  return (kernel, [inlineE.constName!, ns ++ `refines])

end CertiLean.Tactic.Certify.Verdict
