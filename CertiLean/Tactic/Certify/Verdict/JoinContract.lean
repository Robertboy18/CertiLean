/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Join.ContractMembers
public import CertiLean.EndToEnd.Rows.NatArithJoinReads
public import CertiLean.Tactic.Certify.Join.Contract
public import CertiLean.Tactic.Certify.Verdict.JoinContractModule
public import CertiLean.Tactic.Certify.Verdict.JoinShaped
public import CertiLean.Tactic.Certify.Wrapper.TopCalls

/-!
# The contract route of the join route with object `cases` and calls in the certification decision

The block `joinCallsRefines` of `certifyRecordedCostingWithRoots` (`Tactic.Certify.Verdict`) for a body
of the join route with object `cases` on parameters and call `let`s: when the body calls functions
without a header row and every one of them is an operation of the Nat arithmetic of `lean.h`
whose function the lowered file defines or a comparison of the contract registry that the lowered
file defines (`JoinShaped.calleeNodes`), the theorem `f.certified.refines` is
the contract claim `HeaderContractShapedCallRefines` of
`Closing.Input.CalleeEntryReady.joinContractDataRefines_linked` without Nat arithmetic and the
claim `HeaderNatArithShapedCallRefines` of
`Closing.Input.CalleeEntryReady.joinNatArithDataRefines_linked` with it
(`JoinShaped.contractClaim`), and for a body that also reads scalar or `usize` fields
(`JoinShaped.reads`), the claim `HeaderContractScalarShapedCallRefines` of
`Closing.Input.CalleeEntryReady.joinContractReadsDataRefines_linked` without Nat arithmetic and
the claim `HeaderNatArithScalarShapedCallRefines` of
`Closing.Input.CalleeEntryReady.joinNatArithReadsDataRefines_linked` with it; when they are calls
of members of its module (the candidate of `Wrapper.topJoinCallsCandidate?`), it is the claim
`ScalarShapedCallRefines` at the module of the members of
`Closing.Input.CalleeEntryReady.joinMembersRefines_header` (`joinMembersRefines`); otherwise it is
that of `joinShapedCallsRefines`. The block `joinTyped` states the typed claim `f.certified.typed`
of the claim of either join route with object `cases` on parameters.

It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta
open CertiLean.EndToEnd

/-- The theorem `ns ++ refines` of the route with call `let`s for `f` whose calls outside the
header rows are calls of members of its module with object `cases`, the members of `candidate`
(`Wrapper.topJoinCallsCandidate?`), at the shape context `ns ++ shapes` and the entry facts
`ns ++ ready` (`Closing.Input.CalleeEntryReady`) of the join route: a rejection in S when the input
is filtered or not evaluated with the inline-closure header (`unfit`); otherwise the claim of
`Wrapper.certifyOne?` at `candidate` (`Wrapper.joinMembersClaim`), over the module of the
recording `ns ++ record`, its evaluation `evaluation` (`ns ++ evaluation`), its facts
`ns ++ valid` and checks `ns ++ checks`, at the evaluation `evaluationBits` with its proof
`evaluationBitsEq`; a rejection in I when that route does not take the body; the kernel's cost of
`refines` and the names it adds (the inputs, readiness and claims of the members, then
`ns ++ inline_closure` and `ns ++ refines`). -/
def joinMembersRefines (f ns : Name) (candidate : Wrapper.Candidate) (evaluation : Evaluation)
    (evaluationBits evaluationBitsEq : Expr) (unfit : Bool) :
    DecisionM (KernelCost × List Name) := do
  if unfit then
    reject "S (selection)" s!"joinShaped: the join route with calls of members states its claim \
      for an input that is not filtered and has the inline closure \
      (`Closing.Input.CalleeEntryReady.joinMembersRefines_header`)"
  let some index := evaluation.definitions.findIdx? (·.declaration.name == f)
    | reject "S (selection)" s!"{f} has no C definition in the evaluation"
  let refinesName := ns ++ `refines
  let kernel ← IO.mkRef ({} : KernelCost)
  let hooks : Module.Hooks :=
    { addDefinition := fun name type value doc => addDefinition name type value doc
      addTheorem := fun name type value doc => do
        let cost ← addTheorem name type value doc
        if name == refinesName then kernel.set cost
        return cost.heartbeats }
  let outcome? ← inPhase "I (instantiation)" <| Wrapper.certifyOne? hooks (some candidate)
    { f, evaluation, members := [index], recordE := mkConst (ns ++ `record),
      evaluationE := mkConst (ns ++ `evaluation), validE := mkConst (ns ++ `valid),
      checksE := mkConst (ns ++ `checks), evaluationBits, evaluationBitsEq }
  let some outcome := outcome?
    | reject "I (instantiation)" s!"joinShaped: the kernel rejects the claim of the join route \
        with calls of the members {candidate.leaves.toList.map (·.1)} of the module of {f} \
        (`Closing.Input.CalleeEntryReady.joinMembersRefines_header`)"
  return (← kernel.get, outcome.theorems.toList.map (·.1))

/-- The theorem `ns ++ refines` of the route with call `let`s for `f`, as in
`joinShapedCallsRefines` at the same arguments, but for a body whose input is not filtered (`unfit` is false) and whose calls outside the header rows of `headers`
(`Calls.untargetedCallees`) are all calls of the Nat arithmetic and of the comparisons of the
lowered file of `evaluation` (`JoinShaped.calleeNodes`), at least one: then it adds
`ns ++ inline_closure` (`addInlineClosure`) and `ns ++ refines`, the claim of
`JoinShaped.contractClaim` at the links `ns ++ links` of `headers` (none when `headers` is empty)
with their proof from `linkedE`, the call table of the header targets and the targets of the
nodes, and the body facts at the evaluation `evaluationBits` with its proof `evaluationBitsEq`; a
body with scalar or `usize` field reads (`JoinShaped.reads`) takes this route at the theorem
`Closing.Input.CalleeEntryReady.joinContractReadsDataRefines_linked` without Nat arithmetic nodes
and `Closing.Input.CalleeEntryReady.joinNatArithReadsDataRefines_linked` with them (the same
leading arguments, the `let` check `joinStepCheck` or `ScalarPrefix.readCheck`); the
kernel's cost of `refines` and the names it adds. With the candidate `members?` of the join
route with calls of members (`RouteFlags.joinMembers?`), the theorem of `joinMembersRefines`;
otherwise, for an input that is not filtered, the theorem of the contract route with calls of
members of its module (`JoinContractModule.refines?`) when that route takes the body. -/
def joinCallsRefines (f ns declaration : Name) (inputE : Expr)
    (code : Lean.Compiler.LCNF.Code .impure) (headers : List Calls.HeaderNode)
    (linkedE evaluationBits evaluationBitsEq : Expr) (unfit : Bool) (evaluation : Evaluation)
    (members? : Option Wrapper.Candidate := none) :
    DecisionM (KernelCost × List Name) := do
  if let some candidate := members? then
    return ← joinMembersRefines f ns candidate evaluation evaluationBits evaluationBitsEq unfit
  if !unfit then
    if let some outcome ← JoinContractModule.refines? f ns inputE code headers linkedE
        evaluationBits evaluationBitsEq evaluation then
      return outcome
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) inputE]
  let untargeted := Calls.untargetedCallees headers code
  let reads := JoinShaped.reads code
  let (natNodes, nodes) ← if unfit then pure ([], []) else if reads then
      (try JoinShaped.calleeNodes evaluation inputE namesNodupE untargeted
        catch error => do
          stepFails (ns.str "contract calls of the join route") error
          pure ([], []))
    else
      inPhase "I (instantiation)" do JoinShaped.calleeNodes evaluation inputE namesNodupE untargeted
  if nodes.isEmpty && natNodes.isEmpty then
    return ← joinShapedCallsRefines f ns declaration inputE code headers linkedE evaluationBits
      evaluationBitsEq unfit
  let inlineE ← addInlineClosure f ns inputE
  let shapesName := ns ++ `shapes
  let kernel ← inPhase "I (instantiation)" do
    let linksE := if headers.isEmpty then mkApp (mkConst ``List.nil [0]) Calls.linkType
      else mkConst (ns ++ `links)
    let linkedE := if headers.isEmpty then Calls.externLinksNil
      else Calls.externLinked headers linksE linkedE
    let (theoremName, terms) ← JoinShaped.contractTerms inputE (mkConst shapesName)
      (mkConst (ns ++ `ready)) inlineE linksE linkedE nodes natNodes namesNodupE
      fun programE functionsE => headers.map (·.target programE functionsE namesNodupE)
    let theoremName := if !reads then theoremName
      else if natNodes.isEmpty then
        ``Closing.Input.CalleeEntryReady.joinContractReadsDataRefines_linked
      else ``Closing.Input.CalleeEntryReady.joinNatArithReadsDataRefines_linked
    let (type, value) ← JoinShaped.contractClaim theoremName terms evaluationBits
      evaluationBitsEq
    let natCallees := natNodes.map fun node => (Header.NatArithRun.kindOp node.kind).source
    let calleeText := if natNodes.isEmpty then
        s!"the comparisons {nodes.flatMap (·.names)} of the contract registry"
      else
        s!"the comparisons {nodes.flatMap (·.names)} of the contract registry and the Nat \
          arithmetic {natCallees} of `lean.h`"
    let headerText := if headers.isEmpty then "" else " and functions of `lean.h` with a header row"
    let claim := if reads && natNodes.isEmpty then "HeaderContractScalarShapedCallRefines"
      else if reads then "HeaderNatArithScalarShapedCallRefines"
      else if natNodes.isEmpty then "HeaderContractShapedCallRefines"
      else "HeaderNatArithShapedCallRefines"
    let joinText := if CompCert.V318.Concrete.Runtime.CodeJoinFree.check code then
        "declares no join point" else "declares join points"
    let readText := if reads then ", reads scalar or `usize` fields" else ""
    let readCheck := if reads then " or the field reads of `ScalarPrefix.readCheck`" else ""
    addTheorem (ns ++ `refines) type value
      s!"The Clight function of `{f}` in the program of its input at the inline-closure header \
        refines the impure LCNF body `{ns ++ `code}` of the declaration `{declaration}`, which \
        {joinText}{readText} and calls {calleeText}{headerText}, \
        with the calls of the declaration closed under the contracts \
        (`{claim}`), from arguments of the parameter types with the \
        parameter shapes of `{shapesName}` in a heap below its allocation frontier, at every \
        entry world and entry heap. The kernel evaluates the body check \
        `Closing.Input.joinShapedCallsBodyWith` with the `let` check `joinStepCheck` of the \
        contract profile `BodyProfile.headerContractOver` at the call table of the \
        targets{readCheck}."
  return (kernel, [inlineE.constName!, ns ++ `refines])

/-- The typed claim of the join route with object `cases` on parameters for `f` under `ns`,
from its claim `ns ++ refines`, at the parameters of `f` in `evaluation` whose object `cases` in
its body or in its join points give them the constructors of an inductive type
(`JoinShaped.claims?`), which the runtime does not represent in its own way
(`Lean.Compiler.LCNF.isRuntimeBuiltinType`): `ContractShaped.typedClaim?` for the claim
`HeaderContractShapedCallRefines` of the route with comparison calls, and `Shaped.typedClaim?`
at the layouts of all the constructors of the types (`Shaped.typeConstructors?`) for the
`ShapedCallRefines` or `ScalarShapedCallRefines` of the other routes (none for the claim
`HeaderNatArithShapedCallRefines` of the route with Nat arithmetic calls and the claim
`HeaderContractScalarShapedCallRefines` of the route with comparison calls and field reads, the
claim `HeaderNatArithScalarShapedCallRefines` of the route with Nat arithmetic calls and field
reads and the claim `HeaderContractMemberCallRefines` of the route with calls of members, which
have no typed form);
the name of `ns.typed` and the theorems with the kernel's heartbeats, or none. -/
def joinTyped (hooks : Module.Hooks) (evaluation : Evaluation) (f ns : Name) :
    Elab.TermElabM (Option (Name × Array (Name × Nat))) := do
  let some definition := evaluation.definitions.find? (·.declaration.name == f) | return none
  let .code code := definition.declaration.value | return none
  let parameters := definition.declaration.params
  let some claims ← JoinShaped.claims? parameters code | return none
  let typed := claims.filterMap fun (localId, typeName, _) =>
    if parameters.any (·.fvarId == localId) &&
        !Lean.Compiler.LCNF.isRuntimeBuiltinType typeName then
      some (localId, typeName)
    else none
  if typed.isEmpty then return none
  let refinesName := ns ++ `refines
  let refinesType := (← getConstInfo refinesName).type.consumeMData
  if refinesType.isAppOf ``HeaderContractShapedCallRefines then
    return ← ContractShaped.typedClaim? hooks f ns refinesName typed
  if refinesType.isAppOf ``HeaderNatArithShapedCallRefines then return none
  if refinesType.isAppOf ``HeaderContractScalarShapedCallRefines then return none
  if refinesType.isAppOf ``HeaderNatArithScalarShapedCallRefines then return none
  if refinesType.isAppOf ``HeaderContractMemberCallRefines then return none
  let some declarationE ← refinesType.getAppArgs.findM? fun argument =>
      return (← inferType argument).isAppOf ``Lean.Compiler.LCNF.Decl
    | return none
  let mut layouts : Array (FVarId × Name × Expr) := #[]
  for (localId, typeName) in typed do
    let some constructors ← Shaped.typeConstructors? typeName | return none
    layouts := layouts.push (localId, typeName, ← Module.layoutsE constructors)
  return (← Shaped.typedClaim? hooks f ns refinesName refinesType declarationE layouts.toList).map
    fun (typedName, _, theorems) => (typedName, theorems)

end CertiLean.Tactic.Certify.Verdict
