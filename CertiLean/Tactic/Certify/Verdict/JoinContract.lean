/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.JoinContract
import CertiLean.Tactic.Certify.Verdict.JoinShaped

/-!
# The contract route of the join route with object `cases` and calls in the certification decision

The block `joinCallsRefines` of `certifyRecordedCostingWith` (`Tactic.Certify.Verdict`) for a body
of the join route with object `cases` on parameters and call `let`s: when the body calls functions
without a header row and every one of them is a comparison of the contract registry that the
lowered file defines (`joinContractNodes`), the theorem `f.certified.refines` is the contract claim
`HeaderContractShapedCallRefines` of
`Closing.Input.CalleeEntryReady.joinContractDataRefines_linked` (`JoinShaped.contractClaim`);
otherwise it is that of `joinShapedCallsRefines`. The block `joinTyped` states the typed claim
`f.certified.typed` of the claim of either join route with object `cases` on parameters.

It is meta code and states no theorem itself.
-/

namespace CertiLean.Tactic.Certify.Verdict

open Lean Meta
open CertiLean.EndToEnd

/-- The comparison nodes of the lowered file of `evaluation` at the input `inputE` evaluated with
the inline-closure header (`Calls.contractNodes`) that the callees `untargeted` name
(`Calls.ContractNode.names`), when every name of `untargeted` is one of theirs; otherwise none. -/
def joinContractNodes (evaluation : Evaluation) (inputE : Expr) (untargeted : List Name) :
    MetaM (List Calls.ContractNode) := do
  if untargeted.isEmpty then return []
  let nodes := (← Calls.contractNodes evaluation inputE true).filter
    (·.names.any untargeted.contains)
  return if untargeted.all fun name => nodes.any (·.names.contains name) then nodes else []

/-- The theorem `ns ++ refines` of the route with call `let`s for `f`, as in
`joinShapedCallsRefines` at the same arguments, but for a body without field reads whose input is
not filtered (`unfit` is false) and whose calls outside the header rows of `headers`
(`Calls.untargetedCallees`) are all calls of comparisons of the lowered file of `evaluation`
(`joinContractNodes`): then it adds `ns ++ inline_closure` (`addInlineClosure`) and
`ns ++ refines`, the `HeaderContractShapedCallRefines` of `JoinShaped.contractClaim` at the links
`ns ++ links` of `headers` (none when `headers` is empty) with their proof from `linkedE`, the
call table of the header targets and the targets of the comparisons, and the body facts at the
evaluation `evaluationBits` with its proof `evaluationBitsEq`; the kernel's cost of `refines` and
the names it adds. -/
def joinCallsRefines (f ns declaration : Name) (inputE : Expr)
    (code : Lean.Compiler.LCNF.Code .impure) (headers : List Calls.HeaderNode)
    (linkedE evaluationBits evaluationBitsEq : Expr) (unfit : Bool) (evaluation : Evaluation) :
    DecisionM (KernelCost × List Name) := do
  let nodes ← if unfit || JoinShaped.reads code then pure [] else
    inPhase "I (instantiation)"
      (joinContractNodes evaluation inputE (Calls.untargetedCallees headers code))
  if nodes.isEmpty then
    return ← joinShapedCallsRefines f ns declaration inputE code headers linkedE evaluationBits
      evaluationBitsEq unfit
  let inlineE ← addInlineClosure f ns inputE
  let shapesName := ns ++ `shapes
  let kernel ← inPhase "I (instantiation)" do
    let linksE := if headers.isEmpty then mkApp (mkConst ``List.nil [0]) Calls.linkType
      else mkConst (ns ++ `links)
    let linkedE := if headers.isEmpty then Calls.externLinksNil
      else Calls.externLinked headers linksE linkedE
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    let terms ← JoinShaped.contractTerms inputE (mkConst shapesName) (mkConst (ns ++ `ready))
      inlineE linksE linkedE nodes namesNodupE fun programE functionsE =>
        headers.map (·.target programE functionsE namesNodupE)
    let (type, value) ← JoinShaped.contractClaim terms evaluationBits evaluationBitsEq
    addTheorem (ns ++ `refines) type value
      s!"The Clight function of `{f}` in the program of its input at the inline-closure header \
        refines the impure LCNF body `{ns ++ `code}` of the declaration `{declaration}`, which \
        declares join points and calls the comparisons {nodes.flatMap (·.names)} of the contract \
        registry{if headers.isEmpty then "" else " and functions of `lean.h` with a header row"}, \
        with the calls of the declaration closed under the contracts \
        (`HeaderContractShapedCallRefines`), from arguments of the parameter types with the \
        parameter shapes of `{shapesName}` in a heap below its allocation frontier, at every \
        entry world and entry heap. The kernel evaluates the body check \
        `Closing.Input.joinShapedCallsBodyWith` with the `let` check `joinStepCheck` of the \
        contract profile `BodyProfile.headerContractOver` at the call table of the targets."
  return (kernel, [inlineE.constName!, ns ++ `refines])

/-- The typed claim of the join route with object `cases` on parameters for `f` under `ns`,
from its claim `ns ++ refines`, at the parameters of `f` in `evaluation` whose object `cases` in
its body or in its join points give them the constructors of an inductive type
(`JoinShaped.claims?`), which the runtime does not represent in its own way
(`Lean.Compiler.LCNF.isRuntimeBuiltinType`): `ContractShaped.typedClaim?` for the claim
`HeaderContractShapedCallRefines` of the route with comparison calls, and `Shaped.typedClaim?`
at the layouts of all the constructors of the types (`Shaped.typeConstructors?`) for the
`ShapedCallRefines` or `ScalarShapedCallRefines` of the other routes; the name of `ns.typed` and
the theorems with the kernel's heartbeats, or none. -/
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
