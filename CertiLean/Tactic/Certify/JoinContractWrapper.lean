/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.JoinCaller
import CertiLean.Tactic.Certify.JoinContract
import CertiLean.Tactic.Certify.JoinFields
import CertiLean.Tactic.Certify.JoinedModule

/-!
# The wrapper route over a body with join points of the contract route in the tactic

A wrapper `f` whose body is `let y := g arguments; return x` over a member `g` whose body declares
join points and calls comparisons of the contract registry or the Nat arithmetic of `lean.h`
(`JoinShaped.calleeNodes`), which `Wrapper.joinCandidate?` leaves to this route
(`Wrapper.Candidate.contract`). `JoinShaped.wrapperClaim?` adds, under `f.certified.callee.g`, the
input of `g`, its entry facts `ready` (`JoinedModule.addEntryReady`), `inline_closure`, `shapes`
(the claims and fields shapes of the join route), the links of its header rows and `refines`,
the claim `HeaderContractShapedCallRefines` or `HeaderNatArithShapedCallRefines` of `g` at the
closing theorem of the contract route (`JoinShaped.contractTerms`, `JoinShaped.contractClaim`);
and for `f` its entry facts `f.certified.entry_ready`, `f.certified.inline_closure`, the shape context
`f.certified.shapes` and `f.certified.refines`, the claim `HeaderContractShapedModuleCallRefines` or
`HeaderNatArithShapedModuleCallRefines` over `[g]` of
`Closing.Input.CalleeEntryReady.joinHeaderCallerRefines` at the runtime of the claim of `g`, whose
premises `Closing.Input.JoinHeaderPremises` the route builds as the definition
`f.certified.premises`, with the claim of `g` from `f.certified.callee.g.refines`: the kernel
evaluates the join shape check `checkModuleJoins` of `g`, the body facts of `f`
(`Closing.Input.joinShapedCallsBodyWith` with the `let` check `joinStepCheck` at the call table of
`g` over `Closing.moduleFunctions`), its call `let` check `JoinBodyReady.checkWith` with
`letShapedWith` over `[g]` and the join shape check `joinShapeOk` of the body of `f` over `[g]`.

It is meta code and states no theorem itself.
-/

namespace CertiLean.Tactic.Certify.JoinShaped

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap (ObjectShape ShapeContext)

/-- The wrapper route over a member of the contract route (see the module documentation) for the
module data `module` of `f` whose members are `[index, j]`, at the claims `claims` and the fields
shapes `fields` of the join route in the body of the member `g` at `j`, where `shapesOf` gives the
shape context of `f` from that of `g`: the outcome with `f.certified.shapes` and the theorems it
adds with the kernel's heartbeats of each, or `none`, with the environment restored, when the
route does not take the body. The constants `input`, `function`, `declaration` and `code` under
`f.certified` exist and `input` is evaluated with the inline-closure header. -/
def wrapperClaim? (hooks : Module.Hooks) (module : Module.Context) (index j : Nat)
    (claims : List (FVarId × Name × List CtorInfo)) (fields : List (FVarId × ObjectShape))
    (shapesOf : Expr → MetaM Expr) : TermElabM (Option Shaped.Outcome) := do
  let f := module.f
  let ns := f ++ `certified
  let inputE := mkConst (ns ++ `input)
  let env ← getEnv
  try
    let some definition := module.evaluation.definitions[index]?
      | throwError "no definition {index} in the evaluation"
    let some memberDefinition := module.evaluation.definitions[j]?
      | throwError "no definition {j} in the evaluation"
    let .code memberCode := memberDefinition.declaration.value
      | throwError "the callee of {f} has no body"
    if JoinShaped.reads memberCode then throwError "the callee of {f} reads scalar fields"
    let trueRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    let addInline (name : Name) (input : Expr) (text : String) : TermElabM Nat := do
      hooks.addTheorem name
        (← mkEq (mkApp (mkConst ``Closing.Input.inlineClosure) input) (mkConst ``Bool.true))
        trueRefl text
    -- `g`: its input, entry facts, inline-closure proof, parts, shapes and links.
    let (g, calleeNs, memberInput) ← Module.addMemberInput hooks module true j
    let member : Module.Member :=
      { name := g, input := memberInput, ready := mkConst (calleeNs ++ `ready)
        bodyReady := calleeNs ++ `body_ready }
    let readyCost ← JoinedModule.addEntryReady hooks module g (calleeNs ++ `ready) memberInput
    let memberInline ← addInline (calleeNs ++ `inline_closure) memberInput
      s!"The input `{calleeNs ++ `input}` of `{g}`, the callee of `{f}` on the wrapper route, is \
        evaluated with the inline-closure header (`Config.lp64InlineClosure`)."
    for (suffix, projection, text) in [(`function, ``Closing.Input.function, "Clight function"),
        (`declaration, ``Closing.Input.declaration, "impure LCNF declaration"),
        (`code, ``Closing.Input.code, "impure LCNF body")] do
      let value := mkApp (mkConst projection) memberInput
      hooks.addDefinition (calleeNs ++ suffix) (← inferType value) value
        s!"The {text} of the C definition of `{g}`, the callee of `{f}` on the wrapper route."
    let calleeShapesName := calleeNs ++ `shapes
    hooks.addDefinition calleeShapesName (mkConst ``ShapeContext)
      (← JoinFields.shapesE claims fields)
      (JoinFields.shapesDoc g (calleeNs ++ `code) claims fields)
    let headers ← Calls.lineHeaders module.evaluation j memberInput
    let (linksE, linkedE) ← if headers.isEmpty then
        pure (mkApp (mkConst ``List.nil [0]) Calls.linkType, Calls.externLinksNil)
      else do
        let (linksValue, linkedValue) ← Calls.headerLinks headers
        let linksName := calleeNs ++ `links
        hooks.addDefinition linksName (mkApp (mkConst ``List [0]) Calls.linkType) linksValue
          s!"The functions of `lean.h` that the body of `{g}`, the callee of `{f}` on the wrapper \
            route, calls, with their Clight functions in the lowered file, whose bodies are those \
            of their rows of the header table or of the narrow conversions (`Header.ExternLink`)."
        pure (mkConst linksName, Calls.externLinked headers (mkConst linksName) linkedValue)
    -- The claim of `g` on the contract route.
    let memberNamesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) memberInput]
    let (natNodes, nodes) ← calleeNodes module.evaluation memberInput memberNamesNodupE
      (Calls.untargetedCallees headers memberCode)
    if natNodes.isEmpty && nodes.isEmpty then
      throwError "the callee of {f} calls no comparison or Nat arithmetic of the contract route"
    let (theoremName, terms) ← contractTerms memberInput (mkConst calleeShapesName)
      member.ready (mkConst (calleeNs ++ `inline_closure)) linksE linkedE nodes natNodes
      memberNamesNodupE fun programE functionsE =>
        headers.map (·.target programE functionsE memberNamesNodupE)
    let (memberType, memberValue) ← contractClaim theoremName terms module.evaluationBits
      module.evaluationBitsEq
    let memberClaim := if natNodes.isEmpty then "HeaderContractShapedCallRefines"
      else "HeaderNatArithShapedCallRefines"
    let memberRefines ← hooks.addTheorem (calleeNs ++ `refines) memberType memberValue
      s!"The Clight function of `{g}`, the callee of `{f}` on the wrapper route, in the program \
        of its input at the inline-closure header refines its impure LCNF body \
        `{calleeNs ++ `code}`, which declares join points and calls comparisons of the contract \
        registry or the Nat arithmetic of `lean.h`, with the calls of the declaration closed \
        under the contracts (`{memberClaim}`), from arguments of the parameter types with the \
        parameter shapes of `{calleeShapesName}` in a heap below its allocation frontier, at \
        every entry world and entry heap (`{theoremName}`)."
    -- `f`: its entry facts, inline-closure proof and shapes.
    let readyName := ns ++ `entry_ready
    let fReady ← JoinedModule.addEntryReady hooks module f readyName inputE
    let inlineName := ns ++ `inline_closure
    let inline ← addInline inlineName inputE
      s!"The input `{ns ++ `input}` of `{f}` is evaluated with the inline-closure header \
        (`Config.lp64InlineClosure`)."
    let shapesName := ns ++ `shapes
    hooks.addDefinition shapesName (mkConst ``ShapeContext) (← shapesOf (mkConst calleeShapesName))
      s!"The shape context of the wrapper route for `{f}`, whose callee `{g}` takes the contract \
        route with join points: each variable argument of the call of `{g}` has the shape that \
        `{calleeShapesName}` claims for the parameter of `{g}` it is passed at; no other local \
        has a shape."
    -- The premises `JoinHeaderPremises` of the closing theorem, field by field.
    unless definition.declaration.value matches .code (.let _ (.return _)) do
      throwError "the body of {f} is not a wrapper"
    let closing := ``Closing.Input.CalleeEntryReady.joinHeaderCallerRefines
    let programE := mkApp (mkConst ``Closing.Input.program) inputE
    let (runtimeE, layerE) := if natNodes.isEmpty then
        (mkApp (mkConst ``headerContractRuntime) programE,
          mkApp (mkConst ``Closing.Input.headerContractObjectTagLayer) inputE)
      else (mkApp (mkConst ``headerNatArithRuntime) programE,
        mkApp (mkConst ``Closing.Input.headerNatArithObjectTagLayer) inputE)
    let premise (partialE : Expr) : MetaM Expr := do
      let .forallE _ type _ _ ← whnfR (← inferType partialE)
        | throwError "unexpected statement of {closing}"
      return type
    let membersE ← mkListLit (mkConst ``Closing.Input) [inputE, memberInput]
    let functionsE := mkApp (mkConst ``Closing.moduleFunctions) membersE
    let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
      #[none, none, none, none, none, none, none, none,
        mkApp (mkConst ``Closing.Input.programCertificate) inputE]
    let targetsE ← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE)
      ((← Module.memberTargets #[member] functionsE namesNodupE) programE)
    let tableE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE targetsE
    let mut premisesE := mkAppN (mkConst ``Closing.Input.JoinHeaderPremises.mk)
      #[inputE, mkConst inlineName, runtimeE, memberInput, mkConst calleeShapesName, tableE,
        mkConst shapesName, mkApp layerE (mkConst inlineName), mkConst (calleeNs ++ `refines),
        mkApp2 (mkConst ``Closing.Input.CalleeEntryReady.value) memberInput member.ready]
    premisesE := mkApp premisesE (← mkDecideProof (← premise premisesE))
    premisesE := mkAppN premisesE #[Module.lookupOf member, trueRefl]
    let letCheckE := (← premise premisesE).appArg!
    let (_, bodyE) := callsBodyE inputE (mkConst shapesName) letCheckE module.evaluationBits
      module.evaluationBitsEq
    premisesE := mkAppN premisesE #[bodyE, trueRefl]
    let premisesName := ns ++ `premises
    hooks.addDefinition premisesName (← inferType premisesE) premisesE
      s!"The premises `Closing.Input.JoinHeaderPremises` of the caller claim of `{f}` over its \
        callee `{g}`: the object-tag layer of the runtime, the claim of `{g}` from its \
        certificate `{calleeNs ++ `refines}`, the body of `{g}`, the names outside the modeled \
        externs, the lookup of `{g}`, the join shape check `checkModuleJoins` of `{g}`, the body \
        facts of `{f}` and its call `let` check, the last three decided by the kernel."
    -- The closing theorem, with the join shape check `joinShapeOk` of the body of `f`.
    let proof := mkAppN (mkConst closing)
      #[inputE, mkConst shapesName, mkConst readyName, mkConst inlineName, runtimeE, memberInput,
        mkConst calleeShapesName, tableE, mkConst premisesName, trueRefl]
    let head := if natNodes.isEmpty then ``HeaderContractShapedModuleCallRefines
      else ``HeaderNatArithShapedModuleCallRefines
    let declarationType := mkApp (mkConst ``Decl) (mkConst ``Purity.impure)
    let refinesType := mkAppN (mkConst head)
      #[programE, mkConst shapesName,
        ← mkListLit declarationType [mkConst (calleeNs ++ `declaration)],
        mkConst (ns ++ `function), mkConst (ns ++ `declaration), mkConst (ns ++ `code)]
    let claimName := head.componentsRev.head!
    let refines ← hooks.addTheorem (ns ++ `refines) refinesType proof
      s!"The Clight function `{ns ++ `function}` refines the impure LCNF body `{ns ++ `code}` of \
        the declaration `{ns ++ `declaration}` of `{f}`, which calls `{g}` and then returns a \
        local value, in the model of the closed calls of `[{calleeNs ++ `declaration}]` over \
        the top-half primitives, at the runtime of the contracts of the inline-closure header \
        (`{claimName}`, claim level 1 with the premises {Shaped.premises shapesName}): every \
        terminating run of the body from arguments of the parameter types with those shapes is \
        a `ClightCallRunAt` of the function under the counts at headroom `0` and the tie of every \
        entry world and entry heap (`{closing}` from `{calleeNs ++ `refines}`; the kernel \
        evaluates `checkModuleJoins` on `{g}`, the body facts and the call `let` check of the \
        body and `joinShapeOk` on it)."
    return some
      { shapesName, witness := "join"
        theorems := #[(calleeNs ++ `ready, readyCost), (calleeNs ++ `inline_closure, memberInline),
          (calleeNs ++ `refines, memberRefines), (readyName, fReady), (inlineName, inline),
          (ns ++ `refines, refines)] }
  catch error =>
    trace[Meta.debug] "wrapper: {f}: {error.toMessageData}"
    setEnv env
    return none

end CertiLean.Tactic.Certify.JoinShaped
