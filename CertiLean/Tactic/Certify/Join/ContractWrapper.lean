/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Join.Caller
public import CertiLean.Tactic.Certify.Join.Contract
public import CertiLean.Tactic.Certify.Join.Fields
public import CertiLean.Tactic.Certify.JoinedModule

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

The same caller claim holds over a member `g` of the counted self tail route of the contract scope
(`ContractShaped`, `Wrapper.Candidate.tailContract`): a body without join points with object
`cases` on a parameter whose arms call comparisons of the contract registry and `g` itself, in
tail position or, with `Shaped.Candidate.selfCalls`, outside it, as the body of
`Lean.RArray.getImpl._redArg` does with `Nat.decLt`. `tailClaim` then gives, under
`f.certified.callee.g`, its readiness `ready` for the line route (`Closing.Input.LineCalleeReady`),
the shape context `shapes` of that route (`ContractShaped.shapesE`), the theorem `body_ready` of
`ContractShaped.bodyReady` and the claim `HeaderContractShapedCallRefines` of
`ContractShaped.refines` as `refines`, at the call table of the header rows, the comparisons of
the body and, with self calls outside tail position, `g` itself.

It is meta code and states no theorem itself.
-/

public meta section

namespace CertiLean.Tactic.Certify.JoinShaped

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Simulation.Concrete.Heap (ObjectShape ShapeContext)

/-- The claim `calleeNs.refines` of the member `g` with the body `code`, the callee of `f`, on the
contract route of the join route (`contractTerms`, `contractClaim`), in the evaluation of the
module data `module`, for the input `memberInput` of `g` evaluated with the inline-closure header
(`calleeNs.inline_closure`) with the entry readiness `ready`, the links `linksE` with their proof
`linkedE` of the header rows `headers` of the body and the shape context `calleeShapesName`:
whether the body calls the Nat arithmetic of `lean.h` (at the runtime `headerNatArithRuntime`),
and the claim with the kernel's heartbeats. -/
def joinClaim (hooks : Module.Hooks) (module : Module.Context) (f g calleeNs : Name)
    (memberInput ready linksE linkedE : Expr) (calleeShapesName : Name)
    (headers : List Calls.HeaderNode) (memberCode : Code .impure) :
    TermElabM (Bool × Array (Name × Nat)) := do
  let memberNamesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) memberInput]
  let (natNodes, nodes) ← calleeNodes module.evaluation memberInput memberNamesNodupE
    (Calls.untargetedCallees headers memberCode)
  if natNodes.isEmpty && nodes.isEmpty then
    throwError "the callee of {f} calls no comparison or Nat arithmetic of the contract route"
  let (theoremName, terms) ← contractTerms memberInput (mkConst calleeShapesName)
    ready (mkConst (calleeNs ++ `inline_closure)) linksE linkedE nodes natNodes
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
  return (!natNodes.isEmpty, #[(calleeNs ++ `refines, memberRefines)])

/-- The claims `calleeNs.body_ready` and `calleeNs.refines` of the member `g` with the body `code`,
the callee of `f`, on the counted self tail route of the contract scope (`ContractShaped`, see the
module documentation) at its candidate `candidate` (`ContractShaped.candidate?`), in the
evaluation of the module data `module`, for the input `input` of `g` with the entry readiness
`entryReady` and the facts `calleeBody` of its body, the links `links` with their proof `linked`
of the header rows `headers` of the body and the shape context `shapesName`
(`ContractShaped.shapesE`): `body_ready` of `ContractShaped.bodyReady` and `refines` of
`ContractShaped.refines` (`HeaderContractShapedCallRefines`) on the constants `function`,
`declaration` and `code` under `calleeNs`, with the kernel's heartbeats of each, after `false`
(the runtime is `headerContractRuntime`). The call table is `BodyModule.ofTargets` of the target
of `g` itself when it calls itself outside tail position (`Shaped.Candidate.selfCalls`, over
`ContractShaped.memberFunctionsE`, else over `ContractShaped.functionsE`), of the header rows and
of the comparisons that the body calls (`comparisonNodes` at `comparisonSelection`, without
`Int.ofNat`). -/
def tailClaim (hooks : Module.Hooks) (module : Module.Context) (f g calleeNs : Name)
    (input entryReady calleeBody links linked : Expr) (shapesName : Name)
    (headers : List Calls.HeaderNode) (candidate : Shaped.Candidate) (code : Code .impure) :
    TermElabM (Bool × Array (Name × Nat)) := do
  let programE := mkApp (mkConst ``Closing.Input.program) input
  let namesNodupE ← mkAppOptM ``EmitC.Program.Certificate.definitionNamesNodup
    #[none, none, none, none, none, none, none, none,
      mkApp (mkConst ``Closing.Input.programCertificate) input]
  let nodes ← comparisonNodes module.evaluation input
    ((Calls.untargetedCallees headers code).filter (· != g))
  if nodes.isEmpty then throwError "the callee {g} calls no comparison of the contract registry"
  let (selectionE, slicedE) ← comparisonSelection nodes programE namesNodupE
  let functions :=
    if candidate.selfCalls then ContractShaped.memberFunctionsE else ContractShaped.functionsE
  let functionsE ← functions input links selectionE (mkConst ``Bool.false) Calls.natToIntIdsE
  let own : List Module.Member :=
    if candidate.selfCalls then [{ name := g, input, ready := entryReady, bodyReady := .anonymous }]
    else []
  let ownTargets ← Module.memberTargets own.toArray functionsE namesNodupE
  let targets := ownTargets programE ++ headers.map (·.target programE functionsE namesNodupE) ++
    nodes.flatMap (·.targets programE functionsE namesNodupE)
  let targetNames := ((if candidate.selfCalls then [some g] else []) ++
    headers.map (fun header => some header.row.function) ++
    nodes.flatMap fun node => node.names.map some).toArray
  let tableE := mkApp3 (mkConst ``BodyModule.ofTargets) programE functionsE
    (← mkListLit (mkApp2 (mkConst ``CallTarget) programE functionsE) targets)
  let signatureE ← ContractShaped.signatureE (mkConst shapesName)
  let (type, value, witnessE, text) ← ContractShaped.bodyReady input entryReady calleeBody
    signatureE tableE targetNames (candidate.trees.map (·.1) ++ candidate.objectShapes.map (·.1))
    g code
  let bodyReadyName := calleeNs ++ `body_ready
  let bodyReady ← hooks.addTheorem bodyReadyName type value
    (ContractShaped.bodyReadyDoc calleeNs g text (selfCalls := candidate.selfCalls))
  let (refinesType, refinesValue) ← ContractShaped.refines input entryReady calleeBody links linked
    selectionE slicedE Calls.natToIntIdsE signatureE tableE witnessE (mkConst bodyReadyName)
    programE (mkConst shapesName) (mkConst (calleeNs ++ `function))
    (mkConst (calleeNs ++ `declaration)) (mkConst (calleeNs ++ `code))
  let refines ← hooks.addTheorem (calleeNs ++ `refines) refinesType refinesValue
    s!"The Clight function of `{g}`, the callee of `{f}` on the wrapper route, in the program \
      of its input at the inline-closure header refines its impure LCNF body \
      `{calleeNs ++ `code}`, an object `cases` whose arms call comparisons of the contract \
      registry and `{g}` itself, with the calls of the declaration closed under the contracts \
      (`HeaderContractShapedCallRefines`), from arguments of the parameter types with the \
      parameter shapes of `{shapesName}` in a heap below its allocation frontier, at every \
      entry world and entry heap (`{ContractShaped.claimName tableE}` from \
      `{bodyReadyName}`)."
  return (false, #[(bodyReadyName, bodyReady), (calleeNs ++ `refines, refines)])

/-- The wrapper route over a member of the contract route (see the module documentation) for the
module data `module` of `f` whose members are `[index, j]`, at the claims `claims` and the fields
shapes `fields` of the join route in the body of the member `g` at `j`, where `shapesOf` gives the
shape context of `f` from that of `g`, or, at the candidate `tail?` of `g` on the counted self
tail route of the contract scope, the claim of `tailClaim`: the outcome with `f.certified.shapes`
and the theorems it adds with the kernel's heartbeats of each, or `none`, with the environment
restored, when the route does not take the body. The constants `input`, `function`,
`declaration` and `code` under `f.certified` exist and `input` is evaluated with the inline-closure
header. -/
def wrapperClaim? (hooks : Module.Hooks) (module : Module.Context) (index j : Nat)
    (claims : List (FVarId × Name × List CtorInfo)) (fields : List (FVarId × ObjectShape))
    (shapesOf : Expr → MetaM Expr) (tail? : Option Shaped.Candidate := none) :
    TermElabM (Option Shaped.Outcome) := do
  let f := module.f
  let ns := certileanNamespace (← getEnv) f
  let inputE := mkConst (ns ++ `input)
  attemptOr (limits := false) (do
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
    -- On the counted self tail route, `ready` is the readiness for the line route.
    let readyE := if tail?.isSome then
        mkApp2 (mkConst ``Closing.Input.LineCalleeReady.toCalleeEntryReady) memberInput
          (mkConst (calleeNs ++ `ready))
      else mkConst (calleeNs ++ `ready)
    let member : Module.Member :=
      { name := g, input := memberInput, ready := readyE, bodyReady := calleeNs ++ `body_ready }
    let readyCost ← if tail?.isSome then
        Module.addLineReady hooks module g (calleeNs ++ `ready) memberInput
      else JoinedModule.addEntryReady hooks module g (calleeNs ++ `ready) memberInput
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
    match tail? with
    | some candidate =>
      hooks.addDefinition calleeShapesName (mkConst ``ShapeContext)
        (← ContractShaped.shapesE candidate) (ContractShaped.shapesDoc g candidate)
    | none =>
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
    -- The claim of `g`: on the counted self tail route (`tailClaim`) or on the contract route of
    -- the join route (`joinClaim`), with the theorems it adds and the kernel's heartbeats of each.
    let calleeBody := mkApp2 (mkConst ``Closing.Input.LineCalleeReady.calleeBody) memberInput
      (mkConst (calleeNs ++ `ready))
    let (natArith, memberCosts) ← match tail? with
      | some candidate =>
        tailClaim hooks module f g calleeNs memberInput member.ready calleeBody linksE linkedE
          calleeShapesName headers candidate memberCode
      | none =>
        joinClaim hooks module f g calleeNs memberInput member.ready linksE linkedE
          calleeShapesName headers memberCode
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
        route{if tail?.isSome then " of counted self tail bodies" else " with join points"}: \
        each variable argument of the call of `{g}` has the shape that `{calleeShapesName}` \
        claims for the parameter of `{g}` it is passed at; no other local has a shape."
    -- The premises `JoinHeaderPremises` of the closing theorem, field by field.
    unless definition.declaration.value matches .code (.let _ (.return _)) do
      throwError "the body of {f} is not a wrapper"
    let closing := ``Closing.Input.CalleeEntryReady.joinHeaderCallerRefines
    let programE := mkApp (mkConst ``Closing.Input.program) inputE
    let (runtimeE, layerE) := if !natArith then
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
    let head := if !natArith then ``HeaderContractShapedModuleCallRefines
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
        (`{claimName}`, compiler IR → C refinement with the premises {Shaped.premises shapesName}): every \
        terminating run of the body from arguments of the parameter types with those shapes is \
        a `ClightCallRunAt` of the function under the counts at headroom `0` and the tie of every \
        entry world and entry heap (`{closing}` from `{calleeNs ++ `refines}`; the kernel \
        evaluates `checkModuleJoins` on `{g}`, the body facts and the call `let` check of the \
        body and `joinShapeOk` on it)."
    return some
      { shapesName, witness := "join"
        theorems := #[(calleeNs ++ `ready, readyCost),
          (calleeNs ++ `inline_closure, memberInline)] ++ memberCosts ++
          #[(readyName, fReady), (inlineName, inline), (ns ++ `refines, refines)] })
    fun error => do
      stepFails (ns.str "wrapper route on the contract route of the member") error
      return none

end CertiLean.Tactic.Certify.JoinShaped
