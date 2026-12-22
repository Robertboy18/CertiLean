/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.CountedModule
import CertiLean.Tactic.Certify.PathsBig

/-!
# The proof steps of the counted closure route

What the bodies of the counted closure route (`Tactic.Certify.Counted.certifyClosure`) share, `Tools`, and the
functions that build the proof of a body over one generated callee from its steps: applications, literals,
boxes, constructors, stores, increments, projections, calls and `cases` blocks. They are meta code; the kernel checks the proofs they return.
-/

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- What the proofs of all bodies of one claim share. -/
structure Tools where
  /-- The data of the route for `f`. -/
  context : Context
  /-- At the inline-closure header, the build of the header. -/
  built? : Option Expr
  /-- The global information of the declarations. -/
  globalsE : Expr
  /-- The callees that release before partial applications. -/
  papCallees : List Name
  /-- The members whose bodies apply closures. -/
  others : Array Module.Member
  /-- The functions that the claim partially applies. -/
  papNames : List Name
  /-- The profile of the partial applications. -/
  papProfileE : Expr
  /-- The parameters of `ClosureBodyReady`, the callee at index 14. -/
  bodyParameters : Array Expr
  /-- The certificate of the program of the claim. -/
  certificateE : Expr
  /-- The program of the claim. -/
  programE : Expr
  /-- The runtime of the claim. -/
  runtimeE : Expr
  /-- The projection identifiers. -/
  idsE : Expr
  /-- The declarations of the module. -/
  moduleDeclarations : Expr
  /-- The primitives of the source model. -/
  primitivesE : Expr
  /-- The function map of the claim. -/
  functionsE : Expr
  /-- The profile of the bodies. -/
  profileE : Expr
  /-- The runtime header of the profile. -/
  headerE : Expr
  /-- The module of the call targets of the members and of the header. -/
  moduleE : Expr
  /-- The names of those targets. -/
  targetNames : Array (Option Name)
  /-- The module of one call target per callee among `others`. -/
  othersModuleE : Expr
  /-- The witness texts of the bodies after the steps. -/
  texts : IO.Ref (Array String)

/-- `CalleeBodyReadyAt … true` of a body over a generated callee, by one kernel evaluation of
`BodyModule.validateAt` on the witness of the search; the proof and the witness. -/
def Tools.readyAt (tools : Tools) (callee body : Expr) (bodyName : Name) :
    TermElabM (Expr × Expr × String) := do
  let { certificateE, programE, runtimeE, idsE, moduleDeclarations, primitivesE, functionsE, profileE,
        moduleE, targetNames, .. } := tools
  let search : Body.SearchContext :=
    { profile := profileE, module := moduleE, P := moduleDeclarations, callee, targetNames,
      checkNodes := false, counted := true }
  let (witness, holes) ← (Body.search search body).run #[]
  unless holes.isEmpty do
    throwError "counted: the witness {Body.witnessFormat witness} of {bodyName} has holes"
  let witnessE ← Body.witnessExpr witness
  let valid ← mkAppM ``BodyModule.validateAt
    #[profileE, moduleE, moduleDeclarations, callee, mkConst ``Bool.true, witnessE, body]
  let validEq ← mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    (← mkEq valid (mkConst ``Bool.true))
  let type ← mkAppM ``CalleeBodyReadyAt
    #[certificateE, programE, runtimeE, idsE, moduleDeclarations, primitivesE, functionsE,
      callee, mkConst ``Bool.true,
      (← mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkConst ``Clight.Ident]) []), body]
  let goal ← mkFreshExprMVar type
  Body.applyWith goal.mvarId! ``BodyModule.validateAt_sound #[validEq]
  return (type, ← instantiateMVars goal, toString (Body.witnessFormat witness))

/-- The proof of `ClosureBodyReady` of the body of `name` over the generated callee `calleeE`
before the steps `steps`, from the proof `base` of the body after them. -/
def Tools.foldStepsAt (tools : Tools) (calleeE : Expr) (name : Name) (steps : Array ClosureStep)
    (base : Expr) : TermElabM Expr := do
  let { context, built?, globalsE, papCallees, others, papNames, papProfileE, bodyParameters, certificateE,
        programE, .. } := tools
  let bodyParameters := bodyParameters.set! 14 calleeE
  let mut proof := base
  for step in steps.reverse do
    match step with
    | .apply declaration next closure arguments size =>
      proof ← applicationReady bodyParameters declaration next closure arguments size proof
        built?
    | .natural declaration next literal =>
      proof ← naturalReady bodyParameters globalsE declaration next literal proof built?
    | .box declaration next sourceType valueId =>
      proof ← boxReady bodyParameters programE declaration next sourceType valueId proof
        built?
    | .constructor declaration next info arguments =>
      proof ← constructorReady bodyParameters programE declaration next info arguments proof
        built?
    | .scalarSet objectId valueId wordIndex offset type next =>
      proof ← scalarSetReady bodyParameters programE objectId valueId wordIndex offset type
        next proof built?
    | .increment objectId count check next =>
      proof ← incrementReady bodyParameters programE objectId count check next proof built?
    | .projection declaration next =>
      let some built := built?
        | throwError "counted: a projection at the head of {name} off the header"
      proof ← projectionReady bodyParameters certificateE built declaration next proof
    | .decrement .. => throwError "counted: a release after the last release of {name}"
    | .boxedScalar declaration next index valueShape =>
      proof ← boxedScalarReady bodyParameters globalsE declaration next index valueShape
        proof built?
    | .branch .. => throwError "counted: a case block before an application of {name}"
    | .pap declaration next value function =>
      -- at the input of `f`, or of the pap callee `name` among `others`
      let some inputE := if name == context.f then some context.inputE else
          if papCallees.contains name then
            (others.find? fun (other : Module.Member) => other.name == name).map
              fun (other : Module.Member) => other.input
          else none
        | throwError "counted: a partial application in {name}, whose body applies closures"
      proof ← papReady bodyParameters inputE papProfileE declaration next value
        papNames function proof
    | .unbox declaration next valueId scalar =>
      let some built := built?
        | throwError "counted: an unbox at the head of {name} off the header"
      proof ← unboxReady bodyParameters certificateE built declaration next valueId scalar
        proof
    | .scalarLiteral declaration next literal =>
      proof ← scalarLiteralReady bodyParameters globalsE declaration next literal proof
    | .call .. => throwError "counted: a call before the last step of {name}"
    | .contractLet .. => throwError "counted: a contract call at the head of {name}"
    | .natArithApply .. =>
      throwError "counted: a Nat.sub let before a closure application at the head of {name}"
  return proof

/-- `ClosureBodyReadyOn.counted` of a body of `name` over the generated callee `calleeE`, by one
kernel evaluation of `BodyModule.validateAt`. -/
def Tools.countedReadyAt (tools : Tools) (calleeE : Expr) (name : Name) (body : Expr) :
    TermElabM (Expr × String) := do
  let { bodyParameters, .. } := tools
  let readyAt := tools.readyAt
  let (_, bodyProof, text) ← readyAt calleeE body name
  return (mkAppN (mkConst ``ClosureBodyReadyOn.counted)
    (bodyParameters.set! 14 calleeE ++ #[mkConst ``Bool.true, body, bodyProof]), text)

/-- `e = right` by `Eq.refl right`, checked by the kernel. -/
def reflProof (equation : Expr) : MetaM Expr := do
  let some (sort, _, right) := equation.eq?
    | throwError "counted: unexpected equation {equation}"
  mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [← getLevel sort]) sort right) equation

/-- The predicate `p` of a premise `∀ x ∈ l, p x`. -/
def memberPredicate (type : Expr) : MetaM Expr := do
  let .forallE name domain (.forallE _ _ body _) _ := type
    | throwError "counted: unexpected premise {type}"
  if body.hasLooseBVar 0 then throwError "counted: unexpected premise {type}"
  return .lam name domain (body.lowerLooseBVars 1 1) .default

/-- A `cases` block: the constructor application `block` (`ClosureBodyReadyOn.scalarIf`,
`ClosureOwnedBodyReady.scalarIf` or `ClosureCasesReadyWith.objectCases`, at its parameters,
indices and block) with its `count` premises: the equations before the last two by
`Eq.refl`, the join points of the arms by `Eq.refl` and the proofs `armProofs` of the arms. -/
def casesReady (block : Expr) (count : Nat) (armProofs : List (Expr × Expr)) :
    TermElabM Expr := do
  let premiseTypes ← forallBoundedTelescope (← inferType block) (some count)
    fun premises _ => premises.mapM fun premise => Meta.inferType premise
  let some armsType := premiseTypes.back?
    | throwError "counted: unexpected statement of {block}"
  let some joinsType := premiseTypes[count - 2]?
    | throwError "counted: unexpected statement of {block}"
  let alternativeType := joinsType.bindingDomain!
  let joins ← memberPredicate joinsType
  let joinsProofs ← armProofs.mapM fun (alternative, _) => do
    return (alternative, ← reflProof (mkApp joins alternative).headBeta)
  return mkAppN block
    ((← (premiseTypes.extract 0 (count - 2)).mapM fun equation => reflProof equation) ++
      #[← Module.forallMem alternativeType joins joinsProofs,
        ← Module.forallMem alternativeType (← memberPredicate armsType) armProofs])

/-- A `cases` block: the constructor `constructor` (`ClosureBodyReadyOn.scalarIf` or
`ClosureOwnedBodyReady.scalarIf`, after its default indices `ownedAfterDefault` and
`ownedNatsDefault` and the indices `extra`) on the C `if` route,
`ClosureOwnedBodyReady.scalarSwitch` for the latter on the C `switch` route, with the
discriminant type and the route by `Eq.refl` (`casesReady`). At `some nats`
(`scalarIfReadyAt`), the owned constructors are at the call map `nats` instead of
`ownedNatsDefault`, the map of arms that read `Nat.sub` lets. -/
def scalarIfReadyAt (nats? : Option Expr) (parameters : Array Expr) (constructor : Name)
    (extra : Array Expr) (typeName resultType discriminant alternatives : Expr)
    (armProofs : List (Expr × Expr)) : TermElabM Expr := do
  let parameters ← if constructor == ``ClosureOwnedBodyReady.scalarIf then
    pure ((parameters.push (← ownedAfterDefault)).push (← match nats? with
      | some nats => pure nats
      | none => ownedNatsDefault))
  else pure parameters
  let constructor ← if ← Body.kernelTrue
      (mkApp (mkConst ``EmitC.SemanticBridge.caseAlternativesUseSwitch) alternatives) then
    if constructor == ``ClosureOwnedBodyReady.scalarIf then
      pure ``ClosureOwnedBodyReady.scalarSwitch
    else throwError "counted: a case block on the C switch route without a release"
  else pure constructor
  casesReady (mkAppN (mkConst constructor)
    (parameters ++ extra ++ #[typeName, resultType, discriminant, alternatives])) 4
    armProofs

/-- A head `cases` block on a parameter of object type: `ClosureCasesReadyWith.objectCases` at
the parameters `parameters` and `false`, after the indices `extra`, at the tagged locals
`tagged` and the shared ones `shared`, with the discriminant among the tagged locals by
`memberProof`, the object-tag layer of the header and its object type by `Eq.refl`
(`casesReady`). Each arm is `ClosureCasesReadyWith.owned` of the proof `armProofs` of its
body after its shared releases (`arms`), under one `ClosureCasesReadyWith.decrementShared`
per release, at the decrement declarations of the header, its local among the shared locals
before it (`List.erase`) by `memberProof`. -/
def Tools.objectCasesReadyAt (tools : Tools) (parameters : Array Expr) (tagged shared : Expr)
    (arms : Array (Array (Expr × Expr × Expr) × Expr)) (extra : Array Expr)
    (typeName resultType discriminant alternatives : Expr) (armProofs : List (Expr × Expr)) :
    TermElabM Expr := do
  let { built?, certificateE, programE, runtimeE, .. } := tools
  let some member ← memberProof discriminant tagged
    | throwError "counted: the discriminant of the head case block is not tagged"
  let some built := built? | throwError "counted: an object case block off the header"
  let includes ← closureDataIncludes (← Term.exprToSyntax programE) true (some runtimeE)
  let builtS ← Term.exprToSyntax built
  let layerS ← `(CertiLean.CompCert.V318.Concrete.Runtime.ObjectTagLayer.header
    $(← Term.exprToSyntax certificateE) [] $builtS ($includes).isScalar)
  let layer ← Term.elabTermEnsuringType layerS
    (mkApp2 (mkConst ``ObjectTagLayer) programE runtimeE)
  Term.synthesizeSyntheticMVarsNoPostponing
  let mut casesProofs := #[]
  for (alternative, armProof) in armProofs, (releases, armCode) in arms do
    let mut before := #[]
    let mut after := shared
    for (objectId, _, _) in releases do
      before := before.push after
      after ← mkAppM ``List.erase #[after, objectId]
    let mut proof := mkAppN (mkConst ``ClosureCasesReadyWith.owned)
      (parameters.push (mkConst ``Bool.false) ++ extra ++ #[tagged, after, armCode, armProof])
    for (objectId, check, next) in releases.reverse, sharedBefore in before.reverse do
      proof ← letReady ``ClosureCasesReadyWith.decrementShared
        (parameters.push (mkConst ``Bool.false))
        (extra ++ #[tagged, sharedBefore, objectId, check, next])
        #[← `(⟨fun step => step, fun step => step⟩),
          ← `(Classical.choice (CertiLean.EndToEnd.inlineDecrementHeader $builtS)),
          ← `(($includes).refCount)]
        #[fun _ => do
          let some member ← memberProof objectId sharedBefore
            | throwError "counted: the released local {objectId} is not shared"
          return member] proof
    casesProofs := casesProofs.push (alternative, proof)
  casesReady (mkAppN (mkConst ``ClosureCasesReadyWith.objectCases)
    (parameters.push (mkConst ``Bool.false) ++ extra ++ #[tagged, shared, discriminant,
      typeName, resultType, alternatives, member, ← instantiateMVars layer])) 3
    casesProofs.toList

/-- `ClosureBodyReadyOn.ofCheckCall` of a call `let y := g ys` (`declaration`, before `next`) of
the callee `function` among `others` in the body of `name` over the generated callee
`calleeE`: the call check of `othersModuleE` at the target of `function` and the ordinary
call mode of `function` by `Eq.refl`, checked by the kernel, and `next` by one kernel
evaluation of `BodyModule.validateAt`. -/
def Tools.callReady (tools : Tools) (calleeE : Expr) (name : Name) (declaration next : Expr)
    (function : Name) : TermElabM Expr := do
  let { others, bodyParameters, programE, runtimeE, moduleDeclarations, profileE, headerE, othersModuleE,
        texts, .. } := tools
  let readyAt := tools.readyAt
  let some index := others.findIdx? (·.name == function)
    | throwError "counted: {name} calls {function}, which is not a callee of the module"
  let checkedE ← mkAppM ``BodyModule.checkCall
    #[profileE, othersModuleE, moduleDeclarations, calleeE, mkNatLit index, declaration, next]
  let ordinaryE := mkApp2 (mkConst ``ordinaryCall)
    (mkApp3 (mkConst ``GeneratedCallee.directContext) programE runtimeE calleeE)
    (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration)
  unless ← Body.kernelTrue checkedE do
    throwError "counted: the call of {function} in {name} fails the call check"
  unless ← Body.kernelTrue ordinaryE do
    throwError "counted: the call of {function} in {name} is not an ordinary call"
  let trueE := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let (_, nextProof, text) ← readyAt calleeE next name
  texts.modify (·.push text)
  return mkAppN (mkConst ``ClosureBodyReadyOn.ofCheckCall)
    (bodyParameters.set! 14 calleeE ++ #[headerE, profileE, othersModuleE, mkNatLit index,
      declaration, next, mkConst ``Bool.true,
      ← mkExpectedTypeHint trueE (← mkEq checkedE (mkConst ``Bool.true)),
      ← mkExpectedTypeHint trueE (← mkEq ordinaryE (mkConst ``Bool.true)), nextProof])

/-- `ClosureBodyReady` of the steps `armSteps` and the body `armTail` after them in the body of
`name` over `calleeE`; steps that end with a call (`ClosureStep.call`) by `callReady`. -/
def Tools.armReadyAt (tools : Tools) (calleeE : Expr) (name : Name) (armSteps : Array ClosureStep)
    (armTail : Expr) : TermElabM Expr := do
  let { texts, .. } := tools
  let foldStepsAt := tools.foldStepsAt
  let countedReadyAt := tools.countedReadyAt
  let callReady := tools.callReady
  if let some (.call declaration next function) := armSteps.back? then
    return ← foldStepsAt calleeE name armSteps.pop
      (← callReady calleeE name declaration next function)
  let (armBase, text) ← countedReadyAt calleeE name armTail
  texts.modify (·.push text)
  foldStepsAt calleeE name armSteps armBase

/-- `ClosureBodyReady` of the steps `steps` and the body `stepsTail` after them in the body of
`name` over `calleeE`; a `cases` block after them (`ClosureStep.branch`) is
`ClosureBodyReadyOn.scalarIf` over its arms. -/
def Tools.stepsReadyAt (tools : Tools) (calleeE : Expr) (name : Name) (steps : Array ClosureStep)
    (stepsTail : Expr) : TermElabM Expr := do
  let { bodyParameters, .. } := tools
  let foldStepsAt := tools.foldStepsAt
  let armReadyAt := tools.armReadyAt
  let scalarIfReady := scalarIfReadyAt none
  match steps.back? with
  | some (.branch typeName resultType discriminant alternatives arms) =>
    let mut armProofs : List (Expr × Expr) := []
    for (alternative, _, armSteps, armTail) in arms do
      armProofs := armProofs ++ [(alternative, ← armReadyAt calleeE name armSteps armTail)]
    foldStepsAt calleeE name steps.pop (← scalarIfReady (bodyParameters.set! 14 calleeE)
      ``ClosureBodyReadyOn.scalarIf #[] typeName resultType discriminant alternatives armProofs)
  | _ => armReadyAt calleeE name steps stepsTail

/-- A premise `∀ {f}, f ∈ [] → …` on the partially applied functions, at none. -/
def noPaps (type : Expr) : TermElabM Expr := do
  let proof ← Term.elabTermEnsuringType (← `(fun mem => nomatch mem)) type
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars proof

end CertiLean.Tactic.Certify.Counted
