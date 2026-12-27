/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Counted.Steps

/-!
# The callees of the counted closure route

What `Tactic.Certify.Counted.certifyClosure` decided about a claim, `Plan`, and the body theorems of the
callees whose bodies apply closures, with the premises of the claim about them: `callsProofs` when the callees
release nothing before their applications, `ownedCallProof` when they release owned parameters.
-/

public meta section

namespace CertiLean.Tactic.Certify.Counted

open Lean Meta Elab
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-- What the route decided about the claim before it proves the bodies. -/
structure Plan where
  /-- The hooks that add the theorems. -/
  hooks : Module.Hooks
  /-- The namespace of the certificates. -/
  ns : Name
  /-- The type of an input. -/
  inputType : Expr
  /-- The callees whose bodies apply closures, by name. -/
  calleeNames : List Name
  /-- All members but `f`. -/
  allMembers : Array Module.Member
  /-- The inputs of the members whose bodies apply no closure. -/
  membersE : Expr
  /-- The inputs of `others`. -/
  othersE : Expr
  /-- The generated callee of a member over a program and a runtime. -/
  calleeOf : Module.Member → Expr → Expr → MetaM Expr
  /-- The predicate on parameters of the given names. -/
  selecting : List Name → MetaM Expr
  /-- The theorem of the claim. -/
  claim : Expr
  /-- The premises of the claim. -/
  premises : Array Expr
  /-- The call relation. -/
  call : Expr
  /-- The premise on applications that keep values ready. -/
  keeps? : Option Expr
  /-- The statement of the body. -/
  bodyReadyType : Expr
  /-- With owned calls, the premise of the body: the refinement of the module. -/
  refinesType : Expr
  /-- That premise at the pointed relation. -/
  refinesAtType? : Option Expr
  /-- The parameters of `ClosureOwnedBodyReady`. -/
  closureParameters : Array Expr
  /-- The proof that the definition names of the program are distinct. -/
  namesNodupE : Expr
  /-- The proof of an equation by `Eq.refl`. -/
  reflOf : Expr → MetaM Expr
  /-- Whether `f` calls a callee among `others`. -/
  calls : Bool
  /-- Whether such a callee releases owned parameters. -/
  ownedCalls : Bool
  /-- The call of an owned callee: declaration, next code, callee, passed locals, arguments. -/
  ownedCall : Option (Expr × Expr × Name × Array Expr × Expr)
  /-- Per callee, its steps, the body after them, its released and its applied parameters. -/
  otherHeads : Array (Array ClosureStep × Expr × Array Name × Array Name)
  /-- Per callee, the tree of its `cases` blocks. -/
  otherPaths : Array (Option (PathsTree × Array Name))
  /-- Whether the claim is at the pointed relation. -/
  pointed : Bool
  /-- Whether the claim has partial applications. -/
  papsSome : Bool
  /-- Whether a closure application comes before the `cases` part. -/
  applyCases : Bool
  /-- That application and the block after it. -/
  applyHead? : Option (ClosureStep × ClosureStep)
  /-- The steps before it. -/
  applyLeading : Array ClosureStep
  /-- Whether the head of the body releases owned parameters. -/
  owned : Bool
  /-- Whether the body is certified by `ClosureCasesReady`. -/
  ownedRoute : Bool
  /-- The steps of the owned head. -/
  ownedSteps : Array ClosureStep
  /-- The steps after it. -/
  closureSteps : Array ClosureStep
  /-- Whether the head is one `cases` block on a parameter of object type. -/
  cases : Bool
  /-- The tree of the blocks of the head. -/
  pathsHead : Option (PathsTree × Array Name)
  /-- The spines of that tree. -/
  spines? : Option Expr
  /-- Whether the claim has a contract prefix. -/
  contract : Bool
  /-- The `Nat.sub` function of the lowered file, when the body needs it. -/
  natSub? : Option Calls.NatArithNode
  /-- Whether a released parameter is a closure. -/
  closures : Bool
  /-- The names of the owned parameters. -/
  keptNames : Array Name
  /-- The names of the shared parameters. -/
  sharedNames : Array Name
  /-- The names of the tagged parameters. -/
  taggedNames : List Name
  /-- The number of nonpersistent increments of the body. -/
  increments : Nat
  /-- The profile, as the docstrings name it. -/
  profileText : String
  /-- The program, as the docstrings name it. -/
  programText : String
  /-- The runtime, as the docstrings name it. -/
  runtimeText : String

/-- The body theorem of each callee among `others`, whose body applies closures, and the
premises `closureCallees` (`⟨callee, rfl, rfl, lookup, bodyReady call, pointers⟩` for each,
at the statement), `unlinked` (`rfl` for each) and the empty `pointers` of `f`. -/
def callsProofs (tools : Tools) (plan : Plan) :
    TermElabM (Array Expr × Array (Name × Nat)) := do
  let { context, others, bodyParameters, programE, runtimeE, texts, .. } := tools
  let { hooks, ns, inputType, calleeNames, calleeOf, claim, premises, call, bodyReadyType, closureParameters,
        reflOf, calls, ownedCalls, pointed, profileText, programText, runtimeText, .. } := plan
  let stepsReadyAt := tools.stepsReadyAt
  let mut theorems : Array (Name × Nat) := #[]
  let mut callsProofs : Array Expr := #[]
  if calls && !ownedCalls then
    let (some closureCallees, some unlinked, some fPointers) :=
        (premises[6]?, premises[7]?, premises[10]?)
      | throwError "counted: unexpected statement of {claim}"
    let closureType ← inferType closureCallees
    let .forallE otherName otherType (.forallE _ _ otherCalleeType _) _ := closureType
      | throwError "counted: unexpected statement {closureType}"
    if otherCalleeType.hasLooseBVar 0 then
      throwError "counted: unexpected statement {closureType}"
    let q := Expr.lam otherName otherType (otherCalleeType.lowerLooseBVars 1 1) .default
    let unlinkedType ← inferType unlinked
    let .forallE linkName linkType (.forallE _ _ lookupNone _) _ := unlinkedType
      | throwError "counted: unexpected statement {unlinkedType}"
    if lookupNone.hasLooseBVar 0 then
      throwError "counted: unexpected statement {unlinkedType}"
    let r := Expr.lam linkName linkType (lookupNone.lowerLooseBVars 1 1) .default
    let mut otherProofs : List (Expr × Expr) := []
    let mut unlinkedProofs : List (Expr × Expr) := []
    for other in others do
      let otherCalleeE ← calleeOf other programE runtimeE
      let otherCode := mkApp (mkConst ``Closing.Input.code) other.input
      let (otherSteps, otherTail) ← closureApplications context.header calleeNames otherCode
      if otherSteps.isEmpty then
        throwError "counted: the body of {other.name} does not start with closure applications"
      let start := (← texts.get).size
      let value ← closureBodyReady (closureParameters.set! 14 otherCalleeE) bodyParameters[16]!
        otherCode (← stepsReadyAt otherCalleeE other.name otherSteps otherTail)
      let otherText := "` and `".intercalate ((← texts.get).extract start).toList
      let type := mkAppN bodyReadyType.getAppFn
        ((bodyParameters.set! 14 otherCalleeE).push otherCode)
      let heartbeats ← hooks.addTheorem other.bodyReady (← mkForallFVars #[call] type)
        (← mkLambdaFVars #[call] value)
        s!"The body of `{other.name}`, a callee of `{context.f}` whose body applies closures, \
          is certified by `ClosureBodyReady` over the generated callee of its readiness, for \
          the runtime {runtimeText} of {programText}, the module of the declarations \
          `{ns ++ `callee}`s, the function map `Closing.moduleLinkedFunctions` of the members \
          whose bodies apply no closures, the closure map `Closing.moduleFunctions` of the \
          callees whose bodies apply closures and the top-half primitives with the closure \
          applications `MatchedApplyClosure call`, for every call relation `call`: its \
          {otherSteps.size} step(s) as for `{context.f}`, then one kernel evaluation of \
          `BodyModule.validateAt` at `counted = true` under the profile `{profileText}` on \
          the witness `{otherText}` (`BodyModule.validateAt_sound`)."
      theorems := theorems.push (other.bodyReady, heartbeats)
      let .app (.app (.const ``Exists levels) generatedType) exists_ :=
          (mkApp q other.input).headBeta
        | throwError "counted: unexpected statement {closureType}"
      let some (declarationEq, rest) := (exists_.beta #[otherCalleeE]).and?
        | throwError "counted: unexpected statement {closureType}"
      let some (contextEq, rest') := rest.and?
        | throwError "counted: unexpected statement {closureType}"
      let some (lookupType, rest'') := rest'.and?
        | throwError "counted: unexpected statement {closureType}"
      let proof := mkApp4 (mkConst ``And.intro) declarationEq rest (← reflOf declarationEq)
        (mkApp4 (mkConst ``And.intro) contextEq rest' (← reflOf contextEq)
          (mkApp4 (mkConst ``And.intro) lookupType rest'' (Module.lookupOf other)
            (← calleeReady pointed rest'' (mkApp (mkConst other.bodyReady) call) noPaps)))
      otherProofs := otherProofs ++
        [(other.input, mkApp4 (mkConst ``Exists.intro levels) generatedType exists_
          otherCalleeE proof)]
      unlinkedProofs := unlinkedProofs ++
        [(other.input, ← reflOf (mkApp r other.input).headBeta)]
    callsProofs := #[← Module.forallMem inputType q otherProofs,
      ← Module.forallMem inputType r unlinkedProofs] ++
        (← if pointed then pure #[] else do pure #[← noPaps (← inferType fPointers)])
  return (callsProofs, theorems)

/-- With `ownedCalls`: the body theorem of each callee among `others`, `ClosureCasesReady` on the
parameters that it releases (`ClosureCasesReadyWith.owned` of `ownedReady` of its owned head,
or of `ClosureOwnedBodyReady.closure` without one), the premises `unlinked` (`rfl` for each)
and the empty `pointers` of `f`, and the proof of the body of `f`: under the premise
`refines`, `ClosureCasesReadyWith.owned` of `ClosureOwnedBodyReady.ofCheckCall` of its call,
with the call check over the closure map `Closing.moduleFunctions` of `others` and the
ordinary call mode by `Eq.refl`, the callee's membership in the module by
`List.mem_map_of_mem`, the distinct names of the passed locals and the callee's
parameter names by `decide`, the passed locals among the owned ones by `memberProof`, and
the remaining equations by `Eq.refl`, all checked by the kernel. -/
def ownedCallProof (tools : Tools) (plan : Plan) (ownedCallNext : Option Expr) :
    TermElabM (Option Expr × Array Expr × Array (Name × Nat)) := do
  let { context, built?, globalsE, others, certificateE, programE, runtimeE, moduleDeclarations, profileE,
        headerE, texts, .. } := tools
  let { hooks, ns, inputType, membersE, othersE, calleeOf, selecting, claim, premises, call, keeps?,
        bodyReadyType, refinesType, refinesAtType?, closureParameters, namesNodupE, reflOf, ownedCalls,
        ownedCall, otherHeads, otherPaths, pointed, papsSome, applyCases, profileText, programText,
        runtimeText, .. } := plan
  let objectCasesReadyAt := tools.objectCasesReadyAt
  let armReadyAt := tools.armReadyAt
  let stepsReadyAt := tools.stepsReadyAt
  let scalarIfReady := scalarIfReadyAt none
  let calleeE := tools.bodyParameters[14]!
  let mut theorems : Array (Name × Nat) := #[]
  let mut callsProofs : Array Expr := #[]
  let mut ownedCallProof : Option Expr := none
  if ownedCalls then
    let (some unlinked, some fPointers) := (premises[6]?, premises[10]?)
      | throwError "counted: unexpected statement of {claim}"
    let some built := built? | throwError "counted: a call of an owned callee off the header"
    let unlinkedType ← inferType unlinked
    let .forallE linkName linkType (.forallE _ _ lookupNone _) _ := unlinkedType
      | throwError "counted: unexpected statement {unlinkedType}"
    if lookupNone.hasLooseBVar 0 then
      throwError "counted: unexpected statement {unlinkedType}"
    let r := Expr.lam linkName linkType (lookupNone.lowerLooseBVars 1 1) .default
    let nilE ← mkListLit (mkConst ``FVarId) []
    -- A callee over `calleeE` of body `code` whose steps are one `cases` block that releases,
    -- with or without partial applications in the module, whose alternatives all name
    -- constructors within the limits (`ctorAltsCheck`, by the kernel) and whose discriminant is
    -- among its tagged locals `discriminantTagged` (a parameter of object type, by
    -- `memberProof`): the block (the kernel's head normal form of `code`), those tagged locals
    -- and its arms with no shared release; `none` for any other callee.
    let casesCallee? (calleeE code : Expr) (steps : Array ClosureStep) :
        TermElabM (Option (Expr × Expr × Array (Array (Expr × Expr × Expr) × Expr))) := do
      let #[.branch _ _ discriminant alternatives arms] := steps | return none
      unless (ownedPrefix steps).size == 1 do return none
      let (``Code.cases, #[_, casesE]) := (← Body.kernelWhnf code).getAppFnArgs | return none
      unless ← Body.kernelTrue (mkApp (mkConst ``ctorAltsCheck) alternatives) do return none
      let calleeS ← Term.exprToSyntax calleeE
      let casesS ← Term.exprToSyntax casesE
      let taggedT ← Term.elabTerm (← `(((($calleeS).declaration.params.toList.filter
        (discriminantTagged ($casesS).discr)).map Lean.Compiler.LCNF.Param.fvarId))) none
      Term.synthesizeSyntheticMVarsNoPostponing
      let taggedT ← instantiateMVars taggedT
      let some _ ← memberProof discriminant taggedT | return none
      return some (casesE, taggedT, arms.map fun (_, armCode, _, _) => (#[], armCode))
    let mut calleeCases :
        Array (Option (Expr × Expr × Array (Array (Expr × Expr × Expr) × Expr))) := #[]
    let mut unlinkedProofs : List (Expr × Expr) := []
    for other in others, (otherSteps, otherTail, released, _) in otherHeads,
        paths? in otherPaths do
      let otherCalleeE ← calleeOf other programE runtimeE
      let otherCode := mkApp (mkConst ``Closing.Input.code) other.input
      if otherSteps.isEmpty && paths?.isNone then
        throwError "counted: the body of {other.name} does not start with closure applications"
      if otherSteps.any (· matches .call ..) then
        throwError "counted: {other.name} calls a function whose body applies closures"
      let parametersAt := closureParameters.set! 14 otherCalleeE
      let keepT ← selecting released.toList
      let calleeS ← Term.exprToSyntax otherCalleeE
      let keepS ← Term.exprToSyntax keepT
      let ownedT ← Term.elabTerm
        (← `(((($calleeS).declaration.params.toList.filter $keepS).map
          Lean.Compiler.LCNF.Param.fvarId))) none
      Term.synthesizeSyntheticMVarsNoPostponing
      let ownedT ← instantiateMVars ownedT
      let head := ownedPrefix otherSteps
      let start := (← texts.get).size
      let restReady := stepsReadyAt otherCalleeE other.name
        (otherSteps.extract head.size otherSteps.size) otherTail
      -- A `cases` callee (`casesCallee?`): its block is `ClosureCasesReadyWith.objectCases` at
      -- its tagged locals (`objectCasesReadyAt`), which is then its theorem.
      let block ← if paths?.isSome then pure none
        else casesCallee? otherCalleeE otherCode otherSteps
      calleeCases := calleeCases.push block
      -- A tree of `cases` blocks (`otherPaths`): `pathsReady` at its tagged locals
      -- `pathsTagged`, which is then its theorem.
      let taggedT? ← paths?.mapM fun _ => pathsTaggedLocals otherCalleeE otherCode
      let ownedProof ← if let (some (tree, _), some taggedT) := (paths?, taggedT?) then do
          let layer ← objectTagLayer programE runtimeE certificateE built
          pathsReady parametersAt programE certificateE built globalsE keeps? taggedT
            layer casesReady (stepsReadyAt otherCalleeE other.name)
            (armReadyAt otherCalleeE other.name)
            (scalarIfReady parametersAt ``ClosureOwnedBodyReady.scalarIf) ownedT nilE tree
        else if head.isEmpty then
          ownedClosureReady parametersAt ownedT nilE otherCode (← restReady)
        else do
          ownedReady parametersAt programE certificateE built ownedT nilE globalsE keeps? head
            restReady (armReadyAt otherCalleeE other.name)
            (match block with
              | some (_, taggedT, arms) => objectCasesReadyAt parametersAt taggedT nilE arms
              | none => scalarIfReady parametersAt ``ClosureOwnedBodyReady.scalarIf)
      let otherText := "` and `".intercalate ((← texts.get).extract start).toList
      let casesIndices := #[ownedT, nilE,
        ((taggedT?.orElse fun _ => block.map (·.2.1))).getD nilE, nilE, otherCode]
      let after ← lastIndex pointed programE runtimeE otherCalleeE
      let type := mkAppN (mkConst ``ClosureCasesReady) ((parametersAt ++ casesIndices).push after)
      let value ← if paths?.isSome then (if pointed then casesAt after ownedProof
          else pure ownedProof) else (casesOwned pointed block.isSome
        parametersAt (mkConst ``Bool.false) casesIndices after ownedProof)
      let headText := if paths?.isSome then "its tree of `cases` blocks on the object \
          parameters that every path inspects (`pathsTagged`) as \
          `ClosureCasesReadyWith.objectCases`, the releases before them as \
          `ClosureCasesReadyWith.decrementOwned` and the owned heads of the other bodies as for \
          an owned body (`ownedReady`)"
        else if block.isSome then "its `cases` block on the object parameter that it \
          tags (`discriminantTagged`) as `ClosureCasesReadyWith.objectCases`, the owned heads \
          of its arms as for an owned body (`ownedReady`)"
        else "its owned head as for an owned body (`ownedReady`)"
      let heartbeats ← hooks.addTheorem other.bodyReady
        (← mkForallFVars (#[call] ++ keeps?.toArray) type)
        (← mkLambdaFVars (#[call] ++ keeps?.toArray) value)
        s!"The body of `{other.name}`, a callee of `{context.f}` whose body applies closures, \
          is certified by `ClosureCasesReady` on the owned parameters {released.toList} that \
          it releases, over the generated callee of \
          its readiness, for the runtime {runtimeText} of {programText}, the module of the \
          declarations `{ns ++ `callee}`s, the function map `Closing.moduleLinkedFunctions` of \
          the members whose bodies apply no closures and the top-half primitives with the \
          closure applications `MatchedApplyClosure call`, for every call relation `call`: \
          {headText}, then its {otherSteps.size - head.size} \
          step(s) as for `{context.f}`, then one kernel evaluation of `BodyModule.validateAt` at \
          `counted = true` under the profile `{profileText}` on the witness `{otherText}` \
          (`BodyModule.validateAt_sound`)."
      theorems := theorems.push (other.bodyReady, heartbeats)
      unlinkedProofs := unlinkedProofs ++
        [(other.input, ← reflOf (mkApp r other.input).headBeta)]
    callsProofs := #[← Module.forallMem inputType r unlinkedProofs]
    -- With partial applications in the callees, or `pointed`, `pointers` stays a premise.
    unless papsSome || pointed do
      callsProofs := callsProofs.push (← noPaps (← inferType fPointers))
    -- The call of `f`.
    let (some (declaration, next, function, passed, argumentsE), some nextProof) :=
        (ownedCall, ownedCallNext)
      | throwError "counted: no call in {context.f}"
    let some index := others.findIdx? (·.name == function)
      | throwError "counted: {context.f} calls {function}, which is not a callee of the module"
    let some target := others[index]?
      | throwError "counted: {context.f} calls {function}, which is not a callee of the module"
    let some (_, _, released, _) := otherHeads[index]?
      | throwError "counted: {context.f} calls {function}, which is not a callee of the module"
    let targetE ← calleeOf target programE runtimeE
    let targetsE := mkApp (mkConst ``Closing.moduleFunctions) othersE
    let targetModuleE := mkApp3 (mkConst ``BodyModule.ofTargets) programE targetsE
      (← mkListLit (mkApp2 (mkConst ``CallTarget) programE targetsE)
        ((← Module.memberTargets others targetsE namesNodupE) programE))
    let joinedE ← Body.joinedCallee calleeE
    let checkedE ← mkAppM ``BodyModule.checkCall
      #[profileE, targetModuleE, moduleDeclarations, joinedE, mkNatLit index, declaration,
        next]
    unless ← Body.kernelTrue checkedE do
      throwError "counted: the call of {function} in {context.f} fails the call check"
    let ordinaryE := mkApp2 (mkConst ``ordinaryCall)
      (mkApp3 (mkConst ``JoinedCallee.directContext) programE runtimeE joinedE)
      (mkApp2 (mkConst ``LetDecl.value) (mkConst ``Purity.impure) declaration)
    unless ← Body.kernelTrue ordinaryE do
      throwError "counted: the call of {function} in {context.f} is not an ordinary call"
    let arguments := bodyReadyType.getAppArgs
    let ownedE := arguments[16]!
    let passedE ← mkListLit (mkConst ``FVarId) passed.toList
    let memE ← Module.memAt inputType (others.toList.map (·.input)) index
    let memberE ← Term.elabTerm (← `(List.mem_map_of_mem
      (f := CertiLean.EndToEnd.Closing.Input.declaration)
      (List.mem_append_right $(← Term.exprToSyntax membersE) $(← Term.exprToSyntax memE))))
      none
    Term.synthesizeSyntheticMVarsNoPostponing
    let memberE ← instantiateMVars memberE
    let keepT ← selecting released.toList
    let subProof (type : Expr) : TermElabM Expr := do
      let p ← memberPredicate type
      Module.forallMem (mkConst ``FVarId) p (← passed.toList.mapM fun fvarId => do
        let some member ← memberProof fvarId ownedE
          | throwError "counted: {context.f} passes {fvarId}, which it does not own"
        return (fvarId, member))
    let given (value : Expr) : Expr → TermElabM Expr := fun _ => pure value
    let decided (type : Expr) : TermElabM Expr := mkDecideProof type
    let reflexive (type : Expr) : TermElabM Expr := reflProof type
    let leaf (type : Expr) : TermElabM Expr := closureLeafProof type
    -- The theorem `name` at the section parameters and the values of `values` for its next
    -- binders, in order.
    let applied (name : Name) (values : Array (Expr → TermElabM Expr)) : TermElabM Expr := do
      let start := mkAppN (mkConst name) closureParameters
      let mut state := (start, ← inferType start)
      for argument in values do
        let .forallE _ domain body _ := state.2
          | throwError "counted: unexpected statement of {name}"
        let value ← argument domain
        state := (mkApp state.1 value, body.instantiate1 value)
      return state.1
    let memberHint (type : Expr) : TermElabM Expr := mkExpectedTypeHint memberE type
    let targetReady := mkAppN (mkConst target.bodyReady) (#[call] ++ keeps?.toArray)
    -- The premise that no primitive answers the name of the callee:
    -- `Source.Model.Prim.not_of_not_mem` of its absence from `Source.primNames` by `decide`.
    let notPrimitive (type : Expr) : TermElabM Expr :=
      forallTelescope type fun binders conclusion => do
        let notMember := mkApp (mkConst ``Source.Model.Prim.not_of_not_mem) (toExpr function)
        let absent := (← inferType notMember).bindingDomain!
        mkLambdaFVars binders (← mkExpectedTypeHint
          (mkAppN notMember (#[← mkDecideProof absent] ++ binders)) conclusion)
    let callProof ← withLocalDeclD `refines refinesType fun refines =>
        withRefinesAt refinesAtType? fun refinesAt? => do
      -- With partial applications in the callees, `ofCheckCallWith` at the owned call node with
      -- pointers (`papNode`), with the base context of `f` by `Eq.refl` after `refines`; at a
      -- `cases` callee (`casesCallee?`), with or without them, the node `casesNode` at its
      -- block, with the distinct names of the module by `decide`, the block and its
      -- alternatives by `Eq.refl` and `notPrimitive`.
      let cases? := (calleeCases[index]?).getD none
      let paths? := (otherPaths[index]?).getD none
      let proof ← if papsSome || cases?.isSome || paths?.isSome then do
          let node ← match cases?, paths? with
            | some (casesE, _, _), _ => do
              let (node, values) := casesNode (given (← pointedAfter programE runtimeE))
                (refinesAt?.map given) #[given casesE, given targetsE, given declaration,
                  given next, given (mkConst ``Bool.true), given ownedE, given arguments[17]!,
                  given refines, reflexive, given targetE, given keepT, memberHint, decided,
                  reflexive, given targetReady, given nextProof, leaf, decided, reflexive,
                  reflexive, notPrimitive]
              applied node values
            | none, some _ => do
              -- A tree of `cases` blocks: `papCallNodePaths` at `pathsTagged` of the body of
              -- the callee, its premise `taggedPaths` by `taggedPaths_of_pathsTagged` and the
              -- concrete decrements by `DecrementRefinement` of the identity; at the pointed
              -- relation `papCallNodeTaggedAt` with the tags of `pathsTags` (`pathsNode`).
              let targetCode := mkApp (mkConst ``Closing.Input.code) target.input
              let (node, values) := pathsNode (given (← pointedAfter programE runtimeE))
                (refinesAt?.map given) (pathsTags memberHint notPrimitive targetE targetCode)
                #[given targetsE, given declaration, given next, given (mkConst ``Bool.true),
                  given ownedE, given arguments[17]!, identityRefinement, given refines,
                  reflexive, given targetE, given keepT,
                  given (mkApp (mkConst ``pathsTagged) targetCode), memberHint, decided,
                  reflexive, taggedPathsPremise targetCode, given targetReady,
                  given nextProof, leaf, decided, notPrimitive]
              applied node values
            | none, none => do
              let (node, values) := papNode (given (← pointedAfter programE runtimeE))
                (refinesAt?.map given) noneSelected notPrimitive untaggedTags
                #[given targetsE, given declaration, given next, given (mkConst ``Bool.true),
                  given ownedE, given arguments[17]!, given refines, reflexive, given targetE,
                  given keepT, memberHint, decided, reflexive, given targetReady,
                  given nextProof, leaf]
              applied node values
          applied ``ClosureOwnedBodyReady.ofCheckCallWith
            #[given headerE, given profileE, given targetsE, given targetModuleE,
              given (mkNatLit index), given declaration, given next, given ownedE,
              given arguments[17]!, reflexive, reflexive, given targetE, given keepT,
              memberHint, given argumentsE, given passedE, reflexive, reflexive,
              reflexive, decided, subProof, given (← ownedAfterDefault), given node]
        else
          applied (ofCheckCallHead pointed) <| pointedValues
            (given (← pointedAfter programE runtimeE)) (refinesAt?.map given) reflexive
            #[given headerE, given profileE, given targetsE, given targetModuleE,
              given (mkNatLit index), given declaration, given next, given (mkConst ``Bool.true),
              given ownedE, given arguments[17]!, reflexive, reflexive, given refines,
              given targetE, given keepT, memberHint, decided, reflexive, given targetReady,
              given argumentsE, given passedE, reflexive, reflexive, reflexive, decided,
              subProof, given nextProof, leaf]
      mkLambdaFVars (#[refines] ++ refinesAt?.toArray) (← casesOwned pointed false
        closureParameters (toExpr applyCases) (arguments.extract 16 21) arguments.back! proof)
    ownedCallProof := some callProof
  return (ownedCallProof, callsProofs, theorems)

end CertiLean.Tactic.Certify.Counted
