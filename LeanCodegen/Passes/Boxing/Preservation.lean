/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.Boxing.Simulation

/-!
# Preservation and composition of explicit boxing

The pass preserves the static invariants of its input, the per-construct
simulations compose over whole declarations, and the universal form of the pass
theorem follows.
-/

namespace LeanCodegen

open Lean
open Lean.Compiler.LCNF

namespace Runtime

/-- The logical-value binding installed by one join parameter. -/
def explicitParamBinding (param : Param .impure) :
    ExplicitValueBinding where
  sourceId := param.fvarId
  targetId := param.fvarId
  targetType := param.type
  sourceType := param.type

/--
A proof-carrying schedule for the sequential local writes performed by
`bindParams`.

The context index records the exact order in which parameter bindings are
installed. Each new parameter must be fresh for all bindings already written.
-/
inductive ExplicitParamBindPlan :
    List (Param .impure) →
      ExplicitValueContext → ExplicitValueContext → Prop where
  | nil :
      ExplicitParamBindPlan [] context context
  | cons
      (hfresh :
        ExplicitValueContext.FreshFor
          context param.fvarId param.fvarId)
      (htail :
        ExplicitParamBindPlan params
          (explicitParamBinding param :: context)
          finalContext) :
      ExplicitParamBindPlan
        (param :: params) context finalContext

/-- Distinct free-variable identifiers have distinct underlying names. -/
theorem FVarId.name_ne_of_ne
    {left right : FVarId}
    (hne : left ≠ right) :
    left.name ≠ right.name := by
  intro hname
  apply hne
  cases left
  cases right
  cases hname
  rfl

/--
Pairwise-distinct parameters support a sequential binding plan from
any context for which every parameter is initially fresh.
-/
theorem ExplicitParamBindPlan.exists_of_pairwise
    {params : List (Param .impure)}
    {context : ExplicitValueContext}
    (hpairwise :
      List.Pairwise
        (fun left right => left.fvarId ≠ right.fvarId)
        params)
    (hfresh :
      ∀ param ∈ params,
        ExplicitValueContext.FreshFor
          context param.fvarId param.fvarId) :
    ∃ finalContext,
      ExplicitParamBindPlan params context finalContext := by
  induction params generalizing context with
  | nil =>
      exact ⟨context, .nil⟩
  | cons param params ih =>
      cases hpairwise with
      | cons hhead htail =>
          have hparamFresh :
              ExplicitValueContext.FreshFor
                context param.fvarId param.fvarId :=
            hfresh param (by simp)
          have htailFresh :
              ∀ candidate ∈ params,
                ExplicitValueContext.FreshFor
                  (explicitParamBinding param :: context)
                  candidate.fvarId candidate.fvarId := by
            intro candidate hcandidate binding hbinding
            rcases List.mem_cons.mp hbinding with hbinding | hbinding
            · subst binding
              have hname :
                  param.fvarId.name ≠ candidate.fvarId.name :=
                FVarId.name_ne_of_ne (hhead candidate hcandidate)
              exact ⟨hname, hname⟩
            · exact
                hfresh candidate (by simp [hcandidate])
                  binding hbinding
          obtain ⟨finalContext, hplan⟩ :=
            ih htail htailFresh
          exact
            ⟨finalContext, .cons hparamFresh hplan⟩

/--
Parameter freshness yields a sequential binding plan from the empty
logical-value context.
-/
theorem ParamsFresh.explicitParamBindPlan_exists
    {params : List (Param .impure)}
    (hparams : ParamsFresh Scope.empty params) :
    ∃ finalContext,
      ExplicitParamBindPlan params [] finalContext := by
  apply ExplicitParamBindPlan.exists_of_pairwise hparams.1
  intro param hparam binding hbinding
  nomatch hbinding

/--
Pointwise correspondence between source and transformed join
environments.

Each visible source join has identical parameters in the target environment,
a freshness certificate, and a recursive body transformation plan.
-/
def ExplicitJoinEnvRelation
    (sourceJoins targetJoins : JoinEnv) : Prop :=
  ∀ joinId sourceDecl,
    sourceJoins joinId = some sourceDecl →
      ∃ targetDecl,
        targetJoins joinId = some targetDecl ∧
          sourceDecl.params = targetDecl.params ∧
          ParamsFresh Scope.empty sourceDecl.params.toList ∧
          Nonempty
            (ExplicitCodePlan
              sourceDecl.value targetDecl.value)

/-- Target-local writes preserve a pointwise argument relation. -/
theorem ExplicitCallValuesRelation.writeTarget
    {byteOrder : ByteOrder}
    {target : State}
    {embedding : AddressEmbedding sourceNext target.next}
    {types : List Expr}
    {sourceValues targetValues : List Value}
    (hvalues :
      ExplicitCallValuesRelation byteOrder target embedding
        types sourceValues targetValues)
    (targetId : FVarId) (targetValue : Value) :
    ExplicitCallValuesRelation byteOrder
      (target.write targetId targetValue) embedding
      types sourceValues targetValues := by
  induction hvalues with
  | nil =>
      exact .nil
  | cons hhead htail ih =>
      exact .cons (hhead.writeTarget targetId targetValue) ih

/-- The two real `bindParams` executions and their complete post-state. -/
structure ExplicitParamBindPlan.Simulation
    (primitives : Primitives)
    (params : List (Param .impure))
    (sourceValues targetValues : List Value)
    (source target : State)
    (finalContext : ExplicitValueContext) where
  sourceFinal : State
  targetFinal : State
  sourceBind :
    bindParams (model primitives.withConcreteBoxing)
      params sourceValues source = some sourceFinal
  targetBind :
    bindParams (model primitives.withConcreteBoxing)
      params targetValues target = some targetFinal
  post :
    ExplicitStateRelation primitives
      sourceFinal targetFinal finalContext

/--
Related arguments bind to the same parameter list and establish a
complete source-to-target state relation for the parameter context.
-/
theorem ExplicitParamBindPlan.bindParams_exists
    {primitives : Primitives}
    {params : List (Param .impure)}
    {sourceValues targetValues : List Value}
    {source target : State}
    {context finalContext : ExplicitValueContext}
    (hplan :
      ExplicitParamBindPlan params context finalContext)
    (hstate :
      ExplicitStateRelation primitives source target context)
    (hvalues :
      ExplicitCallValuesRelation primitives.byteOrder
        target hstate.embedding (params.map (·.type))
        sourceValues targetValues)
    (hsourceValues :
      ValuesReferenceBelow source.next sourceValues)
    (hsourceCaseTypes :
      ValuesCaseTypeCompatible
        (params.map (·.type)) sourceValues) :
    Nonempty
      (ExplicitParamBindPlan.Simulation primitives
        params sourceValues targetValues
        source target finalContext) := by
  induction hplan generalizing
      sourceValues targetValues source target with
  | nil =>
      cases hvalues
      cases hsourceCaseTypes
      exact
        ⟨{
          sourceFinal := source
          targetFinal := target
          sourceBind := rfl
          targetBind := rfl
          post := hstate
        }⟩
  | @cons context params param finalContext hfresh htail ih =>
      cases hvalues with
      | cons hhead hvaluesTail =>
        cases hsourceCaseTypes with
        | cons hsourceHeadTyped hsourceCaseTypesTail =>
          rename_i sourceHead targetHead sourceTail targetTail
          have hsourceHead :
              sourceHead.ReferencesBelow source.next :=
            hsourceValues sourceHead (by simp)
          have hsourceTail :
              ValuesReferenceBelow source.next sourceTail := by
            intro value hmem
            exact hsourceValues value (by simp [hmem])
          let hheadState :
              ExplicitStateRelation primitives
                (source.write param.fvarId sourceHead)
                (target.write param.fvarId targetHead)
                (explicitParamBinding param :: context) := {
            embedding := hstate.embedding
            sourceHeapBelowNext :=
              hstate.sourceHeapBelowNext.write
                param.fvarId sourceHead
            sourceHeapClosed :=
              hstate.sourceHeapClosed.write
                param.fvarId sourceHead
            targetWellFormed :=
              hstate.targetWellFormed.write
                param.fvarId targetHead
            sourceValuesBelow :=
              ExplicitValueContext.SourceBelow.write
                hstate.sourceValuesBelow hfresh hsourceHead
            sourceCaseTyping :=
              ExplicitValueContext.SourceCaseTyped.write
                hstate.sourceCaseTyping hfresh hsourceHeadTyped
            relatedValues :=
              State.RelatedValues.writePair
                hstate.relatedValues hfresh hhead
            heapCorrespondence :=
              ExplicitHeapCorrespondence.writePair
                hstate.heapCorrespondence
                param.fvarId param.fvarId
                sourceHead targetHead
          }
          have hheadEmbedding :
              hheadState.embedding = hstate.embedding := by
            rfl
          have hvaluesTail' :
              ExplicitCallValuesRelation primitives.byteOrder
                (target.write param.fvarId targetHead)
                hheadState.embedding
                (params.map (·.type)) sourceTail targetTail :=
            by
              rw [hheadEmbedding]
              exact
                ExplicitCallValuesRelation.writeTarget
                  hvaluesTail param.fvarId targetHead
          obtain ⟨hsimulation⟩ :=
            ih hheadState hvaluesTail' hsourceTail
              hsourceCaseTypesTail
          exact
            ⟨{
              sourceFinal := hsimulation.sourceFinal
              targetFinal := hsimulation.targetFinal
              sourceBind := by
                change
                  bindParams (model primitives.withConcreteBoxing)
                    params sourceTail
                      (source.write param.fvarId sourceHead) =
                    some hsimulation.sourceFinal
                exact hsimulation.sourceBind
              targetBind := by
                change
                  bindParams (model primitives.withConcreteBoxing)
                    params targetTail
                      (target.write param.fvarId targetHead) =
                    some hsimulation.targetFinal
                exact hsimulation.targetBind
              post := hsimulation.post
            }⟩

/--
Sequence a checked source-to-target let simulation with the recursive
simulation of its continuation.
-/
def ExplicitLetPlan.Simulation.thenCode
    {primitives : Primitives}
    {sourceDecl : LetDecl .impure}
    {sourceNext targetNext : Code .impure}
    {letPlan : ExplicitLetPlan sourceDecl}
    {nextPlan : ExplicitCodePlan sourceNext targetNext}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    {sourceResult targetResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hlet :
      ExplicitLetPlan.Simulation primitives
        letPlan sourceState targetState context)
    (hnext :
      ExplicitCodePlan.Simulation primitives nextPlan
        sourceJoins targetJoins
        (hlet.sourceFinal.write
          sourceDecl.fvarId hlet.sourceValue)
        hlet.targetFinal hlet.finalContext
        sourceResult targetResult) :
    ExplicitCodePlan.Simulation primitives
      (.letDecl letPlan nextPlan)
      sourceJoins targetJoins
      sourceState targetState context
      sourceResult targetResult :=
  .letDecl hlet hnext

/-- A checked generated cast followed by return forms a recursive simulation. -/
def ExplicitCastPlan.Simulation.toReturnSimulation
    {primitives : Primitives}
    {sourceId castId : FVarId}
    {sourceType resultType : Expr}
    {value :
      ExplicitCastPlan sourceId castId sourceType resultType}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hvalue :
      ExplicitCastPlan.Simulation primitives
        value sourceState targetState context) :
    ExplicitCodePlan.Simulation primitives
      (.return value)
      sourceJoins targetJoins
      sourceState targetState context
      (.returned hvalue.sourceValue sourceState)
      (.returned hvalue.targetValue hvalue.targetFinal) :=
  .return hvalue

/-- Related source and target states simulate corresponding unreachable code. -/
def ExplicitStateRelation.toUnreachableSimulation
    {primitives : Primitives}
    {sourceType targetType : Expr}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hstate :
      ExplicitStateRelation primitives
        sourceState targetState context) :
    ExplicitCodePlan.Simulation primitives
      (.unreachable
        (sourceType := sourceType)
        (targetType := targetType))
      sourceJoins targetJoins
      sourceState targetState context
      (.unreachable sourceState)
      (.unreachable targetState) :=
  .unreachable hstate

/--
Compose a checked discriminator cast with corresponding source and target case
selection and a recursive simulation of the selected bodies.

The source representation certificate covers both object discriminators and
the direct scalar enum representations selected by lowering. The
target tag is then derived from the source tag and the complete mapped-heap
correspondence.
-/
theorem ExplicitCastPlan.Simulation.toCasesSimulation_nonempty
    {primitives : Primitives}
    {typeName : Name}
    {sourceResultType targetResultType : Expr}
    {sourceDiscr castDiscr : FVarId}
    {sourceDiscrType targetDiscrType : Expr}
    {sourceAlts targetAlts : List (Alt .impure)}
    {discriminator :
      ExplicitCastPlan sourceDiscr castDiscr
        sourceDiscrType targetDiscrType}
    {altsPlan : ExplicitAltsPlan sourceAlts targetAlts}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    {tag : Nat}
    {sourceBody : Code .impure}
    {sourceResult targetResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hdiscriminator :
      ExplicitCastPlan.Simulation primitives
        discriminator sourceState targetState context)
    (hsourceTag :
      (model primitives.withConcreteBoxing).tag
        hdiscriminator.sourceValue sourceState = some tag)
    (hsourceTracked :
      hdiscriminator.finalContext.TracksSourceType
        sourceDiscr sourceDiscrType)
    (hcaseCompatible :
      discriminator.CaseCompatible)
    (hsourceSelect :
      selectAlt? tag sourceAlts = some sourceBody)
    (hbody :
      ∀ {targetBody : Code .impure},
        selectAlt? tag targetAlts = some targetBody →
        (bodyPlan : ExplicitCodePlan sourceBody targetBody) →
        Nonempty
          (ExplicitCodePlan.Simulation primitives bodyPlan
            sourceJoins targetJoins
            sourceState hdiscriminator.targetFinal
            hdiscriminator.finalContext
            sourceResult targetResult)) :
    Nonempty
      (ExplicitCodePlan.Simulation primitives
        (.cases
          (typeName := typeName)
          (sourceResultType := sourceResultType)
          (targetResultType := targetResultType)
          discriminator altsPlan)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult) := by
  obtain ⟨targetBody, htargetSelect, ⟨bodyPlan⟩⟩ :=
    altsPlan.selectAlt?_some hsourceSelect
  have htargetTag :
      (model primitives.withConcreteBoxing).tag
        hdiscriminator.targetValue hdiscriminator.targetFinal =
          some tag := by
    have hsourceTyped :
        hdiscriminator.sourceValue.CaseTypeCompatible
          sourceDiscrType :=
      hdiscriminator.post.sourceCaseTyping.of_tracksSourceType
        hsourceTracked hdiscriminator.sourceRead
    apply
      hdiscriminator.valueRelation.caseTag?_some_of_caseRepresentation
        (hcaseCompatible.caseRepresentation hsourceTyped)
        hdiscriminator.post.heapCorrespondence
    exact hsourceTag
  obtain ⟨hbodySimulation⟩ :=
    hbody htargetSelect bodyPlan
  exact
    ⟨.cases hdiscriminator hsourceTag rfl
      htargetTag rfl hsourceSelect htargetSelect
      hbodySimulation⟩

/--
Generated argument casts, real parameter binding, and a recursive join-body
simulation form one jump simulation.

The call-site logical context is deliberately cleared before parameter
binding: the join body is scoped by its parameters, while heap
correspondence and allocation-frontier invariants remain unchanged.
-/
theorem ExplicitArgsPlan.CallReady.toJumpSimulation_nonempty
    {primitives : Primitives}
    {joinId : FVarId}
    {arguments : ExplicitArgsPlan}
    {sourceJoins targetJoins : JoinEnv}
    {sourceDecl targetDecl : FunDecl .impure}
    {bodyPlan :
      ExplicitCodePlan sourceDecl.value targetDecl.value}
    {sourceState targetState : State}
    {context finalContext : ExplicitValueContext}
    {sourceResult targetResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hsourceJoin :
      sourceJoins joinId = some sourceDecl)
    (htargetJoin :
      targetJoins joinId = some targetDecl)
    (hparams :
      sourceDecl.params = targetDecl.params)
    (htypes :
      arguments.expectedTypes =
        sourceDecl.params.toList.map (·.type))
    (hparamsFresh :
      ParamsFresh Scope.empty sourceDecl.params.toList)
    (hready :
      ExplicitArgsPlan.CallReady
        sourceState arguments context finalContext)
    (hsourceCaseTypes :
      ∀ {sourceValues : List Value},
        EvalArgs (model primitives.withConcreteBoxing)
            sourceState arguments.sourceArgs sourceValues →
          ValuesCaseTypeCompatible
            arguments.expectedTypes sourceValues)
    (hfresh :
      ExplicitArgsPlan.FreshOutputs arguments)
    (hstate :
      ExplicitStateRelation primitives
        sourceState targetState context)
    (hbody :
      ∀ {sourceBodyState targetBodyState : State}
        {bodyContext : ExplicitValueContext},
        ExplicitStateRelation primitives
          sourceBodyState targetBodyState bodyContext →
        Nonempty
          (ExplicitCodePlan.Simulation primitives bodyPlan
            sourceJoins targetJoins
            sourceBodyState targetBodyState bodyContext
            sourceResult targetResult)) :
    Nonempty
      (ExplicitCodePlan.Simulation primitives
        (.jump (joinId := joinId) arguments)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult) := by
  obtain
      ⟨argumentTarget, finalEmbedding, sourceValues, targetValues,
        htargetPlan, _, htargetWellFormed, _,
        hheapCorrespondence, hsourceArguments, htargetArguments,
        hsourceValuesBelow, hvalues⟩ :=
    hready.evaluation_exists hfresh
      hstate.targetWellFormed hstate.relatedValues
      hstate.heapCorrespondence
  let hargumentState :
      ExplicitStateRelation primitives
        sourceState argumentTarget [] := {
    embedding := finalEmbedding
    sourceHeapBelowNext := hstate.sourceHeapBelowNext
    sourceHeapClosed := hstate.sourceHeapClosed
    targetWellFormed := htargetWellFormed
    sourceValuesBelow := by
      intro binding hmem
      nomatch hmem
    sourceCaseTyping :=
      ExplicitValueContext.SourceCaseTyped.nil sourceState
    relatedValues :=
      State.RelatedValues.nil primitives.byteOrder
        sourceState argumentTarget finalEmbedding
    heapCorrespondence := hheapCorrespondence
  }
  have hvaluesForParams :
      ExplicitCallValuesRelation primitives.byteOrder
        argumentTarget hargumentState.embedding
        (sourceDecl.params.toList.map (·.type))
        sourceValues targetValues := by
    change
      ExplicitCallValuesRelation primitives.byteOrder
        argumentTarget finalEmbedding
        (sourceDecl.params.toList.map (·.type))
        sourceValues targetValues
    rw [← htypes]
    exact hvalues
  have hsourceCaseTypesForParams :
      ValuesCaseTypeCompatible
        (sourceDecl.params.toList.map (·.type)) sourceValues := by
    rw [← htypes]
    exact hsourceCaseTypes hsourceArguments
  obtain ⟨bodyContext, hbindPlan⟩ :=
    ParamsFresh.explicitParamBindPlan_exists hparamsFresh
  obtain ⟨hbind⟩ :=
    hbindPlan.bindParams_exists
      hargumentState hvaluesForParams hsourceValuesBelow
        hsourceCaseTypesForParams
  obtain ⟨hbodySimulation⟩ :=
    hbody hbind.post
  have htargetBind :
      bindParams (model primitives.withConcreteBoxing)
        targetDecl.params.toList targetValues argumentTarget =
          some hbind.targetFinal := by
    rw [← hparams]
    exact hbind.targetBind
  exact
    ⟨.jump hsourceJoin htargetJoin hparams
      hsourceArguments htargetPlan htargetArguments
      hargumentState hbind.sourceBind htargetBind
      hbind.post hbodySimulation⟩

/--
Environment correspondence supplies the transformed join declaration and body
plan required by a jump.
-/
theorem ExplicitArgsPlan.CallReady.toJumpSimulationFromEnv_nonempty
    {primitives : Primitives}
    {joinId : FVarId}
    {arguments : ExplicitArgsPlan}
    {sourceJoins targetJoins : JoinEnv}
    {sourceDecl : FunDecl .impure}
    {sourceState targetState : State}
    {context finalContext : ExplicitValueContext}
    {sourceResult targetResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (henvs :
      ExplicitJoinEnvRelation sourceJoins targetJoins)
    (hsourceJoin :
      sourceJoins joinId = some sourceDecl)
    (htypes :
      arguments.expectedTypes =
        sourceDecl.params.toList.map (·.type))
    (hready :
      ExplicitArgsPlan.CallReady
        sourceState arguments context finalContext)
    (hsourceCaseTypes :
      ∀ {sourceValues : List Value},
        EvalArgs (model primitives.withConcreteBoxing)
            sourceState arguments.sourceArgs sourceValues →
          ValuesCaseTypeCompatible
            arguments.expectedTypes sourceValues)
    (hfresh :
      ExplicitArgsPlan.FreshOutputs arguments)
    (hstate :
      ExplicitStateRelation primitives
        sourceState targetState context)
    (hbody :
      ∀ {targetDecl : FunDecl .impure}
        (bodyPlan :
          ExplicitCodePlan sourceDecl.value targetDecl.value)
        {sourceBodyState targetBodyState : State}
        {bodyContext : ExplicitValueContext},
        ExplicitStateRelation primitives
          sourceBodyState targetBodyState bodyContext →
        Nonempty
          (ExplicitCodePlan.Simulation primitives bodyPlan
            sourceJoins targetJoins
            sourceBodyState targetBodyState bodyContext
            sourceResult targetResult)) :
    Nonempty
      (ExplicitCodePlan.Simulation primitives
        (.jump (joinId := joinId) arguments)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult) := by
  obtain
      ⟨targetDecl, htargetJoin, hparams,
        hparamsFresh, ⟨bodyPlan⟩⟩ :=
    henvs joinId sourceDecl hsourceJoin
  exact
    ExplicitArgsPlan.CallReady.toJumpSimulation_nonempty
      (bodyPlan := bodyPlan)
      hsourceJoin htargetJoin hparams htypes hparamsFresh
      hready hsourceCaseTypes hfresh hstate
      (fun hpost => hbody bodyPlan hpost)

/--
Recursive simulation under paired inserted join declarations yields a
simulation of the enclosing join point.
-/
def ExplicitCodePlan.Simulation.toJoinPointSimulation
    {primitives : Primitives}
    {sourceBody targetBody sourceNext targetNext : Code .impure}
    {joinId : FVarId}
    {binderName : Name}
    {params : Array (Param .impure)}
    {sourceType targetType : Expr}
    {bodyPlan :
      ExplicitCodePlan sourceBody targetBody}
    {nextPlan :
      ExplicitCodePlan sourceNext targetNext}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    {sourceResult targetResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hnext :
      ExplicitCodePlan.Simulation primitives nextPlan
        (sourceJoins.insert <|
          .mk joinId binderName params sourceType sourceBody)
        (targetJoins.insert <|
          .mk joinId binderName params targetType targetBody)
        sourceState targetState context
        sourceResult targetResult) :
    ExplicitCodePlan.Simulation primitives
      (.joinPoint
        (joinId := joinId)
        (binderName := binderName)
        (params := params)
        (sourceType := sourceType)
        (targetType := targetType)
        bodyPlan nextPlan)
      sourceJoins targetJoins
      sourceState targetState context
      sourceResult targetResult :=
  .joinPoint hnext

/--
Proof-carrying resources for composing the checked branch simulations into a
complete recursive simulation.

Unlike `ExplicitCodePlan.Simulation`, the nontrivial branches store the
higher-level certificates consumed by the verified composition theorems:
argument readiness for jumps, object-valued discriminators for cases, and
concrete mutation resources for field writes.
-/
inductive ExplicitCodePlan.Composition
    (primitives : Primitives) :
    {source target : Code .impure} →
      ExplicitCodePlan source target →
      JoinEnv → JoinEnv →
      State → State → ExplicitValueContext →
      ExecResult (model primitives.withConcreteBoxing) →
      ExecResult (model primitives.withConcreteBoxing) → Type where
  | letDecl
      {sourceDecl : LetDecl .impure}
      {sourceNext targetNext : Code .impure}
      {letPlan : ExplicitLetPlan sourceDecl}
      {nextPlan : ExplicitCodePlan sourceNext targetNext}
      {sourceJoins targetJoins : JoinEnv}
      {sourceState targetState : State}
      {context : ExplicitValueContext}
      {sourceResult targetResult :
        ExecResult (model primitives.withConcreteBoxing)}
      (hlet :
        ExplicitLetPlan.Simulation primitives
          letPlan sourceState targetState context)
      (hnext :
        Composition primitives nextPlan
          sourceJoins targetJoins
          (hlet.sourceFinal.write
            sourceDecl.fvarId hlet.sourceValue)
          hlet.targetFinal hlet.finalContext
          sourceResult targetResult) :
      Composition primitives
        (.letDecl letPlan nextPlan)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult
  | joinPoint
      {sourceBody targetBody sourceNext targetNext : Code .impure}
      {joinId : FVarId}
      {binderName : Name}
      {params : Array (Param .impure)}
      {sourceType targetType : Expr}
      {bodyPlan : ExplicitCodePlan sourceBody targetBody}
      {nextPlan : ExplicitCodePlan sourceNext targetNext}
      {sourceJoins targetJoins : JoinEnv}
      {sourceState targetState : State}
      {context : ExplicitValueContext}
      {sourceResult targetResult :
        ExecResult (model primitives.withConcreteBoxing)}
      (hnext :
        Composition primitives nextPlan
          (sourceJoins.insert <|
            .mk joinId binderName params sourceType sourceBody)
          (targetJoins.insert <|
            .mk joinId binderName params targetType targetBody)
          sourceState targetState context
          sourceResult targetResult) :
      Composition primitives
        (.joinPoint
          (joinId := joinId)
          (binderName := binderName)
          (params := params)
          (sourceType := sourceType)
          (targetType := targetType)
          bodyPlan nextPlan)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult
  | jump
      {joinId : FVarId}
      {arguments : ExplicitArgsPlan}
      {sourceJoins targetJoins : JoinEnv}
      {sourceDecl : FunDecl .impure}
      {sourceState targetState : State}
      {context finalContext : ExplicitValueContext}
      {sourceResult targetResult :
        ExecResult (model primitives.withConcreteBoxing)}
      (henvs :
        ExplicitJoinEnvRelation sourceJoins targetJoins)
      (hsourceJoin :
        sourceJoins joinId = some sourceDecl)
      (htypes :
        arguments.expectedTypes =
          sourceDecl.params.toList.map (·.type))
      (hready :
        ExplicitArgsPlan.CallReady
          sourceState arguments context finalContext)
      (hsourceCaseTypes :
        ∀ {sourceValues : List Value},
          EvalArgs (model primitives.withConcreteBoxing)
              sourceState arguments.sourceArgs sourceValues →
            ValuesCaseTypeCompatible
              arguments.expectedTypes sourceValues)
      (hfresh :
        ExplicitArgsPlan.FreshOutputs arguments)
      (hstate :
        ExplicitStateRelation primitives
          sourceState targetState context)
      (hbody :
        ∀ {targetDecl : FunDecl .impure}
          (bodyPlan :
            ExplicitCodePlan sourceDecl.value targetDecl.value)
          {sourceBodyState targetBodyState : State}
          {bodyContext : ExplicitValueContext},
          ExplicitStateRelation primitives
            sourceBodyState targetBodyState bodyContext →
          Composition primitives bodyPlan
            sourceJoins targetJoins
            sourceBodyState targetBodyState bodyContext
            sourceResult targetResult) :
      Composition primitives
        (.jump (joinId := joinId) arguments)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult
  | cases
      {typeName : Name}
      {sourceResultType targetResultType : Expr}
      {sourceDiscr castDiscr : FVarId}
      {sourceDiscrType targetDiscrType : Expr}
      {sourceAlts targetAlts : List (Alt .impure)}
      {discriminator :
        ExplicitCastPlan sourceDiscr castDiscr
          sourceDiscrType targetDiscrType}
      {altsPlan : ExplicitAltsPlan sourceAlts targetAlts}
      {sourceJoins targetJoins : JoinEnv}
      {sourceState targetState : State}
      {context : ExplicitValueContext}
      {tag : Nat}
      {sourceBody : Code .impure}
      {sourceResult targetResult :
        ExecResult (model primitives.withConcreteBoxing)}
      (hdiscriminator :
        ExplicitCastPlan.Simulation primitives
          discriminator sourceState targetState context)
      (hsourceTag :
        (model primitives.withConcreteBoxing).tag
          hdiscriminator.sourceValue sourceState = some tag)
      (hsourceTracked :
        hdiscriminator.finalContext.TracksSourceType
          sourceDiscr sourceDiscrType)
      (hcaseCompatible :
        discriminator.CaseCompatible)
      (hsourceSelect :
        selectAlt? tag sourceAlts = some sourceBody)
      (hbody :
        ∀ {targetBody : Code .impure},
          selectAlt? tag targetAlts = some targetBody →
          (bodyPlan : ExplicitCodePlan sourceBody targetBody) →
          Composition primitives bodyPlan
            sourceJoins targetJoins
            sourceState hdiscriminator.targetFinal
            hdiscriminator.finalContext
            sourceResult targetResult) :
      Composition primitives
        (.cases
          (typeName := typeName)
          (sourceResultType := sourceResultType)
          (targetResultType := targetResultType)
          discriminator altsPlan)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult
  | return
      {sourceId castId : FVarId}
      {sourceType resultType : Expr}
      {value :
        ExplicitCastPlan sourceId castId sourceType resultType}
      {sourceJoins targetJoins : JoinEnv}
      {sourceState targetState : State}
      {context : ExplicitValueContext}
      (hvalue :
        ExplicitCastPlan.Simulation primitives
          value sourceState targetState context) :
      Composition primitives
        (.return value)
        sourceJoins targetJoins
        sourceState targetState context
        (.returned hvalue.sourceValue sourceState)
        (.returned hvalue.targetValue hvalue.targetFinal)
  | unreachable
      {sourceType targetType : Expr}
      {sourceJoins targetJoins : JoinEnv}
      {sourceState targetState : State}
      {context : ExplicitValueContext}
      (hstate :
        ExplicitStateRelation primitives
          sourceState targetState context) :
      Composition primitives
        (.unreachable
          (sourceType := sourceType)
          (targetType := targetType))
        sourceJoins targetJoins
        sourceState targetState context
        (.unreachable sourceState)
        (.unreachable targetState)
  | usizeSet
      {sourceId castId objectId : FVarId}
      {sourceType : Expr}
      {index : Nat}
      {value :
        ExplicitCastPlan sourceId castId
          sourceType ImpureType.usize}
      {sourceNext targetNext : Code .impure}
      {nextPlan : ExplicitCodePlan sourceNext targetNext}
      {sourceJoins targetJoins : JoinEnv}
      {sourceState targetState sourceSetState : State}
      {context : ExplicitValueContext}
      {sourceObject targetObject : Value}
      {sourceResult targetResult :
        ExecResult (model primitives.withConcreteBoxing)}
      (hvalue :
        ExplicitCastPlan.Simulation primitives
          value sourceState targetState context)
      (hsourceObject :
        sourceState.read objectId = some sourceObject)
      (htargetObject :
        hvalue.targetFinal.read objectId = some targetObject)
      (hobject :
        ExplicitValueRelation primitives.byteOrder
          hvalue.targetFinal hvalue.post.embedding
          ImpureType.tobject sourceObject targetObject)
      (resources :
        ExplicitMutationResources primitives.byteOrder
          sourceState hvalue.targetFinal hvalue.post.embedding
          hvalue.finalContext sourceObject targetObject)
      (hsourceSet :
        (model primitives.withConcreteBoxing).usizeSet
          sourceObject index hvalue.sourceValue
          sourceState sourceSetState)
      (hnext :
        ∀ {targetSetState : State},
          ExplicitStateRelation primitives
            sourceSetState targetSetState hvalue.finalContext →
          Composition primitives nextPlan
            sourceJoins targetJoins
            sourceSetState targetSetState hvalue.finalContext
            sourceResult targetResult) :
      Composition primitives
        (.usizeSet
          (objectId := objectId)
          (index := index)
          value nextPlan)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult
  | scalarSet
      {sourceId castId objectId : FVarId}
      {sourceType fieldType : Expr}
      {index offset : Nat}
      {value :
        ExplicitCastPlan sourceId castId sourceType fieldType}
      {sourceNext targetNext : Code .impure}
      {nextPlan : ExplicitCodePlan sourceNext targetNext}
      {sourceJoins targetJoins : JoinEnv}
      {sourceState targetState sourceSetState : State}
      {context : ExplicitValueContext}
      {sourceObject targetObject : Value}
      {sourceResult targetResult :
        ExecResult (model primitives.withConcreteBoxing)}
      (hvalue :
        ExplicitCastPlan.Simulation primitives
          value sourceState targetState context)
      (hsourceObject :
        sourceState.read objectId = some sourceObject)
      (htargetObject :
        hvalue.targetFinal.read objectId = some targetObject)
      (hobject :
        ExplicitValueRelation primitives.byteOrder
          hvalue.targetFinal hvalue.post.embedding
          ImpureType.tobject sourceObject targetObject)
      (resources :
        ExplicitMutationResources primitives.byteOrder
          sourceState hvalue.targetFinal hvalue.post.embedding
          hvalue.finalContext sourceObject targetObject)
      (hsourceSet :
        (model primitives.withConcreteBoxing).scalarSet
          sourceObject index offset hvalue.sourceValue fieldType
          sourceState sourceSetState)
      (hnext :
        ∀ {targetSetState : State},
          ExplicitStateRelation primitives
            sourceSetState targetSetState hvalue.finalContext →
          Composition primitives nextPlan
            sourceJoins targetJoins
            sourceSetState targetSetState hvalue.finalContext
            sourceResult targetResult) :
      Composition primitives
        (.scalarSet
          (objectId := objectId)
          (index := index)
          (offset := offset)
          value nextPlan)
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult

/--
Every complete composition certificate yields the semantic recursive
simulation over the real code.
-/
theorem ExplicitCodePlan.Composition.toSimulation_nonempty
    {primitives : Primitives}
    {source target : Code .impure}
    {plan : ExplicitCodePlan source target}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    {sourceResult targetResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hcomposition :
      ExplicitCodePlan.Composition primitives plan
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult) :
    Nonempty
      (ExplicitCodePlan.Simulation primitives plan
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult) := by
  induction hcomposition with
  | letDecl hlet _ ih =>
      obtain ⟨hnext⟩ := ih
      exact ⟨hlet.thenCode hnext⟩
  | joinPoint _ ih =>
      obtain ⟨hnext⟩ := ih
      exact ⟨hnext.toJoinPointSimulation⟩
  | jump henvs hsourceJoin htypes hready hsourceCaseTypes hfresh hstate
      hbody hbody_ih =>
      apply
        ExplicitArgsPlan.CallReady.toJumpSimulationFromEnv_nonempty
          henvs hsourceJoin htypes hready hsourceCaseTypes
            hfresh hstate
      intro targetDecl bodyPlan sourceBodyState
        targetBodyState bodyContext hpost
      exact hbody_ih bodyPlan hpost
  | cases hdiscriminator hsourceTag hsourceTracked
      hcaseCompatible hsourceSelect hbody hbody_ih =>
      apply
        hdiscriminator.toCasesSimulation_nonempty
          hsourceTag hsourceTracked hcaseCompatible hsourceSelect
      intro targetBody htargetSelect bodyPlan
      exact hbody_ih htargetSelect bodyPlan
  | «return» hvalue =>
      exact ⟨hvalue.toReturnSimulation⟩
  | unreachable hstate =>
      exact ⟨hstate.toUnreachableSimulation⟩
  | usizeSet hvalue hsourceObject htargetObject hobject
      resources hsourceSet hnext hnext_ih =>
      exact hvalue.afterWrite_nonempty hsourceSet.preserves_read
        (concreteUSizeSet_simulation hvalue.post.sourceHeapBelowNext
          hvalue.post.sourceHeapClosed hvalue.post.targetWellFormed
          hvalue.post.heapCorrespondence hobject hvalue.valueRelation resources hsourceSet)
        (fun hpost => hnext_ih hpost)
        fun htargetSet hpost hnextSimulation =>
          .usizeSet (castContext := hvalue.finalContext)
            (setContext := hvalue.finalContext)
            hvalue hsourceObject htargetObject hsourceSet htargetSet hpost hnextSimulation
  | scalarSet hvalue hsourceObject htargetObject hobject
      resources hsourceSet hnext hnext_ih =>
      exact hvalue.afterWrite_nonempty hsourceSet.preserves_read
        (concreteScalarSet_simulation hvalue.post.sourceHeapBelowNext
          hvalue.post.sourceHeapClosed hvalue.post.targetWellFormed
          hvalue.post.heapCorrespondence hobject hvalue.valueRelation resources hsourceSet)
        (fun hpost => hnext_ih hpost)
        fun htargetSet hpost hnextSimulation =>
          .scalarSet (setContext := hvalue.finalContext)
            hvalue hsourceObject htargetObject hsourceSet htargetSet hpost hnextSimulation

/--
Semantic consequence of a complete recursive composition certificate.

Both sides execute through the real operational semantics, and
their final results satisfy the type-indexed representation relation.
-/
theorem ExplicitCodePlan.Composition.semanticPreservation
    {primitives : Primitives}
    {source target : Code .impure}
    {plan : ExplicitCodePlan source target}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    {sourceResult targetResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hcomposition :
      ExplicitCodePlan.Composition primitives plan
        sourceJoins targetJoins
        sourceState targetState context
        sourceResult targetResult) :
    Exec (model primitives.withConcreteBoxing)
        sourceJoins sourceState source sourceResult ∧
      Exec (model primitives.withConcreteBoxing)
        targetJoins targetState target targetResult ∧
      ExplicitExecResultsRelated primitives
        sourceResult targetResult := by
  obtain ⟨hsimulation⟩ :=
    hcomposition.toSimulation_nonempty
  exact
    ⟨hsimulation.toSourceExec,
      hsimulation.toTargetExec,
      hsimulation.resultsRelated⟩

end Runtime

end LeanCodegen

namespace LeanCodegen

open Lean
open Lean.Compiler.LCNF

namespace Runtime

/--
Universal semantic preservation for one `ExplicitCodePlan`.

For every real source execution, the predicate constructs a target result and
a complete recursive composition certificate. The certificate records every
runtime refinement and control-flow resource used by the target execution.
-/
def ExplicitCodePlan.Preserves
    (primitives : Primitives)
    {source target : Code .impure}
    (plan : ExplicitCodePlan source target)
    (sourceJoins targetJoins : JoinEnv)
    (sourceState targetState : State)
    (context : ExplicitValueContext) : Prop :=
  ∀ sourceResult,
    Exec (model primitives.withConcreteBoxing)
        sourceJoins sourceState source sourceResult →
      ∃ targetResult,
        Nonempty
          (ExplicitCodePlan.Composition primitives plan
            sourceJoins targetJoins
            sourceState targetState context
            sourceResult targetResult)

/--
Execution-indexed resources for preserving one case node.

The target result is shared by every proof of the selected transformed arm,
so the resource remains valid even when the plan or selection proof has more
than one proof term.
-/
structure ExplicitCasesPreservation
    (primitives : Primitives)
    {sourceDiscr castDiscr : FVarId}
    {sourceDiscrType targetDiscrType : Expr}
    {sourceAlts targetAlts : List (Alt .impure)}
    (discriminator :
      ExplicitCastPlan sourceDiscr castDiscr
        sourceDiscrType targetDiscrType)
    (altsPlan : ExplicitAltsPlan sourceAlts targetAlts)
    (sourceJoins targetJoins : JoinEnv)
    (sourceState targetState : State)
    (context : ExplicitValueContext)
    (sourceDiscrValue : Value)
    (tag : Nat)
    (sourceBody : Code .impure)
    (sourceResult :
      ExecResult (model primitives.withConcreteBoxing)) where
  simulation :
    ExplicitCastPlan.Simulation primitives
      discriminator sourceState targetState context
  sourceTracked :
    simulation.finalContext.TracksSourceType
      sourceDiscr sourceDiscrType
  caseCompatible :
    discriminator.CaseCompatible
  targetResult :
    ExecResult (model primitives.withConcreteBoxing)
  body :
    ∀ {targetBody : Code .impure},
      selectAlt? tag targetAlts = some targetBody →
        (bodyPlan : ExplicitCodePlan sourceBody targetBody) →
        ExplicitCodePlan.Composition primitives bodyPlan
          sourceJoins targetJoins
          sourceState simulation.targetFinal
          simulation.finalContext
          sourceResult targetResult

/--
Execution-indexed resources for preserving one join invocation.

The provider records the static join and argument certificates plus one
coherent recursive target result for every body state produced by verified
parameter binding.
-/
structure ExplicitJumpPreservation
    (primitives : Primitives)
    (arguments : ExplicitArgsPlan)
    (sourceJoins targetJoins : JoinEnv)
    (sourceDecl : FunDecl .impure)
    (sourceState targetState : State)
    (context : ExplicitValueContext)
    (sourceResult :
      ExecResult (model primitives.withConcreteBoxing)) where
  envs :
    ExplicitJoinEnvRelation sourceJoins targetJoins
  types :
    arguments.expectedTypes =
      sourceDecl.params.toList.map (·.type)
  finalContext : ExplicitValueContext
  ready :
    ExplicitArgsPlan.CallReady
      sourceState arguments context finalContext
  sourceCaseTypes :
    ∀ {sourceValues : List Value},
      EvalArgs (model primitives.withConcreteBoxing)
          sourceState arguments.sourceArgs sourceValues →
        ValuesCaseTypeCompatible
          arguments.expectedTypes sourceValues
  fresh :
    ExplicitArgsPlan.FreshOutputs arguments
  state :
    ExplicitStateRelation primitives
      sourceState targetState context
  targetResult :
    ExecResult (model primitives.withConcreteBoxing)
  body :
    ∀ {targetDecl : FunDecl .impure}
      (bodyPlan :
        ExplicitCodePlan sourceDecl.value targetDecl.value)
      {sourceBodyState targetBodyState : State}
      {bodyContext : ExplicitValueContext},
      ExplicitStateRelation primitives
          sourceBodyState targetBodyState bodyContext →
        ExplicitCodePlan.Composition primitives bodyPlan
          sourceJoins targetJoins
          sourceBodyState targetBodyState bodyContext
          sourceResult targetResult

/--
Execution-indexed resources for preserving one machine-word field
update and its continuation.
-/
structure ExplicitUSizeSetPreservation
    (primitives : Primitives)
    {sourceId castId objectId : FVarId}
    {sourceType : Expr}
    {value :
      ExplicitCastPlan sourceId castId
        sourceType ImpureType.usize}
    {sourceNext targetNext : Code .impure}
    (nextPlan : ExplicitCodePlan sourceNext targetNext)
    (sourceJoins targetJoins : JoinEnv)
    (sourceState targetState sourceSetState : State)
    (context : ExplicitValueContext)
    (sourceObject sourceValue : Value)
    (sourceResult :
      ExecResult (model primitives.withConcreteBoxing)) where
  simulation :
    ExplicitCastPlan.Simulation primitives
      value sourceState targetState context
  sourceValue_eq :
    simulation.sourceValue = sourceValue
  targetObject : Value
  targetObjectRead :
    simulation.targetFinal.read objectId =
      some targetObject
  objectRelation :
    ExplicitValueRelation primitives.byteOrder
      simulation.targetFinal simulation.post.embedding
      ImpureType.tobject sourceObject targetObject
  resources :
    ExplicitMutationResources primitives.byteOrder
      sourceState simulation.targetFinal
      simulation.post.embedding simulation.finalContext
      sourceObject targetObject
  targetResult :
    ExecResult (model primitives.withConcreteBoxing)
  next :
    ∀ {targetSetState : State},
      ExplicitStateRelation primitives
          sourceSetState targetSetState
          simulation.finalContext →
        ExplicitCodePlan.Composition primitives nextPlan
          sourceJoins targetJoins
          sourceSetState targetSetState
          simulation.finalContext
          sourceResult targetResult

/--
Execution-indexed resources for preserving one scalar-byte field
update and its continuation.
-/
structure ExplicitScalarSetPreservation
    (primitives : Primitives)
    {sourceId castId objectId : FVarId}
    {sourceType fieldType : Expr}
    {value :
      ExplicitCastPlan sourceId castId
        sourceType fieldType}
    {sourceNext targetNext : Code .impure}
    (nextPlan : ExplicitCodePlan sourceNext targetNext)
    (sourceJoins targetJoins : JoinEnv)
    (sourceState targetState sourceSetState : State)
    (context : ExplicitValueContext)
    (sourceObject sourceValue : Value)
    (sourceResult :
      ExecResult (model primitives.withConcreteBoxing)) where
  simulation :
    ExplicitCastPlan.Simulation primitives
      value sourceState targetState context
  sourceValue_eq :
    simulation.sourceValue = sourceValue
  targetObject : Value
  targetObjectRead :
    simulation.targetFinal.read objectId =
      some targetObject
  objectRelation :
    ExplicitValueRelation primitives.byteOrder
      simulation.targetFinal simulation.post.embedding
      ImpureType.tobject sourceObject targetObject
  resources :
    ExplicitMutationResources primitives.byteOrder
      sourceState simulation.targetFinal
      simulation.post.embedding simulation.finalContext
      sourceObject targetObject
  targetResult :
    ExecResult (model primitives.withConcreteBoxing)
  next :
    ∀ {targetSetState : State},
      ExplicitStateRelation primitives
          sourceSetState targetSetState
          simulation.finalContext →
        ExplicitCodePlan.Composition primitives nextPlan
          sourceJoins targetJoins
          sourceSetState targetSetState
          simulation.finalContext
          sourceResult targetResult

/--
A universal preservation proof produces a real target execution and a related
final result for every real source execution.
-/
theorem ExplicitCodePlan.Preserves.semanticPreservation
    {primitives : Primitives}
    {source target : Code .impure}
    {plan : ExplicitCodePlan source target}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hpreserves :
      ExplicitCodePlan.Preserves primitives plan
        sourceJoins targetJoins
        sourceState targetState context)
    {sourceResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hsource :
      Exec (model primitives.withConcreteBoxing)
        sourceJoins sourceState source sourceResult) :
    ∃ targetResult,
      Exec (model primitives.withConcreteBoxing)
          targetJoins targetState target targetResult ∧
        ExplicitExecResultsRelated primitives
          sourceResult targetResult := by
  obtain ⟨targetResult, ⟨hcomposition⟩⟩ :=
    hpreserves sourceResult hsource
  exact
    ⟨targetResult,
      hcomposition.semanticPreservation.2.1,
      hcomposition.semanticPreservation.2.2⟩

/--
One simulated let declaration followed by universal preservation of its
continuation yields universal preservation of the let.
-/
theorem ExplicitCodePlan.Preserves.letDecl
    {primitives : Primitives}
    {sourceDecl : LetDecl .impure}
    {sourceNext targetNext : Code .impure}
    {letPlan : ExplicitLetPlan sourceDecl}
    {nextPlan : ExplicitCodePlan sourceNext targetNext}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hbranch :
      ∀ {sourceFinal sourceValue : _},
        EvalLet (model primitives.withConcreteBoxing)
            sourceState sourceDecl.type sourceDecl.value
            sourceFinal sourceValue →
          ∃ hsimulation :
              ExplicitLetPlan.Simulation primitives
                letPlan sourceState targetState context,
            hsimulation.sourceFinal = sourceFinal ∧
              hsimulation.sourceValue = sourceValue ∧
              ExplicitCodePlan.Preserves primitives nextPlan
                sourceJoins targetJoins
                (hsimulation.sourceFinal.write
                  sourceDecl.fvarId hsimulation.sourceValue)
                hsimulation.targetFinal hsimulation.finalContext) :
    ExplicitCodePlan.Preserves primitives
      (.letDecl letPlan nextPlan)
      sourceJoins targetJoins
      sourceState targetState context := by
  intro sourceResult hsource
  rcases
      (Exec.let_iff
        (model primitives.withConcreteBoxing)
        sourceJoins sourceState sourceDecl sourceNext
        sourceResult).mp hsource with
    ⟨sourceFinal, sourceValue, hevaluation, hnext⟩
  obtain
      ⟨hsimulation, hfinal, hvalue, hpreservesNext⟩ :=
    hbranch hevaluation
  have hnext' :
      Exec (model primitives.withConcreteBoxing)
        sourceJoins
        (hsimulation.sourceFinal.write
          sourceDecl.fvarId hsimulation.sourceValue)
        sourceNext sourceResult := by
    change
      Exec (model primitives.withConcreteBoxing)
        sourceJoins
        (State.write hsimulation.sourceFinal
          sourceDecl.fvarId hsimulation.sourceValue)
        sourceNext sourceResult
    change
      Exec (model primitives.withConcreteBoxing)
        sourceJoins
        (State.write sourceFinal
          sourceDecl.fvarId sourceValue)
        sourceNext sourceResult at hnext
    simpa [hfinal, hvalue] using hnext
  obtain ⟨targetResult, ⟨hcomposition⟩⟩ :=
    hpreservesNext sourceResult hnext'
  exact
    ⟨targetResult,
      ⟨.letDecl hsimulation hcomposition⟩⟩

/--
Universal preservation under the corresponding source and target join
declarations yields preservation of the complete join-point node.
-/
theorem ExplicitCodePlan.Preserves.joinPoint
    {primitives : Primitives}
    {sourceBody targetBody sourceNext targetNext : Code .impure}
    {joinId : FVarId}
    {binderName : Name}
    {params : Array (Param .impure)}
    {sourceType targetType : Expr}
    {bodyPlan : ExplicitCodePlan sourceBody targetBody}
    {nextPlan : ExplicitCodePlan sourceNext targetNext}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hnext :
      ExplicitCodePlan.Preserves primitives nextPlan
        (sourceJoins.insert <|
          .mk joinId binderName params sourceType sourceBody)
        (targetJoins.insert <|
          .mk joinId binderName params targetType targetBody)
        sourceState targetState context) :
    ExplicitCodePlan.Preserves primitives
      (.joinPoint
        (joinId := joinId)
        (binderName := binderName)
        (params := params)
        (sourceType := sourceType)
        (targetType := targetType)
        bodyPlan nextPlan)
      sourceJoins targetJoins
      sourceState targetState context := by
  intro sourceResult hsource
  have hsourceNext :=
    (Exec.joinPoint_iff
      (model primitives.withConcreteBoxing)
      sourceJoins sourceState
      (.mk joinId binderName params sourceType sourceBody)
      sourceNext sourceResult).mp hsource
  obtain ⟨targetResult, ⟨hcomposition⟩⟩ :=
    hnext sourceResult hsourceNext
  exact
    ⟨targetResult,
      ⟨.joinPoint hcomposition⟩⟩

/--
A cast simulation for every source return value yields universal preservation
of the return node.
-/
theorem ExplicitCodePlan.Preserves.return
    {primitives : Primitives}
    {sourceId castId : FVarId}
    {sourceType resultType : Expr}
    {value :
      ExplicitCastPlan sourceId castId sourceType resultType}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hvalue :
      ∀ {sourceValue : Value},
        sourceState.read sourceId = some sourceValue →
          ∃ hsimulation :
              ExplicitCastPlan.Simulation primitives
                value sourceState targetState context,
            hsimulation.sourceValue = sourceValue) :
    ExplicitCodePlan.Preserves primitives
      (.return value)
      sourceJoins targetJoins
      sourceState targetState context := by
  intro sourceResult hsource
  rcases
      (Exec.return_iff
        (model primitives.withConcreteBoxing)
        sourceJoins sourceState sourceId sourceResult).mp hsource with
    ⟨sourceValue, hread, rfl⟩
  obtain ⟨hsimulation, heq⟩ := hvalue hread
  subst sourceValue
  exact
    ⟨.returned hsimulation.targetValue hsimulation.targetFinal,
      ⟨.return hsimulation⟩⟩

/--
An execution-indexed discriminator and selected-arm resource yields universal
preservation of a case node.
-/
theorem ExplicitCodePlan.Preserves.cases
    {primitives : Primitives}
    {typeName : Name}
    {sourceResultType targetResultType : Expr}
    {sourceDiscr castDiscr : FVarId}
    {sourceDiscrType targetDiscrType : Expr}
    {sourceAlts targetAlts : List (Alt .impure)}
    {discriminator :
      ExplicitCastPlan sourceDiscr castDiscr
        sourceDiscrType targetDiscrType}
    {altsPlan : ExplicitAltsPlan sourceAlts targetAlts}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hbranch :
      ∀ {sourceDiscrValue : Value}
        {tag : Nat}
        {sourceBody : Code .impure}
        {sourceResult :
          ExecResult (model primitives.withConcreteBoxing)},
        sourceState.read sourceDiscr = some sourceDiscrValue →
          (model primitives.withConcreteBoxing).tag
              sourceDiscrValue sourceState = some tag →
          selectAlt? tag sourceAlts = some sourceBody →
          Exec (model primitives.withConcreteBoxing)
              sourceJoins sourceState sourceBody sourceResult →
          ExplicitCasesPreservation primitives
            discriminator altsPlan
            sourceJoins targetJoins
            sourceState targetState context
            sourceDiscrValue tag sourceBody sourceResult) :
    ExplicitCodePlan.Preserves primitives
      (.cases
        (typeName := typeName)
        (sourceResultType := sourceResultType)
        (targetResultType := targetResultType)
        discriminator altsPlan)
      sourceJoins targetJoins
      sourceState targetState context := by
  intro sourceResult hsource
  rcases
      (Exec.cases_iff
        (model primitives.withConcreteBoxing)
        sourceJoins sourceState
        (.mk typeName sourceResultType sourceDiscr
          sourceAlts.toArray)
        sourceResult).mp hsource with
    ⟨sourceDiscrValue, tag, sourceBody,
      hread, htag, hselect, hbody⟩
  let resources :=
    hbranch hread htag hselect hbody
  have hsourceValueEq :
      resources.simulation.sourceValue = sourceDiscrValue :=
    Option.some.inj
      (resources.simulation.sourceRead.symm.trans hread)
  have hsimulationTag :
      (model primitives.withConcreteBoxing).tag
        resources.simulation.sourceValue sourceState =
          some tag := by
    simpa [hsourceValueEq] using htag
  exact
    ⟨resources.targetResult,
      ⟨.cases
        resources.simulation
        hsimulationTag
        resources.sourceTracked
        resources.caseCompatible
        hselect
        resources.body⟩⟩

/--
An execution-indexed join resource yields universal preservation of a
jump.
-/
theorem ExplicitCodePlan.Preserves.jump
    {primitives : Primitives}
    {joinId : FVarId}
    {arguments : ExplicitArgsPlan}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hbranch :
      ∀ {sourceDecl : FunDecl .impure}
        {sourceValues : List Value}
        {sourceBodyState : State}
        {sourceResult :
          ExecResult (model primitives.withConcreteBoxing)},
        sourceJoins joinId = some sourceDecl →
          EvalArgs (model primitives.withConcreteBoxing)
              sourceState arguments.sourceArgs.toArray.toList
              sourceValues →
          bindParams (model primitives.withConcreteBoxing)
              sourceDecl.params.toList sourceValues sourceState =
                some sourceBodyState →
          Exec (model primitives.withConcreteBoxing)
              sourceJoins sourceBodyState
              sourceDecl.value sourceResult →
          ExplicitJumpPreservation primitives arguments
            sourceJoins targetJoins sourceDecl
            sourceState targetState context sourceResult) :
    ExplicitCodePlan.Preserves primitives
      (.jump (joinId := joinId) arguments)
      sourceJoins targetJoins
      sourceState targetState context := by
  intro sourceResult hsource
  rcases
      (Exec.jump_iff
        (model primitives.withConcreteBoxing)
        sourceJoins sourceState joinId
        arguments.sourceArgs.toArray sourceResult).mp hsource with
    ⟨sourceDecl, sourceValues, sourceBodyState,
      hjoin, hargs, hbind, hbody⟩
  let resources :=
    hbranch hjoin hargs hbind hbody
  exact
    ⟨resources.targetResult,
      ⟨.jump
        resources.envs
        hjoin
        resources.types
        resources.ready
        resources.sourceCaseTypes
        resources.fresh
        resources.state
        resources.body⟩⟩

/--
Execution-indexed cast, mutation, and continuation resources yield universal
preservation of a machine-word field update.
-/
theorem ExplicitCodePlan.Preserves.usizeSet
    {primitives : Primitives}
    {sourceId castId objectId : FVarId}
    {sourceType : Expr}
    {index : Nat}
    {value :
      ExplicitCastPlan sourceId castId
        sourceType ImpureType.usize}
    {sourceNext targetNext : Code .impure}
    {nextPlan : ExplicitCodePlan sourceNext targetNext}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hbranch :
      ∀ {sourceObject sourceValue : Value}
        {sourceSetState : State}
        {sourceResult :
          ExecResult (model primitives.withConcreteBoxing)},
        sourceState.read objectId = some sourceObject →
          sourceState.read sourceId = some sourceValue →
          (model primitives.withConcreteBoxing).usizeSet
              sourceObject index sourceValue
              sourceState sourceSetState →
          Exec (model primitives.withConcreteBoxing)
              sourceJoins sourceSetState
              sourceNext sourceResult →
          ExplicitUSizeSetPreservation
            (sourceId := sourceId)
            (castId := castId)
            (objectId := objectId)
            (sourceType := sourceType)
            (value := value)
            primitives nextPlan
            sourceJoins targetJoins
            sourceState targetState sourceSetState context
            sourceObject sourceValue sourceResult) :
    ExplicitCodePlan.Preserves primitives
      (.usizeSet
        (objectId := objectId)
        (index := index)
        value nextPlan)
      sourceJoins targetJoins
      sourceState targetState context := by
  intro sourceResult hsource
  rcases
      (Exec.usizeSet_iff
        (model primitives.withConcreteBoxing)
        sourceJoins sourceState objectId index sourceId
        sourceNext sourceResult).mp hsource with
    ⟨sourceObject, sourceValue, sourceSetState,
      hobject, hvalue, hset, hnext⟩
  let resources :=
    hbranch hobject hvalue hset hnext
  have hsourceSet :
      (model primitives.withConcreteBoxing).usizeSet
        sourceObject index resources.simulation.sourceValue
        sourceState sourceSetState := by
    simpa [resources.sourceValue_eq] using hset
  exact
    ⟨resources.targetResult,
      ⟨.usizeSet
        resources.simulation
        hobject
        resources.targetObjectRead
        resources.objectRelation
        resources.resources
        hsourceSet
        resources.next⟩⟩

/--
Execution-indexed cast, mutation, and continuation resources yield universal
preservation of a scalar-byte field update.
-/
theorem ExplicitCodePlan.Preserves.scalarSet
    {primitives : Primitives}
    {sourceId castId objectId : FVarId}
    {sourceType fieldType : Expr}
    {index offset : Nat}
    {value :
      ExplicitCastPlan sourceId castId
        sourceType fieldType}
    {sourceNext targetNext : Code .impure}
    {nextPlan : ExplicitCodePlan sourceNext targetNext}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hbranch :
      ∀ {sourceObject sourceValue : Value}
        {sourceSetState : State}
        {sourceResult :
          ExecResult (model primitives.withConcreteBoxing)},
        sourceState.read objectId = some sourceObject →
          sourceState.read sourceId = some sourceValue →
          (model primitives.withConcreteBoxing).scalarSet
              sourceObject index offset sourceValue fieldType
              sourceState sourceSetState →
          Exec (model primitives.withConcreteBoxing)
              sourceJoins sourceSetState
              sourceNext sourceResult →
          ExplicitScalarSetPreservation
            (sourceId := sourceId)
            (castId := castId)
            (objectId := objectId)
            (sourceType := sourceType)
            (fieldType := fieldType)
            (value := value)
            primitives nextPlan
            sourceJoins targetJoins
            sourceState targetState sourceSetState context
            sourceObject sourceValue sourceResult) :
    ExplicitCodePlan.Preserves primitives
      (.scalarSet
        (objectId := objectId)
        (index := index)
        (offset := offset)
        value nextPlan)
      sourceJoins targetJoins
      sourceState targetState context := by
  intro sourceResult hsource
  rcases
      (Exec.scalarSet_iff
        (model primitives.withConcreteBoxing)
        sourceJoins sourceState objectId index offset sourceId
        fieldType sourceNext sourceResult).mp hsource with
    ⟨sourceObject, sourceValue, sourceSetState,
      hobject, hvalue, hset, hnext⟩
  let resources :=
    hbranch hobject hvalue hset hnext
  have hsourceSet :
      (model primitives.withConcreteBoxing).scalarSet
        sourceObject index offset
        resources.simulation.sourceValue fieldType
        sourceState sourceSetState := by
    simpa [resources.sourceValue_eq] using hset
  exact
    ⟨resources.targetResult,
      ⟨.scalarSet
        resources.simulation
        hobject
        resources.targetObjectRead
        resources.objectRelation
        resources.resources
        hsourceSet
        resources.next⟩⟩

/-- Related source and target states preserve unreachability. -/
theorem ExplicitCodePlan.Preserves.unreachable
    {primitives : Primitives}
    {sourceType targetType : Expr}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hstate :
      ExplicitStateRelation primitives
        sourceState targetState context) :
    ExplicitCodePlan.Preserves primitives
      (.unreachable
        (sourceType := sourceType)
        (targetType := targetType))
      sourceJoins targetJoins
      sourceState targetState context := by
  intro sourceResult hsource
  have hresult :=
    (Exec.unreachable_iff
      (model primitives.withConcreteBoxing)
      sourceJoins sourceState sourceType sourceResult).mp hsource
  subst sourceResult
  exact
    ⟨.unreachable targetState,
      ⟨.unreachable hstate⟩⟩

end Runtime

end LeanCodegen

namespace LeanCodegen

open Lean
open Lean.Compiler.LCNF

namespace Runtime

/--
Exhaustive resource provider for universal preservation of one real
`ExplicitCodePlan`.

The recursive let and join branches provide resources for their actual
continuations. Branches whose target result is chosen by runtime control flow
provide one execution-indexed certificate, keeping that result coherent without
using choice.
-/
def ExplicitCodePlan.PreservationResources
    (primitives : Primitives)
    {source target : Code .impure}
    (plan : ExplicitCodePlan source target)
    (sourceJoins targetJoins : JoinEnv)
    (sourceState targetState : State)
    (context : ExplicitValueContext) : Type :=
  match plan with
  | .letDecl (sourceDecl := sourceDecl) letPlan nextPlan =>
      ∀ {sourceFinal : State} {sourceValue : Value},
        EvalLet (model primitives.withConcreteBoxing)
            sourceState sourceDecl.type sourceDecl.value
            sourceFinal sourceValue →
          Σ hsimulation :
              ExplicitLetPlan.Simulation primitives
                letPlan sourceState targetState context,
            PLift (hsimulation.sourceFinal = sourceFinal) ×
              PLift (hsimulation.sourceValue = sourceValue) ×
                ExplicitCodePlan.PreservationResources primitives
                  nextPlan sourceJoins targetJoins
                  (hsimulation.sourceFinal.write
                    sourceDecl.fvarId hsimulation.sourceValue)
                  hsimulation.targetFinal hsimulation.finalContext
  | .joinPoint
      (joinId := joinId)
      (binderName := binderName)
      (params := params)
      (sourceType := sourceType)
      (targetType := targetType)
      (sourceBody := sourceBody)
      (targetBody := targetBody)
      bodyPlan nextPlan =>
      ExplicitCodePlan.PreservationResources primitives nextPlan
        (sourceJoins.insert <|
          .mk joinId binderName params sourceType sourceBody)
        (targetJoins.insert <|
          .mk joinId binderName params targetType targetBody)
        sourceState targetState context
  | .jump (joinId := joinId) arguments =>
      ∀ {sourceDecl : FunDecl .impure}
        {sourceValues : List Value}
        {sourceBodyState : State}
        {sourceResult :
          ExecResult (model primitives.withConcreteBoxing)},
        sourceJoins joinId = some sourceDecl →
          EvalArgs (model primitives.withConcreteBoxing)
              sourceState arguments.sourceArgs.toArray.toList
              sourceValues →
          bindParams (model primitives.withConcreteBoxing)
              sourceDecl.params.toList sourceValues sourceState =
                some sourceBodyState →
          Exec (model primitives.withConcreteBoxing)
              sourceJoins sourceBodyState
              sourceDecl.value sourceResult →
          ExplicitJumpPreservation primitives arguments
            sourceJoins targetJoins sourceDecl
            sourceState targetState context sourceResult
  | .cases
      (typeName := typeName)
      (sourceResultType := sourceResultType)
      (targetResultType := targetResultType)
      (sourceDiscr := sourceDiscr)
      (sourceAlts := sourceAlts)
      discriminator altsPlan =>
      ∀ {sourceDiscrValue : Value}
        {tag : Nat}
        {sourceBody : Code .impure}
        {sourceResult :
          ExecResult (model primitives.withConcreteBoxing)},
        sourceState.read sourceDiscr = some sourceDiscrValue →
          (model primitives.withConcreteBoxing).tag
              sourceDiscrValue sourceState = some tag →
          selectAlt? tag sourceAlts = some sourceBody →
          Exec (model primitives.withConcreteBoxing)
              sourceJoins sourceState sourceBody sourceResult →
          ExplicitCasesPreservation primitives
            discriminator altsPlan
            sourceJoins targetJoins
            sourceState targetState context
            sourceDiscrValue tag sourceBody sourceResult
  | .return (sourceId := sourceId) value =>
      ∀ {sourceValue : Value},
        sourceState.read sourceId = some sourceValue →
          Σ hsimulation :
              ExplicitCastPlan.Simulation primitives
                value sourceState targetState context,
            PLift (hsimulation.sourceValue = sourceValue)
  | .unreachable =>
      ExplicitStateRelation primitives
        sourceState targetState context
  | .usizeSet
      (sourceId := sourceId)
      (castId := castId)
      (objectId := objectId)
      (sourceType := sourceType)
      (index := index)
      (sourceNext := sourceNext)
      value nextPlan =>
      ∀ {sourceObject sourceValue : Value}
        {sourceSetState : State}
        {sourceResult :
          ExecResult (model primitives.withConcreteBoxing)},
        sourceState.read objectId = some sourceObject →
          sourceState.read sourceId = some sourceValue →
          (model primitives.withConcreteBoxing).usizeSet
              sourceObject index sourceValue
              sourceState sourceSetState →
          Exec (model primitives.withConcreteBoxing)
              sourceJoins sourceSetState
              sourceNext sourceResult →
          ExplicitUSizeSetPreservation
            (sourceId := sourceId)
            (castId := castId)
            (objectId := objectId)
            (sourceType := sourceType)
            (value := value)
            primitives nextPlan
            sourceJoins targetJoins
            sourceState targetState sourceSetState context
            sourceObject sourceValue sourceResult
  | .scalarSet
      (sourceId := sourceId)
      (castId := castId)
      (objectId := objectId)
      (sourceType := sourceType)
      (fieldType := fieldType)
      (index := index)
      (offset := offset)
      (sourceNext := sourceNext)
      value nextPlan =>
      ∀ {sourceObject sourceValue : Value}
        {sourceSetState : State}
        {sourceResult :
          ExecResult (model primitives.withConcreteBoxing)},
        sourceState.read objectId = some sourceObject →
          sourceState.read sourceId = some sourceValue →
          (model primitives.withConcreteBoxing).scalarSet
              sourceObject index offset sourceValue fieldType
              sourceState sourceSetState →
          Exec (model primitives.withConcreteBoxing)
              sourceJoins sourceSetState
              sourceNext sourceResult →
          ExplicitScalarSetPreservation
            (sourceId := sourceId)
            (castId := castId)
            (objectId := objectId)
            (sourceType := sourceType)
            (fieldType := fieldType)
            (value := value)
            primitives nextPlan
            sourceJoins targetJoins
            sourceState targetState sourceSetState context
            sourceObject sourceValue sourceResult

private theorem codeLet_next_size_lt
    (decl : LetDecl .impure)
    (next : Code .impure) :
    sizeOf next < sizeOf (Code.let decl next) := by
  change sizeOf next < 1 + sizeOf decl + sizeOf next
  exact
    Nat.lt_add_of_pos_left
      (Nat.add_pos_left Nat.one_pos _)

private theorem codeJoin_next_size_lt
    (decl : FunDecl .impure)
    (next : Code .impure) :
    sizeOf next < sizeOf (Code.jp decl next) := by
  change sizeOf next < 1 + sizeOf decl + sizeOf next
  exact
    Nat.lt_add_of_pos_left
      (Nat.add_pos_left Nat.one_pos _)

/--
An exhaustive resource provider constructs universal preservation for every
real source execution of the plan.
-/
theorem ExplicitCodePlan.PreservationResources.toPreserves
    {primitives : Primitives}
    {source target : Code .impure}
    {plan : ExplicitCodePlan source target}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hresources :
      ExplicitCodePlan.PreservationResources primitives plan
        sourceJoins targetJoins sourceState targetState context) :
    ExplicitCodePlan.Preserves primitives plan
      sourceJoins targetJoins sourceState targetState context := by
  cases plan with
  | letDecl letPlan nextPlan =>
      apply ExplicitCodePlan.Preserves.letDecl
      intro sourceFinal sourceValue hevaluation
      obtain
          ⟨hsimulation, hfinal, hvalue, hnext⟩ :=
        hresources hevaluation
      exact
        ⟨hsimulation, hfinal.down, hvalue.down,
          ExplicitCodePlan.PreservationResources.toPreserves
            hnext⟩
  | joinPoint bodyPlan nextPlan =>
      apply ExplicitCodePlan.Preserves.joinPoint
      exact
        ExplicitCodePlan.PreservationResources.toPreserves
          hresources
  | jump arguments =>
      apply ExplicitCodePlan.Preserves.jump
      intro sourceDecl sourceValues sourceBodyState sourceResult
        hjoin hargs hbind hbody
      exact hresources hjoin hargs hbind hbody
  | cases discriminator altsPlan =>
      apply ExplicitCodePlan.Preserves.cases
      intro sourceDiscrValue tag sourceBody sourceResult
        hread htag hselect hbody
      exact hresources hread htag hselect hbody
  | «return» value =>
      apply ExplicitCodePlan.Preserves.return
      intro sourceValue hread
      obtain ⟨hsimulation, hvalue⟩ :=
        hresources hread
      exact ⟨hsimulation, hvalue.down⟩
  | unreachable =>
      exact
        ExplicitCodePlan.Preserves.unreachable
          hresources
  | usizeSet value nextPlan =>
      apply ExplicitCodePlan.Preserves.usizeSet
      intro sourceObject sourceValue sourceSetState sourceResult
        hobject hvalue hset hnext
      exact hresources hobject hvalue hset hnext
  | scalarSet value nextPlan =>
      apply ExplicitCodePlan.Preserves.scalarSet
      intro sourceObject sourceValue sourceSetState sourceResult
        hobject hvalue hset hnext
      exact hresources hobject hvalue hset hnext
termination_by sizeOf source
decreasing_by
  · subst source
    exact codeLet_next_size_lt _ _
  · subst source
    exact codeJoin_next_size_lt _ _

/--
An exhaustive resource provider yields a real transformed execution with a
related final result for every real source execution.
-/
theorem ExplicitCodePlan.PreservationResources.semanticPreservation
    {primitives : Primitives}
    {source target : Code .impure}
    {plan : ExplicitCodePlan source target}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (hresources :
      ExplicitCodePlan.PreservationResources primitives plan
        sourceJoins targetJoins sourceState targetState context)
    {sourceResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hsource :
      Exec (model primitives.withConcreteBoxing)
        sourceJoins sourceState source sourceResult) :
    ∃ targetResult,
      Exec (model primitives.withConcreteBoxing)
          targetJoins targetState target targetResult ∧
        ExplicitExecResultsRelated primitives
          sourceResult targetResult :=
  hresources.toPreserves.semanticPreservation hsource

end Runtime

end LeanCodegen
