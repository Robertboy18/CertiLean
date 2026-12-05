/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Cases.ObjTag
import LeanCodegen.Simulation.Concrete.Call.Framed

/-!
# Framed object `cases` emitted as an `if` or a `switch`

The emitter lowers a `cases` on an object discriminant with two arms to
`if (lean_obj_tag(x) == cidx) ... else ...` and every other `cases` on it to
`switch (lean_obj_tag(x)) { ... }`. This module proves that such a `cases` has the
framed recursive simulation property `FramedLocatedRecursiveOn invariant` (`Call.Framed`) on the
source states that satisfy an invariant when its arms have it, at the same invariant,
continuations and `reserved` blocks:

* `LocatedEntryRelation.framedObjectTagTwoConstructorRecursive`: two constructor
  arms;
* `LocatedEntryRelation.framedObjectTagConstructorDefaultRecursive`: a
  constructor arm and a default arm;
* `LocatedEntryRelation.framedObjectTagIfRecursive`: both shapes, selected by
  `caseAlternativesUseSwitch alternatives = false`;
* `LocatedEntryRelation.framedObjectTagSwitchRecursive`: the `switch`, selected by
  `caseAlternativesUseSwitch alternatives = true`, from arms that have the property at every
  execution continuation with the same call continuation.

The setup call of the Clight1 header `lean_obj_tag` keeps the `reserved` blocks by
`exists_framedObjectTagCondition` and `exists_framedObjectTagSetup` (`Cases.ObjTag`). The
discriminant is assumed to be a constructor value (`ObjectTagDiscriminant`) in the states that
satisfy the invariant, which `HeapInvariant.discriminantShape` (`Heap/Shape.lean`) proves for
`HeapInvariant shapes`; `IsScalarRuntimeLayer.Call` is assumed through the callee.
`ShapedBodyReady` (`Body/Shaped.lean`) uses both with `invariant := HeapInvariant shapes`:
`framedObjectTagIfRecursive` for its constructor `objectTagIf` and
`framedObjectTagSwitchRecursive` for its constructor `objectTagSwitch`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.GeneratedMain

namespace LocatedEntryRelation

/--
**Framed object `cases` with two constructor arms.** Let the program contain the Clight1
`lean_obj_tag` header slice, at runtime `IsScalarRuntimeLayer.extend base`. A `cases` block on
the local `discriminant` of object type with alternatives
`[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]`, emitted as
`if (lean_obj_tag(x) == firstInfo.cidx) ... else ...`, has the framed
recursive simulation property `FramedLocatedRecursiveOn invariant` when both arms emit no nested
join point and have it, at the same continuations and `reserved` blocks.

The simulations are over the source states that satisfy `invariant`
(`FramedLocatedRecursiveOn`), and `discriminantShape` assumes that in every such state the value of
`discriminant` is a constructor value (`ObjectTagDiscriminant`). For
`invariant := HeapInvariant shapes` with a constructor shape for `discriminant`,
`HeapInvariant.discriminantShape` (`Heap/Shape.lean`) proves it. The setup call keeps the
`reserved` blocks (`exists_framedObjectTagCondition`). Assumes `IsScalarRuntimeLayer.Call`
through the callee.
-/
theorem framedObjectTagTwoConstructorRecursive
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody : Code .impure}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {discriminantType : Expr}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        LeanObjectTagClight.objectType (IsScalarRuntimeLayer.tagIds ids))
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (discriminantShape :
      ∀ (sourceState : Runtime.State) (value : Runtime.Value),
        invariant sourceState →
        sourceState.read discriminant = some value →
        ObjectTagDiscriminant sourceState value)
    (armsJoins :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        FramedLocatedRecursiveOn invariant program (IsScalarRuntimeLayer.extend base) primitives
          projectionIds directContext lowered functionContinuation executionContinuation
          targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
          alt.getCode) :
    FramedLocatedRecursiveOn invariant program (IsScalarRuntimeLayer.extend base) primitives
      projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
      (.cases
        (.mk typeName resultType discriminant
          ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩)) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located sourceTyped sourceInvariant rootExtension rootFrame execution
  obtain
      ⟨sourceDiscriminant, sourceTag, selectedBody, discriminantRead, tagRead,
        caseSelection, bodyExecution⟩ :=
    (Exec.cases_iff _ _ _ _ _).mp execution
  have selection :
      selectAlt? sourceTag [.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody] =
        some selectedBody :=
    caseSelection
  rcases CasesLowering.ofChecked located.entry.checkedLowering with
    ⟨parent⟩
  rcases parent.twoConstructors selection with ⟨optimized⟩
  let caseRoute :
      SelectedCaseLowering directContext LP64ClightContext.context
        loweringState typeName resultType discriminant
        [.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]
        sourceTag selectedBody parent :=
    .optimized
      (optimized.toSelectedCaseLowering
        [.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]
        selection parent.alternativesEmission)
  have selectedInitialShape :
      if firstInfo.cidx = sourceTag then
        caseRoute.bodyData.selected.bodyInitialState =
          optimized.conditionState
      else
        caseRoute.bodyData.selected.bodyInitialState =
          optimized.thenState := by
    by_cases selectedThen : firstInfo.cidx = sourceTag
    · have codeShape : selectedBody = firstBody := by
        simpa [selectedThen] using optimized.selectedCodeShape
      subst selectedBody
      simp [caseRoute, SelectedCaseLowering.bodyData,
        OptimizedCaseLowering.toSelectedCaseLowering,
        OptimizedCaseLowering.lowering, selectedThen]
    · have codeShape : selectedBody = secondBody := by
        simpa [selectedThen] using optimized.selectedCodeShape
      subst selectedBody
      simp [caseRoute, SelectedCaseLowering.bodyData,
        OptimizedCaseLowering.toSelectedCaseLowering,
        OptimizedCaseLowering.lowering, selectedThen]
  obtain
      ⟨branchTemps, branchMemory, laterAllocation, setupTraces, conditionValue,
        setupSteps, evaluation, comparison, branchFrame, extension, laterLocated⟩ :=
    exists_framedObjectTagCondition slice identifier leanObjectType located
      objectTagAbsent compatibility discriminantLookup objectType
      discriminantRead
      (discriminantShape sourceState sourceDiscriminant sourceInvariant discriminantRead)
      tagRead parent.tagEmission optimized.literalEmission
      optimized.conditionLowering
      (fun block isReserved => rootFrame.validBlock (reservedValid block isReserved))
      (.sequence
        (.ifThenElse optimized.conditionResult.value
          optimized.thenStatement optimized.elseStatement)
        executionContinuation)
  obtain ⟨bodyLowering, bodyLocated⟩ :=
    laterLocated.selectedCase parent caseRoute selection
  obtain ⟨alt, mem, getCode_eq⟩ := selectAlt?_mem selection
  have armJoins :
      Direct.emitJoinPoints directContext selectedBody = .ok [] := by
    rw [← getCode_eq]
    exact armsJoins alt mem
  have joins_eq : bodyLowering.clightJoins = [] :=
    bodyLowering.clightJoins_eq_nil armJoins
  rw [joins_eq] at bodyLocated
  have armRecursive := @armsRecursive alt mem
  rw [getCode_eq] at armRecursive
  obtain ⟨body⟩ :=
    armRecursive reservedValid rootAvoids rootBelow localsUnreserved bodyLocated sourceTyped
      sourceInvariant (rootExtension.trans extension) (rootFrame.trans branchFrame)
      bodyExecution
  rw [← joins_eq] at body
  let generated := bodyLowering.generated (simulation := body.simulation)
  have bodyInitial :
      if firstInfo.cidx = sourceTag then
        generated.bodyInitialLoweringState = optimized.conditionState
      else
        generated.bodyInitialLoweringState = optimized.thenState :=
    selectedInitialShape
  let simulation :=
    BasicBlockSimulation.optimizedTwoConstructorCases
      (typeName := typeName) (resultType := resultType)
      generated parent.tagEmission optimized.thenEmission
      optimized.elseEmission optimized.literalEmission
      optimized.conditionLowering optimized.thenLowering
      optimized.elseLowering bodyInitial discriminantRead tagRead selection
      setupSteps evaluation comparison
  exact
    ⟨{
      simulation := simulation
      derivation := .cases body.derivation simulation
    }⟩

/--
**Framed object `cases` with a constructor arm and a default arm.** Let the program contain the
Clight1 `lean_obj_tag` header slice, at runtime `IsScalarRuntimeLayer.extend base`. A `cases`
block on the local `discriminant` of object type with alternatives
`[.ctorAlt info thenCode, .default elseCode]`, emitted as
`if (lean_obj_tag(x) == info.cidx) ... else ...`, has the framed
recursive simulation property `FramedLocatedRecursiveOn invariant` when both arms emit no nested
join point and have it, at the same continuations and `reserved` blocks.

The simulations are over the source states that satisfy `invariant`
(`FramedLocatedRecursiveOn`), and `discriminantShape` assumes that in every such state the value of
`discriminant` is a constructor value (`ObjectTagDiscriminant`). For
`invariant := HeapInvariant shapes` with a constructor shape for `discriminant`,
`HeapInvariant.discriminantShape` (`Heap/Shape.lean`) proves it. The setup call keeps the
`reserved` blocks (`exists_framedObjectTagCondition`). Assumes `IsScalarRuntimeLayer.Call`
through the callee.
-/
theorem framedObjectTagConstructorDefaultRecursive
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {info : CtorInfo}
    {thenCode elseCode : Code .impure}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {discriminantType : Expr}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        LeanObjectTagClight.objectType (IsScalarRuntimeLayer.tagIds ids))
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (discriminantShape :
      ∀ (sourceState : Runtime.State) (value : Runtime.Value),
        invariant sourceState →
        sourceState.read discriminant = some value →
        ObjectTagDiscriminant sourceState value)
    (armsJoins :
      ∀ alt ∈ [Alt.ctorAlt info thenCode, .default elseCode],
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ [Alt.ctorAlt info thenCode, .default elseCode],
        FramedLocatedRecursiveOn invariant program (IsScalarRuntimeLayer.extend base) primitives
          projectionIds directContext lowered functionContinuation executionContinuation
          targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
          alt.getCode) :
    FramedLocatedRecursiveOn invariant program (IsScalarRuntimeLayer.extend base) primitives
      projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
      (.cases
        (.mk typeName resultType discriminant ⟨[.ctorAlt info thenCode, .default elseCode]⟩)) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located sourceTyped sourceInvariant rootExtension rootFrame execution
  obtain
      ⟨sourceDiscriminant, sourceTag, selectedBody, discriminantRead, tagRead,
        caseSelection, bodyExecution⟩ :=
    (Exec.cases_iff _ _ _ _ _).mp execution
  have selection :
      selectAlt? sourceTag [.ctorAlt info thenCode, .default elseCode] = some selectedBody :=
    caseSelection
  rcases CasesLowering.ofChecked located.entry.checkedLowering with
    ⟨parent⟩
  rcases parent.constructorDefault selection with ⟨optimized⟩
  let caseRoute :
      SelectedCaseLowering directContext LP64ClightContext.context
        loweringState typeName resultType discriminant [.ctorAlt info thenCode, .default elseCode]
        sourceTag selectedBody parent :=
    .optimized
      (optimized.toSelectedCaseLowering [.ctorAlt info thenCode, .default elseCode]
        selection parent.alternativesEmission)
  have selectedInitialShape :
      if info.cidx = sourceTag then
        caseRoute.bodyData.selected.bodyInitialState =
          optimized.conditionState
      else
        caseRoute.bodyData.selected.bodyInitialState =
          optimized.thenState := by
    by_cases selectedThen : info.cidx = sourceTag
    · have codeShape : selectedBody = thenCode := by
        simpa [selectedThen] using optimized.selectedCodeShape
      subst selectedBody
      simp [caseRoute, SelectedCaseLowering.bodyData,
        OptimizedCaseLowering.toSelectedCaseLowering,
        OptimizedCaseLowering.lowering, selectedThen]
    · have codeShape : selectedBody = elseCode := by
        simpa [selectedThen] using optimized.selectedCodeShape
      subst selectedBody
      simp [caseRoute, SelectedCaseLowering.bodyData,
        OptimizedCaseLowering.toSelectedCaseLowering,
        OptimizedCaseLowering.lowering, selectedThen]
  obtain
      ⟨branchTemps, branchMemory, laterAllocation, setupTraces, conditionValue,
        setupSteps, evaluation, comparison, branchFrame, extension, laterLocated⟩ :=
    exists_framedObjectTagCondition slice identifier leanObjectType located
      objectTagAbsent compatibility discriminantLookup objectType
      discriminantRead
      (discriminantShape sourceState sourceDiscriminant sourceInvariant discriminantRead)
      tagRead parent.tagEmission optimized.literalEmission
      optimized.conditionLowering
      (fun block isReserved => rootFrame.validBlock (reservedValid block isReserved))
      (.sequence
        (.ifThenElse optimized.conditionResult.value
          optimized.thenStatement optimized.elseStatement)
        executionContinuation)
  obtain ⟨bodyLowering, bodyLocated⟩ :=
    laterLocated.selectedCase parent caseRoute selection
  obtain ⟨alt, mem, getCode_eq⟩ := selectAlt?_mem selection
  have armJoins :
      Direct.emitJoinPoints directContext selectedBody = .ok [] := by
    rw [← getCode_eq]
    exact armsJoins alt mem
  have joins_eq : bodyLowering.clightJoins = [] :=
    bodyLowering.clightJoins_eq_nil armJoins
  rw [joins_eq] at bodyLocated
  have armRecursive := @armsRecursive alt mem
  rw [getCode_eq] at armRecursive
  obtain ⟨body⟩ :=
    armRecursive reservedValid rootAvoids rootBelow localsUnreserved bodyLocated sourceTyped
      sourceInvariant (rootExtension.trans extension) (rootFrame.trans branchFrame)
      bodyExecution
  rw [← joins_eq] at body
  let generated := bodyLowering.generated (simulation := body.simulation)
  have bodyInitial :
      if info.cidx = sourceTag then
        generated.bodyInitialLoweringState = optimized.conditionState
      else
        generated.bodyInitialLoweringState = optimized.thenState :=
    selectedInitialShape
  let simulation :=
    BasicBlockSimulation.optimizedConstructorDefaultCases
      (typeName := typeName) (resultType := resultType)
      generated parent.tagEmission optimized.thenEmission
      optimized.elseEmission optimized.literalEmission
      optimized.conditionLowering optimized.thenLowering
      optimized.elseLowering bodyInitial discriminantRead tagRead selection
      setupSteps evaluation comparison
  exact
    ⟨{
      simulation := simulation
      derivation := .cases body.derivation simulation
    }⟩

/--
**Framed object `cases` emitted as an `if`.** Let the program contain the Clight1
`lean_obj_tag` header slice, at runtime `IsScalarRuntimeLayer.extend base`. A `cases` block on
the local `discriminant` of object type whose alternatives the emitter lowers to
`if (lean_obj_tag(x) == cidx) ... else ...` (`caseAlternativesUseSwitch alternatives = false`,
that is `[ctor, ctor]` or `[ctor, default]`) has the framed recursive simulation property
`FramedLocatedRecursiveOn invariant` when every arm emits no nested join point and has it, at
the same continuations and `reserved` blocks.

The simulations are over the source states that satisfy `invariant`
(`FramedLocatedRecursiveOn`), and `discriminantShape` assumes that in every such state the value of
`discriminant` is a constructor value (`ObjectTagDiscriminant`). For
`invariant := HeapInvariant shapes` with a constructor shape for `discriminant`,
`HeapInvariant.discriminantShape` (`Heap/Shape.lean`) proves it. Assumes
`IsScalarRuntimeLayer.Call` through the callee.
-/
theorem framedObjectTagIfRecursive
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {discriminantType : Expr}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        LeanObjectTagClight.objectType (IsScalarRuntimeLayer.tagIds ids))
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (discriminantShape :
      ∀ (sourceState : Runtime.State) (value : Runtime.Value),
        invariant sourceState →
        sourceState.read discriminant = some value →
        ObjectTagDiscriminant sourceState value)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        FramedLocatedRecursiveOn invariant program (IsScalarRuntimeLayer.extend base) primitives
          projectionIds directContext lowered functionContinuation executionContinuation
          targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
          alt.getCode) :
    FramedLocatedRecursiveOn invariant program (IsScalarRuntimeLayer.extend base) primitives
      projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) := by
  cases alternatives with
  | nil =>
      simp [caseAlternativesUseSwitch] at route
  | cons first rest =>
      cases first with
      | alt name parameters code impossible =>
          cases impossible
      | default firstCode =>
          simp [caseAlternativesUseSwitch] at route
      | ctorAlt firstInfo firstCode =>
          cases rest with
          | nil =>
              simp [caseAlternativesUseSwitch] at route
          | cons second tail =>
              cases second with
              | alt name parameters code impossible =>
                  cases impossible
              | ctorAlt secondInfo secondCode =>
                  cases tail with
                  | nil =>
                      exact
                        framedObjectTagTwoConstructorRecursive slice identifier
                          leanObjectType compatibility objectTagAbsent discriminantLookup
                          objectType discriminantShape armsJoins armsRecursive
                  | cons third tail =>
                      simp [caseAlternativesUseSwitch] at route
              | default secondCode =>
                  cases tail with
                  | nil =>
                      exact
                        framedObjectTagConstructorDefaultRecursive slice identifier
                          leanObjectType compatibility objectTagAbsent discriminantLookup
                          objectType discriminantShape armsJoins armsRecursive
                  | cons third tail =>
                      simp [caseAlternativesUseSwitch] at route

/--
**Framed object `cases` emitted as a `switch`.** Let the program contain the Clight1
`lean_obj_tag` header slice, at runtime `IsScalarRuntimeLayer.extend base`. A `cases` block on
the local `discriminant` of object type whose alternatives take the general switch route
(`caseAlternativesUseSwitch alternatives = true`), emitted as
`switch (lean_obj_tag(x)) { case cidx: ... default: ... }`, has the framed recursive simulation
property `FramedLocatedRecursiveOn invariant` when every alternative emits no nested join point
and has it at every execution continuation with the call continuation of
`executionContinuation`, at the same function continuation and `reserved` blocks.

The setup call of `lean_obj_tag` keeps the `reserved` blocks and leaves the tag as an `unsigned
int` value below `2^32` (`exists_framedObjectTagSetup`), so the `switch` selects the arm of the
source case tag (`switch_uint32`); the selected alternative runs at the continuation CompCert
installs for a switch arm. `discriminantShape` assumes that in every state of `invariant` the
value of `discriminant` is a constructor value (`ObjectTagDiscriminant`), which
`HeapInvariant.discriminantShape` (`Heap/Shape.lean`) proves for `HeapInvariant shapes` with a
constructor shape for `discriminant`. Assumes `IsScalarRuntimeLayer.Call` through the
callee.
-/
theorem framedObjectTagSwitchRecursive
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {discriminantType : Expr}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        LeanObjectTagClight.objectType (IsScalarRuntimeLayer.tagIds ids))
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (discriminantShape :
      ∀ (sourceState : Runtime.State) (value : Runtime.Value),
        invariant sourceState →
        sourceState.read discriminant = some value →
        ObjectTagDiscriminant sourceState value)
    (route : caseAlternativesUseSwitch alternatives = true)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        ∀ armContinuation :
            ClightSemantics.Continuation
              (clightModel program (IsScalarRuntimeLayer.extend base)),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          FramedLocatedRecursiveOn invariant program (IsScalarRuntimeLayer.extend base)
            primitives projectionIds directContext lowered functionContinuation armContinuation
            targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
            alt.getCode) :
    FramedLocatedRecursiveOn invariant program (IsScalarRuntimeLayer.extend base) primitives
      projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation reserved rootMemory returnType sourceJoins sourceResult
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located sourceTyped sourceInvariant rootExtension rootFrame execution
  obtain
      ⟨sourceDiscriminant, sourceTag, selectedBody, discriminantRead, tagRead,
        caseSelection, bodyExecution⟩ :=
    (Exec.cases_iff _ _ _ _ _).mp execution
  have selection : selectAlt? sourceTag alternatives = some selectedBody :=
    caseSelection
  rcases CasesLowering.ofChecked located.entry.checkedLowering with
    ⟨parent⟩
  rcases SelectedCaseLowering.ofSwitch parent route selection with
    ⟨switchRoute⟩
  rcases switchRoute with
    ⟨surfaceArms, armsEmission, surfaceShape, switchLowering, selected⟩
  let caseRoute :
      SelectedCaseLowering directContext LP64ClightContext.context
        loweringState typeName resultType discriminant alternatives
        sourceTag selectedBody parent :=
    .switch route surfaceArms armsEmission surfaceShape switchLowering
      selected
  obtain
      ⟨tagFits, tagResult, tagState, branchTemps, branchMemory, laterAllocation, setupTraces,
        tagLowering, setupSteps, evaluation, valueType, branchFrame, extension, laterLocated⟩ :=
    exists_framedObjectTagSetup slice identifier leanObjectType located
      objectTagAbsent discriminantLookup objectType discriminantRead
      (discriminantShape sourceState sourceDiscriminant sourceInvariant discriminantRead)
      tagRead parent.tagEmission
      (fun block isReserved => rootFrame.validBlock (reservedValid block isReserved))
      (.sequence
        (.switch switchLowering.tagResult.value switchLowering.clightArms)
        executionContinuation)
  have tagResult_eq : tagResult = switchLowering.tagResult :=
    congrArg Prod.fst (Except.ok.inj (tagLowering.symm.trans switchLowering.tagLowering))
  subst tagResult_eq
  have argument :
      (clightModel program (IsScalarRuntimeLayer.extend base)).switchArgument
          (.int (UInt32.ofNat sourceTag)) switchLowering.tagResult.value.typeOf =
        some (Int.ofNat sourceTag) := by
    have law :=
      (LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.laws program
        (IsScalarRuntimeLayer.extend base)).switch_uint32 (UInt32.ofNat sourceTag)
    rw [UInt32.toNat_ofNat_of_lt' tagFits] at law
    rw [valueType]
    exact law
  obtain ⟨bodyLowering, bodyLocated⟩ :=
    laterLocated.selectedCase parent caseRoute selection
  obtain ⟨alt, mem, getCode_eq⟩ := selectAlt?_mem selection
  have armJoins :
      Direct.emitJoinPoints directContext selectedBody = .ok [] := by
    rw [← getCode_eq]
    exact armsJoins alt mem
  have joins_eq : bodyLowering.clightJoins = [] :=
    bodyLowering.clightJoins_eq_nil armJoins
  rw [joins_eq] at bodyLocated
  have armRecursive :=
    armsRecursive alt mem
      (.sequence
        (ClightSemantics.sequenceOfLabeledStatements selected.clightTail)
        (.switch executionContinuation))
      rfl
  rw [getCode_eq] at armRecursive
  obtain ⟨body⟩ :=
    armRecursive reservedValid rootAvoids rootBelow localsUnreserved bodyLocated sourceTyped
      sourceInvariant (rootExtension.trans extension) (rootFrame.trans branchFrame)
      bodyExecution
  rw [← joins_eq] at body
  let generated := bodyLowering.generated (simulation := body.simulation)
  let simulation :=
    BasicBlockSimulation.emittedSwitchCases
      (typeName := typeName) (resultType := resultType)
      generated parent.tagEmission route armsEmission
      switchLowering.tagLowering switchLowering.armsLowering
      caseRoute.bodyData.selected.emission
      caseRoute.bodyData.selected.lowering
      selected.targetSelection discriminantRead tagRead selection
      setupSteps evaluation argument
  exact
    ⟨{
      simulation := simulation
      derivation := .cases body.derivation simulation
    }⟩

end LocatedEntryRelation

end LeanCodegen.CompCert.V318.Concrete.Runtime
