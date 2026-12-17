/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.ObjTagCallee
import CertiLean.Simulation.Concrete.Call.Framed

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
* `LocatedEntryRelation.framedObjectTagSwitchJoinsRecursive`: the `switch`, selected by
  `caseAlternativesUseSwitch alternatives = true`, from arms that have the property followed by
  their join points at every execution continuation with the same call continuation.
* `LocatedEntryRelation.framedObjectTagJoinlessRecursive`: either route, from arms without join
  points that have the property at every execution continuation with the same call continuation.

The two shapes hold for arms that declare join points: each arm has the property followed by the
join points its lowering declares (`EmittedCodeLowering.clightJoins`), which is how the arm is
located inside the emitted `if` or `switch` (`LocatedEntryRelation.selectedCase`).
`framedObjectTagIfJoinsRecursive` is the dispatch of the `if` for such arms, each of which may
assume at its entry that it is the selected arm (`AltSelected`: the tag of the discriminant is the
arm's constructor index, `selectAlt?_selected`), and `framedObjectTagIfRecursive` its case of arms
that do not assume it (`LocatedRecursiveWith.mono_invariant`) and declare no join points (their
join points are empty, `EmittedCodeLowering.clightJoins_eq_nil`). The `switch` takes such arms
too, at every execution continuation with the same call continuation, each of which may assume at
its entry that it is the selected arm (`framedObjectTagSwitchJoinsRecursive`); arms without join
points are its case at empty join points (`clightJoins_eq_nil`), and arms that do not assume they
are selected have it by `mono_invariant`.

The setup call of the Clight1 header `lean_obj_tag` keeps the `reserved` blocks by
`exists_framedObjectTagCondition_of_callee` and `exists_framedObjectTagSetup_of_callee`
(`Cases.ObjTag`). The callee is assumed to return the source case tag of the discriminant at
every entry from a state that satisfies the invariant (`ObjectTagCalleeRuns`,
`Body/ObjTagCallee.lean`): `ObjectTagCalleeRuns.of_shape` proves it for a constructor
discriminant (`ObjectTagDiscriminant`), which `HeapInvariant.discriminantShape`
(`Heap/Shape.lean`) gives for `HeapInvariant shapes`, and `ObjectTagCalleeRuns.of_headers` for a
heap object of any kind under the header tag relation; `IsScalarRuntimeLayer.Call` is assumed
through the callee. `ShapedBodyReady` (`Body/Shaped.lean`) uses both theorems with
`invariant := HeapInvariant shapes` and `ObjectTagCalleeRuns.of_shape`:
`framedObjectTagIfRecursive` for its constructor `objectTagIf` and
`framedObjectTagSwitchJoinsRecursive` for its constructor `objectTagSwitch`.

Each theorem holds at every result relation `resultRelation` and every list `premises` of entry
premises (`LocatedRecursiveWith … resultRelation code (entryPremises := premises)` at the root
frame `⟨reserved, rootMemory, returnType⟩` and the invariant `invariant`) whose members survive
target steps that keep every existing block in a world that extends the entry one (`keeps`,
`KeepsPreserveTarget`, such as `CountsReady headroom`): the setup call of `lean_obj_tag` keeps every
block valid at the entry, so the premises reach the arm. At `premises := []` (where `keeps` holds
by default) and the framed `ResultRelation`, this is `FramedLocatedRecursiveOn invariant`.
`withEntryPremises_iff` reads the entry premises as one conjunction.

Each theorem also holds for a `cases` followed by any Clight statements `clightTail` at a located
entry anchored at any lexical root `root` (the arm of a join point or the body of a function with
join points), when the arms have the property at their join points and the same root: the arms of
the `if` under `afterSourceSeq clightTail executionContinuation`, the continuation of the `if`
followed by `clightTail` (`executionContinuation` at `clightTail = []`), and the arms of the
`switch` at every continuation with the call continuation of `executionContinuation`
(`Continuation.callContinuation_afterSourceSeq`). The emitted statement and `clightTail` are
joined by `RecursiveBasicBlockSimulation.casesWithSingletonTail`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain

/-- The arm `alt` of a `cases` on the local `discriminant` is selected in `state`: a constructor
arm when `discriminant` reads a value whose tag is the arm's constructor index, every other arm
always. -/
def AltSelected (primitives : Runtime.Primitives) (discriminant : FVarId) :
    Alt .impure → Runtime.State → Prop
  | .ctorAlt info _, state => ∃ value, state.read discriminant = some value ∧
      (Runtime.model primitives).tag value state = some info.cidx
  | _, _ => True

/-- The body `selectAlt?` selects at the tag of the value of `discriminant` is the code of an
alternative that is selected in that state (`AltSelected`). -/
theorem selectAlt?_selected {primitives : Runtime.Primitives} {discriminant : FVarId}
    {state : Runtime.State} {value : Runtime.Value} {tag : Nat}
    {alternatives : List (Alt .impure)} {body : Code .impure}
    (read : state.read discriminant = some value)
    (tagRead : (Runtime.model primitives).tag value state = some tag)
    (selection : selectAlt? tag alternatives = some body) :
    ∃ alt ∈ alternatives, alt.getCode = body ∧ AltSelected primitives discriminant alt state := by
  suffices ctor : ∀ {alternatives : List (Alt .impure)} {code : Code .impure},
      findCtorBody? tag alternatives = some code →
        ∃ info, Alt.ctorAlt info code ∈ alternatives ∧ info.cidx = tag by
    unfold selectAlt? at selection
    split at selection
    · next code found =>
      cases selection
      obtain ⟨info, member, cidx⟩ := ctor found
      exact ⟨_, member, rfl, value, read, by rw [cidx]; exact tagRead⟩
    · exact ⟨_, findDefaultBody?_mem selection, rfl, trivial⟩
  intro alternatives code found
  induction alternatives with
  | nil => cases found
  | cons alternative alternatives induction =>
    cases alternative with
    | alt _ _ _ impossible => cases impossible
    | ctorAlt info armCode =>
      by_cases hit : info.cidx = tag
      · simp only [findCtorBody?, hit, ↓reduceIte, Option.some.injEq] at found
        subst found
        exact ⟨info, List.mem_cons_self .., hit⟩
      · simp only [findCtorBody?, hit, ↓reduceIte] at found
        obtain ⟨other, member, cidx⟩ := induction found
        exact ⟨other, List.mem_cons_of_mem _ member, cidx⟩
    | default armCode =>
      simp only [findCtorBody?] at found
      obtain ⟨other, member, cidx⟩ := induction found
      exact ⟨other, List.mem_cons_of_mem _ member, cidx⟩

/-- A located simulation on the source states of `invariant` is one on the states of every
stronger invariant `stronger`, under every list of entry premises. Every frame, code, Clight tail
and lexical root. -/
theorem LocatedRecursiveWith.mono_invariant
    {frame : Option RootFrame} {invariant stronger : Runtime.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (implies : ∀ state, stronger state → invariant state)
    (recursive :
      LocatedRecursiveWith frame (some invariant) program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation code clightTail root premises) :
    LocatedRecursiveWith frame (some stronger) program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation code clightTail root premises := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · intro _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed holds =>
      withEntryPremises_iff.mp (recursive located) held typed (implies _ holds)
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed holds =>
      withEntryPremises_iff.mp (recursive valid avoids below unreserved located) held typed
        (implies _ holds)

namespace LocatedEntryRelation

/--
**Framed object `cases` with two constructor arms.** Let the program contain the Clight1
`lean_obj_tag` header slice, at runtime `IsScalarRuntimeLayer.extend base`. A `cases` block on
the local `discriminant` of object type with alternatives
`[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]`, emitted as
`if (lean_obj_tag(x) == firstInfo.cidx) ... else ...`, has the framed
recursive simulation property `FramedLocatedRecursiveOn invariant` when both arms have it followed
by the join points their lowering declares (`EmittedCodeLowering.clightJoins`, none when an arm
emits no nested join point), at the same continuations and `reserved` blocks. Each arm needs
it only on the source states of `invariant` in which it is the selected arm (`AltSelected`).

The simulations are over the source states that satisfy `invariant` (`FramedLocatedRecursiveOn`),
and `tagCallee` assumes that at every entry from such a state the callee `lean_obj_tag` returns the
source case tag of `discriminant` (`ObjectTagCalleeRuns`): `ObjectTagCalleeRuns.of_shape` proves it
when the value of `discriminant` is a constructor value (`ObjectTagDiscriminant`) in every such
state, which `HeapInvariant.discriminantShape` (`Heap/Shape.lean`) proves for
`invariant := HeapInvariant shapes` with a constructor shape for `discriminant`, and
`ObjectTagCalleeRuns.of_headers` for a heap object of any kind under the header tag relation. The
setup call keeps the `reserved` blocks (`exists_framedObjectTagCondition_of_callee`). Assumes
`IsScalarRuntimeLayer.Call` through the callee. It holds at every result relation and at every list
of entry premises that `keeps` survive the setup call (`KeepsPreserveTarget`); at none it is the
framed form. It holds followed by every Clight tail `clightTail` at every lexical root `root` when
the arms have it at their join points and the same root under
`afterSourceSeq clightTail executionContinuation`.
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (tagCallee :
      ObjectTagCalleeRuns program base ids projectionIds invariant premises discriminant)
    (armsRecursive :
      ∀ alt ∈ [Alt.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody],
        ∀ {surfaceBody : Surface.Statement} {initialState finalState : ToClight.State}
          {clightBody : Clight.Statement}
          (lowering :
            EmittedCodeLowering directContext LP64ClightContext.context alt.getCode
              surfaceBody initialState finalState clightBody),
          LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
            (some fun state => invariant state ∧ AltSelected primitives discriminant alt state)
            program (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext
            lowered functionContinuation
            (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
            targetLocals rootAllocation sourceJoins sourceResult resultRelation alt.getCode
            lowering.clightJoins root (entryPremises := premises))
    (keeps : ∀ premise ∈ premises, KeepsPreserveTarget premise := by
      intro _ member; cases member) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation
      (.cases
        (.mk typeName resultType discriminant
          ⟨[.ctorAlt firstInfo firstBody, .ctorAlt secondInfo secondBody]⟩))
      clightTail root (entryPremises := premises) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located
  refine withEntryPremises_iff.mpr fun held => ?_
  intro sourceTyped sourceInvariant rootExtension rootFrame execution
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
    exists_framedObjectTagCondition_of_callee slice identifier leanObjectType located
      objectTagAbsent compatibility discriminantLookup objectType
      discriminantRead
      (tagCallee _ allocation sourceState targetMemory sourceInvariant held
        located.entry.invariant.state.runtime sourceDiscriminant discriminantRead sourceTag tagRead)
      parent.tagEmission optimized.literalEmission
      optimized.conditionLowering
      (reserved := targetMemory.validBlock) (fun _ valid => valid)
      (.sequence
        (.ifThenElse optimized.conditionResult.value
          optimized.thenStatement optimized.elseStatement)
        (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation))
  have existing : targetMemory.PreservesExistingBlocks branchMemory :=
    ⟨branchFrame.frontierMonotone, branchFrame.agrees⟩
  obtain ⟨bodyLowering, bodyLocated⟩ :=
    laterLocated.selectedCase parent caseRoute selection
  obtain ⟨alt, mem, getCode_eq, altSelected⟩ :=
    selectAlt?_selected (state := sourceState) (discriminant := discriminant)
      discriminantRead tagRead selection
  have armRecursive := @armsRecursive alt mem
  rw [getCode_eq] at armRecursive
  obtain ⟨body⟩ :=
    withEntryPremises_iff.mp
      (armRecursive bodyLowering reservedValid rootAvoids rootBelow localsUnreserved
        bodyLocated)
      (fun premise member =>
        keeps premise member located.entry.invariant.state.runtime extension existing
          (held premise member))
      sourceTyped ⟨sourceInvariant, altSelected⟩ (rootExtension.trans extension)
      (rootFrame.trans (existing.preservesReservedBlocks fun block isReserved =>
        rootFrame.validBlock (reservedValid block isReserved)))
      bodyExecution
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
    ⟨CertiLean.EmitC.Simulation.RecursiveBasicBlockSimulation.casesWithSingletonTail
      (clightTail := clightTail) (continuation := executionContinuation)
      body simulation (parent.simulationStatements simulation) parent.statement_ne_skip⟩

/--
**Framed object `cases` with a constructor arm and a default arm.** Let the program contain the
Clight1 `lean_obj_tag` header slice, at runtime `IsScalarRuntimeLayer.extend base`. A `cases`
block on the local `discriminant` of object type with alternatives
`[.ctorAlt info thenCode, .default elseCode]`, emitted as
`if (lean_obj_tag(x) == info.cidx) ... else ...`, has the framed
recursive simulation property `FramedLocatedRecursiveOn invariant` when both arms have it followed
by the join points their lowering declares (`EmittedCodeLowering.clightJoins`, none when an arm
emits no nested join point), at the same continuations and `reserved` blocks. Each arm needs
it only on the source states of `invariant` in which it is the selected arm (`AltSelected`).

The simulations are over the source states that satisfy `invariant` (`FramedLocatedRecursiveOn`),
and `tagCallee` assumes that at every entry from such a state the callee `lean_obj_tag` returns the
source case tag of `discriminant` (`ObjectTagCalleeRuns`): `ObjectTagCalleeRuns.of_shape` proves it
when the value of `discriminant` is a constructor value (`ObjectTagDiscriminant`) in every such
state, which `HeapInvariant.discriminantShape` (`Heap/Shape.lean`) proves for
`invariant := HeapInvariant shapes` with a constructor shape for `discriminant`, and
`ObjectTagCalleeRuns.of_headers` for a heap object of any kind under the header tag relation. The
setup call keeps the `reserved` blocks (`exists_framedObjectTagCondition_of_callee`). Assumes
`IsScalarRuntimeLayer.Call` through the callee. It holds at every result relation and at every list
of entry premises that `keeps` survive the setup call (`KeepsPreserveTarget`); at none it is the
framed form. It holds followed by every Clight tail `clightTail` at every lexical root `root` when
the arms have it at their join points and the same root under
`afterSourceSeq clightTail executionContinuation`.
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (tagCallee :
      ObjectTagCalleeRuns program base ids projectionIds invariant premises discriminant)
    (armsRecursive :
      ∀ alt ∈ [Alt.ctorAlt info thenCode, .default elseCode],
        ∀ {surfaceBody : Surface.Statement} {initialState finalState : ToClight.State}
          {clightBody : Clight.Statement}
          (lowering :
            EmittedCodeLowering directContext LP64ClightContext.context alt.getCode
              surfaceBody initialState finalState clightBody),
          LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
            (some fun state => invariant state ∧ AltSelected primitives discriminant alt state)
            program (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext
            lowered functionContinuation
            (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
            targetLocals rootAllocation sourceJoins sourceResult resultRelation alt.getCode
            lowering.clightJoins root (entryPremises := premises))
    (keeps : ∀ premise ∈ premises, KeepsPreserveTarget premise := by
      intro _ member; cases member) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation
      (.cases
        (.mk typeName resultType discriminant ⟨[.ctorAlt info thenCode, .default elseCode]⟩))
      clightTail root (entryPremises := premises) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located
  refine withEntryPremises_iff.mpr fun held => ?_
  intro sourceTyped sourceInvariant rootExtension rootFrame execution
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
    exists_framedObjectTagCondition_of_callee slice identifier leanObjectType located
      objectTagAbsent compatibility discriminantLookup objectType
      discriminantRead
      (tagCallee _ allocation sourceState targetMemory sourceInvariant held
        located.entry.invariant.state.runtime sourceDiscriminant discriminantRead sourceTag tagRead)
      parent.tagEmission optimized.literalEmission
      optimized.conditionLowering
      (reserved := targetMemory.validBlock) (fun _ valid => valid)
      (.sequence
        (.ifThenElse optimized.conditionResult.value
          optimized.thenStatement optimized.elseStatement)
        (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation))
  have existing : targetMemory.PreservesExistingBlocks branchMemory :=
    ⟨branchFrame.frontierMonotone, branchFrame.agrees⟩
  obtain ⟨bodyLowering, bodyLocated⟩ :=
    laterLocated.selectedCase parent caseRoute selection
  obtain ⟨alt, mem, getCode_eq, altSelected⟩ :=
    selectAlt?_selected (state := sourceState) (discriminant := discriminant)
      discriminantRead tagRead selection
  have armRecursive := @armsRecursive alt mem
  rw [getCode_eq] at armRecursive
  obtain ⟨body⟩ :=
    withEntryPremises_iff.mp
      (armRecursive bodyLowering reservedValid rootAvoids rootBelow localsUnreserved
        bodyLocated)
      (fun premise member =>
        keeps premise member located.entry.invariant.state.runtime extension existing
          (held premise member))
      sourceTyped ⟨sourceInvariant, altSelected⟩ (rootExtension.trans extension)
      (rootFrame.trans (existing.preservesReservedBlocks fun block isReserved =>
        rootFrame.validBlock (reservedValid block isReserved)))
      bodyExecution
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
    ⟨CertiLean.EmitC.Simulation.RecursiveBasicBlockSimulation.casesWithSingletonTail
      (clightTail := clightTail) (continuation := executionContinuation)
      body simulation (parent.simulationStatements simulation) parent.statement_ne_skip⟩

section FramedObjectTagIf

variable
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (tagCallee :
      ObjectTagCalleeRuns program base ids projectionIds invariant premises discriminant)
    (route : caseAlternativesUseSwitch alternatives = false)

include slice identifier leanObjectType compatibility objectTagAbsent discriminantLookup objectType
    tagCallee route

/--
**Framed object `cases` emitted as an `if`, with arms that declare join points.** Let the program
contain the Clight1 `lean_obj_tag` header slice, at runtime `IsScalarRuntimeLayer.extend base`. A
`cases` block on the local `discriminant` of object type whose alternatives the emitter lowers to
`if (lean_obj_tag(x) == cidx) ... else ...` (`caseAlternativesUseSwitch alternatives = false`,
that is `[ctor, ctor]` or `[ctor, default]`) has the framed recursive simulation property
`FramedLocatedRecursiveOn invariant` when every arm has it followed by the join points its
lowering declares (`EmittedCodeLowering.clightJoins`), at the same continuations and `reserved`
blocks. Each arm needs it only on the source states of `invariant` in which it is the selected arm
(`AltSelected primitives discriminant alt`).

The simulations are over the source states that satisfy `invariant` (`FramedLocatedRecursiveOn`),
and `tagCallee` assumes that at every entry from such a state the callee `lean_obj_tag` returns the
source case tag of `discriminant` (`ObjectTagCalleeRuns`): `ObjectTagCalleeRuns.of_shape` proves it
when the value of `discriminant` is a constructor value (`ObjectTagDiscriminant`) in every such
state, which `HeapInvariant.discriminantShape` (`Heap/Shape.lean`) proves for
`invariant := HeapInvariant shapes` with a constructor shape for `discriminant`, and
`ObjectTagCalleeRuns.of_headers` for a heap object of any kind under the header tag relation.
Assumes `IsScalarRuntimeLayer.Call` through the callee. It holds at every result relation and at
every list of entry premises that `keeps` survive the setup call (`KeepsPreserveTarget`), followed
by every Clight tail `clightTail` at every lexical root `root` when the arms have it at their join
points and the same root under `afterSourceSeq clightTail executionContinuation`.
-/
theorem framedObjectTagIfJoinsRecursive
    (armsRecursive :
      ∀ alt ∈ alternatives,
        ∀ {surfaceBody : Surface.Statement} {initialState finalState : ToClight.State}
          {clightBody : Clight.Statement}
          (lowering :
            EmittedCodeLowering directContext LP64ClightContext.context alt.getCode
              surfaceBody initialState finalState clightBody),
          LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
            (some fun state => invariant state ∧ AltSelected primitives discriminant alt state)
            program (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext
            lowered functionContinuation
            (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
            targetLocals rootAllocation sourceJoins sourceResult resultRelation alt.getCode
            lowering.clightJoins root (entryPremises := premises))
    (keeps : ∀ premise ∈ premises, KeepsPreserveTarget premise := by
      intro _ member; cases member) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
      clightTail root (entryPremises := premises) := by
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
                          objectType tagCallee armsRecursive keeps
                  | cons third tail =>
                      simp [caseAlternativesUseSwitch] at route
              | default secondCode =>
                  cases tail with
                  | nil =>
                      exact
                        framedObjectTagConstructorDefaultRecursive slice identifier
                          leanObjectType compatibility objectTagAbsent discriminantLookup
                          objectType tagCallee armsRecursive keeps
                  | cons third tail =>
                      simp [caseAlternativesUseSwitch] at route

/--
**Framed object `cases` emitted as an `if`.** Let the program contain the Clight1
`lean_obj_tag` header slice, at runtime `IsScalarRuntimeLayer.extend base`. A `cases` block on
the local `discriminant` of object type whose alternatives the emitter lowers to
`if (lean_obj_tag(x) == cidx) ... else ...` (`caseAlternativesUseSwitch alternatives = false`,
that is `[ctor, ctor]` or `[ctor, default]`) has the framed recursive simulation property
`FramedLocatedRecursiveOn invariant` when every arm emits no nested join point and has it, at
the same continuations and `reserved` blocks.

The simulations are over the source states that satisfy `invariant` (`FramedLocatedRecursiveOn`),
and `tagCallee` assumes that at every entry from such a state the callee `lean_obj_tag` returns the
source case tag of `discriminant` (`ObjectTagCalleeRuns`): `ObjectTagCalleeRuns.of_shape` proves it
when the value of `discriminant` is a constructor value (`ObjectTagDiscriminant`) in every such
state, which `HeapInvariant.discriminantShape` (`Heap/Shape.lean`) proves for
`invariant := HeapInvariant shapes` with a constructor shape for `discriminant`, and
`ObjectTagCalleeRuns.of_headers` for a heap object of any kind under the header tag relation.
Assumes `IsScalarRuntimeLayer.Call` through the callee. It holds at every result relation and at
every list of entry premises that `keeps` survive the setup call (`KeepsPreserveTarget`), followed
by every Clight tail `clightTail` at every lexical root `root` when the arms have it at the empty
tail and the same root under `afterSourceSeq clightTail executionContinuation`. It is
`framedObjectTagIfJoinsRecursive` at arms without join points (`clightJoins_eq_nil`).
-/
theorem framedObjectTagIfRecursive
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
          (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
          functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation sourceJoins sourceResult resultRelation alt.getCode [] root
          (entryPremises := premises))
    (keeps : ∀ premise ∈ premises, KeepsPreserveTarget premise := by
      intro _ member; cases member) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
      clightTail root (entryPremises := premises) :=
  framedObjectTagIfJoinsRecursive slice identifier leanObjectType compatibility objectTagAbsent
    discriminantLookup objectType tagCallee route
    (by
      intro alt member _ _ _ _ lowering
      rw [lowering.clightJoins_eq_nil (armsJoins alt member)]
      exact (armsRecursive alt member).mono_invariant fun _ held => held.1)
    keeps

end FramedObjectTagIf

section FramedObjectTagSwitch

variable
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" =
        some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        (InlineHeaderClight.objectTagIdentifiers ids).objectType)

include slice identifier leanObjectType

/--
**Framed object `cases` emitted as a `switch`, with arms that declare join points.** Let the
program contain the Clight1 `lean_obj_tag` header slice, at runtime
`IsScalarRuntimeLayer.extend base`. A `cases` block on the local `discriminant` of object type
whose alternatives take the general switch route (`caseAlternativesUseSwitch alternatives = true`),
emitted as `switch (lean_obj_tag(x)) { case cidx: ... default: ... }`, has the framed recursive
simulation property `FramedLocatedRecursiveOn invariant` when every alternative has it followed by
the join points its lowering declares (`EmittedCodeLowering.clightJoins`) at every execution
continuation with the call continuation of `executionContinuation`, at the same function
continuation and `reserved` blocks, on the source states of `invariant` in which it is the selected
arm (`AltSelected primitives discriminant alt`: the tag of the discriminant is the arm's
constructor index, `selectAlt?_selected`).

The setup call of `lean_obj_tag` keeps the `reserved` blocks and leaves the tag as an `unsigned int`
value below `2^32` (`exists_framedObjectTagSetup_of_callee`), so the `switch` selects the arm of the
source case tag (`switch_uint32`); the selected alternative runs at the continuation CompCert
installs for a switch arm. `tagCallee` assumes that at every entry from a state of `invariant` the
callee `lean_obj_tag` returns the source case tag of `discriminant` (`ObjectTagCalleeRuns`):
`ObjectTagCalleeRuns.of_shape` proves it when the value of `discriminant` is a constructor value
(`ObjectTagDiscriminant`) in every such state, which `HeapInvariant.discriminantShape`
(`Heap/Shape.lean`) proves for `HeapInvariant shapes` with a constructor shape for `discriminant`,
and `ObjectTagCalleeRuns.of_headers` for a heap object of any kind under the header tag relation.
Assumes `IsScalarRuntimeLayer.Call` through the callee. It holds at every result relation, the same
at every arm, and at every list of entry premises that `keeps` survive the setup call
(`KeepsPreserveTarget`), followed by every Clight tail `clightTail` at every lexical root `root`
when the arms have it at their join points and the same root. Arms that do not assume they are
selected have it by `LocatedRecursiveWith.mono_invariant`.
-/
theorem framedObjectTagSwitchJoinsRecursive
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (tagCallee :
      ObjectTagCalleeRuns program base ids projectionIds invariant premises discriminant)
    (route : caseAlternativesUseSwitch alternatives = true)
    (armsRecursive :
      ∀ alt ∈ alternatives,
        ∀ {surfaceBody : Surface.Statement} {initialState finalState : ToClight.State}
          {clightBody : Clight.Statement}
          (lowering :
            EmittedCodeLowering directContext LP64ClightContext.context alt.getCode
              surfaceBody initialState finalState clightBody)
          (armContinuation :
            ClightSemantics.Continuation
              (clightModel program (IsScalarRuntimeLayer.extend base))),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
            (some fun state => invariant state ∧ AltSelected primitives discriminant alt state)
            program (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext
            lowered functionContinuation armContinuation targetLocals rootAllocation sourceJoins
            sourceResult resultRelation alt.getCode lowering.clightJoins root
            (entryPremises := premises))
    (keeps : ∀ premise ∈ premises, KeepsPreserveTarget premise := by
      intro _ member; cases member) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
      clightTail root (entryPremises := premises) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located
  refine withEntryPremises_iff.mpr fun held => ?_
  intro sourceTyped sourceInvariant rootExtension rootFrame execution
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
    exists_framedObjectTagSetup_of_callee slice identifier leanObjectType located
      objectTagAbsent discriminantLookup objectType discriminantRead
      (tagCallee _ allocation sourceState targetMemory sourceInvariant held
        located.entry.invariant.state.runtime sourceDiscriminant discriminantRead sourceTag tagRead)
      parent.tagEmission
      (reserved := targetMemory.validBlock) (fun _ valid => valid)
      (.sequence
        (.switch switchLowering.tagResult.value switchLowering.clightArms)
        (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation))
  have tagResult_eq : tagResult = switchLowering.tagResult :=
    congrArg Prod.fst (Except.ok.inj (tagLowering.symm.trans switchLowering.tagLowering))
  subst tagResult_eq
  have argument :
      (clightModel program (IsScalarRuntimeLayer.extend base)).switchArgument
          (.int (UInt32.ofNat sourceTag)) switchLowering.tagResult.value.typeOf =
        some (Int.ofNat sourceTag) := by
    have law :=
      (CertiLean.CompCert.V318.Concrete.Laws.CaseOperators.laws program
        (IsScalarRuntimeLayer.extend base)).switch_uint32 (UInt32.ofNat sourceTag)
    rw [UInt32.toNat_ofNat_of_lt' tagFits] at law
    rw [valueType]
    exact law
  have existing : targetMemory.PreservesExistingBlocks branchMemory :=
    ⟨branchFrame.frontierMonotone, branchFrame.agrees⟩
  obtain ⟨bodyLowering, bodyLocated⟩ :=
    laterLocated.selectedCase parent caseRoute selection
  obtain ⟨alt, mem, getCode_eq, altSelected⟩ :=
    selectAlt?_selected (state := sourceState) (discriminant := discriminant)
      discriminantRead tagRead selection
  have armRecursive := @armsRecursive alt mem
  rw [getCode_eq] at armRecursive
  have armRecursive :=
    armRecursive bodyLowering
      (.sequence
        (ClightSemantics.sequenceOfLabeledStatements selected.clightTail)
        (.switch (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)))
      (ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
        executionContinuation)
  obtain ⟨body⟩ :=
    withEntryPremises_iff.mp
      (armRecursive reservedValid rootAvoids rootBelow localsUnreserved bodyLocated)
      (fun premise member =>
        keeps premise member located.entry.invariant.state.runtime extension existing
          (held premise member))
      sourceTyped ⟨sourceInvariant, altSelected⟩ (rootExtension.trans extension)
      (rootFrame.trans (existing.preservesReservedBlocks fun block isReserved =>
        rootFrame.validBlock (reservedValid block isReserved)))
      bodyExecution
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
    ⟨CertiLean.EmitC.Simulation.RecursiveBasicBlockSimulation.casesWithSingletonTail
      (clightTail := clightTail) (continuation := executionContinuation)
      body simulation (parent.simulationStatements simulation) parent.statement_ne_skip⟩


/--
**Framed object `cases` on either route, with arms that declare no join points.** Let the program
contain the Clight1 `lean_obj_tag` header slice, at runtime `IsScalarRuntimeLayer.extend base`. A
`cases` block on the local `discriminant` of object type whose arms emit no join point
(`armsJoins`) has the framed recursive simulation property `FramedLocatedRecursiveOn invariant`,
whatever route `caseAlternativesUseSwitch alternatives` selects, when every arm has it at the empty
tail and the same lexical root, at every execution continuation with the call continuation of
`executionContinuation`, on the source states of `invariant` in which it is the selected arm
(`AltSelected primitives discriminant alt`). It is `framedObjectTagIfJoinsRecursive` at the
continuation `afterSourceSeq clightTail executionContinuation`
(`Continuation.callContinuation_afterSourceSeq`) when the route is the `if`, and
`framedObjectTagSwitchJoinsRecursive` when it is the `switch`, both at empty join points
(`clightJoins_eq_nil`). It holds at every result relation, every Clight tail `clightTail` and
every list of entry premises that `keeps` survive the setup call (`KeepsPreserveTarget`); arms
that do not assume they are selected have it by `LocatedRecursiveWith.mono_invariant`.
-/
theorem framedObjectTagJoinlessRecursive
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (tagCallee :
      ObjectTagCalleeRuns program base ids projectionIds invariant premises discriminant)
    (armsJoins :
      ∀ alt ∈ alternatives,
        Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        ∀ armContinuation :
            ClightSemantics.Continuation
              (clightModel program (IsScalarRuntimeLayer.extend base)),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
            (some fun state => invariant state ∧ AltSelected primitives discriminant alt state)
            program (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext
            lowered functionContinuation armContinuation targetLocals rootAllocation sourceJoins
            sourceResult resultRelation alt.getCode [] root (entryPremises := premises))
    (keeps : ∀ premise ∈ premises, KeepsPreserveTarget premise := by
      intro _ member; cases member) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
      clightTail root (entryPremises := premises) := by
  cases route : caseAlternativesUseSwitch alternatives with
  | false =>
      exact framedObjectTagIfJoinsRecursive slice identifier leanObjectType compatibility
        objectTagAbsent discriminantLookup objectType tagCallee route
        (by
          intro alt member _ _ _ _ lowering
          rw [lowering.clightJoins_eq_nil (armsJoins alt member)]
          exact armsRecursive alt member _
            (ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
              executionContinuation))
        keeps
  | true =>
      exact framedObjectTagSwitchJoinsRecursive slice identifier leanObjectType objectTagAbsent
        discriminantLookup objectType tagCallee route
        (by
          intro alt member _ _ _ _ lowering armContinuation armCall
          rw [lowering.clightJoins_eq_nil (armsJoins alt member)]
          exact armsRecursive alt member armContinuation armCall)
        keeps

end FramedObjectTagSwitch

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
