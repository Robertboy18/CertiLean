/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Cases.Lowering
import CertiLean.Simulation.Region

/-!
# Generated-code regions for selected case bodies

A `cases` basic block lowers to either a C switch or an optimized
two-arm `if`. This module locates the exact source-selected body inside that
parent Clight statement and retains the checked lowering inventories through
the unselected remainder.

The result is compiler-structural evidence only. Runtime dispatch establishes
which body was selected; this module establishes where that body's exact
generated code occurs in the enclosing function.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

namespace StatementSubregion

/-- Transport only the outer statement of a lookup subregion along equality. -/
theorem of_outer_eq
    {model : ClightSemantics.Model}
    {outer actual inner : Clight.Statement}
    {outerContinuation innerContinuation :
      ClightSemantics.Continuation model}
    (shape : outer = actual)
    (region :
      StatementSubregion model actual inner outerContinuation
        innerContinuation) :
    StatementSubregion model outer inner outerContinuation
      innerContinuation := by
  cases shape
  exact region

end StatementSubregion

/--
The exact selected emitted body, its lookup continuation inside the parent
case statement, and the generated inventories retained by the rest of the
parent lowering.
-/
structure LocatedSelectedCaseBody
    (model : ClightSemantics.Model)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialState finalState dispatchState : ToClight.State)
    (selectedCode : Code .impure)
    (parentStatement : Clight.Statement)
    (parentContinuation : ClightSemantics.Continuation model) : Type where
  selected :
    SelectedBodyLowering directContext clightContext initialState
      selectedCode
  postDispatchExtension :
    LoweringStateExtension clightContext dispatchState
      selected.bodyInitialState
  finalInventoryExtension :
    LoweringStateInventoryExtension selected.bodyFinalState finalState
  bodyContinuation : ClightSemantics.Continuation model
  subregion :
    StatementSubregion model parentStatement selected.clightBody
      parentContinuation bodyContinuation
  bodyLabelsNodup :
    selected.clightBody.declaredLabels.Nodup

/--
Location evidence indexed by the canonical selected body and continuation of
one case route.
-/
structure LocatedSelectedCaseRoute
    (model : ClightSemantics.Model)
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {typeName : Lean.Name}
    {resultType : Lean.Expr}
    {discriminant : Lean.FVarId}
    {alternatives : List (Alt .impure)}
    {runtimeTag : Nat}
    {selectedCode : Code .impure}
    {parent :
      CasesLowering directContext clightContext initialState
        (.mk typeName resultType discriminant ⟨alternatives⟩)}
    (route :
      SelectedCaseLowering directContext clightContext
        initialState typeName resultType discriminant alternatives
        runtimeTag selectedCode parent)
    (parentContinuation : ClightSemantics.Continuation model) : Type where
  subregion :
    StatementSubregion model parent.clightStatement
      route.bodyData.selected.clightBody parentContinuation
      (route.bodyContinuation parentContinuation)
  bodyLabelsNodup :
    route.bodyData.selected.clightBody.declaredLabels.Nodup

namespace LocatedSelectedCaseRoute

/-- Expose a route-indexed location through the general located-body API. -/
def toLocated
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {typeName : Lean.Name}
    {resultType : Lean.Expr}
    {discriminant : Lean.FVarId}
    {alternatives : List (Alt .impure)}
    {runtimeTag : Nat}
    {selectedCode : Code .impure}
    {parent :
      CasesLowering directContext clightContext initialState
        (.mk typeName resultType discriminant ⟨alternatives⟩)}
    {route :
      SelectedCaseLowering directContext clightContext
        initialState typeName resultType discriminant alternatives
        runtimeTag selectedCode parent}
    {parentContinuation : ClightSemantics.Continuation model}
    (located : LocatedSelectedCaseRoute model route parentContinuation) :
    LocatedSelectedCaseBody model directContext clightContext initialState
      parent.finalState route.dispatchState selectedCode
      parent.clightStatement parentContinuation where
  selected := route.bodyData.selected
  postDispatchExtension := route.bodyData.postDispatchExtension
  finalInventoryExtension := route.bodyData.finalInventoryExtension
  bodyContinuation := route.bodyContinuation parentContinuation
  subregion := located.subregion
  bodyLabelsNodup := located.bodyLabelsNodup

end LocatedSelectedCaseRoute

namespace SelectedCaseLowering

/--
Locate the exact selected body for every case-emission route.

The switch route installs CompCert's continuation for the remaining selected
arm suffix. Both optimized routes retain the parent continuation because the
selected body is an ordinary branch of the emitted `if`.
-/
theorem locate
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {typeName : Lean.Name}
    {resultType : Lean.Expr}
    {discriminant : Lean.FVarId}
    {alternatives : List (Alt .impure)}
    {runtimeTag : Nat}
    {selectedCode : Code .impure}
    {parent :
      CasesLowering directContext clightContext initialState
        (.mk typeName resultType discriminant ⟨alternatives⟩)}
    (selectedRoute :
      SelectedCaseLowering directContext clightContext
        initialState typeName resultType discriminant alternatives
        runtimeTag selectedCode parent)
    (parentContinuation : ClightSemantics.Continuation model)
    (parentLabelsNodup :
      parent.clightStatement.declaredLabels.Nodup) :
    Nonempty
      (LocatedSelectedCaseRoute model selectedRoute
        parentContinuation) := by
  cases selectedRoute with
  | switch route surfaceArms armsEmission surfaceShape lowering selected =>
      let body :=
        selected.afterDiscriminant lowering.tagLowering
      have sequenceLabelsNodup :
          ((Clight.Statement.makeSeq
                lowering.tagResult.setup).declaredLabels ++
            lowering.clightArms.declaredLabels).Nodup := by
        rw [lowering.statementShape] at parentLabelsNodup
        simpa only [Clight.Statement.declaredLabels] using
          parentLabelsNodup
      have switchLabelsNodup :
          lowering.clightArms.declaredLabels.Nodup :=
        (List.nodup_append.mp sequenceLabelsNodup).2.1
      have setupSwitchDisjoint :
          LabelInventoriesDisjoint
            (Clight.Statement.makeSeq
              lowering.tagResult.setup).declaredLabels
            (Clight.Statement.switch lowering.tagResult.value
              lowering.clightArms).declaredLabels := by
        simpa only [Clight.Statement.declaredLabels] using
          LabelInventoriesDisjoint.of_nodup_append
            sequenceLabelsNodup
      have selectedSuffixLabelsNodup :
          (Clight.LabeledStatements.cons selected.label
              selected.selected.clightBody
              selected.clightTail).declaredLabels.Nodup :=
        declaredLabels_nodup_of_selectSwitch switchLabelsNodup
          selected.targetSelection
      have selectedBodyLabelsNodup :
          selected.selected.clightBody.declaredLabels.Nodup := by
        have split :
            (selected.selected.clightBody.declaredLabels ++
              selected.clightTail.declaredLabels).Nodup := by
          simpa only [Clight.LabeledStatements.declaredLabels] using
            selectedSuffixLabelsNodup
        exact (List.nodup_append.mp split).1
      have parentToSwitch :
          StatementSubregion model parent.clightStatement
            (Clight.Statement.switch lowering.tagResult.value
              lowering.clightArms)
            parentContinuation parentContinuation := by
        exact
          StatementSubregion.of_outer_eq lowering.statementShape
            (StatementSubregion.sequenceSecond
              (Clight.Statement.makeSeq lowering.tagResult.setup)
              (Clight.Statement.switch lowering.tagResult.value
                lowering.clightArms)
              parentContinuation setupSwitchDisjoint)
      have switchToBody :
          StatementSubregion model
            (Clight.Statement.switch lowering.tagResult.value
              lowering.clightArms)
            selected.selected.clightBody parentContinuation
            (.sequence
              (ClightSemantics.sequenceOfLabeledStatements
                selected.clightTail)
              (.switch parentContinuation)) :=
        StatementSubregion.switchSelectedBody
          lowering.tagResult.value lowering.clightArms
          (Int.ofNat runtimeTag) selected.label
          selected.selected.clightBody selected.clightTail
          parentContinuation switchLabelsNodup
          selected.targetSelection
      refine
        ⟨{
          subregion := ?_
          bodyLabelsNodup := ?_
        }⟩
      · simpa [body, SelectedSwitchBodyLowering.afterDiscriminant,
          SelectedBodyLowering.afterExtension,
          SelectedCaseLowering.bodyData,
          SelectedCaseLowering.bodyContinuation] using
          parentToSwitch.trans switchToBody
      · simpa [body, SelectedSwitchBodyLowering.afterDiscriminant,
          SelectedBodyLowering.afterExtension,
          SelectedCaseLowering.bodyData] using
          selectedBodyLabelsNodup
  | optimized selected =>
      rcases selected with
        ⟨pivotTag, thenCode, elseCode, thenBody, elseBody, literal,
          _sourceSelection, _caseEmission, thenEmission, elseEmission,
          _literalEmission, _surfaceShape, selectedCodeShape,
          optimizedLowering⟩
      rcases optimizedLowering with
        ⟨conditionResult, conditionState, thenStatement, thenState,
          elseStatement, conditionLowering, thenLowering, elseLowering,
          clightShape⟩
      have sequenceLabelsNodup :
          ((Clight.Statement.makeSeq
                conditionResult.setup).declaredLabels ++
            (thenStatement.declaredLabels ++
              elseStatement.declaredLabels)).Nodup := by
        rw [clightShape] at parentLabelsNodup
        simpa only [Clight.Statement.declaredLabels] using
          parentLabelsNodup
      have branchLabelsNodup :
          (thenStatement.declaredLabels ++
            elseStatement.declaredLabels).Nodup :=
        (List.nodup_append.mp sequenceLabelsNodup).2.1
      have setupIfDisjoint :
          LabelInventoriesDisjoint
            (Clight.Statement.makeSeq
              conditionResult.setup).declaredLabels
            (Clight.Statement.ifThenElse conditionResult.value
              thenStatement elseStatement).declaredLabels := by
        simpa only [Clight.Statement.declaredLabels] using
          LabelInventoriesDisjoint.of_nodup_append
            sequenceLabelsNodup
      have parentToIf :
          StatementSubregion model parent.clightStatement
            (Clight.Statement.ifThenElse conditionResult.value
              thenStatement elseStatement)
            parentContinuation parentContinuation := by
        exact
          StatementSubregion.of_outer_eq clightShape
            (StatementSubregion.sequenceSecond
              (Clight.Statement.makeSeq conditionResult.setup)
              (Clight.Statement.ifThenElse conditionResult.value
                thenStatement elseStatement)
              parentContinuation setupIfDisjoint)
      by_cases selectedThen : pivotTag = runtimeTag
      · have codeShape : selectedCode = thenCode := by
          simpa [selectedThen] using selectedCodeShape
        subst selectedCode
        let body :
            SelectedBodyLowering directContext clightContext initialState
              thenCode := {
          surfaceBody := .codeBlock thenBody
          bodyInitialState := conditionState
          bodyFinalState := thenState
          clightBody := thenStatement
          stateExtension :=
            LoweringStateExtension.ofLowerExpr conditionLowering
          emission := thenEmission
          lowering := thenLowering
        }
        refine
          ⟨{
            subregion := ?_
            bodyLabelsNodup := ?_
          }⟩
        · simpa [body, SelectedCaseLowering.bodyData,
            SelectedCaseLowering.bodyContinuation,
            selectedThen] using
            parentToIf.trans
              (StatementSubregion.ifThenBranch
                conditionResult.value thenStatement elseStatement
                parentContinuation)
        · simpa [body, SelectedCaseLowering.bodyData,
            selectedThen] using
            (List.nodup_append.mp branchLabelsNodup).1
      · have codeShape : selectedCode = elseCode := by
          simpa [selectedThen] using selectedCodeShape
        subst selectedCode
        let body :
            SelectedBodyLowering directContext clightContext initialState
              elseCode := {
          surfaceBody := .codeBlock elseBody
          bodyInitialState := thenState
          bodyFinalState := parent.finalState
          clightBody := elseStatement
          stateExtension :=
            (LoweringStateExtension.ofLowerExpr conditionLowering).trans
              (LoweringStateExtension.ofLowerStatement thenLowering)
          emission := elseEmission
          lowering := elseLowering
        }
        refine
          ⟨{
            subregion := ?_
            bodyLabelsNodup := ?_
          }⟩
        · have branchesDisjoint :
              LabelInventoriesDisjoint
                thenStatement.declaredLabels
                elseStatement.declaredLabels :=
              LabelInventoriesDisjoint.of_nodup_append
                branchLabelsNodup
          simpa [body, SelectedCaseLowering.bodyData,
            SelectedCaseLowering.bodyContinuation,
            selectedThen] using
            parentToIf.trans
              (StatementSubregion.ifElseBranch
                conditionResult.value thenStatement elseStatement
                parentContinuation branchesDisjoint)
        · simpa [body, SelectedCaseLowering.bodyData,
            selectedThen] using
            (List.nodup_append.mp branchLabelsNodup).2.1

end SelectedCaseLowering

/--
The selected body's complete declaration/basic/join decomposition together
with its exact occurrence in the enclosing generated function.
-/
structure SelectedCaseRegionDecomposition
    (model : ClightSemantics.Model)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (function : Clight.Function)
    (functionStringTable : ToClight.StringTable)
    (initialState finalState dispatchState : ToClight.State)
    (functionContinuation parentContinuation :
      ClightSemantics.Continuation model)
    (selectedCode : Code .impure)
    (parentStatement : Clight.Statement)
    (located :
      LocatedSelectedCaseBody model directContext clightContext
        initialState finalState dispatchState selectedCode parentStatement
        parentContinuation)
    (lowering :
    EmittedCodeLowering directContext clightContext selectedCode
      located.selected.surfaceBody located.selected.bodyInitialState
      located.selected.bodyFinalState located.selected.clightBody
    ) : Type where
  region :
    CodeRegion model directContext clightContext function
      functionStringTable lowering.basicInitialState functionContinuation
      located.bodyContinuation selectedCode lowering.clightJoins

namespace CodeRegion

/--
The checked basic-block lowering of a `cases` region is exactly the
singleton parent statement recovered by case-lowering inversion.
-/
theorem casesLoweringAlignment
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {initialState : ToClight.State}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {caseInfo : Cases .impure}
    {clightTail : List Clight.Statement}
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable initialState functionContinuation
        regionContinuation (.cases caseInfo) clightTail)
    (parent :
      CasesLowering directContext clightContext initialState
        caseInfo) :
    region.lowering.clightStatements = [parent.clightStatement] ∧
      region.lowering.finalState = parent.finalState := by
  have emittedSingleton :
      Direct.emitBasicBlock directContext (.cases caseInfo) =
        .ok [parent.surfaceStatement] := by
    simp only [Direct.emitBasicBlock, parent.caseEmission, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
  have surfaceStatements_eq :
      region.lowering.surfaceStatements =
        [parent.surfaceStatement] :=
    Except.ok.inj
      (region.lowering.emission.symm.trans emittedSingleton)
  have regionLowering := region.lowering.lowering
  rw [surfaceStatements_eq] at regionLowering
  have parentLowering :=
    SemanticBridge.lowerStatements_singleton parent.statementLowering
  have output_eq :
      (region.lowering.clightStatements,
          region.lowering.finalState) =
        ([parent.clightStatement], parent.finalState) :=
    Except.ok.inj (regionLowering.symm.trans parentLowering)
  exact
    ⟨congrArg Prod.fst output_eq,
      congrArg Prod.snd output_eq⟩

/-- The exact parent case statement inherits duplicate-free generated labels. -/
theorem casesStatementLabelsNodup
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {initialState : ToClight.State}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {caseInfo : Cases .impure}
    {clightTail : List Clight.Statement}
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable initialState functionContinuation
        regionContinuation (.cases caseInfo) clightTail)
    (parent :
      CasesLowering directContext clightContext initialState
        caseInfo) :
    parent.clightStatement.declaredLabels.Nodup := by
  rcases region.casesLoweringAlignment parent with
    ⟨clightStatements_eq, _finalState_eq⟩
  have splitLabelsNodup :
      (Clight.StatementList.declaredLabels
          region.lowering.clightStatements ++
        Clight.StatementList.declaredLabels
          region.joinLowering.clightStatements).Nodup := by
    simpa only [Clight.StatementList.declaredLabels_append] using
      region.codeLabelsNodup
  have basicLabelsNodup :
      (Clight.StatementList.declaredLabels
        region.lowering.clightStatements).Nodup :=
    (List.nodup_append.mp splitLabelsNodup).1
  rw [clightStatements_eq] at basicLabelsNodup
  simpa only [Clight.StatementList.declaredLabels,
    List.append_nil] using basicLabelsNodup

/--
Restrict a `cases` region to a chosen complete lowering of its
source-selected body.

Taking the lowering as an argument lets semantic entry construction and
generated-function placement share one certificate.
-/
theorem selectedCaseBodyWithLowering
    {model : ClightSemantics.Model}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {initialState : ToClight.State}
    {functionContinuation regionContinuation :
      ClightSemantics.Continuation model}
    {typeName : Lean.Name}
    {resultType : Lean.Expr}
    {discriminant : Lean.FVarId}
    {alternatives : List (Alt .impure)}
    {selectedCode : Code .impure}
    {dispatchState : ToClight.State}
    {clightTail : List Clight.Statement}
    (region :
      CodeRegion model directContext clightContext function
        functionStringTable initialState functionContinuation
        regionContinuation
        (.cases
          (.mk typeName resultType discriminant ⟨alternatives⟩))
        clightTail)
    (parent :
      CasesLowering directContext clightContext initialState
        (.mk typeName resultType discriminant ⟨alternatives⟩))
    (located :
      LocatedSelectedCaseBody model directContext clightContext
        initialState parent.finalState dispatchState selectedCode
        parent.clightStatement
        (ClightSemantics.Continuation.afterSourceSeq
          clightTail regionContinuation))
    (lowering :
      EmittedCodeLowering directContext clightContext selectedCode
        located.selected.surfaceBody
        located.selected.bodyInitialState
        located.selected.bodyFinalState
        located.selected.clightBody) :
    Nonempty
      (SelectedCaseRegionDecomposition model directContext
        clightContext function functionStringTable initialState
        parent.finalState dispatchState functionContinuation
        (ClightSemantics.Continuation.afterSourceSeq
          clightTail regionContinuation)
        selectedCode parent.clightStatement located lowering) := by
  rcases region.casesLoweringAlignment parent with
    ⟨clightStatements_eq, finalState_eq⟩
  have parentSourceOccurrence :
      StatementRegion model function functionContinuation
        regionContinuation
        (Clight.Statement.sourceSeq
          ([parent.clightStatement] ++ clightTail)) := by
    simpa only [clightStatements_eq] using region.occurrence
  have parentOccurrence :
      StatementRegion model function functionContinuation
        (ClightSemantics.Continuation.afterSourceSeq
          clightTail regionContinuation)
        parent.clightStatement := by
    exact
      parentSourceOccurrence.nest
        (StatementSubregion.sourceSeqStatement
          [] clightTail parent.clightStatement regionContinuation
          (by
            intro label labelInEmpty
            simp only [Clight.StatementList.declaredLabels,
              List.not_mem_nil] at labelInEmpty))
  have bodyOccurrence :
      StatementRegion model function functionContinuation
        located.bodyContinuation located.selected.clightBody :=
    parentOccurrence.nest located.subregion
  have bodyCodeOccurrence :
      StatementRegion model function functionContinuation
        located.bodyContinuation
        (Clight.Statement.sourceSeq
          (lowering.clightBasic ++ lowering.clightJoins)) := by
    rw [lowering.clightBodyShape] at bodyOccurrence
    exact bodyOccurrence
  have bodyCodeLabelsNodup :
      (Clight.StatementList.declaredLabels
        (lowering.clightBasic ++ lowering.clightJoins)).Nodup := by
    have labels := located.bodyLabelsNodup
    rw [lowering.clightBodyShape,
      Clight.Statement.declaredLabels_sourceSeq] at labels
    exact labels
  have bodySplitLabelsNodup :
      (Clight.StatementList.declaredLabels lowering.clightBasic ++
        Clight.StatementList.declaredLabels
          lowering.clightJoins).Nodup := by
    rw [← Clight.StatementList.declaredLabels_append]
    exact bodyCodeLabelsNodup
  have bodyBasicJoinDisjoint :
      LabelInventoriesDisjoint
        (Clight.StatementList.declaredLabels lowering.clightBasic)
        (Clight.StatementList.declaredLabels lowering.clightJoins) :=
    LabelInventoriesDisjoint.of_nodup_append bodySplitLabelsNodup
  let childRegion :
      CodeRegion model directContext clightContext function
        functionStringTable lowering.basicInitialState functionContinuation
        located.bodyContinuation selectedCode lowering.clightJoins := {
    lowering := {
      surfaceStatements := lowering.surfaceBasic
      clightStatements := lowering.clightBasic
      finalState := lowering.basicFinalState
      emission := lowering.basicEmission
      lowering := lowering.basicLowering
    }
    occurrence := bodyCodeOccurrence
    functionLabelsNodup := region.functionLabelsNodup
    joinInitialState := lowering.basicFinalState
    basicFinalVariableMember := fun _ member => member
    basicFinalStringEntryMember := fun _ member => member
    joinLowering := JoinTailLoweringCertificate.ofEmittedCode lowering
    joinOccurrence :=
      bodyCodeOccurrence.sourceSeqSuffix bodyBasicJoinDisjoint
    codeLabelsNodup := bodyCodeLabelsNodup
    joinLabelsNodup :=
      (List.nodup_append.mp bodySplitLabelsNodup).2.1
    joinFinalVariableMember := by
      intro item member
      apply region.joinFinalVariableMember item
      apply
        ToClight.lowerStatements_preservesVariable clightContext
          region.joinLowering.surfaceStatements region.joinInitialState
          region.joinLowering.clightStatements
          region.joinLowering.finalState item
          region.joinLowering.lowering
      apply region.basicFinalVariableMember item
      have selectedFinalMember :
          item ∈ located.selected.bodyFinalState.variables := by
        rw [lowering.finalStateShape]
        exact member
      have parentFinalMember :
          item ∈ parent.finalState.variables :=
        located.finalInventoryExtension.preservesVariable
          selectedFinalMember
      rw [finalState_eq]
      exact parentFinalMember
    joinFinalStringEntryMember := by
      intro entry member
      apply region.joinFinalStringEntryMember entry
      apply
        (ToClight.lowerStatements_preservesRelation (relation := ToClight.StringRegistryExtension)
          clightContext region.joinLowering.surfaceStatements
          region.joinInitialState region.joinLowering.clightStatements
          region.joinLowering.finalState
          region.joinLowering.lowering).entries entry
      apply region.basicFinalStringEntryMember entry
      have selectedFinalMember :
          entry ∈
            located.selected.bodyFinalState.stringTable.entries := by
        rw [lowering.finalStateShape]
        exact member
      have parentFinalMember :
          entry ∈ parent.finalState.stringTable.entries :=
        located.finalInventoryExtension.preservesStringEntry
          selectedFinalMember
      rw [finalState_eq]
      exact parentFinalMember
  }
  exact
    ⟨{
      region := childRegion
    }⟩

end CodeRegion

end CertiLean.EmitC.Simulation
