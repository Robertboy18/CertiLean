/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Block.NonSkip
import LeanCodegen.Simulation.Relation

/-!
# Lowering of case bodies

The emitter compiles a `cases` node either to a general C `switch`, whose selected arm
may follow already-lowered arms, or to an optimized `if`, whose second branch follows
the lowering of the first. This module recovers the exact selected emitted body together
with a `LoweringStateExtension` from the case-lowering entry to that body. The
certificate is built before recursive execution, so it does not depend on a child
simulation.

`SelectedSwitchPrefix` keeps the prefix extension through switch selection, and
`SelectedBodyLowering` decomposes a selected body.
`CasesLowering` inverts the checked lowering of one `cases` block,
`SwitchLowering` and `OptimizedCaseLowering` handle the two routes,
and `SelectedCaseLowering` is the exhaustive route with its `BodyData`,
`dispatchState` and `bodyContinuation`.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.SemanticBridge

namespace SelectedSwitchPrefix

/--
Case-label selection retains the lowering state at the selected suffix and
the exact checked prefix extension leading to it.
-/
theorem selectCase_someWithExtension
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceArms selectedSurfaceArms :
      List (Option Nat × List Surface.Statement)}
    {clightArms : Clight.LabeledStatements}
    (lowering :
      SwitchArmsLowering context initialState surfaceArms
        clightArms finalState)
    {tag : Nat}
    (selection :
      selectSurfaceSwitchCase tag surfaceArms =
        some selectedSurfaceArms) :
    ∃ selectedInitialState selectedClightArms,
      ClightSemantics.selectSwitchCase (Int.ofNat tag) clightArms =
          some selectedClightArms ∧
        SwitchArmsLowering context selectedInitialState
          selectedSurfaceArms selectedClightArms finalState ∧
        LoweringStateExtension context initialState
          selectedInitialState := by
  induction lowering with
  | nil =>
      simp [selectSurfaceSwitchCase] at selection
  | @cons initialState middleState finalState label body
      surfaceArms bodyStatements clightTail bodyLowering tailLowering
      induction =>
      cases label with
      | none =>
          have tailSelection :
              selectSurfaceSwitchCase tag surfaceArms =
                some selectedSurfaceArms := by
            simpa [selectSurfaceSwitchCase] using selection
          obtain
              ⟨selectedInitialState, selectedClightArms,
                clightSelection, selectedLowering, extension⟩ :=
            induction tailSelection
          exact
            ⟨selectedInitialState, selectedClightArms,
              by
                simpa [ClightSemantics.selectSwitchCase] using
                  clightSelection,
              selectedLowering,
              (LoweringStateExtension.ofLowerStatements bodyLowering).trans
                extension⟩
      | some candidate =>
          by_cases tagEqual : candidate = tag
          · have selectedArms :
                selectedSurfaceArms =
                  (some candidate, body) :: surfaceArms := by
              have equality :
                  some ((some candidate, body) :: surfaceArms) =
                    some selectedSurfaceArms := by
                simpa [selectSurfaceSwitchCase, tagEqual] using selection
              exact (Option.some.inj equality).symm
            subst selectedSurfaceArms
            subst tag
            exact
              ⟨initialState,
                .cons (some (Int.ofNat candidate))
                  (Clight.Statement.sourceSeq bodyStatements)
                  clightTail,
                by simp [ClightSemantics.selectSwitchCase],
                .cons bodyLowering tailLowering,
                LoweringStateExtension.refl context initialState⟩
          · have tailSelection :
                selectSurfaceSwitchCase tag surfaceArms =
                  some selectedSurfaceArms := by
              simpa [selectSurfaceSwitchCase, tagEqual] using selection
            obtain
                ⟨selectedInitialState, selectedClightArms,
                  clightSelection, selectedLowering, extension⟩ :=
              induction tailSelection
            exact
              ⟨selectedInitialState, selectedClightArms,
                by
                  simpa [ClightSemantics.selectSwitchCase,
                    Int.ofNat_inj, tagEqual] using clightSelection,
                selectedLowering,
                (LoweringStateExtension.ofLowerStatements bodyLowering).trans
                  extension⟩

/--
Default-label selection retains the exact checked prefix extension leading to
the selected suffix.
-/
theorem selectDefaultWithExtension
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceArms :
      List (Option Nat × List Surface.Statement)}
    {clightArms : Clight.LabeledStatements}
    (lowering :
      SwitchArmsLowering context initialState surfaceArms
        clightArms finalState) :
    ∃ selectedInitialState,
      SwitchArmsLowering context selectedInitialState
        (selectSurfaceSwitchDefault surfaceArms)
        (ClightSemantics.selectSwitchDefault clightArms)
        finalState ∧
      LoweringStateExtension context initialState
        selectedInitialState := by
  induction lowering with
  | @nil state =>
      exact
        ⟨state, .nil state,
          LoweringStateExtension.refl context state⟩
  | @cons initialState middleState finalState label body
      surfaceArms bodyStatements clightTail bodyLowering tailLowering
      induction =>
      cases label with
      | none =>
          exact
            ⟨initialState,
              by
                simpa [selectSurfaceSwitchDefault,
                  ClightSemantics.selectSwitchDefault,
                  Option.map] using
                  (SwitchArmsLowering.cons bodyLowering tailLowering),
              LoweringStateExtension.refl context initialState⟩
      | some candidate =>
          obtain ⟨selectedInitialState, selectedLowering, extension⟩ :=
            induction
          exact
            ⟨selectedInitialState,
              by
                simpa [selectSurfaceSwitchDefault,
                  ClightSemantics.selectSwitchDefault] using
                  selectedLowering,
              (LoweringStateExtension.ofLowerStatements bodyLowering).trans
                extension⟩

/--
Switch selection retains the selected suffix and the exact checked
prefix extension leading to it.
-/
theorem selectSwitchWithExtension
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceArms :
      List (Option Nat × List Surface.Statement)}
    {clightArms : Clight.LabeledStatements}
    (lowering :
      SwitchArmsLowering context initialState surfaceArms
        clightArms finalState)
    (tag : Nat) :
    ∃ selectedInitialState,
      SwitchArmsLowering context selectedInitialState
        (selectSurfaceSwitch tag surfaceArms)
        (ClightSemantics.selectSwitch (Int.ofNat tag) clightArms)
        finalState ∧
      LoweringStateExtension context initialState
        selectedInitialState := by
  cases caseSelection :
      selectSurfaceSwitchCase tag surfaceArms with
  | some selectedSurfaceArms =>
      obtain
          ⟨selectedInitialState, selectedClightArms,
            clightSelection, selectedLowering, extension⟩ :=
        selectCase_someWithExtension lowering caseSelection
      have surfaceSelection :
          selectSurfaceSwitch tag surfaceArms =
            selectedSurfaceArms := by
        simp [selectSurfaceSwitch, caseSelection]
      have targetSelection :
          ClightSemantics.selectSwitch (Int.ofNat tag) clightArms =
            selectedClightArms := by
        unfold ClightSemantics.selectSwitch
        rw [clightSelection]
      exact
        ⟨selectedInitialState,
          by
            rw [surfaceSelection, targetSelection]
            exact selectedLowering,
          extension⟩
  | none =>
      have targetCaseSelection :=
        lowering.selectCase_none caseSelection
      obtain ⟨selectedInitialState, selectedLowering, extension⟩ :=
        selectDefaultWithExtension lowering
      have surfaceSelection :
          selectSurfaceSwitch tag surfaceArms =
            selectSurfaceSwitchDefault surfaceArms := by
        simp [selectSurfaceSwitch, caseSelection]
      have targetSelection :
          ClightSemantics.selectSwitch (Int.ofNat tag) clightArms =
            ClightSemantics.selectSwitchDefault clightArms := by
        unfold ClightSemantics.selectSwitch
        rw [targetCaseSelection]
      exact
        ⟨selectedInitialState,
          by
            rw [surfaceSelection, targetSelection]
            exact selectedLowering,
          extension⟩

end SelectedSwitchPrefix

namespace LoweringStateInventoryExtension

/--
Checked lowering of a complete switch-arm suffix retains every generated
variable and registered string already present at the suffix entry.
-/
theorem ofSwitchArmsLowering
    {context : ToClight.Context}
    {initialState finalState : ToClight.State}
    {surfaceArms :
      List (Option Nat × List Surface.Statement)}
    {clightArms : Clight.LabeledStatements}
    (lowering :
      SwitchArmsLowering context initialState surfaceArms
        clightArms finalState) :
    LoweringStateInventoryExtension initialState finalState := by
  induction lowering with
  | nil =>
      exact LoweringStateInventoryExtension.refl _
  | cons bodyLowering tailLowering induction =>
      exact
        (LoweringStateInventoryExtension.ofLowerStatements
          bodyLowering).trans induction

end LoweringStateInventoryExtension

/--
An exact emitted body selected after a checked lowering prefix.
-/
structure SelectedBodyLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialState : ToClight.State)
    (code : Code .impure) : Type where
  surfaceBody : Surface.Statement
  bodyInitialState : ToClight.State
  bodyFinalState : ToClight.State
  clightBody : Clight.Statement
  stateExtension :
    LoweringStateExtension clightContext initialState bodyInitialState
  emission :
    Direct.emitCode directContext code = .ok surfaceBody
  lowering :
    (ToClight.lowerStatement clightContext surfaceBody).run
        bodyInitialState =
      .ok (clightBody, bodyFinalState)

namespace SelectedBodyLowering

/-- Compose an earlier checked prefix with a selected emitted body. -/
def afterExtension
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState middleState : ToClight.State}
    {code : Code .impure}
    (extension :
      LoweringStateExtension clightContext initialState middleState)
    (selected :
      SelectedBodyLowering directContext clightContext middleState code) :
    SelectedBodyLowering directContext clightContext initialState code where
  surfaceBody := selected.surfaceBody
  bodyInitialState := selected.bodyInitialState
  bodyFinalState := selected.bodyFinalState
  clightBody := selected.clightBody
  stateExtension := extension.trans selected.stateExtension
  emission := selected.emission
  lowering := selected.lowering

/--
Invert the selected generated body into its exact declaration, basic-block,
and nested-join lowering fragments.
-/
theorem decompose
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {code : Code .impure}
    (selected :
      SelectedBodyLowering directContext clightContext initialState code) :
    Nonempty
      (EmittedCodeLowering directContext clightContext code
        selected.surfaceBody selected.bodyInitialState
        selected.bodyFinalState selected.clightBody) :=
  EmittedCodeLowering.ofStatement selected.emission selected.lowering

end SelectedBodyLowering

/--
Selected body and remaining Clight suffix for a switch.
-/
structure SelectedSwitchBodyLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (tag : Nat)
    (alternatives : List (Alt .impure))
    (code : Code .impure)
    (surfaceArms :
      List (Option Nat × List Surface.Statement))
    (initialState finalState : ToClight.State)
    (clightArms : Clight.LabeledStatements) : Type where
  selected :
    SelectedBodyLowering directContext clightContext initialState code
  label : Option Int
  clightTail : Clight.LabeledStatements
  sourceSelection :
    selectAlt? tag alternatives = some code
  targetSelection :
    ClightSemantics.selectSwitch (Int.ofNat tag) clightArms =
      .cons label selected.clightBody clightTail
  finalInventoryExtension :
    LoweringStateInventoryExtension selected.bodyFinalState finalState

namespace SelectedSwitchBodyLowering

/--
Recover the exact selected body, target arm suffix, and checked prefix from
successful switch emission and lowering.
-/
theorem ofEmission
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {tag : Nat}
    {alternatives : List (Alt .impure)}
    {code : Code .impure}
    {surfaceArms :
      List (Option Nat × List Surface.Statement)}
    {initialState finalState : ToClight.State}
    {clightArms : Clight.LabeledStatements}
    (emission :
      Direct.emitSwitchArms directContext
          (Direct.switchReplacesFinal alternatives)
          alternatives =
        .ok surfaceArms)
    (lowering :
      (ToClight.lowerArms clightContext surfaceArms).run
          initialState =
        .ok (clightArms, finalState))
    (selection :
      selectAlt? tag alternatives = some code) :
    Nonempty
      (SelectedSwitchBodyLowering directContext clightContext tag
        alternatives code surfaceArms initialState finalState
        clightArms) := by
  obtain
      ⟨surfaceBody, label, surfaceTail,
        bodyEmission, surfaceSelection⟩ :=
    emitSwitchArms_selectAlt?_some emission selection
  have allLowering :=
    SwitchArmsLowering.of_lowerArms lowering
  obtain ⟨selectedInitialState, selectedLowering, extension⟩ :=
    SelectedSwitchPrefix.selectSwitchWithExtension allLowering tag
  rw [surfaceSelection] at selectedLowering
  obtain
      ⟨bodyFinalState, bodyStatements, clightTail,
        bodyListLowering, tailLowering, targetSelection⟩ :=
    selectedLowering.cons_head
  obtain ⟨clightBody, bodyLowering, bodyStatementsShape⟩ :=
    ToClight.lowerStatements_singleton_success bodyListLowering
  rw [bodyStatementsShape, Clight.Statement.sourceSeq_singleton] at targetSelection
  exact
    ⟨{
      selected := {
        surfaceBody := surfaceBody
        bodyInitialState := selectedInitialState
        bodyFinalState := bodyFinalState
        clightBody := clightBody
        stateExtension := extension
        emission := bodyEmission
        lowering := bodyLowering
      }
      label := label.map Int.ofNat
      clightTail := clightTail
      sourceSelection := selection
      targetSelection := targetSelection
      finalInventoryExtension :=
        LoweringStateInventoryExtension.ofSwitchArmsLowering tailLowering
    }⟩

/-- Include the checked discriminant lowering before switch-arm selection. -/
def afterDiscriminant
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {tag : Nat}
    {alternatives : List (Alt .impure)}
    {code : Code .impure}
    {surfaceArms :
      List (Option Nat × List Surface.Statement)}
    {caseInitialState discriminantState finalState : ToClight.State}
    {clightArms : Clight.LabeledStatements}
    {tagExpression : Surface.Expr}
    {discriminantResult : ToClight.LoweredExpr}
    (discriminantLowering :
      (ToClight.lowerExpr clightContext tagExpression).run
          caseInitialState =
        .ok (discriminantResult, discriminantState))
    (selected :
      SelectedSwitchBodyLowering directContext clightContext tag
        alternatives code surfaceArms discriminantState finalState
        clightArms) :
    SelectedBodyLowering directContext clightContext caseInitialState code :=
  selected.selected.afterExtension
    (LoweringStateExtension.ofLowerExpr discriminantLowering)

end SelectedSwitchBodyLowering

end LeanCodegen.EmitC.Simulation

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC.SemanticBridge

open LeanCodegen.EmitC.RuntimeRefinement

/--
The exact singleton Surface-C and Clight statements obtained by checking one
`cases` basic block.

The tag expression and alternative statement are retained separately so the
runtime proof can split on the object/scalar tag shape and the
switch/optimized-`if` route without re-inverting the parent lowering.
-/
structure CasesLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialState : ToClight.State)
    (caseInfo : Cases .impure) : Type where
  tagExpression : Surface.Expr
  surfaceStatement : Surface.Statement
  clightStatement : Clight.Statement
  finalState : ToClight.State
  caseEmission :
    Direct.emitCases directContext caseInfo =
      .ok surfaceStatement
  tagEmission :
    Direct.emitTag directContext caseInfo.discr =
      .ok tagExpression
  alternativesEmission :
    Direct.emitCaseAlternatives directContext tagExpression
        caseInfo.alts.toList =
      .ok surfaceStatement
  statementLowering :
    (ToClight.lowerStatement clightContext surfaceStatement).run
        initialState =
      .ok (clightStatement, finalState)

namespace CasesLowering

/--
Invert the checked lowering stored at a recursive entry into the
exact emitted case statement, tag expression, and singleton Clight statement.
-/
theorem ofChecked
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {caseInfo : Cases .impure}
    (checked :
      CheckedBasicBlockLowering directContext clightContext initialState
        (.cases caseInfo)) :
    Nonempty
      (CasesLowering directContext clightContext initialState
        caseInfo) := by
  rcases checked with ⟨checked⟩
  obtain ⟨surfaceStatement, caseEmission, parentEmission⟩ :=
    (BasicBlockEmissionReady.ofEmission checked.emission).cases
  have surfaceStatementsShape :
      checked.surfaceStatements = [surfaceStatement] :=
    Except.ok.inj (checked.emission.symm.trans parentEmission)
  have singletonLowering :
      (ToClight.lowerStatements clightContext [surfaceStatement]).run
          initialState =
        .ok (checked.clightStatements, checked.finalState) := by
    simpa only [surfaceStatementsShape] using checked.lowering
  obtain
      ⟨clightStatement, statementLowering, _clightStatementsShape⟩ :=
    ToClight.lowerStatements_singleton_success singletonLowering
  cases caseInfo with
  | mk typeName resultType discriminant alternatives =>
      have caseEmissionOriginal := caseEmission
      unfold Direct.emitCases at caseEmission
      cases tagEmission :
          Direct.emitTag directContext discriminant with
      | error error =>
          simp only [tagEmission, Bind.bind, Except.bind] at caseEmission
          cases caseEmission
      | ok tagExpression =>
          simp only [tagEmission, Bind.bind, Except.bind] at caseEmission
          exact
            ⟨{
              tagExpression := tagExpression
              surfaceStatement := surfaceStatement
              clightStatement := clightStatement
              finalState := checked.finalState
              caseEmission := caseEmissionOriginal
              tagEmission := tagEmission
              alternativesEmission := caseEmission
              statementLowering := statementLowering
            }⟩

/--
Any semantic simulation of the same checked parent cases block contains
exactly the singleton Clight statement recovered by compiler inversion.
-/
theorem simulationStatements
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {caseInfo : Cases .impure}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    (parent :
      CasesLowering directContext clightContext initialState
        caseInfo)
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        initialState functionEntry function continuation targetLocals
        targetTemps targetMemory sourceJoins sourceState (.cases caseInfo)
        sourceResult clightTail) :
    simulation.clightStatements = [parent.clightStatement] := by
  have emittedSingleton :
      Direct.emitBasicBlock directContext (.cases caseInfo) =
        .ok [parent.surfaceStatement] := by
    simp only [Direct.emitBasicBlock, parent.caseEmission, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
  have surfaceStatements_eq :
      simulation.surfaceStatements = [parent.surfaceStatement] :=
    Except.ok.inj (simulation.emission.symm.trans emittedSingleton)
  have simulationLowering := simulation.lowering
  rw [surfaceStatements_eq] at simulationLowering
  have parentLowering :=
    SemanticBridge.lowerStatements_singleton parent.statementLowering
  exact
    congrArg Prod.fst
      (Except.ok.inj (simulationLowering.symm.trans parentLowering))

/-- The checked parent cases statement always has executable control flow. -/
theorem statement_ne_skip
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {caseInfo : Cases .impure}
    (parent :
      CasesLowering directContext clightContext initialState
        caseInfo) :
    parent.clightStatement ≠ .skip := by
  have singletonNonSkip :=
    lowerStatements_singleton_case_sourceSeq_ne_skip
      (emitCases_caseStatement parent.caseEmission)
      (SemanticBridge.lowerStatements_singleton parent.statementLowering)
  simpa only [Clight.Statement.sourceSeq_singleton] using singletonNonSkip

end CasesLowering

/--
Outside the two optimized alternative shapes, `emitCaseAlternatives` is
exactly the functorial image of `emitSwitchArms`.
-/
theorem emitCaseAlternatives_eq_switch_map
    (context : Direct.Context)
    (tag : Surface.Expr)
    (alternatives : List (Alt .impure))
    (route :
      caseAlternativesUseSwitch alternatives = true) :
    Direct.emitCaseAlternatives context tag alternatives =
      (Direct.emitSwitchArms context
        (Direct.switchReplacesFinal alternatives) alternatives).map
          (.switch tag) := by
  cases alternatives with
  | nil =>
      simp [Direct.emitCaseAlternatives, Direct.emitSwitchArms,
        Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | cons first rest =>
      cases first with
      | alt name parameters code impossible =>
          cases impossible
      | ctorAlt firstInfo firstCode =>
          cases rest with
          | nil =>
              simp [Direct.emitCaseAlternatives, Direct.emitSwitchArms,
                Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]
          | cons second tail =>
              cases second with
              | alt name parameters code impossible =>
                  cases impossible
              | ctorAlt secondInfo secondCode =>
                  cases tail with
                  | nil =>
                      simp [caseAlternativesUseSwitch] at route
                  | cons third tail =>
                      simp [Direct.emitCaseAlternatives, Functor.map,
                        Except.map]
              | default secondCode =>
                  cases tail with
                  | nil =>
                      simp [caseAlternativesUseSwitch] at route
                  | cons third tail =>
                      simp [Direct.emitCaseAlternatives, Functor.map,
                        Except.map]
      | default firstCode =>
          simp [Direct.emitCaseAlternatives, Functor.map, Except.map]

/--
The exact checked lowering components of a Surface-C switch emitted for a
`cases` node.
-/
structure SwitchLowering
    (clightContext : ToClight.Context)
    (initialState finalState : ToClight.State)
    (tagExpression : Surface.Expr)
    (surfaceArms : List (Option Nat × List Surface.Statement))
    (clightStatement : Clight.Statement) : Type where
  tagResult : ToClight.LoweredExpr
  tagState : ToClight.State
  clightArms : Clight.LabeledStatements
  tagLowering :
    (ToClight.lowerExpr clightContext tagExpression).run
        initialState =
      .ok (tagResult, tagState)
  armsLowering :
    (ToClight.lowerArms clightContext surfaceArms).run
        tagState =
      .ok (clightArms, finalState)
  statementShape :
    clightStatement =
      .sequence
        (Clight.Statement.makeSeq tagResult.setup)
        (.switch tagResult.value clightArms)

namespace SwitchLowering

/-- Invert one checked lowering of the exact Surface-C switch shape. -/
theorem ofLowerStatement
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {tagExpression : Surface.Expr}
    {surfaceArms : List (Option Nat × List Surface.Statement)}
    {clightStatement : Clight.Statement}
    (lowering :
      (ToClight.lowerStatement clightContext
        (.switch tagExpression surfaceArms)).run initialState =
        .ok (clightStatement, finalState)) :
    Nonempty
      (SwitchLowering clightContext initialState finalState
        tagExpression surfaceArms clightStatement) := by
  rw [ToClight.lowerStatement, StateT.run_bind] at lowering
  cases tagLowering :
      (ToClight.lowerExpr clightContext tagExpression).run initialState with
  | error error =>
      rw [tagLowering] at lowering
      cases lowering
  | ok tagOutput =>
      rcases tagOutput with ⟨tagResult, tagState⟩
      rw [tagLowering] at lowering
      simp only [Bind.bind, Except.bind] at lowering
      unfold StateT.bind at lowering
      simp only [StateT.run, Bind.bind, Pure.pure, Except.bind] at lowering
      unfold StateT.pure at lowering
      simp only [Pure.pure, Except.pure] at lowering
      cases armsLowering :
          ToClight.lowerArms clightContext surfaceArms tagState with
      | error error =>
          simp only [armsLowering] at lowering
          cases lowering
      | ok armsOutput =>
          rcases armsOutput with ⟨clightArms, armsFinalState⟩
          simp only [armsLowering] at lowering
          cases lowering
          exact
            ⟨{
              tagResult := tagResult
              tagState := tagState
              clightArms := clightArms
              tagLowering := tagLowering
              armsLowering := armsLowering
              statementShape := rfl
            }⟩

end SwitchLowering

/-- Compiler data for a source-selected body on the general switch route. -/
structure SelectedSwitchCaseLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialState : ToClight.State)
    (typeName : Lean.Name)
    (resultType : Lean.Expr)
    (discriminant : Lean.FVarId)
    (alternatives : List (Alt .impure))
    (runtimeTag : Nat)
    (selectedBody : Code .impure)
    (parent :
      CasesLowering directContext clightContext initialState
        (.mk typeName resultType discriminant ⟨alternatives⟩)) : Type where
  surfaceArms :
    List (Option Nat × List Surface.Statement)
  armsEmission :
    Direct.emitSwitchArms directContext
        (Direct.switchReplacesFinal alternatives)
        alternatives =
      .ok surfaceArms
  surfaceShape :
    parent.surfaceStatement =
      .switch parent.tagExpression surfaceArms
  lowering :
    SwitchLowering clightContext initialState
      parent.finalState parent.tagExpression surfaceArms
      parent.clightStatement
  selected :
    SelectedSwitchBodyLowering directContext clightContext runtimeTag
      alternatives selectedBody surfaceArms lowering.tagState
      parent.finalState lowering.clightArms

/--
Checked data for one of the emitter's optimized two-arm
case routes.
-/
structure OptimizedCaseLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialState finalState : ToClight.State)
    (runtimeTag pivotTag : Nat)
    (tagExpression : Surface.Expr)
    (thenCode elseCode selectedCode : Code .impure)
    (surfaceStatement : Surface.Statement)
    (clightStatement : Clight.Statement) : Type where
  thenBody : List Surface.Statement
  elseBody : List Surface.Statement
  literal : Surface.Expr
  thenEmission :
    Direct.emitCode directContext thenCode =
      .ok (.codeBlock thenBody)
  elseEmission :
    Direct.emitCode directContext elseCode =
      .ok (.codeBlock elseBody)
  literalEmission :
    Direct.natLiteral directContext pivotTag =
      .ok literal
  surfaceShape :
    surfaceStatement =
      .ifThenElse .code
        (.binary .equal tagExpression literal (.int .signed))
        (.codeBlock thenBody) (.codeBlock elseBody)
  selectedCodeShape :
    if pivotTag = runtimeTag then
      selectedCode = thenCode
    else
      selectedCode = elseCode
  conditionResult : ToClight.LoweredExpr
  conditionState : ToClight.State
  thenStatement : Clight.Statement
  thenState : ToClight.State
  elseStatement : Clight.Statement
  conditionLowering :
    (ToClight.lowerExpr clightContext
      (.binary .equal tagExpression literal
        (.int .signed))).run initialState =
      .ok (conditionResult, conditionState)
  thenLowering :
    (ToClight.lowerStatement clightContext
      (.codeBlock thenBody)).run conditionState =
      .ok (thenStatement, thenState)
  elseLowering :
    (ToClight.lowerStatement clightContext
      (.codeBlock elseBody)).run thenState =
      .ok (elseStatement, finalState)
  clightShape :
    clightStatement =
      .sequence
        (Clight.Statement.makeSeq conditionResult.setup)
        (.ifThenElse conditionResult.value
          thenStatement elseStatement)

namespace OptimizedCaseLowering

/-- Forget the named lowering components to the shared optimized-if API. -/
def lowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {runtimeTag pivotTag : Nat}
    {tagExpression : Surface.Expr}
    {thenCode elseCode selectedCode : Code .impure}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    (optimized :
      OptimizedCaseLowering directContext clightContext
        initialState finalState runtimeTag pivotTag tagExpression
        thenCode elseCode selectedCode surfaceStatement clightStatement) :
    OptimizedIfLowering clightContext initialState finalState
      (.binary .equal tagExpression optimized.literal (.int .signed))
      optimized.thenBody optimized.elseBody clightStatement :=
  ⟨optimized.conditionResult, optimized.conditionState,
    optimized.thenStatement, optimized.thenState,
    optimized.elseStatement, optimized.conditionLowering,
    optimized.thenLowering, optimized.elseLowering,
    optimized.clightShape⟩

end OptimizedCaseLowering

namespace CasesLowering

/--
A checked `cases` lowering is an optimized two-arm case lowering at `pivotTag` with the branches
`thenCode` and `elseCode` when every emission of its alternatives is a test of the tag against the
literal of `pivotTag` whose branches are the emissions of `thenCode` and `elseCode` (`emission`),
and the arm selected at `runtimeTag` is `thenCode` when `pivotTag` is `runtimeTag` and `elseCode`
otherwise (`selectedCodeShape`).
-/
theorem optimized
    {directContext : Direct.Context} {clightContext : ToClight.Context}
    {initialState : ToClight.State} {typeName : Lean.Name} {resultType : Lean.Expr}
    {discriminant : Lean.FVarId} {alternatives : List (Alt .impure)}
    {thenCode elseCode selectedBody : Code .impure} {runtimeTag pivotTag : Nat}
    (parent :
      CasesLowering directContext clightContext initialState
        (.mk typeName resultType discriminant ⟨alternatives⟩))
    (emission :
      ∀ {statement : Surface.Statement},
        Direct.emitCaseAlternatives directContext parent.tagExpression alternatives =
            .ok statement →
          ∃ thenBranch elseBranch literal,
            Direct.emitCode directContext thenCode = .ok thenBranch ∧
              Direct.emitCode directContext elseCode = .ok elseBranch ∧
              Direct.natLiteral directContext pivotTag = .ok literal ∧
              statement =
                .ifThenElse .code
                  (.binary .equal parent.tagExpression literal (.int .signed))
                  thenBranch elseBranch)
    (selectedCodeShape :
      if pivotTag = runtimeTag then selectedBody = thenCode else selectedBody = elseCode) :
    Nonempty
      (OptimizedCaseLowering directContext clightContext
        initialState parent.finalState runtimeTag pivotTag
        parent.tagExpression thenCode elseCode selectedBody
        parent.surfaceStatement parent.clightStatement) := by
  obtain
      ⟨thenBranch, elseBranch, literal,
        thenEmission, elseEmission, literalEmission, surfaceShape⟩ :=
    emission (by simpa [Cases.alts] using parent.alternativesEmission)
  obtain ⟨thenBody, thenShape⟩ :=
    emitCode_codeBlock thenEmission
  obtain ⟨elseBody, elseShape⟩ :=
    emitCode_codeBlock elseEmission
  subst thenBranch
  subst elseBranch
  have statementLowering :
      (ToClight.lowerStatement clightContext
        (.ifThenElse .code
          (.binary .equal parent.tagExpression literal (.int .signed))
          (.codeBlock thenBody) (.codeBlock elseBody))).run initialState =
        .ok (parent.clightStatement, parent.finalState) := by
    simpa only [surfaceShape] using parent.statementLowering
  rcases OptimizedIfLowering.of_lowerStatement statementLowering with
    ⟨⟨conditionResult, conditionState, thenStatement, thenState,
      elseStatement, conditionLowering, thenLowering, elseLowering,
      clightShape⟩⟩
  exact
    ⟨{
      thenBody := thenBody
      elseBody := elseBody
      literal := literal
      thenEmission := thenEmission
      elseEmission := elseEmission
      literalEmission := literalEmission
      surfaceShape := surfaceShape
      selectedCodeShape := selectedCodeShape
      conditionResult := conditionResult
      conditionState := conditionState
      thenStatement := thenStatement
      thenState := thenState
      elseStatement := elseStatement
      conditionLowering := conditionLowering
      thenLowering := thenLowering
      elseLowering := elseLowering
      clightShape := clightShape
    }⟩

/--
Invert the checked two-constructor optimization while retaining the exact
constructor index and source bodies used by the emitter.
-/
theorem twoConstructors
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {typeName : Lean.Name}
    {resultType : Lean.Expr}
    {discriminant : Lean.FVarId}
    {firstInfo secondInfo : CtorInfo}
    {firstBody secondBody selectedBody : Code .impure}
    {runtimeTag : Nat}
    (parent :
      CasesLowering directContext clightContext initialState
        (.mk typeName resultType discriminant
          ⟨[.ctorAlt firstInfo firstBody,
            .ctorAlt secondInfo secondBody]⟩))
    (selection :
      selectAlt? runtimeTag
          [.ctorAlt firstInfo firstBody,
            .ctorAlt secondInfo secondBody] =
        some selectedBody) :
    Nonempty
      (OptimizedCaseLowering directContext clightContext
        initialState parent.finalState runtimeTag firstInfo.cidx
        parent.tagExpression firstBody secondBody selectedBody
        parent.surfaceStatement parent.clightStatement) :=
  parent.optimized emitCaseAlternatives_twoConstructors (selectAlt?_twoConstructors selection)

/--
Invert the checked constructor/default optimization while retaining the exact
constructor index and source bodies used by the emitter.
-/
theorem constructorDefault
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {typeName : Lean.Name}
    {resultType : Lean.Expr}
    {discriminant : Lean.FVarId}
    {info : CtorInfo}
    {thenCode elseCode selectedBody : Code .impure}
    {runtimeTag : Nat}
    (parent :
      CasesLowering directContext clightContext initialState
        (.mk typeName resultType discriminant
          ⟨[.ctorAlt info thenCode, .default elseCode]⟩))
    (selection :
      selectAlt? runtimeTag
          [.ctorAlt info thenCode, .default elseCode] =
        some selectedBody) :
    Nonempty
      (OptimizedCaseLowering directContext clightContext
        initialState parent.finalState runtimeTag info.cidx
        parent.tagExpression thenCode elseCode selectedBody
        parent.surfaceStatement parent.clightStatement) :=
  parent.optimized emitCaseAlternatives_constructorDefault
    (selectAlt?_constructorDefault selection)

end CasesLowering

/--
The exhaustive compiler route from one checked `cases` statement
to its exact source-selected body.
-/
inductive SelectedCaseLowering
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialState : ToClight.State)
    (typeName : Lean.Name)
    (resultType : Lean.Expr)
    (discriminant : Lean.FVarId)
    (alternatives : List (Alt .impure))
    (runtimeTag : Nat)
    (selectedBody : Code .impure)
    (parent :
      CasesLowering directContext clightContext initialState
        (.mk typeName resultType discriminant ⟨alternatives⟩)) : Type where
  | switch
      (route :
        caseAlternativesUseSwitch alternatives = true)
      (surfaceArms :
        List (Option Nat × List Surface.Statement))
      (armsEmission :
        Direct.emitSwitchArms directContext
            (Direct.switchReplacesFinal alternatives)
            alternatives =
          .ok surfaceArms)
      (surfaceShape :
        parent.surfaceStatement =
          .switch parent.tagExpression surfaceArms)
      (lowering :
        SwitchLowering clightContext initialState
          parent.finalState parent.tagExpression surfaceArms
          parent.clightStatement)
      (selected :
        SelectedSwitchBodyLowering directContext clightContext runtimeTag
          alternatives selectedBody surfaceArms lowering.tagState
          parent.finalState lowering.clightArms)
  | optimized
      (selected :
        SelectedOptimizedCaseLowering directContext clightContext
          runtimeTag parent.tagExpression alternatives selectedBody
          parent.surfaceStatement initialState parent.finalState
          parent.clightStatement)

namespace SelectedCaseLowering

/-- Compiler state immediately after lowering the case-dispatch expression. -/
def dispatchState
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {typeName : Lean.Name}
    {resultType : Lean.Expr}
    {discriminant : Lean.FVarId}
    {alternatives : List (Alt .impure)}
    {runtimeTag : Nat}
    {selectedBody : Code .impure}
    {parent :
      CasesLowering directContext clightContext initialState
        (.mk typeName resultType discriminant ⟨alternatives⟩)}
    (selected :
      SelectedCaseLowering directContext clightContext
        initialState typeName resultType discriminant alternatives
        runtimeTag selectedBody parent) :
    ToClight.State :=
  match selected with
  | .switch _ _ _ _ lowering _ => lowering.tagState
  | .optimized selected => selected.optimizedLowering.conditionState

/--
The exact selected body together with the lowering prefixes and inventory
suffix determined by one compiler case route.

This is the route-level certificate shared by semantic recursion and by
generated-function location. In particular, object dispatch starts at
`dispatchState`, while the selected body remains indexed by the parent case
state needed to locate it inside the complete emitted statement.
-/
structure BodyData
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
        runtimeTag selectedCode parent) : Type where
  selected :
    SelectedBodyLowering directContext clightContext initialState
      selectedCode
  postDispatchExtension :
    LoweringStateExtension clightContext route.dispatchState
      selected.bodyInitialState
  finalInventoryExtension :
    LoweringStateInventoryExtension selected.bodyFinalState
      parent.finalState

/-- Recover the canonical selected-body data fixed by a compiler case route. -/
def bodyData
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
        runtimeTag selectedCode parent) :
    BodyData route := by
  cases route with
  | switch route surfaceArms armsEmission surfaceShape lowering selected =>
      let body :=
        selected.afterDiscriminant lowering.tagLowering
      exact {
        selected := body
        postDispatchExtension := by
          change
            LoweringStateExtension clightContext lowering.tagState
              body.bodyInitialState
          simpa [body, SelectedSwitchBodyLowering.afterDiscriminant,
            SelectedBodyLowering.afterExtension] using
            selected.selected.stateExtension
        finalInventoryExtension := by
          simpa [body, SelectedSwitchBodyLowering.afterDiscriminant,
            SelectedBodyLowering.afterExtension] using
            SelectedSwitchBodyLowering.finalInventoryExtension selected
      }
  | optimized selected =>
      rcases selected with
        ⟨pivotTag, thenCode, elseCode, thenBody, elseBody, literal,
          sourceSelection, caseEmission, thenEmission, elseEmission,
          literalEmission, surfaceShape, selectedCodeShape,
          optimizedLowering⟩
      rcases optimizedLowering with
        ⟨conditionResult, conditionState, thenStatement, thenState,
          elseStatement, conditionLowering, thenLowering, elseLowering,
          clightShape⟩
      by_cases selectedThen : pivotTag = runtimeTag
      · have codeShape : selectedCode = thenCode := by
          simpa [selectedThen] using selectedCodeShape
        subst selectedCode
        exact {
          selected := {
            surfaceBody := .codeBlock thenBody
            bodyInitialState := conditionState
            bodyFinalState := thenState
            clightBody := thenStatement
            stateExtension :=
              LoweringStateExtension.ofLowerExpr conditionLowering
            emission := thenEmission
            lowering := thenLowering
          }
          postDispatchExtension :=
            LoweringStateExtension.refl clightContext conditionState
          finalInventoryExtension :=
            LoweringStateInventoryExtension.ofLowerStatement
              elseLowering
        }
      · have codeShape : selectedCode = elseCode := by
          simpa [selectedThen] using selectedCodeShape
        subst selectedCode
        exact {
          selected := {
            surfaceBody := .codeBlock elseBody
            bodyInitialState := thenState
            bodyFinalState := parent.finalState
            clightBody := elseStatement
            stateExtension :=
              (LoweringStateExtension.ofLowerExpr
                conditionLowering).trans
                (LoweringStateExtension.ofLowerStatement
                  thenLowering)
            emission := elseEmission
            lowering := elseLowering
          }
          postDispatchExtension :=
            LoweringStateExtension.ofLowerStatement thenLowering
          finalInventoryExtension :=
            LoweringStateInventoryExtension.refl parent.finalState
        }

/-- Continuation installed while executing the selected case body. -/
def bodyContinuation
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
    (route :
      SelectedCaseLowering directContext clightContext
        initialState typeName resultType discriminant alternatives
        runtimeTag selectedCode parent)
    (parentContinuation : ClightSemantics.Continuation model) :
    ClightSemantics.Continuation model :=
  match route with
  | .switch _ _ _ _ _ selected =>
      .sequence
        (ClightSemantics.sequenceOfLabeledStatements
          selected.clightTail)
        (.switch parentContinuation)
  | .optimized _ => parentContinuation

/--
Recover the exact general-switch route without introducing the optimized
alternative cases into the semantic proof.
-/
theorem ofSwitch
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState : ToClight.State}
    {typeName : Lean.Name}
    {resultType : Lean.Expr}
    {discriminant : Lean.FVarId}
    {alternatives : List (Alt .impure)}
    {runtimeTag : Nat}
    {selectedBody : Code .impure}
    (parent :
      CasesLowering directContext clightContext initialState
        (.mk typeName resultType discriminant ⟨alternatives⟩))
    (route :
      caseAlternativesUseSwitch alternatives = true)
    (selection :
      selectAlt? runtimeTag alternatives = some selectedBody) :
    Nonempty
      (SelectedSwitchCaseLowering directContext clightContext
        initialState typeName resultType discriminant alternatives
        runtimeTag selectedBody parent) := by
  have alternativesEmission :
      Direct.emitCaseAlternatives directContext parent.tagExpression
          alternatives =
        .ok parent.surfaceStatement := by
    simpa [Cases.alts] using parent.alternativesEmission
  rw [emitCaseAlternatives_eq_switch_map directContext
    parent.tagExpression alternatives route] at alternativesEmission
  cases armsEmission :
      Direct.emitSwitchArms directContext
        (Direct.switchReplacesFinal alternatives) alternatives with
  | error error =>
      simp [armsEmission, Except.map] at alternativesEmission
  | ok surfaceArms =>
      have surfaceShape :
          parent.surfaceStatement =
            .switch parent.tagExpression surfaceArms := by
        simp only [armsEmission, Except.map] at alternativesEmission
        exact (Except.ok.inj alternativesEmission).symm
      have statementLowering :
          (ToClight.lowerStatement clightContext
            (.switch parent.tagExpression surfaceArms)).run
              initialState =
            .ok (parent.clightStatement, parent.finalState) := by
        simpa only [surfaceShape] using parent.statementLowering
      rcases
          SwitchLowering.ofLowerStatement statementLowering with
        ⟨switchLowering⟩
      rcases
          SelectedSwitchBodyLowering.ofEmission armsEmission
            switchLowering.armsLowering selection with
        ⟨selected⟩
      exact
        ⟨{
          surfaceArms := surfaceArms
          armsEmission := armsEmission
          surfaceShape := surfaceShape
          lowering := switchLowering
          selected := selected
        }⟩

end SelectedCaseLowering

namespace OptimizedCaseLowering

/--
Package a specialized two-arm optimization certificate as the shared
selected optimized route.
-/
def toSelectedCaseLowering
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {initialState finalState : ToClight.State}
    {runtimeTag pivotTag : Nat}
    {tagExpression : Surface.Expr}
    {thenCode elseCode selectedCode : Code .impure}
    {surfaceStatement : Surface.Statement}
    {clightStatement : Clight.Statement}
    (optimized :
      OptimizedCaseLowering directContext clightContext
        initialState finalState runtimeTag pivotTag tagExpression
        thenCode elseCode selectedCode surfaceStatement clightStatement)
    (alternatives : List (Alt .impure))
    (sourceSelection :
      selectAlt? runtimeTag alternatives = some selectedCode)
    (caseEmission :
      Direct.emitCaseAlternatives directContext tagExpression alternatives =
        .ok surfaceStatement) :
    SelectedOptimizedCaseLowering directContext clightContext runtimeTag
      tagExpression alternatives selectedCode surfaceStatement initialState
      finalState clightStatement where
  pivotTag := pivotTag
  thenCode := thenCode
  elseCode := elseCode
  thenBody := optimized.thenBody
  elseBody := optimized.elseBody
  literal := optimized.literal
  sourceSelection := sourceSelection
  caseEmission := caseEmission
  thenEmission := optimized.thenEmission
  elseEmission := optimized.elseEmission
  literalEmission := optimized.literalEmission
  surfaceShape := optimized.surfaceShape
  selectedCodeShape := optimized.selectedCodeShape
  optimizedLowering := optimized.lowering

end OptimizedCaseLowering

end LeanCodegen.EmitC.Simulation

/- Realized here, once, for the modules that use them (each would otherwise realize its own copy): the equation
lemmas of the definitions below (`eq_<n>`, with the `else_eq` lemmas of their `_sparseCasesOn_<n>` definitions). -/
attribute [local simp] LeanCodegen.EmitC.Simulation.OptimizedCaseLowering.lowering
  LeanCodegen.EmitC.Simulation.OptimizedCaseLowering.toSelectedCaseLowering
