/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Relation

/-!
# Located lets

The checked lowering of the prefix emitted for an ordinary let introduces no
Clight label.
-/

@[expose] public section

/-!
## Labels of let prefixes

`emitLet` prefixes contain no Surface-C labels and checked lowering
preserves the label inventory, so the lowered prefix declares no label.
-/

namespace CertiLean.EmitC.Simulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318

namespace RuntimeRefinement.LocatedEntryRelation

/--
Checked lowering of an exact emitted let prefix cannot introduce a Clight
label. `emitLet` prefixes contain no Surface-C labels, and checked
lowering preserves the complete label inventory.
-/
theorem emittedLetPrefixLabelsEmpty
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {declaration : LetDecl .impure}
    {initialLoweringState finalLoweringState : ToClight.State}
    {surfacePrefix : List Surface.Statement}
    {clightPrefix : List Clight.Statement}
    (prefixEmission :
      Direct.emitLet directContext declaration = .ok surfacePrefix)
    (prefixLowering :
      (ToClight.lowerStatements clightContext surfacePrefix).run
          initialLoweringState =
        .ok (clightPrefix, finalLoweringState)) :
    Clight.StatementList.declaredLabels clightPrefix = [] := by
  have labelsCorrespond :=
    LabelReadiness.ToClight.lowerStatements_producesResolvedLabels
      clightContext surfacePrefix initialLoweringState clightPrefix
      finalLoweringState prefixLowering
  have sourceLabelsEmpty :=
    GeneratedLabelReadiness.emitLet_declaredLabels prefixEmission
  have resolvedLabels_length_eq :
      ∀ {source : List String} {target : List Clight.Ident},
        LabelReadiness.ToClight.ResolvedLabels
            clightContext source target →
          source.length = target.length := by
    intro source target correspond
    induction correspond with
    | nil =>
        rfl
    | cons _ _ inductionHypothesis =>
        simp only [List.length_cons, inductionHypothesis]
  have labelsLength :
      (Surface.Statements.declaredLabels surfacePrefix).length =
        (Clight.StatementList.declaredLabels clightPrefix).length :=
    resolvedLabels_length_eq labelsCorrespond
  rw [sourceLabelsEmpty] at labelsLength
  exact List.length_eq_zero_iff.mp labelsLength.symm

end RuntimeRefinement.LocatedEntryRelation

end CertiLean.EmitC.Simulation
