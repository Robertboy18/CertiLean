/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Jump.Edge
public import CertiLean.Simulation.SubStatement

/-!
# Resolved join placements

A jump to a join goes to the generated label of the join, wherever the label sits in the
generated function. `ResolvedJoinPlacement` records the compiler-side facts that a jump uses:
the lowering run of the join body, the nesting of its label in the function body, the CompCert
`find_label` result at the jump's continuation, and the inclusion of the variables and string
entries at the end of the body's lowering in the function's.

* `JumpLabelPlacement.nested`: the label of a jump-label placement (a join of the function's code
  block) is nested in the function body;
* `LoweredFunctionJoinPlacement.toResolvedJoin`: every such join placement is a resolved one, at
  every continuation;
* `ResolvedJoinPlacement.locatedBodyCodeRegion`: the checked lowering of the body of a resolved
  join is a code region of the function.

All results hold for every generated function and every join.
-/

@[expose] public section

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge

/-- The label of a jump-label placement is nested in the function body. -/
theorem _root_.CertiLean.EmitC.SemanticBridge.JumpLabelPlacement.nested
    {model : ClightSemantics.Model} {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model} {label : Clight.Ident}
    {bodyStatements : List Clight.Statement}
    (placement : JumpLabelPlacement model function continuation label bodyStatements) :
    SubStatement (.label label (Clight.Statement.sourceSeq bodyStatements)) function.body := by
  let target := Clight.Statement.label label (Clight.Statement.sourceSeq bodyStatements)
  let code := Clight.Statement.sourceSeq (placement.codeBefore ++ target :: placement.codeAfter)
  let entry := Clight.Statement.label placement.entryLabel (Clight.Statement.sourceSeq [code])
  have nonSkip : target ≠ .skip := by simp [target]
  have inCode : SubStatement target code :=
    SubStatement.sourceSeq .refl (List.mem_append_right _ (List.mem_cons_self ..)) nonSkip
  have inEntry : SubStatement target entry :=
    .labelBody (SubStatement.sourceSeq inCode (List.mem_singleton_self _) nonSkip)
  rw [placement.functionBody]
  exact SubStatement.sourceSeq inEntry (List.mem_append_right _ (List.mem_cons_self ..)) nonSkip

/--
`ResolvedJoinPlacement directContext clightContext target lowered label continuation
bodyContinuation`: the label of the join `target` in the generated function `lowered` is
`label`, its body is the lowering `labelBodyStatements` of the Surface-C statement `body` by one
`lowerStatements` run, the label is nested in the function body, `findLabel` finds it at its body
and `bodyContinuation` under `continuation`, `bodyContinuation` returns where `continuation`
does, the local bindings agree with the context's identifiers at the start of the body's
lowering, and the variables and string entries at its end are the function's.
-/
structure ResolvedJoinPlacement {model : ClightSemantics.Model} (directContext : Direct.Context)
    (clightContext : ToClight.Context) (target : FunDecl .impure)
    (lowered : ToClight.LoweredFunction) (label : Clight.Ident)
    (continuation bodyContinuation : ClightSemantics.Continuation model) : Type where
  body : Surface.Statement
  bodyInitialLoweringState : ToClight.State
  bodyFinalLoweringState : ToClight.State
  labelBodyStatements : List Clight.Statement
  targetIdentifier :
    clightContext.identifier (Direct.binderName target.binderName) = some label
  bodyLowering :
    (ToClight.lowerStatements clightContext [body]).run bodyInitialLoweringState =
      .ok (labelBodyStatements, bodyFinalLoweringState)
  nested :
    SubStatement (.label label (Clight.Statement.sourceSeq labelBodyStatements))
      lowered.function.body
  placement :
    ResolvedLabelPlacement model lowered.function continuation bodyContinuation label
      labelBodyStatements
  callContinuation_eq : bodyContinuation.callContinuation = continuation.callContinuation
  bodyInitialSourceIdentifiersAgree :
    bodyInitialLoweringState.SourceIdentifiersAgree clightContext
  finalVariableMember :
    ∀ item, item ∈ bodyFinalLoweringState.variables → item ∈ lowered.function.variables
  finalStringEntryMember :
    ∀ entry, entry ∈ bodyFinalLoweringState.stringTable.entries →
      entry ∈ lowered.stringTable.entries

/-- A join placement in the code block of a generated function is a resolved join placement at
every continuation, with the body continuation of its label placement. -/
def _root_.CertiLean.EmitC.SemanticBridge.LoweredFunctionJoinPlacement.toResolvedJoin {model : ClightSemantics.Model}
    {directContext : Direct.Context} {clightContext : ToClight.Context}
    {target : FunDecl .impure} {lowered : ToClight.LoweredFunction} {label : Clight.Ident}
    (joinPlacement :
      LoweredFunctionJoinPlacement (model := model) directContext clightContext target lowered
        label)
    (continuation : ClightSemantics.Continuation model) :
    ResolvedJoinPlacement directContext clightContext target lowered label continuation
      (ClightSemantics.Continuation.afterSourceSeq
        (joinPlacement.toJumpLabelPlacement (jumpContinuation := continuation)).codeAfter
        (ClightSemantics.Continuation.afterSourceSeq
          (joinPlacement.toJumpLabelPlacement (jumpContinuation := continuation)).outerAfter
          continuation.callContinuation)) where
  body := joinPlacement.body
  bodyInitialLoweringState := joinPlacement.bodyInitialLoweringState
  bodyFinalLoweringState := joinPlacement.bodyFinalLoweringState
  labelBodyStatements := joinPlacement.labelBodyStatements
  targetIdentifier := joinPlacement.targetIdentifier
  bodyLowering := joinPlacement.bodyLowering
  nested := (joinPlacement.toJumpLabelPlacement (jumpContinuation := continuation)).nested
  placement := (joinPlacement.toJumpLabelPlacement (jumpContinuation := continuation)).toResolved rfl
  callContinuation_eq := by
    rw [ClightSemantics.Continuation.callContinuation_afterSourceSeq,
      ClightSemantics.Continuation.callContinuation_afterSourceSeq,
      ClightSemantics.Continuation.callContinuation_callContinuation]
  bodyInitialSourceIdentifiersAgree := joinPlacement.bodyInitialSourceIdentifiersAgree
  finalVariableMember := fun item member => by
    have codeAfterMember :=
      ToClight.lowerStatements_preservesVariable clightContext joinPlacement.surfaceCodeAfter
        joinPlacement.bodyFinalLoweringState joinPlacement.clightCodeAfter
        joinPlacement.codeFinalState item joinPlacement.codeAfterLowering member
    rw [joinPlacement.functionVariables]
    simpa using codeAfterMember
  finalStringEntryMember := fun entry member => by
    have codeAfterMember :=
      (ToClight.lowerStatements_preservesRelation (relation := ToClight.StringRegistryExtension) clightContext
        joinPlacement.surfaceCodeAfter joinPlacement.bodyFinalLoweringState
        joinPlacement.clightCodeAfter joinPlacement.codeFinalState
        joinPlacement.codeAfterLowering).entries entry member
    rw [joinPlacement.functionStringTable]
    exact codeAfterMember

/--
**The body of a resolved join is a code region.** The checked lowering of the body of a resolved
join is a `CodeRegion` of its generated function, for every continuation of the function, when
the labels of the function body are distinct.
-/
theorem ResolvedJoinPlacement.locatedBodyCodeRegion {model : ClightSemantics.Model}
    {directContext : Direct.Context} {clightContext : ToClight.Context}
    {declaration : FunDecl .impure} {lowered : ToClight.LoweredFunction} {label : Clight.Ident}
    {continuation bodyContinuation : ClightSemantics.Continuation model}
    (resolved :
      ResolvedJoinPlacement directContext clightContext declaration lowered label continuation
        bodyContinuation)
    (bodyLowering :
      SingletonEmittedCodeLowering directContext clightContext declaration.value resolved.body
        resolved.bodyInitialLoweringState resolved.bodyFinalLoweringState
        resolved.labelBodyStatements)
    {functionContinuation : ClightSemantics.Continuation model}
    (functionLabelsNodup : lowered.function.body.declaredLabels.Nodup) :
    Nonempty
      (Σ regionContinuation : ClightSemantics.Continuation model,
        CodeRegion model directContext clightContext lowered.function lowered.stringTable
          bodyLowering.lowering.basicInitialState functionContinuation regionContinuation
          declaration.value bodyLowering.lowering.clightJoins) := by
  obtain ⟨regionContinuation, placement⟩ :=
    resolved.nested.resolvedLabelPlacement functionLabelsNodup functionContinuation
  obtain ⟨occurrence, labelsNodup⟩ := resolved.nested.labelRegion functionLabelsNodup placement
  have shape :
      Clight.Statement.sourceSeq resolved.labelBodyStatements =
        Clight.Statement.sourceSeq
          (bodyLowering.lowering.clightBasic ++ bodyLowering.lowering.clightJoins) :=
    (congrArg Clight.Statement.sourceSeq bodyLowering.bodies_eq).trans
      ((Clight.Statement.sourceSeq_singleton _).trans bodyLowering.lowering.clightBodyShape)
  have labelsShape :
      Clight.StatementList.declaredLabels resolved.labelBodyStatements =
        Clight.StatementList.declaredLabels
          (bodyLowering.lowering.clightBasic ++ bodyLowering.lowering.clightJoins) := by
    refine (congrArg Clight.StatementList.declaredLabels bodyLowering.bodies_eq).trans ?_
    simp only [Clight.StatementList.declaredLabels, List.append_nil]
    exact (congrArg Clight.Statement.declaredLabels bodyLowering.lowering.clightBodyShape).trans
      (Clight.Statement.declaredLabels_sourceSeq _)
  rw [shape] at occurrence
  rw [labelsShape] at labelsNodup
  have split :
      (Clight.StatementList.declaredLabels bodyLowering.lowering.clightBasic ++
        Clight.StatementList.declaredLabels bodyLowering.lowering.clightJoins).Nodup := by
    rw [← Clight.StatementList.declaredLabels_append]
    exact labelsNodup
  exact ⟨⟨regionContinuation, {
    lowering := {
      surfaceStatements := bodyLowering.lowering.surfaceBasic
      clightStatements := bodyLowering.lowering.clightBasic
      finalState := bodyLowering.lowering.basicFinalState
      emission := bodyLowering.lowering.basicEmission
      lowering := bodyLowering.lowering.basicLowering
    }
    occurrence := occurrence
    functionLabelsNodup := functionLabelsNodup
    joinInitialState := bodyLowering.lowering.basicFinalState
    basicFinalVariableMember := fun _ member => member
    basicFinalStringEntryMember := fun _ member => member
    joinLowering := JoinTailLoweringCertificate.ofEmittedCode bodyLowering.lowering
    joinOccurrence := occurrence.sourceSeqSuffix (LabelInventoriesDisjoint.of_nodup_append split)
    codeLabelsNodup := labelsNodup
    joinLabelsNodup := (List.nodup_append.mp split).2.1
    joinFinalVariableMember := fun item member =>
      resolved.finalVariableMember item (by
        rw [bodyLowering.lowering.finalStateShape]
        exact member)
    joinFinalStringEntryMember := fun entry member =>
      resolved.finalStringEntryMember entry (by
        rw [bodyLowering.lowering.finalStateShape]
        exact member)
  }⟩⟩

end CertiLean.EmitC.Simulation
