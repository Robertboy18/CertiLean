/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Lexical.Lowered

/-!
# Labels nested in a Clight function body

* `nested`, `distinct`: the premises of `SubStatement.labelLookup` and
  `SubStatement.resolvedLabelPlacement` hold for label 2 of `function`, nested in the second case
  of a switch in the body of a loop after label 1;
* `lookup`, `placement`: their instances; `nestedTrans`: an instance of `SubStatement.trans`;
* `inList`: an instance of `SubStatement.sourceSeq`; `skipDropped`: its premise that the nested
  statement is not `skip` is needed;
* `shadowed`: with a duplicated label, `findLabel` stops at the first occurrence, so the nested
  second one is not found: the premise that the labels are distinct is needed;
* `loweredMember`, `loweredArm`: instances of `ToClight.lowerStatements_member` and
  `ToClight.lowerArms_member` for a list and a switch of one `skip`; `loweredNested`: an instance of
  `SurfaceNested.lowered` for the `skip` of a code block `{ skip; }`;
* `loweredLabel`, `loweredPlacement`: instances of `SurfaceNested.loweredLabel` and
  `SurfaceNested.labelPlacement` for the label `a: { }`, named by label 1;
* `scopedNested`, `scopedLabel`: in the block `{ uint8_t x; a: { } }` the declaration of `x` is in
  the scope of the label (`SurfaceNested`), so every successful lowering of the block binds `x`
  at the body of the label (`ToClight.State.ScopeResolves`); `nestedScopes` composes the scopes
  (`SurfaceNested.trans`).
-/

namespace CertiLeanTest.CompCert.SubStatement

open CertiLean.CompCert.V318
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.SemanticBridge

/-- The statements under label 2. -/
def joinBody : List Clight.Statement := [.setTemp .one (.constInt 0 .void), .break]

/-- Two cases: `skip`, then label 2 over `joinBody`. -/
def arms : Clight.LabeledStatements :=
  .cons (some 0) .skip (.cons none (.label (.bit0 .one) (Clight.Statement.sourceSeq joinBody)) .nil)

/-- Label 1, then a loop whose body switches to a case holding label 2. -/
def function : Clight.Function where
  returnType := .void
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := []
  temporaries := []
  body :=
    .sequence (.label .one .skip)
      (.loop
        (.switch (.constInt 0 .void) arms)
        .skip)

theorem nested :
    SubStatement (.label (.bit0 .one) (Clight.Statement.sourceSeq joinBody)) function.body :=
  .sequenceSecond (.loopBody (.switchArm (by simp [SwitchArm, arms]) .refl))

/-- `nested` again, composed from label 2 in the loop and the loop in the body. -/
theorem nestedTrans :
    SubStatement (.label (.bit0 .one) (Clight.Statement.sourceSeq joinBody)) function.body :=
  SubStatement.trans (middle := .loop (.switch (.constInt 0 .void) arms) .skip)
    (.loopBody (.switchArm (by simp [SwitchArm, arms]) .refl)) (.sequenceSecond .refl)

theorem distinct : function.body.declaredLabels.Nodup := by decide

theorem lookup {model : ClightSemantics.Model} (continuation : ClightSemantics.Continuation model) :
    ∃ bodyContinuation, ClightSemantics.findLabel (.bit0 .one) function.body continuation =
      some (Clight.Statement.sourceSeq joinBody, bodyContinuation) :=
  nested.labelLookup distinct continuation

theorem placement {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    ∃ bodyContinuation,
      ResolvedLabelPlacement model function continuation bodyContinuation (.bit0 .one) joinBody :=
  nested.resolvedLabelPlacement distinct continuation

/-- Label 2 between `skip` and a return: nested in the source sequence of the list. -/
theorem inList :
    SubStatement (.label (.bit0 .one) .break)
      (Clight.Statement.sourceSeq [.skip, .label (.bit0 .one) .break, .return none]) :=
  SubStatement.sourceSeq .refl (.tail _ (.head _)) (by intro equality; cases equality)

/-- `skip` is a member of `[skip, return]`, but the source sequence of the list drops it: the
premise that the nested statement is not `skip` is needed. -/
theorem skipDropped :
    Clight.Statement.sourceSeq [.skip, .return none] = .return none ∧
      ¬SubStatement .skip (.return none) :=
  ⟨rfl, fun nested => by cases nested⟩

/-- Label 1 twice: the second is nested in the statement, but `findLabel` finds the first. -/
theorem shadowed {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    SubStatement (.label .one .break) (.sequence (.label .one .skip) (.label .one .break)) ∧
      ¬(Clight.Statement.sequence (.label .one .skip) (.label .one .break)).declaredLabels.Nodup ∧
      ClightSemantics.findLabel .one (.sequence (.label .one .skip) (.label .one .break))
          continuation =
        some (.skip, .sequence (.label .one .break) continuation) :=
  ⟨.sequenceSecond .refl, by decide, by simp [ClightSemantics.findLabel]⟩

/-- The `skip` of a lowered list `[skip]` is lowered by one run to a member of the result. -/
theorem loweredMember (context : CertiLean.EmitC.ToClight.Context)
    (state : CertiLean.EmitC.ToClight.State) :
    ∃ beforeState afterState loweredStatement,
      (CertiLean.EmitC.ToClight.lowerStatement context .skip).run beforeState =
          .ok (loweredStatement, afterState) ∧
        loweredStatement ∈ [Clight.Statement.skip] ∧
        ∀ keep : CertiLean.EmitC.ToClight.State → Prop,
          (∀ statement before result after, keep before →
            (CertiLean.EmitC.ToClight.lowerStatement context statement).run before =
              .ok (result, after) → keep after) →
          (keep state → keep beforeState) ∧ (keep afterState → keep state) :=
  CertiLean.EmitC.ToClight.lowerStatements_member (statements := [.skip]) (state := state)
    (finalState := state)
    (by simp [CertiLean.EmitC.ToClight.lowerStatements,
      CertiLean.EmitC.ToClight.lowerStatement]; rfl)
    (by simp)

/-- The body `[skip]` of the one arm of a lowered switch is lowered by one run, and its source
sequence is an arm of the result. -/
theorem loweredArm (context : CertiLean.EmitC.ToClight.Context)
    (state : CertiLean.EmitC.ToClight.State) :
    ∃ beforeState afterState loweredBody,
      (CertiLean.EmitC.ToClight.lowerStatements context [.skip]).run beforeState =
          .ok (loweredBody, afterState) ∧
        SwitchArm (Clight.Statement.sourceSeq loweredBody)
          (.cons none (Clight.Statement.sourceSeq [.skip]) .nil) ∧
        ∀ keep : CertiLean.EmitC.ToClight.State → Prop,
          (∀ statement before result after, keep before →
            (CertiLean.EmitC.ToClight.lowerStatement context statement).run before =
              .ok (result, after) → keep after) →
          (keep state → keep beforeState) ∧ (keep afterState → keep state) :=
  CertiLean.EmitC.ToClight.lowerArms_member (arms := [(none, [.skip])]) (value := none)
    (state := state) (finalState := state)
    (by simp [CertiLean.EmitC.ToClight.lowerArms, CertiLean.EmitC.ToClight.lowerStatements,
      CertiLean.EmitC.ToClight.lowerStatement]; rfl)
    (by simp)

/-- The `skip` of the code block `{ skip; }` is lowered by one run. -/
theorem loweredNested (context : CertiLean.EmitC.ToClight.Context)
    (state : CertiLean.EmitC.ToClight.State) :
    ∃ innerState innerFinal innerLowered,
      (CertiLean.EmitC.ToClight.lowerStatement context .skip).run innerState =
          .ok (innerLowered, innerFinal) ∧
        (innerLowered ≠ .skip → SubStatement innerLowered .skip) ∧
        innerState.ScopeResolves context [] ∧
        ∀ keep : CertiLean.EmitC.ToClight.State → Prop,
          (∀ statement before result after, keep before →
            (CertiLean.EmitC.ToClight.lowerStatement context statement).run before =
              .ok (result, after) → keep after) →
          (∀ expression before result after, keep before →
            (CertiLean.EmitC.ToClight.lowerExpr context expression).run before =
              .ok (result, after) → keep after) →
          (keep state → keep innerState) ∧
            ((∀ (before : CertiLean.EmitC.ToClight.State) locals, keep before →
                keep { before with locals := locals }) →
              keep innerFinal → keep state) :=
  SurfaceNested.lowered (outer := .codeBlock [.skip]) (.codeBlock (before := []) .refl (by simp))
    (state := state) (finalState := state)
    (by simp [CertiLean.EmitC.ToClight.lowerStatement,
      CertiLean.EmitC.ToClight.lowerStatements]; rfl)

/-- The label `a: { }` in a context that names `a` by label 1 lowers to label 1 over the lowering
of its empty body. -/
theorem loweredLabel (context : CertiLean.EmitC.ToClight.Context)
    (named : context.identifier "a" = some .one) (state : CertiLean.EmitC.ToClight.State) :
    ∃ identifier bodyState bodyFinal loweredBody,
      context.identifier "a" = some identifier ∧
        (CertiLean.EmitC.ToClight.lowerStatements context []).run bodyState =
            .ok (loweredBody, bodyFinal) ∧
          SubStatement (.label identifier (Clight.Statement.sourceSeq loweredBody))
            (.label .one (Clight.Statement.sourceSeq [])) ∧
          (state.SourceIdentifiersAgree context → bodyState.SourceIdentifiersAgree context) ∧
          bodyState.ScopeResolves context [] ∧
          (∀ name binding, CertiLean.EmitC.ToClight.findLocal? name state.locals = some binding →
            CertiLean.EmitC.ToClight.findLocal? name bodyState.locals = some binding) ∧
          ∀ keep : CertiLean.EmitC.ToClight.State → Prop,
            (∀ statement before result after, keep before →
              (CertiLean.EmitC.ToClight.lowerStatement context statement).run before =
                .ok (result, after) → keep after) →
            (∀ expression before result after, keep before →
              (CertiLean.EmitC.ToClight.lowerExpr context expression).run before =
                .ok (result, after) → keep after) →
            (∀ (before : CertiLean.EmitC.ToClight.State) locals, keep before →
              keep { before with locals := locals }) →
            keep bodyFinal → keep state :=
  SurfaceNested.loweredLabel (outer := .label "a" []) .refl (state := state) (finalState := state)
    (by simp [CertiLean.EmitC.ToClight.lowerStatement,
      CertiLean.EmitC.ToClight.lowerStatements, CertiLean.EmitC.ToClight.resolveIdentifier,
      named]; rfl)

/-- A function whose body is label 1 over an empty body. -/
def labelFunction : Clight.Function :=
  { function with body := .label .one (Clight.Statement.sourceSeq []) }

/-- The label `a: { }` of `loweredLabel` is a resolved placement in `labelFunction`. -/
theorem loweredPlacement {model : ClightSemantics.Model}
    (context : CertiLean.EmitC.ToClight.Context) (named : context.identifier "a" = some .one)
    (state : CertiLean.EmitC.ToClight.State) (continuation : ClightSemantics.Continuation model) :
    ∃ identifier bodyState bodyFinal loweredBody bodyContinuation,
      context.identifier "a" = some identifier ∧
        (CertiLean.EmitC.ToClight.lowerStatements context []).run bodyState =
            .ok (loweredBody, bodyFinal) ∧
          ResolvedLabelPlacement model labelFunction continuation bodyContinuation identifier
            loweredBody ∧
          (state.SourceIdentifiersAgree context → bodyState.SourceIdentifiersAgree context) ∧
          bodyState.ScopeResolves context [] ∧
          (∀ name binding, CertiLean.EmitC.ToClight.findLocal? name state.locals = some binding →
            CertiLean.EmitC.ToClight.findLocal? name bodyState.locals = some binding) ∧
          ∀ keep : CertiLean.EmitC.ToClight.State → Prop,
            (∀ statement before result after, keep before →
              (CertiLean.EmitC.ToClight.lowerStatement context statement).run before =
                .ok (result, after) → keep after) →
            (∀ expression before result after, keep before →
              (CertiLean.EmitC.ToClight.lowerExpr context expression).run before =
                .ok (result, after) → keep after) →
            (∀ (before : CertiLean.EmitC.ToClight.State) locals, keep before →
              keep { before with locals := locals }) →
            keep bodyFinal → keep state :=
  SurfaceNested.labelPlacement (outer := .label "a" []) .refl (state := state)
    (finalState := state)
    (by simp [CertiLean.EmitC.ToClight.lowerStatement,
      CertiLean.EmitC.ToClight.lowerStatements, CertiLean.EmitC.ToClight.resolveIdentifier,
      named]; rfl)
    .refl (by decide) continuation

/-- The declaration of `x` in `{ uint8_t x; a: { } }`. -/
def declareX : CertiLean.EmitC.Surface.Statement := .declare .automatic .uint8 "x" none

/-- The block `{ uint8_t x; a: { } }`. -/
def scopedBlock : CertiLean.EmitC.Surface.Statement := .codeBlock [declareX, .label "a" []]

/-- The label `a` is nested in `scopedBlock`, after the declaration of `x`. -/
theorem scopedNested : SurfaceNested scopedBlock (.label "a" []) [declareX] :=
  .codeBlock (before := [declareX]) (body := [.label "a" []]) .refl (.head _)

/-- The scopes of nested nestings add up: in `{ { uint8_t x; a: { } } }`, `x` is still in the
scope of `a`. -/
theorem nestedScopes : SurfaceNested (.codeBlock [scopedBlock]) (.label "a" []) [declareX] :=
  (SurfaceNested.codeBlock (before := []) .refl (.head _)).trans scopedNested

/-- For every successful lowering of `scopedBlock` in a context that names `x` and lowers its
type, `x` is bound at the body of the label `a` to its checked binding. -/
theorem scopedLabel (context : CertiLean.EmitC.ToClight.Context) {identifier : Clight.Ident}
    {clightType : Clight.CType} (named : context.identifier "x" = some identifier)
    (typed : CertiLean.EmitC.ToClight.ofType context .uint8 = .ok clightType)
    {state finalState : CertiLean.EmitC.ToClight.State} {lowered : Clight.Statement}
    (lowering : (CertiLean.EmitC.ToClight.lowerStatement context scopedBlock).run state =
      .ok (lowered, finalState)) :
    ∃ bodyState bodyFinal loweredBody,
      (CertiLean.EmitC.ToClight.lowerStatements context []).run bodyState =
          .ok (loweredBody, bodyFinal) ∧
        CertiLean.EmitC.ToClight.findLocal? "x" bodyState.locals =
          some
            { sourceName := "x", identifier := identifier, type := clightType,
              kind := .variable } := by
  obtain ⟨_, bodyState, bodyFinal, loweredBody, -, bodyRun, -, -, inScope, -⟩ :=
    scopedNested.loweredLabel lowering
  refine ⟨bodyState, bodyFinal, loweredBody, bodyRun,
    inScope (completeType := .uint8) (List.mem_singleton_self _) ?_ named⟩
  simp only [CertiLean.EmitC.ToClight.declarationType]
  rw [typed]
  rfl

end CertiLeanTest.CompCert.SubStatement
