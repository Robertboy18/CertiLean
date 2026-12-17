/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.EndToEnd.JoinLit.Jump
import CertiLean.Simulation.Concrete.Jump.Nested

/-!
# A join declared inside a `cases` alternative

`nested` is a `cases` on `_x.1` whose only alternative `alternative` declares the join `_jp.3` of
`joinLit` (`EndToEnd.JoinLit.joinTarget`) and returns `_x.2`. The join is not declared at the
head of the body of `nested`, but `Direct.emitCode` emits the alternative as a block of its own,
and the join is on the spine of that block:

* `nestedPosition`: `alternative` is an emitted block of `nested` (`BlockPosition.alternative`),
  and the join heads it;
* `nestedDeclared`: the join is declared on the spine of `alternative`
  (`BlockPosition.declaredJoinOnSpine`);
* `nestedLabel`: `nested` emits, and the label of the join is nested in its statement
  (`BlockPosition.joinLabel`), inside the `switch` arm of the alternative;
* `enclosedLabel`: the same label, with the alternative as the enclosing block
  (`BlockPosition.enclosedJoinLabel`), whose declarations are in its scope;
* `joinLitNested`: the join `_jp.3` that heads the body of `joinLit` has a nested join placement
  in the lowered function of `joinLit` (`EmittedFunctionStartPlacement.nestedJoinPlacement`),
  at whose body the declaration of the join parameter `_y.4` resolves
  (`NestedJoinPlacement.scopeResolves_eq`) and so does the parameter `b`
  (`NestedJoinPlacement.localResolves`);
* `joinLitResolved`: that placement is a resolved join placement under every continuation
  (`NestedJoinPlacement.toResolvedJoin`);
* `joinLitSetup`: a jump to `_jp.3` has a structural setup at every lowering state, built from
  that placement (`AllocationJumpStructuralSetup.ofNestedJoin`), where `b` and `x` have emitted
  origins and the join parameter `_y.4` the origin of its declaration in the label's scope
  (`ScopedLocalOrigin.scopeDeclaration`);
The structural jump environment of `joinLit` at `lexicalRoot` from its function section certificate
alone, with no check of where the body declares its joins, is
`CertiLeanTest.Body.ShapedJoin.certifiedJumpEnvironment`
(`JumpStructuralEnvironment.ofCertified`).
-/

namespace CertiLeanTest.Body.NestedJoin

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.JoinLit
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The alternative: it declares `_jp.3` and returns `_x.2`. -/
abbrev alternative : Code .impure :=
  .jp joinTarget (.return (uniqFVarId 2))

/-- A `cases` on `_x.1` whose only alternative is `alternative`. -/
abbrev nested : Code .impure :=
  .cases (.mk ``Bool (.const ``Bool []) (uniqFVarId 1) #[.default alternative])

/-- `alternative` is an emitted block of `nested`, at whose head the join `_jp.3` stands. -/
theorem nestedPosition : BlockPosition directContext nested alternative alternative :=
  .alternative (block := nested) (alt := .default alternative) .root (.head _)

/-- The join `_jp.3` is declared on the spine of the block of `alternative`. -/
theorem nestedDeclared : DeclaredJoinOnSpine directContext joinTarget alternative :=
  nestedPosition.declaredJoinOnSpine

/-- `nested` emits, and the label of `_jp.3`, over the statement of the join body, is nested in
its statement. -/
theorem nestedLabel :
    ∃ statement body scope, Direct.emitCode directContext nested = .ok statement ∧
      Direct.emitCode directContext joinTarget.value = .ok body ∧
      SurfaceNested statement (.label (Direct.binderName joinTarget.binderName) [body]) scope := by
  have emitted := EndToEnd.eq_okValue (Direct.emitCode directContext nested) (by decide +kernel)
  obtain ⟨body, _, _, bodyEmission, -, nestedLabel, -⟩ := nestedPosition.joinLabel emitted
  exact ⟨_, body, _, emitted, bodyEmission, nestedLabel⟩

/-- The label of `_jp.3` with `alternative` as the enclosing block: the declarations of `nested`
and of `alternative` are in its scope. -/
theorem enclosedLabel :
    ∃ statement body scope, Direct.emitCode directContext nested = .ok statement ∧
      Direct.emitCode directContext joinTarget.value = .ok body ∧
      SurfaceNested statement (.label (Direct.binderName joinTarget.binderName) [body]) scope ∧
      ∀ declarations, Direct.declareVariables directContext alternative = .ok declarations →
        declarations ⊆ scope := by
  have emitted := EndToEnd.eq_okValue (Direct.emitCode directContext nested) (by decide +kernel)
  obtain ⟨body, scope, bodyEmission, nestedLabel, -, enclosingIn, -⟩ :=
    nestedPosition.enclosedJoinLabel .root emitted
  exact ⟨_, body, scope, emitted, bodyEmission, nestedLabel, enclosingIn⟩

/-- The join `_jp.3` of `joinLit` has a nested join placement, at whose body the join parameter
`_y.4` and the parameter `b` are bound to their checked bindings. -/
theorem joinLitNested {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    ∃ nestedPlacement : NestedJoinPlacement (placement continuation) joinTarget,
      ToClight.findLocal? "v___y_4_" nestedPlacement.bodyInitialLoweringState.locals =
          some
            { sourceName := "v___y_4_",
              identifier := LP64ClightContext.sourceIdentifier "v___y_4_",
              type := ScalarClight.uint8Type, kind := .variable } ∧
        ToClight.findLocal? "v_b_1_" nestedPlacement.bodyInitialLoweringState.locals =
          some
            { sourceName := "v_b_1_", identifier := LP64ClightContext.sourceIdentifier "v_b_1_",
              type := ScalarClight.uint8Type, kind := .variable } := by
  obtain ⟨nestedPlacement, -, -⟩ :=
    (placement continuation).nestedJoinPlacement .root
      (.root : BlockPosition directContext code code code)
  refine ⟨nestedPlacement, nestedPlacement.scopeResolves_eq
    (nestedPlacement.rootScope _ declareVariables_eq (List.mem_singleton_self _)) rfl
    (by kernel_rfl), ?_⟩
  let current :
      LocalBindingOrigin directContext EndToEnd.clightContext startState (uniqFVarId 1) :=
    { sourceName := "v_b_1_", sourceSurfaceType := .uint8,
      binding :=
        { sourceName := "v_b_1_", identifier := LP64ClightContext.sourceIdentifier "v_b_1_",
          type := ScalarClight.uint8Type, kind := .variable },
      localEmission := b_local, bindingLookup := by kernel_rfl, typeTranslation := by kernel_rfl,
      variableKind := rfl }
  have identifiersAgree : startState.SourceIdentifiersAgree EndToEnd.clightContext := by
    intro name binding found
    have locals : startState.locals =
        [{ sourceName := "v_x_2_", identifier := LP64ClightContext.sourceIdentifier "v_x_2_",
           type := ScalarClight.uint8Type, kind := .variable },
         { sourceName := "v_b_1_", identifier := LP64ClightContext.sourceIdentifier "v_b_1_",
           type := ScalarClight.uint8Type, kind := .variable }] := by
      kernel_rfl
    rw [locals] at found
    simp only [ToClight.findLocal?] at found
    split at found
    · rename_i named
      obtain rfl : "v_x_2_" = name := named
      cases found
      rfl
    · split at found
      · rename_i named
        obtain rfl : "v_b_1_" = name := named
        cases found
        rfl
      · cases found
  exact nestedPlacement.localResolves (current := current)
    (.parameter "v_b_1_" .uint8 b_local bParameter (bParameter_mem continuation) rfl rfl)
    identifiersAgree

/-- The nested join placement of `_jp.3` is a resolved join placement under every continuation. -/
theorem joinLitResolved {model : ClightSemantics.Model}
    (continuation : ClightSemantics.Continuation model) :
    ∃ nestedPlacement : NestedJoinPlacement (placement continuation) joinTarget,
      Nonempty (Σ bodyContinuation : ClightSemantics.Continuation model,
        ResolvedJoinPlacement directContext EndToEnd.clightContext joinTarget lowered
          nestedPlacement.label continuation bodyContinuation) := by
  obtain ⟨nestedPlacement, -, -⟩ :=
    (placement continuation).nestedJoinPlacement .root
      (.root : BlockPosition directContext code code code)
  exact ⟨nestedPlacement, ⟨⟨_, nestedPlacement.toResolvedJoin (by decide +kernel) continuation⟩⟩⟩

/-- A jump to `_jp.3` has a structural setup at every lowering state, from the nested placement of
the join, with `_y.4` relocated through its declaration in the scope of the join's label. -/
theorem joinLitSetup {model : ClightSemantics.Model}
    (functionContinuation : ClightSemantics.Continuation model) (state : ToClight.State)
    (continuation : ClightSemantics.Continuation model) {globals : GlobalInfo}
    {limits : RuntimeLimits} :
    Nonempty (AllocationJumpStructuralSetup directContext lowered (fvarId := uniqFVarId 7)
      (declaration := joinTarget) state continuation
      (captureHistory (globals := globals) (limits := limits))) := by
  obtain ⟨nestedPlacement, -, -⟩ :=
    (placement functionContinuation).nestedJoinPlacement .root
      (.root : BlockPosition directContext code code code)
  exact ⟨.ofNestedJoin functionSectionCertificate (sectionMember functionContinuation)
    nestedPlacement (by decide +kernel)
    ((VariableHistory.empty.addParams
        (.cons
          (.emitted (.parameter "v_b_1_" .uint8 b_local bParameter
            (bParameter_mem functionContinuation) rfl rfl))
          (.cons
            (.emitted (.parameter "v_x_2_" .uint8 x_local xParameter
              (xParameter_mem functionContinuation) rfl rfl))
            .nil))).addParams
      (.cons
        (.scopeDeclaration y_local
          (nestedPlacement.rootScope _ declareVariables_eq (List.mem_singleton_self _)))
        .nil))
    (fun _ found => by cases found)⟩

end CertiLeanTest.Body.NestedJoin
