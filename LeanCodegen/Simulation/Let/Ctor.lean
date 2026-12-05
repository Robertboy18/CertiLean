/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Let.Located

/-!
# Reference-constructor setter emission

Equations for the direct emission of the setter sequence after a
reference-constructor allocation.
-/

/-!
## Emission of the reference-constructor setter sequence

Inversions of three successful direct-emitter steps in the setter suffix of a
reference constructor: one cell of a `List.mapM`, one constructor setter
(its literal index expression and statement), and one erased constructor field.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.ObjectSet
open LeanCodegen.EmitC.ObjectSetExecution
open LeanCodegen.EmitC.ObjectSetFunctionNames

/-- Invert one successful cell of a `List.mapM`. -/
theorem directMapMCons_eq_ok
    {α β : Type}
    (emit : α → Direct.EmitResult β)
    (head : α)
    (tail : List α)
    (results : List β)
    (emission :
      (head :: tail).mapM emit = .ok results) :
    ∃ headResult tailResults,
      results = headResult :: tailResults ∧
      emit head = .ok headResult ∧
      tail.mapM emit = .ok tailResults := by
  cases headEmission : emit head with
  | error error =>
      simp only [List.mapM_cons, headEmission, Bind.bind, Except.bind]
        at emission
      cases emission
  | ok headResult =>
      cases tailEmission : tail.mapM emit with
      | error error =>
          simp only [List.mapM_cons, headEmission, tailEmission, Bind.bind,
            Except.bind] at emission
          cases emission
      | ok tailResults =>
          simp only [List.mapM_cons, headEmission, tailEmission, Bind.bind,
            Except.bind, Pure.pure, Except.pure]
            at emission
          have results_eq :
              results = headResult :: tailResults :=
            (Except.ok.inj emission).symm
          exact
            ⟨headResult, tailResults, results_eq, rfl, rfl⟩

/--
Invert one successful constructor-setter emission into its literal
index expression and exact statement.
-/
theorem emitConstructorSetter_eq_ok
    (directContext : Direct.Context)
    (surfaceTarget surfaceArgument : Surface.Expr)
    (index : Nat)
    (statement : Surface.Statement)
    (emission :
      ConstructorCorrespondence.emitCtorSetEntry directContext surfaceTarget
          (surfaceArgument, index) =
        .ok statement) :
    ∃ indexExpression,
      Direct.natLiteral directContext index = .ok indexExpression ∧
        statement =
          .expression
            (Direct.runtimeCallWithPrototype "lean_ctor_set" .void
              Direct.objectSetParameterTypes
              [surfaceTarget, indexExpression, surfaceArgument]) := by
  cases indexEmission :
      Direct.natLiteral directContext index with
  | error error =>
      simp only [ConstructorCorrespondence.emitCtorSetEntry, indexEmission,
        Bind.bind, Except.bind] at emission
      cases emission
  | ok indexExpression =>
      simp only [ConstructorCorrespondence.emitCtorSetEntry, indexEmission,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at emission
      cases emission
      exact ⟨indexExpression, rfl, rfl⟩

/--
Invert the emission of an erased constructor field.
-/
theorem emitErasedArgument_eq_ok
    (directContext : Direct.Context)
    (surfaceArgument : Surface.Expr)
    (emission :
      Direct.emitArg directContext (.erased : Arg .impure) =
        .ok surfaceArgument) :
    ∃ zeroExpression,
      Direct.natLiteral directContext 0 = .ok zeroExpression ∧
        surfaceArgument = Direct.boxCall zeroExpression := by
  cases zeroEmission :
      Direct.natLiteral directContext 0 with
  | error error =>
      simp [Direct.emitArg, Direct.zeroObject, zeroEmission, Functor.map,
        Except.map] at emission
  | ok zeroExpression =>
      have emitted :=
        SemanticBridge.emitArg_erased
          (context := directContext) zeroEmission
      exact
        ⟨zeroExpression, rfl,
          Except.ok.inj (emission.symm.trans emitted)⟩

end LeanCodegen.EmitC.Simulation
