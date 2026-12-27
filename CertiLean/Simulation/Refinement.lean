/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Release
public import CertiLean.Simulation.Cases.Relation
public import CertiLean.Simulation.Jump.Erased

/-!
# The runtime refinement

`RuntimeRefinement` is the single source/target relation shared by the case,
constructor, jump and recursive-body simulations. It fixes one value relation and one
generated-local target relation, carries the case, constructor-let and erased-jump runtime
refinements together with the persistent-decrement identity, takes the state relation of
the erased-jump component as the shared state relation `RuntimeRefinement.StateRelation`,
and requires through equality fields that each component uses exactly those shared
relations, so the runtime certificates cannot be satisfied with unrelated state.

`ResultRelation returnContinuation` is the
observable-result relation of generated functions: a returned value is related to the
Clight return state after local cleanup whose continuation is `returnContinuation`, and
source `unreachable` to the Clight state that calls the external
`lean_internal_panic_unreachable` with no arguments. That runtime function is declared
noreturn, so the relation only claims that the call is reached.
-/

@[expose] public section

namespace CertiLean

open Lean.Compiler.LCNF

open CertiLean.CompCert.V318

namespace EmitC.Simulation

open CertiLean.EmitC.RuntimeRefinement

/--
One source/target relation shared by the case, constructor, jump,
and recursive-body simulations.

The equality fields are intentional proof boundaries. They prevent a caller
from satisfying the independently useful runtime certificates with unrelated
state, value, or generated-local relations.
-/
structure RuntimeRefinement
    (primitives : Runtime.Primitives)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) : Type where
  ValueRelation : Runtime.Value → model.Value → Prop
  LocalTarget : Lean.FVarId → Clight.Expr → Prop
  caseRuntime :
    CaseRuntimeRefinement (Runtime.model primitives) model clightContext
  constructorRuntime :
    ConstructorLetRuntimeRefinement
      (Runtime.model primitives) model clightContext
  jumpRuntime :
    ErasedJumpRuntimeRefinement
      (Runtime.model primitives) model clightContext
  caseStateRelation :
    caseRuntime.StateRelation = jumpRuntime.toJumpRuntimeRefinement.StateRelation
  caseObjectValueRelation :
    caseRuntime.ObjectValueRelation = ValueRelation
  constructorStateRelation :
    constructorRuntime.toConstructorRuntimeRefinement.StateRelation =
      jumpRuntime.toJumpRuntimeRefinement.StateRelation
  constructorValueRelation :
    constructorRuntime.toConstructorRuntimeRefinement.ValueRelation =
      ValueRelation
  constructorObjectValue :
    constructorRuntime.toConstructorRuntimeRefinement.ObjectValue =
      Runtime.Value.IsObject
  constructorBindingTarget :
    constructorRuntime.BindingTarget = LocalTarget
  jumpValueRelation :
    jumpRuntime.toJumpRuntimeRefinement.ValueRelation = ValueRelation
  jumpParameterTarget :
    jumpRuntime.toJumpRuntimeRefinement.ParameterTarget = LocalTarget
  jumpConstructorTargetLocals :
    jumpRuntime.toJumpRuntimeRefinement.TargetLocals =
      constructorRuntime.TargetLocals
  persistentDecrement :
    Runtime.PersistentDecrementIdentity primitives

namespace RuntimeRefinement

variable
  {primitives : Runtime.Primitives}
  {model : ClightSemantics.Model}
  {clightContext : ToClight.Context}

/--
The shared state relation: the state relation of the erased-jump component, which the
case and constructor-let components equal by `caseStateRelation` and
`constructorStateRelation`.
-/
def StateRelation
    (refinement :
      RuntimeRefinement primitives model clightContext) :
    Runtime.State → model.Memory → Prop :=
  refinement.jumpRuntime.toJumpRuntimeRefinement.StateRelation

/--
The common observable-result relation for generated functions whose return
goes to `returnContinuation`.

A returned source value and state are related to a Clight `returning` state
exactly when its continuation is `returnContinuation`, the source state is
related to its memory and the source value to its returned value. Source
unreachable is related to a Clight state that calls the external function
named `lean_internal_panic_unreachable` with no arguments, with the source
state related to the memory at the call. The runtime function is noreturn, so
nothing is claimed about the state after the call. No other pair is related.
-/
def ResultRelation
    (refinement :
      RuntimeRefinement primitives model clightContext)
    (returnContinuation : ClightSemantics.Continuation model) :
    ExecResult (Runtime.model primitives) →
      ClightSemantics.State model → Prop
  | .returned sourceValue sourceState,
      .returning targetValue continuation targetMemory =>
      continuation = returnContinuation ∧
        refinement.StateRelation sourceState targetMemory ∧
        refinement.ValueRelation sourceValue targetValue
  | .unreachable sourceState,
      .calling (.external external _ _ _) [] _ targetMemory =>
      NamedExternal clightContext "lean_internal_panic_unreachable" external ∧
        refinement.StateRelation sourceState targetMemory
  | _, _ =>
      False

end RuntimeRefinement

end EmitC.Simulation

end CertiLean
