/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.OwnedCallsAt

/-! # Calling a self-tail callee under a path invariant -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The entry conditions of the original loop rule with a choice of path invariant. -/
def PathPre (wide : Bool) (params : List (Param .impure)) (keep tagged shared : Param .impure → Bool)
    (spines : List (FVarId × List Nat)) (room : Nat) (closures : Bool)
    (arguments : List CertiLean.Runtime.Value) (state : CertiLean.Runtime.State) : Prop :=
  CertiLean.Runtime.ArgumentsReady (keptArguments keep params arguments) state closures ∧
  CountsFit room state ∧
  (∀ value ∈ keptArguments tagged params arguments, ObjectTagDiscriminant state value) ∧
  CertiLean.Runtime.SharedValues (keptArguments shared params arguments) state ∧
  ParameterPaths wide spines state params arguments

/-- The source body and Clight call under the chosen invariant. -/
def ModulePathRuns (wide : Bool) (program : CheckedProgram)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (globals : GlobalInfo) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (body : Code .impure) (code : Name → Value)
    (keep tagged shared : Param .impure → Bool) (spines : List (FVarId × List Nat)) (room : Nat)
    (closures : Bool)
    (applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ arguments state entryState result bodyState,
    CertiLean.Runtime.ArgumentsReady (keptArguments keep declaration.params.toList arguments)
        state closures →
    CountsFit room state →
    (∀ value ∈ keptArguments tagged declaration.params.toList arguments,
      ObjectTagDiscriminant state value) →
    CertiLean.Runtime.SharedValues (keptArguments shared declaration.params.toList arguments)
        state →
    ParameterPaths wide spines state declaration.params.toList arguments →
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P))
        .empty entryState body (.returned result bodyState) →
    ClightCallRunAt
      (WithCounts 0 fun allocation sourceState memory =>
        EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap memory)
      program runtime projectionIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
        (Source.Model.leave state bodyState) result

/-- Restrict only the wrapper's direct call. Recursive calls inside the callee
retain the complete closed-call semantics of the module. -/
def PathCalls (wide : Bool) (globals : GlobalInfo) (P : List (Decl .impure))
    (declaration : Decl .impure) (keep tagged shared : Param .impure → Bool)
    (spines : List (FVarId × List Nat)) (room : Nat) (closures : Bool)
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (name : Name) (arguments : List CertiLean.Runtime.Value)
    (state finalState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value) : Prop :=
  ((Source.Model.prims.withApplyClosure applyClosure).closeCallsAt globals P).call
    name arguments state finalState result ∧ name = declaration.name ∧
  PathPre wide declaration.params.toList keep tagged shared spines room closures arguments state

end CertiLean.EndToEnd
